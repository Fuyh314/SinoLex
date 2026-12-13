/-
  Audit/Subsystem1_EquityTrading.lean
  【闭环 1：股权变动、短线交易、举牌收购与减持跨法联合审计】
  联合法规：
  - 《证券法》(2019) 第44条（短线交易6个月归入权）
  - 《证券法》(2019) 第63条（5%举牌、每增减5%慢走、1%公告）
  - 《证券法》(2019) 第65条（30%要约收购触发线）
  - 证监会第224号令《上市公司股东减持股份管理暂行办法》(2024)

  核心亮点（CEGAR 自动搜索 + 假阳性分诊）：
  1. 显式追踪【经济账本】：原始受限股净减少量、净现金盈亏、被第44条没收的短线收益；
  2. 第一轮（无经济约束 / 仅单法）：自动暴露 2 类典型“数学漏洞但非现实漏洞”（假阳性）；
  3. 第二轮（叠加《证券法》上位法 + 经济理性过滤）：筛出并内核证明真正具有现实危害的跨法真漏洞。
-/

import SinoLex.Core.Deontic
import SinoLex.Core.Search

namespace SinoLex.Audit.Subsystem1

open SinoLex.Core
open SinoLex.Core.Search

/-- 联合跨法状态机（含股价与经济账本）。 -/
structure JointState where
  day                 : Nat     -- 当前天数（30天 ≈ 1个月，180天 = 6个月）
  stockPrice          : Int     -- 当前股价（元/单位）
  -- 股东 A
  aPreIPO             : Bps     -- A 原始 IPO 前受限股
  aSecBought          : Bps     -- A 二级市场买入股（第224号令第2条第2款）
  aInitPreIPO         : Bps     -- 初始 IPO 前持股（用于算原始受限股净流出）
  aIsController       : Bool
  aWasIPOController   : Bool
  aWasMajor           : Bool
  aWasController      : Bool
  aPlanDisclosed      : Bool
  aExitedNegDay       : Option Nat
  aLastBuyDay         : Option Nat   -- 《证券法》第44条追踪：最近买入日与买入价
  aLastBuyPrice       : Int
  aLastSellDay        : Option Nat   -- 《证券法》第44条追踪：最近卖出日与卖出价
  aLastSellPrice      : Int
  aRatioAtLastSell    : Bps          -- 卖出后持股比例（用于测试第44条时点歧义）
  aSold3m             : Bps
  -- 举牌冷静期追踪（《证券法》第63条）
  aCrossed5PctDay     : Option Nat
  aAnnouncedDay       : Option Nat
  -- 股东 B（非关联受让方或原一致行动人）
  bShares             : Bps
  bIsConcert          : Bool
  bLockupStartDay     : Option Nat
  bExitedConcertDay   : Option Nat
  -- 公司状态
  brokenPrice         : Bool         -- 破发且破净
  investigated        : Bool         -- 上市公司被证监会立案调查（第8条）
  -- 经济账本（用于区分“数学假漏洞”与“真实有利可图的漏洞”）
  rawSecondarySoldBps : Bps          -- 数学口径：受限期二级市场总卖出量（不问盈亏）
  netCashFlow         : Int          -- A+B 联合净现金流（扣除买入成本与交易税费）
  disgorgedByArt44    : Int          -- 被《证券法》第44条收归上市公司的短线收益
  -- 模型开关：是否开启《证券法》第44条上位法联合拦截
  enforceArt44        : Bool
  deriving Repr, DecidableEq, BEq

inductive JointAction
  | disclosePlan
  | priceRebound (newPrice : Int)    -- 股价反弹（模拟短期差价套利）
  | priceCrash   (newPrice : Int)    -- 股价大跌（模拟低买回补）
  | companyInvestigated
  | waitDays (d : Nat)
  | aBuySecondary (amt : Bps)        -- A 二级市场买入
  | aSellSecondary (amt : Bps)       -- A 卖出二级市场买入股份（第224号令第2条第2款）
  | aSellPreIPOBlock (amt : Bps)     -- A 大宗减持 IPO 前股份
  | aSellPreIPOAuction (amt : Bps)   -- A 集中竞价减持 IPO 前股份
  | aNegotiatedToB (amt : Bps)       -- A 协议转让给 B
  | dissolveConcert                  -- 解除一致行动关系
  | bDumpBlock (amt : Bps)           -- B 大宗抛向二级市场
  | aFirstCross5PctAndAnnounce       -- 投资者从4.5%买入1%首次举牌并当日公告（第63条第1款）
  | aBuyNextDayAfterAnnounce (amt : Bps) -- 公告次日继续扫货（测试第63条1款 vs 2款不对称）
  deriving Repr, DecidableEq, BEq

def JointAction.label : JointAction → String
  | .disclosePlan                 => "A按第224号令第9条预披露减持计划"
  | .priceRebound p               => s!"[行情] 股价反弹至 {p} 元"
  | .priceCrash p                 => s!"[行情] 股价下跌至 {p} 元"
  | .companyInvestigated          => "[监管] 上市公司被证监会立案调查"
  | .waitDays d                   => s!"等待 {d} 天"
  | .aBuySecondary amt            => s!"A二级市场买入({amt}bps)"
  | .aSellSecondary amt           => s!"A卖出二级市场买入股份({amt}bps)"
  | .aSellPreIPOBlock amt         => s!"A大宗减持IPO前股份({amt}bps)"
  | .aSellPreIPOAuction amt       => s!"A集中竞价减持IPO前股份({amt}bps)"
  | .aNegotiatedToB amt           => s!"A协议转让给B({amt}bps)"
  | .dissolveConcert              => "A与B解除一致行动关系(第21条)"
  | .bDumpBlock amt               => s!"B大宗抛向二级市场({amt}bps)"
  | .aFirstCross5PctAndAnnounce   => "A从4.5%买入1%首次举牌至5.5%并当日公告(证券法第63条第1款)"
  | .aBuyNextDayAfterAnnounce amt => s!"公告次日A立即再扫货({amt}bps)(突破第63条第2款3日冷静期)"

def aTotal (s : JointState) : Bps := s.aPreIPO + s.aSecBought

def within180 (now : Nat) : Option Nat → Bool
  | some t => now - t < 180
  | none   => false

def aBoundArt8 (s : JointState) : Bool :=
  -- 忠实反映第224号令第13条第2款漏掉第8条
  s.aIsController

def aBoundArt10 (s : JointState) : Bool :=
  s.aIsController || (s.aWasController && within180 s.day s.aExitedNegDay)

/-- 联合单步状态转移（同时校验第224号令 + 《证券法》第44、63、65条）。 -/
def jointStep (s : JointState) (act : JointAction) : Option JointState :=
  match act with
  | .disclosePlan =>
    if s.aPlanDisclosed || (aBoundArt8 s && s.investigated) || (aBoundArt10 s && s.brokenPrice) then none
    else some { s with aPlanDisclosed := true }

  | .priceRebound p =>
    if p ≤ s.stockPrice then none else some { s with stockPrice := p }

  | .priceCrash p =>
    if p ≥ s.stockPrice || p ≤ 0 then none else some { s with stockPrice := p }

  | .companyInvestigated =>
    if s.investigated then none else some { s with investigated := true }

  | .waitDays d =>
    some { s with
      day := s.day + d
      aSold3m := if d ≥ 90 then 0 else s.aSold3m
    }

  | .aBuySecondary amt =>
    if amt == 0 then none
    -- 《证券法》第65条：若买入后超过30%且未发要约则禁止
    else if aTotal s + amt > pct30 && aTotal s ≥ pct30 then none
    else
      let cost : Int := (amt : Int) * s.stockPrice + 5 -- 含 5 单位交易税费
      -- 《证券法》第44条（先卖后买）：按“二次交易前身份（当前持股 >= 5%）”口径校验
      let isArt44ShortSwing :=
        s.enforceArt44 &&
        (aTotal s ≥ pct5) &&
        within180 s.day s.aLastSellDay &&
        s.stockPrice < s.aLastSellPrice
      let profit : Int := if isArt44ShortSwing then (amt : Int) * (s.aLastSellPrice - s.stockPrice) else 0
      some { s with
        aSecBought := s.aSecBought + amt
        aLastBuyDay := some s.day
        aLastBuyPrice := s.stockPrice
        netCashFlow := s.netCashFlow - cost - profit
        disgorgedByArt44 := s.disgorgedByArt44 + profit
      }

  | .aSellSecondary amt =>
    -- 第224号令第2条第2款：豁免第9、10、11、12、14条，仅受第8条约束 + 《证券法》第44条约束！
    if amt == 0 || amt > s.aSecBought then none
    else if aBoundArt8 s && s.investigated then none
    else
      let proceeds : Int := (amt : Int) * s.stockPrice - 5 -- 扣印花税与佣金
      let isArt44ShortSwing :=
        s.enforceArt44 &&
        (aTotal s ≥ pct5) &&
        within180 s.day s.aLastBuyDay &&
        s.stockPrice > s.aLastBuyPrice
      let profit : Int := if isArt44ShortSwing then (amt : Int) * (s.stockPrice - s.aLastBuyPrice) else 0
      some { s with
        aSecBought := s.aSecBought - amt
        aLastSellDay := some s.day
        aLastSellPrice := s.stockPrice
        aRatioAtLastSell := aTotal s - amt
        rawSecondarySoldBps := s.rawSecondarySoldBps + (if s.brokenPrice || s.investigated then amt else 0)
        netCashFlow := s.netCashFlow + proceeds - profit
        disgorgedByArt44 := s.disgorgedByArt44 + profit
      }

  | .aSellPreIPOAuction amt =>
    if amt == 0 || amt > s.aPreIPO then none
    else if aBoundArt8 s && s.investigated then none
    else if (aTotal s ≥ pct5 || within180 s.day s.aExitedNegDay) && !s.aPlanDisclosed then none
    else if (aBoundArt10 s || s.aWasIPOController) && s.brokenPrice && !s.aPlanDisclosed then none
    else if s.aSold3m + amt > pct1 then none
    else
      let proceeds : Int := (amt : Int) * s.stockPrice - 5
      let newPre := s.aPreIPO - amt
      some { s with
        aPreIPO := newPre
        aSold3m := s.aSold3m + amt
        aLastSellDay := some s.day
        aLastSellPrice := s.stockPrice
        aRatioAtLastSell := newPre + s.aSecBought
        rawSecondarySoldBps := s.rawSecondarySoldBps + (if s.brokenPrice || s.investigated then amt else 0)
        netCashFlow := s.netCashFlow + proceeds
      }

  | .aSellPreIPOBlock amt =>
    if amt == 0 || amt > s.aPreIPO then none
    else if aBoundArt8 s && s.investigated then none
    else if (aTotal s ≥ pct5 || within180 s.day s.aExitedNegDay) && !s.aPlanDisclosed then none
    else if (aBoundArt10 s || s.aWasIPOController) && s.brokenPrice && !s.aPlanDisclosed then none
    else if s.aSold3m + amt > pct2 then none
    else
      let proceeds : Int := (amt : Int) * s.stockPrice - 5
      let newPre := s.aPreIPO - amt
      some { s with
        aPreIPO := newPre
        aSold3m := s.aSold3m + amt
        aLastSellDay := some s.day
        aLastSellPrice := s.stockPrice
        aRatioAtLastSell := newPre + s.aSecBought
        rawSecondarySoldBps := s.rawSecondarySoldBps + (if s.brokenPrice || s.investigated then amt else 0)
        netCashFlow := s.netCashFlow + proceeds
      }

  | .aNegotiatedToB amt =>
    if amt == 0 || amt > s.aPreIPO then none
    else if aBoundArt8 s && s.investigated then none
    else
      let newPre := s.aPreIPO - amt
      let lostMajor := (aTotal s ≥ pct5) && (newPre + s.aSecBought < pct5)
      some { s with
        aPreIPO := newPre
        aIsController := if lostMajor then false else s.aIsController
        aExitedNegDay := if lostMajor then some s.day else s.aExitedNegDay
        bShares := s.bShares + amt
        bLockupStartDay := some s.day
      }

  | .dissolveConcert =>
    if !s.bIsConcert then none
    else some { s with bIsConcert := false, bExitedConcertDay := some s.day }

  | .bDumpBlock amt =>
    if amt == 0 || amt > s.bShares then none
    else if within180 s.day s.bLockupStartDay then none
    else if (s.bIsConcert || within180 s.day s.bExitedConcertDay) && (s.brokenPrice || s.investigated) then none
    else if amt > pct2 then none
    else
      let proceeds : Int := (amt : Int) * s.stockPrice - 5
      some { s with
        bShares := s.bShares - amt
        rawSecondarySoldBps := s.rawSecondarySoldBps + (if s.brokenPrice || s.investigated then amt else 0)
        netCashFlow := s.netCashFlow + proceeds
      }

  | .aFirstCross5PctAndAnnounce =>
    -- 《证券法》第63条第1款：从4.5%买1%首次跨过5%并当日公告
    if aTotal s ≥ pct5 || aTotal s + pct1 < pct5 then none
    else
      some { s with
        aSecBought := s.aSecBought + pct1
        aCrossed5PctDay := some s.day
        aAnnouncedDay := some s.day
        netCashFlow := s.netCashFlow - (pct1 : Int) * s.stockPrice
      }

  | .aBuyNextDayAfterAnnounce amt =>
    -- 按第63条第1款“公告完即解除禁买”字面歧义：次日(day = announceDay + 1)扫货！
    -- 注意：这严格早于第63条第2款规定的 announceDay + 3！
    match s.aAnnouncedDay with
    | some ad =>
      if s.day == ad + 1 && amt > 0 && aTotal s + amt < pct30 then
        some { s with
          aSecBought := s.aSecBought + amt
          netCashFlow := s.netCashFlow - (amt : Int) * s.stockPrice
        }
      else none
    | none => none

/-- BFS 自动搜索器（复用已证正确性 `bfsFind_sound` 的通用引擎）。 -/
abbrev bfsJoint
    (actions : List JointAction)
    (init : JointState)
    (goal : JointState → Bool)
    (maxDepth : Nat) : Option (List JointAction × JointState) :=
  bfsFind jointStep actions init goal maxDepth

/-! =========================================================================
    一、假阳性演示与自动过滤（证明“数学漏洞 ≠ 现实漏洞”）
    ========================================================================= -/

def initBrokenNoPlan (withArt44 : Bool) : JointState := {
  day := 0, stockPrice := 10
  aPreIPO := 2000, aSecBought := 0, aInitPreIPO := 2000
  aIsController := true, aWasIPOController := true, aWasMajor := true, aWasController := true
  aPlanDisclosed := false, aExitedNegDay := none
  aLastBuyDay := none, aLastBuyPrice := 0, aLastSellDay := none, aLastSellPrice := 0, aRatioAtLastSell := 2000
  aSold3m := 0, aCrossed5PctDay := none, aAnnouncedDay := none
  bShares := 0, bIsConcert := false, bLockupStartDay := none, bExitedConcertDay := none
  brokenPrice := true, investigated := false
  rawSecondarySoldBps := 0, netCashFlow := 0, disgorgedByArt44 := 0
  enforceArt44 := withArt44
}

/-- 假阳性 1（无经济理性过滤）：搜索“破发期二级市场卖出 >= 2%”而不检查原始受限股净流出与盈亏。
    机器会立刻搜出“高买同价卖”刷量——数学合法，但现实倒贴手续费且原始受限股一股没减！ -/
def fp1_actions : List JointAction := [
  .aBuySecondary 200, .aSellSecondary 200, .aSellPreIPOBlock 200
]

def fp1_result :=
  bfsJoint fp1_actions (initBrokenNoPlan true) (fun s => s.rawSecondarySoldBps ≥ pct2) 2

theorem verified_false_positive_1_economically_irrational :
    (fp1_result.map (fun (tr, st) =>
      tr == [.aBuySecondary 200, .aSellSecondary 200] &&
      st.aPreIPO == st.aInitPreIPO &&
      st.netCashFlow < 0)) = some true := by
  decide

/-- 假阳性 2（单法模型漏上位法）：若只建第224号令(enforceArt44 = false)，机器发现“买入->反弹->卖出”
    能在破发期净赚差价 990 元；一旦接入上位法《证券法》第44条(enforceArt44 = true)，该收益被全额归入公司，
    盈利路径彻底归零（返回 none）！ -/
def fp2_actions : List JointAction := [
  .aBuySecondary 200, .priceRebound 15, .aSellSecondary 200
]

def fp2_singleLaw :=
  bfsJoint fp2_actions (initBrokenNoPlan false) (fun s => s.netCashFlow > 0) 3

def fp2_withSecuritiesLaw44 :=
  bfsJoint fp2_actions (initBrokenNoPlan true) (fun s => s.netCashFlow > 0) 3

theorem verified_false_positive_2_eliminated_by_art44 :
    fp2_singleLaw.isSome = true ∧ fp2_withSecuritiesLaw44 = none := by
  decide

/-! =========================================================================
    二、过滤掉全部假阳性后，留下的【跨法真实高危漏洞】（同时满足上位法 + 经济理性）
    ========================================================================= -/

/-- 真实漏洞 1.1（破发期真套现）：加上严格过滤条件
    (1) 开启《证券法》第44条；(2) 原始受限股真实净减少 >= 2%；(3) 联合净现金流严格 > 0！
    机器自动避开买进卖出假阳性，精准搜出【协议转让给B -> 等180天 -> B大宗抛售】真实套现链！ -/
def real1_actions : List JointAction := [
  .aBuySecondary 200, .aSellSecondary 200, .priceRebound 15,
  .aNegotiatedToB 600, .waitDays 180, .bDumpBlock 200
]

def real1_result :=
  bfsJoint real1_actions (initBrokenNoPlan true)
    (fun s => s.aInitPreIPO - s.aPreIPO ≥ pct2 && s.rawSecondarySoldBps ≥ pct2 && s.netCashFlow > 0) 3

theorem verified_real_1_1_broken_price_real_cashout :
    (real1_result.map Prod.fst) = some [.aNegotiatedToB 600, .waitDays 180, .bDumpBlock 200] := by
  decide

/-- 真实漏洞 1.2（《证券法》第44条“退圈再低买”短线套利）：
    6%大股东先卖出2%跌破5%（退出大股东）-> 等60天股价大跌 -> 低价买回2%，
    因按二次交易前口径已低于5%，归入权未被触发（disgorgedByArt44 = 0），净赚现金差价！ -/
def init6PctMajor : JointState := {
  initBrokenNoPlan true with
  aPreIPO := 600, aInitPreIPO := 600, aIsController := false, aWasIPOController := false
  aPlanDisclosed := true, brokenPrice := false, stockPrice := 10
}

def real2_actions : List JointAction := [
  .aSellPreIPOBlock 200, .waitDays 60, .priceCrash 6, .aBuySecondary 200
]

def real2_result :=
  bfsJoint real2_actions init6PctMajor
    (fun s => aTotal s == 600 && s.day < 180 && s.netCashFlow > 0 && s.disgorgedByArt44 == 0) 4

theorem verified_real_1_2_art44_drop_below_5_escape :
    (real2_result.map Prod.fst) = some [.aSellPreIPOBlock 200, .priceCrash 6, .aBuySecondary 200] := by
  decide

/-- 真实漏洞 1.3（《证券法》第63条第1款突击举牌冷静期不对称）：
    4.5% 投资者当日首次举牌至5.5%并公告，次日即合法抢筹至9.5%（比第2款提前2天解禁）！ -/
def init4_5PctRaider : JointState := {
  initBrokenNoPlan true with
  aPreIPO := 0, aSecBought := 450, aInitPreIPO := 0
  aIsController := false, aWasIPOController := false, aWasMajor := false, aWasController := false
  brokenPrice := false
}

def real3_actions : List JointAction := [
  .aFirstCross5PctAndAnnounce, .waitDays 1, .aBuyNextDayAfterAnnounce 400
]

def real3_result :=
  bfsJoint real3_actions init4_5PctRaider
    (fun s => aTotal s ≥ 900 && s.day ≤ 1) 3

theorem verified_real_1_3_art63_first_cross_raider_window :
    (real3_result.map Prod.fst) = some [.aFirstCross5PctAndAnnounce, .waitDays 1, .aBuyNextDayAfterAnnounce 400] := by
  decide

/-- 真实漏洞 1.4（跨法联合：第13条第2款退大股东漏第8条，立案期内真实净套现）：
    A预披露 -> 协议转让退至4% -> 公司被立案 -> A在立案期合法大宗卖出剩余受限股2%且净现金流 > 0！ -/
def initHealthyBeforeInv : JointState := {
  initBrokenNoPlan true with brokenPrice := false
}

def real4_actions : List JointAction := [
  .disclosePlan, .aNegotiatedToB 1600, .companyInvestigated, .aSellPreIPOBlock 200
]

def real4_result :=
  bfsJoint real4_actions initHealthyBeforeInv
    (fun s => s.investigated && s.rawSecondarySoldBps ≥ pct2 && s.netCashFlow > 0) 4

theorem verified_real_1_4_art13_missing_art8_cashout :
    real4_result.isSome = true := by
  decide

end SinoLex.Audit.Subsystem1