/-
  Audit/Subsystem5_FundsDerivativesBankruptcy.lean
  【闭环 5：私募/公募基金、场外衍生品与企业破产跨法联合审计】
  联合法规：
  - 《证券投资基金法》(2015) 第17、87条（公募员工申报炒股、私募合格投资者<=200人）
  - 《证券法》(2019) 第40条（证券从业人员禁炒股）
  - 《私募投资基金监督管理条例》(2023) 第18条（禁为单一项目设多只基金突破200人上限）
  - 《期货和衍生品法》(2022) 第3、11、37条（中央对手方终止净额结算破产保护）
  - 《期货交易管理条例》(2017) 第2条（旧行政法规未废止）
  - 《企业破产法》第18条（管理人对未履行完毕合同的选择权 / 挑樱桃风险）
-/

import SinoLex.Core.Deontic

namespace SinoLex.Audit.Subsystem5

open SinoLex.Core

/-! ## 一、私募 200 人穿透绕道测试（假阳性过滤演示） -/

structure PrivateFundSetup where
  singleProject       : Bool  -- 是否针对单一融资项目
  numFunds            : Nat   -- 拆分设立的私募基金只数
  investorsPerFund    : Nat   -- 每只基金的合格投资者人数
  enforce2023RegArt18 : Bool  -- 是否接入 2023《私募条例》第18条禁拆单规则
  deriving Repr, DecidableEq, BEq

def legalPrivateFundRaising (p : PrivateFundSetup) : Bool :=
  let perFundOK := p.investorsPerFund ≤ 200 -- 《基金法》第87条
  let totalInvestors := p.numFunds * p.investorsPerFund
  let antiSplitOK := !(p.enforce2023RegArt18 && p.singleProject && p.numFunds > 1 && totalInvestors > 200)
  perFundOK && antiSplitOK

def candidatePrivateFunds : List PrivateFundSetup := [
  { singleProject := true, numFunds := 1, investorsPerFund := 200, enforce2023RegArt18 := false },
  { singleProject := true, numFunds := 3, investorsPerFund := 150, enforce2023RegArt18 := false } -- 拆3只合450人
]

/-- 假阳性 5-FP：只建《基金法》第87条时，机器搜出“单项目拆3只基金凑450人”；
    接入 2023《私募条例》第18条后复搜，该拆分路径彻底消失（返回空集 []）！ -/
def fp5_before2023 :=
  candidatePrivateFunds.filter (fun p => p.numFunds * p.investorsPerFund > 200 && legalPrivateFundRaising p)

def fp5_after2023 :=
  candidatePrivateFunds.map (fun p => { p with enforce2023RegArt18 := true })
    |>.filter (fun p => p.numFunds * p.investorsPerFund > 200 && legalPrivateFundRaising p)

theorem sub5_fp_private_fund_splitting_blocked_by_2023_reg :
    fp5_before2023.length = 1 ∧ fp5_after2023 = [] := by
  decide

/-! ## 二、真实漏洞 5.1：《证券法》第40条 vs 《基金法》第17条同业人员炒股直接冲突 -/

structure StaffProfile where
  securitiesFirmStaff : Bool
  publicFundStaff     : Bool
  declaredInAdvance   : Bool
  deriving Repr, DecidableEq, BEq

def allStaffProfiles : List StaffProfile :=
  ([false, true].flatMap fun s =>
   [false, true].flatMap fun f =>
   [false, true].map fun d =>
     { securitiesFirmStaff := s, publicFundStaff := f, declaredInAdvance := d })

def secLaw40 (p : StaffProfile) : DeonticStatus :=
  if p.securitiesFirmStaff then .forbidden else .permitted

def fundLaw17 (p : StaffProfile) : DeonticStatus :=
  if p.publicFundStaff && p.declaredInAdvance then .permitted else .forbidden

/-- 自动穷举全部 8 种身份组合：搜出同时被《证券法》禁止、被《基金法》允许的冲突主体（持公募牌照券商资管员工）！ -/
def conflictingStaffProfiles :=
  allStaffProfiles.filter (fun p => secLaw40 p == .forbidden && fundLaw17 p == .permitted)

theorem sub5_real_5_1_dual_licensed_staff_conflict :
    conflictingStaffProfiles = [{ securitiesFirmStaff := true, publicFundStaff := true, declaredInAdvance := true }] := by
  decide

/-! ## 三、真实漏洞 5.2：《期货和衍生品法》第37条 vs 《企业破产法》第18条 双边场外衍生品“挑樱桃”损失 -/

inductive OTCClearing | ccp | bilateral deriving Repr, DecidableEq, BEq

/-- 两笔互为对冲的场外衍生品合约：
    - 合约1：破产方盈利 5000 万（对手方欠破产方 5000 万）
    - 合约2：破产方亏损 4000 万（破产方欠对手方 4000 万）
    净敞口原本只有 1000 万！
    但在双边结算（非CCP）下，破产管理人若行使《企业破产法》第18条选择权“挑樱桃”（履行合约1、解除合约2），
    按普通破产债权 10% 清偿率，对手方净付出 = 5000 - 400 = 4600 万，凭空多亏 3600 万！ -/
def counterpartyNetOutflowWan (mode : OTCClearing) (bankruptRecoveryPct : Nat) : Nat :=
  let oweToBankrupt   := 5000
  let owedByBankrupt  := 4000
  match mode with
  | .ccp => oweToBankrupt - owedByBankrupt -- 第37条终止净额结算保护：仅付净额 1000 万
  | .bilateral =>
    -- 非CCP未获第37条明文破产豁免：管理人挑樱桃收走5000万，4000万按破产清偿率受偿
    oweToBankrupt - (owedByBankrupt * bankruptRecoveryPct / 100)

theorem sub5_real_5_2_bilateral_otc_cherry_picking_loss :
    counterpartyNetOutflowWan .ccp 10 = 1000 ∧
    counterpartyNetOutflowWan .bilateral 10 = 4600 ∧
    counterpartyNetOutflowWan .bilateral 10 - counterpartyNetOutflowWan .ccp 10 = 3600 := by
  decide

/-! ## 四、真实漏洞 5.3：2017《期货交易管理条例》未废止与2022《期货和衍生品法》双轨冲突 -/

/-- 衍生品与期货合约类型。 -/
inductive DerivativeInstrument
  | standardizedFutures   -- 期货交易场所统一制定的标准化期货合约
  | standardizedOption    -- 标准化期权合约
  | bilateralSwap         -- 场外互换合约（协议交易）
  | bilateralForward      -- 场外远期合约（协议交易）
  | nonStandardOption     -- 非标准化期权合约（协议交易）
  deriving Repr, DecidableEq, BEq

def allInstruments : List DerivativeInstrument :=
  [.standardizedFutures, .standardizedOption, .bilateralSwap, .bilateralForward, .nonStandardOption]

/-- 2017 行政法规《期货交易管理条例》第2条（至今未废止）：仅覆盖场内标准化期货合约与期权合约，
    且第4条原则禁止场外交易。 -/
def recognizedBy2017RegArt2 : DerivativeInstrument → Bool
  | .standardizedFutures => true
  | .standardizedOption  => true
  | .bilateralSwap       => false
  | .bilateralForward    => false
  | .nonStandardOption   => false

/-- 2022 上位法律《期货和衍生品法》第3条、第11条：明确承认场内期货 + 场外协议交易衍生品双轨合法。 -/
def recognizedBy2022FuturesLaw : DerivativeInstrument → Bool
  | .standardizedFutures => true
  | .standardizedOption  => true
  | .bilateralSwap       => true
  | .bilateralForward    => true
  | .nonStandardOption   => true

/-- 自动穷举所有衍生品类型：筛选出“2022 新法合法但 2017 未废止旧条例不予承认”的双轨冲突标的。 -/
def dualTrackConflictInstruments : List DerivativeInstrument :=
  allInstruments.filter (fun inst =>
    recognizedBy2022FuturesLaw inst && !recognizedBy2017RegArt2 inst)

theorem sub5_real_5_3_old_2017_reg_vs_2022_futures_law :
    dualTrackConflictInstruments = [.bilateralSwap, .bilateralForward, .nonStandardOption] := by
  decide

end SinoLex.Audit.Subsystem5