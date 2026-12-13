/-
  Audit/Subsystem2_GovernanceDisclosureInsider.lean
  【闭环 2：公司治理、信息披露与内幕交易跨法联合审计】
  联合法规：
  - 新《公司法》(2023) 第121条（审计委员会替代监事会）
  - 《证券法》(2019) 第51、53、80、82条（内幕知情人、重大事件、监事会全面审核定期报告）
  - 证监会第226号令《上市公司信息披露管理办法》(2025) 第17、25、51、53、59、63条
  - 两高《办理内幕交易刑事案件司法解释》(2026-07-24) 第1、2、6条（敏感期起点 = 动议/筹划初始时间）
-/

import SinoLex.Core.Deontic
import SinoLex.Core.Search

namespace SinoLex.Audit.Subsystem2

open SinoLex.Core
open SinoLex.Core.Search

/-! ## 一、内幕信息敏感期 × 临时报告触发时点状态机（假阳性过滤演示） -/

inductive InfoStage
  | initialIdeaAndTip    -- 阶段0：实控人动议/筹划初步意向并向亲属透露（尚未签意向书/董事会未决议）
  | boardResolution      -- 阶段1：董事会形成决议 / 签署意向书（第226号令第25条披露时点）
  | within2TradingDays   -- 阶段2：触及披露时点后第1个交易日（第226号令第63条“及时”=2交易日内，尚未公告）
  | publiclyAnnounced    -- 阶段3：指定媒体正式公开披露
  deriving Repr, DecidableEq, BEq

structure InsiderState where
  stage               : InfoStage
  isInsiderOrTippee   : Bool     -- 是否为内幕知情人或联络接触/亲属（司法解释第1、2条）
  tradedBeforePublic  : Bool
  profit              : Int
  enforce2026Interp6  : Bool     -- 是否接入2026两高内幕交易司法解释第6条（动议即进入敏感期）
  deriving Repr, DecidableEq, BEq

inductive InsiderAction
  | advanceStage
  | insiderBuy (gain : Int)
  | externalObserverBuy (gain : Int) -- 非知情人/非联络人基于公开渠道在2日窗口期交易
  deriving Repr, DecidableEq, BEq

def nextStage : InfoStage → Option InfoStage
  | .initialIdeaAndTip  => some .boardResolution
  | .boardResolution    => some .within2TradingDays
  | .within2TradingDays => some .publiclyAnnounced
  | .publiclyAnnounced  => none

/-- 是否处于法定“内幕信息敏感期”。
    - 若仅看第226号令第25条披露触发时点（未接入2026司法解释第6条）：误以为动议期尚未触发；
    - 接入2026司法解释第6条第3、4款后：动议/透露初步意向瞬间即进入敏感期！ -/
def inSensitivePeriod (s : InsiderState) : Bool :=
  match s.stage with
  | .initialIdeaAndTip  => s.enforce2026Interp6
  | .boardResolution    => true
  | .within2TradingDays => true
  | .publiclyAnnounced  => false

def stepInsider (s : InsiderState) (act : InsiderAction) : Option InsiderState :=
  match act with
  | .advanceStage =>
    match nextStage s.stage with
    | some st' => some { s with stage := st' }
    | none     => none
  | .insiderBuy gain =>
    if !s.isInsiderOrTippee || gain ≤ 0 then none
    else if inSensitivePeriod s then none -- 《证券法》第53条 + 《刑法》第180条拦截！
    else some { s with tradedBeforePublic := (s.stage != .publiclyAnnounced), profit := s.profit + gain }
  | .externalObserverBuy gain =>
    -- 非知情人、未非法获取内幕信息，在第226号令第63条(三)“2个交易日延迟窗口”内交易
    if s.stage != .within2TradingDays || gain ≤ 0 then none
    else some { s with tradedBeforePublic := true, profit := s.profit + gain }

abbrev bfsInsider (acts : List InsiderAction) (init : InsiderState) (goal : InsiderState → Bool) (depth : Nat)
    : Option (List InsiderAction × InsiderState) :=
  bfsFind stepInsider acts init goal depth

/-- 假阳性 2-FP：若忽略 2026 两高司法解释第 6 条，机器会搜出“动议期抢跑买入”；
    接入 2026 司法解释第 6 条后复搜，动议期抢跑被彻底封死（返回 none）！ -/
def initInsider (with2026 : Bool) : InsiderState := {
  stage := .initialIdeaAndTip, isInsiderOrTippee := true
  tradedBeforePublic := false, profit := 0, enforce2026Interp6 := with2026
}

def fp2_no2026 :=
  bfsInsider [.advanceStage, .insiderBuy 500] (initInsider false)
    (fun s => s.tradedBeforePublic && s.profit > 0) 3

def fp2_with2026 :=
  bfsInsider [.advanceStage, .insiderBuy 500] (initInsider true)
    (fun s => s.tradedBeforePublic && s.profit > 0) 3

theorem sub2_fp_eliminated_by_2026_interp6 :
    fp2_no2026.isSome = true ∧ fp2_with2026 = none := by
  decide

/-! ## 二、真实漏洞 2.1：全空间穷举证明“取消监事会后不存在同时满足《公司法》121条、《证券法》82条与第226号令的合法状态” -/

structure GovAuditState where
  hasSupervisoryBoard      : Bool
  hasAuditCommittee        : Bool
  nonFinancialReviewedBySC : Bool -- 非财务定期报告内容是否经独立前置审核
  deriving Repr, DecidableEq, BEq

def allGovConfigs : List GovAuditState :=
  ([false, true].flatMap fun sb =>
   [false, true].flatMap fun ac =>
   [false, true].map fun nf =>
     { hasSupervisoryBoard := sb, hasAuditCommittee := ac, nonFinancialReviewedBySC := nf })

/-- 新《公司法》(2023) 第121条：公司选择取消监事会、在董事会中设立审计委员会行使职权。 -/
def adoptsCompanyLaw121NoSupervisoryBoard (g : GovAuditState) : Bool :=
  !g.hasSupervisoryBoard && g.hasAuditCommittee

/-- 《证券法》(2019) 第82条第2款（未同步修订）：强制要求存在监事会对定期报告和发行文件出具书面审核意见。 -/
def satisfiesSecuritiesLaw82 (g : GovAuditState) : Bool :=
  g.hasSupervisoryBoard

/-- 证监会第226号令(2025) 第17条：仅要求审计委员会审核财务信息，允许非财务定期报告脱离独立前置审核。 -/
def lacksNonFinancialIndependentReview (g : GovAuditState) : Bool :=
  adoptsCompanyLaw121NoSupervisoryBoard g && !g.nonFinancialReviewedBySC

/-- 当公司采用新《公司法》第121条“取消监事会、单设审计委员会”模式时，
    穷举全部 8 种治理配置：没有任何一个配置能同时满足《证券法》第82条！ -/
def validNoSupervisoryUnderBothLaws : List GovAuditState :=
  allGovConfigs.filter (fun g =>
    adoptsCompanyLaw121NoSupervisoryBoard g && satisfiesSecuritiesLaw82 g)

/-- 真漏洞 2.1（穷举证明）：取消监事会后，跨法兼容配置集合为空集（结构性冲突死锁），
    且按第226号令第17条(仅审财务信息)，存在非财务定期报告内容脱离独立前置审核的合法状态！ -/
theorem sub2_real_2_1_governance_deadlock_and_review_shrink :
    validNoSupervisoryUnderBothLaws = [] ∧
    (allGovConfigs.any lacksNonFinancialIndependentReview) = true := by
  decide

/-! ## 三、真实漏洞 2.2：第226号令第63条(三)“2个交易日及时窗口”造成的公开前信息不对称交易 -/

def real2_2_window :=
  bfsInsider [.advanceStage, .externalObserverBuy 300] (initInsider true)
    (fun s => s.stage == .within2TradingDays && s.tradedBeforePublic && s.profit > 0) 4

theorem sub2_real_2_2_two_day_delay_asymmetry :
    (real2_2_window.map Prod.fst) = some [.advanceStage, .advanceStage, .externalObserverBuy 300] := by
  decide

/-! ## 四、真实漏洞 2.3：第226号令第59条“反悔罚则”边界（弃权+异议不触发专项罚则） -/

inductive BoardVote | approve | abstain | oppose deriving Repr, DecidableEq, BEq

/-- 第226号令第59条字面：仅当“审议投赞成票”且“披露时表示无法保证真实性”才触发10万元/禁入专项罚则。 -/
def triggersCSRC226_Art59 (vote : BoardVote) (disclaimsAtDisclosure : Bool) : Bool :=
  vote == .approve && disclaimsAtDisclosure

theorem sub2_real_2_3_abstain_disclaimer_bypass_art59 :
    triggersCSRC226_Art59 .approve true = true ∧
    triggersCSRC226_Art59 .abstain true = false ∧
    triggersCSRC226_Art59 .oppose true = false := by
  decide

end SinoLex.Audit.Subsystem2