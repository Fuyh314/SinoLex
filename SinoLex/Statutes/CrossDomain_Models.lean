/-
  Statutes/CrossDomain_Models.lean
  中国大陆证券全领域跨法形式化模型：
  涵盖：
  - 《公司法》(2023) 第121条 vs 《证券法》(2019) 第82条 vs 证监会第226号令(2025) 第17/51/53条
  - 《证券法》(2019) 第44条（短线交易身份判定时点歧义）
  - 《证券法》(2019) 第63条第1款 vs 第2款（禁买窗口不对称）
  - 《证券法》(2019) 第40条 vs 《证券投资基金法》(2015) 第17条（从业人员炒股规范分裂）
  - 《欺诈发行上市股票责令回购实施办法》(第216号令) 第2–4条 vs 《证券法》第220条
  - 《期货和衍生品法》(2022) 第37条 vs 《企业破产法》第18条（双边场外衍生品破产隔离缺口）
  - 国务院《规范中介机构为公司公开发行股票提供服务的规定》(2025) 第6–8条
-/

import SinoLex.Core.Deontic
import SinoLex.Statutes.CSRC224_ShareReduction

namespace SinoLex.Statutes.CrossDomain

open SinoLex.Core

/-! ## 1. 公司治理与定期报告审核：《公司法》第121条 vs 《证券法》第82条 vs 第226号令 -/

structure GovernanceConfig where
  hasSupervisoryBoard : Bool   -- 是否设立监事会
  hasAuditCommittee   : Bool   -- 是否在董事会中设立审计委员会
  auditReviewedFinanceOnly : Bool -- 审计委员会仅审核财务信息（第226号令第17条）
  deriving Repr, DecidableEq

/-- 新《公司法》(2023) 第121条：允许设审计委员会、不设监事会。 -/
def LegalUnderCompanyLaw121 (g : GovernanceConfig) : Prop :=
  g.hasSupervisoryBoard = true ∨ g.hasAuditCommittee = true

/-- 《证券法》(2019) 第82条第2款（上位法律至今未修订）：强制要求监事会审核整份定期报告。 -/
def SatisfiesSecuritiesLaw82 (g : GovernanceConfig) : Prop :=
  g.hasSupervisoryBoard = true

/-- 第226号令(2025) 第17条：要求审计委员会审核财务信息；但自身第51、53条仍保留“监事”监管对象。 -/
def CSRC226_Art17_RequiresAuditCommittee (g : GovernanceConfig) : Prop :=
  g.hasAuditCommittee = true ∧ g.auditReviewedFinanceOnly = true

def CSRC226_Art51_53_StillNamesSupervisors : Bool := true

/-! ## 2. 《证券法》第44条：短线交易“持股>=5%”身份判定时点空白 -/

structure ShortSwingTimingCase where
  ratioBeforeFirst  : Bps   -- 首次交易前持股比例
  ratioAfterFirst   : Bps   -- 首次交易后（即二次交易前）持股比例
  ratioAfterSecond  : Bps   -- 二次交易后持股比例
  monthsApart       : Nat   -- 两次反向交易间隔月数
  profitCents       : Int   -- 获利金额
  deriving Repr, DecidableEq

/-- 解释口径 A（仅看首次交易前身份）：首次交易前 >= 5% 即纳入。 -/
def Art44_CheckAtFirstTrade (c : ShortSwingTimingCase) : Prop :=
  c.ratioBeforeFirst ≥ pct5 ∧ c.monthsApart < 6 ∧ c.profitCents > 0

/-- 解释口径 B（仅看二次交易前身份）：二次交易前 >= 5% 才纳入。 -/
def Art44_CheckAtSecondTrade (c : ShortSwingTimingCase) : Prop :=
  c.ratioAfterFirst ≥ pct5 ∧ c.monthsApart < 6 ∧ c.profitCents > 0

/-- 解释口径 C（双时点均须满足）：两次交易前均须 >= 5%。 -/
def Art44_CheckBothTrades (c : ShortSwingTimingCase) : Prop :=
  c.ratioBeforeFirst ≥ pct5 ∧ c.ratioAfterFirst ≥ pct5 ∧ c.monthsApart < 6 ∧ c.profitCents > 0

/-! ## 3. 《证券法》第63条第1款 vs 第2款：举牌禁买期不对称 -/

/-- 第63条第1款字面最小禁买日：若第 announceDay 天公告，字面“上述期限(3日)内”最晚截至第 3 天，
    且存在“公告完成即解禁（announceDay）”与“满3日（3）”两种歧义。 -/
def art63_1_coolingEnd_LiteralMax : Nat := 3
def art63_1_coolingEnd_OnAnnounce (announceDay : Nat) : Nat := announceDay

/-- 第63条第2款（后续每增减5%）：事实发生之日起至“公告后三日内”不得买卖，截止日 = announceDay + 3。 -/
def art63_2_coolingEnd (announceDay : Nat) : Nat := announceDay + 3

/-! ## 4. 《证券法》第40条 vs 《证券投资基金法》第17条：同业从业人员炒股冲突 -/

structure DualRoleEmployee where
  isSecuritiesFirmStaff : Bool -- 属于证券公司从业人员（含券商资管子公司）
  isPublicFundStaff     : Bool -- 属于公募基金管理人从业人员
  declaredInAdvance     : Bool -- 已按《基金法》第17条事先申报且无利益冲突
  deriving Repr, DecidableEq

/-- 《证券法》第40条：证券公司从业人员禁止买卖股票（除本公司股权激励）。 -/
def securitiesLaw40Status (e : DualRoleEmployee) : DeonticStatus :=
  if e.isSecuritiesFirmStaff then .forbidden else .permitted

/-- 《证券投资基金法》第17条：公募基金从业人员事先申报且无利益冲突，允许买卖股票。 -/
def fundLaw17Status (e : DualRoleEmployee) : DeonticStatus :=
  if e.isPublicFundStaff && e.declaredInAdvance then .permitted else .forbidden

/-! ## 5. 欺诈发行责令回购（第216号令第2–4条）空壳豁免与已割肉投资者挤出模型 -/

structure FraudIssuerPool where
  remainingCash       : Nat  -- 发行人及实控人剩余可变现财产
  stillHoldingClaim   : Nat  -- 截至回购时仍持股的投资者按 max(基准价,买入价) 应得回购额
  alreadySoldClaim    : Nat  -- 揭露日暴跌后已割肉止损的投资者依法应得民事赔偿额
  obviouslyUnablePay  : Bool -- 第2条但书：“明显不具备回购能力”
  deriving Repr, DecidableEq

/-- 第216号令第2条：仅在“非明显不具备回购能力”时启动责令回购。 -/
def order216Applies (p : FraudIssuerPool) : Prop :=
  p.obviouslyUnablePay = false

/-- 第216号令第3条：仅覆盖“回购时仍然持有股票”的投资者；已割肉者被排除在回购之外，
    且发行人先拿出资金兑付回购后，已割肉者只能从剩余资金池中受偿。 -/
def cashLeftForSoldInvestors (p : FraudIssuerPool) : Nat :=
  p.remainingCash - p.stillHoldingClaim

/-! ## 6. 《期货和衍生品法》(2022) 第37条 vs 《企业破产法》：双边衍生品破产隔离缺口 -/

inductive ClearingMode
  | centralCounterparty  -- 经批准的结算机构作为中央对手方集中结算（CCP）
  | bilateralOTC         -- 双边协议结算（非 CCP 场外衍生品）
  deriving Repr, DecidableEq

/-- 《期货和衍生品法》第37条字面保护范围：仅明确授予“中央对手方集中结算”破产终止净额结算豁免。 -/
def protectedByFuturesLaw37 (mode : ClearingMode) : Prop :=
  mode = .centralCounterparty

/-- 期货/衍生品市场双轨冲突：2017《期货交易管理条例》第2条未废止，仅承认场内标准化合约，
    与2022《期货和衍生品法》第3条、第11条（承认协议方式场外衍生品）并存冲突。 -/
def oldReg2017RecognizesOTC : Bool := false
def newLaw2022RecognizesOTC : Bool := true

/-! ## 7. 国务院2025《规范中介机构为公司公开发行股票提供服务的规定》第6–8条 -/

inductive IntermediaryRole
  | sponsor       -- 保荐机构（第6条第1款：禁结果挂钩）
  | auditor       -- 会计师事务所（第7条：禁结果挂钩）
  | lawFirm       -- 律师事务所（第8条：未明文写禁结果挂钩！）
  deriving Repr, DecidableEq

/-- 第6、7、8条字面是否明文禁止“以股票公开发行上市结果作为收费条件”。 -/
def expresslyForbidsResultContingentFee : IntermediaryRole → Bool
  | .sponsor => true
  | .auditor => true
  | .lawFirm => false -- 第8条仅写“统一收费并符合律师服务收费相关规定”

/-- 第6条第2款：承销费禁止“按发行规模递增收费比例”，但允许固定比例（如固定 8%）。 -/
def underwritingFeeRate (_scale : Nat) : Nat := 8 -- 恒定 8%，不随规模递增
def satisfiesArt6_2_NonIncreasingRate (s1 s2 : Nat) : Prop :=
  s1 ≤ s2 → underwritingFeeRate s1 ≥ underwritingFeeRate s2

/-- 固定比例下，总承销费（scale * rate）仍随募资规模严格单调递增！ -/
def totalUnderwritingFee (scale : Nat) : Nat :=
  scale * underwritingFeeRate scale

end SinoLex.Statutes.CrossDomain