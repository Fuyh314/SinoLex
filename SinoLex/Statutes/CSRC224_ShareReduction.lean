/-
  Statutes/CSRC224_ShareReduction.lean
  《上市公司股东减持股份管理暂行办法》（2024年5月23日通过，证监会令第224号）
  逐条忠实形式化模块

  设计原则：
  1. 严格忠实于官方 PDF 原文（不擅自替立法者“脑补修补”条文），以便在 Audit 层客观暴露
     条文自身的边界歧义、遗漏与跨条款不对称。
  2. 将第二十八条兜底反规避条款显式建模为独立标志位，区分“条文字面硬漏洞”与“兜底自由裁量”。
-/

import SinoLex.Core.Deontic

namespace SinoLex.Statutes.CSRC224

open SinoLex.Core

/-- 第二条：股份来源分类（决定适用条文子集）。 -/
inductive ShareSource
  | preIPO                 -- 首次公开发行前发行的股份（及其他一般受限来源）
  | secondaryAuctionBuy    -- 通过证券交易所集中竞价交易买入的股份（第2条第2款）
  | publicOrPrivateOffer   -- 参与IPO、向不特定对象或特定对象公开发行取得的股份（第2条第3款）
  deriving Repr, DecidableEq

/-- 第三条：减持交易方式。 -/
inductive ReductionMethod
  | centralizedAuction     -- 集中竞价交易
  | blockTrade             -- 大宗交易
  | negotiatedTransfer     -- 协议转让
  deriving Repr, DecidableEq

/-- 退出大股东/控股股东身份或发生权益过户的来源路径。 -/
inductive IdentityHistory
  | currentActive                            -- 当前仍具备相应身份
  | exitedViaNegotiatedTransfer (monthsAgo : Nat) -- 第13条第2款：因协议转让退出大股东/控股股东
  | exitedConcertAction (monthsAgo : Nat)         -- 第21条：解除一致行动关系
  | splitViaDivorceOrDemerger (monthsAgo : Nat)   -- 第16条：因离婚、组织终止、公司分立过户
  deriving Repr, DecidableEq

/-- 公司财务与市场状态（用于第8、10、11条判定）。 -/
structure CompanyState where
  /-- 第8条(一)(二)(三)：上市公司被立案调查/处罚未满6月/公开谴责未满3月/重大违法退市限售 -/
  companyUnderInvestigationOrPenalty : Bool := false
  /-- 第10条(一)：最近三个已披露经审计年报的归母净利润（单位：万元，可为负） -/
  last3YearsNetProfits : List Int := []
  /-- 第10条(一)：最近三个会计年度累计现金分红金额（单位：万元） -/
  last3YearsCashDividends : Int := 0
  /-- 公司当前累计未分配利润（用于核验与《公司法》“无可供分配利润不得分红”的跨法交互） -/
  retainedEarnings : Int := 0
  /-- 第10条(二)：最近20个交易日是否存在任一日后复权收盘价低于每股净资产（破净） -/
  priceBelowNetAsset : Bool := false
  /-- 第11条：最近20个交易日是否存在任一日后复权收盘价低于IPO发行价（破发） -/
  priceBelowIPO : Bool := false
  deriving Repr, DecidableEq

/-- 股东与本次减持操作上下文。 -/
structure ReductionContext where
  /-- 合并计算后的持股比例（第22条，bps） -/
  holdingBps : Bps
  /-- 当前是否为控股股东或实际控制人（或无实控人时的>=5%第一大股东，第23条） -/
  isController : Bool := false
  /-- 首次公开发行时是否为控股股东/实控人及其一致行动人（第11条第3款永久绑定） -/
  wasIPOController : Bool := false
  /-- 退出前原身份是否为大股东 / 控股股东 -/
  wasMajorBeforeExit : Bool := false
  wasControllerBeforeExit : Bool := false
  /-- 身份变动历史 -/
  history : IdentityHistory := .currentActive
  /-- 本次拟减持股份的来源（第2条第2、3款） -/
  source : ShareSource := .preIPO
  /-- 本次减持方式 -/
  method : ReductionMethod := .centralizedAuction
  /-- 本次及过去3个月累计减持比例（bps） -/
  reducedIn3MonthsBps : Bps := 0
  /-- 第7条：该股东自身因涉本上市公司证券违法被立案/处罚未满6月/公开谴责未满3月/未缴罚没款 -/
  shareholderUnderInvestigationOrPenalty : Bool := false
  /-- 第9条：是否已在首次卖出前15个交易日报告并披露减持计划 -/
  hasDisclosedPlan15DaysPrior : Bool := false
  /-- 若为受让方（第13条第1款、第14条），距离受让已过月数；非受让方为 none -/
  monthsSinceAcquiredAsTransferee : Option Nat := none
  /-- 第10/11条/第7/8条：证监会是否另有除外规定 -/
  csrcSpecialExemption : Bool := false
  /-- 第28条：监管机构是否启动兜底反规避认定 -/
  antiAvoidanceInvoked : Bool := false
  deriving Repr, DecidableEq

/-! ## 第二条：大股东身份与股份来源适用范围 -/

/-- 第二条第一款：当前是否具有“大股东”身份（持股>=5%或为实际控制人）。 -/
def isCurrentMajor (ctx : ReductionContext) : Bool :=
  ctx.holdingBps ≥ pct5 || ctx.isController

/-- 第十六条：因离婚/分立过户后，过出方与过入方“持续共同遵守”大股东及控股股东规定（无6个月期限上限）。 -/
def boundByArt16Major (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .splitViaDivorceOrDemerger _ => ctx.wasMajorBeforeExit
  | _ => false

def boundByArt16Controller (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .splitViaDivorceOrDemerger _ => ctx.wasControllerBeforeExit
  | _ => false

/-- 第二十一条：解除一致行动关系后 6 个月内继续遵守大股东规定；原为控股股东/实控人的，还须继续遵守第8条、第10条。 -/
def boundByArt21Major (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .exitedConcertAction m => ctx.wasMajorBeforeExit && m < 6
  | _ => false

def boundByArt21ControllerArt8And10 (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .exitedConcertAction m => ctx.wasControllerBeforeExit && m < 6
  | _ => false

/-- 第十三条第二款（忠实按原文枚举）：
    - 大股东因协议转让不再具有大股东身份：6个月内继续遵守【第9、12、14条】（注意原文未列第7、8、18条）
    - 控股股东/实控人因协议转让不再具有身份：6个月内还须继续遵守【第10条】（注意原文未列第8条） -/
def boundByArt13_2_Arts9_12_14 (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .exitedViaNegotiatedTransfer m => ctx.wasMajorBeforeExit && m < 6
  | _ => false

def boundByArt13_2_Art10 (ctx : ReductionContext) : Bool :=
  match ctx.history with
  | .exitedViaNegotiatedTransfer m => ctx.wasControllerBeforeExit && m < 6
  | _ => false

/-- 第二条第二款/第三款：按股份来源决定某条文是否适用。 -/
def appliesArt9 (src : ShareSource) : Bool :=
  match src with
  | .preIPO               => true
  | .secondaryAuctionBuy  => false -- 第2条第2款排除第9条
  | .publicOrPrivateOffer => false -- 第2条第3款排除第9条！

def appliesArt10And11 (src : ShareSource) : Bool :=
  match src with
  | .preIPO               => true
  | .secondaryAuctionBuy  => false -- 第2条第2款排除第10、11条
  | .publicOrPrivateOffer => true  -- 第2条第3款保留第10、11条

def appliesArt12And14 (src : ShareSource) : Bool :=
  match src with
  | .preIPO               => true
  | .secondaryAuctionBuy  => false -- 第2条第2款排除第12、14条
  | .publicOrPrivateOffer => false -- 第2条第3款排除第12、14条！

/-! ## 第十条第一项：分红红线的精确算术建模 -/

/-- 提取最近三个会计年度中“净利润非负（即不剔除）”的年度利润列表。 -/
def nonNegativeProfitYears (profits : List Int) : List Int :=
  profits.filter (fun p => p ≥ 0)

/-- 有效（非负利润）年度数。若连续三年亏损，该值为 0！ -/
def validProfitYearCount (co : CompanyState) : Nat :=
  (nonNegativeProfitYears co.last3YearsNetProfits).length

/-- 有效年度净利润之和。 -/
def validProfitSum (co : CompanyState) : Int :=
  (nonNegativeProfitYears co.last3YearsNetProfits).foldl (· + ·) 0

/-- 第十条第（一）项的忠实判定（避免除法：累计分红 * 10 * 有效年数 < 3 * 有效净利润和）。
    注：当 validProfitYearCount = 0 时，“同期年均净利润”存在除零未定义；
    这里先按字面“未实施现金分红 ∨ (有效年数 > 0 ∧ 累计分红 < 年均净利润 * 30%)”建模。 -/
def failsDividendTest (co : CompanyState) : Prop :=
  co.last3YearsCashDividends ≤ 0 ∨
  (validProfitYearCount co > 0 ∧
    co.last3YearsCashDividends * 10 * (validProfitYearCount co : Int) < 3 * validProfitSum co)

/-- 《公司法》一般分配原则：累计未分配利润 <= 0 时，公司依法不得分配现金股利。 -/
def companyLawForbidsDividend (co : CompanyState) : Prop :=
  co.retainedEarnings ≤ 0

/-! ## 各条款禁减条件（严格按 PDF 原文逐条翻译） -/

/-- 第七条：大股东自身违法禁减（注意：无“已按第9条预披露除外”但书）。 -/
def forbiddenByArt7 (ctx : ReductionContext) : Prop :=
  (isCurrentMajor ctx || boundByArt16Major ctx || boundByArt21Major ctx) = true ∧
  ctx.shareholderUnderInvestigationOrPenalty = true ∧
  ctx.csrcSpecialExemption = false

/-- 第八条：上市公司违法/退市风险导致控股股东/实控人禁减。
    注意：包含当前控股股东、第16条离婚/分立、第21条解除一致行动6个月内，
    但按原文第13条第2款【不包含】协议转让退出控股股东后的6个月！ -/
def forbiddenByArt8 (co : CompanyState) (ctx : ReductionContext) : Prop :=
  (ctx.isController || boundByArt16Controller ctx || boundByArt21ControllerArt8And10 ctx) = true ∧
  co.companyUnderInvestigationOrPenalty = true ∧
  ctx.csrcSpecialExemption = false

/-- 第九条：集中竞价或大宗交易前 15 个交易日未预披露则禁止。 -/
def forbiddenByArt9 (ctx : ReductionContext) : Prop :=
  appliesArt9 ctx.source = true ∧
  (isCurrentMajor ctx || boundByArt16Major ctx || boundByArt21Major ctx || boundByArt13_2_Arts9_12_14 ctx) = true ∧
  (ctx.method = .centralizedAuction ∨ ctx.method = .blockTrade) ∧
  ctx.hasDisclosedPlan15DaysPrior = false

/-- 第十条：分红不达标或破净时，控股股东/实控人不得通过【集中竞价或大宗交易】减持，
    但【已经按照第九条规定披露减持计划】或证监会另有规定的除外！ -/
def forbiddenByArt10 (co : CompanyState) (ctx : ReductionContext) : Prop :=
  appliesArt10And11 ctx.source = true ∧
  (ctx.isController || boundByArt16Controller ctx || boundByArt21ControllerArt8And10 ctx || boundByArt13_2_Art10 ctx) = true ∧
  (ctx.method = .centralizedAuction ∨ ctx.method = .blockTrade) ∧
  (failsDividendTest co ∨ co.priceBelowNetAsset = true) ∧
  ctx.hasDisclosedPlan15DaysPrior = false ∧
  ctx.csrcSpecialExemption = false

/-- 第十一条：破发时，IPO时的控股股东/实控人（即使日后不再具有身份，第3款）不得通过
    【集中竞价或大宗交易】减持，但【已经按照第九条规定披露减持计划】或证监会另有规定的除外！ -/
def forbiddenByArt11 (co : CompanyState) (ctx : ReductionContext) : Prop :=
  appliesArt10And11 ctx.source = true ∧
  ctx.wasIPOController = true ∧
  (ctx.method = .centralizedAuction ∨ ctx.method = .blockTrade) ∧
  co.priceBelowIPO = true ∧
  ctx.hasDisclosedPlan15DaysPrior = false ∧
  ctx.csrcSpecialExemption = false

/-- 第十二条：3 个月内集中竞价减持超过 1% 禁止。 -/
def forbiddenByArt12 (ctx : ReductionContext) : Prop :=
  appliesArt12And14 ctx.source = true ∧
  (isCurrentMajor ctx || boundByArt16Major ctx || boundByArt21Major ctx || boundByArt13_2_Arts9_12_14 ctx || ctx.source = .preIPO) = true ∧
  ctx.method = .centralizedAuction ∧
  ctx.reducedIn3MonthsBps > pct1

/-- 第十三条第一款 / 第十四条：协议转让或大宗交易受让方在受让后 6 个月内不得减持。 -/
def forbiddenByTransfereeLockup (ctx : ReductionContext) : Prop :=
  match ctx.monthsSinceAcquiredAsTransferee with
  | some m => m < 6
  | none   => false

/-- 第十四条：3 个月内大宗交易减持超过 2% 禁止。 -/
def forbiddenByArt14 (ctx : ReductionContext) : Prop :=
  appliesArt12And14 ctx.source = true ∧
  (isCurrentMajor ctx || boundByArt16Major ctx || boundByArt21Major ctx || boundByArt13_2_Arts9_12_14 ctx || ctx.source = .preIPO) = true ∧
  ctx.method = .blockTrade ∧
  ctx.reducedIn3MonthsBps > pct2

/-- 综合判定：依据第 224 号令全文字面规则，该笔减持操作是否合法（未被任何一条硬规则及第28条禁止）。 -/
def LegalUnderCSRC224 (co : CompanyState) (ctx : ReductionContext) : Prop :=
  ¬ forbiddenByArt7 ctx ∧
  ¬ forbiddenByArt8 co ctx ∧
  ¬ forbiddenByArt9 ctx ∧
  ¬ forbiddenByArt10 co ctx ∧
  ¬ forbiddenByArt11 co ctx ∧
  ¬ forbiddenByArt12 ctx ∧
  ¬ forbiddenByArt14 ctx ∧
  ¬ forbiddenByTransfereeLockup ctx ∧
  ctx.antiAvoidanceInvoked = false

end SinoLex.Statutes.CSRC224