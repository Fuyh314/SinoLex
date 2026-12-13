/-
  Properties/RegulatoryIntents.lean
  监管意图与规范一致性不变式（Regulatory Safety & Consistency Invariants）
  用于和 Statutes 层逐条翻译的字面法条进行对比审计：
  - 若能证明 Law -> Intent，则该防线在模型内逻辑严密；
  - 若能证明 ∃ s, LegalUnderLaw s ∧ ¬ Intent s，则发现了真实的条文漏洞/边界缺陷。
-/

import SinoLex.Statutes.CSRC224_ShareReduction

namespace SinoLex.Properties

open SinoLex.Core
open SinoLex.Statutes.CSRC224

/-- 意图 1（防破发破净套现）：公司在同时破发且破净时，控股股东不得通过二级市场（集中竞价/大宗交易）减持。 -/
def Intent_NoSecondarySaleWhenBroken (co : CompanyState) (ctx : ReductionContext) : Prop :=
  (ctx.isController = true ∧ co.priceBelowIPO = true ∧ co.priceBelowNetAsset = true ∧
   (ctx.method = .centralizedAuction ∨ ctx.method = .blockTrade)) →
  ¬ LegalUnderCSRC224 co ctx

/-- 意图 2（退出身份 6 个月内涉案同等禁减）：无论通过协议转让还是解除一致行动退出控股股东，
    退出未满 6 个月且上市公司被证监会立案调查时，均应受第 8 条禁止减持。 -/
def Intent_FormerControllerLockedWhenCompanyInvestigated (co : CompanyState) (ctx : ReductionContext) : Prop :=
  (ctx.wasControllerBeforeExit = true ∧ co.companyUnderInvestigationOrPenalty = true ∧
   match ctx.history with
   | .exitedViaNegotiatedTransfer m => m < 6
   | .exitedConcertAction m         => m < 6
   | _                              => False) →
  ¬ LegalUnderCSRC224 co ctx

/-- 意图 3（渠道封堵完整性）：公司破发且破净时，控股股东不应存在合法的股份减持变现渠道。 -/
def Intent_NoExitChannelWhenBroken (co : CompanyState) (ctx : ReductionContext) : Prop :=
  (ctx.isController = true ∧ co.priceBelowIPO = true ∧ co.priceBelowNetAsset = true) →
  ¬ LegalUnderCSRC224 co ctx

/-- 意图 4（离婚/分立永久防绕道）：原大股东因离婚或公司分立过户后，无论经过多少个月，
    只要存在第 7 条违法立案或超 1% 集中竞价减持，均应被禁止。 -/
def Intent_DivorceNeverBypassesQuota (co : CompanyState) (ctx : ReductionContext) : Prop :=
  (ctx.wasMajorBeforeExit = true ∧
   (∃ m, ctx.history = .splitViaDivorceOrDemerger m) ∧
   ctx.source = .preIPO ∧
   ctx.method = .centralizedAuction ∧
   ctx.reducedIn3MonthsBps > pct1) →
  ¬ LegalUnderCSRC224 co ctx

end SinoLex.Properties