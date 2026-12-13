/-
  Audit/FullDomain_Top10_Audit.lean
  中国大陆证券全领域 10 大最严重法律问题 Lean 4 机器验证套件（零 sorry）

  每一条均严格对应本地官方现行法条原文，并在 Lean 4.36.0 内核中完成逻辑证明。
-/

import SinoLex.Audit.CSRC224_Audit
import SinoLex.Statutes.CrossDomain_Models

namespace SinoLex.Audit.Top10

open SinoLex.Core
open SinoLex.Statutes.CSRC224
open SinoLex.Statutes.CrossDomain
open SinoLex.Audit

/-! ### Top 1：新《公司法》第121条 vs 《证券法》第82条 vs 第226号令 监事会/审计委员会三层冲突 -/
theorem top1_supervisory_board_conflict :
    ∃ g : GovernanceConfig,
      LegalUnderCompanyLaw121 g ∧
      CSRC226_Art17_RequiresAuditCommittee g ∧
      ¬ SatisfiesSecuritiesLaw82 g ∧
      CSRC226_Art51_53_StillNamesSupervisors = true := by
  refine ⟨{ hasSupervisoryBoard := false, hasAuditCommittee := true, auditReviewedFinanceOnly := true }, ?_, ?_, ?_, rfl⟩
  · exact Or.inr rfl
  · exact ⟨rfl, rfl⟩
  · simp [SatisfiesSecuritiesLaw82]

/-! ### Top 2：第224号令第10、11条“已按第9条预披露即豁免”导致破发破净仍可合法套现 -/
theorem top2_csrc224_predisclosure_escape :
    ∃ co ctx,
      ctx.isController = true ∧
      co.priceBelowIPO = true ∧
      co.priceBelowNetAsset = true ∧
      ctx.method = .centralizedAuction ∧
      LegalUnderCSRC224 co ctx :=
  audit_loophole_1_predisclosure_escape

/-! ### Top 3：第224号令协议转让渠道绕道 + 第13条第2款相比第21条漏掉第8条（涉案禁减） -/
theorem top3_csrc224_negotiated_and_art8_omission :
    (LegalUnderCSRC224 witness_loophole1_co witness_loophole4_ctx) ∧
    (¬ LegalUnderCSRC224 witness_loophole2_co witness_loophole2_ctx_art21 ∧
       LegalUnderCSRC224 witness_loophole2_co witness_loophole2_ctx_art13) :=
  ⟨audit_loophole_4_negotiated_transfer_under_broken_price.2.2.2,
   audit_loophole_2_art13_vs_art21_asymmetry⟩

/-! ### Top 4：第224号令第10条(一)连亏除零边界 + 扭亏微利与《公司法》第210条禁分红跨法死锁 -/
theorem top4_dividend_zero_denom_and_company_law_deadlock :
    validProfitYearCount witness_loophole3a_allLoss = 0 ∧
    (companyLawForbidsDividend witness_loophole3b_turnaround ∧
     failsDividendTest witness_loophole3b_turnaround) :=
  ⟨audit_loophole_3a_zero_denominator_on_all_loss,
   audit_loophole_3b_deadlock_with_company_law⟩

/-! ### Top 5：《证券法》第44条短线交易“持股>=5%”身份判定时点空白（先卖跌破5%再低买逃逸） -/
def witness_shortSwingDropBelow5 : ShortSwingTimingCase := {
  ratioBeforeFirst := 600  -- 6.00% 大股东
  ratioAfterFirst  := 400  -- 卖出 2% 后降至 4.00%（已低于 5%）
  ratioAfterSecond := 600  -- 2 个月后买回 2% 回到 6.00%
  monthsApart      := 2
  profitCents      := 5000000
}

theorem top5_art44_short_swing_timing_ambiguity :
    Art44_CheckAtFirstTrade witness_shortSwingDropBelow5 ∧
    ¬ Art44_CheckAtSecondTrade witness_shortSwingDropBelow5 ∧
    ¬ Art44_CheckBothTrades witness_shortSwingDropBelow5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Art44_CheckAtFirstTrade, witness_shortSwingDropBelow5, pct5]
  · simp [Art44_CheckAtSecondTrade, witness_shortSwingDropBelow5, pct5]
  · simp [Art44_CheckBothTrades, witness_shortSwingDropBelow5, pct5]

/-! ### Top 6：《证券法》第63条第1款 vs 第2款举牌禁买期严格不对称（∀ announceDay ≥ 1） -/
theorem top6_art63_cooling_window_asymmetry (announceDay : Nat) (h : announceDay ≥ 1) :
    art63_1_coolingEnd_LiteralMax < art63_2_coolingEnd announceDay ∧
    art63_1_coolingEnd_OnAnnounce announceDay < art63_2_coolingEnd announceDay := by
  unfold art63_1_coolingEnd_LiteralMax art63_1_coolingEnd_OnAnnounce art63_2_coolingEnd
  omega

/-! ### Top 7：《证券法》第40条 vs 《证券投资基金法》第17条同业从业人员炒股规范分裂 -/
def witness_dualEmployee : DualRoleEmployee := {
  isSecuritiesFirmStaff := true
  isPublicFundStaff     := true
  declaredInAdvance     := true
}

theorem top7_employee_trading_statute_split :
    securitiesLaw40Status witness_dualEmployee = .forbidden ∧
    fundLaw17Status witness_dualEmployee = .permitted := by
  decide

/-! ### Top 8：第216号令欺诈发行责令回购“明显不具备回购能力”空壳豁免 + 已割肉投资者资金池挤出 -/
def witness_hollowIssuer : FraudIssuerPool := {
  remainingCash      := 100
  stillHoldingClaim  := 50000
  alreadySoldClaim   := 50000
  obviouslyUnablePay := true
}

def witness_crowdOutPool : FraudIssuerPool := {
  remainingCash      := 10000 -- 剩余可赔付现金 1 亿
  stillHoldingClaim  := 10000 -- 仍持股者按回购全额领走 1 亿
  alreadySoldClaim   := 10000 -- 已割肉止损的受损投资者同样损失 1 亿
  obviouslyUnablePay := false
}

theorem top8_order216_hollow_escape_and_sold_investor_crowdout :
    ¬ order216Applies witness_hollowIssuer ∧
    (order216Applies witness_crowdOutPool ∧
     witness_crowdOutPool.alreadySoldClaim > 0 ∧
     cashLeftForSoldInvestors witness_crowdOutPool = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [order216Applies, witness_hollowIssuer]
  · simp [order216Applies, witness_crowdOutPool]
  · decide
  · decide

/-! ### Top 9：《期货和衍生品法》(2022)第37条双边场外衍生品破产隔离缺口 + 2017旧条例双轨冲突 -/
theorem top9_otc_derivatives_bankruptcy_gap_and_dual_track :
    (oldReg2017RecognizesOTC ≠ newLaw2022RecognizesOTC) ∧
    (protectedByFuturesLaw37 .centralCounterparty ∧
     ¬ protectedByFuturesLaw37 .bilateralOTC) := by
  refine ⟨by decide, rfl, ?_⟩
  simp [protectedByFuturesLaw37]

/-! ### Top 10：2025国务院《IPO中介机构规定》第6–8条律所遗漏 + 固定比例承销费仍与募资规模严格正相关 -/
theorem top10_ipo_intermediary_fee_gaps :
    (expresslyForbidsResultContingentFee .sponsor = true ∧
     expresslyForbidsResultContingentFee .auditor = true ∧
     expresslyForbidsResultContingentFee .lawFirm = false) ∧
    (∀ s1 s2, satisfiesArt6_2_NonIncreasingRate s1 s2) ∧
    (∀ s1 s2, s1 < s2 → totalUnderwritingFee s1 < totalUnderwritingFee s2) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro s1 s2 _
    simp [underwritingFeeRate]
  · intro s1 s2 hLt
    simp only [totalUnderwritingFee, underwritingFeeRate]
    omega

end SinoLex.Audit.Top10