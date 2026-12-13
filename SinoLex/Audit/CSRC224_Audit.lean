/-
  Audit/CSRC224_Audit.lean
  《上市公司股东减持股份管理暂行办法》（2024 证监会令第 224 号）
  Lean 4 机器验证形式化审计报告（零 sorry）

  本模块包含：
  - 5 个经 Lean 内核严格证明存在的条文漏洞 / 边界歧义 / 跨法死锁反例
  - 2 个经 Lean 内核严格证明严密/合法的防线（离婚防绕道、第29条位阶合法性）
-/

import SinoLex.Properties.RegulatoryIntents

namespace SinoLex.Audit

open SinoLex.Core
open SinoLex.Statutes.CSRC224
open SinoLex.Properties

/-! =========================================================================
    【漏洞 1（高危 · 时间差逃生通道）】
    第 10 条、第 11 条“但已经按照本办法第九条规定披露减持计划的除外”
    导致：只要在 T 日（尚未破发/破净）披露减持计划，即便在 T+15 交易日后实际卖出时
    公司已严重破发且破净，按条文字面控股股东仍可合法通过集中竞价/大宗交易减持！
    ========================================================================= -/

def witness_loophole1_co : CompanyState := {
  last3YearsNetProfits := [1000, 1000, 1000]
  last3YearsCashDividends := 0     -- 3 年未分红（触发第10条(一)）
  retainedEarnings := 3000
  priceBelowNetAsset := true       -- 破净（触发第10条(二)）
  priceBelowIPO := true            -- 破发（触发第11条）
}

def witness_loophole1_ctx : ReductionContext := {
  holdingBps := 3500               -- 持股 35% 的控股股东
  isController := true
  wasIPOController := true
  source := .preIPO
  method := .centralizedAuction
  reducedIn3MonthsBps := 100       -- 恰好 1%，未超第12条额度
  hasDisclosedPlan15DaysPrior := true -- 关键：提前15个交易日已按第9条披露计划！
}

theorem audit_loophole_1_predisclosure_escape :
    ∃ co ctx,
      ctx.isController = true ∧
      co.priceBelowIPO = true ∧
      co.priceBelowNetAsset = true ∧
      ctx.method = .centralizedAuction ∧
      LegalUnderCSRC224 co ctx := by
  refine ⟨witness_loophole1_co, witness_loophole1_ctx, rfl, rfl, rfl, rfl, ?_⟩
  unfold LegalUnderCSRC224
  unfold forbiddenByArt7 forbiddenByArt8 forbiddenByArt9 forbiddenByArt10
         forbiddenByArt11 forbiddenByArt12 forbiddenByArt14 forbiddenByTransfereeLockup
  simp [witness_loophole1_co, witness_loophole1_ctx, isCurrentMajor, boundByArt16Major,
        boundByArt21Major, boundByArt16Controller, boundByArt21ControllerArt8And10,
        boundByArt13_2_Arts9_12_14, boundByArt13_2_Art10, appliesArt9, appliesArt10And11,
        appliesArt12And14, pct1, pct2, pct5]

theorem audit_refutes_intent1 :
    ¬ (∀ co ctx, Intent_NoSecondarySaleWhenBroken co ctx) := by
  intro hAll
  rcases audit_loophole_1_predisclosure_escape with ⟨co, ctx, hCtrl, hIPO, hNA, hMeth, hLegal⟩
  exact hAll co ctx ⟨hCtrl, hIPO, hNA, Or.inl hMeth⟩ hLegal

/-! =========================================================================
    【漏洞 2（中危 · 跨条款枚举遗漏/不对称）】
    第 13 条第 2 款 vs 第 21 条对比：
    - 第 21 条（解除一致行动关系后 6 个月内）：明确要求原控股股东继续遵守【第 8 条、第 10 条】；
    - 第 13 条第 2 款（协议转让退出控股股东后 6 个月内）：仅列举继续遵守【第 9、10、12、14 条】，
      漏掉了【第 8 条（上市公司涉证券违法被立案调查/重大违法退市风险）】！
    ========================================================================= -/

def witness_loophole2_co : CompanyState := {
  companyUnderInvestigationOrPenalty := true -- 上市公司因财务造假被证监会立案调查！
  last3YearsNetProfits := [1000, 1000, 1000]
  last3YearsCashDividends := 1000
  retainedEarnings := 3000
}

def witness_loophole2_ctx_art13 : ReductionContext := {
  holdingBps := 450                -- 协议转让后持股降至 4.5%（不再是大股东/控股股东）
  isController := false
  wasIPOController := false
  wasMajorBeforeExit := true
  wasControllerBeforeExit := true
  history := .exitedViaNegotiatedTransfer 2 -- 协议转让退出仅 2 个月（< 6 个月）
  source := .preIPO
  method := .centralizedAuction
  reducedIn3MonthsBps := 100
  hasDisclosedPlan15DaysPrior := true
}

def witness_loophole2_ctx_art21 : ReductionContext :=
  { witness_loophole2_ctx_art13 with history := .exitedConcertAction 2 }

/-- 证明不对称性：同一上市公司立案场景下，第 21 条严格禁止，但第 13 条第 2 款字面放行！ -/
theorem audit_loophole_2_art13_vs_art21_asymmetry :
    ¬ LegalUnderCSRC224 witness_loophole2_co witness_loophole2_ctx_art21 ∧
      LegalUnderCSRC224 witness_loophole2_co witness_loophole2_ctx_art13 := by
  constructor
  · -- 第 21 条场景：被第 8 条禁止
    intro hLegal
    apply hLegal.2.1
    unfold forbiddenByArt8
    simp [witness_loophole2_co, witness_loophole2_ctx_art21, witness_loophole2_ctx_art13,
          boundByArt16Controller, boundByArt21ControllerArt8And10]
  · -- 第 13 条第 2 款场景：字面所有条款均未禁止
    unfold LegalUnderCSRC224
    unfold forbiddenByArt7 forbiddenByArt8 forbiddenByArt9 forbiddenByArt10
           forbiddenByArt11 forbiddenByArt12 forbiddenByArt14 forbiddenByTransfereeLockup
    simp [witness_loophole2_co, witness_loophole2_ctx_art13, isCurrentMajor, boundByArt16Major,
          boundByArt21Major, boundByArt16Controller, boundByArt21ControllerArt8And10,
          boundByArt13_2_Arts9_12_14, boundByArt13_2_Art10, appliesArt9, appliesArt10And11,
          appliesArt12And14, failsDividendTest, validProfitYearCount, validProfitSum,
          nonNegativeProfitYears, pct1, pct2, pct5]

/-! =========================================================================
    【漏洞 3（算术边界与跨法死锁）】
    第 10 条第（一）项：“最近三个会计年度未实施现金分红或者累计现金分红金额低于同期年均
    归属于上市公司股东净利润的 30%，但其中净利润为负的会计年度不纳入计算”
    3a：连亏 3 年时，有效年度分母 = 0（“同期年均净利润”在数学上发生 0/0 未定义）
    3b：巨亏后扭亏微利（如 -10000, +100, +100），累计未分配利润仍为负（-9800），
        按《公司法》依法不得分红，但按第 10 条(一)未发满 30 万即触发禁减——构成跨法死锁！
    ========================================================================= -/

def witness_loophole3a_allLoss : CompanyState := {
  last3YearsNetProfits := [-5000, -3000, -2000]
  last3YearsCashDividends := 0
  retainedEarnings := -10000
}

theorem audit_loophole_3a_zero_denominator_on_all_loss :
    validProfitYearCount witness_loophole3a_allLoss = 0 := by
  decide

def witness_loophole3b_turnaround : CompanyState := {
  last3YearsNetProfits := [-10000, 100, 100] -- 剔除 -10000 后，有效2年年均利润=100，30%=30
  last3YearsCashDividends := 0               -- 因累计未分配利润为负，依法不能分红
  retainedEarnings := -9800
}

theorem audit_loophole_3b_deadlock_with_company_law :
    companyLawForbidsDividend witness_loophole3b_turnaround ∧
    failsDividendTest witness_loophole3b_turnaround := by
  constructor
  · simp [companyLawForbidsDividend, witness_loophole3b_turnaround]
  · left
    simp [witness_loophole3b_turnaround]

/-! =========================================================================
    【漏洞 4（渠道绕道）】
    第 10 条、第 11 条仅禁止“集中竞价交易或者大宗交易”，未禁止“协议转让”！
    破发且破净期间，控股股东可合法通过协议转让套现出局（受让方仅锁 6 个月，
    6 个月后受让方若非控股股东/实控人，即可不受第 10/11 条约束在二级市场减持）。
    ========================================================================= -/

def witness_loophole4_ctx : ReductionContext := {
  holdingBps := 3500
  isController := true
  wasIPOController := true
  source := .preIPO
  method := .negotiatedTransfer    -- 改走协议转让，完全绕开第 10、11 条！
  reducedIn3MonthsBps := 600       -- 一次协议转让 6%
  hasDisclosedPlan15DaysPrior := false
}

theorem audit_loophole_4_negotiated_transfer_under_broken_price :
    witness_loophole4_ctx.isController = true ∧
    witness_loophole1_co.priceBelowIPO = true ∧
    witness_loophole1_co.priceBelowNetAsset = true ∧
    LegalUnderCSRC224 witness_loophole1_co witness_loophole4_ctx := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold LegalUnderCSRC224
  unfold forbiddenByArt7 forbiddenByArt8 forbiddenByArt9 forbiddenByArt10
         forbiddenByArt11 forbiddenByArt12 forbiddenByArt14 forbiddenByTransfereeLockup
  simp [witness_loophole1_co, witness_loophole4_ctx]

/-! =========================================================================
    【漏洞 5（第 2 条第 3 款条文适用矩阵缺口）】
    第 2 条第 3 款规定大股东减持参与 IPO / 公开发行 / 定增取得的股份，仅适用第 4-8、10、11、
    18、28-30 条——排除了第 9 条（15交易日预披露）以及第 12、14 条（1%/2% 比例上限）！
    只要公司未破发、未破净且分红达标，大股东减持该来源股份可免预披露、一次性集中竞价大额减持。
    ========================================================================= -/

def witness_loophole5_co : CompanyState := {
  last3YearsNetProfits := [1000, 1000, 1000]
  last3YearsCashDividends := 1000
  retainedEarnings := 3000
  priceBelowNetAsset := false
  priceBelowIPO := false
}

def witness_loophole5_ctx : ReductionContext := {
  holdingBps := 3000
  isController := true
  source := .publicOrPrivateOffer  -- 参与发行取得的股份（第2条第3款）
  method := .centralizedAuction
  reducedIn3MonthsBps := 500       -- 集中竞价一次减持 5%（远超 1%！）
  hasDisclosedPlan15DaysPrior := false -- 且未做 15 日预披露！
}

theorem audit_loophole_5_offer_shares_bypass_art9_and_art12 :
    witness_loophole5_ctx.reducedIn3MonthsBps > pct1 ∧
    witness_loophole5_ctx.hasDisclosedPlan15DaysPrior = false ∧
    LegalUnderCSRC224 witness_loophole5_co witness_loophole5_ctx := by
  refine ⟨by decide, rfl, ?_⟩
  unfold LegalUnderCSRC224
  unfold forbiddenByArt7 forbiddenByArt8 forbiddenByArt9 forbiddenByArt10
         forbiddenByArt11 forbiddenByArt12 forbiddenByArt14 forbiddenByTransfereeLockup
  simp [witness_loophole5_co, witness_loophole5_ctx, appliesArt9, appliesArt10And11,
        appliesArt12And14, failsDividendTest, validProfitYearCount, validProfitSum,
        nonNegativeProfitYears]

/-! =========================================================================
    【防线验证 1（正例安全证明）：第 16 条成功封堵“离婚绕道减持”】
    证明无论离婚/分立过户经过多少个月（∀ m : Nat），只要原为大股东，减持 IPO 前股份
    在 3 个月内集中竞价超过 1% 必然被第 12 条 + 第 16 条禁止。
    ========================================================================= -/

theorem audit_verified_divorce_cannot_bypass :
    ∀ co ctx, Intent_DivorceNeverBypassesQuota co ctx := by
  intro co ctx ⟨hWasMajor, ⟨m, hHist⟩, hSrc, hMeth, hExceed⟩ hLegal
  apply hLegal.2.2.2.2.2.1
  unfold forbiddenByArt12
  refine ⟨by simp [hSrc, appliesArt12And14], ?_, hMeth, hExceed⟩
  simp [boundByArt16Major, hHist, hWasMajor]

/-! =========================================================================
    【防线验证 2（位阶合规证明）：第 29 条第 2 款豁免《证券法》第 44 条不构成越权】
    第 224 号令（部门规章）第 29 条第 2 款规定责令购回不适用《证券法》（法律）第 44 条。
    由于《证券法》第 44 条第 1 款末尾明文授权“有国务院证券监督管理机构规定的其他情形的除外”，
    满足下位法豁免上位法的合法授权条件，不构成法律位阶冲突。
    ========================================================================= -/

theorem audit_verified_art29_no_hierarchy_conflict :
    isValidLowerRankExemption LegalRank.nationalLaw LegalRank.departmentRule true := by
  intro _
  rfl

end SinoLex.Audit