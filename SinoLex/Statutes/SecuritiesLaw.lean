/-
  《中华人民共和国证券法》（2019年12月28日修订）核心条款形式化模块
  覆盖条文：
  - 第四十四条：短线交易归入权（持股 5% 以上股东及董监高 6 个月内反向交易）
  - 第六十三条：举牌线 5%、每增减 5% 报告与慢走禁买期、每增减 1% 提示公告、违规超买 36 个月限权
  - 第六十五条：持股达 30% 继续收购触发要约收购义务

  比例统一采用基点（Basis Points, bps）表示以避免浮点误差：
  100 bps = 1%，500 bps = 5%，3000 bps = 30%，10000 bps = 100%。
-/

import SinoLex.Core.Deontic

namespace SinoLex

open SinoLex.Core

/-- 投资者身份与豁免状态。 -/
structure Investor where
  /-- 交易前持有有表决权股份比例（bps） -/
  prevRatio : Bps
  /-- 交易后持有有表决权股份比例（bps） -/
  currRatio : Bps
  /-- 是否为上市公司董事、监事或高级管理人员 -/
  isDirectorOrOfficer : Bool := false
  /-- 是否属于《证券法》规定的豁免情形（如证券公司包销余股或证监会规定豁免） -/
  isExempt : Bool := false
  deriving Repr, DecidableEq

/-! ## 第一部分：《证券法》第六十三条（权益变动披露与限权） -/

/-- 第六十三条第一款：首次达到或超过 5% 举牌线，触发 3 日内报告公告及禁买义务。 -/
def triggersFirst5PctDisclosure (inv : Investor) : Prop :=
  inv.prevRatio < pct5 ∧ inv.currRatio ≥ pct5 ∧ inv.isExempt = false

/-- 第六十三条第二款：已达 5% 后，持股比例每跨越一个 5% 整数倍台阶，触发报告公告与慢走禁买期。 -/
def triggersStep5PctDisclosure (inv : Investor) : Prop :=
  inv.prevRatio ≥ pct5 ∧ (inv.prevRatio / pct5 ≠ inv.currRatio / pct5) ∧ inv.isExempt = false

/-- 第六十三条第三款：已达 5% 后，持股比例每跨越一个 1% 整数倍台阶，触发次日通知与公告义务。 -/
def triggersStep1PctNotice (inv : Investor) : Prop :=
  inv.prevRatio ≥ pct5 ∧ (inv.prevRatio / pct1 ≠ inv.currRatio / pct1)

/-- 第六十三条第四款：违反第一、二款规定超比例买入的，买入后 36 个月内超比例部分不得行使表决权。 -/
structure OverbuyEvent where
  violatedArt63_1_or_2 : Bool
  monthsSincePurchase  : Nat
  excessShares         : Nat
  deriving Repr, DecidableEq

def votingRightsRestricted (ev : OverbuyEvent) : Prop :=
  ev.violatedArt63_1_or_2 = true ∧ ev.monthsSincePurchase < 36 ∧ ev.excessShares > 0

/-! ## 第二部分：《证券法》第六十五条（要约收购义务） -/

/-- 第六十五条第一款：持有有表决权股份达到 30% 时继续收购，触发要约收购义务。 -/
def triggersMandatoryTenderOffer (inv : Investor) (continuesAcquisition : Bool) : Prop :=
  inv.currRatio ≥ pct30 ∧ continuesAcquisition = true

/-! ## 第三部分：《证券法》第四十四条（短线交易归入权） -/

inductive TradeDirection
  | buy
  | sell
  deriving Repr, DecidableEq

structure ShortSwingCase where
  investor   : Investor
  firstDir   : TradeDirection
  secondDir  : TradeDirection
  /-- 两次交易间隔月数（不足 6 个月即满足“六个月内”） -/
  monthsDiff : Nat
  /-- 交易所得净收益（单位：分，正数表示有收益） -/
  profitCents : Int
  deriving Repr, DecidableEq

/-- 第四十四条第一款：是否属于受短线交易规制的特定主体（5% 以上股东或董监高，且非豁免）。 -/
def isShortSwingSubject (inv : Investor) : Prop :=
  (inv.prevRatio ≥ pct5 ∨ inv.isDirectorOrOfficer = true) ∧ inv.isExempt = false

/-- 第四十四条第一款：两次交易构成反向交易（先买后卖或先卖后买）。 -/
def isOppositeTrade (d1 d2 : TradeDirection) : Prop :=
  d1 ≠ d2

/-- 第四十四条第一款：触发短线交易收益归入权，公司董事会应当收回所得收益。 -/
def triggersShortSwingDisgorgement (c : ShortSwingCase) : Prop :=
  isShortSwingSubject c.investor ∧
  isOppositeTrade c.firstDir c.secondDir ∧
  c.monthsDiff < 6 ∧
  c.profitCents > 0

/-! ## 第四部分：核心合规性质的形式化定理证明 -/

/-- 定理 1：任意非豁免投资者从低于 5% 增持至 5% 及以上，必然触发第 63 条第 1 款举牌披露义务。 -/
theorem first_crossing_5pct_triggers_disclosure
    (inv : Investor)
    (hPrev : inv.prevRatio < pct5)
    (hCurr : inv.currRatio ≥ pct5)
    (hNotExempt : inv.isExempt = false) :
    triggersFirst5PctDisclosure inv := by
  exact ⟨hPrev, hCurr, hNotExempt⟩

/-- 定理 2（跨条款蕴含）：已达 5% 后，凡触发第 63 条第 2 款“每增减 5%”报告公告的，必然同时触发第 3 款“每增减 1%”通知公告。 -/
theorem step_5pct_implies_step_1pct
    (inv : Investor)
    (h : triggersStep5PctDisclosure inv) :
    triggersStep1PctNotice inv := by
  rcases h with ⟨hPrev, hNeq5, _⟩
  refine ⟨hPrev, ?_⟩
  intro hEq1
  apply hNeq5
  -- 因为 500 = 100 * 5，故 a / 500 = (a / 100) / 5
  have h1 : inv.prevRatio / pct5 = (inv.prevRatio / pct1) / 5 := by
    simp [pct5, pct1, Nat.div_div_eq_div_mul]
  have h2 : inv.currRatio / pct5 = (inv.currRatio / pct1) / 5 := by
    simp [pct5, pct1, Nat.div_div_eq_div_mul]
  rw [h1, h2, hEq1]

/-- 定理 3：持股达到或超过 30% 且继续收购的，必然触发第 65 条要约收购义务。 -/
theorem above_30pct_continuing_triggers_tender_offer
    (inv : Investor)
    (h30 : inv.currRatio ≥ pct30) :
    triggersMandatoryTenderOffer inv true := by
  exact ⟨h30, rfl⟩

/-- 定理 4：非豁免大股东在 6 个月内先买后卖获利，必然触发第 44 条短线交易归入权。 -/
theorem major_shareholder_buy_sell_disgorgement
    (inv : Investor)
    (hMajor : inv.prevRatio ≥ pct5)
    (hNotExempt : inv.isExempt = false)
    (m : Nat) (hm : m < 6)
    (p : Int) (hp : p > 0) :
    triggersShortSwingDisgorgement
      { investor := inv, firstDir := .buy, secondDir := .sell, monthsDiff := m, profitCents := p } := by
  refine ⟨⟨Or.inl hMajor, hNotExempt⟩, ?_, hm, hp⟩
  intro h
  cases h

/-- 定理 5（豁免保护）：证券公司因包销余股等依法豁免情形持股，不触发第 44 条短线交易归入权。 -/
theorem exempt_underwriter_no_disgorgement
    (c : ShortSwingCase)
    (hExempt : c.investor.isExempt = true) :
    ¬ triggersShortSwingDisgorgement c := by
  intro hTrig
  have hFalse : c.investor.isExempt = false := hTrig.1.2
  rw [hExempt] at hFalse
  cases hFalse

/-- 定理 6：违反第 63 条第 1、2 款超比例买入且在 36 个月内的，对超比例股份必然受限不得行使表决权。 -/
theorem illegal_overbuy_restricted_36m
    (ev : OverbuyEvent)
    (hViol : ev.violatedArt63_1_or_2 = true)
    (hTime : ev.monthsSincePurchase < 36)
    (hShares : ev.excessShares > 0) :
    votingRightsRestricted ev := by
  exact ⟨hViol, hTime, hShares⟩

/-! ## 第五部分：可执行合规判定函数（用于具体案例演示） -/

def checkFirst5Pct (inv : Investor) : Bool :=
  inv.prevRatio < pct5 && inv.currRatio ≥ pct5 && !inv.isExempt

def checkStep5Pct (inv : Investor) : Bool :=
  inv.prevRatio ≥ pct5 && (inv.prevRatio / pct5 != inv.currRatio / pct5) && !inv.isExempt

def checkStep1Pct (inv : Investor) : Bool :=
  inv.prevRatio ≥ pct5 && (inv.prevRatio / pct1 != inv.currRatio / pct1)

def checkTenderOffer (inv : Investor) (continuesAcquisition : Bool) : Bool :=
  inv.currRatio ≥ pct30 && continuesAcquisition

def checkShortSwing (c : ShortSwingCase) : Bool :=
  (c.investor.prevRatio ≥ pct5 || c.investor.isDirectorOrOfficer) &&
  !c.investor.isExempt &&
  (c.firstDir != c.secondDir) &&
  c.monthsDiff < 6 &&
  c.profitCents > 0

end SinoLex