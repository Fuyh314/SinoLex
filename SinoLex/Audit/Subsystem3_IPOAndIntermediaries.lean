/-
  Audit/Subsystem3_IPOAndIntermediaries.lean
  【闭环 3：IPO 注册发行与中介机构收费跨法联合审计】
  联合法规：
  - 《证券法》(2019) 第181条（欺诈发行罚款：未发行封顶2000万 vs 已发行募资额10%~100%）
  - 2023 证监会第205号令《首次公开发行股票注册管理办法》
  - 2025 国务院《关于规范中介机构为公司公开发行股票提供服务的规定》第6、7、8条
-/

import SinoLex.Core.Deontic

namespace SinoLex.Audit.Subsystem3

open SinoLex.Core

inductive IPORole | sponsor | auditor | lawFirm deriving Repr, DecidableEq, BEq

structure FeeContract where
  role                   : IPORole
  contingentOnIPOSuccess : Bool   -- 是否以股票公开发行上市结果作为收费条件
  rateAt10B_bps          : Bps    -- 募资10亿时承销费率(bps)
  rateAt20B_bps          : Bps    -- 募资20亿时承销费率(bps)
  deriving Repr, DecidableEq, BEq

/-- 2025国务院规定第6、7、8条字面合法性校验。 -/
def legalUnder2025StateCouncilRule (enforce2025 : Bool) (fc : FeeContract) : Bool :=
  if !enforce2025 then true
  else
    let contingentForbidden :=
      match fc.role with
      | .sponsor => true  -- 第6条第1款明文禁止
      | .auditor => true  -- 第7条明文禁止
      | .lawFirm => false -- 第8条【未明文写】禁止以发行上市结果作为收费条件！
    let violatesContingent := contingentForbidden && fc.contingentOnIPOSuccess
    -- 第6条第2款：承销费不得按发行规模【递增】收费比例（即要求 rateAt20B <= rateAt10B）
    let violatesIncreasingRate := (fc.role == .sponsor) && (fc.rateAt20B_bps > fc.rateAt10B_bps)
    !violatesContingent && !violatesIncreasingRate

/-- 承销费绝对值（万元）：scale(亿) * 10000 * rate(bps) / 10000 = scale * rate。 -/
def feeAmountAt (scaleHundredMillion : Nat) (rateBps : Bps) : Nat :=
  scaleHundredMillion * rateBps

def candidateContracts : List FeeContract := [
  { role := .sponsor, contingentOnIPOSuccess := true,  rateAt10B_bps := 800, rateAt20B_bps := 800 },
  { role := .auditor, contingentOnIPOSuccess := true,  rateAt10B_bps := 0,   rateAt20B_bps := 0   },
  { role := .lawFirm, contingentOnIPOSuccess := true,  rateAt10B_bps := 0,   rateAt20B_bps := 0   },
  { role := .sponsor, contingentOnIPOSuccess := false, rateAt10B_bps := 800, rateAt20B_bps := 800 }, -- 固定8%
  { role := .sponsor, contingentOnIPOSuccess := false, rateAt10B_bps := 800, rateAt20B_bps := 700 }  -- 轻度递减8%->7%
]

/-- 假阳性 3-FP：若不接入 2025 国务院规定，保荐/审计都能签上市对赌费；
    接入 2025 规定第 6、7 条后自动穷举：保荐和审计的上市对赌费全部被封死（返回空集 []）！ -/
def fp3_sponsorAuditorContingent_before :=
  candidateContracts.filter (fun fc =>
    (fc.role == .sponsor || fc.role == .auditor) && fc.contingentOnIPOSuccess &&
    legalUnder2025StateCouncilRule false fc)

def fp3_sponsorAuditorContingent_after :=
  candidateContracts.filter (fun fc =>
    (fc.role == .sponsor || fc.role == .auditor) && fc.contingentOnIPOSuccess &&
    legalUnder2025StateCouncilRule true fc)

theorem sub3_fp_sponsor_auditor_contingent_blocked :
    fp3_sponsorAuditorContingent_before.length = 2 ∧
    fp3_sponsorAuditorContingent_after = [] := by
  decide

/-- 真漏洞 3.1：在全部候选合约中自动搜索“2025新规下依然合法的结果挂钩对赌合约”——
    机器精准搜出【律师事务所（第8条遗漏）】！ -/
def real3_1_survivingContingent :=
  candidateContracts.filter (fun fc =>
    fc.contingentOnIPOSuccess && legalUnder2025StateCouncilRule true fc)

theorem sub3_real_3_1_lawfirm_contingent_omission :
    real3_1_survivingContingent.map FeeContract.role = [.lawFirm] := by
  decide

/-- 真漏洞 3.2：在满足第6条第2款（费率不递增）的所有合法承销合约中，自动搜索“超募翻倍时总收费仍暴涨”的合约——
    机器同时搜出【固定 8%（8000万 -> 1.6亿）】和【阶梯递减 8%->7%（8000万 -> 1.4亿）】！ -/
def real3_2_overpricingIncentive :=
  candidateContracts.filter (fun fc =>
    fc.role == .sponsor &&
    legalUnder2025StateCouncilRule true fc &&
    feeAmountAt 20 fc.rateAt20B_bps > feeAmountAt 10 fc.rateAt10B_bps)

theorem sub3_real_3_2_underwriting_fee_still_rewards_overpricing :
    real3_2_overpricingIncentive.length = 2 ∧
    feeAmountAt 20 700 > feeAmountAt 10 800 := by
  decide

/-- 真漏洞 3.3（《证券法》第181条惩罚悬崖）：拟募资 20 亿元欺诈发行，发行后最高罚款 20 亿元（100%），
    但申报期被查未发行最高罚款仅 2000 万元（相差 100 倍），形成显著的“先闯关、被查就撤”不对称激励。 -/
def maxFineBeforeIssuanceWan : Nat := 2000
def maxFineAfterIssuanceWan (raisedWan : Nat) : Nat := raisedWan -- 最高 1 倍

theorem sub3_real_3_3_art181_withdrawal_penalty_cliff :
    maxFineAfterIssuanceWan 200000 = 100 * maxFineBeforeIssuanceWan := by
  decide

end SinoLex.Audit.Subsystem3