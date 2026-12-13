/-
  Audit/Subsystem4_FraudRemedies.lean
  【闭环 4：欺诈追责、责令回购、行政罚款与投资者赔付资金池联合审计】
  联合法规：
  - 《证券法》(2019) 第85、93、181、220条（虚假陈述连带赔偿、欺诈发行罚款、民事优先原则）
  - 最高法《证券市场虚假陈述侵权民事赔偿若干规定》(2022) 第12条（交易因果关系切断抗辩）
  - 证监会第216号令《欺诈发行上市股票责令回购实施办法》(2023) 第2、3、4条
-/

import SinoLex.Core.Deontic
import SinoLex.Core.Search

namespace SinoLex.Audit.Subsystem4

open SinoLex.Core
open SinoLex.Core.Search

structure RemedyPoolState where
  cashPool               : Nat   -- 发行人及实控人剩余可偿付资金（万元）
  adminFineOwed          : Nat   -- 行政罚款（万元）
  holderClaim            : Nat   -- 回购时仍持股的受损股民应得额（万元）
  soldInvestorClaim      : Nat   -- 暴跌后已割肉止损的受损股民应得民事赔偿额（万元）
  paidAdminFine          : Nat
  paidHolders            : Nat
  paidSoldInvestors      : Nat
  obviouslyUnableToBuy   : Bool  -- 第216号令第2条但书：明显不具备回购能力
  enforceArt220CivilFirst : Bool -- 是否开启《证券法》第220条民事优先原则
  deriving Repr, DecidableEq, BEq

inductive RemedyAction
  | payAdminFineFirst          -- 先缴行政罚款（受第220条约束）
  | executeOrder216Buyback     -- 执行第216号令责令回购（仅赔付仍持股者！）
  | paySoldInvestorCivilSuit   -- 已割肉投资者通过民事诉讼获赔
  | hollowOutAssets            -- 实控人事前转移掏空资产致“明显不具备回购能力”
  deriving Repr, DecidableEq, BEq

def stepRemedy (s : RemedyPoolState) (act : RemedyAction) : Option RemedyPoolState :=
  match act with
  | .payAdminFineFirst =>
    if s.adminFineOwed == 0 || s.cashPool == 0 then none
    -- 《证券法》第220条：若资金不足以覆盖全部民事赔偿+罚款，不得优先缴罚款！
    else if s.enforceArt220CivilFirst && (s.cashPool < s.adminFineOwed + s.holderClaim + s.soldInvestorClaim) then none
    else
      let pay := min s.cashPool s.adminFineOwed
      some { s with
        cashPool := s.cashPool - pay
        adminFineOwed := s.adminFineOwed - pay
        paidAdminFine := s.paidAdminFine + pay
      }

  | .executeOrder216Buyback =>
    -- 第216号令第2条：明显不具备回购能力则豁免责令回购
    if s.obviouslyUnableToBuy || s.holderClaim == 0 || s.cashPool == 0 then none
    else
      let pay := min s.cashPool s.holderClaim
      some { s with
        cashPool := s.cashPool - pay
        holderClaim := s.holderClaim - pay
        paidHolders := s.paidHolders + pay
      }

  | .paySoldInvestorCivilSuit =>
    if s.soldInvestorClaim == 0 || s.cashPool == 0 then none
    else
      let pay := min s.cashPool s.soldInvestorClaim
      some { s with
        cashPool := s.cashPool - pay
        soldInvestorClaim := s.soldInvestorClaim - pay
        paidSoldInvestors := s.paidSoldInvestors + pay
      }

  | .hollowOutAssets =>
    if s.obviouslyUnableToBuy then none
    else some { s with cashPool := 10, obviouslyUnableToBuy := true }

abbrev bfsRemedy (acts : List RemedyAction) (init : RemedyPoolState) (goal : RemedyPoolState → Bool) (depth : Nat)
    : Option (List RemedyAction × RemedyPoolState) :=
  bfsFind stepRemedy acts init goal depth

def initFraudPool (withArt220 : Bool) : RemedyPoolState := {
  cashPool := 10000          -- 仅剩 1 亿资金
  adminFineOwed := 10000     -- 行政罚款 1 亿
  holderClaim := 10000       -- 仍持股股民索赔 1 亿
  soldInvestorClaim := 10000 -- 已割肉股民同样受损 1 亿
  paidAdminFine := 0, paidHolders := 0, paidSoldInvestors := 0
  obviouslyUnableToBuy := false
  enforceArt220CivilFirst := withArt220
}

/-- 假阳性 4-FP（忽略《证券法》第220条民事优先）：
    单看第181条罚款，机器搜出“行政罚款先拿走全部1亿、股民拿0元”；
    接入第220条后重搜，行政罚款抢先抽干现金池的路径彻底消失（返回 none）！ -/
def fp4_noArt220 :=
  bfsRemedy [.payAdminFineFirst] (initFraudPool false)
    (fun s => s.paidAdminFine == 10000 && s.cashPool == 0) 2

def fp4_withArt220 :=
  bfsRemedy [.payAdminFineFirst] (initFraudPool true)
    (fun s => s.paidAdminFine == 10000 && s.cashPool == 0) 2

theorem sub4_fp_admin_fine_crowdout_blocked_by_art220 :
    fp4_noArt220.isSome = true ∧ fp4_withArt220 = none := by
  decide

/-- 真漏洞 4.1：即便严格遵守《证券法》第220条（行政罚款无法插队），
    第216号令仅向“回购时仍持股者”发要约，导致仍持股者合法领走全部 1 亿现金，
    同样受损的“已割肉中小投资者”资金池清零、获赔 0 元！ -/
def real4_1_soldCrowdout :=
  bfsRemedy [.payAdminFineFirst, .executeOrder216Buyback, .paySoldInvestorCivilSuit] (initFraudPool true)
    (fun s => s.paidHolders == 10000 && s.soldInvestorClaim == 10000 && s.cashPool == 0 && s.paidSoldInvestors == 0) 2

theorem sub4_real_4_1_buyback_crowds_out_sold_investors :
    (real4_1_soldCrowdout.map Prod.fst) = some [.executeOrder216Buyback] := by
  decide

/-- 真漏洞 4.2（空壳免责悖论）：掏空资产触发“明显不具备回购能力”后，
    第216号令责令回购直接失效（返回 none），越恶性的空壳造假越免于回购！ -/
def real4_2_hollowEscape :=
  bfsRemedy [.hollowOutAssets] (initFraudPool true)
    (fun s => s.obviouslyUnableToBuy && (stepRemedy s .executeOrder216Buyback).isNone) 2

theorem sub4_real_4_2_hollow_issuer_escapes_buyback :
    (real4_2_hollowEscape.map Prod.fst) = some [.hollowOutAssets] := by
  decide

/-- 真漏洞 4.3（2022《虚假陈述司法解释》第12条第(三)项因果关系切断抗辩边界）：
    若发行人财报造假同时又抛出重大资产重组公告吸引散户买入，被告可援引第12条(三)主张交易因果关系切断。 -/
structure CausationCase where
  hasFinancialFraud    : Bool
  hasConcurrentMnaNews : Bool
  buyerInfluencedByMna : Bool
  deriving Repr, DecidableEq, BEq

def defendantCanCutCausationArt12_3 (c : CausationCase) : Bool :=
  c.hasConcurrentMnaNews && c.buyerInfluencedByMna

theorem sub4_real_4_3_art12_causation_escape_defense :
    ∃ c : CausationCase, c.hasFinancialFraud = true ∧ defendantCanCutCausationArt12_3 c = true := by
  exact ⟨{ hasFinancialFraud := true, hasConcurrentMnaNews := true, buyerInfluencedByMna := true }, rfl, rfl⟩

end SinoLex.Audit.Subsystem4