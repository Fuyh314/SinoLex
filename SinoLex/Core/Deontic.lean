/-
  Core/Deontic.lean
  法律形式化审计框架基础底座：
  - 精确比例（基点 Bps）
  - 法律位阶体系（依据《中华人民共和国立法法》）
  - 道义逻辑（义务 / 禁止 / 许可）与规范冲突判定
-/

namespace SinoLex.Core

/-- 比例（单位：基点 bps，10000 = 100%）。避免浮点数精度误差。 -/
abbrev Bps := Nat

def pct1  : Bps := 100
def pct2  : Bps := 200
def pct5  : Bps := 500
def pct30 : Bps := 3000

/-- 中国大陆法律位阶（数值越大效力越高）。 -/
inductive LegalRank
  | selfRegulatoryRule   -- 交易所/协会自律规则
  | departmentRule       -- 国务院部门规章（如证监会令）
  | adminRegulation      -- 行政法规（国务院条例）
  | nationalLaw          -- 法律（全国人大及其常委会）
  | constitution         -- 宪法
  deriving Repr, DecidableEq

def LegalRank.level : LegalRank → Nat
  | .selfRegulatoryRule => 1
  | .departmentRule     => 2
  | .adminRegulation    => 3
  | .nationalLaw        => 4
  | .constitution       => 5

/-- 下位法豁免上位法是否合法：仅当上位法存在明文授权接口时合法。 -/
def isValidLowerRankExemption (upper lower : LegalRank) (upperHasDelegationClause : Bool) : Prop :=
  lower.level < upper.level → upperHasDelegationClause = true

/-- 道义模态：对某一行为的规范评价。 -/
inductive DeonticStatus
  | obligatory  -- 应当
  | forbidden   -- 不得
  | permitted   -- 可以/未禁止
  deriving Repr, DecidableEq

/-- 两个规范在同一事实状态下构成直接冲突（一方要求“应当”，另一方要求“不得”）。 -/
def NormConflict (s1 s2 : DeonticStatus) : Prop :=
  (s1 = .obligatory ∧ s2 = .forbidden) ∨ (s1 = .forbidden ∧ s2 = .obligatory)

end SinoLex.Core