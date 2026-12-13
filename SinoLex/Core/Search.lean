/-
  Core/Search.lean
  通用有界状态空间探索引擎（Bounded BFS Explorer）及其 Lean 4 正确性证明。

  核心保证（theorem `bfsFind_sound`）：
  只要 `bfsFind step actions init goal maxDepth` 返回 `some (trace, finalState)`，
  Lean 4 内核即在数学上保证：
  1. 从初始状态 `init` 沿动作序列 `trace` 逐步执行 `step` 的每一步均合法并到达 `finalState`；
  2. 终态 `finalState` 满足目标谓词 `goal finalState = true`。
-/

namespace SinoLex.Core.Search

/-- 沿动作轨迹逐步执行状态转移；若任一步非法（返回 `none`），则整条轨迹非法。 -/
def runTrace {S A : Type} (step : S → A → Option S) (s : S) : List A → Option S
  | []      => some s
  | a :: as =>
    match step s a with
    | none    => none
    | some s' => runTrace step s' as

theorem runTrace_nil {S A : Type} (step : S → A → Option S) (s : S) :
    runTrace step s [] = some s := rfl

theorem runTrace_append {S A : Type} (step : S → A → Option S) (s : S)
    (t1 t2 : List A) :
    runTrace step s (t1 ++ t2) =
      match runTrace step s t1 with
      | none    => none
      | some s' => runTrace step s' t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, runTrace]
    cases step s a with
    | none    => rfl
    | some s' => exact ih s'

theorem runTrace_snoc {S A : Type} (step : S → A → Option S) (s s1 s2 : S)
    (tr : List A) (a : A)
    (h1 : runTrace step s tr = some s1)
    (h2 : step s1 a = some s2) :
    runTrace step s (tr ++ [a]) = some s2 := by
  rw [runTrace_append, h1]
  simp [runTrace, h2]

/-- 扩展单层 BFS 前沿节点。 -/
def expandFrontier {S A : Type} (step : S → A → Option S) (actions : List A)
    (frontier : List (List A × S)) : List (List A × S) :=
  frontier.foldl (fun acc (tr, st) =>
    actions.foldl (fun acc2 act =>
      match step st act with
      | some st' => (tr ++ [act], st') :: acc2
      | none     => acc2
    ) acc
  ) []

/-- BFS 主循环（按燃料 `fuel` 递减，保证可终止且可用于内核 `decide` 计算）。 -/
def bfsLoop {S A : Type} (step : S → A → Option S) (actions : List A)
    (goal : S → Bool) : Nat → List (List A × S) → Option (List A × S)
  | 0, _ => none
  | fuel + 1, frontier =>
    match frontier.find? (fun p => goal p.2) with
    | some hit => some hit
    | none =>
      let nextFrontier := expandFrontier step actions frontier
      if nextFrontier.isEmpty then none
      else bfsLoop step actions goal fuel nextFrontier

/-- 在最大步数 `maxDepth` 内执行广度优先搜索，寻找满足 `goal` 的最短合法动作轨迹。 -/
def bfsFind {S A : Type} (step : S → A → Option S) (actions : List A)
    (init : S) (goal : S → Bool) (maxDepth : Nat) : Option (List A × S) :=
  bfsLoop step actions goal (maxDepth + 1) [([], init)]

private theorem expandOne_preserves {S A : Type} (step : S → A → Option S) (init : S)
    (actions : List A) (tr : List A) (st : S) (acc : List (List A × S))
    (hSt : runTrace step init tr = some st)
    (hAcc : ∀ p ∈ acc, runTrace step init p.1 = some p.2) :
    ∀ p ∈ actions.foldl (fun acc2 act =>
      match step st act with
      | some st' => (tr ++ [act], st') :: acc2
      | none     => acc2) acc,
      runTrace step init p.1 = some p.2 := by
  induction actions generalizing acc with
  | nil => exact hAcc
  | cons a as ih =>
    simp only [List.foldl_cons]
    cases hStep : step st a with
    | none =>
      exact ih acc hAcc
    | some st' =>
      apply ih ((tr ++ [a], st') :: acc)
      intro p hp
      cases hp with
      | head => exact runTrace_snoc step init st st' tr a hSt hStep
      | tail _ hIn => exact hAcc p hIn

private theorem expandFrontier_preserves {S A : Type} (step : S → A → Option S) (init : S)
    (actions : List A) (frontier : List (List A × S))
    (hFr : ∀ p ∈ frontier, runTrace step init p.1 = some p.2) :
    ∀ p ∈ expandFrontier step actions frontier, runTrace step init p.1 = some p.2 := by
  unfold expandFrontier
  suffices h : ∀ (l acc : List (List A × S)),
      (∀ p ∈ l, runTrace step init p.1 = some p.2) →
      (∀ p ∈ acc, runTrace step init p.1 = some p.2) →
      ∀ p ∈ l.foldl (fun acc (tr, st) =>
        actions.foldl (fun acc2 act =>
          match step st act with
          | some st' => (tr ++ [act], st') :: acc2
          | none     => acc2) acc) acc,
        runTrace step init p.1 = some p.2 by
    exact h frontier [] hFr (fun _ hMem => by cases hMem)
  intro l
  induction l with
  | nil => intro acc _ hAcc; exact hAcc
  | cons hd tl ih =>
    intro acc hL hAcc
    simp only [List.foldl_cons]
    apply ih
    · intro p hp; exact hL p (List.mem_cons_of_mem hd hp)
    · exact expandOne_preserves step init actions hd.1 hd.2 acc
        (hL hd (List.mem_cons_self ..)) hAcc

private theorem bfsLoop_sound {S A : Type} (step : S → A → Option S) (actions : List A)
    (init : S) (goal : S → Bool) :
    ∀ (fuel : Nat) (frontier : List (List A × S)) (tr : List A) (st : S),
      (∀ p ∈ frontier, runTrace step init p.1 = some p.2) →
      bfsLoop step actions goal fuel frontier = some (tr, st) →
      runTrace step init tr = some st ∧ goal st = true
  | 0, _, _, _, _, h => by simp [bfsLoop] at h
  | fuel + 1, frontier, tr, st, hFr, h => by
    unfold bfsLoop at h
    cases hFind : frontier.find? (fun p => goal p.2) with
    | some hit =>
      rw [hFind] at h
      have hMem : hit ∈ frontier := List.mem_of_find?_eq_some hFind
      have hGoal := List.find?_some hFind
      injection h with hEq
      subst hEq
      exact ⟨hFr (tr, st) hMem, hGoal⟩
    | none =>
      rw [hFind] at h
      dsimp only at h
      split at h
      · cases h
      · exact bfsLoop_sound step actions init goal fuel
          (expandFrontier step actions frontier) tr st
          (expandFrontier_preserves step init actions frontier hFr) h

/-- **BFS 搜索引擎核心正确性定理（Kernel-Verified Soundness）**：
    任何由 `bfsFind` 自动搜索出的反例路径，均严格可由初始状态经合法单步转移到达，且满足目标谓词。 -/
theorem bfsFind_sound {S A : Type} (step : S → A → Option S) (actions : List A)
    (init : S) (goal : S → Bool) (maxDepth : Nat) (tr : List A) (st : S)
    (h : bfsFind step actions init goal maxDepth = some (tr, st)) :
    runTrace step init tr = some st ∧ goal st = true := by
  apply bfsLoop_sound step actions init goal (maxDepth + 1) [([], init)] tr st _ h
  intro p hp
  cases hp with
  | head => rfl
  | tail _ hNil => cases hNil

end SinoLex.Core.Search
