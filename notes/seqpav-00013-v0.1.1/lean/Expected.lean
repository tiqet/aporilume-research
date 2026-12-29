import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Expected statements, written before the implementation was opened

Positions count from 0. `hits` looks strictly before the position.
-/

open Finset Filter Topology

namespace Expected

variable {V C : Type*} [Fintype V] [DecidableEq C] {h : ℕ}

/-- Approved winners strictly before position `t`. -/
def hits (A : V → Finset C) (c : Fin h → C) (t : ℕ) (i : V) : ℕ :=
  #{s : Fin h | s.val < t ∧ c s ∈ A i}

/-- Score of any name `a` just before position `t`. -/
noncomputable def score (w : V → ℝ) (A : V → Finset C) (c : Fin h → C) (t : ℕ) (a : C) : ℝ :=
  ∑ i, if a ∈ A i then w i / (1 + (hits A c t i : ℝ)) else 0

/-- Distinct choices, and each weakly beats every name of `C` not chosen before it. -/
def Legal (w : V → ℝ) (A : V → Finset C) (c : Fin h → C) : Prop :=
  Function.Injective c ∧
    ∀ t : Fin h, ∀ a : C, (∀ s : Fin h, s < t → c s ≠ a) →
      score w A c t a ≤ score w A c t (c t)

/-- L3. No positivity of scores, no tie rule, no exhaustion of `C`, `C` need not be finite. -/
def UniformBound : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq C] (h : ℕ) (w : V → ℝ) (A : V → Finset C)
    (c : Fin h → C), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → Legal w A c →
    ∀ t : Fin h, t.val + 1 = h → (h : ℝ) * score w A c t (c t) ≤ 13 / 3 * ∑ i, w i

/-- Janson's score of label `j` when label `k` is next, for ballot masses `x`. -/
noncomputable def lpScore (x : Finset (Fin h) → ℝ) (k j : Fin h) : ℝ :=
  ∑ S : Finset (Fin h), if j ∈ S then x S / (1 + (#{s ∈ S | s < k} : ℝ)) else 0

/-- Janson (7.25)–(7.32) for `h` labels in election order, blank mass fixed to zero. -/
def Feasible (x : Finset (Fin h) → ℝ) : Prop :=
  (∀ S, 0 ≤ x S) ∧ x ∅ = 0 ∧ (∀ k j : Fin h, k < j → lpScore x k j ≤ lpScore x k k) ∧
    ∀ k : Fin h, 1 ≤ lpScore x k k

def masses (h : ℕ) : Set ℝ := {m | ∃ x : Finset (Fin h) → ℝ, Feasible x ∧ ∑ S, x S = m}

noncomputable def alpha (h : ℕ) : ℝ := sInf (masses h)

/-- L4 and L5. -/
def Threshold : Prop := ∀ h : ℕ, 1 ≤ h → ∀ x : Finset (Fin h) → ℝ, Feasible x →
  3 * (h : ℝ) ≤ 13 * ∑ S, x S
def Nonempty' : Prop := ∀ h : ℕ, 1 ≤ h → (masses h).Nonempty
def LowerRatio : Prop := ∀ h : ℕ, 1 ≤ h → 3 / 13 ≤ alpha h / h
def NoZeroLimit : Prop := ¬ Tendsto (fun h : ℕ => alpha h / h) atTop (𝓝 0)

end Expected
