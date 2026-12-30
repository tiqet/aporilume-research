import Expected

/-! Expected conclusions expressed using Expected.lean. -/

open Finset Filter Topology

namespace Expected

/-- T1. Every finite electorate, every candidate type, every legal order and tie, last winner. -/
def UniformTwo : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq C] (h : ℕ) (w : V → ℝ) (A : V → Finset C)
    (c : Fin h → C), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → Legal w A c →
    ∀ t : Fin h, t.val + 1 = h → (h : ℝ) * score w A c t (c t) ≤ 2 * ∑ i, w i

/-- T2. Every feasible point of Janson's program has mass at least half its length. -/
def ThresholdTwo : Prop := ∀ h : ℕ, 1 ≤ h → ∀ x : Finset (Fin h) → ℝ, Feasible x →
  (h : ℝ) ≤ 2 * ∑ S, x S

/-- T3. The ratio at every positive length, for the infimum of the same nonempty set. -/
def HalfRatio : Prop := ∀ h : ℕ, 1 ≤ h → 1 / 2 ≤ alpha h / h

/-- What T3 is for: no limit of the ratio lies below one half. -/
def LimitHalf : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ => alpha n / n) atTop (𝓝 L) → 1 / 2 ≤ L

end Expected
