import Expected2
import Bridge
import Examples
import Aporilume.SeqPAV.Two

/-! My statements of `Expected2.lean`, derived from the three exports through the two-way
P7 bridge. Nothing below uses the potential, the reserve or any private lemma. -/

open Finset Filter Topology

namespace Bridge2

open Aporilume

theorem uniformTwo : Expected.UniformTwo := by
  intro V C _ _ h w A c nonneg pos legal t last
  have hh : 0 < h := by omega
  let E : SeqPAV.Election V C := ⟨A, w, nonneg⟩
  have key := SeqPAV.uniform_two ((Bridge.legal_iff hh E c).mpr ⟨pos, legal⟩)
  have e : h - 1 = t.val := by omega
  unfold SeqPAV.gain at key
  rw [e, Bridge.score_eq hh E c _ t.isLt.le, Bridge.extend_eq hh] at key
  exact key

theorem thresholdTwo : Expected.ThresholdTwo :=
  fun _ hh x f => SeqPAV.threshold_two hh ((Bridge.feasible_iff x).mpr f)

theorem halfRatio : Expected.HalfRatio := fun _ hh => Bridge.alpha_eq ▸ SeqPAV.alpha_half hh

theorem limitHalf : Expected.LimitHalf := fun _ lim =>
  ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun _ hn => halfRatio _ hn)

/-- If Janson's minimum is attained at a size, it satisfies the same ratio. -/
theorem half_of_least (h : ℕ) (hh : 1 ≤ h) (a : ℝ) (least : IsLeast (Expected.masses h) a) :
    1 / 2 ≤ a / h := by
  have := halfRatio h hh
  rwa [Expected.alpha, least.csInf_eq] at this

/-- T1 does not depend on the universes of voters and names. -/
theorem any_universe.{u, v} {V : Type u} {C : Type v} [Fintype V] [DecidableEq C]
    {E : SeqPAV.Election V C} {c : ℕ → C} {h : ℕ} (run : SeqPAV.Legal E c h) :
    (h : ℝ) * SeqPAV.gain E c (h - 1) ≤ 2 * SeqPAV.mass E := SeqPAV.uniform_two run

/-- P7's constant follows, so the new statement is at least as strong. -/
theorem old_from_new {V C : Type*} [Fintype V] [DecidableEq C] {E : SeqPAV.Election V C}
    {c : ℕ → C} {h : ℕ} (run : SeqPAV.Legal E c h) :
    (h : ℝ) * SeqPAV.gain E c (h - 1) ≤ 13 / 3 * SeqPAV.mass E := by
  have := SeqPAV.uniform_two run
  linarith [run.positive]

/-- Not vacuous, and the factor 1 would be false: a legal run with h * last = 9/8 * mass. -/
theorem factor_one_false : ¬ ∀ (V C : Type) [Fintype V] [DecidableEq C] (h : ℕ) (w : V → ℝ)
    (A : V → Finset C) (c : Fin h → C), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → Expected.Legal w A c →
    ∀ t : Fin h, t.val + 1 = h → (h : ℝ) * Expected.score w A c t (c t) ≤ 1 * ∑ i, w i := by
  intro bad
  have := bad (Fin 4) (Fin 3) 3 Examples.w Examples.A Examples.first
    (fun _ => by unfold Examples.w; norm_num) (by simp [Examples.w])
    Examples.legal_first 2 rfl
  change (3 : ℝ) * Expected.score Examples.w Examples.A Examples.first 2 2 ≤ _ at this
  rw [Examples.gains_first.2.2] at this
  norm_num [Examples.w] at this

end Bridge2

#print axioms Bridge2.uniformTwo
#print axioms Bridge2.thresholdTwo
#print axioms Bridge2.halfRatio
#print axioms Bridge2.limitHalf
#print axioms Bridge2.half_of_least
#print axioms Bridge2.any_universe
#print axioms Bridge2.old_from_new
#print axioms Bridge2.factor_one_false
