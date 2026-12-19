module

public import Aporilume.Inertia
public import Aporilume.Trace
import Mathlib.Tactic.Linarith

/-! Joint capacity refinement of the fixed-trace bound. -/
open Finset
public section
namespace Aporilume.Bridge

/-- The diagonal decomposition and the exceptional count are inputs. The column
caps and the intersection window are derived, for any threshold (including ties). -/
theorem aggregate_trace {α β : Type} [DecidableEq α]
    (S : Finset α) (B : Finset β) (F : Finset (Finset α))
    (v : α → ℝ) (p : α → β → ℝ) (a : β → ℝ) (z : Finset α → ℝ)
    (m k : ℕ) (C η θ ε : ℝ) (hm : m < S.card) (hk : k ≤ S.card)
    (count : (S.filter fun i => v i < -(k : ℝ)*ε).card ≤ m)
    (sets : ∀ I ∈ F, I ⊆ S ∧ I.card = k)
    (hz : ∑ I ∈ F, z I = 0) (hp : ∑ I ∈ F, max (z I) 0 ≤ ε)
    (nn : ∀ i ∈ S, ∀ b ∈ B, 0 ≤ p i b)
    (rows : ∀ i ∈ S, ∑ b ∈ B, p i b = 1)
    (cols : ∀ b ∈ B, ∑ i ∈ S, p i b ≤ 1)
    (diag : ∀ i ∈ S, v i = C + 2*(∑ b ∈ B, p i b*a b) +
      2*η*(∑ I ∈ F, if i ∈ I then z I else 0)) :
    -(∑ i ∈ S, v i) + m*C + 2*(m*θ + ∑ b ∈ B, min 0 (a b-θ)) ≤
      (2*((min k m : ℕ) - ((k+m-S.card : ℕ) : ℝ))*|η| + ((S.card-m : ℕ) : ℝ)*k)*ε := by
  let D := -(m*C + 2*(m*θ + ∑ b ∈ B, min 0 (a b-θ)))
  let l : ℝ := ↑(k+m-S.card : ℕ)
  let u : ℝ := ↑(min k m)
  suffices h : -(∑ i ∈ S, v i) - D ≤ (2*(u-l)*|η| + ((S.card-m : ℕ) : ℝ)*k)*ε by
    simpa only [D, sub_neg_eq_add, add_assoc] using h
  apply Trace.aggregate S v m D (2*(u-l)*|η|) k ε hm count
  intro J sub size
  let f := fun b => ∑ i ∈ J, p i b
  have cap := Trace.capacity B a f θ m
    (fun b hb => sum_nonneg fun i hi => nn i (sub hi) b hb)
    (fun b hb => le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun i hi _ => nn i hi b hb)) (cols b hb)) (by
        unfold f
        rw [sum_comm, sum_congr rfl (fun i hi => rows i (sub hi)), sum_const, size]
        simp)
  let c := fun I : Finset α => ((J ∩ I).card : ℝ)
  have bounds (I) (hi : I ∈ F) : l ≤ c I ∧ c I ≤ u := by
    obtain ⟨inc, h⟩ := sets I hi
    have h₁ := card_le_card (union_subset sub inc)
    have h₂ := card_union_add_card_inter J I
    have h₃ := card_le_card (show J ∩ I ⊆ J from inter_subset_left)
    have h₄ := card_le_card (show J ∩ I ⊆ I from inter_subset_right)
    unfold l c u
    constructor <;> norm_cast <;> omega
  have hu : l ≤ u := by
    unfold l u
    norm_cast
    omega
  have upper := Inertia.balanced F z c l u ε hz hp hu bounds
  have lower := Inertia.balanced F z (fun I => -c I) (-u) (-l) ε hz hp (neg_le_neg hu)
    (fun I hi => ⟨neg_le_neg (bounds I hi).2, neg_le_neg (bounds I hi).1⟩)
  simp only [mul_neg, sum_neg_distrib] at lower
  have err := mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨show -((u-l)*ε) ≤ ∑ I ∈ F, z I*c I by linarith only [lower], upper⟩) (abs_nonneg η)
  rw [← abs_mul] at err
  have cost : (∑ i ∈ J, ∑ b ∈ B, p i b*a b) = ∑ b ∈ B, f b*a b := by
    rw [sum_comm]; simp only [f, sum_mul]
  have inc : (∑ i ∈ J, ∑ I ∈ F, if i ∈ I then z I else 0) = ∑ I ∈ F, z I*c I := by
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [sum_congr rfl (fun i hi => diag i (sub hi))]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, size, ← mul_sum, cost, inc]
  unfold D
  linarith only [cap, (abs_le.mp err).1]

#print axioms aggregate_trace
end Aporilume.Bridge
