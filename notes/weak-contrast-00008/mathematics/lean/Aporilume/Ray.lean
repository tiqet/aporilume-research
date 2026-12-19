module

import all Aporilume.Interior
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-cardinality cuts for the weak-contrast problem. The weights may be
signed; for the spectral application take `w i j = (B i j)^2` with flat diagonal. -/
open Finset
public section
noncomputable section
namespace Aporilume.Ray
variable {α : Type} [DecidableEq α]

/-- Each crossing edge is counted once, from the selected side. -/
def cut (w : α → α → ℝ) (S T : Finset α) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ S \ T, w i j

theorem cut_of_additive (w : α → α → ℝ) (S T : Finset α) (ht : T ⊆ S)
    (a : α → ℝ) (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i j = a i + a j) :
    cut w S T = (S.card - 2 * (T.card : ℝ)) * (∑ i ∈ T, a i) +
      T.card * ∑ i ∈ S, a i := by
  have row (i : α) (hi : i ∈ T) : (∑ j ∈ S \ T, w i j) =
      (∑ j ∈ S \ T, (a i + a j)) := by
    refine sum_congr rfl fun j hj => ha i (ht hi) j (mem_sdiff.mp hj).1 ?_
    exact fun h => (mem_sdiff.mp hj).2 (h ▸ hi)
  unfold cut
  rw [sum_congr rfl row]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht), sum_sdiff_eq_sub ht]
  ring

/-- The internal ordered sum of additive edges omits the diagonal. -/
private theorem internal (a : α → ℝ) (T : Finset α) :
    Interior.total (fun i j => a i + a j - if j = i then 2 * a i else 0) T =
      2 * (T.card - (1 : ℝ)) * ∑ i ∈ T, a i := by
  unfold Interior.total
  have row (i : α) (hi : i ∈ T) :
      (∑ j ∈ T, (a i + a j - if j = i then 2 * a i else 0)) =
        (T.card - (2 : ℝ)) * a i + ∑ j ∈ T, a j := by
    simp [sum_sub_distrib, sum_add_distrib, hi, nsmul_eq_mul]
    ring
  rw [sum_congr rfl row, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

/-- At any interior size, a zero-sum vertex correction makes all cuts equal
exactly when the off-diagonal weights are additive. -/
theorem correctable_iff_additive (w : α → α → ℝ) (S : Finset α) (k : ℕ)
    (lo : 2 ≤ k) (hi : k + 2 ≤ S.card) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) :
    (∃ (c : α → ℝ) (C : ℝ), (∑ i ∈ S, c i) = 0 ∧
      ∀ T ⊆ S, T.card = k → (∑ i ∈ T, c i) + cut w S T = C) ↔
    ∃ a : α → ℝ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i j = a i + a j := by
  constructor
  · rintro ⟨c, C, _, hc⟩
    -- Absorb the common value into the vertex terms before lifting to pairs.
    let d := fun i => ∑ j ∈ S, w i j
    let a := fun i => (c i + d i - C / k) / (2 * ((k : ℝ) - 1))
    let p := fun i j => a i + a j - if j = i then 2 * a i else 0
    let z := fun i j => w i j - p i j
    have zs (i j : α) : z i j = z j i := by
      by_cases h : i = j
      · rw [h]
      simp [z, p, sym i j, h, Ne.symm h, add_comm (a i) (a j)]
    have zd (i : α) : z i i = 0 := by simp [z, p, diag, two_mul]
    have hz (T : Finset α) (ht : T ⊆ S) (hk : T.card = k) : Interior.total z T = 0 := by
      have h := hc T ht hk
      unfold cut at h
      simp only [sum_sdiff_eq_sub ht, sum_sub_distrib] at h
      have kp : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      have den : 2 * ((k : ℝ) - 1) ≠ 0 := by linarith
      change (∑ i ∈ T, c i) + ((∑ i ∈ T, d i) - Interior.total w T) = C at h
      change (∑ i ∈ T, ∑ j ∈ T, (w i j - p i j)) = 0
      simp only [sum_sub_distrib]
      change Interior.total w T - Interior.total p T = 0
      rw [internal a T, hk, mul_sum]
      simp only [a, sum_sub_distrib, sum_add_distrib, sum_const,
        nsmul_eq_mul, hk, mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 by linarith),
        mul_div_cancel₀ _ den]
      linarith
    refine ⟨a, fun i hi' j hj hij => ?_⟩
    have e := Interior.pair_injective S k lo hi z zs zd hz i j hi' hj
    simpa [z, p, hij.symm, sub_eq_zero] using e
  · rintro ⟨a, ha⟩
    let m := (∑ i ∈ S, a i) / S.card
    let b := (S.card : ℝ) - 2 * k
    refine ⟨fun i => b * (m - a i), b * (k * m) + k * ∑ i ∈ S, a i, ?_, ?_⟩
    · have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
      rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      simp [m, mul_div_cancel₀ _ hn]
    · intro T ht hk
      rw [cut_of_additive w S T ht a ha, ← mul_sum, sum_sub_distrib, sum_const,
        nsmul_eq_mul, hk]
      unfold b
      ring

#print axioms cut_of_additive
#print axioms correctable_iff_additive
end Aporilume.Ray