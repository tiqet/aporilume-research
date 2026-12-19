module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pair inclusion over the reals (Gottlieb's rank theorem, pair case)
and the cleared scalar cutoff identity for the rank-two spike family. -/
open Finset
public section
namespace Aporilume.Interior
variable {α : Type} [DecidableEq α]

private theorem single (S : Finset α) (f : α → ℝ) (r : ℕ)
    (hr : 0 < r) (hs : r < S.card)
    (hz : ∀ T ⊆ S, T.card = r → ∑ i ∈ T, f i = 0) (x : α) (hx : x ∈ S) : f x = 0 := by
  have same (y : α) (hy : y ∈ S) : f y = f x := by
    by_cases h : y = x
    · rw [h]
    have he := card_erase_add_one hx
    have he' := card_erase_add_one (mem_erase.mpr ⟨h,hy⟩ : y ∈ S.erase x)
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show r-1 ≤ ((S.erase x).erase y).card by omega)
    have sub := ha.trans ((erase_subset y _).trans (erase_subset x S))
    have xn : x ∉ A := fun hA => (mem_erase.mp (mem_erase.mp (ha hA)).2).1 rfl
    have yn : y ∉ A := fun hA => (mem_erase.mp (ha hA)).1 rfl
    have h₁ := hz (insert x A) (insert_subset_iff.mpr ⟨hx,sub⟩)
      (by rw [card_insert_of_notMem xn]; omega)
    have h₂ := hz (insert y A) (insert_subset_iff.mpr ⟨hy,sub⟩)
      (by rw [card_insert_of_notMem yn]; omega)
    rw [sum_insert xn] at h₁
    rw [sum_insert yn] at h₂
    linarith
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs.le
  have H := hz T ht hc
  rw [sum_congr rfl (g := fun _ => f x) (fun y hy => same y (ht hy)),
    sum_const, hc, nsmul_eq_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

/-- Use a symmetric zero-diagonal array, counting each unordered pair twice. -/
noncomputable def total (z : α → α → ℝ) (S : Finset α) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, z i j

private theorem extend (z : α → α → ℝ) (sym : ∀ x y, z x y = z y x)
    (diag : ∀ x, z x x = 0) (S : Finset α) (x : α) (hx : x ∉ S) :
    total z (insert x S) = total z S + 2 * ∑ i ∈ S, z x i := by
  unfold total
  rw [sum_insert hx]
  simp_rw [sum_insert hx]
  rw [diag, sum_add_distrib, sum_congr (s₁ := S) (f := fun i => z i x)
    (g := fun i => z x i) rfl (fun i _ => sym i x)]
  ring

theorem pair_injective (S : Finset α) (k : ℕ) (lo : 2 ≤ k) (hi : k+2 ≤ S.card)
    (z : α → α → ℝ) (sym : ∀ x y, z x y = z y x) (diag : ∀ x, z x x = 0)
    (hz : ∀ T ⊆ S, T.card = k → total z T = 0)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S) : z x y = 0 := by
  have col (i j a : α) (hi' : i ∈ S) (hj : j ∈ S) (ha : a ∈ S)
      (ai : a ≠ i) (aj : a ≠ j) : z i a = z j a := by
    by_cases h : j = i
    · rw [h]
    have he := card_erase_add_one hi'
    have he' := card_erase_add_one (mem_erase.mpr ⟨h,hj⟩ : j ∈ S.erase i)
    apply sub_eq_zero.mp
    refine single ((S.erase i).erase j) (fun b => z i b - z j b) (k-1)
      (by omega) (by omega) ?_ a (mem_erase.mpr ⟨aj,mem_erase.mpr ⟨ai,ha⟩⟩)
    intro T ht hc
    have sub := ht.trans ((erase_subset j _).trans (erase_subset i S))
    have ni : i ∉ T := fun hT => (mem_erase.mp (mem_erase.mp (ht hT)).2).1 rfl
    have nj : j ∉ T := fun hT => (mem_erase.mp (ht hT)).1 rfl
    have h₁ := hz (insert i T) (insert_subset_iff.mpr ⟨hi',sub⟩)
      (by rw [card_insert_of_notMem ni]; omega)
    have h₂ := hz (insert j T) (insert_subset_iff.mpr ⟨hj,sub⟩)
      (by rw [card_insert_of_notMem nj]; omega)
    rw [extend z sym diag T i ni] at h₁
    rw [extend z sym diag T j nj] at h₂
    rw [sum_sub_distrib]
    linarith
  by_cases xy : x = y
  · rw [xy,diag]
  have edge (i j : α) (hi' : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) : z i j = z x y := by
    by_cases h : j = x
    · subst j
      exact (col i y x hi' hy hx ij.symm xy).trans (sym y x)
    rw [col i x j hi' hx hj ij.symm h, sym x j, col j y x hj hy hx (Ne.symm h) xy, sym y x]
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  have rows (i : α) (hi' : i ∈ T) : (∑ j ∈ T, z i j) = (k-1 : ℕ) • z x y := by
    rw [← sum_erase_add T (z i) hi', diag, add_zero]
    rw [sum_congr rfl (g := fun _ => z x y) (fun j hj =>
      edge i j (ht hi') (ht (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm),
      sum_const, card_erase_of_mem hi', hc]
  have eq := hz T ht hc
  unfold total at eq
  rw [sum_congr rfl rows, sum_const, hc, nsmul_eq_mul, nsmul_eq_mul] at eq
  have hk : 0 < k-1 := by omega
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))).resolve_left
    (by positivity)

/-- Multiply the cutoff identity by m, using n=m+1 and mρ=k−1. -/
theorem threshold (m k t u : ℝ) :
    (m+k*t)*(m*(t*(1+t)+u*(1+u))+(k-1)*t*u*(2+t+u)) -
      t*(1+t)*(m*(m+1)+k*m*(t+u)+k*(k-1)*t*u) =
    (1+u)*(u*(m+k*t)*(m+(k-1)*t)-m*t*(1+t)) := by ring

#print axioms pair_injective
#print axioms threshold
end Aporilume.Interior
