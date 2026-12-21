module

public import Aporilume.CrossingRoute

/-! Account for original cells in physical columns indexed by natural numbers. -/
@[expose] public section
namespace Aporilume.Crossing.Hard
open Finset Blocks
variable {h w : ℕ} (X : Grid h w) (a b : Fin h)

def Z (n : ℕ) := univ.filter fun i : Fin h => ∃ j : Fin w, j.val = n ∧ (i,j) ∈ X
def v (n : ℕ) := (Z X n).card
def has (i : Fin h) (n : ℕ) := if i ∈ Z X n then 1 else 0
def miss (i : Fin h) (n : ℕ) := if 1 < v X n then 1 - has X i n else 0
def eps (n : ℕ) := min 2 (v X n) - (has X a n + has X b n)
def cost (n : ℕ) := if v X n ≤ 2 then 1 else 0
def marks := (range w).filter fun n => v X n = 1 ∧ (a ∈ Z X n ∨ b ∈ Z X n)
def color (n : ℕ) := decide (a ∈ Z X n)
def midRows := univ.filter fun i : Fin h => a < i ∧ i < b

theorem zmem (i : Fin h) (j : Fin w) : i ∈ Z X j.val ↔ (i,j) ∈ X := by
  simp [Z,Fin.val_inj]

theorem col_eq (j : Fin w) : v X j.val = cols X j := by
  have eq : X.filter (fun e => e.2 = j) = (Z X j.val).image (fun i => (i,j)) := by
    ext ⟨i,k⟩; simp [zmem]; grind
  unfold cols v; rw [eq,card_image_of_injective _ (fun i k e => congrArg Prod.fst e)]

theorem row_eq (i : Fin h) : (∑ n ∈ range w, has X i n) = rows X i := by
  have eq : ((X.filter fun e => e.1 = i).image fun e => e.2.val) =
      (range w).filter fun n => i ∈ Z X n := by
    ext n; simp only [mem_image,mem_filter,mem_range,Z,mem_univ,true_and]
    constructor
    · rintro ⟨⟨k,j⟩,⟨m,e⟩,rfl⟩; change k = i at e; subst k; exact ⟨j.isLt,j,rfl,m⟩
    · rintro ⟨_,j,rfl,m⟩; exact ⟨(i,j),⟨m,rfl⟩,rfl⟩
  simp only [has,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← eq]
  apply card_image_of_injOn
  intro x hx y hy d
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (Fin.ext d)

theorem sum_phys (f : ℕ → ℕ) : (∑ n ∈ range w, f n) = ∑ j : Fin w, f j.val := by
  have e : range w = (univ : Finset (Fin w)).image Fin.val := by
    ext n; simp; exact ⟨fun l => ⟨⟨n,l⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩
  rw [e,sum_image Fin.val_injective.injOn]

theorem nonsingles (A : Small X) : (∑ n ∈ range w, if 1 < v X n then 1 else 0) =
    number X 2 + number X 3 := by
  rw [sum_phys,number,number,← sum_add_distrib]
  apply sum_congr rfl; intro j _; rw [col_eq]; have := A j; split_ifs <;> omega

theorem singles (A : Small X) (i : Fin h) :
    rows X i + (∑ n ∈ range w, miss X i n) = number X 2 + number X 3 +
      ((range w).filter fun n => v X n = 1 ∧ i ∈ Z X n).card := by
  rw [← row_eq,← nonsingles X A,show ((range w).filter fun n => v X n = 1 ∧ i ∈ Z X n).card =
    ∑ n ∈ range w, if v X n = 1 ∧ i ∈ Z X n then 1 else 0 by simp,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro n m
  have val : 1 ≤ v X n := (col_eq X ⟨n,mem_range.mp m⟩).symm ▸ (A ⟨n,mem_range.mp m⟩).1
  unfold miss has; split_ifs <;> first | omega | grind

theorem pair_le (ab : a < b) (n : ℕ) : has X a n + has X b n ≤ min 2 (v X n) := by
  have e : has X a n + has X b n = ∑ i ∈ ({a,b} : Finset _), has X i n := by
    rw [sum_insert (by simp [ab.ne]),sum_singleton]
  rw [e]; unfold has v
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  apply le_min
  · exact (card_filter_le _ _).trans (by simp [ab.ne])
  · exact card_le_card (fun i m => (mem_filter.mp m).2)

theorem deficits (A : Small X) (ab : a < b) :
    (∑ n ∈ range w, eps X a b n) + (rows X a + rows X b) = w + number X 2 + number X 3 := by
  rw [← row_eq,← row_eq,add_assoc w,← nonsingles X A,← sum_add_distrib,← sum_add_distrib,
    show w + (∑ n ∈ range w, if 1 < v X n then 1 else 0) =
      (∑ _n ∈ range w, (1 : ℕ)) + (∑ n ∈ range w, if 1 < v X n then 1 else 0) by simp,
    ← sum_add_distrib]
  apply sum_congr rfl; intro n m
  have := pair_le X a b ab n
  have val : 1 ≤ v X n := by
    have H := (A ⟨n,mem_range.mp m⟩).1; rw [← col_eq] at H; exact H
  unfold eps; split <;> omega

theorem mid_card (ab : a < b) : (midRows a b).card + a.val + 1 = b.val := by
  have e : (midRows a b).image Fin.val = Ioo a.val b.val := by
    ext n; rw [mem_image,mem_Ioo]
    constructor
    · rintro ⟨i,m,rfl⟩; exact (mem_filter.mp m).2
    · intro z; exact ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,Nat.card_Ioo]; omega

theorem outside_count (ab : a < b) (n : ℕ) :
    (∑ i ∈ midRows a b, has X i n) + (has X a n + has X b n) ≤ v X n := by
  have h1 : a ∉ midRows a b := by simp [midRows]
  have h2 : b ∉ midRows a b := by simp [midRows]
  have eq : (∑ i ∈ insert a (insert b (midRows a b)), has X i n) =
      has X a n + (has X b n + ∑ i ∈ midRows a b, has X i n) := by
    rw [sum_insert (by simp [ab.ne,h1]),sum_insert h2]
  have sub : ∑ i ∈ insert a (insert b (midRows a b)), has X i n ≤ v X n := by
    unfold has v
    simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    exact card_le_card (fun i m => (mem_filter.mp m).2)
  omega

#print axioms deficits
end Aporilume.Crossing.Hard
