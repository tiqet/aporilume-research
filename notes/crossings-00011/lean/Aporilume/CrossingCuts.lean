module

public import Aporilume.CrossingGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Sections 2 and 4: eliminate column choices, then all large row sets. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset
variable {h w : ℕ}

def mass (Y : Grid h w) (S : Finset (Fin h)) : ℤ := ∑ i ∈ S, (rows Y i : ℤ)
def outside (Z : Grid h w) (S : Finset (Fin h)) (j : Fin w) : ℤ :=
  ((Z.filter fun e => e.1 ∉ S ∧ e.2 = j).card : ℤ)

theorem group_count {I A : Type} [DecidableEq I] [Fintype I] (f : A → I)
    (b : I → ℤ) (Z : Finset A) :
    (∑ e ∈ Z, b (f e)) = ∑ i, ((Z.filter fun e => f e = i).card : ℤ) * b i := by
  calc
    _ = ∑ e ∈ Z, ∑ i, if f e = i then b i else 0 := by simp
    _ = _ := by rw [sum_comm]; simp [← sum_filter]

def side (S : Finset (Fin h)) (q : Fin w → Bool) : Cut (Fin h) (Fin w) :=
  (fun i => decide (i ∈ S),q)

theorem net_mass (Y : Grid h w) (S : Finset (Fin h)) (q : Fin w → Bool) :
    net Y (side S q) = mass Y S - ∑ j, (cols Y j : ℤ) * bit (q j) := by
  simp only [net,sign,side,sum_sub_distrib]
  rw [group_count Prod.fst (fun i => bit (decide (i ∈ S))) Y,
    group_count Prod.snd (fun j => bit (q j)) Y]
  simp [bit,mass,rows,cols,← sum_filter]

theorem full_cap (S : Finset (Fin h)) (q : Fin w → Bool) :
    cap univ (side S q) = ∑ j, if q j then (0 : ℤ) else S.card := by
  unfold cap
  rw [← univ_product_univ, sum_product_right]
  refine sum_congr rfl fun j _ => ?_
  have cell (i : Fin h) : max (sign (i,j) (side S q)) 0 =
      if i ∈ S then (if q j then (0 : ℤ) else 1) else 0 := by
    cases e : q j <;> by_cases hi : i ∈ S <;> simp [sign,side,bit,e,hi]
  simp_rw [cell,← sum_filter]
  cases q j <;> simp

theorem penalty (Z : Grid h w) (S : Finset (Fin h)) (q : Fin w → Bool) :
    cap Z (side S q) - net Z (side S q) = ∑ j, outside Z S j * bit (q j) := by
  unfold net cap
  rw [← sum_sub_distrib]
  calc
    _ = ∑ e ∈ Z, if e.1 ∉ S then bit (q e.2) else 0 := by
      refine sum_congr rfl fun e _ => ?_
      by_cases m : e.1 ∈ S <;> cases a : q e.2 <;> simp [sign,side,bit,a,m]
    _ = _ := by
      rw [← sum_filter,group_count Prod.snd (fun j => bit (q j))]
      simp only [outside,filter_filter]

theorem cut_iff (Y Z : Grid h w) (S : Finset (Fin h)) (q : Fin w → Bool) :
    net Y (side S q) - net Z (side S q) ≤ cap (univ \ Z) (side S q) ↔
    mass Y S ≤ ∑ j, if q j then (cols Y j : ℤ) - outside Z S j else S.card := by
  have a : cap (univ \ Z) (side S q) + cap Z (side S q) = cap univ (side S q) :=
    sum_sdiff (subset_univ Z)
  rw [full_cap] at a
  have p := penalty Z S q
  have b : (∑ j, if q j then (cols Y j : ℤ) - outside Z S j else S.card) =
      (∑ j, if q j then (0 : ℤ) else S.card) + (∑ j, (cols Y j : ℤ) * bit (q j)) -
      ∑ j, outside Z S j * bit (q j) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases q j <;> simp [bit]
  rw [net_mass,b]; omega

def RowOK (Y Z : Grid h w) (S : Finset (Fin h)) :=
  mass Y S ≤ ∑ j, min (S.card : ℤ) ((cols Y j : ℤ) - outside Z S j)

theorem hall (Y Z : Grid h w) :
    (∃ X, Z ⊆ X ∧ rows X = rows Y ∧ cols X = cols Y) ↔ ∀ S, RowOK Y Z S := by
  rw [completion]
  constructor
  · intro a S
    let q := fun j => decide ((cols Y j : ℤ) - outside Z S j ≤ S.card)
    refine ((cut_iff Y Z S q).mp (a _)).trans (sum_le_sum fun j _ => ?_)
    simp only [q,decide_eq_true_eq]; split <;> omega
  · rintro a ⟨p,q⟩
    let S := univ.filter fun i => p i = true
    have e : (p,q) = side S q := by simp [S,side]
    rw [e,cut_iff]
    exact (a S).trans (sum_le_sum fun j _ => by split <;> omega)

theorem total_mass (Y : Grid h w) : mass Y univ = ∑ j, (cols Y j : ℤ) := by
  have a := net_mass Y univ (fun _ => true)
  simp [net,sign,side,bit] at a
  omega

theorem outside_mass (Z : Grid h w) (S : Finset (Fin h)) :
    ∑ j, outside Z S j = mass Z (univ \ S) := by
  have a := group_count Prod.snd (fun _ => (1 : ℤ)) (Z.filter fun e => e.1 ∉ S)
  have b := group_count Prod.fst (fun i => if i ∉ S then (1 : ℤ) else 0) Z
  simp [filter_filter] at a
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at b

  unfold outside mass rows
  rw [show univ \ S = univ.filter (fun i => i ∉ S) by ext; simp]
  exact a.symm.trans b

theorem small_cuts (Y Z : Grid h w) (k : ℕ) (bound : ∀ j, cols Y j ≤ k)
    (caps : ∀ i, rows Z i ≤ rows Y i) :
    (∃ X, Z ⊆ X ∧ rows X = rows Y ∧ cols X = cols Y) ↔
      ∀ S : Finset (Fin h), S.card < k → RowOK Y Z S := by
  rw [hall]
  refine ⟨fun a S _ => a S, fun a S => ?_⟩
  by_cases sm : S.card < k
  · exact a S sm
  have z : mass Z (univ \ S) ≤ mass Y (univ \ S) :=
    sum_le_sum fun i _ => Int.ofNat_le.mpr (caps i)
  have t : mass Y (univ \ S) + mass Y S = mass Y univ := sum_sdiff (subset_univ S)
  rw [total_mass] at t
  unfold RowOK
  have eq (j : Fin w) (_ : j ∈ univ) : min (S.card : ℤ) ((cols Y j : ℤ) - outside Z S j) =
      (cols Y j : ℤ) - outside Z S j := by
    apply min_eq_right; have := bound j; unfold outside; omega
  rw [sum_congr rfl eq,sum_sub_distrib,outside_mass]
  omega

#print axioms hall
#print axioms small_cuts
end Aporilume.Crossing
