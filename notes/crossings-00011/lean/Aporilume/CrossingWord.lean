module

public import Aporilume.CrossingCuts

/-! Section 4. Selected rows are physical, not a rearrangement of the columns. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset
variable {h w : ℕ}

def selected (p : Fin w → Fin h) : Grid h w := univ.image fun j => (p j,j)

theorem selected_mem (p : Fin w → Fin h) (e : Fin h × Fin w) :
    e ∈ selected p ↔ p e.2 = e.1 := by cases e; simp [selected]

theorem out_sel (p : Fin w → Fin h) (S : Finset (Fin h)) (j : Fin w) :
    outside (selected p) S j = if p j ∈ S then 0 else 1 := by
  unfold outside
  have eq : ((selected p).filter fun e => e.1 ∉ S ∧ e.2 = j) =
      if p j ∈ S then ∅ else {(p j,j)} := by
    ext ⟨i,k⟩
    by_cases e : k = j
    · subst k
      by_cases a : p j ∈ S <;> simp [selected_mem,a] <;> grind
    · simp [selected_mem,e]; split <;> simp [e]
  rw [eq]; split <;> simp

def base (Y : Grid h w) (k : ℕ) : ℤ := ∑ j, min (k : ℤ) ((cols Y j : ℤ) - 1)

def credit (Y : Grid h w) (p : Fin w → Fin h) (k : ℕ) (i : Fin h) : ℤ :=
  ∑ j, if cols Y j ≤ k ∧ p j = i then (1 : ℤ) else 0

def residual (Y : Grid h w) (p : Fin w → Fin h) (i : Fin h) :=
  (rows Y i : ℤ) - credit Y p 2 i

theorem one_cut (Y : Grid h w) (p : Fin w → Fin h) (i : Fin h) :
    RowOK Y (selected p) {i} ↔ (rows Y i : ℤ) ≤ base Y 1 + credit Y p 1 i := by
  unfold RowOK mass base credit
  rw [← sum_add_distrib, sum_singleton,card_singleton]
  apply iff_of_eq
  apply congrArg (fun z : ℤ => (rows Y i : ℤ) ≤ z)
  refine sum_congr rfl fun j _ => ?_
  simp only [out_sel,mem_singleton]
  by_cases a : p j = i <;> by_cases b : cols Y j ≤ 1 <;> simp [a,b] <;> omega

theorem two_cut (Y : Grid h w) (p : Fin w → Fin h) (i k : Fin h) (d : i ≠ k) :
    RowOK Y (selected p) {i,k} ↔ residual Y p i + residual Y p k ≤ base Y 2 := by
  have e : (∑ j, min (({i,k} : Finset (Fin h)).card : ℤ)
      ((cols Y j : ℤ) - outside (selected p) {i,k} j)) =
      base Y 2 + credit Y p 2 i + credit Y p 2 k := by
    unfold base credit
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [out_sel,mem_insert,mem_singleton,card_insert_of_notMem (by simp [d] : i ∉ ({k} : Finset _)),card_singleton]
    by_cases a : p j = i <;> by_cases b : p j = k <;> by_cases c : cols Y j ≤ 2 <;>
      simp [a,b,c,d] <;> omega
  unfold RowOK residual mass
  rw [e,sum_insert (by simp [d]),sum_singleton]
  omega

theorem selected_hall (Y : Grid h w) (p : Fin w → Fin h)
    (bounds : ∀ j, 1 ≤ cols Y j ∧ cols Y j ≤ 3) :
    (∃ X, selected p ⊆ X ∧ rows X = rows Y ∧ cols X = cols Y) ↔
    (∀ i, rows (selected p) i ≤ rows Y i) ∧
    (∀ i, (rows Y i : ℤ) ≤ base Y 1 + credit Y p 1 i) ∧
    (∀ i k, i ≠ k → residual Y p i + residual Y p k ≤ base Y 2) := by
  constructor
  · intro a
    have ok := (hall Y (selected p)).mp a
    obtain ⟨X,hx,hr,_⟩ := a
    refine ⟨fun i => ?_,fun i => (one_cut Y p i).mp (ok _),
      fun i k d => (two_cut Y p i k d).mp (ok _)⟩
    rw [← hr]
    exact card_le_card (filter_subset_filter _ hx)
  · rintro ⟨cap,single,pair⟩
    apply (small_cuts Y (selected p) 3 (fun j => (bounds j).2) cap).mpr
    intro S hS
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with a|a|a
    · obtain rfl := card_eq_zero.mp a
      unfold RowOK mass
      rw [sum_empty]
      apply sum_nonneg
      intro j _
      have := (bounds j).1
      rw [out_sel]; split <;> omega
    · obtain ⟨i,rfl⟩ := card_eq_one.mp a
      exact (one_cut Y p i).mpr (single i)
    · obtain ⟨i,k,d,rfl⟩ := card_eq_two.mp a
      exact (two_cut Y p i k d).mpr (pair i k d)

#print axioms selected_hall
end Aporilume.Crossing
