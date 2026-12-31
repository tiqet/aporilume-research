import Aporilume.SeqPAV.VariableConversion

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

/-! Variable base in Proposition 4.1: exact specializations and boundary checks. -/

theorem harmonicFour : H 4 = 25/12 := by
  norm_num [H, sum_range_succ]

theorem boundary : H (2-1) = 1 ∧ H 4 / (H 4 - 2) = (27:ℝ)-2 ∧
    epsilon 2 5 27 = 0 ∧ delta 2 5 27 = 0 := by
  norm_num [H, sum_range_succ, epsilon, delta]

theorem at28 : 3 < (28:ℕ) ∧ (2:ℝ) < H (5-1) ∧
    H (5-1) / (H (5-1)-2) < (28:ℝ)-2 ∧
    epsilon 2 5 28 = 1/624 ∧ delta 2 5 28 = 9/3579756544 := by
  norm_num [epsilon, delta, H, sum_range_succ]

theorem twoFive : H 4 = 25/12 ∧ epsilon 2 5 28 = 1/624 ∧ delta 2 5 28 = 9/3579756544 ∧
    Cr 2 < Cr 2 / (1 - 9/3579756544) ∧ Cr 2 / (1 - 9/3579756544) ≤ Cr 5 ∧ Cr 2 < Cr 5 := by
  obtain ⟨hb,hs,ht,ep,dp⟩ := at28
  obtain ⟨lt,le⟩ := uniform (r := 2) (m := 5) (B := 28) (by decide) (by decide) hs hb ht
  rw [dp] at lt le
  exact ⟨harmonicFour,ep,dp,lt,le,lt.trans_le le⟩

variable {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}

theorem conversion28 (a : Legal E c h) (b : capped 2 E c h) (pos : 0 < ratio E c h) :
    ∃ x, Att 5 x ∧ ratio E c h / (1 - 9/3579756544) ≤ x := by
  obtain ⟨hb,hs,ht,_,dp⟩ := at28
  rw [← dp]
  exact conversion (by decide) (by decide) hs hb ht a b pos

/-- The factor 4 comparison goes through the new construction, not theoremS. -/
theorem four (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1)) :
    (r:ℝ) < H (m-1) ∧ H (m-1) / (H (m-1)-r) < (4:ℝ)-2 ∧
    1 ≤ epsilon r m 4 ∧ 0 < 1-delta r m 4 ∧ 1-delta r m 4 ≤ factor m ∧
    Cr r / factor m ≤ Cr m := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have gt : (r:ℝ) < H (m-1) := by linarith
  have ht : H (m-1) / (H (m-1)-r) < (4:ℝ)-2 := by
    rw [div_lt_iff₀ (sub_pos.mpr gt)]; linarith
  have he : 1 ≤ epsilon r m 4 := by
    unfold epsilon
    push_cast
    rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos rp (by norm_num : (0:ℝ) < 4-2))]
    linarith
  have hd : 0 < 1 - delta r m 4 :=
    sub_pos.mpr (bounds hr hm gt (by decide : 3 < (4:ℕ)) (by push_cast; exact ht)).2.2
  have le : 1 - delta r m 4 ≤ factor m := by
    unfold factor delta
    push_cast
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have u := uniform hr hm gt (by decide : 3 < (4:ℕ)) (by push_cast; exact ht)
  exact ⟨gt,ht,he,hd,le,(div_le_div_of_nonneg_left (zero_le_one.trans (one_le_cap hr)) hd le).trans u.2⟩

theorem conversionFour (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1))
    (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ x, Att m x ∧ ratio E c h / factor m ≤ x := by
  obtain ⟨gt,ht,_,hd,le,_⟩ := four hr hm hs
  obtain ⟨x,ax,lx⟩ := conversion hr hm gt (by decide : 3 < (4:ℕ)) (by push_cast; exact ht) a b pos
  exact ⟨x,ax,(div_le_div_of_nonneg_left pos.le hd le).trans lx⟩

theorem recoverS (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1)) :
    Cr m ≤ Aporilume.SeqPAV.Cap.star ∧ Cr r / factor m ≤ Cr m ∧ Cr r < Cr r / factor m ∧
      3 / ((4:ℝ)^m - 3) ≤ Aporilume.SeqPAV.Cap.star - Cr r := by
  apply from_conversion hr hm
  rintro _ ⟨I,C,fi,fc,dc,E,c,n,leg,cap,rfl⟩ pos
  exact conversionFour hr hm hs leg cap pos

end Aporilume.SeqPAV.Cap.Variable
