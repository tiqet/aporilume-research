module

public import Aporilume.CrossingCharges

/-! Sections 4–5: pay every Hall cut for the interpolated word. -/
@[expose] public section
namespace Aporilume.Crossing.Hard
open Finset Blocks
variable {h w : ℕ} {X : Grid h w} {a b : Fin h} {p : ℕ → Fin h}

def pick (w : ℕ) (p : ℕ → Fin h) := fun j : Fin w => p j.val

theorem picked (p : ℕ → Fin h) (i : Fin h) :
    rows (selected (pick w p)) i = ∑ n ∈ range w, countAt p i n := by
  rw [sum_phys]
  have e : (selected (pick w p)).filter (fun e => e.1 = i) =
      (univ.filter fun j : Fin w => p j.val = i).image fun j => (i,j) := by
    ext ⟨k,j⟩; simp [selected_mem,pick]; grind
  unfold rows; rw [e,card_image_of_injective _ (fun j k e => congrArg Prod.snd e)]
  simp [countAt]

theorem anchor_single (A : Small X) (ab : a < b) (H : Plan X a b p) (z : Bool) :
    (rows X (anchor a b z) : ℤ) ≤ base X 1 + credit X (pick w p) 1 (anchor a b z) := by
  let E := (remaining X a b).filter fun n => color X a n = z
  have sub : E ⊆ (range w).filter fun n => v X n ≤ 1 ∧ p n = anchor a b z := by
    intro n mn
    obtain ⟨m,e⟩ := mem_filter.mp mn
    obtain ⟨l,u,_⟩ := mark_info X a b (mem_filter.mp m).1
    exact mem_filter.mpr ⟨mem_range.mpr l,u.le,by rw [H.labels n m,e]⟩
  have cr : credit X (pick w p) 1 (anchor a b z) =
      (((range w).filter fun n => v X n ≤ 1 ∧ p n = anchor a b z).card : ℤ) := by
    have e : ((range w).filter fun n => v X n ≤ 1 ∧ p n = anchor a b z).card =
        ∑ n ∈ range w, if v X n ≤ 1 ∧ p n = anchor a b z then 1 else 0 := by simp
    rw [e,sum_phys, Nat.cast_sum]
    unfold credit; apply sum_congr rfl; intro j _
    by_cases small : cols X j ≤ 1 <;> by_cases atRow : p j.val = anchor a b z <;>
      simp [col_eq,pick,small,atRow]
  have q := kept_quota X a b A ab z
  have u := card_le_card sub
  change rows X (anchor a b z) ≤ _ + E.card at q
  rw [cr,(bases X A).1]; omega

theorem credit_le (X : Grid h w) (r : Fin w → Fin h) (i : Fin h) :
    credit X r 1 i ≤ (rows (selected r) i : ℤ) ∧ credit X r 1 i ≤ credit X r 2 i ∧ 0 ≤ credit X r 1 i := by
  have e : (selected r).filter (fun e => e.1 = i) =
      (univ.filter fun j => r j = i).image fun j => (i,j) := by
    ext ⟨k,j⟩; simp [selected_mem]; grind
  unfold rows credit; rw [e,card_image_of_injective _ (fun j k e => congrArg Prod.snd e)]
  have lim : (∑ j, if cols X j ≤ 1 ∧ r j = i then (1 : ℤ) else 0) ≤
      ∑ j, if r j = i then (1 : ℤ) else 0 := by apply sum_le_sum; intro j _; split_ifs <;> grind
  refine ⟨by simpa using lim,?_,?_⟩
  · apply sum_le_sum; intro j _; split_ifs <;> omega
  · apply sum_nonneg; intro j _; split <;> omega

theorem mid_visit (H : Plan X a b p) (hw : 0 < w)
    (pa : 0 < rows (selected (pick w p)) a) (pb : 0 < rows (selected (pick w p)) b) :
    ∀ i ∈ midRows a b, 0 < rows (selected (pick w p)) i := by
  have rs : Steps (fun n => (p n).val) (w-1) := fun n _ => H.step n
  obtain ⟨l,u,_,im⟩ := interval_image rs le_rfl (Nat.zero_le _)
  have eq (i : Fin h) : 0 < rows (selected (pick w p)) i ↔ l ≤ i.val ∧ i.val ≤ u := by
    rw [picked,← mem_Icc,← im,mem_image]
    simp [countAt,card_pos,Finset.Nonempty,Fin.val_inj]
    apply exists_congr; intro n; constructor <;> intro t <;> exact ⟨by omega,t.2⟩
  intro i m
  have := (mem_filter.mp m).2
  rw [eq] at pa pb ⊢; omega

theorem outside_sum (Y : Grid h w) (ab : a < b) :
    (∑ i ∈ (univ.erase a).erase b, rows Y i) + rows Y b + rows Y a = ∑ i, rows Y i := by
  rw [sum_erase_add _ _ (by simp [ab.ne.symm] : b ∈ univ.erase a),sum_erase_add _ _ (mem_univ a)]

theorem mid_sub (a b : Fin h) : midRows a b ⊆ (univ.erase a).erase b := by
  intro i m; obtain ⟨ai,ib⟩ := (mem_filter.mp m).2; simp [ai.ne.symm,ib.ne]

theorem anchor_pair (A : Small X) (ab : a < b) (H : Plan X a b p) :
    residual X (pick w p) a + residual X (pick w p) b ≤ base X 2 := by
  have ident : credit X (pick w p) 2 a + credit X (pick w p) 2 b +
      ((∑ n ∈ range w, outCost X a b p n : ℕ) : ℤ) = ((pre (mask X 2) w : ℕ) : ℤ) := by
    rw [sum_phys,credit,credit,pre,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro j _
    simp only [outCost,cost,col_eq,mask,pick,Fin.isLt,ite_true]
    split_ifs <;> first | omega | grind
  have T := width_count X A
  rw [show pre (mask X 2) 0 = 0 by simp [pre]] at T
  have := deficits X a b A ab
  have := H.paid
  unfold residual; rw [(bases X A).2]; omega

theorem hard_word (P : Walk X) (A : Small X) (ab : a < b) (hw : 0 < w)
    (ha : number X 2 + number X 3 < rows X a) (hb : number X 2 + number X 3 < rows X b)
    (gap : w + number X 2 + number X 3 < rows X a + rows X b + (midRows a b).card) : Word X := by
  have defic := deficits X a b A ab
  obtain ⟨p,H⟩ := plan P A ab (by omega) ha
  let r := pick w p
  let Y := selected r
  have sa : (rows X a : ℤ) ≤ base X 1 + credit X r 1 a := anchor_single A ab H true
  have sb : (rows X b : ℤ) ≤ base X 1 + credit X r 1 b := anchor_single A ab H false
  have ya : rows X a ≤ number X 2 + number X 3 + rows Y a := by
    have := (credit_le X r a).1; rw [(bases X A).1] at sa; unfold Y; omega
  have yb : rows X b ≤ number X 2 + number X 3 + rows Y b := by
    have := (credit_le X r b).1; rw [(bases X A).1] at sb; unfold Y; omega
  have mid := mid_visit H hw (by change 0 < rows Y a; omega) (by change 0 < rows Y b; omega)
  have lim (i) (ia : i ≠ a) (ib : i ≠ b) : rows Y i ≤ rows X i := by
    unfold Y r; rw [picked]; exact H.cap i ia ib
  let O := (univ.erase a).erase b
  have ysum : (∑ i ∈ O, rows Y i) + rows Y b + rows Y a = w := by
    rw [outside_sum Y ab, mass_count]; simp [Y,selected,card_image_of_injective _ (show Function.Injective (fun j => (r j,j)) from fun _ _ e => congrArg Prod.snd e)]
  have lower : (midRows a b).card ≤ ∑ i ∈ O, rows Y i := by
    have l := sum_le_sum (s:=midRows a b) (f:=fun _ => 1) (g:=rows Y) (fun i hi => mid i hi)
    simp at l
    exact l.trans (sum_le_sum_of_subset_of_nonneg (mid_sub a b) (fun _ _ _ => Nat.zero_le _))
  have low (i) (ia : i ≠ a) (ib : i ≠ b) : rows X i ≤ number X 3 := by
    have im : i ∈ O := by simp [O,ia,ib]
    have ys := sum_erase_add O (rows Y) im
    have xs := sum_erase_add O (rows X) im
    have z := outside_sum X ab
    rw [quota_sum X A] at z
    change (∑ i ∈ O, rows X i) + _ + _ = _ at z
    have le : ∑ j ∈ O.erase i, rows Y j ≤ ∑ j ∈ O.erase i, rows X j := by
      apply sum_le_sum; intro j m
      have jm := mem_of_mem_erase m
      exact lim j (mem_erase.mp (mem_erase.mp jm).2).1 (mem_erase.mp jm).1
    have bound : (midRows a b).card ≤ (∑ j ∈ O.erase i, rows Y j) + 1 := by
      have m := sum_le_sum (s:=(midRows a b).erase i) (f:=fun _ => 1) (g:=rows Y) (fun j jm => mid j (mem_of_mem_erase jm))
      have sub : (midRows a b).erase i ⊆ O.erase i := erase_subset_erase i (mid_sub a b)
      have t := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => Nat.zero_le (rows Y j))
      simp at m; rw [card_erase_eq_ite] at m; split_ifs at m <;> omega
    omega
  have singlesOK (i) : (rows X i : ℤ) ≤ base X 1 + credit X r 1 i := by
    by_cases ia : i = a
    · subst i; exact sa
    by_cases ib : i = b
    · subst i; exact sb
    have := low i ia ib; have := (credit_le X r i).2.2; rw [(bases X A).1]; omega
  have allCap (i) : rows Y i ≤ rows X i := by
    by_cases ia : i = a
    · subst i; omega
    by_cases ib : i = b
    · subst i; omega
    exact lim i ia ib
  have pair (i j) (ij : i ≠ j) : residual X r i + residual X r j ≤ base X 2 := by
    have bound (k) : residual X r k ≤ base X 1 := by
      have := singlesOK k; have := (credit_le X r k).2.1; unfold residual; omega
    have tiny (k) (ka : k ≠ a) (kb : k ≠ b) : residual X r k ≤ number X 3 := by
      have := low k ka kb; obtain ⟨_,_,_⟩ := credit_le X r k; unfold residual; omega
    have := bound i; have := bound j; obtain ⟨_,_⟩ := bases X A
    by_cases ia : i ≠ a ∧ i ≠ b
    · have := tiny i ia.1 ia.2; omega
    by_cases ja : j ≠ a ∧ j ≠ b
    · have := tiny j ja.1 ja.2; omega
    have e : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by grind
    have actual : residual X r a + residual X r b ≤ base X 2 := anchor_pair A ab H
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨B,m,u,v⟩ := (selected_hall X r A).mpr ⟨allCap,singlesOK,pair⟩
  refine ⟨B,u,v,r,fun j => m ((selected_mem _ _).mpr rfl),?_⟩
  intro j k e; unfold r pick; rw [e]; exact H.step _

#print axioms hard_word
end Aporilume.Crossing.Hard

namespace Aporilume.Crossing
open Blocks Hard Finset
variable {h w : ℕ}

/-- Theorem 2, normal form. Y is an arbitrary witness of consistency,
not an orientation in which the word is required to lie. -/
theorem normalization (Y : Grid h w) (hw : 0 < w) (bound : ∀ j, cols Y j ≤ 3) :
    Barrier Y ↔ Word Y := by
  refine ⟨?_,word_barrier hw⟩
  rintro ⟨X,r,c,⟨P⟩⟩
  have A : Small X := by
    intro j
    obtain ⟨i,m⟩ := visits P j
    exact ⟨card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨m,rfl⟩⟩,by rw [c]; exact bound j⟩
  suffices Word X by
    obtain ⟨Z,u,v,t⟩ := this
    exact ⟨Z,u.trans r,v.trans c,t⟩
  by_cases nh : Nonhard (dataOf X A)
  · exact (normalize_nonhard A hw nh).mp ⟨X,rfl,rfl,⟨P⟩⟩
  unfold Nonhard at nh
  push Not at nh
  obtain ⟨i,j,d,ha,hb,_,gap⟩ := nh
  simp only [dataOf] at gap
  rcases lt_or_gt_of_ne d with l|l
  · rw [min_eq_left l.le,max_eq_right l.le] at gap
    exact hard_word P A l hw ha hb gap
  · rw [min_eq_right l.le,max_eq_left l.le,add_comm (rows X i) (rows X j)] at gap
    exact hard_word P A l hw hb ha gap

#print axioms normalization
end Aporilume.Crossing
