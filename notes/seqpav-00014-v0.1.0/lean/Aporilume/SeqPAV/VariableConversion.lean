import Aporilume.SeqPAV.VariableProduct
import Aporilume.SeqPAV.VariableRemoval

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

/-- A rank-ordered copy block has the first score of the input in every copy.
This bounds every increment relative to the cumulative score. -/
theorem replicateBands (hb : 3 < B) (a : Pop h r V p) (o : Ordered h p) (hh : 0 < h)
    (last : p (h-1) (h-1) = 1) (hm : 2 ≤ m) :
    ∃ n W u, n = h*B^m ∧ Pop n r W u ∧ Ordered n u ∧ 0 < n ∧ u (n-1) (n-1) = 1 ∧
      (∀ s < n, 0 < u s s) ∧ Nonempty (Partition u n m B) ∧ (n:ℝ) * V = h * W := by
  have bp : 0 < B := by omega
  let N := B^m
  have hn : 0 < N := by unfold N; positivity
  have len : 0 < h*N := by positivity
  obtain ⟨u,hu,ou,e⟩ := copies a o hh N hn
  have idx : (h*N-1) / N = h-1 := by
    apply le_antisymm
    · have hlt : (h*N-1)/N < h := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
      omega
    · rw [Nat.le_div_iff_mul_le hn, Nat.sub_mul, one_mul]; omega
  have lu : u (h*N-1) (h*N-1) = 1 := by rw [e _ (by omega), idx, last]
  have pos : ∀ s < h*N, 0 < u s s := by
    intro s hs
    have := hu.fall ou (show s ≤ h*N-1 by omega) (by omega)
    linarith
  refine ⟨_,_,_,rfl,hu,ou,len,lu,pos,makePartition hb hm len pos
    (fun s hs => hu.fall ou (Nat.zero_le s) hs) ?_,?_⟩
  · have sub : N ≤ h*N := by simpa using Nat.mul_le_mul_right N hh
    have first : K u N = (N:ℝ) * p 0 0 := by
      calc
        K u N = ∑ _i ∈ range N, p 0 0 := by
          apply sum_congr rfl
          intro i hi
          have il := mem_range.mp hi
          rw [e _ (il.trans_le sub), Nat.div_eq_of_lt il]
        _ = _ := by simp
    have l : K u N ≤ K u (h*N) :=
      sum_le_sum_of_subset_of_nonneg (range_mono sub) (fun i _ _ => hu.nonnegative i i)
    rw [first] at l
    rw [e 0 len, Nat.zero_div]
    rw [le_div_iff₀ (by positivity : 0 < (B:ℝ)^m),mul_comm]
    have cast : (B:ℝ)^m = N := by simp [N]
    rw [cast]
    exact l
  · unfold N; push_cast; ring

/-- The order need not be legal after removal. Legality is proved only after adding g. -/
theorem improve (a : Pop h r V p) (o : Ordered h p) (hh : 0 < h)
    (last : p (h-1) (h-1) = 1) (pos : ∀ s < h, 0 < p s s) (b : Partition p h m B)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1))
    (hb : 3 < B) (ht : H (m-1) / (H (m-1)-r) < (B:ℝ)-2) :
    ∃ x, Att m x ∧ (h:ℝ) / ((1-delta r m B) * V) ≤ x := by
  obtain ⟨W,q,pq,cq,off,diag⟩ := b.removal a marker hr hm
  obtain ⟨g,pg,prod⟩ := productPop b hm pos
  have pgq := (pq.widen (larger hs).le).add pg
  have legal := b.repaired hm a o off diag prod
  have nn : 0 ≤ W := by
    clear cq off diag pgq legal
    induction pq with
    | zero => exact le_rfl
    | atom _ _ _ _ _ hw => exact hw
    | add _ _ ih jh => exact add_nonneg ih jh
  have positive := add_pos_of_nonneg_of_pos nn (b.Dpos (show 0 < m by omega))
  have upper : W + b.D 0 ≤ (1-delta r m B) * V := by
    have bg : (3:ℝ) < B := by exact_mod_cast hb
    have frac : 0 ≤ ((B:ℝ)-1) / (B:ℝ)^m := div_nonneg (by linarith) (by positivity)
    have lo : ((B:ℝ)-1) / (B:ℝ)^m * V ≤ b.D 0 :=
      (mul_le_mul_of_nonneg_left a.mass_K frac).trans b.large
    have ep := (bounds hr hm hs hb ht).1
    have saving := mul_le_mul_of_nonneg_left lo ep.le
    unfold delta
    simp only [div_eq_mul_inv] at saving ⊢
    linarith only [saving, cq]
  have las : 1 ≤ (q+g) (h-1) (h-1) := by
    simp only [Pi.add_apply, diag, b.last hm hh, last, sub_zero, mul_one]
    exact le_add_of_nonneg_right (pg.nonnegative _ _)
  refine ⟨_,liftPop pgq legal hh positive, ?_⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg h) positive upper).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg h) las) positive.le)

variable {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}

theorem conversion (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1))
    (hb : 3 < B) (ht : H (m-1) / (H (m-1)-r) < (B:ℝ)-2)
    (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ x, Att m x ∧ ratio E c h / (1-delta r m B) ≤ x := by
  obtain ⟨V,p,hp,o,v,last,bound⟩ := project a b pos
  obtain ⟨n,W,u,_,hu,ou,len,lu,pu,⟨bands⟩,eq⟩ := replicateBands hb hp o a.length_pos last hm
  obtain ⟨x,ax,lx⟩ := improve hu ou len lu pu bands hr hm hs hb ht
  refine ⟨x,ax,le_trans ?_ lx⟩
  have fp := sub_pos.mpr (bounds hr hm hs hb ht).2.2
  have vp : 0 < W := pos_of_mul_pos_right (eq ▸ (mul_pos (by positivity : 0 < (n:ℝ)) v) : 0 < (h:ℝ)*W) (by positivity)
  apply le_trans (div_le_div_of_nonneg_right bound fp.le)
  apply le_of_eq
  field_simp
  linarith only [eq]

/-- Include zero ratios before taking the least upper bound. -/
theorem uniform (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1))
    (hb : 3 < B) (ht : H (m-1) / (H (m-1)-r) < (B:ℝ)-2) :
    Cr r < Cr r / (1-delta r m B) ∧ Cr r / (1-delta r m B) ≤ Cr m := by
  obtain ⟨_,dp,dl⟩ := bounds hr hm hs hb ht
  have fp := sub_pos.mpr dl
  constructor
  · apply (lt_div_iff₀ fp).mpr
    exact mul_lt_of_lt_one_right (lt_of_lt_of_le zero_lt_one (one_le_cap hr)) (sub_lt_self _ dp)
  apply (div_le_iff₀ fp).mpr
  apply csSup_le (show {x | Att r x}.Nonempty from ⟨1,one_att hr⟩)
  rintro x ⟨I,C,fi,fc,dc,E,c,n,a,b,rfl⟩
  by_cases pos : 0 < ratio E c n
  · obtain ⟨y,ay,le⟩ := conversion hr hm hs hb ht a b pos
    exact (div_le_iff₀ fp).mp (le.trans (att_le ay))
  exact (le_of_not_gt pos).trans (mul_nonneg
    (zero_le_one.trans (one_le_cap (show 1 ≤ m by omega))) fp.le)

theorem strict (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1)) : Cr r < Cr m := by
  obtain ⟨B,hb,ht⟩ := chooseBase hs
  obtain ⟨lt,le⟩ := uniform hr hm hs hb ht
  exact lt.trans_le le

end Aporilume.SeqPAV.Cap.Variable
