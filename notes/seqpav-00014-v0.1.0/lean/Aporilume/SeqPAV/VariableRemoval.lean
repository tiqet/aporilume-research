import Aporilume.SeqPAV.VariableBudget

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

namespace Partition
variable (b : Partition p h m B)

/-- The used portions are always taken from the original profile. -/
private theorem portions (a : Pop h r V p) (rule : Split) (hr : 1 ≤ r)
    (n : ℕ) (hn : n ≤ m-1) :
    ∃ W q, Pop h r W q ∧
      W ≤ b.spent n * V - ∑ i ∈ range n, b.theta i * (K p (b.cut (i+1)) / r) ∧
      ∀ s t : ℕ, s ≤ t →
        let z := (b.spent n - ∑ i ∈ range n, if t < b.cut (i+1) then b.theta i else 0) * p s t
        q s t ≤ z ∧ (s = t → q s t = z) := by
  induction n with
  | zero => exact ⟨0, 0, .zero, by simp [spent], by simp [spent]⟩
  | succ n ih =>
    obtain ⟨W,q,pq,cq,sq⟩ := ih (by omega)
    obtain ⟨U,u,pu,cu,su⟩ := a.cut rule hr (b.cut (n+1))
    have tn := b.theta_pos (show n < m-1 by omega)
    have e : b.spent (n+1) = b.spent n + b.theta n := sum_range_succ _ _
    refine ⟨_, _, pq.add (pu.scaled _ tn), ?_, ?_⟩
    · rw [e, sum_range_succ]
      linarith only [cq, mul_le_mul_of_nonneg_left cu tn]
    · intro s t st
      specialize sq s t st
      dsimp only at sq ⊢
      rw [Pi.add_apply, Pi.add_apply, su s t st, e, sum_range_succ]
      split
      · constructor
        · linarith only [sq.1]
        · intro eq; linarith only [sq.2 eq]
      · rename_i hnt
        constructor
        · have f := a.anti (le_max_left s (b.cut (n+1))) t
          linarith only [sq.1, mul_le_mul_of_nonneg_left f tn]
        · intro eq
          rw [max_eq_left (show b.cut (n+1) ≤ s by omega)]
          linarith only [sq.2 eq]

theorem removal (a : Pop h r V p) (rule : Split) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ∃ W q, Pop h r W q ∧ W ≤ V - (1+epsilon r m B)*b.D 0 ∧
      (∀ s t : ℕ, s ≤ t → q s t ≤ (1-b.loss t) * p s t) ∧
      ∀ s, q s s = (1-b.loss s) * p s s := by
  obtain ⟨W,q,pq,cq,sq⟩ := b.portions a rule hr (m-1) le_rfl
  have tb := b.budget hm
  refine ⟨_, _, pq.add (a.scaled _ (sub_nonneg.mpr tb)), ?_, ?_, ?_⟩
  · linarith only [cq, b.saving a hr]
  · intro s t st
    change q s t + (1 - b.spent (m-1)) * p s t ≤ _
    unfold loss
    linarith only [(sq s t st).1]
  · intro s
    change q s s + (1 - b.spent (m-1)) * p s s = _
    unfold loss
    linarith only [(sq s s le_rfl).2 rfl]

/-- The product's diagonal advantage pays for every intervening cut. -/
theorem repaired {q g : Mat} (hm : 2 ≤ m) (a : Pop h r V p) (o : Ordered h p)
    (off : ∀ s t : ℕ, s ≤ t → q s t ≤ (1-b.loss t) * p s t)
    (diag : ∀ s, q s s = (1-b.loss s) * p s s)
    (prod : ∀ i < m, ∀ j < m, ∀ s t : ℕ, b.InBand i s → b.InBand j t → s ≤ t →
      g s s = b.D 0 * p s s / ((1 + (i : ℝ)) * b.D i) ∧
      g s t ≤ b.D 0 * p t t / ((1 + (i : ℝ)) * b.D j)) : Ordered h (q+g) := by
  intro s t st ht
  obtain ⟨i,hi,bi⟩ := b.band_exists (st.trans_lt ht)
  obtain ⟨j,hj,bj⟩ := b.band_exists ht
  have ij : i ≤ j := by
    by_contra! ji
    exact (not_lt.mpr ((b.cut_le ji hi.le).trans (bi.1.trans st))) bj.2
  obtain ⟨gs,gt⟩ := prod i hi j hj s t bi bj st
  have u := (off s t st).trans (mul_le_mul_of_nonneg_left (o s t st ht)
    (sub_nonneg.mpr (b.loss_le hm t)))
  have dp := b.Dpos (show 0 < m by omega)
  have dj := b.Dpos hj
  have v := gt.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.fall o st ht) dp.le) (by positivity))
  have zz := mul_le_mul_of_nonneg_right (b.telescope ij hj) (a.nonnegative s s)
  rw [b.loss_eq hj bj] at u
  simp only [Pi.add_apply, diag s, gs, b.loss_eq hi bi]
  simp only [div_eq_mul_inv, mul_inv_rev] at zz v ⊢
  linarith only [zz, v, u]

theorem last (hm : 2 ≤ m) (hh : 0 < h) : b.loss (h-1) = 0 := by
  have hi : m-1 < m := by omega
  have e : b.cut (m-1+1) = h := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), b.finish]
  have lt := b.inc _ hi
  rw [b.loss_eq hi (show b.InBand (m-1) (h-1) from ⟨by omega,by omega⟩), sub_self]

end Partition

end Aporilume.SeqPAV.Cap.Variable