import Aporilume.SeqPAV.Q1Budget

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

/-- The used portions are always taken from the original profile. -/
private theorem portions (a : Pop h r V p) (rule : Split) (hr : 1 ≤ r)
    (n : ℕ) (hn : n ≤ k) :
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
    have tn := b.theta_pos (show n < k by omega)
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

theorem removal (a : Pop h r V p) (hr : 1 ≤ r) :
    ∃ W q, Pop h r W q ∧ W ≤ V - b.D 0 * b.L / r ∧
      (∀ s t : ℕ, s ≤ t → q s t ≤ (1-b.loss t) * p s t) ∧
      ∀ s, q s s = (1-b.loss s) * p s s := by
  obtain ⟨W,q,pq,cq,sq⟩ := b.portions a marker hr k le_rfl
  have tb := b.budget
  refine ⟨_, _, pq.add (a.scaled _ (sub_nonneg.mpr tb)), ?_, ?_, ?_⟩
  · linarith only [cq, b.saving (r:=r)]
  · intro s t st
    change q s t + (1 - b.spent k) * p s t ≤ _
    unfold loss
    linarith only [(sq s t st).1]
  · intro s
    change q s s + (1 - b.spent k) * p s s = _
    unfold loss
    linarith only [(sq s s le_rfl).2 rfl]

theorem loss_tail {s : ℕ} (hs : b.InBand k s) : b.loss s = 0 := by
  rw [b.loss_eq (by omega) hs,sub_self]

theorem repaired {q : Mat} (a : Pop h r V p) (o : Ordered h p) (law : b.HeadLaw)
    (off : ∀ s u : ℕ, s ≤ u → q s u ≤ (1-b.loss u) * p s u)
    (diag : ∀ s, q s s = (1-b.loss s) * p s s) : Ordered h (q+b.g) := by
  intro s u su uh
  obtain ⟨i,hi,bi⟩ := b.band_exists (su.trans_lt uh)
  obtain ⟨j,hj,bj⟩ := b.band_exists uh
  have ij : i ≤ j := by
    by_contra! ji
    exact (not_lt.mpr ((b.cut_le ji hi.le).trans (bi.1.trans su))) bj.2
  have v := (off s u su).trans (mul_le_mul_of_nonneg_left (o s u su uh)
    (sub_nonneg.mpr (b.loss_le u)))
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · obtain ⟨gs,gu⟩ := law i lt j hj s u bi bj su
    have zz := mul_le_mul_of_nonneg_right (b.telescope ij hj) (a.nonnegative s s)
    rw [b.loss_eq hj bj] at v
    simp only [Pi.add_apply, diag s, gs, b.loss_eq hi bi]
    simp only [div_eq_mul_inv, mul_inv_rev] at zz gu ⊢
    linarith only [zz, gu, v]
  · have eq : j = i := by omega
    subst j
    rw [b.loss_tail bj] at v
    simp only [Pi.add_apply,diag s,b.loss_tail bi,b.symmetric (b.tail_iff.mp bi) su uh]
    exact add_le_add_left v _

theorem combine (a : Pop h r V p) (o : Ordered h p) (last : p (h-1) (h-1) = 1)
    (hr : 1 ≤ r) (cap : r < k+t) :
    ∃ W q, Pop h (k+t) W (q+b.g) ∧ Ordered h (q+b.g) ∧ 0 < W ∧ b.D 0 ≤ W ∧
      W ≤ V + (1-b.L/r)*b.D 0 ∧
      (q+b.g) (h-1) (h-1) = 1 + b.D 0 * t / (((k+t:ℕ):ℝ)*b.n) := by
  obtain ⟨U,q,pq,cq,off,diag⟩ := b.removal a hr
  obtain ⟨pg,law,_,lg⟩ := b.repair a o last
  have nn : 0 ≤ U := by
    clear cq off diag
    induction pq with
    | zero => exact le_rfl
    | atom _ _ _ _ _ hw => exact hw
    | add _ _ ih jh => exact add_nonneg ih jh
  have dp := b.Dpos (show 0 < k+1 by omega)
  refine ⟨_,q, (pq.widen cap.le).add pg, b.repaired a o law off diag,
    add_pos_of_nonneg_of_pos nn dp, le_add_of_nonneg_left nn, ?_, ?_⟩
  · simp only [div_eq_mul_inv] at cq ⊢
    linarith only [cq]
  · have lt := b.end_lt
    have tail : b.InBand k (h-1) := b.tail_iff.mpr (b.tail_mem.mpr ⟨by omega,by omega⟩)
    simp only [Pi.add_apply,diag,b.loss_tail tail,last,lg,sub_zero,mul_one]

end Cuts

end Aporilume.SeqPAV.Cap.Q1
