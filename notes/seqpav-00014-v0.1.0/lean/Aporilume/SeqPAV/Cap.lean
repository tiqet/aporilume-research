import Aporilume.SeqPAV.CapCuts
import Aporilume.SeqPAV.CapBridge
import Aporilume.SeqPAV.CapProduct
import Aporilume.SeqPAV.CapMarker
import Aporilume.SeqPAV.CapCopies
import Aporilume.SeqPAV.CapSup
import Aporilume.SeqPAV.CapRemoval

open Finset Filter Topology
noncomputable section
namespace Aporilume.SeqPAV.Cap

variable {h r m : ℕ} {V : ℝ} {p : Mat}

/-- A rank-ordered copy block has the first score of the input in every copy.
This bounds every increment relative to the cumulative score. -/
theorem spread (a : Pop h r V p) (o : Ordered h p) (hh : 0 < h)
    (last : p (h-1) (h-1) = 1) (hm : 2 ≤ m) :
    ∃ n W u, Pop n r W u ∧ Ordered n u ∧ 0 < n ∧ u (n-1) (n-1) = 1 ∧
      (∀ s < n, 0 < u s s) ∧ Nonempty (Bands u n m) ∧ (n:ℝ) * V = h * W := by
  let N := (4:ℕ)^m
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
  refine ⟨_,_,_,hu,ou,len,lu,pos,makeBands hm len pos ?_,?_⟩
  · intro s hs
    have sub : N ≤ h*N := by simpa using Nat.mul_le_mul_right N hh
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
    have f := hu.fall ou (Nat.zero_le s) hs
    rw [e 0 len, Nat.zero_div] at f
    rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)^m),mul_comm]
    have cast : (4:ℝ)^m = N := by simp [N]
    rw [cast]
    exact (mul_le_mul_of_nonneg_left f (by positivity)).trans l
  · push_cast; ring

/-- The order need not be legal after removal. Legality is proved only after adding g. -/
theorem improve (a : Pop h r V p) (o : Ordered h p) (hh : 0 < h)
    (last : p (h-1) (h-1) = 1) (pos : ∀ s < h, 0 < p s s) (b : Bands p h m)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1)) :
    ∃ x, Att m x ∧ (h:ℝ) / (factor m * V) ≤ x := by
  obtain ⟨W,q,pq,cq,off,diag⟩ := b.removal a marker hr hm hs
  obtain ⟨g,pg,prod⟩ := productPop b hm pos
  have pgq := (pq.widen (cap_lt hr hs).le).add pg
  have legal := b.repaired hm a o off diag prod
  have positive : 0 < W + b.D 0 := by
    have nn : 0 ≤ W := by
      clear cq off diag pgq legal
      induction pq with
      | zero => exact le_rfl
      | atom _ _ _ _ _ hw => exact hw
      | add _ _ ih jh => exact add_nonneg ih jh
    exact add_pos_of_nonneg_of_pos nn (b.Dpos (by omega))
  have upper : W + b.D 0 ≤ factor m * V := by
    have lo : 3 / (4:ℝ)^m * V ≤ b.D 0 :=
      (mul_le_mul_of_nonneg_left a.mass_K (by positivity : 0 ≤ 3 / (4:ℝ)^m)).trans b.large
    unfold factor
    linarith only [lo,cq]
  have las : 1 ≤ (q+g) (h-1) (h-1) := by
    simp only [Pi.add_apply, diag, b.last hm hh, last, sub_zero, mul_one]
    exact le_add_of_nonneg_right (pg.nonnegative _ _)
  refine ⟨_,liftPop pgq legal hh positive, ?_⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg h) positive upper).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg h) las) positive.le)

variable {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}

theorem conversionS (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1))
    (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ x, Att m x ∧ ratio E c h / factor m ≤ x := by
  obtain ⟨V,p,hp,o,v,last,bound⟩ := project a b pos
  obtain ⟨n,W,u,hu,ou,len,lu,pu,⟨bands⟩,eq⟩ := spread hp o a.length_pos last hm
  obtain ⟨x,ax,lx⟩ := improve hu ou len lu pu bands hr hm hs
  refine ⟨x,ax,le_trans ?_ lx⟩
  have fp := (factor_bounds hm).1
  have vp : 0 < W := pos_of_mul_pos_right (eq ▸ (mul_pos (by positivity : 0 < (n:ℝ)) v) : 0 < (h:ℝ)*W) (by positivity)
  apply le_trans (div_le_div_of_nonneg_right bound fp.le)
  apply le_of_eq
  field_simp
  linarith only [eq]

theorem conversionR (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ)*H r ≤ H (m-1))
    (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ x, Att m x ∧ ratio E c h / factor m ≤ x :=
  conversionS hr hm (weakenR hr hs) a b pos

theorem theoremS (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1)) :
    Cr m ≤ star ∧ Cr r / factor m ≤ Cr m ∧ Cr r < Cr r / factor m ∧
      3 / ((4:ℝ)^m - 3) ≤ star - Cr r := by
  apply from_conversion hr hm
  rintro _ ⟨I,C,fi,fc,dc,E,c,n,leg,cap,rfl⟩ pos
  exact conversionS hr hm hs leg cap pos

theorem theoremR (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ)*H r ≤ H (m-1)) :
    Cr m ≤ star ∧ Cr r / factor m ≤ Cr m ∧ Cr r < Cr r / factor m ∧
      3 / ((4:ℝ)^m - 3) ≤ star - Cr r := theoremS hr hm (weakenR hr hs)

theorem separation (r : ℕ) (hr : 1 ≤ r) : Cr r < star := by
  obtain ⟨n,hn,hs⟩ := eligible r hr
  obtain ⟨le,mid,lt,_⟩ := theoremR hr hn hs
  exact lt.trans_le (mid.trans le)

omit [Fintype I] in
theorem length_cap (E : Election I C) (c : ℕ → C) (n : ℕ) : capped n E c n := by
  intro i _
  calc
    hits E c i 0 n ≤ ∑ _j ∈ range n, 1 := by
      apply sum_le_sum
      intro j _
      split <;> omega
    _ = n := by simp

theorem nonattainment (a : Legal E c h) : ratio E c h < star :=
  (att_le (transport a (length_cap E c h))).trans_lt (separation h a.length_pos)

/-- The voter and candidate types may vary with the run. -/
theorem eventual {J D : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (D n)]
    (e : ∀ n, Election (J n) (D n)) (path : ∀ n, ℕ → D n) (len : ℕ → ℕ)
    (leg : ∀ n, Legal (e n) (path n) (len n))
    (lim : Tendsto (fun n => ratio (e n) (path n) (len n)) atTop (𝓝 star))
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ n in atTop, ∃ i, 0 < (e n).weight i ∧ r < hits (e n) (path n) i 0 (len n) := by
  apply (lim.eventually (lt_mem_nhds (separation r hr))).mono
  intro n hn
  change Cr r < ratio (e n) (path n) (len n) at hn
  by_contra! hbad
  exact (not_le_of_gt hn) (att_le (transport (leg n) hbad))

end Aporilume.SeqPAV.Cap
