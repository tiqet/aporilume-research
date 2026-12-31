import Expected
import Aporilume.SeqPAV.Cap

/-! The verifier's statements derived from the public exports. Set equality in both directions. -/

open Finset Filter Topology

namespace Verify

open Aporilume.SeqPAV (Election Legal)
open Aporilume.SeqPAV.Cap (Att Cr factor capped)

universe a b
variable {V : Type a} {C : Type b} [Fintype V] [DecidableEq C] {n r m : ℕ}

/-- The implementation's election carried by the same data. -/
def el (A : V → Finset C) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : Election V C := ⟨A, w, hw⟩

omit [Fintype V] in
theorem hits_eq (E : Election V C) (p : ℕ → C) (i : V) {s : ℕ} (hs : s ≤ n+1) :
    Aporilume.SeqPAV.hits E p i 0 s = before E.approves (fun u : Fin (n+1) => p u) s i := by
  unfold Aporilume.SeqPAV.hits before
  simp only [zero_add, sum_boole, Nat.cast_id]
  refine card_bij' (fun d hd => ⟨d, (mem_range.mp (mem_filter.mp hd).1).trans_le hs⟩)
    (fun u _ => u.val) ?_ ?_ ?_ ?_
  · intro d hd
    have := mem_filter.mp hd
    simpa using ⟨mem_range.mp this.1, this.2⟩
  · intro u hu
    have := (mem_filter.mp hu).2
    simpa using this
  · intros; rfl
  · intros; rfl

omit [Fintype V] in
theorem total_eq (E : Election V C) (p : ℕ → C) (i : V) :
    Aporilume.SeqPAV.hits E p i 0 (n+1) = total E.approves (fun u : Fin (n+1) => p u) i := by
  rw [hits_eq E p i le_rfl]
  unfold before total
  congr 1
  ext u
  simp

theorem score_eq (E : Election V C) (p : ℕ → C) (x : C) {s : ℕ} (hs : s ≤ n+1) :
    Aporilume.SeqPAV.score E p s x =
      score E.approves E.weight (fun u : Fin (n+1) => p u) s x := by
  unfold Aporilume.SeqPAV.score score Aporilume.SeqPAV.denom
  refine sum_congr rfl fun i _ => ?_
  rw [hits_eq E p i hs]
  push_cast
  rfl

/-- Legality is the same notion, in both directions. -/
theorem legal_iff (E : Election V C) (p : ℕ → C) :
    Legal E p (n+1) ↔ Run E.approves E.weight (fun u : Fin (n+1) => p u) := by
  constructor
  · intro a
    refine ⟨E.nonneg, a.positive, ?_, ?_⟩
    · intro u v e
      by_contra ne
      rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h) : u.val ≠ v.val) with l | l
      · exact a.fresh v v.isLt u l e
      · exact a.fresh u u.isLt v l e.symm
    · intro s x hx
      have := a.best s s.isLt x fun u hu => hx ⟨u, hu.trans s.isLt⟩ hu
      rwa [Aporilume.SeqPAV.gain, score_eq (n := n) E p x s.isLt.le,
        score_eq (n := n) E p _ s.isLt.le] at this
  · intro a
    refine ⟨a.positive, Nat.succ_pos n, ?_, ?_⟩
    · intro t ht u hu e
      have := a.greedy.1 (a₁ := ⟨u, hu.trans ht⟩) (a₂ := ⟨t, ht⟩) e
      exact hu.ne (congrArg Fin.val this)
    · intro t ht x hx
      rw [Aporilume.SeqPAV.gain, score_eq (n := n) E p x ht.le, score_eq (n := n) E p _ ht.le]
      exact a.greedy.2 ⟨t, ht⟩ x fun u hu => hx u hu

theorem ratio_eq (E : Election V C) (p : ℕ → C) :
    Aporilume.SeqPAV.Cap.ratio E p (n+1) =
      ratio E.approves E.weight (fun u : Fin (n+1) => p u) := by
  unfold Aporilume.SeqPAV.Cap.ratio ratio Aporilume.SeqPAV.gain
  rw [Nat.add_sub_cancel, score_eq (n := n) E p _ (Nat.le_succ n)]
  rfl

omit [Fintype V] in
theorem capped_iff (E : Election V C) (p : ℕ → C) :
    capped r E p (n+1) ↔ CapAt r E.approves E.weight (fun u : Fin (n+1) => p u) := by
  unfold capped CapAt
  simp only [total_eq]

/-- Any continuation of a finite run. The tail is irrelevant by the lemmas above. -/
def ext (c : Fin (n+1) → C) (t : ℕ) : C := if h : t < n+1 then c ⟨t, h⟩ else c 0

omit [DecidableEq C] in
theorem ext_restrict (c : Fin (n+1) → C) : (fun u : Fin (n+1) => ext c u) = c := by
  funext u; simp [ext]

theorem run_legal {A : V → Finset C} {w : V → ℝ} {c : Fin (n+1) → C} (a : Run A w c) :
    Legal (el A w a.nonneg) (ext c) (n+1) := by
  rw [legal_iff, ext_restrict]; exact a

theorem run_ratio {A : V → Finset C} {w : V → ℝ} {c : Fin (n+1) → C} (a : Run A w c) :
    Aporilume.SeqPAV.Cap.ratio (el A w a.nonneg) (ext c) (n+1) = ratio A w c := by
  rw [ratio_eq, ext_restrict]; rfl

theorem run_cap {A : V → Finset C} {w : V → ℝ} {c : Fin (n+1) → C} (a : Run A w c) :
    capped r (el A w a.nonneg) (ext c) (n+1) ↔ CapAt r A w c := by
  rw [capped_iff, ext_restrict]; rfl

/-! ### Renaming voters and candidates -/

section rename
variable {V' : Type*} {C' : Type*} [Fintype V'] [DecidableEq C'] (f : V ≃ V') (g : C ≃ C')
  (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C)

def reA (i : V') : Finset C' := (A (f.symm i)).map g.toEmbedding
def reW (i : V') : ℝ := w (f.symm i)
def reC (u : Fin (n+1)) : C' := g (c u)

omit [Fintype V] [DecidableEq C] [Fintype V'] [DecidableEq C'] in
theorem mem_re (i : V') (x : C) : g x ∈ reA f g A i ↔ x ∈ A (f.symm i) := by simp [reA]

theorem score_re (s : ℕ) (x : C) :
    score (reA f g A) (reW f w) (reC g c) s (g x) = score A w c s x := by
  unfold score
  rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun i _ => ?_
  have e : before (reA f g A) (reC g c) s (f i) = before A c s i := by
    unfold before reC; simp only [mem_re, Equiv.symm_apply_apply]
  rw [e]
  simp only [mem_re, Equiv.symm_apply_apply, reW]

theorem run_re (a : Run A w c) : Run (reA f g A) (reW f w) (reC g c) := by
  refine ⟨fun i => a.nonneg _, ?_, g.injective.comp a.greedy.1, ?_⟩
  · have : ∑ i, reW f w i = ∑ i, w i := Equiv.sum_comp f.symm w
    rw [this]; exact a.positive
  · intro s y hy
    obtain ⟨x, rfl⟩ := g.surjective y
    change score _ _ _ _ _ ≤ score _ _ _ _ (g (c s))
    rw [score_re, score_re]
    exact a.greedy.2 s x fun u hu e => hy u hu (congrArg g e)

theorem ratio_re : ratio (reA f g A) (reW f w) (reC g c) = ratio A w c := by
  unfold ratio
  have : ∑ i, reW f w i = ∑ i, w i := Equiv.sum_comp f.symm w
  rw [this]
  change _ * score _ _ _ _ (g (c _)) / _ = _
  rw [score_re]

omit [Fintype V] [Fintype V'] in
theorem cap_re (a : CapAt r A w c) : CapAt r (reA f g A) (reW f w) (reC g c) := by
  intro i hi
  have e : total (reA f g A) (reC g c) i = total A c (f.symm i) := by
    unfold total reC; simp only [mem_re]
  rw [e]; exact a _ hi

end rename

/-! ### The attainable sets coincide -/

theorem att_unpack {q : ℝ} (a : Att r q) :
    ∃ (v k n : ℕ) (A : Fin v → Finset (Fin k)) (w : Fin v → ℝ) (c : Fin (n+1) → Fin k),
      Run A w c ∧ CapAt r A w c ∧ ratio A w c = q := by
  obtain ⟨I, D, fi, fd, dd, E, p, h, leg, cap, rfl⟩ := a
  obtain ⟨n, rfl⟩ : ∃ n, h = n+1 := ⟨h-1, by have := leg.length_pos; omega⟩
  refine ⟨_, _, n, _, _, _, run_re (Fintype.equivFin I) (Fintype.equivFin D) _ _ _
    ((legal_iff E p).mp leg), cap_re _ _ _ _ _ ((capped_iff E p).mp cap), ?_⟩
  rw [ratio_re, ratio_eq]

theorem ratios_eq (r : ℕ) : ratios r = {q | Att r q} := by
  ext q
  constructor
  · rintro ⟨v, k, n, A, w, c, a, cap, rfl⟩
    exact ⟨Fin v, Fin k, inferInstance, inferInstance, inferInstance, el A w a.nonneg, ext c,
      n+1, run_legal a, (run_cap a).mpr cap, run_ratio a⟩
  · exact att_unpack

/-- The union of capped sets loses no legal input. -/
theorem allRatios_eq : allRatios = {q | ∃ r, Att r q} := by
  ext q
  constructor
  · rintro ⟨v, k, n, A, w, c, a, rfl⟩
    refine ⟨n+1, (ratios_eq (n+1)).subset ⟨v, k, n, A, w, c, a, fun i _ => ?_, rfl⟩⟩
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · rintro ⟨r, h⟩
    obtain ⟨v, k, n, A, w, c, a, _, e⟩ := att_unpack h
    exact ⟨v, k, n, A, w, c, a, e⟩

theorem CC_eq (r : ℕ) : CC r = Cr r := by unfold CC Cr; rw [ratios_eq]
theorem Cstar_eq : Cstar = Aporilume.SeqPAV.Cap.star := by
  unfold Cstar Aporilume.SeqPAV.Cap.star; rw [allRatios_eq]

theorem H_succ (n : ℕ) : H (n+1) = H n + 1 / ((n+1 : ℕ) : ℝ) := by
  unfold H
  have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext j; simp only [mem_Icc, mem_insert]; omega
  rw [e, sum_insert (by simp), add_comm]

theorem H_eq (n : ℕ) : H n = Aporilume.SeqPAV.Cap.H n := by
  induction n with
  | zero => simp [H, Aporilume.SeqPAV.Cap.H]
  | succ n ih =>
    rw [H_succ, ih]
    unfold Aporilume.SeqPAV.Cap.H
    rw [sum_range_succ]; push_cast; rw [add_comm (1:ℝ)]

theorem fac_eq (m : ℕ) : fac m = factor m := by
  unfold fac factor; rw [div_eq_mul_inv]

/-! ### The verifier's statements -/

theorem lemma21 : Lemma21 := by
  have bd (r : ℕ) : BddAbove (ratios r) := ⟨13/3, fun q hq =>
    Aporilume.SeqPAV.Cap.att_bound ((ratios_eq r).subset hq)⟩
  have ub : 13/3 ∈ upperBounds allRatios := fun q hq => by
    obtain ⟨r, h⟩ := allRatios_eq.subset hq
    exact Aporilume.SeqPAV.Cap.att_bound h
  have one (r : ℕ) (hr : 1 ≤ r) : (1:ℝ) ∈ ratios r :=
    (ratios_eq r).superset (Aporilume.SeqPAV.Cap.one_att hr)
  have ne : allRatios.Nonempty :=
    ⟨1, allRatios_eq.superset ⟨1, Aporilume.SeqPAV.Cap.one_att le_rfl⟩⟩
  refine ⟨isLUB_csSup ne ⟨_, ub⟩, csSup_le ne ub, fun r hr => ?_⟩
  refine ⟨isLUB_csSup ⟨1, one r hr⟩ (bd r), le_csSup (bd r) (one r hr), ?_⟩
  rw [CC_eq, Cstar_eq]
  exact Aporilume.SeqPAV.Cap.cap_le_star hr

theorem hypS_iff (r m : ℕ) : hypS r m ↔ 4*(r:ℝ) ≤ Aporilume.SeqPAV.Cap.H (m-1) := by
  unfold hypS; rw [H_eq]
theorem hypR_iff (r m : ℕ) :
    hypR r m ↔ 4*(r:ℝ)*Aporilume.SeqPAV.Cap.H r ≤ Aporilume.SeqPAV.Cap.H (m-1) := by
  unfold hypR; rw [H_eq, H_eq]

theorem conversion_S : Conversion hypS := by
  intro r m hr hm hs V C _ _ _ n A w c a cap pos
  rw [← run_ratio a] at pos ⊢
  obtain ⟨x, hx, le⟩ := Aporilume.SeqPAV.Cap.conversionS hr hm ((hypS_iff r m).mp hs)
    (run_legal a) ((run_cap a).mpr cap) pos
  obtain ⟨v, k, n', A', w', c', a', cap', rfl⟩ := att_unpack hx
  exact ⟨v, k, n', A', w', c', a', cap', by rwa [fac_eq]⟩

theorem conversion_R : Conversion hypR := by
  intro r m hr hm hs V C _ _ _ n A w c a cap pos
  rw [← run_ratio a] at pos ⊢
  obtain ⟨x, hx, le⟩ := Aporilume.SeqPAV.Cap.conversionR hr hm ((hypR_iff r m).mp hs)
    (run_legal a) ((run_cap a).mpr cap) pos
  obtain ⟨v, k, n', A', w', c', a', cap', rfl⟩ := att_unpack hx
  exact ⟨v, k, n', A', w', c', a', cap', by rwa [fac_eq]⟩

theorem theorem12_S : Theorem12 hypS := by
  intro r m hr hm hs
  rw [CC_eq, CC_eq, Cstar_eq, fac_eq]
  exact Aporilume.SeqPAV.Cap.theoremS hr hm ((hypS_iff r m).mp hs)

theorem theorem12_R : Theorem12 hypR := by
  intro r m hr hm hs
  rw [CC_eq, CC_eq, Cstar_eq, fac_eq]
  exact Aporilume.SeqPAV.Cap.theoremR hr hm ((hypR_iff r m).mp hs)

theorem eligible_R : Eligible hypR := by
  intro r hr
  obtain ⟨m, hm, h⟩ := Aporilume.SeqPAV.Cap.eligible r hr
  exact ⟨m, hm, (hypR_iff r m).mpr h⟩

theorem eligible_S : Eligible hypS := by
  intro r hr
  obtain ⟨m, hm, h⟩ := Aporilume.SeqPAV.Cap.eligible r hr
  exact ⟨m, hm, (hypS_iff r m).mpr (Aporilume.SeqPAV.Cap.weakenR hr h)⟩

/-- Recomputed from the fixed-base bound and eligibility, not taken from `separation`. -/
theorem separation : Separation := by
  intro r hr
  obtain ⟨m, hm, h⟩ := eligible_S r hr
  obtain ⟨x, y, z, _⟩ := theorem12_S r m hr hm h
  exact z.trans_le (y.trans x)

/-- For voters and candidates in any universes. -/
theorem nonAttained_univ (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) (a : Run A w c) :
    ratio A w c < Cstar := by
  rw [← run_ratio a, Cstar_eq]
  exact Aporilume.SeqPAV.Cap.nonattainment (run_legal a)

theorem nonAttained : NonAttained := fun _ _ _ _ _ _ A w c a => nonAttained_univ A w c a

theorem sequenceClaim : SequenceClaim := by
  intro V C _ _ _ n A w c a lim
  rw [tendsto_atTop]
  intro r
  have lim' : Tendsto (fun j => Aporilume.SeqPAV.Cap.ratio (el (A j) (w j) (a j).nonneg)
      (ext (c j)) (n j + 1)) atTop (𝓝 Aporilume.SeqPAV.Cap.star) := by
    rw [← Cstar_eq, funext fun j => run_ratio (a j)]; exact lim
  have ev := Aporilume.SeqPAV.Cap.eventual _ _ _ (fun j => run_legal (a j)) lim' (r+1) (by omega)
  refine ev.mono fun j => ?_
  rintro ⟨i, hi, lt⟩
  have e := total_eq (n := n j) (el (A j) (w j) (a j).nonneg) (ext (c j)) i
  rw [ext_restrict] at e
  rw [e] at lt
  have le : total (A j) (c j) i ≤ largest (A j) (w j) (c j) :=
    le_sup (f := total (A j) (c j)) (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have : r+1 < total (A j) (c j) i := lt
  omega

theorem increasing : Increasing := by
  refine ⟨fun r s hr hs => ?_, ?_⟩
  · rw [CC_eq, CC_eq]; exact Aporilume.SeqPAV.Cap.cap_mono hr hs
  · rw [Cstar_eq, show CC = Cr from funext CC_eq]; exact Aporilume.SeqPAV.Cap.cap_limit

end Verify
