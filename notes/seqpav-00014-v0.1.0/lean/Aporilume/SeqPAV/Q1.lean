import Aporilume.SeqPAV.Q1Gain

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

/- CapBridge.project does not expose the individual diagonal coordinates.
   Reuse its private projection argument locally, returning these coordinates
   so the widths cannot refer to an unrelated order. -/
variable {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}
  {h r : ℕ} {V : ℝ} {p : Mat}

private def ballot (E : Election I C) (c : ℕ → C) (h : ℕ) (i : I) :=
  (range h).filter fun t => c t ∈ E.approves i

omit [Fintype I] in
private theorem ballot_count (i : I) {s : ℕ} (hs : s ≤ h) :
    count (ballot E c h i) s = hits E c i 0 s := by
  simp only [count, ballot, hits, zero_add, sum_boole, Nat.cast_id]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨a.1.trans_le hs, a.2⟩, a.1⟩⟩

omit [Fintype I] in
private theorem ballot_card (i : I) : (ballot E c h i).card = hits E c i 0 h := by
  simp [ballot, hits, sum_boole]

private def matrix (E : Election I C) (c : ℕ → C) (h : ℕ) : Mat :=
  fun s t => ∑ i, E.weight i * unitScore (ballot E c h i) s t

private theorem matrix_score {s t : ℕ} (hs : s ≤ h) (ht : t < h) :
    matrix E c h s t = score E c s (c t) := by
  apply sum_congr rfl
  intro i _
  rw [unitScore, ballot_count i hs]
  simp [ballot, ht, denom, mul_ite, div_eq_mul_inv]

private theorem matrix_order (a : Legal E c h) : Ordered h (matrix E c h) := by
  intro s t st th
  have sh := st.trans_lt th
  rw [matrix_score sh.le th, matrix_score sh.le sh]
  exact a.entry st th

private theorem matrix_pop (b : capped r E c h) :
    ∃ W ≤ mass E, Pop h r W (matrix E c h) := by
  classical
  unfold mass matrix
  induction (univ : Finset I) using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp only [sum_empty]; exact .zero⟩
  | @insert i S hi ih =>
    obtain ⟨W, hw, pw⟩ := ih
    let T := ballot E c h i
    have atom : ∃ w ≤ E.weight i, Pop h r w (fun s t => E.weight i * unitScore T s t) := by
      rcases (E.nonneg i).eq_or_lt with hz | hp
      · refine ⟨0, hz.le, ?_⟩
        simp only [← hz, zero_mul]
        exact .zero
      by_cases ne : T.Nonempty
      · exact ⟨_, le_rfl, .atom T (filter_subset _ _) ne
          (by unfold T; rw [ballot_card]; exact b i hp) _ hp.le⟩
      · refine ⟨0, hp.le, ?_⟩
        simp only [unitScore, not_nonempty_iff_eq_empty.mp ne, notMem_empty, ite_false, mul_zero]
        exact .zero
    obtain ⟨w, hw', pw'⟩ := atom
    simp only [sum_insert hi]
    exact ⟨_, add_le_add hw' hw, pw'.add pw⟩

private theorem pop_bound (hp : Pop h r V p) (s t : ℕ) : p s t ≤ V := by
  induction hp with
  | zero => exact le_rfl
  | atom T _ _ _ w hw =>
    apply mul_le_of_le_one_right hw
    unfold unitScore
    split
    · exact div_le_self zero_le_one (by simp)
    · exact zero_le_one
  | add _ _ u v => exact add_le_add u v

private theorem pop_scale (hp : Pop h r V p) {d : ℝ} (hd : 0 < d) :
    Pop h r (V / d) (fun s t => p s t / d) := by
  induction hp with
  | zero => simp only [Pi.zero_apply, zero_div]; exact .zero
  | atom T sub ne cap w hw =>
    simp only [mul_div_right_comm w _ d]
    exact .atom T sub ne cap _ (div_nonneg hw hd.le)
  | add _ _ u v => simp only [Pi.add_apply, add_div]; exact u.add v

private theorem projectDiagonal (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ V p, Pop h r V p ∧ Ordered h p ∧ 0 < V ∧ p (h-1) (h-1) = 1 ∧ ratio E c h ≤ h / V ∧
      ∀ i < h, p i i = gain E c i / gain E c (h-1) := by
  have hl := Nat.sub_lt a.length_pos (by decide : 0 < 1)
  have he : matrix E c h (h-1) (h-1) = gain E c (h-1) := matrix_score hl.le hl
  have hg : 0 < gain E c (h-1) := by
    refine (gain_nonneg E c _).lt_of_ne fun e => ?_
    simp [ratio, ← e] at pos
  obtain ⟨W, hw, pw⟩ := matrix_pop b
  have wpos : 0 < W := hg.trans_le (he ▸ pop_bound pw (h-1) (h-1))
  refine ⟨_, _, pop_scale pw hg, ?_, div_pos wpos hg, ?_, ?_, ?_⟩
  · intro s t st th
    exact div_le_div_of_nonneg_right (matrix_order a s t st th) hg.le
  · rw [he, div_self hg.ne']
  · rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) wpos hw

  · intro i hi
    rw [matrix_score hi.le hi]
    rfl

/-- The diagonal of every copy is the normalized original gain, even at ties. -/
theorem replicate {J : ℕ} (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h)
    (jp : 0 < J) :
    ∃ V p, Pop (h*J) r V p ∧ Ordered (h*J) p ∧ 0 < V ∧ p (h*J-1) (h*J-1) = 1 ∧
      (∀ i < h*J, p i i = gain E c (i/J) / gain E c (h-1)) ∧
      ratio E c h ≤ (h*J:ℕ) / V ∧ ((h*J:ℕ):ℝ) / V ≤ Cr r := by
  obtain ⟨W,u,pu,ou,wp,last,le,diag⟩ := projectDiagonal a b pos
  have hh := a.length_pos
  have hj : 0 < h*J := by positivity
  obtain ⟨p,hp,o,e⟩ := copies pu ou hh J jp
  have idx : (h*J-1) / J = h-1 := by
    apply le_antisymm
    · have hlt : (h*J-1)/J < h := (Nat.div_lt_iff_lt_mul jp).mpr (by omega)
      omega
    · rw [Nat.le_div_iff_mul_le jp, Nat.sub_mul, one_mul]; omega
  have lp : p (h*J-1) (h*J-1) = 1 := by rw [e _ (by omega),idx,last]
  have vp : 0 < W * J := by positivity
  refine ⟨_,_,hp,o,vp,lp,?_,?_,Cuts.cap_bound hp o lp vp hj⟩
  · intro i hi
    exact (e i hi).trans (diag _ ((Nat.div_lt_iff_lt_mul jp).mpr hi))
  · rw [Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (J:ℝ) ≠ 0)]
    exact le

/-- Input-level finite Q1. The projection precedes the universal quantifier over cuts. -/
theorem conversion {J k t : ℕ} {U : ℝ} (a : Legal E c h) (b : capped r E c h)
    (pos : 0 < ratio E c h) (jp : 0 < J) (hr : 1 ≤ r) (cap : r < k+t) (ub : Cr r ≤ U) :
    ∃ V p, Pop (h*J) r V p ∧ Ordered (h*J) p ∧ 0 < V ∧ p (h*J-1) (h*J-1) = 1 ∧
      (∀ i < h*J, p i i = gain E c (i/J) / gain E c (h-1)) ∧
      ratio E c h ≤ ((h*J:ℕ):ℝ) / V ∧ ((h*J:ℕ):ℝ) / V ≤ Cr r ∧
      ∀ d : Cuts p (h*J) k t, 0 < d.M + 1 - d.L/r ∧
        ∃ x, Att (k+t) x ∧ (1+d.G r U) * ratio E c h ≤ x := by
  obtain ⟨W,u,pu,ou,wp,last,diag,le,upper⟩ := replicate a b pos jp
  refine ⟨_,_,pu,ou,wp,last,diag,le,upper,fun d => ⟨d.denominator pu hr,?_⟩⟩
  by_cases gainful : 0 < d.G r U
  · obtain ⟨x,hit,bound⟩ := d.guarantee pu ou last wp hr cap ub
    exact ⟨x,hit,(mul_le_mul_of_nonneg_left le (by positivity)).trans bound⟩
  · have old : capped (k+t) E c h := fun i hi => (b i hi).trans cap.le
    exact ⟨_,transport a old, mul_le_of_le_one_left pos.le (by linarith [le_of_not_gt gainful])⟩

end Aporilume.SeqPAV.Cap.Q1
