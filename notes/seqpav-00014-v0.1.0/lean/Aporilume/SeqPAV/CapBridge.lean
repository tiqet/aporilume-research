import Aporilume.SeqPAV.CapModel

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap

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

theorem project (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h) :
    ∃ V p, Pop h r V p ∧ Ordered h p ∧ 0 < V ∧ p (h-1) (h-1) = 1 ∧ ratio E c h ≤ h / V := by
  have hl := Nat.sub_lt a.length_pos (by decide : 0 < 1)
  have he : matrix E c h (h-1) (h-1) = gain E c (h-1) := matrix_score hl.le hl
  have hg : 0 < gain E c (h-1) := by
    refine (gain_nonneg E c _).lt_of_ne fun e => ?_
    simp [ratio, ← e] at pos
  obtain ⟨W, hw, pw⟩ := matrix_pop b
  have wpos : 0 < W := hg.trans_le (he ▸ pop_bound pw (h-1) (h-1))
  refine ⟨_, _, pop_scale pw hg, ?_, div_pos wpos hg, ?_, ?_⟩
  · intro s t st th
    exact div_le_div_of_nonneg_right (matrix_order a s t st th) hg.le
  · rw [he, div_self hg.ne']
  · rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) wpos hw

-- Use one voter for each admissible support, including the empty support.
private abbrev Supports (h r : ℕ) := ((range h).powerset.filter fun T => T.card ≤ r)

private def Realized (h r : ℕ) (V : ℝ) (p : Mat) : Prop :=
  ∃ w : ↥(Supports h r) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = V ∧
    ∀ s t, (∑ i, w i * unitScore i.val s t) = p s t

private theorem singleton_realized (T : Finset ℕ) (sub : T ⊆ range h) (cap : T.card ≤ r)
    (w : ℝ) (hw : 0 ≤ w) : Realized h r w (fun s t => w * unitScore T s t) := by
  let j : ↥(Supports h r) := ⟨T, mem_filter.mpr ⟨mem_powerset.mpr sub, cap⟩⟩
  refine ⟨fun i => if j = i then w else 0, fun i => ?_, by simp, fun s t => ?_⟩
  · by_cases e : j = i <;> simp [e, hw]
  · simp [ite_mul, j]

private theorem combine {W : ℝ} {q : Mat} (u : Realized h r V p) (v : Realized h r W q) :
    Realized h r (V + W) (p + q) := by
  obtain ⟨w, hw, mw, sw⟩ := u
  obtain ⟨z, hz, mz, sz⟩ := v
  exact ⟨fun i => w i + z i, fun i => add_nonneg (hw i) (hz i),
    by rw [sum_add_distrib, mw, mz], fun s t => by simp only [add_mul, sum_add_distrib,
      sw, sz, Pi.add_apply]⟩

private theorem realize (hp : Pop h r V p) : Realized h r V p := by
  induction hp with
  | zero => exact ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  | atom T sub _ cap w hw => exact singleton_realized T sub cap w hw
  | add _ _ u v => exact combine u v

private theorem attain (hp : Realized h r V p) (o : Ordered h p) (hh : 0 < h) (hv : 0 < V) :
    Att r (h * p (h-1) (h-1) / V) := by
  obtain ⟨w, hw, mw, sw⟩ := hp
  let F : Election ↥(Supports h r) (Fin h) :=
    ⟨fun i => univ.filter fun x => x.val ∈ i.val, w, hw⟩
  let d : ℕ → Fin h := fun t => if ht : t < h then ⟨t, ht⟩ else ⟨0, hh⟩
  have val (t : ℕ) (ht : t < h) : (d t).val = t := by simp [d, ht]
  have support (i : ↥(Supports h r)) : ballot F d h i = i.val := by
    have sub := mem_powerset.mp (mem_filter.mp i.property).1
    ext t
    simp only [ballot, mem_filter, mem_range, F, mem_univ, true_and]
    exact ⟨fun a => by simpa only [val t a.1] using a.2, fun a => by
      have ht := mem_range.mp (sub a)
      exact ⟨ht, by rwa [val t ht]⟩⟩
  have eq {s t : ℕ} (hs : s < h) (ht : t < h) : score F d s (d t) = p s t := by
    rw [← matrix_score hs.le ht]
    unfold matrix
    simp only [support]
    exact sw s t
  have m : mass F = V := mw
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, F, d, h,
    ⟨m.symm ▸ hv, hh, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht u hu e
    have he := congrArg Fin.val e
    rw [val _ ht, val _ (hu.trans ht)] at he
    exact hu.ne he
  · intro s hs x hx
    have ex : d x.val = x := Fin.ext (val _ x.isLt)
    have st : s ≤ x.val := le_of_not_gt fun lt => hx _ lt ex
    calc
      score F d s x = score F d s (d x.val) := congrArg _ ex.symm
      _ = p s x.val := eq hs x.isLt
      _ ≤ p s s := o _ _ st x.isLt
      _ = gain F d s := (eq hs hs).symm
  · intro i _
    rw [← ballot_card, support]
    exact (mem_filter.mp i.property).2
  · have hl := Nat.sub_lt hh (by decide : 0 < 1)
    rw [ratio, m, gain, eq hl hl]

theorem liftPop (hp : Pop h r V p) (o : Ordered h p) (hh : 0 < h) (hv : 0 < V) :
    Att r (h * p (h-1) (h-1) / V) := attain (realize hp) o hh hv

/-- Restore all discarded mass as a blank voter, preserving the ratio exactly. -/
theorem transport (a : Legal E c h) (b : capped r E c h) : Att r (ratio E c h) := by
  obtain ⟨W, hw, pw⟩ := matrix_pop b
  have blank : Realized h r (mass E - W) 0 := by
    have z := singleton_realized (h := h) (r := r) ∅ (empty_subset _) (by simp)
      _ (sub_nonneg.mpr hw)
    simp only [unitScore, notMem_empty, ite_false, mul_zero] at z
    exact z
  have all := combine (realize pw) blank
  rw [add_sub_cancel, add_zero] at all
  have hl := Nat.sub_lt a.length_pos (by decide : 0 < 1)
  rw [ratio, gain, ← matrix_score hl.le hl]
  exact attain all (matrix_order a) a.length_pos a.positive

end Aporilume.SeqPAV.Cap
