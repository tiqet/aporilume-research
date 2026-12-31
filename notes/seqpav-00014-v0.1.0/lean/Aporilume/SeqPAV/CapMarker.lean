import Aporilume.SeqPAV.CapModel

/-! Finite marker replacement (Note 00014, §3, ordered split only). Reveal the last object
of a uniform order. While a marker remains, the last object cannot be retained,
so the replacement is the equal mixture of the smaller replacements. -/
open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap

private theorem markerScale {h r : ℕ} {w : ℝ} {p : Mat} (hp : Pop h r w p)
    (a : ℝ) (ha : 0 ≤ a) : Pop h r (a * w) (fun s t => a * p s t) := by
  induction hp with
  | zero => simp; exact Pop.zero
  | atom T sub ne cap w hw =>
    simpa only [mul_assoc] using Pop.atom T sub ne cap (a * w) (mul_nonneg ha hw)
  | add _ _ ih jh =>
    rw [mul_add]
    simpa only [Pi.add_def, mul_add] using Pop.add ih jh

private theorem markerSum {h r : ℕ} (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Mat)
    (each : ∀ x ∈ T, ∃ q : Mat, Pop h r (w x) q ∧ ∀ s t : ℕ, s ≤ t → q s t = f x s t) :
    ∃ q : Mat, Pop h r (∑ x ∈ T, w x) q ∧ ∀ s t : ℕ, s ≤ t → q s t = ∑ x ∈ T, f x s t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simpa using (Pop.zero : Pop h r 0 0), by simp⟩
  | @insert x T hx ih =>
    obtain ⟨p, hp, ep⟩ := each x (mem_insert_self ..)
    obtain ⟨q, hq, eq⟩ := ih (fun y hy => each y (mem_insert_of_mem hy))
    rw [sum_insert hx]
    refine ⟨p + q, hp.add hq, fun s t st => ?_⟩
    simp only [Pi.add_apply, ep s t st, eq s t st, sum_insert hx]

private theorem markerErase {T : Finset ℕ} {x : ℕ} (hx : x ∈ T) (n : ℕ) :
    (count (T.erase x) n : ℝ) = count T n - (if x < n then 1 else 0) := by
  unfold count
  rw [filter_erase]
  split
  next h =>
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_erase_add_one (mem_filter.mpr ⟨hx, h⟩)
  next h => simp [erase_eq_of_notMem (show x ∉ T.filter (· < n) by simp [h])]

private theorem markerMass (T : Finset ℕ) (big : 1 < T.card) (n : ℕ) :
    1 / (T.card : ℝ) * (∑ x ∈ T, (1 - (count (T.erase x) n : ℝ) / (T.erase x).card)) =
      1 - (count T n : ℝ) / T.card := by
  have b : 1 < (T.card : ℝ) := by exact_mod_cast big
  have pos : 0 < (T.card : ℝ) := by linarith
  have d : 0 < (T.card : ℝ) - 1 := by linarith
  have e : ∀ x ∈ T, ((T.erase x).card : ℝ) = (T.card : ℝ) - 1 := by
    intro x hx
    rw [eq_sub_iff_add_eq]
    exact_mod_cast card_erase_add_one hx
  simp_rw [sum_sub_distrib]
  rw [sum_congr rfl (fun x hx => by rw [e x hx, markerErase hx n] :
      ∀ x ∈ T, (count (T.erase x) n : ℝ) / (T.erase x).card =
        ((count T n : ℝ) - (if x < n then 1 else 0)) / (T.card - (1:ℝ)))]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, sum_boole, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold count
  simp only [← div_eq_mul_inv]
  field_simp

private theorem markerScore (T : Finset ℕ) (u t : ℕ) (ut : u ≤ t) (du : 0 < count T u) :
    1 / (T.card : ℝ) * (∑ x ∈ T, unitScore (T.erase x) u t) = unitScore T u t := by
  by_cases ht : t ∈ T
  · have d : 0 < (count T u : ℝ) := by exact_mod_cast du
    have pos : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨t, ht⟩
    let a : ℝ := 1 / (1 + (count T u : ℝ))
    have term (x : ℕ) (hx : x ∈ T) : unitScore (T.erase x) u t =
        a + (if x < u then 1 else 0) * (1 / (count T u : ℝ) - a) -
          (if x = t then a else 0) := by
      by_cases xt : x = t
      · subst x
        simp [unitScore, not_lt.mpr ut]
      rw [unitScore, ite_eq_left (mem_erase.mpr ⟨Ne.symm xt, ht⟩), markerErase hx, ite_eq_right xt]
      split
      · rw [show 1 + ((count T u : ℝ) - 1) = count T u by ring]
        ring
      · simp [a]
    rw [sum_congr rfl term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_boole,
      sum_const, nsmul_eq_mul, sum_ite_eq' T t, ite_eq_left ht, unitScore, ite_eq_left ht]
    change 1 / (T.card : ℝ) * (T.card * a + (count T u : ℝ) * (1 / (count T u : ℝ) - a) - a) = a
    unfold a
    field_simp
    ring
  · simp [unitScore, mem_erase, ht]

/-- Finite split at a cut, including the case of no markers. -/
theorem marker {h r : ℕ} (T : Finset ℕ) (sub : T ⊆ range h) (ne : T.Nonempty)
    (cap : T.card ≤ r) (n : ℕ) :
    ∃ q : Mat, Pop h r (1 - (count T n : ℝ) / T.card) q ∧
      ∀ s t : ℕ, s ≤ t → q s t = if t < n then 0 else unitScore T (max s n) t := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have mono (i j : ℕ) (ij : i ≤ j) : count T i ≤ count T j :=
      card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        lt_of_lt_of_le (mem_filter.mp hx).2 ij⟩
    by_cases zero : count T n = 0
    · have empty : T.filter (· < n) = ∅ := card_eq_zero.mp zero
      refine ⟨fun s t => 1 * unitScore T s t, ?_, ?_⟩
      · rw [zero, Nat.cast_zero, zero_div, sub_zero]
        exact Pop.atom T sub ne cap 1 zero_le_one
      · intro s t _
        simp only [one_mul]
        split
        next lt =>
          have out : t ∉ T := fun ht => filter_eq_empty_iff.mp empty ht lt
          simp [unitScore, out]
        next =>
          rcases le_total n s with ns | sn
          · rw [max_eq_left ns]
          · have zs : count T s = 0 := Nat.eq_zero_of_le_zero ((mono s n sn).trans zero.le)
            simp [unitScore, max_eq_right sn, zs, zero]
    by_cases full : T.card ≤ count T n
    · have eq : T.filter (· < n) = T := eq_of_subset_of_card_le (filter_subset _ _) full
      have pos : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ne
      refine ⟨0, ?_, ?_⟩
      · rw [count, eq, div_self pos.ne', sub_self]
        exact Pop.zero
      · intro s t _
        split
        · rfl
        next lt =>
          have out : t ∉ T := fun ht => lt (mem_filter.mp (eq.symm ▸ ht : t ∈ T.filter (· < n))).2
          simp [unitScore, out]
    have big : 1 < T.card := by omega
    obtain ⟨q, hq, eq⟩ := markerSum (h := h) (r := r) T
      (fun x => 1 - (count (T.erase x) n : ℝ) / (T.erase x).card)
      (fun x s t => if t < n then 0 else unitScore (T.erase x) (max s n) t) (by
        intro x hx
        have e := card_erase_add_one hx
        exact ih _ (erase_ssubset hx) ((erase_subset x T).trans sub)
          (card_pos.mp (by omega)) (by omega))
    rw [← markerMass T big n]
    refine ⟨_, markerScale hq (1 / (T.card : ℝ)) (by positivity), ?_⟩
    intro s t st
    rw [eq s t st]
    by_cases lt : t < n
    · simp [lt]
    · simp only [lt, ↓reduceIte]
      exact markerScore T _ _ (max_le st (not_lt.mp lt))
        (lt_of_lt_of_le (Nat.pos_of_ne_zero zero) (mono n _ (le_max_right s n)))

end Aporilume.SeqPAV.Cap
