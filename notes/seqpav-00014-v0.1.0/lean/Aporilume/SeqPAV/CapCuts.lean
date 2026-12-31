import Aporilume.SeqPAV.CapModel

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap

/-- Last prefix not exceeding the target, with an error at most one step. -/
private theorem prefixCut {h : ℕ} {p : Mat} {δ u : ℝ}
    (small : ∀ s < h, p s s ≤ δ) (hd : 0 < δ) (hu : 0 ≤ u) (ht : u ≤ K p h) :
    ∃ n ≤ h, K p n ≤ u ∧ u - δ ≤ K p n ∧ (u = K p h → n = h) := by
  let P := fun n => K p n ≤ u
  let n := Nat.findGreatest P h
  have hn : n ≤ h := Nat.findGreatest_le h
  have hz : P 0 := by simpa [P, K] using hu
  refine ⟨n, hn, Nat.findGreatest_spec (Nat.zero_le h) hz, ?_, ?_⟩
  · rcases hn.eq_or_lt with he | hl
    · rw [he]
      exact (sub_le_self u hd.le).trans ht
    have over : ¬ P (n+1) := fun hp =>
      (Nat.not_succ_le_self n) (Nat.le_findGreatest hl hp)
    change ¬ K p (n+1) ≤ u at over
    have step : K p (n+1) = K p n + p n n := sum_range_succ _ _
    linarith only [over, step, small n hl]
  · intro he
    exact hn.antisymm (Nat.le_findGreatest le_rfl he.ge)

/-- Fixed-base cuts, after the disjoint copies have bounded each individual step. -/
theorem makeBands {h m : ℕ} {p : Mat} (hm : 2 ≤ m) (hh : 0 < h)
    (pos : ∀ s < h, 0 < p s s) (small : ∀ s < h, p s s ≤ K p h / (4:ℝ)^m) :
    Nonempty (Bands p h m) := by
  let δ := K p h / (4:ℝ)^m
  have hd : 0 < δ := (pos 0 hh).trans_le (small 0 hh)
  let u := fun i : ℕ => (4:ℝ)^i * δ
  have last : u m = K p h := mul_div_cancel₀ _ (by positivity : (4:ℝ)^m ≠ 0)
  have base (i : ℕ) : δ ≤ u i := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
  have step (i : ℕ) : u (i+1) = 4 * u i := by unfold u; rw [pow_succ]; ring
  have cuts (i : ℕ) : ∃ n ≤ h, K p n ≤ u i ∧ (i = 0 → n = 0) ∧
      (0 < i → i ≤ m → u i - δ ≤ K p n) ∧ (i = m → n = h) := by
    have ui := hd.le.trans (base i)
    by_cases hi : 0 < i ∧ i ≤ m
    · have ht : u i ≤ K p h := calc
        u i ≤ u m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.2) hd.le
        _ = K p h := last
      obtain ⟨n, hn, upper, lower, endpt⟩ := prefixCut small hd ui ht
      exact ⟨n, hn, upper, by omega, fun _ _ => lower, fun e => endpt (e ▸ last)⟩
    · exact ⟨0, Nat.zero_le _, by simpa [K] using ui, fun _ => rfl, by omega, by omega⟩
  choose c bound upper zero lower finish using cuts
  have nonneg (i : ℕ) : 0 ≤ K p (c i) :=
    sum_nonneg fun s hs => (pos s ((mem_range.mp hs).trans_le (bound i))).le
  have gap (i : ℕ) (hi : i < m) : 2 * u i ≤ K p (c (i+1)) - K p (c i) := by
    linarith only [step i, lower (i+1) (Nat.succ_pos i) hi, upper i, base i]
  have positive (i : ℕ) (hi : i < m) : 0 < K p (c (i+1)) - K p (c i) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (hd.trans_le (base i))) (gap i hi)
  refine ⟨⟨c, zero 0 rfl, finish m rfl, ?_, positive, ?_, ?_⟩⟩
  · intro i hi
    apply lt_of_not_ge
    intro rev
    apply (not_le_of_gt (sub_pos.mp (positive i hi)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono rev) fun s hs _ =>
      (pos s ((mem_range.mp hs).trans_le (bound i))).le
  · intro i hi
    linarith only [gap (i+1) hi, upper (i+1), nonneg i]
  · have first := lower 1 (by decide) (by omega)
    have scale : 3 / (4:ℝ)^m * K p h = 3 * δ := by unfold δ; ring
    rw [scale, zero 0 rfl, show K p 0 = 0 by simp [K]]
    simp only [u, pow_one] at first
    linarith only [first]

end Aporilume.SeqPAV.Cap
