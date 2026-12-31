import Aporilume.SeqPAV.VariableBase

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

/-- Band i occupies [cut i,cut (i+1)); i starts at zero. -/
structure Partition (p : Mat) (h m B : ℕ) where
  base : 3 < B
  cut : ℕ → ℕ
  start : cut 0 = 0
  finish : cut m = h
  maximal : ∀ i, 0 < i → i ≤ m →
    let target := (B:ℝ)^i * (K p h / (B:ℝ)^m)
    K p (cut i) ≤ target ∧ target - K p (cut i) ≤ p 0 0 ∧
    ∀ j ≤ h, K p j ≤ target → j ≤ cut i
  inc : ∀ i < m, cut i < cut (i+1)
  pos : ∀ i < m, 0 < K p (cut (i+1)) - K p (cut i)
  growth : ∀ i, i+1 < m → ((B:ℝ)-2) * (K p (cut (i+1)) - K p (cut i)) ≤
    K p (cut (i+2)) - K p (cut (i+1))
  large : ((B:ℝ)-1) / (B:ℝ)^m * K p h ≤ K p (cut 1) - K p (cut 0)

def Partition.D (b : Partition p h m B) (i : ℕ) := K p (b.cut (i+1)) - K p (b.cut i)

def Partition.InBand (b : Partition p h m B) (i s : ℕ) := b.cut i ≤ s ∧ s < b.cut (i+1)

def Partition.theta (b : Partition p h m B) (i : ℕ) : ℝ :=
  b.D 0 / (1 + (i : ℝ)) * (1 / b.D i - 1 / b.D (i+1))

def Partition.loss (b : Partition p h m B) (t : ℕ) : ℝ :=
  ∑ i ∈ range (m-1), if t < b.cut (i+1) then b.theta i else 0

/-- Last prefix not exceeding the target, with an error at most one step. -/
theorem prefixCut {h : ℕ} {p : Mat} {δ u : ℝ}
    (small : ∀ s < h, p s s ≤ δ) (hd : 0 < δ) (hu : 0 ≤ u) (ht : u ≤ K p h) :
    ∃ n ≤ h, K p n ≤ u ∧ (∀ j ≤ h, K p j ≤ u → j ≤ n) ∧ u - δ ≤ K p n ∧ (u = K p h → n = h) := by
  let P := fun n => K p n ≤ u
  let n := Nat.findGreatest P h
  have hn : n ≤ h := Nat.findGreatest_le h
  have hz : P 0 := by simpa [P, K] using hu
  refine ⟨n, hn, Nat.findGreatest_spec (Nat.zero_le h) hz, fun _ hj hq => Nat.le_findGreatest hj hq, ?_, ?_⟩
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

/-- Variable base in Proposition 4.1, after the disjoint copies have bounded each individual step. -/
theorem makePartition (hb : 3 < B) (hm : 2 ≤ m) (hh : 0 < h)
    (pos : ∀ s < h, 0 < p s s) (top : ∀ s < h, p s s ≤ p 0 0)
    (small : p 0 0 ≤ K p h / (B:ℝ)^m) :
    Nonempty (Partition p h m B) := by
  have b3 : (3:ℝ) < B := by exact_mod_cast hb
  have b2 : (0:ℝ) < B-2 := by linarith
  have bp : (0:ℝ) < B := by positivity
  have b1 : (1:ℝ) ≤ B := by linarith
  let δ := K p h / (B:ℝ)^m
  have hd : 0 < δ := (pos 0 hh).trans_le small
  let u := fun i : ℕ => (B:ℝ)^i * δ
  have last : u m = K p h := mul_div_cancel₀ _ (by positivity : (B:ℝ)^m ≠ 0)
  have base (i : ℕ) : δ ≤ u i := le_mul_of_one_le_left hd.le (one_le_pow₀ b1)
  have step (i : ℕ) : u (i+1) = (B:ℝ) * u i := by unfold u; rw [pow_succ]; ring
  have cuts (i : ℕ) : ∃ n ≤ h, K p n ≤ u i ∧ (i = 0 → n = 0) ∧
      (0 < i → i ≤ m → u i - p 0 0 ≤ K p n ∧ ∀ j ≤ h, K p j ≤ u i → j ≤ n) ∧
      (i = m → n = h) := by
    have ui := hd.le.trans (base i)
    by_cases hi : 0 < i ∧ i ≤ m
    · have ht : u i ≤ K p h := calc
        u i ≤ u m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 hi.2) hd.le
        _ = K p h := last
      obtain ⟨n, hn, upper, mx, lower, endpt⟩ := prefixCut top (pos 0 hh) ui ht
      exact ⟨n, hn, upper, by omega, fun _ _ => ⟨lower,mx⟩, fun e => endpt (e ▸ last)⟩
    · exact ⟨0, Nat.zero_le _, by simpa [K] using ui, fun _ => rfl, by omega, by omega⟩
  choose c bound upper zero tight finish using cuts
  have lower (i : ℕ) (hi : 0 < i) (im : i ≤ m) : u i - δ ≤ K p (c i) :=
    (sub_le_sub_left small _).trans (tight i hi im).1
  have nonneg (i : ℕ) : 0 ≤ K p (c i) :=
    sum_nonneg fun s hs => (pos s ((mem_range.mp hs).trans_le (bound i))).le
  have gap (i : ℕ) (hi : i < m) : ((B:ℝ)-2) * u i ≤ K p (c (i+1)) - K p (c i) := by
    linarith only [step i, lower (i+1) (Nat.succ_pos i) hi, upper i, base i]
  have positive (i : ℕ) (hi : i < m) : 0 < K p (c (i+1)) - K p (c i) :=
    lt_of_lt_of_le (mul_pos b2 (hd.trans_le (base i))) (gap i hi)
  refine ⟨⟨hb, c, zero 0 rfl, finish m rfl, ?_, ?_, positive, ?_, ?_⟩⟩
  · intro i hi im
    exact ⟨upper i, sub_le_comm.mp (tight i hi im).1, (tight i hi im).2⟩
  · intro i hi
    apply lt_of_not_ge
    intro rev
    apply (not_le_of_gt (sub_pos.mp (positive i hi)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono rev) fun s hs _ =>
      (pos s ((mem_range.mp hs).trans_le (bound i))).le
  · intro i hi
    apply le_trans _ (gap (i+1) hi)
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (nonneg i)).trans (upper (i+1))) b2.le
  · have first := lower 1 (by decide) (by omega)
    have scale : ((B:ℝ)-1) / (B:ℝ)^m * K p h = ((B:ℝ)-1) * δ := by unfold δ; ring
    rw [scale, zero 0 rfl, show K p 0 = 0 by simp [K]]
    simp only [u, pow_one] at first
    linarith only [first]


end Aporilume.SeqPAV.Cap.Variable
