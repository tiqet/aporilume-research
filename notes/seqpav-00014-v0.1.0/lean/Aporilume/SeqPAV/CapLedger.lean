import Aporilume.SeqPAV.CapModel

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap

variable {h r m : ℕ} {V : ℝ} {p : Mat}

theorem harmonic_mono : Monotone H := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab) (by intros; positivity)

theorem harmonic_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ H n := by
  simpa [H] using harmonic_mono hn

theorem harmonic_le (n : ℕ) : H n ≤ n := by
  calc
    H n ≤ ∑ _i ∈ range n, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact div_le_self (by norm_num) (by simp)
    _ = _ := by simp

theorem count_full {T : Finset ℕ} (sub : T ⊆ range h) : count T h = T.card := by
  unfold count
  rw [filter_true_of_mem (fun _ ht => mem_range.mp (sub ht))]

theorem K_atom (T : Finset ℕ) (w : ℝ) (n : ℕ) :
    K (fun s t => w * unitScore T s t) n = w * H (count T n) := by
  induction n with
  | zero => simp [K, H, count]
  | succ n ih =>
    unfold K at *
    rw [sum_range_succ, ih]
    by_cases hn : n ∈ T
    · have eq : T.filter (· < n+1) = insert n (T.filter (· < n)) := by
        ext x
        simp only [mem_filter, mem_insert]
        by_cases hx : x = n
        · simp [hx, hn]
        · simp only [hx, false_or, show x < n+1 ↔ x < n by omega]
      have hc : count T (n+1) = count T n + 1 := by
        unfold count
        rw [eq, card_insert_of_notMem (by simp)]
      rw [hc, H, H, sum_range_succ, mul_add]
      simp [unitScore, hn]
    · have eq : T.filter (· < n+1) = T.filter (· < n) := by
        ext x
        by_cases hx : x = n
        · simp [hx, hn]
        · simp only [mem_filter, show x < n+1 ↔ x < n by omega]
      simp [count, eq, unitScore, hn]

theorem Pop.mass_K (a : Pop h r V p) : V ≤ K p h := by
  induction a with
  | zero => simp [K]
  | atom T sub ne _ w hw =>
    rw [K_atom, count_full sub]
    exact le_mul_of_one_le_right hw (harmonic_one (card_pos.mpr ne))
  | add _ _ ih jh => simpa [K, sum_add_distrib] using add_le_add ih jh

theorem Pop.nonnegative (a : Pop h r V p) (s t : ℕ) : 0 ≤ p s t := by
  induction a with
  | zero => simp
  | atom T _ _ _ w hw => simp only [unitScore]; split <;> positivity
  | add _ _ ih jh => exact add_nonneg ih jh

theorem Pop.anti (a : Pop h r V p) {s u : ℕ} (le : s ≤ u) (t : ℕ) : p u t ≤ p s t := by
  induction a with
  | zero => exact le_rfl
  | atom T _ _ _ w hw =>
    apply mul_le_mul_of_nonneg_left _ hw
    unfold unitScore
    split
    · apply one_div_le_one_div_of_le (by positivity)
      gcongr
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1, lt_of_lt_of_le (mem_filter.mp ha).2 le⟩
    · exact le_rfl
  | add _ _ ih jh => exact add_le_add ih jh

theorem Pop.fall (a : Pop h r V p) (o : Ordered h p) {s t : ℕ} (le : s ≤ t) (ht : t < h) :
    p t t ≤ p s s := (a.anti le t).trans (o s t le ht)

theorem Pop.scaled (a : Pop h r V p) (x : ℝ) (hx : 0 ≤ x) :
    Pop h r (x * V) (fun s t => x * p s t) := by
  induction a with
  | zero => simpa [show (fun _ _ : ℕ => (0:ℝ)) = (0:Mat) from rfl] using (Pop.zero (h := h) (r := r))
  | atom T sub ne cap w hw => simpa only [mul_assoc] using Pop.atom T sub ne cap (x*w) (mul_nonneg hx hw)
  | add _ _ ih jh =>
    simp only [mul_add, Pi.add_apply]
    exact Pop.add ih jh

theorem Pop.widen (a : Pop h r V p) (le : r ≤ m) : Pop h m V p := by
  induction a with
  | zero => exact .zero
  | atom T sub ne cap w hw => exact .atom T sub ne (cap.trans le) w hw
  | add _ _ ih jh => exact .add ih jh

/-- The marker is needed only for a unit atom. -/
def Split : Prop := ∀ {h r : ℕ} (T : Finset ℕ), T ⊆ range h → T.Nonempty → T.card ≤ r →
  ∀ n : ℕ, ∃ q : Mat, Pop h r (1 - (count T n : ℝ) / T.card) q ∧
    ∀ s t : ℕ, s ≤ t → q s t = if t < n then 0 else unitScore T (max s n) t

theorem Pop.cut (a : Pop h r V p) (markerRule : Split) (hr : 1 ≤ r) (n : ℕ) :
    ∃ W q, Pop h r W q ∧ W ≤ V - K p n / r ∧
    ∀ s t : ℕ, s ≤ t → q s t = if t < n then 0 else p (max s n) t := by
  induction a with
  | zero => exact ⟨0, 0, .zero, by simp [K], by simp⟩
  | atom T sub ne cap w hw =>
    obtain ⟨q,hq,eq⟩ := markerRule T sub ne cap n
    refine ⟨_, _, hq.scaled w hw, ?_, ?_⟩
    · rw [K_atom, mul_sub, mul_one, mul_div_assoc]
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ hw
      have ht : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ne
      exact (div_le_div_of_nonneg_right (harmonic_le _) (by positivity : (0:ℝ) ≤ r)).trans
        (div_le_div_of_nonneg_left (by positivity) ht (by exact_mod_cast cap))
    · intro s t st
      rw [eq s t st]; split <;> simp
  | add _ _ ih jh =>
    obtain ⟨W,q,hq,lq,eq⟩ := ih
    obtain ⟨U,u,hu,lu,eu⟩ := jh
    refine ⟨_, _, hq.add hu, ?_, ?_⟩
    · simp only [K, Pi.add_apply, sum_add_distrib, add_div] at *
      linarith
    · intro s t st
      simp only [Pi.add_apply, eq s t st, eu s t st]; split <;> simp

end Aporilume.SeqPAV.Cap
