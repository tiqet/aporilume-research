import Aporilume.SeqPAV.CapModel

/-! Disjoint copies, interleaved by original position (Note 00014, §2). -/
open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap

variable {h r N j : ℕ} {V : ℝ} {p : Mat}

private def cutoff (N j s : ℕ) := s / N + if j < s % N then 1 else 0

private theorem before (hn : 0 < N) (hj : j < N) (i s : ℕ) :
    N * i + j < s ↔ i < cutoff N j s := by
  have hd : (N * i + j) / N = i := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  unfold cutoff
  rcases lt_trichotomy i (s / N) with lt | eq | gt
  · have a := (Nat.div_lt_iff_lt_mul hn).mp (hd.trans_lt lt)
    rw [Nat.mul_comm (s / N)] at a
    have := Nat.div_add_mod s N
    omega
  · subst i
    have := Nat.div_add_mod s N
    split <;> omega
  · have a : ¬ N * i + j < s := fun l => by
      have := Nat.div_le_div_right (c := N) l.le
      omega
    split <;> omega

private def singleCopy (N j : ℕ) (p : Mat) : Mat := fun s t =>
  if t % N = j then p (cutoff N j s) (t / N) else 0

private theorem oneCopy (hp : Pop h r V p) (hn : 0 < N) (hj : j < N) :
    Pop (h*N) r V (singleCopy N j p) := by
  induction hp with
  | zero =>
    have e : singleCopy N j 0 = 0 := by funext s t; simp [singleCopy]
    rw [e]
    exact .zero
  | add a b ia ib =>
    have e (x y : Mat) : singleCopy N j (x + y) = singleCopy N j x + singleCopy N j y := by
      funext s t
      simp only [singleCopy, Pi.add_apply]
      split <;> simp
    rw [e]
    exact .add ia ib
  | atom T sub ne cap w hw =>
    let f := fun i : ℕ => N * i + j
    have divf (i : ℕ) : f i / N = i := by
      simp [f, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]
    have inj : Function.Injective f := Function.LeftInverse.injective
      (show Function.LeftInverse (fun t => t / N) f from divf)
    have sub' : T.image f ⊆ range (h*N) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      rw [mem_range, ← Nat.div_lt_iff_lt_mul hn, divf]
      exact mem_range.mp (sub hi)
    have mem (t : ℕ) : t ∈ T.image f ↔ t % N = j ∧ t / N ∈ T := by
      constructor
      · intro ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        rw [divf]
        exact ⟨(Nat.mul_add_mod N i j).trans (Nat.mod_eq_of_lt hj), hi⟩
      · rintro ⟨e, ht⟩
        exact mem_image.mpr ⟨_, ht, by unfold f; rw [← e, Nat.div_add_mod]⟩
    have cnt (s : ℕ) : count (T.image f) s = count T (cutoff N j s) := by
      unfold count
      rw [filter_image, card_image_of_injective _ inj]
      exact congrArg Finset.card (filter_congr fun i _ => before hn hj i s)
    have e : singleCopy N j (fun s t => w * unitScore T s t) =
        fun s t => w * unitScore (T.image f) s t := by
      funext s t
      by_cases a : t % N = j <;> simp [singleCopy, unitScore, mem, cnt, a]
    rw [e]
    exact .atom _ sub' (ne.image f) (card_image_le.trans cap) w hw

private theorem earlier (hp : Pop h r V p) {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    p b t ≤ p a t := by
  induction hp with
  | zero => exact le_rfl
  | add _ _ ia ib => exact add_le_add ia ib
  | atom T _ _ _ w hw =>
    apply mul_le_mul_of_nonneg_left _ hw
    unfold unitScore
    split
    · have c : count T a ≤ count T b := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_of_lt_of_le (mem_filter.mp hi).2 hab⟩
      exact one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (Nat.cast_le.mpr c) _)
    · exact le_rfl

private theorem combine (hp : Pop h r V p) (hn : 0 < N) (k : ℕ) (hk : k ≤ N) :
    Pop (h*N) r (V*k) (∑ j ∈ range k, singleCopy N j p) := by
  induction k with
  | zero => simpa using (Pop.zero : Pop (h*N) r 0 0)
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, sum_range_succ]
    exact .add (ih (Nat.le_of_succ_le hk)) (oneCopy hp hn hk)

/-- Interleave N disjoint copies; each diagonal entry repeats N times. -/
theorem copies {h r : ℕ} {V : ℝ} {p : Mat} (hp : Pop h r V p) (o : Ordered h p)
    (hh : 0 < h) (N : ℕ) (hn : 0 < N) :
    ∃ q : Mat, Pop (h*N) r (V*N) q ∧ Ordered (h*N) q ∧ ∀ s < h*N, q s s = p (s/N) (s/N) := by
  -- The construction also works for an empty order; positivity is part of the interface.
  have _ := hh
  let q := ∑ j ∈ range N, singleCopy N j p
  have score (s t : ℕ) : q s t = p (cutoff N (t % N) s) (t / N) := by
    have eval (k : ℕ) : (∑ j ∈ range k, singleCopy N j p) s t =
        ∑ j ∈ range k, singleCopy N j p s t := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, sum_range_succ, Pi.add_apply, Pi.add_apply, ih]
    unfold q
    rw [eval]
    simp [singleCopy, Nat.mod_lt t hn]
  have diag (s : ℕ) : q s s = p (s/N) (s/N) := by simp [score, cutoff]
  refine ⟨q, combine hp hn N le_rfl, ?_, fun s _ => diag s⟩
  intro s t hst ht
  rw [diag, score]
  exact (earlier hp (Nat.le_add_right _ _) _).trans
    (o _ _ (Nat.div_le_div_right hst) ((Nat.div_lt_iff_lt_mul hn).mpr ht))

end Aporilume.SeqPAV.Cap
