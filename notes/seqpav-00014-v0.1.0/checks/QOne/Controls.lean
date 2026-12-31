import Derive
import Mathlib.Tactic.NormNum

/-! Finite controls and boundary examples. Scores are evaluated in ℚ by the kernel, then cast. -/

open Finset Aporilume.SeqPAV Aporilume.SeqPAV.Cap
noncomputable section
namespace QOne

def uq (T : Finset ℕ) (s u : ℕ) : ℚ := if u ∈ T then 1 / (1 + (count T s : ℚ)) else 0

theorem uq_cast (T : Finset ℕ) (s u : ℕ) : unitScore T s u = (uq T s u : ℝ) := by
  unfold unitScore uq; split <;> simp

def restq (a : ℚ) (s u : ℕ) : ℚ := (if u = 0 then a else 1) * uq {u} s u
def pairsq (s u : ℕ) : ℚ := 1/2 * uq {0,1,2} s u + 1/2 * uq {0,3,4} s u
def fairq (s u : ℕ) : ℚ := ∑ T ∈ powersetCard 2 (Ico 1 5), 1/6 * uq (insert 0 T) s u

theorem rest_cast (a : ℚ) (s u : ℕ) : rest (a:ℝ) s u = (restq a s u : ℝ) := by
  unfold rest restq; rw [uq_cast]; split <;> push_cast <;> rfl
theorem pairs_cast (s u : ℕ) : pairs s u = (pairsq s u : ℝ) := by
  unfold pairs pairsq; rw [uq_cast, uq_cast]; push_cast; rfl
theorem cast_sum' (A : Finset (Finset ℕ)) (f : Finset ℕ → ℚ) : ((∑ T ∈ A, f T : ℚ) : ℝ) = ∑ T ∈ A, (f T : ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert T A hT ih => rw [sum_insert hT, sum_insert hT, Rat.cast_add, ih]
theorem fair_cast (s u : ℕ) : fair s u = (fairq s u : ℝ) := by
  unfold fair fairq
  rw [cast_sum']
  refine sum_congr rfl fun T _ => ?_
  rw [uq_cast]; push_cast; rfl

theorem half : (1/2 : ℝ) = ((1/2 : ℚ) : ℝ) := by norm_num
theorem quarter : (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) := by norm_num

theorem S_one (n : ℕ) : S (fun _ => 1) n = n := by simp [S]

theorem controls : Controls := by
  have p22 : (rest (1/2) + pairs) 2 2 = 7/6 := by
    rw [Pi.add_apply, Pi.add_apply, half, rest_cast, pairs_cast, ← Rat.cast_add,
      show restq (1/2) 2 2 + pairsq 2 2 = 7/6 by decide +kernel]; norm_num
  have p23 : (rest (1/2) + pairs) 2 3 = 5/4 := by
    rw [Pi.add_apply, Pi.add_apply, half, rest_cast, pairs_cast, ← Rat.cast_add,
      show restq (1/2) 2 3 + pairsq 2 3 = 5/4 by decide +kernel]; norm_num
  have f00 : (rest (1/4) + fair) 0 0 = 5/4 := by
    rw [Pi.add_apply, Pi.add_apply, quarter, rest_cast, fair_cast, ← Rat.cast_add,
      show restq (1/4) 0 0 + fairq 0 0 = 5/4 by decide +kernel]; norm_num
  have f01 : (rest (1/4) + fair) 0 1 = 3/2 := by
    rw [Pi.add_apply, Pi.add_apply, quarter, rest_cast, fair_cast, ← Rat.cast_add,
      show restq (1/4) 0 1 + fairq 0 1 = 3/2 by decide +kernel]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, p22, p23, ?_, ?_, ?_, f00, f01, ?_⟩
  · norm_num [D, S_one, one5]
  · norm_num [D, S_one, one5]
  · norm_num [theta, D, S_one, one5]
  · have e : pairs = (fun s u => 1/2 * unitScore {0,1,2} s u) + (fun s u => 1/2 * unitScore {0,3,4} s u) := rfl
    have a := (Pop.atom (h := 5) (r := 3) {0,1,2} (by decide) (by decide) (by decide) (1/2) (by norm_num)).add
      (Pop.atom (h := 5) (r := 3) {0,3,4} (by decide) (by decide) (by decide) (1/2) (by norm_num))
    rw [show (1/2:ℝ) + 1/2 = 1 by norm_num] at a
    rw [e]
    exact a
  · intro u hu
    rw [pairs_cast, fair_cast]
    exact congrArg _ ((show ∀ u < 5, pairsq 0 u = fairq 0 u by decide +kernel) u hu)
  · intro o
    have := o 2 3 (by decide) (by decide)
    rw [p22, p23] at this
    norm_num at this
  · intro s u su hu
    simp only [Pi.add_apply]
    rw [half, rest_cast, rest_cast, fair_cast, fair_cast, ← Rat.cast_add, ← Rat.cast_add]
    exact Rat.cast_le.mpr ((show ∀ u < 5, ∀ s ≤ u, restq (1/2) s u + fairq s u ≤ restq (1/2) s s + fairq s s by
      decide +kernel) u hu s su)
  · intro o
    have := o 0 1 (by decide) (by decide)
    rw [half, rest_cast, rest_cast, show restq (1/2) 0 1 = 1 by decide +kernel,
      show restq (1/2) 0 0 = 1/2 by decide +kernel] at this
    norm_num at this
  · intro o
    have := o 0 1 (by decide) (by decide)
    rw [f00, f01] at this
    norm_num at this

theorem examples : Examples := by
  have cuts16 : ∀ i < 2, i = 0 ∨ i = 1 := by omega
  refine ⟨⟨rfl, ?_, by decide, ?_⟩, ?_, ?_, ?_, ⟨rfl, ?_, by decide, ?_⟩, ?_, ?_⟩
  · decide
  · intro i hi
    rcases cuts16 i hi with rfl | rfl <;> norm_num [D, S_one, cut16]
  · norm_num [L, D, S_one, cut16, sum_range_succ]
  · norm_num [G, M, L, D, S_one, cut16, sum_range_succ]
  · norm_num [G, M, L, D, S_one, cut16, sum_range_succ]
  · decide
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num [D, S_one, one5]
  · norm_num [L, D, S_one, one5, sum_range_succ]
  · norm_num [G, M, L, D, S_one, one5, sum_range_succ]

/-- `R` in place of `R/t` gives theta = 3/4, hence `rest (1/4)`, for the same cuts. -/
theorem wrong_width : (1:ℝ) / 1 * (1/1 - 1/(S (fun _ => 1) 5 - S (fun _ => 1) (one5 1))) = 3/4 := by
  norm_num [S_one, one5]

/-! One literal election through the whole theorem: sixteen voters, voter i approves name i only.
Infinitely many outside names stay available. Input ratio 1 at cap 1, output at least 97/95 at cap 3. -/

def solo : Election (Fin 16) ℕ := ⟨fun i => {i.val}, fun _ => 1, fun _ => zero_le_one⟩

theorem solo_score {s x : ℕ} (sx : s ≤ x) : score solo id s x = if x < 16 then 1 else 0 := by
  have h0 : ∀ i : Fin 16, x = i.val → hits solo id i 0 s = 0 := by
    intro i e
    refine sum_eq_zero fun d hd => ?_
    have := mem_range.mp hd
    rw [ite_eq_right]
    simp only [solo, mem_singleton, id]
    omega
  unfold score
  split
  · rename_i hx
    rw [sum_eq_single (⟨x, hx⟩ : Fin 16)]
    · rw [ite_eq_left (by simp [solo]), denom, h0 ⟨x, hx⟩ rfl]; simp [solo]
    · intro i _ ne
      rw [ite_eq_right]
      simp only [solo, mem_singleton]
      exact fun e => ne (Fin.ext e.symm)
    · simp
  · rename_i hx
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    simp only [solo, mem_singleton]
    exact fun e => hx (e ▸ i.isLt)

theorem solo_gain {s : ℕ} (hs : s < 16) : gain solo id s = 1 := by
  unfold gain; rw [show id s = s from rfl, solo_score le_rfl, ite_eq_left hs]

theorem solo_mass : mass solo = 16 := by simp [mass, solo]

theorem solo_legal : Legal solo id 16 := by
  refine ⟨by rw [solo_mass]; norm_num, by decide, fun t _ u hu => hu.ne, ?_⟩
  intro t ht x av
  have tx : t ≤ x := by
    by_contra! lt
    exact av x lt rfl
  rw [solo_gain ht, solo_score tx]
  split <;> norm_num

theorem solo_cap : capped 1 solo id 16 := by
  intro i _
  have : ∀ i : Fin 16, hits solo id i 0 16 ≤ 1 := by decide
  exact this i

theorem solo_converted : ratio solo id 16 = 1 ∧ ∃ x, Att 3 x ∧ 97/95 ≤ x := by
  have q : ratio solo id 16 = 1 := by unfold ratio; rw [solo_gain (by decide), solo_mass]; norm_num
  refine ⟨q, ?_⟩
  obtain ⟨cu, _, g2, _⟩ := examples.1, examples.2.1, examples.2.2.2.1, examples.2.2.1
  obtain ⟨cu', le, me⟩ := transfer cu (Q := profile solo id 16 1) fun s hs => by
    unfold profile; rw [Nat.div_one, solo_gain hs, solo_gain (by decide)]; norm_num
  obtain ⟨_, x, hx, lx, _⟩ := guarantee (Fin 16) ℕ solo id 16 1 le_rfl solo_legal solo_cap (by rw [q]; norm_num)
    1 2 1 2 cut16 le_rfl (by decide) le_rfl (by decide) (twoValid 1 le_rfl).2 le_rfl cu'
  refine ⟨x, hx, lx.trans' ?_⟩
  have e : G (profile solo id 16 1) cut16 2 1 (16*1) 1 2 = 2/95 := by
    rw [← g2]; unfold G; rw [← le, ← me]
  rw [q, e]; norm_num

end QOne
