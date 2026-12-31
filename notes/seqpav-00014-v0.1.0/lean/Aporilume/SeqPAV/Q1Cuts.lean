import Aporilume.SeqPAV.Variable

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

def width (p : Mat) (k t : ℕ) (cut : ℕ → ℕ) (i : ℕ) :=
  (K p (cut (i+1)) - K p (cut i)) / (if i = k then (t:ℝ) else 1)

/-- Bands 0,...,k-1 are the head. Band k is the whole suffix. -/
structure Cuts (p : Mat) (h k t : ℕ) where
  heads : 0 < k
  hits : 0 < t
  cut : ℕ → ℕ
  start : cut 0 = 0
  finish : cut (k+1) = h
  inc : ∀ i < k+1, cut i < cut (i+1)
  room : t ≤ h - cut k
  pos : ∀ i < k+1, 0 < width p k t cut i
  mono : ∀ i < k, width p k t cut i ≤ width p k t cut (i+1)

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

def D := width p k t b.cut
def InBand (i s : ℕ) := b.cut i ≤ s ∧ s < b.cut (i+1)
def n := h - b.cut k
def tail := range h \ range (b.cut k)
def choices := b.tail.powersetCard t

theorem cut_le {i j : ℕ} (a : i ≤ j) (c : j ≤ k+1) : b.cut i ≤ b.cut j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (b.inc j c).le

theorem end_lt : b.cut k < h := (b.inc k (by omega)).trans_eq b.finish

theorem tail_mem {u : ℕ} : u ∈ b.tail ↔ b.cut k ≤ u ∧ u < h := by
  simp [tail, and_comm]

theorem tail_size : b.tail.card = b.n := by
  rw [tail, card_sdiff_of_subset (range_mono b.end_lt.le), card_range, card_range, n]

theorem choices_pos : 0 < (b.choices.card : ℝ) := by
  have a : t ≤ b.tail.card := by rw [b.tail_size]; exact b.room
  exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr a)

theorem Dpos {i : ℕ} (hi : i < k+1) : 0 < b.D i := b.pos i hi

theorem Dhead {i : ℕ} (hi : i < k) : b.D i = K p (b.cut (i+1)) - K p (b.cut i) := by
  simp [D, width, hi.ne]

theorem Dtail : b.D k = (K p h - K p (b.cut k)) / t := by
  simp [D, width, b.finish]

end Cuts

end Aporilume.SeqPAV.Cap.Q1
