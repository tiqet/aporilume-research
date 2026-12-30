import Expected
import Aporilume.SeqPAV
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# My statements of FIRST.md, proved from the exported results of the pinned source

`P` abbreviates the implementation. The definitions are proved equivalent in both
directions, so no case is lost in the translation.
-/

open Finset Filter Topology

namespace Bridge

open Aporilume

section Prefix
variable {V C : Type*} [Fintype V] [DecidableEq C] {h : ℕ}

/-- An infinite sequence that agrees with my finite prefix. -/
def extend (hh : 0 < h) (c : Fin h → C) (t : ℕ) : C := c ⟨t % h, Nat.mod_lt _ hh⟩

omit [DecidableEq C] in
theorem extend_eq (hh : 0 < h) (c : Fin h → C) (t : Fin h) : extend hh c t.val = c t := by
  unfold extend
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt t.isLt)

omit [Fintype V] in
theorem hits_eq (hh : 0 < h) (E : SeqPAV.Election V C) (c : Fin h → C) (t : ℕ) (ht : t ≤ h)
    (i : V) : SeqPAV.hits E (extend hh c) i 0 t = Expected.hits E.approves c t i := by
  unfold SeqPAV.hits Expected.hits
  rw [← card_filter]
  symm
  apply card_bij (fun (s : Fin h) _ => s.val)
  · intro s hs
    rw [mem_filter] at hs ⊢
    rw [zero_add, extend_eq hh]
    exact ⟨mem_range.mpr hs.2.1, hs.2.2⟩
  · intro a _ b _ e
    exact Fin.ext e
  · intro d hd
    rw [mem_filter, mem_range, zero_add] at hd
    refine ⟨⟨d, hd.1.trans_le ht⟩, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, hd.1, ?_⟩
    exact extend_eq hh c ⟨d, hd.1.trans_le ht⟩ ▸ hd.2

theorem score_eq (hh : 0 < h) (E : SeqPAV.Election V C) (c : Fin h → C) (t : ℕ) (ht : t ≤ h)
    (a : C) : SeqPAV.score E (extend hh c) t a = Expected.score E.weight E.approves c t a := by
  unfold SeqPAV.score Expected.score SeqPAV.denom
  apply sum_congr rfl
  intro i _
  rw [hits_eq hh E c t ht i]
  push_cast
  rfl

omit [DecidableEq C] in
theorem available_iff (hh : 0 < h) (c : Fin h → C) (t : Fin h) (a : C) :
    SeqPAV.Available (extend hh c) t.val a ↔ ∀ s : Fin h, s < t → c s ≠ a := by
  constructor
  · intro av s hs
    exact extend_eq hh c s ▸ av s.val hs
  · intro av u hu
    exact (extend_eq hh c ⟨u, hu.trans t.isLt⟩).trans_ne (av ⟨u, hu.trans t.isLt⟩ hu)

/-- L0: the two notions of a legal prefix coincide, for positive mass and length. -/
theorem legal_iff (hh : 0 < h) (E : SeqPAV.Election V C) (c : Fin h → C) :
    SeqPAV.Legal E (extend hh c) h ↔
      0 < ∑ i, E.weight i ∧ Expected.Legal E.weight E.approves c := by
  constructor
  · intro run
    refine ⟨run.positive, ?_, ?_⟩
    · intro s t e
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · have := (available_iff hh c t _).mp (run.fresh t.val t.isLt) s lt
        rw [extend_eq hh] at this
        exact this e
      · have := (available_iff hh c s _).mp (run.fresh s.val s.isLt) t lt
        rw [extend_eq hh] at this
        exact this e.symm
    · intro t a av
      have := run.best t.val t.isLt a ((available_iff hh c t a).mpr av)
      unfold SeqPAV.gain at this
      rwa [score_eq hh E c _ t.isLt.le, score_eq hh E c _ t.isLt.le, extend_eq hh] at this
  · rintro ⟨pos, inj, best⟩
    refine ⟨pos, hh, ?_, ?_⟩
    · intro t ht
      refine (available_iff hh c ⟨t, ht⟩ _).mpr ?_
      intro s hs e
      rw [show extend hh c t = c ⟨t, ht⟩ from extend_eq hh c ⟨t, ht⟩] at e
      exact absurd (inj e) hs.ne
    · intro t ht a av
      have := best ⟨t, ht⟩ a ((available_iff hh c ⟨t, ht⟩ a).mp av)
      unfold SeqPAV.gain
      rwa [score_eq hh E c _ ht.le, score_eq hh E c _ ht.le,
        show extend hh c t = c ⟨t, ht⟩ from extend_eq hh c ⟨t, ht⟩]

end Prefix

/-- L3 in my formulation. -/
theorem uniformBound : Expected.UniformBound := by
  intro V C _ _ h w A c nonneg pos legal t last
  have hh : 0 < h := by omega
  let E : SeqPAV.Election V C := ⟨A, w, nonneg⟩
  have key := SeqPAV.uniform ((legal_iff hh E c).mpr ⟨pos, legal⟩)
  have e : h - 1 = t.val := by omega
  unfold SeqPAV.gain at key
  rw [e, score_eq hh E c _ t.isLt.le, extend_eq hh] at key
  exact key

section LP
variable {h : ℕ}

theorem earlier_eq (S : Finset (Fin h)) (k : Fin h) :
    SeqPAV.earlier S k = #{s ∈ S | s < k} := by
  unfold SeqPAV.earlier
  symm
  apply card_bij (fun (s : Fin h) _ => s.val)
  · intro s hs
    rw [mem_filter] at hs ⊢
    exact ⟨mem_range.mpr hs.2, s, hs.1, rfl⟩
  · intro a _ b _ e
    exact Fin.ext e
  · intro d hd
    rw [mem_filter, mem_range] at hd
    obtain ⟨lt, a, ha, rfl⟩ := hd
    exact ⟨a, mem_filter.mpr ⟨ha, lt⟩, rfl⟩

theorem lpScore_eq (x : Finset (Fin h) → ℝ) (k j : Fin h) :
    SeqPAV.lpScore x k j = Expected.lpScore x k j := by
  unfold SeqPAV.lpScore Expected.lpScore
  apply sum_congr rfl
  intro S _
  rw [earlier_eq]
  push_cast
  rfl

/-- L4: the constraint systems coincide. -/
theorem feasible_iff (x : Finset (Fin h) → ℝ) : SeqPAV.Feasible x ↔ Expected.Feasible x := by
  constructor
  · intro f
    refine ⟨f.nonneg, f.blank, ?_, ?_⟩
    · intro k j lt
      rw [← lpScore_eq, ← lpScore_eq]
      exact f.later k j lt
    · intro k
      rw [← lpScore_eq]
      exact f.threshold k
  · rintro ⟨n, b, l, t⟩
    refine ⟨b, n, ?_, ?_⟩
    · intro k
      rw [lpScore_eq]
      exact t k
    · intro k j lt
      rw [lpScore_eq, lpScore_eq]
      exact l k j lt

theorem masses_eq : SeqPAV.masses h = Expected.masses h := by
  ext m
  constructor
  · rintro ⟨x, f, rfl⟩
    exact ⟨x, (feasible_iff x).mp f, rfl⟩
  · rintro ⟨x, f, rfl⟩
    exact ⟨x, (feasible_iff x).mpr f, rfl⟩

theorem alpha_eq : SeqPAV.alpha = Expected.alpha := by
  funext h
  unfold SeqPAV.alpha Expected.alpha
  rw [masses_eq]

end LP

theorem threshold : Expected.Threshold :=
  fun _ hh x f => SeqPAV.threshold_bound hh ((feasible_iff x).mpr f)

theorem nonempty : Expected.Nonempty' := fun _ hh => masses_eq ▸ SeqPAV.masses_nonempty hh

theorem lowerRatio : Expected.LowerRatio := fun _ hh => alpha_eq ▸ SeqPAV.alpha_ratio hh

theorem noZeroLimit : Expected.NoZeroLimit := by
  unfold Expected.NoZeroLimit
  rw [← alpha_eq]
  exact SeqPAV.not_tendsto_zero

/-- Janson writes a minimum. If one is attained at each size, his ratio is excluded too. -/
theorem noZeroLimit_min (a : ℕ → ℝ) (least : ∀ n, 1 ≤ n → IsLeast (Expected.masses n) (a n)) :
    ¬ Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0) := by
  intro lim
  apply noZeroLimit
  refine lim.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  change a n / n = sInf (Expected.masses n) / n
  rw [(least n hn).csInf_eq]

/-- Any limit of the ratio is at least 3/13. -/
theorem limit_ge (L : ℝ) (lim : Tendsto (fun n : ℕ => Expected.alpha n / n) atTop (𝓝 L)) :
    3 / 13 ≤ L :=
  ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun _ hn => lowerRatio _ hn)

end Bridge

#print axioms Bridge.legal_iff
#print axioms Bridge.uniformBound
#print axioms Bridge.feasible_iff
#print axioms Bridge.threshold
#print axioms Bridge.nonempty
#print axioms Bridge.lowerRatio
#print axioms Bridge.noZeroLimit
#print axioms Bridge.noZeroLimit_min
#print axioms Bridge.limit_ge
