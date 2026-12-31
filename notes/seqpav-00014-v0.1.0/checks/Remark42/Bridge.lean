import Expected
import Aporilume.SeqPAV.Variable

/-! Each expected statement, derived from the exports of the Variable module. -/

open Finset
open scoped Classical
open Aporilume.SeqPAV Aporilume.SeqPAV.Cap
noncomputable section
namespace Remark42

theorem Hn_succ (n : ℕ) : Hn (n + 1) = Hn n + 1 / ((n : ℝ) + 1) := by
  have e : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [Hn, e, sum_insert (by simp), add_comm, Hn]
  push_cast
  rfl

theorem Hn_zero : Hn 0 = 0 := by simp [Hn]

theorem Hn_eq (n : ℕ) : Hn n = H n := by
  induction n with
  | zero => simp [Hn, H]
  | succ n ih => rw [Hn_succ, ih, H, H, sum_range_succ, add_comm (1 : ℝ)]

theorem eps_eq (r m B : ℕ) : eps r m B = Variable.epsilon r m B := by
  simp only [eps, Variable.epsilon, Hn_eq]

theorem del_eq (r m B : ℕ) : del r m B = Variable.delta r m B := by
  rw [del, Variable.delta, eps_eq, mul_div_assoc]

section In
variable {I C : Type*} [Fintype I] (E : Vote I C)

/-- Keep only approvals of the listed names. Other candidates then score zero. -/
def into (L : List C) : Election I C where
  approves i := L.toFinset.filter (E.ok i)
  weight := E.w
  nonneg := E.nn

/-- Oldest name first, `a` beyond the end. -/
def path (a : C) : List C → ℕ → C
  | [], _ => a
  | x :: l, t => if t < l.length then path a l t else x

theorem path_old {a x : C} {l : List C} {t : ℕ} (h : t < l.length) :
    path a (x :: l) t = path a l t := by simp [path, h]

theorem path_new {a x : C} {l : List C} : path a (x :: l) l.length = x := by simp [path]

theorem path_mem {a y : C} {l : List C} : (∃ t < l.length, path a l t = y) ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.mem_cons, List.length_cons]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < l.length
      · exact Or.inr (ih.mp ⟨t, h, (path_old h).symm⟩)
      · left; simp [path, h]
    · rintro (rfl | h)
      · exact ⟨l.length, by omega, path_new⟩
      · obtain ⟨t, ht, e⟩ := ih.mpr h
        exact ⟨t, by omega, by rw [path_old ht, e]⟩

omit [Fintype I] in
theorem hits_congr (F : Election I C) {c d : ℕ → C} {t : ℕ} (e : ∀ u < t, c u = d u) (i : I) :
    hits F c i 0 t = hits F d i 0 t := by
  unfold hits
  refine sum_congr rfl fun u hu => ?_
  rw [zero_add, e u (mem_range.mp hu)]

theorem score_congr (F : Election I C) {c d : ℕ → C} {t : ℕ} (e : ∀ u < t, c u = d u) (x : C) :
    score F c t x = score F d t x := by
  unfold score denom
  refine sum_congr rfl fun i _ => ?_
  rw [hits_congr F e i]

omit [Fintype I] in
theorem hits_path (a : C) (L l : List C) (sub : ∀ x ∈ l, x ∈ L) (i : I) :
    hits (into E L) (path a l) i 0 l.length = past E i l := by
  induction l with
  | nil => simp [hits, past]
  | cons x l ih =>
    have s : hits (into E L) (path a (x :: l)) i 0 (l.length + 1) =
        hits (into E L) (path a (x :: l)) i 0 l.length +
          if path a (x :: l) l.length ∈ (into E L).approves i then 1 else 0 := by
      unfold hits; rw [sum_range_succ, zero_add]
    rw [List.length_cons, s, hits_congr _ (fun u hu => path_old hu),
      ih (fun y hy => sub y (List.mem_cons_of_mem _ hy)), path_new, past]
    have : x ∈ L := sub x List.mem_cons_self
    simp [into, this]

theorem score_path (a : C) (L l : List C) (sub : ∀ x ∈ l, x ∈ L) (x : C) :
    score (into E L) (path a l) l.length x = if x ∈ L then value E l x else 0 := by
  unfold score value denom
  simp only [hits_path E a L l sub]
  by_cases h : x ∈ L
  · simp [into, h]
  · simp [into, h]

theorem value_nonneg (l : List C) (x : C) : 0 ≤ value E l x := by
  apply sum_nonneg
  intro i _
  split
  · exact div_nonneg (E.nn i) (by positivity)
  · exact le_rfl

theorem legal_path (a : C) (L : List C) {l : List C} (run : Run E l) (sub : ∀ x ∈ l, x ∈ L) :
    ∀ t < l.length, Available (path a l) t (path a l t) ∧
      ∀ x, Available (path a l) t x → score (into E L) (path a l) t x ≤ gain (into E L) (path a l) t := by
  induction run with
  | start => simp
  | @elect l x run new best ih =>
    have sub' : ∀ y ∈ l, y ∈ L := fun y hy => sub y (List.mem_cons_of_mem _ hy)
    intro t ht
    by_cases h : t < l.length
    · obtain ⟨f, b⟩ := ih sub' t h
      have e : ∀ u < t, path a (x :: l) u = path a l u := fun u hu => path_old (hu.trans h)
      constructor
      · intro u hu; rw [e u hu, path_old h]; exact f u hu
      · intro y hy
        unfold gain
        rw [score_congr _ e, score_congr _ e, path_old h]
        exact b y fun u hu => by rw [← e u hu]; exact hy u hu
    · have tl : t = l.length := by rw [List.length_cons] at ht; omega
      subst tl
      have e : ∀ u < l.length, path a (x :: l) u = path a l u := fun u hu => path_old hu
      have out {y : C} : Available (path a (x :: l)) l.length y ↔ y ∉ l := by
        rw [← path_mem (a := a) (l := l)]
        unfold Available
        push Not
        exact forall₂_congr fun u hu => by rw [e u hu]
      rw [path_new]
      refine ⟨out.mpr new, fun y hy => ?_⟩
      unfold gain
      rw [path_new, score_congr _ e, score_congr _ e, score_path E a L l sub', score_path E a L l sub',
        ite_eq_left (sub x List.mem_cons_self)]
      split
      · exact best y (out.mp hy)
      · exact value_nonneg E l x

/-- A list run is a legal prefix in the sense of the Variable module, with the same ratio and hits. -/
theorem forward {l : List C} (g : Good E l) : ∃ c : ℕ → C,
    Legal (into E l) c l.length ∧ ratio (into E l) c l.length = rat E l ∧
      ∀ i, hits (into E l) c i 0 l.length = past E i l := by
  obtain ⟨pos, ne, run⟩ := g
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil ne
  have all := legal_path E x (x :: s) run (fun _ h => h)
  refine ⟨path x (x :: s), ⟨pos, by simp, fun t ht => (all t ht).1, fun t ht => (all t ht).2⟩, ?_,
    hits_path E x _ _ (fun _ h => h)⟩
  have sub : ∀ y ∈ s, y ∈ x :: s := fun y hy => List.mem_cons_of_mem _ hy
  unfold ratio rat gain lastScore
  rw [List.length_cons, Nat.add_sub_cancel, path_new, score_congr _ (fun u hu => path_old hu),
    score_path E x _ s sub, ite_eq_left List.mem_cons_self]
  rfl

end In

section Out
variable {J D : Type*} [Fintype J] [Fintype D] [DecidableEq D] (F : Election J D) (d : ℕ → D)

def out : Vote (Fin (Fintype.card J)) (Fin (Fintype.card D)) where
  ok i x := (Fintype.equivFin D).symm x ∈ F.approves ((Fintype.equivFin J).symm i)
  w i := F.weight ((Fintype.equivFin J).symm i)
  nn _ := F.nonneg _

def back : ℕ → List (Fin (Fintype.card D))
  | 0 => []
  | t + 1 => Fintype.equivFin D (d t) :: back t

omit [DecidableEq D] in
theorem back_length (t : ℕ) : (back d t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [back, ih]

omit [DecidableEq D] in
theorem back_mem (t : ℕ) (x : D) : Fintype.equivFin D x ∈ back d t ↔ ∃ u < t, d u = x := by
  induction t with
  | zero => simp [back]
  | succ t ih =>
    rw [back, List.mem_cons, ih, (Fintype.equivFin D).apply_eq_iff_eq]
    constructor
    · rintro (h | ⟨u, hu, e⟩)
      · exact ⟨t, by omega, h.symm⟩
      · exact ⟨u, by omega, e⟩
    · rintro ⟨u, hu, e⟩
      by_cases h : u = t
      · subst h; exact Or.inl e.symm
      · exact Or.inr ⟨u, by omega, e⟩

theorem back_past (t : ℕ) (j : J) :
    past (out F) (Fintype.equivFin J j) (back d t) = hits F d j 0 t := by
  induction t with
  | zero => simp [back, past, hits]
  | succ t ih =>
    rw [back, past, ih]
    unfold hits
    rw [sum_range_succ, zero_add]
    simp [out]

theorem back_value (t : ℕ) (x : D) :
    value (out F) (back d t) (Fintype.equivFin D x) = score F d t x := by
  unfold value score denom
  rw [← (Fintype.equivFin J).sum_comp]
  refine sum_congr rfl fun j _ => ?_
  rw [back_past]
  simp [out]

omit [DecidableEq D] in
theorem back_total : total (out F) = mass F := by
  unfold total mass
  rw [← (Fintype.equivFin J).sum_comp]
  simp [out]

variable {F d} {h : ℕ}

theorem back_run (a : Legal F d h) : ∀ t ≤ h, Run (out F) (back d t) := by
  intro t
  induction t with
  | zero => exact fun _ => .start
  | succ t ih =>
    intro ht
    refine .elect (ih (by omega)) ?_ ?_
    · rw [back_mem]
      rintro ⟨u, hu, e⟩
      exact a.fresh t (by omega) u hu e
    · intro y hy
      obtain ⟨x, rfl⟩ := (Fintype.equivFin D).surjective y
      rw [back_value, back_value]
      refine a.best t (by omega) x fun u hu e => hy ?_
      rw [back_mem]; exact ⟨u, hu, e⟩

/-- Conversely, a legal prefix of the Variable module is a list run. -/
theorem backward (a : Legal F d h) :
    Good (out F) (back d h) ∧ rat (out F) (back d h) = ratio F d h ∧
      ∀ j, past (out F) (Fintype.equivFin J j) (back d h) = hits F d j 0 h := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by have := a.length_pos; omega⟩
  refine ⟨⟨?_, by simp [back], back_run a _ le_rfl⟩, ?_, back_past F d _⟩
  · rw [back_total]; exact a.positive
  · unfold rat ratio gain
    rw [back_length, back_total, back, lastScore, back_value, Nat.add_sub_cancel]
end Out

theorem Val_eq (r : ℕ) : Val r = {q | Att r q} := by
  ext q
  constructor
  · rintro ⟨v, k, E, l, g, cap, rfl⟩
    obtain ⟨c, leg, e, hh⟩ := forward E g
    exact ⟨Fin v, Fin k, inferInstance, inferInstance, fun a b => Classical.propDecidable (a = b),
      into E l, c, l.length, leg, fun i hi => (hh i).trans_le (cap i hi), e⟩
  · rintro ⟨J, D, fj, fd, dd, F, d, h, a, cap, rfl⟩
    obtain ⟨g, e, hh⟩ := backward a
    refine ⟨_, _, out F, back d h, g, fun i hi => ?_, e⟩
    obtain ⟨j, rfl⟩ := (Fintype.equivFin J).surjective i
    rw [hh]
    exact cap j (by simpa [out] using hi)

theorem ValAll_eq : ValAll = {q | ∃ r, Att r q} := by
  ext q
  constructor
  · rintro ⟨v, k, E, l, g, rfl⟩
    obtain ⟨c, leg, e, _⟩ := forward E g
    exact ⟨l.length, Fin v, Fin k, inferInstance, inferInstance, fun a b => Classical.propDecidable (a = b),
      into E l, c, l.length, leg, @length_cap _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _, e⟩
  · rintro ⟨r, J, D, fj, fd, dd, F, d, h, a, cap, rfl⟩
    obtain ⟨g, e, _⟩ := backward a
    exact ⟨_, _, out F, back d h, g, e⟩

theorem S_eq (r : ℕ) : S r = Cr r := by rw [S, Val_eq, Cr]
theorem SAll_eq : SAll = Aporilume.SeqPAV.Cap.star := by rw [SAll, ValAll_eq, Aporilume.SeqPAV.Cap.star]

theorem choice : Choice := by
  rintro r m ⟨_, _, h⟩
  rw [Hn_eq] at h
  obtain ⟨B, b, c⟩ := Variable.chooseBase h
  exact ⟨Variable.larger h, B, b, by rwa [Hn_eq]⟩

theorem range : Range := by
  rintro r m B ⟨hr, hm, h⟩ ⟨b, c⟩
  rw [Hn_eq] at h c
  rw [eps_eq, del_eq]
  exact Variable.bounds hr hm h b c

theorem conversion.{u, v} : Conversion.{u, v} := by
  rintro r m B ⟨hr, hm, h⟩ ⟨b, c⟩ I C _ E l g cap pos
  rw [Hn_eq] at h c
  obtain ⟨p, leg, e, hh⟩ := forward E g
  obtain ⟨q, a, le⟩ := Variable.conversion hr hm h b c leg
    (fun i hi => (hh i).trans_le (cap i hi)) (by rw [e]; exact pos)
  exact ⟨q, by rw [Val_eq]; exact a, by rw [del_eq, ← e]; exact le⟩

theorem genuine : Genuine := by
  have low {r : ℕ} (hr : 1 ≤ r) : (1 : ℝ) ∈ Val r := by rw [Val_eq]; exact one_att hr
  constructor
  · intro r hr
    have bd : BddAbove (Val r) := ⟨13 / 3, fun q hq => att_bound (by rwa [Val_eq] at hq)⟩
    exact ⟨isLUB_csSup ⟨1, low hr⟩ bd, le_csSup bd (low hr)⟩
  · refine isLUB_csSup ⟨1, ?_⟩ ⟨13 / 3, ?_⟩
    · rw [ValAll_eq]; exact ⟨1, one_att le_rfl⟩
    · intro q hq
      rw [ValAll_eq] at hq
      obtain ⟨r, a⟩ := hq
      exact att_bound a

theorem bound : Bound := by
  rintro r m B ⟨hr, hm, h⟩ ⟨b, c⟩
  rw [Hn_eq] at h c
  rw [S_eq, S_eq, SAll_eq, del_eq]
  obtain ⟨x, y⟩ := Variable.uniform hr hm h b c
  exact ⟨x, y, cap_le_star (by omega)⟩

theorem strict : Strict := by
  rintro r m ⟨hr, hm, h⟩
  rw [Hn_eq] at h
  rw [S_eq, S_eq]
  exact Variable.strict hr hm h

theorem four_harmonic : Hn 4 = 25 / 12 := by rw [Hn_eq]; exact Variable.harmonicFour

theorem numbers : Example := by
  obtain ⟨b, h, c, e, d⟩ := Variable.at28
  obtain ⟨_, _, _, _, y, z⟩ := Variable.twoFive
  refine ⟨four_harmonic, ⟨by decide, by decide, by rw [Hn_eq]; exact_mod_cast h⟩,
    ⟨b, by rw [Hn_eq]; exact_mod_cast c⟩, by rw [eps_eq]; exact e, by rw [del_eq]; exact d, ?_, ?_⟩
  · rw [S_eq, S_eq]; exact y
  · rw [S_eq, S_eq]; exact z

theorem recover : Recover := by
  intro r m hr hm h
  rw [Hn_eq] at h
  obtain ⟨g, c, e, p, le, _⟩ := Variable.four hr hm h
  have fac : factor m = 1 - 3 / (4 : ℝ) ^ m := rfl
  refine ⟨⟨hr, hm, by rw [Hn_eq]; exact g⟩, ⟨by decide, by rw [Hn_eq]; exact_mod_cast c⟩,
    by rw [eps_eq]; exact e, ?_, ?_⟩
  · rw [del_eq]; rw [fac] at le; linarith
  · rw [S_eq, del_eq, ← fac]
    exact div_le_div_of_nonneg_left (zero_le_one.trans (one_le_cap hr)) p le

theorem edges : Edges := by
  obtain ⟨one, eq, e, d⟩ := Variable.boundary
  have h1 : Hn 1 = 1 := by rw [Hn_eq]; exact one
  refine ⟨h1, ?_, ?_, ?_, ?_, by rw [eps_eq]; exact e, by rw [del_eq]; exact d⟩
  · rintro ⟨_, _, h⟩; norm_num [h1] at h
  · intro B hB
    have b : (3 : ℝ) < B := by exact_mod_cast hB
    unfold eps
    rw [show 2 - 1 = 1 from rfl, h1, sub_neg, Nat.cast_one, one_mul, one_mul,
      div_lt_one (by linarith)]
    linarith
  · refine ⟨by decide, by decide, ?_⟩
    rw [show 5 - 1 = 4 from rfl, four_harmonic]; norm_num
  · rintro ⟨_, h⟩
    rw [Hn_eq, show 5 - 1 = 4 from rfl] at h
    push_cast at h eq
    linarith

end Remark42
