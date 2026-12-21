module

public import Aporilume.CrossingBlocks

/-! Sections 6.2–6.3. Replace phases by a bounded scalar potential. -/
@[expose] public section
namespace Aporilume.Crossing.Blocks
open Finset Aporilume.CrossingArithmetic
variable {h : ℕ}

/-- S and N are prefix counts for singleton and nontriple columns. -/
structure Data (h : ℕ) where
  w : ℕ
  d : ℕ
  t : ℕ
  u : Lengths h
  S : ℕ → ℕ
  N : ℕ → ℕ
  su : UnitStep S
  nu : UnitStep N
  bound : ∀ i, u i ≤ w
  total : ∑ i, u i = w+d+2*t
  count : N w - N 0 + t = w
  diff : ∀ b : Lengths h, (∑ i, b i) = w → ∀ i, used N b i ≤ used S b i + d
  missed : ∀ b : Lengths h, (∑ i, b i) = w → ∀ i, b i ≤ used N b i + t
  nested : ∀ b : Lengths h, ∀ i, used S b i ≤ used N b i

variable (D : Data h)

def x (b : Lengths h) (i : Fin h) := D.u i - used D.N b i

def Good (b : Lengths h) := ∀ i j, i ≠ j → x D b i + x D b j ≤ D.d+2*D.t

def Interval (b : Lengths h) := ∀ i j k, i < j → j < k → 0 < b i → 0 < b k → 0 < b j

structure Legal (b : Lengths h) : Prop where
  total : ∑ i, b i = D.w
  support : Interval b
  cap : ∀ i, b i ≤ D.u i
  single : ∀ i, D.u i ≤ D.d+D.t+used D.S b i

def Nonhard := ∀ a b : Fin h, a ≠ b → D.d+D.t < D.u a → D.d+D.t < D.u b →
  (∀ i, i ≠ a → i ≠ b → D.u i ≤ D.d+D.t) →
  D.u a + D.u b + (univ.filter fun i => min a b < i ∧ i < max a b).card ≤ D.w+D.d+D.t

variable {D} {b : Lengths h}

theorem Legal.capX (L : Legal D b) (i : Fin h) : x D b i ≤ D.d+D.t := by
  have := L.single i; have := D.nested b i; unfold x; omega

theorem Legal.sumX (L : Legal D b) : ∑ i, x D b i = D.d+3*D.t := by
  have eq : ∑ i, (x D b i + used D.N b i) = ∑ i, D.u i := by
    refine sum_congr rfl fun i _ => Nat.sub_add_cancel ((bounded D.nu b i).trans (L.cap i))
  rw [sum_add_distrib,telescope D.nu b,L.total,D.total] at eq
  have := D.count; omega

theorem Legal.spare (L : Legal D b) (i : Fin h) (hi : D.t < x D b i) : b i < D.u i := by
  have := D.missed b L.total i; unfold x at hi; omega

theorem Legal.slack (L : Legal D b) (i : Fin h) (hi : x D b i < D.t) :
    D.u i < D.d+D.t+used D.S b i := by
  have := D.diff b L.total i; unfold x at hi; omega

def CanGive (b : Lengths h) (j : Fin h) := 0 < b j ∧
  (1 < b j ∨ (∀ i, 0 < b i → j ≤ i) ∨ ∀ i, 0 < b i → i ≤ j)

theorem give (L : Legal D b) {a z j : Fin h} (az : a ≠ z)
    (bad : D.d+2*D.t < x D b a + x D b z) (pa : 0 < b a) (aj : a ≠ j)
    (can : CanGive b j) (safe : D.u z ≤ D.d+D.t ∨ z < min a j ∨ max a j < z) :
    Legal D (move b a j) ∧ (Good D (move b a j) ∨
      D.d+2*D.t < x D (move b a j) a + x D (move b a j) z) := by
  obtain ⟨high,_,low⟩ := conflict_low _ _ _ a z az L.capX L.sumX bad
  have leg : Legal D (move b a j) := by
    refine ⟨(move_total _ _ _ can.1).trans L.total,?_,?_,?_⟩
    · intro i k m ik km pi pm
      have old (r : Fin h) (p : 0 < move b a j r) : 0 < b r := by
        by_cases e : r = a
        · exact e.symm ▸ pa
        · unfold move at p; rw [ite_eq_right e] at p; omega
      have u := old i pi
      have v := old m pm
      have q := L.support i k m ik km u v
      unfold move
      by_cases e : k = j
      · subst k
        simp only [ite_true]
        rcases can.2 with t|t|t
        · omega
        · have := t i u; omega
        · have := t m v; omega
      · rw [ite_eq_right e]; omega
    · intro i
      have := L.cap i
      have := L.spare a high
      unfold move; split <;> subst_vars <;> omega
    · intro i
      obtain ⟨loss,stable⟩ := move_loss D.su b a j i can.1
      have si := L.single i
      by_cases e : i = a
      · have := stable (.inl e); omega
      by_cases r : i = z
      · subst i
        rcases safe with h|h
        · omega
        · have := stable (.inr h); omega
      have := L.slack i (low i e r); omega
  refine ⟨leg,?_⟩
  by_cases still : D.d+2*D.t < x D (move b a j) a + x D (move b a j) z
  · exact Or.inr still
  left; intro i k ik
  by_cases out : (i ≠ a ∧ i ≠ z) ∨ (k ≠ a ∧ k ≠ z)
  · apply no_new_conflict _ _ _ _ a z i k az L.capX L.sumX bad leg.capX _ out
    intro r
    have := (move_loss D.nu b a j r can.1).1
    unfold x; omega
  · push Not at out
    have cases' : (i = a ∧ k = z) ∨ (i = z ∧ k = a) := by grind
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem visited (L : Legal D b) {a z : Fin h} (az : a ≠ z)
    (bad : D.d+2*D.t < x D b a + x D b z) : 0 < b a ∨ 0 < b z := by
  let e := fun i => D.u i - b i
  have eq : ∑ i, (e i + b i) = ∑ i, D.u i :=
    sum_congr rfl fun i _ => Nat.sub_add_cancel (L.cap i)
  rw [sum_add_distrib,L.total,D.total] at eq
  have A := sum_erase_add univ e (mem_univ a)
  have B := single_le_sum (f:=e) (fun _ _ => Nat.zero_le _)
    (by simp [az.symm] : z ∈ univ.erase a)
  unfold x at bad
  have ea : e a = D.u a - b a := rfl
  have ez : e z = D.u z - b z := rfl
  omega

theorem terminal (L : Legal D b) (nh : Nonhard D) {a z : Fin h} (az : a ≠ z)
    (bad : D.d+2*D.t < x D b a + x D b z)
    (none : ∀ i, CanGive b i → i = a ∨ i = z) :
    0 < b a ∧ CanGive b z ∧ (D.u a ≤ D.d+D.t ∨ D.u z ≤ D.d+D.t) := by
  obtain ⟨ha,hz,low⟩ := conflict_low _ _ _ a z az L.capX L.sumX bad
  let T := univ.filter fun i => 0 < b i
  have nt : T.Nonempty := by
    rcases visited L az bad with m|m
    · exact ⟨a,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    · exact ⟨z,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  let l := T.min' nt
  let r := T.max' nt
  have lo (i) (p : 0 < b i) : l ≤ i := T.min'_le i (mem_filter.mpr ⟨mem_univ _,p⟩)
  have hi (i) (p : 0 < b i) : i ≤ r := T.le_max' i (mem_filter.mpr ⟨mem_univ _,p⟩)
  have gl : CanGive b l := ⟨(mem_filter.mp (T.min'_mem nt)).2,.inr (.inl lo)⟩
  have gr : CanGive b r := ⟨(mem_filter.mp (T.max'_mem nt)).2,.inr (.inr hi)⟩
  have dl := none l gl
  have dr := none r gr
  have lr : l < r := by
    by_contra! hrl
    have eq : (∑ i, b i) = b l := by
      apply sum_eq_single_of_mem l (mem_univ _)
      intro i _ ne
      by_contra! e
      have := lo i (Nat.pos_of_ne_zero e); have := hi i (Nat.pos_of_ne_zero e); omega
    have high : D.t < x D b l := by rcases dl with e|e <;> rw [e] <;> assumption
    have := L.spare l high; have := D.bound l; have := L.total; omega
  have pa : 0 < b a := by
    have e : a = l ∨ a = r := by omega
    rcases e with e|e
    · rw [e]; exact gl.1
    · rw [e]; exact gr.1
  have gz : CanGive b z := by
    have e : z = l ∨ z = r := by omega
    rcases e with e|e <;> rw [e] <;> assumption
  refine ⟨pa,gz,?_⟩
  by_contra! heavy
  have small (i) (ia : i ≠ a) (iz : i ≠ z) : b i ≤ 1 := by
    by_contra! m
    exact (none i ⟨by omega,.inl m⟩).elim ia iz
  have only (i) (ia : i ≠ a) (iz : i ≠ z) : D.u i ≤ D.d+D.t := by
    have := small i ia iz
    have := L.slack i (low i ia iz)
    have := bounded D.su b i
    omega
  have budget := nh a z az heavy.1 heavy.2 only
  let M := univ.filter fun i => min a z < i ∧ i < max a z
  have outsideBound (i : Fin h) : used D.N b i ≤
      (if i = a then used D.N b a else 0) + (if i = z then used D.N b z else 0) +
      (if i ∈ M then 1 else 0) := by
    by_cases ia : i = a
    · subst i; simp; omega
    by_cases iz : i = z
    · subst i; simp; omega
    have := bounded D.nu b i
    have := small i ia iz
    by_cases p : 0 < b i
    · have := lo i p; have := hi i p
      have im : i ∈ M := by simp [M,min_lt_iff,lt_max_iff]; omega
      simp only [im,ite_true]
      omega
    · omega
  have s := sum_le_sum (s:=univ) (fun i _ => outsideBound i)
  rw [telescope D.nu b,L.total,sum_add_distrib,sum_add_distrib] at s
  simp at s
  change D.u a + D.u z + M.card ≤ _ at budget
  have := D.count
  have := (bounded D.nu b a).trans (L.cap a)
  have := (bounded D.nu b z).trans (L.cap z)
  unfold x at bad
  omega

/-- Prefer the heavier anchor a. A move increases 2*b a + b z, including
when a nonheavy z hands its last cell to a. -/
theorem progress (L : Legal D b) (nh : Nonhard D) {a z : Fin h} (az : a ≠ z)
    (priority : D.u z ≤ D.u a) (bad : D.d+2*D.t < x D b a + x D b z) :
    ∃ c, Legal D c ∧ 2*b a + b z < 2*c a + c z ∧
      (Good D c ∨ D.d+2*D.t < x D c a + x D c z) := by
  by_cases none : ∀ i, CanGive b i → i = a ∨ i = z
  · obtain ⟨pa,gz,weak⟩ := terminal L nh az bad none
    obtain ⟨ok,next⟩ := give L az bad pa az gz (.inl (by omega))
    exact ⟨_,ok,by simp [move,az,az.symm]; omega,next⟩
  push Not at none
  obtain ⟨j,g,ja,jz⟩ := none
  have pj := g.1
  have v := visited L az bad
  have choice : (0 < b a ∧ (z < min a j ∨ max a j < z)) ∨
      (0 < b z ∧ (a < min z j ∨ max z j < a)) := by
    simp only [lt_min_iff,max_lt_iff]
    by_cases pa : 0 < b a
    · by_cases inside : (a < z ∧ z < j) ∨ (j < z ∧ z < a)
      · rcases inside with i|i
        · exact .inr ⟨L.support _ _ _ i.1 i.2 pa pj,by omega⟩
        · exact .inr ⟨L.support _ _ _ i.1 i.2 pj pa,by omega⟩
      · exact .inl ⟨pa,by omega⟩
    · have pz : 0 < b z := by omega
      have no1 : ¬(z < a ∧ a < j) := fun e => pa (L.support _ _ _ e.1 e.2 pz pj)
      have no2 : ¬(j < a ∧ a < z) := fun e => pa (L.support _ _ _ e.1 e.2 pj pz)
      exact .inr ⟨pz,by omega⟩
  rcases choice with ⟨pa,s⟩|⟨pz,s⟩
  · obtain ⟨ok,next⟩ := give L az bad pa ja.symm g (.inr s)
    exact ⟨_,ok,by simp [move,ja.symm,jz.symm,az.symm],next⟩
  · obtain ⟨ok,next⟩ := give L az.symm (by omega) pz jz.symm g (.inr s)
    rw [add_comm (x _ _ z)] at next
    exact ⟨_,ok,by simp [move,ja.symm,jz.symm,az],next⟩

theorem repair (L : Legal D b) (nh : Nonhard D) : ∃ c, Legal D c ∧ Good D c := by
  by_cases ready : Good D b
  · exact ⟨b,L,ready⟩
  unfold Good at ready
  push Not at ready
  obtain ⟨i,j,ij,viol⟩ := ready
  have ordered : ∃ a z, a ≠ z ∧ D.u z ≤ D.u a ∧ D.d+2*D.t < x D b a + x D b z := by
    rcases le_total (D.u j) (D.u i) with h|h
    · exact ⟨i,j,ij,h,viol⟩
    · exact ⟨j,i,ij.symm,h,by omega⟩
  obtain ⟨a,z,az,priority,bad⟩ := ordered
  clear viol ij i j
  suffices ∀ fuel : ℕ, ∀ b, Legal D b → D.d+2*D.t < x D b a + x D b z →
      3*D.w ≤ fuel + 2*b a + b z → ∃ c, Legal D c ∧ Good D c from
    this (3*D.w) b L bad (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro r ok v _
    have := ok.spare a (conflict_low _ _ _ a z az ok.capX ok.sumX v).1
    have := D.bound a; have := D.bound z; have := ok.cap z; omega
  | succ n ih =>
    intro r ok v _
    obtain ⟨c,legal,inc,good|more⟩ := progress ok nh az priority v
    · exact ⟨_,legal,good⟩
    · exact ih c legal more (by omega)

#print axioms repair
#print axioms terminal
#print axioms give
end Aporilume.Crossing.Blocks
