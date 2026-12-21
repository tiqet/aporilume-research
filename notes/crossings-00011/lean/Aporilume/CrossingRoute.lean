module

public import Aporilume.CrossingNormal

/-! Section 5: interpolate between retained labels. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset

def gapSet (p : Mark) := Ioo p.1 p.2

theorem separate {S : Finset ℕ} {c : ℕ → Bool} {p q : Mark}
    (hp : p ∈ switches S c) (hq : q ∈ switches S c) (ne : p ≠ q) :
    p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  obtain ⟨pl,pr,lt,pn⟩ := (switch_iff.mp hp).1
  obtain ⟨ql,qr,gt,qn⟩ := (switch_iff.mp hq).1
  by_contra! h
  apply ne; apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with a|a|a
    · exact (pn _ ql a h.1).elim
    · exact a
    · exact (qn _ pl a h.2).elim
  · rcases lt_trichotomy p.2 q.2 with a|a|a
    · exact (qn _ pr h.1 a).elim
    · exact a
    · exact (pn _ qr h.2 a).elim

theorem disjoint_budget (S : Finset ℕ) (c : ℕ → Bool) (f : ℕ → ℕ)
    {w : ℕ} (sw : ∀ i ∈ S, i < w) :
    (∑ p ∈ switches S c, ∑ j ∈ gapSet p, f j) ≤ ∑ j ∈ range w, f j := by
  have dis : Set.PairwiseDisjoint (↑(switches S c)) gapSet := by
    intro p hp q hq ne
    have := separate hp hq ne
    apply disjoint_left.mpr; intro j m n
    unfold gapSet at m n; rw [mem_Ioo] at m n; omega
  rw [← sum_biUnion dis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro j hj
  obtain ⟨p,hp,m⟩ := mem_biUnion.mp hj
  exact mem_range.mpr ((mem_Ioo.mp m).2.trans (sw _ (switch_iff.mp hp).1.2.1))

variable {h : ℕ}

def Adj (i j : Fin h) := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

def Route (p : ℕ → Fin h) := ∀ n, Adj (p n) (p (n+1))

def ramp (a b : Fin h) (s n : ℕ) : Fin h :=
  if a ≤ b then ⟨min b.val (a.val+(n-s)),by omega⟩
  else ⟨max b.val (a.val-(n-s)),by omega⟩

theorem ramp_adj (a b : Fin h) (s : ℕ) : Route (ramp a b s) := by
  intro n; unfold Adj ramp; split <;> simp only <;> omega

theorem ramp_left {s n : ℕ} (a b : Fin h) (l : n ≤ s) : ramp a b s n = a := by
  apply Fin.ext; unfold ramp; split <;> simp only <;> omega

theorem ramp_right {s n : ℕ} (a b : Fin h) (l : s + (max a.val b.val - min a.val b.val) ≤ n) :
    ramp a b s n = b := by
  apply Fin.ext; unfold ramp; split <;> simp only <;> omega

theorem ramp_middle {s n m : ℕ} {a b : Fin h} (l : ramp a b s n ≠ a) (r : ramp a b s n ≠ b)
    (eq : ramp a b s n = ramp a b s m) :
    Between a.val (ramp a b s n).val b.val ∧ n = m := by
  have ll : (ramp a b s n).val ≠ a.val := fun e => l (Fin.ext e)
  have rr : (ramp a b s n).val ≠ b.val := fun e => r (Fin.ext e)
  have ee := congrArg Fin.val eq
  clear l r eq
  unfold Between ramp at *
  split_ifs at * <;> simp only at * <;> omega

def anchor (a b : Fin h) (v : Bool) := if v then a else b

def Routes (S : Finset ℕ) (c : ℕ → Bool) (g : ℕ) (cost budget : ℕ → ℕ) :=
  ∀ x y, (x,y) ∈ switches S c → ∃ s, x < s ∧ s+g ≤ y ∧
    (∑ j ∈ Ico s (s+g), cost j) ≤ ∑ j ∈ Ioo x y, budget j

/-- Extend an entire route, charging each new window to the disjoint open gap. -/
theorem interpolate (S : Finset ℕ) (c : ℕ → Bool) (a b : Fin h) (g : ℕ)
    (cost budget : ℕ → ℕ) (dist : a.val+g+1 = b.val) (fund : Routes S c g cost budget)
    (ne : S.Nonempty) :
    ∃ p : ℕ → Fin h, Route p ∧ (∀ j ∈ S, p j = anchor a b (c j)) ∧
      (∀ j, j ≤ S.min' ne → p j = anchor a b (c (S.min' ne))) ∧
      (∀ j, S.max' ne ≤ j → p j = anchor a b (c (S.max' ne))) ∧
      ∀ j, p j ≠ a → p j ≠ b → Between a.val (p j).val b.val ∧
        ∃ x y s, (x,y) ∈ switches S c ∧ x < s ∧ s+g ≤ y ∧ j ∈ Ico s (s+g) ∧
          (∑ k ∈ Ico s (s+g), cost k) ≤ ∑ k ∈ Ioo x y, budget k ∧
          (∀ k ∈ Ioo x y, p k ≠ a → p k ≠ b → k ∈ Ico s (s+g)) ∧
          ∀ k ∈ Ioo x y, p k = p j → k = j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let y := S.max' ne
    have my : y ∈ S := S.max'_mem ne
    have high : ∀ k ∈ S, k ≤ y := fun k m => S.le_max' k m
    let T := S.erase y
    rcases T.eq_empty_or_nonempty with emp|nt
    · have only (k) (m : k ∈ S) : k = y := by
        by_contra d; have e : k ∈ T := mem_erase.mpr ⟨d,m⟩; rw [emp] at e; simp at e
      refine ⟨fun _ => anchor a b (c y),fun _ => by simp [Adj],
        fun k m => by rw [only k m],fun _ _ => by rw [only _ (S.min'_mem ne)],fun _ _ => rfl,?_⟩
      intro j l r; unfold anchor at l r; split at l <;> simp_all
    let x := T.max' nt
    have mx : x ∈ T := T.max'_mem nt
    have maxT : ∀ k ∈ T, k ≤ x := fun k m => T.le_max' k m
    have sub : T ⊆ S := erase_subset _ _
    have xy : x < y := lt_of_le_of_ne (high x (sub mx)) (mem_erase.mp mx).1
    have lift {i j} (m : (i,j) ∈ switches T c) : (i,j) ∈ switches S c := by
      obtain ⟨⟨u,v,l,n⟩,d⟩ := switch_iff.mp m
      refine switch_iff.mpr ⟨⟨sub u,sub v,l,fun k mk ik kj => n k (mem_erase.mpr ⟨?_,mk⟩) ik kj⟩,d⟩
      have := maxT j v; omega
    obtain ⟨p,st,hit,left,right,middle⟩ := ih T (erase_ssubset my) (fun i j m => fund i j (lift m)) nt
    have first : S.min' ne = T.min' nt := by
      have l := S.min'_le x (sub mx)
      exact le_antisymm (S.min'_le _ (sub (T.min'_mem nt)))
        (T.min'_le _ (mem_erase.mpr ⟨by omega,S.min'_mem ne⟩))
    have con : Consecutive S x y := ⟨sub mx,my,xy,fun k mk xk ky =>
      (not_le.mpr xk) (maxT k (mem_erase.mpr ⟨ky.ne,mk⟩))⟩
    have diff : c x ≠ c y → (x,y) ∈ switches S c := fun d => switch_iff.mpr ⟨con,d⟩
    obtain ⟨s,xs,pay⟩ : ∃ s, x < s ∧ (c x ≠ c y → s+g ≤ y ∧
        (∑ j ∈ Ico s (s+g), cost j) ≤ ∑ j ∈ Ioo x y, budget j) := by
      by_cases d : c x = c y
      · exact ⟨x+1,by omega,fun e => (e d).elim⟩
      obtain ⟨s,u,v⟩ := fund x y (diff d); exact ⟨s,u,fun _ => v⟩
    let f := ramp (anchor a b (c x)) (anchor a b (c y)) (s-1)
    let q := fun n => if n ≤ x then p n else f n
    have ql (n) (l : n ≤ x) : q n = p n := ite_eq_left l
    have qr (n) (l : x ≤ n) : q n = f n := by
      rcases l.eq_or_lt with rfl|e
      · simp only [q,le_refl,ite_true,hit _ mx,f,ramp_left _ _ (by omega : x ≤ s-1)]
      · exact ite_eq_right (not_le.mpr e)
    have last (n) (yn : y ≤ n) : q n = anchor a b (c y) := by
      rw [qr n (by omega)]; unfold f
      by_cases d : c x = c y
      · rw [d]; apply Fin.ext; unfold ramp; simp
      · apply ramp_right; have := (pay d).1; unfold anchor; split_ifs <;> omega
    refine ⟨q,?_,?_,?_,last,?_⟩
    · intro n
      by_cases l : n < x
      · rw [ql n l.le,ql (n+1) l]; exact st n
      · rw [qr n (by omega),qr (n+1) (by omega)]; exact ramp_adj _ _ _ n
    · intro n m; by_cases e : n = y
      · subst n; exact last _ le_rfl
      · have u : n ∈ T := mem_erase.mpr ⟨e,m⟩
        rw [ql n (maxT n u)]; exact hit n u
    · rw [first]; intro n l; rw [ql n (l.trans (maxT _ (T.min'_mem nt)))]; exact left n l
    · intro n l r
      by_cases k : n ≤ x
      · rw [ql n k] at l r ⊢
        obtain ⟨u,i,j,t,m,e1,e2,e3,e4,win,uniq⟩ := middle n l r
        refine ⟨u,i,j,t,lift m,e1,e2,e3,e4,?_,?_⟩ <;> intro v hv <;>
          rw [ql v ((mem_Ioo.mp hv).2.le.trans (maxT j (switch_iff.mp m).1.2.1))]
        · exact win v hv
        · exact uniq v hv
      · rw [qr n (by omega)] at l r ⊢
        have ab : ∀ z, f n ≠ anchor a b z := by intro z; unfold anchor; split <;> assumption
        have rr := ramp_middle (s:=s-1) (a:=anchor a b (c x)) (b:=anchor a b (c y)) (n:=n)
          (ab _) (ab _) rfl
        have d : c x ≠ c y := by intro e; have := rr.1; rw [e] at this; unfold Between at this; omega
        have lo : s ≤ n := by by_contra! bad; exact ab _ (ramp_left _ _ (by omega : n ≤ s-1))
        have up : n < s+g := by
          by_contra! bad; apply ab (c y); apply ramp_right; unfold anchor; split_ifs <;> omega
        refine ⟨?_,x,y,s,diff d,xs,(pay d).1,mem_Ico.mpr ⟨lo,up⟩,(pay d).2,?_,?_⟩
        · have u := rr.1; change Between _ (f n).val _ at u
          unfold anchor Between at u; unfold Between; split_ifs at u <;> omega
        · intro v hv; rw [qr v (mem_Ioo.mp hv).1.le]
          intro va vb
          have avoid : ∀ z, f v ≠ anchor a b z := by intro z; unfold anchor; split <;> assumption
          rw [mem_Ico]; constructor
          · by_contra! bad; exact avoid _ (ramp_left _ _ (by omega : v ≤ s-1))
          · by_contra! bad; apply avoid (c y); apply ramp_right; unfold anchor; split_ifs <;> omega
        · intro v hv eq; rw [qr v (mem_Ioo.mp hv).1.le] at eq
          exact (ramp_middle (a:=anchor a b (c x)) (b:=anchor a b (c y)) (s:=s-1)
            (n:=n) (m:=v) (ab _) (ab _) eq.symm).2.symm

#print axioms interpolate
end Aporilume.Crossing
