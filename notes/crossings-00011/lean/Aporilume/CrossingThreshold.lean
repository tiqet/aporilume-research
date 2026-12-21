module

public import Aporilume.CrossingWord

/-! Sections 3 and 8: singleton cuts, the K=1 normal form and the two
small witnesses. All grids are sets of zero positions. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset
variable {h w : ℕ} {X : Grid h w}

theorem singleton_unique {j : Fin w} {a b : Fin h} (hj : cols X j ≤ 1)
    (ha : (a,j) ∈ X) (hb : (b,j) ∈ X) : a = b := by
  have eq : (a,j) = (b,j) := card_le_one.mp hj
    (a,j) (mem_filter.mpr ⟨ha,rfl⟩) (b,j) (mem_filter.mpr ⟨hb,rfl⟩)
  exact congrArg Prod.fst eq

theorem visits (P : Walk X) (j : Fin w) : ∃ a, (a,j) ∈ X := by
  have := P.finish
  obtain ⟨k,m,e⟩ := hits (l:=0) (r:=P.n) P.cs le_rfl (Nat.zero_le _) j.val
    (by simp [P.start]) (by omega)
  exact ⟨P.row k,by rw [← Fin.ext e]; exact P.zero k (mem_Icc.mp m).2⟩

theorem adjacent_singletons (P : Walk X) {j k : Fin w} (next : k.val = j.val + 1)
    (hj : cols X j ≤ 1) (hk : cols X k ≤ 1) {a b : Fin h}
    (ha : (a,j) ∈ X) (hb : (b,k) ∈ X) : a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1 := by
  have := P.finish
  obtain ⟨l,r,_,lr,rn,el,er,inside⟩ := slab (a:=j.val) (b:=k.val) P.cs le_rfl
    (Nat.zero_le P.n) (by simp [P.start]) (by omega) (by omega)
  have ar := singleton_unique hj ha (a:=a) (b:=P.row l)
    (by rw [← Fin.ext el]; exact P.zero l (by omega))
  have br := singleton_unique hk hb (a:=b) (b:=P.row r)
    (by rw [← Fin.ext er]; exact P.zero r rn)
  have e : r = l+1 := by
    by_contra bad
    have := inside (l+1) (by omega) (by omega)
    omega
  rw [ar,br,e]
  exact P.rs l (by omega)

theorem normalize_one (Y : Grid h w) (hw : 0 < w) (bound : ∀ j, cols Y j ≤ 1) :
    Barrier Y ↔ Word Y := by
  refine ⟨?_,word_barrier hw⟩
  rintro ⟨A,r,c,⟨P⟩⟩
  choose p hp using visits P
  rw [← c] at bound
  exact ⟨A,r,c,p,hp,fun j k e => adjacent_singletons P e (bound j) (bound k) (hp j) (hp k)⟩

/-- A separated support forces the item row to be constant along a singleton run. -/
theorem indivisible (P : Walk X) (p : Fin w → Fin h) (a b : Fin w) (ab : a ≤ b)
    (one : ∀ j, a ≤ j → j ≤ b → cols X j ≤ 1 ∧ (p j,j) ∈ X ∧ (p j).val % 2 = 0) :
    p a = p b := by
  suffices ∀ n : ℕ, ∀ j : Fin w, j.val = n → a ≤ j → j ≤ b → p a = p j from
    this _ b rfl ab le_rfl
  intro n
  induction n with
  | zero => intro j e l _; rw [show j = a by omega]
  | succ n ih =>
    intro j e l r
    by_cases same : j = a
    · rw [same]
    let i := (⟨n,by omega⟩ : Fin w)
    have ei : i.val = n := rfl
    have ai : a ≤ i := by omega
    have ib : i ≤ b := by omega
    obtain ⟨ci,mi,ei⟩ := one i ai ib
    obtain ⟨cj,mj,ej⟩ := one j l r
    have := adjacent_singletons P (j:=i) (k:=j) e ci cj mi mj
    rw [ih i rfl ai ib]
    exact Fin.ext (by omega)

/-! For three columns, each row with two zeros must use at least one
of the two singleton columns. This pins their unordered pair of rows. -/
theorem outer_rows {A : Grid 4 3} {j k : Fin 3} (jk : j ≠ k)
    (cj : cols A j ≤ 1) (ck : cols A k ≤ 1) {a b : Fin 4}
    (aj : (a,j) ∈ A) (bk : (b,k) ∈ A) {i : Fin 4} (hi : rows A i = 2) :
    i = a ∨ i = b := by
  by_contra! hne
  have : rows A i ≤ 1 := by
    apply card_le_one.mpr
    have avoid (x : Fin 3) (m : (i,x) ∈ A) : x ≠ j ∧ x ≠ k := by
      constructor
      · rintro rfl; exact hne.1 (singleton_unique cj m aj)
      · rintro rfl; exact hne.2 (singleton_unique ck m bk)
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    obtain ⟨my,ey⟩ := mem_filter.mp hy
    change r = i at ex
    change s = i at ey
    subst r; subst s
    have u := avoid x mx
    have v := avoid y my
    have same : x = y := by omega
    rw [same]
  omega

def blocked3 : Grid 4 3 := {(0,0),(2,1),(0,2),(1,2),(2,2)}
def open3 : Grid 4 3 := {(0,0),(2,2),(0,1),(1,1),(2,1)}
def open4 : Grid 4 3 := {(0,0),(3,2),(0,1),(1,1),(2,1),(3,1)}

theorem order_sensitive : rows blocked3 = rows open3 ∧
    (cols blocked3 0,cols blocked3 1,cols blocked3 2) = (1,1,3) ∧
    (cols open3 0,cols open3 1,cols open3 2) = (1,3,1) ∧
    ¬ Barrier blocked3 ∧ Barrier open3 := by
  refine ⟨funext (by decide),by decide,by decide,?_,word_barrier (by decide) ?_⟩
  · rintro ⟨A,r,c,⟨P⟩⟩
    obtain ⟨a,ma⟩ := visits P 0
    obtain ⟨b,mb⟩ := visits P 1
    have cj : cols A 0 ≤ 1 := by rw [c]; decide
    have ck : cols A 1 ≤ 1 := by rw [c]; decide
    have ad := adjacent_singletons P (by decide : (1 : Fin 3).val = (0 : Fin 3).val + 1) cj ck ma mb
    have u := outer_rows (by decide : (0 : Fin 3) ≠ 1) cj ck ma mb (i:=0) (by rw [r]; decide)
    have v := outer_rows (by decide : (0 : Fin 3) ≠ 1) cj ck ma mb (i:=2) (by rw [r]; decide)
    omega
  · exact ⟨open3,rfl,rfl,fun j => ⟨j.val, by omega⟩,by decide,by decide⟩

theorem four_failure : (cols open4 0,cols open4 1,cols open4 2) = (1,4,1) ∧
    Barrier open4 ∧ ¬ Word open4 := by
  refine ⟨by decide,⟨open4,rfl,rfl,⟨⟨3, fun i => ⟨min i 3,by omega⟩,
    fun i => if i = 0 then 0 else if i = 3 then 2 else 1,?_,?_,?_,rfl,rfl⟩⟩⟩,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · intro i hi; simp only; omega
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> decide
  · rintro ⟨A,r,c,p,m,s⟩
    have cj : cols A 0 ≤ 1 := by rw [c]; decide
    have ck : cols A 2 ≤ 1 := by rw [c]; decide
    have u := outer_rows (by decide : (0 : Fin 3) ≠ 2) cj ck (m 0) (m 2) (i:=0) (by rw [r]; decide)
    have v := outer_rows (by decide : (0 : Fin 3) ≠ 2) cj ck (m 0) (m 2) (i:=3) (by rw [r]; decide)
    have l := s 0 1 rfl
    have t := s 1 2 rfl
    omega

#print axioms order_sensitive
#print axioms four_failure
#print axioms indivisible
#print axioms normalize_one
end Aporilume.Crossing
