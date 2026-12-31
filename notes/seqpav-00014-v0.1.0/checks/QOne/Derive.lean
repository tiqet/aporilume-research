import Expected
import Aporilume.SeqPAV.Q1
import Aporilume.SeqPAV.Two

/-! The pinned statements of Expected.lean, derived from the exports of Q1 and Two. -/

open Finset Aporilume.SeqPAV Aporilume.SeqPAV.Cap
noncomputable section
namespace QOne

variable {h r k t : ℕ} {V : ℝ} {p : Mat} {c : ℕ → ℕ}

/-! ### From expected to implementation cuts. Positive widths are proved, not assumed. -/

theorem Normal.one_le (a : Normal h r V p) {s : ℕ} (hs : s < h) : 1 ≤ p s s := by
  have f := a.pop.fall a.ord (show s ≤ h-1 by omega) (by have := a.pos; omega)
  rwa [a.last] at f

theorem Normal.grow (a : Normal h r V p) {x y : ℕ} (xy : x ≤ y) (yh : y ≤ h) :
    (y:ℝ) - x ≤ K p y - K p x := by
  induction y, xy using Nat.le_induction with
  | base => simp
  | succ y _ ih =>
    have e : K p (y+1) = K p y + p y y := sum_range_succ _ _
    have := a.one_le (show y < h by omega)
    have := ih (by omega)
    push_cast
    linarith

def ext (c : ℕ → ℕ) (k h i : ℕ) : ℕ := if i ≤ k then c i else h

theorem width_eq {i : ℕ} (hi : i ≤ k) :
    Q1.width p k t (ext c k h) i = D (fun s => p s s) c k t h i := by
  rcases hi.eq_or_lt with rfl | lt
  · simp [Q1.width, D, ext, S, K]
  · simp [Q1.width, D, ext, S, K, lt, lt.le, lt.ne]

theorem ext_inc (tp : 1 ≤ t) (u : Cuts (fun s => p s s) c k t h) {i : ℕ} (hi : i < k+1) :
    ext c k h i < ext c k h (i+1) := by
  obtain ⟨_, inc, room, _⟩ := u
  unfold ext
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · rw [ite_eq_left lt.le, ite_eq_left (by omega)]; exact inc i lt
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]; omega

theorem ext_le (tp : 1 ≤ t) (u : Cuts (fun s => p s s) c k t h) {i : ℕ} (hi : i ≤ k+1) : ext c k h i ≤ h := by
  have fin : ext c k h (k+1) = h := by simp [ext]
  have : ∀ j, i ≤ j → j ≤ k+1 → ext c k h i ≤ ext c k h j := by
    intro j ij
    induction j, ij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (ext_inc tp u (by omega)).le
  exact (this _ hi le_rfl).trans_eq fin

def mk (a : Normal h r V p) (hk : 1 ≤ k) (ht : 1 ≤ t) (u : Cuts (fun s => p s s) c k t h) : Q1.Cuts p h k t where
  heads := hk
  hits := ht
  cut := ext c k h
  start := by simp [ext, u.1]
  finish := by simp [ext]
  inc := fun _ hi => ext_inc ht u hi
  room := by have := u.2.2.1; simp only [ext, le_refl, ite_true]; omega
  pos := by
    intro i hi
    have lt := ext_inc ht u hi
    have g := a.grow lt.le (ext_le ht u (show i+1 ≤ k+1 by omega))
    have : ((ext c k h i : ℕ):ℝ) < (ext c k h (i+1) : ℕ) := by exact_mod_cast lt
    have tp : (0:ℝ) < t := by exact_mod_cast ht
    unfold Q1.width
    apply div_pos (by linarith)
    split <;> linarith
  mono := by
    intro i hi
    rw [width_eq hi.le, width_eq (show i+1 ≤ k by omega)]
    exact u.2.2.2 i hi

section same
variable (a : Normal h r V p) (hk : 1 ≤ k) (ht : 1 ≤ t) (u : Cuts (fun s => p s s) c k t h)

theorem D_eq {i : ℕ} (hi : i ≤ k) : (mk a hk ht u).D i = D (fun s => p s s) c k t h i := width_eq hi

theorem cut_eq {i : ℕ} (hi : i ≤ k) : (mk a hk ht u).cut i = c i := by simp [mk, ext, hi]

theorem band_iff {i s : ℕ} (hi : i ≤ k) : (mk a hk ht u).InBand i s ↔ InBand c k h i s := by
  unfold Q1.Cuts.InBand InBand
  rw [cut_eq a hk ht u hi]
  rcases hi.eq_or_lt with rfl | lt
  · simp [(mk a hk ht u).finish]
  · rw [cut_eq a hk ht u (show i+1 ≤ k by omega), ite_eq_left lt]

theorem n_eq : (mk a hk ht u).n = h - c k := by
  unfold Q1.Cuts.n; rw [cut_eq a hk ht u le_rfl]

theorem L_eq : (mk a hk ht u).L = L (fun s => p s s) c k t h := by
  unfold Q1.Cuts.L L
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  rw [cut_eq a hk ht u (show i+1 ≤ k by omega), D_eq a hk ht u lt.le, D_eq a hk ht u (show i+1 ≤ k by omega),
    add_comm (1:ℝ) i]
  rfl

theorem M_eq : (mk a hk ht u).M = M (fun s => p s s) c k t h := by
  unfold Q1.Cuts.M M; rw [D_eq a hk ht u (Nat.zero_le _)]; rfl

theorem G_eq (U : ℝ) : (mk a hk ht u).G r U = G (fun s => p s s) c k t h r U := by
  unfold Q1.Cuts.G G; rw [L_eq, M_eq]

theorem theta_eq {i : ℕ} (hi : i < k) : (mk a hk ht u).theta i = theta (fun s => p s s) c k t h i := by
  unfold Q1.Cuts.theta theta
  rw [D_eq a hk ht u (Nat.zero_le _), D_eq a hk ht u hi.le, D_eq a hk ht u (show i+1 ≤ k by omega), add_comm (1:ℝ) i]

theorem loss_eq {i s : ℕ} (hi : i ≤ k) (hs : InBand c k h i s) :
    (mk a hk ht u).loss s = Theta (fun s => p s s) c k t h i := by
  rw [(mk a hk ht u).loss_eq (by omega) ((band_iff a hk ht u hi).mpr hs), Theta]
  unfold Q1.Cuts.spent
  rw [← sum_Ico_eq_sub _ hi]
  exact sum_congr rfl fun l hl => theta_eq a hk ht u (mem_Ico.mp hl).2

/-! ### The explicit populations agree. -/

theorem tuples_eq : (mk a hk ht u).atoms = tuples c k t h := by
  unfold Q1.Cuts.atoms tuples Q1.Cuts.tuples Q1.Cuts.choices Q1.Cuts.tail
  congr 1
  · congr 1
    funext i
    ext x
    rw [Q1.Cuts.bandMem, Q1.Cuts.InBand, cut_eq a hk ht u i.isLt.le, cut_eq a hk ht u i.isLt, mem_Ico]
  · congr 1
    ext x
    rw [cut_eq a hk ht u le_rfl]
    simp [and_comm]

theorem wt_eq (z : (Fin k → ℕ) × Finset ℕ) : (mk a hk ht u).weight z = wt (fun s => p s s) c k t h z := by
  unfold Q1.Cuts.weight Q1.Cuts.wt wt Q1.Cuts.prob
  rw [D_eq a hk ht u (Nat.zero_le _), Q1.Cuts.choices, card_powersetCard, (mk a hk ht u).tail_size, n_eq]
  congr 2
  exact prod_congr rfl fun i _ => by rw [D_eq a hk ht u i.isLt.le]

theorem law_eq : (mk a hk ht u).g = law (fun s => p s s) c k t h := by
  funext s x
  unfold Q1.Cuts.g law
  rw [tuples_eq a hk ht u]
  exact sum_congr rfl fun z _ => by rw [wt_eq a hk ht u]; rfl
end same

/-! ### Checkpoint 1 -/

theorem repair : Repair := by
  intro h r k t V p c _ hk ht a P κ g u
  let b := mk a hk ht u
  have pos : ∀ s < h, 0 < p s s := fun s hs => zero_lt_one.trans_le (a.one_le hs)
  have d0 : b.D 0 = κ := D_eq a hk ht u (Nat.zero_le _)
  have ge : b.g = g := law_eq a hk ht u
  obtain ⟨pg, hl, sy, la⟩ := b.repair a.pop a.ord a.last
  rw [d0, ge] at pg
  refine ⟨d0 ▸ b.Dpos (by omega), ?_, ?_, pg, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [← tuples_eq a hk ht u] at hz
    rw [← wt_eq a hk ht u]
    exact b.support pos hz
  · rw [← tuples_eq a hk ht u, ← d0, ← b.massProduct]
    exact sum_congr rfl fun z _ => (wt_eq a hk ht u z).symm
  · intro i hi s hs
    have hs' := (band_iff a hk ht u hi.le).mpr hs
    have e := (hl i hi i (by omega) s s hs' hs' le_rfl).1
    rw [ge, d0, show b.D i = _ from D_eq a hk ht u hi.le, add_comm (1:ℝ)] at e
    exact e
  · intro i hi j hj s x hs hx sx
    have e := (hl i hi j (by omega) s x ((band_iff a hk ht u hi.le).mpr hs) ((band_iff a hk ht u hj).mpr hx) sx).2
    rw [ge, d0, show b.D j = _ from D_eq a hk ht u hj, add_comm (1:ℝ)] at e
    exact e
  · intro s x y cs sx xh sy' yh
    have hs : b.InBand k s := (band_iff a hk ht u le_rfl).mpr ⟨cs, by simp; omega⟩
    rw [← ge, ← sy s x hs sx xh, ← sy s y hs sy' yh]
  · rw [ge, d0, show b.n = _ from n_eq a hk ht u] at la
    exact la

/-! ### Checkpoint 2 -/

theorem mass_nonneg {W : ℝ} {q : Mat} (a : Pop h r W q) : 0 ≤ W := by
  induction a with
  | zero => exact le_rfl
  | atom _ _ _ _ _ hw => exact hw
  | add _ _ x y => exact add_nonneg x y

theorem removal : Removal := by
  intro h r k t V p c hr hk ht cap a P κ g ℓ u
  let b := mk a hk ht u
  have d0 : b.D 0 = κ := D_eq a hk ht u (Nat.zero_le _)
  have ge : b.g = g := law_eq a hk ht u
  have le : b.L = ℓ := L_eq a hk ht u
  have kp : 0 < κ := d0 ▸ b.Dpos (by omega)
  have sp : b.spent k = Theta P c k t h 0 := by
    unfold Theta Q1.Cuts.spent
    rw [Nat.Ico_zero_eq_range]
    exact sum_congr rfl fun l hl => theta_eq a hk ht u (mem_range.mp hl)
  have tele := b.telescope (Nat.zero_le k) (by omega)
  have s0 : b.spent 0 = 0 := by simp [Q1.Cuts.spent]
  rw [s0, sub_zero, sp, d0, show b.D k = _ from D_eq a hk ht u le_rfl, Nat.cast_zero, add_zero, div_one, mul_sub,
    mul_one_div, div_self kp.ne', mul_one_div] at tele
  obtain ⟨W, q, pq, cost, off, diag⟩ := b.removal a.pop hr
  obtain ⟨pg, hl, _, la⟩ := b.repair a.pop a.ord a.last
  have ord := b.repaired a.pop a.ord hl off diag
  have wn := mass_nonneg pq
  rw [d0, le] at cost
  rw [d0, ge] at pg
  rw [ge] at ord
  rw [ge, d0, show b.n = _ from n_eq a hk ht u] at la
  have suf : InBand c k h k (h-1) := ⟨by have := u.2.2.1; omega, by have := a.pos; simp; omega⟩
  refine ⟨fun i hi => theta_eq a hk ht u hi ▸ b.theta_pos hi, tele, sp ▸ b.budget_lt, W, q, pq, cost, ?_, ?_,
    (pq.widen cap.le).add pg, ord, kp, by linarith, ?_, ?_⟩
  · intro i hi s hs
    rw [diag s, show b.loss s = _ from loss_eq a hk ht u hi hs]
  · intro j hj s x sx hx
    have := off s x sx
    rwa [show b.loss x = _ from loss_eq a hk ht u hj hx] at this
  · have : (1 - ℓ/r) * κ = κ - κ*ℓ/r := by ring
    linarith
  · rw [Pi.add_apply, Pi.add_apply, diag, show b.loss (h-1) = _ from loss_eq a hk ht u le_rfl suf, la, a.last]
    simp [Theta]

/-! ### Checkpoint 3 -/

theorem factor : Factor := by
  intro a b x M ab xM p1 p2 _
  have e : 1 + (a-b)/(M+b) = (M+a)/(M+b) := by
    rw [eq_div_iff p2.ne', add_mul, div_mul_cancel₀ _ p2.ne']
    ring
  rw [e, div_le_div_iff₀ p2 p1]
  linarith only [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr xM)]

theorem le_mass (a : Pop h r V p) (s x : ℕ) : p s x ≤ V := by
  induction a with
  | zero => exact le_rfl
  | atom T _ _ _ w hw =>
    apply mul_le_of_le_one_right hw
    unfold unitScore
    split
    · exact div_le_self zero_le_one (by simp)
    · exact zero_le_one
  | add _ _ x y => exact add_le_add x y

theorem ordinal : Ordinal := by
  intro h r k t V U p c hr hk ht cap ub _ a P u
  let b := mk a hk ht u
  have vp : 0 < V := zero_lt_one.trans_le (a.last ▸ le_mass a.pop (h-1) (h-1))
  have hU := (Q1.Cuts.cap_bound a.pop a.ord a.last vp a.pos).trans ub
  have den := b.denominator a.pop hr
  rw [show b.M = _ from M_eq a hk ht u, show b.L = _ from L_eq a hk ht u] at den
  refine ⟨vp, hU, den, ?_⟩
  have hv : 0 < (h:ℝ)/V := div_pos (by exact_mod_cast a.pos) vp
  by_cases gp : 0 < G P c k t h r U
  · obtain ⟨x, hx, le⟩ := b.guarantee a.pop a.ord a.last vp hr cap ub
    rw [show b.G r U = _ from G_eq a hk ht u U, mul_comm] at le
    exact ⟨x, hx, le, le.trans' (le_mul_of_one_le_right hv.le (by linarith))⟩
  · have hit := liftPop (a.pop.widen cap.le) a.ord a.pos vp
    rw [a.last, mul_one] at hit
    exact ⟨_, hit, mul_le_of_le_one_right hv.le (by linarith), le_rfl⟩

/-! ### From an arbitrary legal election. The widths depend on the winning scores below `h` only. -/

theorem S_congr {P Q : ℕ → ℝ} {n : ℕ} (e : ∀ s < n, P s = Q s) : S P n = S Q n :=
  sum_congr rfl fun s hs => e s (mem_range.mp hs)

theorem transfer {P Q : ℕ → ℝ} (u : Cuts P c k t h) (e : ∀ s < h, P s = Q s) :
    Cuts Q c k t h ∧ L P c k t h = L Q c k t h ∧ M P c k t h = M Q c k t h := by
  have top : ∀ i ≤ k, c i ≤ h := by
    have : ∀ d i, i + d = k → c i ≤ c k := by
      intro d
      induction d with
      | zero => intro i hi; rw [← hi, add_zero]
      | succ d ih => intro i hi; exact (u.2.1 i (by omega)).le.trans (ih (i+1) (by omega))
    intro i hi
    have := this (k-i) i (by omega)
    have := u.2.2.1
    omega
  have sc : ∀ i ≤ k, S P (c i) = S Q (c i) := fun i hi => S_congr fun s hs => e s (hs.trans_le (top i hi))
  have sh : S P h = S Q h := S_congr e
  have d : ∀ i ≤ k, D P c k t h i = D Q c k t h i := by
    intro i hi
    unfold D
    split
    · rename_i lt; rw [sc _ (show i+1 ≤ k by omega), sc _ hi]
    · rw [sc k le_rfl, sh]
  refine ⟨⟨u.1, u.2.1, u.2.2.1, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [← d i hi.le, ← d (i+1) (by omega)]; exact u.2.2.2 i hi
  · refine sum_congr rfl fun i hi => ?_
    have lt := mem_range.mp hi
    rw [sc _ (show i+1 ≤ k by omega), d i lt.le, d (i+1) (by omega)]
  · unfold M; rw [sh, d 0 (Nat.zero_le _)]

theorem guarantee.{u, v} : Guarantee.{u, v} := by
  intro I C _ _ E w h r hr leg cap pos N k t U c hN hk ht rm ub _ cu
  obtain ⟨V, p, pp, op, _, last, diag, _, _, all⟩ := Q1.conversion leg cap pos hN hr rm ub
  have len : 0 < h*N := Nat.mul_pos leg.length_pos hN
  have a : Normal (h*N) r V p := ⟨pp, op, len, last⟩
  obtain ⟨cu', le, me⟩ := transfer cu (Q := fun s => p s s) fun s hs => (diag s hs).symm
  obtain ⟨den, x, hx, lx⟩ := all (mk a hk ht cu')
  rw [show (mk a hk ht cu').M = _ from M_eq a hk ht cu', show (mk a hk ht cu').L = _ from L_eq a hk ht cu', ← le, ← me] at den
  have ge : (mk a hk ht cu').G r U = G (profile E w h N) c k t (h*N) r U := by
    rw [show (mk a hk ht cu').G r U = _ from G_eq a hk ht cu' U]; unfold G; rw [le, me]
  rw [ge, mul_comm] at lx
  refine ⟨den, ?_⟩
  by_cases gp : 0 < G (profile E w h N) c k t (h*N) r U
  · exact ⟨x, hx, lx, lx.trans' (le_mul_of_one_le_right pos.le (by linarith))⟩
  · exact ⟨_, transport leg (fun i hi => (cap i hi).trans rm.le), mul_le_of_le_one_right pos.le (by linarith), le_rfl⟩

theorem twoValid : TwoValid := by
  intro r hr
  refine ⟨one_le_cap hr, csSup_le ⟨1, one_att hr⟩ ?_⟩
  rintro x ⟨I, C, _, _, _, E, w, n, leg, _, rfl⟩
  exact (div_le_iff₀ leg.positive).mpr (uniform_two leg)

end QOne
