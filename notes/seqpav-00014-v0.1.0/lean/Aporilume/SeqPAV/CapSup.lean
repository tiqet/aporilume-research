import Aporilume.SeqPAV.CapLedger

open Finset Filter Topology
noncomputable section
namespace Aporilume.SeqPAV.Cap

variable {h r m : ℕ} {V : ℝ} {p : Mat}

theorem factor_bounds (hm : 2 ≤ m) : 0 < factor m ∧ factor m < 1 := by
  have h4 : (4:ℝ)^2 ≤ 4^m := pow_le_pow_right₀ (by norm_num) hm
  unfold factor
  constructor
  · rw [sub_pos, div_lt_iff₀ (by positivity : 0 < (4:ℝ)^m)]
    linarith
  · exact sub_lt_self _ (by positivity)

theorem weakenR (hr : 1 ≤ r) (hs : 4*(r:ℝ)*H r ≤ H (m-1)) : 4*(r:ℝ) ≤ H (m-1) :=
  (le_mul_of_one_le_right (by positivity) (harmonic_one hr)).trans hs

theorem cap_lt (hr : 1 ≤ r) (hs : 4*(r:ℝ) ≤ H (m-1)) : r < m := by
  have h4 : 4*r ≤ m-1 := by exact_mod_cast hs.trans (harmonic_le _)
  omega

theorem dyadic (n : ℕ) : (n : ℝ) / 2 ≤ H (2^n) := by
  induction n with
  | zero => norm_num [H]
  | succ n ih =>
    let k : ℕ := 2^n
    have hk : (0:ℝ) < k := by unfold k; positivity
    have lower : (1:ℝ) / 2 ≤ ∑ i ∈ range k, 1 / (1 + ((k+i:ℕ):ℝ)) := by
      calc
        (1:ℝ) / 2 = ∑ _i ∈ range k, 1 / (2 * (k:ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          apply one_div_le_one_div_of_le (by positivity)
          have := mem_range.mp hi
          exact_mod_cast (show 1+(k+i) ≤ 2*k by omega)
    rw [pow_succ, Nat.mul_two, H, sum_range_add, Nat.cast_succ]
    unfold H at ih
    unfold k at lower
    linarith

theorem eligible (r : ℕ) (_hr : 1 ≤ r) : ∃ m ≥ 2, 4*(r:ℝ)*H r ≤ H (m-1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (4*(r:ℝ)*H r))
  have : 0 < (2:ℕ)^n := by positivity
  refine ⟨2^n+1, by omega, ?_⟩
  rw [Nat.add_sub_cancel]
  exact le_trans (by linarith) (dyadic n)

theorem one_att (hr : 1 ≤ r) : Att r 1 := by
  let E : Election Unit Unit := ⟨fun _ => {()}, fun _ => 1, fun _ => by norm_num⟩
  let c : ℕ → Unit := fun _ => ()
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, E, c, 1, ?_, ?_, ?_⟩
  · refine ⟨by simp [mass, E], Nat.zero_lt_one, ?_, ?_⟩
    · intro t ht u hu; omega
    · intro _ _ x _; cases x; exact le_rfl
  · intro i _; simpa [hits,E,c] using hr
  · simp [ratio, mass, gain, score, denom, hits, E, c]

theorem att_bound {x : ℝ} (a : Att r x) : x ≤ 13/3 := by
  obtain ⟨I,C,fi,fc,dc,E,c,n,leg,_,rfl⟩ := a
  exact (div_le_iff₀ leg.positive).mpr (uniform leg)

theorem att_le {x : ℝ} (a : Att r x) : x ≤ Cr r := by
  exact le_csSup (show BddAbove {y | Att r y} from ⟨13/3, fun _ b => att_bound b⟩) a

theorem one_le_cap (hr : 1 ≤ r) : 1 ≤ Cr r := att_le (one_att hr)

theorem cap_mono (hr : 1 ≤ r) (le : r ≤ m) : Cr r ≤ Cr m := by
  apply csSup_le (show {x | Att r x}.Nonempty from ⟨1,one_att hr⟩)
  rintro _ ⟨I,C,fi,fc,dc,E,c,n,leg,cap,rfl⟩
  exact att_le ⟨I,C,fi,fc,dc,E,c,n,leg,fun i hi => (cap i hi).trans le,rfl⟩

theorem cap_le_star (hr : 1 ≤ r) : Cr r ≤ star := by
  have bound : BddAbove {x | ∃ n, Att n x} := by
    refine ⟨13/3, ?_⟩
    rintro x ⟨n, a⟩; exact att_bound a
  apply csSup_le (show {x | Att r x}.Nonempty from ⟨1,one_att hr⟩)
  intro x hx
  exact le_csSup bound (show x ∈ {y | ∃ n, Att n y} from ⟨r,hx⟩)

theorem from_conversion (hr : 1 ≤ r) (hm : 2 ≤ m)
    (conv : ∀ q : ℝ, Att r q → 0 < q → ∃ q', Att m q' ∧ q / factor m ≤ q') :
    Cr m ≤ star ∧ Cr r / factor m ≤ Cr m ∧ Cr r < Cr r / factor m ∧
      3 / ((4:ℝ)^m - 3) ≤ star - Cr r := by
  have fm := factor_bounds hm
  have h1 := one_le_cap hr
  have h2 := one_le_cap (show 1 ≤ m by omega)
  have upper := cap_le_star (show 1 ≤ m by omega)
  have key : Cr r / factor m ≤ Cr m := by
    apply (div_le_iff₀ fm.1).mpr
    apply csSup_le (show {x | Att r x}.Nonempty from ⟨1,one_att hr⟩)
    intro x hx
    by_cases pos : 0 < x
    · obtain ⟨y,a,le⟩ := conv x hx pos
      exact (div_le_iff₀ fm.1).mp (le.trans (att_le a))
    exact (le_of_not_gt pos).trans (mul_nonneg (by linarith) fm.1.le)
  have pp : 0 < Cr r := by linarith
  have strict : Cr r < Cr r / factor m := by
    rw [lt_div_iff₀ fm.1]
    exact mul_lt_of_lt_one_right pp fm.2
  refine ⟨upper,key,strict,?_⟩
  have pow : (4:ℝ)^2 ≤ 4^m := pow_le_pow_right₀ (by norm_num) hm
  have hp : 0 < (4:ℝ)^m-3 := by linarith
  calc
    3 / ((4:ℝ)^m - 3) ≤ Cr r * (3 / ((4:ℝ)^m - 3)) :=
      le_mul_of_one_le_left (by positivity) h1
    _ = Cr r / factor m - Cr r := by
      rw [eq_sub_iff_add_eq, eq_div_iff fm.1.ne']
      unfold factor
      field_simp
      ring
    _ ≤ _ := sub_le_sub (key.trans upper) le_rfl

/-- Convergence of the capped optima does not itself exclude a plateau. -/
theorem cap_limit : Tendsto Cr atTop (𝓝 star) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    have ne : {q | ∃ n, Att n q}.Nonempty := ⟨1,1,one_att le_rfl⟩
    obtain ⟨q,⟨n,aq⟩,xq⟩ := exists_lt_of_lt_csSup ne hx
    apply (eventually_ge_atTop (n+1)).mono
    intro j hj
    obtain ⟨I,C,fi,fc,dc,E,c,k,a,b,rfl⟩ := aq
    exact xq.trans_le (att_le (r := j) ⟨I,C,fi,fc,dc,E,c,k,a,
      fun i hi => (b i hi).trans (by omega),rfl⟩)
  · intro x hx
    exact (eventually_ge_atTop 1).mono fun _ hj => (cap_le_star hj).trans_lt hx

end Aporilume.SeqPAV.Cap
