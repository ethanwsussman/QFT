import YangMills.Assembly.HotPlaquettes
namespace YangMills.ReferenceCalibration
open MeasureTheory Finset YangMills.Construction.TorusFields

/-- A sitewise hull estimate and the one-plaquette curvature tail control the whole
reference torus. The only volume loss here is the number of sites. -/
theorem bad_reference_torus_measure
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Ω → TorusField n) (Y : Ω → Finset (TorusSite n)) (t H P : ℝ) (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hh : ∀ z, μ.real {u | z ∈ Y u} ≤ H)
    (hp : ∀ z i j, i < j → μ.real {u | t ^ 2 < curvature (W u) z i j ^ 2} ≤ P) :
    μ.real {u | Y u ≠ ∅ ∨ ∃ z i j, t < curvature (W u) z i j}
      ≤ (n : ℝ) ^ 4 * (H + 16 * P) := by
  classical
  let E (p : TorusPlaquette n) := {u | t < curvature (W u) p.1 p.2.1 p.2.2}
  -- Count all sixteen ordered pairs. Diagonal events are empty and opposite orders agree.
  have hface (p : TorusPlaquette n) : μ.real (E p) ≤ P := by
    rcases p with ⟨z,i,j⟩; change μ.real {u | t < curvature (W u) z i j} ≤ P
    rcases lt_trichotomy i j with h | rfl | h
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hp z i j h)
      exact fun u hu => pow_lt_pow_left₀ hu ht (by decide : (2 : ℕ) ≠ 0)
    · have hz (u) : curvature (W u) z i i = 0 := by simp [curvature, holonomy, mul_assoc]
      simpa [hz, ht.not_gt] using hP
    · refine (measureReal_mono (@fun u hu => ?_) (measure_ne_top _ _)).trans (hp z j i h)
      change t ^ 2 < curvature (W u) z j i ^ 2
      rw [_root_.YangMills.Construction.ResponseInTheExpansion.LocalChainSize.curvature_swap (W u) z i j]
      exact pow_lt_pow_left₀ hu ht (by decide)
  have cover : {u | Y u ≠ ∅ ∨ ∃ z i j, t < curvature (W u) z i j} ⊆ (⋃ z, {u | z ∈ Y u}) ∪ ⋃ p, E p := by
    rintro u (h | ⟨z,i,j,h⟩)
    · obtain ⟨z,hz⟩ := Finset.ne_empty_iff_nonempty.1 h; exact Or.inl (Set.mem_iUnion.2 ⟨z,hz⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(z,i,j),h⟩)
  calc μ.real _ ≤ μ.real ((⋃ z, {u | z ∈ Y u}) ∪ ⋃ p, E p) := measureReal_mono cover
    _ ≤ μ.real (⋃ z, {u | z ∈ Y u}) + μ.real (⋃ p, E p) := measureReal_union_le _ _
    _ ≤ (∑ z, μ.real {u | z ∈ Y u}) + ∑ p, μ.real (E p) :=
      add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ (∑ _ : TorusSite n, H) + ∑ _ : TorusPlaquette n, P :=
      add_le_add (sum_le_sum fun z _ => hh z) (sum_le_sum fun p _ => hface p)
    _ = (n : ℝ) ^ 4 * (H + 16 * P) := by simp [TorusPlaquette, TorusSite, Fintype.card_prod, Fintype.card_pi]; ring

open Filter
/-- At a stopping torus of side ell*q, the union of the exceptional events
for all sites and plaquettes has probability at most exp(-q). This needs
only the lower bound on x, since log x + 1 ≤ 2√x. -/
theorem eventually_small_reference_torus_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ell C : ℝ) :
    ∀ᶠ q : ℝ in atTop, ∀ x : ℝ, q ^ 92 ≤ x → (ell * q) ^ 4 * (Real.exp (-(a * x)) +
        16 * Real.exp (C * (Real.log x + 1) * (ell * q) ^ 4 - b * (x / q ^ 32))) ≤ Real.exp (-q) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_id.const_mul_atTop ha).eventually_ge_atTop 2,
    (tendsto_id.const_mul_atTop hb).eventually_ge_atTop (2 * |C| * ell ^ 4 + 2),
    eventually_ge_atTop (17 * ell ^ 4 * (Nat.factorial 5 : ℝ))] with q hq hqa hqb hsize
  intro x hlow; simp only [id] at hqa hqb
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hx : 1 ≤ x := (one_le_pow₀ hq).trans hlow
  have hs : q ^ 37 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hq (by decide : 37 * 2 ≤ 92)).trans hlow)
  have hu : q ≤ Real.sqrt x * q ^ 4 :=
    (le_self_pow₀ hq (by decide : 37 ≠ 0)).trans (hs.trans (le_mul_of_one_le_right
      (Real.sqrt_nonneg _) (one_le_pow₀ hq)))
  have hlog : Real.log x + 1 ≤ 2 * Real.sqrt x := by
    linarith [Real.log_sqrt (zero_le_one.trans hx), Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < x))]
  have h1 : Real.exp (-(a * x)) ≤ Real.exp (-(2*q)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right hqa hqpos.le).trans (by
      rw [mul_assoc, ← sq]; gcongr; exact (pow_le_pow_right₀ hq (by decide : 2 ≤ 92)).trans hlow)
  have h2 : Real.exp (C * (Real.log x + 1) * (ell * q) ^ 4 - b * (x / q ^ 32)) ≤ Real.exp (-(2*q)) := by
    rw [Real.exp_le_exp, ← neg_le_neg_iff, neg_neg, neg_sub, le_sub_iff_add_le']
    calc
      _ ≤ |C| * (2 * Real.sqrt x) * (ell * q) ^ 4 + 2 * (Real.sqrt x * q ^ 4) := by
        have := Real.log_nonneg hx
        gcongr; exact le_abs_self _
      _ = (2 * |C| * ell ^ 4 + 2) * (Real.sqrt x * q ^ 4) := by ring
      _ ≤ (b*q) * (Real.sqrt x * q ^ 4) := by gcongr
      _ = b * ((Real.sqrt x * q ^ 37) / q ^ 32) := by field_simp
      _ ≤ _ := by
        have h := (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)).trans_eq
          (Real.mul_self_sqrt (zero_le_one.trans hx))
        gcongr
  have hvol : 17 * (ell * q) ^ 4 ≤ Real.exp q := by
    apply le_trans _ (Real.pow_div_factorial_le_exp q hqpos.le 5)
    apply (le_div_iff₀ (by positivity)).2; nlinarith [mul_le_mul_of_nonneg_right hsize (pow_nonneg hqpos.le 4)]
  calc _ ≤ (ell * q) ^ 4 * (Real.exp (-(2*q)) + 16 * Real.exp (-(2*q))) := by gcongr
    _ = (17 * (ell * q) ^ 4) * Real.exp (-(2*q)) := by ring
    _ ≤ Real.exp q * Real.exp (-(2*q)) := by gcongr
    _ = Real.exp (-q) := by rw [← Real.exp_add]; congr 1; ring

end YangMills.ReferenceCalibration

open MeasureTheory Filter YangMills.Construction.FreeEnergies YangMills.Construction
open WeightedResponses TorusLumps TorusFields ResponseInTheExpansion RenormalizationStepParameters

namespace YangMills.ReferenceCalibration
theorem eventually_range_fits_reference_torus (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ q : ℝ in atTop, ∀ x : ℝ, q^92 ≤ x → x ≤ A*q^92 → D * (clusterRange x : ℝ) ≤ q := by
  -- Raising to the hundredth power leaves eight powers of q to absorb the constants.
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop ((D * 2) ^ 100 * A)] with q hq hC
  intro x hlo hhi; have hq1 := hA.trans hq; have hx : 1 ≤ x := (one_le_pow₀ hq1).trans hlo
  have hr : (clusterRange x : ℝ)^100 ≤ 2^100 * x := by
    simpa only [Nat.cast_ofNat, div_self (by norm_num : (100 : ℝ) ≠ 0), Real.rpow_one] using clusterRange_pow_le hx 100
  apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hq1) (by decide : (100 : ℕ) ≠ 0)).mp
  rw [mul_pow, show q ^ 100 = q ^ 8 * q ^ 92 by rw [← pow_add]]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_; rw [← mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans ?_; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC.trans (le_self_pow₀ hq1 (by decide : 8 ≠ 0))) (by positivity)

theorem reference_family_of_admissible {P : ParameterAssignment → ℝ → Prop}
    (h : WeightedResponses.HoldsAtAdmissibleParameters P) : HoldsOnParameterFamilies P := fun a ha => by
  obtain ⟨L,r,hr,H⟩ := h a ha; exact ⟨L,r,0,hr,fun l hl hz T ht hs had _ _ hr' _ => H l hl hz T ht hs had hr'⟩

/-- All size requirements for reading the fixed pair at its stopping scale.
Here `q` is the number of blocked lattice steps in one physical unit and is
also the radius used for the local axial gauge. -/
theorem stopping_torus_geometry (p : StepParameters) {A ell : ℝ} (hA : 1 ≤ A) (hell : 8 ≤ ell) (hσ : 0 < p.threshold) :
    ∀ᶠ q : ℕ in atTop, ∀ (n : ℕ) (x : ℝ), (n:ℝ) = ell*q → 2*p.side ∣ n → (q:ℝ)^92 ≤ x → x ≤ A*(q:ℝ)^92 →
      let d := (6/5:ℝ)*q; let t := ((q:ℝ)^16)⁻¹
      IsBlockTorusSide p n ∧ 1 ≤ (clusterRange x:ℝ) ∧ (clusterRange x:ℝ)/64 ≤ q ∧
      1 ≤ q ∧ 4*q+4 ≤ n ∧ t < p.threshold ∧ 6*((q:ℝ)+1)*t ≤ p.threshold / 16 ∧
      ((4 * (n : ℝ) ^ 4) * (6 * ((q : ℝ) + 1) * t)) ^ 2 ≤ t ∧ 2 * (p.side:ℝ) * 2^7 * (clusterRange x:ℝ) ≤ n ∧
      2^12*(p.side:ℝ)*(clusterRange x:ℝ) ≤ d := by
  have hscale := eventually_range_fits_reference_torus A (2^12*(p.side:ℝ)+1) hA (by positivity)
  let r := p.threshold / 16
  have hr0 : 0 < r := by positivity
  have hreal : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hreal.eventually hscale,
    eventually_ge_atTop (12:ℕ), eventually_ge_atTop (p.side*p.n₀),
    hreal.eventually (eventually_ge_atTop (12 / r)),
    hreal.eventually (eventually_ge_atTop ((48 * ell ^ 4) ^ 2))] with q hr h12 hmin hσq hmassq
  intro n x hn hdiv hlo hhi d t; have hq : (12:ℝ) ≤ q := by exact_mod_cast h12
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hnq : (q : ℝ) ≤ n := by
    rw [hn]; exact le_mul_of_one_le_left hq0.le (by linarith only [hell])
  have hqn : q ≤ n := by exact_mod_cast hnq
  have hrad := hr x hlo hhi
  have hx : 0 < x := by
    generalize (92 : ℕ) = k at hlo; exact (pow_pos hq0 k).trans_le hlo
  have hrc1 : 1 ≤ clusterRange x := clusterRange_pos_of_pos hx
  have hpow : (q:ℝ)^2 ≤ (q:ℝ)^16 := pow_le_pow_right₀ hq1 (by decide)
  have h0 : 0 ≤ (p.side:ℝ)*(clusterRange x:ℝ) := by positivity
  have ht : 6 * ((q : ℝ) + 1) * t ≤ p.threshold / 16 := by
    change 6 * ((q : ℝ) + 1) * ((q : ℝ) ^ 16)⁻¹ ≤ r; rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 16)]
    nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hr0).mp hσq) hq0.le,
      mul_le_mul_of_nonneg_left hpow hr0.le, hq1]
  refine ⟨⟨dvd_trans (dvd_mul_left _ _) hdiv, hmin.trans hqn⟩, by exact_mod_cast hrc1,
    ?_, by omega, ?_, ?_, ht, ?_, by linarith, ?_⟩
  · linarith
  · exact_mod_cast (show 4*(q:ℝ)+4 ≤ n by rw [hn]; nlinarith only [hell, hq1])
  · nlinarith only [ht, hσ, show 0 ≤ (q : ℝ) * t by positivity, show 0 ≤ t by positivity]
  · have hC : (48 * ell ^ 4) ^ 2 ≤ (q : ℝ) ^ 6 := hmassq.trans (le_self_pow₀ hq1 (by decide : 6 ≠ 0))
    have hδ : 6 * ((q : ℝ) + 1) * t ≤ 12 * (q : ℝ) * t := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [hn]
    calc
      _ ≤ (4 * (ell * (q : ℝ)) ^ 4 * (12 * (q : ℝ) * t)) ^ 2 := by gcongr
      _ = (48 * ell ^ 4) ^ 2 * (q : ℝ) ^ 10 * t ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 6 * (q : ℝ) ^ 10 * t ^ 2 := by gcongr
      _ = t := by dsimp [t]; field_simp [ne_of_gt hq0]
  · dsimp [d]; linarith

end YangMills.ReferenceCalibration
