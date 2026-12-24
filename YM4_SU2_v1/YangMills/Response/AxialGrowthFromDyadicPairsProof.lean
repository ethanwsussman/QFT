import YangMills.Continuum.Spectrum.ReflectedUpperFromDyadicLimitsProof
import YangMills.Response.Schwinger.IsometriesAndTupleOperations
open MeasureTheory Set
namespace YangMills.Construction.EuclideanFunctionals
abbrev PositiveRealTest (f : R4 → ℝ) : Prop := SeparatedTuples.IsC1c f ∧ tsupport f ⊆ upperHalf
theorem reflectedPositiveSingletonPair_mem_sepPairs {f : R4 → ℝ} (hf : PositiveRealTest f) :
    [timeFlip.actFn f, f] ∈ PairFunctions.sepPairs := by
  have h := MotionProofs.actFn_mem_C1c timeFlip ((Moments.mem_C1c_iff_contDiff f).mpr hf.1)
  refine (PairFunctions.mem_sepPairs_iff _ _).mpr ⟨(Moments.mem_C1c_iff_contDiff _).mp h, hf.1, ?_⟩
  rw [← Moments.supp_eq_tsupport, MotionProofs.supp_actFn, Moments.supp_eq_tsupport]
  refine disjoint_left.mpr ?_; rintro _ ⟨x,hx,rfl⟩ hy
  have h₂ : 0 < timeFlip x 3 := hf.2 hy; rw [MotionProofs.timeFlip_apply_three] at h₂
  exact (neg_neg_of_pos (hf.2 hx)).not_gt h₂
theorem exists_axial_mollifier {r : ℝ} (hr : 0 < r) :
    ∃ f : R4 → ℝ, PositiveRealTest f ∧ tsupport f ⊆ Metric.ball 0 r ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 := by
  let x : R4 := (r / 2) • timeVec
  have hU : IsOpen upperHalf := isOpen_lt continuous_const (continuous_apply 3)
  have hx : x ∈ upperHalf := by change 0 < x 3; simp [x, PeriodicLattice.coordVec, hr]
  have hxB : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]; change ‖(r / 2) • timeVec‖ < r
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h : ‖timeVec‖ = 1 := by change ‖(Pi.single (3 : Fin 4) 1 : R4)‖ = 1; rw [Pi.norm_single, norm_one]
    rw [h, mul_one]; linarith
  obtain ⟨f, hs, hc, hsub, hnn, hint⟩ :=
    exists_normalized_bump_in_nhds volume ((hU.inter Metric.isOpen_ball).mem_nhds ⟨hx, hxB⟩)
  exact ⟨f, ⟨⟨hs.of_le (by exact_mod_cast le_top), hc⟩, hsub.trans inter_subset_left⟩,
    hsub.trans inter_subset_right, hnn, hint⟩

theorem PositiveRealTest.comp_pos_smul {f : R4 → ℝ} (hf : PositiveRealTest f)
    {a : ℝ} (ha : 0 < a) : PositiveRealTest (fun x => f (a • x)) := by
  let e : R4 ≃ₜ R4 := Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit
  have he (x : R4) : e x = a • x := by simp [e]
  have ht : tsupport (fun x => f (a • x)) = e ⁻¹' tsupport f := by
    rw [show (fun x => f (a • x)) = f ∘ e from funext fun x => by simp [he, Function.comp_apply]]
    exact tsupport_comp_eq_preimage f e
  refine ⟨⟨hf.1.1.comp (by fun_prop), ?_⟩, ?_⟩
  · change IsCompact (tsupport (fun x => f (a • x)))
    rw [ht]; exact e.isCompact_preimage.2 hf.1.2
  · intro x hx; rw [ht] at hx; have h := hf.2 hx
    change 0 < e x 3 at h; rw [he] at h; exact (mul_pos_iff_of_pos_left ha).1 h

theorem exists_dyadic_axial_test : ∃ f : R4 → ℝ, PositiveRealTest f ∧
      PairFunctions.IsDyadicAxialFamily (fun n x => f ((2 : ℝ) ^ n • x)) := by
  obtain ⟨f, hf, hs, hn, hm⟩ := exists_axial_mollifier one_pos; refine ⟨f, hf, fun n => ?_⟩
  let a := (2 : ℝ) ^ n; have ha : 0 < a := by positivity
  refine ⟨PositiveRealTest.comp_pos_smul hf ha, fun x => hn _, @fun x hx j => ?_, ?_⟩
  · have hy := hs (subset_tsupport f hx)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le] at hy
    rw [← one_div]; exact (norm_le_pi_norm x j).trans ((le_div_iff₀ ha).2 (mul_comm a ‖x‖ ▸ hy.le))
  · change ∫ x : R4, f (a • x) = a⁻¹ ^ (4 : ℕ)
    rw [Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le), hm]; simp [inv_pow]

end YangMills.Construction.EuclideanFunctionals
