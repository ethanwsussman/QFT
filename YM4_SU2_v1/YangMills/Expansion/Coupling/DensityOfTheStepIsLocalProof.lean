import YangMills.Response.Coupling.DensityOfTheStepAtParametersProof
import YangMills.Response.Coupling.BlockMaps
import YangMills.Response.Bounds.OneNumberOfOneTotalProof
import YangMills.Expansion.Bounds.TheDensityOfTheStepHasItsLowOrders

namespace YangMills.Construction.RunningCouplingSlope
section Resolvent
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem posDef_resolvent_segment {H : Matrix ι ι ℝ} (hH : H.PosDef) {lam : ℝ}
    (hl : 0 < lam) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (τ • H + (1 - τ) • lam • (1 : Matrix ι ι ℝ)).PosDef := by
  have hI : (lam • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hl
  rcases eq_or_lt_of_le hτ.1 with h | h
  · subst τ; simpa using hI
  · exact (hH.smul h).add_posSemidef (hI.posSemidef.smul (sub_nonneg.mpr hτ.2))
private theorem continuousOn_entry_mul_resolvent {H : Matrix ι ι ℝ} (hH : H.PosDef) {lam : ℝ} (hl : 0 < lam)
    (A : Matrix ι ι ℝ) (i j : ι) :
    ContinuousOn (fun τ : ℝ => (A * (τ • H + (1 - τ) • lam • (1 : Matrix ι ι ℝ))⁻¹) i j) (Set.Icc 0 1) := by
  have hM : Continuous fun τ : ℝ => τ • H + (1 - τ) • lam • (1 : Matrix ι ι ℝ) := by fun_prop
  have hinv : ContinuousOn (fun τ : ℝ => (τ • H + (1 - τ) • lam • (1 : Matrix ι ι ℝ))⁻¹) (Set.Icc 0 1) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.smul (ContinuousOn.inv₀ hM.matrix_det.continuousOn fun τ hτ => (posDef_resolvent_segment hH hl hτ).det_pos.ne') ?_
    exact hM.matrix_adjugate.continuousOn
  suffices hc : Continuous fun X : Matrix ι ι ℝ => (A * X) i j from hc.comp_continuousOn hinv
  · exact Continuous.matrix_elem (continuous_const.matrix_mul continuous_id) i j
private theorem integral_trace_resolvent {H : Matrix ι ι ℝ} (hH : H.PosDef) {lam : ℝ} (hl : 0 < lam) :
    ∫ τ in (0 : ℝ)..1, Matrix.trace ((H - lam • (1 : Matrix ι ι ℝ)) * (τ • H + (1 - τ) • lam • (1 : Matrix ι ι ℝ))⁻¹) =
      Real.log H.det - Fintype.card ι * Real.log lam := by
  let M := fun t : ℝ => t • H + (1 - t) • lam • (1 : Matrix ι ι ℝ)
  let D := H - lam • (1 : Matrix ι ι ℝ)
  have hder (t) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt (fun s => Real.log (M s).det) (D * (M t)⁻¹).trace t := by
    rw [Set.uIcc_of_le zero_le_one] at ht; have hp : 0 < (M t).det := (posDef_resolvent_segment hH hl ht).det_pos
    have hd (i j : ι) : HasDerivAt (fun s => M s i j) (D i j) t := by
      have he := ((hasDerivAt_id' t).mul_const (H i j)).add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const ((lam • (1 : Matrix ι ι ℝ)) i j))
      simpa [M, D, Pi.add_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, sub_eq_add_neg] using he
    have hlog := (Matrices.Determinant.hasDerivAt_det_jacobi hd (isUnit_iff_ne_zero.mpr hp.ne')).log hp.ne'
    apply hlog.congr_deriv; rw [Matrix.trace_mul_comm D (M t)⁻¹]; field_simp [hp.ne']
  have hc : ContinuousOn (fun t => (D * (M t)⁻¹).trace) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; change ContinuousOn (fun t => ∑ i, (D * (M t)⁻¹) i i) _
    exact continuousOn_finsetSum _ fun i _ => continuousOn_entry_mul_resolvent hH hl D i i
  change (∫ t in (0 : ℝ)..1, (D * (M t)⁻¹).trace) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable]
  simp [M, Matrix.det_smul, Real.log_pow]
end Resolvent
variable {L t n : ℕ} [NeZero n] in
private theorem mem_finiteCells_torusFrame (Y : (TorusFields.torusFrame L t n).Cell) :
    Y ∈ ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n) :=
  TopLevelSites.mem_finiteCells (fun _ => Nat.pos_of_ne_zero (NeZero.ne n)) Y
section Density
variable {F : BlockAverages.BlockFrame}
private theorem sum_stepDensity_eq_logAmplitude {a ρ lam : ℝ} (hl : 0 < lam)
    (hmem : ∀ Y : F.Cell, Y ∈ ColdStepAtMirrorFrames.finiteCells F) (V : F.GaugeField F.top)
    (hH : (ReferenceDensity.chartedHessian a ρ V 0).PosDef) : ∑ Y ∈ ColdStepAtMirrorFrames.finiteCells F,
    ReferenceDensity.stepDensity a ρ lam Y V = SlopeCoefficient.stepLogAmplitude a ρ V +
    1 / 2 * (Fintype.card (ReferenceDensity.ChartCoord F) * Real.log lam) := by
  have byCell {ι : Type} {S : Finset ι} (cell : ι → F.Cell) (w : ι → ℝ) :
      (∑ Y ∈ ColdStepAtMirrorFrames.finiteCells F, ∑ i ∈ S, if cell i = Y then w i else 0) = ∑ i ∈ S, w i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, if_pos (hmem _)]
  have hshare (Y : F.Cell) : IntervalIntegrable (fun τ => ReferenceDensity.hessianCellShare a ρ lam Y V τ)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one; unfold ReferenceDensity.hessianCellShare
    refine continuousOn_finsetSum _ fun i _ => ?_; split_ifs
    · exact continuousOn_entry_mul_resolvent hH hl _ i i
    · exact continuousOn_const
  have h1 : ∑ Y ∈ ColdStepAtMirrorFrames.finiteCells F, ∫ τ in (0 : ℝ)..1,
    ReferenceDensity.hessianCellShare a ρ lam Y V τ = Real.log (ReferenceDensity.chartedHessian a ρ V 0).det -
    Fintype.card (ReferenceDensity.ChartCoord F) * Real.log lam := by
    rw [← intervalIntegral.integral_finsetSum fun Y _ => hshare Y, ← integral_trace_resolvent hH hl]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    show ∑ Y ∈ ColdStepAtMirrorFrames.finiteCells F, ReferenceDensity.hessianCellShare a ρ lam Y V τ = _
    unfold ReferenceDensity.hessianCellShare
    simp only [byCell (fun i : ReferenceDensity.ChartCoord F => BlockAverages.enclosingCell i.1.1.1),
      Matrix.trace, Matrix.diag_apply]
  unfold ReferenceDensity.stepDensity SlopeCoefficient.stepLogAmplitude
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  simp only [Finset.sum_filter]
  rw [byCell (fun c : F.Site F.top × Fin 4 => c.1),
    byCell (fun b : ColdStepAtMirrorFrames.FrameChordBond F => BlockAverages.enclosingCell b.1.1)]
  ring
end Density
theorem stepTotalEqDensitySum_of_stepHessianPosDef (hP : stepHessianPosDefStatement) : StepTotalEqDensitySum := by
  intro T hT t n _ hn; have hp := hP T hT t n hn; have hV₀ := hp.self_of_nhds
  filter_upwards [hp] with V hV
  have hl : 0 < T.lam := hT.chain.2.2.1
  have h1 := sum_stepDensity_eq_logAmplitude (F := TorusFields.torusFrame T.side t n) hl mem_finiteCells_torusFrame _ hV
  have h2 := sum_stepDensity_eq_logAmplitude (F := TorusFields.torusFrame T.side t n) hl mem_finiteCells_torusFrame _
    hV₀
  rw [TorusChain.sum_finiteCells_eq_sum_sites] at h1 h2
  unfold centeredDensityTotal; rw [dif_neg (NeZero.ne n)]
  simp only [TorusLumps.centered, Finset.sum_sub_distrib]; refine (congrArg₂ (· - ·) h1 h2).trans ?_
  simp only [SlopeCoefficient.stepGaugeTotal, add_sub_add_right_eq_sub]
end YangMills.Construction.RunningCouplingSlope
namespace YangMills.Construction.RunningCouplingSlope.StepDensityIsLocal
set_option linter.style.haveILetI false
open scoped Topology Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
open YangMills.Construction.TorusLumps Filter
variable {n : ℕ}
theorem eventually_isCold_nhds_trivial [NeZero n] {s : ℝ} (hs : 0 < s) : ∀ᶠ W in 𝓝 (trivialField n), IsCold s W := by
  simp only [TorusFields.IsCold, eventually_all]
  exact fun x μ ν hμ => ((continuous_curvature x μ ν).tendsto (trivialField n)).eventually
    (gt_mem_nhds (SharedProofs.trivialField_isCold hs n x μ ν hμ))
theorem _root_.YangMills.Construction.AbelianSecondOrder.exists_eq_smul_unit (X : imaginaryQuaternions) :
    ∃ (a : ℝ) (U : imaginaryQuaternions), ‖U‖ = 1 ∧ X = a • U ∧ |a| = ‖X‖ := by
  obtain ⟨U, hU, hX⟩ := UnitSphereBounds.exists_unit_smul_of_unit quaternionI FamilyNorms.norm_quaternionI X
  exact ⟨‖X‖, U, hU, hX, abs_of_nonneg (norm_nonneg X)⟩
theorem _root_.YangMills.SharedProofs.bondOffsetInBox_of_offsetNorm (c : LatticeBond) {m : ℕ} (hm : offsetNorm c.1 + 1 ≤ m) :
    BondOffsetInBox m c := by
  have hi (i) : (c.1 i).natAbs ≤ offsetNorm c.1 := Finset.le_sup (f := fun i => (c.1 i).natAbs) (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hi i
    rw [abs_le]; omega
  · have := hi i
    have h1 : |(Pi.single c.2 (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 :=
      _root_.YangMills.Construction.LumpContours.BlockLevels.abs_single_le_one c.2 i
    rw [abs_le] at h1 ⊢; simp only [Pi.add_apply]; omega
theorem bondFrom_zero_pair (N : ℕ) (c c' : LatticeBond) :
    (fun l => bondFrom (0 : TorusSite N) ((![c, c'] : Fin 2 → LatticeBond) l)) =
      ![bondFrom 0 c, bondFrom 0 c'] := funext fun l => by
  fin_cases l <;> rfl
theorem tendsto_mul_exp_neg {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun m : ℕ => C * Real.exp (-(c * m))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, pow_zero, mul_one] using
    (ExponentialPowerBounds.tendsto_shifted_pow_mul_exp_neg 0 C 0 hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
def PairComparisonAtTrivial (ℓ : StepParameters) (h : LocalDensity) (e : ℕ → ℝ) : Prop :=
  ∀ (n n' : ℕ) [NeZero n] [NeZero n'], ℓ.n₀ ≤ n → ℓ.n₀ ≤ n' → ∀ m : ℕ, 2 * m + 2 < n → 2 * m + 2 < n' →
    ∀ (c c' : LatticeBond) (X X' : imaginaryQuaternions), BondOffsetInBox m c → BondOffsetInBox m c' →
    ‖X‖ = 1 → ‖X'‖ = 1 → |mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X'] -
      mixedDeriv (h n' 0) (trivialField n') ![bondFrom 0 c, bondFrom 0 c'] ![X, X']| ≤ e m
variable {ℓ : StepParameters} {h : LocalDensity}
theorem pairComparison_of_localComparison (hσ : 0 < ℓ.threshold) {e : ℕ → ℝ}
    (hc : LocalComparison ℓ h e) : PairComparisonAtTrivial ℓ h e := by
  intro n n' _ _ hn hn' m h1 h2 c c' X X' hb hb' hX hX'
  have := hc n n' hn hn' 0 0 (trivialField n) (trivialField n') m h1 h2 (SharedProofs.trivialField_isCold hσ n)
    (SharedProofs.trivialField_isCold hσ n') (fun _ _ => rfl) 2 ![c, c'] ![X, X'] le_rfl
    (by intro l; fin_cases l; exacts [hb, hb']) (ClusterExpansionOfAStep.areUnitVectors_pair hX hX')
  rwa [bondFrom_zero_pair, bondFrom_zero_pair] at this
theorem cauchy_of_pairComparison (n₀ : ℕ) (c c' : LatticeBond) {f : ℕ → ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (cmp : ∀ (n n' : ℕ) [NeZero n] [NeZero n'], n₀ ≤ n → n₀ ≤ n' → ∀ m, 2 * m + 2 < n → 2 * m + 2 < n' →
      BondOffsetInBox m c → BondOffsetInBox m c' → |f n - f n'| ≤ e m) : CauchySeq f := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨m, hm, hsmall⟩ := ((eventually_ge_atTop (offsetNorm c.1 + offsetNorm c'.1 + 1)).and
    (he.eventually (gt_mem_nhds hε))).exists
  refine ⟨n₀ + 2 * m + 3, fun n hn n' hn' => ?_⟩; haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero n' := ⟨by omega⟩; rw [Real.dist_eq]
  exact (cmp n n' (by omega) (by omega) m (by omega) (by omega)
    (SharedProofs.bondOffsetInBox_of_offsetNorm c (by omega))
    (SharedProofs.bondOffsetInBox_of_offsetNorm c' (by omega))).trans_lt hsmall
theorem hasLimitSecondDeriv_of_pairComparison
    {e : ℕ → ℝ} (he : Filter.Tendsto e Filter.atTop (𝓝 0)) (H2 : PairComparisonAtTrivial ℓ h e) :
    HasLimitSecondDeriv h := fun c c' X X' => by
  obtain ⟨a, X₀, hX₀, rfl, -⟩ := AbelianSecondOrder.exists_eq_smul_unit X
  obtain ⟨a', X₀', hX₀', rfl, -⟩ := AbelianSecondOrder.exists_eq_smul_unit X'
  have hC : CauchySeq fun n : ℕ =>
      mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X₀, X₀'] :=
    cauchy_of_pairComparison ℓ.n₀ c c' he fun n n' _ _ hn hn' m hm hm' hc hc' =>
      H2 n n' hn hn' m hm hm' c c' X₀ X₀' hc hc' hX₀ hX₀'
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC; refine ⟨a * a' * v, (hv.const_mul (a * a')).congr' ?_⟩
  filter_upwards with n
  exact (TorusFields.mixedDeriv_scale_pair _ _ _ _ _ _ _).symm
theorem isLocalGaugeDensity_of_low_orders {c C : ℝ} {ℓ : StepParameters} {h : LocalDensity}
    (hn₀ : 1 ≤ ℓ.n₀) (hs : 0 < ℓ.threshold) (hc : 0 < c)
    (ha : IsAdmissibleDensity ℓ h) (hd : FlatDecay ℓ h fun m => C * Real.exp (-(c * m)))
    (hlim : HasLimitSecondDeriv h) : IsLocalGaugeDensity h where
  contDiffAt := by
    filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn y k b X
    haveI : NeZero n := ⟨by omega⟩
    exact (ha.smooth n hn y (trivialField n) (SharedProofs.trivialField_isCold hs n) k b X).of_le (by norm_num)
  gauge_invariant := by
    filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn y g
    haveI : NeZero n := ⟨by omega⟩
    have h1 : Tendsto (fun p : (TorusSite n → UnitQuaternion) × TorusField n => p.2)
      (𝓝 ((fun _ => g), trivialField n)) (𝓝 (trivialField n)) := continuous_snd.tendsto _
    filter_upwards [h1.eventually (eventually_isCold_nhds_trivial hs)] with p hp using ha.gauge n hn y p.1 p.2 hp
  translation_invariant := by
    filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn y u
    haveI : NeZero n := ⟨by omega⟩
    filter_upwards [eventually_isCold_nhds_trivial hs] with V hV using ha.translation n hn y u V hV
  kernel_decay := ⟨C, c, hc, by
    filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn b b' X X' hX hX'
    haveI : NeZero n := ⟨by omega⟩
    exact hd n hn ![b, b'] ![X, X'] (ClusterExpansionOfAStep.areUnitVectors_pair hX hX')⟩
  tendsto := hlim
end YangMills.Construction.RunningCouplingSlope.StepDensityIsLocal

namespace YangMills.Construction.RunningCouplingSlope
open RenormalizationStepParameters

open scoped Topology in
theorem stepDensity_isLocal_with_total_at_large_sides (hOrders : TorusLumps.stepDensityLowOrderStatement)
    (hCold : ColdStepAtMirrorFrames.AdmissibleParametersExist) (hCut : ColdStepAtMirrorFrames.ExistsCutoff)
    (hEq : StepTotalEqDensitySum) :
    ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ T : ParameterAssignment, T.Admissible → T.coupling = a → L₀ ≤ T.side →
      StepDensityIsLocal.At T := fun a ha => by
  obtain ⟨L₀, H⟩ := hOrders a ha; refine ⟨L₀, fun T hT hTa hL => ?_⟩
  subst a
  obtain ⟨c, -, -, hlam, hρ, -, -, -, hc⟩ :=
    hCold T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N hT.a_ge hT.L_odd hT.chain
  obtain ⟨Ct, H⟩ := H T.side hT.L_odd hL c hc; obtain ⟨κ, hκ, H⟩ := H Ct le_rfl
  obtain ⟨e, he, H⟩ := H κ hκ le_rfl; let η := min 1 e
  have hη : 0 < η := lt_min one_pos he; obtain ⟨j, H⟩ := H η hη (min_le_left _ _) (min_le_right _ _)
  obtain ⟨σ, hσ, H⟩ := H j le_rfl; obtain ⟨p, hp⟩ := hCut (σ / 64) (by positivity)
  obtain ⟨Cs, H⟩ := H σ hσ le_rfl p hp
  obtain ⟨N, H⟩ := H Cs le_rfl 1 le_rfl; let n₀ := max 4096 N
  have hn : 4096 ≤ n₀ := le_max_left _ _
  obtain ⟨CE, H⟩ := H n₀ (le_max_right _ _); obtain ⟨g, H⟩ := H CE le_rfl
  let S : ColdStepAtMirrorFrames.StepParameters := ⟨T.coupling, T.side, c, Ct, κ, η, j, σ, p, Cs, 1, n₀, CE, g⟩
  let ℓ : TorusLumps.StepParameters := { T.stepParameters T.floorMin with
    threshold := σ, rt := κ, n₀ := n₀, E := 1, E₃ := 1 / η }
  have hS : S.IsOrdered := ⟨hT.a_ge, hT.L_odd, hc, hκ, hη, min_le_left _ _, hσ, hp, le_rfl⟩
  have hf := hT.fits T.floorMin le_rfl; have hcomp : S.Compatible ℓ := ⟨rfl, rfl, rfl⟩
  have hℓ : ℓ.Admissible := ⟨hf.a_ge, hf.L_odd, hf.L_ge, hσ, hf.κ_pos, hf.κ_le, hf.κ₁_pos, hκ, hf.n₁_pos,
      one_pos, le_rfl, hf.depth_lt, div_pos one_pos hη, hf.B_pos, hf.Cder_ge, hn, hf.y₁_ge, hf.range_ge⟩
  have hlocal (t) : IsLocalGaugeDensity (S.stepDensity t) := by
    obtain ⟨ha, hd, hcmp⟩ := H g le_rfl hS (show 1 ≤ n₀ by omega) ℓ hcomp hℓ t
    exact StepDensityIsLocal.isLocalGaugeDensity_of_low_orders (ℓ := ℓ) (c := κ / 2 ^ 6) (show 1 ≤ n₀ by omega)
      hσ (div_pos hκ (by norm_num)) ha hd
      (StepDensityIsLocal.hasLimitSecondDeriv_of_pairComparison
        (StepDensityIsLocal.tendsto_mul_exp_neg (show 0 < κ / 2 ^ 9 from div_pos hκ (by norm_num)) Cs)
        (StepDensityIsLocal.pairComparison_of_localComparison (ℓ := ℓ) hσ hcmp))
  intro t; constructor
  · change S.ρA = T.ρA at hρ; change S.lam = T.lam at hlam
    simpa only [ColdStepAtMirrorFrames.StepParameters.stepDensity, hρ, hlam] using hlocal t
  filter_upwards [Filter.eventually_ge_atTop (2 * T.side)] with n hn
  have := hT.L_ge
  haveI : NeZero n := ⟨by omega⟩; exact hEq T hT t n hn
end YangMills.Construction.RunningCouplingSlope
