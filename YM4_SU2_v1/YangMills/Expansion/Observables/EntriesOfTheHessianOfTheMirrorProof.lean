import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof
import YangMills.Expansion.Observables.SplitOfAConvexLaw
import YangMills.Expansion.Bounds.BlockExpansionHasTheConditionsOfThirdOrderProof
import YangMills.Expansion.Observables.LocalChainAboveALevel
section

noncomputable section
namespace YangMills.Construction.FlatHessian
open BlockAverages ColdStepAtMirrorFrames
def colourUnit (e : Fin 3) : imaginaryQuaternions := toImaginary (EuclideanSpace.single e 1)
def HessianAtFlatIsColourDiagonal : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∀ (F : BlockFrame) (b b' : F.Site F.depth × Fin 4) (e e' : Fin 3), IsBlockTorus L F →
      b ∈ chordBonds (finiteCells F) → b' ∈ chordBonds (finiteCells F) →
      chartMixedDeriv a (fun _ _ => 0) (flatTopField (F := F))
          ![Sum.inl (b.1, b.2, colourUnit e), Sum.inl (b'.1, b'.2, colourUnit e')] =
        if e = e' then
          chartMixedDeriv a (fun _ _ => 0) (flatTopField (F := F))
            ![Sum.inl (b.1, b.2, colourUnit 0), Sum.inl (b'.1, b'.2, colourUnit 0)]
        else 0
end YangMills.Construction.FlatHessian

open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.FlatHessian
variable {F : BlockFrame}
open RunningCouplingSlope.LocalDensityCoefficient
theorem norm_colourUnit (e : Fin 3) : ‖colourUnit e‖ = 1 := by
  change ‖bondImaginaryIsometry (EuclideanSpace.single e 1)‖ = 1
  rw [bondImaginaryIsometry.norm_map, PiLp.norm_single, norm_one]
theorem chartMixedDeriv_chordDirections {a : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {V : F.GaugeField F.top}
    (hA : ContDiffAt ℝ 3 (chartedEnergyAt a w V) 0) (b b' : FrameChordBond F) (e e' : BondVector) :
    chartMixedDeriv a w V ![ChartEnergyRows.bondDirection b e, ChartEnergyRows.bondDirection b' e'] =
      fderiv ℝ (fderiv ℝ (chartedEnergyAt a w V)) 0 (bondVariation b e) (bondVariation b' e') := by
  have h := ChartedEnergyLocal.chartMixedDeriv_eq_iteratedFDeriv a w V ![b, b'] ![e, e'] (hA.of_le (by norm_num))
  have hq : (![ChartEnergyRows.bondDirection b e, ChartEnergyRows.bondDirection b' e'] :
      Fin 2 → ChartDirection F) = fun i => ChartEnergyRows.bondDirection (![b, b'] i) (![e, e'] i) :=
    funext fun i => by fin_cases i <;> rfl
  rw [hq, h, iteratedFDeriv_two_apply]; rfl

private def turn (F : BlockFrame) (g : UnitQuaternion) :
    StepVariable (finiteCells F) →L[ℝ] StepVariable (finiteCells F) :=
  ContinuousLinearMap.pi fun b => bondImaginaryIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (conjAction g)).comp
      (bondImaginaryIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj b)))

private theorem turn_variation (g : UnitQuaternion) (b : FrameChordBond F) (X : imaginaryQuaternions) :
    turn F g (bondVariation b (bondImaginaryIsometry.symm X)) =
      bondVariation b (bondImaginaryIsometry.symm (conjAction g X)) := funext fun j => by
  by_cases h : j = b <;> simp [turn, bondVariation, h]

private theorem invariant_energy {a : ℝ} (hM : ChartEquivariance F a) (g : UnitQuaternion) :
    let H := chartedEnergyAt a (fun _ _ => 0) (uniformField F F.top)
    H ∘ turn F g = H := funext fun η => by
  have he : stepCoordinates (turn F g η) =
      fun x i => ColdStepAtMirrorFrames.adjointAction g (stepCoordinates η x i) := by
    funext x i; unfold stepCoordinates
    split
    · exact bondImaginaryIsometry.apply_symm_apply _
    · exact (map_zero (conjAction g)).symm
  have hflat : gaugeTransform (fun _ => g) (uniformField F F.top) = uniformField F F.top :=
    funext fun x => funext fun i => by simp [gaugeTransform, uniformField]
  have hw := hM.chartedField_gaugeTransform (fun _ => g) (stepCoordinates η) (uniformField F F.top)
  have ha := hM.energy_gaugeTransform (fun _ => g) (chartedField (stepCoordinates η) (uniformField F F.top))
    (uniformField F F.top)
  rw [hflat] at hw ha; simp only [Function.comp_apply, chartedEnergyAt, zero_add, chartedEnergy, he, hw, ha]

/-- The Hessian restricted to a pair of chords is an invariant bilinear form
on the imaginary quaternions, just as for the quadratic part of a local density. -/
private theorem diagonal_pair {H : StepVariable (finiteCells F) → ℝ} (hd : ContDiffAt ℝ 2 H 0)
    (hinv : ∀ g : UnitQuaternion, H ∘ turn F g = H) (b b' : FrameChordBond F) (e e' : Fin 3) :
    let Q := fderiv ℝ (fderiv ℝ H) 0
    Q (bondVariation b (EuclideanSpace.single e 1)) (bondVariation b' (EuclideanSpace.single e' 1)) =
      if e = e' then Q (bondVariation b (EuclideanSpace.single 0 1)) (bondVariation b' (EuclideanSpace.single 0 1))
      else 0 := by
  let Q := fderiv ℝ (fderiv ℝ H) 0
  let v (d : FrameChordBond F) (X : imaginaryQuaternions) := bondVariation d (bondImaginaryIsometry.symm X)
  let B : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun X Y => Q (v b X) (v b' Y))
      (fun _ _ _ => by simp [v, bondVariation, Pi.single_add])
      (fun _ _ _ => by simp [v, bondVariation, Pi.single_smul])
      (fun _ _ _ => by simp [v, bondVariation, Pi.single_add])
      (fun _ _ _ => by simp [v, bondVariation, Pi.single_smul])
  have hB := bilin_eq_inner_mul_of_conj_invariant B (fun g X Y => by
    have h := secondDeriv_comp_clm hd (turn F g) (v b X) (v b' Y); unfold v at h
    rw [hinv g, turn_variation, turn_variation] at h
    exact h.symm) (colourUnit e) (colourUnit e')
  have hI : TorusLumps.quaternionI = colourUnit 0 := by apply Subtype.ext; simp [colourUnit, toImaginary, TorusLumps.quaternionI]
  have hinner : inner ℝ (colourUnit e : ℍ[ℝ]) (colourUnit e' : ℍ[ℝ]) = if e = e' then 1 else 0 := by
    change inner ℝ (bondImaginaryIsometry (EuclideanSpace.single e 1))
      (bondImaginaryIsometry (EuclideanSpace.single e' 1)) = _
    rw [bondImaginaryIsometry.inner_map_map]; simp [EuclideanSpace.inner_single_left]
  have hcol (j : Fin 3) : bondImaginaryIsometry.symm (colourUnit j) = EuclideanSpace.single j 1 :=
    bondImaginaryIsometry.symm_apply_apply _
  rw [hI, hinner] at hB
  change Q (v b (colourUnit e)) (v b' (colourUnit e')) =
    (if e = e' then 1 else 0) * Q (v b (colourUnit 0)) (v b' (colourUnit 0)) at hB
  simpa only [v, hcol, ite_mul, one_mul, zero_mul] using hB

theorem hessianAtFlatIsColourDiagonal (hK : ChartEnergyKernelBound) (hCh : chartEquivarianceStatement)
    (hc : BlocksCoverLowerLevel) : HessianAtFlatIsColourDiagonal := fun a L c ha hL hL0 hcc F b b' e e' hF hb hb' => by
  rw [show (flatTopField (F := F)) = uniformField F F.top from rfl]
  have hσ : 0 < c.σA := hcc.positivity.2.2.2.1; obtain ⟨Ck, -, hker⟩ := hK a L c ha hL hL0 hcc
  have hzero : IsAdmissibleChartPoint L c.σA (fun _ _ => (0 : imaginaryQuaternions)) (uniformField F F.top) :=
    IsAdmissibleChartPoint.of_chord_bounds hc hF hL le_rfl (by positivity) (s₁ := c.σA / 4)
      (by positivity) (by linarith) _ _ (fun _ _ => by simp) (uniformField_small (by positivity))
  have hd := ChartEnergyRows.contDiffAt_chartedEnergyAt fun k q => (hker F _ _ hF hzero k q).1
  have hM := hCh F a (hF.1 ▸ hL) (by obtain ⟨n, hn, hs⟩ := hF.2; intro i; rw [hs]; omega)
  have h := diagonal_pair (hd.of_le (by norm_num)) (invariant_energy hM) ⟨b, hb⟩ ⟨b', hb'⟩ e e'
  dsimp only at h; rwa [← chartMixedDeriv_chordDirections hd, ← chartMixedDeriv_chordDirections hd] at h
end YangMills.Construction.FlatHessian
end

open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ResponseInTheExpansion
theorem exp_neg_max_le (δ : ℝ) (hδ : 0 ≤ δ) (D d : ℕ) :
    Real.exp (-(δ * (max D d : ℕ))) ≤ Real.exp (-(δ / 2 * D)) * Real.exp (-(δ / 2 * d)) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have h1 : (D : ℝ) ≤ (max D d : ℕ) := by exact_mod_cast le_max_left _ _
  nlinarith [(show (d : ℝ) ≤ (max D d : ℕ) by exact_mod_cast le_max_right _ _)]
end YangMills.Construction.ResponseInTheExpansion
end
namespace YangMills.Construction.LinearResponse
open MeasureTheory ColdStepAtMirrorFrames ConvexObservables WeightedResponses Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def gaussianMomentConst (W lam : ℝ) (r : ℕ) : ℝ :=
  (∏ k ∈ Finset.range r, (4 * (k : ℝ) + 8 * W)) / (lam / 4) ^ r
theorem ballExpectation_norm_pow_le_of_convexMember {ι : Type} [Fintype ι] [DecidableEq ι]
    (hMom : GaussianMomentBound) (hRim : CutoffFactorIsRadialCutoff)
    {ρ x lam κ W : ℝ} {p : ℝ → ℝ} {d : ι → ι → ℝ} {P : BondField ι → ℝ}
    (hρ : 0 < ρ) (hx : 0 < x) (hlam : 0 < lam) (hκ : 0 ≤ κ) (hp : IsCutoff ρ p)
    (hmetric : IsPseudoMetricOnBonds d) (hW : ∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W)
    (hconv : IsConvexClassMember ρ (x * lam / 4) κ d P) (q : ℕ) (b₀ : ι) :
    ballExpectation (cutoffFactor ρ p) P (fun η => ‖η b₀‖ ^ (2 * q)) ≤ gaussianMomentConst W lam q * (x ^ q)⁻¹ := by
  obtain ⟨Ψ, K, hΨe, hΨ, hΨ0⟩ := hconv
  have hdensity : ballDensity (fun u => cutoffFactor ρ p (max u 0)) Ψ = ballDensity (cutoffFactor ρ p) P := by
    rw [← CutoffExpectation.density_congr hΨe]
    exact funext fun η => by simp [ballDensity, radialWeightProd, norm_nonneg]
  have hb := hMom ι ρ (x * lam / 4) κ W d Ψ K _ hρ (by positivity) hκ (hRim ρ p hρ hp) hmetric hΨ hW hΨ0 q b₀
  simp only [ballExpectation, hdensity] at hb; refine hb.trans_eq ?_
  rw [gaussianMomentConst, show x * lam / 4 = x * (lam / 4) from by ring, mul_pow]; field_simp

structure BallLawMoments {ι : Type} [Fintype ι] (ρ x : ℝ) (p : ℝ → ℝ) (μ : Measure (BondField ι))
    (Mq Cr : ℕ → ℝ) : Prop where
  norm_moment_le : ∀ (r : ℕ) (b : ι), ∫ η, ‖η b‖ ^ (2 * r) ∂μ ≤ Mq r * (x ^ r)⁻¹
  integrable_deriv_pow : ∀ (r : ℕ) (b : ι), 1 ≤ r → Integrable (fun η => |deriv p ‖η b‖| ^ (2 * r)) μ
  deriv_moment_le : ∀ (r : ℕ) (b : ι), 1 ≤ r → ∫ η, |deriv p ‖η b‖| ^ (2 * r) ∂μ ≤ Cr r
theorem fderiv_eq_of_eqOn_balls {ρ : ℝ} {P Ψ : BondField ι → ℝ} (h : ∀ η, (∀ b, ‖η b‖ < ρ) → Ψ η = P η)
    {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ) : fderiv ℝ Ψ η = fderiv ℝ P η := by
  suffices Ψ =ᶠ[nhds η] P from this.fderiv_eq
  · filter_upwards [(YangMills.isOpen_coordinateNorm_lt (ι := ι) (E := BondVector) ρ).mem_nhds hη] with ζ hζ using h ζ hζ
theorem IsNearHessian.normalizedLaw_moments
    (hMom : GaussianMomentBound) (hLaw : normalizedBallLawIsProbabilityStatement)
    (hRim : CutoffFactorIsRadialCutoff) {ρ lam x κ Dc W K₀ : ℝ} {p : ℝ → ℝ} {d kk : ι → ι → ℝ}
    {P : BondField ι → ℝ} {H : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} {Cr : ℕ → ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hlam : 0 < lam) (hx : 1 ≤ x) (hκ : 0 ≤ κ)
    (hCr : ∀ r, CutoffDerivMomentBoundAt ρ p lam Dc W 1 (2 * max r 1) 0 (Cr r))
    (hN : IsNearHessian ρ lam x κ Dc W K₀ d kk P H) :
    ∃ Ψ : BondField ι → ℝ, ContDiff ℝ 3 Ψ ∧ (∀ η, (∀ b, ‖η b‖ < ρ) → Ψ η = P η) ∧
      IsProbabilityMeasure (ConvexObservables.normalizedBallLaw (cutoffFactor ρ p) Ψ) ∧
      (∀ f, (∫ η, f η ∂(ConvexObservables.normalizedBallLaw (cutoffFactor ρ p) Ψ)) =
        ballExpectation (cutoffFactor ρ p) Ψ f) ∧
      BallLawMoments ρ x p (ConvexObservables.normalizedBallLaw (cutoffFactor ρ p) Ψ)
        (gaussianMomentConst W lam) Cr := by
  obtain ⟨Ψ, K, hΨe, hΨc, hΨ0⟩ := hN.convexMember
  have hΨ3 : ContDiff ℝ 3 Ψ := hΨc.smooth
  have hx0 : 0 < x := by linarith
  obtain ⟨hprob, hint, hiff, _⟩ := hLaw ι ρ p Ψ hρ hp (hΨ3.continuous : Continuous Ψ)
  haveI := hprob
  have hslopeΨ (η : BondField ι) (hη : ∀ b, ‖η b‖ < ρ) (b : ι) (e : BondVector) :
      |bondPartialDeriv Ψ b η e| ≤ Dc * x * ‖e‖ := by
    have := hN.deriv_bound η hη b e
    unfold bondPartialDeriv at this ⊢; rwa [fderiv_eq_of_eqOn_balls hΨe hη]
  have hder (r : ℕ) (b : ι) := hCr r ι x κ d Ψ K hx hκ hN.isPseudoMetric hΨc hN.weight_sum hΨ0 hslopeΨ b
  refine ⟨Ψ, hΨ3, hΨe, hprob, hint, ?_⟩; refine ⟨@fun r b => ?_, @fun r b hr => ?_, @fun r b hr => ?_⟩
  · rw [hint]
    exact ballExpectation_norm_pow_le_of_convexMember hMom hRim hρ hx0 hlam hκ hp
      hN.isPseudoMetric hN.weight_sum ⟨Ψ, K, fun η hη => rfl, hΨc, hΨ0⟩ r b
  · apply (hiff _).2; simpa only [max_eq_left hr, iteratedDeriv_one] using (hder r b).1
  · rw [hint]; simpa only [max_eq_left hr, iteratedDeriv_one, pow_zero, inv_one, mul_one] using (hder r b).2
end YangMills.Construction.LinearResponse

namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderStep
open BlockAverages ColdStepAtMirrorFrames LinearResponse
theorem gaussianNormMoments (hT : StepNearHessian) (hMom : GaussianMomentBound)
    (hRim : CutoffFactorIsRadialCutoff) : EventuallyInParameters GaussianNormMomentAt := by
  refine EventuallyInParameters.mono_ordered hT ?_; rintro T hT' ⟨Dc, W, K₀, _, hW, _, hall⟩ q
  refine ⟨gaussianMomentConst W T.chainParams.lam q, ?_⟩
  intro t x f F V b hx hrow hF hV; obtain ⟨hx1, hN⟩ := hall t x f F V hx hrow hF hV
  exact ballExpectation_norm_pow_le_of_convexMember hMom hRim
    (StepParameters.ballRadius_pos_of hT'.σ_pos) (one_pos.trans_le hx1)
    hT'.chain_admissible.positivity.2.2.1 hT'.κ_pos.le hT'.cutoff
    hN.isPseudoMetric hN.weight_sum hN.convexMember q b
end YangMills.Construction.ResponseInTheExpansion.SecondOrderStep

open scoped Quaternion
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Classical
theorem SharedEstimates.norm_bondFrameCoord_le (hMF : ReflectedFieldSmallCurvature)
    {a : ℝ} {L : ℕ} {c : ColdChainParameters} (hL : Odd L) (hc : c.Admissible a L)
    (hρ : c.ρA ≤ 1) {G : BlockFrame} (hG : G.blockSide = L) (m : ℕ) (hm : 16 ≤ m)
    (hside : ∀ i, 4 * m + 5 < G.extent i) (V : G.GaugeField G.top) (s : ℝ) (hs : 0 < s) (hsA : s ≤ c.σA)
    (hV : IsSmallCurvature s V) (b : G.Site G.depth × Fin 4) : ‖bondFrameCoord a c.ρA m b V‖ ≤ c.N 0 * s := by
  rw [bondFrameCoord, if_pos hside]; unfold reflectedBondCoord minimizingBondCoordinate
  set G₂ := reflectedFrame G m with hG₂; set U := reflectedField m (enclosingCell b.1) V with hU
  have hch : IsBlockTorus L G₂ := ⟨hG, 4 * m, by omega, fun _ => rfl⟩
  have hU' : IsSmallCurvature s U := hMF G m _ V s (by omega) hV; have hcl := hc.estimates G₂ s U hch hs hsA hU'
  obtain ⟨hw, -, -⟩ := TopLevelSites.minimizingCoordinates_cold (F := G₂) (hG ▸ hL : Odd G₂.blockSide)
    (show c.ρA < Real.pi by linarith [Real.pi_gt_three]) le_rfl hcl.minimizer
  have hN : 0 ≤ c.N 0 * s := mul_nonneg (hc.positivity.2.2.2.2.2.1 0).le hs.le
  by_cases hb : reflectedBond m b ∈ chordBonds (finiteCells G₂)
  · exact (hw.2.1 _ hb).trans (min_le_right _ _)
  · rw [hw.1 _ hb]; simpa using hN
end YangMills.Construction.ResponseInTheExpansion
