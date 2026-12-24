import YangMills.StepBounds.FibreHessian
import YangMills.ConstantLinks.QuietHessian


open scoped Topology Quaternion Classical
namespace YangMills.Construction.RunningCouplingSlope
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Filter
open Tower BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps ReferenceDensity
  LinearConstraint GaussianConstraint SlopeCoefficient Conventions

/-! The positive tree identity for a chain of steps.
Record strict positivity before applying the real logarithm. This rules out
singular stationary saddles without any analyticity or inverse bound. -/
open TheStatementsProvedTogether ChainLogWeightSteps in
theorem Helix.positive_tree : ∀ a : ℝ, 0 < a → ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L →
    ∀ [HasColdData a L] (k n : ℕ), 1 ≤ k → 0 < n →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, ∀ᶠ V in 𝓝 (TorusFields.trivialField (2 * L ^ n)),
        ∀ U : Edge L n k k → Matrices.ComplexMatrix2, RepresentsTorusField U V →
        ∀ X : ChainPoint L n k, IsMinimizerOver a U X → RepresentsMinimizerChain a ρ V X →
          ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y)
            (_ : FiniteDimensional ℝ Y) (l : LevelForms L n k →ₗ[ℝ] Y),
            IsTransversalSlice X l ∧ 0 < levelGaussianNumber (topDeriv X)
              (fibreHessian a X + (normSqForm l).comp (LinearMap.ker (topDeriv X)).subtype) * sliceOrbitVolume X l ∧
              chainLogWeight a X l = chainLogarithm a ρ L k (2 * L ^ n) V + c := by
  intro a ha L hL inst k n hk hn ρ h0 h1; obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c₁, hc₁, hcE⟩ := treeCoordsTransversalSlice_holds
    chain_maps_at_compact_point vertex_functions_euclidean L hL k n hn
  let z (j : Fin (k+1)) := stepLogAmplitude (F := frameAtStep L n (k+1) j) a ρ (readAtLevel
    (frameAtStep L n (k+1) j) (frameAtStep L n (k+1) j).top (TorusFields.trivialField (sideAtStep L n (k+1) j)))
  refine ⟨Real.log c₁ + ∑ j, z j, ?_⟩
  filter_upwards [fibre_hessian_eq_sum_scales a ha L hL k n hn ρ h0 h1] with V h
  obtain ⟨hH, eF⟩ := h
  intro W hW X hX hR; obtain ⟨A, hdet, hAu⟩ := existsLevelFormMap_holds hL hn h0 h1 hR
  obtain ⟨N', hN', hN't, hF⟩ := eF W hW X hX hR
  obtain ⟨hEA, hEC, p, s, i, hp, hin, hps, hqs, hpi, hqi⟩ := slotCoordsIsometry_holds L hL k n hn
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨N, hN, hNs, hNt⟩ := TransportTriangular.transport_matrix hL hn hX.compact p s hp hps
  have hB : ((1 - N') * N).det = 1 := by
    rw [Matrix.det_mul,hN,mul_one]
    apply LevelwiseDeterminant.det_unitriangular (fun e => OrderDual.toDual (coordLevel e))
    intro e f hef; rw [Matrix.sub_apply,hN' e f hef,sub_zero]
  let transportLinear := Matrix.toEuclideanLin N ∘ₗ p
  let l : LevelForms L n (k + 1) →ₗ[ℝ] EuclideanSpace ℝ (TreeChainCoord L n (k + 1)) := (WithLp.linearEquiv 2 ℝ
    (TreeChainCoord L n (k + 1) → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun e : TreeChainCoord L n (k + 1) =>
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨e.1, .inr e.2⟩ : ChainCoord L n (k + 1))).toLinearMap ∘ₗ transportLinear
  have hlv (ξ e) : l ξ e = transportCoords X ξ ⟨e.1, .inr e.2⟩ := congrFun (hNs ξ) ⟨e.1, .inr e.2⟩
  obtain ⟨hsl, hvol⟩ := hcE a ρ V X hX.compact hR l hlv
  refine ⟨EuclideanSpace ℝ (TreeChainCoord L n (k + 1)), inferInstance, inferInstance, inferInstance, l, hsl, ?_⟩
  have hAne : A.det ≠ 0 := hdet.symm ▸ (Real.exp_pos _).ne'
  -- The same slot isometry identifies the slice and the constrained determinant.
  have hnum : levelGaussianNumber (topDeriv X)
      (fibreHessian a X + (normSqForm l).comp (LinearMap.ker (topDeriv X)).subtype) =
      |(blockHessian a ρ L n (k + 1) V).det| ^ (-(1 / 2) : ℝ) * |A.det| := by
    haveI := hEA.1
    haveI := hEC.1
    letI := hEA.2.choose.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore hEA.2.choose.toCore
    letI := hEC.2.choose.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore hEC.2.choose.toCore
    rw [levelGaussianNumber, dif_pos ⟨hEA, hEC⟩]
    refine gaussianNumberByLevels _ _ _ p finalNoise s i _ _ ((1-N') * N) A _ ?_ hps hqs hpi hqi ?_ hB hAne ?_ ?_
    · intro ξ ξ'
      change hEA.2.choose.inner ξ ξ' = inner ℝ (p ξ) (p ξ') + hEC.2.choose.inner (finalNoise ξ) (finalNoise ξ')
      rw [hEA.2.choose_spec ξ ξ', hEC.2.choose_spec, hin ξ ξ']
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    · refine LinearMap.ext fun ν => ?_
      have h₀ : slotCoords (i ν) = 0 := by
        exact (hp (i ν)).symm.trans (congrArg WithLp.ofLp (LinearMap.congr_fun hpi ν : p (i ν) = 0))
      show topDeriv X (i ν) = ν; rw [hNt _ h₀]; exact LinearMap.congr_fun hqi ν
    · unfold blockHessian; apply Matrix.isHermitian_blockDiagonal'_iff.mpr
      exact fun j => Matrix.IsHermitian.fromBlocks (hH j).isHermitian (by simp) Matrix.isHermitian_one
    · intro ξ u h₂; rw [← Matrix.mulVec_mulVec,hNs,Matrix.sub_mulVec,Matrix.one_mulVec] at h₂
      have hc := (hAu u).1; rw [← h₂] at hc; have hf := hF ξ _ hc
      have hsq : (normSqForm l) (ξ : LevelForms L n (k + 1)) =
          ∑ j : Fin (k + 1), ∑ i : TreeCoord (frameAtStep L n (k + 1) j), u ⟨j, .inr i⟩ ^ 2 := by
        rw [normSqForm,LinearMap.BilinMap.toQuadraticMap_apply]
        change inner ℝ (l (ξ : LevelForms L n (k + 1))) (l (ξ : LevelForms L n (k + 1))) = _
        rw [PiLp.inner_apply,Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
        have e₂ := congrFun h₂ ⟨j, .inr i'⟩
        have e₃ : Matrix.mulVec N' (transportCoords X (ξ : LevelForms L n (k + 1)))
            ⟨j, .inr i'⟩ = 0 := by
          simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_eq_zero fun e' _ => by rw [hN't, zero_mul]
        simp only [Pi.sub_apply, e₃, sub_zero] at e₂; rw [(hAu u).2] at e₂
        suffices e₄ : l (ξ : LevelForms L n (k + 1)) ⟨j, i'⟩ = u ⟨j, .inr i'⟩ by simp [e₄, sq]
        · rwa [hlv]
      show fibreHessian a X ξ + (normSqForm l) (ξ : LevelForms L n (k + 1)) = _
      rw [hf, hsq]; unfold blockHessian; rw [dotProduct_mulVec_blockDiagonal']
      simp only [dotProduct_mulVec_fromBlocks_one]; rw [Finset.sum_add_distrib]
  -- All factors are positive before taking the logarithm.
  have hdG := det_blockHessian a ρ L n (k + 1) V
  have hpos (j : Fin (k + 1)) : 0 < (chartHessianAtStep a ρ L n (k + 1) j V).det := (hH j).det_pos
  have hGpos : 0 < (blockHessian a ρ L n (k + 1) V).det := hdG.symm ▸ Finset.prod_pos fun j _ => hpos j
  rw [abs_of_pos hGpos] at hnum; constructor
  · rw [hnum, hvol]; positivity
  unfold chainLogWeight
  rw [hnum, hvol, chainLogRadiiAreStepLogRadii contourMean_eq_frame a ρ L hL (k + 1) n hn V X hR,
    chainLogarithm, Finset.sum_range, hdet, abs_of_pos (Real.exp_pos _)]
  change _ = (∑ j : Fin (k+1), (stepLogAmplitude (F := frameAtStep L n (k+1) j) a ρ
    (topFieldAtStep a ρ L n (k+1) j V) - z j)) + _
  rw [Finset.sum_sub_distrib]
  rw [Real.log_mul (by positivity) hc₁.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow hGpos, Real.log_exp, hdG, Real.log_prod (fun j _ => (hpos j).ne')]
  simp only [stepLogAmplitude, chartHessianAtStep, minimizerCoordAtStep, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end YangMills.Construction.RunningCouplingSlope

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Filter Tower Matrices
variable {L n k : ℕ}
section
open Module LinearConstraint GaussianConstraint

/-! Adapt the core calculation in the original FunctionOfTheWholeChainProof.
We only compare along the actual stationary germ. No global analytic
continuation and no large-volume inverse estimates are used. -/
private noncomputable def towerLogConstant (L n k : ℕ) : ℝ :=
  Real.log ((Real.sqrt ((((L : ℝ) ^ (4 * k))⁻¹) ^ finrank ℝ (vertexFunctionSpace L n k k)))⁻¹)
open TheStatementsProvedTogether

private theorem chainLogWeight_eq_at {a : ℝ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) {X : ChainPoint L n k} (hx : IsCompactValued X)
    {μ : edgeFormSpace L n k k} (hμ : IsTopMultiplier a X μ) (hghost : LinearMap.det (ghostBlockOperator X) ≠ 0)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (l : LevelForms L n k →ₗ[ℝ] Y) (hl : IsTransversalSlice X l) : 0 < levelGaussianNumber (topDeriv X)
      (fibreHessian a X + (normSqForm l).comp (LinearMap.ker (topDeriv X)).subtype) * sliceOrbitVolume X l →
    levelSaddleDet (gaugedOperator a X μ) (shiftedGaugeMap X) ≠ 0 ∧
      chainLogWeight a X l = chainFreeEnergy a X μ + towerLogConstant L n k := by
  have hA := PauliCoordinates.levelFormsEuclidean_of (k:=k) hL hn
  have hC := PauliCoordinates.edgeFormsEuclidean_of (k:=k) hL hn
  have h₀ := vertex_functions_euclidean L n k 0 hL hn (Nat.zero_le k)
  have hTop := vertex_functions_euclidean L n k k hL hn le_rfl
  have hm := chain_maps_at_compact_point L hL k n hk hn X hx
  have hform := fibre_hessian_after_gauge_change a L hL k n hk hn X hx hm μ hμ
  have hop := Quiet.Orbit.full_operator hL hk hn hx a μ
  haveI := hA.1
  haveI := hC.1
  haveI := h₀.1
  haveI := hTop.1
  set cA := hA.2.choose with hcA; set cC := hC.2.choose with hcC
  set cG := h₀.2.choose with hcG; set cGc := hTop.2.choose with hcGc
  have iA : IsLevelCore cA := hA.2.choose_spec
  have iG : IsVertexPairingCore cG := h₀.2.choose_spec
  have iGc : IsVertexPairingCore cGc := hTop.2.choose_spec
  have hb : 0 < ((L : ℝ) ^ (4 * k))⁻¹ := by positivity [(show (0 : ℝ) < L by exact_mod_cast hL.pos)]
  set b : ℝ := ((L : ℝ) ^ (4 * k))⁻¹ with hbdef
  set D := gaugeOrbitMap X with hD; set Q := topDeriv X with hQ
  set Q' := shiftedGaugeMap X with hQ'; set r := restrictToTopLinear L n k with hr
  set rt := extendFromTopLinear L n k with hrt; set n₀ := chainDriftMap X with hn₀
  set Dc := covDiffAt (levelField X k) with hDc
  set aa := composedCubeAverageLinear X with haa; set t₂ := composedTranspose X with ht₂
  set p := fineSlotTranspose (L := L) (n := n) (k := k) X.fine with hp
  have hpD : p ∘ₗ D = covDiffRealTranspose L n k X.fine ∘ₗ
      covDiffLinear L n k X.fine := LinearMap.ext fun x => by
    show covDiffRealTranspose L n k X.fine (D x).1 = _; rw [hm.orbit_fst]; rfl
  have hghost' : ghostBlockOperator X = borderedBlockOperator (p ∘ₗ D) t₂ aa := hpD.symm ▸ (by rfl)
  have hgauge (ξ : LevelForms L n k) : (chainGaugeResidual X ξ.1 : vertexFunctionSpace L n k 0) =
      p ξ - b⁻¹ • t₂ (aa (p ξ)) := by
    rw [hbdef, inv_inv]; rfl
  letI := cA.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cA.toCore
  letI := cC.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cC.toCore
  letI := cG.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cG.toCore
  letI := cGc.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cGc.toCore
  have adjr : LinearMap.adjoint r = rt := ((LinearMap.eq_adjoint_iff rt r).mpr fun g x => by
    change cG.inner (rt g) x = cGc.inner g (r x)
    rw [iG, iGc, hm.extend_pairing]).symm
  have adj₂ : LinearMap.adjoint aa = t₂ := ((LinearMap.eq_adjoint_iff t₂ aa).mpr fun g x => by
    change cG.inner (t₂ g) x = cGc.inner g (aa x)
    rw [iG, iGc, hm.iterTranspose_pairing]).symm
  have haaeq : r + n₀ ∘ₗ D = aa := rfl; have hQeq : Q + Dc ∘ₗ n₀ = Q' := rfl
  have key := BorderedDeterminant.gaussianNumberViaBorderedDeterminant_holds D Dc Q r aa n₀ p b
    (fibreHessian a X) (gaugedOperator a X μ) l
    hm.topDeriv_surjective (by
      rw [adjr]
      exact LinearMap.ext hm.restrict_extend)
    (LinearMap.ext hm.topDeriv_orbit) hb (by
      rw [adj₂]
      exact LinearMap.ext hm.iterAverage_transpose)
    (by rwa [adj₂, haaeq, ← hghost'])
    (fun x y => by
      change cA.inner (gaugedOperator a X μ x) y = cA.inner x (gaugedOperator a X μ y); rw [iA, iA]
      exact (hop.1 x y).symm)
    (fun ξ ℓ hℓ h => by
      rw [adj₂, ← real_inner_self_eq_norm_sq, ← hgauge ξ, hform ξ ℓ hℓ h]
      change cA.inner ξ (gaugedOperator a X μ ξ) = _ + cG.inner (chainGaugeResidual X ξ.1) (chainGaugeResidual X ξ.1)
      rw [iA, hop.2 ξ, iG]; unfold gaugedRightValue traceFinsumNorm; rw [Real.sq_sqrt]
      have := cG.re_inner_nonneg (chainGaugeResidual X ξ.1); rw [iG] at this
      simpa using this)
    hl
  rw [adj₂, haaeq, hQeq] at key
  have eS : levelSaddleDet (gaugedOperator a X μ) Q' =
      LinearMap.det (saddlePointOperator (gaugedOperator a X μ) Q') := by
    rw [levelSaddleDet, dif_pos ⟨hA, hC⟩] <;> rfl
  have eI (T) : levelGaussianNumber Q T = saddleWeight Q T := by rw [levelGaussianNumber, dif_pos ⟨hA, hC⟩] <;> rfl
  have eV : sliceOrbitVolume X l = absDetOfMap (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype) := by
    rw [sliceOrbitVolume, dif_pos h₀] <;> rfl
  intro hpos; rw [eI, eV, key] at hpos
  have hS : LinearMap.det (saddlePointOperator (gaugedOperator a X μ) Q') ≠ 0 := fun he => by
    rw [he, abs_zero, Real.zero_rpow (by norm_num : (-(1/2) : ℝ) ≠ 0), mul_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  refine ⟨by rwa [eS], ?_⟩
  have hc : 0 < (Real.sqrt (b ^ finrank ℝ (vertexFunctionSpace L n k k)))⁻¹ := by positivity
  unfold chainLogWeight chainFreeEnergy; have hs := abs_pos.mpr hS
  rw [eI, eV, key, ← hghost', Real.log_mul (mul_pos hc (Real.rpow_pos_of_pos hs _)).ne' (abs_pos.mpr hghost).ne',
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs, ← eS]
  show _ = _ + Real.log _; ring

namespace UnitMinimizer
theorem re_sqrt_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  rw [one_div, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _

theorem unit_le {a : ℝ} (ha : 0 ≤ a) (X : ChainPoint L n k) (hf : X.fine ∈ fieldSpace L n k 0) (hν : ∀ i e,
    X.noise i e ∈ PeriodicLattice.compactGaugeGroup) : chainAction a (unitPoint L n k) ≤ chainAction a X := by
  have h0 : chainAction a (unitPoint L n k) = 0 := by
    have hp : plaquetteAction L n k (unitPoint L n k).fine = 0 := ActionFacts.totalAction_trivial
    rw [chainAction,hp]; simp [unitPoint, traceDefect, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace]
  rw [h0]
  have hp : 0 ≤ plaquetteAction L n k X.fine := finsum_nonneg fun p =>
    (ComplexMatrix2.traceEnergy_mem_Icc (SharedProofs.pathHolonomy_mem hf p.boundaryBonds)).1
  refine add_nonneg hp (mul_nonneg ha (Finset.sum_nonneg fun i _ =>
    finsum_nonneg fun e => mul_nonneg (re_sqrt_nonneg _) ?_))
  simpa [traceDefect, ComplexMatrix2.halfTrace, Complex.mul_re] using (ComplexMatrix2.traceEnergy_mem_Icc (hν i e)).1

theorem isLocalMin_expMove {a : ℝ} (ha : 0 ≤ a) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (ξ : LevelForms L n k) : IsLocalMin (fun t : ℝ => chainAction a (expMove (t • ξ) (unitPoint L n k))) 0 := by
  refine Filter.Eventually.of_forall fun t => ?_
  change chainAction a (expMove ((0 : ℝ) • ξ) (unitPoint L n k)) ≤ _
  rw [SharedProofs.expMove_zero (X := unitPoint L n k)
    (Tower.LevelwiseMeans.mem_fieldsIn_of_mem Quiet.one_field) ξ]
  refine unit_le ha _ ?_ (fun i c => ?_)
  · exact PeriodicLattice.TwistedTransport.expTwist_isGaugeField_compact (RealLinearMaps.orientationThroughTop hL hn 0
      (Nat.zero_le k)) (fun _ _ => Set.mem_univ _) Quiet.one_field (t • ξ).1.2
  change ComplexMatrix2.matExp (Complex.I • ((t • ξ).2 i).1 c.1) * 1 ∈ ComplexMatrix2.specialUnitary
  rw [mul_one]; exact ComplexMatrix2.ExpSurjective.matExp_I_smul_mem_specialUnitary (((t • ξ).2 i).2.1 c.1 c.2)
end UnitMinimizer

theorem unit_compact (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    IsCompactValued (unitPoint L n k) := ((Quiet.regular (k := k) hL hn).2.self_of_nhdsWithin Quiet.one_field).1

theorem edgeFormPairing_zero_left {j : ℕ} (B : Edge L n k j → ComplexMatrix2) : edgeFormPairing 0 B = 0 := by
  simp [edgeFormPairing, traceFinsumPairing, restrictToPositiveEdges, ComplexMatrix2.halfTrace,
    ComplexMatrix2.fullTrace]

/-- The flat point realizes every level of the trivial minimizing chain. -/
theorem flat_origin {a : ℝ} (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (k : ℕ) :
    RepresentsTorusField (L := L) (n := n) (k := k) (fun _ => 1) (TorusFields.trivialField (2 * L ^ n)) ∧
    IsMinimizerOver a (fun _ => 1) (unitPoint L n k) ∧
    RepresentsMinimizerChain a 1 (TorusFields.trivialField _) (unitPoint L n k) ∧
    IsTopMultiplier a (unitPoint L n k) 0 ∧
    SlopeCoefficient.chainLogarithm a 1 L k (2 * L ^ n) (TorusFields.trivialField _) = 0 := by
  have h0 (s) : minimizerBelow a 1 L k s (2 * L ^ n) (TorusFields.trivialField _) = TorusFields.trivialField _ := by
    have h := minimizer_near_trivial_field.tendsto_minimizerBelow ha hL one_pos le_rfl s k
      (2 * L ^ n) (Nat.mul_le_mul_left 2 (Nat.le_self_pow hn.ne' L))
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) (h.mono_left (pure_le_nhds _))
  have hu := normalized_mean_deriv_at_one.level (k := k) hL hn
  refine ⟨⟨Quiet.one_field,fun _ _ => SoftAverages.quaternionToMatrix_one.symm⟩,
    ⟨unit_compact hL hn k,hu k le_rfl,fun X hX _ =>
      UnitMinimizer.unit_le ha.le X (hX.2 0 (Nat.zero_le _)) hX.1⟩,?_,?_,?_⟩
  · intro j hj; rw [hu j hj,h0]
    exact ⟨Quiet.one_field,fun _ _ => SoftAverages.quaternionToMatrix_one.symm⟩
  · intro ξ
    rw [leftDeriv,(UnitMinimizer.isLocalMin_expMove ha.le hL hn ξ).deriv_eq_zero,
      Submodule.coe_zero,edgeFormPairing_zero_left,Complex.zero_re]
  · refine Finset.sum_eq_zero fun j _ => ?_; rw [h0,SlopeCoefficient.stepGaugeTotal,sub_self]

/-! Fix the additive constant by evaluating the tree identity at the flat field. -/
theorem calibrated {a : ℝ} (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hg : LinearMap.det (ghostBlockOperator (unitPoint L n k)) ≠ 0) :
    levelSaddleDet (gaugedOperator a (unitPoint L n k) 0) (shiftedGaugeMap (unitPoint L n k)) ≠ 0 ∧
    ∀ᶠ V in 𝓝 (TorusFields.trivialField (2 * L ^ n)), ∀ W : Edge L n k k → ComplexMatrix2, RepresentsTorusField W V →
      ∀ X : ChainPoint L n k, IsMinimizerOver a W X → RepresentsMinimizerChain a 1 V X →
      ∀ μ : edgeFormSpace L n k k, IsTopMultiplier a X μ → LinearMap.det (ghostBlockOperator X) ≠ 0 →
        levelSaddleDet (gaugedOperator a X μ) (shiftedGaugeMap X) ≠ 0 ∧
        SlopeCoefficient.chainLogarithm a 1 L k (2 * L ^ n) V =
          chainFreeEnergy a X μ - chainFreeEnergy a (unitPoint L n k) 0 := by
  obtain ⟨c,hc⟩ := positive_tree a ha L hL k n hk hn 1 one_pos le_rfl
  obtain ⟨hr,hm,hp,hμ,h0⟩ := flat_origin ha hL hn k
  obtain ⟨_,_,_,_,l,hl,hp',he⟩ := hc.self_of_nhds _ hr _ hm hp
  obtain ⟨hs,e⟩ := chainLogWeight_eq_at hL hk hn hm.compact hμ hg l hl hp'; rw [h0] at he
  refine ⟨hs, ?_⟩; filter_upwards [hc] with V hv W hw X hx hr μ hμ hghost
  obtain ⟨_,_,_,_,l',hl',hvol,hlog⟩ := hv W hw X hx hr
  obtain ⟨hs',e'⟩ := chainLogWeight_eq_at hL hk hn hx.compact hμ hghost l' hl' hvol
  exact ⟨hs',by linarith only [he,e,hlog,e']⟩
end

open scoped Matrix.Norms.L2Operator
variable {a : ℝ}

open MinimizerDrift (levelFieldDeriv levelFieldDeriv_eq_tangentTransport) in
open FibreActionProof (toCoordinates toAlgebraValues) in
open GaugeChangeHessian MinimizerHessian in
theorem have_sources (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) {W : Edge L n k k →
    ComplexMatrix2} {X : ChainPoint L n k} (hx : IsMinimizerOver a W X) : ∃ μ, IsTopMultiplier a X μ := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  have : NeZero L := ⟨hL.pos.ne'⟩
  letI : Fintype (Fin 3 × PositiveEdge L n (m+1) (m+1)) := Fintype.ofFinite _
  obtain ⟨Ψ, _, hp⟩ := PauliCoordinates.edgeCoordinates hL hn (le_refl (m+1))
  have hxor : Tower.OrientationDichotomyThroughTop L n (m + 1) := Tower.RealLinearMaps.orientationThroughTop hL hn
  let N : edgeFormSpace L n (m + 1) (m + 1) →ₗ[ℝ] LevelForms L n (m + 1) := LinearMap.inr ℝ _ _ ∘ₗ
      LinearMap.single ℝ (fun i : Fin (m + 1) => edgeFormSpace L n (m + 1) (i + 1)) (Fin.last m)
  refine ⟨Ψ.symm (fun i => leftDeriv (chainAction a) X (N (Ψ.symm fun j => if i = j then 1 else 0))), ?_⟩
  have hX := hx.compact; have hTop := GaugeChangeHessian.topDeriv_spec hxor hX
  let ℓ : LevelForms L n (m + 1) →ₗ[ℝ] ℝ :=
    { toFun := leftDeriv (chainAction a) X
      map_add' := fun η η' => by simp only [leftDeriv_eq_fderiv hX, map_add, add_mul]
      map_smul' := fun r η => by
        simp only [leftDeriv_eq_fderiv hX, map_smul, smul_mul_assoc, RingHom.id_apply] }
  intro η; let ξ := η - N (topDeriv X η)
  have hker : topDeriv X ξ = 0 := by
    unfold ξ; rw [map_sub, sub_eq_zero]
    exact Subtype.ext ((hTop _).trans (tangentTransport_singleNoise_at X (Fin.last m) (topDeriv X η))).symm
  have hz (c : PositiveEdge L n (m + 1) (m + 1)) :
      levelFieldDeriv X (m + 1) c.1 (toAlgebraValues ξ * toCoordinates X) = 0 := by
    rw [levelFieldDeriv_eq_tangentTransport hX ξ _ le_rfl c.1 c.2, ← hTop ξ, hker]; simp
  have hf := ((contDiffAt_fibreCoords_line hX (toAlgebraValues ξ)).differentiableAt (by norm_num)).hasDerivAt
  rw [deriv_fibreCoords_line hX _ hz] at hf
  have he : (fun r : ℝ => chainAction a (fibreMove X (r • ξ))) =
      fun r : ℝ => CompactPointChain.chainActionCoords a (fibreCoords X (r • toAlgebraValues ξ)) := by
    funext r; rw [← ofCoords_fibreCoords_line]; rfl
  have hzero : ℓ ξ = 0 := by
    change leftDeriv (chainAction a) X ξ = 0; rw [leftDeriv_eq_fderiv hX]
    have hmin := (isLocalMin_chainAction_fibreMove_line hxor hx ξ).deriv_eq_zero; rw [he] at hmin
    exact (deriv_comp_curve ((CompactPointChain.contDiffAt_chainAction_coords hX a).differentiableAt
      (by norm_num)) hf (fibreCoords_line_zero hX _)).symm.trans hmin
  rw [show ξ = η - N (topDeriv X η) from rfl, map_sub, sub_eq_zero] at hzero
  change ℓ η = _; rw [hzero, hp, Complex.ofReal_re, LinearEquiv.apply_symm_apply]
  have hsum := LinearMap.pi_apply_eq_sum_univ (ℓ ∘ₗ N ∘ₗ Ψ.symm.toLinearMap) (Ψ (topDeriv X η))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul] at hsum
  rw [hsum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

open BlockAverages TorusFields ColdStepAtMirrorFrames
open MinimizersFormOneGaugeOrbit (Compatible compatible_torusFrame exists_field_of_frame)

/-! A matrix field representing any prescribed top-level quaternion
torus field, including the two spin paths of the helical probe. -/
theorem represent_top (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (V : TorusFields.TorusField (2 * L ^ n)) :
    ∃ W : Edge L n k k → Matrices.ComplexMatrix2, RepresentsTorusField W V := by
  obtain ⟨t,rfl⟩ : ∃ t, k = t + 1 := ⟨k-1,by omega⟩
  let F := torusFrame L t (2*L^n)
  have hF : Compatible F L n (t+1) (t+1) := compatible_torusFrame hL le_rfl (by simp)
  obtain ⟨W,hW,hR⟩ := exists_field_of_frame hL hn hF le_rfl (readAtLevel F (t+1) V)
  exact ⟨W, MinimizerChainLemmas.represents_of_corresponds hF le_rfl (by simp) hW hR⟩
end YangMills.Construction.RunningCouplingSlope.Helix
