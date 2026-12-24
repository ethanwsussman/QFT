import YangMills.Flow.Observables.ImageOfOneAtABlockProof
import YangMills.Expansion.Observables.NumberOfTheResponseProof
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open ColdStepAtMirrorFrames Interpolation BlockAverages TorusFields TorusLumps StepSettings StepCosts RenormalizationStepParameters
open ShareFamilies WeightedResponses Dilation FreeBonds TermCalculus
open scoped Classical
namespace SumOfTerms
section Law
variable {F : BlockFrame}
theorem sum_cells_chord_indicator (hodd : Odd F.blockSide) (u : ↥(chordBonds (finiteCells F)) → ℝ) :
    (open Classical in ∑ Y ∈ finiteCells F, ∑ b : ↥(chordBonds (finiteCells F)), if enclosingCell b.1.1 = Y then u b else 0) = ∑ b, u b := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp ((Finset.mem_filter.mp b.2).1)).1).1
  rw [Finset.sum_ite_eq, ite_eq_left (BlockLines.enclosingCell_mem hodd hx)]
theorem sum_linearBlockPart {f : LocalFamily} (hodd : Odd F.blockSide) (Q : ColdHalfLaw)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F))
    (hsum : stepExponent false Q.a Q.chartRadius Q.coupling Q.mirrorRadius f 0 V η = ∑ Y ∈ finiteCells F, cellExponent false Q.a Q.chartRadius Q.coupling Q.mirrorRadius Y V η) :
    ∑ Y ∈ finiteCells F, Q.linearBlockPart Y η V = Q.coupling * (Q.totalCost η V - Q.totalCost 0 V) := by
  have hab : ∀ ζ, interpolatedCoords 1 Q.a Q.chartRadius Q.mirrorRadius V ζ = coordsAboveFrame false Q.a Q.chartRadius Q.mirrorRadius V ζ := fun ζ => by
    exact interpolatedCoords_segmentEnd false Q.a Q.chartRadius Q.mirrorRadius V ζ
  -- The two Haar corrections agree globally, so cancel them in the exponent identity.
  have eg : ∀ c ∈ innerBonds (finiteCells F) F.top, c.1 ∈ finiteCells F := fun c hc =>
    BlockAverages.mem_sitesOfCells_top.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  simp only [stepExponent, zero_mul, sub_zero, cellExponent, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_fiberwise_of_maps_to eg, sum_cells_chord_indicator hodd] at hsum
  simpa only [ColdHalfLaw.linearBlockPart, ColdHalfLaw.totalCost, hab, sub_left_inj] using hsum.symm
theorem integrable_move_mul_density {ρ' x κ g₀ g₁ : ℝ} {Y : F.Cell} {A : StepVariable (finiteCells F) → ℝ} {r : ℝ → ℝ}
    {Ψ : StepVariable (finiteCells F) → ℝ} (hL : IsBallLaw ρ' r Ψ) (hM : IsMoveWithGradient ρ' x κ g₀ g₁ Y A) :
    Integrable fun η => A η * ballDensity r Ψ η :=
  match hM.bounded with | ⟨_, hb⟩ => integrable_mul_density_of_bounded hL hM.smooth.continuousOn hb
theorem sum_expectation_increment_linear (Q : ColdHalfLaw) (V : F.GaugeField F.top) (hL : IsBallLaw Q.ballRadius Q.radialWeight (Q.exponent V))
    (hi : ∀ Z : F.Cell, (Integrable fun η => Q.blockIncrement Z η V * ballDensity Q.radialWeight (Q.exponent V) η) ∧
      Integrable fun η => Q.linearBlockPart Z η V * ballDensity Q.radialWeight (Q.exponent V) η)
    (hm : ∀ η : StepVariable (finiteCells F), ∑ Z ∈ finiteCells F, Q.blockCost Z η V = Q.totalCost η V)
    (hs : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < Q.ballRadius) →
      ∑ Z ∈ finiteCells F, Q.linearBlockPart Z η V = Q.coupling * (Q.totalCost η V - Q.totalCost 0 V)) :
    (∑ Z ∈ finiteCells F, Q.expectationOf (Q.blockIncrement Z) V = Q.expectation V fun η => Q.totalCost η V - Q.totalCost 0 V) ∧
    ∑ Z ∈ finiteCells F, Q.expectationOf (Q.linearBlockPart Z) V = Q.coupling * Q.expectation V fun η => Q.totalCost η V - Q.totalCost 0 V := by
  simp only [ColdHalfLaw.expectationOf, ColdHalfLaw.expectation]
  rw [← BallExpectation.finsetSum (finiteCells F) (f := fun Z η => Q.blockIncrement Z η V) fun Z _ => (hi Z).1,
      ← BallExpectation.finsetSum (finiteCells F) (f := fun Z η => Q.linearBlockPart Z η V) fun Z _ => (hi Z).2]
  refine ⟨?_, ?_⟩
  · simp only [ColdHalfLaw.blockIncrement, Finset.sum_sub_distrib, hm]
  · rw [← BallExpectation.const_mul]; exact ballExpectation_congr_on_balls hL hs
end Law
-- Top
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem sum_densityOfTopFamily_conditionalMean {V : TorusField n} (f : ScoresAboveFrames R V) (h : LocalDensity)
    (hint : ∀ y : TorusSite (n * R.params.side), BlockImageOfOne.LawIntegrable R V fun k =>
      centered h (n * R.params.side) y (coldFieldAboveFrames R V k)) :
    ∑ Y, densityOfTopFamily R.params.side R.depth (blockConditionalMean R h) n Y V =
      (coldHalfLawOf R).expectation (coldTopField R V) fun k => ∑ y, centered h (n * R.params.side) y (coldFieldAboveFrames R V k) := by
  simp only [fun Y => BlockImageOfOne.densityOfTopFamily_eq f h Y hint]
  change _ = ballExpectation (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) _
  rw [BallExpectation.finsetSum _ fun y _ => hint y]
  simp only [BlockImageOfOne.lawMean, sitesInBlocks, Finset.mem_singleton]; exact Finset.sum_fiberwise _ _ _
end SumOfTerms
open SumOfTerms in
theorem sumOfTermsStatement_holds (hOne : imageOfOneAtBlockStatement) (hSc : scoresAboveFramesStatement)
    (hSh : LevelSharesFormCurvatureFamily) (hRB : ColdExpansionRegular) : sumOfTermsStatement := by
  obtain ⟨r₂, hr₂, g₂⟩ := hOne; refine ⟨r₂, hr₂, fun T hD hCd hOn hrt K => ?_⟩
  obtain ⟨y₂, g₂⟩ := g₂ T hD hrt K; obtain ⟨y₄, g₄⟩ := hSc T hD hCd
  obtain ⟨c, nss, hTies, hAll⟩ := hOn; obtain ⟨c', nss', hTies', hAll'⟩ := id hCd
  refine ⟨max (max y₂ y₄) (max T.floorMin T.yC), fun y hy R A hK hA => ?_⟩
  obtain ⟨⟨e₂, e₄⟩, hy0, hyC⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hon := hA.onFamily; have hℓ : R.params = T.stepParameters y := hon.params_eq
  have hxy : y ≤ R.coupling := hon.le_coupling
  have hfit : R.params.Admissible := hℓ.symm ▸ hD.fits y hy0; have hσ : 0 < R.params.threshold := hfit.σ_pos
  have hn₁ : R.params.n₁ = (R.params.side : ℝ) ^ (1 / 640 : ℝ) := by rw [hℓ]; rfl
  have expansionF := hℓ ▸ hRB R.params R.depth R.coupling R.functional R.density hfit hn₁ hon.isStep.1.1
  have ha : R.params.coupling = T.coupling := by rw [hℓ]; rfl
  have hLe : R.params.side = T.side := by rw [hℓ]; rfl
  have hn₀ : R.params.n₀ = T.n₀ := by rw [hℓ]; rfl
  have hσe : R.params.threshold = T.threshold := by rw [hℓ]; rfl
  have hρe : R.ballRadius = T.threshold / 64 := congrArg (· / 64) hσe
  have hρA' : c'.ρA = T.ρA := hTies'.2.2.1
  have hQ : coldHalfLawAt (T.stepParamsAt c nss y) R.coupling (localFamilyOfDensity R.density) = coldHalfLawOf R := by
    have h3 : R.params.rt = T.rt := by rw [hℓ]; rfl
    rw [coldHalfLawOf, ha, hρe, h3, hon.anchorRadius_eq, hon.barrierFn_eq, ← hTies.2.2.1]; rfl
  have H := hAll y hyC; obtain ⟨Cb, hb⟩ := H.incrementBounds
  have Dn := hAll' y hyC R.depth R.coupling hxy (localFamilyOfDensity R.density) expansionF
  have one := g₂ y e₂ R A hK hA hCd; have hodd : Odd R.params.side := hfit.L_odd
  have hL0 : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn4 : 4096 ≤ T.n₀ := hD.n₀_ge
  have hx : 0 < R.coupling := lt_of_lt_of_le one_pos (hD.yC_ge.trans (hyC.trans hxy))
  have relaxed {n : ℕ} (V : TorusField n) (hV : IsCold R.params.threshold V) : IsCold (9 / 8 * T.threshold) V :=
    fun x μ ν hμ => (hV x μ ν hμ).trans_le (by rw [hσe]; linarith)
  have top : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold R.params.threshold V →
      IsAdmissibleAt (T.stepParamsAt c nss y) R.depth R.coupling (localFamilyOfDensity R.density)
        (torusFrame R.params.side R.depth n) (coldTopField R V) ∧
      (∑ Y, linearTerm A n Y V = A.coeff * (coldHalfLawOf R).expectation (coldTopField R V)
        (fun η => (coldHalfLawOf R).totalCost η (coldTopField R V) - (coldHalfLawOf R).totalCost 0 (coldTopField R V))) ∧
      (∑ Y, incrementTerm A n Y V = A.coeff * (coldHalfLawOf R).expectation (coldTopField R V)
        (fun η => (coldHalfLawOf R).totalCost η (coldTopField R V) - (coldHalfLawOf R).totalCost 0 (coldTopField R V))) := by
    intro n _ hn V hV
    have hn' : T.n₀ ≤ n := hn₀ ▸ hn; have hL := (g₄ y e₄ R hon n hn' V (relaxed V hV)).isBallLaw
    have hc98 : IsSmallCurvature (9 / 8 * T.threshold) (coldTopField R V) :=
      SharedProofs.isSmallCurvature_readAtLevel (relaxed V hV)
    have hc54 : IsSmallCurvature (5 / 4 * T.threshold) (coldTopField R V) :=
      fun p hp => (hc98 p hp).trans_le (by linarith)
    have htopT : IsCubicTopTorus T.side R.depth T.n₀ (torusFrame R.params.side R.depth n) := ⟨hLe, rfl, n, fun _ => rfl, hn'⟩
    obtain ⟨C₁, C₂, hreg⟩ := Dn.regular (torusFrame R.params.side R.depth n) htopT (coldTopField R V) hc98
    have hs2 : ∀ i, 2 ≤ (torusFrame R.params.side R.depth n).extent i := fun _ => show 2 ≤ n by
      omega
    have hStand : IsAdmissibleAt (T.stepParamsAt c nss y) R.depth R.coupling (localFamilyOfDensity R.density) (torusFrame R.params.side R.depth n) (coldTopField R V) :=
      ⟨hxy, ⟨expansionF.smooth, expansionF.gauge_invariant, expansionF.translation_invariant, expansionF.decay, expansionF.locality⟩, htopT, hc54⟩
    have hLρ : IsBallLaw (T.stepParamsAt c nss y).ballRadius (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) := by
      exact (show R.ballRadius = (T.stepParamsAt c nss y).ballRadius from hρe) ▸ hL
    obtain ⟨mv, sl⟩ := sum_expectation_increment_linear (coldHalfLawOf R) (coldTopField R V) hL (fun Z => by
      obtain ⟨m, s, -⟩ := hb _ _ _ _ _ Z hStand expansionF; rw [hQ] at m s
      exact ⟨integrable_move_mul_density hLρ m, integrable_move_mul_density hLρ s⟩)
      (fun η => (sumCellSharesEqAction_holds _ (coldHalfLawOf R).a _ (coldTopField R V)
        (by show 0 ≤ R.params.coupling; rw [ha]; linarith [hD.a_ge]) hodd hs2).2)
      (fun η hη => sum_linearBlockPart (f := localFamilyOfDensity R.density) hodd _ _ η (by
        dsimp only [coldHalfLawOf]; rw [ha, hon.anchorRadius_eq, ← hρA']
        exact hreg.stepExponent_eq_sum η (fun b => show ‖η b‖ < T.threshold / 64 from hρe ▸ hη b)))
    rw [TorusChain.sum_finiteCells_eq_sum_sites] at mv sl
    simp only [torusSiteInFrame, coldTopField] at mv sl; refine ⟨hStand, ?_⟩
    simp only [linearTerm, incrementTerm, blockMeanLinearPart, blockMeanIncrement, densityOfTopFamily,
      coldTopField, ← Finset.mul_sum, sl, mv, and_true]
    show A.coeff / R.coupling * (R.coupling * _) = _; rw [← mul_assoc, div_mul_cancel₀ _ hx.ne']
  have fam : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold R.params.threshold V →
      ∑ Y, densityOfTopFamily R.params.side R.depth (blockConditionalMean R A.siteRemainder) n Y V =
        ∑ Y, densityOfTopFamily R.params.side R.depth (blockConditionalMean R A.totalRemainder) n Y V := by
    intro n _ hn V hV; have hn' : T.n₀ ≤ n := hn₀ ▸ hn
    have hmL : R.params.n₀ ≤ n * R.params.side := hn.trans (Nat.le_mul_of_pos_right n hL0)
    have facts := g₄ y e₄ R hon n hn' V (relaxed V hV)
    have hL := facts.isBallLaw; have row := hA.admissible.bounds
    have intT := BlockImageOfOne.integrable_centeredAbove facts hσ hmL (by omega) row.total_family
    rw [sum_densityOfTopFamily_conditionalMean facts A.siteRemainder
        (BlockImageOfOne.integrable_centeredAbove facts hσ hmL (by omega) row.site_family),
      sum_densityOfTopFamily_conditionalMean facts A.totalRemainder intT]
    -- Local shares already sum to the full action before taking the conditional mean.
    refine ballExpectation_congr_on_balls hL fun k hk => ?_; have hW := facts.isCold_above k hk
    have hact := sum_levelShare_all_levels (sharesSumToAction minimalChainExistence)
      (show 0 ≤ R.params.coupling by rw [ha]; linarith [hD.a_ge]) hL0 (by omega)
      R.depth Finset.univ (coldFieldAboveFrames R V k)
    have htotal := row.share_total _ hmL _ hW
    rw [← hact, Finset.mul_sum, Finset.sum_congr rfl (fun z _ => row.share_site _ hmL z _ hW),
      Finset.sum_add_distrib] at htotal
    exact add_left_cancel htotal
  -- The same admissible chart controls the dilation and its Hessian at the trivial field.
  let D := T.stepParamsAt c nss y
  let r := dilationRemainderDensity D R.depth R.coupling (localFamilyOfDensity R.density)
  refine ⟨⟨fun n Y V => A.coeff * r n Y V, fun n _ hn => ?_⟩, ⟨fun n _ hn W hW => ?_⟩⟩
  · have hFl := TorusFields.isCold_trivialField_of_pos hσ n; refine ⟨?_, @fun V hV => ?_⟩
    · have hA := (top n hn (trivialField n) hFl).1; unfold coldTopField at hA; rw [hLe] at hA
      have hθ : T.rt / 2 ^ 10 ≤ D.κ / 2 ^ 5 := by show T.rt / 2 ^ 10 ≤ T.rt / 2 ^ 5; linarith [hD.rt_pos]
      exact (_root_.YangMills.Construction.ResponseCoefficient.HasControlledSecondJet.of_dilationRemainder
        (T := D) H.secondOrder hx.le hθ hA expansionF).mul (a := A.coeff)
    · have hd (W : TorusField n) (hW : IsCold R.params.threshold W) : R.coupling * ∑ Y, linearTerm A n Y W = A.coeff *
            (3 / 2 * ((chordBonds (finiteCells (torusFrame R.params.side R.depth n))).card : ℝ) +
              R.coupling * ∑ Y, r n Y W) := by
        obtain ⟨hSt, hlin, _⟩ := top n hn W hW
        have h := H.dilation _ _ _ _ _ hSt expansionF; rw [hQ, TorusChain.sum_finiteCells_eq_sum_sites] at h
        rw [hlin, mul_left_comm, h]; unfold r dilationRemainderDensity D
        rw [hQ, show (T.stepParamsAt c nss y).L = R.params.side from hLe.symm]; rfl
      simp only [centered, Finset.sum_sub_distrib, ← Finset.mul_sum]; apply mul_left_cancel₀ hx.ne'
      rw [mul_sub, hd V hV, hd _ hFl]; ring
  have hFl := TorusFields.isCold_trivialField_of_pos hσ n
  have hn' : T.n₀ ≤ n := hn₀ ▸ hn; have ne : n ≠ 0 := NeZero.ne n
  obtain ⟨-, -, h₃⟩ := hSh T hD y hy0 R.depth; have act := h₃ n hn' W (hσe ▸ hW)
  simp only [centered, levelShareFamily, dite_eq_right ne, Finset.sum_sub_distrib] at act
  rw [← ha, ← hLe] at act; obtain ⟨-, s₁, m₁⟩ := top n hn W hW
  obtain ⟨-, s₂, m₂⟩ := top n hn (trivialField n) hFl; have r₂ := fam n hn (trivialField n) hFl
  simp only [centeredResponse, centered, totalRemainderOfTerms, remainderTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [fun Y => one n hn Y W hW, fun Y => one n hn Y (trivialField n) hFl,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [m₁, m₂, s₁, s₂, fam n hn W hW, r₂, ← act]; ring
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open scoped RealInnerProductSpace Quaternion
open MeasureTheory
open BlockAverages ColdStepAtMirrorFrames Interpolation BondIntegration ConvexObservables Estimates
section Law
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
private theorem integrable_of_continuousAt_closedBalls {ρ : ℝ} {μ : Measure (BondField ι)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ < ρ) {G : BondField ι → ℝ}
    (hG : ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContinuousAt G η) : Integrable G μ := by
  set CB : Set (BondField ι) := Set.pi Set.univ fun _ => Metric.closedBall 0 ρ with hCB
  have hmem (η) : η ∈ CB ↔ ∀ b, ‖η b‖ ≤ ρ := by simp [hCB, Set.mem_pi]
  have hcomp : IsCompact CB := isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ
  have hcont : ContinuousOn G CB := fun η h => (hG η ((hmem η).1 h)).continuousWithinAt
  have hon : IntegrableOn G CB μ := hcont.integrableOn_compact hcomp
  suffices hr : μ.restrict CB = μ by rwa [IntegrableOn, hr] at hon
  · apply Measure.restrict_eq_self_of_ae_mem
    exact Filter.Eventually.mono hμ fun η hη => (hmem η).2 fun b => (hη b).le
private theorem integral_dilation_score_eq_zero (hM : integrationByPartsAlongFieldStatement)
    (hL : normalizedBallLawIsProbabilityStatement) {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : ContDiff ℝ 1 Ψ) (b : ι) : Integrable (fun η : BondField ι =>
    bondPartialDeriv Ψ b η (η b) + ‖η b‖ * deriv p ‖η b‖ - 3) (normalizedBallLaw (cutoffFactor ρ p) Ψ) ∧ ∫ η,
    (bondPartialDeriv Ψ b η (η b) + ‖η b‖ * deriv p ‖η b‖ - 3) ∂(normalizedBallLaw (cutoffFactor ρ p) Ψ) = 0 := by
  obtain ⟨-, hmean, hiff, -⟩ := hL ι ρ p Ψ hρ hp hΨ.continuous
  have hzdiv (v : BondVector) : bondDivergence id v = 3 := by simp [bondDivergence, fderiv_id]
  obtain ⟨hi, he⟩ := hM ι ρ p Ψ (fun _ => 1) b id hρ hp hΨ (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_id)
  simp only [fieldScore, id_eq, radialCutoffSlope_self, hzdiv, one_mul] at hi he; refine ⟨(hiff _).2 hi, ?_⟩
  rw [hmean, ballExpectation, ← he]; simp [fieldDerivative, bondPartialDeriv]
end Law
open ResponseInTheExpansion.SumOfTerms (sum_cells_chord_indicator sum_linearBlockPart)
section
variable {F : BlockFrame}
-- Identity
private theorem sum_mask (hodd : Odd F.blockSide) (η : StepVariable (finiteCells F)) :
    ∑ Y ∈ finiteCells F, ColdHalfLaw.blockMask Y η = η := by
  classical
  funext b
  have hx := (Finset.mem_product.mp (Finset.mem_filter.mp ((Finset.mem_filter.mp b.2).1)).1).1
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ (BlockLines.enclosingCell_mem hodd hx)]
  · simp [ColdHalfLaw.blockMask]
  · intro Y _ hn; simp [ColdHalfLaw.blockMask, Ne.symm hn]
private theorem radial_exponent (hodd : Odd F.blockSide) (Q : ColdHalfLaw) (V : F.GaugeField F.top)
    (Ψ' : StepVariable (finiteCells F) → ℝ)
    (hagree : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < Q.ballRadius) → Ψ' η = Q.exponent V η)
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < Q.ballRadius)
    (hS : DifferentiableAt ℝ (fun ζ => Q.totalCost ζ V) η)
    (hJ : ∀ Y, DifferentiableAt ℝ (fun ζ => Q.correction Y ζ V) η) : ∑ b, bondPartialDeriv Ψ' b η (η b) =
      Q.coupling * fderiv ℝ (fun ζ => Q.totalCost ζ V) η η - ∑ Y ∈ finiteCells F, Q.correctionTerm Y η V := by
  classical
  have hev : Ψ' =ᶠ[nhds η] fun ζ => Q.coupling * (Q.totalCost ζ V - Q.totalCost 0 V) -
      ∑ Y ∈ finiteCells F, Q.correction Y ζ V := by
    filter_upwards [(_root_.YangMills.Construction.Interpolation.ObservableSizes.isOpen_bondBall Q.ballRadius).mem_nhds hη] with ζ hζ
    rw [hagree ζ hζ]
    have eg : ∀ c ∈ innerBonds (finiteCells F) F.top, c.1 ∈ finiteCells F := fun c hc =>
      BlockAverages.mem_sitesOfCells_top.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
    have ef := fun y (hy : y ∈ sitesOfCells (finiteCells F) F.depth) => BlockLines.enclosingCell_mem hodd hy
    simp only [ColdHalfLaw.exponent, familyLawExponent, interpolatedExponent, ColdHalfLaw.totalCost,
      ColdHalfLaw.correction, ColdHalfLaw.blockGapTerms, interpolatedBlockExpansion, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise_of_maps_to eg, Finset.sum_fiberwise_of_maps_to ef, sum_cells_chord_indicator hodd]
    ring
  have hd : HasFDerivAt (fun ζ => Q.coupling * (Q.totalCost ζ V - Q.totalCost 0 V) - ∑ Y ∈ finiteCells F,
    Q.correction Y ζ V) _ η := ((hS.hasFDerivAt.sub_const (Q.totalCost 0 V)).const_mul Q.coupling).sub
    (HasFDerivAt.fun_sum (u := finiteCells F) fun Y _ => (hJ Y).hasFDerivAt)
  have hu : ∑ b, bondVariation b (η b) = η := Finset.univ_sum_single η
  rw [show (∑ b, bondPartialDeriv Ψ' b η (η b)) = fderiv ℝ Ψ' η η by simp only [bondPartialDeriv, ← map_sum, hu]]
  simp only [hev.fderiv_eq, hd.fderiv, _root_.sub_apply,
    _root_.smul_apply, _root_.sum_apply, smul_eq_mul, ColdHalfLaw.correctionTerm]
private theorem dilationIdentity_of_smooth (hodd : Odd F.blockSide) (hM : integrationByPartsAlongFieldStatement)
    (hL : normalizedBallLawIsProbabilityStatement) (Q : ColdHalfLaw) (V : F.GaugeField F.top) (hx : 0 < Q.coupling)
    (hρ : 0 < Q.ballRadius) (hcut : IsCutoff Q.ballRadius Q.cutoff)
    (hb : ∀ Y (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
      ContDiffAt ℝ 1 (fun ζ => Q.blockCost Y ζ V) η)
    (hJ : ∀ Y (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
      ContDiffAt ℝ 1 (fun ζ => Q.correction Y ζ V) η)
    (hsum : ∀ η, ∑ Y ∈ finiteCells F, Q.blockCost Y η V = Q.totalCost η V)
    (hterms : ∀ Y : F.Cell, Integrable fun η =>
      (- Q.cutoffTerm Y η V + Q.correctionTerm Y η V - Q.slopeTerm Y η V) * ballDensity Q.radialWeight (Q.exponent V) η)
    (Ψ' : StepVariable (finiteCells F) → ℝ) (hΨ' : ContDiff ℝ 1 Ψ')
    (hagree : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < Q.ballRadius) → Ψ' η = Q.exponent V η) :
    Q.coupling * Q.expectation V (fun η => Q.totalCost η V - Q.totalCost 0 V) =
      3 / 2 * ((chordBonds (finiteCells F)).card : ℝ) + Q.coupling * ∑ Y ∈ finiteCells F, Q.dilationRemainder Y V := by
  have hS (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ Q.ballRadius) : HasFDerivAt (fun ζ => Q.totalCost ζ V)
        (∑ Y ∈ finiteCells F, fderiv ℝ (fun ζ => Q.blockCost Y ζ V) η) η := by
    simp_rw [← hsum]; exact HasFDerivAt.fun_sum fun Y _ => ((hb Y η hη).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨hprob, hmean, hiff, hae, -, -, -, -, -, -, -⟩ := hL _ Q.ballRadius Q.cutoff Ψ' hρ hcut hΨ'.continuous
  have hdens : ballDensity Q.radialWeight (Q.exponent V) = ballDensity (cutoffFactor Q.ballRadius Q.cutoff) Ψ' :=
    CutoffExpectation.density_congr (fun η hη => (hagree η hη).symm)
  have hQm (H : StepVariable (finiteCells F) → ℝ) :
      Q.expectation V H = ∫ η, H η ∂normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) Ψ' := by
    rw [hmean]
    show ballExpectation Q.radialWeight (Q.exponent V) H = _; unfold ballExpectation; rw [hdens]
  have ig (Y : F.Cell) : Integrable (fun η => - Q.cutoffTerm Y η V + Q.correctionTerm Y η V - Q.slopeTerm Y η V) (normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) Ψ') := by
    rw [hiff, ← hdens]; exact hterms Y
  have hsc := fun b => integral_dilation_score_eq_zero hM hL hρ hcut hΨ' b
  have hpt : ∀ᵐ η ∂normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) Ψ',
      ∑ Y ∈ finiteCells F, (- Q.cutoffTerm Y η V + Q.correctionTerm Y η V - Q.slopeTerm Y η V) =
        2 * Q.coupling * (Q.totalCost η V - Q.totalCost 0 V) - 3 * ((chordBonds (finiteCells F)).card : ℝ) -
          ∑ b, (bondPartialDeriv Ψ' b η (η b) + ‖η b‖ * deriv Q.cutoff ‖η b‖ - 3) := by
    filter_upwards [hae] with η hη
    have hcl (b) : ‖η b‖ ≤ Q.ballRadius := (hη b).le
    have e1 : ∑ Y ∈ finiteCells F, Q.cutoffTerm Y η V = ∑ b, ‖η b‖ * deriv Q.cutoff ‖η b‖ :=
      sum_cells_chord_indicator hodd fun b => ‖η b‖ * deriv Q.cutoff ‖η b‖
    have e4 : ∑ Y ∈ finiteCells F, Q.slopeTerm Y η V = Q.coupling * fderiv ℝ (fun ζ => Q.totalCost ζ V) η η -
          2 * (Q.coupling * (Q.totalCost η V - Q.totalCost 0 V)) := by
      have hs (ζ : StepVariable (finiteCells F)) (hζ : ∀ b, ‖ζ b‖ ≤ Q.ballRadius) :
          ∑ Y ∈ finiteCells F, fderiv ℝ (fun ξ => Q.blockCost Y ξ V) ζ η = fderiv ℝ (fun ξ => Q.totalCost ξ V) ζ η := by
        rw [(hS ζ hζ).fderiv, _root_.sum_apply]
      simp only [ColdHalfLaw.slopeTerm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hs η hcl, hs 0 (fun _ => by simp [hρ.le]), hsum,
        ← map_sum, sum_mask hodd]
      ring
    have ht := radial_exponent hodd Q V Ψ' hagree η hη
      (hS η hcl).differentiableAt (fun Y => (hJ Y η hcl).differentiableAt (by simp))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ht, e1, e4]
    simp; ring
  have icost : Integrable (fun η => Q.totalCost η V - Q.totalCost 0 V) (normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) Ψ') :=
    integrable_of_continuousAt_closedBalls hae fun η h => (hS η h).continuousAt.sub continuousAt_const
  have hg : ∑ Y ∈ finiteCells F, Q.expectation V (fun η => - Q.cutoffTerm Y η V + Q.correctionTerm Y η V -
    Q.slopeTerm Y η V) = 2 * Q.coupling * Q.expectation V (fun η => Q.totalCost η V - Q.totalCost 0 V) -
    3 * ((chordBonds (finiteCells F)).card : ℝ) := by
    simp only [hQm]; have h3 := icost.const_mul (2 * Q.coupling)
    rw [← integral_finsetSum _ fun Y _ => ig Y, integral_congr_ae hpt,
      integral_sub (h3.sub' (integrable_const _)) (integrable_finsetSum _ fun b _ => (hsc b).1), integral_sub h3
      (integrable_const _), integral_const_mul, integral_const, integral_finsetSum _ fun b _ => (hsc b).1]
    simp [fun b => (hsc b).2]
  unfold ColdHalfLaw.dilationRemainder; rw [← Finset.mul_sum, hg]
  field_simp; ring
end
theorem dilationIdentity_holds (hM : integrationByPartsAlongFieldStatement)
    (hL : normalizedBallLawIsProbabilityStatement) (hC : exponentConvexityStatement)
    (hK : ResponseInTheExpansion.costKernelBoundsStatement)
    (hBar : cutoffTermExpectationStatement) (hSlots : dilationSlotsStatement) : dilationIdentity := by
  obtain ⟨B, -, hKt⟩ := hK
  have h1 : EventuallyInParameters fun T => 2 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 2 1
  obtain ⟨_, -, hbar⟩ := hBar
  obtain ⟨_, _, -, -, hslots⟩ := hSlots
  have derivatives := hKt.and (h1.and (hbar.and hslots))
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and hC derivatives) ?_
  rintro T hDr ⟨hCv, hKt, ⟨h2, hy⟩, hbar, hslots⟩ t x f F V hst hrow
  have hfl : T.coupling ≤ x := hst.coupling_le; have hx : 0 < x := by linarith
  have hρ : 0 < T.ballRadius := div_pos hDr.σ_pos (by norm_num)
  obtain ⟨Ψ', K', hag, hconv, -⟩ := hCv t x f F V false 1 hfl hrow hst.torus hst.small_curvature zero_le_one le_rfl
  have hf6 (g : LocalFamily) := familyLawExponent_segmentEnd false T.a T.chainParams.ρA x (frameRadius x) g V
  rw [show segmentEnd false = 1 from rfl] at hf6
  obtain ⟨-, -, n, hn, hside⟩ := id hst.torus
  have hodd : Odd F.blockSide := hst.torus.1.symm ▸ hDr.odd_L
  refine dilationIdentity_of_smooth hodd hM hL (coldHalfLawAt T x f) V hx hρ hDr.cutoff ?_ ?_ ?_ ?_ Ψ'
    (hconv.smooth.of_le (by norm_num)) ?_
  · intro Y η hη
    exact (KernelSlots.contDiffAt_top_of_joint ((hKt t x f F V Y hst).1.smooth 0 ![] ![] η hη)).of_le (by norm_num)
  · exact fun Y => (hslots t x f F V Y hst).2.2
  · exact fun η => (sumCellSharesEqAction_holds F T.a _ V (zero_le_one.trans hDr.one_le_a) hodd (fun i => by rw [hn]; omega)).2
  · intro Y; have i₁ := (hbar t x f F V Y hst hrow).1
    obtain ⟨correction, slope, -⟩ := hslots t x f F V Y hst
    simpa only [sub_mul, add_mul, neg_mul] using! (i₁.neg.add correction.2.1).sub slope.2.1
  · intro η hη; rw [hag η hη]; exact (hf6 f η).symm
end YangMills.Construction.WeightedResponses
