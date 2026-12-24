import YangMills.Foundations.Analysis.FactorialGrowth
import YangMills.Response.Fields.PeriodicGibbsLimits
import YangMills.Moments.Model.TheTopAtTheExpansion
import YangMills.Flow.ObservableOffTheFacesIsInTheCellProof
import YangMills.Gibbs.Reflection.ApproximationWithALimitOnEveryTupleIsBoundedProof
import YangMills.Expansion.Correlations.TheInequalityAtEveryDatum
import YangMills.Gibbs.Chessboard.BoundByMultipleReflectionsProof
import YangMills.Gibbs.MeansAndValuesOfACellFunction
open MeasureTheory Filter
namespace YangMills.Construction.SystemOfAdmissibleConstants
open YangMills.Construction.ChessboardTori YangMills.Construction.ReflectedCopies
open YangMills.Construction.InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergy)
private theorem two_le_K_of_side_le_one {S : ChessboardSetup} (c : GridCell S) (hc : c.side ≤ 1) :
    2 ≤ (S.K : ℕ) := Decidable.byContradiction fun hK => by
  have hK1 : (S.K : ℕ) = 1 := by
    have := S.K.pos; omega
  have hL := S.one_lt_factor
  have ha : S.mesh = (S.L : ℝ)⁻¹ := by simp [ChessboardSetup.mesh, PeriodicLattice.meshSize, hK1]
  have hs : S.mesh ≤ c.grid.cellSide / (S.L : ℝ) ^ 2 := c.hasAdmissibleSide.2
  have hc' : c.grid.cellSide ≤ 1 := hc
  rw [ha, le_div_iff₀ (by positivity)] at hs
  suffices h1 : (S.L : ℝ)⁻¹ * (S.L : ℝ) ^ 2 = S.L by linarith
  · field_simp
private theorem two_mul_copyBound_le {A b A' M l : ℝ} (hA' : 0 ≤ A') (hM : 1 ≤ M) (hl : 0 < l)
    (hsize : copySize A b l (l / 4) ≤ A' / (l / 4)) (f : AmbientSpace → ℝ) :
    2 * copyBound A b l (l / 4) f ≤ 8 * A' * l⁻¹ * TestFunctions.sharpNormR4 M f := by
  have hlip := ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.lipConstR4_nonneg f
  have hρ : 0 < l / 4 := by positivity
  have hnorm0 : 0 ≤ radiusNorm (l / 4) f := le_max_of_le_right (mul_nonneg (le_min zero_le_one hρ.le) hlip)
  have hnorm : radiusNorm (l / 4) f ≤ TestFunctions.sharpNormR4 M f :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) hlip)
  have hq : copyBound A b l (l / 4) f ≤ A' / (l / 4) * TestFunctions.sharpNormR4 M f :=
    mul_le_mul hsize hnorm hnorm0 (by positivity)
  refine (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp; ring
variable {D : ChessboardTori.ChessboardSetup}
private theorem timeStep_sideMultiple (c : ChessboardTori.GridCell D) :
    InfiniteLattice.timeStep c.sideMultiple = c.timeStep 1 := by
  apply Subtype.ext
  change (Pi.single InfiniteLattice.timeAxis c.side : AmbientSpace) =
    (((1 : ℤ) : ℝ) * c.side) • (Pi.single InfiniteLattice.timeAxis 1 : AmbientSpace)
  rw [Int.cast_one, one_mul, ← Pi.single_smul', smul_eq_mul, mul_one]
end YangMills.Construction.SystemOfAdmissibleConstants

open Filter MeasureTheory Set
namespace YangMills.Construction.TotalDensities
open TestFunctions SystemsWithFiveBounds
open InfiniteLattice (localObsAbove periodicGibbsSet reflectionSeminorm smearedEnergyCumulant smearedEnergy timeConj)
open ReflectionsAndOneInsertion (complexSmeared)
private theorem moment_le (Ccum R d : ℝ) (hC : 0 < Ccum) (hR : 0 < R) (hd : 0 < d) (n : ℕ) :
    (Ccum * (1 + R) ^ 4 * ((n : ℝ) / min d 1) ^ 5) ^ n ≤
      (Real.exp 5 * Ccum * max 1 (d ^ (-((5 : ℕ) : ℤ))) * (1 + R) ^ 4) ^ n * (n.factorial : ℝ) ^ (5 : ℝ) := by
  have h := FactorialGrowth.scaled_pow_le Ccum ((1 + R) ^ 4) hC.le (by positivity) (lt_min hd one_pos) n 5
  rw [FactorialGrowth.truncated_zpow_neg d hd 5] at h
  rwa [show (n.factorial : ℝ) ^ (5 : ℝ) = (n.factorial : ℝ) ^ 5 by exact_mod_cast Real.rpow_natCast (n.factorial : ℝ) 5]
private noncomputable def windowConstants (C CI : ℝ) : BoundConstants where
  aStar := Real.exp 5 * C
  sepExponent := 5
  ballConst R := (1 + R) ^ 4
  factorialExponent := 5
  insertionConst := CI
  insertionExponent := 1
  insertionRadiusRatio := 1 / 4
private theorem windowConstants_admissible {C CI : ℝ} (hC : 0 < C)
    (hI : 0 ≤ CI) : (windowConstants C CI).Admissible where
  aStar_pos := mul_pos (Real.exp_pos 5) hC
  ballConst_pos R hR := by show 0 < (1 + R) ^ 4; positivity
  factorialExponent_nonneg := by show (0 : ℝ) ≤ 5; norm_num
  insertionConst_nonneg := hI
  insertionExponent_nonneg := zero_le_one
  insertionRadiusRatio_mem := by show (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 4); norm_num
open RenormalizationStepParameters LimitTheorem SeparatedTuples
/-- At each sufficiently small coupling, the actual bounded runs obey
the window estimates with one set of constants for all cutoffs. -/
def BoundsOnRuns (T : ParameterAssignment) (y : ℝ) : Prop := ForSmallCoupling fun g => ∃ hL hpos hmem N, BoundsHoldAt
    ⟨T.side, hL, 1, le_rfl, TotalDensitySystem.BoundedPair (T.stepParameters y) (2 * T.B) g, hpos, hmem⟩ N
open SystemOfAdmissibleConstants TrajectoryData
theorem boundsOnRuns (hG : TotalDensitiesGiveASystem.ResponseParametersToAdmissibleParameters)
    (hD : CouplingFlow.FlowEstimateExists) (hcol : MultipleReflections.CellObservableBetweenHalfSpaces)
    (hP : SmallTorusCopies.copyInequalityForAdmissibleFlows) (hMV : AdmissibleConstants.CellFunctionMeanBounds)
    (hS : ReflectedCopies.CopySizeSmallRadius.Statement) (hK : AdmissibleConstants.CumulantConditionsOfInequality)
    (hLim : InfiniteLattice.TorusWeakLimitsArePeriodicGibbs) : HoldsAtAdmissibleParameters BoundsOnRuns := by
  unfold SmallTorusCopies.copyInequalityForAdmissibleFlows at hP
  refine HoldsAtAdmissibleParameters.mono (HoldsAtAdmissibleParameters.and (hG _ hP)
    (trajectoryData_at_admissibleSchedules hD)) fun T y hT ⟨hcopy, D, hFit⟩ => ?_
  refine ⟨D.floorStar, fun g _ hfloor => ?_⟩
  have hLs : Conventions.IsAdmissibleBlockingFactor T.side := ⟨hT.L_odd, le_trans (by norm_num) hT.L_ge⟩
  obtain ⟨A, b, hA, hb, hI⟩ := hcopy _ (room_of_floorStar hFit hfloor)
  have hineq : SeparatedMoments.CopyInequalityOnRelation T.side (fun K β => β ∈ D.boundedRuns K g) A b :=
    fun E hE hE2 hβ => hI E hE ⟨hE2, hβ.1, hβ.2⟩
  have hA0 := zero_le_one.trans hA; have hb0 := zero_le_one.trans hb
  obtain ⟨A', hA', hsz⟩ := hS A b hA0 hb0
  have hy : 8 ≤ y := hFit.errorMargin.floor_ge.trans_eq hFit.errorMargin.floor_eq
  have hpos (K : ℕ+) (β : ℝ) (hp : β ∈ D.boundedRuns K g) : 0 < β := by
    have hβ : y ≤ β := hp.1 0 (Nat.zero_le _); exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (hy.trans hβ)
  have hcl := hK T.side (fun K β => β ∈ D.boundedRuns K g) A b 1 hLs hpos hA hb le_rfl hineq
  let C := AdmissibleConstants.cumulantConstant T.side A b
  have hCpos : 0 < C := by
    have hside : 0 < (T.side : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 13) hLs.2
    exact mul_pos two_pos (lt_max_iff.mpr (Or.inr (by positivity)))
  refine ⟨hLs, hpos, fun K β hp ν h => (hLim T.side K hLs K.pos β (hpos K β hp)) h,
    windowConstants C (8 * A'),
    { admissible_constants := windowConstants_admissible hCpos (mul_nonneg (by norm_num) hA')
      ball_le := ?_
      insertion_le := ?_ }⟩
  · intro K β hp ν hν n hn R d hR hd f hf hs hsep
    obtain ⟨hc, hm⟩ := hcl K β hp ν hν n hn R d hR hd f hf hs hsep
    have hbnd := moment_le C R d hCpos hR hd n
    have hprod := Finset.prod_nonneg (s := Finset.univ) (fun i _ => sharpNormR4_nonneg 1 (f i))
    exact ⟨fun hn₂ => (hc hn₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbnd (by positivity)) hprod),
      fun ν' hν' => (hm ν' hν').trans (mul_le_mul_of_nonneg_right hbnd hprod)⟩
  · intro S hSL hp c f hf hs hc ρ hρ ν hν P hP Q hQ
    have hI' := hineq S hSL (two_le_K_of_side_le_one c hc) hp
    have hs' : tsupport f ⊆ TestFunctions.closedBallR4 c.centre (c.side / 4) := by
      rwa [show c.side / 4 = 1 / 4 * c.side by ring]
    have hcell := hMV S A b hA0 hb0 hI' c (c.side / 4) f (ReflectedCopies.supportedInCell_quarter c hf hs') ν hν
    have hl : 0 < c.side := c.grid.cellSide_pos
    have hq := two_mul_copyBound_le hA' (le_refl (1 : ℝ)) hl
      (hsz c.side (c.side / 4) hl hc (by positivity) (by linarith)) f
    have ht : c.baseTime = c.baseLevel := Subtype.ext c.baseLevel_coe.symm; rw [ht] at hP hQ ⊢
    have h1 := ChessboardTori.MultipleReflectionBound.insertion_of_uniform_bound hcol hρ c hc
      _ hcell.1 (fun r hr => (hcell.2 r hr).trans hq) P hP Q hQ
    rw [timeStep_sideMultiple] at h1
    have hmean : (∫ V, complexSmeared S f V ∂ν) = (↑(∫ U, smearedEnergy f U ∂ν) : ℂ) := integral_ofReal
    rw [hmean]; simpa only [windowConstants, Real.rpow_neg_one] using! h1
end YangMills.Construction.TotalDensities
