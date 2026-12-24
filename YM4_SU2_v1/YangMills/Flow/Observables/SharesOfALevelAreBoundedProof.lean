import YangMills.Polymers.Chains.FlatTopCostsNothingProof
import YangMills.Flow.FreeEnergy.HaarMassOfASmallBallProof
import YangMills.Expansion.WilsonSharesAreACurvatureFamilyProof
import YangMills.Expansion.Observables.LocalChainAboveALevel
import YangMills.Flow.Observables.ImageOfOneAtABlockProof
namespace YangMills.Construction.ResponseInTheExpansion.StageMass
open scoped Quaternion
open MeasureTheory
open StepSettings TorusLumps TorusFields TorusFrame RenormalizationStepParameters HaarBalls BlockAverages
variable {n : ℕ} [NeZero n]
theorem norm_plaquette_word_sub_one_le {e : ℝ} (a b c d : UnitQuaternion)
    (ha : a ∈ closedBallAtOne e) (hb : b ∈ closedBallAtOne e) (hc : c ∈ closedBallAtOne e)
    (hd : d ∈ closedBallAtOne e) : ‖((a * b * c⁻¹ * d⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 4 * e := by
  have near (g h : UnitQuaternion) (hg : g ∈ closedBallAtOne e) (hh : h ∈ closedBallAtOne e) :
      ‖(g : ℍ[ℝ]) - h‖ ≤ e + e := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add hg (by rwa [norm_sub_rev]))
  rw [mul_assoc (a * b), ← mul_inv_rev, GaugeFixing.norm_mul_inv_sub_one]
  exact (ChartOverTop.coe_mul_sub_mul_le a d b c).trans
    ((add_le_add (near a d ha hd) (near b c hb hc)).trans_eq (by ring))
theorem lower_integral_nearOne {e b K : ℝ} (hb : 0 ≤ b) (hball : b ≤ (haarUnit (closedBallAtOne e)).toReal)
    (hK : 0 ≤ K) {F : TorusField n → ℝ} (hI : Integrable F (fieldHaar n)) (hpos : ∀ W, 0 ≤ F W) (hF : ∀ W, (∀ x i,
    W x i ∈ closedBallAtOne e) → K ≤ F W) : K * b ^ (4 * Fintype.card (TorusSite n)) ≤ ∫ W, F W ∂(fieldHaar n) := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hpos)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos)]
  let S := Set.univ.pi fun _ : TorusSite n => Set.univ.pi fun _ : Fin 4 => closedBallAtOne e
  have hc : MeasurableSet (closedBallAtOne e) := (isClosed_le ((continuous_subtypeVal.sub continuous_const).norm :
      Continuous fun g : UnitQuaternion => ‖(g : ℍ[ℝ]) - 1‖) continuous_const).measurableSet
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => hc
  have hmass : ENNReal.ofReal (b ^ (4 * Fintype.card (TorusSite n))) ≤ fieldHaar n S := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (fieldHaar n) S)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hb hball _).trans_eq ?_)
    simp only [S, fieldHaar, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, pow_mul]
  rw [ENNReal.ofReal_mul hK]
  refine (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ ENNReal.ofReal K)).trans ?_
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' hS fun W hW => ENNReal.ofReal_le_ofReal
    (hF W fun x i => Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hW x) i)).trans (setLIntegral_le_lintegral _ _)

theorem lower_of_log_expansion {n : ℕ} [NeZero n] {V V₀ x N e X E A : ℝ}
    {d : TorusSite n → ℝ} (hV : 0 < V) (hV₀ : 0 < V₀) (hx : 0 ≤ x)
    (hform : Real.log V - Real.log V₀ = -x * A + ∑ z, d z)
    (hd : ∀ z, |d z| ≤ E) (ha : A ≤ N * (5 * e) ^ 2 * (n : ℝ) ^ 4)
    (hscale : x * (N * (5 * e) ^ 2) = X) : V₀ * Real.exp (-((X + E) * (n : ℝ) ^ 4)) ≤ V := by
  have hsum : -(E * (n : ℝ) ^ 4) ≤ ∑ z, d z := by
    calc -(E * (n : ℝ) ^ 4) = ∑ _z : TorusSite n, -E := by simp [TorusSite, ZMod.card]; ring
         _ ≤ _ := Finset.sum_le_sum fun z _ => (abs_le.mp (hd z)).1
  have hact := mul_le_mul_of_nonneg_left ha hx; rw [← mul_assoc, hscale] at hact
  have hlog : Real.log V₀ - (X + E) * (n : ℝ) ^ 4 ≤ Real.log V := by nlinarith
  have h := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hV, Real.exp_sub, Real.exp_log hV₀, div_eq_mul_inv, ← Real.exp_neg] at h

end YangMills.Construction.ResponseInTheExpansion.StageMass
namespace YangMills.Construction.ResponseInTheExpansion
namespace LevelShares
private theorem isCurvatureFamily_mono {ℓ : TorusLumps.StepParameters} {C C' : ℝ} {f : TorusLumps.LocalDensity}
    (hf : TorusLumps.IsCurvatureFamily ℓ C f) (hCC : C ≤ C') : TorusLumps.IsCurvatureFamily ℓ C' f :=
  TorusLumps.IsCurvatureFamily.of_bounds (d := fun _ => C) (c := C)
    ⟨hf.smooth, hf.gauge, hf.translation⟩ hf.decay hf.local_density (fun _ => hCC) hCC

open TorusFields TorusLumps StepCosts ShareFamilies RenormalizationStepParameters

/-- Use one curvature bound for the Wilson shares and all their iterates.
The shares vanish on the flat field, so the centered bound controls their actual size. -/
private theorem sharesAtParameter (hW : WilsonSharesFormCurvatureFamily)
    (hS : LevelSharesFormCurvatureFamily) (hF : BlockAverages.flatTopVanishingStatement)
    {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ} (hy : T.floorMin ≤ y) : ∃ C : ℝ, 0 ≤
    C ∧ ∀ t : ℕ, IsCurvatureFamily (T.stepParameters y) C (levelShareFamily T.coupling T.side t) ∧ ∀ n
    [NeZero n], T.n₀ ≤ n → ∀ z : TorusSite n, levelShare T.coupling T.side t Finset.univ z (trivialField n) = 0 := by
  obtain ⟨C₀, hC₀, hW₀⟩ := hW (T.stepParameters y) (hT.fits y hy)
  refine ⟨max C₀ (weightGrowthSup T.rt T.n₁ * maxOfFirstFour T.N), le_max_of_le_left hC₀, ?_⟩
  rintro (_ | t)
  · refine ⟨isCurvatureFamily_mono hW₀ (le_max_left _ _), fun n _ _ z => ?_⟩
    simp [levelShare, plaquetteEnergy, holonomy_trivialField]
  · refine ⟨isCurvatureFamily_mono (hS T hT y hy t).1 (le_max_right _ _), fun n _ _ z => ?_⟩
    let F := torusFrame T.side t n
    exact (hF F T.coupling (cellsOfSites F (Finset.univ : Finset (TorusSite n)))
      (zero_le_one.trans hT.a_ge) hT.L_odd).2.2 _
end LevelShares

theorem levelSharesUniform (hW : ShareFamilies.WilsonSharesFormCurvatureFamily)
    (hS : ShareFamilies.LevelSharesFormCurvatureFamily)
    (hF : BlockAverages.flatTopVanishingStatement) : levelSharesUniformStatement := by
  refine @fun a _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, ?_⟩
  intro L _ _ T _ _ hD _ _ _ _; exact ⟨T.floorMin, fun y hy _ _ => LevelShares.sharesAtParameter hW hS hF hD hy⟩
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.LevelShares
open TorusFields TorusLumps BlockAverages StepCosts ShareFamilies

theorem levelShareBoundedContinuous_holds (hshares : LevelSharesFormCurvatureFamily) : LevelShareBoundedContinuous := by
  intro T hT y hy t n _ hn z
  obtain ⟨C, _, hC⟩ := ResponseInTheExpansion.LevelShares.sharesAtParameter
    (wilsonSharesFormCurvatureFamily_holds WeightedResponses.plaquetteEnergySmoothBound_holds)
    hshares (flatTopVanishing minimalChainExistence) hT hy
  obtain ⟨hF, hz⟩ := hC t
  have hn3 : 2 < n := lt_of_lt_of_le (by norm_num : 2 < 4096) (hT.n₀_ge.trans hn)
  refine ⟨C, fun W hW => ⟨?_, ?_⟩⟩
  · have hflat := TorusFields.isCold_trivialField_of_pos hT.σ_pos n
    have h := abs_centered_of_flat_comparison (hF.local_density n n hn hn z z W
      (trivialField n) 0 (by omega) (by omega) hW hflat)
    simpa only [centered, levelShareFamily, dite_eq_right (NeZero.ne n), hz n hn z,
      sub_zero, StepParameters.weight_zero, div_one] using h
  · have hs := ImaginaryCoords.continuousAt_of_contDiffThreeAt (hF.smooth n hn z W hW)
    change ContinuousAt (fun U => levelShareFamily T.coupling T.side t n z U) W at hs
    simpa only [levelShareFamily, dite_eq_right (NeZero.ne n)] using hs
end YangMills.Construction.LevelShares
