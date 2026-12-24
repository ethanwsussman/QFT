import YangMills.Expansion.Bounds.TiltOfTheImageProof
import YangMills.Response.Contours.ColdExpansionOfFourDensitiesProofForm
noncomputable section
namespace YangMills.Construction.TorusLumps.SumOfFourCurvature
open scoped Quaternion Topology
open BlockAverages TorusFields
variable {n : ℕ}
variable {ℓ : StepParameters} {h : LocalDensity}
theorem isCurvatureFamily_sumOfFour (h2 : PotentialSumsFinite) (hF : ℓ.Admissible) {Cs CE ε e x : ℝ}
    {u s τ g : LocalDensity} (hCs : 0 ≤ Cs) (hCE : 0 ≤ CE) (hε : 0 ≤ ε) (he : 0 ≤ e) (hx : 0 < x)
    (H : ExpansionDensityBounds ℓ Cs CE ε e x u s τ g) : IsCurvatureFamily ℓ (2 * 2 * Cs * weightGrowthSup ℓ.rt ℓ.n₁ +
    ℓ.E + ℓ.E₃ + CE * x ^ (-(1 / 2 : ℝ)) * weightGrowthSup ℓ.rt ℓ.n₁ + 2 * 2 * ε + e) (sumOfFour u s τ g) := by
  obtain ⟨hadm, hd, hl⟩ := DensityExpansion.sumOfFour_bounds hF hCs hCE hε hx.le H
  have hG : 0 ≤ weightGrowthSup ℓ.rt ℓ.n₁ := le_trans zero_le_one (h2 ℓ.rt ℓ.n₁ hF.rt_pos hF.n₁_pos).2.2.2.2.2.2
  have bound {E : ℝ} (h : E ≤ ℓ.E + ℓ.E₃) : DensityExpansion.fourDensityBound ℓ Cs CE ε e x E ≤ 2 * 2 * Cs *
    weightGrowthSup ℓ.rt ℓ.n₁ + ℓ.E + ℓ.E₃ + CE * x ^ (-(1 / 2 : ℝ)) * weightGrowthSup ℓ.rt ℓ.n₁ + 2 * 2 * ε + e := by
    unfold DensityExpansion.fourDensityBound; linarith [mul_nonneg hCs hG, hF.E_pos, hF.E₃_pos]
  exact IsCurvatureFamily.of_bounds
    (d := fun k => DensityExpansion.fourDensityBound ℓ Cs CE ε e x (if k = 3 then ℓ.E₃ else ℓ.E))
    (c := DensityExpansion.fourDensityBound ℓ Cs CE ε e x ℓ.E) hadm hd hl
    (fun _ => bound (by split <;> linarith [hF.E_pos, hF.E₃_pos]))
    (bound (le_add_of_nonneg_right hF.E₃_pos.le))
open RunningCouplingSlope.StepDensityIsLocal (tendsto_mul_exp_neg pairComparison_of_localComparison
  hasLimitSecondDeriv_of_pairComparison)
theorem abs_secondDerivLimit_le (hF : ℓ.Admissible) (hL : HasLimitSecondDeriv h) {e : ℕ → ℕ → ℝ}
    (D : DerivDecay ℓ h e) (c c' : LatticeBond) (X X' : imaginaryQuaternions) :
    |secondDerivLimit h c c' X X'| ≤ ‖X‖ * ‖X'‖ * e 2 (bondPairDiam c c') := by
  refine AbelianSecondOrder.bound_of_flat_limit hF one_pos c c' X X' (h := h) (e := e 2) ?_ ?_
  · simpa only [Nat.one_mul] using! hL.tendsto_secondDerivLimit c c' X X'
  · intro n _ hn _ U V hU hV
    exact D n hn 0 (trivialField n) (SharedProofs.trivialField_isCold hF.σ_pos n) 2 ![bondFrom 0 c, bondFrom 0 c'] ![U, V]
      (by norm_num) (by norm_num) (ClusterExpansionOfAStep.areUnitVectors_pair hU hV)
theorem curvatureCoefficientOfSum_holds (h1 : InvariantFamilyCurvatureForm) (h2 : PotentialSumsFinite) :
    CurvatureCoefficientOfSum := fun ℓ hF Cs CE ε e x u s τ g hCs hCE hε he hx H Ls hcar hfl => by
  have hσ := hF.σ_pos; have hn₀ := hF.n₀_ge
  obtain ⟨sB, sG, -, -, -, sG0, -⟩ := h2 ℓ.rt ℓ.n₁ hF.rt_pos hF.n₁_pos
  have Lu : HasLimitSecondDeriv u := hasLimitSecondDeriv_of_pairComparison
    (tendsto_mul_exp_neg (c := ℓ.rt / 2 ^ 9) (div_pos hF.rt_pos (by norm_num)) Cs)
    (pairComparison_of_localComparison hσ H.local_u)
  obtain ⟨hT, b₀, hb₀⟩ := h1 ℓ hF _ _ (isCurvatureFamily_sumOfFour h2 hF hCs hCE hε he hx H) hcar
  have hLf : HasLimitSecondDeriv (sumOfFour u s τ g) := fun c c' X X' => ⟨_, hT c c' X X'⟩
  have hsum0 := hb₀ unitPlaneCurvature unitPlaneCurvature FamilyNorms.unitPlaneCurvature_antisymm
    FamilyNorms.unitPlaneCurvature_antisymm
  rw [FamilyNorms.curvaturePairing_unitPlane, mul_one] at hsum0
  have hnum : curvatureCoefficient (sumOfFour u s τ g) = b₀ := hsum0.tsum_eq
  have bu : ∀ cc, ‖limitFormTerm u unitPlaneCurvature unitPlaneCurvature cc‖ ≤
      Cs * (potentialNorm cc.1 * potentialNorm cc.2 * Real.exp (-(ℓ.rt / 2 ^ 6 * bondPairDiam cc.1 cc.2))) := by
    rintro ⟨c, c'⟩
    have := abs_secondDerivLimit_le hF Lu H.decay_u c c'
      (linearPotential unitPlaneCurvature c) (linearPotential unitPlaneCurvature c')
    rw [Real.norm_eq_abs]; refine this.trans (le_of_eq ?_)
    simp only [potentialNorm]; ring
  have su := (sB.hasSum.mul_left Cs); have Su := Summable.of_norm_bounded su.summable bu
  have nu : |curvatureCoefficient u| ≤ Cs * potentialDecaySum ℓ.rt := tsum_of_norm_bounded su bu
  obtain ⟨v, hv, hvb⟩ := H.flat_s quaternionI 0 1 FamilyNorms.norm_quaternionI (by decide)
  have hs : HasSum (limitFormTerm s unitPlaneCurvature unitPlaneCurvature) v := hv
  -- Bound the combined frame and gas contribution.
  have err : |b₀ - curvatureCoefficient u - v| ≤ (ε + e) * potentialWeightSum ℓ.rt ℓ.n₁ := by
    have hr := (hsum0.sub Su.hasSum).sub hs
    rw [← Real.norm_eq_abs, potentialWeightSum]
    refine (hr.norm_le_of_bounded (sG.hasSum.mul_left (ε + e)) ?_).trans
      (mul_le_mul_of_nonneg_left (by unfold potentialWeightSum at sG0; linarith)
        (add_nonneg hε he))
    rintro ⟨c, c'⟩; let X := linearPotential unitPlaneCurvature c
    let X' := linearPotential unitPlaneCurvature c'; rw [Real.norm_eq_abs]
    have eq : (ε + e) * (potentialNorm c * potentialNorm c' / expansionWeight ℓ.rt ℓ.n₁ (bondPairDiam c c')) =
        ‖X‖ * ‖X'‖ * ((ε + e) / ℓ.weight (bondPairDiam c c')) := by
      unfold X X' potentialNorm StepParameters.weight expansionWeight StepParameters.weightRate; ring
    rw [eq]
    refine AbelianSecondOrder.bound_of_flat_limit hF one_pos c c' X X'
      (h := fun n y W => τ n y W + g n y W) (e := fun m => (ε + e) / ℓ.weight m) ?_ ?_
    · refine (((hT c c' X X').sub (Lu.tendsto_secondDerivLimit c c' X X')).sub
        (Ls.tendsto_secondDerivLimit c c' X X')).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with n hn
      haveI : NeZero n := ⟨by omega⟩
      have hc := SharedProofs.trivialField_isCold hσ n
      rw [Nat.one_mul]; simp only [flatSecondDeriv]
      rw [DensityExpansion.mixedDeriv_sumOfFour (k := 2) 0 (trivialField n) _ _ (by norm_num)
          (H.admissible_u.smooth n hn 0 _ hc) (H.admissible_s.smooth n hn 0 _ hc)
          (H.admissible_τ.smooth n hn 0 _ hc) (H.admissible_g.smooth n hn 0 _ hc),
        DensityExpansion.mixedDeriv_add (k := 2) (τ n 0) (g n 0) _ _ _ (by norm_num)
          (H.admissible_τ.smooth n hn 0 _ hc 2 _ _) (H.admissible_g.smooth n hn 0 _ hc 2 _ _)]
      ring
    · intro n _ hn _ U V hU hV; have hc := SharedProofs.trivialField_isCold hσ n
      rw [flatSecondDeriv, add_div, DensityExpansion.mixedDeriv_add (k := 2) (τ n 0) (g n 0) _ _ _
        (by norm_num) (H.admissible_τ.smooth n hn 0 _ hc 2 _ _) (H.admissible_g.smooth n hn 0 _ hc 2 _ _)]
      exact (abs_add_le _ _).trans (add_le_add
        (H.decay_τ n hn 0 _ hc 2 _ _ (by norm_num) (by norm_num) (ClusterExpansionOfAStep.areUnitVectors_pair hU hV))
        (H.decay_g n hn 0 _ hc 2 _ _ (by norm_num) (by norm_num) (ClusterExpansionOfAStep.areUnitVectors_pair hU hV)))
  have diff : |b₀ - curvatureCoefficient u| ≤ CE * x ^ (-(1 / 2 : ℝ)) + (ε + e) * potentialWeightSum ℓ.rt ℓ.n₁ := by
    linarith only [hvb, err, abs_sub_abs_le_abs_sub (b₀ - curvatureCoefficient u) v]
  refine hnum.symm ▸ ⟨⟨hLf, hb₀⟩, ?_, diff⟩; unfold baseConstant
  linarith only [nu, diff.trans hfl, abs_sub_abs_le_abs_sub b₀ (curvatureCoefficient u)]
end YangMills.Construction.TorusLumps.SumOfFourCurvature
end

namespace YangMills.Construction.ClusterExpansionOfAStep.ColdStepDensities
open scoped Quaternion Topology
variable {ℓ : TorusLumps.StepParameters}
theorem torusDecayFactor_eq_weight (hn : ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ)) (m : ℕ) :
    BlockAverages.torusDecayFactor ℓ.side (ℓ.rt / 2 ^ 10) (m : ℝ) = ℓ.weight m := by
  unfold BlockAverages.torusDecayFactor TorusLumps.StepParameters.weight
    TorusLumps.StepParameters.weightRate
  rw [hn]
variable {n : ℕ}
open BlockAverages ColdStepAtMirrorFrames TorusLumps TorusFields in
theorem flatLimit_on_tori (hA : TorusLumps.TopFamilyOnTori) (hF : ℓ.Admissible) (t : ℕ)
    {s : TopLevelFamily} {B : ℝ} (h : HasBoundedFlatLimitForm ℓ.side t s B) :
    HasLimitSecondDeriv (densityOfTopFamily ℓ.side t s) ∧
    ∀ (X : imaginaryQuaternions) (μ ν : Fin 4), ‖X‖ = 1 → μ < ν → ∃ v : ℝ,
      HasSum (limitFormTerm (densityOfTopFamily ℓ.side t s) (planeCurvature X μ ν) (planeCurvature X μ ν)) v ∧
        |v| ≤ B := by
  obtain ⟨q, hq, hb⟩ := h
  obtain ⟨-, -, -, -, ls⟩ := hA ℓ hF t ℓ.threshold s le_rfl
  have ht (c c' : LatticeBond) (X X' : imaginaryQuaternions) : Filter.Tendsto (fun n =>
      mixedDeriv (densityOfTopFamily ℓ.side t s n 0) (trivialField n)
        ![bondFrom 0 c, bondFrom 0 c'] ![X, X']) Filter.atTop (𝓝 (q c c' X X')) := by
    refine (hq c c' X X').congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with n hn using (ls c c' X X' n hn).symm
  refine ⟨fun c c' X X' => ⟨_, ht c c' X X'⟩, fun X μ ν hX hμν => ?_⟩
  obtain ⟨v, hv, hvb⟩ := hb X μ ν hX hμν
  have hterm : limitFormTerm (densityOfTopFamily ℓ.side t s) (planeCurvature X μ ν) (planeCurvature X μ ν) =
      fun e => q e.1 e.2 (linearPotential (planeCurvature X μ ν) e.1)
        (linearPotential (planeCurvature X μ ν) e.2) := funext fun e => (ht e.1 e.2 _ _).limUnder_eq
  exact ⟨v, hterm.symm ▸ hv, hvb⟩
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight YangMills.Construction.BlockAverages.torusDecayFactor in
theorem expansionDensityBoundsOfColdStep_holds (hA : TorusLumps.TopFamilyOnTori) :
    ExpansionDensityBoundsOfColdStep := fun ℓ hF hn t a ρA ρ lam x δ₂ Ct Cs CE e₀ p f u s τ g he₀ hS hg => by
  have hσ := hF.σ_pos
  have hle : ℓ.threshold ≤ 9 / 8 * ℓ.threshold := by linarith
  have hw : ∀ m : ℕ, BlockAverages.torusDecayFactor ℓ.side (ℓ.rt / 2 ^ 10) (m : ℝ) = ℓ.weight m :=
    torusDecayFactor_eq_weight hn
  obtain ⟨pu, du, cu, -, lu⟩ := hA ℓ hF t (9 / 8 * ℓ.threshold) u hle
  obtain ⟨ps, ds, -, cs, -⟩ := hA ℓ hF t (9 / 8 * ℓ.threshold) s hle
  obtain ⟨pτ, dτ, cτ, -, -⟩ := hA ℓ hF t (9 / 8 * ℓ.threshold) τ hle
  have hgp : TorusLumps.IsAdmissibleDensity ℓ g := ⟨hg.smooth, hg.gauge, hg.translation⟩
  obtain ⟨hs, hb⟩ := flatLimit_on_tori hA hF t hS.flat_limit
  refine ⟨hs, pu hS.localDensity_u, ps hS.localDensity_s, pτ hS.localDensity_τ, hgp,
    du _ hS.derivDecay_u, cu _ hS.localOnTori_u, ?_, ?_, hb, ?_, ?_, ?_, ?_⟩
  · simpa only [hw] using ds _ hS.derivDecay_s
  · simpa only [hw] using cs _ hS.localOnTori_s
  · simpa only [hw] using dτ _ hS.derivDecay_τ
  · simpa only [hw] using cτ _ hS.localOnTori_τ
  · intro n _ hn y V hV k c X h1 h3 hX
    exact (hg.decay n hn y V hV k c X h1 h3 hX).trans (div_le_div_of_nonneg_right (by linarith) (WilsonExpansion.weight_pos ℓ _).le)
  · have h1 := TorusLumps.DensityExpansion.localComparison_centered
      (e := fun m => e₀ / ℓ.weight m) hσ hg.local_density (fun m => div_nonneg he₀ (WilsonExpansion.weight_pos ℓ m).le)
    intro n n' _ _ hn hn' y y' W W' m h2 h3 hW hW' hAg k b X hk hb hX
    refine (h1 n n' hn hn' y y' W W' m h2 h3 hW hW' hAg k b X hk hb hX).trans (le_of_eq ?_)
    beta_reduce
    rw [mul_div_assoc]
end YangMills.Construction.ClusterExpansionOfAStep.ColdStepDensities
