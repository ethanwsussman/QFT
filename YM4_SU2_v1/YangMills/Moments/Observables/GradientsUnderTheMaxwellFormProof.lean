import YangMills.Moments.Correlations.ExactSquareOfAStepProof
import YangMills.Moments.Correlations.MaxwellFormOfTheBareLevelProof
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open scoped Quaternion Topology
open Filter
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages FrameTransfer LumpContours ColdStepAtMirrorFrames TorusFields WeightedResponses
namespace MaxwellGradients
open SingleColourFields
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem tendsto_min_one_sub_cos_div_sq (κ m : ℝ) (hm : 0 < m) :
    Tendsto (fun τ : ℝ => min (2 * (1 - Real.cos (τ * κ))) m / τ ^ 2) (𝓝[≠] 0) (𝓝 (κ ^ 2)) := by
  have h1 : Tendsto (fun τ : ℝ => 2 * (1 - Real.cos (τ * κ)) / τ ^ 2) (𝓝[≠] 0) (𝓝 ((2 * κ ^ 2) / 2)) := by
    simpa only [← mul_div_assoc] using (Calculus.tendsto_one_sub_cos_mul_div_sq κ).const_mul 2
  rw [show (2 * κ ^ 2) / 2 = κ ^ 2 by ring] at h1; refine h1.congr' ?_
  have h0 := (show Continuous fun τ : ℝ => 2 * (1 - Real.cos (τ * κ)) from by fun_prop).tendsto 0
  simp only [zero_mul, Real.cos_zero, sub_self, mul_zero] at h0
  filter_upwards [(show ∀ᶠ τ in 𝓝[≠] (0 : ℝ), 2 * (1 - Real.cos (τ * κ)) < m from
    (h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hm))] with τ hτ
  rw [min_eq_left hτ.le]
private theorem hessian_lower_bound {Φ : E → ℝ} (h : ContDiffAt ℝ 2 Φ 0) (h0 : Φ 0 = 0) (hnn : ∀ σ, 0 ≤ Φ σ)
    (A : E) {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (c m : ℝ) (hm : 0 < m) (hc : ∀ τ : ℝ, c * ∑ p ∈ P,
    min (2 * (1 - Real.cos (τ * κ p))) m ≤ Φ (τ • A)) : 2 * c * ∑ p ∈ P, κ p ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) 0 A A := by
  have hmin : IsLocalMin Φ 0 := Eventually.of_forall fun σ => by rw [h0]; exact hnn σ
  have hz : fderiv ℝ Φ 0 = 0 := hmin.fderiv_eq_zero
  have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => Φ (t • A)) (fderiv ℝ Φ (τ • A) A) τ := by
    filter_upwards [(Calculus.tendsto_smul_line_zero A).eventually
      (LineCalculus.eventually_differentiable h)] with τ hτ
    exact hτ.hasFDerivAt.comp_hasDerivAt τ (by simpa using (hasDerivAt_id τ).smul_const A)
  have hr := Calculus.tendsto_div_sq_of_deriv_zero h1 (Calculus.hasDerivAt_fderiv_apply_smul_line h A A)
    (by simp [h0]) (by simp [hz])
  have hl : Tendsto (fun τ : ℝ => c * ∑ p ∈ P, min (2 * (1 - Real.cos (τ * κ p))) m / τ ^ 2) (𝓝[≠] 0) (𝓝
    (c * ∑ p ∈ P, κ p ^ 2)) := (tendsto_finsetSum P fun p _ => tendsto_min_one_sub_cos_div_sq (κ p) m hm).const_mul c
  suffices hle : c * ∑ p ∈ P, κ p ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) 0 A A / 2 by linarith
  · refine le_of_tendsto_of_tendsto' hl hr fun τ => ?_
    rw [← Finset.sum_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (hc τ) (sq_nonneg τ)
end Calculus
variable {n : ℕ} [NeZero n]
private theorem maxwell_bounds_upper {Tb : RenormalizationStepParameters.ParameterAssignment} (hD : Tb.Admissible)
    (t : ℕ) (hn : 64 ≤ n) : ∀ A : TorusBond n → ℝ, 2 * Tb.coercivity * ∑ p ∈ plaquettesIn
    (Finset.univ : Finset (TorusSite n)), curl A p ^ 2 ≤ maxwellForm Tb.coupling Tb.side (t + 1) A A := by
  have hm : ∀ k, (torusFrame Tb.side t n).period (torusFrame Tb.side t n).top k = n := TorusFrame.period_torusFrame
  have ha : 0 ≤ Tb.coupling := by linarith [hD.a_ge]
  have hodd : Odd (torusFrame Tb.side t n).blockSide := hD.L_odd
  have hamb : IsAdmissibleAmbient (torusFrame Tb.side t n) := Or.inr fun _ => hn
  obtain ⟨P, -, hA⟩ := MomentLaw.admissibleMaxwellStep Tb hD t n hn
  have hcut := (P.cut_action Tb.coupling ha Tb.side hD.L_odd n
    (torusFrame Tb.side t n) rfl (fun _ => rfl)).1 Finset.univ
  intro A; have hL : (0 : ℝ) < Tb.side := by exact_mod_cast hD.L_odd.pos
  change ContDiffAt ℝ 2 (fun σ : TorusBond n → ℝ =>
    actionAtLevel Tb.coupling Tb.side (t + 1) Finset.univ (singleColourField σ)) 0 at hA
  rw [maxwellForm_singleColour_hessian hA]
  refine hessian_lower_bound hA ?_ ?_ A _ (fun p => curl A p) Tb.coercivity
    ((Tb.side : ℝ) ^ (-4 : ℤ)) (by positivity) ?_
  · rw [singleColourField_zero]
    exact (flatTopVanishing minimalChainExistence (torusFrame Tb.side t n) Tb.coupling
      (cellsOfSites (torusFrame Tb.side t n) (Finset.univ : Finset (TorusSite n))) ha hodd).2.1 (torusFrame Tb.side t n).top
  · exact fun σ => (minimalChainExistence (torusFrame Tb.side t n) Tb.coupling _ ha).2.1 _ _
  · intro τ; let σ := τ • A
    have h := (hD.coercive (torusFrame Tb.side t n) rfl hamb (torusFrame Tb.side t n).top le_rfl).2
      (cellsOfSites (torusFrame Tb.side t n) (Finset.univ : Finset (TorusSite n)))
      (readAtLevel (torusFrame Tb.side t n) (torusFrame Tb.side t n).top (singleColourField σ))
    rw [hcut] at h; refine le_trans (le_of_eq ?_) h; congr 1
    refine Eq.trans ?_ (sum_cutPlaquettes_truncated hm Finset.univ
      (singleColourField σ) ((Tb.side : ℝ) ^ (-4 : ℤ))).symm
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [TorusFields.curvature, sq_norm_unitQuaternion_sub_one, holonomy_singleColourField, coe_colourRotation,
      colourPlane_re, (WeightedResponses.curl_smul τ A p : curl σ (p.1, p.2.1, p.2.2) = τ * curl A p)]
end MaxwellGradients

/-- Both the Gaussian energy estimate and the response on closed forms use these bounds. -/
theorem scaleFlowBounds {T : RenormalizationStepParameters.ParameterAssignment} (hD : T.Admissible)
    {n₀ : ℕ} (h₀ : 64 ≤ n₀) : MomentLaw.ChainMinimum.ScaleFlowBounds T.coupling T.coercivity T.side n₀ := by
  have bare (m : ℕ) [NeZero m] (A : TorusBond m → ℝ) : maxwellForm T.coupling T.side 0 A A =
        ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), curl A p ^ 2 := by
    simpa only [sq] using MomentMethod.bareMaxwellForm_holds T.coupling T.side m A A
  refine ⟨one_pos.trans_le hD.a_ge, hD.cK_pos, hD.L_odd.pos, ?_, bare, ?_⟩
  · intro u n _ hn W B; obtain ⟨P, hf, hc⟩ := MomentLaw.admissibleMaxwellStep T hD u n (h₀.trans hn)
    exact (P.quadraticMinimum hf hc B).1 W
  rintro (_ | t) n _ hn
  · intro A; rw [bare]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [hD.cK_le])
  · exact MaxwellGradients.maxwell_bounds_upper hD t (h₀.trans hn)
end YangMills.Construction.ResponseInTheExpansion
