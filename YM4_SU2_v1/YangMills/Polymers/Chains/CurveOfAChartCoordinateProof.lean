import YangMills.Minimizers.Chains.FactsOfTheLogarithm
import YangMills.Minimizers.Chains.LogarithmNearOne
import YangMills.Polymers.Frames.SitesOfABlock
open scoped Quaternion Topology
open NormedSpace
namespace YangMills.Construction.ExpShiftCurves
open BlockAverages QuaternionLog ColdStepAtMirrorFrames
theorem shiftCurves (h : ConjugatedExpLogSmooth) : ∃ K : ℝ, 0 < K ∧ ∀ w d : imaginaryQuaternions, ∃ η : ℝ →
    imaginaryQuaternions, AnalyticAt ℝ η 0 ∧ η 0 = 0 ∧ (∀ᶠ τ : ℝ in 𝓝 0, expUnit (η τ) * expUnit w =
    expUnit (w + τ • d)) ∧ (‖w‖ ≤ 1 → ‖deriv η 0 - d‖ ≤ K * ‖w‖ * ‖d‖ ∧ ‖deriv (deriv η) 0‖ ≤ K * ‖d‖ ^ 2) := by
  obtain ⟨Θ, U, C, hU, hC, hd, hs, he, h0, hb, hf, ha, hl⟩ := h
  refine ⟨C + 1, by positivity, fun w d => ?_⟩
  let D : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions := (d, 0, 0)
  let g : ℝ → imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions := fun τ => diagonalTriple w + τ • D
  have hg0 : g 0 = diagonalTriple w := by simp [g]
  have hgd (τ) : HasDerivAt g D τ := by
    simpa only [id, one_smul] using ((hasDerivAt_id τ).smul_const D).const_add (diagonalTriple w)
  have hgc : Filter.Tendsto g (𝓝 0) (𝓝 (diagonalTriple w)) := by
    have := (hgd 0).continuousAt.tendsto; rwa [hg0] at this
  have hUn : ∀ᶠ τ in 𝓝 (0 : ℝ), g τ ∈ U := hgc.eventually (hU.mem_nhds (hd w))
  have hcd : ∀ z ∈ U, ContDiffAt ℝ 3 Θ z := fun z hz => hs.contDiffAt (hU.mem_nhds hz)
  let η₁ : ℝ → imaginaryQuaternions := fun τ => Θ (g τ)
  have hg1 (τ) : (g τ).1 = w + τ • d := by simp [g, D, diagonalTriple]
  have hg2 (τ) : (g τ).2.1 = 0 := by simp [g, D, diagonalTriple]
  have hg3 (τ) : (g τ).2.2 = w := by simp [g, D, diagonalTriple]
  have hη₁0 : η₁ 0 = 0 := by simp only [η₁, hg0, h0]
  have hη₁e : ∀ᶠ τ in 𝓝 (0 : ℝ), expUnit (η₁ τ) * expUnit w = expUnit (w + τ • d) := by
    filter_upwards [hUn] with τ hτ
    simp only [η₁]; rw [he _ hτ, hg1, hg2, hg3, BlockAverages.expUnit_at_zero]; simp
  have hη₁d : deriv η₁ =ᶠ[𝓝 0] fun τ => fderiv ℝ Θ (g τ) D := by
    filter_upwards [hUn] with τ hτ
    have h1 : DifferentiableAt ℝ Θ (g τ) := (hcd _ hτ).differentiableAt (by norm_num)
    exact (h1.hasFDerivAt.comp_hasDerivAt τ (hgd τ)).deriv
  have hD2 : DifferentiableAt ℝ (fderiv ℝ Θ) (diagonalTriple w) := by
    have : ContDiffAt ℝ 2 (fderiv ℝ Θ) (diagonalTriple w) := (hcd _ (hd w)).fderiv_right (by norm_num)
    exact this.differentiableAt (by norm_num)
  have hη₁1 : deriv η₁ 0 = fderiv ℝ Θ (diagonalTriple w) D := by rw [hη₁d.eq_of_nhds, hg0]
  have hη₁2 : deriv (deriv η₁) 0 = fderiv ℝ (fderiv ℝ Θ) (diagonalTriple w) D D := by
    rw [hη₁d.deriv_eq]
    have h1 : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (g 0)) (g 0) := hg0.symm ▸ hD2.hasFDerivAt
    have h2 : HasDerivAt (fun τ => fderiv ℝ Θ (g τ)) (fderiv ℝ (fderiv ℝ Θ) (g 0) D) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := g) (l := fderiv ℝ Θ) 0 h1 (hgd 0)
    rw [(h2.clm_apply (hasDerivAt_const (0 : ℝ) D)).deriv, hg0]; simp
  have hnD : ‖D‖ = ‖d‖ := by simp [D, Prod.norm_def]
  have hga : AnalyticAt ℝ g 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hΘa : AnalyticAt ℝ Θ (g 0) := by rw [hg0]; exact ha w
  refine ⟨η₁, hΘa.comp hga, hη₁0, hη₁e, fun hw => ⟨?_, ?_⟩⟩
  · rw [hη₁1]; have h1 := hl w D hw
    have h2 : fderiv ℝ Θ 0 D = d := by rw [hf]; simp [D]
    rw [h2, hnD] at h1; exact h1.trans (by nlinarith [(show 0 ≤ ‖w‖ * ‖d‖ by positivity)])
  · rw [hη₁2]
    have h1 := (iteratedFDeriv ℝ 2 Θ (diagonalTriple w)).le_opNorm ![D, D]; rw [iteratedFDeriv_two_apply] at h1
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnD] at h1
    have h2 := hb w 2 hw (by norm_num)
    refine h1.trans ?_; nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖d‖ * ‖d‖)]
theorem expShiftCurve_of_conjugatedExpLogSmooth (h : ConjugatedExpLogSmooth) : ExpShiftCurve := by
  obtain ⟨K, hK, hc⟩ := shiftCurves h; refine ⟨K, 1, hK, one_pos, fun w d hw => ?_⟩
  obtain ⟨η, ha, hz, he, hb⟩ := hc w d; exact ⟨η, ha, hz, he, hb hw⟩
end YangMills.Construction.ExpShiftCurves
