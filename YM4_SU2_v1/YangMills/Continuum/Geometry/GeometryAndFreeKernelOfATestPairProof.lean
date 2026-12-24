import YangMills.Continuum.Tests.TensorBumps
import YangMills.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof
import YangMills.Gibbs.Reflection.IsometriesCentringTuplesAndTheTwoFunctionals
import YangMills.Gibbs.Reflection.SpaceOfConfigurationsAndPlaquetteEnergiesAtOneCutoff
import YangMills.Gibbs.Coordinates.WilsonMeasureIsometryInvarianceProof
open MeasureTheory Set
namespace YangMills.Construction
open TorusMetric PeriodicLattice TestFunctions
namespace TestPairs
section Separation
variable {G : Type*} [AddCommGroup G] {n : G → ℝ}
theorem le_of_infDist_ge {A B : Set G} {d : ℝ} (hd : 0 < d) (h : ENNReal.ofReal d ≤ ⨅ a ∈ A,
    ⨅ b ∈ B, ENNReal.ofReal (n (a - b))) {a b : G} (ha : a ∈ A) (hb : b ∈ B) : d ≤ n (a - b) := by
  have h1 : ENNReal.ofReal d ≤ ENNReal.ofReal (n (a - b)) := h.trans ((iInf₂_le a ha).trans (iInf₂_le b hb))
  exact Or.elim (ENNReal.ofReal_le_ofReal_iff'.mp h1) (fun h2 => h2) (fun h2 => absurd hd (not_lt.mpr h2))
end Separation

/-- The singularity is outside the product of the two supports. Truncating the
distance there gives a continuous integrand, positive at the two centers. -/
theorem inverseEighthKernel_pos {f g : (Fin 4 → ℝ) → ℝ} {x y : Fin 4 → ℝ} {d : ℝ}
    (hd : 0 < d) (cf : Continuous f) (cg : Continuous g) (kf : HasCompactSupport f) (kg : HasCompactSupport g)
    (nf : ∀ u, 0 ≤ f u) (ng : ∀ v, 0 ≤ g v) (fx : f x = 1) (gy : g y = 1)
    (sep : ∀ u ∈ tsupport f, ∀ v ∈ tsupport g, d ≤ euclidNormVec (u - v)) : 0 < inverseEighthKernel f g := by
  let r := fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => max d (euclidNormVec (z.1 - z.2))
  have hr z : 0 < r z := hd.trans_le (le_max_left _ _)
  have cr : Continuous r := continuous_const.max
    (SeparatedTuples.continuous_euclidNormVec.comp (continuous_fst.sub continuous_snd))
  let K := fun z => f z.1 * g z.2 * r z ^ (-8 : ℤ)
  have hK : Continuous K := ((cf.comp continuous_fst).mul (cg.comp continuous_snd)).mul
    (cr.zpow₀ _ fun z => Or.inl (hr z).ne')
  have hc : HasCompactSupport K := by
    apply HasCompactSupport.of_support_subset_isCompact (kf.isCompact.prod kg.isCompact)
    exact @fun z hz => ⟨subset_tsupport _ (fun h => hz (by simp [K, h])),
      subset_tsupport _ (fun h => hz (by simp [K, h]))⟩
  have heq : inverseEighthKernel f g = ∫ z, K z := by
    change (∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * g z.2 * euclidNormVec (z.1 - z.2) ^ (-8 : ℤ)) = _
    apply integral_congr_ae; filter_upwards with z
    by_cases hf : f z.1 = 0
    · simp [K, hf]
    by_cases hg : g z.2 = 0
    · simp [K, hg]
    simp only [K, r, max_eq_right (sep _ (subset_tsupport _ hf) _ (subset_tsupport _ hg))]
  rw [heq]
  exact hK.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (x, y)) hc
    (fun z => mul_nonneg (mul_nonneg (nf _) (ng _)) (zpow_pos (hr z) _).le) (by simp [K, fx, gy, (hr (x, y)).ne'])

end TestPairs
end YangMills.Construction
