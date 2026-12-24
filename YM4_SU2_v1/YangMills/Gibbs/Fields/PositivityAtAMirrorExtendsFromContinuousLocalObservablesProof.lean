import YangMills.Gibbs.Fields.ApproximationInTheQuadraticMeanByFunctionsOfFinitelyManyBondsProof
import YangMills.Gibbs.Fields.ReflectionsOfOneFamily
open MeasureTheory Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace YangMills.Construction.InfiniteLattice
open NormalFamilies
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} in
private theorem tendsto_reflected_product {s : X → X} (hs : MeasurePreserving s ν ν) {F : X → ℂ} {G : ℕ → X → ℂ}
    (hF : MemLp F 2 ν) (hG : ∀ k, MemLp (G k) 2 ν) (hlim : Tendsto (fun k => eLpNorm (F - G k) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, conj (G k (s x)) * G k x ∂ν) atTop (𝓝 (∫ x, conj (F (s x)) * F x ∂ν)) := by
  have inner_eq {H : X → ℂ} (hH : MemLp H 2 ν) :
      inner ℂ (Lp.compMeasurePreserving s hs (hH.toLp H)) (hH.toLp H) = ∫ x, conj (H (s x)) * H x ∂ν := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hH.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hH.toLp H) hs,
      hs.quasiMeasurePreserving.ae hH.coeFn_toLp] with x e1 e2 e3
    rw [e1, e2, Function.comp_apply, e3]; simp [RCLike.inner_apply, mul_comm]
  have hconv : Tendsto (fun k => (hG k).toLp (G k)) atTop (𝓝 (hF.toLp F)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']; exact hlim.congr fun k => eLpNorm_sub_comm F (G k) 2 ν
  have hc := (((show Continuous (Lp.compMeasurePreserving s hs : Lp ℂ 2 ν → Lp ℂ 2 ν) from
    (Lp.isometry_compMeasurePreserving hs).continuous).tendsto _).comp hconv).inner (𝕜 := ℂ) hconv
  simpa only [Function.comp_def, inner_eq] using hc

def ReflectionPositivityExtendsFromLocal : Prop := ∀ (P : NormalLevelPair 1)
    (ν : Measure (GaugeField 1)), IsProbabilityMeasure ν → IsSymmetricUnder ν P.reflectSymmetry →
    (∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1, 0 ≤ stateEval ν (P.conjReflectObservable F * F)) →
    ∀ F, (F ∈ halfSpaceObservables 1 P.normal P.level 1 ∨ F ∈ halfSpaceObservables 1 P.normal P.level (-1)) →
    0 ≤ stateEval ν (P.conjReflectObservable F * F)
theorem reflectionPositivityExtendsFromLocal_holds (hApprox : ∀ μ : GibbsAtFixedSpacing.BorelProb 1,
      GibbsAtFixedSpacing.QuadraticMeanApproximation.RegionMeasurableApproximable μ)
    (hident : ReflectionIdentities.Statement) :
    ReflectionPositivityExtendsFromLocal := fun P ν hν hsymm hpos F hF => by
  have : IsProbabilityMeasure ν := hν
  have hupper (G) (hG : G ∈ halfSpaceObservables 1 P.normal P.level 1) :
      0 ≤ stateEval ν (P.conjReflectObservable G * G) := by
    obtain ⟨B, hB, hlim⟩ := hApprox ⟨ν, hν⟩ (NormalFamilies.closedHalfSpace P.normal P.level 1) G ⟨hG.2, hG.1.2⟩
    refine ge_of_tendsto' (tendsto_reflected_product hsymm.measurePreserving (hG.1.memLp 2 ν)
      (G := B) (fun k => (hB k).1.memLp 2 ν) hlim) fun k => ?_
    obtain ⟨hb, hl, hm, hc⟩ := hB k; exact hpos (B k) ⟨⟨hb, hm⟩, hb, hl, hc⟩
  rcases hF with hF | hF
  · exact hupper F hF
  · obtain ⟨hF', heq⟩ := hident P F hF; rw [heq, mul_comm]; exact hupper _ hF'
end YangMills.Construction.InfiniteLattice
