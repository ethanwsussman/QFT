import YangMills.Polymers.Observables.CurvatureOnTheBareTorus
import YangMills.Response.Observables.ResponseOfAStep
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.WeightedResponses YangMills.Construction.TorusFields YangMills.Construction.StepSettings YangMills.Construction.StepGas YangMills.Construction.BlockAverages
section SupportMoments
variable {n : ℕ} [NeZero n]
def meanSiteScore {Ω : Type} (s : Ω → ℝ) (B Y : Finset (TorusSite n)) (ω : Y → Ω) : ℝ :=
  1 + (B.card : ℝ)⁻¹ * ∑ y ∈ B, siteScore s Y ω y

omit [NeZero n] in
theorem one_le_meanSiteScore_of_nonneg {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) (B Y : Finset (TorusSite n))
    (ω : Y → Ω) : 1 ≤ meanSiteScore s B Y ω := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun y _ => WeightedResponses.siteScore_nonneg_of_nonneg hs Y ω y))
open Classical in
def weightSupportSites (L t : ℕ) [NeZero L] (n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide L t n)) :
    Finset (TorusSite n) := Finset.univ.filter fun y => ∃ p, IsPlaquetteAt L t y p ∧ h p ≠ 0
private theorem bareSiteResponse_trivialField {m : ℕ} [NeZero m] (y : TorusSite m) (h : PlaquetteWeight m) :
    siteResponse y (trivialField m) h = 0 := by
  simp [siteResponse, plaquetteEnergyOf, plaquetteEnergy, holonomy, trivialField, Quaternion.re_one]
theorem sum_centeredSiteResponse_eq_curvatureObservable (L : ℕ) [NeZero L] {m : ℕ} [NeZero m] (h : PlaquetteWeight m)
    (W : TorusField m) : ∑ y ∈ weightSupportSites L 0 m h, (siteResponse y W h - siteResponse y (trivialField m) h) =
      curvatureObservable h W := by
  classical
  simp_rw [bareSiteResponse_trivialField, sub_zero]
  rw [← sum_siteResponse_eq_curvatureObservable]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  rw [siteResponse_congr_on_support L y W h 0 (fun p hp => by
    by_contra! hn
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hn⟩))]
  simp [siteResponse]
variable {R : StepSetup} (A : ResponseSetup R)
def supportResponseSum (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    CaseFunction R n := fun W Yt ωt _ b => ∑ y ∈ weightSupportSites R.params.side R.depth
    (n * R.params.side) f, centeredHullResponse A.cold A.hull (n * R.params.side) y W Yt ωt f +
    R.params.coupling / 2 * A.coeff * ∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
    blockMean R.params.side (R.depth + 1) n Y f * blockBondScores W V b Y
def centeredSupportResponse (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    CaseFunction R n := fun W Yt ωt bad b => supportResponseSum A V f W Yt ωt bad b -
    caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f)
end SupportMoments
end YangMills.Construction.ResponseInTheExpansion
end
