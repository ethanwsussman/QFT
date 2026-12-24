import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBoundProof
import YangMills.Response.Frames.SumsOverTheSitesOfATorus
import YangMills.Flow.Coupling.ActionOnTheFibreUnderAGaugeFunctionProof
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter
open scoped Quaternion
namespace YangMills.Construction.RunningCouplingSlope
open Matrices Tower BlockAverages ColdStepAtMirrorFrames
open TorusFields (TorusField TorusSite trivialField readAtLevel torusFrame)
namespace MinimizersFormOneGaugeOrbit
-- Quaternions
private abbrev qmat (q : ℍ[ℝ]) : ComplexMatrix2 := SoftAverages.quaternionToMatrix q
theorem qmat_smul (r : ℝ) (q : ℍ[ℝ]) : qmat (r • q) = (r : ℂ) • qmat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SoftAverages.quaternionToMatrix] <;> ring
private theorem coe_unit_inv (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (g : ℍ[ℝ]) := rfl
private theorem traceDefect_qmat (q : ℍ[ℝ]) : traceDefect (qmat q) = 1 - q.re := by
  simp [qmat, traceDefect, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace, Matrix.trace_fin_two,
    SoftAverages.quaternionToMatrix, Complex.mul_re]
  ring
private theorem half_fullTrace_qmat (q : ℍ[ℝ]) : (1 / 2) * (ComplexMatrix2.fullTrace (qmat q)).re = q.re := by
  simp [ComplexMatrix2.fullTrace, Matrix.trace_fin_two, SoftAverages.quaternionToMatrix]; ring
theorem _root_.YangMills.SharedProofs.sqrt_det_qmat (m : ℍ[ℝ]) : (Matrix.det (qmat m)) ^ (1 / 2 : ℂ) = ((‖m‖ : ℝ) : ℂ) := by
  rw [ClusterExpansionOfAStep.det_quaternionToMatrix, Quaternion.normSq_eq_norm_mul_self]
  have h0 := norm_nonneg m
  rw [(show (((‖m‖ * ‖m‖ : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (((‖m‖ * ‖m‖) ^ (1 / 2 : ℝ) : ℝ) : ℂ) from by
    rw [Complex.ofReal_cpow (by positivity)]
    norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul_self h0]
section Coordinates
variable {L n k : ℕ}
abbrev coordSite (j : ℕ) (z : Fin 4 → ℤ) : Vertex L n k j := FrameEdges.coordSite (PeriodicLattice.levelDepth k j) z
theorem field_ext_of_forward {j : ℕ} {A B : Edge L n k j → ComplexMatrix2} (hA : A ∈ fieldSpace L n k j)
    (hB : B ∈ fieldSpace L n k j) (h : ∀ z μ, A (PeriodicLattice.Bond.forwardFrom (coordSite j z) μ) =
    B (PeriodicLattice.Bond.forwardFrom (coordSite j z) μ)) : A = B := by
  refine eq_of_positive_values_eq (fun b => hA.2 b (Set.mem_univ _))
    (fun b => hB.2 b (Set.mem_univ _)) (funext fun b => ?_)
  obtain ⟨z, μ, hz⟩ := forward_of_positive b
  change A b.1 = B b.1; rw [hz]; exact h z μ
end Coordinates
section Compatible
variable {L n k : ℕ} {F : BlockFrame}
structure Compatible (F : BlockFrame) (L n k J : ℕ) : Prop where
  blockSide_eq : F.blockSide = L
  le_top : J ≤ F.top
  le_levels : J ≤ k
  period_eq : ∀ j, j ≤ J → ∀ i, F.period j i = 2 * L ^ (n + (k - j))
  extent_pos : ∀ i, 0 < F.extent i
def Represents (F : BlockFrame) (j : ℕ) (C : Edge L n k j → ComplexMatrix2) (Y : F.GaugeField j) : Prop :=
  ∀ (z : Fin 4 → ℤ) (μ : Fin 4),
    C (PeriodicLattice.Bond.forwardFrom (coordSite j z) μ) = qmat ((Y (siteOfCoords j z) μ : UnitQuaternion) : ℍ[ℝ])
theorem exists_field_of_frame
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {J : ℕ} (hT : Compatible F L n k J)
    {j : ℕ} (hj : j ≤ J) (Y : F.GaugeField j) : ∃ C ∈ fieldSpace L n k j, Represents F j C Y := by
  have hjk := hj.trans hT.le_levels
  let e := FrameEdges.positiveEdgeEquiv hL hn hjk (hT.period_eq j hj)
  refine ⟨fieldOfPositiveValues fun c => qmat ((Y (e.symm c).1 (e.symm c).2 : UnitQuaternion) : ℍ[ℝ]),
    FibreActionProof.fieldOfPositiveValues_mem_fieldSpace
      (fun c => ClusterExpansionOfAStep.quaternionToMatrix_mem_specialUnitary _)
      (RealLinearMaps.orientationThroughTop hL hn j hjk), @fun z μ => ?_⟩
  have hp := TrivialFieldSmoothingStep.forwardFrom_pos (coordSite (L := L) (n := n) (k := k) j z) μ
  have he : e (siteOfCoords j z, μ) = ⟨_, hp⟩ := Subtype.ext (congrArg (fun x => PeriodicLattice.Bond.forwardFrom x μ)
    (FrameEdges.liftSite_siteOfCoords hL.pos hjk (hT.period_eq j hj) z))
  simp only [fieldOfPositiveValues, dif_pos hp, ← he, e.symm_apply_apply]
theorem contourMean_of_represents (hP : ContourMeanMatchesFrame) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {J : ℕ} (hT : Compatible F L n k J) {j : ℕ} (hj : j + 1 ≤ J) {A : Edge L n k j → ComplexMatrix2}
    (hA : A ∈ fieldSpace L n k j) {Y : F.GaugeField j} (hR : Represents F j A Y) (z : Fin 4 → ℤ) (μ : Fin 4) :
    contourMean A (PeriodicLattice.Bond.forwardFrom (coordSite (j + 1) z) μ) =
    qmat (_root_.YangMills.Construction.BlockAverages.contourAverage Y (siteOfCoords (j + 1) z, μ)) := by
  exact hP L hL n k j hn (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hT.le_levels) F hT.blockSide_eq
    (lt_of_lt_of_le (Nat.lt_of_succ_le hj) hT.le_top) Y A hA hR z μ
private theorem meanRadius_of_contourMean {j : ℕ} {A : Edge L n k j → ComplexMatrix2}
    {c : Edge L n k (j + 1)} {m : ℍ[ℝ]} (hm : contourMean A c = qmat m) : meanRadius A c = ((‖m‖ : ℝ) : ℂ) := by
  simp only [meanRadius, hm]; exact SharedProofs.sqrt_det_qmat m
theorem normalizedMean_of_contourMean {j : ℕ} {A : Edge L n k j → ComplexMatrix2}
    {c : Edge L n k (j + 1)} {m : ℍ[ℝ]} (hm : contourMean A c = qmat m) (h0 : m ≠ 0) :
    normalizedMean A c = qmat ((⟨‖m‖⁻¹ • m, BlockAverages.smul_inv_norm_mem_unitary m h0⟩ : UnitQuaternion) : ℍ[ℝ]) := by
  show (meanRadius A c)⁻¹ • contourMean A c = qmat (‖m‖⁻¹ • m); rw [meanRadius_of_contourMean hm, hm, qmat_smul]
  push_cast; rfl
private theorem cost_term_eq {j : ℕ} {A : Edge L n k j → ComplexMatrix2} {c : Edge L n k (j + 1)}
    {m : ℍ[ℝ]} (hm : contourMean A c = qmat m) (g : UnitQuaternion) : (meanRadius A c).re *
    traceDefect (qmat (g : ℍ[ℝ]) * (normalizedMean A c)⁻¹) = ‖m‖ - (m * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by
  rw [meanRadius_of_contourMean hm, Complex.ofReal_re]
  open Classical in rcases Decidable.em (m = 0) with rfl | h0
  · simp
  · have hn0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [normalizedMean_of_contourMean hm h0, DeltaSharedProofs.quaternionToMatrix_inv,
      ← SoftAverages.quaternionToMatrix_mul, traceDefect_qmat, coe_unit_inv, coe_unit_inv,
      ← Quaternion.inner_def m, real_inner_comm (g : ℍ[ℝ]) m, Quaternion.inner_def]
    show ‖m‖ * (1 - ((g : ℍ[ℝ]) * star (‖m‖⁻¹ • m)).re) = _
    have hs (r : ℝ) (p q : ℍ[ℝ]) : (p * star (r • q)).re = r * (p * star q).re := by simp
    rw [hs]; field_simp
theorem sum_eq_finsum {α β : Type*} (s : Finset α) (f : α → ℝ) (g : β → ℝ) (φ : ↥s → β)
    (hφ : Function.Bijective φ) (h : ∀ a : ↥s, f a = g (φ a)) : ∑ a ∈ s, f a = ∑ᶠ b, g b := by
  rw [← finsum_comp_equiv (Equiv.ofBijective φ hφ), finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun a _ => h a
def fitCost {j : ℕ} (A : Edge L n k j → ComplexMatrix2) (B : Edge L n k (j + 1) → ComplexMatrix2) : ℝ :=
  ∑ᶠ c : PositiveEdge L n k (j + 1), (meanRadius A c.1).re * traceDefect (B c.1 * (normalizedMean A c.1)⁻¹)
theorem sum_edges (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {J : ℕ} (hT : Compatible F L n k J)
    {j : ℕ} (hj : j ≤ J) (f : F.Site j × Fin 4 → ℝ) (g : Edge L n k j → ℝ) (h : ∀ b, f b = g (edgeOfCoords j b)) :
    ∑ b ∈ innerBonds (finiteCells F) j, f b = ∑ᶠ c : PositiveEdge L n k j, g c.1 := by
  let e := FrameEdges.positiveEdgeEquiv hL hn (hj.trans hT.le_levels) (hT.period_eq j hj)
  refine sum_eq_finsum _ _ _ (fun b => e b.1) ⟨fun _ _ he => Subtype.ext (e.injective he), ?_⟩ fun b => h b.1
  have hodd : Odd F.blockSide := hT.blockSide_eq ▸ hL.1
  exact fun c => ⟨⟨e.symm c, FibreHessianSteps.mem_innerBonds_all hodd hT.extent_pos (j := j) _⟩, e.apply_symm_apply c⟩
theorem sum_blockFit_eq (hP : ContourMeanMatchesFrame) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {J : ℕ} (hT : Compatible F L n k J) {j : ℕ} (hj : j + 1 ≤ J)
    {A : Edge L n k j → ComplexMatrix2} (hA : A ∈ fieldSpace L n k j) {B : Edge L n k (j + 1) → ComplexMatrix2}
    {Y : F.GaugeField j} {Y' : F.GaugeField (j + 1)} (hR : Represents F j A Y)
    (hR' : Represents F (j + 1) B Y') : ∑ c ∈ innerBonds (finiteCells F) (j + 1), blockFit Y Y' c = fitCost A B := by
  refine sum_edges hL hn hT hj (blockFit Y Y')
    (fun c => (meanRadius A c).re * traceDefect (B c * (normalizedMean A c)⁻¹)) ?_
  rintro ⟨x, μ⟩; have h1 := contourMean_of_represents hP hL hn hT hj hA hR (siteCoords x) μ
  have h2 := hR' (siteCoords x) μ; rw [BlockAverages.siteOfCoords_siteCoords] at h1 h2
  change blockFit Y Y' (x, μ) = (meanRadius A _).re *
    traceDefect (B (PeriodicLattice.Bond.forwardFrom (coordSite (j + 1) (siteCoords x)) μ) * _)
  erw [h2, cost_term_eq h1] <;> rfl
end Compatible
section MinimalAction
variable {L n k : ℕ} {F G : BlockFrame}
theorem Compatible.mono {J J' : ℕ} (hT : Compatible F L n k J) (h : J' ≤ J) : Compatible F L n k J' :=
  ⟨hT.blockSide_eq, h.trans hT.le_top, h.trans hT.le_levels, fun j hj => hT.period_eq j (hj.trans h), hT.extent_pos⟩
theorem wilsonAction_of_represents (hL : Conventions.IsAdmissibleBlockingFactor L) {J : ℕ} (hT : Compatible F L n k J)
    {A : Edge L n k 0 → ComplexMatrix2} (hA : A ∈ fieldSpace L n k 0) {Y : F.GaugeField 0}
    (hR : Represents F 0 A Y) : BlockAverages.wilsonAction (finiteCells F) Y = Tower.plaquetteAction L n k A := by
  have hodd : Odd F.blockSide := hT.blockSide_eq ▸ hL.1
  have hs := fun x : F.Site 0 => mem_allSites hodd hT.extent_pos (Nat.zero_le _) x
  have hk0 : 0 ≤ k := Nat.zero_le _
  have hper := hT.period_eq 0 (Nat.zero_le J)
  have hmem := FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites hs
  unfold BlockAverages.wilsonAction Tower.plaquetteAction PeriodicLattice.wilsonAction
  refine sum_eq_finsum _ _ _ (fun q => ⟨coordSite 0 (siteCoords q.1.1), q.1.2.1, q.1.2.2,
    (Finset.mem_filter.mp q.2).2.1⟩) ⟨?_, ?_⟩ ?_
  · intro p q h
    exact Subtype.ext (Prod.ext (FrameEdges.liftSite_injective (n := n) hL.1.pos hk0 hper
      (congrArg PeriodicLattice.Plaquette.origin h))
      (Prod.ext (congrArg PeriodicLattice.Plaquette.firstAxis h) (congrArg PeriodicLattice.Plaquette.secondAxis h)))
  · rintro ⟨b, μ, ν, h⟩; obtain ⟨x, rfl⟩ := FrameEdges.liftSite_surjective (n := n) hL.1.pos hk0 hper b
    exact ⟨⟨(x, μ, ν), (hmem _).mpr h⟩, rfl⟩
  · rintro ⟨⟨x, μ, ν⟩, hp⟩
    have hf (y : F.Site 0) (ρ : Fin 4) :
        A (PeriodicLattice.Bond.forwardFrom (FrameEdges.liftSite 0 y) ρ) = qmat ((Y y ρ : UnitQuaternion) : ℍ[ℝ]) := by
      have h := hR (siteCoords y) ρ; rwa [BlockAverages.siteOfCoords_siteCoords] at h
    have hst := FrameEdges.liftSite_add (n := n) hL.pos hk0 hper x
    change 1 - ((BlockAverages.plaquetteHolonomy Y (x, μ, ν) : UnitQuaternion) : ℍ[ℝ]).re =
      PeriodicLattice.plaquetteCost A ⟨FrameEdges.liftSite 0 x, μ, ν, (Finset.mem_filter.mp hp).2.1⟩
    simp only [PeriodicLattice.plaquetteCost, PeriodicLattice.plaquetteHolonomy,
      PeriodicLattice.Plaquette.boundaryBonds, PeriodicLattice.pathHolonomy, List.map, List.prod_cons,
      List.prod_nil, mul_one]
    rw [hA.2 _ (Set.mem_univ _), hA.2 _ (Set.mem_univ _), ← hst ν, ← hst μ, hf, hf, hf, hf, PatchCurls.plaquetteHolonomy_eq,
      DeltaSharedProofs.quaternionToMatrix_inv, DeltaSharedProofs.quaternionToMatrix_inv]
    simp only [Submonoid.coe_mul, SoftAverages.quaternionToMatrix_mul, mul_assoc]
    rw [← SoftAverages.quaternionToMatrix_mul, ← SoftAverages.quaternionToMatrix_mul, ← SoftAverages.quaternionToMatrix_mul, half_fullTrace_qmat]
private theorem sharePeriods_of_compatible (hL : Conventions.IsAdmissibleBlockingFactor L)
    {J : ℕ} (hF : Compatible F L n k J) (hG : Compatible G L n k J) : SharePeriods F G J :=
  ⟨hF.blockSide_eq.trans hG.blockSide_eq.symm, by rw [hF.blockSide_eq]; exact hL.1,
    hF.extent_pos, hG.extent_pos, hF.le_top, hG.le_top,
    fun j hj i => (hF.period_eq j hj i).trans (hG.period_eq j hj i).symm⟩
private theorem transfer_eq_of_represents {j : ℕ} {A : Edge L n k j → ComplexMatrix2} {Y : F.GaugeField j}
    {Y' : G.GaugeField j} (hR : Represents F j A Y) (hR' : Represents G j A Y') : transferField G Y = Y' := by
  funext x i; apply Subtype.ext; apply ClusterExpansionOfAStep.quaternionToMatrix_injective
  change qmat ((Y (siteOfCoords j (siteCoords x)) i : UnitQuaternion) : ℍ[ℝ]) = _
  rw [← hR, hR', BlockAverages.siteOfCoords_siteCoords]
theorem minimalAction_eq_of_represents (hL : Conventions.IsAdmissibleBlockingFactor L)
    {a : ℝ} {J j : ℕ} (hF : Compatible F L n k J) (hG : Compatible G L n k J) (hj : j ≤ J)
    {A : Edge L n k j → ComplexMatrix2} {Y : F.GaugeField j} {Y' : G.GaugeField j} (hR : Represents F j A Y)
    (hR' : Represents G j A Y') : minimalAction a (finiteCells F) j Y = minimalAction a (finiteCells G) j Y' := by
  exact ((minimalActionTransfer F G J a (sharePeriods_of_compatible hL hF hG)).1 j Y hj).trans
    (congrArg (minimalAction a (finiteCells G) j) (transfer_eq_of_represents hR hR'))
def partialAction (a : ℝ) (C : (j : ℕ) → Edge L n k j → ComplexMatrix2) (j : ℕ) : ℝ :=
  Tower.plaquetteAction L n k (C 0) + a * ∑ i ∈ Finset.range j, fitCost (C i) (C (i + 1))
end MinimalAction
section ChainPoints
variable {L n k : ℕ} {G : BlockFrame}
private theorem levelField_succ_apply (X : ChainPoint L n k) {j : ℕ} (hj : j < k) (c : PositiveEdge L n k (j + 1)) :
    levelField X (j + 1) c.1 = X.noise ⟨j, hj⟩ c * normalizedMean (levelField X j) c.1 := by
  rw [levelField, dif_pos hj]; simp only [fieldOfPositiveValues, dif_pos c.2]
private theorem chainCost_eq {X : ChainPoint L n k} (hX : IsCompactValued X) {j : ℕ} (hj : j < k) :
    ∑ᶠ c : PositiveEdge L n k (j + 1), (meanRadius (levelField X j) c.1).re * traceDefect (X.noise ⟨j, hj⟩ c) =
      fitCost (levelField X j) (levelField X (j + 1)) := finsum_congr fun c => by
  have hd := FibreActionProof.isUnit_det_of_compact ((hX.2 _ hj).1 c.1 (Set.mem_univ _))
  rw [levelField_succ_apply X hj c, Matrix.det_mul] at hd
  have hm : levelField X (j + 1) c.1 * (normalizedMean (levelField X j) c.1)⁻¹ = X.noise ⟨j, hj⟩ c := by
    rw [levelField_succ_apply X hj c, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_of_mul_isUnit_right hd), mul_one]
  rw [hm]
theorem chainAction_eq_partial {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ) :
    chainAction a X = partialAction a (levelField X) k := by
  simp only [chainAction, partialAction]
  rw [← Fin.sum_univ_eq_sum_range (fun i => fitCost (levelField X i) (levelField X (i + 1))) k]
  apply congrArg (fun u => Tower.plaquetteAction L n k X.fine + a * u)
  exact Finset.sum_congr rfl fun i _ => chainCost_eq hX i.2
end ChainPoints
theorem compatible_torusFrame {L n k t m : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (h : t + 1 ≤ k) (hm : m = 2 * L ^ (n + (k - (t + 1)))) : Compatible (torusFrame L t m) L n k (t + 1) := by
  refine ⟨rfl, le_rfl, h, fun j hj i => ?_, fun i => ?_⟩
  · show m * L ^ (t + 1 - j) = _; rw [hm, mul_assoc, ← pow_add]
    congr 2; omega
  · show 0 < m; exact hm.symm ▸ (by positivity [hL.pos])
variable {L n k : ℕ}
theorem compatible_frameAtStep (hL : Conventions.IsAdmissibleBlockingFactor L) {j : ℕ} (h : j + 1 ≤ k) :
    Compatible (frameAtStep L n k j) L n k (j + 1) :=
  compatible_torusFrame hL h (by rw [sideAtStep, torusSideBelow_eq, pow_add]; ring)
theorem represents_of_values {F : BlockFrame}
    (hL : Conventions.IsAdmissibleBlockingFactor L) {J : ℕ} (hT : Compatible F L n k J)
    {j : ℕ} (hj : j ≤ J) {A : Edge L n k j → Matrices.ComplexMatrix2} {Y : F.GaugeField j}
    (h : ∀ b : F.Site j × Fin 4, A (edgeOfCoords j b) = qmat ((Y b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) :
    Represents F j A Y := fun z μ => by
  change A (PeriodicLattice.Bond.forwardFrom (FrameEdges.coordSite (PeriodicLattice.levelDepth k j) z) μ) = _
  rw [← FrameEdges.liftSite_siteOfCoords (n := n) hL.1.pos (hj.trans hT.le_levels) (hT.period_eq j hj) z]
  exact h (siteOfCoords j z, μ)
end MinimizersFormOneGaugeOrbit
end YangMills.Construction.RunningCouplingSlope
end
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped Quaternion
namespace YangMills.Construction.RunningCouplingSlope
open Tower BlockAverages ColdStepAtMirrorFrames
open TorusFields (TorusField TorusSite readAtLevel torusFrame)
namespace ChainLogRadii
open MinimizersFormOneGaugeOrbit (compatible_frameAtStep represents_of_values sum_edges contourMean_of_represents)
variable {L n k : ℕ}
private theorem logRadii_at_step (hP : ContourMeanMatchesFrame) {a ρ : ℝ}
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {V : TorusField (2 * L ^ n)}
    {X : ChainPoint L n k} (hR : RepresentsMinimizerChain a ρ V X) {j : ℕ} (hj : j < k) :
    ∑ᶠ c : PositiveEdge L n k (j + 1), Real.log (meanRadius (levelField X j) c.1).re =
      ∑ c ∈ innerBonds (finiteCells (frameAtStep L n k j)) (frameAtStep L n k j).top,
        Real.log ‖BlockAverages.contourAverage (fieldAboveFrame true a ρ 0 (topFieldAtStep a ρ L n k j V) 0) c‖ := by
  have hT := compatible_frameAtStep (n := n) hL hj
  have hZ := represents_of_values hL hT (Nat.le_succ j) (hR.level hj)
  symm; refine sum_edges hL hn hT le_rfl _ (fun c => Real.log (meanRadius (levelField X j) c).re) ?_
  rintro ⟨x, μ⟩; have hm := contourMean_of_represents hP hL hn hT le_rfl (hR j hj.le).1 hZ (siteCoords x) μ
  rw [BlockAverages.siteOfCoords_siteCoords] at hm
  change _ = Real.log (meanRadius (levelField X j)
    (PeriodicLattice.Bond.forwardFrom (MinimizersFormOneGaugeOrbit.coordSite (j + 1) (siteCoords x)) μ)).re
  rw [meanRadius, hm, SharedProofs.sqrt_det_qmat, Complex.ofReal_re]; rfl
end ChainLogRadii
open ChainLogRadii in
theorem chainLogRadiiAreStepLogRadii (hP : ContourMeanMatchesFrame) : ChainLogRadiiAreStepLogRadii :=
  fun a ρ L hL k n hn V X hR => Finset.sum_congr rfl fun j _ => logRadii_at_step hP hL hn hR j.2
end YangMills.Construction.RunningCouplingSlope
