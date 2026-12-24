import YangMills.Flow.Coupling.LeastPointsOverAFieldAreOneOrbitProof
import YangMills.Polymers.Chains.SizesAtAGoodCellProof
import YangMills.Flow.Coupling.FibreDirectionsAtALeastPointProof
noncomputable section
open scoped Quaternion
open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace YangMills.Construction.RunningCouplingSlope
open MinimizersFormOneGaugeOrbit (Compatible Represents fitCost partialAction
  chainAction_eq_partial minimalAction_eq_of_represents wilsonAction_of_represents sum_blockFit_eq
  torusSideBelow_eq compatible_torusFrame)
open Tower BlockAverages ColdStepAtMirrorFrames
open TorusFields (TorusField TorusSite trivialField readAtLevel torusFrame)
open MinimizersFormOneGaugeOrbit (compatible_frameAtStep represents_of_values)
theorem chainAction_eq_sum_excessEnergy (hP : ContourMeanMatchesFrame) :
    ChainActionIsSumOfExcesses := fun a ha L hL k n hn X hX Z Z' hZ hZ' => by
  have hT (j : Fin (k + 1)) : Compatible (frameAtStep L n (k + 1) j) L n (k + 1) (j + 1) := compatible_frameAtStep hL j.2
  have hR (j : Fin (k + 1)) : Represents (frameAtStep L n (k + 1) j) j (levelField X j) (Z j) :=
    represents_of_values hL (hT j) (Nat.le_succ _) (hZ j)
  have hR' : ∀ j : Fin (k + 1), Represents (frameAtStep L n (k + 1) j) (j + 1) (levelField X (j + 1)) (Z' j) :=
    fun j => represents_of_values hL (hT j) le_rfl (hZ' j)
  set top : ℝ := minimalAction a (finiteCells (frameAtStep L n (k + 1) (Fin.last k)))
    (frameAtStep L n (k + 1) (Fin.last k)).top (Z' (Fin.last k)) with htop
  let f : ℕ → ℝ := fun i => if h : i < k + 1 then
    minimalAction a (finiteCells (frameAtStep L n (k + 1) (⟨i, h⟩ : Fin (k + 1))))
      (frameAtStep L n (k + 1) (⟨i, h⟩ : Fin (k + 1))).depth (Z ⟨i, h⟩) else top
  have hf (j : Fin (k + 1)) : f j = minimalAction a (finiteCells (frameAtStep L n (k + 1) j))
      (frameAtStep L n (k + 1) j).depth (Z j) := by
    simp only [f]; rw [dif_pos j.2]
  have hnext (j : Fin (k + 1)) : f (j + 1) = minimalAction a (finiteCells (frameAtStep L n (k + 1) j))
      (frameAtStep L n (k + 1) j).top (Z' j) := by
    by_cases h : (j : ℕ) + 1 < k + 1
    · have h1 := hf ⟨j + 1, h⟩; refine h1.trans ?_
      exact minimalAction_eq_of_represents hL ((hT ⟨j + 1, h⟩).mono (Nat.le_succ _)) (hT j)
        le_rfl (hR ⟨j + 1, h⟩) (hR' j)
    · have hj : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj; simp only [f]; rw [dif_neg h]
  have hex (j : Fin (k + 1)) : excessEnergy a (Z j) (Z' j) =
      f j - f (j + 1) + a * fitCost (levelField X j) (levelField X (j + 1)) := by
    have hs := sum_blockFit_eq hP hL hn (hT j) le_rfl (hX.2 j j.2.le) (hR j) (hR' j)
    rw [hf, hnext, ← hs, excessEnergy, blockEnergy, add_sub_right_comm]; rfl
  have h0 : f 0 = Tower.plaquetteAction L n (k + 1) (levelField X 0) := by
    refine (hf ⟨0, Nat.succ_pos k⟩).trans ?_
    exact wilsonAction_of_represents hL (hT ⟨0, Nat.succ_pos k⟩) (hX.2 0 (Nat.zero_le _)) (hR ⟨0, Nat.succ_pos k⟩)
  have hk : f (k + 1) = top := by simp [f]
  rw [chainAction_eq_partial hX a, Finset.sum_congr rfl fun j _ => hex j, Fin.sum_univ_eq_sum_range
    (fun i => f i - f (i + 1) + a * fitCost (levelField X i) (levelField X (i + 1))) (k + 1),
    Finset.sum_add_distrib, Finset.sum_range_sub', ← Finset.mul_sum, h0, hk]
  simp only [partialAction]; ring

open Matrices (ComplexMatrix2)
namespace FibreHessianSum
-- Quaternion Of Matrix
private abbrev toMat (q : ℍ[ℝ]) : ComplexMatrix2 := SoftAverages.quaternionToMatrix q
private def firstRow : ComplexMatrix2 →ₗ[ℝ] ℍ[ℝ] where
  toFun M := ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩
  map_add' A B := by ext <;> simp
  map_smul' r A := by ext <;> simp
private def firstRowCLM : ComplexMatrix2 →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap firstRow
private theorem firstRow_toMat (q : ℍ[ℝ]) : firstRow (toMat q) = q := by
  change (⟨((toMat q) 0 0).re, ((toMat q) 0 0).im, ((toMat q) 0 1).re, ((toMat q) 0 1).im⟩ : ℍ[ℝ]) = q
  ext <;> simp [toMat, SoftAverages.quaternionToMatrix]
open ClusterExpansionOfAStep (unitQuaternionEquivSpecialUnitary quaternionToMatrix_mem_specialUnitary)
open Classical in
private def unitOfMatrix (M : ComplexMatrix2) : BlockAverages.UnitQuaternion :=
  if h : M ∈ ComplexMatrix2.specialUnitary then unitQuaternionEquivSpecialUnitary.symm ⟨M,h⟩ else 1

private theorem toMat_unitOfMatrix {M : ComplexMatrix2} (h : M ∈ PeriodicLattice.compactGaugeGroup) :
    toMat (unitOfMatrix M : ℍ[ℝ]) = M := by
  rw [unitOfMatrix, dif_pos (show M ∈ ComplexMatrix2.specialUnitary from h)]
  exact congrArg Subtype.val (unitQuaternionEquivSpecialUnitary.apply_symm_apply ⟨M,h⟩)

private theorem unitOfMatrix_toMat (g : BlockAverages.UnitQuaternion) : unitOfMatrix (toMat (g : ℍ[ℝ])) = g := by
  rw [unitOfMatrix, dif_pos (quaternionToMatrix_mem_specialUnitary g)]
  exact unitQuaternionEquivSpecialUnitary.symm_apply_apply g
section FibreLine
variable {L n k : ℕ} [NeZero L]
open FibreActionProof (toCoordinates ofCoordinates toAlgebraValues)
open MinimizerHessian (contDiffAt_fibreCoords_line deriv_fibreCoords_line fibreCoords_line_zero
  ofCoords_fibreCoords_line)
private theorem fibreMove_zero_smul {X : ChainPoint L n (k + 1)}
    (hX : IsCompactValued X) (ξ : LevelForms L n (k + 1)) : fibreMove X ((0 : ℝ) • ξ) = X := by
  rw [← ofCoords_fibreCoords_line, fibreCoords_line_zero hX,
    FibreActionProof.ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))]
private def levelOnFrame {K : ℕ} (P : ChainPoint L n K) (l : ℕ) {F : BlockAverages.BlockFrame}
    {i : ℕ} : F.GaugeField i := fun x μ => unitOfMatrix (levelField P l (edgeOfCoords l (x, μ)))
private theorem levelField_edgeOfCoords {K : ℕ} {P : ChainPoint L n K} (hP : IsCompactValued P) {l : ℕ}
    (hl : l ≤ K) {F : BlockAverages.BlockFrame} {i : ℕ} (b : F.Site i × Fin 4) : levelField P l (edgeOfCoords l b) =
    SoftAverages.quaternionToMatrix ((levelOnFrame P l b.1 b.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]) :=
  (toMat_unitOfMatrix ((hP.2 l hl).1 _ (Set.mem_univ _))).symm
private theorem levelOnFrame_line (hxor : Tower.OrientationDichotomyThroughTop L n (k + 1))
    {X : ChainPoint L n (k + 1)} {ξ : LevelForms L n (k + 1)}
    (hX : IsCompactValued X) (hP : ∀ᶠ r in 𝓝 (0 : ℝ), IsCompactValued (fibreMove X (r • ξ)))
    (hm : tangentTransport X ξ (k + 1) = 0)
    {l : ℕ} (hl : l ≤ k + 1) {F : BlockAverages.BlockFrame} {i : ℕ} (x : F.Site i) (μ : Fin 4) :
    ContDiffAt ℝ 2 (fun r : ℝ =>
      ((levelOnFrame (fibreMove X (r • ξ)) l x μ : BlockAverages.UnitQuaternion) : ℍ[ℝ])) 0 ∧
    HasDerivAt (fun r : ℝ =>
        ((levelOnFrame (fibreMove X (r • ξ)) l x μ : BlockAverages.UnitQuaternion) : ℍ[ℝ]))
      ((frameVelocityOfForm l (tangentTransport X ξ l) x μ : ℍ[ℝ]) *
        ((levelOnFrame (fibreMove X ((0 : ℝ) • ξ)) l x μ : BlockAverages.UnitQuaternion) : ℍ[ℝ])) 0 := by
  have hpos := FrameEdges.positive L n (k+1) l (x, μ)
  let b := edgeOfCoords (L := L) (n := n) (k := k + 1) l (x, μ)
  have he : (fun r : ℝ =>
      ((levelOnFrame (fibreMove X (r • ξ)) l x μ : BlockAverages.UnitQuaternion) : ℍ[ℝ])) =ᶠ[𝓝 0]
      fun r => firstRowCLM (levelField (fibreMove X (r • ξ)) l b) := by
    filter_upwards [hP] with r hr
    exact ((firstRow_toMat _).symm.trans (congrArg firstRow (toMat_unitOfMatrix ((hr.2 l hl).1 b (Set.mem_univ _)))))
  have hz := fibreCoords_line_zero hX (toAlgebraValues ξ)
  have hc := contDiffAt_fibreCoords_line hX (toAlgebraValues ξ)
  have hw := MinimizerDrift.contDiffAt_levelField_coords hX hl b
  have hline := (hc.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
    (deriv_fibreCoords_line hX (toAlgebraValues ξ) fun c => by
      change MinimizerDrift.levelFieldDeriv X _ c.1 (toAlgebraValues ξ * toCoordinates X) = 0
      rw [MinimizerDrift.levelFieldDeriv_eq_tangentTransport hX ξ _ le_rfl c.1 c.2,
        hm, Pi.zero_apply, smul_zero, zero_mul])
  have hvel := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hz.symm
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ he, HasDerivAt.congr_of_eventuallyEq ?_ he⟩
  · simp_rw [← ofCoords_fibreCoords_line]
    exact firstRowCLM.contDiff.contDiffAt.comp (0 : ℝ) (hw.comp_contDiffWithinAt_of_eq 0 hc hz)
  · have h₁ := MinimizerDrift.levelFieldDeriv_eq_tangentTransport hX ξ l hl b hpos
    have h₂ := MinimizerDrift.tangentTransport_mem hxor hX ξ hl hpos; dsimp only [b] at h₁
    rw [FibreHessianSteps.I_smul_eq_quaternionToMatrix h₂, levelField_edgeOfCoords hX hl (x, μ),
      ← SoftAverages.quaternionToMatrix_mul] at h₁
    rw [fibreMove_zero_smul hX ξ]; simp_rw [← ofCoords_fibreCoords_line]
    refine (firstRowCLM.hasFDerivAt.comp_hasDerivAt 0 hvel).congr_deriv ?_
    exact (congrArg firstRowCLM h₁).trans (firstRow_toMat _)
end FibreLine
private theorem levelField_succ_edgeOfCoords {a ρ : ℝ} {L n K : ℕ} {V : TorusFields.TorusField (2 * L ^ n)}
    {X : ChainPoint L n K} (hR : RepresentsMinimizerChain a ρ V X) {j : ℕ} (hj : j < K)
    (x : (frameAtStep L n K j).Site (frameAtStep L n K j).top) (μ : Fin 4) :
    levelField X (j + 1) (edgeOfCoords (j + 1) (x, μ)) = SoftAverages.quaternionToMatrix
    ((topFieldAtStep a ρ L n K j V x μ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) := by
  exact (hR (j + 1) hj).value_at_coords (frameAtStep L n K j).top_period_eq_extent x μ
open Tower BlockAverages ColdStepAtMirrorFrames in
private theorem le_of_minimizing_steps (hA : ChainActionIsSumOfExcesses)
    {a ρ : ℝ} (ha : 0 < a) {L n k : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {V : TorusFields.TorusField (2 * L ^ n)} {X X' : ChainPoint L n (k + 1)}
    (hX : IsCompactValued X) (hR : RepresentsMinimizerChain a ρ V X)
    (hm : ∀ j : Fin (k + 1), ∃ w, IsMinimizingChart a (finiteCells (frameAtStep L n (k + 1) j))
      (topFieldAtStep a ρ L n (k + 1) j V) ρ w) (hX' : IsCompactValued X')
    (htop : levelField X' (k + 1) = levelField X (k + 1)) : chainAction a X ≤ chainAction a X' := by
  haveI : NeZero L := ⟨hL.1.pos.ne'⟩
  let Y := fun j : Fin (k + 1) => topFieldAtStep a ρ L n (k + 1) j V
  let Z := fun j : Fin (k + 1) => stepMinimizer a ρ (Y j)
  let Z₁ : (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField j := fun j => levelOnFrame X' j
  let Y₁ : (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField (j + 1) := fun j => levelOnFrame X' (j + 1)
  have h := hA a ha L hL k n hn X hX Z Y (fun j => hR.level j.2)
    (fun j b => levelField_succ_edgeOfCoords hR j.2 b.1 b.2)
  have h' := hA a ha L hL k n hn X' hX' Z₁ Y₁ (fun j b => levelField_edgeOfCoords hX' j.2.le b)
    (fun j b => levelField_edgeOfCoords hX' j.2 b)
  have ht : Y₁ (Fin.last k) = Y (Fin.last k) := funext fun x => funext fun μ => by
    show unitOfMatrix (levelField X' (k + 1) (edgeOfCoords (k + 1) (x, μ))) = _
    erw [htop, levelField_succ_edgeOfCoords hR (Nat.lt_succ_self k) x μ]; exact unitOfMatrix_toMat _
  rw [h, h', ht]; refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  exact le_trans (MinimizersFormOneGaugeOrbit.step_excess_zero (hm j)).le
    (MinimizersFormOneGaugeOrbit.excess_nonneg ha _ _)
end FibreHessianSum
section
open MinimizersFormOneGaugeOrbit (Compatible Represents
  field_ext_of_forward exists_field_of_frame contourMean_of_represents normalizedMean_of_contourMean
  represents_of_values compatible_torusFrame torusSideBelow_eq)
open YangMills.Construction.Tower YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.TorusFields (TorusField trivialField readAtLevel torusFrame)
open YangMills.Construction.Matrices (ComplexMatrix2)
namespace MinimizerChainLemmas
section ChainPoints
variable {L n k : ℕ} {G : BlockFrame}
private theorem exists_chainPoint {C : (j : ℕ) → Edge L n k j → ComplexMatrix2}
    (hCm : ∀ j, j ≤ k → C j ∈ fieldSpace L n k j) (hu : ∀ j, j < k → ∀ c : PositiveEdge L n k (j + 1),
      normalizedMean (C j) c.1 ∈ ComplexMatrix2.specialUnitary) :
    ∃ X : ChainPoint L n k, IsCompactValued X ∧ ∀ j, j ≤ k → levelField X j = C j := by
  let X : ChainPoint L n k := ⟨C 0, fun i c => C (i + 1) c.1 * (normalizedMean (C i) c.1)⁻¹⟩
  have hnoise (j : ℕ) (h : j < k) (c : PositiveEdge L n k (j + 1)) : X.noise ⟨j, h⟩ c ∈ ComplexMatrix2.specialUnitary :=
    mul_mem ((hCm (j + 1) h).1 c.1 (Set.mem_univ _)) (FibreActionProof.compact_inv_mem (hu j h c))
  have hs (j) : j ≤ k → levelField X j = C j := by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; have hlt : j < k := hj; rw [levelField, dif_pos hlt, ih hlt.le]
      have hvals (c : PositiveEdge L n k (j + 1)) : X.noise ⟨j, hlt⟩ c * normalizedMean (C j) c.1 = C (j + 1) c.1 := by
        show C (j + 1) c.1 * (normalizedMean (C j) c.1)⁻¹ * normalizedMean (C j) c.1 = _
        rw [mul_assoc, Matrices.GroupLieProduct.Subspaces.AnalyticCalculus.inv_mul_of_mem_specialUnitary (hu j hlt c), mul_one]
      rw [show (fun c : PositiveEdge L n k (j + 1) =>
        X.noise ⟨j, hlt⟩ c * normalizedMean (C j) c.1) = restrictToPositiveEdges (C (j + 1))
          from funext hvals]
      exact Tower.fieldOfPositiveValues_recover fun b => (hCm _ hj).2 b (Set.mem_univ _)
  exact ⟨X, ⟨fun i c => hnoise i.1 i.2 c, fun j hj => by simpa only [hs j hj] using hCm j hj⟩, hs⟩
theorem represents_of_corresponds {F : BlockFrame} {J : ℕ} (hT : Compatible F L n k J) {j m : ℕ}
    (hj : j ≤ J) (hm : m = 2 * L ^ (n + (k - j))) {A : Edge L n k j → ComplexMatrix2} {V : TorusField m}
    (hA : A ∈ fieldSpace L n k j) (h : Represents F j A (readAtLevel F j V)) : RepresentsAtLevel j A V := by
  refine ⟨hA, fun zz μ => ?_⟩
  have hper (i) : F.period j i = m := by rw [hT.period_eq j hj i, hm]
  exact (h (fun l => ((zz l).cast : ℤ)) μ).trans
    (congrArg (fun u : UnitQuaternion => SoftAverages.quaternionToMatrix (u : ℍ[ℝ]))
      (FrameTorusAction.readAtLevel_siteOfTorusSite hper V zz μ))
end ChainPoints
theorem _root_.YangMills.SharedProofs.pathHolonomy_one {F : BlockFrame} {j : ℕ} (x : F.Site j) (l : List PathStep) :
    pathHolonomy (fun _ _ => (1 : UnitQuaternion) : F.GaugeField j) x l = 1 := by apply BlockAverages.LowCostPatch.pathHolonomy_trivialField
private theorem eventually_contourAverage_ne_zero {F : BlockFrame} {j m : ℕ} (hL : Odd F.blockSide)
    (hs : ∀ i, 0 < F.extent i) :
    ∀ᶠ V in 𝓝 (trivialField m), ∀ c : F.Site (j + 1) × Fin 4, _root_.YangMills.Construction.BlockAverages.contourAverage (readAtLevel F j V) c ≠ 0 := by
  have hfin : Finite (F.Site (j + 1) × Fin 4) := by
    letI : Finite (F.Site (j + 1)) := F.finite_site_of_neZero_period fun i => ⟨(LumpContours.period_pos hL.pos hs _ i).ne'⟩
    infer_instance
  have hread : Continuous (readAtLevel F j : TorusField m → _) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply_apply _ _
  refine eventually_all.2 fun c => ((MinimalChain.continuous_contourAverage c).comp hread).continuousAt.eventually_ne ?_
  exact (LowCostPatch.contourAverage_trivialField hL c).trans_ne one_ne_zero
end MinimizerChainLemmas
open MinimizerChainLemmas in
theorem minimizerRepresentsChainNearTrivial_holds (hN : MinimizerNearTrivialField) (hP : ContourMeanMatchesFrame) :
    MinimizerRepresentsChainNearTrivial := by
  intro a ha L hL inst k n hk hn ρ h0 h1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < k from hk).ne'
  have hside (j : ℕ) : torusSideBelow L (t + 1 - j) (2 * L ^ n) = 2 * L ^ (n + (t + 1 - j)) := by
    rw [torusSideBelow_eq, pow_add]; ring
  have hGm : 2 * L ^ n = 2 * L ^ (n + (t + 1 - (t + 1))) := by simp
  have hG : Compatible (torusFrame L t (2 * L ^ n)) L n (t + 1) (t + 1) := compatible_torusFrame hL le_rfl hGm
  set G := torusFrame L t (2 * L ^ n) with hGdef
  have hE1 := hN.eventually_at_chain_steps ha hL h0 h1 (t + 1) n hn (P := fun j m V => ∃ w, IsMinimizingChart a
    (finiteCells (torusFrame L j m)) (readAtLevel (torusFrame L j m) (torusFrame L j m).top V) ρ w)
    (fun j m hm => (hN a ha L hL j m ρ hm h0 h1).2.mono fun _ h => h.1.self_of_nhds)
  have hE2 : ∀ᶠ V in 𝓝 (trivialField (2 * L ^ n)), ∀ j ∈ Finset.range (t + 1), ∀ c : G.Site (j + 1) × Fin 4,
        BlockAverages.contourAverage (readAtLevel G j (minimizerBelow a ρ L (t + 1) (t + 1 - j) _ V)) c ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun j _ => ?_
    exact (hN.tendsto_minimizerBelow ha hL h0 h1 (t + 1 - j) (t + 1) _
      (Nat.mul_le_mul_left 2 (Nat.le_self_pow hn.ne' L))).eventually
      (eventually_contourAverage_ne_zero (F := G) hL.1 hG.extent_pos)
  filter_upwards [hE1, hE2] with V e1 e2 W hW
  let Y : (j : ℕ) → G.GaugeField j := fun j => readAtLevel G j (minimizerBelow a ρ L (t + 1) (t + 1 - j) _ V)
  choose! C hCm hCR using fun j (hj : j ≤ t + 1) => exists_field_of_frame hL hn hG hj (Y j)
  have hu (j) (hj : j < t + 1) (c : PositiveEdge L n (t + 1) (j + 1)) :
      normalizedMean (C j) c.1 ∈ ComplexMatrix2.specialUnitary := by
    obtain ⟨z, μ, hx⟩ := forward_of_positive c
    have hm := contourMean_of_represents hP hL hn hG hj (hCm _ hj.le) (hCR _ hj.le) z μ; rw [← hx] at hm
    rw [normalizedMean_of_contourMean hm (e2 j (Finset.mem_range.mpr hj) _)]
    exact ClusterExpansionOfAStep.quaternionToMatrix_mem_specialUnitary _
  obtain ⟨X, hX, hXC⟩ := exists_chainPoint hCm hu
  have hWtop : Represents G (t + 1) W (Y (t + 1)) := by
    simp only [Y]; rw [Nat.sub_self]
    exact represents_of_values hL hG le_rfl fun b => RepresentsAtLevel.value_at_coords hW G.top_period_eq_extent b.1 b.2
  have hWC : W = C (t + 1) := field_ext_of_forward hW.1 (hCm _ le_rfl) fun z μ => by
    rw [hWtop z μ, hCR _ le_rfl z μ]
  have hR : RepresentsMinimizerChain a ρ V X := fun j hj => by
    rw [hXC j hj]; exact represents_of_corresponds hG hj (hside j) (hCm j hj) (hCR j hj)
  have htop : levelField X (t + 1) = W := (hXC _ le_rfl).trans hWC.symm
  refine ⟨X, ⟨hX, htop, fun X' hX' htop' => ?_⟩, hR⟩
  exact FibreHessianSum.le_of_minimizing_steps (chainAction_eq_sum_excessEnergy hP)
    ha hL hn hX hR (fun j => e1 j j.2) hX' (htop'.trans htop.symm)
end
open FibreHessianSum FibreHessianSteps in
theorem fibreHessianSumOverSteps (hs : ExcessHessianEqChartHessian) (hA : ChainActionIsSumOfExcesses)
    (hN : MinimizerNearTrivialField) (hM : ChainMapsAtCompactPoints) : FibreHessianSumOverSteps := by
  classical
  intro a ha L hL inst k n hn ρ h0 h1
  have hL0 := hL.pos; haveI : NeZero L := ⟨hL0.ne'⟩
  have hstep := hN.eventually_at_chain_steps ha hL h0 h1 (k + 1) n hn
    (P := fun j m U => let F := TorusFields.torusFrame L j m
      let Y := TorusFields.readAtLevel F F.top U
      SecondDerivExcessEnergyEqExcessHessianAt a ρ F Y ∧
        (ReferenceDensity.chartedHessian a ρ Y 0).PosDef ∧ ExcessHessianEqChartHessianAt a ρ F Y)
    fun j m hm => hs a ha L hL j m ρ hm h0 h1
  filter_upwards [hstep] with V eS
  refine ⟨fun j => (eS j j.2).2.1, fun W hW X hX hR => ?_⟩
  have hmaps := hM L hL (k + 1) n (by omega) hn X hX.compact
  have hclaim (j : Fin (k + 1)) : ExcessHessianEqChartHessianAt a ρ (frameAtStep L n (k + 1) j)
      (topFieldAtStep a ρ L n (k + 1) j V) := (eS j j.2).2.2
  choose M hMs using hclaim
  -- The next field is a projection of the transported slots, except at
  -- the last step, where the fixed boundary has zero velocity.
  have hex (j : Fin (k+1)) : ∃ R : (ChainCoord L n (k+1) → ℝ) →ₗ[ℝ] (TopCoord (frameAtStep L n (k+1) j) → ℝ),
    (∀ e, coordLevel e ≤ j → R (Pi.single e 1) = 0) ∧ ∀ ξ, tangentTransport X ξ (k+1) =
    0 → R (transportCoords X ξ) = topCoords (frameVelocityOfForm (j+1) (tangentTransport X ξ (j+1))) := by
    by_cases h : (j : ℕ) + 1 < k+1
    · let i : Fin (k+1) := ⟨j+1,h⟩
      choose τ hτ using fun c : TopCoord (frameAtStep L n (k+1) j) => exists_levelCoord hL hn i
        ⟨edgeOfCoords i c.1.1, FrameEdges.positive L n (k+1) _ c.1.1⟩ c.2
      refine ⟨LinearMap.pi fun c => LinearMap.proj ⟨i,τ c⟩,fun e he => ?_,fun ξ _ => ?_⟩
      · exact funext fun c => Pi.single_eq_of_ne (show (⟨i,τ c⟩ : ChainCoord L n (k+1)) ≠ e from fun r => by
          subst e
          exact (Nat.not_succ_le_self j) he) _
      · funext c; change levelCoords i (tangentTransport X ξ i) (τ c) = _
        rw [hτ, topCoords, imaginaryComponents_frameVelocity]
    · refine ⟨0,fun _ _ => rfl,fun ξ hξ => ?_⟩; funext c
      have he : (j : ℕ) + 1 = k+1 := by omega
      rw [topCoords,imaginaryComponents_frameVelocity,he,hξ]; rcases c with ⟨c₁,d⟩
      fin_cases d <;> simp [suTwoComponents]
  choose R hr ht using hex
  let D : (ChainCoord L n (k+1) → ℝ) →ₗ[ℝ] (ChainCoord L n (k+1) → ℝ) :=
    LinearMap.pi fun e => Sum.elim (fun i => LinearMap.proj i ∘ₗ M e.1 ∘ₗ R e.1) (fun _ => 0) e.2
  refine ⟨LinearMap.toMatrix' D, ?_, fun _ _ _ => rfl, @fun ξ x hx => ?_⟩
  · rintro ⟨j, i|i⟩ e he
    · rw [LinearMap.toMatrix'_apply]; change M j (R j (Pi.single e 1)) i = 0
      rw [hr _ _ he,map_zero] <;> rfl
    · rfl
  · rw [LinearMap.toMatrix'_mulVec] at hx
    have hXr : IsCompactValued X := hX.compact
    have hxor : Tower.OrientationDichotomyThroughTop L n (k + 1) := Tower.RealLinearMaps.orientationThroughTop hL hn
    let ζ : LevelForms L n (k + 1) := ξ
    have hm : tangentTransport X ζ (k + 1) = 0 :=
      by simpa only [LinearMap.mem_ker.1 ξ.2] using! (hmaps.topDeriv_spec ξ).symm
    have hP := MinimizerHessian.eventually_fibreMove_line_compact_top hxor hXr ζ
    have hQ := hP.mono fun _ hr => hr.1
    let Z : ℝ → (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField (frameAtStep L n (k + 1) j).depth :=
      fun r j => levelOnFrame (fibreMove X (r • ζ)) j
    let Z' : ℝ → (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField (frameAtStep L n (k + 1) j).top :=
      fun r j => levelOnFrame (fibreMove X (r • ζ)) (j + 1)
    have hZ0 (j : Fin (k + 1)) :
        Z 0 j = stepMinimizer a ρ (topFieldAtStep a ρ L n (k + 1) j V) := funext fun x => funext fun μ => by
      dsimp only [Z]; rw [fibreMove_zero_smul hXr ζ]
      exact (congrArg unitOfMatrix (hR.level j.2 (x, μ))).trans (unitOfMatrix_toMat _)
    have hZ'0 (j : Fin (k + 1)) : Z' 0 j = topFieldAtStep a ρ L n (k + 1) j V := funext fun x => funext fun μ => by
      dsimp only [Z']; rw [fibreMove_zero_smul hXr ζ]
      exact (congrArg unitOfMatrix (levelField_succ_edgeOfCoords hR j.2 x μ)).trans (unitOfMatrix_toMat _)
    have hj (j : Fin (k + 1)) := (eS j j.2).1 (fun r => Z r j) (fun r => Z' r j)
        (frameVelocityOfForm j (tangentTransport X ζ j))
        (frameVelocityOfForm (j + 1) (tangentTransport X ζ (j + 1))) (hZ0 j) (hZ'0 j)
        (fun x i => (levelOnFrame_line hxor hXr hQ hm j.isLt.le x i).1)
        (fun x i => (levelOnFrame_line hxor hXr hQ hm (l := j.val + 1) j.isLt x i).1)
        (fun x i => (levelOnFrame_line hxor hXr hQ hm j.isLt.le x i).2)
        (fun x i => (levelOnFrame_line hxor hXr hQ hm (l := j.val + 1) j.isLt x i).2)
    let cost (j : Fin (k + 1)) (r : ℝ) := excessEnergy a (Z r j) (Z' r j)
    have hsum : (fun r : ℝ => chainAction a (fibreMove X (r • ζ))) =ᶠ[𝓝 0] fun r =>
        BlockAverages.minimalAction a (ColdStepAtMirrorFrames.finiteCells (frameAtStep L n (k + 1) (Fin.last k)))
          (frameAtStep L n (k + 1) (Fin.last k)).top (Z' 0 (Fin.last k)) +
        ∑ j : Fin (k + 1), cost j r := by
      filter_upwards [hQ, hP] with r hr hpr
      have h := hA a ha L hL k n hn (fibreMove X (r • ζ)) hr (Z r) (Z' r)
        (fun j b => levelField_edgeOfCoords hr (by omega) b)
        (fun j b => levelField_edgeOfCoords hr (by omega) b)
      suffices e : Z' r (Fin.last k) = Z' 0 (Fin.last k) by rw [h, e] <;> rfl
      · funext x μ; simp only [Z', levelOnFrame, Fin.val_last, hpr.2, hP.self_of_nhds.2]
    have hfin := MinimizerHessian.fibreHessian_eq_line (a := a) hXr ξ
    refine hfin.trans (((Filter.EventuallyEq.deriv hsum).deriv_eq).trans ?_); rw [deriv_const_add']
    have e₄ : deriv (deriv fun r => ∑ j, cost j r) 0 = ∑ j, deriv (deriv (cost j)) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using!
        iteratedDeriv_fun_sum (n := 2) (I := Finset.univ) (f := cost) (x := 0) (fun j _ => (hj j).1)
    rw [e₄]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [cost]; erw [(hj j).2,hZ0,hZ'0]
    obtain ⟨g, hg, hg0, hge⟩ := hx j
    have hgc := covDiff_components hL0 j.2 hg (U := levelField X j)
      (w := stepMinimizer a ρ (topFieldAtStep a ρ L n (k + 1) j V)) (hR.level j.2)
    have htop := ht j _ hm
    refine hMs j _ _ (x j) (vertexValue g) (vertexValue_cellCentre hL0 j.2 hg0) (fun i => ?_) (fun i => ?_)
    · erw [imaginaryComponents_frameVelocity, ← hgc, ← htop]; exact sub_eq_iff_eq_add.mp (hge (.inl i))
    · erw [imaginaryComponents_frameVelocity, ← hgc]; have htree := hge (.inr i)
      change transportCoords X ζ ⟨j,.inr i⟩ - 0 = 0 + _ at htree; rwa [sub_zero,zero_add] at htree
end YangMills.Construction.RunningCouplingSlope
