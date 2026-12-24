import YangMills.Polymers.Bounds.JointDisplacementSmoothness
import YangMills.Expansion.Bounds.KernelsOfTheGapAboveTheFrames
import YangMills.Response.Frames.ExpansionTermsOfTheExponentProof
import YangMills.Expansion.Bounds.MixedDerivativesInChartCoordinates
import YangMills.Response.Bounds.MoveOfTheTopAlongItsFieldProof
import YangMills.Response.Bounds.MeanInTheLaw
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace YangMills.Construction.Interpolation
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.IteratedDerivative YangMills.Construction.Estimates YangMills.Construction.FamilyNorms YangMills.Construction.CellCounting
theorem AtTop.card_innerBonds_at_cell_le {F : BlockFrame} (Y : F.Cell) :
    ((innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y)).card ≤ 4 := by
  classical
  suffices h : ((innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y)).card ≤
      (Finset.univ : Finset (Fin 4)).card by simpa using h
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
  exact @fun c hc c' hc' h => Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc').2.symm) h
namespace ObservableSizes
open CoordinateExtension
section Extension
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BlockFrame} (j : ι → ↥(chordBonds (finiteCells F))) (Λ : Finset ι)
theorem contDiffAt_comp_extendByZero {T : StepVariable (finiteCells F) → ℝ} {ζ : BondField ι}
    (ht : ContDiffAt ℝ 1 T (extendByZero j Λ ζ)) : ContDiffAt ℝ 1 (fun ξ => T (extendByZero j Λ ξ)) ζ := by
  rw [← extendByZeroCLM_apply] at ht
  simpa only [Function.comp_def, extendByZeroCLM_apply] using ht.comp ζ (extendByZeroCLM j Λ).contDiff.contDiffAt
theorem localSqNorm_extendByZero_le (hj : Function.Injective j) (κ : ℝ) (Y : F.Cell) (ζ : BondField ι) :
    localSqNorm κ Y (extendByZero j Λ ζ) ≤ ∑ i, Real.exp (-(2 ^ 6 * κ * embeddedCellDist j Y i)) * ‖ζ i‖ ^ 2 := by
  rw [localSqNorm, ← Finset.sum_subset (Finset.subset_univ (Λ.image j))]
  · rw [Finset.sum_image hj.injOn]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Λ)
      fun _ _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    exact Finset.sum_le_sum fun i hi => by
      simp only [extendByZero_apply_embed j Λ hj ζ hi, embeddedCellDist, le_refl]
  · intro b _ hb; have h : ∀ i ∈ Λ, j i ≠ b := fun i hi e => hb (Finset.mem_image.mpr ⟨i, hi, e⟩)
    simp [extendByZero_apply_of_forall_ne j Λ ζ h]
theorem bondGradNorm_comp_extendByZero_le {T : StepVariable (finiteCells F) → ℝ}
    {ζ : BondField ι} (hd : DifferentiableAt ℝ T (extendByZero j Λ ζ)) (i : ι) :
    bondGradNorm (fun ζ' => T (extendByZero j Λ ζ')) i ζ ≤ bondGradNorm T (j i) (extendByZero j Λ ζ) := by
  rw [CoordinateExtension.bondGradNorm_comp_extendByZero Λ hd i]; split_ifs
  · exact le_rfl
  · exact norm_nonneg _
structure SizeSetting (ρ x lam κ W C : ℝ) (d : ι → ι → ℝ) (Φ : BondField ι → ℝ) (p : ℝ → ℝ) : Prop where
  radius_pos : 0 < ρ
  one_le_x : 1 ≤ x
  lam_pos : 0 < lam
  rate_pos : 0 < κ
  total_nonneg : 0 ≤ W
  cutoff : IsCutoff ρ p
  pseudoMetric : IsPseudoMetricOnBonds d
  convexLaw : HasUniformlyConvexLaw ρ lam x κ C d Φ
  injective : Function.Injective j
  preserves : PreservesCellDist j d
  cellSums : ∀ z : F.Cell, ∑ i, Real.exp (-(2 * κ * embeddedCellDist j z i)) ≤ W
variable {ρ x lam κ W C : ℝ} {d : ι → ι → ℝ} {Φ : BondField ι → ℝ} {p : ℝ → ℝ}
theorem SizeSetting.distSums (S : SizeSetting j ρ x lam κ W C d Φ p) (b₀ : ι) :
    ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W := by
  simpa only [S.preserves _ _, embeddedCellDist] using S.cellSums (enclosingCell (j b₀).1.1)
end Extension
section Parameters
variable {F : BlockFrame} {k : ℕ}
abbrev JointSpace (F : BlockFrame) (k : ℕ) : Type := StepVariable (finiteCells F) × (Fin k → ℝ)
abbrev parameterList (F : BlockFrame) (k : ℕ) : List (JointSpace F k) := parameterDirections _ _ (parameterBasis k)
theorem parameterList_length : (parameterList F k).length = k := by simp [parameterDirections, parameterBasis]
theorem iteratedFDeriv_parameters_eq (h : DerivAlongRulesHold) (f : JointSpace F k → ℝ)
    (ζ : StepVariable (finiteCells F)) (hf : ContDiffAt ℝ (k : WithTop ℕ∞) f (ζ, 0)) :
    iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => f (ζ, τ)) 0 (fun l => Pi.single l 1) =
    derivAlong f (parameterList F k) (ζ, 0) := iteratedFDeriv_snd_slice_eq h f ζ 0 (fun l => Pi.single l 1) hf
theorem iteratedFDeriv_parameters_fderiv_eq (h : DerivAlongRulesHold) (f : JointSpace F k → ℝ)
    (ζ w : StepVariable (finiteCells F)) (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (ζ, 0)) : iteratedFDeriv ℝ k
    (fun τ : Fin k → ℝ => fderiv ℝ (fun ζ' => f (ζ', τ)) ζ w) 0 (fun l => Pi.single l 1) = derivAlong f
    (parameterList F k ++ [(w, 0)]) (ζ, 0) := iteratedFDeriv_fderiv_fst_slice h f ζ 0 w (fun l => Pi.single l 1) hf
theorem isOpen_bondBall (ρ : ℝ) : IsOpen {η : StepVariable (finiteCells F) | ∀ b, ‖η b‖ < ρ} :=
  YangMills.isOpen_coordinateNorm_lt ρ
theorem mul_sqrt_add_one_le {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) :
    x * Real.sqrt u + 1 ≤ 2 * Real.sqrt x * (x * u + 1) := by
  have hx0 := zero_le_one.trans hx
  have hu1 : 1 ≤ x * u + 1 := le_add_of_nonneg_left (mul_nonneg hx0 hu)
  have h := (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := x * u) zero_le_one)).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hu1))
  have hs := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
  rw [Real.sqrt_mul hx0, ← mul_assoc, Real.mul_self_sqrt hx0] at hs
  linarith only [hs, one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx) hu1]
end Parameters
section Bounds
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BlockFrame} {j : ι → ↥(chordBonds (finiteCells F))} {Λ : Finset ι}
  {ρ x lam κ W C : ℝ} {d : ι → ι → ℝ} {Φ : BondField ι → ℝ} {p : ℝ → ℝ} {s a ρA : ℝ} {m : ℕ} {V : F.GaugeField F.top}
theorem localSqNorm_nonneg (κ : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) : 0 ≤ localSqNorm κ Y η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
theorem sq_norm_le_localSqNorm {κ : ℝ} {Y : F.Cell} (η : StepVariable (finiteCells F))
    (b : ↥(chordBonds (finiteCells F))) (hb : enclosingCell b.1.1 = Y) : ‖η b‖ ^ 2 ≤ localSqNorm κ Y η := by
  unfold localSqNorm
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ b))
  simp [hb, BlockLines.cellSupDist_self]
theorem abs_cellQuadratic_le (lam x κ : ℝ) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (Y : F.Cell)
    (η : StepVariable (finiteCells F)) : |cellQuadratic lam x Y η| ≤ lam / 2 * (x * localSqNorm κ Y η) := by
  rw [cellQuadratic, localSqNorm, ← mul_assoc, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  split_ifs with hb
  · rw [abs_of_nonneg (by positivity), hb, BlockLines.cellSupDist_self]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]; exact le_of_eq (by ring)
  · rw [abs_zero]; positivity
section Expansion
variable {δ Cb : ℝ} {Ck : ℕ → ℝ} {L nss : ℕ} {e : ℕ → ℝ} {h : LocalFamily}
    {η : StepVariable (finiteCells F)} (tr : IsTransportBounded s a ρA κ δ Cb Ck L m 3 nss e h V η)
    (y : F.Site F.depth) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
include tr hX
theorem rotatedExpansion :
    ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (rotatedEval (interpolatedExpansion s a ρA m h y) V c X) (η, 0) := by
  let E := Fintype.equivFin (MixedDerivAlong.CoordSlot F 0)
  exact MixedDerivAlong.contDiffAt_rotatedEval_of_coordinateTest 0 V _ η c X E
    (tr.smooth y _ _ _ _ c X (fun i => by simp) hX)

/-- Split the decay of a mixed derivative between the top bonds and the moving bond. -/
theorem expansion_gradient {D r : ℝ} (hk : k ≤ 2) (hκ : 0 ≤ κ) (hr : r ≤ 2 ^ 5 * κ)
    (hD : 0 ≤ D) (hE : Cb * runningMax e (1 + k) ≤ D) (b : FrameChordBond F) (u : BondVector) (hu : ‖u‖ = 1) :
    |fderiv ℝ (fun ζ => bondDeriv (interpolatedExpansion s a ρA m h y ζ) V c X) η (bondVariation b u)| ≤
      D * (Real.exp (-(2 ^ 4 * κ * bondSpan (enclosingCell y) c)) *
        Real.exp (-(r * cellSupDist (enclosingCell b.1.1) (enclosingCell y)))) := by
  have hj := tr.jointDeriv_le y 1 k ![b] ![u] c X (by omega) (by omega) (fun i => by fin_cases i; exact hu) hX
  rw [ChartDisplacement.jointMixedDeriv_eq_sndJet (interpolatedExpansion s a ρA m h y) η V ![b] ![u] c X
    ((rotatedExpansion tr y c X hX).of_le (by exact_mod_cast (show 1 + k ≤ 3 by omega))),
    iteratedFDeriv_one_apply] at hj
  refine hj.trans (mul_le_mul hE ?_ (Real.exp_pos _).le hD)
  set P := insert (enclosingCell y) (chordBondCells ![b] ∪ topBondCells c)
  have my : enclosingCell y ∈ P := Finset.mem_insert_self _ _
  have mb : enclosingCell b.1.1 ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩))
  have mc (i) : (c i).1 ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hs : (bondSpan (enclosingCell y) c : ℝ) ≤ cellSetDiameter P := by
    exact_mod_cast Interpolation.bondSpan_le_cellSetDiameter my mc
  have hd : (cellSupDist (enclosingCell b.1.1) (enclosingCell y) : ℝ) ≤ cellSetDiameter P := by
    exact_mod_cast Interpolation.cellSupDist_le_cellSetDiameter mb my
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp : 0 ≤ κ * (cellSetDiameter P : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hκ, mul_le_mul_of_nonneg_left hd hκ,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (cellSupDist (enclosingCell b.1.1) (enclosingCell y)))]
end Expansion

theorem hasLocalSize_expansionDeriv (hSz : localSizeOfQuadraticBoundsStatement)
    (S : SizeSetting j ρ x lam κ W C d Φ p) {Cb Cc Ek : ℝ} {e' : ℕ → ℝ}
    (h : LocalFamily) (y : F.Site F.depth) (hCb : 0 ≤ Cb) (hCc : Cb * (W + 1) ≤ Cc) (hEk : 0 ≤ Ek)
    {δ : ℝ} {Ck : ℕ → ℝ} {L nss : ℕ} (hRow : ∀ (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ < ρ) →
      IsTransportBounded s a ρA κ δ Cb Ck L m 3 nss e' h V η)
    (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 2)
    (hX : AreUnitVectors X) (hE : runningMax e' (1 + k) ≤ Ek) :
    HasLocalSize ρ (cutoffFactor ρ p) Φ (fun q => 2 * lpMomentConstant lam W W q) x κ
      (Cc * Ek * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 ^ 4 * κ * bondSpan (enclosingCell y) c)))
      (embeddedCellDist j (enclosingCell y))
      (fun ζ => bondDeriv (interpolatedExpansion s a ρA m h y (extendByZero j Λ ζ)) V c X) := by
  have hκ := S.rate_pos; have hx1 := S.one_le_x
  have hW := S.total_nonneg
  set Y : F.Cell := enclosingCell y with hY
  let T := fun η => bondDeriv (interpolatedExpansion s a ρA m h y η) V c X
  have hmv (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < ρ) : ContDiffAt ℝ 1 T η :=
    ParameterListDerivatives.contDiffAt_sndJet (m := 1) (rotatedExpansion (hRow η hη) y c X hX)
      (by omega) (fun l : Fin k => Pi.single l 1)
  set n : ℝ := (bondSpan Y c : ℝ)
  -- Apply the general gradient estimate directly on the shared variables.
  let g := Cb * Ek * Real.exp (-(2 ^ 4 * κ * n))
  have hg : 0 ≤ g := by unfold g; positivity
  let H := fun ζ => T (extendByZero j Λ ζ)
  have hsize : HasLocalSize ρ (cutoffFactor ρ p) Φ (lpMomentConstant lam W W) x κ
      ((W + 1) * g * x ^ (-(1 / 2 : ℝ))) (embeddedCellDist j Y) H := by
    refine localSizeOfGradientBound_of_quadraticBounds hSz ι ρ x lam κ W C g d Φ p _ H
      S.radius_pos hx1 S.lam_pos hκ.le hW hg S.cutoff S.pseudoMetric S.convexLaw (SizeSetting.distSums j S)
      (S.cellSums Y) ?_ ?_
    · exact @fun ζ hζ => contDiffAt_comp_extendByZero j Λ
        (hmv _ (norm_extendByZero_lt j Λ S.injective S.radius_pos ζ hζ))
    · intro ζ i e hζ he; have hb := norm_extendByZero_lt j Λ S.injective S.radius_pos ζ hζ
      have hd : DifferentiableAt ℝ T (extendByZero j Λ ζ) := (hmv _ hb).differentiableAt (by simp)
      have he' := LocalCalculus.abs_fderiv_bondVariation_le H i ζ e; rw [he, mul_one] at he'
      refine he'.trans ((bondGradNorm_comp_extendByZero_le j Λ hd i).trans ?_); unfold bondGradNorm
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
      change ‖fderiv ℝ T _ (bondVariation (j i) u)‖ ≤ _
      simpa only [T, g, n, Y, embeddedCellDist, mul_assoc, Real.norm_eq_abs] using
        expansion_gradient (r := 2 * κ) (hRow _ hb) y c X hX hk hκ.le (by linarith)
          (mul_nonneg hCb hEk) (mul_le_mul_of_nonneg_left hE hCb) (j i) u hu
  refine ResponseInTheExpansion.hasLocalSize_mono (fun q => ?_) (by positivity) ?_ hsize
  · have hq := lpMomentConstant_nonneg S.lam_pos hW hW q; rw [abs_of_nonneg hq]; linarith
  · unfold g
    calc
      _ = Cb * (W + 1) * (Ek * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 ^ 4 * κ * n))) := by ring
      _ ≤ Cc * (Ek * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 ^ 4 * κ * n))) :=
        mul_le_mul_of_nonneg_right hCc (by positivity)
      _ = _ := by ring
end Bounds
end ObservableSizes
theorem _root_.YangMills.SharedProofs.hasBoundedDerivatives_of {L t n₀ : ℕ} {σ δ ε ε₃ : ℝ} {f : LocalFamily}
    (hf : IsNormBoundedLocalFamily L t n₀ σ δ ε ε₃ f) :
    HasBoundedDerivatives L t n₀ σ δ 3 (fun j => if j = 3 then ε₃ else ε) f :=
  ⟨fun F hF y W hW j c X => by exact_mod_cast hf.smooth F hF y W hW j c X, hf.gauge_invariant,
    fun F hF y W j c X hW h1 h3 hX => hf.decay F hF y W j c X hW h1 h3 hX⟩
variable {T : StepParameters} {C : ℝ} {Ck : ℕ → ℝ} {t : ℕ} {x s ε ε₃ : ℝ} {h : LocalFamily}
  {F : BlockFrame} {V : F.GaugeField F.top} in
theorem isTransportBounded_of (hTr : TransportBoundsAt T C Ck) (hx : T.coupling ≤ x) (hε : 0 ≤ ε)
    (hε₃ : 0 ≤ ε₃) (hf : IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate ε ε₃ h)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {η : StepVariable (finiteCells F)} (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
    IsTransportBounded s T.a T.chainParams.ρA T.κ T.decayRate C Ck T.L (frameRadius x) 3 T.blockIndex
      (fun j => if j = 3 then ε₃ else ε) h V η :=
  hTr x t 3 _ h F V s η hx le_rfl (by norm_num) (fun j => show 0 ≤ if j = 3 then ε₃ else ε by
    split_ifs <;> assumption) (SharedProofs.hasBoundedDerivatives_of hf) hF hV hs0 hs1 hη
namespace ObservableSizes
theorem runningMax_le {ε ε₃ : ℝ} (hε : 0 < ε) (h3 : ε ≤ ε₃) (k : ℕ) (hk : k ≤ 2) :
    runningMax (fun i => if i = 3 then ε₃ else ε) (1 + k) ≤ if k = 2 then ε₃ else ε := by
  interval_cases k <;> simp [runningMax, hε.le, h3]
end ObservableSizes
-- Ordinary derivatives and the zeroth-order Gaussian remainder share
-- a single pair of cellwise estimates.
namespace PartsSizes
variable {F : BlockFrame} {ρ x κ : ℝ}
theorem openBalls_isOpen (ρ : ℝ) : IsOpen (openBalls F ρ) := by apply ObservableSizes.isOpen_bondBall
theorem exp_decay_split_three {κ : ℝ} (hκ : 0 < κ) {D S d e : ℕ} (h1 : D ≤ S) (h2 : d ≤ S) (h3 : e ≤ S) : Real.exp
    (-(2 ^ 6 * κ * S)) ≤ Real.exp (-(2 ^ 4 * κ * D)) * Real.exp (-(2 * κ * e)) * Real.exp (-(2 ^ 5 * κ * d)) := by
  rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) hκ.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) hκ.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h3) hκ.le, mul_nonneg hκ.le (Nat.cast_nonneg S)]
theorem exp_decay_split_two {κ : ℝ} (hκ : 0 < κ) {n S d : ℕ} (h1 : n ≤ S) (h2 : d ≤ S) :
    Real.exp (-(2 ^ 6 * κ * S)) ≤ Real.exp (-(2 ^ 5 * κ * n)) * Real.exp (-(2 * κ * d)) := by
  simpa [mul_comm] using exp_decay_split_three hκ (Nat.zero_le S) h1 h2
theorem exp_decay_mono_rate {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Real.exp (-(2 ^ 6 * κ * n)) ≤ Real.exp (-(2 ^ 5 * κ * n)) := by
  simpa using exp_decay_split_two hκ (le_refl n) (Nat.zero_le n)
theorem cellDerivBound_of_partsBounds {C : ℝ} {ψ : ExponentParts F} {V : F.GaugeField F.top}
    (hDer : Calculus.IteratedFDerivParamDiff) (hE : ExponentPartsBounds ρ x κ C ψ V) (hC : 0 ≤ C) (Y : F.Cell) {k : ℕ}
    (hk : k ≤ 3) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
    (hs4 : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
      ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        ψ Y (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V) q.2) (0, η)) (hx : 0 ≤ x) :
    CellDerivBound ρ x κ C Y (bondSpan Y c) (fun b => bondSpanWithCell Y (enclosingCell b.1.1) c)
      (fun η => bondDeriv (fun V' => ψ Y V' η) V c X) := by
  set G : (Fin k → ℝ) × StepVariable (finiteCells F) → ℝ := fun q =>
    ψ Y (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V) q.2 with hG
  have hdk : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
      ContDiffAt ℝ 1 (fun ζ => iteratedFDeriv ℝ k (fun s => G (s, ζ)) 0 (fun l => Pi.single l 1)) η ∧
      ∀ e : StepVariable (finiteCells F),
        fderiv ℝ (fun ζ => iteratedFDeriv ℝ k (fun s => G (s, ζ)) 0 (fun l => Pi.single l 1)) η e =
          iteratedFDeriv ℝ k (fun s => fderiv ℝ (fun ζ => G (s, ζ)) η e) 0 (fun l => Pi.single l 1) :=
    fun η hη => hDer (Fin k → ℝ) (StepVariable (finiteCells F)) k G η (fun l => Pi.single l 1)
      ((hs4 η hη).of_le (by norm_cast))
  refine ⟨fun η hη => (hdk η hη).1.contDiffWithinAt, fun η hη => ?_, fun η b hη => ?_⟩
  · exact hE.deriv_top Y η k c X hη hk hX
  · set B := C * (x * Real.sqrt (localSqNorm κ Y η) + 1) *
      Real.exp (-(2 ^ 6 * κ * bondSpanWithCell Y (enclosingCell b.1.1) c)) with hB
    have hB0 : 0 ≤ B := by positivity [Real.sqrt_nonneg (localSqNorm κ Y η)]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hB0 fun e he => ?_; rw [Real.norm_eq_abs]
    exact (congrArg abs ((hdk η hη).2 (bondVariation b e))).le.trans
      (hE.deriv_top_partial Y η b e k c X hη hk hX he)
theorem CellDerivBound.sub_cellQuadratic {C lam : ℝ} {n : ℕ} (hn : n = 0) {nb : (FrameChordBond F) → ℕ} {Y : F.Cell}
    {H : StepVariable (finiteCells F) → ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hnb : ∀ b : FrameChordBond F, enclosingCell b.1.1 = Y → nb b = 0) (h : CellDerivBound ρ x κ C Y n nb H) :
    CellDerivBound ρ x κ (C + lam) Y n nb (fun η => H η - cellQuadratic lam x Y η) := by
  subst hn
  refine ⟨h.smooth.sub (contDiff_cellQuadratic_order lam x Y).contDiffOn, fun η hη => ?_, fun η b hη => ?_⟩
  · have h1 := h.abs_le η hη; have h2 := ObservableSizes.abs_cellQuadratic_le lam x κ hx hlam Y η
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1 ⊢
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg hlam (mul_nonneg hx (ObservableSizes.localSqNorm_nonneg κ Y η))]
  · have hdH := (h.smooth.contDiffAt ((openBalls_isOpen ρ).mem_nhds hη)).differentiableAt (by simp)
    set U := x * Real.sqrt (localSqNorm κ Y η) + 1; set A := Real.exp (-(2 ^ 6 * κ * nb b))
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
    obtain ⟨hdq, eq⟩ := cellQuadratic_fderiv_single lam x Y η b e
    change ‖fderiv ℝ (fun ζ => H ζ - cellQuadratic lam x Y ζ) η (Pi.single b e)‖ ≤ (C + lam) * U * A
    rw [fderiv_fun_sub hdH hdq, _root_.sub_apply, eq, add_mul, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hh := LocalCalculus.abs_fderiv_bondVariation_le H b η e; rw [he, mul_one] at hh
      simpa only [Real.norm_eq_abs] using! hh.trans (h.gradNorm_le η b hη)
    · split_ifs with hb
      · have hnorm := Real.le_sqrt_of_sq_le (ObservableSizes.sq_norm_le_localSqNorm (κ := κ) η b hb)
        have hi := abs_real_inner_le_norm (η b) e; rw [he, mul_one] at hi
        rw [show A = 1 by simp [A, hnb b hb], mul_one, Real.norm_eq_abs,
          show x * lam / 2 * (2 * inner ℝ (η b) e) = lam * x * inner ℝ (η b) e by ring,
          abs_mul, abs_of_nonneg (mul_nonneg hlam hx)]
        unfold U; nlinarith [mul_le_mul_of_nonneg_left (hi.trans hnorm) (mul_nonneg hlam hx)]
      · rw [norm_zero]; positivity
open ObservableSizes CoordinateExtension in
theorem CellDerivBound.localSize {ι : Type} [Fintype ι] [DecidableEq ι]
    {j : ι → FrameChordBond F} {Λ : Finset ι} {lam W C Cb : ℝ} {d : ι → ι → ℝ} {Φ : BondField ι → ℝ} {p : ℝ → ℝ}
    (hSz : localSizeOfQuadraticBoundsStatement) (S : SizeSetting j ρ x lam κ W C d Φ p) (hC : 0 ≤ Cb)
    (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) {T : StepVariable (finiteCells F) → ℝ}
    (h : CellDerivBound ρ x κ Cb Y (bondSpan Y c) (fun b => bondSpanWithCell Y (enclosingCell b.1.1) c) T) :
    HasLocalSize ρ (cutoffFactor ρ p) Φ (fun q => 2 * lpMomentConstant lam W W q) x κ
      (Cb * Real.exp (-(2 ^ 5 * κ * bondSpan Y c))) (embeddedCellDist j Y)
      (fun ζ => T (extendByZero j Λ ζ)) := by
  have hκ := S.rate_pos
  have hx : 0 ≤ x := zero_le_one.trans S.one_le_x
  let A := Real.exp (-(2 ^ 5 * κ * bondSpan Y c))
  let w := fun i => Real.exp (-(2 ^ 6 * κ * embeddedCellDist j Y i))
  have hws : ∑ i, w i ≤ W := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (S.cellSums Y)
    unfold w embeddedCellDist; rw [Real.exp_le_exp]
    nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) (cellSupDist (enclosingCell (j i).1.1) Y))]
  have hb := norm_extendByZero_lt j Λ S.injective S.radius_pos
  have hc (ζ : BondField ι) (hζ : ∀ i, ‖ζ i‖ < ρ) := h.smooth.contDiffAt ((openBalls_isOpen ρ).mem_nhds (hb ζ hζ))
  have hsq (ζ : BondField ι) : x * localSqNorm κ Y (extendByZero j Λ ζ) + 1 ≤ x * ∑ i, w i * ‖ζ i‖ ^ 2 + 1 :=
    add_le_add (mul_le_mul_of_nonneg_left (localSqNorm_extendByZero_le j Λ S.injective κ Y ζ) hx) le_rfl
  have hs := hSz ι ρ x lam κ W W C (2 * (Cb * A)) 0 d Φ p (embeddedCellDist j Y) w
    (fun ζ => T (extendByZero j Λ ζ)) S.radius_pos S.one_le_x S.lam_pos hκ.le S.total_nonneg
    S.total_nonneg (by positivity) S.cutoff S.pseudoMetric S.convexLaw (SizeSetting.distSums j S)
    (fun _ => (Real.exp_pos _).le) hws (fun ζ hζ => contDiffAt_comp_extendByZero j Λ (hc ζ hζ)) ?_ ?_
  · simpa only [HasLocalSize, A, mul_assoc, mul_left_comm, mul_comm] using hs
  · intro ζ hζ; rw [sub_zero]
    refine (h.abs_le _ (hb ζ hζ)).trans ?_; rw [mul_right_comm]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (exp_decay_mono_rate hκ (bondSpan Y c)) hC).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (hsq ζ)
      (add_nonneg (mul_nonneg hx (ObservableSizes.localSqNorm_nonneg κ _ _)) zero_le_one) (by positivity)
  · intro ζ i hζ
    refine (bondGradNorm_comp_extendByZero_le j Λ ((hc ζ hζ).differentiableAt (by simp)) i).trans
      ((h.gradNorm_le _ (j i) (hb ζ hζ)).trans ?_)
    obtain ⟨w1, w2, -⟩ := bondSpanWithCell_bounds Y (enclosingCell (j i).1.1) c
    rw [PatchLocality.cellSupDist_comm] at w2; have he := exp_decay_split_two hκ w1 w2
    have h2 := (mul_sqrt_add_one_le S.one_le_x (ObservableSizes.localSqNorm_nonneg κ Y _)).trans
      (mul_le_mul_of_nonneg_left (hsq ζ) (by positivity))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) he (Real.exp_pos _).le (by positivity)).trans_eq ?_
    unfold A embeddedCellDist; ring
end PartsSizes
open ObservableSizes PartsSizes in
theorem observableSizesStatement_holds (hEB : interpolatedExponentBoundsStatement) (hTr : transportBoundsStatement)
    (hConv : mixturesOfIntermediateLawsConvex) (hS : CellCounting.ExpDecaySumBounded)
    (hSz : localSizeOfQuadraticBoundsStatement) : observableSizesStatement := by
  obtain ⟨C, Ck, hCpos, -, hTransport⟩ := hTr
  have hBudget : EventuallyInParameters fun T =>
      1 ≤ T.coupling ∧ T.chainParams.lam ≤ T.Cs ∧ C (rateParameters T) * (weightTotal hS T.L T.κ + 1) ≤ T.Cs := by
    refine (EventuallyInParameters.coupling_floor 1).map_after_cutoff fun T _ _ => ?_
    refine ⟨max T.chainParams.lam (C (rateParameters T) * (weightTotal hS T.L T.κ + 1)),
      fun Cs hCs E _ => ⟨0, fun _ _ => ⟨0, fun CE _ => ⟨1, fun y hy => ?_⟩⟩⟩⟩
    exact ⟨hy, max_le_iff.mp hCs⟩
  refine ⟨fun T q => 2 * lpMomentConstant T.chainParams.lam (weightTotal hS T.L T.κ) (weightTotal hS T.L T.κ) q, ?_⟩
  have hP := ((EventuallyInParameters.and hEB hTransport).and hConv).and hBudget
  refine EventuallyInParameters.mono_ordered hP ?_
  rintro T hT ⟨⟨⟨he, htr⟩, hcv⟩, hy, hlamC, hCc⟩ t x hx ι _ _ d n w M hw hM M₀ hM₀
  have htor := hM₀.isCubicTopTorus
  have hcold := hM₀.isSmallCurvature; have hx1 : 1 ≤ x := hy.trans hx
  have hρ : 0 < T.ballRadius := div_pos hT.σ_pos (by norm_num)
  have hlam : 0 < T.chainParams.lam := hT.chain_admissible.positivity.2.2.1
  obtain ⟨hW0, hW1⟩ := weightTotal_spec hS hT.odd_L hT.κ_pos
  have hcells := hW1 M₀.frame htor.1 ι (fun b => (M₀.embed b).1) (Subtype.val_injective.comp hM₀.embed_injective)
  have hdist := hM₀.preservesCellDist.isPseudoMetric
  have S : SizeSetting M₀.embed T.ballRadius x T.chainParams.lam T.κ (weightTotal hS T.L T.κ) T.Ct d
    (convexCombinationExponent T.chainParams.lam x w M) T.p := ⟨hρ, hx1, hlam,
    hT.κ_pos, hW0, hT.cutoff, hdist, hcv t x hx ι d n w M hw hM, hM₀.embed_injective, hM₀.preservesCellDist, hcells⟩
  have hCs0 : 0 ≤ T.Cs := hlam.le.trans hlamC
  have cell (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Y : M₀.frame.Cell) {k : ℕ}
    (c : Fin k → M₀.frame.Site M₀.frame.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hk3 : k ≤ 3) (hX : AreUnitVectors X) : CellDerivBound T.ballRadius x T.κ T.Cs Y
    (bondSpan Y c) (fun b => bondSpanWithCell Y (enclosingCell b.1.1) c) (fun η => bondDeriv
    (fun V' => interpolatedBlockExponent s T.a T.chainParams.ρA x (frameRadius x) Y V' η) M₀.topField c X) := by
    obtain ⟨hb, regular⟩ := he t x hx M₀.frame M₀.topField s htor hcold hs0 hs1
    have hs4 := fun (η : StepVariable (finiteCells M₀.frame)) (hη : ∀ b, ‖η b‖ < T.ballRadius) =>
      regular.smooth (k + 1) Y η k c X (fun b => (hη b).le)
    exact cellDerivBound_of_partsBounds Calculus.iteratedFDerivParamDiff_holds hb hCs0 Y hk3 c X hX hs4
      (zero_le_one.trans hx1)
  refine ⟨fun s Y k c X hs0 hs1 hk3 hX => ?_, fun s Y hs0 hs1 => ?_,
    fun s ε h y k c X hs0 hs1 hε hfam hk2 hX => ?_⟩
  · exact (cell s hs0 hs1 Y c X hk3 hX).localSize (Λ := M₀.active) (Cb := T.Cs) hSz S hCs0 Y c
  · let c : Fin 0 → M₀.frame.Site M₀.frame.top × Fin 4 := Fin.elim0
    have h := cell s hs0 hs1 Y c Fin.elim0 (by omega) (fun i => i.elim0)
    have hq := CellDerivBound.sub_cellQuadratic (lam := T.chainParams.lam) (by simp [bondSpan])
      (zero_le_one.trans hx1) hCs0 hlam.le
      (fun b hb => by simp [hb, bondSpanWithCell, bondSpan, Finset.univ_unique, siteSupDist]) h
    simpa only [bondDeriv, iteratedFDeriv_zero_apply, TopVariation.leftTranslate_bondSpread_zero,
      show bondSpan Y c = 0 by simp [bondSpan]] using hq
  · have hη₃ := hT.η₃_pos; have hη₁ := hT.η₃_le_one
    have h3 : ε ≤ ε / T.η₃ := (le_div_iff₀ hη₃).mpr (by nlinarith); have hE := runningMax_le hε h3 k hk2
    exact hasLocalSize_expansionDeriv (Cc := T.Cs) (e' := fun i => if i = 3 then ε / T.η₃ else ε)
      hSz S h y (hCpos (rateParameters T)).le hCc
      (by split_ifs <;> positivity)
      (fun η hη => isTransportBounded_of htr hx hε.le (hε.le.trans h3) hfam htor hcold hs0 hs1
        (fun b => (hη b).le)) k c X hk2 hX hE
end YangMills.Construction.Interpolation
end
end
namespace YangMills.Construction
open BlockAverages SummableBounds Interpolation IteratedDerivative Estimates FamilyNorms
namespace ColdStepAtMirrorFrames
-- Perturbations
variable {F : BlockFrame} {s a ρA : ℝ} {m : ℕ} {V : F.GaugeField F.top}
theorem bondSpanWithCell_le_diameter {k : ℕ} {P : Finset F.Cell} {Y z : F.Cell} {c : Fin k → F.Site F.top × Fin 4}
    (hY : Y ∈ P) (hz : z ∈ P) (hc : ∀ l, (c l).1 ∈ P) : bondSpanWithCell Y z c ≤ cellSetDiameter P := by
  unfold bondSpanWithCell; refine Interpolation.bondSpan_le_cellSetDiameter hY fun l => ?_
  exact Fin.cases (by simpa using hz) (fun i => by simpa using hc i) l
end ColdStepAtMirrorFrames

namespace BlockMeans.CentredExpansionContDiff
open ColdStepAtMirrorFrames
variable {F : BlockFrame} {star : Bool}
theorem contDiffAt_centredExpansion {T : StepParameters} {C : ℝ} {Ck : ℕ → ℝ} (hTr : TransportBoundsAt T C Ck)
    {t : ℕ} {x ε ε₃ : ℝ} {f : LocalFamily} (hx : T.coupling ≤ x) (hε : 0 ≤ ε) (hε₃ : 0 ≤ ε₃)
    (hf : HasBoundedDerivatives T.L t T.n₀ T.σ T.decayRate 3 (fun j => if j = 3 then ε₃ else ε) f)
    {V : F.GaugeField F.top} (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (y : F.Site F.depth)
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
    ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      centredExpansion star T.a T.chainParams.ρA (frameRadius x) f y q.2
        (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η) := by
  have h := hTr x t 3 (fun j => if j = 3 then ε₃ else ε) f F V (segmentEnd star) η hx le_rfl (by norm_num)
    (fun j => show 0 ≤ if j = 3 then ε₃ else ε by
      split_ifs <;> assumption) hf hF hV
      (by cases star <;> simp [segmentEnd]) (by cases star <;> simp [segmentEnd]) hη
  simpa only [interpolatedExpansion_segmentEnd] using!
    (Estimates.joint_contDiffAt_of_high_order_displacements (order := 3)
      (G := interpolatedExpansion (segmentEnd star) T.a T.chainParams.ρA (frameRadius x) f y)
      (fun l j b u c X _ hu hX => by exact_mod_cast h.smooth y l j b u c X hu hX) c X)
end BlockMeans.CentredExpansionContDiff
end YangMills.Construction
