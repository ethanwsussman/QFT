import YangMills.Expansion.Observables.LocalChainAboveALevel
import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
import YangMills.Response.Frames.SmallUnitsAndTheirLogarithms
import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
open scoped Quaternion
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts TopLevelSites WeightedResponses
open scoped Classical
variable {L n : ℕ} [NeZero L] [NeZero n]
namespace MaxwellStepProof
variable {u : ℕ}
theorem mem_chartBonds_iff (hL : Odd L) (h2 : 2 ≤ n) (b : TorusBond (n * L)) :
    b ∈ chartBonds L n ↔ ¬ IsAxialTreeBond (F := torusFrame L u n) (frameBond L u b) := by
  have : NeZero (n * (stepBlockFrame L n).blockSide) := inferInstanceAs (NeZero (n * L))
  have : NeZero (n * (torusFrame L u n).blockSide) := inferInstanceAs (NeZero (n * L))
  have t1 := isAxialTreeBond_torusSiteInFrame_iff (F := stepBlockFrame L n) (n := n) (fun _ => rfl) hL h2 b.1 b.2
  have t2 := isAxialTreeBond_torusSiteInFrame_iff (F := torusFrame L u n) (n := n) (fun _ => rfl) hL h2 b.1 b.2
  rw [chartBonds, Finset.mem_filter]
  exact ⟨fun h ht => h.2 (t1.2 (t2.1 ht)), fun h => ⟨Finset.mem_univ _, fun ht => h (t2.2 (t1.1 ht))⟩⟩
noncomputable def imIComponent : imaginaryQuaternions →L[ℝ] ℝ :=
  (BondMoves.LocalReparametrization.imaginaryCoord 0).comp imaginaryQuaternions.subtypeL
theorem neg_re_mul_unitGenerator (v : imaginaryQuaternions) :
    -((v : ℍ[ℝ]) * (unitGenerator : ℍ[ℝ])).re = (v : ℍ[ℝ]).imI := by
  rw [Quaternion.re_mul]; simp [unitGenerator]
theorem responseKernel_eq (a ρ : ℝ) (u : ℕ) (b : TorusBond (n * L)) (c : TorusBond n) : responseKernel a ρ L u b c =
      imIComponent (bondDeriv (torusCoordinate a ρ (frameBond L u b))
        (uniformField (torusFrame L u n) (torusFrame L u n).top)
        ![(torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1, c.2)] ![unitGenerator]) +
      if IsCrossingBond (F := torusFrame L u n) (frameBond L u b) ∧
          (parentBlock L b.1, b.2) = c then 1 else 0 := by
  unfold responseKernel minimizerResponse frameBond
  rw [neg_re_mul_unitGenerator]; refine congrArg (_ + ·) (if_congr ?_ rfl rfl)
  have : NeZero (n * (torusFrame L u n).blockSide) := inferInstanceAs (NeZero (n * L))
  have hinj : Function.Injective (torusSiteInFrame (n := n) (torusFrame L u n) (torusFrame L u n).top) :=
    Function.LeftInverse.injective (toTorusSite_torusSiteInFrame (fun i => period_top i))
  have hcell : enclosingCell (frameBond L u b).1 = torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top
    (parentBlock L b.1) := enclosingCell_torusSiteInFrame (F := torusFrame L u n) (n := n) (fun _ => rfl) b.1
  simp only [frameBond] at hcell; rw [hcell, hinj.eq_iff, Prod.ext_iff]
end MaxwellStepProof
open MaxwellStepProof (frameBond)
theorem SharedEstimates.mem_chartBonds_iff (hL : Odd L) (hn : 2 ≤ n) (u : ℕ) (c : TorusBond (n * L)) :
    c ∈ chartBonds L n ↔ frameBond L u c ∈ chordBonds (finiteCells (torusFrame L u n)) := by
  exact (MaxwellStepProof.mem_chartBonds_iff (u := u) hL hn c).trans
    (blocksCoverLowerLevel.mem_chordBonds_iff hL (fun _ => Nat.pos_of_ne_zero (NeZero.ne n)) (frameBond L u c)).symm
theorem responseKernel_eq_zero_of_tree (hL : Odd L) (hn : 2 ≤ n) (a ρA : ℝ) (u : ℕ) {b : TorusBond (n * L)}
    (c : TorusBond n) (hb : b ∉ StepCosts.chartBonds L n) : responseKernel a ρA L u b c = 0 := by
  have ht : IsAxialTreeBond (F := torusFrame L u n) (frameBond L u b) :=
    Classical.byContradiction fun h => hb ((MaxwellStepProof.mem_chartBonds_iff hL hn b).2 h)
  have hw : (ColdStepAtMirrorFrames.torusCoordinate a ρA (frameBond L u b) :
      (torusFrame L u n).GaugeField (torusFrame L u n).top → BlockAverages.imaginaryQuaternions) = fun _ => 0 := funext fun V => by
    unfold ColdStepAtMirrorFrames.torusCoordinate BlockAverages.minimizingBondCoordinate
      BlockAverages.minimizingCoordinates
    split_ifs with h
    · exact h.choose_spec.1 (StepCosts.torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1, b.2)
        fun hm => (Finset.mem_filter.1 hm).2 ht
    · rfl
  rw [MaxwellStepProof.responseKernel_eq, hw, if_neg (fun h => ht.1 h.1)]
  unfold ColdStepAtMirrorFrames.bondDeriv; simp
theorem responseMap_eq_zero_of_tree (hL : Odd L) (hn : 2 ≤ n) (a ρA : ℝ) (u : ℕ) (B : TorusBond n → ℝ)
    (b : TorusBond (n * L)) (hb : b ∉ StepCosts.chartBonds L n) : responseMap a ρA L u B b = 0 := by
  unfold responseMap
  exact Finset.sum_eq_zero fun c _ => by rw [responseKernel_eq_zero_of_tree hL hn a ρA u c hb, zero_mul]
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
noncomputable def flatCoefficient (a ρ : ℝ) (X : imaginaryQuaternions) (b : F.Site F.depth × Fin 4) (c : F.Cell × Fin 4) : ℝ :=
  -(((bondDeriv (torusCoordinate a ρ b) (flatTopField (F := F)) ![c] ![X] : imaginaryQuaternions) : ℍ[ℝ]) *
    (X : ℍ[ℝ])).re
noncomputable def flatLinearPart (a ρ : ℝ) (X : imaginaryQuaternions) (b : F.Site F.depth × Fin 4)
    (D : F.Cell → Fin 4 → imaginaryQuaternions) : imaginaryQuaternions :=
  ∑ z ∈ finiteCells F, ∑ i : Fin 4, flatCoefficient a ρ X b (z, i) • D z i
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages hiding adjointAction
open LumpContours ColdStepAtMirrorFrames ColdStepAtMirrorFrames.BlockOffsets
  ColdStepAtMirrorFrames.SmallUnits TorusFields TorusLumps RenormalizationStepParameters StepSettings StepCosts StepReturn
  WeightedResponses
namespace LogarithmOneStep
theorem norm_minimalLog_le_two_mul (u : UnitQuaternion) :
    ‖minimalLog u‖ ≤ 2 * _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne u := by
  exact GaugeFixing.norm_minimalLog_le u
variable {ℓ : TorusLumps.StepParameters} {n : ℕ} [NeZero n]
noncomputable def frameLieForm (F : BlockFrame) (B : TorusBond n → imaginaryQuaternions) :
    F.Cell → Fin 4 → imaginaryQuaternions := fun z l => B (toTorusSite n z, l)
open Classical in
theorem responseOfLieForm_eq (a ρ : ℝ) (u : ℕ) (B : TorusBond n → imaginaryQuaternions) (b : TorusBond (n * ℓ.side)) :
    responseOfLieForm a ρ ℓ.side u B b = flatLinearPart (F := torusFrame ℓ.side u n) a ρ unitGenerator
          (torusSiteInFrame (torusFrame ℓ.side u n) (torusFrame ℓ.side u n).depth b.1, b.2)
          (frameLieForm (torusFrame ℓ.side u n) B) +
        (if IsCrossingBond (F := torusFrame ℓ.side u n)
            (torusSiteInFrame (torusFrame ℓ.side u n) (torusFrame ℓ.side u n).depth b.1, b.2)
          then B (parentBlock ℓ.side b.1, b.2) else 0) := by
  set F := torusFrame ℓ.side u n with hF
  have hn : ∀ i, F.extent i = n := fun _ => rfl
  have hpt := TopLevelSites.period_top_of_extent (F := F) hn
  have hinj : Function.Injective (torusSiteInFrame (n := n) F F.top) :=
    Function.LeftInverse.injective (TopLevelSites.toTorusSite_torusSiteInFrame hpt)
  set bx : F.Site F.depth × Fin 4 := (torusSiteInFrame F F.depth b.1, b.2) with hbx
  unfold responseOfLieForm
  have e0 (c : TorusBond n) : responseKernel a ρ ℓ.side u b c =
      flatCoefficient a ρ unitGenerator bx (torusSiteInFrame F F.top c.1, c.2) +
        (if IsCrossingBond bx ∧ (parentBlock ℓ.side b.1, b.2) = c then 1 else 0) := by
    rw [flatCoefficient, MaxwellStepProof.neg_re_mul_unitGenerator]
    exact MaxwellStepProof.responseKernel_eq a ρ u b c
  simp only [e0, add_smul, Finset.sum_add_distrib]; congr 1
  · unfold flatLinearPart frameLieForm
    rw [← TopLevelSites.cellsOfSites_univ hn]; unfold cellsOfSites
    erw [Finset.sum_image hinj.injOn, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
    rw [TopLevelSites.toTorusSite_torusSiteInFrame hpt y]
  · by_cases hcr : IsCrossingBond bx <;> simp [hcr, ite_smul]
end LogarithmOneStep
end YangMills.Construction.ResponseInTheExpansion
