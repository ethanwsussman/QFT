import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Polymers.Frames.FormsOfTheTermsOfTheStep
import YangMills.Polymers.Frames.KernelsOfTheChartEnergy
namespace YangMills.Construction
open BlockAverages
namespace ColdStepAtMirrorFrames.ExponentConvexity
open scoped Classical
noncomputable def imaginaryCLM : BondVector →L[ℝ] imaginaryQuaternions :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
theorem imaginaryCLM_apply (v : BondVector) : imaginaryCLM v = toImaginary v := rfl
theorem norm_imaginaryCLM (v : BondVector) : ‖imaginaryCLM v‖ = ‖v‖ :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
variable {F : BlockFrame}
abbrev ChordBond (F : BlockFrame) : Type := ↥(chordBonds (finiteCells F))
theorem stepCoordinates_smul_bondVariation (b : ChordBond F) (e : BondVector) (u : ℝ) (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (u • (bondVariation b e : StepVariable (finiteCells F))) x i =
      if (x, i) = b.1 then u • imaginaryCLM e else 0 := by
  unfold stepCoordinates; split
  · simp only [Pi.smul_apply, bondVariation, Pi.single_apply, Subtype.ext_iff]
    split <;> simp [← imaginaryCLM_apply]
  · rename_i h
    exact (if_neg (show (x, i) ≠ b.1 from fun h' => h (h'.symm ▸ b.2))).symm
theorem stepCoordinates_bondDirection (b : ChordBond F) (e : BondVector) (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (bondVariation b e : StepVariable (finiteCells F)) x i =
      directionCoordinate (.inl (b.1.1, b.1.2, toImaginary e) : ChartDirection F) x i := by
  simpa only [one_smul, directionCoordinate, imaginaryCLM_apply, Prod.ext_iff, eq_comm] using
    stepCoordinates_smul_bondVariation b e 1 x i
theorem add_stepCoordinates_eq_update (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (b : ChordBond F) (e : BondVector) (u : ℝ) :
    (fun x i => w x i + stepCoordinates (u • (bondVariation b e : StepVariable (finiteCells F))) x i) =
      Function.update w b.1.1 (Function.update (w b.1.1) b.1.2 (w b.1.1 b.1.2 + u • imaginaryCLM e)) := by
  obtain ⟨⟨y, j⟩, hy⟩ := b
  funext x i; rw [stepCoordinates_smul_bondVariation]
  by_cases hx : x = y
  · subst x
    by_cases hi : i = j <;> simp [hi]
  · simp [hx]
theorem bondPartialDeriv_eq_chartedSlope {a : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {V : F.GaugeField F.top} (hA : DifferentiableAt ℝ (chartedEnergyAt a w V) 0) (b : ChordBond F) (e : BondVector) :
    bondPartialDeriv (chartedEnergyAt a w V) b 0 e = chartedSlope a w V b.1 (imaginaryCLM e) := by
  rw [bondPartialDeriv, ← hA.lineDeriv_eq_fderiv]
  simp only [lineDeriv, zero_add, chartedEnergyAt, add_stepCoordinates_eq_update, chartedSlope]
/-- A directional slope bound controls the total Fréchet derivative. The
slope identity itself is used only at points of differentiability. -/
theorem mul_abs_bondPartialDeriv_le_one {a x : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {V : F.GaugeField F.top}
    (hs : ∀ b ∈ chordBonds (finiteCells F), ∀ e : imaginaryQuaternions, ‖e‖ = 1 → x * |chartedSlope a w V b e| ≤ 1)
    (b : ChordBond F) (e : BondVector) (he : ‖e‖ = 1) : x * |bondPartialDeriv (chartedEnergyAt a w V) b 0 e| ≤ 1 := by
  by_cases hd : DifferentiableAt ℝ (chartedEnergyAt a w V) 0
  · rw [bondPartialDeriv_eq_chartedSlope hd]; exact hs b.1 b.2 (imaginaryCLM e) (by rw [norm_imaginaryCLM, he])
  · unfold bondPartialDeriv; rw [fderiv_zero_of_not_differentiableAt hd]; simp
end ColdStepAtMirrorFrames.ExponentConvexity
namespace ColdStepAtMirrorFrames.ChartEnergyRows
open ExponentConvexity (ChordBond imaginaryCLM)
variable {F : BlockFrame}
noncomputable def bondDirection (b : ChordBond F) (e : BondVector) : ChartDirection F :=
  .inl (b.1.1, b.1.2, imaginaryCLM e)
theorem chartRestriction_bondDirection {k : ℕ} (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (b : Fin k → ChordBond F) (e : Fin k → BondVector) (σ : Fin k → ℝ) :
    chartRestriction a w V (fun l => bondDirection (b l) (e l)) σ =
      chartedEnergyAt a w V (∑ l, σ l • (bondVariation (b l) (e l) : StepVariable (finiteCells F))) := by
  have ht : leftTranslate (fun y i => ∑ l, σ l • directionMove (bondDirection (b l) (e l)) y i) V = V :=
    funext fun y => funext fun i => by
      simp [leftTranslate, bondDirection, directionMove, BlockAverages.expUnit_at_zero]
  simp only [chartRestriction, chartedEnergyAt, ht]; congr 1; funext x i
  change _ = w x i + stepCoordinateMap (finiteCells F) x i (∑ l, σ l • bondVariation (b l) (e l))
  rw [map_sum]; congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]; exact congrArg (σ l • ·) (ExponentConvexity.stepCoordinates_bondDirection (b l) (e l) x i).symm
theorem contDiffAt_chartedEnergyAt {a : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top}
    (h : ∀ (k : ℕ) (q : Fin k → ChartDirection F), AnalyticAt ℝ (chartRestriction a w V q) 0) :
    ContDiffAt ℝ 3 (chartedEnergyAt a w V) 0 := by
  set en := Fintype.equivFin (ChordBond F × Fin 3) with hen
  set N := Fintype.card (ChordBond F × Fin 3) with hN
  set b : Fin N → ChordBond F := fun l => (en.symm l).1 with hb
  set e : Fin N → BondVector := fun l => EuclideanSpace.single (en.symm l).2 1 with he
  have h1 := (h N fun l => bondDirection (b l) (e l)).contDiffAt (n := 3)
  set tau : StepVariable (finiteCells F) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun l => (EuclideanSpace.proj (𝕜 := ℝ) (en.symm l).2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ChordBond F => BondVector) (en.symm l).1)
    with htau
  have h2 : ContDiffAt ℝ 3 (chartRestriction a w V (fun l => bondDirection (b l) (e l))) (tau 0) := by
    simpa using h1
  have h3 := ContDiffAt.comp (0 : StepVariable (finiteCells F)) h2 tau.contDiff.contDiffAt
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_); simp only [Function.comp]
  rw [chartRestriction_bondDirection]; congr 1
  conv_lhs => rw [eq_sum_bondBasisVector η]
  refine Fintype.sum_equiv en _ _ fun p => ?_; simp [htau, hb, he, bondBasisVector]
end ColdStepAtMirrorFrames.ChartEnergyRows
namespace ColdStepAtMirrorFrames.ChartedEnergyLocal
variable {F : BlockFrame}
open ChartEnergyRows (bondDirection)
theorem chartMixedDeriv_eq_iteratedFDeriv (a : ℝ) (p : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (bs : Fin k → ↥(chordBonds (finiteCells F))) (es : Fin k → BondVector)
    (hf : ContDiffAt ℝ k (chartedEnergyAt a p V) 0) : chartMixedDeriv a p V (fun l => bondDirection (bs l) (es l)) =
    iteratedFDeriv ℝ k (chartedEnergyAt a p V) 0 (fun l => bondVariation (bs l) (es l)) := by
  let L := (Fintype.linearCombination ℝ
    (fun l => (bondVariation (bs l) (es l) : StepVariable (finiteCells F)))).toContinuousLinearMap
  have e : chartRestriction a p V (fun l => bondDirection (bs l) (es l)) = chartedEnergyAt a p V ∘ L :=
    funext fun σ => ChartEnergyRows.chartRestriction_bondDirection a p V bs es σ
  have h : ContDiffAt ℝ k (chartedEnergyAt a p V) (L 0) := by simpa using hf
  have hs (l) : L (Pi.single l 1) = bondVariation (bs l) (es l) := by simp [L]
  unfold chartMixedDeriv
  rw [e, IteratedDerivative.iteratedFDeriv_comp_linearAt L h, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [hs]
/-- A bound on unit directions extends to arbitrary bond vectors. The diameter
dominates the distance between each ordered pair of bonds, regardless of the vectors. -/
theorem chartDerivative_le {a δ K C : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {V : F.GaugeField F.top} {k : ℕ} (hf : ContDiffAt ℝ k (chartedEnergyAt a w V) 0)
    (hkernel : ∀ q : Fin k → ChartDirection F, (∀ i, ‖directionVector (q i)‖ = 1) →
      |chartMixedDeriv a w V q| ≤ K * Real.exp (-(δ * directionDiameter q)))
    (bs : Fin k → FrameChordBond F) (es : Fin k → BondVector)
    (hb : ∀ d : ℕ, (∀ i j, chordBondDist F (bs i) (bs j) ≤ d) → K * Real.exp (-(δ * d)) ≤ C) :
    |iteratedFDeriv ℝ k (chartedEnergyAt a w V) 0
      (fun i => bondVariation (bs i) (es i))| ≤ (∏ i, ‖es i‖) * C := by
  let M := iteratedFDeriv ℝ k (chartedEnergyAt a w V) 0
  apply UnitSphereBounds.norm_le_prod_of_unit_slots (g := fun u => M fun i => bondVariation (bs i) (u i))
    (UnitSphereBounds.exists_unit_smul_of_unit (EuclideanSpace.single 0 1 : BondVector) (by simp))
  · intro s u
    have sv : (fun i => (bondVariation (bs i) (s i • u i) : StepVariable (finiteCells F))) =
        fun i => s i • bondVariation (bs i) (u i) := funext fun i => Pi.single_smul' (bs i) (s i) (u i)
    rw [sv, M.map_smul_univ]
  · intro u hu; let q := fun i => bondDirection (bs i) (u i)
    have h := hkernel (fun i => bondDirection (bs i) (u i)) fun i =>
      (ExponentConvexity.norm_imaginaryCLM (u i)).trans (hu i)
    rw [chartMixedDeriv_eq_iteratedFDeriv a w V bs u hf] at h
    refine h.trans (hb (directionDiameter q) fun i j => ?_)
    exact Nat.cast_le.mpr (show cellSupDist (directionCell (q i)) (directionCell (q j)) ≤ directionDiameter q from
      Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun k => cellSupDist (directionCell (q i)) (directionCell (q k))) (Finset.mem_univ j)))
end ColdStepAtMirrorFrames.ChartedEnergyLocal
end YangMills.Construction
