import Solution.Minimizers.Defects.AShellIsFilled  import Solution.Response.Frames.ChartVariationOnABond  set_option autoImplicit false
noncomputable section  open YangMills.Construction.BlockAverages  namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion in
def adjointAction (g : UnitQuaternion) (X : imaginaryQuaternions) : imaginaryQuaternions := ⟨(g : ℍ[ℝ]) * (X : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]), by
    have hX : (X : ℍ[ℝ]).re = 0 := X.2
    show ((g : ℍ[ℝ]) * (X : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = 0
    have hs : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (g : ℍ[ℝ]) := rfl; rw [hs]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hX]
    ring⟩
end YangMills.Construction.ColdStepAtMirrorFrames  end  namespace YangMills.Construction.ColdStepAtMirrorFrames
def CutoffFactorIsRadialCutoff : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p → IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)
theorem cutoff_mono {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < ρ) : p a ≤ p b := by refine (hp.convex.le_max_of_mem_Icc (x := 0) (y := b) (z := a) ⟨le_rfl, hρ⟩ ⟨ha.trans hab, hb⟩ ⟨ha, hab⟩).trans (max_le ?_ le_rfl); rw [hp.vanish_small 0 le_rfl (by positivity)]; exact hp.nonneg_of_lt (ha.trans hab) hb
noncomputable section  open YangMills.Construction.BlockAverages  variable {F : BlockFrame}
def AdjointActionLinearIsometry : Prop := ∀ g : UnitQuaternion, ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ v, toImaginary (A v) = adjointAction g (toImaginary v)
open scoped Quaternion
def blockConstantGauge (γ : F.Cell → UnitQuaternion) : F.Site F.depth → UnitQuaternion := fun x => γ (enclosingCell x)
structure ChartEquivariance (F : BlockFrame) (a : ℝ) : Prop where
  energy_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion) (W : F.GaugeField F.depth) (V : F.GaugeField F.top), blockEnergy a (finiteCells F) F.depth (gaugeTransform (blockConstantGauge γ) W) (gaugeTransform γ V) = blockEnergy a (finiteCells F) F.depth W V
  chartedField_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top), chartedField (fun x i => adjointAction (γ (enclosingCell x)) (w x i)) (gaugeTransform γ V) = gaugeTransform (blockConstantGauge γ) (chartedField w V)
  norm_contourAverage_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion) (W : F.GaugeField F.depth) (c : F.Site F.top × Fin 4), ‖contourAverage (gaugeTransform (blockConstantGauge γ) W) c‖ = ‖contourAverage W c‖
  energy_translate : ∀ (h : F.Cell) (W : F.GaugeField F.depth) (V : F.GaugeField F.top), blockEnergy a (finiteCells F) F.depth (translateField (cellCentre F.depth h) W) (translateField h V) = blockEnergy a (finiteCells F) F.depth W V
  chartedField_translate : ∀ (h : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top), chartedField (fun x i => w (x - cellCentre F.depth h) i) (translateField h V) = translateField (cellCentre F.depth h) (chartedField w V)
  contourAverage_translate : ∀ (h : F.Cell) (W : F.GaugeField F.depth) (c : F.Site F.top × Fin 4), contourAverage (translateField (cellCentre F.depth h) W) c = contourAverage W (c.1 - h, c.2)
  chordBonds_translate : ∀ (h : F.Cell) (b : F.Site F.depth × Fin 4), (b.1 + cellCentre F.depth h, b.2) ∈ chordBonds (finiteCells F) ↔ b ∈ chordBonds (finiteCells F)
  enclosingCell_translate : ∀ (h : F.Cell) (x : F.Site F.depth), enclosingCell (x + cellCentre F.depth h) = enclosingCell x + h
  depth_sites : ∀ x : F.Site F.depth, x ∈ sitesOfCells (finiteCells F) F.depth
  top_bonds : ∀ c : F.Site F.top × Fin 4, c ∈ innerBonds (finiteCells F) F.top
  mem_chordBonds_of_not_tree : ∀ b : F.Site F.depth × Fin 4, ¬ IsAxialTreeBond b → b ∈ chordBonds (finiteCells F)
def chartEquivarianceStatement : Prop := ∀ (F : BlockFrame) (a : ℝ), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → ChartEquivariance F a
open scoped Classical
def adjointMap (g : UnitQuaternion) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions where
  toFun := adjointAction g
  map_add' u v := Subtype.ext (by simp [adjointAction, mul_add, add_mul])
  map_smul' c v := Subtype.ext (by simp [adjointAction])
end  end YangMills.Construction.ColdStepAtMirrorFrames  noncomputable section  namespace YangMills.Construction.Estimates  open BlockAverages ColdStepAtMirrorFrames  variable {F : BlockFrame}
def mixedDerivAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j i : ℕ} (G : F.GaugeField j → E) (W : F.GaugeField j) (A : Fin i → F.Site j → Fin 4 → imaginaryQuaternions) : E := iteratedFDeriv ℝ i (fun τ : Fin i → ℝ => G (leftTranslate (fun x b => ∑ l, τ l • A l x b) W)) 0 fun l => Pi.single l 1
def motionComponent {j p r : ℕ} (α : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions) (e : Fin r → Fin p) : F.Site j → Fin 4 → imaginaryQuaternions := fun x b => iteratedFDeriv ℝ r (fun τ => α τ x b) 0 fun l => Pi.single (e l) 1
end YangMills.Construction.Estimates  open scoped Topology  open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Estimates  namespace YangMills.Construction.GaugeAlongMotion  variable {F : BlockFrame}  end YangMills.Construction.GaugeAlongMotion  end  namespace YangMills.Construction.Estimates  open scoped Topology  open BlockAverages ColdStepAtMirrorFrames  variable {F : BlockFrame}  open MeasureTheory
