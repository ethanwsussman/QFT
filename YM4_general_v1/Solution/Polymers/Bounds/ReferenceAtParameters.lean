import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  import Solution.Response.Frames.ChartVariationOnABond  import Solution.Polymers.Contours.GroundsAndGas  set_option autoImplicit false
namespace YangMills.Construction  open ColdStepAtMirrorFrames  namespace RenormalizationStepParameters.ParameterAssignment  variable (T : ParameterAssignment)
def Compatible (c : ColdChainParameters) : Prop := c.δ₁ = T.δ₁ ∧ c.lam = T.lam ∧ c.ρA = T.ρA ∧ c.σA = T.σA ∧ c.cg = T.cg ∧ c.N = T.N ∧ c.δ₂ = T.δc ∧ c.Admissible T.coupling T.side
noncomputable def stepParamsAt (c : ColdChainParameters) (k : ℕ) (y : ℝ) : StepParameters := ⟨T.coupling, T.side, c, T.Ct, T.rt, T.η₃, k, T.threshold, T.cutoff, T.Cs, T.E, T.n₀, T.CE, y⟩
def HoldsFrom (P : StepParameters → Prop) : Prop := ∃ (c : ColdChainParameters) (k : ℕ), T.Compatible c ∧ ∀ y : ℝ, T.yC ≤ y → P (T.stepParamsAt c k y)
end RenormalizationStepParameters.ParameterAssignment  end YangMills.Construction  noncomputable section  namespace YangMills.Construction.StepSettings  open TorusFields TorusLumps StepCosts  section  open scoped Classical
/- The normalizing constant only needs the number of free coordinates
in a reference block. No formula for this cardinality is required. -/
def ChartBondCount.isTree (L : ℕ) (e : (Fin 4 → Fin L) × Fin 4) : Prop := let offset := fun i => ((e.1 i : ℕ) : ℤ) - ((L : ℤ) - 1) / 2
  offset e.2 ≠ ((L : ℤ) - 1) / 2 ∧ ∀ l, e.2 < l → offset l = 0
def chartBondCount (L : ℕ) : ℕ := (Finset.univ.filter fun e => ¬ ChartBondCount.isTree L e).card
end
open Classical in
def ChartBondCountPerBlock : Prop := ∀ (L n : ℕ) [NeZero L] [NeZero n], Odd L → 2 ≤ n → ∀ Y : TorusSite n, ((chartBonds L n).filter fun b => parentBlock L b.1 = Y).card = chartBondCount L
end YangMills.Construction.StepSettings  section  open MeasureTheory  namespace YangMills.Construction  open BlockAverages ColdStepAtMirrorFrames  namespace ReferenceDensity  variable {F : BlockFrame}
def chartedEnergyAtMinimizer (a ρ : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ := chartedEnergy a (coordsAboveFrame true a ρ 0 V η) V
abbrev ChartCoord (F : BlockFrame) : Type := (FrameChordBond F) × Fin 3
def chartedHessian (a ρ : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : Matrix (ChartCoord F) (ChartCoord F) ℝ := fun i j => secondDerivAlong (chartedEnergyAtMinimizer a ρ V) η (bondVariation i.1 (EuclideanSpace.single i.2 1)) (bondVariation j.1 (EuclideanSpace.single j.2 1))
end ReferenceDensity  end YangMills.Construction  end  end  namespace YangMills.Construction.CouplingFlow
noncomputable def slopeConst (L : ℕ) : ℝ := 11 / (3 * Real.pi ^ 2) * Real.log L
def HasAverageSlope (b : ℕ → ℝ) (s c : ℝ) : Prop := ∀ i j : ℕ, i ≤ j → |∑ k ∈ Finset.Ico i j, b k - ((j : ℝ) - i) * s| ≤ 2 * c
def StaysAbove (X : ℝ) (x : ℕ → ℝ) (t : ℕ) : Prop := ∀ k ≤ t, X ≤ x k
def FollowsFlowAbove (b : ℕ → ℝ) (X Z ε : ℝ) (x : ℕ → ℝ) : Prop := ∀ k, StaysAbove X x k → Z ≤ x k → |x (k + 1) - (x k - b k)| ≤ ε
variable {y C : ℝ}
open Finset in
theorem drop_of_slope {b x : ℕ → ℝ} {s c X : ℝ} (hC : C ≤ s / 4) (ha : HasAverageSlope b s c) (h : FollowsFlowAbove b X y C x) (hy : y ≤ X) (i j : ℕ) (hij : i ≤ j) (hl : ∀ l < j, X ≤ x l) : 3 / 4 * s * ((j : ℝ) - i) - 2 * c ≤ x i - x j := by
  have hsum : ∑ k ∈ Ico i j, (x (k+1) - x k + b k) ≤ ∑ _k ∈ Ico i j, s / 4 := sum_le_sum fun k hk => by have hk' := (mem_Ico.mp hk).2; have hstep := h k (fun l hlk => hl l (hlk.trans_lt hk')) (hy.trans (hl k hk')); linarith [(abs_le.mp hstep).2]
  rw [sum_add_distrib, sum_Ico_sub _ hij, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hij] at hsum; linarith [(abs_le.mp (ha i j hij)).1]
end YangMills.Construction.CouplingFlow  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {c₁ c₂ : StepParameters → Prop}
theorem EventuallyInParameters.and (h₁ : EventuallyInParameters c₁) (h₂ : EventuallyInParameters c₂) : EventuallyInParameters fun T => c₁ T ∧ c₂ T := eventuallyInParameters_iff.mpr ((eventuallyInParameters_iff.mp h₁).and (eventuallyInParameters_iff.mp h₂))
