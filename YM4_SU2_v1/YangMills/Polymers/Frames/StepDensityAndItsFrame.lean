import YangMills.Polymers.Bounds.PropertiesOfIntermediateFrames
noncomputable section
open scoped Quaternion
open YangMills.Construction.BlockAverages

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
def frameDecayBound (Cf δ₂ : ℝ) (m : ℕ) : ℝ := Cf * Real.exp (-(δ₂ / 4 * m))
def frameDeviation (a ρ : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : ℍ[ℝ] :=
  (bondFrameCoord a ρ m b V : ℍ[ℝ]) - torusCoordinate a ρ b V
def frameCoordField (star : Bool) (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun z i => stepFrame star a ρ m (z, i) V
def IsCoarseBondInBox (y : F.Cell) (r : ℕ) (c : F.Site F.top × Fin 4) : Prop :=
  ∃ u : (Fin 4 → ℤ) × Fin 4, BondWithinRadius r u ∧ c = (y + siteOfCoords F.top u.1, u.2)
def FrameNearMinimizer (a ρ δ₂ Cf σ : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop :=
  ∀ b ∈ chordBonds (finiteCells F), ‖frameDeviation a ρ m b V‖ ≤ frameDecayBound Cf δ₂ m * σ ∧
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 →
      AreUnitVectors X → ‖bondDeriv (bondFrameCoord a ρ m b) V c X - bondDeriv (torusCoordinate a ρ b) V c X‖ ≤
        Cf * Real.exp (-(δ₂ / 4 * ((m : ℝ) + max m (bondListDistance (enclosingCell b.1) c))))
structure FrameSmallness (star : Bool) (a ρ δ₂ κ₂ C σ : ℝ) (Kk : ℕ → ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    Prop where
  norm_le : ∀ b ∈ chordBonds (finiteCells F), ‖stepFrame star a ρ m b V‖ ≤ C * σ
  norm_add_le : ∀ b ∈ chordBonds (finiteCells F), ‖stepFrame star a ρ m b V‖ + σ / 64 ≤ ρ
  holonomy_ratio : ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide →
    ‖contourHolonomyDefect (chartedField (frameCoordField star a ρ m V) V) V c h π - 1‖ ≤ C * σ
  small_curvature : IsSmallCurvature ((if star then 5 / 8 else 41 / 64) * σ)
    (chartedField (frameCoordField star a ρ m V) V)
  deriv_decay : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
    ‖bondDeriv (stepFrame star a ρ m b) V c X‖ ≤ C * Real.exp (-(δ₂ / 4 * bondListDistance (enclosingCell b.1) c))
  deriv_bound : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖bondDeriv (stepFrame star a ρ m b) V c X‖ ≤
      16 ^ k * Kk k * Real.exp (-(κ₂ * bondListDistance (enclosingCell b.1) c))
  analytic : ∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (stepFrame star a ρ m b) V
  gauge_covariant : ∀ b ∈ chordBonds (finiteCells F), ∀ γ : F.Cell → UnitQuaternion,
    (stepFrame star a ρ m b (gaugeTransform γ V) : ℍ[ℝ]) =
      (γ (enclosingCell b.1) : ℍ[ℝ]) * (stepFrame star a ρ m b V : ℍ[ℝ]) * ((γ (enclosingCell b.1))⁻¹ : UnitQuaternion)
  translation_invariant : ∀ b ∈ chordBonds (finiteCells F), ∀ h : F.Cell,
    stepFrame star a ρ m (b.1 + cellCentre F.depth h, b.2) (translateField h V) = stepFrame star a ρ m b V
structure FrameLocality (star : Bool) (a ρ δ₂ C σ : ℝ) (m : ℕ) {F' : BlockFrame} (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop where
  value : ∀ (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y r h o i →
    ‖(stepFrame star a ρ m (fineBondAt Y h o i) V : ℍ[ℝ]) - stepFrame star a ρ m (fineBondAt Y' h o i) V'‖ ≤
      C * σ * Real.exp (-(δ₂ / 4 * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
  deriv : ∀ (h o : Fin 4 → ℤ) (i : Fin 4) (k : ℕ) (e : Fin k → (Fin 4 → ℤ) × Fin 4)
    (X : Fin k → imaginaryQuaternions), IsFineBondWithinRadius Y r h o i → 1 ≤ k → k ≤ 3 →
    (∀ l, BondWithinRadius r (e l)) → AreUnitVectors X →
    ‖bondDeriv (stepFrame star a ρ m (fineBondAt Y h o i)) V (bondsAt Y e) X -
      bondDeriv (stepFrame star a ρ m (fineBondAt Y' h o i)) V' (bondsAt Y' e) X‖ ≤
      C * Real.exp (-(δ₂ / 4 * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
  eq_of_far : star = false → (∀ i, 4 * m + 5 < F.extent i) → (∀ i, 4 * m + 5 < F'.extent i) →
    ∀ (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y r h o i →
      (m : ℝ) < (r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) →
      stepFrame star a ρ m (fineBondAt Y h o i) V = stepFrame star a ρ m (fineBondAt Y' h o i) V' ∧
      ∀ (k : ℕ) (e : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
        (∀ l, BondWithinRadius r (e l)) → bondDeriv (stepFrame star a ρ m (fineBondAt Y h o i)) V (bondsAt Y e) X =
          bondDeriv (stepFrame star a ρ m (fineBondAt Y' h o i)) V' (bondsAt Y' e) X
def FrameSlopes (a ρ δ₂ C ω x : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, Interpolation.InterpolatedSlopeSmall s a ρ δ₂ C ω x m V
def FrameBoundsAt (a : ℝ) (L : ℕ) (c : ColdChainParameters) (Cf C σ x : ℝ) (m t n₀ : ℕ) (F : BlockFrame)
    (V : F.GaugeField F.top) : Prop :=
  ((∀ i, 4 * m + 5 < F.extent i) → FrameNearMinimizer a c.ρA c.δ₂ Cf σ m V) ∧
  (∀ star, FrameSmallness star a c.ρA c.δ₂ c.κ₂ C σ c.Kk m V) ∧
  FrameSlopes a c.ρA c.δ₂ C (frameDecayBound Cf c.δ₂ m) x m V ∧
  ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
    IsCubicTopTorus L t n₀ F' → IsSmallCurvature (5 / 4 * σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → ∀ star, FrameLocality star a c.ρA c.δ₂ C σ m V V' Y Y' r
def FrameBounds (a : ℝ) (L : ℕ) (c : ColdChainParameters) (Cf C σ₀ : ℝ) : Prop := 0 < Cf ∧ 1 ≤
    C ∧ 0 < σ₀ ∧ ∀ (σ x : ℝ) (m t n₀ : ℕ), 0 < σ → σ ≤ σ₀ → 16 ≤ m → 64 ≤ n₀ → frameDecayBound Cf c.δ₂ m ≤
    2⁻¹ ^ 10 * σ → C * x ^ 2 * frameDecayBound Cf c.δ₂ m ≤ 1 → ∀ (F : BlockFrame) (V : F.GaugeField F.top),
    IsCubicTopTorus L t n₀ F → IsSmallCurvature (5 / 4 * σ) V → FrameBoundsAt a L c Cf C σ x m t n₀ F V
def frameBoundsStatement : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤
    a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ Cf C σ₀ : ℝ, FrameBounds a L c Cf C σ₀
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
def framesLocalStatement : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → c.Admissible a L →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : ℝ) (m : ℕ) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (r : ℕ), 0 < σ → 5 / 4 * σ ≤ c.s₀ → 16 ≤ m → IsBlockTorus L F → IsBlockTorus L F' →
    F'.depth = F.depth → IsSmallCurvature (5 / 4 * σ) V → IsSmallCurvature (5 / 4 * σ) V' → AgreeOnBall
    (finiteCells F) V (finiteCells F') V' Y Y' r → ∀ C' ≥ C, ∀ star, FrameLocality star a c.ρA c.δ₂ C' σ m V V' Y Y' r
end YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open scoped Topology
namespace YangMills.Construction.ColdStepAtMirrorFrames
def expansionAtFrameFamily (T : StepParameters) (star : Bool) (x : ℝ) (f : LocalFamily) : TopLevelFamily :=
  fun _ Y V => cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0 V
def HasBoundedFlatLimitForm (L t : ℕ) (g : TopLevelFamily) (e : ℝ) : Prop := ∃ q : BondBilinearForm,
    (∀ b b' X X', Filter.Tendsto (fun n => secondDerivAtUniform g L t n b b' X X') Filter.atTop (𝓝 (q b b' X X'))) ∧
    ∀ (X : imaginaryQuaternions) (μ ν : Fin 4), ‖X‖ = 1 → μ < ν →
      let B := TorusLumps.linearPotential (constantPlaneCurvature X μ ν)
      ∃ v : ℝ, HasSum (fun e : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
        q e.1 e.2 (B e.1) (B e.2)) v ∧ |v| ≤ e
end YangMills.Construction.ColdStepAtMirrorFrames
end

namespace YangMills.Construction.ColdStepAtMirrorFrames
def FlatLimitAboveFrame (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (f : LocalFamily), T.coupling ≤ x →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    HasBoundedFlatLimitForm T.L t (expansionAtFrameFamily T true x f) 0
def flatLimitAboveFrameStatement : Prop := EventuallyInParameters FlatLimitAboveFrame

variable {F : BlockFrame}
def interactionFamily (a ρA ρ lam x : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily) : TopLevelFamily :=
  fun _ Y V => interactionDensity false a ρA ρ lam x m p f Y V
def expansionFamily (a ρA ρ x : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily) : TopLevelFamily :=
  fun _ Y V => expansionDensity false a ρA ρ x m p f Y V
def frameFamily (a ρA x : ℝ) (m : ℕ) : TopLevelFamily := fun _ Y V => frameDensity false a ρA x m Y V
structure ColdStepDensityConditions (a ρA ρ lam x σ κ δ δ₂ E E₃ Ct Cs CE : ℝ) (L t n₀ : ℕ) (p : ℝ → ℝ)
    (f : LocalFamily) (u s τ : TopLevelFamily) : Prop where
  regular : ∀ F, IsCubicTopTorus L t n₀ F → ∀ V : F.GaugeField F.top, IsSmallCurvature (9 / 8 * σ) V →
    (∀ b ∈ chordBonds (finiteCells F), ‖stepFrame false a ρA (frameRadius x) b V‖ + ρ < Real.pi) ∧
    ∃ M, IsRegularStep a ρA ρ lam x M (frameRadius x) p f V
  localDensity_u : IsLocalDensity L t n₀ (9 / 8 * σ) u
  localDensity_s : IsLocalDensity L t n₀ (9 / 8 * σ) s
  localDensity_τ : IsLocalDensity L t n₀ (9 / 8 * σ) τ
  derivDecay_u : DerivDecay L t n₀ (9 / 8 * σ) u fun _ n => Cs * Real.exp (-(κ / 2 ^ 6 * n))
  localOnTori_u : IsLocalOnTori L t n₀ (9 / 8 * σ) u fun r => Cs * Real.exp (-(κ / 2 ^ 9 * r))
  derivDecay_s : DerivDecay L t n₀ (9 / 8 * σ) s fun k n =>
    2⁻¹ ^ 6 * (if k = 3 then E₃ else E) / torusDecayFactor L δ n +
      CE * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(κ / 2 ^ 6 * n))
  localOnTori_s : IsLocalOnTori L t n₀ (9 / 8 * σ) (centredFamily s) fun r => 2⁻¹ ^ 4 * E / torusDecayFactor L δ r
  derivDecay_τ : DerivDecay L t n₀ (9 / 8 * σ) τ fun _ n =>
    Ct * x * Real.exp (-(δ₂ / 8 * frameRadius x)) / torusDecayFactor L δ n
  localOnTori_τ : IsLocalOnTori L t n₀ (9 / 8 * σ) τ fun r =>
    Ct * x * Real.exp (-(δ₂ / 8 * frameRadius x)) / torusDecayFactor L δ r
  flat_limit : HasBoundedFlatLimitForm L t s (CE * x ^ (-(1 / 2 : ℝ)))
def StepParameters.interactionFamily (T : StepParameters) (x : ℝ) (f : LocalFamily) : TopLevelFamily :=
  ColdStepAtMirrorFrames.interactionFamily T.a T.chainParams.ρA T.ballRadius
    T.chainParams.lam x (frameRadius x) T.p f
def StepParameters.expansionFamily (T : StepParameters) (x : ℝ) (f : LocalFamily) : TopLevelFamily :=
  ColdStepAtMirrorFrames.expansionFamily T.a T.chainParams.ρA T.ballRadius x (frameRadius x) T.p f
def StepParameters.frameFamily (T : StepParameters) (x : ℝ) : TopLevelFamily :=
  ColdStepAtMirrorFrames.frameFamily T.a T.chainParams.ρA x (frameRadius x)
def StepParameters.IsRegularExpansion (T : StepParameters) (t : ℕ) (f : LocalFamily) : Prop :=
  IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f
def StepParameters.ForAllSteps (T : StepParameters) (Q : ℕ → ℝ → LocalFamily → Prop) : Prop :=
  ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → ∀ f : LocalFamily, T.IsRegularExpansion t f → Q t x f
def DensityConditionsAt (T : StepParameters) : Prop :=
  T.ForAllSteps fun t x f =>
    ColdStepDensityConditions T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.σ T.κ T.decayRate
      T.chainParams.δ₂ T.E T.energyRatio T.Ct T.Cs T.CE
      T.L t T.n₀ T.p f (T.interactionFamily x f) (T.expansionFamily x f) (T.frameFamily x)
def RegularStepAt (T : StepParameters) : Prop := T.ForAllSteps fun t x f => ∀ F, IsCubicTopTorus T.L t T.n₀ F →
    ∀ V : F.GaugeField F.top, IsSmallCurvature (9 / 8 * T.σ) V → (∀ b ∈ chordBonds (finiteCells F),
    ‖stepFrame false T.a T.chainParams.ρA (frameRadius x) b V‖ + T.ballRadius < Real.pi) ∧
    ∃ M, IsRegularStep T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x M (frameRadius x) T.p f V
def FrameDensityBoundsAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x →
    IsLocalDensity T.L t T.n₀ (9 / 8 * T.σ) (T.frameFamily x) ∧ DerivDecay T.L t T.n₀ (9 / 8 * T.σ)
    (T.frameFamily x) (fun _ n => T.Ct * x * Real.exp (-(T.chainParams.δ₂ / 8 * frameRadius x)) /
    torusDecayFactor T.L T.decayRate n) ∧ IsLocalOnTori T.L t T.n₀ (9 / 8 * T.σ) (T.frameFamily x)
    (fun r => T.Ct * x * Real.exp (-(T.chainParams.δ₂ / 8 * frameRadius x)) / torusDecayFactor T.L T.decayRate r)
end YangMills.Construction.ColdStepAtMirrorFrames
