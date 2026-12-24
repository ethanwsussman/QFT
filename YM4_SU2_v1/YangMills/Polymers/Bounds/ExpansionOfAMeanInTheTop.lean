import YangMills.Polymers.Frames.DerivativesOfAWeightedMean
import YangMills.Polymers.Bounds.SumOfTheWeightsAboutACell
import YangMills.Polymers.Frames.AxialRotationsOfATop
noncomputable section
namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames
def TranslatedDerivativeBound : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : BlockFrame) (j k : ℕ) (f : F.GaugeField j → imaginaryQuaternions) (W : F.GaugeField j)
    (c : F.Site j × Fin 4) (X : imaginaryQuaternions) (c' : Fin k → F.Site j × Fin 4)
    (X' : Fin k → imaginaryQuaternions) (Bd : ∀ i : ℕ, (Fin i → F.Site j × Fin 4) → ℝ) (R : ℝ),
    k ≤ 2 → (∀ i, F.period j i ≠ 0) → ‖X‖ = 1 → AreUnitVectors X' → 0 ≤ R →
    (∀ (q : ℕ) (c'' : Fin q → F.Site j × Fin 4) (X'' : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun τ : Fin q → ℝ => f (leftTranslate (bondSpread c'' X'' τ) W)) 0) →
    (∀ (i : ℕ) (bs : Fin i → F.Site j × Fin 4) (Xs : Fin i → imaginaryQuaternions), 1 ≤ i → i ≤ 3 →
      AreUnitVectors Xs → ‖bondDeriv f W bs Xs‖ ≤ Bd i bs) →
    (∀ (i : ℕ) (bs : Fin i → F.Site j × Fin 4), 1 ≤ i → i ≤ 3 →
      (∀ l : Fin (k + 1), ∃ m, (Fin.cons c c' : Fin (k + 1) → F.Site j × Fin 4) l = bs m) → Bd i bs ≤ R) →
    ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun τ : Fin k → ℝ =>
        bondDeriv f (leftTranslate (bondSpread c' X' τ) W) (fun _ : Fin 1 => c) (fun _ => X)) 0 ∧
    ‖bondDeriv (fun W' => bondDeriv f W' (fun _ : Fin 1 => c) (fun _ => X)) W c' X'‖ ≤ M * R

variable {F : BlockFrame}
def mixedDerivAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j i : ℕ} (G : F.GaugeField j → E)
    (W : F.GaugeField j) (A : Fin i → F.Site j → Fin 4 → imaginaryQuaternions) : E := iteratedFDeriv ℝ i
    (fun τ : Fin i → ℝ => G (leftTranslate (fun x b => ∑ l, τ l • A l x b) W)) 0 fun l => Pi.single l 1
def motionComponent {j p r : ℕ} (α : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions) (e : Fin r → Fin p) :
    F.Site j → Fin 4 → imaginaryQuaternions :=
  fun x b => iteratedFDeriv ℝ r (fun τ => α τ x b) 0 fun l => Pi.single (e l) 1
end YangMills.Construction.Estimates

namespace YangMills.Construction.IteratedDerivative
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
def ContDiffAlongBonds (k : ℕ) {l : ℕ} (G : F.GaugeField F.top → ℝ) (V : F.GaugeField F.top)
    (c : Fin l → F.Site F.top × Fin 4) (X : Fin l → imaginaryQuaternions) : Prop :=
  ContDiffAt ℝ (k : WithTop ℕ∞) (fun σ : Fin l → ℝ => G (ColdStepAtMirrorFrames.leftTranslate (ColdStepAtMirrorFrames.bondSpread c X σ) V)) 0
end YangMills.Construction.IteratedDerivative

open scoped Topology
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Estimates
namespace YangMills.Construction.GaugeAlongMotion
variable {F : BlockFrame}
def gaugeExponential {j p : ℕ} (ψ : Fin p → F.Site j → imaginaryQuaternions) (τ : Fin p → ℝ) :
    F.Site j → UnitQuaternion := fun z => expUnit (∑ l, τ l • ψ l z)
def gaugeAlongMotionStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → ℝ) (B : ℝ), (∀ q, 0 ≤ A q) → 0 ≤ B → ∃ M : ℕ → ℝ, (∀ q, 0 ≤ M q) ∧
    ∀ (F : BlockFrame) (j p : ℕ) (W : F.GaugeField j) (α : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions)
      (ψ : Fin p → F.Site j → imaginaryQuaternions) (ω : F.Site j → Fin 4 → Fin p → ℝ), (∀ i, F.period j i ≠ 0) →
      (∀ x i, α 0 x i = 0) → (∀ x i, ContDiffAt ℝ n (fun τ => α τ x i) 0) →
      (∀ x i l, 0 ≤ ω x i l) → (∀ x i l, ω x i l ≤ 1) →
      (∀ (q : ℕ) (e : Fin q → Fin p) (x : F.Site j) (i : Fin 4) (l : Fin q), q ≤ n →
        ‖motionComponent α e x i‖ ≤ A q * ω x i (e l)) →
      (∀ x i l, ‖ψ l x‖ ≤ B * ω x i l ∧ ‖ψ l (x + unitStep j i)‖ ≤ B * ω x i l) →
      ∃ α' : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions, (∀ x i, α' 0 x i = 0) ∧
        (∀ x i, ContDiffAt ℝ n (fun τ => α' τ x i) 0) ∧
        (∀ᶠ τ in 𝓝 0, gaugeTransform (gaugeExponential ψ τ) (leftTranslate (α τ) W) = leftTranslate (α' τ) W) ∧
        (1 ≤ n → ∀ (l : Fin p) (x : F.Site j) (i : Fin 4), motionComponent α' (fun _ : Fin 1 => l) x i =
          motionComponent α (fun _ : Fin 1 => l) x i + ψ l x - adjointAction (W x i) (ψ l (x + unitStep j i))) ∧
        ∀ (q : ℕ) (e : Fin q → Fin p) (x : F.Site j) (i : Fin 4) (l : Fin q), q ≤ n →
          ‖motionComponent α' e x i‖ ≤ M q * ω x i (e l)
end YangMills.Construction.GaugeAlongMotion
end
noncomputable section
namespace YangMills.Construction.Estimates
open scoped Topology
open BlockAverages ColdStepAtMirrorFrames Interpolation
variable {F : BlockFrame}
inductive Perturbation (F : BlockFrame) : Type
  | bulk (b : FrameChordBond F) (u : EuclideanSpace ℝ (Fin 3)) : Perturbation F
  | top (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) : Perturbation F
open Classical in
def Perturbation.variableDirection : Perturbation F → StepVariable (finiteCells F)
  | .bulk b u => Pi.single b u
  | .top _ _ => 0
def Perturbation.topBond : Perturbation F → F.Site F.top × Fin 4
  | .bulk _ _ => (0, 0)
  | .top c _ => c
def Perturbation.topDirection : Perturbation F → imaginaryQuaternions
  | .bulk _ _ => 0
  | .top _ X => X
def Perturbation.IsUnit : Perturbation F → Prop
  | .bulk _ u => ‖u‖ = 1
  | .top _ X => ‖X‖ = 1
open Classical in
def Perturbation.decayWeight (r : ℝ) (x : F.Site F.depth) (i : Fin 4) : Perturbation F → ℝ
  | .bulk b _ => if b.1 = (x, i) then 1 else 0
  | .top c _ => Real.exp (-(r * cellSupDist (enclosingCell x) c.1))
def perturbedTop {p : ℕ} (V : F.GaugeField F.top) (w : Fin p → Perturbation F) (τ : Fin p → ℝ) : F.GaugeField F.top :=
  leftTranslate (ColdStepAtMirrorFrames.bondSpread (fun l => (w l).topBond) (fun l => (w l).topDirection) τ) V
def perturbedVariable {p : ℕ} (η : StepVariable (finiteCells F)) (w : Fin p → Perturbation F)
    (τ : Fin p → ℝ) : StepVariable (finiteCells F) := η + ∑ l, τ l • (w l).variableDirection
open Classical in
def bondResponse (s a A : ℝ) (m : ℕ) (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4)
    (X : imaginaryQuaternions) (x : F.Site F.depth) (i : Fin 4) : imaginaryQuaternions :=
  bondDeriv (interpolatedFrame s a A m (x, i)) V (fun _ : Fin 1 => c) (fun _ => X) +
    if IsCrossingBond (x, i) ∧ c = (enclosingCell x, i) then X else 0
def FrameMotionControl (n : ℕ) (K M : ℕ → ℝ) : Prop :=
  ∀ (F : BlockFrame) (s a A r : ℝ) (m p : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (w : Fin p → Perturbation F),
    (∀ i, F.period F.depth i ≠ 0) → 0 ≤ r → (∀ d, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F)) →
    (∀ x i, ¬ IsAxialTreeBond (x, i) → ‖interpolatedCoords s a A m V η x i‖ ≤ 1) →
    (∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (interpolatedFrame s a A m d) V) →
    (∀ d ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4)
      (X' : Fin k → imaginaryQuaternions),
      1 ≤ k → AreUnitVectors X' → ‖bondDeriv (interpolatedFrame s a A m d) V c' X'‖ ≤
        K k * Real.exp (-(r * bondListDistance (enclosingCell d.1) c'))) →
    (∀ l, (w l).IsUnit) → ∃ α : (Fin p → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ x i, α 0 x i = 0) ∧
      (∀ x i, ContDiffAt ℝ n (fun τ => α τ x i) 0) ∧ (∀ x i, IsAxialTreeBond (x, i) → ∀ τ, α τ x i = 0) ∧
      (∀ᶠ τ in 𝓝 0, interpolatedField s a A m (perturbedTop V w τ) (perturbedVariable η w τ) =
        leftTranslate (α τ) (interpolatedField s a A m V η)) ∧
      (∀ (q : ℕ) (e : Fin q → Fin p) (x : F.Site F.depth) (i : Fin 4) (l : Fin q), q ≤ n →
        ‖motionComponent α e x i‖ ≤ M q * (w (e l)).decayWeight r x i) ∧
      ∀ (l : Fin p) (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) (x : F.Site F.depth)
        (i : Fin 4), 1 ≤ n → w l = .top c X → ¬ IsAxialTreeBond (x, i) →
        ‖motionComponent α (fun _ : Fin 1 => l) x i - bondResponse s a A m V c X x i‖ ≤
          M 0 * ‖interpolatedCoords s a A m V η x i‖
def motionAboveFrameStatement : Prop := ∀ (n : ℕ) (K : ℕ → ℝ), (∀ k, 0 ≤ K k) → ∃ M : ℕ → ℝ, (∀ q, 0 ≤ M q) ∧
    FrameMotionControl n K M

open MeasureTheory
def JointlyContDiffOnBalls (ρ : ℝ) (V : F.GaugeField F.top) (G : StepVariable (finiteCells F) → F.GaugeField F.top →
    ℝ) : Prop := ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable
    (finiteCells F) => G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)
def fieldDeriv {k : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)) : ℝ := bondDeriv (G η) V c X

def JointlyContDiffOnBallsOfDisplacements : Prop := ∀ (F : BlockFrame) (ρ : ℝ) (V : F.GaugeField F.top)
    (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ), (∀ η : StepVariable (finiteCells F),
    (∀ b, ‖η b‖ ≤ ρ) → ∀ (l j : ℕ) (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions), (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    ContDiffAt ℝ 3 (jointDisplacement G η V b u c X) 0) → JointlyContDiffOnBalls ρ V G

def Perturbation.cell : Perturbation F → F.Cell
  | .bulk b _ => enclosingCell b.1.1
  | .top c _ => c.1
theorem Perturbation.decayWeight_le_exp (w : Perturbation F) (r : ℝ) (x : F.Site F.depth) (i : Fin 4) :
    w.decayWeight r x i ≤ Real.exp (-(r * cellSupDist (enclosingCell x) w.cell)) := by
  classical
  cases w with
  | top c X => exact le_rfl
  | bulk b u =>
    simp only [Perturbation.decayWeight, Perturbation.cell]; split_ifs with h
    · simp [h, BlockLines.cellSupDist_self]
    · exact (Real.exp_pos _).le
def perturbationCells {p : ℕ} (w : Fin p → Perturbation F) : Finset F.Cell := Finset.univ.image fun l => (w l).cell
def perturbedField {p : ℕ} (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (w : Fin p → Perturbation F) (τ : Fin p → ℝ) : F.GaugeField F.depth :=
  interpolatedField s a ρA m (perturbedTop V w τ) (perturbedVariable η w τ)
def boundAlongPerturbationsStatement : Prop :=
  ∀ (K : ℕ → ℝ) (r κ : ℝ) (L : ℕ), (∀ k, 0 ≤ K k) → 0 < κ → 2 ^ 9 * κ ≤ r → Odd L → 2 ^ 40 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (F : BlockFrame) (n₀ k p m : ℕ) (σ s a ρA : ℝ) (e : ℕ → ℝ) (f : LocalFamily)
      (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) (w : Fin p → Perturbation F) (y : F.Site F.depth),
      F.blockSide = L → IsLargeCubicTorus F → IsCubicTorusAbove L F.depth n₀ F → k ≤ 6 → (∀ j, 0 ≤ e j) →
      HasBoundedDerivatives L F.depth n₀ σ (κ / 2 ^ 10) k e f → IsSmallCurvature σ (interpolatedField s a ρA m V η) →
      (∀ x i, ¬ IsAxialTreeBond (x, i) → ‖interpolatedCoords s a ρA m V η x i‖ ≤ 1) →
      (∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (interpolatedFrame s a ρA m d) V) →
      (∀ d ∈ chordBonds (finiteCells F), ∀ (k' : ℕ) (c' : Fin k' → F.Site F.top × Fin 4)
        (X' : Fin k' → imaginaryQuaternions), 1 ≤ k' → AreUnitVectors X' →
        ‖bondDeriv (interpolatedFrame s a ρA m d) V c' X'‖ ≤
          K k' * Real.exp (-(r * bondListDistance (enclosingCell d.1) c'))) →
      (∀ l, (w l).IsUnit) → ContDiffAt ℝ k (fun τ => ColdStepAtMirrorFrames.subtractTrivial f F y
        (perturbedField s a ρA m V η w τ)) 0 ∧
      (1 ≤ p → p ≤ k → |iteratedFDeriv ℝ p (fun τ => ColdStepAtMirrorFrames.subtractTrivial f F y
            (perturbedField s a ρA m V η w τ)) 0 fun l => Pi.single l 1| ≤
          C * runningMax e p * Real.exp (-(2 ^ 7 * κ * cellSetDiameter
              (insert (enclosingCell y) (perturbationCells w)))))
end YangMills.Construction.Estimates
end
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages Estimates
def SecondDerivAlongMotionsClose : Prop :=
  ∀ (F : BlockFrame) (j : ℕ) (T : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → ℝ) (W W₀ : F.GaugeField j) (ε E K μ : ℝ),
    (∀ b, b ∈ T) → ContDiffThreeAlongBonds G W → ContDiffThreeAlongBonds G W₀ → 0 ≤ ε → 0 ≤ E → 0 ≤ K → 0 ≤ μ →
    (∀ (k : ℕ) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 2 → AreUnitVectors X →
      |bondDeriv G W c X - bondDeriv G W₀ c X| ≤ ε) →
    (∀ (c : Fin 1 → F.Site j × Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X → bondDeriv G W₀ c X = 0) →
    (∀ (c : Fin 2 → F.Site j × Fin 4) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X → |bondDeriv G W₀ c X| ≤ E) →
    (∀ α : (Fin 1 → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions, (∀ x b, α 0 x b = 0) →
      (∀ x b, ContDiffAt ℝ 3 (fun τ => α τ x b) 0) → ∑ b ∈ T, ‖motionComponent α ![0] b.1 b.2‖ ≤ K →
      |iteratedFDeriv ℝ 1 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single 0 1]| ≤ ε * K) ∧
    ∀ α α₀ : (Fin 2 → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions, (∀ x b, α 0 x b = 0) → (∀ x b, α₀ 0 x b = 0) →
      (∀ x b, ContDiffAt ℝ 3 (fun τ => α τ x b) 0) → (∀ x b, ContDiffAt ℝ 3 (fun τ => α₀ τ x b) 0) →
      (∀ l, ∑ b ∈ T, ‖motionComponent α ![l] b.1 b.2‖ ≤ K) → (∀ l, ∑ b ∈ T, ‖motionComponent α₀ ![l] b.1 b.2‖ ≤ K) →
      ∑ b ∈ T, ‖motionComponent α ![0, 1] b.1 b.2‖ ≤ K →
      (∀ l, ∑ b ∈ T, ‖motionComponent α ![l] b.1 b.2 - motionComponent α₀ ![l] b.1 b.2‖ ≤ μ) →
      |iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single 0 1, Pi.single 1 1] -
        iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α₀ τ) W₀)) 0 ![Pi.single 0 1, Pi.single 1 1]| ≤
        ε * (K ^ 2 + K) + 2 * E * K * μ

structure DerivativesCompare {F F' : BlockFrame} {j j' : ℕ} {κ : Type} (G : F.GaugeField j → ℝ)
    (G' : F'.GaugeField j' → ℝ) (W : F.GaugeField j) (W' : F'.GaugeField j') (I : Finset κ)
    (ι : κ → F.Site j × Fin 4) (ι' : κ → F'.Site j' × Fin 4) (ε₁ ε₂ E : ℝ) : Prop where
  labelled : ∀ (k : ℕ) (c : Fin k → ↥I) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 2 →
    AreUnitVectors X → |bondDeriv G W (fun i => ι (c i)) X - bondDeriv G' W' (fun i => ι' (c i)) X| ≤ ε₁
  unlabelled : ∀ (k : ℕ) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions),
    1 ≤ k → k ≤ 2 → AreUnitVectors X → (∃ i, c i ∉ ι '' I) → |bondDeriv G W c X| ≤ ε₂
  unlabelled' : ∀ (k : ℕ) (c : Fin k → F'.Site j' × Fin 4) (X : Fin k → imaginaryQuaternions),
    1 ≤ k → k ≤ 2 → AreUnitVectors X → (∃ i, c i ∉ ι' '' I) → |bondDeriv G' W' c X| ≤ ε₂
  bound : ∀ (k : ℕ) (c : Fin k → F'.Site j' × Fin 4) (X : Fin k → imaginaryQuaternions),
    1 ≤ k → k ≤ 2 → AreUnitVectors X → |bondDeriv G' W' c X| ≤ E
def TwoMotionsCompare : Prop := ∀ (F F' : BlockFrame) (j j' : ℕ) (κ : Type) (T : Finset (F.Site j × Fin 4))
    (T' : Finset (F'.Site j' × Fin 4)) (G : F.GaugeField j → ℝ) (G' : F'.GaugeField j' → ℝ)
    (W : F.GaugeField j) (W' : F'.GaugeField j') (I : Finset κ)
    (ι : κ → F.Site j × Fin 4) (ι' : κ → F'.Site j' × Fin 4) (ε₁ ε₂ E K μ : ℝ)
    (α : (Fin 2 → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions)
    (α' : (Fin 2 → ℝ) → F'.Site j' → Fin 4 → imaginaryQuaternions),
    (∀ b, b ∈ T) → (∀ b, b ∈ T') → Set.InjOn ι I → Set.InjOn ι' I →
    ContDiffThreeAlongBonds G W → ContDiffThreeAlongBonds G' W' →
    0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ E → 0 ≤ K → 0 ≤ μ → DerivativesCompare G G' W W' I ι ι' ε₁ ε₂ E →
    (∀ x b, α 0 x b = 0) → (∀ x b, α' 0 x b = 0) →
    (∀ x b, ContDiffAt ℝ 3 (fun τ => α τ x b) 0) → (∀ x b, ContDiffAt ℝ 3 (fun τ => α' τ x b) 0) →
    (∀ l, ∑ b ∈ T, ‖motionComponent α ![l] b.1 b.2‖ ≤ K) → (∀ l, ∑ b ∈ T', ‖motionComponent α' ![l] b.1 b.2‖ ≤ K) →
    ∑ b ∈ T, ‖motionComponent α ![0, 1] b.1 b.2‖ ≤ K → ∑ b ∈ T', ‖motionComponent α' ![0, 1] b.1 b.2‖ ≤ K →
    (∀ l, ∑ p ∈ I, ‖motionComponent α ![l] (ι p).1 (ι p).2 - motionComponent α' ![l] (ι' p).1 (ι' p).2‖ ≤ μ) →
    ∑ p ∈ I, ‖motionComponent α ![0, 1] (ι p).1 (ι p).2 - motionComponent α' ![0, 1] (ι' p).1 (ι' p).2‖ ≤ μ →
    (∀ l : Fin 2, |iteratedFDeriv ℝ 1 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single l 1] -
      iteratedFDeriv ℝ 1 (fun τ => G' (leftTranslate (α' τ) W')) 0 ![Pi.single l 1]| ≤ ε₁ * K + 2 * ε₂ * K + E * μ) ∧
    |iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single 0 1, Pi.single 1 1] -
      iteratedFDeriv ℝ 2 (fun τ => G' (leftTranslate (α' τ) W')) 0 ![Pi.single 0 1, Pi.single 1 1]| ≤
      ε₁ * (K ^ 2 + K) + 2 * ε₂ * (K ^ 2 + K) + E * (2 * K + 1) * μ
open scoped Topology
variable {F : BlockFrame}
open Classical in
noncomputable def crossingMove {p : ℕ} (c : Fin p → F.Site F.top × Fin 4) (X : Fin p → imaginaryQuaternions)
    (x : F.Site F.depth) (i : Fin 4) (τ : Fin p → ℝ) : imaginaryQuaternions :=
  if IsCrossingBond (x, i) then bondSpread c X τ (enclosingCell x) i else 0
def MotionComponentsBoundAt (K C : ℝ) : Prop :=
  ∀ (F F' : BlockFrame) (w : F.GaugeField F.top → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (w' : F'.GaugeField F'.top → F'.Site F'.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top)
    (c : Fin 2 → F.Site F.top × Fin 4) (c' : Fin 2 → F'.Site F'.top × Fin 4) (X : Fin 2 → imaginaryQuaternions)
    (α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (α' : (Fin 2 → ℝ) → F'.Site F'.depth → Fin 4 → imaginaryQuaternions)
    (x : F.Site F.depth) (x' : F'.Site F'.depth) (i : Fin 4) (ε : ℝ), 0 ≤ ε → AreUnitVectors X →
    ¬ IsAxialTreeBond (x, i) → ¬ IsAxialTreeBond (x', i) → (∀ z j, α 0 z j = 0) → (∀ z j, α' 0 z j = 0) →
    ContDiffAt ℝ 3 (fun τ => α τ x i) 0 → ContDiffAt ℝ 3 (fun τ => α' τ x' i) 0 →
    ContDiffAt ℝ 3 (fun τ => w (leftTranslate (bondSpread c X τ) V) x i) 0 →
    ContDiffAt ℝ 3 (fun τ => w' (leftTranslate (bondSpread c' X τ) V') x' i) 0 → ‖w V x i‖ ≤ 1 → ‖w' V' x' i‖ ≤ 1 →
    (∀ᶠ τ in 𝓝 (0 : Fin 2 → ℝ), chartedField (w (leftTranslate (bondSpread c X τ) V)) (leftTranslate (bondSpread c X τ) V) =
      leftTranslate (α τ) (chartedField (w V) V)) →
    (∀ᶠ τ in 𝓝 (0 : Fin 2 → ℝ),
      chartedField (w' (leftTranslate (bondSpread c' X τ) V')) (leftTranslate (bondSpread c' X τ) V') =
        leftTranslate (α' τ) (chartedField (w' V') V')) →
    crossingMove c X x i = crossingMove c' X x' i → (∀ l, ‖bondDeriv (fun U => w U x i) V ![c l] ![X l]‖ ≤ K) →
    (∀ l, ‖bondDeriv (fun U => w' U x' i) V' ![c' l] ![X l]‖ ≤ K) → ‖w V x i - w' V' x' i‖ ≤ ε →
    (∀ l, ‖bondDeriv (fun U => w U x i) V ![c l] ![X l] - bondDeriv (fun U => w' U x' i) V' ![c' l] ![X l]‖ ≤ ε) →
    (∀ l, ‖motionComponent α ![l] x i - motionComponent α' ![l] x' i‖ ≤ C * ε) ∧
    (‖bondDeriv (fun U => w U x i) V c X‖ ≤ K → ‖bondDeriv (fun U => w' U x' i) V' c' X‖ ≤ K →
      ‖bondDeriv (fun U => w U x i) V c X - bondDeriv (fun U => w' U x' i) V' c' X‖ ≤ ε →
      ‖motionComponent α ![0, 1] x i - motionComponent α' ![0, 1] x' i‖ ≤ C * ε)
def NearMotionComponentsOfTwoTops : Prop := ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ MotionComponentsBoundAt K C
def SecondOrderAlongMotionFormula : Prop :=
  ∀ (F : BlockFrame) (j : ℕ) (T : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (α : (Fin 2 → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions) (u₀ u₁ : F.Site j → Fin 4 → ℝ)
    (X₀ X₁ : imaginaryQuaternions),
    (∀ b, b ∈ T) → ContDiffThreeAlongBonds G W →
    (∀ (c : Fin 1 → F.Site j × Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X → bondDeriv G W c X = 0) →
    (∀ x b, α 0 x b = 0) → (∀ x b, ContDiffAt ℝ 3 (fun τ => α τ x b) 0) →
    (∀ x b, motionComponent α ![0] x b = u₀ x b • X₀) → (∀ x b, motionComponent α ![1] x b = u₁ x b • X₁) →
    iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single 0 1, Pi.single 1 1] =
      ∑ b ∈ T, ∑ b' ∈ T, bondDeriv G W ![b, b'] ![X₀, X₁] * u₀ b.1 b.2 * u₁ b'.1 b'.2
end YangMills.Construction.ColdStepAtMirrorFrames
