import YangMills.Gibbs.Towers.TowersOfLattices
import YangMills.Lattice.Coordinates.SchemesOfTheOneStepToolbox
import YangMills.Lattice.GaugeGroup.ExponentialChartsOfPowersOfG
noncomputable section
open Set

namespace YangMills.Construction.Tower
def traceFinsumPairing {ι : Type*} (f g : ι → Matrices.ComplexMatrix2) : ℂ :=
  ∑ᶠ i, Matrices.ComplexMatrix2.halfTrace (f i * g i)
def traceFinsumNorm {ι : Type*} (f : ι → Matrices.ComplexMatrix2) : ℝ := Real.sqrt (traceFinsumPairing f f).re
def HasFiniteSupp {ι : Type*} (f : ι → Matrices.ComplexMatrix2) : Prop := (Function.support f).Finite
namespace TraceFieldPairing
open Matrices
variable {ι : Type*}

theorem comm (f g : ι → ComplexMatrix2) : traceFinsumPairing f g = traceFinsumPairing g f := by
  unfold traceFinsumPairing
  exact finsum_congr fun i => congrArg ((1 / 2 : ℂ) * ·) (Matrix.trace_mul_comm (f i) (g i))

theorem support_finite {f g : ι → ComplexMatrix2} (h : HasFiniteSupp f ∨ HasFiniteSupp g) :
    (Function.support fun i => ComplexMatrix2.halfTrace (f i * g i)).Finite := by
  rcases h with h | h
  · exact Set.Finite.subset h fun i hi hf => hi (by simp [hf])
  · exact Set.Finite.subset h fun i hi hg => hi (by simp [hg])

theorem add_left (f f' g : ι → ComplexMatrix2) (h : HasFiniteSupp f ∨ HasFiniteSupp g) (h' : HasFiniteSupp f' ∨
    HasFiniteSupp g) : traceFinsumPairing (f + f') g = traceFinsumPairing f g + traceFinsumPairing f' g := by
  unfold traceFinsumPairing; rw [← finsum_add_distrib (support_finite h) (support_finite h')]
  exact finsum_congr fun i => by
    simp only [Pi.add_apply, add_mul, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace, Matrix.trace_add, mul_add]


theorem smul_left (c : ℂ) (f g : ι → ComplexMatrix2) : traceFinsumPairing (c • f) g = c * traceFinsumPairing f g := by
  unfold traceFinsumPairing; rw [mul_finsum]; refine finsum_congr fun i => ?_
  simp only [Pi.smul_apply, Matrix.smul_mul, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace,
    Matrix.trace_smul, smul_eq_mul]
  ring

theorem add_right (f g g' : ι → ComplexMatrix2) (h : HasFiniteSupp f ∨ HasFiniteSupp g) (h' : HasFiniteSupp f ∨
    HasFiniteSupp g') : traceFinsumPairing f (g + g') = traceFinsumPairing f g + traceFinsumPairing f g' := by
  rw [comm f (g + g'), add_left g g' f h.symm h'.symm, comm g f, comm g' f]

theorem smul_right (c : ℂ) (f g : ι → ComplexMatrix2) :
    traceFinsumPairing f (c • g) = c * traceFinsumPairing f g := by rw [comm f (c • g), smul_left, comm g f]

end TraceFieldPairing

def oddEdgeForms {K E V : Type} [Ring K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (positive : E → Prop) (reverse : E → E) : Submodule K (E → V) where
  carrier := {A | (∀ e, positive e → A e ∈ W) ∧ ∀ e, A (reverse e) = -A e}
  add_mem' := by
    rintro A B ⟨h, r⟩ ⟨h', r'⟩; refine ⟨fun e he => W.add_mem (h e he) (h' e he), fun e => ?_⟩
    simp only [Pi.add_apply, r, r']; abel
  zero_mem' := ⟨fun _ _ => W.zero_mem, fun e => by simp⟩
  smul_mem' := by
    rintro c A ⟨h, r⟩; refine ⟨fun e he => W.smul_mem c (h e he), fun e => ?_⟩
    simp only [Pi.smul_apply, r, smul_neg]

section FiniteSide
variable {L m k j : ℕ}
abbrev PositiveEdge (L m k j : ℕ) : Type := PeriodicLattice.PositivelyOrientedBond L m (PeriodicLattice.levelDepth k j)
def edgeFormSpace (L m k j : ℕ) : Submodule ℝ (Edge L m k j → Matrices.ComplexMatrix2) :=
  oddEdgeForms Matrices.ComplexMatrix2.hermitianTraceless
    PeriodicLattice.Bond.IsPositivelyOriented PeriodicLattice.Bond.opposite
theorem expMul_mem_compact_of_realForm {A U : Edge L m k j → Matrices.ComplexMatrix2}
    (hA : ∀ b : Edge L m k j, b.IsPositivelyOriented → A b ∈ Matrices.ComplexMatrix2.hermitianTraceless)
    (hU : U ∈ fieldSpace L m k j) (b : Edge L m k j) (hb : b.IsPositivelyOriented) : Matrices.ComplexMatrix2.matExp
    (Complex.I • A b) * U b ∈ PeriodicLattice.compactGaugeGroup := Matrices.ComplexMatrix2.specialUnitary.mul_mem
    (Matrices.ComplexMatrix2.ExpSurjective.matExp_I_smul_mem_specialUnitary (hA b hb)) (hU.1 b (mem_univ b))



abbrev vertexFunctionSpace (L m k j : ℕ) : Submodule ℝ (Vertex L m k j → Matrices.ComplexMatrix2) :=
  Matrices.GroupLieProduct.hermitianTracelessFunctions (Vertex L m k j)
def restrictToPositiveEdges (A : Edge L m k j → Matrices.ComplexMatrix2) :
    PositiveEdge L m k j → Matrices.ComplexMatrix2 := fun e => A e
def edgeFormPairing (A A' : Edge L m k j → Matrices.ComplexMatrix2) : ℂ :=
  traceFinsumPairing (restrictToPositiveEdges A) (restrictToPositiveEdges A')
def vertexCoboundary (u : Vertex L m k j → Matrices.ComplexMatrix2) : Edge L m k j → Matrices.ComplexMatrix2 :=
  fun e => u e.target - u e.source
def edgeCoboundary (A : Edge L m k j → Matrices.ComplexMatrix2) : Face L m k j → Matrices.ComplexMatrix2 :=
  fun p => A (PeriodicLattice.Bond.forwardFrom p.origin p.firstAxis) +
    A (PeriodicLattice.Bond.forwardFrom (p.origin + PeriodicLattice.unitStep L m _ p.firstAxis) p.secondAxis) -
    A (PeriodicLattice.Bond.forwardFrom (p.origin + PeriodicLattice.unitStep L m _ p.secondAxis) p.firstAxis) -
    A (PeriodicLattice.Bond.forwardFrom p.origin p.secondAxis)
def restrictVertexFunction (i : ℕ) (u : Vertex L m k j → Matrices.ComplexMatrix2) :
    Vertex L m k i → Matrices.ComplexMatrix2 := PeriodicLattice.restrictGaugeMap i u
def edgeFormPathSum (A : Edge L m k j → Matrices.ComplexMatrix2) (γ : List (Edge L m k j)) :
    Matrices.ComplexMatrix2 := PeriodicLattice.bondFormSumAlong A γ
end FiniteSide

open Matrices
open scoped Matrix.Norms.L2Operator
section Formulas
variable {α : Type*} (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
def directionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : (α → ComplexMatrix2) → E) (B : α → ComplexMatrix2) : E := deriv (fun t : 𝕜 => φ (algebraMap 𝕜 ℂ t • B)) 0
def mixedDirectionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : (α → ComplexMatrix2) → E) (B B' : α → ComplexMatrix2) : E :=
  deriv (fun s : 𝕜 => deriv (fun t : 𝕜 => φ (algebraMap 𝕜 ℂ s • B + algebraMap 𝕜 ℂ t • B')) 0) 0
/-- Right-trivialized derivative in Hermitian coordinates, based at `W = φ 0`.
The relative curve passes through the identity, where the differential of log is the identity. -/
def logDirectionalDeriv (φ : (α → ComplexMatrix2) → ComplexMatrix2) (W : ComplexMatrix2)
    (B : α → ComplexMatrix2) : ComplexMatrix2 := Complex.I⁻¹ • deriv (fun t : ℂ => φ (t • B) * W⁻¹) 0
end Formulas
structure PairedFunctionSpace where
  index : Type
  realSubmodule : Submodule ℝ (index → ComplexMatrix2)
  pair : (index → ComplexMatrix2) → (index → ComplexMatrix2) → ℂ
def pairedFunctions (ι : Type) : PairedFunctionSpace where
  index := ι
  realSubmodule := GroupLieProduct.hermitianTracelessFunctions ι
  pair := traceFinsumPairing
namespace PairedFunctionSpace
variable {S S' : PairedFunctionSpace}
def IsRealTransposeMap (T₀ : S.realSubmodule →ₗ[ℝ] S'.realSubmodule) (T₀' : S'.realSubmodule →ₗ[ℝ] S.realSubmodule) :
    Prop := ∀ (g : S'.realSubmodule) (f : S.realSubmodule), S.pair (T₀' g) f = S'.pair g (T₀ f)
def realTransposeMap (T₀ : S.realSubmodule →ₗ[ℝ] S'.realSubmodule) : S'.realSubmodule →ₗ[ℝ] S.realSubmodule :=
  Classical.epsilon (IsRealTransposeMap T₀)
end PairedFunctionSpace
variable {L n k j j' : ℕ}
theorem TrivialFieldSmoothingStep.forwardFrom_pos (y : Vertex L n k j) (μ : Fin 4) :
    (PeriodicLattice.Bond.forwardFrom y μ : Edge L n k j).IsPositivelyOriented :=
  ⟨μ, by simp [PeriodicLattice.Bond.forwardFrom]⟩
def extendOddly (f : Edge L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 :=
  open Classical in fun b => if b.IsPositivelyOriented then f b else -f b.opposite
theorem extendOddly_rev (hx : OrientationDichotomyAtLevel L n k j)
    (f : Edge L n k j → ComplexMatrix2) (b : Edge L n k j) : extendOddly f b.opposite = -extendOddly f b := by
  rcases hx b with ⟨hb, hr⟩ | ⟨hr, hb⟩
  · simp only [extendOddly, if_pos hb, if_neg hr]; rfl
  · simp only [extendOddly, if_neg hb, if_pos hr, neg_neg]
theorem extendOddly_edgeForm (hx : OrientationDichotomyAtLevel L n k j) {f : Edge L n k j → ComplexMatrix2}
    (hf : ∀ b : Edge L n k j, b.IsPositivelyOriented → f b ∈ PeriodicLattice.compactLieAlgebra) :
    extendOddly f ∈ edgeFormSpace L n k j :=
  ⟨fun b hb => by
    rw [extendOddly, if_pos hb]
    exact hf b hb, extendOddly_rev hx f⟩
def fieldsIn (L n k j : ℕ) (𝒢 : Set ComplexMatrix2) : Set (Edge L n k j → ComplexMatrix2) :=
  {U | PeriodicLattice.IsGaugeField 𝒢 univ U}
def fieldOfPositiveValues (w : PositiveEdge L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 :=
  open Classical in fun b =>
    if h : b.IsPositivelyOriented then w ⟨b, h⟩
    else if h' : b.opposite.IsPositivelyOriented then (w ⟨b.opposite, h'⟩)⁻¹
    else 1
theorem fieldOfPositiveValues_mem_of_inv {G : Set ComplexMatrix2} (hx : OrientationDichotomyAtLevel L n k j)
    {w : PositiveEdge L n k j → ComplexMatrix2} (hw : ∀ c, w c ∈ G) (hi : ∀ c, (w c)⁻¹ ∈ G)
    (hii : ∀ c, ((w c)⁻¹)⁻¹ = w c) : fieldOfPositiveValues w ∈ fieldsIn L n k j G := by
  refine ⟨@fun b _ => ?_, @fun b _ => ?_⟩
  · rcases hx b with ⟨hb, _⟩ | ⟨hr, hb⟩
    · simpa only [fieldOfPositiveValues, dif_pos hb] using hw ⟨b, hb⟩
    · simpa only [fieldOfPositiveValues, dif_neg hb, dif_pos hr] using hi ⟨_, hr⟩
  · rcases hx b with ⟨hb, hr⟩ | ⟨hr, hb⟩
    · simp only [fieldOfPositiveValues, dif_pos hb, dif_neg hr,
        dif_pos (show b.opposite.opposite.IsPositivelyOriented from hb)]
      rfl
    · simp only [fieldOfPositiveValues, dif_neg hb, dif_pos hr, hii]
theorem fieldOfPositiveValues_recover {W : Edge L n k j → ComplexMatrix2}
    (hW : ∀ b, W b.opposite = (W b)⁻¹) : fieldOfPositiveValues (restrictToPositiveEdges W) = W := funext fun b => by
  exact OrientedField.recoverFromPositive PeriodicLattice.Bond.opposite PeriodicLattice.Bond.IsPositivelyOriented W
    (b := b) PeriodicLattice.Bond.opposite_isPositivelyOriented (hW b.opposite).symm
theorem eq_of_positive_values_eq {U V : Edge L n k j → ComplexMatrix2} (hU : ∀ b, U b.opposite = (U b)⁻¹)
    (hV : ∀ b, V b.opposite = (V b)⁻¹) (h : restrictToPositiveEdges U = restrictToPositiveEdges V) : U = V := by
  rw [← fieldOfPositiveValues_recover hU, h, fieldOfPositiveValues_recover hV]
def leftDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (Edge L n k j → ComplexMatrix2) → E)
    (U B : Edge L n k j → ComplexMatrix2) : E := directionalDeriv ℝ (fun X => F (PeriodicLattice.expTwist X U)) B
def leftSecondDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Edge L n k j → ComplexMatrix2) → E) (U B B' : Edge L n k j → ComplexMatrix2) : E :=
  mixedDirectionalDeriv ℝ (fun X => F (PeriodicLattice.expTwist X U)) B B'
def covDiff (U : Edge L n k j → ComplexMatrix2) (l : Vertex L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 :=
  extendOddly fun b => ComplexMatrix2.conjugateBy (U b) (l b.target) - l b.source
theorem Translations.covDiff_of_pos {U : Edge L n k j → ComplexMatrix2}
    {l : Vertex L n k j → ComplexMatrix2} {b : Edge L n k j} (h : b.IsPositivelyOriented) :
    covDiff U l b = ComplexMatrix2.conjugateBy (U b) (l b.target) - l b.source := if_pos h
def adjointForm (u : Vertex L n k j → ComplexMatrix2) (B : Edge L n k j → ComplexMatrix2) :
    Edge L n k j → ComplexMatrix2 := extendOddly fun b => ComplexMatrix2.conjugateBy (u b.source) (B b)
def adjointVertexFn (u : Vertex L n k j → ComplexMatrix2) (l : Vertex L n k j → ComplexMatrix2) :
    Vertex L n k j → ComplexMatrix2 := fun x => ComplexMatrix2.conjugateBy (u x) (l x)
def complexEdgeForms (L n k j : ℕ) : Submodule ℂ (Edge L n k j → ComplexMatrix2) :=
  oddEdgeForms ComplexMatrix2.traceless PeriodicLattice.Bond.IsPositivelyOriented PeriodicLattice.Bond.opposite
def edgePairedSpace (L n k j : ℕ) : PairedFunctionSpace where
  index := Edge L n k j
  realSubmodule := edgeFormSpace L n k j
  pair := edgeFormPairing
def holLeftDifferential (Φ : (Edge L n k j → ComplexMatrix2) → Edge L n k j' → ComplexMatrix2)
    (U B : Edge L n k j → ComplexMatrix2) : Edge L n k j' → ComplexMatrix2 :=
  extendOddly fun c => logDirectionalDeriv (fun X => Φ (PeriodicLattice.expTwist X U) c) (Φ U c) B
end YangMills.Construction.Tower

open Filter
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.Tower.CurveDifferentialsProof
open Matrices Coordinates
-- Lattice
variable {L n k j : ℕ}
theorem _root_.YangMills.SharedProofs.eq_of_eq_on_positive
    {f g : Edge L n k j → ComplexMatrix2} (hf : ∀ b, f b.opposite = -f b) (hg : ∀ b, g b.opposite = -g b)
    (h : ∀ c, c.IsPositivelyOriented → f c = g c) : f = g := funext fun b => by
  by_cases hp : b.IsPositivelyOriented
  · exact h b hp
  · have h1 := h _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hp)
    rw [hf, hg] at h1; exact neg_injective h1
theorem extendOddly_congr {f g : Edge L n k j → ComplexMatrix2} (h : ∀ b, b.IsPositivelyOriented → f b = g b) :
    extendOddly f = extendOddly g := funext fun b => by
  by_cases hb : b.IsPositivelyOriented
  · simp only [extendOddly, if_pos hb, h b hb]
  · simp only [extendOddly, if_neg hb, h _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)]
theorem expTwist_zero {V : Edge L n k j → ComplexMatrix2}
    (hV : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup) :
    PeriodicLattice.expTwist (0 : Edge L n k j → ComplexMatrix2) V = V := funext fun b => by
  have h : V b = (V b.opposite)⁻¹ := hV.2 b.opposite (Set.mem_univ _)
  by_cases hb : b.IsPositivelyOriented
  · simp [PeriodicLattice.expTwist,hb]
  · simpa [PeriodicLattice.expTwist,hb] using h.symm
end YangMills.Construction.Tower.CurveDifferentialsProof

namespace YangMills.Construction.Tower
noncomputable section
def composeFromZero {F : ℕ → Type*} (step : ∀ j, F j → F (j + 1)) : ∀ m, F 0 → F m
  | 0, A => A
  | m + 1, A => step m (composeFromZero step m A)
/-! The crossing average is fixed by the positive bonds and extended by antisymmetry. -/
def crossingSmoothing (L n k j : ℕ) (A : Edge L n k j → Matrices.ComplexMatrix2) : Edge L n k (j + 1) →
    Matrices.ComplexMatrix2 := extendOddly fun c => PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source,
    edgeFormPathSum A (PeriodicLattice.crossingPath c x)
def cubeContourAverage (L n k j : ℕ) (A : Edge L n k j → Matrices.ComplexMatrix2) :
    Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, PeriodicLattice.contourFormAverage A y x
def vertexSmoothing (L n k j : ℕ) (g : Vertex L n k j → Matrices.ComplexMatrix2) :
    Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, g x
def crossingSmoothingIter (L n k m : ℕ) : (Edge L n k 0 → Matrices.ComplexMatrix2) →
    Edge L n k m → Matrices.ComplexMatrix2 := PeriodicLattice.iterateFromBare (crossingSmoothing L n k) m
def vertexSmoothingIter (L n k m : ℕ) :
    (Vertex L n k 0 → Matrices.ComplexMatrix2) → Vertex L n k m → Matrices.ComplexMatrix2 :=
  composeFromZero (F := fun j => Vertex L n k j → Matrices.ComplexMatrix2) (vertexSmoothing L n k) m

namespace TrivialLinearization
variable {X E : Type*} [AddCommGroup E] [Module ℂ E] {S T : Set X} {σ : X → X} {w : ℂ}

theorem weighted_contour_decomposition (hs : S.Finite) (hσ : BijOn σ S T) (A B C : X → E) :
    w • ∑ᶠ x ∈ S, (A x + B x - C (σ x)) = w • (∑ᶠ x ∈ S, B x) - (w • (∑ᶠ z ∈ T, C z) - w • ∑ᶠ x ∈ S, A x) := by
  have he : ∑ᶠ x ∈ S, C (σ x) = ∑ᶠ z ∈ T, C z := finsum_mem_eq_of_bijOn σ hσ fun _ _ => rfl
  rw [finsum_mem_sub_distrib _ _ hs, finsum_mem_add_distrib hs, he, smul_sub, smul_add]; abel
end TrivialLinearization

abbrev trivialField (L n k j : ℕ) : Edge L n k j → Matrices.ComplexMatrix2 := fun _ => 1

variable {L n k j : ℕ}

noncomputable def contourLogDrift (V B : Edge L n k j → Matrices.ComplexMatrix2) :
    Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, logDirectionalDeriv
    (fun X => PeriodicLattice.anchorMeanContourHolonomy (PeriodicLattice.expTwist X V) y x)
    (PeriodicLattice.anchorMeanContourHolonomy V y x) B
end

def ActionFacts.Statement : Prop := ∀ L k n : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < n →
    ∀ U ∈ fieldSpace L n k 0, ∀ g ∈ gaugeGroupAt L n k 0,
      plaquetteAction L n k (PeriodicLattice.gaugeTransform g U) = plaquetteAction L n k U
end YangMills.Construction.Tower
