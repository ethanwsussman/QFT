import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  import Solution.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof  set_option autoImplicit false
section  open Set Filter  open scoped Topology ENNReal  noncomputable section  namespace YangMills.Construction  open YangMills.Construction.Matrices  namespace Tower
def meshAt (L k j : ℕ) : ℝ := (L : ℝ) ^ ((j : ℤ) - (k : ℤ))
def finestMesh (L k : ℕ) : ℝ := meshAt L k 0
theorem meshAt_pos_of_pos {L : ℕ} (hL : 0 < L) (k j : ℕ) : 0 < meshAt L k j := zpow_pos (Nat.cast_pos.2 hL) _
theorem meshSize_levelDepth (L k j : ℕ) : PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k j) = meshAt L k j := by simp [PeriodicLattice.meshSize, meshAt, PeriodicLattice.levelDepth]
theorem meshAt_eq_pow_mul_of_le {L k i j : ℕ} (hL : 0 < L) (h : i ≤ j) : meshAt L k j = (L : ℝ) ^ (j - i) * meshAt L k i := by have hL' : (L : ℝ) ≠ 0 := (by exact_mod_cast hL.ne'); unfold meshAt; rw [← zpow_natCast, ← zpow_add₀ hL']; congr 1; omega
variable {L n k : ℕ}
abbrev Vertex (L n k j : ℕ) : Type := PeriodicLattice.SiteAtLevel L n k j
abbrev Edge (L n k j : ℕ) : Type := PeriodicLattice.BondAtLevel L n k j
abbrev OrientationDichotomyAtLevel (L n k j : ℕ) : Prop := ∀ b : Edge L n k j, Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented
abbrev OrientationDichotomyThroughTop (L n k : ℕ) : Prop := ∀ j, j ≤ k → OrientationDichotomyAtLevel L n k j
abbrev Face (L n k j : ℕ) : Type := PeriodicLattice.PlaquetteAtLevel L n k j
abbrev fieldSpace (L n k j : ℕ) : Set (Edge L n k j → ComplexMatrix2) := PeriodicLattice.gaugeFieldsAtLevel L n k j
def gaugeGroupAt (L n k j : ℕ) : Set (Vertex L n k j → ComplexMatrix2) := {u | PeriodicLattice.IsGaugeMap PeriodicLattice.compactGaugeGroup u}
def linearSmoothing (L n k j : ℕ) : (Edge L n k j → ComplexMatrix2) → Edge L n k (j + 1) → ComplexMatrix2 := PeriodicLattice.scaledLinearBlockStep j
def plaquetteAction (L n k : ℕ) (U : Edge L n k 0 → ComplexMatrix2) : ℝ := PeriodicLattice.wilsonAction U
def EventuallyNearIdentity {ι : Type*} (D : Set (ι → ComplexMatrix2)) (P : (ι → ComplexMatrix2) → Prop) : Prop := ∀ᶠ V in 𝓝[D] (fun _ => (1 : ComplexMatrix2)), P V
namespace FullSpace  open InfiniteLattice (AmbientSpace)  section OneLattice  variable {a : ℝ}
instance : Nonempty (InfiniteLattice.Link a) := ⟨InfiniteLattice.Link.forwardFrom 0 0⟩
end OneLattice
def IsDistancePreserving (f : AmbientSpace → AmbientSpace) : Prop := ∀ p q, TorusMetric.euclidNormVec (f p - f q) = TorusMetric.euclidNormVec (p - q)
end FullSpace  end Tower  end YangMills.Construction  end  end  noncomputable section  open Set  namespace YangMills.Construction.Tower
def traceFinsumPairing {ι : Type*} (f g : ι → Matrices.ComplexMatrix2) : ℂ := ∑ᶠ i, Matrices.ComplexMatrix2.halfTrace (f i * g i)
def traceFinsumNorm {ι : Type*} (f : ι → Matrices.ComplexMatrix2) : ℝ := Real.sqrt (traceFinsumPairing f f).re
def HasFiniteSupp {ι : Type*} (f : ι → Matrices.ComplexMatrix2) : Prop := (Function.support f).Finite
namespace TraceFieldPairing  open Matrices  variable {ι : Type*}
theorem comm (f g : ι → ComplexMatrix2) : traceFinsumPairing f g = traceFinsumPairing g f := by unfold traceFinsumPairing; exact finsum_congr fun i => congrArg ((1 / 2 : ℂ) * ·) (Matrix.trace_mul_comm (f i) (g i))
theorem support_finite {f g : ι → ComplexMatrix2} (h : HasFiniteSupp f ∨ HasFiniteSupp g) : (Function.support fun i => ComplexMatrix2.halfTrace (f i * g i)).Finite := by rcases h with h | h; · { exact Set.Finite.subset h fun i hi hf => hi (by simp [hf]) }; · { exact Set.Finite.subset h fun i hi hg => hi (by simp [hg]) }
theorem add_left (f f' g : ι → ComplexMatrix2) (h : HasFiniteSupp f ∨ HasFiniteSupp g) (h' : HasFiniteSupp f' ∨ HasFiniteSupp g) : traceFinsumPairing (f + f') g = traceFinsumPairing f g + traceFinsumPairing f' g := by unfold traceFinsumPairing; rw [← finsum_add_distrib (support_finite h) (support_finite h')]; exact finsum_congr fun i => by simp only [Pi.add_apply, add_mul, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace, Matrix.trace_add, mul_add]
theorem smul_left (c : ℂ) (f g : ι → ComplexMatrix2) : traceFinsumPairing (c • f) g = c * traceFinsumPairing f g := by unfold traceFinsumPairing; rw [mul_finsum]; refine finsum_congr fun i => ?_; simp only [Pi.smul_apply, Matrix.smul_mul, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace, Matrix.trace_smul, smul_eq_mul]; ring
theorem add_right (f g g' : ι → ComplexMatrix2) (h : HasFiniteSupp f ∨ HasFiniteSupp g) (h' : HasFiniteSupp f ∨ HasFiniteSupp g') : traceFinsumPairing f (g + g') = traceFinsumPairing f g + traceFinsumPairing f g' := by rw [comm f (g + g'), add_left g g' f h.symm h'.symm, comm g f, comm g' f]
theorem smul_right (c : ℂ) (f g : ι → ComplexMatrix2) : traceFinsumPairing f (c • g) = c * traceFinsumPairing f g := by rw [comm f (c • g), smul_left, comm g f]
end TraceFieldPairing
def oddEdgeForms {K E V : Type} [Ring K] [AddCommGroup V] [Module K V] (W : Submodule K V) (positive : E → Prop) (reverse : E → E) : Submodule K (E → V) where
  carrier := {A | (∀ e, positive e → A e ∈ W) ∧ ∀ e, A (reverse e) = -A e}
  add_mem' := by rintro A B ⟨h, r⟩ ⟨h', r'⟩; exact ⟨fun e he => W.add_mem (h e he) (h' e he), fun e => by simp only [Pi.add_apply, r, r']; abel⟩
  zero_mem' := ⟨fun _ _ => W.zero_mem, fun e => by simp⟩
  smul_mem' := by rintro c A ⟨h, r⟩; exact ⟨fun e he => W.smul_mem c (h e he), fun e => by simp only [Pi.smul_apply, r, smul_neg]⟩
section FiniteSide  variable {L m k j : ℕ}
abbrev PositiveEdge (L m k j : ℕ) : Type := PeriodicLattice.PositivelyOrientedBond L m (PeriodicLattice.levelDepth k j)
def edgeFormSpace (L m k j : ℕ) : Submodule ℝ (Edge L m k j → Matrices.ComplexMatrix2) := oddEdgeForms Matrices.ComplexMatrix2.hermitianTraceless PeriodicLattice.Bond.IsPositivelyOriented PeriodicLattice.Bond.opposite
theorem expMul_mem_compact_of_realForm {A U : Edge L m k j → Matrices.ComplexMatrix2} (hA : ∀ b : Edge L m k j, b.IsPositivelyOriented → A b ∈ Matrices.ComplexMatrix2.hermitianTraceless) (hU : U ∈ fieldSpace L m k j) (b : Edge L m k j) (hb : b.IsPositivelyOriented) : Matrices.ComplexMatrix2.matExp (Complex.I • A b) * U b ∈ PeriodicLattice.compactGaugeGroup := Matrices.ComplexMatrix2.specialUnitary.mul_mem (Matrices.ComplexMatrix2.ExpSurjective.matExp_I_smul_mem_specialUnitary (hA b hb)) (hU.1 b (mem_univ b))
abbrev vertexFunctionSpace (L m k j : ℕ) : Submodule ℝ (Vertex L m k j → Matrices.ComplexMatrix2) := Matrices.GroupLieProduct.hermitianTracelessFunctions (Vertex L m k j)
def restrictToPositiveEdges (A : Edge L m k j → Matrices.ComplexMatrix2) : PositiveEdge L m k j → Matrices.ComplexMatrix2 := fun e => A e
def edgeFormPairing (A A' : Edge L m k j → Matrices.ComplexMatrix2) : ℂ := traceFinsumPairing (restrictToPositiveEdges A) (restrictToPositiveEdges A')
def vertexCoboundary (u : Vertex L m k j → Matrices.ComplexMatrix2) : Edge L m k j → Matrices.ComplexMatrix2 := fun e => u e.target - u e.source
def edgeCoboundary (A : Edge L m k j → Matrices.ComplexMatrix2) : Face L m k j → Matrices.ComplexMatrix2 := fun p => A (PeriodicLattice.Bond.forwardFrom p.origin p.firstAxis) + A (PeriodicLattice.Bond.forwardFrom (p.origin + PeriodicLattice.unitStep L m _ p.firstAxis) p.secondAxis) - A (PeriodicLattice.Bond.forwardFrom (p.origin + PeriodicLattice.unitStep L m _ p.secondAxis) p.firstAxis) - A (PeriodicLattice.Bond.forwardFrom p.origin p.secondAxis)
def restrictVertexFunction (i : ℕ) (u : Vertex L m k j → Matrices.ComplexMatrix2) : Vertex L m k i → Matrices.ComplexMatrix2 := PeriodicLattice.restrictGaugeMap i u
def edgeFormPathSum (A : Edge L m k j → Matrices.ComplexMatrix2) (γ : List (Edge L m k j)) : Matrices.ComplexMatrix2 := PeriodicLattice.bondFormSumAlong A γ
end FiniteSide  open Matrices  open scoped Matrix.Norms.L2Operator  section Formulas  variable {α : Type*} (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
def directionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : (α → ComplexMatrix2) → E) (B : α → ComplexMatrix2) : E := deriv (fun t : 𝕜 => φ (algebraMap 𝕜 ℂ t • B)) 0
def mixedDirectionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : (α → ComplexMatrix2) → E) (B B' : α → ComplexMatrix2) : E := deriv (fun s : 𝕜 => deriv (fun t : 𝕜 => φ (algebraMap 𝕜 ℂ s • B + algebraMap 𝕜 ℂ t • B')) 0) 0
/-- Right-trivialized derivative in Hermitian coordinates, based at `W = φ 0`. The relative curve passes through the identity, where the differential of log is the identity. -/ def logDirectionalDeriv (φ : (α → ComplexMatrix2) → ComplexMatrix2) (W : ComplexMatrix2) (B : α → ComplexMatrix2) : ComplexMatrix2 := Complex.I⁻¹ • deriv (fun t : ℂ => φ (t • B) * W⁻¹) 0
end Formulas
structure PairedFunctionSpace where
  index : Type
  realSubmodule : Submodule ℝ (index → ComplexMatrix2)
  pair : (index → ComplexMatrix2) → (index → ComplexMatrix2) → ℂ
def pairedFunctions (ι : Type) : PairedFunctionSpace where
  index := ι
  realSubmodule := GroupLieProduct.hermitianTracelessFunctions ι
  pair := traceFinsumPairing
namespace PairedFunctionSpace  variable {S S' : PairedFunctionSpace}
def IsRealTransposeMap (T₀ : S.realSubmodule →ₗ[ℝ] S'.realSubmodule) (T₀' : S'.realSubmodule →ₗ[ℝ] S.realSubmodule) : Prop := ∀ (g : S'.realSubmodule) (f : S.realSubmodule), S.pair (T₀' g) f = S'.pair g (T₀ f)
def realTransposeMap (T₀ : S.realSubmodule →ₗ[ℝ] S'.realSubmodule) : S'.realSubmodule →ₗ[ℝ] S.realSubmodule := Classical.epsilon (IsRealTransposeMap T₀)
end PairedFunctionSpace  variable {L n k j j' : ℕ}
theorem TrivialFieldSmoothingStep.forwardFrom_pos (y : Vertex L n k j) (μ : Fin 4) : (PeriodicLattice.Bond.forwardFrom y μ : Edge L n k j).IsPositivelyOriented := ⟨μ, by simp [PeriodicLattice.Bond.forwardFrom]⟩
def extendOddly (f : Edge L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 := open Classical in fun b => if b.IsPositivelyOriented then f b else -f b.opposite
theorem extendOddly_rev (hx : OrientationDichotomyAtLevel L n k j) (f : Edge L n k j → ComplexMatrix2) (b : Edge L n k j) : extendOddly f b.opposite = -extendOddly f b := by rcases hx b with ⟨hb, hr⟩ | ⟨hr, hb⟩; · { simp only [extendOddly, if_pos hb, if_neg hr]; rfl }; · { simp only [extendOddly, if_neg hb, if_pos hr, neg_neg] }
theorem extendOddly_edgeForm (hx : OrientationDichotomyAtLevel L n k j) {f : Edge L n k j → ComplexMatrix2} (hf : ∀ b : Edge L n k j, b.IsPositivelyOriented → f b ∈ PeriodicLattice.compactLieAlgebra) : extendOddly f ∈ edgeFormSpace L n k j := ⟨fun b hb => by
    rw [extendOddly, if_pos hb]
    exact hf b hb, extendOddly_rev hx f⟩
def fieldsIn (L n k j : ℕ) (𝒢 : Set ComplexMatrix2) : Set (Edge L n k j → ComplexMatrix2) := {U | PeriodicLattice.IsGaugeField 𝒢 univ U}
def fieldOfPositiveValues (w : PositiveEdge L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 :=
  open Classical in fun b => if h : b.IsPositivelyOriented then w ⟨b, h⟩
    else if h' : b.opposite.IsPositivelyOriented then (w ⟨b.opposite, h'⟩)⁻¹
    else 1
theorem fieldOfPositiveValues_mem_of_inv {G : Set ComplexMatrix2} (hx : OrientationDichotomyAtLevel L n k j) {w : PositiveEdge L n k j → ComplexMatrix2} (hw : ∀ c, w c ∈ G) (hi : ∀ c, (w c)⁻¹ ∈ G) (hii : ∀ c, ((w c)⁻¹)⁻¹ = w c) : fieldOfPositiveValues w ∈ fieldsIn L n k j G := by
  refine ⟨@fun b _ => ?_, @fun b _ => ?_⟩
  · rcases hx b with ⟨hb, _⟩ | ⟨hr, hb⟩
    · { simpa only [fieldOfPositiveValues, dif_pos hb] using hw ⟨b, hb⟩ }; · { simpa only [fieldOfPositiveValues, dif_neg hb, dif_pos hr] using hi ⟨_, hr⟩ }
  · rcases hx b with ⟨hb, hr⟩ | ⟨hr, hb⟩
    · { simp only [fieldOfPositiveValues, dif_pos hb, dif_neg hr, dif_pos (show b.opposite.opposite.IsPositivelyOriented from hb)]; rfl }; · { simp only [fieldOfPositiveValues, dif_neg hb, dif_pos hr, hii] }
theorem fieldOfPositiveValues_recover {W : Edge L n k j → ComplexMatrix2} (hW : ∀ b, W b.opposite = (W b)⁻¹) : fieldOfPositiveValues (restrictToPositiveEdges W) = W := funext fun b => by exact OrientedField.recoverFromPositive PeriodicLattice.Bond.opposite PeriodicLattice.Bond.IsPositivelyOriented W (b := b) PeriodicLattice.Bond.opposite_isPositivelyOriented (hW b.opposite).symm
theorem eq_of_positive_values_eq {U V : Edge L n k j → ComplexMatrix2} (hU : ∀ b, U b.opposite = (U b)⁻¹) (hV : ∀ b, V b.opposite = (V b)⁻¹) (h : restrictToPositiveEdges U = restrictToPositiveEdges V) : U = V := by rw [← fieldOfPositiveValues_recover hU, h, fieldOfPositiveValues_recover hV]
def leftDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (Edge L n k j → ComplexMatrix2) → E) (U B : Edge L n k j → ComplexMatrix2) : E := directionalDeriv ℝ (fun X => F (PeriodicLattice.expTwist X U)) B
def leftSecondDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (Edge L n k j → ComplexMatrix2) → E) (U B B' : Edge L n k j → ComplexMatrix2) : E := mixedDirectionalDeriv ℝ (fun X => F (PeriodicLattice.expTwist X U)) B B'
def covDiff (U : Edge L n k j → ComplexMatrix2) (l : Vertex L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 := extendOddly fun b => ComplexMatrix2.conjugateBy (U b) (l b.target) - l b.source
theorem Translations.covDiff_of_pos {U : Edge L n k j → ComplexMatrix2} {l : Vertex L n k j → ComplexMatrix2} {b : Edge L n k j} (h : b.IsPositivelyOriented) : covDiff U l b = ComplexMatrix2.conjugateBy (U b) (l b.target) - l b.source := if_pos h
def adjointForm (u : Vertex L n k j → ComplexMatrix2) (B : Edge L n k j → ComplexMatrix2) : Edge L n k j → ComplexMatrix2 := extendOddly fun b => ComplexMatrix2.conjugateBy (u b.source) (B b)
def adjointVertexFn (u : Vertex L n k j → ComplexMatrix2) (l : Vertex L n k j → ComplexMatrix2) : Vertex L n k j → ComplexMatrix2 := fun x => ComplexMatrix2.conjugateBy (u x) (l x)
def complexEdgeForms (L n k j : ℕ) : Submodule ℂ (Edge L n k j → ComplexMatrix2) := oddEdgeForms ComplexMatrix2.traceless PeriodicLattice.Bond.IsPositivelyOriented PeriodicLattice.Bond.opposite
def edgePairedSpace (L n k j : ℕ) : PairedFunctionSpace where
  index := Edge L n k j
  realSubmodule := edgeFormSpace L n k j
  pair := edgeFormPairing
def holLeftDifferential (Φ : (Edge L n k j → ComplexMatrix2) → Edge L n k j' → ComplexMatrix2) (U B : Edge L n k j → ComplexMatrix2) : Edge L n k j' → ComplexMatrix2 := extendOddly fun c => logDirectionalDeriv (fun X => Φ (PeriodicLattice.expTwist X U) c) (Φ U c) B
end YangMills.Construction.Tower  open Filter  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.Tower.CurveDifferentialsProof  open Matrices
-- Lattice
variable {L n k j : ℕ}
theorem _root_.YangMills.SharedProofs.eq_of_eq_on_positive {f g : Edge L n k j → ComplexMatrix2} (hf : ∀ b, f b.opposite = -f b) (hg : ∀ b, g b.opposite = -g b) (h : ∀ c, c.IsPositivelyOriented → f c = g c) : f = g := funext fun b => by by_cases hp : b.IsPositivelyOriented; · { exact h b hp }; · { have h1 := h _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hp); rw [hf, hg] at h1; exact neg_injective h1 }
theorem extendOddly_congr {f g : Edge L n k j → ComplexMatrix2} (h : ∀ b, b.IsPositivelyOriented → f b = g b) : extendOddly f = extendOddly g := funext fun b => by by_cases hb : b.IsPositivelyOriented; · { simp only [extendOddly, if_pos hb, h b hb] }; · { simp only [extendOddly, if_neg hb, h _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)] }
theorem expTwist_zero {V : Edge L n k j → ComplexMatrix2} (hV : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup) : PeriodicLattice.expTwist (0 : Edge L n k j → ComplexMatrix2) V = V := funext fun b => by have h : V b = (V b.opposite)⁻¹ := hV.2 b.opposite (Set.mem_univ _); by_cases hb : b.IsPositivelyOriented; · { simp [PeriodicLattice.expTwist,hb] }; · { simpa [PeriodicLattice.expTwist,hb] using h.symm }
end YangMills.Construction.Tower.CurveDifferentialsProof  namespace YangMills.Construction.Tower  noncomputable section
def composeFromZero {F : ℕ → Type*} (step : ∀ j, F j → F (j + 1)) : ∀ m, F 0 → F m
  | 0, A => A
  | m + 1, A => step m (composeFromZero step m A)
/-! The crossing average is fixed by the positive bonds and extended by antisymmetry. -/
def crossingSmoothing (L n k j : ℕ) (A : Edge L n k j → Matrices.ComplexMatrix2) : Edge L n k (j + 1) → Matrices.ComplexMatrix2 := extendOddly fun c => PeriodicLattice.inverseFourthPowerWeight L • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source, edgeFormPathSum A (PeriodicLattice.crossingPath c x)
def cubeContourAverage (L n k j : ℕ) (A : Edge L n k j → Matrices.ComplexMatrix2) : Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, PeriodicLattice.contourFormAverage A y x
def vertexSmoothing (L n k j : ℕ) (g : Vertex L n k j → Matrices.ComplexMatrix2) : Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, g x
def crossingSmoothingIter (L n k m : ℕ) : (Edge L n k 0 → Matrices.ComplexMatrix2) → Edge L n k m → Matrices.ComplexMatrix2 := PeriodicLattice.iterateFromBare (crossingSmoothing L n k) m
def vertexSmoothingIter (L n k m : ℕ) : (Vertex L n k 0 → Matrices.ComplexMatrix2) → Vertex L n k m → Matrices.ComplexMatrix2 := composeFromZero (F := fun j => Vertex L n k j → Matrices.ComplexMatrix2) (vertexSmoothing L n k) m
namespace TrivialLinearization  variable {X E : Type*} [AddCommGroup E] [Module ℂ E] {S T : Set X} {σ : X → X} {w : ℂ}
theorem weighted_contour_decomposition (hs : S.Finite) (hσ : BijOn σ S T) (A B C : X → E) : w • ∑ᶠ x ∈ S, (A x + B x - C (σ x)) = w • (∑ᶠ x ∈ S, B x) - (w • (∑ᶠ z ∈ T, C z) - w • ∑ᶠ x ∈ S, A x) := by rw [finsum_mem_sub_distrib _ _ hs, finsum_mem_add_distrib hs, (show ∑ᶠ x ∈ S, C (σ x) = ∑ᶠ z ∈ T, C z from finsum_mem_eq_of_bijOn σ hσ fun _ _ => rfl), smul_sub, smul_add]; abel
end TrivialLinearization
abbrev trivialField (L n k j : ℕ) : Edge L n k j → Matrices.ComplexMatrix2 := fun _ => 1
variable {L n k j : ℕ}
noncomputable def contourLogDrift (V B : Edge L n k j → Matrices.ComplexMatrix2) : Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, logDirectionalDeriv (fun X => PeriodicLattice.anchorMeanContourHolonomy (PeriodicLattice.expTwist X V) y x) (PeriodicLattice.anchorMeanContourHolonomy V y x) B
end
def ActionFacts.Statement : Prop := ∀ L k n : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < n → ∀ U ∈ fieldSpace L n k 0, ∀ g ∈ gaugeGroupAt L n k 0, plaquetteAction L n k (PeriodicLattice.gaugeTransform g U) = plaquetteAction L n k U
end YangMills.Construction.Tower  end  namespace YangMills.Construction.Tower  section  open Set  open scoped Matrix.Norms.L2Operator  namespace IterRelationsProof  open Matrices
/-- Every Hermitian traceless test field lifts to a field representing the transposed pairing. Averaging that lift recovers the test times the block weight. -/ noncomputable def BlockTranspose {X Y : Type} (A : (X → ComplexMatrix2) → Y → ComplexMatrix2) (w : ℂ) : Prop := (∀ (c : ℂ) f, A (c • f) = c • A f) ∧ ∀ g : (pairedFunctions Y).realSubmodule, ∃ f : (pairedFunctions X).realSubmodule, (∀ l, traceFinsumPairing f.1 l = traceFinsumPairing g.1 (A l)) ∧ A f.1 = w • g.1
end IterRelationsProof
variable {L n k j : ℕ} in
noncomputable def adjointCubeAverage (V : Edge L n k j → Matrices.ComplexMatrix2) (l : Vertex L n k j → Matrices.ComplexMatrix2) : Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y, Matrices.ComplexMatrix2.conjugateBy (PeriodicLattice.anchorMeanContourHolonomy V y x) (l x)
end
def CovDiffStepRelations : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k → ∀ V ∈ fieldSpace L n k j, ∀ f : Vertex L n k j → Matrices.ComplexMatrix2, (∀ x, f x ∈ Matrices.ComplexMatrix2.hermitianTraceless) → contourLogDrift V (covDiff V f) = adjointCubeAverage V f - restrictVertexFunction (j + 1) f
def AdjointCubeAverageMulTranspose : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k → ∀ V ∈ fieldSpace L n k j, IterRelationsProof.BlockTranspose (adjointCubeAverage V) (PeriodicLattice.inverseFourthPowerWeight L)
end YangMills.Construction.Tower  namespace YangMills.Construction.GaussianConstraint  open MeasureTheory
-- Spaces
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
noncomputable def saddlePointOperator (X : E →ₗ[ℝ] E) (M : E →ₗ[ℝ] F) : (E × F) →ₗ[ℝ] E × F := (X.coprod (LinearMap.adjoint M)).prod (M ∘ₗ LinearMap.fst ℝ E F)
end YangMills.Construction.GaussianConstraint  namespace YangMills.Construction.Tower  variable {L n k j : ℕ}
def IsEdgePairingCore (c : InnerProductSpace.Core ℝ (edgeFormSpace L n k j)) : Prop := ∀ B B' : edgeFormSpace L n k j, c.inner B B' = (edgeFormPairing (B : Edge L n k j → Matrices.ComplexMatrix2) (B' : Edge L n k j → Matrices.ComplexMatrix2)).re
def EdgeFormsEuclidean (L n k j : ℕ) : Prop := FiniteDimensional ℝ (edgeFormSpace L n k j) ∧ ∃ c : InnerProductSpace.Core ℝ (edgeFormSpace L n k j), IsEdgePairingCore c
end YangMills.Construction.Tower  namespace YangMills.Construction  noncomputable section  namespace GaussianConstraint
def saddleDetOfCores {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (c : InnerProductSpace.Core ℝ V) (c' : InnerProductSpace.Core ℝ W) (X : V →ₗ[ℝ] V) (M : V →ₗ[ℝ] W) : ℝ := letI := c.toNormedAddCommGroup; letI := InnerProductSpace.ofCore c.toCore; letI := c'.toNormedAddCommGroup; letI := InnerProductSpace.ofCore c'.toCore
  LinearMap.det (saddlePointOperator X M)
end GaussianConstraint  namespace Tower  variable {L n k : ℕ}
def covDiffAt {j : ℕ} (U : Edge L n k j → Matrices.ComplexMatrix2) : vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j := Classical.epsilon fun T : vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j => ∀ l, (T l).val = covDiff U l.val
def IsVertexPairingCore {j : ℕ} (c : InnerProductSpace.Core ℝ (vertexFunctionSpace L n k j)) : Prop := ∀ l l' : vertexFunctionSpace L n k j, c.inner l l' = (traceFinsumPairing (l : Vertex L n k j → Matrices.ComplexMatrix2) (l' : Vertex L n k j → Matrices.ComplexMatrix2)).re
def VertexFunctionsEuclidean (L n k j : ℕ) : Prop := FiniteDimensional ℝ (vertexFunctionSpace L n k j) ∧ ∃ c : InnerProductSpace.Core ℝ (vertexFunctionSpace L n k j), IsVertexPairingCore c
def covDiffLinear (L n k : ℕ) (U : Edge L n k 0 → Matrices.ComplexMatrix2) : vertexFunctionSpace L n k 0 →ₗ[ℝ] edgeFormSpace L n k 0 := covDiffAt U
def covDiffRealTranspose (L n k : ℕ) (U : Edge L n k 0 → Matrices.ComplexMatrix2) : edgeFormSpace L n k 0 →ₗ[ℝ] vertexFunctionSpace L n k 0 := PairedFunctionSpace.realTransposeMap (S := pairedFunctions (Vertex L n k 0)) (S' := edgePairedSpace L n k 0) (covDiffLinear L n k U)
def extendByZero (g : Vertex L n k k → Matrices.ComplexMatrix2) : Vertex L n k 0 → Matrices.ComplexMatrix2 := open Classical in
  fun x => if h : ∃ y : Vertex L n k k, (y : PeriodicLattice.FourTorus L n) = x then g h.choose
    else 0
open Matrices in
def vertexExtendByZeroLinear : vertexFunctionSpace L n k k →ₗ[ℝ] vertexFunctionSpace L n k 0 where
  toFun g := ⟨extendByZero (g : Vertex L n k k → ComplexMatrix2), fun x _ => by
    simp only [extendByZero]; split_ifs with h
    · exact g.2 _ (Set.mem_univ _)
    · exact ComplexMatrix2.hermitianTraceless.zero_mem⟩
  map_add' g g' := Subtype.ext (funext fun x => by
    change extendByZero _ x = extendByZero _ x + extendByZero _ x
    simp only [extendByZero]; split_ifs <;> first | rfl | simp)
  map_smul' r g := Subtype.ext (funext fun x => by
    change extendByZero _ x = r • extendByZero _ x
    simp only [extendByZero]; split_ifs <;> first | rfl | simp)
open Matrices in
theorem TrivialFieldGauge.traceFinsumPairing_zero_left {ι : Type*} (f : ι → ComplexMatrix2) : traceFinsumPairing (0 : ι → ComplexMatrix2) f = 0 := by simp [traceFinsumPairing, ComplexMatrix2.halfTrace]
end Tower  end  end YangMills.Construction  namespace YangMills.Construction.Tower.TrivialFieldRescaledRelations
theorem covDiff_trivialField {L n k j : ℕ} (l : Vertex L n k j → Matrices.ComplexMatrix2) : covDiff (trivialField L n k j) l = vertexCoboundary l := funext fun b => by
  unfold covDiff extendOddly vertexCoboundary
  if hb : b.IsPositivelyOriented then simp [hb, Matrices.ComplexMatrix2.conjugateBy] else ?neg
  · simp only [if_neg hb]; simp [Matrices.ComplexMatrix2.conjugateBy, PeriodicLattice.Bond.opposite]
end YangMills.Construction.Tower.TrivialFieldRescaledRelations  namespace YangMills.Construction.Tower.TrivialLinearization
noncomputable def setAverage {ι : Type*} (S : Set ι) (f : ι → Matrices.ComplexMatrix2) : Matrices.ComplexMatrix2 := ((S.ncard : ℂ)⁻¹) • ∑ᶠ x ∈ S, f x
noncomputable def baseVerticesOfCube (L n k m : ℕ) (y : Tower.Vertex L n k m) : Set (Tower.Vertex L n k 0) := {x | (x : PeriodicLattice.FourTorus L n) ∈ PeriodicLattice.refinedBlock m y}
end YangMills.Construction.Tower.TrivialLinearization  section  open Set  noncomputable section  namespace YangMills.Construction  open YangMills.Construction.Matrices  namespace Tower
/-- Linear matrix entries extending the Pauli coordinates. On traceless matrices they agree with the inverse of the Pauli expansion. -/
def pauliCoeff (a : Fin 3) : ComplexMatrix2 →ₗ[ℂ] ℂ where
  toFun X := ![(X 0 1 + X 1 0) / 2, (X 1 0 - X 0 1) / (2 * Complex.I), X 0 0] a
  map_add' X Y := by fin_cases a <;> simp <;> ring
  map_smul' c X := by fin_cases a <;> simp <;> ring
namespace PauliCoefficients
theorem of_sum (x : Fin 3 → ℂ) (a : Fin 3) : pauliCoeff a (∑ b, x b • ComplexMatrix2.pauliFamily b) = x a := by rw [← ComplexMatrix2.coe_symm_pauliCoordinateEquiv]; exact congrFun (OneLoop.pauliCoordinateEquiv.apply_symm_apply x) a
theorem of_family (a' a : Fin 3) : pauliCoeff a' (ComplexMatrix2.pauliFamily a) = if a' = a then 1 else 0 := by simpa [Pi.single_apply, ite_smul] using of_sum (Pi.single a 1) a'
end PauliCoefficients  namespace HessianOfFormMatrix  open OneLoop (pauliCoordinateEquiv)
theorem pauliCoeff_eq_coord {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless) (a : Fin 3) : pauliCoeff a X = pauliCoordinateEquiv ⟨X, hX⟩ a := rfl
theorem halfTrace_mul_eq_sum {X Y : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless) (hY : Y ∈ ComplexMatrix2.traceless) : ComplexMatrix2.halfTrace (X * Y) = ∑ a, pauliCoeff a X * pauliCoeff a Y := by
  simpa only [← ComplexMatrix2.coe_symm_pauliCoordinateEquiv, LinearEquiv.symm_apply_apply, pauliCoeff_eq_coord hX, pauliCoeff_eq_coord hY] using ComplexMatrix2.halfTrace_mul_pauliSums (pauliCoordinateEquiv ⟨X, hX⟩) (pauliCoordinateEquiv ⟨Y, hY⟩)
end HessianOfFormMatrix
theorem eq_sum_pauliCoeff_smul_of_traceless {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless) : X = ∑ a, pauliCoeff a X • ComplexMatrix2.pauliFamily a := by simp only [HessianOfFormMatrix.pauliCoeff_eq_coord hX, ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv, LinearEquiv.symm_apply_apply]
def toPauliCoeffs {σ : Type} (B : σ → ComplexMatrix2) : Fin 3 × σ → ℂ := fun x => pauliCoeff x.1 (B x.2)
def ofPauliCoeffs {σ : Type} (c : Fin 3 × σ → ℂ) : σ → ComplexMatrix2 := fun b => ∑ a, c (a, b) • ComplexMatrix2.pauliFamily a
theorem ofPauliCoeffs_mem_traceless {σ : Type} (c : Fin 3 × σ → ℂ) (b : σ) : ofPauliCoeffs c b ∈ ComplexMatrix2.traceless := by rw [ofPauliCoeffs, ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv]; exact Subtype.property _
def basisForm {L n k j : ℕ} (a : Fin 3) (b : PositiveEdge L n k j) : Edge L n k j → ComplexMatrix2 := open Classical in
  extendOddly fun b' => if b' = b.1 then ComplexMatrix2.pauliFamily a else 0
end Tower  end YangMills.Construction  end  end  namespace YangMills.Construction  open Set  namespace Tower  open PeriodicLattice (FourTorus refinedBlock levelDepth sublattice)
structure RefinedBlocksPartition (L m k n j : ℕ) : Prop where
  ncard_eq : ∀ y : Vertex L m k j, (refinedBlock n y).ncard = L ^ (4 * n)
  subset_sublattice : ∀ y : Vertex L m k j, refinedBlock n y ⊆ (sublattice L m (levelDepth k (j - n)) : Set (FourTorus L m))
  existsUnique_mem : ∀ x : Vertex L m k (j - n), ∃! y : Vertex L m k j, (x : FourTorus L m) ∈ refinedBlock n y
def BlockStructure : Prop := ∀ L m k j : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → j < k → RefinedBlocksPartition L m k 1 (j + 1)
end Tower  end YangMills.Construction  section  open MeasureTheory Set YangMills.Construction.Matrices  namespace YangMills.Construction.PeriodicLattice.BlockAverageBorel  variable {L m : ℕ}
theorem _root_.YangMills.SharedProofs.pathHolonomy_mem {j : ℤ} {U : Bond L m j → ComplexMatrix2} (hU : U ∈ compactGaugeFields L m j) (Γ : List (Bond L m j)) : pathHolonomy U Γ ∈ ComplexMatrix2.specialUnitary := pathHolonomy_mem_submonoid Matrices.ComplexMatrix2.specialUnitary (fun b _ => hU.1 b (mem_univ b))
end YangMills.Construction.PeriodicLattice.BlockAverageBorel  end  section  namespace YangMills.Construction.LinearConstraint  section  variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
noncomputable abbrev absDetOfMap (A : E →ₗ[ℝ] F) : ℝ := A.normDet
theorem absDetOfMap_pos_of_injective (A : E →ₗ[ℝ] F) (h : Function.Injective A) : 0 < absDetOfMap A := by exact lt_of_le_of_ne A.normDet_nonneg (show A.normDet ≠ 0 from (A.normDet_ne_zero_tfae.out 5 1).mp h).symm
theorem absDetOfMap_eq_abs_det_isometry_comp (e : F ≃ₗᵢ[ℝ] E) (A : E →ₗ[ℝ] F) : absDetOfMap A = |LinearMap.det (e.toLinearEquiv.toLinearMap ∘ₗ A)| := by rw [absDetOfMap, ← LinearMap.normDet_eq_abs_det, LinearMap.normDet_comp_of_finrank_eq A _ e.toLinearEquiv.finrank_eq.symm]; exact show A.normDet = e.toLinearIsometry.toLinearMap.normDet * A.normDet by rw [e.toLinearIsometry.normDet_eq_one, one_mul]
noncomputable def normSqForm {X Y : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (l : X →ₗ[ℝ] Y) : QuadraticForm ℝ X := LinearMap.BilinMap.toQuadraticMap ((innerₗ Y).compl₁₂ l l)
end
noncomputable def borderedBlockOperator {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (m : E →ₗ[ℝ] E) (s : F →ₗ[ℝ] E) (t : E →ₗ[ℝ] F) : (E × F) →ₗ[ℝ] E × F := (m.coprod s).prod (t ∘ₗ LinearMap.fst ℝ E F)
noncomputable def kerMapOfCompEq {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {Q Q' : E →ₗ[ℝ] F} (τ : E →ₗ[ℝ] E) (hτ : Q ∘ₗ τ = Q') : LinearMap.ker Q' →ₗ[ℝ] LinearMap.ker Q := τ.restrict fun v hv => LinearMap.mem_ker.mpr ((LinearMap.congr_fun hτ v : Q (τ v) = Q' v).trans (LinearMap.mem_ker.mp hv))
end YangMills.Construction.LinearConstraint  namespace YangMills.Construction.GaussianConstraint  variable {K F : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem symmetricExtension (N : Submodule ℝ K) (S : QuadraticForm ℝ N) : ∃ X : K →ₗ[ℝ] K, X.IsSymmetric ∧ ∀ B : N, inner ℝ (B : K) (X B) = S B := by letI : CompleteSpace N := FiniteDimensional.complete ℝ N; let q := S.comp N.orthogonalProjectionOnto.toLinearMap; obtain ⟨X, hX, hd⟩ := SymmetricOperator.exists_isSymmetric_inner_eq_quadratic K q; refine ⟨X, hX, fun B => ?_⟩; simpa [q, QuadraticMap.comp_apply] using hd (B : K)
/-- Constrained determinant weight. The common Gaussian volume cancels between backgrounds. -/ noncomputable def saddleWeight (Q : K →ₗ[ℝ] F) (S : QuadraticForm ℝ (LinearMap.ker Q)) : ℝ := |LinearMap.det (saddlePointOperator (Classical.choose (symmetricExtension _ S)) Q)| ^ (-(1 / 2) : ℝ)
noncomputable def saddleWeightOfCores {V V' : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (c : InnerProductSpace.Core ℝ V) (c' : InnerProductSpace.Core ℝ V') (M : V →ₗ[ℝ] V') (T : QuadraticForm ℝ (LinearMap.ker M)) : ℝ := letI := c.toNormedAddCommGroup; letI := InnerProductSpace.ofCore c.toCore; letI := c'.toNormedAddCommGroup; letI := InnerProductSpace.ofCore c'.toCore
  saddleWeight M T
end YangMills.Construction.GaussianConstraint  namespace YangMills.Construction.LinearConstraint.GaugeChangeProof  set_option linter.unusedSectionVars false  set_option linter.unusedSimpArgs false  open Module MeasureTheory  section Determinants  variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
theorem det_id_add_comp_comm {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) : LinearMap.det (LinearMap.id + A ∘ₗ B) = LinearMap.det (LinearMap.id + B ∘ₗ A) := by classical let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W; rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, map_add, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bV bW bV, LinearMap.toMatrix_comp bW bV bW]; exact Matrix.det_one_add_mul_comm _ _
theorem det_adjoint_eq (f : V →ₗ[ℝ] V) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by let b := stdOrthonormalBasis ℝ V; rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint f), LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
theorem nonempty_linearIsometryEquiv_of_finrank_eq (h : finrank ℝ V = finrank ℝ W) : Nonempty (V ≃ₗᵢ[ℝ] W) := ⟨(stdOrthonormalBasis ℝ V).equiv ((stdOrthonormalBasis ℝ W).reindex (finCongr h.symm)) (Equiv.refl _)⟩
variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private theorem det_shear {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) (h : ∀ x, B (A x) = 0) : LinearMap.det (LinearMap.id + A ∘ₗ B) = 1 := by rw [det_id_add_comp_comm, show B ∘ₗ A = 0 from LinearMap.ext h, add_zero, LinearMap.det_id]
/-- Clear the border by two row additions and one column addition. -/ theorem border_det (m : G →ₗ[ℝ] G) (t : F →ₗ[ℝ] G) (a s : G →ₗ[ℝ] F) (j : F →ₗ[ℝ] G) (h : ∀ z, s (t z) = z) : |LinearMap.det (borderedBlockOperator m t a)| = |LinearMap.det ((LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ (LinearMap.id - j ∘ₗ a) + t ∘ₗ a)| := by
  let upper (f : F →ₗ[ℝ] G) := LinearMap.id + LinearMap.inl ℝ G F ∘ₗ (f ∘ₗ LinearMap.snd ℝ G F); let lower (f : G →ₗ[ℝ] F) := LinearMap.id + LinearMap.inr ℝ G F ∘ₗ (f ∘ₗ LinearMap.fst ℝ G F); have hu (f) : LinearMap.det (upper f) = 1 := det_shear _ _ fun z => map_zero f; have hd (f) : LinearMap.det (lower f) = 1 := det_shear _ _ fun z => map_zero f; let K := (LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ (LinearMap.id - j ∘ₗ a) + t ∘ₗ a
  have e := congrArg LinearMap.det (show lower (-s) ∘ₗ upper (t - (LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ j) ∘ₗ borderedBlockOperator m t a ∘ₗ lower (-(s ∘ₗ m)) = upper (-t) ∘ₗ (K.prodMap (-LinearMap.id : F →ₗ[ℝ] F)) by
    refine LinearMap.ext fun ⟨x,y⟩ => Prod.ext ?_ ?_ <;>
      simp [K, upper,lower,borderedBlockOperator,h] <;> abel)
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, hd, hu, hd, LinearMap.det_comp, hu, LinearMap.det_prodMap, ← neg_one_smul ℝ (LinearMap.id : F →ₗ[ℝ] F), LinearMap.det_smul, LinearMap.det_id] at e; simpa [abs_mul, abs_pow] using congrArg abs e
end Determinants
-- Saddle
variable {A C : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
/-- Project to the constraint along a section. Clearing the multiplier coordinates turns the saddle determinant into a determinant on the original space. -/ theorem saddle_det (X : A →ₗ[ℝ] A) (Q : A →ₗ[ℝ] C) (j : C →ₗ[ℝ] A) (hj : Q ∘ₗ j = LinearMap.id) : |LinearMap.det (GaussianConstraint.saddlePointOperator X Q)| = |LinearMap.det ((LinearMap.id - j ∘ₗ Q).adjoint ∘ₗ X ∘ₗ (LinearMap.id - j ∘ₗ Q) + Q.adjoint ∘ₗ Q)| := by have ht : j.adjoint ∘ₗ Q.adjoint = LinearMap.id := (by rw [← LinearMap.adjoint_comp,hj,LinearMap.adjoint_id]); rw [show GaussianConstraint.saddlePointOperator X Q = borderedBlockOperator X Q.adjoint Q from rfl, border_det _ _ _ j.adjoint j (fun z => LinearMap.congr_fun ht z),map_sub,LinearMap.adjoint_id, LinearMap.adjoint_comp]
theorem det_saddlePointOperator_conj (X τ : A →ₗ[ℝ] A) (Q : A →ₗ[ℝ] C) : LinearMap.det (GaussianConstraint.saddlePointOperator (LinearMap.adjoint τ ∘ₗ X ∘ₗ τ) (Q ∘ₗ τ)) = LinearMap.det τ ^ 2 * LinearMap.det (GaussianConstraint.saddlePointOperator X Q) := by
  have h : GaussianConstraint.saddlePointOperator (LinearMap.adjoint τ ∘ₗ X ∘ₗ τ) (Q ∘ₗ τ) = ((LinearMap.adjoint τ).prodMap (LinearMap.id : C →ₗ[ℝ] C)) ∘ₗ GaussianConstraint.saddlePointOperator X Q ∘ₗ
        (τ.prodMap (LinearMap.id : C →ₗ[ℝ] C)) := LinearMap.ext fun x => by
    obtain ⟨e, f⟩ := x; simp [GaussianConstraint.saddlePointOperator, LinearMap.adjoint_comp]
  rw [h, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap, det_adjoint_eq, LinearMap.det_id]; ring
/-- Change coordinates and select the desired symmetric extension in one step. Only its quadratic form on the transformed constraint enters the determinant. -/ theorem saddleWeight_precomp (Q Q' : A →ₗ[ℝ] C) (τ : A →ₗ[ℝ] A) (hτ : LinearMap.det τ ≠ 0) (h : Q ∘ₗ τ = Q') (hQ' : Function.Surjective Q') (S : QuadraticForm ℝ (LinearMap.ker Q)) (X : A →ₗ[ℝ] A) (hXs : X.IsSymmetric) (hX : ∀ v : LinearMap.ker Q', inner ℝ (v : A) (X v) = S.comp (kerMapOfCompEq τ h) v) : GaussianConstraint.saddleWeight Q S = |LinearMap.det τ| * |LinearMap.det (GaussianConstraint.saddlePointOperator X Q')| ^ (-(1/2) : ℝ) := by
  obtain ⟨j, hj⟩ := Q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hQ'); let P := LinearMap.id - j ∘ₗ Q'; have hp (x) : P x ∈ LinearMap.ker Q' := (by have he (z) : Q' (j z) = z := LinearMap.congr_fun hj z; simp [LinearMap.mem_ker,P,he]); let Y := Classical.choose (GaussianConstraint.symmetricExtension (LinearMap.ker Q) S); obtain ⟨hYs,hY⟩ := Classical.choose_spec (GaussianConstraint.symmetricExtension (LinearMap.ker Q) S)
  rw [saddle_det X Q' j hj,(show P.adjoint ∘ₗ X ∘ₗ P = P.adjoint ∘ₗ (τ.adjoint ∘ₗ Y ∘ₗ τ) ∘ₗ P by
    refine SymmetricOperator.symmetric_eq_of_diagonal_eq A _ _ (hXs.adjoint_conj P) ((hYs.adjoint_conj τ).adjoint_conj P) (fun x => ?_); simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact (hX ⟨_,hp x⟩).trans (hY (kerMapOfCompEq τ h ⟨_,hp x⟩)).symm),← saddle_det _ Q' j hj,← h,det_saddlePointOperator_conj, abs_mul,abs_of_nonneg (sq_nonneg (LinearMap.det τ)),Real.mul_rpow (sq_nonneg _) (abs_nonneg _)]
  have h2 : (LinearMap.det τ ^ 2) ^ (-(1 / 2) : ℝ) = |LinearMap.det τ|⁻¹ := (by rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]); rw [h2, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hτ), one_mul, GaussianConstraint.saddleWeight]
end YangMills.Construction.LinearConstraint.GaugeChangeProof  namespace YangMills.Construction.LinearConstraint.BorderedDeterminant  open Module  open scoped InnerProductSpace  open GaugeChangeProof  variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- The two maps have equal Gram forms after scaling the normal directions. -/ private theorem gram_det (r : G →ₗ[ℝ] F) (b : ℝ) (hb : 0 < b) (hr : r ∘ₗ r.adjoint = LinearMap.id) (J K : G →ₗ[ℝ] G) (h : ∀ x y, ⟪K x, K y⟫_ℝ = ⟪J x, J y⟫_ℝ + (b-1) * ⟪r (J x), r (J y)⟫_ℝ) : |LinearMap.det K| = Real.sqrt (b ^ finrank ℝ F) * |LinearMap.det J| := by
  let E := LinearMap.id + r.adjoint ∘ₗ ((b-1) • r); have he : LinearMap.det E = b ^ finrank ℝ F := (by have hn : LinearMap.id + ((b-1) • r) ∘ₗ r.adjoint = b • LinearMap.id := (by rw [LinearMap.smul_comp, hr, sub_smul, one_smul, add_comm, sub_add_cancel]); unfold E; rw [det_id_add_comp_comm, hn, LinearMap.det_smul, LinearMap.det_id, mul_one]); have hG : K.adjoint ∘ₗ K = J.adjoint ∘ₗ E ∘ₗ J := LinearMap.ext fun x => ext_inner_right ℝ fun y => by simp only [E,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply, LinearMap.adjoint_inner_left, inner_add_left,real_inner_smul_left,h]
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp; rw [mul_pow, Real.sq_sqrt (by positivity),sq_abs,sq_abs]; have heq := congrArg LinearMap.det hG; rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp,det_adjoint_eq,det_adjoint_eq,he] at heq; linear_combination heq
variable {A Y : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
/- Choose the gauge correction so that the old slice equals an isometric copy
of the residual. Sylvester's identity then reads its Jacobian on the gauge space. -/
private theorem match_slice (D : G →ₗ[ℝ] A) (r r₂ : G →ₗ[ℝ] F) (n : A →ₗ[ℝ] F) (p : A →ₗ[ℝ] G) (l : A →ₗ[ℝ] Y) {b : ℝ} (hb : 0 < b) (hr : r ∘ₗ r.adjoint = LinearMap.id) (hr₂ : r₂ ∘ₗ r₂.adjoint = b • LinearMap.id) (hl : Function.Bijective (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype)) : ∃ U : A →ₗ[ℝ] G, (∀ x, r (U x) = n x) ∧ (∀ x, ‖l (x + D (U x))‖ = ‖p x - b⁻¹ • r₂.adjoint (r₂ (p x))‖) ∧ |LinearMap.det (borderedBlockOperator (p ∘ₗ D) r₂.adjoint (r + n ∘ₗ D))| = Real.sqrt (b ^ finrank ℝ F) * (absDetOfMap (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype) * |LinearMap.det (LinearMap.id + D ∘ₗ U)|) := by
  have hr' (y) : r (r.adjoint y) = y := LinearMap.congr_fun hr y; have hr₂' (y) : r₂ (r₂.adjoint y) = b • y := LinearMap.congr_fun hr₂ y; let s := b⁻¹ • r₂; have hs (y) : s (r₂.adjoint y) = y := (by simp [s,hr₂',smul_smul,hb.ne']); have hfr : finrank ℝ (LinearMap.ker r) = finrank ℝ (LinearMap.ker r₂) := (by obtain ⟨h1, h2⟩ := LinearMap.finrank_range_add_finrank_ker r, LinearMap.finrank_range_add_finrank_ker r₂; have hsur : Function.Surjective r₂ := fun y => ⟨b⁻¹ • r₂.adjoint y, by rw [map_smul]; exact hs y⟩; rw [LinearMap.range_eq_top.2 (show Function.Surjective r from fun y => ⟨_,hr' y⟩),finrank_top] at h1; rw [LinearMap.range_eq_top.2 hsur,finrank_top] at h2; omega); let ι := (LinearMap.ker r).subtype; let L := LinearEquiv.ofBijective (l ∘ₗ D ∘ₗ ι) hl; obtain ⟨⟨e⟩, ⟨f⟩⟩ := nonempty_linearIsometryEquiv_of_finrank_eq L.finrank_eq.symm, nonempty_linearIsometryEquiv_of_finrank_eq (hfr.symm.trans L.finrank_eq); let P := (p - r₂.adjoint ∘ₗ s ∘ₗ p).codRestrict (LinearMap.ker r₂) (fun x => by simp [s,LinearMap.mem_ker,hr₂',smul_smul,hb.ne']); let k := f.toLinearMap ∘ₗ P; let w := L.symm.toLinearMap ∘ₗ (k - l ∘ₗ (LinearMap.id + D ∘ₗ r.adjoint ∘ₗ n)); let U := r.adjoint ∘ₗ n + ι ∘ₗ w
  have hrU (x) : r (U x) = n x := (by rw [show U x = r.adjoint (n x) + ι (w x) from rfl,map_add, hr', show r (ι (w x)) = 0 from (w x).2, add_zero]); have hlU (x) : l (x + D (U x)) = k x := (by rw [show U x = r.adjoint (n x) + ι (w x) from rfl,map_add D,← add_assoc,map_add,(show l (D (ι (w x))) = k x - l (x + D (r.adjoint (n x))) from L.apply_symm_apply _)]; abel); refine ⟨U, hrU, fun x => (by rw [hlU]; change ‖f (P x)‖ = _; rw [f.norm_map, Submodule.coe_norm]; simp [P,s]), ?_⟩
  let π := (LinearMap.id - r.adjoint ∘ₗ r).codRestrict (LinearMap.ker r) (fun x => by simp [LinearMap.mem_ker,hr']); let B := LinearMap.id + ι ∘ₗ (e.toLinearMap ∘ₗ l ∘ₗ D - π); have hB : |LinearMap.det B| = absDetOfMap (l ∘ₗ D ∘ₗ ι) := (by have hπ (x : LinearMap.ker r) : π (ι x) = x := Subtype.ext (by exact show (x : G) - r.adjoint (r x) = x by rw [LinearMap.mem_ker.mp x.2,map_zero,sub_zero]); unfold B; rw [det_id_add_comp_comm, absDetOfMap_eq_abs_det_isometry_comp e]; congr 2; refine LinearMap.ext fun x => ?_; simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,hπ]; abel); let J := B ∘ₗ (LinearMap.id + U ∘ₗ D); let a := r + n ∘ₗ D; have hJ (x) : J x = r.adjoint (a x) + ι (e (k (D x))) := by
    change B (x + U (D x)) = _; rw [(fun y => show B y = r.adjoint (r y) + ι (e (l (D y))) by
      change y + ι (e (l (D y)) - π y) = _
      rw [map_sub, show ι (π y) = y - r.adjoint (r y) from rfl]; abel),map_add,hrU,map_add D,hlU]; rfl
  let K := (p ∘ₗ D) - r₂.adjoint ∘ₗ s ∘ₗ p ∘ₗ D + r₂.adjoint ∘ₗ a; have hK (x) : K x = (P (D x) : G) + r₂.adjoint (a x) := rfl; rw [border_det _ _ _ _ 0 hs]; simp only [LinearMap.zero_comp, sub_zero, LinearMap.comp_id, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]; change |LinearMap.det K| = _
  suffices h : |LinearMap.det K| = Real.sqrt (b ^ finrank ℝ F) * |LinearMap.det J| by rwa [show LinearMap.det J = _ from LinearMap.det_comp B (LinearMap.id + U ∘ₗ D),abs_mul,hB, det_id_add_comp_comm] at h
  apply gram_det r b hb hr; intro x y; have h₁ (z) : r (ι (e (k (D z)))) = 0 := (e _).2; have h₂ (z) : r₂ (P (D z)) = 0 := (P _).2; have h₃ : ⟪ι (e (k (D x))), ι (e (k (D y)))⟫_ℝ = ⟪(P (D x) : G), (P (D y) : G)⟫_ℝ := (e.inner_map_map _ _).trans (f.inner_map_map _ _); simp only [hK,hJ,map_add,inner_add_left,inner_add_right,LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right,hr',hr₂',h₁,h₂,h₃,inner_zero_left,inner_zero_right, real_inner_smul_left,real_inner_smul_right,add_zero]; ring
theorem gaussianNumberViaBorderedDeterminant_holds {C : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C] (D : G →ₗ[ℝ] A) (Dc : F →ₗ[ℝ] C) (Q : A →ₗ[ℝ] C) (r r₂ : G →ₗ[ℝ] F) (n : A →ₗ[ℝ] F) (p : A →ₗ[ℝ] G) (b : ℝ) (T : QuadraticForm ℝ (LinearMap.ker Q)) (X : A →ₗ[ℝ] A) (l : A →ₗ[ℝ] Y) (hQ : Function.Surjective Q) (hrr : r ∘ₗ LinearMap.adjoint r = LinearMap.id) (hQD : Q ∘ₗ D = Dc ∘ₗ r) (hb : 0 < b) (hr₂ : r₂ ∘ₗ LinearMap.adjoint r₂ = b • LinearMap.id) (hghost : LinearMap.det (borderedBlockOperator (p ∘ₗ D) (LinearMap.adjoint r₂) (r + n ∘ₗ D)) ≠ 0) (hXs : X.IsSymmetric) (hXf : (∀ (ξ : A) (g : G), r g = n ξ → ∀ h : ξ + D g ∈ LinearMap.ker Q, inner ℝ ξ (X ξ) = T ⟨_, h⟩ + ‖p ξ - b⁻¹ • LinearMap.adjoint r₂ (r₂ (p ξ))‖ ^ 2)) (hl : Function.Bijective (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype)) : GaussianConstraint.saddleWeight Q (T + (normSqForm l).comp (LinearMap.ker Q).subtype) * absDetOfMap (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype) = (Real.sqrt (b ^ Module.finrank ℝ F))⁻¹ * |LinearMap.det (GaussianConstraint.saddlePointOperator X (Q + Dc ∘ₗ n))| ^ (-(1 / 2) : ℝ) * |LinearMap.det (borderedBlockOperator (p ∘ₗ D) (LinearMap.adjoint r₂) (r + n ∘ₗ D))| := by
  obtain ⟨U,hu,hlu,hd⟩ := match_slice D r r₂ n p l hb hrr hr₂ hl; let τ := LinearMap.id + D ∘ₗ U; have hdτ : LinearMap.det τ ≠ 0 := fun he => by have := abs_ne_zero.mpr hghost; exact this (by rw [hd, he, abs_zero,mul_zero,mul_zero])
  have hτ := (Module.End.isUnit_iff τ).mp ((LinearMap.isUnit_iff_isUnit_det τ).mpr (isUnit_iff_ne_zero.mpr hdτ)); let Q' := Q + Dc ∘ₗ n; have hqd (g) : Q (D g) = Dc (r g) := LinearMap.congr_fun hQD g; have h : Q ∘ₗ τ = Q' := LinearMap.ext fun x => by simp [τ,Q',hqd,hu]
  have hQ' : Function.Surjective Q' := (by rw [← h,LinearMap.coe_comp]; exact hQ.comp hτ.2); let S := T + (normSqForm l).comp (LinearMap.ker Q).subtype; let e := kerMapOfCompEq τ h; have hform (x : LinearMap.ker Q') : inner ℝ (x : A) (X x) = (S.comp e) x := (by have hx : (x : A) + D (U x) ∈ LinearMap.ker Q := (e x).property; rw [hXf _ (U x) (hu x) hx]; exact show T (e x) + _ = T (e x) + inner ℝ (l ((x : A) + D (U x))) (l ((x : A) + D (U x))) by rw [real_inner_self_eq_norm_sq, hlu]); have hpow : Real.sqrt (b ^ finrank ℝ F) ≠ 0 := (Real.sqrt_pos.2 (pow_pos hb _)).ne'; rw [saddleWeight_precomp Q Q' τ hdτ h hQ' S X hXs hform,hd]; unfold τ Q'; field_simp [hpow]
end YangMills.Construction.LinearConstraint.BorderedDeterminant  set_option linter.unusedSectionVars false  set_option linter.unusedSimpArgs false  set_option linter.unusedVariables false  namespace YangMills.Construction.LinearConstraint  namespace LevelwiseDeterminant  variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
theorem det_unitriangular {α : Type} [LinearOrder α] (lev : Ω → α) (N : Matrix Ω Ω ℝ) (h : ∀ e e', lev e ≤ lev e' → N e e' = (1 : Matrix Ω Ω ℝ) e e') : N.det = 1 := by
  let b := fun e => OrderDual.toDual (lev e)
  rw [(show N.BlockTriangular b by
    intro i j hij; have hlt : lev i < lev j := hij
    exact (h i j hlt.le).trans (Matrix.one_apply_ne (fun he => hlt.ne (congrArg lev he)))).det]; refine Finset.prod_eq_one fun a _ => ?_
  rw [(show N.toSquareBlock b a = 1 by ext i j; have h₁ := h i j (le_of_eq (OrderDual.toDual.injective (i.2.trans j.2.symm))); simp [Matrix.toSquareBlock,Matrix.toSquareBlockProp,h₁,Matrix.one_apply,Subtype.ext_iff]),Matrix.det_one]
end LevelwiseDeterminant
open Module MeasureTheory GaugeChangeProof LevelwiseDeterminant in
/-- Triangular changes of variables on constrained levels preserve volume. Only symmetry is needed here. Positivity enters later when taking logarithms. -/ theorem gaussianNumberByLevels : ∀ (E C : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C] (Ω : Type) [Fintype Ω] [DecidableEq Ω] (p : E →ₗ[ℝ] EuclideanSpace ℝ Ω) (q : E →ₗ[ℝ] C) (s : EuclideanSpace ℝ Ω →ₗ[ℝ] E) (j : C →ₗ[ℝ] E) (M : E →ₗ[ℝ] C) (T : QuadraticForm ℝ (LinearMap.ker M)) (B A G : Matrix Ω Ω ℝ), (∀ ξ ξ' : E, inner ℝ ξ ξ' = inner ℝ (p ξ) (p ξ') + inner ℝ (q ξ) (q ξ')) → p ∘ₗ s = LinearMap.id → q ∘ₗ s = 0 → p ∘ₗ j = 0 → q ∘ₗ j = LinearMap.id → M ∘ₗ j = LinearMap.id → B.det = 1 → A.det ≠ 0 → G.IsHermitian → (∀ (ξ : LinearMap.ker M) (u : Ω → ℝ), Matrix.mulVec B (WithLp.ofLp (p (ξ : E))) = Matrix.mulVec A u → T ξ = dotProduct u (Matrix.mulVec G u)) → GaussianConstraint.saddleWeight M T = |G.det| ^ (-(1 / 2) : ℝ) * |A.det| := @fun E C _ _ _ _ _ _ Ω _ _ p q s j M T B A G hin hps hqs hpj hqj hMj hB hA hG hT => by
  let D := B⁻¹ * A; have hDdet : D.det = A.det := (by simp [D,Matrix.det_mul,Matrix.det_nonsing_inv,hB]); have hD : B * D = A := Matrix.mul_nonsing_inv_cancel_left B A (by simp [hB]); have hps' (e) : p (s e) = e := LinearMap.congr_fun hps e; have hqs' (e) : q (s e) = 0 := LinearMap.congr_fun hqs e; have hpj' (c) : p (j c) = 0 := LinearMap.congr_fun hpj c; have hqj' (c) : q (j c) = c := LinearMap.congr_fun hqj c; have hMj' (c) : M (j c) = c := LinearMap.congr_fun hMj c; have hdec (ξ) : ξ = s (p ξ) + j (q ξ) := (by exact sub_eq_zero.mp (inner_self_eq_zero.mp (show inner ℝ (ξ - (s (p ξ) + j (q ξ))) (ξ - (s (p ξ) + j (q ξ))) = (0 : ℝ) by rw [hin]; simp [hps', hqs', hpj', hqj']))); have hadjp : LinearMap.adjoint p = s := LinearMap.ext fun e => ext_inner_right ℝ fun ξ => by rw [LinearMap.adjoint_inner_left, real_inner_comm (p ξ), real_inner_comm ξ, hin]; simp [hps', hqs']
  -- On the constrained coordinates the lift acts by D, with the same determinant as A.
  let S := (s - j ∘ₗ M ∘ₗ s) ∘ₗ D.toEuclideanLin; let W := LinearMap.id + (S - s) ∘ₗ p; have hpS : p ∘ₗ S = D.toEuclideanLin := (by refine LinearMap.ext fun u => ?_; simp [S,hps',hpj']); have hd : LinearMap.det W = A.det := (by unfold W; rw [det_id_add_comp_comm,LinearMap.comp_sub,hps,add_comm,sub_add_cancel, hpS,LinearMap.det_toLpLin,hDdet]); have hpW (x) : p (W x) = D.toEuclideanLin (p x) := show p (x + (S (p x) - s (p x))) = _ by rw [map_add,map_sub,hps',add_sub_cancel]; exact LinearMap.congr_fun hpS (p x)
  have hmw : M ∘ₗ W = q := LinearMap.ext fun x => by have he : M x = M (s (p x)) + q x := (by rw [← hMj' (q x),← map_add]; exact congrArg M (hdec x)); simp only [W,S,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.add_apply,LinearMap.sub_apply, map_add,map_sub,he,hMj']; abel
  let X := p.adjoint ∘ₗ G.toEuclideanLin ∘ₗ p; have hs : X.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).adjoint_conj p; have hx (x : LinearMap.ker q) : inner ℝ (x : E) (X x) = T.comp (kerMapOfCompEq W hmw) x := by rw [QuadraticMap.comp_apply,hT _ (WithLp.ofLp (p x))]; · { simp [X,LinearMap.adjoint_inner_right,EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,dotProduct_comm] }; · { change Matrix.mulVec B (WithLp.ofLp (p (W x))) = _; rw [hpW,Matrix.ofLp_toLpLin,Matrix.mulVec_mulVec,hD] }
  have hq : Function.Surjective q := fun c => ⟨j c,hqj' c⟩; have he : (LinearMap.id - j ∘ₗ q).adjoint ∘ₗ X ∘ₗ (LinearMap.id - j ∘ₗ q) + q.adjoint ∘ₗ q = LinearMap.id + p.adjoint ∘ₗ ((G.toEuclideanLin - LinearMap.id) ∘ₗ p) := LinearMap.ext fun x => ext_inner_right ℝ fun y => by simp only [X,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.sub_apply, inner_add_left,LinearMap.adjoint_inner_left,map_sub,hpj',sub_zero,inner_sub_left, map_zero,inner_zero_left,inner_zero_right]; rw [hin x y]; ring
  have hg : LinearMap.det (LinearMap.id + ((G.toEuclideanLin - LinearMap.id) ∘ₗ p) ∘ₗ p.adjoint) = G.det := (by rw [LinearMap.comp_assoc,hadjp,hps,LinearMap.comp_id,add_comm,sub_add_cancel,LinearMap.det_toLpLin]); rw [saddleWeight_precomp M q W (by rwa [hd]) hmw hq T X hs hx, saddle_det _ _ _ hqj,he,det_id_add_comp_comm p.adjoint,hg,hd,mul_comm]
end YangMills.Construction.LinearConstraint  end  namespace YangMills.Construction.RunningCouplingSlope  open Tower Matrices  noncomputable section  open Set  variable {L m k j : ℕ}
def contourLeg (y : Vertex L m k (j + 1)) (x : Vertex L m k j) (σ : Equiv.Perm (Fin 4)) : List (Edge L m k j) := PeriodicLattice.stepsThroughAxes (PeriodicLattice.blockOffset y x) (y.toSublattice (PeriodicLattice.levelDepth k j)) ((List.finRange 4).map σ)
def contourHolonomy (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) (x : Vertex L m k j) (σ : Equiv.Perm (Fin 4)) : ComplexMatrix2 := PeriodicLattice.pathHolonomy V (contourLeg e.source x σ) * PeriodicLattice.pathHolonomy V (PeriodicLattice.crossingPath e x) * (PeriodicLattice.pathHolonomy V (contourLeg e.target (PeriodicLattice.shiftAcross e x) σ))⁻¹
def contourMean (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) : ComplexMatrix2 := ((1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L) • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) e.source, ∑ σ : Equiv.Perm (Fin 4), contourHolonomy V e x σ
def meanRadius (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) : ℂ := (Matrix.det (contourMean V e)) ^ (1 / 2 : ℂ)
def normalizedMean (V : Edge L m k j → ComplexMatrix2) : Edge L m k (j + 1) → ComplexMatrix2 := fun e => (meanRadius V e)⁻¹ • contourMean V e
structure ChainPoint (L m k : ℕ) where
  fine : Edge L m k 0 → ComplexMatrix2
  noise : (i : Fin k) → PositiveEdge L m k (i + 1) → ComplexMatrix2
def levelField (X : ChainPoint L m k) : (j : ℕ) → Edge L m k j → ComplexMatrix2
  | 0 => X.fine
  | j + 1 =>
    if h : j < k then fieldOfPositiveValues fun e => X.noise ⟨j, h⟩ e * normalizedMean (levelField X j) e.1
    else normalizedMean (levelField X j)
def unitPoint (L m k : ℕ) : ChainPoint L m k := ⟨fun _ => 1, fun _ _ => 1⟩
def traceDefect (g : ComplexMatrix2) : ℝ := 1 - (ComplexMatrix2.halfTrace g).re
def chainAction (a : ℝ) (X : ChainPoint L m k) : ℝ := plaquetteAction L m k X.fine + a * ∑ i : Fin k, ∑ᶠ e : PositiveEdge L m k (i + 1), (meanRadius (levelField X i) e.1).re * traceDefect (X.noise i e)
def logRadiusSum (X : ChainPoint L m k) : ℝ := ∑ i : Fin k, ∑ᶠ e : PositiveEdge L m k (i + 1), Real.log (meanRadius (levelField X i) e.1).re
abbrev LevelForms (L m k : ℕ) : Type := edgeFormSpace L m k 0 × ((i : Fin k) → edgeFormSpace L m k (i + 1))
abbrev LevelValues (L m k : ℕ) : Type := (Edge L m k 0 → ComplexMatrix2) × ((i : Fin k) → Edge L m k (i + 1) → ComplexMatrix2)
def formValues (ξ : LevelForms L m k) : LevelValues L m k := (ξ.1, fun i => ξ.2 i)
def levelPairing (ξ η : LevelValues L m k) : ℝ := (edgeFormPairing ξ.1 η.1).re + ∑ i : Fin k, (edgeFormPairing (ξ.2 i) (η.2 i)).re
def expMove (ξ : LevelForms L m k) (X : ChainPoint L m k) : ChainPoint L m k := ⟨PeriodicLattice.expTwist ξ.1 X.fine, fun i e => ComplexMatrix2.matExp (Complex.I • (ξ.2 i : Edge L m k (i + 1) → ComplexMatrix2) e) * X.noise i e⟩
def leftDeriv (F : ChainPoint L m k → ℝ) (X : ChainPoint L m k) (ξ : LevelForms L m k) : ℝ := deriv (fun t : ℝ => F (expMove (t • ξ) X)) 0
def leftSecondDeriv (F : ChainPoint L m k → ℝ) (X : ChainPoint L m k) (ξ η : LevelForms L m k) : ℝ := deriv (fun s : ℝ => deriv (fun t : ℝ => F (expMove (s • ξ + t • η) X)) 0) 0
def tangentTransport (X : ChainPoint L m k) (ξ : LevelForms L m k) : (j : ℕ) → Edge L m k j → ComplexMatrix2
  | 0 => ξ.1
  | j + 1 =>
    if h : j < k then
      extendOddly fun e => (open Classical in
          if he : e.IsPositivelyOriented then ComplexMatrix2.conjugateBy (X.noise ⟨j, h⟩ ⟨e, he⟩) (holLeftDifferential normalizedMean (levelField X j) (tangentTransport X ξ j) e)
          else 0) + (ξ.2 ⟨j, h⟩ : Edge L m k (j + 1) → ComplexMatrix2) e
    else 0
def IsTopDeriv (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : Prop := ∀ ξ, (T ξ : Edge L m k k → ComplexMatrix2) = tangentTransport X ξ k
def topDeriv (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k := Classical.epsilon (IsTopDeriv X)
def gaugeOrbitValues (X : ChainPoint L m k) (f : Vertex L m k 0 → ComplexMatrix2) : LevelValues L m k := (covDiff X.fine f, fun i => extendOddly fun e => open Classical in
      if he : e.IsPositivelyOriented then ComplexMatrix2.conjugateBy (X.noise i ⟨e, he⟩) (restrictVertexFunction (i + 1) f e.source) - restrictVertexFunction (i + 1) f e.source
      else 0)
def IsGaugeOrbitMap (X : ChainPoint L m k) (T : vertexFunctionSpace L m k 0 →ₗ[ℝ] LevelForms L m k) : Prop := ∀ f, formValues (T f) = gaugeOrbitValues X f
def gaugeOrbitMap (X : ChainPoint L m k) : vertexFunctionSpace L m k 0 →ₗ[ℝ] LevelForms L m k := Classical.epsilon (IsGaugeOrbitMap X)
def composedCubeAverage (X : ChainPoint L m k) : (j : ℕ) → (Vertex L m k 0 → ComplexMatrix2) → Vertex L m k j → ComplexMatrix2
  | 0, f => f
  | j + 1, f => adjointCubeAverage (levelField X j) (composedCubeAverage X j f)
def chainDrift (X : ChainPoint L m k) (ξ : LevelForms L m k) : (j : ℕ) → Vertex L m k j → ComplexMatrix2
  | 0 => 0
  | j + 1 => adjointCubeAverage (levelField X j) (chainDrift X ξ j) + contourLogDrift (levelField X j) (tangentTransport X ξ j)
def shiftedGaugeValues (X : ChainPoint L m k) (ξ : LevelForms L m k) : Edge L m k k → ComplexMatrix2 := tangentTransport X ξ k + covDiff (levelField X k) (chainDrift X ξ k)
def IsShiftedGaugeMap (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : Prop := ∀ ξ, (T ξ : Edge L m k k → ComplexMatrix2) = shiftedGaugeValues X ξ
def IsChainDriftMap (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] Tower.vertexFunctionSpace L m k k) : Prop := ∀ ξ, (T ξ : Tower.Vertex L m k k → Matrices.ComplexMatrix2) = chainDrift X ξ k
def chainDriftMap (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] Tower.vertexFunctionSpace L m k k := Classical.epsilon (IsChainDriftMap X)
def shiftedGaugeMap (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k := topDeriv X + Tower.covDiffAt (levelField X k) ∘ₗ chainDriftMap X
/-- Gauge the curve at the same time as moving the point. In a shifted horizontal direction the resulting top field is stationary to first order. Its second derivative therefore accounts for the full constraint correction. -/ def topRelativeField (X : ChainPoint L m k) (ξ : LevelForms L m k) (e : PositiveEdge L m k k) : ComplexMatrix2 := Complex.I⁻¹ • (PeriodicLattice.gaugeTransform (fun y => ComplexMatrix2.matExp (Complex.I • (-chainDrift X ξ k y))) (levelField (expMove ξ X) k) e.1 * (levelField X k e.1)⁻¹)
def topSecondVariation (X : ChainPoint L m k) (ξ η : LevelForms L m k) : PositiveEdge L m k k → ComplexMatrix2 := fun e => deriv (fun s : ℝ => deriv (fun t : ℝ => topRelativeField X (s • ξ + t • η) e) 0) 0
end
def ContourMeanGaugeCovariant : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k → ∀ V : Edge L n k j → Matrices.ComplexMatrix2, ∀ v : Vertex L n k j → Matrices.ComplexMatrix2, (∀ x, v x ∈ PeriodicLattice.complexGaugeGroup) → ∀ c : Edge L n k (j + 1), c.IsPositivelyOriented → meanRadius (PeriodicLattice.gaugeTransform v V) c = meanRadius V c ∧ normalizedMean (PeriodicLattice.gaugeTransform v V) c = v (c.source.toSublattice (PeriodicLattice.levelDepth k j)) * normalizedMean V c * (v (c.target.toSublattice (PeriodicLattice.levelDepth k j)))⁻¹
noncomputable section  section  open scoped Matrix.Norms.L2Operator  variable {L n m k : ℕ}
def lastNoiseTangent (B : Tower.edgeFormSpace L n (m + 1) (m + 1)) : LevelForms L n (m + 1) := (0, Pi.single (Fin.last m) B)
theorem tangentTransport_succ_of_zero (X : ChainPoint L n k) (ξ : LevelForms L n k) {j : ℕ} (hj : j < k) (hzero : tangentTransport X ξ j = 0) : tangentTransport X ξ (j + 1) = (ξ.2 ⟨j, hj⟩ : Edge L n k (j + 1) → ComplexMatrix2) := by classical have hd (b : Edge L n k (j + 1)) (hb : b.IsPositivelyOriented) : holLeftDifferential normalizedMean (levelField X j) 0 b = 0 := (by simp [holLeftDifferential, extendOddly, hb, logDirectionalDeriv]); funext b; rw [tangentTransport, dif_pos hj, hzero]; open Classical in exact if hb : b.IsPositivelyOriented then (by simp [extendOddly, hb, hd b hb, ComplexMatrix2.conjugateBy]) else (by have hp := PeriodicLattice.Bond.opposite_isPositivelyOriented hb; simp [extendOddly, hb, hp, hd b.opposite hp, ComplexMatrix2.conjugateBy, (ξ.2 ⟨j, hj⟩).2.2 b])
def singleNoiseTangent (i : Fin k) (B : edgeFormSpace L n k ((i : ℕ) + 1)) : LevelForms L n k := (0, Pi.single i B)
variable (X : ChainPoint L n k) (i : Fin k) (B : edgeFormSpace L n k ((i : ℕ) + 1))
theorem tangentTransport_singleNoise_before : ∀ j, j ≤ (i : ℕ) → tangentTransport X (singleNoiseTangent i B) j = 0 := fun j => by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj; have h : j < k := (Nat.lt_of_succ_le hj).trans i.isLt; have hne : (⟨j, h⟩ : Fin k) ≠ i := fun e => by have : j = (i : ℕ) := congrArg Fin.val e; omega
    rw [tangentTransport_succ_of_zero X _ h (ih (by omega))]; simp [singleNoiseTangent, Pi.single_eq_of_ne hne]
theorem tangentTransport_singleNoise_at : tangentTransport X (singleNoiseTangent i B) ((i : ℕ) + 1) = (B : Edge L n k ((i : ℕ) + 1) → ComplexMatrix2) := by simpa only [singleNoiseTangent, Pi.single_eq_same] using (tangentTransport_succ_of_zero X (singleNoiseTangent i B) i.isLt (tangentTransport_singleNoise_before X i B i le_rfl))
end  section  open Set  variable {L m k : ℕ}
/-- Cancel the change in the top field by left translation of the final noise. -/
def fibreMove (X : ChainPoint L m k) (ξ : LevelForms L m k) : ChainPoint L m k := let Y := expMove ξ X
  ⟨Y.fine, fun i e => (if i.val + 1 = k then
       (levelField Y (i + 1) e.1 * (levelField X (i + 1) e.1)⁻¹)⁻¹
     else 1) * Y.noise i e⟩
def IsFibreHessian (a : ℝ) (X : ChainPoint L m k) (T : QuadraticForm ℝ (LinearMap.ker (topDeriv X))) : Prop := ∀ ξ : LinearMap.ker (topDeriv X), T ξ = deriv (deriv fun r : ℝ => chainAction a (fibreMove X (r • (ξ : LevelForms L m k)))) 0
def fibreHessian (a : ℝ) (X : ChainPoint L m k) : QuadraticForm ℝ (LinearMap.ker (topDeriv X)) := Classical.epsilon (IsFibreHessian a X)
def IsLevelCore (c : InnerProductSpace.Core ℝ (LevelForms L m k)) : Prop := ∀ ξ ξ' : LevelForms L m k, c.inner ξ ξ' = levelPairing (formValues ξ) (formValues ξ')
def LevelFormsEuclidean (L m k : ℕ) : Prop := FiniteDimensional ℝ (LevelForms L m k) ∧ ∃ c : InnerProductSpace.Core ℝ (LevelForms L m k), IsLevelCore c
def levelGaussianNumber (M : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) (T : QuadraticForm ℝ (LinearMap.ker M)) : ℝ := open Classical in
  if h : LevelFormsEuclidean L m k ∧ EdgeFormsEuclidean L m k k then
    haveI := h.1.1
    haveI := h.2.1
    GaussianConstraint.saddleWeightOfCores h.1.2.choose h.2.2.choose M T
  else 0
def levelSaddleDet (X : LevelForms L m k →ₗ[ℝ] LevelForms L m k) (M : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : ℝ := open Classical in
  if h : LevelFormsEuclidean L m k ∧ EdgeFormsEuclidean L m k k then
    haveI := h.1.1
    haveI := h.2.1
    GaussianConstraint.saddleDetOfCores h.1.2.choose h.2.2.choose X M
  else 0
def restrictToTopLinear (L m k : ℕ) : vertexFunctionSpace L m k 0 →ₗ[ℝ] vertexFunctionSpace L m k k where
  toFun l := ⟨restrictVertexFunction k l.val, fun _ _ => l.2 _ (Set.mem_univ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def topVanishingGauges (L m k : ℕ) : Submodule ℝ (vertexFunctionSpace L m k 0) := LinearMap.ker (restrictToTopLinear L m k)
theorem vanishing_at_top (w : topVanishingGauges L m k) (y : Vertex L m k k) : restrictVertexFunction k w.val.val y = 0 := congrArg (fun f : vertexFunctionSpace L m k k => f.val y) (show restrictToTopLinear L m k w.val = 0 from w.property)
def sliceOrbitVolume {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : ℝ := open Classical in
  if h : VertexFunctionsEuclidean L m k 0 then
    haveI := h.1
    letI := h.2.choose.toNormedAddCommGroup; letI := InnerProductSpace.ofCore h.2.choose.toCore
    LinearConstraint.absDetOfMap (l ∘ₗ gaugeOrbitMap X ∘ₗ (topVanishingGauges L m k).subtype)
  else 0
def gaugedFormValue (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) (ξ : LevelForms L m k) : ℝ := leftSecondDeriv (chainAction a) X ξ ξ - (traceFinsumPairing (restrictToPositiveEdges (μ : Edge L m k k → ComplexMatrix2)) (topSecondVariation X ξ ξ)).re
theorem gaugedFormValue_zero (a : ℝ) (X : ChainPoint L m k) (ξ : LevelForms L m k) : gaugedFormValue a X 0 ξ = RunningCouplingSlope.leftSecondDeriv (chainAction a) X ξ ξ := by simp [gaugedFormValue, traceFinsumPairing, restrictToPositiveEdges, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace]
/-- The action of the average on gauge generators is restriction plus the drift induced by the orbit. Its value on compact fields is proved below. -/ def composedCubeAverageLinear (X : ChainPoint L m k) : vertexFunctionSpace L m k 0 →ₗ[ℝ] vertexFunctionSpace L m k k := restrictToTopLinear L m k + chainDriftMap X ∘ₗ gaugeOrbitMap X
def composedTranspose (X : ChainPoint L m k) : vertexFunctionSpace L m k k →ₗ[ℝ] vertexFunctionSpace L m k 0 := PairedFunctionSpace.realTransposeMap (S := pairedFunctions (Vertex L m k 0)) (S' := pairedFunctions (Vertex L m k k)) (composedCubeAverageLinear X)
/-- Use the actual chain average for the gauge slice. The two off-diagonal blocks of the ghost operator are then transposes of one another. -/ def chainGaugeResidual (X : ChainPoint L m k) (B : edgeFormSpace L m k 0) : vertexFunctionSpace L m k 0 := covDiffRealTranspose L m k X.fine B - ((L : ℝ) ^ (4 * k)) • composedTranspose X (composedCubeAverageLinear X (covDiffRealTranspose L m k X.fine B))
def gaugedRightValue (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) (ξ : LevelForms L m k) : ℝ := gaugedFormValue a X μ ξ + traceFinsumNorm (chainGaugeResidual X ξ.1 : Vertex L m k 0 → ComplexMatrix2) ^ 2
def IsGaugedOperator (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) (T : LevelForms L m k →ₗ[ℝ] LevelForms L m k) : Prop := (∀ ξ ξ' : LevelForms L m k, levelPairing (formValues ξ) (formValues (T ξ')) = levelPairing (formValues (T ξ)) (formValues ξ')) ∧ ∀ ξ : LevelForms L m k, levelPairing (formValues ξ) (formValues (T ξ)) = gaugedRightValue a X μ ξ
def gaugedOperator (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) : LevelForms L m k →ₗ[ℝ] LevelForms L m k := Classical.epsilon (IsGaugedOperator a X μ)
def ghostBlockOperator (X : ChainPoint L m k) : (vertexFunctionSpace L m k 0 × vertexFunctionSpace L m k k) →ₗ[ℝ] vertexFunctionSpace L m k 0 × vertexFunctionSpace L m k k := ((covDiffRealTranspose L m k X.fine ∘ₗ covDiffLinear L m k X.fine).coprod (composedTranspose X)).prod (composedCubeAverageLinear X ∘ₗ LinearMap.fst ℝ _ _)
def chainFreeEnergy (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) : ℝ := -(1 / 2) * Real.log |levelSaddleDet (gaugedOperator a X μ) (shiftedGaugeMap X)| + 3 / 2 * logRadiusSum X + Real.log |LinearMap.det (ghostBlockOperator X)|
def IsCompactValued (X : ChainPoint L m k) : Prop := (∀ i e, X.noise i e ∈ PeriodicLattice.compactGaugeGroup) ∧ ∀ j ≤ k, levelField X j ∈ fieldSpace L m k j
structure IsMinimizerOver (a : ℝ) (W : Edge L m k k → ComplexMatrix2) (X : ChainPoint L m k) : Prop where
  compact : IsCompactValued X
  top_eq : levelField X k = W
  le : ∀ X' : ChainPoint L m k, IsCompactValued X' → levelField X' k = W → chainAction a X ≤ chainAction a X'
def IsTopMultiplier (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) : Prop := ∀ ξ, leftDeriv (chainAction a) X ξ = (edgeFormPairing (μ : Edge L m k k → ComplexMatrix2) (topDeriv X ξ : Edge L m k k → ComplexMatrix2)).re
def chainLogWeight {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (a : ℝ) (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : ℝ := Real.log (levelGaussianNumber (topDeriv X) (fibreHessian a X + (LinearConstraint.normSqForm l).comp (LinearMap.ker (topDeriv X)).subtype) * sliceOrbitVolume X l) + 3 / 2 * logRadiusSum X
def IsTransversalSlice {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : Prop := Function.Bijective (l ∘ₗ gaugeOrbitMap X ∘ₗ (topVanishingGauges L m k).subtype)
end  variable {L n k : ℕ}
def extendFromTopLinear (L n k : ℕ) : Tower.vertexFunctionSpace L n k k →ₗ[ℝ] Tower.vertexFunctionSpace L n k 0 := Tower.vertexExtendByZeroLinear
def fineSlotTranspose (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) : LevelForms L n k →ₗ[ℝ] Tower.vertexFunctionSpace L n k 0 := Tower.covDiffRealTranspose L n k U ∘ₗ LinearMap.fst ℝ _ _
structure ChainLinearMapsAt (X : ChainPoint L n k) : Prop where
  topDeriv_spec : IsTopDeriv X (topDeriv X)
  orbit_spec : IsGaugeOrbitMap X (gaugeOrbitMap X)
  shifted_spec : IsShiftedGaugeMap X (shiftedGaugeMap X)
  drift_spec : IsChainDriftMap X (chainDriftMap X)
  extend_pairing : ∀ (g : Tower.vertexFunctionSpace L n k k) (l : Tower.vertexFunctionSpace L n k 0), Tower.traceFinsumPairing (extendFromTopLinear L n k g : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) (l : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) = Tower.traceFinsumPairing (g : Tower.Vertex L n k k → Matrices.ComplexMatrix2) (restrictToTopLinear L n k l : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
  restrict_extend : ∀ g, restrictToTopLinear L n k (extendFromTopLinear L n k g) = g
  orbit_levels : ∀ ξ : Tower.vertexFunctionSpace L n k 0, ∀ j, j ≤ k → tangentTransport X (gaugeOrbitMap X ξ) j = Tower.covDiff (levelField X j) (Tower.restrictVertexFunction j ξ.val)
  topDeriv_surjective : Function.Surjective (topDeriv X)
  topDeriv_orbit : ∀ l, topDeriv X (gaugeOrbitMap X l) = Tower.covDiffAt (levelField X k) (restrictToTopLinear L n k l)
  mean_apply : ∀ l : Tower.vertexFunctionSpace L n k 0, (composedCubeAverageLinear X l).val = composedCubeAverage X k l.val
  fine_apply : ∀ l : Tower.vertexFunctionSpace L n k 0, (Tower.covDiffLinear L n k X.fine l).val = Tower.covDiff X.fine l.val
  orbit_fst : ∀ l, (gaugeOrbitMap X l).1 = Tower.covDiffLinear L n k X.fine l
  iterTranspose_pairing : ∀ (g : Tower.vertexFunctionSpace L n k k) (l : Tower.vertexFunctionSpace L n k 0), Tower.traceFinsumPairing (composedTranspose X g : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) (l : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) = Tower.traceFinsumPairing (g : Tower.Vertex L n k k → Matrices.ComplexMatrix2) (composedCubeAverageLinear X l : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
  iterAverage_transpose : ∀ g, composedCubeAverageLinear X (composedTranspose X g) = ((L : ℝ) ^ (4 * k))⁻¹ • g
def gaugeTransformPoint (v : Vertex L n k 0 → Matrices.ComplexMatrix2) (X : ChainPoint L n k) : ChainPoint L n k := ⟨fun b => v b.source * X.fine b * (v b.target)⁻¹, fun i c => restrictVertexFunction (i + 1) v c.1.source * X.noise i c * (restrictVertexFunction (i + 1) v c.1.source)⁻¹⟩
def IsConjugatedCurrent (v : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) (J J' : LevelForms L n k) : Prop := formValues J' = (Tower.adjointForm v (J.1 : Tower.Edge L n k 0 → Matrices.ComplexMatrix2), fun i : Fin k => Tower.adjointForm (Tower.restrictVertexFunction ((i : ℕ) + 1) v) (J.2 i : Tower.Edge L n k (i + 1) → Matrices.ComplexMatrix2))
end  open Conventions
def NormalizedMeanAtOne : Prop := ∀ L : ℕ, IsAdmissibleBlockingFactor L → ∀ m k j : ℕ, 0 < m → j < k → ∀ e : Edge L m k (j + 1), e.IsPositivelyOriented → contourMean (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e = 1 ∧ meanRadius (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e = 1 ∧ normalizedMean (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e = 1 ∧ ∀ B ∈ complexEdgeForms L m k j, holLeftDifferential normalizedMean (fun _ => 1) B e = linearSmoothing L m k j B e
theorem NormalizedMeanAtOne.level {L n k : ℕ} (hD : NormalizedMeanAtOne) (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) : ∀ j, j ≤ k → levelField (unitPoint L n k) j = fun _ => 1 := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; rw [levelField, dif_pos (show j < k from hj), ih (Nat.le_of_succ_le hj)]
      exact (congrArg fieldOfPositiveValues (by funext e; exact (one_mul _).trans (hD L hL n k j hn hj e.1 e.2).2.2.1)).trans (Tower.fieldOfPositiveValues_recover (W := fun _ : Edge L n k (j+1) => (1 : ComplexMatrix2)) fun _ => inv_one.symm)
open scoped Matrix.Norms.L2Operator  namespace QuaternionicContourMeans
noncomputable def quaternionMatrices : Submodule ℝ ComplexMatrix2 where
  carrier := {M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  add_mem' := by
    rintro A B ⟨hA₁, hA₂⟩ ⟨hB₁, hB₂⟩; refine ⟨by simp [Matrix.add_apply, hA₁, hB₁], ?_⟩
    · simp only [Matrix.add_apply, hA₂, hB₂, star_add]; ring
  zero_mem' := by simp
  smul_mem' := by rintro c A ⟨hA₁, hA₂⟩; exact ⟨by simp [Matrix.smul_apply, hA₁], by simp [Matrix.smul_apply, hA₂]⟩
variable {L n k j : ℕ}
theorem pathHolonomy_mem_compact {V : Edge L n k j → ComplexMatrix2} (hV : ∀ b, V b ∈ PeriodicLattice.compactGaugeGroup) (γ : List (Edge L n k j)) : PeriodicLattice.pathHolonomy V γ ∈ PeriodicLattice.compactGaugeGroup := PeriodicLattice.pathHolonomy_mem_submonoid ComplexMatrix2.specialUnitary (U := V) (γ := γ) fun b _ => hV b
theorem contourMean_mem_quaternionMatrices [Finite (Vertex L n k j)] {V : Edge L n k j → ComplexMatrix2} (hV : ∀ b, V b ∈ PeriodicLattice.compactGaugeGroup) (c : Edge L n k (j + 1)) : contourMean V c ∈ quaternionMatrices := by have hfin : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source : Set (Vertex L n k j)).Finite := Set.toFinite _; rw [contourMean, finsum_mem_eq_finite_toFinset_sum _ hfin, (show ((1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L) = (((1 / 24 : ℝ) * ((L : ℝ) ^ (-4 : ℤ)) : ℝ) : ℂ) by simp [PeriodicLattice.inverseFourthPowerWeight]), Complex.coe_smul]; refine quaternionMatrices.smul_mem _ (quaternionMatrices.sum_mem fun x _ => quaternionMatrices.sum_mem fun π _ => ?_); exact ComplexMatrix2.quaternion_entries_of_mem_specialUnitary (ComplexMatrix2.specialUnitary.mul_mem (ComplexMatrix2.specialUnitary.mul_mem (pathHolonomy_mem_compact hV _) (pathHolonomy_mem_compact hV _)) (PeriodicLattice.OrientedLinks.inv_mem_compact (pathHolonomy_mem_compact hV _)))
end QuaternionicContourMeans  namespace NoiseRadiusLocal
theorem det_normalizedMean {L n k j : ℕ} (U : Edge L n k j → ComplexMatrix2) (c : Edge L n k (j + 1)) (h : meanRadius U c ≠ 0) : Matrix.det (normalizedMean U c) = 1 := by rw [normalizedMean, Matrix.det_smul, Fintype.card_fin, inv_pow, (show meanRadius U c ^ 2 = Matrix.det (contourMean U c) by simpa [meanRadius] using Complex.cpow_nat_inv_pow (Matrix.det (contourMean U c)) (n := 2) (by norm_num)).symm, inv_mul_cancel₀]; exact pow_ne_zero 2 h
