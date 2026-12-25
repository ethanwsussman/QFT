import Solution.ChallengeDefinitions  set_option autoImplicit false
open scoped Matrix ComplexOrder RealInnerProductSpace
noncomputable section
namespace YangMills.GaugeGroups

theorem isCompact_unitaryGroup (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ)) ?_
  intro U hU; simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary hU i j

instance (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup d)


namespace GaugeDatum
variable (D : GaugeDatum)
/-- The same matrices, with the trace inner product used for the estimates. -/
def TraceMatrix : Type := D.MatrixSpace

instance : CompactSpace D.G := isCompact_iff_compactSpace.mp D.isClosed_G.isCompact

instance : MeasurableSpace D.G := borel D.G

instance : BorelSpace D.G := ⟨rfl⟩

def haar : MeasureTheory.Measure D.G := MeasureTheory.Measure.haarMeasure ⊤

instance : MeasureTheory.IsProbabilityMeasure D.haar := by
  constructor
  have h := MeasureTheory.Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts D.G))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h


instance : Ring D.TraceMatrix := inferInstanceAs (Ring (Matrix (Fin D.d) (Fin D.d) ℂ))

instance : StarRing D.TraceMatrix := inferInstanceAs (StarRing (Matrix (Fin D.d) (Fin D.d) ℂ))

instance : Module ℝ D.TraceMatrix := inferInstanceAs (Module ℝ (Matrix (Fin D.d) (Fin D.d) ℂ))

instance : Module.Finite ℝ D.TraceMatrix := inferInstanceAs (Module.Finite ℝ (Matrix (Fin D.d) (Fin D.d) ℂ))

def toMatrix : D.TraceMatrix ≃ Matrix (Fin D.d) (Fin D.d) ℂ := Equiv.refl _

variable {D}

@[simp] theorem toMatrix_add (A B : D.TraceMatrix) : D.toMatrix (A + B) = D.toMatrix A + D.toMatrix B := rfl

@[simp] theorem toMatrix_sub (A B : D.TraceMatrix) : D.toMatrix (A - B) = D.toMatrix A - D.toMatrix B := rfl

@[simp] theorem toMatrix_neg (A : D.TraceMatrix) : D.toMatrix (-A) = -D.toMatrix A := rfl

@[simp] theorem toMatrix_zero : D.toMatrix 0 = 0 := rfl

@[simp] theorem toMatrix_one : D.toMatrix 1 = 1 := rfl

@[simp] theorem toMatrix_mul (A B : D.TraceMatrix) : D.toMatrix (A * B) = D.toMatrix A * D.toMatrix B := rfl

@[simp] theorem toMatrix_smul (r : ℝ) (A : D.TraceMatrix) : D.toMatrix (r • A) = r • D.toMatrix A := rfl

@[simp] theorem toMatrix_star (A : D.TraceMatrix) : D.toMatrix (star A) = (D.toMatrix A)ᴴ := rfl

variable (D)

instance : Inner ℝ D.TraceMatrix :=
  ⟨fun A B => D.c⁻¹ * (Matrix.trace ((D.toMatrix A)ᴴ * D.toMatrix B)).re⟩

variable {D}

theorem inner_def (A B : D.TraceMatrix) : ⟪A, B⟫ = D.c⁻¹ * (Matrix.trace ((D.toMatrix A)ᴴ * D.toMatrix B)).re := rfl

theorem re_trace_conjTranspose_mul_comm {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (Pᴴ * Q)).re = (Matrix.trace (Qᴴ * P)).re := by
  have h : (Qᴴ * P)ᴴ = Pᴴ * Q := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← h, Matrix.trace_conjTranspose]; simp

theorem trace_conjTranspose_mul_self_nonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ Matrix.trace (Pᴴ * P) :=
  (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg

variable (D)

instance : NormedAddCommGroup D.TraceMatrix :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ D.TraceMatrix _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun A B => by
        rw [conj_trivial, inner_def, inner_def, re_trace_conjTranspose_mul_comm]
      re_inner_nonneg := fun A => by
        rw [RCLike.re_to_real, inner_def]
        exact mul_nonneg (inv_nonneg.mpr D.c_pos.le)
          (Complex.le_def.mp (trace_conjTranspose_mul_self_nonneg (D.toMatrix A))).1
      definite := fun A h => by
        rw [inner_def] at h
        have hre : (Matrix.trace ((D.toMatrix A)ᴴ * D.toMatrix A)).re = 0 :=
          (mul_eq_zero.mp h).resolve_left (inv_ne_zero D.c_pos.ne')
        have him := (Complex.le_def.mp (trace_conjTranspose_mul_self_nonneg (D.toMatrix A))).2
        have htr : Matrix.trace ((D.toMatrix A)ᴴ * D.toMatrix A) = 0 :=
          Complex.ext (by simpa using hre) (by simpa using him.symm)
        exact D.toMatrix.injective
          ((Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr).trans toMatrix_zero.symm)
      add_left := fun A B C => by
        simp only [inner_def, toMatrix_add, Matrix.conjTranspose_add, Matrix.add_mul,
          Matrix.trace_add, Complex.add_re, mul_add]
      smul_left := fun A B r => by
        simp only [inner_def, toMatrix_smul, conj_trivial, Matrix.conjTranspose_smul, star_trivial,
          Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
        ring }

instance : InnerProductSpace ℝ D.TraceMatrix := InnerProductSpace.ofCore _

def toSpace (g : D.G) : D.TraceMatrix :=
  D.toMatrix.symm ((g : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ)

def groupSet : Set D.TraceMatrix := Set.range D.toSpace

def exp (X : D.TraceMatrix) : D.TraceMatrix := D.toMatrix.symm (NormedSpace.exp (D.toMatrix X))

def oneParameterSet : Set D.TraceMatrix := {X | ∀ t : ℝ, D.exp (t • X) ∈ D.groupSet}

def traceLieAlgebra : Submodule ℝ D.TraceMatrix := D.lieAlgebra

def lieProjection : D.TraceMatrix →L[ℝ] D.TraceMatrix := D.traceLieAlgebra.starProjection

def dim : ℕ := Module.finrank ℝ D.traceLieAlgebra

def distToGroup (M : D.TraceMatrix) : ℝ := Metric.infDist M D.groupSet

def supportFunction (M : D.TraceMatrix) : ℝ := ⨆ g : D.G, ⟪M, D.toSpace g⟫

def supportGap (M V : D.TraceMatrix) : ℝ := D.supportFunction M - ⟪M, V⟫

def coreConstants : Set ℝ :=
  {K | ∀ g ∈ D.groupSet, ‖g - 1 - D.lieProjection (g - 1)‖ ≤ K * ‖g - 1‖ ^ 2}

def coreConstant : ℝ := sInf D.coreConstants

def reach : ℝ := 1 / (2 * D.coreConstant)

def IsNearestPoint (M u : D.TraceMatrix) : Prop := u ∈ D.groupSet ∧ dist M u = D.distToGroup M

def nearestPoint (M : D.TraceMatrix) : D.TraceMatrix := Classical.epsilon (D.IsNearestPoint M)

def opNorm (M : D.TraceMatrix) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D.toMatrix M)‖

def IsLieIdeal (I : Submodule ℝ D.TraceMatrix) : Prop := I ≤ D.traceLieAlgebra ∧ ∀ X ∈ D.traceLieAlgebra, ∀ Y ∈ I, ⁅X, Y⁆ ∈ I
