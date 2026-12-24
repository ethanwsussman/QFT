import Mathlib
noncomputable section
open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace NNReal

namespace YangMills.Construction.HilbertSpaceBasics
section Forms
variable {𝒱 : Type*}
def IsHermitianForm (b : 𝒱 → 𝒱 → ℂ) : Prop := ∀ x y, b y x = conj (b x y)
def formSeminorm (b : 𝒱 → 𝒱 → ℂ) (x : 𝒱) : ℝ := Real.sqrt (b x x).re
variable [AddCommGroup 𝒱] [Module ℂ 𝒱]
structure IsSesquilinear (b : 𝒱 → 𝒱 → ℂ) : Prop where
  add_left : ∀ x₁ x₂ y, b (x₁ + x₂) y = b x₁ y + b x₂ y
  smul_left : ∀ (z : ℂ) x y, b (z • x) y = conj z * b x y
  add_right : ∀ x y₁ y₂, b x (y₁ + y₂) = b x y₁ + b x y₂
  smul_right : ∀ (z : ℂ) x y, b x (z • y) = z * b x y
structure IsPosSemidef (b : 𝒱 → 𝒱 → ℂ) : Prop extends IsSesquilinear b where
  nonneg : ∀ x, 0 ≤ b x x
theorem IsSesquilinear.hermitian_of_real_diag {s : 𝒱 → 𝒱 → ℂ} (hs : IsSesquilinear s)
    (hr : ∀ x, (s x x).im = 0) : IsHermitianForm s := fun x y => by
  have d₁ := hr x; have d₂ := hr y
  have s₁ := hr (x + y); have s₂ := hr (x + Complex.I • y)
  rw [hs.add_left, hs.add_right, hs.add_right] at s₁
  rw [hs.add_left, hs.add_right, hs.add_right, hs.smul_left, hs.smul_left, hs.smul_right, hs.smul_right] at s₂
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.mul_re] at s₁ s₂
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith
theorem IsPosSemidef.isHermitianForm {b : 𝒱 → 𝒱 → ℂ} (h : IsPosSemidef b) : IsHermitianForm b :=
  h.toIsSesquilinear.hermitian_of_real_diag fun x => (Complex.le_def.mp (h.nonneg x)).2.symm
@[reducible] def toPreInnerCore {b : 𝒱 → 𝒱 → ℂ} (h : IsPosSemidef b) :
    PreInnerProductSpace.Core ℂ 𝒱 where
  inner := b
  conj_inner_symm x y := (h.isHermitianForm y x).symm
  re_inner_nonneg x := (Complex.le_def.mp (h.nonneg x)).1
  add_left := h.add_left
  smul_left x y r := h.smul_left r x y
theorem core_norm_sq_le_diagonal (C : PreInnerProductSpace.Core ℂ 𝒱) (x y : 𝒱) :
    ‖C.inner x y‖ ^ 2 ≤ (C.inner x x).re * (C.inner y y).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ 𝒱 _ _ _ C x y
  change ‖C.inner x y‖ * ‖C.inner y x‖ ≤ (C.inner x x).re * (C.inner y y).re at h
  rw [← C.conj_inner_symm y x, Complex.norm_conj] at h; simpa only [sq] using h
theorem IsPosSemidef.norm_sq_le_diagonal {b : 𝒱 → 𝒱 → ℂ} (h : IsPosSemidef b) (F G : 𝒱) :
    ‖b F G‖ ^ 2 ≤ (b F F).re * (b G G).re := core_norm_sq_le_diagonal (toPreInnerCore h) F G
def FormSpace (b : 𝒱 → 𝒱 → ℂ) (_h : IsPosSemidef b) : Type _ := 𝒱
instance (b : 𝒱 → 𝒱 → ℂ) (h : IsPosSemidef b) : SeminormedAddCommGroup (FormSpace b h) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ 𝒱 _ _ _ (toPreInnerCore h)
instance (b : 𝒱 → 𝒱 → ℂ) (h : IsPosSemidef b) : InnerProductSpace ℂ (FormSpace b h) :=
  InnerProductSpace.ofCore (toPreInnerCore h)
theorem IsPosSemidef.norm_le_formSeminorm_mul {b : 𝒱 → 𝒱 → ℂ} (h : IsPosSemidef b) (x y : 𝒱) :
    ‖b x y‖ ≤ formSeminorm b x * formSeminorm b y :=
  norm_inner_le_norm (𝕜 := ℂ) (show FormSpace b h from x) (show FormSpace b h from y)
abbrev FormCompletion (b : 𝒱 → 𝒱 → ℂ) (h : IsPosSemidef b) : Type _ := UniformSpace.Completion (FormSpace b h)
def completionClass (b : 𝒱 → 𝒱 → ℂ) (h : IsPosSemidef b) : 𝒱 →ₗ[ℂ] FormCompletion b h :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := FormSpace b h)).toLinearMap
end Forms
section Bounded
variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
variable [CompleteSpace ℋ]
def IsUnitaryOp (A : ℋ →L[ℂ] ℋ) : Prop := star A * A = 1 ∧ A * star A = 1
def IsOpSemigroup (T : ℝ≥0 → ℋ →L[ℂ] ℋ) : Prop := T 0 = 1 ∧ ∀ t t', T t * T t' = T (t + t')
/-- The diagonal matrix elements of a positive contraction decrease to a nonnegative limit. -/
theorem inner_pow_nonneg_antitone {T : ℋ →L[ℂ] ℋ} (h0 : 0 ≤ T) (h1 : T ≤ 1) (x : ℋ) :
    (∀ n : ℕ, 0 ≤ ⟪x, (T^n) x⟫_ℂ) ∧ Antitone (fun n : ℕ => ⟪x, (T^n) x⟫_ℂ) := by
  refine ⟨fun n => (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CStarAlgebra.pow_nonneg T n h0)).inner_nonneg_right x, @fun m n hmn => ?_⟩
  have hx := (ContinuousLinearMap.le_def.mp (CStarAlgebra.pow_antitone h1 h0 hmn)).inner_nonneg_right x
  rw [sub_apply, inner_sub_right] at hx; exact sub_nonneg.mp hx
end Bounded
end YangMills.Construction.HilbertSpaceBasics

namespace YangMills.Construction.FormCompletion
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
open HilbertSpaceBasics (IsPosSemidef formSeminorm)

open Classical in
/-- Mirror spaces are named for arbitrary probability measures. A form without
reflection positivity gets the zero completion. -/
def formOrZero (q : V → V → ℂ) : V → V → ℂ :=
  if IsPosSemidef q then q else 0

theorem formOrZero_pos (q : V → V → ℂ) : IsPosSemidef (formOrZero q) := by
  classical
  unfold formOrZero
  split
  · assumption
  · exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩

abbrev FormHilbertSpace (q : V → V → ℂ) := HilbertSpaceBasics.FormCompletion (formOrZero q) (formOrZero_pos q)

def classVec (q : V → V → ℂ) : V →ₗ[ℂ] FormHilbertSpace q :=
  HilbertSpaceBasics.completionClass (formOrZero q) (formOrZero_pos q)

theorem denseRange_classVec (q : V → V → ℂ) : DenseRange (classVec q) :=
  UniformSpace.Completion.denseRange_coe (α := HilbertSpaceBasics.FormSpace (formOrZero q) (formOrZero_pos q))

variable {q : V → V → ℂ}

theorem inner_classVec (hq : IsPosSemidef q) (x y : V) : ⟪classVec q x, classVec q y⟫_ℂ = q x y := by
  calc
    _ = formOrZero q x y := UniformSpace.Completion.inner_coe (𝕜 := ℂ)
      (E := HilbertSpaceBasics.FormSpace (formOrZero q) (formOrZero_pos q)) x y
    _ = _ := by rw [formOrZero, if_pos hq]

theorem norm_classVec (hq : IsPosSemidef q) (x : V) : ‖classVec q x‖ = formSeminorm q x := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_classVec hq, RCLike.re_to_complex]; rfl
end YangMills.Construction.FormCompletion
