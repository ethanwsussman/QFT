import YangMills.Foundations.LinearAlgebra.BilinFormSymmetricPart
import YangMills.Gibbs.Towers.TheFunctionalInTheBackgroundGauge
namespace YangMills.Construction.LinearConstraint
section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
noncomputable abbrev absDetOfMap (A : E →ₗ[ℝ] F) : ℝ := A.normDet
theorem absDetOfMap_pos_of_injective (A : E →ₗ[ℝ] F) (h : Function.Injective A) : 0 < absDetOfMap A := by
  have hn : A.normDet ≠ 0 := (A.normDet_ne_zero_tfae.out 5 1).mp h
  exact lt_of_le_of_ne A.normDet_nonneg hn.symm
theorem absDetOfMap_eq_abs_det_isometry_comp (e : F ≃ₗᵢ[ℝ] E) (A : E →ₗ[ℝ] F) :
    absDetOfMap A = |LinearMap.det (e.toLinearEquiv.toLinearMap ∘ₗ A)| := by
  rw [absDetOfMap, ← LinearMap.normDet_eq_abs_det,
    LinearMap.normDet_comp_of_finrank_eq A _ e.toLinearEquiv.finrank_eq.symm]
  change A.normDet = e.toLinearIsometry.toLinearMap.normDet * A.normDet
  rw [e.toLinearIsometry.normDet_eq_one, one_mul]
noncomputable def normSqForm {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (l : X →ₗ[ℝ] Y) : QuadraticForm ℝ X :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ Y).compl₁₂ l l)
end
noncomputable section
def borderedBlockOperator {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (m : E →ₗ[ℝ] E)
    (s : F →ₗ[ℝ] E) (t : E →ₗ[ℝ] F) : (E × F) →ₗ[ℝ] E × F := (m.coprod s).prod (t ∘ₗ LinearMap.fst ℝ E F)
def kerMapOfCompEq {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {Q Q' : E →ₗ[ℝ] F}
    (τ : E →ₗ[ℝ] E) (hτ : Q ∘ₗ τ = Q') : LinearMap.ker Q' →ₗ[ℝ] LinearMap.ker Q := τ.restrict fun v hv =>
    LinearMap.mem_ker.mpr ((LinearMap.congr_fun hτ v : Q (τ v) = Q' v).trans (LinearMap.mem_ker.mp hv))
end
end YangMills.Construction.LinearConstraint
namespace YangMills.Construction.GaussianConstraint
noncomputable section
variable {K F : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem symmetricExtension (N : Submodule ℝ K) (S : QuadraticForm ℝ N) :
    ∃ X : K →ₗ[ℝ] K, X.IsSymmetric ∧ ∀ B : N, inner ℝ (B : K) (X B) = S B := by
  letI : CompleteSpace N := FiniteDimensional.complete ℝ N
  let q := S.comp N.orthogonalProjectionOnto.toLinearMap
  obtain ⟨X, hX, hd⟩ := SymmetricOperator.exists_isSymmetric_inner_eq_quadratic K q
  refine ⟨X, hX, fun B => ?_⟩; simpa [q, QuadraticMap.comp_apply] using hd (B : K)
/-- Constrained determinant weight. The common Gaussian volume cancels between backgrounds. -/
def saddleWeight (Q : K →ₗ[ℝ] F) (S : QuadraticForm ℝ (LinearMap.ker Q)) : ℝ :=
  |LinearMap.det (saddlePointOperator (Classical.choose (symmetricExtension _ S)) Q)| ^ (-(1 / 2) : ℝ)
def saddleWeightOfCores {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    (c : InnerProductSpace.Core ℝ V) (c' : InnerProductSpace.Core ℝ V') (M : V →ₗ[ℝ] V')
    (T : QuadraticForm ℝ (LinearMap.ker M)) : ℝ :=
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c.toCore
  letI := c'.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c'.toCore
  saddleWeight M T
end
end YangMills.Construction.GaussianConstraint
namespace YangMills.Construction.LinearConstraint.GaugeChangeProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module MeasureTheory
section Determinants
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
theorem det_id_add_comp_comm {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) :
    LinearMap.det (LinearMap.id + A ∘ₗ B) = LinearMap.det (LinearMap.id + B ∘ₗ A) := by
  classical
  let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bV bW bV, LinearMap.toMatrix_comp bW bV bW]
  exact Matrix.det_one_add_mul_comm _ _
theorem det_adjoint_eq (f : V →ₗ[ℝ] V) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := stdOrthonormalBasis ℝ V
  rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint f), LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
theorem nonempty_linearIsometryEquiv_of_finrank_eq (h : finrank ℝ V = finrank ℝ W) : Nonempty (V ≃ₗᵢ[ℝ] W) :=
  ⟨(stdOrthonormalBasis ℝ V).equiv ((stdOrthonormalBasis ℝ W).reindex (finCongr h.symm)) (Equiv.refl _)⟩

section Border
variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem det_shear {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] V) (B : V →ₗ[ℝ] W)
    (h : ∀ x, B (A x) = 0) : LinearMap.det (LinearMap.id + A ∘ₗ B) = 1 := by
  rw [det_id_add_comp_comm, show B ∘ₗ A = 0 from LinearMap.ext h, add_zero, LinearMap.det_id]

/-- Clear the border by two row additions and one column addition. -/
theorem border_det (m : G →ₗ[ℝ] G) (t : F →ₗ[ℝ] G) (a s : G →ₗ[ℝ] F) (j : F →ₗ[ℝ] G) (h : ∀ z, s (t z) = z) :
    |LinearMap.det (borderedBlockOperator m t a)| =
      |LinearMap.det ((LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ (LinearMap.id - j ∘ₗ a) + t ∘ₗ a)| := by
  let upper (f : F →ₗ[ℝ] G) := LinearMap.id + LinearMap.inl ℝ G F ∘ₗ (f ∘ₗ LinearMap.snd ℝ G F)
  let lower (f : G →ₗ[ℝ] F) := LinearMap.id + LinearMap.inr ℝ G F ∘ₗ (f ∘ₗ LinearMap.fst ℝ G F)
  have hu (f) : LinearMap.det (upper f) = 1 := det_shear _ _ fun z => map_zero f
  have hd (f) : LinearMap.det (lower f) = 1 := det_shear _ _ fun z => map_zero f
  let K := (LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ (LinearMap.id - j ∘ₗ a) + t ∘ₗ a
  have he : lower (-s) ∘ₗ upper (t - (LinearMap.id - t ∘ₗ s) ∘ₗ m ∘ₗ j) ∘ₗ
      borderedBlockOperator m t a ∘ₗ lower (-(s ∘ₗ m)) = upper (-t) ∘ₗ (K.prodMap (-LinearMap.id : F →ₗ[ℝ] F)) := by
    refine LinearMap.ext fun ⟨x,y⟩ => Prod.ext ?_ ?_ <;>
      simp [K, upper,lower,borderedBlockOperator,h] <;> abel
  have e := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, hd, hu, hd, LinearMap.det_comp,
    hu, LinearMap.det_prodMap, ← neg_one_smul ℝ (LinearMap.id : F →ₗ[ℝ] F), LinearMap.det_smul, LinearMap.det_id] at e
  simpa [abs_mul, abs_pow] using congrArg abs e
end Border
end Determinants

-- Saddle
variable {A C : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
/-- Project to the constraint along a section. Clearing the multiplier
coordinates turns the saddle determinant into a determinant on the original space. -/
theorem saddle_det (X : A →ₗ[ℝ] A) (Q : A →ₗ[ℝ] C) (j : C →ₗ[ℝ] A) (hj : Q ∘ₗ j = LinearMap.id) :
    |LinearMap.det (GaussianConstraint.saddlePointOperator X Q)| =
      |LinearMap.det ((LinearMap.id - j ∘ₗ Q).adjoint ∘ₗ X ∘ₗ (LinearMap.id - j ∘ₗ Q) + Q.adjoint ∘ₗ Q)| := by
  have ht : j.adjoint ∘ₗ Q.adjoint = LinearMap.id := by rw [← LinearMap.adjoint_comp,hj,LinearMap.adjoint_id]
  rw [show GaussianConstraint.saddlePointOperator X Q = borderedBlockOperator X Q.adjoint Q from rfl,
    border_det _ _ _ j.adjoint j (fun z => LinearMap.congr_fun ht z),map_sub,LinearMap.adjoint_id,
    LinearMap.adjoint_comp]

theorem det_saddlePointOperator_conj (X τ : A →ₗ[ℝ] A) (Q : A →ₗ[ℝ] C) :
    LinearMap.det (GaussianConstraint.saddlePointOperator (LinearMap.adjoint τ ∘ₗ X ∘ₗ τ) (Q ∘ₗ τ)) =
      LinearMap.det τ ^ 2 * LinearMap.det (GaussianConstraint.saddlePointOperator X Q) := by
  have h : GaussianConstraint.saddlePointOperator (LinearMap.adjoint τ ∘ₗ X ∘ₗ τ) (Q ∘ₗ τ) =
      ((LinearMap.adjoint τ).prodMap (LinearMap.id : C →ₗ[ℝ] C)) ∘ₗ GaussianConstraint.saddlePointOperator X Q ∘ₗ
        (τ.prodMap (LinearMap.id : C →ₗ[ℝ] C)) := LinearMap.ext fun x => by
    obtain ⟨e, f⟩ := x; simp [GaussianConstraint.saddlePointOperator, LinearMap.adjoint_comp]
  rw [h, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap,
    det_adjoint_eq, LinearMap.det_id]
  ring

/-- Change coordinates and select the desired symmetric extension in one step.
Only its quadratic form on the transformed constraint enters the determinant. -/
theorem saddleWeight_precomp (Q Q' : A →ₗ[ℝ] C) (τ : A →ₗ[ℝ] A) (hτ : LinearMap.det τ ≠ 0) (h : Q ∘ₗ τ = Q')
    (hQ' : Function.Surjective Q') (S : QuadraticForm ℝ (LinearMap.ker Q)) (X : A →ₗ[ℝ] A) (hXs : X.IsSymmetric)
    (hX : ∀ v : LinearMap.ker Q', inner ℝ (v : A) (X v) = S.comp (kerMapOfCompEq τ h) v) :
    GaussianConstraint.saddleWeight Q S =
      |LinearMap.det τ| * |LinearMap.det (GaussianConstraint.saddlePointOperator X Q')| ^ (-(1/2) : ℝ) := by
  obtain ⟨j, hj⟩ := Q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hQ')
  let P := LinearMap.id - j ∘ₗ Q'
  have hp (x) : P x ∈ LinearMap.ker Q' := by
    have he (z) : Q' (j z) = z := LinearMap.congr_fun hj z; simp [LinearMap.mem_ker,P,he]
  let Y := Classical.choose (GaussianConstraint.symmetricExtension (LinearMap.ker Q) S)
  obtain ⟨hYs,hY⟩ := Classical.choose_spec (GaussianConstraint.symmetricExtension (LinearMap.ker Q) S)
  have he : P.adjoint ∘ₗ X ∘ₗ P = P.adjoint ∘ₗ (τ.adjoint ∘ₗ Y ∘ₗ τ) ∘ₗ P := by
    refine SymmetricOperator.symmetric_eq_of_diagonal_eq A _ _
      (hXs.adjoint_conj P) ((hYs.adjoint_conj τ).adjoint_conj P) (fun x => ?_)
    simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact (hX ⟨_,hp x⟩).trans (hY (kerMapOfCompEq τ h ⟨_,hp x⟩)).symm
  rw [saddle_det X Q' j hj,he,← saddle_det _ Q' j hj,← h,det_saddlePointOperator_conj,
    abs_mul,abs_of_nonneg (sq_nonneg (LinearMap.det τ)),Real.mul_rpow (sq_nonneg _) (abs_nonneg _)]
  have h2 : (LinearMap.det τ ^ 2) ^ (-(1 / 2) : ℝ) = |LinearMap.det τ|⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hτ), one_mul, GaussianConstraint.saddleWeight]
end YangMills.Construction.LinearConstraint.GaugeChangeProof

namespace YangMills.Construction.LinearConstraint.BorderedDeterminant
open Module
open scoped InnerProductSpace
open GaugeChangeProof
variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The two maps have equal Gram forms after scaling the normal directions. -/
private theorem gram_det (r : G →ₗ[ℝ] F) (b : ℝ) (hb : 0 < b) (hr : r ∘ₗ r.adjoint = LinearMap.id) (J K : G →ₗ[ℝ] G)
    (h : ∀ x y, ⟪K x, K y⟫_ℝ = ⟪J x, J y⟫_ℝ + (b-1) * ⟪r (J x), r (J y)⟫_ℝ) :
    |LinearMap.det K| = Real.sqrt (b ^ finrank ℝ F) * |LinearMap.det J| := by
  let E := LinearMap.id + r.adjoint ∘ₗ ((b-1) • r)
  have he : LinearMap.det E = b ^ finrank ℝ F := by
    have hn : LinearMap.id + ((b-1) • r) ∘ₗ r.adjoint = b • LinearMap.id := by
      rw [LinearMap.smul_comp, hr, sub_smul, one_smul, add_comm, sub_add_cancel]
    unfold E; rw [det_id_add_comp_comm, hn, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hG : K.adjoint ∘ₗ K = J.adjoint ∘ₗ E ∘ₗ J := LinearMap.ext fun x => ext_inner_right ℝ fun y => by
    simp only [E,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
      LinearMap.adjoint_inner_left, inner_add_left,real_inner_smul_left,h]
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity),sq_abs,sq_abs]
  have heq := congrArg LinearMap.det hG
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp,det_adjoint_eq,det_adjoint_eq,he] at heq
  linear_combination heq

variable {A Y : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/- Choose the gauge correction so that the old slice equals an isometric copy
of the residual. Sylvester's identity then reads its Jacobian on the gauge space. -/
private theorem match_slice (D : G →ₗ[ℝ] A) (r r₂ : G →ₗ[ℝ] F) (n : A →ₗ[ℝ] F)
    (p : A →ₗ[ℝ] G) (l : A →ₗ[ℝ] Y) {b : ℝ} (hb : 0 < b)
    (hr : r ∘ₗ r.adjoint = LinearMap.id) (hr₂ : r₂ ∘ₗ r₂.adjoint = b • LinearMap.id)
    (hl : Function.Bijective (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype)) :
    ∃ U : A →ₗ[ℝ] G, (∀ x, r (U x) = n x) ∧ (∀ x, ‖l (x + D (U x))‖ = ‖p x - b⁻¹ • r₂.adjoint (r₂ (p x))‖) ∧
      |LinearMap.det (borderedBlockOperator (p ∘ₗ D) r₂.adjoint (r + n ∘ₗ D))| = Real.sqrt (b ^ finrank ℝ F) *
          (absDetOfMap (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype) * |LinearMap.det (LinearMap.id + D ∘ₗ U)|) := by
  have hr' (y) : r (r.adjoint y) = y := LinearMap.congr_fun hr y
  have hr₂' (y) : r₂ (r₂.adjoint y) = b • y := LinearMap.congr_fun hr₂ y
  let s := b⁻¹ • r₂
  have hs (y) : s (r₂.adjoint y) = y := by simp [s,hr₂',smul_smul,hb.ne']
  have hfr : finrank ℝ (LinearMap.ker r) = finrank ℝ (LinearMap.ker r₂) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker r
    have h2 := LinearMap.finrank_range_add_finrank_ker r₂
    have hsur : Function.Surjective r₂ := fun y =>
      ⟨b⁻¹ • r₂.adjoint y, by rw [map_smul]; exact hs y⟩
    rw [LinearMap.range_eq_top.2 (show Function.Surjective r from fun y => ⟨_,hr' y⟩),finrank_top] at h1
    rw [LinearMap.range_eq_top.2 hsur,finrank_top] at h2; omega
  let ι := (LinearMap.ker r).subtype
  let L := LinearEquiv.ofBijective (l ∘ₗ D ∘ₗ ι) hl
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_of_finrank_eq L.finrank_eq.symm
  obtain ⟨f⟩ := nonempty_linearIsometryEquiv_of_finrank_eq (hfr.symm.trans L.finrank_eq)
  let P := (p - r₂.adjoint ∘ₗ s ∘ₗ p).codRestrict (LinearMap.ker r₂) (fun x => by
    simp [s,LinearMap.mem_ker,hr₂',smul_smul,hb.ne'])
  let k := f.toLinearMap ∘ₗ P
  let w := L.symm.toLinearMap ∘ₗ (k - l ∘ₗ (LinearMap.id + D ∘ₗ r.adjoint ∘ₗ n))
  let U := r.adjoint ∘ₗ n + ι ∘ₗ w
  have hrU (x) : r (U x) = n x := by
    rw [show U x = r.adjoint (n x) + ι (w x) from rfl,map_add, hr', show r (ι (w x)) = 0 from (w x).2, add_zero]
  have hlU (x) : l (x + D (U x)) = k x := by
    have hw : l (D (ι (w x))) = k x - l (x + D (r.adjoint (n x))) := L.apply_symm_apply _
    rw [show U x = r.adjoint (n x) + ι (w x) from rfl,map_add D,← add_assoc,map_add,hw]; abel
  refine ⟨U, hrU, fun x => ?_, ?_⟩
  · rw [hlU]; change ‖f (P x)‖ = _
    rw [f.norm_map, Submodule.coe_norm]; simp [P,s]
  let π := (LinearMap.id - r.adjoint ∘ₗ r).codRestrict (LinearMap.ker r) (fun x => by simp [LinearMap.mem_ker,hr'])
  let B := LinearMap.id + ι ∘ₗ (e.toLinearMap ∘ₗ l ∘ₗ D - π)
  have hB : |LinearMap.det B| = absDetOfMap (l ∘ₗ D ∘ₗ ι) := by
    have hπ (x : LinearMap.ker r) : π (ι x) = x := Subtype.ext (by
      change (x : G) - r.adjoint (r x) = x
      rw [LinearMap.mem_ker.mp x.2,map_zero,sub_zero])
    unfold B; rw [det_id_add_comp_comm, absDetOfMap_eq_abs_det_isometry_comp e]
    congr 2; refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,hπ]; abel
  let J := B ∘ₗ (LinearMap.id + U ∘ₗ D); let a := r + n ∘ₗ D
  have hJ (x) : J x = r.adjoint (a x) + ι (e (k (D x))) := by
    have hv (y) : B y = r.adjoint (r y) + ι (e (l (D y))) := by
      change y + ι (e (l (D y)) - π y) = _
      rw [map_sub, show ι (π y) = y - r.adjoint (r y) from rfl]; abel
    change B (x + U (D x)) = _; rw [hv,map_add,hrU,map_add D,hlU]; rfl
  let K := (p ∘ₗ D) - r₂.adjoint ∘ₗ s ∘ₗ p ∘ₗ D + r₂.adjoint ∘ₗ a
  have hK (x) : K x = (P (D x) : G) + r₂.adjoint (a x) := rfl; rw [border_det _ _ _ _ 0 hs]
  simp only [LinearMap.zero_comp, sub_zero, LinearMap.comp_id, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]
  change |LinearMap.det K| = _
  suffices h : |LinearMap.det K| = Real.sqrt (b ^ finrank ℝ F) * |LinearMap.det J| by
    rwa [show LinearMap.det J = _ from LinearMap.det_comp B (LinearMap.id + U ∘ₗ D),abs_mul,hB,
      det_id_add_comp_comm] at h
  apply gram_det r b hb hr; intro x y
  have h₁ (z) : r (ι (e (k (D z)))) = 0 := (e _).2; have h₂ (z) : r₂ (P (D z)) = 0 := (P _).2
  have h₃ : ⟪ι (e (k (D x))), ι (e (k (D y)))⟫_ℝ = ⟪(P (D x) : G), (P (D y) : G)⟫_ℝ :=
    (e.inner_map_map _ _).trans (f.inner_map_map _ _)
  simp only [hK,hJ,map_add,inner_add_left,inner_add_right,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right,hr',hr₂',h₁,h₂,h₃,inner_zero_left,inner_zero_right,
    real_inner_smul_left,real_inner_smul_right,add_zero]
  ring

theorem gaussianNumberViaBorderedDeterminant_holds {C : Type}
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    (D : G →ₗ[ℝ] A) (Dc : F →ₗ[ℝ] C) (Q : A →ₗ[ℝ] C) (r r₂ : G →ₗ[ℝ] F) (n : A →ₗ[ℝ] F)
    (p : A →ₗ[ℝ] G) (b : ℝ) (T : QuadraticForm ℝ (LinearMap.ker Q)) (X : A →ₗ[ℝ] A) (l : A →ₗ[ℝ] Y)
    (hQ : Function.Surjective Q) (hrr : r ∘ₗ LinearMap.adjoint r = LinearMap.id) (hQD : Q ∘ₗ D = Dc ∘ₗ r)
    (hb : 0 < b) (hr₂ : r₂ ∘ₗ LinearMap.adjoint r₂ = b • LinearMap.id)
    (hghost : LinearMap.det (borderedBlockOperator (p ∘ₗ D) (LinearMap.adjoint r₂) (r + n ∘ₗ D)) ≠ 0)
    (hXs : X.IsSymmetric) (hXf : (∀ (ξ : A) (g : G), r g = n ξ → ∀ h : ξ + D g ∈ LinearMap.ker Q,
        inner ℝ ξ (X ξ) = T ⟨_, h⟩ + ‖p ξ - b⁻¹ • LinearMap.adjoint r₂ (r₂ (p ξ))‖ ^ 2))
    (hl : Function.Bijective (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype)) :
    GaussianConstraint.saddleWeight Q (T + (normSqForm l).comp (LinearMap.ker Q).subtype) *
          absDetOfMap (l ∘ₗ D ∘ₗ (LinearMap.ker r).subtype) =
        (Real.sqrt (b ^ Module.finrank ℝ F))⁻¹ *
          |LinearMap.det (GaussianConstraint.saddlePointOperator X (Q + Dc ∘ₗ n))| ^ (-(1 / 2) : ℝ) *
          |LinearMap.det (borderedBlockOperator (p ∘ₗ D) (LinearMap.adjoint r₂) (r + n ∘ₗ D))| := by
  obtain ⟨U,hu,hlu,hd⟩ := match_slice D r r₂ n p l hb hrr hr₂ hl
  let τ := LinearMap.id + D ∘ₗ U
  have hdτ : LinearMap.det τ ≠ 0 := fun he => by
    have := abs_ne_zero.mpr hghost; exact this (by rw [hd, he, abs_zero,mul_zero,mul_zero])
  have hτ := (Module.End.isUnit_iff τ).mp ((LinearMap.isUnit_iff_isUnit_det τ).mpr (isUnit_iff_ne_zero.mpr hdτ))
  let Q' := Q + Dc ∘ₗ n
  have hqd (g) : Q (D g) = Dc (r g) := LinearMap.congr_fun hQD g
  have h : Q ∘ₗ τ = Q' := LinearMap.ext fun x => by simp [τ,Q',hqd,hu]
  have hQ' : Function.Surjective Q' := by rw [← h,LinearMap.coe_comp]; exact hQ.comp hτ.2
  let S := T + (normSqForm l).comp (LinearMap.ker Q).subtype
  let e := kerMapOfCompEq τ h
  have hform (x : LinearMap.ker Q') : inner ℝ (x : A) (X x) = (S.comp e) x := by
    have hx : (x : A) + D (U x) ∈ LinearMap.ker Q := (e x).property; rw [hXf _ (U x) (hu x) hx]
    change T (e x) + _ = T (e x) + inner ℝ (l ((x : A) + D (U x))) (l ((x : A) + D (U x)))
    rw [real_inner_self_eq_norm_sq, hlu]
  have hpow : Real.sqrt (b ^ finrank ℝ F) ≠ 0 := (Real.sqrt_pos.2 (pow_pos hb _)).ne'
  rw [saddleWeight_precomp Q Q' τ hdτ h hQ' S X hXs hform,hd]; unfold τ Q'; field_simp [hpow]
end YangMills.Construction.LinearConstraint.BorderedDeterminant

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace YangMills.Construction.LinearConstraint
namespace LevelwiseDeterminant

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem det_unitriangular {α : Type} [LinearOrder α] (lev : Ω → α) (N : Matrix Ω Ω ℝ)
    (h : ∀ e e', lev e ≤ lev e' → N e e' = (1 : Matrix Ω Ω ℝ) e e') : N.det = 1 := by
  let b := fun e => OrderDual.toDual (lev e)
  have hb : N.BlockTriangular b := by
    intro i j hij; have hlt : lev i < lev j := hij
    exact (h i j hlt.le).trans (Matrix.one_apply_ne (fun he => hlt.ne (congrArg lev he)))
  rw [hb.det]; refine Finset.prod_eq_one fun a _ => ?_
  suffices e : N.toSquareBlock b a = 1 by rw [e,Matrix.det_one]
  ext i j; have h₁ := h i j (le_of_eq (OrderDual.toDual.injective (i.2.trans j.2.symm)))
  simp [Matrix.toSquareBlock,Matrix.toSquareBlockProp,h₁,Matrix.one_apply,Subtype.ext_iff]

end LevelwiseDeterminant
open Module MeasureTheory GaugeChangeProof LevelwiseDeterminant in
/-- Triangular changes of variables on constrained levels preserve volume.
Only symmetry is needed here. Positivity enters later when taking logarithms. -/
theorem gaussianNumberByLevels : ∀ (E C : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C] (Ω : Type) [Fintype Ω] [DecidableEq Ω]
    (p : E →ₗ[ℝ] EuclideanSpace ℝ Ω) (q : E →ₗ[ℝ] C) (s : EuclideanSpace ℝ Ω →ₗ[ℝ] E)
    (j : C →ₗ[ℝ] E) (M : E →ₗ[ℝ] C) (T : QuadraticForm ℝ (LinearMap.ker M)) (B A G : Matrix Ω Ω ℝ),
    (∀ ξ ξ' : E, inner ℝ ξ ξ' = inner ℝ (p ξ) (p ξ') + inner ℝ (q ξ) (q ξ')) →
    p ∘ₗ s = LinearMap.id → q ∘ₗ s = 0 → p ∘ₗ j = 0 → q ∘ₗ j = LinearMap.id → M ∘ₗ j = LinearMap.id →
    B.det = 1 → A.det ≠ 0 → G.IsHermitian → (∀ (ξ : LinearMap.ker M) (u : Ω → ℝ),
      Matrix.mulVec B (WithLp.ofLp (p (ξ : E))) = Matrix.mulVec A u → T ξ = dotProduct u (Matrix.mulVec G u)) →
    GaussianConstraint.saddleWeight M T = |G.det| ^ (-(1 / 2) : ℝ) * |A.det| := by
  intro E C _ _ _ _ _ _ Ω _ _ p q s j M T B A G hin hps hqs hpj hqj hMj hB hA hG hT
  let D := B⁻¹ * A; have hDdet : D.det = A.det := by simp [D,Matrix.det_mul,Matrix.det_nonsing_inv,hB]
  have hD : B * D = A := Matrix.mul_nonsing_inv_cancel_left B A (by simp [hB])
  have hps' (e) : p (s e) = e := LinearMap.congr_fun hps e
  have hqs' (e) : q (s e) = 0 := LinearMap.congr_fun hqs e
  have hpj' (c) : p (j c) = 0 := LinearMap.congr_fun hpj c
  have hqj' (c) : q (j c) = c := LinearMap.congr_fun hqj c
  have hMj' (c) : M (j c) = c := LinearMap.congr_fun hMj c
  have hdec (ξ) : ξ = s (p ξ) + j (q ξ) := by
    have h0 : inner ℝ (ξ - (s (p ξ) + j (q ξ))) (ξ - (s (p ξ) + j (q ξ))) = (0 : ℝ) := by
      rw [hin]; simp [hps', hqs', hpj', hqj']
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hadjp : LinearMap.adjoint p = s := LinearMap.ext fun e => ext_inner_right ℝ fun ξ => by
    rw [LinearMap.adjoint_inner_left, real_inner_comm (p ξ), real_inner_comm ξ, hin]; simp [hps', hqs']
  -- On the constrained coordinates the lift acts by D, with the same determinant as A.
  let S := (s - j ∘ₗ M ∘ₗ s) ∘ₗ D.toEuclideanLin; let W := LinearMap.id + (S - s) ∘ₗ p
  have hpS : p ∘ₗ S = D.toEuclideanLin := by
    refine LinearMap.ext fun u => ?_; simp [S,hps',hpj']
  have hd : LinearMap.det W = A.det := by
    unfold W
    rw [det_id_add_comp_comm,LinearMap.comp_sub,hps,add_comm,sub_add_cancel, hpS,LinearMap.det_toLpLin,hDdet]
  have hpW (x) : p (W x) = D.toEuclideanLin (p x) := by
    change p (x + (S (p x) - s (p x))) = _
    rw [map_add,map_sub,hps',add_sub_cancel]; exact LinearMap.congr_fun hpS (p x)
  have hmw : M ∘ₗ W = q := LinearMap.ext fun x => by
    have he : M x = M (s (p x)) + q x := by rw [← hMj' (q x),← map_add]; exact congrArg M (hdec x)
    simp only [W,S,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.add_apply,LinearMap.sub_apply,
      map_add,map_sub,he,hMj']
    abel
  let X := p.adjoint ∘ₗ G.toEuclideanLin ∘ₗ p
  have hs : X.IsSymmetric := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).adjoint_conj p
  have hx (x : LinearMap.ker q) : inner ℝ (x : E) (X x) = T.comp (kerMapOfCompEq W hmw) x := by
    rw [QuadraticMap.comp_apply,hT _ (WithLp.ofLp (p x))]
    · simp [X,LinearMap.adjoint_inner_right,EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.ofLp_toLpLin,dotProduct_comm]
    · change Matrix.mulVec B (WithLp.ofLp (p (W x))) = _
      rw [hpW,Matrix.ofLp_toLpLin,Matrix.mulVec_mulVec,hD]
  have hq : Function.Surjective q := fun c => ⟨j c,hqj' c⟩
  have he : (LinearMap.id - j ∘ₗ q).adjoint ∘ₗ X ∘ₗ (LinearMap.id - j ∘ₗ q) + q.adjoint ∘ₗ q =
      LinearMap.id + p.adjoint ∘ₗ ((G.toEuclideanLin - LinearMap.id) ∘ₗ p) := by
    refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    simp only [X,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.sub_apply,
      inner_add_left,LinearMap.adjoint_inner_left,map_sub,hpj',sub_zero,inner_sub_left,
      map_zero,inner_zero_left,inner_zero_right]
    rw [hin x y]; ring
  have hg : LinearMap.det (LinearMap.id + ((G.toEuclideanLin - LinearMap.id) ∘ₗ p) ∘ₗ p.adjoint) = G.det := by
    rw [LinearMap.comp_assoc,hadjp,hps,LinearMap.comp_id,add_comm,sub_add_cancel,LinearMap.det_toLpLin]
  rw [saddleWeight_precomp M q W (by rwa [hd]) hmw hq T X hs hx,
    saddle_det _ _ _ hqj,he,det_id_add_comp_comm p.adjoint,hg,hd,mul_comm]
end YangMills.Construction.LinearConstraint
