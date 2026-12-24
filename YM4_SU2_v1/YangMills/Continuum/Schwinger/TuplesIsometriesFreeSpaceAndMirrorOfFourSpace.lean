import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Reflection.HalfSpacesAndSeparatedTuples
import YangMills.Continuum.Tests.SeparatedTupleFunctionals
open YangMills.Construction.ReflectionPositivity.AxisMirror YangMills.Construction.TorusMetric
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.AxisMirror.Ambient
/-- A connected family is evaluated on lists. Its linearity is expressed on
the same separated test tuples used for the cumulants. -/
structure ConnectedFamily where
  fn : (n : ℕ) → 2 ≤ n → separatedN n → ℝ
  fn_multilinear : ∀ n (hn : 2 ≤ n), TestSpaces.IsMultilinearOnSep
    (fun X : TestSpaces.SepTupleOfCard n => evalOrZero (fn n hn) (List.ofFn X.1))
namespace ConnectedFamily
variable (S : ConnectedFamily)
def evalAt (n : ℕ) (ys : FnList) : ℝ := open Classical in if h : 2 ≤ n then evalOrZero (S.fn n h) ys else 0
theorem evalAt_of_mem {n : ℕ} (h : 2 ≤ n) {ys : FnList} (hys : ys ∈ separatedN n) :
    S.evalAt n ys = S.fn n h ⟨ys, hys⟩ := by simp [evalAt, h, evalOrZero, hys]
def centeredFunctional (xs : separatedAll) : ℝ := ∑ π ∈ SetPartition.nonSingletonPartitions xs.1.length,
    ∏ J ∈ π.parts, S.evalAt J.card (subList xs.1 J)
end ConnectedFamily
end YangMills.Construction.ReflectionPositivity.AxisMirror.Ambient
namespace YangMills.Construction.EuclideanFunctionals
abbrev R4 : Type := Fin 4 → ℝ
structure SharpScale where
  M : ℝ
  one_le : 1 ≤ M
def SharpScale.sharpNorm {E : Type*} [NormedAddCommGroup E] (c : SharpScale) (f : R4 → E) : ℝ :=
  TestFunctions.sharpNormR4 c.M f
abbrev FnList := Ambient.FnList
abbrev sepN := Ambient.separatedN
abbrev sepAll := Ambient.separatedAll
abbrev sepIn := Ambient.separatedWithin
abbrev C1c (𝕜 : Type*) [RCLike 𝕜] : Set (R4 → 𝕜) := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f}
abbrev supp {𝕜 : Type*} [RCLike 𝕜] (f : R4 → 𝕜) : Set R4 := tsupport f
abbrev listAppend (X Y : FnList) : FnList := X ++ Y
theorem isSeparatedList_of_mem_sepAll {X : FnList} (hX : X ∈ sepAll) : Ambient.IsSeparatedList X := hX
abbrev FreeSep : Type := sepAll →₀ ℂ
def toFree (X : FnList) : FreeSep := open Classical in if h : X ∈ sepAll then Finsupp.single ⟨X, h⟩ 1 else 0
theorem toFree_of_mem {X : FnList} (h : X ∈ sepAll) : toFree X = Finsupp.single ⟨X, h⟩ 1 := by simp [toFree, h]
def freeBasis : Module.Basis sepAll ℂ FreeSep := Finsupp.basisSingleOne
theorem freeBasis_apply (X : sepAll) : freeBasis X = toFree X.1 :=
  Eq.trans (congrFun Finsupp.coe_basisSingleOne X) (toFree_of_mem X.2).symm
theorem sum_toFree (F : FreeSep) : (∑ X ∈ F.support, F X • toFree X.1) = F := by
  conv_rhs => rw [← Finsupp.sum_single F]
  refine Finset.sum_congr rfl fun X _ => ?_; rw [toFree_of_mem X.2, Finsupp.smul_single_one]
def freeConj (F : FreeSep) : FreeSep := F.mapRange (starRingEnd ℂ) (map_zero _)
def liftLin {V : Type*} [AddCommMonoid V] [Module ℂ V] (φ : sepAll → V) : FreeSep →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ φ
theorem liftLin_toFree {V : Type*} [AddCommMonoid V] [Module ℂ V] (φ : sepAll → V)
    (X : sepAll) : liftLin φ (toFree X.1) = φ X := (toFree_of_mem X.2).symm ▸ (by simp [liftLin])
def liftReal (φ : sepAll → ℝ) : FreeSep →ₗ[ℂ] ℂ := liftLin fun X => (φ X : ℂ)
def freeMul : FreeSep →ₗ[ℂ] FreeSep →ₗ[ℂ] FreeSep := liftLin fun X => liftLin fun Y => toFree (listAppend X.1 Y.1)
theorem freeMul_apply (F F' : FreeSep) :
    freeMul F F' = F.sum fun X z => F'.sum fun Y z' => (z * z') • toFree (listAppend X.1 Y.1) := by
  simp only [freeMul, liftLin, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, mul_smul]
structure EuclidMotion where
  lin : R4 →ₗ[ℝ] R4
  offset : R4
  lin_norm : ∀ x, euclidNormVec (lin x) = euclidNormVec x
namespace EuclidMotion
instance : CoeFun EuclidMotion fun _ => R4 → R4 := ⟨fun r x => r.lin x + r.offset⟩
theorem apply_def (r : EuclidMotion) (x : R4) : r x = r.lin x + r.offset := rfl
theorem ext_of_apply {r r' : EuclidMotion} (h : ∀ x, r x = r' x) : r = r' := by
  have hs : r.offset = r'.offset := by simpa [apply_def] using h 0
  have hl : r.lin = r'.lin := LinearMap.ext fun x => by
    have := h x; rw [apply_def, apply_def, hs] at this; exact add_right_cancel this
  cases r
  cases r'
  simp_all
theorem lin_injective (r : EuclidMotion) : Function.Injective r.lin := fun {x y} hxy => by
  have h := r.lin_norm (x - y); rw [map_sub, hxy, sub_self] at h
  have hn : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 4))‖ = 0 := by
    simpa [euclidNormVec, EuclideanSpace.norm_eq] using h.symm
  exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hn))
def linEquiv (r : EuclidMotion) : R4 ≃ₗ[ℝ] R4 := LinearEquiv.ofInjectiveEndo r.lin r.lin_injective
instance : Mul EuclidMotion where
  mul r r' := ⟨r.lin ∘ₗ r'.lin, r.lin r'.offset + r.offset, fun x => by
    simp [r.lin_norm, r'.lin_norm]⟩
instance : One EuclidMotion := ⟨⟨LinearMap.id, 0, fun _ => rfl⟩⟩
instance : Inv EuclidMotion where
  inv r := ⟨r.linEquiv.symm.toLinearMap, -r.linEquiv.symm r.offset, fun x => by
    have h := r.lin_norm (r.linEquiv.symm x)
    have hr : r.lin (r.linEquiv.symm x) = x := r.linEquiv.apply_symm_apply x; rw [hr] at h
    exact h.symm⟩
theorem mul_apply (r r' : EuclidMotion) (x : R4) : (r * r') x = r (r' x) := by
  change r.lin (r'.lin x) + (r.lin r'.offset + r.offset) = r.lin (r'.lin x + r'.offset) + r.offset
  rw [map_add, add_assoc]
theorem one_apply (x : R4) : (1 : EuclidMotion) x = x := add_zero x
theorem inv_apply_apply (r : EuclidMotion) (x : R4) : r⁻¹ (r x) = x := by
  change r.linEquiv.symm (r.lin x + r.offset) + -r.linEquiv.symm r.offset = x
  simpa only [map_add, add_neg_cancel_right] using! r.linEquiv.symm_apply_apply x
instance : Group EuclidMotion := Group.ofLeftAxioms
    (fun a b c => ext_of_apply fun x => by simp only [mul_apply])
    (fun a => ext_of_apply fun x => by rw [mul_apply, one_apply])
    (fun a => ext_of_apply fun x => by rw [mul_apply, inv_apply_apply, one_apply])
theorem apply_inv_apply (r : EuclidMotion) (x : R4) : r (r⁻¹ x) = x := by
  rw [← mul_apply, mul_inv_cancel, one_apply]
def toPerm (r : EuclidMotion) : R4 ≃ R4 := ⟨fun x => r x, fun x => r⁻¹ x, r.inv_apply_apply, r.apply_inv_apply⟩
def toHomeomorph (r : EuclidMotion) : R4 ≃ₜ R4 where
  toEquiv := r.toPerm
  continuous_toFun := (LinearMap.continuous_of_finiteDimensional r.lin).add continuous_const
  continuous_invFun := (LinearMap.continuous_of_finiteDimensional (r⁻¹).lin).add continuous_const
def transl (v : R4) : EuclidMotion := ⟨LinearMap.id, v, fun _ => rfl⟩
theorem transl_apply (v x : R4) : transl v x = x + v := rfl
def actFn {α : Type*} (r : EuclidMotion) (f : R4 → α) : R4 → α := fun x => f (r⁻¹ x)
def actList (r : EuclidMotion) (X : FnList) : FnList := X.map r.actFn
def actFree (r : EuclidMotion) : FreeSep →ₗ[ℂ] FreeSep := liftLin fun X => toFree (r.actList X.1)
theorem actFn_transl {α : Type*} (v : R4) (f : R4 → α) (x : R4) : (transl v).actFn f x = f (x - v) := by
  suffices h : (transl v)⁻¹ x = x - v by simp [actFn, h]
  · have h' := inv_apply_apply (transl v) (x - v); rwa [transl_apply, sub_add_cancel] at h'
end EuclidMotion
theorem one_actFree (F : FreeSep) : (1 : EuclidMotion).actFree F = F := by
  have h : EuclidMotion.actFn (α := ℝ) 1 = id := by funext f x; simp [EuclidMotion.actFn, EuclidMotion.one_apply]
  simp only [EuclidMotion.actFree, EuclidMotion.actList, h, List.map_id]; exact sum_toFree F
abbrev ConnFamily : Type := Ambient.ConnectedFamily
abbrev centeredFn (S : ConnFamily) : sepAll → ℝ := S.centeredFunctional
def centeredFnFree (S : ConnFamily) : FreeSep →ₗ[ℂ] ℂ := liftReal (centeredFn S)
abbrev timeVec : R4 := PeriodicLattice.coordVec 3
def upperHalf : Set R4 := {x | 0 < x 3}
namespace EuclidMotion
def ofOrthogonalMatrix : Matrix.orthogonalGroup (Fin 4) ℝ →* EuclidMotion :=
  MonoidHom.mk' (fun Q => ⟨Matrix.mulVecLin Q.1, 0, InfiniteLattice.orthogonal_norm_mulVec Q⟩)
    fun Q Q' => ext_of_apply fun x => by
      rw [mul_apply]; change (Q.1 * Q'.1).mulVec x + 0 = Q.1.mulVec (Q'.1.mulVec x + 0) + 0
      simp only [add_zero, Matrix.mulVec_mulVec]
theorem ofOrthogonalMatrix_apply (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : R4) :
    ofOrthogonalMatrix Q y = Q.1.mulVec y := add_zero _
end EuclidMotion
def ofSignedFrame (w : PeriodicLattice.SignedFrame) : EuclidMotion :=
  EuclidMotion.ofOrthogonalMatrix (InfiniteLattice.signedPermOrth w)
theorem ofSignedFrame_apply (w : PeriodicLattice.SignedFrame) (x : R4) : ofSignedFrame w x = w.actOnVector x :=
  (EuclidMotion.ofOrthogonalMatrix_apply _ x).trans (w.toMatrix_mulVec x)
def timeFlip : EuclidMotion := ofSignedFrame (1, fun μ => if μ = 3 then -1 else 1)
theorem timeFlip_apply (x : R4) : timeFlip x = x - (2 * x 3) • timeVec := by
  rw [timeFlip, ofSignedFrame_apply]; funext μ
  by_cases h : μ = 3 <;>
    simp [PeriodicLattice.SignedFrame.actOnVector, PeriodicLattice.coordVec, h] <;> ring
def hyperoctahedral : Subgroup EuclidMotion :=
  Subgroup.ofDiv (Set.range ofSignedFrame) (Set.range_nonempty _) (by
    rintro _ ⟨w, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨(v.1⁻¹ * w.1, fun μ => w.2 μ * v.2 (v.1⁻¹ (w.1 μ))),
      eq_mul_inv_iff_mul_eq.mpr (EuclidMotion.ext_of_apply fun x => ?_)⟩
    rw [EuclidMotion.mul_apply, ofSignedFrame_apply, ofSignedFrame_apply, ofSignedFrame_apply]
    funext μ; simp [PeriodicLattice.SignedFrame.actOnVector, mul_assoc]
    rw [← mul_assoc, InfiniteLattice.intUnit_mul_self, one_mul])
end YangMills.Construction.EuclideanFunctionals
