import YangMills.Continuum.Geometry.IteratedPartialCalculus
import YangMills.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof
import YangMills.Gibbs.Reflection.HalfSpacesAndSeparatedTuples
import YangMills.Continuum.Tests.ActionsOfMotionsAndTheSequencesOfTensorsOverTheUpperHalfSpace
open scoped ContDiff ComplexConjugate
noncomputable section
namespace YangMills.Construction.TestFunctionOps
open TestSpaces Motions Motions.RigidMotion
def motionBound (r : RigidMotion) (n k : ℕ) : ℝ :=
  4 ^ k * (2 * (1 + (n : ℝ) * TorusMetric.euclidNormVec r.shift ^ 2)) ^ ((k : ℝ) / 2)
def ReflectedProduct {p q : ℕ} (X : Fin p → (Fin 4 → ℝ) → ℝ) (Y : Fin q → (Fin 4 → ℝ) → ℝ) : Prop :=
  concatTuple (reflectTuple X) Y ∈ disjointSupportTuples Set.univ (p + q) ∧
    HasSmoothComponents Set.univ (concatTuple (reflectTuple X) Y)
variable {n : ℕ}
open ConfigSpace.SchwartzOps (unitVec pi_single_eq_sum_unitVec indexList length_indexList)
open Elementary (iterDeriv dirList multiDeriv_eq_iterDeriv)
theorem iteratedFDeriv_ofFn {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g)
    {p : ℕ} (x : PointTuple n) (v : Fin p → PointTuple n) : iteratedFDeriv ℝ p g x v = iterDeriv (List.ofFn v) g x := by
  rw [iterDeriv, (IteratedDerivative.smooth_foldr_lineDeriv hg _).2]
  exact (IteratedDerivative.iteratedFDeriv_eventuallyEq_derivAlong g x p v
    (contDiff_infty.1 hg p).contDiffAt).self_of_nhds

/-- Expand all directions at once. The coefficient mass is a product of row sums,
both for a change of coordinates and for the repeated direction in Taylor's formula. -/
theorem norm_iteratedFDeriv_of_rows {p : ℕ} {ι : Type} [Fintype ι]
    (g : PointTuple n → ℂ) (x : PointTuple n) (v : Fin p → PointTuple n)
    (a : Fin p → ι → ℝ) (d : Fin p → ι → PointTuple n) {C M : ℝ}
    (hv : ∀ i, v i = ∑ j, a i j • d i j) (ha : ∀ i, ∑ j, |a i j| ≤ C)
    (hM : 0 ≤ M) (h : ∀ L : Fin p → ι, ‖iteratedFDeriv ℝ p g x (fun i => d i (L i))‖ ≤ M) :
    ‖iteratedFDeriv ℝ p g x v‖ ≤ C ^ p * M := by
  rw [funext hv, ContinuousMultilinearMap.map_sum]
  calc
    _ ≤ ∑ L : Fin p → ι, (∏ i, |a i (L i)|) * M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
      rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, norm_prod]; simp only [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h L) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∏ i, ∑ j, |a i j|) * M := by
      rw [Fintype.prod_sum (κ := fun _ : Fin p => ι) (fun i j => |a i j|), Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (fun i _ => ha i)).trans_eq (by simp)) hM

def affineArgs (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin n))
    (x : PointTuple n) : PointTuple n := fun i => A.mulVec (x (σ i)) + w
def linearArgs (A : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin n)) : PointTuple n →L[ℝ] PointTuple n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => A.mulVec (x (σ i))
      map_add' := fun x y => funext fun i => by simp [Matrix.mulVec_add]
      map_smul' := fun c x => funext fun i => by
        simp [Matrix.mulVec_smul] }
theorem linearArgs_basisDir (A : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin n)) (c : Fin n × Fin 4) :
    linearArgs A σ (unitVec c) = Pi.single (σ.symm c.1) fun ν => A ν c.2 := funext fun j => by
  change A.mulVec (unitVec c (σ j)) = _
  open Classical in rcases Decidable.em (j = σ.symm c.1) with rfl | hj
  · funext ν; simp [unitVec]
  · have h : σ j ≠ c.1 := fun h => hj (by rw [← h]; simp)
    simp [unitVec, hj, h]
theorem norm_multiDeriv_comp_le {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g) (T : ℂ →L[ℝ] ℂ)
    (hT : ∀ z, ‖T z‖ = ‖z‖) (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (σ : Equiv.Perm (Fin n)) {C M : ℝ} (hA : ∀ μ, ∑ ν, |A ν μ| ≤ C) (hM : 0 ≤ M) (α : MultiIdx4 n) (x : PointTuple n)
    (h : ∀ γ : MultiIdx4 n, idxOrder γ = idxOrder α → ‖multiDeriv γ g (affineArgs A w σ x)‖ ≤ M) :
    ‖multiDeriv α (fun x => T (g (affineArgs A w σ x))) x‖ ≤ C ^ idxOrder α * M := by
  let l := indexList α
  have he : l.length = idxOrder α := length_indexList α
  have hd : dirList α = List.ofFn (fun i => unitVec (l.get i)) := by
    rw [dirList, List.ofFn_comp' l.get unitVec, List.ofFn_get]
  let f := fun z : PointTuple n => g (z + (fun _ => w))
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.add contDiff_const)
  have hc := hf.comp (linearArgs A σ).contDiff
  change ‖multiDeriv α (fun x => T ((f ∘ linearArgs A σ) x)) x‖ ≤ _
  rw [Elementary.multiDeriv_clm_comp T hc, hT, multiDeriv_eq_iterDeriv, hd, ← iteratedFDeriv_ofFn hc, ← he,
    (linearArgs A σ).iteratedFDeriv_comp_right hf x (i := l.length) (by simp)]
  unfold f; rw [iteratedFDeriv_comp_add_right, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine norm_iteratedFDeriv_of_rows (ι := Fin 4) _ _ _ (fun i ν => A ν (l.get i).2)
    (fun i ν => unitVec (σ.symm (l.get i).1, ν)) ?_ (fun i => hA _) hM ?_
  · intro i; rw [linearArgs_basisDir, pi_single_eq_sum_unitVec]
  · intro L; let d := List.ofFn (fun i => (σ.symm (l.get i).1, L i))
    rw [iteratedFDeriv_ofFn hg, List.ofFn_comp' (fun i => (σ.symm (l.get i).1, L i)) unitVec, iterDeriv, List.foldr_map]
    change ‖ConfigSpace.PartialCalculus.derivAlong d g (affineArgs A w σ x)‖ ≤ M
    rw [ConfigSpace.PartialCalculus.derivAlong_eq_iteratedPartial hg]
    exact h (ConfigSpace.PartialCalculus.countIndex d) ((ConfigSpace.PartialCalculus.order_countIndex d).trans
      ((show d.length = l.length by simp [d]).trans he))
structure AffineControl (T : ℂ →L[ℝ] ℂ) (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (σ : Equiv.Perm (Fin n)) (C κ : ℝ) : Prop where
  norm_T : ∀ z, ‖T z‖ = ‖z‖
  entries : ∀ μ, ∑ ν, |A ν μ| ≤ C
  one_le : 1 ≤ C
  pos : 0 < κ
  weight : ∀ x : PointTuple n, 1 + tupleNorm x ^ 2 ≤ κ * (1 + tupleNorm (affineArgs A w σ x) ^ 2)
theorem contDiff_comp_affineArgs {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g) (T : ℂ →L[ℝ] ℂ) (A : Matrix (Fin 4)
    (Fin 4) ℝ) (w : Fin 4 → ℝ) (σ : Equiv.Perm (Fin n)) : ContDiff ℝ ∞ fun x => T (g (affineArgs A w σ x)) :=
  T.contDiff.comp (hg.comp ((linearArgs A σ).contDiff.add (contDiff_const (c := fun _ => w))))
section Control
variable {T : ℂ →L[ℝ] ℂ} {A : Matrix (Fin 4) (Fin 4) ℝ} {w : Fin 4 → ℝ} {σ : Equiv.Perm (Fin n)} {C κ : ℝ}
theorem weightedSeminorm_comp_le {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g)
    (h : AffineControl T A w σ C κ) (k : ℕ) : weightedSeminorm k (fun x => T (g (affineArgs A w σ x))) ≤
      ENNReal.ofReal (C ^ k * κ ^ ((k : ℝ) / 2)) * weightedSeminorm k g := by
  -- At the transformed point a single derivative realizes the largest
  -- norm of order at most k. This works even for an infinite seminorm.
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_; let y := affineArgs A w σ x
  obtain ⟨γ, hγ, hmax⟩ := Set.exists_max_image _ (fun β => ‖multiDeriv β g y‖)
    (Elementary.finite_setOf_idxOrder_le n k) ⟨α, hα⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (Elementary.weightedTerm_le_seminorm k g y γ hγ))
  have hκ := h.pos; have hc : 0 < C := one_pos.trans_le h.one_le
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm (C ^ k), mul_mul_mul_comm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := norm_multiDeriv_comp_le hg T h.norm_T A w σ h.entries (norm_nonneg (multiDeriv γ g y))
    α x fun β e => hmax β (e.le.trans hα)
  apply mul_le_mul _ (hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one_le hα) (norm_nonneg _))) (norm_nonneg _) (by positivity)
  rw [← Real.mul_rpow hκ.le (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (h.weight x) (by positivity)
theorem multiDeriv_comp_eq_zero {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g) (h : AffineControl T A w σ C κ)
    (α : MultiIdx4 n) (x : PointTuple n) (hz : ∀ γ : MultiIdx4 n, multiDeriv γ g (affineArgs A w σ x) = 0) :
    multiDeriv α (fun x => T (g (affineArgs A w σ x))) x = 0 := by
  have hb := norm_multiDeriv_comp_le hg T h.norm_T A w σ h.entries le_rfl α x fun γ _ => by simp [hz γ]
  simpa using hb
theorem affineArgs_mem_diagonalLocus (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (σ : Equiv.Perm (Fin n)) {x : PointTuple n} (hx : x ∈ diagonalLocus n) : affineArgs A w σ x ∈ diagonalLocus n := by
  have hx' : ¬ Function.Injective x := hx
  show ¬ Function.Injective (affineArgs A w σ x); refine fun hinj => hx' fun a b hab => ?_
  simpa using (@hinj (σ.symm a) (σ.symm b) (by simp [affineArgs, hab]) :)
theorem comp_mem_schwartzSet {φ : PointTuple n → ℂ} (hφ : φ ∈ schwartzSet n) (h : AffineControl T A w σ C κ) :
    (fun x => T (φ (affineArgs A w σ x))) ∈ schwartzSet n := ⟨contDiff_comp_affineArgs hφ.1 T A w σ, fun k hk =>
    lt_of_le_of_lt (weightedSeminorm_comp_le hφ.1 h k) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.2 k hk))⟩
theorem comp_mem_flatSchwartzSet {φ : PointTuple n → ℂ} (hφ : φ ∈ flatSchwartzSet n) (h : AffineControl T A w σ C κ) :
    (fun x => T (φ (affineArgs A w σ x))) ∈ flatSchwartzSet n := ⟨comp_mem_schwartzSet hφ.1 h,
    fun α x hx => multiDeriv_comp_eq_zero hφ.1.1 h α x fun γ => hφ.2 γ _ (affineArgs_mem_diagonalLocus A w σ hx)⟩
end Control
theorem permuteArgs_eq_comp (ς : Equiv.Perm (Fin n)) (φ : PointTuple n → ℂ) :
    permuteArgs ς φ = fun x => ContinuousLinearMap.id ℝ ℂ (φ (affineArgs 1 0 ς x)) := funext fun x => by
  suffices h : affineArgs 1 0 ς x = fun i => x (ς i) by simp [permuteArgs, h]
  · funext i; simp [affineArgs]
theorem affineArgs_rigid (r : RigidMotion) (x : PointTuple n) :
    affineArgs r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) 1 x = fun i => r.invFun (x i) := funext fun i => by
  show r.mat⁻¹.mulVec (x i) + -(r.mat⁻¹.mulVec r.shift) = r.mat⁻¹.mulVec (x i - r.shift)
  rw [Matrix.mulVec_sub, sub_eq_add_neg]
theorem actOnFun_eq_comp (r : RigidMotion) (φ : PointTuple n → ℂ) :
    actOnFun r φ = fun x =>
      ContinuousLinearMap.id ℝ ℂ (φ (affineArgs r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) 1 x)) := funext fun x => by
  simp [actOnFun, affineArgs_rigid]
theorem affineArgs_timeReflection (x : PointTuple n) :
    affineArgs timeReflection.mat 0 1 x = timeReflectTuple x := funext fun i => by
  show timeReflection.toFun (x i) = timeReflect (x i); rw [timeReflection_toFun]
theorem reflectConj_eq_comp (φ : PointTuple n → ℂ) :
    reflectConj φ = fun x =>
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ (affineArgs timeReflection.mat 0 1 x)) := funext fun x => by
  exact (affineArgs_timeReflection x).symm ▸ (by simp [reflectConj])
theorem affineControl_perm (ς : Equiv.Perm (Fin n)) :
    AffineControl (ContinuousLinearMap.id ℝ ℂ) 1 0 ς 1 1 where
  norm_T := fun _ => rfl
  entries := fun μ => by
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]; simp
  one_le := le_rfl
  pos := one_pos
  weight := fun x => by
    have h (i μ) : affineArgs 1 0 ς x i μ = x (ς i) μ := by simp [affineArgs]
    simp only [tupleNorm, h, one_mul]; rw [Equiv.sum_comp ς fun i => ∑ μ, x i μ ^ 2]
theorem affineControl_timeReflection : AffineControl (Complex.conjCLE : ℂ →L[ℝ] ℂ) timeReflection.mat 0
      (1 : Equiv.Perm (Fin n)) 1 1 where
  norm_T := fun z => by simp
  entries := fun μ => by
    fin_cases μ <;> simp [timeReflection, Matrix.diagonal_apply, Fin.sum_univ_four]
  one_le := le_rfl
  pos := one_pos
  weight := fun x => by
    simp [affineArgs_timeReflection, tupleNorm, timeReflectTuple, timeReflect, Fin.sum_univ_four]
theorem euclidNormVec_sq (u : Fin 4 → ℝ) : TorusMetric.euclidNormVec u ^ 2 = ∑ μ, u μ ^ 2 := by apply Parametrix.UnitKernelSupport.euclidNormVec_sq
theorem sum_sq_mat_mulVec (r : RigidMotion) (u : Fin 4 → ℝ) : ∑ μ, r.mat.mulVec u μ ^ 2 = ∑ μ, u μ ^ 2 := by
  have h₂ : r.mat.transpose * r.mat = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 r.mat_mem
  suffices h : r.mat.mulVec u ⬝ᵥ r.mat.mulVec u = u ⬝ᵥ u by simpa [dotProduct, sq] using h
  · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
theorem sum_abs_mat_inv_le (r : RigidMotion) (μ : Fin 4) : ∑ ν, |r.mat⁻¹ ν μ| ≤ 4 := by
  have hrow : ∑ ν, r.mat μ ν ^ 2 = 1 := by simpa [Matrix.mul_apply, sq] using congrFun (congrFun r.mat_mul_transpose μ) μ
  have hone (ν) : |r.mat⁻¹ ν μ| ≤ 1 := by
    rw [r.mat_inv_eq_transpose, Matrix.transpose_apply, ← sq_le_one_iff_abs_le_one]
    exact hrow ▸ Finset.single_le_sum (f := fun ν => r.mat μ ν ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
  calc ∑ ν, |r.mat⁻¹ ν μ| ≤ ∑ _ν : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun ν _ => hone ν
    _ = 4 := by simp
theorem affineControl_rigid (r : RigidMotion) :
    AffineControl (ContinuousLinearMap.id ℝ ℂ) r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) (1 : Equiv.Perm (Fin n)) 4
      (2 * (1 + (n : ℝ) * TorusMetric.euclidNormVec r.shift ^ 2)) where
  norm_T := fun _ => rfl
  entries := sum_abs_mat_inv_le r
  one_le := by norm_num
  pos := by positivity
  weight := fun x => by
    have hi (i) : x i = r.mat.mulVec (affineArgs r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) 1 x i) + r.shift := by
      simpa only [affineArgs_rigid] using! (r.toFun_invFun (x i)).symm
    generalize affineArgs r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) 1 x = y at hi ⊢
    have hs : tupleNorm x ^ 2 ≤ 2 * (tupleNorm y ^ 2 + (n : ℝ) * TorusMetric.euclidNormVec r.shift ^ 2) := by
      have hsum : ∑ _ : Fin n, TorusMetric.euclidNormVec r.shift ^ 2 =
          (n : ℝ) * TorusMetric.euclidNormVec r.shift ^ 2 := by simp
      rw [tupleNorm_sq, tupleNorm_sq, ← hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_; simp only [euclidNormVec_sq]
      rw [hi i, ← sum_sq_mat_mulVec r (y i), ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun μ _ => add_sq_le
    suffices h0 : 0 ≤ (n : ℝ) * TorusMetric.euclidNormVec r.shift ^ 2 * tupleNorm y ^ 2 by nlinarith
    · positivity
theorem contDiff_reflectConj {φ : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (reflectConj φ) := (@reflectConj_eq_comp n φ).symm ▸ contDiff_comp_affineArgs hφ _ _ _ _
theorem vanishesAt_reflectConj {ψ : PointTuple n → ℂ} (hψ : ContDiff ℝ ∞ ψ) {x : PointTuple n}
    (h : VanishesToInfiniteOrderAt ψ (timeReflectTuple x)) : VanishesToInfiniteOrderAt (reflectConj ψ) x := by
  refine ⟨contDiff_reflectConj hψ, by simp [reflectConj, h.2.1], fun α => ?_⟩
  refine (@reflectConj_eq_comp n ψ).symm ▸ multiDeriv_comp_eq_zero hψ affineControl_timeReflection α x fun γ => ?_
  simpa only [affineArgs_timeReflection] using h.2.2 γ
theorem vanishesOff_reflectConj {φ : PointTuple n → ℂ} (h : VanishesToInfiniteOrderOff φ (positiveTimeLocus n)) :
    VanishesToInfiniteOrderOff (reflectConj φ) (negativeTimeLocus n) := by
  refine ⟨contDiff_reflectConj h.1, ConfigSpace.isOpen_negTimeSet, fun x hx =>
    vanishesAt_reflectConj h.1 (h.2.2 (timeReflectTuple x) ?_)⟩
  exact fun h' => hx ⟨Function.Injective.of_comp (f := timeReflect) (g := x) h'.1, fun i => by
    simpa [timeCoord, timeReflectTuple, timeReflect] using h'.2 i⟩
theorem actOnPointFun_mem_smooth (r : RigidMotion) {O : Set (Fin 4 → ℝ)} {f : (Fin 4 → ℝ) → ℝ}
    (hf : f ∈ (smoothCompactSupp O : Set ((Fin 4 → ℝ) → ℝ))) : actOnPointFun r f ∈
    (smoothCompactSupp Set.univ : Set ((Fin 4 → ℝ) → ℝ)) := ⟨hf.1.comp (UpperHalfTensors.contDiff_invFun r),
    hf.2.1.comp_homeomorph (UpperHalfTensors.rigidHomeomorph r).symm, Set.subset_univ _⟩
theorem reflectConj_tensorProd (f : Fin n → (Fin 4 → ℝ) → ℝ) :
    reflectConj (tensorProdComplex f) = tensorProdComplex (reflectTuple f) := funext fun x => by
  simp [reflectConj, tensorProdComplex, tensorProd, reflectTuple, reflectFun_eq, timeReflectTuple]
variable {q q' : ℕ}
theorem tensorFun_across (X : Fin q → (Fin 4 → ℝ) → ℝ) (Y : Fin q' → (Fin 4 → ℝ) → ℝ) : tensorFun (reflectConj
    (tensorProdComplex X)) (tensorProdComplex Y) = tensorProdComplex (concatTuple (reflectTuple X) Y) := by
  rw [reflectConj_tensorProd]
  funext z; simp only [tensorFun, tensorProdComplex, tensorProd, leftPart, rightPart]
  rw [Fin.prod_univ_add]; simp only [concatTuple_castAdd, concatTuple_natAdd, Complex.ofReal_mul]
theorem disjoint_tsupport_reflectFun {f h : (Fin 4 → ℝ) → ℝ} (hf : tsupport f ⊆ upperHalfSpace)
    (hh : tsupport h ⊆ upperHalfSpace) : Disjoint (tsupport (reflectFun f)) (tsupport h) := by
  rw [Set.disjoint_left]
  intro u hu hv; change u ∈ tsupport (actOnPointFun timeReflection f) at hu
  rw [UpperHalfTensors.tsupport_actOnPointFun] at hu
  have h₂ : timeReflection.invFun u ∈ upperHalfSpace := hf hu; rw [timeReflection_invFun] at h₂
  have h₃ := hh hv; simp only [upperHalfSpace, Set.mem_ofPred_eq] at h₂ h₃
  simp [timeReflect] at h₂; linarith
theorem concatTuple_mem {X : Fin q → (Fin 4 → ℝ) → ℝ} {Y : Fin q' → (Fin 4 → ℝ) → ℝ}
    (hX : X ∈ disjointSupportTuples upperHalfSpace q) (hY : Y ∈ disjointSupportTuples upperHalfSpace q') :
    concatTuple (reflectTuple X) Y ∈ disjointSupportTuples Set.univ (q + q') := by
  have hX' : reflectTuple X ∈ disjointSupportTuples Set.univ q :=
    UpperHalfTensors.actOnTuple_mem_disjointSupportTuples timeReflection (Φ := X)
      ⟨fun i => ⟨(hX.1 i).1, (hX.1 i).2.1, Set.subset_univ _⟩, hX.2⟩
  refine ⟨fun a => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simpa only [concatTuple_castAdd] using hX'.1 i
    · rw [concatTuple_natAdd]; exact ⟨(hY.1 j).1, (hY.1 j).2.1, Set.subset_univ _⟩
  · exact Elementary.disjoint_append tsupport (f := reflectTuple X) (g := Y)
      hX'.2 hY.2 fun i j => disjoint_tsupport_reflectFun (hX.1 i).2.2 (hY.1 j).2.2
theorem concatTuple_smooth {X : Fin q → (Fin 4 → ℝ) → ℝ} {Y : Fin q' → (Fin 4 → ℝ) → ℝ}
    (hX : HasSmoothComponents upperHalfSpace X) (hY : HasSmoothComponents upperHalfSpace Y) :
    HasSmoothComponents Set.univ (concatTuple (reflectTuple X) Y) := fun a => by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simpa only [concatTuple_castAdd] using! actOnPointFun_mem_smooth timeReflection (hX i)
  · rw [concatTuple_natAdd]; exact ⟨(hY j).1, (hY j).2.1, Set.subset_univ _⟩
theorem reflected_product {X : Fin q → (Fin 4 → ℝ) → ℝ} {Y : Fin q' → (Fin 4 → ℝ) → ℝ}
    (hX : X ∈ disjointSupportTuples upperHalfSpace q) (hXs : HasSmoothComponents upperHalfSpace X)
    (hY : Y ∈ disjointSupportTuples upperHalfSpace q') (hYs : HasSmoothComponents upperHalfSpace Y) :
    ReflectedProduct X Y := ⟨concatTuple_mem hX hY, concatTuple_smooth hXs hYs⟩

/-- A spatial translation preserves the positive-time test space. -/
theorem shift_pos {w : Fin 4 → ℝ} (hw : w 3 = 0) {φ : PointTuple n → ℂ}
    (hφ : φ ∈ ConfigSpace.flatOffPosTimeAt n) : ConfigSpace.shiftAct w φ ∈ ConfigSpace.flatOffPosTimeAt n := by
  let r : RigidMotion := ⟨1, one_mem _, w⟩
  have hr (x) : r.invFun x = x - w := by simp [RigidMotion.invFun, r]
  have he : ConfigSpace.shiftAct w φ = actOnFun r φ := by funext x; simp only [ConfigSpace.shiftAct, actOnFun, hr]
  rw [he, actOnFun_eq_comp]; have h := affineControl_rigid (n := n) r
  have hs := comp_mem_schwartzSet (φ := φ) hφ.1 h; refine ⟨hs, hs.1, hφ.2.2.1, fun x hx => ?_⟩
  have hv := hφ.2.2.2 (affineArgs r.mat⁻¹ (-(r.mat⁻¹.mulVec r.shift)) 1 x) (by
    rw [affineArgs_rigid]; refine fun hy => hx ⟨fun i j hij => hy.1 (congrArg r.invFun hij), fun i => ?_⟩
    simpa only [timeCoord, hr, Pi.sub_apply, hw, sub_zero] using hy.2 i)
  exact ⟨hs.1, hv.2.1, fun α => multiDeriv_comp_eq_zero hφ.1.1 h α x hv.2.2⟩
end YangMills.Construction.TestFunctionOps
end
