import Solution.Gibbs.Fields.HypercubicActions  import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Continuum.MultilinearityOfALimitFunctional  import Solution.Continuum.Tests.TaylorFormulaAtAPointOfTheDiagonalsProof  import Solution.Continuum.Spectrum.TubeDomains  set_option autoImplicit false
section  open YangMills.Construction.ReflectionPositivity.AxisMirror YangMills.Construction.TorusMetric  noncomputable section  namespace YangMills.Construction.ReflectionPositivity.AxisMirror.Ambient
/-- Use the phase itself. The ordered kernels read its moments, including its mean on singletons. -/
structure MomentFamily where
  phase : SeparatedTuples.TupleFunctional
  linear : phase.IsEntrywiseLinear
namespace MomentFamily  variable (S : MomentFamily)
def fn (n : ℕ) (_ : 2 ≤ n) (X : separatedN n) := S.phase ⟨X.1,X.2.2⟩
def momentFunctional (xs : separatedAll) : ℝ := S.phase xs
end MomentFamily  end YangMills.Construction.ReflectionPositivity.AxisMirror.Ambient  namespace YangMills.Construction.EuclideanFunctionals
abbrev R4 : Type := Fin 4 → ℝ
structure SharpScale where
  M : ℝ
  one_le : 1 ≤ M
def SharpScale.sharpNorm {E : Type*} [NormedAddCommGroup E] (c : SharpScale) (f : R4 → E) : ℝ := TestFunctions.sharpNormR4 c.M f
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
theorem freeBasis_apply (X : sepAll) : freeBasis X = toFree X.1 := Eq.trans (congrFun Finsupp.coe_basisSingleOne X) (toFree_of_mem X.2).symm
theorem sum_toFree (F : FreeSep) : (∑ X ∈ F.support, F X • toFree X.1) = F := by
  conv_rhs => rw [← Finsupp.sum_single F]
  refine Finset.sum_congr rfl fun X _ => ?_; rw [toFree_of_mem X.2, Finsupp.smul_single_one]
def freeConj (F : FreeSep) : FreeSep := F.mapRange (starRingEnd ℂ) (map_zero _)
def liftLin {V : Type*} [AddCommMonoid V] [Module ℂ V] (φ : sepAll → V) : FreeSep →ₗ[ℂ] V := Finsupp.linearCombination ℂ φ
theorem liftLin_toFree {V : Type*} [AddCommMonoid V] [Module ℂ V] (φ : sepAll → V) (X : sepAll) : liftLin φ (toFree X.1) = φ X := (toFree_of_mem X.2).symm ▸ (by simp [liftLin])
def liftReal (φ : sepAll → ℝ) : FreeSep →ₗ[ℂ] ℂ := liftLin fun X => (φ X : ℂ)
def freeMul : FreeSep →ₗ[ℂ] FreeSep →ₗ[ℂ] FreeSep := liftLin fun X => liftLin fun Y => toFree (listAppend X.1 Y.1)
theorem freeMul_apply (F F' : FreeSep) : freeMul F F' = F.sum fun X z => F'.sum fun Y z' => (z * z') • toFree (listAppend X.1 Y.1) := by simp only [freeMul, liftLin, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, mul_smul]
structure EuclidMotion where
  lin : R4 →ₗ[ℝ] R4
  offset : R4
  lin_norm : ∀ x, euclidNormVec (lin x) = euclidNormVec x
namespace EuclidMotion
instance : CoeFun EuclidMotion fun _ => R4 → R4 := ⟨fun r x => r.lin x + r.offset⟩
theorem apply_def (r : EuclidMotion) (x : R4) : r x = r.lin x + r.offset := rfl
theorem ext_of_apply {r r' : EuclidMotion} (h : ∀ x, r x = r' x) : r = r' := by
  have hs : r.offset = r'.offset := (by simpa [apply_def] using h 0); have hl : r.lin = r'.lin := LinearMap.ext fun x => by have := h x; rw [apply_def, apply_def, hs] at this; exact add_right_cancel this
  cases r
  cases r'
  simp_all
theorem lin_injective (r : EuclidMotion) : Function.Injective r.lin := fun {x y} hxy => by have h := r.lin_norm (x - y); rw [map_sub, hxy, sub_self] at h; have hn : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 4))‖ = 0 := (by simpa [euclidNormVec, EuclideanSpace.norm_eq] using h.symm); exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hn))
def linEquiv (r : EuclidMotion) : R4 ≃ₗ[ℝ] R4 := LinearEquiv.ofInjectiveEndo r.lin r.lin_injective
instance : Mul EuclidMotion where
  mul r r' := ⟨r.lin ∘ₗ r'.lin, r.lin r'.offset + r.offset, fun x => by simp [r.lin_norm, r'.lin_norm]⟩
instance : One EuclidMotion := ⟨⟨LinearMap.id, 0, fun _ => rfl⟩⟩
instance : Inv EuclidMotion where
  inv r := ⟨r.linEquiv.symm.toLinearMap, -r.linEquiv.symm r.offset, fun x => by
    have h := r.lin_norm (r.linEquiv.symm x)
    have hr : r.lin (r.linEquiv.symm x) = x := r.linEquiv.apply_symm_apply x; rw [hr] at h
    exact h.symm⟩
theorem mul_apply (r r' : EuclidMotion) (x : R4) : (r * r') x = r (r' x) := show r.lin (r'.lin x) + (r.lin r'.offset + r.offset) = r.lin (r'.lin x + r'.offset) + r.offset by rw [map_add, add_assoc]
theorem one_apply (x : R4) : (1 : EuclidMotion) x = x := add_zero x
theorem inv_apply_apply (r : EuclidMotion) (x : R4) : r⁻¹ (r x) = x := show r.linEquiv.symm (r.lin x + r.offset) + -r.linEquiv.symm r.offset = x by simpa only [map_add, add_neg_cancel_right] using! r.linEquiv.symm_apply_apply x
instance : Group EuclidMotion := Group.ofLeftAxioms (fun a b c => ext_of_apply fun x => by simp only [mul_apply])
    (fun a => ext_of_apply fun x => by rw [mul_apply, one_apply])
    (fun a => ext_of_apply fun x => by rw [mul_apply, inv_apply_apply, one_apply])
theorem apply_inv_apply (r : EuclidMotion) (x : R4) : r (r⁻¹ x) = x := by rw [← mul_apply, mul_inv_cancel, one_apply]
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
theorem actFn_transl {α : Type*} (v : R4) (f : R4 → α) (x : R4) : (transl v).actFn f x = f (x - v) := by simp [actFn, (show (transl v)⁻¹ x = x - v by have h' := inv_apply_apply (transl v) (x - v); rwa [transl_apply, sub_add_cancel] at h')]
end EuclidMotion
theorem one_actFree (F : FreeSep) : (1 : EuclidMotion).actFree F = F := by have h : EuclidMotion.actFn (α := ℝ) 1 = id := (by funext f x; simp [EuclidMotion.actFn, EuclidMotion.one_apply]); simp only [EuclidMotion.actFree, EuclidMotion.actList, h, List.map_id]; exact sum_toFree F
abbrev PhaseFamily : Type := Ambient.MomentFamily
abbrev momentFn (S : PhaseFamily) : sepAll → ℝ := S.momentFunctional
def momentFnFree (S : PhaseFamily) : FreeSep →ₗ[ℂ] ℂ := liftReal (momentFn S)
abbrev timeVec : R4 := PeriodicLattice.coordVec 3
def upperHalf : Set R4 := {x | 0 < x 3}
namespace EuclidMotion
def ofOrthogonalMatrix : Matrix.orthogonalGroup (Fin 4) ℝ →* EuclidMotion := MonoidHom.mk' (fun Q => ⟨Matrix.mulVecLin Q.1, 0, InfiniteLattice.orthogonal_norm_mulVec Q⟩) fun Q Q' => ext_of_apply fun x => by rw [mul_apply]; change (Q.1 * Q'.1).mulVec x + 0 = Q.1.mulVec (Q'.1.mulVec x + 0) + 0; simp only [add_zero, Matrix.mulVec_mulVec]
theorem ofOrthogonalMatrix_apply (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : R4) : ofOrthogonalMatrix Q y = Q.1.mulVec y := add_zero _
end EuclidMotion
def ofSignedFrame (w : PeriodicLattice.SignedFrame) : EuclidMotion := EuclidMotion.ofOrthogonalMatrix (InfiniteLattice.signedPermOrth w)
theorem ofSignedFrame_apply (w : PeriodicLattice.SignedFrame) (x : R4) : ofSignedFrame w x = w.actOnVector x := (EuclidMotion.ofOrthogonalMatrix_apply _ x).trans (w.toMatrix_mulVec x)
def timeFlip : EuclidMotion := ofSignedFrame (1, fun μ => if μ = 3 then -1 else 1)
theorem timeFlip_apply (x : R4) : timeFlip x = x - (2 * x 3) • timeVec := by
  rw [timeFlip, ofSignedFrame_apply]; funext μ
  by_cases h : μ = 3 <;>
    simp [PeriodicLattice.SignedFrame.actOnVector, PeriodicLattice.coordVec, h] <;> ring
def hyperoctahedral : Subgroup EuclidMotion := Subgroup.ofDiv (Set.range ofSignedFrame) (Set.range_nonempty _) (by
    rintro _ ⟨w, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨(v.1⁻¹ * w.1, fun μ => w.2 μ * v.2 (v.1⁻¹ (w.1 μ))), eq_mul_inv_iff_mul_eq.mpr (EuclidMotion.ext_of_apply fun x => ?_)⟩
    rw [EuclidMotion.mul_apply, ofSignedFrame_apply, ofSignedFrame_apply, ofSignedFrame_apply]
    funext μ; simp [PeriodicLattice.SignedFrame.actOnVector, mul_assoc]
    rw [← mul_assoc, InfiniteLattice.intUnit_mul_self, one_mul])
end YangMills.Construction.EuclideanFunctionals  end  end  section  open scoped ContDiff ENNReal  noncomputable section  namespace YangMills.Construction.WightmanReconstruction  open TestSpaces Motions
theorem actOnFun_translateMotion {n : ℕ} {F : Type*} (v : Fin 4 → ℝ) (φ : PointTuple n → F) (x : PointTuple n) : actOnFun (UpperHalfTensors.translateMotion v) φ x = φ fun i => x i - v := by simp [actOnFun, RigidMotion.invFun, UpperHalfTensors.translateMotion]
def smoothSupportedIn (O : Set (Fin 4 → ℝ)) : Set SeparatedTuples.SepTuple := {X | X ∈ SeparatedTuples.supportedIn O ∧ ∀ f ∈ X.1, f ∈ smoothCompactSupp O}
def IsMotionInvariant (σ : TestSpaces.SepTuple → ℝ) (r : RigidMotion) : Prop := ∀ X : TestSpaces.SepTuple, σ (UpperHalfTensors.actOnSTuple r X) = σ X
def linearExtension (σ : TestSpaces.SepTuple → ℝ) : SeparatedTuples.FormalSpan →ₗ[ℂ] ℂ := SeparatedTuples.linearExtend fun X => ((σ (TupleLists.ofList X) : ℝ) : ℂ)
end YangMills.Construction.WightmanReconstruction  end  section  open MeasureTheory  namespace YangMills.Construction.TestSpaces.Elementary  variable {n : ℕ}  section Derivatives  variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
open ConfigSpace.SchwartzOps in
theorem multiDeriv_zero_idx (g : PointTuple n → F) : multiDeriv (0 : MultiIdx4 n) g = g := by
  rw [multiDeriv_eq_foldr, (show indexList (0 : MultiIdx4 n) = [] from List.length_eq_zero_iff.mp (by
    rw [length_indexList]
    simp [ConfigSpace.MultiIndex.order])), List.foldr_nil]
theorem multiDeriv_zero_fun (α : MultiIdx4 n) : multiDeriv α (fun _ : PointTuple n => (0 : F)) = fun _ => 0 := by simpa using (multiDeriv_clm_comp (0 : F →L[ℝ] F) (g := fun _ : PointTuple n => (0 : F)) contDiff_const α :)
theorem multiDeriv_eq_zero_of_not_mem {g : PointTuple n → F} {T : Set (PointTuple n)} (hT : IsClosed T) (hv : ∀ x, x ∉ T → g x = 0) (α : MultiIdx4 n) : ∀ x, x ∉ T → multiDeriv α g x = 0 := fun x hx => by have h : g =ᶠ[nhds x] (fun _ => 0) := Filter.eventually_of_mem (hT.isOpen_compl.mem_nhds hx) hv; have he := multiDeriv_induction (fun f f' => f =ᶠ[nhds x] f') (fun i μ _ _ e => e.eventuallyEq_nhds.mono fun _ hy => hy.lineDeriv_eq) α h; exact he.self_of_nhds.trans (congrFun (multiDeriv_zero_fun α) _)
end Derivatives
-- Operations
theorem contDiff_linComb (c c' : ℂ) {φ φ' : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') : ContDiff ℝ ∞ (linComb c φ c' φ') := (contDiff_const.mul hφ).add (contDiff_const.mul hφ')
theorem weightedSeminorm_mono (φ : PointTuple n → ℂ) {k k' : ℕ} (hk : k ≤ k') : weightedSeminorm k φ ≤ weightedSeminorm k' φ := iSup_le fun x => iSup_le fun α => iSup_le fun hα => by refine le_trans (ENNReal.ofReal_le_ofReal ?_) (weightedTerm_le_seminorm k' φ x α (hα.trans hk)); exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (tupleNorm x)]) (by linarith [(show (k : ℝ) ≤ k' by exact_mod_cast hk)])) (norm_nonneg _)
theorem weightedSeminorm_linComb_le (c c' : ℂ) {φ φ' : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') (k : ℕ) : weightedSeminorm k (linComb c φ c' φ') ≤ ENNReal.ofReal ‖c‖ * weightedSeminorm k φ + ENNReal.ofReal ‖c'‖ * weightedSeminorm k φ' := iSup_le fun x => iSup_le fun α => iSup_le fun hα => by let w := (1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2); have hw : 0 ≤ w := (by unfold w; positivity); have bound (d : ℂ) (g : PointTuple n → ℂ) : ENNReal.ofReal (w * ‖d * multiDeriv α g x‖) ≤ ENNReal.ofReal ‖d‖ * weightedSeminorm k g := (by rw [norm_mul, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg _)]; exact mul_le_mul' le_rfl (weightedTerm_le_seminorm k g x α hα)); rw [multiDeriv_linComb c c' hφ hφ' α]; refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw)).trans ?_; rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]; exact add_le_add (bound c φ) (bound c' φ')
theorem linComb_mem_schwartzSet (c c' : ℂ) {φ φ' : PointTuple n → ℂ} (hφ : φ ∈ schwartzSet n) (hφ' : φ' ∈ schwartzSet n) : linComb c φ c' φ' ∈ schwartzSet n := ⟨contDiff_linComb c c' hφ.1 hφ'.1, fun k hk => by
  refine (weightedSeminorm_linComb_le c c' hφ.1 hφ'.1 k).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.2 k hk), ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ'.2 k hk)⟩⟩
theorem vanishesToInfiniteOrderOff_of_multiDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : PointTuple n → F} {V : Set (PointTuple n)} (hs : ContDiff ℝ ∞ ψ) (hV : IsOpen V) (h : ∀ x ∈ Vᶜ, ∀ α : MultiIdx4 n, multiDeriv α ψ x = 0) : VanishesToInfiniteOrderOff ψ V := ⟨hs, hV, fun x hx => ⟨hs, by simpa [multiDeriv_zero_idx] using h x hx 0, h x hx⟩⟩
theorem linComb_vanishesToInfiniteOrderOff (c c' : ℂ) {φ φ' : PointTuple n → ℂ} {V : Set (PointTuple n)} (hφ : VanishesToInfiniteOrderOff φ V) (hφ' : VanishesToInfiniteOrderOff φ' V) : VanishesToInfiniteOrderOff (linComb c φ c' φ') V := by refine vanishesToInfiniteOrderOff_of_multiDeriv (contDiff_linComb c c' hφ.1 hφ'.1) hφ.2.1 fun x hx α => ?_; rw [multiDeriv_linComb c c' hφ.1 hφ'.1 α]; simp [(hφ.2.2 x hx).2.2 α, (hφ'.2.2 x hx).2.2 α]
def schwartzSubmodule {V : Set (PointTuple n)} (hV : IsOpen V) : Submodule ℂ (PointTuple n → ℂ) := by
  refine { carrier := {φ | φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ V}
           add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩; have e : a + b = linComb 1 a 1 b := funext fun x => by simp [linComb]
    exact e.symm ▸ ⟨linComb_mem_schwartzSet 1 1 ha hb, linComb_vanishesToInfiniteOrderOff 1 1 hfa hfb⟩
  · have hz (α : MultiIdx4 n) : multiDeriv α (0 : PointTuple n → ℂ) = fun _ => 0 := multiDeriv_zero_fun α; refine ⟨⟨contDiff_const, fun k _ => ?_⟩, ?_⟩
    · { exact (show weightedSeminorm k (0 : PointTuple n → ℂ) = 0 by simp [weightedSeminorm, hz]).symm ▸ ENNReal.zero_lt_top }; · { exact vanishesToInfiniteOrderOff_of_multiDeriv contDiff_const hV fun x _ α => by rw [hz α] }
  · rintro c a ⟨ha, hfa⟩; have e : c • a = linComb c a 0 a := funext fun x => by simp [linComb]
    exact e.symm ▸ ⟨linComb_mem_schwartzSet c 0 ha ha, linComb_vanishesToInfiniteOrderOff c 0 hfa hfa⟩
theorem mem_flatSchwartzSet_of_subset {φ : PointTuple n → ℂ} {V : Set (PointTuple n)} (hV : V ⊆ distinctLocus n) (hφ : φ ∈ schwartzSet n) (hf : VanishesToInfiniteOrderOff φ V) : φ ∈ flatSchwartzSet n := ⟨hφ, fun α x hx => (hf.2.2 x fun hxV => hx (hV hxV)).2.2 α⟩
theorem flatSchwartzSet_eq (n : ℕ) : flatSchwartzSet n = {φ | φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ (distinctLocus n)} := by ext φ; exact ⟨fun ⟨hφ, hz⟩ => ⟨hφ, vanishesToInfiniteOrderOff_of_multiDeriv hφ.1 ConfigSpace.isOpen_distinctArgs fun x hx α => hz α x hx⟩, (fun ⟨hφ, hf⟩ => mem_flatSchwartzSet_of_subset subset_rfl hφ hf)⟩
def flatSubmodule (n : ℕ) : Submodule ℂ (PointTuple n → ℂ) := (schwartzSubmodule (V := distinctLocus n) ConfigSpace.isOpen_distinctArgs).copy (flatSchwartzSet n) (flatSchwartzSet_eq n)
section CompactSupport  variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem derivSupNorm_lt_top {φ : PointTuple n → F} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (p : ℕ) : derivSupNorm p φ < ⊤ := by choose C hC using (fun (α : MultiIdx4 n) => show ∃ C : ℝ, ∀ x, ‖multiDeriv α φ x‖ ≤ C by exact (contDiff_multiDeriv α hs).continuous.bounded_above_of_compact_support (HasCompactSupport.intro hc.isCompact (multiDeriv_eq_zero_of_not_mem (g := φ) (isClosed_tsupport φ) (fun x hx => image_eq_zero_of_notMem_tsupport hx) α) : HasCompactSupport (multiDeriv α φ))); obtain ⟨M, hM⟩ := ((finite_setOf_idxOrder_le n p).image C).bddAbove; refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top; exact iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal ((hC α x).trans (hM ⟨α, hα, rfl⟩))
theorem weightedSeminorm_le_of_closedBall {φ : PointTuple n → F} {ρ : ℝ} (hv : ∀ x, x ∉ {x : PointTuple n | tupleNorm x ≤ ρ} → φ x = 0) (k : ℕ) : weightedSeminorm k φ ≤ ENNReal.ofReal ((1 + ρ ^ 2) ^ ((k : ℝ) / 2)) * derivSupNorm k φ := by
  have hT : IsClosed {x : PointTuple n | tupleNorm x ≤ ρ} := isClosed_le SchwartzTruncation.continuous_tupleNorm continuous_const; refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
  open Classical in exact if hx : x ∈ {x : PointTuple n | tupleNorm x ≤ ρ} then (by have hx' : tupleNorm x ≤ ρ := hx; have hnn : 0 ≤ tupleNorm x := Real.sqrt_nonneg _; have hW : (1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) ≤ (1 + ρ ^ 2) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hnn hx' 2)) (by positivity); rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal hW) (le_iSup_of_le x (le_iSup_of_le α (le_iSup_of_le hα le_rfl)))) else (multiDeriv_eq_zero_of_not_mem (g := φ) hT hv α x hx).symm ▸ (by simp)
end CompactSupport
theorem smoothCompactSupp_facts {V : Set (PointTuple n)} (hV : IsOpen V) {φ : PointTuple n → ℂ} (hφ : φ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ))) : φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ V ∧ (∀ p : ℕ, derivSupNorm p φ < ⊤) := by
  obtain ⟨hs, hc, hsub⟩ := hφ; have hfin := derivSupNorm_lt_top hs hc; refine ⟨⟨hs, fun k _ => (by obtain ⟨C, hC⟩ := (hc.isCompact.image SchwartzTruncation.continuous_tupleNorm).bddAbove; have hv (x) (hx : x ∉ {x : PointTuple n | tupleNorm x ≤ C}) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hxt => hx (hC ⟨x, hxt, rfl⟩); exact (weightedSeminorm_le_of_closedBall (φ := φ) hv k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin k)))⟩, ?_, hfin⟩
  · exact vanishesToInfiniteOrderOff_of_multiDeriv hs hV fun x hx α => multiDeriv_eq_zero_of_not_mem (g := φ) (isClosed_tsupport φ)
        (fun y hy => image_eq_zero_of_notMem_tsupport hy) α x fun hxt => hx (hsub hxt)
-- Tuples
theorem isOpen_setPower {O : Set (Fin 4 → ℝ)} (hO : IsOpen O) : IsOpen (setPower O : Set (PointTuple n)) := isOpen_set_pi Set.finite_univ fun _ _ => hO
theorem tensorProd_mem_smoothCompactSupp {O : Set (Fin 4 → ℝ)} {f : Fin n → (Fin 4 → ℝ) → ℝ} (hf : f ∈ disjointSupportTuples O n) (hs : HasSmoothComponents O f) : tensorProd f ∈ (smoothCompactSupp (setPower O ∩ TestFunctions.injectiveTuples (Fin 4 → ℝ) n) : Set (PointTuple n → ℝ)) := by set C : Set (PointTuple n) := Set.pi Set.univ fun i => tsupport (f i) with hCdef; have hC : IsCompact C := isCompact_univ_pi fun i => (hs i).2.1; have hsub : tsupport (tensorProd f) ⊆ C := closure_minimal (fun x hx i _ => subset_tsupport _ fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)) hC.isClosed; refine ⟨contDiff_prod fun i _ => (hs i).1.comp (contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) i), hC.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans (@fun x hx => ?_)⟩; · refine ⟨fun i _ => (hs i).2.2 (hx i (Set.mem_univ i)), fun ⦃i⦄ ⦃j⦄ hij => ?_⟩; by_contra hne; exact Set.disjoint_left.1 (hf.2 hne) (hx i (Set.mem_univ i)) (hij ▸ hx j (Set.mem_univ j))
theorem subtupleTensorFacts (n : ℕ) (O : Set (Fin 4 → ℝ)) (hO : IsOpen O) (f : Fin n → (Fin 4 → ℝ) → ℝ) (hf : f ∈ disjointSupportTuples O n) (hs : HasSmoothComponents O f) : tensorProdComplex f ∈ flatSchwartzSet n ∧ (O = upperHalfSpace → VanishesToInfiniteOrderOff (tensorProdComplex f) (positiveTimeLocus n)) := by
  have h := tensorProd_mem_smoothCompactSupp hf hs; obtain ⟨h1, h2, -⟩ := smoothCompactSupp_facts ((isOpen_setPower (n := n) hO).inter ConfigSpace.isOpen_distinctArgs) (φ := tensorProdComplex f) ⟨Complex.ofRealCLM.contDiff.comp h.1, h.2.1.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero, (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero (tensorProd f)).trans h.2.2⟩; refine ⟨mem_flatSchwartzSet_of_subset Set.inter_subset_right h1 h2, ?_⟩; rintro rfl
  exact vanishesToInfiniteOrderOff_of_multiDeriv h1.1 ConfigSpace.isOpen_posTimeSet
    fun x hx => (h2.2.2 x (fun h => hx ⟨h.2, fun i => h.1 i (Set.mem_univ i)⟩)).2.2
-- Constant
noncomputable def weightIntegrand (k : ℕ) (u : Fin 4 → ℝ) : ℝ := (1 + TorusMetric.euclidNormVec u ^ 2) ^ (-(k : ℝ) / 2)
theorem one_le_one_add_euclidNormVec_sq (u : Fin 4 → ℝ) : 1 ≤ 1 + TorusMetric.euclidNormVec u ^ 2 := by nlinarith [sq_nonneg (TorusMetric.euclidNormVec u)]
theorem continuous_weightIntegrand (k : ℕ) : Continuous (weightIntegrand k) := by exact Continuous.rpow_const (by have := SeparatedTuples.continuous_euclidNormVec; fun_prop) fun u => Or.inl ((lt_of_lt_of_le one_pos (one_le_one_add_euclidNormVec_sq u)).ne')
theorem weightIntegrand_pos (k : ℕ) (u : Fin 4 → ℝ) : 0 < weightIntegrand k u := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_one_add_euclidNormVec_sq u)) _
theorem integrable_weightIntegrand (k : ℕ) (hk : 4 < k) : Integrable (weightIntegrand k) := by
  refine (show Integrable (fun u : Fin 4 → ℝ => (1 + ‖u‖ ^ 2) ^ (-(k : ℝ) / 2)) from integrable_rpow_neg_one_add_norm_sq (r := (k : ℝ)) (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact_mod_cast hk)).mono_nonneg (continuous_weightIntegrand k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (weightIntegrand_pos k u).le) (Filter.Eventually.of_forall fun u => ?_)
  unfold weightIntegrand; exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg u) (SeparatedTuplesR4.norm_le_euclidNormVec u) 2)) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
end YangMills.Construction.TestSpaces.Elementary  end  end  noncomputable section  open scoped ComplexConjugate Classical ENNReal ContDiff  namespace YangMills.Construction.TestSpaces
/-- Evaluation on the empty configuration satisfies the same estimates as the other degrees. Use the same tensor and operator bounds for all of them. -/ def BoundedDegree (S : SepTuple → ℝ) (n : ℕ) (T : flatSchwartzSet n → ℂ) (k : ℕ) (c : ℝ) : Prop := IsCLinearOnFlat T ∧ 0 < k ∧ 0 ≤ c ∧ (∀ f : flatSchwartzSet n, ENNReal.ofReal ‖T f‖ ≤ ENNReal.ofReal c * weightedSeminorm k f.1) ∧ ∀ X : SepTupleOfCard n, HasSmoothComponents Set.univ X.1 → ∀ h : tensorProdComplex X.1 ∈ flatSchwartzSet n, T ⟨_, h⟩ = S ⟨n, X⟩
def IsBoundedExtensionFamily (S : SepTuple → ℝ) (T : (n : ℕ) → flatSchwartzSet n → ℂ) (k : ℕ → ℕ) (c : ℕ → ℝ) : Prop := ∀ n, BoundedDegree S n (T n) (k n) (c n)
theorem bounds_of_schwinger_family {σ : SepTuple → ℝ} {T : (n : ℕ) → flatSchwartzSet n → ℂ} (hσ : IsSepFunctional σ) (hS : IsSchwingerFamily σ T) : ∃ (k : ℕ → ℕ) (c : ℕ → ℝ), IsBoundedExtensionFamily σ T k c := by
  have hex (n : ℕ) : ∃ k c, BoundedDegree σ n (T n) k c := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1,1,by intro a b f g h e; simp only [hS.2, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul],one_pos,zero_le_one,?_,?_⟩
      · intro f; rw [hS.2, ENNReal.ofReal_one, one_mul]
        simpa only [Elementary.multiDeriv_zero_idx, tupleNorm_of_fin_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.one_rpow, one_mul] using
          Elementary.weightedTerm_le_seminorm 1 f.1 (fun i => i.elim0) 0 (by simp [idxOrder])
      · intro X _ h; rw [hS.2, (sepTuple_ext X sepTupleNil.2 rfl fun i => i.elim0 : (⟨0, X⟩ : SepTuple) = sepTupleNil), hσ.1]; simp [tensorProdComplex, tensorProd]
    · obtain ⟨hlin, ⟨k,c,hk,hc,hb⟩, hX⟩ := hS.1 n hn; exact ⟨k,c,hlin,hk,hc,hb,hX⟩
  choose k c h using hex; exact ⟨k,c,h⟩
def SepTupleInvariant (S : SepTuple → ℝ) (n : ℕ) (g : Motions.RigidMotion) : Prop := ∀ F G : SepTupleOfCard n, HasSmoothComponents Set.univ F.1 → G.1 = Motions.actOnTuple g F.1 → S ⟨n, G⟩ = S ⟨n, F⟩
def SepTupleSymmetric (S : SepTuple → ℝ) (n : ℕ) : Prop := ∀ (π : Equiv.Perm (Fin n)) (F G : SepTupleOfCard n), HasSmoothComponents Set.univ F.1 → (G.1 = fun i => F.1 (π i)) → S ⟨n, G⟩ = S ⟨n, F⟩
abbrev UpperSepTuple : Type := Σ q, disjointSupportTuples upperHalfSpace q
def SepTupleReflectionPositive (S : SepTuple → ℝ) : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (F : ι → UpperSepTuple) (G : ∀ i j, SepTupleOfCard ((F i).1 + (F j).1)), (∀ i, HasSmoothComponents upperHalfSpace (F i).2.1) → (∀ i j, (G i j).1 = Motions.concatTuple (Motions.reflectTuple (F i).2.1) (F j).2.1) → (∑ i, ∑ j, conj (a i) * a j * (S ⟨_, G i j⟩ : ℂ)).im = 0 ∧ 0 ≤ (∑ i, ∑ j, conj (a i) * a j * (S ⟨_, G i j⟩ : ℂ)).re
def SchwingerPropertiesTransfer : Prop := ∀ (S : SepTuple → ℝ) (L : (n : ℕ) → flatSchwartzSet n → ℂ) (m : ℕ → ℕ) (C : ℕ → ℝ), IsBoundedExtensionFamily S L m C → (∀ n, 1 ≤ n → ∀ f : flatSchwartzSet n, (∀ g : Motions.RigidMotion, SepTupleInvariant S n g → ∃ hf : Motions.actOnFun g f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = L n f) ∧ (SepTupleSymmetric S n → ∀ π : Equiv.Perm (Fin n), ∃ hf : Motions.permuteArgs π f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = L n f) ∧ (SepTupleInvariant S n Motions.RigidMotion.timeReflection → ∃ hf : Motions.reflectConj f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = conj (L n f)))
variable {n : ℕ}
def IsBoundedByWeighted (c : ℝ) (k : ℕ) (T : flatSchwartzSet n → ℂ) : Prop := ∀ φ : flatSchwartzSet n, ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * weightedSeminorm k φ.1
namespace DensityTransfer
theorem norm_apply_le_of_bounded {c ε : ℝ} {k : ℕ} {T : flatSchwartzSet n → ℂ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hT : IsBoundedByWeighted c k T) (φ : flatSchwartzSet n) (hφ : weightedSeminorm k φ.1 ≤ ENNReal.ofReal ε) : ‖T φ‖ ≤ c * ε := by have hle : ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * ENNReal.ofReal ε := (hT φ).trans (by gcongr); rw [← ENNReal.ofReal_mul hc] at hle; exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hε)).1 hle
end DensityTransfer
def IsCLinearOnFlat.toLinearMap {T : flatSchwartzSet n → ℂ} (hT : IsCLinearOnFlat T) : Elementary.flatSubmodule n →ₗ[ℂ] ℂ where
  toFun := T
  map_add' := fun u v => by simpa using hT 1 1 u v (u + v : Elementary.flatSubmodule n) (by simp)
  map_smul' := fun a u => by simpa using hT a 0 u u (a • u : Elementary.flatSubmodule n) (by simp)
/-- The same finite linear combination can be evaluated by every linear functional on the flat tests. This applies both to density and to positivity. -/ theorem flat_sum_eval {ι : Type*} (s : Finset ι) (a : ι → ℂ) (g : ι → PointTuple n → ℂ) (hg : ∀ i, g i ∈ flatSchwartzSet n) : ∃ hs : (∑ i ∈ s, a i • g i) ∈ flatSchwartzSet n, ∀ T : flatSchwartzSet n → ℂ, IsCLinearOnFlat T → T ⟨_, hs⟩ = ∑ i ∈ s, a i * T ⟨g i, hg i⟩ := by let W := Elementary.flatSubmodule n; let x (i) : W := ⟨g i, hg i⟩; have hs : (∑ i ∈ s, a i • g i) ∈ flatSchwartzSet n := W.sum_mem fun i _ => W.smul_mem _ (hg i); refine ⟨hs, fun T hT => ?_⟩; let L := hT.toLinearMap; rw [(show T ⟨_, hs⟩ = L (∑ i ∈ s, a i • x i) from congrArg T (Subtype.ext (by simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, x]))), map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul L (a i) (x i)
def EqOnSmoothTensors (T₁ T₂ : flatSchwartzSet n → ℂ) : Prop := ∀ X : SepTupleOfCard n, HasSmoothComponents Set.univ X.1 → ∀ h : tensorProdComplex X.1 ∈ flatSchwartzSet n, T₁ ⟨_, h⟩ = T₂ ⟨_, h⟩
def DensityTransfer.Statement : Prop := (∀ n k : ℕ, 0 < n → 0 < k → ∀ T₁ T₂ : flatSchwartzSet n → ℂ, IsCLinearOnFlat T₁ → IsCLinearOnFlat T₂ → (∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ IsBoundedByWeighted c₁ k T₁ ∧ IsBoundedByWeighted c₂ k T₂) → EqOnSmoothTensors T₁ T₂ → T₁ = T₂)
end YangMills.Construction.TestSpaces  namespace YangMills.Construction.TestSpaces.SchwartzPassage  open TestFunctionOps TestSpaceFacts Motions
theorem mem_flatSchwartzSet_of_fin_zero (g : PointTuple 0 → ℂ) : g ∈ flatSchwartzSet 0 := by
  have hs : ContDiff ℝ ∞ g := (show g = fun _ => g 0 from funext fun x => congrArg g (Subsingleton.elim _ _)).symm ▸ contDiff_const; refine ⟨⟨hs, fun k _ => ?_⟩, fun α x hx => ?_⟩
  · refine lt_of_le_of_lt (iSup_le fun x => iSup_le fun α => iSup_le fun _ => ?_) (ENNReal.ofReal_lt_top (r := ‖g 0‖)); rw [tupleNorm_of_fin_zero, Subsingleton.elim x 0]; simp [multiDeriv]
  · exact match (mem_diagonalLocus_iff x).1 hx with | ⟨i, _⟩ => i.elim0
def IsPositiveTimeTest (q : ℕ) (a : PointTuple q → ℂ) : Prop := a ∈ schwartzSet q ∧ VanishesToInfiniteOrderOff a (positiveTimeLocus q)
theorem positiveTimeTest_zero (a : PointTuple 0 → ℂ) : IsPositiveTimeTest 0 a := by have h := (mem_flatSchwartzSet_of_fin_zero a).1; have hU : positiveTimeLocus 0 = Set.univ := Set.eq_univ_of_forall fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩; unfold IsPositiveTimeTest; exact hU.symm ▸ ⟨h, h.1, isOpen_univ, fun x hx => (hx (Set.mem_univ x)).elim⟩
def positiveTimeSubmodule (q : ℕ) : Submodule ℂ (PointTuple q → ℂ) := Elementary.schwartzSubmodule (V := positiveTimeLocus q) ConfigSpace.isOpen_posTimeSet
theorem tensorFun_of_left_fin_zero {q' : ℕ} {P : ∀ m, (PointTuple m → ℂ) → Prop} (a : PointTuple 0 → ℂ) (b : PointTuple q' → ℂ) (h : P q' (scalarTensorLeft (a 0) b)) : P (0 + q') (tensorFun a b) := by
  have key (m : ℕ) (hm : m = q') (g : PointTuple m → ℂ)
      (hg : ∀ y : PointTuple q', g (fun i => y (Fin.cast hm i)) = a 0 * b y) : P m g := by subst hm; exact (funext fun y => hg y : g = scalarTensorLeft (a 0) b) ▸ h
  refine key _ (Nat.zero_add q') _ fun y => ?_
  show a _ * b _ = _; rw [Subsingleton.elim (leftPart (q := 0) (q' := q') _) 0]
  congr 2; funext j; simp only [rightPart]; congr 1
  ext; simp
theorem reflectConj_tensorFun_mem_and_le (hD : TestSpaceFacts.Statement) {q q' : ℕ} {a : PointTuple q → ℂ} {b : PointTuple q' → ℂ} (ha : IsPositiveTimeTest q a) (hb : IsPositiveTimeTest q' b) : tensorFun (reflectConj a) b ∈ flatSchwartzSet (q + q') ∧ ∀ K : ℕ, 0 < K → weightedSeminorm K (tensorFun (reflectConj a) b) ≤ weightedSeminorm K a * weightedSeminorm K b := by have hs : reflectConj a ∈ schwartzSet q := (by simpa only [reflectConj_eq_comp] using! comp_mem_schwartzSet ha.1 affineControl_timeReflection); refine ⟨hD.2.1 q q' _ hs _ hb.1 (vanishesOff_reflectConj ha.2) hb.2, fun K _ => (hD.1 q q' K _ _).trans (mul_le_mul' ?_ le_rfl)⟩; rw [reflectConj_eq_comp]; simpa using weightedSeminorm_comp_le ha.1.1 affineControl_timeReflection K
theorem tensorCombination_eq_sum {n m : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) : tensorCombination c f = ∑ ι, c ι • tensorProdComplex (f ι) := funext fun x => by simp [tensorCombination, tensorProdComplex, Finset.sum_apply]
theorem tensorFun_reflectConj_tensorCombination {q q' m m' : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin q → (Fin 4 → ℝ) → ℝ) (c' : Fin m' → ℂ) (f' : Fin m' → Fin q' → (Fin 4 → ℝ) → ℝ) : tensorFun (reflectConj (tensorCombination c f)) (tensorCombination c' f') = ∑ p : Fin m × Fin m', (conj (c p.1) * c' p.2) • tensorProdComplex (concatTuple (reflectTuple (f p.1)) (f' p.2)) := funext fun z => by simp only [← tensorFun_across, tensorCombination_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorFun, reflectConj, map_sum, map_mul, Finset.sum_mul_sum, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem isOpen_upperHalfSpace : IsOpen upperHalfSpace := isOpen_lt continuous_const (continuous_apply 3)
theorem tensorProdComplex_mem_flatSchwartzSet {n : ℕ} {f : Fin n → (Fin 4 → ℝ) → ℝ} (hf : f ∈ disjointSupportTuples Set.univ n) (hs : HasSmoothComponents Set.univ f) : tensorProdComplex f ∈ flatSchwartzSet n := by exact (Elementary.subtupleTensorFacts n Set.univ isOpen_univ f hf hs).1
theorem tensorCombination_positiveTimeTest {q m : ℕ} (b : Fin m → ℂ) {f : Fin m → Fin q → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, f i ∈ disjointSupportTuples upperHalfSpace q ∧ HasSmoothComponents upperHalfSpace (f i)) : IsPositiveTimeTest q (tensorCombination b f) := by let W := positiveTimeSubmodule q; rw [tensorCombination_eq_sum]; refine W.sum_mem fun i _ => W.smul_mem _ ?_; have h := Elementary.subtupleTensorFacts q upperHalfSpace isOpen_upperHalfSpace (f i) (hf i).1 (hf i).2; exact ⟨h.1.1, h.2 rfl⟩
def extendByZero (T : (n : ℕ) → flatSchwartzSet n → ℂ) (n : ℕ) (g : PointTuple n → ℂ) : ℂ := if h : g ∈ flatSchwartzSet n then T n ⟨g, h⟩ else 0
section Functionals  variable {σ : SepTuple → ℝ} {T : (n : ℕ) → flatSchwartzSet n → ℂ} {k : ℕ → ℕ} {c : ℕ → ℝ}
theorem extendByZero_of_mem {n : ℕ} {g : PointTuple n → ℂ} (h : g ∈ flatSchwartzSet n) : SchwartzPassage.extendByZero T n g = T n ⟨g, h⟩ := dif_pos h
theorem extendByZero_sub (hT : IsBoundedExtensionFamily σ T k c) {n : ℕ} {g h : PointTuple n → ℂ} (hg : g ∈ flatSchwartzSet n) (hh : h ∈ flatSchwartzSet n) : SchwartzPassage.extendByZero T n (g - h) = SchwartzPassage.extendByZero T n g - SchwartzPassage.extendByZero T n h := by rw [extendByZero_of_mem (show g - h ∈ flatSchwartzSet n from (Elementary.flatSubmodule n).sub_mem hg hh), extendByZero_of_mem hg, extendByZero_of_mem hh]; exact map_sub (hT n).1.toLinearMap ⟨g, hg⟩ ⟨h, hh⟩
theorem norm_extendByZero_le (hT : IsBoundedExtensionFamily σ T k c) {n : ℕ} {g : PointTuple n → ℂ} (hg : g ∈ flatSchwartzSet n) {B : ℝ} (hB : 0 ≤ B) (h : weightedSeminorm (k n) g ≤ ENNReal.ofReal B) : ‖SchwartzPassage.extendByZero T n g‖ ≤ c n * B := by obtain ⟨-, -, hc, hb, -⟩ := hT n; rw [extendByZero_of_mem hg]; exact DensityTransfer.norm_apply_le_of_bounded hc hB hb ⟨_, hg⟩ h
theorem eq_comp_of_preserves_tensors (hTr : DensityTransfer.Statement) (hT : IsBoundedExtensionFamily σ T k c) {n : ℕ} (hn : 0 < n) (ρ : ℂ →+* ℂ) (hinv : Function.Involutive ρ) (hnorm : ∀ z : ℂ, ‖ρ z‖ = ‖z‖) (hreal : ∀ r : ℝ, ρ r = r) (A : (PointTuple n → ℂ) → PointTuple n → ℂ) (hkeep : ∀ ψ ∈ flatSchwartzSet n, A ψ ∈ flatSchwartzSet n) (hlin : ∀ ψ₁ ∈ flatSchwartzSet n, ∀ ψ₂ ∈ flatSchwartzSet n, ∀ a b : ℂ, A (a • ψ₁ + b • ψ₂) = ρ a • A ψ₁ + ρ b • A ψ₂) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ ψ ∈ flatSchwartzSet n, weightedSeminorm (k n) (A ψ) ≤ ENNReal.ofReal C * weightedSeminorm (k n) ψ) (hagree : ∀ X : SepTupleOfCard n, HasSmoothComponents Set.univ X.1 → ∃ Y : SepTupleOfCard n, HasSmoothComponents Set.univ Y.1 ∧ A (tensorProdComplex X.1) = tensorProdComplex Y.1 ∧ σ ⟨n, Y⟩ = σ ⟨n, X⟩) (φ : flatSchwartzSet n) : ∃ h : A φ.1 ∈ flatSchwartzSet n, T n ⟨_, h⟩ = ρ (T n φ) := by
  obtain ⟨hlinT, hk, hc, hb, htens⟩ := hT n; let T₂ : flatSchwartzSet n → ℂ := fun ψ => ρ (T n ⟨A ψ.1, hkeep _ ψ.2⟩); have hlin₂ : IsCLinearOnFlat T₂ := fun a b ψ₁ ψ₂ χ hχ => by simp only [T₂, (hlinT (ρ a) (ρ b) ⟨_, hkeep _ ψ₁.2⟩ ⟨_, hkeep _ ψ₂.2⟩ ⟨_, hkeep _ χ.2⟩ (show A χ.1 = ρ a • A ψ₁.1 + ρ b • A ψ₂.1 from (congrArg A hχ).trans (hlin _ ψ₁.2 _ ψ₂.2 a b))), map_add, map_mul, hinv a, hinv b]
  have hb₂ : IsBoundedByWeighted (c n * C) (k n) T₂ := fun ψ => by unfold T₂; rw [hnorm]; refine (hb ⟨_, hkeep _ ψ.2⟩).trans ?_; rw [ENNReal.ofReal_mul hc, mul_assoc]; have h := hbound _ ψ.2; gcongr
  have hag : EqOnSmoothTensors (T n) T₂ := fun X hs h => by obtain ⟨Y, hY, e, hσY⟩ := hagree X hs; have hYm : tensorProdComplex Y.1 ∈ flatSchwartzSet n := e ▸ hkeep _ h; rw [(show T₂ ⟨_, h⟩ = ρ (T n ⟨_, hYm⟩) from congrArg ρ (congrArg (T n) (Subtype.ext e))), htens X hs h, htens Y hY hYm, hσY, hreal]
  have h := hTr n (k n) hn hk (T n) T₂ hlinT hlin₂ ⟨c n, c n * C, hc, mul_nonneg hc hC, hb, hb₂⟩ hag; exact ⟨hkeep _ φ.2, (hinv (T n ⟨_, hkeep _ φ.2⟩)).symm.trans (congrArg ρ (congrFun h φ).symm)⟩
theorem exists_tensorCombination_close (hD : TestSpaceFacts.Statement) {q : ℕ} {a : PointTuple q → ℂ} (ha : IsPositiveTimeTest q a) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (b : Fin m → ℂ) (f : Fin m → Fin q → (Fin 4 → ℝ) → ℝ), (∀ ι, f ι ∈ disjointSupportTuples upperHalfSpace q ∧ HasSmoothComponents upperHalfSpace (f ι)) ∧ weightedSeminorm K (a - tensorCombination b f) ≤ ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have e : tensorCombination (fun _ : Fin 1 => a 0) (fun _ i => i.elim0) = a := funext fun x => by exact (show a x = a 0 from congrArg a (Subsingleton.elim _ _)).symm ▸ (by simp [tensorCombination, tensorProd])
    refine ⟨1, fun _ => a 0, fun _ i => i.elim0, fun _ => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, ?_⟩; rw [e, sub_self]; exact iSup_le fun x => iSup_le fun α => iSup_le fun _ => by simp [multiDeriv]
  · exact (hD.2.2.2 q K hq hK).2 a ha.1 ha.2 ε hε
theorem pairing_tensorCombinations (hT : IsBoundedExtensionFamily σ T k c) {p q m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) {X : Fin m → Fin p → (Fin 4 → ℝ) → ℝ} {Y : Fin n → Fin q → (Fin 4 → ℝ) → ℝ} (hc : ∀ i j, ReflectedProduct (X i) (Y j)) : SchwartzPassage.extendByZero T (p + q) (tensorFun (reflectConj (tensorCombination a X)) (tensorCombination b Y)) = ∑ i, ∑ j, conj (a i) * b j * (σ ⟨p + q, ⟨_, (hc i j).1⟩⟩ : ℂ) := by obtain ⟨hs, eval⟩ := flat_sum_eval (Finset.univ : Finset (Fin m × Fin n)) (fun ij => conj (a ij.1) * b ij.2) (fun ij => tensorProdComplex (concatTuple (reflectTuple (X ij.1)) (Y ij.2))) (fun ij => tensorProdComplex_mem_flatSchwartzSet (hc ij.1 ij.2).1 (hc ij.1 ij.2).2); rw [tensorFun_reflectConj_tensorCombination, extendByZero_of_mem hs, eval (T (p + q)) (hT (p + q)).1, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; exact congrArg _ ((hT (p + q)).2.2.2.2 ⟨_, (hc i j).1⟩ (hc i j).2 (tensorProdComplex_mem_flatSchwartzSet (hc i j).1 (hc i j).2))
open Filter Topology in
theorem finite_positive (hD : TestSpaceFacts.Statement) (hT : IsBoundedExtensionFamily σ T k c) (hpos : SepTupleReflectionPositive σ) {I : Type} [Fintype I] (d : I → ℕ) (φ : ∀ q, PointTuple (d q) → ℂ) (hadm : ∀ q, IsPositiveTimeTest (d q) (φ q)) : (∑ q, ∑ q', SchwartzPassage.extendByZero T (d q + d q') (tensorFun (reflectConj (φ q)) (φ q'))).im = 0 ∧ 0 ≤ (∑ q, ∑ q', SchwartzPassage.extendByZero T (d q + d q') (tensorFun (reflectConj (φ q)) (φ q'))).re := by
  obtain ⟨L, hL⟩ := (Set.finite_range fun p : I × I => k (d p.1 + d p.2)).bddAbove; let K := L + 1; have hK : 0 < K := Nat.succ_pos _; have hkK (i j : I) : k (d i + d j) ≤ K := Nat.le_succ_of_le (hL ⟨(i, j), rfl⟩); let A (q : I) := (weightedSeminorm K (φ q)).toReal; have hA (q : I) : weightedSeminorm K (φ q) ≤ ENNReal.ofReal (A q) := (ENNReal.ofReal_toReal ((hadm q).1.2 K hK).ne).ge; have hA₀ (q : I) : 0 ≤ A q := ENNReal.toReal_nonneg; let ε (n : ℕ) := 1 / ((n : ℝ) + 1); have he (n) : 0 < ε n := (by unfold ε; positivity); have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m b f hf hclose using fun (n : ℕ) (q : I) => exists_tensorCombination_close hD (hadm q) hK (he n); let G (n : ℕ) (q : I) := tensorCombination (b n q) (f n q); have hG (n) (q : I) : IsPositiveTimeTest (d q) (G n q) := tensorCombination_positiveTimeTest (b n q) (hf n q); have hsub (n q) : IsPositiveTimeTest (d q) (φ q - G n q) := (positiveTimeSubmodule _).sub_mem (hadm q) (hG n q); have hbound (n q) : weightedSeminorm K (G n q) ≤ ENNReal.ofReal (A q + ε n) := by have h := Elementary.weightedSeminorm_linComb_le 1 (-1) (hadm q).1.1 (hsub n q).1.1 K; rw [(show Elementary.linComb 1 (φ q) (-1) (φ q - G n q) = G n q from funext fun x => by simp [Elementary.linComb])] at h; simp only [norm_one, norm_neg, ENNReal.ofReal_one, one_mul] at h; simpa only [ENNReal.ofReal_add (hA₀ q) (he n).le] using! h.trans (add_le_add (hA q) (hclose n q))
  let P (i j : I) (g : ∀ q, PointTuple (d q) → ℂ) := SchwartzPassage.extendByZero T (d i + d j) (tensorFun (reflectConj (g i)) (g j)); have hlim (i j : I) : Tendsto (fun n => P i j (G n)) atTop (𝓝 (P i j φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Expand the pairing difference in the two errors. Only the second term
    -- uses the norm of an approximant, bounded above by A i + ε n.
    let B (n : ℕ) := ε n * A j + (A i + ε n) * ε n; have hB : Tendsto B atTop (𝓝 0) := (by simpa [B] using (ht.mul_const (A j)).add ((ht.const_add (A i)).mul ht)); refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (show Tendsto (fun n => c (d i + d j) * B n) atTop (𝓝 0) from by simpa using hB.const_mul (c (d i + d j))); obtain ⟨⟨m₁, n₁⟩, ⟨m₂, n₂⟩⟩ := reflectConj_tensorFun_mem_and_le hD (hsub n i) (hadm j), reflectConj_tensorFun_mem_and_le hD (hG n i) (hsub n j); have mA := (reflectConj_tensorFun_mem_and_le hD (hadm i) (hadm j)).1; have mG := (reflectConj_tensorFun_mem_and_le hD (hG n i) (hG n j)).1; unfold P; rw [norm_sub_rev, ← extendByZero_sub hT mA mG]; have ha := hA₀ i; have hε := (he n).le; refine norm_extendByZero_le hT ((Elementary.flatSubmodule _).sub_mem mA mG) (by unfold B; positivity) ((Elementary.weightedSeminorm_mono _ (hkK i j)).trans ?_); have h := Elementary.weightedSeminorm_linComb_le 1 1 m₁.1.1 m₂.1.1 K
    have e : tensorFun (reflectConj (φ i)) (φ j) - tensorFun (reflectConj (G n i)) (G n j) = Elementary.linComb 1 (tensorFun (reflectConj (φ i - G n i)) (φ j))
          1 (tensorFun (reflectConj (G n i)) (φ j - G n j)) := funext fun x => by simp only [Elementary.linComb, Pi.sub_apply, tensorFun, reflectConj, map_sub]; ring
    refine e.symm ▸ h.trans ?_; simp only [norm_one, ENNReal.ofReal_one, one_mul]; unfold B; rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hε, ENNReal.ofReal_mul (add_nonneg ha hε)]; exact add_le_add ((n₁ K hK).trans (mul_le_mul' (hclose n i) (hA j))) ((n₂ K hK).trans (mul_le_mul' (hbound n i) (hclose n j)))
  have hc : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := (show IsClosed {z : ℂ | z.im = 0} from isClosed_eq Complex.continuous_im continuous_const).inter (show IsClosed {z : ℂ | 0 ≤ z.re} from isClosed_le continuous_const Complex.continuous_re); have hall : Tendsto (fun n => ∑ i, ∑ j, P i j (G n)) atTop (𝓝 (∑ i, ∑ j, P i j φ)) := tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hlim i j; refine hc.mem_of_tendsto hall (Eventually.of_forall fun n => ?_)
  -- Flatten the approximating family into one list of separated tuples.
  have hconc (q q' : I) (ι : Fin (m n q)) (ι' : Fin (m n q')) := reflected_product (hf n q ι).1 (hf n q ι).2 (hf n q' ι').1 (hf n q' ι').2; have hI := hpos (Σ q, Fin (m n q)) (fun i => b n i.1 i.2) (fun i => ⟨d i.1, f n i.1 i.2, (hf n _ _).1⟩) (fun i i' => ⟨_, (hconc i.1 i'.1 i.2 i'.2).1⟩) (fun i => (hf n _ _).2) (fun _ _ => rfl)
  rwa [(show (∑ i, ∑ j, P i j (G n)) = ∑ i : (Σ q, Fin (m n q)), ∑ j : (Σ q, Fin (m n q)), conj (b n i.1 i.2) * b n j.1 j.2 * (σ ⟨d i.1 + d j.1, ⟨_, (hconc i.1 j.1 i.2 j.2).1⟩⟩ : ℂ) by simp only [P, G, Fintype.sum_sigma, (fun (i j : I) => pairing_tensorCombinations hT (b n i) (b n j) (hconc i j))]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm)]
end Functionals
theorem schwingerPropertiesTransfer_holds (hTr : DensityTransfer.Statement) : SchwingerPropertiesTransfer := fun σ T k c hT n hn φ => by
  have transfer := eq_comp_of_preserves_tensors hTr hT hn; have linear := transfer (RingHom.id ℂ) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl); refine ⟨fun r hr => ?_, fun hsym ς => ?_, fun hinv => ?_⟩
  · refine linear (actOnFun r) (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => rfl) (motionBound r n (k n)) (by unfold motionBound; positivity) (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · { simpa only [actOnFun_eq_comp] using! comp_mem_flatSchwartzSet hψ (affineControl_rigid r) }; · { rw [actOnFun_eq_comp]; exact weightedSeminorm_comp_le hψ.1.1 (affineControl_rigid r) _ }; · { have hm := UpperHalfTensors.actOnTuple_mem_disjointSupportTuples r X.2; exact ⟨⟨_, hm⟩, fun i => actOnPointFun_mem_smooth r (hs i), rfl, hr X ⟨_, hm⟩ hs rfl⟩ }
  · refine linear (permuteArgs ς) (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => rfl) 1 zero_le_one (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · { simpa only [permuteArgs_eq_comp] using! comp_mem_flatSchwartzSet hψ (affineControl_perm ς) }; · { rw [permuteArgs_eq_comp]; simpa using weightedSeminorm_comp_le hψ.1.1 (affineControl_perm ς) (k n) }; · { let Y : SepTupleOfCard n := ⟨fun i => X.1 (ς.symm i), fun i => X.2.1 _, fun _ _ hij => X.2.2 fun h => hij (ς.symm.injective h)⟩; refine ⟨Y, fun i => hs _, ?_, hsym ς.symm X Y hs rfl⟩; funext x; simp only [permuteArgs, tensorProdComplex, tensorProd, Y]; rw [← Equiv.prod_comp ς fun j => X.1 (ς.symm j) (x j)]; simp }
  · refine transfer conj (fun z => by simp) Complex.norm_conj Complex.conj_ofReal reflectConj (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => funext fun x => by simp [reflectConj])
      1 zero_le_one (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · { simpa only [reflectConj_eq_comp] using! comp_mem_flatSchwartzSet hψ affineControl_timeReflection }; · { rw [reflectConj_eq_comp]; simpa using weightedSeminorm_comp_le hψ.1.1 affineControl_timeReflection (k n) }; · { have hm := UpperHalfTensors.actOnTuple_mem_disjointSupportTuples RigidMotion.timeReflection X.2; exact ⟨⟨_, hm⟩, fun i => actOnPointFun_mem_smooth _ (hs i), reflectConj_tensorProd _, hinv X ⟨_, hm⟩ hs rfl⟩ }
end YangMills.Construction.TestSpaces.SchwartzPassage  namespace YangMills.Construction.TestSpaces.DensityTransfer  open TestSpaceFacts Filter  variable {n : ℕ}
theorem statement_holds (hFacts : TestSpaceFacts.Statement) : DensityTransfer.Statement := by
  rintro n k hn hk T₁ T₂ h₁ h₂ ⟨c₁, c₂, hc₁, hc₂, hb₁, hb₂⟩ hag; obtain ⟨-, -, -, hDense⟩ := hFacts; funext φ; refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto (show Tendsto (fun ε => (c₁ + c₂) * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by simpa using (show Tendsto id (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) from nhdsWithin_le_nhds).const_mul (c₁ + c₂)) ?_)); filter_upwards [self_mem_nhdsWithin] with ε hε; change 0 < ε at hε; obtain ⟨m, c, f, hf, hclose⟩ := (hDense n k hn hk).1 φ.1 φ.2.1 (((Set.ext_iff.1 (Elementary.flatSchwartzSet_eq n) φ.1).1 φ.2).2) ε hε; rw [SchwartzPassage.tensorCombination_eq_sum] at hclose; have hm (i) := (Elementary.subtupleTensorFacts n Set.univ isOpen_univ (f i) (hf i).1 (hf i).2).1; obtain ⟨hFm, eval⟩ := flat_sum_eval Finset.univ c (fun i => tensorProdComplex (f i)) hm; have hd := (Elementary.flatSubmodule n).sub_mem φ.2 hFm; have diff {T : flatSchwartzSet n → ℂ} (hT : IsCLinearOnFlat T) : T ⟨_, hd⟩ = T φ - T ⟨_, hFm⟩ := by simpa only [one_mul, neg_mul, sub_eq_add_neg] using hT 1 (-1) φ ⟨_, hFm⟩ ⟨_, hd⟩ (by simp [sub_eq_add_neg])
  rw [← sub_sub_sub_cancel_right (T₁ φ) (T₂ φ) (T₁ ⟨_, hFm⟩), ← diff h₁, (show T₁ ⟨_, hFm⟩ = T₂ ⟨_, hFm⟩ by
    rw [eval T₁ h₁, eval T₂ h₂]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hag ⟨_, (hf i).1⟩ (hf i).2 (hm i))), ← diff h₂, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_apply_le_of_bounded hc₁ hε.le hb₁ ⟨_, hd⟩ hclose) (norm_apply_le_of_bounded hc₂ hε.le hb₂ ⟨_, hd⟩ hclose))
end YangMills.Construction.TestSpaces.DensityTransfer  end  section  open scoped ContDiff ENNReal  namespace YangMills.Construction.TestSpaces  namespace TensorApprox  open BumpApprox Elementary  variable {n : ℕ}
theorem abs_apply_le_euclidNormVec (v : Fin 4 → ℝ) (μ : Fin 4) : |v μ| ≤ TorusMetric.euclidNormVec v := Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i)) (Finset.mem_univ μ))
theorem dist_le_of_forall_euclidNormVec_le {x z : PointTuple n} {r : ℝ} (hr : 0 ≤ r) (hxz : ∀ i, TorusMetric.euclidNormVec (x i - z i) ≤ r) : dist x z ≤ r := by exact (dist_pi_le_iff hr).2 fun i => (dist_pi_le_iff hr).2 fun μ => by simpa only [Real.dist_eq] using! (abs_apply_le_euclidNormVec (x i - z i) μ).trans (hxz i)
theorem rescaledBump_mem_disjointSupportTuples {V : Set (PointTuple n)} {O : Set (Fin 4 → ℝ)} (hV : ∀ x ∈ V, (∀ i, x i ∈ O) ∧ Function.Injective x) {ψ : (Fin 4 → ℝ) → ℝ} {r : ℝ} {z : PointTuple n} (hr : 0 ≤ r) (hz : ∀ x : PointTuple n, (∀ i, TorusMetric.euclidNormVec (x i - z i) ≤ r) → x ∈ V) (hs : ∀ v, rescaledBump ψ r v ∈ (smoothCompactSupp Set.univ : Set ((Fin 4 → ℝ) → ℝ)) ∧ tsupport (rescaledBump ψ r v) ⊆ {u | TorusMetric.euclidNormVec (u - v) ≤ r}) : (fun i => rescaledBump ψ r (z i)) ∈ disjointSupportTuples O n ∧ HasSmoothComponents O fun i => rescaledBump ψ r (z i) := by
  -- Move every coordinate whose bump meets u to u at once. The new tuple
  -- still lies in V, so injectivity allows at most one such coordinate.
  classical
  let y (u) (i) := if u ∈ tsupport (rescaledBump ψ r (z i)) then u else z i
  have hy u := hV (y u) (hz _ fun i => by
    unfold y; split
    · exact (hs _).2 ‹_›
    · simpa [TorusMetric.euclidNormVec] using hr)
  have hsm (i) : rescaledBump ψ r (z i) ∈ (smoothCompactSupp O : Set ((Fin 4 → ℝ) → ℝ)) := ⟨(hs _).1.1, (hs _).1.2.1, fun u hu => by simpa [y, hu] using (hy u).1 i⟩; refine ⟨⟨fun i => ⟨(hsm i).1.of_le (by simp), (hsm i).2⟩, @fun i j hij => ?_⟩, hsm⟩; exact Set.disjoint_left.mpr fun u hi hj => hij ((hy u).2 (by simp only [y, ite_eq_left hi, ite_eq_left hj]))
private theorem exists_standardBumpR4 : ∃ b : (Fin 4 → ℝ) → ℝ, IsStandardBumpR4 b := by
  obtain ⟨j, hj⟩ := exists_standardBump 1; refine ⟨fun u => j fun _ => u, ?_⟩; have hsame : (fun x : PointTuple 1 => j fun _ => x 0) = j := funext fun x => by congr 1; funext i; rw [Subsingleton.elim i 0]
  show IsStandardBump (fun x : PointTuple 1 => j fun _ => x 0); exact hsame.symm ▸ hj
theorem approxByTensorSums_of_injective (k : ℕ) {V : Set (PointTuple n)} {O : Set (Fin 4 → ℝ)} (hVo : IsOpen V) (hV : ∀ x ∈ V, (∀ i, x i ∈ O) ∧ Function.Injective x) : ApproxByTensorSums V O k := by
  rintro φ ⟨hφs, hφc, hφV⟩ ε hε; obtain ⟨ψ, hψ⟩ := exists_standardBumpR4; have hKc : IsCompact (tsupport φ) := hφc; obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open hVo hφV; obtain ⟨ρ, hρ⟩ := ((show IsCompact (Metric.cthickening 1 (tsupport φ)) from hKc.cthickening).image SchwartzTruncation.continuous_tupleNorm).bddAbove; have hW : 0 < (1 + ρ ^ 2) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _; obtain ⟨ε₁, hε₁, hap⟩ := tensorBumpApproximation_holds n φ ⟨hφs, hφc, Set.subset_univ _⟩ k (ε / (1 + ρ ^ 2) ^ ((k : ℝ) / 2)) (div_pos hε hW); obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε₁ (lt_min hδ one_pos)); obtain ⟨hr₁, hrδ, hr1⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).mp hr'; obtain ⟨m, z, c, hTK, hnear⟩ := hap ψ hψ r hr hr₁.le; have hs := rescaledBump_props hψ hr; let f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ := fun j i => rescaledBump ψ r (z j i); have hsep (j) : f j ∈ disjointSupportTuples O n ∧ HasSmoothComponents O (f j) := rescaledBump_mem_disjointSupportTuples hV hr.le (fun x hx => hδV ( Metric.mem_thickening_iff.2 ⟨z j, hTK j, (dist_le_of_forall_euclidNormVec_le hr.le hx).trans_lt hrδ⟩)) hs; have hvan (x) (hx : x ∉ Metric.cthickening 1 (tsupport φ)) : (φ - tensorSum ψ r z c) x = 0 := by
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (Metric.self_subset_cthickening _ hm)
    suffices hRx : tensorSum ψ r z c x = 0 by simp [hφx, hRx]
    · refine Finset.sum_eq_zero fun j _ => ?_
      suffices ht : tensorProd (f j) x = 0 by change c j * ((tensorProd (f j) x : ℝ) : ℂ) = 0; simp [ht]
      by_contra ht; apply hx; refine Metric.mem_cthickening_of_dist_le x (z j) 1 _ (hTK j) ((dist_le_of_forall_euclidNormVec_le hr.le fun i => ?_).trans hr1.le); apply (hs (z j i)).2; exact subset_tsupport _ fun hi => ht (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨m, c, f, hsep, ?_⟩; have hb := weightedSeminorm_le_of_closedBall (φ := φ - tensorSum ψ r z c) (ρ := ρ) (fun x hx => hvan x fun hm => hx (hρ ⟨x, hm, rfl⟩)) k; exact hb.trans ((mul_le_mul' le_rfl hnear).trans_eq (by rw [← ENNReal.ofReal_mul hW.le, mul_div_cancel₀ _ hW.ne']))
end TensorApprox  open MeasureTheory BumpApprox Elementary SchwartzTruncation  variable {n : ℕ}
private theorem sub_triangle (x y z : PointTuple n) : tupleNorm (x - z) ≤ tupleNorm (x - y) + tupleNorm (y - z) := by simpa only [sub_add_sub_cancel] using tupleNorm_add_le (x - y) (y - z)
private theorem near_support {f : PointTuple n → ℝ} {x : PointTuple n} (hx : x ∈ tsupport f) {e : ℝ} (he : 0 < e) : ∃ y, tupleNorm (x - y) < e ∧ f y ≠ 0 := mem_closure_iff.1 hx {y | tupleNorm (x - y) < e} (isOpen_lt (continuous_tupleNorm.comp (continuous_const.sub continuous_id)) continuous_const) (by simpa [tupleNorm] using he)
-- Smooth the union of the exterior and the forbidden points at one common scale.
private theorem exists_cutoff {j : PointTuple n → ℝ} (hj : IsStandardBump j) (V : Set (PointTuple n)) {φ : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) {e : ℝ} (he : 0 < e) : ∃ χ : PointTuple n → ℝ, ContDiff ℝ ∞ χ ∧ (fun x => ((1 - χ x : ℝ) : ℂ) * φ x) ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)) ∧ (∀ x ∈ tsupport χ, tupleNorm x < e⁻¹ → ∃ z ∈ Vᶜ, tupleNorm (x - z) ≤ 4 * e) ∧ ∀ γ x, |multiDeriv γ χ x| ≤ derivL1Mass j γ * (e ^ idxOrder γ)⁻¹ := by
  let R := e⁻¹ + 4 * e; let U := {x : PointTuple n | R ≤ tupleNorm x ∨ x ∈ Vᶜ}; let Z := {y : PointTuple n | ∃ z ∈ U, tupleNorm (y - z) < 2 * e}; have hop (z : PointTuple n) (r : ℝ) : IsOpen {y | tupleNorm (y - z) < r} := isOpen_lt (continuous_tupleNorm.comp (continuous_id.sub continuous_const)) continuous_const; have hZ : IsOpen Z := (by apply isOpen_iff_forall_mem_open.2; rintro y ⟨z, hz, hy⟩; exact ⟨_, fun w hw => ⟨z, hz, hw⟩, hop z (2 * e), hy⟩); obtain ⟨-, hs, -, hone, hzero, hd⟩ := regularizedIndicator_props hj hZ.measurableSet he; generalize regularizedIndicator j Z e = χ at hs hone hzero hd; let ψ := fun x => ((1 - χ x : ℝ) : ℂ) * φ x
  have hsub (x) (hx : x ∈ tsupport ψ) : x ∉ U := fun hU => by obtain ⟨y, hy, hψ⟩ := mem_closure_iff.1 hx _ (hop x e) (by simpa [tupleNorm] using he); have h1 := hone y fun w hw => ⟨x, hU, (sub_triangle w y x).trans_lt (add_lt_add hw hy |>.trans_eq (two_mul e).symm)⟩; exact hψ (by simp [ψ, h1])
  refine ⟨χ, hs, ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul hφ, (isCompact_closedBall (0 : PointTuple n) R).of_isClosed_subset (isClosed_tsupport ψ) ?_, fun x hx => by_contra fun h => hsub x hx (Or.inr h)⟩, ?_, fun γ x => (hd γ).2 x⟩
  · { intro x hx; rw [mem_closedBall_zero_iff]; exact (SharedEstimates.norm_le_tupleNorm x).trans (le_of_not_ge fun h => hsub x hx (Or.inl h)) }; · { intro x hx hsmall; obtain ⟨y, hy, hχ⟩ := near_support hx he; obtain ⟨w, hw, z, hz, hwz⟩ := Set.nonempty_iff_ne_empty.2 (mt (hzero y) hχ); change tupleNorm (w - y) < e at hw; rw [BumpApprox.tupleNorm_sub_comm] at hw; have hdist : tupleNorm (x - z) ≤ 4 * e := (by linarith [sub_triangle x y z, sub_triangle y w z]); refine ⟨z, Or.resolve_left hz ?_, hdist⟩; have h := tupleNorm_add_le (z - x) x; rw [sub_add_cancel, BumpApprox.tupleNorm_sub_comm] at h; unfold R; linarith }
private noncomputable def radius (x : PointTuple n) := Real.sqrt (1 + tupleNorm x ^ 2)
private theorem radius_pow (x : PointTuple n) (p : ℕ) : (1 + tupleNorm x ^ 2) ^ ((p : ℝ) / 2) = radius x ^ p := by rw [radius, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]; congr 1; ring
private theorem one_le_radius (x : PointTuple n) : 1 ≤ radius x := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg (tupleNorm x)])
private theorem radius_pos (x : PointTuple n) : 0 < radius x := zero_lt_one.trans_le (one_le_radius x)
-- At infinity use Schwartz decay. Near a forbidden point Taylor gives 2k+1 powers,
-- of which k absorb the weight and k absorb derivatives of the cutoff.
private theorem exists_decay (k : ℕ) {V : Set (PointTuple n)} {φ : PointTuple n → ℂ} (hφ : φ ∈ schwartzSet n) (hflat : VanishesToInfiniteOrderOff φ V) : ∃ B : ℝ, 0 ≤ B ∧ ∀ e : ℝ, 0 < e → ∀ x : PointTuple n, (tupleNorm x < e⁻¹ → ∃ z ∈ Vᶜ, tupleNorm (x - z) ≤ 4 * e) → ∀ β : MultiIdx4 n, idxOrder β ≤ k → ‖multiDeriv β φ x‖ ≤ B * e ^ (k + 1) / radius x ^ k := by
  let r := k + (k + 1); let M := (weightedSeminorm (k + r) φ).toReal; let A := (4 * (n : ℝ)) ^ r / (r.factorial : ℝ); have hm : 0 ≤ M := ENNReal.toReal_nonneg; have ha : 0 ≤ A := (by unfold A; positivity); have hM (x) (β) (hβ : idxOrder β ≤ k + r) : radius x ^ (k + r) * ‖multiDeriv β φ x‖ ≤ M := (by rw [← radius_pow]; exact (ENNReal.ofReal_le_iff_le_toReal (hφ.2 (k + r) (by unfold r; omega)).ne).1 (weightedTerm_le_seminorm _ _ _ _ hβ)); refine ⟨max M (A * 4 ^ r * M), hm.trans (le_max_left _ _), fun e he x hx β hβ => ?_⟩; have hpos := radius_pos x; rw [le_div_iff₀ (by positivity), mul_comm]; rcases le_or_gt e⁻¹ (radius x) with h | h
  · have ht : 1 ≤ radius x * e := (inv_le_iff_one_le_mul₀ he).1 h; have hs := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_radius x) (Nat.le_add_left r k)) (norm_nonneg _)).trans (hM x β (by omega)); refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=k+1) ht)).trans ?_; exact le_trans (le_of_eq (by simp only [r, pow_add, mul_pow]; ring)) (mul_le_mul_of_nonneg_right (hs.trans (le_max_left _ _)) (by positivity))
  · have hnorm : tupleNorm x ≤ radius x := (Real.le_sqrt (show 0 ≤ tupleNorm x from Real.sqrt_nonneg _) (by positivity)).2 (by linarith); obtain ⟨⟨z, hz, hdist⟩, ht⟩ := hx (hnorm.trans_lt h), (show radius x * e ≤ 1 from (le_div_iff₀ he).1 (h.le.trans_eq (one_div e).symm)); have hT : ‖multiDeriv β φ x‖ ≤ A * tupleNorm (x - z) ^ r * M := by
      refine ConfigSpace.TaylorNearDiagonal.norm_iteratedPartial_le hφ.1 (hflat.2.2 z hz).2.2 β x r (C := M) fun w _ γ hγ => ?_; exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_radius w))).trans (hM w (β + γ) (show ConfigSpace.MultiIndex.order _ ≤ _ from (by rw [ConfigSpace.TaylorNearDiagonal.order_add_eq, hγ]; exact Nat.add_le_add_right hβ _)))
    calc radius x ^ k * ‖multiDeriv β φ x‖
        ≤ radius x ^ k * (A * (4 * e) ^ r * M) := by refine mul_le_mul_of_nonneg_left (hT.trans ?_) (by positivity); gcongr; exact Real.sqrt_nonneg _
      _ = (radius x * e) ^ k * (A * 4 ^ r * M * e ^ (k + 1)) := by simp only [r, pow_add, mul_pow]; ring
      _ ≤ A * 4 ^ r * M * e ^ (k + 1) := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ht)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
theorem approxByCompactSuppInOpen_holds (k : ℕ) {V : Set (PointTuple n)} {φ : PointTuple n → ℂ} (hφ : φ ∈ schwartzSet n) (hflat : VanishesToInfiniteOrderOff φ V) {ε : ℝ} (hε : 0 < ε) : ∃ ψ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)), weightedSeminorm k (φ - ψ) ≤ ENNReal.ofReal ε := by
  obtain ⟨⟨j, hj⟩, ⟨B, hB, hdecay⟩⟩ := exists_standardBump n, exists_decay k hφ hflat; obtain ⟨C, hC⟩ := ((finite_setOf_idxOrder_le n k).image (derivL1Mass j)).bddAbove; let T := 2 ^ k * |C| * B; let e := min 1 (ε / (T + 1)); have he : 0 < e := lt_min one_pos (by positivity); have he1 : e ≤ 1 := min_le_left _ _; have heε : T * e ≤ ε := (by have h := (le_div_iff₀ (by positivity : 0 < T + 1)).1 (show e ≤ ε / (T + 1) from min_le_right _ _); nlinarith); obtain ⟨χ, hs, hψ, hnear, hd⟩ := exists_cutoff hj V hφ.1 he; refine ⟨_, hψ, ?_⟩; have hc : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hs; have hdiff : φ - (fun y => ((1 - χ y : ℝ) : ℂ) * φ y) = fun y => (χ y : ℂ) * φ y := funext fun y => by simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hdiff]; refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_; by_cases hx : x ∈ tsupport χ
  · { have hχ (γ) (hγ : idxOrder γ ≤ k) : ‖multiDeriv γ (fun y => (χ y : ℂ)) x‖ ≤ |C| / e ^ k := (by have h := multiDeriv_clm_comp Complex.ofRealCLM hs γ; change multiDeriv γ (fun y => (χ y : ℂ)) = fun y => ((multiDeriv γ χ y : ℝ) : ℂ) at h; rw [h, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]; exact (hd γ x).trans (mul_le_mul ((hC ⟨γ, hγ, rfl⟩).trans (le_abs_self _)) (inv_anti₀ (by positivity) (pow_le_pow_of_le_one he.le he1 hγ)) (by positivity) (abs_nonneg _))); obtain ⟨hprod, hpos⟩ := ConfigSpace.norm_iteratedPartial_mul_le k _ _ _ _ x hc hφ.1 hχ (hdecay e he x (hnear x hx)) α hα, radius_pos x; rw [radius_pow]; refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (le_trans ?_ heε); unfold T; rw [pow_succ]; apply le_of_eq; field_simp }; · { rw [multiDeriv_eq_zero_of_not_mem (g := fun y => (χ y : ℂ) * φ y) (isClosed_tsupport χ) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) α x hx, norm_zero, mul_zero]; exact hε.le }
end YangMills.Construction.TestSpaces  namespace YangMills.Construction.TestSpaces.TestSpaceFacts  open Set  variable {n : ℕ}
theorem tensorDenseAt_of_injective (k : ℕ) {U : Set (PointTuple n)} {W : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hW : ∀ x ∈ U, (∀ i, x i ∈ W) ∧ Function.Injective x) : TensorDenseAt U W k := fun ψ hψ hflat δ hδ => by have hhalf := half_pos hδ; obtain ⟨φ, hm, h₁⟩ := approxByCompactSuppInOpen_holds k hψ hflat hhalf; obtain ⟨m, a, g, hg, h₂⟩ := TensorApprox.approxByTensorSums_of_injective k hU hW φ hm _ hhalf; have hc : ContDiff ℝ ∞ (tensorCombination a g) := (by unfold tensorCombination; exact ContDiff.sum fun j _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Elementary.tensorProd_mem_smoothCompactSupp (hg j).1 (hg j).2).1)); refine ⟨m, a, g, hg, ?_⟩; have h := Elementary.weightedSeminorm_linComb_le (φ := ψ - φ) (φ' := φ - tensorCombination a g) 1 1 (hψ.1.sub hm.1) (hm.1.sub hc) k; rw [(show Elementary.linComb 1 (ψ - φ) 1 (φ - tensorCombination a g) = ψ - tensorCombination a g by funext x; simp [Elementary.linComb]), norm_one, ENNReal.ofReal_one, one_mul, one_mul] at h; exact (h.trans (add_le_add h₁ h₂)).trans_eq (by rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves])
open MeasureTheory Elementary in
theorem singleIntegralBound : SingleIntegralBound := by intro k hk φ; have hp (u) := (weightIntegrand_pos k u).le; have hi := integrable_weightIntegrand k hk; let A := (weightedSeminorm k φ.1).toReal; have h (u : Fin 4 → ℝ) : ‖φ.1 fun _ => u‖ ≤ weightIntegrand k u * A := (by have hw := weightedTerm_le_seminorm k φ.1 (fun _ => u) 0 (by simp [idxOrder]); rw [multiDeriv_zero_idx, tupleNorm_sq, Fin.sum_univ_one] at hw; have h' := (ENNReal.ofReal_le_iff_le_toReal (φ.2.1.2 k (by omega)).ne).1 hw; unfold weightIntegrand; rwa [neg_div, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]); have hA := hi.mul_const A; refine ⟨hA.mono' (φ.2.1.1.continuous.comp (by fun_prop : Continuous (fun u : Fin 4 → ℝ => (fun _ : Fin 1 => u)))).aestronglyMeasurable (Filter.Eventually.of_forall h), ?_⟩; exact (norm_integral_le_of_norm_le hA (Filter.Eventually.of_forall h)).trans_eq (by have he : weightIntegral k = ENNReal.ofReal (∫ u, weightIntegrand k u) := (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp)).symm; rw [integral_mul_const, he, ENNReal.toReal_ofReal (integral_nonneg hp)])
theorem statement_holds (hTens : TensorProductBound ∧ FlatTensorProduct) : TestSpaceFacts.Statement := ⟨hTens.1, hTens.2, singleIntegralBound, fun n k _ _ => ⟨tensorDenseAt_of_injective k (U := distinctLocus n) (W := univ) ConfigSpace.isOpen_distinctArgs fun _ hx => ⟨fun _ => trivial, hx⟩, tensorDenseAt_of_injective k (U := positiveTimeLocus n) (W := upperHalfSpace) ConfigSpace.isOpen_posTimeSet fun _ hx => ⟨hx.2, hx.1⟩⟩⟩
end YangMills.Construction.TestSpaces.TestSpaceFacts  end  namespace YangMills.Construction.PairFunctions  open EuclideanFunctionals (R4 FnList)
noncomputable abbrev sepPairs : Set FnList := EuclideanFunctionals.sepN 2
noncomputable def evalPair (S : sepPairs → ℝ) (φ ψ : R4 → ℝ) : ℝ := ReflectionPositivity.AxisMirror.Ambient.evalOrZero S [φ, ψ]
theorem evalPair_of_mem (S : sepPairs → ℝ) {φ ψ : R4 → ℝ} (hmem : [φ, ψ] ∈ sepPairs) : evalPair S φ ψ = S ⟨[φ, ψ], hmem⟩ := dif_pos hmem
theorem mem_sepPairs_iff (φ ψ : R4 → ℝ) : [φ, ψ] ∈ sepPairs ↔ SeparatedTuples.IsC1c φ ∧ SeparatedTuples.IsC1c ψ ∧ Disjoint (tsupport φ) (tsupport ψ) := by simp [sepPairs, EuclideanFunctionals.sepN, ReflectionPositivity.AxisMirror.Ambient.separatedN, ReflectionPositivity.AxisMirror.Ambient.IsSeparatedList, SeparatedTuples.IsDisjointlySupported, and_assoc]
end YangMills.Construction.PairFunctions  noncomputable section  section  open Filter YangMills.Construction.ReflectionPositivity.AxisMirror  namespace YangMills.Construction.EuclideanFunctionals
def spatialProj : R4 →ₗ[ℝ] Fin 3 → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
theorem spatialProj_timeFlip (x : R4) : spatialProj (timeFlip x) = spatialProj x ∧ timeFlip x 3 = -x 3 := by
  constructor
  · funext i
    fin_cases i <;> simp [spatialProj, LinearMap.funLeft, timeFlip_apply, PeriodicLattice.coordVec]
  · rw [timeFlip_apply]; simp [PeriodicLattice.coordVec]; ring
abbrev finCombIn := SeparatedTuples.spanIn
theorem toFree_mem_finCombIn {O : Set R4} {X : FnList} (hX : X ∈ sepIn O) : toFree X ∈ finCombIn O := Submodule.subset_span ⟨⟨⟨X, hX.1⟩, hX.2⟩, (toFree_of_mem hX.1).symm⟩
theorem mem_finCombIn_iff {U : Set R4} {F : FreeSep} : F ∈ finCombIn U ↔ ∀ X ∈ F.support, X.1 ∈ sepIn U := by rw [R4TupleForms.mem_spanIn_iff]; exact ⟨fun h X hX => ⟨X.2, h X hX⟩, fun h X hX => (h X hX).2⟩
def freeMul3 (F A A' : FreeSep) : FreeSep := freeMul (freeMul F A) A'
def reOrImPart (ε : Fin 2) (h : R4 → ℂ) : R4 → ℝ := if ε = 0 then fun x => (h x).re else fun x => (h x).im
def IsRealValued (h : R4 → ℂ) : Prop := ∀ x, (h x).im = 0
structure ComplexComponents {n : ℕ} (h : Fin n → R4 → ℂ) : Prop where
  one_le : 1 ≤ n
  mem : ∀ l, h l ∈ C1c ℂ
  disjoint : Pairwise fun k l => Disjoint (supp (h k)) (supp (h l))
open Classical in
def admissibleSigns {n : ℕ} (h : Fin n → R4 → ℂ) : Finset (Fin n → Fin 2) := Finset.univ.filter fun ε => ∀ l, IsRealValued (h l) → ε l = 0
def reImList {n : ℕ} (g : Fin n → R4 → ℂ) (ε : Fin n → Fin 2) : FnList := List.ofFn fun l => reOrImPart (ε l) (g l)
def complexTuple {n : ℕ} (g : Fin n → R4 → ℂ) : FreeSep := ∑ ε ∈ admissibleSigns g, (Complex.I ^ ∑ l, (ε l : ℕ)) • toFree (reImList g ε)
/-- For a real tuple the only admissible choice is the all-real term. -/ theorem complexTuple_of_real {n : ℕ} (g : Fin n → R4 → ℂ) (hr : ∀ l, IsRealValued (g l)) : complexTuple g = toFree (List.ofFn fun l x => (g l x).re) := by
  classical
  simp [complexTuple, (show admissibleSigns g = {0} by ext ε; simp only [admissibleSigns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨fun h => funext fun l => h l (hr l), by rintro rfl l _; rfl⟩), reImList, reOrImPart]
def flipConj (F : FreeSep) : FreeSep := timeFlip.actFree (freeConj F)
def TendstoC1 (hs : ℕ → R4 → ℂ) (h : R4 → ℂ) : Prop := TendstoUniformly hs h atTop ∧ ∀ μ : Fin 4, TendstoUniformly (fun j x => fderiv ℝ (hs j) x (Pi.single μ 1)) (fun x => fderiv ℝ h x (Pi.single μ 1)) atTop
variable (S : PhaseFamily)
def momentAtList (X : FnList) : ℝ := Ambient.evalOrZero (momentFn S) X
def MomentSymmetric : Prop := ∀ (n : ℕ) (f : Fin n → R4 → ℝ), List.ofFn f ∈ sepAll → ∀ π : Equiv.Perm (Fin n), momentAtList S (List.ofFn (f ∘ π)) = momentAtList S (List.ofFn f)
def osForm (F G : FreeSep) : ℂ := momentFnFree S (freeMul (timeFlip.actFree (freeConj F)) G)
def HasMomentBounds (c : SharpScale) (C : ℕ → ℝ → ℝ → ℝ) : Prop := ∀ (n : ℕ) (R d : ℝ), 0 < R → 0 < d → ∀ (f : Fin n → R4 → ℝ) (hf : List.ofFn f ∈ sepN n), (∀ i, ∃ x, supp (f i) ⊆ TestFunctions.closedBallR4 x R) → (Pairwise fun i j => ENNReal.ofReal d ≤ TestFunctions.setDistR4 (supp (f i)) (supp (f j))) → |momentFn S ⟨List.ofFn f, hf.2⟩| ≤ C n d R * ∏ i, c.sharpNorm (f i)
end YangMills.Construction.EuclideanFunctionals  namespace YangMills.Construction.EuclideanFunctionals.TensorComponents
def IsComplexMultilinear (S : PhaseFamily) : Prop := ∀ (n : ℕ) (i : Fin n) (b b' : ℂ) (h : Fin n → R4 → ℂ) (g : R4 → ℂ), ComplexComponents h → ComplexComponents (Function.update h i g) → (Pairwise fun k l => Disjoint (supp (Function.update h i (b • h i + b' • g) k)) (supp (Function.update h i (b • h i + b' • g) l))) ∧ momentFnFree S (complexTuple (Function.update h i (b • h i + b' • g))) = b * momentFnFree S (complexTuple h) + b' * momentFnFree S (complexTuple (Function.update h i g))
def ExpandsOverReImParts (S : PhaseFamily) : Prop := ∀ (n : ℕ) (h : Fin n → R4 → ℂ), ComplexComponents h → momentFnFree S (complexTuple h) = ∑ ε : Fin n → Fin 2, (Complex.I ^ ∑ l, (ε l : ℕ)) * momentFnFree S (toFree (List.ofFn fun l => reOrImPart (ε l) (h l)))
def MomentMultilinearity : Prop := ∀ S : PhaseFamily, IsComplexMultilinear S ∧ ExpandsOverReImParts S
end YangMills.Construction.EuclideanFunctionals.TensorComponents  end  namespace YangMills.Construction  namespace RealPlane
def openDiscAt (c : RealPlane) (r : ℝ) : Set RealPlane := {p | ‖p - c‖ < r}
def closedDiscAt (c : RealPlane) (r : ℝ) : Set RealPlane := {p | ‖p - c‖ ≤ r}
def liftFour (f : RealPlane → RealPlane) (v : Fin 4 → ℝ) : Fin 4 → ℝ := ofComponents (f (planeComponent v)) (orthogonalComponent v)
end RealPlane  namespace EuclideanFunctionals  open RealPlane
def planeShift (q : RealPlane) : EuclidMotion := EuclidMotion.transl (embedFour q)
open EuclideanAnalysis.GivensGeneration (givensMatrix)
def OrthogonalInvariance.rotateOrth (t : ℝ) : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨givensMatrix 0 3 (Real.cos t) (Real.sin t), by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, givensMatrix, Matrix.single_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]⟩
def rotateMotion (θ : ℝ) : EuclidMotion := EuclidMotion.ofOrthogonalMatrix (OrthogonalInvariance.rotateOrth θ)
theorem rotateMotion_apply (θ : ℝ) (v : R4) : rotateMotion θ v = rotateFour θ v := by
  rw [rotateMotion, EuclidMotion.ofOrthogonalMatrix_apply]; funext k
  fin_cases k <;>
    simp [OrthogonalInvariance.rotateOrth, givensMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply, Matrix.single_apply, rotateFour, ofComponents, RealPlane.rotate, planeComponent, orthogonalComponent] <;> ring
theorem liftFour_reflectFirst (v : R4) : liftFour RealPlane.reflectFirst v = timeFlip v := by
  rw [timeFlip_apply]; funext k
  fin_cases k <;>
    simp [liftFour, ofComponents, RealPlane.reflectFirst, planeComponent, orthogonalComponent, PeriodicLattice.coordVec]
  ring
end EuclideanFunctionals  end YangMills.Construction  end  section  open scoped ComplexConjugate  namespace YangMills.Construction.LimitSequences  open EuclideanFunctionals
/-- The diagonal mirror used to test positivity in the time-space plane. -/ noncomputable def diagonalMirror : EuclidMotion := ofSignedFrame (Equiv.swap 0 3, fun i => if i = 0 ∨ i = 3 then -1 else 1)
theorem diagonalMirror_apply (x : R4) : diagonalMirror x = ![-x 3,x 1,x 2,-x 0] := by rw [diagonalMirror, ofSignedFrame_apply]; funext i; fin_cases i <;> simp [PeriodicLattice.SignedFrame.actOnVector, Equiv.swap_apply_def]
def MomentMirrorGram (S : PhaseFamily) : Prop := ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → R4 → ℝ), (∀ i, [f i] ∈ sepIn {x : R4 | 0 < x 0 + x 3}) → 0 ≤ (∑ i, ∑ j, conj (c i) * c j * momentFnFree S (toFree [diagonalMirror.actFn (f i), f j])).re
end YangMills.Construction.LimitSequences  end  namespace YangMills.Construction.EuclideanFunctionals.TensorCompRules
theorem freeMul_toFree {A B : FnList} (hA : A ∈ sepAll) (hB : B ∈ sepAll) : freeMul (toFree A) (toFree B) = toFree (listAppend A B) := by exact (show freeMul (toFree A) = liftLin fun B : sepAll => toFree (listAppend A B.1) from liftLin_toFree _ ⟨A, hA⟩).symm ▸ liftLin_toFree _ ⟨B, hB⟩
end YangMills.Construction.EuclideanFunctionals.TensorCompRules  namespace YangMills.Construction.EuclideanFunctionals  open ReflectionPositivity.AxisMirror  namespace TupleRules
theorem toFree_of_not_mem {X : FnList} (hX : X ∉ sepAll) : toFree X = 0 := by simp [toFree, hX]
theorem mem_sepAll_iff {X : FnList} : X ∈ sepAll ↔ Ambient.IsSeparatedList X := Iff.rfl
theorem mem_sepAll_of_listAppend {T U : FnList} (hTU : listAppend T U ∈ sepAll) : T ∈ sepAll ∧ U ∈ sepAll := by have h' := isSeparatedList_of_mem_sepAll hTU; have hp := List.pairwise_append.1 h'.2; exact ⟨mem_sepAll_iff.2 ⟨fun f hf => h'.1 f (List.mem_append_left _ hf), hp.1⟩, mem_sepAll_iff.2 ⟨fun f hf => h'.1 f (List.mem_append_right _ hf), hp.2.1⟩⟩
theorem freeMul_toFree (T U : FnList) : freeMul (toFree T) (toFree U) = toFree (listAppend T U) := by
  by_cases hT : T ∈ sepAll
  · open Classical in refine if hU : U ∈ sepAll then TensorCompRules.freeMul_toFree hT hU else ?_
    · rw [toFree_of_not_mem hU, map_zero, toFree_of_not_mem fun hTU => hU (mem_sepAll_of_listAppend hTU).2]
  · rw [toFree_of_not_mem hT, map_zero, LinearMap.zero_apply, toFree_of_not_mem fun hTU => hT (mem_sepAll_of_listAppend hTU).1]
end TupleRules  namespace TupleConcat  variable {n n' : ℕ}
theorem sum_admissibleSigns_append {V : Type*} [AddCommMonoid V] (h : Fin n → R4 → ℂ) (h' : Fin n' → R4 → ℂ) (F : (Fin (n + n') → Fin 2) → V) : ∑ ε ∈ admissibleSigns (Fin.append h h'), F ε = ∑ ε ∈ admissibleSigns h, ∑ ε' ∈ admissibleSigns h', F (Fin.append ε ε') := by rw [← Finset.sum_product']; symm; refine Finset.sum_equiv (Fin.appendEquiv (α := Fin 2) n n') ?_ (fun _ _ => rfl); rintro ⟨ε, ε'⟩; simp only [Finset.mem_product, admissibleSigns, Finset.mem_filter, Finset.mem_univ, true_and, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
theorem freeMul_complexTuple (h : Fin n → R4 → ℂ) (h' : Fin n' → R4 → ℂ) : freeMul (complexTuple h) (complexTuple h') = complexTuple (Fin.append h h') := by
  unfold complexTuple; rw [sum_admissibleSigns_append, LinearMap.map_sum₂]; refine Finset.sum_congr rfl fun ε _ => ?_; rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun ε' _ => (by rw [map_smul, TupleRules.freeMul_toFree, smul_smul, Fin.sum_univ_add, pow_add]; unfold reImList; rw [List.ofFn_add]; simp only [(show ∀ i : Fin n, Fin.castLE (Nat.le_add_right n n') i = Fin.castAdd n' i from fun _ => rfl), Fin.append_left, Fin.append_right])
/-- Tuple values depend only on their ordered entries, even with different arity expressions. -/ theorem complexTuple_congr {p q : ℕ} {a : Fin p → R4 → ℂ} {b : Fin q → R4 → ℂ} (he : List.ofFn a = List.ofFn b) : complexTuple a = complexTuple b := by have e : p = q := (by simpa using congrArg List.length he); subst q; rw [List.ofFn_injective he]
end TupleConcat  end YangMills.Construction.EuclideanFunctionals  namespace YangMills.Construction.EuclideanFunctionals  open Filter Topology  namespace SharpNormC1
def ReImParts (c : SharpScale) : Prop := ∀ f ∈ C1c ℂ, (fun x => (f x).re) ∈ C1c ℝ ∧ (fun x => (f x).im) ∈ C1c ℝ ∧ supp (fun x => (f x).re) ∪ supp (fun x => (f x).im) ⊆ supp f ∧ c.sharpNorm (fun x => (f x).re) ≤ c.sharpNorm f ∧ c.sharpNorm (fun x => (f x).im) ≤ c.sharpNorm f
def SharpTendstoOfC1 (c : SharpScale) : Prop := ∀ (fs : ℕ → R4 → ℂ) (f : R4 → ℂ), (∀ j, 1 ≤ j → fs j ∈ C1c ℂ) → f ∈ C1c ℂ → TendstoC1 fs f → Tendsto (fun j => c.sharpNorm (fs j - f)) atTop (𝓝 0)
def Main : Prop := ∀ c : SharpScale, ReImParts c ∧ SharpTendstoOfC1 c
