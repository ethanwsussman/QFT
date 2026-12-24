import YangMills.Continuum.Tests.ClusteringFromTuplesToSchwartzFunctions
import YangMills.Continuum.Tests.TranslationsAsMotionsAndSmoothSeparatedTuples
import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
import YangMills.Continuum.Limits.RepresentativeAndTheIdentificationsProof
namespace YangMills.Construction
open ConfigSpace (FlatSequence)
open Filter Topology
namespace LimitTheorem.ComponentConditions
open TestSpaces (SepTupleOfCard sepTuple_ext)
open Motions (RigidMotion actOnTuple actOnPointFun)
open TupleLists (toList ofList ofList_toList toList_ofList)
open UpperHalfTensors (actOnTuple_mem_disjointSupportTuples translateMotion translateMotion_toFun)
open HilbertSpaceBasics (IsPosSemidef)
open SeparatedTuples ReflectionPositivity.TupleForm
variable {σ : TupleFunctional} {T : FlatSequence}
theorem invMap_toFun (r : RigidMotion) : SeparatedTuples.invMap r.toFun = r.invFun :=
  Function.invFun_eq_of_injective_of_rightInverse (Function.LeftInverse.injective r.invFun_toFun) r.toFun_invFun
theorem push_toList (r : RigidMotion) {n : ℕ} (X Y : SepTupleOfCard n) (hY : Y.1 = actOnTuple r X.1) :
    SeparatedTuples.push r.toFun (toList ⟨n, X⟩) = toList ⟨n, Y⟩ := by
  have hlist : SeparatedTuples.pushList r.toFun (toList ⟨n, X⟩).1 = List.ofFn Y.1 := by
    rw [hY]
    simp only [SeparatedTuples.pushList, toList, invMap_toFun, List.map_ofFn, Function.comp_def]; rfl
  have hsep : SeparatedTuples.IsDisjointlySupported (SeparatedTuples.pushList r.toFun (toList ⟨n, X⟩).1) :=
    hlist ▸ TupleLists.isDisjointlySupported_ofFn _
  rw [SeparatedTuples.push, dif_pos hsep]; exact Subtype.ext hlist
theorem evalOnMap_eq_of_invariant {r : RigidMotion} (h : σ.IsInvariant r.toFun) {n : ℕ}
    (X Y : SepTupleOfCard n) (hY : Y.1 = actOnTuple r X.1) : evalOnMap σ ⟨n, Y⟩ = evalOnMap σ ⟨n, X⟩ := by
  have h₁ := h (toList ⟨n, X⟩); rwa [push_toList r X Y hY] at h₁
theorem sepTupleInvariant_of (ht : ∀ v, σ.IsInvariant (SeparatedTuples.translate v))
    (hr : IsO4InvariantFunctional σ) (r : RigidMotion) (n : ℕ) : TestSpaces.SepTupleInvariant (evalOnMap σ) n r := by
  intro X Y _ hY; let R₀ : Orthogonal.orthogonalGroupFour := ⟨r.mat, r.mat_mem⟩
  let Z : SepTupleOfCard n := ⟨actOnTuple (ofOrthogonal R₀) X.1, actOnTuple_mem_disjointSupportTuples _ X.2⟩
  have e₁ : evalOnMap σ ⟨n, Z⟩ = evalOnMap σ ⟨n, X⟩ := evalOnMap_eq_of_invariant (r := ofOrthogonal R₀) (hr R₀) X Z rfl
  have hZ : Y.1 = actOnTuple (translateMotion r.shift) Z.1 := by
    rw [hY]; funext i u
    simp [Z, R₀, actOnTuple, actOnPointFun, RigidMotion.invFun, translateMotion, ofOrthogonal]
  exact (evalOnMap_eq_of_invariant (r := translateMotion r.shift)
    (by rw [translateMotion_toFun]; exact ht _) Z Y hZ).trans e₁
theorem evalOnMap_ofList (σ : TupleFunctional) (Z : SepTuple) : evalOnMap σ (ofList Z) = σ Z := by rw [evalOnMap, toList_ofList]
theorem ofList_reorder (T' : SeparatedTuples.SepTuple) (τ : Equiv.Perm (Fin T'.1.length))
    (Y : SepTupleOfCard T'.1.length) (hY : Y.1 = T'.1.get ∘ τ) : ofList (T'.reorder τ) = ⟨_, Y⟩ := by
  have he : T'.reorder τ = toList ⟨_, Y⟩ := Subtype.ext (congrArg List.ofFn hY.symm)
  rw [he, ofList_toList]
theorem sepTupleSymmetric_of (h : σ.IsPermInvariant) (n : ℕ) : TestSpaces.SepTupleSymmetric (evalOnMap σ) n := by
  have key : ∀ (Z : TestSpaces.SepTuple) (Y : SepTupleOfCard Z.1) (τ : Equiv.Perm (Fin Z.1)),
      Y.1 = Z.2.1 ∘ τ → evalOnMap σ ⟨Z.1, Y⟩ = evalOnMap σ Z := fun Z => by
    obtain ⟨T', rfl⟩ : ∃ T', Z = ofList T' := ⟨toList Z, (ofList_toList Z).symm⟩
    intro Y τ hY; change evalOnMap σ ⟨T'.1.length, Y⟩ = _
    simpa only [← ofList_reorder T' τ Y hY, evalOnMap_ofList] using! h T' τ
  exact fun ς X Y _ hY => key ⟨n, X⟩ Y ς hY
theorem linearExtension_evalOnMap : WightmanReconstruction.linearExtension (evalOnMap σ) = σ.spanExtension := by
  exact congrArg SeparatedTuples.linearExtend (funext fun X => congrArg Complex.ofReal (evalOnMap_ofList σ X))
theorem isFormPositive_of (h : IsPosSemidef (reflectionForm σ)) :
    ReflectionPositivityFromValues.IsFormPositive (evalOnMap σ) := fun F => by
  have hF := Complex.le_def.1 (h.nonneg F); exact (@linearExtension_evalOnMap σ).symm ▸ ⟨hF.2.symm, hF.1⟩
theorem os_of_tuple_symmetries
    (hcarry : TestSpaces.SchwingerPropertiesTransfer) (hrp : ReflectionPositivityFromValues.Statement)
    {σ : TupleFunctional} (hσ : TestSpaces.IsSepFunctional (evalOnMap σ))
    (ht : ∀ v, σ.IsInvariant (SeparatedTuples.translate v)) (hr : IsO4InvariantFunctional σ) (hsym : σ.IsPermInvariant)
    (hpos : IsPosSemidef (reflectionForm σ)) {T : FlatSequence} (hT : HasSchwingerSequence σ T) :
    ConfigSpace.IsEuclidInvariant T ∧ ConfigSpace.IsOSPositive T ∧
    ConfigSpace.IsPermSymmetric T ∧ ConfigSpace.IsReflectionReal T := by
  have hSch := hT.2
  obtain ⟨k, c, hbd⟩ := TestSpaces.bounds_of_schwinger_family hσ hSch
  have hpt := hcarry (evalOnMap σ) _ k c hbd
  exact ⟨fun m φ r => (hpt (m+1) (Nat.succ_pos m) φ).1 r (sepTupleInvariant_of ht hr r (m+1)),
    hrp (evalOnMap σ) T hσ hSch (isFormPositive_of hpos),
    fun m φ ς => (hpt (m+1) (Nat.succ_pos m) φ).2.1 (sepTupleSymmetric_of hsym (m+1)) ς,
    fun m φ => (hpt (m+1) (Nat.succ_pos m) φ).2.2 (sepTupleInvariant_of ht hr _ (m+1))⟩
open InfiniteLattice (AmbientSpace)
open TorusMetric (euclidNormVec)
theorem tendsto_juxt_translate {σ : TupleFunctional} (hfar : ClustersAtInfinity σ)
    (X Y : SepTuple) {v : AmbientSpace} (hv : v ≠ 0) : Tendsto
    (fun t : ℝ => σ (SepTuple.juxt X (push (SeparatedTuples.translate (t • v)) Y))) atTop (𝓝 (σ X * σ Y)) := by
  obtain ⟨C, r, hC⟩ := hfar X Y
  have hnorm : Tendsto (fun t : ℝ => euclidNormVec (t • v)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℝ => t * ‖v‖) ?_ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hv))
    refine fun t => le_trans ?_ (SeparatedTuplesR4.norm_le_euclidNormVec (t • v))
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hpow : Tendsto (fun t : ℝ => euclidNormVec (t • v) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp hnorm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((hnorm.eventually_ge_atTop r).mono fun t ht => ?_)
    (show Tendsto (fun t : ℝ => C * (euclidNormVec (t • v) ^ 2)⁻¹) atTop (𝓝 0) from
      by simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul C)
  exact (hC (t • v) ht).2
theorem cluster_of_tuple_bounds {σ : TupleFunctional} {T : FlatSequence}
    (hfun : TestSpaces.IsSepFunctional (evalOnMap σ)) (ht : ∀ v, σ.IsInvariant (SeparatedTuples.translate v))
    (h : IsPosSemidef (reflectionForm σ)) (hT : HasSchwingerSequence σ T) (hfar : ClustersAtInfinity σ)
    (hTr : WightmanReconstruction.ClusteringTransfer.Statement) : ConfigSpace.HasClusterProperty T := by
  have hinv : WightmanReconstruction.IsTranslationInvariant (evalOnMap σ) := fun y X => by
    exact evalOnMap_eq_of_invariant (r := translateMotion y) (by rw [translateMotion_toFun]; exact ht y) X.2 _ rfl
  refine @fun f g hf hg v hvz hv₀ => hTr _ T v hfun hinv (isFormPositive_of h) hT.2 hvz ?_ f g hf hg
  intro X _ Y _; simp only [evalOnMap_ofList]; exact tendsto_juxt_translate hfar _ _ hv₀
/-- Spatial clustering and the other OS properties follow before constructing any scalar field. -/
theorem osFromConditions (hcarry : TestSpaces.SchwingerPropertiesTransfer)
    (hrp : ReflectionPositivityFromValues.Statement)
    (hTr : WightmanReconstruction.ClusteringTransfer.Statement) : OSFromConditionsStatement := by
  rintro C σ h hfun ht hr hsym ⟨T, hT, hb⟩ hfar
  obtain ⟨hE1, hE2, hE3, hReal⟩ := os_of_tuple_symmetries hcarry hrp hfun ht hr hsym h hT
  exact ⟨T, hT, hb, hE1, hE2, hE3, cluster_of_tuple_bounds hfun ht h hT hfar hTr, hReal⟩
end LimitTheorem.ComponentConditions
end YangMills.Construction
