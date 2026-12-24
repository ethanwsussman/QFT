import YangMills.Response.Model.LimitsFromTheTop
import YangMills.Gibbs.Reflection.LatticeScalarProducts
import YangMills.Gibbs.Towers.IsometriesAreOrthogonalMotions
open Filter Function Topology
open scoped Matrix
noncomputable section
namespace YangMills.Construction.SeparatedTuples.BasicFacts
open InfiniteLattice (AmbientSpace)
structure IsRigidMotion (r : AmbientSpace → AmbientSpace) : Prop where
  continuous : Continuous r
  contDiff_invMap : ContDiff ℝ 1 (invMap r)
  right_inverse : ∀ y, r (invMap r y) = y
  left_inverse : ∀ x, invMap r (r x) = x
theorem isRigidMotion_of_isEuclidIsometry (hm : Tower.OrthogonalMotions.IsometryOfSpaceIsAffine)
    {r : AmbientSpace → AmbientSpace} (hr : IsEuclidIsometry r) : IsRigidMotion r := by
  obtain ⟨R, hR, v, hv⟩ := hm r hr
  let s : AmbientSpace → AmbientSpace := fun y => Rᵀ *ᵥ (y - v)
  have hrs (y) : r (s y) = y := by simp [s, hv, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).1 hR]
  have hsr (x) : s (r x) = x := by simp [s, hv, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).1 hR]
  have hinv : invMap r = s := invFun_eq_of_injective_of_rightInverse (LeftInverse.injective hsr) hrs
  refine ⟨?_, ?_, hinv.symm ▸ hrs, hinv.symm ▸ hsr⟩
  · have he : r = fun x => R *ᵥ x + v := funext hv
    exact he.symm ▸ (Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const
  · rw [hinv]
    exact (show ContDiff ℝ 1 (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Rᵀ)) from
      ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const)
variable {r : AmbientSpace → AmbientSpace}
def IsRigidMotion.toHomeomorph (h : IsRigidMotion r) : AmbientSpace ≃ₜ AmbientSpace where
  toFun := r
  invFun := invMap r
  left_inv := h.left_inverse
  right_inv := h.right_inverse
  continuous_toFun := h.continuous
  continuous_invFun := h.contDiff_invMap.continuous
theorem IsRigidMotion.injective (h : IsRigidMotion r) : Injective r := LeftInverse.injective h.left_inverse
theorem IsRigidMotion.tsupport_comp_invMap (h : IsRigidMotion r) (f : RealValued) :
    tsupport (f ∘ invMap r) = r '' tsupport f :=
  (tsupport_comp_eq_preimage f h.toHomeomorph.symm).trans (h.toHomeomorph.toEquiv.image_eq_preimage_symm _).symm
theorem isDisjointlySupported_pushList (h : IsRigidMotion r) {X : List RealValued}
    (hX : IsDisjointlySupported X) : IsDisjointlySupported (pushList r X) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; have hc := hX.1 f hf
    refine ⟨ContDiff.comp (show ContDiff ℝ 1 f from hc.1) h.contDiff_invMap, ?_⟩
    show IsCompact (tsupport (f ∘ invMap r))
    rw [h.tsupport_comp_invMap]; exact IsCompact.image hc.2 h.continuous
  · suffices hp : X.Pairwise fun a b =>
        Disjoint (tsupport (a ∘ invMap r)) (tsupport (b ∘ invMap r)) from List.pairwise_map.2 hp
    · exact hX.2.imp (by
              intro a b hab; rw [h.tsupport_comp_invMap, h.tsupport_comp_invMap]
              exact (Set.disjoint_image_iff h.injective).2 hab)
theorem push_val (h : IsRigidMotion r) (X : SepTuple) : (push r X).1 = pushList r X.1 := by
  rw [push, dite_eq_left (isDisjointlySupported_pushList h X.2)]
theorem mem_push (h : IsRigidMotion r) {X : SepTuple} {g : RealValued} :
    g ∈ (push r X).1 ↔ ∃ f ∈ X.1, f ∘ invMap r = g := by rw [push_val h, pushList, List.mem_map]
theorem composable_push (h : IsRigidMotion r) (X Y : SepTuple) :
    SepTuple.Composable (push r X) (push r Y) ↔ SepTuple.Composable X Y := ⟨fun hd f hf g hg => by
    have hfg := hd _ ((mem_push h).2 ⟨f, hf, rfl⟩) _ ((mem_push h).2 ⟨g, hg, rfl⟩)
    rw [h.tsupport_comp_invMap, h.tsupport_comp_invMap] at hfg
    exact (Set.disjoint_image_iff h.injective).1 hfg,
    fun hd f' hf' g' hg' => by
      obtain ⟨f, hf, rfl⟩ := (mem_push h).1 hf'; obtain ⟨g, hg, rfl⟩ := (mem_push h).1 hg'
      rw [h.tsupport_comp_invMap, h.tsupport_comp_invMap]
      exact (Set.disjoint_image_iff h.injective).2 (hd f hf g hg)⟩
theorem juxt_push (h : IsRigidMotion r) (X Y : SepTuple) :
    SepTuple.juxt (push r X) (push r Y) = push r (SepTuple.juxt X Y) := by
  by_cases hd : SepTuple.Composable X Y
  · apply Subtype.ext
    rw [SepTuple.juxt_val ((composable_push h X Y).2 hd), push_val h, push_val h, push_val h, SepTuple.juxt_val hd]
    simp [pushList]
  · have hd' := mt (composable_push h X Y).1 hd
    have e1 : SepTuple.juxt X Y = SepTuple.nil := by simp [SepTuple.juxt, hd]
    suffices e2 : SepTuple.juxt (push r X) (push r Y) = SepTuple.nil by rw [e1, e2, push_nil]
    · simp [SepTuple.juxt, hd']
theorem reflectedJuxtapositionAtHyperplane (hm : Tower.OrthogonalMotions.IsometryOfSpaceIsAffine) :
    ReflectedJuxtapositionAtHyperplane := fun M X Y hX hY => by
  have hn := Mirrors.dotProduct_self_ne_zero_of_mem M.normalVec_mem
  have h : IsRigidMotion M.reflect := isRigidMotion_of_isEuclidIsometry hm
    (InfiniteLattice.euclidNormVec_hyperplaneReflect_sub hn M.offset)
  have hside (g) (hg : g ∈ (push M.reflect X).1) : tsupport g ⊆ {x | M.normalVec ⬝ᵥ x < M.offset} := by
    obtain ⟨f, hf, rfl⟩ := (mem_push h).1 hg
    rw [h.tsupport_comp_invMap]; rintro _ ⟨x, hx, rfl⟩
    have hx' : M.offset < M.normalVec ⬝ᵥ x := hX f hf hx
    have he := InfiniteLattice.dotProduct_hyperplaneReflect_sub hn M.offset x
    exact sub_neg.mp (he.trans_lt (neg_neg_of_pos (sub_pos.mpr hx')))
  refine ⟨hside, fun g hg k hk => Set.disjoint_left.2 fun x hx hx' => ?_⟩
  have hp := hY k hk hx'
  change M.offset < M.normalVec ⬝ᵥ x at hp; exact lt_asymm (hside g hg hx) hp
alias pushSpan_basisVec := _root_.YangMills.Construction.ReflectionPositivity.LatticeScalarProduct.pushSpan_basisVec
theorem formalSpan_linearMap_ext {A B : FormalSpan →ₗ[ℂ] FormalSpan}
    (h : ∀ X, A (basisVec X) = B (basisVec X)) : A = B :=
  Finsupp.lhom_ext' fun X => LinearMap.ext_ring (by simpa [basisVec] using h X)
theorem push_comp {r r' : AmbientSpace → AmbientSpace} (h : IsRigidMotion r)
    (h' : IsRigidMotion r') (hc : IsRigidMotion (r ∘ r')) (X : SepTuple) :
    push (r ∘ r') X = push r (push r' X) := by
  apply Subtype.ext; rw [push_val hc, push_val h, push_val h']
  have hinv : invMap (r ∘ r') = invMap r' ∘ invMap r := funext fun y => by
    simpa [Function.comp, h'.right_inverse, h.right_inverse] using (hc.left_inverse (invMap r' (invMap r y)))
  simp only [pushList, hinv, List.map_map]; rfl
section
variable (hm : Tower.OrthogonalMotions.IsometryOfSpaceIsAffine)
include hm
theorem pushSpan_comp {r r' : AmbientSpace → AmbientSpace} (hr : IsEuclidIsometry r)
    (hr' : IsEuclidIsometry r') (F : FormalSpan) : pushSpan (r ∘ r') F = pushSpan r (pushSpan r' F) := by
  have h := isRigidMotion_of_isEuclidIsometry hm hr
  have h' := isRigidMotion_of_isEuclidIsometry hm hr'
  have hc := isRigidMotion_of_isEuclidIsometry hm (r := r ∘ r') (fun x y => (hr (r' x) (r' y)).trans (hr' x y))
  suffices he : pushSpan (r ∘ r') = pushSpan r ∘ₗ pushSpan r' from LinearMap.congr_fun he F
  · exact formalSpan_linearMap_ext fun X => by
            simp only [LinearMap.comp_apply, pushSpan_basisVec, push_comp h h' hc X]
end
theorem formalMul_pushSpan (h : IsRigidMotion r) (G G' : FormalSpan) :
    formalMul (pushSpan r G) (pushSpan r G') = pushSpan r (formalMul G G') := by
  rw [formalSpan_eq_sum G, formalSpan_eq_sum G']
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pushSpan_basisVec,
    formalMul_basisVec, juxt_push h]
theorem pushSpanProperties (hm : Tower.OrthogonalMotions.IsometryOfSpaceIsAffine) :
    PushSpanProperties := fun r r' hr hr' v v' F => by
  have h := isRigidMotion_of_isEuclidIsometry hm hr
  refine ⟨pushSpan_comp hm hr hr' F, ?_, ReflectionPositivity.LatticeScalarProduct.pushSpan_translate_zero F,
    ReflectionPositivity.LatticeScalarProduct.conjugation_pushSpan r F, ?_, formalMul_pushSpan h⟩
  · rw [← pushSpan_comp hm (isEuclidIsometry_translate v) (isEuclidIsometry_translate v') F]
    suffices he : translate v ∘ translate v' = translate (v + v') by rw [he]
    · funext x; simp only [Function.comp, translate]; abel
  · intro U V hUV X hX g hg; obtain ⟨f,hf,rfl⟩ := (mem_push h).1 hg
    rw [h.tsupport_comp_invMap]; exact (Set.image_mono (hX f hf)).trans hUV
theorem mainFacts (h₁ : Tower.OrthogonalMotions.IsometryOfSpaceIsAffine) : MainFacts :=
  ⟨reflectedJuxtapositionAtHyperplane h₁, pushSpanProperties h₁⟩
end YangMills.Construction.SeparatedTuples.BasicFacts
end
