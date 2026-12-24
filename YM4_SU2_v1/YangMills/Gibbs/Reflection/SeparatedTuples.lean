import YangMills.Gibbs.Reflection.LatticeRepresentatives
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
open Filter Set Topology
noncomputable section
namespace YangMills.Construction.ReflectionPositivity
open TestFunctions TorusMetric
abbrev Space : Type := Fin 4 → ℝ
abbrev ScalarField : Type := Space → ℝ
abbrev Tuple := SeparatedTuples.SepTuple
abbrev tuplesSupportedIn := SeparatedTuples.supportedIn
abbrev Concatenable := SeparatedTuples.SepTuple.Composable
abbrev concat := SeparatedTuples.SepTuple.glue
alias concatenable_of_disjoint := SeparatedTuples.composable_of_mem_supportedIn
structure EuclidIsometry where
  toFun : Space → Space
  preserves_dist : ∀ x y, euclidNormVec (toFun x - toFun y) = euclidNormVec (x - y)
namespace EuclidIsometry
theorem contDiff_toFun (r : EuclidIsometry) : ContDiff ℝ 1 r.toFun :=
  AmbientPoints.contDiff_of_preservesDist r.preserves_dist
theorem bijective_toFun (r : EuclidIsometry) : Function.Bijective r.toFun :=
  AmbientPoints.bijective_of_preservesDist r.preserves_dist
def toPerm (r : EuclidIsometry) : Space ≃ Space := Equiv.ofBijective r.toFun r.bijective_toFun
def symm (r : EuclidIsometry) : EuclidIsometry where
  toFun := r.toPerm.symm
  preserves_dist x y := by
    rw [← r.preserves_dist]
    have h : ∀ z, r.toFun (r.toPerm.symm z) = z := r.toPerm.apply_symm_apply; rw [h, h]
theorem toFun_symm (r : EuclidIsometry) (x : Space) : r.toFun (r.symm.toFun x) = x := r.toPerm.apply_symm_apply x
def toHomeo (r : EuclidIsometry) : Space ≃ₜ Space where
  toEquiv := r.toPerm
  continuous_toFun := r.contDiff_toFun.continuous
  continuous_invFun := r.symm.contDiff_toFun.continuous
def translate (v : Space) : EuclidIsometry where
  toFun x := x + v
  preserves_dist x y := by simp
theorem symm_translate (v x : Space) : (translate v).symm.toFun x = x - v := by
  apply (translate v).bijective_toFun.1; rw [toFun_symm]; simp [translate]
end EuclidIsometry
open EuclidIsometry
def pushFn (r : EuclidIsometry) (f : ScalarField) : ScalarField := f ∘ r.symm.toFun
theorem tsupport_pushFn (r : EuclidIsometry) (f : ScalarField) :
    tsupport (pushFn r f) = r.symm.toFun ⁻¹' tsupport f := tsupport_comp_eq_preimage f r.toHomeo.symm
theorem map_pushFn_mem (r : EuclidIsometry) (X : Tuple) :
    SeparatedTuples.IsDisjointlySupported (X.1.map (pushFn r)) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h₁, h₂⟩ := X.2.1 f hf; refine ⟨ContDiff.comp h₁ r.symm.contDiff_toFun, ?_⟩
    change IsCompact (tsupport (pushFn r f))
    simpa only [tsupport_pushFn] using! r.toHomeo.symm.isCompact_preimage.2 h₂
  · refine List.pairwise_map.2 (X.2.2.imp fun h => ?_)
    rw [tsupport_pushFn, tsupport_pushFn]; exact h.preimage _
def push (r : EuclidIsometry) (X : Tuple) : Tuple := ⟨X.1.map (pushFn r), map_pushFn_mem r X⟩
theorem push_translate (v : Space) (X : Tuple) : (push (translate v) X).1 = X.1.map fun f x => f (x - v) := by
  exact List.map_congr_left fun f _ => funext fun x => by simp [pushFn, symm_translate]
theorem push_eq (r : EuclidIsometry) (X : Tuple) : SeparatedTuples.push r.toFun X = push r X := by
  have hi : SeparatedTuples.invMap r.toFun = r.symm.toFun := funext fun x =>
    r.bijective_toFun.1 (((Function.rightInverse_invFun r.bijective_toFun.2) x).trans (r.toFun_symm x).symm)
  have he : SeparatedTuples.pushList r.toFun X.1 = (push r X).1 := by rw [SeparatedTuples.pushList, hi]; rfl
  have hv : SeparatedTuples.IsDisjointlySupported (SeparatedTuples.pushList r.toFun X.1) := he.symm ▸ (push r X).2
  rw [SeparatedTuples.push, dif_pos hv]; exact Subtype.ext he
theorem push_translate_eq (v : Space) (X : Tuple) :
    SeparatedTuples.push (SeparatedTuples.translate v) X = push (translate v) X := push_eq (translate v) X
def IsNormalizedFunctional (σ : Tuple → ℝ) : Prop := σ SeparatedTuples.SepTuple.nil = 1
def IsAdmissiblyContinuous (σ : Tuple → ℝ) : Prop := ∀ (n₀ : ℕ) (seq : ℕ → Tuple) (X : Tuple),
    SeparatedTuples.TendstoAdmissibly n₀ seq X → Tendsto (fun n => σ (seq n)) atTop (𝓝 (σ X))
end YangMills.Construction.ReflectionPositivity
