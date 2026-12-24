import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Fields.ReconstructionAtALatticeMirrorProof
import YangMills.Gibbs.Fields.BondsAndCutPlaquettesAtAMirror
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
open Set
open scoped ComplexConjugate Matrix
open MeasureTheory

namespace YangMills.Construction.NormalFamilies
open YangMills.Construction.InfiniteLattice
def ReflectionIdentities.Statement : Prop := ∀ (P : NormalLevelPair 1) (G : GaugeField 1 → ℂ),
    G ∈ halfSpaceObservables 1 P.normal P.level (-1) →
    let G' := P.conjReflectObservable G
    G' ∈ halfSpaceObservables 1 P.normal P.level 1 ∧ P.conjReflectObservable G * G = G' * P.conjReflectObservable G'

open InfiniteLattice
namespace ReflectionIdentities
theorem image_reflectAcross_closedHalfSpace {n : AmbientSpace} (hnn : n ⬝ᵥ dualVector n = 1)
    (c : ℝ) (ε : ℤˣ) : reflectAcross n c '' closedHalfSpace n c ε = closedHalfSpace n c (-ε) := by
  rw [(reflectAcross_involutive hnn c).image_eq_preimage_symm]; ext x
  simp only [closedHalfSpace, mem_preimage, mem_setOf_eq, dotProduct_reflectAcross hnn]
  push_cast; rw [show 2 * c - n ⬝ᵥ x - c = -(n ⬝ᵥ x - c) by ring, mul_neg, neg_mul]
theorem reflectObservable_reflectObservable (_hProp : Properties.Statement)
    (P : NormalLevelPair 1) (F : GaugeField 1 → ℂ) : P.reflectObservable (P.reflectObservable F) = F := by
  exact funext fun U => congrArg F (OpenCylinder.turn_pullback_involutive P U)
theorem holds (hProp : Properties.Statement) (hSym : FieldSpace.SymmetryProperties) :
    ReflectionIdentities.Statement := by
  intro P F hF; have hnn := (hProp P.normal P.normal_mem).1
  have himg := (hSym 1 one_pos).1 P.reflectSymmetry (closedHalfSpace P.normal P.level (-1)) F hF
  simp only [LatticeSymmetry.imageSet, NormalLevelPair.reflectSymmetry,
    image_reflectAcross_closedHalfSpace hnn, neg_neg] at himg
  refine ⟨⟨IsBoundedObservable.conj himg.1, ?_⟩, ?_⟩
  · exact Complex.continuous_conj.measurable.comp
      (himg.2 : Measurable[regionSigma (closedHalfSpace P.normal P.level 1)] _)
  · have he : P.conjReflectObservable (P.conjReflectObservable F) = F := funext fun U => by
      change conj (conj (P.reflectObservable (P.reflectObservable F) U)) = F U
      rw [reflectObservable_reflectObservable hProp]; simp
    rw [he]
end ReflectionIdentities

open PeriodicLattice (coordVec)
namespace ReflectionPairShift
theorem reflectionPairsGiveShift : ReflectionPairsGiveShift := by
  intro i; have hmem : coordVec i ∈ normalSet := Or.inl ⟨i, rfl⟩
  have hq : normSq (coordVec i) = 1 := by simp [normSq_eq_dotProduct, coordVec]
  have hdual : dualVector (coordVec i) = coordVec i := by simp [dualVector, hq]
  have allowed (k : ℤ) : IsAllowedLevel 1 (coordVec i) ((k : ℝ) / 2) := by
    rw [isAllowedLevel_one_iff, hq]; exact ⟨fun _ => ⟨k, rfl⟩, by norm_num⟩
  have h₀ : IsAllowedLevel 1 (coordVec i) 0 := by simpa using allowed 0
  have h₁ : IsAllowedLevel 1 (coordVec i) (1 / 2) := by simpa using allowed 1
  have h₃ : IsAllowedLevel 1 (coordVec i) (3 / 2) := by simpa using allowed 3
  refine ⟨⟨_, hmem, _, h₀⟩, ⟨_, hmem, _, h₁⟩, ⟨_, hmem, _, h₃⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · funext x; change reflectAcross _ _ (reflectAcross _ _ x) = x + coordVec i
    rw [ReflectionIdentities.reflectAcross_reflectAcross (dotProduct_dualVector hmem), hdual]; norm_num
  · funext x; change reflectAcross _ _ (reflectAcross _ _ x) = x + (coordVec i + coordVec i)
    rw [ReflectionIdentities.reflectAcross_reflectAcross (dotProduct_dualVector hmem), hdual]
    norm_num [two_smul]
end ReflectionPairShift
end YangMills.Construction.NormalFamilies
