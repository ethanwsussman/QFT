import YangMills.Gibbs.Reflection.PeriodicGibbsStatesAreInvariantUnderLinkMirrors
import YangMills.Gibbs.Fields.TwoWaysOfNamingALatticeMirror
open YangMills.Construction.NormalFamilies YangMills.Construction.LatticeConventions
open scoped ComplexConjugate Matrix
namespace YangMills.Construction.InfiniteLattice.LatticeMirrorNaming
theorem statement_holds : LatticeMirrorNaming.Statement := by
  intro a _ Q hQ; obtain ⟨R, hR⟩ := (NormalHyperplane.toMirrorPair hQ).exists_latticeMirror_pair
  let P := NormalLevelPair.ofLatticeMirror R
  have h : (P.normal = Q.normal ∧ P.level = Q.level) ∨ (P.normal = -Q.normal ∧ P.level = -Q.level) := hR
  suffices hs : ∃ ε : ℤˣ, Q.reflect = reflectAcross P.normal P.level ∧
      Q.upperHalfSpace = NormalFamilies.closedHalfSpace P.normal P.level ε ∧
      Q.lowerHalfSpace = NormalFamilies.closedHalfSpace P.normal P.level (-ε) by
    obtain ⟨ε, hr, hu, hl⟩ := hs
    have he : NormalHyperplane.reflectSymmetry hQ = P.reflectSymmetry :=
      ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext hr
    exact ⟨P, ε, hr, fun F _ => congrArg (fun r : LatticeSymmetry a => fun U => conj (r.actOn F U)) he,
      congrArg (regionObservables a) hu, congrArg (regionObservables a) hl⟩
  simp only [NormalHyperplane.reflect_eq_hyperplaneReflect, reflectAcross_eq_hyperplaneReflect]
  rcases h with ⟨hn, hc⟩ | ⟨hn, hc⟩
  · refine ⟨1, by rw [hn, hc], ?_, ?_⟩ <;> ext x <;> simp [hn, hc, NormalHyperplane.upperHalfSpace,
      NormalHyperplane.lowerHalfSpace, NormalFamilies.closedHalfSpace, euclidDot, dotProduct]
  · refine ⟨-1, by rw [hn, hc, ReflectionPositivity.MirrorHyperplanes.hyperplaneReflect_neg], ?_, ?_⟩ <;>
      ext x <;> simp [hn, hc, NormalHyperplane.upperHalfSpace, NormalHyperplane.lowerHalfSpace,
        NormalFamilies.closedHalfSpace, euclidDot, dotProduct]
end YangMills.Construction.InfiniteLattice.LatticeMirrorNaming
