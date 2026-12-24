import YangMills.Gibbs.Chessboard.MirrorGroupAndPeriodicWeights
import YangMills.Gibbs.Coordinates.WilsonMeasureIsometryInvarianceProof
import YangMills.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof
import YangMills.Gibbs.Towers.IsometriesAreOrthogonalMotions
import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof
open Set

namespace YangMills.Construction.ChessboardTori
namespace TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
noncomputable def planeReflection (κ : ℤ) : D.LatticeSym :=
  T.grid.toLatticeSym ⟨T.grid.reflectPerm T.axis κ, Subgroup.subset_closure ⟨(T.axis, κ), rfl⟩⟩
end TransferSetup
def SlabSymmetries.Statement : Prop := ∀ (D : ChessboardSetup) (T : TransferSetup D) (m : SlabCount) (k : ℤ),
    let θ := (T.torusPeriods m).quotientMap (T.planeReflection (k + 1))
    (∀ U : (T.torusPeriods m).GaugeConfig, T.slabRestriction m (k : ZMod (m : ℕ)) ((T.torusPeriods m).pullback θ U) =
        T.slabReverse (T.slabRestriction m ((k + 1 : ℤ) : ZMod (m : ℕ)) U)) ∧
    T.reflectConj T.wilsonSlabBoltzmann = T.wilsonSlabBoltzmann

namespace InducedQuotientMaps
open Set MeasureTheory
open YangMills.Construction.InfiniteLattice (AmbientSpace)
variable {D : ChessboardSetup}
namespace OnQuotient
variable {P : PeriodSubgroup D}
theorem inducesMap_apply {r : D.LatticeSym} {f : P.TorusSpace → P.TorusSpace}
    (hf : P.InducesMap r f) (x : AmbientSpace) : f (P.proj x) = P.proj (r.toFun x) := (congrFun hf x).symm
theorem mapEdge_eq_of {s : P.TorusSpace → P.TorusSpace} {b c : P.DirectedEdge} (ht : (c.source : P.TorusSpace) =
    s b.source) (hh : (c.target : P.TorusSpace) = s b.target) : P.mapEdge s b = c := by
  have h : ((P.mapEdge s b).source : P.TorusSpace) = s b.source ∧ ((P.mapEdge s b).target : P.TorusSpace) =
    s b.target := Classical.epsilon_spec (p := fun b' : P.DirectedEdge =>
    (b'.source : P.TorusSpace) = s b.source ∧ (b'.target : P.TorusSpace) = s b.target) ⟨c, ht, hh⟩
  exact BoxTorus.DirectedEdge.ext (Subtype.ext (h.1.trans ht.symm)) (Subtype.ext (h.2.trans hh.symm))
theorem edgeVariable_flip (U : P.GaugeConfig) (c : P.DirectedEdge) :
    BoxTorus.edgeVariable U c.flip = (BoxTorus.edgeVariable U c)⁻¹ := by
  by_cases h : c.IsForward
  · simp only [BoxTorus.edgeVariable, dif_pos h, dif_neg (BoxTorusQuotient.not_isForward_flip P h)]; rfl
  · simp only [BoxTorus.edgeVariable, dif_pos (BoxTorus.DirectedEdge.flip_isForward h), dif_neg h, inv_inv]
/-- To pull back an edge variable it suffices to identify the images of its endpoints. -/
theorem edgeVariable_pullback {f : P.TorusSpace → P.TorusSpace} (U : P.GaugeConfig)
    {b c : P.DirectedEdge} (hs : (c.source : P.TorusSpace) = f b.source) (ht : (c.target : P.TorusSpace) = f b.target) :
    BoxTorus.edgeVariable (P.pullback f U) b = BoxTorus.edgeVariable U c := by
  by_cases h : b.IsForward
  · rw [BoxTorus.edgeVariable, dif_pos h]; exact congrArg (BoxTorus.edgeVariable U) (mapEdge_eq_of hs ht)
  · rw [BoxTorus.edgeVariable, dif_neg h]; change (BoxTorus.edgeVariable U (P.mapEdge f b.flip))⁻¹ = _
    rw [mapEdge_eq_of (b := b.flip) (c := c.flip) ht hs, edgeVariable_flip, inv_inv]
variable {r : D.LatticeSym} {f : P.TorusSpace → P.TorusSpace}
variable (hQF : ProjOnEdgesAndFaces.Statement)
include hQF in
theorem liftGaugeField_pullback (hf : P.InducesMap r f) (U : P.GaugeConfig) :
    P.liftGaugeField (P.pullback f U) = r.pullbackField (P.liftGaugeField U) := by
  have h1 (V) : P.liftGaugeField V = ⟨P.liftField V, (hQF D P).2.2.1 V⟩ := dif_pos _; rw [h1, h1]
  exact Subtype.ext (funext fun b => edgeVariable_pullback U (b := P.projEdge b) (c := P.projEdge (r.linkMap b))
    (inducesMap_apply hf b.initial).symm (inducesMap_apply hf b.terminal).symm)
end OnQuotient
open OnQuotient
theorem quotientMaps (hQF : ProjOnEdgesAndFaces.Statement) : QuotientMapsStatement := fun D P g μ k => by
  let r := g.toLatticeSym (g.reflectElem μ k)
  have hf : P.InducesMap r (P.quotientMap r) := by
    refine Classical.epsilon_spec (p := P.InducesMap r) ?_
    refine ⟨fun u ν => if ν = μ then
      ((2 * (g.origin μ + k * g.cellSide) : ℝ) : AddCircle (P.sideLengths ν)) - u ν
      else u ν, ?_⟩
    funext x ν
    change ((g.reflect μ k x ν : ℝ) : AddCircle (P.sideLengths ν)) =
      if ν = μ then _ else _
    by_cases hν : ν = μ
    · subst ν; rw [if_pos rfl, ReflectionGroupAndTransport.reflect_apply_self]; rfl
    · rw [if_neg hν, ReflectionGroupAndTransport.reflect_apply_of_ne g hν]; rfl
  exact ⟨hf, liftGaugeField_pullback hQF hf⟩
end InducedQuotientMaps

namespace ProjOnEdgesAndFaces
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
open BoxTorusQuotient (pointHom pointHom_axisStep pointHom_surjective pointHom_ker)
theorem pointHom_apply (x : InfiniteLattice.LatticePoint D.mesh) : pointHom P x = P.projPoint x := rfl
theorem projPoint_add_axisStep (x : InfiniteLattice.LatticePoint D.mesh) (μ : Fin 4) : P.projPoint (x +
    InfiniteLattice.axisStep D.mesh μ) = P.projPoint x + BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) P.sideLengths μ := by
  rw [← pointHom_apply, map_add, pointHom_axisStep]; rfl
theorem projEdge_opposite (b : D.Link) : P.projEdge b.opposite = (P.projEdge b).flip :=
  BoxTorus.DirectedEdge.ext rfl rfl
theorem projEdge_forwardFrom (x : InfiniteLattice.LatticePoint D.mesh) (μ : Fin 4) :
    P.projEdge (InfiniteLattice.Link.forwardFrom x μ) = BoxTorus.edgeFrom (P.projPoint x) μ :=
  BoxTorus.DirectedEdge.ext rfl (projPoint_add_axisStep P x μ)
theorem projFace_surjective : Function.Surjective P.projFace := fun p =>
  match pointHom_surjective P p.corner with | ⟨x, hx⟩ => ⟨⟨x, p.dir₁, p.dir₂, p.dir₁_lt_dir₂⟩, BoxTorus.Face.ext hx rfl rfl⟩
theorem faceCenter_projFace (p : D.Plaquette) :
    P.faceCenter (P.projFace p) = P.proj p.center := show BoxTorus.projection P.sideLengths p.corner +
      BoxTorus.projection P.sideLengths
        ((D.mesh / 2) • (BoxTorus.basisVector p.lowAxis + BoxTorus.basisVector p.highAxis)) =
    BoxTorus.projection P.sideLengths p.center by
  rw [← map_add]; congr 1; funext ν
  simp only [InfiniteLattice.ElementaryPlaquette.center, Pi.add_apply, Pi.smul_apply,
    BoxTorus.basisVector, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring
theorem projPoint_eq_iff (x y : InfiniteLattice.LatticePoint D.mesh) :
    P.projPoint x = P.projPoint y ↔ ∃ v ∈ D.periodSubgroupOfGrid P.mult, y = x + v := by
  refine ⟨fun hxy => ?_, ?_⟩
  · refine ⟨y - x, ?_, by abel⟩
    rw [← pointHom_ker, AddMonoidHom.mem_ker, map_sub, pointHom_apply, pointHom_apply, hxy, sub_self]
  · rintro ⟨v, hv, rfl⟩; rw [← pointHom_ker, AddMonoidHom.mem_ker] at hv
    rw [← pointHom_apply, ← pointHom_apply, map_add, hv, add_zero]
theorem projFace_eq_iff (p p' : D.Plaquette) : P.projFace p = P.projFace p' ↔
      ∃ v ∈ D.periodSubgroupOfGrid P.mult, p' = D.shiftPlaquette p v := by
  refine ⟨fun hpp => ?_, ?_⟩
  · have hc : P.projPoint p.corner = P.projPoint p'.corner := congrArg BoxTorus.Face.corner hpp
    have h₁ : p.lowAxis = p'.lowAxis := congrArg BoxTorus.Face.dir₁ hpp
    have h₂ : p.highAxis = p'.highAxis := congrArg BoxTorus.Face.dir₂ hpp
    exact match (projPoint_eq_iff P _ _).mp hc with | ⟨v, hv, hvc⟩ => ⟨v, hv, InfiniteLattice.ElementaryPlaquette.ext hvc h₁.symm h₂.symm⟩
  · rintro ⟨v, hv, rfl⟩; exact BoxTorus.Face.ext ((projPoint_eq_iff P _ _).mpr ⟨v, hv, rfl⟩) rfl rfl
theorem liftIsGaugeField (U : P.GaugeConfig) : P.LiftIsGaugeField U := fun b => by
  change BoxTorus.edgeVariable U (P.projEdge b.opposite) = (BoxTorus.edgeVariable U (P.projEdge b))⁻¹
  rw [projEdge_opposite, InducedQuotientMaps.OnQuotient.edgeVariable_flip]
theorem liftGaugeField_apply (U : P.GaugeConfig) (b : D.Link) :
    (P.liftGaugeField U) b = BoxTorus.edgeVariable U (P.projEdge b) := by
  erw [PeriodSubgroup.liftGaugeField, dif_pos (liftIsGaugeField P U)]; rfl
end ProjOnEdgesAndFaces
open ProjOnEdgesAndFaces in
theorem ProjOnEdgesAndFaces.holds : ProjOnEdgesAndFaces.Statement := fun D P => by
  refine ⟨⟨projFace_surjective P, faceCenter_projFace P⟩, projFace_eq_iff P, liftIsGaugeField P, fun U p => ?_⟩
  simp only [InfiniteLattice.faceEnergy, PeriodSubgroup.faceEnergy, BoxTorus.faceEnergy, InfiniteLattice.faceHolonomy,
    BoxTorus.faceHolonomy, liftGaugeField_apply P, projEdge_forwardFrom, projPoint_add_axisStep]
  rfl
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
namespace SlabSymmetryLemmas
variable {D : ChessboardSetup}
variable (T : TransferSetup D) (m : SlabCount)
theorem cellSide_eq_ratio_mul_mesh : T.grid.cellSide = (T.ratioNat : ℝ) * D.mesh := by
  rw [T.grid.cellSide_eq, ← T.natCast_ratioNat]; norm_cast
theorem sliceTime_reflect (κ c : ℤ) : 2 * (T.grid.origin T.axis + κ * T.grid.cellSide) - T.sliceTime c =
      T.sliceTime (2 * κ * (T.ratioNat : ℤ) + 1 - c) := by
  simp only [TransferSetup.sliceTime]; rw [cellSide_eq_ratio_mul_mesh]
  push_cast; ring
theorem sliceLabel_intCast_add_one (c : ℤ) : ((c + 1 : ℤ) : T.SliceLabel m) = (c : T.SliceLabel m) + 1 := by
  push_cast; rfl
variable {T m}
theorem coe_gridSite_intCast (c : ℤ) (y : T.TransverseSite) :
    ((T.gridSite m (c : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) :
      (T.torusPeriods m).TorusSpace) = T.torusPoint m (T.sliceTime c) (y : T.TransverseTorus) :=
  T.torusPoint_congr m ((T.coe_sliceTime_eq_iff m ((c : T.SliceLabel m).cast : ℤ) c).mpr (by simp)) _
theorem induced_reflect_gridSite {κ : ℤ} {σ : (T.torusPeriods m).TorusSpace → (T.torusPeriods m).TorusSpace}
    (hf : (T.torusPeriods m).InducesMap (T.planeReflection κ) σ) (c : ℤ) (y : T.TransverseSite) :
    σ (T.gridSite m (c : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) =
      (T.gridSite m ((2 * κ * (T.ratioNat : ℤ) + 1 - c : ℤ) : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) := by
  rw [coe_gridSite_intCast, coe_gridSite_intCast]
  have hproj : Function.Surjective (T.torusPeriods m).proj := BoxTorus.projection_surjective _
  obtain ⟨w, hw⟩ := hproj (T.torusPoint m (T.sliceTime c) (y : T.TransverseTorus))
  rw [← hw, InducedQuotientMaps.OnQuotient.inducesMap_apply hf]
  funext ν; have h := congrFun hw ν
  change ((w ν : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) = _ at h
  change ((T.grid.reflect T.axis κ w ν : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) = _
  by_cases hν : ν = T.axis
  · subst ν; rw [T.torusPoint_axis] at h
    rw [ReflectionGroupAndTransport.reflect_apply_self, T.torusPoint_axis, ← sliceTime_reflect,
      AddCircle.coe_sub, h, AddCircle.coe_sub]
  · rw [ReflectionGroupAndTransport.reflect_apply_of_ne T.grid hν, h]
    simp only [TransferSetup.torusPoint, dif_neg hν]
theorem slabRestriction_pullback_reflect {σ : (T.torusPeriods m).TorusSpace → (T.torusPeriods m).TorusSpace}
    (k : ℤ) (hf : (T.torusPeriods m).InducesMap (T.planeReflection (k + 1)) σ) (U : (T.torusPeriods m).GaugeConfig) :
    T.slabRestriction m (k : ZMod (m : ℕ)) ((T.torusPeriods m).pullback σ U) =
      T.slabReverse (T.slabRestriction m ((k + 1 : ℤ) : ZMod (m : ℕ)) U) := by
  have idx (d : ℕ) (j : Fin (T.ratioNat - d)) :
      T.slabSliceIndex m ((k + 1 : ℤ) : ZMod (m : ℕ)) (((j.rev : ℕ) : ℤ) + 1) = ((2 * (k + 1) * (T.ratioNat : ℤ) + 1 -
          (k * (T.ratioNat : ℤ) + (((j : ℕ) : ℤ) + 1)) - d : ℤ) : T.SliceLabel m) := by
    rw [T.slabSliceIndex_eq_of_intCast m (c := k + 1) rfl]
    have hj : ((j.rev : ℕ) : ℤ) = (T.ratioNat : ℤ) - d - 1 - ((j : ℕ) : ℤ) := by
      have := j.2
      rw [Fin.val_rev]; omega
    rw [hj]; congr 1; ring
  refine Prod.ext (funext fun j => funext fun b => ?_) (funext fun j => funext fun y => ?_)
  · change BoxTorus.edgeVariable ((T.torusPeriods m).pullback σ U)
      (T.sliceEdge m (T.slabSliceIndex m (k : ZMod (m : ℕ)) (((j : ℕ) : ℤ) + 1)) b) = BoxTorus.edgeVariable U
      (T.sliceEdge m (T.slabSliceIndex m ((k + 1 : ℤ) : ZMod (m : ℕ)) (((j.rev : ℕ) : ℤ) + 1)) b)
    rw [idx 0 j, Nat.cast_zero, sub_zero, T.slabSliceIndex_eq_of_intCast m (c := k) rfl]
    refine InducedQuotientMaps.OnQuotient.edgeVariable_pullback U ?_ ?_
    · exact (induced_reflect_gridSite hf _ b.1.source).symm
    · exact (induced_reflect_gridSite hf _ b.1.target).symm
  · change BoxTorus.edgeVariable ((T.torusPeriods m).pullback σ U)
      (T.axialEdge m (T.slabSliceIndex m (k : ZMod (m : ℕ)) (((j : ℕ) : ℤ) + 1)) y) = (BoxTorus.edgeVariable U
      (T.axialEdge m (T.slabSliceIndex m ((k + 1 : ℤ) : ZMod (m : ℕ)) (((j.rev : ℕ) : ℤ) + 1)) y))⁻¹
    rw [← InducedQuotientMaps.OnQuotient.edgeVariable_flip]
    rw [idx 1 j, Nat.cast_one, T.slabSliceIndex_eq_of_intCast m (c := k) rfl]
    refine InducedQuotientMaps.OnQuotient.edgeVariable_pullback U ?_ ?_
    all_goals dsimp only [BoxTorus.DirectedEdge.flip, TransferSetup.axialEdge]
    · have key := induced_reflect_gridSite hf (k * (T.ratioNat : ℤ) + (((j : ℕ) : ℤ) + 1)) y
      simpa only [← sliceLabel_intCast_add_one, sub_add_cancel] using! key.symm
    · have key := induced_reflect_gridSite hf (k * (T.ratioNat : ℤ) + (((j : ℕ) : ℤ) + 1) + 1) y
      rw [sliceLabel_intCast_add_one] at key
      rw [show (2 * (k + 1) * (T.ratioNat : ℤ) + 1 - (k * (T.ratioNat : ℤ) + (((j : ℕ) : ℤ) + 1)) - 1 : ℤ) =
        2 * (k + 1) * (T.ratioNat : ℤ) + 1 - (k * (T.ratioNat : ℤ) + (((j : ℕ) : ℤ) + 1) + 1) by ring]
      exact key.symm
open TransferSetup Matrices
theorem boltzmannFactor_reverse (T : TransferSetup D) (ξ ξ' : T.EdgeField) (V : T.SiteField)
    (b : T.PositiveTransverseEdge) : starRingEnd ℂ (boltzmannFactor D (T.axialHolonomy ξ' ξ (fun y => (V y)⁻¹) b)) =
      boltzmannFactor D (T.axialHolonomy ξ ξ' V b) := by
  have ht (u v : Conventions.StandingParameters.gaugeGroup) :
      ComplexMatrix2.fullTrace ((u * v : Conventions.StandingParameters.gaugeGroup) : ComplexMatrix2) =
      ComplexMatrix2.fullTrace ((v * u : Conventions.StandingParameters.gaugeGroup) : ComplexMatrix2) :=
    Matrix.trace_mul_comm (u : ComplexMatrix2) (v : ComplexMatrix2)
  simp only [boltzmannFactor, ← Complex.exp_conj, map_mul, map_neg, map_sub, map_div₀,
    map_one, map_ofNat, Complex.conj_ofReal, ← fullTrace_inv_eq_conj, axialHolonomy, mul_inv_rev, inv_inv, mul_assoc]
  rw [ht (V b.1.source), mul_assoc, mul_assoc]
theorem wilsonSlab_reverse (T : TransferSetup D) :
    T.reflectConj T.wilsonSlabBoltzmann = T.wilsonSlabBoltzmann := funext fun η => by
  simp only [reflectConj, wilsonSlabBoltzmann, slabReverse, map_mul, map_prod]; refine congrArg₂ (· * ·) ?_ ?_
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    simp only [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]; rfl
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun j => Finset.prod_congr rfl fun b _ => ?_
    have h₁ : (⟨j.val, by omega⟩ : Fin T.ratioNat).rev =
        ⟨j.rev.val + 1, by have := j.rev.isLt; omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    have h₂ : (⟨j.val + 1, by omega⟩ : Fin T.ratioNat).rev =
        ⟨j.rev.val, by have := j.rev.isLt; omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [h₁, h₂]; exact boltzmannFactor_reverse T _ _ (η.2 j.rev) b
end SlabSymmetryLemmas
open SlabSymmetryLemmas in
theorem SlabSymmetries.proof (hI : QuotientMapsStatement) : SlabSymmetries.Statement := by
  intro D T m k
  exact ⟨slabRestriction_pullback_reflect k (hI D (T.torusPeriods m) T.grid T.axis (k + 1)).1, wilsonSlab_reverse T⟩
end YangMills.Construction.ChessboardTori
