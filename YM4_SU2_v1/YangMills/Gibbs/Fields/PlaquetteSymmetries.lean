import YangMills.Gibbs.Fields.CylinderKernels
import YangMills.Gibbs.Fields.LocalGibbsEquations
open Set YangMills.Construction.InfiniteLattice
open YangMills.Construction.Matrices

namespace YangMills.Construction.GibbsAtFixedSpacing
def FaceEnergyIsLocalInEdges {a : ℝ} (p : ElementaryPlaquette a) : Prop :=
  (fun U : GaugeField a => ((faceEnergy U p : ℝ) : ℂ)) ∈ continuousLocal a ∧ DependsOnlyOnLinks
    (edgesOf p) (fun U : GaugeField a => faceEnergy U p) ∧ ∀ U : GaugeField a, 0 ≤ faceEnergy U p ∧ faceEnergy U p ≤ 2
def FaceEnergyIndependentOfBasepointAndOrientation : Prop := ∀ (a : ℝ), 0 < a →
    (∀ (p : ElementaryPlaquette a) (U : GaugeField a) (c : BoundaryCycle p),
      (Matrices.ComplexMatrix2.fullTrace (c.holonomy U : Matrices.ComplexMatrix2)).re =
        (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re) ∧
    ∀ p : ElementaryPlaquette a, FaceEnergyIsLocalInEdges p

namespace SymmetryTransport
variable {a : ℝ}

theorem faceEnergy_pullbackField_of_cycleTrace (htrace : ∀ (p : ElementaryPlaquette a) (U : GaugeField a)
    (c : BoundaryCycle p), (Matrices.ComplexMatrix2.fullTrace (c.holonomy U : Matrices.ComplexMatrix2)).re =
    (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re) (r : LatticeSymmetry a)
    {p : ElementaryPlaquette a} (hcorn : (r.plaquetteMap p).cornerSet = r.pointMap '' p.cornerSet)
    (U : GaugeField a) : faceEnergy (r.pullbackField U) p = faceEnergy U (r.plaquetteMap p) := by
  let c : BoundaryCycle (r.plaquetteMap p) := {
    v₁ := r.pointMap p.corner
    v₂ := r.pointMap (p.corner + axisStep a p.lowAxis)
    v₃ := r.pointMap (p.corner + axisStep a p.lowAxis + axisStep a p.highAxis)
    v₄ := r.pointMap (p.corner + axisStep a p.highAxis)
    corners_eq := by rw [hcorn]; simp only [ElementaryPlaquette.cornerSet, image_insert_eq, image_singleton]
    adj₁₂ := (r.linkMap (Link.forwardFrom p.corner p.lowAxis)).isAdjacent
    adj₂₃ := (r.linkMap (Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis)).isAdjacent
    adj₃₄ := by
      rw [add_right_comm p.corner (axisStep a p.lowAxis) (axisStep a p.highAxis)]
      exact (r.linkMap (Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis).opposite).isAdjacent
    adj₄₁ := (r.linkMap (Link.forwardFrom p.corner p.highAxis).opposite).isAdjacent }
  have he : c.holonomy U = faceHolonomy (r.pullbackField U) p := by
    rw [BoundaryCycle.holonomy, faceHolonomy,
      ← (r.pullbackField U).2 (Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis),
      ← (r.pullbackField U).2 (Link.forwardFrom p.corner p.highAxis)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
    exact congrArg U (Link.ext (congrArg r.pointMap
      (add_right_comm p.corner (axisStep a p.lowAxis) (axisStep a p.highAxis))) rfl)
  rw [faceEnergy, faceEnergy, ← he, htrace _ U c]

end SymmetryTransport
end YangMills.Construction.GibbsAtFixedSpacing

namespace YangMills.Construction.GibbsAtFixedSpacing.FaceEnergyInvariance
theorem faceEnergyIndependent_of_plaquetteProperties (hF : ∀ a : ℝ, 0 < a → PlaquetteProperties a) :
    FaceEnergyIndependentOfBasepointAndOrientation := fun a ha => by
  obtain ⟨hbound, hloop, hsides, -, hlocal, -⟩ := hF a ha
  have hsides' (p : ElementaryPlaquette a) : edgesOf p = p.linkSet := by
    ext b; rw [hsides p b]; simp only [edgesOf, mem_ofPred_eq, mem_positiveLinks_iff]
  refine ⟨@fun p U c => ?_, fun p => ⟨?_, @fun U U' hU => ?_, hbound p⟩⟩
  · have h := hloop p U ⟨c.v₁, c.v₂, c.adj₁₂⟩ ⟨c.v₂, c.v₃, c.adj₂₃⟩
      ⟨c.v₃, c.v₄, c.adj₃₄⟩ ⟨c.v₄, c.v₁, c.adj₄₁⟩ c.corners_eq rfl rfl rfl rfl
    exact mul_left_cancel₀ (by norm_num) h
  · obtain ⟨⟨hobs, hloc, hcont⟩, -⟩ := hlocal p; exact ⟨hcont, hobs, hloc⟩
  · exact Complex.ofReal_injective ((hlocal p).2 U U' fun b hb => congrFun hU ⟨b, (hsides' p).symm ▸ hb⟩ :)
end YangMills.Construction.GibbsAtFixedSpacing.FaceEnergyInvariance
