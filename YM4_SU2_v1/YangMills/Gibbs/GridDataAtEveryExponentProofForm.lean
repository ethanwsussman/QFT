import YangMills.Lattice.Coordinates.GridDataOfEqualSides
import YangMills.Gibbs.TheLeastTorusLawUnderLatticeIsometriesProof
open MeasureTheory
noncomputable section
namespace YangMills.Construction.EqualSideGridsAtEveryExponent
open EqualSideGrids
variable (L m : ℕ) (κ : ℤ)
theorem isForward_iff_edgeEquivBond (b : BoxTorus.DirectedEdge L κ (sides L m)) :
    b.IsForward ↔ (edgeEquivBond L m κ b).IsPositivelyOriented := exists_congr fun ν => by
  rw [isNeighbourStep_iff L m κ _ _ ν (Or.inl rfl), one_mul]
  show _ ↔ gridPointEquivSite L m κ b.target - gridPointEquivSite L m κ b.source = PeriodicLattice.unitStep L m κ ν
  rw [sub_eq_iff_eq_add', Subtype.ext_iff]; rfl
theorem edgeEquivBond_flip_eq_opposite (b : BoxTorus.DirectedEdge L κ (sides L m)) :
    edgeEquivBond L m κ b.flip = (edgeEquivBond L m κ b).opposite := PeriodicLattice.Bond.ext rfl rfl
def forwardEdgeEquivBond : BoxTorus.ForwardEdge L κ (sides L m) ≃ PeriodicLattice.PositivelyOrientedBond L m κ :=
  (edgeEquivBond L m κ).subtypeEquiv (isForward_iff_edgeEquivBond L m κ)
def restrictToForwardBonds : BoxTorus.GaugeConfig L κ (sides L m) ≃ᵐ
      (PeriodicLattice.PositivelyOrientedBond L m κ → Matrices.ComplexMatrix2.specialUnitary) :=
  MeasurableEquiv.piCongrLeft (fun _ => Matrices.ComplexMatrix2.specialUnitary) (forwardEdgeEquivBond L m κ)
theorem restrictToForwardBonds_apply (U : BoxTorus.GaugeConfig L κ (sides L m))
    (c : BoxTorus.ForwardEdge L κ (sides L m)) : restrictToForwardBonds L m κ U (forwardEdgeEquivBond L m κ c) = U c :=
  Equiv.piCongrLeft_apply_apply (fun _ => Matrices.ComplexMatrix2.specialUnitary) (forwardEdgeEquivBond L m κ) U c
theorem map_restrictToForwardBonds : (BoxTorus.haarConfigMeasure L κ (sides L m)).map (restrictToForwardBonds L m κ) =
      PeriodicLattice.gaugeFieldHaar L m κ :=
  Measure.infinitePi_map_piCongrLeft (μ := fun _ => Matrices.ComplexMatrix2.haarProb) (forwardEdgeEquivBond L m κ)
theorem toBondField_apply_edgeEquivBond (U : BoxTorus.GaugeConfig L κ (sides L m))
    (b : BoxTorus.DirectedEdge L κ (sides L m)) :
    toBondField L m κ U (edgeEquivBond L m κ b) = (BoxTorus.edgeVariable U b : Matrices.ComplexMatrix2) := by
  show ((BoxTorus.edgeVariable U ((edgeEquivBond L m κ).symm (edgeEquivBond L m κ b)) : _) :
    Matrices.ComplexMatrix2) = _
  rw [Equiv.symm_apply_apply]
theorem gaugeFieldOfPositive_restrict (U : BoxTorus.GaugeConfig L κ (sides L m)) :
    PeriodicLattice.gaugeFieldOfPositive (restrictToForwardBonds L m κ U) = toBondField L m κ U := funext fun b => by
  obtain ⟨b, rfl⟩ := (edgeEquivBond L m κ).surjective b
  rw [toBondField_apply_edgeEquivBond]; unfold PeriodicLattice.gaugeFieldOfPositive BoxTorus.edgeVariable
  by_cases hb : b.IsForward
  · rw [dif_pos ((isForward_iff_edgeEquivBond L m κ b).mp hb), dif_pos hb]
    exact congrArg (fun x : Matrices.ComplexMatrix2.specialUnitary => (x : Matrices.ComplexMatrix2))
      (restrictToForwardBonds_apply L m κ U ⟨b, hb⟩)
  · have hn : ¬ (edgeEquivBond L m κ b).IsPositivelyOriented :=
      fun e => hb ((isForward_iff_edgeEquivBond L m κ b).mpr e)
    have hr : b.flip.IsForward := BoxTorus.DirectedEdge.flip_isForward hb
    have hr' : (edgeEquivBond L m κ b).opposite.IsPositivelyOriented := by
      rw [← edgeEquivBond_flip_eq_opposite]; exact (isForward_iff_edgeEquivBond L m κ _).mp hr
    have e : (⟨(edgeEquivBond L m κ b).opposite, hr'⟩ : PeriodicLattice.PositivelyOrientedBond L m κ) =
      forwardEdgeEquivBond L m κ ⟨b.flip, hr⟩ := Subtype.ext (edgeEquivBond_flip_eq_opposite L m κ b).symm
    rw [dif_neg hn, dif_pos hr', dif_neg hb, InfiniteLattice.specialUnitary_coe_inv, e, restrictToForwardBonds_apply]
theorem gaugeFields_correspond (hm : ∀ U, toBondField L m κ U ∈ PeriodicLattice.compactGaugeFields L m κ) :
    SameGaugeFields L m κ := by
  refine ⟨hm, ?_⟩
  · rw [show toBondField L m κ = PeriodicLattice.gaugeFieldOfPositive ∘ restrictToForwardBonds L m κ from
        funext fun U => (gaugeFieldOfPositive_restrict L m κ U).symm,
      ← Measure.map_map PeriodicLattice.IsometryInvariance.measurable_gaugeFieldOfPositive
        (restrictToForwardBonds L m κ).measurable,
      map_restrictToForwardBonds]
    rfl
theorem gridPointEquivSite_map_add (x y : BoxTorus.GridPoint L κ (sides L m)) :
    gridPointEquivSite L m κ (x + y) = gridPointEquivSite L m κ x + gridPointEquivSite L m κ y := rfl
theorem gridPointEquivSite_apply_gridStep (ν : Fin 4) : gridPointEquivSite L m κ (BoxTorus.gridStep L κ
    (sides L m) ν) = PeriodicLattice.unitStep L m κ ν := Subtype.ext (projection_basisVector L m ν _)
theorem edgeEquivBond_apply_edgeFrom (x : BoxTorus.GridPoint L κ (sides L m)) (ν : Fin 4) :
    edgeEquivBond L m κ (BoxTorus.edgeFrom x ν) = PeriodicLattice.Bond.forwardFrom (gridPointEquivSite L m κ x) ν :=
  PeriodicLattice.Bond.ext rfl (by
    show gridPointEquivSite L m κ (x + BoxTorus.gridStep L κ (sides L m) ν) = _
    rw [gridPointEquivSite_map_add, gridPointEquivSite_apply_gridStep]
    rfl)
theorem faceHolonomy_eq_plaquetteHolonomy (hm : ∀ U, toBondField L m κ U ∈ PeriodicLattice.compactGaugeFields L m κ)
    (U : BoxTorus.GaugeConfig L κ (sides L m)) (p : BoxTorus.Face L κ (sides L m)) :
    (BoxTorus.faceHolonomy U p : Matrices.ComplexMatrix2) =
      PeriodicLattice.plaquetteHolonomy (toBondField L m κ U) (plaquetteOfFace L m κ p) := by
  have f (x : BoxTorus.GridPoint L κ (sides L m)) (ν : Fin 4) :
      toBondField L m κ U (PeriodicLattice.Bond.forwardFrom (gridPointEquivSite L m κ x) ν) =
        (BoxTorus.edgeVariable U (BoxTorus.edgeFrom x ν) : Matrices.ComplexMatrix2) :=
    by rw [← edgeEquivBond_apply_edgeFrom, toBondField_apply_edgeEquivBond]
  have r (x : BoxTorus.GridPoint L κ (sides L m)) (ν : Fin 4) :
      toBondField L m κ U (PeriodicLattice.Bond.forwardFrom (gridPointEquivSite L m κ x) ν).opposite =
        (BoxTorus.edgeVariable U (BoxTorus.edgeFrom x ν) : Matrices.ComplexMatrix2)⁻¹ :=
    by rw [(hm U).2 _ (Set.mem_univ _), f]
  simp only [PeriodicLattice.plaquetteHolonomy, PeriodicLattice.pathHolonomy, PeriodicLattice.Plaquette.boundaryBonds,
    plaquetteOfFace, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← gridPointEquivSite_apply_gridStep L m κ p.dir₁, ← gridPointEquivSite_apply_gridStep L m κ p.dir₂,
    ← gridPointEquivSite_map_add, ← gridPointEquivSite_map_add, f, f, r, r]
  simp only [BoxTorus.faceHolonomy, Submonoid.coe_mul, InfiniteLattice.specialUnitary_coe_inv, mul_assoc]
variable {L m κ}
theorem continuous_plaquetteCost (p : PeriodicLattice.Plaquette L m κ) :
    Continuous fun U : PeriodicLattice.Bond L m κ → Matrices.ComplexMatrix2 => PeriodicLattice.plaquetteCost U p := by
  have hv := continuous_list_prod (f := fun b (U : PeriodicLattice.Bond L m κ → Matrices.ComplexMatrix2) => U b)
      p.boundaryBonds (fun b _ => continuous_apply b)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hv.matrix_trace))
end YangMills.Construction.EqualSideGridsAtEveryExponent
end
