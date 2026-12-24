import YangMills.Response.Fields.EquilibriumEquationInAWindowThatEmbedsInATorusProof
open MeasureTheory
noncomputable section
namespace YangMills.Construction.InfiniteLattice.PeriodicLift
open GibbsAtFixedSpacing CubicCoordinates Matrices CutoffLinks
variable (d : CutoffData)

private def moveBond (v : d.PeriodicSite) (b : ForwardBond d) : ForwardBond d :=
  ⟨⟨b.1.source + v, b.1.target + v, by simpa only [add_sub_add_right_eq_sub] using b.1.isNeighbour⟩,
    by simpa only [PeriodicLattice.Bond.IsPositivelyOriented, add_sub_add_right_eq_sub] using b.2⟩
private def moveFace (v : d.PeriodicSite) (p : d.PeriodicPlaquette) : d.PeriodicPlaquette :=
  ⟨p.origin + v, p.firstAxis, p.secondAxis, p.firstAxis_lt_secondAxis⟩

theorem shiftInvariant [Finite d.PeriodicPlaquette] (hsurj : Function.Surjective (face d))
    (hm : SymmetriesTransportPlaquettes d.spacing) : ShiftInvariant d.toStandingParameters d.coupling := by
  intro v A hA; let w := point d v
  let e : Equiv.Perm (ForwardBond d) := ⟨moveBond d w, moveBond d (-w),
      fun b => Subtype.ext (PeriodicLattice.Bond.ext (by simp [moveBond]) (by simp [moveBond])),
      fun b => Subtype.ext (PeriodicLattice.Bond.ext (by simp [moveBond]) (by simp [moveBond]))⟩
  let π : Equiv.Perm d.PeriodicPlaquette := ⟨moveFace d w, moveFace d (-w),
      fun p => PeriodicLattice.Plaquette.ext (by simp [moveFace]) rfl rfl,
      fun p => PeriodicLattice.Plaquette.ext (by simp [moveFace]) rfl rfl⟩
  let τ : PositiveField d ≃ᵐ PositiveField d :=
    MeasurableEquiv.piCongrLeft (fun _ => ComplexMatrix2.specialUnitary) e.symm
  have hτ (U : PositiveField d) (b) : τ U b = U (e b) := by
    simpa [τ] using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => ComplexMatrix2.specialUnitary) e.symm U (e b)
  have hL (U) : (shift v).pullbackField (lift d U) = lift d (τ U) := by
    refine PeriodicGibbsInvariance.gaugeField_ext fun b hb => ?_
    let x : PositiveLink d.spacing := ⟨b, hb⟩; change lift d U (x.translate v).1 = lift d (τ U) b
    rw [lift_positive d U (x.translate v).2, lift_positive d _ hb, hτ]
    exact congrArg U (Subtype.ext (PeriodicLattice.Bond.ext
      (TorusCovering.projectPoint_add b.initial v) (TorusCovering.projectPoint_add b.terminal v)))
  have hw (U) : weight d (τ U) = weight d U := by
    unfold weight PeriodicLattice.boltzmannWeight PeriodicLattice.wilsonAction
    refine congrArg _ (congrArg _ (finsum_eq_of_bijective π π.bijective (fun q => ?_)))
    obtain ⟨p, rfl⟩ := hsurj q
    have hπ : π (face d p) = face d ((shift v).plaquetteMap p) := by
      rw [UnitSpacing.plaquetteMap_shift (OneSpacing.meshSize_pos d.toStandingParameters)]
      exact PeriodicLattice.Plaquette.ext (TorusCovering.projectPoint_add p.corner v).symm rfl rfl
    change cost d (τ U) (face d p) = cost d U (π (face d p))
    rw [hπ, cost_face, cost_face, ← hL]; exact congrFun ((hm (shift v)).2.2.2.1 p) (lift d U)
  have hH : MeasurePreserving τ (ComplexMatrix2.haarPi (ForwardBond d)) (ComplexMatrix2.haarPi (ForwardBond d)) :=
    ⟨τ.measurable, Measure.infinitePi_map_piCongrLeft (X := fun _ => ComplexMatrix2.specialUnitary)
      (μ := fun _ => ComplexMatrix2.haarProb) e.symm⟩
  have hA' : Measurable ((shift v).actOn A) :=
    hA.1.comp (LatticeSymmetry.continuous_pullbackField (shift v)).measurable
  rw [integral_lift d hA', integral_lift d hA.1]; congr 1
  simpa only [hw, ← hL, LatticeSymmetry.actOn] using hH.integral_comp' (fun U => (weight d U : ℂ) * A (lift d U))

theorem holds (hLinks : CutoffLinks.PeriodicFieldsAtPositiveLinks) (hLifts : TorusLifts.ProjectionSurjectivity)
    (hM : SymmetriesTransportLinksSupportsAndPlaquettes)
    (hPla : FaceEnergyIndependentOfBasepointAndOrientation) : Statement := by
  intro s β hβ; let d : CutoffData := ⟨s, β, hβ⟩
  have : Finite d.PeriodicPlaquette := (hLinks d).1; have ha := OneSpacing.meshSize_pos s
  exact ⟨shiftInvariant d (hLifts s).2 (hM _ ha), kernelInvariant d (hLifts s).2 (hPla _ ha).2⟩
end YangMills.Construction.InfiniteLattice.PeriodicLift
