import YangMills.Lattice.Coordinates.HaarAndGaugeInvarianceProof
import YangMills.Expansion.Coupling.FlowOfTheTotalDensities
import YangMills.Polymers.Fields.QuaternionWilsonPushforward
open MeasureTheory
open scoped Quaternion

namespace YangMills.Construction.QuaternionModel
open ClusterExpansionOfAStep TorusFields TorusLumps WeightedResponses
noncomputable def plaquetteOfOriented (L m K : ℕ) {n : ℕ} (q : OrientedPlaquette n) : PeriodicLattice.Plaquette L m (K : ℤ) :=
  ⟨periodicLatticeSite L m (K : ℤ) q.1.1, q.1.2.1, q.1.2.2, q.2⟩
structure CubicTorusEmbedsInLattice (L m K n : ℕ) [NeZero n] : Prop where
  fields : TorusFieldsAreGaugeFields L m K n
  isClosedEmbedding : Topology.IsClosedEmbedding (gaugeFieldOfTorusField (n := n) L m (K : ℤ))
  plaquette_bijective : Function.Bijective (plaquetteOfOriented L m K (n := n))
  barycenter_eq : ∀ (q : OrientedPlaquette n) (i : Fin 4), (plaquetteOfOriented L m K q).barycenter i =
    (((((q.1.1 i).val : ℝ) + (if i = q.1.2.1 then 1 / 2 else 0) + (if i = q.1.2.2 then 1 / 2 else 0)) *
      PeriodicLattice.meshSize L (K : ℤ) : ℝ) : AddCircle (PeriodicLattice.torusSide L m))
  smearedObservable_eq : ∀ (f : PeriodicLattice.FourTorus L m → ℝ) (W : TorusField n),
    PeriodicLattice.smearedObservable f (gaugeFieldOfTorusField L m (K : ℤ) W) =
      ∑ q : OrientedPlaquette n, plaquetteEnergy W q.1.1 q.1.2.1 q.1.2.2 * f (plaquetteOfOriented L m K q).barycenter
  wilsonLaw_isProbability : ∀ β : ℝ, IsProbabilityMeasure (wilsonLaw β n)
  wilsonGibbs_isProbability : ∀ β : ℝ, IsProbabilityMeasure (PeriodicLattice.wilsonGibbsMeasure L m K β)
  wilsonGibbs_eq_map : ∀ β : ℝ, PeriodicLattice.wilsonGibbsMeasure L m K β =
    (wilsonLaw β n).map (gaugeFieldOfTorusField L m (K : ℤ))

open YangMills.Construction.PeriodicLattice YangMills.Construction.TorusFields
open YangMills.Construction.ClusterExpansionOfAStep
open YangMills.Construction.BlockAverages (UnitQuaternion)
open YangMills.Construction.SoftAverages (quaternionToMatrix quaternionToMatrix_mul quaternionToMatrix_one)
section LatticeCoordinates
variable {L m K n : ℕ}
theorem coe_offsetSite_apply (p : Fin 4 → ℤ) (μ : Fin 4) :
    ((offsetSite (0 : Site L m (K : ℤ)) p : Site L m (K : ℤ)) : FourTorus L m) μ =
      (((p μ : ℝ) * meshSize L (K : ℤ) : ℝ) : AddCircle (torusSide L m)) := by
  simpa using offsetSite_coordinate (0 : Site L m (K : ℤ)) p μ
variable [NeZero n]
theorem coe_periodicLatticeSite_apply (x : TorusSite n) (μ : Fin 4) :
    ((periodicLatticeSite L m (K : ℤ) x : Site L m (K : ℤ)) : FourTorus L m) μ =
      ((((x μ).val : ℝ) * meshSize L (K : ℤ) : ℝ) : AddCircle (torusSide L m)) := by
  have hc : ((x μ).cast : ℤ) = ((x μ).val : ℤ) := (ZMod.natCast_val _).symm
  rw [periodicLatticeSite, coe_offsetSite_apply, hc]; simp
theorem pointOnAxis_half (L m : ℕ) (μ i : Fin 4) (s : ℝ) :
    pointOnAxis L m μ (s / 2) i = (((if i = μ then (1 / 2 : ℝ) else 0) * s : ℝ) : AddCircle (torusSide L m)) := by
  unfold pointOnAxis; rcases (open Classical in Decidable.em (i = μ)) with rfl | h
  · rw [Pi.single_eq_same, if_pos rfl]; congr 1; ring
  · rw [Pi.single_eq_of_ne h, if_neg h]; simp
private theorem barycenter_plaquetteOfOriented_apply (q : WeightedResponses.OrientedPlaquette n) (i : Fin 4) :
    (plaquetteOfOriented L m K q).barycenter i =
      (((((q.1.1 i).val : ℝ) + (if i = q.1.2.1 then 1 / 2 else 0) + (if i = q.1.2.2 then 1 / 2 else 0)) *
        meshSize L (K : ℤ) : ℝ) : AddCircle (torusSide L m)) := by
  simp only [PeriodicLattice.Plaquette.barycenter, plaquetteOfOriented, Pi.add_apply]
  rw [coe_periodicLatticeSite_apply, pointOnAxis_half, pointOnAxis_half, ← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1; ring
end LatticeCoordinates
section BondOrientation
variable {L m K n : ℕ}
theorem _root_.YangMills.SharedProofs.quaternionToMatrix_inv (u : UnitQuaternion) :
    quaternionToMatrix ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) = (quaternionToMatrix (u : ℍ[ℝ]))⁻¹ := by
  have h : quaternionToMatrix ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) * quaternionToMatrix (u : ℍ[ℝ]) = 1 := by
    rw [← quaternionToMatrix_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact quaternionToMatrix_one
  exact (Matrix.inv_eq_left_inv h).symm
private theorem continuous_gaugeFieldOfTorusField : Continuous (gaugeFieldOfTorusField (n := n) L m (K : ℤ)) := by
  refine HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive.comp ?_
  exact continuous_pi fun b => unitQuaternionEquivSpecialUnitary.continuous.comp
    ((continuous_apply _).comp (continuous_apply _))
end BondOrientation
section GibbsMeasures
variable {L m K n : ℕ} [NeZero n]
private theorem smearedObservable_eq_sum
    (A : TorusFieldsAreGaugeFields L m K n) (f : FourTorus L m → ℝ) (W : TorusField n) :
    smearedObservable f (gaugeFieldOfTorusField L m (K : ℤ) W) = ∑ q : WeightedResponses.OrientedPlaquette n,
        plaquetteEnergy W q.1.1 q.1.2.1 q.1.2.2 * f (plaquetteOfOriented L m K q).barycenter := by
  let e := Equiv.ofBijective (QuaternionWilson.latticePlaquetteOf L m K)
    (QuaternionWilson.latticePlaquetteOf_bijective A)
  unfold smearedObservable; rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_; simp only [smul_eq_mul]
  exact congrArg (· * f (plaquetteOfOriented L m K q).barycenter) (QuaternionWilson.plaquetteCost_gaugeField A W q)
end GibbsMeasures
theorem cubicTorusEmbedsInLattice (h2 : WilsonMeasureOnTorusFields)
    (L m K n : ℕ) [NeZero n] (hn : n = 2 * L ^ (m + K)) (hgt : 2 < n) : CubicTorusEmbedsInLattice L m K n := by
  have A : TorusFieldsAreGaugeFields L m K n := h2 L m K n hn hgt
  exact
    { fields := A
      isClosedEmbedding := continuous_gaugeFieldOfTorusField.isClosedEmbedding A.gaugeField_injective
      plaquette_bijective := QuaternionWilson.latticePlaquetteOf_bijective A
      barycenter_eq := barycenter_plaquetteOfOriented_apply
      smearedObservable_eq := smearedObservable_eq_sum A
      wilsonLaw_isProbability := QuaternionWilson.wilsonLaw_isProbabilityMeasure
      wilsonGibbs_isProbability := fun β => by
        have := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := n) β
        rw [QuaternionWilson.wilsonGibbsMeasure_eq_map A β]; infer_instance
      wilsonGibbs_eq_map := QuaternionWilson.wilsonGibbsMeasure_eq_map A }
end YangMills.Construction.QuaternionModel
