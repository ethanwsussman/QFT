import YangMills.Gibbs.Chessboard.PeriodGroupsAndTheirLattices
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
import YangMills.Foundations.Analysis.ResamplingProductCoordinates
import YangMills.Minimizers.UnitQuaternionIsomorphism
open scoped Classical
noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.SmallTorusCopies
namespace CubicPeriodFields
private structure PeriodFit (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) (m : ℕ) : Prop where
  period : ∀ μ, (m : ℝ) * PeriodicLattice.meshSize L κ = ℓ μ
  mesh_ne_zero : PeriodicLattice.meshSize L κ ≠ 0
  three_le : 3 ≤ m
variable {L : ℕ} {κ : ℤ} {ℓ : Fin 4 → ℝ} {m : ℕ}
/-- Taking a residue before projecting gives the same point on the circle.
Use this at the mesh for sites and at half the mesh for face centres. -/
private theorem project_residue {n : ℕ} [NeZero n] {S a : ℝ} (ha : a ≠ 0) (hS : S = (n : ℝ) * a) (v : ZMod n)
    (k : ℤ) (hk : v = (k : ZMod n)) : (((v.val : ℝ) * a : ℝ) : AddCircle S) = (((k : ℝ) * a : ℝ) : AddCircle S) := by
  simpa only [Int.cast_natCast] using (TorusMetric.gridCast_eq_iff_zmod ha hS (v.val : ℤ) k).mpr (by simp [hk])
variable [NeZero m]
private def siteMap (h : PeriodFit L κ ℓ m) : TorusFields.TorusSite m ≃ BoxTorus.GridPoint L κ ℓ := Equiv.ofBijective
    (fun x => ⟨BoxTorus.projection ℓ fun i => ((x i).val : ℝ) * PeriodicLattice.meshSize L κ,
      fun i => ((x i).val : ℤ), by simp⟩)
    ⟨by
      intro x y e; funext i; have eq := congrFun (congrArg Subtype.val e) i
      have e' := (TorusMetric.gridCast_eq_iff_zmod h.mesh_ne_zero (h.period i).symm
        ((x i).val : ℤ) ((y i).val : ℤ)).mp (by rw [Int.cast_natCast, Int.cast_natCast]; exact eq)
      simpa using e', by
      rintro ⟨_, n, rfl⟩
      exact ⟨fun i => (n i : ZMod m), Subtype.ext (funext fun i =>
        project_residue h.mesh_ne_zero (h.period i).symm _ (n i) rfl)⟩⟩
private theorem siteMap_step (h : PeriodFit L κ ℓ m) (x : TorusFields.TorusSite m) (μ : Fin 4) :
    siteMap h (x + TorusFields.unitStep m μ) = siteMap h x + BoxTorus.gridStep L κ ℓ μ := by
  refine Subtype.ext (funext fun i => ?_)
  refine (project_residue h.mesh_ne_zero (h.period i).symm ((x + TorusFields.unitStep m μ) i)
    ((x i).val + if i = μ then 1 else 0) ?_).trans ?_
  · simp [TorusFields.unitStep, Pi.single_apply]
  · let a := PeriodicLattice.meshSize L κ
    change _ = ((((x i).val : ℝ) * a : ℝ) : AddCircle (ℓ i)) + ((a * BoxTorus.basisVector μ i : ℝ) : AddCircle (ℓ i))
    rw [← AddCircle.coe_add]
    congr 1; simp [a, BoxTorus.basisVector, Pi.single_apply, add_mul, mul_comm]
private theorem edgeFrom_isForward (x : BoxTorus.GridPoint L κ ℓ) (μ : Fin 4) : (BoxTorus.edgeFrom x μ).IsForward :=
  ⟨μ, Or.inl rfl, by simp [BoxTorus.edgeFrom, BoxTorus.translate, BoxTorus.gridStep]⟩
/-- Product Haar only needs distinct edges to have distinct images. -/
private def forwardEdge (h : PeriodFit L κ ℓ m) :
    TorusFields.TorusSite m × Fin 4 ↪ BoxTorus.ForwardEdge L κ ℓ where
  toFun p := ⟨BoxTorus.edgeFrom (siteMap h p.1) p.2, edgeFrom_isForward _ _⟩
  inj' := by
    rintro ⟨x, μ⟩ ⟨y, ν⟩ e
    have e1 : BoxTorus.edgeFrom (siteMap h x) μ = BoxTorus.edgeFrom (siteMap h y) ν := congrArg Subtype.val e
    obtain rfl := (siteMap h).injective (congrArg BoxTorus.DirectedEdge.source e1)
    have eh : siteMap h x + BoxTorus.gridStep L κ ℓ μ = siteMap h x + BoxTorus.gridStep L κ ℓ ν :=
      congrArg BoxTorus.DirectedEdge.target e1
    rw [← siteMap_step, ← siteMap_step] at eh; have hstep := add_left_cancel ((siteMap h).injective eh)
    by_contra hne; have hμ : μ ≠ ν := fun h => hne (by rw [h])
    have hd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by
      simpa [TorusFields.unitStep, Pi.single_eq_of_ne hμ] using congrFun hstep μ)
    exact (not_le.mpr (lt_of_lt_of_le (by decide : (1 : ℕ) < 3) h.three_le)) (Nat.le_of_dvd one_pos hd)
private def toTorusField (h : PeriodFit L κ ℓ m) (U : BoxTorus.GaugeConfig L κ ℓ) : TorusFields.TorusField m :=
  fun x μ => ClusterExpansionOfAStep.unitQuaternionEquivSpecialUnitary.symm (U (forwardEdge h (x, μ)))

open Matrices.ComplexMatrix2 TorusFields in
private theorem measurePreserving_toTorusField (h : PeriodFit L κ ℓ m) :
    MeasurePreserving (toTorusField h) (BoxTorus.haarConfigMeasure L κ ℓ) (fieldHaar m) := by
  let e := ClusterExpansionOfAStep.unitQuaternionEquivSpecialUnitary
  have he : haarProb.map e.symm = haarUnit := by
    erw [← ClusterExpansionOfAStep.unitQuaternionHaarTraceNorm_holds.1,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    erw [show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  let read (U : BoxTorus.GaugeConfig L κ ℓ) (p : TorusSite m × Fin 4) := e.symm (U (forwardEdge h p))
  have hr : Measurable read := measurable_pi_iff.mpr fun p => e.symm.continuous.measurable.comp (measurable_pi_apply _)
  have hm : (BoxTorus.haarConfigMeasure L κ ℓ).map read = Measure.infinitePi (fun _ => haarUnit) := by
    simpa only [he] using! ProductCoordinates.map_infinitePi_readout (fun _ => haarProb)
      (forwardEdge h).injective (g := fun _ => e.symm) (fun _ => e.symm.continuous.measurable)
  let c := MeasurableEquiv.curry (TorusSite m) (Fin 4) BlockAverages.UnitQuaternion
  refine ⟨c.measurable.comp hr, ?_⟩
  change (BoxTorus.haarConfigMeasure L κ ℓ).map (c ∘ read) = _; rw [← Measure.map_map c.measurable hr, hm]
  simpa only [fieldHaar, ← Measure.infinitePi_eq_pi] using
    Measure.infinitePi_map_curry (fun (_ : TorusSite m) (_ : Fin 4) => haarUnit)

private theorem faceEnergy_eq (h : PeriodFit L κ ℓ m) (U : BoxTorus.GaugeConfig L κ ℓ)
    (x : TorusFields.TorusSite m) {μ ν : Fin 4} (hμν : μ < ν) :
    BoxTorus.faceEnergy U ⟨siteMap h x, μ, ν, hμν⟩ = TorusFields.plaquetteEnergy (toTorusField h U) x μ ν := by
  rw [BoxTorus.faceEnergy, TorusFields.plaquetteEnergy,
    (ClusterExpansionOfAStep.unitQuaternionHaarTraceNorm_holds.2.1 (TorusFields.holonomy (toTorusField h U) x μ ν)).1]
  simp only [BoxTorus.faceHolonomy, ← siteMap_step, BoxTorus.edgeVariable, edgeFrom_isForward, ↓reduceDIte,
    TorusFields.holonomy, map_mul, map_inv, toTorusField, ContinuousMulEquiv.apply_symm_apply]
  rfl
private def faceEquiv (h : PeriodFit L κ ℓ m) :
    WeightedResponses.OrientedPlaquette m ≃ BoxTorus.Face L κ ℓ where
  toFun p := ⟨siteMap h p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun p := ⟨((siteMap h).symm p.corner, p.dir₁, p.dir₂), p.dir₁_lt_dir₂⟩
  left_inv := by rintro ⟨⟨x, μ, ν⟩, hμν⟩; simp
  right_inv := by rintro ⟨x, μ, ν, hμν⟩; simp
private theorem wilsonAction_eq (h : PeriodFit L κ ℓ m) (U : BoxTorus.GaugeConfig L κ ℓ) :
    BoxTorus.wilsonAction U = TorusFields.wilsonAction Finset.univ (toTorusField h U) := by
  rw [BoxTorus.wilsonAction, ← finsum_comp_equiv (faceEquiv h), finsum_eq_sum_of_fintype, TorusFields.wilsonAction,
    Finset.sum_subtype (TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite m)))
      (p := fun p : TorusFields.TorusPlaquette m => p.2.1 < p.2.2)
      (fun p => by simp [TorusFields.plaquettesIn])]
  exact Finset.sum_congr rfl fun p _ => faceEnergy_eq h U p.1.1 p.2
end CubicPeriodFields
open CubicPeriodFields in
theorem cubicPeriodFieldsStatement_holds :
  ∀ (D : ChessboardTori.ChessboardSetup) (P : ChessboardTori.PeriodSubgroup D) (m : ℕ) [NeZero m],
    (∀ μ, P.mult μ = (m : ℤ)) →
    ∃ (Ψ : P.GaugeConfig → TorusFields.TorusField m) (τ : WeightedResponses.OrientedPlaquette m ≃ P.Face),
      MeasurePreserving Ψ P.haarMeasure (TorusFields.fieldHaar m) ∧
      (∀ U, P.wilsonAction U = TorusFields.wilsonAction Finset.univ (Ψ U)) ∧
      ∀ (U : P.GaugeConfig) (p : WeightedResponses.OrientedPlaquette m),
        P.faceEnergy U (τ p) = WeightedResponses.plaquetteEnergyOf (Ψ U) p.1 ∧
        P.faceCenter (τ p) = P.proj fun μ => D.mesh / 2 * ((WeightedResponses.doubledBarycentre p.1 μ).val : ℝ) := by
  intro D P m _ hP; have ha : PeriodicLattice.meshSize D.L ((D.K : ℕ) : ℤ) = D.mesh := rfl
  have h : PeriodFit D.L ((D.K : ℕ) : ℤ) P.sideLengths m :=
    { period := fun μ => by
        change (m : ℝ) * _ = ((P.mult μ : ℤ) : ℝ) * D.mesh; rw [hP μ, ha]
        push_cast; rfl
      mesh_ne_zero := by
        have h := D.isAdmissible.2; have hL : (0 : ℝ) < D.L := by exact_mod_cast (by omega : 0 < D.L)
        exact (zpow_pos hL _).ne'
      three_le := by
        have h4 := P.four_le_mult 0; rw [hP 0] at h4
        omega }
  refine ⟨toTorusField h, faceEquiv h, measurePreserving_toTorusField h, wilsonAction_eq h,
    fun U p => ⟨faceEnergy_eq h U p.1.1 p.2, ?_⟩⟩
  refine funext fun i => ?_; obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p
  have hside : P.sideLengths i = ((2 * m : ℕ) : ℝ) * (D.mesh / 2) := by
    rw [← h.period i, ha]; push_cast; ring
  let d (j : Fin 4) : ℕ := if i = j then 1 else 0
  have e := project_residue (div_ne_zero h.mesh_ne_zero (by norm_num : (2 : ℝ) ≠ 0)) hside
    (WeightedResponses.doubledBarycentre (x, μ, ν) i) ((2 * (x i).val + d μ + d ν : ℕ) : ℤ)
    (by rw [Int.cast_natCast]; rfl)
  rw [ha] at e
  change ((((x i).val : ℝ) * D.mesh : ℝ) : AddCircle (P.sideLengths i)) +
    ((D.mesh / 2 * (BoxTorus.basisVector μ i + BoxTorus.basisVector ν i) : ℝ) : AddCircle (P.sideLengths i)) =
      ((D.mesh / 2 * (((WeightedResponses.doubledBarycentre (x, μ, ν) i).val : ℕ) : ℝ) : ℝ) : AddCircle (P.sideLengths i))
  rw [mul_comm (D.mesh / 2) (((WeightedResponses.doubledBarycentre (x, μ, ν) i).val : ℕ) : ℝ), e, ← AddCircle.coe_add]
  congr 1; simp only [BoxTorus.basisVector, Pi.single_apply, d]
  push_cast; ring
end YangMills.Construction.SmallTorusCopies
end
