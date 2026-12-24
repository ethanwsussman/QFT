import YangMills.Foundations.Analysis.ResamplingProductCoordinates
import YangMills.Gibbs.Chessboard.TransferPicture
import YangMills.Lattice.GaugeGroup.HaarCoordinatesAndInversion
noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.ChessboardTori.TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
instance isProbabilityMeasure_slabHaar : IsProbabilityMeasure T.slabHaar := by unfold slabHaar; infer_instance
def edgeOfSlices (m : SlabCount) : (T.SliceLabel m × T.PositiveTransverseEdge) ⊕ (T.SliceLabel m × T.TransverseSite) →
      (T.torusPeriods m).DirectedEdge
  | .inl (i, b) => T.sliceEdge m i b
  | .inr (i, y) => T.axialEdge m i y
def faceOfSlices (m : SlabCount) :
    (T.SliceLabel m × T.TransverseFace) ⊕ (T.SliceLabel m × T.PositiveTransverseEdge) → (T.torusPeriods m).Face
  | .inl (i, q) => T.sliceFace m i q
  | .inr (i, b) => T.axialFace m i b
def SlabReversalProperties : Prop :=
  Function.Involutive T.slabReverse ∧ MeasurePreserving T.slabReverse T.slabHaar T.slabHaar ∧
    ∀ Φ : T.SlabConfig → ℂ, T.IsBoundedMeasurable Φ → T.IsBoundedMeasurable (T.reflectConj Φ)
def slabDecomposition (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) : (ZMod (m : ℕ) → T.SlabConfig) × (ZMod
    (m : ℕ) → T.SiteField) := (fun k => T.slabRestriction m k U, fun k => T.axialField m U (T.slabSliceIndex m k 0))
open Matrices Conventions
def transverseSiteOfInt (z : TransverseAxis T.axis → ℤ) : T.TransverseSite :=
  ⟨fun ν => (((z ν : ℝ) * D.mesh : ℝ) : AddCircle (T.transverseSide ν)),
    (AddSubgroup.mem_pi _).mpr fun ν _ => AddSubgroup.mem_zmultiples_iff.mpr ⟨z ν, by
      rw [← zsmul_eq_mul]
      rfl⟩⟩
theorem gridSite_inj (m : SlabCount) {i i' : T.SliceLabel m} {y y' : T.TransverseSite}
    (h : T.gridSite m i y = T.gridSite m i' y') : i = i' ∧ y = y' := by
  have hv := congrArg (fun x : (T.torusPeriods m).GridPoint => (x : (T.torusPeriods m).TorusSpace)) h
  constructor
  · have := congrFun hv T.axis
    simp only [gridSite, torusPoint_axis, coe_sliceTime_eq_iff] at this; simpa using this
  · refine Subtype.ext (funext fun ν => ?_)
    have := congrFun hv ν.1; simp only [gridSite, torusPoint_transverse] at this
    exact (addCircleCast (T.transverseSide_eq_sideLengths m ν)).injective this
theorem gridSite_surjective (m : SlabCount) (x : (T.torusPeriods m).GridPoint) : ∃ i y, T.gridSite m i y = x := by
  obtain ⟨i₀, h₀⟩ := T.exists_sliceTime_eq; obtain ⟨n, hn⟩ := x.2
  refine ⟨((n T.axis - i₀ : ℤ) : T.SliceLabel m), T.transverseSiteOfInt fun ν => n ν.1, ?_⟩
  refine Subtype.ext (funext fun ν => ?_); rw [hn]
  rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν
  · simp only [gridSite, torusPoint_axis, h₀]
    change _ = (((n T.axis : ℝ) * D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis))
    rw [TorusMetric.gridCast_eq_iff_zmod D.mesh_pos.ne' (T.sideLengths_axis m)]; simp
  · simp only [gridSite, torusPoint, dif_neg hν, transverseSiteOfInt, addCircleCast_coe] <;> rfl
theorem coe_mesh_ne_zero (m : SlabCount) (ν : Fin 4) :
    ((D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) ≠ 0 := fun h => by
  have hd := (TorusMetric.gridCast_eq_zero_iff (S := (T.torusPeriods m).sideLengths ν)
    (N := (T.torusPeriods m).mult ν) D.mesh_pos.ne' rfl 1).mp (by simpa using h)
  exact (not_le_of_gt ((by decide : (1 : ℤ) < 4).trans_le ((T.torusPeriods m).four_le_mult ν)))
    (Int.le_of_dvd one_pos hd)
theorem gridStepAt_injective (m : SlabCount) : Function.Injective (T.gridStepAt m) := fun ⦃ν⦄ ⦃ν'⦄ h => by
  by_contra hne; have := congrFun (congrArg Subtype.val h) ν
  rw [gridStepAt_apply, gridStepAt_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero] at this
  exact T.coe_mesh_ne_zero m ν this
theorem transverseStep_injective : Function.Injective T.transverseStep := fun ⦃ν⦄ ⦃ν'⦄ h => by
  let m : SlabCount := ⟨2, le_rfl⟩; have h₁ := T.gridSite_add_transverseStep m 0 0 ν
  rw [h, (T.gridSite_add_transverseStep m 0 0 ν')] at h₁
  exact Subtype.ext (T.gridStepAt_injective m (add_left_cancel h₁).symm)
theorem forwardEdge_source_edgeAxis (b : T.PositiveTransverseEdge) : T.forwardEdge b.1.source (T.edgeAxis b) = b :=
  Subtype.ext (TransverseEdge.ext rfl (eq_add_of_sub_eq' (T.target_sub_source b)).symm)
theorem edgeAxis_forwardEdge (y : T.TransverseSite) (ν : TransverseAxis T.axis) :
    T.edgeAxis (T.forwardEdge y ν) = ν := by
  apply T.transverseStep_injective
  rw [← T.target_sub_source]; exact add_sub_cancel_left _ _
theorem sliceEdge_isForward (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) :
    (T.sliceEdge m i b).IsForward :=
  ⟨(T.edgeAxis b).1, T.isNeighbourStep_of_eq_add m (by
    change T.gridSite m i b.1.target = T.gridSite m i b.1.source + _
    rw [← gridSite_add_transverseStep, ← target_sub_source, add_sub_cancel])⟩
theorem axialEdge_isForward (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) :
    (T.axialEdge m i y).IsForward := ⟨T.axis, T.isNeighbourStep_of_eq_add m (T.gridSite_add_one m i y)⟩
theorem sliceLabel_one_ne_zero (m : SlabCount) : (1 : T.SliceLabel m) ≠ 0 := by
  have hr := T.two_le_ratioNat; have hm := m.2
  have : Fact (1 < (m : ℕ) * T.ratioNat) := ⟨by nlinarith⟩; exact one_ne_zero
theorem edgeOfSlices_injective (m : SlabCount) : Function.Injective (T.edgeOfSlices m) := by
  have distinct (i j : T.SliceLabel m) (b : T.PositiveTransverseEdge) (y : T.TransverseSite) :
      T.sliceEdge m i b ≠ T.axialEdge m j y := fun h => by
    have hs := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h)
    have ht := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.target h)
    exact T.sliceLabel_one_ne_zero m (by simpa using ht.1.symm.trans hs.1)
  rintro (⟨i, b⟩ | ⟨i, y⟩) (⟨i', b'⟩ | ⟨i', y'⟩) h
  · obtain ⟨rfl, hs⟩ := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h)
    rw [(Subtype.ext (TransverseEdge.ext hs (T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.target h)).2) : b = b')]
  · exact absurd h (distinct i i' b y')
  · exact absurd h.symm (distinct i' i b' y)
  · obtain ⟨rfl, rfl⟩ := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h); rfl
theorem edgeFrom_transverse (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite)
    (ν : TransverseAxis T.axis) : BoxTorus.edgeFrom (T.gridSite m i y) ν.1 = T.sliceEdge m i (T.forwardEdge y ν) :=
  BoxTorus.DirectedEdge.ext rfl (T.gridSite_add_transverseStep m i y ν).symm
theorem edgeFrom_axis (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : BoxTorus.edgeFrom
    (T.gridSite m i y) T.axis = T.axialEdge m i y := BoxTorus.DirectedEdge.ext rfl (T.gridSite_add_one m i y).symm
theorem range_edgeOfSlices (m : SlabCount) : range (T.edgeOfSlices m) = {l | l.IsForward} := by
  ext l; refine ⟨?_, fun ⟨ν, hν⟩ => ?_⟩
  · rintro ⟨⟨i, b⟩ | ⟨i, y⟩, rfl⟩
    · exact T.sliceEdge_isForward m i b
    · exact T.axialEdge_isForward m i y
  · have hh : l.target = l.source + T.gridStepAt m ν := Subtype.ext (by simpa only [one_mul] using! hν.2)
    obtain ⟨i, y, hy⟩ := T.gridSite_surjective m l.source
    have hl : l = BoxTorus.edgeFrom (T.gridSite m i y) ν := BoxTorus.DirectedEdge.ext hy.symm (by rw [hh, hy]; rfl)
    rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | h
    · exact ⟨.inr (i, y), by rw [hl, edgeFrom_axis]; rfl⟩
    · exact ⟨.inl (i, T.forwardEdge y ⟨ν, h⟩), (hl.trans (T.edgeFrom_transverse m i y ⟨ν, h⟩)).symm⟩
def forwardEdgeEquiv (m : SlabCount) : (T.SliceLabel m × T.PositiveTransverseEdge) ⊕
    (T.SliceLabel m × T.TransverseSite) ≃ (T.torusPeriods m).ForwardEdge :=
  (Equiv.ofInjective _ (T.edgeOfSlices_injective m)).trans (Set.equivOfEq (T.range_edgeOfSlices m))
theorem axialField_apply (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig)
    (i : T.SliceLabel m) (y : T.TransverseSite) : T.axialField m U i y = U (T.forwardEdgeEquiv m (.inr (i, y))) :=
  dite_eq_left (T.axialEdge_isForward m i y)
theorem faceOfSlices_bijective (m : SlabCount) : Function.Bijective (T.faceOfSlices m) := by
  have distinct (i j : T.SliceLabel m) (q : T.TransverseFace) (b : T.PositiveTransverseEdge) :
      T.sliceFace m i q ≠ T.axialFace m j b := fun h => by
    have h₁ : q.axis₁.1 = min T.axis (T.edgeAxis b).1 := congrArg BoxTorus.Face.dir₁ h
    have h₂ : q.axis₂.1 = max T.axis (T.edgeAxis b).1 := congrArg BoxTorus.Face.dir₂ h
    exact (le_total T.axis (T.edgeAxis b).1).elim (fun hle => q.axis₁.2 (by rw [h₁, min_eq_left hle]))
      (fun hle => q.axis₂.2 (by rw [h₂, max_eq_left hle]))
  refine ⟨?_, fun ⟨x, ν, ρ, hνρ⟩ => ?_⟩
  · rintro (⟨i, q⟩ | ⟨i, b⟩) (⟨i', q'⟩ | ⟨i', b'⟩) h
    · have hb := T.gridSite_inj m (congrArg BoxTorus.Face.corner h); obtain rfl := hb.1
      rw [(TransverseFace.ext hb.2 (Subtype.ext (congrArg BoxTorus.Face.dir₁ h))
        (Subtype.ext (congrArg BoxTorus.Face.dir₂ h)) : q = q')]
    · exact absurd h (distinct i i' q b')
    · exact absurd h.symm (distinct i' i q' b)
    · have hb := T.gridSite_inj m (congrArg BoxTorus.Face.corner h)
      have h₁ : min T.axis (T.edgeAxis b).1 = min T.axis (T.edgeAxis b').1 := congrArg BoxTorus.Face.dir₁ h
      have h₂ : max T.axis (T.edgeAxis b).1 = max T.axis (T.edgeAxis b').1 := congrArg BoxTorus.Face.dir₂ h
      obtain rfl := hb.1
      have hd : T.edgeAxis b = T.edgeAxis b' := by
        apply Subtype.ext; simp only [min_def, max_def] at h₁ h₂
        split_ifs at h₁ h₂ <;> order
      suffices b = b' by rw [this]
      · rw [← T.forwardEdge_source_edgeAxis b, ← T.forwardEdge_source_edgeAxis b', hd, hb.2]
  · obtain ⟨i, y, rfl⟩ := T.gridSite_surjective m x
    rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | h₁
    · refine ⟨.inr (i, T.forwardEdge y ⟨ρ, (hνρ.ne' : ρ ≠ T.axis)⟩), ?_⟩
      refine BoxTorus.Face.ext rfl ?_ ?_ <;>
        simp [faceOfSlices, axialFace, edgeAxis_forwardEdge, min_eq_left hνρ.le, max_eq_right hνρ.le]
    · rcases (open Classical in Decidable.em (ρ = T.axis)) with rfl | h₂
      · refine ⟨.inr (i, T.forwardEdge y ⟨ν, h₁⟩), ?_⟩
        refine BoxTorus.Face.ext rfl ?_ ?_ <;>
          simp [faceOfSlices, axialFace, edgeAxis_forwardEdge, min_eq_right hνρ.le, max_eq_left hνρ.le]
      · exact ⟨.inl (i, ⟨y, ⟨ν, h₁⟩, ⟨ρ, h₂⟩, hνρ⟩), rfl⟩
theorem fullTrace_inv_eq_conj (u : StandingParameters.gaugeGroup) :
    ComplexMatrix2.fullTrace ((u⁻¹ : StandingParameters.gaugeGroup) : ComplexMatrix2) =
    starRingEnd ℂ (ComplexMatrix2.fullTrace (u : ComplexMatrix2)) := Matrix.trace_conjTranspose (u : ComplexMatrix2)
theorem fullTrace_inv (u : StandingParameters.gaugeGroup) : ComplexMatrix2.fullTrace
    ((u⁻¹ : StandingParameters.gaugeGroup) : ComplexMatrix2) = ComplexMatrix2.fullTrace (u : ComplexMatrix2) := by
  rw [fullTrace_inv_eq_conj, ComplexMatrix2.fullTrace_eq_two_re u.2, Complex.conj_ofReal]
theorem fullTrace_real (u : StandingParameters.gaugeGroup) :
      (((ComplexMatrix2.fullTrace (u : ComplexMatrix2)).re : ℝ) : ℂ) =
        ComplexMatrix2.fullTrace (u : ComplexMatrix2) := by
    rw [ComplexMatrix2.fullTrace_eq_two_re u.2, Complex.ofReal_re]
theorem faceEnergy_axialFace (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) (i : T.SliceLabel m)
    (b : T.PositiveTransverseEdge) : (((T.torusPeriods m).faceEnergy U (T.axialFace m i b) : ℝ) : ℂ) =
    1 - (1 / 2) * ComplexMatrix2.fullTrace (T.axialHolonomy (T.sliceField m U i)
    (T.sliceField m U (i + 1)) (T.axialField m U i) b : ComplexMatrix2) := by
  change ((1 - (1 / 2) * (ComplexMatrix2.fullTrace (BoxTorus.faceHolonomy U
    (T.axialFace m i b) : ComplexMatrix2)).re : ℝ) : ℂ) = _
  push_cast; rw [fullTrace_real]; apply congrArg (fun z : ℂ => 1 - (1 / 2) * z)
  have h₁ := T.gridSite_add_transverseStep m i b.1.source (T.edgeAxis b)
  have h₂ := T.gridSite_add_one m i b.1.source
  rw [← T.target_sub_source, add_sub_cancel] at h₁
  have e₁ (j) : BoxTorus.edgeFrom (T.gridSite m j b.1.source) (T.edgeAxis b).1 = T.sliceEdge m j b := by
    rw [edgeFrom_transverse, forwardEdge_source_edgeAxis]
  rcases lt_or_gt_of_ne (T.edgeAxis b).2 with h | h
  · refine Eq.trans ?_ (fullTrace_inv _)
    apply congrArg (fun u : StandingParameters.gaugeGroup => ComplexMatrix2.fullTrace (u : ComplexMatrix2))
    simp only [BoxTorus.faceHolonomy, axialFace, axialHolonomy]
    rw [min_eq_right h.le, max_eq_left h.le, ← h₁, ← h₂, edgeFrom_axis, edgeFrom_axis, e₁, e₁]
    change T.sliceField m U i b * T.axialField m U i b.1.target *
      (T.sliceField m U (i + 1) b)⁻¹ * (T.axialField m U i b.1.source)⁻¹ = _
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · simp only [BoxTorus.faceHolonomy, axialFace, axialHolonomy]
    rw [min_eq_left h.le, max_eq_right h.le, ← h₁, ← h₂, edgeFrom_axis, edgeFrom_axis, e₁, e₁]; rfl
theorem faceEnergy_sliceFace (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig)
    (i : T.SliceLabel m) (q : T.TransverseFace) :
    (T.torusPeriods m).faceEnergy U (T.sliceFace m i q) = T.faceAction q (T.sliceField m U i) := by
  refine congrArg (fun u : StandingParameters.gaugeGroup =>
    1 - (1 / 2 : ℝ) * (ComplexMatrix2.fullTrace (u : ComplexMatrix2)).re)
    (show BoxTorus.faceHolonomy U (T.sliceFace m i q) = T.faceHolonomy (T.sliceField m U i) q from ?_)
  simp only [BoxTorus.faceHolonomy, sliceFace, faceHolonomy]
  erw [← T.gridSite_add_transverseStep m i q.corner q.axis₁, ← T.gridSite_add_transverseStep m i q.corner q.axis₂]
  rw [edgeFrom_transverse T m i _ q.axis₁, edgeFrom_transverse T m i _ q.axis₂,
    edgeFrom_transverse T m i _ q.axis₂, edgeFrom_transverse T m i _ q.axis₁]
  rfl
theorem slabSliceIndex_eq_of_intCast (m : SlabCount) {c : ℤ} {k : ZMod (m : ℕ)} (hc : (c : ZMod (m : ℕ)) = k) (j : ℤ) :
    T.slabSliceIndex m k j = ((c * (T.ratioNat : ℤ) + j : ℤ) : T.SliceLabel m) := by
  rw [slabSliceIndex, ZMod.intCast_eq_intCast_iff_dvd_sub, add_sub_add_right_eq_sub, ← sub_mul, Nat.cast_mul]
  exact mul_dvd_mul_right ((ZMod.intCast_eq_intCast_iff_dvd_sub (k.cast : ℤ) c m).mp (by simp [hc])) _
theorem slabSliceIndex_add_one (m : SlabCount) (k : ZMod (m : ℕ)) (j : ℤ) :
    T.slabSliceIndex m k (j + 1) = T.slabSliceIndex m k j + 1 := by simp [slabSliceIndex, add_assoc]
theorem slabSliceIndex_succ_zero (m : SlabCount) (k : ZMod (m : ℕ)) :
    T.slabSliceIndex m (k + 1) 0 = T.slabSliceIndex m k (T.ratioNat : ℤ) := by
  rw [T.slabSliceIndex_eq_of_intCast m (c := (k.cast : ℤ) + 1) (by simp) 0, slabSliceIndex, add_mul, one_mul, add_zero]
def sliceInSlab (m : SlabCount) (p : ZMod (m : ℕ) × Fin T.ratioNat) : T.SliceLabel m :=
  T.slabSliceIndex m p.1 (((p.2 : ℕ) : ℤ) + 1)
theorem sliceInSlab_bijective (m : SlabCount) : Function.Bijective (T.sliceInSlab m) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun i => ?_, by simp [ZMod.card]⟩
  let n := (i - 1).val; have hr : 0 < T.ratioNat := lt_of_lt_of_le (by decide) T.two_le_ratioNat
  refine ⟨(((n / T.ratioNat : ℕ) : ℤ), ⟨n % T.ratioNat, Nat.mod_lt _ hr⟩), ?_⟩
  rw [sliceInSlab, slabSliceIndex_add_one, T.slabSliceIndex_eq_of_intCast m (c := ↑(n / T.ratioNat)) rfl]
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']; simp [n]
theorem measurePreserving_comp_equiv {A B : Type} [Countable A] [Countable B] (e : A ≃ B) :
    MeasurePreserving (fun (U : B → StandingParameters.gaugeGroup) a => U (e a))
    (ComplexMatrix2.haarPi B) (ComplexMatrix2.haarPi A) := ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : B => ComplexMatrix2.haarProb) e.injective⟩
theorem measurePreserving_sumSplit {A B : Type} [Countable A] [Countable B] :
    MeasurePreserving (fun f : A ⊕ B → StandingParameters.gaugeGroup => (f ∘ Sum.inl, f ∘ Sum.inr))
    (ComplexMatrix2.haarPi (A ⊕ B)) ((ComplexMatrix2.haarPi A).prod (ComplexMatrix2.haarPi B)) :=
  MeasurePreserving.symm (MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => StandingParameters.gaugeGroup)).symm
    (ProductCoordinates.infinitePi_sumElim_preserving (A := A) (B := B) ComplexMatrix2.haarProb)
theorem measurePreserving_curry {I κ : Type} [Fintype I] [Countable κ] :
    MeasurePreserving (fun (f : I × κ → StandingParameters.gaugeGroup) i b => f (i, b))
      (ComplexMatrix2.haarPi (I × κ)) (Measure.pi fun _ : I => ComplexMatrix2.haarPi κ) := by
  refine ⟨Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_curry (fun (_ : I) (_ : κ) => ComplexMatrix2.haarProb)
theorem slabReverse_involutive : Function.Involutive T.slabReverse := fun η => by
  refine Prod.ext (funext fun j => by simp [slabReverse]) (funext fun j => funext fun y => ?_)
  simp [slabReverse]
theorem slabReversalProperties
    (hinv : Measure.map (fun U : ComplexMatrix2.specialUnitary => U⁻¹) ComplexMatrix2.haarProb =
    ComplexMatrix2.haarProb) : T.SlabReversalProperties := by
  have hi : MeasurePreserving (fun (V : T.SiteField) y => (V y)⁻¹) T.siteHaar T.siteHaar := by
    refine ⟨Measurable.of_eval fun y => (measurable_pi_apply y).inv, ?_⟩
    simpa only [hinv] using! Measure.infinitePi_map_pi (fun _ : T.TransverseSite => ComplexMatrix2.haarProb)
      (f := fun _ (U : ComplexMatrix2.specialUnitary) => U⁻¹) (fun _ => measurable_inv)
  have hmp : MeasurePreserving T.slabReverse T.slabHaar T.slabHaar := by
    have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin T.ratioNat => T.edgeHaar) Fin.revPerm).symm
    have h₂ := (measurePreserving_piCongrLeft (fun _ : Fin (T.ratioNat - 1) => T.siteHaar) Fin.revPerm).symm
    exact h₁.prod ((measurePreserving_pi (fun _ : Fin (T.ratioNat - 1) => T.siteHaar)
      (fun _ => T.siteHaar) (fun _ => hi) :).comp h₂)
  refine ⟨T.slabReverse_involutive, hmp, ?_⟩; rintro Φ ⟨hm, C, hC⟩
  exact ⟨Complex.continuous_conj.measurable.comp (hm.comp hmp.measurable), C, fun η => by
    simpa [reflectConj] using hC (T.slabReverse η)⟩
abbrev SlabCoord : Type := (Fin T.ratioNat × T.PositiveTransverseEdge) ⊕ (Fin (T.ratioNat - 1) × T.TransverseSite)
/-- Reindex both edges and faces. A transverse label occurs at each slice,
while an axial label belongs either to a slab or to its boundary. -/
def slabCoordIndex (m : SlabCount) (A B : Type) :
    (ZMod (m : ℕ) × ((Fin T.ratioNat × A) ⊕ (Fin (T.ratioNat - 1) × B))) ⊕ (ZMod (m : ℕ) × B) →
      (T.SliceLabel m × A) ⊕ (T.SliceLabel m × B)
  | .inl (k, .inl (j, b)) => .inl (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1), b)
  | .inl (k, .inr (j, y)) => .inr (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1), y)
  | .inr (k, y) => .inr (T.slabSliceIndex m k 0, y)
/-- The edge and face label sets are finite, so counting and covering suffice. -/
theorem slabCoordIndex_bijective (m : SlabCount) (A B : Type) [Finite A] [Finite B] :
    Function.Bijective (T.slabCoordIndex m A B) := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (⟨i, b⟩ | ⟨i, y⟩)
    · obtain ⟨⟨k, j⟩, rfl⟩ := (T.sliceInSlab_bijective m).2 i; exact ⟨.inl (k, .inl (j, b)), rfl⟩
    · obtain ⟨⟨k, j⟩, rfl⟩ := (T.sliceInSlab_bijective m).2 i
      if hj : (j : ℕ) + 1 < T.ratioNat then exact ⟨.inl (k, .inr (⟨j, by omega⟩, y)), rfl⟩ else ?neg
      · refine ⟨.inr (k + 1, y), ?_⟩; have hlast : (T.ratioNat : ℤ) = (j.val : ℤ) + 1 := by omega
        simp only [slabCoordIndex, sliceInSlab, T.slabSliceIndex_succ_zero, hlast]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [← mul_add, add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (show 1 ≤ T.ratioNat by have := T.two_le_ratioNat; omega)]
    ring
def slabCoordEquiv (m : SlabCount) : (ZMod (m : ℕ) × T.SlabCoord) ⊕
    (ZMod (m : ℕ) × T.TransverseSite) ≃ (T.torusPeriods m).ForwardEdge := (Equiv.ofBijective _
    (T.slabCoordIndex_bijective m T.PositiveTransverseEdge T.TransverseSite)).trans (T.forwardEdgeEquiv m)
theorem slabCoordEquiv_inl_inl (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig)
    (k : ZMod (m : ℕ)) (j : Fin T.ratioNat) (b : T.PositiveTransverseEdge) :
    U (T.slabCoordEquiv m (.inl (k, .inl (j, b)))) = (T.slabRestriction m k U).1 j b :=
  Eq.symm (dite_eq_left (T.sliceEdge_isForward m (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1)) b))
theorem slabCoordEquiv_inl_inr (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) (k : ZMod (m : ℕ))
    (j : Fin (T.ratioNat - 1)) (y : T.TransverseSite) : U (T.slabCoordEquiv m (.inl (k, .inr (j, y)))) =
    (T.slabRestriction m k U).2 j y := (T.axialField_apply m U _ y).symm
theorem slabRestriction_surjective (m : SlabCount) (k : ZMod (m : ℕ)) :
    Function.Surjective (T.slabRestriction m k) := fun η => by
  let value : (ZMod (m : ℕ) × T.SlabCoord) ⊕ (ZMod (m : ℕ) × T.TransverseSite) → StandingParameters.gaugeGroup
    | .inl (_, .inl (j, b)) => η.1 j b
    | .inl (_, .inr (j, y)) => η.2 j y
    | .inr _ => 1
  let U := value ∘ (T.slabCoordEquiv m).symm
  refine ⟨U, Prod.ext (funext fun j => funext fun b => ?_) (funext fun j => funext fun y => ?_)⟩
  · simpa only [U, Function.comp_apply, Equiv.symm_apply_apply, value] using (T.slabCoordEquiv_inl_inl m U k j b).symm
  · simpa only [U, Function.comp_apply, Equiv.symm_apply_apply, value] using (T.slabCoordEquiv_inl_inr m U k j y).symm
theorem measurePreserving_slabDecomposition (m : SlabCount) :
    MeasurePreserving (T.slabDecomposition m) (T.torusPeriods m).haarMeasure
      ((Measure.pi fun _ : ZMod (m : ℕ) => T.slabHaar).prod (Measure.pi fun _ : ZMod (m : ℕ) => T.siteHaar)) := by
  letI sfPi (I : Type) [Countable I] : SFinite (ComplexMatrix2.haarPi I) := inferInstance
  have h₂ := measurePreserving_sumSplit (A := ZMod (m : ℕ) × T.SlabCoord) (B := ZMod (m : ℕ) × T.TransverseSite)
  have h₃ := measurePreserving_curry (I := ZMod (m : ℕ)) (κ := T.SlabCoord)
  have h₃' := measurePreserving_curry (I := ZMod (m : ℕ)) (κ := T.TransverseSite)
  have hC := ((measurePreserving_curry (I := Fin T.ratioNat) (κ := T.PositiveTransverseEdge)).prod
    (measurePreserving_curry (I := Fin (T.ratioNat - 1)) (κ := T.TransverseSite))).comp measurePreserving_sumSplit
  have h₅ := ((measurePreserving_pi (fun _ : ZMod (m : ℕ) => ComplexMatrix2.haarPi T.SlabCoord)
    (fun _ => T.slabHaar) (fun _ => hC) :).comp h₃).prod h₃'
  convert h₅.comp (h₂.comp (measurePreserving_comp_equiv (T.slabCoordEquiv m))) using 1 <;> try rfl
  refine funext fun U => Prod.ext (funext fun k => Prod.ext (funext fun j => funext fun b => ?_)
    (funext fun j => funext fun y => ?_)) (funext fun k => funext fun y => ?_)
  · exact (T.slabCoordEquiv_inl_inl m U k j b).symm
  · exact (T.slabCoordEquiv_inl_inr m U k j y).symm
  · exact T.axialField_apply m U (T.slabSliceIndex m k 0) y
theorem continuous_fullTrace : Continuous fun u : StandingParameters.gaugeGroup =>
    ComplexMatrix2.fullTrace (u : ComplexMatrix2) := Continuous.matrix_trace continuous_subtypeVal
theorem continuous_boltzmannFactor : Continuous (boltzmannFactor D) := by
  exact Complex.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub (continuous_const.mul continuous_fullTrace)))
theorem continuous_wilsonSlabBoltzmann : Continuous T.wilsonSlabBoltzmann := by
  unfold wilsonSlabBoltzmann
  refine Continuous.mul (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun q _ => ?_)
    (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun b _ => ?_)
  · have h : Continuous fun η : T.SlabConfig => T.faceHolonomy (η.1 j) q := by unfold faceHolonomy; fun_prop
    exact Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (continuous_fullTrace.comp h))))))
  · refine (continuous_boltzmannFactor (D := D)).comp ?_; unfold axialHolonomy; fun_prop
theorem isBoundedMeasurable_wilsonSlabBoltzmann : T.IsBoundedMeasurable T.wilsonSlabBoltzmann := by
  have hc := T.continuous_wilsonSlabBoltzmann
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable, C, fun η => hC η (mem_univ _)⟩
theorem exp_wilsonWeight_eq_slabProduct (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) :
    Complex.exp (-(D.β : ℂ) * ((T.torusPeriods m).wilsonAction U : ℂ)) =
      ∏ k : ZMod (m : ℕ), (T.wilsonSlabBoltzmann (T.slabRestriction m k U) * ∏ b : T.PositiveTransverseEdge,
          boltzmannFactor D (T.axialHolonomy (T.sliceField m U (T.slabSliceIndex m k 0))
            (T.sliceField m U (T.slabSliceIndex m k 1))
            (T.axialField m U (T.slabSliceIndex m k 0)) b)) := by
  -- The same slab indexing that separates edges also separates transverse and axial faces.
  let faces := T.faceOfSlices m ∘ T.slabCoordIndex m T.TransverseFace T.PositiveTransverseEdge
  let e := Equiv.ofBijective faces ((T.faceOfSlices_bijective m).comp (T.slabCoordIndex_bijective m _ _))
  have hsum : (T.torusPeriods m).wilsonAction U = ∑ x, (T.torusPeriods m).faceEnergy U (faces x) :=
    (finsum_comp_equiv e (f := (T.torusPeriods m).faceEnergy U)).symm.trans (finsum_eq_sum_of_fintype _)
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Complex.ofReal_add, mul_add, Complex.exp_add, Finset.prod_mul_distrib]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]; refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, wilsonSlabBoltzmann]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun q _ => ?_
      simp only [faces, Function.comp_apply, slabCoordIndex, faceOfSlices, faceEnergy_sliceFace, slabRestriction]
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => ?_
      have he : T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1) + 1 = T.slabSliceIndex m k ((((j : ℕ) + 1 : ℕ) : ℤ) + 1) := by
        rw [← slabSliceIndex_add_one]; push_cast; rfl
      simp only [faces, Function.comp_apply, slabCoordIndex, faceOfSlices, faceEnergy_axialFace, he,
        slabRestriction, boltzmannFactor]
  · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun b _ => ?_
    have hs := T.slabSliceIndex_add_one m k 0; rw [zero_add] at hs
    simp only [faces, Function.comp_apply, slabCoordIndex, faceOfSlices, faceEnergy_axialFace, hs, boltzmannFactor]
end YangMills.Construction.ChessboardTori.TransferSetup
end
