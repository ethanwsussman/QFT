import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate ComplexOrder Matrix
open Matrix

namespace YangMills.Construction.InfiniteLattice
open Matrices
abbrev AmbientSpace : Type := Fin 4 → ℝ
def latticeSubgroup (a : ℝ) : AddSubgroup AmbientSpace where
  carrier := {x | ∃ n : Fin 4 → ℤ, ∀ μ, x μ = (n μ : ℝ) * a}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨n', hn'⟩; exact ⟨n + n', fun μ => by simp [hn, hn', add_mul]⟩
  zero_mem' := ⟨0, fun μ => by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩; exact ⟨-n, fun μ => by simp [hn]⟩
theorem torusProj_eq_iff_sub_mem (S : ℝ) (x y : AmbientSpace) : TorusMetric.torusProj S x =
    TorusMetric.torusProj S y ↔ x - y ∈ latticeSubgroup S := TorusMetric.torusProj_eq_iff_periods S x y
abbrev LatticePoint (a : ℝ) : Type := ↥(latticeSubgroup a)
def axisStep (a : ℝ) (μ : Fin 4) : LatticePoint a :=
  ⟨Pi.single μ a, Pi.single μ 1, fun ν => by
    simp [Pi.single_apply, Int.cast_ite, ite_mul]⟩
@[ext]
structure Link (a : ℝ) where
  initial : LatticePoint a
  terminal : LatticePoint a
  isAdjacent : ∃ μ : Fin 4, terminal - initial = axisStep a μ ∨ terminal - initial = -axisStep a μ
variable {a : ℝ}
def latticePointHom (a : ℝ) : (Fin 4 → ℤ) →+ LatticePoint a where
  toFun m := ⟨fun μ => (m μ : ℝ) * a, m, fun _ => rfl⟩
  map_zero' := Subtype.ext (funext fun μ => by simp)
  map_add' m m' := Subtype.ext (funext fun μ => by simp [add_mul])
theorem latticePointHom_surjective (a : ℝ) : Function.Surjective (latticePointHom a) := by
  rintro ⟨x, m, hm⟩; exact ⟨m, Subtype.ext (funext fun μ => (hm μ).symm)⟩
instance latticePoint_countable : Countable (LatticePoint a) := (latticePointHom_surjective a).countable
instance gaugeLink_countable : Countable (Link a) :=
  Function.Injective.countable (f := fun b : Link a => (b.initial, b.terminal)) fun _ _ h =>
    Link.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem axisStep_apply (i ν : Fin 4) :
    ((axisStep a i : LatticePoint a) : AmbientSpace) ν = if ν = i then a else 0 := by
  simp [axisStep, Pi.single_apply]
theorem eq_of_axisStep_multiple (ha : a ≠ 0) {ν μ : Fin 4} {t n : ℤ} (hn : n ≠ 0)
    (e : t • axisStep a ν = n • axisStep a μ) : ν = μ ∧ t = n := by
  have hμ : (if μ = ν then (t : ℝ) * a else 0) = (n : ℝ) * a := by
    simpa [axisStep, Pi.single_apply, zsmul_eq_mul, mul_ite] using congrFun (congrArg Subtype.val e) μ
  split at hμ
  · exact ⟨‹μ = ν›.symm, by exact_mod_cast mul_right_cancel₀ ha hμ⟩
  · exact ((mul_ne_zero (by exact_mod_cast hn) ha : (n : ℝ) * a ≠ 0) hμ.symm).elim
theorem axisStep_injective_of_ne_zero (ha : a ≠ 0) : Function.Injective (axisStep a) := fun μ ν e =>
  (eq_of_axisStep_multiple ha (ν := μ) (μ := ν) (t := 1) (n := 1) one_ne_zero (by simpa using e)).1
theorem axisStep_ne_neg_of_ne_zero (ha : a ≠ 0) (μ ν : Fin 4) : axisStep a μ ≠ -axisStep a ν := fun e => by
  have h := (eq_of_axisStep_multiple ha (ν := μ) (μ := ν) (t := 1) (n := -1) (by decide) (by simpa using e)).2
  norm_num at h
namespace Link
def IsPositivelyOriented (b : Link a) : Prop := ∃ μ : Fin 4, b.terminal - b.initial = axisStep a μ
def opposite (b : Link a) : Link a where
  initial := b.terminal
  terminal := b.initial
  isAdjacent := by
    rw [← neg_sub b.terminal b.initial]; simpa only [neg_eq_iff_eq_neg, neg_neg, or_comm] using b.isAdjacent
def translate (b : Link a) (v : LatticePoint a) : Link a where
  initial := b.initial + v
  terminal := b.terminal + v
  isAdjacent := by simpa only [add_sub_add_right_eq_sub] using! b.isAdjacent
theorem translate_positive {b : Link a} (hb : b.IsPositivelyOriented) (v : LatticePoint a) :
    (b.translate v).IsPositivelyOriented := by
  change ∃ μ, b.terminal + v - (b.initial + v) = axisStep a μ; rwa [add_sub_add_right_eq_sub]
def forwardFrom (x : LatticePoint a) (μ : Fin 4) : Link a := ⟨x, x + axisStep a μ, μ, Or.inl (add_sub_cancel_left _ _)⟩
theorem opposite_positive_of_not {b : Link a} (h : ¬b.IsPositivelyOriented) : b.opposite.IsPositivelyOriented := by
  obtain ⟨μ, h₁ | h₁⟩ := b.isAdjacent
  · exact absurd ⟨μ, h₁⟩ h
  · exact ⟨μ, (neg_sub b.terminal b.initial).symm.trans (neg_eq_iff_eq_neg.mpr h₁)⟩
theorem opposite_not_positive_of_ne_zero (ha : a ≠ 0) {e : Link a}
    (h : e.IsPositivelyOriented) : ¬ e.opposite.IsPositivelyOriented := by
  obtain ⟨μ, hμ⟩ := h
  rintro ⟨ν, hν⟩
  exact axisStep_ne_neg_of_ne_zero ha μ ν (hμ.symm.trans ((neg_sub _ _).symm.trans (congrArg Neg.neg hν)))
theorem xor_positive_opposite (ha : a ≠ 0) (b : Link a) :
    Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented := by
  by_cases h : b.IsPositivelyOriented
  · exact Or.inl ⟨h, opposite_not_positive_of_ne_zero ha h⟩
  · exact Or.inr ⟨opposite_positive_of_not h, h⟩
end Link
@[ext]
structure ElementaryPlaquette (a : ℝ) where
  corner : LatticePoint a
  lowAxis : Fin 4
  highAxis : Fin 4
  lowAxis_lt_highAxis : lowAxis < highAxis
namespace ElementaryPlaquette
def center (p : ElementaryPlaquette a) : AmbientSpace :=
  (p.corner : AmbientSpace) + Pi.single p.lowAxis (a / 2) + Pi.single p.highAxis (a / 2)
def edges (p : ElementaryPlaquette a) : List (Link a) :=
  [Link.forwardFrom p.corner p.lowAxis, Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis,
    Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis, Link.forwardFrom p.corner p.highAxis]
end ElementaryPlaquette
def faceHolonomy (U : Link a → ComplexMatrix2.specialUnitary) (p : ElementaryPlaquette a) :
    ComplexMatrix2.specialUnitary :=
  U (Link.forwardFrom p.corner p.lowAxis) * U (Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis) *
    (U (Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis))⁻¹ * (U (Link.forwardFrom p.corner p.highAxis))⁻¹
def faceEnergy (U : Link a → ComplexMatrix2.specialUnitary) (p : ElementaryPlaquette a) : ℝ :=
  1 - (1 / 2) * (ComplexMatrix2.fullTrace (faceHolonomy U p : ComplexMatrix2)).re
theorem continuous_faceEnergy_of_links {X : Type*} [TopologicalSpace X] {U : X → Link a → ComplexMatrix2.specialUnitary}
    (hU : ∀ b, Continuous fun x => U x b) (p : ElementaryPlaquette a) : Continuous fun x => faceEnergy (U x) p := by
  have hol : Continuous fun x => faceHolonomy (U x) p := by
    unfold faceHolonomy; exact (((hU _).mul (hU _)).mul (hU _).inv).mul (hU _).inv
  have hh := continuous_subtype_val.comp hol
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hh.matrix_trace))
def GaugeField (a : ℝ) : Type := {U : Link a → ComplexMatrix2.specialUnitary // ∀ b, U b.opposite = (U b)⁻¹}
theorem isClosed_gaugeFieldValues (a : ℝ) :
    IsClosed {U : Link a → ComplexMatrix2.specialUnitary | ∀ b, U b.opposite = (U b)⁻¹} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_eq (continuous_apply _) (continuous_apply b).inv
instance : CoeFun (GaugeField a) fun _ => Link a → ComplexMatrix2.specialUnitary := ⟨Subtype.val⟩
theorem GaugeField.ext_of_positive {V W : GaugeField a}
    (h : ∀ b : Link a, b.IsPositivelyOriented → V b = W b) : V = W := by
  refine Subtype.ext (funext fun b => ?_)
  if hb : b.IsPositivelyOriented then exact h b hb else ?neg
  · have he := h b.opposite (Link.opposite_positive_of_not hb)
    rw [V.2, W.2] at he; exact inv_injective he
instance : TopologicalSpace (GaugeField a) :=
  inferInstanceAs (TopologicalSpace {U : Link a → ComplexMatrix2.specialUnitary // ∀ b, U b.opposite = (U b)⁻¹})
instance GaugeField.compactSpace : CompactSpace (GaugeField a) :=
  isCompact_iff_compactSpace.mp (isClosed_gaugeFieldValues a).isCompact
instance GaugeField.secondCountable : SecondCountableTopology (GaugeField a) :=
  TopologicalSpace.Subtype.secondCountableTopology
    {U : Link a → ComplexMatrix2.specialUnitary | ∀ b, U b.opposite = (U b)⁻¹}
instance GaugeField.t2Space : T2Space (GaugeField a) :=
  inferInstanceAs (T2Space {U : Link a → ComplexMatrix2.specialUnitary // ∀ b, U b.opposite = (U b)⁻¹})
instance GaugeField.metrizableSpace : TopologicalSpace.MetrizableSpace (GaugeField a) := by infer_instance
instance : MeasurableSpace (GaugeField a) := borel (GaugeField a)
instance : BorelSpace (GaugeField a) := ⟨rfl⟩
theorem GaugeField.measure_ext {μ ν : Measure (GaugeField a)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : GaugeField a → ℂ, Continuous f → (∫ U, f U ∂μ) = ∫ U, f U ∂ν) : μ = ν := by
  have happrox : HasOuterApproxClosed (GaugeField a) := by
    let _ := TopologicalSpace.metrizableSpaceMetric (GaugeField a); infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact h _ (Complex.continuous_ofReal.comp f.continuous)
@[reducible] def linkSigma (ℬ : Set (Link a)) : MeasurableSpace (GaugeField a) :=
  ⨆ b ∈ ℬ, MeasurableSpace.comap (fun U : GaugeField a => U b) inferInstance
theorem linkSigma_eq_comap_pi (L : Set (Link a)) :
    linkSigma L = MeasurableSpace.comap (fun U : GaugeField a => fun b : L => U b) MeasurableSpace.pi := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_subtype' (f := fun (b : Link a) (_ : b ∈ L) =>
    MeasurableSpace.comap (fun U : GaugeField a => U b) inferInstance)
def linksWithin (S : Set AmbientSpace) : Set (Link a) :=
  {b | (b.initial : AmbientSpace) ∈ S ∧ (b.terminal : AmbientSpace) ∈ S}
@[reducible] def regionSigma (S : Set AmbientSpace) : MeasurableSpace (GaugeField a) := linkSigma (linksWithin S)
def IsBoundedObservable (A : GaugeField a → ℂ) : Prop := Measurable A ∧ ∃ C : ℝ, ∀ U, ‖A U‖ ≤ C
theorem IsBoundedObservable.memLp {F : GaugeField a → ℂ} (hF : IsBoundedObservable F)
    (p : ℝ≥0∞) (μ : Measure (GaugeField a)) [IsFiniteMeasure μ] : MemLp F p μ :=
  match hF with | ⟨hm, C, hC⟩ => MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
theorem IsBoundedObservable.integrable {F : GaugeField a → ℂ} (hF : IsBoundedObservable F)
    (μ : Measure (GaugeField a)) [IsFiniteMeasure μ] : Integrable F μ := memLp_one_iff_integrable.mp (hF.memLp 1 μ)
theorem IsBoundedObservable.of_continuous {F : GaugeField a → ℂ} (hF : Continuous F) : IsBoundedObservable F := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.measurable, C, fun U => hC U (mem_univ U)⟩
def observableSupNorm (A : GaugeField a → ℂ) : ℝ := ⨆ U, ‖A U‖
theorem IsBoundedObservable.norm_le_observableSupNorm {F : GaugeField a → ℂ} (hF : IsBoundedObservable F)
    (U : GaugeField a) : ‖F U‖ ≤ observableSupNorm F := by
  obtain ⟨_, C, hC⟩ := hF
  exact le_ciSup (f := fun U => ‖F U‖) ⟨C, by rintro _ ⟨U, rfl⟩; exact hC U⟩ U
def IsRegionMeasurable (S : Set AmbientSpace) (A : GaugeField a → ℂ) : Prop := Measurable[regionSigma S] A
def IsLocalObservable (A : GaugeField a → ℂ) : Prop :=
  ∃ S : Set AmbientSpace, Bornology.IsBounded S ∧ IsRegionMeasurable S A
def IsBoundedBorelCompactlySupported {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (f : AmbientSpace → E) : Prop := Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ HasCompactSupport f
def smearedEnergy {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : AmbientSpace → E)
    (U : GaugeField a) : E := ∑ᶠ p : ElementaryPlaquette a, faceEnergy U p • f p.center
structure LatticeSymmetry (a : ℝ) where
  toFun : AmbientSpace → AmbientSpace
  preservesDist : ∀ x y, TorusMetric.euclidNormVec (toFun x - toFun y) = TorusMetric.euclidNormVec (x - y)
  image_eq : toFun '' (latticeSubgroup a : Set AmbientSpace) = latticeSubgroup a
theorem int_vec_unit_of_sum_sq_eq_one (n : Fin 4 → ℤ) (h : ∑ ν, n ν ^ 2 = 1) :
    ∃ μ, n = Pi.single μ 1 ∨ n = -Pi.single μ 1 := by
  obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hsplit := Finset.add_sum_erase Finset.univ (fun ν => n ν ^ 2) (Finset.mem_univ μ)
  have hrest : 0 ≤ ∑ ν ∈ Finset.univ.erase μ, n ν ^ 2 := Finset.sum_nonneg fun ν _ => sq_nonneg _
  have := sq_nonneg (n μ)
  have hone : n μ ^ 2 = 1 := by omega
  have hzero : ∑ ν ∈ Finset.univ.erase μ, n ν ^ 2 = 0 := by omega
  have he : n = Pi.single μ (n μ) := funext fun ν => by
    by_cases hν : ν = μ
    · simp [hν]
    rw [Pi.single_eq_of_ne hν]
    exact (Finset.sum_sq_eq_zero_iff _ n).mp hzero ν (Finset.mem_erase.mpr ⟨hν, Finset.mem_univ ν⟩)
  refine ⟨μ, ?_⟩
  rcases sq_eq_one_iff.mp hone with e | e <;> rw [he, e] <;> simp [Pi.single_neg]
theorem euclidNormVec_single (μ : Fin 4) (t : ℝ) : TorusMetric.euclidNormVec (Pi.single μ t : AmbientSpace) = |t| := by
  simp [TorusMetric.euclidNormVec, Pi.single_apply, ite_pow, Real.sqrt_sq_eq_abs]
/-- The closed ball of one spacing on the lattice consists of the origin
and the signed coordinate steps. -/
theorem zero_or_axisStep_of_euclidNormVec_le (x : LatticePoint a) (h : TorusMetric.euclidNormVec x ≤ |a|) :
    x = 0 ∨ ∃ μ : Fin 4, x = axisStep a μ ∨ x = -axisStep a μ := by
  obtain ⟨n, hn⟩ := x.2
  by_cases ha : a = 0
  · exact Or.inl (Subtype.ext (funext fun ν => by simp [hn, ha]))
  have hbound := (Real.sqrt_le_iff.mp h).2; rw [sq_abs] at hbound
  simp only [hn, mul_pow, ← Finset.sum_mul] at hbound
  have hsum : ∑ ν, n ν ^ 2 ≤ 1 := by
    have : ∑ ν, (n ν : ℝ) ^ 2 ≤ 1 := le_of_mul_le_mul_right (hbound.trans_eq (one_mul _).symm) (sq_pos_of_ne_zero ha)
    exact_mod_cast this
  have hnn : 0 ≤ ∑ ν, n ν ^ 2 := Finset.sum_nonneg fun ν _ => sq_nonneg _
  rcases (by omega : ∑ ν, n ν ^ 2 = 0 ∨ ∑ ν, n ν ^ 2 = 1) with hz | hu
  · refine Or.inl (Subtype.ext (funext fun ν => ?_))
    simp [hn, (Finset.sum_sq_eq_zero_iff _ n).mp hz ν (Finset.mem_univ ν)]
  obtain ⟨μ, hμ⟩ := int_vec_unit_of_sum_sq_eq_one n hu
  refine Or.inr ⟨μ, hμ.imp (fun e => Subtype.ext (funext fun ν => ?_))
    (fun e => Subtype.ext (funext fun ν => ?_))⟩ <;>
    by_cases hν : ν = μ <;> simp [hn, e, axisStep, hν]
theorem isAdjacent_of_euclidNormVec (x y : LatticePoint a)
    (h : TorusMetric.euclidNormVec ((y : AmbientSpace) - x) = |a|) :
    ∃ μ : Fin 4, y - x = axisStep a μ ∨ y - x = -axisStep a μ := by
  rcases zero_or_axisStep_of_euclidNormVec_le (y - x) h.le with hz | hs
  · change TorusMetric.euclidNormVec (↑(y - x) : AmbientSpace) = |a| at h
    rw [hz] at h; have ha : a = 0 := by simpa [TorusMetric.euclidNormVec, eq_comm] using h
    exact ⟨0, Or.inl (by rw [hz]; exact Subtype.ext (by simp [axisStep, ha]))⟩
  · exact hs
theorem Link.euclidNormVec_terminal_sub_initial (b : Link a) :
    TorusMetric.euclidNormVec ((b.terminal : AmbientSpace) - b.initial) = |a| := by
  change TorusMetric.euclidNormVec (↑(b.terminal - b.initial) : AmbientSpace) = _
  obtain ⟨μ, h | h⟩ := b.isAdjacent <;> rw [h]
  · exact euclidNormVec_single μ a
  · simpa only [Pi.single_neg, abs_neg] using! euclidNormVec_single μ (-a)
namespace LatticeSymmetry
variable (s : LatticeSymmetry a)
def pointMap (x : LatticePoint a) : LatticePoint a := ⟨s.toFun x, s.image_eq.subset ⟨x, x.2, rfl⟩⟩
def linkMap (b : Link a) : Link a where
  initial := s.pointMap b.initial
  terminal := s.pointMap b.terminal
  isAdjacent := by
    apply isAdjacent_of_euclidNormVec
    change TorusMetric.euclidNormVec (s.toFun b.terminal - s.toFun b.initial) = |a|
    rw [s.preservesDist, b.euclidNormVec_terminal_sub_initial]
theorem exists_signed_step (i : Fin 4) : ∃ j, s.toFun (Pi.single i a) - s.toFun 0 = Pi.single j a ∨
    s.toFun (Pi.single i a) - s.toFun 0 = -Pi.single j a := by
  obtain ⟨j, h⟩ := (s.linkMap (Link.forwardFrom 0 i)).isAdjacent
  rw [← zero_add (Pi.single i a : AmbientSpace)]; exact ⟨j, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
def pullbackField (U : GaugeField a) : GaugeField a := ⟨fun b => U (s.linkMap b), fun b => U.2 (s.linkMap b)⟩
def actOn {E : Type*} (A : GaugeField a → E) : GaugeField a → E := fun U => A (s.pullbackField U)
theorem actOn_indicator_eq_iff (I : Set (GaugeField a)) :
    s.actOn (I.indicator (1 : GaugeField a → ℂ)) = I.indicator 1 ↔ s.pullbackField ⁻¹' I = I := by
  change (s.pullbackField ⁻¹' I).indicator (1 : GaugeField a → ℂ) = I.indicator 1 ↔ _
  exact ⟨Set.indicator_one_inj ℂ, fun h => congrArg (fun S => Set.indicator S (1 : GaugeField a → ℂ)) h⟩
end LatticeSymmetry
theorem GaugeField.continuous_link (b : Link a) : Continuous fun U : GaugeField a => U b := (continuous_apply b).comp
    (continuous_subtype_val (p := fun U : Link a → ComplexMatrix2.specialUnitary => ∀ b, U b.opposite = (U b)⁻¹))
theorem continuous_faceEnergy (p : ElementaryPlaquette a) : Continuous fun U : GaugeField a => faceEnergy U p :=
  continuous_faceEnergy_of_links GaugeField.continuous_link p
theorem smearedEnergy_eq_finsetSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : AmbientSpace → E}
    (hf : {p : ElementaryPlaquette a | f p.center ≠ 0}.Finite) (U : GaugeField a) :
    smearedEnergy f U = ∑ p ∈ hf.toFinset, faceEnergy U p • f p.center := by
  refine finsum_eq_sum_of_support_subset _ fun p hp => hf.mem_toFinset.mpr ?_; exact fun h0 => hp (by simp [h0])
theorem continuous_smearedEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AmbientSpace → E} (hf : {p : ElementaryPlaquette a | f p.center ≠ 0}.Finite) :
    Continuous (smearedEnergy f : GaugeField a → E) := by
  rw [funext (smearedEnergy_eq_finsetSum hf)]
  exact continuous_finsetSum _ fun p _ => (continuous_faceEnergy p).smul continuous_const
theorem GaugeField.continuous_of_links {X : Type*} [TopologicalSpace X] {U : X → GaugeField a}
    (h : ∀ b, Continuous fun x => U x b) : Continuous U :=
  Continuous.subtype_mk (p := fun F : Link a → ComplexMatrix2.specialUnitary => ∀ b, F b.opposite = (F b)⁻¹)
    (f := fun x => (U x).1) (continuous_pi h) fun x => (U x).2
theorem LatticeSymmetry.continuous_pullbackField (s : LatticeSymmetry a) : Continuous s.pullbackField :=
  GaugeField.continuous_of_links fun b => GaugeField.continuous_link (s.linkMap b)
theorem IsBoundedObservable.comp_measurable {c : ℝ} {A : GaugeField a → ℂ} (hA : IsBoundedObservable A)
    {f : GaugeField c → GaugeField a} (hf : Measurable f) : IsBoundedObservable (A ∘ f) :=
  match hA with | ⟨hm, C, hC⟩ => ⟨hm.comp hf, C, fun U => hC _⟩
theorem IsBoundedObservable.actOn {A : GaugeField a → ℂ} (hA : IsBoundedObservable A) (s : LatticeSymmetry a) :
    IsBoundedObservable (s.actOn A) := hA.comp_measurable s.continuous_pullbackField.measurable
theorem LatticeSymmetry.measurable_pullbackField_image (r : LatticeSymmetry a) (S : Set AmbientSpace) :
    @Measurable _ _ (regionSigma (r.toFun '' S)) (regionSigma S) r.pullbackField := by
  rw [measurable_iff_le_map]; refine iSup₂_le fun b hb => ?_
  rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp, ← MeasurableSpace.comap_le_iff_le_map]
  exact le_iSup₂_of_le (r.linkMap b) ⟨⟨_, hb.1, rfl⟩, ⟨_, hb.2, rfl⟩⟩ le_rfl
theorem LatticeSymmetry.isBounded_image (r : LatticeSymmetry a) (hr : Continuous r.toFun)
    {S : Set AmbientSpace} (hS : Bornology.IsBounded S) : Bornology.IsBounded (r.toFun '' S) :=
  (hS.isCompact_closure.image hr).isBounded.subset (Set.image_mono subset_closure)
theorem IsLocalObservable.actOn {F : GaugeField a → ℂ} (hF : IsLocalObservable F)
    (r : LatticeSymmetry a) (hr : Continuous r.toFun) : IsLocalObservable (r.actOn F) :=
  match hF with
  | ⟨S, hS, hm⟩ => ⟨r.toFun '' S, r.isBounded_image hr hS, Measurable.comp hm (r.measurable_pullbackField_image S)⟩
def shift (v : LatticePoint a) : LatticeSymmetry a where
  toFun x := x + v
  preservesDist x y := by simp
  image_eq := by
    ext x; refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact add_mem hy v.2
    · exact ⟨x - v, sub_mem hx v.2, by simp⟩
def LatticeSymmetry.comp (r r' : LatticeSymmetry a) : LatticeSymmetry a where
  toFun := r.toFun ∘ r'.toFun
  preservesDist x y := (r.preservesDist _ _).trans (r'.preservesDist x y)
  image_eq := by rw [image_comp, r'.image_eq, r.image_eq]
theorem shift_comp_shift (v w : LatticePoint a) : (shift v).comp (shift w) = shift (v + w) := by
  rw [LatticeSymmetry.comp, shift, shift, shift, LatticeSymmetry.mk.injEq]; funext x
  simp only [Function.comp_apply, AddSubgroup.coe_add]; abel
theorem shift_pullbackField_add (v w : LatticePoint a) (U : GaugeField a) :
    (shift (v + w)).pullbackField U = (shift w).pullbackField ((shift v).pullbackField U) := by
  rw [← shift_comp_shift]; rfl
theorem shift_zero_pullbackField (U : GaugeField a) : (shift (0 : LatticePoint a)).pullbackField U = U := by
  refine Subtype.ext (funext fun b => congrArg U.1 ?_)
  apply Link.ext <;> refine Subtype.ext ?_ <;>
    simp [LatticeSymmetry.linkMap, LatticeSymmetry.pointMap, shift]
theorem shift_actOn_add {E : Type*} (v w : LatticePoint a) (A : GaugeField a → E) :
    (shift (v + w)).actOn A = (shift v).actOn ((shift w).actOn A) :=
  funext fun U => congrArg A (shift_pullbackField_add v w U)
theorem shift_actOn_zero {E : Type*} (A : GaugeField a → E) : (shift (0 : LatticePoint a)).actOn A = A :=
  funext fun U => congrArg A (shift_zero_pullbackField U)
def IsSymmetricUnder (ν : Measure (GaugeField a)) (s : LatticeSymmetry a) : Prop :=
  ∀ A : GaugeField a → ℂ, IsBoundedObservable A → ∫ U, s.actOn A U ∂ν = ∫ U, A U ∂ν
theorem IsSymmetricUnder.measurePreserving {ν : Measure (GaugeField a)} [IsFiniteMeasure ν]
    {s : LatticeSymmetry a} (h : IsSymmetricUnder ν s) : MeasurePreserving s.pullbackField ν ν := by
  have hm := s.continuous_pullbackField.measurable; refine ⟨hm, GaugeField.measure_ext fun f hf => ?_⟩
  exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).trans (h f (IsBoundedObservable.of_continuous hf))
def IsShiftInvariant (ν : Measure (GaugeField a)) : Prop := ∀ v : LatticePoint a, IsSymmetricUnder ν (shift v)
def IsShiftInvariantSet (I : Set (GaugeField a)) : Prop :=
  MeasurableSet I ∧ ∀ v : LatticePoint a, (shift v).actOn (I.indicator (1 : GaugeField a → ℂ)) = I.indicator 1
@[reducible] def shiftInvariantSigma (a : ℝ) : MeasurableSpace (GaugeField a) where
  MeasurableSet' := IsShiftInvariantSet
  measurableSet_empty := ⟨MeasurableSet.empty, fun v =>
    ((shift v).actOn_indicator_eq_iff ∅).mpr rfl⟩
  measurableSet_compl I h := ⟨h.1.compl, fun v =>
    ((shift v).actOn_indicator_eq_iff Iᶜ).mpr (by
      rw [preimage_compl, ((shift v).actOn_indicator_eq_iff I).mp (h.2 v)])⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun v =>
    ((shift v).actOn_indicator_eq_iff (⋃ i, f i)).mpr (by
      rw [preimage_iUnion]
      exact iUnion_congr fun i =>
        ((shift v).actOn_indicator_eq_iff (f i)).mp ((h i).2 v))⟩
def facesTouching (𝓛 : Finset (Link a)) : Set (ElementaryPlaquette a) := {p | ∃ b ∈ p.edges, b ∈ 𝓛}
def IsPeriodicMeasure (ν : Measure (GaugeField a)) : Prop :=
  ∃ H : AddSubgroup (LatticePoint a), H.FiniteIndex ∧ ∀ v ∈ H, IsSymmetricUnder ν (shift v)
def smearedEnergyCumulant {n : ℕ} (ν : Measure (GaugeField a)) (f : Fin n → AmbientSpace → ℝ) : ℂ :=
  Cumulants.mixedCumulant ν fun i U => smearedEnergy (f i) U
def projectPoint (L m : ℕ) (j : ℤ) (x : LatticePoint (PeriodicLattice.meshSize L j)) : PeriodicLattice.Site L m j :=
  ⟨TorusMetric.torusProj (PeriodicLattice.torusSide L m) x, by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, fun μ => by simp [TorusMetric.torusProj, hn]⟩⟩
theorem projectPoint_sub (L m : ℕ) (j : ℤ) (x y : LatticePoint (PeriodicLattice.meshSize L j)) :
    projectPoint L m j (x - y) = projectPoint L m j x - projectPoint L m j y :=
  Subtype.ext (funext fun μ => by simp [projectPoint, TorusMetric.torusProj])
theorem projectPoint_neg (L m : ℕ) (j : ℤ) (x : LatticePoint (PeriodicLattice.meshSize L j)) :
    projectPoint L m j (-x) = -projectPoint L m j x :=
  Subtype.ext (funext fun μ => by simp [projectPoint, TorusMetric.torusProj])
theorem TorusCovering.torusProj_single {L m : ℕ} (ν : Fin 4) (t : ℝ) :
    TorusMetric.torusProj (PeriodicLattice.torusSide L m) (Pi.single ν t : AmbientSpace) =
      PeriodicLattice.pointOnAxis L m ν t :=
  funext fun μ => Pi.apply_single (fun _ : Fin 4 => fun x : ℝ =>
    (x : AddCircle (PeriodicLattice.torusSide L m))) (by simp) ν t μ
theorem projectPoint_axisStep (L m : ℕ) (j : ℤ) (μ : Fin 4) :
    projectPoint L m j (axisStep _ μ) = PeriodicLattice.unitStep L m j μ :=
  Subtype.ext (TorusCovering.torusProj_single (L := L) (m := m) μ (PeriodicLattice.meshSize L j))
def projectLink (L m : ℕ) (j : ℤ) (b : Link (PeriodicLattice.meshSize L j)) :
    PeriodicLattice.Bond L m j where
  source := projectPoint L m j b.initial
  target := projectPoint L m j b.terminal
  isNeighbour := by
    obtain ⟨μ, h | h⟩ := b.isAdjacent
    · exact ⟨μ, Or.inl (by rw [← projectPoint_sub, h, projectPoint_axisStep])⟩
    · exact ⟨μ, Or.inr (by rw [← projectPoint_sub, h, projectPoint_neg, projectPoint_axisStep])⟩
theorem TorusCovering.exists_projectPoint_eq {L m : ℕ} {j : ℤ} (y : PeriodicLattice.Site L m j) :
    ∃ x : InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L j), InfiniteLattice.projectPoint L m j x = y := by
  obtain ⟨k, hk⟩ := y.2; exact ⟨latticePointHom _ k, Subtype.ext (funext fun μ => (hk μ).symm)⟩
theorem PeriodicFieldDescent.exists_projectLink_eq {L m : ℕ} {j : ℤ} (c : PeriodicLattice.Bond L m j) :
    ∃ b : Link (PeriodicLattice.meshSize L j), projectLink L m j b = c := by
  obtain ⟨x, hx⟩ := TorusCovering.exists_projectPoint_eq c.source
  obtain ⟨μ, h | h⟩ := c.isNeighbour
  · refine ⟨Link.forwardFrom x μ, PeriodicLattice.Bond.ext hx ?_⟩
    change projectPoint L m j (x + axisStep _ μ) = c.target
    rw [← sub_neg_eq_add, projectPoint_sub, projectPoint_neg, projectPoint_axisStep, hx, sub_neg_eq_add,
      ← h, add_sub_cancel]
  · refine ⟨⟨x, x - axisStep _ μ, μ, Or.inr (by abel)⟩, PeriodicLattice.Bond.ext hx ?_⟩
    change projectPoint L m j (x - axisStep _ μ) = c.target
    rw [projectPoint_sub, projectPoint_axisStep, hx, sub_eq_add_neg, ← h, add_sub_cancel]
theorem specialUnitary_coe_inv (x : ComplexMatrix2.specialUnitary) :
    ((x⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2) = (x : ComplexMatrix2)⁻¹ :=
  PeriodicLattice.HaarWilsonInvarianceProof.coe_inv x
def liftField (L m : ℕ) (j : ℤ) (U : PeriodicLattice.Bond L m j → ComplexMatrix2) :
    GaugeField (PeriodicLattice.meshSize L j) :=
  open Classical in
  if h : U ∈ PeriodicLattice.compactGaugeFields L m j then
    ⟨fun b => ⟨U (projectLink L m j b), h.1 _ (mem_univ _)⟩, fun b => Subtype.ext (by
      rw [specialUnitary_coe_inv]
      exact h.2 (projectLink L m j b) (mem_univ _))⟩
  else ⟨fun _ => 1, fun _ => by simp⟩
def liftedWilsonMeasure (L m K : ℕ) (β : ℝ) : Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ))) :=
  (PeriodicLattice.wilsonGibbsMeasure L m K β).map (liftField L m (K : ℤ))
def IsWeakSubsequentialLimit {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν : Measure Ω) : Prop := IsProbabilityMeasure ν ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ F : BoundedContinuousFunction Ω ℝ, Tendsto (fun n => ∫ x, F x ∂μ (φ n)) atTop (𝓝 (∫ x, F x ∂ν))
def IsInfiniteVolumeLimit (L K : ℕ) (β : ℝ) (ν : Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ)))) : Prop :=
  IsWeakSubsequentialLimit (fun m => liftedWilsonMeasure L m K β) ν
def hyperplaneReflect (n : AmbientSpace) (c : ℝ) (x : AmbientSpace) : AmbientSpace :=
  x - (2 * (n ⬝ᵥ x - c) / (n ⬝ᵥ n)) • n
theorem dotProduct_hyperplaneReflect_sub {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x : AmbientSpace) :
    n ⬝ᵥ hyperplaneReflect n c x - c = -(n ⬝ᵥ x - c) := by
  simp only [hyperplaneReflect, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp; ring
theorem hyperplaneReflect_hyperplaneReflect {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x : AmbientSpace) :
    hyperplaneReflect n c (hyperplaneReflect n c x) = x := by
  rw [hyperplaneReflect, dotProduct_hyperplaneReflect_sub hn, mul_neg, neg_div, neg_smul,
    sub_neg_eq_add, hyperplaneReflect, sub_add_cancel]
theorem euclidNormVec_hyperplaneReflect_sub {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x y : AmbientSpace) :
    TorusMetric.euclidNormVec (hyperplaneReflect n c x - hyperplaneReflect n c y) =
      TorusMetric.euclidNormVec (x - y) := by
  have h (v : AmbientSpace) : TorusMetric.euclidNormVec v = Real.sqrt (v ⬝ᵥ v) := by
    simp [TorusMetric.euclidNormVec, dotProduct, sq]
  rw [h, h, hyperplaneReflect, hyperplaneReflect, sub_sub_sub_comm, ← sub_smul, ← sub_div,
    ← mul_sub, sub_sub_sub_cancel_right, ← dotProduct_sub]
  generalize x - y = d; congr 1
  rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_comm d n]
  simp only [smul_eq_mul]; field_simp; ring
inductive ReflectionClass where
  | axial (μ : Fin 4)
  | diagonal (μ ν : Fin 4) (lt : μ < ν) (sign : ℤˣ)
namespace ReflectionClass
def intNormal : ReflectionClass → Fin 4 → ℤ
  | axial μ => Pi.single μ 1
  | diagonal μ ν _ s => Pi.single μ 1 + (s : ℤ) • Pi.single ν 1
def realNormal (F : ReflectionClass) : AmbientSpace := fun κ => (F.intNormal κ : ℝ)
def IsAdmissibleLevel (a : ℝ) (c : ℝ) : ReflectionClass → Prop
  | axial _ => ∃ q : ℤ, c = (q : ℝ) * (a / 2)
  | diagonal _ _ _ _ => ∃ q : ℤ, c = (q : ℝ) * a
theorem realNormal_of_axial (μ : Fin 4) : (axial μ).realNormal = Pi.single μ 1 :=
  funext fun _ => by simp [realNormal, intNormal, Pi.single_apply, Int.cast_ite]
theorem realNormal_of_diagonal (μ ν : Fin 4) (lt : μ < ν) (s : ℤˣ) :
    (diagonal μ ν lt s).realNormal = Pi.single μ 1 + ((s : ℤ) : ℝ) • (Pi.single ν 1 : AmbientSpace) :=
  funext fun _ => by simp [realNormal, intNormal, Pi.single_apply, zsmul_eq_mul, Int.cast_ite]
theorem realNormal_dot_axial (μ : Fin 4) : (axial μ).realNormal ⬝ᵥ (axial μ).realNormal = 1 := by
  rw [realNormal_of_axial, single_one_dotProduct, Pi.single_eq_same]
theorem realNormal_dot_diagonal (μ ν : Fin 4) (lt : μ < ν) (s : ℤˣ) :
    (diagonal μ ν lt s).realNormal ⬝ᵥ (diagonal μ ν lt s).realNormal = 2 := by
  rw [realNormal_of_diagonal, add_dotProduct, dotProduct_add, dotProduct_add]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    norm_num [single_dotProduct, neg_dotProduct, dotProduct_neg, Pi.single_eq_of_ne lt.ne, Pi.single_eq_of_ne lt.ne']
theorem realNormal_dot_ne_zero (F : ReflectionClass) : F.realNormal ⬝ᵥ F.realNormal ≠ 0 := by
  cases F <;> norm_num [realNormal_dot_axial, realNormal_dot_diagonal]
end ReflectionClass
structure LatticeMirror (a : ℝ) where
  cls : ReflectionClass
  level : ℝ
  level_mem : cls.IsAdmissibleLevel a level
namespace LatticeMirror
def plane (P : LatticeMirror a) : Set AmbientSpace := {x | P.cls.realNormal ⬝ᵥ x = P.level}
theorem reflect_mem (P : LatticeMirror a) {x : AmbientSpace} (hx : x ∈ latticeSubgroup a) :
    hyperplaneReflect P.cls.realNormal P.level x ∈ latticeSubgroup a := by
  obtain ⟨p, hp⟩ := hx
  have hdot : P.cls.realNormal ⬝ᵥ x = ((∑ κ, P.cls.intNormal κ * p κ : ℤ) : ℝ) * a := by
    simp [dotProduct, ReflectionClass.realNormal, hp, Finset.sum_mul, mul_assoc]
  set I : ℤ := ∑ κ, P.cls.intNormal κ * p κ with hI
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * (P.cls.realNormal ⬝ᵥ x - P.level) /
      (P.cls.realNormal ⬝ᵥ P.cls.realNormal) = (t : ℝ) * a := by
    obtain ⟨F, c, hc⟩ := P
    cases F <;> obtain ⟨q, rfl⟩ := hc
    · refine ⟨2 * I - q, ?_⟩; rw [ReflectionClass.realNormal_dot_axial, hdot]
      push_cast; ring
    · refine ⟨I - q, ?_⟩; rw [ReflectionClass.realNormal_dot_diagonal, hdot]
      push_cast; ring
  refine ⟨p - t • P.cls.intNormal, fun μ => ?_⟩
  simp only [hyperplaneReflect, ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp, ReflectionClass.realNormal]
  push_cast; ring
def symmetry (P : LatticeMirror a) : LatticeSymmetry a where
  toFun := hyperplaneReflect P.cls.realNormal P.level
  preservesDist := euclidNormVec_hyperplaneReflect_sub P.cls.realNormal_dot_ne_zero P.level
  image_eq := by
    ext x; refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact P.reflect_mem hy
    · exact ⟨_, P.reflect_mem hx, hyperplaneReflect_hyperplaneReflect P.cls.realNormal_dot_ne_zero P.level x⟩
def IsHalfSpace (P : LatticeMirror a) (H : Set AmbientSpace) : Prop :=
  H = {x | P.level ≤ P.cls.realNormal ⬝ᵥ x} ∨ H = {x | P.cls.realNormal ⬝ᵥ x ≤ P.level}
end LatticeMirror
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
abbrev UnitLatticeSymmetry : Type := LatticeSymmetry 1
variable {a : ℝ}
def LatticeSymmetry.setImage (r : LatticeSymmetry a) (D : Set AmbientSpace) : Set AmbientSpace := r.toFun '' D
instance instMulLatticeSymmetry : Mul (LatticeSymmetry a) := ⟨LatticeSymmetry.comp⟩

def Link.LiesIn (b : Link a) (S : Set AmbientSpace) : Prop :=
  (b.initial : AmbientSpace) ∈ S ∧ (b.terminal : AmbientSpace) ∈ S
def boundedRegionObservables (a : ℝ) (S : Set AmbientSpace) : Set (GaugeField a → ℂ) :=
  {F | IsBoundedObservable F ∧ IsRegionMeasurable S F}
def localRegionObservables (a : ℝ) (S : Set AmbientSpace) : Set (GaugeField a → ℂ) :=
  ⋃ Q ∈ {Q : Set AmbientSpace | Bornology.IsBounded Q}, boundedRegionObservables a (S ∩ Q)

abbrev FieldSpace (a : ℝ) : Type := GaugeField a
def regionObservables (a : ℝ) (S : Set AmbientSpace) : Set (FieldSpace a → ℂ) :=
  {A | IsBoundedObservable A ∧ IsRegionMeasurable S A}

abbrev timeAxis : Fin 4 := 3
def halfSpacingTimes (a : ℝ) : Set ℝ := {t | ∃ m : ℤ, t = (m : ℝ) * (a / 2)}
variable {a : ℝ}
def equalTimeMirror (t : halfSpacingTimes a) : LatticeMirror a where
  cls := .axial timeAxis
  level := t
  level_mem := t.2
def timeReflect (t : halfSpacingTimes a) : LatticeSymmetry a := (equalTimeMirror t).symmetry
theorem timeReflect_apply (t : halfSpacingTimes a) (x : AmbientSpace) :
    (timeReflect t).toFun x = x - (2 * (x timeAxis - t)) • (Pi.single timeAxis 1 : AmbientSpace) := by
  change hyperplaneReflect (ReflectionClass.axial timeAxis).realNormal t x = _
  rw [hyperplaneReflect, ReflectionClass.realNormal_dot_axial, ReflectionClass.realNormal_of_axial]; simp
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
theorem regionSigma_mono {a : ℝ} {S T : Set AmbientSpace} (h : S ⊆ T) :
    (regionSigma S : MeasurableSpace (GaugeField a)) ≤ regionSigma T := biSup_mono fun _ he => ⟨h he.1, h he.2⟩
theorem IsBoundedObservable.add {a : ℝ} {f g : GaugeField a → ℂ} (hf : IsBoundedObservable f)
    (hg : IsBoundedObservable g) : IsBoundedObservable (f + g) := by
  obtain ⟨⟨mf, C, hC⟩, ⟨mg, D, hD⟩⟩ := hf, hg
  exact ⟨mf.add mg, C + D, fun U => (norm_add_le _ _).trans (add_le_add (hC U) (hD U))⟩
theorem IsBoundedObservable.mul {a : ℝ} {f g : GaugeField a → ℂ} (hf : IsBoundedObservable f)
    (hg : IsBoundedObservable g) : IsBoundedObservable (f * g) := by
  obtain ⟨⟨mf, C, hC⟩, ⟨mg, D, hD⟩⟩ := hf, hg
  refine ⟨mf.mul mg, C * D, fun U => ?_⟩
  rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hC U) (hD U) (norm_nonneg _) ((norm_nonneg _).trans (hC U))
theorem IsBoundedObservable.conj {a : ℝ} {f : GaugeField a → ℂ} (hf : IsBoundedObservable f) :
    IsBoundedObservable (fun U => (starRingEnd ℂ) (f U)) := by
  obtain ⟨mf, C, hC⟩ := hf; exact ⟨Complex.continuous_conj.measurable.comp mf, C, fun U => by simpa using hC U⟩
theorem IsBoundedObservable.const_smul {a : ℝ} {f : GaugeField a → ℂ}
    (hf : IsBoundedObservable f) (c : ℂ) : IsBoundedObservable (c • f) := by
  obtain ⟨mf, C, hC⟩ := hf; refine ⟨mf.const_smul c, ‖c‖ * C, fun U => ?_⟩
  rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC U) (norm_nonneg c)
end YangMills.Construction.InfiniteLattice
