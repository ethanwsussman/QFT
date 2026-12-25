import Mathlib.Topology.MetricSpace.ProperSpace.Real  import Mathlib.Topology.Order.Compact  import Mathlib.MeasureTheory.Constructions.BorelSpace.Real  import Solution.Lattice.Coordinates.WilsonGibbsMeasure  import Solution.GaugeGroups.GaugeGroup.Carrier  import Solution.Minimizers.Chains.BoundedDifferences  import Solution.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts  import Solution.Lattice.LogMomentGeneratingFunction  import Solution.Response.Bounds.AGapAmongFinitelyManyPointsProof  set_option autoImplicit false
noncomputable section  section  open MeasureTheory Set Filter  open scoped ENNReal Topology ComplexConjugate ComplexOrder Matrix  open Matrix  namespace YangMills.Construction.InfiniteLattice
abbrev AmbientSpace : Type := Fin 4 → ℝ
def latticeSubgroup (a : ℝ) : AddSubgroup AmbientSpace where
  carrier := {x | ∃ n : Fin 4 → ℤ, ∀ μ, x μ = (n μ : ℝ) * a}
  add_mem' := by rintro x y ⟨n, hn⟩ ⟨n', hn'⟩; exact ⟨n + n', fun μ => by simp [hn, hn', add_mul]⟩
  zero_mem' := ⟨0, fun μ => by simp⟩
  neg_mem' := by rintro x ⟨n, hn⟩; exact ⟨-n, fun μ => by simp [hn]⟩
theorem torusProj_eq_iff_sub_mem (S : ℝ) (x y : AmbientSpace) : TorusMetric.torusProj S x = TorusMetric.torusProj S y ↔ x - y ∈ latticeSubgroup S := TorusMetric.torusProj_eq_iff_periods S x y
abbrev LatticePoint (a : ℝ) : Type := ↥(latticeSubgroup a)
def axisStep (a : ℝ) (μ : Fin 4) : LatticePoint a := ⟨Pi.single μ a, Pi.single μ 1, fun ν => by simp [Pi.single_apply, Int.cast_ite, ite_mul]⟩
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
theorem latticePointHom_surjective (a : ℝ) : Function.Surjective (latticePointHom a) := by rintro ⟨x, m, hm⟩; exact ⟨m, Subtype.ext (funext fun μ => (hm μ).symm)⟩
instance latticePoint_countable : Countable (LatticePoint a) := (latticePointHom_surjective a).countable
instance gaugeLink_countable : Countable (Link a) := Function.Injective.countable (f := fun b : Link a => (b.initial, b.terminal)) fun _ _ h => Link.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem axisStep_apply (i ν : Fin 4) : ((axisStep a i : LatticePoint a) : AmbientSpace) ν = if ν = i then a else 0 := by simp [axisStep, Pi.single_apply]
theorem eq_of_axisStep_multiple (ha : a ≠ 0) {ν μ : Fin 4} {t n : ℤ} (hn : n ≠ 0) (e : t • axisStep a ν = n • axisStep a μ) : ν = μ ∧ t = n := by
  have hμ : (if μ = ν then (t : ℝ) * a else 0) = (n : ℝ) * a := by simpa [axisStep, Pi.single_apply, zsmul_eq_mul, mul_ite] using congrFun (congrArg Subtype.val e) μ
  split at hμ; · { exact ⟨‹μ = ν›.symm, by exact_mod_cast mul_right_cancel₀ ha hμ⟩ }; · { exact ((mul_ne_zero (by exact_mod_cast hn) ha : (n : ℝ) * a ≠ 0) hμ.symm).elim }
theorem axisStep_injective_of_ne_zero (ha : a ≠ 0) : Function.Injective (axisStep a) := fun μ ν e => (eq_of_axisStep_multiple ha (ν := μ) (μ := ν) (t := 1) (n := 1) one_ne_zero (by simpa using e)).1
theorem axisStep_ne_neg_of_ne_zero (ha : a ≠ 0) (μ ν : Fin 4) : axisStep a μ ≠ -axisStep a ν := fun e => by have h := (eq_of_axisStep_multiple ha (ν := μ) (μ := ν) (t := 1) (n := -1) (by decide) (by simpa using e)).2; norm_num at h
namespace Link
def IsPositivelyOriented (b : Link a) : Prop := ∃ μ : Fin 4, b.terminal - b.initial = axisStep a μ
def opposite (b : Link a) : Link a where
  initial := b.terminal
  terminal := b.initial
  isAdjacent := by rw [← neg_sub b.terminal b.initial]; simpa only [neg_eq_iff_eq_neg, neg_neg, or_comm] using b.isAdjacent
def forwardFrom (x : LatticePoint a) (μ : Fin 4) : Link a := ⟨x, x + axisStep a μ, μ, Or.inl (add_sub_cancel_left _ _)⟩
theorem opposite_positive_of_not {b : Link a} (h : ¬b.IsPositivelyOriented) : b.opposite.IsPositivelyOriented := by obtain ⟨μ, h₁ | h₁⟩ := b.isAdjacent; · { exact absurd ⟨μ, h₁⟩ h }; · { exact ⟨μ, (neg_sub b.terminal b.initial).symm.trans (neg_eq_iff_eq_neg.mpr h₁)⟩ }
theorem opposite_not_positive_of_ne_zero (ha : a ≠ 0) {e : Link a} (h : e.IsPositivelyOriented) : ¬ e.opposite.IsPositivelyOriented := by obtain ⟨μ, hμ⟩ := h; rintro ⟨ν, hν⟩; exact axisStep_ne_neg_of_ne_zero ha μ ν (hμ.symm.trans ((neg_sub _ _).symm.trans (congrArg Neg.neg hν)))
end Link
@[ext]
structure ElementaryPlaquette (a : ℝ) where
  corner : LatticePoint a
  lowAxis : Fin 4
  highAxis : Fin 4
  lowAxis_lt_highAxis : lowAxis < highAxis
namespace ElementaryPlaquette
def center (p : ElementaryPlaquette a) : AmbientSpace := (p.corner : AmbientSpace) + Pi.single p.lowAxis (a / 2) + Pi.single p.highAxis (a / 2)
def edges (p : ElementaryPlaquette a) : List (Link a) := [Link.forwardFrom p.corner p.lowAxis, Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis, Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis, Link.forwardFrom p.corner p.highAxis]
end ElementaryPlaquette  end YangMills.Construction.InfiniteLattice  variable [YangMills.GaugeGroups.GaugeGroup]  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
/-- Reversal of a physical link acts on its value by inversion. -/ def GaugeField (a : ℝ) : Type := {U : Link a → YangMills.GaugeGroups.GaugeGroup.G // ∀ b, U b.opposite = (U b)⁻¹}
theorem isClosed_gaugeFieldValues (a : ℝ) : IsClosed {U : Link a → YangMills.GaugeGroups.GaugeGroup.G | ∀ b, U b.opposite = (U b)⁻¹} := by simp only [Set.ofPred_forall]; exact isClosed_iInter fun b => isClosed_eq (continuous_apply _) (continuous_apply b).inv
instance : CoeFun (GaugeField a) fun _ => Link a → YangMills.GaugeGroups.GaugeGroup.G := ⟨Subtype.val⟩
instance : TopologicalSpace (GaugeField a) := inferInstanceAs (TopologicalSpace {U : Link a → YangMills.GaugeGroups.GaugeGroup.G // ∀ b, U b.opposite = (U b)⁻¹})
instance GaugeField.compactSpace : CompactSpace (GaugeField a) := isCompact_iff_compactSpace.mp (isClosed_gaugeFieldValues a).isCompact
instance GaugeField.secondCountable : SecondCountableTopology (GaugeField a) := TopologicalSpace.Subtype.secondCountableTopology {U : Link a → YangMills.GaugeGroups.GaugeGroup.G | ∀ b, U b.opposite = (U b)⁻¹}
instance GaugeField.t2Space : T2Space (GaugeField a) := inferInstanceAs (T2Space {U : Link a → YangMills.GaugeGroups.GaugeGroup.G // ∀ b, U b.opposite = (U b)⁻¹})
instance GaugeField.metrizableSpace : TopologicalSpace.MetrizableSpace (GaugeField a) := by infer_instance
instance : MeasurableSpace (GaugeField a) := borel (GaugeField a)
instance : BorelSpace (GaugeField a) := ⟨rfl⟩
theorem GaugeField.measure_ext {μ ν : Measure (GaugeField a)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ f : GaugeField a → ℂ, Continuous f → (∫ U, f U ∂μ) = ∫ U, f U ∂ν) : μ = ν := by
  have happrox : HasOuterApproxClosed (GaugeField a) := by let _ := TopologicalSpace.metrizableSpaceMetric (GaugeField a); infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => Complex.ofReal_injective ?_; rw [← integral_complex_ofReal, ← integral_complex_ofReal]; exact h _ (Complex.continuous_ofReal.comp f.continuous)
@[reducible] def linkSigma (ℬ : Set (Link a)) : MeasurableSpace (GaugeField a) := ⨆ b ∈ ℬ, MeasurableSpace.comap (fun U : GaugeField a => U b) inferInstance
def linksWithin (S : Set AmbientSpace) : Set (Link a) := {b | (b.initial : AmbientSpace) ∈ S ∧ (b.terminal : AmbientSpace) ∈ S}
@[reducible] def regionSigma (S : Set AmbientSpace) : MeasurableSpace (GaugeField a) := linkSigma (linksWithin S)
def IsBoundedObservable (A : GaugeField a → ℂ) : Prop := Measurable A ∧ ∃ C : ℝ, ∀ U, ‖A U‖ ≤ C
theorem IsBoundedObservable.memLp {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (p : ℝ≥0∞) (μ : Measure (GaugeField a)) [IsFiniteMeasure μ] : MemLp F p μ :=
  match hF with | ⟨hm, C, hC⟩ => MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
theorem IsBoundedObservable.integrable {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (μ : Measure (GaugeField a)) [IsFiniteMeasure μ] : Integrable F μ := memLp_one_iff_integrable.mp (hF.memLp 1 μ)
theorem IsBoundedObservable.of_continuous {F : GaugeField a → ℂ} (hF : Continuous F) : IsBoundedObservable F := by obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn; exact ⟨hF.measurable, C, fun U => hC U (mem_univ U)⟩
def observableSupNorm (A : GaugeField a → ℂ) : ℝ := ⨆ U, ‖A U‖
theorem IsBoundedObservable.norm_le_observableSupNorm {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (U : GaugeField a) : ‖F U‖ ≤ observableSupNorm F := by obtain ⟨_, C, hC⟩ := hF; exact le_ciSup (f := fun U => ‖F U‖) ⟨C, by rintro _ ⟨U, rfl⟩; exact hC U⟩ U
def IsRegionMeasurable (S : Set AmbientSpace) (A : GaugeField a → ℂ) : Prop := Measurable[regionSigma S] A
def IsLocalObservable (A : GaugeField a → ℂ) : Prop := ∃ S : Set AmbientSpace, Bornology.IsBounded S ∧ IsRegionMeasurable S A
def IsBoundedBorelCompactlySupported {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : AmbientSpace → E) : Prop := Measurable f ∧ (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧ HasCompactSupport f
section
omit [YangMills.GaugeGroups.GaugeGroup]
structure LatticeSymmetry (a : ℝ) where
  toFun : AmbientSpace → AmbientSpace
  preservesDist : ∀ x y, TorusMetric.euclidNormVec (toFun x - toFun y) = TorusMetric.euclidNormVec (x - y)
  image_eq : toFun '' (latticeSubgroup a : Set AmbientSpace) = latticeSubgroup a
theorem int_vec_unit_of_sum_sq_eq_one (n : Fin 4 → ℤ) (h : ∑ ν, n ν ^ 2 = 1) : ∃ μ, n = Pi.single μ 1 ∨ n = -Pi.single μ 1 := by
  obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero); have hsplit := Finset.add_sum_erase Finset.univ (fun ν => n ν ^ 2) (Finset.mem_univ μ); have hrest : 0 ≤ ∑ ν ∈ Finset.univ.erase μ, n ν ^ 2 := Finset.sum_nonneg fun ν _ => sq_nonneg _; have := sq_nonneg (n μ); have hone : n μ ^ 2 = 1 := (by omega); have hzero : ∑ ν ∈ Finset.univ.erase μ, n ν ^ 2 = 0 := by omega
  have he : n = Pi.single μ (n μ) := funext fun ν => by
    open Classical in refine if hν : ν = μ then (by simp [hν]) else ?_
    rw [Pi.single_eq_of_ne hν]; exact (Finset.sum_sq_eq_zero_iff _ n).mp hzero ν (Finset.mem_erase.mpr ⟨hν, Finset.mem_univ ν⟩)
  exact ⟨μ, (by rcases sq_eq_one_iff.mp hone with e | e <;> rw [he, e] <;> simp [Pi.single_neg])⟩
theorem euclidNormVec_single (μ : Fin 4) (t : ℝ) : TorusMetric.euclidNormVec (Pi.single μ t : AmbientSpace) = |t| := by simp [TorusMetric.euclidNormVec, Pi.single_apply, ite_pow, Real.sqrt_sq_eq_abs]
/-- The closed ball of one spacing on the lattice consists of the origin and the signed coordinate steps. -/ theorem zero_or_axisStep_of_euclidNormVec_le (x : LatticePoint a) (h : TorusMetric.euclidNormVec x ≤ |a|) : x = 0 ∨ ∃ μ : Fin 4, x = axisStep a μ ∨ x = -axisStep a μ := by
  obtain ⟨n, hn⟩ := x.2; by_cases ha : a = 0
  · exact Or.inl (Subtype.ext (funext fun ν => by simp [hn, ha]))
  have hbound := (Real.sqrt_le_iff.mp h).2; rw [sq_abs] at hbound; simp only [hn, mul_pow, ← Finset.sum_mul] at hbound; have hsum : ∑ ν, n ν ^ 2 ≤ 1 := (by exact_mod_cast (show ∑ ν, (n ν : ℝ) ^ 2 ≤ 1 from le_of_mul_le_mul_right (hbound.trans_eq (one_mul _).symm) (sq_pos_of_ne_zero ha))); have hnn : 0 ≤ ∑ ν, n ν ^ 2 := Finset.sum_nonneg fun ν _ => sq_nonneg _; rcases (by omega : ∑ ν, n ν ^ 2 = 0 ∨ ∑ ν, n ν ^ 2 = 1) with hz | hu
  · exact Or.inl (Subtype.ext (funext fun ν => by simp [hn, (Finset.sum_sq_eq_zero_iff _ n).mp hz ν (Finset.mem_univ ν)]))
  obtain ⟨μ, hμ⟩ := int_vec_unit_of_sum_sq_eq_one n hu
  refine Or.inr ⟨μ, hμ.imp (fun e => Subtype.ext (funext fun ν => ?_)) (fun e => Subtype.ext (funext fun ν => ?_))⟩ <;>
    by_cases hν : ν = μ <;> simp [hn, e, axisStep, hν]
theorem isAdjacent_of_euclidNormVec (x y : LatticePoint a) (h : TorusMetric.euclidNormVec ((y : AmbientSpace) - x) = |a|) : ∃ μ : Fin 4, y - x = axisStep a μ ∨ y - x = -axisStep a μ := by rcases zero_or_axisStep_of_euclidNormVec_le (y - x) h.le with hz | hs; · { change TorusMetric.euclidNormVec (↑(y - x) : AmbientSpace) = |a| at h; rw [hz] at h; have ha : a = 0 := (by simpa [TorusMetric.euclidNormVec, eq_comm] using h); exact ⟨0, Or.inl (by rw [hz]; exact Subtype.ext (by simp [axisStep, ha]))⟩ }; · { exact hs }
theorem Link.euclidNormVec_terminal_sub_initial (b : Link a) : TorusMetric.euclidNormVec ((b.terminal : AmbientSpace) - b.initial) = |a| := by change TorusMetric.euclidNormVec (↑(b.terminal - b.initial) : AmbientSpace) = _; obtain ⟨μ, h | h⟩ := b.isAdjacent <;> rw [h]; · { exact euclidNormVec_single μ a }; · { simpa only [Pi.single_neg, abs_neg] using! euclidNormVec_single μ (-a) }
end  namespace LatticeSymmetry  variable (s : LatticeSymmetry a)
def pointMap (x : LatticePoint a) : LatticePoint a := ⟨s.toFun x, s.image_eq.subset ⟨x, x.2, rfl⟩⟩
def linkMap (b : Link a) : Link a where
  initial := s.pointMap b.initial
  terminal := s.pointMap b.terminal
  isAdjacent := by apply isAdjacent_of_euclidNormVec; exact show TorusMetric.euclidNormVec (s.toFun b.terminal - s.toFun b.initial) = |a| by rw [s.preservesDist, b.euclidNormVec_terminal_sub_initial]
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem exists_signed_step (i : Fin 4) : ∃ j, s.toFun (Pi.single i a) - s.toFun 0 = Pi.single j a ∨ s.toFun (Pi.single i a) - s.toFun 0 = -Pi.single j a := by obtain ⟨j, h⟩ := (s.linkMap (Link.forwardFrom 0 i)).isAdjacent; rw [← zero_add (Pi.single i a : AmbientSpace)]; exact ⟨j, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
def pullbackField (U : GaugeField a) : GaugeField a := ⟨fun b => U (s.linkMap b), fun b => U.2 (s.linkMap b)⟩
def actOn {E : Type*} (A : GaugeField a → E) : GaugeField a → E := fun U => A (s.pullbackField U)
theorem actOn_indicator_eq_iff (I : Set (GaugeField a)) : s.actOn (I.indicator (1 : GaugeField a → ℂ)) = I.indicator 1 ↔ s.pullbackField ⁻¹' I = I := by change (s.pullbackField ⁻¹' I).indicator (1 : GaugeField a → ℂ) = I.indicator 1 ↔ _; exact ⟨Set.indicator_one_inj ℂ, fun h => congrArg (fun S => Set.indicator S (1 : GaugeField a → ℂ)) h⟩
end LatticeSymmetry
theorem GaugeField.continuous_link (b : Link a) : Continuous fun U : GaugeField a => U b := (continuous_apply b).comp (continuous_subtype_val (p := fun U : Link a → YangMills.GaugeGroups.GaugeGroup.G => ∀ b, U b.opposite = (U b)⁻¹))
theorem GaugeField.continuous_of_links {X : Type*} [TopologicalSpace X] {U : X → GaugeField a} (h : ∀ b, Continuous fun x => U x b) : Continuous U := Continuous.subtype_mk (p := fun F : Link a → YangMills.GaugeGroups.GaugeGroup.G => ∀ b, F b.opposite = (F b)⁻¹) (f := fun x => (U x).1) (continuous_pi h) fun x => (U x).2
theorem LatticeSymmetry.continuous_pullbackField (s : LatticeSymmetry a) : Continuous s.pullbackField := GaugeField.continuous_of_links fun b => GaugeField.continuous_link (s.linkMap b)
theorem IsBoundedObservable.comp_measurable {c : ℝ} {A : GaugeField a → ℂ} (hA : IsBoundedObservable A) {f : GaugeField c → GaugeField a} (hf : Measurable f) : IsBoundedObservable (A ∘ f) :=
  match hA with | ⟨hm, C, hC⟩ => ⟨hm.comp hf, C, fun U => hC _⟩
theorem IsBoundedObservable.actOn {A : GaugeField a → ℂ} (hA : IsBoundedObservable A) (s : LatticeSymmetry a) : IsBoundedObservable (s.actOn A) := hA.comp_measurable s.continuous_pullbackField.measurable
theorem LatticeSymmetry.measurable_pullbackField_image (r : LatticeSymmetry a) (S : Set AmbientSpace) : @Measurable _ _ (regionSigma (r.toFun '' S)) (regionSigma S) r.pullbackField := by rw [measurable_iff_le_map]; refine iSup₂_le fun b hb => ?_; rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp, ← MeasurableSpace.comap_le_iff_le_map]; exact le_iSup₂_of_le (r.linkMap b) ⟨⟨_, hb.1, rfl⟩, ⟨_, hb.2, rfl⟩⟩ le_rfl
section
omit [YangMills.GaugeGroups.GaugeGroup]
theorem LatticeSymmetry.isBounded_image (r : LatticeSymmetry a) (hr : Continuous r.toFun) {S : Set AmbientSpace} (hS : Bornology.IsBounded S) : Bornology.IsBounded (r.toFun '' S) := (hS.isCompact_closure.image hr).isBounded.subset (Set.image_mono subset_closure)
def shift (v : LatticePoint a) : LatticeSymmetry a :=
  ⟨(fun x => x + v), (fun _ _ => by simp), Set.Subset.antisymm
    (by rintro _ ⟨y,hy,rfl⟩; exact add_mem hy v.2) (@fun x hx => ⟨x - v, sub_mem hx v.2, by simp⟩)⟩
def LatticeSymmetry.comp (r r' : LatticeSymmetry a) : LatticeSymmetry a := ⟨r.toFun ∘ r'.toFun, (fun x y => (r.preservesDist _ _).trans (r'.preservesDist x y)), by rw [image_comp, r'.image_eq, r.image_eq]⟩
theorem shift_comp_shift (v w : LatticePoint a) : (shift v).comp (shift w) = shift (v + w) := by rw [LatticeSymmetry.comp, shift, shift, shift, LatticeSymmetry.mk.injEq]; funext x; simp only [Function.comp_apply, AddSubgroup.coe_add]; abel
end
theorem shift_pullbackField_add (v w : LatticePoint a) (U : GaugeField a) : (shift (v + w)).pullbackField U = (shift w).pullbackField ((shift v).pullbackField U) := by rw [← shift_comp_shift]; rfl
theorem shift_zero_pullbackField (U : GaugeField a) : (shift (0 : LatticePoint a)).pullbackField U = U := by
  refine Subtype.ext (funext fun b => congrArg U.1 ?_)
  apply Link.ext <;> refine Subtype.ext ?_ <;>
    simp [LatticeSymmetry.linkMap, LatticeSymmetry.pointMap, shift]
theorem shift_actOn_add {E : Type*} (v w : LatticePoint a) (A : GaugeField a → E) : (shift (v + w)).actOn A = (shift v).actOn ((shift w).actOn A) := funext fun U => congrArg A (shift_pullbackField_add v w U)
theorem shift_actOn_zero {E : Type*} (A : GaugeField a → E) : (shift (0 : LatticePoint a)).actOn A = A := funext fun U => congrArg A (shift_zero_pullbackField U)
def IsSymmetricUnder (ν : Measure (GaugeField a)) (s : LatticeSymmetry a) : Prop := ∀ A : GaugeField a → ℂ, IsBoundedObservable A → ∫ U, s.actOn A U ∂ν = ∫ U, A U ∂ν
theorem IsSymmetricUnder.measurePreserving {ν : Measure (GaugeField a)} [IsFiniteMeasure ν] {s : LatticeSymmetry a} (h : IsSymmetricUnder ν s) : MeasurePreserving s.pullbackField ν ν := by have hm := s.continuous_pullbackField.measurable; refine ⟨hm, GaugeField.measure_ext fun f hf => ?_⟩; exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).trans (h f (IsBoundedObservable.of_continuous hf))
def IsShiftInvariant (ν : Measure (GaugeField a)) : Prop := ∀ v : LatticePoint a, IsSymmetricUnder ν (shift v)
def IsShiftInvariantSet (I : Set (GaugeField a)) : Prop := MeasurableSet I ∧ ∀ v : LatticePoint a, (shift v).actOn (I.indicator (1 : GaugeField a → ℂ)) = I.indicator 1
@[reducible] def shiftInvariantSigma (a : ℝ) : MeasurableSpace (GaugeField a) where
  MeasurableSet' := IsShiftInvariantSet
  measurableSet_empty := ⟨MeasurableSet.empty, fun v => ((shift v).actOn_indicator_eq_iff ∅).mpr rfl⟩
  measurableSet_compl I h := ⟨h.1.compl, fun v => ((shift v).actOn_indicator_eq_iff Iᶜ).mpr (by rw [preimage_compl, ((shift v).actOn_indicator_eq_iff I).mp (h.2 v)])⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun v => ((shift v).actOn_indicator_eq_iff (⋃ i, f i)).mpr (by
      rw [preimage_iUnion]
      exact iUnion_congr fun i => ((shift v).actOn_indicator_eq_iff (f i)).mp ((h i).2 v))⟩
def IsPeriodicMeasure (ν : Measure (GaugeField a)) : Prop := ∃ H : AddSubgroup (LatticePoint a), H.FiniteIndex ∧ ∀ v ∈ H, IsSymmetricUnder ν (shift v)
section
omit [YangMills.GaugeGroups.GaugeGroup]
def hyperplaneReflect (n : AmbientSpace) (c : ℝ) (x : AmbientSpace) : AmbientSpace := x - (2 * (n ⬝ᵥ x - c) / (n ⬝ᵥ n)) • n
theorem dotProduct_hyperplaneReflect_sub {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x : AmbientSpace) : n ⬝ᵥ hyperplaneReflect n c x - c = -(n ⬝ᵥ x - c) := by simp only [hyperplaneReflect, dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
theorem hyperplaneReflect_hyperplaneReflect {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x : AmbientSpace) : hyperplaneReflect n c (hyperplaneReflect n c x) = x := by rw [hyperplaneReflect, dotProduct_hyperplaneReflect_sub hn, mul_neg, neg_div, neg_smul, sub_neg_eq_add, hyperplaneReflect, sub_add_cancel]
theorem euclidNormVec_hyperplaneReflect_sub {n : AmbientSpace} (hn : n ⬝ᵥ n ≠ 0) (c : ℝ) (x y : AmbientSpace) : TorusMetric.euclidNormVec (hyperplaneReflect n c x - hyperplaneReflect n c y) = TorusMetric.euclidNormVec (x - y) := by have h (v : AmbientSpace) : TorusMetric.euclidNormVec v = Real.sqrt (v ⬝ᵥ v) := (by simp [TorusMetric.euclidNormVec, dotProduct, sq]); rw [h, h, hyperplaneReflect, hyperplaneReflect, sub_sub_sub_comm, ← sub_smul, ← sub_div, ← mul_sub, sub_sub_sub_cancel_right, ← dotProduct_sub]; generalize x - y = d; congr 1; rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm d n]; simp only [smul_eq_mul]; field_simp; ring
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
theorem realNormal_of_axial (μ : Fin 4) : (axial μ).realNormal = Pi.single μ 1 := funext fun _ => by simp [realNormal, intNormal, Pi.single_apply, Int.cast_ite]
theorem realNormal_of_diagonal (μ ν : Fin 4) (lt : μ < ν) (s : ℤˣ) : (diagonal μ ν lt s).realNormal = Pi.single μ 1 + ((s : ℤ) : ℝ) • (Pi.single ν 1 : AmbientSpace) := funext fun _ => by simp [realNormal, intNormal, Pi.single_apply, zsmul_eq_mul, Int.cast_ite]
theorem realNormal_dot_axial (μ : Fin 4) : (axial μ).realNormal ⬝ᵥ (axial μ).realNormal = 1 := by rw [realNormal_of_axial, single_one_dotProduct, Pi.single_eq_same]
theorem realNormal_dot_diagonal (μ ν : Fin 4) (lt : μ < ν) (s : ℤˣ) : (diagonal μ ν lt s).realNormal ⬝ᵥ (diagonal μ ν lt s).realNormal = 2 := by
  rw [realNormal_of_diagonal, add_dotProduct, dotProduct_add, dotProduct_add]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    norm_num [single_dotProduct, neg_dotProduct, dotProduct_neg, Pi.single_eq_of_ne lt.ne, Pi.single_eq_of_ne lt.ne']
theorem realNormal_dot_ne_zero (F : ReflectionClass) : F.realNormal ⬝ᵥ F.realNormal ≠ 0 := by cases F <;> norm_num [realNormal_dot_axial, realNormal_dot_diagonal]
end ReflectionClass
structure LatticeMirror (a : ℝ) where
  cls : ReflectionClass
  level : ℝ
  level_mem : cls.IsAdmissibleLevel a level
namespace LatticeMirror
theorem reflect_mem (P : LatticeMirror a) {x : AmbientSpace} (hx : x ∈ latticeSubgroup a) : hyperplaneReflect P.cls.realNormal P.level x ∈ latticeSubgroup a := by
  obtain ⟨p, hp⟩ := hx; have hdot : P.cls.realNormal ⬝ᵥ x = ((∑ κ, P.cls.intNormal κ * p κ : ℤ) : ℝ) * a := by simp [dotProduct, ReflectionClass.realNormal, hp, Finset.sum_mul, mul_assoc]
  set I : ℤ := ∑ κ, P.cls.intNormal κ * p κ with hI; obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * (P.cls.realNormal ⬝ᵥ x - P.level) / (P.cls.realNormal ⬝ᵥ P.cls.realNormal) = (t : ℝ) * a := by
    obtain ⟨F, c, hc⟩ := P
    cases F <;> obtain ⟨q, rfl⟩ := hc
    · refine ⟨2 * I - q, ?_⟩; rw [ReflectionClass.realNormal_dot_axial, hdot]
      push_cast; ring
    · refine ⟨I - q, ?_⟩; rw [ReflectionClass.realNormal_dot_diagonal, hdot]
      push_cast; ring
  refine ⟨p - t • P.cls.intNormal, fun μ => ?_⟩; simp only [hyperplaneReflect, ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp, ReflectionClass.realNormal]
  push_cast; ring
def symmetry (P : LatticeMirror a) : LatticeSymmetry a := ⟨hyperplaneReflect P.cls.realNormal P.level, euclidNormVec_hyperplaneReflect_sub P.cls.realNormal_dot_ne_zero P.level, Set.Subset.antisymm (by rintro _ ⟨y,hy,rfl⟩; exact P.reflect_mem hy) (@fun x hx => ⟨_, P.reflect_mem hx, hyperplaneReflect_hyperplaneReflect P.cls.realNormal_dot_ne_zero P.level x⟩)⟩
def IsHalfSpace (P : LatticeMirror a) (H : Set AmbientSpace) : Prop := H = {x | P.level ≤ P.cls.realNormal ⬝ᵥ x} ∨ H = {x | P.cls.realNormal ⬝ᵥ x ≤ P.level}
end LatticeMirror  end  end YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice
abbrev UnitLatticeSymmetry : Type := LatticeSymmetry 1
variable {a : ℝ}
def LatticeSymmetry.setImage (r : LatticeSymmetry a) (D : Set AmbientSpace) : Set AmbientSpace := r.toFun '' D
instance instMulLatticeSymmetry : Mul (LatticeSymmetry a) := ⟨LatticeSymmetry.comp⟩
def boundedRegionObservables (a : ℝ) (S : Set AmbientSpace) : Set (GaugeField a → ℂ) := {F | IsBoundedObservable F ∧ IsRegionMeasurable S F}
def localRegionObservables (a : ℝ) (S : Set AmbientSpace) : Set (GaugeField a → ℂ) := ⋃ Q ∈ {Q : Set AmbientSpace | Bornology.IsBounded Q}, boundedRegionObservables a (S ∩ Q)
abbrev FieldSpace (a : ℝ) : Type := GaugeField a
def regionObservables (a : ℝ) (S : Set AmbientSpace) : Set (FieldSpace a → ℂ) := {A | IsBoundedObservable A ∧ IsRegionMeasurable S A}
abbrev timeAxis : Fin 4 := 3
def halfSpacingTimes (a : ℝ) : Set ℝ := {t | ∃ m : ℤ, t = (m : ℝ) * (a / 2)}
variable {a : ℝ}
def equalTimeMirror (t : halfSpacingTimes a) : LatticeMirror a where
  cls := .axial timeAxis
  level := t
  level_mem := t.2
def timeReflect (t : halfSpacingTimes a) : LatticeSymmetry a := (equalTimeMirror t).symmetry
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem timeReflect_apply (t : halfSpacingTimes a) (x : AmbientSpace) : (timeReflect t).toFun x = x - (2 * (x timeAxis - t)) • (Pi.single timeAxis 1 : AmbientSpace) := show hyperplaneReflect (ReflectionClass.axial timeAxis).realNormal t x = _ by rw [hyperplaneReflect, ReflectionClass.realNormal_dot_axial, ReflectionClass.realNormal_of_axial]; simp
end YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice
theorem regionSigma_mono {a : ℝ} {S T : Set AmbientSpace} (h : S ⊆ T) : (regionSigma S : MeasurableSpace (GaugeField a)) ≤ regionSigma T := biSup_mono fun _ he => ⟨h he.1, h he.2⟩
theorem IsBoundedObservable.add {a : ℝ} {f g : GaugeField a → ℂ} (hf : IsBoundedObservable f) (hg : IsBoundedObservable g) : IsBoundedObservable (f + g) := by obtain ⟨⟨mf, C, hC⟩, ⟨mg, D, hD⟩⟩ := hf, hg; exact ⟨mf.add mg, C + D, fun U => (norm_add_le _ _).trans (add_le_add (hC U) (hD U))⟩
theorem IsBoundedObservable.mul {a : ℝ} {f g : GaugeField a → ℂ} (hf : IsBoundedObservable f) (hg : IsBoundedObservable g) : IsBoundedObservable (f * g) := by obtain ⟨⟨mf, C, hC⟩, ⟨mg, D, hD⟩⟩ := hf, hg; exact ⟨mf.mul mg, C * D, fun U => by rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hC U) (hD U) (norm_nonneg _) ((norm_nonneg _).trans (hC U))⟩
theorem IsBoundedObservable.conj {a : ℝ} {f : GaugeField a → ℂ} (hf : IsBoundedObservable f) : IsBoundedObservable (fun U => (starRingEnd ℂ) (f U)) := by obtain ⟨mf, C, hC⟩ := hf; exact ⟨Complex.continuous_conj.measurable.comp mf, C, fun U => by simpa using hC U⟩
theorem IsBoundedObservable.const_smul {a : ℝ} {f : GaugeField a → ℂ} (hf : IsBoundedObservable f) (c : ℂ) : IsBoundedObservable (c • f) := by obtain ⟨mf, C, hC⟩ := hf; exact ⟨mf.const_smul c, ‖c‖ * C, fun U => by rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC U) (norm_nonneg c)⟩
end YangMills.Construction.InfiniteLattice  end  section  open Set  open scoped Pointwise  open MeasureTheory  open scoped Matrix  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
def signedUnitVectors : Set AmbientSpace := {x | ∃ μ : Fin 4, x = Pi.single μ 1 ∨ x = -Pi.single μ 1}
def hyperoctahedralLinearGroup : Subgroup (AmbientSpace ≃ₗ[ℝ] AmbientSpace) where
  carrier := {w | w '' signedUnitVectors = signedUnitVectors}
  mul_mem' := by intro w w' hw hw'; exact show (fun x => w (w' x)) '' signedUnitVectors = signedUnitVectors by rw [← image_image (fun x => w x) (fun x => w' x), hw', hw]
  one_mem' := show (fun x => x) '' signedUnitVectors = signedUnitVectors by simp
  inv_mem' := fun {w} hw => (w.toEquiv.image_symm_eq_preimage signedUnitVectors).trans ((w.toEquiv.preimage_eq_iff_eq_image _ _).mpr (Eq.symm hw))
theorem LatticeSymmetryGroup.signedUnitVectors_finite : signedUnitVectors.Finite := by refine (Set.finite_range fun p : Fin 4 × Bool => (if p.2 then Pi.single p.1 1 else -Pi.single p.1 1 : AmbientSpace)).subset ?_; rintro x ⟨μ, rfl | rfl⟩; · { exact ⟨(μ, true), by simp⟩ }; · { exact ⟨(μ, false), by simp⟩ }
theorem signed_axes (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace) (hw : w ∈ hyperoctahedralLinearGroup) : ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ ∀ i, w (Pi.single i 1) = Pi.single (σ i) 1 ∨ w (Pi.single i 1) = -Pi.single (σ i) 1 := by
  have hm (i : Fin 4) : w (Pi.single i 1) ∈ signedUnitVectors := (show w '' signedUnitVectors = signedUnitVectors from hw) ▸ mem_image_of_mem w ⟨i, Or.inl rfl⟩; choose σ hσ using hm
  suffices hi : Function.Injective σ from ⟨σ, hi, hσ⟩
  intro i j hij; have h := hσ i; rw [hij] at h; have hij' : w (Pi.single i 1) = w (Pi.single j 1) ∨ w (Pi.single i 1) = w (-Pi.single j 1) := by rw [map_neg]; rcases h with h | h <;> rcases hσ j with e | e <;> simp [h, e]
  by_contra hne; rcases hij' with h' | h' <;> simpa [Pi.single_eq_of_ne hne] using congrFun (w.injective h') i
def latticeMotion (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace) (v : LatticePoint a) (x : AmbientSpace) : AmbientSpace := w x + v
def affineHyperoctahedralMaps (a : ℝ) : Set (AmbientSpace → AmbientSpace) := {f | ∃ w ∈ hyperoctahedralLinearGroup, ∃ v : LatticePoint a, f = latticeMotion w v}
def scaledCube (a : ℝ) (q : ℕ) : Set AmbientSpace := a • Set.pi univ fun _ => Icc (-(q : ℝ)) q
theorem mem_centeredCube (ha : 0 < a) (q : ℕ) (x : AmbientSpace) : x ∈ scaledCube a q ↔ ∀ μ, -((q : ℝ) * a) ≤ x μ ∧ x μ ≤ (q : ℝ) * a := by rw [scaledCube, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', Set.mem_univ_pi]; simp only [mem_Icc, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀' ha, inv_mul_le_iff₀' ha, neg_mul]
theorem norm_sum_le_card_bound {ι E : Type*} [NormedAddCommGroup E] {M : ℝ} (f : ι → E) (s : Finset ι) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ (s.card:ℝ)*M := by simpa using (norm_sum_le _ f).trans (Finset.sum_le_card_nsmul s (fun i => ‖f i‖) M h)
end YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice
abbrev refinedSpacing (L K : ℕ) : ℝ := PeriodicLattice.meshSize L (K : ℤ)
variable {a : ℝ}
def LatticeSymmetry.imageSet (r : LatticeSymmetry a) (S : Set AmbientSpace) : Set AmbientSpace := r.toFun '' S
end YangMills.Construction.InfiniteLattice  end  end  section  variable [YangMills.GaugeGroups.GaugeGroup]  section  open MeasureTheory  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
def LatticeSymmetry.IsInverse (t r : LatticeSymmetry a) : Prop := Function.LeftInverse t.toFun r.toFun ∧ Function.RightInverse t.toFun r.toFun
def SymmetricUnderCompAndMultiples (a : ℝ) : Prop := ∀ μ : Measure (GaugeField a), IsProbabilityMeasure μ → (∀ g h : LatticeSymmetry a, IsSymmetricUnder μ g → IsSymmetricUnder μ h → IsSymmetricUnder μ (g.comp h)) ∧ ∀ v : LatticePoint a, IsSymmetricUnder μ (shift v) → ∀ k : ℤ, IsSymmetricUnder μ (shift (k • v))
structure SymmetryActionAt (a : ℝ) : Prop where
  bounded : ∀ (g : LatticeSymmetry a) (F : GaugeField a → ℂ), IsBoundedObservable F → IsBoundedObservable (g.actOn F)
  norm : ∀ (g : LatticeSymmetry a) (F : GaugeField a → ℂ), observableSupNorm (g.actOn F) = observableSupNorm F
  mono : ∀ {S T : Set AmbientSpace}, S ⊆ T → localRegionObservables a S ⊆ localRegionObservables a T
  transport : ∀ (g : LatticeSymmetry a) {S : Set AmbientSpace} {F : GaugeField a → ℂ}, F ∈ localRegionObservables a S → g.actOn F ∈ localRegionObservables a (g.setImage S)
  symmetries : SymmetricUnderCompAndMultiples a
def SymmetryActionOnObservables : Prop := ∀ a : LatticeConventions.Spacing, SymmetryActionAt (a : ℝ)
end YangMills.Construction.InfiniteLattice  end  noncomputable section  open MeasureTheory Set Filter  open scoped Topology BoundedContinuousFunction ENNReal ComplexConjugate  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
def positiveLinkSet (a : ℝ) : Set (Link a) := {b | ∃ (x : LatticePoint a) (κ : Fin 4), b = Link.forwardFrom x κ}
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem mem_positiveLinks_iff {b : Link a} : b ∈ positiveLinkSet a ↔ b.IsPositivelyOriented := by refine ⟨by rintro ⟨x, κ, rfl⟩; exact ⟨κ, by simp [Link.forwardFrom]⟩, fun ⟨κ, h⟩ => ?_⟩; · exact ⟨b.initial, κ, Link.ext rfl (eq_add_of_sub_eq' h)⟩
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem mem_positiveLinks_or_opposite_mem (b : Link a) : b ∈ positiveLinkSet a ∨ b.opposite ∈ positiveLinkSet a := by
  simp only [mem_positiveLinks_iff]; by_cases h : b.IsPositivelyOriented
  exacts [Or.inl h, Or.inr (Link.opposite_positive_of_not h)]
def positiveLinksWithin (a : ℝ) (S : Set AmbientSpace) : Set (Link a) := positiveLinkSet a ∩ linksWithin S
def IsShiftErgodic (ν : Measure (GaugeField a)) : Prop := IsProbabilityMeasure ν ∧ IsShiftInvariant ν ∧ ∀ I : Set (GaugeField a), MeasurableSet[shiftInvariantSigma a] I → ν I = 0 ∨ ν I = 1
end YangMills.Construction.InfiniteLattice  end  end  section  open Set  namespace YangMills.Construction  namespace InfiniteLattice  variable {a : ℝ}
noncomputable def ElementaryPlaquette.cornerSet (p : ElementaryPlaquette a) : Set (LatticePoint a) := {p.corner, p.corner + axisStep a p.lowAxis, p.corner + axisStep a p.lowAxis + axisStep a p.highAxis, p.corner + axisStep a p.highAxis}
theorem ElementaryPlaquette.corner_sub_center_le (ha : 0 < a) (p : ElementaryPlaquette a) {y : LatticePoint a} (hy : y ∈ p.cornerSet) (μ : Fin 4) : |(y : AmbientSpace) μ - p.center μ| ≤ a / 2 := by
  have hne : ¬(μ = p.lowAxis ∧ μ = p.highAxis) := fun h => p.lowAxis_lt_highAxis.ne (h.1.symm.trans h.2); have hb : p.center μ = (p.corner : AmbientSpace) μ + (if μ = p.lowAxis then a / 2 else 0) + (if μ = p.highAxis then a / 2 else 0) := (by simp [ElementaryPlaquette.center, Pi.single_apply]); simp only [ElementaryPlaquette.cornerSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [AddSubgroup.coe_add, Pi.add_apply, axisStep_apply, hb] <;> split_ifs <;>
    first
    | exact absurd ⟨by assumption, by assumption⟩ hne
    | (rw [abs_le]; constructor <;> linarith)
end InfiniteLattice  namespace InfiniteLattice
noncomputable def LatticeSymmetry.plaquetteMap {a : ℝ} (s : LatticeSymmetry a) (p : ElementaryPlaquette a) : ElementaryPlaquette a := open Classical in
  if h : ∃ q : ElementaryPlaquette a, q.cornerSet = s.pointMap '' p.cornerSet then h.choose else p
end InfiniteLattice  end YangMills.Construction  end  section  open Set YangMills.Construction.TorusMetric  namespace YangMills.Construction  open Set TorusMetric  namespace AmbientPoints
theorem euclidNormVec_eq_norm (v : Fin 4 → ℝ) : euclidNormVec v = ‖(WithLp.toLp 2 v : PiLp 2 fun _ : Fin 4 => ℝ)‖ := by rw [PiLp.norm_eq_of_L2]; simp [euclidNormVec]
end AmbientPoints  end YangMills.Construction  namespace YangMills.Construction.AmbientPoints
theorem dist_toLp_eq_euclidNormVec (x y : Fin 4 → ℝ) : dist (WithLp.toLp 2 x : PiLp 2 fun _ : Fin 4 => ℝ) (WithLp.toLp 2 y) = euclidNormVec (x - y) := by rw [dist_eq_norm, ← WithLp.toLp_sub, euclidNormVec_eq_norm]
open InfiniteLattice (AmbientSpace)  variable {f : AmbientSpace → AmbientSpace} (hf : ∀ x y, euclidNormVec (f x - f y) = euclidNormVec (x - y))  include hf
theorem exists_linearEquiv_add_apply_zero : ∃ R : AmbientSpace ≃ₗ[ℝ] AmbientSpace, ∀ x, f x = R x + f 0 := by
  let e : AmbientSpace ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (WithLp.linearEquiv 2 ℝ AmbientSpace).symm; let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => e (f (e.symm y)); have hg : Isometry g := Isometry.of_dist_eq fun y y' => by have h := dist_toLp_eq_euclidNormVec (WithLp.ofLp y) (WithLp.ofLp y'); rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h; exact show dist (WithLp.toLp 2 (f (WithLp.ofLp y)) : EuclideanSpace ℝ (Fin 4)) (WithLp.toLp 2 (f (WithLp.ofLp y'))) = _ by rw [dist_toLp_eq_euclidNormVec, hf, h]
  let A := hg.affineIsometryOfStrictConvexSpace; let T := A.linearIsometry.toLinearIsometryEquiv rfl; have hA (y) : g y = T y + g 0 := (by have h := A.map_vsub y 0; simp only [vsub_eq_sub, sub_zero] at h; have h' : T y = g y - g 0 := h; exact sub_eq_iff_eq_add.mp h'.symm); refine ⟨e.trans (T.toLinearEquiv.trans e.symm), fun x => ?_⟩; simpa [g] using (congrArg e.symm (hA (e x)))
theorem contDiff_of_preservesDist : ContDiff ℝ 1 f := by obtain ⟨R, hR⟩ := exists_linearEquiv_add_apply_zero hf; rw [show f = fun x => R x + f 0 from funext hR]; exact R.toContinuousLinearEquiv.contDiff.add contDiff_const
theorem bijective_of_preservesDist : Function.Bijective f := by obtain ⟨R, hR⟩ := exists_linearEquiv_add_apply_zero hf; rw [(funext hR : f = (Equiv.addRight (f 0)) ∘ R)]; exact (Equiv.bijective _).comp R.bijective
end YangMills.Construction.AmbientPoints  end  section  open MeasureTheory Set  noncomputable section  namespace YangMills.Construction  namespace SetPartition  variable {α : Type*} [DecidableEq α]
abbrev Partitions (A : Finset α) : Type _ := Finpartition A
abbrev PartitionsFin (q : ℕ) : Type := Partitions (Finset.univ : Finset (Fin q))
def singletonFree (q : ℕ) : Finset (PartitionsFin q) := Finset.univ.filter fun π => ∀ B ∈ π.parts, B.card ≠ 1
end SetPartition  end YangMills.Construction  end  namespace YangMills.Construction.PeriodicLattice.IsometryInvariance
theorem abs_single_one_le (a : Fin 4) (μ : Fin 4) : |(Pi.single a 1 : Fin 4 → ℤ) μ| ≤ 1 := by revert a μ; decide
theorem single_one_bounds (a α : Fin 4) : 0 ≤ (Pi.single a 1 : Fin 4 → ℤ) α ∧ (Pi.single a 1 : Fin 4 → ℤ) α ≤ 1 := by revert a α; decide
end YangMills.Construction.PeriodicLattice.IsometryInvariance  end  section  open Set  noncomputable section  namespace YangMills.Construction.TimeAxis  open InfiniteLattice (AmbientSpace)
def timeIdx : Fin 4 := 3
def timeComponent (x : AmbientSpace) : ℝ := x timeIdx
def timeReflection (x : AmbientSpace) : AmbientSpace := ![x 0, x 1, x 2, -x 3]
def upperHalfSpace : Set AmbientSpace := {x | timeComponent x > 0}
def IsPurelySpatial (v : AmbientSpace) : Prop := timeComponent v = 0
end YangMills.Construction.TimeAxis  end  end  noncomputable section  section  open MeasureTheory Set  open scoped ComplexConjugate ComplexOrder Matrix  namespace YangMills.Construction.ReflectionPositivity.MirrorHyperplanes  open InfiniteLattice (AmbientSpace GaugeField IsBoundedObservable IsLocalObservable IsRegionMeasurable LatticeSymmetry LatticeMirror ReflectionClass hyperplaneReflect)
abbrev basisVec (μ : Fin 4) : AmbientSpace := Pi.single μ 1
def IsIntMultiple (a c : ℝ) : Prop := ∃ q : ℤ, c = (q : ℝ) * a
def IsHalfIntMultiple (a c : ℝ) : Prop := ∃ q : ℤ, c = (q : ℝ) * (a / 2)
def IsDiagonalDirection (n : AmbientSpace) : Prop := ∃ μ κ : Fin 4, μ ≠ κ ∧ (n = basisVec μ + basisVec κ ∨ n = basisVec μ - basisVec κ)
structure MirrorPair (a : ℝ) where
  normal : AmbientSpace
  height : ℝ
  admissible : ((∃ μ, normal = basisVec μ) ∧ IsHalfIntMultiple a height) ∨ (IsDiagonalDirection normal ∧ IsIntMultiple a height)
abbrev UnitMirrorPair : Type := MirrorPair 1
namespace MirrorPair  variable {a : ℝ} (P : MirrorPair a)
def halfSpaces : Set (Set AmbientSpace) := {{x | P.height ≤ P.normal ⬝ᵥ x}, {x | P.normal ⬝ᵥ x ≤ P.height}}
end MirrorPair
theorem hyperplaneReflect_neg (n : AmbientSpace) (c : ℝ) : hyperplaneReflect (-n) (-c) = hyperplaneReflect n c := funext fun x => by simp only [hyperplaneReflect, neg_dotProduct, dotProduct_neg, neg_neg, neg_sub_neg, ← neg_sub (n ⬝ᵥ x) c, mul_neg, neg_div, neg_smul, smul_neg]
theorem realNormal_axial (μ : Fin 4) : (ReflectionClass.axial μ).realNormal = basisVec μ := ReflectionClass.realNormal_of_axial μ
theorem realNormal_diagonal_one (μ ν : Fin 4) (lt : μ < ν) : (ReflectionClass.diagonal μ ν lt 1).realNormal = basisVec μ + basisVec ν := by simp [ReflectionClass.realNormal_of_diagonal, basisVec]
theorem realNormal_diagonal_neg_one (μ ν : Fin 4) (lt : μ < ν) : (ReflectionClass.diagonal μ ν lt (-1)).realNormal = basisVec μ - basisVec ν := by simp [ReflectionClass.realNormal_of_diagonal, basisVec, sub_eq_add_neg]
namespace MirrorPair  variable {a : ℝ} (P : MirrorPair a)
theorem exists_latticeMirror_pair : ∃ Q : LatticeMirror a, (Q.cls.realNormal = P.normal ∧ Q.level = P.height) ∨ (Q.cls.realNormal = -P.normal ∧ Q.level = -P.height) := by
  obtain ⟨n, c, (⟨⟨μ, rfl⟩, hc⟩ | ⟨⟨μ, κ, hne, hn⟩, q, hq⟩)⟩ := P
  · exact ⟨⟨.axial μ, c, hc⟩, Or.inl ⟨realNormal_axial μ, rfl⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases hn with rfl | rfl
      · { exact ⟨⟨.diagonal μ κ hlt 1, c, q, hq⟩, Or.inl ⟨realNormal_diagonal_one μ κ hlt, rfl⟩⟩ }; · { exact ⟨⟨.diagonal μ κ hlt (-1), c, q, hq⟩, Or.inl ⟨realNormal_diagonal_neg_one μ κ hlt, rfl⟩⟩ }
    · rcases hn with rfl | rfl
      · { exact ⟨⟨.diagonal κ μ hlt 1, c, q, hq⟩, Or.inl ⟨(realNormal_diagonal_one κ μ hlt).trans (add_comm _ _), rfl⟩⟩ }; · { exact ⟨⟨.diagonal κ μ hlt (-1), -c, -q, by rw [hq]; push_cast; ring⟩, Or.inr ⟨(realNormal_diagonal_neg_one κ μ hlt).trans (neg_sub _ _).symm, rfl⟩⟩ }
theorem normal_dotProduct_self_ne_zero : P.normal ⬝ᵥ P.normal ≠ 0 := by
  obtain ⟨Q, ⟨h, -⟩ | ⟨h, -⟩⟩ := P.exists_latticeMirror_pair <;>
    simpa only [h, neg_dotProduct, dotProduct_neg, neg_neg] using Q.cls.realNormal_dot_ne_zero
def reflect : LatticeSymmetry a := ⟨hyperplaneReflect P.normal P.height, InfiniteLattice.euclidNormVec_hyperplaneReflect_sub P.normal_dotProduct_self_ne_zero P.height, by
    obtain ⟨Q, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := P.exists_latticeMirror_pair <;> simpa only [LatticeMirror.symmetry, h, h', hyperplaneReflect_neg] using Q.symmetry.image_eq⟩
end MirrorPair
def IsReflectionPositiveAcross [YangMills.GaugeGroups.GaugeGroup] {a : ℝ} (ν : Measure (GaugeField a)) (P : MirrorPair a) : Prop := IsProbabilityMeasure ν ∧ ∀ H ∈ P.halfSpaces, ∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsLocalObservable F → IsRegionMeasurable H F → 0 ≤ ∫ U, conj (P.reflect.actOn F U) * F U ∂ν
theorem latticeSymmetry_ext {a : ℝ} {s t : LatticeSymmetry a} (h : s.toFun = t.toFun) : s = t := by
  cases s
  cases t
  cases h
  rfl
end YangMills.Construction.ReflectionPositivity.MirrorHyperplanes  end  section  open scoped Matrix  namespace YangMills.Construction.LatticeConventions
def IsAxialNormal (n : Point) : Prop := ∃ μ : Direction, n = basisVector μ
def IsFaceDiagonalNormal (n : Point) : Prop := ∃ μ ν : Direction, μ ≠ ν ∧ (n = basisVector μ + basisVector ν ∨ n = basisVector μ - basisVector ν)
structure NormalHyperplane where
  normal : Point
  level : ℝ
  normal_valid : IsAxialNormal normal ∨ IsFaceDiagonalNormal normal
namespace NormalHyperplane
def axial (μ : Direction) (c : ℝ) : NormalHyperplane := ⟨basisVector μ, c, Or.inl ⟨μ, rfl⟩⟩
variable (H : NormalHyperplane)
def reflect (x : Point) : Point := x - (2 * (euclidDot H.normal x - H.level) / euclidNorm H.normal ^ 2) • H.normal
def upperHalfSpace : Set Point := {x | H.level ≤ euclidDot H.normal x}
def reflectionLinear : Point →ₗ[ℝ] Point := Module.preReflection H.normal ((2 * (euclidNorm H.normal ^ 2)⁻¹) • dotProductBilin ℝ ℝ H.normal)
def IsLatticeMirror (a : ℝ) : Prop := (IsAxialNormal H.normal → ∃ q : ℤ, H.level = (q : ℝ) * (a / 2)) ∧ (IsFaceDiagonalNormal H.normal → ∃ q : ℤ, H.level = (q : ℝ) * a)
end NormalHyperplane
structure ReflectionPictureData (ι : Type) where
  plane : NormalHyperplane
  normalStep : Point
  midPlane : NormalHyperplane
  tangentStep : ι → Point
def NormalHyperplane.diagonal (μ κ : Direction) (hne : μ ≠ κ) (c : ℝ) : NormalHyperplane := ⟨basisVector μ + basisVector κ, c, Or.inr ⟨μ, κ, hne, Or.inl rfl⟩⟩
def sitePicture (a : Spacing) (μ : Direction) : ReflectionPictureData {l : Direction // l ≠ μ} := ⟨NormalHyperplane.axial μ 0, (a : ℝ) • basisVector μ, NormalHyperplane.axial μ ((a : ℝ) / 2), fun l => (a : ℝ) • basisVector l.1⟩
def diagonalPicture (a : Spacing) (μ κ : Direction) (hne : μ ≠ κ) (c : ℝ) (_hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) : ReflectionPictureData Unit := ⟨NormalHyperplane.diagonal μ κ hne c, (a : ℝ) • (basisVector μ + basisVector κ), NormalHyperplane.diagonal μ κ hne (c + (a : ℝ)), fun _ => (a : ℝ) • (basisVector μ - basisVector κ)⟩
end YangMills.Construction.LatticeConventions  namespace YangMills.Construction.LatticeConventions.DiagonalMirror  open NormalHyperplane  variable (a : Spacing) {μ κ : Direction} (hne : μ ≠ κ) {c : ℝ}
theorem diagonal_isLatticeMirror (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) : (diagonal μ κ hne c).IsLatticeMirror (a : ℝ) := by refine ⟨fun _ => ?_, fun _ => hc⟩; obtain ⟨q, hq⟩ := hc; exact ⟨2 * q, by change c = _; rw [hq]; push_cast; ring⟩
theorem shifted_isLatticeMirror (hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ)) : (diagonal μ κ hne (c + (a : ℝ))).IsLatticeMirror (a : ℝ) := by obtain ⟨q, hq⟩ := hc; exact diagonal_isLatticeMirror a hne ⟨q + 1, by rw [hq]; push_cast; ring⟩
theorem upperHalfSpace_diagonal : (diagonal μ κ hne c).upperHalfSpace = {x : Point | c ≤ x μ + x κ} := show {x : Point | c ≤ (basisVector μ + basisVector κ) ⬝ᵥ x} = _ by simp [basisVector, add_dotProduct, single_one_dotProduct]
variable (μ κ)
def normalStep : InfiniteLattice.LatticePoint (a : ℝ) := ⟨(a : ℝ) • (basisVector μ + basisVector κ), by
    simp only [basisVector, smul_add, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact (InfiniteLattice.axisStep (a : ℝ) μ + InfiniteLattice.axisStep (a : ℝ) κ).2⟩
def tangentStep : InfiniteLattice.LatticePoint (a : ℝ) := ⟨(a : ℝ) • (basisVector μ - basisVector κ), by
    simp only [basisVector, smul_sub, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact (InfiniteLattice.axisStep (a : ℝ) μ - InfiniteLattice.axisStep (a : ℝ) κ).2⟩
end YangMills.Construction.LatticeConventions.DiagonalMirror  namespace YangMills.Construction.LatticeConventions
theorem euclidNorm_sq_eq_dotProduct (x : Point) : euclidNorm x ^ 2 = x ⬝ᵥ x := by rw [euclidNorm, ← Real.sqrt_eq_rpow, Real.sq_sqrt (show 0 ≤ euclidDot x x from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))]; rfl
namespace NormalHyperplane  open YangMills.Construction.InfiniteLattice (LatticeSymmetry hyperplaneReflect)  variable {a : ℝ} (H : NormalHyperplane)
theorem reflect_eq_hyperplaneReflect : H.reflect = hyperplaneReflect H.normal H.level := funext fun x => by simp only [reflect, hyperplaneReflect, euclidNorm_sq_eq_dotProduct]; rfl
def toMirrorPair {H : NormalHyperplane} (hH : H.IsLatticeMirror a) : ReflectionPositivity.MirrorHyperplanes.MirrorPair a := ⟨H.normal, H.level, H.normal_valid.imp (fun h => ⟨h, hH.1 h⟩) (fun h => ⟨h, hH.2 h⟩)⟩
def reflectSymmetry {H : NormalHyperplane} (hH : H.IsLatticeMirror a) : LatticeSymmetry a :=
  ⟨H.reflect, by simpa only [reflect_eq_hyperplaneReflect] using! (toMirrorPair hH).reflect.preservesDist,
    by simpa only [reflect_eq_hyperplaneReflect] using! (toMirrorPair hH).reflect.image_eq⟩
end NormalHyperplane
theorem ObservableRules.euclidDot_normal_self_ne_zero (Q : NormalHyperplane) : euclidDot Q.normal Q.normal ≠ 0 := by exact (NormalHyperplane.toMirrorPair (show Q.IsLatticeMirror Q.level from ⟨fun _ => ⟨2, by push_cast; ring⟩, fun _ => ⟨1, by simp⟩⟩)).normal_dotProduct_self_ne_zero
end YangMills.Construction.LatticeConventions  namespace YangMills.Construction.LatticeConventions.MirrorReflections
structure ReflectionLaws (P : NormalHyperplane) : Prop where
  neg_normal : P.reflectionLinear P.normal = -P.normal
  fix_tangent : ∀ w : Point, euclidDot P.normal w = 0 → P.reflectionLinear w = w
  involutive : Function.Involutive P.reflect
  reflect_add : ∀ x v : Point, P.reflect (x + v) = P.reflect x + P.reflectionLinear v
  normal_of_neg : ∀ v : Point, P.reflectionLinear v = -v → v = ((euclidNorm P.normal ^ 2)⁻¹ * euclidDot P.normal v) • P.normal
def MirrorReflectionsStatement : Prop := ∀ P : NormalHyperplane, ReflectionLaws P
end YangMills.Construction.LatticeConventions.MirrorReflections  namespace YangMills.Construction.LatticeConventions
theorem MirrorReconstructionProof.euclidDot_add (n x y : Point) : euclidDot n (x + y) = euclidDot n x + euclidDot n y := dotProduct_add n x y
namespace MirrorReflections
theorem mirrorReflections : MirrorReflectionsStatement := by intro Q; have hN := ObservableRules.euclidDot_normal_self_ne_zero Q; have hlin (v : Point) : Q.reflectionLinear v = v - (2 * (euclidNorm Q.normal ^ 2)⁻¹ * euclidDot Q.normal v) • Q.normal := rfl; constructor; · { rw [hlin, show euclidNorm Q.normal ^ 2 = euclidDot Q.normal Q.normal from euclidNorm_sq_eq_dotProduct _, mul_assoc, inv_mul_cancel₀ hN, mul_one, two_smul]; abel }; · { intro w hw; rw [hlin, hw]; simp }; · { rw [Q.reflect_eq_hyperplaneReflect]; exact InfiniteLattice.hyperplaneReflect_hyperplaneReflect hN _ }; · { intro x v; rw [NormalHyperplane.reflect, NormalHyperplane.reflect, hlin, MirrorReconstructionProof.euclidDot_add]; funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring }; · intro v h; rw [hlin, mul_assoc] at h; funext κ; have h₁ := congrFun h κ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h₁ ⊢; linarith
end MirrorReflections  end YangMills.Construction.LatticeConventions  end  end  section  variable [YangMills.GaugeGroups.GaugeGroup]  noncomputable section  section  open MeasureTheory Set Filter YangMills.Construction.InfiniteLattice  open scoped ENNReal Topology  namespace YangMills.Construction.GibbsAtFixedSpacing  variable {a : ℝ}
def linfNorm (x : AmbientSpace) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
def BorelProb (a : ℝ) : Type := {ν : Measure (GaugeField a) // IsProbabilityMeasure ν}
namespace BorelProb
def integral (ν : BorelProb a) (F : GaugeField a → ℂ) : ℂ := ∫ U, F U ∂ν.1
end BorelProb
def edgesOf (p : ElementaryPlaquette a) : Set (Link a) := {e | e ∈ positiveLinkSet a ∧ e.initial ∈ p.cornerSet ∧ e.terminal ∈ p.cornerSet}
end YangMills.Construction.GibbsAtFixedSpacing  end  section  open MeasureTheory  namespace YangMills.Construction.LatticeConventions.NormalHyperplane
def midPlane (Q : NormalHyperplane) (h : Point) : NormalHyperplane := ⟨Q.normal, Q.level + 1 / 2 * euclidDot Q.normal h, Q.normal_valid⟩
def IsOutwardNormalStep (Q : NormalHyperplane) (a : ℝ) (h : Point) : Prop := h ∈ InfiniteLattice.latticeSubgroup a ∧ Q.reflectionLinear h = -h ∧ 0 < euclidDot Q.normal h
def IsMidPlaneOf (Q' : NormalHyperplane) (a : ℝ) (Q : NormalHyperplane) (h : Point) : Prop := Q.IsLatticeMirror a ∧ Q.IsOutwardNormalStep a h ∧ Q' = Q.midPlane h
end YangMills.Construction.LatticeConventions.NormalHyperplane  namespace YangMills.Construction.LatticeConventions
structure MirrorReconstructionHyps (a : ℝ) {ι : Type} (S : NormalHyperplane) (h : Point) (S' : NormalHyperplane) (w : ι → Point) : Prop where
  isMidPlane : S'.IsMidPlaneOf a S h
  midPlane_isLatticeMirror : S'.IsLatticeMirror a
  euclidDot_step : ∀ i, euclidDot S.normal (w i) = 0
end YangMills.Construction.LatticeConventions  namespace YangMills.Construction.LatticeConventions.MirrorExpansions
abbrev ReconstructionHyps (a : Spacing) {ι : Type} (row : ReflectionPictureData ι) : Prop := MirrorReconstructionHyps (a : ℝ) row.plane row.normalStep row.midPlane row.tangentStep
def Statement : Prop := ∀ (a : Spacing) (μ : Direction), ReconstructionHyps a (sitePicture a μ)
end YangMills.Construction.LatticeConventions.MirrorExpansions  namespace YangMills.Construction.LatticeConventions.NormalHyperplane  open YangMills.Construction.InfiniteLattice (GaugeField localRegionObservables)  variable {a : ℝ}
def reflectionForm {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a) (μ : Measure (GaugeField a)) [IsProbabilityMeasure μ] (F G : localRegionObservables a Q.upperHalfSpace) : ℂ := ∫ U, conjFun ((reflectSymmetry hQ).actOn F.1) U * G.1 U ∂μ
open YangMills.Construction.InfiniteLattice (GaugeField localRegionObservables)  variable {a : ℝ}
def IsReflectionPositiveAcrossMirror {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop := ∀ F : localRegionObservables a Q.upperHalfSpace, (reflectionForm hQ ν F F).im = 0 ∧ 0 ≤ (reflectionForm hQ ν F F).re
end YangMills.Construction.LatticeConventions.NormalHyperplane  namespace YangMills.Construction.LatticeConventions  open YangMills.Construction.InfiniteLattice (GaugeField IsShiftInvariant)  section
omit [YangMills.GaugeGroups.GaugeGroup]
theorem sum_basisVector (μ : Direction) : ∑ κ, basisVector μ κ = 1 := by simp [basisVector]
theorem basisVector_not_isFaceDiagonalNormal (μ : Direction) : ¬ IsFaceDiagonalNormal (basisVector μ) := by
  rintro ⟨κ, ρ, -, h | h⟩
  all_goals
    have := congrArg (fun x : Point => ∑ ι, x ι) h; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_basisVector] at this; norm_num at this
namespace NormalHyperplane  variable {a : ℝ}
theorem axial_isLatticeMirror (μ : Direction) (q : ℤ) : (axial μ ((q : ℝ) * (a / 2))).IsLatticeMirror a := ⟨fun _ => ⟨q, rfl⟩, fun h => absurd h (basisVector_not_isFaceDiagonalNormal μ)⟩
theorem diagonal_isLatticeMirror {μ ρ : Direction} (hne : μ ≠ ρ) (q : ℤ) : (diagonal μ ρ hne ((q : ℝ) * a)).IsLatticeMirror a := ⟨fun ⟨κ, h⟩ => False.elim (basisVector_not_isFaceDiagonalNormal κ ⟨μ, ρ, hne, Or.inl h.symm⟩), fun _ => ⟨q, rfl⟩⟩
end NormalHyperplane  end  open NormalHyperplane  variable {a : ℝ}
def PairConditions {μ ρ : Direction} (hne : μ ≠ ρ) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : Prop := IsShiftInvariant ν ∧ (∀ q : ℤ, IsReflectionPositiveAcrossMirror (axial_isLatticeMirror (a := a) μ q) ν) ∧ ∀ q : ℤ, IsReflectionPositiveAcrossMirror (diagonal_isLatticeMirror (a := a) hne q) ν
end YangMills.Construction.LatticeConventions  end  end  end  namespace YangMills.Construction.SetPartition  variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def blockCount {S : Finset α} (π : Partitions S) : ℕ := π.parts.card
end YangMills.Construction.SetPartition  namespace YangMills.Construction.DensityMeans  open Filter Topology  variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {n k : ℕ} (d : Fin n → Fin k → 𝕜)
noncomputable def mixedPartial (f : (Fin k → 𝕜) → 𝕜) (I : Finset (Fin n)) (τ : Fin k → 𝕜) : 𝕜 := iteratedFDeriv 𝕜 I.card f τ fun j => d (I.orderEmbOfFin rfl j)
noncomputable def partialAlong (f : (Fin k → 𝕜) → 𝕜) (a : Fin n) : (Fin k → 𝕜) → 𝕜 := fun τ => fderiv 𝕜 f τ (d a)
private theorem mixedPartial_of_card (f : (Fin k → 𝕜) → 𝕜) (I : Finset (Fin n)) (τ : Fin k → 𝕜) {m : ℕ} (h : I.card = m) : mixedPartial d f I τ = iteratedFDeriv 𝕜 m f τ fun j => d (I.orderEmbOfFin h j) := by subst h; rfl
theorem mixedPartial_empty (f : (Fin k → 𝕜) → 𝕜) (τ : Fin k → 𝕜) : mixedPartial d f ∅ τ = f τ := iteratedFDeriv_zero_apply _
private theorem snoc_orderEmbOfFin_insert {a : Fin n} {U : Finset (Fin n)} (ha : ∀ b ∈ U, b < a) {c : ℕ} (h : U.card = c) (h' : (insert a U).card = c + 1) : Fin.snoc (α := fun _ => Fin n) (⇑(U.orderEmbOfFin h)) a = ⇑((insert a U).orderEmbOfFin h') := by
  refine Finset.orderEmbOfFin_unique h' (fun x => ?_) ?_
  · induction x using Fin.lastCases <;> simp [Fin.snoc_castSucc, Finset.orderEmbOfFin_mem]
  · cases c with
    | zero => exact Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
    | succ c => rw [← Fin.insertNth_last']; exact Fin.strictMono_insertNth_last (U.orderEmbOfFin h).strictMono a (ha _ (Finset.orderEmbOfFin_mem U h _))
theorem mixedPartial_insert {f : (Fin k → 𝕜) → 𝕜} {a : Fin n} {U : Finset (Fin n)} (ha : ∀ b ∈ U, b < a) {τ : Fin k → 𝕜} (hf : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) f τ) : mixedPartial d f (insert a U) τ = mixedPartial d (partialAlong d f a) U τ := by have hc : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h); rw [mixedPartial_of_card d f _ τ hc, iteratedFDeriv_succ_apply_right, ← snoc_orderEmbOfFin_insert ha rfl hc]; let ev : ((Fin k → 𝕜) →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 (d a); have e := ev.iteratedFDeriv_comp_left (show ContDiffAt 𝕜 (U.card : WithTop ℕ∞) (fderiv 𝕜 f) τ from hf.fderiv_right (by push_cast; exact le_rfl)) (i := U.card) le_rfl; rw [mixedPartial, (show iteratedFDeriv 𝕜 U.card (partialAlong d f a) τ = ev.compContinuousMultilinearMap (iteratedFDeriv 𝕜 U.card (fderiv 𝕜 f) τ) from e)]; simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, ev, ContinuousLinearMap.apply_apply, Fin.snoc_last]; exact congrArg (fun v => iteratedFDeriv 𝕜 U.card (fderiv 𝕜 f) τ v (d a)) (funext fun j => by simp [Fin.init, Fin.snoc_castSucc])
theorem mixedPartial_congr {f g : (Fin k → 𝕜) → 𝕜} {τ : Fin k → 𝕜} (h : f =ᶠ[𝓝 τ] g) (U : Finset (Fin n)) : mixedPartial d f U τ = mixedPartial d g U τ := by rw [mixedPartial, (h.iteratedFDeriv 𝕜 U.card).eq_of_nhds]; rfl
private theorem contDiffAt_partialAlong {f : (Fin k → 𝕜) → 𝕜} {a : Fin n} {τ : Fin k → 𝕜} {m : ℕ} (hf : ContDiffAt 𝕜 ((m + 1 : ℕ) : WithTop ℕ∞) f τ) : ContDiffAt 𝕜 (m : WithTop ℕ∞) (partialAlong d f a) τ := (hf.fderiv_right (by push_cast; exact le_rfl)).clm_apply contDiffAt_const
private theorem mixedPartial_add {f g : (Fin k → 𝕜) → 𝕜} {U : Finset (Fin n)} {τ : Fin k → 𝕜} (hf : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ) (hg : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ) : mixedPartial d (fun x => f x + g x) U τ = mixedPartial d f U τ + mixedPartial d g U τ := by exact congrArg (fun T => T (fun j => d (U.orderEmbOfFin rfl j))) (iteratedFDeriv_add_apply (i := U.card) hf hg)
theorem eventually_differentiableAt {f : (Fin k → 𝕜) → 𝕜} {τ : Fin k → 𝕜} {m : ℕ} (hf : ContDiffAt 𝕜 ((m + 1 : ℕ) : WithTop ℕ∞) f τ) : ∀ᶠ x in 𝓝 τ, DifferentiableAt 𝕜 f x := by have h1 : ContDiffAt 𝕜 (1 : WithTop ℕ∞) f τ := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)); filter_upwards [h1.eventually (by simp)] with x hx using hx.differentiableAt (by simp)
theorem mixedPartial_mul (U : Finset (Fin n)) : ∀ (f g : (Fin k → 𝕜) → 𝕜) (τ : Fin k → 𝕜), ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ → ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ → mixedPartial d (fun x => f x * g x) U τ = ∑ T ∈ U.powerset, mixedPartial d f T τ * mixedPartial d g (U \ T) τ := by
  induction U using Finset.induction_on_max with
  | empty => intro f g τ _ _; simp [mixedPartial_empty]
  | insert a U ha ih =>
    intro f g τ hf hg; have haU : a ∉ U := fun h => lt_irrefl a (ha a h)
    rw [(Finset.card_insert_of_notMem haU : (insert a U).card = U.card + 1)] at hf hg
    have hf0 : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ := hf.of_le (by exact_mod_cast Nat.le_succ _)
    have hg0 : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ := hg.of_le (by exact_mod_cast Nat.le_succ _)
    obtain ⟨hfa, hga⟩ := contDiffAt_partialAlong d (a := a) hf, contDiffAt_partialAlong d (a := a) hg
    rw [mixedPartial_insert d ha (hf.mul hg)]
    have hev : partialAlong d (fun x => f x * g x) a =ᶠ[𝓝 τ]
        fun x => partialAlong d f a x * g x + f x * partialAlong d g a x := by
      filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with x h1 h2; simp only [partialAlong]; rw [fderiv_fun_mul h1 h2]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
    rw [mixedPartial_congr d hev, mixedPartial_add d (hfa.mul hg0) (hf0.mul hga), ih _ _ _ hfa hg0, ih _ _ _ hf0 hga, Finset.sum_powerset_insert haU]
    rw [add_comm]; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.insert_sdiff_of_notMem _ (Finset.notMem_of_mem_powerset_of_notMem hT haU), mixedPartial_insert d (fun b hb => ha b (Finset.mem_sdiff.1 hb).1)
          (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card (show U \ T ⊆ U from Finset.sdiff_subset))))]
    · refine Finset.sum_congr rfl fun T hT => ?_; have ht := Finset.mem_powerset.1 hT; rw [mixedPartial_insert d (fun b hb => ha b (ht hb)) (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card ht))), Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem haU]
theorem iteratedFDeriv_eq_mixedPartial_univ (f : (Fin k → 𝕜) → 𝕜) (x : Fin k → 𝕜) : iteratedFDeriv 𝕜 n f x d = mixedPartial d f Finset.univ x := by
  rw [mixedPartial_of_card d f Finset.univ x (Finset.card_fin n)]
  simp only [(show ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id from (Finset.orderEmbOfFin_unique (Finset.card_fin n) (f := id) (by simp) strictMono_id).symm), id]
/-- If the first derivatives satisfy df = f dg, the higher derivatives satisfy the moment-cumulant recursion. Insert the largest index last to keep the canonical ordering of mixed partials. -/ theorem mixedPartial_log_rule {f g : (Fin k → 𝕜) → 𝕜} {a : Fin n} {U : Finset (Fin n)} (ha : ∀ b ∈ U, b < a) {τ : Fin k → 𝕜} (hf : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) f τ) (hg : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) g τ) (hd : ∀ᶠ x in 𝓝 τ, fderiv 𝕜 f x (d a) = fderiv 𝕜 g x (d a) * f x) : mixedPartial d f (insert a U) τ =
      ∑ V ∈ U.powerset, mixedPartial d g (insert a V) τ * mixedPartial d f (U \ V) τ := by
  have he : partialAlong d f a =ᶠ[𝓝 τ] fun z => partialAlong d g a z * f z := hd
  rw [mixedPartial_insert d ha hf, mixedPartial_congr d he, mixedPartial_mul d U _ _ τ (contDiffAt_partialAlong d hg) (hf.of_le (by exact_mod_cast Nat.le_succ _))]
  refine Finset.sum_congr rfl fun V hV => ?_
  have h := Finset.mem_powerset.mp hV
  rw [mixedPartial_insert d (fun b hb => ha b (h hb)) (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card h)))]
end YangMills.Construction.DensityMeans  namespace YangMills.Construction.Cumulants.MomentCumulantFormulas  open MeasureTheory Set YangMills.Construction.SetPartition YangMills.Construction.Probability  variable {Ω : Type} [MeasurableSpace Ω]  open LaplaceTransform DensityMeans
/-- Each mixed derivative inserts one coordinate into the Laplace weight. At zero this gives the corresponding product moment. -/ private theorem mixedPartial_laplace_zero (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} {X : Fin q → Ω → ℂ} {C : Fin q → ℝ} (hm : ∀ p, Measurable (X p)) (hb : ∀ p ω, ‖X p ω‖ ≤ C p) (S : Finset (Fin q)) : ∀ Z : Ω → ℂ, Measurable Z → (∃ D, ∀ ω, ‖Z ω‖ ≤ D) → mixedPartial (fun i => Pi.single i 1) (finiteWeightedLaplace μ X Z) S 0 = ∫ ω, Z ω * ∏ i ∈ S, X i ω ∂μ := by
  induction S using Finset.induction_on_max with
  | empty => intro Z _ _; simp [mixedPartial_empty, finiteWeightedLaplace]
  | insert a S ha ih =>
    rintro Z hZ ⟨D, hD⟩; have hd : partialAlong (fun i => Pi.single i 1) (finiteWeightedLaplace μ X Z) a = finiteWeightedLaplace μ X (fun ω => Z ω * X a ω) := funext fun z => by rw [partialAlong, (hasFDerivAt_finiteWeightedLaplace (ν := μ) hm hb hZ hD z).fderiv]; simp [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite]
    have hZa (ω) : ‖Z ω * X a ω‖ ≤ D * C a := (by rw [norm_mul]; exact mul_le_mul (hD ω) (hb a ω) (norm_nonneg _) ((norm_nonneg _).trans (hD ω))); rw [mixedPartial_insert _ ha (contDiff_finiteWeightedLaplace (ν := μ) hm hb (S.card + 1) Z hZ ⟨D, hD⟩).contDiffAt, hd, ih (fun ω => Z ω * X a ω) (hZ.mul (hm a)) ⟨D * C a, hZa⟩]; simp only [Finset.prod_insert (show a ∉ S from fun h => lt_irrefl _ (ha a h)), mul_assoc]
open OrderedPartitionRecursion Filter Topology in
/-- The logarithmic definition agrees with the real moment polynomial. From here on we can use the same inversion and shift laws as for Gaussian moments. -/ theorem mixedCumulant_eq_joint (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) : mixedCumulant μ x = (MomentLaw.jointCumulant μ x : ℂ) := by
  classical
  let d (i : Fin q) := (Pi.single i (1 : ℂ) : Fin q → ℂ); let M := MomentLaw.blockMoment μ x; have h0 : M ∅ = 1 := (by simp [M, MomentLaw.blockMoment]); let X (i : Fin q) (ω) := (x i ω : ℂ); choose C hC using fun i => (hx i).bounded; have hm (i) : Measurable (X i) := Complex.measurable_ofReal.comp (hx i).measurable; have hb (i ω) : ‖X i ω‖ ≤ C i := (by simpa [X] using hC i ω); let F := finiteWeightedLaplace μ X (fun _ => 1); have h1 : ∃ D : ℝ, ∀ _ : Ω, ‖(1 : ℂ)‖ ≤ D := ⟨1, fun _ => by simp⟩; have hF (B : Finset (Fin q)) : mixedPartial d F B 0 = (M B : ℂ) := (by unfold M MomentLaw.blockMoment; rw [← integral_complex_ofReal]; simpa [d, F, X, Complex.ofReal_prod] using mixedPartial_laplace_zero μ hm hb B (fun _ => 1) measurable_const h1); have he : momentGeneratingFunction μ x = F := funext fun z => by simp only [F, X, finiteWeightedLaplace, one_mul, Complex.exp_eq_exp_ℂ, momentGeneratingFunction]
  have hs : F 0 ∈ Complex.slitPlane := (by simp [F, finiteWeightedLaplace]); have hS : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩; let a := Finset.univ.max' hS; let P (B : Finset (Fin q)) := ∀ b ∈ B, b < a; have hU : P (Finset.univ.erase a) := fun b hb => lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.1 hb).2) (Finset.mem_erase.1 hb).1; change iteratedFDeriv ℂ q (fun t => Complex.log (momentGeneratingFunction μ x t)) 0 d = _; rw [he, iteratedFDeriv_eq_mixedPartial_univ (d := d), MomentLaw.jointCumulant_eq_partitionCumulant, ← Finset.insert_erase (Finset.mem_univ a)]
  refine convolution_unique P (fun B => mixedPartial d (fun z => Complex.log (F z)) (insert a B) 0) (fun B => (partitionCumulant M (insert a B) : ℂ)) (fun B => (M B : ℂ)) (by rw [h0, Complex.ofReal_one]) ?_ hU
  intro B hB; rw [Finset.filter_true_of_mem (show ∀ A ∈ B.powerset, P A from fun A hA b hb => hB b (Finset.mem_powerset.mp hA hb))]; have hf : ContDiffAt ℂ ((B.card + 1 : ℕ) : WithTop ℕ∞) F 0 := (contDiff_finiteWeightedLaplace (ν := μ) hm hb (B.card + 1) (fun _ => 1) measurable_const h1).contDiffAt; have hg := (Complex.contDiffAt_log hs).comp 0 hf
  have rule := mixedPartial_log_rule d (g := fun z => Complex.log (F z)) (a := a) (U := B) hB hf hg (by
    filter_upwards [eventually_differentiableAt hf, hf.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)] with z hz hz'; rw [(hz.hasFDerivAt.clog hz').fderiv, _root_.smul_apply, smul_eq_mul]
    field_simp [Complex.slitPlane_ne_zero hz'])
  simp only [hF] at rule; exact rule.symm.trans (by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal (moment_eq_sum_partitionCumulant_insert M h0 (z := a) (X := B) (fun h => lt_irrefl a (hB a h))))
private theorem finsetCumulant_eq_joint (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) {B : Finset (Fin q)} (hB : B.Nonempty) : finsetCumulant μ x B = (jointCumulant (fun f : Ω → ℝ => ∫ ω, f ω ∂μ) B x : ℂ) := by rw [finsetCumulant, mixedCumulant_eq_joint μ (Finset.card_pos.mpr hB) (restrictTuple x B) (fun j => hx (B.orderEmbOfFin rfl j))]; apply congrArg Complex.ofReal; simpa only [Finset.map_orderEmbOfFin_univ] using! (SetIndexedCumulants.jointCumulant_map (fun f : Ω → ℝ => ∫ ω, f ω ∂μ) (B.orderEmbOfFin rfl).toEmbedding x).symm
theorem finsetCumulant_singleton (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) (l : Fin q) : finsetCumulant μ x {l} = complexExpectation μ fun ω => (x l ω : ℂ) := by rw [finsetCumulant_eq_joint μ x hx (Finset.singleton_nonempty l), ScaledMeanBounds.jointCumulant_singleton, complexExpectation, integral_complex_ofReal]
open OrderedPartitionRecursion in
theorem moment_eq_sum_mixedCumulants (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) : (complexExpectation μ fun ω => ((∏ l, x l ω : ℝ) : ℂ)) = ∑ π : PartitionsFin q, ∏ J ∈ π.parts, finsetCumulant μ x J := by let M (B : Finset (Fin q)) := ∫ ω, ∏ i ∈ B, x i ω ∂μ; rw [complexExpectation, integral_complex_ofReal]; change (M Finset.univ : ℂ) = _; rw [sum_partitionProducts M (by simp [M]), Complex.ofReal_sum]; refine Finset.sum_congr rfl fun π _ => ?_; rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun J hJ => (by rw [finsetCumulant_eq_joint μ x hx (π.nonempty_of_mem_parts hJ), partitionCumulant, ← sum_finpartition_eq_sum_setPartitions J (fun P => signedFactorial (P.card - 1) * ∏ D ∈ P, M D)]; rfl)
private theorem bounded_shiftTuple {q : ℕ} {x : Fin q → Ω → ℝ} (hx : ∀ i, IsBoundedRealRV (x i)) (c : Fin q → ℝ) (i : Fin q) : IsBoundedRealRV (shiftTuple x c i) := by simpa only [sub_neg_eq_add] using! (hx i).sub_const (-c i)
theorem mixedCumulant_shiftTuple (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : Fin n → Ω → ℝ) (hy : ∀ i, IsBoundedRealRV (y i)) (c : Fin n → ℝ) : mixedCumulant μ (shiftTuple y c) = mixedCumulant μ y := by rw [mixedCumulant_eq_joint μ (by omega) (shiftTuple y c) (bounded_shiftTuple hy c), mixedCumulant_eq_joint μ (by omega) y hy]; exact congrArg Complex.ofReal (MomentLaw.jointCumulant_add_const (μ := μ) hn y c fun a D => (IsBoundedRealRV.finset_prod D (X := shiftTuple y a) fun i _ => bounded_shiftTuple hy a i).integrable μ)
theorem finsetCumulant_shiftTuple (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) (J : Finset (Fin q)) (c : Fin q → ℝ) (hJ : 2 ≤ J.card) : finsetCumulant μ (shiftTuple x c) J = finsetCumulant μ x J := mixedCumulant_shiftTuple μ hJ (restrictTuple x J) (fun _ => hx _) fun a => c (J.orderEmbOfFin rfl a)
theorem centredMoment_eq_sum_mixedCumulants (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) : (complexExpectation μ fun ω => ∏ l, ((x l ω : ℂ) - complexExpectation μ fun ω' => (x l ω' : ℂ))) = ∑ π ∈ singletonFree q, ∏ J ∈ π.parts, finsetCumulant μ x J := by
  let c := fun l => -(∫ ω, x l ω ∂μ); have hy := bounded_shiftTuple hx c; have h := moment_eq_sum_mixedCumulants μ (shiftTuple x c) hy; simp only [complexExpectation, integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_prod] at h ⊢; simp only [sub_eq_add_neg]; refine h.trans ?_; rw [singletonFree, Finset.sum_filter]; refine Finset.sum_congr rfl fun π _ => ?_; split_ifs with hπ
  · exact Finset.prod_congr rfl fun B hB => finsetCumulant_shiftTuple μ x hx B c (by
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB); have := hπ B hB
      omega)
  · push_neg at hπ; obtain ⟨B, hB, h1⟩ := hπ; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; refine Finset.prod_eq_zero hB ?_
    rw [finsetCumulant_singleton μ _ hy, complexExpectation, integral_complex_ofReal, show shiftTuple x c i = (fun ω => x i ω + c i) from rfl, integral_add ((hx i).integrable μ) (integrable_const _)]
    simp [c]
end YangMills.Construction.Cumulants.MomentCumulantFormulas  namespace YangMills.Construction.SetPartition.Elementary  open SetIndexedCumulants
theorem sum_parts_image {E β : Type} {M : Type*} [Fintype E] [DecidableEq E] [DecidableEq β] [AddCommMonoid M] (f : E ↪ β) (T : Finset β) (hT : Finset.univ.map f = T) (F : Finset (Finset β) → M) : ∑ π : Partitions (Finset.univ : Finset E), F (π.parts.image (Finset.map f)) = ∑ ρ : Partitions T, F ρ.parts := by subst T; exact Fintype.sum_bijective _ (finpartitionMap_bijective f) _ _ fun _ => rfl
