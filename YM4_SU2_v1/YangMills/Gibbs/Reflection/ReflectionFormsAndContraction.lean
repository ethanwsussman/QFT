import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
import YangMills.Gibbs.Reflection.LatticeScalarProducts
noncomputable section
open scoped ComplexOrder ComplexConjugate
open Filter MeasureTheory Topology

namespace YangMills.Construction.ReflectionPositivity.LimitContraction
def twiceTimeShift (t : ℝ) : InfiniteLattice.AmbientSpace := (2 * t) • LatticeConventions.basisVector TimeAxis.timeIdx
def ContractionBound : Prop := ∀ (D : AxisMirror.MirrorData) (T : LimitConventions.ApproxTriple D.L)
    (σ : SeparatedTuples.TupleFunctional),
    σ.IsAdmissiblyContinuous → LimitConventions.ApproxTriple.IsReflPos T →
    LimitConventions.ApproxTriple.ConvergesTo T σ.toFun → ∀ (Z : TupleForm.PositiveSpan) (t : ℝ), 0 ≤ t →
      (TupleForm.reflectedCorrelation σ Z (twiceTimeShift t)).im = 0 ∧ (TupleForm.reflectionForm σ Z Z).im = 0 ∧
      0 ≤ (TupleForm.reflectedCorrelation σ Z (twiceTimeShift t)).re ∧
      (TupleForm.reflectedCorrelation σ Z (twiceTimeShift t)).re ≤ (TupleForm.reflectionForm σ Z Z).re
end YangMills.Construction.ReflectionPositivity.LimitContraction

namespace YangMills.Construction.ReflectionPositivity.LimitSymmetries
open ReflectionPositivity.AxisMirror (MirrorData)
open LimitConventions (ApproxTriple)
open Mirrors (ReflectingHyperplane)
open SeparatedTuples (TupleFunctional SepTuple)
def HasSymmetriesAndMirrors (σ : TupleFunctional) : Prop := σ.IsPermInvariant ∧
    ((∀ v, σ.IsInvariant (SeparatedTuples.translate v)) ∧ ∀ f : PeriodicLattice.SignedFrame,
    σ.IsInvariant f.actOnVector) ∧ ∀ H : ReflectingHyperplane, H.offset = 0 → ∀ {ι : Type}
    [Fintype ι] (X : ι → SepTuple), (∀ b, X b ∈ SeparatedTuples.supportedIn H.positiveSide) → ∀ c : ι → ℂ,
    0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (σ (SepTuple.juxt (SeparatedTuples.push H.reflect (X b)) (X b')) : ℂ)
def LimitHasSymmetries : Prop := ∀ (D : MirrorData) (T : ApproxTriple D.L) (σ : TupleFunctional),
    σ.IsAdmissiblyContinuous → ApproxTriple.IsReflPos T → ApproxTriple.ConvergesTo T σ → HasSymmetriesAndMirrors σ
end YangMills.Construction.ReflectionPositivity.LimitSymmetries

namespace YangMills.Construction.ReflectionPositivity.LimitContraction
open YangMills.Construction.ReflectionPositivity.AxisMirror (MirrorData)
open YangMills.Construction.ReflectionPositivity.TupleForm (PositiveSpan reflectedCorrelation
  reflectionForm reflectConj)
open YangMills.Construction.InfiniteLattice (GaugeField LatticePoint AmbientSpace refinedSpacing
  latticeSubgroup axisStep)
open YangMills.Construction.LimitConventions (ApproxTriple)
open YangMills.Construction.ReflectionPositivity.LatticeScalarProduct (AdicLimitFormula
  LatticeRepresentatives SupportedAbove latticeExpectation conjReflMulShift meshAt)
open YangMills.Construction.LatticeConventions (Spacing timeAxis basisVector)
open YangMills.Construction.LatticeConventions.SiteFrame (siteForm upperSpace)
open YangMills.Construction.PeriodicLattice (adicGridPoints)
open YangMills.Construction.SeparatedTuples (FormalSpan TupleFunctional SepTuple push pushSpan basisVec)
theorem reflectedCorrelation_zero (σ : TupleFunctional) (Z : PositiveSpan) :
    reflectedCorrelation σ Z 0 = reflectionForm σ Z Z := by
  simp only [reflectedCorrelation, reflectionForm, LatticeScalarProduct.pushSpan_translate_zero]
open LatticeScalarProduct (grid_of_mem mem_of_basis_step exists_time_steps
  integral_conjReflMulShift_eq_reflectedCorrelation)
theorem timeComponent_smul_basisVector (r : ℝ) :
    TimeAxis.timeComponent (r • basisVector TimeAxis.timeIdx) = r := by simp [TimeAxis.timeComponent, basisVector]
theorem integral_conjReflMulShift_zero_eq_siteForm (a : Spacing)
    (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν] (F : upperSpace a timeAxis) :
    ∫ U, conjReflMulShift a F.1 F.1 0 U ∂ν = siteForm a timeAxis ν F F := by
  have hv : (0 : AmbientSpace) ∈ latticeSubgroup (a : ℝ) := zero_mem _
  unfold conjReflMulShift siteForm; rw [dif_pos hv]
  simp only [show (⟨0, hv⟩ : LatticePoint (a : ℝ)) = 0 from rfl, InfiniteLattice.shift_actOn_zero]; rfl
theorem contraction_of_mem_adicGridPoints (hOne : LatticeConventions.ReflectionPositiveStates.Statement)
    (D : MirrorData) (T : ApproxTriple D.L) (σ : TupleFunctional)
    (hRP : ApproxTriple.IsReflPos T) (Z : PositiveSpan) {δ : ℝ} (hδ : 0 < δ) (hrep : LatticeRepresentatives D T Z Z δ)
    (hadic : AdicLimitFormula D T σ Z Z) {s : ℝ} (hs : s ∈ adicGridPoints D.L) (hs0 : 0 ≤ s) :
    reflectedCorrelation σ Z (twiceTimeShift s) ∈ Set.Icc 0 (reflectedCorrelation σ Z 0) := by
  have htime := mem_of_basis_step s TimeAxis.timeIdx
  have h1 := hadic _ (grid_of_mem hs htime) (by rw [timeComponent_smul_basisVector]; exact hs0)
  have h2 := hadic (twiceTimeShift s)
    (grid_of_mem hs (by rw [twiceTimeShift, mul_smul, two_smul]; exact add_mem htime htime))
    (by rw [twiceTimeShift, timeComponent_smul_basisVector]; positivity)
  have h0 := hadic 0 (fun _ => LatticeScalarProduct.zero_mem_adicGridPoints _) (by simp [TimeAxis.timeComponent])
  have hev : ∀ᶠ j in atTop, latticeExpectation D T Z.1 Z.1 (twiceTimeShift s) j ∈
      Set.Icc 0 (latticeExpectation D T Z.1 Z.1 0 j) := by
    filter_upwards [h1.1, LatticeScalarProduct.eventually_refinedSpacing_le D.isAdmissible.two_le T hδ] with j hj hjδ
    have ha := hRP j; have hZmem := (hrep j hjδ).1
    obtain ⟨m, -, hw⟩ := exists_time_steps hs0 (meshAt D T j).2 hj
    have heven := (hOne (meshAt D T j) (T.state j) ha.1 ha.2).2.1 ⟨_, hZmem⟩ m
    have e2 : latticeExpectation D T Z.1 Z.1 (twiceTimeShift s) j = _ :=
      integral_conjReflMulShift_eq_reflectedCorrelation (meshAt D T j) (T.state j) _ _ _ hw
    have e0 : latticeExpectation D T Z.1 Z.1 0 j = _ :=
      integral_conjReflMulShift_zero_eq_siteForm (meshAt D T j) (T.state j) ⟨_, hZmem⟩
    rw [e2, e0]; obtain ⟨hi, hi₀, hpos, hle⟩ := heven
    exact ⟨Complex.le_def.mpr ⟨hpos, hi.symm⟩, Complex.le_def.mpr ⟨hle, hi.trans hi₀.symm⟩⟩
  exact ⟨ge_of_tendsto h2.2 (hev.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto h2.2 h0.2 (hev.mono fun _ h => h.2)⟩
end YangMills.Construction.ReflectionPositivity.LimitContraction

namespace YangMills.Construction.ReflectionPositivity.FormProperties
open SeparatedTuples TupleForm HilbertSpaceBasics
open InfiniteLattice (AmbientSpace)
open Mirrors (axialHyperplane)
open Classical in
def shiftedSpan (v : AmbientSpace) (F : PositiveSpan) : PositiveSpan :=
  if h : pushSpan (translate v) F.1 ∈ spanIn TimeAxis.upperHalfSpace then
    ⟨pushSpan (translate v) F.1, h⟩
  else 0
def lowerHalfSpace : Set AmbientSpace := {x | TimeAxis.timeComponent x < 0}
theorem disjoint_lowerHalfSpace_upperHalfSpace : Disjoint lowerHalfSpace TimeAxis.upperHalfSpace :=
  Set.disjoint_left.2 fun x hxl hxu =>
    lt_asymm (show TimeAxis.timeComponent x < 0 from hxl) (show 0 < TimeAxis.timeComponent x from hxu)
theorem axialHyperplane_reflect_eq : (axialHyperplane TimeAxis.timeIdx 0).reflect = TimeAxis.timeReflection :=
  Mirrors.timeReflection_eq_axialReflection.symm
theorem axialHyperplane_positiveSide_eq : (axialHyperplane TimeAxis.timeIdx 0).positiveSide = TimeAxis.upperHalfSpace :=
  Mirrors.upperHalfSpace_eq_positiveSide.symm
theorem isEuclidIsometry_timeReflection : IsEuclidIsometry TimeAxis.timeReflection := fun x y => by
  simp [TorusMetric.euclidNormVec, TimeAxis.timeReflection, Fin.sum_univ_four]; ring_nf
theorem timeReflection_comp_translate (a : AmbientSpace) : TimeAxis.timeReflection ∘ SeparatedTuples.translate a =
      SeparatedTuples.translate (TimeAxis.timeReflection a) ∘ TimeAxis.timeReflection := funext fun x => funext fun i => by
  fin_cases i <;> simp [TimeAxis.timeReflection, SeparatedTuples.translate]
  ring
theorem timeComponent_add (a b : AmbientSpace) :
    TimeAxis.timeComponent (a + b) = TimeAxis.timeComponent a + TimeAxis.timeComponent b := rfl
theorem timeComponent_smul_coordVec (t : ℝ) :
    TimeAxis.timeComponent (t • PeriodicLattice.coordVec TimeAxis.timeIdx) = t := LimitContraction.timeComponent_smul_basisVector t
theorem timeReflection_smul_coordVec (t : ℝ) : TimeAxis.timeReflection (t • PeriodicLattice.coordVec TimeAxis.timeIdx) =
      -(t • PeriodicLattice.coordVec TimeAxis.timeIdx) := funext fun i => by
  fin_cases i <;>
    simp [TimeAxis.timeReflection, PeriodicLattice.coordVec, TimeAxis.timeIdx]
theorem timeReflection_of_isPurelySpatial {v : AmbientSpace} (hv : TimeAxis.IsPurelySpatial v) :
    TimeAxis.timeReflection v = v := by
  have h3 : v 3 = 0 := hv
  funext i
  fin_cases i <;> simp [TimeAxis.timeReflection, h3]
theorem coe_spanBasisIn (U : Set AmbientSpace) (X : supportedIn U) :
    ((spanBasisIn U X : spanIn U) : FormalSpan) = basisVec X.1 := congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_basisVec U) X)
theorem spanExtension_basisVec (σ : TupleFunctional) (X : SepTuple) : σ.spanExtension (basisVec X) = (σ X : ℂ) :=
  linearExtend_basisVec _ X
alias pushSpan_basisVec := _root_.YangMills.Construction.ReflectionPositivity.LatticeScalarProduct.pushSpan_basisVec
variable (σ : TupleFunctional)
/-- Expanding the two formal sums once gives both positivity at zero and
continuity under translation, with exactly the same tuple entries. -/
private theorem pairing_sum (A B : FormalSpan) (v : AmbientSpace) : σ.spanExtension (formalMul
    (pushSpan TimeAxis.timeReflection (conjugation A)) (pushSpan (translate v) B)) = ∑ X ∈ A.support, ∑ Y ∈ B.support,
    conj (A X) * B Y * (σ (SepTuple.juxt (push TimeAxis.timeReflection X) (push (translate v) Y)) : ℂ) := by
  conv_lhs => rw [formalSpan_eq_sum A, formalSpan_eq_sum B, conjugation_sum,
    LatticeScalarProduct.pushSpan_sum, LatticeScalarProduct.pushSpan_sum, formalMul_sum]
  simp only [map_sum, map_smul, spanExtension_basisVec, smul_eq_mul]

theorem reflectionForm_self_nonneg (h : σ.IsReflectionPositive (axialHyperplane TimeAxis.timeIdx 0))
    (F : PositiveSpan) : 0 ≤ reflectionForm σ F F := by
  classical
  let I := F.1.support
  have he := pairing_sum σ F.1 F.1 0; rw [LatticeScalarProduct.pushSpan_translate_zero] at he
  unfold reflectionForm reflectConj; rw [he]
  by_cases hI : I.Nonempty
  · let e := I.equivFin.symm
    have hs (f : SepTuple → ℂ) : ∑ X ∈ F.1.support, f X = ∑ b, f (e b).1 := by
      rw [← Finset.sum_coe_sort F.1.support f]; exact (e.sum_comp (fun x => f x.1)).symm
    have hp := h I.card (Finset.card_pos.mpr hI) (fun b => (e b).1) (fun b => axialHyperplane_positiveSide_eq.symm ▸
        LatticeScalarProduct.mem_supportedIn_of_mem_support F.2 _ (e b).2) (fun b => F.1 (e b).1)
    rw [axialHyperplane_reflect_eq] at hp
    simp_rw [LatticeScalarProduct.push_translate_zero, hs]; exact hp
  · simp [show F.1.support = ∅ from Finset.not_nonempty_iff_eq_empty.mp hI]
theorem isPosSemidef_reflectionForm (h : σ.IsReflectionPositive (axialHyperplane TimeAxis.timeIdx 0)) :
    IsPosSemidef (reflectionForm σ) :=
  { toIsSesquilinear := isSesquilinear_reflectionForm σ, nonneg := reflectionForm_self_nonneg σ h }
theorem juxt_nil (X : SepTuple) : SepTuple.juxt X SepTuple.nil = X := by
  have h : SepTuple.Composable X SepTuple.nil := fun f _ g hg => by simp [SepTuple.nil] at hg
  exact Subtype.ext (by rw [SepTuple.juxt_val h]; simp [SepTuple.nil])
theorem nil_juxt (X : SepTuple) : SepTuple.juxt SepTuple.nil X = X := by
  have h : SepTuple.Composable SepTuple.nil X := fun f hf g _ => by simp [SepTuple.nil] at hf
  exact Subtype.ext (by rw [SepTuple.juxt_val h]; simp [SepTuple.nil])
theorem reflectionForm_spanBasisIn (X Y : supportedIn TimeAxis.upperHalfSpace) :
    reflectionForm σ (spanBasisIn TimeAxis.upperHalfSpace X) (spanBasisIn TimeAxis.upperHalfSpace Y) =
      (σ (SepTuple.juxt (push TimeAxis.timeReflection X.1) Y.1) : ℂ) := by
  simp only [reflectionForm, reflectConj, coe_spanBasisIn, conjugation_basisVec, pushSpan_basisVec,
    formalMul_basisVec, spanExtension_basisVec]
section Shifts
variable (hPush : BasicFacts.PushSpanProperties)
include hPush
theorem pushSpan_translate_mem {v : AmbientSpace} (hv : 0 ≤ TimeAxis.timeComponent v) {G : FormalSpan}
    (hG : G ∈ spanIn TimeAxis.upperHalfSpace) : pushSpan (translate v) G ∈ spanIn TimeAxis.upperHalfSpace := by
  refine (Submodule.span_le (p := (spanIn TimeAxis.upperHalfSpace).comap (pushSpan (translate v)))).2 ?_ hG
  rintro _ ⟨X, rfl⟩
  change pushSpan (translate v) (basisVec X.1) ∈ spanIn TimeAxis.upperHalfSpace; rw [pushSpan_basisVec]
  exact Submodule.subset_span ⟨⟨_, PositiveTranslates.push_translate_mem_supportedIn hPush hv X.2⟩, rfl⟩
theorem coe_shiftedSpan {v : AmbientSpace} (hv : 0 ≤ TimeAxis.timeComponent v) (F : PositiveSpan) :
    (shiftedSpan v F).1 = pushSpan (translate v) F.1 := by
  rw [shiftedSpan, dite_eq_left (pushSpan_translate_mem hPush hv F.2)]
theorem reflectConj_shiftedSpan {a : AmbientSpace} (ha : 0 ≤ TimeAxis.timeComponent a) (F : PositiveSpan) :
    reflectConj (shiftedSpan a F) = pushSpan (translate (TimeAxis.timeReflection a)) (reflectConj F) := by
  unfold reflectConj; rw [coe_shiftedSpan hPush ha]
  have hτ := isEuclidIsometry_translate a
  have hτ' := isEuclidIsometry_translate (TimeAxis.timeReflection a)
  have hθ := isEuclidIsometry_timeReflection
  rw [(hPush _ _ hτ hτ 0 0 F.1).2.2.2.1, ← (hPush _ _ hθ hτ 0 0 (conjugation F.1)).1,
    timeReflection_comp_translate, (hPush _ _ hτ' hθ 0 0 (conjugation F.1)).1]
theorem shiftedSpan_shiftedSpan {a b : AmbientSpace} (ha : 0 ≤ TimeAxis.timeComponent a) (hb : 0 ≤
    TimeAxis.timeComponent b) (F : PositiveSpan) : shiftedSpan a (shiftedSpan b F) = shiftedSpan (a + b) F := by
  have hab : 0 ≤ TimeAxis.timeComponent (a + b) := le_of_le_of_eq (by linarith) (timeComponent_add _ _).symm
  apply Subtype.ext; have hτ := isEuclidIsometry_translate a
  rw [coe_shiftedSpan hPush ha, coe_shiftedSpan hPush hb, coe_shiftedSpan hPush hab, (hPush _ _ hτ hτ a b F.1).2.1]
variable {σ}
omit hPush in
theorem spanExtension_pushSpan_translate (hI : σ.IsTranslateInvariant) (w : AmbientSpace) (G : FormalSpan) :
    σ.spanExtension (pushSpan (translate w) G) = σ.spanExtension G := by
  rw [formalSpan_eq_sum G]
  have ht (X : SepTuple) := hI w X; simp only [map_sum, map_smul, pushSpan_basisVec, spanExtension_basisVec, ht]
theorem spanExtension_formalMul_translate (hI : σ.IsTranslateInvariant) (u : AmbientSpace)
    (F : PositiveSpan) (G : FormalSpan) : σ.spanExtension (formalMul (pushSpan (translate u) (reflectConj F))
    (pushSpan (translate u) G)) = σ.spanExtension (formalMul (reflectConj F) G) := by
  have hτ := isEuclidIsometry_translate u
  rw [(hPush _ _ hτ hτ 0 0 0).2.2.2.2.2, spanExtension_pushSpan_translate hI]
theorem reflectionForm_shiftedSpan_right (hI : σ.IsTranslateInvariant) {t : ℝ} (ht : 0 ≤ t) (F F' : PositiveSpan) :
    reflectionForm σ F (shiftedSpan (t • PeriodicLattice.coordVec TimeAxis.timeIdx) F') =
      reflectionForm σ (shiftedSpan (t • PeriodicLattice.coordVec TimeAxis.timeIdx) F) F' := by
  set w : AmbientSpace := t • PeriodicLattice.coordVec TimeAxis.timeIdx with hw
  have hwt : 0 ≤ TimeAxis.timeComponent w := by rwa [hw, timeComponent_smul_coordVec]
  have hτ := isEuclidIsometry_translate (-w)
  have hback : pushSpan (translate (-w)) (pushSpan (translate w) F'.1) = F'.1 := by
    rw [(hPush _ _ hτ hτ (-w) w F'.1).2.1, neg_add_cancel, (hPush _ _ hτ hτ 0 0 F'.1).2.2.1]
  unfold reflectionForm
  rw [reflectConj_shiftedSpan hPush hwt, timeReflection_smul_coordVec t, coe_shiftedSpan hPush hwt F',
    ← spanExtension_formalMul_translate hPush hI (-w) F (pushSpan (translate w) F'.1), hback]
theorem reflectionForm_shiftedSpan_spatial (hI : σ.IsTranslateInvariant) {v : AmbientSpace}
    (hv : TimeAxis.IsPurelySpatial v) (F F' : PositiveSpan) :
    reflectionForm σ (shiftedSpan v F) (shiftedSpan v F') = reflectionForm σ F F' := by
  have hvt : 0 ≤ TimeAxis.timeComponent v := le_of_eq (Eq.symm hv); unfold reflectionForm
  rw [reflectConj_shiftedSpan hPush hvt, timeReflection_of_isPurelySpatial hv, coe_shiftedSpan hPush hvt,
    spanExtension_formalMul_translate hPush hI v F F'.1]
theorem reflectedCorrelation_two_mul (hI : σ.IsTranslateInvariant) {t : ℝ} (ht : 0 ≤ t) (F : PositiveSpan) :
    reflectedCorrelation σ F ((2 * t) • PeriodicLattice.coordVec TimeAxis.timeIdx) =
      reflectionForm σ (shiftedSpan (t • PeriodicLattice.coordVec TimeAxis.timeIdx) F)
        (shiftedSpan (t • PeriodicLattice.coordVec TimeAxis.timeIdx) F) := by
  have hwt : 0 ≤ TimeAxis.timeComponent (t • PeriodicLattice.coordVec TimeAxis.timeIdx) := by
    rwa [timeComponent_smul_coordVec]
  rw [← reflectionForm_shiftedSpan_right hPush hI ht, shiftedSpan_shiftedSpan hPush hwt hwt,
    ← add_smul, ← two_mul, reflectedCorrelation, reflectionForm]
  rw [coe_shiftedSpan hPush (v := (2 * t) • PeriodicLattice.coordVec TimeAxis.timeIdx)
    (by rw [timeComponent_smul_coordVec]; positivity)]
end Shifts
section Continuity
variable {σ}
variable (hPush : BasicFacts.PushSpanProperties) (hRefl : BasicFacts.ReflectedJuxtapositionAtHyperplane)
variable (hMove : MovingTests.TranslatesTendsto)
include hPush hRefl hMove
theorem continuousAt_juxt_value (hσ : σ.IsAdmissiblyContinuous) {X Y : SepTuple}
    (hX : X ∈ supportedIn TimeAxis.upperHalfSpace) (hY : Y ∈ supportedIn TimeAxis.upperHalfSpace)
    {v : AmbientSpace} (hv : 0 ≤ TimeAxis.timeComponent v) : ContinuousAt (fun w : AmbientSpace =>
    σ (SepTuple.juxt (push TimeAxis.timeReflection X) (push (SeparatedTuples.translate w) Y))) v := by
  have hY' := PositiveTranslates.push_translate_mem_supportedIn hPush hv hY
  have hdef : SepTuple.Composable (push TimeAxis.timeReflection X) (push (translate v) Y) := by
    have h := (hRefl (axialHyperplane TimeAxis.timeIdx 0) X (push (translate v) Y)
      (by rwa [axialHyperplane_positiveSide_eq]) (by rwa [axialHyperplane_positiveSide_eq])).2
    rwa [axialHyperplane_reflect_eq] at h
  refine tendsto_of_seq_tendsto fun w hw => ?_
  obtain ⟨r₀, hconv⟩ := hMove Y w v hw _ hdef; exact hσ r₀ _ _ hconv
theorem continuousOn_spanExtension_value (hσ : σ.IsAdmissiblyContinuous)
    {A : FormalSpan} (hA : A ∈ spanIn TimeAxis.upperHalfSpace) :
    ∀ {B : FormalSpan}, B ∈ spanIn TimeAxis.upperHalfSpace →
      ContinuousOn (fun v : AmbientSpace => σ.spanExtension (formalMul
        (pushSpan TimeAxis.timeReflection (conjugation A))
        (pushSpan (translate v) B))) {v | 0 ≤ TimeAxis.timeComponent v} := by
  intro B hB; simp_rw [pairing_sum]
  refine continuousOn_finsetSum _ fun X hX => continuousOn_finsetSum _ fun Y hY => continuousOn_const.mul ?_
  exact @fun v hv => (Complex.continuous_ofReal.continuousAt.comp (continuousAt_juxt_value hPush hRefl hMove hσ
      (LatticeScalarProduct.mem_supportedIn_of_mem_support hA X hX)
      (LatticeScalarProduct.mem_supportedIn_of_mem_support hB Y hY) hv)).continuousWithinAt
end Continuity
end YangMills.Construction.ReflectionPositivity.FormProperties
