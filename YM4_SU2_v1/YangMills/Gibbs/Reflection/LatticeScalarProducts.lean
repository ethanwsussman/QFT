import YangMills.Gibbs.Fields.ReflectionPicturesAndSpectralMeasures
import YangMills.Gibbs.Reflection.FormOfAFunctionalOnSeparatedTuples
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentatives
noncomputable section
open Filter Function Topology
open scoped Matrix
open MeasureTheory
open scoped ComplexOrder InnerProductSpace

namespace YangMills.Construction.SeparatedTuples
open InfiniteLattice (AmbientSpace)
open Mirrors (ReflectingHyperplane)
namespace BasicFacts
def ReflectedJuxtapositionAtHyperplane : Prop := ∀ (H : ReflectingHyperplane) (X Y : SepTuple),
    X ∈ supportedIn H.positiveSide → Y ∈ supportedIn H.positiveSide →
    (∀ f ∈ (push H.reflect X).1, tsupport f ⊆ {x | H.normalVec ⬝ᵥ x < H.offset}) ∧
    SepTuple.Composable (push H.reflect X) Y
def PushSpanProperties : Prop := ∀ r s : AmbientSpace → AmbientSpace, IsEuclidIsometry r → IsEuclidIsometry s →
    ∀ (v w : AmbientSpace) (F : FormalSpan), pushSpan (r ∘ s) F = pushSpan r (pushSpan s F) ∧ pushSpan (translate v)
    (pushSpan (translate w) F) = pushSpan (translate (v + w)) F ∧ pushSpan (translate 0) F = F ∧ conjugation
    (pushSpan r F) = pushSpan r (conjugation F) ∧ (∀ U V : Set AmbientSpace, r '' U ⊆ V → Set.MapsTo (push r)
    (supportedIn U) (supportedIn V)) ∧ ∀ G G', formalMul (pushSpan r G) (pushSpan r G') = pushSpan r (formalMul G G')
def MainFacts : Prop := ReflectedJuxtapositionAtHyperplane ∧ PushSpanProperties
end BasicFacts
end YangMills.Construction.SeparatedTuples

namespace YangMills.Construction.ReflectionPositivity.LatticeScalarProduct
open YangMills.Construction.ReflectionPositivity.AxisMirror (MirrorData)
open YangMills.Construction.ReflectionPositivity.TupleForm (PositiveSpan reflectionForm reflectConj)
open YangMills.Construction.InfiniteLattice (GaugeField AmbientSpace refinedSpacing latticeSubgroup)
open YangMills.Construction.LimitConventions (ApproxTriple)
open YangMills.Construction.LatticeConventions (Spacing conjFun timeAxis)
open YangMills.Construction.LatticeConventions.SiteFrame (upperSpace timeReflection)
open YangMills.Construction.SeparatedTuples (FormalSpan TupleFunctional SepTuple push pushSpan formalMul)
section SingleLattice
variable (a : Spacing)
def conjReflMulShift (F G : GaugeField (a : ℝ) → ℂ) (v : AmbientSpace) : GaugeField (a : ℝ) → ℂ :=
  open Classical in
  if hv : v ∈ latticeSubgroup (a : ℝ) then
    fun U => conjFun ((timeReflection a).actOn F) U * (InfiniteLattice.shift ⟨v, hv⟩).actOn G U
  else 0
end SingleLattice
abbrev meshOf (D : MirrorData) (K : ℕ+) : Spacing :=
  ⟨refinedSpacing D.L K, by
    have hL : (0 : ℝ) < (D.L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) D.isAdmissible.2 : 0 < D.L)
    exact zpow_pos hL _⟩
section Approximating
variable (D : MirrorData) (T : ApproxTriple D.L)
abbrev meshAt (j : ℕ+) : Spacing := meshOf D (T.cutoff j)
def latticeExpectation (Z W : FormalSpan) (v : AmbientSpace) (j : ℕ+) : ℂ :=
  ∫ U, conjReflMulShift (meshAt D T j) (T.spanRep j Z) (T.spanRep j W) v U ∂T.state j
end Approximating
def SupportedAbove (δ : ℝ) (Z : FormalSpan) : Prop :=
  ∀ X ∈ Z.support, ∀ f ∈ X.1, tsupport f ⊆ {x | 2 * δ ≤ TimeAxis.timeComponent x}
def reflMulShift (Z : PositiveSpan) (W : FormalSpan) (v : AmbientSpace) : FormalSpan :=
  formalMul (reflectConj Z) (pushSpan (SeparatedTuples.translate v) W)
def ReflMulShiftComposable (Z W : FormalSpan) (v : AmbientSpace) : Prop := ∀ X ∈ Z.support, ∀ Y ∈
    W.support, SepTuple.Composable (push TimeAxis.timeReflection X) (push (SeparatedTuples.translate v) Y)
def LatticeRepresentatives (D : MirrorData) (T : ApproxTriple D.L) (Z W : PositiveSpan) (δ : ℝ) : Prop :=
  ∀ j, refinedSpacing D.L (T.cutoff j) ≤ δ → T.spanRep j Z.1 ∈ upperSpace (meshAt D T j) timeAxis ∧
    T.spanRep j W.1 ∈ upperSpace (meshAt D T j) timeAxis ∧
    ∀ v ∈ latticeSubgroup (refinedSpacing D.L (T.cutoff j)), 0 ≤ TimeAxis.timeComponent v →
      ReflMulShiftComposable Z.1 W.1 v ∧ conjReflMulShift (meshAt D T j) (T.spanRep j Z.1)
          (T.spanRep j W.1) v =
        T.spanRep j (reflMulShift Z W.1 v)
def AdicLimitFormula (D : MirrorData) (T : ApproxTriple D.L) (σ : TupleFunctional) (Z W : PositiveSpan) : Prop :=
  ∀ v : AmbientSpace, (∀ μ, v μ ∈ PeriodicLattice.adicGridPoints D.L) → 0 ≤ TimeAxis.timeComponent v →
    (∀ᶠ j in atTop, ∀ μ, ∃ m : ℤ, v μ / refinedSpacing D.L (T.cutoff j) = m) ∧
    Tendsto (latticeExpectation D T Z.1 W.1 v) atTop (𝓝 (σ.spanExtension (reflMulShift Z W.1 v)))
def LatticeFormula : Prop := ∀ (D : MirrorData) (T : ApproxTriple D.L) (σ : TupleFunctional), T.ConvergesTo σ →
    ∀ Z W : PositiveSpan, (∃ δ : ℝ, 0 < δ ∧ SupportedAbove δ Z.1 ∧ SupportedAbove δ W.1) ∧ ∀ δ : ℝ, 0 <
    δ → SupportedAbove δ Z.1 → SupportedAbove δ W.1 → LatticeRepresentatives D T Z W δ ∧ AdicLimitFormula D T σ Z W
open InfiniteLattice (LatticePoint axisStep)
open LatticeConventions (basisVector)
open PeriodicLattice (adicGridPoints)
theorem grid_of_mem {L : ℕ} {s : ℝ} (hs : s ∈ adicGridPoints L) {v : AmbientSpace}
    (hv : v ∈ latticeSubgroup s) (μ) : v μ ∈ adicGridPoints L := by
  obtain ⟨m, hm⟩ := hv
  obtain ⟨k, n, rfl⟩ := (PeriodicLattice.mem_adicGridPoints_iff L s).1 hs; rw [hm μ]
  exact (PeriodicLattice.mem_adicGridPoints_iff L _).2 ⟨k, m μ * n, by push_cast; ring⟩
theorem mem_of_basis_step (s : ℝ) (μ : Fin 4) : s • basisVector μ ∈ latticeSubgroup s := by
  simpa only [LatticeConventions.SiteFrame.smul_basisVector_eq_axisStep] using! (axisStep s μ).2
theorem coe_nsmul_axisStep (a : ℝ) (k : ℕ) (μ : Fin 4) : ((k • axisStep a μ : LatticePoint a) : AmbientSpace) =
      ((k : ℝ) * a) • (Pi.single μ (1 : ℝ) : AmbientSpace) := by
  rw [AddSubgroup.coe_nsmul, mul_smul, Nat.cast_smul_eq_nsmul, ← Pi.single_smul, smul_eq_mul, mul_one]; rfl
theorem exists_time_steps {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (h : ∀ μ, ∃ n : ℤ, (s • basisVector TimeAxis.timeIdx) μ / a = n) : ∃ k : ℕ, s = (k : ℝ) * a ∧
    (((2 * k) • axisStep a timeAxis : LatticePoint a) : AmbientSpace) = (2 * s) • basisVector TimeAxis.timeIdx := by
  obtain ⟨n, hn⟩ := h TimeAxis.timeIdx; simp [basisVector] at hn
  have hn0 : 0 ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by rw [← hn]; exact div_nonneg hs ha.le)
  lift n to ℕ using hn0 with k
  have hsk : s = (k : ℝ) * a := by simpa using (div_eq_iff ha.ne').mp hn
  refine ⟨k, hsk, ?_⟩
  rw [coe_nsmul_axisStep, hsk, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]; rfl
theorem integral_conjReflMulShift_eq_reflectedCorrelation (a : Spacing) (ν : Measure (GaugeField (a : ℝ)))
    (F : GaugeField (a : ℝ) → ℂ) (v : AmbientSpace) (w : LatticePoint (a : ℝ)) (hw : (w : AmbientSpace) = v) :
    ∫ U, conjReflMulShift a F F v U ∂ν = LatticeConventions.SiteFrame.reflectedCorrelation a timeAxis ν F w := by
  subst hw; have hv : (w : AmbientSpace) ∈ latticeSubgroup (a : ℝ) := w.2
  unfold conjReflMulShift LatticeConventions.SiteFrame.reflectedCorrelation
    LatticeConventions.SiteFrame.reflectedCorrelationFun
  rw [dif_pos hv]; rfl
end YangMills.Construction.ReflectionPositivity.LatticeScalarProduct

namespace YangMills.Construction.ReflectionPositivity.LimitSymmetryArgument
open InfiniteLattice (refinedSpacing)
open LimitConventions (ApproxTriple)
variable {L : ℕ}
theorem refinedSpacing_eq_inv_pow (K : ℕ) : refinedSpacing L K = ((L : ℝ) ^ K)⁻¹ := by
  simp [refinedSpacing, PeriodicLattice.meshSize]
theorem refinedSpacing_pos (hL : 1 < L) (K : ℕ) : 0 < refinedSpacing L K := by
  have h : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  exact lt_of_lt_of_eq (inv_pos.mpr (pow_pos h K)) (refinedSpacing_eq_inv_pow _).symm
theorem tendsto_refinedSpacing_zero (hL : 1 < L) : Tendsto (fun K : ℕ => refinedSpacing L K) atTop (𝓝 0) := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  simp_rw [refinedSpacing_eq_inv_pow]; exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt h)
theorem exists_refinedSpacing_eq_int_mul (hL : 1 < L) {k K : ℕ} (h : k ≤ K) :
    ∃ q : ℤ, refinedSpacing L k = (q : ℝ) * refinedSpacing L K := ⟨(L : ℤ) ^ (K - k), by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [refinedSpacing_eq_inv_pow, Nat.add_sub_cancel_left]; push_cast; rw [pow_add]
  field_simp⟩
variable (T : ApproxTriple L)
theorem tendsto_scale_coe : Tendsto (fun j => (T.cutoff j : ℕ)) atTop atTop :=
  tendsto_PNat_val_atTop_atTop.comp T.tendsto_cutoff
theorem tendsto_refinedSpacing_scale (hL : 1 < L) : Tendsto (fun j => refinedSpacing L (T.cutoff j)) atTop (𝓝 0) :=
  (tendsto_refinedSpacing_zero hL).comp (tendsto_scale_coe T)
theorem eventually_int_mul_refinedSpacing_scale (hL : 1 < L) {k : ℕ} {c : ℝ} (hc : ∃ q : ℤ,
    c = (q : ℝ) * refinedSpacing L k) : ∀ᶠ j in atTop, ∃ q : ℤ, c = (q : ℝ) * refinedSpacing L (T.cutoff j) := by
  obtain ⟨q, rfl⟩ := hc
  filter_upwards [(tendsto_scale_coe T).eventually_ge_atTop k] with j hj
  obtain ⟨p, hp⟩ := exists_refinedSpacing_eq_int_mul hL hj; refine ⟨q * p, ?_⟩; rw [hp]
  push_cast; ring
end YangMills.Construction.ReflectionPositivity.LimitSymmetryArgument
namespace YangMills.Construction.ReflectionPositivity.LatticeScalarProduct
open YangMills.Construction.ReflectionPositivity.AxisMirror (MirrorData)
open YangMills.Construction.ReflectionPositivity.RepresentativeCovariance (RepsLocalized
  RepsCompatible supportHalo)
open YangMills.Construction.ReflectionPositivity.TupleForm (PositiveSpan reflectionForm reflectConj)
open YangMills.Construction.InfiniteLattice (AmbientSpace refinedSpacing latticeSubgroup axisStep)
open YangMills.Construction.LimitConventions (ApproxTriple supDist)
open YangMills.Construction.LatticeConventions (Spacing conjFun supNorm timeAxis)
open YangMills.Construction.LatticeConventions.SiteFrame (upperSpace)
open YangMills.Construction.SeparatedTuples (FormalSpan TupleFunctional SepTuple push pushSpan
  pushList formalMul spanIn conjugation invMap basisVec supportedIn)
theorem mem_supportedIn_of_mem_support {O : Set AmbientSpace} {Z : FormalSpan}
    (hZ : Z ∈ spanIn O) : ∀ X ∈ Z.support, X ∈ supportedIn O := (SeparatedTuples.mem_spanIn_iff_supported O Z).1 hZ
theorem exists_pos_time_lowerBound {K : Set AmbientSpace} (hK : IsCompact K) (hpos : K ⊆ TimeAxis.upperHalfSpace) :
    ∃ δ : ℝ, 0 < δ ∧ K ⊆ {x | 2 * δ ≤ TimeAxis.timeComponent x} := by
  have hc : Continuous TimeAxis.timeComponent := continuous_apply TimeAxis.timeIdx
  obtain ⟨t, ht, h⟩ := hK.exists_forall_le' hc.continuousOn (a := 0) (fun _ hx => hpos hx)
  exact ⟨t / 2, half_pos ht, fun y hy => (mul_div_cancel₀ t two_ne_zero).trans_le (h y hy)⟩
theorem exists_common_margin (Z W : PositiveSpan) : ∃ δ : ℝ, 0 < δ ∧ SupportedAbove δ Z.1 ∧ SupportedAbove δ W.1 := by
  let S (A : PositiveSpan) := ⋃ X ∈ A.1.support, ⋃ f ∈ X.1, tsupport f
  have hc (A) : IsCompact (S A) := A.1.support.isCompact_biUnion fun X _ => SepTuple.isCompact_union_tsupport X
  have hp (A) : S A ⊆ TimeAxis.upperHalfSpace :=
    Set.iUnion₂_subset fun X hX => Set.iUnion₂_subset (mem_supportedIn_of_mem_support A.2 X hX)
  obtain ⟨δ, hδ, h⟩ := exists_pos_time_lowerBound ((hc Z).union (hc W)) (Set.union_subset (hp Z) (hp W))
  refine ⟨δ, hδ, ?_⟩; simpa only [S, Set.union_subset_iff, Set.iUnion₂_subset_iff, SupportedAbove] using h
theorem supportHalo_subset_nonneg_time {a δ : ℝ} (ha : 0 < a) (hδ : a ≤ δ) {X : SepTuple}
    (hX : ∀ f ∈ X.1, tsupport f ⊆ {x | 2 * δ ≤ TimeAxis.timeComponent x}) :
    supportHalo a X ⊆ {x : LatticeConventions.Point | 0 ≤ x timeAxis} := by
  rw [RepresentativeCovariance.supportHalo_eq_cthickening,
    (SepTuple.isCompact_union_tsupport X).cthickening_eq_biUnion_closedBall (half_pos ha).le]
  refine Set.iUnion₂_subset fun y hy => ?_
  obtain ⟨f, hf, hy⟩ := Set.mem_iUnion₂.mp hy; have h1 : 2 * δ ≤ y 3 := hX f hf hy
  intro x hx; change 0 ≤ x 3
  have h2 : ‖x - y‖ ≤ a / 2 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
  have h3 : |x 3 - y 3| ≤ a / 2 := (norm_le_pi_norm (x - y) 3).trans h2; linarith [(abs_le.mp h3).1]
section Representatives
variable {L : ℕ} (T : ApproxTriple L)
theorem spanRep_eq_sum (j : ℕ+) (Z : FormalSpan) :
    T.spanRep j Z = ∑ X ∈ Z.support, Z X • fun U => (T.tupleRep j X U : ℂ) := by
  simp [ApproxTriple.spanRep, SeparatedTuples.linearExtend, Finsupp.linearCombination_apply, Finsupp.sum]
theorem spanRep_basisVec (j : ℕ+) (X : SepTuple) : T.spanRep j (basisVec X) = fun U => (T.tupleRep j X U : ℂ) :=
  SeparatedTuples.linearExtend_basisVec _ X
end Representatives
theorem pushSpan_basisVec (r : AmbientSpace → AmbientSpace) (X : SepTuple) :
    pushSpan r (basisVec X) = basisVec (push r X) := SeparatedTuples.linearExtend_basisVec _ X
theorem conjugation_pushSpan (r : AmbientSpace → AmbientSpace) (Z : FormalSpan) :
    conjugation (pushSpan r Z) = pushSpan r (conjugation Z) := by
  rw [SeparatedTuples.formalSpan_eq_sum Z]
  simp only [map_sum, map_smul, map_smulₛₗ, SeparatedTuples.conjugation_basisVec, pushSpan_basisVec]
theorem pushSpan_sum (r : AmbientSpace → AmbientSpace) (s : Finset SepTuple) (c : SepTuple → ℂ) :
    pushSpan r (∑ X ∈ s, c X • basisVec X) = ∑ X ∈ s, c X • basisVec (push r X) := by
  simp only [map_sum, map_smul, pushSpan_basisVec]
theorem mem_pushList_of_mem_push {r : AmbientSpace → AmbientSpace} {X : SepTuple}
    {f : SeparatedTuples.RealValued} (hf : f ∈ (push r X).1) : f ∈ pushList r X.1 := by
  unfold push at hf; split_ifs at hf with h
  · exact hf
  · simp [SepTuple.nil] at hf
theorem timeReflection_involutive_apply (x : AmbientSpace) :
    TimeAxis.timeReflection (TimeAxis.timeReflection x) = x := funext fun μ => by
  fin_cases μ <;> simp [TimeAxis.timeReflection]
theorem invMap_timeReflection : invMap TimeAxis.timeReflection = TimeAxis.timeReflection := by
  exact Function.invFun_eq_of_injective_of_rightInverse
    (Function.LeftInverse.injective timeReflection_involutive_apply) timeReflection_involutive_apply
theorem continuous_timeReflection : Continuous TimeAxis.timeReflection := continuous_pi fun i => by
  fin_cases i <;> simp [TimeAxis.timeReflection] <;> fun_prop
theorem reflMulShiftComposable_of_nonneg {δ : ℝ} (hδ : 0 < δ) {Z W : FormalSpan}
    (hZ : SupportedAbove δ Z) (hW : SupportedAbove δ W) {v : AmbientSpace}
    (hv : 0 ≤ TimeAxis.timeComponent v) : ReflMulShiftComposable Z W v := fun X hX Y hY f hf h hh => by
  have hf' := mem_pushList_of_mem_push hf
  have hh' := mem_pushList_of_mem_push hh; rw [SeparatedTuples.pushList_translate] at hh'
  simp only [pushList, List.mem_map, invMap_timeReflection] at hf'
  simp only [List.mem_map] at hh'
  obtain ⟨g, hg, rfl⟩ := hf'; obtain ⟨k, hk, rfl⟩ := hh'
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 := hZ X hX g hg (tsupport_comp_subset_preimage g continuous_timeReflection hx)
  have hc : Continuous fun x : AmbientSpace => x - v := by fun_prop
  have h2 := hW Y hY k hk (tsupport_comp_subset_preimage k hc hx')
  simp only [Set.mem_ofPred_eq, TimeAxis.timeComponent, TimeAxis.timeReflection,
    TimeAxis.timeIdx, Pi.sub_apply] at h1 h2 hv
  simp at h1; linarith
theorem siteTimeReflection_toFun_eq (a : Spacing) :
    (LatticeConventions.SiteFrame.timeReflection a).toFun = TimeAxis.timeReflection := by
  rw [LatticeConventions.SiteFrame.timeReflection_toFun]; funext x μ
  fin_cases μ <;>
    simp [LatticeConventions.SiteFrame.siteReflectionMap, TimeAxis.timeReflection, timeAxis,
      LatticeConventions.basisVector]
  ring
section Approximation
variable (D : MirrorData) (T : ApproxTriple D.L)
theorem refinedSpacing_pos (K : ℕ+) : 0 < refinedSpacing D.L K := (meshOf D K).2
theorem spanRep_mem_upperSpace {j : ℕ+} (hC : RepsLocalized T j) {δ : ℝ} (ha : refinedSpacing D.L (T.cutoff j) ≤ δ)
    {Z : FormalSpan} (hZ : SupportedAbove δ Z) : T.spanRep j Z ∈ upperSpace (meshAt D T j) timeAxis := by
  refine (spanRep_eq_sum T j Z).symm ▸ Submodule.sum_mem _ fun X hX => Submodule.smul_mem _ _ ?_
  rw [← SetLike.mem_coe, LatticeConventions.SiteFrame.coe_upperSpace]
  obtain ⟨-, hobs, hb⟩ := hC X
  simp only [InfiniteLattice.localRegionObservables, Set.mem_iUnion]
  refine ⟨supportHalo (refinedSpacing D.L (T.cutoff j)) X, hb, ?_⟩
  rw [Set.inter_eq_right.2 (supportHalo_subset_nonneg_time (refinedSpacing_pos D _) ha (hZ X hX))]; exact hobs
theorem conjReflMulShift_eq_spanRep {j : ℕ+} (hB : RepsCompatible T j) {Z W : PositiveSpan} {v : AmbientSpace}
    (hv : v ∈ latticeSubgroup (refinedSpacing D.L (T.cutoff j))) (hdef : ReflMulShiftComposable Z.1 W.1 v) :
    conjReflMulShift (meshAt D T j) (T.spanRep j Z.1) (T.spanRep j W.1) v = T.spanRep j (reflMulShift Z W.1 v) := by
  obtain ⟨hact, hP, hconj⟩ := hB
  have h1 : conjFun ((LatticeConventions.SiteFrame.timeReflection (meshAt D T j)).actOn
      (T.spanRep j Z.1)) = T.spanRep j (reflectConj Z) := by
    have h := hact (LatticeConventions.SiteFrame.timeReflection (meshAt D T j)) Z.1
    rw [siteTimeReflection_toFun_eq] at h; unfold reflectConj
    rw [← conjugation_pushSpan, ← hconj, ← h]; rfl
  suffices T.spanRep j (reflMulShift Z W.1 v) = T.spanRep j (reflectConj Z) *
      T.spanRep j (pushSpan (SeparatedTuples.translate v) W.1) by
    rw [this, conjReflMulShift, dif_pos hv, h1, hact] <;> rfl
  unfold reflMulShift reflectConj
  rw [SeparatedTuples.formalSpan_eq_sum Z.1, SeparatedTuples.formalSpan_eq_sum W.1,
    SeparatedTuples.conjugation_sum, pushSpan_sum, pushSpan_sum, SeparatedTuples.formalMul_sum]
  simp only [map_sum, map_smul, spanRep_basisVec, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
  rw [hP _ _ (hdef X hX Y hY)]; funext U
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
theorem tendsto_integral_spanRep (hC : ∀ j, RepsLocalized T j) {σ : TupleFunctional} (hσ : T.ConvergesTo σ)
    (C : FormalSpan) : Tendsto (fun j => ∫ U, T.spanRep j C U ∂T.state j) atTop (𝓝 (σ.spanExtension C)) := by
  have heq (j : ℕ+) : ∫ U, T.spanRep j C U ∂T.state j =
      ∑ X ∈ C.support, C X * ((∫ U, T.tupleRep j X U ∂T.state j : ℝ) : ℂ) := by
    rw [spanRep_eq_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun X _ =>
      (InfiniteLattice.IsBoundedObservable.integrable (hC j X).2.1.1 (T.state j)).const_mul _]
    refine Finset.sum_congr rfl fun X _ => ?_; rw [integral_const_mul, integral_complex_ofReal]
  have hs : σ.spanExtension C = ∑ X ∈ C.support, C X * (σ X : ℂ) := by
    simp [TupleFunctional.spanExtension, SeparatedTuples.linearExtend, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [heq]
  rw [hs]; exact tendsto_finsetSum _ fun X _ => ((Complex.continuous_ofReal.tendsto _).comp (hσ X)).const_mul _
end Approximation
theorem eventually_refinedSpacing_le {L : ℕ} (hL : 2 ≤ L) (T : ApproxTriple L) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ j in atTop, refinedSpacing L (T.cutoff j) ≤ δ := by
  exact (LimitSymmetryArgument.tendsto_refinedSpacing_scale T hL).eventually_le_const hδ
section Matrix
variable (D : MirrorData) (T : ApproxTriple D.L)
theorem latticeRepresentatives_and_adicLimitFormula (hCov : RepresentativeCovariance.RepresentativesCovariantAndLocal)
    {σ : TupleFunctional} (hlim : T.ConvergesTo σ)
    (Z W : PositiveSpan) {δ : ℝ} (hδ : 0 < δ) (hZ : SupportedAbove δ Z.1) (hW : SupportedAbove δ W.1) :
    LatticeRepresentatives D T Z W δ ∧ AdicLimitFormula D T σ Z W := by
  have hL := D.isAdmissible; have hL2 := hL.two_le
  have hall := fun j => hCov D.L hL T j
  have hA : LatticeRepresentatives D T Z W δ := fun j ha =>
    ⟨spanRep_mem_upperSpace D T (hall j).2.2.1 ha hZ,
      spanRep_mem_upperSpace D T (hall j).2.2.1 ha hW, fun v hv h0 =>
      ⟨reflMulShiftComposable_of_nonneg hδ hZ hW h0,
        conjReflMulShift_eq_spanRep D T (hall j).2.1 hv (reflMulShiftComposable_of_nonneg hδ hZ hW h0)⟩⟩
  refine ⟨hA, fun v hv h0 => ?_⟩
  have hmul : ∀ᶠ j in atTop, ∀ μ, ∃ n : ℤ, v μ = (n : ℝ) * refinedSpacing D.L (T.cutoff j) :=
    eventually_all.2 fun μ => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hv μ)
      exact LimitSymmetryArgument.eventually_int_mul_refinedSpacing_scale T hL2 (k := k) hk
  refine ⟨?_, (tendsto_integral_spanRep D T (fun j => (hall j).2.2.1) hlim _).congr' ?_⟩
  · filter_upwards [hmul] with j hj μ
    obtain ⟨n, hn⟩ := hj μ
    exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ (refinedSpacing_pos D (T.cutoff j)).ne']⟩
  filter_upwards [hmul, eventually_refinedSpacing_le hL2 T hδ] with j hj ha
  unfold latticeExpectation; rw [((hA j ha).2.2 v ⟨fun μ => (hj μ).choose, fun μ => (hj μ).choose_spec⟩ h0).2]
end Matrix
theorem push_translate_zero (X : SepTuple) : push (SeparatedTuples.translate 0) X = X := by
  have h : pushList (SeparatedTuples.translate 0) X.1 = X.1 :=
    Eq.trans (SeparatedTuples.pushList_translate _ _) (by simp)
  rw [push, dif_pos (show SeparatedTuples.IsDisjointlySupported
    (pushList (SeparatedTuples.translate 0) X.1) by rw [h]; exact X.2)]
  exact Subtype.ext h
theorem pushSpan_translate_zero (W : FormalSpan) : pushSpan (SeparatedTuples.translate 0) W = W := by
  rw [SeparatedTuples.formalSpan_eq_sum W]; simp only [map_sum, map_smul, pushSpan_basisVec, push_translate_zero]
theorem zero_mem_adicGridPoints (L : ℕ) : (0 : ℝ) ∈ PeriodicLattice.adicGridPoints L :=
  (PeriodicLattice.mem_adicGridPoints_iff L 0).2 ⟨0, 0, by simp⟩
theorem latticeFormula_holds (hCov : RepresentativeCovariance.RepresentativesCovariantAndLocal) : LatticeFormula := by
  exact @fun D T σ hlim Z W => ⟨exists_common_margin Z W, fun _ hδ hZ hW =>
    latticeRepresentatives_and_adicLimitFormula D T hCov hlim Z W hδ hZ hW⟩
end YangMills.Construction.ReflectionPositivity.LatticeScalarProduct

namespace YangMills.Construction.SeparatedTuples
open YangMills.Construction.InfiniteLattice (AmbientSpace)
namespace PositiveTranslates
theorem push_translate_mem_supportedIn (hA : BasicFacts.PushSpanProperties) {v : AmbientSpace}
    (hv : 0 ≤ v TimeAxis.timeIdx) {X : SepTuple} (hX : X ∈ supportedIn TimeAxis.upperHalfSpace) :
    push (translate v) X ∈ supportedIn TimeAxis.upperHalfSpace := by
  have hr := isEuclidIsometry_translate v; refine (hA _ _ hr hr 0 0 0).2.2.2.2.1 _ _ ?_ hX
  rintro _ ⟨x, hx, rfl⟩; exact add_pos_of_pos_of_nonneg (show 0 < x TimeAxis.timeIdx from hx) hv
end PositiveTranslates
end YangMills.Construction.SeparatedTuples
