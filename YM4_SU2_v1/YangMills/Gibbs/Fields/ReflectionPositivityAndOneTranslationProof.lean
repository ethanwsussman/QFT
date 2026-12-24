import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
import YangMills.Gibbs.Fields.ReconstructionAtALatticeMirrorProof
import YangMills.Gibbs.Fields.LocalGibbsEquations
open MeasureTheory
open scoped ComplexConjugate
namespace YangMills.Construction.LatticeConventions.TranslationReflectionProof
open InfiniteLattice (Link GaugeField IsSymmetricUnder IsBoundedObservable LatticeSymmetry
  LatticePoint AmbientSpace localRegionObservables observableSupNorm boundedRegionObservables shift)
open NormalHyperplane
section Observables
variable {a : ℝ}
theorem norm_le_supNorm {F : GaugeField a → ℂ} (hF : IsBoundedObservable F)
    (U : GaugeField a) : ‖F U‖ ≤ observableSupNorm F := hF.norm_le_observableSupNorm U
end Observables
section Pairing
variable {a : ℝ} {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν]
noncomputable def conjReflectMul (F F' : GaugeField a → ℂ) : GaugeField a → ℂ :=
  fun U => conjFun ((reflectSymmetry hQ).actOn F) U * F' U
theorem upperReflectionForm_isPosSemidef (hrp : IsReflectionPositiveAcrossMirror hQ ν) :
    HilbertSpaceBasics.IsPosSemidef (upperReflectionForm hQ ν) := by
  have obs (F : upperObservables a Q) : IsBoundedObservable F.1 :=
    MirrorReconstructionProof.isBoundedObservable_of_mem_local F.2
  have hint (F G : upperObservables a Q) : Integrable (conjReflectMul hQ F.1 G.1) ν :=
    (((obs F).actOn (reflectSymmetry hQ)).conj.mul (obs G)).integrable ν
  refine ⟨⟨@fun F₁ F₂ G => ?_, @fun z F G => ?_, @fun F G₁ G₂ => ?_, @fun z F G => ?_⟩, fun F => ?_⟩
  · simpa [upperReflectionForm, reflectionForm, conjReflectMul, conjFun, LatticeSymmetry.actOn, add_mul]
      using integral_add (hint F₁ G) (hint F₂ G)
  · simpa [upperReflectionForm, reflectionForm, conjReflectMul, conjFun, LatticeSymmetry.actOn, mul_assoc]
      using integral_const_mul (μ := ν) (conj z) (conjReflectMul hQ F.1 G.1)
  · simpa [upperReflectionForm, reflectionForm, conjReflectMul, mul_add] using integral_add (hint F G₁) (hint F G₂)
  · simpa [upperReflectionForm, reflectionForm, conjReflectMul, mul_left_comm]
      using integral_const_mul (μ := ν) z (conjReflectMul hQ F.1 G.1)
  · obtain ⟨him, hre⟩ := hrp ⟨F.1, F.2⟩; exact Complex.le_def.mpr ⟨hre, him.symm⟩
theorem upperReflectionForm_re_le_supNorm_sq (G : upperObservables a Q) :
    (upperReflectionForm hQ ν G G).re ≤ observableSupNorm G.1 ^ 2 := by
  have hF : IsBoundedObservable G.1 := MirrorReconstructionProof.isBoundedObservable_of_mem_local G.2
  have hbound (U) : ‖conjReflectMul hQ G.1 G.1 U‖ ≤ observableSupNorm G.1 ^ 2 := by
    rw [pow_two]; simp only [conjReflectMul, norm_mul, conjFun, RCLike.norm_conj]
    exact mul_le_mul (norm_le_supNorm hF _) (norm_le_supNorm hF _) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_le_supNorm hF U))
  have h := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hbound)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at h
  exact (Complex.re_le_norm _).trans h
end Pairing
theorem euclidDot_smul (n x : Point) (r : ℝ) : euclidDot n (r • x) = r * euclidDot n x := dotProduct_smul r n x
section Invariance
variable (a : Spacing) {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror (a : ℝ))
  (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν]
theorem integral_actOn_eq_of_bounded (hA : InfiniteLattice.SymmetryActionOnObservables)
    (hside : ∀ F ∈ localRegionObservables (a : ℝ) Q.upperHalfSpace,
      ∫ U, (reflectSymmetry hQ).actOn F U ∂ν = ∫ U, F U ∂ν)
    (h : LatticePoint (a : ℝ)) (h0 : h ≠ 0) (hs : Q.reflectionLinear (h : Point) = -(h : Point))
    (hinv : IsSymmetricUnder ν (shift h))
    {S : Set AmbientSpace} (hS : Bornology.IsBounded S) {F : GaugeField (a : ℝ) → ℂ}
    (hF : F ∈ boundedRegionObservables (a : ℝ) S) : ∫ U, (reflectSymmetry hQ).actOn F U ∂ν = ∫ U, F U ∂ν := by
  have action := hA a
  have hd : euclidDot Q.normal (h : Point) ≠ 0 := fun hd0 => by
    have h1 := (MirrorReflections.mirrorReflections Q).normal_of_neg _ hs; rw [hd0] at h1
    simp only [mul_zero, zero_smul] at h1; exact h0 (Subtype.ext h1)
  have hc : Continuous (euclidDot Q.normal) := (continuous_const (y := Q.normal)).dotProduct continuous_id
  obtain ⟨B, hB⟩ := hS.isCompact_closure.bddBelow_image hc.continuousOn
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Q.level - B ≤ (m : ℝ) * euclidDot Q.normal (h : Point) := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · exact ⟨_, (le_div_iff_of_neg hneg).mp (Int.floor_le _)⟩
    · exact ⟨_, (div_le_iff₀ hpos).mp (Int.le_ceil _)⟩
  set v : LatticePoint (a : ℝ) := m • h with hv
  have hvpt : (v : Point) = (m : ℝ) • (h : Point) := funext fun μ => by simp [hv]
  set w : LatticePoint (a : ℝ) := (-m) • h with hw
  have hsv : Q.reflectionLinear (v : Point) = (w : Point) := by
    rw [hvpt, map_smul, hs, smul_neg, hw, neg_smul, ← hv]; exact congrArg Neg.neg hvpt.symm
  have hsub : translateSet S (v : AmbientSpace) ⊆ Q.upperHalfSpace := by
    rintro _ ⟨x, hx, rfl⟩; show Q.level ≤ euclidDot Q.normal (x + (v : Point))
    rw [MirrorReconstructionProof.euclidDot_add, hvpt, euclidDot_smul]
    exact (sub_le_iff_le_add'.mp hm).trans (add_le_add (hB (Set.mem_image_of_mem _ (subset_closure hx))) le_rfl)
  set G : GaugeField (a : ℝ) → ℂ := (shift v).actOn F with hG
  have hFloc : F ∈ localRegionObservables (a : ℝ) S := Set.mem_iUnion₂.mpr ⟨S, hS, by rwa [Set.inter_self]⟩
  have hGloc := action.mono hsub (action.transport (shift v) hFloc)
  have shifts := (action.symmetries ν inferInstance).2 h hinv
  have hGF : ∫ U, G U ∂ν = ∫ U, F U ∂ν := shifts m F hF.1
  have hmaps : (reflectSymmetry hQ).comp (shift v) = (shift w).comp (reflectSymmetry hQ) := by
    refine MirrorReconstructionProof.latticeSymmetry_eq_of_toFun (funext fun x => ?_)
    show Q.reflect (x + (v : Point)) = Q.reflect x + (w : Point)
    rw [(MirrorReflections.mirrorReflections Q).reflect_add, hsv]
  have hθG : (reflectSymmetry hQ).actOn G = (shift w).actOn ((reflectSymmetry hQ).actOn F) := by
    rw [hG, ← MirrorReconstructionProof.actOn_comp _ _ F, hmaps, MirrorReconstructionProof.actOn_comp _ _ F]
  have hstep := hside G hGloc
  rwa [hθG, shifts (-m) _ (IsBoundedObservable.actOn hF.1 (reflectSymmetry hQ)), hGF] at hstep
end Invariance
theorem reflectionPositivityWithTranslation_holds (h₁ : InfiniteLattice.SymmetryActionOnObservables)
    (hlocalFacts : InfiniteLattice.LocalFunctionPropertiesForAllSpacings) : ReflectionPositivityWithTranslation := by
  intro a Q hQ ν _ hrp; have hq := upperReflectionForm_isPosSemidef hQ ν hrp
  refine ⟨⟨hq, upperReflectionForm_re_le_supNorm_sq hQ ν⟩, fun h h0 hs hinv => ?_⟩
  have hone : (fun _ => (1 : ℂ)) ∈ localRegionObservables (a : ℝ) Q.upperHalfSpace :=
    Set.mem_iUnion₂.mpr ⟨∅, (Bornology.isBounded_empty : Bornology.IsBounded (∅ : Set AmbientSpace)),
      ⟨measurable_const, 1, fun _ => by simp⟩, measurable_const⟩
  have hside (F) (hF : F ∈ localRegionObservables (a : ℝ) Q.upperHalfSpace) :
      ∫ U, (reflectSymmetry hQ).actOn F U ∂ν = ∫ U, F U ∂ν := by
    have h := hq.isHermitianForm (⟨F, hF⟩ : upperObservables (a : ℝ) Q)
      (⟨fun _ => 1, hone⟩ : upperObservables (a : ℝ) Q)
    simpa [upperReflectionForm, reflectionForm, conjFun, LatticeSymmetry.actOn, integral_conj] using h.symm
  have hmeas := (reflectSymmetry hQ).continuous_pullbackField.measurable
  have hmap : ν.map (reflectSymmetry hQ).pullbackField = ν := by
    refine (hlocalFacts a a.2).2.2.2.2.2.1 (ν.map (reflectSymmetry hQ).pullbackField) ν inferInstance inferInstance ?_
    intro F hF; obtain ⟨S,hS,hm⟩ := hF.2.1
    exact (integral_map hmeas.aemeasurable hF.1.1.aestronglyMeasurable).trans
      (integral_actOn_eq_of_bounded a hQ ν h₁ hside h h0 hs hinv hS (F := F) ⟨hF.1,hm⟩)
  exact @fun A hA => (integral_map hmeas.aemeasurable hA.1.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ U, A U ∂μ) hmap)
end YangMills.Construction.LatticeConventions.TranslationReflectionProof
