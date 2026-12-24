import YangMills.Gibbs.Fields.ActionOfTheLatticeIsometriesOnObservables
import YangMills.Gibbs.Fields.ReflectionFormAndTranslations
open MeasureTheory
open scoped Matrix

namespace YangMills.Construction.LatticeConventions
open InfiniteLattice (GaugeField IsSymmetricUnder IsShiftInvariant LatticeSymmetry
  ElementaryPlaquette faceEnergy)
def LatticeSymmetryInvarianceAndEqualFaceMeans : Prop := ∀ (a : Spacing) (ν : Measure (GaugeField (a : ℝ)))
    [IsProbabilityMeasure ν], IsShiftInvariant ν → (∀ (Q : NormalHyperplane) (hQ : Q.IsLatticeMirror (a : ℝ)),
    NormalHyperplane.IsReflectionPositiveAcrossMirror hQ ν) →
    (∀ r : LatticeSymmetry (a : ℝ), IsSymmetricUnder ν r) ∧ ∀ p p' : ElementaryPlaquette (a : ℝ),
    ∫ U : GaugeField (a : ℝ), faceEnergy U p ∂ν = ∫ U : GaugeField (a : ℝ), faceEnergy U p' ∂ν

namespace SymmetryGeneration
open InfiniteLattice (Link GaugeField IsSymmetricUnder IsBoundedObservable LatticeSymmetry
  ElementaryPlaquette LatticePoint AmbientSpace faceEnergy faceHolonomy latticeSubgroup axisStep shift)
open NormalHyperplane (reflectSymmetry)
variable {a : ℝ}
open ReflectionPositivity.MirrorHyperplanes (latticeSymmetry_ext)
theorem dotProduct_sub_map_self (r : LatticeSymmetry a) (x y : Point) :
    (r.toFun x - r.toFun y) ⬝ᵥ (r.toFun x - r.toFun y) = (x - y) ⬝ᵥ (x - y) := by
  have h := r.preservesDist x y; unfold TorusMetric.euclidNormVec at h
  simpa only [dotProduct, sq] using ((Real.sqrt_inj (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h :)
theorem dotProduct_map_of_fix_zero {r : LatticeSymmetry a} (h0 : r.toFun 0 = 0) (x y : Point) :
    r.toFun x ⬝ᵥ r.toFun y = x ⬝ᵥ y := by
  have hx (z) : r.toFun z ⬝ᵥ r.toFun z = z ⬝ᵥ z := by simpa [h0] using dotProduct_sub_map_self r z 0
  have h := dotProduct_sub_map_self r x y; simp only [sub_dotProduct, dotProduct_sub, hx] at h
  rw [dotProduct_comm (r.toFun y), dotProduct_comm y x] at h; linarith
theorem reflect_of_orthogonal (Q : NormalHyperplane) (h0 : Q.level = 0) {x : Point}
    (h : Q.normal ⬝ᵥ x = 0) : Q.reflect x = x := by
  rw [Q.reflect_eq_hyperplaneReflect, InfiniteLattice.hyperplaneReflect, h, h0]; simp
theorem reflect_of_sub_eq_smul (Q : NormalHyperplane) (h0 : Q.level = 0) {u w : Point}
    {t : ℝ} (huw : u - w = t • Q.normal) (hne : u ≠ w) (hn : u ⬝ᵥ u = w ⬝ᵥ w) : t ≠ 0 ∧ Q.reflect w = u := by
  have ht : t ≠ 0 := by
    rintro rfl; rw [zero_smul] at huw; exact hne (sub_eq_zero.mp huw)
  refine ⟨ht, ?_⟩
  have hnn : Q.normal ⬝ᵥ Q.normal ≠ 0 := ObservableRules.euclidDot_normal_self_ne_zero Q
  have hu := sub_eq_iff_eq_add'.mp huw
  have h1 : t * (2 * (Q.normal ⬝ᵥ w) + t * (Q.normal ⬝ᵥ Q.normal)) = 0 := by
    rw [hu] at hn
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn
    rw [dotProduct_comm w Q.normal] at hn; linarith
  have h2 : 2 * (Q.normal ⬝ᵥ w) + t * (Q.normal ⬝ᵥ Q.normal) = 0 := (mul_eq_zero.mp h1).resolve_left ht
  have h3 : 2 * (Q.normal ⬝ᵥ w) / (Q.normal ⬝ᵥ Q.normal) = -t := by rw [div_eq_iff hnn]; linarith
  rw [Q.reflect_eq_hyperplaneReflect, InfiniteLattice.hyperplaneReflect, h0, sub_zero, h3, hu, neg_smul, sub_neg_eq_add]
theorem exists_normal_of_moves_basis {r : LatticeSymmetry a} (h0 : r.toFun 0 = 0) (μ : Direction)
    (hw : r.toFun (Pi.single μ a) ≠ Pi.single μ a) : ∃ (Q : NormalHyperplane) (t : ℝ), Q.level = 0 ∧
      (Pi.single μ a : Point) - r.toFun (Pi.single μ a) = t • Q.normal := by
  obtain ⟨κ, he⟩ := r.exists_signed_step μ; rw [h0, sub_zero] at he
  have hs (i : Direction) : a • basisVector i = Pi.single i a := by simp [basisVector, ← Pi.single_smul]
  rcases he with e | e
  · have hκ : μ ≠ κ := fun h => hw (by simpa [h] using e)
    exact ⟨⟨basisVector μ - basisVector κ, 0, Or.inr ⟨μ, κ, hκ, Or.inr rfl⟩⟩, a, rfl,
      by simp [smul_sub, hs, e]⟩
  · by_cases hκ : μ = κ
    · subst κ
      exact ⟨NormalHyperplane.axial μ 0, 2 * a, rfl,
        by simp [NormalHyperplane.axial, e, mul_smul, hs, two_smul]⟩
    · exact ⟨⟨basisVector μ + basisVector κ, 0, Or.inr ⟨μ, κ, hκ, Or.inl rfl⟩⟩, a, rfl, by simp [smul_add, hs, e]⟩
theorem induction_of_fix_zero (ha : a ≠ 0) (G : LatticeSymmetry a → Prop)
    (hcomp : ∀ r s, G r → G s → G (r.comp s)) (hid : G (shift 0))
    (hrefl : ∀ (Q : NormalHyperplane) (hQ : Q.IsLatticeMirror a), G (reflectSymmetry hQ)) (S : Finset Direction) :
    ∀ r : LatticeSymmetry a, r.toFun 0 = 0 → (∀ μ, μ ∉ S → r.toFun (Pi.single μ a) = Pi.single μ a) → G r := by
  induction S using Finset.induction_on with
  | empty =>
    intro r h0 hfix
    have hr : r = shift 0 := latticeSymmetry_ext (funext fun x => funext fun μ => by
      have h := dotProduct_map_of_fix_zero h0 x (Pi.single μ a)
      rw [hfix μ (by simp), dotProduct_single, dotProduct_single] at h
      simpa [shift] using mul_right_cancel₀ ha h)
    exact hr.symm ▸ hid
  | insert μ S hμ ih =>
    intro r h0 hfix; by_cases hw : r.toFun (Pi.single μ a) = Pi.single μ a
    · refine ih r h0 fun j hj => ?_; by_cases hjμ : j = μ
      · rwa [hjμ]
      · exact hfix j (by simp [hjμ, hj])
    obtain ⟨Q, t, hQ0, huw⟩ := exists_normal_of_moves_basis h0 μ hw
    have hQ : Q.IsLatticeMirror a := ⟨fun _ => ⟨0, by simp [hQ0]⟩, fun _ => ⟨0, by simp [hQ0]⟩⟩
    have hlen := dotProduct_map_of_fix_zero h0 (Pi.single μ a) (Pi.single μ a)
    obtain ⟨ht, hsend⟩ := reflect_of_sub_eq_smul Q hQ0 huw (Ne.symm hw) hlen.symm
    have hinv := (MirrorReflections.mirrorReflections Q).involutive
    have hfixes : ∀ j, j ∉ insert μ S → Q.reflect (Pi.single j a) = (Pi.single j a : Point) := fun j hj => by
      have hd := dotProduct_map_of_fix_zero h0 (Pi.single μ a) (Pi.single j a); rw [hfix j hj] at hd
      refine reflect_of_orthogonal Q hQ0 ?_; have h1 := sub_eq_zero.mpr hd.symm
      rw [← sub_dotProduct, huw, smul_dotProduct, smul_eq_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left ht
    have hkey : G ((reflectSymmetry hQ).comp r) := by
      refine ih _ ?_ fun j hj => ?_
      · change Q.reflect (r.toFun 0) = 0; exact h0.symm ▸ reflect_of_orthogonal Q hQ0 (dotProduct_zero _)
      · change Q.reflect (r.toFun (Pi.single j a)) = Pi.single j a
        by_cases hjμ : j = μ
        · rwa [hjμ]
        · have hj' : j ∉ insert μ S := by simp [hjμ, hj]
          simpa only [hfix j hj'] using! hfixes j hj'
    have hr : r = (reflectSymmetry hQ).comp ((reflectSymmetry hQ).comp r) :=
      latticeSymmetry_ext (funext fun x => (hinv (r.toFun x)).symm)
    exact hr.symm ▸ hcomp _ _ (hrefl Q hQ) hkey
theorem induction_on_generators (ha : a ≠ 0) (G : LatticeSymmetry a → Prop)
    (hcomp : ∀ r s, G r → G s → G (r.comp s)) (htrans : ∀ v, G (shift v)) (hrefl : ∀ (Q : NormalHyperplane)
    (hQ : Q.IsLatticeMirror a), G (reflectSymmetry hQ)) (r : LatticeSymmetry a) : G r := by
  let v : LatticePoint a := r.pointMap 0
  have h1 : G ((shift (-v)).comp r) := by
    refine induction_of_fix_zero ha G hcomp (htrans 0) hrefl Finset.univ _ ?_ fun μ hμ =>
      absurd (Finset.mem_univ μ) hμ
    exact add_neg_cancel (r.toFun 0)
  have hr : r = (shift v).comp ((shift (-v)).comp r) :=
    latticeSymmetry_ext (funext fun x => (neg_add_cancel_right (r.toFun x) (v : AmbientSpace)).symm)
  exact hr.symm ▸ hcomp _ _ (htrans v) h1
theorem exists_perm_of_ne {m l m' l' : Direction} (h : m ≠ l) (h' : m' ≠ l') :
    ∃ w : Equiv.Perm Direction, w m' = m ∧ w l' = l := by
  refine ⟨Equiv.swap (Equiv.swap m' m l') l * Equiv.swap m' m, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; refine Equiv.swap_apply_of_ne_of_ne (fun hc => h' ?_) h
    apply (Equiv.swap m' m).injective; rwa [Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
noncomputable def permuteShift (w : Equiv.Perm Direction) (x x' : LatticePoint a) : LatticeSymmetry a :=
  let rotate : LatticeSymmetry a :=
    { toFun := fun z => z ∘ w.symm
      preservesDist := fun z y => congrArg Real.sqrt (Equiv.sum_comp w.symm fun κ => (z κ - y κ) ^ 2)
      image_eq := by
        ext y; refine ⟨?_, fun ⟨n, hn⟩ => ?_⟩
        · rintro ⟨z, ⟨n, hn⟩, rfl⟩; exact ⟨n ∘ w.symm, fun κ => hn _⟩
        · exact ⟨y ∘ w, ⟨n ∘ w, fun κ => hn _⟩, funext fun κ => by simp⟩ }
  (shift x).comp (rotate.comp (shift (-x')))
theorem permuteShift_pointMap_corner (w : Equiv.Perm Direction) (x x' : LatticePoint a) :
    (permuteShift w x x').pointMap x' = x := Subtype.ext (funext fun κ => by
  simp [LatticeSymmetry.pointMap, permuteShift, LatticeSymmetry.comp, shift])
theorem permuteShift_pointMap_add_axisStep (w : Equiv.Perm Direction) (x x' y : LatticePoint a) (μ : Direction) :
    (permuteShift w x x').pointMap (y + axisStep a μ) =
      (permuteShift w x x').pointMap y + axisStep a (w μ) := Subtype.ext (funext fun κ => by
  simp [LatticeSymmetry.pointMap, permuteShift, LatticeSymmetry.comp, shift, axisStep,
    Pi.single_apply, Equiv.symm_apply_eq]
  abel)
theorem permuteShift_linkMap_forwardFrom (w : Equiv.Perm Direction) (x x' y : LatticePoint a) (μ : Direction) :
    (permuteShift w x x').linkMap (Link.forwardFrom y μ) = Link.forwardFrom ((permuteShift w x x').pointMap y) (w μ) :=
  Link.ext rfl (permuteShift_pointMap_add_axisStep w x x' y μ)
theorem isBoundedObservable_faceEnergy (p : ElementaryPlaquette a) :
    IsBoundedObservable fun U : GaugeField a => ((faceEnergy U p : ℝ) : ℂ) :=
  IsBoundedObservable.of_continuous (Complex.continuous_ofReal.comp (InfiniteLattice.continuous_faceEnergy p))
theorem mean_faceEnergy_eq {ν : Measure (GaugeField a)} (hinv : ∀ r : LatticeSymmetry a, IsSymmetricUnder ν r)
    (p p' : ElementaryPlaquette a) :
    ∫ U : GaugeField a, faceEnergy U p ∂ν = ∫ U : GaugeField a, faceEnergy U p' ∂ν := by
  obtain ⟨w, h1, h2⟩ := exists_perm_of_ne p.lowAxis_lt_highAxis.ne p'.lowAxis_lt_highAxis.ne
  have h := hinv (permuteShift w p.corner p'.corner) _ (isBoundedObservable_faceEnergy p')
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]; refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [LatticeSymmetry.actOn, LatticeSymmetry.pullbackField, faceEnergy, faceHolonomy,
    permuteShift_linkMap_forwardFrom, permuteShift_pointMap_add_axisStep, permuteShift_pointMap_corner, h1, h2]
end SymmetryGeneration
open SymmetryGeneration in
theorem latticeSymmetryInvarianceAndEqualFaceMeans_holds
    (hInvariance : ReflectionPositivityGivesReflectionInvariance.Statement)
    (hAction : InfiniteLattice.SymmetryActionOnObservables) : LatticeSymmetryInvarianceAndEqualFaceMeans := by
  intro a ν _ hT hRP
  have hall : ∀ r : InfiniteLattice.LatticeSymmetry (a : ℝ), InfiniteLattice.IsSymmetricUnder ν r :=
    induction_on_generators a.2.ne' (fun r => InfiniteLattice.IsSymmetricUnder ν r) (fun r s hr hs =>
    ((hAction a).symmetries ν inferInstance).1 r s hr hs) hT (fun Q hQ => hInvariance a Q hQ ν hT (hRP Q hQ))
  exact ⟨hall, mean_faceEnergy_eq hall⟩
end YangMills.Construction.LatticeConventions
