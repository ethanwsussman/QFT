import YangMills.Response.Schwinger.SmearingOfTheMomentsProof
import YangMills.Continuum.Schwinger.PlateProductsAndConeSemigroup
import YangMills.Continuum.Spectrum.ShiftedTubesInLightConeCoordinates
namespace YangMills.Construction.EuclideanFunctionals.ProductMotions
open YangMills.Construction.RealPlane
theorem continuous_rotate : Continuous fun p : ℝ × RealPlane => rotate p.1 p.2 := by
  unfold rotate; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop
theorem contDiff_rotate (t : ℝ) : ContDiff ℝ 1 (rotate t) := (rotateIsometry t).toContinuousLinearEquiv.contDiff
theorem rotate_rotate (s t : ℝ) (y : RealPlane) : rotate s (rotate t y) = rotate (s + t) y := by
  ext i
  fin_cases i <;> simp [RealPlane.rotate, Real.cos_add, Real.sin_add] <;> ring
theorem rotate_zero (y : RealPlane) : rotate 0 y = y := by
  ext i
  fin_cases i <;> simp [RealPlane.rotate]
theorem comp_mem_complexProfiles {α : RealPlane → ℂ} (hα : α ∈ complexProfiles) (κ : RealPlane ≃ₜ RealPlane)
    (hκ : ContDiff ℝ 1 κ) : α ∘ κ ∈ complexProfiles := ⟨hα.1.comp hκ, hα.2.comp_homeomorph κ⟩
theorem rotateFour_rotateFour (s t : ℝ) (x : R4) : rotateFour s (rotateFour t x) = rotateFour (s + t) x := by
  simp only [rotateFour, planeComponent_ofComponents, orthogonalComponent_ofComponents, rotate_rotate]
theorem rotateMotion_add (s t : ℝ) : rotateMotion (s + t) = rotateMotion s * rotateMotion t :=
  EuclidMotion.ext_of_apply fun x => by
    rw [EuclidMotion.mul_apply, rotateMotion_apply, rotateMotion_apply, rotateMotion_apply, rotateFour_rotateFour]
theorem rotateMotion_zero : rotateMotion 0 = 1 :=
  EuclidMotion.ext_of_apply fun x => by
    rw [rotateMotion_apply, EuclidMotion.one_apply, rotateFour, rotate_zero,
      ofComponents_planeComponent_orthogonalComponent]
theorem rotateMotion_inv (t : ℝ) : (rotateMotion t)⁻¹ = rotateMotion (-t) :=
  inv_eq_of_mul_eq_one_left (by
    rw [← rotateMotion_add, neg_add_cancel, rotateMotion_zero])
theorem rotateMotion_pi_div_two_mem : rotateMotion (Real.pi / 2) ∈ hyperoctahedral := by
  refine ⟨(Equiv.swap 0 3, ![1, 1, 1, -1]), EuclidMotion.ext_of_apply fun x => ?_⟩
  rw [ofSignedFrame_apply, rotateMotion_apply]; funext μ
  fin_cases μ <;>
    simp [PeriodicLattice.SignedFrame.actOnVector, rotateFour, ofComponents,
      RealPlane.rotate, planeComponent, orthogonalComponent, Equiv.swap_apply_def]
theorem rightAngleRotationsHyperoctahedral (k : ℤ) : rotateMotion ((k : ℝ) * (Real.pi / 2)) ∈ hyperoctahedral := by
  let ρ : Multiplicative ℝ →* EuclidMotion :=
    { toFun := fun t => rotateMotion t.toAdd
      map_one' := rotateMotion_zero
      map_mul' := fun s t => rotateMotion_add s.toAdd t.toAdd }
  have h : ρ (Multiplicative.ofAdd (Real.pi / 2)) ∈ hyperoctahedral := rotateMotion_pi_div_two_mem
  have hk := hyperoctahedral.zpow_mem h k
  rw [← map_zpow] at hk; simpa [ρ, zsmul_eq_mul] using hk
theorem continuous_ofComponents : Continuous fun p : RealPlane × RealPlane => ofComponents p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [ofComponents] <;> fun_prop
/-- A plate and its smeared versions have the same compactness argument. -/
theorem compact_components {A B : Set RealPlane} (ha : IsCompact A) (hb : IsCompact B) :
    IsCompact {x | planeComponent x ∈ A ∧ orthogonalComponent x ∈ B} := by
  have hclosed := (ha.isClosed.preimage MotionMulRules.continuous_planeComponent).inter
    (hb.isClosed.preimage MotionMulRules.continuous_orthogonalComponent)
  refine ((ha.prod hb).image continuous_ofComponents).of_isClosed_subset hclosed ?_
  exact fun x hx => ⟨(planeComponent x, orthogonalComponent x), hx, ofComponents_planeComponent_orthogonalComponent x⟩
theorem productFunctionsCompactC1 (α : RealPlane → ℂ) (hα : α ∈ complexProfiles)
    (φ : RealPlane → ℝ) (hφ : φ ∈ realLabels) : productFunction α φ ∈ C1c ℂ ∧ supp (productFunction α φ) ⊆
      {x | planeComponent x ∈ tsupport α ∧ orthogonalComponent x ∈ tsupport φ} := by
  have hsub := MotionMulRules.supp_productFunction_subset α φ; refine ⟨⟨?_, ?_⟩, hsub⟩
  · exact (hα.1.comp RadialMollifiers.planeComponentCLM.contDiff).mul
      ((Complex.ofRealCLM.contDiff.comp hφ.1).comp RadialMollifiers.orthogonalComponentCLM.contDiff)
  · exact (compact_components hα.2 hφ.2).of_isClosed_subset (isClosed_tsupport _) hsub
theorem planeComponent_sub_embedFour (u : RealPlane) (x : R4) :
    planeComponent (x - embedFour u) = planeComponent x - u := by
  simpa only [RadialMollifiers.planeComponentCLM_apply, embedFour_eq_ofComponents,
    planeComponent_ofComponents] using map_sub RadialMollifiers.planeComponentCLM x (embedFour u)
theorem orthogonalComponent_sub_embedFour (u : RealPlane) (x : R4) :
    orthogonalComponent (x - embedFour u) = orthogonalComponent x := by
  simpa only [RadialMollifiers.orthogonalComponentCLM_apply, embedFour_eq_ofComponents,
    orthogonalComponent_ofComponents, sub_zero] using map_sub RadialMollifiers.orthogonalComponentCLM x (embedFour u)
theorem shift_product (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (u : RealPlane) :
    (planeShift u).actFn (productFunction α φ) = productFunction (translateProfile u α) φ := funext fun x => by
  rw [planeShift, EuclidMotion.actFn_transl]
  simp only [productFunction, translateProfile, planeComponent_sub_embedFour, orthogonalComponent_sub_embedFour]
theorem rotate_product (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (t : ℝ) :
    (rotateMotion t).actFn (productFunction α φ) = productFunction (α ∘ rotate (-t)) φ := funext fun x => by
  simp only [EuclidMotion.actFn, rotateMotion_inv, rotateMotion_apply, productFunction,
    rotateFour, planeComponent_ofComponents, orthogonalComponent_ofComponents, Function.comp]
end YangMills.Construction.EuclideanFunctionals.ProductMotions

namespace YangMills.Construction.EuclideanFunctionals.TranslationRules
open RealPlane
theorem embedFour_smul_unitX (s : ℝ) : embedFour (s • unitX) = s • timeVec := funext fun k => by
  fin_cases k <;>
    simp [embedFour, unitX, PeriodicLattice.coordVec]
theorem planeShift_time (s : ℝ) : planeShift (s • unitX) = EuclidMotion.transl (s • timeVec) := by
  rw [planeShift, embedFour_smul_unitX]
end YangMills.Construction.EuclideanFunctionals.TranslationRules

noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.PlateSmearing
open RealPlane ForwardTube MeasureTheory
open scoped Pointwise
theorem planeComponent_apply_zero (x : R4) : planeComponent x 0 = x 3 := by simp [planeComponent]
def embedFourLinear : RealPlane →ₗ[ℝ] R4 where
  toFun := embedFour
  map_add' y y' := by simp only [embedFour, PiLp.add_apply, add_smul]; exact add_add_add_comm _ _ _ _
  map_smul' c y := by simp only [embedFour, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
theorem conv_productFunction (b α : RealPlane → ℂ) (φ : RealPlane → ℝ) (x : R4) :
    Smearing.conv volume embedFourLinear.toContinuousLinearMap b
      (productFunction α φ) x = productFunction (convolve b α) φ x := by
  change (∫ y, b y * productFunction α φ (x - embedFour y)) = _
  simp only [productFunction, ProductMotions.planeComponent_sub_embedFour,
    ProductMotions.orthogonalComponent_sub_embedFour, convolve]
  rw [← integral_mul_const]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [mul_assoc])
theorem lt_sub_of_lt_consecutive_gaps {q : ℕ} {η : ℝ} (hη : 0 ≤ η) {s : Fin (q + 1) → ℝ}
    (h : ∀ i : Fin q, η < s i.succ - s i.castSucc) {k l : Fin (q + 1)} (hkl : k < l) : η < s l - s k := by
  have hmono : StrictMono s := Fin.strictMono_iff_lt_succ.2 fun i => by linarith [h i]
  obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hkl)
  linarith [hmono.monotone (Fin.le_castSucc_iff.2 hkl : k ≤ l'.castSucc), h l']
def envelope (r : ℝ) (b : RealPlane → ℂ) (φ : RealPlane → ℝ) : Set R4 :=
  {x | planeComponent x ∈ tsupport b + closedDiscAt 0 r ∧ orthogonalComponent x ∈ tsupport φ}
theorem isCompact_envelope (r : ℝ) {b : RealPlane → ℂ} {φ : RealPlane → ℝ}
    (hb : HasCompactSupport b) (hφ : HasCompactSupport φ) : IsCompact (envelope r b φ) := by
  have hd : IsCompact (closedDiscAt (0 : RealPlane) r) := by
    simpa only [closedDiscAt, Metric.closedBall, dist_eq_norm] using isCompact_closedBall (0 : RealPlane) r
  exact ProductMotions.compact_components (IsCompact.add hb hd) hφ
theorem exists_near_time_of_mem_envelope {r : ℝ} {b : RealPlane → ℂ} {φ : RealPlane → ℝ}
    {x : R4} (hx : x ∈ envelope r b φ) : ∃ y ∈ tsupport b, |x 3 - y 0| ≤ r := by
  obtain ⟨y, hy, w, hw, hyw⟩ := Set.mem_add.1 hx.1; refine ⟨y, hy, ?_⟩
  have hw' : ‖w‖ ≤ r := by simpa [closedDiscAt] using hw
  suffices h0 : x 3 - y 0 = w 0 from h0.symm ▸ le_trans (PiLp.norm_apply_le w 0) hw'
  rw [← planeComponent_apply_zero x, ← hyw]; simp
private theorem smeared_envelopes_disjoint {q : ℕ} {η r : ℝ} (hη0 : 0 < η)
    (hr : r < η / 4) {b : Fin (q + 1) → RealPlane → ℂ} (hg : ProfilesWithGap η b) (φ : Fin (q + 1) → RealPlane → ℝ) :
    Pairwise fun k l => Disjoint (envelope r (b k) (φ k)) (envelope r (b l) (φ l)) := by
  have hgap (y : Fin (q + 1) → RealPlane) (hy : ∀ i, y i ∈ tsupport (b i)) (i : Fin q) :
      η < y i.succ 0 - y i.castSucc 0 := by
    suffices h : η < (y i.succ - y i.castSucc) 0 by rwa [PiLp.sub_apply] at h
    · exact hg.2 y hy i
  have hne (i) : (tsupport (b i)).Nonempty := tsupport_nonempty_of_ne_zero (hg.1 i)
  have hsep {k l : Fin (q + 1)} : k < l → ∀ y ∈ tsupport (b k), ∀ y' ∈ tsupport (b l),
      η < y' 0 - y 0 := fun hkl y hy y' hy' => by
    obtain ⟨t, ht, htk, htl⟩ := exists_tuple_in_supports hne hkl.ne hy hy'
    simpa only [htl, htk] using (lt_sub_of_lt_consecutive_gaps hη0.le (s := fun i => t i 0) (hgap t ht) hkl :)
  suffices h : ∀ k l, k < l → Disjoint (envelope r (b k) (φ k)) (envelope r (b l) (φ l)) by
    exact @fun k l hkl => (lt_or_gt_of_ne hkl).elim (h k l) (fun hlk => (h l k hlk).symm)
  refine @fun k l hkl => Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, h1⟩ := exists_near_time_of_mem_envelope hx
  obtain ⟨y', hy', h2⟩ := exists_near_time_of_mem_envelope hx'
  have h3 := hsep hkl y hy y' hy'; have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2; linarith [h4.1, h4.2, h5.1, h5.2]
theorem plateSmearingStatement_of_lemmas (hmoll : RadialMollifiers.ExistAndConvergeC1)
    (hlin : TensorComponents.MomentMultilinearity) (hmom : Moments.MomentBoundsTheorem)
    (hprod : PlateVectorsProduct.Holds) : PlateSmearingStatement :=
    fun m S d q hq φ hφ η hη0 hη1 δ hδ b hb hg => by
  obtain ⟨hc0, hc1⟩ := d.base.frac_mem
  have hm := (hmoll m S d η ⟨hη0, hη1⟩).2 δ hδ
  have hconv (j : ℕ+) (i : Fin (q + 1)) : mollifiedProfile (b i) δ j ∈ complexProfiles ∧ tsupport (mollifiedProfile
    (b i) δ j) ⊆ tsupport (b i) + closedDiscAt 0 (d.base.frac * η) := (hm (b i) (hb i) (φ i) (hφ i)).1 j
  let A : Fin (q + 1) → Set R4 := fun i => envelope (d.base.frac * η) (b i) (φ i)
  have hdisj := smeared_envelopes_disjoint hη0 (by nlinarith : d.base.frac * η < η / 4) hg φ
  have hsupp : ∀ α ∈ complexProfiles, ∀ i, tsupport α ⊆ tsupport (b i) + closedDiscAt 0 (d.base.frac * η) →
        supp (productFunction α (φ i)) ⊆ A i := fun α hα i hs ⦃x⦄ hx => by
    have h := (ProductMotions.productFunctionsCompactC1 α hα (φ i) (hφ i)).2 hx; exact ⟨hs h.1, h.2⟩
  have hself : ∀ i, tsupport (b i) ⊆ tsupport (b i) + closedDiscAt 0 (d.base.frac * η) := fun i ⦃y⦄ hy =>
    Set.mem_add.2 ⟨y, hy, 0, by simpa [closedDiscAt] using (mul_pos hc0 hη0).le, add_zero y⟩
  have hsets : IsSeparatedEnvelope A b δ φ := ⟨fun i => isCompact_envelope _ (hb i).2 (hφ i).2, hdisj,
      fun i => ⟨hsupp _ (hb i) i (hself i), fun j => hsupp _ (hconv j i).1 i (hconv j i).2⟩⟩
  refine ⟨⟨A, hsets⟩, fun j => ?_⟩; unfold MollifiedIdentityAt
  refine ⟨fun i => (hconv j i).1, ?_⟩
  · have hδp := hδ.ofRealFun_mem hη0 j
    let h : Fin (q + 1) → R4 → ℂ := fun l => productFunction (ofRealFun (δ j)) (φ l)
    let e := embedFourLinear.toContinuousLinearMap
    have hsup (l) : supp (h l) + e '' tsupport (b l) ⊆ A l := by
      rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩
      have hpl := (ProductMotions.productFunctionsCompactC1 _ hδp.1 _ (hφ l)).2 hx
      change x + embedFour z ∈ A l
      rw [← sub_neg_eq_add, ← show embedFour (-z) = -embedFour z from map_neg embedFourLinear z]; refine ⟨?_, ?_⟩
      · rw [ProductMotions.planeComponent_sub_embedFour, sub_neg_eq_add, add_comm (planeComponent x)]
        have hδx : ‖planeComponent x - 0‖ < d.base.frac * η := hδp.2 hpl.1
        exact Set.mem_add.2 ⟨_, hz, _, hδx.le, rfl⟩
      · simpa only [ProductMotions.orthogonalComponent_sub_embedFour] using hpl.2
    have hform := Smearing.integrate_moments volume e hdisj (hlin S).1
      (hmom m S d.base.sigma (q+1) (by omega) A hsets.1 hdisj)
      (fun l => (ProductMotions.productFunctionsCompactC1 _ hδp.1 _ (hφ l)).1)
      (fun l => (hb l).1.continuous) (fun l => (hb l).2) hsup
    have hL : (fun l => Smearing.conv volume e (b l) (h l)) = mollifiedProducts b δ φ j :=
      funext fun l => funext fun x => conv_productFunction (b l) (ofRealFun (δ j)) (φ l) x
    rw [hL] at hform; refine hform.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    unfold profileIntegrand; by_cases hy : y ∈ Set.univ.pi fun i => tsupport (b i)
    · rw [Set.indicator_of_mem hy]; have hyi (i) : y i ∈ tsupport (b i) := hy i (Set.mem_univ i)
      apply congrArg ((∏ i, b i (y i)) * ·)
      have htr : (fun i => (EuclidMotion.transl (e (y i))).actFn (h i)) =
          PlateVectorsProduct.productsOfShiftedProfiles y
            (fun _ => ofRealFun (δ j)) φ := funext fun l => ProductMotions.shift_product _ _ _
      have hPF := (hprod m S d η hη0 hη1 δ hδ j).2 q (fun i => ⟨φ i, hφ i⟩)
      have hhalf (i) : η / 2 ≤ PlateVectorsProduct.successiveDiffs y i 0 := by
        have h1 : η < (y i.succ - y i.castSucc) 0 := hg.2 y hyi i
        show η / 2 ≤ (y i.succ - y i.castSucc) 0; linarith
      have hval := (hPF.2.2 y hhalf).2
      unfold Moments.momentAt; rwa [htr]
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ tsupport (b i) := by simpa [Set.mem_pi] using hy
      have hz : (∏ j, b j (y j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (show b i (y i) = 0 from image_eq_zero_of_notMem_tsupport hi)
      simp only [hz, zero_mul]
end YangMills.Construction.EuclideanFunctionals.PlateSmearing
end
