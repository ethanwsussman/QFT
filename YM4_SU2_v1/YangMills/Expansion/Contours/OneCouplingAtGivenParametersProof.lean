import YangMills.Expansion.Contours.SecondOrderOnMultiplesOfASideProof
namespace YangMills.Construction.CouplingUniqueness
open YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps
theorem isCurvatureFamily_of_coldExpansion {ℓ : StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional}
    {f : LocalDensity} (h : ColdExpansion ℓ t x D f) : IsCurvatureFamily ℓ (max ℓ.E ℓ.E₃) f :=
  IsCurvatureFamily.of_bounds (d := fun k => if k = 3 then ℓ.E₃ else ℓ.E) (c := ℓ.E)
    ⟨h.smooth, h.gauge, h.translation⟩ h.decay h.local_density
    (fun _ => by split <;> first | exact le_max_right _ _ | exact le_max_left _ _) (le_max_left _ _)
theorem coldExpansionCouplingUnique_of_couplingIsUnique (h : CouplingIsUnique) : ColdExpansionCouplingUnique :=
  fun T hT y hy t x' x'' D f' f'' r' r'' =>
    h T hT y hy t x' x'' _ _ f' f'' (isCurvatureFamily_of_coldExpansion r') (isCurvatureFamily_of_coldExpansion r'')
      r'.no_curvature_term r''.no_curvature_term fun n _ hn W hW => (r'.form n hn W hW).symm.trans (r''.form n hn W hW)
end YangMills.Construction.CouplingUniqueness
namespace YangMills.Construction
open scoped Quaternion
open BlockAverages TorusFields TorusLumps PlaneFields CouplingUniqueness
theorem PlaneFields.planeForm_antisymm (μ ν : Fin 4) (hμν : μ ≠ ν) (i j : Fin 4) :
    planeForm μ ν i j = - planeForm μ ν j i := by
  by_cases hi : i = μ
  · subst i
    by_cases hj : j = ν <;> simp [planeForm, hj, hμν, hμν.symm]
  by_cases hi' : i = ν
  · subst i
    by_cases hj : j = μ <;> simp [planeForm, hj, hμν, hμν.symm]
  simp [planeForm, hi, hi']
theorem PlaneFields.abs_planeForm_le_one (μ ν i j : Fin 4) : |planeForm μ ν i j| ≤ 1 := by
  unfold planeForm
  split_ifs <;> simp
open AbelianSecondOrder in
theorem CouplingUniqueness.centered_small_at_planeField_uniform {ℓ : StepParameters} (hfit : ℓ.Admissible) {C : ℝ}
    (hC0 : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g : LocalDensity, IsCurvatureFamily ℓ C g → CouplingUniqueness.HasNoLimitFormTerm g →
      ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ U : TorusField n, IsAbelianWithCurvature quaternionI (PlaneFields.planeForm 0 1)
          (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) U →
        ∀ Y : TorusSite n, |centered g n Y U| ≤ ε * (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) ^ 2 := by
  have hanti := planeForm_antisymm 0 1 (by decide)
  have hA (i) (j) : curvatureAlong quaternionI (planeForm 0 1) i j =
      - curvatureAlong quaternionI (planeForm 0 1) j i := by
    simp only [curvatureAlong]; rw [hanti i j]; exact neg_smul (planeForm 0 1 j i) quaternionI
  obtain ⟨γ₀, h0, hγ⟩ := AbelianSecondOrder.uniform_centered_sub_symmetric_le hfit one_pos hC0 (planeForm 0 1) hanti hε
  obtain ⟨N, hN⟩ := exists_side_large 1 one_pos h0; refine ⟨N, fun g hg hz n _ hn U hU Y => ?_⟩
  have hF1 := hg.onSideOne
  have hzero : ∑' cc : OffsetBond × OffsetBond, secondDerivLimitOnMultiples 1 g cc.1 cc.2
      (linearPotential (curvatureAlong quaternionI (planeForm 0 1)) cc.1)
      (linearPotential (curvatureAlong quaternionI (planeForm 0 1)) cc.2) = 0 := by
    simp only [secondDerivLimitOnMultiples_one]; exact (hz _ _ hA hA).tsum_eq
  obtain ⟨a, b, c⟩ := hN n hn
  have key := hγ g hF1 _ a b n (one_dvd n) c quaternionI U FamilyNorms.norm_quaternionI hU Y
  simp only [secondDerivLimit_symmetricAngle hfit one_pos hF1] at hzero
  rwa [hzero, mul_zero, sub_zero] at key
-- The action approaches twice pi squared uniformly in the refinement factor.
theorem CouplingUniqueness.planeActionTest {σ γ₀ ε : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ₀) (hε : 0 < ε) :
    ∃ N : ℕ, 64 ≤ N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ {a : ℝ} {L k : ℕ}, 1 ≤ L →
      (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2 ≤ γ₀ → ∃ U : TorusField n, IsAbelianWithCurvature quaternionI (planeForm 0 1)
          (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) U ∧ actionAtLevel a L k Finset.univ U = ((n : ℝ) * (L : ℝ) ^ k) ^ 4 *
            (1 - Real.cos (2 * Real.pi * (1 : ℕ) / ((n : ℝ) * (L : ℝ) ^ k) ^ 2))) →
      ∃ U : TorusField n, IsAbelianWithCurvature quaternionI (planeForm 0 1)
        (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) U ∧ IsCold σ U ∧
        |actionAtLevel a L k Finset.univ U - 2 * Real.pi ^ 2| ≤ Real.pi ^ 2 * ε := by
  obtain ⟨δ, hδ, hcos⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (Calculus.tendsto_one_sub_cos_mul_div_sq (2 * Real.pi)) (Real.pi ^ 2 * ε) (by positivity)
  obtain ⟨N, hN⟩ := AbelianSecondOrder.exists_side_large 1 one_pos (lt_min hγ₀ (lt_min hσ hδ))
  refine ⟨max 64 N, le_max_left _ _, fun n _ hn {a} {L k} hL hplane => ?_⟩
  obtain ⟨hγ, hmin, -⟩ := hN n (le_of_max_le_right hn); simp only [lt_min_iff] at hmin
  obtain ⟨U, hU, hA⟩ := hplane hmin.1.le; refine ⟨U, hU, ?_, ?_⟩
  · refine @fun x μ ν hμν => (AbelianSecondOrder.curvature_le_of_abelian FamilyNorms.norm_quaternionI hU x hμν).trans_lt ?_
    rw [abs_mul, abs_of_pos hγ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hγ.le (abs_planeForm_le_one _ _ _ _)) hmin.2.1
  let M := (n : ℝ) * (L : ℝ) ^ k; have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hnM : (n : ℝ) ≤ M := le_mul_of_one_le_right hn0.le (one_le_pow₀ (by exact_mod_cast hL))
  have ht : (M ^ 2)⁻¹ < δ := by
    refine lt_of_le_of_lt ?_ hmin.2.2; rw [← one_div]
    exact div_le_div₀ (by positivity) (by rw [Nat.cast_one, mul_one]; linarith [Real.pi_gt_three])
      (by positivity) (pow_le_pow_left₀ hn0.le hnM 2)
  have h := hcos (x := (M ^ 2)⁻¹) (show (M ^ 2)⁻¹ ≠ 0 by positivity)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < (M ^ 2)⁻¹)]; exact ht)
  rw [Real.dist_eq, inv_pow, div_inv_eq_mul, ← pow_mul, show (2 * 2 : ℕ) = 4 by decide,
    inv_mul_eq_div, show (2 * Real.pi) ^ 2 / 2 = 2 * Real.pi ^ 2 by ring, mul_comm _ (M ^ 4)] at h
  simpa only [hA, Nat.cast_one, mul_one] using! h.le
open RenormalizationStepParameters in
theorem CouplingUniqueness.exists_plane_field (hA : PlaneFields.LeastActionAtPlaneField)
    {T : ParameterAssignment} (hT : T.Admissible) (y : ℝ) :
    ∃ N₀ : ℕ, max 64 (T.stepParameters y).n₀ ≤ N₀ ∧ ∀ (t n : ℕ) [NeZero n], N₀ ≤ n → ∃ U : TorusField n,
        IsAbelianWithCurvature quaternionI (planeForm 0 1) (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) U ∧
        IsCold (T.stepParameters y).threshold U ∧
        Real.pi ^ 2 ≤ actionAtLevel (T.stepParameters y).coupling (T.stepParameters y).side (t + 1)
          Finset.univ U := by
  obtain ⟨γ₀, hγ₀, hU⟩ := hA T hT
  obtain ⟨N, hN, ht⟩ := planeActionTest hT.σ_pos hγ₀ one_pos
  refine ⟨max N (T.stepParameters y).n₀, max_le_max hN le_rfl, fun t n _ hn => ?_⟩
  obtain ⟨U, hu, hc, ha⟩ := ht n (le_of_max_le_left hn)
    (a := (T.stepParameters y).coupling) (L := (T.stepParameters y).side) (k := t + 1) (le_trans (by norm_num) hT.L_ge)
    (fun hγ => hU t n 1 quaternionI 0 1 (hN.trans (le_of_max_le_left hn)) FamilyNorms.norm_quaternionI (by decide) hγ)
  exact ⟨U, hu, hc, by linarith [(abs_le.mp ha).1]⟩
theorem CouplingUniqueness.planeSumError {g : LocalDensity} {n : ℕ} [NeZero n] {U : TorusField n} {ε v : ℝ}
    (hb : ∀ Y : TorusSite n, |centered g n Y U - (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) ^ 2 / 2 * v| ≤
      ε * (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) ^ 2) :
    |∑ y, centered g n y U - 2 * Real.pi ^ 2 * v| ≤ 4 * Real.pi ^ 2 * ε := by
  let γ := 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hv : (n : ℝ) ^ 4 * γ ^ 2 = 4 * Real.pi ^ 2 := by
    unfold γ; rw [Nat.cast_one]
    field_simp
    <;> ring
  have hs : |∑ z, (centered g n z U - γ ^ 2 / 2 * v)| ≤ ∑ _ : TorusSite n, ε * γ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hb y)
  have hc : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 4 := by simp [TorusSite, ZMod.card]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at hs
  have e₁ : (n : ℝ) ^ 4 * (γ ^ 2 / 2 * v) = 2 * Real.pi ^ 2 * v := by linear_combination (v / 2) * hv
  have e₂ : (n : ℝ) ^ 4 * (ε * γ ^ 2) = 4 * Real.pi ^ 2 * ε := by linear_combination ε * hv
  rwa [e₁, e₂] at hs
theorem CouplingUniqueness.abs_sum_centered_div_le {g : LocalDensity} {n : ℕ} [NeZero n] {U : TorusField n} {ε A : ℝ}
    (hb : ∀ Y : TorusSite n, |centered g n Y U| ≤ ε * (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) ^ 2)
    (hA : Real.pi ^ 2 ≤ A) : |∑ y, centered g n y U| / A ≤ 4 * ε := by
  have hApos : 0 < A := lt_of_lt_of_le (pow_pos Real.pi_pos 2 : 0 < Real.pi ^ 2) hA
  have hs : |∑ y, centered g n y U| ≤ 4 * Real.pi ^ 2 * ε := by
    simpa only [mul_zero, sub_zero] using
      (planeSumError (g := g) (U := U) (n := n) (ε := ε) (v := 0) (by simpa only [mul_zero, sub_zero] using hb))
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hs) (by positivity)
  exact (div_le_iff₀ hApos).mpr (by nlinarith)

theorem CouplingUniqueness.couplingIsUnique_holds
    (hA : PlaneFields.LeastActionAtPlaneField) : CouplingUniqueness.CouplingIsUnique := by
  intro T hT y hy t x' x'' C C' g' g'' G' G'' N' N'' e; let p := T.stepParameters y
  have hp := hT.fits y hy; obtain ⟨N, hN, htest⟩ := exists_plane_field hA hT y
  have main (ε : ℝ) (hε : 0 < ε) : |x' - x''| ≤ 8 * ε := by
    obtain ⟨n₁, h₁⟩ := centered_small_at_planeField_uniform hp (AbelianSecondOrder.constant_nonneg hp one_pos G'.onSideOne) hε
    obtain ⟨n₂, h₂⟩ := centered_small_at_planeField_uniform hp (AbelianSecondOrder.constant_nonneg hp one_pos G''.onSideOne) hε
    let n := max N (max n₁ n₂); have hn₀ : p.n₀ ≤ n := (le_max_right _ _).trans (hN.trans (le_max_left _ _))
    haveI : NeZero n := ⟨by dsimp [n]; omega⟩
    obtain ⟨U, hab, hcold, hA⟩ := htest t n (le_max_left _ _)
    let A := actionAtLevel p.coupling p.side (t + 1) Finset.univ U
    have hpos : 0 < A := (pow_pos Real.pi_pos 2).trans_le hA
    have hd : (x' - x'') * A = ∑ y, centered g' n y U - ∑ y, centered g'' n y U := by
      dsimp [A]; linarith [e n hn₀ U hcold]
    have hs₁ := (div_le_iff₀ hpos).mp (abs_sum_centered_div_le (h₁ g' G' N' n (by dsimp [n]; omega) U hab) hA)
    have hs₂ := (div_le_iff₀ hpos).mp (abs_sum_centered_div_le (h₂ g'' G'' N'' n (by dsimp [n]; omega) U hab) hA)
    refine le_of_mul_le_mul_right ?_ hpos
    calc |x' - x''| * A = |(x' - x'') * A| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ |∑ y, centered g' n y U| + |∑ y, centered g'' n y U| := by rw [hd]; exact abs_sub _ _
      _ ≤ 8 * ε * A := by linarith only [hs₁, hs₂]
  by_contra hne; have hpos : 0 < |x' - x''| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [main (|x' - x''| / 16) (by positivity)]
end YangMills.Construction

noncomputable section
namespace YangMills.Construction.TorusLumps
open scoped Quaternion Topology
open Filter BlockAverages TorusFields
variable {n : ℕ}
private def planeLow : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def planeHigh : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
private def unitPlaneInt (u : Fin 6) (i j : Fin 4) : ℤ :=
  (if i = planeLow u ∧ j = planeHigh u then 1 else 0) - (if i = planeHigh u ∧ j = planeLow u then 1 else 0)
private def unitPlane (u : Fin 6) (i j : Fin 4) : ℝ := (unitPlaneInt u i j : ℝ)
private theorem unitPlaneInt_antisymm : ∀ u i j, unitPlaneInt u i j = - unitPlaneInt u j i := by decide
private theorem unitPlaneInt_ends : ∀ u w, unitPlaneInt u (planeLow w) (planeHigh w) = if u = w then 1 else 0 := by decide
private theorem unitPlaneInt_diag : ∀ u i, unitPlaneInt u i i = 0 := by decide
private theorem index_pairs_cover : ∀ i j : Fin 4, i = j ∨ ∃ w, (i = planeLow w ∧ j = planeHigh w) ∨ (i = planeHigh w ∧ j = planeLow w) := by
  decide
private theorem sum_upper_eq_sum_planes (f : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ u, f (planeLow u) (planeHigh u) := by
  simp [Fin.sum_univ_four, Fin.sum_univ_six, planeLow, planeHigh]; ring
private theorem antisymm_eq_sum_planes {M : Type} [AddCommGroup M] [Module ℝ M] (A : Fin 4 → Fin 4 → M)
    (hA : ∀ i j, A i j = - A j i) (i j : Fin 4) : A i j = ∑ u, unitPlane u i j • A (planeLow u) (planeHigh u) := by
  rcases index_pairs_cover i j with rfl | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h2 : (2 : ℝ) • A i i = 0 := by simpa only [two_smul, add_eq_zero_iff_eq_neg] using! hA i i
    simp [unitPlane, unitPlaneInt_diag, ((smul_eq_zero.mp h2).resolve_left two_ne_zero : A i i = 0)]
  · simp [unitPlane, unitPlaneInt_ends, ite_smul]
  · rw [hA (planeHigh w) (planeLow w)]
    simp [unitPlane, unitPlaneInt_antisymm _ (planeHigh w) (planeLow w), unitPlaneInt_ends, ite_smul, neg_ite]
open AbelianSecondOrder (symmetricAngle linearPotential_curvatureAlong)
private theorem linearPotential_eq_sum_planes (A : Fin 4 → Fin 4 → imaginaryQuaternions) (hA : ∀ i j, A i j = - A j i)
    (c : (Fin 4 → ℤ) × Fin 4) :
    linearPotential A c = ∑ u, symmetricAngle (unitPlane u) c • A (planeLow u) (planeHigh u) := by
  have e (ν) : ((c.1 ν : ℤ) : ℝ) • A ν c.2 =
      ∑ u, (((c.1 ν : ℤ) : ℝ) * unitPlane u ν c.2) • A (planeLow u) (planeHigh u) := by
    conv_lhs => rw [antisymm_eq_sum_planes A hA ν c.2]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [smul_smul]
  simp only [linearPotential, e]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [symmetricAngle, Finset.sum_smul, Finset.smul_sum, mul_smul]
private def reflectionSign (a x : Fin 4) : ℤ := if x = a then -1 else 1
private theorem reflectionSign_in_plane : ∀ (a : Fin 4) (u : Fin 6) (i j : Fin 4), (a = planeLow u ∨ a = planeHigh u) →
    reflectionSign a i * reflectionSign a j * unitPlaneInt u i j = - unitPlaneInt u i j := by decide
private theorem reflectionSign_off_plane : ∀ (a : Fin 4) (u : Fin 6) (i j : Fin 4), a ≠ planeLow u → a ≠ planeHigh u →
    reflectionSign a i * reflectionSign a j * unitPlaneInt u i j = unitPlaneInt u i j := by decide
private theorem exists_axis_separating : ∀ u v : Fin 6, u ≠ v → ∃ a, (a = planeLow u ∨ a = planeHigh u) ∧ a ≠ planeLow v ∧ a ≠ planeHigh v := by
  decide
private theorem exists_perm_to_plane (u : Fin 6) : ∃ p : Equiv.Perm (Fin 4), ∀ x y, unitPlaneInt 0 (p x) (p y) = unitPlaneInt u x y := by
  fin_cases u
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 1 3 * Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩
private theorem quadratic_two_planes (c : Fin 6 → Fin 6 → ℝ) (u v : Fin 6) (a b : ℝ) :
    ∑ w, ∑ w', ((a * (if u = w then 1 else 0)) + (b * (if v = w then 1 else 0))) *
        ((a * (if u = w' then 1 else 0)) + (b * (if v = w' then 1 else 0))) * c w w' =
      a * a * c u u + a * b * c u v + b * a * c v u + b * b * c v v := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib]; simp [mul_ite, ite_mul]; ring
private def unitFluxCurvature (n : ℕ) : ℝ := 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2
theorem invariantFamilyCurvatureForm_of_secondOrder (hi : SecondOrderAtAbelianFields)
    (hW : AbelianFieldOfAnglesHasCurvature) : InvariantFamilyCurvatureForm := by
  intro ℓ hfit C h hh hcar
  obtain ⟨hT, hInner, hSym, hS, hV⟩ := hi ℓ hfit C h hh; refine ⟨hT, ?_⟩
  set q : (Fin 4 → ℤ) × Fin 4 → (Fin 4 → ℤ) × Fin 4 → ℝ := fun c c' => secondDerivLimit h c c' quaternionI quaternionI with hq
  have hQ (c) (c') (X) (X') : secondDerivLimit h c c' X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * q c c' := hInner c c' X X'
  have hqs (c) (c') : q c c' = q c' c := hSym c c' quaternionI quaternionI
  set T : Fin 6 → Fin 6 → ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) → ℝ :=
    fun u v cc => symmetricAngle (unitPlane u) cc.1 * symmetricAngle (unitPlane v) cc.2 * q cc.1 cc.2 with hTdef
  have hPlaneAnti (u) (i) (j) : unitPlane u i j = - unitPlane u j i := by
    rw [unitPlane, unitPlane, unitPlaneInt_antisymm, Int.cast_neg]
  have hAlong (ω : Fin 4 → Fin 4 → ℝ) (hω : ∀ i j, ω i j = - ω j i) (X : imaginaryQuaternions) (μ ν : Fin 4) :
      curvatureAlong X ω μ ν = - curvatureAlong X ω ν μ := by
    simp only [curvatureAlong]; rw [hω μ ν, neg_smul]
  have hTs (u) (v) : Summable (T u v) := by
    have hsum := hS (curvatureAlong quaternionI (unitPlane u)) (curvatureAlong quaternionI (unitPlane v))
      (hAlong _ (hPlaneAnti u) _) (hAlong _ (hPlaneAnti v) _)
    refine hsum.congr fun cc => ?_; rw [linearPotential_curvatureAlong, linearPotential_curvatureAlong, hQ]
    simp only [hTdef, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right, TopAux.inner_quaternionUnitI_self]
    ring
  set c : Fin 6 → Fin 6 → ℝ := fun u v => ∑' cc, T u v cc with hcdef
  have hc (u v) : HasSum (T u v) (c u v) := (hTs u v).hasSum
  have hcs (u) (v) : c u v = c v u := by
    simp only [hcdef]; rw [← (Equiv.prodComm _ _).tsum_eq (T v u)]
    refine tsum_congr fun cc => ?_; simp only [hTdef, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hqs cc.2 cc.1]; ring
  have hgen : ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions, (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) →
      HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
        secondDerivLimit h cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2))
        (∑ u, ∑ v, inner ℝ (A (planeLow u) (planeHigh u) : ℍ[ℝ]) (A' (planeLow v) (planeHigh v) : ℍ[ℝ]) * c u v) := fun A A' hA hA' => by
    refine HasSum.congr_fun (hasSum_sum fun u _ => hasSum_sum fun v _ =>
      (hc u v).mul_left (inner ℝ (A (planeLow u) (planeHigh u) : ℍ[ℝ]) (A' (planeLow v) (planeHigh v) : ℍ[ℝ]))) fun cc => ?_
    rw [hQ, linearPotential_eq_sum_planes A hA, linearPotential_eq_sum_planes A' hA']
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_mul, hTdef]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  set Qf : (Fin 4 → Fin 4 → ℝ) → ℝ :=
    fun ω => ∑ u, ∑ v, ω (planeLow u) (planeHigh u) * ω (planeLow v) (planeHigh v) * c u v with hQf
  have hval (ω : Fin 4 → Fin 4 → ℝ) (hω : ∀ i j, ω i j = - ω j i) : HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) ×
    ((Fin 4 → ℤ) × Fin 4) => secondDerivLimit h cc.1 cc.2 (linearPotential (curvatureAlong quaternionI ω) cc.1)
    (linearPotential (curvatureAlong quaternionI ω) cc.2)) (Qf ω) := by
    have pair (a b : ℝ) : inner ℝ (a • (quaternionI : ℍ[ℝ])) (b • (quaternionI : ℍ[ℝ])) = a * b := by
      rw [real_inner_smul_left, real_inner_smul_right, TopAux.inner_quaternionUnitI_self, mul_one]
    simpa only [hQf, curvatureAlong, Submodule.coe_smul, pair] using
      hgen _ _ (hAlong ω hω quaternionI) (hAlong ω hω quaternionI)
  have hγ : Tendsto unitFluxCurvature atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_natCast_atTop_atTop)
  have hinv (ω : Fin 4 → Fin 4 → ℝ) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (hω : ∀ i j, ω i j = - ω j i) (hz : ∀ i j, ∃ z : ℤ, ω i j = z) :
      Qf (fun a b => (s a : ℝ) * (s b : ℝ) * ω (p a) (p b)) = Qf ω := by
    set ω' : Fin 4 → Fin 4 → ℝ := fun a b => (s a : ℝ) * (s b : ℝ) * ω (p a) (p b) with hω'def
    have hω' (i) (j) : ω' i j = - ω' j i := by
      simp only [hω'def]; rw [hω (p i) (p j)]; ring
    have hz1 (i) (j) : ∃ z : ℤ, ((1 : ℕ) : ℝ) * ω i j = z :=
      match hz i j with | ⟨z, hz'⟩ => ⟨z, by simp [hz']⟩
    obtain ⟨v, hv, hb⟩ := hV ω quaternionI hω FamilyNorms.norm_quaternionI
    obtain ⟨v', hv', hb'⟩ := hV ω' quaternionI hω' FamilyNorms.norm_quaternionI
    rw [← hv.unique (hval ω hω), ← hv'.unique (hval ω' hω')]; refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨n₁, hn₁⟩ := hb (ε / 4) (by positivity); obtain ⟨n₂, hn₂⟩ := hb' (ε / 4) (by positivity)
    have small (w : Fin 4 → Fin 4 → ℝ) : ∀ᶠ n in atTop, ∀ i j, |unitFluxCurvature n * w i j| < ℓ.threshold := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      simpa using ((hγ.mul_const (w i j)).abs.eventually_lt_const (by simpa using hfit.σ_pos :
        |0 * w i j| < ℓ.threshold))
    obtain ⟨n, hn, hsm, hsm'⟩ :=
      ((eventually_ge_atTop (max (max n₁ n₂) (max ℓ.n₀ 1))).and ((small ω).and (small ω'))).exists
    obtain ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩⟩ := (max_le_iff.mp hn).imp max_le_iff.mp max_le_iff.mp
    haveI : NeZero n := ⟨by omega⟩
    have hVa : IsAbelianWithCurvature quaternionI ω (unitFluxCurvature n) (abelianFieldOfAngles n quaternionI
      (unitFluxCurvature n) ω) := hW n quaternionI ω 1 FamilyNorms.norm_quaternionI hω hz1
    obtain ⟨V', hcarry, hVa'⟩ := isometryRotatesCurvature_holds n quaternionI ω (unitFluxCurvature n) _ p s hs hω hVa
    have hsum := hcar n hn3 _ _ _
      (fun x i j hij => (AbelianSecondOrder.curvature_le_of_abelian FamilyNorms.norm_quaternionI hVa x hij).trans_lt (hsm i j))
      (fun x i j hij => (AbelianSecondOrder.curvature_le_of_abelian FamilyNorms.norm_quaternionI hVa' x hij).trans_lt (hsm' i j))
      hcarry
    have a1 := CouplingUniqueness.planeSumError (n := n) (g := h) (v := v) (ε := ε / 4) (hn₁ n hn1 _ hVa)
    have a2 := CouplingUniqueness.planeSumError (n := n) (g := h) (v := v') (ε := ε / 4) (hn₂ n hn2 _ hVa')
    rw [hsum] at a2
    have hp : 0 < 2 * Real.pi ^ 2 := by positivity
    obtain ⟨l1, u1⟩ := abs_le.mp a1; obtain ⟨l2, u2⟩ := abs_le.mp a2
    exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hp, le_of_mul_le_mul_left (by linarith) hp⟩
  have coef (u) (w) : unitPlane u (planeLow w) (planeHigh w) = if u = w then 1 else 0 := by
    simp [unitPlane, unitPlaneInt_ends]
  have hoff (u) (v) (huv : u ≠ v) : c u v = 0 := by
    obtain ⟨a, ha, ha1, ha2⟩ := exists_axis_separating u v huv
    have hs : ∀ a i, reflectionSign a i = 1 ∨ reflectionSign a i = -1 := by decide
    let w (i j) := 1 * unitPlane u i j + 1 * unitPlane v i j
    have h1 := hinv w 1 (reflectionSign a) (hs a)
      (fun i j => by unfold w; rw [hPlaneAnti u i j, hPlaneAnti v i j]; ring)
      (fun i j => ⟨unitPlaneInt u i j + unitPlaneInt v i j, by simp [w, unitPlane]⟩)
    have flip (i j) : (reflectionSign a i : ℝ) * reflectionSign a j * w i j =
        (-1) * unitPlane u i j + 1 * unitPlane v i j := by
      simp only [w, unitPlane, one_mul, mul_add]
      exact_mod_cast (show reflectionSign a i * reflectionSign a j * unitPlaneInt u i j +
          reflectionSign a i * reflectionSign a j * unitPlaneInt v i j =
          -1 * unitPlaneInt u i j + unitPlaneInt v i j by
        rw [reflectionSign_in_plane a u i j ha, reflectionSign_off_plane a v i j ha1 ha2, neg_one_mul])
    simp only [Equiv.Perm.coe_one, id_eq, flip] at h1
    unfold w at h1; simp only [hQf, coef] at h1
    rw [quadratic_two_planes, quadratic_two_planes] at h1; linarith [hcs u v]
  have hdiag (u) : c u u = c 0 0 := by
    obtain ⟨p, hp⟩ := exists_perm_to_plane u
    have eq (i j) : unitPlane 0 (p i) (p j) = unitPlane u i j := by simp [unitPlane, hp]
    have h1 := hinv (unitPlane 0) p (fun _ => 1) (fun _ => Or.inl rfl)
      (hPlaneAnti 0) (fun i j => ⟨unitPlaneInt 0 i j, rfl⟩)
    simpa [hQf, eq, coef, ite_mul, mul_ite] using h1
  refine ⟨c 0 0, fun A A' hA hA' => ?_⟩; have hs := hgen A A' hA hA'
  have e : c 0 0 * curvaturePairing A A' =
      ∑ u, ∑ v, inner ℝ (A (planeLow u) (planeHigh u) : ℍ[ℝ]) (A' (planeLow v) (planeHigh v) : ℍ[ℝ]) * c u v := by
    simp only [curvaturePairing]
    rw [sum_upper_eq_sum_planes (fun i j => inner ℝ (A i j : ℍ[ℝ]) (A' i j : ℍ[ℝ])), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Fintype.sum_eq_single u]
    · rw [hdiag u, mul_comm]
    · intro v hv; rw [hoff u v hv.symm, mul_zero]
  simpa only [e] using hs
end YangMills.Construction.TorusLumps
end
