import YangMills.Minimizers.Chains.HomotopyFormulaProof
import YangMills.Foundations.Analysis.RealClamping
import YangMills.Minimizers.Defects.AShellIsFilled
import YangMills.Minimizers.Defects.ASegmentInTheGroup
import YangMills.Polymers.Chains.LeastQuarticGaugeProof
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.ShellFilling
open BlockAverages LatticeFractionalIntegration ShellOrthant GroupPaths ShellFilling
open LeastQuarticGauge (distOne distOne_nonneg distOne_one mem_bondsOf mem_orientedPlaquettesOf)

theorem plaquetteDefect_mono {P Q : Finset Lattice4} (X : Lattice4 → Fin 4 → UnitQuaternion)
    (h : P ⊆ Q) : plaquetteDefect P X ≤ plaquetteDefect Q X := LeastQuarticGauge.plaquetteEnergy_mono h X

namespace Interpolation
abbrev Site : Type := Lattice4
-- The product norm on the lattice is the largest absolute coordinate.
theorem step_norm_bounds (x : Site) (j : Fin 4) : |‖x + basisVector j‖ - ‖x‖| ≤ 1 := by
  have hstep : ‖basisVector j‖ = 1 := by rw [basisVector, Pi.norm_single, Int.norm_eq_abs]; norm_num
  have h := abs_norm_sub_norm_le (x + basisVector j) x; rwa [add_sub_cancel_left, hstep] at h
theorem isBeyondSupDist_iff {r : ℝ} (hr : 0 < r) (x : Site) : IsBeyondSupDist 0 r x ↔ r ≤ ‖x‖ := by
  simp only [IsBeyondSupDist, Pi.zero_apply, sub_zero, ← not_lt, pi_norm_lt_iff hr, Int.norm_eq_abs, not_forall]
theorem isWithinSupDist_iff (r : ℝ) (x : Site) : IsWithinSupDist 0 r x ↔ ‖x‖ ≤ r := by
  simp only [IsWithinSupDist, Pi.zero_apply, sub_zero, pi_norm_le_iff_of_nonempty, Int.norm_eq_abs]
theorem isInShellOrthant_univ_iff (l : ℝ) (hl : 0 < l) (x : Site) :
    IsInShellOrthant l Finset.univ x ↔ 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l := by
  rw [← isBeyondSupDist_iff (r := 1.1 * l) (by positivity), ← isWithinSupDist_iff, and_comm]
  simp only [IsInShellOrthant, IsBeyondSupDist, IsWithinSupDist, orthantLower, Pi.zero_apply,
    Finset.mem_univ, if_true, sub_zero, abs_le]
-- Both the radial cutoff and the slab interpolation use a clipped linear ramp.
def rampWeight (a d t : ℝ) : ℝ := min 1 (max 0 ((t - a) / d))
theorem rampWeight_nonneg (a d t : ℝ) : 0 ≤ rampWeight a d t := le_min zero_le_one (le_max_left _ _)
theorem rampWeight_le_one (a d t : ℝ) : rampWeight a d t ≤ 1 := min_le_left _ _
theorem rampWeight_eq_zero {a d t : ℝ} (hd : 0 < d) (ht : t ≤ a) : rampWeight a d t = 0 := by
  have h : (t - a) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
  rw [rampWeight, max_eq_left h, min_eq_right zero_le_one]
theorem rampWeight_eq_one {a d t : ℝ} (hd : 0 < d) (ht : a + d ≤ t) : rampWeight a d t = 1 := by
  have h : 1 ≤ (t - a) / d := (le_div_iff₀ hd).mpr (by linarith); exact min_eq_left (h.trans (le_max_right _ _))
theorem rampWeight_lipschitz (a : ℝ) {d : ℝ} (hd : 0 < d) (t t' : ℝ) :
    |rampWeight a d t - rampWeight a d t'| ≤ |t - t'| / d := by
  refine (abs_min_max_sub_le _ _ _ _).trans_eq ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd]
theorem sum_indicator_le {α : Type} [DecidableEq α] (R B : Finset α) (f : α → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ R, (if b ∈ B then f b else 0) ≤ ∑ b ∈ B, f b := by
  rw [← Finset.sum_filter]; refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => hf b
  exact @fun b hb => (Finset.mem_filter.1 hb).2
theorem card_le_of_norm_le (l : ℝ) (hl : 100 ≤ l) (P : Finset Site)
    (hP : ∀ x ∈ P, ‖x‖ ≤ 1.9 * l) : (P.card : ℝ) ≤ (4 * l) ^ 4 := by
  let r := ⌊1.9 * l⌋₊
  have hsub : P ⊆ centredCube (2 * r + 1) := by
    refine @fun x hx => (centredCube_mem_of_side_eq (r := r) rfl).mpr fun i => ?_
    rw [← Int.natCast_natAbs, Int.ofNat_le]; apply Nat.le_floor
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.norm_eq_abs] using (norm_le_pi_norm x i).trans (hP x hx)
  have h := Finset.card_le_card hsub; rw [centredCube_card_of_odd (⟨r, rfl⟩ : Odd (2 * r + 1))] at h
  refine (Nat.cast_le.mpr h : (P.card : ℝ) ≤ ((2 * r + 1) ^ 4 : ℕ)).trans ?_; push_cast
  have hr : (r : ℝ) ≤ 1.9 * l := Nat.floor_le (by linarith)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4
theorem sq_le_three_mul (g G u v : ℝ) (hg : 0 ≤ g) (h : g ≤ G + u + v) : g ^ 2 ≤ 3 * G ^ 2 + 3 * u ^ 2 + 3 * v ^ 2 := by
  have h1 : g ^ 2 ≤ (G + u + v) ^ 2 := pow_le_pow_left₀ hg h 2
  nlinarith [sq_nonneg (G - u), sq_nonneg (G - v), sq_nonneg (u - v)]
/-- Compare the two paths across the plaquette. Both first edges start at the
same vertex, so only the second edge of each path needs a weight correction. -/
theorem plaquette_sq_bound (Φ : ℝ → UnitQuaternion → UnitQuaternion)
    (hΦ : ∀ s g, 0 ≤ s → s ≤ 1 → distOne g ≤ 1 / 2 → ‖(Φ s g : ℍ[ℝ]) - straightSegment s g‖ ≤ distOne g ^ 2)
    (l t u v : ℝ) (hl : 0 < l) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (du : |u - t| ≤ 4 / l) (dv : |v - t| ≤ 4 / l)
    (a b c d : UnitQuaternion) (ha : distOne a ≤ 1 / 2) (hb : distOne b ≤ 1 / 2)
    (hc : distOne c ≤ 1 / 2) (hd : distOne d ≤ 1 / 2) :
    distOne (Φ t a * Φ u b * (Φ v c)⁻¹ * (Φ t d)⁻¹) ^ 2 ≤ 3 * distOne (a * b * c⁻¹ * d⁻¹) ^ 2 +
      (144 / l ^ 2 * (distOne a ^ 2 + distOne b ^ 2 + distOne c ^ 2 + distOne d ^ 2) +
       1452 * (distOne a ^ 4 + distOne b ^ 4 + distOne c ^ 4 + distOne d ^ 4)) := by
  have pair (x y : UnitQuaternion) (s : ℝ) (hx : distOne x ≤ 1 / 2) (hy : distOne y ≤ 1 / 2)
      (hs : 0 ≤ s) (hs' : s ≤ 1) (ds : |s - t| ≤ 4 / l) :
      ‖((Φ t x * Φ s y : UnitQuaternion) : ℍ[ℝ]) - straightSegment t (x * y)‖ ≤
        4 / l * distOne y + 11 * (distOne x ^ 2 + distOne y ^ 2) := by
    have hY : ‖(Φ s y : ℍ[ℝ]) - straightSegment t y‖ ≤ distOne y ^ 2 + 4 / l * distOne y := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (straightSegment s y) _).trans (add_le_add (hΦ s y hs hs' hy) ?_)
      rw [straightSegment, straightSegment, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ds (distOne_nonneg y)
    have cross : straightSegment t x * straightSegment t y - straightSegment t (x * y) =
        (t * t - t) • (((x : ℍ[ℝ]) - 1) * ((y : ℍ[ℝ]) - 1)) := by
      simp only [straightSegment, Submonoid.coe_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, sub_mul, mul_sub]
      module
    have hcross : ‖straightSegment t x * straightSegment t y - straightSegment t (x * y)‖ ≤ distOne x * distOne y := by
      rw [cross, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_le]; constructor <;> nlinarith)).trans
        (norm_mul_le _ _)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (straightSegment t x * straightSegment t y) _).trans ?_
    rw [Submonoid.coe_mul, show (Φ t x : ℍ[ℝ]) * Φ s y - straightSegment t x * straightSegment t y =
        ((Φ t x : ℍ[ℝ]) - straightSegment t x) * Φ s y +
        straightSegment t x * ((Φ s y : ℍ[ℝ]) - straightSegment t y) by noncomm_ring]
    have hX := (straightSegment_norm_bounds t x ht ht' hx).2.1
    have hA : ‖((Φ t x : ℍ[ℝ]) - straightSegment t x) * Φ s y‖ ≤ distOne x ^ 2 := by
      simpa only [CStarRing.norm_mul_coe_unitary] using hΦ t x ht ht' hx
    refine (add_le_add (norm_add_le_of_le hA (norm_mul_le_of_le hX hY)) hcross).trans ?_
    nlinarith only [sq_nonneg (distOne x - distOne y), sq_nonneg (distOne x), sq_nonneg (distOne y)]
  have edge (p q r w : UnitQuaternion) :
      distOne (p * q * r⁻¹ * w⁻¹) = ‖((p * q : UnitQuaternion) : ℍ[ℝ]) - (w * r : UnitQuaternion)‖ := by
    rw [mul_assoc (p * q), ← mul_inv_rev, distOne, GaugeFixing.norm_mul_inv_sub_one]
  rw [edge, edge]
  set a₁ := distOne a; set a₂ := distOne b
  set a₃ := distOne c; set a₄ := distOne d
  set S := a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 with hS
  have h5 := sq_le_three_mul _ ‖((a * b : UnitQuaternion) : ℍ[ℝ]) - (d * c : UnitQuaternion)‖
    (4 / l * (a₂ + a₃)) (11 * S) (norm_nonneg (((Φ t a * Φ u b : UnitQuaternion) : ℍ[ℝ]) - (Φ t d * Φ v c : UnitQuaternion))) (by
      have hmid : ‖straightSegment t (a * b) - straightSegment t (d * c)‖ ≤
          ‖((a * b : UnitQuaternion) : ℍ[ℝ]) - (d * c : UnitQuaternion)‖ := by
        rw [straightSegment, straightSegment, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_of_le_one_left (norm_nonneg _) ht'
      refine (norm_sub_le_norm_sub_add_norm_sub _ (straightSegment t (a * b)) _).trans ?_
      refine (add_le_add (pair a b u ha hb hu hu' du)
        ((norm_sub_le_norm_sub_add_norm_sub _ (straightSegment t (d * c)) _).trans
          (add_le_add hmid ((norm_sub_rev _ _).trans_le (pair d c v hd hc hv hv' dv))))).trans_eq ?_
      unfold S a₁ a₂ a₃ a₄
      ring)
  have h7 : 3 * (4 / l * (a₂ + a₃)) ^ 2 ≤ 144 / l ^ 2 * S := by
    rw [mul_pow, div_pow]
    have h : (a₂ + a₃) ^ 2 ≤ 3 * S := by
      rw [hS]; nlinarith only [sq_nonneg (a₂ - a₃), sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃, sq_nonneg a₄]
    linear_combination (48 / l ^ 2) * h
  have h8 : S ^ 2 ≤ 4 * (a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4 + a₄ ^ 4) := by
    rw [hS]
    nlinarith [sq_nonneg (a₁ ^ 2 - a₂ ^ 2), sq_nonneg (a₁ ^ 2 - a₃ ^ 2), sq_nonneg (a₁ ^ 2 - a₄ ^ 2),
      sq_nonneg (a₂ ^ 2 - a₃ ^ 2), sq_nonneg (a₂ ^ 2 - a₄ ^ 2), sq_nonneg (a₃ ^ 2 - a₄ ^ 2)]
  linarith only [h5, h7, h8]
private lemma plaquette_regions {l : ℝ} {D Sh P₀ : Finset Site} (hl : 100 ≤ l)
    (hSh : ∀ x, x ∈ Sh ↔ x ∈ D ∧ IsBeyondSupDist 0 l x)
    (hP₀ : ∀ x, x ∈ P₀ ↔ 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l)
    (w : Site → ℝ) (h0 : ∀ x, ‖x‖ ≤ 1.2 * l → w x = 0) (h1 : ∀ x, 1.2 * l + 0.6 * l ≤ ‖x‖ → w x = 1)
    {y : Site} {μ ν : Fin 4} (hp : (y, μ, ν) ∈ orientedPlaquettesOf D) :
    (w y = 0 ∧ w (y + basisVector μ) = 0 ∧ w (y + basisVector ν) = 0) ∨
      (y, μ, ν) ∈ orientedPlaquettesOf Sh ∧
        ((w y = 1 ∧ w (y + basisVector μ) = 1 ∧ w (y + basisVector ν) = 1) ∨
          (y, μ, ν) ∈ orientedPlaquettesOf P₀) := by
  obtain ⟨c0, cne, c1, c2, c3⟩ := mem_orientedPlaquettesOf.1 hp
  obtain ⟨b01, b10⟩ := abs_le.mp (step_norm_bounds y μ)
  obtain ⟨b02, b20⟩ := abs_le.mp (step_norm_bounds y ν)
  have cover (S : Finset Site) (h : ∀ x ∈ D, |‖x‖ - ‖y‖| ≤ 2 → x ∈ S) : (y, μ, ν) ∈ orientedPlaquettesOf S := by
    obtain ⟨b13, b31⟩ := abs_le.mp (step_norm_bounds (y + basisVector μ) ν)
    refine mem_orientedPlaquettesOf.2 ⟨h y c0 (by simp), cne, h _ c1 ?_, h _ c2 ?_, h _ c3 ?_⟩
    all_goals simp only [abs_le]; constructor <;> linarith
  by_cases cA : ‖y‖ < 1.15 * l
  · exact .inl ⟨h0 _ (by linarith), h0 _ (by linarith), h0 _ (by linarith)⟩
  refine .inr ⟨cover Sh ?_, ?_⟩
  · intro x hx hd
    exact (hSh x).2 ⟨hx, (isBeyondSupDist_iff (by linarith : 0 < l) x).2 (by linarith [(abs_le.mp hd).1])⟩
  by_cases cB : 1.85 * l < ‖y‖
  · exact .inl ⟨h1 _ (by linarith), h1 _ (by linarith), h1 _ (by linarith)⟩
  refine .inr (cover P₀ fun x _ hd => (hP₀ x).2 ?_)
  obtain ⟨lo, hi⟩ := abs_le.mp hd
  constructor <;> linarith

private lemma transition_plaquette {l : ℝ} (hl : 0 < l)
    (Φ : ℝ → UnitQuaternion → UnitQuaternion)
    (hnear : ∀ s g, 0 ≤ s → s ≤ 1 → distOne g ≤ 1 / 2 → ‖(Φ s g : ℍ[ℝ]) - straightSegment s g‖ ≤ distOne g ^ 2)
    (w : Site → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (wstep : ∀ x j, |w (x + basisVector j) - w x| ≤ 4 / l)
    (Z : Site → Fin 4 → UnitQuaternion) {P₀ : Finset Site}
    (hab : ∀ x i, (x, i) ∈ bondsOf P₀ → distOne (Z x i) ≤ 1 / 2)
    {y : Site} {μ ν : Fin 4} (hp : (y, μ, ν) ∈ orientedPlaquettesOf P₀) :
    distOne (latticePlaquette (fun x i => Φ (w x) (Z x i)) y μ ν) ^ 2 ≤
      3 * distOne (latticePlaquette Z y μ ν) ^ 2 +
        (144 / l ^ 2 * PatchCurls.boundarySum (fun b => distOne (Z b.1 b.2) ^ 2) (y, μ, ν) +
         1452 * PatchCurls.boundarySum (fun b => distOne (Z b.1 b.2) ^ 4) (y, μ, ν)) := by
  obtain ⟨b1, b2, b3, b4⟩ := PatchCurls.bonds_mem_bondsOf hp
  simp only [PatchCurls.boundarySum, PatchCurls.firstBond, PatchCurls.secondBond,
    PatchCurls.thirdBond, PatchCurls.fourthBond, latticePlaquette]
  exact plaquette_sq_bound Φ hnear l (w y) (w (y + basisVector μ)) (w (y + basisVector ν))
    hl (hw0 _) (hw1 _) (hw0 _) (hw1 _) (hw0 _) (hw1 _) (wstep y μ) (wstep y ν)
    (Z y μ) (Z (y + basisVector μ) ν) (Z (y + basisVector ν) μ) (Z y ν)
    (hab y μ b1) (hab (y + basisVector μ) ν b2) (hab (y + basisVector ν) μ b3) (hab y ν b4)

theorem exists_filled_config
    (l : ℝ) (D Sh P₀ : Finset Site) (X : Site → Fin 4 → UnitQuaternion) (γ : Site → UnitQuaternion) (A ε : ℝ)
    (hl : 100 ≤ l) (hSh : ∀ x, x ∈ Sh ↔ x ∈ D ∧ IsBeyondSupDist 0 l x)
    (hP₀ : ∀ x, x ∈ P₀ ↔ 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l) (hsum : plaquetteDefect Sh X ≤ ε ^ 2)
    (hZ : ∑ b ∈ bondsOf P₀, distOne (latticeGaugeTransform γ X b.1 b.2) ^ 4 ≤ A ^ 4) (hA0 : 0 ≤ A)
    (hA : A ≤ 1 / 2) : ∃ X' : Site → Fin 4 → UnitQuaternion, (∀ x, IsBeyondSupDist 0 (1.9 * l) x → X' x = X x) ∧
      plaquetteDefect D X' ≤ 3 * ε ^ 2 + 72720 * A ^ 2 := by
  have hl0 : 0 < l := by linarith
  obtain ⟨Φ, hΦ0, hΦ1, hnear, -⟩ := GroupPaths.existsPathFromOne
  set Z : Site → Fin 4 → UnitQuaternion := latticeGaugeTransform γ X with hZdef
  let w (x : Site) := rampWeight (1.2 * l) (0.6 * l) ‖x‖
  have hd : 0 < 0.6 * l := by positivity
  have hw0 (x) : 0 ≤ w x := rampWeight_nonneg _ _ _
  have hw1 (x) : w x ≤ 1 := rampWeight_le_one _ _ _
  have wstep (x : Site) (j : Fin 4) : |w (x + basisVector j) - w x| ≤ 4 / l := by
    refine (rampWeight_lipschitz (1.2 * l) hd _ _).trans ?_
    rw [div_le_div_iff₀ hd hl0]; nlinarith [step_norm_bounds x j]
  -- The initial vertex of a positive bond determines its weight. The inverse
  -- gauge may be taken everywhere since the interior constraint is on curvature.
  set Z' : Site → Fin 4 → UnitQuaternion := fun x j => Φ (w x) (Z x j) with hZ'
  refine ⟨latticeGaugeTransform (fun x => (γ x)⁻¹) Z', ?_, ?_⟩
  · intro x h1; funext j; rw [isBeyondSupDist_iff (r := 1.9 * l) (by positivity)] at h1
    have e1 : w x = 1 := rampWeight_eq_one hd (by linarith)
    simp only [latticeGaugeTransform, hZ', e1, hΦ1, hZdef]; group
  · -- Compare the two energies in the gauge where the shell bonds are small.
    change LeastQuarticGauge.plaquetteEnergy D (latticeGaugeTransform (fun x => (γ x)⁻¹) Z') ≤ _
    rw [LeastQuarticGauge.plaquetteEnergy_gaugeTransform]
    have hsumZ : LeastQuarticGauge.plaquetteEnergy Sh Z ≤ ε ^ 2 :=
      (LeastQuarticGauge.plaquetteEnergy_gaugeTransform Sh γ X).trans_le hsum
    set a : Site × Fin 4 → ℝ := fun b => distOne (Z b.1 b.2) with ha
    have hZ4 : ∑ b ∈ bondsOf P₀, a b ^ 4 ≤ A ^ 4 := hZ
    have hab (b) (hb : b ∈ bondsOf P₀) : a b ≤ 1 / 2 := by
      have h1 : a b ^ 4 ≤ ∑ b ∈ bondsOf P₀, a b ^ 4 :=
        Finset.single_le_sum (f := fun b => a b ^ 4) (fun b _ => by positivity) hb
      exact (le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hA0 (h1.trans hZ4)).trans hA
    set F : Site × Fin 4 × Fin 4 → ℝ := fun p =>
      144 / l ^ 2 * PatchCurls.boundarySum (fun b => a b ^ 2) p +
        1452 * PatchCurls.boundarySum (fun b => a b ^ 4) p with hF
    have hF0 (p) : 0 ≤ F p := by simp only [hF, PatchCurls.boundarySum]; positivity
    let Dp (p : Site × Fin 4 × Fin 4) := distOne (latticePlaquette Z p.1 p.2.1 p.2.2) ^ 2
    have hDp0 (p) : 0 ≤ Dp p := sq_nonneg _
    have point : ∀ p ∈ orientedPlaquettesOf D, distOne (latticePlaquette Z' p.1 p.2.1 p.2.2) ^ 2 ≤
          3 * (if p ∈ orientedPlaquettesOf Sh then Dp p else 0) +
            (if p ∈ orientedPlaquettesOf P₀ then F p else 0) := by
      rintro ⟨y, μ, ν⟩ hp
      simp only
      have hzero : 0 ≤ (if (y, μ, ν) ∈ orientedPlaquettesOf P₀ then F (y, μ, ν) else 0) :=
        ite_nonneg (hF0 _) le_rfl
      rcases plaquette_regions hl hSh hP₀ w (fun _ => rampWeight_eq_zero hd) (fun _ => rampWeight_eq_one hd) hp
        with ⟨z0, z1, z2⟩ | ⟨hSmem, hcases⟩
      · have e : latticePlaquette Z' y μ ν = 1 := by simp [latticePlaquette, hZ', z0, z1, z2, hΦ0]
        rw [e, distOne_one, zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg (mul_nonneg (by norm_num) (ite_nonneg (hDp0 _) le_rfl)) hzero
      rw [if_pos hSmem]
      rcases hcases with ⟨z0, z1, z2⟩ | hPmem
      · have e : latticePlaquette Z' y μ ν = latticePlaquette Z y μ ν := by
          simp only [latticePlaquette, hZ', z0, z1, z2, hΦ1]
        rw [e]; exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (hDp0 (y, μ, ν)) (by norm_num)) hzero
      rw [if_pos hPmem]
      simp only [hZ', Dp, hF, ha] at hab ⊢
      exact transition_plaquette hl0 Φ hnear w hw0 hw1 wstep Z (fun x i => hab (x,i)) hPmem
    have hS1 := (sum_indicator_le (orientedPlaquettesOf D) (orientedPlaquettesOf Sh) Dp hDp0).trans hsumZ
    have hS2 := sum_indicator_le (orientedPlaquettesOf D) (orientedPlaquettesOf P₀) F hF0
    set B := bondsOf P₀ with hB
    have f2 := PatchCurls.sum_boundarySum_le_twelve (P := P₀) (fun b => a b ^ 2) (fun _ => sq_nonneg _)
    have f4 := PatchCurls.sum_boundarySum_le_twelve (P := P₀) (fun b => a b ^ 4) (fun b => by positivity)
    have hcardP : (P₀.card : ℝ) ≤ (4 * l) ^ 4 := card_le_of_norm_le l hl P₀ fun x hx => ((hP₀ x).1 hx).2
    have hcardB : (B.card : ℝ) ≤ 4 * (4 * l) ^ 4 := by
      have hsub : B ⊆ P₀ ×ˢ (Finset.univ : Finset (Fin 4)) := fun b hb => by simp [(mem_bondsOf.1 hb).1]
      suffices h1 : B.card ≤ P₀.card * 4 by linarith [(show (B.card : ℝ) ≤ (P₀.card : ℝ) * 4 by exact_mod_cast h1)]
      · simpa using Finset.card_le_card hsub
    have hT2b : ∑ b ∈ B, a b ^ 2 ≤ 32 * l ^ 2 * A ^ 2 := by
      refine FinitePowerEstimates.sum_le_of_card_and_sum_pow_le (p := 1) (U := A ^ 4)
        (fun b _ => sq_nonneg (a b)) (by positivity) hcardB ?_ ?_
      · simpa only [← pow_mul, Nat.reduceMul] using hZ4
      · ring_nf <;> exact le_rfl
    have hFsum : ∑ p ∈ orientedPlaquettesOf P₀, F p ≤ 55296 * A ^ 2 + 17424 * A ^ 4 := by
      simp only [hF]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have g₂ := f2.trans (mul_le_mul_of_nonneg_left hT2b (by norm_num : (0 : ℝ) ≤ 12))
      have g₄ := f4.trans (mul_le_mul_of_nonneg_left hZ4 (by norm_num : (0 : ℝ) ≤ 12))
      refine (add_le_add (mul_le_mul_of_nonneg_left g₂ (by positivity : 0 ≤ 144 / l ^ 2))
        (mul_le_mul_of_nonneg_left g₄ (by norm_num : (0 : ℝ) ≤ 1452))).trans_eq ?_
      field_simp; ring
    have hA2 : A ^ 4 ≤ A ^ 2 := by nlinarith [(show A ^ 2 ≤ 1 by nlinarith), sq_nonneg A]
    refine (Finset.sum_le_sum point).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith only [hS1, hS2, hFsum, hA2]
end Interpolation
open Interpolation in
theorem shellFillingStatement_holds (hG : ShellQuarticGauge) : shellFillingStatement := by
  obtain ⟨c₀, K, hc₀, hK, hgauge⟩ := hG
  refine ⟨min (c₀ ^ 2) (1 / (4 * K ^ 2)), 3 + 72720 * K ^ 2, lt_min (by positivity) (by positivity),
    by positivity, ?_⟩
  intro l D Sh X ε hl hD hSh h0 hc hsum
  have hεc : ε ≤ c₀ := by
    have h1 : ε ^ 2 ≤ c₀ ^ 2 := hc.trans (min_le_left _ _)
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hc₀.le h1
  have hKε : K * ε ≤ 1 / 2 := by
    have h1 : ε ^ 2 ≤ 1 / (4 * K ^ 2) := hc.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (K * ε) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) h2
  have hl0 : 0 < l := by linarith
  set P₀ : Finset Site := D.filter fun x => 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l with hP₀
  have hP₀mem (x) : x ∈ P₀ ↔ 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l := by
    rw [hP₀, Finset.mem_filter, hD, isWithinSupDist_iff]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith [h.2], h⟩
  have hsub : plaquetteDefect P₀ X ≤ plaquetteDefect Sh X := by
    apply plaquetteDefect_mono
    refine @fun x hx => (hSh x).2 ⟨(Finset.mem_filter.1 hx).1, (isBeyondSupDist_iff hl0 _).2 ?_⟩
    linarith [((hP₀mem x).1 hx).1]
  obtain ⟨γ, hγ⟩ := hgauge l P₀ hl (fun x => by rw [hP₀mem, isInShellOrthant_univ_iff l hl0]) X ε h0 hεc
    (hsub.trans hsum)
  obtain ⟨X', hX1, hX2⟩ := exists_filled_config l D Sh P₀ X γ (K * ε) ε hl hSh hP₀mem hsum hγ (by positivity) hKε
  exact ⟨X', hX1, hX2.trans (le_of_eq (by ring))⟩
end YangMills.Construction.ShellFilling

namespace YangMills.Construction.OrthantGluing
open LatticeFractionalIntegration BlockAverages ShellOrthant ShellFilling FlatBoxes
open YangMills.Construction.ShellFilling.Interpolation
  (Site sum_indicator_le rampWeight rampWeight_nonneg rampWeight_le_one rampWeight_eq_zero
    rampWeight_eq_one rampWeight_lipschitz)
open LeastQuarticGauge (distOne distOne_nonneg distOne_conj distOne_mul_le distOne_inv mem_bondsOf mem_orientedPlaquettesOf)
theorem distOne_mul_inv (g κ : UnitQuaternion) : distOne (g * κ⁻¹) = ‖(g : ℍ[ℝ]) - (κ : ℍ[ℝ])‖ :=
  GaugeFixing.norm_mul_inv_sub_one g κ
theorem distOne_mul_mul_inv_le (a a' y : UnitQuaternion) :
    distOne (a * y * a'⁻¹) ≤ distOne y + ‖(a : ℍ[ℝ]) - (a' : ℍ[ℝ])‖ := by
  rw [← distOne_mul_inv, show a * y * a'⁻¹ = (a * y * a⁻¹) * (a * a'⁻¹) by group]
  exact (distOne_mul_le _ _).trans_eq (congrArg (· + distOne (a * a'⁻¹)) (distOne_conj a y))
def transitionGauge (γp γm : Site → UnitQuaternion) (x : Site) : UnitQuaternion := γp x * (γm x)⁻¹
theorem norm_transitionGauge_step_le (X : Site → Fin 4 → UnitQuaternion) (γp γm : Site → UnitQuaternion)
    (x : Site) (j : Fin 4) : ‖((transitionGauge γp γm (x + basisVector j) : UnitQuaternion) : ℍ[ℝ]) -
        ((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ])‖ ≤
      distOne (latticeGaugeTransform γp X x j) + distOne (latticeGaugeTransform γm X x j) := by
  let g := transitionGauge γp γm x
  let Yp := latticeGaugeTransform γp X x j
  let Ym := latticeGaugeTransform γm X x j
  have hrel : transitionGauge γp γm (x + basisVector j) * g⁻¹ = Yp⁻¹ * (g * Ym * g⁻¹) := by
    unfold g Yp Ym transitionGauge latticeGaugeTransform; group
  rw [← distOne_mul_inv, hrel]
  exact (distOne_mul_le _ _).trans_eq (congrArg₂ (· + ·) (distOne_inv Yp) (distOne_conj g Ym))
open BlockAverages.GeneratorMeans (add_pow_four_le_eight_mul)
def slicePoint (i : Fin 4) (τ : ℤ) (x : Site) : Site := Function.update x i τ
theorem slicePoint_apply_self (i : Fin 4) (τ : ℤ) (x : Site) : slicePoint i τ x i = τ := by simp [slicePoint]
theorem slicePoint_apply_of_ne {i k : Fin 4} (τ : ℤ) (x : Site) (h : k ≠ i) : slicePoint i τ x k = x k := by
  simp [slicePoint, Function.update_of_ne h]
theorem slicePoint_add_basisVector_self (i : Fin 4) (τ : ℤ) (x : Site) :
    slicePoint i τ (x + basisVector i) = slicePoint i τ x := funext fun k => by
  if h : k = i then ?pos else simp [slicePoint_apply_of_ne τ _ h, StaircaseHomotopy.basisVector_apply, h]
  · subst h; simp [slicePoint_apply_self]
theorem slicePoint_add_basisVector_of_ne {i j : Fin 4} (τ : ℤ) (x : Site) (hj : j ≠ i) :
    slicePoint i τ (x + basisVector j) = slicePoint i τ x + basisVector j := funext fun k => by
  if h : k = i then ?pos else simp [slicePoint_apply_of_ne τ _ h]
  · subst h; simp [slicePoint_apply_self, StaircaseHomotopy.basisVector_apply, hj.symm]
theorem isInShellOrthant_slicePoint (l : ℝ) (hl : 0 < l) (s : Finset (Fin 4)) (i : Fin 4)
    (τ : ℤ) (hτ : |(τ : ℝ)| ≤ l / 2) (x : Site) (hx : IsInShellOrthant l s x)
    (hxi : |(x i : ℝ)| ≤ l / 2) : IsInShellOrthant l s (slicePoint i τ x) := by
  obtain ⟨h1, j, hj⟩ := hx; refine ⟨fun k => ?_, j, ?_⟩
  · by_cases hk : k = i
    · rw [hk, slicePoint_apply_self]
      obtain ⟨hlo, hhi⟩ := abs_le.mp hτ; unfold orthantLower
      split <;> constructor <;> linarith
    · simpa only [slicePoint_apply_of_ne τ x hk] using h1 k
  · suffices hji : j ≠ i by rwa [slicePoint_apply_of_ne τ x hji]
    rintro rfl; linarith
theorem sum_comp_slicePoint_le (i : Fin 4) (τ : ℤ) (h : ℕ) (S Y : Finset Site) (F : Site → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hS : ∀ x ∈ S, τ - h ≤ x i ∧ x i ≤ τ) (hY : ∀ x ∈ S, slicePoint i τ x ∈ Y) :
    ∑ x ∈ S, F (slicePoint i τ x) ≤ ((h : ℝ) + 1) * ∑ y ∈ Y, F y := by
  have hi : Set.InjOn (fun x : Site => (x i, slicePoint i τ x)) S := by
    intro a _ b _ hab
    -- Restore the coordinate recorded before slicing.
    simpa only [slicePoint, Function.update_idem, Function.update_eq_self] using
      congrArg (fun p : ℤ × Site => Function.update p.2 i p.1) hab
  have hbound := FinitePowerEstimates.sum_comp_le_of_injOn (B := Finset.Icc (τ - h) τ ×ˢ Y) (g := fun p => F p.2) hi
    (fun x hx => Finset.mem_product.2 ⟨Finset.mem_Icc.2 (hS x hx), hY x hx⟩) (fun p _ => hF p.2)
  refine hbound.trans_eq ?_; have hh : (τ + 1 - (τ - (h : ℤ))).toNat = h + 1 := by omega
  simp only [Finset.sum_product, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, hh, Nat.cast_add, Nat.cast_one]
theorem add_basisVector_apply (x : Site) (j i : Fin 4) :
    (x + basisVector j) i = x i + if i = j then 1 else 0 := by simp [StaircaseHomotopy.basisVector_apply]
private def bondCharge (P : Finset Site) (γ : Site → UnitQuaternion)
    (X : Site → Fin 4 → UnitQuaternion) (b : Site × Fin 4) :=
  if b ∈ bondsOf P then distOne (latticeGaugeTransform γ X b.1 b.2) ^ 4 else 0
private theorem sum_bondCharge_le {P : Finset Site} {γ : Site → UnitQuaternion}
    {X : Site → Fin 4 → UnitQuaternion} {B : ℝ}
    (h : ∑ b ∈ bondsOf P, distOne (latticeGaugeTransform γ X b.1 b.2) ^ 4 ≤ B)
    (Q : Finset (Site × Fin 4)) : ∑ b ∈ Q, bondCharge P γ X b ≤ B :=
  (sum_indicator_le Q (bondsOf P) (fun b => distOne (latticeGaugeTransform γ X b.1 b.2) ^ 4)
    (fun _ => by positivity)).trans h

theorem exists_glued_gauge_of_slab (l : ℝ) (s : Finset (Fin 4)) (i : Fin 4) (P Pp Pm : Finset Site) (hl : 100 ≤ l)
    (hP : ∀ x, x ∈ P ↔ IsInShellOrthant l s x) (hPp : ∀ x ∈ P, -(l / 2) ≤ (x i : ℝ) → x ∈ Pp)
    (hPm : ∀ x ∈ P, (x i : ℝ) ≤ l / 2 → x ∈ Pm)
    (X : Site → Fin 4 → UnitQuaternion) (γp γm : Site → UnitQuaternion) (τ : ℤ) (h : ℕ) (A Bd W0 : ℝ)
    (hτ : |(τ : ℝ)| ≤ l / 4) (hh1 : l / 8 ≤ h) (hh2 : (h : ℝ) ≤ l / 8 + 1)
    (hp : ∑ b ∈ bondsOf Pp, distOne (latticeGaugeTransform γp X b.1 b.2) ^ 4 ≤ A ^ 4)
    (hm : ∑ b ∈ bondsOf Pm, distOne (latticeGaugeTransform γm X b.1 b.2) ^ 4 ≤ A ^ 4)
    (hBd : Bd ≤ 1 / 2) (hBd0 : 0 ≤ Bd) (hbd : ∀ x ∈ P, x i = τ → distOne (transitionGauge γp γm x) ≤ Bd)
    (w : Site → ℝ) (hw : ∀ x, 0 ≤ w x) (hwb : ∀ x ∈ P, x i = τ → ∀ j, j ≠ i → x + basisVector j ∈ P →
      ‖((transitionGauge γp γm (x + basisVector j) : UnitQuaternion) : ℍ[ℝ]) -
        ((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ])‖ ≤ w x)
    (hW : ∑ x ∈ P.filter (fun x => x i = τ), w x ^ 4 ≤ W0) :
    ∃ γ : Site → UnitQuaternion, ∑ b ∈ bondsOf P, distOne (latticeGaugeTransform γ X b.1 b.2) ^ 4 ≤
      9 * A ^ 4 + 256 * (P.card : ℝ) * (4 * Bd / h) ^ 4 + 65536 * ((h : ℝ) + 1) * W0 := by
  have hl0 : 0 < l := by linarith
  have hhR : (0 : ℝ) < h := by linarith
  have hτ' := abs_le.1 hτ
  set D : ℝ := 4 * Bd / h with hD
  obtain ⟨Φ, hΦ0, hΦ1, -, hΦL⟩ := GroupPaths.existsPathFromOne
  let wτ := rampWeight ((τ : ℝ) - h) h
  have wτ_self : wτ τ = 1 := rampWeight_eq_one hhR (by linarith)
  set At : Site → UnitQuaternion := fun x => Φ (wτ (x i)) (transitionGauge γp γm (slicePoint i τ x)) with hAt
  set G : Site → UnitQuaternion := fun x => if τ ≤ x i then γp x else At x * γm x with hG
  have G_low (x : Site) (hx : x i ≤ τ) : G x = At x * γm x := by
    by_cases hxe : x i = τ
    · have e1 : slicePoint i τ x = x := by simp [← hxe, slicePoint]
      simp only [hG, hAt, hxe, le_refl, if_true, wτ_self, hΦ1, e1]
      unfold transitionGauge; group
    · exact if_neg (not_le.mpr (lt_of_le_of_ne hx hxe))
  have G_bot (x : Site) (hx : x i ≤ τ - h) : G x = γm x := by
    have e : wτ (x i) = 0 := rampWeight_eq_zero hhR (by exact_mod_cast hx)
    simp only [G_low x (by omega), hAt, e, hΦ0, one_mul]
  have G_top (x : Site) (hx : τ ≤ x i) : G x = γp x := if_pos hx
  let F1 := bondCharge Pp γp X; let F2 := bondCharge Pm γm X
  set v : Site → ℝ := fun x => 64 * D ^ 4 + 16384 * w (slicePoint i τ x) ^ 4 with hv
  have hv0 (x) : 0 ≤ v x := by positivity [hw (slicePoint i τ x)]
  set cond : Site → Prop := fun x => τ - h ≤ x i ∧ x i ≤ τ with hcond
  let S := P.filter cond
  let strip := S ×ˢ (Finset.univ : Finset (Fin 4))
  let F3 (b : Site × Fin 4) := if b ∈ strip then v b.1 else 0
  have proj (x : Site) (hx : x ∈ P) (hc : cond x) : slicePoint i τ x ∈ P := by
    have hu : (x i : ℝ) ≤ τ := by exact_mod_cast hc.2
    have hd : (τ : ℝ) - h ≤ x i := by exact_mod_cast hc.1
    exact (hP _).2 (isInShellOrthant_slicePoint l hl0 s i τ (by linarith) x
      ((hP x).1 hx) (abs_le.2 ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩))
  have point : ∀ b ∈ bondsOf P, distOne (latticeGaugeTransform G X b.1 b.2) ^ 4 ≤ F1 b + 8 * F2 b + F3 b := by
    rintro ⟨x, j⟩ hb; obtain ⟨hx, hx'⟩ := mem_bondsOf.1 hb; simp only at hx hx' ⊢
    have n1 : 0 ≤ F1 (x, j) := ite_nonneg (pow_nonneg (distOne_nonneg _) _) le_rfl
    have n2 : 0 ≤ F2 (x, j) := ite_nonneg (pow_nonneg (distOne_nonneg _) _) le_rfl
    have n3 : 0 ≤ F3 (x, j) := ite_nonneg (hv0 _) le_rfl
    have hst : x i ≤ (x + basisVector j) i ∧ (x + basisVector j) i ≤ x i + 1 := by
      rw [add_basisVector_apply x j i]
      split_ifs <;> omega
    by_cases c1 : τ ≤ x i
    · have c2 := c1.trans hst.1
      have e : latticeGaugeTransform G X x j = latticeGaugeTransform γp X x j := by
        simp only [latticeGaugeTransform, G_top x c1, G_top _ c2]
      have hleft : -(l / 2) ≤ (τ : ℝ) := by linarith [hτ'.1]
      have hbp : (x, j) ∈ bondsOf Pp := mem_bondsOf.2
        ⟨hPp _ hx (hleft.trans (by exact_mod_cast c1)), hPp _ hx' (hleft.trans (by exact_mod_cast c2))⟩
      simp only [e, F1, bondCharge, if_pos hbp]; linarith
    · have b1 : x i ≤ τ := by omega
      have b2 : (x + basisVector j) i ≤ τ := by omega
      have hright : (τ : ℝ) ≤ l / 2 := by linarith [hτ'.2]
      have hbm : (x, j) ∈ bondsOf Pm := mem_bondsOf.2 ⟨hPm _ hx (le_trans (by exact_mod_cast b1) hright),
          hPm _ hx' (le_trans (by exact_mod_cast b2) hright)⟩
      by_cases c2 : (x + basisVector j) i ≤ τ - h
      · have e : latticeGaugeTransform G X x j = latticeGaugeTransform γm X x j := by
          simp only [latticeGaugeTransform, G_bot x (hst.1.trans c2), G_bot _ c2]
        simp only [e, F2, bondCharge, if_pos hbm]
        linarith [show 0 ≤ distOne (latticeGaugeTransform γm X x j) ^ 4 by positivity]
      · have b3 : τ - h ≤ x i := by omega
        have p1 := proj x hx ⟨b3, b1⟩; have p2 := proj _ hx' ⟨b3.trans hst.1, b2⟩
        have q1 := hbd _ p1 (slicePoint_apply_self i τ x)
        have q2 := hbd _ p2 (slicePoint_apply_self i τ _)
        have hA := hΦL (wτ (x i)) (wτ ((x + basisVector j) i)) _ _ (rampWeight_nonneg _ _ _) (rampWeight_le_one _ _ _)
          (rampWeight_nonneg _ _ _) (rampWeight_le_one _ _ _) (q1.trans hBd) (q2.trans hBd)
        have e : latticeGaugeTransform G X x j =
            At x * latticeGaugeTransform γm X x j * (At (x + basisVector j))⁻¹ := by
          unfold latticeGaugeTransform; rw [G_low x b1, G_low _ b2]; group
        have hZ := distOne_mul_mul_inv_le (At x) (At (x + basisVector j)) (latticeGaugeTransform γm X x j)
        rw [← e] at hZ
        have hAx : ‖((At x : UnitQuaternion) : ℍ[ℝ]) - ((At (x + basisVector j) : UnitQuaternion) : ℍ[ℝ])‖ ≤
            D + 4 * w (slicePoint i τ x) := by
          refine hA.trans ?_
          rw [show D + 4 * w (slicePoint i τ x) = 4 * (Bd / h + w (slicePoint i τ x)) by rw [hD]; ring]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · have step : |(x i : ℝ) - ((x + basisVector j) i : ℤ)| ≤ 1 := by
              exact_mod_cast (show |x i - (x + basisVector j) i| ≤ 1 from abs_le.mpr ⟨by omega, by omega⟩)
            have h5 := (rampWeight_lipschitz ((τ : ℝ) - h) hhR _ _).trans (div_le_div_of_nonneg_right step hhR.le)
            exact (mul_le_mul h5 q1 (distOne_nonneg _) (by positivity)).trans_eq (by ring)
          · by_cases hj : j = i
            · subst j; rw [slicePoint_add_basisVector_self, sub_self, norm_zero]; exact hw _
            · rw [slicePoint_add_basisVector_of_ne τ x hj] at p2 ⊢
              rw [norm_sub_rev]; exact hwb _ p1 (slicePoint_apply_self i τ x) j hj p2
        set a := distOne (latticeGaugeTransform γm X x j) with ha
        have hZ2 : distOne (latticeGaugeTransform G X x j) ≤ a + (D + 4 * w (slicePoint i τ x)) :=
          hZ.trans (add_le_add le_rfl hAx)
        have hf2 : F2 (x, j) = a ^ 4 := by simp [F2, bondCharge, hbm, ha]
        have hf3 : F3 (x, j) = v x := if_pos (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hx, b3, b1⟩, Finset.mem_univ _⟩)
        rw [hf2, hf3]
        have s1 := (pow_le_pow_left₀ (distOne_nonneg _) hZ2 4).trans (add_pow_four_le_eight_mul)
        simp only [hv]; linarith only [s1, @add_pow_four_le_eight_mul D (4 * w (slicePoint i τ x)), n1]
  refine ⟨G, ?_⟩
  have hS1 := sum_bondCharge_le hp (bondsOf P); have hS2 := sum_bondCharge_le hm (bondsOf P)
  have hS3 : ∑ b ∈ bondsOf P, F3 b ≤ 256 * (P.card : ℝ) * D ^ 4 + 65536 * ((h : ℝ) + 1) * W0 := by
    refine (sum_indicator_le (bondsOf P) strip (fun b => v b.1) (fun _ => hv0 _)).trans ?_
    have h4 : ∑ x ∈ S, w (slicePoint i τ x) ^ 4 ≤ ((h : ℝ) + 1) * W0 := by
      have hf := sum_comp_slicePoint_le i τ h S (P.filter fun x => x i = τ) (fun x => w x ^ 4) (fun x => by positivity)
        (fun x hx => (Finset.mem_filter.1 hx).2)
        (fun x hx => Finset.mem_filter.2 ⟨proj x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2,
          slicePoint_apply_self i τ x⟩)
      exact hf.trans (mul_le_mul_of_nonneg_left hW (by positivity))
    have h5 : (S.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_filter_le _ _
    simp only [strip, Finset.sum_product, Finset.card_product, Nat.cast_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hv, Finset.sum_add_distrib]
    linarith only [h4, mul_le_mul_of_nonneg_right h5 (show 0 ≤ D ^ 4 by positivity)]
  refine (Finset.sum_le_sum point).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
theorem card_le_of_isInShellOrthant (l : ℝ) (hl : 100 ≤ l) (s : Finset (Fin 4)) (P : Finset Site)
    (hP : ∀ x, x ∈ P ↔ IsInShellOrthant l s x) : (P.card : ℝ) ≤ (4 * l) ^ 4 := by
  refine ShellFilling.Interpolation.card_le_of_norm_le l hl P fun x hx => (pi_norm_le_iff_of_nonempty x).mpr fun i => ?_
  obtain ⟨h₁, h₂⟩ := ((hP x).1 hx).1 i
  rw [Int.norm_eq_abs, abs_le]; unfold orthantLower at h₁
  split at h₁ <;> constructor <;> linarith
theorem glued_bound_le (l : ℝ) (hl : 100 ≤ l) (h : ℕ) (hh1 : l / 8 ≤ (h : ℝ)) (hh2 : (h : ℝ) ≤ l / 8 + 1)
    (A C1 : ℝ) (hA0 : 0 ≤ A) (hC1p : 1 ≤ C1) (Pc : ℕ) (hcard : (Pc : ℝ) ≤ (4 * l) ^ 4) (E4 : ℝ)
    (hE4 : E4 = 64 * A ^ 4 / l) : 9 * A ^ 4 + 256 * (Pc : ℝ) * (4 * (C1 * A) / h) ^ 4 + 65536 * ((h : ℝ) + 1) * E4 ≤
      ((1 + (9 + 256 * (128 * C1) ^ 4 + 65536 * 64)) * A) ^ 4 := by
  set Q : ℝ := 9 + 256 * (128 * C1) ^ 4 + 65536 * 64 with hQ
  have hQ0 : 0 < Q := by positivity
  have hhR : (0 : ℝ) < h := by linarith
  have t1 : 256 * (Pc : ℝ) * (4 * (C1 * A) / h) ^ 4 ≤ 256 * (128 * C1) ^ 4 * A ^ 4 := by
    rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) ?_
    rw [← mul_pow, ← mul_pow, ← mul_div_assoc]
    refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hhR).mpr ?_) 4
    linarith [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ C1 * A by positivity)]
  have t2 : 65536 * ((h : ℝ) + 1) * E4 ≤ 65536 * 64 * A ^ 4 := by
    rw [hE4]
    calc _ ≤ 65536 * l * (64 * A ^ 4 / l) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  rw [mul_pow]
  have hpow : Q ≤ (1 + Q) ^ 4 := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num))
  have hb := mul_le_mul_of_nonneg_right hpow (show 0 ≤ A ^ 4 by positivity)
  rw [hQ] at hb ⊢; linarith only [t1, t2, hb]
theorem orthantGaugeGluing (hPl : ShellSlices.shellSliceOscillationStatement) :
    ShellOrthant.orthantGaugeGluingStatement := by
  obtain ⟨Cp, hCp, hplane⟩ := hPl
  intro c K hc hK
  set C1 : ℝ := 1 + 64 * Cp with hC1; have hC1p : 1 ≤ C1 := hC1.symm ▸ (by linarith)
  set Q : ℝ := 9 + 256 * (128 * C1) ^ 4 + 65536 * 64 with hQ
  refine ⟨min c (1 / (2 * C1 * K)), (1 + Q) * K, lt_min hc (by positivity), by positivity, ?_⟩
  intro l s i P hl hP gp gm X ε h0 h1 h2; let Pp := P.filter fun x => -(l / 2) ≤ (x i : ℝ)
  let Pm := P.filter fun x => (x i : ℝ) ≤ l / 2; have hεc : ε ≤ c := h1.trans (min_le_left _ _)
  set A : ℝ := K * ε with hA; have hA0 : 0 ≤ A := by positivity
  have hC1A : C1 * A ≤ 1 / 2 := by
    have h3 := h1.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at h3
    rw [hA]; linarith
  obtain ⟨γp, hγp⟩ := gp X ε h0 hεc ((plaquetteDefect_mono X (show Pp ⊆ P from Finset.filter_subset _ _)).trans h2)
  obtain ⟨γm, hγm⟩ := gm X ε h0 hεc ((plaquetteDefect_mono X (show Pm ⊆ P from Finset.filter_subset _ _)).trans h2)
  have hp : ∑ b ∈ bondsOf Pp, distOne (latticeGaugeTransform γp X b.1 b.2) ^ 4 ≤ A ^ 4 := hγp
  have hm : ∑ b ∈ bondsOf Pm, distOne (latticeGaugeTransform γm X b.1 b.2) ^ 4 ≤ A ^ 4 := hγm
  let Fp := bondCharge Pp γp X; let Fm := bondCharge Pm γm X
  -- Charge the fourth powers directly to both gauges. Taking the fourth
  -- root at each site bounds every directional increment at that site.
  let W (x : Site) (j : Fin 4) := 8 * (Fp (x, j) + Fm (x, j))
  have hW (x j) : 0 ≤ W x j := by
    simp only [W, Fp, Fm, bondCharge]
    split_ifs <;> positivity
  let w (x : Site) := Real.sqrt (Real.sqrt (∑ j, W x j)); have hw (x) : 0 ≤ w x := Real.sqrt_nonneg _
  have hS0 : ∑ x ∈ P, w x ^ 4 ≤ 16 * A ^ 4 := by
    have e2 := sum_bondCharge_le hp (P ×ˢ (Finset.univ : Finset (Fin 4)))
    have e3 := sum_bondCharge_le hm (P ×ˢ (Finset.univ : Finset (Fin 4)))
    have hw4 (x) : w x ^ 4 = ∑ j, W x j := LocalQuarticNorms.sqrt_sqrt_pow_four (Finset.sum_nonneg fun j _ => hW x j)
    rw [Finset.sum_product] at e2 e3
    simp only [hw4, W, ← Finset.mul_sum, Finset.sum_add_distrib]; linarith [show 0 ≤ A ^ 4 by positivity]
  let T := Finset.Icc (0 : ℤ) ⌊l / 4⌋
  have hTcard : l / 4 ≤ (T.card : ℝ) := by
    unfold T; rw [Int.card_Icc, sub_zero]
    refine le_trans (b := ((⌊l / 4⌋ + 1 : ℤ) : ℝ)) ?_ ?_
    · push_cast; exact (Int.lt_floor_add_one _).le
    · exact_mod_cast Int.self_le_toNat (⌊l / 4⌋ + 1)
  have hTne : T.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.floor_nonneg.mpr (by positivity)⟩⟩
  have hsumT : ∑ t ∈ T, ∑ x ∈ P with x i = t, w x ^ 4 ≤ 16 * A ^ 4 := by
    rw [Finset.sum_fiberwise_eq_sum_filter P T (fun x => x i)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_) hS0
    positivity [hw x]
  obtain ⟨τ, hτT, hτ⟩ := Finset.exists_le_of_sum_le hTne
    (f := fun t => ∑ x ∈ P with x i = t, w x ^ 4) (g := fun _ => 64 * A ^ 4 / l) (by
      rw [Finset.sum_const, nsmul_eq_mul]; refine hsumT.trans ?_
      calc 16 * A ^ 4 = l / 4 * (64 * A ^ 4 / l) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hTcard (by positivity))
  have hτabs : |(τ : ℝ)| ≤ l / 4 := by
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hτT
    simpa only [abs_of_nonneg (by exact_mod_cast b1 : 0 ≤ (τ : ℝ))] using Int.le_floor.mp b2
  have hτ' := abs_le.1 hτabs
  set Y : Finset Site := P.filter fun x => x i = τ with hY
  let E := Real.sqrt (Real.sqrt (64 * A ^ 4 / l)); have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hE4 : E ^ 4 = 64 * A ^ 4 / l := LocalQuarticNorms.sqrt_sqrt_pow_four (by positivity)
  have hWE : ∑ x ∈ Y, w x ^ 4 ≤ E ^ 4 := by simpa only [hE4] using hτ
  have hYmem (x) : x ∈ Y ↔ IsInShellOrthant l s x ∧ x i = τ := by rw [hY, Finset.mem_filter, hP]
  have hbond (x) (hx : x ∈ Y) (j) (hxj : x + basisVector j ∈ Y) :
      ‖((transitionGauge γp γm (x + basisVector j) : UnitQuaternion) : ℍ[ℝ]) -
        ((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ])‖ ≤ w x := by
    have both (z) (hz : z ∈ Y) : z ∈ Pp ∧ z ∈ Pm := by
      obtain ⟨hzP, he⟩ := Finset.mem_filter.mp hz
      exact ⟨Finset.mem_filter.mpr ⟨hzP, by rw [he]; linarith [hτ'.1]⟩,
        Finset.mem_filter.mpr ⟨hzP, by rw [he]; linarith [hτ'.2]⟩⟩
    have hbp : (x, j) ∈ bondsOf Pp := mem_bondsOf.2 ⟨(both x hx).1, (both _ hxj).1⟩
    have hbm : (x, j) ∈ bondsOf Pm := mem_bondsOf.2 ⟨(both x hx).2, (both _ hxj).2⟩
    refine (norm_transitionGauge_step_le X γp γm x j).trans
      (LocalQuarticNorms.le_sqrt_sqrt_of_pow_four_le (add_nonneg (distOne_nonneg _) (distOne_nonneg _)) ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := W x) (fun j _ => hW x j) (Finset.mem_univ j))
    simp only [W, Fp, Fm, bondCharge, if_pos hbp, if_pos hbm]; exact add_pow_four_le_eight_mul
  have hosc := hplane l s i τ Y (fun x => ((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ])) w E hl
    (by linarith) hYmem hE0 hw hbond hWE
  have hdiff (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) : ‖((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ]) -
        ((transitionGauge γp γm y : UnitQuaternion) : ℍ[ℝ])‖ ≤ C1 * A := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ((hosc x hx y hy).trans ?_); rw [hE4]
    have e : Cp * l * (64 * A ^ 4 / l) = 64 * Cp * A ^ 4 := by field_simp
    rw [e, mul_pow C1 A]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      (le_self_pow₀ hC1p (by norm_num : (4 : ℕ) ≠ 0))) (pow_nonneg hA0 4)
  obtain ⟨κ, hκ⟩ : ∃ κ : UnitQuaternion, ∀ x ∈ Y,
      ‖((transitionGauge γp γm x : UnitQuaternion) : ℍ[ℝ]) - (κ : ℍ[ℝ])‖ ≤ C1 * A := by
    by_cases hne : Y.Nonempty
    · exact match hne with | ⟨y0, hy0⟩ => ⟨transitionGauge γp γm y0, fun x hx => hdiff x hx y0 hy0⟩
    · exact ⟨1, fun x hx => absurd ⟨x, hx⟩ hne⟩
  set γm' : Site → UnitQuaternion := fun x => κ * γm x with hγm'
  have hgauged (x) (j) : latticeGaugeTransform γm' X x j = κ * latticeGaugeTransform γm X x j * κ⁻¹ := by
    simp only [hγm']; unfold latticeGaugeTransform; group
  have hm' : ∑ b ∈ bondsOf Pm, distOne (latticeGaugeTransform γm' X b.1 b.2) ^ 4 ≤ A ^ 4 := by
    simpa only [hgauged, distOne_conj] using hm
  have hgam (x) : transitionGauge γp γm' x = transitionGauge γp γm x * κ⁻¹ := by
    simp only [hγm']; unfold transitionGauge; group
  obtain ⟨γ, hγ⟩ := exists_glued_gauge_of_slab
    l s i P Pp Pm hl hP (fun _ hx h => Finset.mem_filter.mpr ⟨hx, h⟩)
    (fun _ hx h => Finset.mem_filter.mpr ⟨hx, h⟩) X γp γm' τ ⌈l / 8⌉₊ A (C1 * A) (E ^ 4) hτabs
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le hp hm' hC1A (by positivity)
    (by
      intro x hx hxτ; rw [hgam, distOne_mul_inv]
      exact hκ x (Finset.mem_filter.2 ⟨hx, hxτ⟩))
    w hw
    (by
      intro x hx hxτ j hj hxj
      simp only [hgam, Submonoid.coe_mul, ← sub_mul, norm_mul, BlockAverages.norm_coe_unitQuaternion, mul_one]
      have hij : i ≠ j := fun h => hj h.symm
      have e1 : (x + basisVector j) i = τ := Eq.trans (add_basisVector_apply _ _ _) (by simp [hij, hxτ])
      exact hbond x (Finset.mem_filter.2 ⟨hx, hxτ⟩) j (Finset.mem_filter.2 ⟨hxj, e1⟩))
    hWE
  refine ⟨γ, le_trans hγ ?_⟩; rw [mul_assoc (1 + Q) K ε]
  exact glued_bound_le l hl ⌈l / 8⌉₊ (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity : 0 ≤ l / 8)).le A C1 hA0 hC1p P.card
    (card_le_of_isInShellOrthant l hl s P hP) (E ^ 4) hE4
end YangMills.Construction.OrthantGluing
namespace YangMills.Construction
open LatticeFractionalIntegration BlockAverages ShellOrthant ShellFilling
namespace OrthantSymmetry
abbrev Site : Type := LatticeFractionalIntegration.Lattice4
open LeastQuarticGauge (distOne distOne_inv mem_bondsOf mem_orientedPlaquettesOf)
theorem distOne_conj (a g : UnitQuaternion) : distOne (a⁻¹ * g * a) = distOne g := by
  simpa only [distOne, inv_inv] using BlockAverages.norm_coe_conj_sub_one a⁻¹ g
-- The change of basepoint under reflection depends on the direction.
private theorem sum_le_transport {α : Type} {s t : Finset (Site × α)}
    {f g : Site × α → ℝ} (T : Site × α → Site × α) (hi : Function.Injective T) (hm : ∀ p ∈ s, T p ∈ t)
    (he : ∀ p ∈ s, f p = g (T p)) (hg : ∀ p, 0 ≤ g p) : ∑ p ∈ s, f p ≤ ∑ p ∈ t, g p := by
  calc
    _ = ∑ p ∈ s, g (T p) := Finset.sum_congr rfl he
    _ ≤ _ := FinitePowerEstimates.sum_comp_le_of_injOn hi.injOn hm (fun p _ => hg p)
section Reflection
variable (k : Fin 4)
def reflectCoord (x : Site) : Site := Function.update x k (-x k)
theorem reflectCoord_apply (x : Site) (m : Fin 4) : reflectCoord k x m = if m = k then -x k else x m := by
  simp [reflectCoord, Function.update_apply]
theorem reflectCoord_reflectCoord (x : Site) : reflectCoord k (reflectCoord k x) = x := funext fun m => by
  by_cases h : m = k <;> simp [reflectCoord_apply, h]
theorem reflectCoord_add_basis_of_ne {j : Fin 4} (hj : j ≠ k) (x : Site) :
    reflectCoord k (x + basisVector j) = reflectCoord k x + basisVector j := funext fun m => by
  by_cases h : m = k <;> simp [reflectCoord_apply, StaircaseHomotopy.basisVector_apply, h, hj.symm]
theorem reflectCoord_add_basis_self (x : Site) :
    reflectCoord k (x + basisVector k) = reflectCoord k x - basisVector k := funext fun m => by
  by_cases h : m = k <;> simp [reflectCoord_apply, StaircaseHomotopy.basisVector_apply, h] <;> ring

/-- The lower endpoint of a reflected edge moves by one step in the reversed
    direction. Apply this twice, once for each pair of opposite sides of a square. -/
def edgeShift (i : Fin 4) := if i = k then basisVector k else 0
theorem reflected_pair (P : Site → Prop) (x : Site) (i : Fin 4)
    (hx : P (reflectCoord k x)) (hy : P (reflectCoord k (x + basisVector i))) :
    P (reflectCoord k x - edgeShift k i) ∧ P (reflectCoord k x - edgeShift k i + basisVector i) := by
  by_cases hi : i = k
  · subst i; simpa only [edgeShift, if_true, reflectCoord_add_basis_self, sub_add_cancel] using And.intro hy hx
  · simpa only [edgeShift, hi, if_false, reflectCoord_add_basis_of_ne k hi, sub_zero] using And.intro hx hy
def reflectField (X : Site → Fin 4 → UnitQuaternion) : Site → Fin 4 → UnitQuaternion :=
  fun y j => if j = k then (X (reflectCoord k (y + basisVector k)) k)⁻¹ else X (reflectCoord k y) j
variable {k}
theorem latticePlaquette_reflectField_self (X : Site → Fin 4 → UnitQuaternion) (y : Site) {ν : Fin 4}
    (hν : ν ≠ k) : latticePlaquette (reflectField k X) y k ν = (X (reflectCoord k y - basisVector k) k)⁻¹ *
        latticePlaquette X (reflectCoord k y - basisVector k) ν k * X (reflectCoord k y - basisVector k) k := by
  unfold latticePlaquette reflectField
  simp only [hν, if_false, if_true, reflectCoord_add_basis_self, reflectCoord_add_basis_of_ne k hν]
  rw [sub_add_cancel, sub_add_eq_add_sub]; group
theorem distOne_latticePlaquette_swap (X : Site → Fin 4 → UnitQuaternion) (y : Site) (μ ν : Fin 4) :
    distOne (latticePlaquette X y μ ν) = distOne (latticePlaquette X y ν μ) := by
  rw [← distOne_inv]; simp only [latticePlaquette, mul_inv_rev, inv_inv, mul_assoc]
private theorem reflectedShift_injective {α : Type} (S : α → Site) :
    Function.Injective (fun p : Site × α => (reflectCoord k p.1 - S p.2, p.2)) := fun {p q} h => by
  simpa only [sub_add_cancel, reflectCoord_reflectCoord, Prod.mk.eta] using
    congrArg (fun u : Site × α => (reflectCoord k (u.1 + S u.2), u.2)) h
def plaquetteImage (k : Fin 4) (p : Site × Fin 4 × Fin 4) : Site × Fin 4 × Fin 4 :=
  (reflectCoord k p.1 - (edgeShift k p.2.1 + edgeShift k p.2.2), p.2)
theorem distOne_plaquetteImage (X : Site → Fin 4 → UnitQuaternion) (p : Site × Fin 4 × Fin 4)
    (hp : p.2.1 ≠ p.2.2) : distOne (latticePlaquette (reflectField k X) p.1 p.2.1 p.2.2) =
      distOne (latticePlaquette X (plaquetteImage k p).1 (plaquetteImage k p).2.1 (plaquetteImage k p).2.2) := by
  obtain ⟨y, μ, ν⟩ := p
  simp only at hp; by_cases hμ : μ = k
  · subst μ; simp only [plaquetteImage, edgeShift, if_true, if_neg hp.symm, add_zero]
    rw [latticePlaquette_reflectField_self X y hp.symm, distOne_conj, distOne_latticePlaquette_swap]
  by_cases hν : ν = k
  · subst ν; simp only [plaquetteImage, edgeShift, if_true, if_neg hμ, zero_add]
    rw [distOne_latticePlaquette_swap, latticePlaquette_reflectField_self X y hμ, distOne_conj]
  simp only [plaquetteImage, edgeShift, if_neg hμ, if_neg hν, add_zero, sub_zero,
    latticePlaquette, reflectField, reflectCoord_add_basis_of_ne k hμ, reflectCoord_add_basis_of_ne k hν]
theorem plaquetteDefect_reflectField_le (X : Site → Fin 4 → UnitQuaternion) (P P' : Finset Site)
    (h : ∀ x, x ∈ P' ↔ reflectCoord k x ∈ P) :
    _root_.YangMills.Construction.ShellFilling.plaquetteDefect P' (reflectField k X) ≤ _root_.YangMills.Construction.ShellFilling.plaquetteDefect P X := by
  unfold _root_.YangMills.Construction.ShellFilling.plaquetteDefect
  have hmap : ∀ p ∈ orientedPlaquettesOf P', plaquetteImage k p ∈ orientedPlaquettesOf P := by
    rintro ⟨y, μ, ν⟩ hp; rw [mem_orientedPlaquettesOf] at hp ⊢
    obtain ⟨a1, a2, a3, a4, a5⟩ := hp
    have hpairs := reflected_pair k (fun x =>
        x - edgeShift k ν ∈ P ∧ x - edgeShift k ν + basisVector ν ∈ P) y μ
      (reflected_pair k (· ∈ P) y ν ((h _).1 a1) ((h _).1 a4))
      (reflected_pair k (· ∈ P) (y + basisVector μ) ν ((h _).1 a3) ((h _).1 a5))
    simp only [plaquetteImage, sub_add_eq_sub_sub, sub_add_eq_add_sub]
    simp only [sub_add_eq_sub_sub, sub_add_eq_add_sub] at hpairs
    exact ⟨hpairs.1.1, a2, hpairs.2.1, hpairs.1.2, hpairs.2.2⟩
  refine sum_le_transport (plaquetteImage k) ?_ hmap ?_ (fun p => by positivity)
  · exact reflectedShift_injective (k := k) (fun d : Fin 4 × Fin 4 => edgeShift k d.1 + edgeShift k d.2)
  · exact fun p hp => congrArg (fun v : ℝ => v ^ 2)
      (distOne_plaquetteImage (k := k) X p (mem_orientedPlaquettesOf.1 hp).2.1)
def bondImage (k : Fin 4) (b : Site × Fin 4) : Site × Fin 4 :=
  (reflectCoord k b.1 - (if b.2 = k then basisVector k else 0), b.2)
theorem distOne_bondImage (X : Site → Fin 4 → UnitQuaternion) (γ : Site → UnitQuaternion) (b : Site × Fin 4) :
    distOne (latticeGaugeTransform (fun x => γ (reflectCoord k x)) X b.1 b.2) =
      distOne (latticeGaugeTransform γ (reflectField k X) (bondImage k b).1 (bondImage k b).2) := by
  obtain ⟨x, j⟩ := b
  open Classical in rcases Decidable.em (j = k) with rfl | h
  · rw [← distOne_inv]
    simp only [bondImage, latticeGaugeTransform, reflectField, if_true, sub_add_cancel,
      reflectCoord_reflectCoord, reflectCoord_add_basis_self, mul_inv_rev, inv_inv, mul_assoc]
  · simp only [bondImage, latticeGaugeTransform, reflectField, h, if_false, sub_zero,
      reflectCoord_reflectCoord, reflectCoord_add_basis_of_ne k h]
theorem hasQuarticGaugeOn_of_reflect {c K : ℝ} (P P' : Finset Site) (h : ∀ x, x ∈ P' ↔ reflectCoord k x ∈ P)
    (hg : HasQuarticGaugeOn c K P') : HasQuarticGaugeOn c K P := fun X ε h0 h1 h2 => by
  obtain ⟨γ, hγ⟩ := hg (reflectField k X) ε h0 h1 ((plaquetteDefect_reflectField_le X P P' h).trans h2)
  refine ⟨fun x => γ (reflectCoord k x), le_trans ?_ hγ⟩
  have hmap : ∀ b ∈ bondsOf P, bondImage k b ∈ bondsOf P' := by
    rintro ⟨x, j⟩ hb; rw [mem_bondsOf] at hb ⊢
    have hr (z : Site) (hz : z ∈ P) : reflectCoord k z ∈ P' := by rwa [h, reflectCoord_reflectCoord]
    exact reflected_pair k (· ∈ P') x j (hr _ hb.1) (hr _ hb.2)
  refine sum_le_transport (bondImage k) ?_ hmap ?_ (fun b => by positivity)
  · exact reflectedShift_injective (k := k) (fun j => if j = k then basisVector k else 0)
  · exact fun b _ => congrArg (fun v : ℝ => v ^ 4) (distOne_bondImage (k := k) X γ b)
end Reflection
/-- The positive orthant of the shell is the union of four boxes with
the same upper corner and a common inner cube. -/
theorem positive_orthant_boxes (l : ℝ) (hl : 100 ≤ l) : ∃ (T : ℤ) (r : ℕ) (A : Finset Site), 1 ≤ r ∧ A.Nonempty ∧
      (∀ a ∈ A, ∀ i, T - ((8 * r : ℕ) : ℤ) ≤ a i ∧ a i ≤ T + 1 - r) ∧ ∀ x, IsInShellOrthant l ∅ x ↔
        (∀ i, x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i := by
  let r : ℕ := ⌈l / 3⌉₊
  let T := ⌊1.9 * l⌋; let lo := ⌈-(l / 2)⌉
  let outer := ⌈1.1 * l⌉
  let corner (j : Fin 4) : Site := fun i => if i = j then outer else lo
  have hr : l / 3 ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) < l / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlow : T - ((8 * r : ℕ) : ℤ) ≤ lo := by
    exact_mod_cast (show (T : ℝ) - 8 * r ≤ lo by
      unfold T lo
      linarith [Int.floor_le (1.9 * l), Int.le_ceil (-(l / 2))])
  have hcut : outer ≤ T + 1 - r := by
    exact_mod_cast (show (outer : ℝ) ≤ T + 1 - r by
      unfold T outer
      linarith [Int.ceil_lt_add_one (1.1 * l), Int.lt_floor_add_one (1.9 * l)])
  have hle : lo ≤ outer := Int.ceil_le_ceil (by linarith)
  refine ⟨T, r, Finset.univ.image corner, ?_, Finset.univ_nonempty.image corner, ?_, fun x => ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
  · intro a ha i; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    unfold corner
    split <;> omega
  simp only [IsInShellOrthant, orthantLower, Finset.notMem_empty, if_false]
  refine ⟨fun ⟨hx, j, hj⟩ => ?_, fun ⟨hx, a, ha, he⟩ => ?_⟩
  · refine ⟨fun i => Int.le_floor.mpr (hx i).2, corner j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun i => ?_⟩
    unfold corner; split
    · subst i; apply Int.ceil_le.mpr
      rcases le_abs'.mp hj with h | h <;> linarith [(hx j).1]
    · exact Int.ceil_le.mpr (hx i).1
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨fun i => ⟨Int.ceil_le.mp ?_, Int.le_floor.mp (hx i)⟩, j, ?_⟩
    · suffices hi : lo ≤ corner j i from hi.trans (he i)
      unfold corner
      split <;> omega
    · have h : ⌈1.1 * l⌉ ≤ x j := by simpa only [corner, if_true, outer] using he j
      exact (Int.ceil_le.mp h).trans (le_abs_self _)
end OrthantSymmetry
open OrthantSymmetry in
theorem ShellOrthant.shellQuarticGauge_holds (hLQ : quarticGaugeStatement)
    (hGlue : orthantGaugeGluingStatement) : ShellQuarticGauge := by
  -- At each step a single reflection supplies the negative side from
  -- the same induction hypothesis as the positive side.
  have key (A : Finset (Fin 4)) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (l : ℝ) (P : Finset Site), 100 ≤ l →
        (∀ x, x ∈ P ↔ IsInShellOrthant l A x) → HasQuarticGaugeOn c K P := by
    induction A using Finset.induction_on with
    | empty =>
      obtain ⟨C, c, hC, hc, h⟩ := hLQ; refine ⟨c, C, hc, hC, fun l P hl hP X ε h₀ hε hsum => ?_⟩
      obtain ⟨T, r, A, hr, hA, hb, he⟩ := positive_orthant_boxes l hl
      exact h T r (8 * r) A P X ε hr (by omega) hA hb (fun x => (hP x).trans (he x)) h₀ hε hsum
    | @insert k A hk ih =>
      obtain ⟨c, K, hc, hK, h⟩ := ih
      obtain ⟨c', K', hc', hK', hglue⟩ := hGlue c K hc hK; refine ⟨c', K', hc', hK', fun l P hl hP => ?_⟩
      let Pp := P.filter fun x => -(l / 2) ≤ (x k : ℝ)
      have hp : HasQuarticGaugeOn c K Pp := h l Pp hl fun x => by
        unfold Pp; rw [Finset.mem_filter, hP]
        refine ⟨fun ⟨⟨hx, hf⟩, hkx⟩ => ?_, fun ⟨hx, hf⟩ => ?_⟩
        · refine ⟨fun j => ?_, hf⟩; by_cases hj : j = k
          · simpa [hj, orthantLower, hk] using And.intro hkx (hx k).2
          · simpa [orthantLower, hj] using hx j
        · refine ⟨⟨fun j => ?_, hf⟩, by simpa [orthantLower, hk] using (hx k).1⟩
          by_cases hj : j = k
          · have hkx := hx k; simp [orthantLower, hk] at hkx; simp [hj, orthantLower]
            constructor <;> linarith [hkx.1, hkx.2]
          · simpa [orthantLower, hj] using hx j
      refine hglue l (insert k A) k P hl hP hp (hasQuarticGaugeOn_of_reflect (k := k) _ Pp ?_ hp)
      intro x; simp only [Pp, Finset.mem_filter, hP]
      refine and_congr (and_congr (forall_congr' fun j => ?_) (exists_congr fun j => ?_)) ?_
      · by_cases hj : j = k
        · subst j; simp only [reflectCoord_apply, orthantLower, Finset.mem_insert_self, if_true, Int.cast_neg]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        · simp [hj, reflectCoord_apply]
      · by_cases hj : j = k <;> simp [hj, reflectCoord_apply]
      · simp only [reflectCoord_apply, if_true, Int.cast_neg]
        constructor <;> intro h <;> linarith
  exact key Finset.univ
end YangMills.Construction

namespace YangMills.Construction.FlatBoxes
open LatticeFractionalIntegration LatticePaths BlockAverages
abbrev LatticeSite : Type := Lattice4
def cornerBox (c : LatticeSite) (n : Fin 4 → ℕ) : Finset LatticeSite :=
  Fintype.piFinset fun j => Finset.Ico (c j) (c j + n j)
theorem mem_cornerBox {c : LatticeSite} {n : Fin 4 → ℕ} {x : LatticeSite} :
    x ∈ cornerBox c n ↔ ∀ j, c j ≤ x j ∧ x j < c j + n j := by simp [cornerBox, Fintype.mem_piFinset]
theorem card_cornerBox (c : LatticeSite) (n : Fin 4 → ℕ) : (cornerBox c n).card = ∏ j, n j := by
  simp [cornerBox, Fintype.card_piFinset]
-- Moving a box sum along short coordinate paths costs at most one bound per edge.
private theorem box_lipschitz (lo hi : LatticeSite) (F : LatticeSite → ℍ[ℝ]) (B : ℝ)
    (hB : 0 ≤ B) (hF : ∀ c ∈ boxBetween lo hi, ∀ j, c + basisVector j ∈ boxBetween lo hi →
    dist (F c) (F (c + basisVector j)) ≤ B) (m : ℕ) (x y : LatticeSite) (hx : x ∈ boxBetween lo hi)
    (hy : y ∈ boxBetween lo hi) (h : ∀ j, x j - y j ≤ m ∧ y j - x j ≤ m) : dist (F x) (F y) ≤ (4 : ℝ) * m * B := by
  let P := fun v => v ∈ boxBetween lo hi
  have walk (l : List PathStep) (a : LatticeSite) (hp : AllAlong P a l) :
      dist (F a) (F (endpoint a l)) ≤ l.length * B := by
    induction l generalizing a with
    | nil => simp [endpoint]
    | cons st r ih =>
      have hn := allAlong_head hp.2
      have hs : dist (F a) (F (a + FlatPairing.stepDisplacement st)) ≤ B := by
        obtain ⟨i, d⟩ := st
        cases d
        · rw [dist_comm]
          have e : a + FlatPairing.stepDisplacement (i, false) + basisVector i = a := by
            simp [FlatPairing.stepDisplacement]
          simpa only [e] using hF _ hn i (e.symm ▸ hp.1)
        · exact hF a hp.1 i hn
      rw [endpoint, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add hs (ih _ hp.2))
  obtain ⟨hp, he⟩ := axisPath_spec (y - x) 1
  have hs := allAlong_add (w := x) hp
  have ht := endpoint_add 0 x (axisPath (y - x) 1); rw [zero_add] at hs ht
  rw [he, sub_add_cancel] at ht
  have hb := length_axisPath_le_of_bounds (y - x) 1 (M := m) fun j => by
    have := h j
    rw [Pi.sub_apply]; omega
  rw [← ht]
  refine (walk _ x (allAlong_mono (fun v hv => mem_boxBetween_iff.mpr fun j => ?_) hs)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hB)
  have h1 := mem_boxBetween_iff.mp hx j
  have h2 := mem_boxBetween_iff.mp hy j; have h3 := hv j
  simp only [Pi.sub_apply, min_le_iff, le_max_iff] at h3; omega
-- At each scale take cubes smaller by a factor 256. Each endpoint contributes
-- a quarter of the target error, leaving half for the translated sums.
theorem flatBoxOscillation : flatBoxOscillationStatement := by
  refine ⟨(4 * 4096) ^ 4, by norm_num, fun i n lo hi f w E hn hlo hside hE hw hb hs => ?_⟩
  have osc (K : ℕ) (hK : 256 ^ K ≤ 256 * n) : ∀ x ∈ boxBetween lo hi, ∀ y ∈ boxBetween lo hi, (∀ j, x j -
    y j ≤ 8 * ((256 : ℤ) ^ K - 1) ∧ y j - x j ≤ 8 * ((256 : ℤ) ^ K - 1)) → dist (f x) (f y) ≤ 4096 * 4 ^ K * E := by
    induction K with
    | zero =>
      intro x hx y hy h
      have : x = y := funext fun j => by
        have := h j; norm_num at this; omega
      rw [this, dist_self]; positivity
    | succ K ih =>
      rw [pow_succ] at hK; specialize ih (by omega)
      let r : ℕ := 4 ^ K
      have hr : 256 ^ K = r ^ 4 := by
        unfold r
        rw [← pow_mul, mul_comm K, pow_mul] <;> norm_num
      have hr4 : 0 < r ^ 4 := by positivity
      have hz : (256 : ℤ) ^ K = (r : ℤ) ^ 4 := by exact_mod_cast hr
      have hrn : (r : ℤ) ^ 4 ≤ n := by exact_mod_cast (show r ^ 4 ≤ n by omega)
      let L (j : Fin 4) : ℕ := if j = i then 1 else r ^ 4
      let U := cornerBox 0 L
      have card : U.card = r ^ 12 := by
        unfold U; rw [card_cornerBox, ← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i)]
        have e : ∏ j ∈ Finset.univ.erase i, L j = ∏ _j ∈ Finset.univ.erase i, r ^ 4 :=
          Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
        rw [e, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp [L, ← pow_mul]
      have card' : (U.card : ℝ) = (r : ℝ) ^ 12 := by exact_mod_cast card
      let top : LatticeSite := fun j => hi j + 1 - L j
      let c (x : LatticeSite) : LatticeSite := fun j => min (x j) (top j)
      have inside (x) (hx : x ∈ boxBetween lo hi) : c x ∈ boxBetween lo top := by
        refine mem_boxBetween_iff.2 fun j => ⟨le_min (mem_boxBetween_iff.1 hx j).1 ?_, min_le_right _ _⟩
        by_cases hj : j = i
        · simp [top, L, hj, hlo]
        · have := hside j hj
          simp [top, L, hj]; omega
      have add (a) (ha : a ∈ boxBetween lo top) (u) (hu : u ∈ U) : a + u ∈ boxBetween lo hi := by
        refine mem_boxBetween_iff.2 fun j => ?_
        have h1 := mem_boxBetween_iff.1 ha j; have h2 := mem_cornerBox.1 hu j
        simp only [top, Pi.zero_apply, Pi.add_apply] at h1 h2 ⊢; omega
      let F (a : LatticeSite) := ∑ u ∈ U, f (a + u)
      have step (a) (ha : a ∈ boxBetween lo top) (j) (hj : a + basisVector j ∈ boxBetween lo top) :
          dist (F a) (F (a + basisVector j)) ≤ (r : ℝ) ^ 9 * E := by
        rw [dist_comm, dist_eq_norm, show F (a + basisVector j) - F a =
            ∑ u ∈ U, (f (a + basisVector j + u) - f (a + u)) by
              unfold F
              rw [Finset.sum_sub_distrib]]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun u => w (a + u)) ?_).trans ?_)
        · intro u hu; rw [add_right_comm a]
          exact hb _ (add a ha u hu) j (by rw [add_right_comm]; exact add _ hj u hu)
        have sum : ∑ u ∈ U, w (a + u) ^ 4 ≤ E ^ 4 :=
          (FinitePowerEstimates.sum_comp_le_of_injOn (T := fun u => a + u) (g := fun z => w z ^ 4)
            (fun _ _ _ _ e => add_left_cancel e) (add a ha) (fun z _ => by positivity)).trans hs
        exact FinitePowerEstimates.sum_le_of_card_and_sum_pow_le (p := 3)
          (fun u _ => hw (a + u)) (by positivity) card'.le sum (le_of_eq (by ring))
      have near (x) (hx : x ∈ boxBetween lo hi) :
          dist ((U.card : ℝ) • f x) (F (c x)) ≤ U.card * (4096 * (r : ℝ) * E) := by
        have e : (U.card : ℝ) • f x = ∑ _ ∈ U, f x := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
        rw [dist_eq_norm, e]; unfold F; rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 4096 * (r : ℝ) * E) ?_).trans_eq (by simp))
        intro u hu; rw [← dist_eq_norm]
        have q := ih x hx _ (add _ (inside x hx) u hu) (by
          intro j; have h1 := mem_boxBetween_iff.1 hx j
          have h2 := mem_cornerBox.1 hu j
          have h3 : (L j : ℤ) ≤ (r : ℤ) ^ 4 := by
            suffices h : L j ≤ r ^ 4 by exact_mod_cast h
            unfold L
            split <;> omega
          simp only [Pi.zero_apply] at h2; simp only [Pi.add_apply, c, top, hz]
          omega)
        simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using q
      intro x hx y hy h
      have mid := box_lipschitz lo top F ((r : ℝ) ^ 9 * E) (by positivity) step (2048 * r ^ 4)
        _ _ (inside x hx) (inside y hy) (by
          intro j; have := h j
          rw [pow_succ, hz] at this; simp only [c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          omega)
      have d := (dist_triangle _ (F (c x)) _).trans (add_le_add (near x hx)
        ((dist_triangle _ (F (c y)) _).trans (add_le_add mid ((dist_comm _ _).le.trans (near y hy)))))
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ U.card),
        ← dist_eq_norm, card'] at d
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < r ^ 12 by positivity)).mp; refine d.trans_eq ?_
      unfold r; push_cast
      rw [pow_succ (4 : ℝ) K]; ring
  intro x hx y hy
  let k := Nat.log 256 n; have h1 : 256 ^ k ≤ n := Nat.pow_log_le_self 256 (by omega)
  have h2 : (n : ℤ) < 256 ^ (k + 1) := by
    exact_mod_cast (show n < 256 ^ (k + 1) from Nat.lt_pow_succ_log_self (by norm_num) n)
  have d := osc (k + 1) (by rw [pow_succ]; omega) x hx y hy (by
    intro j; have hu := mem_boxBetween_iff.1 hx j
    have hv := mem_boxBetween_iff.1 hy j
    by_cases hj : j = i
    · subst j; omega
    · have := hside j hj
      omega)
  rw [dist_eq_norm] at d
  have hn' : (256 : ℝ) ^ k ≤ n := by exact_mod_cast h1
  refine (pow_le_pow_left₀ (norm_nonneg _) d 4).trans ?_
  have e : ((4096 : ℝ) * 4 ^ (k + 1) * E) ^ 4 = (4 * 4096) ^ 4 * 256 ^ k * E ^ 4 := by
    rw [pow_succ, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul, mul_comm 4 k, pow_mul]; ring
  rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (by positivity)
end YangMills.Construction.FlatBoxes
end
