import YangMills.Expansion.Coupling.DensityOfTheStepIsLocalProof
import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
import YangMills.Expansion.Coupling.LeastActionIsWellAtTheTopProof
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages Filter
private theorem torusStepParameters_admissible (T : ColdStepAtMirrorFrames.StepParameters) [NeZero T.L]
    (g : LumpContours.LumpGrid T.L) (hT : T.IsOrdered)
    (hL : 2 ^ 16 ≤ T.L) (hn₀ : 4096 ≤ T.n₀) : (torusStepParameters T g).Admissible := by
  have hLpos : 0 < T.L := by omega
  have hE : 0 < T.E := by linarith [hT.one_le_E]
  refine ⟨hT.one_le_a, hT.odd_L, hL, hT.σ_pos, by norm_num [torusStepParameters], by norm_num [torusStepParameters],
    by norm_num [torusStepParameters], hT.κ_pos, ?_, hE, hT.one_le_E, ?_, ?_, by norm_num [torusStepParameters],
    by norm_num [torusStepParameters], hn₀, ?_, ?_⟩
  · show 0 < (T.L : ℝ) ^ (1 / 640 : ℝ); positivity
  · show 11 * 2 ^ 12 * 0 < T.L; omega
  · show 0 < T.E / T.η₃; exact div_pos hE hT.η₃_pos
  · show (1 : ℝ) ≤ ((2 : ℝ) ^ 16) ^ 100; exact one_le_pow₀ (by norm_num)
  · show 2 ^ 16 ≤ TorusLumps.clusterRange (((2 : ℝ) ^ 16) ^ 100); unfold TorusLumps.clusterRange
    have hroot : (((2 : ℝ) ^ 16) ^ 100) ^ ((1 : ℝ) / 100) = (2 : ℝ) ^ 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hroot]
    exact show ((2 : ℕ) ^ 16 : ℕ) ≤ ⌈(2 : ℝ) ^ 16⌉₊ from by
      exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ 16)
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor TorusLumps.StepParameters.weight in
private theorem isCurvatureFamilyOnMultiples_of_regular (hread : TopFamilyOnTori)
    (T : ColdStepAtMirrorFrames.StepParameters) [NeZero T.L]
    (g : LumpContours.LumpGrid T.L) (hT : T.IsOrdered) (hn₀ : 0 < T.n₀) (htrans : expansionTransportAt T)
    (star : Bool) (t : ℕ) (x : ℝ) (f : LocalFamily) (hx : T.coupling ≤ x)
    (hrow : IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f)
    (hD : IsLocalDensity T.L t T.n₀ (5 / 4 * T.σ) (expansionAtFrameFamily T star x f)) :
    TorusLumps.IsCurvatureFamilyOnMultiples (torusStepParameters T g) 1 T.energyRatio
      (densityOfTopFamily T.L t (expansionAtFrameFamily T star x f)) := by
  set G := expansionAtFrameFamily T star x f with hG
  have hσ : 0 < T.σ := hT.σ_pos
  have hσle : T.σ ≤ 5 / 4 * T.σ := by linarith
  have hE : 0 < T.E := by linarith [hT.one_le_E]
  have hEE : T.E ≤ T.energyRatio := le_div_self hE.le hT.η₃_pos hT.η₃_le_one
  have hw := torusDecayFactor_positive T.L T.decayRate
  obtain ⟨hS, hdec, -, -⟩ := hread T.L t T.n₀ T.σ G hn₀
  obtain ⟨-, -, hcmpc, -⟩ := hread T.L t T.n₀ T.σ (centredFamily G) hn₀
  have hDσ := hD.restrict hσle
  have hDec : DerivDecay T.L t T.n₀ T.σ G (fun _ n => T.energyRatio / torusDecayFactor T.L T.decayRate n) := fun F hF Y V k c X hV h1 h3 hX => by
    obtain ⟨hTr, _⟩ := htrans t x f F V hx hrow hF (hV.mono hσle) star
    have hball : InBallProduct T.ballRadius (0 : StepVariable (finiteCells F)) := fun b => by
      simpa using StepParameters.ballRadius_pos_of (T := T) hσ
    rcases (by omega : k ≤ 2 ∨ k = 3) with hk | rfl
    · refine (hTr.lowDeriv Y k c X h1 hk hX).trans ?_
      apply div_le_div_of_nonneg_right _ (hw _).le; nlinarith
    · refine (hTr.thirdDeriv Y 0 c X hball hX).trans ?_
      apply div_le_div_of_nonneg_right _ (hw _).le; nlinarith
  have hCmp : IsLocalOnTori T.L t T.n₀ T.σ (centredFamily G)
      (fun r => T.energyRatio / torusDecayFactor T.L T.decayRate r) := fun F F' hF hF' Y Y' V V' r k h X hV hV' hA hk hb hX => by
    obtain ⟨_, hloc⟩ := htrans t x f F V hx hrow hF (hV.mono hσle) star
    have h1 := hloc F' V' Y Y' r hF' (hV'.mono hσle) hA k h X hk hb hX
    rcases (open Classical in Decidable.em (k = 0)) with rfl | hk0
    · obtain ⟨_, hloc₀⟩ := htrans t x f F (uniformField F F.top) hx hrow hF
        (uniformField_small (by positivity)) star
      have hA₀ : AgreeOnBall (finiteCells F) (uniformField F F.top) (finiteCells F') (uniformField F' F'.top) Y Y' r :=
        ⟨hA.1, hA.2.1, hA.2.2.1, fun _ _ => rfl⟩
      have h2 := hloc₀ F' (uniformField F' F'.top) Y Y' r hF' (uniformField_small (by positivity)) hA₀ 0 h X hk hb hX
      rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero] at h1 h2 ⊢
      show |(G F Y V - G F Y (uniformField F F.top)) - (G F' Y' V' - G F' Y' (uniformField F' F'.top))| ≤ _
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_); rw [← add_div]
      apply div_le_div_of_nonneg_right _ (hw _).le; nlinarith
    · unfold centredFamily
      rw [bondDeriv_sub_const_of_ne_zero hk0, bondDeriv_sub_const_of_ne_zero hk0]; refine h1.trans ?_
      apply div_le_div_of_nonneg_right _ (hw _).le; nlinarith
  obtain ⟨s1, s2, -⟩ := hS hDσ
  have hwe (m : ℕ) : (torusStepParameters T g).weight m = torusDecayFactor T.L T.decayRate m := by
    unfold TorusLumps.StepParameters.weight torusDecayFactor; rfl
  refine ⟨?_, fun n _ hn _ y γ W hW => s2 n hn y γ W hW, ?_, ?_⟩
  · exact fun n _ hn _ y W hW => s1 n hn y W hW
  · intro n _ hn _ y W hW k c X h1 h3 hX
    rw [hwe]; exact hdec _ hDec n hn y W hW k c X h1 h3 hX
  · intro n n' _ _ hn hn' _ _ y y' V V' m h1 h2 hV hV' hA k h X hk hbox hX
    rw [hwe]; exact hcmpc _ hCmp n n' hn hn' y y' V V' m h1 h2 hV hV' hA k h X hk hbox hX
theorem expansionAtFrameIsCurvatureFamily_of_topFamilyOnTori (hread : TopFamilyOnTori) :
    expansionAtFrameIsCurvatureFamily := by
  intro T _ g hT hL hn₀
  refine ⟨torusStepParameters_admissible T g hT hL hn₀, fun htr star t x f hx hrow hD => ?_⟩
  exact isCurvatureFamilyOnMultiples_of_regular hread T g hT (by omega) htr star t x f hx hrow hD
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open BlockAverages
def AxialBoundAt (L₀ : ℕ) : Prop := ∀ (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) (F : BlockFrame)
    (X₀ X₁ : imaginaryQuaternions) (y : F.Site F.depth),
    L₀ ≤ L → Odd L → 0 < σ → 0 ≤ δ → 0 ≤ E → IsRegularFamily L t n₀ σ δ E E₃ f → IsCubicTorusAbove L t n₀ F →
    (∀ i, 2 * L ^ 2 + 2 < F.period F.depth i) → ‖X₀‖ = 1 → ‖X₁‖ = 1 →
    SmallAxialTest y (fun b b' => bondDeriv (f F y) (uniformField F F.depth) ![b, b'] ![X₀, X₁]) E
def SecondOrderAxialBound : Prop := ∃ L₀, AxialBoundAt L₀

open scoped Topology
open BlockOffsets
namespace AxialSecondOrder
def intSize (k : ℤ) : ℝ := max 1 |(k : ℝ)|
def inverseSquareWeight (k : ℤ) : ℝ := (intSize k ^ 2)⁻¹
def bondWeight (p : (Fin 4 → ℤ) × Fin 4) : ℝ := ∏ i, inverseSquareWeight (p.1 i)
theorem one_le_intSize (k : ℤ) : 1 ≤ intSize k := le_max_left _ _
theorem inverseSquareWeight_nonneg (k : ℤ) : 0 ≤ inverseSquareWeight k := inv_nonneg.2 (sq_nonneg _)
theorem bondWeight_nonneg (p) : 0 ≤ bondWeight p := Finset.prod_nonneg fun _ _ => inverseSquareWeight_nonneg _
theorem summable_bondWeight : Summable bondWeight := by
  have hs : Summable inverseSquareWeight := by
    refine (Real.summable_one_div_int_pow.2 (by decide : 1 < 2)).congr_cofinite ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [inverseSquareWeight, intSize, max_eq_right hk1, sq_abs, one_div]
  exact LatticeProductSums.summable_on_finite_fibre
    (LatticeProductSums.summable_coordinate_product (fun _ : Fin 4 => inverseSquareWeight) (fun _ => hs))
    (fun _ => Finset.prod_nonneg fun _ _ => inverseSquareWeight_nonneg _)
-- The locality scale pays for one factor of L when summing the tail,
-- two linear potentials and two summable four-dimensional weights.
theorem weighted_decay {L : ℕ} {δ m : ℝ} (hL : 1 ≤ (L : ℝ)) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hLm : (L : ℝ) ≤ m ^ 128) :
    (L : ℝ) ^ 14 * m ^ 18 ≤ torusDecayFactor L δ m := by
  have he : 1 ≤ Real.exp (δ * m) := Real.one_le_exp (by positivity); unfold torusDecayFactor
  refine le_trans (le_trans ?_ (le_max_right _ _)) (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) he)
  rw [div_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / 640 : ℝ)) 16000, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num; rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg L) hLm _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hm (by norm_num)
variable {F : BlockFrame}
def supNorm (h : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (h i).natAbs
def linearPotential (Fm : Fin 4 → Fin 4 → ℝ) (p : (Fin 4 → ℤ) × Fin 4) : ℝ :=
  ∑ l : Fin 4, if p.2 < l then (p.1 l : ℝ) * Fm l p.2 else 0
theorem abs_linearPotential_le {Fm : Fin 4 → Fin 4 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ i j, Fm i j = -Fm j i) (h : ∀ i j, i < j → |Fm i j| ≤ D)
    (p : (Fin 4 → ℤ) × Fin 4) {m : ℕ} (hm : supNorm p.1 ≤ m) : |linearPotential Fm p| ≤ m * (4 * D) := by
  unfold linearPotential; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, (m : ℝ) * D := by
      refine Finset.sum_le_sum fun l _ => ?_; split_ifs with hl
      · rw [abs_mul, ha l p.2, abs_neg]
        exact mul_le_mul ((abs_coord_le_supNorm _ _).trans (Nat.cast_le.mpr hm)) (h _ _ hl) (abs_nonneg _) (by positivity)
      · rw [abs_zero]; positivity
    _ = _ := by simp; ring
theorem isAntisymmetricCurvature_smul (Fm : Fin 4 → Fin 4 → ℝ) (hFm : ∀ μ ν, Fm μ ν = - Fm ν μ)
    (X : imaginaryQuaternions) :
    IsAntisymmetricCurvature fun μ ν => Fm μ ν • X := fun μ ν => by
  show Fm μ ν • X = - (Fm ν μ • X); rw [hFm μ ν, neg_smul]
theorem isLinearPotential_smul (Fm : Fin 4 → Fin 4 → ℝ) (hFm : ∀ μ ν, Fm μ ν = - Fm ν μ) (X : imaginaryQuaternions) :
    IsLinearPotential (fun μ ν => Fm μ ν • X) (fun p => linearPotential Fm p • X) := by
  refine ⟨fun μ ν => if μ < ν then Fm ν μ • X else 0, fun _ => 0, ?_, ?_⟩
  · intro x μ; simp only [linearPotential, add_zero, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_; split_ifs
    · rw [mul_smul]
    · simp
  · intro μ ν; rcases lt_trichotomy μ ν with h | h | h
    · simp only [if_neg (not_lt.2 h.le : ¬ ν < μ), if_pos h, zero_sub]
      exact (isAntisymmetricCurvature_smul Fm hFm X μ ν).symm
    · subst h; simp [(show Fm μ μ = 0 from by linarith [hFm μ μ])]
    · simp only [if_neg (not_lt.2 h.le), if_pos h, sub_zero]
theorem inv_pow_eight_le_bondWeight (p : (Fin 4 → ℤ) × Fin 4) (m : ℝ) (hm : 1 ≤ m) (hh : (supNorm p.1 : ℝ) ≤ m) :
    (m ^ 8)⁻¹ ≤ bondWeight p := by
  have h1 (i) : (m ^ 2)⁻¹ ≤ inverseSquareWeight (p.1 i) := by
    have hub : intSize (p.1 i) ≤ m := max_le hm ((abs_coord_le_supNorm _ _).trans hh)
    have hpos : 0 < intSize (p.1 i) ^ 2 := by positivity [one_le_intSize (p.1 i)]
    exact inv_anti₀ hpos (pow_le_pow_left₀ (by linarith [one_le_intSize (p.1 i)]) hub 2)
  have e : (m ^ 8)⁻¹ = ∏ _i : Fin 4, (m ^ 2)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
  exact e.symm ▸ Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i
theorem siteSupDist_add_right {j : ℕ} (y : F.Site j) (h : Fin 4 → ℤ) (hh : ∀ i, 2 * |h i| < (F.period j i : ℤ)) :
    siteSupDist y (y + siteOfCoords j h) = supNorm h :=
  (FlatResponseSums.siteSupDist_comm _ _).trans (congrArg supNorm (FlatResponseSums.siteOffset_add_siteOfCoords y h hh))
theorem two_mul_abs_lt_of_supNorm {per : ℕ} (h : Fin 4 → ℤ) (i : Fin 4) (hp : 2 * supNorm h < per) :
    2 * |h i| < (per : ℤ) := by
  rw [Int.abs_eq_natAbs]
  have : (h i).natAbs ≤ supNorm h := LatticePaths.natAbs_le_supNorm h i; omega
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem abs_limit_le_decay {L t n₀ : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily} (hrow : IsRegularFamily L t n₀ σ δ E E₃ f)
    (hσ : 0 < σ) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hL : 1 ≤ L) (q : BondBilinearForm)
    (hq : ∀ b b' X X', Filter.Tendsto (fun n => hessianAtTrivial f L t n b b' X X') Filter.atTop (𝓝 (q b b' X X')))
    (p p' : (Fin 4 → ℤ) × Fin 4) {X₀ X₁ : imaginaryQuaternions} (hX₀ : ‖X₀‖ = 1) (hX₁ : ‖X₁‖ = 1) :
    |q p p' X₀ X₁| ≤ E / torusDecayFactor L δ ((max (supNorm p.1) (supNorm p'.1) : ℕ) : ℝ) := by
  refine le_of_tendsto ((hq p p' X₀ X₁).abs) ?_
  filter_upwards [Filter.eventually_ge_atTop (n₀ + 2 * (supNorm p.1 + supNorm p'.1) + 3)] with n hn
  have hnL : n ≤ n * L := Nat.le_mul_of_pos_right n hL
  have hlow : IsCubicTorusAbove L t n₀ (cubicTorusFrame L t n) := ⟨rfl, rfl, n, fun _ => rfl, by omega⟩
  have hd := hrow.decay _ hlow 0 (uniformField _ _) 2 (bondsAt 0 ![p, p']) ![X₀, X₁]
    (uniformField_small hσ) (by norm_num) (by norm_num) (_root_.YangMills.Construction.ClusterExpansionOfAStep.areUnitVectors_pair hX₀ hX₁)
  rw [if_neg (by norm_num)] at hd; refine le_trans hd ?_
  refine div_le_div_of_nonneg_left hE (torusDecayFactor_positive _ _ _)
    (torusDecayFactor_mono_of_nonneg _ hδ (Nat.cast_nonneg _) ?_)
  have hper (i) : (cubicTorusFrame L t n).period (cubicTorusFrame L t n).depth i = n * L := period_depth i
  let y : (cubicTorusFrame L t n).Site (cubicTorusFrame L t n).depth := 0
  have span (l : Fin 2) := bondSpan_ge_siteSupDist y (bondsAt y ![p, p']) l
  refine Nat.cast_le.mpr (max_le ?_ ?_)
  · exact (siteSupDist_add_right y p.1 fun i => two_mul_abs_lt_of_supNorm _ _
      (by rw [hper]; omega)).symm.trans_le (span 0)
  · exact (siteSupDist_add_right y p'.1 fun i => two_mul_abs_lt_of_supNorm _ _
      (by rw [hper]; omega)).symm.trans_le (span 1)
theorem abs_bondDeriv_sub_limit_le {F : BlockFrame} {n₀ r : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily}
    (hrow : IsRegularFamily F.blockSide F.depth n₀ σ δ E E₃ f)
    (hF : IsCubicTorusAbove F.blockSide F.depth n₀ F) (hσ : 0 < σ) (hL : 1 ≤ F.blockSide) (q : BondBilinearForm)
    (hq : ∀ b b' X X', Filter.Tendsto (fun n => hessianAtTrivial f F.blockSide F.depth n b b' X X')
      Filter.atTop (𝓝 (q b b' X X')))
    (hper : ∀ i, 2 * r + 2 < F.period F.depth i) (y : F.Site F.depth) (p p' : (Fin 4 → ℤ) × Fin 4)
    (hp : BondWithinRadius r p) (hp' : BondWithinRadius r p') {X₀ X₁ : imaginaryQuaternions}
    (hX₀ : ‖X₀‖ = 1) (hX₁ : ‖X₁‖ = 1) :
    |bondDeriv (f F y) (uniformField F F.depth) (bondsAt y ![p, p']) ![X₀, X₁] - q p p' X₀ X₁| ≤
      E / torusDecayFactor F.blockSide δ r := by
  refine le_of_tendsto ((tendsto_const_nhds.sub (hq p p' X₀ X₁)).abs) ?_
  filter_upwards [Filter.eventually_ge_atTop (n₀ + 2 * r + 3)] with n hn
  have hnL : n ≤ n * F.blockSide := Nat.le_mul_of_pos_right n hL
  have hlow : IsCubicTorusAbove F.blockSide F.depth n₀ (cubicTorusFrame F.blockSide F.depth n) :=
    ⟨rfl, rfl, n, fun _ => rfl, by omega⟩
  have hper' (i) : 2 * r + 2 <
      (cubicTorusFrame F.blockSide F.depth n).period (cubicTorusFrame F.blockSide F.depth n).depth i := by
    have : (cubicTorusFrame F.blockSide F.depth n).period (cubicTorusFrame F.blockSide F.depth n).depth i =
      n * F.blockSide := period_depth i
    omega
  have hl := hrow.locality F (cubicTorusFrame F.blockSide F.depth n) hF hlow y 0 (uniformField F F.depth)
    (uniformField _ _) r 2 ![p, p'] ![X₀, X₁]
    (uniformField_small hσ) (uniformField_small hσ) ⟨hper, hper', fun _ _ => rfl⟩
    (by norm_num) (by intro l; fin_cases l; exacts [hp, hp']) (_root_.YangMills.Construction.ClusterExpansionOfAStep.areUnitVectors_pair hX₀ hX₁)
  simp only [bondDeriv_subtractTrivial_pos (by decide : 2 ≠ (0 : ℕ))] at hl; exact hl
end AxialSecondOrder
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
open AxialSecondOrder in
theorem secondOrderAxialBound_holds : SecondOrderAxialBound := by
  let Pair := ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4)
  let K := ∑' P : Pair, bondWeight P.1 * bondWeight P.2; refine ⟨⌈K⌉₊ + 2, ?_⟩
  intro L t n₀ σ δ E E₃ f F X₀ X₁ y hL0 hodd hσ hδ hE hrow hF hper hX₀ hX₁
  intro R hR1 hR2 hR128 Fm Fm' hFm hFm' D D' hD hD' hB hB'; obtain ⟨hFL, hFt, n, hside, hn⟩ := id hF
  subst hFL; subst hFt; have hLbig : 2 ≤ F.blockSide := by omega
  have hL1 : (1 : ℝ) ≤ (F.blockSide : ℝ) := by exact_mod_cast (by omega : 1 ≤ F.blockSide)
  have hKL : K ≤ (F.blockSide : ℝ) := (Nat.le_ceil (K)).trans (by exact_mod_cast (by omega : ⌈K⌉₊ ≤ F.blockSide))
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRL : R ≤ F.blockSide := by exact_mod_cast (show (R : ℝ) ≤ F.blockSide by nlinarith only [hR1r, hR2])
  have hR3 : R + 1 ≤ F.blockSide ^ 2 := by nlinarith only [hRL, hLbig]
  set box : Finset ((Fin 4 → ℤ) × Fin 4) :=
    (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ with hbox
  have hmem (p) : p ∈ box ↔ ∀ i, |p.1 i| ≤ (R : ℤ) := by
    simp only [hbox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true, abs_le]
  have hsn (p) (hp : p ∈ box) : supNorm p.1 ≤ R := WithinRadius.sup_natAbs_le ((hmem p).mp hp)
  have hperiod (i) : 2 * R < F.period F.depth i := by have := hper i; omega
  obtain ⟨q, hlim, hq0⟩ := hrow.flat_limit
  have hpos (i) : 0 < F.extent i := by
    have h := hper i; rw [period_depth] at h
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h; omega
  set ι : (Fin 4 → ℤ) × Fin 4 → F.Site F.depth × Fin 4 := fun p => (y + siteOfCoords F.depth p.1, p.2) with hι
  have reindex (g : F.Site F.depth × Fin 4 → ℝ) :
      ∑ b ∈ (fineBonds F).filter (fun b => siteSupDist b.1 y ≤ R), g b = ∑ p ∈ box, g (ι p) := by
    exact FlatResponseSums.sum_nearbyBonds hodd hpos hperiod y g
  have hax (G : Fin 4 → Fin 4 → ℝ) (p) (hp : p ∈ box) :
      axialGaugePotential y G (ι p).1 (ι p).2 = linearPotential G p := by
    unfold axialGaugePotential linearPotential
    simp only [hι, (FlatResponseSums.siteOffset_add_siteOfCoords y p.1 (FlatResponseSums.offset_small hperiod ((hmem p).mp hp)))]
  have hbf (p) (p') : bondsAt y ![p, p'] = ![ι p, ι p'] := funext fun l => by
    fin_cases l <;> rfl
  have hper2 : ∀ i, 2 * F.blockSide ^ 2 + 2 < F.period F.depth i := hper
  have hinbox (p) (hp : p ∈ box) : BondWithinRadius (F.blockSide ^ 2) p := by
    have ho : WithinRadius R p.1 := (hmem p).1 hp
    exact ⟨NearUniformTop.withinRadius_mono (by omega) ho,
      NearUniformTop.withinRadius_mono hR3 (NearUniformTop.withinRadius_add_single _ _ ho)⟩
  have hom (p p' : (Fin 4 → ℤ) × Fin 4) (r s : ℝ) : q p p' (r • X₀) (s • X₁) = r * s * q p p' X₀ X₁ := by
    refine tendsto_nhds_unique (hlim p p' (r • X₀) (s • X₁)) (((hlim p p' X₀ X₁).const_mul (r * s)).congr' ?_)
    exact Filter.Eventually.of_forall fun n =>
      (bondDeriv_scale_pair (f (cubicTorusFrame F.blockSide F.depth n) 0) _ _ X₀ X₁ r s).symm
  have hsum := hq0 (fun μ ν => Fm μ ν • X₀) (fun μ ν => Fm' μ ν • X₁) (fun p => linearPotential Fm p • X₀)
    (fun p => linearPotential Fm' p • X₁) (isAntisymmetricCurvature_smul Fm hFm X₀)
    (isAntisymmetricCurvature_smul Fm' hFm' X₁) (isLinearPotential_smul Fm hFm X₀) (isLinearPotential_smul Fm' hFm' X₁)
  set cc : ℝ := E * (4 * D) * (4 * D') / (F.blockSide : ℝ) ^ 14 with hcc; have hcc0 : 0 ≤ cc := by positivity
  have hout (p) (hp : p ∉ box) : R + 1 ≤ supNorm p.1 := by
    by_contra hlt
    refine hp ((hmem p).2 fun i => ?_); rw [Int.abs_eq_natAbs]
    have : (p.1 i).natAbs ≤ supNorm p.1 := LatticePaths.natAbs_le_supNorm p.1 i; omega
  -- Extend the finite Hessian by zero. Compare it directly to the limiting form
  -- at the locality radius inside the box and the separation radius outside it.
  let H (P : Pair) := if P ∈ box ×ˢ box then
    bondDeriv (f F y) (uniformField F F.depth) ![ι P.1, ι P.2] ![X₀, X₁] else 0
  let A (P : Pair) := linearPotential Fm P.1 * linearPotential Fm' P.2 * H P
  let B (P : Pair) := q P.1 P.2 (linearPotential Fm P.1 • X₀) (linearPotential Fm' P.2 • X₁)
  have hpoint (P : Pair) : |A P - B P| ≤ cc * (bondWeight P.1 * bondWeight P.2) := by
    obtain ⟨m, hmR, hmP, hq1⟩ : ∃ m : ℕ, R + 1 ≤ m ∧ max (supNorm P.1.1) (supNorm P.2.1) ≤ m ∧
        |H P - q P.1 P.2 X₀ X₁| ≤ E / torusDecayFactor F.blockSide δ m := by
      by_cases hP : P ∈ box ×ˢ box
      · obtain ⟨hp, hp'⟩ := Finset.mem_product.mp hP
        refine ⟨F.blockSide ^ 2, hR3, (max_le (hsn _ hp) (hsn _ hp')).trans (by omega), ?_⟩
        have h := abs_bondDeriv_sub_limit_le hrow hF hσ (by omega) q hlim hper2 y P.1 P.2
          (hinbox _ hp) (hinbox _ hp') hX₀ hX₁
        simpa only [H, if_pos hP, hbf] using h
      · refine ⟨_, ?_, le_rfl, ?_⟩
        · by_cases h1 : P.1 ∈ box
          · exact (hout _ (show P.2 ∉ box from fun h2 => hP (Finset.mem_product.2 ⟨h1, h2⟩))).trans (le_max_right _ _)
          · exact (hout _ h1).trans (le_max_left _ _)
        · simpa only [H, if_neg hP, zero_sub, abs_neg] using
            abs_limit_le_decay hrow hσ hδ hE (by omega) q hlim P.1 P.2 hX₀ hX₁
    obtain ⟨hp, hp'⟩ := max_le_iff.mp hmP
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm2 : (F.blockSide : ℝ) ≤ (m : ℝ) ^ 128 := by
      exact hR128.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmR) _)
    have hq2 := hq1.trans (div_le_div_of_nonneg_left hE (by positivity) (weighted_decay hL1 hδ hm1 hm2))
    have hP1 := abs_linearPotential_le hD hFm hB P.1 hp
    have hP2 := abs_linearPotential_le hD' hFm' hB' P.2 hp'
    unfold A B; rw [hom, ← mul_sub, abs_mul, abs_mul]
    have hg1 := inv_pow_eight_le_bondWeight P.1 (m : ℝ) hm1 (by exact_mod_cast hp)
    have hg2 := inv_pow_eight_le_bondWeight P.2 (m : ℝ) hm1 (by exact_mod_cast hp')
    refine (mul_le_mul (mul_le_mul hP1 hP2 (abs_nonneg _) (by positivity)) hq2 (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hg1 hg2 (by positivity) (bondWeight_nonneg _)) hcc0)
    apply le_of_eq; rw [hcc]
    field_simp
    <;> ring
  have hv : HasSum A (∑ P ∈ box ×ˢ box, A P) := hasSum_sum_of_ne_finset_zero fun P hP => by simp [A, H, hP]
  have hzero : HasSum B 0 := hsum; have hdiff := hv.sub hzero; rw [sub_zero] at hdiff
  have hbound : |∑ P ∈ box ×ˢ box, A P| ≤ cc * K := by
    have hs := summable_bondWeight.mul_of_nonneg summable_bondWeight bondWeight_nonneg bondWeight_nonneg
    rw [← Real.norm_eq_abs]
    exact hdiff.norm_le_of_bounded (hs.hasSum.mul_left cc) fun P => by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hpoint P
  rw [Finset.sum_product] at hbound
  have htail : cc * K ≤ E * (4 * D) * (4 * D') * ((F.blockSide : ℝ) ^ 13)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hKL hcc0).trans_eq ?_; rw [hcc]
    field_simp
    <;> ring
  refine le_trans (le_of_eq ?_) ((hbound.trans htail).trans_eq (by ring))
  apply congrArg abs; rw [reindex]; refine Finset.sum_congr rfl fun p hp => ?_
  rw [reindex]; refine Finset.sum_congr rfl fun p' hp' => ?_
  have hmem' : (p, p') ∈ box ×ˢ box := Finset.mem_product.mpr ⟨hp, hp'⟩
  simp only [A, H, if_pos hmem', hax Fm p hp, hax Fm' p' hp']; ring
end
open scoped Quaternion Topology
open BlockAverages Estimates Interpolation BlockOffsets
/-- Pull a block variation back along the fine-field motion once, before
summing over sites. The list of directions may repeat or omit coordinates. -/
theorem blockVariationAlongMotion {F : BlockFrame} {star : Bool} {a ρ : ℝ} {m p k : ℕ}
    {η : StepVariable (finiteCells F)} {V : F.GaugeField F.top} {W : F.GaugeField F.depth}
    {c : Fin p → F.Site F.top × Fin 4} {X : Fin p → imaginaryQuaternions}
    {α : (Fin p → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hSm : SmoothAlongMotion) (hk : k ≤ 3) (l : Fin k → Fin p) (f : LocalFamily) (Y : F.Cell)
    (hper : ∀ i, F.period F.depth i ≠ 0) (h0 : ∀ x i, α 0 x i = 0) (hC : ∀ x i, ContDiffAt ℝ 3 (fun τ => α τ x i) 0)
    (hid : ∀ᶠ τ in 𝓝 0, fieldAboveFrame star a ρ m (leftTranslate (bondSpread c X τ) V) η = leftTranslate (α τ) W)
    (hG : ∀ y, ContDiffThreeAlongBonds (subtractTrivial f F y) W) :
    bondDeriv (cellCentredExpansion star a ρ m f Y η) V (c ∘ l) (X ∘ l) = ∑ y ∈ blockFineSites Y,
        iteratedFDeriv ℝ k (fun τ => subtractTrivial f F y (leftTranslate (α τ) W)) 0
          (fun i => Pi.single (l i) 1) := by
  let g (y : F.Site F.depth) (τ : Fin p → ℝ) := subtractTrivial f F y (leftTranslate (α τ) W)
  have hg (y) (_ : y ∈ blockFineSites Y) : ContDiffAt ℝ k (g y) 0 :=
    (hSm F F.depth 3 _ (subtractTrivial f F y) W α hper (hG y) hC h0).of_le (by exact_mod_cast hk)
  have he : (fun τ => cellCentredExpansion star a ρ m f Y η (leftTranslate (bondSpread c X τ) V)) =ᶠ[𝓝 0]
      (fun τ => ∑ y ∈ blockFineSites Y, g y τ) := by
    filter_upwards [hid] with τ h
    simp only [cellCentredExpansion, centredExpansion, h, blockFineSites, g]
  have hd := (ContDiffAt.sum (f := g) hg).congr_of_eventuallyEq he
  rw [← Subfamily.iteratedFDeriv_bondSpread_subfamily _ _ _ _ _ hd, (he.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_fun_sum_apply (n := k) (f := g) (u := blockFineSites Y) hg, ContinuousMultilinearMap.sum_apply]

namespace FlatTopExpansionHessian
variable {F : BlockFrame}
theorem coordsAboveFrame_zero (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) (x : F.Site F.depth) (i : Fin 4) :
    coordsAboveFrame true a ρ m V 0 x i = torusCoordinate a ρ (x, i) V := by
  simp [coordsAboveFrame, stepFrame, torusCoordinate, SharedProofs.stepCoordinates_zero]
theorem motionComponent_first {a : ℝ} {c : ColdChainParameters} (hc : c.Admissible a F.blockSide)
    (hF : IsLargeCubicTorus F) (m : ℕ) (cc : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions)
    (α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions) (h0 : ∀ x i, α 0 x i = 0)
    (hC : ∀ x i, ContDiffAt ℝ 3 (fun τ => α τ x i) 0)
    (hev : ∀ᶠ τ in 𝓝 (0 : Fin 2 → ℝ),
      fieldAboveFrame true a c.ρA m (leftTranslate (bondSpread cc X τ) (uniformField F F.top)) 0 =
        leftTranslate (α τ) (uniformField F F.depth))
    (l : Fin 2) (x : F.Site F.depth) (i : Fin 4) :
    motionComponent α ![l] x i = bondDeriv (torusCoordinate a c.ρA (x, i)) (uniformField F F.top) ![cc l] ![X l] +
      (if IsCrossingBond (x, i) ∧ enclosingCell x = (cc l).1 ∧ i = (cc l).2 then X l else 0) := by
  set e₁ : Fin 2 → ℝ := Pi.single l 1 with he₁
  have ha : HasDerivAt (fun s : ℝ => α (s • e₁) x i) (motionComponent α ![l] x i) 0 := by
    unfold motionComponent; rw [iteratedFDeriv_one_apply]
    simpa only [HasLineDerivAt, zero_add, Matrix.cons_val_zero] using
      ((hC x i).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt e₁
  have hexp := hasDerivAt_expUnit_path (fun s : ℝ => α (s • e₁) x i) _ (by simp [h0]) ha
  set V : ℝ → F.GaugeField F.top := fun s => leftTranslate (bondSpread cc X (s • e₁)) (uniformField F F.top)
    with hV
  have htend := YangMills.Construction.Calculus.tendsto_smul_line_zero e₁
  have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), ((fieldAboveFrame true a c.ρA m (V s) 0 x i : UnitQuaternion) : ℍ[ℝ]) =
      ((expUnit (α (s • e₁) x i) : UnitQuaternion) : ℍ[ℝ]) := by
    filter_upwards [htend.eventually hev] with s hs
    simp only [hV]; rw [hs]; simp [leftTranslate, uniformField]
  have hQ := hexp.congr_of_eventuallyEq hev2
  have hfield (s) : fieldAboveFrame true a c.ρA m (V s) 0 x i =
      torusMinimizingField a c.ρA (topAbelianField (X l) (cc l) s) x i := by
    have hv : V s = topAbelianField (X l) (cc l) s := by
      rw [← leftTranslate_bondSpread_uniformField (cc l) (X l) (fun _ => s)]
      unfold V; congr 1
      simpa [he₁, Function.comp_def, Matrix.cons_fin_one, Subfamily.subfamilyMap, Fin.sum_univ_one] using
        (Subfamily.bondSpread_comp cc X (fun _ : Fin 1 => l) (fun _ => s)).symm
    rw [hv]; unfold fieldAboveFrame torusMinimizingField
    congr 1; exact funext fun x' => funext fun i' => coordsAboveFrame_zero _ _ _ _ _ _
  simp_rw [hfield] at hQ
  exact Subtype.ext (hQ.unique (hasDerivAt_torusMinimizingField hc rfl hF (cc l) (X l) x i).1)
theorem fineBonds_cover (hodd : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (b : F.Site F.depth × Fin 4) : b ∈ fineBonds F := by
  exact Finset.mem_product.2 ⟨blocksCoverLowerLevel F hodd (fun i => zero_lt_two.trans_le (hs i)) b.1,
    Finset.mem_univ _⟩

/-- At the uniform field, the block Hessian pairs the two axial responses with the fine-site Hessians. -/
theorem blockHessian_eq_sum_pairings (hA : SecondOrderAlongMotionFormula) (hN : FirstDerivVanishesAtUniform)
    (hSc : FlatCoordinatesScalar) (hM : motionAboveFrameStatement) {a σ : ℝ} {c : ColdChainParameters}
    (hc : c.Admissible a F.blockSide) (hodd : Odd F.blockSide) (hchainT : IsBlockTorus F.blockSide F)
    (hper0 : ∀ i, F.period F.depth i ≠ 0) (hT : ∀ b, b ∈ fineBonds F) (hσ : 0 < σ)
    (m : ℕ) (f : LocalFamily) (Y : F.Cell) (cc : Fin 2 → F.Site F.top × Fin 4)
    (X : Fin 2 → imaginaryQuaternions) (hX : AreUnitVectors X)
    (hsm : ∀ y, ContDiffThreeAlongBonds (f F y) (uniformField F F.depth))
    (hgi : ∀ y (W : F.GaugeField F.depth) (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature σ W →
      f F y (gaugeTransform γ W) = f F y W) :
    bondDeriv (cellCentredExpansion true a c.ρA m f Y 0) (uniformField F F.top) cc X =
      ∑ y ∈ blockFineSites Y, bondPairing (fun b b' =>
        bondDeriv (f F y) (uniformField F F.depth) ![b, b'] ![X 0, X 1])
        (minimizerResponse a c.ρA (cc 0) (X 0)) (minimizerResponse a c.ρA (cc 1) (X 1)) := by
  have hchart := fun d => (blocksCoverLowerLevel.mem_chordBonds_iff hodd
    (hchainT.2.extent_ge (by decide : 1 ≤ 64)) d).mpr
  obtain ⟨-, -, -, hσA, -⟩ := hc.positivity
  obtain ⟨⟨-, -, hs₀, hδ₂, hκ₂, -, -, hKk⟩, hcl⟩ := hc.classical
  have hCl := hc.estimates F c.σA (uniformField F F.top) hchainT hσA le_rfl (uniformField_small hσA)
  have hdec := (hcl F c.s₀ (uniformField F F.top) hchainT hs₀ le_rfl (uniformField_small hs₀)).2.2.1
  have hzero (b) : torusCoordinate a c.ρA b (uniformField F F.top) = 0 :=
    (hSc a F.blockSide c hodd hc F b (cc 0) (X 0) hchainT (hX 0)).1
  obtain ⟨M, -, hMall⟩ := hM 3 c.Kk fun k => (hKk k).le
  have hκ0 : 0 ≤ c.κ₂ := by linarith [(show 0 < (2 : ℝ) ^ 6 * c.δ₂ by positivity)]
  obtain ⟨α, h0, hC, -, hev', -⟩ := frameMotion_at_endpoint hMall true a c.ρA c.κ₂ m 2
    (uniformField F F.top) 0 cc X hX hper0 hκ0 hchart
    (fun x i _ => by rw [coordsAboveFrame_zero, hzero, norm_zero]; exact zero_le_one)
    (fun d hd => (hCl.coordinates d hd).1) hdec
  rw [fieldAboveFrame_uniform (F := F) true a c.ρA m hzero] at hev'
  have hu (l) (x) (i) : motionComponent α ![l] x i = minimizerResponse a c.ρA (cc l) (X l) x i • X l := by
    rw [motionComponent_first hc hchainT.2 m cc X α h0 hC hev' l x i]; unfold minimizerResponse
    rw [add_smul, ← (hSc a F.blockSide c hodd hc F (x, i) (cc l) (X l) hchainT (hX l)).2]; congr 1
    split_ifs <;> simp
  have hs (y) : ContDiffThreeAlongBonds (subtractTrivial f F y) (uniformField F F.depth) :=
    fun q c' X' => (hsm y q c' X').sub contDiffAt_const
  have hpair : (fun l : Fin 2 => (Pi.single l 1 : Fin 2 → ℝ)) = ![Pi.single 0 1, Pi.single 1 1] :=
    funext fun l => by fin_cases l <;> rfl
  have hblock := blockVariationAlongMotion smoothAlongMotion_holds (by decide : 2 ≤ 3) id f Y hper0 h0 hC hev' hs
  simp only [Function.comp_id, id_eq, hpair] at hblock; rw [hblock]
  refine Finset.sum_congr rfl fun y _ => ?_; unfold subtractTrivial
  rw [iteratedFDeriv_sub_const_eq_of_ne_zero (by decide : 2 ≠ (0 : ℕ))]
  exact hA F F.depth (fineBonds F) (f F y) (uniformField F F.depth) α
    (minimizerResponse a c.ρA (cc 0) (X 0)) (minimizerResponse a c.ρA (cc 1) (X 1)) (X 0) (X 1)
    hT (hsm y) (fun c' X' hX' => hN F F.depth _ σ c' X' hσ (hgi y) hX') h0 hC (hu 0) (hu 1)

theorem bondPairing_eq_localAxialGauge (hK : SecondDerivGradientInvariant) {G : F.GaugeField F.depth → ℝ} {σ : ℝ}
    (hT : ∀ b, b ∈ fineBonds F) (hper : ∀ i, F.period F.depth i ≠ 0) (hσ : 0 < σ)
    (hsm : ContDiffThreeAlongBonds G (uniformField F F.depth))
    (hinv : ∀ U γ, IsSmallCurvature σ U → G (gaugeTransform γ U) = G U)
    {X : Fin 2 → imaginaryQuaternions} (hX : AreUnitVectors X) (W : Fin 2 → LevelForm F F.depth) (y : F.Site F.depth) :
    let q := fun b b' => bondDeriv G (uniformField F F.depth) ![b, b'] ![X 0, X 1]
    bondPairing q (W 0) (W 1) = bondPairing q (localAxialGauge (Real.sqrt F.blockSide) y (W 0))
        (localAxialGauge (Real.sqrt F.blockSide) y (W 1)) := by
  let φ (l : Fin 2) (z : F.Site F.depth) := smoothCutoff (Real.sqrt F.blockSide) y z * axialPrimitive y (W l) z
  have hgrad := hK F F.depth (fineBonds F) G σ (X 0) (X 1) (φ 0) (φ 1) (W 0) (W 1) hT hper hσ hsm hinv (hX 0) (hX 1)
  simpa only [bondPairing, φ, localAxialGauge, addGradient, mul_neg, neg_sub_neg] using hgrad.symm

end FlatTopExpansionHessian
open FlatTopExpansionHessian in
theorem expansionSecondDerivFlat_holds (hBil : FlatResponseSumBounds)
    (hFc : AxialResponseOfMinimizers) (hSc : FlatCoordinatesScalar)
    (hA : SecondOrderAlongMotionFormula) (hN : FirstDerivVanishesAtUniform) (hK : SecondDerivGradientInvariant)
    (hM : motionAboveFrameStatement) :
    ExpansionSecondDerivFlat := fun a ha => by
  obtain ⟨del, CS, CE, D, L₁, hsum⟩ := hBil a ha
  obtain ⟨L₂, hpot⟩ := secondOrderAxialBound_holds; refine ⟨max L₁ L₂, fun L hodd hL c hc => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_le_iff.mp hL
  refine ⟨0, fun Ct _ => ⟨16 * del, mul_pos (by norm_num) hsum.rate_pos, fun κ hκ hκ0 => ⟨1, one_pos, fun η₃ _ _ _ =>
    ⟨0, fun nss _ => ⟨1, one_pos, fun σ hσ _ p _ => ⟨0, fun Cs _ E hE1 => ⟨64 + 2 * L + 3, fun n₀ hn₀ =>
      ⟨0, fun CE _ => ⟨0, fun y₁ _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  intro t m f F hrow hF Y cc X hX; let δ := κ / 2 ^ 10
  have hδ : 0 < κ / 2 ^ 10 := div_pos hκ (by norm_num)
  have hδd : κ / 2 ^ 10 ≤ del / 64 := by norm_num; linarith only [hκ0]
  have hE : 0 ≤ E := zero_le_one.trans hE1
  change IsRegularFamily L t n₀ σ δ E (E / η₃) f at hrow
  change IsCubicTopTorus L t n₀ F at hF
  obtain ⟨hFL, hFt, n, hside, hn⟩ := id hF; subst hFL; subst hFt
  have hcub : IsLargeCubicTorus F := ⟨n, by omega, hside⟩
  have hchainT : IsBlockTorus F.blockSide F := ⟨rfl, hcub⟩
  have hlow : IsCubicTorusAbove F.blockSide F.depth n₀ F :=
    ⟨rfl, rfl, n, hside, hn.trans (Nat.le_mul_of_pos_right n hodd.pos)⟩
  have hper (i) : 2 * F.blockSide ^ 2 + 2 < F.period F.depth i := by
    rw [period_depth, hside i]; nlinarith only [Nat.mul_le_mul_right F.blockSide (hn₀.trans hn), hodd.pos]
  have hper0 : ∀ i, F.period F.depth i ≠ 0 := fun i => by have := hper i; omega
  have hside2 : ∀ i, 2 ≤ F.extent i := fun i => by rw [hside i]; omega
  have hT := fineBonds_cover (F := F) hodd hside2
  have hformula := blockHessian_eq_sum_pairings hA hN hSc hM hc hodd hchainT hper0 hT hσ m f Y cc X hX
    (fun y => hrow.smooth F hlow y _ (uniformField_small hσ)) (hrow.gauge_invariant F hlow)
  rw [hformula]
  choose B hBf hBt using fun l => hFc a ha F.blockSide hodd c hc F (cc l) (X l) rfl hcub (hX l)
  set q : F.Site F.depth → F.Site F.depth × Fin 4 → F.Site F.depth × Fin 4 → ℝ :=
    fun y b b' => bondDeriv (f F y) (uniformField F F.depth) ![b, b'] ![X 0, X 1] with hq
  rw [FlatResponseSums.blockSide_rpow_neg_quarter]
  exact FlatResponseSums.bilinear_sum_le hsum F δ E Y cc B (fun l => minimizerResponse a c.ρA (cc l) (X l)) q
    hodd hL₁ hcub hδ hδd hE hBf hBt
    (fun y => bondPairing_eq_localAxialGauge hK hT hper0 hσ
      (hrow.smooth F hlow y _ (uniformField_small hσ)) (hrow.gauge_invariant F hlow y)
      hX (fun l => minimizerResponse a c.ρA (cc l) (X l)) y)
    (by
      intro y b b'
      have h := hrow.decay F hlow y _ 2 ![b, b'] ![X 0, X 1] (uniformField_small hσ) (by norm_num)
        (by norm_num) (by intro l; fin_cases l; exacts [hX 0, hX 1])
      rwa [if_neg (by norm_num)] at h)
    (fun y => hpot F.blockSide F.depth n₀ σ δ E (E / η₃) f F (X 0) (X 1) y hL₂ hodd hσ hδ.le hE hrow
      hlow hper (hX 0) (hX 1))
end YangMills.Construction.ColdStepAtMirrorFrames
