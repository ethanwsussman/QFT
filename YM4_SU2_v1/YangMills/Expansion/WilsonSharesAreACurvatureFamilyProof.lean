import YangMills.Expansion.Contours.SecondOrderOnMultiplesOfASideProof
import YangMills.Expansion.Bounds.LeastChartEnergyIsSmoothProof
import YangMills.Response.Observables.EnergyOfAPlaquetteAlongMoves
namespace YangMills.Construction.LatticeSums
open TorusFields ExponentialSums
theorem one_add_pow_mul_exp_le {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ k * Real.exp (-θ * x) ≤ (2 * (k + 1) / θ + 1) ^ k * Real.exp (-(θ / 2) * x) := by
  let A := 2 * ((k : ℝ) + 1) / θ
  have hA : 0 < A := by positivity
  have hlin : 1 + x ≤ (A + 1) * Real.exp (x / A) := by
    rw [add_mul, one_mul, add_comm (A * _)]
    refine add_le_add (Real.one_le_exp (by positivity)) ((div_le_iff₀' hA).mp ?_)
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpow := pow_le_pow_left₀ (by positivity) hlin k
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hk : (k : ℝ) * (x / A) ≤ θ / 2 * x := by
    rw [← mul_div_assoc, div_le_iff₀ hA]; dsimp [A]
    field_simp; nlinarith
  linarith
variable {n : ℕ} [NeZero n]
theorem sum_torusBonds_pow_mul_exp_le {θ : ℝ} (hθ : 0 < θ) (k : ℕ) (z : TorusSite n) :
    ∑ b : TorusBond n, (1 + (supDist b.1 z : ℝ)) ^ k * Real.exp (-θ * supDist b.1 z) ≤
      (2 * (k + 1) / θ + 1) ^ k * (4 * expLatticeSum (θ / 2)) := by
  have hexp := sum_bonds_exp_le (show 0 < θ / 2 by positivity) z (Finset.univ : Finset (TorusBond n))
  calc _ ≤ ∑ b : TorusBond n, (2 * (k + 1) / θ + 1) ^ k * Real.exp (-(θ / 2) * supDist b.1 z) :=
        Finset.sum_le_sum fun b _ => one_add_pow_mul_exp_le hθ k (Nat.cast_nonneg _)
    _ = _ * ∑ b : TorusBond n, Real.exp (-(θ / 2) * supDist b.1 z) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
end YangMills.Construction.LatticeSums
namespace YangMills.Construction.ShareFamilies
open TorusLumps
def WilsonSharesFormCurvatureFamily : Prop :=
  ∀ ℓ : StepParameters, ℓ.Admissible → ∃ C : ℝ, 0 ≤ C ∧ IsCurvatureFamily ℓ C (levelShareFamily ℓ.coupling ℓ.side 0)
end YangMills.Construction.ShareFamilies
noncomputable section
open Filter
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields
variable {n : ℕ}
open TorusLumps WeightedResponses StepCosts
-- Corners
abbrev CornerChoice := PlaquetteVertices.VertexSlot
abbrev cornerChoices := PlaquetteVertices.vertexSlots
abbrev baseOffset := PlaquetteVertices.slotOffset
theorem card_cornerChoices : cornerChoices.card = 24 := PlaquetteVertices.card_vertexSlots
def plaquetteAt (y : TorusSite n) (i : CornerChoice) : TorusPlaquette n := PlaquetteVertices.plaquetteAtVertex y i
set_option maxRecDepth 100000 in
private theorem cornerOffset_box {i : CornerChoice} (hi : i ∈ cornerChoices)
    {d : Fin 4 → ℤ} (hd : d ∈ plaquetteOffsets i.1 i.2.1) : OffsetInBox 1 (baseOffset i + d) := by
  intro j
  have hoff : ∀ i ∈ cornerChoices, ∀ j : Fin 4, -1 ≤ baseOffset i j ∧ baseOffset i j ≤ 0 ∧
      (Pi.single i.1 1 : Fin 4 → ℤ) j + (Pi.single i.2.1 1 : Fin 4 → ℤ) j ≤ 1 := by decide
  have hstep (k : Fin 4) : 0 ≤ (Pi.single k 1 : Fin 4 → ℤ) j := by
    by_cases h : j = k <;> simp [h]
  have := hoff i hi j
  have h₁ := hstep i.1; have h₂ := hstep i.2.1
  simp only [plaquetteOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp only [Pi.add_apply, Pi.zero_apply, abs_le] <;> omega

theorem supDist_edge_le_one [NeZero n] (y : TorusSite n) {i : CornerChoice} (hi : i ∈ cornerChoices)
    (j : Fin 4) : supDist y (plaquetteEdges (plaquetteAt y i).1 i.1 i.2.1 j).1 ≤ 1 := by
  have h : (plaquetteEdges (plaquetteAt y i).1 i.1 i.2.1 j).1 ∈ plaquetteVertices (plaquetteAt y i).1 i.1 i.2.1 := by
    fin_cases j <;> simp [plaquetteEdges, plaquetteVertices]
  obtain ⟨d, hd, he⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp h; rw [he]
  change supDist y (y + siteOfInt (baseOffset i) + siteOfInt d) ≤ 1
  rw [← add_siteOfInt_add]; exact TorusFields.supDist_add_le_of_offsetInBox _ (cornerOffset_box hi hd)
theorem plaquetteEnergyOf_eq_of_fieldsAgree [NeZero n] {n' : ℕ} [NeZero n'] {W : TorusField n} {W' : TorusField n'}
    {y : TorusSite n} {y' : TorusSite n'} {m : ℕ} (hm : 1 ≤ m) (hA : FieldsAgreeNear W W' y y' m) {i : CornerChoice}
    (hi : i ∈ cornerChoices) : plaquetteEnergyOf W (plaquetteAt y i) = plaquetteEnergyOf W' (plaquetteAt y' i) := by
  change plaquetteEnergy W (y + siteOfInt (baseOffset i)) i.1 i.2.1 =
    plaquetteEnergy W' (y' + siteOfInt (baseOffset i)) i.1 i.2.1
  unfold plaquetteEnergy
  rw [HoledShares.holonomy_eq_of_fieldsAgreeNear hA _ _ _ (fun d hd j =>
    (cornerOffset_box hi hd j).trans (by exact_mod_cast hm))]

theorem _root_.YangMills.SharedProofs.weight_mono {ℓ : StepParameters} (hfit : ℓ.Admissible) {m m' : ℕ} (h : m ≤ m') : ℓ.weight m ≤ ℓ.weight m' := by
  have hr : 0 < ℓ.weightRate := div_pos hfit.rt_pos (by norm_num)
  have hn := hfit.n₁_pos; have hmr : (m : ℝ) ≤ m' := by exact_mod_cast h
  unfold StepParameters.weight
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmr hr.le)) (Real.exp_pos _).le (by positivity)
  exact max_le_max le_rfl (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hmr hn.le) _)

-- Constant shares and response remainders differ only in their corner coefficients.
attribute [local irreducible] StepParameters.weight in
theorem abs_mixedDeriv_corners_le {M B : ℝ} (hM : 0 ≤ M) (hE : PlaquetteEnergyBound M)
    {ℓ : StepParameters} (hfit : ℓ.Admissible) [NeZero n] (y : TorusSite n)
    (w : CornerChoice → ℝ) (hB : 0 ≤ B) (hw : ∀ i ∈ cornerChoices, |w i| ≤ B / 4)
    (W : TorusField n) {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions)
    (hk : k ≤ 3) (hX : BlockAverages.AreUnitVectors X) {d : ℕ} (hd : d ≤ supportDiam y c) :
    |mixedDeriv (fun V => ∑ i ∈ cornerChoices, w i * plaquetteEnergyOf V (plaquetteAt y i)) W c X| ≤
      6 * M * ℓ.weight 2 * B / ℓ.weight d := by
  have hpos := WilsonExpansion.weight_pos ℓ
  rw [mixedDeriv_sum cornerChoices w (fun i V => plaquetteEnergyOf V (plaquetteAt y i)) W c X
    (fun i _ => (hE n k W (plaquetteAt y i).1 i.1 i.2.1 c X).1)]
  by_cases hfar : ∃ l, 1 < supDist y (c l).1
  · obtain ⟨l, hl⟩ := hfar; have h2 := hpos 2
    refine le_trans (le_of_eq ?_) (div_nonneg (by positivity) (hpos d).le)
    refine abs_eq_zero.mpr (Finset.sum_eq_zero fun i hi => ?_)
    refine mul_eq_zero.mpr (Or.inr ((hE n k W (plaquetteAt y i).1 i.1 i.2.1 c X).2.2 l (@fun j he => ?_)))
    apply hl.not_ge; rw [← he]; exact supDist_edge_le_one y hi j
  push Not at hfar; have hle := SharedProofs.weight_mono hfit (hd.trans (supportDiam_le_two_mul y c hfar))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ cornerChoices, B / 4 * M := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul (hw i hi) ((hE n k W (plaquetteAt y i).1 i.1 i.2.1 c X).2.1 hk hX) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, card_cornerChoices, nsmul_eq_mul, le_div_iff₀ (hpos d)]
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 6 * M by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hmul hB)
      push_cast; exact le_of_eq (by ring)

theorem abs_mixedDeriv_corners_sub_le {M B : ℝ} (hM : 0 ≤ M) (hE : PlaquetteEnergyBound M)
    {ℓ : StepParameters} (hfit : ℓ.Admissible) [NeZero n] {n' : ℕ} [NeZero n']
    (y : TorusSite n) (y' : TorusSite n') (w : CornerChoice → ℝ) (hB : 0 ≤ B)
    (hw : ∀ i ∈ cornerChoices, |w i| ≤ B / 4) (W : TorusField n) (W' : TorusField n')
    {k m : ℕ} (c : Fin k → TorusBond n) (c' : Fin k → TorusBond n') (X : Fin k → BlockAverages.imaginaryQuaternions)
    (hk : k ≤ 3) (hX : BlockAverages.AreUnitVectors X)
    (hag : 1 ≤ m → ∀ σ, FieldsAgreeNear (perturb c X σ W) (perturb c' X σ W') y y' m) :
    |mixedDeriv (fun V => ∑ i ∈ cornerChoices, w i * plaquetteEnergyOf V (plaquetteAt y i)) W c X -
      mixedDeriv (fun V => ∑ i ∈ cornerChoices, w i * plaquetteEnergyOf V (plaquetteAt y' i)) W' c' X| ≤
      2 * (6 * M * ℓ.weight 2) * B / ℓ.weight m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mul_assoc (2 : ℝ), mul_div_assoc, two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_mixedDeriv_corners_le hM hE hfit y w hB hw W c X hk hX (Nat.zero_le _))
      (abs_mixedDeriv_corners_le hM hE hfit y' w hB hw W' c' X hk hX (Nat.zero_le _)))
  have he : (fun σ => ∑ i ∈ cornerChoices, w i * plaquetteEnergyOf (perturb c X σ W) (plaquetteAt y i)) =
      fun σ => ∑ i ∈ cornerChoices, w i * plaquetteEnergyOf (perturb c' X σ W') (plaquetteAt y' i) :=
    funext fun σ => Finset.sum_congr rfl fun i hi => by rw [plaquetteEnergyOf_eq_of_fieldsAgree hm (hag hm σ) hi]
  unfold mixedDeriv; rw [he, sub_self, abs_zero]
  unfold StepParameters.weight; positivity
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ShareFamilies
open TorusFields hiding supDist_add_siteOfInt_le
open TorusLumps hiding quaternionI
open BlockAverages hiding unitStep
open WeightedResponses FlatHessian StepCosts
namespace WilsonShares
open PlaquetteVertices
variable {n : ℕ} [NeZero n]

private theorem family_eq_sum (a : ℝ) (L : ℕ) (y : TorusSite n) (W : TorusField n) : levelShareFamily a L 0 n y W =
    ∑ q ∈ vertexSlots, (1 / 4) * plaquetteEnergy W (y + siteOfInt (slotOffset q)) q.1 q.2.1 := by
  simp only [levelShareFamily, dif_neg (NeZero.ne n)]
  refine Eq.trans ?_ (sum_vertexMultiplicity_mul y (fun p => (1 / 4) * plaquetteEnergy W p.1 p.2.1 p.2.2))
  change ∑ p ∈ plaquettesIn Finset.univ, vertexMultiplicity y p / 4 * plaquetteEnergy W p.1 p.2.1 p.2.2 = _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem _root_.YangMills.SharedProofs.mixedDeriv_zero_order (G : TorusField n → ℝ) (W : TorusField n) (c : Fin 0 → TorusBond n) (X : Fin 0 → imaginaryQuaternions) : mixedDeriv G W c X = G W := by
  rw [mixedDeriv, iteratedFDeriv_zero_apply, TorusFields.perturb_zero]
private theorem centered_family (a : ℝ) (L : ℕ) (y : TorusSite n) : centered (levelShareFamily a L 0) n y = levelShareFamily a L 0 n y := by
  funext W; simp [centered, family_eq_sum a L y (trivialField n), plaquetteEnergy, holonomy_trivialField]
attribute [local irreducible] StepParameters.weight in
private theorem isCurvatureFamily_of_admissible (hE : PlaquetteEnergySmoothBound) {ℓ : StepParameters} (hfit : ℓ.Admissible) :
    ∃ C : ℝ, 0 ≤ C ∧ IsCurvatureFamily ℓ C (levelShareFamily ℓ.coupling ℓ.side 0) := by
  obtain ⟨M, hM0, hh⟩ := hE
  have hw := WilsonExpansion.weight_pos ℓ; have h2 := hw 2
  have bound {n : ℕ} [NeZero n] (y : TorusSite n) (W : TorusField n) {k : ℕ}
      (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3) (hX : AreUnitVectors X)
      {d : ℕ} (hd : d ≤ supportDiam y c) :
      |mixedDeriv (levelShareFamily ℓ.coupling ℓ.side 0 n y) W c X| ≤ 6 * M * ℓ.weight 2 / ℓ.weight d := by
    rw [funext (family_eq_sum ℓ.coupling ℓ.side y)]
    have h := ResponseInTheExpansion.abs_mixedDeriv_corners_le hM0 hh hfit y (fun _ => 1 / 4)
      zero_le_one (fun _ _ => by norm_num) W c X hk hX hd
    rwa [mul_one] at h
  refine ⟨2 * (6 * M * ℓ.weight 2), by positivity, ?_⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ y W _ k c X; simp only [family_eq_sum]
    exact ContDiffAt.sum fun q _ => contDiffAt_const.mul
      (((hh n k W (y + siteOfInt (slotOffset q)) q.1 q.2.1 c X).1.of_le le_top).contDiffAt)
  · intro n _ _ y g W _
    simp only [family_eq_sum, _root_.YangMills.Construction.TorusFields.plaquetteEnergy_gaugeTransform]
  · intro n _ _ y u W _; simp only [family_eq_sum, plaquetteEnergy_translate]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2; abel
  · intro n _ _ y W _ k c X _ hk hX
    exact (bound y W c X hk hX le_rfl).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ 6 * M * ℓ.weight 2 by positivity]) (hw _).le)
  · intro n n' _ _ _ _ y y' W W' m h1 h2 _ _ hag k b X hk hb hX; rw [centered_family, centered_family]
    rw [funext (family_eq_sum ℓ.coupling ℓ.side y), funext (family_eq_sum ℓ.coupling ℓ.side y')]
    have h := ResponseInTheExpansion.abs_mixedDeriv_corners_sub_le hM0 hh hfit y y'
      (fun _ => 1 / 4) zero_le_one (fun _ _ => by norm_num) W W' (m := m)
      (fun l => bondFrom y (b l)) (fun l => bondFrom y' (b l)) X (by omega) hX
      (fun _ σ => ClusterExpansionOfAStep.BlockDensities.fieldsAgreeNear_perturb b X σ W W' y y' m h1 h2 hb hag)
    rwa [mul_one] at h
end WilsonShares
theorem wilsonSharesFormCurvatureFamily_holds (hE : PlaquetteEnergySmoothBound) :
    WilsonSharesFormCurvatureFamily := fun _ hℓ => WilsonShares.isCurvatureFamily_of_admissible hE hℓ
end YangMills.Construction.ShareFamilies
end
