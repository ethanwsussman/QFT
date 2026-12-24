import YangMills.Moments.Observables.GradientsUnderTheMaxwellFormProof
import YangMills.Moments.Correlations.ChainObeysTheFirstLevelProof
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open WeightedResponses TorusFields TorusPaths RenormalizationStepParameters ResponseInTheExpansion
namespace GaussianChainCoordinates
open ChainMinimum (ScaleFlowBounds kineticForm_top_le levelEnergy_succ kineticForm_eq)

theorem canonical_bottom {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 ≤ a) (s n : ℕ) [NeZero n]
    {μ : Measure (LevelChain L s n)} (hμ : IsCanonicalGaussian (levelEnergy a s n) μ) :
    IsCanonicalGaussian (levelEnergy (L := L) a 0 (fineSide L s n)) (μ.map (chainBottom s n)) := by
  induction s generalizing n with
  | zero =>
    change IsCanonicalGaussian (levelEnergy (L := L) a 0 n) (μ.map id)
    rw [Measure.map_id]; exact hμ
  | succ s ih =>
    have h := ih (n * L) (LevelChainFirstOrder.canonicalGaussian_lower ha hμ)
    erw [Measure.map_map (measurable_chainBottom (L := L) s (n * L)) (measurable_chainLower (L := L) s n)] at h
    exact h
private theorem kineticForm_level_le {L : ℕ} [NeZero L] {a cK : ℝ} {n₀ : ℕ}
    (F : ScaleFlowBounds a cK L n₀) (u : ℕ) : ∀ (d n : ℕ) [NeZero n], n₀ ≤ n → ∀ X : LevelChain L (u + d) n,
    kineticForm a L u (chainTop u _ (chainDescend u d n X)) ≤ levelEnergy a (u + d) n X := fun d => by
  induction d with
  | zero => exact fun n _ hn X => kineticForm_top_le F u n hn X
  | succ d ih =>
    exact @fun n _ hn X => (ih (n * L) (F.le_mul_side hn) (chainLower X)).trans (le_add_of_nonneg_right
      (mul_nonneg F.a_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
-- Assembly
variable {L : ℕ} [NeZero L] {a cK : ℝ} {n₀ : ℕ}
private theorem curlNorm_sq_le (F : ScaleFlowBounds a cK L n₀) (u : ℕ) {m : ℕ} [NeZero m] (hm : n₀ ≤ m) (Y : ColourForm m)
    (p : OrientedPlaquette m) : curlNorm Y p.1 ^ 2 ≤ (2 * cK)⁻¹ * kineticForm a L u Y := by
  classical
  have hc := mul_pos (by norm_num : (0 : ℝ) < 2) F.cK_pos
  rw [curlNorm_sq, kineticForm_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun e _ => ?_
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; refine le_trans ?_ (F.coercive u m hm (Y e))
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun q => curl (Y e) q ^ 2) (fun _ _ => sq_nonneg _)
    (show p.1 ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)) by simpa [plaquettesIn] using p.2)) hc.le
theorem coordinates_of_hyps (F : ScaleFlowBounds a cK L n₀) (u d n : ℕ) [NeZero n] (hn : n₀ ≤ n) :
    ∀ (X : LevelChain L (u + d) n) (p : OrientedPlaquette (fineSide L d n)),
      curlNorm (chainTop u _ (chainDescend u d n X)) p.1 ^ 2 ≤ (2 * cK)⁻¹ * levelEnergy a (u + d) n X := fun X p =>
  (curlNorm_sq_le F u (le_fineSide_of_pos F.L_pos hn d) _ p).trans
    (mul_le_mul_of_nonneg_left (kineticForm_level_le F u d n hn X)
      (inv_nonneg.mpr (mul_nonneg (by norm_num) F.cK_pos.le)))
end GaussianChainCoordinates
theorem gaussianChainCoordinates : gaussianChainCoordinatesStatement := by
  unfold gaussianChainCoordinatesStatement
  refine forAllParameters_iff.mpr (eventually_momentConditions.mono fun Λ hΛ => ?_)
  exact scaleFlowBounds hΛ.table ((by decide : 64 ≤ 4096).trans hΛ.table.n₀_ge)

namespace ClosedFormAnnihilation
private theorem closed_lift {L n : ℕ} [NeZero n] [NeZero L] (hL : Odd L) (B : TorusBond n → ℝ) (hB : ∀ p,
    curl B p = 0) : ∃ W : TorusBond (n * L) → ℝ, (∀ p, curl W p = 0) ∧ ∀ c, contourAverage L W c = B c := by
  obtain ⟨φ, v, h⟩ := PathForms.exists_potential_add_constant B hB
  let f := fun x : TorusSite (n * L) => φ (TorusLumps.parentBlock L x)
  let w := fun i => v i / L
  let W := MomentLaw.latticeGradient f + constantOneForm w; refine ⟨W, fun p => ?_, fun c => ?_⟩
  · dsimp only [W]
    rw [curl_add, show curl (MomentLaw.latticeGradient f) p = 0 from ResponseInTheExpansion.curl_latticeGradient f p, zero_add]
    simp only [curl, constantOneForm]; ring
  change contourAverage L (MomentLaw.latticeGradient f + constantOneForm w) c = B c
  rw [TreeGaugeConstruction.contourAverage_affine hL f w c, h]
  simp only [f, w, TorusBlocks.parentBlock_blockCentreSite hL, MomentLaw.latticeGradient, constantOneForm, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne L)]

/-- A closed lift has zero energy. Coercivity forces the minimizing response to have
zero curl and to reproduce the original form under contour averaging. -/
theorem response_of_closed {T : ParameterAssignment} (hD : T.Admissible) (u n : ℕ) [NeZero n] (hn : 64 ≤ n)
    (B : TorusBond n → ℝ) (hB : ∀ p, curl B p = 0) : (∀ p, curl (responseMap T.coupling T.ρA T.side u B) p = 0) ∧
    ∀ c, contourAverage T.side (responseMap T.coupling T.ρA T.side u B) c = B c := by
  have F := scaleFlowBounds hD (le_refl 64)
  have zero : ∀ (t m : ℕ) [NeZero m], 64 ≤ m → ∀ A : TorusBond m → ℝ, (∀ p, curl A p = 0) →
      maxwellForm T.coupling T.side t A A ≤ 0 := fun t => by
    induction t with
    | zero => intro m _ _ A hA; simp [F.form_zero, hA]
    | succ t ih =>
      intro m _ hm A hA; obtain ⟨W, hW, hw⟩ := closed_lift hD.L_odd A hA
      exact (F.le_step t m hm W A).trans (by simpa [hw] using ih _ (F.le_mul_side hm) W hW)
  have h := zero (u + 1) n hn B hB
  obtain ⟨P, hf, hc⟩ := admissibleMaxwellStep T hD u n hn; rw [(P.quadraticMinimum hf hc B).2] at h
  have hco := F.coercive u _ (F.le_mul_side hn) (responseMap T.coupling T.ρA T.side u B)
  have hc := F.cK_pos; have ha := F.a_pos
  have hz := le_antisymm (le_trans (add_le_add hco le_rfl) h) (by positivity)
  rw [add_eq_zero_iff_of_nonneg] at hz
  · have hcurl := (mul_eq_zero.mp hz.1).resolve_left (by positivity)
    have hfit := (mul_eq_zero.mp hz.2).resolve_left F.a_pos.ne'
    constructor
    · exact LevelChainFirstOrder.curl_eq_zero_of_ordered fun p hp =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hcurl p hp)
    · exact fun c => sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hfit c (Finset.mem_univ c)))
  · positivity
  · positivity
end ClosedFormAnnihilation
end YangMills.Construction.MomentLaw
