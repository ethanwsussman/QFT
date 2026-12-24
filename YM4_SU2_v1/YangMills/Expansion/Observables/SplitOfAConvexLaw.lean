import YangMills.Response.Observables.ResponseOfAStep
import YangMills.Expansion.Bounds.MeanAlongAFieldInALawProof
import YangMills.Expansion.Bounds.LawOfACutIsAProbabilityProof
import YangMills.Polymers.Contours.MeanOfTheGainProof
namespace YangMills.Construction.ConvexDecoupling
open ColdStepAtMirrorFrames
def ProductMeanNearMeanProduct : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [DecidableEq α] (ρ m κ A c C₁ : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ A * m) → 2 * m ≤ c →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ b η ≤ C₁) →
    ∀ (I : Finset α) (Λ X : α → Finset ι) (F : α → BondField ι → ℝ) (P : α → ℝ) (B : ι → ℝ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Λ i) (Λ j)) → (∀ i ∈ I, X i ⊆ Λ i) → (∀ i ∈ I, Measurable (F i)) →
      (∀ i ∈ I, ∀ η η' : BondField ι, (∀ b ∈ X i, η b = η' b) → F i η = F i η') →
      (∀ i ∈ I, ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |F i η| ≤ P i) →
      (∀ i ∈ I, ∀ b ∈ Λ i, ρ * ∑ b' ∈ Finset.univ \ Λ i, K b b' ≤ B b) → (∀ b, (∀ i ∈ I, b ∉ Λ i) → C₁ + c * ρ ≤ B b) →
      ∀ (G : α → BondField ι → ℝ) (E : ℝ), (∀ i ∈ I, Measurable (G i)) →
      (∀ i ∈ I, ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |G i η| ≤ P i) →
      (∀ i ∈ I, ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |G i η - F i η| ≤ E * P i) →
      |ballExpectation (cutoffFactor ρ p) Ψ (fun η => ∏ i ∈ I, G i η) -
          ∏ i ∈ I, ballExpectation (cutoffFactor ρ p) Ψ (G i)| ≤
        (2 * I.card * E + 8 * ρ * (1 + A) * (1 + I.card) *
          (∑ b ∈ I.biUnion X, ∑ b', B b' * Real.exp (-(κ * d b b')))) * ∏ i ∈ I, P i
end YangMills.Construction.ConvexDecoupling

namespace YangMills.Construction.WeightedResponses
open MeasureTheory ColdStepAtMirrorFrames
noncomputable def cutoffRadialDeriv (p : ℝ → ℝ) (e v : BondVector) : ℝ := deriv p ‖e‖ * (inner ℝ e v / ‖e‖)
def cutoffIntegrationByPartsStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (p : ℝ → ℝ) (Ψ g : BondField ι → ℝ) (u : BondField ι), 0 < ρ → IsCutoff ρ p →
    ContDiff ℝ 1 Ψ → ContDiff ℝ 1 g → ∫ η, fderiv ℝ g η u * ballDensity (cutoffFactor ρ p) Ψ η =
    ∫ η, g η * (fderiv ℝ Ψ η u + ∑ b, cutoffRadialDeriv p (η b) (u b)) * ballDensity (cutoffFactor ρ p) Ψ η

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open BondIntegration in
theorem cutoffIntegrationByParts (hcut : CutoffFactorIsRadialCutoff) : cutoffIntegrationByPartsStatement := by
  intro ι _ _ ρ p Ψ g u hρ hp hΨ hg
  have parts (b : ι) := integrationByPartsAlongField hcut ι ρ p Ψ g b (fun _ => u b)
    hρ hp hΨ (fun _ _ => hg.contDiffAt) (fun _ _ => contDiffAt_const)
  have deriv (b : ι) : Integrable (fun η =>
      fieldDerivative b (fun _ => u b) g η * ballDensity (cutoffFactor ρ p) Ψ η) :=
    Continuous.integrable_of_hasCompactSupport (((hg.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := bondVariation b (u b)))).mul (AlongField.contDiff_ballDensity hcut hρ hp hΨ).continuous)
      (hasCompactSupport_ballDensity_of_zero (Ψ := Ψ) hρ.le
        (fun _ ht => by simp [cutoffFactor, not_lt_of_ge ht])).mul_left
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => (parts b).2
  rw [← integral_finsetSum _ (fun b _ => deriv b), ← integral_finsetSum _ (fun b _ => (parts b).1)] at h
  have hs (b : ι) (η : BondField ι) : fieldScore p Ψ b (fun _ => u b) η =
      bondPartialDeriv Ψ b η (u b) + cutoffRadialDeriv p (η b) (u b) := by
    simp [fieldScore, bondDivergence, radialCutoffSlope, cutoffRadialDeriv, div_eq_mul_inv]; ring
  have hu : ∑ b, bondVariation b (u b) = u := Finset.univ_sum_single u
  simpa only [fieldDerivative, hs, bondPartialDeriv, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← map_sum, hu] using h

open StepSettings TorusFields TorusLumps RenormalizationStepParameters StepGas in
theorem isLiveState_chartField {R : StepSetup} {n : ℕ} [NeZero n] (hrow : R.HasExpansions) (hfit : R.params.Admissible)
    (hn : R.params.n₀ ≤ n) {s : ChartSetting R n} (hs : s.IsAdmissible) {η : FreeCoords s.free}
    (hη : s.InBalls η) : IsLiveState R.params R.coupling R.labelWeight (s.field η) s.support s.labelling := by
  have hh := hs.isHull η hη
  have hside := IsBlockTorusSide.of_coarse_floor (p := R.params) hn
  have hD := hrow.1.positive _ (hn.trans (Nat.le_mul_of_pos_right _ (NeZero.pos R.params.side))) _
    (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _)
  refine ⟨hh, ?_⟩; rw [hrow.2.form (n * R.params.side) hside _ _ _ hh]
  suffices hΦ : 0 < ∏ X ∈ chainComponents (clusterRange R.coupling) s.support,
      R.clusterFactor (n * R.params.side) (s.field η) s.support s.labelling X by positivity
  refine Finset.prod_pos fun X hX => ?_
  exact lt_of_le_of_ne (hrow.2.factor_nonneg (n * R.params.side) hside _ _ _ X) (Ne.symm (hs.factor_ne_zero η hη X hX))
end YangMills.Construction.WeightedResponses
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses StepSettings TorusFields TorusLumps StepGas RenormalizationStepParameters BlockOffsets TorusBalls
  ColdStepAtMirrorFrames ClusterExpansionOfAStep ClusterExpansionOfAStep.BallLaws SettingShifts BlockAverages LumpContours
  ConvexDecoupling Interpolation
theorem restrictCLM_congr {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) {η η' : BondField ι} (h : ∀ b ∈ S, η b = η' b) :
    restrictCLM S η = restrictCLM S η' := funext fun b => by
  rw [restrictCLM_apply, restrictCLM_apply]; unfold restrictToSet
  exact ite_congr rfl (h b) (fun _ => rfl)
namespace FarWeightVariables
set_option linter.unusedSectionVars false
open scoped Classical
section Setting
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def bondsNear (s : ChartSetting R n) (k : ℕ) (S : Finset (TorusSite n)) : Finset s.free :=
  Finset.univ.filter fun b => ∃ Y ∈ S, _root_.YangMills.Construction.TorusFields.supDist (bondBlock (R := R) b.1) Y ≤ k
theorem mem_bondsNear {s : ChartSetting R n} {k : ℕ} {S : Finset (TorusSite n)} {b : s.free} :
    b ∈ bondsNear s k S ↔ ∃ Y ∈ S, _root_.YangMills.Construction.TorusFields.supDist (bondBlock (R := R) b.1) Y ≤ k := by
  simp [bondsNear]
theorem coordsAgreeNear_restrictToSet (hodd : Odd R.params.side) (s : ChartSetting R n) {k : ℕ}
    {S : Finset (TorusSite n)} {Y : TorusSite n} (hY : Y ∈ S) (η : FreeCoords s.free) :
    CoordsAgreeNear s s Y Y k η (restrictToSet (bondsNear s k S) η) := by
  refine CoordsAgreeNear.of_free (fun _ _ => Iff.rfl) ?_; rintro ⟨h, o, i⟩ hq hf _
  have hm : (⟨_, hf⟩ : s.free) ∈ bondsNear s k S := mem_bondsNear.mpr ⟨Y, hY, by
    have e : bondBlock (R := R) (nearBond R.params.side Y (h, o, i)) = Y + siteOfInt h :=
      parentBlock_fineSite hodd Y h o hq.2
    rw [e, _root_.YangMills.Construction.TorusFields.supDist_comm]
    exact _root_.YangMills.Construction.TorusFields.supDist_add_siteOfInt_le Y h k fun l =>
      Int.ofNat_le.mp (by simpa only [Int.abs_eq_natAbs] using hq.1 l)⟩
  simp [restrictToSet, hm]
alias inBalls_of_norm_lt := _root_.YangMills.Construction.ClusterExpansionOfAStep.LocalMeans.inBalls_of_norm_lt
theorem card_bondsNear_le (s : ChartSetting R n) (k : ℕ) (S : Finset (TorusSite n)) :
    ((bondsNear s k S).card : ℝ) ≤ (S.card : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 4 * (4 * (R.params.side : ℝ) ^ 4) := by
  let e : s.free ↪ TorusBond (n * R.params.side) := ⟨Subtype.val, Subtype.val_injective⟩
  have hT : ∀ b ∈ (bondsNear s k S).map e, parentBlock R.params.side b.1 ∈ thickening k S := fun b hb => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hb; exact (mem_thickening _ _ _).2 (mem_bondsNear.mp hz)
  have h := BlockPlaces.card_bonds_inBlocks_le _ hT; rw [Finset.card_map] at h
  have h' := h.trans (Nat.mul_le_mul_right 4
    (Nat.mul_le_mul_right (R.params.side ^ 4) (TorusBalls.card_thickening_finset_le k S)))
  calc
    ((bondsNear s k S).card : ℝ) ≤
        (S.card : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 4 * (R.params.side : ℝ) ^ 4 * 4 := by exact_mod_cast h'
    _ = _ := by ring
end Setting
section Geometry
variable {R : StepSetup} {n : ℕ} [NeZero n] {ι : Type} [DecidableEq ι]
theorem disjoint_bondsNear (s : ChartSetting R n) {I : Finset ι} {Ap : ι → Finset (TorusSite n)} {k D : ℕ}
    (hkD : 2 * k < D) (hap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Y ∈ Ap i, ∀ Y' ∈ Ap j, D ≤ _root_.YangMills.Construction.TorusFields.supDist Y Y') :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bondsNear s k (Ap i)) (bondsNear s k (Ap j)) := fun i hi j hj hij => by
  refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
  obtain ⟨Y, hY, a⟩ := mem_bondsNear.mp h1
  obtain ⟨Y', hY', c⟩ := mem_bondsNear.mp h2; have h3 := hap i hi j hj hij Y hY Y' hY'
  have h4 := _root_.YangMills.Construction.TorusFields.supDist_triangle Y (bondBlock (R := R) b.1) Y'
  rw [_root_.YangMills.Construction.TorusFields.supDist_comm Y (bondBlock (R := R) b.1)] at h4; omega
theorem sum_splitGradBound_le (s : ChartSetting R n) {κ ρ Am Gx Cc Wb : ℝ}
    {Kk : s.free → s.free → ℝ} {I : Finset ι} {Ap : ι → Finset (TorusSite n)} {e : ℕ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hG : 0 ≤ Gx) (hK : ∀ b b', 0 ≤ Kk b b')
    (hrows : ∀ b, ∑ b' ∈ Finset.univ.erase b, Kk b b' * Real.exp (κ * s.bondDist b b') ≤ Am)
    (hG1 : ρ * Am ≤ Gx) (hG2 : Cc ≤ Gx)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bondsNear s (3 * e) (Ap i)) (bondsNear s (3 * e) (Ap j)))
    (hW : ∀ b : s.free, ∑ b', Real.exp (-(κ / 4 * s.bondDist b b')) ≤ Wb) (hW0 : 0 ≤ Wb) : ∃ B : s.free → ℝ,
      (∀ i ∈ I, ∀ b ∈ bondsNear s (3 * e) (Ap i), ρ * ∑ x ∈ Finset.univ \ bondsNear s (3 * e) (Ap i), Kk b x ≤ B b) ∧
      (∀ b, (∀ i ∈ I, b ∉ bondsNear s (3 * e) (Ap i)) → Cc ≤ B b) ∧
      ∑ b ∈ I.biUnion fun i => bondsNear s e (Ap i), ∑ b', B b' * Real.exp (-(κ * s.bondDist b b')) ≤
      (∑ i ∈ I, ((Ap i).card : ℝ)) * ((2 * e + 1 : ℕ) : ℝ) ^ 4 * (4 * (R.params.side : ℝ) ^ 4) *
        (Gx * Real.exp (-(3 / 4 * κ * ((2 * e + 1 : ℕ) : ℝ))) * Wb) := by
  set Lam : ι → Finset s.free := fun i => bondsNear s (3 * e) (Ap i) with hLam
  set Xs : ι → Finset s.free := fun i => bondsNear s e (Ap i) with hXs
  set g : ℝ := ((2 * e + 1 : ℕ) : ℝ) with hg
  have hd := LocalMeans.isPseudoMetricOnBonds_bondDist s
  have hoff : ∀ j ∈ I, ∀ b ∈ Xs j, ∀ b', b' ∉ Lam j → g ≤ s.bondDist b b' := by
    intro j _ b hb b' hb'; obtain ⟨Y, hY, h1⟩ := mem_bondsNear.mp hb
    have h2 : ¬ _root_.YangMills.Construction.TorusFields.supDist (bondBlock (R := R) b'.1) Y ≤ 3 * e := fun h => hb' (mem_bondsNear.mpr ⟨Y, hY, h⟩)
    have h3 := _root_.YangMills.Construction.TorusFields.supDist_triangle (bondBlock (R := R) b'.1) (bondBlock (R := R) b.1) Y
    rw [_root_.YangMills.Construction.TorusFields.supDist_comm (bondBlock (R := R) b'.1) (bondBlock (R := R) b.1)] at h3
    have hsep : 2 * e + 1 ≤ TorusFields.supDist (bondBlock (R := R) b.1) (bondBlock (R := R) b'.1) := by omega
    change ((2 * e + 1 : ℕ) : ℝ) ≤ (TorusFields.supDist (bondBlock (R := R) b.1) (bondBlock (R := R) b'.1) : ℝ)
    exact_mod_cast hsep
  -- A bond lies in at most one window. Use its actual row tail inside
  -- that window and the uniform gradient bound outside all windows.
  let B (b : s.free) :=
    if h : ∃ i ∈ I, b ∈ Lam i then ρ * ∑ x ∈ Finset.univ \ Lam h.choose, Kk b x else Gx
  have inside (i : ι) (hi : i ∈ I) (b) (hb : b ∈ Lam i) : B b = ρ * ∑ x ∈ Finset.univ \ Lam i, Kk b x := by
    have h : ∃ j ∈ I, b ∈ Lam j := ⟨i, hi, hb⟩
    have he : h.choose = i := by
      by_contra hn; exact Finset.disjoint_left.mp (hdis _ h.choose_spec.1 i hi hn) h.choose_spec.2 hb
    unfold B; rw [dif_pos h, he]
  have outside (b) (hb : ¬ ∃ i ∈ I, b ∈ Lam i) : B b = Gx := dif_neg hb
  have bound (b) : B b ≤ Gx := by
    by_cases h : ∃ i ∈ I, b ∈ Lam i
    · obtain ⟨i, hi, hb⟩ := h; rw [inside i hi b hb]
      have ht := LocalMeans.sum_off_block_le_of_weighted_row hb hκ (hK b) (hrows b)
        (r := 0) (fun x _ => LocalCalculus.pseudoMetric_nonneg hd b x)
      exact (mul_le_mul_of_nonneg_left (by simpa using ht) hρ).trans hG1
    · exact (outside b h).le
  refine ⟨B, fun i hi b hb => (inside i hi b hb).ge, fun b hb => hG2.trans_eq
    (outside b (fun ⟨i, hi, h⟩ => hb i hi h)).symm, ?_⟩
  let E₁ := Real.exp (-(3 / 4 * κ * g))
  have hone (b) (hb : b ∈ I.biUnion Xs) : ∑ b', B b' * Real.exp (-(κ * s.bondDist b b')) ≤ Gx * E₁ * Wb := by
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hb
    exact LocalMeans.sum_weighted_boundary_le hd hκ hρ hG hK hrows hG1 (hoff i hi b h)
      (hW b) (fun x hx => (inside i hi x hx).le) (fun x _ => bound x)
  have hcard : ((I.biUnion Xs).card : ℝ) ≤
      (∑ i ∈ I, ((Ap i).card : ℝ)) * ((2 * e + 1 : ℕ) : ℝ) ^ 4 * (4 * (R.params.side : ℝ) ^ 4) := by
    calc ((I.biUnion Xs).card : ℝ) ≤ ∑ i ∈ I, ((Xs i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, ((Ap i).card : ℝ) * ((2 * e + 1 : ℕ) : ℝ) ^ 4 * (4 * (R.params.side : ℝ) ^ 4) :=
          Finset.sum_le_sum fun i _ => card_bondsNear_le s e (Ap i)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hGE : 0 ≤ Gx * E₁ * Wb := mul_nonneg (mul_nonneg hG (Real.exp_pos _).le) hW0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hGE)
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hone
end Geometry
theorem sum_bound_at_box_radius {e D : ℕ} {S₁ SA L4 Gm x Wb rt : ℝ} (hS₁ : 0 ≤ S₁) (hS : S₁ ≤ SA)
    (hL : 0 ≤ L4) (hG : 0 ≤ Gm) (hx : 0 ≤ x) (hW : 0 ≤ Wb) (hrt : 0 ≤ rt) (hN : 16 * L4 * Gm * Wb * x ^ 1 *
    ((e : ℝ) + 1) ^ 4 * Real.exp (-(rt / 2 * (e : ℝ))) ≤ 1) (hD : D ≤ 8 * (e + 1)) : S₁ * ((2 * e + 1 : ℕ) : ℝ) ^ 4 *
    L4 * (Gm * x * Real.exp (-(3 / 4 * rt * ((2 * e + 1 : ℕ) : ℝ))) * Wb) ≤ SA * Real.exp (-(rt * D / 2 ^ 4)) := by
  -- Using the full diameter 2 * e + 1 preserves the decay after rounding D / 8 down.
  let z := Real.exp (-(rt * D / 2 ^ 4))
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hcast : ((2 * e + 1 : ℕ) : ℝ) = 2 * (e : ℝ) + 1 := by push_cast; ring
  have hdecay : Real.exp (-(3 / 4 * rt * ((2 * e + 1 : ℕ) : ℝ))) ≤ Real.exp (-(rt / 2 * (e : ℝ))) * z := by
    have hDr : (D : ℝ) ≤ 8 * ((e : ℝ) + 1) := by exact_mod_cast hD
    unfold z; rw [hcast, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDr hrt, hrt, mul_nonneg hrt (Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have hsize : ((2 * e + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * ((e : ℝ) + 1) ^ 4 := by
    refine le_of_le_of_eq (b := (2 * ((e : ℝ) + 1)) ^ 4) ?_ (by ring)
    have hdiam : ((2 * e + 1 : ℕ) : ℝ) ≤ 2 * ((e : ℝ) + 1) := by rw [hcast]; linarith only
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiam 4
  calc _ ≤ S₁ * (16 * ((e : ℝ) + 1) ^ 4) * L4 * (Gm * x * (Real.exp (-(rt / 2 * (e : ℝ))) * z) * Wb) := by gcongr
    _ = S₁ * ((16 * L4 * Gm * Wb * x ^ 1 * ((e : ℝ) + 1) ^ 4 * Real.exp (-(rt / 2 * (e : ℝ)))) * z) := by ring
    _ ≤ SA * z := mul_le_mul hS (mul_le_of_le_one_left hz hN) (by positivity) (hS₁.trans hS)
theorem restriction_radius_bounds {R : StepSetup} {D mm : ℕ} (hLbig : 2 ^ 40 ≤ R.params.side)
    (hr1 : 1 ≤ R.range) (hrtR : 0 ≤ R.params.rt) (hD : 2 ^ 10 * R.range ≤ D)
    (hmm : mm = R.params.side * (D / 8) - R.params.side) : 7 ≤ D / 8 ∧ (clusterRange R.coupling : ℝ) /
    64 ≤ (mm : ℝ) ∧ Real.exp (-R.params.decayRate * mm) ≤ Real.exp (-(R.params.rt * D)) := by
  have hmD : 2 ^ 12 * D ≤ mm := by
    rw [hmm, ← Nat.mul_sub_one]
    exact le_trans (show 2 ^ 12 * D ≤ 2 ^ 16 * (D / 8 - 1) by omega) (Nat.mul_le_mul_right _ (by omega))
  have hbox : (2 : ℝ) ^ 12 * D ≤ mm := by exact_mod_cast hmD
  have hsmall : (clusterRange R.coupling : ℝ) ≤ D := by exact_mod_cast (show R.range ≤ D by omega)
  refine ⟨by omega, by linarith only [hsmall, hbox, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)], Real.exp_le_exp.mpr ?_⟩
  rw [show R.params.decayRate = R.params.rt / 2 ^ 12 from rfl]
  linarith only [mul_le_mul_of_nonneg_left hbox hrtR]

-- Main
/-- Separated observables factorize if changing coordinates outside each coarse support
changes that observable by its stated fine-scale locality error. -/
theorem factorization_of_coordinate_locality (hconv : SettingsUniformlyConvex) (htie : ChartPotentialConvex)
    (hsplit : ProductMeanNearMeanProduct) (hnum : PolynomialBelowExponential) :
    ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧ ∀ T : ParameterAssignment, T.Admissible →
      T.rt ≤ rt₀ T.toChainParameters → ∃ y₀ C : ℝ, 1 ≤ y₀ ∧ T.floorMin ≤ y₀ ∧ 0 ≤ C ∧
      ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n]
      (s : ChartSetting R n), R.params.n₀ ≤ n → s.IsAdmissible → ∀ (ι : Type) [DecidableEq ι]
      (I : Finset ι) (Ap : ι → Finset (TorusSite n)) (G : ι → FreeCoords s.free → ℝ)
      (P : ι → ℝ) (SA : ℝ) (D : ℕ), I.Nonempty → (∀ i ∈ I, (Ap i).Nonempty) →
      (∑ i ∈ I, ((Ap i).card : ℝ)) ≤ SA → 2 ^ 10 * R.range ≤ D →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Y ∈ Ap i, ∀ Y' ∈ Ap j, D ≤ TorusFields.supDist Y Y') →
      (∀ i ∈ I, Measurable (G i)) → (∀ i ∈ I, ∀ η, s.InBalls η → |G i η| ≤ P i) →
      (let k := D / 8; let m : ℝ := (R.params.side * k - R.params.side : ℕ)
       ∀ i ∈ I, 7 ≤ k → 2 * k + 2 < n → (clusterRange R.coupling : ℝ) / 64 ≤ m →
         ∀ η η', s.InBalls η → s.InBalls η' → (∀ Y ∈ Ap i, CoordsAgreeNear s s Y Y k η η') →
           |G i η - G i η'| ≤ P i * Real.exp (-R.params.decayRate * m)) →
      |weightedMean (chartDensity s) (fun η => ∏ i ∈ I, G i η) - ∏ i ∈ I, weightedMean (chartDensity s) (G i)| ≤
        C * I.card * SA * Real.exp (-(R.params.rt * D / 2 ^ 4)) * ∏ i ∈ I, P i := by
  obtain ⟨r₁, p₁, H1⟩ := hconv; refine ⟨r₁, p₁, fun T hT hrt => ?_⟩
  obtain ⟨C, y₁, hC, H1⟩ := H1 T hT hrt
  have hrt0 := hT.rt_pos; have hσ := hT.σ_pos
  have hlam : 0 < T.lam := hT.chain.2.2.1
  let ρ := T.ballRadius; let Ao := (T.stepParameters T.floorMin).offDiagonalBound T.lam C
  let Wb := 4 * (T.side : ℝ) ^ 4 * (2 / (1 - Real.exp (-(T.rt / 4) / 4))) ^ 4
  let Gm := ρ * Ao * T.lam / 8 + (C + T.lam * ρ); have hρ0 : 0 < ρ := hT.ballRadius_pos
  have hAo0 : 0 ≤ Ao := by unfold Ao StepParameters.offDiagonalBound StepParameters.blockBondBound; positivity
  have hWb0 : 0 ≤ Wb := by unfold Wb; positivity
  have hGm0 : 0 ≤ Gm := by unfold Gm; positivity
  obtain ⟨y₃, hy₃, N⟩ := hnum (16 * (4 * (T.side : ℝ) ^ 4) * Gm * Wb) (T.rt / 2) 1 1 4 (by positivity) one_pos
  refine ⟨max T.floorMin (max y₁ y₃), 2 + 16 * ρ * (1 + Ao),
    hy₃.trans ((le_max_right y₁ y₃).trans (le_max_right T.floorMin _)), le_max_left _ _, by positivity,
    fun y hy R hRT n _ s hn hs ι _ I Ap G P SA D hI hne hS₁ hD hap' hGm hsize hlocal => ?_⟩
  obtain ⟨hfloor, hy1, hyN⟩ := (max_le_iff.mp hy).imp_right max_le_iff.mp
  have hparams := hRT.params_admissible hT hfloor
  have hy3 := hyN.trans hRT.le_coupling; have hx1 : 1 ≤ R.coupling := hy₃.trans hy3
  have hx0 : 0 < R.coupling := by linarith
  have hRρ : R.ballRadius = ρ := hRT.step_ballRadius_eq; have hρR : 0 < R.ballRadius := hRρ.symm ▸ hρ0
  have hcut := hRT.cutoff_at_ball hT; have hrtR := hparams.rt_pos
  have hfull := (H1 y hy1 R hRT n (hRT.n₀_eq ▸ hn) s hs).1
  obtain ⟨Ψ, Kk, hΨe, hΨc, -, hΨr⟩ := htie R T.lam C hparams.σ_pos hrtR hx0 hlam n s _ hfull
  have hOff : R.params.offDiagonalBound T.lam C = Ao := by
    unfold Ao StepParameters.offDiagonalBound StepParameters.blockBondBound
    rw [hRT.side_eq, hRT.rt_eq] <;> rfl
  rw [hOff] at hΨr
  have hzero : s.InBalls 0 := fun b =>
    le_of_eq_of_le (ClusterExpansionOfAStep.coordNorm_eq_norm _) (by simpa using hρR.le)
  set e := D / 8 with he; set E := Real.exp (-(R.params.rt * D)) with hE
  have hzero' : ∀ i ∈ I, 0 ≤ P i := fun i hi => (abs_nonneg _).trans (hsize i hi 0 hzero)
  obtain ⟨i₀, hi₀⟩ := hI
  have hSA : 1 ≤ SA := (show (1 : ℝ) ≤ (Ap i₀).card by exact_mod_cast (hne i₀ hi₀).card_pos).trans
      ((Finset.single_le_sum (f := fun i => ((Ap i).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi₀).trans hS₁)
  have hSA0 := zero_le_one.trans hSA
  by_cases hcard : I.card ≤ 1
  · obtain rfl : I = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi₀, fun i hi => Finset.card_le_one.mp hcard i hi i₀ hi₀⟩
    simp only [Finset.prod_singleton, sub_self, abs_zero]; exact mul_nonneg (by positivity) (hzero' i₀ hi₀)
  have hc1 : (1 : ℝ) ≤ I.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hrange : 1 ≤ R.range := show 1 ≤ clusterRange R.coupling from Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx0 _)
  obtain ⟨hk, hrm, hexp⟩ := restriction_radius_bounds (R := R) (hRT.side_eq.symm ▸ hT.L_ge) hrange hrtR.le hD rfl
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (not_le.mp hcard)
  obtain ⟨Y, hY⟩ := hne i hi; obtain ⟨Y', hY'⟩ := hne j hj
  have hsep := hap' i hi j hj hij Y hY Y' hY'
  have hhalf := TorusFields.two_mul_supDist_le Y Y'; have hkn : 2 * (D / 8) + 2 < n := by omega
  have hprodnn : 0 ≤ ∏ i ∈ I, P i := Finset.prod_nonneg hzero'
  set Lam : ι → Finset s.free := fun i => bondsNear s (3 * e) (Ap i) with hLam
  set Xs : ι → Finset s.free := fun i => bondsNear s e (Ap i) with hXs
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Lam i) (Lam j) := disjoint_bondsNear s (by omega) hap'
  have hXsub : ∀ i ∈ I, Xs i ⊆ Lam i := by
    intro i _ b hb
    exact match mem_bondsNear.mp hb with | ⟨Y, hY, h1⟩ => mem_bondsNear.mpr ⟨Y, hY, by omega⟩
  let F : ι → BondField s.free → ℝ := fun i η => G i (restrictCLM (Xs i) η)
  have hcutB (S : Finset s.free) (η : BondField s.free) (h : ∀ b, ‖η b‖ < R.ballRadius) :
      s.InBalls (restrictCLM S η) := inBalls_of_norm_lt s (restrictCLM_mem hρR h)
  have hFm : ∀ i ∈ I, Measurable (F i) := fun i hi => (hGm i hi).comp (restrictCLM (Xs i)).continuous.measurable
  have hFread : ∀ i ∈ I, ∀ η η' : BondField s.free, (∀ b ∈ Xs i, η b = η' b) → F i η = F i η' :=
    fun i _ η η' h => congrArg (G i) (restrictCLM_congr (Xs i) h)
  have hFle : ∀ i ∈ I, ∀ η : BondField s.free, (∀ b, ‖η b‖ < R.ballRadius) → |F i η| ≤ P i :=
    fun i hi η h => hsize i hi _ (hcutB (Xs i) η h)
  have hXF (i) (hi : i ∈ I) (η : BondField s.free) (h : ∀ b, ‖η b‖ < R.ballRadius) : |G i η - F i η| ≤ E * P i := by
    have hbound := hlocal i hi hk hkn hrm η _ (inBalls_of_norm_lt s h) (hcutB (Xs i) η h) fun Y hY => by
      simpa only [restrictCLM_apply] using! coordsAgreeNear_restrictToSet hparams.L_odd s hY η
    exact hbound.trans ((mul_le_mul_of_nonneg_left hexp (hzero' i hi)).trans_eq (mul_comm _ _))
  have hx8 : 0 < R.coupling * T.lam / 8 := by positivity
  have hd := _root_.YangMills.Construction.ClusterExpansionOfAStep.LocalMeans.isPseudoMetricOnBonds_bondDist s
  have hfirst (η : BondField s.free) (hη : ∀ b, ‖η b‖ < R.ballRadius) (b : s.free) :
      bondGradNorm Ψ b η ≤ C * R.coupling := by
    have hin := inBalls_of_norm_lt s hη
    exact ClusterExpansionOfAStep.LocalMeans.bondGradNorm_le_of_fderiv (hΨe η hin)
      (by positivity) (hfull.first η hin b)
  set Cc := C * R.coupling + R.coupling * T.lam * R.ballRadius with hCc
  have hWall (b : s.free) : ∑ b', Real.exp (-(R.params.rt / 4 * s.bondDist b b')) ≤ Wb := by
    unfold Wb
    rw [← hRT.side_eq, hRT.rt_eq]; exact LocalMeans.sum_exp_bondDist_le s (by positivity) b
  have hGx0 : 0 ≤ Gm * R.coupling := by positivity
  have hG1 : R.ballRadius * (Ao * (R.coupling * T.lam / 8)) ≤ Gm * R.coupling := by
    rw [hRρ]; unfold Gm
    have : 0 ≤ (C + T.lam * ρ) * R.coupling := by positivity
    nlinarith only [this]
  have hG2 : Cc ≤ Gm * R.coupling := by
    rw [hCc, hRρ]; unfold Gm
    have : 0 ≤ ρ * Ao * T.lam / 8 * R.coupling := by positivity
    nlinarith only [this]
  obtain ⟨B, hB₁, hB₂, hsum⟩ := sum_splitGradBound_le s (κ := R.params.rt) (ρ := R.ballRadius)
    (Am := Ao * (R.coupling * T.lam / 8)) (Gx := Gm * R.coupling) (Cc := Cc) (Wb := Wb) (Kk := Kk) (I := I)
    (Ap := Ap) (e := e) hrtR.le hρR.le hGx0 (fun b b' => kernel_nonneg hρR hΨc b b') hΨr hG1 hG2 hdis hWall hWb0
  have hsp := hsplit s.free ι R.ballRadius (R.coupling * T.lam / 8) R.params.rt Ao (R.coupling * T.lam)
    (C * R.coupling) s.bondDist Ψ Kk R.barrierFn hρR hx8
    hrtR.le hcut hd hΨc hΨr (by linarith only [hx8]) hfirst I Lam Xs F P B
    hdis hXsub hFm hFread hFle hB₁ hB₂ G E hGm
    (fun i hi η h => hsize i hi η (inBalls_of_norm_lt s h)) hXF
  have hN := N R.coupling hy3 e (by
    have h1 : R.range ≤ e := by
      have : 2 ^ 10 * R.range ≤ D := hD; omega
    have h2 : ((clusterRange R.coupling : ℕ) : ℝ) ≤ e := by exact_mod_cast h1
    simpa using h2)
  rw [← hRT.side_eq, ← hRT.rt_eq] at hN
  set e16 := Real.exp (-(R.params.rt * D / 2 ^ 4)) with he16
  set Sm := ∑ b ∈ I.biUnion Xs, ∑ b', B b' * Real.exp (-(R.params.rt * s.bondDist b b')) with hSmd
  have hSm : Sm ≤ SA * e16 := hsum.trans (sum_bound_at_box_radius
    (Finset.sum_nonneg fun _ _ => by positivity) hS₁ (by positivity) hGm0 hx0.le hWb0 hrtR.le
    (by simpa [mul_assoc] using hN) (by omega))
  have hEe : E ≤ e16 := by
    apply Real.exp_le_exp.mpr; linarith only [(show 0 ≤ R.params.rt * (D : ℝ) from by positivity)]
  simp only [show chartDensity s = s.lawDensity s.potential from rfl, LocalMeans.weightedMean_eq_ballExpectation hΨe]
  refine hsp.trans ?_; rw [← hRρ]; apply mul_le_mul_of_nonneg_right _ hprodnn
  have he := hEe.trans (le_mul_of_one_le_left (Real.exp_pos _).le hSA)
  have htwice : 1 + (I.card : ℝ) ≤ 2 * I.card := by linarith only [hc1]
  calc
    _ ≤ 2 * I.card * (SA * e16) + 8 * R.ballRadius * (1 + Ao) * (2 * I.card) * (SA * e16) := by
      refine add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) ?_
      exact (mul_le_mul_of_nonneg_left hSm (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwice (by positivity))
          (mul_nonneg hSA0 (Real.exp_pos _).le))
    _ = _ := by ring
end FarWeightVariables
end YangMills.Construction.ResponseInTheExpansion
