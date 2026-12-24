import YangMills.Expansion.Observables.LocalChainAboveALevel
import YangMills.Flow.Towers.TheDrawOfTheNoiseIsBorelProof
import YangMills.Response.Contours.MovesAlongLinearDirections
import YangMills.Polymers.Contours.ColdGroundIsTheColdSettingProof
import YangMills.Expansion.Observables.FarSpinsMoveAVariableProof
namespace YangMills.Construction.ResponseInTheExpansion
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open WeightedResponses StepSettings StepCosts RenormalizationStepParameters StepMarks StepGas TorusLumps TorusFields TorusBlocks
  MarkedIntegrals BlockAverages ColdStepAtMirrorFrames ClusterExpansionOfAStep
namespace ReflectedStep
theorem card_blocksNearFreeCores_le {n L : ℕ} [NeZero n] [NeZero L] (hL : Odd L) (r m : ℕ) (o : TorusSite n) :
    ((blocksNearFreeCores L r (supBall o m)).card : ℝ) ≤ (2 * ((m : ℝ) + 4 * r + 1) + 1) ^ 4 := by
  have hsub : blocksNearFreeCores L r (supBall o m) ⊆ thickening (m + 4 * r + 1) {o} := fun {y} hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨v, hv, hzv⟩ := (mem_thickening _ _ _).mp hz
    have hvb : parentBlock L v ∈ supBall o m := (Finset.mem_filter.mp hv).2
    have h1 : supDist (parentBlock L v) o ≤ m := by exact_mod_cast (Finset.mem_filter.mp hvb).2
    have h2 := TorusBlocks.supDist_parentBlock_le hL z v
    have h3 := supDist_triangle (parentBlock L z) (parentBlock L v) o
    exact (mem_thickening _ _ _).mpr ⟨o, Finset.mem_singleton_self _, by omega⟩
  have h' : ((blocksNearFreeCores L r (supBall o m)).card : ℝ) ≤ ((2 * (m + 4 * r + 1) + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (TorusBalls.card_thickening_singleton_le _ o)
  simpa using h'
theorem errorTerms_le {B rt ch x c : ℝ} {m r m₀ : ℕ} {card : ℝ} (hB : 0 ≤ B) (hc1 : c ≤ 1) (hc0 : 0 < c) (hct : c ≤
    rt / 16) (hm : 4096 * r ≤ m) (hr : 1 ≤ r) (hm₀ : m₀ ≤ r) (hcard : card ≤ (2 * ((m : ℝ) + 4 * r + 1) + 1) ^ 4)
    (hx : 33 * (m : ℝ) ≤ 7 * ch * x) : 2 * B * Real.exp (-(rt * ((m - m₀ - 1 : ℕ) : ℝ) / 2 ^ 3)) +
    2 * B * card * Real.exp (-(7 * ch * x)) ≤ 4 * B * Real.exp (-(c * (m : ℝ))) := by
  have hrt : 0 ≤ rt := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h1 : Real.exp (-(rt * ((m - m₀ - 1 : ℕ) : ℝ) / 2 ^ 3)) ≤ Real.exp (-(c * (m : ℝ))) := by
    apply Real.exp_le_exp.mpr; have h2 : m ≤ 2 * (m - m₀ - 1) := by omega
    have h3 : (m : ℝ) ≤ 2 * ((m - m₀ - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : c * m ≤ rt / 16 * m := mul_le_mul_of_nonneg_right hct hm0
    have h5 : rt / 16 * m ≤ rt / 16 * (2 * ((m - m₀ - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h2 : card * Real.exp (-(7 * ch * x)) ≤ Real.exp (-(c * (m : ℝ))) := by
    have hm3 : 2 * ((m : ℝ) + 4 * r + 1) + 1 ≤ 3 * m := by
      have : (4096 : ℝ) * r ≤ m := by exact_mod_cast hm
      linarith [(show (1 : ℝ) ≤ r by exact_mod_cast hr)]
    have hl : (0 : ℝ) ≤ 2 * ((m : ℝ) + 4 * r + 1) + 1 := by positivity
    have h4 : (2 * ((m : ℝ) + 4 * r + 1) + 1) ^ 4 ≤ Real.exp (12 * m) := by
      have h5 : 3 * (m : ℝ) ≤ Real.exp (3 * m) := by linarith [Real.add_one_le_exp (3 * (m : ℝ))]
      have h6 := pow_le_pow_left₀ hl (hm3.trans h5) 4; rw [← Real.exp_nat_mul] at h6
      suffices e : ((4 : ℕ) : ℝ) * (3 * (m : ℝ)) = 12 * m by rwa [e] at h6
      · push_cast; ring
    have h7 : card * Real.exp (-(7 * ch * x)) ≤ Real.exp (12 * m) * Real.exp (-(7 * ch * x)) :=
      mul_le_mul_of_nonneg_right (hcard.trans h4) (Real.exp_pos _).le
    refine h7.trans ?_; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr; linarith [(mul_le_mul_of_nonneg_right hc1 hm0 : c * m ≤ 1 * m)]
  have h3 : 2 * B * Real.exp (-(rt * ((m - m₀ - 1 : ℕ) : ℝ) / 2 ^ 3)) ≤ 2 * B * Real.exp (-(c * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  suffices h4 : 2 * B * card * Real.exp (-(7 * ch * x)) ≤ 2 * B * Real.exp (-(c * (m : ℝ))) by linarith
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
end ReflectedStep
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages TorusFields TorusLumps StepGas StepSettings BoxAgreement BlockOffsets StepCosts TorusMirror
namespace QuietAgreement
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem add_mem_supBall {m : ℕ} (o : TorusSite n) {h : Fin 4 → ℤ} (hh : TorusFields.OffsetInBox m h) :
    o + siteOfInt h ∈ supBall o m := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [supDist_comm]; exact_mod_cast supDist_add_le_of_offsetInBox o hh
end QuietAgreement
open QuietAgreement ClusterExpansionOfAStep.BlockActivityMeasurability in
theorem quietSettingAgreement : ∀ (R : StepSettings.StepSetup) (n m : ℕ) [NeZero n] (V U : TorusFields.TorusField n)
    (q : StepSettings.CoarseState R n) (γ : StepGas.GasFamily R n) (o : TorusFields.TorusSite n),
    R.params.Admissible → 0 < R.frameReach → R.frameReach + 1 < m → 4 * R.frameReach + 5 < n → 2 * m + 2 < n →
    TorusLumps.IsHullState R.params R.nextRange V q.1 → Disjoint q.1 (ResponseInTheExpansion.supBall o m) →
    (∀ θ, γ.Occupies θ → Disjoint θ.core (ResponseInTheExpansion.supBall o m)) → TorusLumps.FieldsAgreeNear V U o o m →
    StepSettings.SettingsAgreeNear ((StepGas.hotCaseGround R V q).settingOf γ)
      (StepSettings.coldChartSetting R U) o o (m - R.frameReach - 1) := by
  classical
  intro R n m _ V U q γ o hfit hm₀ hm₀m hside₀ hside hull hdis hcore hcoarse; have hodd := hfit.L_odd
  have hq : ∀ h, TorusFields.OffsetInBox m h → o + siteOfInt h ∉ q.1 := fun h hh hmem =>
    Finset.disjoint_left.mp hdis hmem (add_mem_supBall o hh)
  have hstore (h) (hh : TorusFields.OffsetInBox m h) : q.markAt (o + siteOfInt h) = none := by
    rw [StepSettings.CoarseState.markAt, dif_neg (hq h hh)]
  have hC : ∀ h, TorusFields.OffsetInBox m h → o + siteOfInt h ∉ hotCoreSites R V := fun h hh hmem => hq h hh (hull.1 hmem)
  have hθ : ∀ θ, γ.Occupies θ → ∀ h, TorusFields.OffsetInBox m h → o + siteOfInt h ∉ θ.core := fun θ hθ h hh hmem =>
    Finset.disjoint_left.mp (hcore θ hθ) hmem (add_mem_supBall o hh)
  have hg : GroundsAgreeNear (hotCaseGround R V q) (coldCaseGround R U) o o m :=
    ⟨hside, hside, hcoarse, fun h hh => iff_of_false (hC h hh) (Finset.notMem_empty _),
      fun h hh => (hstore h hh).trans (ClusterExpansionOfAStep.ColdGasIdentity.markAt_empty R _).symm⟩
  have hmatch : FamiliesMatchNear γ GasFamily.empty o o m := by
    refine ⟨?_, fun h oo hh ho => ?_, fun _ _ _ hz => (InBoxTransfer.not_mem_sites_empty hz).elim, ?_⟩
    · rintro ⟨h, oo, i⟩ ⟨hh, ho⟩; rw [fieldAt_empty]
      refine fieldAt_eq_inl_of_forall_not_mem fun θ hθ' hb => hθ θ hθ' h hh ?_
      rw [← parentBlock_fineSite hodd o h oo ho]; exact GasSupport.parentBlock_mem_core_of_mem_coreBonds hb
    · refine iff_of_false (fun hz => ?_) InBoxTransfer.not_mem_sites_empty
      obtain ⟨θ, hθ', hz'⟩ := GasFamily.exists_of_mem_sites hz
      refine hθ θ hθ' h hh ?_; rw [← parentBlock_fineSite hodd o h oo ho]
      exact GasSupport.parentBlock_mem_core (Finset.mem_union_right _ hz')
    · intro h hh; rw [baseAt_empty]
      exact baseAt_eq_inl_of_forall_not_mem fun θ hθ' => hθ θ hθ' h hh
  have hs : SettingsAgreeNear ((hotCaseGround R V q).settingOf γ) (coldCaseGround R U).groundSetting
      o o (m - R.frameReach - 1) :=
    (settingsAgreeAwayFromFrames_of_match hodd (by omega) (by omega) hg hmatch).withFrames
      FrameLocality.frameCoordLocal_holds hfit hm₀ (by omega) hside₀ hside₀
  rw [ColdCaseGround.groundSetting_coldCaseGround] at hs
  refine ⟨⟨hs.lt_extent, hs.lt_extent', hs.coarse_agree, hs.free_iff, ?_,
    hs.support_iff, hs.labelling_eq, hs.bases_match⟩, hs.frame_eq⟩
  exact @fun b hb hf => (hs.fine_eq b hb hf).trans (BlockZones.field_of_not_mem_free (s := coldChartSetting R U)
    (η := 0) (b := nearBond R.params.side o b) (mt (hs.free_iff b hb).mpr hf))
end YangMills.Construction.ResponseInTheExpansion

set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.ResponseInTheExpansion.CasesAwayFromBall
open TorusFields TorusLumps StepSettings StepGas StepCosts ClusterExpansionOfAStep
section Quiet
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem parentBlock_not_mem_of_quiet {G : GasGround R n} {σ : G.Config} {A : Finset (TorusSite n)}
    (hσ : ∀ Y ∈ A, σ ∈ G.NoSpinMeets Y) {θ : GasSupport R n} (h : (G.familyOf σ).Occupies θ)
    {z : TorusSite (n * R.params.side)} (hz : z ∈ θ.sites) : parentBlock R.params.side z ∉ A := fun hA => by
  obtain ⟨j, rfl, hne⟩ := G.exists_spin_of_occupies h; refine hne (hσ _ hA j ?_)
  rcases Finset.mem_union.mp hz with h1 | h1
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨c, hc, rfl⟩
  · exact Or.inr ⟨z, h1, rfl⟩
private theorem parentBlock_mem_blocksNearFreeCores {Q : Finset (TorusSite n)} {v z : TorusSite (n * R.params.side)}
    (hv : parentBlock R.params.side v ∈ Q) (h : supDist v z ≤ 4 * R.range) :
    parentBlock R.params.side z ∈ blocksNearFreeCores R.params.side R.range Q :=
  Finset.mem_image.mpr ⟨z, (mem_thickening _ _ _).mpr ⟨v, _root_.YangMills.Construction.CongruentBoxes.mem_sitesInBlocks.mpr hv, by rw [supDist_comm]; exact h⟩, rfl⟩
theorem core_disjoint_of_quiet {G : GasGround R n} {σ : G.Config} {Q : Finset (TorusSite n)}
    (hσ : ∀ Y ∈ blocksNearFreeCores R.params.side R.range Q, σ ∈ G.NoSpinMeets Y) {θ : GasSupport R n}
    (h : (G.familyOf σ).Occupies θ) : Disjoint θ.core Q := Finset.disjoint_left.mpr fun y hy hyQ => by
  obtain ⟨p, hp, z, hz, hpz⟩ := GasSupport.mem_core.mp hy
  exact parentBlock_not_mem_of_quiet hσ h hz (parentBlock_mem_blocksNearFreeCores (hp ▸ hyQ) hpz)
end Quiet
theorem abs_integral_sub_le_of_rare {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : Integrable g P) {M ε B e : ℝ} (A : Finset ι) (N : ι → Set Ω) (hN : ∀ Y, MeasurableSet (N Y))
    (hp : ∀ Y ∈ A, 1 - e ≤ P.real (N Y)) (hgood : ∀ᵐ σ ∂P, (∀ Y ∈ A, σ ∈ N Y) → |g σ - M| ≤ ε)
    (hgB : ∀ᵐ σ ∂P, |g σ| ≤ B) (hMB : |M| ≤ B) (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    |∫ σ, g σ ∂P - M| ≤ ε + 2 * B * A.card * e := by
  classical
  set H : Set Ω := ⋃ Y ∈ A, (N Y)ᶜ with hH
  have hHm : MeasurableSet H := Finset.measurableSet_biUnion _ fun Y _ => (hN Y).compl
  have hHp := calc P.real H ≤ ∑ Y ∈ A, P.real (N Y)ᶜ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ Y ∈ A, e := Finset.sum_le_sum fun Y hY => by
          rw [probReal_compl_eq_one_sub (hN Y)]; linarith [hp Y hY]
      _ = A.card * e := by simp
  have hpt : ∀ᵐ σ ∂P, |g σ - M| ≤ ε + H.indicator (fun _ => 2 * B) σ := by
    filter_upwards [hgood, hgB] with σ h1 h2
    by_cases hσ : σ ∈ H
    · rw [Set.indicator_of_mem hσ]; linarith [abs_sub (g σ) M]
    · rw [Set.indicator_of_notMem hσ]
      have : ∀ Y ∈ A, σ ∈ N Y := fun Y hY => Decidable.byContradiction fun hc => hσ (Set.mem_biUnion hY hc)
      linarith [h1 this]
  have hi2 : Integrable (H.indicator fun _ => 2 * B) P := (integrable_const _).indicator hHm
  calc |∫ σ, g σ ∂P - M| = |∫ σ, (g σ - M) ∂P| := by
        rw [integral_sub hg (integrable_const _)]; simp
    _ ≤ ∫ σ, |g σ - M| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ σ, (ε + H.indicator (fun _ => 2 * B) σ) ∂P :=
        integral_mono_ae (hg.sub (integrable_const _)).abs ((integrable_const _).add hi2) hpt
    _ = ε + 2 * B * P.real H := by
        rw [integral_add (integrable_const _) hi2, integral_const, integral_indicator_const _ hHm]
        simp [mul_comm]
    _ ≤ ε + 2 * B * A.card * e := by linarith [mul_le_mul_of_nonneg_left hHp (by positivity : 0 ≤ 2 * B)]
open WeightedResponses RenormalizationStepParameters

noncomputable abbrev localTestMean {R : StepSetup} {n : ℕ} [NeZero n]
    (s : ChartSetting R n) (o : TorusSite n) (F : (NearBondIndex → EuclideanSpace ℝ (Fin 3)) → ℝ) : ℝ :=
  weightedMean (chartDensity s) fun η => F (s.coordsByIndex o η)

end YangMills.Construction.ResponseInTheExpansion.CasesAwayFromBall
