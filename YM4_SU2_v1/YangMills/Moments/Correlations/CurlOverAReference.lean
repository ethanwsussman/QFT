import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof
section
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.MomentLaw
variable {N : ℕ}
def plaquetteLogSize (B : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions) (x : TorusFields.TorusSite N)
    (μ ν : Fin 4) : ℝ :=
  ‖B (x, μ)‖ + ‖B (x + TorusFields.unitStep N μ, ν)‖ + ‖B (x + TorusFields.unitStep N ν, μ)‖ + ‖B (x, ν)‖
def axialGaugePathBoundsStatement : Prop :=
  (∀ (ℓ : TorusLumps.StepParameters) (N : ℕ) [NeZero N] (o z : TorusFields.TorusSite N),
    ∀ (W W' : TorusFields.TorusField N) (ε : ℝ), 0 ≤ ε →
      (∀ c : TorusFields.TorusBond N, TorusFields.supDist c.1 o ≤ TorusFields.supDist z o →
        ‖((W c.1 c.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - (W' c.1 c.2 : BlockAverages.UnitQuaternion)‖ ≤ ε) →
      ‖((ResponseInTheExpansion.axialGaugeAt ℓ W o z : BlockAverages.UnitQuaternion) : ℍ[ℝ]) -
          (ResponseInTheExpansion.axialGaugeAt ℓ W' o z : BlockAverages.UnitQuaternion)‖ ≤
        4 * (TorusFields.supDist z o : ℝ) * ε) ∧
  (∀ (ℓ : TorusLumps.StepParameters) (N : ℕ) [NeZero N] (o : TorusFields.TorusSite N) (W : TorusFields.TorusField N)
      (r : ℕ) (s : ℝ), 2 * r + 2 < N → 0 ≤ s →
    (∀ (y : TorusFields.TorusSite N) (μ ν : Fin 4), μ < ν → TorusFields.supDist y o ≤ r →
      TorusFields.supDist (y + TorusFields.unitStep N μ) o ≤ r →
      TorusFields.supDist (y + TorusFields.unitStep N ν) o ≤ r →
      TorusFields.supDist (y + TorusFields.unitStep N μ + TorusFields.unitStep N ν) o ≤ r →
      TorusFields.curvature W y μ ν ≤ s) →
    ∀ b : TorusFields.TorusBond N, TorusFields.supDist b.1 o ≤ r →
      TorusFields.supDist (b.1 + TorusFields.unitStep N b.2) o ≤ r → ColdStepAtMirrorFrames.BlockOffsets.distFromOne
        (ResponseInTheExpansion.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W b) ≤ 3 * r * s) ∧
  (∀ (N : ℕ) [NeZero N] (W : TorusFields.TorusField N) (g : TorusFields.TorusSite N → BlockAverages.UnitQuaternion)
      (B : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions) (x : TorusFields.TorusSite N) (μ ν : Fin 4),
    W x μ = BlockAverages.expUnit (B (x, μ)) →
    W (x + TorusFields.unitStep N μ) ν = BlockAverages.expUnit (B (x + TorusFields.unitStep N μ, ν)) →
    W (x + TorusFields.unitStep N ν) μ = BlockAverages.expUnit (B (x + TorusFields.unitStep N ν, μ)) →
    W x ν = BlockAverages.expUnit (B (x, ν)) → plaquetteLogSize B x μ ν ≤ 1 →
    plaquetteLogSize (fun b => LumpContours.minimalLog (ResponseInTheExpansion.gaugeTransform g W b)) x μ ν ≤ 1 →
    ‖((TorusFields.holonomy W x μ ν : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1 -
        ((ResponseInTheExpansion.lieFormCurl B (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
      3 * plaquetteLogSize B x μ ν ^ 2 ∧
    ‖((ResponseInTheExpansion.lieFormCurl (fun b => LumpContours.minimalLog (ResponseInTheExpansion.gaugeTransform g W b))
          (x, μ, ν) - ResponseInTheExpansion.lieFormCurl B (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
      2 * ColdStepAtMirrorFrames.BlockOffsets.distFromOne (g x) * TorusFields.curvature W x μ ν +
        3 * plaquetteLogSize (fun b => LumpContours.minimalLog (ResponseInTheExpansion.gaugeTransform g W b)) x μ ν ^ 2 +
        3 * plaquetteLogSize B x μ ν ^ 2)
end YangMills.Construction.MomentLaw
end
open scoped Quaternion
namespace YangMills.Construction.MomentLaw
open ColdStepAtMirrorFrames.BlockOffsets ColdStepAtMirrorFrames.SmallUnits
namespace AxialGaugePaths
-- Unit Group
private theorem norm_conj_sub_le (g q : BlockAverages.UnitQuaternion) :
    ‖((g * q * g⁻¹ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - (q : ℍ[ℝ])‖ ≤ 2 * distFromOne g * distFromOne q := by
  have h := BlockLines.norm_adjointAction_sub_le g ((q : ℍ[ℝ]) - 1)
  have h1 : BlockAverages.adjointAction g 1 = 1 := by
    rw [BlockAverages.adjointAction, mul_one, GaugeFixing.coe_mul_coe_inv]
  rwa [BlockLines.adjointAction_sub, h1, sub_sub_sub_cancel_right] at h
end AxialGaugePaths
open AxialGaugePaths in
theorem axialGaugePathBounds_holds : MomentLaw.axialGaugePathBoundsStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ N _ o z W W' ε hε hclose
    let F := TorusLumps.stepBlockFrame ℓ.side N; let Y := StepCosts.torusSiteInFrame F F.top o
    have hn : ∀ i, F.extent i = N := fun _ => rfl
    let v := ColdStepAtMirrorFrames.minimalOffset (F := F) Y (StepCosts.torusSiteInFrame F F.top z)
    have hpt := TopLevelSites.period_top_of_extent (F := F) hn
    have hv (i : Fin 4) : (v i).natAbs ≤ TorusFields.supDist z o :=
      (TorusChain.natAbs_valMinAbs_sub_intCast_cast (hpt i).symm (z i) (o i)).le.trans
        (Finset.le_sup (f := fun i => ((z i - o i).valMinAbs).natAbs) (Finset.mem_univ i))
    obtain ⟨hp, _⟩ := LatticePaths.axisPath_spec v 1
    have hl : ((BlockAverages.axisPath v 1).length : ℝ) ≤ 4 * (TorusFields.supDist z o : ℝ) := by
      exact_mod_cast LatticePaths.length_axisPath_le_of_bounds v 1 hv
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hε)
    have hd (a : Fin 4 → ℤ) (ha : LatticePaths.BetweenOrigin v a) :
        TorusFields.supDist (o + TorusFields.siteOfInt a) o ≤ TorusFields.supDist z o := by
      rw [TorusFields.supDist_comm]
      refine TorusFields.supDist_add_siteOfInt_le o a (TorusFields.supDist z o) fun i => ?_
      have hi := ha i
      have := hv i; omega
    have cmp := BlockAverages.ChartCoordinates.pathHolonomy_comparison_of_offset_edges
      (TorusFields.readAtLevel F F.top W) (TorusFields.readAtLevel F F.top W') Y Y
      (P := LatticePaths.BetweenOrigin v) (ε := ε) (fun a i ha _ => by
        unfold Y
        rw [TopLevelSites.readAtLevel_torusSiteInFrame_add hn, TopLevelSites.readAtLevel_torusSiteInFrame_add hn]
        exact hclose (o + TorusFields.siteOfInt a, i) (hd a ha)) (BlockAverages.axisPath v 1) 0 hp
    rwa [BlockAverages.siteOfCoords_zero, add_zero] at cmp
  · intro ℓ N _ o W r s hbig hs hcold b hb1 hb2
    set F := TorusLumps.stepBlockFrame ℓ.side N with hF; have hn : ∀ i, F.extent i = N := fun _ => rfl
    have hpt := TopLevelSites.period_top_of_extent (F := F) hn
    set Y : F.Cell := StepCosts.torusSiteInFrame F F.top o with hY
    have hbox : ∀ h : Fin 4 → ℤ, BlockAverages.WithinRadius r h → TorusFields.supDist (o + TorusFields.siteOfInt h) o ≤ r := fun h hh => by
      rw [TorusFields.supDist_comm]; refine TorusFields.supDist_add_siteOfInt_le o h r fun i => ?_
      have := abs_le.1 (hh i); omega
    have hon : ∀ h : Fin 4 → ℤ, TorusLumps.toTorusSite N (Y + BlockAverages.siteOfCoords F.top h : F.Cell) = o + TorusFields.siteOfInt h := fun h => by
      rw [TopLevelSites.toTorusSite_add hpt, TopLevelSites.toTorusSite_torusSiteInFrame hpt, TopLevelSites.toTorusSite_siteOfCoords hpt]
    have key := ColdStepAtMirrorFrames.axialGauge_of_local_plaquettes F (TorusFields.readAtLevel F F.top W)
      Y s r (fun _ => hbig) hs (fun c i l hil h1 h2 h3 h4 => by
        rw [TopLevelSites.plaquetteDefect_readAtLevel_eq hpt, hon]
        have e : ∀ (h : Fin 4 → ℤ) (i : Fin 4), o + TorusFields.siteOfInt (h + Pi.single i 1) = o + TorusFields.siteOfInt h + TorusFields.unitStep N i := by
          intro h i; rw [TorusLumps.add_siteOfInt_add, TorusLumps.unitStep_eq_siteOfInt]
        refine hcold _ _ _ hil (hbox _ h1) ?_ ?_ ?_
        · rw [← e]; exact hbox _ h2
        · rw [← e]; exact hbox _ h3
        · rw [← e, ← e]; exact hbox _ h4)
    obtain ⟨h, hz, hle⟩ := TorusFields.exists_offset_of_supDist o b.1
    obtain ⟨h', hz', hle'⟩ := TorusFields.exists_offset_of_supDist o (b.1 + TorusFields.unitStep N b.2)
    rw [TorusFields.supDist_comm] at hb1 hb2
    have hh1 : BlockAverages.WithinRadius r h := fun i => by
      have := hle i
      exact abs_le.mpr (by omega)
    have he : h + Pi.single b.2 1 = h' := by
      refine TorusLumps.eq_of_siteOfInt_eq (n := N) (add_left_cancel (a := o) ?_) fun i => ?_
      · rw [TorusLumps.add_siteOfInt_add, ← TorusLumps.unitStep_eq_siteOfInt, ← hz, ← hz']
      · have hi := hle i; have hi' := hle' i
        rw [Pi.add_apply, abs_lt]; by_cases e : i = b.2
        · subst i; rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne e]; omega
    have hh2 : BlockAverages.WithinRadius r (h + Pi.single b.2 1) := by
      rw [he]; intro i; have := hle' i
      exact abs_le.mpr (by omega)
    have hk := key (h, b.2) ⟨hh1, hh2⟩
    have hg : ∀ z' : F.Cell, ColdStepAtMirrorFrames.axialGaugeHolonomy (TorusFields.readAtLevel F F.top W) Y z' = ResponseInTheExpansion.axialGaugeAt ℓ W o (TorusLumps.toTorusSite N z') := fun z' => by
      exact congrArg (ColdStepAtMirrorFrames.axialGaugeHolonomy (TorusFields.readAtLevel F F.top W) Y)
        (TopLevelSites.torusSiteInFrame_toTorusSite hpt z').symm
    have hgr : BlockAverages.gaugeTransform (ColdStepAtMirrorFrames.axialGaugeHolonomy (TorusFields.readAtLevel F F.top W) Y) (TorusFields.readAtLevel F F.top W) (Y + BlockAverages.siteOfCoords F.top h) b.2 =
        ResponseInTheExpansion.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W b := by
      have e2 : TorusLumps.toTorusSite N (Y + BlockAverages.siteOfCoords F.top h + BlockAverages.unitStep F.top b.2 : F.Cell) = TorusLumps.toTorusSite N (Y + BlockAverages.siteOfCoords F.top h : F.Cell) + TorusFields.unitStep N b.2 := by
        rw [TopLevelSites.toTorusSite_add hpt, TopLevelSites.toTorusSite_unitStep hpt]
      unfold BlockAverages.gaugeTransform ResponseInTheExpansion.gaugeTransform
      rw [hg, hg, e2, hon, ← hz, TopLevelSites.readAtLevel_torusSiteInFrame_add hn, ← hz]
    rwa [← hgr]
  · intro N _ W g B x μ ν h1 h2 h3 h4 hB ha
    set a : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions := fun b => LumpContours.minimalLog (ResponseInTheExpansion.gaugeTransform g W b) with hadef
    have defect (P : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions)
        (U : BlockAverages.UnitQuaternion) (hp : MomentLaw.plaquetteLogSize P x μ ν ≤ 1)
        (hu : U = BlockAverages.expUnit (P (x, μ)) * BlockAverages.expUnit (P (x + TorusFields.unitStep N μ, ν)) *
          (BlockAverages.expUnit (P (x + TorusFields.unitStep N ν, μ)))⁻¹ * (BlockAverages.expUnit (P (x, ν)))⁻¹) :
        ‖(U : ℍ[ℝ]) - 1 - ((ResponseInTheExpansion.lieFormCurl P (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
          3 * MomentLaw.plaquetteLogSize P x μ ν ^ 2 := by
      rw [hu]
      exact (ColdStepAtMirrorFrames.FourPlaquette.signed_four_exp_remainder_sum (P (x, μ))
        (P (x + TorusFields.unitStep N μ, ν)) (P (x + TorusFields.unitStep N ν, μ)) (P (x, ν)) hp).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    have f1 := defect B (TorusFields.holonomy W x μ ν) hB (by rw [TorusFields.holonomy, h1, h2, h3, h4])
    refine ⟨f1, ?_⟩
    have f2 := defect a (g x * TorusFields.holonomy W x μ ν * (g x)⁻¹) ha (by
      rw [← TorusFields.holonomy_gaugeTransform g W x μ ν]
      simp only [hadef, GaugeFixing.expUnit_minimalLog, TorusFields.holonomy,
        TorusFields.gaugeTransform, ResponseInTheExpansion.gaugeTransform])
    have f3 := norm_conj_sub_le (g x) (TorusFields.holonomy W x μ ν)
    set Q : ℍ[ℝ] := ((TorusFields.holonomy W x μ ν : BlockAverages.UnitQuaternion) : ℍ[ℝ]) with hQ
    set Q' : ℍ[ℝ] := ((g x * TorusFields.holonomy W x μ ν * (g x)⁻¹ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) with hQ'
    have e : ((ResponseInTheExpansion.lieFormCurl a (x, μ, ν) - ResponseInTheExpansion.lieFormCurl B (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ]) =
        (Q' - Q) - (Q' - 1 - ((ResponseInTheExpansion.lieFormCurl a (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])) +
          (Q - 1 - ((ResponseInTheExpansion.lieFormCurl B (x, μ, ν) : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])) := by
      push_cast; abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add f3 f2)) f1)
end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
open scoped Quaternion
noncomputable section
variable {N : ℕ}
def weightedBondSize [NeZero N] (o : TorusFields.TorusSite N) (v : ℝ) (c : TorusFields.TorusBond N) : ℝ :=
  (1 + (TorusFields.supDist c.1 o : ℝ)) * v
def plaquetteBonds [NeZero N] (x : TorusFields.TorusSite N) (μ ν : Fin 4) : List (TorusFields.TorusBond N) :=
  [(x, μ), (x + TorusFields.unitStep N μ, ν), (x + TorusFields.unitStep N ν, μ), (x, ν)]
structure IsNearReference [NeZero N] (o : TorusFields.TorusSite N) (D : ℕ) (W : TorusFields.TorusField N)
    (M F : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions) (e : TorusFields.TorusBond N → ℝ)
    (v ω κ : ℝ) : Prop where
  size_nonneg : ∀ c, 0 ≤ e c
  distFromOne_field_le : ∀ c : TorusFields.TorusBond N, TorusFields.supDist c.1 o ≤ D →
    ColdStepAtMirrorFrames.BlockOffsets.distFromOne (W c.1 c.2) ≤ κ * (weightedBondSize o v c + ω) + e c
  log_field_le : ∀ c : TorusFields.TorusBond N, TorusFields.supDist c.1 o ≤ D →
    ‖LumpContours.minimalLog (W c.1 c.2) - M c - F c‖ ≤ κ * (weightedBondSize o v c + ω + e c) ^ 2 + ω
  free_le : ∀ c, ‖F c‖ ≤ e c
  curl_le : ∀ (x : TorusFields.TorusSite N) (μ ν : Fin 4), μ < ν →
    ‖ResponseInTheExpansion.lieFormCurl M (x, μ, ν)‖ ≤ v / 16
def plaquetteSum [NeZero N] (e : TorusFields.TorusBond N → ℝ) (x : TorusFields.TorusSite N) (μ ν : Fin 4) : ℝ :=
  ((plaquetteBonds x μ ν).map e).sum
def curlOverReferenceStatement : Prop :=
  ∀ (P : TorusLumps.StepParameters) (N : ℕ) [NeZero N] (o : TorusFields.TorusSite N) (D : ℕ)
    (W : TorusFields.TorusField N) (M F : TorusFields.TorusBond N → BlockAverages.imaginaryQuaternions)
    (e : TorusFields.TorusBond N → ℝ) (v ω κ ε : ℝ), IsNearReference o D W M F e v ω κ → 1 ≤ κ → 0 ≤ v → 0 ≤ ω →
    0 ≤ ε → 2 * D + 2 < N → 10 ^ 4 * κ ^ 2 * ((D : ℝ) + 3) ^ 2 * (v + ω + ε) ≤ 1 →
    (∀ c : TorusFields.TorusBond N, TorusFields.supDist c.1 o ≤ D → e c ≤ ε) →
    (∀ (x : TorusFields.TorusSite N) (μ ν : Fin 4), μ < ν → TorusFields.supDist x o + 1 ≤ D →
      TorusFields.curvature W x μ ν ≤ v / 2 + 8 * ε + 5 * ω) ∧
    ∀ (x : TorusFields.TorusSite N) (μ ν : Fin 4), μ < ν → TorusFields.supDist x o + 3 ≤ D →
      ‖ResponseInTheExpansion.lieFormCurl (axialCoords P W o) (x, μ, ν) - ResponseInTheExpansion.lieFormCurl M (x, μ, ν) -
          ResponseInTheExpansion.lieFormCurl F (x, μ, ν)‖ ≤
        2 * 10 ^ 5 * κ ^ 2 * (((TorusFields.supDist x o : ℝ) + 2) * (v + ω + ε)) ^ 2 + 4 * ω

open scoped Classical
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
def freeImaginaryCoord (s : StepSettings.ChartSetting R n) (η : StepSettings.FreeCoords s.free)
    (b : TorusFields.TorusBond (n * R.params.side)) : BlockAverages.imaginaryQuaternions :=
  if hb : b ∈ s.free then ColdStepAtMirrorFrames.toImaginary (η ⟨b, hb⟩) else 0
def freeCoordSize (s : StepSettings.ChartSetting R n) (η : StepSettings.FreeCoords s.free)
    (b : TorusFields.TorusBond (n * R.params.side)) : ℝ :=
  if hb : b ∈ s.free then StepSettings.coordNorm (η ⟨b, hb⟩) else 0
structure FramesNearResponse (R : StepSettings.StepSetup) {n : ℕ} [NeZero n]
    (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions)
    (M : TorusFields.TorusBond (n * R.params.side) → BlockAverages.imaginaryQuaternions)
    (o : TorusFields.TorusSite (n * R.params.side)) (D : ℕ) (v ω κ : ℝ) : Prop where
  eq_zero_of_not_mem : ∀ b, b ∉ StepCosts.chartBonds R.params.side n → M b = 0
  frame_le : ∀ b ∈ StepCosts.chartBonds R.params.side n, TorusFields.supDist b.1 o ≤ D →
    ‖StepCosts.frameCoord R.params R.anchorRadius R.depth R.frameReach (expField 1 A) b +
        crossingComponent R.params A b - M b‖ ≤ κ * weightedBondSize o v b ^ 2 + ω
  response_le : ∀ b ∈ StepCosts.chartBonds R.params.side n, TorusFields.supDist b.1 o ≤ D →
    ‖M b - crossingComponent R.params A b‖ ≤ κ * weightedBondSize o v b
  crossing_le : ∀ b ∈ StepCosts.chartBonds R.params.side n, TorusFields.supDist b.1 o ≤ D →
    ‖crossingComponent R.params A b‖ ≤ κ * weightedBondSize o v b
  curl_le : ∀ (x : TorusFields.TorusSite (n * R.params.side)) (μ ν : Fin 4), μ < ν →
    ‖ResponseInTheExpansion.lieFormCurl M (x, μ, ν)‖ ≤ v / 16
def fineFieldOverCutTopStatement : Prop :=
  ∀ (R : StepSettings.StepSetup) (n : ℕ) [NeZero n] (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions)
    (M : TorusFields.TorusBond (n * R.params.side) → BlockAverages.imaginaryQuaternions)
    (o : TorusFields.TorusSite (n * R.params.side)) (D : ℕ)
    (v ω κ : ℝ), FramesNearResponse R A M o D v ω κ → 1 ≤ κ → 0 ≤ v → 0 ≤ ω →
    ω ≤ 1 / 64 → R.ballRadius ≤ 1 / 64 → κ * (((D : ℝ) + 1) * v) ≤ 1 / 64 →
    ∀ η : StepSettings.FreeCoords (coldSettingOver R (expField 1 A)).free,
      (∀ b, StepSettings.coordNorm (η b) ≤ R.ballRadius) →
      IsNearReference o D ((coldSettingOver R (expField 1 A)).field η) M
        (freeImaginaryCoord (coldSettingOver R (expField 1 A)) η) (freeCoordSize (coldSettingOver R (expField 1 A)) η)
        v ω (100 * κ ^ 2)
end

/-- The same scale and frame bounds control the fine field, drift and chord Hessian. -/
structure FrameWindowFacts {Λ : MomentParameters} (S : MomentPoint Λ) (d n : ℕ) [NeZero n]
    (V : TorusFields.TorusField n) (C : ℝ) : Prop where
  onParameters : (S.tower.stage (S.lastSeparated + d)).toStepSetup.OnParameters Λ.table Λ.floor
  nextLevel : S.lastSeparated + d + 1 ≤ S.data.windowLevel
  near : |S.coupling (S.lastSeparated + d) - S.scaleCoupling| ≤ C * Real.log S.scaleCoupling
  half : S.scaleCoupling / 2 ≤ (S.tower.stage (S.lastSeparated + d)).coupling
  upper : (S.tower.stage (S.lastSeparated + d)).coupling ≤ 2 * S.scaleCoupling
  block : TorusLumps.IsBlockTorusSide Λ.stepParams n
  sideFour : S.scaleCoupling ^ 4 ≤ (n : ℝ)
  cutoff : S.HasCutoffBounds (S.lastSeparated + d + 1) n V
  side : S.scaleCoupling ^ ((1 : ℝ) / 2) ≤ (n : ℝ)
  reach : 16 ≤ (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach
  room : 4 * (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach + 5 < n
  range : 1 ≤ S.rangeSq
  small : 64 * S.localCurvature (S.lastSeparated + d + 1) n V < Λ.table.threshold
  cold : TorusFields.IsCold Λ.table.threshold (expField 1 (S.cutoffLie (S.lastSeparated + d + 1) n V))
def framesNearResponseAt (Λ : MomentParameters) : Prop :=
  ∃ (κ X₀ C : ℝ), 1 ≤ κ ∧ 1 ≤ X₀ ∧ ∀ S : MomentPoint Λ, X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d < S.logIndex →
    n = S.levelSide (S.lastSeparated + d + 1) → ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)),
      S.IsGoodConfig (S.lastSeparated + d + 1) n V Y → FrameWindowFacts S d n V C ∧
      FramesNearResponse ((S.tower.stage (S.lastSeparated + d)).toStepSetup) (S.cutoffLie (S.lastSeparated + d + 1) n V)
        (ResponseInTheExpansion.responseOfLieForm Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
          (S.cutoffLie (S.lastSeparated + d + 1) n V))
        (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side))
        (2 * S.rangeSq + 6) (S.localCurvature (S.lastSeparated + d + 1) n V) (S.scaleCoupling ^ (-2 : ℝ)) κ
def framesNearResponseStatement : Prop := ForAllParameters framesNearResponseAt

open MeasureTheory TorusFields
open scoped Classical
private theorem exists_coupling_floor (K s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) : ∃ X₀ : ℝ, 1 ≤
    X₀ ∧ ∀ x xu : ℝ, X₀ ≤ x → x / 2 ≤ xu → xu ≤ 2 * x → 16 ≤ ⌈xu ^ ((1 : ℝ) / 100)⌉₊ / 2 ^ 11 ∧
    64 * x ^ (-(1 / 4) : ℝ) < s ∧ K * Real.exp (-(δ * ((⌈xu ^ ((1 : ℝ) / 100)⌉₊ / 2 ^ 11 : ℕ) : ℝ))) ≤
    x ^ (-2 : ℝ) ∧ ((4 * (⌈xu ^ ((1 : ℝ) / 100)⌉₊ / 2 ^ 11) + 5 : ℕ) : ℝ) < x ^ ((1 : ℝ) / 2) := by
  have hdecay := ResponseInTheExpansion.LocalChainFloorsAux.eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 100) hδ (by norm_num : (0 : ℝ) < 4096) K 2
  have hwidth := ResponseInTheExpansion.LocalChainFloorsAux.eventually_log_polynomial_le_rpow 1
    (by norm_num : (1 : ℝ) / 100 < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 10 16 0 0
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hdecay.and (hwidth.and
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 69632).and
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_lt_const (show 0 < s / 64 by positivity)))))
  refine ⟨max X 1, le_max_right _ _, fun x xu hx hxu hxu' => ?_⟩
  obtain ⟨hl, hw, hsize, hsmall⟩ := hX x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right X 1).trans hx)
  let r := ⌈xu ^ ((1 : ℝ) / 100)⌉₊; let m := r / 2 ^ 11
  have hu : 0 ≤ xu := by linarith
  have hlo : (TorusLumps.clusterRange x : ℝ) ≤ 2 * (r : ℝ) := by
    exact_mod_cast TorusLumps.clusterRange_le_two_mul_of_le_two_mul hx0.le hu (by linarith)
  have hhi : (r : ℝ) ≤ 2 * (TorusLumps.clusterRange x : ℝ) := by
    exact_mod_cast TorusLumps.clusterRange_le_two_mul_of_le_two_mul hu hx0.le hxu'
  have hlx : x ^ ((1 : ℝ) / 100) ≤ (TorusLumps.clusterRange x : ℝ) := Nat.le_ceil _
  have hhx := TorusLumps.clusterRange_le_two_mul_rpow_hundredth ((le_max_right X 1).trans hx)
  have hdiv : (r : ℝ) ≤ 2048 * (m : ℝ) + 2047 := by exact_mod_cast (show r ≤ 2048 * (r / 2048) + 2047 by omega)
  have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.div_le_self r (2 ^ 11)
  refine ⟨?_, by linarith, ?_, ?_⟩
  · exact_mod_cast (show (16 : ℝ) ≤ (m : ℝ) by linarith)
  · apply hl (m : ℝ); linarith
  · change ((4 * m + 5 : ℕ) : ℝ) < x ^ ((1 : ℝ) / 2); push_cast; linarith
private theorem weightedFormSize_le {n : ℕ} [NeZero n] {κ S₂ v : ℝ} (hκ : 0 < κ) (hS₂ : 0 ≤ S₂) (hv : 0 ≤ v)
    (hsum : ∀ y : TorusSite n, ∑ x : TorusSite n, Real.exp (-(κ / 2 * TorusFields.supDist y x)) ≤ S₂)
    (A : TorusBond n → BlockAverages.imaginaryQuaternions) (o' Y : TorusSite n)
    (hA : ∀ c : TorusBond n, ‖A c‖ ≤ 4 * ((TorusFields.supDist c.1 o' : ℝ) + 1) * v) :
    weightedFormSize κ Y A ≤ 16 * (1 + 2 / κ) * S₂ * ((1 + (TorusFields.supDist Y o' : ℝ)) * v) := by
  have hterm (c : TorusBond n) : Real.exp (-(κ * (TorusFields.supDist Y c.1 : ℝ))) * ‖A c‖ ≤ 4 *
    (1 + 2 / κ) * ((1 + (TorusFields.supDist Y o' : ℝ)) * v) * Real.exp (-(κ / 2 * TorusFields.supDist Y c.1)) := by
    let t := (TorusFields.supDist Y c.1 : ℝ)
    let D := (TorusFields.supDist Y o' : ℝ)
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have h1 : (TorusFields.supDist c.1 o' : ℝ) ≤ t + D := by
      dsimp only [t, D]; exact_mod_cast TorusFields.supDist_triangle_left c.1 Y o'
    have h2 : ‖A c‖ ≤ 4 * ((1 + t) * (1 + D)) * v := (hA c).trans (by
      have : (TorusFields.supDist c.1 o' : ℝ) + 1 ≤ (1 + t) * (1 + D) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hv])
    have h3 := ExponentialPowerBounds.one_add_le_mul_exp_div hκ (by norm_num : (0 : ℝ) < 2) ht0
    have hE : Real.exp (-(κ * t)) * Real.exp (κ / 2 * t) = Real.exp (-(κ / 2 * t)) := by
      rw [← Real.exp_add, show -(κ * t) + κ / 2 * t = -(κ / 2 * t) by ring]
    calc Real.exp (-(κ * t)) * ‖A c‖
        ≤ Real.exp (-(κ * t)) * (4 * (((1 + 2 / κ) * Real.exp (κ / 2 * t)) * (1 + D)) * v) :=
          mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (Real.exp_pos _).le
      _ = 4 * (1 + 2 / κ) * ((1 + D) * v) * (Real.exp (-(κ * t)) * Real.exp (κ / 2 * t)) := by ring
      _ = _ := by rw [hE]
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_; rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← Finset.mul_sum]
  push_cast; rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hsum Y) (by positivity)).trans_eq ?_; ring
private theorem curlNorm_pushColours_le {Λ : MomentParameters} (hC : responseContractionAt Λ)
    (hL1 : 1 ≤ Λ.stepParams.side) (hrate : 0 ≤ Λ.stepParams.weightRate) (u n : ℕ) [NeZero n]
    (h64 : 64 ≤ n) (X : ColourForm n) (B : ℝ) (hB : 0 ≤ B) (hX : ∀ p : WeightedResponses.OrientedPlaquette n,
    curlNorm X p.1 ≤ B) (p : WeightedResponses.OrientedPlaquette (n * Λ.stepParams.side)) :
    curlNorm (pushColours Λ.table.coupling Λ.table.ρA Λ.stepParams.side u X) p.1 ≤ B / 1024 := by
  obtain ⟨Cw, hCw, hθ, hc⟩ := hC
  have hLr : (1 : ℝ) ≤ (Λ.stepParams.side : ℝ) := by exact_mod_cast hL1
  have hθ0 : 0 ≤ Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have h4 : curlNorm (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side u X) p.1 ≤
      Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) * B := by
    simpa only [one_mul] using hc.pointwise hθ0 u n h64 (fun _ => one_pos) (fun _ => one_pos)
      (isSlowlyVaryingPair_one (div_nonneg hrate (by norm_num))) X hB
      (fun q => by simpa only [one_mul] using hX q) p
  have hLq : (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLr (by norm_num)
  have h5 : Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 1024 :=
    hθ.trans ((mul_le_of_le_one_right (by positivity) hLq).trans_eq (by norm_num))
  exact (h4.trans (mul_le_mul_of_nonneg_right h5 hB)).trans_eq (by ring)
theorem framesNearResponse_holds (hCut : goodConfigCutoffStatement) (hCon : ForAllParameters responseContractionAt)
    (hWin : scaleWindowStatement) (hFr : frameOverCutTopStatement) : framesNearResponseStatement := by
  unfold goodConfigCutoffStatement ForAllPoints at hCut
  unfold scaleWindowStatement ForAllPoints at hWin
  show ForAllParameters framesNearResponseAt
  have law := ForAllParameters.inter hCut (ForAllParameters.inter hWin hCon)
  refine (ForAllParameters.inter ForAllParameters.cold_regime law).mono_on fun Λ hΛ hAll => ?_
  have hf := hΛ.table
  obtain ⟨⟨cn, nss, ⟨-, -, e_ρ, -, -, -, -, hholds⟩, -⟩,
    ⟨Cc, cc, Xc, hcc, hyc, hC⟩, ⟨Cv, cv, Xw, hcv, hyw, hW⟩, hcon⟩ := hAll
  have hodd : Odd Λ.stepParams.side := hf.L_odd
  obtain ⟨K, hK0, hK⟩ := hFr Λ.stepParams cn (hf.a_ge : 1 ≤ Λ.stepParams.coupling) hodd hholds
  have hδ₁ : 0 < cn.δ₁ := hholds.positivity.1; have hcl := hholds.classical.1
  obtain ⟨S₂, hS₂p, hS₂⟩ := SlopeCoefficient.expDecayTorusSumBounded_proof (cn.δ₁ / 2 / 2) (by positivity)
  obtain ⟨X₁, hX₁, hfl⟩ := exists_coupling_floor K (min cn.s₀ Λ.table.threshold) cn.δ₂
    (lt_min hcl.2.2.1 hf.σ_pos) hcl.2.2.2.1
  obtain ⟨Ks, hKsd⟩ : ∃ Ks : ℝ, Ks = 16 * (1 + 2 / (cn.δ₁ / 2)) * S₂ := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by rw [hKsd]; positivity
  refine ⟨1 + 12 + K * (3 * Ks) ^ 2 + K * (3 * Ks), max (max Xc Xw) X₁, Cv 0, by
      have h1 : 0 ≤ K * (3 * Ks) ^ 2 := by positivity
      have h2 : 0 ≤ K * (3 * Ks) := by positivity
      linarith, ?_, fun S hx d n _ hd hn V Y hg => ?_⟩
  · exact hX₁.trans (le_max_right _ _)
  obtain ⟨⟨hxc, hxw⟩, hx1⟩ := (max_le_iff.mp hx).imp max_le_iff.mp id
  have hxpos : 0 < S.scaleCoupling := by linarith
  obtain ⟨-, -, hlog, w6, w7⟩ := hW S hxw; obtain ⟨hu1, -⟩ := w7 (S.lastSeparated + d) (by omega) (by omega)
  obtain ⟨-, hu2⟩ := w7 (S.lastSeparated + d + 1) (by omega) (by omega)
  have hK' : S.lastSeparated + d ≤ S.data.windowLevel := by omega
  have hz := S.storedStageOnFlow hK'
  have hRt : (S.tower.stage (S.lastSeparated + d)).depth = S.lastSeparated + d := hz.depth_eq
  have hRx : (S.tower.stage (S.lastSeparated + d)).coupling = S.coupling (S.lastSeparated + d) := hz.coupling_eq
  have hOn := hz.onFamily.onFamily
  have hρA : (S.tower.stage (S.lastSeparated + d)).anchorRadius = Λ.table.ρA := hOn.anchorRadius_eq
  have hρc : (S.tower.stage (S.lastSeparated + d)).anchorRadius = cn.ρA := hρA.trans e_ρ.symm
  have hua := abs_le.1 (hu1.trans hlog)
  obtain ⟨f1, f2, f3, f4⟩ := hfl S.scaleCoupling (S.coupling (S.lastSeparated + d)) hx1
    (by linarith [hua.1]) (by linarith [hua.2])
  have hm₀ : (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach =
      ⌈S.coupling (S.lastSeparated + d) ^ ((1 : ℝ) / 100)⌉₊ / 2 ^ 11 := by
    show TorusLumps.clusterRange (S.tower.stage (S.lastSeparated + d)).coupling / 2 ^ 11 = _
    rw [hRx]; rfl
  rw [← hm₀] at f1 f3 f4
  have hfour : S.scaleCoupling ^ 4 ≤ (n : ℝ) := hn.symm ▸ hu2
  have hnbig : S.scaleCoupling ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
    refine le_trans ?_ hfour
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (hX₁.trans hx1) (by norm_num)
  have hbig : 4 * (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach + 5 < n := by
    have : ((4 * (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach + 5 : ℕ) : ℝ) < (n : ℝ) :=
      f4.trans_le hnbig
    exact_mod_cast this
  have h64 : 64 ≤ n := by omega
  have cut := hC S hxc (S.lastSeparated + d + 1) (by omega) (by omega) n hn V Y hg; have c3 := cut.2.2.1
  have hv0 : 0 ≤ S.localCurvature (S.lastSeparated + d + 1) n V := Real.iSup_nonneg fun p => norm_nonneg _
  have hm1 : 1 ≤ S.rangeSq := Nat.one_le_pow 2 S.range (TorusLumps.clusterRange_pos_of_pos hxpos)
  obtain ⟨o', ho'⟩ : ∃ o' : TorusSite n, o' = S.originSite (S.lastSeparated + d + 1) n := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : TorusBond n → BlockAverages.imaginaryQuaternions,
      A = S.cutoffLie (S.lastSeparated + d + 1) n V := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ, v = S.localCurvature (S.lastSeparated + d + 1) n V := ⟨_, rfl⟩
  have hA (c : TorusBond n) : ‖A c‖ ≤ 4 * ((TorusFields.supDist c.1 o' : ℝ) + 1) * v := by
    rw [hAd, ho', hvd]; exact (CutoffProfile.norm_cutoffCoords_bounds Λ.stepParams V _ hm1 hv0 cut.1 c).1
  have hv0' : 0 ≤ v := by rw [hvd]; exact hv0
  have hvs' : v ≤ S.scaleCoupling ^ (-(1 / 4) : ℝ) := by rw [hvd]; exact hg.curvature_le
  obtain ⟨hs, hs'⟩ := lt_min_iff.mp
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvs' (by norm_num : (0 : ℝ) ≤ 64)) f2)
  rw [hvd] at hs'
  refine ⟨⟨hOn, by omega, hu1, hRx.symm ▸ (by linarith [hua.1]), hRx.symm ▸ (by linarith [hua.2]),
    hn.symm ▸ S.blockSide_of_lt (u := S.lastSeparated + d + 1) (by omega), hfour, cut, hnbig, f1, hbig, hm1, hs', fun x μ ν h => ?_⟩, ?_⟩
  · exact (c3 1 zero_le_one le_rfl x μ ν h).trans_lt hs'

  have hcold : ∀ u' : ℝ, 0 ≤ u' → u' ≤ 1 → IsCold cn.s₀ (expField u' A) := fun u' a b x μ ν h => by
    have := c3 u' a b x μ ν h; rw [← hAd, ← hvd] at this; exact this.trans_lt hs
  obtain ⟨r1, r2⟩ := hK (S.tower.stage (S.lastSeparated + d)).depth
    (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach n A f1 hbig h64 hcold
  have hsz (Yb : TorusSite n) : weightedFormSize (cn.δ₁ / 2) Yb A ≤ Ks * ((1 + (TorusFields.supDist Yb o' : ℝ)) * v) :=
    hKsd.symm ▸ weightedFormSize_le (by positivity) hS₂p.le hv0' (fun y => hS₂ n y) A o' Yb hA
  have hdist (b : TorusBond (n * Λ.stepParams.side)) :
      (1 + (TorusFields.supDist (TorusLumps.parentBlock Λ.stepParams.side b.1) o' : ℝ)) ≤
      3 * (1 + (TorusFields.supDist b.1 (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) : ℝ)) := by
    have t2 := TorusBalls.supDist_parentBlock_le_div_add_one Λ.stepParams.side b.1
      (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side))
    rw [S.parentBlock_originSite hodd (S.lastSeparated + d) n, ← ho'] at t2
    have t4 := Nat.div_le_self (TorusFields.supDist b.1 (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)))
      Λ.stepParams.side
    have t5 : TorusFields.supDist (TorusLumps.parentBlock Λ.stepParams.side b.1) o' ≤
        TorusFields.supDist b.1 (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) + 2 := by omega
    suffices t6 : (TorusFields.supDist (TorusLumps.parentBlock Λ.stepParams.side b.1) o' : ℝ) ≤
        (TorusFields.supDist b.1 (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) : ℝ) + 2 by linarith
    · exact_mod_cast t5
  have hsize3 (b : TorusBond (n * Λ.stepParams.side)) :
      weightedFormSize (cn.δ₁ / 2) (TorusLumps.parentBlock Λ.stepParams.side b.1) A ≤
      3 * Ks * weightedBondSize (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) v b := by
    refine (hsz _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdist b) hv0') hKs0
    unfold weightedBondSize
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hsize0 (b : TorusBond (n * Λ.stepParams.side)) :
      0 ≤ weightedFormSize (cn.δ₁ / 2) (TorusLumps.parentBlock Λ.stepParams.side b.1) A :=
    Finset.sum_nonneg fun c _ => by positivity
  have hT0 (b : TorusBond (n * Λ.stepParams.side)) :
      0 ≤ weightedBondSize (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) v b := by
    unfold weightedBondSize; positivity
  have hcross (b : TorusBond (n * Λ.stepParams.side)) : ‖crossingComponent Λ.stepParams A b‖ ≤
      12 * weightedBondSize (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) v b := by
    unfold crossingComponent; split_ifs with h
    · refine (hA _).trans ?_
      unfold weightedBondSize; linarith only [mul_le_mul_of_nonneg_right (hdist b) hv0']
    · rw [norm_zero]; linarith [hT0 b]
  have hMe : ResponseInTheExpansion.responseOfLieForm Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side
      (S.lastSeparated + d) A = ResponseInTheExpansion.responseOfLieForm Λ.stepParams.coupling cn.ρA Λ.stepParams.side
        (S.tower.stage (S.lastSeparated + d)).depth A := by rw [hRt, e_ρ]
  rw [← hAd, ← hvd]; obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = K * (3 * Ks) := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = K * (3 * Ks) ^ 2 := ⟨_, rfl⟩
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hκ₂0 : 0 ≤ κ₂ := by rw [hκ₂]; positivity
  rw [← hκ₁, ← hκ₂]; refine ⟨?_, @fun b hb _ => ?_, @fun b hb _ => ?_, ?_, @fun x μ ν hμν => ?_⟩
  · exact fun b hb => hMe.symm ▸ r1 b hb
  · have hρs : (S.tower.stage (S.lastSeparated + d)).toStepSetup.anchorRadius = cn.ρA := hρc
    rw [hMe, hρs]; refine (r2 b hb).1.trans (add_le_add ?_ f3)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsize0 b) (hsize3 b) 2) hK0).trans ?_
    rw [mul_pow, ← mul_assoc, ← hκ₂]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine hMe.symm ▸ (r2 b hb).2.trans ?_; refine (mul_le_mul_of_nonneg_left (hsize3 b) hK0).trans ?_
    rw [← mul_assoc, ← hκ₁]; exact mul_le_mul_of_nonneg_right (by linarith) (hT0 b)
  · exact fun b _ _ => (hcross b).trans (mul_le_mul_of_nonneg_right (by linarith) (hT0 b))
  · have hL1 : 1 ≤ Λ.stepParams.side := hf.L_odd.pos
    have hrate : 0 ≤ Λ.stepParams.weightRate := div_nonneg hf.rt_pos.le (by norm_num)
    have hc2 (p : WeightedResponses.OrientedPlaquette n) : curlNorm (toColourForm A) p.1 ≤ 60 * v := by
      rw [hAd, hvd]; exact cut.2.1 p
    have h1 := curlNorm_pushColours_le hcon hL1 hrate (S.lastSeparated + d) n h64 (toColourForm A) (60 * v)
      (by positivity) hc2 ⟨(x, μ, ν), hμν⟩
    have h2 := pushColours_toColourForm Λ.stepParams.side n Λ.table.coupling Λ.table.ρA (S.lastSeparated + d) A
    rw [h2, curlNorm_toColourForm] at h1; exact le_trans h1 (by linarith)
open ProbabilityTheory Filter TorusLumps TorusBlocks RenormalizationStepParameters StepSettings
  StepFloors ResponseInTheExpansion WeightedResponses ColdStepAtMirrorFrames ClusterExpansionOfAStep
namespace MeanForgetting
private theorem eventually_window_numbers (c ch Y : ℝ) (hc : 0 < c) (hch : 0 < ch) : ∃ X : ℝ, ∀ x, X ≤
    x → 1 ≤ x ∧ (2 : ℝ) ^ 13 ≤ x ^ ((1 : ℝ) / 100) ∧ 33 * (4 * x ^ ((1 : ℝ) / 50)) ≤ 7 * ch *
    (x / 2) ∧ x ^ ((1 : ℝ) / 200) + 3 ≤ c * x ^ ((1 : ℝ) / 50) ∧ 32 * x ^ ((1 : ℝ) / 50) ≤ x ^ 4 ∧ Y ≤ x / 2 := by
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (2 * Y),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop ((2 : ℝ) ^ 13),
    LocalChainFloorsAux.eventually_mul_rpow_le_mul_rpow (by norm_num : (1 : ℝ) / 50 < 1) 132
      (by positivity : 0 < 7 * ch / 2),
    LocalChainFloorsAux.eventually_mul_rpow_le_mul_rpow (by norm_num : (1 : ℝ) / 200 < 1 / 50) 1
      (by positivity : 0 < c / 2),
    LocalChainFloorsAux.eventually_mul_rpow_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 50) 3
      (by positivity : 0 < c / 2),
    LocalChainFloorsAux.eventually_mul_rpow_le_rpow (by norm_num : (1 : ℝ) / 50 < 4) 32] with x hx hy h13 hch' hc1 hc2 h32
  simp only [pow_one, Real.rpow_one, Real.rpow_zero, one_mul, mul_one] at hch' hc1 hc2
  refine ⟨hx, h13, by linarith, by linarith, ?_, by linarith⟩; simpa only [Real.rpow_ofNat] using h32
private theorem room_in_block {L m : ℕ} (hL : 2 ^ 40 ≤ L) (hm : 2 ^ 26 ≤ m) : 8 * m + L + 1 + L ≤ L * (m / 8) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hL
  have h1 : 8 * (m / 8) ≤ m := Nat.mul_div_le m 8; have h2 : m < 8 * (m / 8) + 8 := by omega
  obtain ⟨b, hb⟩ : ∃ b, m / 8 = 3 + b := ⟨m / 8 - 3, by omega⟩
  rw [hb] at h1 h2 ⊢; nlinarith [Nat.zero_le (a * b)]
private theorem clusterRange_bounds {x y : ℝ} (hx1 : 1 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ 2 * x) (h13 : (2 : ℝ) ^ 13 ≤ x ^ ((1 : ℝ) / 100)) :
    2 ^ 13 ≤ clusterRange x ∧ clusterRange y ≤ 2 * clusterRange x ∧ x ^ ((1 : ℝ) / 50) ≤ ((clusterRange x ^ 2 : ℕ) : ℝ) ∧
      ((clusterRange x ^ 2 : ℕ) : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 50) ∧ 2 ^ 12 * clusterRange y ≤ clusterRange x ^ 2 := by
  have hx := zero_le_one.trans hx1
  have hp : 0 ≤ x ^ ((1 : ℝ) / 100) := by positivity
  have hrge : x ^ ((1 : ℝ) / 100) ≤ (clusterRange x : ℝ) := Nat.le_ceil _
  have hr13 : 2 ^ 13 ≤ clusterRange x := by exact_mod_cast (h13.trans hrge : (2 : ℝ) ^ 13 ≤ (clusterRange x : ℝ))
  have hyr := TorusLumps.clusterRange_le_two_mul_of_le_two_mul hy0 hx hy; refine ⟨hr13, hyr, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow]
    convert pow_le_pow_left₀ hp hrge 2 using 1
    rw [← Real.rpow_mul_natCast hx]; norm_num
  · rw [Nat.cast_pow]
    convert TorusLumps.clusterRange_pow_le hx1 2 using 1 <;> norm_num
  · rw [sq]; refine (Nat.mul_le_mul_left _ hyr).trans ?_
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hr13
end MeanForgetting
open MeanForgetting in
theorem goodStateMeanForgets (hA : forgetsRotatedFieldStatement) (hFrames : framesNearResponseStatement)
    (hHull : CoarseHullIsHullState) : goodStateMeanForgetsStatement := by
  have hR : HoldsAtAdmissibleParameters forgetsRotatedFieldAt := by
    obtain ⟨r, hr, h⟩ := hA; refine fun _ _ => ⟨0, r, hr, fun _ _ _ T _ _ hD ht => ?_⟩
    obtain ⟨y₀, hy⟩ := h T hD ht; exact ⟨y₀, fun y hY _ _ => hy y hY⟩
  unfold goodStateMeanForgetsStatement ForAllPoints
  unfold framesNearResponseStatement at hFrames
  refine (ForAllParameters.inter hFrames (ForAllParameters.of_admissible hR)).mono_on ?_
  rintro Λ hΛ ⟨⟨_, X₁, _, _, _, Q₁⟩, G⟩
  have hD := hΛ.table; have hfit := hD.fits Λ.floor hΛ.floor
  have hrtpos := hD.rt_pos
  obtain ⟨X₃, hX₃⟩ := eventually_window_numbers (min (Λ.table.rt / 16) 1) Λ.table.gasRate (200 * Λ.table.B)
    (lt_min (by positivity) one_pos) (StepFloors.gasRate_pos hD)
  refine ⟨fun _ => 0, 1, max X₁ (max X₃ Λ.floor), one_pos,
    (le_max_right _ _).trans (le_max_right _ _), fun S => ?_⟩
  rintro hX dd n _ hdd hn V Y ω hgood ⟨hpos, bad, Yt, hY⟩ f M hf
  obtain ⟨hxX₁, hxX₃, _⟩ := (max_le_iff.mp hX).imp id max_le_iff.mp
  have facts := (Q₁ S hxX₁ dd n hdd hn V Y hgood).1
  obtain ⟨hx1, hr13, h33, hexp, h32, hYx⟩ := hX₃ S.scaleCoupling hxX₃
  have hstand := S.storedStageOnFlow (Nat.le_of_succ_le facts.nextLevel)
  have hmv : |(S.tower.stage (S.lastSeparated + dd)).toStepSetup.nextCoupling - (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling|
      ≤ 2 * Λ.table.B := hstand.onFamily.abs_sub_le
  have hRlo : S.scaleCoupling / 2 ≤ (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling := facts.half
  have hF := S.wellPosed _ (Nat.le_of_succ_le facts.nextLevel)
  have hxx : (S.tower.stage (S.lastSeparated + dd)).toStepSetup.nextCoupling ≤ 1.01 * (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling := by
    have := (abs_le.mp hmv).2
    linarith [(show 2 * Λ.table.B ≤ 0.01 * (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling by linarith)]
  have hRx0 : 0 ≤ (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling := by linarith
  have hLge : 2 ^ 40 ≤ Λ.stepParams.side := hD.L_ge
  obtain ⟨hr13'', _, hmge', hmle', hrm'⟩ := clusterRange_bounds hx1 hRx0 facts.upper hr13
  have hr13' : 2 ^ 13 ≤ S.range := hr13''
  have hmge : S.scaleCoupling ^ ((1 : ℝ) / 50) ≤ (S.rangeSq : ℝ) := hmge'
  have hmle : (S.rangeSq : ℝ) ≤ 4 * S.scaleCoupling ^ ((1 : ℝ) / 50) := hmle'
  have hrm : 2 ^ 12 * (S.tower.stage (S.lastSeparated + dd)).toStepSetup.range ≤ S.rangeSq := hrm'
  have hmn : 8 * S.rangeSq ≤ n := by
    suffices h : (8 * (S.rangeSq : ℝ)) ≤ (n : ℝ) by exact_mod_cast h
    linarith only [hmle, h32, facts.sideFour]
  have hull : IsHullState Λ.stepParams (S.tower.stage (S.lastSeparated + dd)).toStepSetup.nextRange V Y := by
    change Y = _ at hY
    rw [hY]; exact hHull _ hfit _ _ hF.range_le hF.nextRange_ge n facts.block.1 V bad Yt
  have hdis : Disjoint Y (supBall (S.originSite (S.lastSeparated + dd + 1) n) S.rangeSq) := by
    refine Finset.disjoint_of_subset_right (fun z hz => ?_) hgood.disjoint_lumps
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨h1, h2.trans (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ S.rangeSq)])⟩
  obtain ⟨g₀, hbase, hg₀⟩ := facts.cutoff.2.2.2
  have hlift : TorusLumps.blockConstantGauge Λ.stepParams.side g₀ 0 = 1 := by
    change g₀ (parentBlock Λ.stepParams.side (S.originSite (S.lastSeparated + dd) (n * Λ.stepParams.side))) = 1
    rwa [S.parentBlock_originSite hfit.L_odd]
  have hA' : ∀ z ∈ supBall (S.originSite (S.lastSeparated + dd) (n * Λ.stepParams.side)) (8 * S.rangeSq),
      TorusFields.supDist z (fineSite Λ.stepParams.side (S.originSite (S.lastSeparated + dd + 1) n) 0 0) + 1 + Λ.stepParams.side
        ≤ Λ.stepParams.side * (S.rangeSq / 8) := fun z hz => by
    have h1 : TorusFields.supDist z (S.originSite (S.lastSeparated + dd) (n * Λ.stepParams.side)) ≤ 8 * S.rangeSq := by
      exact_mod_cast (Finset.mem_filter.mp hz).2
    have h3 := supDist_triangle z (S.originSite (S.lastSeparated + dd) (n * Λ.stepParams.side))
      (fineSite Λ.stepParams.side (S.originSite (S.lastSeparated + dd + 1) n) 0 0)
    have h4 : 2 ^ 26 ≤ S.rangeSq := le_of_eq_of_le (b := (2 ^ 13) ^ 2) (by norm_num) (Nat.pow_le_pow_left hr13' 2)
    have h5 := room_in_block hLge h4
    have h6 : TorusFields.supDist (S.originSite (S.lastSeparated + dd) (n * Λ.stepParams.side))
        (fineSite Λ.stepParams.side (S.originSite (S.lastSeparated + dd + 1) n) 0 0) ≤ Λ.stepParams.side :=
      by
        apply BlockPlaces.sameParent_supDist_le
        rw [S.parentBlock_originSite hfit.L_odd, BlockOffsets.parentBlock_fineSite_zero hfit.L_odd _
          (BlockAverages.centredCube_origin hfit.L_odd.pos)]
    omega
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf.abs_le (trivialField _) ∅)
  have hmain := G (S.tower.stage (S.lastSeparated + dd)).toStepSetup facts.onParameters hF hxx n S.rangeSq V
    (S.smoothedField (S.lastSeparated + dd + 1) n V) ⟨Y, ω⟩ (S.originSite (S.lastSeparated + dd + 1) n) g₀ facts.block hull hpos hrm hmn
    hdis facts.cold hlift hg₀ _ M f hA' hf
  refine hmain.trans ?_
  have hrL : 1 ≤ (S.tower.stage (S.lastSeparated + dd)).toStepSetup.range := by
    have := hF.range_ge_base; omega
  have hm₀r : (S.tower.stage (S.lastSeparated + dd)).toStepSetup.frameReach ≤ (S.tower.stage (S.lastSeparated + dd)).toStepSetup.range :=
    Nat.div_le_self _ _
  have hx33 : 33 * (S.rangeSq : ℝ) ≤ 7 * Λ.table.gasRate * (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling := by
    have h1 : 7 * Λ.table.gasRate * (S.scaleCoupling / 2) ≤ 7 * Λ.table.gasRate * (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling :=
      mul_le_mul_of_nonneg_left hRlo (mul_nonneg (by norm_num) (StepFloors.gasRate_pos hD).le)
    linarith
  have he := ResponseInTheExpansion.ReflectedStep.errorTerms_le (B := M) (rt := Λ.table.rt) (ch := Λ.table.gasRate) (x := (S.tower.stage (S.lastSeparated + dd)).toStepSetup.coupling)
    (c := min (Λ.table.rt / 16) 1) hM0 (min_le_right _ _) (lt_min (by positivity) one_pos) (min_le_left _ _) hrm hrL hm₀r
    (ResponseInTheExpansion.ReflectedStep.card_blocksNearFreeCores_le hfit.L_odd (S.tower.stage (S.lastSeparated + dd)).toStepSetup.range S.rangeSq
      (S.originSite (S.lastSeparated + dd + 1) n)) hx33
  have hδ : S.scaleCoupling ^ ((1 : ℝ) / 200) + 3 ≤ min (Λ.table.rt / 16) 1 * (S.rangeSq : ℝ) :=
    hexp.trans (mul_le_mul_of_nonneg_left hmge (lt_min (by positivity) one_pos).le)
  refine he.trans ?_; rw [mul_comm (4 : ℝ) M, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM0
  refine (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Real.exp 3 by
    linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
end YangMills.Construction.MomentLaw
