import YangMills.Moments.Correlations.CurlOverAReference

namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps ResponseInTheExpansion
namespace CutoffCurlSteps
section Forms
variable {m : ℕ}
theorem norm_lieFormCurl_le_logSize (A : TorusBond m → BlockAverages.imaginaryQuaternions) (x : TorusSite m) (μ ν : Fin 4) :
    ‖lieFormCurl A (x, μ, ν)‖ ≤ plaquetteLogSize A x μ ν := by
  unfold lieFormCurl plaquetteLogSize
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
theorem plaquetteSum_eq_four (e : TorusBond m → ℝ) (x : TorusSite m) (μ ν : Fin 4) [NeZero m] :
    plaquetteSum e x μ ν = e (x, μ) + e (x + TorusFields.unitStep m μ, ν) + e (x + TorusFields.unitStep m ν, μ) + e (x, ν) := by
  simp [plaquetteSum, plaquetteBonds]; ring
end Forms
end CutoffCurlSteps

open LumpContours TorusFields ResponseInTheExpansion TopLevelSites
open ColdStepAtMirrorFrames.BlockOffsets ColdStepAtMirrorFrames.SmallUnits
namespace CurlOverReference
variable {N : ℕ} [NeZero N]
private theorem mul_le_sq_mul {κ z : ℝ} (hκ : 1 ≤ κ) (hz : 0 ≤ z) : κ * z ≤ κ ^ 2 * z :=
  mul_le_mul_of_nonneg_right (show κ ≤ κ ^ 2 by nlinarith) hz
private theorem plaquetteBond_dist {x : TorusSite N} {μ ν : Fin 4} {c : TorusBond N} (o : TorusSite N)
    (hc : c ∈ plaquetteBonds x μ ν) : TorusFields.supDist c.1 o ≤ TorusFields.supDist x o + 1 := by
  simp only [plaquetteBonds, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact Nat.le_succ _
  · exact BoxGaussian.supDist_add_unitStep_le_succ x o μ
  · exact BoxGaussian.supDist_add_unitStep_le_succ x o ν
  · exact Nat.le_succ _
private theorem plaquetteLogSize_le (U : TorusBond N → BlockAverages.imaginaryQuaternions) (x : TorusSite N)
    (μ ν : Fin 4) {a : ℝ} (h : ∀ b ∈ plaquetteBonds x μ ν, ‖U b‖ ≤ a) : plaquetteLogSize U x μ ν ≤ 4 * a := by
  unfold plaquetteLogSize
  linarith only [h (x, μ) (by simp [plaquetteBonds]), h (x + unitStep N μ, ν) (by simp [plaquetteBonds]),
    h (x + unitStep N ν, μ) (by simp [plaquetteBonds]), h (x, ν) (by simp [plaquetteBonds])]
private theorem plaquetteLogSize_of_dist (U : TorusBond N → BlockAverages.UnitQuaternion)
    (x : TorusSite N) (μ ν : Fin 4) {a : ℝ} (h : ∀ b ∈ plaquetteBonds x μ ν, distFromOne (U b) ≤ a) :
    plaquetteLogSize (fun b => minimalLog (U b)) x μ ν ≤ 8 * a := by
  refine (plaquetteLogSize_le _ x μ ν (a := 2 * a) fun c hc =>
    (LogarithmOneStep.norm_minimalLog_le_two_mul (U c)).trans
      (mul_le_mul_of_nonneg_left (h c hc) (by norm_num))).trans_eq ?_
  ring

private theorem link_bounds (o : TorusSite N) {D : ℕ} {W : TorusField N}
    {M F : TorusBond N → BlockAverages.imaginaryQuaternions} {e : TorusBond N → ℝ}
    {v ω κ ε : ℝ} (hR : IsNearReference o D W M F e v ω κ) (hκ : 1 ≤ κ) (hv : 0 ≤ v) (hω : 0 ≤ ω) (hε : 0 ≤ ε)
    (he : ∀ c : TorusBond N, TorusFields.supDist c.1 o ≤ D → e c ≤ ε)
    (d : ℕ) (hd : d + 1 ≤ D) (c : TorusBond N) (hc : TorusFields.supDist c.1 o ≤ d + 1) :
    let Z := ((d : ℝ) + 2) * (v + ω + ε)
    distFromOne (W c.1 c.2) ≤ κ * Z ∧ ‖minimalLog (W c.1 c.2) - M c - F c‖ ≤ κ * Z ^ 2 + ω := by
  intro Z; have hd' : (TorusFields.supDist c.1 o : ℝ) ≤ d + 1 := by exact_mod_cast hc
  have hκ0 := zero_le_one.trans hκ
  have hcD := hc.trans hd; have he0 := hR.size_nonneg c
  have hsize : weightedBondSize o v c + ω + e c ≤ Z := by
    unfold weightedBondSize Z
    linarith only [mul_le_mul_of_nonneg_right hd' hv, he c hcD, hω, hε,
      mul_nonneg (Nat.cast_nonneg d) hω, mul_nonneg (Nat.cast_nonneg d) hε]
  constructor
  · refine (hR.distFromOne_field_le c hcD).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hsize hκ0, mul_le_mul_of_nonneg_right hκ he0]
  · refine (hR.log_field_le c hcD).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold weightedBondSize; positivity) hsize 2) hκ0

private theorem small_consequences {κ V A r : ℝ} (hκ : 1 ≤ κ) (hV : 0 ≤ V) (hA : 1 ≤ A) (h : 10 ^ 4 * κ ^ 2 *
    A ^ 2 * V ≤ 1) (hr : 0 ≤ r) (hrA : r ≤ A) : κ * (r * V) ≤ 1 / 10 ^ 4 ∧ κ ^ 2 * (r * V) ^ 2 ≤ V / 10 ^ 4 := by
  have h0 : κ ^ 2 * A ^ 2 * V ≤ 1 / 10 ^ 4 := by linarith
  constructor
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (by nlinarith : κ ≤ κ ^ 2) (hrA.trans (by nlinarith)) hr (sq_nonneg _)) hV).trans h0
  · calc
      _ ≤ κ ^ 2 * (A * V) ^ 2 := by gcongr
      _ = (κ ^ 2 * A ^ 2 * V) * V := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h0 hV]
private theorem plaquette_curvature_bounds (o : TorusSite N) {D : ℕ} {W : TorusField N}
    {M F : TorusBond N → BlockAverages.imaginaryQuaternions} {e : TorusBond N → ℝ}
    {v ω κ ε : ℝ} (hR : IsNearReference o D W M F e v ω κ) (hκ : 1 ≤ κ) (hv : 0 ≤ v) (hω : 0 ≤ ω) (hε : 0 ≤ ε)
    (hsm : 10 ^ 4 * κ ^ 2 * ((D : ℝ) + 3) ^ 2 * (v + ω + ε) ≤ 1)
    (he : ∀ c : TorusBond N, TorusFields.supDist c.1 o ≤ D → e c ≤ ε)
    (x : TorusSite N) (μ ν : Fin 4) (hμν : μ < ν) (hd : TorusFields.supDist x o + 1 ≤ D) :
    let Z := ((TorusFields.supDist x o : ℝ) + 2) * (v + ω + ε)
    let B := fun c : TorusBond N => minimalLog (W c.1 c.2)
    plaquetteLogSize B x μ ν ≤ 8 * (κ * Z) ∧
    ‖lieFormCurl B (x, μ, ν) - lieFormCurl M (x, μ, ν) - lieFormCurl F (x, μ, ν)‖ ≤
      4 * κ * Z ^ 2 + 4 * ω ∧ curvature W x μ ν ≤ v / 2 + 8 * ε + 5 * ω := by
  intro Z B; have hdist : (TorusFields.supDist x o : ℝ) + 1 ≤ D := by exact_mod_cast hd
  have hκ0 := zero_le_one.trans hκ
  have hnear (b) (hb : b ∈ plaquetteBonds x μ ν) := link_bounds o hR hκ hv hω hε he _ hd b (plaquetteBond_dist o hb)
  have hS : plaquetteLogSize B x μ ν ≤ 8 * (κ * Z) :=
    plaquetteLogSize_of_dist (fun c => W c.1 c.2) x μ ν (fun c hc => (hnear c hc).1)
  have hE : ‖lieFormCurl B (x, μ, ν) - lieFormCurl M (x, μ, ν) - lieFormCurl F (x, μ, ν)‖ ≤ 4 * κ * Z ^ 2 + 4 * ω := by
    let E := fun c => B c - M c - F c
    have heq : lieFormCurl E (x, μ, ν) = lieFormCurl B (x, μ, ν) - lieFormCurl M (x, μ, ν) -
        lieFormCurl F (x, μ, ν) := by unfold lieFormCurl E; module
    rw [← heq]
    refine (CutoffCurlSteps.norm_lieFormCurl_le_logSize E x μ ν).trans ((plaquetteLogSize_le E x μ ν
      (a := κ * Z ^ 2 + ω) fun c hc => (hnear c hc).2).trans_eq ?_)
    ring
  refine ⟨hS, hE, ?_⟩
  have hF : ‖lieFormCurl F (x, μ, ν)‖ ≤ 4 * ε := (CutoffCurlSteps.norm_lieFormCurl_le_logSize F x μ ν).trans
    (plaquetteLogSize_le F x μ ν fun c hc => (hR.free_le c).trans (he c ((plaquetteBond_dist o hc).trans hd)))
  have hCB := (norm_le_norm_sub_add (lieFormCurl B (x, μ, ν)) (lieFormCurl M (x, μ, ν))).trans
    (add_le_add ((norm_le_norm_sub_add _ _).trans (add_le_add hE hF)) (hR.curl_le x μ ν hμν))
  obtain ⟨n1, n2⟩ : κ * Z ≤ 1 / 10 ^ 4 ∧ κ ^ 2 * Z ^ 2 ≤ (v + ω + ε) / 10 ^ 4 :=
    small_consequences hκ (by positivity) (by linarith) hsm (by positivity) (by linarith)
  have hsmall : plaquetteLogSize B x μ ν ≤ 1 := by linarith only [hS, n1]
  have hexp (c : TorusBond N) : W c.1 c.2 = BlockAverages.expUnit (B c) := (GaugeFixing.expUnit_minimalLog _).symm
  have hq := (axialGaugePathBounds_holds.2.2 N W (fun _ => 1) B x μ ν (hexp (x, μ)) (hexp (x + unitStep N μ, ν))
    (hexp (x + unitStep N ν, μ)) (hexp (x, ν)) hsmall (by
      simpa [B, ResponseInTheExpansion.gaugeTransform] using hsmall)).1
  have hc : curvature W x μ ν ≤ 3 * plaquetteLogSize B x μ ν ^ 2 + ‖lieFormCurl B (x, μ, ν)‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add hq le_rfl)
  have hsq := pow_le_pow_left₀ (by unfold plaquetteLogSize; positivity) hS 2
  linarith only [hCB, hc, hsq, n2, mul_le_sq_mul hκ (sq_nonneg Z), hv, hω, hε]
end CurlOverReference
open CurlOverReference in
theorem curlOverReference : curlOverReferenceStatement := by
  intro ℓ N _ o D W M F e v ω κ ε hR hκ hv hω hε hN hsm he
  have localBounds := plaquette_curvature_bounds o hR hκ hv hω hε hsm he
  refine ⟨fun x μ ν hμν hd => (localBounds x μ ν hμν hd).2.2, fun x μ ν hμν hd => ?_⟩
  obtain ⟨hB, hlin, hcur⟩ := localBounds x μ ν hμν (by omega)
  let r : ℝ := (TorusFields.supDist x o : ℝ) + 2
  let V := v + ω + ε; let Z := r * V
  let s := v / 2 + 8 * ε + 5 * ω
  have hr : 0 ≤ r := by unfold r; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hsV : s ≤ 8 * V := by unfold s V; linarith
  have hrD : r ≤ (D : ℝ) + 3 := by
    have : (TorusFields.supDist x o : ℝ) + 3 ≤ D := by exact_mod_cast hd
    unfold r; linarith
  have hkZ : κ * Z ≤ 1 / 10 ^ 4 := (small_consequences hκ hV (by linarith) hsm hr hrD).1
  have hZk := le_mul_of_one_le_left hZ hκ
  have hrN : 2 * (TorusFields.supDist x o + 2) + 2 < N := by omega
  have hnear := axialGaugePathBounds_holds.2.1 ℓ N o W (TorusFields.supDist x o + 2) s hrN hs
    (fun y μ' ν' h1 h2 _ _ _ => (localBounds y μ' ν' h1 (by omega)).2.2)
  -- A uniform curvature bound controls all the axial links at once.
  have ha : plaquetteLogSize (axialCoords ℓ W o) x μ ν ≤ 192 * (κ * Z) := by
    refine (plaquetteLogSize_of_dist (ResponseInTheExpansion.gaugeTransform (axialGaugeAt ℓ W o) W) x μ ν
      (a := 3 * r * s) fun b hb => ?_).trans ?_
    · have hstart := plaquetteBond_dist o hb
      have hend := BoxGaussian.supDist_add_unitStep_le_succ b.1 o b.2
      simpa only [Nat.cast_add, Nat.cast_ofNat, r] using hnear b (by omega) (by omega)
    · change 8 * (3 * r * s) ≤ 192 * (κ * (r * V)); linarith only [mul_le_mul_of_nonneg_left hsV hr, hZk]
  have hg : distFromOne (axialGaugeAt ℓ W o x) ≤ 4 * r * (κ * Z) := by
    have h := axialGaugePathBounds_holds.1 ℓ N o x W (fun _ _ => 1) (κ * Z) (by positivity) fun b hb =>
      (link_bounds o hR hκ hv hω hε he (TorusFields.supDist x o) (by omega) b (hb.trans (Nat.le_succ _))).1
    have flat : axialGaugeAt ℓ (fun _ _ => 1 : TorusField N) o x = 1 :=
      BlockAverages.ChartOverTop.pathHolonomy_one (F := TorusLumps.stepBlockFrame ℓ.side N) (j := 1) _ _
    rw [flat] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold r; linarith) (by positivity))
  have hprod : distFromOne (axialGaugeAt ℓ W o x) * curvature W x μ ν ≤ 32 * (κ * Z ^ 2) := by
    calc
      _ ≤ 4 * r * (κ * Z) * (8 * V) := mul_le_mul hg (hcur.trans hsV) (norm_nonneg _) (by positivity)
      _ = _ := by unfold Z; ring
  let B := fun c : TorusBond N => minimalLog (W c.1 c.2); change plaquetteLogSize B x μ ν ≤ 8 * (κ * Z) at hB
  have hexp (c : TorusBond N) : W c.1 c.2 = BlockAverages.expUnit (B c) := (GaugeFixing.expUnit_minimalLog _).symm
  have hcl := (axialGaugePathBounds_holds.2.2 N W (axialGaugeAt ℓ W o) B x μ ν (hexp (x, μ)) (hexp (x + unitStep N μ, ν))
    (hexp (x + unitStep N ν, μ)) (hexp (x, ν)) (by linarith only [hB, hkZ])
    (show plaquetteLogSize (axialCoords ℓ W o) x μ ν ≤ 1 by linarith only [ha, hkZ])).2
  unfold axialCoords at ha ⊢
  rw [sub_sub] at hlin ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lieFormCurl B (x, μ, ν)) _).trans ?_
  refine (add_le_add hcl hlin).trans ?_
  have ha2 := pow_le_pow_left₀ (by unfold plaquetteLogSize; positivity) ha 2
  have hb2 := pow_le_pow_left₀ (by unfold plaquetteLogSize; positivity) hB 2
  change _ + (4 * κ * Z ^ 2 + 4 * ω) ≤ 2 * 10 ^ 5 * κ ^ 2 * Z ^ 2 + 4 * ω
  linarith only [ha2, hb2, hprod, mul_le_sq_mul hκ (sq_nonneg Z), sq_nonneg (κ * Z)]
end YangMills.Construction.MomentLaw
