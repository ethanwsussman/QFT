import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
namespace YangMills.Construction
namespace IteratedDerivative
open scoped Topology
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames BondIntegration
namespace MovingField
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem second_pairing (L : P → E →L[ℝ] ℝ) (v : P → E) (d : Fin 2 → P)
    (hL : ContDiffAt ℝ 2 L 0) (hv : ContDiffAt ℝ 2 v 0) : iteratedFDeriv ℝ 2 (fun r => L r (v r)) 0 d =
      (iteratedFDeriv ℝ 2 L 0 d) (v 0) + (fderiv ℝ L 0 (d 1)) (fderiv ℝ v 0 (d 0)) +
        (fderiv ℝ L 0 (d 0)) (fderiv ℝ v 0 (d 1)) + L 0 (iteratedFDeriv ℝ 2 v 0 d) := by
  let b := d 1; simp only [iteratedFDeriv_two_apply]
  rw [← fderiv_apply_clm_const b (((hL.clm_apply hv).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)),
    ← fderiv_apply_clm_const b ((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)),
    ← fderiv_apply_clm_const b ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
  have dL : ∀ᶠ r in 𝓝 (0 : P), DifferentiableAt ℝ L r := by
    filter_upwards [hL.eventually (by simp)] with r hr using hr.differentiableAt (by simp)
  have dv : ∀ᶠ r in 𝓝 (0 : P), DifferentiableAt ℝ v r := by
    filter_upwards [hv.eventually (by simp)] with r hr using hr.differentiableAt (by simp)
  have e : (fun r => fderiv ℝ (fun r' => L r' (v r')) r b) =ᶠ[𝓝 0]
      fun r => (fderiv ℝ L r b) (v r) + L r (fderiv ℝ v r b) := by
    filter_upwards [dL, dv] with r h1 h2
    have := (h1.hasFDerivAt.clm_apply h2.hasFDerivAt).fderiv; rw [this]; simp [add_comm]
  rw [e.fderiv_eq]; have dL0 : DifferentiableAt ℝ L 0 := hL.differentiableAt (by simp)
  have dv0 : DifferentiableAt ℝ v 0 := hv.differentiableAt (by simp)
  have dLb : DifferentiableAt ℝ (fun r => fderiv ℝ L r b) 0 := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ L) 0 := (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact h1.clm_apply (differentiableAt_const b)
  have dvb : DifferentiableAt ℝ (fun r => fderiv ℝ v r b) 0 := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ v) 0 := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact h1.clm_apply (differentiableAt_const b)
  have d1 := dLb.hasFDerivAt.clm_apply dv0.hasFDerivAt
  have d2 := dL0.hasFDerivAt.clm_apply dvb.hasFDerivAt
  have d3 : HasFDerivAt (fun r => (fderiv ℝ L r b) (v r) + L r (fderiv ℝ v r b)) _ 0 := d1.add d2
  rw [d3.fderiv]; simp; abel
theorem derivAlong_finset_sum {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : DerivAlongRules E W) {α : Type} (S : Finset α) (g : α → E → W) (p : E) (l : List E)
    (h : ∀ a ∈ S, ContDiffAt ℝ (l.length : WithTop ℕ∞) (g a) p) :
    derivAlong (fun q => ∑ a ∈ S, g a q) l p = ∑ a ∈ S, derivAlong (g a) l p := by
  have eq (f : E → W) (hf : ContDiffAt ℝ (l.length : WithTop ℕ∞) f p) :
      derivAlong f l p = iteratedFDeriv ℝ l.length f p l.get := by
    simpa only [List.ofFn_get] using (R.iteratedFDeriv_eq f p _ l.get hf).symm
  rw [eq _ (ContDiffAt.sum h), iteratedFDeriv_fun_sum_apply h, ContinuousMultilinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a ha => (eq _ (h a ha)).symm
end MovingField
open MovingField in
theorem movingFieldSecondDeriv_holds (hL : DerivAlongRulesHold) :
    MovingFieldSecondDeriv := fun F V G Z D c X η hf hZ hD => by
  let f := rotatedEval G V c X
  let d := fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℝ)
  let L := fun r : Fin 2 → ℝ => fderiv ℝ (fun ζ => f (ζ, r)) η
  let z := fun (b : FrameChordBond F) r => Z b (translateAlongPair V c X r) (η b)
  let J := fun b => ContinuousLinearMap.single ℝ (fun _ : FrameChordBond F => BondVector) b
  have h3 : ContDiffAt ℝ 3 f (η, 0) := hf.self_of_nhds
  have hL' : ContDiffAt ℝ 2 L 0 := by
    have hswap : ContDiffAt ℝ 3 (fun q : (Fin 2 → ℝ) × StepVariable (finiteCells F) => f (q.2, q.1)) (0, η) :=
      ContDiffAt.comp (g := f) (f := fun q => (q.2, q.1)) (0, η) h3 (contDiffAt_snd.prodMk contDiffAt_fst)
    exact ContDiffAt.fderiv (f := fun r ζ => f (ζ, r)) (g := fun _ => η) hswap contDiffAt_const (by norm_num)
  -- Every derivative of the partial gradient is the gradient of the corresponding parameter derivative.
  have comm {k : ℕ} (hk : k ≤ 2) (w : Fin k → Fin 2 → ℝ) (u : StepVariable (finiteCells F)) :
      iteratedFDeriv ℝ k L 0 w u = fderiv ℝ (fun ζ => iteratedFDeriv ℝ k (fun r => f (ζ, r)) 0 w) η u := by
    rw [fderiv_iteratedFDeriv_snd_slice_comm hL f η 0 u w (h3.of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega)))]
    change _ = iteratedFDeriv ℝ k ((ContinuousLinearMap.apply ℝ ℝ u) ∘ L) 0 w
    rw [(ContinuousLinearMap.apply ℝ ℝ u).iteratedFDeriv_comp_left hL' (i := k) (by exact_mod_cast hk)]; rfl
  have single (i : Fin 2) (u : StepVariable (finiteCells F)) :
      fderiv ℝ L 0 (d i) u = fderiv ℝ (fun ζ => bondDeriv (G ζ) V (fun _ : Fin 1 => c i) (fun _ => X i)) η u := by
    have he : (fun ζ => iteratedFDeriv ℝ 1 (fun r => f (ζ, r)) 0 (fun _ => d i)) =ᶠ[𝓝 η]
        fun ζ => bondDeriv (G ζ) V (fun _ : Fin 1 => c i) (fun _ => X i) := by
      filter_upwards [hf] with ζ hζ
      have h : ContDiffAt ℝ 1 (fun r => f (ζ, r)) 0 :=
        (hζ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
      exact Subfamily.iteratedFDeriv_bondSpread_subfamily (G ζ) V c X (fun _ : Fin 1 => i) h
    rw [← he.fderiv_eq]
    simpa only [iteratedFDeriv_one_apply] using! comm (k := 1) (by decide) (fun _ => d i) u
  have hv (b) : ContDiffAt ℝ 2 (J b ∘ z b) 0 := (J b).contDiff.contDiffAt.comp 0 (hZ b)
  have hsum : (fun r => D (translateAlongPair V c X r)) =ᶠ[𝓝 0]
      fun r => ∑ b, L r ((J b ∘ z b) r) := hD
  change iteratedFDeriv ℝ 2 (fun r => D (translateAlongPair V c X r)) 0 d = _
  rw [(hsum.iteratedFDeriv ℝ 2).self_of_nhds, iteratedFDeriv_fun_sum_apply (n := 2)
    (f := fun b r => L r ((J b ∘ z b) r)) (fun b _ => hL'.clm_apply (hv b)), ContinuousMultilinearMap.sum_apply,
    movingFieldRemainder, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsingle (i : Fin 2) : fderiv ℝ (J b ∘ z b) 0 (d i) = J b (vectorFieldDerivSingle (Z b) V c X i (η b)) := by
    have hz : DifferentiableAt ℝ (z b) 0 := (hZ b).differentiableAt (by simp)
    rw [fderiv_comp 0 (J b).differentiableAt hz, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    exact congrArg (J b) (Subfamily.fderiv_bondSpread_single (fun U => Z b U (η b)) V c X i hz)
  have hzero : z b 0 = Z b V (η b) := by simp only [z, translateAlongPair, leftTranslate_bondSpread_at_zero]
  have hpair : iteratedFDeriv ℝ 2 (J b ∘ z b) 0 d = J b (vectorFieldDerivPair (Z b) V c X (η b)) := by
    rw [(J b).iteratedFDeriv_comp_left (hZ b) (i := 2) le_rfl]; rfl
  rw [second_pairing L _ _ hL' (hv b), Function.comp_apply, hzero, hpair, hsingle, hsingle,
    comm (k := 2) (by decide), single, single]
  have e : L 0 = fderiv ℝ (fun ζ => G ζ V) η := by simp only [L, f, rotatedEval, leftTranslate_bondSpread_at_zero]
  simp only [e, add_assoc] <;> rfl
end IteratedDerivative

open ColdStepAtMirrorFrames Topology
open BlockAverages hiding bondSpread
namespace DerivativeInterpolation
private theorem interpolate_constant {k : ℕ} (hk : k ≤ 2) {τ M₀ M₃ A B : ℝ} (hτ : 0 < τ) (hM₀ : 0 < M₀)
    (hM₃ : 0 ≤ M₃) (hB : 0 < B) (hAB : (2 : ℝ) ^ k / k.factorial * A ≤ B) : (2 : ℝ) ^ k / k.factorial *
    (A * (M₀ / τ ^ k + M₀ ^ (1 - (k : ℝ) / (3 : ℕ)) * (2 * ((↑(2 : ℕ) : ℝ) ^ 3 * M₃)) ^ ((k : ℝ) / (3 : ℕ)))) ≤
    B * 16 * (M₀ / τ ^ k + M₀ ^ (1 - (k : ℝ) / 3) * M₃ ^ ((k : ℝ) / 3)) := by
  have hq : (k : ℝ) / 3 ≤ 1 := by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  have h16 : (16 * M₃) ^ ((k : ℝ) / 3) ≤ 16 * M₃ ^ ((k : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) hM₃]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hq).trans_eq (Real.rpow_one _)) (by positivity)
  rw [show 2 * ((↑(2 : ℕ) : ℝ) ^ 3 * M₃) = 16 * M₃ by norm_num; ring, ← mul_assoc, mul_assoc B]
  simp only [Nat.cast_ofNat]; refine mul_le_mul hAB ?_ (by positivity) hB.le
  linarith only [show 0 ≤ M₀ / τ ^ k by positivity,
    mul_le_mul_of_nonneg_left h16 (show 0 ≤ M₀ ^ (1 - (k : ℝ) / 3) by positivity)]

open TwoFieldComparison in
theorem derivDiffLeOfCloseAlongLines_of_landauKolmogorov : DerivDiffLeOfCloseAlongLines := by
  classical
  choose C hC hland using fun j : Fin 3 => ColdStepAtMirrorFrames.landauKolmogorovAtZero_holds 3 j.val j.isLt
  let K := fun j : Fin 3 => (2 : ℝ) ^ j.val / j.val.factorial * C j
  have hpos (j : Fin 3) : 0 < K j := by unfold K; positivity [hC j]
  have hK : 0 < ∑ j, K j := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  refine ⟨(∑ j, K j) * 16, by positivity, ?_⟩
  intro F F' G G' Y Y' V V' r k h X u w τ M₀ M₃ hk hτ hgap hM₀ hM₃ hV hV' hA hb hX hG hG' hcomp
  let j : Fin 3 := ⟨k, by omega⟩
  have cold {T : BlockFrame} {U : T.GaugeField T.top} (hU : IsSmallCurvature u U)
      (c : Fin k → T.Site T.top × Fin 4) {v : Fin k → ℝ} (hv : ∀ i, |v i| ≤ 1)
      {s : ℝ} (hs : |s| ≤ τ) : IsSmallCurvature w (leftTranslate (bondSpread c X (s • v)) U) := by
    have hmove (y) (i) : ‖bondSpread c X (s • v) y i‖ ≤ 2 * τ := by
      refine (norm_sum_matching_smul_le_card c hX (s • v) (y, i) (σ := τ) ?_).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le)
      intro l; rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv l)).trans hs
    exact fun p hp => (plaquetteDefect_leftTranslate_le_add _ U hmove p).trans_lt (by linarith only [hU p hp, hgap])
  have a := (hG V (fun p hp => by linarith only [hV p hp, hgap, hτ])).1 k (bondsAt Y h) X
  have a' := (hG' V' (fun p hp => by linarith only [hV' p hp, hgap, hτ])).1 k (bondsAt Y' h) X
  have diag (v : Fin k → ℝ) (hv' : ∀ i, |v i| ≤ 1) :
      |iteratedFDeriv ℝ k (restrictToParams G (bondsAt Y h) X V) 0 (fun _ => v) -
        iteratedFDeriv ℝ k (restrictToParams G' (bondsAt Y' h) X V') 0 (fun _ => v)| ≤
      C j * (M₀ / τ ^ k + M₀ ^ (1 - (k : ℝ) / (3 : ℕ)) * (2 * ((↑(2 : ℕ) : ℝ) ^ 3 * M₃)) ^ ((k : ℝ) / (3 : ℕ))) := by
    have jet {T : BlockFrame} {U : T.GaugeField T.top} {g : T.GaugeField T.top → ℝ}
        (hg : ThirdDerivativeControl g w M₃) (hU : IsSmallCurvature u U)
        (c : Fin k → T.Site T.top × Fin 4) (s : ℝ) (hs : |s| ≤ τ) :
        JetOnList 3 M₃ g c X (leftTranslate (bondSpread c X (s • v)) U) := by
      obtain ⟨hsmooth, hthird⟩ := hg _ (cold hU c hv' hs)
      exact ⟨hsmooth k c X, fun e => hthird (c ∘ e) (X ∘ e) fun i => hX (e i)⟩
    exact diagonal_gap (Cj := C j) (K := 2) (τ₀ := τ) (M₀ := M₀) (B := M₃)
      (G := G) (G' := G') (V := V) (V' := V') (j := k) (p := 3)
      (bondsAt Y h) (bondsAt Y' h) X v hk (by omega) hv' hτ hM₀ hM₃ (hland j)
      (jet hG hV (bondsAt Y h)) (jet hG' hV' (bondsAt Y' h))
      (fun s hs => hcomp _ _ (cold hV (bondsAt Y h) hv' hs) (cold hV' (bondsAt Y' h) hv' hs) (agreeOnBall_leftTranslate hA h hb X (s • v)))
  have hle : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hd := polarize (a.of_le hle) (a'.of_le hle) diag
  have hKj : K j ≤ ∑ i, K i := Finset.single_le_sum (f := K) (fun i _ => (hpos i).le) (Finset.mem_univ j)
  exact hd.trans (interpolate_constant (A := C j) hk hτ hM₀ hM₃ hK hKj)
end DerivativeInterpolation
end YangMills.Construction
