import YangMills.Expansion.Contours.NumberOfFourDensitiesProof
import YangMills.Expansion.Bounds.TheBirthsBetweenProof
import YangMills.Response.Frames.FlatResponsesAreScalarProof
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import YangMills.Expansion.Bounds.ExponentBetweenAtATopProof
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation FamilyNorms MeasureTheory
namespace ScaledVariables
variable {ι : Type} [Fintype ι] [DecidableEq ι] in
private theorem le_sub_of_uniformlyConvex {ρ m κ s : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ}
    {K : ι → ι → ℝ} (h : IsUniformlyConvexDecaying ρ m κ d Ψ K)
    (hs : ∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ s * ‖e‖)
    {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ) : m * ∑ b, ‖η b‖ ^ 2 - s * ∑ b, ‖η b‖ ≤ Ψ η - Ψ 0 := by
  have hd1 : Differentiable ℝ Ψ := h.smooth.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fun ζ => fderiv ℝ Ψ ζ η) := by
    have h2 : ContDiff ℝ 2 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
    exact (h2.differentiable (by norm_num)).clm_apply (differentiable_const η)
  let g : ℝ → ℝ := fun v => Ψ (v • η)
  let g' : ℝ → ℝ := fun v => fderiv ℝ Ψ (v • η) η
  let g'' : ℝ → ℝ := fun v => secondDerivAlong Ψ (v • η) η η
  have hg (v) : HasDerivAt g (g' v) v := IteratedDerivative.RayGradient.hasDerivAt_ray (hd1 (v • η))
  have hg' (v) : HasDerivAt g' (g'' v) v := IteratedDerivative.RayGradient.hasDerivAt_ray (hd2 (v • η))
  have hball (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) (b) : ‖(v • η) b‖ < ρ :=
    (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hv (η b)).trans_lt (hη b)
  have h2 : ContDiff ℝ 2 g :=
    (h.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp (contDiff_id.smul contDiff_const)
  obtain ⟨v, hv, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) zero_ne_one h2.contDiffOn
  rw [Set.uIoo_of_lt zero_lt_one] at hv
  have hf : 2 * m * ∑ b, ‖η b‖ ^ 2 ≤ g'' v := h.floor _ (hball v (Set.Ioo_subset_Icc_self hv)) η
  have hd := (hg 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc zero_ne_one 0 Set.left_mem_uIcc)
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd,
    iteratedDeriv_succ, iteratedDeriv_one, show deriv g = g' from funext fun u => (hg u).deriv,
    (hg' v).deriv] at he
  norm_num [Nat.factorial] at he
  have hsum : (∑ b, bondVariation b (η b)) = η := Finset.univ_sum_single η
  have hg0 : |g' 0| ≤ s * ∑ b, ‖η b‖ := by
    have e : g' 0 = ∑ b, bondPartialDeriv Ψ b 0 (η b) := by
      unfold g' bondPartialDeriv; rw [zero_smul, ← map_sum, hsum]
    rw [e, Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hs b (η b))
  have e0 : g 0 = Ψ 0 := by simp [g]
  linarith only [he, hf, (abs_le.mp hg0).1, e0, show g 1 = Ψ η by simp [g]]
variable {F : BlockFrame}
theorem rescaled_interpolated_eq (hf : Finite F.Cell) (a ρ lam l : ℝ) (f : LocalFamily)
    (V : F.GaugeField F.top) (θ : ℝ) (ζ : StepVariable (finiteCells F)) : rescaledLawExponent a ρ lam f l V
    (.interpolated θ) ζ = θ * ∑ Y ∈ finiteCells F, rescaledCellRemainder a ρ lam l Y V ζ + lam/2 * ∑ b, ‖ζ b‖^2 := by
  have hs : (∑ Y ∈ finiteCells F, ∑ b : FrameChordBond F,
      if enclosingCell b.1.1 = Y then ‖ζ b‖^2 else 0) = ∑ b, ‖ζ b‖^2 := by
    have hmem (Y : F.Cell) : Y ∈ finiteCells F := by simp [finiteCells, hf]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq, if_pos (hmem _)]
  simp only [rescaledLawExponent, rescaledExponent, zero_mul, sub_zero, rescaledCellRemainder,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  ring
/-- Rescaling cancels the coupling in both the convexity and slope terms. -/
theorem rescaledExponentFloor {T : StepParameters} (hT : T.IsOrdered)
    {t : ℕ} {l θ : ℝ} {V : F.GaugeField F.top} {f : LocalFamily} {Cq Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ}
    (fr : InterpolatedFrameBoundsAt T Cq Cz Cr t (l⁻¹ ^ 2))
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hl : 0 < l)
    (hid : ∀ ζ, MemScaledBalls T.ballRadius l ζ →
      stepLawExponent T.a T.ρA T.lam (l⁻¹ ^ 2) f V (.interpolated θ) (l • ζ) =
        rescaledLawExponent T.a T.ρA T.lam f l V (.interpolated θ) ζ)
    (ζ : StepVariable (finiteCells F)) (hζ : MemScaledBalls T.ballRadius l ζ) :
    T.lam / 4 * ∑ b, ‖ζ b‖ ^ 2 - Real.sqrt T.lam / 2 * ∑ b, ‖ζ b‖ ≤
      rescaledLawExponent T.a T.ρA T.lam f l V (.interpolated θ) ζ -
        rescaledLawExponent T.a T.ρA T.lam f l V (.interpolated θ) 0 := by
  let x := l⁻¹ ^ 2; let law := StepLaw.interpolated θ
  have hρ := StepParameters.ballRadius_pos_of hT.σ_pos
  have hc := (fr.single hF hV (.ofWeight 0 θ le_rfl zero_le_one hθ.1 hθ.2)).1
  have he : weightLawExponent 0 T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) θ V =
      stepLawExponent T.a T.ρA T.lam x f V law :=
    funext fun η => congrArg (fun z => θ * z + (1 - θ) * totalQuadratic T.lam x η)
      (interpolatedExponent_segmentEnd true T.a T.ρA x (frameRadius x) f V η)
  rw [he] at hc; obtain ⟨Φ, _, hag, hconv, hsl, -⟩ := hc
  have hball (b) : ‖(l • ζ) b‖ < T.ballRadius := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hl.le] using hζ b
  have hfl := le_sub_of_uniformlyConvex hconv hsl hball
  have hz := hid 0 (fun b => by simpa using hρ); rw [smul_zero] at hz
  rw [hag _ hball, hag 0 (fun b => by simpa using hρ), hid ζ hζ, hz,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hl.le), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hfl
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hl.le, mul_pow, ← Finset.mul_sum] at hfl
  refine le_trans (le_of_eq ?_) hfl
  change _ = l⁻¹ ^ 2 * T.lam / 4 * (l ^ 2 * ∑ b, ‖ζ b‖ ^ 2) - l⁻¹ * Real.sqrt T.lam / 2 * (l * ∑ b, ‖ζ b‖)
  field_simp
end ScaledVariables
end YangMills.Construction

noncomputable section
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames StepDensities MeasureTheory Filter Set
open scoped Topology
namespace ScaledVariables.CurvatureLimit
variable {F : BlockFrame}
private def JointlyContinuous (ρ : ℝ) (g : ℝ → StepVariable (finiteCells F) → ℝ) : Prop :=
  ∀ s ζ, MemScaledBalls ρ |s| ζ → ContinuousAt (Function.uncurry g) (s, ζ)
private def constOne : ℝ → StepVariable (finiteCells F) → ℝ := fun _ _ => 1
private def lawExponentAt (a ρ lam : ℝ) (f : LocalFamily) (V : F.GaugeField F.top) (law : StepLaw) :
    ℝ → StepVariable (finiteCells F) → ℝ := fun l ζ => rescaledLawExponent a ρ lam f l V law ζ
private theorem cutoffWeight_eq_one {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) {η : StepVariable (finiteCells F)}
    (h : ∀ b, ‖η b‖ ≤ 5 * ρ / 8) : cutoffWeight ρ p η = 1 :=
  Finset.prod_eq_one fun b _ => by
    unfold cutoffFactor
    rw [if_pos (by linarith [h b]), hp.vanish_small _ (norm_nonneg _) (h b)]; simp
private theorem cutoffWeight_smul_eq_zero {ρ l : ℝ} {p : ℝ → ℝ} {ζ : StepVariable (finiteCells F)} (h0 : 0 < l)
    (h : ¬ MemScaledBalls ρ l ζ) : ColdStepAtMirrorFrames.cutoffWeight ρ p (l • ζ) = 0 := by
  unfold MemScaledBalls at h; obtain ⟨b, hb⟩ := not_forall.mp h
  unfold ColdStepAtMirrorFrames.cutoffWeight; refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  rw [cutoffFactor, Pi.smul_apply, norm_smul, Real.norm_of_nonneg h0.le, if_neg hb]
private theorem integral_rescale {ρ l : ℝ} {p : ℝ → ℝ} {Ψ E₀ : StepVariable (finiteCells F) → ℝ} (h0 : 0 < l)
    (hE : ∀ ζ, MemScaledBalls ρ l ζ → Ψ (l • ζ) = E₀ ζ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ H H₀ : StepVariable (finiteCells F) → ℝ, (∀ ζ, MemScaledBalls ρ l ζ → H (l • ζ) = H₀ ζ) →
      (∫ η, H η * (ColdStepAtMirrorFrames.cutoffWeight ρ p η * Real.exp (-Ψ η))) =
        c * ∫ ζ, H₀ ζ * (ColdStepAtMirrorFrames.cutoffWeight ρ p (l • ζ) * Real.exp (-E₀ ζ)) := by
  refine ⟨l ^ Module.finrank ℝ (StepVariable (finiteCells F)), pow_ne_zero _ h0.ne', fun H H₀ hH => ?_⟩
  apply (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h0.ne')).mp
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (StepVariable (finiteCells F)))
    (fun η => H η * (ColdStepAtMirrorFrames.cutoffWeight ρ p η * Real.exp (-Ψ η))) l (hR := h0.le)
  rw [smul_eq_mul] at h; refine h.symm.trans (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  by_cases hz : MemScaledBalls ρ l ζ
  · simp only [hE ζ hz, hH ζ hz]
  · simp only [cutoffWeight_smul_eq_zero h0 hz, zero_mul, mul_zero]
private def cutoffIntegrand (ρ : ℝ) (p : ℝ → ℝ) (E g : ℝ → StepVariable (finiteCells F) → ℝ) (s : ℝ) (ζ : StepVariable
    (finiteCells F)) : ℝ := ColdStepAtMirrorFrames.cutoffWeight ρ p (s • ζ) * (g s ζ * Real.exp (-E s ζ))

private theorem exp_gap {u v b : ℝ} (hu : Real.exp u ≤ b) (hv : Real.exp v ≤ b) :
    |Real.exp u - Real.exp v| ≤ |u-v| * b := by
  have h (x y : ℝ) (hx : Real.exp x ≤ b) : Real.exp x - Real.exp y ≤ |x-y| * b := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h₁
    exact (show Real.exp x - Real.exp y ≤ (x-y) * Real.exp x by linarith).trans
      (mul_le_mul (le_abs_self _) hx (Real.exp_pos _).le (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨h u v hu, (h v u hv).trans_eq (by rw [abs_sub_comm])⟩

private theorem gap_aux {w s g g₀ u v M B : ℝ} (hs : 0 < s) (hM : 1 ≤ M)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hg₀ : |g₀| ≤ M) (hv : Real.exp v ≤ B)
    (hh : w ≠ 0 → |g| ≤ M ∧ Real.exp u ≤ B ∧ |g-g₀| ≤ s*M ∧ |u-v| ≤ s*M) (hc : s*M < 1 → w = 1) :
    |w * (g * Real.exp u) - g₀ * Real.exp v| ≤ s * (2 * M^2 * B) := by
  have hB := (Real.exp_pos v).trans_le hv
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  by_cases h : s*M < 1
  · have he := hc h; obtain ⟨hg, hu, hg', huv⟩ := hh (by rw [he]; norm_num)
    rw [he, one_mul, show g * Real.exp u - g₀ * Real.exp v =
      (g-g₀) * Real.exp u + g₀ * (Real.exp u - Real.exp v) by ring]
    refine (abs_add_le ..).trans ?_; rw [abs_mul, abs_mul, Real.abs_exp]
    calc _ ≤ s*M*B + M*(s*M*B) :=
            add_le_add (mul_le_mul hg' hu (Real.exp_pos _).le (by positivity))
              (mul_le_mul hg₀ ((exp_gap hu hv).trans (mul_le_mul_of_nonneg_right huv hB.le)) (abs_nonneg _) hM₀.le)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ s*M*B by positivity)]
  · have prod_bound {a t : ℝ} (ha : |a| ≤ M) (ht : Real.exp t ≤ B) : |a * Real.exp t| ≤ M * B := by
      rw [abs_mul, Real.abs_exp]; exact mul_le_mul ha ht (Real.exp_pos _).le hM₀.le
    have hu' : |w * (g * Real.exp u)| ≤ M*B := by
      by_cases h0 : w = 0
      · rw [h0, zero_mul, abs_zero]; positivity
      rw [abs_mul, abs_of_nonneg hw]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (prod_bound (hh h0).1 (hh h0).2.1)
    exact (abs_sub ..).trans ((add_le_add hu' (prod_bound hg₀ hv)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (not_lt.mp h) (show 0 ≤ M*B by positivity)]))

private theorem small_ratio {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ N D n d : ℝ, a ≤ d → |n| ≤ b →
      |N-n| ≤ s*b → |D-d| ≤ s*b → |N / D - n / d| ≤ ε := by
  refine ⟨min (a/(2*b)) (ε * (a/2) / (b + (b/a)*b)), by positivity, ?_⟩
  intro s hs hδ N D n d hd hn hN hD; have hd₀ := ha.trans_le hd
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2*b)).mp (le_min_iff.mp hδ).1
  have h₂ := (le_div_iff₀ (by positivity : 0 < b + (b/a)*b)).mp (le_min_iff.mp hδ).2
  have h₃ : a/2 ≤ D := by linarith [(abs_le.mp hD).1]
  have hD₀ : 0 < D := (by positivity : 0 < a/2).trans_le h₃
  have hn' : |n/d| ≤ b/a := by simpa only [abs_div, abs_of_pos hd₀] using! div_le_div₀ hb.le hn ha hd
  rw [show N / D - n / d = ((N-n) - (n/d)*(D-d)) / D by field_simp; ring,
    abs_div, abs_of_pos hD₀, div_le_iff₀ hD₀]
  refine (abs_sub ..).trans ?_; rw [abs_mul]
  exact (add_le_add hN (mul_le_mul hn' hD (abs_nonneg _) (by positivity))).trans
    (by linarith [mul_le_mul_of_nonneg_left h₃ hε.le])

private theorem relabel {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (G : ℝ → ℝ → ℝ → ℝ) : (∫ ζ : BondField ι,
    G ‖ζ‖ (∑ i, ‖ζ i‖^2) (∑ i, ‖ζ i‖)) = (∫ ζ : BondField ι', G ‖ζ‖ (∑ i, ‖ζ i‖^2) (∑ i, ‖ζ i‖)) := by
  classical
  rw [← FrozenPotentialFactorization.integral_comp_equiv ι' e (fun ζ => G ‖ζ‖ (∑ i, ‖ζ i‖^2) (∑ i, ‖ζ i‖))]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_); change _ = G ‖ζ ∘ e.symm‖ _ _
  rw [e.symm.surjective.pi_norm_comp ζ, e.symm.sum_comp (fun i => ‖ζ i‖^2), e.symm.sum_comp (fun i => ‖ζ i‖)]

private theorem counts {L n : ℕ} (hL : F.blockSide = L) (hL₀ : 0 < L) (hn : ∀ i, F.extent i = n) (hn₀ : 0 < n) :
    (finiteCells F).card ≤ n^4 ∧ Fintype.card (FrameChordBond F) ≤ (n*L)^4 * 4 := by
  let : ∀ i, NeZero (F.period F.top i) := fun i => ⟨by
    simp [BlockFrame.period, hn, hn₀.ne']⟩
  let : ∀ i, NeZero (F.period F.depth i) := fun i => ⟨by
    simp [BlockFrame.period, BlockFrame.top, hn, hL, hn₀.ne', hL₀.ne']⟩
  constructor
  · refine (Finset.card_le_univ _).trans ?_
    change Fintype.card ((i : Fin 4) → ZMod (F.period F.top i)) ≤ _; rw [Fintype.card_pi]
    simp only [ZMod.card]; simp [BlockFrame.period, hn]
  · refine (Fintype.card_subtype_le _).trans ?_
    change Fintype.card (((i : Fin 4) → ZMod (F.period F.depth i)) × Fin 4) ≤ _
    rw [Fintype.card_prod, Fintype.card_pi]
    simp only [ZMod.card]; simp [BlockFrame.period, BlockFrame.top, hn, hL]

private def mag (K r : ℝ) : ℝ := K * (1 + r)^3
private def Controlled (ρ l K : ℝ) (g : ℝ → StepVariable (finiteCells F) → ℝ) : Prop :=
  ∀ ζ, |g 0 ζ| ≤ mag K ‖ζ‖ ∧ (MemScaledBalls ρ l ζ → |g l ζ| ≤ mag K ‖ζ‖ ∧ |g l ζ - g 0 ζ| ≤ l * mag K ‖ζ‖)

private theorem control_of_smooth {ρ l K : ℝ} {V : F.GaugeField F.top} {Ob : ℝ → StepVariable (finiteCells F) →
    F.GaugeField F.top → ℝ} (h : RescaledParts.IsDecayingPart ρ V Ob (fun ζ => mag K ‖ζ‖)) (hρ : 0 < ρ) (hl : 0 < l)
    (hL : l ≤ 1) : JointlyContinuous ρ (fun s ζ => Ob s ζ V) ∧ Controlled ρ l K (fun s ζ => Ob s ζ V) := by
  let g := fun s ζ => Ob s ζ V
  have hd (s ζ) (hs : MemScaledBalls ρ |s| ζ) : ContDiffAt ℝ 6 (Function.uncurry g) (s, ζ) := by
    have h1 := h.smooth_closed 0 Fin.elim0 Fin.elim0 (s, ζ) (fun b => (hs b).le)
    let J := fun p : ℝ × StepVariable (finiteCells F) => (p, (0 : Fin 0 → ℝ))
    simpa only [J, Function.comp_def, RescaledParts.scaledObservable,
        leftTranslate_bondSpread_at_zero, g, Function.uncurry] using!
      h1.comp (s, ζ) (f := J) (by unfold J; fun_prop)
  have hg (s ζ) (hs : MemScaledBalls ρ |s| ζ) : ContDiffAt ℝ 6 (fun t => g t ζ) s :=
    (hd s ζ hs).comp s (f := fun t => (t, ζ)) (by fun_prop)
  refine ⟨fun s ζ hs => (hd s ζ hs).continuousAt, fun ζ => ?_⟩
  have hb (s : ℝ) (hs : s ∈ Ioc 0 1) (hζ : MemScaledBalls ρ s ζ) : |g s ζ| ≤ mag K ‖ζ‖ := by
    simpa only [iteratedDeriv_zero, mag] using h.deriv_le 0 s ζ (by omega) hs.1 hs.2 hζ
  constructor
  · have hc := (hg 0 ζ (by rw [abs_zero]; exact memScaledBalls_zero_scale hρ _)).continuousAt
    have ht : Tendsto (fun s => g s ζ) (𝓝[>] (0 : ℝ)) (𝓝 (g 0 ζ)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht.abs
    filter_upwards [Ioc_mem_nhdsGT (hl.trans_le hL), eventually_memScaledBalls_nhdsGT hρ ζ] with s hs hζ
    exact hb s hs hζ
  refine fun hζ => ⟨hb _ ⟨hl,hL⟩ hζ, ?_⟩
  have hu (s : ℝ) (hs : s ≤ l) : MemScaledBalls ρ s ζ :=
    fun b => (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt (hζ b)
  have hd (s) (hs : s ∈ Icc 0 l) := hg s ζ (by rw [abs_of_nonneg hs.1]; exact hu s hs.2)
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun t => g t ζ) hl
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ((hd t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)).differentiableWithinAt)
  have hb : |deriv (fun t => g t ζ) s| ≤ mag K ‖ζ‖ := by
    simpa only [iteratedDeriv_one] using h.deriv_le 1 s ζ le_rfl hs.1 (hs.2.le.trans hL) (hu s hs.2.le)
  rwa [he, sub_zero, abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_comm (mag K ‖ζ‖)] at hb

private def q (lam a b : ℝ) := lam/4 * a - Real.sqrt lam/2 * b
private def upper (lam K r a b : ℝ) := 2 * (mag K r)^2 * (Real.exp K * Real.exp (-q lam a b))
private def lower (lam K r a b : ℝ) := Real.exp (min (-mag K r) (-q lam a b))
private def radial {ι : Type} [Fintype ι] (H : ℝ → ℝ → ℝ → ℝ) (ζ : BondField ι) : ℝ := H ‖ζ‖ (∑ b, ‖ζ b‖^2) (∑ b, ‖ζ b‖)

private theorem integrable_upper {ι : Type} [Fintype ι] {lam : ℝ} (hlam : 0 < lam) (K : ℝ) :
    Integrable (radial (ι := ι) (upper lam K)) := by
  have h := ExponentialPowerBounds.integrable_one_add_norm_pow_mul_coordinate_gaussian
    (ι := ι) (E := BondVector) volume (show 0 < lam/4 by positivity)
    (show 0 ≤ Real.sqrt lam/2 by positivity) 6
  exact (h.const_mul (2 * K^2 * Real.exp K)).congr (ae_of_all _ fun ζ => by
    dsimp [radial, upper, q, mag]; ring)

private theorem integrable_lower {ι : Type} [Fintype ι] {lam : ℝ} (hlam : 0 < lam) (K : ℝ) :
    Integrable (radial (ι := ι) (lower lam K)) := by
  have h := ExponentialPowerBounds.integrable_one_add_norm_pow_mul_coordinate_gaussian
    (ι := ι) (E := BondVector) volume (show 0 < lam/4 by positivity)
    (show 0 ≤ Real.sqrt lam/2 by positivity) 0
  refine h.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun ζ => ?_)
  · unfold radial lower mag q; fun_prop
  · simp only [radial, lower, pow_zero, one_mul, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (min_le_right ..)

private theorem sizes_for_card {lam : ℝ} (hlam : 0 < lam) (K : ℝ) (m : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = m →
      a ≤ (∫ ζ : BondField ι, radial (lower lam K) ζ) ∧ (∫ ζ : BondField ι, radial (upper lam K) ζ) ≤ b := by
  let a := ∫ ζ : BondField (Fin m), radial (lower lam K) ζ
  let b := ∫ ζ : BondField (Fin m), radial (upper lam K) ζ
  have ha : 0 < a := integral_exp_pos (f := fun ζ : BondField (Fin m) =>
    min (-mag K ‖ζ‖) (-q lam (∑ i, ‖ζ i‖^2) (∑ i, ‖ζ i‖))) (integrable_lower hlam K)
  refine ⟨a, max 1 b, ha, zero_lt_one.trans_le (le_max_left ..), @fun ι _ hι => ?_⟩
  let e := Fintype.equivFinOfCardEq hι
  exact ⟨(relabel e (lower lam K)).ge, (relabel e (upper lam K)).le.trans (le_max_right ..)⟩

private theorem integral_control {lam K l ρ : ℝ} {p : ℝ → ℝ}
    {E g : ℝ → StepVariable (finiteCells F) → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (hK : 1 ≤ K) (hKρ : 2 / ρ ≤ K) (hlam : 0 < lam) (hl : 0 < l) (hE : Controlled ρ l K E) (hg : Controlled ρ l K g)
    (hfl : ∀ s ζ, 0 ≤ s → s ≤ l → MemScaledBalls ρ s ζ → q lam (∑ b, ‖ζ b‖ ^ 2) (∑ b, ‖ζ b‖) ≤ E s ζ - E s 0)
    (hm : Measurable (cutoffIntegrand ρ p E g l)) (hm₀ : Measurable (fun ζ => g 0 ζ * Real.exp (-E 0 ζ))) :
    let N := ∫ ζ, g 0 ζ * Real.exp (-E 0 ζ)
    let B := ∫ ζ : StepVariable (finiteCells F), radial (upper lam K) ζ
    Integrable (fun ζ => g 0 ζ * Real.exp (-E 0 ζ)) ∧ |N| ≤ B ∧ |(∫ ζ, cutoffIntegrand ρ p E g l ζ) - N| ≤ l * B := by
  let V := fun ζ => g 0 ζ * Real.exp (-E 0 ζ)
  let U := cutoffIntegrand ρ p E g l
  let W := radial (ι := FrameChordBond F) (upper lam K)
  have hc (ζ : StepVariable (finiteCells F)) : ‖V ζ‖ ≤ W ζ ∧ ‖U ζ - V ζ‖ ≤ l * W ζ := by
    let M := mag K ‖ζ‖; let B := Real.exp K * Real.exp (-q lam (∑ b, ‖ζ b‖^2) (∑ b, ‖ζ b‖))
    have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by simp))
    have hB : 0 < B := by dsimp [B]; positivity
    have h0 : MemScaledBalls ρ l (0 : StepVariable (finiteCells F)) := by intro b; simpa using hρ
    have he (s) (hs : 0 ≤ s) (hs' : s ≤ l) (hζ : MemScaledBalls ρ s ζ)
        (hz : |E s 0| ≤ mag K ‖(0 : StepVariable (finiteCells F))‖) : Real.exp (-E s ζ) ≤ B := by
      simp only [mag, norm_zero, add_zero, one_pow, mul_one] at hz; dsimp only [B]
      rw [← Real.exp_add, Real.exp_le_exp]; linarith [hfl s ζ hs hs' hζ, (abs_le.mp hz).1]
    have he₀ := he 0 le_rfl hl.le (memScaledBalls_zero_scale hρ ζ) (hE 0).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; constructor
    · unfold V; rw [abs_mul, Real.abs_exp]
      refine (mul_le_mul (hg ζ).1 he₀ (Real.exp_pos _).le (zero_le_one.trans hM)).trans ?_
      change M * B ≤ 2 * M^2 * B; exact mul_le_mul_of_nonneg_right (by nlinarith) hB.le
    · refine gap_aux (g := g l ζ) (u := -E l ζ) hl hM ?_ ?_ (hg ζ).1 he₀ (fun hw => ?_) (fun hs => ?_)
      · exact Finset.prod_nonneg fun _ _ => (hp.cutoffFactor_nonneg_le_one (norm_nonneg _)).1
      · exact Finset.prod_le_one₀ (fun _ _ => (hp.cutoffFactor_nonneg_le_one (norm_nonneg _)).1)
          fun _ _ => (hp.cutoffFactor_nonneg_le_one (norm_nonneg _)).2
      · have hζ := of_not_not (fun hζ => hw (cutoffWeight_smul_eq_zero hl hζ))
        refine ⟨((hg ζ).2 hζ).1, he l hl.le le_rfl hζ ((hE 0).2 h0).1, ((hg ζ).2 hζ).2, ?_⟩
        rw [neg_sub_neg, abs_sub_comm]; exact ((hE ζ).2 hζ).2
      · apply cutoffWeight_eq_one hρ hp; intro b
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
        have hpow : ‖ζ b‖ ≤ (1 + ‖ζ‖)^3 :=
          (norm_le_pi_norm ζ b).trans ((show ‖ζ‖ ≤ 1 + ‖ζ‖ by linarith).trans (le_self_pow₀ (by simp) (by norm_num)))
        have he := (div_le_iff₀ hρ).mp hKρ
        have hb : 2 * ‖ζ b‖ ≤ M * ρ := by
          dsimp [M, mag]; nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (1+‖ζ‖)^3 by positivity), hpow]
        nlinarith only [hρ, mul_le_mul_of_nonneg_left hb hl.le, mul_lt_mul_of_pos_right hs hρ]
  have hiW : Integrable W := integrable_upper hlam K
  have hi : Integrable V := hiW.mono' hm₀.aestronglyMeasurable (ae_of_all _ fun ζ => (hc ζ).1)
  have hiD : Integrable (fun ζ => U ζ - V ζ) :=
    (hiW.const_mul l).mono' (hm.aestronglyMeasurable.sub hi.aestronglyMeasurable) (ae_of_all _ fun ζ => (hc ζ).2)
  have hiU : Integrable U := by rw [← sub_add_cancel U V]; exact hiD.add hi
  refine ⟨hi, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le hiW (ae_of_all _ fun ζ => (hc ζ).1)
  · rw [← integral_sub hiU hi, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hiW.const_mul l) (ae_of_all _ fun ζ => (hc ζ).2)

private theorem Controlled.mono {ρ l K K' : ℝ} {g : ℝ → StepVariable (finiteCells F) → ℝ}
    (hg : Controlled ρ l K g) (hl : 0 < l) (hK : K ≤ K') : Controlled ρ l K' g := by
  intro ζ; have hm : mag K ‖ζ‖ ≤ mag K' ‖ζ‖ := mul_le_mul_of_nonneg_right hK (by positivity)
  exact ⟨(hg ζ).1.trans hm, fun hz =>
    ⟨((hg ζ).2 hz).1.trans hm, ((hg ζ).2 hz).2.trans (mul_le_mul_of_nonneg_left hm hl.le)⟩⟩

private theorem control_exponent (hfin : Finite F.Cell)
    {ρ l K B a ρA lam θ : ℝ} {f : LocalFamily} {V : F.GaugeField F.top}
    (hθ : θ ∈ Icc (0:ℝ) 1) (hlam : 0 < lam) (hl : 0 < l)
    (hB : (finiteCells F).card * K + lam/2 * Fintype.card (FrameChordBond F) ≤ B)
    (h : ∀ Y : F.Cell, Controlled ρ l K (fun s ζ => rescaledCellRemainder a ρA lam s Y V ζ)) :
    Controlled ρ l B (lawExponentAt a ρA lam f V (.interpolated θ)) := fun ζ => by
  let g := fun s Y => rescaledCellRemainder a ρA lam s Y V ζ
  let S := finiteCells F; let P := (1 + ‖ζ‖)^3
  let A := (S.card : ℝ)*K
  let C := lam/2 * Fintype.card (FrameChordBond F)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hab : A ≤ B := (le_add_of_nonneg_right hc).trans hB
  have he (s) : lawExponentAt a ρA lam f V (.interpolated θ) s ζ =
      θ * ∑ Y ∈ S, g s Y + lam/2 * ∑ b, ‖ζ b‖^2 := rescaled_interpolated_eq hfin a ρA lam s f V θ ζ
  have sum_bound (u : F.Cell → ℝ) (D : ℝ) (hu : ∀ Y, |u Y| ≤ D) : |θ * ∑ Y ∈ S, u Y| ≤ (S.card : ℝ) * D := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans ((Finset.abs_sum_le_sum_abs ..).trans ?_)
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ D (fun Y _ => hu Y)
  have bd (s) (hs : ∀ Y, |g s Y| ≤ K*P) : |lawExponentAt a ρA lam f V (.interpolated θ) s ζ| ≤ mag B ‖ζ‖ := by
    have hq : ∑ b, ‖ζ b‖^2 ≤ (Fintype.card (FrameChordBond F) : ℝ) * P := by
      have hq (b) : ‖ζ b‖^2 ≤ P := le_trans (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm ζ b).trans (by linarith : ‖ζ‖ ≤ 1 + ‖ζ‖)) 2)
        (pow_le_pow_right₀ (by simp) (by norm_num : 2 ≤ 3))
      simpa only [Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ P (fun b _ => hq b)
    rw [he]; refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ lam/2 * ∑ b, ‖ζ b‖ ^ 2)]
    have h' := mul_le_mul_of_nonneg_right hB hP
    dsimp only [mag]; change _ ≤ B * P
    dsimp only [S] at *
    linarith only [h', sum_bound (g s) (K*P) hs, mul_le_mul_of_nonneg_left hq (half_pos hlam).le]
  refine ⟨bd 0 fun Y => (h Y ζ).1, fun hz => ⟨bd l fun Y => ((h Y ζ).2 hz).1, ?_⟩⟩
  rw [he, he, add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (sum_bound (fun Y => g l Y - g 0 Y) (l*(K*P)) fun Y => ((h Y ζ).2 hz).2).trans ?_
  change _ ≤ l * (B*P)
  have h' := mul_le_mul_of_nonneg_left hab (mul_nonneg hl.le hP); dsimp [A] at h'; linarith

private theorem cutoff_measurable {ρ s : ℝ} {p : ℝ → ℝ} {E g : ℝ → StepVariable (finiteCells F) → ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hs : 0 < s) (hg : JointlyContinuous ρ g)
    (hE : JointlyContinuous ρ E) : Measurable (cutoffIntegrand ρ p E g s) := by
  classical
  have hU : IsOpen {ζ : StepVariable (finiteCells F) | MemScaledBalls ρ s ζ} :=
    YangMills.isOpen_scaled_coordinateNorm_lt s ρ
  have slice {f : ℝ → StepVariable (finiteCells F) → ℝ} (h : JointlyContinuous ρ f) :
      ContinuousOn (f s) {ζ | MemScaledBalls ρ s ζ} := fun ζ hz =>
    ((h s ζ (by rwa [abs_of_pos hs])).comp (f := fun y => (s, y))
      (Continuous.prodMk_right s).continuousAt).continuousWithinAt
  have m1 := ((slice hg).mul (slice hE).neg.rexp).measurable_piecewise
    (g := fun _ => 0) continuousOn_const hU.measurableSet
  have hwt := Interpolation.RegularStepAtMinimizer.cutoffWeight_properties (F := F) hρ
    (cutoffFactor_isRadialCutoff ρ p hρ hp)
  convert (hwt.1.comp (continuous_const_smul s).measurable).mul m1 using 1
  funext ζ; by_cases h : MemScaledBalls ρ s ζ
  · simp [cutoffIntegrand, Set.piecewise, h]
  · simp [cutoffIntegrand, Set.piecewise, h, cutoffWeight_smul_eq_zero hs h]

private theorem continuous_zero_scale {ρ : ℝ} {g : ℝ → StepVariable (finiteCells F) → ℝ}
    (hρ : 0 < ρ) (h : JointlyContinuous ρ g) : Continuous (g 0) :=
  continuous_iff_continuousAt.mpr fun ζ =>
    (h 0 ζ (by rw [abs_zero]; exact memScaledBalls_zero_scale hρ _)).comp
      (f := fun y => (0, y)) (Continuous.prodMk_right 0).continuousAt

private theorem gaussianMean_eq_integral_ratio (a ρA lam : ℝ) (f : LocalFamily) (V : F.GaugeField F.top)
    (law : StepLaw) {E : ℝ → StepVariable (finiteCells F) → ℝ} (hLaw : E = lawExponentAt a ρA lam f V law)
    (P : StepVariable (finiteCells F) → ℝ) :
    gaussianMean a ρA lam f V law P = (∫ ζ, P ζ * Real.exp (-E 0 ζ)) / (∫ ζ, Real.exp (-E 0 ζ)) := by
  subst E; let w := fun ζ => Real.exp (-rescaledLawExponent a ρA lam f 0 V law ζ)
  let c := Real.exp (rescaledLawExponent a ρA lam f 0 V law 0)
  have ew : gaussianWeight a ρA lam f V law = fun ζ => c * w ζ := funext fun ζ => by
    rw [gaussianWeight, neg_sub, sub_eq_add_neg, Real.exp_add]
  unfold gaussianMean
  rw [ew, show (fun ζ => P ζ * (c * w ζ)) = fun ζ => c * (P ζ * w ζ) from
    funext fun ζ => mul_left_comm _ _ _, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne'] <;> rfl

private theorem ratio_bound {lam K l ρ ε : ℝ} {p : ℝ → ℝ}
    {E g : ℝ → StepVariable (finiteCells F) → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (hK : 1 ≤ K) (hKρ : 2 / ρ ≤ K) (hlam : 0 < lam) (hl : 0 < l) (hE : Controlled ρ l K E) (hg : Controlled ρ l K g)
    (hfl : ∀ s ζ, 0 < s → s ≤ l → MemScaledBalls ρ s ζ → q lam (∑ b, ‖ζ b‖ ^ 2) (∑ b, ‖ζ b‖) ≤ E s ζ - E s 0)
    (ht : JointlyContinuous ρ E) (hgt : JointlyContinuous ρ g) {a b : ℝ}
    (hlo : a ≤ ∫ ζ : StepVariable (finiteCells F), radial (lower lam K) ζ)
    (hhi : (∫ ζ : StepVariable (finiteCells F), radial (upper lam K) ζ) ≤ b)
    (hδ : ∀ N D n d : ℝ, a ≤ d → |n| ≤ b → |N-n| ≤ l*b → |D-d| ≤ l*b → |N/D-n/d| ≤ ε) :
    let d := ∫ ζ, Real.exp (-E 0 ζ)
    |(∫ ζ, cutoffIntegrand ρ p E g l ζ) / (∫ ζ, cutoffIntegrand ρ p E constOne l ζ) -
      (∫ ζ, g 0 ζ * Real.exp (-E 0 ζ)) / d| ≤ ε := by
  have hfloor (s ζ) (hs : 0 ≤ s) (hs' : s ≤ l) (hz : MemScaledBalls ρ s ζ) :
      q lam (∑ b, ‖ζ b‖ ^ 2) (∑ b, ‖ζ b‖) ≤ E s ζ - E s 0 := by
    rcases hs.eq_or_lt with rfl | hpos
    · have lim (η) : Tendsto (fun r => E r η) (𝓝[>] 0) (𝓝 (E 0 η)) :=
        ((ht 0 η (by rw [abs_zero]; exact memScaledBalls_zero_scale hρ _)).comp
          (f := fun r => (r, η)) (Continuous.prodMk_left η).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto ((lim ζ).sub (lim 0)) ?_
      filter_upwards [Ioc_mem_nhdsGT hl, eventually_memScaledBalls_nhdsGT hρ ζ] with r hr hζ
      exact hfl r ζ hr.1 hr.2 hζ
    · exact hfl s ζ hpos hs' hz
  have H (f : ℝ → StepVariable (finiteCells F) → ℝ) (hf : Controlled ρ l K f) (hft : JointlyContinuous ρ f) :=
    integral_control hρ hp hK hKρ hlam hl hE hf hfloor (cutoff_measurable hρ hp hl hft ht)
      (((continuous_zero_scale hρ hft).mul (continuous_zero_scale hρ ht).neg.rexp).measurable)
  have h1 : Controlled (F := F) ρ l K constOne := by
    intro ζ; have hm : 1 ≤ mag K ‖ζ‖ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by simp))
    simp only [constOne, abs_one, hm, sub_self, abs_zero, true_and]
    exact fun _ => mul_nonneg hl.le (zero_le_one.trans hm)
  obtain ⟨hd, -, hd'⟩ := H constOne h1 (fun _ _ _ => continuousAt_const)
  simp only [constOne, one_mul] at hd hd'
  have hd0 : a ≤ ∫ ζ, Real.exp (-E 0 ζ) := by
    refine hlo.trans (integral_mono (integrable_lower hlam K) hd ?_)
    exact fun ζ => Real.exp_le_exp.mpr ((min_le_left ..).trans (neg_le_neg ((le_abs_self _).trans (hE ζ).1)))
  obtain ⟨-, hn, hn'⟩ := H g hg hgt
  exact hδ _ _ _ _ hd0 (hn.trans hhi) (hn'.trans (mul_le_mul_of_nonneg_left hhi hl.le))
    (hd'.trans (mul_le_mul_of_nonneg_left hhi hl.le))

end ScaledVariables.CurvatureLimit
namespace ScaleZeroLimit
open Interpolation ScaledVariables ScaledVariables.CurvatureLimit
def zeroFamily : LocalFamily := fun _ _ _ => 0
structure BirthLimitAtFixedSize (S : ColdStepAtMirrorFrames.StepParameters) : Prop where
  regular : ∀ (t : ℕ) (F : BlockFrame) (Y : F.Cell) (V : F.GaugeField F.top),
    IsCubicTopTorus S.L t S.n₀ F → IsSmallCurvature (5 / 4 * S.σ) V →
    ContDiffThreeAlongBonds (ReferenceDensity.stepDensity S.a S.ρA S.lam Y) V
  values : ∀ n : ℕ, S.n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℝ, 0 < l₀ ∧
    ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ (t : ℕ) (F : BlockFrame), IsCubicTopTorus S.L t S.n₀ F →
      (∀ i, F.extent i = n) → ∀ (Y : F.Cell) (V : F.GaugeField F.top), IsSmallCurvature (5 / 4 * S.σ) V →
        |interpolatedBirthAt S (l⁻¹ ^ 2) 0 F Y V - ReferenceDensity.stepDensity S.a S.ρA S.lam Y V| ≤ ε

theorem eventually_le_inv_sq (y : ℝ) : ∀ᶠ l : ℝ in 𝓝[>] 0, y ≤ l⁻¹ ^ 2 := by
  suffices h : Tendsto (fun l : ℝ => l⁻¹ ^ 2) (𝓝[>] 0) atTop from h.eventually_ge_atTop y
  exact (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero

theorem birthLimitAtFixedSize (hFr : interpolatedFramesStatement)
    (hZ : DensitiesAtScaleZero) (hM : RescaledExponentAgrees) (hS : rescaledPartsSmoothStatement)
    (hB : interpolatedBirthBoundsStatement) : EventuallyOrdered BirthLimitAtFixedSize := by
  obtain ⟨_, _, _, fr⟩ := hFr
  refine EventuallyInParameters.mono
    (EventuallyInParameters.and ((hZ.and hM).and hS) (EventuallyInParameters.and hB fr)) ?_
  rintro T ⟨hm, birth, frame⟩ hT hn; obtain ⟨⟨z, m⟩, K, hK, s⟩ := hm hT hn
  have hρ := StepParameters.ballRadius_pos_of hT.σ_pos
  have hlam : 0 < T.lam := hT.chain_admissible.positivity.2.2.1; refine ⟨?_, ?_⟩
  · refine @fun t F Y V htop hV => (z t zeroFamily F V Y htop hV).2.2 ?_
    intro W ζ k c X; have hc := (s t F V W htop hV).smooth_closed k c X (0, ζ) (fun b => by simp [hρ.le])
    let g := fun τ : Fin k → ℝ => (((0:ℝ), ζ), τ)
    exact (hc.of_le (m := 3) (by norm_num)).comp 0 (f := g) (by unfold g; fun_prop)
  intro n hn' ε hε; let N := (n*T.L)^4 * 4; let Kg := K * (1 + (N:ℝ))^3
  let C := max (max 1 (2 / T.ballRadius)) (max Kg ((n:ℝ)^4 * Kg + T.lam/2 * N))
  have hC : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hCρ : 2 / T.ballRadius ≤ C := (le_max_right ..).trans (le_max_left ..)
  choose a b ha hb hcard using fun j : Fin (N+1) => sizes_for_card hlam C j.val
  choose δ hδ hratio using fun j => small_ratio (ha j) (hb j) hε
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨lB, hlB, hB⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp (eventually_le_inv_sq T.coupling)
  refine ⟨min (min 1 (δ j)) lB, lt_min (lt_min one_pos (hδ j)) hlB, ?_⟩
  intro l hl hle t F hF he Y V hV; obtain ⟨hle, hleB⟩ := le_min_iff.mp hle
  have hx (r) (hr : 0 < r) (hrl : r ≤ l) : T.coupling ≤ r⁻¹ ^ 2 := hB ⟨hr, hrl.trans hleB⟩
  have hb := (birth t (l⁻¹ ^ 2) 0 (hx l hl le_rfl) le_rfl zero_le_one).integrable F hF Y V hV
  have hLpos : 0 < T.L := by obtain ⟨r, hr⟩ := hT.odd_L; omega
  obtain ⟨hcells, hbonds⟩ := counts hF.1 hLpos he (lt_of_lt_of_le hn hn')
  let i : Fin (N+1) := ⟨Fintype.card (FrameChordBond F), Nat.lt_succ_of_le hbonds⟩
  have hd := hratio i l hl ((le_min_iff.mp hle).2.trans (hj i (Finset.mem_univ _)))
  obtain ⟨hLo, hHi⟩ := hcard i (FrameChordBond F) rfl; have mz := z t zeroFamily F V Y hF hV
  have endpoint : interpolatedBirthAt T (l⁻¹ ^ 2) 0 F Y V = interactionDensity true T.a T.ρA T.ballRadius T.lam
    (l⁻¹ ^ 2) 0 T.p zeroFamily Y V := congrFun (InterpolatedBirths.birth_at_endpoint true T.a T.ρA T.ballRadius T.lam
    (l⁻¹ ^ 2) (frameRadius (l⁻¹ ^ 2)) T.p zeroFamily Y) V
  rw [endpoint, ← mz.1]; unfold interactionDensity
  rw [neg_sub_neg, abs_sub_comm]; refine abs_intervalIntegral_sub_le _ _ _ ?_ mz.2.1 ?_
  · convert hb using 1
    funext θ; let x := l⁻¹ ^ 2
    exact congrArg₂ (cutoffMean T.ballRadius T.p)
      (InterpolatedBirths.weight_at_endpoint true T.a T.ρA T.lam x (frameRadius x) zeroFamily θ V).symm
      (InterpolatedBirths.remainder_at_endpoint true T.a T.ρA T.lam x (frameRadius x) Y V).symm
  intro θ hθ₀ hθ₁; have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨hθ₀,hθ₁⟩
  have htm (W : F.Cell) := control_of_smooth
    (K := K * (1 + (Fintype.card (FrameChordBond F) : ℝ)) ^ 3) (s t F V W hF hV) hρ hl (le_min_iff.mp hle).1
  have hbound (W : F.Cell) : Controlled T.ballRadius l Kg
      (fun s ζ => rescaledCellRemainder T.a T.ρA T.lam s W V ζ) := by
    refine (htm W).2.mono hl ?_; unfold Kg
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (by exact_mod_cast hbonds : (Fintype.card (FrameChordBond F) : ℝ) ≤ N) _) 3) hK
  have hKg : 0 ≤ Kg := by dsimp [Kg]; positivity
  have hCap : (finiteCells F).card * Kg + T.lam/2 * Fintype.card (FrameChordBond F) ≤ C := by
    refine le_trans ?_ ((le_max_right ..).trans (le_max_right ..))
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcells) hKg)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hbonds) (half_pos hlam).le)
  let E := lawExponentAt T.a T.ρA T.lam zeroFamily V (.interpolated θ)
  let O := fun s ζ => rescaledCellRemainder T.a T.ρA T.lam s Y V ζ
  have hE : Controlled T.ballRadius l C E := control_exponent (hF.finite_cells hn) hθ hlam hl hCap hbound
  have hO := (hbound Y).mono hl ((le_max_left ..).trans (le_max_right ..) : Kg ≤ C)
  have ht : JointlyContinuous T.ballRadius E := by
    intro r ζ hz
    change ContinuousAt (fun p : ℝ × StepVariable (finiteCells F) =>
      rescaledLawExponent T.a T.ρA T.lam zeroFamily p.1 V (.interpolated θ) p.2) (r, ζ)
    simp only [rescaled_interpolated_eq (hF.finite_cells hn)]
    have hq : ContinuousAt (fun p : ℝ × StepVariable (finiteCells F) =>
        T.lam / 2 * ∑ b, ‖p.2 b‖ ^ 2) (r, ζ) := by fun_prop
    refine ContinuousAt.add (continuousAt_const.mul ?_) hq; rw [ContinuousAt]
    exact tendsto_finsetSum _ fun W _ => (htm W).1 r ζ hz
  have agree (r) (hr : 0 < r) (hrl : r ≤ l) (ζ) (hz : MemScaledBalls T.ballRadius r ζ) :=
    m t F V zeroFamily θ r ζ hF hV hr (hx r hr hrl) hz
  have happrox := ratio_bound hρ hT.cutoff hC hCρ hlam hl hE hO
    (fun r ζ hr hrl => rescaledExponentFloor (f := zeroFamily) hT
    (frame t _ (hx r hr hrl)) hF hV hθ hr (fun η hz => (agree r hr hrl η hz).1) ζ) ht (htm Y).1 hLo hHi hd
  have eq := gaussianMean_eq_integral_ratio T.a T.ρA T.lam zeroFamily V (.interpolated θ) (E := E) rfl (O 0)
  obtain ⟨c, hc, heq⟩ := integral_rescale (p := T.p) (ρ := T.ballRadius) (E₀ := E l)
    (Ψ := stepLawExponent T.a T.ρA T.lam (l⁻¹ ^ 2) zeroFamily V (.interpolated θ)) hl
    (fun ζ hζ => (agree l hl le_rfl ζ hζ).1)
  have eZ := heq (fun _ => 1) (fun _ => 1) (fun _ _ => rfl); simp only [one_mul] at eZ
  have eO := heq (fun η => cellExponent true T.a T.ρA (l⁻¹ ^ 2) 0 Y V η -
    cellQuadratic T.lam (l⁻¹ ^ 2) Y η) (O l) fun ζ hζ => (agree l hl le_rfl ζ hζ).2 Y
  simp only [stepLawExponent] at eO eZ
  unfold observableGaussianMean cutoffMean; rw [eO, eZ, mul_div_mul_left _ _ hc, eq]
  simpa only [cutoffIntegrand, constOne, one_mul, mul_left_comm, O, E] using happrox
end ScaleZeroLimit
end YangMills.Construction
end
namespace YangMills.Construction.ScaleZeroLimit
open Filter Set
open scoped Topology
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation TwoFieldComparison
variable {F : BlockFrame}

private theorem line_uniform {r B ε : ℝ} {k : ℕ} (hk : k ≤ 2) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : ℝ → ℝ, LineBound 3 r B f → LineBound 3 r B g → (∀ s, |s| ≤ r → |f s - g s| ≤ δ) →
      |iteratedDeriv k f 0 - iteratedDeriv k g 0| ≤ ε := by
  obtain ⟨C, -, hC⟩ := ColdStepAtMirrorFrames.landauKolmogorovAtZero_holds 3 k (by omega)
  have he : 0 < 1 - (k : ℝ) / (3:ℕ) := by
    rw [sub_pos, div_lt_one (by norm_num)]; exact_mod_cast (show k < 3 by omega)
  have ht : Tendsto (fun δ : ℝ =>
      C * (δ / r ^ k + δ ^ (1 - (k : ℝ) / (3:ℕ)) * (B+B) ^ ((k : ℝ) / (3:ℕ))))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_div, Real.zero_rpow he.ne', zero_mul, add_zero, mul_zero] using
      ((h.div_const (r ^ k)).add ((h.rpow_const (.inr he.le)).mul_const ((B+B) ^ ((k : ℝ) / (3:ℕ))))).const_mul C
  obtain ⟨δ,hδ,hd⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_lt_const hε)).exists
  refine ⟨δ,hδ,fun f g hf hg h => ?_⟩
  exact (interpolate_lines (show k ≤ 3 by omega) hr hB hδ hC hf hg h).trans hd.le

private theorem limit_on_line {r B ε : ℝ} {k : ℕ} (hk : k ≤ 2) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ), (∀ᶠ l in 𝓝[>] 0, LineBound 3 r B (f l)) → ContDiffAt ℝ 3 g 0 →
      (∀ η > (0:ℝ), ∀ᶠ l in 𝓝[>] 0, ∀ s, |s| ≤ r → |f l s - g s| ≤ η) →
      ∀ l, LineBound 3 r B (f l) → (∀ s, |s| ≤ r → |f l s - g s| ≤ δ) →
      |iteratedDeriv k (f l) 0 - iteratedDeriv k g 0| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := line_uniform hk hr hB hε; refine ⟨δ/2,half_pos hδ, @fun f g hf hg h l hl hlg => ?_⟩
  have ht : Tendsto (fun m => iteratedDeriv k (f m) 0) (𝓝[>] 0) (𝓝 (iteratedDeriv k g 0)) := by
    have hc : ContinuousAt (iteratedDeriv 3 g) 0 := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 3 => ℝ) ℝ fun _ => 1).continuous.continuousAt.comp (hg.continuousAt_iteratedFDeriv le_rfl)
    let D := B + |iteratedDeriv 3 g 0| + 1
    have hb : B ≤ D := by unfold D; linarith [abs_nonneg (iteratedDeriv 3 g 0)]
    have hD : |iteratedDeriv 3 g 0| < D := by unfold D; linarith
    obtain ⟨r',hr',H⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hg.eventually (by norm_num)).and (hc.abs.eventually_lt_const hD))
    refine Metric.tendsto_nhds.mpr fun α hα => ?_
    obtain ⟨a,ha,hh⟩ := line_uniform hk (lt_min hr (half_pos hr')) (hB.trans hb) (half_pos hα)
    filter_upwards [hf,h a ha] with m hm he
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (hh _ _ (fun s hs => ?_) (fun s hs => ?_) (fun s hs =>
      he s ((le_min_iff.mp hs).1))) (half_lt_self hα)
    · obtain ⟨h₁,h₂⟩ := hm s (le_min_iff.mp hs).1; exact ⟨h₁,h₂.trans hb⟩
    · obtain ⟨h₁,h₂⟩ := H s (by simpa [Metric.mem_ball,Real.dist_eq] using
        ((le_min_iff.mp hs).2.trans_lt (half_lt_self hr')))
      exact ⟨h₁,h₂.le⟩
  refine le_of_tendsto ((ht.const_sub _).abs) ?_
  filter_upwards [hf, h _ (half_pos hδ)] with m hm hmg
  refine hd _ _ hl hm fun s hs => ?_
  exact (abs_sub_le _ (g s) _).trans (by rw [abs_sub_comm (g s)]; linarith [hlg s hs,hmg s hs])

private theorem line_at_zero {k : ℕ} (hk : k ≤ 3) {f : (Fin k → ℝ) → ℝ} (h : ContDiffAt ℝ 3 f 0)
    (v : Fin k → ℝ) : iteratedDeriv k (fun z : ℝ => f (z • v)) 0 = iteratedFDeriv ℝ k f 0 (fun _ => v) := by
  simpa only [zero_smul] using AbelianSecondOrder.iteratedDeriv_along_line f v 0 hk (by simpa only [zero_smul] using h)

variable {S : ColdStepAtMirrorFrames.StepParameters} {t : ℕ}
def BirthBoundsAt (S : ColdStepAtMirrorFrames.StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ), S.coupling ≤ x → InterpolatedBirthBounds S t x 0

open Calculus in
private theorem line_bound {k : ℕ} (hk : k ≤ 2) (hS : S.IsOrdered) {x : ℝ}
    (hB : InterpolatedBirthBounds S t x 0) (ht : IsCubicTopTorus S.L t S.n₀ F)
    (Y : F.Cell) (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (v : Fin k → ℝ) (hv : ∀ i, |v i| ≤ 1) {r : ℝ}
    (hcold : ∀ s : ℝ, |s| ≤ r → IsSmallCurvature (5/4 * S.σ) (leftTranslate (bondSpread c X (s • v)) V)) :
    LineBound 3 r (|S.Cs| * 2^3) (fun z : ℝ => restrictToParams (interpolatedBirthAt S x 0 F Y) c X V (z • v)) := by
  intro s hs
  let G := interpolatedBirthAt S x 0 F Y; let W := leftTranslate (bondSpread c X (s • v)) V
  have hW : ContDiffAt ℝ 3 (restrictToParams G c X W) 0 := hB.isLocalDensity.smooth F ht Y _ (hcold s hs) k c X
  rw [mul_comm |S.Cs|]
  refine JetOnList.line_bound (p := 3) (G := G) (c := c) (X := X) (V := V) (s := s)
    hk (abs_nonneg _) hv ⟨hW, fun e => ?_⟩
  have h := hB.decay F ht Y W 3 (c ∘ e) (X ∘ e) (hcold s hs) (by norm_num) le_rfl (fun i => hX _)
  have hκ := hS.κ_pos
  exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self S.Cs) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))

private theorem birth_uniform (hS : S.IsOrdered)
    (hB : BirthBoundsAt S) (h : BirthLimitAtFixedSize S) (n : ℕ) (hn' : S.n₀ ≤ n)
    {k : ℕ} (hk : k ≤ 2) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ (t : ℕ) (F : BlockFrame), IsCubicTopTorus S.L t S.n₀ F →
      (∀ i, F.extent i = n) → ∀ (Y : F.Cell) (V : F.GaugeField F.top)
      (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
      (∀ τ : Fin k → ℝ, ‖τ‖ ≤ r → IsSmallCurvature (5/4 * S.σ) (leftTranslate (bondSpread c X τ) V)) →
      |bondDeriv (interpolatedBirthAt S (l⁻¹ ^ 2) 0 F Y) V c X -
        bondDeriv (ReferenceDensity.stepDensity S.a S.ρA S.lam Y) V c X| ≤ ε := by
  let K := (2 : ℝ) ^ k / k.factorial
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨δ,hd,hd'⟩ := limit_on_line hk hr (show 0 ≤ |S.Cs| * 2^3 by positivity) (div_pos hε hK)
  obtain ⟨l₀, h₀, hl⟩ := h.values n hn' δ hd
  filter_upwards [eventually_le_inv_sq S.coupling, Ioc_mem_nhdsGT h₀] with l hx hl' t F ht he Y V c X hX hcold
  have hV := hcold 0 (by simpa using hr.le); rw [leftTranslate_bondSpread_at_zero] at hV
  let f := fun m : ℝ => restrictToParams (interpolatedBirthAt S (m⁻¹ ^ 2) 0 F Y) c X V
  let g := restrictToParams (ReferenceDensity.stepDensity S.a S.ρA S.lam Y) c X V
  have hg : ContDiffAt ℝ 3 g 0 := h.regular t F Y V ht hV k c X
  have hf : ContDiffAt ℝ 3 (f l) 0 := (hB t _ hx).isLocalDensity.smooth F ht Y V hV k c X
  have hle : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  refine (polarize (D := ε / K) (hf.of_le hle) (hg.of_le hle) ?_).trans_eq (mul_div_cancel₀ ε hK.ne')
  intro v hv; rw [← line_at_zero (by omega) hf, ← line_at_zero (by omega) hg]
  have hcv (s : ℝ) (hs : |s| ≤ r) := hcold (s • v) (by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun i => by simpa using hv i))).trans hs)
  refine hd' (fun m z => f m (z • v)) (fun z => g (z • v)) ?_ ?_ ?_ l
    (line_bound hk hS (hB t _ hx) ht Y V c X hX v hv hcv) (fun s hs => hl l hl'.1 hl'.2 t F ht he Y _ (hcv s hs))
  · filter_upwards [eventually_le_inv_sq S.coupling] with m hm using
      line_bound hk hS (hB t _ hm) ht Y V c X hX v hv hcv
  · simpa only [Function.comp_def,lineCLM_apply] using (show ContDiffAt ℝ 3 (g ∘ lineCLM v) 0 from ContDiffAt.comp 0
        (by rw [map_zero]; exact hg) (lineCLM v).contDiff.contDiffAt)
  · intro η hη; obtain ⟨m₀, hm₀, hm⟩ := h.values n hn' η hη
    filter_upwards [Ioc_mem_nhdsGT hm₀] with m hm' s hs using hm m hm'.1 hm'.2 t F ht he Y _ (hcv s hs)

theorem tendsto_bondDeriv_birth (hS : S.IsOrdered) (hn : 1 ≤ S.n₀)
    (hB : BirthBoundsAt S) (h : BirthLimitAtFixedSize S) (Y : F.Cell)
    {V : F.GaugeField F.top} (htop : IsCubicTopTorus S.L t S.n₀ F) (hV : IsSmallCurvature (5/4 * S.σ) V)
    {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 2) (hX : AreUnitVectors X) :
    Tendsto (fun l : ℝ => bondDeriv (interpolatedBirthAt S (l⁻¹ ^ 2) 0 F Y) V c X)
      (𝓝[>] 0) (𝓝 (bondDeriv (ReferenceDensity.stepDensity S.a S.ρA S.lam Y) V c X)) := by
  have hfin := htop.finite_cells hn
  obtain ⟨r, hr, cold⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_isSmallCurvature_of_bondSpread hV c X)
  obtain ⟨_,_, n, hext, hn'⟩ := id htop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [birth_uniform hS hB h n hn' hk (half_pos hr) (half_pos hε)] with l hl
  rw [Real.dist_eq]; refine (hl t F htop hext Y V c X hX ?_).trans_lt (half_lt_self hε)
  exact @fun τ hτ => cold τ (by simpa using hτ.trans_lt (half_lt_self hr))

end YangMills.Construction.ScaleZeroLimit
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation ScaledVariables StepDensities TorusComparison MeasureTheory Filter
open scoped Topology
namespace ScaleZeroLimit
variable {F F' : BlockFrame}
open TorusFields in
theorem mixed_read_at_zero {L t n : ℕ} [NeZero n] (g : TopLevelFamily) (c : Fin 2 → TorusBond n)
    (X : Fin 2 → imaginaryQuaternions) : mixedDeriv (densityOfTopFamily L t g n 0) (trivialField n) c X =
    bondDeriv (g _ (StepCosts.torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (0 : TorusSite n)))
    (uniformField (torusFrame L t n) (torusFrame L t n).top) (TopFamilyEvaluations.frameBonds L t c) X := by
  rw [TopFamilyEvaluations.densityOfTopFamily_eq]
  exact TopFamilyEvaluations.mixedDeriv_readAtLevel (L := L) (t := t)
    (g _ (StepCosts.torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (0 : TorusSite n))) _ c X

open TorusFields in
theorem mixed_birth_uniform {S : ColdStepAtMirrorFrames.StepParameters} (hS : S.IsOrdered)
    (hB : BirthBoundsAt S) (h : BirthLimitAtFixedSize S) (n : ℕ) [NeZero n] (hn' : S.n₀ ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ (t : ℕ) (c : Fin 2 → TorusBond n) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |mixedDeriv (densityOfTopFamily S.L t (interpolatedBirthAt S (l⁻¹ ^ 2) 0) n 0) (trivialField n) c X -
        mixedDeriv (S.stepDensity t n 0) (trivialField n) c X| ≤ ε := by
  have hσ := hS.σ_pos
  have hr : 0 < S.σ / 16 := by positivity
  filter_upwards [birth_uniform hS hB h n hn' (le_refl 2) hr hε] with l hl t c X hX
  let F := torusFrame S.L t n; have ht : IsCubicTopTorus S.L t S.n₀ F := ⟨rfl,rfl,n,fun _ => rfl,hn'⟩
  rw [show S.stepDensity t = densityOfTopFamily S.L t
    (fun _ Y V => ReferenceDensity.stepDensity S.a S.ρA S.lam Y V) from rfl, mixed_read_at_zero, mixed_read_at_zero]
  refine hl t F ht (fun _ => rfl) (StepCosts.torusSiteInFrame F F.top (0 : TorusSite n))
    (uniformField F F.top) (TopFamilyEvaluations.frameBonds S.L t c) X hX ?_
  refine @fun τ hτ => FlatResponse.isSmallCurvature_leftTranslate_uniform _ (ε := 2 * ‖τ‖) ?_ (by linarith)
  intro y i; unfold ColdStepAtMirrorFrames.bondSpread; refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin 2, ‖τ‖ := by
        refine Finset.sum_le_sum fun j _ => ?_; split
        · simpa only [norm_smul, hX j, mul_one] using! norm_le_pi_norm τ j
        · simp
    _ = 2 * ‖τ‖ := by simp

theorem stepDensityLowOrder_holds (hB : interpolatedBirthBoundsStatement)
    (hG : EventuallyOrdered BirthLimitAtFixedSize) : TorusLumps.stepDensityLowOrderStatement := by
  have hB' : EventuallyOrdered BirthBoundsAt :=
    EventuallyInParameters.mono hB fun T h _ _ t x hx => h t x 0 hx le_rfl zero_le_one
  refine EventuallyOrdered.mono (hB'.and hG) ?_; rintro T hT hn ⟨b, h⟩ ℓ hℓ hadm t
  have tendsto_birth {F : BlockFrame} (Y : F.Cell) {V : F.GaugeField F.top} (htop : IsCubicTopTorus T.L t T.n₀ F)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) : Tendsto (fun l : ℝ => interpolatedBirthAt T (l⁻¹ ^ 2) 0 F Y V) (𝓝[>] 0)
        (𝓝 (ReferenceDensity.stepDensity T.a T.ρA T.lam Y V)) := by
    have e := tendsto_bondDeriv_birth hT hn b h Y htop hV (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4)
      (Fin.elim0 : Fin 0 → imaginaryQuaternions) (by omega) (fun l => l.elim0)
    simpa only [SharedProofs.bondDeriv_fin_zero] using e
  have hσ := hT.σ_pos
  let G : TopLevelFamily := fun _ Y V => ReferenceDensity.stepDensity T.a T.ρA T.lam Y V
  have tr := TopFamilyEvaluations.topFamilyOnTori_holds ℓ hadm t (5 / 4 * T.σ) G (by rw [hℓ.threshold_eq]; linarith)
  have tr' := TopFamilyEvaluations.topFamilyOnTori_holds ℓ hadm t (9 / 8 * T.σ) G (by rw [hℓ.threshold_eq]; linarith)
  rw [hℓ.side_eq, hℓ.n₀_eq] at tr tr'
  have birth : ∀ᶠ l : ℝ in 𝓝[>] 0, InterpolatedBirthBounds T t (l⁻¹ ^ 2) 0 := by
    filter_upwards [eventually_le_inv_sq T.coupling] with l hl using b t _ hl
  refine ⟨tr.1 ?_, @fun n _ hn' c X hX => ?_, tr'.2.2.1 _ ?_⟩
  · refine ⟨fun F htop Y V hV => h.regular t F Y V htop hV, @fun F htop Y V γ hV => ?_, ?_⟩
    · refine tendsto_nhds_unique ((tendsto_birth Y htop (SmallFrames.isSmallCurvature_gaugeTransform γ hV)).congr' ?_)
        (tendsto_birth Y htop hV)
      exact birth.mono fun l hl => hl.isLocalDensity.gauge_invariant F htop Y V γ hV
    · intro F htop Y u V hV
      refine tendsto_nhds_unique
        ((tendsto_birth (Y + u) htop (SmallFrames.isSmallCurvature_translateField u hV)).congr' ?_)
        (tendsto_birth Y htop hV)
      exact birth.mono fun l hl => hl.isLocalDensity.translation_invariant F htop Y u V hV
  · have hn'' : T.n₀ ≤ n := hℓ.n₀_eq ▸ hn'
    have ht : Tendsto (fun l : ℝ => TorusFields.mixedDeriv
        (densityOfTopFamily T.L t (interpolatedBirthAt T (l⁻¹ ^ 2) 0) n 0) (TorusFields.trivialField n) c X)
        (𝓝[>] 0) (𝓝 (TorusFields.mixedDeriv (T.stepDensity t n 0) (TorusFields.trivialField n) c X)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [mixed_birth_uniform hT b h n hn'' _ (half_pos hε)] with l hl
      simpa only [Real.dist_eq] using! (hl t c X hX).trans_lt (half_lt_self hε)
    refine le_of_tendsto ht.abs ?_; filter_upwards [birth] with l hl
    exact (ColdStepAtMirrorFrames.topFamilyOnTori_holds T.L t T.n₀ (5/4 * T.σ)
      (interpolatedBirthAt T (l⁻¹ ^ 2) 0) hn).2.1 _ hl.decay n hn'' 0
      (TorusFields.trivialField n) (TorusFields.isCold_trivialField_of_pos (by positivity) n)
      2 c X (by norm_num) (by norm_num) hX
  · intro F F' htop htop' Y Y' V V' r k e X hV hV' hag hk he hX
    have hc : 9 / 8 * T.σ ≤ 5 / 4 * T.σ := by linarith
    have h1 := tendsto_bondDeriv_birth hT hn b h Y htop (hV.mono hc) (bondsAt Y e) X hk hX
    have h2 := tendsto_bondDeriv_birth hT hn b h Y' htop' (hV'.mono hc) (bondsAt Y' e) X hk hX
    refine le_of_tendsto (h1.sub h2).abs ?_
    exact birth.mono fun l hl => hl.isLocalOnTori F F' htop htop' Y Y' V V' r k e X hV hV' hag hk he hX
end ScaleZeroLimit
end YangMills.Construction
noncomputable section
namespace YangMills.Construction.ScaleZeroLimit
open Filter
open scoped Topology
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusLumps TorusFields
open TorusLumps.SumOfFourCurvature
open RunningCouplingSlope.StepDensityIsLocal (tendsto_mul_exp_neg pairComparison_of_localComparison
  hasLimitSecondDeriv_of_pairComparison)

variable {S : ColdStepAtMirrorFrames.StepParameters} {p : TorusLumps.StepParameters}
def Compared (S : ColdStepAtMirrorFrames.StepParameters) (p : TorusLumps.StepParameters) (g : LocalDensity) : Prop :=
  IsAdmissibleDensity p g ∧ LocalComparison p g fun m => S.Cs * Real.exp (-(S.κ / 2 ^ 9 * m))

theorem birth_data (hT : TorusLumps.TopFamilyOnTori) (hS : S.IsOrdered)
    (hp : p.Admissible) (hfit : S.Compatible p) {t : ℕ} {x : ℝ} (hb : InterpolatedBirthBounds S t x 1) :
    let c := densityOfTopFamily S.L t (interpolatedBirthAt S x 1)
    Compared S p c ∧ TorusLumps.DerivDecay p c (fun _ m => S.Cs * Real.exp (-(S.κ / 2 ^ 6 * m))) := by
  have h1 : p.threshold ≤ 5/4 * S.σ := by rw [hfit.threshold_eq]; linarith [hS.σ_pos]
  have h2 : p.threshold ≤ 9/8 * S.σ := by rw [hfit.threshold_eq]; linarith [hS.σ_pos]
  have tr := hT p hp t _ (interpolatedBirthAt S x 1) h1
  have tr' := hT p hp t _ (interpolatedBirthAt S x 1) h2; rw [hfit.side_eq,hfit.n₀_eq] at tr tr'
  exact ⟨⟨tr.1 hb.isLocalDensity, tr'.2.2.1 _ hb.isLocalOnTori⟩, tr.2.1 _ hb.decay⟩

private theorem Compared.hasLimit (hS : S.IsOrdered) (hp : p.Admissible)
    {g : LocalDensity} (h : Compared S p g) : HasLimitSecondDeriv g :=
  hasLimitSecondDeriv_of_pairComparison (tendsto_mul_exp_neg (div_pos hS.κ_pos (by norm_num)) _)
    (pairComparison_of_localComparison hp.σ_pos h.2)

private theorem Compared.finite_error (hS : S.IsOrdered) (hp : p.Admissible)
    {g : LocalDensity} (h : Compared S p g) (b b' : LatticeBond)
    {X Y : imaginaryQuaternions} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    {n m : ℕ} [NeZero n] (hm : offsetNorm b.1 + offsetNorm b'.1 + 1 ≤ m) (hn : p.n₀ ≤ n) (hn' : 2 * m + 2 < n) :
    |mixedDeriv (g n 0) (trivialField n) ![bondFrom 0 b, bondFrom 0 b'] ![X, Y] -
      secondDerivLimit g b b' X Y| ≤ S.Cs * Real.exp (-(S.κ / 2 ^ 9 * m)) := by
  refine le_of_tendsto ((((h.hasLimit hS hp).tendsto_secondDerivLimit b b' X Y).const_sub _).abs) ?_
  filter_upwards [eventually_ge_atTop n] with n' hk
  have : NeZero n' := ⟨by omega⟩
  exact pairComparison_of_localComparison hp.σ_pos h.2 n n' hn (by omega) m hn' (by omega)
    b b' X Y (SharedProofs.bondOffsetInBox_of_offsetNorm b (by omega)) (SharedProofs.bondOffsetInBox_of_offsetNorm b' (by omega)) hX hY

private theorem Compared.smul (hS : S.IsOrdered) (hp : p.Admissible) {g : LocalDensity}
    (h : Compared S p g) (b b' : LatticeBond) (X Y : imaginaryQuaternions) (a a' : ℝ) :
    secondDerivLimit g b b' (a • X) (a' • Y) = a * a' * secondDerivLimit g b b' X Y := by
  have ht := (h.hasLimit hS hp).tendsto_secondDerivLimit b b'
  refine tendsto_nhds_unique (ht _ _) (((ht X Y).const_mul (a * a')).congr' ?_)
  exact Filter.Eventually.of_forall fun n => (TorusFields.mixedDeriv_scale_pair _ _ _ _ _ _ _).symm

/-- On a fixed torus, increasing the coupling eventually makes the ordinary
frame the minimizing frame for every field. This is an identity before taking
any field derivatives. -/
private theorem birth_on_fixed_torus {n : ℕ} {x : ℝ} (hn : n ≤ frameRadius x) (t : ℕ) : densityOfTopFamily S.L t
    (interpolatedBirthAt S x 0) n = densityOfTopFamily S.L t (interpolatedBirthAt S x 1) n := by
  let F := torusFrame S.L t n
  have hm : ¬ ∀ i, 4 * frameRadius x + 5 < F.extent i := fun h => by
    have : 4 * frameRadius x + 5 < n := h 0; omega
  have he : interpolatedCoords (F := F) 0 S.a S.chainParams.ρA (frameRadius x) =
      interpolatedCoords (F := F) 1 S.a S.chainParams.ρA (frameRadius x) := by
    funext V η z i; simp [interpolatedCoords, interpolatedFrame, stepFrame, bondFrameCoord, hm]
  funext Y V; unfold densityOfTopFamily interpolatedBirthAt interpolatedBirth
  delta weightLawExponent TorusComparison.cellExponentRemainder
  simp only [interpolatedExponent, interpolatedBlockExponent, interpolatedField, he]

private abbrev onTorus (S : ColdStepAtMirrorFrames.StepParameters) (l : ℝ) (t : ℕ) :=
  densityOfTopFamily S.L t (interpolatedBirthAt S (l⁻¹ ^ 2) 1)

private theorem limit_difference (hT : TorusLumps.TopFamilyOnTori) (hS : S.IsOrdered)
    (hn : 1 ≤ S.n₀) (hB : BirthBoundsAt S) (hG : BirthLimitAtFixedSize S) (hO : ∀ t x, S.coupling ≤ x →
    InterpolatedBirthBounds S t x 1) (hp : p.Admissible) (hfit : S.Compatible p) (ha : ∀ t, Compared S p
    (S.stepDensity t)) (b b' : LatticeBond) (X Y : imaginaryQuaternions) : Tendsto (fun z : ℝ × ℕ => secondDerivLimit
    (onTorus S z.1 z.2) b b' X Y - secondDerivLimit (S.stepDensity z.2) b b' X Y) (𝓝[>] 0 ×ˢ ⊤) (𝓝 0) := by
  have hc (l : ℝ) (hl : S.coupling ≤ l⁻¹ ^ 2) (t : ℕ) : Compared S p (onTorus S l t) :=
    (birth_data hT hS hp hfit (hO t _ hl)).1
  obtain ⟨a, U, hU, rfl, -⟩ := AbelianSecondOrder.exists_eq_smul_unit X
  obtain ⟨a', V, hV, rfl, -⟩ := AbelianSecondOrder.exists_eq_smul_unit Y
  suffices h : Tendsto (fun z : ℝ × ℕ => secondDerivLimit (onTorus S z.1 z.2) b b' U V -
      secondDerivLimit (S.stepDensity z.2) b b' U V) (𝓝[>] 0 ×ˢ ⊤) (𝓝 0) by
    have h' := h.const_mul (a * a'); rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_le_inv_sq S.coupling)] with z hz
    rw [(hc _ hz _).smul hS hp, (ha _).smul hS hp, mul_sub]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  have h0 := tendsto_mul_exp_neg (div_pos hS.κ_pos (show (0:ℝ) < 2^9 by positivity)) S.Cs
  obtain ⟨m, he, hm⟩ := ((h0.eventually_lt_const hε').and
    (eventually_ge_atTop (offsetNorm b.1 + offsetNorm b'.1 + 1))).exists
  let n := max p.n₀ (2*m+3); have hn₁ : p.n₀ ≤ n := le_max_left ..
  have hn₂ : 2*m+2 < n := le_max_right p.n₀ (2*m+3)
  have : NeZero n := ⟨by omega⟩; have hn₃ : S.n₀ ≤ n := hfit.n₀_eq ▸ hn₁
  have hlarge : ∀ᶠ l : ℝ in 𝓝[>] 0, n ≤ frameRadius (l⁻¹ ^ 2) := by
    obtain ⟨y, hy⟩ := eventually_atTop.mp (tendsto_frameRadius.eventually_ge_atTop (n : ℝ))
    filter_upwards [eventually_le_inv_sq y] with l hl
    exact_mod_cast hy _ hl
  filter_upwards [tendsto_fst.eventually hlarge, tendsto_fst.eventually (eventually_le_inv_sq S.coupling),
    tendsto_fst.eventually (mixed_birth_uniform hS hB hG n hn₃ _ hε')] with z hlarge' hz hτ
  have hτ' := hτ z.2 ![bondFrom (0 : TorusSite n) b, bondFrom 0 b'] ![U,V] (ClusterExpansionOfAStep.areUnitVectors_pair hU hV)
  rw [birth_on_fixed_torus hlarge'] at hτ'
  have h₁ := abs_lt.mp (((hc _ hz z.2).finite_error hS hp b b' hU hV hm hn₁ hn₂).trans_lt he)
  have h₂ := abs_lt.mp (((ha z.2).finite_error hS hp b b' hU hV hm hn₁ hn₂).trans_lt he)
  rw [Real.dist_eq, sub_zero, abs_lt]; have h₃ := abs_le.mp hτ'
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
private abbrev planeTerm (g : LocalDensity) := limitFormTerm g unitPlaneCurvature unitPlaneCurvature

theorem birth_coeff_close (hT : TorusLumps.TopFamilyOnTori)
    (hS : S.IsOrdered) (hn : 1 ≤ S.n₀) (hB : BirthBoundsAt S) (hG : BirthLimitAtFixedSize S)
    (hO : ∀ t x, S.coupling ≤ x → InterpolatedBirthBounds S t x 1)
    (hp : p.Admissible) (hfit : S.Compatible p) (ha : ∀ t, Compared S p (S.stepDensity t))
    (hN : PotentialSumsFinite) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ t,
      |(∑' b, limitFormTerm (densityOfTopFamily S.L t (interpolatedBirthAt S (l⁻¹ ^ 2) 1))
        unitPlaneCurvature unitPlaneCurvature b) - S.oneLoopCoeff t| ≤ ε := by
  let L := (𝓝[>] (0:ℝ)) ×ˢ (⊤ : Filter ℕ)
  let f (z : ℝ × ℕ) := planeTerm (onTorus S z.1 z.2) - planeTerm (S.stepDensity z.2)
  let D (b : LatticeBond × LatticeBond) := S.Cs * (potentialNorm b.1 * potentialNorm b.2 *
    Real.exp (-(S.κ / 2 ^ 6 * bondPairDiam b.1 b.2)))
  have hs : Summable D := (hN S.κ p.n₁ hS.κ_pos hp.n₁_pos).1.mul_left S.Cs
  have hlim (b : LatticeBond × LatticeBond) : Tendsto (fun z => f z b) L (𝓝 0) :=
    limit_difference hT hS hn hB hG hO hp hfit ha _ _ _ _
  have hb (l : ℝ) (hl : S.coupling ≤ l⁻¹ ^ 2) (t : ℕ) (b : LatticeBond × LatticeBond) :
      ‖planeTerm (onTorus S l t) b‖ ≤ D b := by
    obtain ⟨hc, hd⟩ := birth_data hT hS hp hfit (hO t _ hl); rw [Real.norm_eq_abs]
    refine (abs_secondDerivLimit_le hp (hc.hasLimit hS hp) hd b.1 b.2
      (linearPotential unitPlaneCurvature b.1) (linearPotential unitPlaneCurvature b.2)).trans_eq ?_
    dsimp [D,potentialNorm]; ring
  have hb' (t : ℕ) (b : LatticeBond × LatticeBond) : ‖planeTerm (S.stepDensity t) b‖ ≤ D b := by
    have hsub := (hlim b).comp (show Tendsto (fun l : ℝ => (l,t)) (𝓝[>] 0) L from tendsto_id.prodMk (tendsto_top))
    have ht := hsub.add_const (planeTerm (S.stepDensity t) b)
    simp only [Function.comp_def,f,Pi.sub_apply,sub_add_cancel,zero_add] at ht
    exact le_of_tendsto ht.norm ((eventually_le_inv_sq _).mono fun l hl => hb l hl t b)
  have hv : ∀ᶠ z in L, S.coupling ≤ z.1⁻¹ ^ 2 := tendsto_fst.eventually (eventually_le_inv_sq _)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) (hs.add hs) hlim
    (hv.mono fun z hz b => (norm_sub_le _ _).trans (add_le_add (hb _ hz _ b) (hb' _ b)))
  rw [tsum_zero] at ht; have he := ht.abs.eventually_le_const (show |(0:ℝ)| < ε by simpa)
  have h : ∀ᶠ z in L, |(∑' b, planeTerm (onTorus S z.1 z.2) b) - S.oneLoopCoeff z.2| ≤ ε := by
    filter_upwards [hv,he] with z hz he'
    dsimp only [f,Pi.sub_apply] at he'
    rw [Summable.tsum_sub (Summable.of_norm_bounded hs (hb _ hz z.2))
      (Summable.of_norm_bounded hs (hb' z.2))] at he'
    exact he'
  exact Filter.mem_prod_top.mp h
end YangMills.Construction.ScaleZeroLimit
end

namespace YangMills.Construction.StepPieces
open Filter ColdStepAtMirrorFrames

/- The image expansion already computes the exact change of coupling.
The ordinary interaction contributes the one-loop limit. The other three
densities have a joint error tending to zero uniformly in the depth. -/
theorem stepPiecesStatement_holds
    (hCl : ColdStepAtMirrorFrames.stepDensityBoundsStatement) (hB : Interpolation.interpolatedBirthBoundsStatement)
    (hLow : TorusLumps.stepDensityLowOrderStatement)
    (hGau : ColdStepAtMirrorFrames.EventuallyOrdered ScaleZeroLimit.BirthLimitAtFixedSize)
    (hTorus : TorusLumps.TopFamilyOnTori) (hNT : TorusLumps.PotentialSumsFinite)
    (hnum : ClusterExpansionOfAStep.ImageCarriesItsNumber)
    (hc : TorusLumps.ColdExpansionOfDensities) : FamilyNorms.stepPiecesStatement := by
  obtain ⟨rtH, hrtH, hNum⟩ := hnum
  unfold TorusLumps.stepDensityLowOrderStatement ColdStepAtMirrorFrames.EventuallyOrdered at hLow
  unfold ColdStepAtMirrorFrames.EventuallyOrdered at hGau
  refine ⟨_, ((hCl.and hB).and hLow).and hGau, rtH, hrtH, ?_⟩
  rintro T hDr hrt ⟨c₀, nss, hTies, hOnAll⟩; obtain ⟨-, hlam, hρ, -, -, -, -, hHolds⟩ := id hTies
  obtain ⟨⟨⟨_, qB⟩, qLow⟩, qGau⟩ := hOnAll T.yC le_rfl
  set S : ColdStepAtMirrorFrames.StepParameters := T.stepParamsAt c₀ nss T.yC with hS
  have hE1 : 1 ≤ T.E := by
    have := hDr.B_ge
    show 1 ≤ 4 * T.B; linarith
  have hSD : S.IsOrdered := ⟨hDr.a_ge, hDr.L_odd, hHolds, hDr.rt_pos, hDr.η₃_pos, hDr.η₃_le, hDr.σ_pos, hDr.cut, hE1⟩
  have hn0 : 1 ≤ S.n₀ := by
    have := hDr.n₀_ge
    show 1 ≤ T.n₀; omega
  have hMat (y) : S.Compatible (T.stepParameters y) := ⟨rfl, rfl, rfl⟩
  have hfit₀ : (T.stepParameters T.floorMin).Admissible := hDr.fits _ le_rfl

  have qG := qGau hSD hn0
  have hColdStep : T.ColdStepHolds := ⟨c₀, nss, hTies, fun y hy => (hOnAll y hy).1.1.1⟩
  obtain ⟨yH, hH⟩ := hNum T hDr hColdStep hrt; let SG := TorusLumps.potentialWeightSum T.rt T.n₁
  refine ⟨max (max T.floorMin T.yC) yH, fun δ hδ => ?_⟩
  have hch : 0 < T.gasRate := hDr.gasRate_pos
  have hclose := ScaleZeroLimit.birth_coeff_close hTorus hSD hn0
    (fun t x hx => qB t x 0 hx le_rfl zero_le_one) qG (fun t x hx => qB t x 1 hx zero_le_one le_rfl)
    hfit₀ (hMat _)
    (fun t => ⟨(qLow hSD hn0 _ (hMat _) hfit₀ t).1, (qLow hSD hn0 _ (hMat _) hfit₀ t).2.2⟩)
    hNT (show 0 < δ / 2 by positivity)
  have hev1 := (tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop).eventually hclose
  have hev2 : ∀ᶠ x : ℝ in atTop, T.CE * x ^ (-(1/2:ℝ)) +
      (T.Ct * x * Real.exp (-(T.δc / 8 * frameRadius x)) + 2 * Real.exp (-(T.gasRate * x / 2))) * SG ≤ δ / 2 := by
    have ht₂ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul T.CE
    have ht₃ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_id.const_mul_atTop hch).atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul 2).mul_const SG
    have ht₄ := eventually_mul_exp_neg_frameRadius_le_rpow (T.Ct * SG) 2 (show 0 < T.δc / 8 by linarith [hDr.δc_pos])
    have hδ' : T.CE * 0 + 2 * 0 * SG + 0 < δ / 2 := by simpa using (show 0 < δ / 2 by positivity)
    filter_upwards [((ht₂.add ht₃).add tendsto_inv_atTop_zero).eventually_le_const hδ',
      ht₄, eventually_gt_atTop (0:ℝ)] with x h h' hx
    dsimp only [Function.comp_def, id] at h
    rw [Real.rpow_neg hx.le, Real.rpow_two] at h'; have hj := mul_le_mul_of_nonneg_right h' hx.le
    rw [show (x ^ 2)⁻¹ * x = x⁻¹ by field_simp] at hj; linarith only [h, hj]
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨Y, ?_⟩; intro y hy hRet t x D hxY hrow x' hx'
  obtain ⟨hx, hYx⟩ := max_le_iff.mp hxY; obtain ⟨ev1, ev2⟩ := hY x hYx
  simp only [max_le_iff] at hy; obtain ⟨⟨hyT,hyS⟩,hyH⟩ := hy
  have hx0 : 0 < x := one_pos.trans_le ((hDr.fits y hyT).y₁_ge.trans hx)
  obtain ⟨z, -, heq⟩ := hRet t x D hx hrow; obtain ⟨-, f, hf, -⟩ := hx'
  obtain ⟨hArr, f₂, hcold, Λ, Dq, Φ, φl, hHull⟩ := hrow
  let R : StepSettings.StepSetup := ⟨T.stepParameters y, t, x, x, D, f₂, Λ, Dq, Φ, φl, c₀.ρA, T.cutoff⟩
  have hOnT : R.OnParameters T y := ⟨rfl, hρ, rfl, hx, ⟨⟨hcold, hHull⟩, by show x ≤ 1.01 * x; linarith, Nat.le_succ _⟩⟩
  obtain ⟨H, herr⟩ := hH y hyH R hOnT hArr
  have he := heq (x - R.couplingShift T.lam) _ (hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
  have hfirst : FamilyNorms.ParameterAssignment.oneLoop T t = S.oneLoopCoeff t := by
    show ReferenceDensity.oneLoopCoefficient T.coupling T.ρA T.lam T.side t =
      ReferenceDensity.oneLoopCoefficient T.coupling c₀.ρA c₀.lam T.side t
    rw [hρ, hlam]
  have ha : Interpolation.interpolatedBirthAt S x 1 = S.interactionFamily x (localFamilyOfDensity f₂) := by
    funext G Y
    exact InterpolatedBirths.birth_at_endpoint false S.a S.chainParams.ρA S.ballRadius
      S.chainParams.lam x (frameRadius x) S.p _ Y
  have hu : densityOfTopFamily S.L t (Interpolation.interpolatedBirthAt S x 1) =
      StepSettings.coldInteractionDensity R T.lam := by
    rw [ha, ← hlam]; rfl
  have e := ev1 t; dsimp only [Function.comp_def] at e
  rw [inv_inv, Real.sq_sqrt hx0.le, hu] at e
  rw [heq _ _ hf, ← he, hfirst, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_sub_le _ (TorusLumps.curvatureCoefficient (StepSettings.coldInteractionDensity R T.lam)) _).trans
    ((add_le_add (herr.trans ev2) e).trans_eq (by ring))
end YangMills.Construction.StepPieces
