import YangMills.Foundations.Analysis.QuadraticTaylorVanishing
import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
import YangMills.Polymers.Chains.VariationsAlongAMisfit
import YangMills.Polymers.Chains.ControlOfCriticalChains
namespace YangMills.Construction.BlockAverages.ColdTopSecondVariation
open scoped Quaternion Topology
open BlockAverages.ChartCoordinates CoordinateSeminorms GaugeMap ColdInduction
variable {F : BlockFrame}
theorem envelope_derivs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (Ψ : E × ℝ → ℝ)
    (e₀ : E) (e : ℝ → E) (hΨ : AnalyticAt ℝ Ψ (e₀, 0)) (he : AnalyticAt ℝ e 0) (h0 : e 0 = e₀) (hcrit : ∀ B : E,
    deriv (fun τ : ℝ => Ψ (e₀ + τ • B, 0)) 0 = 0) : deriv (fun τ => Ψ (e τ, τ)) 0 = deriv (fun τ => Ψ (e₀, τ)) 0 ∧
    deriv (deriv fun τ => Ψ (e τ, τ)) 0 = deriv (deriv fun τ => Ψ (e₀ + τ • deriv e 0, τ)) 0 := by
  let s : ℝ → E × ℝ := fun τ => (e τ, τ)
  have hs0 : s 0 = (e₀, 0) := by simp [s, h0]
  have hsa : AnalyticAt ℝ s 0 := he.prod analyticAt_id
  have hd1 : ∀ τ, AnalyticAt ℝ e τ → HasDerivAt s (deriv e τ, 1) τ := fun τ hτ =>
    hτ.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id τ)
  have hs' : deriv s 0 = (deriv e 0, 1) := (hd1 0 he).deriv
  have hs'' : deriv (deriv s) 0 = (deriv (deriv e) 0, 0) := by
    have h1 : deriv s =ᶠ[𝓝 0] fun τ => (deriv e τ, (1 : ℝ)) := by
      filter_upwards [he.eventually_analyticAt] with τ hτ using (hd1 τ hτ).deriv
    rw [h1.deriv_eq]
    exact (he.deriv.differentiableAt.hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))).deriv
  have vanish (B : E) : fderiv ℝ Ψ (e₀, 0) (B, 0) = 0 := by
    rw [← LineCalculus.deriv_along_line hΨ.differentiableAt]; simpa [Prod.smul_mk, Prod.mk_add_mk] using hcrit B
  have ha : AnalyticAt ℝ Ψ (s 0) := hs0.symm ▸ hΨ
  change deriv (Ψ ∘ s) 0 = _ ∧ deriv (deriv (Ψ ∘ s)) 0 = _; constructor
  · have split : ((deriv e 0, 1) : E × ℝ) = (deriv e 0, 0) + (0, 1) := by simp
    rw [fderiv_comp_deriv (0 : ℝ) ha.differentiableAt hsa.differentiableAt, hs0, hs',
      split, map_add, vanish, zero_add, ← LineCalculus.deriv_along_line hΨ.differentiableAt]
    simp [Prod.smul_mk, Prod.mk_add_mk]
  · rw [LineCalculus.second_deriv_comp_curve hΨ.contDiffAt hsa.contDiffAt hs0, hs', hs'', vanish, add_zero,
      ← LineCalculus.second_deriv_along_line (hΨ.contDiffAt (n := 2))]
    simp [Prod.smul_mk, Prod.mk_add_mk]
theorem rotatedField_zero_smul (V : F.GaugeField F.top) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    rotatedField (fun y i => (0 : ℝ) • v y i) V = V := funext fun y => funext fun i => by
  simp [rotatedField, BlockAverages.expUnit_at_zero]
section
variable (t r a θ del Ca CL s σV : ℝ) (Ck : ℕ → ℝ) (hodd : Odd F.blockSide) (S : Finset F.Cell)
variable (V : F.GaugeField F.top) (U : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions)
variable (hsV : s < σV)
variable (hv : ∀ b, b ∉ innerBonds S F.top → v b.1 b.2 = 0)
variable (hcrit : ∀ A : ChainChart F, IsStationaryAlong a S (referenceFieldChain S V) V U A)
variable (hTs : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k →
      AreUnitVectors X →
      ∃ T : (Fin k → ℝ) → ChainChart F, TwistedTops.IsTwistedCriticalChain a θ del Ca CL s Ck S V c X U T)
variable (hCV : ∀ (s' : ℝ) (v' : F.Site F.top → Fin 4 → imaginaryQuaternions), 0 < s' → s' ≤ σV →
      IsCold S F.top s' V → (∀ y i, ‖v' y i‖ ≤ s') → ∀ U' : ChainChart F,
      IsCriticalChainOverTop a θ del Ca CL s' S V (rotatedField v' V) U' →
      value a t r S F.top (rotatedField v' V) = chartAction a S (referenceFieldChain S V) U' (rotatedField v' V))
include t r a θ del Ca CL s σV Ck hodd S V U v hsV hcrit hCV
include hv hTs in
theorem derivs_minimalAction
    (hΨ : AnalyticAt ℝ (fun x : ChartValues S × ℝ => chartAction a S (referenceFieldChain S V)
      (chartOfValues S U x.1) (rotatedField (fun y i => x.2 • v y i) V)) (chartValues S U, 0)) :
    ∃ A : ChainChart F, InGaugeSlice S V (referenceFieldChain S V 0) A.fine ∧
      deriv (fun τ : ℝ => value a t r S F.top (expRotatedField (fun x i => τ • v x i) V)) 0 =
        deriv (fun τ : ℝ => chartAction a S (referenceFieldChain S V) U
          (rotatedField (fun y i => τ • v y i) V)) 0 ∧
      deriv (deriv fun τ : ℝ => value a t r S F.top (expRotatedField (fun x i => τ • v x i) V)) 0 =
        deriv (deriv fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove U A τ)
          (rotatedField (fun y i => τ • v y i) V)) 0 := by
  obtain ⟨k, c, X, α, hk, hX, hspread⟩ := CriticalChainFirstOrder.exists_bondSpread (innerBonds S F.top) v hv
  obtain ⟨T, hT⟩ := hTs k c X hk hX
  let ζ : ℝ → Fin k → ℝ := fun τ => τ • α
  have hζ0 : ζ 0 = 0 := zero_smul ℝ α
  have hζa : AnalyticAt ℝ ζ 0 := analyticAt_id.smul analyticAt_const
  have hζ : Filter.Tendsto ζ (𝓝 0) (𝓝 0) := by simpa only [hζ0] using hζa.continuousAt.tendsto
  have hchart : AnalyticAt ℝ (fun z => chartValues S (T z)) (ζ 0) := by
    rw [hζ0]
    exact AnalyticAt.prod (analyticAt_pi_iff.2 fun b => hT.analytic_fine b.1 b.2) (analyticAt_pi_iff.2 fun j =>
      analyticAt_pi_iff.2 fun b => hT.analytic_coarse j.val (F.lt_depth_iff.mp j.2) b.1 b.2)
  let e : ℝ → ChartValues S := fun τ => chartValues S (T (ζ τ))
  have hea : AnalyticAt ℝ e 0 := hchart.comp hζa
  have he0 : e 0 = chartValues S U := by unfold e; rw [hζ0]; exact chartValues_congr hT.eq_zero
  set R := referenceFieldChain S V with hR
  let Ψ : ChartValues S × ℝ → ℝ := fun x => chartAction a S R (chartOfValues S U x.1)
    (rotatedField (fun y i => x.2 • v y i) V)
  let e₀ : ChartValues S := chartValues S U
  have hcr (Bv : ChartValues S) : deriv (fun τ : ℝ => Ψ (e₀ + τ • Bv, 0)) 0 = 0 := by
    have e1 : (fun τ : ℝ => Ψ (e₀ + τ • Bv, 0)) =
        fun τ : ℝ => chartAction a S R (chartMove U (chartOfValues S (zeroChart F) Bv) τ) V := funext fun τ => by
      simp only [Ψ]; rw [rotatedField_zero_smul]
      have h1 := chartOfValues_agreeOn (S := S) U (chartMove U (chartOfValues S (zeroChart F) Bv) τ)
      rw [chartValues_chartMove, chartValues_chartOfValues] at h1; exact chartAction_congr hodd a R V h1
    simpa only [e1] using (hcrit (chartOfValues S (zeroChart F) Bv)).deriv
  obtain ⟨hd1, hd2⟩ := envelope_derivs Ψ e₀ e hΨ hea he0 hcr
  have hf : (fun τ : ℝ => value a t r S F.top (expRotatedField (fun x i => τ • v x i) V)) =ᶠ[𝓝 0]
      fun τ => Ψ (e τ, τ) := by
    filter_upwards [hζ.eventually (hT.isCritical σV hsV)] with τ hτ
    obtain ⟨s', h1, h2, h3, h4, h5⟩ := hτ; rw [show bondSpread c X (ζ τ) = _ from hspread τ] at h4 h5
    exact (hCV s' _ h1 h2 h3 h4 _ h5).trans (chartAction_congr hodd a _ _ (chartOfValues_agreeOn U (T (ζ τ)))).symm
  -- The tangent lies in the linear image of the original gauge slice.
  let P := (gaugeSliceSubmodule S V (R 0)).map (bondValues S)
  have hsl : ∀ᶠ τ : ℝ in 𝓝 0, e τ ∈ P := by
    filter_upwards [hζ.eventually hT.mem_gaugeSlice] with τ hτ
    exact ⟨ofChart (T (ζ τ)), mem_gaugeSliceSubmodule.mpr hτ, rfl⟩
  have : FiniteDimensional ℝ (ChartValues S) := inferInstance
  have : FiniteDimensional ℝ P := FiniteDimensional.finiteDimensional_submodule P
  have hmem : deriv e 0 ∈ P :=
    Taylor.hasDerivAt_mem_of_eventually_mem P.isClosed_of_finiteDimensional hea.differentiableAt.hasDerivAt hsl
  obtain ⟨B, hB, hread⟩ := hmem
  let A := toChart B
  have hreadA : chartValues S A = deriv e 0 := hread
  refine ⟨A, mem_gaugeSliceSubmodule.mp hB, ?_, ?_⟩
  · rw [hf.deriv_eq, hd1]; refine congrArg (fun g : ℝ → ℝ => deriv g 0) ?_
    funext τ; simp only [Ψ, e₀, chartOfValues_chartValues]
  · rw [hf.deriv.deriv_eq, hd2]; refine congrArg (fun g : ℝ → ℝ => deriv (deriv g) 0) ?_
    funext τ; simp only [Ψ, e₀]
    have h1 := chartOfValues_agreeOn (S := S) U (chartMove U A τ)
    rw [chartValues_chartMove, hreadA] at h1; exact chartAction_congr hodd a R _ h1
end
theorem second_variation_arith (a ca K Ce Cs2 Cd s E Cu M Nn N2 B Z Y f2 : ℝ) (ha : 0 < a) (hca : 0 < ca)
    (hK : K = 2 * Ce * (1 + 1 / a) + 48 / a) (hcaK : ca * K ≤ 1 / 4) (hCe : 0 < Ce)
    (hCd : 0 ≤ Cd) (hs0 : 0 < s) (hs1 : s ≤ 1) (hE : E = Cu + a * M + a * Nn) (hCu : 0 ≤ Cu) (hM : 0 ≤ M)
    (hNn : 0 ≤ Nn) (hN2 : 0 ≤ N2) (hd : E - Cd * s * (N2 + B) ≤ f2)
    (hsl : N2 ≤ Cs2 * (2 * E + 2 * a * B)) (he : Y ≤ Ce * (Cu + M) + Ce * s ^ 2 * N2)
    (hz : Z ≤ 2 * Y + 48 * Nn) (hsmall : 2 * ((2 * ca * Ce + Cd) * Cs2) * s ≤ 1 / 2) :
    ca * Z - (Cd + 2 * ((2 * ca * Ce + Cd) * Cs2) * a) * s * B ≤ f2 := by
  have hE0 : 0 ≤ E := hE.symm ▸ (by positivity)
  have hMN : M + Nn ≤ E / a := by rw [le_div_iff₀ ha, hE]; linarith
  have h1 : Cu + M ≤ (1 + 1 / a) * E := by
    rw [add_mul, one_mul, one_div, ← div_eq_inv_mul]
    exact add_le_add (by rw [hE]; linarith [mul_nonneg ha.le hM, mul_nonneg ha.le hNn]) (by linarith)
  have h3 : Z ≤ K * E + 2 * Ce * s ^ 2 * N2 := by
    have g1 : 2 * (Ce * (Cu + M)) ≤ 2 * Ce * ((1 + 1 / a) * E) := by
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Ce)]
    have e : K * E = 2 * Ce * ((1 + 1 / a) * E) + 48 * (E / a) := hK.symm ▸ (by ring)
    exact e.symm ▸ (by linarith)
  -- Charge both losses against a single application of the slice bound.
  have perturb : 2 * ca * Ce * s ^ 2 * N2 ≤ 2 * ca * Ce * s * N2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show s ^ 2 ≤ s by nlinarith) (by positivity)) hN2
  have shared := mul_le_mul_of_nonneg_left hsl (show 0 ≤ (2 * ca * Ce + Cd) * s by positivity)
  linarith only [hd, perturb, shared, mul_le_mul_of_nonneg_left h3 hca.le,
    mul_le_mul_of_nonneg_right hcaK hE0, mul_le_mul_of_nonneg_right hsmall hE0, hE0]
theorem sum_norm_sq_le_of_sub {ι : Type} (s₁ s₂ : Finset ι) (h : s₁ ⊆ s₂) (f g : ι → ℍ[ℝ]) (r : ι → ℝ)
    (hr : ∀ c, r c = ‖g c‖) : ∑ c ∈ s₁, ‖f c‖ ^ 2 ≤ 2 * ∑ c ∈ s₁, ‖f c - g c‖ ^ 2 + 2 * ∑ c ∈ s₂, r c ^ 2 := by
  have hs : ∑ c ∈ s₁, r c ^ 2 ≤ ∑ c ∈ s₂, r c ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs zero_le_two))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun c _ => ?_
  rw [hr]; simpa only [sub_add_cancel] using norm_add_sq_le (f c - g c) (g c)
theorem slice_norm_sq_arith (a Cs Cu M Nn P B N : ℝ) (ha : 0 < a) (hCu : 0 ≤ Cu) (hM : 0 ≤ M)
    (hP0 : 0 ≤ P) (hN : 0 ≤ N) (hP : P ≤ 2 * Nn + 2 * B) (hsl : N ≤ Cs * Real.sqrt (Cu + a * M + a * P)) :
    N ^ 2 ≤ Cs ^ 2 * (2 * (Cu + a * M + a * Nn) + 2 * a * B) := by
  have h1 := pow_le_pow_left₀ hN hsl 2; rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by
    linarith only [hCu, mul_nonneg ha.le hM, mul_le_mul_of_nonneg_left hP ha.le]) (sq_nonneg _))
open TopAverageCurl PlaquetteExpansion in
theorem sum_norm_variationCurl_sq_split (hodd : Odd F.blockSide) (S : Finset F.Cell) (X : F.GaugeField F.top)
    (R : F.FieldChain) (A : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    ∑ p ∈ innerPlaquettes S F.top, ‖variationCurl X v p‖ ^ 2 ≤
      2 * ∑ p ∈ innerPlaquettes S F.top, ‖variationCurl X (topLevelAverage R A) p‖ ^ 2 +
      48 * ∑ c ∈ bondsOver S S F.top, ‖linearPart R A F.top c.1 c.2 - (v c.1 c.2 : ℍ[ℝ])‖ ^ 2 := by
  let E x i := linearPart R A F.top x i - (v x i : ℍ[ℝ])
  have e (p) : variationCurl X v p - variationCurl X (topLevelAverage R A) p = -covariantCurlAt X E p := by
    simp only [variationCurl_eq_covariantCurlAt, coe_topLevelAverage, covariantCurlAt, E, BlockLines.adjointAction_sub]
    abel
  have h := sum_norm_sq_le_of_sub (innerPlaquettes S F.top) (innerPlaquettes S F.top) subset_rfl (variationCurl X v)
    (variationCurl X (topLevelAverage R A)) (fun q => ‖variationCurl X (topLevelAverage R A) q‖) (fun _ => rfl)
  simp only [e, norm_neg] at h
  rw [SharedProofs.bondsOver_self hodd]; linarith only [h, sum_covariantCurlAt_sq_le S X E]
theorem two_mul_mul_le_half (x s : ℝ) (hx : 0 ≤ x) (hs0 : 0 < s) (hs : s ≤ 1 / (4 * x + 1)) : 2 * x * s ≤ 1 / 2 := by
  have hp : 0 < 4 * x + 1 := by linarith
  rw [le_div_iff₀ hp] at hs; nlinarith

theorem coldTopSecondVariation (hCC : criticalChainsStatement) (hSN : sliceNormRadiusBoundStatement)
    (hDs : rotatedTopActionStatement) (hEs : topAverageCurlBoundStatement) : ApexStatement := by
  intro a ha; obtain ⟨c₁, Cs, L1, hc₁, hCs, hSl⟩ := hSN a ha
  obtain ⟨Ce, hCe, LE, hEL⟩ := hEs
  obtain ⟨θ, del, Ca, hθ, hθ8, hdel, hdel8, hCa, LC, hCCL⟩ := hCC a ha
  obtain ⟨LD, hDL⟩ := hDs a del ha hdel hdel8
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Ce * (1 + 1 / a) + 48 / a := ⟨_, rfl⟩
  have hKp : 0 < K := hK.symm ▸ (by positivity)
  obtain ⟨ca, hcaD⟩ : ∃ ca, ca = 1 / (4 * K) := ⟨_, rfl⟩; have hca : 0 < ca := hcaD.symm ▸ (by positivity)
  have hcaK : ca * K ≤ 1 / 4 := le_of_eq (by rw [hcaD]; field_simp)
  refine ⟨ca, θ, del, Ca, hca, hθ, hθ8, hdel, hdel8, hCa, max (max L1 LE) (max LC LD), fun L hodd hL => ?_⟩
  obtain ⟨⟨hL1, hLE⟩, hLC, hLD⟩ := (max_le_iff.mp hL).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨cE, hcE, hEF⟩ := hEL L hodd hLE
  obtain ⟨sL, CL, Ck, hsL, hCL, -, hmain, -⟩ := hCCL L hodd hLC
  obtain ⟨cD, CD, hcD, hCD, hD⟩ := hDL L hodd hLD CL hCL; let Cd := CD * (1 + Ca)
  have hCd : 0 < Cd := by unfold Cd; positivity
  let loss := (2 * ca * Ce + Cd) * Cs ^ 2
  have hloss : 0 ≤ loss := by unfold loss; positivity
  let C := max (Cd + 2 * loss * a) (a * CL); have hCp : 0 < C := lt_max_of_lt_right (mul_pos ha hCL)
  let σ₀ := min (min (min 1 c₁) (min cE sL)) (min cD (min (cD / Ca) (1 / (4 * loss + 1))))
  have hσ₀p : 0 < σ₀ :=
    lt_min (lt_min (lt_min one_pos hc₁) (lt_min hcE hsL)) (lt_min hcD (lt_min (by positivity) (by positivity)))
  refine ⟨CL, C, σ₀, hCL, hCp, hσ₀p, fun s r hs hsσ F m S hFL hamb hm hreg hCV V hcold => ?_⟩
  have hodd' : Odd F.blockSide := by rw [hFL]; exact hodd
  simp only [σ₀, le_min_iff] at hsσ; obtain ⟨⟨⟨hs1, hsc₁⟩, hscE, hssL⟩, hscD, hdiv, hl⟩ := hsσ
  have hsV : s < 2*s := by linarith only [hs]
  have hscD' : Ca * s ≤ cD := (le_div_iff₀' hCa).mp hdiv
  have hsmall := two_mul_mul_le_half loss s hloss hs hl
  obtain ⟨U, hU, hLB, hTs⟩ := hmain F m S hFL hamb hm hreg s V hs hssL hcold
  have hu := WeightedChartBound.sup_le hU.weighted
  have hd := hD F m S hFL hamb hm hreg s V hs hscD hcold; have hu' := hd U (hu.trans hscD')
  constructor
  · refine AnalyticCellShares.isBondAnalyticAt_of_unit fun k c X hk hX => ?_
    obtain ⟨T, hT⟩ := hTs k c X hk hX
    have hsmall : supWeightedNorm S del (referenceFieldChain S V) (T 0) ≤ cD := by
      refine (supWeightedNorm_le _ _ _ _ (Ca * s) fun y => ?_).trans hscD'
      rw [weightedNorm_congr S _ _ _ _ hT.eq_zero]; exact hU.weighted 0 y 0 (Or.inr rfl)
    have hV (b : F.Site F.top × Fin 4) (_ : b ∈ innerBonds S F.top) :
        AnalyticAt ℝ (fun z => (rotatedField (bondSpread c X z) V b.1 b.2 : ℍ[ℝ])) 0 := by
      simp only [rotatedField, Submonoid.coe_mul]
      exact (analyticAt_expUnit_of_analyticAt
        (ColdStepAtMirrorFrames.FrameCurves.analyticAt_bondSpread c X b.1 b.2)).mul analyticAt_const
    refine (RotatedTopAction.analyticAt_chartAction_vary hodd' a _ (fun z => rotatedField (bondSpread c X z) V)
      hV hT.analytic_fine hT.analytic_coarse (hd _ hsmall).1).congr ?_
    filter_upwards [hT.isCritical (2*s) hsV] with z hz
    obtain ⟨s', h1, h2, h3, h4, h5⟩ := hz; exact (hCV s' V _ h1 h2 h3 h4 _ h5).symm
  intro v hv
  have hΨ := RotatedTopAction.analyticAt_chartAction_vary (S := S)
    (C := fun x : ChartValues S × ℝ => chartOfValues S U x.1) (p₀ := (chartValues S U, 0))
    hodd' a (referenceFieldChain S V)
    (fun x => rotatedField (fun y i => x.2 • v y i) V)
    (fun b _ => by
      simp only [rotatedField, Submonoid.coe_mul]
      refine (analyticAt_expUnit_of_analyticAt ?_).mul analyticAt_const
      exact analyticAt_snd.smul analyticAt_const)
    (fun b hb => (analyticAt_chartOfValues_fine S U _ hb).comp analyticAt_fst)
    (fun j hj b hb => (analyticAt_chartOfValues_coarse S U _ hj hb).comp analyticAt_fst)
    (by rw [chartOfValues_chartValues]; exact hu'.1)
  obtain ⟨hD2, hD1⟩ := hu'.2 θ hLB v
  obtain ⟨A, hA, e1, e2⟩ := derivs_minimalAction s r a θ del Ca CL s (2*s) Ck hodd' S V U v hsV
    hv hU.critical hTs (fun s' v' h1 h2 h3 h4 U' h5 => hCV s' V v' h1 h2 h3 h4 U' h5) hΨ
  rw [e1, e2]
  have hB0 : 0 ≤ ∑ b ∈ innerBonds S F.top, ‖v b.1 b.2‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hB1 : 0 ≤ ∑ b ∈ innerBonds S F.top, ‖v b.1 b.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  constructor
  · have hd : rotatedTopQuadraticForm a S (referenceFieldChain S V) A v - (CD * (1 + Ca)) * s *
      (weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2 + ∑ b ∈ innerBonds S F.top,
      ‖v b.1 b.2‖ ^ 2) ≤ deriv (deriv fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove U A τ)
      (rotatedField (fun y i => τ • v y i) V)) 0 := by
      have h1 := (abs_le.1 (hD2 A)).1
      have h2 : 0 ≤ _root_.YangMills.Construction.BlockAverages.weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2 +
          ∑ b ∈ innerBonds S F.top, ‖v b.1 b.2‖ ^ 2 := by positivity
      have h3 : CD * (s + supWeightedNorm S del (referenceFieldChain S V) U) ≤ CD * (1 + Ca) * s := by
        have : s + supWeightedNorm S del (referenceFieldChain S V) U ≤ (1 + Ca) * s := by linarith only [hu]
        simpa only [mul_assoc CD (1 + Ca)] using mul_le_mul_of_nonneg_left this hCD.le
      linarith only [h1, mul_le_mul_of_nonneg_right h3 h2]
    -- Only the tangent of this critical chain needs the slice and top-curl estimates.
    have hsl := hSl F m S hodd' (hFL ▸ hL1) hamb hm hreg s V hs hsc₁ hcold (fun _ => 0) 0 0 0
      (by norm_num) (by norm_num) (fun _ _ => by simp) A hA
    simp only [classWeight_zero, quadraticFormNormSq, oneSiteWeights, one_mul] at hsl
    have he := hEF F m S hFL hamb hm hreg s V hs hscE hcold A
    have hP := sum_norm_sq_le_of_sub (bondsOver S S F.top) (innerBonds S F.top) (Finset.filter_subset _ _)
      (fun c => linearPart (referenceFieldChain S V) A F.top c.1 c.2) (fun c => (v c.1 c.2 : ℍ[ℝ]))
      (fun c => ‖v c.1 c.2‖) (fun _ => rfl)
    have hN := slice_norm_sq_arith a Cs _ _ _ _ _ _ ha (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) (_root_.YangMills.Construction.CoordinateSeminorms.weightedNorm_nonneg _ _ _ _) hP
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hsl)
    have hz := sum_norm_variationCurl_sq_split hodd' S V (referenceFieldChain S V) A v
    have hres := second_variation_arith a ca K Ce (Cs ^ 2) Cd s _ _ _ _ _ _ _ _ _ ha hca hK hcaK hCe
      hCd.le hs hs1 rfl (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity) hd hN he hz hsmall
    have hcost : Cd + 2 * loss * a ≤ C := le_max_left _ _
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hs.le) hB0) _).trans hres
  · exact hD1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) hB1)
end YangMills.Construction.BlockAverages.ColdTopSecondVariation
