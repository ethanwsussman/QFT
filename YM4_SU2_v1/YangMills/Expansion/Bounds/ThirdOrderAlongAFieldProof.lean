import Mathlib.Algebra.QuadraticDiscriminant
import YangMills.Foundations.Analysis.FiniteProductMoments
import YangMills.Minimizers.Chains.SitesOfAPatch
import YangMills.Response.Bounds.AGapAmongFinitelyManyPointsProof
import YangMills.Polymers.Bounds.CovarianceOnTheOpenBalls
import YangMills.Response.Bounds.CumulantOfMomentsUnderAShiftProof
namespace YangMills.Construction.Cumulants
open MeasureTheory Finset YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
theorem cellSupDist_triangle_real {F : BlockFrame} (x y z : F.Cell) :
    (cellSupDist x z : ℝ) ≤ (cellSupDist x y : ℝ) + (cellSupDist y z : ℝ) := by
  exact_mod_cast PatchLocality.cellSupDist_triangle x y z
open FiniteProductMoments
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] in
private theorem product_moment {M k : ℕ} (hk : k ≠ 0) (s : Finset (Fin M)) (u : Fin M → Ω → ℝ) (A : Fin M → ℝ)
    (hm : ∀ i ∈ s, HasAllMoments ν (u i) ∧ 0 ≤ A i ∧ ∫ ω, |u i ω| ^ (k * s.card) ∂ν ≤ A i ^ (k * s.card)) :
    HasLpBound ν k (fun ω => ∏ i ∈ s, u i ω) (∏ i ∈ s, A i) := by
  have hA (i) (hi : i ∈ s) := (hm i hi).2.1
  have hp := HasAllMoments.prod s (u := u) (fun i hi => (hm i hi).1)
  refine HasLpBound.of_moment hk hp.aesm (prod_nonneg hA) (hp.integrable_pow _) ?_
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (prod_nonneg hA) _)).1
  rw [ofReal_integral_eq_lintegral_ofReal (hp.integrable_pow k) (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _)]
  have h := lintegral_enorm_prod_le_of_moments ν s le_rfl (fun i ω => u i ω ^ k)
    (fun i => A i ^ k) (fun i hi => pow_nonneg (hA i hi) _)
    (fun i hi => by simpa only [abs_pow, ← pow_mul] using (hm i hi).1.integrable_pow (k * s.card))
    (fun i hi => by simpa only [abs_pow, ← pow_mul] using (hm i hi).2.2)
  simpa only [Real.enorm_eq_ofReal_abs, prod_pow, abs_pow] using h
section Gradients
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem bondGradNorm_prod_le {M : ℕ} {O : Set (BondField ι)} (hO : IsOpen O)
    (G : Fin M → BondField ι → ℝ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) O)
    (U : Finset (Fin M)) (b : ι) {η : BondField ι} (hη : η ∈ O) : bondGradNorm (fun ζ => ∏ i ∈ U, G i ζ) b η ≤
      ∑ i ∈ U, (∏ j ∈ U.erase i, |G j η|) * bondGradNorm (G i) b η := by
  have hd : HasFDerivAt (fun ζ => ∏ i ∈ U, G i ζ)
    (∑ i ∈ U, (∏ j ∈ U.erase i, G j η) • fderiv ℝ (G i) η) η := HasFDerivAt.finsetProd fun i _ =>
    (((hG i).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hη)).hasFDerivAt
  unfold bondGradNorm; rw [hd.fderiv, ContinuousLinearMap.finsetSum_comp]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs, abs_prod]
end Gradients
variable {ι : Type} [Fintype ι] {M : ℕ} in
theorem bondDoubleSum_le_of_gap (κ ell W uf ug : ℝ) (hκ : 0 < κ) (huf : 0 ≤ uf) (hug : 0 ≤ ug) (hW : 0 ≤ W)
    (d : ι → ι → ℝ) (dz : Fin M → ι → ℝ) (U V : Finset (Fin M))
    (Nf Ng : ι → ℝ) (hNf0 : ∀ b, 0 ≤ Nf b) (hNg0 : ∀ b, 0 ≤ Ng b)
    (hNf : ∀ b, Nf b ≤ uf * ∑ i ∈ U, Real.exp (-(2 * κ * dz i b)))
    (hNg : ∀ b, Ng b ≤ ug * ∑ j ∈ V, Real.exp (-(2 * κ * dz j b)))
    (hgap : ∀ i ∈ U, ∀ j ∈ V, ∀ b b', ell ≤ dz i b + d b b' + dz j b')
    (hsum : ∀ i, ∑ b, Real.exp (-(κ * dz i b)) ≤ W) : ∑ b, ∑ b', Nf b * Real.exp (-(κ * d b b')) * Ng b' ≤
      uf * ug * ((U.card : ℝ) * W) * ((V.card : ℝ) * W) * Real.exp (-(κ * ell)) := by
  set c := Real.exp (-(κ * ell)) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  let A (S : Finset (Fin M)) (b : ι) := ∑ i ∈ S, Real.exp (-(κ * dz i b))
  have mass (S : Finset (Fin M)) : ∑ b, A S b ≤ (S.card : ℝ) * W := by
    unfold A; rw [sum_comm]
    simpa [nsmul_eq_mul] using sum_le_card_nsmul S (fun i => ∑ b, Real.exp (-(κ * dz i b))) W (fun i _ => hsum i)
  have hterm (b b') : Nf b * Real.exp (-(κ * d b b')) * Ng b' ≤ uf * ug * c * (A U b * A V b') := by
    have he := (Real.exp_pos (-(κ * d b b'))).le
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hNf b) he) (hNg b') (hNg0 b')
      (mul_nonneg ((hNf0 b).trans (hNf b)) he)).trans ?_
    calc
      _ = uf * ug * ((∑ i ∈ U, Real.exp (-(2 * κ * dz i b))) * Real.exp (-(κ * d b b')) *
          (∑ j ∈ V, Real.exp (-(2 * κ * dz j b')))) := by ring
      _ ≤ _ := by
        rw [mul_assoc (uf * ug) c]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg huf hug)
        unfold A; rw [sum_mul, sum_mul_sum, sum_mul_sum, mul_sum]
        refine sum_le_sum fun i hi => ?_; rw [mul_sum]
        refine sum_le_sum fun j hj => ?_; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hc, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          nlinarith [mul_le_mul_of_nonneg_left (hgap i hi j hj b b') hκ.le])
  have hV : 0 ≤ ∑ b, A V b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc
    _ ≤ ∑ b, ∑ b', uf * ug * c * (A U b * A V b') := sum_le_sum fun b _ => sum_le_sum fun b' _ => hterm b b'
    _ = uf * ug * c * ((∑ b, A U b) * ∑ b, A V b) := by rw [sum_mul_sum, mul_sum]; simp only [mul_sum]
    _ ≤ uf * ug * c * (((U.card : ℝ) * W) * ((V.card : ℝ) * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mass U) (mass V) hV (mul_nonneg (Nat.cast_nonneg _) hW))
        (mul_nonneg (mul_nonneg huf hug) hc0)
    _ = _ := by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] in
theorem ballL2Norm_bondGradNorm_prod_le {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} {O : Set (BondField ι)}
    (hO : IsOpen O) {ν : Measure (BondField ι)} [IsProbabilityMeasure ν] (hae : ∀ᵐ η ∂ν, η ∈ O)
    (hmean : ∀ f : BondField ι → ℝ, ∫ η, f η ∂ν = ballExpectation r Ψ f)
    (haes : ∀ {φ : BondField ι → ℝ}, ContinuousOn φ O → AEStronglyMeasurable φ ν)
    {M : ℕ} (G : Fin M → BondField ι → ℝ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) O)
    (hGm : ∀ i, HasAllMoments ν (G i)) (b : ι) (hPm : ∀ i, HasAllMoments ν (bondGradNorm (G i) b))
    (a : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i) (sx : ℝ) (hsx : 0 ≤ sx) (e : Fin M → ℝ) (he : ∀ i, 0 ≤ e i)
    (U : Finset (Fin M)) (hval : ∀ i ∈ U, ∫ η, |G i η| ^ (2 * U.card) ∂ν ≤ a i ^ (2 * U.card))
    (hgrad : ∀ i ∈ U, ∫ η, |bondGradNorm (G i) b η| ^ (2 * U.card) ∂ν ≤ (a i * sx * e i) ^ (2 * U.card)) :
    Integrable (fun η => bondGradNorm (fun ζ => ∏ i ∈ U, G i ζ) b η ^ 2) ν ∧
    ballL2Norm r Ψ (bondGradNorm (fun ζ => ∏ i ∈ U, G i ζ) b) ≤ (∏ i ∈ U, a i) * sx * ∑ i ∈ U, e i := by
  let P := bondGradNorm (fun ζ => ∏ i ∈ U, G i ζ) b
  let Tt (i : Fin M) (η : BondField ι) := (∏ j ∈ U.erase i, |G j η|) * bondGradNorm (G i) b η
  let D := ∏ i ∈ U, a i
  have hterm (i) (hi : i ∈ U) : HasLpBound ν 2 (Tt i) (D * sx * e i) := by
    let w := Function.update (fun j η => |G j η|) i (bondGradNorm (G i) b)
    let B := Function.update a i (a i * sx * e i)
    have h : HasLpBound ν 2 (fun η => ∏ j ∈ U, w j η) (∏ j ∈ U, B j) := by
      refine product_moment (by decide) U w B fun j hj => ?_; by_cases hji : j = i
      · simp only [w, B, hji, Function.update_self]
        exact ⟨hPm i, mul_nonneg (mul_nonneg (ha i) hsx) (he i), hgrad i hi⟩
      · simp only [w, B, Function.update_of_ne hji, abs_abs]; exact ⟨(hGm j).abs, ha j, hval j hj⟩
    refine h.congr_le (fun η => ?_) (le_of_eq ?_)
    · unfold w
      rw [← Finset.prod_apply, prod_update_of_mem hi, sdiff_singleton_eq_erase, Pi.mul_apply, Finset.prod_apply]
      exact mul_comm _ _
    · unfold B D
      rw [prod_update_of_mem hi, sdiff_singleton_eq_erase, ← mul_prod_erase U _ hi]; ring
  have hsum := HasLpBound.sum (by decide : 1 ≤ 2) U hterm
  have hpt : ∀ᵐ η ∂ν, ‖P η‖ ≤ ‖∑ i ∈ U, Tt i η‖ := by
    filter_upwards [hae] with η hη
    rw [Real.norm_of_nonneg (LocalCalculus.bondGradNorm_nonneg _ _ _), Real.norm_eq_abs]
    exact (bondGradNorm_prod_le hO G hG U b hη).trans (le_abs_self _)
  have hp : HasLpBound ν 2 P (D * sx * ∑ i ∈ U, e i) := by
    have hprod := contDiffOn_prod (t := U) (f := G) fun i _ => hG i
    have hP : AEStronglyMeasurable P ν := haes (ColdStepAtMirrorFrames.bondGradNorm_continuousOn_of_isOpen hO hprod b)
    rw [mul_sum]; exact ⟨hsum.1, hsum.2.1.of_le hP hpt, (eLpNorm_mono_ae hP hpt).trans hsum.2.2⟩
  have hm := hp.moment (by decide); simp only [sq_abs] at hm; unfold ballL2Norm
  rw [← hmean]; exact ⟨hm.1, (Real.sqrt_le_left hp.1).2 hm.2⟩
-- Bound
theorem cumulantDecayBound_holds (hCov : ConvexObservables.covarianceOpenBallsStatement)
    (hAcross : CumulantSmallAcrossGap) (hGap : FiniteMetricGap.ExistsGapAmongFinitePoints)
    (hLaw : ConvexObservables.normalizedBallLawIsProbabilityStatement) (hWt : CellCounting.ExpDecaySumBounded) :
    cumulantDecayBound := fun N κ lam hκ hlam => by
  obtain ⟨W, hW0, hW⟩ := hWt N κ hκ
  set t : ℕ → ℝ := fun M => partitionWeightSum M * (4 / lam * (M : ℝ) ^ 2 * W ^ 2) with ht
  have hpc (M) : 0 ≤ partitionWeightSum M := sum_nonneg fun π _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht0 (M) : 0 ≤ t M := mul_nonneg (hpc M) (by positivity)
  refine ⟨∑ M ∈ range 10, t M, sum_nonneg fun M _ => ht0 M, ?_⟩
  intro F ι _ _ y ρ x p Ψ K hρ hx hcut hN hconv M H Z h Cq hM hM9 hobs
  have hh := fun i => (hobs i).amplitude_nonneg
  have hq := fun i => (hobs i).constants_nonneg; have hWs := hW F ι y hN
  obtain ⟨hprob, hmean, hiff, hae, -, -, -, -, -, -, -⟩ := hLaw ι ρ p Ψ hρ hcut hconv.smooth.continuous
  set r := cutoffFactor ρ p with hr; set ν := ConvexObservables.normalizedBallLaw r Ψ with hν
  set O : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ} with hOdef
  have hOo : IsOpen O := YangMills.isOpen_coordinateNorm_lt ρ; have hae' : ∀ᵐ η ∂ν, η ∈ O := hae
  have haes {φ : BondField ι → ℝ} (hφ : ContinuousOn φ O) : AEStronglyMeasurable φ ν :=
    ConvexObservables.aestronglyMeasurable_of_continuousOn_ae_open hOo hae' hφ
  choose H₀ hH₀ using fun i => (hobs i).hasLocalSize.2
  set G : Fin M → BondField ι → ℝ := fun i η => H i η - H₀ i with hGdef
  have hG (i) : ContDiffOn ℝ 1 (G i) O := (hobs i).smooth.sub contDiffOn_const
  set c : Fin M → ℝ := fun i => sizeConstantSum (Cq i) M with hc
  set a : Fin M → ℝ := fun i => c i * h i with hadef
  have hCq (i) (q) (hqM : q ≤ 2 * M) : Cq i q ≤ c i := le_sizeConstantSum (hq i) hqM
  have ha (i) : 0 ≤ a i := mul_nonneg ((hq i 0).trans (hCq i 0 (Nat.zero_le _))) (hh i)
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hGm (i) : HasAllMoments ν (G i) := by
    refine ⟨haes (hG i).continuousOn, fun q => ?_⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · simp
    · exact (hiff _).mpr (hH₀ i q hq1).1.1
  have grad_eq (i) b : bondGradNorm (G i) b = bondGradNorm (H i) b := funext fun η => by
    simp only [G, bondGradNorm, fderiv_sub_const]
  have hPm (b) (i) : HasAllMoments ν (bondGradNorm (G i) b) := by
    refine ⟨haes (ColdStepAtMirrorFrames.bondGradNorm_continuousOn_of_isOpen hOo (hG i) b), fun q => ?_⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · simp
    · exact (grad_eq i b).symm ▸ (hiff _).mpr ((hH₀ i q hq1).2 b).1
  have hval (i) (q) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * M) : ∫ η, |G i η| ^ q ∂ν ≤ a i ^ q := by
    rw [hmean]; refine (hH₀ i q hq1).1.2.trans (pow_le_pow_left₀ (mul_nonneg (hq i q) (hh i)) ?_ q)
    exact mul_le_mul_of_nonneg_right (hCq i q hq2) (hh i)
  have hgr (b) (i) (q) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * M) : ∫ η, |bondGradNorm (G i) b η| ^ q ∂ν ≤
      (a i * Real.sqrt x * Real.exp (-(2 * κ * (cellSupDist (y b) (Z i) : ℝ)))) ^ q := by
    rw [hmean, grad_eq i b]; refine ((hH₀ i q hq1).2 b).2.trans (pow_le_pow_left₀ ?_ ?_ q)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hq i q) hsx) (hh i)) (Real.exp_pos _).le
    · rw [mul_right_comm (Cq i q)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCq i q hq2) (hh i)) hsx) (Real.exp_pos _).le
  set mo : Finset (Fin M) → ℝ := fun J => ∫ η, ∏ l ∈ J, G l η ∂ν with hmo
  have hcum : cumulantFromMoments r Ψ H = MomentLaw.jointCumulant ν G := by
    have shift := MomentLaw.jointCumulant_add_const (μ := ν) hM G H₀ fun a J =>
      (HasAllMoments.prod J (u := fun i η => G i η + a i)
        (fun i _ => (hGm i).add (HasAllMoments.const (a i)))).integrable
    rw [← shift]; have hm (g) : (∫ η, g η ∂ν) = ballExpectation r Ψ g := hmean g
    simp only [MomentLaw.jointCumulant, cumulantFromMoments, hGdef, sub_add_cancel, hm]
  have hmo0 : mo ∅ = 1 := by simp [hmo]
  have hbound (U) : |mo U| ≤ ∏ l ∈ U, a l := by
    have hcard := card_finset_fin_le U
    have h1 := product_moment (ν := ν) (by decide : 1 ≠ 0) U G a
      fun i hi => ⟨hGm i, ha i, hval i _ (by have := card_pos.mpr ⟨i, hi⟩; omega) (by omega)⟩
    exact abs_integral_le_integral_abs.trans (by simpa only [pow_one] using (h1.moment (by decide)).2)
  have hne : (univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup univ hne (fun i => univ.sup fun j => cellSupDist (Z i) (Z j))
  obtain ⟨j₀, -, hj₀⟩ := exists_mem_eq_sup univ hne (fun j => cellSupDist (Z i₀) (Z j))
  have hdiam : ConvexObservables.cellsDiameter Z = cellSupDist (Z i₀) (Z j₀) := by
    rw [ConvexObservables.cellsDiameter, hi₀, hj₀]
  have hdist : IsPseudoMetricOnBonds fun z z' : F.Cell => (cellSupDist z z' : ℝ) :=
    ⟨fun z => by simp [BlockLines.cellSupDist_self], fun z z' => by rw [BlockLines.cellSupDist_comm],
      cellSupDist_triangle_real⟩
  obtain ⟨A, hA, hA', hAgap⟩ := hGap M F.Cell (fun z z' => (cellSupDist z z' : ℝ)) Z i₀ j₀ hM
    hdist.self hdist.symm hdist.triangle
  set ell : ℝ := (ConvexObservables.cellsDiameter Z : ℝ) / 8 with hell
  have hsep : ell ≤ (cellSupDist (Z i₀) (Z j₀) : ℝ) / ((M : ℝ) - 1) := by
    rw [hell, hdiam]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [(show (2 : ℝ) ≤ M by exact_mod_cast hM)])
      (by linarith [(show (M : ℝ) ≤ 9 by exact_mod_cast hM9)])

  set cc : ℝ := 4 / lam * (M : ℝ) ^ 2 * W ^ 2 with hcc; have hcc0 : 0 ≤ cc := by positivity
  set ε : ℝ := cc * Real.exp (-(κ * ell)) with hε; have hε0 : 0 ≤ ε := mul_nonneg hcc0 (Real.exp_pos _).le
  have hm : 0 < x * lam / 4 := by positivity
  have hnear (J) : |mo J - mo (J ∩ A) * mo (J \ A)| ≤ ε * ∏ l ∈ J, a l := by
    set U := J ∩ A with hU; set V := J \ A with hV
    have grad (S : Finset (Fin M)) (b : ι) :=
      have hS := card_finset_fin_le S
      ballL2Norm_bondGradNorm_prod_le hOo hae' hmean haes G hG hGm b (hPm b) a ha (Real.sqrt x) hsx
        (fun i => Real.exp (-(2 * κ * (cellSupDist (y b) (Z i) : ℝ)))) (fun _ => (Real.exp_pos _).le) S
        (fun i hi => hval i _ (by have := card_pos.mpr ⟨i, hi⟩; omega) (by omega))
        (fun i hi => hgr b i _ (by have := card_pos.mpr ⟨i, hi⟩; omega) (by omega))
    have hcov := hCov ι ρ (x * lam / 4) κ (fun b b' => (cellSupDist (y b) (y b') : ℝ)) Ψ K p hρ hm hκ.le
      hcut ⟨fun a => hdist.self (y a), fun a b => hdist.symm (y a) (y b),
        fun a b c => hdist.triangle (y a) (y b) (y c)⟩ hconv
      (fun ζ => ∏ i ∈ U, G i ζ) (fun ζ => ∏ i ∈ V, G i ζ)
      (contDiffOn_prod (t := U) (f := G) fun i _ => hG i)
      (contDiffOn_prod (t := V) (f := G) fun i _ => hG i) (HasAllMoments.prod U fun i _ => hGm i).integrable_sq
      (HasAllMoments.prod V fun i _ => hGm i).integrable_sq (fun b => (grad U b).1) (fun b => (grad V b).1)
    set DU := ∏ i ∈ U, a i with hDU; set DV := ∏ i ∈ V, a i with hDV
    have hDU0 : 0 ≤ DU := prod_nonneg fun i _ => ha i
    have hDV0 : 0 ≤ DV := prod_nonneg fun i _ => ha i
    have hgap := bondDoubleSum_le_of_gap κ ell W (DU * Real.sqrt x) (DV * Real.sqrt x) hκ
      (by positivity) (by positivity) hW0 (fun b b' : ι => (cellSupDist (y b) (y b') : ℝ))
      (fun i b => (cellSupDist (y b) (Z i) : ℝ)) U V
      (fun b => ballL2Norm r Ψ (bondGradNorm (fun ζ => ∏ i ∈ U, G i ζ) b))
      (fun b => ballL2Norm r Ψ (bondGradNorm (fun ζ => ∏ i ∈ V, G i ζ) b))
      (fun b => Real.sqrt_nonneg _) (fun b => Real.sqrt_nonneg _) (fun b => (grad U b).2) (fun b => (grad V b).2)
      (by
        intro i hi j hj b b'; have hiA : i ∈ A := (mem_inter.mp hi).2
        have h1 : ell ≤ (cellSupDist (Z i) (Z j) : ℝ) := hsep.trans (hAgap i hiA j (mem_sdiff.mp hj).2)
        have h2 := cellSupDist_triangle_real (Z i) (y b) (Z j)
        rw [BlockLines.cellSupDist_comm (Z i) (y b)] at h2
        linarith [cellSupDist_triangle_real (y b) (y b') (Z j)])
      (fun i => hWs (Z i))
    have hdiff : mo J - mo U * mo V = ballCovariance r Ψ (fun ζ => ∏ i ∈ U, G i ζ) (fun ζ => ∏ i ∈ V, G i ζ) := by
      simp only [ballCovariance, ← hmean, hmo, hU, hV, prod_inter_mul_prod_sdiff]
    refine hdiff.symm ▸ hcov.trans ((mul_le_mul_of_nonneg_left hgap (inv_pos.mpr hm).le).trans ?_)
    have hsplit : DU * DV = ∏ l ∈ J, a l := prod_inter_mul_prod_sdiff J A a
    have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hcount : (U.card : ℝ) * V.card ≤ (M : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul (card_finset_fin_le U) (card_finset_fin_le V)
    calc
      _ = 4 / lam * ((U.card : ℝ) * V.card) * W ^ 2 * Real.exp (-(κ * ell)) * (DU * DV) := by
          have hx' := hx.ne'; have hl' := hlam.ne'
          rw [show DU * Real.sqrt x * (DV * Real.sqrt x) = DU * DV * x from by rw [mul_mul_mul_comm, hxx]]
          field_simp
      _ ≤ 4 / lam * (M : ℝ) ^ 2 * W ^ 2 * Real.exp (-(κ * ell)) * (DU * DV) := by gcongr
      _ = ε * ∏ l ∈ J, a l := by rw [hsplit, hε, hcc]
  have hfinal := hAcross M A mo a ε hA hA' hmo0 ha hε0 hbound hnear
  have hle : t M ≤ ∑ j ∈ range 10, t j := single_le_sum (f := t) (fun j _ => ht0 j) (mem_range.mpr (by omega))
  have ha0 : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => ha i; rw [hcum]
  refine hfinal.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle ha0) (Real.exp_pos _).le))
  rw [hε, hell, ht, hcc, show κ * ((ConvexObservables.cellsDiameter Z : ℝ) / 8) =
    κ / 8 * (ConvexObservables.cellsDiameter Z : ℝ) by ring]
  ring
end YangMills.Construction.Cumulants

set_option linter.unusedSectionVars false
open MeasureTheory YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.BondIntegration YangMills.Construction.Cumulants YangMills.Construction.ConvexObservables YangMills.Construction.Interpolation YangMills.Construction.Estimates
namespace YangMills.Construction.Estimates
open ResponseInTheExpansion.SecondOrderSlotMean
open ProbabilityTheory in
private theorem covariance_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b c : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∫ ω, |f ω - c| ^ 2 ∂μ ≤ a ^ 2) (hv : ∫ ω, |g ω| ^ 2 ∂μ ≤ b ^ 2) :
    |(∫ ω, (f * g) ω ∂μ) - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤ a * b := by
  rw [← covariance_eq_sub hf hg]
  have h1 := variance_le_expectation_sq (X := fun ω => f ω - c) (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)
  rw [variance_sub_const hf.aestronglyMeasurable] at h1
  have h2 := variance_le_expectation_sq hg.aestronglyMeasurable; simp only [Pi.pow_apply] at h1 h2
  simp only [sq_abs] at hu hv
  have hd : discrim (variance f μ) (2 * covariance f g μ) (variance g μ) ≤ 0 := by
    apply discrim_le_zero; intro t; have h := variance_nonneg ((fun ω => t * f ω) + g) μ
    rw [variance_add (hf.const_mul t) hg, variance_const_mul, covariance_const_mul_left] at h; linarith
  unfold discrim at hd
  have hp := mul_le_mul (h1.trans hu) (h2.trans hv) (variance_nonneg g μ) (sq_nonneg a)
  exact le_of_sq_le_sq (by rw [sq_abs, mul_pow]; linarith) (mul_nonneg ha hb)

private theorem diameter_bound {F : BlockFrame} {Y Z B : F.Cell} :
    cellsDiameter ![Y,Z,B] ≤ 2 * max (cellSupDist B Y) (cellSupDist B Z) := by
  have h (i : Fin 3) : cellSupDist B (![Y, Z, B] i) ≤ max (cellSupDist B Y) (cellSupDist B Z) := by
    fin_cases i <;> simp [PatchLocality.cellSupDist_self]
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  rw [two_mul]; apply (PatchLocality.cellSupDist_triangle _ B _).trans
  rw [PatchLocality.cellSupDist_comm _ B]; exact Nat.add_le_add (h i) (h j)

theorem covarianceWithFieldDerivativeDecay_of_cumulants (hC : Cumulants.cumulantDecayBound)
    (hE : Cumulants.lowOrderCumulantFormulas) (hm : BondIntegration.integrationByPartsAlongFieldStatement)
    (hlaw : ConvexObservables.normalizedBallLawIsProbabilityStatement) :
    Estimates.CovarianceWithFieldDerivativeDecay := fun N κ lam hκ hlam => by
  obtain ⟨Tn, hTn, hcum⟩ := hC N κ lam hκ hlam; refine ⟨Tn + 1, by positivity, ?_⟩
  intro F ι _ _ y ρ x p Ψ K hρ hx hp hN hK A H z Y Z CA CH α h s u hs hu obs obsH obsS hz hby hAclosed hHclosed
  have hα := obs.amplitude_nonneg; have hh := obsH.amplitude_nonneg
  have hCA := obs.constants_nonneg; have hCH := obsH.constants_nonneg
  have hΨ : ContDiff ℝ 1 Ψ := hK.smooth.of_le (by norm_num)
  obtain ⟨l1, l2, l3, l4, -⟩ := hlaw ι ρ p Ψ hρ hp hΨ.continuous; haveI := l1
  have hopen : IsOpen {η : BondField ι | ∀ b, ‖η b‖ < ρ} := YangMills.isOpen_coordinateNorm_lt ρ
  have aesm : ∀ {f : BondField ι → ℝ}, ContinuousOn f {η | ∀ b, ‖η b‖ < ρ} →
      AEStronglyMeasurable f (normalizedBallLaw (cutoffFactor ρ p) Ψ) :=
    fun {f} hf => ConvexObservables.aestronglyMeasurable_of_continuousOn_ae_open hopen l4 hf
  let μ := normalizedBallLaw (cutoffFactor ρ p) Ψ
  have fromMoment {f : BondField ι → ℝ} {B : ℝ} (hc : ContinuousOn f {η | ∀ b, ‖η b‖ < ρ})
      (hb : MomentBound (cutoffFactor ρ p) Ψ f 2 B) : MemLp f 2 μ := by
    simpa only [Nat.cast_ofNat] using
      (FiniteProductMoments.memLp_nat_iff_integrable_abs_pow (k := 2) (by decide) (aesm hc)).2 ((l3 _).2 hb.1)
  have ofSize {Cq : ℕ → ℝ} {a : ℝ} {P : F.Cell} {f : BondField ι → ℝ}
      (o : SizedObservable ρ x κ (cutoffFactor ρ p) Ψ y Cq a P f) : MemLp f 2 μ := by
    obtain ⟨f₀, hmo⟩ := o.hasLocalSize.2
    have h1 := fromMoment (o.smooth.continuousOn.sub continuousOn_const) (hmo 2 (by norm_num)).1
    simpa [Pi.add_def] using h1.add (memLp_const f₀)
  have along_cont : ∀ {f : BondField ι → ℝ}, ContDiffOn ℝ 1 f {η | ∀ b, ‖η b‖ < ρ} → ∀ b,
      ContinuousOn (fieldDerivative b (z b) f) {η | ∀ b, ‖η b‖ < ρ} := fun {f} hf b => by
    apply (hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
    exact @fun η hη => ContinuousAt.continuousWithinAt
      ((ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b).continuous.continuousAt.comp
        ((hby b _ (hη b).le).continuousAt.comp (f := fun ξ : BondField ι => ξ b) (continuous_apply b).continuousAt))
  have iA := ofSize obs; have iH := ofSize obsH
  have deriv_moment {C : ℕ → ℝ} {a : ℝ} {P : F.Cell} {G : BondField ι → ℝ} (o : SizedObservable ρ x κ
    (cutoffFactor ρ p) Ψ y C a P G) (b : ι) : MomentBound (cutoffFactor ρ p) Ψ (fieldDerivative b (z b) G) 2
    (s * u b / Real.sqrt x * (C 2 * Real.sqrt x * a * Real.exp (-(2 * κ * (cellSupDist (y b) P : ℝ))))) := by
    let D := s * u b / Real.sqrt x
    obtain ⟨_, hmo⟩ := o.hasLocalSize.2
    have grad := (hmo 2 (by decide)).2 b
    refine MomentBound.of_ae_le l2 l3 (aesm (along_cont o.smooth b))
      (((l3 _).2 grad.1).const_mul (D ^ 2)) (l4.mono fun η hη => ?_) ?_
    · have h := LocalCalculus.abs_fderiv_bondVariation_le G b η (z b (η b))
      have hn : 0 ≤ bondGradNorm G b η := norm_nonneg _
      change _ ≤ D ^ 2 * |bondGradNorm G b η| ^ 2; rw [← mul_pow, abs_of_nonneg hn, mul_comm D]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (mul_le_mul_of_nonneg_left (hz b _ (hη b)) hn)) 2
    · rw [BallExpectation.const_mul, mul_pow]; exact mul_le_mul_of_nonneg_left grad.2 (sq_nonneg _)
  have iHb (b) := fromMoment (along_cont obsH.smooth b) (deriv_moment obsH b)
  have iAb (b) := fromMoment (along_cont obs.smooth b) (deriv_moment obs b)
  have parts (b) (G : BondField ι → ℝ) (hG : ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 1 G η) :
      ballExpectation (cutoffFactor ρ p) Ψ (fieldDerivative b (z b) G) =
        ballExpectation (cutoffFactor ρ p) Ψ (fun η => G η * fieldScore p Ψ b (z b) η) := by
    unfold ballExpectation; rw [(hm ι ρ p Ψ G b (z b) hρ hp hΨ hG (hby b)).2]
  have hscore (b) : ballExpectation (cutoffFactor ρ p) Ψ (fieldScore p Ψ b (z b)) = 0 := by
    have h := parts b (fun _ => 1) (fun _ _ => contDiffAt_const)
    simpa [fieldDerivative, bondPartialDeriv, ← l2] using h.symm
  -- Apply integration by parts to the product and its two factors.
  have per_bond (b) : ballCovariance (cutoffFactor ρ p) Ψ A (fieldDerivative b (z b) H) =
      ballThirdCumulant (cutoffFactor ρ p) Ψ A H (fieldScore p Ψ b (z b)) -
        ballCovariance (cutoffFactor ρ p) Ψ H (fieldDerivative b (z b) A) := by
    have hpt : fieldDerivative b (z b) (fun η => A η * H η) =ᵐ[μ]
        fun η => A η * fieldDerivative b (z b) H η + H η * fieldDerivative b (z b) A η := by
      filter_upwards [l4] with η hη
      have d1 := (obs.smooth.contDiffAt (hopen.mem_nhds hη)).differentiableAt (by norm_num)
      have d2 := (obsH.smooth.contDiffAt (hopen.mem_nhds hη)).differentiableAt (by norm_num)
      unfold fieldDerivative bondPartialDeriv; erw [(d1.hasFDerivAt.mul d2.hasFDerivAt).fderiv]
      simp only [add_apply, _root_.smul_apply, smul_eq_mul]
    have i := iA.integrable_mul (iHb b)
    have j := iH.integrable_mul (iAb b)
    have key := parts b (fun η => A η * H η) fun η hη => (hAclosed η hη).mul (hHclosed η hη)
    unfold ballCovariance ballThirdCumulant
    rw [← key, hscore b, parts b A hAclosed, parts b H hHclosed]; simp only [← l2]
    rw [(integral_congr_ae hpt).trans (integral_add i j)]; ring
  have iSum := memLp_finsetSum Finset.univ (fun b _ => iHb b)
  have split : ballCovariance (cutoffFactor ρ p) Ψ A (fun η => ∑ b, fieldDerivative b (z b) H η) =
      (∑ b, ballCovariance (cutoffFactor ρ p) Ψ A (fieldDerivative b (z b) H)) := by
    have hi (b) : Integrable (fun η => A η * fieldDerivative b (z b) H η) μ := iA.integrable_mul (iHb b)
    unfold ballCovariance
    simp only [← l2, Finset.mul_sum, Finset.sum_sub_distrib]
    erw [integral_finsetSum Finset.univ (fun b _ => hi b),
      integral_finsetSum Finset.univ (fun b _ => (iHb b).integrable (by norm_num)), Finset.mul_sum]
  obtain ⟨-, e3⟩ := hE ι (cutoffFactor ρ p) Ψ
  have pos3 (Cq : ℕ → ℝ) (hq : ∀ q, 0 ≤ Cq q) (M) : 0 ≤ sizeConstantSum Cq M :=
    zero_le_one.trans (one_le_sizeConstantSum hq M)
  set cA := sizeConstantSum CA 3 with hcA; set cH := sizeConstantSum CH 3 with hcH
  have cb := hcum F ι y ρ x p Ψ K hρ hx hp hN hK
  have b3 (b) : |ballThirdCumulant (cutoffFactor ρ p) Ψ A H (fieldScore p Ψ b (z b))| ≤
      Tn * (cA * α) * (cH * h) * (cH * (s * u b)) * Real.exp (-(κ / 8 * cellsDiameter ![Y, Z, y b])) := by
    exact (abs_ballThirdCumulant_le cb e3 obs obsH (obsS b)).trans_eq (by rw [hcA, hcH]; ring)
  refine ⟨(l3 _).1 (iSum.integrable (by norm_num)), (l3 _).1 (iA.integrable_mul iSum), ?_⟩; rw [split]
  have ch1 : 1 ≤ cH := one_le_sizeConstantSum hCH 3; have cA0 := pos3 CA hCA 3
  have direct {f g : BondField ι → ℝ} {Cf Cg : ℕ → ℝ} {af ag : ℝ} {P Q : F.Cell}
      (sf : SizedObservable ρ x κ (cutoffFactor ρ p) Ψ y Cf af P f)
      (sg : SizedObservable ρ x κ (cutoffFactor ρ p) Ψ y Cg ag Q g) (b : ι)
      (hfar : (cellsDiameter ![Y,Z,y b] : ℝ) ≤ 2 * (cellSupDist (y b) Q : ℝ)) :
      |ballCovariance (cutoffFactor ρ p) Ψ f (fieldDerivative b (z b) g)| ≤
        (sizeConstantSum Cf 3 * af) * (sizeConstantSum Cg 3 * ag) * (cH * (s * u b)) *
          Real.exp (-(κ / 8 * cellsDiameter ![Y,Z,y b])) := by
    have ifm := ofSize sf; have moment := deriv_moment sg b
    have igm := fromMoment (along_cont sg.smooth b) moment
    have hc := moment.2; rw [← l2] at hc
    obtain ⟨_, ⟨_, f₀, mf⟩, haf, hf⟩ := sf
    have hag := sg.amplitude_nonneg
    have hg := sg.constants_nonneg; have hu0 := hu b
    have hle : Real.exp (-(2 * κ * (cellSupDist (y b) Q : ℝ))) ≤ Real.exp (-(κ / 8 * cellsDiameter ![Y,Z,y b])) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hfar hκ.le,
        mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) (cellsDiameter ![Y,Z,y b]))]
    have hfc := hf 2; have hgc := hg 2
    simp only [ballCovariance, ← l2]
    refine (covariance_bound (c := f₀) (a := Cf 2 * af) ifm igm (by positivity) (by positivity)
      (by rw [l2]; exact (mf 2 (by decide)).1.2) hc).trans ?_
    calc _ = (Cf 2 * af) * (Cg 2 * ag) * (1 * (s * u b)) * Real.exp (-(2 * κ * (cellSupDist (y b) Q : ℝ))) := by
            field_simp
      _ ≤ _ := by
        have h₁ : Cf 2 ≤ sizeConstantSum Cf 3 := le_sizeConstantSum hf (by decide)
        have h₂ : Cg 2 ≤ sizeConstantSum Cg 3 := le_sizeConstantSum hg (by decide)
        have h₃ := pos3 Cf hf 3; have h₄ := pos3 Cg hg 3; gcongr
  -- Use the derivative on the more distant observable. Integration by parts
  -- moves it to A at the cost of one localized third cumulant.
  have b4 (b) : |ballCovariance (cutoffFactor ρ p) Ψ A (fieldDerivative b (z b) H)| ≤
      (Tn + 1) * (cA * α) * (cH * h) * (cH * (s * u b)) * Real.exp (-(κ / 8 * cellsDiameter ![Y, Z, y b])) := by
    have hd := diameter_bound (Y := Y) (Z := Z) (B := y b)
    rcases le_total (cellSupDist (y b) Y) (cellSupDist (y b) Z) with hle | hle
    · rw [max_eq_right hle] at hd; have q := direct obs obsH b (by exact_mod_cast hd)
      have hu0 := hu b; refine q.trans ?_
      have t : cA * α ≤ (Tn + 1) * (cA * α) := le_mul_of_one_le_left (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right t (by positivity)) (by positivity)) (Real.exp_pos _).le
    · rw [max_eq_left hle] at hd; have q := direct obsH obs b (by exact_mod_cast hd)
      rw [per_bond b]
      exact (abs_sub _ _).trans ((add_le_add (b3 b) q).trans_eq (by rw [hcA,hcH]; ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => b4 b).trans_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
end YangMills.Construction.Estimates
