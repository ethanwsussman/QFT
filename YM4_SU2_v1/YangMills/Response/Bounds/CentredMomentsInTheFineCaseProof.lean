import Mathlib.Analysis.MeanInequalities
import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacing
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
import YangMills.Lattice.Coordinates.WilsonWeightGaugeInvariance
import YangMills.Gibbs.GridDataAtEveryExponentProofForm
import YangMills.Response.Bounds.SeparatedMomentBounds
import YangMills.Response.Bounds.OneProductOfPieces
import YangMills.Response.Bounds.SizeOfAnObservableOnABall
import YangMills.Response.Bounds.TentsOfASmallSide

namespace YangMills.Construction.SeparatedMoments
open ChessboardTori ReflectedCopies
noncomputable def FineCaseMomentBound : Prop := ∀ (D : ChessboardSetup) (A b M R d l : ℝ) (n : ℕ), 1 ≤ A →
    1 ≤ b → 1 ≤ M → 0 < R → 0 < d → d ≤ 1 → 1 ≤ n → CopyInequality D A b → IsMaximalScalePower D.L d l →
    max (2 ^ 6 * (n : ℝ)) ((D.L : ℝ) ^ 2) ≤ l / D.mesh → CentredMomentBound D M R d (fineConstant D.L A b R n d) n
end YangMills.Construction.SeparatedMoments

open MeasureTheory
namespace YangMills.Construction
open TestFunctions TorusMetric ChessboardTori ReflectedCopies SeparatedMoments AdmissibleConstants
open InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergy)
namespace SystemOfAdmissibleConstants.FineCaseMoments
private theorem abs_integral_centred_prod_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {k : ℕ} (P : Fin k → Finset ι) (Y : Fin k → ι → Ω → ℝ)
    (O : Fin k → Ω → ℝ) (W : Fin k → ι → ℝ) (hY : ∀ i, ∀ α ∈ P i, ∀ σ : Measure Ω, MemLp (Y i α) ⊤ σ)
    (hO : ∀ i ω, O i ω = ∑ α ∈ P i, Y i α ω) (hB : ∀ c : Fin k → ι, (∀ i, c i ∈ P i) →
      |∫ ω, ∏ i, (Y i (c i) ω - ∫ ω', Y i (c i) ω' ∂ρ) ∂μ| ≤ ∏ i, W i (c i)) :
    |∫ ω, ∏ i, (O i ω - ∫ ω', O i ω' ∂ρ) ∂μ| ≤ ∏ i, ∑ α ∈ P i, W i α := by
  classical
  have hmean (i) : ∫ ω, O i ω ∂ρ = ∑ α ∈ P i, ∫ ω, Y i α ω ∂ρ := by
    simp_rw [hO i]; exact integral_finsetSum _ fun α hα => (hY i α hα ρ).integrable le_top
  have hcent (ω) : ∏ i, (O i ω - ∫ ω', O i ω' ∂ρ) =
      ∑ c ∈ Fintype.piFinset P, ∏ i, (Y i (c i) ω - ∫ ω', Y i (c i) ω' ∂ρ) := by
    rw [← Finset.prod_univ_sum P fun i α => Y i α ω - ∫ ω', Y i α ω' ∂ρ]
    exact Finset.prod_congr rfl fun i _ => by rw [hmean i, hO i ω, Finset.sum_sub_distrib]
  have hint : ∀ c ∈ Fintype.piFinset P,
      Integrable (fun ω => ∏ i, (Y i (c i) ω - ∫ ω', Y i (c i) ω' ∂ρ)) μ := fun c hc =>
    (MemLp.fun_prod (s := (Finset.univ : Finset (Fin k))) (p := fun _ => ⊤) fun i _ =>
      (hY i _ (Fintype.mem_piFinset.1 hc i) μ).sub (memLp_top_const _)).integrable (by simp)
  simp_rw [hcent]; rw [integral_finsetSum _ hint, Finset.prod_univ_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => hB c (Fintype.mem_piFinset.1 hc))
private theorem mul_rpow_one_twentieth_le (b v : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    b * v ^ ((1 : ℝ) / 20) ≤ v + b ^ ((20 : ℝ) / 19) := by
  have hb' := Real.rpow_nonneg hb ((20 : ℝ) / 19)
  have h := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (19 : ℝ) / 20) (w₂ := (1 : ℝ) / 20) (by norm_num) (by norm_num) hb' hv (by norm_num)
  rw [← Real.rpow_mul hb, show (20 : ℝ) / 19 * (19 / 20) = 1 by norm_num, Real.rpow_one] at h; linarith
private theorem copySize_le {A b l ε X : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hl : 0 < l) (hl1 : l ≤ 1)
    (hε : 0 < ε) (hρ : 1 ≤ 1 / (2 * ε)) (hX : 1 / (2 * ε) ≤ X) :
    copySize A b l (2 * ε) ≤ A * Real.exp (b + b ^ ((20 : ℝ) / 19)) * X := by
  unfold copySize; have ht : 0 < 1 / (2 * ε) := by positivity
  have hv0 : 0 ≤ Real.log (1 / (2 * ε)) := Real.log_nonneg hρ
  rw [TorusBound.logPos, max_eq_left hv0, mul_assoc A _ X]; refine mul_le_mul_of_nonneg_left ?_ hA
  have h1 := mul_le_of_le_one_right hb (pow_le_one₀ hl.le hl1 : l ^ 4 ≤ 1)
  have h2 := mul_rpow_one_twentieth_le b _ hb hv0
  calc _ ≤ Real.exp ((b + b ^ ((20 : ℝ) / 19)) + Real.log (1 / (2 * ε))) := Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := by rw [Real.exp_add, Real.exp_log ht]; exact mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
private theorem card_mul_weight_le_fineConstant {L : ℕ} (hL : 1 ≤ L) {A b R d l ε : ℝ} {n : ℕ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hR : 0 < R) (hd : 0 < d) (hd1 : d ≤ 1) (hn : 1 ≤ n) (hl : 0 < l)
    (hld : l ≤ d / 8) (hLl : d / 8 < L * l) (hε : ε = l / (2 ^ 7 * (n : ℝ))) :
    (2 * R / ε + 3) ^ 4 * (2 * copySize A b l (2 * ε) * 5) ≤ fineConstant L A b R n d := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hx : 1 ≤ (n : ℝ) / d := by rw [le_div_iff₀ hd]; nlinarith
  have hu : 1 / l ≤ 8 * L / d := by rw [div_le_div_iff₀ hl hd]; linarith
  have he1 : 1 / ε ≤ 2 ^ 10 * L * ((n : ℝ) / d) := by
    rw [hε, div_div_eq_mul_div, one_mul, ← mul_one_div]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 ^ 7 * (n : ℝ))).trans_eq ?_; ring
  have hLx : 1 ≤ (L : ℝ) * ((n : ℝ) / d) := by nlinarith
  have hl1 : l ≤ 1 := by linarith
  have hε1 : ε ≤ l := by rw [hε]; exact div_le_self hl.le (by nlinarith)
  have hρ : 1 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hX : 1 / (2 * ε) ≤ 2 ^ 9 * L * ((n : ℝ) / d) := by rw [div_mul_eq_div_div_swap]; linarith only [he1]
  have hs := copySize_le hA hb hl hl1 hεpos hρ hX
  have hc : 2 * R / ε + 3 ≤ 2 ^ 11 * L * ((n : ℝ) / d) * (1 + R) := by
    rw [← mul_one_div (2 * R)]; nlinarith only [hLx, mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 2 * R)]
  have hc4 := pow_le_pow_left₀ (by positivity) hc 4
  have hs0 : 0 ≤ copySize A b l (2 * ε) := by unfold copySize; positivity
  calc (2 * R / ε + 3) ^ 4 * (2 * copySize A b l (2 * ε) * 5)
      ≤ (2 ^ 11 * L * ((n : ℝ) / d) * (1 + R)) ^ 4 *
          (2 * (A * Real.exp (b + b ^ ((20 : ℝ) / 19)) * (2 ^ 9 * L * ((n : ℝ) / d))) * 5) := by
        refine mul_le_mul hc4 (by linarith) (by positivity) (by positivity)
    _ = fineConstant L A b R n d := by unfold fineConstant; ring
private theorem le_euclidDistR4_of_separated {A B : Set (Fin 4 → ℝ)} {d : ℝ}
    (h : ENNReal.ofReal d ≤ setDistR4 A B) {x z : Fin 4 → ℝ} (hx : x ∈ A) (hz : z ∈ B) : d ≤ euclidDistR4 x z := by
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 (h.trans ((iInf₂_le x hx).trans (iInf₂_le z hz)))
theorem fineCaseMomentBound_holds (h₁ : hatPartitionOfUnity_prop) (h₂ : CenteredProductBound) :
    FineCaseMomentBound := fun D A b M R d l n hA hb hM hR hd hd1 hn hI hl hq => by
  refine ⟨fun ν hν ρ hρ f hf hball hsep J _ => ?_⟩
  classical
  have hprob : IsProbabilityMeasure ν := hν.1.1; have : IsProbabilityMeasure ρ := hρ.1.1
  have hL1 : 1 ≤ D.L := by linarith [D.isAdmissible.2]
  have hlpos : 0 < l := by
    obtain ⟨j, hj⟩ := hl.1; rw [hj]
    exact zpow_pos (show (0 : ℝ) < D.L by exact_mod_cast hL1) j
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl8 : l ≤ d / 8 := hl.2.1
  set ε : ℝ := l / (2 ^ 7 * (n : ℝ)) with hεdef; have hε : 0 < ε := by positivity
  have hεl : ε ≤ l := div_le_self hlpos.le (by nlinarith); have h2ε : 2 * ε ≤ 1 := by linarith
  have hapos := InfiniteLattice.OneSpacing.meshSize_pos D.toStandingParameters
  choose y hy using hball
  have hfb (i) : IsBoundedFun (f i) := (isBoundedBorelCompactlySupported_of_lipschitz (hf i) hR (hy i)).2.1
  have hcnt := (h₁ ε hε).2.2.2 R hR
  have hfin (i) : {α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f i x ≠ 0}.Finite :=
    (hcnt (f i) ⟨y i, hy i⟩).1
  let P : Fin n → Finset AmbientSpace := fun i => (hfin i).toFinset
  have hPmem (i) (α) : α ∈ P i ↔ α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f i x ≠ 0 := (hfin i).mem_toFinset
  let p : Fin n → AmbientSpace → AmbientSpace → ℝ := fun i α x => hatFunction ε α x * f i x
  have hSz : 0 ≤ copySize A b l (2 * ε) := by
    have : 0 ≤ A := zero_le_one.trans hA
    unfold copySize; positivity
  have hpb (i α) : IsLipschitzFor euclidDistR4 (p i α) ∧ copyBound A b l (2 * ε) (p i α) ≤
        copySize A b l (2 * ε) * (5 * sharpNormR4 M (f i)) := by
      obtain ⟨hpiece, hsharp⟩ := (h₁ ε hε).2.2.1 M hM h2ε (f i) (hfb i) (hf i) α
      refine ⟨hpiece, mul_le_mul_of_nonneg_left ?_ hSz⟩
      simpa only [p, radiusNorm, min_eq_right h2ε] using hsharp
  have hpsupp : ∀ i α x, p i α x ≠ 0 → f i x ≠ 0 := fun i α x h => right_ne_zero_of_mul h
  have hpball (i α) : tsupport (p i α) ⊆ closedBallR4 (y i) R :=
    (tsupport_mul_subset_right (f := hatFunction ε α) (g := f i)).trans (hy i)
  have hpfin (i α) : {q : InfiniteLattice.ElementaryPlaquette
      (PeriodicLattice.meshSize D.L ((D.K : ℕ) : ℤ)) | p i α q.center ≠ 0}.Finite :=
    (FieldsAtSpacing.LinkFunctions.finite_plaquettes_center_mem hapos
      (Parametrix.UnitKernelSupport.isBounded_closedBallR4 (y i) hR.le)).subset fun _ hx => hpball i α (subset_tsupport _ hx)
  have hO (i) (U : InfiniteLattice.GaugeField (PeriodicLattice.meshSize D.L ((D.K : ℕ) : ℤ))) :
      smearedEnergy (f i) U = ∑ α ∈ P i, smearedEnergy (p i α) U := by
    have hfe : f i = fun x => ∑ α ∈ P i, p i α x := funext fun x => by
      have h := (h₁ ε hε).1 x
      rw [finsum_set_coe_eq_finsum_mem (f := fun α => hatFunction ε α x) (scaledIntLattice ε)] at h
      refine Eq.trans ?_ (finsum_mem_eq_sum_of_subset (s := scaledIntLattice ε) (t := P i) (fun α => p i α x)
        (@fun α hα => (hPmem i α).mpr ⟨hα.1, x, hα.2⟩) (@fun α hα => ((hPmem i α).mp hα).1))
      simp only [p]
      rw [← finsum_mem_mul (s := scaledIntLattice ε) (fun α => hatFunction ε α x) (f i x), h, one_mul]
    rw [hfe]; simp only [InfiniteLattice.smearedEnergy, Finset.smul_sum]
    exact finsum_sum_comm (P i) _ fun α _ => (hpfin i α).subset
      (Function.support_smul_subset_right (InfiniteLattice.faceEnergy U) fun q => p i α q.center)
  have hsum (i) : ∑ α ∈ P i, 2 * copyBound A b l (2 * ε) (p i α) ≤
      fineConstant D.L A b R n d * sharpNormR4 M (f i) := by
    have hcard : ((P i).card : ℝ) ≤ (2 * R / ε + 3) ^ 4 := by
      rw [show (P i).card = {α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f i x ≠ 0}.ncard from
        (Set.ncard_eq_toFinset_card _ (hfin i)).symm]
      exact (hcnt (f i) ⟨y i, hy i⟩).2
    have hF := card_mul_weight_le_fineConstant hL1 (zero_le_one.trans hA) (zero_le_one.trans hb) hR hd hd1 hn hlpos
      hl.2.1 hl.2.2 hεdef
    have hSh : 0 ≤ sharpNormR4 M (f i) := (TestFunctions.Seminorm.uniformNorm_nonneg _).trans (le_max_left _ _)
    refine (Finset.sum_le_card_nsmul (P i) _ _ (fun α _ => mul_le_mul_of_nonneg_left (hpb i α).2 zero_le_two)).trans ?_
    rw [nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * copySize A b l (2 * ε) * 5 by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h.trans hF) hSh
  let e := (J.orderEmbOfFin rfl).toEmbedding
  have hprod (g : Fin n → ℝ) : ∏ i ∈ J, g i = ∏ j : Fin J.card, g (e j) := by
    simpa only [Finset.map_orderEmbOfFin_univ] using Finset.prod_map Finset.univ (J.orderEmbOfFin rfl).toEmbedding g
  simp_rw [hprod]
  refine (abs_integral_centred_prod_sum_le (μ := ν) (ρ := ρ) (fun j => P (e j))
    (fun j α U => smearedEnergy (p (e j) α) U) (fun j U => smearedEnergy (f (e j)) U)
    (fun j α => 2 * copyBound A b l (2 * ε) (p (e j) α)) ?_ (fun j => hO (e j)) ?_).trans ?_
  · exact @fun j α _ σ => (InfiniteLattice.continuous_smearedEnergy (hpfin (e j) α)).memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) σ
  · intro c _
    refine (h₂ D A b l ε n J.card (by linarith) (by linarith) (by simpa using J.card_le_univ) hn hI hl.1 hq rfl
      (fun j => p (e j) (c j)) c (fun j => (hpb _ _).1) ?_ ?_) ν hν ρ hρ
    · exact @fun j x hx μ => ((h₁ ε hε).2.1 (c j) x (left_ne_zero_of_mul hx) μ).le
    · intro j j' hjj x z hx hz; have h8 : 8 * l ≤ d := by linarith
      exact h8.trans (le_euclidDistR4_of_separated (hsep.2 (e j) (e j') (e.injective.ne hjj))
        (subset_tsupport _ (hpsupp _ _ _ hx)) (subset_tsupport _ (hpsupp _ _ _ hz)))
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg zero_le_two (mul_nonneg hSz
        ((TestFunctions.Seminorm.uniformNorm_nonneg _).trans (le_max_left _ _)))) fun j _ => hsum (e j)
end SystemOfAdmissibleConstants.FineCaseMoments
end YangMills.Construction
