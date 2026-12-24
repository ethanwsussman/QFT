import YangMills.Gibbs.Fields.SmearedDensityAndActionOfIsometries
import YangMills.Response.Bounds.CentredMomentsInTheFineCaseProof
import YangMills.Response.Bounds.CumulantConditionsFromTheInequality
import YangMills.Response.Bounds.CumulantOfVariablesWithBoundedCentredMoments
open MeasureTheory
namespace YangMills.Construction.AdmissibleConstants
open TestFunctions
private theorem sharpNormR4_nonneg' (M : ℝ) (f : InfiniteLattice.AmbientSpace → ℝ) : 0 ≤ sharpNormR4 M f :=
  le_max_of_le_left (TestFunctions.Seminorm.uniformNorm_nonneg f)
private theorem mixedCumulant_le_of_centred_moments (hC : CumulantBoundByCentredMoments)
    {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (hn : 2 ≤ n)
    (Z : Fin n → Ω → ℝ) (s : Fin n → ℝ) (g c : ℝ) (hg : 0 ≤ g) (hgc : 2 * g ≤ c)
    (hs : ∀ i, 0 ≤ s i) (hZ : ∀ i, Probability.IsBoundedRealRV (Z i)) (hm : ∀ J : Finset (Fin n), J.Nonempty →
      |∫ ω, ∏ i ∈ J, (Z i ω - ∫ ω', Z i ω' ∂ν) ∂ν| ≤ ∏ i ∈ J, g * s i) :
    ‖Cumulants.mixedCumulant ν Z‖ ≤ (n.factorial : ℝ) * c ^ n * ∏ i, s i := by
  refine (hC Ω ν n Z (fun i => g * s i) hn hZ (fun i => mul_nonneg hg (hs i)) hm).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm ((2 : ℝ) ^ n), ← mul_assoc, mul_assoc _ ((2 : ℝ) ^ n), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgc n) (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ => hs i)
private theorem exists_centred_moment_constant (hF : SeparatedMoments.FineCaseMomentBound)
    (hK : SeparatedMoments.CoarseCaseMomentBound) (D : ChessboardTori.ChessboardSetup) (A b M R d : ℝ) (n : ℕ)
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hM : 1 ≤ M) (hR : 0 < R) (hd : 0 < d) (hd1 : d ≤ 1) (hn : 1 ≤ n)
    (hI : 2 ≤ (D.K : ℕ) → ReflectedCopies.CopyInequality D A b) : ∃ g : ℝ, 0 ≤ g ∧ 2 * g ≤
    cumulantConstant D.L A b * (1 + R) ^ 4 * ((n : ℝ) / d) ^ 5 ∧ SeparatedMoments.CentredMomentBound D M R d g n := by
  have hL13 : (13 : ℝ) ≤ (D.L : ℝ) := by exact_mod_cast D.isAdmissible.2
  have hL1 : (1 : ℝ) < (D.L : ℝ) := by linarith
  have hL0 : (0 : ℝ) < (D.L : ℝ) := by linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (show 0 < d / 8 by positivity) hL1
  have hscale : SeparatedMoments.IsMaximalScalePower D.L d ((D.L : ℝ) ^ k) := ⟨⟨k, rfl⟩, hk1, by
    rw [zpow_add_one₀ hL0.ne'] at hk2
    linarith⟩
  have ht : 1 ≤ (n : ℝ) / d := (one_le_div hd).mpr (by linarith)
  have hP : 0 ≤ (1 + R) ^ 4 * ((n : ℝ) / d) ^ 5 := by positivity
  by_cases hcase : max (2 ^ 6 * (n : ℝ)) ((D.L : ℝ) ^ 2) ≤ (D.L : ℝ) ^ k / D.mesh
  · have hK2 : 2 ≤ (D.K : ℕ) := Decidable.byContradiction fun hlt => by
      have hK1 : (D.K : ℕ) = 1 := by
        have := D.K.pos; omega
      have hmesh : D.mesh = (D.L : ℝ)⁻¹ := by
        unfold ChessboardTori.ChessboardSetup.mesh PeriodicLattice.meshSize; exact hK1.symm ▸ (by simp)
      have hsq : (D.L : ℝ) ^ 2 ≤ (D.L : ℝ) ^ k / D.mesh := (le_max_right _ _).trans hcase
      rw [hmesh, div_inv_eq_mul] at hsq; nlinarith
    refine ⟨SeparatedMoments.fineConstant D.L A b R n d, ?_, ?_,
      hF D A b M R d _ n hA hb hM hR hd hd1 hn (hI hK2) hscale hcase⟩
    · unfold SeparatedMoments.fineConstant; positivity
    · unfold SeparatedMoments.fineConstant cumulantConstant
      have hmx := le_max_left (10 * 2 ^ 53 * (D.L : ℝ) ^ 5 * A * Real.exp (b + b ^ ((20 : ℝ) / 19)))
        (24 * 2 ^ 40 * (D.L : ℝ) ^ 12)
      linarith [mul_le_mul_of_nonneg_right hmx hP]
  · refine ⟨SeparatedMoments.coarseConstant D.L R n d, ?_, ?_, hK D M R d _ n hM hR hd hd1 hn hscale (not_le.mp hcase)⟩
    · unfold SeparatedMoments.coarseConstant; positivity
    · unfold SeparatedMoments.coarseConstant cumulantConstant
      have hmx := le_max_right (10 * 2 ^ 53 * (D.L : ℝ) ^ 5 * A * Real.exp (b + b ^ ((20 : ℝ) / 19)))
        (24 * 2 ^ 40 * (D.L : ℝ) ^ 12)
      have h45 : ((n : ℝ) / d) ^ 4 ≤ ((n : ℝ) / d) ^ 5 := pow_le_pow_right₀ ht (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right hmx hP
      have hY : (0 : ℝ) ≤ 24 * 2 ^ 40 * (D.L : ℝ) ^ 12 * (1 + R) ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left h45 hY]
theorem cumulantBoundsOfInequality_holds
    (hF : SeparatedMoments.FineCaseMomentBound) (hK : SeparatedMoments.CoarseCaseMomentBound)
    (hC : CumulantBoundByCentredMoments) (hS : InfiniteLattice.SmearedEnergyAndSymmetryAction.Main) :
    CumulantConditionsOfInequality := fun L IsDatum A b M hL hpos hA hb hM hI K β h
      ν hν n hn R d hR hd f hfL hfB hfS => by
  have hd₁ : 0 < truncatedDist d := lt_min hd one_pos
  have hd₁1 : truncatedDist d ≤ 1 := min_le_right _ _
  have hd₁d : truncatedDist d ≤ d := min_le_left _ _
  obtain ⟨g, hg, hgc, hmom⟩ := exists_centred_moment_constant hF hK ⟨⟨L, hL, K, 1⟩, β, hpos K β h⟩ A b M R
    (truncatedDist d) n hA hb hM hR hd₁ hd₁1 hn (fun hK2 => hI _ rfl hK2 h)
  have hsep : HasSeparatedSupportsR4 f (truncatedDist d) :=
    ⟨hd₁, fun i k hik => (ENNReal.ofReal_le_ofReal hd₁d).trans (hfS.2 i k hik)⟩
  refine ⟨fun hn₂ => ?_, fun ν' hν' => ?_⟩
  · have : IsProbabilityMeasure ν := hν.1.1
    have ha : 0 < PeriodicLattice.meshSize L ((K : ℕ) : ℤ) :=
      PeriodicLattice.meshSize_pos (L := L) (by have := hL.2; omega) _
    have hobs (i) : Probability.IsBoundedRealRV (fun U => InfiniteLattice.smearedEnergy
        (a := PeriodicLattice.meshSize L ((K : ℕ) : ℤ)) (f i) U) := by
      obtain ⟨x, hx⟩ := hfB i
      obtain ⟨-, -, hO⟩ := hS _ ha (f i) (isBoundedBorelCompactlySupported_of_lipschitz (hfL i) hR hx)
      refine ⟨by simpa [Function.comp_def] using Complex.measurable_re.comp hO.1, ?_⟩
      obtain ⟨C, hC'⟩ := hO.2; exact ⟨C, fun U => by simpa [Complex.norm_real] using hC' U⟩
    exact mixedCumulant_le_of_centred_moments hC ν n hn₂ (fun i U => InfiniteLattice.smearedEnergy (f i) U)
      (fun i => sharpNormR4 M (f i)) g _ hg hgc (fun i => sharpNormR4_nonneg' M (f i)) hobs
      (fun J hJ => hmom.gibbs_bound ν hν ν hν f hfL hfB hsep J hJ)
  · have hm := hmom.gibbs_bound ν hν ν' hν' f hfL hfB hsep Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ =>
      sharpNormR4_nonneg' M (f i)))
    exact pow_le_pow_left₀ hg ((by linarith : g ≤ 2 * g).trans hgc) n
end YangMills.Construction.AdmissibleConstants
