import YangMills.Polymers.Bounds.KernelsAtTheFramesBetween
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
namespace AdmissibleParameters
variable {F : BlockFrame}
alias torusDecayFactor_pos := torusDecayFactor_positive
theorem finiteCells_isOrthantRegular {L : ℕ} (h : IsBlockTorus L F) (m : ℕ) :
    IsOrthantRegular (finiteCells F) m := fun z =>
  ⟨fun _ => 1, fun _ => Or.inl rfl, fun q _ _ _ _ _ => CellShares.mem_finiteCells (h.2.extent_ge (by decide : 2 ≤ 64)) _⟩
theorem isCold_of_isSmallCurvature {s : ℝ} {V : F.GaugeField F.top} (h : IsSmallCurvature s V)
    (S : Finset F.Cell) : IsCold S F.top s V := fun p hp => h p (Finset.mem_filter.mp hp).2.1
theorem mixedBondDerivative_minimalAction {a : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
    (hsum : ∀ U : F.GaugeField F.top, ∑ Y ∈ S, minimalCellShare a S Y U = minimalAction a S F.top U)
    (hAn : ∀ Y, IsBondAnalyticAt (minimalCellShare a S Y) V) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) : mixedBondDerivative (minimalAction a S F.top) V c X =
      ∑ Y ∈ S, mixedBondDerivative (minimalCellShare a S Y) V c X := by
  unfold mixedBondDerivative; simp only [← hsum]
  rw [iteratedFDeriv_fun_sum_apply fun Y _ => (hAn Y k c X).contDiffAt]
  simp only [ContinuousMultilinearMap.sum_apply]
theorem abs_mixedBondDerivative_far_le {a δ s : ℝ} {N : ℕ → ℝ} {V : F.GaugeField F.top} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hN : ∀ k, 0 < N k) (hA : HasRegularCellShares a δ s N (finiteCells F) V)
    (c : Fin 1 → F.Site F.top × Fin 4) (X : Fin 1 → imaginaryQuaternions) (hX : AreUnitVectors X)
    (m : ℝ) (Y : F.Cell) (hY : m ≤ 2 * (cellSupDist Y (c 0).1 : ℝ)) :
    |mixedBondDerivative (minimalCellShare a (finiteCells F) Y) V c X| ≤
      (s * N 1 * Real.exp (-(δ / 4 * m))) * Real.exp (-(δ / 2 * cellSupDist Y (c 0).1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1⟩ := hA
  refine (h1 Y c X hX).trans ?_
  have hl : cellSupDist Y (c 0).1 ≤ bondListDistance Y c :=
    Finset.le_sup (f := fun l => cellSupDist Y (c l).1) (Finset.mem_univ 0)
  have hlr : (cellSupDist Y (c 0).1 : ℝ) ≤ bondListDistance Y c := by exact_mod_cast hl
  rw [mul_comm (N 1) s, mul_assoc (s * N 1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hs (hN _).le)
-- Subtract one common near-field profile from both sums. Its totals agree
-- by displacement reindexing, leaving just two exponentially bounded errors.
private theorem compare_sums {F' : BlockFrame} {β A : ℝ} {R r : ℕ} (hβ : 0 < β) (hA : 0 ≤ A) (hR : R ≤ r)
    (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) (hs' : ∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i)
    (hw : ∀ i, 2 ≤ F.extent i) (hw' : ∀ i, 2 ≤ F'.extent i)
    (G : F.Cell → ℝ) (G' : F'.Cell → ℝ) (z : F.Cell) (z' : F'.Cell) (hnear : ∀ h : Fin 4 → ℤ, (∀ i, |h i| < (R : ℤ)) →
      |G (z + siteOfCoords F.top h) - G' (z' + siteOfCoords F'.top h)| ≤
        A * Real.exp (-(β * cellSupDist (z + siteOfCoords F.top h) z)))
    (hfar : ∀ Y, R ≤ cellSupDist Y z → |G Y| ≤ A * Real.exp (-(β * cellSupDist Y z)))
    (hfar' : ∀ Y, R ≤ cellSupDist Y z' → |G' Y| ≤ A * Real.exp (-(β * cellSupDist Y z'))) :
    |∑ Y ∈ finiteCells F, G Y - ∑ Y ∈ finiteCells F', G' Y| ≤ 2 * A * CellDistanceSums.expCellCount (β / 2) := by
  classical
  let J (h : Fin 4 → ℤ) := if ∀ i, |h i| < (R : ℤ) then G' (z' + siteOfCoords F'.top h) else 0
  have supp {E : BlockFrame} (Z Y : E.Cell) (_ : Y ∈ finiteCells E) (h : ¬cellSupDist Y Z ≤ r) :
      J (cellDisplacement Z Y) = 0 := by
    refine if_neg (fun hh => h ?_)
    simpa only [PatchLocality.add_siteOfCoords_cellDisplacement] using
      BlockWeights.cellSupDist_add_siteOfCoords_le (D := r) Z (cellDisplacement Z Y) (fun i => by have := hh i; omega)
  have eq := AnalyticChart.sum_eq_by_offsets (Y := z) (Y' := z') (S := finiteCells F) (S' := finiteCells F')
    le_rfl hs hs' (fun _ _ => iff_of_true (CellShares.mem_finiteCells hw _) (CellShares.mem_finiteCells hw' _))
    (fun Y => J (cellDisplacement z Y)) (fun Y => J (cellDisplacement z' Y)) (supp z) (supp z')
    (fun h hh _ => by rw [AnalyticChart.displacement_of_withinRadius hs z hh, AnalyticChart.displacement_of_withinRadius hs' z' hh])
  have err {E : BlockFrame} (Z : E.Cell) (H : E.Cell → ℝ)
      (hf : ∀ Y, R ≤ cellSupDist Y Z → |H Y| ≤ A * Real.exp (-(β * cellSupDist Y Z)))
      (hn : ∀ h : Fin 4 → ℤ, (∀ i, |h i| < (R : ℤ)) → |H (Z + siteOfCoords E.top h) - G' (z' + siteOfCoords F'.top h)| ≤
          A * Real.exp (-(β * cellSupDist (Z + siteOfCoords E.top h) Z))) :
      |∑ Y ∈ finiteCells E, H Y - ∑ Y ∈ finiteCells E, J (cellDisplacement Z Y)| ≤
        A * CellDistanceSums.expCellCount (β / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (CellDistanceSums.sum_exp_neg_dist_le hβ (finiteCells E) Z) hA))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun Y _ => ?_
    rw [neg_mul]; unfold J
    split
    · rename_i h
      simpa only [PatchLocality.add_siteOfCoords_cellDisplacement] using hn (cellDisplacement Z Y) h
    · rename_i h
      rw [sub_zero]
      exact hf Y (le_of_not_gt fun he => h fun i => by
        have := PatchLocality.abs_cellDisplacement_le (z := Z) (y := Y) i
        omega)
  have h₁ := err z G hfar hnear; rw [eq] at h₁
  have h₂ := err z' G' hfar' (fun _ _ => by rw [sub_self, abs_zero]; positivity)
  rw [mul_assoc, two_mul]; exact (abs_sub_le _ _ _).trans (add_le_add h₁ (by rwa [abs_sub_comm]))
theorem abs_sum_sub_sum_le {L : ℕ} {F' : BlockFrame} {a δ s : ℝ} {N : ℕ → ℝ} {V : F.GaugeField F.top}
    {V' : F'.GaugeField F'.top} (hδ : 0 < δ) (hs : 0 ≤ s) (hN : ∀ k, 0 < N k)
    (hF : IsBlockTorus L F) (hF' : IsBlockTorus L F')
    (hA : HasRegularCellShares a δ s N (finiteCells F) V) (hA' : HasRegularCellShares a δ s N (finiteCells F') V')
    (hloc : ∀ (Y : F.Cell) (Y' : F'.Cell) (r' : ℕ), AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r' →
      HasComparableCellShares a δ s N (finiteCells F) V (finiteCells F') V' Y Y' r')
    {Y₀ : F.Cell} {Y₀' : F'.Cell} {r : ℕ} (hag : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y₀ Y₀' r)
    (i : Fin 4) (X : Fin 1 → imaginaryQuaternions) (hX : AreUnitVectors X) :
    |∑ Y ∈ finiteCells F, mixedBondDerivative (minimalCellShare a (finiteCells F) Y) V (fun _ => (Y₀, i)) X -
      ∑ Y ∈ finiteCells F', mixedBondDerivative (minimalCellShare a (finiteCells F') Y) V' (fun _ => (Y₀', i)) X| ≤
      2 * CellDistanceSums.expCellCount (δ / 2 / 2) * (s * N 1) * Real.exp (-(δ / 4 * r)) := by
  -- Inside half the ball both ends of the central bond are seen from every
  -- site. Outside this range, use the ordinary decay of the derivative.
  let R := (r + 1) / 2
  have hm : (r : ℝ) ≤ 2 * R := by exact_mod_cast (show r ≤ 2 * R by omega)
  let A := s * N 1 * Real.exp (-(δ / 4 * r))
  have hn := hN 1
  refine (compare_sums (half_pos hδ) (show 0 ≤ A by unfold A; positivity) (show R ≤ r by omega) hag.1 hag.2.1
    (hF.2.extent_ge (by decide : 2 ≤ 64)) (hF'.2.extent_ge (by decide : 2 ≤ 64))
    (fun Y => mixedBondDerivative (minimalCellShare a (finiteCells F) Y) V (fun _ => (Y₀, i)) X)
    (fun Y => mixedBondDerivative (minimalCellShare a (finiteCells F') Y) V' (fun _ => (Y₀', i)) X)
    Y₀ Y₀' ?_ ?_ ?_).trans_eq (by unfold A; ring)
  · intro h hh
    have hagree := AnalyticChart.agreeOnBall_shift hag (h := h) (r' := R) (fun j => by have := hh j; omega)
    have hb : BondWithinRadius R (-h, i) := by
      have ho : WithinRadius (R - 1) (-h) := fun j => by
        rw [Pi.neg_apply, abs_neg]
        have := hh j; omega
      refine ⟨fun j => by change |(-h) j| ≤ (R : ℤ); have := ho j; omega, ?_⟩
      have e : R - 1 + 1 = R := by have := hh i; have := abs_nonneg (h i); omega
      exact e ▸ NearUniformTop.withinRadius_add_single _ i ho
    have h1 := hloc _ _ _ hagree 1 (fun _ => (-h, i)) X (fun _ => hb) hX
    have center {G : BlockFrame} (z : G.Cell) : offsetBonds (z + siteOfCoords G.top h)
        (fun _ : Fin 1 => (-h, i)) = fun _ => (z, i) := funext fun l => by
      simp only [offsetBonds, BlockAverages.siteOfCoords_neg, add_neg_cancel_right]
    rw [center, center,
      show derivativeScale s 1 = s by simp [derivativeScale]] at h1
    refine h1.trans ?_
    have hdr : (cellSupDist (Y₀ + siteOfCoords F.top h) Y₀ : ℝ) ≤ R :=
      Nat.cast_le.mpr (BlockWeights.cellSupDist_add_siteOfCoords_le Y₀ h (fun j => (hh j).le))
    unfold A; rw [ mul_assoc (s * N 1), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  · exact fun Y hY => abs_mixedBondDerivative_far_le hδ hs hN hA (fun _ => (Y₀, i)) X hX r Y (hm.trans (by gcongr))
  · exact fun Y hY => abs_mixedBondDerivative_far_le hδ hs hN hA' (fun _ => (Y₀', i)) X hX r Y (hm.trans (by gcongr))
theorem mul_exp_neg_le_mul_exp_neg {c C δ' δ x : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (hx : 0 ≤ x) (hδ : δ' ≤ δ) :
    c * Real.exp (-δ * x) ≤ C * Real.exp (-(δ' * x)) := by
  rw [neg_mul]
  exact mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ hx)))
    (Real.exp_pos _).le (hc.trans hC)
end AdmissibleParameters
open AdmissibleParameters BlockOffsets in
theorem AdmissibleParameters.exists_admissible (h1 : ChartedFieldContourBound)
    (h4 : sumCellSharesEqAction) : AdmissibleParametersExist := by
  rintro a δ₁ L lam ρA σA cg N ha hL ⟨hδ, hδ8, hlam, hρ, hρ1, hσ, hcg, hN, hmain⟩
  have hL1 : 1 ≤ L := hL.pos; let M := CellDistanceSums.expCellCount (δ₁ / 2 / 2)
  have hM : 0 < M := CellDistanceSums.expCellCount_pos (by positivity)
  set C : ℝ := 1 + N 0 + 5 * (L : ℝ) * N 0 with hCdef
  have hN0 := hN 0; have h5 : 0 ≤ 5 * (L : ℝ) * N 0 := by positivity
  have hC1 : 1 ≤ C := (le_add_of_nonneg_right hN0.le).trans (le_add_of_nonneg_right h5)
  have hN0C : N 0 ≤ C := (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right h5)
  set s₀ : ℝ := min (σA / 16) (min (ρA / (2 * C)) (min (1 / (32 * C)) (1 / (64 * (L : ℝ) * C))))
    with hs₀
  have hsizes := hs₀.le; simp only [le_min_iff] at hsizes; obtain ⟨s1, s2, s3, s4⟩ := hsizes
  have hs₀pos : 0 < s₀ := by unfold s₀; positivity
  have hs₀σ : s₀ ≤ σA := by linarith
  let K := max (N 0) (2 * M * N 1); have hK0 : N 0 ≤ K := le_max_left _ _
  have hK1 : 2 * M * N 1 ≤ K := le_max_right _ _; have hKpos := hN0.trans_le hK0
  let Kk (k : ℕ) := ∑ i ∈ Finset.range (k + 1), N i
  have hNK (j k : ℕ) (hj : j ≤ k) : N j ≤ Kk k :=
    Finset.single_le_sum (f := N) (fun i _ => (hN i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hKkpos (k) := (hN k).trans_le (hNK k k le_rfl)
  have hcl := fun (F : BlockFrame) (s : ℝ) (V : F.GaugeField F.top) (hF : IsBlockTorus L F) (hs : 0 < s)
    (hsσ : s ≤ σA) (hc : IsSmallCurvature s V) => hmain F 1024 (finiteCells F) hF.1 (Or.inr
    (hF.2.extent_ge le_rfl)) le_rfl (finiteCells_isOrthantRegular hF _) s V hs hsσ (isCold_of_isSmallCurvature hc _)
  refine ⟨⟨δ₁, δ₁ / 4, lam, ρA, σA, cg, s₀, δ₁ / 64, δ₁, K, C, N, N, Kk⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨⟨hδ, by positivity, hlam, hσ, hcg, hN, hN⟩, ⟨hδ8, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change 2 ^ 6 * (δ₁ / 64) ≤ δ₁; linarith
  · exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 16)).mp s1
  · exact (le_div_iff₀' (by positivity : 0 < 2 * C)).mp s2
  · change 2 * C * s₀ ≤ 1 / 16; linarith [(le_div_iff₀ (by positivity)).mp s3]
  · exact (le_div_iff₀' (by positivity : 0 < 64 * (L : ℝ) * C)).mp s4
  · intro F s V hF hs hsσ hc; obtain ⟨c1, c2, c3, c4, hlocal⟩ := hcl F s V hF hs hsσ hc
    refine ⟨c1, c2, c3, c4, ?_⟩; intro F' V' Y Y' r hL' ht hcub hc' hag
    have hF' : IsBlockTorus L F' := ⟨hL'.trans hF.1, hcub⟩
    exact hlocal F' (finiteCells F') V' Y Y' r hF'.1 ht (Or.inr (hF'.2.extent_ge le_rfl))
      (finiteCells_isOrthantRegular hF' _) (isCold_of_isSmallCurvature hc' _) hag
  · refine ⟨⟨hρ, hρ1, hs₀pos, by positivity, by linarith, hKpos, hC1, hKkpos⟩, fun F s V hF hs hss hc => ?_⟩
    have hsσ : s ≤ σA := hss.trans hs₀σ; obtain ⟨c1, c2, c3, c4, hlocal⟩ := hcl F s V hF hs hsσ hc
    have hLF : Odd F.blockSide := by simpa only [hF.1] using hL
    have hsides := hF.2.extent_ge (by decide : 2 ≤ 64)
    have hπ : ρA < Real.pi := by linarith [Real.pi_gt_three]
    have hw := (TopLevelSites.minimizingCoordinates_cold hLF hπ le_rfl c1).1
    have lc1 : IsMinimizingChart a (finiteCells F) V ρA (minimizingCoordinates a (finiteCells F) V ρA) :=
      ⟨hw.1, fun b hb => (hw.2.1 b hb).trans (min_le_left _ _), hw.2.2⟩
    have lc2 (b : F.Site F.depth × Fin 4) (hb : b ∈ chordBonds (finiteCells F)) := (hw.2.1 b hb).trans (min_le_right _ _)
    have hsum {G : BlockFrame} (hG : IsBlockTorus L G) (U : G.GaugeField G.top) :=
      (h4 G a (fun _ _ => 0) U (zero_le_one.trans ha) (by rw [hG.1]; exact hL)
        (hG.2.extent_ge (by decide : 2 ≤ 64))).1
    have hall (cc : F.Site F.top × Fin 4) (u : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (hu : u ∈ centredCube F.blockSide) :
        ‖contourHolonomyDefect (torusMinimizingField a ρA V) V cc u π - 1‖ ≤ C * s := by
      refine (h1 F (minimizingCoordinates a (finiteCells F) V ρA) V (N 0 * s) hLF hsides
        (by positivity) lc2 cc u π hu).trans ?_
      rw [hF.1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg zero_le_one hN0.le)) hs.le
    refine ⟨lc1, ⟨fun b hb => (lc2 b hb).trans (mul_le_mul_of_nonneg_right hN0C hs.le), ?_⟩, ?_, ?_⟩
    · exact @fun cc u π hu => ⟨hall cc u π hu, (BlockAverages.NearBlockMean.norm_contour_bounds hLF
        (torusMinimizingField a ρA V) cc (V cc.1 cc.2) (fun x hx π => hall cc x π hx)).1⟩
    · intro b hb k c X hk hX
      exact ((c4 b hb).2 k c X hk hX).trans (mul_exp_neg_le_mul_exp_neg (hN k).le (hNK k k le_rfl) (Nat.cast_nonneg _) le_rfl)
    · intro F' V' Y Y' r hF' ht hc' hag; have e3 := (hcl F' s V' hF' hs hsσ hc').2.2.1
      have hloc := fun (Y : F.Cell) (Y' : F'.Cell) (r' : ℕ) (ag : AgreeOnBall
        (finiteCells F) V (finiteCells F') V' Y Y' r') => (hlocal F' (finiteCells F') V' Y Y' r' hF'.1 ht
        (Or.inr (hF'.2.extent_ge le_rfl)) (finiteCells_isOrthantRegular hF' _) (isCold_of_isSmallCurvature hc' _) ag)
      have hlocC := (hloc Y Y' r hag).2
      have hcoord (h o : Fin 4 → ℤ) (i : Fin 4) (hb : IsFineBondWithinRadius Y r h o i) :
          0 ≤ (r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) := by
        rw [sub_nonneg]; exact_mod_cast hb.2.2.2.1
      refine ⟨fun h o i hb => ?_, @fun i X hX => ?_, ?_⟩
      · obtain ⟨ho, hch, hin, hd1, hd2⟩ := id hb; have r1 := (hlocC h o i ho hch hin hd2).1
        have hKs : N 0 * s ≤ K * s := mul_le_mul_of_nonneg_right hK0 hs.le
        exact r1.trans (mul_exp_neg_le_mul_exp_neg (by positivity) hKs (hcoord h o i hb) (by linarith))
      · have h := abs_sum_sub_sum_le hδ hs.le hN hF hF' c3 e3 (fun Z Z' q ag => (hloc Z Z' q ag).1) hag i X hX
        rw [← mixedBondDerivative_minimalAction (hsum hF) c3.2.1,
          ← mixedBondDerivative_minimalAction (hsum hF') e3.2.1, ← neg_mul] at h
        have hc0 : 2 * M * (s * N 1) ≤ K * s := by
          rw [mul_comm s, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hK1 hs.le
        have := hN 1
        exact h.trans (mul_exp_neg_le_mul_exp_neg (by positivity) hc0 (Nat.cast_nonneg _) (by linarith))
      · intro h o i k e X hb hk1 hk3 hbox hX; obtain ⟨ho, hch, hin, hd1, hd2⟩ := id hb
        have r1 := (hlocC h o i ho hch hin hd2).2 k e X hk1 hbox hX
        exact r1.trans (mul_exp_neg_le_mul_exp_neg (hN k).le (hNK k 3 hk3) (hcoord h o i hb) (by linarith))

namespace LocalExpansion
theorem pow_mul_exp_neg_eventually_le (p : ℕ) {b q ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → q * ((r : ℝ) ^ p * Real.exp (-(b * r))) ≤ ε := by
  obtain ⟨N, hN⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt p q 0 hb hε
  exact ⟨N, fun r hr => by simpa only [add_zero, mul_assoc] using (hN r hr).le⟩
end LocalExpansion
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
open LocalExpansion in
theorem localExpansionParametersEventually_holds : LocalExpansionParametersEventually := by
  refine @fun A a _ => ⟨16, fun L _ hL c hc => ?_⟩
  have hδ₂ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  refine ⟨0, fun Ct _ => ⟨c.δ₂, hδ₂, fun κ hκ hκ0 => ⟨1, one_pos, fun η₃ hη _ _ => ?_⟩⟩⟩
  have hL1 : 1 ≤ L := by omega
  set δ : ℝ := κ / 2 ^ 10 with hδdef; have hδ : 0 < δ := by positivity
  set Aa : ℝ := A a L c Ct with hAa
  set q : ℝ := (L : ℝ) ^ 4 * |Aa| with hq; have hq0 : 0 ≤ q := by positivity
  have h512 : (0 : ℝ) < 2⁻¹ ^ 9 := by positivity
  obtain ⟨N₁, hN₁⟩ := pow_mul_exp_neg_eventually_le 0 (q := q) hδ h512
  obtain ⟨Cw, hCw, hwt⟩ := FrameDensity.torusDecayFactor_le_exp c.δ₂ hδ₂ L hL1
  obtain ⟨N₂, hN₂⟩ := pow_mul_exp_neg_eventually_le 4 (b := c.δ₂ / 16)
    (q := q * (1 / η₃) * (7 * (L : ℝ)) ^ 4 * Cw) (by positivity) h512
  obtain ⟨N₃, hN₃⟩ := pow_mul_exp_neg_eventually_le 0 (b := c.δ₂ / 8) (q := Ct) (ε := 1 / 64) (by positivity) (by norm_num)
  have key (r : ℕ) (hr : max (max 16 N₁) (max N₂ N₃) ≤ r) : 16 ≤ r ∧ Ct * Real.exp (-(c.δ₂ / 8 * r)) ≤
    1 / 64 ∧ (L : ℝ) ^ 4 * Aa * (1 / torusDecayFactor L δ ((L * (r / 4) : ℕ) : ℝ) + (1 / η₃) *
    (2 * ((L * (r / 4) : ℕ) : ℝ) + 5) ^ 4 * Real.exp (-(c.δ₂ / 8 * r))) ≤ 2⁻¹ ^ 8 / torusDecayFactor L δ r := by
    obtain ⟨⟨h16, hr1⟩, ⟨hr2, hr3⟩⟩ := (max_le_iff.mp hr).imp max_le_iff.mp max_le_iff.mp
    refine ⟨h16, by simpa using hN₃ r hr3, ?_⟩
    · set Rr : ℕ := L * (r / 4) with hRr
      have hRr2 : 2 * r ≤ Rr := by
        have h1 : 16 * (r / 4) ≤ L * (r / 4) := Nat.mul_le_mul_right _ hL
        have h2 : r ≤ 4 * (r / 4) + 3 := by omega
        omega
      have hrR : (2 : ℝ) * r ≤ (Rr : ℝ) := by exact_mod_cast hRr2
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      set D := torusDecayFactor L δ r with hD; set Dr := torusDecayFactor L δ (Rr : ℝ) with hDr
      have hDp : 0 < D := torusDecayFactor_positive _ _ _
      have hDrp : 0 < Dr := torusDecayFactor_positive _ _ _
      set e₁ := Real.exp (-(c.δ₂ / 8 * r)) with he₁; have he₁p : 0 < e₁ := Real.exp_pos _
      have h1 : q * (D / Dr) ≤ 2⁻¹ ^ 9 := by
        have a1 : D / Dr ≤ Real.exp (-(δ * r)) := by
          refine (torusDecayFactor_div_le_exp L (δ := δ) hr0 (show (r:ℝ) ≤ Rr by linarith only [hrR, hr0])).trans ?_
          rw [← mul_neg]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hrR]) hδ.le)
        exact (mul_le_mul_of_nonneg_left a1 hq0).trans (by simpa only [pow_zero, one_mul] using hN₁ r hr1)
      have hRle : 2 * (Rr : ℝ) + 5 ≤ 7 * (L : ℝ) * r := by
        suffices h3 : (Rr : ℝ) ≤ (L : ℝ) * r by nlinarith
        · exact_mod_cast (Nat.mul_le_mul_left _ (Nat.div_le_self _ _) : Rr ≤ L * r)
      have hweight : D * e₁ ≤ Cw * Real.exp (-(c.δ₂ / 16 * r)) := by
        refine (mul_le_mul_of_nonneg_right (hwt δ (by rw [hδdef]; linarith) r) he₁p.le).trans ?_
        rw [he₁, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (zero_le_one.trans hCw)
      have h2 : q * ((1 / η₃) * (2 * (Rr : ℝ) + 5) ^ 4 * e₁) * D ≤ 2⁻¹ ^ 9 := by
        refine le_trans ?_ (hN₂ r hr2)
        calc
          _ = q * (1 / η₃) * (2 * (Rr : ℝ) + 5) ^ 4 * (D * e₁) := by ring
          _ ≤ q * (1 / η₃) * (7 * (L : ℝ) * r) ^ 4 * (Cw * Real.exp (-(c.δ₂ / 16 * r))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRle 4) (by positivity))
              hweight (mul_nonneg hDp.le he₁p.le) (by positivity)
          _ = _ := by ring
      rw [le_div_iff₀ hDp]
      have hAq : (L : ℝ) ^ 4 * Aa ≤ q := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hsum : 0 ≤ 1 / Dr + (1 / η₃) * (2 * (Rr : ℝ) + 5) ^ 4 * e₁ :=
        add_nonneg (one_div_nonneg.mpr hDrp.le) (mul_nonneg (by positivity) he₁p.le)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAq hsum) hDp.le).trans ?_
      calc
        _ = q * (D / Dr) + q * ((1 / η₃) * (2 * (Rr : ℝ) + 5) ^ 4 * e₁) * D := by ring
        _ ≤ 2⁻¹ ^ 9 + 2⁻¹ ^ 9 := add_le_add h1 h2
        _ = 2⁻¹ ^ 8 := by norm_num
  refine ⟨max (max 16 N₁) (max N₂ N₃), fun blockIndex hn => ⟨1, one_pos, fun σ _ _ p _ => ⟨0, fun Cs _ E _ =>
    ⟨0, fun n₀ _ => ⟨0, fun CE _ => ⟨0, fun y₁ _ => ?_⟩⟩⟩⟩⟩⟩
  exact @fun r hr => key r (hn.trans hr)
end YangMills.Construction.ColdStepAtMirrorFrames
