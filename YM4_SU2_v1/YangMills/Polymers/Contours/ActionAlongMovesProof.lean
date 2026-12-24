import YangMills.Polymers.Contours.MovesOfFreeBondsForm
import YangMills.Polymers.Contours.ContoursFromBases
noncomputable section
namespace YangMills.Construction.LevelAction
open BlockAverages hiding unitStep gaugeTransform
open TorusFields TorusPaths TorusLumps TorusChain StepCosts TorusContours ColdChain
variable {n k : ℕ}
variable [NeZero n]
-- Levels
def vertexWeight (y : TorusSite n) (p : TorusPlaquette n) : ℝ :=
  (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) / 4
theorem abs_vertexWeight_le (y : TorusSite n) (p : TorusPlaquette n) : |vertexWeight y p| ≤ 1 := by
  unfold vertexWeight
  have h : (plaquetteVertices p.1 p.2.1 p.2.2).count y ≤ 4 := List.count_le_length
  have h' : (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h
  rw [abs_of_nonneg (by positivity)]; linarith
theorem levelShare_zero (a : ℝ) (L : ℕ) (X : Finset (TorusSite n)) (y : TorusSite n) : levelShare a L 0 X y =
      fun W' => ∑ p ∈ plaquettesIn X, vertexWeight y p * plaquetteEnergy W' p.1 p.2.1 p.2.2 := rfl
theorem one_le_exp_one_mul_exp {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {d : ℕ} (hd : d ≤ 4) :
    (1 : ℝ) ≤ Real.exp 1 * Real.exp (-δ * d) := by
  rw [← Real.exp_add]; apply Real.one_le_exp
  nlinarith [(show (d : ℝ) ≤ 4 by exact_mod_cast hd)]
def baseLevelBound : ℝ := 64 * (8 * letterDerivBound) ^ 4 * Real.exp 1
theorem baseLevelBound_nonneg : 0 ≤ baseLevelBound := by
  have := one_le_letterDerivBound
  unfold baseLevelBound; positivity
private theorem weighted_plaquette_decay {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (P : Finset (TorusPlaquette n)) (w : TorusPlaquette n → ℝ) (W : TorusField n)
    (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (hX : AreUnitVectors Xs) (hw : ∀ p, |w p| ≤ 1) (d : ℕ)
    (hd : ∀ p : TorusPlaquette n, w p ≠ 0 → (∀ l, (c l).1 ∈ plaquetteVertices p.1 p.2.1 p.2.2) → d ≤ 4) :
    |mixedDeriv (fun U => ∑ p ∈ P, w p * plaquetteEnergy U p.1 p.2.1 p.2.2) W c Xs| ≤
      baseLevelBound * Real.exp (-δ * d) := by
  obtain ⟨hb, hs⟩ := weighted_plaquette_estimate hk1 hk P w c Xs hX W hw
  by_cases he : d ≤ 4
  · unfold baseLevelBound; rw [mul_assoc]
    exact hb.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_one_mul_exp hδ hδ8 he))
  · have hz := not_not.mp (mt hs (fun ⟨p, _, hp, h⟩ => he (hd p hp h)))
    rw [hz, abs_zero]; positivity [baseLevelBound_nonneg]
theorem contDiff_weighted_sum (P : Finset (TorusPlaquette n)) (w : TorusPlaquette n → ℝ) (c : Fin k → TorusBond n)
    (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) :
    ContDiff ℝ ⊤ fun σ : Fin k → ℝ => ∑ p ∈ P, w p * plaquetteEnergy (perturb c Xs σ W) p.1 p.2.1 p.2.2 :=
  ContDiff.sum fun p _ => contDiff_const.mul (contDiff_perturbedPlaquetteEnergy c Xs W p)
theorem mixedDeriv_levelShare_zero_congr (a : ℝ) (L : ℕ) {X X' : Finset (TorusSite n)} {W W' : TorusField n}
    (y : TorusSite n) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (hXX : ∀ u, supDist u y ≤
    4 → (u ∈ X ↔ u ∈ X')) (hWW : ∀ u i, supDist u y ≤ 4 → supDist (u + unitStep n i) y ≤ 4 → W u i = W' u i) :
    mixedDeriv (levelShare a L 0 X y) W c Xs = mixedDeriv (levelShare a L 0 X' y) W' c Xs := by
  unfold mixedDeriv
  suffices hf : (fun σ : Fin k → ℝ => levelShare a L 0 X y (perturb c Xs σ W)) =
      fun σ => levelShare a L 0 X' y (perturb c Xs σ W') by rw [hf]
  · funext σ
    apply StepCosts.levelShare_zero_congr_on (P := fun z => supDist z y ≤ 4) a L y
      (fun p hy z hz => supDist_le_four_of_mem_plaquetteVertices p hz hy) hXX
    intro u i hu hi; unfold perturb; rw [hWW u i hu hi]
theorem mixedDeriv_sum_sites {sh : TorusSite n → TorusField n → ℝ} {W : TorusField n}
    (hs : ∀ y, ContDiffThreeAt (sh y) W) (hk : k ≤ 3) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) :
    mixedDeriv (fun W'' => ∑ y, sh y W'') W c Xs = ∑ y, mixedDeriv (sh y) W c Xs := by
  unfold mixedDeriv
  have hc : ∀ y ∈ (Finset.univ : Finset (TorusSite n)),
      ContDiffAt ℝ k (fun σ : Fin k → ℝ => sh y (perturb c Xs σ W)) 0 := fun y _ =>
    (hs y k c Xs).of_le (by exact_mod_cast hk)
  rw [iteratedFDeriv_fun_sum_apply hc, ContinuousMultilinearMap.sum_apply]
def siteSumConstant (δ : ℝ) : ℝ := (2 / (1 - Real.exp (-δ / 4))) ^ 4
theorem abs_mixedDeriv_sub_le {sh sh' : TorusSite n → TorusField n → ℝ} {A A' : TorusField n → ℝ}
    {W W' : TorusField n} {z : TorusSite n} {m : ℕ}
    {δ D Ee : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (hE : 0 ≤ Ee) (hk1 : 1 ≤ k) (hk : k ≤ 3) (c : Fin k → TorusBond n)
    (Xs : Fin k → imaginaryQuaternions) (hA : A = fun W'' => ∑ y, sh y W'') (hA' : A' = fun W'' => ∑ y, sh' y W'')
    (hs : ∀ y, ContDiffThreeAt (sh y) W) (hs' : ∀ y, ContDiffThreeAt (sh' y) W')
    (hd : ∀ y l, |mixedDeriv (sh y) W c Xs| ≤ D * Real.exp (-δ * supDist y (c l).1))
    (hd' : ∀ y l, |mixedDeriv (sh' y) W' c Xs| ≤ D * Real.exp (-δ * supDist y (c l).1))
    (hc : ∀ l, 4 * supDist (c l).1 z + 4 ≤ m) (hn : ∀ y, 2 * supDist y z ≤ m →
      |mixedDeriv (sh y) W c Xs - mixedDeriv (sh' y) W' c Xs| ≤ Ee * Real.exp (-δ * m)) :
    |mixedDeriv A W c Xs - mixedDeriv A' W' c Xs| ≤
      (Ee + 2 * D * siteSumConstant (δ / 2 / 2)) * ((m : ℝ) + 1) ^ 4 * Real.exp (-δ * m / 8) := by
  rw [hA, hA', mixedDeriv_sum_sites hs hk, mixedDeriv_sum_sites hs' hk]
  set l₀ : Fin k := ⟨0, hk1⟩
  have hfar (y) (hy : m < 2 * supDist y z) : |mixedDeriv (sh y) W c Xs| ≤ D * Real.exp (-(δ / 2) * supDist y z) ∧
      |mixedDeriv (sh' y) W' c Xs| ≤ D * Real.exp (-(δ / 2) * supDist y z) := by
    have h1 := supDist_triangle y (c l₀).1 z; have h2 := hc l₀
    have h3 : (supDist y z : ℝ) ≤ 2 * supDist y (c l₀).1 := by
      exact_mod_cast (show supDist y z ≤ 2 * supDist y (c l₀).1 by omega)
    have h4 : Real.exp (-δ * supDist y (c l₀).1) ≤ Real.exp (-(δ / 2) * supDist y z) := by
      apply Real.exp_le_exp.mpr; nlinarith
    exact ⟨(hd y l₀).trans (mul_le_mul_of_nonneg_left h4 hD), (hd' y l₀).trans (mul_le_mul_of_nonneg_left h4 hD)⟩
  have hmain := abs_sum_sub_sum_le_of_near_of_far (half_pos hδ) hD (mul_nonneg hE (Real.exp_pos _).le) hn hfar
  refine hmain.trans ?_; unfold siteSumConstant
  rw [show -(δ / 2) * (m : ℝ) / 4 = -δ * m / 8 by ring, add_mul, add_mul]; refine add_le_add ?_ ?_
  · rw [← mul_assoc, mul_comm _ Ee]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [show 0 ≤ δ * m by positivity]
  · rw [mul_right_comm (2 * D) (Real.exp _) _]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)))) (Real.exp_pos _).le
-- Positive
theorem torusFrame_period_top (L t n : ℕ) (i : Fin 4) : (torusFrame L t n).period (torusFrame L t n).top i = n := by
  simp [torusFrame, BlockFrame.period]
local instance torusFrame_period_neZero (L t n : ℕ) [NeZero L] [NeZero n] (j : ℕ) (i : Fin 4) :
    NeZero ((torusFrame L t n).period j i) :=
  ⟨by
    show n * L ^ _ ≠ 0
    exact mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne L))⟩
def LevelEstimates (a : ℝ) (L t : ℕ) (δ D : ℝ) (X : Finset (TorusSite n)) (W : TorusField n) : Prop :=
  (∀ y, ContDiffThreeAt (levelShare a L t X y) W) ∧ ContDiffThreeAt (actionAtLevel a L t X) W ∧
  (∀ (k : ℕ) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (l₀ : Fin k) (y : TorusSite n),
    1 ≤ k → k ≤ 3 → AreUnitVectors Xs →
    |mixedDeriv (levelShare a L t X y) W c Xs| ≤ D * Real.exp (-δ * supDist y (c l₀).1)) ∧
  (∀ (k : ℕ) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions), 2 ≤ k → k ≤ 3 → AreUnitVectors Xs →
    |mixedDeriv (actionAtLevel a L t X) W c Xs| ≤ D * Real.exp (-δ * bondListSpread c))
theorem mixedDeriv_levelShare_succ (a : ℝ) (L t : ℕ) [NeZero L] (X : Finset (TorusSite n))
    (y : TorusSite n) (W : TorusField n) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) :
    mixedDeriv (levelShare a L (t + 1) X y) W c Xs =
      mixedBondDerivative (minimalCellShare a (cellsOfSites (torusFrame L t n) X)
        (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y))
        (readAtLevel (torusFrame L t n) (torusFrame L t n).top W)
        (fun l => (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (c l).1, (c l).2)) Xs := by
  exact mixedDeriv_readAtLevel (torusFrame_period_top L t n) (minimalCellShare a (cellsOfSites (torusFrame L t n) X)
      (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y)) W c Xs
private theorem smallOrder_le_sum {N : ℕ → ℝ} (hN : ∀ j, 0 < N j) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) : N j ≤ N 1 + N 2 + N 3 := by
  interval_cases j <;> linarith [hN 1, hN 2, hN 3]
theorem levelBound_pos {N : ℕ → ℝ} (hN : ∀ j, 0 < N j) : 0 < baseLevelBound + (N 1 + N 2 + N 3) :=
  add_pos_of_nonneg_of_pos baseLevelBound_nonneg (add_pos (add_pos (hN 1) (hN 2)) (hN 3))
theorem derivativeScale_mul_le_sum {s : ℝ} {N : ℕ → ℝ} (hs : 0 ≤ s) (hN : ∀ j, 0 < N j)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) : derivativeScale s j * N j ≤ (1 + s) * (N 1 + N 2 + N 3) := by
  have hscale : derivativeScale s j ≤ 1 + s := by
    simp only [derivativeScale, if_neg (by omega : j ≠ 0)]
    split_ifs <;> linarith
  exact mul_le_mul hscale (smallOrder_le_sum hN hj₁ hj₃) (hN j).le (by linarith)
theorem levelEstimates {a δ lam ρ σA cg : ℝ} {L : ℕ} {N : ℕ → ℝ}
    (hL : Odd L) (hc : ColdChainConstants a δ L lam ρ σA cg N) (t : ℕ) (hn : 64 ≤ n)
    {X : Finset (TorusSite n)} {W : TorusField n} (hreg : IsRegularRegion X 1024) (hcold : IsColdOn σA X W) :
    LevelEstimates a L t δ (baseLevelBound + (N 1 + N 2 + N 3)) X W := by
  obtain ⟨hδ, hδ8, _, _, _, hσ, _, hN, hch⟩ := hc
  cases t with
  | zero =>
    have hbase : baseLevelBound ≤ baseLevelBound + (N 1 + N 2 + N 3) :=
      le_add_of_nonneg_right (add_nonneg (add_nonneg (hN 1).le (hN 2).le) (hN 3).le)
    have hw : actionAtLevel a L 0 X =
        fun W' => ∑ p ∈ plaquettesIn X, (fun _ => (1 : ℝ)) p * plaquetteEnergy W' p.1 p.2.1 p.2.2 := funext fun W' => by
      simp only [one_mul]; rfl
    refine ⟨fun y k c Xs => ?_, fun k c Xs => ?_, fun k c Xs l₀ y a1 a2 a3 => ?_, fun k c Xs a1 a2 a3 => ?_⟩
    · rw [levelShare_zero]
      exact ((contDiff_weighted_sum (plaquettesIn X) (vertexWeight y) c Xs W).of_le le_top).contDiffAt
    · exact hw.symm ▸ ((contDiff_weighted_sum (plaquettesIn X) (fun _ => (1 : ℝ)) c Xs W).of_le le_top).contDiffAt
    · rw [levelShare_zero]
      refine le_trans (weighted_plaquette_decay hδ hδ8 (plaquettesIn X) (vertexWeight y) W c Xs a1 a2 a3
        (abs_vertexWeight_le y) (supDist y (c l₀).1) ?_) (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le)
      intro p hp h
      refine supDist_le_four_of_mem_plaquetteVertices p (Classical.byContradiction fun hn => hp ?_) (h l₀)
      simp [vertexWeight, List.count_eq_zero_of_not_mem hn]
    · rw [hw]
      exact le_trans (weighted_plaquette_decay hδ hδ8 (plaquettesIn X) (fun _ => 1) W c Xs (by omega) a2 a3 (by simp) (bondListSpread c)
        (fun p _ hp => Finset.sup_le fun l _ => Finset.sup_le fun l' _ =>
          supDist_le_four_of_mem_plaquetteVertices p (hp l) (hp l'))) (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le)
  | succ t =>
    have bound {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) : N j ≤ baseLevelBound + (N 1 + N 2 + N 3) :=
      (smallOrder_le_sum hN hj hj').trans (le_add_of_nonneg_left baseLevelBound_nonneg)
    haveI : NeZero L := ⟨hL.pos.ne'⟩
    have hp := torusFrame_period_top L t n
    have hamb : IsAdmissibleAmbient (torusFrame L t n) := Or.inr fun _ => hn
    have hreg' := isOrthantRegular_of_isRegularRegion hp hreg
    obtain ⟨-, -, H3, -⟩ := hch (torusFrame L t n) 1024 (cellsOfSites (torusFrame L t n) X) rfl hamb le_rfl hreg' σA _
      hσ le_rfl (isCold_of_isColdOn (F := torusFrame L t n) hp hcold)
    obtain ⟨hAn, hSn, -, -, -, hTot, hShare, -, -⟩ := H3
    refine ⟨fun y => contDiffThreeAt_of_isBondAnalyticAt hp (hSn _), contDiffThreeAt_of_isBondAnalyticAt hp hAn, ?_, ?_⟩
    · intro k c Xs l₀ y a1 a2 a3; rw [mixedDeriv_levelShare_succ]
      refine (hShare _ k _ Xs a1 a3).trans ?_; simp only [bondListDistance, cellSupDist_torusSiteInFrame hp]
      have hd := (Nat.cast_le (α := ℝ)).mpr (Finset.le_sup (f := fun l => supDist y (c l).1) (Finset.mem_univ l₀))
      refine mul_le_mul (bound a1 a2)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hδ.le))) (Real.exp_pos _).le ?_
      exact (hN k).le.trans (bound a1 a2)
    · intro k c Xs a1 a2 a3
      erw [mixedDeriv_readAtLevel hp (minimalAction a (cellsOfSites (torusFrame L t n) X) (torusFrame L t n).top)]
      refine (hTot k _ Xs a1 a3).trans ?_
      simp only [bondListDiameter, bondListSpread, cellSupDist_torusSiteInFrame hp]
      exact mul_le_mul_of_nonneg_right (bound (by omega) a2) (Real.exp_pos _).le
theorem actionSmoothAlongMoves_of_minimalChain (hLV : minimalChainExistenceStatement) :
    ActionSmoothAlongMoves := fun a δ L lam ρ σA cg N ha hL hc => by
  have hc0 := hc
  obtain ⟨hδ, _, _, _, _, hσ, _, hN, hch⟩ := hc
  let D := baseLevelBound + (N 1 + N 2 + N 3)
  have hD : 0 < D := levelBound_pos hN
  let E := (1 + σA) * D + 2 * D * siteSumConstant (δ / 2 / 2)
  refine ⟨max D (max (D * siteSumConstant δ) E), hD.trans_le (le_max_left _ _), fun t n _ hn X W hreg hcold => ?_⟩
  have sum_eq (S : Finset (TorusSite n)) : actionAtLevel a L t S = fun V => ∑ y, levelShare a L t S y V := by
    cases t with
    | zero => exact funext fun W => (StepCosts.sum_levelShare_level_zero a L S W).symm
    | succ t => exact actionAtLevel_succ_eq_sum_levelShare hLV ha.le hL.pos t (by omega) S
  have hF : LevelEstimates a L t δ D X W := levelEstimates hL hc0 t hn hreg hcold
  refine ⟨hF.2.1, fun k c Xs hk1 hk hX => ?_, fun X' W' z m hreg' hcold' hm hXX hWW k c Xs hk1 hk2 hX hcz => ?_⟩
  · rcases Nat.lt_or_ge 1 k with h2 | h2
    · exact (hF.2.2.2 k c Xs h2 hk hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · obtain rfl : k = 1 := by omega
      rw [bondListSpread_of_fin_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      refine le_trans ?_ ((le_max_left (D * siteSumConstant δ) E).trans (le_max_right D _))
      rw [sum_eq X, mixedDeriv_sum_sites hF.1 (by norm_num)]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun y _ => hF.2.2.1 1 c Xs 0 y le_rfl (by norm_num) hX).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_supDist_le hδ _) hD.le
  · have hF' : LevelEstimates a L t δ D X' W' := levelEstimates hL hc0 t hn hreg' hcold'
    have hnear (y) (hy : 2 * supDist y z ≤ m) :
        |mixedDeriv (levelShare a L t X y) W c Xs - mixedDeriv (levelShare a L t X' y) W' c Xs| ≤
          ((1 + σA) * D) * Real.exp (-δ * m) := by
      cases t with
      | zero =>
        have hm4 := hcz ⟨0, hk1⟩
        have e := mixedDeriv_levelShare_zero_congr a L (X := X) (X' := X') (W := W) (W' := W') y c Xs
          (fun u hu => hXX u (by
            have := supDist_triangle u y z
            omega))
          (fun u i hu hu' => hWW u i (by
            have := supDist_triangle u y z
            omega) (by
            have := supDist_triangle (u + unitStep n i) y z
            omega))
        rw [e, sub_self, abs_zero]; positivity
      | succ t =>
        haveI : NeZero L := ⟨hL.pos.ne'⟩
        have hp := torusFrame_period_top L t n
        have hamb : IsAdmissibleAmbient (torusFrame L t n) := Or.inr fun _ => hn
        have hR := isOrthantRegular_of_isRegularRegion hp hreg
        have hR' := isOrthantRegular_of_isRegularRegion hp hreg'
        have hC := isCold_of_isColdOn (F := torusFrame L t n) hp hcold
        have hC' := isCold_of_isColdOn (F := torusFrame L t n) hp hcold'
        obtain ⟨-, -, -, -, H⟩ :=
          hch (torusFrame L t n) 1024 (cellsOfSites (torusFrame L t n) X) rfl hamb le_rfl hR σA _ hσ le_rfl hC
        set Y := torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y
        have hshift (h : Fin 4 → ℤ) : Y + siteOfCoords (torusFrame L t n).top h =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (y + siteOfInt h) := by
          rw [TopLevelSites.torusSiteInFrame_add hp, TopLevelSites.torusSiteInFrame_siteOfInt hp]
        have near (v : Fin 4 → ℤ) (hv : OffsetInBox m v) : supDist (y + siteOfInt v) z ≤ 2 * m := by
          have hd := TorusFields.supDist_add_le_of_offsetInBox y hv; rw [supDist_comm] at hd
          exact (supDist_triangle (y + siteOfInt v) y z).trans (by omega)
        have hagree : TorusShares.RegionsAgreeNear X X' W W' y m := by
          refine ⟨hm, fun v hv => hXX _ (near v hv), fun q hq => ?_⟩
          refine hWW (y + siteOfInt q.1) q.2 (near _ hq.1) ?_
          rw [← FrameTorusAction.siteOfInt_single, add_assoc, ← siteOfInt_add]; exact near _ hq.2
        have HL := (H (torusFrame L t n) (cellsOfSites (torusFrame L t n) X') _ Y Y m rfl rfl hamb hR' hC'
          (TorusShares.regionsAgreeNear_to_agreeOnBall hm hm hagree.2.1 hagree.2.2)).1
        choose e he hb using fun l => exists_offset_of_supDist y (c l).1
        have hbonds : offsetBonds Y (fun l => (e l, (c l).2)) =
            fun l => (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (c l).1, (c l).2) := funext fun l => by
          refine Prod.ext ?_ rfl
          show Y + siteOfCoords (torusFrame L t n).top (e l) =
            torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (c l).1
          rw [hshift, ← he l]
        have hbox (l) : BondWithinRadius m (e l, (c l).2) := by
          have h1 := hcz l; have h2 := supDist_triangle_right y z (c l).1
          have h3 : supDist y (c l).1 + 1 ≤ m := by omega
          refine BlockOffsets.offsetInBox_step_of_margin (k := m) (kk := e l) (c l).2 fun i => ?_
          have := hb l i
          rw [Int.abs_eq_natAbs]; omega
        have hfin := HL k (fun l => (e l, (c l).2)) Xs hbox hX; rw [hbonds] at hfin
        rw [mixedDeriv_levelShare_succ a L t X y W c Xs, mixedDeriv_levelShare_succ a L t X' y W' c Xs]
        refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        refine (derivativeScale_mul_le_sum hσ.le hN hk1 (by omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left baseLevelBound_nonneg) (by positivity)
    have hres := abs_mixedDeriv_sub_le (sh := fun y => levelShare a L t X y) (sh' := fun y => levelShare a L t X' y)
      hδ hD.le (by positivity : 0 ≤ (1 + σA) * D) hk1 (by omega) c Xs (sum_eq X) (sum_eq X') hF.1 hF'.1
      (fun y l => hF.2.2.1 k c Xs l y hk1 (by omega) hX)
      (fun y l => hF'.2.2.1 k c Xs l y hk1 (by omega) hX) hcz hnear
    have hle : E ≤ max D (max (D * siteSumConstant δ) E) := (le_max_right _ _).trans (le_max_right _ _)
    exact hres.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le)
end YangMills.Construction.LevelAction
end
