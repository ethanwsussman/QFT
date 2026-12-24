import YangMills.Polymers.Contours.FitsOfASetting
import Mathlib.Analysis.Calculus.Deriv.Shift
import YangMills.Polymers.Contours.ActionAlongMovesProof
import YangMills.Polymers.Contours.SharesOfHoledFieldsForget
import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
import YangMills.Polymers.Defects.TorusAtAFrameDefsProof
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages LumpContours TopLevelSites TorusFields TorusFrame StepSettings StepCosts RenormalizationStepParameters TorusLumps
theorem levelShareBounded_of_complementRegular (hc : ComplementOfThickenedLumpsRegular) :
    LevelShareBounded := fun T hT => by
  obtain ⟨-, -, -, -, -, -, -, hN, hchain⟩ := hT.chain
  refine ⟨T.N 0 * (2 * T.threshold) ^ 2 + 1, ?_, ?_⟩
  · have := hN 0; positivity [hT.σ_pos]
  intro y R hy hR n _ hn s hs Y; have hfit : R.params.Admissible := hR ▸ hT.fits y hy
  have hσ : R.params.threshold = T.threshold := by rw [hR]; rfl
  have hLe : R.params.side = T.side := by rw [hR]; rfl
  have hae : R.params.coupling = T.coupling := by rw [hR]; rfl
  obtain ⟨C, s₀, hsit, -⟩ := ChartSetting.exists_stepSituation hs (by rw [hR]; exact hn)
  obtain ⟨hs₀, hs₁, hlarge, hF⟩ := stepSituation_regular_and_cold hc hfit hsit
  let F := torusFrame R.params.side R.depth n
  have hamb : IsAdmissibleAmbient F := isAdmissibleAmbient_torusFrame (by omega)
  obtain ⟨hreg, hcold⟩ := hF F (fun _ => rfl); rw [hσ] at hs₁
  have hle : s₀ ≤ T.σA := by linarith [hT.σ_le]
  have hall := hchain F 2047 _ hLe hamb (by norm_num) hreg s₀ _ hs₀ hle hcold
  have hY := hall.2.2.1.2.2.2.2.2.2.2.1 (torusSiteInFrame F F.top Y)
  refine hae.symm ▸ ⟨hY.1, hY.2.trans (le_add_of_le_of_nonneg ?_ zero_le_one)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hs₁ 2) (hN 0).le
end YangMills.Construction.ClusterExpansionOfAStep
namespace YangMills.Construction
set_option linter.unusedSectionVars false
open scoped Quaternion
namespace RegionShares
open BlockAverages TorusFields TorusShares TorusLumps StepCosts ColdChain HoledShares
section Estimates
variable {a δ : ℝ} {L : ℕ} {lam ρ σA cg : ℝ} {N : ℕ → ℝ}
theorem levelShare_succ_sub_le (hch : ColdChainConstants a δ L lam ρ σA cg N) (t m : ℕ) [NeZero m]
    (X X' : Finset (TorusSite m)) (W W' : TorusField m) (y : TorusSite m) (r : ℕ) (s : ℝ)
    (hm : 64 ≤ m) (hs : 0 < s) (hsσ : s ≤ σA) (hX : IsLocallyOrthantClosed X 1024)
    (hX' : IsLocallyOrthantClosed X' 1024)
    (hc : IsColdOn X s W) (hc' : IsColdOn X' s W') (hag : RegionsAgreeNear X X' W W' y r) :
    |levelShare a L (t + 1) X y W - levelShare a L (t + 1) X' y W'| ≤ σA ^ 2 * N 0 * Real.exp (-(δ * r)) := by
  have bound := levelShare_succ_sub_le_of_cells hch t X X' W W' y y r s hm hm hs hsσ 1024 le_rfl
    (TorusFrame.isOrthantRegular_torusFrame hX) (TorusFrame.isOrthantRegular_torusFrame hX')
    (TorusFrame.isCold_torusFrame hc) (TorusFrame.isCold_torusFrame hc') (regionsAgreeNear_to_agreeOnBall hag.1 hag.1 hag.2.1 hag.2.2)
  rw [neg_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs.le hsσ 2) (hch.2.2.2.2.2.2.2.1 0).le) (Real.exp_pos _).le)
-- Use the same one-bond derivative estimate at every depth, including the bare action.
theorem levelShare_multiplyAtBond_sub_le (hL : Odd L) (hch : ColdChainConstants a δ L lam ρ σA cg N) (t m : ℕ) [NeZero m]
    (X : Finset (TorusSite m)) (W : TorusField m) (b : TorusBond m) (v : imaginaryQuaternions) (y : TorusSite m)
    (s : ℝ) (hm : 64 ≤ m) (hs : 0 < s) (hsσ : s ≤ σA) (hX : IsLocallyOrthantClosed X 1024)
    (hc : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → IsColdOn X s (multiplyAtBond b (τ • v) W)) :
    |levelShare a L t X y (multiplyAtBond b v W) - levelShare a L t X y W| ≤
      (LevelAction.baseLevelBound + (N 1 + N 2 + N 3)) * ‖(v : ℍ[ℝ])‖ * Real.exp (-(δ * TorusFields.supDist y b.1)) := by
  let D := LevelAction.baseLevelBound + (N 1 + N 2 + N 3)
  let c : Fin 1 → TorusBond m := fun _ => b
  let f := fun τ : ℝ => levelShare a L t X y (multiplyAtBond b (τ • v) W)
  have key (τ₀ : ℝ) (h0 : 0 ≤ τ₀) (h1 : τ₀ ≤ 1) : ∃ f' : ℝ, HasDerivAt f f' τ₀ ∧
      |f'| ≤ D * ‖(v : ℍ[ℝ])‖ * Real.exp (-(δ * _root_.YangMills.Construction.TorusFields.supDist y b.1)) := by
    let V := multiplyAtBond b (τ₀ • v) W
    have hcold : LevelAction.IsColdOn σA X V := fun p hp => by
      obtain ⟨hlt, hmem⟩ := mem_plaquettesIn_iff_forall_vertex.mp hp
      exact (hc τ₀ h0 h1 _ _ _ hlt hmem).trans_le hsσ
    have hE := LevelAction.levelEstimates hL hch t hm hX hcold
    let J (u : imaginaryQuaternions) := mixedDeriv (levelShare a L t X y) V c (fun _ => u); refine ⟨J v, ?_, ?_⟩
    · let g := fun σ : Fin 1 → ℝ => levelShare a L t X y (perturb c (fun _ => v) σ V)
      have hline : HasDerivAt (fun τ => g (fun _ => τ)) (J v) (τ₀ - τ₀) := by
        rw [sub_self]
        exact LineCalculus.hasDerivAt_finOneLine ((hE.1 y 1 c (fun _ => v)).differentiableAt (by norm_num))
      refine (hline.comp_sub_const τ₀ τ₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
      refine congrArg (levelShare a L t X y) ?_; funext x i
      simp only [perturb, Finset.univ_unique, Finset.sum_singleton, c, V, multiplyAtBond]
      by_cases h : (x, i) = b
      · simp only [if_pos h, if_pos h.symm, ← mul_assoc, TorusFrame.expUnit_smul_mul, sub_add_cancel]
      · simp [h, Ne.symm h, expUnit_zero]
    · rw [← Real.norm_eq_abs, mul_right_comm]
      refine UnitSphereBounds.norm_le (g := J) (fun r u => ?_) (fun u hu => ?_) v
      · simpa only [Finset.univ_unique, Finset.prod_singleton] using
          mixedDeriv_scale_directions (levelShare a L t X y) V c (fun _ => u) (fun _ => r)
      · rw [Real.norm_eq_abs, ← neg_mul]; exact hE.2.2.1 1 c (fun _ => u) 0 y le_rfl (by norm_num) (fun _ => hu)
  choose! f' hf' hb using key
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f) (f' := f')
    (C := D * ‖(v : ℍ[ℝ])‖ * Real.exp (-(δ * _root_.YangMills.Construction.TorusFields.supDist y b.1)))
    (fun x hx => (hf' x hx.1 hx.2).hasDerivWithinAt) (fun x hx => by simpa using hb x hx.1 hx.2.le)
  have hzero : multiplyAtBond b ((0 : ℝ) • v) W = W := funext fun z => funext fun i => by
    simp [multiplyAtBond, expUnit_zero]
  simpa only [f, one_smul, hzero, Real.norm_eq_abs] using hmvt
end Estimates
end RegionShares
namespace TorusShares
open BlockAverages TorusFields TorusLumps StepCosts ColdChain RegionShares HoledShares
theorem shareLocalityExists_holds : ShareLocalityExists := fun a δ L lam ρ σA cg N ha hL hch => by
  have hσ : 0 < σA := hch.2.2.2.2.2.1; have hN : ∀ k, 0 < N k := hch.2.2.2.2.2.2.2.1
  let D := LevelAction.baseLevelBound + (N 1 + N 2 + N 3); have hD : 0 < D := LevelAction.levelBound_pos hN
  have hsq : 0 < σA ^ 2 * N 0 := by positivity [hN 0]
  refine ⟨σA ^ 2 * N 0 + D, by positivity, ?_, ?_⟩
  · intro t m _ X X' W W' y r s hm hs hsσ hX hX' hc hc' hr hag
    cases t with
    | zero => rw [levelShare_zero_eq_of_agreement a L hr hr hag.2.1 hag.2.2, sub_self, abs_zero]; positivity
    | succ t =>
      refine (levelShare_succ_sub_le hch t m X X' W W' y r s hm hs hsσ hX hX' hc hc' hag).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (Real.exp_pos _).le
  · intro t m _ X W b v y s hm hs hsσ hX hc
    have hb : 0 < Real.exp (-(δ * _root_.YangMills.Construction.TorusFields.supDist y b.1)) := Real.exp_pos _
    have hv := norm_nonneg (v : ℍ[ℝ])
    refine (levelShare_multiplyAtBond_sub_le hL hch t m X W b v y s hm hs hsσ hX hc).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsq.le) hv) hb.le
end TorusShares
end YangMills.Construction
open scoped Quaternion
namespace YangMills.Construction.HoledShares
open BlockAverages LumpContours HoleBounds TorusFields TorusLumps StepCosts ColdChain
section Regions
variable {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {F : BlockFrame} {n : ℕ} [NeZero n]
theorem isOrthantRegular_univ (hs : ∀ i, F.extent i = n) (m : ℕ) :
    IsOrthantRegular (cellsOfSites F (Finset.univ : Finset (TorusSite n))) m := fun z => by
  refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun q _ _ h _ _ => ?_⟩
  exact (TopLevelSites.mem_cellsOfSites_iff hs).mpr (Finset.mem_univ _)
end Regions
section Transfer
variable {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {n n' : ℕ} [NeZero n] [NeZero n']
theorem not_mem_thickening_of_noHotLumpNear {V : TorusField n} {y : TorusSite n} {m : ℕ}
    (hm : 2 ^ 16 ≤ m) (hno : NoHotLumpNear ℓ V y m) (h : Fin 4 → ℤ) (hbox : OffsetInBox (m - 2 ^ 16) h) :
    y + siteOfInt h ∉ thickening lumpRange (torusHotSites ℓ V) := by
  classical
  intro hz; obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hz).2
  have h1 : supDist y (y + siteOfInt h) ≤ m - 2 ^ 16 := TorusFields.supDist_add_le_of_offsetInBox _ hbox
  have h2 := supDist_triangle y (y + siteOfInt h) u; have h3 := hno u hu
  have h4 : lumpRange = 2 ^ 12 := rfl; omega
end Transfer
theorem sharesOfHoledFieldsForget_of_complementRegular
    (hreg : ComplementOfThickenedLumpsRegular) : SharesOfHoledFieldsForget := by
  intro δ lam ρ σA cg N ℓ hC hfit hσ t n n' _ _ V V' y y' m hLn hm hn hn' hag
  have hs : ∀ i, (torusFrame ℓ.side t n).extent i = n := fun _ => rfl
  have hs' : ∀ i, (torusFrame ℓ.side t n').extent i = n' := fun _ => rfl
  have hr := TopLevelSites.isOrthantRegular_cellsOfSites_compl_thickening hreg hfit hLn hs V
  have hc := TopLevelSites.isCold_cellsOfSites_compl_thickening hfit hLn hs V
  have hag' : FieldsAgreeNear V V' y y' (m - 2 ^ 16) := by
    intro b hb; apply hag
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hb.1 i; omega
    · have := hb.2 i; omega
  have compare (S' : Finset (TorusSite n')) :=
    TorusShares.levelShare_succ_sub_le_of_cells hC t (coldRegion ℓ V) S' V V' y y' (m - 2 ^ 16)
      ℓ.threshold (by omega) (by omega) hfit.σ_pos hσ 2047 (by norm_num) hr
  constructor <;> intro hLn' hb
  · refine compare (coldRegion ℓ V')
      (TopLevelSites.isOrthantRegular_cellsOfSites_compl_thickening hreg hfit hLn' hs' V') hc
      (TopLevelSites.isCold_cellsOfSites_compl_thickening hfit hLn' hs' V')
      (TorusShares.regionsAgreeNear_to_agreeOnBall (by omega) (by omega) ?_ hag')
    intro h hh; simp only [coldRegion, Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not]
    rcases hb with hb | ⟨h1, h2⟩
    · exact mem_thickening_iff_of_fieldsAgreeNear hfit hLn hLn' hm hn hn' hag hb h hh
    · exact iff_of_false (not_mem_thickening_of_noHotLumpNear hm h1 h hh)
        (not_mem_thickening_of_noHotLumpNear hm h2 h hh)
  · refine compare Finset.univ (isOrthantRegular_univ hs' 2047) hc (TopLevelSites.isCold_readAtLevel hs' hLn')
      (TorusShares.regionsAgreeNear_to_agreeOnBall (by omega) (by omega) ?_ hag')
    intro h hh; simp only [coldRegion, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact not_mem_thickening_of_noHotLumpNear hm hb h hh
end YangMills.Construction.HoledShares
