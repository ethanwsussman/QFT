import YangMills.Polymers.Contours.OffsetsOfABlock
import YangMills.Polymers.Contours.SharesOfHoledFieldsForget
import YangMills.Polymers.Contours.SumOfTheDensities
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusFields StepSettings RenormalizationStepParameters BlockOffsets
def BlockCostsAgree : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∀ (y : ℝ) (R : StepSetup), T.floorMin ≤ y → R.params = T.stepParameters y →
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], T.n₀ ≤ n → T.n₀ ≤ n' → ∀ (s : ChartSetting R n) (s' : ChartSetting R n')
      (Y : TorusSite n) (Y' : TorusSite n') (m k : ℕ) (η : FreeCoords s.free) (η' : FreeCoords s'.free),
      s.IsAdmissible → s'.IsAdmissible → SettingsAgreeNear s s' Y Y' m → 5 ≤ k → k ≤ m →
      CoordsAgreeNear s s' Y Y' k η η' → s.InBalls η → s'.InBalls η' → |s.blockCostAt Y η - s'.blockCostAt Y' η'| ≤
          (T.side : ℝ) ^ 4 * T.threshold ^ 2 * T.N 0 * Real.exp (-T.δ₁ * ((T.side * k - T.side - 2 ^ 16 : ℕ) : ℝ)) ∧
        s.logJacobianAt Y η = s'.logJacobianAt Y' η' ∧ (s.freeBondsOf Y).card = (s'.freeBondsOf Y').card

open BlockAverages LumpContours ColdStepAtMirrorFrames TorusLumps StepCosts
namespace BlockCosts
section Sites
variable {L n : ℕ} [NeZero L] [NeZero n]
theorem eq_of_toTorusSite_eq {x x' : (stepBlockFrame L n).Site 0} (e : (toTorusSite (n * L) x : TorusSite (n * L)) =
    toTorusSite (n * L) x') : x = x' := TopLevelSites.toTorusSite_injective period_zero e
theorem fineSite_shift (Y : TorusSite n) (h o : Fin 4 → ℤ) : fineSite L Y h o = fineSite L (Y + siteOfInt h) 0 o := by
  have e : fineSite L Y h o = siteOfInt (blockPoint L (fun i => ((Y i).cast : ℤ) + h i) o) := rfl
  rw [e, siteOfInt_blockPoint, siteOfInt_cast_add]
theorem toTorusSite_siteAtOffset (Y : TorusSite n) (h o : Fin 4 → ℤ) : (toTorusSite (n * L)
    (siteAtOffset (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h)) o) : TorusSite
    (n * L)) = fineSite L Y h o := by
  set A : Fin 4 → ℤ := fun i => (((Y + siteOfInt h : TorusSite n) i).cast : ℤ) with hA
  have e1 : siteAtOffset (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h)) o =
      (siteOfCoords (F := stepBlockFrame L n) 0 (blockPoint L A o) : (stepBlockFrame L n).Site 0) :=
    (siteOfCoords_blockPoint_depth (F := stepBlockFrame L n) A o).symm
  erw [e1, TopLevelSites.toTorusSite_siteOfCoords period_zero, siteOfInt_blockPoint,
    hA, siteOfInt_cast_self, ← fineSite_shift]
theorem cellCentreOnTorus_eq_fineSite (Y : TorusSite n) (h : Fin 4 → ℤ) :
    cellCentreOnTorus L (torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h)) = fineSite L Y h 0 := by
  simpa only [siteAtOffset, BlockAverages.siteOfCoords_zero, add_zero] using!
    toTorusSite_siteAtOffset (L := L) Y h 0
theorem torusSiteInFrame_add_unitStep (Y : TorusSite n) (h : Fin 4 → ℤ) (i : Fin 4) :
    torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h) + BlockAverages.unitStep 1 i =
      torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt (h + Pi.single i 1)) := by
  have hp : ∀ k, (stepBlockFrame L n).period 1 k = n := period_one
  rw [← TopLevelSites.torusSiteInFrame_step hp, BlockOffsets.unitStep_eq_siteOfInt,
    TorusFields.siteOfInt_add, add_assoc]
end Sites
section Settings
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
omit [NeZero n] [NeZero n'] in
theorem offsetInBox_mono {k m : ℕ} (hk : k ≤ m) {h : Fin 4 → ℤ} (hh : OffsetInBox k h) : OffsetInBox m h :=
  fun l => (hh l).trans (by exact_mod_cast hk)
theorem siteAtOffset_of_toTorusSite {L : ℕ} [NeZero L] {x : (stepBlockFrame L n).Site 0} {Y : TorusSite n}
    {h o : Fin 4 → ℤ} (e : toTorusSite (n * L) x = fineSite L Y h o) :
    x = siteAtOffset (torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h)) o :=
  eq_of_toTorusSite_eq (e.trans (toTorusSite_siteAtOffset Y h o).symm)
/-- A three-block buffer controls a kernel at every centre inside the box. -/
theorem fieldsAgreeNear_centre {L : ℕ} [NeZero L] {Y : TorusSite n} {Y' : TorusSite n'}
    {W : TorusField (n * L)} {W' : TorusField (n' * L)} {r : ℕ} {h : Fin 4 → ℤ} (hodd : Odd L) (hh : OffsetInBox r h)
    (agree : ∀ u o i, OffsetInBox (r + 3) u → o ∈ centredCube L → W (fineSite L Y u o) i = W' (fineSite L Y' u o) i) :
    FieldsAgreeNear W W' (cellCentreOnTorus L (torusSiteInFrame (stepBlockFrame L n) 1 (Y + siteOfInt h)))
      (cellCentreOnTorus L (torusSiteInFrame (stepBlockFrame L n') 1 (Y' + siteOfInt h))) (3 * L) := by
  rw [cellCentreOnTorus_eq_fineSite, cellCentreOnTorus_eq_fineSite]; rintro ⟨e, i⟩ hb
  have hz : (0 : Fin 4 → ℤ) ∈ centredCube L := centredCube_mem_abs.mpr fun j => by
    have := hodd.pos
    simp only [Pi.zero_apply, abs_zero]; omega
  have he : OffsetInBox (L * 4 - L) e := by
    rw [show L * 4 - L = 3 * L by omega]; exact hb.1
  obtain ⟨kk, o, ho, hkk, hx⟩ := exists_fineSite_add hodd (k := 4) (by decide) hz he
  change W (fineSite L Y h 0 + siteOfInt e) i = W' (fineSite L Y' h 0 + siteOfInt e) i; rw [hx, hx]
  refine agree _ _ i (fun j => ?_) ho; rw [Pi.add_apply]
  have := hh j; have := hkk j
  exact (abs_add_le _ _).trans (by omega)
omit [NeZero n] [NeZero n'] in
theorem offsetInBox_zero (m : ℕ) : OffsetInBox m (0 : Fin 4 → ℤ) := fun l => by simp
omit [NeZero n] [NeZero n'] in
theorem offsetInBox_single (i : Fin 4) : OffsetInBox 1 (Pi.single i (1 : ℤ) : Fin 4 → ℤ) :=
  fun l => by simpa only [Nat.cast_one] using PeriodicLattice.IsometryInvariance.abs_single_one_le i l
variable (hloc : BondKernelLocality) (hfit : R.params.Admissible)
variable (h16 : 16 ≤ n) (h16' : 16 ≤ n')
variable {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'} {m k : ℕ}
variable {η : FreeCoords s.free} {η' : FreeCoords s'.free} (hf : s.free ⊆ chartBonds R.params.side n)
variable (hag : SettingsAgreeNear s s' Y Y' m) (hk5 : 5 ≤ k) (hk : k ≤ m)
variable (hnear : CoordsAgreeNear s s' Y Y' k η η') (h : Fin 4 → ℤ) (i : Fin 4) (hh : OffsetInBox 1 h)
variable (hh' : OffsetInBox 1 (h + Pi.single i 1))
include hloc hfit h16 h16' s s' Y Y' m k η η' hf hag hk5 hk hnear h i hh hh'
theorem contourMean_eq : contourMean R.params.baseDepth (stepHotLumps R.params (s.field η)) s.bases
    (readAtLevel (stepBlockFrame R.params.side n) 0 (s.field η))
    (torusSiteInFrame (stepBlockFrame R.params.side n) 1 (Y + siteOfInt h), i) = contourMean R.params.baseDepth
    (stepHotLumps R.params (s'.field η')) s'.bases (readAtLevel (stepBlockFrame R.params.side n') 0 (s'.field η'))
    (torusSiteInFrame (stepBlockFrame R.params.side n') 1 (Y' + siteOfInt h), i) := by
  have hodd := hfit.L_odd
  have hn : 2 ≤ n := by omega
  have hn' : 2 ≤ n' := by omega
  have h1m : 1 ≤ m := by omega
  obtain ⟨z₀, hz₀, b0, b0'⟩ := hag.bases_match h (offsetInBox_mono h1m hh)
  obtain ⟨z₁, hz₁, b1, b1'⟩ := hag.bases_match (h + Pi.single i 1) (offsetInBox_mono h1m hh')
  have agree (u o : Fin 4 → ℤ) (j : Fin 4) (hu : OffsetInBox (1 + 3) u) (ho : o ∈ centredCube R.params.side) :=
    field_fineSite_eq hodd hn hn' hf hag hk hnear u o j ho fun l => by have := hu l; omega
  have F0 := fieldsAgreeNear_centre hodd hh agree
  have F1 := fieldsAgreeNear_centre hodd hh' agree
  rw [← torusSiteInFrame_add_unitStep, ← torusSiteInFrame_add_unitStep] at F1
  have hb := siteAtOffset_of_toTorusSite b1
  have hb' := siteAtOffset_of_toTorusSite b1'; rw [← torusSiteInFrame_add_unitStep] at hb hb'
  exact (hloc R.params hfit n n' h16 h16' _ _ _ _ F0).2 i s.bases s'.bases z₀ z₁ hz₀ hz₁
    (siteAtOffset_of_toTorusSite b0) (siteAtOffset_of_toTorusSite b0') hb hb' F1
theorem bondFit_eq : bondFit R.params (s.field η) s.coarse s.bases (Y + siteOfInt h, i) =
      bondFit R.params (s'.field η') s'.coarse s'.bases (Y' + siteOfInt h, i) := by
  have hM := contourMean_eq hloc hfit h16 h16' hf hag hk5 hk hnear h i hh hh'
  have h1m : 1 ≤ m := by omega
  have hV : s.coarse (Y + siteOfInt h) i = s'.coarse (Y' + siteOfInt h) i :=
    hag.coarse_agree (h, i) ⟨offsetInBox_mono h1m hh, offsetInBox_mono h1m hh'⟩
  unfold bondFit contourFit
  dsimp only
  rw [hM, TopLevelSites.readAtLevel_torusSiteInFrame period_one,
    TopLevelSites.readAtLevel_torusSiteInFrame period_one, hV]
theorem meanNorm_eq : meanNorm R.params (s.field η) s.bases (Y + siteOfInt h, i) =
      meanNorm R.params (s'.field η') s'.bases (Y' + siteOfInt h, i) := by
  have hM := contourMean_eq hloc hfit h16 h16' hf hag hk5 hk hnear h i hh hh'
  unfold meanNorm; dsimp only; rw [hM]
end Settings
-- Free
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem sum_freeBondsOf_eq {M : Type} [AddCommMonoid M] (hodd : Odd R.params.side) {s : ChartSetting R n}
    {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'} {m : ℕ} (hag : SettingsAgreeNear s s' Y Y' m)
    (g : s.free → M) (g' : s'.free → M) (hg : ∀ o ∈ centredCube R.params.side, ∀ (i : Fin 4)
    (h : nearBond R.params.side Y (0, o, i) ∈ s.free) (h' : nearBond R.params.side Y' (0, o, i) ∈ s'.free),
    g ⟨_, h⟩ = g' ⟨_, h'⟩) : ∑ b ∈ s.freeBondsOf Y, g b = ∑ b ∈ s'.freeBondsOf Y', g' b := by
  classical
  unfold ChartSetting.freeBondsOf
  rw [sum_freeBonds_offsets (R := R) hodd s.free Y, sum_freeBonds_offsets (R := R) hodd s'.free Y']
  refine Finset.sum_congr rfl fun q hq => ?_
  have ho := (Finset.mem_product.mp hq).1
  have hnm : IsNearIndex R.params.side m (0, q.1, q.2) := ⟨offsetInBox_zero m, ho⟩
  exact dite_congr (propext (hag.free_iff _ hnm))
    (fun hfr' => hg q.1 ho q.2 ((hag.free_iff _ hnm).mpr hfr') hfr') (fun _ => rfl)
end BlockCosts
open BlockCosts in
theorem blockCostsAgree_holds (hsh : HoledShares.SharesOfHoledFieldsForget)
    (hloc : BondKernelLocality) : BlockCostsAgree := by
  intro T hT y R hy hR n n' _ _ hn hn' s s' Y Y' m k η η' hs hs' hag hk5 hkm hnear hb hb'
  have hfit : R.params.Admissible := hR ▸ hT.fits y hy
  have hLT : R.params.side = T.side := by rw [hR]; rfl
  have hσT : R.params.threshold = T.threshold := by rw [hR]; rfl
  have hC : ColdChain.ColdChainConstants R.params.coupling T.δ₁ R.params.side T.lam T.ρA T.σA T.cg T.N :=
    hR.symm ▸ hT.chain
  have hσ : R.params.threshold ≤ T.σA := hσT.symm ▸ (by linarith [hT.σ_le, hT.σ_pos])
  have h4096 := hT.n₀_ge; have h16 : 16 ≤ n := by omega
  have h16' : 16 ≤ n' := by omega
  have hodd : Odd R.params.side := hfit.L_odd
  have hL40 : 2 ^ 40 ≤ R.params.side := hLT.symm ▸ hT.L_ge
  have hf := hs.subset_chart; have hside : 2 * m + 2 < n := hag.lt_extent
  have hside' : 2 * m + 2 < n' := hag.lt_extent'
  have hfields : ∀ o ∈ centredCube R.params.side, FieldsAgreeNear (s.field η) (s'.field η')
      (fineSite R.params.side Y 0 o) (fineSite R.params.side Y' 0 o)
      (R.params.side * k - R.params.side) := fun o ho =>
    fieldsAgreeNear_of_settings hodd (by omega) (by omega) hf hag (by omega) hkm hnear ho
  have hLk : R.params.side * 5 ≤ R.params.side * k := Nat.mul_le_mul_left _ hk5
  have hm16 : 2 ^ 16 + 4 ≤ R.params.side * k - R.params.side := by omega
  have fits (N : ℕ) (hN : 2 * m + 2 < N) : 2 * (R.params.side * k - R.params.side) + 2 < N * R.params.side := by
    have h1 : (2 * k + 3) * R.params.side ≤ N * R.params.side := Nat.mul_le_mul_right _ (by omega)
    rw [show (2 * k + 3) * R.params.side = 2 * (R.params.side * k) + 3 * R.params.side by ring] at h1; omega
  have hs1 := fits n hside; have hs2 := fits n' hside'
  have hdv : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  have hdv' : R.params.side ∣ n' * R.params.side := Dvd.intro_left n' rfl
  have hN0 : 0 < T.N 0 := hC.2.2.2.2.2.2.2.1 0
  let Δ (o : Fin 4 → ℤ) := levelShare R.params.coupling R.params.side R.depth
    (Finset.univ \ thickening lumpRange (torusHotSites R.params (s.field η))) (fineSite R.params.side Y 0 o)
    (s.field η) - levelShare R.params.coupling R.params.side R.depth (Finset.univ \ thickening lumpRange
    (torusHotSites R.params (s'.field η'))) (fineSite R.params.side Y' 0 o) (s'.field η')
  have hshare (o) (ho : o ∈ centredCube R.params.side) : |Δ o| ≤ R.params.threshold ^ 2 * T.N 0 *
        Real.exp (-T.δ₁ * ((R.params.side * k - R.params.side - 2 ^ 16 : ℕ) : ℝ)) := by
    unfold Δ; have hF := hfields o ho
    have hbk := sameBlockPosition_fineSite R.params Y Y' 0 o
    cases R.depth with
    | zero =>
      rw [HoledShares.levelZeroShareIsLocal hfit hdv hdv' hm16 hs1 hs2 hF hbk, sub_self, abs_zero]; positivity
    | succ t =>
      exact (hsh T.δ₁ T.lam T.ρA T.σA T.cg T.N R.params hC hfit hσ t (n * R.params.side) (n' * R.params.side)
        (s.field η) (s'.field η') _ _ _ hdv (by omega) hs1 hs2 hF).1 hdv' (Or.inl hbk)
  have hplus (i : Fin 4) : OffsetInBox 1 ((0 : Fin 4 → ℤ) + Pi.single i 1) := by
    rw [zero_add]; exact offsetInBox_single i
  have hminus (i : Fin 4) : OffsetInBox 1 (-Pi.single i (1 : ℤ) + Pi.single i 1) := by
    rw [neg_add_cancel]; exact offsetInBox_zero 1
  have hfits (i : Fin 4) : bondFit R.params (s.field η) s.coarse s.bases (Y, i) =
      bondFit R.params (s'.field η') s'.coarse s'.bases (Y', i) := by
    simpa only [siteOfInt_zero_offset, add_zero] using
      bondFit_eq hloc hfit h16 h16' hf hag hk5 hkm hnear 0 i (offsetInBox_zero 1) (hplus i)
  have hfitm : ∀ i : Fin 4, bondFit R.params (s.field η) s.coarse s.bases (Y - TorusFields.unitStep n i, i) =
      bondFit R.params (s'.field η') s'.coarse s'.bases (Y' - TorusFields.unitStep n' i, i) := fun i => by
    have := bondFit_eq hloc hfit h16 h16' hf hag hk5 hkm hnear (-Pi.single i 1) i
      (fun l => by simpa using offsetInBox_single i l) (hminus i)
    simpa only [siteOfInt_neg_offset, ← BlockOffsets.unitStep_eq_siteOfInt, ← sub_eq_add_neg] using this
  have hsizes (i : Fin 4) : meanNorm R.params (s.field η) s.bases (Y, i) =
      meanNorm R.params (s'.field η') s'.bases (Y', i) := by
    simpa only [siteOfInt_zero_offset, add_zero] using
      meanNorm_eq hloc hfit h16 h16' hf hag hk5 hkm hnear 0 i (offsetInBox_zero 1) (hplus i)
  rw [← hLT, ← hσT]; refine ⟨?_, ?_, ?_⟩
  · have e : s.blockCostAt Y η - s'.blockCostAt Y' η' = ∑ o ∈ centredCube R.params.side, Δ o := by
      unfold ChartSetting.blockCostAt blockCost Δ
      rw [sum_sitesInBlocks hodd, sum_sitesInBlocks hodd, Finset.sum_sub_distrib]
      simp only [hfits, hfitm]; ring
    rw [e]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hshare).trans_eq ?_)
    rw [card_centredCube hodd, nsmul_eq_mul]; push_cast; ring
  · simp only [ChartSetting.logJacobianAt, ChartSetting.logJacobian, hsizes]
    congr 1; simp only [← Finset.sum_filter]
    refine sum_freeBondsOf_eq hodd hag _ _ fun o ho i h h' => ?_
    have hnm : IsNearIndex R.params.side m (0, o, i) := ⟨offsetInBox_zero m, ho⟩
    have hnk : IsNearIndex R.params.side k (0, o, i) := ⟨offsetInBox_zero k, ho⟩
    show Real.log (haarLogDensity (toCoords (s.frame (nearBond R.params.side Y (0, o, i))) + η ⟨_, h⟩)) =
      Real.log (haarLogDensity (toCoords (s'.frame (nearBond R.params.side Y' (0, o, i))) + η' ⟨_, h'⟩))
    rw [hag.frame_eq _ hnm h, hnear.eq_of_free hnk h h']
  · rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact sum_freeBondsOf_eq hodd hag _ _ fun _ _ _ _ _ => rfl
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.StepSettings
open BlockAverages LumpContours TorusFields TorusLumps RenormalizationStepParameters BlockOffsets
def blockInteractionLocalityBound : Prop :=
  AtSmallStepRate fun T =>
    ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n n' : ℕ) [NeZero n] [NeZero n'],
      T.n₀ ≤ n → T.n₀ ≤ n' → ∀ (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n)
        (Y' : TorusSite n') (m k : ℕ) (η : FreeCoords s.free) (η' : FreeCoords s'.free),
        s.IsAdmissible → s'.IsAdmissible →
        SettingsAgreeNear s s' Y Y' m → 5 ≤ k → k ≤ m → (R.range : ℝ) / (2 ^ 8 * T.side) ≤ k →
        CoordsAgreeNear s s' Y Y' k η η' → s.InBalls η → s'.InBalls η' →
        |(s.blockInteraction Y η - s.blockGaussian T.lam Y η) -
            (s'.blockInteraction Y' η' - s'.blockGaussian T.lam Y' η')| ≤ C * Real.exp (-(4 * T.rt * k)) ∧
          |s.blockInteraction Y η - s.blockGaussian T.lam Y η| ≤ C * R.coupling
end YangMills.Construction.StepSettings

namespace YangMills.Construction.ClusterExpansionOfAStep
open StepSettings RenormalizationStepParameters TorusFields
variable {R : StepSetup} {n : ℕ}
noncomputable def bondDifferential {free : Finset (TorusBond n)} (u : FreeCoords free → ℝ)
    (η : FreeCoords free) (b : free) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (fderiv ℝ u η).comp (ContinuousLinearMap.single ℝ (fun _ : free => EuclideanSpace ℝ (Fin 3)) b)
def SettingGradientsClose : Prop :=
  AtSmallRateAndLargeCoupling fun T R =>
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], T.n₀ ≤ n → T.n₀ ≤ n' → ∀ (s : ChartSetting R n)
      (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n') (m k : ℕ) (η : FreeCoords s.free)
      (η' : FreeCoords s'.free),
      s.IsAdmissible → s'.IsAdmissible → SettingsAgreeNear s s' Y Y' m → k ≤ m → (R.range : ℝ) / (2 ^ 8 * T.side) ≤ k →
      BlockOffsets.CoordsAgreeNear s s' Y Y' k η η' → s.InBalls η → s'.InBalls η' →
      ∀ (q : NearBondIndex) (h : nearBond R.params.side Y q ∈ s.free) (h' : nearBond R.params.side Y' q ∈ s'.free)
        (X : EuclideanSpace ℝ (Fin 3)), IsNearIndex R.params.side (k / 2) q → ‖X‖ = 1 →
        R.coupling * |bondDifferential s.costSum η ⟨_, h⟩ X - bondDifferential s'.costSum η' ⟨_, h'⟩ X| ≤
            Real.exp (-(4 * T.rt * k)) ∧
        ((R.range : ℝ) / (4 * T.side) ≤ k → ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 →
          |bondDifferential (s.partPotential ν) η ⟨_, h⟩ X - bondDifferential (s'.partPotential ν) η' ⟨_, h'⟩ X| ≤
            Real.exp (-(4 * T.rt * k)))
end YangMills.Construction.ClusterExpansionOfAStep
