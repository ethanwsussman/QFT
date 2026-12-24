import YangMills.Expansion.Contours.OneCouplingAtGivenParametersProof
import YangMills.Response.Contours.TopFamiliesOnToriProof
import YangMills.Expansion.Coupling.TotalAtTheLeastFieldProof
import YangMills.Expansion.Bounds.TiltOfTheImageProof
namespace YangMills.Construction.ShareFamilies.AlongParameters
open TopLevelSites
variable {L t n : ℕ}
private alias period_eq := _root_.YangMills.Construction.TopFamilyEvaluations.period_torusFrame_top
open TopFamilyEvaluations (frameBonds readAtLevel_perturb mixedDeriv_readAtLevel)
private theorem levelShareFamily_eq (a : ℝ) (L t n : ℕ) [NeZero n] (z : TorusFields.TorusSite n) :
    ShareFamilies.levelShareFamily a L (t + 1) n z =
      fun V => BlockAverages.minimalCellShare a (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n))
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z)
        (TorusFields.readAtLevel (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top V) := by
  rw [← cellsOfSites_univ (F := TorusFields.torusFrame L t n) (n := n) (fun _ => rfl)]; funext V
  rw [ShareFamilies.levelShareFamily, dif_neg (NeZero.ne n)]; rfl
private theorem actSite_torusSiteInFrame [NeZero n] (g : TorusFields.TorusIsometry) (y : TorusFields.TorusSite n) :
    BlockAverages.CubicSymmetry.actSite ⟨g.axisPerm, g.axisSign, g.offset⟩ (TorusFields.torusFrame L t n).top
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top y) =
      StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top (g.mapSite y) := by
  apply toTorusSite_injective period_eq
  refine (SharedProofs.toTorusSite_actSite (L := L) (t := t) g
    (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top y)).trans ?_
  rw [toTorusSite_torusSiteInFrame period_eq, toTorusSite_torusSiteInFrame period_eq]
private theorem centered_levelShareFamily (h4 : BlockAverages.flatTopVanishingStatement) (a : ℝ) (ha : 0 ≤ a)
    (hL : Odd L) [NeZero n] (y : TorusFields.TorusSite n) :
    TorusLumps.centered (ShareFamilies.levelShareFamily a L (t + 1)) n y =
      ShareFamilies.levelShareFamily a L (t + 1) n y := funext fun V => by
  have e : TorusFields.readAtLevel (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top
      (TorusFields.trivialField n) =
        BlockAverages.flatField (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top := rfl
  have h0 := (h4 (TorusFields.torusFrame L t n) a (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n))
    ha hL).2.2
    (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top y)
  simp only [TorusLumps.centered, levelShareFamily_eq a L t n y, e, h0, sub_zero]
private theorem le_maxOfFirstFour (N : ℕ → ℝ) (k : ℕ) (hk : k ≤ 3) : N k ≤ TorusLumps.maxOfFirstFour N := by
  interval_cases k <;> simp [TorusLumps.maxOfFirstFour, le_max_iff]
private theorem curvatureAlong_quaternionI :
    TorusLumps.curvatureAlong TorusLumps.quaternionI (PlaneFields.planeForm 0 1) = TorusLumps.unitPlaneCurvature := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [TorusLumps.curvatureAlong, PlaneFields.planeForm, TorusLumps.unitPlaneCurvature, TorusLumps.planeCurvature]
attribute [local irreducible] TorusLumps.StepParameters.weight TorusLumps.expansionWeight in
private theorem exp_le_weightGrowthSup_div (h2 : TorusLumps.PotentialSumsFinite) (ℓ : TorusLumps.StepParameters)
    (hF : ℓ.Admissible) {δ : ℝ} (hr : ℓ.rt / 2 ^ 9 ≤ δ / 2) (D m : ℕ) (hm : m ≤ 2 * D) :
    Real.exp (-δ * D) ≤ TorusLumps.weightGrowthSup ℓ.rt ℓ.n₁ / ℓ.weight m := by
  obtain ⟨-, -, -, hle, -, -, -⟩ := h2 ℓ.rt ℓ.n₁ hF.rt_pos hF.n₁_pos
  rw [le_div_iff₀ (WilsonExpansion.weight_pos _ m)]; refine le_trans ?_ (hle m)
  have hw : ℓ.weight m = TorusLumps.expansionWeight ℓ.rt ℓ.n₁ m := by
    unfold TorusLumps.StepParameters.weight TorusLumps.expansionWeight; rfl
  rw [← hw, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (WilsonExpansion.weight_pos ℓ m).le
  rw [Real.exp_le_exp]
  have hrt := hF.rt_pos; have hm' : (m : ℝ) ≤ 2 * D := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have e2 : 2 * (ℓ.rt / 2 ^ 10) * (m : ℝ) = ℓ.rt / 2 ^ 9 * m := by ring
  exact e2.symm ▸ (by nlinarith [mul_le_mul_of_nonneg_right hr hm0])
open ColdStepAtMirrorFrames TorusFields in
theorem _root_.YangMills.Construction.ShareFamilies.CurvatureFamilyProof.levelSharesFormCurvatureFamily_proof
    (h2 : TorusLumps.PotentialSumsFinite)
    (h3 : StepCosts.SharesSumToAction) (h4 : BlockAverages.flatTopVanishingStatement) :
    LevelSharesFormCurvatureFamily := fun T hD y hy t => by
  let ℓ := T.stepParameters y
  let a := T.coupling; let L := T.side
  let N := T.N; let δ := T.δ₁
  have hfits := hD.fits y hy
  obtain ⟨-, -, -, -, -, hσA, -, hN, hch⟩ := hD.chain
  have hσ : 0 < ℓ.threshold := hfits.σ_pos
  have hσ1 : ℓ.threshold ≤ 1 := hD.σ_one
  have hσle : T.threshold ≤ T.σA := by linarith [hD.σ_pos, hD.σ_le]
  have ha0 : 0 ≤ a := by change 0 ≤ T.coupling; linarith [hD.a_ge]
  have hodd : Odd L := hD.L_odd
  have hn₀ : 64 ≤ ℓ.n₀ := le_trans (by norm_num) hfits.n₀_ge
  have hr : T.rt / 2 ^ 9 ≤ T.δ₁ / 2 := by linarith only [hD.rt_pos, hD.rt_le, hD.δc_le]
  have hamb (n : ℕ) (hn : ℓ.n₀ ≤ n) : BlockAverages.IsAdmissibleAmbient (torusFrame L t n) :=
    Or.inr fun _ => hn₀.trans hn
  have hreg (n : ℕ) [NeZero n] : BlockAverages.IsOrthantRegular (finiteCells (torusFrame L t n)) 1024 :=
    isOrthantRegular_finiteCells (fun _ => Nat.pos_of_ne_zero (NeZero.ne n)) _
  have main := fun (n : ℕ) [NeZero n] (hn : ℓ.n₀ ≤ n) (W : TorusField n) (hW : TorusFields.IsCold ℓ.threshold W) =>
    hch (torusFrame L t n) 1024 (finiteCells (torusFrame L t n)) rfl (hamb n hn) le_rfl
    (hreg n) ℓ.threshold (readAtLevel (torusFrame L t n) (torusFrame L t n).top W) hσ hσle
    (TopLevelSites.isCold_readAtLevel (fun _ => rfl) hW)
  change TorusLumps.IsCurvatureFamily ℓ (TorusLumps.weightGrowthSup ℓ.rt ℓ.n₁ * TorusLumps.maxOfFirstFour N)
    (ShareFamilies.levelShareFamily a L (t + 1)) ∧ TorusLumps.SumInvariantUnderIsometries ℓ
    (ShareFamilies.levelShareFamily a L (t + 1)) ∧ ∀ n [NeZero n], ℓ.n₀ ≤ n →
    ∀ V : TorusFields.TorusField n, TorusFields.IsCold ℓ.threshold V → ∑ z, TorusLumps.centered
    (ShareFamilies.levelShareFamily a L (t + 1)) n z V = TorusFields.actionAtLevel a L (t + 1) Finset.univ V
  have hNa : 0 ≤ TorusLumps.maxOfFirstFour N := (hN 0).le.trans (le_maxOfFirstFour N 0 (by norm_num))
  have hall : ∀ (n : ℕ) [NeZero n] (z : (TorusFields.torusFrame L t n).Cell), z ∈ ColdStepAtMirrorFrames.finiteCells
    (TorusFields.torusFrame L t n) := fun n _ z => mem_finiteCells (fun i => Nat.pos_of_ne_zero (NeZero.ne n)) z
  have hcar : ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusFields.TorusIsometry) (W W' : TorusFields.TorusField n),
    TorusFields.IsCold ℓ.threshold W → g.Transports W W' → ∀ z, ShareFamilies.levelShareFamily a L
    (t + 1) n (g.mapSite z) W' = ShareFamilies.levelShareFamily a L (t + 1) n z W := by
    intro n _ hn g W W' hW hC z; obtain ⟨-, -, -, -, hIso, -⟩ := (main n hn W hW).2.2.1
    have := hIso ⟨g.axisPerm, g.axisSign, g.offset⟩ (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n))
      (TorusFields.readAtLevel (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top W')
      ⟨g.axisSign_unit, fun _ _ => rfl⟩ (fun _ => ⟨fun _ => hall n _, fun _ => hall n _⟩)
      (RunningCouplingSlope.MinimizerTotal.ambient_transports (L := L) (t := t) g hC)
      (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z)
    rw [actSite_torusSiteInFrame] at this; rwa [levelShareFamily_eq a L t n, levelShareFamily_eq a L t n]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n _ hn z W hW k c X; obtain ⟨-, -, hcl, -⟩ := main n hn W hW
    have hA := hcl.2.1 (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n)
      (TorusFields.torusFrame L t n).top z) k (frameBonds L t c) X
    rw [levelShareFamily_eq a L t n z]; simpa only [readAtLevel_perturb] using! hA.contDiffAt
  · intro n _ hn z g W hW; obtain ⟨-, -, -, hGa, -⟩ := (main n hn W hW).2.2.1
    rw [levelShareFamily_eq a L t n]
    beta_reduce
    rw [SettingFits.readAtLevel_gaugeTransform period_eq]; exact hGa _ _
  · intro n _ hn z u W hW; have tr := TranslationKernel.translation_transports (fun i => (u i).cast) W
    rw [BlockOffsets.siteOfInt_cast_self] at tr
    have hs : (TranslationKernel.translation fun i => (u i).cast).mapSite (z + u) = z :=
      funext fun i => by simp [TorusIsometry.mapSite, TranslationKernel.translation]
    simpa only [hs] using hcar n hn _ W _ hW tr (z + u)
  · intro n _ hn z W hW k c X hk1 hk3 hX; obtain ⟨-, -, -, -, -, -, hDec, -⟩ := (main n hn W hW).2.2.1
    have hb := hDec (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z)
      k (frameBonds L t c) X hk1 hX
    rw [levelShareFamily_eq a L t n z, mixedDeriv_readAtLevel (fun V => BlockAverages.minimalCellShare a
        (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n))
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z) V)]
    have hD' : BlockAverages.bondListDistance
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z)
        (frameBonds L t c) = Finset.univ.sup fun l => TorusFields.supDist z (c l).1 := by
      exact Finset.sup_congr rfl fun l _ =>
        TopFamilyEvaluations.siteSupDist_torusSiteInFrame (L := L) (t := t) z (c l).1
    rw [hD'] at hb
    set D := Finset.univ.sup fun l => TorusFields.supDist z (c l).1 with hDdef
    have hlz (l) : TorusFields.supDist z (c l).1 ≤ D :=
      Finset.le_sup (f := fun l => TorusFields.supDist z (c l).1) (Finset.mem_univ l)
    have hms := TorusFields.supportDiam_le_two_mul z c hlz
    have he := exp_le_weightGrowthSup_div h2 ℓ hfits hr D (TorusFields.supportDiam z c) hms
    refine hb.trans ?_
    calc N k * Real.exp (-δ * D) ≤ TorusLumps.maxOfFirstFour N *
            (TorusLumps.weightGrowthSup ℓ.rt ℓ.n₁ / ℓ.weight (TorusFields.supportDiam z c)) :=
          mul_le_mul (le_maxOfFirstFour N k hk3) he (Real.exp_pos _).le hNa
      _ = _ := by ring
  · intro n n' _ _ hn hn' z z' W W' r h1 h1' hW hW' hA k b X hk hb hX
    rw [centered_levelShareFamily h4 a ha0 hodd z, centered_levelShareFamily h4 a ha0 hodd z',
      levelShareFamily_eq a L t n z, levelShareFamily_eq a L t n' z',
      mixedDeriv_readAtLevel (fun V => BlockAverages.minimalCellShare a
        (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n))
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n) (TorusFields.torusFrame L t n).top z) V),
      mixedDeriv_readAtLevel (fun V => BlockAverages.minimalCellShare a
        (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L t n'))
        (StepCosts.torusSiteInFrame (TorusFields.torusFrame L t n') (TorusFields.torusFrame L t n').top z') V)]
    have hag := TorusShares.regionsAgreeNear_to_agreeOnBall (L := L) (t := t) (X := Finset.univ)
      (X' := Finset.univ) h1 h1' (fun _ _ => by simp) hA
    rw [cellsOfSites_univ (F := torusFrame L t n) (n := n) (fun _ => rfl),
      cellsOfSites_univ (F := torusFrame L t n') (n := n') (fun _ => rfl)] at hag
    obtain ⟨-, -, -, -, hloc⟩ := main n hn W hW
    have hl := (hloc (torusFrame L t n') (finiteCells (torusFrame L t n'))
      (readAtLevel (torusFrame L t n') (torusFrame L t n').top W') _ _ r rfl rfl (hamb n' hn')
      (hreg n') (TopLevelSites.isCold_readAtLevel (fun _ => rfl) hW') hag).1 k b X hb hX
    rw [TopFamilyEvaluations.frameBonds_bondFrom, TopFamilyEvaluations.frameBonds_bondFrom]; refine hl.trans ?_
    have he := exp_le_weightGrowthSup_div h2 ℓ hfits hr r r (by omega)
    have hNk : N k ≤ TorusLumps.maxOfFirstFour N := le_maxOfFirstFour N k (by omega)
    have hf : BlockAverages.derivativeScale ℓ.threshold k ≤ 1 := by
      unfold BlockAverages.derivativeScale; split_ifs
      · exact pow_le_one₀ hσ.le hσ1
      · exact hσ1
      · exact le_rfl
    calc BlockAverages.derivativeScale ℓ.threshold k * N k * Real.exp (-δ * r)
        ≤ TorusLumps.maxOfFirstFour N * (TorusLumps.weightGrowthSup ℓ.rt ℓ.n₁ / ℓ.weight r) :=
          mul_le_mul ((mul_le_of_le_one_left (hN k).le hf).trans hNk) he (Real.exp_pos _).le hNa
      _ = _ := by ring
  · intro n _ hn g W W' hW hW' hC; simp only [centered_levelShareFamily h4 a ha0 hodd]
    have hbij : Function.Bijective (g.mapSite (n := n)) :=
      Finite.injective_iff_bijective.mp (TorusFields.mapSite_injective g)
    rw [← (Equiv.ofBijective _ hbij).sum_comp (fun z => ShareFamilies.levelShareFamily a L (t + 1) n z W')]
    exact Finset.sum_congr rfl fun z _ => hcar n hn g W W' hW hC z
  · intro n _ hn V hV; simp only [centered_levelShareFamily h4 a ha0 hodd]
    simp only [ShareFamilies.levelShareFamily, dif_neg (NeZero.ne n)]
    exact h3 a L t n Finset.univ V ha0 hodd.pos (by omega)
theorem unitCurvatureForm_of_planeAction (h5 : TorusLumps.InvariantFamilyCurvatureForm)
    (h6 : TorusLumps.SecondOrderAtAbelianFields) {ℓ : TorusLumps.StepParameters} (hfits : ℓ.Admissible)
    {D : TorusLumps.LocalDensity} {C a σ γ₀ : ℝ} {L k n₀ : ℕ}
    (hfam : TorusLumps.IsCurvatureFamily ℓ C D) (hcar : TorusLumps.SumInvariantUnderIsometries ℓ D)
    (hσ : 0 < σ) (hL : 1 ≤ L) (hγ₀ : 0 < γ₀)
    (hsum : ∀ n [NeZero n], n₀ ≤ n → ∀ V : TorusFields.TorusField n, TorusFields.IsCold σ V →
      ∑ z, TorusLumps.centered D n z V = TorusFields.actionAtLevel a L k Finset.univ V)
    (hplane : ∀ (n : ℕ) [NeZero n], 64 ≤ n → 2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2 ≤ γ₀ → ∃ V : TorusFields.TorusField n,
        TorusLumps.IsAbelianWithCurvature TorusLumps.quaternionI (PlaneFields.planeForm 0 1)
          (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) V ∧
        TorusFields.actionAtLevel a L k Finset.univ V = ((n : ℝ) * (L : ℝ) ^ k) ^ 4 *
          (1 - Real.cos (2 * Real.pi * (1 : ℕ) / ((n : ℝ) * (L : ℝ) ^ k) ^ 2))) :
    TorusLumps.HasCurvatureForm D 1 := by
  obtain ⟨hT, b, hb⟩ := h5 ℓ hfits _ _ hfam hcar
  have hLim : TorusLumps.HasLimitSecondDeriv D := fun c c' X X' => ⟨_, hT c c' X X'⟩
  obtain ⟨-, -, -, -, hE⟩ := h6 ℓ hfits _ _ hfam
  obtain ⟨v, hv, hvε⟩ := hE (PlaneFields.planeForm 0 1) TorusLumps.quaternionI
    (PlaneFields.planeForm_antisymm 0 1 (by decide)) _root_.YangMills.Construction.FamilyNorms.norm_quaternionI
  rw [curvatureAlong_quaternionI] at hv
  have hb1 := hb TorusLumps.unitPlaneCurvature TorusLumps.unitPlaneCurvature FamilyNorms.unitPlaneCurvature_antisymm
    FamilyNorms.unitPlaneCurvature_antisymm
  rw [FamilyNorms.curvaturePairing_unitPlane, mul_one] at hb1; have hvb : v = b := hv.unique hb1
  have hv1 : v = 1 := Decidable.byContradiction fun hne => by
    have hpos : 0 < |1 - v| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    set ε := |1 - v| / 4 with hεdef; have hε0 : 0 < ε := by positivity
    obtain ⟨n₁, hn₁⟩ := hvε ε hε0; obtain ⟨N, hN, ht⟩ := CouplingUniqueness.planeActionTest hσ hγ₀ hε0
    let n := max N (max n₀ n₁); haveI : NeZero n := ⟨by dsimp [n]; omega⟩
    obtain ⟨V, hV, hcold, hact⟩ := ht n (le_max_left _ _) (a := a) (k := k) hL
      (hplane n (hN.trans (le_max_left _ _)))
    rw [← hsum n (by dsimp [n]; omega) V hcold] at hact
    have hbnd := CouplingUniqueness.planeSumError (n := n) (g := D) (U := V) (ε := ε) (v := v)
      (hn₁ n (by dsimp [n]; omega) V hV)
    have hd : 2 * Real.pi ^ 2 * |1 - v| ≤ 4 * Real.pi ^ 2 * ε + Real.pi ^ 2 * ε := by
      rw [← abs_of_pos (show 0 < 2 * Real.pi ^ 2 by positivity), ← abs_mul,
        show 2 * Real.pi ^ 2 * (1 - v) = (∑ z, TorusLumps.centered D n z V - 2 * Real.pi ^ 2 * v) -
            (∑ z, TorusLumps.centered D n z V - 2 * Real.pi ^ 2) by ring]
      exact (abs_sub _ _).trans (add_le_add hbnd hact)
    rw [hεdef] at hd; nlinarith [mul_pos (sq_pos_of_pos Real.pi_pos) hpos]
  rw [hv1] at hvb
  refine ⟨hLim, fun A A' hA hA' => ?_⟩; simpa only [hvb] using! hb A A' hA hA'
end YangMills.Construction.ShareFamilies.AlongParameters
