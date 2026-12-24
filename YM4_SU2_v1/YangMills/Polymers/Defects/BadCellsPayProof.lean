import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Defects.TopHotPlaquettesPayProof
open scoped Quaternion Classical
namespace YangMills.Construction.LumpContours
open YangMills.Construction.BlockAverages YangMills.Construction.GaugeFixing
variable {F : BlockFrame}
theorem minimalLog_one : minimalLog (1 : UnitQuaternion) = 0 := by
  have := minimalLog_expUnit (0 : imaginaryQuaternions) (by simpa using Real.pi_pos)
  rwa [expUnit_at_zero] at this
theorem lexBondCoordinate_eq_zero_of_isAxialTreeBond (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide)
    (V : F.GaugeField F.top) (W : F.GaugeField F.depth)
    (b : F.Site F.depth × Fin 4) (hb : IsAxialTreeBond b) : lexBondCoordinate V W b = 0 := by
  unfold lexBondCoordinate bondCoordinate
  rw [if_neg hb.1, gaugeTransform_axialGauge_of_isAxialTreeBond hs hL W b.1 b.2 hb, minimalLog_one]
theorem lexBondCoordinate_eq_minimizing (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (a ρ N0 s : ℝ) (hρ : ρ ≤ 1)
    (S : Finset F.Cell) (V : F.GaugeField F.top) (Wl : F.GaugeField F.depth) (hone : HasColdMinimizer a ρ N0 s S V)
    (hmin : ∀ W'', blockEnergy a S F.depth Wl V ≤ blockEnergy a S F.depth W'' V) (b : F.Site F.depth × Fin 4)
    (hb : b ∈ chordBonds S) : lexBondCoordinate V Wl b = minimizingBondCoordinate a ρ S b V := by
  have hpi : ρ < Real.pi := by linarith [Real.pi_gt_three]
  have hu := (TopLevelSites.minimizingCoordinates_unique hL hs hpi hone).2
  obtain ⟨w, hLC, -, huniq⟩ := hone
  have hwle b hb := (hLC.2.1 b hb).trans (min_le_left _ _)
  have hw := hu w ⟨hLC.1, hwle, hLC.2.2⟩
  obtain ⟨γ, hγ, hsame⟩ := huniq Wl hmin
  unfold minimizingBondCoordinate; rw [← hw]
  exact bondCoordinate_of_agreeOnBonds hs hL S V w γ Wl hγ hsame b hb ((hwle b hb).trans_lt hpi)
theorem minimizerQuadraticGap (hCC : ColdStepAtMirrorFrames.ColdChainAtSmallCoordinates)
    (hCost : WholeCellCostEqualsMinimalAction) : ∀ a : ℝ, 1 ≤ a → ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
      ∃ lam r₀ N : ℝ, 0 < lam ∧ 0 < r₀ ∧ 0 < N ∧
      ∀ (F : BlockFrame) (S T : Finset F.Cell), F.blockSide = L → HoleBounds.IsCubicTorus F 64 →
        IsOrthantRegular S 1024 → IsOrthantRegular T 1024 →
        ∀ (r : ℝ) (V : F.GaugeField F.top) (W Wl : F.GaugeField F.depth), 0 < r → r ≤ r₀ →
          IsCold S F.top r V → IsCold T F.top r V → LiesNearTop r S V W → IsMinimizingField a T V Wl →
          ∃ v : F.Site F.depth × Fin 4 → imaginaryQuaternions,
            (lam / 2) * ∑ b ∈ chordBonds S, ‖(lexBondCoordinate V W b : ℍ[ℝ]) - v b‖ ^ 2 ≤
              plainBlockEnergy a S W V - cutEffectiveAction a F.top S V ∧
            ∀ (y : F.Cell) (k : ℕ), 1 ≤ k → (T = S ∨ 2 * k + 2 < F.extent 0) →
              (∀ h, WithinRadius k h → (y + siteOfCoords F.top h ∈ T ↔ y + siteOfCoords F.top h ∈ S)) →
              ∀ b ∈ chordBonds T, enclosingCell b.1 = y →
                cellSupDist y (enclosingCell (b.1 + unitStep F.depth b.2)) ≤ 1 →
                ‖(lexBondCoordinate V Wl b : ℍ[ℝ]) - v b‖ ≤ N * r * Real.exp (-δ * k) := fun a ha => by
  have ha0 : 0 < a := by linarith
  obtain ⟨δ, hδ, L₀, hCC⟩ := hCC a ha0; refine ⟨δ, hδ, L₀, fun L hodd hL => ?_⟩
  obtain ⟨lam, ρ, σ, _, N, hfloor, -, -, hlam, hρ, hρ1, hσ, -, hN, h⟩ := hCC L hodd hL (fun _ => NearTopCoordinates.factor L)
  set M := N 0 with hM; have hMpos : 0 < M := hN 0
  have hKM : NearTopCoordinates.factor L ≤ M := hfloor 0
  refine ⟨lam, min (ρ / M) (σ / (2 * (1 + 4 * M))), M, hlam, by positivity, hMpos, ?_⟩
  intro F S T hFL hcub hreg hregT r V W Wl hr hr0 hV hVT hnear hleast; subst hFL
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hcub.1 i]; have := hcub.2; omega
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hA : IsAdmissibleAmbient F := Or.inr fun i => by rw [hcub.1 i]; exact hcub.2
  obtain ⟨heρ, hrad⟩ := le_min_iff.mp hr0; rw [le_div_iff₀ hMpos, mul_comm] at heρ
  rw [le_div_iff₀ (by positivity)] at hrad
  have hcold' : r + 4 * (M * r) < σ := by nlinarith
  have hrσ : r ≤ σ := by nlinarith
  obtain ⟨hone, hFl, -⟩ := h F 1024 S rfl hA le_rfl hreg r V hr hrσ hV
  have hpi : ρ < Real.pi := by linarith [Real.pi_gt_three]
  have hLC := (TopLevelSites.minimizingCoordinates_cold hodd hpi le_rfl hone).1
  let wst := minimizingCoordinates a S V ρ
  obtain ⟨w, hwoff, hwon, hag⟩ := NearTopCoordinates.coord_aux hA hodd V W S r hr.le hnear
  set dw : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i - wst x i with hdw
  set e := M * r with he
  have hwle (b : F.Site F.depth × Fin 4) : ‖w b.1 b.2‖ ≤ e := by
    by_cases hb : b ∈ chordBonds S
    · exact (hwon b hb).trans (mul_le_mul_of_nonneg_right hKM hr.le)
    · rw [hwoff b hb, norm_zero]; positivity
  have hstle (b : F.Site F.depth × Fin 4) : ‖wst b.1 b.2‖ ≤ e := by
    exact (hLC.norm_coordinate_le (le_min hρ.le (by positivity)) b).trans (min_le_right _ _)
  have hseg (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (b : F.Site F.depth × Fin 4) : ‖wst b.1 b.2 + τ • dw b.1 b.2‖ ≤ e := by
    simpa only [hdw, Metric.mem_closedBall, dist_zero_right] using
      (convex_closedBall (0 : imaginaryQuaternions) e).add_smul_sub_mem
        (x := wst b.1 b.2) (y := w b.1 b.2) (t := τ) (by simpa using hstle b) (by simpa using hwle b) ⟨h0, h1⟩
  have hrise : blockEnergy a S F.depth (chartedField wst V) V +
      lam * (∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2) / 2 ≤ blockEnergy a S F.depth W V := by
    rw [← blockEnergy_gaugeTransform gaugeCovarianceStatement_holds hodd.pos a S (axialGauge 1 W)
      (fun z => axialGauge_cellCentre hs' hodd 1 W z) W V, ← blockEnergy_congr hs' hodd a S _ _ V hag]
    refine ColdStepAtMirrorFrames.chartCriticalPointIsMinimal F a lam ρ σ S V wst w hlam hFl hLC.1 hwoff ?_ ?_
    · refine @fun τ h0 h1 => ⟨fun b _ => (hseg τ h0 h1 b).trans heρ, ?_⟩
      exact @fun p hp => (plaquetteDefect_chartedField_le hs hodd S V r e hr.le hV
        (fun x i => wst x i + τ • dw x i) (by positivity) (fun b _ => hseg τ h0 h1 b) p hp).trans_lt hcold'
    · refine ⟨fun _ => 0, hasDerivAt_const _ _, Filter.Eventually.of_forall fun t => ?_⟩
      simp only [ColdStepAtMirrorFrames.chartEnergyOnSegment, zero_smul, add_zero, sub_zero]; exact hLC.2.2 _
  have hcost := hCost F a S hodd ha0.le
  have hle : cutEffectiveAction a F.top S V ≤ blockEnergy a S F.depth (chartedField wst V) V := by
    have heq := hcost.2.1 F.top le_rfl V; rw [hcost.1 F.top le_rfl, BlockAverages.sitesOfCells_at_top] at heq
    rw [heq]; exact (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hLC.2.2 (fun _ hw => ⟨_, hw⟩)).le
  refine ⟨fun b => minimizingBondCoordinate a ρ S b V, ?_, ?_⟩
  · have hsum : ∑ b ∈ chordBonds S, ‖(lexBondCoordinate V W b : ℍ[ℝ]) - minimizingBondCoordinate a ρ S b V‖ ^ 2 =
        ∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2 := Finset.sum_congr rfl fun b hb => by
      have hw : lexBondCoordinate V W b = w b.1 b.2 := by
        obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hb
        unfold lexBondCoordinate bondCoordinate; rw [← hag b hi, chartedField]
        have hlog := minimalLog_expUnit (w b.1 b.2) ((hwle b).trans_lt (heρ.trans_lt hpi))
        by_cases hc : IsCrossingBond b
        · rwa [if_pos hc, if_pos hc, mul_inv_cancel_right]
        rwa [if_neg hc, if_neg hc, if_neg ht]
      rw [hw]; rfl
    rw [hsum, hcost.2.2 W V]; linarith only [hle, hrise]
  obtain ⟨honeT, -, -, -, compare⟩ := h F 1024 T rfl hA le_rfl hregT r V hr hrσ hVT
  have hmin (W') : blockEnergy a T F.depth Wl V ≤ blockEnergy a T F.depth W' V := by
    rw [← (hCost F a T hodd ha0.le).2.2, ← (hCost F a T hodd ha0.le).2.2]; exact hleast W'
  rintro y k hk hside hagree ⟨x, i⟩ hb rfl hend
  rw [lexBondCoordinate_eq_minimizing hs hodd a ρ M r hρ1 T V Wl honeT hmin _ hb]
  rcases hside with rfl | hside
  · rw [sub_self, norm_zero]; positivity
  let z := enclosingCell x
  have hag : AgreeOnBall T V S V z z k := by
    have hlarge (j) : 2 * k + 2 < F.extent j := by rw [hcub.1 j]; exact hside
    exact ⟨fun j => Or.inr (hlarge j), fun j => Or.inr (hlarge j), hagree, fun _ _ => rfl⟩
  obtain ⟨ho, hx⟩ := cellOffset_mem_and_eq hs' hodd x
  have hbond : fineBondAt z 0 (cellOffset x) i = (x, i) := by
    simp only [fineBondAt, BlockAverages.siteOfCoords_zero, add_zero, z, hx]
  have hloc := (compare F S V z z k rfl rfl hA hreg hV hag).2
    0 (cellOffset x) i ho (by rw [hbond]; exact hb) (by simp [WithinRadius])
      (by rw [hbond]; exact hend.trans hk)
  rw [hbond] at hloc; simpa only [z, BlockLines.cellSupDist_self, Nat.cast_zero, sub_zero] using hloc.1
end YangMills.Construction.LumpContours

namespace YangMills.Construction.HoleSavings.BadCellCount
open BlockAverages hiding cellBall siteOfCoords_zero siteOfCoords_add
open GaugeFixing LumpContours HoleBounds
variable {F : BlockFrame}
theorem liesNearTop_of_filling {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} {F : BlockFrame}
    (D : HoleData F g a s θ J₀) (C ε CJ cK : ℝ) (U2 : F.FieldChain) (S₁ : Finset F.Cell) (r : ℝ) (ha : 1 ≤ a)
    (hodd : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (hcK : 0 < cK)
    (hcurv : ∀ (X : Finset (F.Site F.depth)) (V : F.GaugeField F.depth),
      cK * ∑ p ∈ cutPlaquettes X, min (plaquetteDefect V p ^ 2) ((F.blockSide : ℝ) ^ (-4 : ℤ)) ≤
        cutEffectiveAction a F.depth X V)
    (hsmall : CJ * s ^ 2 < cK * (F.blockSide : ℝ) ^ (-4 : ℤ)) (hfill : D.IsFillingChain C ε CJ U2)
    (trim : D.IsTrimmed C S₁) (hr0 : 0 ≤ r) (hr1 : CJ * s ^ 2 / cK ≤ r ^ 2) (hr2 : CJ * s ^ 2 ≤ r ^ 2) :
    LiesNearTop r S₁ D.topField (U2 F.depth) := by
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have ha0 : 0 ≤ a := by linarith
  -- One local energy estimate controls both the fine plaquettes and the block bonds.
  let X (y : F.Cell) := cellBall y 1 ∩ S₁
  have localEnergy (y : F.Cell) (hy : y ∈ S₁) : cutChainEnergy a F.depth (cutBelow F.depth (X y)) U2 +
        a * ∑ c ∈ cutBonds (X y), blockFit (U2 F.depth) D.topField c ≤ CJ * s ^ 2 := by
    have hsub : X y ⊆ cellBall y 1 ∩ D.coreCells C 5 :=
      Finset.inter_subset_inter (Finset.Subset.refl _) (trim.core (k := 5) (by decide))
    have h := hfill.2.2.1 y (trim.core (k := 6) (by decide) hy) (X y) hsub
    rwa [ChainEnergies.cutChainEnergy_top_eq a hodd, hfill.1] at h
  have memLocal (y z : F.Cell) (hb : z ∈ cellBall y 1) (hz : z ∈ S₁) : z ∈ X y := Finset.mem_inter.mpr ⟨hb, hz⟩
  clear_value X
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · obtain ⟨hp₁, hlt, hcorn⟩ := mem_cutPlaquettes.mp hp
    let y := enclosingCell p.1; have hy : y ∈ S₁ := (mem_cutBelow_depth hs' hodd S₁ _).mp hp₁
    have hc : plaquetteCorners p ⊆ cutBelow F.depth (X y) := fun x hx =>
      (mem_cutBelow_depth hs' hodd (X y) x).mpr (memLocal y (enclosingCell x)
        (BlockLevels.enclosingCell_corner_mem_cellBall (j := F.depth) (Nat.le_succ _) hodd p hlt hx)
        ((mem_cutBelow_depth hs' hodd S₁ x).mp (hcorn hx)))
    have hpX : p ∈ cutPlaquettes (cutBelow F.depth (X y)) := mem_cutPlaquettes.mpr ⟨hc (by simp [plaquetteCorners]), hlt, hc⟩
    have bound : cK * min (plaquetteDefect (U2 F.depth) p ^ 2) ((F.blockSide : ℝ) ^ (-4 : ℤ)) ≤ CJ * s ^ 2 := by
      refine le_trans ?_ ((le_add_of_nonneg_right
        (mul_nonneg ha0 (Finset.sum_nonneg fun c _ => BlockLevels.blockFit_nonneg _ _ c))).trans (localEnergy y hy))
      refine le_trans ?_ (ChainEnergies.cutEffectiveAction_le ha0 _ _ U2); refine le_trans ?_ (hcurv _ _)
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun _ _ => le_min (sq_nonneg _) (by positivity)) hpX) hcK.le
    have hsquare : plaquetteDefect (U2 F.depth) p ^ 2 ≤ CJ * s ^ 2 / cK := by
      rw [le_div_iff₀ hcK, mul_comm]
      rw [mul_min_of_nonneg _ _ hcK.le] at bound; exact (min_le_iff.mp bound).resolve_right (not_le.mpr hsmall)
    exact (abs_le_of_sq_le_sq' (hsquare.trans hr1) hr0).2
  · obtain ⟨hc₁, hc₂⟩ := mem_cutBonds.mp hc
    have hcX : c ∈ cutBonds (X c.1) := by
      refine mem_cutBonds.mpr ⟨memLocal c.1 _ ?_ hc₁, memLocal c.1 _ ?_ hc₂⟩
      · simpa [siteOfCoords_zero] using BlockLevels.add_mem_cellBall_one (F := F) c.1 0 (by simp)
      · exact BlockLevels.add_mem_cellBall_one (F := F) c.1 (Pi.single c.2 1) (BlockLevels.abs_single_le_one _)
    refine le_trans ?_ ((le_add_of_nonneg_left
      (ChainEnergies.cutChainEnergy_nonneg ha0 _ _ _)).trans ((localEnergy c.1 hc₁).trans hr2))
    exact (le_mul_of_one_le_left (BlockLevels.blockFit_nonneg _ _ c) ha).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun b _ => BlockLevels.blockFit_nonneg _ _ b) hcX) ha0)

attribute [local irreducible] cellBall
theorem cellSupDist_le_half (hc : IsCubicTorus F 64) (y z : F.Cell) : cellSupDist y z ≤ F.extent 0 / 2 := by
  refine Finset.sup_le fun i _ => ?_
  have hp : F.period F.top i = F.extent 0 := by rw [period_top, hc.1 i]
  haveI : NeZero (F.period F.top i) := ⟨by rw [hp]; have := hc.2; omega⟩
  exact (ZMod.natAbs_valMinAbs_le _).trans (le_of_eq (by rw [hp]))
theorem bondCoordinate_congr (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (V : F.GaugeField F.top)
    (W W2 : F.GaugeField F.depth) (c : F.Site F.depth × Fin 4)
    (P : F.Cell → Prop) (h₁ : P (enclosingCell c.1)) (h₂ : P (enclosingCell (c.1 + unitStep F.depth c.2)))
    (h : ∀ b : F.Site F.depth × Fin 4, P (enclosingCell b.1) → P (enclosingCell (b.1 + unitStep F.depth b.2)) →
      W b.1 b.2 = W2 b.1 b.2) : bondCoordinate 1 V W c = bondCoordinate 1 V W2 c := by
  have gauge (x : F.Site F.depth) (hx : P (enclosingCell x)) : axialGauge 1 W x = axialGauge 1 W2 x := by
    refine BlockTrees.axialGauge_congr hL hs W W2 x fun z i hz ht => ?_
    have he : enclosingCell (z + unitStep F.depth i) = enclosingCell z := not_not.mp ht.1
    exact h (z, i) (hz.symm ▸ hx) ((he.trans hz).symm ▸ hx)
  simp only [bondCoordinate, gaugeTransform, gauge _ h₁, gauge _ h₂, h c h₁ h₂]

theorem le_sq_of_one_add_le (x c : ℝ) (hx : 0 ≤ x) (h : 1 + x ≤ c) : x ≤ c ^ 2 := by nlinarith
/-- The first two classes of bad cells cost a fixed multiple of the lump and
excitation counts. The quadratic gap pays for the remaining class. -/
private theorem bad_count_arith {nb nA nB nC nh ne CD κ s lamh d gap cost cE : ℝ} (hnb : nb ≤ nA + nB + nC) (hA : nA ≤
    nh * 2401) (hB : nB ≤ CD * (ne + nh)) (hCD : 0 ≤ CD) (hκ : κ ≤ 4) (hne : 0 ≤ ne) (hnh : 0 ≤ nh) (hnC : 0 ≤ nC)
    (hcE : 0 < cE) (h1 : cE ≤ (κ / 4) * s ^ 2 / (2401 + CD)) (h2 : cE ≤ lamh * (d / 2) ^ 2) (hsum : (d / 2) ^ 2 *
    nC ≤ cost) (hlam : 0 < lamh) (hgap : lamh * cost ≤ gap) : cE * nb ≤ (κ / 4) * s ^ 2 * nh + s ^ 2 * ne + gap := by
  have count : nb ≤ (2401 + CD) * (nh + ne) + nC := by linarith only [hnb, hA, hB, hne]
  have price := (le_div_iff₀ (by positivity)).mp h1
  refine (mul_le_mul_of_nonneg_left count hcE.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right price (add_nonneg hnh hne), mul_le_mul_of_nonneg_right hκ
    (mul_nonneg (sq_nonneg s) hne), mul_le_mul_of_nonneg_right h2 hnC, mul_le_mul_of_nonneg_left hsum hlam.le, hgap]

theorem badCellsBound (hCC : ColdStepAtMirrorFrames.ColdChainAtSmallCoordinates) (hK : ChainCoercivity)
    (hCost : WholeCellCostEqualsMinimalAction) : BadCellsBound := by
  intro a κ ε Θ C CJ J₀ ha hκ hκ4 hΘ hCJ hJ; obtain ⟨δ, hδ, L1, h1⟩ := minimizerQuadraticGap hCC hCost a ha
  obtain ⟨cK, hcK, -, L3, hk⟩ := hK; refine ⟨max L1 L3, fun L hodd hL g => ?_⟩
  obtain ⟨l1, l3⟩ := max_le_iff.mp hL; obtain ⟨lam, r₀, N, hlam, hr₀, hN, hfa⟩ := h1 L hodd l1
  set Cn := 1 + Θ + CJ / cK + CJ with hCn; have hx0 : 0 < CJ / cK := div_pos hCJ hcK
  have hCnΘ : Θ ≤ Cn := by rw [hCn]; linarith
  have hCn0 : 0 < Cn := by linarith
  set M := N * Cn * 256 with hM; have hMp : 0 < M := by positivity
  obtain ⟨R, hR⟩ := exists_nat_ge (M / δ); have hr1 : 1 ≤ R := Nat.cast_pos.mp ((div_pos hMp hδ).trans_le hR)
  have hexp : M * Real.exp (-δ * R) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact ((div_le_iff₀ hδ).mp hR).trans (by rw [mul_comm]; linarith [Real.add_one_le_exp (δ * R)])
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hodd.pos
  let q := cK * (L : ℝ) ^ (-4 : ℤ) / (CJ + 1)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨min (r₀ / Cn) (Real.sqrt q), by positivity, fun s hs0 hss => ?_⟩
  obtain ⟨x1, x7⟩ := le_min_iff.mp hss
  set d := s / 128 with hd; have hd0 : 0 < d := by positivity
  let CD : ℕ := max ((2 ^ 17 + 2 * (R + 1)) ^ 4) (2 ^ 72)
  refine ⟨min ((κ / 4) * s ^ 2 / (2401 + (CD : ℝ))) ((lam / 2) * (d / 2) ^ 2), by positivity, ?_⟩
  intro F D U2 S₁ Wl hFL hcub hfill trim hleast; subst hFL
  have hc64 : IsCubicTorus F 64 := ⟨hcub.1, by have := hcub.2; omega⟩
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hcub.1 i]; have := hcub.2; omega
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hA : IsAdmissibleAmbient F := Or.inr fun i => by rw [hcub.1 i]; have := hcub.2; omega
  have hsub := trim.subset
  have hcr := crowdedCellsBound_holds F F.blockSide g a s (Θ * s) J₀ D rfl hodd hcub
  have hcr' : (D.crowdedCells).card ≤ D.hotFineLumps.card := by
    have h625 : 625 * (D.crowdedCells).card ≤ J₀ * (D.crowdedCells).card := Nat.mul_le_mul_right _ hJ; omega
  set r := Cn * s with hr; have hr0 : 0 < r := by positivity
  have hrr : r ≤ r₀ := (le_div_iff₀' hCn0).mp x1
  have hΘr : Θ * s ≤ r := hr.symm ▸ mul_le_mul_of_nonneg_right hCnΘ hs0.le
  have hsmall : CJ * s ^ 2 < cK * (F.blockSide : ℝ) ^ (-4 : ℤ) := by
    exact (mul_lt_mul_of_pos_right (lt_add_one CJ) (sq_pos_of_pos hs0)).trans_le
      ((le_div_iff₀' (by positivity : 0 < CJ + 1)).mp ((Real.le_sqrt hs0.le hq.le).mp x7))
  have hnear : LiesNearTop r S₁ D.topField (U2 F.depth) := by
    refine liesNearTop_of_filling D C ε CJ cK U2 S₁ r ha hodd hs hcK
      (hk a F.blockSide ha hodd l3 F rfl hA F.depth (Nat.le_succ _)).2 hsmall hfill trim hr0.le ?_ ?_
    · have e1 : CJ * s ^ 2 / cK = (CJ / cK) * s ^ 2 := by ring
      rw [e1, hr, mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_sq_of_one_add_le _ _ hx0.le (by rw [hCn]; linarith)
    · rw [hr, mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_sq_of_one_add_le _ _ hCJ.le (by rw [hCn]; linarith)
  have hcold : IsCold D.keptCells F.top r D.topField := fun p hp => (trim.cold p hp).trans_le hΘr
  have hcoldr : IsCold S₁ F.top r D.topField := fun p hp =>
    hcold p (mem_innerPlaquettes_top_iff.mpr (BlockLevels.cutPlaquettes_mono hsub (mem_innerPlaquettes_top_iff.mp hp)))
  obtain ⟨v, hfield, hlf⟩ := hfa F S₁ D.keptCells rfl hc64 trim.regular trim.regular_kept r D.topField
    (U2 F.depth) Wl hr0 hrr hcoldr hcold hnear hleast
  have hbound : N * r * Real.exp (-δ * R) ≤ d / 2 := by
    rw [show d / 2 = s / 256 by rw [hd]; ring, hr, le_div_iff₀ (by positivity)]
    convert mul_le_of_le_one_right hs0.le hexp using 1
    rw [hM]; ring
  set A := D.keptCells.filter fun y => ∃ z ∈ cellBall y 1, nearbyLumps D.hotFineLumps z ≠ ∅ with hAd
  set B := cellsNear D.keptCells (D.keptCells \ S₁) (R + 1) with hBd
  set bad := HoleBounds.badCells (s / 128) D.keptCells D.topField D.fineField Wl with hbadd
  set Cc := (bad \ A) \ B with hCc
  -- Away from lumps and the discarded boundary, each bad cell forces
  -- a large discrepancy on a chord based in that cell.
  have hkey (y) (hy : y ∈ Cc) : ∃ c ∈ chordBonds S₁, enclosingCell c.1 = y ∧
      d / 2 ≤ ‖(lexBondCoordinate D.topField (U2 F.depth) c : ℍ[ℝ]) - v c‖ := by
    obtain ⟨hy1, hyB⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨hyb, hyA⟩ := Finset.mem_sdiff.1 hy1; rw [hBd] at hyB
    simp only [hbadd, HoleBounds.badCells, Finset.mem_filter] at hyb
    obtain ⟨hyk, b, hb, rfl, hbig⟩ := hyb; let y := enclosingCell b.1
    have hnoA (z) (hz : cellSupDist y z ≤ 1) : nearbyLumps D.hotFineLumps z = ∅ :=
      Decidable.byContradiction fun hne => hyA (Finset.mem_filter.2 ⟨hyk, z, (mem_cellBall_dist _ _ _).mpr hz, hne⟩)
    have inside (z) (hk : z ∈ D.keptCells) (hd : cellSupDist y z ≤ R + 1) : z ∈ S₁ :=
      Decidable.byContradiction (fun hn => hyB (Finset.mem_filter.mpr ⟨hyk, z, Finset.mem_sdiff.2 ⟨hk, hn⟩, hd⟩))
    have d1 : cellSupDist y y ≤ 1 := by simp [BlockLines.cellSupDist_self]
    have d2 := BlockLevels.cellSupDist_enclosingCell_step_le (Nat.le_succ _) hodd b.1 b.2
    have s1 := inside _ hyk (d1.trans (Nat.succ_pos _))
    have s2 := inside _ ((mem_cutBelow_depth hs' hodd _ _).1 (mem_cutBonds.mp hb).2) (d2.trans (Nat.succ_pos _))
    have hbS : b ∈ innerBonds S₁ F.depth := ChartCoordinates.mem_innerBonds
      ((BlockLines.sitesOfCells_iff_enclosingCell_mem hodd).mpr s1)
      ((BlockLines.sitesOfCells_iff_enclosingCell_mem hodd).mpr s2)
    have hlex : bondCoordinate 1 D.topField D.fineField b = bondCoordinate 1 D.topField (U2 F.depth) b := by
      refine bondCoordinate_congr hs' hodd _ _ _ b (fun z => z ∈ S₁ ∧ cellSupDist y z ≤ 1) ⟨s1, d1⟩ ⟨s2, d2⟩ ?_
      rintro c ⟨u, hu⟩ ⟨w, hw⟩; refine (hfill.2.2.2 c (mem_cutBonds.mpr ?_) (hnoA _ hu) (hnoA _ hw)).symm
      exact ⟨(mem_cutBelow_depth hs' hodd _ _).mpr (trim.core (k := 5) (by decide) u),
        (mem_cutBelow_depth hs' hodd _ _).mpr (trim.core (k := 5) (by decide) w)⟩
    rw [hlex] at hbig
    have hbigc : d ≤ ‖(lexBondCoordinate D.topField (U2 F.depth) b : ℍ[ℝ]) - lexBondCoordinate D.topField Wl b‖ := hbig
    have ht : ¬ IsAxialTreeBond b := fun ht => by
      rw [lexBondCoordinate_eq_zero_of_isAxialTreeBond hs hodd _ _ b ht,
        lexBondCoordinate_eq_zero_of_isAxialTreeBond hs hodd _ _ b ht, sub_self, norm_zero] at hbigc
      exact hd0.not_ge hbigc
    have hc₁ : b ∈ chordBonds S₁ := Finset.mem_filter.mpr ⟨hbS, ht⟩
    have hc₂ : b ∈ chordBonds D.keptCells := Finset.mem_filter.mpr ⟨BlockLines.innerBonds_mono hsub _ hbS, ht⟩
    have hcl : ‖(lexBondCoordinate D.topField Wl b : ℍ[ℝ]) - v b‖ ≤ d / 2 := by
      refine (hlf y R hr1 ?_ (fun h hb => ⟨fun hk => inside _ hk ?_, fun h1 => hsub h1⟩) b hc₂ rfl d2).trans hbound
      · exact or_iff_not_imp_right.2 fun hcon => Finset.Subset.antisymm
          (fun z hz => inside _ hz ((cellSupDist_le_half hc64 y z).trans (by omega))) hsub
      · rw [BlockLines.cellSupDist_comm]
        exact (BlockWeights.cellSupDist_add_siteOfCoords_le _ _ hb).trans (Nat.le_succ _)
    refine ⟨b, hc₁, rfl, ?_⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub (lexBondCoordinate D.topField (U2 F.depth) b : ℍ[ℝ])
      (v b) (lexBondCoordinate D.topField Wl b)
    rw [norm_sub_rev (v b : ℍ[ℝ])] at h3; linarith only [hbigc, h3, hcl]
  choose! cf hcf1 hcf2 hcf3 using hkey
  have hinj : Set.InjOn cf Cc := by intro x hx y hy h; rw [← hcf2 x hx, ← hcf2 y hy, h]
  let cost (b : F.Site F.depth × Fin 4) := ‖(lexBondCoordinate D.topField (U2 F.depth) b : ℍ[ℝ]) - v b‖ ^ 2
  have hsum : (d / 2) ^ 2 * (Cc.card : ℝ) ≤ ∑ b ∈ chordBonds S₁, cost b := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine le_trans ?_ (FinitePowerEstimates.sum_comp_le_of_injOn (g := cost) hinj hcf1 (fun _ _ => sq_nonneg _))
    exact Finset.card_nsmul_le_sum _ _ _ fun y hy => pow_le_pow_left₀ (by positivity) (hcf3 y hy) 2
  have hnb : (bad.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (Cc.card : ℝ) := by
    have h₁ := Finset.card_le_card_sdiff_add_card (s := bad) (t := A)
    have h₂ := Finset.card_le_card_sdiff_add_card (s := bad \ A) (t := B)
    rw [hCc]; exact_mod_cast (show bad.card ≤ A.card + B.card + ((bad \ A) \ B).card by omega)
  have hnA : (A.card : ℝ) ≤ (D.hotFineLumps.card : ℝ) * 2401 := by
    have hnear := TopHotPlaquetteCost.card_near_hotLumps_le D hodd hs' A D.hotFineLumps (by
      intro y hy; obtain ⟨-, z, hz, hne⟩ := Finset.mem_filter.1 hy
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hne
      exact ⟨z, (LumpContours.mem_cellBall_dist _ _ _).mp hz, l, (Finset.mem_filter.1 hl).1, hl⟩)
    exact_mod_cast hnear
  have hnB : (B.card : ℝ) ≤ (CD : ℝ) * (((D.excitedCells C).card : ℝ) + D.hotFineLumps.card) := by
    have count : B.card ≤ CD * ((D.excitedCells C).card + D.hotFineLumps.card) :=
      (trim.boundary (R + 1)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hcr'))
    exact_mod_cast count
  exact bad_count_arith (s := s) (d := d) (lamh := lam / 2) hnb hnA hnB (Nat.cast_nonneg _) hκ4
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (min_le_left _ _) (min_le_right _ _) hsum (by positivity) hfield
end YangMills.Construction.HoleSavings.BadCellCount

namespace YangMills.Construction.HoleBounds
open BlockAverages LumpContours HoleSavings HoleFilling ChainEnergies
theorem holeSaving_arith {σ κ cP Cb cE A' A1 T1 E Ein x c hh v v1 bad : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ)
    (hcP : 8 * κ ≤ cP / 2) (hCb : 0 ≤ Cb) (hx : 0 ≤ x) (hh0 : 0 ≤ hh) (hv1 : 0 ≤ v1)
    (h1 : A' ≤ A1 + Cb * σ * (x + c)) (h2 : 4 * (Cb + 228488 * κ + 2) * σ * x ≤ E - Ein)
    (h3 : cP * σ * v1 ≤ E - Ein + (κ / 16) * σ * hh) (h3' : v ≤ v1 + 28561 * (x + c))
    (h4 : T1 ≤ Ein + (κ / 16) * σ * hh) (h5 : cE * bad ≤ (κ / 4) * σ * hh + σ * x + (T1 - A1))
    (h6 : (Cb + 228488 * κ) * c ≤ (κ / 8) * hh) :
    A' + 8 * κ * σ * v + (κ / 2) * σ * hh + cE * bad ≤ E + κ * σ * hh := by
  -- Half of the discarded energy pays for hot plaquettes, the rest for excitations.
  have top := mul_le_mul_of_nonneg_left h3' (show 0 ≤ 8 * κ * σ by positivity)
  have paid := mul_le_mul_of_nonneg_right hcP (mul_nonneg hσ hv1)
  linarith only [h1, h2, h3, h4, h5, top, paid, mul_le_mul_of_nonneg_left h6 hσ,
    show 0 ≤ κ * σ * hh by positivity, show 0 ≤ (Cb + 228488 * κ + 3) * (σ * x) by positivity]

set_option maxRecDepth 4096 in
theorem holeSavingStatement_proof (hE : ReinsertionCostEstimate)
    (hF : holesFilledStatement) (hT : topHotPlaquettesPaidStatement) (hC : KeptCellsAwayFromBad) (hB : BadCellsBound) :
    holeSavingStatement := fun a ha => by
  obtain ⟨cP, hcP, hT1⟩ := hT
  have hκ : 0 < min (cP / 16) (1 / 8) := lt_min (by positivity) (by norm_num)
  refine ⟨min (cP / 16) (1 / 8), hκ, min_le_right _ _, fun Θ hΘ => ?_⟩
  have hκ16 : min (cP / 16) (1 / 8) ≤ cP / 16 := min_le_left _ _
  set κ := min (cP / 16) (1 / 8) with hκdef
  obtain ⟨Ca, hCa, L₁, hE1⟩ := hE a (by linarith); set Cb := Ca * Θ ^ 2 * 2 ^ 72 with hCb
  set C := 4 * 10 ^ 4 * (Cb + 228488 * κ + 2) with hC'; have hC0 : 0 < C := by positivity
  refine ⟨max 625 ⌈(Cb + 228488 * κ + 2) * 2 ^ 13 / κ⌉₊, fun J₀ hJ₀ => ?_⟩
  have hJ625 : 625 ≤ J₀ := (le_max_left _ _).trans hJ₀
  have hJ : (Cb + 228488 * κ + 2) * 2 ^ 13 ≤ κ * J₀ := by
    have h1 : (Cb + 228488 * κ + 2) * 2 ^ 13 / κ ≤ J₀ :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hJ₀)
    rw [div_le_iff₀ hκ] at h1; linarith
  have hε : 0 < κ / 16 := by positivity
  obtain ⟨CJ, hCJ, L₂, hF1⟩ := hF a (κ / 16) Θ C J₀ ha hε hΘ hC0 hJ625
  obtain ⟨L₃, hT2⟩ := hT1 J₀ a Θ C CJ (κ / 16) ha hΘ hε
  obtain ⟨L₄, hB1⟩ := hB a κ (κ / 16) Θ C CJ J₀ ha hκ
    ((min_le_right (cP / 16) (1 / 8)).trans (by norm_num)) hΘ hCJ hJ625
  refine ⟨max (max L₁ L₂) (max L₃ L₄), fun L hodd hL g => ?_⟩
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩⟩ := (max_le_iff.mp hL).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨r₀, hr₀, hE2⟩ := hE1 L hodd l1; obtain ⟨s₁, hs₁, hF2⟩ := hF1 L hodd l2 g
  obtain ⟨s₂, hs₂, hT3⟩ := hT2 L hodd l3 g; obtain ⟨s₃, hs₃, hB2⟩ := hB1 L hodd l4 g
  have hΘ0 : 0 < Θ := by linarith
  refine ⟨min (min s₁ s₂) (min s₃ (r₀ / Θ)), by positivity, fun s hs hs₀ => ?_⟩
  obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩⟩ := (le_min_iff.mp hs₀).imp le_min_iff.mp le_min_iff.mp
  have hr : Θ * s ≤ r₀ := by rw [le_div_iff₀ hΘ0] at m4; linarith
  obtain ⟨c₀, hc₀, hB3⟩ := hB2 s hs m3; have hκcP : 8 * κ ≤ cP / 2 := by linarith
  have ha0 : (0 : ℝ) ≤ a := by linarith
  refine ⟨c₀, hc₀, fun cE hc F hFL hTor => ?_⟩
  have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hAmb : IsAdmissibleAmbient F := Or.inr fun i => by
    have := hTor.2
    rw [hTor.1 i]; omega
  have key (D : HoleData F g a s (Θ * s) J₀) (hD : D.IsAdmissibleDomain) (Wl : F.GaugeField F.depth)
      (hWl : IsMinimizingField a D.keptCells D.topField Wl) :
      HoleSavingInequality g a κ s cE J₀ D.cells D.keptCells D.hotTopLumps D.topField D.fineField D.base Wl := by
    obtain ⟨U2, hU2⟩ := hF2 s hs m1 F D hFL hTor hD
    obtain ⟨S₁, trim⟩ := hC F L g a s (Θ * s) C J₀ D hFL hodd hTor hD
    obtain ⟨v, hv1, hv2⟩ := hT3 s hs m2 F D U2 S₁ hFL hTor hU2 trim.subset
    have p1 := hE2 F D.keptCells S₁ hFL hAmb trim.subset trim.regular_kept trim.regular
      (Θ * s) D.topField (by positivity) hr trim.cold
    unfold reinsertionBound at p1
    have p2 := HoleSavings.excitedCellsPay F L g a s (Θ * s) C J₀ D S₁ ha0 hFL hodd (trim.subset.trans Finset.sdiff_subset) trim.far
    have p3 := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (hB3 F D U2 S₁ Wl hFL hTor hU2 trim hWl)
    have p4 := HoleSavings.crowdedCellsBound_holds F L g a s (Θ * s) J₀ D hFL hodd hTor
    have p5 := hU2.2.1 S₁ (trim.core (k := 5) (by decide))
    have p6 : plainBlockEnergy a S₁ (U2 F.depth) D.topField ≤ D.energyOn S₁ + (κ / 16) * s ^ 2 * D.hotFineLumps.card := by
      have hpl := plainBlockEnergy_le ha0 hoddF S₁ U2; rw [hU2.1] at hpl
      have hnear : ((D.nearbyFineLumps S₁).card : ℝ) ≤ (D.hotFineLumps.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (D.nearbyFineLumps_subset S₁)
      exact hpl.trans (p5.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear (by positivity))))
    have e_left : D.totalEnergy = cutEffectiveAction a F.depth D.chainSites D.fineField +
        a * ∑ c ∈ cutBonds D.cells, D.topBondFit c := by
      have e1 : D.chainSites ∩ cutBelow F.depth D.cells = D.chainSites := Finset.inter_eq_left.2 Finset.sdiff_subset
      unfold HoleData.totalEnergy HoleData.energyOn; rw [e1]
      congr 1; exact D.chain_minimal
    set x : ℝ := ((D.excitedCells C).card : ℝ) with hx
    set c : ℝ := ((D.crowdedCells).card : ℝ) with hc
    set hh : ℝ := (D.hotFineLumps.card : ℝ) with hhh
    have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
    have hx0 : 0 ≤ x := by positivity
    have hc0 : 0 ≤ c := by positivity
    have hh0 : 0 ≤ hh := by positivity
    have h1 : cutEffectiveAction a F.top D.keptCells D.topField ≤
        cutEffectiveAction a F.top S₁ D.topField + Cb * s ^ 2 * (x + c) := p1.trans (by
      have hcr : ((cellsNear D.keptCells (D.keptCells \ S₁) 330).card : ℝ) ≤ 2 ^ 72 * (x + c) := by
        have h330 := trim.boundary 330
        rw [(max_eq_right (by norm_num) : max ((2 ^ 17 + 2 * 330) ^ 4) (2 ^ 72) = 2 ^ 72)] at h330
        rw [hx, hc]; exact_mod_cast h330
      have e : Cb * s ^ 2 * (x + c) = Ca * (Θ * s) ^ 2 * (2 ^ 72 * (x + c)) := hCb.symm ▸ (by ring); rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcr (by positivity)))
    have h2 : 4 * (Cb + 228488 * κ + 2) * s ^ 2 * x ≤ D.totalEnergy - D.energyOn S₁ := by
      rw [hC'] at p2; linarith only [p2]
    have h3' : (D.hotTopLumps.card : ℝ) ≤ (v : ℝ) + 28561 * (x + c) := by rw [hx, hc]; exact_mod_cast hv2
    have h6 : (Cb + 228488 * κ) * c ≤ (κ / 8) * hh := by
      have q1 : (J₀ : ℝ) * c ≤ 625 * hh := by rw [hc, hhh]; exact_mod_cast p4
      linarith only [mul_le_mul_of_nonneg_right hJ hc0, mul_le_mul_of_nonneg_left q1 hκ.le,
        hc0, show 0 ≤ κ * hh by positivity]
    have hfinal := holeSaving_arith (σ := s ^ 2) (v1 := (v : ℝ)) (sq_nonneg _)
      hκ hκcP hCb0 hx0 hh0 (Nat.cast_nonneg _) h1 h2 hv1 h3' p6 p3 h6
    rwa [e_left, add_right_comm (cutEffectiveAction a F.depth D.chainSites D.fineField)] at hfinal
  constructor
  · intro hdvd H hH V W b Wl hWall hBases hWl
    obtain ⟨U, hU1, hU2⟩ := exists_minimizing_chain (a := a) F.depth (cutBelow F.depth
      (cellsOffLumps F H) \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth (cellsOffLumps F H)) W)) W
    exact key ⟨cellsOffLumps F H, V, W, b, U, hU1, hU2, hWall, hBases⟩ (Or.inl ⟨H, hH, hdvd, rfl⟩) Wl hWl
  · intro V W b Wl hCold hBases hWl
    obtain ⟨U, hU1, hU2⟩ := exists_minimizing_chain (a := a) F.depth
      (cutBelow F.depth (torusCells F) \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth (torusCells F)) W)) W
    have hwall : HasLumpWall (torusCells F) (hotLumps g s (cutBelow F.depth (torusCells F)) W) := by
      intro l _ y _ _ z hz; simp at hz
    let D : HoleData F g a s (Θ * s) J₀ := ⟨torusCells F, V, W, b, U, hU1, hU2, hwall, hBases⟩
    have hempty : D.hotTopLumps = ∅ := hotTopLumps_eq_empty D hCold
    have hkept : D.keptCells = torusCells F := by simp [HoleData.keptCells, hempty, lumpsNeighbourhood]; rfl
    have h1 := key D (Or.inr ⟨rfl, hCold⟩) Wl (by rw [hkept]; exact hWl)
    rwa [hkept, hempty] at h1
end YangMills.Construction.HoleBounds
