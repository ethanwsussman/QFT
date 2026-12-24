import YangMills.Response.Frames.BlockEnergyOnTwoToriProof
import YangMills.Response.Frames.DensitiesOfTheStep
import YangMills.Response.Frames.ChartVariationOnABond
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames
namespace ChartComparison
open YangMills.Construction.BlockAverages YangMills.Construction.FamilyNorms
variable {F : BlockFrame}
theorem fineBondAt_fst (Y : F.Cell) (h o : Fin 4 → ℤ) (i : Fin 4) : (fineBondAt Y h o i).1 =
      cellCentre F.depth Y + _root_.YangMills.Construction.BlockAverages.siteOfCoords F.depth (fun l => (F.blockSide : ℤ) * h l + o l) := by
  exact (TwoTori.siteAtOffset_blockSplit Y h o).symm
theorem bondDeriv_smul {F : BlockFrame} (G : F.GaugeField F.depth → ℝ) (W : F.GaugeField F.depth)
    (b : F.Site F.depth × Fin 4) (c : ℝ) (X : imaginaryQuaternions) :
    bondDeriv G W ![b] ![c • X] = c * bondDeriv G W ![b] ![X] := by
  have eq : (fun i : Fin 1 => c • ![X] i) = ![c • X] := funext fun i => by fin_cases i <;> rfl
  rw [← eq]
  simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, smul_eq_mul] using
    bondDeriv_scale_directions G W ![b] ![X] (fun _ => c)
theorem paired_bond_offset {L q r s : ℕ} {g h u o : Fin 4 → ℤ} (i : Fin 4)
    (hg : ∀ l, 2 * |g l| ≤ q) (hh : WithinRadius s h) (hu : u ∈ centredCube L)
    (ho : o ∈ centredCube L) (hq : q / 2 + 2 * s + 4 ≤ r) :
    ∃ v, BondWithinRadius (L * (r - s - 2)) (v, i) ∧ ∀ (G : BlockFrame) (Y : G.Cell), G.blockSide = L →
      bondsAt (fineBondAt Y h o 0).1 ![(v, i)] = ![fineBondAt Y g u i] := by
  let v : Fin 4 → ℤ := fun l => (L : ℤ) * (g l - h l) + (u l - o l)
  have hv (l) : |v l| + 1 ≤ ((L * (r - s - 2) : ℕ) : ℤ) := by
    have h1 : |v l| ≤ (L : ℤ) * (|g l| + |h l|) + (|u l| + |o l|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sub _ _))
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Int.natCast_nonneg _)
    have h2 : |g l| + |h l| + 1 ≤ ((r - s - 2 : ℕ) : ℤ) := by
      have := hg l
      have := hh l; omega
    rw [Nat.cast_mul]
    linarith [CellSums.two_mul_abs_le_of_mem_centredCube hu l, CellSums.two_mul_abs_le_of_mem_centredCube ho l,
      mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg L)]
  refine ⟨v, ⟨fun l => by have := hv l; linarith, fun l => ?_⟩, fun G Y hG => ?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add le_rfl
      (PeriodicLattice.IsometryInvariance.abs_single_one_le i l)).trans (hv l))
  · funext l
    fin_cases l
    show ((fineBondAt Y h o 0).1 + BlockAverages.siteOfCoords G.depth v, i) = fineBondAt Y g u i
    refine Prod.ext ?_ rfl; rw [fineBondAt_fst, fineBondAt_fst, add_assoc, ← GaugeFixing.siteOfCoords_add]
    apply congrArg (fun t => cellCentre G.depth Y + BlockAverages.siteOfCoords G.depth t); funext l
    simp only [Pi.add_apply, hG, v]; ring
end ChartComparison

open BlockAverages
namespace ChartSlopeOnTwoTori
open BlockOffsets
variable {F F' : BlockFrame}
open TwoTori (LatticeOffset NearBox siteAtOffset siteAtOffset_blockSplit blockFit_eq_of_agree)
theorem contourAverage_eq_of_ne (hL : Odd F.blockSide) {X X' : F.GaugeField F.depth} (c : F.Site
    (F.depth + 1) × Fin 4) (x : F.Site F.depth) (hag : ∀ y k, y ≠ x → X y k = X' y k) (h1 : enclosingCell x ≠ c.1)
    (h2 : enclosingCell x ≠ c.1 + unitStep F.top c.2) : contourAverage X c = contourAverage X' c := by
  let S : Finset F.Cell := {c.1, c.1 + unitStep F.top c.2}
  have hc : c ∈ innerBonds S F.top := by simp [innerBonds, S, BlockAverages.mem_sitesOfCells_top]
  refine ChartCoordinates.contourAverage_congr hL le_rfl (@fun y i hy _ => hag y i (fun he => ?_)) hc
  have hx : enclosingCell x ∈ S := he ▸ BlockLines.enclosingCell_mem hL hy; simp [S, h1, h2] at hx
theorem update_update_apply {A B : Type} [DecidableEq A] [DecidableEq B] {E : Type} (w : A → B → E) (x : A)
    (i : B) (v : E) (y : A) (j : B) :
    Function.update w x (Function.update (w x) i v) y j = if y = x ∧ j = i then v else w y j := by
  by_cases hy : y = x <;> simp [hy, Function.update_apply]
theorem abs_deriv_sub_le_of_hasDerivAt {E E' A A' : ℝ → ℝ} {dA dA' κ B : ℝ} (hB : 0 ≤ B)
    (hA : HasDerivAt A dA 0) (hA' : HasDerivAt A' dA' 0) (hE : ∀ u, E u - E' u = A u - A' u + κ) (hd : |dA - dA'| ≤ B) :
    |deriv E 0 - deriv E' 0| ≤ B := by
  have hR : HasDerivAt (fun u => A u - A' u + κ) (dA - dA') 0 := (hA.sub hA').add_const κ
  have e1 : E' = fun u => E u - (A u - A' u + κ) := funext fun u => by linarith [hE u]
  have e2 : E = fun u => E' u + (A u - A' u + κ) := funext fun u => by linarith [hE u]
  by_cases h : DifferentiableAt ℝ E 0
  · have h2 : HasDerivAt E' (deriv E 0 - (dA - dA')) 0 := e1.symm ▸ h.hasDerivAt.sub hR
    rw [h2.deriv]; simpa using hd
  · have h2 : ¬ DifferentiableAt ℝ E' 0 := fun h3 => by apply h; exact e2.symm ▸ h3.add hR.differentiableAt
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h2]; simpa using hB
theorem sum_blockFit_sub_eq {H : BlockFrame} {h o : LatticeOffset} (hLH : Odd H.blockSide) (hsH : ∀ i, 2 ≤ H.extent i)
    (v v₀ : H.Site H.depth → Fin 4 → imaginaryQuaternions)
    (U : H.GaugeField H.top) (Z : H.Cell) (hoH : o ∈ centredCube H.blockSide)
    (hv : ∀ y k, y ≠ (fineBondAt Z h o 0).1 → v y k = v₀ y k) : ∑ c ∈ innerBonds (finiteCells H) (H.depth + 1),
        (blockFit (chartedField v U) U c - blockFit (chartedField v₀ U) U c) =
      ∑ d : Fin 4, ((blockFit (chartedField v U) U (Z + siteOfCoords H.top h, d) -
          blockFit (chartedField v₀ U) U (Z + siteOfCoords H.top h, d)) +
        (blockFit (chartedField v U) U (Z + siteOfCoords H.top h - unitStep H.top d, d) -
          blockFit (chartedField v₀ U) U (Z + siteOfCoords H.top h - unitStep H.top d, d))) := by
  refine TwoTori.sum_innerBonds_eq_of_support hsH (fun c => blockFit (chartedField v U) U c -
    blockFit (chartedField v₀ U) U c) (Z + siteOfCoords H.top h) (@fun c h1 h2 => ?_)
  have hcell : enclosingCell (fineBondAt Z h o 0).1 = Z + siteOfCoords H.top h := enclosingCell_offset hLH hsH _ o hoH
  have hag (y) (k) (hy : y ≠ (fineBondAt Z h o 0).1) : chartedField v U y k = chartedField v₀ U y k := by
    unfold chartedField; rw [hv y k hy]
  have hm := contourAverage_eq_of_ne hLH (X := chartedField v U) (X' := chartedField v₀ U)
    c (fineBondAt Z h o 0).1 hag (by rw [hcell]; exact h1) (by rw [hcell]; exact h2)
  rw [blockFit, blockFit, hm, sub_self]
end ChartSlopeOnTwoTori
open BlockOffsets ChartSlopeOnTwoTori TwoTori in
theorem chartSlopeBoundNearBall_holds (hEn : ChartEnergyDerivBounds) (hSec : ChartSecondDerivBound)
    (hchain : ColdEstimatesAtEveryDepth) :
    ChartSlopeBoundNearBall := fun a L c ha hodd hL40 hc => by
  obtain ⟨Ce, hCe, hE⟩ := hEn a L c ha hodd hL40 hc
  obtain ⟨S, hS0, hW'⟩ := CellCounting.expWeightSumsBounded L c.δ₁ hodd hc.positivity.1
  obtain ⟨C, T, hC, hread⟩ := hSec
  obtain ⟨N, hN, hold, hcmp⟩ := hchain a L c ha hodd hL40 hc
  obtain ⟨⟨-, -, hs0, hδ, -⟩, -⟩ := hc.classical
  let Cc := N 0 * c.s₀
  have hCc : 0 < Cc := mul_pos (hN 0) hs0
  have hsσ : c.s₀ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast hodd.pos
  have hslope {G : BlockFrame} {w : G.Site G.depth → Fin 4 → imaginaryQuaternions}
      {V : G.GaugeField G.top} (hG : IsBlockTorus L G) (hp : IsAdmissibleChartPoint L c.s₀ w V)
      (x : G.Site G.depth) (i : Fin 4) (hx : (x, i) ∈ chordBonds (finiteCells G)) (u : BondVector)
      (z : imaginaryQuaternions) (hz : w x i = z) :
      ‖T z u‖ ≤ C * ‖u‖ ∧ HasDerivAt (fun t : ℝ => minimalAction a (finiteCells G) G.depth
        (chartedField (Function.update w x (Function.update (w x) i (w x i + t • toImaginary u))) V))
        (bondDeriv (minimalAction a (finiteCells G) G.depth) (chartedField w V) ![(x, i)] ![T z u]) 0 := by
    have hw : ∀ b ∈ chordBonds (finiteCells G), ‖w b.1 b.2‖ ≤ 1 := fun b hb =>
      (hp.coord_small b hb).trans (by rw [div_le_one (by positivity)]; linarith)
    obtain ⟨hcd, hfirst, -⟩ := hread G V w ℝ (minimalAction a (finiteCells G) G.depth) hw
      (fun k b X => ((hold G c.s₀ _ hG hs0 hsσ hp.small_curvature).minimalAction_analytic k b X).contDiffAt)
    let b : FrameChordBond G := ⟨(x, i), hx⟩
    have hd := (hcd.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt (bondVariation b u)
    rw [(hfirst b u).2] at hd; rw [← hz]; refine ⟨(hfirst b u).1, ?_⟩
    simpa only [HasLineDerivAt, zero_add, readInChart, ExponentConvexity.add_stepCoordinates_eq_update,
      ExponentConvexity.imaginaryCLM_apply] using! hd
  refine ⟨Cc * C + Ce * S, by positivity, ?_⟩
  intro F F' w₀ w' V V' Y Y' r θ hr hT hT' ht hθ hw hsm' hag hnear h o i e hin he
  obtain ⟨u, hue⟩ : ∃ v, toImaginary v = e := bondImaginaryIsometry.surjective e
  have hu1 : ‖u‖ = 1 := by rw [← ImaginaryCoordinates.norm_toImaginary, hue, he]
  have hF := hT.1; have hF' := hT'.1
  have hs := hT.2.extent_ge (by decide : 2 ≤ 64)
  have hs' := hT'.2.extent_ge (by decide : 2 ≤ 64); obtain ⟨sd0, sd0', -, hV⟩ := hag
  have sd (i) : 2 * r + 2 < F.extent i := (sd0 i).resolve_left (by have := hs i; omega)
  have sd' (i) : 2 * r + 2 < F'.extent i := (sd0' i).resolve_left (by have := hs' i; omega)
  obtain ⟨ho, hch, hbox, -, -⟩ := hin
  have hoL : o ∈ centredCube L := by rw [← hF]; exact ho
  have hoF' : o ∈ centredCube F'.blockSide := by rw [hF']; exact hoL
  have hLF : Odd F.blockSide := by rw [hF]; exact hodd
  have hLF' : Odd F'.blockSide := by rw [hF']; exact hodd
  -- Shift only the first chart to obtain exact agreement in the inner box.
  obtain ⟨Δ, hΔ, heq⟩ := twoChartsGlue F F' Y Y' r θ w₀ w' hLF sd hθ
    (by rw [hF]; exact hnear)
  let w := shiftCoordinates w₀ Δ; have hsm : IsAdmissibleChartPoint L c.s₀ w V := hw Δ hΔ
  have hww (g q : LatticeOffset) (j : Fin 4) (hg : WithinRadius r g) (hq : q ∈ centredCube L)
      (hb : fineBondAt Y g q j ∈ chordBonds (finiteCells F)) :
      w (fineBondAt Y g q j).1 j = w' (fineBondAt Y' g q j).1 j :=
    heq g q j hg (by rw [hF]; exact hq) hb
  let b : FrameChordBond F := ⟨fineBondAt Y h o i, hch⟩
  -- The row sum of the Hessian controls the cost of that shift.
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleChartPoint L c.σA (shiftCoordinates w₀ (s • Δ)) V := fun s hs' => by
    have h1 := hw (s • Δ) fun b => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2).trans (hΔ b)
    exact ⟨h1.coord_small, fun p hp => (h1.small_curvature p hp).trans_le hsσ⟩
  have hEd := fun s hs' => hE F w₀ (s • Δ) V hT (hseg s hs')
  set G := chartedEnergyAt a w₀ V with hG
  have hsum : ∑ b'' : FrameChordBond F, Real.exp (-(c.δ₁ * chordBondDist F b b'')) ≤ S := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b'' _ => ?_)) (hW' F hF (enclosingCell b.1.1)).1
    unfold chordBondDist; rw [BlockLines.cellSupDist_comm]
  have hrow : ∑ j, Ce * Real.exp (-(c.δ₁ * chordBondDist F b j)) ≤ Ce * S := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hCe.le
  have hmvt := HessianConvexity.slope_from_rows (A := G) Δ b u hθ hΔ hrow
    (fun t ht => (hEd t ht).1) (fun t ht j => (hEd t ht).2.2.1 b j)
  have h0 := (hEd 0 (Set.left_mem_Icc.2 zero_le_one)).2.1 b u
  have h1 := (hEd 1 (Set.right_mem_Icc.2 zero_le_one)).2.1 b u
  rw [zero_smul, shiftCoordinates_zero, hue] at h0
  rw [one_smul, hue] at h1
  unfold bondPartialDeriv at hmvt; rw [hG, ← h0, ← h1, hu1, mul_one] at hmvt
  -- Compare the shifted slope with the other chart on the common box.
  obtain ⟨m, hm⟩ : ∃ m, m = r / 2 := ⟨_, rfl⟩; obtain ⟨m', hm'⟩ : ∃ m', m' = r - r / 2 := ⟨_, rfl⟩
  rw [← hm] at hbox
  have hrm : r = m + m' := by omega
  have hm1 : m + 1 ≤ r := by omega
  have hm1' : 1 ≤ m' := by omega
  have hhr : WithinRadius r h := fun l => (hbox l).trans (by exact_mod_cast (by omega : m ≤ r))
  let x := (fineBondAt Y h o i).1; let x' := (fineBondAt Y' h o i).1
  have hw₀ : w x i = w' x' i := hww h o i hhr hoL hch
  let wu : ℝ → F.Site F.depth → Fin 4 → imaginaryQuaternions :=
    fun u => Function.update w x (Function.update (w x) i (w x i + u • e))
  let wu' : ℝ → F'.Site F'.depth → Fin 4 → imaginaryQuaternions :=
    fun u => Function.update w' x' (Function.update (w' x') i (w' x' i + u • e))
  have hu (u : ℝ) (g q : LatticeOffset) (j : Fin 4) (hg : WithinRadius r g) (hq : q ∈ centredCube L)
      (hmem : fineBondAt Y g q j ∈ chordBonds (finiteCells F)) :
        wu u (fineBondAt Y g q j).1 j = wu' u (fineBondAt Y' g q j).1 j := by
    have hqF' : q ∈ centredCube F'.blockSide := by rw [hF']; exact hq
    have e3 : ((fineBondAt Y g q j).1 = x ∧ j = i) ↔ ((fineBondAt Y' g q j).1 = x' ∧ j = i) := by
      simp only [x, x', TorusOffsets.fineBondAt_site_eq_iff (u := q) hLF sd hg hhr (by rwa [hF]) ho j i,
        TorusOffsets.fineBondAt_site_eq_iff hLF' sd' hg hhr hqF' hoF' j i]
    simp only [wu, wu', update_update_apply, e3, hw₀, hww g q j hg hq hmem]
  have hfit (u : ℝ) : ∑ c ∈ innerBonds (finiteCells F) (F.depth + 1),
    (blockFit (chartedField (wu u) V) V c - blockFit (chartedField w V) V c) = ∑ c ∈ innerBonds (finiteCells F')
    (F'.depth + 1), (blockFit (chartedField (wu' u) V') V' c - blockFit (chartedField w' V') V' c) := by
    rw [sum_blockFit_sub_eq (h := h) hLF hs (wu u) w V Y ho (fun _ k hy => congrFun (Function.update_of_ne hy _ w) k),
      sum_blockFit_sub_eq (h := h) hLF' hs' (wu' u) w' V' Y' hoF'
      (fun _ k hy => congrFun (Function.update_of_ne hy _ w') k)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 {H : BlockFrame} (Z : H.Cell) :
        Z + siteOfCoords H.top h - unitStep H.top d = Z + siteOfCoords H.top (h - Pi.single d 1) := by
      funext l; simp [siteOfCoords, unitStep, add_sub_assoc]
    rw [e1 Y, e1 Y']
    have bound (l) : |h l| + |(Pi.single d 1 : Fin 4 → ℤ) l| ≤ r :=
      (add_le_add (hbox l) (PeriodicLattice.IsometryInvariance.abs_single_one_le d l)).trans (by exact_mod_cast hm1)
    have b1 : WithinRadius r (h + Pi.single d 1) := fun l => (abs_add_le _ _).trans (bound l)
    have b2 : WithinRadius r (h - Pi.single d 1) := fun l => (abs_sub _ _).trans (bound l)
    have b3 : WithinRadius r (h - Pi.single d 1 + Pi.single d 1) := by simpa using hhr
    have eu := blockFit_eq_of_agree hF hF' hodd hs hs' hV (hu u)
    have ew := blockFit_eq_of_agree hF hF' hodd hs hs' hV hww
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (eu h d hhr b1) (ew h d hhr b1))
      (congrArg₂ (· - ·) (eu _ d b2 b3) (ew _ d b2 b3))
  have hx' : (x', i) ∈ chordBonds (finiteCells F') := by
    exact (TwoTopLabels.fineBond_chord_iff hLF hs hLF' hs' (hF'.trans hF.symm) Y Y' h o ho i).mp hch
  obtain ⟨hZ, hA⟩ := hslope hT hsm x i hch u (w x i) rfl
  have hA' := (hslope hT' hsm' x' i hx' u (w x i) hw₀.symm).2; rw [hu1, mul_one] at hZ
  obtain ⟨R, hR⟩ : ∃ R, R + 1 = L * m' := ⟨L * m' - 1, by
    have : 1 ≤ L * m' := Nat.mul_pos hodd.pos hm1'
    omega⟩
  have hR2 : 2 ≤ R := by
    have : L * 1 ≤ L * m' := Nat.mul_le_mul_left _ hm1'; omega
  have hagree : AgreeOnBox (chartedField w V) (chartedField w' V') x x' R := by
    have hscale : R + L * m ≤ L * r := by rw [hrm, Nat.mul_add]; omega
    exact chartedField_agree_near hF hF' hodd sd sd' hV hww hbox hoL hscale
  have hRr : (L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1 ≤ R := by
    have h1 : ((R : ℝ) + 1) = (L : ℝ) * m' := by exact_mod_cast hR
    nlinarith [(show (r : ℝ) ≤ 2 * m' by exact_mod_cast (by omega : r ≤ 2 * m'))]
  have hle := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hRr hδ.le))
  let Z := T (w x i) u
  have hbound : |bondDeriv (minimalAction a (finiteCells F) F.depth) (chartedField w V) ![(x, i)] ![Z] -
        bondDeriv (minimalAction a (finiteCells F') F'.depth) (chartedField w' V') ![(x', i)] ![Z]| ≤
        Cc * C * Real.exp (-(c.δ₂ * ((L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1))) := by
    obtain ⟨X, hX, hZX⟩ := UnitSphereBounds.exists_unit_smul_of_unit e he Z
    have hu : AreUnitVectors ![X] := fun l => by fin_cases l; exact hX
    have h := (hcmp F F' c.s₀ _ _ x x' R hT hT' ht hs0 hsσ hsm.small_curvature
      hsm'.small_curvature hagree).minimalAction_firstDeriv_close le_rfl hR2 i _ hu
    have centre {G : BlockFrame} (y : G.Site G.depth) :
        bondsAt y (fun _ : Fin 1 => ((0 : Fin 4 → ℤ), i)) = ![(y, i)] := funext fun l => by
      fin_cases l
      simp [bondsAt, ChartCoordinates.add_siteOfCoords_zero]
    rw [centre, centre] at h
    rw [hZX, ChartComparison.bondDeriv_smul, ChartComparison.bondDeriv_smul, ← mul_sub, abs_mul, abs_norm]
    rw [mul_comm Cc C, mul_assoc]
    exact mul_le_mul hZ (h.trans (mul_le_mul_of_nonneg_left hle hCc.le)) (abs_nonneg _) hC.le
  have hE (u : ℝ) : chartedEnergy a (wu u) V - chartedEnergy a (wu' u) V' = (minimalAction a (finiteCells F) F.depth
    (chartedField (wu u) V) - minimalAction a (finiteCells F') F'.depth (chartedField (wu' u) V')) +
    (a * ∑ c ∈ innerBonds (finiteCells F) (F.depth + 1), blockFit (chartedField w V) V c -
    a * ∑ c ∈ innerBonds (finiteCells F') (F'.depth + 1), blockFit (chartedField w' V') V' c) := by
    have h1 := hfit u; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    unfold chartedEnergy blockEnergy; linear_combination a * h1
  rw [hue] at hA hA'
  have hfin := abs_deriv_sub_le_of_hasDerivAt (E := fun t => chartedEnergy a (wu t) V)
    (E' := fun t => chartedEnergy a (wu' t) V') (by positivity) hA hA' hE hbound
  have hboxSlope : |chartedSlope a w V b.1 e - chartedSlope a w' V' (fineBondAt Y' h o i) e| ≤
      Cc * C * Real.exp (-(c.δ₂ * ((L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1))) := hfin
  have htri := abs_sub_le (chartedSlope a w₀ V b.1 e) (chartedSlope a w V b.1 e)
    (chartedSlope a w' V' (fineBondAt Y' h o i) e)
  rw [abs_sub_comm (chartedSlope a w₀ V b.1 e) (chartedSlope a w V b.1 e)] at htri
  refine htri.trans ((add_le_add hmvt hboxSlope).trans ?_)
  have hCes : 0 ≤ Ce * S := by positivity
  have hexp := Real.exp_pos (-(c.δ₂ * ((L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1)))
  nlinarith only [mul_nonneg hCes hexp.le, mul_nonneg (mul_pos hCc hC).le hθ]
end YangMills.Construction.ColdStepAtMirrorFrames
