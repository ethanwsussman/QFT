import YangMills.Polymers.Chains.SecondVariationOfTheWilsonActionProof
import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Chains.OneLeastFieldOfAColdTopProof
open scoped Quaternion Topology Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages.ColdInduction
lemma regular1024 {F : BlockFrame} {S : Finset F.Cell} {m : ℕ} (hm : 1024 ≤ m)
    (h : IsOrthantRegular S m) : IsOrthantRegular S 1024 := by
  intro z; obtain ⟨e,he,hr⟩ := h z
  exact ⟨e,he,fun q hq hd k hk hk' =>
    hr q hq (hd.trans hm) k hk (fun i => (hk' i).trans (by exact_mod_cast hm))⟩

end YangMills.Construction.BlockAverages.ColdInduction

namespace YangMills.Construction.BlockAverages.ColdFieldSecondVariation
variable {L t : ℕ} {side : Fin 4 → ℕ}
open ColdInduction in
theorem minimalAction_fieldBelow (hodd : Odd L) (a : ℝ) (S : Finset (frameAbove L t side).Cell)
    (j : ℕ) (hj : j ≤ t + 1) (W : (frameAbove L t side).GaugeField j) :
    minimalAction a S j W = minimalAction a (cellsBelow S) j (fieldBelow hj W) := by
  -- Transport a minimizing chain in each direction, preserving its entire cost.
  obtain ⟨X, hX, ex⟩ := MinimalChain.exists_chain_partialChainAction_eq a S j W
  obtain ⟨Y, hY, ey⟩ := MinimalChain.exists_chain_partialChainAction_eq a (cellsBelow S) j (fieldBelow hj W)
  have e : extendAbove X Y j = W := (fieldEquivBelow (L := L) (side := side) hj).injective
      ((chainBelow_apply (extendAbove X Y) hj).symm.trans ((extendAbove_apply X Y hj).trans hY))
  apply le_antisymm
  · have h := MinimalChain.minimalAction_le_partialChainAction a S (extendAbove X Y) j
    rwa [e, cost_extendAbove hodd a S hj X Y, ey] at h
  · have h := MinimalChain.minimalAction_le_partialChainAction a (cellsBelow S) (chainBelow X) j
    rwa [chainBelow_apply X hj, hX, ← cost_below hodd a S hj X, ex] at h
end YangMills.Construction.BlockAverages.ColdFieldSecondVariation
namespace YangMills.Construction.BlockAverages.ColdInduction
open ColdFieldSecondVariation
theorem actualBelow {L : ℕ} {a t r σ : ℝ} (ho : Odd L) (hL : 8192 ≤ L) (hσ : 0 < σ)
    (he : OnColdTopFields L σ fun F _ S _ V => value a t r S F.top V = minimalAction a S F.top V) (F : BlockFrame)
    (S : Finset F.Cell) (hF : F.blockSide = L) (ha : IsAdmissibleAmbient F) (hv : Vertex S) (W : F.GaugeField F.depth)
    (hc : IsCold S F.depth σ W) : value a t r S F.depth W = minimalAction a S F.depth W := by
  obtain ⟨M,n,side⟩ := F; change M = L at hF; subst M
  cases n with
  | zero => exact value_zero _ _ _ _ _
  | succ n =>
    change value a t r S (n+1) W = minimalAction a S (n+1) W
    rw [value_fieldBelow ho _ _ _ _ _ le_rfl,minimalAction_fieldBelow ho a _ _ le_rfl]
    exact he (frameBelow L n side) 1024 (cellsBelow S) rfl (isAdmissibleAmbient_below ho.pos ha)
      le_rfl (regularBelow ho hL S hv) σ _ hσ le_rfl (isCold_below ho S hc)
end YangMills.Construction.BlockAverages.ColdInduction
namespace YangMills.Construction.BlockAverages
open ColdInduction ColdFieldSecondVariation
namespace ChartFit
open LatticePaths LatticeFractionalIntegration WilsonSecondVariation
theorem path_jet (X : F.GaugeField F.depth) (u : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    {x : F.Site F.depth} {l : List PathStep} (g : ℍ[ℝ]) (hg : ‖g‖ = 1)
    {q : ℝ} (hq : 0 ≤ q) {Q : Finset (F.Site F.depth)} (hs : GaugeFixing.PathWithin Q x l)
    (hu : ∀ b : F.Site F.depth × Fin 4, b.1 ∈ Q → ‖u b.1 b.2‖ ≤ q) (hlen : (l.length : ℝ) ≤ 5 * F.blockSide) :
    let P := ((pathHolonomy X x l : UnitQuaternion) : ℍ[ℝ]) * g
    let f := fun τ : ℝ => ((pathHolonomy (expRotatedField (fun y i => τ • u y i) X) x l : UnitQuaternion) : ℍ[ℝ]) * g
    deriv f 0 = pathHolonomyVariation X u x l * P ∧ ‖deriv (deriv f) 0‖ ≤ (5 * F.blockSide * q) ^ 2 ∧
      ‖pathHolonomyVariation X u x l‖ ≤ 5 * F.blockSide * q ∧ (pathHolonomyVariation X u x l).re = 0 := by
  intro P f
  have hn : ((bondsAlongPath x l).map fun b => ‖u b.1 b.2‖).sum ≤ 5 * F.blockSide * q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlen hq); clear hlen P f
    induction l generalizing x with
    | nil => simp [bondsAlongPath]
    | cons st l ih =>
      simp only [bondsAlongPath, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm (_ * q) q]
      refine add_le_add (hu _ ?_) (ih hs.2); rcases st with ⟨k, b⟩
      cases b
      · simpa [sub_eq_add_neg, stepDisplacement] using hs.2.head_mem
      · exact hs.1
  obtain ⟨d, jet, -, h₂, h₁, hre⟩ := pathJet X u l x
  have h : TwoJet f P (pathHolonomyVariation X u x l * P) (d * P) := by
    simpa only [f, P, mul_zero, add_zero, zero_add, mul_assoc] using jet.mul (TwoJet.const g)
  rw [h.2.2.1, h.2.2.2, norm_mul, show ‖P‖ = 1 by simp only [P, norm_mul, hg, norm_coe_unitQuaternion, mul_one],
    mul_one]
  exact ⟨rfl, h₂.trans (pow_le_pow_left₀ ((norm_nonneg _).trans h₁) hn 2), h₁.trans hn, hre⟩

open NormedSpace ChartCoordinates VariationRates in
/-- A rotating support for the norm agrees with it at zero. The quadratic
term of this support supplies the square of the contour variation. -/
theorem fit_second_deriv_lower {m : ℝ → ℍ[ℝ]} {m0 m1 m2 cv : ℍ[ℝ]} {δ e B c : ℝ} (hm : TwoJet m m0 m1 m2)
    (hδ : ‖m0 - 1‖ ≤ δ) (hδ2 : δ ≤ 1 / 2) (hre : cv.re = 0) (hc : ‖cv‖ ≤ c) (he : ‖m1 - cv‖ ≤ e) (hB : ‖m2‖ ≤ B) :
    AnalyticAt ℝ (fun τ => ‖m τ‖ - (m τ).re) 0 ∧ ‖cv‖ ^ 2 - (2 * c * e + 5 * δ * c ^ 2 + 2 * δ * B) ≤
        deriv (deriv fun τ => ‖m τ‖ - (m τ).re) 0 := by
  let g : ℍ[ℝ] := ((polarUnit m0)⁻¹ : UnitQuaternion)
  have hg : ‖g‖ = 1 := norm_coe_unitQuaternion _
  have hg1 : ‖g - 1‖ ≤ 2 * δ := by
    unfold g; rw [norm_coe_inv_sub_one]
    exact (ChartOverTop.polarUnit_dist_le m0 1).trans (mul_le_mul_of_nonneg_left hδ zero_le_two)
  have hn : |‖m0‖ - 1| ≤ δ := by simpa using (abs_norm_sub_norm_le m0 1).trans hδ
  have hne : m 0 ≠ 0 := by rw [hm.2.1]; exact norm_pos_iff.mp (by linarith [(abs_le.mp hn).1])
  have hN : TwoJet (fun τ => ‖m τ‖) ‖m0‖ (deriv (fun τ => ‖m τ‖) 0) (deriv (deriv fun τ => ‖m τ‖) 0) :=
    ⟨RunningCouplingSlope.analyticAt_quat_norm hm.1 hne, congrArg norm hm.2.1, rfl, rfl⟩
  have hfit := hN.sub (hm.map_clm reCLM); refine ⟨hfit.1, ?_⟩
  have hgap := hN.sub (((expJet (-cv)).mul (hm.mul (TwoJet.const g))).map_clm reCLM)
  have lower := Calculus.second_deriv_nonneg_of_local_min hgap.1.contDiffAt (by
    refine Filter.Eventually.of_forall fun τ => ?_
    change ‖m 0‖ - (exp ((0 : ℝ) • -cv) * (m 0 * g)).re ≤ ‖m τ‖ - (exp (τ • -cv) * (m τ * g)).re
    have h0 : (m0 * g).re = ‖m0‖ := by
      unfold g; rw [ChartFits.re_mul_unit_inv, mul_inv_cancel]; simp
    rw [hm.2.1, zero_smul, exp_zero, one_mul, h0, sub_self, sub_nonneg]
    have hu : ‖exp (τ • -cv)‖ = 1 := norm_coe_unitQuaternion (expUnit (τ • -(⟨cv, hre⟩ : imaginaryQuaternions)))
    exact (le_abs_self _).trans ((quaternion_abs_re_le_norm _).trans (by rw [norm_mul, norm_mul, hg, hu, one_mul, mul_one])))
  rw [hgap.2.2.2] at lower; simp only [mul_zero, add_zero, zero_add, one_mul] at lower
  change 0 ≤ deriv (deriv fun τ => ‖m τ‖) 0 -
    ((-cv * -cv) * (m0 * g) + -cv * (m1 * g) + (-cv * (m1 * g) + m2 * g)).re at lower
  simp only [Quaternion.re_add] at lower
  have err : ‖m1 * g - cv‖ ≤ e + c * (2 * δ) := by
    rw [show m1 * g - cv = (m1 - cv) * g + cv * (g - 1) by noncomm_ring]
    exact norm_add_le_of_le (by rw [norm_mul, hg, mul_one]; exact he) (norm_mul_le_of_le hc hg1)
  have cross := (quaternion_abs_re_le_norm _).trans (norm_mul_le_of_le (show ‖-cv‖ ≤ c by rwa [norm_neg]) err)
  rw [mul_sub, Quaternion.re_sub, neg_mul cv cv, Quaternion.re_neg,
    LeastQuarticGauge.re_mul_self_of_re_eq_zero cv hre, neg_neg] at cross
  have accel := (quaternion_abs_re_le_norm _).trans (norm_mul_le_of_le hB hg1)
  rw [mul_sub, mul_one, Quaternion.re_sub] at accel
  have main := quaternion_abs_re_le_norm ((-cv * -cv) * (m0 * g))
  rw [norm_mul, norm_mul, norm_mul, hg, mul_one, norm_neg, ← sq ‖cv‖] at main
  have hterm := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 (sq_nonneg ‖cv‖)
  change _ ≤ deriv (deriv fun τ => ‖m τ‖ - reCLM (m τ)) 0
  rw [hfit.2.2.2]; change _ ≤ deriv (deriv fun τ => ‖m τ‖) 0 - m2.re
  linarith only [lower, (abs_le.mp main).1, (abs_le.mp cross).1, (abs_le.mp accel).1, hterm,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) ((norm_nonneg _).trans hδ)]

theorem blockFit_second_deriv (hodd : Odd F.blockSide) (hL : 1 ≤ F.blockSide) (hamb : IsAdmissibleAmbient F)
    {S : Finset F.Cell} {V : F.GaugeField F.top} {w dw v z : F.Site F.depth → Fin 4 → imaginaryQuaternions} {ρ K : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (10 * (F.blockSide : ℝ)))
    (hw : SupportedOnChords S w) (hv : SupportedOnChords S v) (hwb : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ)
    (hK : 0 < K) (hmotion : ChartSecondVariation.ChartMotion V w dw v z)
    (hz : ∀ b : F.Site F.depth × Fin 4, ‖z b.1 b.2‖ ≤ 4 * K * ‖v b.1 b.2‖ ^ 2) (c : F.Cell × Fin 4) :
    AnalyticAt ℝ (fun τ : ℝ => blockFit (chartedField (chartLineShift w dw τ) V) V c) 0 ∧
      ‖bondContourVariation (chartedField w V) v c‖ ^ 2 -
          (1125 * (F.blockSide : ℝ) ^ 3 + 200 * (F.blockSide : ℝ) ^ (2 : ℕ) * K) * ρ * chordSqNormOnPair S c.1 (c.1 + unitStep F.top c.2) v ≤
        deriv (deriv fun τ : ℝ => blockFit (chartedField (chartLineShift w dw τ) V) V c) 0 := by
  obtain ⟨y, i⟩ := c; simp only []
  set Q : ℝ := chordSqNormOnPair S y (y + unitStep F.top i) v with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact Finset.sum_nonneg fun _ _ => by positivity
  set q : ℝ := Real.sqrt Q with hqdef; have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqQ : q ^ 2 = Q := Real.sq_sqrt hQ0
  have hb (b : F.Site F.depth × Fin 4) (hcell : (enclosingCell b.1 = y ∨ enclosingCell b.1 = y + unitStep F.top i)) :
      ‖v b.1 b.2‖ ≤ q := by
    by_cases hbc : b ∈ chordBonds S
    · suffices h1 : ‖v b.1 b.2‖ ^ 2 ≤ Q from (le_abs_self _).trans (Real.abs_le_sqrt h1)
      · rw [hQ]
        exact Finset.single_le_sum (f := fun b : F.Site F.depth × Fin 4 => ‖v b.1 b.2‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_filter.2 ⟨hbc, hcell⟩)
    · rw [hv b hbc, norm_zero]; exact hq
  set g : ℍ[ℝ] := (((V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) with hg; have ng : ‖g‖ = 1 := norm_coe_unitQuaternion _
  set a : Lattice4 → Equiv.Perm (Fin 4) → ℝ → ℍ[ℝ] := fun h π τ =>
    ((pathHolonomy (chartedField (chartLineShift w dw τ) V) (refineSite y) (bondContour F.blockSide h π i) :
      UnitQuaternion) : ℍ[ℝ]) * g with ha
  set hv : Lattice4 → Equiv.Perm (Fin 4) → ℍ[ℝ] := fun h π =>
    pathHolonomyVariation (chartedField w V) v (refineSite y) (bondContour F.blockSide h π i) with hhv
  have key (h : Lattice4) (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    AnalyticAt ℝ (a h π) 0 ∧ ‖a h π 0 - 1‖ ≤ 5 * F.blockSide * ρ ∧ ‖deriv (a h π) 0 - hv h π‖ ≤
    25 * (F.blockSide : ℝ) ^ 2 * ρ * q ∧ ‖deriv (deriv (a h π)) 0‖ ≤ 25 * (F.blockSide : ℝ) ^ 2 *
    q ^ 2 + 20 * F.blockSide * K * q ^ 2 ∧ ‖hv h π‖ ≤ 5 * F.blockSide * q ∧ (hv h π).re = 0 := by
    have hzero : chartLineShift w dw 0 = w := by funext x i; simp [chartLineShift]
    simp only [ha, hhv, hzero]
    set l := bondContour F.blockSide h π i with hl
    have hlen : (l.length : ℝ) ≤ 5 * F.blockSide := by exact_mod_cast length_bondContour_le π i hL hh
    let x := refineSite (j := F.depth) y
    obtain ⟨ha, hD, hDD⟩ := hmotion (fun X => ((pathHolonomy X x l : UnitQuaternion) : ℍ[ℝ]) * g)
      (fun c => ((ColdStepAtMirrorFrames.leftTranslate_analytic c (chartedField w V)).analyticAt_path l x).mul analyticAt_const)
    have hs := LumpContours.BlockLevels.gaugePathWithin_bondContour F.depth (Nat.lt_succ_self _)
      hodd (y, i) h (LumpContours.BlockLevels.withinBlock_of_mem_centredCube hh) π
    have bound (b : F.Site F.depth × Fin 4) (hb' : b.1 ∈ LumpContours.sitesBelow F.depth y ∪
        LumpContours.sitesBelow F.depth (y + unitStep F.top i)) : ‖v b.1 b.2‖ ≤ q := by
      exact hb b (enclosingCell_along_contour hodd hb')
    obtain ⟨dv, d2v, nv, rv⟩ := path_jet (chartedField w V) v g ng hq hs bound hlen
    obtain ⟨dz, -, nz, -⟩ := path_jet (chartedField w V) z g ng (q := 4 * K * q ^ 2) (by positivity)
      hs (fun b hcell => (hz b).trans (by gcongr; exact bound b hcell)) hlen
    have hp := bondContour_near hodd (ChartFloor.add_unitStep_ne hamb) V hρ0 (fun b _ => bound_total hw hρ0 hwb b) y i π hh
    refine ⟨ha, hp, ?_, ?_, nv, rv⟩
    · rw [hD, dv, ← mul_sub_one, norm_mul]
      exact (mul_le_mul nv hp (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [hDD, dz]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ng, norm_coe_unitQuaternion, one_mul, mul_one]
      exact (add_le_add d2v nz).trans_eq (by ring)
  set κ : ℝ := 1 / (24 * (F.blockSide : ℝ) ^ 4) with hκ
  set m : ℝ → ℍ[ℝ] := fun τ => κ • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4), a h π τ with hm
  have ja (h) (hh : h ∈ centredCube F.blockSide) (π) :
      TwoJet (a h π) (a h π 0) (deriv (a h π) 0) (deriv (deriv (a h π)) 0) := ⟨(key h hh π).1, rfl, rfl, rfl⟩
  have jm := (TwoJet.sum (centredCube F.blockSide) fun h hh =>
    TwoJet.sum Finset.univ fun π _ => ja h hh π).smul κ
  have hδ := NearBlockMean.norm_mean_sub_const_le hodd (fun h π => a h π 0) 1 fun h hh π => (key h hh π).2.1
  have hc : ‖bondContourVariation (chartedField w V) v (y, i)‖ ≤ 5 * F.blockSide * q :=
    NearBlockMean.norm_mean_le_const hodd (f := hv) fun h hh π => (key h hh π).2.2.2.2.1
  have hre : (bondContourVariation (chartedField w V) v (y, i)).re = 0 := by
    change κ * ChartCoordinates.reCLM (∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4), hv h π) = 0
    simp only [map_sum]; refine mul_eq_zero_of_right κ (Finset.sum_eq_zero fun h hh => ?_)
    exact Finset.sum_eq_zero fun π _ => (key h hh π).2.2.2.2.2
  have he := NearBlockMean.norm_mean_sub_le hodd (fun h π => deriv (a h π) 0) hv fun h hh π => (key h hh π).2.2.1
  have hB := NearBlockMean.norm_mean_le_const hodd (f := fun h π => deriv (deriv (a h π)) 0)
    fun h hh π => (key h hh π).2.2.2.1
  obtain ⟨r1, r2⟩ := fit_second_deriv_lower (m := m) jm hδ (by rw [le_div_iff₀ (by positivity)] at hρ; linarith) hre hc he hB
  have hfit : (fun τ : ℝ => blockFit (chartedField (chartLineShift w dw τ) V) V (y, i)) =
      fun τ => ‖m τ‖ - (m τ).re := funext fun τ => by
    have e : BlockAverages.contourAverage (chartedField (chartLineShift w dw τ) V) (y, i) * g = m τ := by
      simp only [BlockAverages.contourAverage, hm, ha, smul_mul_assoc, Finset.sum_mul]; rfl
    rw [blockFit, ← e, norm_mul, ng, mul_one]
  rw [hfit, ← hqQ]; exact ⟨r1, le_trans (le_of_eq (by ring)) r2⟩
end ChartFit
namespace HessianLowerBound
open ColdStepAtMirrorFrames.CellEnergyKernels in
theorem sum_chordSqNormOnPair_le (S : Finset F.Cell) (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) :
    ∑ c ∈ innerBonds S F.top, chordSqNormOnPair S c.1 (c.1 + unitStep F.top c.2) dw ≤ 8 * chordSqNorm S dw := by
  -- Each chord can contribute only at the eight top bonds incident to its cell.
  have h := LumpContours.BlockLevels.sum_sum_le_mul_sum_of_card_le (innerBonds S F.top)
    (fun c => (chordBonds S).filter fun b =>
      enclosingCell b.1 = c.1 ∨ enclosingCell b.1 = c.1 + unitStep F.top c.2)
    (chordBonds S) (fun b => ‖dw b.1 b.2‖ ^ 2) (fun _ => sq_nonneg _) 8
    (fun _ _ => Finset.filter_subset _ _) (fun b _ => by
      refine le_trans (Finset.card_le_card ?_) (card_bondsAtCell_le (enclosingCell b.1))
      exact @fun c hc => mem_bondsAtCell (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2)
  simpa only [chordSqNormOnPair, chordSqNorm, Nat.cast_ofNat] using h
end HessianLowerBound

theorem priorFloor (hA : FieldStatement) (hC : ExpShiftCurve) : PriorFloor := by
  intro a ha; obtain ⟨c, θ, del, Ca, hc, hθ, hθ8, hd, hd8, hCa, L₁, hA'⟩ := hA a ha
  obtain ⟨B, ρc, hB, hρc, hcurve⟩ := hC
  refine ⟨θ, del, Ca, hθ, hθ8, hd, hd8, hCa, L₁, fun L hL g1 => ?_⟩
  obtain ⟨CL, D, σ1, hCL, hD, hσ1, h1⟩ := hA' L hL g1
  let ρ1 := min ρc (1 / (2 * B)); have hρ1 : 0 < ρ1 := lt_min hρc (by positivity)
  let C1 := D * (1 + 4 * B); have hLr : (0 : ℝ) < L := by exact_mod_cast hL.pos
  let C2 := 1125 * (L : ℝ) ^ 3 + 200 * (L : ℝ) ^ 2 * B; let ρ2 := 1 / (10 * (L : ℝ))
  have hρ2 : 0 < ρ2 := by unfold ρ2; positivity
  let lam2 := (ChartFloor.floorConstant ((centredCube L).card) L)⁻¹
  have hfpos := ChartFloor.floorConstant_pos (N := ((centredCube L).card : ℝ)) (L := (L : ℝ)) (by positivity) hLr.le
  have hlam2 : 0 < lam2 := inv_pos.mpr hfpos
  set A0 : ℝ := min c a with hA0; have hA0pos : 0 < A0 := lt_min hc ha
  set K : ℝ := A0 + C1 + 8 * a * C2 with hK
  have hKpos : 0 < K := by unfold K C1 C2; positivity
  set t : ℝ := min (min ρ1 (min ρ2 (1 / 4))) (min σ1 (A0 * lam2 / (2 * K))) with ht
  have htpos : 0 < t := lt_min (lt_min hρ1 (lt_min hρ2 (by norm_num))) (lt_min hσ1 (by positivity))
  obtain ⟨⟨t1, t2, t3⟩, u1, u4⟩ :=
    (le_min_iff.mp (le_rfl : t ≤ t)).imp (fun h => (le_min_iff.mp h).imp id le_min_iff.mp) le_min_iff.mp
  refine ⟨CL, A0 * lam2 / 8, t, hCL, by positivity, htpos, ?_⟩
  intro s r ρ hs hst hρ F S hFL hamb hv hPrev V hcold w dw hw hdw hwρ hcw; have hst' : s ≤ t := by linarith
  have hwb : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ t := fun b hb => (hwρ b hb).trans hρ
  obtain ⟨hAn, hFl⟩ := h1 s r hs (hst'.trans u1) F S hFL hamb hv hPrev _ hcw
  obtain ⟨hb, ht2⟩ := le_min_iff.mp t1
  obtain ⟨v, z, hv', hz, hzv, hd, hm⟩ := ChartSecondVariation.exists_chartMotion B t hB
    (by rw [le_div_iff₀ (by positivity)] at ht2; linarith)
    S V w dw hdw hwb (fun b he => hcurve _ _ ((hwb b he).trans hb))
  obtain ⟨an1, -, b0⟩ := hm (value a s r S F.depth) hAn
  have b1 : c * ∑ p ∈ innerPlaquettes S F.depth, ‖variationCurl (chartedField w V) v p‖ ^ 2 - C1 * t * chordSqNorm S v ≤
      deriv (deriv fun τ : ℝ => value a s r S F.depth (chartedField (chartLineShift w dw τ) V)) 0 := by
    rw [b0]; have hsub : chordBonds S ⊆ innerBonds S F.depth := Finset.filter_subset _ _
    have h2 := (hFl v fun b h => hv' b fun hh => h (hsub hh)).1
    have h1 := (abs_le.mp (hFl z fun b h => hz b fun hh => h (hsub hh)).2).1
    rw [← Finset.sum_subset hsub (fun b _ h => by rw [hv' b h]; simp)] at h2
    rw [← Finset.sum_subset hsub (fun b _ h => by rw [hz b h]; simp)] at h1
    have hbz : ∑ b ∈ chordBonds S, ‖z b.1 b.2‖ ≤ 4 * B * chordSqNorm S v := by
      rw [chordSqNorm, Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => hzv b
    have hn : 0 ≤ chordSqNorm S v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1' := mul_le_mul_of_nonneg_left hbz (show 0 ≤ D * s by positivity)
    have hst'' := mul_le_mul_of_nonneg_right hst' (show 0 ≤ C1 * chordSqNorm S v by unfold C1; positivity)
    unfold C1 chordSqNorm at *
    linarith
  subst hFL; have f2 := ChartFit.blockFit_second_deriv hL hL.pos hamb htpos.le t2 hw hv' hwb hB hm hzv
  refine ⟨an1.add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun b hb => (f2 b).1)), ?_⟩; unfold energy
  rw [HessianLowerBound.deriv_deriv_add_const_mul_sum (innerBonds S (F.depth + 1)) _
    (fun c τ => blockFit (chartedField (chartLineShift w dw τ) V) V c) a an1 (fun c hc => (f2 c).1)]
  set Q : ℝ := chordSqNorm S v with hQdef; have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  set Pc : ℝ := ∑ p ∈ innerPlaquettes S F.depth, ‖variationCurl (chartedField w V) v p‖ ^ 2 with hPc
  set Cc : ℝ := ∑ c ∈ innerBonds S F.top, ‖bondContourVariation (chartedField w V) v c‖ ^ 2 with hCc
  have hPc0 : 0 ≤ Pc := Finset.sum_nonneg fun _ _ => by positivity
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => by positivity
  have sum2 : Cc - C2 * t * (8 * Q) ≤ ∑ c ∈ innerBonds S (F.depth + 1),
        deriv (deriv fun τ : ℝ => blockFit (chartedField (chartLineShift w dw τ) V) V c) 0 := by
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (HessianLowerBound.sum_chordSqNormOnPair_le S v) (by positivity : 0 ≤ C2 * t)) Cc).trans ?_
    rw [hCc, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun c hc => (f2 c).2
  have hsplit : A0 * (Pc + Cc) ≤ c * Pc + a * Cc := by
    linarith [(mul_le_mul_of_nonneg_right (min_le_left _ _) hPc0 : A0 * Pc ≤ c * Pc),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hCc0 : A0 * Cc ≤ a * Cc)]
  have hbase : lam2 * Q ≤ Pc + Cc + t ^ 2 * Q := by
    unfold lam2; rw [inv_mul_le_iff₀ hfpos]
    have data : ChartFloor.FloorHypotheses S w v t := ⟨hamb, hL, htpos.le, hv', hwb⟩
    exact (ChartFloor.chordSqNorm_le_floor V data).trans (le_of_eq (by
      rw [hQdef, hPc, hCc]
      ring))
  have hlow : A0 * (lam2 * Q - t * Q) ≤ A0 * (Pc + Cc) := by
    have ht1 : t ^ 2 ≤ t := by nlinarith only [t3, htpos]
    exact mul_le_mul_of_nonneg_left (by linarith only [hbase, mul_le_mul_of_nonneg_right ht1 hQ0]) hA0pos.le
  have ha2 := mul_le_mul_of_nonneg_left sum2 ha.le
  have hfin : (A0 * lam2 / 2) * Q ≤ A0 * lam2 * Q - t * K * Q := by
    rw [le_div_iff₀ (by positivity)] at u4; linarith only [mul_le_mul_of_nonneg_right u4 hQ0]
  have htrans := mul_le_mul_of_nonneg_left hd (show 0 ≤ A0 * lam2 / 8 by positivity)
  change A0 * lam2 / 8 * chordSqNorm S dw ≤ _
  rw [hK] at hfin; linarith only [htrans, hfin, hlow, hsplit, b1, ha2]
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockAverages.ColdInduction
def Optimal (a t r : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (X : F.FieldChain) : Prop :=
  value a t r S F.top V = minimalAction a S F.top V ∧ IsMinimalChain a S V X ∧
    ∀ Y, IsMinimalChain a S V Y → EqualTerms S F.top X Y ∧ ∃ γ : F.Site F.depth → UnitQuaternion,
    (∀ z ∈ S, γ (cellCentre F.depth z) = 1) ∧ AgreeOnBonds S F.depth (Y F.depth) (gaugeTransform γ (X F.depth))

def Unrestricted : Prop := ∀ a θ δ Ca : ℝ, 0 < a → 0 < θ → θ ≤ 1/8 → 0 < δ → δ ≤ 1/8 → 0 < Ca →
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ CL : ℝ, 0 < CL → ∃ t r ρ κ σ : ℝ, 0 < σ ∧ 0 < t ∧ 0 < ρ ∧ 0 < κ ∧
      (∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → Vertex S →
        ∀ V, IsCold S F.top (16*t) V → Floor a t r ρ κ S V) ∧
      OnSmallRotationsOfColdTops L σ fun F _ S z V v => ∀ U,
        IsCriticalChainOverTop a θ δ Ca CL z S V (rotatedField v V) U → ∃ Γ : F.SiteGauge, Γ F.top = (fun _ => 1) ∧
            (∀ j, j < F.top → ∀ p, Γ j (refineSite p) = Γ (j+1) p * chartGauge (referenceFieldChain S V) U (j+1) p) ∧
            IsCold S F.depth (z/32) (chartField (referenceFieldChain S V) U F.depth) ∧
            Optimal a t r S (rotatedField v V)
              (gaugedChainFields (chartChain (referenceFieldChain S V) U (rotatedField v V)) Γ)

/-- The same lifted chain computes the energy, all cell shares and the minimizing coordinates.
Keeping the top rotated throughout also gives the cold minimizer by taking the rotation zero. -/
theorem minimizerEqCriticalChainChart (h : Unrestricted) : minimizerEqCriticalChainChartStatement := by
  intro a θ δ Ca ha hθ hθ8 hδ hδ8 hCa
  obtain ⟨L₀,h⟩ := h a θ δ Ca ha hθ hθ8 hδ hδ8 hCa; refine ⟨L₀,fun L ho hl CL ρ hCL hρ hρ1 => ?_⟩
  obtain ⟨_,_,_,_,σ,hσ,_,_,_,_,h⟩ := h L ho hl CL hCL
  let N := NearTopCoordinates.factor L * (CL + 1)
  have hN : 0 < N := by unfold N NearTopCoordinates.factor; positivity
  refine ⟨min σ (ρ / N), N, by positivity, hN, fun F m S he hf hm hr s V v hs hsσ hc hv U hu => ?_⟩
  obtain ⟨hs1, hs4⟩ := le_min_iff.mp hsσ; have hNs : N * s ≤ ρ := (le_div_iff₀' hN).mp hs4
  have odd : Odd F.blockSide := he.symm ▸ ho
  obtain ⟨Γ,hΓ,hg,hcold,_,hmin,hall⟩ := h F m S he hf hm hr s V v hs hs1 hc hv U hu
  have hleast : minimalAction a S F.top (rotatedField v V) =
      chartAction a S (referenceFieldChain S V) U (rotatedField v V) := by
    rw [chartAction, ← cost_lift a S _ _ Γ hg]
    obtain ⟨Y,hy,heq⟩ := (minimalChainExistence F a S ha.le).2.2.2 (rotatedField v V)
    exact heq.symm.trans (le_antisymm (hy.2 _ hmin.1) (hmin.2 _ hy.1))
  let R := referenceFieldChain S V; let V' := rotatedField v V
  let Xf := chartField R U F.depth; let k := chartGauge R U F.top
  let γ := ChartOverTop.treeGauge k Xf
  have hcent (z) : γ (cellCentre F.depth z) = k z := ChartOverTop.treeGauge_cellCentre odd k Xf z
  have hj : F.depth < F.top := Nat.lt_succ_self _
  obtain ⟨w,hsup,hb,hsame⟩ := ChartOverTop.chartOfTopBounds (S := S) (r := (CL + 1) * s)
    hf odd (by positivity) V' Xf k
    (fun p hp => (hcold p hp).le.trans (by nlinarith))
    (fun b hb => by
      have hfit := hu.bounds.misfit_le F.depth hj b hb
      rw [chartBondMisfit, ChartOverTop.chartChain_depth, ChartOverTop.chartChain_top] at hfit
      exact hfit.trans (by nlinarith))
  rw [he, ← mul_assoc] at hb
  have hgz (z) : Γ F.depth (cellCentre F.depth z) = k z := by
    have h := hg F.depth hj z; rwa [GaugeFixing.refineSite_eq_cellCentre, hΓ, one_mul] at h
  have hw (W : F.GaugeField F.depth) :
      blockEnergy a S F.depth (chartedField w V') V' ≤ blockEnergy a S F.depth W V' := by
    let X := gaugedChainFields (chartChain R U V') Γ
    have hdepth : X F.depth = gaugeTransform (Γ F.depth) Xf := by
      simp only [X, gaugedChainFields, ChartOverTop.chartChain_depth, Xf]
    have hagree : ChartCoordinates.GaugeAgreeOnBonds S F.depth (chartedField w V') (gaugeTransform γ Xf) :=
      fun x i hx hx' => hsame (x, i) (ChartCoordinates.mem_innerBonds hx hx')
    have hfit (b) (hb : b ∈ innerBonds S F.top) :
        blockFit (chartedField w V') V' b = blockFit (X F.depth) (X F.top) b := by
      rw [hdepth, show X F.top = V' from lifted_top hΓ]; unfold blockFit
      rw [ChartCoordinates.contourAverage_congr odd le_rfl hagree hb]
      simp only [GaugeCovariance.contourAverage_gaugeTransform _ hj, GaugeFixing.refineSite_eq_cellCentre, hgz, hcent]
    obtain ⟨_,heq,hm⟩ := MinimalChain.exists_blockEnergy_eq_minimalAction a S F.depth V'
    refine le_trans ?_ (hm W); rw [heq, hleast, chartAction, ← cost_lift a S _ _ Γ hg, cost_succ, blockEnergy]
    refine add_le_add ?_ (le_of_eq (congrArg (a * ·) (Finset.sum_congr rfl hfit)))
    have hlow := MinimalChain.minimalAction_le_partialChainAction a S X F.depth
    rw [hdepth, GaugeFixing.minimalAction_gaugeTransform gaugeCovarianceStatement_holds odd.pos a S _ hj.le] at hlow
    rw [ChartOverTop.minimalAction_congr a S F.depth _ _ hsame,
      GaugeFixing.minimalAction_gaugeTransform gaugeCovarianceStatement_holds odd.pos a S _ hj.le]
    exact hlow
  have hone : HasColdMinimizer a ρ N s S (rotatedField v V) := by
    refine ⟨w, ⟨hsup, fun b hb' => (hb b hb').trans (le_min hNs le_rfl), hw⟩, ?_, @fun W hW => ?_⟩
    · exact fun p hp => (pinnedCold hsame hcold p hp).trans_le (by linarith)
    · obtain ⟨Z,hz,ht⟩ := MinimalChain.exists_chain_partialChainAction_eq a S F.depth W
      obtain ⟨g,hg₀,hg'⟩ := (hall _ (MinimalChain.extend_minimizer a S (rotatedField v V) W hW Z hz ht.le)).2
      rw [Function.update_of_ne (show F.depth ≠ F.top from Nat.ne_of_lt (Nat.lt_succ_self _)),
        hz,gaugedChainFields,ChartOverTop.chartChain_depth] at hg'
      refine ⟨fun x => if enclosingCell x ∈ S then g x * Γ F.depth x * (γ x)⁻¹ else 1,
        fun z => ?_, fun b hb' => ?_⟩
      · dsimp only; rw [GaugeChangeDensity.enclosingCell_cellCentre odd]
        split
        · rename_i hz
          rw [hg₀ z hz, one_mul, hgz, hcent, mul_inv_cancel]
        · rfl
      · have m1 := BlockLines.enclosingCell_mem odd (ChartCoordinates.innerBonds_ends hb').1
        have h1 := hg' b hb'
        have h2 := hsame b hb'; simp only [gaugeTransform] at h1 h2 ⊢
        simp only [m1,(BlockLines.enclosingCell_mem odd (ChartCoordinates.innerBonds_ends hb').2),if_true]; rw [h1,h2]
        unfold γ Xf R; group
  refine ⟨hleast, @fun X hx Y => ?_, hone, fun b hb' => ?_⟩
  · have ht := (hall X hx).1
    unfold cellShare localCellShare gaugedCellShare; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p hp => ?_; rw [← ht.1 p hp,gaugedChainFields,re_plaquette_gauge]
    · refine congrArg (a * ·) (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun b hb => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [← ht.2 i hi' b hb,gaugedChainFields,gaugedChainFields,liftFit hi' (hg i hi')]
  · have hw' : IsMinimizingChart a S (rotatedField v V) ρ w := ⟨hsup, fun e he => (hb e he).trans hNs, hw⟩
    have hπ : ρ < Real.pi := by linarith [Real.pi_gt_three]
    have eq := (TopLevelSites.minimizingCoordinates_cold odd hπ le_rfl hone).2.2 w hw'
    rw [minimizingBondCoordinate, ← eq]; refine ⟨?_, hb b hb'⟩
    unfold bondChartCoord; rw [← ChartOverTop.expUnit_eq_gaugedBondElement hsame hb']
    exact (GaugeFixing.minimalLog_expUnit _ (((hb b hb').trans hNs).trans_lt hπ)).symm

open NearTopCoordinates

theorem parameters {L : ℕ} (hodd : Odd L) {M u : ℝ} (hM : 0 < M) (hu : 0 < u) : ∃ t r ρ : ℝ, 0 < t ∧ t ≤ r ∧ t ≤
    (L:ℝ)^(-2:ℤ) ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ factor L * r ≤ ρ ∧ 1000 * ρ ^ 2 ≤ t ∧ 16 * t ≤ u ∧ 2 * M * t ≤ r ∧ ρ ≤ u := by
  let A := 2*M+1; let K := factor L * A
  have hK : 0 < K := by unfold K factor; positivity
  have hL := hodd.pos
  let t := min (u / 16) (min ((L:ℝ)^(-2:ℤ)) (min (min (1/4) u / K) (1/(1000*K^2))))
  have ht : 0 < t := by unfold t; positivity
  have hs : t ≤ u / 16 := min_le_left _ _
  have h2 : t ≤ (L:ℝ)^(-2:ℤ) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : K*t ≤ min (1/4) u :=
    (le_div_iff₀' hK).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : t * (1000 * K^2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t,A*t,K*t,ht,?_, h2, by positivity, le_of_le_min_left h3, ?_, ?_, by linarith, ?_, le_of_le_min_right h3⟩
  · exact le_mul_of_one_le_left ht.le (by unfold A; linarith)
  · rw [← mul_assoc]
  · nlinarith only [mul_le_mul_of_nonneg_right h4 ht.le]
  · exact mul_le_mul_of_nonneg_right (by unfold A; linarith) ht.le

theorem optimal_of_safe {a t r : ℝ} (S : Finset F.Cell) (X : F.FieldChain) (hl : IsLeast a t r S F.top X)
    (hs : ∀ Y : F.FieldChain, Y F.top = X F.top → cost a S F.top Y ≤ cost a S F.top X → Safe t r S F.top Y) :
    Optimal a t r S (X F.top) X := by
  have hm : IsMinimalChain a S (X F.top) X := by
    refine ⟨rfl, fun Y hy => ?_⟩; by_cases h : cost a S F.top Y ≤ cost a S F.top X
    · have hh := value_le_cost (a := a) (hs Y hy h); rwa [hy,hl.1] at hh
    exact (lt_of_not_ge h).le
  have he := MinimalChain.cost_eq_of_minimizing (a := a) (S := S) (j := F.top) (X := X) rfl hm.2
  refine ⟨hl.1.trans he, hm, fun Y hY => ?_⟩
  obtain ⟨ht, hg⟩ := hl.2 Y hY.1 (hs Y hY.1 (hY.2 X rfl)) (hY.2 X rfl)
  obtain ⟨γ,hc,hb⟩ := hg F.depth rfl; refine ⟨ht,γ,fun z hz => ?_,hb⟩
  simpa only [← GaugeFixing.refineSite_eq_cellCentre] using hc z (mem_sitesOfCells_top.mpr hz)

open AnalyticCellShares
-- The same safety margin controls lifting and comparison after deleting cells.
-- Use the restricted minimizer on the full set and the cut floor on each retained set.
theorem unrestricted (hf : CompleteFloor) (hc : ChildValueEstimate) (hco : LumpContours.ChainCoercivity)
    (hWG : weightedLevelGapsStatement) (hB : referenceBoundsStatement) : Unrestricted := by
  intro a θ d Ca ha hθ hθ8 hd hd8 hCa; obtain ⟨L₁,h₁⟩ := hf a ha
  obtain ⟨L₂,h₂⟩ := criticalSafe hWG hB a θ d Ca ha hθ hθ8 hd hd8 hCa
  obtain ⟨L₃,h₃⟩ := hc a ha; obtain ⟨c,hc,L₄,hdel⟩ := deletion_vertex hco a ha
  refine ⟨L₁+L₂+L₃+L₄+8192,fun L ho hge CL hCL => ?_⟩; have hL : 8192 ≤ L := by omega
  obtain ⟨M,κ,u,hmp,hκ,hu,hfloor⟩ := h₁ L ho (by omega)
  obtain ⟨t,r,ρ,ht,htr,htL,hρ,hρ',hfac,hquad,hu',hMt,hρu⟩ := parameters ho hmp hu
  have hfl := hfloor t r ρ ht hu' hMt hρu
  have hres := restricted (a := a) ho hL ht hρ hρ' hquad hκ
    (fun F S he hamb V => coordinates hamb (he.symm ▸ ho) V S t r ρ (ht.le.trans htr) htr (by rw [he]; exact hfac)) hfl
  have hprior (n) : Prior L n a t r := fun F S he hamb hreg _ => hres F S he hamb (vertex_of_regular hreg)
  have hfloor' (F : BlockFrame) (S : Finset F.Cell) (he : F.blockSide=L) (hamb : IsAdmissibleAmbient F)
      (hv : Vertex S) := hfl F S he hamb hv (hprior _)
  obtain ⟨C,σ,hC,hσ,hvalues⟩ := h₃ L ho (by omega) t r ht htr htL hres
  obtain ⟨δ,hδ,hcompare⟩ := energy_compare (t:=t) (r:=r) (ε:=c*t^2/2) ho ha hC hσ hρ hκ (by positivity) hρ' hquad
  have hfac0 : 0 < factor L := by unfold factor; positivity
  let s := min (min (t/8) δ) (min δ ρ / factor L)
  have hs : 0 < s := by unfold s; positivity
  have hs8 : s ≤ t/8 := (min_le_left _ _).trans (min_le_left _ _)
  have hsd : s ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hsρ : factor L * s ≤ min δ ρ := (le_div_iff₀' hfac0).mp (min_le_right _ _)
  obtain ⟨τ,hτ,hcrit⟩ := h₂ L ho (by omega) CL hCL
  refine ⟨t,r,ρ,κ,min τ (min s (s/CL)), by positivity,ht,hρ,hκ,hfloor',?_⟩
  intro F m S hFL hamb hm hr z V v hz hz' hV hv U hU
  obtain ⟨hzτ,hzs,hzM⟩ := (le_min_iff.mp hz').imp id le_min_iff.mp
  obtain ⟨Γ,hΓ,hk,hX,hstat⟩ := hcrit F m S hFL hamb hm hr z V hz hzτ hV _ U hU; refine ⟨Γ,hΓ,hk,?_,?_⟩
  · intro p hp; have h := (hX F.depth (Nat.lt_succ_self _)).1 p hp
    rwa [gaugedChainFields, GaugeFixing.plaquetteDefect_gaugeTransform, ChartOverTop.chartChain_depth] at h
  let X := gaugedChainFields (chartChain (referenceFieldChain S V) U (rotatedField v V)) Γ
  have hXT : X F.top = rotatedField v V := lifted_top hΓ
  have htop : IsCold S F.top (16*t) (X F.top) :=
    hXT.symm ▸ fun p hp => (rotationCold hz hV hv p hp).trans_le (by linarith)
  have hreg := regular1024 hm hr; have hverS := vertex_of_regular hreg
  have hx : Safe s s S F.top X := hX.enlarge (by linarith) (by positivity) ((le_div_iff₀' hCL).mp hzM)
  have hX' : Safe (t/8) r S F.top X := hx.enlarge hs8 hs.le (by linarith)
  have hleast := leastDepth ho hL ht S hFL hamb hverS (hprior _) X hX' hstat
  change Optimal a t r S (rotatedField v V) X
  refine hXT ▸ optimal_of_safe S X (hres F S hFL hamb hverS X hX' htop hstat) fun Y hY hcost => ?_
  by_contra hbad
  obtain ⟨T,hsub,hne,hver,hy,hpay⟩ := hdel L ho (by omega) F S hFL hamb hreg t r Y ht htr htL hbad
  have hodd : Odd F.blockSide := hFL.symm ▸ ho
  have hj : F.depth < F.top := Nat.lt_succ_self _
  obtain ⟨w,γ,hw,hbw,hγ,he⟩ := coordinates hamb hodd (X F.top) S s s (min δ ρ) hs.le le_rfl
    (by rw [hFL]; exact hsρ) _ (hx _ hj).1 (hx _ hj).2
  obtain ⟨u,β,hu,hbu,hβ,hy'⟩ := coordinates hamb hodd (X F.top) T t r ρ (ht.le.trans htr) htr
    (by rw [hFL]; exact hfac) _ (hy _ hj).1 (by rw [← hY]; exact (hy _ hj).2)
  have hcy := pinnedCold he (hx _ hj).1; have hcu := pinnedCold hy' (hy _ hj).1
  have hcur := hfloor' F S hFL hamb hverS (X F.top) htop
  have hcut := hfloor' F T hFL hamb hver (X F.top) (fun p hp => htop p
    (LumpContours.BlockLevels.cutPlaquettes_mono (BlockLines.sitesOfCells_mono hsub _) hp))
  have heq : energy a t r S (X F.top) w = cost a S F.top X := by rw [energy_eq hodd _ _ _ hγ he,hleast.1,cost_succ]
  have hcmp := hcompare F S T (X F.top) w u hFL hamb hsub hw hu
    (fun b hb => (hbw b hb).trans (min_le_left _ _)) hbu (fun p hp => (hcy p hp).trans_le hsd) hcu hcut hcur
    (fun d hd => stationary_energy (t := t) hodd (hX'.weaken (by linarith) hj.le) hstat hγ he heq d
      (hcur _ _ hw hd (fun b hb => (hbw b hb).trans (min_le_right _ _))
        (fun p hp => (hcy p hp).trans_le (hs8.trans (by linarith)))).1)
    (hvalues F S T hFL hamb hreg hver hsub)
  have hu' := energy_le (a := a) hodd (hy.weaken le_rfl hj.le) (w:=u) hβ (by rw [hY]; exact hy')
  rw [hY] at hu'
  rw [heq] at hcmp
  have hn : 0 < ((S \ T).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      (Finset.sdiff_nonempty.mpr (show ¬ S ⊆ T from fun h => hne (Finset.Subset.antisymm hsub h)))
  change cost a T F.top Y + c * t ^ 2 * ((S \ T).card : ℝ) ≤ cost a S F.top Y at hpay
  linarith only [hpay, hcost,hu',hcmp,show 0 < c * t^2 * ((S \ T).card : ℝ) by positivity]

open ColdFieldSecondVariation in
theorem actualFloor (h : Unrestricted) (hChain : criticalChainsStatement) : hessianLowerBoundStatement := by
  intro a ha; obtain ⟨θ,δ,Ca,hθ,hθ8,hδ,hδ8,hCa,L₀,h₀⟩ := hChain a ha
  obtain ⟨L₁,h₁⟩ := h a θ δ Ca ha hθ hθ8 hδ hδ8 hCa; refine ⟨L₀+L₁+8192, fun L ho hle => ?_⟩
  have hL : 8192 ≤ L := by omega
  obtain ⟨σ₀,CL,_,hσ₀,hCL,_,hEx,_⟩ := h₀ L ho (by omega)
  obtain ⟨t,r,ρ,κ,η,hη,ht,hρ,hκ,hfloor,hsel⟩ := h₁ L ho (by omega) CL hCL
  let σ := min σ₀ η; have hσ : 0 < σ := lt_min hσ₀ hη
  have he : OnColdTopFields L σ fun F _ S _ V => value a t r S F.top V = minimalAction a S F.top V := by
    intro F m S he hamb hm hreg z V hz hz' hV
    obtain ⟨U,hpt,hB',_⟩ := hEx F m S he hamb hm hreg z V hz (le_of_le_min_left hz') hV
    have hh := hsel F m S he hamb hm hreg z V (fun _ _ => 0) hz (le_of_le_min_right hz') hV
      (fun _ _ => by simpa using hz.le) U
    rw [rotatedField_zero] at hh; obtain ⟨_,_,_,_,hopt⟩ := hh (hpt.overTop hB'); exact hopt.1
  refine ⟨κ,ρ,min σ t,hκ,hρ,lt_min hσ ht,?_⟩
  intro F m S hF hamb hm hr s V hs hs' hc w dw hw hd hb hcold
  have hv : Vertex S := vertex_of_regular (regular1024 hm hr)
  have h := (hfloor F S hF hamb hv V (fun p hp =>
    (hc p hp).trans_le (by have := le_of_le_min_right hs'; linarith)) w dw hw hd hb
      (fun p hp => (hcold p hp).trans_le (min_le_right _ _))).2
  let W := fun u => chartedField (chartLineShift w dw u) V
  have hwc : ContinuousAt W 0 := by
    refine continuousAt_pi.mpr fun x => continuousAt_pi.mpr fun i => tendsto_subtype_rng.mpr ?_
    exact (analyticAt_chartLine V w dw x i).continuousAt
  have hzero : W 0 = chartedField w V := by
    dsimp only [W]; rw [show chartLineShift w dw 0 = w by funext x i; simp [chartLineShift]]
  have hn : ∀ᶠ u in 𝓝 (0 : ℝ), IsCold S F.depth σ (W u) := (Finset.eventually_all _).mpr fun p hp => by
    have hpc : Continuous (fun B : F.GaugeField F.depth => plaquetteDefect B p) :=
      ((continuous_subtype_val.comp (MinimalChain.continuous_pathHolonomy _ _)).sub continuous_const).norm
    refine (hpc.continuousAt.comp hwc).eventually (gt_mem_nhds ?_)
    change plaquetteDefect (W 0) p < σ; exact hzero.symm ▸ (hcold p hp).trans_le (min_le_left _ _)
  suffices heq : (fun u => energy a t r S V (chartLineShift w dw u)) =ᶠ[𝓝 (0:ℝ)]
      fun u => blockEnergy a S F.depth (W u) V from h.trans_eq heq.deriv.deriv_eq
  filter_upwards [hn] with u hu
  exact congrArg (· + a * ∑ c ∈ innerBonds S F.top, blockFit (W u) V c) (actualBelow ho hL hσ he F S hF hamb hv _ hu)

theorem coldMinimization (hCC : criticalChainsStatement) (hSN : sliceNormRadiusBoundStatement)
    (hDs : rotatedTopActionStatement) (hEs : topAverageCurlBoundStatement) (hC : ExpShiftCurve)
    (hWG : weightedLevelGapsStatement) (hB : referenceBoundsStatement) (hM2 : CellTerms.smallCellTermsStatement)
    (hco : LumpContours.ChainCoercivity) : minimizerEqCriticalChainChartStatement ∧ hessianLowerBoundStatement := by
  have hApex := ColdTopSecondVariation.coldTopSecondVariation hCC hSN hDs hEs
  have hp := priorFloor (ColdFieldSecondVariation.coldFieldSecondVariation WilsonSecondVariation.wilsonActionSecondVariation hApex) hC
  have hr := unrestricted (completeFloor hp hWG hB) (childValueEstimate hM2 hco hCC hWG hB) hco hWG hB
  exact ⟨minimizerEqCriticalChainChart hr, actualFloor hr hCC⟩
end YangMills.Construction.BlockAverages.ColdInduction
