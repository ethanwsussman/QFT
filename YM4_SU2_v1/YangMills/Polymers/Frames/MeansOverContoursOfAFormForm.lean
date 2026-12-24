import YangMills.Polymers.Chains.RestrictedAction
import YangMills.Foundations.Analysis.NonnegativeQuadratic
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages LatticePaths
variable {F : BlockFrame}
def contourAverage {j : ℕ} (B : LevelForm F j) : LevelForm F (j + 1) := fun y i =>
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) * ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    pathSum B (refineSite y) (bondContour F.blockSide h π i)
def legAverage {j : ℕ} (B : LevelForm F j) : F.Site (j + 1) → ℝ := fun y =>
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) * ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    pathSum B (refineSite y) (axisPath h π)
def contourChainMisfit (B : FormChain F) (j : ℕ) : LevelForm F (j + 1) := fun y i =>
  contourAverage (B j) y i - B (j + 1) y i
def contourChainEnergy (a : ℝ) (B : FormChain F) : ℝ :=
  (∑ x ∈ sitesOfCells (finiteCells F) 0, ∑ e ∈ orientedPlanes, plaquetteCurl (B 0) x e.1 e.2 ^ 2) + a *
    ∑ j ∈ Finset.range F.top, ∑ y ∈ sitesOfCells (finiteCells F) (j + 1), ∑ i : Fin 4, contourChainMisfit B j y i ^ 2
def blockLift {j : ℕ} (g : F.Site (j + 1) → ℝ) : F.Site j → ℝ := fun x => g (ancestorSite (j + 1) x)
private theorem nsmul_unitStep (j : ℕ) (i : Fin 4) (n : ℕ) :
    n • (unitStep j i : F.Site j) = siteOfCoords j (Pi.single i (n : ℤ)) := by
  rw [unitStep, ← natCast_zsmul, ← LocalQuarticNorms.siteOfCoords_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]

open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_axisPath pathDisplacement_reversePath)
open GaugeCovariance (pathDisplacement_replicate refineSite_add_unitStep)
private theorem displacement_cons {j : ℕ} (x : F.Site j) (st : PathStep) (r : List PathStep) :
    x + pathDisplacement j (st :: r) = x + BlockAverages.stepDisplacement j st + pathDisplacement j r := by
  simp [pathDisplacement, add_assoc]
theorem pathSum_append {j : ℕ} (B : LevelForm F j) (x : F.Site j) (l l' : List PathStep) :
    pathSum B x (l ++ l') = pathSum B x l + pathSum B (x + pathDisplacement j l) l' := by
  induction l generalizing x with
  | nil => simp [pathSum, pathDisplacement]
  | cons st r ih =>
    simp only [List.cons_append, pathSum, displacement_cons]; rw [ih]; ring
theorem pathSum_reversePath {j : ℕ} (B : LevelForm F j) (x : F.Site j) (l : List PathStep) :
    pathSum B (x + pathDisplacement j l) (reversePath l) = - pathSum B x l := by
  induction l generalizing x with
  | nil => simp [pathSum, pathDisplacement, reversePath]
  | cons st r ih =>
    rw [displacement_cons, reversePath_cons, pathSum_append, ih, pathDisplacement_reversePath, add_neg_cancel_right]
    obtain ⟨d, b⟩ := st
    cases b <;> simp [pathSum, BlockAverages.stepDisplacement] <;> ring
theorem pathSum_replicate {j : ℕ} (B : LevelForm F j) (x : F.Site j) (i : Fin 4) (n : ℕ) : pathSum B x
    (List.replicate n (i, true)) = ∑ l ∈ Finset.range n, B (x + siteOfCoords j (Pi.single i (l : ℤ))) i := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [List.replicate_succ', pathSum_append, ih, pathDisplacement_replicate, nsmul_unitStep, Finset.sum_range_succ]
    simp [pathSum]
theorem pathSum_addGradient {j : ℕ} (B : LevelForm F j) (φ : F.Site j → ℝ) (x : F.Site j) (l : List PathStep) :
    pathSum (addGradient B φ) x l = pathSum B x l + (φ (x + pathDisplacement j l) - φ x) := by
  induction l generalizing x with
  | nil => simp [pathSum, pathDisplacement]
  | cons st r ih =>
    obtain ⟨d, b⟩ := st
    cases b <;> simp only [pathSum, displacement_cons, ih, addGradient, BlockAverages.stepDisplacement] <;> simp
    · rw [sub_eq_add_neg x]; ring
    · ring
theorem pathSum_bondContour {j : ℕ} (hj : j < F.top) (B : LevelForm F j) (y : F.Site (j + 1))
    (h : (Fin 4 → ℤ)) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    pathSum B (refineSite y) (bondContour F.blockSide h π i) = pathSum B (refineSite y) (axisPath h π) +
        (∑ l ∈ Finset.range F.blockSide, B (refineSite y + siteOfCoords j h + siteOfCoords j (Pi.single i (l : ℤ))) i) -
        pathSum B (refineSite (y + unitStep (j + 1) i)) (axisPath h π) := by
  rw [bondContour, pathSum_append, pathSum_append, pathSum_replicate, pathDisplacement_append,
    pathDisplacement_axisPath, pathDisplacement_replicate]
  have e : refineSite y + (siteOfCoords j h + F.blockSide • unitStep j i) =
      refineSite (y + unitStep (j + 1) i) + pathDisplacement j (axisPath h π) := by
    rw [pathDisplacement_axisPath, refineSite_add_unitStep j hj]; abel
  rw [e, pathSum_reversePath]; ring
theorem walkTarget_bondContour {j : ℕ} (hj : j < F.top) (y : F.Site (j + 1)) (h : (Fin 4 → ℤ))
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    refineSite y + pathDisplacement j (bondContour F.blockSide h π i) = refineSite (y + unitStep (j + 1) i) := by
  rw [GaugeCovariance.pathDisplacement_bondContour, refineSite_add_unitStep j hj]
theorem contourAverage_eq {j : ℕ} (hL : Odd F.blockSide) (hj : j < F.top) (B : LevelForm F j)
    (y : F.Site (j + 1)) (i : Fin 4) :
    contourAverage B y i = lineAverage B y i + legAverage B y - legAverage B (y + unitStep (j + 1) i) := by
  have hL0 : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  unfold contourAverage legAverage lineAverage; simp_rw [pathSum_bondContour hj]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ReferenceBounds.card_perm_fin_four,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; field_simp; ring
theorem contourAverage_addGradient {j : ℕ} (hL : Odd F.blockSide) (hj : j < F.top) (B : LevelForm F j)
    (φ : F.Site j → ℝ) (y : F.Site (j + 1)) (i : Fin 4) : contourAverage (addGradient B φ) y i =
      contourAverage B y i + (φ (refineSite (y + unitStep (j + 1) i)) - φ (refineSite y)) := by
  have hL0 : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  unfold contourAverage; simp_rw [pathSum_addGradient, walkTarget_bondContour hj]
  simp only [Finset.sum_add_distrib, Finset.sum_const, ReferenceBounds.card_perm_fin_four, nsmul_eq_mul, card_centredCube hL]
  push_cast; field_simp
theorem lineAverage_addGradient {j : ℕ} (hj : j < F.top) (B : LevelForm F j)
    (φ : F.Site j → ℝ) (y : F.Site (j + 1)) (i : Fin 4) : lineAverage (addGradient B φ) y i =
      lineAverage B y i + (blockAverage φ (y + unitStep (j + 1) i) - blockAverage φ y) := by
  unfold lineAverage blockAverage
  simp_rw [← pathSum_replicate (addGradient B φ), ← pathSum_replicate B,
    pathSum_addGradient, pathDisplacement_replicate, refineSite_add_unitStep j hj,
    fun h => add_right_comm (refineSite y) (siteOfCoords j h) (F.blockSide • unitStep j i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
theorem ancestorSite_refineSite_add {j : ℕ} (hL : Odd F.blockSide) (hj : j < F.top) (y : F.Site (j + 1))
    {h : Fin 4 → ℤ} (hh : h ∈ centredCube F.blockSide) :
    ancestorSite (j + 1) (refineSite y + siteOfCoords j h : F.Site j) = y := by
  have hp := period_eq_succ_mul (F := F) j hj
  obtain ⟨r, hr, hx⟩ := centeredSite_remainder hL hp (refineSite y + siteOfCoords j h)
  unfold ancestorSite; rw [Nat.add_sub_cancel_left, pow_one]
  exact (centeredSite_injective hL.pos hp (y := y) hh hr hx).1.symm
theorem blockLift_refineSite {j : ℕ} (hL : Odd F.blockSide) (hj : j < F.top) (g : F.Site (j + 1) → ℝ)
    (y : F.Site (j + 1)) : blockLift g (refineSite y : F.Site j) = g y := by
  unfold blockLift
  have := ancestorSite_refineSite_add hL hj y (BlockAverages.centredCube_origin hL.pos)
  rw [GaugeFixing.siteOfCoords_zero, add_zero] at this; rw [this]
theorem blockAverage_blockLift {j : ℕ} (hL : Odd F.blockSide) (hj : j < F.top) (g : F.Site (j + 1) → ℝ)
    (y : F.Site (j + 1)) : blockAverage (blockLift g : F.Site j → ℝ) y = g y := by
  have hL0 : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  unfold blockAverage blockLift
  rw [Finset.sum_congr rfl fun h hh => by rw [ancestorSite_refineSite_add hL hj y hh]]
  rw [Finset.sum_const, card_centredCube hL, nsmul_eq_mul]; push_cast; field_simp
theorem plaquetteCurl_addGradient {j : ℕ} (B : LevelForm F j) (φ : F.Site j → ℝ) (x : F.Site j)
    (μ ν : Fin 4) : plaquetteCurl (addGradient B φ) x μ ν = plaquetteCurl B x μ ν := by
  unfold plaquetteCurl addGradient; rw [add_right_comm x (unitStep j ν) (unitStep j μ)]; ring
theorem exists_descending_gauge (S : (j : ℕ) → F.Site (j + 1) → ℝ) : ∃ ν : (j : ℕ) → F.Site j → ℝ, ν F.top = 0 ∧
      ∀ j, j < F.top → ν j = blockLift (ν (j + 1) + S j) := by
  let step (j : ℕ) (_ : j < F.top) (w : F.Site (j + 1) → ℝ) := blockLift (w + S j)
  let ν (j : ℕ) : F.Site j → ℝ :=
    if hj : j ≤ F.top then
      Nat.decreasingInduction (n := F.top) (motive := fun i _ => F.Site i → ℝ) step 0 hj
    else 0
  refine ⟨ν, by simp [ν], fun j hj => ?_⟩; simp only [ν, dif_pos hj.le, dif_pos (show j + 1 ≤ F.top from hj)]
  exact Nat.decreasingInduction_succ_left (m := j) (n := F.top) (motive := fun i _ => F.Site i → ℝ)
    step 0 (show j + 1 ≤ F.top from hj) hj.le
theorem exists_lineChain_of_contourChain (hL : Odd F.blockSide) (β : FormChain F) :
    ∃ B : FormChain F, B F.top = β F.top ∧ (∀ j x μ ν, plaquetteCurl (B j) x μ ν = plaquetteCurl (β j) x μ ν) ∧
      ∀ j, j < F.top → ∀ y i, chainMisfit B j y i = contourChainMisfit β j y i := by
  obtain ⟨ν, h0, h1⟩ := exists_descending_gauge (F := F) fun j => - legAverage (β j)
  refine ⟨fun j => addGradient (β j) (ν j), ?_, fun j x μ ν' => plaquetteCurl_addGradient _ _ _ _ _, ?_⟩
  · funext x i; simp [addGradient, h0]
  · intro j hj y i; unfold chainMisfit contourChainMisfit
    rw [lineAverage_addGradient hj, contourAverage_eq hL hj, h1 j hj]
    simp only [blockAverage_blockLift hL hj, addGradient, Pi.add_apply, Pi.neg_apply]; ring
theorem exists_contourChain_of_lineChain (hL : Odd F.blockSide) (U : FormChain F) :
    ∃ B : FormChain F, B F.top = U F.top ∧ (∀ j x μ ν, plaquetteCurl (B j) x μ ν = plaquetteCurl (U j) x μ ν) ∧
      ∀ j, j < F.top → ∀ y i, contourChainMisfit B j y i = chainMisfit U j y i := by
  obtain ⟨ν, h0, h1⟩ := exists_descending_gauge (F := F) fun j => legAverage (U j)
  refine ⟨fun j => addGradient (U j) (ν j), ?_, fun j x μ ν' => plaquetteCurl_addGradient _ _ _ _ _, ?_⟩
  · funext x i; simp [addGradient, h0]
  · intro j hj y i; unfold chainMisfit contourChainMisfit
    rw [contourAverage_addGradient hL hj, contourAverage_eq hL hj, h1 j hj]
    simp only [blockLift_refineSite hL hj, addGradient, Pi.add_apply]; ring
theorem contourChainEnergy_eq (a : ℝ) (β U : FormChain F) (hc : ∀ x μ ν, plaquetteCurl (β 0) x μ ν =
    plaquetteCurl (U 0) x μ ν) (hm : ∀ j, j < F.top → ∀ y i, contourChainMisfit β j y i = chainMisfit U j y i) :
    contourChainEnergy a β = chainEnergyPolar a U U := by
  unfold contourChainEnergy chainEnergyPolar; refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by rw [hc, sq]
  · apply congrArg (a * ·)
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hm j (Finset.mem_range.1 hj), sq]
theorem plaquetteCurl_add_smul {j : ℕ} (B D : LevelForm F j) (ε : ℝ) (x : F.Site j) (μ ν : Fin 4) :
    plaquetteCurl (fun x i => B x i + ε * D x i) x μ ν = plaquetteCurl B x μ ν + ε * plaquetteCurl D x μ ν := by
  unfold plaquetteCurl; ring
theorem chainEnergyPolar_add_smul (a ε : ℝ) (B D : FormChain F) :
    chainEnergyPolar a (fun j x i => B j x i + ε * D j x i) (fun j x i => B j x i + ε * D j x i) =
      chainEnergyPolar a B B + 2 * ε * chainEnergyPolar a B D + ε ^ 2 * chainEnergyPolar a D D := by
  have hm (j : ℕ) (y : F.Site (j + 1)) (i : Fin 4) :
      chainMisfit (fun j x i => B j x i + ε * D j x i) j y i = chainMisfit B j y i + ε * chainMisfit D j y i := by
    simp only [chainMisfit, lineAverage, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have t (u v : ℝ) : (u + ε * v) * (u + ε * v) = u * u + 2 * ε * (u * v) + ε ^ 2 * (v * v) := by ring
  simp only [chainEnergyPolar, plaquetteCurl_add_smul, hm, t, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
theorem exists_flatChain_of_isLeast_contourEnergy (a : ℝ) (hL : Odd F.blockSide) (c : F.Site F.top × Fin 4)
    (β : FormChain F) (htop : β F.top = topBondIndicator c) (hleast : ∀ U : FormChain F,
    U F.top = topBondIndicator c → contourChainEnergy a β ≤ chainEnergyPolar a U U) : ∃ B : FormChain F,
    IsFlatChain a c B ∧ (∀ x μ ν, plaquetteCurl (B F.depth) x μ ν = plaquetteCurl (β F.depth) x μ ν) ∧
    ∀ y i, contourAverage (β F.depth) y i = topBondIndicator c y i + chainMisfit B F.depth y i := by
  obtain ⟨B, h1, h2, h3⟩ := exists_lineChain_of_contourChain hL β
  have he : contourChainEnergy a β = chainEnergyPolar a B B :=
    contourChainEnergy_eq a β B (fun x μ ν => (h2 0 x μ ν).symm) fun j hj y i => (h3 j hj y i).symm
  refine ⟨B, ⟨h1.trans htop, @fun D hD => ?_⟩, fun x μ ν => h2 _ x μ ν, @fun y i => ?_⟩
  · have hq (ε : ℝ) : 0 ≤ 2 * ε * chainEnergyPolar a B D + ε ^ 2 * chainEnergyPolar a D D := by
      have := hleast (fun j x i => B j x i + ε * D j x i) (funext fun x => funext fun i => by
        simp [hD, h1, htop])
      rw [he, chainEnergyPolar_add_smul] at this; linarith
    exact Quadratic.linearCoeff_eq_zero hq
  · have := h3 F.depth (by simp [BlockFrame.top]) y i; rw [this]; unfold contourChainMisfit
    rw [htop]; ring

open scoped Quaternion
def componentAlong (X : imaginaryQuaternions) (q : ℍ[ℝ]) : ℝ := - (q * (X : ℍ[ℝ])).re
def abelianField (X : imaginaryQuaternions) {j : ℕ} (θ : LevelForm F j) : F.GaugeField j :=
  fun x i => expUnit (θ x i • X)
theorem componentAlong_eq_inner (X : imaginaryQuaternions) (q : ℍ[ℝ]) : componentAlong X q = inner ℝ q (X : ℍ[ℝ]) := by
  have h : (X : ℍ[ℝ]).re = 0 := X.2
  simp [componentAlong, Quaternion.inner_def, h] <;> ring

theorem componentAlong_add (X : imaginaryQuaternions) (p q : ℍ[ℝ]) :
    componentAlong X (p + q) = componentAlong X p + componentAlong X q := by
  simp only [componentAlong_eq_inner, inner_add_left]
theorem componentAlong_sub (X : imaginaryQuaternions) (p q : ℍ[ℝ]) :
    componentAlong X (p - q) = componentAlong X p - componentAlong X q := by
  simp only [componentAlong_eq_inner, inner_sub_left]
theorem componentAlong_smul (X : imaginaryQuaternions) (r : ℝ) (q : ℍ[ℝ]) :
    componentAlong X (r • q) = r * componentAlong X q := by
  simp only [componentAlong_eq_inner, real_inner_smul_left]
theorem componentAlong_one (X : imaginaryQuaternions) : componentAlong X 1 = 0 := by
  simp [componentAlong, show (X : ℍ[ℝ]).re = 0 from X.2]
theorem componentAlong_self {X : imaginaryQuaternions} (hX : ‖X‖ = 1) : componentAlong X (X : ℍ[ℝ]) = 1 := by
  rw [componentAlong_eq_inner, real_inner_self_eq_norm_mul_norm, show ‖(X : ℍ[ℝ])‖ = 1 from hX, one_mul]
theorem componentAlong_sq_div_two_le {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {q : ℍ[ℝ]} (hq : ‖q‖ ≤ 1) :
    componentAlong X q ^ 2 / 2 ≤ ‖q‖ - q.re := by
  have he : componentAlong X q.im = componentAlong X q := by
    simp only [componentAlong, Quaternion.re_mul, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im,
      show (X : ℍ[ℝ]).re = 0 from X.2, mul_zero]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q.im (X : ℍ[ℝ])) 2
  rw [sq_abs, ← componentAlong_eq_inner, he, show ‖(X : ℍ[ℝ])‖ = 1 from hX, mul_one] at h
  have hr := quaternion_re_le_norm q
  have h2 := mul_le_mul_of_nonneg_right (show ‖q‖ + q.re ≤ 2 by linarith) (sub_nonneg.mpr hr)
  rw [← sq_sub_sq] at h2; linarith only [h, h2, GaugeFixing.re_sq_add_norm_im_sq q]
theorem pathSum_plaquetteLoop {j : ℕ} (B : LevelForm F j) (x : F.Site j) (μ ν : Fin 4) :
    pathSum B x [(μ, true), (ν, true), (μ, false), (ν, false)] = plaquetteCurl B x μ ν := by
  have e1 : x + unitStep j μ + unitStep j ν - unitStep j μ = x + unitStep j ν := by abel
  simp [pathSum, stepDisplacement, plaquetteCurl, ← sub_eq_add_neg (x + unitStep j μ + unitStep j ν) (unitStep j μ), e1]; ring
theorem norm_contourAverage_le_one (hL : Odd F.blockSide) {j : ℕ} (W : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    ‖BlockAverages.contourAverage W c‖ ≤ 1 := BlockAverages.NearBlockMean.norm_contour_le hL W c
theorem coe_expUnit_smul {X : imaginaryQuaternions} (hX : ‖X‖ = 1) (θ : ℝ) :
    ((expUnit (θ • X) : UnitQuaternion) : ℍ[ℝ]) = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • (X : ℍ[ℝ]) := by
  rw [GaugeFixing.coe_expUnit_eq, Submodule.coe_smul, norm_smul, show ‖(X : ℍ[ℝ])‖ = 1 from hX,
    mul_one, Real.norm_eq_abs, Real.cos_abs, smul_smul]
  congr 2
  if h0 : θ = 0 then simp [h0] else ?neg
  · rcases lt_or_gt_of_ne h0 with h | h
    · rw [abs_of_neg h, Real.sin_neg]; field_simp
    · rw [abs_of_pos h]; field_simp
theorem mem_sitesOfCells_finiteCells (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {k : ℕ}
    (hk : k ≤ F.top) (x : F.Site k) : x ∈ sitesOfCells (finiteCells F) k :=
  BlockAverages.mem_sitesOfCells_of_all_cells hodd (ColdStepAtMirrorFrames.mem_finiteCells_of_pos_extent hs) x
theorem sum_innerBonds_finiteCells (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {k : ℕ}
    (hk : k ≤ F.top) (f : F.Site k × Fin 4 → ℝ) :
    ∑ b ∈ innerBonds (finiteCells F) k, f b = ∑ y ∈ sitesOfCells (finiteCells F) k, ∑ i : Fin 4, f (y, i) := by
  have : innerBonds (finiteCells F) k = sitesOfCells (finiteCells F) k ×ˢ Finset.univ := by
    exact Finset.filter_true_of_mem fun b _ => mem_sitesOfCells_finiteCells hodd hs hk _
  rw [this, Finset.sum_product]
theorem sum_innerPlaquettes_finiteCells (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {k : ℕ}
    (hk : k ≤ F.top) (f : F.Site k × Fin 4 × Fin 4 → ℝ) : ∑ p ∈ innerPlaquettes (finiteCells F) k, f p =
      ∑ x ∈ sitesOfCells (finiteCells F) k, ∑ e ∈ orientedPlanes, f (x, e.1, e.2) := by
  have : innerPlaquettes (finiteCells F) k = sitesOfCells (finiteCells F) k ×ˢ orientedPlanes := by
    ext p; have hall := mem_sitesOfCells_finiteCells hodd hs hk
    rw [FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites hall]; simp [orientedPlanes, hall]
  rw [this, Finset.sum_product]
theorem isSmallCurvature_of_near_one {j : ℕ} (Y : F.GaugeField j) {m s : ℝ} (hs : 4 * m < s)
    (hY : ∀ x i, ‖(Y x i : ℍ[ℝ]) - 1‖ ≤ m) : IsSmallCurvature s Y := by
  refine @fun p _ => lt_of_le_of_lt ?_ hs
  simpa [plaquetteDefect, plaquetteHolonomy, ChartOverTop.pathHolonomy_one] using
    ChartOverTop.plaquetteDefect_le_add (W := Y) (W' := fun _ _ => 1) (ε := m)
      (fun x i => by simpa using hY x i) ((norm_nonneg _).trans (hY p.1 p.2.1)) p
theorem SharePeriods.symm {A B : BlockFrame} {K : ℕ} (h : SharePeriods A B K) : SharePeriods B A K :=
  ⟨h.blockSide_eq.symm, h.blockSide_eq ▸ h.blockSide_odd, h.extent_pos_right, h.extent_pos_left,
    h.le_top_right, h.le_top_left, fun k hk i => (h.period_eq k hk i).symm⟩
def PreservesEnergies (F G : BlockFrame) (K : ℕ) (a : ℝ) (R : ∀ j, F.GaugeField j → G.GaugeField j) :
    Prop := (∀ (k : ℕ) (W : F.GaugeField k), k ≤ K → minimalAction a (finiteCells F) k W = minimalAction a
    (finiteCells G) k (R k W)) ∧ ∀ (k : ℕ) (W : F.GaugeField k) (V : F.GaugeField (k + 1)), k < K →
    blockEnergy a (finiteCells F) k W V = blockEnergy a (finiteCells G) k (R k W) (R (k + 1) V)

/-- Translations and transfers between frames preserve the same two sums.
Surjectivity on fields then carries the infimum through each level. -/
theorem preservesEnergies_of_reindex {G : BlockFrame} {K : ℕ} (a : ℝ) (h : SharePeriods F G K)
    (r : ∀ j, G.Site j → F.Site j) (R : ∀ j, F.GaugeField j → G.GaugeField j) (hr : ∀ j ≤ K, Function.Bijective (r j))
    (hR : ∀ j ≤ K, Function.Surjective (R j)) (hol : ∀ W (p : G.Site 0 × Fin 4 × Fin 4), plaquetteHolonomy
    (R 0 W) p = plaquetteHolonomy W (r 0 p.1, p.2)) (fit : ∀ j, j + 1 ≤ K → ∀ W V (c : G.Site (j + 1) × Fin 4),
    blockFit (R j W) (R (j + 1) V) c = blockFit W V (r (j + 1) c.1, c.2)) : PreservesEnergies F G K a R := by
  have hL := h.blockSide_odd; have hL' := h.symm.blockSide_odd
  have sum (j : ℕ) (hj : j ≤ K) (f : F.Site j → ℝ) :
      ∑ x ∈ sitesOfCells (finiteCells F) j, f x = ∑ y ∈ sitesOfCells (finiteCells G) j, f (r j y) := by
    symm
    exact Finset.sum_equiv (Equiv.ofBijective _ (hr j hj)) (fun _ => iff_of_true
      (mem_sitesOfCells_finiteCells hL' h.extent_pos_right (hj.trans h.le_top_right) _)
      (mem_sitesOfCells_finiteCells hL h.extent_pos_left (hj.trans h.le_top_left) _)) (fun _ _ => rfl)
  have step (j : ℕ) (hj : j + 1 ≤ K) (W : F.GaugeField j) (V : F.GaugeField (j + 1))
      (act : minimalAction a (finiteCells F) j W = minimalAction a (finiteCells G) j (R j W)) :
      blockEnergy a (finiteCells F) j W V = blockEnergy a (finiteCells G) j (R j W) (R (j + 1) V) := by
    unfold blockEnergy
    rw [act, sum_innerBonds_finiteCells hL h.extent_pos_left (hj.trans h.le_top_left),
      sum_innerBonds_finiteCells hL' h.extent_pos_right (hj.trans h.le_top_right), sum _ hj]
    simp only [fit j hj]
  have act (j : ℕ) (hj : j ≤ K) (V : F.GaugeField j) :
      minimalAction a (finiteCells F) j V = minimalAction a (finiteCells G) j (R j V) := by
    induction j with
    | zero =>
      simp only [minimalAction, wilsonAction]
      rw [sum_innerPlaquettes_finiteCells hL h.extent_pos_left (Nat.zero_le _),
        sum_innerPlaquettes_finiteCells hL' h.extent_pos_right (Nat.zero_le _), sum 0 hj]
      simp only [hol]
    | succ j ih =>
      have hj' : j ≤ K := by omega
      simp only [minimalAction]; rw [← (hR j hj').iInf_comp]
      exact iInf_congr fun W => step j hj W V (ih hj' W)
  exact ⟨fun j W hj => act j hj W, fun j W V hj => step j hj W V (act j (by omega) W)⟩

theorem minimalActionTransfer (F G : BlockFrame) (K : ℕ) (a : ℝ) (h : SharePeriods F G K) :
    PreservesEnergies F G K a (fun _ => transferField G) := by
  have hp := h.symm.period_eq
  refine preservesEnergies_of_reindex a h (fun j => FrameTransfer.transferSite F j) (fun _ => transferField G) ?_ ?_
    (fun W p => FrameTorusAction.pathHolonomy_transferField (hp 0 (Nat.zero_le _)) W _ p.1)
    (fun j hj => FrameTorusAction.blockFit_transferField h.blockSide_eq (hp j (by omega)) (hp (j + 1) hj))
  · exact @fun j hj => Function.bijective_iff_has_inverse.mpr ⟨FrameTransfer.transferSite G j,
      FrameTorusAction.transferSite_transferSite (hp j hj), FrameTorusAction.transferSite_transferSite' (hp j hj)⟩
  · exact fun j hj W => ⟨transferField F W, funext fun x =>
      congrArg W (FrameTorusAction.transferSite_transferSite (hp j hj) x)⟩

section Levels
private abbrev upperFrame (L j : ℕ) (ext : Fin 4 → ℕ) : BlockFrame := ⟨L, j + 1, ext⟩
private abbrev frameBelow (L j : ℕ) (ext : Fin 4 → ℕ) : BlockFrame := ⟨L, j, fun i => ext i * L⟩
variable {L j : ℕ} {ext : Fin 4 → ℕ}
theorem lowerFrame_period : ∀ k, k ≤ j + 1 → ∀ i, (upperFrame L j ext).period k i = (frameBelow L j ext).period k i :=
  fun _ hk => ColdFieldSecondVariation.period_frameAbove_eq hk
theorem sharePeriods_lowerFrame (hL : Odd L) (hext : ∀ i, 0 < ext i) :
    SharePeriods (upperFrame L j ext) (frameBelow L j ext) (j + 1) :=
  ⟨rfl, hL, hext, fun i => Nat.mul_pos (hext i) hL.pos, Nat.le_succ _, le_rfl, lowerFrame_period⟩
end Levels
theorem smallMinimizingChainExists : ∀ a : ℝ, 0 ≤ a → ∀ L : ℕ, Odd L → ∀ c : ColdChainParameters,
    c.Admissible a L → ∀ F : BlockFrame, F.blockSide = L → IsLargeCubicTorus F →
    SmallMinimizersAt F a F.top (fun Y Z => Z F.depth = torusMinimizingField a c.ρA Y) := by
  intro a ha L hL c hc F hFL hF; obtain ⟨⟨-, -, hs0, -, -, -, hC1, -⟩, body⟩ := hc.classical
  let D := 5 * c.C + 1; have hDp : 0 < D := by linarith
  -- At every scale use the same minimizing chart on the corresponding torus.
  have step {G : BlockFrame} (hT : IsBlockTorus L G) (m : ℝ) (hm : 0 < m) (hs : 5 * m ≤ c.s₀) (Y : G.GaugeField G.top)
    (hY : ∀ x i, ‖(Y x i : ℍ[ℝ]) - 1‖ ≤ m) : blockEnergy a (finiteCells G) G.depth (torusMinimizingField a c.ρA Y) Y =
    minimalAction a (finiteCells G) G.top Y ∧ ∀ x i, ‖(torusMinimizingField a c.ρA Y x i : ℍ[ℝ]) - 1‖ ≤ D * m := by
    obtain ⟨hw, hsmall, -, -⟩ := body G (5 * m) Y hT (by linarith) hs
      (isSmallCurvature_of_near_one Y (by linarith) hY)
    let w := minimizingCoordinates a (finiteCells G) Y c.ρA
    constructor
    · obtain ⟨W, he, hmin⟩ := (BlockAverages.minimalChainExistence G a (finiteCells G) ha).2.2.1 G.depth Y
      exact le_antisymm ((hw.2.2 W).trans he.le) (he.ge.trans (hmin _))
    · have hwb (x) (i) : ‖w x i‖ ≤ c.C * (5 * m) := by
        by_cases hb : (x, i) ∈ chordBonds (finiteCells G)
        · exact hsmall.1 (x, i) hb
        · rw [show w x i = 0 from hw.1 (x, i) hb, norm_zero]; positivity
      intro x i
      exact (BlockOffsets.distFromOne_chartedField_le w Y x i (q := c.C * (5 * m)) (by positivity)
        (fun _ => hwb x i) (hY _ _)).trans_eq (by ring)
  -- Extend by just the last level. All preceding fields keep their bound, and
  -- their action is the common cost used in the one-step minimization.
  have extend {G : BlockFrame} (hT : IsBlockTorus L G) (prev : SmallMinimizersAt G a G.depth (fun _ _ => True)) :
      SmallMinimizersAt G a G.top (fun Y Z => Z G.depth = torusMinimizingField a c.ρA Y) := by
    obtain ⟨C, m₀, hC, hm₀, hz⟩ := prev
    refine ⟨C * D, min (c.s₀ / 5) (m₀ / D), by nlinarith, lt_min (by positivity) (by positivity), ?_⟩
    intro m hm hm1 Y hY; obtain ⟨hl, hr⟩ := le_min_iff.mp hm1
    obtain ⟨he, hnear⟩ := step hT m hm (by linarith) Y hY
    obtain ⟨Z, hZ, -, hsize, hcost⟩ := hz (D * m) (by positivity) ((le_div_iff₀' hDp).mp hr) _ hnear
    refine ⟨Function.update Z G.top Y, by simp, (ClusterExpansionOfAStep.LevelShare.update_top_of_le_depth Z Y le_rfl).trans hZ, ?_, ?_⟩
    · intro j hj x i; rcases hj.eq_or_lt with rfl | h
      · rw [Function.update_self]
        exact (hY x i).trans (le_mul_of_one_le_left hm.le (show 1 ≤ C * D by nlinarith))
      · rw [ClusterExpansionOfAStep.LevelShare.update_top_of_le_depth Z Y (Nat.le_of_lt_succ h), mul_assoc]
        exact hsize j (Nat.le_of_lt_succ h) x i
    · refine (ColdInduction.cost_extend a (finiteCells G) G.depth Z Y).trans ?_
      change ColdInduction.cost a (finiteCells G) G.depth Z = _ at hcost; rwa [hcost, hZ]
  rcases F with ⟨L', t, side⟩; change L' = L at hFL; subst L'
  induction t generalizing side with
  | zero =>
    apply extend ⟨rfl, hF⟩; refine ⟨1, 1, le_rfl, one_pos, fun m _ _ Y hY => ?_⟩
    refine ⟨Function.update (fun _ _ _ => 1) 0 Y, by simp, trivial, fun j hj x i => ?_, by simp [minimalAction]⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simpa using hY x i
  | succ j ih =>
    apply extend ⟨rfl, hF⟩; let G := ColdFieldSecondVariation.frameAbove L j side
    let H := ColdFieldSecondVariation.frameBelow L j side
    obtain ⟨n, hn, hext⟩ := hF
    have hs : ∀ i, 0 < side i := fun i => by have hi : side i = n := hext i; omega
    have hp := sharePeriods_lowerFrame (L := L) (j := j) hL hs
    have ht : IsLargeCubicTorus H := ⟨n * L, hn.trans (Nat.le_mul_of_pos_right n hL.pos),
      fun i => congrArg (· * L) (hext i)⟩
    have hcells : ColdFieldSecondVariation.cellsBelow (finiteCells G) = finiteCells H := by
      ext z
      obtain ⟨x, rfl⟩ := (ColdFieldSecondVariation.siteEquivBelow
        (L := L) (side := side) (le_refl (j + 1))).surjective z
      rw [ColdFieldSecondVariation.mem_cellsBelow_iff hL]
      exact iff_of_true (mem_finiteCells_of_pos_extent hp.extent_pos_left _)
        (mem_finiteCells_of_pos_extent hp.extent_pos_right _)
    obtain ⟨C, r, hC, hr, pick⟩ := ih _ ht; refine ⟨C, r, hC, hr, fun m hm hmr Y hY => ?_⟩
    let e := ColdFieldSecondVariation.fieldEquivBelow (L := L) (side := side) (le_refl (j + 1))
    obtain ⟨Z, hZ, -, hsize, hcost⟩ := pick m hm hmr (e Y) (fun _ _ => hY _ _)
    let X : G.FieldChain := fun _ _ _ => 1
    refine ⟨ColdInduction.extendAbove X Z, e.injective ((ColdInduction.extendAbove_apply X Z le_rfl).trans hZ),
      trivial, fun k hk x i => ?_, ?_⟩
    · rw [ColdInduction.extendAbove, dif_pos hk]; exact hsize _ hk _ _
    · refine (ColdInduction.cost_extendAbove hL a (finiteCells G) le_rfl X Z).trans ?_
      exact hcells.symm ▸ hcost.trans ((minimalActionTransfer G H _ a hp).1 _ Y le_rfl).symm

section Transfer
variable {G : BlockFrame}
theorem transferField_leftTranslate {k n : ℕ} (hper : ∀ i, F.period k i = G.period k i)
    (c : Fin n → F.Site k × Fin 4) (X : Fin n → imaginaryQuaternions) (τ : Fin n → ℝ) (U : F.GaugeField k) :
    transferField G (leftTranslate (bondSpread c X τ) U) =
      leftTranslate (bondSpread (fun l => (transferSite G (c l).1, (c l).2)) X τ) (transferField G U) := funext fun x => funext fun i => by
  simp only [transferField, leftTranslate, bondSpread]; congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  let e : F.Site k ≃ G.Site k := ⟨transferSite G, transferSite F,
    FrameTorusAction.transferSite_transferSite hper, FrameTorusAction.transferSite_transferSite' hper⟩
  have he : c l = (transferSite F x, i) ↔ (transferSite G (c l).1, (c l).2) = (x, i) :=
    (e.prodCongr (Equiv.refl (Fin 4))).eq_symm_apply (x := (x, i)) (y := c l)
  exact if_congr he rfl rfl
theorem analyticAt_of_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ}
    (hp : ∀ i, F.period k i = G.period k i) {Φ : F.GaugeField k → E} {Ψ : G.GaugeField k → E}
    {W : F.GaugeField k} (c : Fin n → F.Site k × Fin 4) (X : Fin n → imaginaryQuaternions)
    (h : ∀ᶠ τ in nhds (0 : Fin n → ℝ),
      Φ (leftTranslate (bondSpread c X τ) W) = Ψ (transferField G (leftTranslate (bondSpread c X τ) W)))
    (ha : AnalyticAt ℝ (fun τ : Fin n → ℝ =>
      Ψ (leftTranslate (bondSpread (fun l => (transferSite G (c l).1, (c l).2)) X τ) (transferField G W))) 0) :
    AnalyticAt ℝ (fun τ : Fin n → ℝ => Φ (leftTranslate (bondSpread c X τ) W)) 0 := ha.congr (by
  filter_upwards [h] with τ hτ
  rw [hτ, ColdStepAtMirrorFrames.transferField_leftTranslate hp])
theorem minimalAction_analyticAt_transfer {a : ℝ} (h : SharePeriods F G G.top) (W : F.GaugeField G.top)
    (hG : IsBondAnalyticAt (minimalAction a (finiteCells G) G.top) (transferField G W))
    {k : ℕ} (c : Fin k → F.Site G.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    AnalyticAt ℝ (fun τ : Fin k → ℝ => minimalAction a (finiteCells F) G.top (leftTranslate (bondSpread c X τ) W)) 0 :=
  analyticAt_of_transfer (h.period_eq G.top le_rfl) c X
    (Filter.Eventually.of_forall fun _ => (minimalActionTransfer F G G.top a h).1 G.top _ le_rfl)
    (hG k (fun l => (transferSite G (c l).1, (c l).2)) X)
end Transfer
theorem isSmallCurvature_transferField {A B : BlockFrame} {K : ℕ} (h : SharePeriods A B K)
    {s : ℝ} {U : A.GaugeField K} (hU : IsSmallCurvature s U) : IsSmallCurvature s (transferField B U) := by
  intro p hp
  have he : plaquetteHolonomy (transferField B U) p = plaquetteHolonomy U (transferSite A p.1, p.2) :=
    FrameTorusAction.pathHolonomy_transferField (h.symm.period_eq K le_rfl) U _ p.1
  rw [plaquetteDefect, he]; exact hU (transferSite A p.1, p.2) hp
end YangMills.Construction.ColdStepAtMirrorFrames
end
