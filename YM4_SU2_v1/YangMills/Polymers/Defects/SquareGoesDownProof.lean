import YangMills.Minimizers.Defects.MeanOfAProductOfGroupVariablesProof
import YangMills.Polymers.Chains.CompositeMeanOfTheGeneratorsProof
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.SquareDescent
open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_replicate
  pathDisplacement_axisPath pathHolonomy_append pathHolonomy_reversePath)
open YangMills.Construction.BlockAverages YangMills.Construction.GroupMeans YangMills.Construction.LumpContours
namespace OneLevel
variable {F : BlockFrame}
def stepBond {j : ℕ} (y : F.Site j) (st : PathStep) : F.Site j × Fin 4 :=
  if st.2 then (y, st.1) else (y - unitStep j st.1, st.1)
def stepHolonomy {j : ℕ} (W : F.GaugeField j) (y : F.Site (j + 1)) (st : PathStep) :
    (Fin 4 → ℤ) × Equiv.Perm (Fin 4) → UnitQuaternion :=
  fun e => if st.2 then contourHolonomy W (stepBond y st) e
    else (contourHolonomy W (stepBond y st) e)⁻¹
theorem stepHolonomy_eq (j : ℕ) (hj : j < F.top) (W : F.GaugeField j) (y : F.Site (j + 1))
    (st : PathStep) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : stepHolonomy W y st e = legHolonomy W y e *
      pathHolonomy W (refineSite y + siteOfCoords j e.1) (List.replicate F.blockSide st) *
      (legHolonomy W (y + stepDisplacement (j + 1) st) e)⁻¹ := by
  obtain ⟨i, b⟩ := st
  cases b
  · simp only [stepHolonomy, stepBond, Bool.false_eq_true, if_false, stepDisplacement]
    rw [contourHolonomy_eq j hj, sub_add_cancel, ← sub_eq_add_neg]
    have h1 := pathHolonomy_reversePath W (List.replicate F.blockSide (i, true))
      (refineSite (y - unitStep (j + 1) i) + siteOfCoords j e.1)
    have e2 : reversePath (List.replicate F.blockSide (i, true)) =
        List.replicate F.blockSide (i, false) := by simp [reversePath, List.map_replicate]
    have e3 : refineSite (y - unitStep (j + 1) i) + siteOfCoords j e.1 +
        pathDisplacement j (List.replicate F.blockSide (i, true)) = refineSite y + siteOfCoords j e.1 := by
      rw [pathDisplacement_replicate]
      have := LumpContours.BlockLevels.refineSite_add_step j hj (y - unitStep (j + 1) i) (i, true)
      simp only [stepDisplacement, if_true, sub_add_cancel] at this ⊢; rw [this]; abel
    rw [e2, e3] at h1; simp only [h1, mul_inv_rev, inv_inv, mul_assoc]
  · simp only [contourHolonomy_eq j hj, stepHolonomy, stepBond, if_true, stepDisplacement]
def pathHolonomies {j : ℕ} (W : F.GaugeField j) :
    F.Site (j + 1) → List PathStep → List ((Fin 4 → ℤ) × Equiv.Perm (Fin 4) → UnitQuaternion)
  | _, [] => []
  | y, st :: r => stepHolonomy W y st :: pathHolonomies W (y + stepDisplacement (j + 1) st) r
theorem pointwiseProd_pathHolonomies (j : ℕ) (hj : j < F.top) (W : F.GaugeField j)
    (l : List PathStep) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : ∀ y : F.Site (j + 1), pointwiseProd
    (pathHolonomies W y l) e = legHolonomy W y e * pathHolonomy W (refineSite y + siteOfCoords j e.1)
    (l.flatMap (List.replicate F.blockSide)) * (legHolonomy W (y + pathDisplacement (j + 1) l) e)⁻¹ := by
  induction l with
  | nil => intro y; simp [pathHolonomies, pointwiseProd, pathHolonomy, pathDisplacement]
  | cons st r ih =>
    intro y; simp only [pathHolonomies, pointwiseProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, stepHolonomy_eq j hj, List.flatMap_cons, pathHolonomy_append, pathDisplacement_replicate,
      LumpContours.BlockLevels.refineSite_add_step j hj,
      add_right_comm (refineSite y) (F.blockSide • stepDisplacement j st)]
    simp only [pathDisplacement, List.map_cons, List.sum_cons, add_assoc, mul_assoc, inv_mul_cancel_left]
theorem flatMap_replicate_replicate (L n : ℕ) (st : PathStep) :
    (List.replicate n st).flatMap (List.replicate L) = List.replicate (n * L) st := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]
theorem squarePath_flatMap_replicate (L n : ℕ) (μ ν : Fin 4) :
    (squarePath n μ ν).flatMap (List.replicate L) = squarePath (n * L) μ ν := by
  simp only [squarePath, List.flatMap_append, flatMap_replicate_replicate]
theorem pathDisplacement_squarePath (j n : ℕ) (μ ν : Fin 4) : pathDisplacement (F := F) j (squarePath n μ ν) = 0 := by
  simp only [squarePath, pathDisplacement_append, pathDisplacement_replicate, stepDisplacement,
    if_true, Bool.false_eq_true, if_false]
  simp only [smul_neg]; abel
theorem average_allContours_fst (hL : Odd F.blockSide) (f : (Fin 4 → ℤ) → ℝ) :
    average (allContours F) (fun e => f e.1) = average (centredCube F.blockSide) f := by
  have h0 : ((centredCube F.blockSide).card : ℝ) ≠ 0 := by
    rw [centredCube_card_of_odd hL]; exact_mod_cast (pow_pos hL.pos 4).ne'
  simp only [average, allContours]; rw [Finset.sum_product, Finset.card_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]; push_cast
  norm_num [Nat.factorial]; field_simp
def bondSum {j : ℕ} (f : F.Site j × Fin 4 → ℝ) : F.Site j → List PathStep → ℝ
  | _, [] => 0
  | y, st :: r => f (stepBond y st) + bondSum f (y + stepDisplacement j st) r
theorem bondSum_append {j : ℕ} (f : F.Site j × Fin 4 → ℝ) (l l' : List PathStep) :
    ∀ y, bondSum f y (l ++ l') = bondSum f y l + bondSum f (y + pathDisplacement j l) l' := by
  induction l with
  | nil => intro y; simp [bondSum, pathDisplacement]
  | cons st r ih =>
    intro y; simp only [List.cons_append, bondSum, ih, pathDisplacement, List.map_cons, List.sum_cons, add_assoc]
theorem bondSum_replicate {j : ℕ} (f : F.Site j × Fin 4 → ℝ) (n : ℕ) (st : PathStep) :
    ∀ y, bondSum f y (List.replicate n st) = ∑ r ∈ Finset.range n, f (stepBond (y + r • stepDisplacement j st) st) := by
  induction n with
  | zero => intro y; simp [bondSum]
  | succ n ih =>
    intro y
    rw [List.replicate_add, bondSum_append, ih, pathDisplacement_replicate, Finset.sum_range_succ]
    simp [bondSum]
theorem bondSum_squarePath {j : ℕ} (f : F.Site j × Fin 4 → ℝ) (x : F.Site j) (n : ℕ)
    (μ ν : Fin 4) : bondSum f x (squarePath n μ ν) = sumAroundSquare f x n μ ν := by
  unfold squarePath sumAroundSquare; rw [bondSum_append, bondSum_append, bondSum_append]
  simp only [pathDisplacement_append, pathDisplacement_replicate, bondSum_replicate]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [stepBond, stepDisplacement, if_true, Bool.false_eq_true, if_false]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · refine congrArg (fun s => f (s, μ)) ?_; simp only [smul_neg, add_smul, one_smul]; abel
  · refine congrArg (fun s => f (s, ν)) ?_; simp only [smul_neg, add_smul, one_smul]; abel
theorem stepHolonomy_variance_and_direction (hL : Odd F.blockSide) {j : ℕ} (W : F.GaugeField j)
    (V : F.GaugeField (j + 1)) (y : F.Site (j + 1)) (st : PathStep) :
    variance (allContours F) (stepHolonomy W y st) = contourVariance W (stepBond y st) ∧
    ‖((linkValue V y st : UnitQuaternion) : ℍ[ℝ]) - meanDirection (allContours F) (stepHolonomy W y st)‖ ≤
      2 * Real.sqrt (blockFit W V (stepBond y st)) + 2 * contourVariance W (stepBond y st) := by
  have hI := allContours_nonempty hL
  have hf := norm_sub_meanDirection_le _ hI (contourHolonomy W (stepBond y st)) (V (stepBond y st).1 (stepBond y st).2)
  rw [BondMeans.quatAverage_allContours _ _ hL] at hf; obtain ⟨i, b⟩ := st
  cases b
  · obtain ⟨h1, h2⟩ := meanDirection_variance_inv _ hI (contourHolonomy W (stepBond y (i, false)))
    have h := (LumpContours.BlockLevels.norm_sub_inv_inv _ _).trans_le hf
    rw [← h1] at h; exact ⟨h2, h⟩
  · exact ⟨rfl, hf⟩

/-- The contour list records one mean direction per step. Accumulate the variance
    and the error in the product together as the path grows. -/
theorem pathHolonomies_bounds (hL : Odd F.blockSide) {j : ℕ} (W : F.GaugeField j)
    (V : F.GaugeField (j + 1)) (l : List PathStep) : ∀ y, (pathHolonomies W y l).length = l.length ∧
      ((pathHolonomies W y l).map (variance (allContours F))).sum = bondSum (contourVariance W) y l ∧
      ‖((pathHolonomy V y l : UnitQuaternion) : ℍ[ℝ]) -
        (prodMeanDirections (allContours F) (pathHolonomies W y l) : UnitQuaternion)‖ ≤
      bondSum (fun c => 2 * Real.sqrt (blockFit W V c) + 2 * contourVariance W c) y l := by
  induction l with
  | nil => intro y; simp [pathHolonomies, prodMeanDirections, pathHolonomy, bondSum]
  | cons st r ih =>
    intro y; obtain ⟨hlen, hvar, herr⟩ := ih (y + stepDisplacement (j + 1) st)
    obtain ⟨hv, hstep⟩ := stepHolonomy_variance_and_direction hL W V y st
    simp only [pathHolonomies, List.length_cons, List.map_cons, List.sum_cons, bondSum, pathHolonomy,
      hlen, hvar, hv, true_and]
    simp only [prodMeanDirections, List.map_cons, List.prod_cons] at herr ⊢
    exact (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add hstep herr)
theorem squareHolonomyDefect_le (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide) (W : F.GaugeField j)
    (V : F.GaugeField (j + 1)) (x : F.Site (j + 1)) (n : ℕ) (μ ν : Fin 4) : squareHolonomyDefect V x n μ ν ≤
    average (centredCube F.blockSide) (fun h => squareHolonomyDefect W (refineSite x + siteOfCoords j h)
    (n * F.blockSide) μ ν) + sumAroundSquare (fun c => 2 * Real.sqrt (blockFit W V c) +
    2 * contourVariance W c) x n μ ν + (2 * n : ℝ) * sumAroundSquare (contourVariance W) x n μ ν := by
  have h1 := norm_prodMeanDirections_sub_one_le _ (allContours_nonempty hL) (pathHolonomies W x (squarePath n μ ν))
  obtain ⟨hlenP, hvar, h2⟩ := pathHolonomies_bounds hL W V (squarePath n μ ν) x
  have h3 : average (allContours F)
    (fun e => ‖((pointwiseProd (pathHolonomies W x (squarePath n μ ν)) e : UnitQuaternion) : ℍ[ℝ]) - 1‖) =
    average (centredCube F.blockSide) (fun h => squareHolonomyDefect W
    (refineSite x + siteOfCoords j h) (n * F.blockSide) μ ν) := by
    rw [← average_allContours_fst hL]; congr 1; funext e
    rw [pointwiseProd_pathHolonomies j hj, pathDisplacement_squarePath, add_zero,
      squarePath_flatMap_replicate, BlockAverages.norm_coe_conj_sub_one]
    rfl
  rw [h3, hlenP, hvar, bondSum_squarePath] at h1
  rw [bondSum_squarePath] at h2
  have hlen : ((squarePath n μ ν).length : ℝ) / 2 = 2 * n := by
    simp only [squarePath, List.length_append, List.length_replicate]; push_cast; ring
  rw [hlen] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (prodMeanDirections (allContours F) (pathHolonomies W x (squarePath n μ ν)) : ℍ[ℝ]) _).trans
    ((add_le_add h2 h1).trans_eq (by ring))
end OneLevel
end YangMills.Construction.SquareDescent
end
