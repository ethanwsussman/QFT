import YangMills.Minimizers.Chains.DensityUnderAChangeOfFramingProof
import YangMills.Polymers.Chains.ChartOverAnotherTopProof
import YangMills.Minimizers.Chains.RegularityInSmallCoordinates
import YangMills.Minimizers.Chains.PlaquetteEdgeIncidence
noncomputable section
open scoped Quaternion

namespace YangMills.Construction.BlockAverages
def compositeMeanStatement : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    OnColdTopFields L c fun F m S s V =>
        ∀ U : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) U ≤ c →
          ∀ (ξ : F.Site 0 → imaginaryQuaternions), ∀ y ∈ S,
            ‖adjointAction (GaugeMap.frameChange S V y (cellCentre 0 y))⁻¹
                (gaugeGeneratorAtLevel (referenceFieldChain S V) U ξ F.top y) -
                GaugeMap.frameCellMean S V y (fun x => ξ x)‖ ≤
              C * (s + supWeightedNorm S δ (referenceFieldChain S V) U) *
                (cellSiteNorm 4 S (fun _ => 1) (fun x => ξ x) y / (GaugeMap.cellSideLength F : ℝ))

namespace GeneratorMeans
open LatticePaths GaugeMap LatticeFractionalIntegration
open scoped Classical
-- Blocks
def blockSite (L : ℕ) (v h : Lattice4) : Lattice4 := fun i => (L : ℤ) * v i + h i
theorem sum_blockSite {E : Type} [AddCommMonoid E] {L M : ℕ} (hL : Odd L) (hM : Odd M) (f : Lattice4 → E) :
    ∑ v ∈ centredCube M, ∑ h ∈ centredCube L, f (blockSite L v h) = ∑ w ∈ centredCube (L * M), f w :=
  (BlockAverages.centredCube_sum_digits hL hM f).symm
def blockAverage {E : Type} [AddCommGroup E] [Module ℝ E] (L : ℕ) (f : Lattice4 → E) (v : Lattice4) : E :=
  (1 / (L : ℝ) ^ 4) • ∑ h ∈ centredCube L, f (blockSite L v h)
theorem card_centredCube_real {L : ℕ} (hL : Odd L) : ((centredCube L).card : ℝ) = (L : ℝ) ^ 4 := by
  rw [card_centredCube hL]; push_cast; rfl
theorem norm_blockAverage_le {L : ℕ} (f : Lattice4 → ℍ[ℝ]) (v : Lattice4) :
    ‖blockAverage L f v‖ ≤ blockAverage L (fun w => ‖f w‖) v := by
  simp only [blockAverage, smul_eq_mul, norm_smul]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
theorem sum_pow_blockAverage_le {L M : ℕ} (hL : Odd L) (hM : Odd M) {a : Lattice4 → ℝ} (ha : ∀ w, 0 ≤ a w) (p : ℕ) :
    ∑ v ∈ centredCube M, blockAverage L a v ^ p ≤ (1 / (L : ℝ) ^ 4) * ∑ w ∈ centredCube (L * M), a w ^ p := by
  rw [← sum_blockSite hL hM, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  simpa only [blockAverage, smul_eq_mul, Finset.mul_sum] using Real.pow_arith_mean_le_arith_mean_pow
    (centredCube L) (fun _ => 1 / (L : ℝ) ^ 4) (fun h => a (blockSite L v h)) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, card_centredCube_real hL]; field_simp) (fun _ _ => ha _) p
section Recursion
variable {L n : ℕ}
def iteratedBlockAverage {E : Type} [AddCommGroup E] [Module ℝ E] (L : ℕ) (f : Lattice4 → E) : ℕ → Lattice4 → E
  | 0 => f
  | k + 1 => blockAverage L (iteratedBlockAverage L f k)
theorem blockSite_blockSite (L K : ℕ) (v h w : Lattice4) :
    blockSite K (blockSite L v h) w = blockSite (K * L) v (blockSite K h w) := funext fun i => by
  simp only [blockSite]; push_cast; ring
theorem iteratedBlockAverage_eq {E : Type} [AddCommGroup E] [Module ℝ E]
    (hL : Odd L) (f : Lattice4 → E) (k : ℕ) (v : Lattice4) : iteratedBlockAverage L f k v =
      (1 / ((L : ℝ) ^ k) ^ 4) • ∑ w ∈ centredCube (L ^ k), f (blockSite (L ^ k) v w) := by
  induction k generalizing v with
  | zero =>
    have h1 : centredCube (L ^ 0) = {(0 : Lattice4)} := by ext h; simp [centredCube, funext_iff]
    rw [h1, Finset.sum_singleton]
    have : blockSite (L ^ 0) v 0 = v := funext fun i => by simp [blockSite]
    rw [this]; simp [iteratedBlockAverage]
  | succ k ih =>
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
    show blockAverage L (iteratedBlockAverage L f k) v = _
    simp only [blockAverage, ih, ← Finset.smul_sum, smul_smul, blockSite_blockSite]
    rw [pow_succ L k, sum_blockSite (hL.pow (n := k)) hL (fun u => f (blockSite (L ^ k * L) v u))]
    congr 1; field_simp; ring
theorem norm_sub_average_le_of_steps (hL : Odd L) (hL5 : 5 ≤ L) (Φ : ℕ → Lattice4 → ℍ[ℝ]) (G : ℕ → Lattice4 → ℝ)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hG0 : ∀ j v, 0 ≤ G j v)
    (hstep : ∀ j, j < n → ∀ v ∈ centredCube (L ^ (n - (j + 1))), G j v ≤ 1 →
      ‖Φ (j + 1) v - blockAverage L (Φ j) v‖ ≤ G j v * blockAverage L (fun w => ‖Φ j w‖) v)
    (hG : ∀ j, j < n → ∑ v ∈ centredCube (L ^ (n - (j + 1))), G j v ^ 4 ≤ g ^ 4) :
    ‖Φ n 0 - (1 / ((L : ℝ) ^ n) ^ 4) • ∑ w ∈ centredCube (L ^ n), Φ 0 w‖ ≤
      2 * g * (1 / (L : ℝ) ^ n) * Real.sqrt (Real.sqrt (∑ w ∈ centredCube (L ^ n), ‖Φ 0 w‖ ^ 4)) := by
  have hLr : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  let r := 1 / (L : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr5 : r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hLr
  let P := iteratedBlockAverage L (Φ 0)
  let D (j : ℕ) := centredCube (L ^ (n - j))
  have hD : D n = {(0 : Lattice4)} := by ext w; simp [D, centredCube, funext_iff]
  have hp : P n 0 = (1 / ((L : ℝ) ^ n) ^ 4) • ∑ w ∈ centredCube (L ^ n), Φ 0 w := by
    unfold P; rw [iteratedBlockAverage_eq hL]; congr 1
    refine Finset.sum_congr rfl fun w _ => congrArg (Φ 0) ?_; funext i; simp [blockSite]
  rw [← hp]
  let A := Real.sqrt (∑ w ∈ D 0, ‖Φ 0 w‖ ^ 4); have hA : 0 ≤ A := Real.sqrt_nonneg _
  let B (j : ℕ) := r ^ (2 * j) * A; let E (j) := ∑ v ∈ D j, ‖Φ j v - P j v‖ ^ 2
  -- Propagate the fourth moment and the mean-square error together.
  have both j (hj : j ≤ n) : (∑ v ∈ D j, ‖P j v‖ ^ 4) ≤ (B j) ^ 2 ∧ E j ≤ 4 * g ^ 2 * B j := by
    induction j with
    | zero =>
      simp only [P, E, B, iteratedBlockAverage, sub_self, norm_zero, mul_zero,
        pow_zero, one_mul, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact ⟨le_of_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm, by positivity⟩
    | succ j ih =>
      obtain ⟨hQ, hE⟩ := ih (by omega)
      let p := blockAverage L (fun w => ‖P j w‖); let e := blockAverage L (fun w => ‖Φ j w - P j w‖)
      have bound (u : Lattice4 → ℝ) (hu : ∀ x, 0 ≤ u x) (k : ℕ) :
          ∑ v ∈ D (j + 1), blockAverage L u v ^ k ≤ r ^ 4 * ∑ w ∈ D j, u w ^ k := by
        have h := sum_pow_blockAverage_le hL (hL.pow (n := n - (j + 1))) hu k
        rwa [← pow_succ' L (n - (j + 1)), show n - (j + 1) + 1 = n - j by omega, ← one_div_pow] at h
      have hp4 : ∑ v ∈ D (j + 1), p v ^ 4 ≤ (B (j + 1)) ^ 2 := by
        refine (bound (fun w => ‖P j w‖) (fun _ => norm_nonneg _) 4).trans
          ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq ?_)
        unfold B; ring
      refine ⟨(Finset.sum_le_sum fun v _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_blockAverage_le (L := L) (P j) v) 4).trans hp4, ?_⟩
      have err (v) (hv : v ∈ D (j + 1)) :
          ‖Φ (j + 1) v - P (j + 1) v‖ ^ 2 ≤ 8 * e v ^ 2 + 2 * (G j v ^ 2 * p v ^ 2) := by
        have hG1 : G j v ≤ 1 := (le_of_pow_le_pow_left₀ (by norm_num) hg0
          ((Finset.single_le_sum (f := fun v => G j v ^ 4) (fun _ _ => by positivity) hv).trans (hG j hj))).trans hg1
        have hφ : blockAverage L (fun w => ‖Φ j w‖) v ≤ e v + p v := by
          simp only [e, p, blockAverage, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => norm_le_norm_sub_add _ _) (by positivity)
        have h₂ := norm_blockAverage_le (L := L) (fun w => Φ j w - P j w) v
        simp only [blockAverage, Finset.sum_sub_distrib, smul_sub] at h₂
        have h₃ : ‖Φ (j + 1) v - P (j + 1) v‖ ≤ 2 * e v + G j v * p v := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (blockAverage L (Φ j) v) _).trans
            ((add_le_add ((hstep j hj v hv hG1).trans (mul_le_mul_of_nonneg_left hφ (hG0 j v))) h₂).trans ?_)
          have he : 0 ≤ e v := (norm_nonneg _).trans h₂
          change G j v * (e v + p v) + e v ≤ _; linarith only [mul_le_of_le_one_left he hG1]
        exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans (by linarith only [sq_nonneg (2 * e v - G j v * p v)])
      have mixed : ∑ v ∈ D (j + 1), G j v ^ 2 * p v ^ 2 ≤ g ^ 2 * B (j + 1) := by
        refine le_of_sq_le_sq ?_ (by unfold B; positivity)
        refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ => show 0 ≤ G j v ^ 4 by positivity)
          (fun v _ => show 0 ≤ p v ^ 4 by positivity) (fun v _ => le_of_eq (by ring))).trans ?_
        refine (mul_le_mul (hG j hj) hp4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
        ring
      have ee := (bound (fun w => ‖Φ j w - P j w‖) (fun _ => norm_nonneg _) 2).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
      have ht := Finset.sum_le_sum err; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
      have hsc : 32 * r ^ 2 ≤ 2 := by linarith only [pow_le_pow_left₀ hr.le hr5 2]
      refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_left ee (by norm_num))
        (mul_le_mul_of_nonneg_left mixed (by norm_num))).trans ?_)
      rw [show B (j + 1) = r ^ 2 * B j by unfold B; ring]
      linarith only [mul_le_mul_of_nonneg_right hsc (show 0 ≤ g ^ 2 * r ^ 2 * B j by positivity)]
  have h := (both n le_rfl).2; unfold E at h
  rw [hD, Finset.sum_singleton] at h; refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
  change _ = (2 * g * (1 / (L : ℝ) ^ n) * Real.sqrt A) ^ 2; rw [mul_pow, Real.sq_sqrt hA, ← one_div_pow]
  unfold B r; ring
end Recursion
-- One Step
/-- Compare each differentiated path with its reference transport before
averaging. Normalization and the gauge rotation combine to inversion. -/
private theorem norm_generatorTerm_sub_le {δ : ℝ} (hδ : δ ≤ 1 / 2) {μ : ℍ[ℝ]} (hμ : ‖μ - 1‖ ≤ δ)
    (A B : UnitQuaternion) (v : ℍ[ℝ]) (hv : v.re = 0) (ha : ‖((A * B⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ δ) :
    ‖‖μ‖⁻¹ • pureComponent ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) *
      ((A : ℍ[ℝ]) * v * ((B⁻¹ : UnitQuaternion) : ℍ[ℝ]))) - adjointAction B v‖ ≤ 4 * δ * ‖v‖ := by
  have hr : 1 / 2 ≤ ‖μ‖ := by
    have h := norm_sub_norm_le (1 : ℍ[ℝ]) μ; rw [norm_one, norm_sub_rev] at h; linarith
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖μ‖⁻¹ • (((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) = μ⁻¹ := by
    apply mul_right_cancel₀ hμ0
    rw [smul_mul_assoc, ← mul_smul_comm, ← coe_polarUnit hμ0, GaugeFixing.coe_inv_mul_coe, inv_mul_cancel₀ hμ0]
  have hbound : ‖μ⁻¹‖ ≤ 2 := by rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hμ0) (by norm_num)]; linarith
  rw [← pureComponent_smul, ← smul_mul_assoc, hinv]
  let g := ((A * B⁻¹ : UnitQuaternion) : ℍ[ℝ]); let u := adjointAction B v
  have he : (A : ℍ[ℝ]) * v * ((B⁻¹ : UnitQuaternion) : ℍ[ℝ]) = g * u := by
    simp only [g, u, adjointAction, Submonoid.coe_mul, mul_assoc]
    rw [← mul_assoc ((B⁻¹ : UnitQuaternion) : ℍ[ℝ]) (B : ℍ[ℝ]), GaugeFixing.coe_inv_mul_coe, one_mul]
  rw [he]; have hp := norm_pureComponent_le (μ⁻¹ * (g * u) - u)
  have hreal : u.re = 0 := re_adjointAction _ hv
  rw [pureComponent_sub, pureComponent_of_re_eq_zero hreal] at hp; refine hp.trans ?_
  have hg := norm_sub_le_of_le ha hμ; rw [sub_sub_sub_cancel_right] at hg
  have e : μ⁻¹ * (g * u) - u = μ⁻¹ * (g - μ) * u := by
    rw [mul_sub, inv_mul_cancel₀ hμ0, sub_mul, one_mul, mul_assoc]
  rw [e, norm_mul, norm_mul, show ‖u‖ = ‖v‖ from norm_adjointAction _ _]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul hbound hg (norm_nonneg _) (by norm_num)).trans (by linarith)
variable {F : BlockFrame}

-- Frames
def cellSite (y : F.Cell) (j : ℕ) (v : Lattice4) : F.Site j := cellCentre j y + siteOfCoords j v
theorem refineSite_cellSite_add {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Cell) (v h : Lattice4) :
    refineSite (cellSite y (j + 1) v) + siteOfCoords j h = cellSite y j (blockSite F.blockSide v h) := by
  simp only [cellSite]
  rw [refineSite_add j hj, LocalQuarticNorms.refineSite_cellCentre j hj, add_assoc, ← siteOfCoords_add]; rfl
def blockDeviation (R : F.FieldChain) (U : ChainChart F) (y : F.Cell) (j : ℕ) (v : Lattice4) : ℝ :=
  GaugeChange.blockQuarticRoot (fun b => normSubOne (chartGap R U j b.1 b.2)) (cellSite y (j + 1) v)
theorem blockDeviation_nonneg (R : F.FieldChain) (U : ChainChart F) (y : F.Cell) (j : ℕ) (v : Lattice4) :
    0 ≤ blockDeviation R U y j v := GaugeChange.blockQuarticRoot_nonneg _ _
theorem sum_blockDeviation_le (hodd : Odd F.blockSide) {S : Finset F.Cell} {y : F.Cell} (hy : y ∈ S)
    (R : F.FieldChain) (U : ChainChart F) {j : ℕ} (hj : j < F.top) :
    ∑ v ∈ centredCube (F.blockSide ^ (F.top - (j + 1))), blockDeviation R U y j v ^ 4 ≤
      ∑ b ∈ innerBonds (cellBall S y 1) j, normSubOne (chartGap R U j b.1 b.2) ^ 4 := by
  refine le_trans ?_ (GaugeChange.sum_blockQuarticRoot_le (cellBall S y 1) hodd hj
    (fun b => normSubOne (chartGap R U j b.1 b.2)))
  refine FinitePowerEstimates.sum_comp_le_of_injOn (T := cellSite y (j + 1))
    (g := fun x => GaugeChange.blockQuarticRoot (fun b => normSubOne (chartGap R U j b.1 b.2)) x ^ 4)
    ?_ ?_ (fun _ _ => by positivity)
  · exact @fun a ha b hb e => (cellCentre_offset_injective hodd.pos (j := j + 1) (y := y) (y' := y) ha hb e).2
  · exact fun v hv => mem_sitesOfCells.2 ⟨y, Finset.mem_filter.2 ⟨hy, by simp [cellSupDist]⟩, v, hv, rfl⟩
def framedGenerator (S : Finset F.Cell) (V : F.GaugeField F.top) (U : ChainChart F) (ξ : F.Site 0 →
    imaginaryQuaternions) (y : F.Cell) (j : ℕ) (v : Lattice4) : ℍ[ℝ] := adjointAction (frameChange S V y
    (baseSite (cellSite y j v)))⁻¹ (gaugeGeneratorAtLevel (referenceFieldChain S V) U ξ j (cellSite y j v))
theorem re_gaugeGeneratorAtLevel (R : F.FieldChain) (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions)
    (j : ℕ) (x : F.Site j) : (gaugeGeneratorAtLevel R U ξ j x).re = 0 := by
  cases j with
  | zero => exact (ξ x).2
  | succ j => simp only [gaugeGeneratorAtLevel]; simp [re_pureComponent]
open NearBlockMean in
private theorem generator_mean (L : ℕ) (g : UnitQuaternion) (μ : ℍ[ℝ]) (f : Lattice4 → Equiv.Perm (Fin 4) → ℍ[ℝ]) :
    adjointAction g (‖μ‖⁻¹ • pureComponent
      ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * cubePermMean L f)) =
    cubePermMean L (fun h π => adjointAction g (‖μ‖⁻¹ • pureComponent
      ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * f h π))) := by
  let T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => adjointAction g
        (‖μ‖⁻¹ • pureComponent ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * x))
      map_add' := fun x y => by
        rw [mul_add, pureComponent_add, smul_add, BlockAverages.adjointAction_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, mul_smul_comm, pureComponent_smul, BlockAverages.adjointAction_smul]
        rw [smul_comm] }
  exact map_cubePermMean L T f
open NearBlockMean in
private theorem generator_step_mean (R : F.FieldChain) (U : ChainChart F)
    (ξ : F.Site 0 → imaginaryQuaternions) (j : ℕ) (y : F.Site (j+1)) (g : UnitQuaternion) :
    let X := chartField R U j
    let x := refineSite y
    let μ := relativePathAverage X (R j) y
    adjointAction g (gaugeGeneratorAtLevel R U ξ (j+1) y) =
      cubePermMean F.blockSide (fun h π => adjointAction g (‖μ‖⁻¹ • pureComponent
        ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * ((pathHolonomy X x (axisPath h π) : ℍ[ℝ]) *
            gaugeGeneratorAtLevel R U ξ j (x + siteOfCoords j h) *
            (((pathHolonomy (R j) x (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ]))))) := by
  intro X x μ
  rw [gaugeGeneratorAtLevel]
  exact generator_mean F.blockSide g μ fun h π =>
    (pathHolonomy X x (axisPath h π) : ℍ[ℝ]) * gaugeGeneratorAtLevel R U ξ j (x + siteOfCoords j h) *
      (((pathHolonomy (R j) x (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ])

private theorem norm_transport_sub_framedGenerator_le (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {V : F.GaugeField F.top} (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions)
    {y : F.Cell} (hy : y ∈ S) {j : ℕ} (hj : j < F.top) {v : Lattice4}
    (hv : v ∈ centredCube (F.blockSide ^ (F.top - (j + 1)))) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbond : ∀ b ∈ innerBonds (cellBall S y 10) j,
      unitDeviation (referenceInPatchFrame S V y j b.1 b.2) ≤ κ)
    {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    let R := referenceFieldChain S V
    let y' := cellSite y (j + 1) v
    let x0 := refineSite y'
    let B := pathHolonomy (R j) x0 (axisPath h π)
    let z := gaugeGeneratorAtLevel R U ξ j (x0 + siteOfCoords j h)
    let f0 := frameChange S V y (baseSite y')
    let Φ := framedGenerator S V U ξ y j (blockSite F.blockSide v h)
    ‖adjointAction f0⁻¹ (adjointAction B z) - Φ‖ ≤ 2 * (2 * (F.blockSide : ℝ) * κ) * ‖Φ‖ := by
  intro R y' x0 B z f0 Φ
  have hsite : x0 + siteOfCoords j h = cellSite y j (blockSite F.blockSide v h) := refineSite_cellSite_add hj y v h
  let H := pathHolonomy (referenceInPatchFrame S V y j) x0 (axisPath h π)
  have hg := GaugeFixing.pathHolonomy_gaugeTransform
    (fun x : F.Site j => (frameChange S V y (baseSite x))⁻¹) (R j) (axisPath h π) x0
  rw [GaugeFixing.pathDisplacement_axisPath, hsite, inv_inv,
    show baseSite x0 = baseSite y' from baseSite_refineSite j hj y'] at hg
  have e : H = f0⁻¹ * B * frameChange S V y (baseSite (cellSite y j (blockSite F.blockSide v h))) := hg
  have turn : adjointAction H Φ = adjointAction f0⁻¹ (adjointAction B z) := by
    unfold Φ framedGenerator
    rw [e, ← BlockAverages.adjointAction_mul, mul_inv_cancel_right, BlockAverages.adjointAction_mul]
    simp only [z, hsite]; rfl
  rw [← turn]
  have hymem : y' ∈ sitesOfCells (cellBall S y 10) (j + 1) :=
    mem_sitesOfCells.2 ⟨y, Finset.mem_filter.2 ⟨hy, by simp [cellSupDist]⟩, v, hv, rfl⟩
  have hframe := GaugeChange.normSubOne_axisPath_of_bonds hodd hj
    (referenceInPatchFrame S V y j) (fun _ _ => 1) hymem hκ
    (fun b hb => by simpa only [normSubOne, unitDeviation, inv_one, mul_one] using hbond b hb) hh π
  simp only [ChartOverTop.pathHolonomy_one, inv_one, mul_one] at hframe
  exact (BlockLines.norm_adjointAction_sub_le _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hframe (by norm_num)) (norm_nonneg _))

open NearBlockMean in
theorem norm_framedGenerator_step_le (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {V : F.GaugeField F.top} {U : ChainChart F} {ξ : F.Site 0 → imaginaryQuaternions}
    {y : F.Cell} (hy : y ∈ S) {j : ℕ} (hj : j < F.top) {v : Lattice4}
    (hv : v ∈ centredCube (F.blockSide ^ (F.top - (j + 1)))) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : 2 * (F.blockSide : ℝ) * blockDeviation (referenceFieldChain S V) U y j v ≤ 1 / 2)
    (hbond : ∀ b ∈ innerBonds (cellBall S y 10) j, unitDeviation (referenceInPatchFrame S V y j b.1 b.2) ≤ κ) :
    ‖framedGenerator S V U ξ y (j + 1) v - blockAverage F.blockSide (framedGenerator S V U ξ y j) v‖ ≤
      (4 * (2 * (F.blockSide : ℝ) * blockDeviation (referenceFieldChain S V) U y j v) +
          2 * (2 * (F.blockSide : ℝ) * κ)) *
        blockAverage F.blockSide (fun w => ‖framedGenerator S V U ξ y j w‖) v := by
  let R := referenceFieldChain S V
  let ε := blockDeviation R U y j v; let X := chartField R U j
  let y' := cellSite y (j + 1) v; let x0 := refineSite y'
  have hsite (h) : x0 + siteOfCoords j h = cellSite y j (blockSite F.blockSide v h) := refineSite_cellSite_add hj y v h
  let A (h π) := pathHolonomy X x0 (axisPath h π)
  let B (h π) := pathHolonomy (R j) x0 (axisPath h π)
  let ξj (h) := gaugeGeneratorAtLevel R U ξ j (x0 + siteOfCoords j h)
  let f0 := frameChange S V y (baseSite y')
  let μ := relativePathAverage X (R j) y'
  let Φ (h) := framedGenerator S V U ξ y j (blockSite F.blockSide v h)
  let term (h π) := adjointAction f0⁻¹ (‖μ‖⁻¹ • pureComponent ((((polarUnit μ)⁻¹ : UnitQuaternion) : ℍ[ℝ]) *
      ((A h π : ℍ[ℝ]) * ξj h * (((B h π)⁻¹ : UnitQuaternion) : ℍ[ℝ]))))
  have close (h) (hh : h ∈ centredCube F.blockSide) (π) :
      ‖((A h π * (B h π)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 2 * (F.blockSide : ℝ) * ε :=
    GaugeChange.normSubOne_axisPath_discrepancy_le X (R j) y' (blockDeviation_nonneg R U y j v)
      (fun _ ha _ hk => GaugeChange.le_blockQuarticRoot (fun b => normSubOne (chartGap R U j b.1 b.2)) y' ha hk) hh π
  have hμ : ‖μ - 1‖ ≤ 2 * (F.blockSide : ℝ) * ε :=
    norm_mean_sub_const_le hodd (fun h π => ((A h π * (B h π)⁻¹ : UnitQuaternion) : ℍ[ℝ])) 1 close
  -- Transport and projection are linear, so they commute with the path average.
  have gen : framedGenerator S V U ξ y (j + 1) v = cubePermMean F.blockSide term :=
    generator_step_mean R U ξ j y' f0⁻¹
  let D := 4 * (2 * (F.blockSide : ℝ) * ε) + 2 * (2 * (F.blockSide : ℝ) * κ)
  have avg : blockAverage F.blockSide (framedGenerator S V U ξ y j) v =
      cubePermMean F.blockSide (fun h _ => Φ h) := (mean_of_offset F.blockSide Φ).symm
  rw [gen, avg, ← mean_sub]
  refine (norm_mean_le_offset (b := fun h => D * ‖Φ h‖) (fun h hh π => ?_)).trans_eq ?_
  · have hnorm : ‖ξj h‖ = ‖Φ h‖ := by simp only [ξj, Φ, framedGenerator, norm_adjointAction, hsite]; rfl
    have hdiff := norm_generatorTerm_sub_le hsmall hμ (A h π) (B h π) (ξj h)
      (re_gaugeGeneratorAtLevel _ _ _ _ _) (close h hh π)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (adjointAction f0⁻¹ (adjointAction (B h π) (ξj h))) _).trans ?_
    unfold term D; rw [add_mul, ← adjointAction_sub, norm_adjointAction]
    rw [hnorm] at hdiff; refine add_le_add hdiff ?_
    -- The remaining transport is the holonomy in the patch frame.
    exact norm_transport_sub_framedGenerator_le hodd U ξ hy hj hv hκ hbond hh π
  · change _ = D * (1 / (F.blockSide : ℝ) ^ 4 * ∑ h ∈ centredCube F.blockSide, ‖Φ h‖)
    rw [← Finset.mul_sum, mul_left_comm]
theorem add_pow_four_le_eight_mul {a b : ℝ} : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) (add_sq_le_two_mul a b) 2, sq_nonneg (a ^ 2 - b ^ 2)]
-- Final
theorem frameCellMean_eq (hodd : Odd F.blockSide) {S : Finset F.Cell} {y : F.Cell} (V : F.GaugeField F.top)
    (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions) (he : ∀ i, closedOrthant S y i = 1 ∨
    closedOrthant S y i = -1) : frameCellMean S V y (fun x => ξ x) = (1 / ((F.blockSide : ℝ) ^ F.top) ^ 4) •
    ∑ w ∈ centredCube (F.blockSide ^ F.top), framedGenerator S V U ξ y 0 w := by
  rw [frameCellMean, PatchPotentials.cellSideLength_cast, PatchPotentials.sum_cellOffsets_patchSite hodd he
    (fun x => adjointAction (frameChange S V y x)⁻¹ (ξ x : ℍ[ℝ]))]
  simp only [framedGenerator, CellBumps.baseSite_zero, gaugeGeneratorAtLevel, cellSite]
theorem sqrt_sqrt_sum_le_cellSiteNorm (hodd : Odd F.blockSide) {S : Finset F.Cell} {y : F.Cell} (hy : y ∈ S)
    (V : F.GaugeField F.top) (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions) :
    Real.sqrt (Real.sqrt (∑ w ∈ centredCube (F.blockSide ^ F.top), ‖framedGenerator S V U ξ y 0 w‖ ^ 4)) ≤
      cellSiteNorm 4 S (fun _ => 1) (fun x => ξ x) y := by
  rw [PatchPotentials.cellSiteNorm_eq hodd hy]
  have e (w) : ‖framedGenerator S V U ξ y 0 w‖ = ‖(ξ (cellSite y 0 w) : ℍ[ℝ])‖ := norm_adjointAction _ _
  have hB : 0 ≤ ∑ w ∈ centredCube (F.blockSide ^ F.top), ‖(ξ (cellSite y 0 w) : ℍ[ℝ])‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hp (t : ℝ) : t ^ (4 : ℝ) = t ^ 4 := Real.rpow_ofNat t 4; simp only [e, one_mul, hp, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hB]; norm_num [cellSite]
theorem sum_stepBound_pow_four_le {M : ℕ} (hM : Odd M) {Lr ls : ℝ} (hLr : 0 ≤ Lr) (hs : Lr * ls * (M : ℝ) = 1)
    (bs : Lattice4 → ℝ) {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hsum : ∑ v ∈ centredCube M, bs v ^ 4 ≤ B ^ 4) :
    ∑ v ∈ centredCube M, (4 * (2 * Lr * bs v) + 2 * (2 * Lr * (a * ls))) ^ 4 ≤ (8 * Lr * B + 4 * a) ^ 4 := by
  refine GaugeChange.sum_add_pow_four_le _ (fun v => 4 * (2 * Lr * bs v))
    (fun _ => 2 * (2 * Lr * (a * ls))) (by positivity) (by positivity) ?_ ?_
  · simp only [mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)).trans_eq
      (by ring)
  · rw [Finset.sum_const, nsmul_eq_mul, card_centredCube_real hM, ← mul_pow]
    exact le_of_eq (congrArg (fun t : ℝ => t ^ 4) (by linear_combination 4 * a * hs))
theorem blockSide_mul_levelScale (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top) :
    (F.blockSide : ℝ) * levelScale F j * ((F.blockSide ^ (F.top - (j + 1)) : ℕ) : ℝ) = 1 := by
  have hL : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hodd.pos.ne'
  rw [mul_comm (F.blockSide : ℝ), ReferenceBounds.levelScale_mul_blockSide hodd.pos hj]
  simp only [levelScale, one_div, inv_pow, Nat.cast_pow]; exact inv_mul_cancel₀ (pow_ne_zero _ hL)
end GeneratorMeans
open GeneratorMeans LatticePaths GaugeMap LatticeFractionalIntegration in
theorem compositeMeanStatement_holds (hC : levelGapNearCellStatement)
    (hB : referenceBoundsStatement) : compositeMeanStatement := by
  obtain ⟨⟨C₁, hC₁, L0, hco⟩, ⟨C₂, c₂, L1, hC₂, hc₂, hbd⟩⟩ := hC, hB
  refine ⟨max (max L0 L1) 5, fun L hodd hL del hdel _ => ?_⟩
  obtain ⟨⟨hL0, hL1⟩, hL5⟩ := (max_le_iff.mp hL).imp max_le_iff.mp id; obtain ⟨c₁, hc₁, hco'⟩ := hco L hodd hL0
  have hLr : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
  have hLr0 : (0 : ℝ) < (L : ℝ) := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (3 * del) := ⟨_, rfl⟩; have he0 : 0 < e := he ▸ Real.exp_pos _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * (L : ℝ) * C₁ * e + 4 * C₂ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min (c₁ / e) c₂) (1 / (2 * K)) := ⟨_, rfl⟩
  have hcpos : 0 < c := hcdef.symm ▸ lt_min (lt_min (by positivity) hc₂) (by positivity)
  obtain ⟨⟨hsc1, hsc2⟩, hsc3⟩ := (le_min_iff.mp hcdef.le).imp le_min_iff.mp id
  refine ⟨c, 2 * K, hcpos, by positivity, fun F m S hFL hamb hm hreg s V hs hsc hcold U hU ξ y hy => ?_⟩
  subst hFL; obtain ⟨N, hN⟩ : ∃ N : ℝ, N = supWeightedNorm S del (referenceFieldChain S V) U := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = localNorm S (referenceFieldChain S V) U (constOneWeights F) y := ⟨_, rfl⟩
  rw [← hN] at hU ⊢
  have hβ0 : 0 ≤ β := by rw [hβd]; exact Real.sqrt_nonneg _
  have hβ : β ≤ e * N := by rw [hβd, hN, he]; exact CoordinateSeminorms.localNorm_le_supWeightedNorm S _ U hdel.le y
  have hN0 : 0 ≤ N := nonneg_of_mul_nonneg_right (hβ0.trans hβ) he0
  have hsc₁ : c ≤ c₁ := hsc1.trans (div_le_self hc₁.le (by rw [he]; exact Real.one_le_exp (by positivity)))
  have hβ₁ : β ≤ c₁ := hβ.trans ((le_div_iff₀' he0).mp (hU.trans hsc1))
  have hgap := hco' F m S rfl hamb hm hreg s V hs (hsc.trans hsc₁) hcold U y β hy hβ0 hβ₁ hβd.symm.le
  have hbond := (hbd F m S hodd hL1 hamb hm hreg s V hs (hsc.trans hsc2) hcold).1
  have hsign := (closedOrthant_spec hreg (by omega : 32 ≤ m) y).1
  have hB0 : 0 ≤ C₁ * β := by positivity
  have ha0 : 0 ≤ C₂ * s := by positivity
  have hg1 : K * (s + N) ≤ 1 := by
    apply (le_div_iff₀' hK0).mp
    have h : 1 / (2 * K) + 1 / (2 * K) = 1 / K := by field_simp; norm_num
    linarith only [h, hsc, hU, hsc3]
  have hls0 (j) : 0 ≤ levelScale F j := by unfold levelScale; positivity
  have hbs : ∀ j, j < F.top → ∑ v ∈ centredCube (F.blockSide ^ (F.top - (j + 1))),
      blockDeviation (referenceFieldChain S V) U y j v ^ 4 ≤ (C₁ * β) ^ 4 :=
    fun j hj => (sum_blockDeviation_le hodd hy _ U hj).trans (hgap j hj).1
  have res := norm_sub_average_le_of_steps (n := F.top) hodd hL5 (framedGenerator S V U ξ y)
    (fun j v => 4 * (2 * (F.blockSide : ℝ) * blockDeviation (referenceFieldChain S V) U y j v) +
      2 * (2 * (F.blockSide : ℝ) * ((C₂ * s) * levelScale F j)))
    (by positivity : 0 ≤ K * (s + N)) hg1
    (fun j v => by
      have := blockDeviation_nonneg (referenceFieldChain S V) U y j v; have := hls0 j
      positivity)
    (fun j hj v hv hsmall => by
      refine norm_framedGenerator_step_le hodd hy hj hv (mul_nonneg ha0 (hls0 j)) ?_
        (ReferenceBounds.on_cellBall hamb hodd hbond j hj y hy)
      have hpos : 0 ≤ 2 * (F.blockSide : ℝ) * (C₂ * s * levelScale F j) :=
        mul_nonneg (by positivity) (mul_nonneg ha0 (hls0 j))
      linarith only [hsmall, hpos])
    (fun j hj => by
      refine (sum_stepBound_pow_four_le (hodd.pow (n := F.top - (j + 1))) (Nat.cast_nonneg F.blockSide)
        (blockSide_mul_levelScale hodd hj) (fun v => blockDeviation (referenceFieldChain S V) U y j v)
        hB0 ha0 (hbs j hj)).trans (pow_le_pow_left₀ (by positivity) ?_ 4)
      have h2 : 0 ≤ 8 * (F.blockSide : ℝ) * C₁ * e * s := by positivity
      have h3 : 0 ≤ 4 * C₂ * N := by positivity
      rw [hK]
      linarith only [(mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 8 * (F.blockSide : ℝ) * C₁)), h2, h3])
  have htop : framedGenerator S V U ξ y F.top 0 = adjointAction (frameChange S V y (cellCentre 0 y))⁻¹
        (gaugeGeneratorAtLevel (referenceFieldChain S V) U ξ F.top y) := by
    have hat : cellSite y F.top (0 : Lattice4) = y := by
      simp only [cellCentre_top, siteOfCoords_zero, add_zero, cellSite]
    rw [framedGenerator, hat, _root_.YangMills.Construction.ReferenceBounds.baseSite_cell]
  rw [← htop, frameCellMean_eq hodd V U ξ hsign, PatchPotentials.cellSideLength_cast]
  refine res.trans ((mul_le_mul_of_nonneg_left (sqrt_sqrt_sum_le_cellSiteNorm hodd hy V U ξ)
    (by positivity)).trans_eq ?_)
  ring
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.PatchCurls
open BlockAverages BlockAverages.PatchLocality PatchForms GaugeMap
  LatticeFractionalIntegration
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
theorem plaquetteHolonomy_eq (X : F.GaugeField 0) (x : F.Site 0) (μ ν : Fin 4) : plaquetteHolonomy X (x, μ, ν) =
      X x μ * X (x + unitStep 0 μ) ν * (X (x + unitStep 0 ν) μ)⁻¹ * (X x ν)⁻¹ := BlockAverages.plaquetteHolonomy_eq_four_edges X x μ ν
theorem mem_orientedPlaquettesOf {P : Finset Lattice4} {p : Lattice4 × Fin 4 × Fin 4}
    (hp : p ∈ orientedPlaquettesOf P) : p.1 ∈ P ∧ p.2.1 ≠ p.2.2 ∧ p.1 + basisVector p.2.1 ∈
    P ∧ p.1 + basisVector p.2.2 ∈ P ∧ p.1 + basisVector p.2.1 + basisVector p.2.2 ∈ P := by
  have := Finset.mem_filter.1 hp; exact ⟨(Finset.mem_product.1 this.1).1, this.2⟩
def firstBond (p : Lattice4 × Fin 4 × Fin 4) : Lattice4 × Fin 4 := (p.1, p.2.1)
def secondBond (p : Lattice4 × Fin 4 × Fin 4) : Lattice4 × Fin 4 := (p.1 + basisVector p.2.1, p.2.2)
def thirdBond (p : Lattice4 × Fin 4 × Fin 4) : Lattice4 × Fin 4 := (p.1 + basisVector p.2.2, p.2.1)
def fourthBond (p : Lattice4 × Fin 4 × Fin 4) : Lattice4 × Fin 4 := (p.1, p.2.2)
def boundarySum (f : Lattice4 × Fin 4 → ℝ) (p : Lattice4 × Fin 4 × Fin 4) : ℝ :=
  f (firstBond p) + f (secondBond p) + f (thirdBond p) + f (fourthBond p)
theorem bonds_mem_bondsOf {P : Finset Lattice4} {p : Lattice4 × Fin 4 × Fin 4} (hp : p ∈ orientedPlaquettesOf P) :
    firstBond p ∈ bondsOf P ∧ secondBond p ∈ bondsOf P ∧ thirdBond p ∈ bondsOf P ∧ fourthBond p ∈ bondsOf P := by
  obtain ⟨h0, -, h1, h2, h3⟩ := mem_orientedPlaquettesOf hp
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h0, Finset.mem_univ _⟩, h1⟩,
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩, h3⟩,
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, Finset.mem_univ _⟩, ?_⟩,
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h0, Finset.mem_univ _⟩, h2⟩⟩
  show p.1 + basisVector p.2.2 + basisVector p.2.1 ∈ P
  have c : p.1 + basisVector p.2.2 + basisVector p.2.1 = p.1 + basisVector p.2.1 + basisVector p.2.2 := by abel
  exact c.symm ▸ h3
theorem sum_boundarySum_le_twelve {P : Finset Lattice4} (f : Lattice4 × Fin 4 → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ p ∈ orientedPlaquettesOf P, boundarySum f p ≤ 12 * ∑ b ∈ bondsOf P, f b := by
  have h := PlaquetteIncidence.sum_oriented_edges_le basisVector (orientedPlaquettesOf P) (bondsOf P) f hf
    (fun _ hp => (mem_orientedPlaquettesOf hp).2.1) (fun _ hp => bonds_mem_bondsOf hp)
  norm_num at h; exact h
end YangMills.Construction.PatchCurls
end
