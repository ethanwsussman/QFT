import YangMills.Minimizers.Defects.TreeGaugeOfAField
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.NearlyConstantKernel
section
variable {ι : Type}
def kernelRow (s : Finset ι) (u : ι → ℝ) (e : ι → ι → ℍ[ℝ]) (f : ι → ℍ[ℝ]) (i : ι) : ℍ[ℝ] :=
  ∑ k ∈ s, (u k : ℍ[ℝ]) * (e i k * f k)
def perturbationMean (s : Finset ι) (u : ι → ℝ) (e : ι → ι → ℍ[ℝ]) (f : ι → ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i ∈ s, (u i : ℍ[ℝ]) * kernelRow s u e f i
def eigenStep (s : Finset ι) (u : ι → ℝ) (e : ι → ι → ℍ[ℝ]) (f : ι → ℍ[ℝ]) (i : ι) : ℍ[ℝ] :=
  1 + kernelRow s u e f i - f i * perturbationMean s u e f
end
def EigenvectorNearOne : Prop := ∀ (N : ℕ) (B : ℝ), 0 ≤ B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (A ι : Type) [AddCommGroup A] (len : A → ℝ) (D : Set A) (s : Finset ι) (w : ι → A → ℝ) (e : ι → ι → ℍ[ℝ]) (ε : ℝ),
      (∀ a, 0 ≤ len a) → s.card ≤ N → 0 ≤ ε → ε ≤ c → (∀ i ∈ s, ∀ k ∈ s, ‖e i k‖ ≤ ε) →
      (∀ i ∈ s, FiniteDifferences.FiniteDiffBound len 3 D B (w i)) → (∀ x ∈ D, ∑ i ∈ s, w i x = 1) → ∃ f : A → ι → ℍ[ℝ],
        (∀ i ∈ s, FiniteDifferences.FiniteDiffBound len 3 D (C * ε) (fun x => f x i - 1)) ∧
        (∀ x ∈ D, ∑ i ∈ s, (w i x : ℍ[ℝ]) * f x i = 1) ∧ (∀ x ∈ D, ∀ i ∈ s,
          1 + kernelRow s (fun i => w i x) e (f x) i = f x i * (1 + perturbationMean s (fun i => w i x) e (f x)))

open FiniteDifferences
def realToQuaternionHom : ℝ →+ ℍ[ℝ] := AddMonoidHom.mk' (fun r => (r : ℍ[ℝ])) (fun a b => by simp)
theorem sum_coe_real {ι : Type} (t : Finset ι) (f : ι → ℝ) : ∑ i ∈ t, (f i : ℍ[ℝ]) = ((∑ i ∈ t, f i : ℝ) : ℍ[ℝ]) := by
  exact (map_sum realToQuaternionHom f t).symm
section Pointwise
variable {ι : Type} {s : Finset ι} {u : ι → ℝ} {e : ι → ι → ℍ[ℝ]} {η : ℝ}
theorem norm_convexCombination_le (hu : ∀ i ∈ s, 0 ≤ u i) (hs : ∑ i ∈ s, u i = 1) {g : ι → ℍ[ℝ]} {d : ℝ}
    (hg : ∀ i ∈ s, u i ≠ 0 → ‖g i‖ ≤ d) : ‖∑ i ∈ s, (u i : ℍ[ℝ]) * g i‖ ≤ d := by
  calc
    _ ≤ ∑ i ∈ s, u i * d := norm_sum_le_of_le _ fun i hi => by
        rw [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (hu i hi)]
        by_cases h : u i = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hg i hi h) (hu i hi)
    _ = d := by rw [← Finset.sum_mul, hs, one_mul]
theorem kernelRow_sub (g g' : ι → ℍ[ℝ]) (i : ι) :
    kernelRow s u e g i - kernelRow s u e g' i = kernelRow s u e (g - g') i := by
  simp only [kernelRow, ← Finset.sum_sub_distrib, mul_sub, Pi.sub_apply]
theorem perturbationMean_sub (g g' : ι → ℍ[ℝ]) :
    perturbationMean s u e g - perturbationMean s u e g' = perturbationMean s u e (g - g') := by
  simp only [perturbationMean, ← Finset.sum_sub_distrib, ← mul_sub, kernelRow_sub]
end Pointwise
section Bounds
variable {A ι : Type} [AddCommGroup A] {len : A → ℝ}
theorem finiteDiffBound_coe {k : ℕ} {D : Set A} {B : ℝ} {f : A → ℝ} (h : FiniteDiffBound len k D B f) :
    FiniteDiffBound len k D B (fun x => ((f x : ℝ) : ℍ[ℝ])) :=
  (h.map realToQuaternionHom fun w => by simp [realToQuaternionHom]).congr fun _ => rfl
def eigenStepIterate (s : Finset ι) (w : ι → A → ℝ) (e : ι → ι → ℍ[ℝ]) : ℕ → A → ι → ℍ[ℝ]
  | 0, _, _ => 1
  | n + 1, x, i => eigenStep s (fun i => w i x) e (eigenStepIterate s w e n x) i
theorem sum_coe_eq_one {s : Finset ι} {u : ι → ℝ} (hs : ∑ i ∈ s, u i = 1) : ∑ i ∈ s, (u i : ℍ[ℝ]) = 1 := by
  rw [sum_coe_real, hs, Quaternion.coe_one]
end Bounds
theorem eigenvectorNearOne_holds : EigenvectorNearOne := fun K Bw hBw => by
  set c1 : ℝ := (K : ℝ) * (64 * Bw) with hc1; set c2 : ℝ := (K : ℝ) * (8 * Bw * c1) with hc2
  set C : ℝ := 2 * (c1 + 32 * c2) + 1 with hC; have hCpos : 0 < C := by positivity
  refine ⟨1 / C, C, by positivity, hCpos, ?_⟩; intro A ι _ len D s w e η hl hK hη0 hηc he hw hw1
  have hCη : C * η ≤ 1 := by rwa [mul_comm, ← le_div_iff₀ hCpos]
  have hCη0 : 0 ≤ C * η := by positivity
  set Hn := eigenStepIterate s w e with hHn
  let B (d : ℝ) (f : A → ι → ℍ[ℝ]) := ∀ i ∈ s, FiniteDiffBound len 3 D d (fun x => f x i)
  have rowBound {f : A → ι → ℍ[ℝ]} {H : ℝ} (hH : 0 ≤ H) (hf : B H f) :
      B ((K : ℝ) * (2 ^ 3 * Bw * (2 ^ 3 * η * H))) (fun x => kernelRow s (fun i => w i x) e (f x)) := by
    intro i hi
    apply FiniteDiffBound.sum hl (Nat.cast_le.mpr hK) (by positivity); intro j hj
    exact FiniteDiffBound.mul hl hBw (by positivity) (finiteDiffBound_coe (hw j hj))
      (FiniteDiffBound.mul hl hη0 hH (FiniteDiffBound.const hl _ (he i hi j hj)) (hf j hj))
  have meanBound {f : A → ι → ℍ[ℝ]} {H : ℝ} (hH : 0 ≤ H) (hf : B H f) :
      FiniteDiffBound len 3 D ((K : ℝ) * (2 ^ 3 * Bw * ((K : ℝ) * (2 ^ 3 * Bw * (2 ^ 3 * η * H)))))
        (fun x => perturbationMean s (fun i => w i x) e (f x)) := by
    apply FiniteDiffBound.sum hl (Nat.cast_le.mpr hK) (by positivity)
    exact @fun i hi => FiniteDiffBound.mul hl hBw (by positivity) (finiteDiffBound_coe (hw i hi)) (rowBound hH hf i hi)
  let step (f : A → ι → ℍ[ℝ]) := fun x => eigenStep s (fun i => w i x) e (f x)
  -- Contract directly in the finite-difference bounds, including the zeroth order.
  have contract {f g : A → ι → ℍ[ℝ]} {d : ℝ} (hd : 0 ≤ d) (hf : B 2 f) (hg : B 2 g)
      (hfg : B d (f - g)) : B (C * η / 2 * d) (step f - step g) := by
    intro i hi; have hP := rowBound hd hfg i hi
    have hQ := meanBound hd hfg; have hF := meanBound (by norm_num : (0 : ℝ) ≤ 2) hf
    have h := (hP.sub (FiniteDiffBound.mul hl hd (by positivity) (hfg i hi) hF)).sub
      (FiniteDiffBound.mul hl (by norm_num) (by positivity) (hg i hi) hQ)
    refine (h.bound_mono hl ?_).congr fun x => ?_
    · rw [hC, hc2, hc1]; linarith only [mul_nonneg hη0 hd]
    · simp only [step, eigenStep, Pi.sub_apply, ← kernelRow_sub, ← perturbationMean_sub, sub_mul, mul_sub]; abel
  have full {f : A → ι → ℍ[ℝ]} (hf : B (C * η) (f - 1)) : B 2 f := by
    intro i hi; have h := (hf i hi).add (FiniteDiffBound.const (W := ℍ[ℝ]) (k := 3) (S := D) hl 1 le_rfl)
    refine (h.bound_mono hl (by simp; linarith)).congr fun x => ?_
    simp
  have hdec (n) : B (C * η) (Hn n - 1) := by
    induction n with
    | zero =>
      exact fun i _ => (FiniteDiffBound.zero (W := ℍ[ℝ]) (k := 3) (S := D) hl hCη0).congr fun x => by
        simp [hHn, eigenStepIterate]
    | succ n ih =>
      have hz : B 2 0 := fun _ _ => FiniteDiffBound.zero hl (by norm_num)
      have h := contract (by norm_num : (0 : ℝ) ≤ 2) (full ih) hz (by rw [sub_zero]; exact full ih)
      refine @fun i hi => ((h i hi).bound_mono hl (le_of_eq (by ring))).congr fun x => ?_
      simp [hHn, eigenStepIterate, step, eigenStep, kernelRow, perturbationMean]
  have hclose (n) : B (2 * (1 / 2) ^ n) (Hn (n + 1) - Hn n) := by
    induction n with
    | zero => exact fun i hi => (hdec 1 i hi).bound_mono hl (hCη.trans (by norm_num))
    | succ n ih =>
      have h := contract (by positivity) (full (hdec (n + 1))) (full (hdec n)) ih
      exact fun i hi => (h i hi).bound_mono hl (by
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hCη (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)])
  have hcauchy (x) (hx : x ∈ D) (i) (hi : i ∈ s) : CauchySeq (fun n => Hn n x i) := by
    refine cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun n => ?_
    rw [dist_comm, dist_eq_norm]; exact (hclose n i hi).norm_le x hx
  let h (x) (i) := Filter.limUnder Filter.atTop (fun n => Hn n x i)
  have htend : ∀ x ∈ D, ∀ i ∈ s, Filter.Tendsto (fun n => Hn n x i) Filter.atTop (nhds (h x i)) :=
    fun x hx i hi => (hcauchy x hx i hi).tendsto_limUnder
  have hfix (x) (hx : x ∈ D) (i) (hi : i ∈ s) : eigenStep s (fun i => w i x) e (h x) i = h x i := by
    have t1 := (Filter.tendsto_add_atTop_iff_nat 1).2 (htend x hx i hi)
    suffices t2 : Filter.Tendsto (fun n => Hn (n + 1) x i) Filter.atTop
        (nhds (eigenStep s (fun i => w i x) e (h x) i)) from tendsto_nhds_unique t2 t1
    · have rows (j) : Filter.Tendsto (fun n => kernelRow s (fun i => w i x) e (Hn n x) j)
          Filter.atTop (nhds (kernelRow s (fun i => w i x) e (h x) j)) :=
        tendsto_finsetSum _ fun k hk => ((htend x hx k hk).const_mul _).const_mul _
      have mean : Filter.Tendsto (fun n => perturbationMean s (fun i => w i x) e (Hn n x)) Filter.atTop
        (nhds (perturbationMean s (fun i => w i x) e (h x))) := tendsto_finsetSum s fun j _ => (rows j).const_mul _
      exact (tendsto_const_nhds.add (rows i)).sub ((htend x hx i hi).mul mean)
  have hmean (x) (hx : x ∈ D) : ∑ i ∈ s, (w i x : ℍ[ℝ]) * h x i = 1 := by
    -- Every iterate already has mean one.
    have hsum := sum_coe_eq_one (hw1 x hx)
    have hinv (n) : ∑ i ∈ s, (w i x : ℍ[ℝ]) * Hn n x i = 1 := by
      induction n with
      | zero => simpa [hHn, eigenStepIterate] using hsum
      | succ n ih =>
        change ∑ i ∈ s, (w i x : ℍ[ℝ]) * eigenStep s (fun i => w i x) e (Hn n x) i = 1
        simp only [eigenStep, mul_sub, mul_add, mul_one, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum, ← Finset.sum_mul, ih, one_mul]; exact add_sub_cancel_right _ _
    refine tendsto_nhds_unique (tendsto_finsetSum s fun i hi => (htend x hx i hi).const_mul (w i x : ℍ[ℝ])) ?_
    simpa only [hinv] using (tendsto_const_nhds (x := (1 : ℍ[ℝ])) (f := Filter.atTop (α := ℕ)))
  refine ⟨h, fun i hi => ?_, hmean, @fun x hx i hi => ?_⟩
  · refine FiniteDiffBound.of_tendsto (us := fun n x => Hn n x i - 1) (fun n => hdec n i hi) ?_
    exact fun x hx => (htend x hx i hi).sub_const 1
  · simpa only [mul_add, mul_one] using sub_eq_iff_eq_add.mp (hfix x hx i hi)
end YangMills.Construction.NearlyConstantKernel
open scoped Classical
namespace YangMills.Construction.BlockAverages
theorem pureComponent_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) : pureComponent q = q := by
  simpa [hq] using re_add_pureComponent q
theorem norm_pureComponent_exp_sub_self_le {x : ℍ[ℝ]} (hx : x.re = 0) (hx1 : ‖x‖ ≤ 1) :
    ‖pureComponent (NormedSpace.exp x) - x‖ ≤ ‖x‖ ^ 2 := by
  have h := (norm_pureComponent_le _).trans (ExponentialPowerBounds.norm_exp_sub_one_sub_le_sq (𝕂 := ℝ) hx1)
  simpa only [pureComponent_sub, pureComponent_one, sub_zero, pureComponent_of_re_eq_zero hx] using h
theorem norm_coe_sub_one_sq (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * (g : ℍ[ℝ]).re := norm_unitQuaternion_sub_one_sq g
theorem norm_exp_sub_one_le {q : ℍ[ℝ]} (hq : q.re = 0) : ‖NormedSpace.exp q - 1‖ ≤ ‖q‖ := by
  exact GaugeFixing.expUnit_dist_one_le (⟨q, hq⟩ : imaginaryQuaternions)
theorem star_eq_neg_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) : star q = -q := by ext <;> simp [hq]
theorem GaugedChains.quaternion_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring
theorem re_adjointAction {q : ℍ[ℝ]} (g : UnitQuaternion) (hq : q.re = 0) : (adjointAction g q).re = 0 := by
  rw [adjointAction, GaugedChains.quaternion_re_mul_comm, ← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul, hq]
theorem norm_adjointAction (g : UnitQuaternion) (q : ℍ[ℝ]) : ‖adjointAction g q‖ = ‖q‖ := BlockLines.norm_adjointAction g q
theorem adjointAction_sub (g : UnitQuaternion) (a b : ℍ[ℝ]) :
    adjointAction g (a - b) = adjointAction g a - adjointAction g b := BlockLines.adjointAction_sub g a b

theorem CoordinateStep.re_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun q : ℍ[ℝ] => q.re) (fun a b => by simp)) f s

theorem _root_.YangMills.Construction.GaugedCriticality.gaugeTransform_one {F : BlockFrame} {j : ℕ} (X : F.GaugeField j) : gaugeTransform (fun _ => (1 : UnitQuaternion)) X = X := by
  funext x i; simp [gaugeTransform]
namespace GaugedChains
theorem coe_inv_mul_coe_mul (g : UnitQuaternion) (x : ℍ[ℝ]) :
    ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * ((g : ℍ[ℝ]) * x) = x := by
  rw [← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul]
theorem norm_sub_re_conj (g g' : UnitQuaternion) (Q : ℍ[ℝ]) (X : UnitQuaternion) : ‖(g : ℍ[ℝ]) *
    Q * ((g'⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ - ((g : ℍ[ℝ]) * Q * ((g'⁻¹ : UnitQuaternion) : ℍ[ℝ]) *
    (((g * X * g'⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = ‖Q‖ - (Q * ((X⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by
  rw [norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, one_mul, mul_one]
  congr 1; simp only [mul_inv_rev, inv_inv, Submonoid.coe_mul, mul_assoc, coe_inv_mul_coe_mul]
  rw [quaternion_re_mul_comm, mul_assoc, mul_assoc, GaugeFixing.coe_inv_mul_coe, mul_one]
end GaugedChains

open FiniteDifferences LatticeFractionalIntegration NearlyConstantKernel GaugeMap FlatPairing LatticePaths
section Partition
variable {S : Finset F.Cell} {z : F.Cell}
def cellScaleNorm (F : BlockFrame) (a : Lattice4) : ℝ := 1 / (cellSideLength F : ℝ) * supNorm a
theorem cellScaleNorm_nonneg (hL : 0 < F.blockSide) (a : Lattice4) : 0 ≤ cellScaleNorm F a := by
  have h := cellSideLength_pos (F := F) hL
  unfold cellScaleNorm; positivity
theorem abs_coord_le_supNorm (u : Lattice4) (μ : Fin 4) : |(u μ : ℝ)| ≤ supNorm u := by
  simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr (natAbs_le_supNorm u μ)
theorem localCutoff_factor_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) (i : Fin 4) :
    FiniteDiffBound (cellScaleNorm F) 3 D cutoffBound (fun x : Lattice4 => cutoffProfile
    (((x i - (cellSideLength F - 1) / 2 - cellSideLength F * v i : ℤ) : ℝ) / (F.blockSide : ℝ) ^ F.top)) := by
  have hN' : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  have hcs : (cellSideLength F : ℝ) = (F.blockSide : ℝ) ^ F.top := by simp [cellSideLength]
  set l : Lattice4 →+ ℝ := AddMonoidHom.mk' (fun x => (x i : ℝ) / (F.blockSide : ℝ) ^ F.top) (fun a b => by
    simp only [Pi.add_apply, Int.cast_add, add_div]) with hl
  have hlen (a) : |l a| ≤ cellScaleNorm F a := by
    show |(a i : ℝ) / (F.blockSide : ℝ) ^ F.top| ≤ 1 / (cellSideLength F : ℝ) * supNorm a
    rw [← hcs, abs_div, abs_of_pos hN', div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_supNorm a i) (by positivity)
  have := DerivBound.finiteDiffBound (S := D) (cellScaleNorm_nonneg hL) l hlen
    ((-((cellSideLength F - 1) / 2) - cellSideLength F * v i : ℤ) / (F.blockSide : ℝ) ^ F.top)
    cutoffProfile_derivBound
  refine this.congr fun x => ?_; congr 1
  show (x i : ℝ) / (F.blockSide : ℝ) ^ F.top + _ = _; rw [← add_div]; congr 1
  push_cast; ring
theorem localCutoff_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) :
    FiniteDiffBound (cellScaleNorm F) 3 D (512 * cutoffBound ^ 4) (localCutoff F v) := by
  have hl := cellScaleNorm_nonneg (F := F) hL
  have hM : 0 ≤ cutoffBound := by linarith [one_le_cutoffBound]
  have factor := localCutoff_factor_diffBound hL D v
  have m1 := FiniteDiffBound.mul hl hM hM (factor 0) (factor 1)
  have m2 := FiniteDiffBound.mul hl (by positivity) hM m1 (factor 2)
  have m3 := FiniteDiffBound.mul hl (by positivity) hM m2 (factor 3)
  refine FiniteDiffBound.changeBound (m3.congr fun x => ?_) (by ring)
  simp only [localCutoff, Fin.prod_univ_four]
def cutoffSqBound : ℝ := 2 ^ 3 * (512 * cutoffBound ^ 4) * (512 * cutoffBound ^ 4)
def cutoffSqSumBound : ℝ := 33 ^ 4 * cutoffSqBound
def partitionBound : ℝ := 2 ^ 3 * cutoffSqBound * invDiffBound cutoffSqSumBound 1 3
theorem cutoffSqBound_nonneg : 0 ≤ cutoffSqBound := by unfold cutoffSqBound; positivity
theorem cutoffSqSumBound_nonneg : 0 ≤ cutoffSqSumBound := by
  have := cutoffSqBound_nonneg
  unfold cutoffSqSumBound; positivity
theorem partitionBound_nonneg : 0 ≤ partitionBound := by
  have := cutoffSqBound_nonneg; have h2 := invDiffBound_nonneg cutoffSqSumBound 1 (by norm_num) 3
  unfold partitionBound; positivity
theorem localCutoff_nonneg (v x : Lattice4) : 0 ≤ localCutoff F v x :=
  Finset.prod_nonneg fun _ _ => cutoffProfile_nonneg _
theorem localCutoff_sq_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) :
    FiniteDiffBound (cellScaleNorm F) 3 D cutoffSqBound (fun x => localCutoff F v x ^ 2) := by
  have b := localCutoff_diffBound (F := F) hL D v
  exact (FiniteDiffBound.mul (cellScaleNorm_nonneg hL) (by positivity) (by positivity) b b).congr fun x => by rw [sq]
theorem localPartition_diffBound (hL : 0 < F.blockSide) {D : Set Lattice4}
    (hD : ∀ x ∈ D, 1 ≤ LocalPartition.sumSqCutoff S z x) (v : Lattice4) :
    FiniteDiffBound (cellScaleNorm F) 3 D partitionBound (LocalPartition.weight S z v) := by
  have hl := cellScaleNorm_nonneg (F := F) hL
  have hcard : ((localCellIndex S z).card : ℝ) ≤ 33 ^ 4 := by exact_mod_cast card_localCellIndex_le
  have sq := localCutoff_sq_diffBound (F := F) hL D
  have total : FiniteDiffBound (cellScaleNorm F) 3 D cutoffSqSumBound (LocalPartition.sumSqCutoff S z) :=
    FiniteDiffBound.sum hl hcard cutoffSqBound_nonneg (fun v _ => sq v)
  have i1 := FiniteDiffBound.inv (r := 1) hl cutoffSqSumBound_nonneg (by norm_num) total (fun x hx => by
    simpa only [inv_one, Real.norm_eq_abs] using (hD x hx).trans (le_abs_self _))
  have m := FiniteDiffBound.mul hl cutoffSqBound_nonneg (invDiffBound_nonneg _ _ (by norm_num) _) (sq v) i1
  exact m.congr fun x => by rw [LocalPartition.weight, div_eq_mul_inv]
end Partition
namespace Anchored
variable {ι : Type} {s : Finset ι} {u : ι → ℝ} {K : ι → ι → ℍ[ℝ]}
/-- Subtract the anchor row before taking norms. The coefficient of each
pointwise error is at most 1/8, as is the anchor correction. -/
theorem converges (hu : ∀ i ∈ s, 0 ≤ u i) (hs : ∑ i ∈ s, u i = 1) (hK : ∀ i ∈ s, ∀ j ∈ s, ‖K i j‖ = 1 ∧ ‖K i j -
    1‖ ≤ 1 / 64) {a : ι} (ha : a ∈ s) (ha' : u a ≠ 0) (h : ι → ℍ[ℝ]) (hb : ∀ i ∈ s, ‖h i - 1‖ ≤ 1 / 64) (l : ℍ[ℝ])
    (he : ∀ i ∈ s, kernelRow s u K h i = h i * l) (f : ℕ → ι → ℍ[ℝ]) (hf : ∀ i ∈ s, u i ≠ 0 → f 0 i = K i a)
    (hr : ∀ n i, i ∈ s → u i ≠ 0 → f (n+1) i = kernelRow s u K (f n) i + f n i * (1 - kernelRow s u K (f n) a))
    (i : ι) (hi : i ∈ s) (hi' : u i ≠ 0) : Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (h i * (h a)⁻¹)) := by
  have h0 : 3 / 4 ≤ ‖h a‖ := by
    have ht := norm_sub_norm_le (1 : ℍ[ℝ]) (h a)
    rw [norm_one, norm_sub_rev] at ht; linarith [hb a ha]
  have hn := norm_pos_iff.mp (show 0 < ‖h a‖ by linarith)
  let g := fun j => h j * (h a)⁻¹
  have hg (j) (hj : j ∈ s) : ‖g j - 1‖ ≤ 1 / 24 := by
    have ht := norm_sub_le_of_le (hb j hj) (hb a ha); rw [sub_sub_sub_cancel_right] at ht
    rw [show g j - 1 = (h j - h a) * (h a)⁻¹ by rw [sub_mul, mul_inv_cancel₀ hn],
      norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hrow (j) (hj : j ∈ s) : kernelRow s u K g j = h j * l * (h a)⁻¹ := by
    rw [← he j hj]; simp only [kernelRow, g, Finset.sum_mul, mul_assoc]
  have hfix (j) (hj : j ∈ s) : kernelRow s u K g j = g j * kernelRow s u K g a := by
    rw [hrow j hj, hrow a ha]; simp only [g, mul_assoc, inv_mul_cancel_left₀ hn]
  have row_error (j) (hj : j ∈ s) (k) (hk : k ∈ s) : ‖K j k - g j * K a k‖ ≤ 1 / 8 := by
    have h := norm_sub_le_of_le (hK j hj k hk).2 (hK a ha k hk).2; rw [sub_sub_sub_cancel_right] at h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (K a k) _).trans ?_
    rw [← one_sub_mul, norm_mul, (hK a ha k hk).1, norm_sub_rev 1]; linarith [hg j hj]
  have bound (n : ℕ) : ∀ j ∈ s, u j ≠ 0 → ‖f n j - g j‖ ≤ 1 / 16 * (1 / 4 : ℝ) ^ n := by
    induction n with
    | zero =>
      intro j hj hj'; rw [hf j hj hj', pow_zero]
      have ht := norm_sub_le_of_le (hK j hj a ha).2 (hg j hj)
      rw [sub_sub_sub_cancel_right] at ht; exact ht.trans (by norm_num)
    | succ n ih =>
      intro j hj hj'; let d := 1 / 16 * (1 / 4 : ℝ) ^ n
      have hd : 0 ≤ d := by unfold d; positivity
      have hd' : d ≤ 1 / 16 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hA : ‖1 - kernelRow s u K (f n) a‖ ≤ 1 / 8 := by
        unfold kernelRow
        conv_lhs => arg 1; lhs; rw [← sum_coe_eq_one hs]
        simp only [← Finset.sum_sub_distrib, ← mul_one_sub]
        refine norm_convexCombination_le hu hs fun k hk hk' => ?_
        refine (norm_sub_le_norm_sub_add_norm_sub _ (K a k) _).trans ?_
        rw [norm_sub_rev 1, ← mul_one_sub, norm_mul, (hK a ha k hk).1, norm_sub_rev 1]
        have ht := norm_sub_le_norm_sub_add_norm_sub (f n k) (g k) 1
        linarith only [(hK a ha k hk).2, ht, hg k hk, (ih k hk hk').trans hd']
      let Δ := f n - g
      have hB : ‖kernelRow s u K Δ j - g j * kernelRow s u K Δ a‖ ≤ 1 / 8 * d := by
        simp only [kernelRow, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Quaternion.coe_mul_eq_smul, mul_smul_comm, ← smul_sub, ← mul_assoc (g j), ← sub_mul]
        simp only [← Quaternion.coe_mul_eq_smul]
        exact norm_convexCombination_le hu hs fun k hk hk' => norm_mul_le_of_le (row_error j hj k hk) (ih k hk hk')
      rw [hr n j hj hj', show ∀ x y t z : ℍ[ℝ], x + y * (1 - t) - z =
        (x - z * t) + (y - z) * (1 - t) by intros; simp only [mul_sub, sub_mul, mul_one]; abel]
      unfold Δ at hB
      rw [← kernelRow_sub, ← kernelRow_sub, mul_sub, sub_sub_sub_comm, hfix j hj, sub_self, sub_zero] at hB
      refine (norm_add_le _ _).trans ((add_le_add hB (norm_mul_le_of_le (ih j hj hj') hA)).trans_eq ?_)
      unfold d; rw [pow_succ]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul (1/16)
  rw [mul_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => bound n i hi hi') ht)
end Anchored
section Kernel
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
def localKernel (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (v w : Lattice4) : ℍ[ℝ] :=
  if supNorm (w - v) ≤ 3 then
    (((cellTransport S V z (localCell S z v))⁻¹ * cellParallelTransport S V (localCell S z v) (localCell S z w) *
      cellTransport S V z (localCell S z w) : UnitQuaternion) : ℍ[ℝ])
  else 1
theorem supNorm_sub_le_of_localCutoff_ne_zero (hL : 0 < F.blockSide) {x v v' : Lattice4}
    (h1 : localCutoff F v x ≠ 0) (h2 : localCutoff F v' x ≠ 0) : supNorm (v' - v) ≤ 3 := by
  rw [LatticePaths.supNorm_le_iff]; intro i
  suffices h : (((v' i - v i).natAbs : ℕ) : ℤ) ≤ 3 by exact_mod_cast h
  rw [← Int.abs_eq_natAbs]
  exact (LocalPartition.abs_sub_lt_two_of_localCutoff_ne_zero hL h1 h2 i).le.trans (by decide : (2 : ℤ) ≤ 3)
variable (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
include hamb hodd in
theorem leadingFrame_form {x : Lattice4} (hx : x ∈ patchLocalSites S z)
    (hK : ∀ i ∈ localCellIndex S z, ∀ j ∈ localCellIndex S z,
      ‖localKernel S V z i j‖ = 1 ∧ ‖localKernel S V z i j - 1‖ ≤ 1 / 64)
    (h : Lattice4 → ℍ[ℝ]) (hb : ∀ i ∈ localCellIndex S z, ‖h i - 1‖ ≤ 1 / 64)
    (hm : ∑ i ∈ localCellIndex S z, (LocalPartition.weight S z i x : ℍ[ℝ]) * h i = 1)
    (l : ℍ[ℝ]) (hl : ∀ i ∈ localCellIndex S z, 1 + kernelRow (localCellIndex S z)
      (fun j => LocalPartition.weight S z j x) (fun i j => localKernel S V z i j - 1) h i = h i * l) :
    ∃ c : ℍ[ℝ], c ≠ 0 ∧ ∀ i ∈ localCellIndex S z,
      leadingFrame S V (patchSite S z x) (localCell S z i) = (cellTransport S V z (localCell S z i) : ℍ[ℝ]) *
        ((Real.sqrt (LocalPartition.weight S z i x) : ℍ[ℝ]) * (h i * c)) := by
  let s := patchSite S z x; let Ω := localCellIndex S z
  let Q := fun i => cellTransport S V z (localCell S z i)
  let u := fun i => LocalPartition.weight S z i x
  let K := localKernel S V z
  obtain ⟨b, hbs, o, ho, heq⟩ := mem_sitesOfCells.1 hx.2
  have hcell : enclosingCell s = b := by
    rw [show s = _ from heq, LocalPartition.enclosingCell_cellCentre_add hodd b o ho]
  have hc : cellCutoff s b ≠ 0 := by
    rw [show s = _ from heq, cellCutoff_self hamb hodd b (by simpa using ho)]; exact one_ne_zero
  obtain ⟨a, ha, rfl⟩ := exists_localCell_of_cellCutoff_ne_zero hamb hodd (S := S) (z := z) hx.1 hc
  have ha' : a ∈ Ω := mem_localCellIndex.2 ⟨ha, hbs⟩
  have hsq := LocalPartition.one_le_sumSqCutoff hamb hodd (S := S) (z := z) hx.1 hx.2
  have hwa : u a ≠ 0 := by
    unfold s at hc; rw [LocalPartition.cellCutoff_patchSite_eq hamb hodd (S := S) (z := z) hx.1 ha'] at hc
    exact div_ne_zero (pow_ne_zero _ hc) (by linarith : LocalPartition.sumSqCutoff S z x ≠ 0)
  have hu : ∀ i ∈ Ω, 0 ≤ u i := fun i _ => LocalPartition.weight_nonneg _ _
  have hs : ∑ i ∈ Ω, u i = 1 := LocalPartition.sum_weight_eq_one hsq
  have he' (i) (hi : i ∈ Ω) : kernelRow Ω u K h i = h i * l := by
    rw [← hl i hi]; simp only [kernelRow, sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib]
    have hm' : ∑ k ∈ Ω, (u k : ℍ[ℝ]) * h k = 1 := hm; rw [hm']
    unfold K u Ω; abel
  have hker (i j) (hi : u i ≠ 0) (hj : u j ≠ 0) : K i j = ((Q i)⁻¹ : UnitQuaternion) *
    (cellParallelTransport S V (localCell S z i) (localCell S z j) : ℍ[ℝ]) * (Q j : ℍ[ℝ]) := by
    unfold K localKernel
    rw [if_pos (supNorm_sub_le_of_localCutoff_ne_zero hodd.pos
      (LocalPartition.localCutoff_ne_zero_of_weight_ne_zero hi) (LocalPartition.localCutoff_ne_zero_of_weight_ne_zero hj))]
    rfl
  let f n i := (((Q i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * frameIterate S V s n (localCell S z i) * (Q a : ℍ[ℝ])
  have hr (n i) (hi : u i ≠ 0) : kernelRow Ω u K (f n) i = (((Q i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) *
        frameAverage S V s (frameIterate S V s n) (localCell S z i) * (Q a : ℍ[ℝ]) := by
    unfold kernelRow frameAverage
    rw [sum_eq_sum_localCellIndex hamb hodd (S := S) (z := z) hx.1 _ (fun y _ h0 => by
      rw [LocalPartition.cellPartition_eq_zero_of_cellCutoff_eq_zero (S := S) h0]; simp),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [LocalPartition.cellPartition_patchSite_eq hamb hodd (S := S) (z := z) hx.1 hj]
    by_cases hj' : u j = 0
    · simp [u] at hj'; simp [u, hj']
    rw [hker i j hi hj']
    simp only [f, u, mul_assoc, ← mul_assoc (Q j : ℍ[ℝ]) (((Q j)⁻¹ : UnitQuaternion) : ℍ[ℝ]),
      GaugeFixing.coe_mul_coe_inv, one_mul, Quaternion.coe_mul_eq_smul, mul_smul_comm, smul_mul_assoc]
  have hf (i) (_ : i ∈ Ω) (hi : u i ≠ 0) : f 0 i = K i a := by unfold f; rw [frameIterate, hcell, hker i a hi hwa]
  have hstep (n i) (_ : i ∈ Ω) (hi : u i ≠ 0) :
      f (n+1) i = kernelRow Ω u K (f n) i + f n i * (1 - kernelRow Ω u K (f n) a) := by
    rw [hr n i hi, hr n a hwa]
    simp only [f, frameIterate, hcell, mul_add, add_mul, mul_sub, sub_mul, mul_one, mul_assoc,
      ← mul_assoc (Q a : ℍ[ℝ]) (((Q a)⁻¹ : UnitQuaternion) : ℍ[ℝ]), GaugeFixing.coe_mul_coe_inv, one_mul]
  have hn : h a ≠ 0 := fun e => by
    have ht := hb a ha'; simp [e] at ht; linarith
  refine ⟨(h a)⁻¹ * (((Q a)⁻¹ : UnitQuaternion) : ℍ[ℝ]),
    mul_ne_zero (inv_ne_zero hn) (coe_unitQuaternion_ne_zero _), fun i hi => ?_⟩
  rw [leadingFrame, LocalPartition.cellPartition_patchSite_eq hamb hodd (S := S) (z := z) hx.1 hi]
  by_cases hi' : u i = 0
  · change LocalPartition.weight S z i x = 0 at hi'; simp [hi']
  have ht := Anchored.converges hu hs hK ha' hwa h hb l he' f hf hstep i hi hi'
  have ht' := ((ht.const_mul (Q i : ℍ[ℝ])).mul_const (((Q a)⁻¹ : UnitQuaternion) : ℍ[ℝ]))
  simp only [f, mul_assoc, GaugeFixing.coe_mul_coe_inv, mul_one,
    ← mul_assoc (Q i : ℍ[ℝ]) (((Q i)⁻¹ : UnitQuaternion) : ℍ[ℝ]), one_mul] at ht'
  rw [ht'.limUnder_eq]; simp only [Q, Quaternion.coe_mul_eq_smul, mul_smul_comm]
end Kernel
section Centres
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem cellParallelTransport_self (y : F.Cell) : cellParallelTransport S V y y = 1 := by
  rw [cellParallelTransport, (funext fun i => by simp [cellDisplacement] : cellDisplacement y y = 0)]
  have h1 : orthantPart (closedOrthant S y) (0 : Lattice4) = 0 := funext fun i => by simp [orthantPart]
  rw [h1, sub_self, GaugeFixing.axisPath_zero]; rfl
theorem cellCutoff_eq_zero_at_cellCentre (hL : 0 < F.blockSide) {y y' : F.Cell}
    (hy' : y' ≠ y) : cellCutoff (cellCentre 0 y) y' = 0 := by
  by_contra h; apply hy'
  symm; funext i; have hlt := cellCutoff_displacement_lt hL h i
  rw [Pi.sub_apply, Int.abs_eq_natAbs, natAbs_valMinAbs_cellCentre_sub hL, Nat.sub_zero, cellSideLength] at hlt
  have hsmall : F.blockSide ^ F.top * (y i - y' i).valMinAbs.natAbs < F.blockSide ^ F.top := by exact_mod_cast hlt
  apply sub_eq_zero.mp; apply (ZMod.valMinAbs_eq_zero _).mp
  by_contra hne; exact hsmall.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne))
theorem cellPartition_eq_one_at_cellCentre (hL : 0 < F.blockSide) {y : F.Cell} (hy : y ∈ S) :
    cellPartition S (cellCentre 0 y) y = 1 := by
  have hown : cellCutoff (cellCentre 0 y) y = 1 := by
    refine Finset.prod_eq_one fun i _ => cutoffProfile_eq_one ?_
    simp <;> norm_num
  rw [cellPartition, Finset.sum_eq_single_of_mem y hy]
  · simp [hown]
  · intro b _ hb; simp [cellCutoff_eq_zero_at_cellCentre hL hb]
theorem centre_frame (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S) : leadingFrame S V (cellCentre 0 y) y = 1 := by
  have h0 : (0 : Lattice4) ∈ centredCube (F.blockSide ^ (F.top - 0)) := centredCube_origin (pow_pos hodd.pos _)
  have hcell := LocalPartition.enclosingCell_cellCentre_add hodd (j := 0) y 0 h0
  rw [siteOfCoords_zero, add_zero] at hcell
  have ht (n) : frameIterate S V (cellCentre 0 y) n y = 1 := by
    induction n with
    | zero => simp [frameIterate, hcell, cellParallelTransport_self]
    | succ n ih => simp only [frameIterate, ih, hcell, one_mul]; abel
  rw [leadingFrame, cellPartition_eq_one_at_cellCentre hodd.pos hy]
  simp [ht]; exact Filter.Tendsto.limUnder_eq tendsto_const_nhds
-- Pairings
def unscaledPairing (S : Finset F.Cell) (z : F.Cell) (h : Lattice4 → Lattice4 → ℍ[ℝ]) (a b : Lattice4) : ℍ[ℝ] :=
  ∑ v ∈ localCellIndex S z, ((localCutoff F v a * localCutoff F v b : ℝ) : ℍ[ℝ]) * (star (h a v) * h b v)
theorem sqrt_localPartition {x : Lattice4} (v : Lattice4) :
    Real.sqrt (LocalPartition.weight S z v x) = localCutoff F v x * (Real.sqrt (LocalPartition.sumSqCutoff S z x))⁻¹ := by
  rw [LocalPartition.weight, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (localCutoff_nonneg v x), div_eq_mul_inv]
theorem cancelTransport (g : UnitQuaternion) (a b : ℍ[ℝ]) : star ((g : ℍ[ℝ]) * a) * ((g : ℍ[ℝ]) * b) = star a * b := by
  have h : star (g : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 := GaugeFixing.coe_inv_mul_coe g
  rw [star_mul, mul_assoc, ← mul_assoc (star (g : ℍ[ℝ])), h, one_mul]
variable (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
include hamb hodd
theorem quaternionPairing_eq {h : Lattice4 → Lattice4 → ℍ[ℝ]} {a b : Lattice4}
    (ha : a ∈ patchLocalSites S z) {fa fb : F.Cell → ℍ[ℝ]} {ca cb : ℍ[ℝ]}
    (hfa : ∀ v ∈ localCellIndex S z, fa (localCell S z v) =
      ((cellTransport S V z (localCell S z v) : UnitQuaternion) : ℍ[ℝ]) *
        ((Real.sqrt (LocalPartition.weight S z v a) : ℍ[ℝ]) * (h a v * ca)))
    (hfb : ∀ v ∈ localCellIndex S z, fb (localCell S z v) =
      ((cellTransport S V z (localCell S z v) : UnitQuaternion) : ℍ[ℝ]) *
        ((Real.sqrt (LocalPartition.weight S z v b) : ℍ[ℝ]) * (h b v * cb)))
    (hza : ∀ y ∈ S, cellCutoff (patchSite S z a) y = 0 → fa y = 0) :
    quaternionPairing S fa fb = star ca * ((((Real.sqrt (LocalPartition.sumSqCutoff S z a))⁻¹ *
      (Real.sqrt (LocalPartition.sumSqCutoff S z b))⁻¹ : ℝ) : ℍ[ℝ]) * unscaledPairing S z h a b) * cb := by
  rw [quaternionPairing, sum_eq_sum_localCellIndex hamb hodd (S := S) (z := z) ha.1 _ (fun y hy h0 => by simp [hza y hy h0])]
  unfold unscaledPairing; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hfa v hv, hfb v hv, sqrt_localPartition (x := a), sqrt_localPartition (x := b), cancelTransport]
  simp only [Quaternion.coe_mul_eq_smul, quaternion_star_real_smul, star_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc]
  congr 1; ring
theorem quaternionPairing_transportVector {h : Lattice4 → Lattice4 → ℍ[ℝ]} {a : Lattice4}
    (ha : a ∈ patchLocalSites S z) {fa : F.Cell → ℍ[ℝ]} {ca : ℍ[ℝ]}
    (hfa : ∀ v ∈ localCellIndex S z, fa (localCell S z v) =
      ((cellTransport S V z (localCell S z v) : UnitQuaternion) : ℍ[ℝ]) *
        ((Real.sqrt (LocalPartition.weight S z v a) : ℍ[ℝ]) * (h a v * ca)))
    (hza : ∀ y ∈ S, cellCutoff (patchSite S z a) y = 0 → fa y = 0)
    (hmean : ∑ i ∈ localCellIndex S z, (LocalPartition.weight S z i a : ℍ[ℝ]) * h a i = 1) :
    quaternionPairing S fa (transportVector S V z (patchSite S z a)) = star ca := by
  rw [quaternionPairing, sum_eq_sum_localCellIndex hamb hodd (S := S) (z := z) ha.1 _ (fun y hy h0 => by simp [hza y hy h0])]
  have hstar : ∑ i ∈ localCellIndex S z, star (h a i) * (LocalPartition.weight S z i a : ℍ[ℝ]) = 1 := by
    simpa [star_sum, star_mul, Quaternion.star_coe] using congrArg star hmean
  have e (v) (hv : v ∈ localCellIndex S z) : star (fa (localCell S z v)) * transportVector S V z
    (patchSite S z a) (localCell S z v) = star ca * (star (h a v) * (LocalPartition.weight S z v a : ℍ[ℝ])) := by
    have hu : 0 ≤ LocalPartition.weight S z v a := LocalPartition.weight_nonneg v a
    unfold transportVector; rw [LocalPartition.cellPartition_patchSite_eq hamb hodd (S := S) (z := z) ha.1 hv]
    rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes, hfa v hv, cancelTransport, star_mul,
      Quaternion.star_coe, mul_assoc, ← Quaternion.coe_mul, Real.mul_self_sqrt hu, star_mul, mul_assoc]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hstar, mul_one]
end Centres
-- Conclusion
theorem finiteDiffBound_projections (hL : 0 < F.blockSide) {D : Set Lattice4} {W : Type} [NormedAddCommGroup W] {Bf : ℝ}
    {f : Lattice4 → W} (hB : 0 ≤ Bf) (h : FiniteDiffBound (cellScaleNorm F) 3 D Bf f) :
    FiniteDiffBound (scaledPairNorm (1 / (cellSideLength F : ℝ))) 3 (D ×ˢ D) Bf (fun p => f p.1) ∧
    FiniteDiffBound (scaledPairNorm (1 / (cellSideLength F : ℝ))) 3 (D ×ˢ D) Bf (fun p => f p.2) := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  have hk : 0 ≤ 1 / (cellSideLength F : ℝ) := by positivity
  constructor
  · refine h.pullback (cellScaleNorm_nonneg hL) Prod.fst Prod.fst (fun _ _ => rfl) (fun a => ?_) hB (fun _ hp => hp.1)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg (supNorm a.2))) hk
  · refine h.pullback (cellScaleNorm_nonneg hL) Prod.snd Prod.snd (fun _ _ => rfl) (fun a => ?_) hB (fun _ hp => hp.2)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg (supNorm a.1))) hk
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem patchPairingLocalForm (hLine : EigenvectorNearOne) (hTr : patchTransportStatement) :
    patchPairingLocalFormStatement := by
  obtain ⟨C0, hC0, hT⟩ := hTr
  obtain ⟨c1, C1, hc1, hC1, hLn⟩ := hLine (33 ^ 4) partitionBound partitionBound_nonneg
  have hsq0 := cutoffSqBound_nonneg
  set e0 : ℝ := min (min c1 (1 / 64)) (1 / (64 * C1)) with he0
  refine ⟨33 ^ 4 * cutoffSqBound + 1, 33 ^ 4 * (2 ^ 3 * cutoffSqBound * (10 * (C1 * (2 * C0)))) + 1,
    e0 / (2 * C0), by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 33 ^ 4) hsq0], by positivity,
    by positivity, ?_⟩
  intro F m S hodd hamb hm hreg s V hs hsc hcold z hz; have hL := hodd.pos
  obtain ⟨hTk, _⟩ := hT F m S hodd hamb hm hreg s V hs.le hcold z hz
  set η : ℝ := 2 * (C0 * s) with hη
  have hηe : η ≤ e0 := by
    rw [le_div_iff₀ (by positivity)] at hsc; rw [hη]; linarith
  have hηc : η ≤ c1 := hηe.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη64 : η ≤ 1 / 64 := hηe.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη0 : 0 ≤ η := by positivity
  have hρ : C1 * η ≤ 1 / 64 := by
    have h1 : η ≤ 1 / (64 * C1) := hηe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set D := patchLocalSites S z with hD; set Ω := localCellIndex S z with hΩ
  let K := localKernel S V z
  have hK (v) (hv : v ∈ Ω) (w) (hw : w ∈ Ω) : ‖K v w‖ = 1 ∧ ‖K v w - 1‖ ≤ η := by
    unfold K localKernel; split_ifs with h
    · exact ⟨norm_coe_unitQuaternion _, (hTk v hv w hw h).trans (by unfold η; linarith [mul_pos hC0 hs])⟩
    · simp [hη0]
  have hsq : ∀ x ∈ D, 1 ≤ LocalPartition.sumSqCutoff S z x := fun x hx => LocalPartition.one_le_sumSqCutoff hamb hodd hx.1 hx.2
  obtain ⟨h, hbd, hmean, heig⟩ := hLn Lattice4 Lattice4 (cellScaleNorm F) D Ω
    (fun v x => LocalPartition.weight S z v x) (fun v w => K v w - 1) η
    (cellScaleNorm_nonneg hL) card_localCellIndex_le hη0 hηc (fun v hv w hw => (hK v hv w hw).2)
    (fun v _ => localPartition_diffBound hL hsq v) (fun x hx => LocalPartition.sum_weight_eq_one (hsq x hx))
  have hclose : ∀ x ∈ D, ∀ v ∈ Ω, ‖h x v - 1‖ ≤ 1 / 64 := fun x hx v hv => ((hbd v hv).norm_le x hx).trans hρ
  choose! cf hcf using fun x (hx : x ∈ D) =>
    leadingFrame_form hamb hodd (S := S) (z := z) hx
      (fun v hv w hw => ⟨(hK v hv w hw).1, (hK v hv w hw).2.trans hη64⟩) (h x) (hclose x hx) (hmean x hx) _ (heig x hx)
  set T : Lattice4 × Lattice4 → ℝ := fun p => ∑ v ∈ Ω, localCutoff F v p.1 * localCutoff F v p.2 with hTdef
  set X : Lattice4 × Lattice4 → ℍ[ℝ] := fun p => ∑ v ∈ Ω,
    ((localCutoff F v p.1 * localCutoff F v p.2 : ℝ) : ℍ[ℝ]) * (star (h p.1 v) * h p.2 v - 1) with hXdef
  have hPV (a) (b) : pairingValue T X a b = unscaledPairing S z h a b := by
    simp only [pairingValue, hTdef, hXdef, unscaledPairing]
    rw [← _root_.YangMills.Construction.NearlyConstantKernel.sum_coe_real, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_; rw [mul_sub, mul_one]; abel
  have hrawstar (a) (b) : unscaledPairing S z h b a = star (unscaledPairing S z h a b) := by
    simp only [unscaledPairing, star_sum, star_mul, star_star, Quaternion.star_coe]
    refine Finset.sum_congr rfl fun v _ => ?_; rw [mul_comm (localCutoff F v b), Quaternion.coe_commutes]
  have hN' : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  have hlen (a) : 0 ≤ scaledPairNorm (1 / (cellSideLength F : ℝ)) a := by unfold scaledPairNorm; positivity
  have hM : 0 ≤ 512 * cutoffBound ^ 4 := by positivity
  have hT0 : ∀ v ∈ Ω, FiniteDiffBound (scaledPairNorm (1 / (cellSideLength F : ℝ))) 3 (D ×ˢ D) cutoffSqBound
      (fun p => localCutoff F v p.1 * localCutoff F v p.2) := fun v _ => by
    obtain ⟨a, b⟩ := finiteDiffBound_projections hL hM (localCutoff_diffBound (F := F) hL D v)
    exact FiniteDiffBound.mul hlen hM hM a b
  have hcard : ((Ω.card : ℕ) : ℝ) ≤ 33 ^ 4 := by exact_mod_cast card_localCellIndex_le
  have hT1 := FiniteDiffBound.sum hlen hcard hsq0 hT0
  set ρ0 : ℝ := C1 * η with hρ0
  have hρ00 : 0 ≤ ρ0 := by positivity
  have hterm (v) (hv : v ∈ Ω) : FiniteDiffBound (scaledPairNorm (1 / (cellSideLength F : ℝ))) 3 (D ×ˢ D)
      (2 ^ 3 * cutoffSqBound * (10 * ρ0))
      (fun p => ((localCutoff F v p.1 * localCutoff F v p.2 : ℝ) : ℍ[ℝ]) * (star (h p.1 v) * h p.2 v - 1)) := by
    obtain ⟨rl, rr⟩ := finiteDiffBound_projections hL hρ00 (hbd v hv)
    have sl := rl.map (AddMonoidHom.mk' (fun q : ℍ[ℝ] => star q) (fun a b => star_add a b)) (fun w => by simp)
    have y2 := (sl.add rr).add (FiniteDiffBound.mul hlen hρ00 hρ00 sl rr)
    have y3 := y2.bound_mono hlen (C' := 10 * ρ0) (by nlinarith [mul_nonneg hρ00 (sub_nonneg.2 hρ)])
    have y4 : FiniteDiffBound (scaledPairNorm (1 / (cellSideLength F : ℝ))) 3 (D ×ˢ D) (10 * ρ0)
        (fun p => star (h p.1 v) * h p.2 v - 1) := y3.congr fun p => by
      simp only [AddMonoidHom.mk'_apply, star_sub, star_one]
      noncomm_ring
    exact FiniteDiffBound.mul hlen hsq0 (by positivity)
      (_root_.YangMills.Construction.NearlyConstantKernel.finiteDiffBound_coe (hT0 v hv)) y4
  have hX1 := FiniteDiffBound.sum hlen hcard (by positivity) hterm
  refine ⟨T, X, hT1.bound_mono hlen (by linarith), hX1.bound_mono hlen ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ0, hη]; linarith only [hs]
  · intro a b; rw [hPV, hPV, hrawstar a b]
  · intro a ha; rw [hPV]
    have e : unscaledPairing S z h a a =
        ((∑ v ∈ Ω, localCutoff F v a * localCutoff F v a * Quaternion.normSq (h a v) : ℝ) : ℍ[ℝ]) := by
      rw [← _root_.YangMills.Construction.NearlyConstantKernel.sum_coe_real]
      refine Finset.sum_congr rfl fun v _ => ?_; simp only [Quaternion.star_mul_self, Quaternion.coe_mul]
    rw [e]
    -- The normalized mean is one, so its second moment is at least one.
    let w := fun v => LocalPartition.weight S z v a
    have hp := hsq a ha; have hw (v) (_ : v ∈ Ω) : 0 ≤ w v := LocalPartition.weight_nonneg _ _
    have hj := FinitePowerEstimates.weighted_sum_sq_le Ω w (fun v => ‖h a v‖) hw
      (LocalPartition.sum_weight_eq_one hp).le
    have hnorm : 1 ≤ ∑ v ∈ Ω, w v * ‖h a v‖ := by
      refine (show 1 = ‖∑ v ∈ Ω, (w v : ℍ[ℝ]) * h a v‖ by rw [hmean a ha, norm_one]).trans_le ?_
      refine norm_sum_le_of_le _ fun v hv => ?_
      rw [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (hw v hv)]
    have hs' := (one_le_pow₀ hnorm).trans hj
    simp only [w, LocalPartition.weight, div_mul_eq_mul_div, ← Finset.sum_div, one_mul] at hs'
    have hh := (one_le_div (by linarith : 0 < LocalPartition.sumSqCutoff S z a)).mp hs'
    simpa only [Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq] using hp.trans hh
  · intro a ha b hb hne; obtain ⟨hca, hfa⟩ := hcf a ha; obtain ⟨hcb, hfb⟩ := hcf b hb
    have p1 := quaternionPairing_eq hamb hodd (S := S) (z := z) ha hfa hfb (fun _ _ => LocalPartition.leadingFrame_zero)
    have fa := quaternionPairing_transportVector hamb hodd (S := S) (z := z) ha hfa (fun _ _ => LocalPartition.leadingFrame_zero) (hmean a ha)
    have fb := quaternionPairing_transportVector hamb hodd (S := S) (z := z) hb hfb (fun _ _ => LocalPartition.leadingFrame_zero) (hmean b hb)
    rw [hPV] at hne ⊢
    set r : ℝ := (Real.sqrt (LocalPartition.sumSqCutoff S z a))⁻¹ * (Real.sqrt (LocalPartition.sumSqCutoff S z b))⁻¹ with hr
    have hrpos : 0 < r := by positivity [hsq a ha, hsq b hb]
    have r0 : (r : ℍ[ℝ]) ≠ 0 := fun h0 => hrpos.ne' (by simpa using congrArg (fun q : ℍ[ℝ] => q.re) h0)
    have sa : star (cf a) ≠ 0 := star_ne_zero.2 hca; unfold frameChange
    rw [fa, fb, p1, polarUnit_mul (mul_ne_zero sa (mul_ne_zero r0 hne)) hcb, polarUnit_mul sa (mul_ne_zero r0 hne),
      polarUnit_mul r0 hne, polarUnit_coe hrpos, one_mul, polarUnit_star (cf b), inv_inv]
  · intro y hy a ha hs'; rw [hs']
    have l1 := centre_frame (V := V) hodd hy
    have l0 (b) (hb : b ≠ y) : leadingFrame S V (cellCentre 0 y) b = 0 :=
      LocalPartition.leadingFrame_zero (cellCutoff_eq_zero_at_cellCentre hodd.pos hb)
    have hsh := cellPartition_eq_one_at_cellCentre hodd.pos hy
    have e : quaternionPairing S (leadingFrame S V (cellCentre 0 y)) (transportVector S V z (cellCentre 0 y)) =
        ((cellTransport S V z y : UnitQuaternion) : ℍ[ℝ]) := by
      rw [quaternionPairing, Finset.sum_eq_single_of_mem y hy]
      · rw [l1, star_one, one_mul]; unfold transportVector; simp [hsh]
      · intro b _ hb; rw [l0 b hb, star_zero, zero_mul]
    simp only [frameChange, e, BlockLines.polarUnit_coe]
end YangMills.Construction.BlockAverages
end
