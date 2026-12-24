import YangMills.Polymers.Chains.KernelsOnCellsProof
import YangMills.Minimizers.Chains.GaugeMapAtABondForm
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.GaugeDirectionKernel
open BlockAverages GaugeMap GaugeMotions LatticeFractionalIntegration PatchDifferences PatchPoints
open PowerWeightKernel CellKernels FiniteDifferences
variable {F : BlockFrame} {S : Finset F.Cell}

/-- At positive radial exponent the cubic potential of an L⁴ source is
bounded pointwise. Each halving of the radius gains a factor 2^(-θ). -/
private theorem shell_bound (x : Lattice4) (f g : Lattice4 → ℝ) {P : Finset Lattice4}
    {B θ N C : ℝ} (hg0 : ∀ y, 0 ≤ g y) (hB : 0 ≤ B) (hθ : 0 < θ) (hN : 0 < N) (hC : 0 ≤ C)
    (cost : C * (2 : ℝ) ^ (-θ) + 216 ≤ C) (hg : ∑ y ∈ P, g y ^ 4 ≤ B ^ 4)
    (dom : ∀ y ∈ P, ∀ r : ℕ, max 1 (supNorm (y - x)) ≤ r → f y ≤ (r / N) ^ θ * g y) :
    ∀ (r : ℕ) (A : Finset Lattice4), A ⊆ P → (∀ y ∈ A, max 1 (supNorm (y - x)) ≤ r) →
      ∑ y ∈ A, cubicKernel (x - y) * f y ≤ C * ((r : ℝ) / N) ^ θ * B := fun r => by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro A hAP hA; by_cases hr : r = 0
    · have he : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by have := hA y hy; omega
      rw [he, Finset.sum_empty]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    let near := fun y : Lattice4 => max 1 (supNorm (y - x)) ≤ r / 2
    let D := A.filter fun y => ¬near y; have hD : D ⊆ A := Finset.filter_subset _ _
    have hcard : (D.card : ℝ) ≤ (3 * (r : ℝ)) ^ 4 :=
      (card_le_of_supNorm_sub_le D x r (fun y hy => (le_max_right _ _).trans (hA y (hD hy)))).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 4)
    have hsum : ∑ y ∈ D, g y ≤ (3 * (r : ℝ)) ^ 3 * B := by
      refine FinitePowerEstimates.sum_le_of_card_and_sum_pow_le (p := 3) (U := B ^ 4)
        (fun y _ => hg0 y) (by positivity) hcard ?_ (le_of_eq (by ring))
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => g y ^ 4) (hD.trans hAP)
        fun _ _ _ => by positivity).trans hg
    have outer : ∑ y ∈ D, cubicKernel (x - y) * f y ≤ 216 * ((r : ℝ) / N) ^ θ * B := by
      have each (y) (hy : y ∈ D) : cubicKernel (x - y) * f y ≤ 8 / (r : ℝ) ^ 3 * (((r : ℝ) / N) ^ θ * g y) := by
        have h := (Finset.mem_filter.mp hy).2; unfold near at h
        let d := max 1 (supNorm (y - x))
        have hrd : (r : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show r ≤ 2 * d by unfold d; omega)
        have hk : cubicKernel (x - y) ≤ 8 / (r : ℝ) ^ 3 := by
          rw [cubicKernel, supNorm_sub_comm x y]; change 1 / (d : ℝ) ^ 3 ≤ _
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact (pow_le_pow_left₀ (by positivity) hrd 3).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (dom y (hAP (hD hy)) r (hA y (hD hy))) (cubicKernel_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hk (mul_nonneg (by positivity) (hg0 y)))
      refine (Finset.sum_le_sum each).trans ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)).trans_eq ?_
      field_simp <;> ring
    have hi := ih (r / 2) (by omega) (A.filter near) ((Finset.filter_subset _ _).trans hAP)
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have hhalf : (((r / 2 : ℕ) : ℝ) / N) ^ θ ≤ (2 : ℝ) ^ (-θ) * ((r : ℝ) / N) ^ θ := by
      rw [Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hθ.le
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hN.le
      rw [inv_mul_eq_div, le_div_iff₀ (by norm_num)]; exact_mod_cast (show r / 2 * 2 ≤ r by omega)
    rw [← Finset.sum_filter_add_sum_filter_not A near]
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost
      (show 0 ≤ ((r : ℝ) / N) ^ θ by positivity)) hB
    exact (add_le_add (hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf hC) hB)) outer).trans (by linarith only [ht])

private def shellCost (θ : ℝ) := 216 / (1 - (2 : ℝ) ^ (-θ))
private def potentialCost (θ : ℝ) := shellCost θ * (64 : ℝ) ^ θ * (41 ^ 4 * 4)
private theorem shellCost_pos {θ : ℝ} (hθ : 0 < θ) : 0 < shellCost θ :=
  div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

variable {V : F.GaugeField F.top} {Cs Ch : ℝ} {z : F.Cell}
private theorem weighted_potential_le {θ δ A : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (ctx : PatchPotentials.PotentialSetting S V Cs Ch) {U : ChainChart F} (hU : WeightedChartBound S
    (referenceFieldChain S V) U δ θ A) {x : Lattice4} (hx : x ∈ patchDomain S z) : ∑ y ∈ patchDomain S z,
    cubicKernel (x - y) * formNormOn S (fun a i => U.fine a i) (patchSite S z y) ≤ potentialCost θ * A := by
  let N := F.blockSide ^ F.top; let p := patchSite S z x
  let w := classWeight F (fun _ => 0) θ p 0
  let f := formNormOn S (fun a i => (U.fine a i : ℍ[ℝ]))
  let g := fun y => w (patchSite S z y) * f (patchSite S z y)
  have ho := ctx.odd_side
  have hN : 0 < N := Nat.one_le_pow _ _ ho.pos
  have hw (a) : 0 ≤ w a := (CellKernels.classWeight_pos ho.pos _ θ p a).le
  have hf (a) : 0 ≤ f a := formNormOn_nonneg _ _
  have hg (y) : 0 ≤ g y := mul_nonneg (hw _) (hf _)
  obtain ⟨m, hm, hreg⟩ := ctx.regular
  have hcell (a) (ha : a ∈ cellBall S z 20) : weightedLpNormOnCell 4 S w (restrictToPatch S z f) a ≤ 4 * A := by
    have hle := PatchPotentials.seminorm_restrictToPatch_le
      (weightedLpNormOnCell_isCellSeminorm (q := 4) (by norm_num) S w) f a z
    refine hle.trans ((BondSiteNorms.weightedLpNormOnCell_formNormOn_le
      (S := S) (p := 4) (by norm_num) hw (fun a i => (U.fine a i : ℍ[ℝ])) a).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    let D := decayWeights F δ θ p a
    have parts := (BlockWeights.localNorm_sums_le S (referenceFieldChain S V) U D {a}
      ((Real.sqrt_le_sqrt (CoordinateSeminorms.localNormSq_mono_cells S
        (BlockWeights.singleton_subset_cellBall ((Finset.mem_filter.mp ha).1)) _ _ _)).trans
        ((CoordinateSeminorms.localNorm_le_weightedNorm S _ U D a).trans (hU p a θ (.inl rfl))))).1
    refine le_of_sq_le_sq ?_ hA; rw [BondSiteNorms.cellBondNorm_four_sq]
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩; rw [← pow_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun b hb => ?_))) parts
    have ea : enclosingCell b.1 = a := Finset.mem_singleton.mp (Finset.mem_filter.mp hb).2
    have ew : w b.1 = D 0 b.1 := by simp [w, D, classWeight, decayWeights, ea, BlockLines.cellSupDist_self]
    rw [ew] <;> rfl
  have hQ : (∑ y ∈ patchDomain S z, |g y| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤ 41 ^ 4 * (4 * A) :=
    (patch_lpNorm_le_sum_cellBall ctx.ambient ho (S := S) (z := z) hreg hm (q := 4) (by norm_num) w f).trans
      (BlockLines.sum_cellBall_le (by norm_num) (by positivity) hcell)
  have h4 : ∑ y ∈ patchDomain S z, g y ^ 4 ≤ (41 ^ 4 * (4 * A)) ^ 4 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)] at hQ
    have ha (y) : |g y| = g y := abs_of_nonneg (hg y); simpa only [Real.rpow_ofNat, ha] using hQ
  have hdom (y) (hy : y ∈ patchDomain S z) (n : ℕ) (hn : max 1 (supNorm (y - x)) ≤ n) :
      f (patchSite S z y) ≤ ((n : ℝ) / N) ^ θ * g y := by
    have hp : patchChart S z p = x := ctx.patchChart_patchSite hx
    have hd : (clippedRadius N x y : ℝ) ≤ n := by exact_mod_cast (min_le_right N _).trans hn
    have hd0 : 0 < (clippedRadius N x y : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp (one_le_clippedRadius N hN x y)
    unfold g w
    rw [classWeight_patchSite ctx.ambient ho (S := S) (z := z) _ _ _ (patchDomain_coord_bounds hy), hp, Real.exp_zero, one_mul]
    unfold radialPowerWeight; rw [Real.rpow_neg (by positivity), ← mul_assoc]
    refine le_mul_of_one_le_left (hf _) ?_; rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hd (by positivity)) hθ.le
  have hcost : shellCost θ * (2 : ℝ) ^ (-θ) + 216 ≤ shellCost θ := by
    have h : 0 < 1 - (2 : ℝ) ^ (-θ) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have he : shellCost θ * (1 - (2 : ℝ) ^ (-θ)) = 216 := div_mul_cancel₀ _ h.ne'; linarith
  refine (shell_bound x (fun y => f (patchSite S z y)) g hg (by positivity)
    hθ (by positivity : 0 < (N : ℝ)) (shellCost_pos hθ).le hcost h4 hdom (64 * N) _
    (Finset.Subset.refl _) (patch_radius ho hx)).trans_eq ?_
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ≠ 0)]
  norm_num [potentialCost]
  <;> ring

/-- Restrict the nonlinear remainder to a patch. The covariant difference
drops out of the path integral up to a single transport error. -/
private theorem local_error {θ δ A C T : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ctx : PatchPotentials.PotentialSetting S V Cs Ch) {U : ChainChart F}
    (hU : WeightedChartBound S (referenceFieldChain S V) U δ θ A)
    (ξ : F.Site 0 → ℍ[ℝ]) (u : F.Site 0 → Fin 4 → ℍ[ℝ]) (hξ : ∀ x ∈ sitesOfCells S 0, ‖ξ x‖ ≤ T)
    (hu : ∀ b ∈ innerBonds S 0, ‖covariantDiff (referenceFieldChain S V 0) ξ b.1 b.2 + u b.1 b.2‖ ≤
      C * ‖U.fine b.1 b.2‖ * (‖ξ b.1‖ + ‖ξ (b.1 + unitStep 0 b.2)‖))
    (hz : z ∈ S) : ∃ E : ℍ[ℝ], ∀ x ∈ patchDomain S z,
      ‖localPotential S V (referenceFieldChain S V 0) z u x - localSection S V z ξ x + E‖ ≤
        36 * Ch * (2 * C * potentialCost θ * A + 10368 * Cs) * T := by
  have hR := ctx.frames z hz
  obtain ⟨H, G, hk⟩ := PatchPotentials.exists_homotopyKernels_patchDomain ctx hz
  let R₀ := referenceFieldChain S V 0
  let w := fun a i => covariantDiff R₀ ξ a i + u a i
  let f := formNormOn S (fun a i => (U.fine a i : ℍ[ℝ]))
  let l := localSection S V z ξ; let X := patchSite S z
  let N : ℝ := cellSideLength F
  let g := fun a => 2 * C * T * f (X a) + 2 * Cs / N * T
  have hN : 0 < N := ctx.cellSideLength_pos
  have hCs := ctx.coldness_nonneg
  have hCh := ctx.kernelConst_nonneg
  have hg (a) : 0 ≤ g a := by
    have h : 0 ≤ f (X a) := formNormOn_nonneg _ _
    unfold g; positivity
  have hw (x) : formNormOn S w x ≤ 2 * C * T * f x := by
    unfold f formNormOn; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_; by_cases hb : (x, i) ∈ innerBonds S 0
    · rw [if_pos hb, if_pos hb]
      obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hb; refine (hu _ hb).trans ?_
      change C * ‖U.fine x i‖ * (‖ξ x‖ + ‖ξ (x + unitStep 0 i)‖) ≤ 2 * C * T * ‖U.fine x i‖
      exact (mul_le_mul_of_nonneg_left (add_le_add (hξ x h1) (hξ _ h2)) (by positivity)).trans_eq (by ring)
    · rw [if_neg hb, if_neg hb, mul_zero]
  have step (a) (i) (ha : a ∈ patchDomain S z) (ha' : a + basisVector i ∈ patchDomain S z) :
      ‖latticeDifference l a i + localForm S V R₀ z u a i‖ ≤ g a + g (a + basisVector i) := by
    have h := (PatchPotentials.norm_localForm_le ctx w ha ha').trans (add_le_add (hw _) (hw _)); unfold w at h
    rw [PatchForms.localForm_apply_add_fun, localForm_eq_latticeDifference_add] at h
    have ht := hξ (X (a + basisVector i)) (ctx.patchSiteSet_subset z (Finset.mem_image_of_mem _ ha'))
    have hb := (norm_remainderForm_bound hR ξ ha ha').trans (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [← mul_div_assoc] at hb
    let d := remainderForm S V z ξ a i
    let p := latticeDifference l a i; let q := localForm S V R₀ z u a i
    have hrew : p + q = p + d + q - d := by abel
    change ‖p + q‖ ≤ _
    refine hrew.symm ▸ (norm_sub_le _ _).trans ((add_le_add h hb).trans ?_); unfold g
    have : 0 ≤ 2 * Cs / N * T := by positivity
    change 2 * C * T * f (X a) + 2 * C * T * f (X (a + basisVector i)) + 2 * Cs / N * T ≤ _; linarith
  refine ⟨endpointMean (9 * (cellSideLength F).toNat) (fun _ => 12 * cellSideLength F) l, @fun x hx => ?_⟩
  rw [show ∀ a b c : ℍ[ℝ], a - b + c = a - (b - c) from fun _ _ _ => by abel, hk.endpoint_formula l x hx, sub_neg_eq_add, add_comm,
    localPotential, hk.pathMean_eq _ x hx, hk.pathMean_eq _ x hx, ← Finset.sum_add_distrib]
  simp only [← smul_add]
  refine (PatchPotentials.norm_pathSum_le hk hCh (fun a i => latticeDifference l a i + localForm S V R₀ z u a i) g hg
    (fun a ha i hb => step a i ha hb) x).trans ?_
  have k := sum_cube_le x (patchDomain S z) (64 * F.blockSide ^ F.top)
    (Nat.one_le_iff_ne_zero.mpr (by have := ctx.odd_side.pos; positivity))
    (fun y hy => (le_max_right _ _).trans (patch_radius ctx.odd_side hx y hy))
  have hsum : ∑ y ∈ patchDomain S z, cubicKernel (x - y) ≤ 81 * (64 * N) := by
    simpa only [N, PatchPotentials.cellSideLength_cast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show ∀ y, cubicKernel (y - x) = cubicKernel (x - y) from fun y => by rw [cubicKernel, cubicKernel,
        supNorm_sub_comm y x]] using k
  have hpot := weighted_potential_le hθ hA ctx hU hx
  have he : ∑ y ∈ patchDomain S z, cubicKernel (x - y) * g y = 2 * C * T * ∑ y ∈
    patchDomain S z, cubicKernel (x - y) * f (X y) + 2 * Cs / N * T * ∑ y ∈ patchDomain S z, cubicKernel (x - y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by unfold g; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpot (by positivity))
    (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity)).trans_eq ?_
  field_simp <;> ring

private theorem norm_mean_const {g : Lattice4 → ℍ[ℝ]} {B : ℝ} (hL : 0 < F.blockSide)
    (hg : ∀ x ∈ cellOffsets F, ‖g x‖ ≤ B) : ‖cellMean F g‖ ≤ B := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  refine (norm_cellMean_le hL g (fun _ => B) hg).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_cellOffsets_eq hL]; field_simp

private theorem glued_estimate {D B : ℝ} (ctx : PatchPotentials.PotentialSetting S V Cs Ch)
    (ξ : F.Site 0 → ℍ[ℝ]) (u : F.Site 0 → Fin 4 → ℍ[ℝ]) (he : ∀ z ∈ S, ∃ E : ℍ[ℝ], ∀ a ∈ patchDomain S z,
    ‖localPotential S V (referenceFieldChain S V 0) z u a - localSection S V z ξ a + E‖ ≤ D) (hm : ∀ z ∈ S,
    ‖frameCellMean S V z ξ‖ ≤ B) (hmap : ∀ x ∈ sitesOfCells S 0, gaugeMap S V (referenceFieldChain S V 0) u x = 0)
    (x) (hx : x ∈ sitesOfCells S 0) : ‖ξ x‖ ≤ 2 * D + B + 625 * (2 * D + B + B) := by
  let R := referenceFieldChain S V 0; let g := gluedPotential S V R u
  have ho := ctx.odd_side
  have hg (s) (hs : s ∈ sitesOfCells S 0) : ‖g s - ξ s‖ ≤ 2 * D + B := by
    have h1 := PatchLocality.sum_cellPartition ctx.ambient ho hs
    have h2 : ξ s = ∑ z ∈ S, cellPartition S s z • ξ s := by rw [← Finset.sum_smul, h1, one_smul]
    unfold g gluedPotential; rw [h2, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun z => cellPartition S s z * (2 * D + B)) ?_).trans_eq
      (by rw [← Finset.sum_mul, h1, one_mul]))
    intro z hz; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (PatchLocality.cellPartition_nonneg _ _)]
    by_cases h0 : cellPartition S s z = 0
    · rw [h0, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (PatchLocality.cellPartition_nonneg _ _)
    have hd := GaugeRemainderBounds.cellSupDist_le_one_of_cellPartition_ne_zero ho h0
    have ha := patchChart_mem_patchDomain_of_near ctx.ambient ho (S := S) (z := z) hs (hd.trans (by decide))
    obtain ⟨E, hE⟩ := he z hz; let P := localPotential S V R z u
    let L := localSection S V z ξ; let a := patchChart S z s
    let d := fun b => P b - L b + E
    have hm' : ‖cellMean F d‖ ≤ D :=
      norm_mean_const ho.pos fun b hb => hE b (BondShares.mem_patchDomain_of_mem_cellOffsets hz ho.pos hb)
    have id : P a - cellMean F P - L a = d a - cellMean F d - cellMean F L := by
      unfold d; rw [cellMean_add, cellMean_const ho.pos, PatchPotentials.cellMean_sub]; abel
    have h : ‖P a - cellMean F P - L a‖ ≤ 2 * D + B := by
      rw [id]
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hE _ ha) hm'))
        (hm z hz)).trans_eq (by ring))
    rw [← BlockLines.norm_adjointAction (frameChange S V z s)⁻¹, BlockLines.adjointAction_sub,
      CellBumps.adjointAction_inv_adjointAction]
    unfold L a localSection at h; rwa [patchSite_patchChart (S := S) (z := z)] at h
  let b := fun z => frameCellMean S V z g
  have hb (z) (hz : z ∈ S) : ‖b z‖ ≤ 2 * D + B + B := by
    refine (norm_le_norm_sub_add (b z) (frameCellMean S V z ξ)).trans (add_le_add ?_ (hm z hz))
    change ‖cellMean F (localSection S V z g) - cellMean F (localSection S V z ξ)‖ ≤ _
    rw [← PatchPotentials.cellMean_sub]; refine norm_mean_const ho.pos fun a ha => ?_
    rw [localSection, localSection, ← BlockLines.adjointAction_sub, BlockLines.norm_adjointAction]
    exact hg _ (GaugeMapLinear.patchSite_mem_sitesOfCells S ho z hz a ha)
  have e : g x = cellBumpSection S V b x := sub_eq_zero.mp (hmap x hx)
  refine (norm_le_norm_sub_add (ξ x) (g x)).trans (add_le_add (by rw [norm_sub_rev]; exact hg x hx) ?_)
  rw [e]
  exact (CellBumps.norm_cellBumpSection_le S V ho b hx).trans
    (mul_le_mul_of_nonneg_left (hb _ (BlockLines.enclosingCell_mem ho hx)) (by norm_num))

private def kernelConstant (θ Ch C C₀ Cm : ℝ) := 4 * (36 * Ch * (2 * C₀ * potentialCost θ + 10368 * C) + 2 * Cm) * 626

end YangMills.Construction.GaugeDirectionKernel

namespace YangMills.Construction.GaugeDirections
open BlockAverages QuaternionLog PlaquetteLinearization GaugeMotions
variable {F : BlockFrame}
def gaugeDirection (R : F.FieldChain) (U : ChainChart F) :
    (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Site 0 → Fin 4 → imaginaryQuaternions) where
  toFun ξ := fun x i => pureComponentCLM (gaugeTangent (U.fine x i)
    (ξ x, adjointAction (R 0 x i) (ξ (x + unitStep 0 i))))
  map_add' ξ ξ' := funext fun x => funext fun i => by
    simp only [Pi.add_apply, Submodule.coe_add, BlockAverages.adjointAction_add, ← Prod.mk_add_mk, map_add]
  map_smul' t ξ := funext fun x => funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply, Submodule.coe_smul, BlockAverages.adjointAction_smul,
      ← Prod.smul_mk, map_smul]
open BlockAverages.RotatedTopAction in
theorem regularChainGaugeDirections : regularChainGaugeDirectionsStatement := by
  obtain ⟨K, r, hK, hr, hT⟩ := exists_gaugeTangent_bound
  obtain ⟨c₀, hc0, hc⟩ := exists_between (lt_min hr GaugedCriticality.logRadius_pos)
  obtain ⟨c1, c3⟩ := lt_min_iff.mp hc
  refine ⟨c₀, K, hc0, hK, fun F a S R U W hodd hreg hu hmu => ⟨gaugeDirection R U, ?_, ?_⟩⟩
  · intro ξ htop; have hJ := hasDerivAt_chartAction_gaugedChart R U ξ hodd hreg a W htop
    let C := gaugedChart R U ξ S
    have hcurve : ∃ A, IsChartCurve S C U A := by
      refine GaugedCriticality.exists_isChartCurve_chartOf (X := fieldsAlongGauge R U ξ) hodd R U hreg
        (fun b hb => lt_of_le_of_lt (hu b hb) c3) (fun j hj b hb => lt_of_le_of_lt (hmu j hj b hb) c3) ?_ ?_
      · intro j hj x i hx hy; have hg := gaugeAtLevel_curve hodd R U ξ hreg j hj.le
        exact analyticAt_mul_unit (analyticAt_mul_unit (hg x hx).1
          (g' := fun _ => chartField R U j x i) analyticAt_const) (analyticAt_inv_unit (hg _ hy).1)
      · intro j _ x i _ _; simp [fieldsAlongGauge, gaugedChainFields, gaugeTransform, gaugeAtLevel_zero]
    obtain ⟨A, hcurve⟩ := hcurve
    have hbase (b) (hb : b ∈ innerBonds S 0) : HasDerivAt (fun τ => (C τ).fine b.1 b.2)
        (pureComponentCLM (fderiv ℝ qlog ((bottomBondElement R U ξ 0 b.1 b.2 : UnitQuaternion) : ℍ[ℝ])
          ((ξ b.1 : ℍ[ℝ]) * ((expUnit (U.fine b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) -
            ((expUnit (U.fine b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) *
              _root_.YangMills.Construction.BlockAverages.adjointAction (R 0 b.1 b.2) (ξ (b.1 + unitStep 0 b.2))))) 0 := by
      have he : (fun τ => (C τ).fine b.1 b.2) =
          fun τ => LumpContours.minimalLog (bottomBondElement R U ξ τ b.1 b.2) := by
        funext τ
        simp [C, gaugedChart, GaugedCriticality.chartOf, hb, fieldsAlongGauge, gaugedChainFields,
          gaugeTransform, chartField, bottomBondElement, mul_assoc]
      rw [he]
      refine GaugedCriticality.hasDerivAt_minimalLog (g := fun τ => bottomBondElement R U ξ τ b.1 b.2)
        (hasDerivAt_bottomBondElement R U ξ b) ?_
      rw [bottomBondElement_zero]; exact GaugedCriticality.norm_expUnit_sub_one_lt (lt_of_le_of_lt (hu b hb) c3)
    let B : ChainChart F := ⟨gaugeDirection R U ξ, A.coarse⟩
    have hB : IsChartCurve S C U B := by
      refine ⟨hcurve.1, fun b hb => ?_, hcurve.2.2⟩
      have h := hbase b hb; rwa [bottomBondElement_zero] at h
    obtain ⟨D, _, hD⟩ := BlockAverages.regularChainFirstVariation F a S R U W hodd hreg
    exact ⟨B, rfl, (hD _ B (GaugedCriticality.isChartCurve_chartMove S U B)).congr_deriv ((hD C B hB).unique hJ)⟩
  · intro ξ b hb; let w := (U.fine b.1 b.2 : ℍ[ℝ])
    let a := (ξ b.1 : ℍ[ℝ]); let d := adjointAction (R 0 b.1 b.2) (ξ (b.1 + unitStep 0 b.2))
    have e : a - d = -covariantDiff (R 0) (fun x => ξ x) b.1 b.2 := (neg_sub _ _).symm
    have h := (norm_pureComponent_le _).trans (hT w a d (lt_of_le_of_lt (hu b hb) c1))
    rw [e, sub_neg_eq_add, pureComponent_add,
      BlockAverages.pureComponent_of_re_eq_zero (GaugeDirectionKernel.re_covariantDiff (R 0) ξ b.1 b.2),
      add_comm (pureComponent _), show ‖d‖ = ‖(ξ (b.1 + unitStep 0 b.2) : ℍ[ℝ])‖ from
        BlockLines.norm_adjointAction _ _] at h
    exact h
end YangMills.Construction.GaugeDirections

namespace YangMills.Construction.SliceCriticality
open BlockAverages GaugeMap GaugeMotions GaugeMapLinear GaugeDirectionKernel
variable {F : BlockFrame} {S : Finset F.Cell}
def formCoeLinear (F : BlockFrame) : (F.Site 0 → Fin 4 → imaginaryQuaternions) →ₗ[ℝ] (F.Site 0 → Fin 4 → ℍ[ℝ]) :=
  LinearMap.compLeft (LinearMap.compLeft imaginaryQuaternions.subtype _) _
def generatorLinear (R : F.FieldChain) (U : ChainChart F) (j : ℕ) :
    (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Site j → ℍ[ℝ]) where
  toFun ξ := gaugeGeneratorAtLevel R U ξ j
  map_add' ξ ξ' := by
    apply funext
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro y
      simp only [Pi.add_apply, gaugeGeneratorAtLevel, ih, mul_add, add_mul, Finset.sum_add_distrib, smul_add, pureComponent_add]
  map_smul' t ξ := by
    apply funext
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro y
      simp only [Pi.smul_apply, RingHom.id_apply, gaugeGeneratorAtLevel, ih,
        mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, pureComponent_smul]
      rw [smul_comm t, smul_comm t]
theorem sliceCriticalImpliesCritical (hR : smallChartIsRegularStatement) (hM : compositeMeanStatement)
    (hF : GaugeCurlBound.gaugeFrameBoundsStatement) : sliceCriticalImpliesCriticalStatement := by
  obtain ⟨⟨c₀, C₀, hc₀, hC₀, hG⟩, ⟨LR, hR⟩, ⟨LM, hM⟩⟩ := GaugeDirections.regularChainGaugeDirections, hR, hM
  obtain ⟨C, cF, Ch, LF, hC, hcF, hCh, hF⟩ := hF
  refine @fun a del θ ha hd hd8 hθ => ⟨max (max LR LM) LF, fun L hodd hge => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := (max_le_iff.mp hge).imp max_le_iff.mp id
  obtain ⟨cR, hcR, hR'⟩ := hR L hodd g1 del hd hd8
  obtain ⟨cM, Cm, hcM, hCm, hM'⟩ := hM L hodd g2 del hd hd8; let B := kernelConstant θ Ch C C₀ Cm
  have hB : 0 < B := by
    have := shellCost_pos hθ
    unfold B kernelConstant potentialCost; positivity
  let c := min (min cR cM) (min cF (min c₀ (1 / B)))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨⟨q1, q2⟩, ⟨q3, q⟩⟩ := (le_min_iff.mp (le_refl c)).imp le_min_iff.mp le_min_iff.mp
  obtain ⟨q4, q5⟩ := le_min_iff.mp q
  refine ⟨c, hc, fun F m S hFL hamb hm hreg s V W hs hsc hcold U hW hcrit A => ?_⟩
  have hU := WeightedChartBound.sup_le hW; have hodd' : Odd F.blockSide := hFL ▸ hodd
  have hregU := (hR' F m S hFL hamb hm hreg s V hs (hsc.trans q1) hcold U (hU.trans q1)).1
  have hβ0 := CoordinateSeminorms.supWeightedNorm_nonneg S del (referenceFieldChain S V) U
  obtain ⟨D, hDadd, hDc⟩ := regularChainFirstVariation F a S (referenceFieldChain S V) U W hodd' hregU
  obtain ⟨H, hGd, hHb⟩ := hG F a S (referenceFieldChain S V) U W hodd' hregU
    (fun b hb => (GaugedCriticality.norm_fine_le (R := referenceFieldChain S V) hodd' U del 0 hb).trans
      ((hW 0 _ 0 (.inr rfl)).trans q4))
    (fun j hj b hb => (GaugedCriticality.norm_coarse_le (R := referenceFieldChain S V) hodd' U del 0 hj hb).trans
      ((hW 0 _ 0 (.inr rfl)).trans q4))
  have ctx := (hF F m S hodd' (hFL ▸ g3) hamb hm hreg s V hs (hsc.trans q3) hcold).context
  have hsmall : B * c ≤ 1 := (le_div_iff₀' hB).mp q5
  have hCom := hM' F m S hFL hamb hm hreg s V hs (hsc.trans q2) hcold U (hU.trans q2)
  obtain ⟨η, hg, hsame⟩ := SliceDecomposition.solveGaugeSystem S V (referenceFieldChain S V 0) hodd'
    (formCoeLinear F ∘ₗ H) (generatorLinear (referenceFieldChain S V) U F.top)
    (fun η x i => (H η x i).2) (fun η => GeneratorMeans.re_gaugeGeneratorAtLevel (referenceFieldChain S V) U η F.top)
    (fun η hgen hmap x hx => by
      change ∀ y ∈ S, gaugeGeneratorAtLevel (referenceFieldChain S V) U η F.top y = 0 at hgen
      let ξ := fun y => (η y : ℍ[ℝ])
      obtain ⟨p,hp,hξ⟩ := Finset.exists_max_image (sitesOfCells S 0) (fun w => ‖ξ w‖) ⟨x,hx⟩
      let T := ‖ξ p‖; have hT : 0 ≤ T := norm_nonneg _
      have hmean (z) (hz : z ∈ S) : ‖frameCellMean S V z ξ‖ ≤ Cm * (2 * c) * T := by
        have h4 : cellSiteNorm 4 S (fun _ => 1) ξ z ≤ (cellSideLength F : ℝ) * T := by
          simp only [cellSiteNorm, one_mul, Real.rpow_ofNat]
          refine CellKernels.rpow_inv_le_of_le_rpow (by norm_num) (by positivity)
            (mul_nonneg ctx.cellSideLength_pos.le hT) ?_
          rw [Real.rpow_ofNat, mul_pow]
          refine (Finset.sum_le_card_nsmul _ _ _ fun y hy =>
            pow_le_pow_left₀ (norm_nonneg _) (hξ y (Finset.mem_filter.mp hy).1) 4).trans ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (CellBumps.card_le_of_enclosingCell_eq S ctx.odd_side z _
            fun _ hy => Finset.mem_filter.mp hy) (by positivity)
        have hh := hCom η z hz; rw [hgen z hz] at hh
        simp only [_root_.YangMills.Construction.BlockAverages.adjointAction, mul_zero, zero_mul,
          zero_sub, norm_neg] at hh
        refine hh.trans ((mul_le_mul_of_nonneg_left
          ((div_le_iff₀ ctx.cellSideLength_pos).mpr (h4.trans_eq (mul_comm _ _)))
          (mul_nonneg hCm.le (add_nonneg hs.le hβ0))).trans ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hsc, hU]) hCm.le) hT
      let u := fun y i => (H η y i : ℍ[ℝ])
      have hb := glued_estimate ctx ξ u (fun z hz =>
        local_error hθ hc.le hC₀.le hT ctx hW ξ u hξ (hHb η) hz) hmean hmap p hp
      have hk := mul_le_mul_of_nonneg_right hsmall hT
      have hs' := mul_le_mul_of_nonneg_left hsc (show 0 ≤ Ch * C * T by positivity)
      have hm' : 0 ≤ Cm * c * T := by positivity
      change T ≤ _ at hb; unfold B kernelConstant at hk
      exact norm_le_zero_iff.mp ((hξ x hx).trans (show T ≤ 0 by linarith only [hk, hs', hm', hb])))
    A.fine
  obtain ⟨AG, hAGu, hAGc⟩ := hGd η hg; let R := referenceFieldChain S V
  have hsame' : ∀ x ∈ sitesOfCells S 0, gaugeMap S V (R 0) (fun x i => AG.fine x i) x =
      gaugeMap S V (R 0) (fun x i => A.fine x i) x := by rw [hAGu]; exact hsame
  let A' : ChainChart F := ⟨fun x i => A.fine x i - AG.fine x i, fun j y i => A.coarse j y i - AG.coarse j y i⟩
  have hslice : InGaugeSlice S V (R 0) A'.fine := fun s hs => by
    change gaugeMapLinear S V (R 0) (formCoeLinear F A.fine - formCoeLinear F AG.fine) s = 0
    simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using! (hsame' s hs).symm
  have hm (Z) := hDc _ Z (GaugedCriticality.isChartCurve_chartMove S U Z)
  have d1 : D A' = 0 := (hm A').unique (hcrit A' hslice); have d2 : D AG = 0 := (hm AG).unique hAGc
  have e : chartSum A' AG = A := by simp only [chartSum, chartMove, one_smul, A', sub_add_cancel]
  exact (hm A).congr_deriv (by rw [← e, hDadd, d1, d2, add_zero])
end YangMills.Construction.SliceCriticality
end
