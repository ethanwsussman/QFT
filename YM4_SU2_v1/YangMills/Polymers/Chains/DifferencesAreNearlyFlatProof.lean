import YangMills.Minimizers.Chains.GaugeMapAtABondForm
import YangMills.Polymers.Chains.WeightChains
import YangMills.Polymers.Defects.EnergyInTheChart
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.NearlyFlatDifferences
open BlockAverages GaugeMap LatticePaths PatchPoints LatticeFractionalIntegration
variable {S : Finset F.Cell}
theorem siteOfCoords_add_step (j : ℕ) (u : Lattice4) (st : PathStep) :
    siteOfCoords (F := F) j (u + FlatPairing.stepDisplacement st) = siteOfCoords j u + stepDisplacement j st := by
  rw [BlockAverages.ChartCoordinates.stepDisplacement_eq_siteOfCoords, BlockLines.siteOfCoords_add_fun]; rfl
alias scaleRadius_pos := _root_.YangMills.Construction.CoordinateSeminorms.scaleRadius_pos
theorem classWeight_pos (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) (l : ℕ)
    (x : F.Site l) : 0 < classWeight F φ θ p l x := by
  simp only [classWeight]; positivity [scaleRadius_pos hL l p x]
theorem sqrt_le_mul_sqrt_of_le {X a T : ℝ} (ha : 0 ≤ a) (h : X ≤ a ^ 2 * T) : Real.sqrt X ≤ a * Real.sqrt T := by
  calc Real.sqrt X ≤ Real.sqrt (a ^ 2 * T) := Real.sqrt_le_sqrt h
    _ = a * Real.sqrt T := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
theorem sum_sq_linearizedCurl_le (hodd : Odd F.blockSide) {S : Finset F.Cell}
    (R : F.GaugeField 0) (ξ : F.Site 0 → ℍ[ℝ]) (v : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (hv : ∀ x i, ((v x i : imaginaryQuaternions) : ℍ[ℝ]) = covariantDiff R ξ x i)
    (w : F.Site 0 → ℝ) (hw0 : ∀ x, 0 ≤ w x) (B : ℝ)
    (hcurv : ∀ q ∈ innerPlaquettes S 0, 2 * ‖((plaquetteHolonomy R q : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ B) :
    ∑ q ∈ plaquettesOver S S 0, (w q.1 * ‖linearizedCurl R v q‖) ^ 2 ≤
      (4 * (B * (F.blockSide : ℝ) ^ F.top)) ^ 2 * ∑ z ∈ S, cellSiteNorm 4 S w ξ z ^ 2 := by
  have hterm (q) (hq : q ∈ plaquettesOver S S 0) : (w q.1 * ‖linearizedCurl R v q‖) ^ 2 ≤
      B ^ 2 * (w q.1 * ‖ξ q.1‖) ^ 2 := by
    have hqp : q ∈ innerPlaquettes S 0 := (Finset.mem_filter.1 hq).1
    have h2 : ‖linearizedCurl R v q‖ ≤ B * ‖ξ q.1‖ := by
      rw [PlaquetteLinearization.curl_covariantDiff _ ξ v hv q]
      exact (BlockLines.norm_adjointAction_sub_le _ _).trans (mul_le_mul_of_nonneg_right (hcurv q hqp) (norm_nonneg _))
    rw [← mul_pow, mul_left_comm B]
    exact pow_le_pow_left₀ (mul_nonneg (hw0 _) (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 (hw0 _)) 2
  have hsum : ∑ q ∈ plaquettesOver S S 0, (w q.1 * ‖ξ q.1‖) ^ 2 ≤ 16 * ∑ x ∈ sitesOfCells S 0, (w x * ‖ξ x‖) ^ 2 := by
    refine le_trans ?_ (WeightedAverages.Sums.sum_innerPlaquettes_le (S := S) (l := 0)
      (g := fun x => (w x * ‖ξ x‖) ^ 2) fun _ => sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hcell : ∑ x ∈ sitesOfCells S 0, (w x * ‖ξ x‖) ^ 2 ≤
      ((F.blockSide : ℝ) ^ F.top) ^ 2 * ∑ z ∈ S, cellSiteNorm 4 S w ξ z ^ 2 := by
    have hmap : ∀ x ∈ sitesOfCells S 0, enclosingCell x ∈ S := fun _ hx => BlockLines.enclosingCell_mem hodd hx
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
    have h := CellKernels.weightedLpNormOnCell_le_of_exponent_lt hodd (Q := 2) (P := 4)
      (by norm_num) (by norm_num) (by norm_num) S w (fun x => ‖ξ x‖) z
    have hn (x) : |w x * ‖ξ x‖| = w x * ‖ξ x‖ := abs_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))
    simp only [weightedLpNormOnCell, hn, one_mul, PatchPotentials.cellSideLength_cast,
      Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    simpa only [← mul_pow] using! (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).1 h
  have hs := Finset.sum_le_sum hterm; rw [← Finset.mul_sum] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_left hcell (by norm_num))) (sq_nonneg B)).trans_eq (by ring))
theorem sum_sq_innerBonds_top_le {S : Finset F.Cell} (T : F.Cell → ℝ) (Wt : F.Site F.top × Fin 4 → ℝ) (Dc : ℝ)
    (hterm : ∀ c ∈ innerBonds S F.top, 0 ≤ Wt c ∧ Wt c ≤ Dc * (T c.1 + T (c.1 + unitStep F.top c.2))) :
    ∑ c ∈ innerBonds S F.top, Wt c ^ 2 ≤ (4 * Dc) ^ 2 * ∑ z ∈ S, T z ^ 2 := by
  have h1 (c) (hc : c ∈ innerBonds S F.top) : Wt c ^ 2 ≤
      2 * Dc ^ 2 * (T c.1 ^ 2 + T (c.1 + unitStep F.top c.2) ^ 2) := by
    obtain ⟨h0, h2⟩ := hterm c hc; refine (pow_le_pow_left₀ h0 h2 2).trans ?_
    rw [mul_pow, mul_comm 2, mul_assoc (Dc ^ 2)]; exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg Dc)
  obtain ⟨hl, hr⟩ := sum_top_bond_endpoints_le (S := S) (fun z => T z ^ 2) (fun _ => sq_nonneg _)
  have hs := Finset.sum_le_sum h1; rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity)).trans_eq (by ring))

open PotentialMeans PatchPotentials in
variable {V : F.GaugeField F.top} {y : F.Cell} {i : Fin 4} {K : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} in
private theorem mean_otherFrame (hN : CellNormFamily S Md Lf Sr σ K) (hodd : Odd F.blockSide) {b : F.Cell} (hb : b ∈
    S) (hd : cellSupDist y b ≤ 22) {ξ : F.Site 0 → ℍ[ℝ]} (hmf : siteMean (inFrame S V ξ b) b = 0) {A : ℝ} (hA : 0 ≤ A)
    (hK : 0 ≤ K) {g : UnitQuaternion} (hg : ∀ x ∈ cellSites S b, ‖(patchFrameTransition S V b y x : ℍ[ℝ]) - g‖ ≤ A) :
    σ y * ‖siteMean (inFrame S V ξ y) b‖ ≤ 2 * A * (K * (K * Md (fun x => ‖ξ x‖) b / (cellSideLength F : ℝ))) := by
  have hNp : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have hsum := siteMean_changeFrame hodd hb ξ (fun x => ‖ξ x‖) (fun _ _ => rfl) hg
  rw [hmf, show adjointAction g 0 = 0 by simp [adjointAction], sub_zero] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (hN.scale_pos _).le).trans ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (hN.scale_le_of_near y b hd) (by positivity)).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (scale_mul_cellMean_le hN hodd hb (fun x => ‖ξ x‖)) hK
private theorem combine_errors {K A B D s N u u' t t' : ℝ} (hK : 0 < K) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hs : 0 < s) (hN : 0 < N) (hu : 0 ≤ u) (hu' : 0 ≤ u') (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    B * s * (K * (4 * u) + K * (K * (4 * u'))) + (2 * (A * s * (1 / N)) * (K * t + K * (K * t')) + 2 *
    (D * s) * (K * (K * t' / N))) ≤ ((4 * B + 2 * A + 2 * D) * (K + K ^ 2) * s) * ((u + t / N) + (u' + t' / N)) := by
  apply sub_nonneg.mp; ring_nf; positivity
private theorem joint_norm {B T : F.Cell → ℝ} {C N : ℝ} (hN : 0 < N)
    (hp : Real.sqrt (∑ z ∈ S, T z ^ 2) ≤ C * N * Real.sqrt (∑ z ∈ S, B z ^ 2)) :
    Real.sqrt (∑ z ∈ S, (B z + T z / N) ^ 2) ≤ (1 + C) * Real.sqrt (∑ z ∈ S, B z ^ 2) := by
  refine (FinitePowerEstimates.sqrt_sum_sq_add_le S B (fun z => T z / N)).trans ?_
  simp only [div_pow, ← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hN.le]
  rw [add_mul, one_mul]; exact add_le_add le_rfl ((div_le_iff₀ hN).mpr (by rwa [mul_right_comm]))
private theorem sum_nearly_flat {X Y Q T R C A J s N : ℝ} (hs : 0 < s) (hN : 0 < N) (ha : 0 < A) (hj : 0 < J)
    (hc : X ≤ 4 * (2 * (A * s * (1 / N) ^ 2) * N) * T) (ht : Y ≤ 4 * (J * s) * R)
    (hP : T ≤ C * N * Q) (hJ : R ≤ (1 + C) * Q) : X + Y ≤ (8 * A * C + 4 * J * (1 + C)) * s * Q := by
  refine (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hP (by positivity)))
    (ht.trans (mul_le_mul_of_nonneg_left hJ (by positivity)))).trans (le_of_eq ?_)
  field_simp; ring
open PotentialMeans PatchPotentials GaugeCurlBound
private theorem top_difference_le {V : F.GaugeField F.top} {C Ch s K : ℝ}
    {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ B T : F.Cell → ℝ} (hC : 0 < C) (hK : 0 < K) (hs : 0 < s)
    (data : GaugeFrameBounds S V (C * s) Ch) (hN : CellNormFamily S Md Lf Sr σ K)
    (ξ : F.Site 0 → ℍ[ℝ]) (v : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (hmf : CellMeanFree S V ξ) (hvD : ∀ x i, (v x i : ℍ[ℝ]) = covariantDiff (referenceFieldChain S V 0) ξ x i)
    (hBz : ∀ z, 0 ≤ B z) (hTz : ∀ z, 0 ≤ T z)
    (hform : ∀ z, Md (PatchDifferences.formNormOn S (toQuaternionForm v)) z ≤ 4 * B z)
    (hwT : Md (fun x => ‖ξ x‖) = T) {y : F.Cell} {i : Fin 4} (hc : (y, i) ∈ innerBonds S F.top) :
    σ y * ‖linearPart (referenceFieldChain S V) (baseOnlyChart v) F.top y i‖ ≤
      (4 * C + 2 * C + 2 * C) * (K + K ^ 2) * s * ((B y + T y / (F.blockSide : ℝ) ^ F.top) +
       (B (y + unitStep F.top i) + T (y + unitStep F.top i) / (F.blockSide : ℝ) ^ F.top)) := by
  have hodd := data.context.odd_side; have hL := hodd.pos
  have hNc : ((cellSideLength F : ℤ) : ℝ) = (F.blockSide : ℝ) ^ F.top := by simp [cellSideLength]
  have hNp : 0 < (F.blockSide : ℝ) ^ F.top := by positivity
  obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hc
  have hy : y ∈ S := BlockAverages.mem_sitesOfCells_top.mp h1
  have hy' : y + unitStep F.top i ∈ S := BlockAverages.mem_sitesOfCells_top.mp h2
  let b := y + unitStep F.top i
  have hd : cellSupDist y b ≤ 1 := BlockWeights.cellSupDist_add_unitStep_le y i
  have hmy (n) : y ∈ cellBall S y n := Finset.mem_filter.mpr ⟨hy, by rw [BlockLines.cellSupDist_self]; omega⟩
  have hmb (n) (hn : 1 ≤ n) : b ∈ cellBall S y n := Finset.mem_filter.mpr ⟨hy', hd.trans hn⟩
  have hyb : y ∈ cellBall S b 2 :=
    Finset.mem_filter.mpr ⟨hy, by rw [BlockLines.cellSupDist_comm]; exact hd.trans (by decide)⟩
  obtain ⟨g, hg⟩ := data.transition b hy' b (Finset.mem_filter.2 ⟨hy', by simp [cellSupDist]⟩) y hyb
  have hm0 := (siteMean_inFrame hodd S V ξ y).trans (hmf y hy)
  have hm1 := mean_otherFrame hN hodd hy' (hd.trans (by decide))
    ((siteMean_inFrame hodd S V ξ b).trans (hmf b hy')) (by positivity) hK.le hg
  have mem {x} (hx : x ∈ cellSites S y ∪ cellSites S b) : x ∈ PatchPoints.patchSiteSet S y :=
    (Finset.mem_union.mp hx).elim (data.context.mem_patchSiteSet_of_cellSupDist_le hy (by simp [cellSupDist]))
      (data.context.mem_patchSiteSet_of_cellSupDist_le hy' (hd.trans (by decide)))
  have ht := telescope_endpoints hN hodd hy hy' (hd.trans (by decide))
    (patchFrameForm S V y (toQuaternionForm v)) (inFrame S V ξ y) (fun _ => 0) (fun x => ‖ξ x‖)
    (fun _ => le_rfl) (fun _ => norm_nonneg _) (a := 0) le_rfl (b := 2 * (C * s / (cellSideLength F : ℝ)))
    (by positivity [data.context.cellSideLength_pos]) (fun x hx hx' => by
      rw [norm_sub_rev, patchFrameForm_base_eq, zero_mul, zero_add]
      have step := norm_step_add_form_le (data.context.frames y hy) ξ (fun t j => -(v t j : ℍ[ℝ])) (mem hx) (mem hx')
      simpa only [PatchForms.patchFrameForm, PatchForms.adjointAction_apply_neg, ← sub_eq_add_neg,
        toQuaternionForm, hvD, neg_add_cancel, norm_zero, zero_add] using step)
  rw [hm0, sub_zero, hwT, zero_mul, zero_add, hNc, div_eq_mul_one_div] at ht
  rw [hwT, hNc] at hm1
  have hp := data.top v y hy (y, i) hc (by simpa only [PotentialMeans.enclosingCell_self] using hmy 10)
    (by simpa only [PotentialMeans.enclosingCell_self] using hmb 10 (by decide))
  have hnv := scale_mul_nestedAverage_norm_le hodd hN v hy hy' (hd.trans (by decide))
  have hnv' := hnv.trans (add_le_add (mul_le_mul_of_nonneg_left (hform y) hK.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hform b) hK.le) hK.le))
  let A := patchFrameForm S V y (linearPart (referenceFieldChain S V) (baseOnlyChart v) F.top) y i
  let E := nestedAverage (patchFrameForm S V y (toQuaternionForm v)) F.top y i
  rw [← show ‖A‖ = ‖linearPart (referenceFieldChain S V) (baseOnlyChart v) F.top y i‖ from BlockLines.norm_adjointAction _ _]
  have he := mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add A E).trans
    (add_le_add hp (norm_le_norm_sub_add E (siteMean (inFrame S V ξ y) b)))) (hN.scale_pos y).le
  rw [mul_add, mul_add, mul_left_comm (σ y) (C * s)] at he
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left hnv' (by positivity : 0 ≤ C * s))
    (add_le_add ht hm1)).trans (combine_errors hK hC hC hC hs hNp (hBz y) (hBz b) (hTz y) (hTz b)))

theorem covariantDiffNearlyFlat (hFrames : gaugeFrameBoundsStatement) (hKe : cellKernelBoundsStatement) :
    covariantDiffNearlyFlatStatement := by
  obtain ⟨K, hK, hKe⟩ := hKe
  obtain ⟨C₁, c₁, Ch, L₁, hC₁, hc₁, hCh, hFrames⟩ := hFrames
  let Cq := 36 * Ch * (K ^ 2 + K ^ 5); let C₂ := 8 * Cq
  let J := (4 * C₁ + 2 * C₁ + 2 * C₁) * (K + K ^ 2)
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨min c₁ (1 / (4 * Cq * C₁)), max C₂ (8 * C₁ * C₂ + 4 * J * (1 + C₂)), L₁,
    lt_min hc₁ (by positivity), by positivity, ?_⟩
  intro F m S hodd hLge hamb hm hreg s V hs hsc hcold φ θ del p hθ hdel hφ ξ v hmf hvD; have hL := hodd.pos
  obtain ⟨hs1, hs2⟩ := le_min_iff.mp hsc; have data := hFrames F m S hodd hLge hamb hm hreg s V hs hs1 hcold
  have hN := hKe F m S hodd hamb hm hreg φ θ del p hθ hdel hφ
  have hsmall : 4 * Cq * (C₁ * s) ≤ 1 := by linarith only [(le_div_iff₀ (by positivity)).mp hs2]
  have hNc : ((cellSideLength F : ℤ) : ℝ) = (F.blockSide : ℝ) ^ F.top := by simp [cellSideLength]
  have hw0 (x) : 0 ≤ classWeight F φ θ p 0 x := (classWeight_pos hL φ θ p 0 x).le
  have hcurl := sum_sq_linearizedCurl_le hodd (referenceFieldChain S V 0) ξ v hvD
    (classWeight F φ θ p 0) hw0 (2 * (C₁ * s * (1 / (F.blockSide : ℝ) ^ F.top) ^ 2))
    (fun q hq => mul_le_mul_of_nonneg_left
      (by simpa only [levelScale, Nat.sub_zero, div_pow, one_pow] using! data.curvature q hq) zero_le_two)
  let N := (F.blockSide : ℝ) ^ F.top
  have hNp : 0 < N := by unfold N; positivity
  let w := classWeight F φ θ p 0
  let B := cellBondNorm 4 S w (toQuaternionForm v); let T := cellSiteNorm 4 S w ξ
  have hBz (z) : 0 ≤ B z := BondSiteNorms.cellBondNorm_nonneg 4 hw0 (toQuaternionForm v) z
  have hTz (z) : 0 ≤ T z := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (mul_nonneg (hw0 _) (norm_nonneg _)) _) _
  have hwT : weightedLpNormOnCell 4 S w (fun x => ‖ξ x‖) = T := funext fun z => by
    simp only [T, cellSiteNorm, weightedLpNormOnCell, cellSites, w, abs_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))]
  have hPo : Real.sqrt (∑ z ∈ S, T z ^ 2) ≤ C₂ * N * Real.sqrt (∑ z ∈ S, B z ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C₂ * N), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    apply Real.sqrt_le_sqrt; refine Finset.sum_le_sum fun z hz => ?_
    rw [← mul_pow]; refine pow_le_pow_left₀ (hTz z) ?_ 2
    have h := CellPoincare.bound data.context hK hsmall hN hmf hz
    have e : covariantDiff (referenceFieldChain S V 0) ξ = toQuaternionForm v :=
      funext fun x => funext fun i => (hvD x i).symm
    rw [e, hNc] at h; unfold T; rw [BondSiteNorms.cellSiteNorm_eq hw0]
    exact h.trans ((mul_le_mul_of_nonneg_left
      (BondSiteNorms.weightedLpNormOnCell_formNormOn_le (S := S) (p := 4) (by norm_num) hw0 (toQuaternionForm v) z)
      (by positivity)).trans_eq (by unfold C₂ Cq N B w; ring))
  have htop := sum_sq_innerBonds_top_le (S := S) (fun z => B z + T z / N) (fun c => classWeight F φ θ p F.top c.1 *
      ‖linearPart (referenceFieldChain S V) (baseOnlyChart v) F.top c.1 c.2‖) (J * s)
    (fun ⟨y, i⟩ hc => by
      refine ⟨mul_nonneg (classWeight_pos hL φ θ p _ _).le (norm_nonneg _), ?_⟩
      rw [GaugeCurlBound.classWeight_top F hodd.pos]
      exact top_difference_le hC₁ hK hs data hN ξ v hmf hvD hBz hTz
        (BondSiteNorms.weightedLpNormOnCell_formNormOn_le (S := S) (p := 4) (by norm_num) hw0 (toQuaternionForm v))
        hwT hc)
  simp only [BondSiteNorms.cellwiseL4Norm_eq, hNc]; constructor
  · refine (sum_nearly_flat hs hNp hC₁ hJ (sqrt_le_mul_sqrt_of_le (by positivity) hcurl)
      (sqrt_le_mul_sqrt_of_le (by positivity) htop) hPo (joint_norm hNp hPo)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (Real.sqrt_nonneg _)
  · exact hPo.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hNp.le) (Real.sqrt_nonneg _))
end YangMills.Construction.NearlyFlatDifferences

namespace YangMills.Construction.BlockAverages
namespace SliceNorm
theorem classWeight_succ_le {j : ℕ} (hj : j < F.top) (hodd : Odd F.blockSide) (φ : F.Cell → ℝ)
    (θ del : ℝ) (p : F.Site 0) (hθ : |θ| ≤ 1 / 8) (hdel : |del| ≤ 1 / 8)
    (hφ : ∀ y y', |φ y - φ y'| ≤ |del| * cellSupDist y y') (y : F.Site (j + 1)) (g : Fin 4 → ℤ)
    {k : Fin 4} (hg : g ∈ FlatPairing.twoBlockHull F.blockSide k) :
    classWeight F φ θ p (j + 1) y ≤ Real.exp (1 / 8) * (4 * (F.blockSide : ℝ)) ^ (1 / 8 : ℝ) *
      classWeight F φ θ p j (refineSite y + siteOfCoords j g) := by
  have hLn : 0 < F.blockSide := hodd.pos
  set x := refineSite y + siteOfCoords j g with hx
  have hcell : cellSupDist (enclosingCell y) (enclosingCell x) ≤ 1 := by
    refine LocalQuarticNorms.refineSite_mem_of_mem_twoBlockHull hj hodd hg (y := y)
      (P := fun z => cellSupDist (enclosingCell y) (enclosingCell z) ≤ 1) ?_ ?_
    · intro v hv
      rw [BlockLines.enclosingCell_refineSite_add hodd hj _ hv]; simp [cellSupDist]
    · intro v hv; rw [BlockLines.enclosingCell_refineSite_add hodd hj _ hv]
      exact LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le hj hodd y k
  have hexp : Real.exp (φ (enclosingCell y)) ≤ Real.exp (1 / 8) * Real.exp (φ (enclosingCell x)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have hc1 : (cellSupDist (enclosingCell y) (enclosingCell x) : ℝ) ≤ 1 := by exact_mod_cast hcell
    have hb := hφ (enclosingCell y) (enclosingCell x)
    have h3 : |del| * (cellSupDist (enclosingCell y) (enclosingCell x) : ℝ) ≤ 1 / 8 * 1 :=
      mul_le_mul hdel hc1 (by positivity) (by norm_num)
    linarith [le_abs_self (φ (enclosingCell y) - φ (enclosingCell x))]
  have hG := BlockLines.natAbs_of_twoBlockHull hLn hg
  set ρ := scaleRadius F j p x with hρ
  have hρpos : 0 < ρ := NearlyFlatDifferences.scaleRadius_pos hLn _ _ _; unfold classWeight
  rw [← hρ, ← div_mul_div_cancel₀ hρpos.ne', Real.mul_rpow
    (div_nonneg (NearlyFlatDifferences.scaleRadius_pos hLn _ _ _).le hρpos.le) (by positivity), mul_mul_mul_comm (Real.exp _)]
  refine mul_le_mul hexp ?_ (by positivity [NearlyFlatDifferences.scaleRadius_pos hLn (j + 1) p y]) (by positivity)
  exact mul_le_mul_of_nonneg_right (WeightedAverages.Chains.scaleRadius_rpow_ratio_le hodd hθ hj y g hG p) (by positivity)
theorem exp_mul_rpow_le_half (hL5 : 5 ≤ F.blockSide) :
    Real.exp (1 / 8) * (4 * (F.blockSide : ℝ)) ^ (1 / 8 : ℝ) ≤ (F.blockSide : ℝ) / 2 := by
  have hL : (5 : ℝ) ≤ F.blockSide := by exact_mod_cast hL5
  rw [← Real.exp_one_rpow, ← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
  refine LevelRecursion.eighthRoot_le_half (by positivity) (Nat.cast_nonneg _) ?_
  exact (show 2 * (Real.exp 1 * 4) ≤ (5 / 2 : ℝ) ^ 7 by linarith [Real.exp_one_lt_three]).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith) 7)
variable {S : Finset F.Cell}
-- Keep both terms in the curl estimate together until the final square root.
private theorem norm_sum_bound {a C cs b P Mm Nu Bq X : ℝ} (ha : 0 < a)
    (hB : cs + b ≤ C * (Real.sqrt P + Real.sqrt Bq)) (hBq : Bq ≤ 2 * Nu + Mm) (hX : X ≤ 2401 * (cs ^ 2 + P + Mm))
    (hcs0 : 0 ≤ cs) (hb0 : 0 ≤ b) (hP0 : 0 ≤ P) (hBq0 : 0 ≤ Bq) (hMm0 : 0 ≤ Mm) (hNu0 : 0 ≤ Nu) (hX0 : 0 ≤ X) :
    Real.sqrt X + b ≤ Real.sqrt (2 * (2401 * (4 * C ^ 2 + 1) * (1 + 1 / a))) * Real.sqrt (P + a * Mm + a * Nu) := by
  have ht : (cs + b) ^ 2 ≤ 2 * C ^ 2 * (P + Bq) := by
    have h := add_sq_le_two_mul (Real.sqrt P) (Real.sqrt Bq); rw [Real.sq_sqrt hP0, Real.sq_sqrt hBq0] at h
    refine (pow_le_pow_left₀ (add_nonneg hcs0 hb0) hB 2).trans ?_
    rw [mul_pow]; linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg C)]
  have hsum : X + b ^ 2 ≤ 2401 * ((cs + b) ^ 2 + P + Mm) := by linarith only [hX, sq_nonneg b, mul_nonneg hcs0 hb0]
  have henergy : P + Mm + Nu ≤ (1 + 1 / a) * (P + a * Mm + a * Nu) := by
    field_simp; linarith only [hP0, mul_nonneg (sq_nonneg a) (add_nonneg hMm0 hNu0)]
  have hbase : P + Bq ≤ 2 * (P + Mm + Nu) := by linarith only [hP0, hMm0, hBq]
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ((add_sq_le_two_mul _ _).trans ?_); rw [Real.sq_sqrt hX0]
  linarith only [hsum, hNu0, ht, mul_le_mul_of_nonneg_left hbase (sq_nonneg C),
    mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 4 * C ^ 2 + 1)]
theorem baseOnly_top_weighted_sq_le (h5 : 5 ≤ F.blockSide) (hodd : Odd F.blockSide) (R : F.FieldChain)
    (U : ChainChart F) (φ : F.Cell → ℝ) (θ del : ℝ) (p : F.Site 0) (hθ : |θ| ≤ 1 / 8)
    (hdel : |del| ≤ 1 / 8) (hφ : ∀ y y', |φ y - φ y'| ≤ |del| * cellSupDist y y') :
    ∑ b ∈ innerBonds S F.top, (classWeight F φ θ p F.top b.1 *
        ‖linearPart R (baseOnlyChart U.fine) F.top b.1 b.2‖) ^ 2 ≤
      2 * ∑ c ∈ bondsOver S S F.top, (classWeight F φ θ p F.top c.1 * ‖linearPart R U F.top c.1 c.2‖) ^ 2 +
      ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
        (classWeight F φ θ p (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2 := by
  let W := classWeight F φ θ p
  have hW := NearlyFlatDifferences.classWeight_pos hodd.pos φ θ p
  have h := sum_linearPart_coarseOnly_sq_le hodd S R U W hW (by
    intro j hj c g hg r hr; rw [BlockLines.lineBond_fst]
    exact (classWeight_succ_le hj hodd φ θ del p hθ hdel hφ c.1 _
      (BlockLines.add_smul_basisVector_mem_twoBlockHull hg c.2 (Finset.mem_range.1 hr).le)).trans
      (mul_le_mul_of_nonneg_right (exp_mul_rpow_le_half h5) (hW _ _).le))
  rw [SharedProofs.bondsOver_self hodd S F.top]; rw [one_div_mul_eq_div] at h
  refine le_trans ?_ (add_le_add le_rfl ((le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp h))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ => ?_
  rw [linearPart_split R U]; let x := linearPart R (baseOnlyChart U.fine) F.top b.1 b.2
  let y := linearPart R (coarseOnlyChart U) F.top b.1 b.2
  simpa only [add_neg_cancel_right, norm_neg] using weighted_norm_add_sq_le (W F.top b.1) (x + y) (-y)
end SliceNorm
open SliceNorm in
theorem sliceNormRadiusBound (hF : sliceFormCurlBoundStatement) : sliceNormRadiusBoundStatement := by
  obtain ⟨c, C, L1, hc, hC, hF⟩ := hF
  refine @fun a ha => ⟨c, Real.sqrt (2 * (2401 * (4 * C ^ 2 + 1) * (1 + 1 / a))), max L1 5, hc, by positivity, ?_⟩
  intro F m S hodd hLL hamb hm hreg s V hs hsc hcold φ θ del p hθ hdel hφ U hU
  have h5 : 5 ≤ F.blockSide := le_trans (le_max_right _ _) hLL
  have hB := hF F m S hodd (le_trans (le_max_left _ _) hLL) hamb hm hreg s V hs hsc hcold φ θ del p hθ hdel hφ U.fine hU
  have hBq := baseOnly_top_weighted_sq_le (S := S) h5 hodd (referenceFieldChain S V) U φ θ del p hθ hdel hφ
  have hX := sum_localNorm_sq_le (S := S) (referenceFieldChain S V) U (classWeight F φ θ p)
  refine norm_sum_bound ha hB hBq hX (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_ ?_
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
end YangMills.Construction.BlockAverages
