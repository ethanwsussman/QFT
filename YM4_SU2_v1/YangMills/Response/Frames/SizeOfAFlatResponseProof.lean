import YangMills.Response.Frames.DensitiesOfTheStep
import YangMills.Response.Frames.SumsAgainstFlatResponsesProof
import YangMills.Response.Frames.AdmissibilityFromChordBounds
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
namespace AxialResponseDecay
variable {F : BlockFrame}
open Classical in
theorem chainMisfit_sq_le {a : ℝ} (ha : 1 ≤ a) (hs : ∀ i, 0 < F.extent i) (B : FormChain F) {X : Set F.Cell}
    {y : F.Cell} (hy : y ∈ X) (i : Fin 4) : chainMisfit B F.depth y i ^ 2 ≤ chainEnergyOnCells a B X := by
  refine le_trans ?_ (rawChainEnergy_le a B X); unfold rawChainEnergyOnCells
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ha)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self F.depth)))
  have hym : y ∈ sitesOfCells (finiteCells F) F.top :=
    BlockAverages.mem_sitesOfCells_top.mpr (mem_finiteCells_of_pos_extent hs _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_filter.mpr ⟨hym, by rw [PotentialMeans.enclosingCell_self]; exact hy⟩))
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
open FlatResponseSums GaugeFixing ChartFloor AxialIntegration
open LumpContours (sitesBelow)
private theorem path_bound (Q : Finset (F.Site F.depth)) (W : LevelForm F F.depth)
    {D : ℝ} (hW : ∀ z ∈ Q, ∀ i, |W z i| ≤ D) (l : List PathStep) (x : F.Site F.depth) (hx : PathWithin Q x l) :
    |pathSum W x l| ≤ l.length * D := by
  induction l generalizing x with
  | nil => simp [pathSum]
  | cons st l ih =>
    rw [pathSum, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * D) D]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _ hx.2)); obtain ⟨i,b⟩ := st
    cases b
    · simpa using hW (x - unitStep F.depth i) (by simpa [stepDisplacement, sub_eq_add_neg] using hx.2.head_mem) i
    · exact hW x hx.1 i

private theorem local_bound (h : IsAdmissible F) (y : F.Cell) (i : Fin 4) {M : ℝ} (hM : 0 ≤ M) {W : LevelForm F F.depth}
    (hcurl : ∀ (p : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes → cellSupDist (enclosingCell p) y ≤ 2 →
      |plaquetteCurl W p e.1 e.2| ≤ M) :
    ∃ φ : F.Site F.depth → ℝ, ∀ z ∈ sitesBelow F.depth y ∪ sitesBelow F.depth (y + unitStep F.top i),
      ∀ j, |addGradient W φ z j| ≤ 8 * F.blockSide * M := by
  let A := F.blockSide + F.blockSide / 2; let x := cellCentre F.depth y
  have hL := h.blockSide_pos
  have hx : enclosingCell x = y := by
    simpa [x, ChartOverTop.blockPoint, GaugeFixing.siteOfCoords_zero] using
      (ChartOverTop.enclosingCell_blockPoint h.blockSide_odd y (GaugeFixing.zero_mem_centredCube h.blockSide_odd))
  refine ⟨fun z => smoothCutoff ((A : ℝ) + 1) x z * (- axialPrimitive x W z), fun z hz j => ?_⟩
  obtain ⟨o, ho, rfl⟩ : ∃ o ∈ offsetBox A, z = x + siteOfCoords F.depth o := by
    rw [sitesBelow_depth, sitesBelow_depth] at hz; rcases Finset.mem_union.mp hz with h₁|h₂
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h₁; refine ⟨o, (mem_offsetBox _ _).mpr fun k => ?_, rfl⟩
      have := mem_centredCube_iff_abs_le.mp ho k
      unfold halfSide at this; unfold A; omega
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h₂
      refine ⟨_, ?_, offsetSite_shift y o i⟩; rw [mem_offsetBox]
      intro k; rw [add_smul_single_apply]
      have := mem_centredCube.mp ho k; unfold halfSide at this; unfold A
      rw [abs_le]; split_ifs <;> omega
  change |localAxialGauge _ x W _ j| ≤ _
  rw [(localAxialGauge_of_mem_offsetBox h _ W x A le_rfl (by omega) o ho j).2]
  have hb := (mem_offsetBox _ _).mp ho
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb' (k : Fin 4) :
      |if j < k then segmentSum (fun v => plaquetteCurl W
        (x + siteOfCoords F.depth (leadingCoords o k.val + axisVec k v)) k j) (o k) else 0| ≤
        (2 * F.blockSide : ℝ) * M := by
    split_ifs with hjk
    · refine (abs_segmentSum_le _ _).trans ?_
      have c : ((o k).natAbs : ℝ) ≤ 2 * F.blockSide := by
        have := abs_le.mp (hb k)
        exact_mod_cast (show (o k).natAbs ≤ 2 * F.blockSide by omega)
      refine le_trans (b := ∑ _s ∈ Finset.range (o k).natAbs, M) (Finset.sum_le_sum fun s hs => ?_)
        (by simpa using mul_le_mul_of_nonneg_right c hM)
      have hs' := Finset.mem_range.mp hs
      have hd := siteSupDist_add_coords_le (r := A) x (stripSite o k s) (abs_stripSite_le o k s hs' A hb)
      have h₁ := FlatResponseSums.blockSide_mul_cellSupDist_le h (x + siteOfCoords F.depth (stripSite o k s)) x
      rw [hx] at h₁; unfold stripSite at hd h₁; rw [plaquetteCurl_swap, abs_neg]
      apply hcurl _ (j,k) (mem_orientedPlanes hjk); by_contra! he
      have := Nat.mul_le_mul_left F.blockSide (show 3 ≤ _ from he); omega
    · rw [abs_zero]; positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hb' k)
  simpa [show (4:ℝ) * (2 * F.blockSide * M) = 8 * F.blockSide * M by ring] using hsum

private theorem abs_response_le {c : F.Site F.top × Fin 4} {B : FormChain F} {W : LevelForm F F.depth}
    {M : ℝ} (hM : 0 ≤ M) (h : IsAdmissible F) (hr : IsAxialResponse c B W) {y : F.Cell}
    (hcurl : ∀ (p : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes → cellSupDist (enclosingCell p) y ≤ 2 →
      |plaquetteCurl W p e.1 e.2| ≤ M)
    (x : F.Site F.depth) (hx : enclosingCell x = y) (i : Fin 4) :
    |W x i| ≤ 112 * (F.blockSide : ℝ) ^ 2 * M + |topBondIndicator c y i + chainMisfit B F.depth y i| := by
  obtain ⟨φ,hφ⟩ := local_bound h y i hM hcurl
  let Q := sitesBelow F.depth y ∪ sitesBelow F.depth (y + unitStep F.top i)
  have hL := h.blockSide_odd
  have hQ (q : F.Cell) (hq : q = y ∨ q = y + unitStep F.top i)
      (o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) : cellCentre F.depth q + siteOfCoords F.depth o ∈ Q := by
    rcases hq with rfl|rfl
    · exact Finset.mem_union_left _ (cellCentre_add_mem_sitesBelow hL _ _ ho)
    · exact Finset.mem_union_right _ (cellCentre_add_mem_sitesBelow hL _ _ ho)
  have htree (z : F.Site F.depth) (hz : enclosingCell z = y ∨ enclosingCell z = y + unitStep F.top i) :
      |φ z - φ (cellCentre F.depth (enclosingCell z))| ≤ 32 * (F.blockSide:ℝ)^2*M := by
    obtain ⟨o,ho,e⟩ := exists_offset_mem_centredCube hL z
    let q := enclosingCell z
    have hstep (v : Fin 4 → ℤ) (k : Fin 4) (hv : v ∈ centredCube F.blockSide)
        (hv' : v + Pi.single k 1 ∈ centredCube F.blockSide) (hvl : ∀ j, k < j → v j = 0) :
        |φ (cellCentre F.depth q + siteOfCoords F.depth (v + Pi.single k 1)) -
          φ (cellCentre F.depth q + siteOfCoords F.depth v)| ≤ 8 * F.blockSide * M := by
      have hw := hr.vanishes_on_tree _ (RunningCouplingSlope.isAxialTreeBond_cellCentre_add hL q v k hv hv' hvl)
      have hb := hφ _ (hQ q hz _ hv) k
      rw [← GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep]; rwa [addGradient, hw, zero_add] at hb
    have hb := RunningCouplingSlope.abs_sub_le_of_tree_moves F.blockSide
      (fun v => φ (cellCentre F.depth q + siteOfCoords F.depth v)) (by positivity) hstep o ho
    simp only [q, ← e, GaugeFixing.siteOfCoords_zero, add_zero] at hb; exact hb.trans (le_of_eq (by ring))
  obtain ⟨o,ho,eo⟩ := exists_offset_mem_centredCube hL x; rw [hx] at eo
  have px := hφ x (by rw [eo]; exact hQ y (.inl rfl) o ho) i
  unfold addGradient at px
  have hx' := htree x (.inl hx); rw [hx] at hx'
  have hnext : enclosingCell (x + unitStep F.depth i) = y ∨
      enclosingCell (x + unitStep F.depth i) = y + unitStep F.top i := by
    rw [eo]; by_cases hi : o i = halfSide F.blockSide
    · exact Or.inr (isCrossingBond_offsetSite (Or.inr h.extent_ge) hL y ho hi).2
    · left; change enclosingCell (ChartOverTop.blockPoint y o + unitStep F.depth i) = y
      rw [offsetSite_add_unitStep]
      exact ChartOverTop.enclosingCell_blockPoint hL y (add_basisOffset_mem ho (lt_of_le_of_ne (mem_centredCube.mp ho i).2 hi))
  have hc : |(φ (cellCentre F.depth y) - φ (cellCentre F.depth (y + unitStep F.top i))) -
      (topBondIndicator c y i + chainMisfit B F.depth y i)| ≤ 40 * (F.blockSide:ℝ)^2*M := by
    rw [← hr.contour_mean y i, abs_sub_comm, ← Real.norm_eq_abs]
    refine BlockAverages.NearBlockMean.norm_mean_sub_const_le hL
      (fun o π => pathSum W (BlockAverages.refineSite (j := F.depth) y) (bondContour F.blockSide o π i)) _ (@fun v hv π => ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hh : PathWithin Q (BlockAverages.refineSite (j := F.depth) y) (bondContour F.blockSide v π i) := by
      simpa only [GaugeFixing.refineSite_eq_cellCentre] using! GaugeFixing.pathWithin_bondContour hL y v hv π i
    have p := path_bound Q _ hφ _ _ hh
    rw [pathSum_addGradient, walkTarget_bondContour (Nat.lt_succ_self _), GaugeFixing.refineSite_eq_cellCentre y,
      GaugeFixing.refineSite_eq_cellCentre (y + unitStep F.top i)] at p
    rw [GaugeFixing.refineSite_eq_cellCentre y]
    have hlen : ((bondContour F.blockSide v π i).length:ℝ) ≤ 5 * F.blockSide := by
      exact_mod_cast LatticePaths.length_bondContour_le π i hL.pos hv
    have b := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 8 * (F.blockSide : ℝ) * M)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp p, b]
  have hz := htree (x + unitStep F.depth i) hnext
  have h₁ : (1:ℝ) ≤ F.blockSide := by exact_mod_cast hL.pos
  have h₂ := mul_le_mul_of_nonneg_right (show (F.blockSide:ℝ) ≤ (F.blockSide:ℝ)^2 by nlinarith) hM
  have h₃ : 0 ≤ (F.blockSide:ℝ)^2*M := by positivity
  let R := topBondIndicator c y i + chainMisfit B F.depth y i
  rcases hnext with hnext|hnext <;> rw [hnext] at hz <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [abs_le.mp px, abs_le.mp hx', abs_le.mp hz, abs_le.mp hc, le_abs_self R, neg_le_abs R, h₂, h₃]

end AxialResponseDecay
namespace FlatResponseSums
theorem flatResponseSumBounds_holds (hE : flatChainEnergyNearCell) (h6 : CurlSizeBound) :
    FlatResponseSumBounds := fun a ha => by
  obtain ⟨dE, CE, dE0, dE1, CE0, LE, hE⟩ := hE a ha
  obtain ⟨C6, C60, L6, h6⟩ := h6 a ha
  let C := max 1 CE
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := one_pos.trans_le hC
  let D := max 432 (max C6 (Real.sqrt (16 * shiftConstant a * (4 * 432))))
  let CS := 112 * (C6 * C) + 1 + C
  let threshold := max 2 (max (1000000 / dE) (max (48000 * CS * cellDecaySum (dE / 2))
    (32000000000000 * (D ^ 3 * C ^ 6))))
  let L₁ := max (max LE (max 8 L6)) (⌈threshold⌉₊ ^ 640)
  have side {l : ℕ} (hl : L₁ ≤ l) : LE ≤ l ∧ 8 ≤ l ∧ L6 ≤ l := by simpa only [max_le_iff] using (max_le_iff.mp hl).1
  have energy (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F) (hL : Odd F.blockSide)
    (hL₁ : L₁ ≤ F.blockSide) (hc : IsLargeCubicTorus F) (hf : IsFlatChain a c B) (y : F.Cell) :
    chainEnergyOnCells a B (cellBall y 24) ≤ C * Real.exp (-(2 * dE * cellSupDist y c.1)) := (hE F c B hL
    (side hL₁).1 hc hf y 24 le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨dE, 112 * (C6 * C) + 1 + C, C, D, L₁,
    ⟨dE0, dE1, by linarith [mul_pos C60 hC0], hC, ?_, energy, ?_, ha, (side le_rfl).2.1,
      le_max_left _ _, le_max_of_le_right (le_max_right _ _), ?_⟩⟩
  · intro F c B W hL hL₁ hc hf ht x i; have hg := isAdmissible_of hL hc
    let y := enclosingCell x; let u := Real.exp (-(dE * cellSupDist y c.1))
    have hu : 0 < u := Real.exp_pos _; have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hL.pos
    have hs : Real.sqrt (chainEnergyOnCells a B (cellBall y 24)) ≤ C * u :=
      sqrt_chainEnergyOnCells_le (by linarith : 0 < a) hC B y (cellSupDist y c.1) (energy F c B hL hL₁ hc hf y)
    have hcurl (p : F.Site F.depth) (e : Fin 4 × Fin 4) (he : e ∈ orientedPlanes)
        (hp : cellSupDist (enclosingCell p) y ≤ 2) : |plaquetteCurl W p e.1 e.2| ≤ C6 * (C * u) := by
      rw [ht.curl_eq p e he]; refine (h6 F c B hL (side hL₁).2.2 hc hf y p e he hp).trans ?_
      exact mul_le_mul (mul_le_of_le_one_right C60.le
        (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))) hs (Real.sqrt_nonneg _) C60.le
    have hmis : |chainMisfit B F.depth y i| ≤ C * u := by
      have hy : y ∈ cellBall y 24 := by
        change cellSupDist y y ≤ 24; rw [BlockLines.cellSupDist_self]; omega
      exact (Real.abs_le_sqrt (AxialResponseDecay.chainMisfit_sq_le ha
        (fun j => by have := hg.extent_ge j; omega) B hy i)).trans hs
    have hind : |topBondIndicator c y i| ≤ u := by
      unfold topBondIndicator; split_ifs with he
      · have ey : y = c.1 := by rw [← he]
        simp [u, ← ey, BlockLines.cellSupDist_self]
      · simpa using hu.le
    have main := AxialResponseDecay.abs_response_le (show 0 ≤ C6 * (C * u) by positivity) hg ht hcurl x rfl i
    have hpow := pow_le_pow_right₀ hL1 (show 2 ≤ 3 by norm_num); have hone := one_le_pow₀ hL1 (n := 3)
    change |W x i| ≤ (112 * (C6 * C) + 1 + C) * (F.blockSide : ℝ) ^ 3 * u; refine main.trans ?_
    linarith only [abs_add_le (topBondIndicator c y i) (chainMisfit B F.depth y i), hind, hmis,
      mul_le_mul_of_nonneg_right hpow (show 0 ≤ C6 * C * u by positivity),
      mul_le_mul_of_nonneg_right hone (show 0 ≤ u + C * u by positivity)]
  · intro F c B hL hL₁ hc hf Y p e he hp
    refine (h6 F c B hL (side hL₁).2.2 hc hf Y p e he hp).trans ?_; gcongr
    exact le_max_of_le_right (le_max_left _ _)
  · intro L hL
    simpa only [threshold, CS, max_le_iff] using le_weightScale_of_le (ν₀ := threshold) (L := L)
      ((le_max_right _ _).trans hL)

theorem twoGaugedResponseSumBound_of_flatConstants (h : FlatResponseSumBounds) :
    WeightedResponses.TwoGaugedResponseSumBound := fun a ha => by
  obtain ⟨del, CS, CE, D, L₁, hN⟩ := h a ha
  have hD := hN.one_le_curlConst
  have hCE := hN.one_le_energyConst
  refine ⟨del, 400000000 * D ^ 2 * CE ^ 6 + 1, hN.rate_pos, by positivity, L₁, ?_⟩
  intro F δ Y c B W hodd hL hcub hδ hδd hf ht; rw [blockSide_rpow_fifty F.blockSide]
  have h := multilinear_sum_le hN F δ Y 2 c B W (by norm_num) (by norm_num) hodd hL hcub hδ hδd hf ht
  rw [if_pos rfl] at h; refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h
  rw [← sum_piFinset_two (fineBonds F) (fun b₁ b₂ => (torusDecayFactor F.blockSide δ (bondSpan y ![b₁, b₂]))⁻¹ *
    |localAxialGauge (Real.sqrt F.blockSide) y (W 0) b₁.1 b₁.2| *
    |localAxialGauge (Real.sqrt F.blockSide) y (W 1) b₂.1 b₂.2|)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show (![β 0, β 1] : Fin 2 → F.Site F.depth × Fin 4) = β
    from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), Fin.prod_univ_two, mul_assoc]
end FlatResponseSums
end YangMills.Construction.ColdStepAtMirrorFrames
