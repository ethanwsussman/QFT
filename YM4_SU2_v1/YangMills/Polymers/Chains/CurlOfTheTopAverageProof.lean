import YangMills.Polymers.Defects.NormsNearACell
import YangMills.Polymers.Chains.CurlOfACarriedFormProof
import YangMills.Polymers.Chains.FloorOfTheChartFormProof
open scoped Quaternion Topology Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
open GaugeFixing LatticePaths ChartCoordinates GaugedCriticality in
theorem smallChartIsRegular (hB : referenceBoundsStatement)
    (hG : levelGapNearCellStatement) : smallChartIsRegularStatement := by
  obtain ⟨⟨CB, cB, LB, hCB, hcB, hB⟩, ⟨Cg, hCg, Lg, hG⟩⟩ := hB, hG
  refine ⟨max LB Lg, fun L hodd hL δ hδ hδ8 => ?_⟩
  obtain ⟨lB, lg⟩ := max_le_iff.mp hL; obtain ⟨cg, hcg, hG⟩ := hG L hodd lg
  have hL0 := hodd.pos
  let D := min cg (1 / (40 * L * Cg)); have hD : 0 < D := lt_min hcg (by positivity)
  refine ⟨min (min cB 1) (min (1 / (4 * CB)) (D / 2)), by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold U hU
  subst L; simp only [le_min_iff] at hsc hU; obtain ⟨⟨hsB, hs1⟩, hsC, hsD⟩ := hsc
  have hsD' : s ≤ D := by linarith
  have hE : 5 * F.blockSide * (Cg * D) ≤ 1 / 8 := by
    have : D * (40 * F.blockSide * Cg) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _); linarith
  have hCs : CB * s ^ 2 ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity)).mp hsC
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.le hs1 (by decide : 2 ≠ 0)) hCB.le]
  obtain ⟨-, -, -, -, -, hmean⟩ := hB F m S hodd lB hamb hm hreg s V hs hsB hcold
  let R := referenceFieldChain S V
  have hlocal (z) (hz : z ∈ S) : localNorm S R U (oneSiteWeights F) z ≤ D :=
    (CoordinateSeminorms.localNorm_le_twice_supWeightedNorm S R U hδ.le hδ8 z).trans (by linarith [hU.2.2])
  have hε : 0 ≤ Cg * D := by positivity
  have hnear := SmallChartBounds.chartGap_le_of_local (S := S) (R := R) (U := U) hodd hε fun z hz j hj =>
    (hG F m S rfl hamb hm hreg s V hs (hsD'.trans (min_le_left _ _)) hcold U _ D hz hD.le
    (min_le_left _ _) (hlocal _ hz) j hj).2
  have hleg (j) (hj : j < F.top) (y) (hy : y ∈ sitesOfCells S (j + 1)) :
      0 < (relativePathAverage (chartField R U j) (R j) y).re := by
    have h := norm_relativePathAverage_sub_one_le (R := R j) (S := S) (X := chartField R U j) hodd hj hε (hnear j hj) hy
    exact lt_of_lt_of_le (by norm_num) (re_ge_of_norm_sub_one_le (h.trans hE))
  refine ⟨fun j hj => ⟨?_, @fun b hb => ?_⟩, hleg⟩
  · exact fun y hy h => (hleg j hj y hy).ne' (by rw [h]; rfl)
  · have hm := (norm_contourAverage_sub_le (R := R j) (S := S) (X := chartField R U j)
      hodd hj hε (hnear j hj) hb).trans hE
    refine mul_ne_zero (mul_ne_zero (coe_unitQuaternion_ne_zero _) fun h => ?_) (coe_unitQuaternion_ne_zero _)
    rw [h, zero_sub, norm_neg] at hm; unfold R at hm
    have h4 := pow_le_one₀ (show 0 ≤ levelScale F (j + 1) by unfold levelScale; positivity)
      (ReferenceBounds.levelScale_le_one hodd _) (n := 4)
    linarith only [hm, (hmean j hj b hb).2, (mul_le_of_le_one_right (by positivity : 0 ≤ CB * s ^ 2) h4), hCs]

def topLevelAverage (R : F.FieldChain) (A : ChainChart F) : F.Site F.top → Fin 4 → imaginaryQuaternions :=
  fun y i => ⟨pureComponent (linearPart R A F.top y i), by show (pureComponent _).re = 0; simp [pureComponent]⟩
def topAverageCurlBoundStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
    OnColdTopFields L c fun F m S s V => ∀ A : ChainChart F, ∑ p ∈ innerPlaquettes S F.top, ‖variationCurl V
    (topLevelAverage (referenceFieldChain S V) A) p‖ ^ 2 ≤ C * (∑ q ∈ plaquettesOver S S 0, ‖linearizedCurl
    (referenceFieldChain S V 0) A.fine q‖ ^ 2 + ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
    ‖A.coarse j c.1 c.2‖ ^ 2) + C * s ^ 2 * weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.TopAverageCurl
open BlockAverages BlockLines BlockWeights PlaquetteExpansion LatticePaths LatticeFractionalIntegration GaugeMap
  PatchPoints BlockAverages.ChartCoordinates
def gaugedField (γ : F.Site 0 → UnitQuaternion) {j : ℕ} (X : F.GaugeField j) : F.GaugeField j :=
  gaugeTransform (fun x => γ (baseSite x)) X
theorem norm_gaugedField_top_sub_one_le (hodd : Odd F.blockSide) (R : F.FieldChain) (γ : F.Site 0 → UnitQuaternion)
    {D : Finset F.Cell} {E : ℝ} (hE : 0 ≤ E)
    (hR : ∀ x i, x ∈ sitesOfCells D F.depth → x + unitStep F.depth i ∈ sitesOfCells D F.depth →
      ‖((gaugedField γ (R F.depth) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ E * levelScale F F.depth)
    {c : F.Site F.top × Fin 4} (hc : c ∈ innerBonds D F.top) (U : UnitQuaternion)
    (h1 : ‖((R F.top c.1 c.2 * U⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ E)
    (h2 : ‖((pathHolonomy (R F.depth) (refineSite c.1) (bondContour F.blockSide 0 1 c.2) * U⁻¹ : UnitQuaternion) :
      ℍ[ℝ]) - 1‖ ≤ E) :
    ‖((gaugedField γ (R F.top) c.1 c.2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 3 * E := by
  have hLpos := hodd.pos
  have h0 : (0 : Lattice4) ∈ centredCube F.blockSide :=
    YangMills.Construction.BlockAverages.centredCube_origin (by omega)
  set l := bondContour F.blockSide 0 1 c.2 with hl
  set H := pathHolonomy (R F.depth) (refineSite c.1) l with hH
  have hscale : levelScale F F.depth = 1 / (F.blockSide : ℝ) := by simp [levelScale]
  have hend : refineSite c.1 + siteOfCoords F.depth (endpoint 0 l) = refineSite (c.1 + unitStep F.top c.2) := by
    rw [hl, (bondContour_spec 1 c.2 hLpos h0).2]
    exact (refineSite_add_unitStep (j := F.depth) (Nat.lt_succ_self _) c.1 c.2).symm
  have hfr := GaugeMotions.pathHolonomy_gaugeTransform_of_base (fun x => γ (baseSite x)) (R F.depth) (refineSite c.1) l
  rw [hend, baseSite_refineSite F.depth le_rfl, baseSite_refineSite F.depth le_rfl] at hfr
  set a' := γ (baseSite c.1) with ha'; set b' := γ (baseSite (c.1 + unitStep F.top c.2)) with hb'
  have hnear := CarriedCurl.norm_pathHolonomy_sub_one_le (Dset := (sitesOfCells D F.depth : Set (F.Site F.depth)))
    (Y := gaugedField γ (R F.depth)) (ε := E * levelScale F F.depth) hR (refineSite c.1) l 0
    (allAlong_bondContour hodd le_rfl hc h0 1)
  rw [add_siteOfCoords_zero] at hnear
  have hfrH : ‖((a' * H * b'⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ E := by
    have e : pathHolonomy (gaugedField γ (R F.depth)) (refineSite c.1) l = a' * H * b'⁻¹ := hfr
    refine e ▸ hnear.trans (le_of_eq ?_)
    simp only [hl, bondContour, GaugeFixing.axisPath_zero, List.nil_append, reversePath,
      List.reverse_nil, List.map_nil, List.append_nil, List.length_replicate, hscale]
    field_simp
  have hVH : ‖((R F.top c.1 c.2 * H⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 2 * E := by
    have e : R F.top c.1 c.2 * H⁻¹ = (R F.top c.1 c.2 * U⁻¹) * (H * U⁻¹)⁻¹ := by group
    refine e.symm ▸ (norm_coe_mul_sub_one_le _ _).trans ?_
    rw [norm_coe_inv_sub_one]; linarith
  have e : gaugedField γ (R F.top) c.1 c.2 = (a' * (R F.top c.1 c.2 * H⁻¹) * a'⁻¹) * (a' * H * b'⁻¹) := by
    show a' * R F.top c.1 c.2 * b'⁻¹ = _; group
  refine e.symm ▸ (norm_coe_mul_sub_one_le _ _).trans ?_; rw [norm_coe_conj_sub_one]; linarith
theorem variationCurl_eq_covariantCurlAt {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (q : F.Site j × Fin 4 × Fin 4) : variationCurl X v q = covariantCurlAt X (fun x i => (v x i : ℍ[ℝ])) q := by
  obtain ⟨x, μ, ν⟩ := q; exact ChartFloor.variationCurl_eq X v x μ ν
theorem norm_covariantCurlAt_le {j : ℕ} (X : F.GaugeField j) (g : F.Site j → Fin 4 → ℍ[ℝ])
    (q : F.Site j × Fin 4 × Fin 4) : ‖covariantCurlAt X g q‖ ≤ ‖g q.1 q.2.1‖ + ‖g (q.1 + unitStep j q.2.1) q.2.2‖ +
      ‖g (q.1 + unitStep j q.2.2) q.2.1‖ + ‖g q.1 q.2.2‖ := by
  exact norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le le_rfl (BlockLines.norm_adjointAction _ _).le)
    (BlockLines.norm_adjointAction _ _).le) (BlockLines.norm_adjointAction _ _).le
theorem le_four_squares {r a b c d : ℝ} (h : r ≤ (a + b + c + d) ^ 2) : r ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]
theorem sum_covariantCurlAt_sq_le {j : ℕ} (S : Finset F.Cell) (X : F.GaugeField j) (g : F.Site j → Fin 4 → ℍ[ℝ]) :
    ∑ q ∈ innerPlaquettes S j, ‖covariantCurlAt X g q‖ ^ 2 ≤ 24 * ∑ b ∈ innerBonds S j, ‖g b.1 b.2‖ ^ 2 := by
  let G (b : F.Site j × Fin 4) := ‖g b.1 b.2‖ ^ 2
  have he := sum_plaquette_edges_le_six S G (fun b => sq_nonneg _)
  have h := Finset.sum_le_sum (s := innerPlaquettes S j) fun q _ =>
    le_four_squares (pow_le_pow_left₀ (norm_nonneg _) (norm_covariantCurlAt_le X g q) 2)
  rw [← Finset.mul_sum] at h; exact h.trans (by dsimp [G] at he; linarith)
theorem mem_innerPlaquettes_cellBall_top {S : Finset F.Cell} {q : F.Site F.top × Fin 4 × Fin 4}
    (hq : q ∈ innerPlaquettes S F.top) : q ∈ innerPlaquettes (cellBall S q.1 1) F.top := by
  obtain ⟨h1, hlt, hc⟩ := Finset.mem_filter.1 hq
  have hmem (y) (hy : y ∈ plaquetteCorners q) : y ∈ sitesOfCells (cellBall S q.1 1) F.top := by
    refine mem_sitesOfCells_top.2 (Finset.mem_filter.2 ⟨(mem_sitesOfCells_top.1 (hc hy) : y ∈ S), ?_⟩)
    obtain ⟨a, rfl, hbit⟩ := corner_offset hlt.ne hy; rw [BlockLines.cellSupDist_comm]
    exact BlockWeights.cellSupDist_add_siteOfCoords_le q.1 a fun i => by
      rcases hbit i with h | h <;> simp [h]
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmem _ (by simp [plaquetteCorners]),
    (Finset.mem_product.1 h1).2⟩, hlt, fun y hy => hmem y hy⟩
def localCurlSq (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F) (z : F.Cell) : ℝ :=
  ∑ q ∈ innerPlaquettes (cellBall S z 1) 0, ‖linearizedCurl (R 0) A.fine q‖ ^ 2
theorem localCurlSq_nonneg (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F) (z : F.Cell) :
    0 ≤ localCurlSq S R A z :=
  Finset.sum_nonneg fun _ _ => by positivity
theorem sum_localCurlSq_le (hodd : Odd F.blockSide) (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F) :
    ∑ z ∈ S, localCurlSq S R A z ≤ 81 * ∑ q ∈ plaquettesOver S S 0, ‖linearizedCurl (R 0) A.fine q‖ ^ 2 := by
  have localMem (z : F.Cell) {q : F.Site 0 × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes (cellBall S z 1) 0) :
    enclosingCell q.1 ∈ cellBall S z 1 := enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
  have h := LumpContours.BlockLevels.sum_sum_le_mul_sum_of_card_le S (fun z => innerPlaquettes (cellBall S z 1) 0)
    (plaquettesOver S S 0) (fun q => ‖linearizedCurl (R 0) A.fine q‖ ^ 2) (fun _ => sq_nonneg _) 81
    (fun z _ ⦃q⦄ hq => Finset.mem_filter.2 ⟨innerPlaquettes_mono (cellBall_subset S z 1) hq,
    cellBall_subset S z 1 (localMem z hq)⟩) (fun q _ => card_le_of_cellSupDist_le
    (enclosingCell q.1) 1 _ fun z hz => (Finset.mem_filter.1 (localMem z (Finset.mem_filter.1 hz).2)).2)
  simpa only [localCurlSq, Nat.cast_ofNat] using h
theorem coe_topLevelAverage (R : F.FieldChain) (A : ChainChart F) (y : F.Site F.top) (i : Fin 4) :
    ((topLevelAverage R A y i : imaginaryQuaternions) : ℍ[ℝ]) = linearPart R A F.top y i :=
  LinearLevels.pureComponent_linearPart R A F.top y i
private theorem transported_curl_sq_le (hLo : Odd F.blockSide) (hL : 2 ≤ F.blockSide)
    {S : Finset F.Cell} {V : F.GaugeField F.top} {B : ℝ} (hDs : 0 < B)
    (hamb : IsAdmissibleAmbient F) (c1 : ReferencePatchBound S V B)
    (c4 : ∀ e ∈ innerBonds S F.top, unitDeviation (referenceDefect (referenceFieldChain S V) F.depth e) ≤ B)
    (c5 : ∀ j, j < F.top → ∀ e ∈ innerBonds S (j + 1), ∀ h ∈ centredCube F.blockSide, ∀ π : Equiv.Perm (Fin 4),
      unitDeviation (pathHolonomy (referenceFieldChain S V j) (refineSite e.1) (bondContour F.blockSide h π e.2) *
        (polarUnit (contourAverage (referenceFieldChain S V j) e))⁻¹) ≤ B * levelScale F (j + 1) ^ 2)
    (A : ChainChart F) {q : F.Site F.top × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes S F.top) :
    let R := referenceFieldChain S V
    let u := fun x i => (A.fine x i : ℍ[ℝ])
    ‖covariantCurlAt (R F.top) (transportedForm R u F.top) q‖ ^ 2 ≤
      2 * localCurlSq S R A q.1 + 2 * (202 * B) ^ 2 * localNorm S R A (oneSiteWeights F) q.1 ^ 2 := by
  intro R u; have hframe := ReferenceBounds.on_cellBall hamb hLo c1
  have hzS : q.1 ∈ S := mem_sitesOfCells_top.1 ((Finset.mem_filter.1 hq).2.2 (by simp [plaquetteCorners]))
  set z := q.1 with hzdef; set D := cellBall S z 1 with hD
  have hDS : D ⊆ S := Finset.filter_subset _ _
  have hqD : q ∈ innerPlaquettes D F.top := mem_innerPlaquettes_cellBall_top hq
  have hd := BlockLines.cellBall_mono S z (show 1 ≤ 10 by decide)
  set γ : F.Site 0 → UnitQuaternion := fun x => (frameChange S V z x)⁻¹ with hγ
  have hR0 (j) (hj : j < F.top) (x) (i) (h1 : x ∈ sitesOfCells D j) (h2 : x + unitStep j i ∈ sitesOfCells D j) :
      ‖((gaugedField γ (R j) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ B * levelScale F j := by
    exact hframe j hj z hzS (x, i) (innerBonds_mono hd j (ChartCoordinates.mem_innerBonds h1 h2))
  have htop : levelScale F (F.depth + 1) = 1 := ReferenceBounds.levelScale_top_eq_one
  have hT (x) (i) (h1 : x ∈ sitesOfCells D F.top) (h2 : x + unitStep F.top i ∈ sitesOfCells D F.top) :
      ‖((gaugedField γ (R F.top) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 3 * B := by
    have hb : ((x, i) : F.Site F.top × Fin 4) ∈ innerBonds D F.top := ChartCoordinates.mem_innerBonds h1 h2
    have hbS := innerBonds_mono hDS F.top hb
    have a1 := c4 (x, i) hbS; simp only [unitDeviation, referenceDefect] at a1
    have a2 := c5 F.depth (Nat.lt_succ_self _) (x, i) hbS 0 (GaugeFixing.zero_mem_centredCube hLo) 1
    rw [htop, one_pow, mul_one] at a2; simp only [unitDeviation] at a2
    exact norm_gaugedField_top_sub_one_le hLo R γ (D := D) hDs.le
      (hR0 F.depth (Nat.lt_succ_self _)) (c := (x, i)) hb (polarUnit (contourAverage (R F.depth) (x, i))) a1 a2
  have hcard : ((innerBonds D 0).card : ℝ) ≤ 324 * ((F.blockSide : ℝ) ^ F.top) ^ 4 := by
    simpa only [show 4 * (81 : ℕ) = 324 by decide, Nat.cast_ofNat, Nat.sub_zero] using
      BlockLines.card_innerBonds_real_le hLo (BlockLines.card_cellBall_one_le S z) 0
  set T := localCurlSq S R A z with hTdef; have hT0 : 0 ≤ T := localCurlSq_nonneg S R A z
  set X := ∑ b ∈ innerBonds D 0, ‖u b.1 b.2‖ ^ 4 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have main := CarriedCurl.norm_covariantCurlAt_level_le hLo hL R γ hDs.le hR0 hcard u
    (Real.sqrt_nonneg T) (Real.sqrt_nonneg (Real.sqrt X)) (by rw [Real.sq_sqrt hT0]; exact le_rfl)
    (by rw [LocalQuarticNorms.sqrt_sqrt_pow_four hX0]) le_rfl hT hqD
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) main 2).trans (add_sq_le_two_mul _ _)
  rw [mul_pow (202 * B), Real.sq_sqrt hT0, Real.sq_sqrt (Real.sqrt_nonneg X)] at hsq; refine hsq.trans ?_
  have hN : Real.sqrt X ≤ localNorm S R A (oneSiteWeights F) z ^ 2 := by
    rw [localNorm, Real.sq_sqrt (CoordinateSeminorms.localNormSq_nonneg _ _ _ _ _)]
    refine le_trans ?_ (ChartNorms.sqrt_sum_pow_four_le_localNormSq S _ R A _)
    simp only [oneSiteWeights, one_mul]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
    exact fun _ hb => BlockLines.mem_bondsOver_of_mem_innerBonds_cellBall hLo S z 0 hb
  linarith only [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * (202 * B) ^ 2)]
theorem topAverageCurlBoundStatement_holds (hB : BlockAverages.referenceBoundsStatement) :
    BlockAverages.topAverageCurlBoundStatement := by
  obtain ⟨Db, cb, L1, hDb, hcb, hBd⟩ := hB
  refine ⟨5184 + 64 * 202 ^ 2 * Db ^ 2, by positivity, max L1 5, fun L hLo hLm => ⟨cb, hcb, ?_⟩⟩
  intro F m S hFL hamb hm hreg s V hs0 hsc hcold A; subst hFL
  obtain ⟨hL1, hL5⟩ := max_le_iff.mp hLm
  obtain ⟨c1, -, -, c4, c5, -⟩ := hBd F m S hLo hL1 hamb hm hreg s V hs0 hsc hcold
  set R := referenceFieldChain S V
  set u : F.Site 0 → Fin 4 → ℍ[ℝ] := fun x i => (A.fine x i : ℍ[ℝ]) with hu
  set G := transportedForm R u F.top with hG
  set M := linearPart R (coarseOnlyChart A) F.top with hM
  have hfield (p) : variationCurl V (topLevelAverage R A) p = covariantCurlAt V G p + covariantCurlAt V M p := by
    rw [variationCurl_eq_covariantCurlAt]
    have e : (fun x i => ((topLevelAverage R A x i : imaginaryQuaternions) : ℍ[ℝ])) = fun x i => G x i + M x i := by
      funext x i
      rw [coe_topLevelAverage, linearPart_split, baseOnlyChart, hG, hu, hM, transportedForm_eq_linearPart_of_fine]
    rw [e]; simp only [covariantCurlAt, BlockAverages.adjointAction_add]; abel
  set P := innerPlaquettes S F.top with hP
  have h1 : ∑ p ∈ P, ‖variationCurl V (topLevelAverage R A) p‖ ^ 2 ≤
      2 * ∑ p ∈ P, ‖covariantCurlAt V G p‖ ^ 2 + 2 * ∑ p ∈ P, ‖covariantCurlAt V M p‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p _ => ?_
    rw [hfield]; exact norm_add_sq_le _ _
  set K := 2 * (202 * (Db * s)) ^ 2 with hK
  set g : F.Cell → ℝ := fun z => 2 * localCurlSq S R A z + K * localNorm S R A (oneSiteWeights F) z ^ 2 with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    have := localCurlSq_nonneg S R A z
    simp only [hg]; positivity
  have h2 : ∑ p ∈ P, ‖covariantCurlAt V G p‖ ^ 2 ≤ ∑ p ∈ P, g p.1 := Finset.sum_le_sum fun q hq => by
    rw [← show R F.top = V by simp [R, referenceFieldChain]]
    exact transported_curl_sq_le hLo (by omega) (mul_pos hDb hs0) hamb c1 c4 c5 A hq
  have h3 : ∑ p ∈ P, g p.1 ≤ (Fintype.card (Fin 4 × Fin 4)) * ∑ z ∈ S, g z :=
    PlaquetteIncidence.sum_comp_le_card_mul_sum P S (fun p : F.Site F.top × Fin 4 × Fin 4 => p.1) g hg0
      (fun p hp => mem_sitesOfCells_top.1 ((Finset.mem_filter.1 hp).2.2 (by simp [plaquetteCorners])))
      (fun p => p.2) (fun p _ q _ e e' => Prod.ext e e')
  have h3' : ∑ p ∈ P, g p.1 ≤ 16 * ∑ z ∈ S, g z := h3.trans (le_of_eq (by simp))
  set NO := _root_.YangMills.Construction.BlockAverages.weightedNorm S R A (oneSiteWeights F) ^ 2 with hNOdef
  have hNO : NO = ∑ z ∈ S, localNorm S R A (oneSiteWeights F) z ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  have h4 : ∑ z ∈ S, g z = 2 * ∑ z ∈ S, localCurlSq S R A z + K * NO := by
    rw [hNO, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h5 := sum_localCurlSq_le hLo S R A; have h6 := sum_covariantCurlAt_sq_le S V M
  set Tsum := ∑ q ∈ plaquettesOver S S 0, ‖linearizedCurl (R 0) A.fine q‖ ^ 2 with hTs
  set Msum := ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1), ‖A.coarse j c.1 c.2‖ ^ 2 with hMs
  have h7 : ∑ b ∈ innerBonds S F.top, ‖M b.1 b.2‖ ^ 2 ≤ 1 / 2 * Msum := by
    have hL' : (5 : ℝ) ≤ F.blockSide := by exact_mod_cast hL5
    simpa only [oneSiteWeights, one_mul] using! sum_linearPart_coarseOnly_sq_le hLo S R A
      (oneSiteWeights F) (fun _ _ => one_pos) (fun _ _ _ _ _ _ _ => by simp [oneSiteWeights]; linarith)
  have hT0 : 0 ≤ Tsum := Finset.sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ Msum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set W := 64 * 202 ^ 2 * Db ^ 2 with hW; have hW0 : 0 ≤ W := by positivity
  have hKW : 32 * K = W * s ^ 2 := by rw [hK, hW]; ring
  have hfin : ∑ p ∈ P, ‖variationCurl V (topLevelAverage R A) p‖ ^ 2 ≤ 5184 * Tsum + 32 * K * NO + 24 * Msum := by
    linarith only [h1, h2, h3', h4, h5, h6, h7]
  refine hfin.trans ?_; rw [hKW]
  linarith only [mul_nonneg hW0 hT0, mul_nonneg hW0 hM0, hT0, hM0, (show 0 ≤ s ^ 2 * NO by positivity)]
end YangMills.Construction.TopAverageCurl

namespace YangMills.Construction.ChartSecondVariation
open BlockAverages BlockAverages.ColdInduction
theorem supportedVariation_smul {j : ℕ} (B : Finset (F.Site j × Fin 4)) (τ : ℝ) (ζ : B → imaginaryQuaternions) :
    supportedVariation B (τ • ζ) = fun y i => τ • supportedVariation B ζ y i := by
  funext y i
  by_cases h : (y, i) ∈ B <;> simp [supportedVariation, h]

/-- A single change of coordinates for both the action and the contour products. -/
def ChartMotion (V : F.GaugeField F.top) (w dw v z : F.Site F.depth → Fin 4 → imaginaryQuaternions) : Prop :=
  ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G], ∀ G₀ : F.GaugeField F.depth → G,
    AnalyticOnBondSets G₀ (chartedField w V) →
    let f := fun τ : ℝ => G₀ (chartedField (chartLineShift w dw τ) V)
    let g := fun (u : F.Site F.depth → Fin 4 → imaginaryQuaternions) (τ : ℝ) =>
      G₀ (expRotatedField (fun x i => τ • u x i) (chartedField w V))
    AnalyticAt ℝ f 0 ∧ deriv f 0 = deriv (g v) 0 ∧ deriv (deriv f) 0 = deriv (deriv (g v)) 0 + deriv (g z) 0

theorem exists_chartMotion (K ρ : ℝ) (hK : 0 < K) (hKρ : K * ρ ≤ 1 / 2)
    (S : Finset F.Cell) (V : F.GaugeField F.top) (w dw : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (hdw : SupportedOnChords S dw) (hwρ : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ)
    (hcurve : ∀ b ∈ chordBonds S, ∃ η : ℝ → imaginaryQuaternions, AnalyticAt ℝ η 0 ∧ η 0 = 0 ∧
      (∀ᶠ τ : ℝ in 𝓝 0, expUnit (η τ) * expUnit (w b.1 b.2) = expUnit (w b.1 b.2 + τ • dw b.1 b.2)) ∧
      ‖deriv η 0 - dw b.1 b.2‖ ≤ K * ‖w b.1 b.2‖ * ‖dw b.1 b.2‖ ∧ ‖deriv (deriv η) 0‖ ≤ K * ‖dw b.1 b.2‖ ^ 2)
    : ∃ v z, SupportedOnChords S v ∧ SupportedOnChords S z ∧
      (∀ b : F.Site F.depth × Fin 4, ‖z b.1 b.2‖ ≤ 4 * K * ‖v b.1 b.2‖ ^ 2) ∧
      chordSqNorm S dw ≤ 4 * chordSqNorm S v ∧ ChartMotion V w dw v z := by
  set W := chartedField w V with hW; set B := chordBonds S with hB
  choose η hηan hη0 hηev hηv hηa using fun b : B => hcurve b b.2
  let s : ℝ → B → imaginaryQuaternions := fun τ b => η b τ
  have hsan : AnalyticAt ℝ s 0 := analyticAt_pi_iff.2 hηan; have hs0 : s 0 = 0 := funext hη0
  have hfield : ∀ᶠ τ in 𝓝 (0 : ℝ),
      chartedField (chartLineShift w dw τ) V = expRotatedField (supportedVariation B (s τ)) W := by
    filter_upwards [Filter.eventually_all.2 hηev] with τ hτ
    funext x i; by_cases hb : (x, i) ∈ B
    · have h1 := hτ ⟨(x, i), hb⟩; simp only at h1
      by_cases hx : IsCrossingBond (x, i) <;>
        simp only [expRotatedField, supportedVariation, dif_pos hb, s, hW, chartedField, chartLineShift,
          hx, (Finset.mem_filter.1 hb).2, if_true, if_false, ← mul_assoc, h1]
    · simp [expRotatedField, supportedVariation, hb, hW, chartedField, chartLineShift,
        show dw x i = 0 from hdw (x, i) hb, expUnit_at_zero]
  have hd : deriv s =ᶠ[𝓝 0] fun τ l => deriv (η l) τ := by
    filter_upwards [Filter.eventually_all.2 fun l => (hηan l).eventually_analyticAt] with τ hτ
    exact (hasDerivAt_pi.2 fun l => (hτ l).differentiableAt.hasDerivAt).deriv
  have hdds : deriv (deriv s) 0 = fun l => deriv (deriv (η l)) 0 := by
    rw [hd.deriv_eq]; exact (hasDerivAt_pi.2 fun l => (hηan l).deriv.differentiableAt.hasDerivAt).deriv
  let v := supportedVariation B (deriv s 0); let z := supportedVariation B (deriv (deriv s) 0)
  have off (u : B → imaginaryQuaternions) : SupportedOnChords S (supportedVariation B u) := fun b hb => dif_neg hb
  have lower (b) (hb : b ∈ B) : ‖dw b.1 b.2‖ ^ 2 ≤ 4 * ‖v b.1 b.2‖ ^ 2 := by
    let l : B := ⟨b, hb⟩; have hk := (mul_le_mul_of_nonneg_left (hwρ _ hb) hK.le).trans hKρ
    have ht := norm_sub_norm_le (dw b.1 b.2) (deriv (η l) 0); rw [norm_sub_rev] at ht
    have hu : ‖dw b.1 b.2‖ ≤ 2 * ‖deriv (η l) 0‖ := by nlinarith [hηv l, norm_nonneg (dw b.1 b.2)]
    rw [show v b.1 b.2 = deriv (η l) 0 by simp [v, supportedVariation, hb, hd.self_of_nhds, l]]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (by ring)
  refine ⟨v, z, off _, off _, ?_, ?_, ?_⟩
  · intro b; by_cases hb : b ∈ B
    · rw [show z b.1 b.2 = deriv (deriv (η ⟨b, hb⟩)) 0 by
            simp [z, supportedVariation, hb, hdds]]
      exact (hηa ⟨b, hb⟩).trans (by linarith [mul_le_mul_of_nonneg_left (lower b hb) hK.le])
    · rw [show z b.1 b.2 = 0 from off _ b hb, norm_zero]; positivity
  · simpa only [chordSqNorm, Finset.mul_sum] using Finset.sum_le_sum lower
  intro G _ _ _ G₀ hAn
  let Φ : (B → imaginaryQuaternions) → G := fun ζ => G₀ (expRotatedField (supportedVariation B ζ) W)
  have hΦ : AnalyticAt ℝ Φ 0 := hAn B
  have hf : (fun τ : ℝ => G₀ (chartedField (chartLineShift w dw τ) V)) =ᶠ[𝓝 0] Φ ∘ s := by
    filter_upwards [hfield] with τ hτ using congrArg G₀ hτ
  have hΦ' : AnalyticAt ℝ Φ (s 0) := by rw [hs0]; exact hΦ
  have along (u : B → imaginaryQuaternions) : deriv (fun τ : ℝ => Φ (τ • u)) 0 = fderiv ℝ Φ 0 u := by
    simpa using LineCalculus.deriv_along_line (d := u) hΦ.differentiableAt
  refine ⟨(hΦ'.comp hsan : AnalyticAt ℝ (Φ ∘ s) 0).congr hf.symm, ?_, ?_⟩
  · have hd := (hΦ'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hsan.differentiableAt.hasDerivAt).deriv
    rw [hf.deriv_eq, hd, hs0, ← along]; simp only [Φ, supportedVariation_smul, hW, v]
  · have hline := LineCalculus.second_deriv_along_line (d := deriv s 0) (hΦ.contDiffAt (n := 2))
    rw [hf.deriv.deriv_eq, LineCalculus.second_deriv_comp_curve hΦ.contDiffAt hsan.contDiffAt hs0, ← hline, ← along]
    simp only [zero_add, Φ, supportedVariation_smul, hW, v, z]
end YangMills.Construction.ChartSecondVariation
end
