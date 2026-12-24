import YangMills.Minimizers.Chains.ChordTransport
import YangMills.Minimizers.Chains.HomotopyFormulaProof
import YangMills.Minimizers.Chains.MeansOfAPotential
import YangMills.Polymers.Chains.RatesOfTheTerms
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages.ChartFloor
open PlaquetteLinearization GaugeFixing
open scoped Classical
open GaugeChange (normSubOne_mul_le normSubOne_inv normSubOne_conj)
theorem normSubOne_one : normSubOne 1 = 0 := by simp [normSubOne]
theorem norm_adjointAction_sub_le (g : UnitQuaternion) (a : ℍ[ℝ]) :
    ‖adjointAction g a - a‖ ≤ 2 * normSubOne g * ‖a‖ := BlockLines.norm_adjointAction_sub_le g a
theorem pathHolonomyVariation_append {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (l l' : List PathStep) : ∀ x, pathHolonomyVariation X v x (l ++ l') = pathHolonomyVariation X v x l +
      adjointAction (pathHolonomy X x l) (pathHolonomyVariation X v (x + pathDisplacement j l) l') := by
  induction l with
  | nil => intro x; simp [pathHolonomyVariation, pathHolonomy, pathDisplacement, adjointAction]
  | cons st r ih =>
    intro x
    simp only [List.cons_append, pathHolonomyVariation, pathHolonomy, ih, adjointAction_add,
      ← adjointAction_mul, pathDisplacement, List.map_cons, List.sum_cons, add_assoc]
def IsControlledOn {j : ℕ} (Q : Finset (F.Site j)) (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (m δ : ℝ) : Prop := ∀ z i, z ∈ Q → z + unitStep j i ∈ Q → ‖(v z i : ℍ[ℝ])‖ ≤ m ∧ normSubOne (X z i) ≤ δ
theorem controlled_link {j : ℕ} {Q : Finset (F.Site j)} {X : F.GaugeField j}
    {v : F.Site j → Fin 4 → imaginaryQuaternions} {m δ : ℝ}
    (h : IsControlledOn Q X v m δ) {z : F.Site j} {st : PathStep} (hz : z ∈ Q) (hz' : z + stepDisplacement j st ∈ Q) :
    ‖linkValueVariation X v z st‖ ≤ m ∧ normSubOne (linkValue X z st) ≤ δ := by
  obtain ⟨i, b⟩ := st
  cases b with
  | true =>
    simp only [stepDisplacement, if_true] at hz'; simpa [linkValueVariation, linkValue] using h z i hz hz'
  | false =>
    simp only [stepDisplacement, Bool.false_eq_true, if_false] at hz'
    simpa [linkValueVariation, linkValue, norm_adjointAction, normSubOne_inv] using
      h _ i (by rwa [sub_eq_add_neg]) (show z - unitStep j i + unitStep j i ∈ Q from by simpa using hz)
theorem controlled_path {j : ℕ} {Q : Finset (F.Site j)} {X : F.GaugeField j} {v : F.Site j → Fin 4 →
    imaginaryQuaternions} {m δ : ℝ} (h : IsControlledOn Q X v m δ) (l : List PathStep) : ∀ x, PathWithin Q x l →
    ‖pathHolonomyVariation X v x l‖ ≤ l.length * m ∧ normSubOne (pathHolonomy X x l) ≤ l.length * δ := by
  induction l with
  | nil => intro x _; simp [pathHolonomyVariation, pathHolonomy, normSubOne_one]
  | cons st r ih =>
    intro x hp; obtain ⟨a, b⟩ := controlled_link h hp.1 hp.2.head_mem
    obtain ⟨c, d⟩ := ih _ hp.2
    simp only [pathHolonomyVariation, pathHolonomy, List.length_cons]; push_cast; constructor
    · refine (norm_add_le _ _).trans ?_; rw [norm_adjointAction]; linarith
    · exact (normSubOne_mul_le _ _).trans (by linarith)
theorem variationCurl_eq {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (x : F.Site j)
    (μ ν : Fin 4) : variationCurl X v (x, μ, ν) = (v x μ : ℍ[ℝ]) + adjointAction (X x μ) (v (x + unitStep j μ) ν) -
    adjointAction (X x μ * X (x + unitStep j μ) ν * (X (x + unitStep j ν) μ)⁻¹) (v (x + unitStep j ν) μ) -
    adjointAction (X x μ * X (x + unitStep j μ) ν * (X (x + unitStep j ν) μ)⁻¹ * (X x ν)⁻¹) (v x ν) := by
  have e1 : x + unitStep j μ + unitStep j ν - unitStep j μ = x + unitStep j ν := by abel
  simp only [variationCurl, pathHolonomyVariation, linkValueVariation, linkValue, stepDisplacement, if_true,
    Bool.false_eq_true, if_false, ← sub_eq_add_neg (x + unitStep j μ + unitStep j ν) (unitStep j μ), e1, add_sub_cancel_right, adjointAction_add, adjointAction_mul]
  have z (g : UnitQuaternion) : adjointAction g (0 : ℍ[ℝ]) = 0 := by simp [adjointAction]
  have n (g : UnitQuaternion) (a : ℍ[ℝ]) : adjointAction g (-a) = - adjointAction g a := by simp [adjointAction]
  simp only [z, n, add_zero]; abel
theorem norm_sub_le_of_curl_first (g1 g2 g3 g4 : UnitQuaternion) (u1 u2 u3 u4 : ℍ[ℝ]) :
    ‖u1 - u3‖ ≤ ‖u1 + adjointAction g1 u2 - adjointAction (g1 * g2 * g3⁻¹) u3 -
      adjointAction (g1 * g2 * g3⁻¹ * g4⁻¹) u4‖ + ‖u2‖ + ‖u4‖ + 2 * normSubOne (g1 * g2 * g3⁻¹) * ‖u3‖ := by
  set c := u1 + adjointAction g1 u2 - adjointAction (g1 * g2 * g3⁻¹) u3 -
    adjointAction (g1 * g2 * g3⁻¹ * g4⁻¹) u4 with hc
  have e : u1 - u3 = c - adjointAction g1 u2 + adjointAction (g1 * g2 * g3⁻¹ * g4⁻¹) u4 +
      (adjointAction (g1 * g2 * g3⁻¹) u3 - u3) := by
    rw [hc]; abel
  rw [e]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le le_rfl (norm_adjointAction _ _).le)
    (norm_adjointAction _ _).le) (norm_adjointAction_sub_le _ _)
/-- Reversing a plaquette changes the sign and conjugates the curl. -/
theorem norm_variationCurl_swap {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (x : F.Site j) (i k : Fin 4) : ‖variationCurl X v (x, i, k)‖ = ‖variationCurl X v (x, k, i)‖ := by
  rw [← norm_neg (variationCurl X v (x, i, k)), variationCurl_eq, variationCurl_eq]
  generalize X x i = a; generalize X (x + unitStep j i) k = b
  generalize X (x + unitStep j k) i = c; generalize X x k = d
  let T := a * b * c⁻¹ * d⁻¹
  conv_rhs => rw [← norm_adjointAction T]
  rw [BlockLines.adjointAction_sub, BlockLines.adjointAction_sub, adjointAction_add]
  simp only [← adjointAction_mul, show T * d = a * b * c⁻¹ by unfold T; group,
    show T * (d * c * b⁻¹) = a by unfold T; group,
    show T * (d * c * b⁻¹ * a⁻¹) = 1 by unfold T; group, BlockAverages.adjointAction_one]
  unfold T; congr 1; abel
-- Offsets
open ChartOverTop (blockPoint enclosingCell_blockPoint blockPoint_mem exists_blockPoint)
theorem offsetSite_add_unitStep (y : F.Cell) (a : Fin 4 → ℤ) (i : Fin 4) : blockPoint y a + unitStep F.depth i =
    blockPoint y (a + basisOffset i) := GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep y a i
theorem offsetSite_shift (y : F.Cell) (a : Fin 4 → ℤ) (i : Fin 4) : blockPoint (y + unitStep F.top i) a =
    blockPoint y (a + (F.blockSide : ℤ) • basisOffset i) := ChartOverTop.blockPoint_neighbour y a i
theorem add_unitStep_ne (hamb : IsAdmissibleAmbient F) (y : F.Cell) (i : Fin 4) : y + unitStep F.top i ≠ y := by
  apply mt add_eq_left.mp; apply unitStep_ne_zero_of_extent_ne_one
  rcases hamb with h | h <;> have := h i <;> omega
def acrossFace (a : Fin 4 → ℤ) (i : Fin 4) : Fin 4 → ℤ := a + (1 - (F.blockSide : ℤ)) • basisOffset i
theorem offsetSite_add_unitStep_eq_acrossFace (y : F.Cell) (a : Fin 4 → ℤ) (i : Fin 4) :
    blockPoint y a + unitStep F.depth i = blockPoint (y + unitStep F.top i) (acrossFace (F := F) a i) :=
  cellCentre_add_siteOfCoords_add_unitStep_crossing y a i
theorem isCrossingBond_offsetSite (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (y : F.Cell)
    {a : Fin 4 → ℤ} {i : Fin 4} (ha : a ∈ centredCube F.blockSide) (hi : a i = halfSide F.blockSide) : IsCrossingBond
    (blockPoint y a, i) ∧ enclosingCell (blockPoint y a + unitStep F.depth i) = y + unitStep F.top i := by
  have h1 : enclosingCell (blockPoint y a + unitStep F.depth i) = y + unitStep F.top i := by
    rw [offsetSite_add_unitStep_eq_acrossFace]
    exact enclosingCell_blockPoint hodd _ (crossedOffset_mem hodd ha hi)
  refine ⟨?_, h1⟩
  simpa only [IsCrossingBond, h1, enclosingCell_blockPoint hodd y ha] using add_unitStep_ne hamb y i
def siteBlock (y : F.Cell) : Finset (F.Site F.depth) := (centredCube F.blockSide).image (blockPoint y)
theorem mem_siteBlock {y : F.Cell} {z : F.Site F.depth} :
    z ∈ siteBlock y ↔ ∃ a ∈ centredCube F.blockSide, z = blockPoint y a := by
  simp only [siteBlock, Finset.mem_image]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem offsetSite_mem_siteBlock (y : F.Cell) {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide) :
    blockPoint y a ∈ siteBlock y := mem_siteBlock.2 ⟨a, ha, rfl⟩
theorem enclosingCell_of_mem_siteBlock (hodd : Odd F.blockSide) {y : F.Cell} {x : F.Site F.depth}
    (hx : x ∈ siteBlock y) : enclosingCell x = y := by
  obtain ⟨a, ha, rfl⟩ := mem_siteBlock.mp hx; exact enclosingCell_blockPoint hodd y ha
-- Chords
structure FloorHypotheses (S : Finset F.Cell) (w v : F.Site F.depth → Fin 4 → imaginaryQuaternions) (ρ : ℝ) :
    Prop where
  admissible : IsAdmissibleAmbient F
  oddSide : Odd F.blockSide
  nonneg : 0 ≤ ρ
  supported : SupportedOnChords S v
  normLe : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ
def interiorChords (S : Finset F.Cell) (y : F.Cell) : Finset (F.Site F.depth × Fin 4) :=
  (chordBonds S).filter fun b => ¬ IsCrossingBond b ∧ enclosingCell b.1 = y
def wallBonds (S : Finset F.Cell) (c : F.Cell × Fin 4) : Finset (F.Site F.depth × Fin 4) :=
  (chordBonds S).filter fun b => IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c
def sqNormOn (B : Finset (F.Site F.depth × Fin 4)) (v : F.Site F.depth → Fin 4 → imaginaryQuaternions) : ℝ :=
  ∑ b ∈ B, ‖(v b.1 b.2 : ℍ[ℝ])‖ ^ 2
def curlSqOn (S : Finset F.Cell) (X : F.GaugeField F.depth) (v : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (y : F.Cell) : ℝ :=
  ∑ p ∈ (innerPlaquettes S F.depth).filter (fun p => enclosingCell p.1 = y), ‖variationCurl X v p‖ ^ 2
theorem sqNormOn_nonneg (B : Finset (F.Site F.depth × Fin 4))
    (v : F.Site F.depth → Fin 4 → imaginaryQuaternions) : 0 ≤ sqNormOn B v := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem curlSqOn_nonneg (S : Finset F.Cell) (X : F.GaugeField F.depth) (v : F.Site F.depth →
    Fin 4 → imaginaryQuaternions) (y : F.Cell) : 0 ≤ curlSqOn S X v y := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem norm_le_sqrt_sqNormOn {B : Finset (F.Site F.depth × Fin 4)} (v : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    {b : F.Site F.depth × Fin 4} (hb : b ∈ B) : ‖(v b.1 b.2 : ℍ[ℝ])‖ ≤ Real.sqrt (sqNormOn B v) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun b : F.Site F.depth × Fin 4 => ‖(v b.1 b.2 : ℍ[ℝ])‖ ^ 2)
    (fun _ _ => sq_nonneg _) hb
theorem norm_le_sqrt_curlSqOn {S : Finset F.Cell} (X : F.GaugeField F.depth) (v : F.Site F.depth → Fin 4 →
    imaginaryQuaternions) {y : F.Cell} {p : F.Site F.depth × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S F.depth)
    (hy : enclosingCell p.1 = y) : ‖variationCurl X v p‖ ≤ Real.sqrt (curlSqOn S X v y) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun p : F.Site F.depth × Fin 4 × Fin 4 => ‖variationCurl X v p‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_filter.2 ⟨hp, hy⟩)
variable {S : Finset F.Cell} {w v : F.Site F.depth → Fin 4 → imaginaryQuaternions} {ρ : ℝ} (V : F.GaugeField F.top)
theorem mem_chordBonds_iff {b : F.Site F.depth × Fin 4} :
    b ∈ chordBonds S ↔ b ∈ innerBonds S F.depth ∧ ¬ IsAxialTreeBond b := by
  simp only [chordBonds, Finset.mem_filter]
theorem mem_innerBonds_of_offset {y y' : F.Cell} (hy : y ∈ S) (hy' : y' ∈ S) {a a' : Fin 4 → ℤ} {i : Fin 4}
    (ha : a ∈ centredCube F.blockSide) (ha' : a' ∈ centredCube F.blockSide)
    (e : blockPoint y a + unitStep F.depth i = blockPoint y' a') : (blockPoint y a, i) ∈ innerBonds S F.depth := by
  exact ChartCoordinates.mem_innerBonds (blockPoint_mem hy ha) (by rw [e]; exact blockPoint_mem hy' ha')
theorem normSubOne_expUnit_le (hc : FloorHypotheses S w v ρ) {b : F.Site F.depth × Fin 4} (hb : b ∈ chordBonds S) :
    normSubOne (expUnit (w b.1 b.2)) ≤ ρ := (GaugeFixing.expUnit_dist_one_le _).trans (hc.normLe _ hb)
private theorem chord_offset (hc : FloorHypotheses S w v ρ) {y : F.Cell} {b : F.Site F.depth × Fin 4}
    (hb : b ∈ chordBonds S) (hy : enclosingCell b.1 = y) :
    ∃ a ∈ centredCube F.blockSide, b.1 = blockPoint y a ∧ (IsCrossingBond b ↔ a b.2 = halfSide F.blockSide) := by
  have hs := (Finset.mem_product.1 (Finset.mem_filter.1 (mem_chordBonds_iff.1 hb).1).1).1
  obtain ⟨z, _, a, ha, e⟩ := exists_blockPoint hs
  rw [e, enclosingCell_blockPoint hc.oddSide z ha] at hy; subst z
  have hn : (unitStep F.top b.2 : F.Cell) ≠ 0 := fun h => add_unitStep_ne hc.admissible y b.2 (by rw [h, add_zero])
  refine ⟨a, ha, e, ?_⟩; have h := crossingBond_at_offset hc.oddSide y ha hn
  change IsCrossingBond (blockPoint y a, b.2) ↔ _ at h; rwa [← e] at h

private theorem sqNormOn_le_of_image {ι : Type} {B : Finset (F.Site F.depth × Fin 4)} {u : F.Site F.depth →
    Fin 4 → imaginaryQuaternions} {M : ℝ} (s : Finset ι) (f : ι → F.Site F.depth × Fin 4) (hM : 0 ≤ M) (hB : ∀ b ∈ B,
    ∃ i ∈ s, f i = b) (each : ∀ b ∈ B, ‖(u b.1 b.2 : ℍ[ℝ])‖ ^ 2 ≤ M) : sqNormOn B u ≤ (s.card : ℝ) * M := by
  have hsub : B ⊆ s.image f := fun b hb => Finset.mem_image.2 (hB b hb)
  have hcard : (B.card : ℝ) ≤ s.card := by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hM)
  simpa [sqNormOn] using Finset.sum_le_card_nsmul _ _ _ each

theorem exists_offset_of_mem_interiorChords (hc : FloorHypotheses S w v ρ) {y : F.Cell}
    {b : F.Site F.depth × Fin 4} (hb : b ∈ interiorChords S y) :
    ∃ a, a ∈ centredCube F.blockSide ∧ a + basisOffset b.2 ∈ centredCube F.blockSide ∧ b.1 = blockPoint y a := by
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hb
  obtain ⟨a, ha, e, h⟩ := chord_offset hc h1 h3
  exact ⟨a, ha, (mem_centredCube_step_iff ha b.2).2 (lt_of_le_of_ne (mem_centredCube.1 ha b.2).2 (mt h.2 h2)), e⟩
/-- Retain the pointwise ladder estimate along the wall paths. Summing
over all interior chords here would cost an extra block volume. -/
private theorem interior_pointwise (hc : FloorHypotheses S w v ρ) {y : F.Cell} (hy : y ∈ S)
    {b : F.Site F.depth × Fin 4} (hb : b ∈ interiorChords S y) :
    ‖(v b.1 b.2 : ℍ[ℝ])‖ ≤ 2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y) := by
  obtain ⟨a, ha, ha', eb⟩ := exists_offset_of_mem_interiorChords hc hb
  -- Use scalar lengths since parallel transport is isometric.
  have h := norm_le_of_tree_steps v (fun u => ‖(u : ℍ[ℝ])‖) 0
    (Real.sqrt_nonneg (curlSqOn S (chartedField w V) v y)) hc.oddSide hy
    (@fun u i hu hu' h => hc.supported (blockPoint y u, i) fun hb =>
      (mem_chordBonds_iff.1 hb).2 (RunningCouplingSlope.isAxialTreeBond_cellCentre_add hc.oddSide y u i hu hu' h))
    (fun x i l hp ex t1 t2 => by
      have hcell := norm_le_sqrt_curlSqOn (chartedField w V) v hp ex
      have hzero (g : UnitQuaternion) : adjointAction g (0 : ℍ[ℝ]) = 0 := by simp [adjointAction]
      simp only [variationCurl_eq, t2, t1, ZeroMemClass.coe_zero, hzero, add_zero, sub_zero] at hcell
      have bound := (abs_norm_sub_norm_le _ _).trans hcell
      rwa [norm_adjointAction, ← Real.norm_eq_abs] at bound) a b.2 ha ha'
  rw [eb]; simp only [ZeroMemClass.coe_zero, norm_zero, sub_zero, norm_norm] at h; exact h
theorem controlled_siteBlock (hc : FloorHypotheses S w v ρ) {y : F.Cell} (hy : y ∈ S) :
    IsControlledOn (siteBlock y) (chartedField w V) v ((2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y))) ρ := fun z i hz hz' => by
  obtain ⟨a, ha, rfl⟩ := mem_siteBlock.1 hz
  obtain ⟨a', ha', e⟩ := mem_siteBlock.1 hz'
  have hnc : ¬ IsCrossingBond (blockPoint y a, i) := by
    unfold IsCrossingBond
    simp only [e, enclosingCell_blockPoint hc.oddSide y ha, enclosingCell_blockPoint hc.oddSide y ha', ne_eq,
      not_true_eq_false, not_false_eq_true]
  by_cases ht : IsAxialTreeBond (blockPoint y a, i)
  · have h0 : v (blockPoint y a) i = 0 := hc.supported (blockPoint y a, i) fun h => (mem_chordBonds_iff.1 h).2 ht
    have h1 : chartedField w V (blockPoint y a) i = 1 := by rw [chartedField, if_neg hnc, if_pos ht]
    rw [h0, h1, normSubOne_one]; exact ⟨by simp; positivity, hc.nonneg⟩
  · have hch : (blockPoint y a, i) ∈ chordBonds S := mem_chordBonds_iff.2 ⟨(mem_innerBonds_of_offset hy hy ha ha' e), ht⟩
    have h1 : chartedField w V (blockPoint y a) i = expUnit (w (blockPoint y a) i) := by
      rw [chartedField, if_neg hnc, if_neg ht]
    constructor
    · exact interior_pointwise V hc hy (b := (blockPoint y a, i))
        (Finset.mem_filter.2 ⟨hch, hnc, enclosingCell_blockPoint hc.oddSide y ha⟩)
    · exact h1.symm ▸ normSubOne_expUnit_le hc (b := (blockPoint y a, i)) hch
theorem sqNormOn_interiorChords_le (hc : FloorHypotheses S w v ρ) {y : F.Cell} (hy : y ∈ S) :
    sqNormOn (interiorChords S y) v ≤ 16 * ((centredCube F.blockSide).card : ℝ) * (F.blockSide : ℝ) ^ 2 *
      curlSqOn S (chartedField w V) v y := by
  have each (b) (hb : b ∈ interiorChords S y) :
      ‖(v b.1 b.2 : ℍ[ℝ])‖ ^ 2 ≤ 4 * (F.blockSide : ℝ) ^ 2 * curlSqOn S (chartedField w V) v y := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (interior_pointwise V hc hy hb) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (curlSqOn_nonneg S (chartedField w V) v y)]; push_cast; ring
  have he := curlSqOn_nonneg S (chartedField w V) v y
  have bound := sqNormOn_le_of_image (u := v) (B := interiorChords S y)
    ((centredCube F.blockSide) ×ˢ (Finset.univ : Finset (Fin 4))) (fun p => (blockPoint y p.1, p.2))
    (by positivity)
    (fun b hb => by
      obtain ⟨a, ha, _, eb⟩ := exists_offset_of_mem_interiorChords hc hb
      exact ⟨(a, b.2), by simp [ha], Prod.ext eb.symm rfl⟩) each
  refine bound.trans_eq ?_; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  push_cast; ring
theorem normSubOne_first_le (E1 E3 U g : UnitQuaternion) :
    normSubOne (E1 * U * g * (E3 * U)⁻¹) ≤ normSubOne E1 + normSubOne g + normSubOne E3 := by
  rw [show E1 * U * g * (E3 * U)⁻¹ = E1 * (U * g * U⁻¹) * E3⁻¹ by group]
  refine (normSubOne_mul_le _ _).trans ?_; rw [normSubOne_inv]
  exact add_le_add (by simpa only [normSubOne_conj] using normSubOne_mul_le E1 (U * g * U⁻¹)) le_rfl
theorem wall_bond_spec (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide)
    (hi : a i = halfSide F.blockSide) : (blockPoint y a, i) ∈ wallBonds S (y, i) ∧ (blockPoint y a, i) ∈
    chordBonds S ∧ chartedField w V (blockPoint y a) i = expUnit (w (blockPoint y a) i) * V y i := by
  obtain ⟨hx, _⟩ := isCrossingBond_offsetSite hc.admissible hc.oddSide y ha hi
  have hb := mem_innerBonds_of_offset hy hy' ha (crossedOffset_mem hc.oddSide ha hi)
    (offsetSite_add_unitStep_eq_acrossFace y a i)
  have hch : (blockPoint y a, i) ∈ chordBonds S := mem_chordBonds_iff.2 ⟨hb, fun ht => ht.1 hx⟩
  refine ⟨Finset.mem_filter.2 ⟨hch, hx, by simp [enclosingCell_blockPoint hc.oddSide y ha]⟩, hch, ?_⟩
  unfold chartedField; rw [if_pos hx, enclosingCell_blockPoint hc.oddSide y ha]
theorem acrossFace_add (a : Fin 4 → ℤ) (i k : Fin 4) :
    acrossFace (F := F) (a + basisOffset k) i = acrossFace (F := F) a i + basisOffset k := add_right_comm _ _ _
theorem norm_sub_wall_neighbour_le (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i k : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) (hk : k ≠ i) {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide)
    (ha' : a + basisOffset k ∈ centredCube F.blockSide) (hi : a i = halfSide F.blockSide) :
    ‖(v (blockPoint y a) i : ℍ[ℝ]) - v (blockPoint y (a + basisOffset k)) i‖ ≤
      Real.sqrt (curlSqOn S (chartedField w V) v y) +
      (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y)) +
      (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v (y + unitStep F.top i))) +
      10 * ρ * Real.sqrt (sqNormOn (wallBonds S (y, i)) v) := by
  have hρ := hc.nonneg
  have hi' : (a + basisOffset k) i = halfSide F.blockSide := by simp [basisOffset_apply, hk.symm, hi]
  set a1 := acrossFace (F := F) a i with ha1
  have m1 : a1 ∈ centredCube F.blockSide := crossedOffset_mem hc.oddSide ha hi
  have m2 : a1 + basisOffset k ∈ centredCube F.blockSide := by
    simpa only [ha1, ← acrossFace_add] using! crossedOffset_mem hc.oddSide ha' hi'
  have s1 : blockPoint y a + unitStep F.depth i = blockPoint (y + unitStep F.top i) a1 :=
    offsetSite_add_unitStep_eq_acrossFace y a i
  have s2 : blockPoint y (a + basisOffset k) + unitStep F.depth i =
      blockPoint (y + unitStep F.top i) (a1 + basisOffset k) := by
    rw [offsetSite_add_unitStep_eq_acrossFace, acrossFace_add]
  have s3 := offsetSite_add_unitStep y a k
  have s4 : blockPoint (y + unitStep F.top i) a1 + unitStep F.depth k =
    blockPoint (y + unitStep F.top i) (a1 + basisOffset k) := offsetSite_add_unitStep _ a1 k
  obtain ⟨-, c1, f1⟩ := wall_bond_spec V hc hy hy' ha hi
  obtain ⟨w2, c2, f2⟩ := wall_bond_spec V hc hy hy' ha' hi'
  have o1 := normSubOne_expUnit_le hc c1
  have o2 := normSubOne_expUnit_le hc c2; simp only at o1 o2
  have n2 := norm_le_sqrt_sqNormOn v w2; simp only at n2
  obtain ⟨n3, o3⟩ := controlled_siteBlock V hc hy (blockPoint y a) k (offsetSite_mem_siteBlock y ha)
    (by rw [s3]; exact offsetSite_mem_siteBlock y ha')
  obtain ⟨n4, o4⟩ := controlled_siteBlock V hc hy' (blockPoint (y + unitStep F.top i) a1) k
    (offsetSite_mem_siteBlock _ m1) (by rw [s4]; exact offsetSite_mem_siteBlock _ m2)
  have sy := blockPoint_mem hy ha; have sy2 := blockPoint_mem hy ha'
  have sy3 := blockPoint_mem hy' m1; have sy4 := blockPoint_mem hy' m2
  have hcell : ‖variationCurl (chartedField w V) v (blockPoint y a, i, k)‖ ≤
      Real.sqrt (curlSqOn S (chartedField w V) v y) := by
    rcases lt_or_gt_of_ne hk.symm with hlt | hgt
    · exact norm_le_sqrt_curlSqOn _ _
        (mem_innerPlaquettes_of_corners hlt sy (by rwa [s1]) (by rwa [s3]) (by rwa [s1, s4]))
        (enclosingCell_blockPoint hc.oddSide y ha)
    rw [norm_variationCurl_swap]
    exact norm_le_sqrt_curlSqOn _ _
      (mem_innerPlaquettes_of_corners hgt sy (by rwa [s3]) (by rwa [s1]) (by rwa [s3, s2]))
      (enclosingCell_blockPoint hc.oddSide y ha)
  have hcurl := norm_sub_le_of_curl_first (chartedField w V (blockPoint y a) i)
    (chartedField w V (blockPoint y a + unitStep F.depth i) k) (chartedField w V
    (blockPoint y a + unitStep F.depth k) i) (chartedField w V (blockPoint y a) k) (v (blockPoint y a) i)
    (v (blockPoint y a + unitStep F.depth i) k) (v (blockPoint y a + unitStep F.depth k) i) (v (blockPoint y a) k)
  rw [← variationCurl_eq, s1, s3] at hcurl
  have hoff := normSubOne_first_le (expUnit (w (blockPoint y a) i)) (expUnit (w (blockPoint y (a + basisOffset k)) i))
    (V y i) (chartedField w V (blockPoint (y + unitStep F.top i) a1) k)
  rw [f1, f2] at hcurl
  refine hcurl.trans (add_le_add (by linarith) (mul_le_mul ?_ n2 (norm_nonneg _) (by positivity))); linarith
theorem offsetSite_add_nsmul (y : F.Cell) (a : Fin 4 → ℤ) (i : Fin 4) (k : ℕ) :
    blockPoint y a + k • unitStep F.depth i = blockPoint y (a + (k : ℤ) • basisOffset i) := by
  simp only [blockPoint, basisOffset, GaugeFixing.siteOfCoords_add, GaugeFixing.siteOfCoords_single, add_assoc]
  rw [natCast_zsmul]
theorem add_nsmul_basisOffset_mem {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide) {i : Fin 4} {k : ℕ}
    (hk : a i + k ≤ halfSide F.blockSide) : a + (k : ℤ) • basisOffset i ∈ centredCube F.blockSide := by
  refine mem_centredCube.2 fun j => ?_; rw [basisOffset, add_smul_single_apply]
  by_cases hji : j = i
  · subst j; simp only [if_true]; have hi := mem_centredCube.1 ha i; omega
  · simpa [hji] using mem_centredCube.1 ha j
theorem split_bondContour_at_face (hodd : Odd F.blockSide) (y : F.Cell) (i : Fin 4) {h : Fin 4 → ℤ}
    (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : ∃ a ∈ centredCube F.blockSide, a i =
    halfSide F.blockSide ∧ ∃ l l', bondContour F.blockSide h π i = l ++ ((i, true) :: l') ∧
    PathWithin (siteBlock y) (refineSite y) l ∧ refineSite y + pathDisplacement F.depth l = blockPoint y a ∧
    PathWithin (siteBlock (y + unitStep F.top i)) (blockPoint y a + stepDisplacement F.depth (i, true)) l' := by
  have hh1 := mem_centredCube.1 hh i
  have h2 := blockSide_eq_two_mul_halfSide_add_one hodd
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, (r : ℤ) = halfSide F.blockSide - h i :=
    ⟨(halfSide F.blockSide - h i).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℕ, (r : ℤ) = halfSide F.blockSide + h i :=
    ⟨(halfSide F.blockSide + h i).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hLr : F.blockSide = r₀ + (1 + r₁) := by omega
  have hrep : List.replicate F.blockSide ((i, true) : PathStep) =
      List.replicate r₀ ((i, true) : PathStep) ++ (i, true) :: List.replicate r₁ ((i, true) : PathStep) := by
    conv_lhs => rw [hLr]
    rw [List.replicate_add, List.replicate_add]; simp
  set a₀ : Fin 4 → ℤ := h + (r₀ : ℤ) • basisOffset i with ha₀
  have m₀ : a₀ ∈ centredCube F.blockSide := add_nsmul_basisOffset_mem hh (by omega)
  have i₀ : a₀ i = halfSide F.blockSide := by rw [ha₀, basisOffset, add_smul_single_apply, if_pos rfl]; omega
  have hstep : stepDisplacement F.depth ((i, true) : PathStep) = (unitStep F.depth i : F.Site F.depth) := by
    simp [stepDisplacement]
  have axis (x : F.Cell) : PathWithin (siteBlock x) (refineSite (j := F.depth) x) (axisPath h π) := by
    rw [refineSite_eq_cellCentre]; exact pathWithin_axisPath _ (fun o ho => offsetSite_mem_siteBlock x ho) h hh π
  have straight (x : F.Cell) {a : LatticeFractionalIntegration.Lattice4} (ha : a ∈ centredCube F.blockSide) (n : ℕ)
      (hn : a i + n ≤ halfSide F.blockSide) :
      PathWithin (siteBlock x) (blockPoint x a) (List.replicate n ((i, true) : PathStep)) := by
    refine pathWithin_replicate _ _ _ fun k hk => ?_
    rw [hstep, offsetSite_add_nsmul]; exact offsetSite_mem_siteBlock x (add_nsmul_basisOffset_mem ha (by omega))
  let y' := y + unitStep F.top i
  set a1 := acrossFace (F := F) a₀ i with ha1
  have ia1 : a1 i = - halfSide F.blockSide := by
    rw [ha1, acrossFace, basisOffset, add_smul_single_apply, if_pos rfl]; omega
  refine ⟨a₀, m₀, i₀, axisPath h π ++ List.replicate r₀ (i, true),
    List.replicate r₁ (i, true) ++ reversePath (axisPath h π), ?_, ?_, ?_, ?_⟩
  · simp only [bondContour, hrep, List.append_assoc, List.cons_append]
  · refine pathWithin_append _ _ _ (axis y) ?_
    rw [refineSite_eq_cellCentre, pathDisplacement_axisPath]; exact straight y hh r₀ (by omega)
  · rw [pathDisplacement_append, ← add_assoc, refineSite_eq_cellCentre, pathDisplacement_axisPath,
      pathDisplacement_replicate, hstep]
    exact offsetSite_add_nsmul y h i r₀
  · rw [hstep, offsetSite_add_unitStep_eq_acrossFace]
    refine pathWithin_append _ _ _ (straight y' (a := a1) (crossedOffset_mem hodd m₀ i₀) r₁ (by omega)) ?_
    have htotal : (r₀ : ℤ) + (1 - (F.blockSide : ℤ)) + r₁ = 0 := by omega
    have close : a1 + (r₁ : ℤ) • basisOffset i = h := by
      rw [ha1, acrossFace, ha₀, add_assoc h, ← add_smul, add_assoc h, ← add_smul, htotal, zero_smul, add_zero]
    rw [pathDisplacement_replicate, hstep, offsetSite_add_nsmul, close]
    have rev := pathWithin_reversePath _ _ (axis y')
    rwa [refineSite_eq_cellCentre, pathDisplacement_axisPath] at rev

theorem norm_contour_sub_le (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) {h : Fin 4 → ℤ} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    ∃ a₀, a₀ ∈ centredCube F.blockSide ∧ a₀ i = halfSide F.blockSide ∧
      ‖pathHolonomyVariation (chartedField w V) v (refineSite y) (bondContour F.blockSide h π i) -
        v (blockPoint y a₀) i‖ ≤ 5 * F.blockSide * ((2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y)) +
          (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v (y + unitStep F.top i)))) +
        10 * F.blockSide * ρ * Real.sqrt (sqNormOn (wallBonds S (y, i)) v) := by
  have hodd := hc.oddSide; have hρ := hc.nonneg
  obtain ⟨a₀, m₀, i₀, l, l', esteps, p1, hv2, p2⟩ := split_bondContour_at_face hodd y i hh π
  obtain ⟨g1, g1'⟩ := controlled_path (controlled_siteBlock V hc hy) _ _ p1
  obtain ⟨g2, _⟩ := controlled_path (controlled_siteBlock V hc hy') _ _ p2
  have hlen := LatticePaths.length_bondContour_le π i hodd.pos hh
  rw [esteps, List.length_append, List.length_cons] at hlen
  have l1 : (l.length : ℝ) ≤ 5 * F.blockSide := by exact_mod_cast (show l.length ≤ 5 * F.blockSide by omega)
  have l2 : (l'.length : ℝ) ≤ 5 * F.blockSide := by exact_mod_cast (show l'.length ≤ 5 * F.blockSide by omega)
  refine ⟨a₀, m₀, i₀, ?_⟩; obtain ⟨w1, _, _⟩ := wall_bond_spec V hc hy hy' m₀ i₀
  have nu := norm_le_sqrt_sqNormOn v w1; simp only at nu
  rw [esteps, pathHolonomyVariation_append, hv2]; simp only [pathHolonomyVariation]
  have hsv : linkValueVariation (chartedField w V) v (blockPoint y a₀) ((i, true) : PathStep) =
      v (blockPoint y a₀) i := by simp [linkValueVariation]
  rw [hsv]; set A := pathHolonomyVariation (chartedField w V) v (refineSite y) l
  set H := pathHolonomy (chartedField w V) (refineSite y) l
  set T := pathHolonomyVariation (chartedField w V) v (blockPoint y a₀ + stepDisplacement F.depth (i, true)) l'
  set G := linkValue (chartedField w V) (blockPoint y a₀) ((i, true) : PathStep) with hG
  set u : ℍ[ℝ] := (v (blockPoint y a₀) i : ℍ[ℝ]) with hu
  have e : A + adjointAction H (u + adjointAction G T) - u =
      A + (adjointAction H u - u) + adjointAction H (adjointAction G T) := by
    rw [adjointAction_add]; abel
  rw [e]
  have t1 := norm_add_le (A + (adjointAction H u - u)) (adjointAction H (adjointAction G T))
  have t2 := norm_add_le A (adjointAction H u - u)
  rw [norm_adjointAction, norm_adjointAction] at t1
  have c := norm_adjointAction_sub_le H u
  set m := (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y)) with hm
  set m' := (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v (y + unitStep F.top i))) with hm'
  set mw := Real.sqrt (sqNormOn (wallBonds S (y, i)) v) with hmw
  have b1 : ‖A‖ ≤ 5 * F.blockSide * m := g1.trans (mul_le_mul_of_nonneg_right l1 (by unfold m; positivity))
  have b2 : ‖T‖ ≤ 5 * F.blockSide * m' := g2.trans (mul_le_mul_of_nonneg_right l2 (by unfold m'; positivity))
  have b3 : normSubOne H ≤ 5 * F.blockSide * ρ := g1'.trans (mul_le_mul_of_nonneg_right l1 (by positivity))
  suffices b4 : 2 * normSubOne H * ‖u‖ ≤ 2 * (5 * F.blockSide * ρ) * mw by nlinarith
  · exact mul_le_mul (by linarith) nu (norm_nonneg _) (by positivity)
theorem exists_offset_of_mem_wallBonds (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i : Fin 4}
    {b : F.Site F.depth × Fin 4} (hb : b ∈ wallBonds S (y, i)) :
    ∃ a, a ∈ centredCube F.blockSide ∧ a i = halfSide F.blockSide ∧ b = (blockPoint y a, i) := by
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hb
  obtain ⟨c1, c2⟩ := Prod.mk.inj h3
  obtain ⟨a, ha, e, h⟩ := chord_offset hc h1 c1; exact ⟨a, ha, c2 ▸ h.1 h2, by rw [← e, ← c2]⟩
theorem norm_wall_le (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) {b : F.Site F.depth × Fin 4} (hb : b ∈ wallBonds S (y, i)) :
    ‖(v b.1 b.2 : ℍ[ℝ])‖ ≤ ‖bondContourVariation (chartedField w V) v (y, i)‖ +
      (4 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y) +
        9 * F.blockSide * (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y)) +
        9 * F.blockSide * (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v (y + unitStep F.top i))) +
        50 * F.blockSide * ρ * Real.sqrt (sqNormOn (wallBonds S (y, i)) v)) := by
  obtain ⟨a, ha, hi, rfl⟩ := exists_offset_of_mem_wallBonds hc hb
  have hρ := hc.nonneg
  set e := Real.sqrt (curlSqOn S (chartedField w V) v y) with he
  set m := (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v y)) with hm
  set m' := (2 * F.blockSide * Real.sqrt (curlSqOn S (chartedField w V) v (y + unitStep F.top i))) with hm'
  set mw := Real.sqrt (sqNormOn (wallBonds S (y, i)) v) with hmw
  have hR0 : 0 ≤ e + m + m' + 10 * ρ * mw := by positivity
  have hcl (h) (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : ‖pathHolonomyVariation
    (chartedField w V) v (refineSite y) (bondContour F.blockSide h π i) - v (blockPoint y a) i‖ ≤
    4 * F.blockSide * e + 9 * F.blockSide * m + 9 * F.blockSide * m' + 50 * F.blockSide * ρ * mw := by
    obtain ⟨a₀, m₀, i₀, hcc⟩ := norm_contour_sub_le V hc hy hy' hh π
    let Face := fun x : Fin 4 → ℤ => x ∈ centredCube F.blockSide ∧ x i = halfSide F.blockSide
    have c2 := PatchPoints.norm_sub_le_in_cube (fun x => (v (blockPoint y x) i : ℍ[ℝ]))
      hR0 m₀ ha Face (by
        intro x k hx hx'
        have hki : k ≠ i := by
          rintro rfl
          have bad := hx'.2; simp [LatticeFractionalIntegration.basisVector, hx.2] at bad
        exact norm_sub_wall_neighbour_le V hc hy hy' hki hx.1 hx'.1 hx.2) (by
        refine @fun x hx => ⟨mem_centredCube.mpr fun k => ?_, ?_⟩
        · have := mem_centredCube.mp m₀ k; have := mem_centredCube.mp ha k
          have := hx k; omega
        · have := hx i
          omega)
    have t := norm_sub_le_norm_sub_add_norm_sub (pathHolonomyVariation (chartedField w V) v
      (refineSite y) (bondContour F.blockSide h π i)) (v (blockPoint y a₀) i : ℍ[ℝ]) (v (blockPoint y a) i)
    nlinarith
  have hmean := NearBlockMean.norm_mean_sub_const_le hc.oddSide (fun h π => pathHolonomyVariation
    (chartedField w V) v (refineSite y) (bondContour F.blockSide h π i)) (v (blockPoint y a) i : ℍ[ℝ]) hcl
  exact (norm_le_norm_add_norm_sub (bondContourVariation (chartedField w V) v (y, i))
    (v (blockPoint y a) i : ℍ[ℝ])).trans (add_le_add le_rfl hmean)
theorem sqNormOn_wallBonds_le (hc : FloorHypotheses S w v ρ) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) : sqNormOn (wallBonds S (y, i)) v ≤ ((centredCube F.blockSide).card : ℝ) *
      (5 * (‖bondContourVariation (chartedField w V) v (y, i)‖ ^ 2 +
      16 * (F.blockSide : ℝ) ^ 2 * curlSqOn S (chartedField w V) v y +
      324 * (F.blockSide : ℝ) ^ 4 * curlSqOn S (chartedField w V) v y +
      324 * (F.blockSide : ℝ) ^ 4 * curlSqOn S (chartedField w V) v (y + unitStep F.top i) +
      2500 * (F.blockSide : ℝ) ^ 2 * ρ ^ 2 * sqNormOn (wallBonds S (y, i)) v)) := by
  have he := curlSqOn_nonneg S (chartedField w V) v y
  have he' := curlSqOn_nonneg S (chartedField w V) v (y + unitStep F.top i)
  have hw := sqNormOn_nonneg (wallBonds S (y, i)) v
  have five (A B C D E : ℝ) : (A + (B + C + D + E)) ^ 2 ≤ 5 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 + E ^ 2) := by
    nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (A - D), sq_nonneg (A - E), sq_nonneg (B - C),
      sq_nonneg (B - D), sq_nonneg (B - E), sq_nonneg (C - D), sq_nonneg (C - E), sq_nonneg (D - E)]
  refine sqNormOn_le_of_image (centredCube F.blockSide) (fun a => (blockPoint y a, i))
    (by positivity) (fun b hb => ?_) (fun b hb => ?_)
  · obtain ⟨a, ha, _, e⟩ := exists_offset_of_mem_wallBonds hc hb; exact ⟨a, ha, e.symm⟩
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_wall_le V hc hy hy' hb :) 2
    refine (h.trans (five _ _ _ _ _)).trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt (curlSqOn_nonneg S (chartedField w V) v y), Real.sq_sqrt he', Real.sq_sqrt hw]; ring
theorem chordSqNorm_eq_split (hc : FloorHypotheses S w v ρ) : chordSqNorm S v =
    ∑ y ∈ S, sqNormOn (interiorChords S y) v + ∑ c ∈ innerBonds S F.top, sqNormOn (wallBonds S c) v := by
  have hsite : ∀ b ∈ chordBonds S, b.1 ∈ sitesOfCells S F.depth := fun b hb =>
    (ChartCoordinates.innerBonds_ends (mem_chordBonds_iff.1 hb).1).1
  have h1 : ∑ y ∈ S, sqNormOn (interiorChords S y) v =
      ∑ b ∈ (chordBonds S).filter (fun b => ¬ IsCrossingBond b), ‖(v b.1 b.2 : ℍ[ℝ])‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : F.Site F.depth × Fin 4 => enclosingCell b.1) (t := S)
      (fun b hb => LocalPartition.enclosingCell_mem hc.oddSide (hsite b (Finset.mem_filter.1 hb).1))]
    refine Finset.sum_congr rfl fun y _ => ?_; simp only [sqNormOn, interiorChords, Finset.filter_filter]
  have hwall (b) (hb : b ∈ (chordBonds S).filter (fun b => IsCrossingBond b)) :
      (enclosingCell b.1, b.2) ∈ innerBonds S F.top := by
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    obtain ⟨a, ha, e, h⟩ := chord_offset hc hb1 rfl
    have hcell := (isCrossingBond_offsetSite hc.admissible hc.oddSide (enclosingCell b.1) ha (h.1 hb2)).2
    rw [← e] at hcell
    have hy := LocalPartition.enclosingCell_mem hc.oddSide (hsite b hb1)
    have hy' := LocalPartition.enclosingCell_mem hc.oddSide (ChartCoordinates.innerBonds_ends (mem_chordBonds_iff.1 hb1).1).2
    rw [hcell] at hy'
    exact ChartCoordinates.mem_innerBonds (mem_sitesOfCells_top.2 hy) (mem_sitesOfCells_top.2 hy')
  have h2 : ∑ c ∈ innerBonds S F.top, sqNormOn (wallBonds S c) v =
      ∑ b ∈ (chordBonds S).filter (fun b => IsCrossingBond b), ‖(v b.1 b.2 : ℍ[ℝ])‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : F.Site F.depth × Fin 4 => (enclosingCell b.1, b.2))
      (t := innerBonds S F.top) hwall]
    refine Finset.sum_congr rfl fun c _ => ?_; simp only [sqNormOn, wallBonds, Finset.filter_filter]
  rw [h1, h2, add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
theorem sum_curlSqOn_eq (hc : FloorHypotheses S w v ρ) (X : F.GaugeField F.depth) :
    ∑ y ∈ S, curlSqOn S X v y = ∑ p ∈ innerPlaquettes S F.depth, ‖variationCurl X v p‖ ^ 2 := by
  have hm (p) (hp : p ∈ innerPlaquettes S F.depth) : enclosingCell p.1 ∈ S :=
    LocalPartition.enclosingCell_mem hc.oddSide (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : F.Site F.depth × Fin 4 × Fin 4 => enclosingCell p.1) hm]
  exact Finset.sum_congr rfl fun y _ => by simp only [curlSqOn]
def floorConstant (N L : ℝ) : ℝ := 336 * N * L ^ 2 + 12960 * N * L ^ 4 + 5 * N + 12500 * N * L ^ 2 + 1
theorem chordSqNorm_le_floor (hc : FloorHypotheses S w v ρ) : chordSqNorm S v ≤ floorConstant
    ((centredCube F.blockSide).card) F.blockSide * (∑ p ∈ innerPlaquettes S F.depth, ‖variationCurl
    (chartedField w V) v p‖ ^ 2 + ∑ c ∈ innerBonds S F.top, ‖bondContourVariation (chartedField w V) v c‖ ^ 2) +
    floorConstant ((centredCube F.blockSide).card) F.blockSide * ρ ^ 2 * chordSqNorm S v := by
  set N : ℝ := ((centredCube F.blockSide).card : ℝ) with hN
  set L : ℝ := (F.blockSide : ℝ) with hL
  have N0 : 0 ≤ N := by positivity
  set A := ∑ p ∈ innerPlaquettes S F.depth, ‖variationCurl (chartedField w V) v p‖ ^ 2 with hA
  set B := ∑ c ∈ innerBonds S F.top, ‖bondContourVariation (chartedField w V) v c‖ ^ 2 with hB
  set Qc := ∑ y ∈ S, sqNormOn (interiorChords S y) v with hQc
  set T := ∑ c ∈ innerBonds S F.top, sqNormOn (wallBonds S c) v with hT
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Q0 : 0 ≤ Qc := Finset.sum_nonneg fun _ _ => sqNormOn_nonneg _ _
  have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sqNormOn_nonneg _ _
  have hA' : ∑ y ∈ S, curlSqOn S (chartedField w V) v y = A := sum_curlSqOn_eq hc _
  have hsplit : chordSqNorm S v = Qc + T := chordSqNorm_eq_split hc
  have hQ : Qc ≤ 16 * N * L ^ 2 * A := by
    rw [← hA', Finset.mul_sum]; exact Finset.sum_le_sum fun y hy => sqNormOn_interiorChords_le V hc hy
  have hWall : T ≤ N * (5 * (B + 16 * L ^ 2 * (4 * A) + 324 * L ^ 4 * (4 * A) + 324 * L ^ 4 * (4 * A) +
      2500 * L ^ 2 * ρ ^ 2 * T)) := by
    obtain ⟨c1, c2⟩ := sum_top_bond_endpoints_le (S := S) (fun y => curlSqOn S (chartedField w V) v y)
      (fun _ => curlSqOn_nonneg _ _ _ _)
    rw [hA'] at c1 c2
    have wall := Finset.sum_le_sum (s := innerBonds S F.top) fun c hc' =>
      sqNormOn_wallBonds_le V hc (y := c.1) (i := c.2) (mem_sitesOfCells_top.1 (ChartOverTop.mem_innerBonds.1 hc').1)
        (mem_sitesOfCells_top.1 (ChartOverTop.mem_innerBonds.1 hc').2)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at wall; refine wall.trans ?_; gcongr
  set K := floorConstant N L with hK
  have t1 : 0 ≤ N * L ^ 2 := by positivity
  have t2 : 0 ≤ N * L ^ 4 := by positivity
  have k1 : 336 * N * L ^ 2 + 12960 * N * L ^ 4 ≤ K := by rw [hK, floorConstant]; linarith
  have k2 : 5 * N ≤ K := by rw [hK, floorConstant]; linarith
  have k3 : 12500 * N * L ^ 2 ≤ K := by rw [hK, floorConstant]; linarith
  have hk : 0 ≤ K := by rw [hK, floorConstant]; positivity
  have hkq : 0 ≤ K * ρ ^ 2 * Qc := by positivity
  rw [hsplit]
  linarith only [hWall, hQ, hkq, mul_le_mul_of_nonneg_right k1 A0, mul_le_mul_of_nonneg_right k2 B0,
    mul_le_mul_of_nonneg_right k3 (mul_nonneg (sq_nonneg ρ) T0)]
theorem floorConstant_pos {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) : 0 < floorConstant N L := by
  unfold floorConstant; positivity
end YangMills.Construction.BlockAverages.ChartFloor

set_option linter.unusedSectionVars false
namespace YangMills.Construction.BlockAverages.ChartFit
open scoped Nat
section Steps
variable {j : ℕ}
def bondOfStep (x : F.Site j) (st : PathStep) : F.Site j × Fin 4 :=
  if st.2 then (x, st.1) else (x - unitStep j st.1, st.1)
theorem re_imaginary (a : imaginaryQuaternions) : (a : ℍ[ℝ]).re = 0 := a.2
theorem norm_linkValueVariation (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (x : F.Site j)
    (st : PathStep) : ‖linkValueVariation X v x st‖ = ‖v (bondOfStep x st).1 (bondOfStep x st).2‖ := by
  rcases st with ⟨i, b⟩
  cases b
  · simp [linkValueVariation, bondOfStep, BlockLines.norm_adjointAction]
  · simp [linkValueVariation, bondOfStep]
theorem re_linkValueVariation (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (x : F.Site j)
    (st : PathStep) : (linkValueVariation X v x st).re = 0 := by
  rcases st with ⟨i, b⟩
  cases b
  · simp [linkValueVariation, PlaquetteLinearization.adjointAction_re, re_imaginary]
  · simp [linkValueVariation, re_imaginary]
end Steps
-- Chart
def baseChart (V : F.GaugeField F.top) : F.GaugeField F.depth := chartedField (fun _ _ => 0) V
open LatticePaths LatticeFractionalIntegration
-- Contours
private theorem baseChart_internal_path (hodd : Odd F.blockSide) (V : F.GaugeField F.top)
    {y : F.Cell} {x : F.Site F.depth} {l : List PathStep}
    (hp : GaugeFixing.PathWithin (ChartFloor.siteBlock y) x l) : pathHolonomy (baseChart V) x l = 1 := by
  refine (GaugeFixing.pathHolonomy_congr (X := baseChart V) (X' := fun _ _ => 1) (Q := ChartFloor.siteBlock y) ?_ l x hp).trans
    (ChartOverTop.pathHolonomy_one l x)
  rintro ⟨z, i⟩ hb; obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hb
  have h : ¬ IsCrossingBond (z, i) := fun hne => hne ((ChartFloor.enclosingCell_of_mem_siteBlock hodd hx').trans
      (ChartFloor.enclosingCell_of_mem_siteBlock hodd (Finset.mem_product.mp hx).1).symm)
  simp only [baseChart, chartedField, if_neg h, BlockAverages.expUnit_at_zero]
  split_ifs <;> rfl

theorem pathHolonomy_baseChart_contour_of_ne (hodd : Odd F.blockSide) (hne : ∀ (y : F.Cell) (i : Fin 4), y + unitStep F.top i ≠ y)
    (y : F.Cell) (V : F.GaugeField F.top)
    (i : Fin 4) {h : Lattice4} (π : Equiv.Perm (Fin 4)) (hh : h ∈ centredCube F.blockSide) :
    pathHolonomy (baseChart V) (refineSite y) (bondContour F.blockSide h π i) = V y i := by
  obtain ⟨a, ha, hi, l, l', he, p, hx, p'⟩ := ChartFloor.split_bondContour_at_face hodd y i hh π
  have hn : (unitStep F.top i : F.Cell) ≠ 0 := fun h0 => hne y i (by rw [h0, add_zero])
  have hc : IsCrossingBond (ChartOverTop.blockPoint y a, i) := (GaugeFixing.crossingBond_at_offset hodd y ha hn).2 hi
  rw [he, GaugeFixing.pathHolonomy_append, baseChart_internal_path hodd V p, one_mul, hx]
  simp only [pathHolonomy, baseChart_internal_path hodd V p', mul_one]
  simp only [linkValue, if_true, baseChart, chartedField, if_pos hc, BlockAverages.expUnit_at_zero,
    ChartOverTop.enclosingCell_blockPoint hodd y ha, one_mul]

theorem enclosingCell_along_contour (hodd : Odd F.blockSide) {y : F.Cell} {i : Fin 4} {x : F.Site F.depth}
    (hx : x ∈ LumpContours.sitesBelow F.depth y ∪ LumpContours.sitesBelow F.depth (y + unitStep F.top i)) :
    enclosingCell x = y ∨ enclosingCell x = y + unitStep F.top i := by
  simp only [GaugeFixing.sitesBelow_depth, Finset.mem_union] at hx
  change x ∈ ChartFloor.siteBlock y ∨ x ∈ ChartFloor.siteBlock (y + unitStep F.top i) at hx
  exact hx.imp (ChartFloor.enclosingCell_of_mem_siteBlock hodd) (ChartFloor.enclosingCell_of_mem_siteBlock hodd)
-- Bond
theorem bondContour_near (hodd : Odd F.blockSide) (hne : ∀ (y : F.Cell) (i : Fin 4), y + unitStep F.top i ≠ y)
    (V : F.GaugeField F.top) {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hw : ∀ b : F.Site F.depth × Fin 4, ¬ IsAxialTreeBond b → ‖w b.1 b.2‖ ≤ ρ)
    (y : F.Cell) (i : Fin 4) {h : Lattice4} (π : Equiv.Perm (Fin 4)) (hh : h ∈ centredCube F.blockSide) :
    ‖((pathHolonomy (chartedField w V) (refineSite y) (bondContour F.blockSide h π i) : UnitQuaternion) : ℍ[ℝ]) *
        (((V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 5 * F.blockSide * ρ := by
  have hb (x : F.Site F.depth) (k : Fin 4) :
      ‖((chartedField w V x k * (baseChart V x k)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ρ := by
    by_cases ht : IsAxialTreeBond (x, k)
    · simp [baseChart, chartedField, ht.1, ht, hρ]
    have he := (GaugeFixing.expUnit_dist_one_le _).trans (hw (x, k) ht)
    by_cases hc : IsCrossingBond (x, k) <;>
      simpa [baseChart, chartedField, hc, ht, BlockAverages.expUnit_at_zero] using he
  have hp := ChartOverTop.norm_sub_pathHolonomy_le (W := chartedField w V) (W' := baseChart V)
    (ε := ρ) (fun x k => by simpa only [GaugeFixing.norm_mul_inv_sub_one] using hb x k)
    (bondContour F.blockSide h π i) (BlockAverages.refineSite (j := F.depth) y)
  rw [pathHolonomy_baseChart_contour_of_ne hodd hne y V i π hh, ← GaugeFixing.norm_mul_inv_sub_one] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast length_bondContour_le π i hodd.pos hh) hρ)
end YangMills.Construction.BlockAverages.ChartFit
end
