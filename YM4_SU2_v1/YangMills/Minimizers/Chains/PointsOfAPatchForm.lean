import YangMills.Minimizers.Chains.BoundsOfTheReferenceProof
import YangMills.Minimizers.Chains.WeightsUpTheLevels
import YangMills.Lattice.Analysis.FiniteProductEstimates
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.PatchPoints
open YangMills.Construction.BlockAverages YangMills.Construction.GaugeMap YangMills.Construction.LatticeFractionalIntegration
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
def patchSiteSet (S : Finset F.Cell) (z : F.Cell) : Finset (F.Site 0) := (patchDomain S z).image (patchSite S z)
alias patchDomain_coord_bounds := _root_.YangMills.Construction.ReferenceBounds.patchDomain_coord_bounds
theorem patchSite_add_signed_basis (a : Lattice4) (i : Fin 4) :
    patchSite S z (a + basisVector i) = patchSite S z a + closedOrthant S z i • unitStep 0 i := funext fun k => by
  by_cases h : k = i <;> simp [patchSite, siteOfCoords, unitStep, basisVector, h] <;> ring
theorem patchSite_injOn (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) :
    Set.InjOn (patchSite S z) (patchDomain S z : Set Lattice4) := fun ⦃a⦄ ha ⦃b⦄ hb h => by
  rw [← patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds ha), h,
    patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds hb)]
theorem patchChart_mem_cell_patch (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {R : ℕ} (hR : R ≤ 30) (U : ℤ) (hU : (R : ℤ) + 1 ≤ U)
    {y : F.Cell} (hy : y ∈ cellBall S z R) {h : Lattice4} (hh : h ∈ centredCube (F.blockSide ^ F.top)) :
    patchChart S z (cellCentre 0 y + siteOfCoords 0 h) ∈
      (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-((R : ℤ) * cellSideLength F)) (U * cellSideLength F - 1)).filter
        fun x => ∃ a ∈ (cellBall S z R).image (fun y i => closedOrthant S z i * cellDisplacement z y i * cellSideLength F),
          ∀ i, a i ≤ x i := by
  have hN := (cellSideLength_pos (F := F) hodd.pos).le
  have hb := patchChart_cell_interval hamb hodd (S := S) (z := z) hR (Finset.mem_filter.1 hy).2 hh
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, ?_⟩
  · obtain ⟨ha, hlow, hhigh⟩ := hb i
    obtain ⟨h₁, h₂⟩ := abs_le.mp ha; have hl := mul_le_mul_of_nonneg_right h₁ hN
    have hu := mul_le_mul_of_nonneg_right (h₂.trans (show (R : ℤ) ≤ U - 1 by omega)) hN
    constructor <;> nlinarith only [hl, hu, hlow, hhigh]
  · exact ⟨_, Finset.mem_image_of_mem _ hy, fun i => (hb i).2.1⟩

theorem patchChart_mem_patchDomain (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {y : F.Cell} (hy : y ∈ S) (hd : cellSupDist z y ≤ 10) {h : Lattice4} (hh : h ∈ centredCube (F.blockSide ^ F.top)) :
    patchChart S z (cellCentre 0 y + siteOfCoords 0 h) ∈ patchDomain S z := by
  exact patchChart_mem_cell_patch hamb hodd (S := S) (z := z) (R := 10) (by decide) 21 (by decide)
    (Finset.mem_filter.2 ⟨hy, hd⟩) hh
theorem exists_cell_of_mem_patchDomain (hodd : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m)
    {a : Lattice4} (ha : a ∈ patchDomain S z) (r : ℕ) (hr : r ≤ 20) (h : ∀ i, -(r : ℤ) * cellSideLength F ≤
    a i ∧ a i < ((r : ℤ) + 1) * cellSideLength F) : ∃ (y : F.Cell) (h : Lattice4), y ∈ S ∧ cellSupDist y z ≤
    r ∧ h ∈ centredCube (F.blockSide ^ F.top) ∧ patchSite S z a = cellCentre 0 y + siteOfCoords 0 h := by
  obtain ⟨he, hcl⟩ := closedOrthant_spec (S := S) hreg hm z
  have hN := cellSideLength_pos (F := F) hodd.pos
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  obtain ⟨-, c, hc, hac⟩ := Finset.mem_filter.1 ha
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hy0S, hy0d⟩ := Finset.mem_filter.1 hy0
  set o : Lattice4 := fun i => closedOrthant S z i * cellDisplacement z y0 i with ho
  set v : Lattice4 := fun i => a i / cellSideLength F with hv
  have hvr (i) : cellSideLength F * v i ≤ a i ∧ a i < cellSideLength F * v i + cellSideLength F := by
    simp only [hv, mul_comm (cellSideLength F)]
    exact ⟨Int.ediv_mul_le _ hN.ne', by
      have := Int.lt_ediv_add_one_mul_self (a i) hN; rw [add_mul, one_mul] at this
      exact this⟩
  have hvo (i) : o i ≤ v i := (Int.le_ediv_iff_mul_le hN).2 (hac i : o i * cellSideLength F ≤ a i)
  have hvb (i) : |v i| ≤ r := by
    have hlt : v i < (r : ℤ) + 1 := Int.ediv_lt_of_lt_mul hN (h i).2
    exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hN).2 (h i).1, by omega⟩
  refine ⟨localCell S z v,
    fun i => closedOrthant S z i * (a i - (cellSideLength F - 1) / 2 - cellSideLength F * v i), ?_, ?_, ?_, ?_⟩
  · refine localCell_mem_of_le hcl (a := o) (by rwa [ho, localCell_signedOffset]) fun i => ?_
    have h₁ := (abs_le.mp (abs_signedOffset S hy0d i : |o i| ≤ (10 : ℕ))).1
    have h₂ := (abs_le.mp (hvb i)).2
    exact ⟨le_trans (by norm_num) h₁, hvo i, by omega⟩
  · refine BlockWeights.cellSupDist_add_siteOfCoords_le z _ fun i => ?_
    simpa only [abs_mul, abs_closedOrthant, one_mul] using hvb i
  · rw [mem_centredCube_iff]; intro i; have h2 := hvr i
    rcases he i with hs | hs <;> rw [hs] <;> constructor <;> omega
  · have e : patchSite S z a - cellCentre 0 (localCell S z v) =
        siteOfCoords 0 fun i => closedOrthant S z i * (a i - (cellSideLength F - 1) / 2 - cellSideLength F * v i) := funext fun i => by
      rw [patchSite_sub_cellCentre]; simp [siteOfCoords]
    rw [← e]; abel
theorem enclosingCell_patchSite (hodd : Odd F.blockSide) {m : ℕ}
    (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {a : Lattice4} (ha : a ∈ patchDomain S z) :
    patchSite S z a ∈ sitesOfCells S 0 ∧ cellSupDist (enclosingCell (patchSite S z a)) z ≤ 20 := by
  obtain ⟨y, h, hy, hd, hh, e⟩ := exists_cell_of_mem_patchDomain hodd hreg hm ha 20 (by decide)
    (fun i => by
      have := patchDomain_coord_bounds ha i
      have hN := cellSideLength_pos (F := F) hodd.pos; norm_num
      omega)
  rw [e, BlockLines.enclosingCell_cellCentre_add hodd y h (by simpa using hh)]
  exact ⟨mem_sitesOfCells.2 ⟨y, hy, h, by simpa using hh, rfl⟩, hd⟩
theorem patchChart_mem_patchDomain_of_near (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {z : F.Cell}
    {s : F.Site 0} (hs : s ∈ sitesOfCells S 0)
    (hd : cellSupDist (enclosingCell s) z ≤ 10) : patchChart S z s ∈ patchDomain S z := by
  obtain ⟨y, hy, h, hh, rfl⟩ := mem_sitesOfCells.1 hs
  rw [BlockLines.enclosingCell_cellCentre_add hodd y h hh, cellSupDist_symm] at hd
  exact patchChart_mem_patchDomain hamb hodd (S := S) (z := z) hy hd (by simpa using hh)
theorem patchSiteSet_subset (hodd : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) :
    patchSiteSet S z ⊆ sitesOfCells S 0 := fun {t} ht => by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht; exact (enclosingCell_patchSite hodd hreg hm hb).1
theorem natAbs_valMinAbs_intCast_le (n : ℕ) (d : ℤ) : ((d : ZMod n).valMinAbs).natAbs ≤ d.natAbs := by apply BlockWeights.natAbs_valMinAbs_intCast_le
theorem cellSupDist_enclosingCell_le_of_displacement (hodd : Odd F.blockSide) {j : ℕ}
    (x : F.Site j) (y : F.Cell) (B : ℕ) (h : ∀ i, |((x - cellCentre j y) i).valMinAbs| ≤
      (B : ℤ) * (F.blockSide : ℤ) ^ (F.top - j) + ((F.blockSide : ℤ) ^ (F.top - j) - 1) / 2) :
    cellSupDist (enclosingCell x) y ≤ B := by
  obtain ⟨u, hu, he⟩ := exists_offset_from_enclosingCell hodd x
  refine Finset.sup_le fun i _ => ?_
  have eq : cellCentre j (enclosingCell x) i - cellCentre j y i =
      (x - cellCentre j y) i + ((-u i : ℤ) : ZMod (F.period j i)) := by
    have hi := congrFun he i; simp only [Pi.add_apply, siteOfCoords] at hi
    rw [Pi.sub_apply, hi, Int.cast_neg]; abel
  have hd := BlockWeights.natAbs_valMinAbs_add_le_add ((x - cellCentre j y) i) ((-u i : ℤ) : ZMod (F.period j i))
  rw [← eq, natAbs_valMinAbs_cellCentre_sub hodd.pos] at hd
  have hd' := Int.ofNat_le.mpr (hd.trans (Nat.add_le_add_left (natAbs_valMinAbs_intCast_le _ _) _))
  rw [Int.natAbs_neg, Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at hd'
  have hu' := centredCube_mem_abs.1 hu i; push_cast at hu'
  have hi := h i; rw [Int.abs_eq_natAbs] at hi hu'
  by_contra! hbad; have hl : (B : ℤ) + 1 ≤ ((enclosingCell x i - y i).valMinAbs.natAbs : ℤ) := by omega
  have hp : (0 : ℤ) ≤ (F.blockSide : ℤ) ^ (F.top - j) := by positivity
  have hh := mul_le_mul_of_nonneg_left hl hp
  rw [mul_add, mul_one, mul_comm _ (B : ℤ)] at hh; omega

theorem cellSupDist_enclosingCell_offset_le (hodd : Odd F.blockSide) {j : ℕ} (y : F.Cell) (B : ℕ)
    {a : Lattice4} (ha : ∀ i, |a i| ≤ (B : ℤ) * (F.blockSide : ℤ) ^ (F.top - j) + ((F.blockSide : ℤ) ^ (F.top - j) - 1) / 2) :
    cellSupDist (enclosingCell (cellCentre j y + siteOfCoords j a)) y ≤ B := by
  refine cellSupDist_enclosingCell_le_of_displacement hodd _ y B fun i => ?_; rw [add_sub_cancel_left]
  have hi := BlockWeights.natAbs_valMinAbs_intCast_le (m := F.period j i) (a i)
  suffices hb : |((a i : ZMod (F.period j i)).valMinAbs)| ≤ |a i| from hb.trans (ha i)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hi

theorem cellSupDist_enclosingCell_shift_le (hodd : Odd F.blockSide) {j : ℕ} (y : F.Cell) {B : ℕ}
    {h g : Lattice4} (hh : h ∈ centredCube (F.blockSide ^ (F.top - j)))
    (hg : ∀ i, |g i| ≤ (B : ℤ) * (F.blockSide : ℤ) ^ (F.top - j)) :
    cellSupDist (enclosingCell (cellCentre j y + siteOfCoords j (h + g))) y ≤ B := by
  refine cellSupDist_enclosingCell_offset_le hodd y B fun i => ?_
  have hc := centredCube_mem_abs.mp hh i; push_cast at hc
  exact (abs_add_le (h i) (g i)).trans (by linarith [hg i])

theorem cellSupDist_enclosingCell_le (hodd : Odd F.blockSide) (x : F.Site 0) (y : F.Cell) (B : ℕ) (h : ∀ i,
    (((x - cellCentre 0 y) i).valMinAbs).natAbs ≤ B * F.blockSide ^ F.top) : cellSupDist (enclosingCell x) y ≤ B := by
  apply cellSupDist_enclosingCell_le_of_displacement hodd x y B; intro i
  have hn : (0 : ℤ) < (F.blockSide : ℤ) ^ F.top := pow_pos (by exact_mod_cast hodd.pos) _
  have hi : |((x - cellCentre 0 y) i).valMinAbs| ≤ (B : ℤ) * (F.blockSide : ℤ) ^ F.top := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h i
  simp only [Nat.sub_zero]; omega
theorem cellSupDist_le_one_of_cellCutoff (hodd : Odd F.blockSide) {x : F.Site 0} {y : F.Cell}
    (hb : cellCutoff x y ≠ 0) : cellSupDist (enclosingCell x) y ≤ 1 := by
  refine cellSupDist_enclosingCell_le hodd x y 1 fun i => ?_
  have h := (cellCutoff_displacement_lt hodd.pos hb i).le; rw [Int.abs_eq_natAbs, cellSideLength] at h
  rw [one_mul]; exact_mod_cast h
theorem abs_stepOffset_le (st : PathStep) (k : Fin 4) : |FlatPairing.stepDisplacement st k| ≤ 1 := by
  by_cases hk : k = st.1 <;> cases hb : st.2 <;> simp [FlatPairing.stepDisplacement, basisVector, hk, hb]
theorem cellSupDist_enclosingCell_step (hodd : Odd F.blockSide) {y : F.Cell} {h : Lattice4}
    (hh : h ∈ centredCube (F.blockSide ^ F.top)) (st : PathStep) :
    cellSupDist (enclosingCell (cellCentre 0 y + siteOfCoords 0 h + stepDisplacement 0 st)) y ≤ 1 := by
  rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, add_assoc, ← siteOfCoords_add]
  refine cellSupDist_enclosingCell_shift_le hodd y (h := h) (g := FlatPairing.stepDisplacement st) (by simpa using hh) fun i => ?_
  have hn : (0 : ℤ) < (F.blockSide : ℤ) ^ F.top := pow_pos (by exact_mod_cast hodd.pos) _
  simp only [Nat.cast_one, one_mul, Nat.sub_zero]; exact (abs_stepOffset_le st i).trans (by omega)

theorem abs_cell_quotient_le {N : ℕ} {b q o : Lattice4} {M : ℤ} (ho : o ∈ centredCube N) (he : ∀ i, b i = N * q i + o i)
    (hb : ∀ i, |b i| ≤ M * N) (i : Fin 4) : |q i| ≤ M := by
  have hsmall := centredCube_mem_abs.1 ho i
  have hpos : (0 : ℤ) < N := by have := abs_nonneg (o i); omega
  have hmul : (N : ℤ) * q i = b i - o i := by rw [he i, add_sub_cancel_right]
  have h := abs_sub (b i) (o i); rw [← hmul, abs_mul, abs_of_pos hpos] at h
  have hlt : (N : ℤ) * |q i| < N * (M + 1) := by
    have : |o i| < N := by omega
    linarith [hb i]
  have := lt_of_mul_lt_mul_left hlt hpos.le; omega
open LatticePaths
/-- A uniform step estimate costs at most the length of any admissible path. -/
theorem norm_sub_le_of_path {E : Type*} [NormedAddCommGroup E] (M : Lattice4 → E) {c R : ℝ} (hc : 0 ≤ c)
    {Good : Lattice4 → Prop} (step : ∀ v i, Good v → Good (v + basisVector i) → c * ‖M v - M (v + basisVector i)‖ ≤ R)
    {a : Lattice4} {l : List PathStep} (hl : AllAlong Good a l) : c * ‖M a - M (endpoint a l)‖ ≤ l.length * R := by
  induction l generalizing a with
  | nil => simp [endpoint]
  | cons st l ih =>
    let b := a + FlatPairing.stepDisplacement st; have hb : Good b := allAlong_head hl.2
    have h : c * ‖M a - M b‖ ≤ R := by
      rcases st with ⟨i, s⟩
      cases s
      · have e : b + basisVector i = a := by simp [b, FlatPairing.stepDisplacement, add_assoc]
        simpa only [norm_sub_rev, e] using step b i hb (e.symm ▸ hl.1)
      · exact step a i hl.1 hb
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (M a) (M b) _) hc).trans ?_
    rw [mul_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ R]
    exact add_le_add h (ih hl.2)

theorem norm_sub_le_in_cube {E : Type*} [NormedAddCommGroup E] (M : Lattice4 → E) {L : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {a b : Lattice4} (ha : a ∈ centredCube L) (hb : b ∈ centredCube L) (Good : Lattice4 → Prop)
    (step : ∀ v i, Good v → Good (v + basisVector i) → ‖M v - M (v + basisVector i)‖ ≤ R)
    (box : ∀ v, (∀ i, min (a i) (b i) ≤ v i ∧ v i ≤ max (a i) (b i)) → Good v) : ‖M a - M b‖ ≤ 4 * L * R := by
  obtain ⟨path, hend⟩ := axisPath_spec (b - a) 1
  have h := allAlong_add (w := a) path
  have e := endpoint_add 0 a (axisPath (b - a) 1); rw [zero_add, hend, sub_add_cancel] at e
  rw [zero_add] at h
  have walk : AllAlong Good a (axisPath (b - a) 1) := by
    refine allAlong_mono ?_ h; refine @fun v hv => box v fun i => ?_
    have := hv i; simp only [Pi.sub_apply] at this; omega
  have len : (axisPath (b - a) 1).length ≤ 4 * L := length_axisPath_le_of_bounds _ _ fun i => by
    have := (LatticePaths.mem_centredCube_iff _ _).mp ha i
    have := (LatticePaths.mem_centredCube_iff _ _).mp hb i
    simp only [Pi.sub_apply]; omega
  have out := norm_sub_le_of_path M (R := R) (Good := Good) zero_le_one
    (fun v i hv hv' => by rw [one_mul]; exact step v i hv hv') walk
  rw [one_mul, e] at out; exact out.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) hR)
end YangMills.Construction.PatchPoints

namespace YangMills.Construction.BlockAverages.AnalyticChart
variable {F : BlockFrame} {S : Finset F.Cell}
variable {F' : BlockFrame} {S' : Finset F'.Cell} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
  {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
theorem agreeOnBall_shift (hag : AgreeOnBall S V S' V' Y Y' r) {h : Fin 4 → ℤ} {r' : ℕ}
    (hr : ∀ i, |h i| + r' ≤ (r : ℤ)) :
    AgreeOnBall S V S' V' (Y + siteOfCoords F.top h) (Y' + siteOfCoords F'.top h) r' := by
  obtain ⟨hs, hs', hS, hV⟩ := hag
  have hrr : r' ≤ r := by
    have := hr 0
    have h0 := abs_nonneg (h 0); omega
  have shift {g : Fin 4 → ℤ} (hg : WithinRadius r' g) : WithinRadius r (h + g) := fun i =>
    (abs_add_le _ _).trans ((add_le_add le_rfl (hg i)).trans (hr i))
  refine ⟨fun i => (hs i).imp_right fun h1 => by omega, fun i => (hs' i).imp_right fun h1 => by omega, ?_, ?_⟩
  · intro g hg
    rw [add_assoc, add_assoc, ← siteOfCoords_add, ← siteOfCoords_add]; exact hS _ (shift hg)
  · intro b hb; rw [add_assoc, add_assoc, ← siteOfCoords_add, ← siteOfCoords_add]
    exact hV (h + b.1, b.2) ⟨shift hb.1, by simpa only [add_assoc] using shift hb.2⟩
theorem displacement_of_withinRadius (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i)
    (Y : F.Cell) {h : Fin 4 → ℤ} (hh : WithinRadius r h) :
    cellDisplacement Y (Y + siteOfCoords F.top h) = h := funext fun i => by
  simp only [cellDisplacement, add_sub_cancel_left, siteOfCoords]
  exact valMinAbs_of_small_top_offset hs i (by linarith [hh i])

theorem sum_eq_by_offsets {E : Type} [AddCommMonoid E] {d : ℕ} (hd : d ≤ r)
    (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) (hs' : ∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i)
    (hS : ∀ o, WithinRadius d o → (Y + siteOfCoords F.top o ∈ S ↔ Y' + siteOfCoords F'.top o ∈ S'))
    (f : F.Cell → E) (f' : F'.Cell → E) (hf : ∀ y ∈ S, ¬ cellSupDist y Y ≤ d → f y = 0)
    (hf' : ∀ y ∈ S', ¬ cellSupDist y Y' ≤ d → f' y = 0) (he : ∀ o, WithinRadius d o → Y + siteOfCoords F.top o ∈ S →
      f (Y + siteOfCoords F.top o) = f' (Y' + siteOfCoords F'.top o)) :
    ∑ y ∈ S, f y = ∑ y ∈ S', f' y := by
  let O := (centredCube (2 * d + 1)).filter (fun o => Y + siteOfCoords F.top o ∈ S)
  have mem (o) : o ∈ O ↔ WithinRadius d o ∧ Y + siteOfCoords F.top o ∈ S := by
    simp only [O, Finset.mem_filter, centredCube_mem_of_side_eq (r := d) rfl, WithinRadius]
  have reindex {G : BlockFrame} {T : Finset G.Cell} {Z : G.Cell} (hG : ∀ i, G.extent i = 0 ∨ 2 * r + 2 < G.extent i)
    (hm : ∀ o, o ∈ O ↔ WithinRadius d o ∧ Z + siteOfCoords G.top o ∈ T) (g : G.Cell → E)
    (hg : ∀ y ∈ T, ¬ cellSupDist y Z ≤ d → g y = 0) : ∑ y ∈ T, g y = ∑ o ∈ O, g (Z + siteOfCoords G.top o) := by
    symm
    have inv (o) (ho : o ∈ O) : cellDisplacement Z (Z + siteOfCoords G.top o) = o :=
      displacement_of_withinRadius hG Z fun i => (((hm o).1 ho).1 i).trans (by exact_mod_cast hd)
    refine Finset.sum_of_injOn (fun o => Z + siteOfCoords G.top o) ?_ (fun o ho => ((hm o).1 ho).2) ?_ (fun _ _ => rfl)
    · exact @fun o ho p hp h => (inv o ho).symm.trans ((congrArg (cellDisplacement Z) h).trans (inv p hp))
    · intro y hy hn; apply hg y hy; intro hnear
      have e := (PatchPoints.eq_add_siteOfCoords_cellDisplacement Z y).symm
      refine hn ⟨cellDisplacement Z y, (hm _).2 ⟨fun i => ?_, e.symm ▸ hy⟩, e⟩
      rw [cellDisplacement, Pi.sub_apply, Int.abs_eq_natAbs]
      exact_mod_cast (PatchPoints.natAbs_valMinAbs_le_cellSupDist y Z i).trans hnear
  rw [reindex hs mem f hf, reindex hs' (fun o => (mem o).trans (and_congr_right (hS o))) f' hf']
  exact Finset.sum_congr rfl fun o ho => he o ((mem o).1 ho).1 ((mem o).1 ho).2
end YangMills.Construction.BlockAverages.AnalyticChart

namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def cellSites (S : Finset F.Cell) (z : F.Cell) : Finset (F.Site 0) :=
  (sitesOfCells S 0).filter fun x => enclosingCell x = z
section
open PatchPoints LatticeFractionalIntegration
variable {S : Finset F.Cell}
theorem mem_cellSites_iff_exists (hodd : Odd F.blockSide) {y : F.Cell} {x : F.Site 0} (hx : x ∈ cellSites S y) :
    y ∈ S ∧ ∃ h ∈ centredCube (F.blockSide ^ F.top), x = cellCentre 0 y + siteOfCoords 0 h := by
  obtain ⟨hs, hc⟩ := Finset.mem_filter.1 hx; rw [← hc]
  exact ⟨BlockLines.enclosingCell_mem hodd hs, by simpa using exists_offset_from_enclosingCell hodd x⟩
theorem mem_cellSites_of_centredCube (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S) {h : Lattice4}
    (hh : h ∈ centredCube (F.blockSide ^ F.top)) : cellCentre 0 y + siteOfCoords 0 h ∈ cellSites S y :=
  Finset.mem_filter.2 ⟨mem_sitesOfCells.2 ⟨y, hy, h, by simpa using hh, rfl⟩,
    LocalPartition.enclosingCell_cellCentre_add hodd y h (by simpa using hh)⟩
theorem mem_cellBall_of_step (hodd : Odd F.blockSide) {z : F.Cell} {s : F.Site 0} {st : PathStep}
    (hs : s ∈ cellSites S z) (hs' : s + stepDisplacement 0 st ∈ sitesOfCells S 0) :
    enclosingCell (s + stepDisplacement 0 st) ∈ cellBall S z 1 := by
  obtain ⟨_, g, hg, rfl⟩ := mem_cellSites_iff_exists hodd hs
  refine Finset.mem_filter.2 ⟨BlockLines.enclosingCell_mem hodd hs', ?_⟩
  simpa only [cellSupDist_symm] using cellSupDist_enclosingCell_step hodd hg st
end
def weightedLpNormOnCell (q : ℝ) (S : Finset F.Cell) (w f : F.Site 0 → ℝ) (z : F.Cell) : ℝ :=
  (∑ x ∈ cellSites S z, |w x * f x| ^ q) ^ (1 / q)
def restrictToPatch (S : Finset F.Cell) (z : F.Cell) (f : F.Site 0 → ℝ) : F.Site 0 → ℝ :=
  fun s => if s ∈ PatchPoints.patchSiteSet S z then f s else 0
def patchCubicKernel (S : Finset F.Cell) (z : F.Cell) (f : F.Site 0 → ℝ) : F.Site 0 → ℝ :=
  fun s => if s ∈ PatchPoints.patchSiteSet S z then
    ∑ t ∈ PatchPoints.patchSiteSet S z,
      LatticeFractionalIntegration.cubicKernel (GaugeMap.patchChart S z s - GaugeMap.patchChart S z t) * f t
    else 0
structure IsCellSeminorm (S : Finset F.Cell) (M : (F.Site 0 → ℝ) → F.Cell → ℝ) : Prop where
  nonneg : ∀ f z, 0 ≤ M f z
  mono_abs : ∀ f g z, (∀ x ∈ cellSites S z, |f x| ≤ |g x|) → M f z ≤ M g z
  add_le : ∀ f g z, M (fun x => f x + g x) z ≤ M f z + M g z
  smul : ∀ (c : ℝ) f z, M (fun x => c * f x) z = |c| * M f z
theorem rpow_sum_le_sum_rpow_of_le_one {ι : Type} (t : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ t, 0 ≤ a i) {r : ℝ}
    (h0 : 0 < r) (h1 : r ≤ 1) : (∑ i ∈ t, a i) ^ r ≤ ∑ i ∈ t, a i ^ r := Real.rpow_sum_le_sum_rpow t ha h0 h1
theorem weightedLpNormOnCell_isCellSeminorm {q : ℝ} (hq : 1 ≤ q) (S : Finset F.Cell) (w : F.Site 0 → ℝ) :
    IsCellSeminorm S (weightedLpNormOnCell q S w) := by
  have hq0 : 0 < q := by linarith
  have hiq : 0 ≤ 1 / q := by positivity
  refine ⟨fun f z => ?_, fun f g z h => ?_, fun f g z => ?_, fun c f z => ?_⟩
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  · refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ hiq
    refine Finset.sum_le_sum fun x hx => Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
  · simp only [weightedLpNormOnCell, mul_add]; exact Real.Lp_add_le _ _ _ hq
  · simp only [weightedLpNormOnCell]
    have e (x) : |w x * (c * f x)| ^ q = |c| ^ q * |w x * f x| ^ q := by
      rw [show w x * (c * f x) = c * (w x * f x) by ring, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp only [e, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    rw [show q * (1 / q) = 1 by field_simp, Real.rpow_one]
theorem IsCellSeminorm.add {S : Finset F.Cell} {M M' : (F.Site 0 → ℝ) → F.Cell → ℝ} (h : IsCellSeminorm S M)
    (h' : IsCellSeminorm S M') : IsCellSeminorm S (fun f z => M f z + M' f z) := by
  refine ⟨fun f z => add_nonneg (h.nonneg f z) (h'.nonneg f z),
    fun f g z hfg => add_le_add (h.mono_abs f g z hfg) (h'.mono_abs f g z hfg), fun f g z => ?_, fun c f z => ?_⟩
  · exact (add_le_add (h.add_le f g z) (h'.add_le f g z)).trans_eq (add_add_add_comm _ _ _ _)
  · simp only [h.smul, h'.smul, mul_add]
theorem IsCellSeminorm.sum_le {S : Finset F.Cell} {M : (F.Site 0 → ℝ) → F.Cell → ℝ} (h : IsCellSeminorm S M)
    {ι : Type} (t : Finset ι) (f : ι → F.Site 0 → ℝ) (z : F.Cell) :
    M (fun x => ∑ i ∈ t, f i x) z ≤ ∑ i ∈ t, M (f i) z := by
  have hzero : M 0 z = 0 := by simpa only [zero_mul, abs_zero] using! h.smul 0 (fun _ => 0) z
  simpa only [← Finset.sum_apply] using Finset.le_sum_of_subadditive (fun g => M g z)
    hzero.le (fun f g => h.add_le f g z) t f
theorem lpNorm_le_card_rpow_mul_lpNorm {ι : Type} (t : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {Q P : ℝ}
    (hQ : 0 < Q) (hQP : Q < P) :
    (∑ i ∈ t, a i ^ Q) ^ (1 / Q) ≤ (t.card : ℝ) ^ (1 / Q - 1 / P) * (∑ i ∈ t, a i ^ P) ^ (1 / P) := by
  have hP : 0 < P := hQ.trans hQP
  set p : ℝ := P / Q with hp
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ hQ]; linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have h1 := Real.inner_le_Lp_mul_Lq t (fun i => a i ^ Q) (fun _ => (1 : ℝ)) hpq
  simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h1
  have e1 (i) : |a i ^ Q| ^ p = a i ^ P := by
    rw [abs_of_nonneg (Real.rpow_nonneg (ha i) _), ← Real.rpow_mul (ha i), hp, mul_div_cancel₀ _ hQ.ne']
  simp only [e1] at h1
  have hS : 0 ≤ ∑ i ∈ t, a i ^ P := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hS0 : 0 ≤ ∑ i ∈ t, a i ^ Q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hn : (0 : ℝ) ≤ t.card := by positivity
  have hiQ : 0 ≤ 1 / Q := by positivity
  refine (Real.rpow_le_rpow hS0 (by simpa using h1) hiQ).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS, ← Real.rpow_mul hn, mul_comm]
  have e2 : p⁻¹ * (1 / Q) = 1 / P := by rw [hp]; field_simp
  suffices e3 : (p - 1) / p * (1 / Q) = 1 / Q - 1 / P by rw [e2, e3]
  · rw [hp]; field_simp

def patchFrameTransition (S : Finset F.Cell) (V : F.GaugeField F.top) (z z' : F.Cell) (x : F.Site 0) :
    UnitQuaternion := (GaugeMap.frameChange S V z' x)⁻¹ * GaugeMap.frameChange S V z x

structure CellNormFamily (S : Finset F.Cell) (N₀ N₁ N₂ : (F.Site 0 → ℝ) → F.Cell → ℝ) (σ : F.Cell → ℝ) (C : ℝ) :
    Prop where
  isSeminorm_base : IsCellSeminorm S N₀
  isSeminorm_target : IsCellSeminorm S N₁
  isSeminorm_source : IsCellSeminorm S N₂
  base_le_target : ∀ f z, N₀ f z ≤ N₁ f z
  source_le : ∀ f z, N₂ f z ≤ C * (GaugeMap.cellSideLength F : ℝ) * N₀ f z
  kernel_le : ∀ z ∈ S, ∀ f y, N₁ (patchCubicKernel S z f) y ≤ C * ∑ x ∈ cellBall S z 20, N₂ (restrictToPatch S z f) x
  const_le : ∀ z, N₁ (fun _ => 1) z ≤ C * (GaugeMap.cellSideLength F : ℝ) * σ z
  mean_le : ∀ f z, σ z * ∑ x ∈ cellSites S z, f x ≤ C * (GaugeMap.cellSideLength F : ℝ) ^ 3 * N₀ f z
  scale_pos : ∀ z, 0 < σ z
  scale_le_of_near : ∀ y z, cellSupDist y z ≤ 22 → σ y ≤ C * σ z
  target_shift_le : ∀ (e : PathStep) f z, (∀ x, x ∉ sitesOfCells S 0 → f x = 0) →
    N₁ (fun x => f (x + stepDisplacement 0 e)) z ≤ C * ∑ y ∈ cellBall S z 1, N₁ f y
def cellKernelBoundsStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), Odd F.blockSide → IsAdmissibleAmbient F →
    1024 ≤ m → IsOrthantRegular S m → ∀ (φ : F.Cell → ℝ) (θ δ : ℝ) (p : F.Site 0), |θ| ≤ 1 / 8 → |δ| ≤ 1 / 8 →
      (∀ y y', |φ y - φ y'| ≤ |δ| * cellSupDist y y') →
      CellNormFamily S (weightedLpNormOnCell 4 S (classWeight F φ θ p 0))
        (fun f z => weightedLpNormOnCell 4 S (classWeight F φ θ p 0) f z +
          weightedLpNormOnCell 2 S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x) f z)
        (weightedLpNormOnCell 2 S (classWeight F φ θ p 0)) (fun z => Real.exp (φ z)) C
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BondShares
open BlockAverages GaugeMap PatchPoints LatticeFractionalIntegration FiniteDifferences
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
theorem closedOrthant_displacement_le_of_dist
    (hL : 0 < F.blockSide) {radius : ℕ} {y : F.Cell} (hd : cellSupDist z y ≤ radius) (i : Fin 4) :
    closedOrthant S z i * cellDisplacement z y i * cellSideLength F ≤ radius * cellSideLength F := by
  exact mul_le_mul_of_nonneg_right (abs_le.mp (abs_signedOffset S hd i)).2 (cellSideLength_pos (F := F) hL).le
theorem patchDomain_isFilledToward_of_corners (hne : (patchCorners S z).Nonempty) (hL : 0 < F.blockSide) :
    IsFilledToward (9 * (cellSideLength F).toNat) (fun _ => 12 * cellSideLength F) (patchDomain S z) := by
  have hN := cellSideLength_pos (F := F) hL
  apply isFilledToward_of_upperCorners (9 * (cellSideLength F).toNat) (12 * cellSideLength F)
    (fun _ => -(10 * cellSideLength F)) (21 * cellSideLength F - 1) (patchCorners S z)
  · exact hne
  · intro a ha i; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have hdist : cellSupDist z y ≤ 10 := (Finset.mem_filter.mp hy).2
    exact (closedOrthant_displacement_le_of_dist (S := S) (z := z) hL hdist i).trans (by norm_num <;> omega)
  all_goals intros; omega
theorem patchDomain_isFilledToward (hz : z ∈ S) (hL : 0 < F.blockSide) :
    IsFilledToward (9 * (cellSideLength F).toNat) (fun _ => 12 * cellSideLength F) (patchDomain S z) := by
  refine patchDomain_isFilledToward_of_corners ?_ (S := S) (z := z) hL
  exact ⟨_, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, by simp [cellSupDist]⟩, rfl⟩⟩
theorem mem_patchDomain_of_mem_cellOffsets (hz : z ∈ S) (hL : 0 < F.blockSide) {x : Lattice4}
    (hx : x ∈ cellOffsets F) : x ∈ patchDomain S z := by
  have hN := cellSideLength_pos (F := F) hL
  have hxi := fun i => Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
  have hself : (fun i => closedOrthant S z i * cellDisplacement z z i * cellSideLength F) ∈ patchCorners S z :=
    Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, by simp [cellSupDist]⟩, rfl⟩
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ⟨_, hself, fun i => ?_⟩⟩
  · have := hxi i; rw [Finset.mem_Icc]
    constructor <;> omega
  · have := hxi i; simp only [cellDisplacement, sub_self]
    simp; omega
noncomputable def weightConstant : ℝ := 2 * cutoffBound * (1 + 625)
theorem sum_patchSiteSet_eq (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (g : F.Site 0 → ℝ) : ∑ t ∈ patchSiteSet S z, g t = ∑ a ∈ patchDomain S z, g (patchSite S z a) := by
  exact Finset.sum_image (patchSite_injOn hamb hodd (S := S) (z := z))
theorem patchCubicKernel_patchSite_eq (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (f : F.Site 0 → ℝ) {a : Lattice4} (ha : a ∈ patchDomain S z) : patchCubicKernel S z f (patchSite S z a) =
      ∑ b ∈ patchDomain S z, cubicKernel (a - b) * f (patchSite S z b) := by
  have hs : patchSite S z a ∈ patchSiteSet S z := Finset.mem_image_of_mem _ ha
  simp only [patchCubicKernel, if_pos hs]
  rw [sum_patchSiteSet_eq hamb hodd (S := S) (z := z)]; refine Finset.sum_congr rfl fun b hb => ?_
  rw [patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds ha),
    patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds hb)]
end YangMills.Construction.BondShares
end
