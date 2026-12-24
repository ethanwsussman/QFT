import YangMills.Minimizers.Chains.EvaluationsOfAChain
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.PatchPoints
open BlockAverages GaugeMap LatticeFractionalIntegration
variable {S : Finset F.Cell} {z : F.Cell}
theorem cellSupDist_symm (y y' : F.Cell) : cellSupDist y y' = cellSupDist y' y := by apply BlockLines.cellSupDist_comm
theorem natAbs_valMinAbs_le_cellSupDist (y y' : F.Cell) (i : Fin 4) : ((y i - y' i).valMinAbs).natAbs ≤
    cellSupDist y y' := Finset.le_sup (f := fun i => ((y i - y' i).valMinAbs).natAbs) (Finset.mem_univ i)
theorem mem_centredCube_iff (h : Lattice4) : h ∈ centredCube (F.blockSide ^ F.top) ↔
      ∀ i, -((cellSideLength F - 1) / 2) ≤ h i ∧ h i ≤ (cellSideLength F - 1) / 2 := by
  simp only [LatticePaths.mem_centredCube_iff, Nat.cast_pow, cellSideLength]
theorem abs_signedOffset (S : Finset F.Cell) {r : ℕ} {y : F.Cell} (hd : cellSupDist z y ≤ r) (i : Fin 4) :
    |closedOrthant S z i * cellDisplacement z y i| ≤ r := by
  rw [abs_mul, abs_closedOrthant, one_mul, Int.abs_eq_natAbs]
  rw [cellSupDist_symm] at hd; exact_mod_cast (natAbs_valMinAbs_le_cellSupDist y z i).trans hd

theorem patchChart_cell_interval (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {R : ℕ} (hR : R ≤ 30) {y : F.Cell} (hd : cellSupDist z y ≤ R) {h : Lattice4}
    (hh : h ∈ centredCube (F.blockSide ^ F.top)) (i : Fin 4) :
    let a := closedOrthant S z i * cellDisplacement z y i
    let x := patchChart S z (cellCentre 0 y + siteOfCoords 0 h) i
    |a| ≤ (R : ℤ) ∧ a * cellSideLength F ≤ x ∧ x ≤ a * cellSideLength F + (cellSideLength F - 1) := by
  have hN := cellSideLength_pos (F := F) hodd.pos
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  have ha := abs_signedOffset S hd i
  have hi := (mem_centredCube_iff h).1 hh i
  have center := patchChart_cellCentre hodd.pos S z y i
  have hb : |closedOrthant S z i * cellDisplacement z y i * cellSideLength F| ≤ 30 * cellSideLength F := by
    rw [abs_mul, abs_of_pos hN]; exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hR)) hN.le
  have := abs_le.1 hb
  have eq := patchChart_shift hamb hodd (S := S) (z := z) (s := cellCentre 0 y) (t := cellCentre 0 y + siteOfCoords 0 h)
    (u := h i) i (by constructor <;> omega) (by rw [abs_le]; omega) rfl
  dsimp only
  refine ⟨ha, ?_⟩; rw [eq, center]
  rcases closedOrthant_signs S z i with hs | hs <;> rw [hs] <;> constructor <;> omega

end YangMills.Construction.PatchPoints

namespace YangMills.Construction.ReferenceBounds
open YangMills.Construction.BlockAverages YangMills.Construction.LatticePaths YangMills.Construction.LatticeFractionalIntegration YangMills.Construction.FiniteDifferences
section Averages
variable {L : ℕ}
def averagingWeight (L : ℕ) : ℝ := 1 / (24 * (L : ℝ) ^ 4)
theorem card_perm_fin_four : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
variable (hodd : Odd L) {Dd : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion}
def weightedContourAverage (L : ℕ) (Dd : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion) : ℍ[ℝ] :=
  averagingWeight L • ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4), ((Dd h π : UnitQuaternion) : ℍ[ℝ])
include hodd in
theorem re_weightedContourAverage_ge {e : ℝ} (he : ∀ h ∈ centredCube L, ∀ π,
    ‖((Dd h π : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ e) : 1 - e ^ 2 / 2 ≤ (weightedContourAverage L Dd).re := by
  let reMap : ℍ[ℝ] →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ _ _ _
  have hre : (weightedContourAverage L Dd).re = NearBlockMean.cubePermMean L
    (fun h π => ((Dd h π : UnitQuaternion) : ℍ[ℝ]).re) := NearBlockMean.map_cubePermMean L reMap _
  rw [hre, ← NearBlockMean.mean_const hodd (1 - e ^ 2 / 2)]
  refine NearBlockMean.cubePermMean_mono fun h hh π => ?_
  linarith only [BlockAverages.norm_unitQuaternion_sub_one_sq (Dd h π), pow_le_pow_left₀ (norm_nonneg _) (he h hh π) 2]
theorem pureComponent_weightedContourAverage : pureComponent (weightedContourAverage L Dd) = averagingWeight L •
    ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4), pureComponent ((Dd h π : UnitQuaternion) : ℍ[ℝ]) := by
  simp only [weightedContourAverage, pureComponent_smul, pureComponent_sum]
theorem norm_polarUnit_sub_one_le_of_half_le_re {q : ℍ[ℝ]} (h : 1 / 2 ≤ q.re) :
    ‖((polarUnit q : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 4 * ‖pureComponent q‖ := by
  have hq : 1 / 2 ≤ ‖q‖ := h.trans (quaternion_re_le_norm q)
  have h0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hq)
  refine (norm_polarUnit_sub_one_le (by linarith) h0).trans ?_
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [norm_nonneg (pureComponent q)])
end Averages
-- Factoring
theorem contourAverage_polarUnit_factor {j : ℕ} {X : F.GaugeField j} (c' : F.Site (j + 1) × Fin 4)
    (hodd : Odd F.blockSide) {g0 g1 Q : UnitQuaternion}
    {Dd : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion} {e e' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (he : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖((Dd h π : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ e)
    (hpure : ‖averagingWeight F.blockSide • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
      pureComponent ((Dd h π : UnitQuaternion) : ℍ[ℝ])‖ ≤ e')
    (hol : ∀ h ∈ centredCube F.blockSide, ∀ π,
      pathHolonomy X (refineSite c'.1) (bondContour F.blockSide h π c'.2) = g0 * Dd h π * Q * g1⁻¹) :
    ∃ w : UnitQuaternion, polarUnit (contourAverage X c') = g0 * w * Q * g1⁻¹ ∧ ‖(w : ℍ[ℝ]) - 1‖ ≤ 4 * e' := by
  set M := weightedContourAverage F.blockSide Dd with hM
  have hre : 1 - e ^ 2 / 2 ≤ M.re := re_weightedContourAverage_ge hodd he
  have hre2 : 1 / 2 ≤ M.re := by nlinarith only [hre, he0, he1]
  have hM0 : M ≠ 0 := fun h0 => by rw [h0] at hre2; norm_num at hre2
  have e1 : contourAverage X c' = (g0 : ℍ[ℝ]) * M * (Q : ℍ[ℝ]) * ((g1⁻¹ : UnitQuaternion) : ℍ[ℝ]) := by
    simp only [contourAverage, hM, weightedContourAverage, averagingWeight, mul_smul_comm,
      smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine congrArg (fun t : ℍ[ℝ] => averagingWeight F.blockSide • t) ?_
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun π _ => ?_
    simp only [hol h hh π, Submonoid.coe_mul]
  have hg0 := coe_unitQuaternion_ne_zero g0; have hQ := coe_unitQuaternion_ne_zero Q
  have hg1 := coe_unitQuaternion_ne_zero g1⁻¹; refine ⟨polarUnit M, ?_, ?_⟩
  · rw [e1, polarUnit_mul (mul_ne_zero (mul_ne_zero hg0 hM0) hQ) hg1, polarUnit_mul (mul_ne_zero hg0 hM0) hQ,
      polarUnit_mul hg0 hM0, BlockLines.polarUnit_coe, BlockLines.polarUnit_coe, BlockLines.polarUnit_coe]
  · refine (norm_polarUnit_sub_one_le_of_half_le_re hre2).trans ?_
    rw [hM, pureComponent_weightedContourAverage]; linarith

theorem contourAverage_deficit {j : ℕ} (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    (hodd : Odd F.blockSide) (u : UnitQuaternion) {e : ℝ} (h : ∀ h ∈ centredCube F.blockSide, ∀ π : Equiv.Perm (Fin 4),
      unitDeviation (pathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) * u) ≤ e) :
    0 ≤ 1 - ‖contourAverage X c‖ ∧ 1 - ‖contourAverage X c‖ ≤ e ^ 2 / 2 := by
  let D := fun h π => pathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) * u
  have hre := re_weightedContourAverage_ge (Dd := D) hodd h
  have hm : weightedContourAverage F.blockSide D = contourAverage X c * (u : ℍ[ℝ]) := by
    simp only [weightedContourAverage, averagingWeight, D, Submonoid.coe_mul, contourAverage,
      smul_mul_assoc, Finset.sum_mul]
  have hn := hre.trans (quaternion_re_le_norm _); rw [hm, norm_mul, norm_coe_unitQuaternion, mul_one] at hn
  exact ⟨sub_nonneg.mpr (NearBlockMean.norm_contour_le hodd X c), sub_le_comm.mp hn⟩
section Charts
variable {S : Finset F.Cell} {z : F.Cell}
def chartSite (S : Finset F.Cell) (z : F.Cell) (j : ℕ) (x0 a : Lattice4) : Lattice4 :=
  fun i => (F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i) + x0 i
theorem patchSite_chartSite (j : ℕ) (x0 a : Lattice4) : GaugeMap.patchSite S z (chartSite S z j x0 a) =
      GaugeMap.patchSite S z x0 + siteOfCoords 0 (fun i => (F.blockSide : ℤ) ^ j * a i) := by
  unfold GaugeMap.patchSite; rw [add_assoc, ← siteOfCoords_add]
  congr 2; funext i; simp only [chartSite, Pi.add_apply]
  linear_combination ((F.blockSide : ℤ) ^ j * a i) * (closedOrthant_mul_self (S := S) (z := z) i)
theorem baseSite_chartSite {j : ℕ} (hj : j ≤ F.top) {w0 : F.Site j} {x0 : Lattice4}
    (hw : baseSite w0 = GaugeMap.patchSite S z x0) (a : Lattice4) :
    baseSite (w0 + siteOfCoords j a) = GaugeMap.patchSite S z (chartSite S z j x0 a) := by
  rw [baseSite_add j hj, hw, patchSite_chartSite]
def chartScaleHom (S : Finset F.Cell) (z : F.Cell) (j : ℕ) : Lattice4 →+ Lattice4 :=
  AddMonoidHom.mk' (fun a i => (F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i)) (fun a b => funext fun i => by
    simp only [Pi.add_apply]
    ring)
theorem inv_cellSideLength_mul_pow (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) :
    1 / (GaugeMap.cellSideLength F : ℝ) * (F.blockSide : ℝ) ^ j = levelScale F j := by
  have hc : (GaugeMap.cellSideLength F : ℝ) = (F.blockSide : ℝ) ^ F.top := by simp [GaugeMap.cellSideLength]
  have e : F.top = (F.top - j) + j := by omega
  unfold levelScale; rw [hc]
  nth_rewrite 1 [e]
  rw [pow_add, one_div_pow]; field_simp
theorem zero_le_levelScale (j : ℕ) : 0 ≤ levelScale F j := by unfold levelScale; positivity
theorem supNorm_chartScaleHom_le (j : ℕ) (a : Lattice4) :
    (supNorm (chartScaleHom S z j a) : ℝ) ≤ (F.blockSide : ℝ) ^ j * supNorm a := by
  suffices supNorm (chartScaleHom S z j a) ≤ F.blockSide ^ j * supNorm a by exact_mod_cast this
  · rw [supNorm_le_iff]; intro i
    show ((F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i)).natAbs ≤ _; rw [Int.natAbs_mul, Int.natAbs_mul]
    have h1 : (closedOrthant S z i).natAbs = 1 := by
      rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> rfl
    rw [h1, one_mul]
    have h2 : ((F.blockSide : ℤ) ^ j).natAbs = F.blockSide ^ j := by simp [Int.natAbs_pow]
    exact h2.symm ▸ Nat.mul_le_mul_left _ (natAbs_le_supNorm a i)
theorem finiteDiffBound_chartSite (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) {x0 : Lattice4}
    {D : Set Lattice4} {W : Type} [NormedAddCommGroup W] {Bf : ℝ} {f : Lattice4 × Lattice4 → W} (hB : 0 ≤ Bf)
    (h : FiniteDiffBound (FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ))) 3 (D ×ˢ D) Bf f) :
    FiniteDiffBound (FlatPairing.scaledPairNorm (levelScale F j)) 3
      ({a | chartSite S z j x0 a ∈ D} ×ˢ {a | chartSite S z j x0 a ∈ D}) Bf
      (fun q => f (chartSite S z j x0 q.1, chartSite S z j x0 q.2)) := by
  have hN' : (0 : ℝ) < GaugeMap.cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  have hlen (a) : 0 ≤ FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ)) a := by
    unfold FlatPairing.scaledPairNorm; positivity
  let π := AddMonoidHom.prodMap (chartScaleHom S z j) (chartScaleHom S z j)
  refine h.pullback hlen (fun q => π q + (x0, x0)) π (@fun x y => ?_) (fun a => ?_) hB ?_
  · rw [map_add, add_right_comm]
  · show 1 / (GaugeMap.cellSideLength F : ℝ) * ((supNorm (chartScaleHom S z j a.1) : ℝ) +
      supNorm (chartScaleHom S z j a.2)) ≤ levelScale F j * ((supNorm a.1 : ℝ) + supNorm a.2)
    rw [← inv_cellSideLength_mul_pow hL hj]
    have s1 := supNorm_chartScaleHom_le (S := S) (z := z) j a.1
    have s2 := supNorm_chartScaleHom_le (S := S) (z := z) j a.2
    calc _ ≤ 1 / (GaugeMap.cellSideLength F : ℝ) *
          ((F.blockSide : ℝ) ^ j * supNorm a.1 + (F.blockSide : ℝ) ^ j * supNorm a.2) :=
          mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity)
      _ = _ := by ring
  · exact fun _ hq => ⟨hq.1, hq.2⟩
theorem pathHolonomy_eq_pathProduct {j : ℕ} {X : F.GaugeField j} {w0 : F.Site j}
    {R : Lattice4 → Lattice4 → UnitQuaternion} {g : Lattice4 → UnitQuaternion} {good : Lattice4 → Prop}
    (hstep : ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) → linkValue X (w0 + siteOfCoords j a) st =
        g a * R a (a + FlatPairing.stepDisplacement st) * (g (a + FlatPairing.stepDisplacement st))⁻¹)
    {a : Lattice4} {l : List PathStep} (hp : AllAlong good a l) :
    pathHolonomy X (w0 + siteOfCoords j a) l = g a * FlatPairing.pathProduct R a l * (g (endpoint a l))⁻¹ := by
  induction l generalizing a with
  | nil => simp [pathHolonomy, FlatPairing.pathProduct, endpoint]
  | cons st r ih =>
    rw [pathHolonomy, FlatPairing.pathProduct, endpoint, ChartCoordinates.stepDisplacement_eq_siteOfCoords,
      add_assoc, ← siteOfCoords_add, ih hp.2, hstep a st hp.1 (allAlong_head hp.2)]
    group
theorem linkValue_eq_of_transport {j : ℕ} {X : F.GaugeField j} {w0 : F.Site j}
    {R : Lattice4 → Lattice4 → UnitQuaternion} {g : Lattice4 → UnitQuaternion} {good : Lattice4 → Prop}
    (hinv : ∀ a b, R b a = (R a b)⁻¹) (hlink : ∀ a i, good a → good (a + basisVector i) →
      X (w0 + siteOfCoords j a) i = g a * R a (a + basisVector i) * (g (a + basisVector i))⁻¹) :
    ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) → linkValue X (w0 + siteOfCoords j a) st =
        g a * R a (a + FlatPairing.stepDisplacement st) * (g (a + FlatPairing.stepDisplacement st))⁻¹ := by
  rintro a ⟨i, b⟩ h0 h1; cases b
  · simp only [FlatPairing.stepDisplacement, linkValue, Bool.false_eq_true, if_false, ← sub_eq_add_neg] at h1 ⊢
    have he := hlink (a - basisVector i) i h1 (by rwa [sub_add_cancel])
    rw [sub_add_cancel, siteOfCoords_sub, ← unitStep_eq, ← add_sub_assoc] at he
    rw [he, hinv (a - basisVector i) a]; group
  · exact hlink a i h0 h1
theorem norm_pathProduct_sub_one_le {R : Lattice4 → Lattice4 → UnitQuaternion} {good : Lattice4 → Prop} {e : ℝ}
    (he : ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) →
      ‖((R a (a + FlatPairing.stepDisplacement st) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ e)
    {a : Lattice4} {l : List PathStep} (hp : AllAlong good a l) :
    ‖((FlatPairing.pathProduct R a l : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ l.length * e := by
  induction l generalizing a with
  | nil => simp [FlatPairing.pathProduct]
  | cons st r ih =>
    rw [FlatPairing.pathProduct, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * e)]
    exact (norm_coe_mul_sub_one_le _ _).trans (add_le_add (he a st hp.1 (allAlong_head hp.2)) (ih hp.2))
end Charts
section Sites
variable {S : Finset F.Cell}
/-- Projecting a site to level zero keeps it in its original enclosing cell. -/
theorem baseSite_offset_from_enclosingCell (hL : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) (x : F.Site j) :
    ∃ h ∈ centredCube (F.blockSide ^ F.top), baseSite x = cellCentre 0 (enclosingCell x) + siteOfCoords 0 h := by
  obtain ⟨o, ho, hx⟩ := exists_offset_from_enclosingCell hL x
  refine ⟨fun i => (F.blockSide : ℤ) ^ j * o i, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel' hj] using BlockAverages.centredCube_scale_pow hL.pos j ho
  · conv_lhs => rw [hx, baseSite_add j hj, baseSite_cellCentre j hj]
theorem baseSite_mem_sitesOfCells (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {w : F.Site j}
    (hw : w ∈ sitesOfCells S j) : baseSite w ∈ sitesOfCells S 0 :=
  mem_sitesOfCells.2 ⟨_, BlockLines.enclosingCell_mem hodd hw, baseSite_offset_from_enclosingCell hodd hj w⟩
end Sites
-- Bounds
structure ChartBounds (S : Finset F.Cell) (V : F.GaugeField F.top) (j : ℕ) (w0 : F.Site j)
    (D : Set Lattice4) (R : Lattice4 → Lattice4 → UnitQuaternion) (g : Lattice4 → UnitQuaternion)
    (Cρ r : ℝ) : Prop where
  inv_swap : ∀ a b, R b a = (R a b)⁻¹
  near_one : ∀ a ∈ D, ∀ b ∈ D, levelScale F j * supNorm (b - a) ≤ r →
    ‖((R a b : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Cρ * (levelScale F j * supNorm (b - a))
  triangle : ∀ y ∈ D, ∀ x ∈ D, ∀ t : Lattice4, x + t ∈ D → levelScale F j * supNorm (x - y) ≤ r →
    levelScale F j * supNorm t ≤ r → ‖((R y x * R x (x + t) * R (x + t) y : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      Cρ * (levelScale F j * supNorm (x - y)) * (levelScale F j * supNorm t)
  contour_bounds : ∀ (L : ℕ) (i : Fin 4), Odd L → 3 ≤ L → levelScale F j * (3 * L) ≤ r →
    (∀ x ∈ FlatPairing.twoBlockHull L i, x ∈ D) → (∀ h ∈ centredCube L, ∀ π : Equiv.Perm (Fin 4),
      ‖((FlatPairing.closedBlockContour R L h π i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Cρ * (levelScale F j * L) ^ 2) ∧
    ‖(1 / (24 * (L : ℝ) ^ 4)) • ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4),
      pureComponent ((FlatPairing.closedBlockContour R L h π i : UnitQuaternion) : ℍ[ℝ])‖ ≤
        Cρ * (levelScale F j * L) ^ 3
  transport_eq : ∀ a ∈ D, ∀ b ∈ D, levelScale F j * supNorm (b - a) ≤ r →
    polarUnit (quaternionPairing S (leadingFrame S V (baseSite (w0 + siteOfCoords j a)))
      (leadingFrame S V (baseSite (w0 + siteOfCoords j b)))) = g a * R a b * (g b)⁻¹
section Estimates
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {j : ℕ} {w0 : F.Site j}
  {D : Set Lattice4} {R : Lattice4 → Lattice4 → UnitQuaternion} {g : Lattice4 → UnitQuaternion} {Cρ rr : ℝ}
theorem chart_interval (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hj : j ≤ F.top) {w : F.Site j} {r : ℕ} (hr : r ≤ 30) (hd : cellSupDist z (enclosingCell w) ≤ r) (i : Fin 4) :
    -(r : ℤ) * GaugeMap.cellSideLength F ≤ GaugeMap.patchChart S z (baseSite w) i ∧
      GaugeMap.patchChart S z (baseSite w) i < ((r : ℤ) + 1) * GaugeMap.cellSideLength F := by
  obtain ⟨h, hh', he⟩ := baseSite_offset_from_enclosingCell hodd hj w
  obtain ⟨ha, hl, hu⟩ := PatchPoints.patchChart_cell_interval hamb hodd (S := S) (z := z) hr hd hh' i
  rw [he]; have hN := (cellSideLength_pos (F := F) hodd.pos).le
  exact ⟨(mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hN).trans hl,
    by nlinarith only [hu, mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hN]⟩
theorem on_cellBall {Cs : ℝ} (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (h : ReferencePatchBound S V Cs)
    (j) (hj : j < F.top) (z) (hz : z ∈ S) (b) (hb : b ∈ innerBonds (cellBall S z 10) j) :
    unitDeviation (referenceInPatchFrame S V z j b.1 b.2) ≤ Cs * levelScale F j := by
  have localChart {w : F.Site j} (hw : w ∈ sitesOfCells (cellBall S z 10) j) :
      GaugeMap.patchChart S z (baseSite w) ∈ patchLocalSites S z := by
    have hd := (Finset.mem_filter.mp (BlockLines.enclosingCell_mem hodd hw)).2
    refine ⟨fun k => ?_, ?_⟩
    · have := chart_interval (S := S) hamb hodd hj.le (by decide : 10 ≤ 30) hd k
      constructor <;> omega
    · rw [PatchPoints.patchSite_patchChart (S := S) (z := z)]
      exact baseSite_mem_sitesOfCells hodd hj.le (BlockLines.sitesOfCells_mono (BlockLines.cellBall_subset S z 10) j hw)
  obtain ⟨hx, hx'⟩ := ChartCoordinates.innerBonds_ends hb
  exact h j hj z hz b.1 b.2 (localChart hx) (localChart hx')
theorem exists_patch_chart (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hj : j ≤ F.top) {w : F.Site j} (hw : w ∈ sitesOfCells S j) : ∃ z ∈ S, enclosingCell w = z ∧
    ∃ x0 : Lattice4, baseSite w = GaugeMap.patchSite S z x0 ∧ ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F := by
  refine ⟨_, BlockLines.enclosingCell_mem hodd hw, rfl, _, (PatchPoints.patchSite_patchChart _).symm, fun i => ?_⟩
  simpa using chart_interval (S := S) (w := w) (z := enclosingCell w) hamb hodd hj (r := 0) (by decide)
    (BlockLines.cellSupDist_self _).le i
theorem mem_chart_of_bounded (hodd : Odd F.blockSide) (hj : j ≤ F.top) {x0 a : Lattice4}
    (hw : baseSite w0 = GaugeMap.patchSite S z x0) (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F)
    (hA : ∀ i, |(F.blockSide : ℤ) ^ j * a i| ≤ 3 * GaugeMap.cellSideLength F)
    (hs : w0 + siteOfCoords j a ∈ sitesOfCells S j) : a ∈ {a | chartSite S z j x0 a ∈ patchLocalSites S z} := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hx0 i; have h2 := abs_le.1 (hA i)
    simp only [chartSite]; rw [mul_left_comm _ (closedOrthant S z i)]
    rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> constructor <;> omega
  · simpa only [← baseSite_chartSite hj hw] using baseSite_mem_sitesOfCells hodd hj hs
theorem referenceFieldChain_of_lt (hj : j < F.top) : referenceFieldChain S V j = referenceGaugeField S V j := by
  exact Function.update_of_ne hj.ne _ _
theorem referenceFieldChain_top : referenceFieldChain S V F.top = V := Function.update_self _ _ _
theorem ChartBounds.forward (cf : ChartBounds S V j w0 D R g Cρ rr) (hκ : levelScale F j ≤ rr)
    (a : Lattice4) (i : Fin 4) (h0 : a ∈ D) (h1 : a + basisVector i ∈ D) : referenceGaugeField S V j
    (w0 + siteOfCoords j a) i = g a * R a (a + basisVector i) * (g (a + basisVector i))⁻¹ := by
  rw [referenceGaugeField, ← cf.transport_eq a h0 _ h1 (by simpa [add_sub_cancel_left, supNorm_basisVector] using hκ),
    siteOfCoords_add, unitStep_eq, add_assoc]
theorem norm_conj_product_sub_one_le (g0 g1 Q w Dd : UnitQuaternion) :
    ‖(((g0 * Dd * Q * g1⁻¹) * (g0 * w * Q * g1⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      ‖(Dd : ℍ[ℝ]) - 1‖ + ‖(w : ℍ[ℝ]) - 1‖ := by
  have e : (g0 * Dd * Q * g1⁻¹) * (g0 * w * Q * g1⁻¹)⁻¹ = g0 * (Dd * w⁻¹) * g0⁻¹ := by group
  rw [e, norm_coe_conj_sub_one]; exact (norm_coe_mul_sub_one_le _ _).trans (by rw [norm_coe_inv_sub_one])
theorem plaquetteDefect_referenceGaugeField_le (cf : ChartBounds S V j w0 D R g Cρ rr) (hκ : levelScale F j ≤ rr)
    {μ ν : Fin 4} (h0 : (0 : Lattice4) ∈ D) (h1 : basisVector μ ∈ D) (h2 : basisVector ν ∈ D) (h3 : basisVector μ +
    basisVector ν ∈ D) : plaquetteDefect (referenceGaugeField S V j) (w0, μ, ν) ≤ 2 * Cρ * levelScale F j ^ 2 := by
  let T (i k : Fin 4) := R 0 (basisVector i) * R (basisVector i) (basisVector i + basisVector k) *
    R (basisVector i + basisVector k) 0
  have triangle (i k : Fin 4) (hi : basisVector i ∈ D) (hik : basisVector i + basisVector k ∈ D) :
      ‖((T i k : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Cρ * levelScale F j * levelScale F j ∧
      referenceGaugeField S V j w0 i * referenceGaugeField S V j (w0 + unitStep j i) k =
        g 0 * T i k * (R (basisVector i + basisVector k) 0)⁻¹ * (g (basisVector i + basisVector k))⁻¹ := by
    constructor
    · simpa only [T, sub_zero, supNorm_basisVector, Nat.cast_one, mul_one] using
        cf.triangle 0 h0 (basisVector i) hi (basisVector k) hik
          (by simpa [supNorm_basisVector] using hκ) (by simpa [supNorm_basisVector] using hκ)
    · have e := cf.forward hκ 0 i h0 (by rwa [zero_add]); rw [siteOfCoords_zero, add_zero, zero_add] at e
      rw [e, unitStep_eq, cf.forward hκ _ _ hi hik]; unfold T; group
  obtain ⟨hμ, eμ⟩ := triangle μ ν h1 h3
  obtain ⟨hν, eν⟩ := triangle ν μ h2 (by rwa [add_comm]); rw [add_comm (basisVector ν)] at eν
  rw [plaquetteDefect, plaquetteHolonomy_eq_four_edges, mul_assoc _ _ (referenceGaugeField S V j w0 ν)⁻¹, ← mul_inv_rev, eμ, eν]
  refine (norm_conj_product_sub_one_le _ _ _ _ _).trans ?_; exact (add_le_add hμ hν).trans_eq (by ring)
theorem pathHolonomy_bondContour_eq (cf : ChartBounds S V j w0 D R g Cρ rr) (hκ : levelScale F j ≤ rr)
    {L : ℕ} {i : Fin 4} (hL : 1 ≤ L) (hhull : ∀ x ∈ FlatPairing.twoBlockHull L i, x ∈ D) {h : Lattice4} (hh : h ∈
    centredCube L) (π : Equiv.Perm (Fin 4)) : pathHolonomy (referenceGaugeField S V j) w0 (bondContour L h π i) =
    g 0 * FlatPairing.pathProduct R 0 (bondContour L h π i) * (g ((L : ℤ) • basisVector i))⁻¹ := by
  obtain ⟨c1, c2⟩ := bondContour_spec π i hL hh
  have hs := linkValue_eq_of_transport (X := referenceGaugeField S V j) (w0 := w0) (g := g) (good := fun a =>
    a ∈ FlatPairing.twoBlockHull L i) cf.inv_swap fun a i h0 h1 => cf.forward hκ a i (hhull _ h0) (hhull _ h1)
  simpa only [siteOfCoords_zero, add_zero, c2] using! pathHolonomy_eq_pathProduct hs c1
end Estimates
section Assembly
variable {S : Finset F.Cell} {z : F.Cell}
theorem patchDomain_coord_bounds {x : Lattice4} (hx : x ∈ GaugeMap.patchDomain S z) (i : Fin 4) :
    -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i < 21 * GaugeMap.cellSideLength F := by
  have h2 := (Fintype.mem_piFinset.1 ((Finset.mem_filter.1 hx).1)) i; rw [Finset.mem_Icc] at h2
  constructor <;> omega
theorem twoBlockHull_mem_chart (hodd : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top)
    {y : F.Site (j + 1)} {i : Fin 4} (hy : y ∈ sitesOfCells S (j + 1))
    (hy' : y + unitStep (j + 1) i ∈ sitesOfCells S (j + 1))
    {x0 : Lattice4} (hw : baseSite (refineSite y) = GaugeMap.patchSite S z x0)
    (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F) {a : Lattice4}
    (ha : a ∈ FlatPairing.twoBlockHull F.blockSide i) : a ∈ {a | chartSite S z j x0 a ∈ patchLocalSites S z} := by
  have hL := hodd.pos
  have hL1 : (1 : ℤ) ≤ F.blockSide := by exact_mod_cast hL
  refine mem_chart_of_bounded hodd (S := S) (z := z) (by omega) hw hx0 (fun k => ?_) ?_
  · rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _), Int.abs_eq_natAbs]
    have hb : ((a k).natAbs : ℤ) ≤ 2 * (F.blockSide : ℤ) := by
      exact_mod_cast BlockLines.natAbs_of_twoBlockHull hL ha k
    have h2 : (F.blockSide : ℤ) ^ (j + 1) ≤ GaugeMap.cellSideLength F := pow_le_pow_right₀ hL1 hj
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ (F.blockSide : ℤ) ^ j)).trans ?_
    rw [mul_left_comm, ← pow_succ]
    have := cellSideLength_pos (F := F) hL; omega
  · exact BlockLines.refineSite_add_mem_of_mem_twoBlockHull hj hodd y i hy hy' a ha
theorem levelScale_mul_blockSide (hL : 0 < F.blockSide) {j : ℕ} (hj : j < F.top) :
    levelScale F j * F.blockSide = levelScale F (j + 1) := by
  have hL' : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : F.top - j = (F.top - (j + 1)) + 1 := by omega
  unfold levelScale; rw [e, pow_succ]; field_simp
theorem levelScale_le_one (hodd : Odd F.blockSide) (j : ℕ) : levelScale F j ≤ 1 := by
  have h : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  exact pow_le_one₀ (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ h)
theorem levelScale_top_eq_one : levelScale F F.top = 1 := by simp [levelScale]
theorem baseSite_cell (y : F.Cell) : baseSite y = cellCentre 0 y := rfl
theorem baseSite_refineSite_add_blockSide {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) (i : Fin 4) : baseSite
    (refineSite y + siteOfCoords j ((F.blockSide : ℤ) • basisVector i)) = baseSite (y + unitStep (j + 1) i) := by
  rw [← BlockLines.refineSite_add_unitStep hj, baseSite_refineSite j hj]
end Assembly
theorem referenceBoundsStatement_proof (hLoc : patchPairingLocalFormStatement)
    (hNF : FlatPairing.nearlyFlatPairingStatement) (hTr : patchTransportStatement) : referenceBoundsStatement := by
  obtain ⟨B, C0, c0, hB, hC0, hc0, hLf⟩ := hLoc
  obtain ⟨C1, rr, hC1, hrr0, hN⟩ := hNF B hB
  obtain ⟨C2, hC2, hT⟩ := hTr
  let cc := min c0 (min (1 / C0) (1 / (10 * C1 * C0)))
  have hcc0 : 0 < cc := lt_min hc0 (lt_min (by positivity) (by positivity))
  let k := C1 * C0
  have hk0 : 0 < k := by positivity
  set Cf : ℝ := 25 * k + C2 + 313 * k ^ 2 + 1 with hCf
  have hCf0 : 0 < Cf := by positivity
  have hkC (t : ℝ) (ht : t ≤ 25) : t * k ≤ Cf := by
    have : t * k ≤ 25 * k := mul_le_mul_of_nonneg_right ht hk0.le
    have h2 : 0 ≤ 313 * k ^ 2 := by positivity
    rw [hCf]; linarith
  refine ⟨Cf, cc, ⌈3 / rr⌉₊ + 3, hCf0, hcc0, fun F m S hodd hL1 hamb hm hreg s V hs hsc hcold => ?_⟩
  have hLpos := hodd.pos; have hL3 : 3 ≤ F.blockSide := by omega
  have hL1' : 1 ≤ F.blockSide := by omega
  have hLr : (0 : ℝ) < F.blockSide := by exact_mod_cast hLpos
  have hLrr : 3 / (F.blockSide : ℝ) ≤ rr := by
    rw [div_le_comm₀ hLr hrr0]; exact (Nat.le_ceil (3 / rr)).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨hsc0, hs1, hs2⟩ : s ≤ c0 ∧ s ≤ 1 / C0 ∧ s ≤ 1 / (10 * C1 * C0) := by simpa only [cc, le_min_iff] using hsc
  have hsρ : C0 * s ≤ 1 := (le_div_iff₀' hC0).mp hs1
  have hsρ2 : 10 * (C1 * (C0 * s)) ≤ 1 := by
    rw [le_div_iff₀' (by positivity : 0 < 10 * C1 * C0)] at hs2; simpa only [mul_assoc] using hs2
  let ρ := C0 * s; have hρ0 : 0 ≤ ρ := by positivity
  set Cρ : ℝ := C1 * ρ with hCρ; have hCρ0 : 0 ≤ Cρ := by positivity
  have hCρs : Cρ = k * s := (mul_assoc C1 C0 s).symm
  have hloc := fun z hz => hLf F m S hodd hamb hm hreg s V hs hsc0 hcold z hz
  have chartAt : ∀ {j : ℕ} (hj : j ≤ F.top) (z : F.Cell) (_ : z ∈ S) (w0 : F.Site j) (x0 : Lattice4),
      baseSite w0 = GaugeMap.patchSite S z x0 → ∃ R, ChartBounds S V j w0
        {a | chartSite S z j x0 a ∈ patchLocalSites S z} R
        (fun a => GaugeMap.frameChange S V z (baseSite (w0 + siteOfCoords j a))) Cρ rr := fun {j} hj z hz w0 x0 hw => by
    obtain ⟨P0, P1, h0, h1, hsym, hlow, hpair, _⟩ := hloc z hz
    let D : Set Lattice4 := {a | chartSite S z j x0 a ∈ patchLocalSites S z}
    have b0 := finiteDiffBound_chartSite (x0 := x0) (S := S) (z := z) hLpos hj (zero_le_one.trans hB) h0
    have b1 := finiteDiffBound_chartSite (x0 := x0) (S := S) (z := z) hLpos hj hρ0 h1
    let Q0 : Lattice4 × Lattice4 → ℝ := fun q => P0 (chartSite S z j x0 q.1, chartSite S z j x0 q.2)
    let Q1 : Lattice4 × Lattice4 → ℍ[ℝ] := fun q => P1 (chartSite S z j x0 q.1, chartSite S z j x0 q.2)
    have hsym' (a) (b) : FlatPairing.pairingValue Q0 Q1 b a = star (FlatPairing.pairingValue Q0 Q1 a b) := hsym _ _
    have hlow' : ∀ a ∈ D, 1 ≤ (FlatPairing.pairingValue Q0 Q1 a a).re := fun a ha => hlow _ ha
    obtain ⟨n1, n2, n3⟩ := hN (levelScale F j) ρ D Q0 Q1 (zero_le_levelScale j) hρ0 hsρ b0 b1 hsym' hlow'
    refine ⟨fun a b => polarUnit (FlatPairing.pairingValue Q0 Q1 a b), ?_⟩
    refine ⟨fun a b => by rw [hsym' a b, polarUnit_star],
      fun a ha b hb hd => (n1 a ha b hb hd).2.2, n2, n3, ?_⟩
    · intro a ha b hb hd; have := hpair _ ha _ hb (n1 a ha b hb hd).2.1
      rwa [baseSite_chartSite hj hw, baseSite_chartSite hj hw]
  have hlev3 {j : ℕ} (hj : j < F.top) : 3 * levelScale F j ≤ rr := by
    refine le_trans ((le_div_iff₀ hLr).2 ?_) hLrr; rw [mul_assoc, levelScale_mul_blockSide hLpos hj]
    exact mul_le_of_le_one_right (by norm_num) (levelScale_le_one hodd _)
  have hlevle {j : ℕ} (hj : j < F.top) : levelScale F j ≤ rr :=
    (le_mul_of_one_le_left (zero_le_levelScale (F := F) j) (by norm_num : (1 : ℝ) ≤ 3)).trans (hlev3 hj)
  have hzero : (0 : Lattice4) ∈ centredCube F.blockSide :=
    YangMills.Construction.BlockAverages.centredCube_origin (by omega)
  have hLemem (i : Fin 4) : (F.blockSide : ℤ) • basisVector i ∈ FlatPairing.twoBlockHull F.blockSide i := by
    simpa only [zero_add] using BlockLines.add_smul_basisVector_mem_twoBlockHull hzero i le_rfl
  have h0mem (i : Fin 4) : (0 : Lattice4) ∈ FlatPairing.twoBlockHull F.blockSide i := by
    simpa only [Nat.cast_zero, zero_smul, zero_add] using
      BlockLines.add_smul_basisVector_mem_twoBlockHull hzero i (Nat.zero_le F.blockSide)
  have hLesup (i : Fin 4) : (supNorm ((F.blockSide : ℤ) • basisVector i - (0 : Lattice4)) : ℝ) ≤ F.blockSide := by
    rw [sub_zero, Nat.cast_le, supNorm_le_iff]; intro k
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact mul_le_of_le_one_right (Nat.zero_le _)
      ((natAbs_le_supNorm (basisVector i) k).trans_eq (supNorm_basisVector i))
  have compareAt (j) (hj : j < F.top) (c) (hb : c ∈ innerBonds S (j + 1)) :
    unitDeviation (referenceDefect (referenceFieldChain S V) j c) ≤ Cf * s * levelScale F (j + 1) ^ 3 ∧
    ∀ h ∈ centredCube F.blockSide, ∀ π : Equiv.Perm (Fin 4), unitDeviation
    (pathHolonomy (referenceFieldChain S V j) (refineSite c.1) (bondContour F.blockSide h π c.2) *
    (polarUnit (contourAverage (referenceFieldChain S V j) c))⁻¹) ≤ 25 * k * s * levelScale F (j + 1) ^ 2 := by
    obtain ⟨y, i⟩ := c
    obtain ⟨hy, hy'⟩ := ChartCoordinates.innerBonds_ends hb
    obtain ⟨z, hz, he, x0, hw, hx0⟩ := exists_patch_chart hamb hodd hj hy
    rw [← baseSite_refineSite j hj y] at hw; obtain ⟨R, cf⟩ := chartAt hj.le z hz (refineSite y) x0 hw
    have hhull := fun a (ha : a ∈ FlatPairing.twoBlockHull F.blockSide i) =>
      twoBlockHull_mem_chart hodd (S := S) (z := z) hj hy hy' hw hx0 ha
    have hκ := hlevle hj; have hmul := levelScale_mul_blockSide (F := F) hLpos hj
    have hl0 := zero_le_levelScale (F := F) (j + 1); have hl1 := levelScale_le_one hodd (j + 1)
    let Le : Lattice4 := (F.blockSide : ℤ) • basisVector i
    let g := fun a => GaugeMap.frameChange S V z (baseSite (refineSite y + siteOfCoords j a))
    have factor : ∃ (u Q : UnitQuaternion) (Dd : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion),
        referenceFieldChain S V (j + 1) y i = g 0 * u * Q * (g Le)⁻¹ ∧
        unitDeviation u ≤ C2 * s * levelScale F (j + 1) ^ 3 ∧
        (∀ h ∈ centredCube F.blockSide, ∀ π, unitDeviation (Dd h π) ≤ 5 * Cρ * levelScale F (j + 1) ^ 2) ∧
        ‖averagingWeight F.blockSide • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
          pureComponent ((Dd h π : UnitQuaternion) : ℍ[ℝ])‖ ≤ 5 * Cρ * levelScale F (j + 1) ^ 3 ∧
        ∀ h ∈ centredCube F.blockSide, ∀ π,
          pathHolonomy (referenceGaugeField S V j) (refineSite y) (bondContour F.blockSide h π i) =
            g 0 * Dd h π * Q * (g Le)⁻¹ := by
      rcases lt_or_eq_of_le (show j + 1 ≤ F.top from hj) with hlt | ht
      · have hrL : levelScale F j * (3 * F.blockSide) ≤ rr := by rw [mul_left_comm, hmul]; exact hlev3 hlt
        obtain ⟨n1, n2⟩ := cf.contour_bounds F.blockSide i hodd hL3 hrL hhull; rw [hmul] at n1 n2
        refine ⟨1, R 0 Le, fun h π => FlatPairing.closedBlockContour R F.blockSide h π i,
          ?_, ?_, fun h hh π => (n1 h hh π).trans ?_, n2.trans ?_, fun h hh π => ?_⟩
        · rw [referenceFieldChain_of_lt hlt, mul_one]
          have lk := cf.transport_eq 0 (hhull 0 (h0mem i)) _ (hhull _ (hLemem i))
            ((mul_le_mul_of_nonneg_left (hLesup i) (zero_le_levelScale j)).trans (hmul.trans_le (hlevle hlt)))
          conv at lk =>
            lhs
            rw [siteOfCoords_zero, add_zero, baseSite_refineSite j hj, baseSite_refineSite_add_blockSide hj]
          exact lk
        · simp only [unitDeviation, Submonoid.coe_one, sub_self, norm_zero]; positivity
        · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · rw [pathHolonomy_bondContour_eq cf hκ hL1' hhull hh π]
          simp only [FlatPairing.closedBlockContour, Le, g, cf.inv_swap 0 ((F.blockSide : ℤ) • basisVector i),
            mul_assoc, inv_mul_cancel_left]
      · obtain rfl : j = F.depth := Nat.succ.inj ht
        rw [PotentialMeans.enclosingCell_self] at he; subst z
        have hκL := hmul.trans levelScale_top_eq_one
        rw [show levelScale F (F.depth + 1) = 1 from levelScale_top_eq_one]; simp only [one_pow, mul_one]
        have hnear (a) (st) (h1 : a ∈ FlatPairing.twoBlockHull F.blockSide i)
            (h2 : a + FlatPairing.stepDisplacement st ∈ FlatPairing.twoBlockHull F.blockSide i) :
            ‖((R a (a + FlatPairing.stepDisplacement st) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
              Cρ * levelScale F F.depth := by
          simpa [add_sub_cancel_left, supNorm_stepDisplacement] using cf.near_one a (hhull a h1) _ (hhull _ h2)
            (by simpa [add_sub_cancel_left, supNorm_stepDisplacement] using hκ)
        set Dd : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion :=
          fun h π => FlatPairing.pathProduct R 0 (bondContour F.blockSide h π i) with hDd
        have hDnear (h) (hh : h ∈ centredCube F.blockSide) (π) : ‖((Dd h π : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 5 * Cρ := by
          refine (norm_pathProduct_sub_one_le hnear (bondContour_spec π i hL1' hh).1).trans ?_
          have hlen : (((bondContour F.blockSide h π i).length : ℕ) : ℝ) ≤ 5 * F.blockSide := by
            exact_mod_cast length_bondContour_le π i hL1' hh
          have hc : 0 ≤ Cρ * levelScale F F.depth := mul_nonneg hCρ0 (zero_le_levelScale _)
          calc _ ≤ 5 * (F.blockSide : ℝ) * (Cρ * levelScale F F.depth) := mul_le_mul_of_nonneg_right hlen hc
            _ = 5 * Cρ * (levelScale F F.depth * F.blockSide) := by ring
            _ = 5 * Cρ := by rw [hκL, mul_one]
        have hy0 := mem_sitesOfCells_top.1 hy; have hy1 := mem_sitesOfCells_top.1 hy'
        obtain ⟨_, _, _, _, _, _, _, hcen⟩ := hloc y hy0
        have endpoint (a) (ha : a ∈ FlatPairing.twoBlockHull F.blockSide i) {u : F.Cell} (hu : u ∈ S)
          (he : baseSite (refineSite y + siteOfCoords F.depth a) = cellCentre 0 u) : GaugeMap.frameChange S V y
          (baseSite (refineSite y + siteOfCoords F.depth a)) = GaugeMap.cellTransport S V y u := by
          have e := baseSite_chartSite (S := S) (z := y) hj.le hw a
          rw [e]; exact hcen u hu _ (hhull a ha) (e.symm.trans he)
        refine ⟨(g 0)⁻¹ * V y i * g Le, 1, Dd, ?_, ?_, hDnear, ?_, fun h hh π => ?_⟩
        · rw [show referenceFieldChain S V (F.depth + 1) = V from referenceFieldChain_top]; group
        · have e0 : g 0 = GaugeMap.cellTransport S V y y :=
            endpoint 0 (h0mem i) hy0 (by rw [siteOfCoords_zero, add_zero, baseSite_refineSite F.depth hj, baseSite_cell])
          have e1 : g Le = GaugeMap.cellTransport S V y (y + unitStep F.top i) :=
            endpoint Le (hLemem i) hy1 (by unfold Le; rw [baseSite_refineSite_add_blockSide hj y i, baseSite_cell])
          simpa only [e0, e1, unitDeviation] using (hT F m S hodd hamb hm hreg s V hs.le hcold y hy0).2 i hy1
        · rw [← pureComponent_weightedContourAverage]
          have hmean : ‖weightedContourAverage F.blockSide Dd - 1‖ ≤ 5 * Cρ :=
            NearBlockMean.norm_mean_sub_const_le hodd _ _ hDnear
          simpa only [pureComponent_sub, pureComponent_one, sub_zero] using (norm_pureComponent_le _).trans hmean
        · simpa only [mul_one] using pathHolonomy_bondContour_eq cf hκ hL1' hhull hh π
    obtain ⟨u, Q, Dd, hup, hu, hn, hpure, hol⟩ := factor
    have he1 : 5 * Cρ * levelScale F (j + 1) ^ 2 ≤ 1 / 2 :=
      (mul_le_of_le_one_right (by positivity : 0 ≤ 5 * Cρ) (pow_le_one₀ hl0 hl1)).trans (by rw [hCρ]; linarith)
    obtain ⟨w, hw, hw'⟩ := contourAverage_polarUnit_factor (X := referenceGaugeField S V j)
      (y, i) hodd (g0 := g 0) (g1 := g Le) (Q := Q) (Dd := Dd)
      (e := 5 * Cρ * levelScale F (j + 1) ^ 2) (by positivity) he1 hn hpure hol
    unfold referenceDefect; rw [referenceFieldChain_of_lt hj]
    simp only [unitDeviation, hup, hw]; refine ⟨?_, fun h hh π => ?_⟩
    · refine (norm_conj_product_sub_one_le _ _ _ _ _).trans ((add_le_add hu hw').trans ?_)
      have hc : C2 + 20 * k ≤ Cf := by rw [hCf]; nlinarith [sq_nonneg k]
      rw [hCρs]
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs.le) (pow_nonneg hl0 3))
    · rw [hol h hh π]
      refine (norm_conj_product_sub_one_le _ _ _ _ _).trans ((add_le_add (hn h hh π) hw').trans ?_)
      have h3 : levelScale F (j + 1) ^ 3 ≤ levelScale F (j + 1) ^ 2 := pow_le_pow_of_le_one hl0 hl1 (by decide)
      rw [hCρs]; linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 5 * (k * s))]
  have habs1 (l k : Fin 4) : |basisVector l k| ≤ 1 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbs_le_supNorm (basisVector l) k).trans_eq (supNorm_basisVector l)
  refine ⟨?_, ?_, ?_, @fun c hb => ?_, ?_⟩
  · intro j hj z hz x i hx hx'; let a := GaugeMap.patchChart S z (baseSite x)
    obtain ⟨R, cf⟩ := chartAt hj.le z hz x a (PatchPoints.patchSite_patchChart (S := S) (z := z) _).symm
    have h0 : chartSite S z j a 0 ∈ patchLocalSites S z := by
      rwa [show chartSite S z j a 0 = a from funext fun k => by simp [chartSite]]
    have h1 : chartSite S z j a (basisVector i) ∈ patchLocalSites S z := by
      have hr (k) : |(F.blockSide : ℤ) ^ j * basisVector i k| ≤ GaugeMap.cellSideLength F := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (habs1 i k)).trans
          (pow_le_pow_right₀ (by exact_mod_cast hL1') hj.le)
      rw [unitStep_eq, baseSite_add j hj.le, PatchPoints.patchChart_add_offset hamb hodd (S := S) (z := z)
        hx.1 (u := fun k => (F.blockSide : ℤ) ^ j * basisVector i k) hr] at hx'
      suffices ha : chartSite S z j a (basisVector i) =
          fun k => a k + closedOrthant S z k * ((F.blockSide : ℤ) ^ j * basisVector i k) by rwa [ha]
      funext k; unfold chartSite; ring
    have e := cf.forward (hlevle hj) 0 i h0 (by rw [zero_add]; exact h1)
    simp only [siteOfCoords_zero, add_zero, zero_add, ← unitStep_eq] at e
    have eq : referenceInPatchFrame S V z j x i = R 0 (basisVector i) := by
      rw [referenceInPatchFrame, gaugeTransform, referenceFieldChain_of_lt hj, e]; group
    have nb := cf.near_one 0 h0 (basisVector i) h1 (by simpa [supNorm_basisVector] using hlevle hj)
    simp only [sub_zero, supNorm_basisVector, Nat.cast_one, mul_one, hCρs] at nb
    change unitDeviation (referenceInPatchFrame S V z j x i) ≤ _; rw [eq]
    exact nb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa using hkC 1 (by norm_num)) hs.le) (zero_le_levelScale j))
  · rintro j hj ⟨x, μ, ν⟩ hp; obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.1 hp
    obtain ⟨z, hz, -, x0, hw, hx0⟩ := exists_patch_chart hamb hodd hj.le ((Finset.mem_product.1 hp1).1)
    obtain ⟨R, cf⟩ := chartAt hj.le z hz x x0 hw
    have hLjN : (F.blockSide : ℤ) ^ j ≤ GaugeMap.cellSideLength F := by
      exact pow_le_pow_right₀ (by exact_mod_cast hL1') hj.le
    have hNpos := cellSideLength_pos (F := F) hLpos
    have hmem (a : Lattice4) (ha : ∀ k, |a k| ≤ 2) (hsa : x + siteOfCoords j a ∈ sitesOfCells S j) :
        a ∈ {a | chartSite S z j x0 a ∈ patchLocalSites S z} := by
      refine mem_chart_of_bounded hodd (S := S) (z := z) hj.le hw hx0 (fun k => ?_) hsa
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [(show (0 : ℤ) ≤ (F.blockSide : ℤ) ^ j by positivity), ha k]
    obtain ⟨c0, c1, c2, c3⟩ := ColdBelowTop.plaquetteCorners_mem hp
    have m0 := hmem 0 (fun k => by simp) (by rw [siteOfCoords_zero, add_zero]; exact c0)
    have m1 := hmem (basisVector μ) (fun k => (habs1 μ k).trans (by norm_num)) (by rw [← unitStep_eq]; exact c1)
    have m2 := hmem (basisVector ν) (fun k => (habs1 ν k).trans (by norm_num)) (by rw [← unitStep_eq]; exact c2)
    have m3 := hmem (basisVector μ + basisVector ν) (fun k =>
      (abs_add_le _ _).trans ((add_le_add (habs1 μ k) (habs1 ν k)).trans (by norm_num)))
      (by rw [siteOfCoords_add, ← unitStep_eq, ← unitStep_eq, ← add_assoc]; exact c3)
    have hcl := plaquetteDefect_referenceGaugeField_le cf (hlevle hj) m0 m1 m2 m3
    rw [referenceFieldChain_of_lt hj]; refine hcl.trans ?_; rw [hCρs]
    have hl2 : 0 ≤ levelScale F j ^ 2 := by positivity
    have h2 := hkC 2 (by norm_num)
    calc 2 * (k * s) * levelScale F j ^ 2 = (2 * k) * s * levelScale F j ^ 2 := by ring
      _ ≤ Cf * s * levelScale F j ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hs.le) hl2
  · exact fun j hj c hb => (compareAt j (by omega) c hb).1
  · simpa only [show levelScale F (F.depth + 1) = 1 from levelScale_top_eq_one, one_pow, mul_one] using
      (compareAt F.depth (Nat.lt_succ_self _) c hb).1
  · have hclose := fun j hj c hb => (compareAt j hj c hb).2; refine ⟨?_, @fun j hj c hb => ?_⟩
    · exact @fun j hj c hb h hh π => (hclose j hj c hb h hh π).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hkC 25 le_rfl) hs.le) (sq_nonneg _))
    · obtain ⟨hl, hu⟩ := contourAverage_deficit (referenceFieldChain S V j) c hodd
        (polarUnit (contourAverage (referenceFieldChain S V j) c))⁻¹ (hclose j hj c hb)
      refine ⟨hl, hu.trans ?_⟩
      have hcf : (25 * k) ^ 2 / 2 ≤ Cf := by rw [hCf]; nlinarith only [sq_nonneg k, hk0.le, hC2.le]
      calc _ = (25 * k) ^ 2 / 2 * s ^ 2 * levelScale F (j + 1) ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcf (sq_nonneg s)) (by positivity)
end YangMills.Construction.ReferenceBounds
end
