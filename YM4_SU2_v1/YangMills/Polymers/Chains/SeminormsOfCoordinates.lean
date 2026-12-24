import YangMills.Polymers.Chains.GaugeMotionsOfAChain
import YangMills.Minimizers.Chains.SliceNormAgainstTheForm
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.GaugeMapLinear
open BlockAverages GaugeMap LatticeFractionalIntegration
variable (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0)
theorem re_frameCellMean (ξ : F.Site 0 → ℍ[ℝ]) (hξ : ∀ x, (ξ x).re = 0) (y : F.Cell) :
    (frameCellMean S V y ξ).re = 0 := by
  simp [frameCellMean, CoordinateStep.re_finset_sum, Quaternion.re_smul, PlaquetteLinearization.adjointAction_re, hξ]
theorem re_gaugeMap (u : F.Site 0 → Fin 4 → ℍ[ℝ]) (hu : ∀ x i, (u x i).re = 0) (s : F.Site 0) :
    (gaugeMap S V R u s).re = 0 := by
  have hform (z x i) : (localForm S V R z u x i).re = 0 := by
    simp only [localForm, PlaquetteLinearization.adjointAction_re]
    split_ifs <;> simp [PlaquetteLinearization.adjointAction_re, hu]
  have hpot (z x) : (localPotential S V R z u x).re = 0 := by
    simp [localPotential, randomPathMean, dyadicPathSum, staircaseSum, lineSum,
      Quaternion.re_smul, CoordinateStep.re_finset_sum, hform]
  have hgl (x) : (gluedPotential S V R u x).re = 0 := by
    simp [gluedPotential, localPotentialMean, Quaternion.re_smul, CoordinateStep.re_finset_sum,
      PlaquetteLinearization.adjointAction_re, hpot]
  simp [gaugeMap, Quaternion.re_smul, CoordinateStep.re_finset_sum,
    PlaquetteLinearization.adjointAction_re, hgl, re_frameCellMean S V _ hgl]
theorem patchSite_mem_sitesOfCells (hodd : Odd F.blockSide) (z : F.Cell) (hz : z ∈ S) (x : Lattice4)
    (hx : x ∈ cellOffsets F) : patchSite S z x ∈ sitesOfCells S 0 := by
  simp only [sitesOfCells, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨z, hz, _, CellBumps.signed_offset_mem_centredCube S hodd z x hx, rfl⟩
open Classical in
def extendByZero {ι : Type} (A : Finset ι) : (↥A → imaginaryQuaternions) →ₗ[ℝ] (ι → imaginaryQuaternions) where
  toFun x y := if h : y ∈ A then x ⟨y, h⟩ else 0
  map_add' x x' := funext fun y => by
    by_cases h : y ∈ A <;> simp [h]
  map_smul' c x := funext fun y => by
    by_cases h : y ∈ A <;> simp [h]
def gaugeMapLinear : (F.Site 0 → Fin 4 → ℍ[ℝ]) →ₗ[ℝ] (F.Site 0 → ℍ[ℝ]) where
  toFun := gaugeMap S V R
  map_add' u v := funext fun s => by
    have h (z x i) : localForm S V R z (u + v) x i = localForm S V R z u x i + localForm S V R z v x i := by
      simp only [localForm, Pi.add_apply]
      split_ifs <;> simp only [adjointAction_add, neg_add]
    have hp (z x) : localPotential S V R z (u + v) x = localPotential S V R z u x + localPotential S V R z v x := by
      simp only [localPotential, randomPathMean, dyadicPathSum, staircaseSum, lineSum,
        h, Finset.sum_add_distrib, add_sub_add_comm, smul_add]
    simp only [gaugeMap, frameCellMean, gluedPotential, localPotentialMean, hp, Pi.add_apply,
      Finset.sum_add_distrib, add_sub_add_comm, adjointAction_add, smul_add]
  map_smul' c u := funext fun s => by
    have commute (a : ℝ) (q : ℍ[ℝ]) : a • c • q = c • a • q := smul_comm _ _ _
    have h (z x i) : localForm S V R z (c • u) x i = c • localForm S V R z u x i := by
      simp only [localForm, Pi.smul_apply]
      split_ifs <;> simp only [adjointAction_smul, ← smul_neg]
    have hp (z x) : localPotential S V R z (c • u) x = c • localPotential S V R z u x := by
      simp only [localPotential, randomPathMean, dyadicPathSum, staircaseSum, lineSum,
        h, ← Finset.smul_sum, ← smul_sub, commute]
    simp only [gaugeMap, frameCellMean, gluedPotential, localPotentialMean, hp,
      Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, ← smul_sub, adjointAction_smul, commute]
def covariantDiffLinear : (F.Site 0 → ℍ[ℝ]) →ₗ[ℝ] (F.Site 0 → Fin 4 → ℍ[ℝ]) where
  toFun := covariantDiff R
  map_add' ξ ξ' := funext fun x => funext fun i => by
    simp only [covariantDiff, Pi.add_apply, adjointAction_add]; abel
  map_smul' c ξ := funext fun x => funext fun i => by
    simp only [covariantDiff, Pi.smul_apply, BlockAverages.adjointAction_smul, RingHom.id_apply, smul_sub]
end YangMills.Construction.GaugeMapLinear

namespace YangMills.Construction.NearCellNorms
-- Neighbour Cells
open BlockAverages LatticeFractionalIntegration
variable {S : Finset F.Cell}
theorem corners_mem_sitesOfCells {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) :
    p.1 ∈ sitesOfCells S 0 ∧ p.1 + unitStep 0 p.2.1 ∈ sitesOfCells S 0 ∧ p.1 + unitStep 0 p.2.2 ∈ sitesOfCells S 0 ∧
      p.1 + unitStep 0 p.2.1 + unitStep 0 p.2.2 ∈ sitesOfCells S 0 := by
  have hc := (Finset.mem_filter.1 hp).2.2
  exact ⟨hc (by simp [plaquetteCorners]), hc (by simp [plaquetteCorners]), hc (by simp [plaquetteCorners]),
    hc (by simp [plaquetteCorners])⟩
end YangMills.Construction.NearCellNorms

namespace YangMills.Construction
open BlockAverages GaugeMap LatticeFractionalIntegration
namespace SliceDecomposition
open GaugeMotions GaugeMapLinear
variable (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0)
theorem cellMeanFree_gaugeMap (hodd : Odd F.blockSide) (u : F.Site 0 → Fin 4 → ℍ[ℝ]) :
    CellMeanFree S V (gaugeMap S V R u) := by
  intro y hy
  let g := gluedPotential S V R u; let b := fun z => frameCellMean S V z g
  change frameCellMean S V y (fun x => g x - cellBumpSection S V b x) = 0
  simp only [frameCellMean, BlockLines.adjointAction_sub, Finset.sum_sub_distrib, smul_sub]
  exact sub_eq_zero.mpr (CellBumps.frameCellMean_cellBumpSection S V hodd b y hy).symm
def cellBumpLinear : (F.Cell → ℍ[ℝ]) →ₗ[ℝ] (F.Site 0 → ℍ[ℝ]) where
  toFun := cellBumpSection S V
  map_add' b b' := by
    funext s
    simp only [cellBumpSection, Pi.add_apply, BlockAverages.adjointAction_add, smul_add, Finset.sum_add_distrib]
  map_smul' t b := by
    funext s
    simp only [cellBumpSection, Pi.smul_apply, BlockAverages.adjointAction_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
theorem re_cellBumpSection (b : F.Cell → ℍ[ℝ]) (hb : ∀ y, (b y).re = 0) (s : F.Site 0) :
    (cellBumpSection S V b s).re = 0 := by
  simp [cellBumpSection, CoordinateStep.re_finset_sum, Quaternion.re_smul, PlaquetteLinearization.adjointAction_re, hb]
def sectionCoeLinear (F : BlockFrame) : (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Site 0 → ℍ[ℝ]) :=
  LinearMap.compLeft imaginaryQuaternions.subtype _
def frameMeanLinear : (F.Site 0 → ℍ[ℝ]) →ₗ[ℝ] (F.Cell → ℍ[ℝ]) where
  toFun ξ y := frameCellMean S V y ξ
  map_add' ξ ξ' := funext fun y => by
    simp only [frameCellMean, Pi.add_apply, adjointAction_add, Finset.sum_add_distrib, smul_add]
  map_smul' c ξ := funext fun y => by
    simp only [frameCellMean, Pi.smul_apply, RingHom.id_apply, adjointAction_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _

/-- Encode the two equations on sites by adding the lifted top constraint.
Its frame mean recovers that constraint since the gauge map is mean free. -/
theorem solveGaugeSystem (hodd : Odd F.blockSide)
    (D : (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Site 0 → Fin 4 → ℍ[ℝ]))
    (T : (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Cell → ℍ[ℝ]))
    (hD : ∀ η x i, (D η x i).re = 0) (hT : ∀ η y, (T η y).re = 0)
    (hker : ∀ η, (∀ y ∈ S, T η y = 0) → (∀ x ∈ sitesOfCells S 0, gaugeMap S V R (D η) x = 0) →
      ∀ x ∈ sitesOfCells S 0, ((η x : imaginaryQuaternions) : ℍ[ℝ]) = 0)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) : ∃ η, (∀ y ∈ S, T η y = 0) ∧ ∀ x ∈ sitesOfCells S 0,
      gaugeMap S V R (D η) x = gaugeMap S V R (fun x i => u x i) x := by
  let A := sitesOfCells S 0; let G := gaugeMapLinear S V R
  let P := (G ∘ₗ D) + (cellBumpLinear S V ∘ₗ T)
  let E := GaugeMapLinear.extendByZero A
  let f : (↥A → imaginaryQuaternions) →ₗ[ℝ] (↥A → imaginaryQuaternions) :=
    (LinearMap.pi fun a : ↥A => pureComponentCLM.toLinearMap ∘ₗ LinearMap.proj (a : F.Site 0)) ∘ₗ P ∘ₗ E
  have hf (p : ↥A → imaginaryQuaternions) (a : ↥A) : ((f p a : imaginaryQuaternions) : ℍ[ℝ]) = P (E p) a :=
    BlockAverages.pureComponent_of_re_eq_zero (q := P (E p) a) (by
      change (G (D (E p)) a + cellBumpSection S V (T (E p)) a).re = 0
      rw [Quaternion.re_add, re_cellBumpSection S V _ (hT _), add_zero]
      exact re_gaugeMap S V R _ (hD _) a)
  have recoverEquations (η) (v : F.Site 0 → Fin 4 → ℍ[ℝ]) (h : ∀ a : ↥A, P η a = G v a) :
      (∀ y ∈ S, T η y = 0) ∧ ∀ x ∈ A, G (D η) x = G v x := by
    have hm := cellMeanFree_gaugeMap S V R hodd
    have hzero (y) (hy : y ∈ S) : T η y = 0 := by
      have e : frameMeanLinear S V (P η) y = frameMeanLinear S V (G v) y := by
        change frameCellMean S V y (P η) = frameCellMean S V y (G v)
        unfold frameCellMean; congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have e : P η (patchSite S y x) = G v (patchSite S y x) := h ⟨_, patchSite_mem_sitesOfCells S hodd y hy x hx⟩
        rw [e]
      change frameMeanLinear S V (G (D η) + cellBumpSection S V (T η)) y = _ at e
      rw [map_add, Pi.add_apply] at e
      change frameCellMean S V y (gaugeMap S V R (D η)) + frameCellMean S V y (cellBumpSection S V (T η)) =
        frameCellMean S V y (gaugeMap S V R v) at e
      rwa [hm _ y hy, zero_add, CellBumps.frameCellMean_cellBumpSection S V hodd _ y hy, hm v y hy] at e
    refine ⟨hzero, fun x hx => ?_⟩
    have hb := CellBumps.norm_cellBumpSection_le S V hodd (T η) hx
    rw [hzero _ (BlockLines.enclosingCell_mem hodd hx), norm_zero, mul_zero] at hb
    have e : G (D η) x + cellBumpSection S V (T η) x = G v x := h ⟨x, hx⟩
    rwa [norm_le_zero_iff.mp hb, add_zero] at e
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro p hp
    obtain ⟨h₁, h₂⟩ := recoverEquations (E p) 0 (fun a => by rw [← hf, hp, map_zero]; rfl)
    funext a; apply Subtype.ext
    have he : E p a = p a := by simp [E, GaugeMapLinear.extendByZero]
    have hz := hker _ h₁ (by rw [map_zero] at h₂; exact h₂) a a.2
    rwa [he] at hz
  let u₀ := fun x i => (u x i : ℍ[ℝ])
  obtain ⟨p, hp⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun a => ⟨G u₀ a, re_gaugeMap S V R u₀ (fun x i => (u x i).2) a⟩)
  exact ⟨E p, recoverEquations (E p) u₀ (fun a => by rw [← hf, hp])⟩
end SliceDecomposition
end YangMills.Construction

open scoped Classical
namespace YangMills.Construction.CoordinateSeminorms
open YangMills.Construction.BlockAverages YangMills.Construction.GaugeMap YangMills.Construction.LatticeFractionalIntegration
theorem chainChart_ext {U U' : ChainChart F} (h1 : U.fine = U'.fine) (h2 : U.coarse = U'.coarse) : U = U' := by
  cases U
  cases U'
  simp_all
theorem localNorm_zeroChart (S : Finset F.Cell) (R' : F.FieldChain) (w : F.SiteWeights) (z : F.Cell) :
    localNorm S R' (zeroChart F) w z = 0 := by
  simp [localNorm, localNormSq, zeroChart, linearizedCurl, BlockAverages.adjointAction]
abbrev ChartVector (F : BlockFrame) : Type :=
  (F.Site 0 → Fin 4 → imaginaryQuaternions) × ((j : ℕ) → F.Site (j + 1) → Fin 4 → imaginaryQuaternions)
def toChart (x : ChartVector F) : ChainChart F := ⟨x.1, x.2⟩
def ofChart (U : ChainChart F) : ChartVector F := (U.fine, U.coarse)
theorem toChart_add (x y : ChartVector F) : toChart (x + y) = chartSum (toChart x) (toChart y) := by
  simp only [toChart, chartSum, chartMove, one_smul] <;> rfl
theorem toChart_smul (t : ℝ) (x : ChartVector F) : toChart (t • x) = chartMove (zeroChart F) (toChart x) t := by
  simp only [toChart, chartMove, zeroChart, zero_add] <;> rfl
theorem weightedNorm_smul (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F) (t : ℝ)
    (w : F.SiteWeights) (hw : ∀ j x, 0 ≤ w j x) :
    weightedNorm S R (chartMove (zeroChart F) A t) w = |t| * weightedNorm S R A w := by
  let p (x : ChartVector F) := weightedNorm S R (toChart x) w
  have hz : weightedNorm S R (zeroChart F) w = 0 := by simp [weightedNorm, localNorm_zeroChart]
  have add (x y) : p (x + y) ≤ p x + p y := by
    simpa only [p, toChart_add, chartSum, abs_one, one_mul] using
      weightedNorm_chartMove_le S R (toChart x) (toChart y) 1 w hw
  have scale (c : ℝ) (x) : p (c • x) ≤ ‖c‖ * p x := by
    simpa only [p, toChart_smul, hz, zero_add, Real.norm_eq_abs] using
      weightedNorm_chartMove_le S R (zeroChart F) (toChart x) c w hw
  have h := map_smul_eq_mul (Seminorm.ofSMulLE (𝕜 := ℝ) p hz add scale) t (ofChart A)
  change p (t • ofChart A) = ‖t‖ * p (ofChart A) at h; simpa only [p, toChart_smul, Real.norm_eq_abs] using! h
alias enclosingCell_cellCentre_add := _root_.YangMills.Construction.BlockLines.enclosingCell_cellCentre_add
alias enclosingCell_mem := _root_.YangMills.Construction.BlockLines.enclosingCell_mem
theorem chartEq_zero_of_weightedNorm_eq_zero (S : Finset F.Cell) (hL : Odd F.blockSide) (R : F.FieldChain)
    (U : ChainChart F) (w : F.SiteWeights) (hw : ∀ j x, 0 < w j x) (h : weightedNorm S R U w = 0) :
    ChartEqOnBonds S U (zeroChart F) := by
  have hlocal {z : F.Cell} (hz : z ∈ S) : localNorm S R U w z ≤ 0 := (localNorm_le_weightedNorm S R U w z).trans_eq h
  refine ⟨@fun b hb => ?_, @fun j hj c hc => ?_⟩
  · have hz := enclosingCell_mem hL (ChartCoordinates.innerBonds_ends hb).1
    have hle := (BlockWeights.weighted_fine_norm_le_localNorm R U w hb hz).trans (hlocal hz)
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (hw 0 b.1))
  · have hz := enclosingCell_mem hL (ChartCoordinates.innerBonds_ends hc).1
    have hle := (BlockWeights.weighted_coarse_norm_le_localNorm R U w hj hc hz).trans (hlocal hz)
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (hw (j + 1) c.1))
-- Localization
theorem mem_bondsOver {S B : Finset F.Cell} {j : ℕ} {b : F.Site j × Fin 4} :
    b ∈ bondsOver S B j ↔ b ∈ innerBonds S j ∧ enclosingCell b.1 ∈ B := by unfold bondsOver; simp
theorem cellwiseL4Norm_le_mul_add (S : Finset F.Cell) (w u v : F.Site 0 → ℝ) (f g h : F.Site 0 → Fin 4 → ℍ[ℝ]) (a : ℝ)
    (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ w x) (hb : ∀ b ∈ innerBonds S 0, w b.1 * ‖f b.1 b.2‖ ≤ a * (u b.1 * ‖g b.1 b.2‖) +
    v b.1 * ‖h b.1 b.2‖) : cellwiseL4Norm S w f ≤ a * cellwiseL4Norm S u g + cellwiseL4Norm S v h := by
  let G (W : F.Site 0 → ℝ) (q : F.Site 0 → Fin 4 → ℍ[ℝ]) (z : F.Cell) :=
    Real.sqrt (Real.sqrt (∑ b ∈ bondsOver S {z} 0, (W b.1 * ‖q b.1 b.2‖) ^ 4))
  have hs (W q) : cellwiseL4Norm S W q = Real.sqrt (∑ z ∈ S, G W q z ^ 2) :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun z _ => (Real.sq_sqrt (Real.sqrt_nonneg _)).symm)
  rw [hs w f, hs u g, hs v h, ← sqrt_sum_mul_sq _ a ha]
  refine sqrt_sum_sq_le_add _ _ _ _ (fun _ _ => Real.sqrt_nonneg _) fun z _ => ?_
  dsimp only [G]; rw [← sqrt_sqrt_sum_mul_pow_four _ a ha]
  refine sqrt_sqrt_sum_pow_four_le_add _ _ _ _ (fun b _ => mul_nonneg (hw _) (norm_nonneg _))
    fun b hb' => hb b (mem_bondsOver.1 hb').1
theorem mem_plaquettesOver {S B : Finset F.Cell} {j : ℕ} {p : F.Site j × Fin 4 × Fin 4} :
    p ∈ plaquettesOver S B j ↔ p ∈ innerPlaquettes S j ∧ enclosingCell p.1 ∈ B := by
  unfold plaquettesOver; simp
-- A plaquette over one cell is determined by its initial site in that
-- cell and its two directions. No enlargement of the cell is necessary.
theorem card_cell_plaquettes (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) :
    ((plaquettesOver S {z} 0).card : ℝ) ≤ 16 * ((F.blockSide : ℝ) ^ F.top) ^ 4 := by
  have h := BlockLines.card_pairs_from_sites_le (B := {z}) (j := 0) (s := plaquettesOver S {z} 0) hL
    (fun p hp => (LumpContours.BlockLevels.mem_sitesOfCells_iff (Nat.zero_le _) hL).2 (mem_plaquettesOver.1 hp).2)
  norm_num [Fintype.card_prod, Fintype.card_fin, Finset.card_singleton] at h; exact_mod_cast h

/-- A square of the level scale in a pointwise estimate cancels the
four-dimensional site count after squaring. -/
theorem sum_scaled_sq_le {ι : Type} (hL : Odd F.blockSide) (j : ℕ) (P : Finset ι) (f : ι → ℝ) (K t : ℝ)
    (hc : (P.card : ℝ) ≤ K * ((F.blockSide : ℝ) ^ (F.top - j)) ^ 4)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ t * levelScale F j ^ 2) : ∑ p ∈ P, f p ^ 2 ≤ K * t ^ 2 := by
  have hL0 : (0 : ℝ) < F.blockSide := by exact_mod_cast hL.pos
  have unit : levelScale F j * (F.blockSide : ℝ) ^ (F.top - j) = 1 := by rw [levelScale, ← mul_pow]; simp [hL0.ne']
  refine (Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (hf p hp).1 (hf p hp).2 2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq ?_
  calc _ = K * t ^ 2 * (levelScale F j * (F.blockSide : ℝ) ^ (F.top - j)) ^ 4 := by ring
    _ = _ := by rw [unit, one_pow, mul_one]

private theorem sum_quarter_pow_le_one (t : ℕ) : ∑ j ∈ Finset.range t, ((1 : ℝ) / 4) ^ (t - j) ≤ 1 := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect (fun i => ((1 : ℝ) / 4) ^ i) 0 (Nat.le_succ t),
    Nat.add_sub_cancel_left]
  exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).trans (by norm_num)

/-- A cubic scale bound leaves one geometric factor after the site count.
This handles both a single cell in a real chart and a patch in a complex chart. -/
theorem sum_bond_deviations (hL : Odd F.blockSide) (h2L : 2 ≤ F.blockSide) (E : ∀ j, Finset (F.Site (j + 1) × Fin 4))
    (f : ∀ j, F.Site (j + 1) × Fin 4 → ℝ) {K : ℝ} (hK : 0 ≤ K) (κ : ℝ) (hc : ∀ j, ((E j).card : ℝ) ≤
    K * ((F.blockSide : ℝ) ^ (F.top - (j + 1))) ^ 4) (hf : ∀ j, j + 1 < F.top → ∀ c ∈ E j, 0 ≤
    f j c ∧ f j c ≤ κ * levelScale F (j + 1) ^ 3) : ∑ j ∈ Finset.range F.depth, ∑ c ∈ E j, f j c ^ 2 ≤ K * κ ^ 2 := by
  have hL2 : (2 : ℝ) ≤ F.blockSide := by exact_mod_cast h2L
  have hlev (j) (hj : j ∈ Finset.range F.depth) : ∑ c ∈ E j, f j c ^ 2 ≤ K * κ ^ 2 * ((1 : ℝ) / 4) ^ (F.depth - j) := by
    have hjn : j + 1 < F.top := Nat.succ_lt_succ (Finset.mem_range.1 hj)
    have hll : levelScale F (j + 1) ^ 2 ≤ ((1 : ℝ) / 4) ^ (F.depth - j) := by
      unfold levelScale BlockFrame.top
      rw [show F.depth + 1 - (j + 1) = F.depth - j by omega, ← pow_mul, mul_comm, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    refine (sum_scaled_sq_le hL (j + 1) (E j) (f j) K (κ * levelScale F (j + 1)) (hc j) ?_).trans ?_
    · intro c h; obtain ⟨h0, h1⟩ := hf j hjn c h; exact ⟨h0, h1.trans_eq (by ring)⟩
    · rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hll (by positivity)
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) (sum_quarter_pow_le_one _)

theorem scaleRadius_pos (hL : 0 < F.blockSide) (j : ℕ) (p : F.Site 0) (x : F.Site j) : 0 < scaleRadius F j p x := by
  refine lt_min (by positivity) (lt_max_of_lt_left (by positivity))
theorem decayWeights_pos (hL : 0 < F.blockSide) (del θ : ℝ) (p : F.Site 0) (y0 : F.Cell) (j : ℕ)
    (x : F.Site j) : 0 < decayWeights F del θ p y0 j x := by
  unfold decayWeights; have h2 := scaleRadius_pos hL j p x
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
theorem supWeightedNorm_zeroChart (S : Finset F.Cell) (del : ℝ) (R : F.FieldChain) :
    supWeightedNorm S del R (zeroChart F) = 0 :=
  le_antisymm (supWeightedNorm_le _ _ _ _ _ fun _ => by simp [weightedNorm, localNorm_zeroChart])
    (supWeightedNorm_nonneg _ _ _ _)
theorem supWeightedNorm_chartMove_le (S : Finset F.Cell) (hL : 0 < F.blockSide) (del : ℝ) (hdel : 0 ≤ del)
    (R : F.FieldChain) (U A : ChainChart F) (t : ℝ) :
    supWeightedNorm S del R (chartMove U A t) ≤ supWeightedNorm S del R U + |t| * supWeightedNorm S del R A := by
  refine supWeightedNorm_le _ _ _ _ _ fun y0 => ?_
  refine (weightedNorm_chartMove_le S R U A t _ fun j x => (decayWeights_pos hL del 0 0 y0 j x).le).trans ?_
  exact add_le_add (weightedNorm_decay_le_supWeightedNorm S del hdel R U y0)
    (mul_le_mul_of_nonneg_left (weightedNorm_decay_le_supWeightedNorm S del hdel R A y0) (abs_nonneg t))
theorem supWeightedNorm_smul (S : Finset F.Cell) (hL : 0 < F.blockSide) (del : ℝ) (R : F.FieldChain)
    (A : ChainChart F) (t : ℝ) :
    supWeightedNorm S del R (chartMove (zeroChart F) A t) = |t| * supWeightedNorm S del R A := by
  unfold supWeightedNorm; rw [Real.mul_iSup_of_nonneg (abs_nonneg t)]; congr 1
  exact funext fun y0 => weightedNorm_smul S R A t _ fun j x => (decayWeights_pos hL del 0 0 y0 j x).le
def bondValues (S : Finset F.Cell) : ChartVector F →ₗ[ℝ] ChartCoordinates.ChartValues S where
  toFun x := ChartCoordinates.chartValues S (toChart x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem bondValues_eq_iff (S : Finset F.Cell) (x y : ChartVector F) :
    bondValues S x = bondValues S y ↔ ChartEqOnBonds S (toChart x) (toChart y) := by
  refine ⟨fun h => ?_, fun h => ChartCoordinates.chartValues_congr h⟩
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  exact ⟨fun b hb => congrFun h1 ⟨b, hb⟩, fun j hj c hc =>
    congrFun (congrFun h2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ⟨c, hc⟩⟩
theorem gaugeMap_zero (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) (s : F.Site 0) :
    gaugeMap S V R (fun _ _ => 0) s = 0 := congrFun (map_zero (GaugeMapLinear.gaugeMapLinear S V R)) s
def gaugeSliceSubmodule (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) :
    Submodule ℝ (ChartVector F) where
  carrier := {x | InGaugeSlice S V R x.1}
  add_mem' {x y} hx hy s hs := by
    have h := map_add (GaugeMapLinear.gaugeMapLinear S V R) (fun a i => (x.1 a i : ℍ[ℝ])) (fun a i => (y.1 a i : ℍ[ℝ]))
    exact (congrFun h s).trans ((congrArg₂ (· + ·) (hx s hs) (hy s hs)).trans (add_zero _))
  zero_mem' s _ := gaugeMap_zero S V R s
  smul_mem' t x hx s hs := by
    have h := map_smul (GaugeMapLinear.gaugeMapLinear S V R) t (fun a i => (x.1 a i : ℍ[ℝ]))
    exact (congrFun h s).trans ((congrArg (t • ·) (hx s hs)).trans (smul_zero _))
theorem mem_gaugeSliceSubmodule {S : Finset F.Cell} {V : F.GaugeField F.top} {R : F.GaugeField 0}
    {x : ChartVector F} : x ∈ gaugeSliceSubmodule S V R ↔ InGaugeSlice S V R (toChart x).fine := Iff.rfl
theorem classWeight_zero (p : F.Site 0) : classWeight F (fun _ => 0) 0 p = oneSiteWeights F := funext fun j => funext fun x => by
  simp [classWeight, oneSiteWeights]
theorem invertedWeights_one : invertedWeights (oneSiteWeights F) = oneSiteWeights F := by
  funext j x; simp [invertedWeights, oneSiteWeights]
end YangMills.Construction.CoordinateSeminorms
namespace YangMills.Construction
open BlockAverages CoordinateSeminorms
namespace CoordinateCutoffs
theorem sum_sum_cellBall_le (S : Finset F.Cell) (ρ : ℕ) (f : F.Cell → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ z ∈ S, ∑ y ∈ cellBall S z ρ, f y ≤ ((2 * ρ + 1 : ℕ) : ℝ) ^ 4 * ∑ y ∈ S, f y := by
  have e : ∑ z ∈ S, ∑ y ∈ cellBall S z ρ, f y = ∑ y ∈ S, ∑ _z ∈ cellBall S y ρ, f y := by
    refine Finset.sum_comm' fun z y => ?_
    simp only [cellBall, Finset.mem_filter, BlockLines.cellSupDist_comm z y, and_assoc, and_left_comm, and_comm]
  rw [e, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast BlockLines.card_cellBall_le S y ρ) (hf y)
end CoordinateCutoffs
namespace BlockAverages.SliceNorm
variable {S : Finset F.Cell}
theorem sum_localNorm_sq_le (R : F.FieldChain) (U : ChainChart F) (W : F.SiteWeights) :
    ∑ z ∈ S, localNorm S R U W z ^ 2 ≤ 2401 * (cellwiseL4Norm S (W 0) (fun x i => U.fine x i) ^ 2 +
        ∑ q ∈ plaquettesOver S S 0, (W 0 q.1 * ‖linearizedCurl (R 0) U.fine q‖) ^ 2 +
        ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1), (W (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2) := by
  let f (y : F.Cell) := localNormSq S {y} R U W
  have h := CoordinateCutoffs.sum_sum_cellBall_le S 3 f (fun _ => localNormSq_nonneg _ _ _ _ _)
  norm_num at h; simp only [localNorm, Real.sq_sqrt (localNormSq_nonneg _ _ _ _ _)]
  refine (Finset.sum_le_sum fun z _ => localNormSq_le_sum_singletons S _ R U W).trans (h.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [f, localNormSq, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := Finset.range (F.top - 1)), cellwiseL4Norm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
  simp only [sum_cell_plaquettes, sum_cell_bonds] <;> exact le_rfl
end BlockAverages.SliceNorm
end YangMills.Construction
end
