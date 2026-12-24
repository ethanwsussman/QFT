import YangMills.Polymers.Contours.ContoursFromBases
import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Contours.TopFieldOffTheHull
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastActionProof
open scoped Quaternion Classical
namespace YangMills.Construction
open BlockAverages LumpContours HoleSavings Holes PathHolonomy GroupMeans BondMeans CoreBondMeans
  SquareDescent ChainGauges ChainEnergies BondContours HoleFilling HoleBounds
namespace ContourMeans
variable {F : BlockFrame}
theorem mem_cutBelow {X : Finset F.Cell} {u : F.Cell} {x : F.Site F.depth} (hu : u ∈ X)
    (hx : x ∈ sitesBelow F.depth u) : x ∈ cutBelow F.depth X := Finset.mem_biUnion.2 ⟨u, hu, hx⟩
theorem fit_compare (Q Q' : ℍ[ℝ]) (V : UnitQuaternion) {C s D : ℝ} (hC : 0 < C)
    (hs : 0 < s) (hD : 0 ≤ D) (hQ : ‖Q‖ ≤ 1) (hQ' : 1 - ‖Q'‖ ≤ D / 8) (hd : ‖Q - Q'‖ ≤ D / 8) (hf : ‖Q‖ -
    (Q * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re ≤ C * s ^ 2) : ‖Q'‖ - (Q' * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re ≤
    ‖Q‖ - (Q * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re + (D * (Real.sqrt C * s) + D ^ 2) := by
  have eq (x : ℍ[ℝ]) : ‖x - (V : ℍ[ℝ])‖ ^ 2 = (1 - ‖x‖) ^ 2 + 2 * (‖x‖ - (x * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) := by
    rw [norm_sub_sq_real, Quaternion.inner_def, BlockAverages.norm_coe_unitQuaternion,
      show ((V⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (V : ℍ[ℝ]) from rfl]
    ring
  have hr : 1 - ‖Q‖ ≤ D / 4 := by
    linarith only [hQ', hd, (norm_sub_rev Q Q' ▸ norm_sub_norm_le Q' Q : ‖Q'‖ - ‖Q‖ ≤ ‖Q - Q'‖)]
  set t := Real.sqrt C * s
  have ht : 0 ≤ t := by positivity
  have he : t ^ 2 = C * s ^ 2 := by rw [show t = _ from rfl, mul_pow, Real.sq_sqrt hC.le]
  have hA : ‖Q - (V : ℍ[ℝ])‖ ≤ 2 * t + D / 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [eq Q, hf, he, sq_nonneg t, mul_nonneg ht hD, pow_le_pow_left₀ (sub_nonneg.mpr hQ) hr 2]
  have hB := (norm_sub_le_norm_sub_add_norm_sub Q' Q (V : ℍ[ℝ])); rw [norm_sub_rev Q' Q] at hB
  have hB' := pow_le_pow_left₀ (norm_nonneg _) (hB.trans (add_le_add hd le_rfl)) 2
  nlinarith only [hB', eq Q, eq Q', sq_nonneg (1 - ‖Q'‖), sq_nonneg D, mul_nonneg ht hD,
    mul_le_mul_of_nonneg_left hA hD, pow_le_pow_left₀ (sub_nonneg.mpr hQ) hr 2]
theorem meanDirection_eq_one {E : Type} (I : Finset E) (hI : I.Nonempty) (f : E → UnitQuaternion)
    (hf : ∀ e ∈ I, f e = 1) : meanDirection I f = 1 := by
  have e : quatAverage I (fun e => (f e : ℍ[ℝ])) = 1 := by
    refine Eq.trans ?_ (quatAverage_const I hI 1); unfold quatAverage; congr 1
    exact Finset.sum_congr rfl fun e he => congrArg (fun q : UnitQuaternion => (q : ℍ[ℝ])) (hf e he)
  rw [meanDirection, e]; simpa only [Quaternion.coe_one] using BlockAverages.polarUnit_coe (r := 1) one_pos
theorem card_cellBall_le (z : F.Cell) (r : ℕ) : (_root_.YangMills.Construction.LumpContours.cellBall z r).card ≤ (2 * r + 1) ^ 4 :=
  Finset.card_image_le.trans (by rw [LatticePaths.card_centredCube (⟨r, rfl⟩ : Odd (2 * r + 1))])
theorem width_bound {L : ℕ} (hL : 0 < L) (J₀ : ℕ) : (2 ^ 15 + 2 * Nat.sqrt L) * J₀ ≤ excludedWidth J₀ L := by
  have hs : 1 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by simpa)
  unfold excludedWidth excludedBoxSide
  rw [mul_right_comm 32770]; exact Nat.mul_le_mul_right J₀ (by omega)
theorem nearby_of_touches {F : BlockFrame} (hL : Odd F.blockSide) {g : LumpGrid F.blockSide}
    {a s θ : ℝ} {J₀ : ℕ} {D : HoleData F g a s θ J₀} {u : F.Cell} {x : F.Site F.depth}
    {l : Finset (F.Site F.depth)} (hl : l ∈ D.hotFineLumps) (hx : x ∈ sitesBelow F.depth u)
    (hz : x ∈ thicken (exclusionRadius F.blockSide J₀) l) : l ∈ nearbyLumps D.hotFineLumps u := by
  refine Finset.mem_filter.mpr ⟨hl, ?_⟩
  obtain ⟨w, hw, hd⟩ := (HoleSites.mem_thicken_iff _ _ _).mp hz
  have hw' : supDist x w ≤ 1 * F.blockSide := by
    rw [FrameDistance.supDist_comm, one_mul]
    exact hd.trans ((exclusionRadius_le _ _).trans (Nat.sqrt_le_self _))
  have hcell := cellSupDist_enclosingCell_le hL 1 x w hw'
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp; have ht := (lumpOf_facts hL g t).2.1
  rw [(LumpContours.mem_sitesBelow_iff hL _ _).mp hx, (LumpContours.mem_sitesBelow_iff hL _ _).mp (ht hw)] at hcell
  have hsub (T : Finset F.Cell) (hm : enclosingCell t ∈ T) : lumpOf g t ⊆ cutBelow F.depth T :=
    fun _ hz => mem_cutBelow hm (ht hz)
  exact hsub _ ((mem_cellBall_dist u 2 _).mpr (hcell.trans (by decide)))
theorem hole_covered {F : BlockFrame} (hL : Odd F.blockSide) {g : LumpGrid F.blockSide} {a s θ C : ℝ} {J₀ : ℕ}
    (hbox : excludedWidth J₀ F.blockSide < F.blockSide)
    {D : HoleData F g a s θ J₀} {idx o} (hS : D.IsHoleFamily C idx o)
    {u : F.Cell} {x : F.Site F.depth} (hx : x ∈ sitesBelow F.depth u) (hh : x ∈ holeSupport (D.holesAt C idx o)) :
    ∃ l ∈ nearbyLumps D.hotFineLumps u, x ∈ thicken (exclusionRadius F.blockSide J₀) l := by
  obtain ⟨H, hH, hxH⟩ := Finset.mem_biUnion.mp hh
  obtain ⟨k, hk, hK⟩ := Finset.mem_biUnion.mp hH
  obtain ⟨l, hlh, _, houter⟩ := hS.outer_witness k hk H hK
  have hrad : 2 * H.radius ≤ exclusionRadius F.blockSide J₀ := by
    rw [exclusionRadius, if_pos ((width_bound hL.pos J₀).trans_lt hbox)]
    apply Nat.le_sqrt.mpr; nlinarith [(hS.radius_bounds H hH).2]
  obtain ⟨z, hz, hd⟩ := (HoleSites.mem_thicken_iff _ _ _).mp (houter hxH)
  have hw := (HoleSites.mem_thicken_iff _ l x).mpr ⟨z, hz, hd.trans hrad⟩
  exact ⟨l, nearby_of_touches (D := D) hL hlh hx hw, hw⟩
end ContourMeans
end YangMills.Construction

variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction
open GaugeFixing (pathDisplacement)
open BlockAverages PathHolonomy LumpContours CornerBoxes
open LumpContours.BlockLevels (withinBlock_of_mem_centredCube mem_adjacent_blocks)
open GaugeFixing (partialOffset)
namespace BondContours
theorem axisPath_site_coords (j : ℕ) (x : F.Site j) (d : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (z : F.Site j)
    (hz : z ∈ pathSites x (axisPath d π)) :
    ∃ m : Fin 4, ∀ k, k ≠ m → z k = x k ∨ z k = (x + siteOfCoords j d : F.Site j) k := by
  let P (v : Fin 4 → ℤ) := ∃ m : Fin 4, ∀ k, k ≠ m → v k = 0 ∨ v k = d k
  have path : LatticePaths.AllAlong P 0 (axisPath d π) := by
    refine (LatticePaths.axisPath_traversal d π (P := P) ?_).1
    refine @fun i r hr => ⟨π i, fun k hk => ?_⟩
    rw [GaugeFixing.add_smul_single_apply, if_neg hk, add_zero]; unfold partialOffset
    split <;> simp
  refine GaugeFixing.pathSites_of_allAlong x (Q := fun v => ∃ m : Fin 4,
    ∀ k, k ≠ m → v k = x k ∨ v k = (x + siteOfCoords j d : F.Site j) k) ?_ path z hz
  rintro u ⟨m, hm⟩; refine ⟨m, fun k hk => ?_⟩
  rcases hm k hk with e | e <;> simp [siteOfCoords, e]
theorem mem_pathSites_of_mem_reversePath {j : ℕ} (P : List PathStep) :
    ∀ (x z : F.Site j), z ∈ pathSites (x + pathDisplacement j P) (reversePath P) → z ∈ pathSites x P := by
  intro x z hz
  have hp : GaugeFixing.PathWithin (pathSites x P).toFinset x P :=
    GaugeFixing.pathWithin_iff.mpr fun _ h => List.mem_toFinset.mpr h
  exact List.mem_toFinset.mp (GaugeFixing.pathWithin_iff.mp (GaugeFixing.pathWithin_reversePath P x hp) z hz)
theorem axisPath_from_base_mem_sitesBelow (hS : ∀ i, 64 ≤ F.extent i) (b : F.Cell → F.Site F.depth) (u : F.Cell)
    (hb : b u ∈ sitesBelow F.depth u) {ξ : Fin 4 → ℤ} (hξ : ξ ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    ∀ x ∈ pathSites (b u) (axisPath (minimalOffset (b u) (cellCentre F.depth u + siteOfCoords F.depth ξ)) π),
      x ∈ sitesBelow F.depth u := by
  obtain ⟨ob, hob, hby⟩ := exists_offset_of_mem_sitesBelow F.depth u hb
  rw [hby, ← GaugeFixing.refineSite_eq_cellCentre, BondMeans.minimalOffset_add_siteOfCoords hS _ hob hξ]
  exact axisPath_sites_mem_sitesBelow F.depth u (withinBlock_of_mem_centredCube hob)
    (withinBlock_of_mem_centredCube hξ) π
open Classical
theorem mostContoursGood :
  ∀ (F : BlockFrame) (J₀ Λ : ℕ) (S : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth)
    (c : F.Cell × Fin 4),
    Odd F.blockSide → (∀ i, 64 ≤ F.extent i) → IsBaseChoice J₀ S b →
    (∀ u ∈ ({c.1, c.1 + unitStep F.top c.2} : Finset F.Cell),
      ∀ Z ∈ excludedBoxes J₀ S c.1 ∪ excludedBoxes J₀ S (c.1 + unitStep F.top c.2),
        (Z ∩ sitesBelow F.depth u).Nonempty → Z ∈ excludedBoxes J₀ S u) →
    ∑ Z ∈ excludedBoxes J₀ S c.1, CornerBoxes.largestSide Z ≤ Λ →
    ∑ Z ∈ excludedBoxes J₀ S (c.1 + unitStep F.top c.2), CornerBoxes.largestSide Z ≤ Λ →
    (∀ e ∈ allContours F, ∀ x ∈ pathSites (b c.1) (contourPath b c e.1 e.2),
      x ∈ sitesBelow F.depth c.1 ∪ sitesBelow F.depth (c.1 + unitStep F.top c.2)) ∧
    ((allContours F).filter fun e => ¬ IsGoodContour J₀ S b c e.1 e.2).card ≤
      24 * (8 * (F.blockSide * (2 * Λ) ^ 3)) := by
  rintro F J₀ Λ h b ⟨y, i⟩ hL hS hB
  simp only
  set y' := y + unitStep F.top i with hy'; have hj : F.depth < F.top := by simp [BlockFrame.top]
  intro hsame hsum hsum'
  set Zs := excludedBoxes J₀ h y with hZs; set Zs' := excludedBoxes J₀ h y' with hZs'
  let A : (k : Fin 4) → Finset (ZMod (F.period F.depth k)) := fun k => ((Zs ∪ Zs').biUnion id).image fun z => z k
  have hA (k) : (A k).card ≤ 2 * Λ := by
    rw [show A k = (Zs ∪ Zs').biUnion (fun Z => Z.image fun z => z k) from Finset.biUnion_image]
    refine Finset.card_biUnion_le.trans ?_
    have hs (Z) : (Z.image fun z : F.Site F.depth => z k).card ≤ largestSide Z :=
      Finset.le_sup (f := fun i : Fin 4 => (Z.image fun x : F.Site F.depth => x i).card) (Finset.mem_univ k)
    calc ∑ Z ∈ Zs ∪ Zs', (Z.image fun z : F.Site F.depth => z k).card
        ≤ ∑ Z ∈ Zs ∪ Zs', largestSide Z := Finset.sum_le_sum fun Z _ => hs Z
      _ ≤ ∑ Z ∈ Zs, largestSide Z + ∑ Z ∈ Zs', largestSide Z := by
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      _ ≤ 2 * Λ := by omega
  let Bd : Fin 4 → F.Site F.depth → Finset (Fin 4 → ℤ) := fun m base =>
    (centredCube F.blockSide).filter fun ξ => ∀ k, k ≠ m → (base + siteOfCoords F.depth ξ : F.Site F.depth) k ∈ A k
  let ends : Finset F.Cell := {y, y'}; let pairs := ends ×ˢ (Finset.univ : Finset (Fin 4))
  let Bad := pairs.biUnion fun p => Bd p.2 (refineSite p.1)
  have hBad : Bad.card ≤ 8 * (F.blockSide * (2 * Λ) ^ 3) := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun p _ =>
      card_offsets_le hL (refineSite p.1) p.2 A (2 * Λ) hA).trans (Nat.mul_le_mul_right _ ?_)
    unfold pairs; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right 4 Finset.card_le_two
  -- On either leg every non-moving coordinate is at the base or at the
  -- offset. The base avoids every box meeting its block, so a box hit
  -- forces all three non-moving coordinates to be bad.
  have path (e) (he : e ∈ allContours F) (x) (hx : x ∈ pathSites (b y) (contourPath b (y, i) e.1 e.2)) :
      x ∈ sitesBelow F.depth y ∪ sitesBelow F.depth y' ∧ ∀ B ∈ Zs ∪ Zs', x ∈ B → e.1 ∈ Bad := by
    have hξ := (Finset.mem_product.1 he).1
    have leg (u) (hu : u ∈ ends) (hp : x ∈ pathSites (b u)
      (axisPath (minimalOffset (b u) (cellCentre F.depth u + siteOfCoords F.depth e.1)) e.2)) :
      x ∈ sitesBelow F.depth u ∧ ∀ B ∈ Zs ∪ Zs', x ∈ B → e.1 ∈ Bad := by
      have hxu := axisPath_from_base_mem_sitesBelow hS b u
        (TorusContours.mem_sitesBelow_of_isBaseChoice hL.pos hB u) hξ e.2 x hp
      refine ⟨hxu, fun B hBu hxB => ?_⟩
      have hBZ := hsame u hu B hBu ⟨x, Finset.mem_inter.2 ⟨hxB, hxu⟩⟩
      have active : ¬ (nearbyLumps h u = ∅ ∨ IsCrowded J₀ h u) := by
        rintro (he | he)
        · simp [TorusLumps.AwayFromLumps.excludedBoxes_eq_empty (J₀ := J₀) he] at hBZ
        · simp [excludedBoxes, he] at hBZ
      obtain ⟨m, hm⟩ := axisPath_site_coords F.depth _ _ _ _ hp
      refine Finset.mem_biUnion.2 ⟨(u, m), Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨hξ, fun k hk => ?_⟩⟩
      have e' := (hm k hk).resolve_left (((hB u).2 active).2 B hBZ x hxB k)
      rw [BondMeans.siteOfCoords_minimalOffset, ← GaugeFixing.refineSite_eq_cellCentre] at e'
      exact Finset.mem_image.2 ⟨x, Finset.mem_biUnion.2 ⟨B, hBu, hxB⟩,
        e'.trans (congrArg (fun z : F.Site F.depth => z k) (by simp))⟩
    unfold contourPath at hx; simp only at hx
    rcases mem_pathSites_append _ _ _ _ hx with h1 | h3
    · rcases mem_pathSites_append _ _ _ _ h1 with h1 | h2
      · exact (leg y (by simp [ends]) h1).imp_left (Finset.mem_union_left _)
      rw [BondMeans.baseLeg_end] at h2; obtain ⟨r, hr, rfl⟩ := mem_pathSites_replicate _ _ _ _ h2
      refine ⟨mem_adjacent_blocks F.depth hj hL y i (withinBlock_of_mem_centredCube hξ) r hr,
        fun B hBu hxB => Finset.mem_biUnion.2 ⟨(y, i), by simp [pairs, ends],
          Finset.mem_filter.2 ⟨hξ, fun k hk => ?_⟩⟩⟩
      refine Finset.mem_image.2 ⟨_, Finset.mem_biUnion.2 ⟨B, hBu, hxB⟩, ?_⟩
      simp [stepDisplacement, unitStep, siteOfCoords, Pi.single_apply, hk]
    · rw [BondMeans.baseContour_return] at h3
      exact (leg y' (by simp [ends]) (mem_pathSites_of_mem_reversePath _ _ _ h3)).imp_left (Finset.mem_union_right _)
  refine ⟨fun e he x hx => (path e he x hx).1, ?_⟩
  have hsub : ((allContours F).filter fun e => ¬ IsGoodContour J₀ h b (y, i) e.1 e.2) ⊆
      Bad ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4))) := fun e he => by
    obtain ⟨he, hng⟩ := Finset.mem_filter.1 he
    exact Finset.mem_product.2 ⟨Classical.byContradiction fun hn =>
      hng fun x hx B hB hxB => hn ((path e he x hx).2 B hB hxB), Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h24 : Nat.factorial 4 = 24 := rfl; exact h24.symm ▸ (by omega)
end BondContours
end YangMills.Construction

namespace YangMills.Construction
open BlockAverages PathHolonomy LumpContours BondMeans Holes HoleSavings BlockSites GroupMeans ChainGauges
  BondContours BlockTrees TurnedMeans SquareDescent
namespace CoreBondMeans
noncomputable def coreOscillation (L : ℕ) (C C₀ s : ℝ) : ℝ := 16 * blockGaugeBound * (L : ℝ) * coreCurvatureBound C C₀ s
private theorem exists_legRotation_near (hL : Odd F.blockSide) (hS : ∀ i, 64 ≤ F.extent i)
    (Wp : F.GaugeField F.depth) (b : F.Cell → F.Site F.depth) (y : F.Cell)
    (κ : ℝ) (hb : b y ∈ sitesBelow F.depth y) (hκ : blockCurvatureNorm Wp y ≤ κ) :
    ∃ T : UnitQuaternion, ∀ e ∈ allContours F, ‖((legRotation Wp b y e : UnitQuaternion) : ℍ[ℝ]) - (T : ℍ[ℝ])‖ ≤
        8 * blockGaugeBound * (F.blockSide : ℝ) * κ := by
  obtain ⟨ob, hob, hby⟩ := exists_offset_of_mem_sitesBelow F.depth y hb
  obtain ⟨γ, hγ⟩ := exists_blockGaugeBound.choose_spec.2 F Wp y κ hL hκ
  have near := @axisPath_in_block_gauge F Wp y γ κ (Real.sqrt_le_iff.mp hκ).1 hγ
  refine ⟨(γ (b y))⁻¹ * γ (refineSite y), fun e he => ?_⟩
  have hξ : e.1 ∈ centredCube F.blockSide := (Finset.mem_product.1 he).1
  have h1 := near hob hξ e.2; rw [← hby, ← baseLeg_eq_axisPath hS b y hob hby hξ] at h1
  have h2 := near (GaugeFixing.zero_mem_centredCube hL) hξ e.2
  simp only [GaugeFixing.siteOfCoords_zero, add_zero, sub_zero] at h2
  rw [← norm_mul_mul_sub_mul_mul (γ (b y)) _ _ (γ (refineSite y))⁻¹,
    mul_inv_cancel_left, mul_inv_cancel, Submonoid.coe_one]
  unfold legRotation; rw [← GaugeFixing.refineSite_eq_cellCentre]
  have hx := norm_coe_mul_sub_one_le (γ (b y) * pathHolonomy Wp (b y) (baseLeg b y e) *
    (γ (refineSite y + siteOfCoords F.depth e.1))⁻¹) (γ (refineSite y) * pathHolonomy Wp
    (refineSite y) (axisPath e.1 e.2) * (γ (refineSite y + siteOfCoords F.depth e.1))⁻¹)⁻¹
  rw [norm_coe_inv_sub_one] at hx
  refine le_trans ?_ ((hx.trans (add_le_add h1 h2)).trans_eq (by ring)); apply le_of_eq
  congr 3; group
theorem sitesBelow_union_subset_cutBelow {X : Finset F.Cell} {u v : F.Cell} (hu : u ∈ X) (hv : v ∈ X) :
    sitesBelow F.depth u ∪ sitesBelow F.depth v ⊆ cutBelow F.depth X :=
  Finset.union_subset (fun _ h => ContourMeans.mem_cutBelow hu h) (fun _ h => ContourMeans.mem_cutBelow hv h)
theorem coreBondMeanEstimate :
  ∀ (F : BlockFrame) (g : LumpGrid F.blockSide) (a s θ C C₀ : ℝ) (J₀ : ℕ) (D : HoleData F g a s θ J₀)
    (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth)
    (U2 : F.FieldChain) (c : F.Cell × Fin 4),
    Odd F.blockSide → HoleBounds.IsCubicTorus F 4096 → 0 < s → 0 < C → 0 < C₀ →
    excludedWidth J₀ F.blockSide < F.blockSide → 8 * (2 * excludedWidth J₀ F.blockSide) ^ 3 < F.blockSide ^ 3 →
    D.IsHoleFamily C idx o → D.IsHoleFillingChain C C₀ idx o U2 →
    c.1 ∈ D.coreCells C 5 → c.1 + unitStep F.top c.2 ∈ D.coreCells C 5 →
    LumpContours.contourMean J₀ D.hotFineLumps D.base (U2 F.depth) c =
      LumpContours.contourMean J₀ D.hotFineLumps D.base D.fineField c ∧
    ‖(((cellRotation (U2 F.depth) D.base c.1)⁻¹ : UnitQuaternion) : ℍ[ℝ]) *
          LumpContours.contourMean J₀ D.hotFineLumps D.base D.fineField c *
          ((cellRotation (U2 F.depth) D.base (c.1 + unitStep F.top c.2) : UnitQuaternion) : ℍ[ℝ]) -
          contourAverage (U2 F.depth) c‖ ≤ 12 * coreOscillation F.blockSide C C₀ s ^ 2 +
          14 * coreOscillation F.blockSide C C₀ s *
            (8 * (2 * excludedWidth J₀ F.blockSide : ℝ) ^ 3 / (F.blockSide : ℝ) ^ 3) ∧
      1 - ‖contourAverage (U2 F.depth) c‖ ≤ coreOscillation F.blockSide C C₀ s ^ 2 ∧
      ‖LumpContours.contourMean J₀ D.hotFineLumps D.base D.fineField c‖ ≤ 1 := by
  rintro F g a s θ C C₀ J₀ D idx o U2 ⟨y, i⟩ hL hT hs hC hC₀ hbox hbox3 hS hFi hy hy'; simp only at hy hy' ⊢
  set y' := y + unitStep F.top i with hy'd
  have hside (k) : 64 ≤ F.extent k := by rw [hT.1 k]; exact le_trans (by decide) hT.2
  have hLpos := hL.pos
  have hnc {u : F.Cell} {k : ℕ} (hu : u ∈ D.coreCells C k) (hk : 1 ≤ k) := D.not_isCrowded_of_mem_coreCells hk hu
  have hyball : y' ∈ cellBall y 1 := BlockLevels.add_mem_cellBall_one y _ (BlockLevels.abs_single_le_one i)
  have hyy : y ∈ cellBall y 1 := (mem_cellBall_dist y 1 y).2 (by rw [HoleSites.cellSupDist_self]; omega)
  have hcur0 := hFi.curvature_le y hy; generalize cellBall y 1 = B1 at hyball hyy hcur0
  have hlump (l) (hl : l ∈ D.hotFineLumps) : IsLump g l := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.1 hl
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hp; exact ⟨x, rfl⟩
  have hwidth (u : F.Cell) : ∑ Z ∈ excludedBoxes J₀ D.hotFineLumps u, CornerBoxes.largestSide Z ≤
      excludedWidth J₀ F.blockSide :=
    (CornerBoxes.width_excluded g J₀ D.hotFineLumps u hL hlump).trans
      ((Nat.mul_le_mul_right J₀ (by have := exclusionRadius_le F.blockSide J₀; omega)).trans
        (ContourMeans.width_bound hLpos J₀))
  have hadj (u v : F.Cell) (hu : u ∈ D.coreCells C 5) (hv : v ∈ D.coreCells C 5)
      (Z) (hZ : Z ∈ excludedBoxes J₀ D.hotFineLumps v)
      (hm : (Z ∩ sitesBelow F.depth u).Nonempty) : Z ∈ excludedBoxes J₀ D.hotFineLumps u := by
    rw [excludedBoxes, if_neg (hnc hv (by decide))] at hZ; rw [excludedBoxes, if_neg (hnc hu (by decide))]
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨x, hx⟩ := hm; obtain ⟨hz, hxu⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_image.mpr ⟨l, ContourMeans.nearby_of_touches (D := D) hL (Finset.mem_filter.mp hl).1 hxu hz, rfl⟩
  have hcore (u) (hu : u ∈ ({y, y'} : Finset F.Cell)) : u ∈ D.coreCells C 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hy')
  obtain ⟨hpath, hbad⟩ := mostContoursGood F J₀ (excludedWidth J₀ F.blockSide) D.hotFineLumps D.base
    (y, i) hL hside D.isBaseChoice (fun u hu Z hZ hm => (Finset.mem_union.1 hZ).elim
    (fun h => hadj u y (hcore u hu) hy Z h hm) (fun h => hadj u y' (hcore u hu) hy' Z h hm)) (hwidth y) (hwidth y')
  set Gd := (allContours F).filter fun e => IsGoodContour J₀ D.hotFineLumps D.base (y, i) e.1 e.2 with hGd
  have hcardI := card_allContours hL
  have hsplit : Gd.card + ((allContours F).filter fun e => ¬ IsGoodContour J₀ D.hotFineLumps D.base
    (y, i) e.1 e.2).card = (allContours F).card := Finset.card_filter_add_card_filter_not _
  have hbadlt : 24 * (8 * (F.blockSide * (2 * excludedWidth J₀ F.blockSide) ^ 3)) < F.blockSide ^ 4 * 24 := by
    suffices F.blockSide * (8 * (2 * excludedWidth J₀ F.blockSide) ^ 3) < F.blockSide * F.blockSide ^ 3 by nlinarith
    · exact Nat.mul_lt_mul_of_pos_left hbox3 hLpos
  have hGne : Gd.Nonempty := by rw [← Finset.card_pos]; omega
  have hused : usedContours J₀ D.hotFineLumps D.base (y, i) = Gd := by
    rw [usedContours, if_neg]; rintro (h1 | h1 | h1)
    · exact hnc hy (by norm_num) h1
    · exact hnc hy' (by norm_num) h1
    · rw [← hGd] at h1
      rw [h1] at hGne; simp at hGne
  set Wp := U2 F.depth with hWp; set κ := coreCurvatureBound C C₀ s with hκd
  set τ : ℝ := 8 * (2 * excludedWidth J₀ F.blockSide : ℝ) ^ 3 / (F.blockSide : ℝ) ^ 3 with hτd
  have hκ0 : 0 ≤ κ := mul_nonneg (Real.sqrt_nonneg _) hs.le
  have hLr : (0 : ℝ) < F.blockSide := by exact_mod_cast hLpos
  have hQcore : sitesBelow F.depth y ∪ sitesBelow F.depth y' ⊆ cutBelow F.depth (D.coreCells C 4) :=
    sitesBelow_union_subset_cutBelow (D.coreCells_anti (by decide) hy) (D.coreCells_anti (by decide) hy')
  have htop : ∑ p ∈ blockPairPlaquettes (y, i), plaquetteDefect Wp p ^ 2 ≤ κ ^ 2 := by
    have hsub : blockPairPlaquettes (y, i) ⊆ cutPlaquettes (cutBelow F.depth (B1 ∩ D.coreCells C 4)) := by
      exact @fun p hp => BlockLevels.cutPlaquettes_mono (sitesBelow_union_subset_cutBelow
        (Finset.mem_inter.2 ⟨hyy, D.coreCells_anti (by norm_num) hy⟩)
        (Finset.mem_inter.2 ⟨hyball, D.coreCells_anti (by norm_num) hy'⟩)) hp
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ?_
    refine hcur0.trans_eq ?_; rw [hκd, coreCurvatureBound, mul_pow, Real.sq_sqrt (by positivity)]
  have hcross (u : F.Cell) (hsub : sitesBelow F.depth u ⊆ sitesBelow F.depth y ∪ sitesBelow F.depth y') :
      blockCurvatureNorm Wp u ≤ κ := by
    refine Real.sqrt_le_iff.2 ⟨hκ0, le_trans ?_ htop⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (BlockLevels.cutPlaquettes_mono hsub) fun p _ _ => sq_nonneg _
  have hgoodW (e) (he : e ∈ usedContours J₀ D.hotFineLumps D.base (y, i)) :
      baseContourHolonomy Wp D.base (y, i) e = baseContourHolonomy D.fineField D.base (y, i) e := by
    rw [hused] at he; obtain ⟨heI, hgd⟩ := Finset.mem_filter.1 he
    let P := contourPath D.base (y, i) e.1 e.2; let Qp := (pathSites (D.base y) P).toFinset
    have hpath' (x) (hx : x ∈ Qp) : x ∈ sitesBelow F.depth y ∪ sitesBelow F.depth y' ∧
        x ∉ holeSupport (D.holesAt C idx o) := by
      have hx := List.mem_toFinset.mp hx
      have hp := hpath e heI x hx; refine ⟨hp, fun hh => ?_⟩
      have hcov (u) (hxu : x ∈ sitesBelow F.depth u) (hu : u ∈ D.coreCells C 5) :
          ∃ Z ∈ excludedBoxes J₀ D.hotFineLumps u, x ∈ Z := by
        obtain ⟨l, hl, hz⟩ := ContourMeans.hole_covered hL hbox hS hxu hh
        rw [excludedBoxes, if_neg (hnc hu (by decide))]; exact ⟨_, Finset.mem_image.mpr ⟨l, hl, rfl⟩, hz⟩
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨Z, hZ, hz⟩ := hcov y h hy; exact hgd x hx Z (Finset.mem_union_left _ hZ) hz
      · obtain ⟨Z, hZ, hz⟩ := hcov y' h hy'; exact hgd x hx Z (Finset.mem_union_right _ hZ) hz
    have hWb (b) (hb : b ∈ cutBonds Qp) : Wp b.1 b.2 = D.fineField b.1 b.2 := by
      obtain ⟨hx, hx'⟩ := mem_cutBonds.mp hb
      exact hFi.top_eq_off_holes b (BlockLevels.cutBonds_mono (fun z hz => hQcore (hpath' z hz).1) hb)
        (hpath' _ hx).2 (hpath' _ hx').2
    exact GaugeFixing.pathHolonomy_congr hWb P (D.base y)
      (GaugeFixing.pathWithin_iff.mpr fun _ hz => List.mem_toFinset.mpr hz)
  have hsubG : usedContours J₀ D.hotFineLumps D.base (y, i) ⊆ allContours F := hused.symm ▸ Finset.filter_subset _ _
  have hGne' : (usedContours J₀ D.hotFineLumps D.base (y, i)).Nonempty := hused.symm ▸ hGne
  have hshare : (((allContours F).card - Gd.card : ℕ) : ℝ) ≤ τ * (allContours F).card := by
    rw [← hsplit, Nat.add_sub_cancel_left, hsplit, hcardI]
    have h1 : (((allContours F).filter fun e => ¬ IsGoodContour J₀ D.hotFineLumps D.base (y, i) e.1 e.2).card : ℝ) ≤
      24 * (8 * ((F.blockSide : ℝ) * (2 * (excludedWidth J₀ F.blockSide : ℝ)) ^ 3)) := by
      exact_mod_cast hbad
    refine h1.trans (le_of_eq ?_); rw [hτd]
    push_cast; field_simp
  set η := 16 * blockGaugeBound * (F.blockSide : ℝ) * κ with hηd
  have hLκ : 0 ≤ (F.blockSide : ℝ) * κ := mul_nonneg hLr.le hκ0
  have hlegs (z) (hz : sitesBelow F.depth z ⊆ sitesBelow F.depth y ∪ sitesBelow F.depth y') :
      OscillationAtMost (allContours F) (legRotation Wp D.base z) η := by
    obtain ⟨T, hT⟩ := exists_legRotation_near hL hside Wp D.base z κ
      (TorusContours.mem_sitesBelow_of_isBaseChoice hL.pos D.isBaseChoice z) (hcross z hz)
    exact oscillationAtMost_of_near _ _ T _ η (by rw [hηd]; exact le_of_eq (by ring)) hT
  have hPc (e) (he : e ∈ allContours F) : ‖((contourHolonomy Wp (y, i) e : UnitQuaternion) : ℍ[ℝ]) - (pathHolonomy Wp
    (refineSite y) (List.replicate F.blockSide (i, true)) : UnitQuaternion)‖ ≤ 4 * ((F.blockSide : ℝ) * κ) := by
    have h := BondContours.contourHolonomy_deviation_sq_le F.depth (by simp [BlockFrame.top]) hL Wp (y, i) e he
    apply le_of_sq_le_sq _ (by positivity)
    refine h.trans ?_; rw [mul_pow, mul_pow]
    convert mul_le_mul_of_nonneg_left htop (by positivity : 0 ≤ 16 * (F.blockSide : ℝ) ^ 2) using 1
    ring
  have hOP : OscillationAtMost (allContours F) (contourHolonomy Wp (y, i)) η :=
    oscillationAtMost_of_near _ _ _ _ η (by
      rw [hηd]
      nlinarith only [hLκ, mul_le_mul_of_nonneg_right one_le_blockGaugeBound hLκ]) hPc
  let Pk := contourHolonomy Wp (y, i)
  have hturn (e) : legRotation Wp D.base y e * Pk e * (legRotation Wp D.base y' e)⁻¹ =
      baseContourHolonomy Wp D.base (y, i) e := by
    unfold legRotation
    rw [baseContourHolonomy_eq_mul, ← GaugeFixing.refineSite_eq_cellCentre, ← GaugeFixing.refineSite_eq_cellCentre]
    unfold Pk; rw [SquareDescent.OneLevel.contourHolonomy_eq _ (Nat.lt_succ_self _), hy'd]
    unfold SquareDescent.OneLevel.legHolonomy; group
  obtain ⟨M1, M2⟩ := turnedMeanEstimate_holds _ (allContours F) _ (legRotation Wp D.base y) (legRotation Wp D.base y')
    Pk η τ hsubG hGne' (hlegs y Finset.subset_union_left) (hlegs y' Finset.subset_union_right) hOP (by
      letI : DecidableEq ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) := fun a b => Classical.propDecidable (a = b)
      rw [Finset.card_sdiff_of_subset hsubG, hused]
      exact hshare)
  have eq : contourMean J₀ D.hotFineLumps D.base Wp (y, i) =
      contourMean J₀ D.hotFineLumps D.base D.fineField (y, i) := by
    unfold LumpContours.contourMean; congr 1
    exact Finset.sum_congr rfl fun e he => congrArg (fun u : UnitQuaternion => (u : ℍ[ℝ])) (hgoodW e he)
  simp_rw [hturn] at M1
  unfold Pk at M1 M2; rw [quatAverage_allContours Wp (y, i) hL] at M1 M2
  exact ⟨eq, by rwa [← eq], M2, GroupMeans.norm_quatAverage_unit_le_one _ hGne' _⟩
end CoreBondMeans
end YangMills.Construction

namespace YangMills.Construction
open BlockAverages LumpContours HoleSavings Holes PathHolonomy GroupMeans BondMeans CoreBondMeans
  SquareDescent ChainGauges ChainEnergies BondContours HoleFilling HoleBounds
attribute [local irreducible] _root_.YangMills.Construction.LumpContours.cellBall
namespace ContourMeans
theorem exists_meanMatchingChain
    (F : BlockFrame) (g : LumpGrid F.blockSide) (a s θ C C₀ ε Dn : ℝ) (J₀ : ℕ) (D : HoleData F g a s θ J₀)
    (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth)
    (U2 : F.FieldChain) (ha : 1 ≤ a) (hs : 0 < s) (hC : 0 < C) (hC₀ : 0 < C₀) (hL : Odd F.blockSide)
    (hTor : IsCubicTorus F 4096) (hbox : excludedWidth J₀ F.blockSide < F.blockSide)
    (hbox3 : 8 * (2 * excludedWidth J₀ F.blockSide) ^ 3 < F.blockSide ^ 3)
    (hS : D.IsHoleFamily C idx o) (hFi : D.IsHoleFillingChain C C₀ idx o U2)
    (hD0 : 12 * coreOscillation F.blockSide C C₀ s ^ 2 + 14 * coreOscillation F.blockSide C C₀ s *
            (8 * (2 * excludedWidth J₀ F.blockSide : ℝ) ^ 3 / (F.blockSide : ℝ) ^ 3) ≤ Dn / 8)
    (hDn0 : 0 ≤ Dn) (hA0 : 0 ≤ C₀ * C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀))
    (hn1 : C₀ * C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) +
      a * (Dn * (Real.sqrt C * s) + Dn ^ 2) * 9604 ≤ ε * s ^ 2)
    : ∃ U3 : F.FieldChain, D.IsFillingChain C ε (C + ε * (81 * J₀)) U3 := by
  have hLpos := hL.pos
  have hj : F.depth < F.top := by simp [BlockFrame.top]
  have ha0 : 0 ≤ a := by linarith
  let ρ := Dn * (Real.sqrt C * s) + Dn ^ 2
  have hρ0 : 0 ≤ ρ := by unfold ρ; positivity
  change C₀ * C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) + a * ρ * 9604 ≤ ε * s ^ 2 at hn1
  have hη2 : coreOscillation F.blockSide C C₀ s ^ 2 ≤ Dn / 8 := by
    have hη0 : 0 ≤ coreOscillation F.blockSide C C₀ s := by
      unfold coreOscillation coreCurvatureBound
      have hK : 0 < BlockTrees.blockGaugeBound := lt_of_lt_of_le zero_lt_one BlockTrees.one_le_blockGaugeBound
      positivity
    refine le_trans ?_ hD0
    exact le_add_of_le_of_nonneg (by linarith only [sq_nonneg (coreOscillation F.blockSide C C₀ s)]) (by positivity)
  set Wp := U2 F.depth with hWp; set gc : F.Cell → UnitQuaternion := cellRotation Wp D.base with hgc
  let gam : F.Site F.depth → UnitQuaternion := fun x => gc (enclosingCell x)
  obtain ⟨U3, hU3t, hU3n, hcost⟩ := gaugeChainPreservesEnergy F gam U2 D.topField hLpos
  change U3 F.depth = gaugeTransform gam Wp at hU3t
  have hgc1 (y) (q : nearbyLumps D.hotFineLumps y = ∅) : gc y = 1 := by
    have hby : D.base y = cellCentre F.depth y := (D.isBaseChoice y).1 (Or.inl q)
    refine meanDirection_eq_one _ (allContours_nonempty hL) _ fun e he => ?_
    have hξ : e.1 ∈ centredCube F.blockSide := (Finset.mem_product.1 he).1
    unfold legRotation baseLeg minimalOffset
    rw [hby, centeredOffset_after_translation (cellCentre F.depth y) hξ, mul_inv_cancel]
  have hgdown (y) : gam (_root_.YangMills.Construction.BlockAverages.refineSite y) = gc y := by
    refine congrArg gc ?_
    simpa only [siteOfCoords_zero, add_zero, BlockLevels.enclosingCell_cell hLpos] using
      BlockLines.enclosingCell_refineSite_add hL hj y (centredCube_origin hLpos)
  obtain ⟨he1, he2⟩ := energyOn_le_energyOver D ha0 hL
  have hfitb (c : F.Cell × Fin 4) (hc1 : c.1 ∈ D.coreCells C 5) (hc2 : c.1 + unitStep F.top c.2 ∈ D.coreCells C 5) :
      blockFit (_root_.YangMills.Construction.BlockAverages.gaugeTransform gam Wp) D.topField c ≤ D.topBondFit c +
        (if ¬ (nearbyLumps D.hotFineLumps c.1 = ∅ ∧
          nearbyLumps D.hotFineLumps (c.1 + unitStep F.top c.2) = ∅) then ρ else 0) := by
    obtain ⟨eq, m1, m2, m3⟩ := coreBondMeanEstimate F g a s θ C C₀ J₀ D idx o U2 c hL hTor hs hC hC₀ hbox hbox3
      hS hFi hc1 hc2
    have hcov := (gaugeCovarianceStatement_holds F F.depth hj hLpos).2.1 gam Wp c; rw [hgdown, hgdown] at hcov
    by_cases q : nearbyLumps D.hotFineLumps c.1 = ∅ ∧ nearbyLumps D.hotFineLumps (c.1 + unitStep F.top c.2) = ∅
    · rw [if_neg (not_not.2 q), add_zero]; unfold blockFit HoleData.topBondFit contourFit
      rw [hcov, hgc1 _ q.1, hgc1 _ q.2, ← eq,
        TorusLumps.AwayFromLumps.contourMean_eq_contourAverage hLpos hL Wp q.1 q.2
          ((D.isBaseChoice c.1).1 (Or.inl q.1)) ((D.isBaseChoice _).1 (Or.inl q.2))]
      simp
    · rw [if_pos q]; set Q := contourMean J₀ D.hotFineLumps D.base D.fineField c with hQ
      set P := _root_.YangMills.Construction.BlockAverages.contourAverage Wp c with hP
      set Q' := _root_.YangMills.Construction.BlockAverages.contourAverage (gaugeTransform gam Wp) c with hQ'
      set u := gc c.1 with hu; set v := gc (c.1 + unitStep F.top c.2) with hv
      change Q' = (u : ℍ[ℝ]) * P * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ]) at hcov
      have hbound : ‖((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) * Q * (v : ℍ[ℝ]) - P‖ ≤ Dn / 8 := m1.trans hD0
      have hQQ : ‖Q - Q'‖ ≤ Dn / 8 := by
        rw [← GaugeFixing.norm_coe_mul (u⁻¹ : UnitQuaternion), ← GaugeFixing.norm_mul_coe v, mul_sub, sub_mul, hcov]
        simp only [← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul]
        simp only [mul_assoc, GaugeFixing.coe_inv_mul_coe, mul_one]; simpa only [mul_assoc] using hbound
      have n2 : 1 - ‖Q'‖ ≤ Dn / 8 := by
        rw [hcov, GaugeFixing.norm_mul_coe, GaugeFixing.norm_coe_mul]; exact m2.trans hη2
      have hcS : c ∈ cutBonds D.cells := mem_cutBonds.2 ⟨(Finset.mem_filter.1 hc1).1, (Finset.mem_filter.1 hc2).1⟩
      have hsm := he2 (_root_.YangMills.Construction.LumpContours.cellBall c.1 3) c hcS
        (Or.inl ((mem_cellBall_dist _ 3 _).2 (by rw [HoleSites.cellSupDist_self]; omega)))
      have hf : 0 ≤ D.topBondFit c := HoleSavings.ExcitedCells.contourFit_nonneg _ _ _ _ _ _
      have hle : D.topBondFit c ≤ C * s ^ 2 := by
        have h1 := D.energyOver_lt_of_core (by decide) hc1; nlinarith only [h1, hsm, hf, ha]
      exact fit_compare Q Q' (D.topField c.1 c.2) hC hs hDn0 m3 n2 hQQ hle
  have l3 := ChainEnergies.cutChainEnergy_top_eq a hL
  obtain ⟨k1, -, k3⟩ := countsNearCut_holds F g a s θ C J₀ D idx o hL hTor hS
  have hbelow (X) (hX : X ⊆ D.coreCells C 5) : cutChainEnergy a F.top X U3 ≤
      D.energyOn X + ε * s ^ 2 * (D.nearbyFineLumps X).card := by
    have hX4 : X ⊆ D.coreCells C 4 := hX.trans (D.coreCells_anti (by decide))
    have hXS : X ⊆ D.cells := fun x hx => (Finset.mem_filter.1 (hX hx)).1
    have h1 := hFi.energy_le _ (BlockLevels.cutBelow_mono F.depth hX4)
    have hsum := Finset.sum_le_sum (s := cutBonds X) fun c hc =>
      hfitb c (hX (mem_cutBonds.mp hc).1) (hX (mem_cutBonds.mp hc).2)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [l3 X U3, hU3n, hcost, hU3t]
    rw [HoleData.energyOn, HoleData.chainSites, Finset.sdiff_inter_right_comm,
      Finset.inter_eq_right.mpr (BlockLevels.cutBelow_mono F.depth hXS)]
    have h2 := mul_le_mul_of_nonneg_left hsum ha0
    have c1 := (Nat.cast_le (α := ℝ)).mpr (k1 X)
    have c3 : (((cutBonds X).filter fun c =>
        ¬ (nearbyLumps D.hotFineLumps c.1 = ∅ ∧ nearbyLumps D.hotFineLumps (c.1 + unitStep F.top c.2) = ∅)).card : ℝ) ≤
        9604 * (D.nearbyFineLumps X).card := by exact_mod_cast k3 X
    have m1 := mul_le_mul_of_nonneg_left c1 hA0
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c3 hρ0) ha0
    linarith only [h1, h2, m1, m2, mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg (D.nearbyFineLumps X).card)]
  refine ⟨U3, hU3n, hbelow, fun y hy X hX => ?_, fun b hb q1 q2 => ?_⟩
  · obtain ⟨hXb, hX5⟩ := Finset.subset_inter_iff.mp hX
    have hXS : X ⊆ D.cells := fun x hx => (Finset.mem_filter.1 (hX5 hx)).1; have h1 := hbelow X hX5
    have hsub3 : X ⊆ _root_.YangMills.Construction.LumpContours.cellBall y 3 := fun x hx =>
      (mem_cellBall_dist y 3 x).2 (((mem_cellBall_dist y 1 x).1 (hXb hx)).trans (by norm_num))
    have hel := he1 X (_root_.YangMills.Construction.LumpContours.cellBall y 3) hXS hsub3
    have hsm := D.energyOver_lt_of_core (by decide) hy
    -- At most 81 cells contribute, each with fewer than J₀ nearby lumps.
    have hcount : (D.nearbyFineLumps X).card ≤ 81 * J₀ := by
      have hball : X.card ≤ 81 := (Finset.card_le_card hXb).trans (card_cellBall_le y 1)
      refine (Finset.card_biUnion_le_card_mul X (nearbyLumps D.hotFineLumps) J₀ ?_).trans
        (Nat.mul_le_mul_right J₀ hball)
      exact fun u hu => (Nat.lt_of_not_ge (D.not_isCrowded_of_mem_coreCells (by decide) (hX5 hu))).le
    have hcount' : ((D.nearbyFineLumps X).card : ℝ) ≤ 81 * J₀ := by exact_mod_cast hcount
    have hεs : 0 ≤ ε * s ^ 2 := (add_nonneg hA0 (by positivity)).trans hn1
    linarith only [h1, hel, hsm, mul_le_mul_of_nonneg_left hcount' hεs]
  · have off {x : F.Site F.depth} (hq : nearbyLumps D.hotFineLumps (enclosingCell x) = ∅) :
        x ∉ holeSupport (D.holesAt C idx o) := fun hh => by
      obtain ⟨l, hl, _⟩ := hole_covered hL hbox hS ((LumpContours.mem_sitesBelow_iff hL x _).mpr rfl) hh
      simp [hq] at hl
    have hsub : D.coreCells C 5 ⊆ D.coreCells C 4 := D.coreCells_anti (by decide)
    have hbond : Wp b.1 b.2 = D.fineField b.1 b.2 :=
      hFi.top_eq_off_holes b (BlockLevels.cutBonds_mono (BlockLevels.cutBelow_mono F.depth hsub) hb) (off q1) (off q2)
    rw [hU3t]; simp only [gaugeTransform, gam, hgc1 _ q1, hgc1 _ q2, hbond, inv_one, mul_one, one_mul]
end ContourMeans
open ContourMeans Filter Topology in
theorem HoleFilling.holesFilled_holds (hF : holesAwayFromBadCellsStatement)
    : holesFilledStatement := by
  intro a ε Θ C J₀ ha hε _ hC hJ₀; have hJ : 1 ≤ J₀ := by omega
  obtain ⟨C₀, hC₀, hFJ⟩ := hF; obtain ⟨hgrow, L₁, hF1⟩ := hFJ J₀ hJ
  -- Fix the allowed first-order error before choosing the side and the field size.
  have small : ∀ᶠ d in 𝓝[>] (0 : ℝ), a * (d * Real.sqrt C + d ^ 2) * 9604 < ε / 2 := by
    have ht : ContinuousWithinAt (fun d : ℝ => a * (d * Real.sqrt C + d ^ 2) * 9604)
        (Set.Ioi 0) 0 := by fun_prop
    exact ht.tendsto.eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨d, hfit, hd⟩ := (small.and self_mem_nhdsWithin).exists; change 0 < d at hd
  have hK : 0 < BlockTrees.blockGaugeBound := lt_of_lt_of_le zero_lt_one BlockTrees.one_le_blockGaugeBound
  let b := 16 * BlockTrees.blockGaugeBound * Real.sqrt (C₀ * C)
  let r := 8 * (2 * excludedBoxSide J₀ : ℝ) ^ 3
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * C₀ * C / ε + J₀); obtain ⟨L₂, h₂⟩ := hgrow m
  obtain ⟨L₃, h₃⟩ := exists_nat_ge ((16 * 14 * b * r / d) ^ 2)
  refine ⟨C + ε * (81 * J₀), by positivity, L₁ + L₂ + L₃ + (4 * excludedBoxSide J₀ + 1) ^ 2, fun L hL hL0 g => ?_⟩
  obtain ⟨-, hF2⟩ := hF1 L hL (by omega); obtain ⟨s₁, hs₁, hF3⟩ := hF2 g a C ha hC
  have h4box : 4 * excludedWidth J₀ L < L := by
    have hmin : (4 * excludedBoxSide J₀ + 1) ^ 2 ≤ L := by omega
    have hsq : 4 * excludedBoxSide J₀ + 1 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by simpa [pow_two] using hmin)
    rw [excludedWidth, ← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (by omega : 4 * excludedBoxSide J₀ < Nat.sqrt L)
      (by omega)).trans_le (Nat.sqrt_le L)
  have hbox3 : 8 * (2 * excludedWidth J₀ L) ^ 3 < L ^ 3 := by
    convert Nat.pow_lt_pow_left h4box (by decide : 3 ≠ 0) using 1
    ring
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL.pos
  refine ⟨min s₁ (d / (16 * 12 * (b * L) ^ 2)), by positivity, fun s hs hs0 F D hFL hTor _ => ?_⟩
  obtain ⟨hss₁, hQuad⟩ := le_min_iff.mp hs0; obtain ⟨idx, o, U2, hS, hFi⟩ := hF3 s hs hss₁ (Θ * s) F D hFL hTor
  subst hFL; let den : ℝ := (topScaleIndex J₀ F.blockSide : ℝ) - J₀
  have hden : 2 * C₀ * C / ε ≤ den := by
    unfold den; rw [le_sub_iff_add_le]; exact hm.trans (Nat.cast_le.mpr (h₂ _ (by omega)))
  have hden0 : 0 < den := lt_of_lt_of_le (by positivity) hden
  refine exists_meanMatchingChain F g a s (Θ * s) C C₀ ε (d * s) J₀ D idx o U2 ha hs
    hC hC₀ hL hTor (by omega) hbox3 hS hFi ?_ (by positivity)
    (show 0 ≤ C₀ * C * s ^ 2 / den by positivity) ?_
  · have hosc : coreOscillation F.blockSide C C₀ s = b * F.blockSide * s := by
      unfold b coreOscillation coreCurvatureBound; ring
    rw [hosc]
    set q := Real.sqrt (F.blockSide : ℝ) with hq; have hq0 : 0 < q := by positivity
    have hqq : q * q = (F.blockSide : ℝ) := Real.mul_self_sqrt hLr.le
    have hsize : 16 * 14 * b * r ≤ d * q := by
      rw [mul_comm d, ← div_le_iff₀ hd]; exact Real.le_sqrt_of_sq_le (h₃.trans (Nat.cast_le.mpr (by omega)))
    have hwidth : 8 * (2 * excludedWidth J₀ F.blockSide : ℝ) ^ 3 ≤ r * q ^ 3 := by
      have hx : (Nat.sqrt F.blockSide : ℝ) ≤ q := Real.nat_sqrt_le_real_sqrt
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3) hr)
      unfold r excludedWidth; push_cast; exact le_of_eq (by ring)
    have hbad : 14 * (b * F.blockSide * s) *
        (8 * (2 * excludedWidth J₀ F.blockSide : ℝ) ^ 3 / (F.blockSide : ℝ) ^ 3) ≤ d * s / 16 := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwidth (by positivity)) (by positivity)).trans ?_
      calc
        _ = (16 * 14 * b * r) * s / (16 * q) := by rw [← hqq]; field_simp
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith only [mul_le_mul_of_nonneg_right hsize hs.le]
    rw [le_div_iff₀ (by positivity)] at hQuad; linarith only [hbad, mul_le_mul_of_nonneg_right hQuad hs.le]
  · have hA : C₀ * C * s ^ 2 / den ≤ ε / 2 * s ^ 2 := by
      rw [div_le_iff₀ hden0]
      rw [div_le_iff₀ hε] at hden; linarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg s)]
    unfold den at hA; linarith only [hA, mul_le_mul_of_nonneg_right hfit.le (sq_nonneg s)]
end YangMills.Construction
