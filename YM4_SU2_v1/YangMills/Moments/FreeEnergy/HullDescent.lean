import YangMills.Flow.Towers.TheDrawsStandOnGroundsProof
import YangMills.Moments.FreeEnergy.MeansOfTheLocalHull
import YangMills.Moments.FreeEnergy.ReachOfAUnit
import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof
import YangMills.Moments.Correlations.LevelsOfARadiusProof
open scoped Classical
open MeasureTheory
open scoped unitInterval

namespace YangMills.Construction.HullTrees
open TorusFields TorusLumps TorusBlocks TorusBalls RenormalizationStepParameters StepReturn StepFloors WeightedResponses
section Geometry
variable {n : ℕ} [NeZero n]
private alias mem_plaquettesIn := _root_.YangMills.Construction.TorusLumps.mem_plaquettesIn_iff_forall_vertex
private theorem containsHotPlaquette_of_near {ℓ : TorusLumps.StepParameters} (hfit : ℓ.Admissible)
    (hLn : ℓ.side ∣ n) {V : TorusField n} {z s : TorusSite n} {m : ℕ} (hs : s ∈ torusHotSites ℓ V)
    (hd : TorusFields.supDist z s + 2 ^ 15 + 8 ≤ m) : ContainsHotPlaquette ℓ V (box z m) := by
  obtain ⟨l, hl, hsl⟩ := mem_torusHotSites_iff.mp hs
  obtain ⟨x, μ, ν, hlt, hσ, c, hc, rfl⟩ := (mem_torusHotLumps_iff ℓ hfit hLn V l).mp hl
  refine ⟨(x, μ, ν), mem_plaquettesIn.mpr ⟨hlt, fun q hq => ?_⟩, hσ⟩; rw [mem_box_iff]
  have h1 := _root_.YangMills.Construction.TorusLumps.supDist_lt_of_mem_torusHotLumps hfit hLn hl hsl (mem_torusLumpOf_self c)
  have h2 := _root_.YangMills.Construction.TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hc hq
  have h3 := TorusFields.supDist_via_pair q c s z
  rw [TorusFields.supDist_comm c s, TorusFields.supDist_comm s z] at h3; omega
end Geometry
private theorem coarseHull_site_descends {ℓ : TorusLumps.StepParameters} (hfit : ℓ.Admissible) {n : ℕ}
    [NeZero n] (hLn : ℓ.side ∣ n) {r r' : ℕ}
    (hr : 1 ≤ r) (hrr : r ≤ r' + 1) (hr' : 2 ^ 20 ≤ r') (bad : Finset (TorusBond (n * ℓ.side)))
    (Yt : Finset (TorusSite (n * ℓ.side))) (V : TorusField n) (z : TorusSite n)
    (hz : z ∈ coarseHull ℓ.side r r' bad Yt (thickening (2 * r') (torusHotSites ℓ V))) :
    ContainsHotPlaquette ℓ V (box z (4 * r')) ∨ (∃ b ∈ bad, parentBlock ℓ.side b.1 ∈ box z (4 * r')) ∨
      ∃ S : Finset (TorusSite (n * ℓ.side)), S.card = treeBranching ℓ.side ∧ S ⊆ Yt ∧
        (∀ a ∈ S, parentBlock ℓ.side a ∈ box z (2 * r')) ∧ Separated (40 * r) S := by
  refine or_iff_not_imp_left.mpr fun hH => or_iff_not_imp_left.mpr fun hB => ?_
  have hL16 : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  set C := thickening (2 * r') (torusHotSites ℓ V) with hC
  have off_C : ∀ y : TorusSite n, y ∈ C → 2 * r' < TorusFields.supDist z y + 2 ^ 15 + 8 := fun y hy => by
    obtain ⟨s, hs, hys⟩ := (mem_thickening _ _ _).mp hy
    have h1 := mt (containsHotPlaquette_of_near hfit hLn hs) hH
    have h2 := TorusFields.supDist_triangle z y s; omega
  obtain ⟨y₀, hy₀, hzy₀⟩ := (mem_thickening _ _ _).mp hz
  obtain ⟨p, hp, e1⟩ := ClusterExpansionOfAStep.attached_near_stored r bad Yt C hL16 hy₀
  obtain ⟨c, hc, hpc⟩ := ClusterExpansionOfAStep.attached_path_to_core r bad Yt C hp
  have hpY := ClusterExpansionOfAStep.attachedSites_subset r bad Yt C hp
  have e2 := (TorusFields.supDist_triangle z y₀ (parentBlock ℓ.side p)).trans (Nat.add_le_add hzy₀ e1)
  have e3 : r + 1 ≤ TorusFields.supDist (parentBlock ℓ.side p) (parentBlock ℓ.side c) := by
    have h1 := off_C _ (ClusterExpansionOfAStep.mem_sitesInBlocks.mp hc)
    have h2 := TorusFields.supDist_triangle z (parentBlock ℓ.side p) (parentBlock ℓ.side c); omega
  have e4 : ℓ.side * r ≤ TorusFields.supDist p c := by
    have h := (Nat.mul_le_mul_left _ e3).trans (mul_supDist_parentBlock_le hfit.L_odd p c)
    rwa [Nat.mul_succ, Nat.add_le_add_iff_right] at h
  have pick (i : Fin (treeBranching ℓ.side)) : ∃ a, a ∈ Yt ∧ parentBlock ℓ.side a ∈ box z (2 * r') ∧
      50 * r * (i : ℕ) ≤ TorusFields.supDist p a ∧ TorusFields.supDist p a ≤ 50 * r * (i : ℕ) + 10 * r := by
    have hi : 100 * (i : ℕ) ≤ ℓ.side := (Nat.mul_le_mul_left _ i.isLt.le).trans (Nat.mul_div_le ℓ.side 100)
    have hD2 := calc 2 * (50 * r * (i : ℕ)) = (100 * (i : ℕ)) * r := by ring
        _ ≤ ℓ.side * r := Nat.mul_le_mul_right _ hi
    have hLr : 2 ^ 16 * r ≤ ℓ.side * r := Nat.mul_le_mul_right _ hL16
    obtain ⟨a, haY, ha1, ha2⟩ := CellWindows.exists_supDist_near _ _ hpY hpc (50 * r * (i : ℕ)) (by omega)
    have hbl := (TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side p a).trans
      (Nat.add_le_add_right (show TorusFields.supDist p a / ℓ.side ≤ r from Nat.div_le_of_le_mul (by omega)) 1)
    have hza := (TorusFields.supDist_triangle z (parentBlock ℓ.side p) (parentBlock ℓ.side a)).trans
      (Nat.add_le_add e2 hbl)
    have hnC : parentBlock ℓ.side a ∉ C := fun hc => by
      have := off_C _ hc; omega
    have hnb : a ∉ bad.image Prod.fst := fun hb => by
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
      exact hB ⟨b, hb', mem_box_iff.mpr (by rw [TorusFields.supDist_comm]; omega)⟩
    refine ⟨a, ?_, mem_box_iff.mpr (by rw [TorusFields.supDist_comm]; omega), ha1, ha2⟩
    rcases Finset.mem_union.mp haY with h | h
    · exact (Finset.mem_union.mp h).resolve_left hnb
    · exact absurd (ClusterExpansionOfAStep.mem_sitesInBlocks.mp h) hnC
  choose a haYt hab ha1 ha2 using pick
  have hfar (i j : Fin (treeBranching ℓ.side)) (hij : i ≠ j) : 40 * r ≤ TorusFields.supDist (a i) (a j) := by
    wlog hlt : i < j generalizing i j
    · rw [TorusFields.supDist_comm]; exact this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    have hstep := Nat.mul_le_mul_left (50 * r) (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt); rw [Nat.mul_succ] at hstep
    have hdist := (ha1 j).trans (TorusFields.supDist_triangle p (a i) (a j))
    have := ha2 i; omega
  have hinj : Function.Injective a := fun ⦃i⦄ ⦃j⦄ hij => by
    by_contra hne; have := hfar i j hne
    rw [hij, TorusFields.supDist_self] at this; omega
  refine ⟨Finset.univ.image a, ?_, Finset.image_subset_iff.mpr (fun i _ => haYt i),
    Finset.forall_mem_image.mpr (fun ⦃i⦄ _ => hab i), ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · refine Finset.forall_mem_image.mpr fun ⦃i⦄ _ => ?_
    exact Finset.forall_mem_image.mpr fun ⦃j⦄ _ h => hfar i j (ne_of_apply_ne a h)
theorem unitOrSeparatedChildren_of_eventuallyFloorConditions : UnitOrSeparatedChildren := by
  refine HullTrees.EventuallyInParameters.of_floor fun Tb hD => ?_
  obtain ⟨y₂, hy₂⟩ := StepFloors.eventuallyAbove Tb hD (2 ^ 20) 1 (by norm_num) one_pos
  refine ⟨y₂, fun y hyy Kr hfit _ g β K m T u n _ hA w z hz => ?_⟩
  obtain ⟨-, -, -, hblock, -⟩ := hA.dimensions hD; have hLn := hblock.1
  have hbig : ∀ j ≤ K, 2 ^ 20 ≤ stageRange T j := fun j hj => by
    show 2 ^ 20 ≤ clusterRange (T.stage j).coupling
    exact_mod_cast (hy₂ _ (hyy.trans ((hA.chain.reads_flow.onFamily j hj).le_coupling))).range_ge
  cases u with
  | zero =>
    left; left
    have hb := hbig 0 (Nat.zero_le _)
    have hz' : z ∈ thickening (2 * stageRange T 0) (torusHotSites (Tb.stepParameters y) w) := hz
    exact match (mem_thickening _ _ _).mp hz' with | ⟨s, hs, hzs⟩ => containsHotPlaquette_of_near hfit hLn hs (by omega)
  | succ u =>
    have hu : u < K := hA.le
    have hb := hbig (u + 1) hA.le; have hb0 := hbig u hu.le
    have hrr : stageRange T u ≤ stageRange T (u + 1) + 1 := (hA.chain.reads_flow.onFamily u hu.le).isStep.2.2
    exact or_assoc.mpr (coarseHull_site_descends hfit hLn (by omega) hrr hb w.2.2.2
      (hullSet T u (n * (Tb.stepParameters y).side) w.1) w.2.2.1 z hz)
end YangMills.Construction.HullTrees

namespace YangMills.Construction.HullTrees
open TorusFields TorusLumps StepSettings StepCosts ChainNoise WeightedResponses LumpContours
namespace UnitIndicatorLocality
-- Hot
private theorem containsHotPlaquette_of_agree (ℓ : StepParameters) {n : ℕ} [NeZero n] {V V' : TorusField n}
    {B : Finset (TorusSite n)} (h : ∀ c : TorusBond n, c.1 ∈ B → c.1 + unitStep n c.2 ∈ B → V c.1 c.2 = V' c.1 c.2)
    : ContainsHotPlaquette ℓ V B ↔ ContainsHotPlaquette ℓ V' B := by
  refine exists_congr fun p => and_congr_right fun hp => ?_
  have hc : ∀ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ B := (Finset.mem_filter.1 hp).2.2
  rw [TorusFields.curvature_eq_on_vertices (W := V) (W' := V') (P := fun z => z ∈ B) (fun u i => h (u, i)) hc]
variable {ℓ : StepParameters}
-- Borel
private lemma measurableSet_containsHotPlaquette (u n : ℕ) [NeZero n] (B : Finset (TorusSite n)) :
    MeasurableSet {w : MarkedSample ℓ u n | ContainsHotPlaquette ℓ (topField ℓ u n w) B} := by
  have : {w : MarkedSample ℓ u n | ContainsHotPlaquette ℓ (topField ℓ u n w) B} =
      ⋃ p ∈ plaquettesIn B, {w | ℓ.threshold ≤ curvature (topField ℓ u n w) p.1 p.2.1 p.2.2} := by
    ext w; simp [ContainsHotPlaquette]
  refine this.symm ▸ Finset.measurableSet_biUnion _ fun p _ => ?_
  exact measurableSet_le measurable_const
    ((continuous_curvature p.1 p.2.1 p.2.2).measurable.comp (MarkedSample.measurable_topField ℓ u n))
private lemma measurableSet_containsBadBlock : ∀ (u n : ℕ) [NeZero n] (B : Finset (TorusSite n)),
    MeasurableSet {w : MarkedSample ℓ u n | ContainsBadBlock ℓ u n w B}
  | 0, _, _, _ => by simp [ContainsBadBlock]
  | s + 1, n, _, B => by
    exact (show Measurable fun w : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n => w.2.2.2 from
      measurable_snd.comp (measurable_snd.comp measurable_snd)) (MeasurableSpace.measurableSet_top
      (s := {bb : BondSet (n * ℓ.side) | ∃ b : TorusBond (n * ℓ.side),
        b ∈ (show Finset (TorusBond (n * ℓ.side)) from bb) ∧ parentBlock ℓ.side b.1 ∈ B}))
-- Unit
theorem badBond_iff_of_agree
    (hfit : ℓ.Admissible) (T : StageTower ℓ) (rule : NoiseRule ℓ) (hr : rule.IsAdmissible T) (s n : ℕ) [NeZero n]
    (Q : Finset (TorusSite n)) (hLn : ℓ.side ∣ n)
    (hR : 2 ^ 16 + ℓ.side ≤ stageRange T (s + 1)) (h1 : 2 ^ 16 ≤ stageRange T s)
    (h2 : stageRange T s ≤ 2 * stageRange T (s + 1))
    (W W' : TorusField (fineSide ℓ.side (s + 1) n)) (U U' : ChainNoise ℓ (s + 1) n)
    (hW : ∀ b : TorusBond (fineSide ℓ.side (s + 1) n), b.1 ∈ sitesUnder ℓ.side (s + 1) n Q →
      b.1 + unitStep (fineSide ℓ.side (s + 1) n) b.2 ∈ sitesUnder ℓ.side (s + 1) n Q → W b.1 b.2 = W' b.1 b.2)
    (hU : NoiseAgreeAbove ℓ (s + 1) n Q U U') (b : TorusBond (n * ℓ.side))
    (hQ : ∀ v, TorusFields.supDist v (parentBlock ℓ.side b.1) ≤ 3 * stageRange T (s + 1) → v ∈ Q) :
    b ∈ (show Finset (TorusBond (n * ℓ.side)) from (rule.chain T (s + 1) n W U).2.2.2) ↔
      b ∈ (show Finset (TorusBond (n * ℓ.side)) from (rule.chain T (s + 1) n W' U').2.2.2) := by
  have hL8 : 8 ≤ ℓ.side := le_trans (by norm_num) hfit.L_ge
  set r := stageRange T (s + 1) with hr'
  let P := HullTrees.box (parentBlock ℓ.side b.1) (2 * r + 2 ^ 15 + 3 + ℓ.side)
  have hnear (a) (ha : a ∈ P) (c) (hc : TorusFields.supDist c a ≤ 5) : c ∈ Q := by
    have : TorusFields.supDist a (parentBlock ℓ.side b.1) ≤ 2 * r + 2 ^ 15 + 3 + ℓ.side := mem_box_iff.1 ha
    exact hQ _ ((TorusFields.supDist_triangle c a (parentBlock ℓ.side b.1)).trans (by omega))
  have hPQ : thickening 5 P ⊆ Q := fun x hx =>
    Exists.elim ((mem_thickening _ _ _).1 hx) fun a ⟨ha, hd⟩ => hnear a ha x hd
  have hV := topField_depends rule T hr hL8 (s + 1) n P _ W W' U U' hPQ hW hU
  have hW₁ := topField_depends rule T hr hL8 s (n * ℓ.side) (sitesInBlocks ℓ.side P)
    (sitesInBlocks ℓ.side Q) W W' U.1 U'.1
    (thickening_sitesInBlocks_subset hL8 fun a ha c hc => hnear a ha c (by omega)) hW hU.1
  have e2 : (T.stage s).toStepSetup.frameReach = stageRange T s / 2 ^ 11 := rfl
  have hm : 0 < (T.stage s).toStepSetup.frameReach := by rw [e2]; omega
  have hinP (c) (hc : TorusFields.supDist c (parentBlock ℓ.side b.1) ≤ 2 * r + 2 ^ 15 + 3 + ℓ.side) : c ∈ P :=
    mem_box_iff.2 hc
  have hd : 2 * (T.stage s).toStepSetup.frameReach + 3 ≤ 2 * r + 2 ^ 15 + 3 + ℓ.side := by rw [e2]; omega
  have hmark := TorusFieldLocality.bondMark_eq_of_agree_on_parent_balls FrameLocality.frameCoordLocal_holds
    (R := (T.stage s).toStepSetup) hfit
    (V := topField ℓ (s + 1) n (rule.chain T (s + 1) n W U))
    (V' := topField ℓ (s + 1) n (rule.chain T (s + 1) n W' U'))
    (W := topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W U.1))
    (W' := topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W' U'.1)) b hm
    (fun c c1 c2 => hV c (hinP _ (c1.trans hd)) (hinP _ (c2.trans hd)))
    (fun c c1 c2 => hW₁ c (CongruentBoxes.mem_sitesInBlocks.2 (hinP _ (c1.trans (by omega))))
      (CongruentBoxes.mem_sitesInBlocks.2 (hinP _ (c2.trans (by omega)))))
  have hξ := hU.2.2.2 b (hQ _ (by rw [TorusFields.supDist_self]; omega))
  have e := mem_stepOutcome_bad_iff rule T s n (topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W U.1)) U.2 b
  refine e.trans (Iff.trans ?_ (mem_stepOutcome_bad_iff rule T s n
    (topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W' U'.1)) U'.2 b).symm)
  refine and_congr ?_ ?_
  · simp only [markedBonds, Finset.mem_filter]; refine and_congr Iff.rfl (not_congr ?_)
    exact TorusFieldLocality.mem_thickening_hotSites_iff_agree ℓ hfit hLn
      (r := 2 * r) (z := parentBlock ℓ.side b.1) fun c hs ht => hV c (hinP _ hs) (hinP _ ht)
  · exact hξ.symm ▸ not_congr (iff_of_eq (congrArg (fun t : ℝ => ((U'.2.2.2 b : unitInterval) : ℝ) < t) hmark))
private theorem isUnit_of_agree
    (hfit : ℓ.Admissible) (T : StageTower ℓ) (rule : NoiseRule ℓ) (hr : rule.IsAdmissible T) (u n : ℕ) [NeZero n]
    (z : TorusSite n) (hLn : ℓ.side ∣ n) (hR : 2 ^ 16 + ℓ.side ≤ stageRange T u)
    (hdown : ∀ s, u = s + 1 → 2 ^ 16 ≤ stageRange T s ∧ stageRange T s ≤ 2 * stageRange T u)
    (W W' : TorusField (fineSide ℓ.side u n)) (U U' : ChainNoise ℓ u n)
    (hW : ∀ b : TorusBond (fineSide ℓ.side u n), b.1 ∈ sitesUnder ℓ.side u n (HullTrees.box z (7 * stageRange T u)) →
      b.1 + unitStep (fineSide ℓ.side u n) b.2 ∈ sitesUnder ℓ.side u n (HullTrees.box z (7 * stageRange T u)) →
      W b.1 b.2 = W' b.1 b.2)
    (hU : NoiseAgreeAbove ℓ u n (HullTrees.box z (7 * stageRange T u)) U U')
    : IsUnit T u n (rule.chain T u n W U) z ↔ IsUnit T u n (rule.chain T u n W' U') z := by
  have hL8 : 8 ≤ ℓ.side := le_trans (by norm_num) hfit.L_ge; refine or_congr ?_ ?_
  · apply containsHotPlaquette_of_agree
    have hPQ : thickening 5 (HullTrees.box z (4 * stageRange T u)) ⊆ HullTrees.box z (7 * stageRange T u) :=
      fun x hx => by
        obtain ⟨a, ha, hd⟩ := (mem_thickening _ _ _).1 hx; have e1 := mem_box_iff.1 ha
        have e2 := _root_.YangMills.Construction.TorusFields.supDist_triangle x a z
        exact mem_box_iff.2 (by omega)
    exact topField_depends rule T hr hL8 u n _ _ W W' U U' hPQ hW hU
  · cases u with
    | zero => exact Iff.rfl
    | succ s =>
      obtain ⟨h1, h2⟩ := hdown s rfl; simp only [ContainsBadBlock]
      refine exists_congr fun b => and_congr_left fun hy =>
        badBond_iff_of_agree hfit T rule hr s n _ hLn hR h1 h2 W W' U U' hW hU b (fun v hv => ?_)
      have := mem_box_iff.1 hy
      exact mem_box_iff.2 ((TorusFields.supDist_triangle v (parentBlock ℓ.side b.1) z).trans (by omega))
end UnitIndicatorLocality
open UnitIndicatorLocality in
theorem unitIndicatorLocal_holds : unitIndicatorLocal := by
  refine HullTrees.EventuallyInParameters.of_floor fun Tb hdrawn => ⟨(((2 ^ 16 + Tb.side : ℕ) : ℝ) ^ 100), ?_⟩
  intro y hy1 Kr hfit _ g β K m T u n _ hat rule hrule hchain z
  have hrange : ∀ j ≤ K, 2 ^ 16 + (Tb.stepParameters y).side ≤ stageRange T j := fun j hj =>
    TorusLumps.le_clusterRange_of_nat_pow_le (hy1.trans (hat.chain.reads_flow.onFamily j hj).le_coupling)
  have hu := hat.le
  have hdown : ∀ s, u = s + 1 → 2 ^ 16 ≤ stageRange T s ∧ stageRange T s ≤ 2 * stageRange T u := by
    rintro s rfl
    have hnext : stageRange T s ≤ stageRange T (s + 1) + 1 := (hat.chain.reads_flow.onFamily s (by omega)).isStep.2.2
    have h1 := hrange s (by omega)
    have h2 := hrange (s + 1) hu; omega
  obtain ⟨-, -, -, hblock, n64⟩ := hat.dimensions hdrawn
  have hreads : DependsAbove (Tb.stepParameters y) u n (HullTrees.box z (7 * stageRange T u))
      (unitIndicator rule T u n z) := fun W W' U U' hW hU =>
    if_congr (isUnit_of_agree hfit T rule hrule u n z hblock.1 (hrange u hu) hdown W W' U U' hW hU) rfl rfl
  have hset : MeasurableSet {w | IsUnit T u n w z} :=
    (measurableSet_containsHotPlaquette u n _).union (measurableSet_containsBadBlock u n _)
  have hm : Measurable (unitIndicator rule T u n z) := by
    exact Measurable.ite (hchain hset) measurable_const measurable_const
  refine ⟨hset, fun G c hsub => ⟨hm, ⟨1, fun p => ?_⟩, fun p => ?_, hreads.mono hsub⟩⟩
  · unfold unitIndicator
    split_ifs <;> simp
  · unfold unitIndicator
    split_ifs <;> simp
end YangMills.Construction.HullTrees
