import YangMills.Polymers.Contours.TreesOfABlock
import YangMills.Polymers.Contours.MirrorOfABox
import YangMills.Polymers.Contours.AdmissionEqualInBoxes
import YangMills.Polymers.Contours.SegmentOfConvexLaws
open scoped Classical
noncomputable section
namespace YangMills.Construction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace InBoxTransfer
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts CongruentBoxes BlockOffsets
variable {n : ℕ} [sizeNonzero : NeZero n]
theorem fineSite_eq_blockCentre_add {L : ℕ} [NeZero L] (Z : TorusSite n) (h o : Fin 4 → ℤ) :
    (fineSite L Z h o : TorusSite (n * L)) = blockCentre L Z + siteOfInt (fun i => (L : ℤ) * h i + o i) := by
  rw [blockCentre_add_siteOfInt]; funext i; simp only [fineSite, siteOfInt]
  push_cast; ring_nf
theorem chartCoord_fineSite_congr {R : StepSetup} {n' : ℕ} [NeZero n']
    {Y : TorusSite n} {Y' : TorusSite n'} {V : TorusField n} {V' : TorusField n'}
    {W : TorusField (n * R.params.side)} {W' : TorusField (n' * R.params.side)}
    {k : ℕ} {a o : Fin 4 → ℤ} {i : Fin 4} (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (ha : OffsetInBox k a) (hb : OffsetInBox k (a + Pi.single i 1)) (ho : o ∈ centredCube R.params.side)
    (hW : ∀ b v, OffsetInBox k b → v ∈ centredCube R.params.side → ∀ j,
      W (fineSite R.params.side Y b v) j = W' (fineSite R.params.side Y' b v) j)
    (hV : V (Y + siteOfInt a) i = V' (Y' + siteOfInt a) i) : chartCoord R.params V W (fineSite R.params.side Y a o, i) =
      chartCoord R.params V' W' (fineSite R.params.side Y' a o, i) := by
  have hg {b v} (h : OffsetInBox k b) (hv : v ∈ centredCube R.params.side) :
    BlockTrees.blockGauge R.params.side W (fineSite R.params.side Y b v) =
    BlockTrees.blockGauge R.params.side W' (fineSite R.params.side Y' b v) := gaugeAt_fineSite_eq_of_axial
    (R := R) (W := W) (W' := W') (Y := Y) (Y' := Y') (kk := b) hodd hv (fun z j hz _ _ => hW b z h hz j)
  rw [BlockTrees.chartCoord_eq, BlockTrees.chartCoord_eq]
  simp only
  rw [hg ha ho, hW a o ha ho i, fineSite_add_unitStep, fineSite_add_unitStep,
    parentBlock_fineSite hodd Y a o ho, parentBlock_fineSite hodd Y' a o ho, hV]
  simp only [isCrossingBond_fineSite_iff hodd hn Y a o ho i, isCrossingBond_fineSite_iff hodd hn' Y' a o ho i]
  by_cases h : o + Pi.single i 1 ∈ centredCube R.params.side
  · rw [hg ha h]
  · rw [fineSite_wrap, fineSite_wrap, hg hb (mem_centredCube_after_crossing hodd ho h)]
end InBoxTransfer
namespace ClusterExpansionOfAStep.InnerSupports
open BlockAverages LumpContours TorusFields CongruentBoxes
variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] in
theorem offsetInBox_refinedRadius_of_block (hodd : Odd L) {N : ℕ} {h o : Fin 4 → ℤ} (hh : OffsetInBox N h)
    (ho : o ∈ centredCube L) : OffsetInBox (refinedRadius L N) (fun i => (L : ℤ) * h i + o i) := fun i => by
  have hL := side_pos_int (L := L)
  rw [refinedRadius, Nat.cast_add, Nat.cast_mul, natCast_half hodd]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_le.mpr ((LumpContours.CutAction.mem_centredCube L o).mp ho i)))
  rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left (hh i) hL.le
end ClusterExpansionOfAStep.InnerSupports
namespace CoarseFactorLocality
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts
open ColdStepAtMirrorFrames hiding StepParameters
open CongruentBoxes CongruentAdmission CongruentStates BlockPlaces
section Cutoff
variable {ρ : ℝ} {p : ℝ → ℝ}
theorem cutoffFactor_le_one (hρ : 0 < ρ) (hp : IsCutoff ρ p) {u : ℝ} (h0 : 0 ≤ u) : cutoffFactor ρ p u ≤ 1 :=
  (hp.cutoffFactor_nonneg_le_one h0).2
theorem cutoffFactor_nonneg (u : ℝ) : 0 ≤ cutoffFactor ρ p u := ite_nonneg (Real.exp_pos _).le le_rfl
end Cutoff
-- Sites
variable {n n' : ℕ} [NeZero n] [NeZero n'] {L : ℕ} [NeZero L]
theorem torusSiteInFrame_blockSite_eq (w : TorusSite n) (o : BlockOffset L) : torusSiteInFrame (stepBlockFrame L n) 0
    (blockSite w o : TorusSite (n * L)) = siteAtOffset (torusSiteInFrame (stepBlockFrame L n) 1 w)
    (refinedOffset L 0 o) := torusSiteInFrame_blockSite (n := n) (L := L) 0 w o
theorem toTorusSite_siteAtOffset (w : TorusSite n) (o : BlockOffset L) (u : Fin 4 → ℤ) :
    toTorusSite (n * L) (siteAtOffset (torusSiteInFrame (stepBlockFrame L n) 1 w) u : (stepBlockFrame L n).Site 0) =
      blockSite w o + siteOfInt (u - refinedOffset L 0 o) := by
  have hp := BlockTrees.stepBlockFrame_period_zero (L := L) (n := n)
  erw [← TopLevelSites.toTorusSite_torusSiteInFrame hp (blockSite w o), torusSiteInFrame_blockSite_eq,
    ← TopLevelSites.toTorusSite_add_siteOfCoords hp]
  congr 1; unfold siteAtOffset
  erw [add_assoc, ← BlockAverages.siteOfCoords_add (F := stepBlockFrame L n) 0 (refinedOffset L 0 o) _,
    add_comm (refinedOffset L 0 o), sub_add_cancel]
  rfl

theorem mem_image_torusSiteInFrame {S : Finset (TorusSite (n * L))} {s : (stepBlockFrame L n).Site 0}
    [DecidableEq ((stepBlockFrame L n).Site 0)] :
    s ∈ S.image (torusSiteInFrame (stepBlockFrame L n) 0) ↔ toTorusSite (n * L) s ∈ S := by
  simpa only [Finset.map_eq_image] using!
    (Finset.mem_map_equiv (s := S) (f := TopLevelSites.torusSiteEquiv (BlockTrees.stepBlockFrame_period_zero (L := L) (n := n))) (b := s))
theorem cellOffset_blockSite (hL : Odd L) (h2 : 2 ≤ n) (t : ℕ) (w : TorusSite n) (o : BlockOffset L) :
    cellOffset (F := torusFrame L t n) (torusSiteInFrame (torusFrame L t n)
    (torusFrame L t n).depth (blockSite w o : TorusSite (n * L))) = refinedOffset L 0 o :=
  (congrArg (cellOffset (F := torusFrame L t n)) (torusSiteInFrame_blockSite (n := n) (L := L) t w o)).trans
    (BlockOffsets.cellOffset_offset (F := torusFrame L t n) hL (fun _ => h2) _ _ (refinedOffset_mem_centredCube hL o))
theorem abs_refinedOffset_le (hL : Odd L) (o : BlockOffset L) (i : Fin 4) : |refinedOffset L 0 o i| ≤ (L : ℤ) := by
  have h := offsetInBox_refinedOffset hL (m := 0) (a := 0) (by intro k; simp) o i
  exact h.trans (by unfold refinedRadius; omega)
theorem abs_sub_refinedOffset_le (hL : Odd L) {u : Fin 4 → ℤ} (hu : OffsetInBox (3 * L) u) (o : BlockOffset L)
    (i : Fin 4) : |(u - refinedOffset L 0 o) i| ≤ 4 * (L : ℤ) := by
  rw [Pi.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (hu i) (abs_refinedOffset_le hL o i)).trans (by omega))
theorem blockBaseWeight_eq_of_agree (hblocks : BlockDataIsLocal) {ℓ : StepParameters} (hfit : ℓ.Admissible)
    (h16 : 16 ≤ n) (h16' : 16 ≤ n') {W : TorusField (n * ℓ.side)} {W' : TorusField (n' * ℓ.side)}
    {S : Finset (TorusSite (n * ℓ.side))} {S' : Finset (TorusSite (n' * ℓ.side))} (w : TorusSite n)
    (w' : TorusSite n') (o : BlockOffset ℓ.side) (hW : ∀ (e : Fin 4 → ℤ) (k : Fin 4), (∀ j, |e j| ≤ 4 * (ℓ.side : ℤ)) →
      W (blockSite w o + siteOfInt e) k = W' (blockSite w' o + siteOfInt e) k)
    (hS : ∀ e : Fin 4 → ℤ, (∀ j, |e j| ≤ 4 * (ℓ.side : ℤ)) →
      (blockSite w o + siteOfInt e ∈ S ↔ blockSite w' o + siteOfInt e ∈ S')) :
    blockBaseWeight ℓ (frameHotLumps ℓ S W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 w)
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 (blockSite w o)) =
      blockBaseWeight ℓ (frameHotLumps ℓ S' W') (torusSiteInFrame (stepBlockFrame ℓ.side n') 1 w')
        (torusSiteInFrame (stepBlockFrame ℓ.side n') 0 (blockSite w' o)) := by
  have hag (u : Fin 4 → ℤ) (k : Fin 4) (hu : OffsetInBox (3 * ℓ.side) u)
    (hu' : OffsetInBox (3 * ℓ.side) (u + Pi.single k 1)) : readAtLevel (stepBlockFrame ℓ.side n) 0 W
    (siteAtOffset (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 w) u) k = readAtLevel
    (stepBlockFrame ℓ.side n') 0 W' (siteAtOffset (torusSiteInFrame (stepBlockFrame ℓ.side n') 1 w') u) k := by
    have e := hW _ k (abs_sub_refinedOffset_le hfit.L_odd hu o)
    rwa [← toTorusSite_siteAtOffset w o u, ← toTorusSite_siteAtOffset w' o u] at e
  obtain ⟨hc, hm⟩ := hblocks ℓ hfit n n' h16 h16' _ _ _ _ hag
    (S.image (torusSiteInFrame (stepBlockFrame ℓ.side n) 0))
    (S'.image (torusSiteInFrame (stepBlockFrame ℓ.side n') 0)) (fun u hu => by
      refine mem_image_torusSiteInFrame.trans (Iff.trans ?_ mem_image_torusSiteInFrame.symm)
      have e := hS _ (abs_sub_refinedOffset_le hfit.L_odd hu o)
      rw [← toTorusSite_siteAtOffset w o u, ← toTorusSite_siteAtOffset w' o u] at e
      exact e)
  unfold blockBaseWeight frameHotLumps HoleOnTori.stepHotLumps
  rw [torusSiteInFrame_blockSite_eq, torusSiteInFrame_blockSite_eq]
  have he := hm _ (refinedOffset_mem_centredCube hfit.L_odd o)
  split_ifs with h h' h''
  · exact congrArg (fun c : ℕ => 1 / (c : ℝ)) hc
  · exact (h' (he.mp h)).elim
  · exact (h (he.mpr h'')).elim
  · rfl
end CoarseFactorLocality

namespace TorusFieldLocality
open TorusFields TorusLumps StepSettings StepCosts BlockAverages LumpContours FrameLocality
private theorem supDist_step_to_le {n : ℕ} [NeZero n] (x y : TorusSite n) (k : Fin 4) :
    TorusFields.supDist (x + TorusFields.unitStep n k) y ≤ TorusFields.supDist x y + 1 := by
  have htri := TorusFields.supDist_triangle_left (x + TorusFields.unitStep n k) x y
  have hstep := TorusFields.supDist_add_unitStep_le x k; omega

theorem bondMark_eq_of_agree_on_parent_balls (hframe : FrameCoordLocal)
    {R : StepSetup} (hfit : R.params.Admissible) {n : ℕ} [NeZero n] {V V' : TorusField n}
    {W W' : TorusField (n * R.params.side)} (b : TorusBond (n * R.params.side)) (hm : 0 < R.frameReach)
    (hv : ∀ c : TorusBond n, TorusFields.supDist c.1 (parentBlock R.params.side b.1) ≤ 2 * R.frameReach + 3 →
      TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) (parentBlock R.params.side b.1) ≤ 2 * R.frameReach + 3 →
      V c.1 c.2 = V' c.1 c.2)
    (hw : ∀ c : TorusBond (n * R.params.side),
      TorusFields.supDist (parentBlock R.params.side c.1) (parentBlock R.params.side b.1) ≤ 1 →
      TorusFields.supDist (parentBlock R.params.side (c.1 + TorusFields.unitStep _ c.2)) (parentBlock R.params.side b.1) ≤ 1 →
      W c.1 c.2 = W' c.1 c.2) : bondMark R V W b = bondMark R V' W' b := by
  let y := parentBlock R.params.side b.1
  have hcoarse (x i) (hx : TorusFields.supDist x y ≤ R.frameReach) : V x i = V' x i :=
    hv (x, i) (by change TorusFields.supDist x y ≤ _; omega)
      ((supDist_step_to_le x y i).trans (by omega))
  have hf : frameCoord R.params R.anchorRadius R.depth R.frameReach V b =
      frameCoord R.params R.anchorRadius R.depth R.frameReach V' b := by
    by_cases hbig : 4 * R.frameReach + 5 < n
    · refine hframe R.params R.anchorRadius R.depth R.frameReach n n V V' b b hfit hm hbig hbig rfl rfl ?_
      intro c hc; apply hcoarse
      rw [TorusFields.supDist_comm]; exact TorusFields.supDist_add_le_of_offsetInBox _ hc.1
    · have hall (x : TorusSite n) : TorusFields.supDist x y ≤ 2 * R.frameReach + 3 := by
        have : TorusFields.supDist x y ≤ n / 2 := (supDist_le_iff _ _ _).mpr fun i => ZMod.natAbs_valMinAbs_le _
        omega
      rw [(funext fun x => funext fun i => hv (x, i) (hall _) (hall _) : V = V')]
  have hc := BlockTrees.chartCoord_eq_on_blocks R.params hfit.L_odd
    (fun x => TorusFields.supDist x y ≤ 1) V (W := W) (W' := W') (fun x i => hw (x, i)) b
    (by rw [TorusFields.supDist_self]; omega) (by
      rw [TorusFields.supDist_comm]
      exact BlockPlaces.supDist_parentBlock_le_one (L := R.params.side) (by have := hfit.L_ge; omega) _ _
        (TorusFields.supDist_add_unitStep_le _ _))
  have he := hcoarse y b.2 (by rw [TorusFields.supDist_self]; omega)
  unfold bondMark; rw [hf, hc, BlockTrees.chartCoord_eq, BlockTrees.chartCoord_eq, he]
end TorusFieldLocality

namespace CoarseFactorLocality
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts
open ColdStepAtMirrorFrames hiding StepParameters
open CongruentBoxes CongruentAdmission CongruentStates BlockPlaces
section Matched
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n'] {V : TorusField n} {V' : TorusField n'}
  {X : Finset (TorusSite n)} {X' : Finset (TorusSite n')} {y : TorusSite n} {y' : TorusSite n'} {m : ℕ}
theorem le_of_ballInBox {ρ : ℕ} {a : Fin 4 → ℤ} (h : BallInBox m ρ a) : ρ ≤ m := by
  have h1 := h (fun _ => (ρ : ℤ)) (fun i => by simp)
  have h2 := h (fun _ => -(ρ : ℤ)) (fun i => by simp)
  have a1 := abs_le.mp (h1 0); have a2 := abs_le.mp (h2 0)
  simp only [Pi.add_apply] at a1 a2; omega
theorem sixteen_le_of_isBlockTorusSide {ℓ : StepParameters} (hfit : ℓ.Admissible) (hb : IsBlockTorusSide ℓ n) :
    16 ≤ n := by
  have := lt_of_isBlockTorusSide hfit hb; omega
section Pair
variable {p : CoarseState R n} {p' : CoarseState R n'}
  (K : MatchedRecords R V V' X X' p p' y y' m) (A : p.IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X)
include K A
theorem field_eq_near_zone {a : Fin 4 → ℤ} (ha : OffsetInBox m a) (hz : y + siteOfInt a ∈ p.markedZone)
    (g : Fin 4 → ℤ) (i : Fin 4) (hg : BondOffsetInBox (R.nextRange / 2) (g, i)) :
    V (y + siteOfInt a + siteOfInt g) i = V' (y' + siteOfInt a + siteOfInt g) i := by
  have hd := K.ballsInBox_controlRegion A a ha hz
  have hin (e : Fin 4 → ℤ) (he : ∀ k, |e k| ≤ ((R.nextRange / 2 : ℕ) : ℤ)) : y + siteOfInt (a + e) ∈ X := by
    rw [add_siteOfInt_add, A.eq_thickening]; exact add_siteOfInt_mem_thickening hz he
  rw [← add_siteOfInt_add, ← add_siteOfInt_add]; refine K.agree (a + g, i) ⟨hd g hg.1, ?_⟩ (hin g hg.1) ?_
  · change OffsetInBox m (a + g + Pi.single i 1); rw [add_assoc]; exact hd _ hg.2
  · rw [bondFrom_fst_add_unitStep]; change y + siteOfInt (a + g + Pi.single i 1) ∈ X
    rw [add_assoc a]; exact hin _ hg.2
omit K A in
theorem refinedCentre_add_eq_blockSite (w : TorusSite n) (h : Fin 4 → ℤ) : refinedCentre R w + siteOfInt h =
      blockSite (w + siteOfInt (coarseOffset R.params.side h)) (offsetInBlock R.params.side h) := by
  have := blockSite_parentBlock_siteOffset (L := R.params.side)
    (refinedCentre R w + siteOfInt h : TorusSite (n * R.params.side))
  rw [parentBlock_blockCentre_add, siteOffset_blockCentre_add] at this; exact this.symm
theorem four_mul_side_le_interactionRadius : 4 * R.params.side ≤ localityRadius R := by
  have h1 := K.wellPosed.range_ge_side
  unfold localityRadius; omega
theorem bondMark_eq_of_matched (hframe : FrameLocality.FrameCoordLocal) {h : Fin 4 → ℤ} (hh : OffsetInBox
    (refinedBox R m) h) (hin : refinedCentre R y + siteOfInt h ∈ sitesInBlocks R.params.side p.markedZone)
    (i : Fin 4) : bondMark R V p.storedField (refinedCentre R y + siteOfInt h, i) =
    bondMark R V' p'.storedField (refinedCentre R y' + siteOfInt h, i) := by
  have hR := K.wellPosed; have hfit := hR.admissible
  have ha : OffsetInBox m (coarseOffset R.params.side h) := (offsetInBox_refinedRadius_iff K.side_odd).mp hh
  have hz : y + siteOfInt (coarseOffset R.params.side h) ∈ p.markedZone := by
    simpa only [parentBlock_blockCentre_add] using ClusterExpansionOfAStep.mem_sitesInBlocks.mp hin
  have hball := K.ballsInBox_controlRegion A _ ha hz
  have e₁ := refinedCentre_add_eq_blockSite (R := R) y h
  have e₂ := refinedCentre_add_eq_blockSite (R := R) y' h
  have hr1 := hR.range_le; have hr2 := hR.range_ge_side
  have hr3 := hfit.L_ge; have hr4 := hR.nextRange_ge
  have hbond : BondOffsetInBox (R.nextRange / 2) ((0 : Fin 4 → ℤ), i) := by
    refine ⟨fun k => by simp; omega, fun k => ?_⟩
    by_cases hki : k = i <;> simp [hki] <;> omega
  have hc : chartCoord R.params V p.storedField (refinedCentre R y + siteOfInt h, i) =
      chartCoord R.params V' p'.storedField (refinedCentre R y' + siteOfInt h, i) := by
    obtain ⟨a, o, hbox, ho, e, ea⟩ := InBoxTransfer.exists_split_of_offsetInBox K.side_odd hh
    have hstep : OffsetInBox m (a + Pi.single i 1) := by
      rw [← ea]; apply hball; simpa only [zero_add] using! hbond.2
    change chartCoord R.params V p.storedField (blockCentre R.params.side y + siteOfInt h, i) =
      chartCoord R.params V' p'.storedField (blockCentre R.params.side y' + siteOfInt h, i)
    rw [e, ← InBoxTransfer.fineSite_eq_blockCentre_add, ← InBoxTransfer.fineSite_eq_blockCentre_add]
    refine InBoxTransfer.chartCoord_fineSite_congr (R := R) K.side_odd K.two_le K.symm.two_le hbox hstep ho ?_ ?_
    · intro b v hb hv j
      rw [InBoxTransfer.fineSite_eq_blockCentre_add, InBoxTransfer.fineSite_eq_blockCentre_add]
      exact K.recordsAgree.storedField_eq K.side_odd
        (ClusterExpansionOfAStep.InnerSupports.offsetInBox_refinedRadius_of_block K.side_odd hb hv) j
    · simpa [siteOfInt_zero_offset, ea] using field_eq_near_zone K A ha hz 0 i hbond
  have hside := le_of_ballInBox hball
  have hs := K.box_lt; have hs' := K.box_lt'
  have hm₀ : R.frameReach = R.range / 2 ^ 11 := rfl
  have hf : frameCoord R.params R.anchorRadius R.depth R.frameReach V (refinedCentre R y + siteOfInt h, i) =
      frameCoord R.params R.anchorRadius R.depth R.frameReach V' (refinedCentre R y' + siteOfInt h, i) := by
    refine hframe R.params R.anchorRadius R.depth R.frameReach n n' V V' _ _ hfit (by omega) (by omega) (by omega)
      rfl ?_ ?_
    · show cellOffset (F := torusFrame R.params.side R.depth n) (torusSiteInFrame (torusFrame R.params.side R.depth n)
        (torusFrame R.params.side R.depth n).depth (refinedCentre R y + siteOfInt h)) = cellOffset
        (F := torusFrame R.params.side R.depth n') (torusSiteInFrame (torusFrame R.params.side R.depth n')
        (torusFrame R.params.side R.depth n').depth (refinedCentre R y' + siteOfInt h))
      rw [e₁, e₂, cellOffset_blockSite K.side_odd K.two_le, cellOffset_blockSite K.side_odd K.symm.two_le]
    · show FieldsAgreeNear V V' (parentBlock R.params.side (refinedCentre R y + siteOfInt h))
        (parentBlock R.params.side (refinedCentre R y' + siteOfInt h)) R.frameReach
      rw [parentBlock_blockCentre_add, parentBlock_blockCentre_add]; intro b hb
      have hle : ((R.frameReach : ℕ) : ℤ) ≤ ((R.nextRange / 2 : ℕ) : ℤ) := by
        exact_mod_cast (show R.frameReach ≤ R.nextRange / 2 by omega)
      exact field_eq_near_zone K A ha hz b.1 b.2 ⟨fun k => (hb.1 k).trans hle, fun k => (hb.2 k).trans hle⟩
  unfold bondMark; rw [hc, hf]
end Pair
section Parts
variable {q : CoarseState R n} {q' : CoarseState R n'}
  (K : MatchedRecords R V V' X X' (q.restrict X) (q'.restrict X') y y' m)
  (A : (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X)
include K A
theorem markFactor_eq_of_matched (hframe : FrameLocality.FrameCoordLocal) :
    markFactorProduct V q X = markFactorProduct V' q' X' := by
  unfold markFactorProduct; have hS := K.congruent_sitesInBlocks A
  refine prod_common_indices (fun b : (Fin 4 → ℤ) × Fin 4 =>
      OffsetInBox (refinedBox R m) b.1 ∧
        refinedCentre R y + siteOfInt b.1 ∈ sitesInBlocks R.params.side (q.restrict X).markedZone)
    (bondFrom (refinedCentre R y)) (bondFrom (refinedCentre R y')) ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b ha hb e
    exact Prod.ext (eq_of_add_siteOfInt_eq K.refinedBox_lt ha.1 hb.1 (congrArg Prod.fst e)) (by have he := congrArg Prod.snd e; exact he)
  · intro a b ha hb e
    exact Prod.ext (eq_of_add_siteOfInt_eq K.symm.refinedBox_lt ha.1 hb.1 (congrArg Prod.fst e)) (by have he := congrArg Prod.snd e; exact he)
  · rintro ⟨x, i⟩ hb
    have hx : x ∈ sitesInBlocks R.params.side (q.restrict X).markedZone :=
      ClusterExpansionOfAStep.mem_sitesInBlocks.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2.1
    obtain ⟨a, ha, rfl⟩ := hS.1 x hx; exact ⟨(a, i), ⟨ha, hx⟩, rfl⟩
  · rintro ⟨x, i⟩ hb
    have hx : x ∈ sitesInBlocks R.params.side (q'.restrict X').markedZone :=
      ClusterExpansionOfAStep.mem_sitesInBlocks.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2.1
    obtain ⟨a, ha, rfl⟩ := hS.2.1 x hx; exact ⟨(a, i), ⟨ha, (hS.2.2 a ha).mpr hx⟩, rfl⟩
  · rintro ⟨a, i⟩ ⟨ha, hx⟩; rw [Finset.mem_inter, Finset.mem_inter]
    exact and_congr (K.mem_markedBonds_iff A ha i) (K.mem_bondsOverBlocks_iff A ha hx i)
  · rintro ⟨a, i⟩ ⟨ha, hx⟩ _; have hm := bondMark_eq_of_matched K A hframe ha hx i
    exact if_congr (K.recordsAgree.mem_storedBadBonds_iff K.side_odd ha i) (congrArg (1 - ·) hm) hm
theorem baseFactorProduct_eq_of_matched (hblocks : BlockDataIsLocal) :
    baseFactorProduct q X = baseFactorProduct q' X' := by
  have hfit := K.wellPosed.admissible; unfold baseFactorProduct
  refine prod_congruent_sites K.box_lt K.box_lt' K.recordsAgree.markedZone_congruent _ _ ?_
  · intro a ha hw; have hst := K.recordsAgree.markAt_eq a ha
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (ClusterExpansionOfAStep.mem_controlRegion.mp hw)
    have hs' : (q'.restrict X').markAt (y' + siteOfInt a) = some s := hst ▸ hs; simp only [hs, hs']
    have hb₁ : OffsetInBox (refinedBox R m) (refinedOffset R.params.side a s.basePoint) :=
      offsetInBox_refinedOffset K.side_odd ha _
    have hin : refinedCentre R y + siteOfInt (refinedOffset R.params.side a s.basePoint) ∈
        sitesInBlocks R.params.side (q.restrict X).markedZone := by
      rwa [ClusterExpansionOfAStep.mem_sitesInBlocks, parentBlock_blockCentre_add, coarseOffset_refinedOffset]
    have h4 := four_mul_side_le_interactionRadius K A
    have hfour : ∀ e : Fin 4 → ℤ, (∀ j, |e j| ≤ 4 * (R.params.side : ℤ)) →
        OffsetInBox (refinedBox R m) (refinedOffset R.params.side a s.basePoint + e) := fun e he =>
      K.ballsInBox_sitesInBlocks' A _ hb₁ hin e fun j => (he j).trans (by exact_mod_cast h4)
    refine blockBaseWeight_eq_of_agree hblocks hfit (sixteen_le_of_isBlockTorusSide hfit K.isBlockTorusSide)
      (sixteen_le_of_isBlockTorusSide hfit K.isBlockTorusSide') _ _ s.basePoint (fun e k he => ?_) (fun e he => ?_)
    · rw [blockSite_add_eq, blockSite_add_eq, ← add_siteOfInt_add, ← add_siteOfInt_add]
      exact K.recordsAgree.storedField_eq K.side_odd (hfour e he) k
    · rw [blockSite_add_eq, blockSite_add_eq, ← add_siteOfInt_add, ← add_siteOfInt_add]
      exact (K.congruent_sitesInBlocks A).2.2 _ (hfour e he)
end Parts
theorem coarseFactor_eq_of_matched {q : CoarseState R n} {q' : CoarseState R n'}
    (hframe : FrameLocality.FrameCoordLocal) (hblocks : BlockDataIsLocal) (K : MatchedRecords R V V' X X'
    (q.restrict X) (q'.restrict X') y y' m) : coarseFactor V q X = coarseFactor V' q' X' := by
  unfold coarseFactor admissibilityIndicator
  by_cases A : (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X
  · unfold clusterFactorProduct
    rw [if_pos A, if_pos (K.isAdmissibleOn' A), K.prod_clusterFactor_eq A,
      markFactor_eq_of_matched K A hframe, baseFactorProduct_eq_of_matched K A hblocks]
  · have hn : ¬ (q'.restrict X').IsAdmissibleCoarseState (hotNeighbourhoodOn R X' V') X' :=
      fun h => A (K.symm.isAdmissibleOn' h)
    simp [A, hn]
variable {Y : Finset (TorusSite n)} {Y' : Finset (TorusSite n')} {ω : Y → CoarseLabel R.labels.Ω R.params.side}
theorem markAt_eq_of_label_eq {ω' : Y' → CoarseLabel R.labels.Ω R.params.side}
    {z : TorusSite n} {z' : TorusSite n'} (m1 : z ∈ Y) (m2 : z' ∈ Y') (e : ω ⟨z, m1⟩ = ω' ⟨z', m2⟩) :
    CoarseState.markAt (⟨Y, ω⟩ : CoarseState R n) z = CoarseState.markAt (⟨Y', ω'⟩ : CoarseState R n') z' := by
  simp only [CoarseState.markAt, dif_pos m1, dif_pos m2, e]
theorem recordsAgree_of_labelsAgree {ω' : Y' → CoarseLabel R.labels.Ω R.params.side}
    (hX : X ⊆ Y) (hX' : X' ⊆ Y') (hbox : CongruentInBoxes X X' y y' m) (hl : LabelsAgreeNear Y Y' ω ω' y y' m X) :
    RecordsAgree (CoarseState.restrict (⟨Y, ω⟩ : CoarseState R n) X)
      (CoarseState.restrict (⟨Y', ω'⟩ : CoarseState R n') X') y y' m := by
  refine ⟨fun a ha => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [ClusterExpansionOfAStep.markAt_restrict, ClusterExpansionOfAStep.markAt_restrict]
    refine if_ctx_congr (hbox.2.2 a ha) (fun h' => ?_) (fun _ => rfl)
    have h := (hbox.2.2 a ha).mpr h'; exact markAt_eq_of_label_eq (hX h) (hX' h') (hl a ha (hX h) (hX' h') h)
  · refine hbox.1 z ?_; by_contra h; simp [ClusterExpansionOfAStep.markAt_restrict, h] at hz
  · refine hbox.2.1 z ?_; by_contra h; simp [ClusterExpansionOfAStep.markAt_restrict, h] at hz
end Matched
-- Top
variable {R : StepSetup}
theorem coarseFactorExpansion_eq (R : StepSetup) (n : ℕ) [NeZero n] (V : TorusField n) (Y X : Finset (TorusSite n))
    (ω : Y → CoarseLabel R.labels.Ω R.params.side) :
    coarseFactorExpansion R n V Y ω X = coarseFactor V (⟨Y, ω⟩ : CoarseState R n) X := dif_neg (NeZero.ne n)
theorem blockBaseWeight_mem_unit {n : ℕ} (h : Finset (Finset ((stepBlockFrame R.params.side n).Site 0)))
    (y : (stepBlockFrame R.params.side n).Cell) (z : (stepBlockFrame R.params.side n).Site 0) :
    0 ≤ blockBaseWeight R.params h y z ∧ blockBaseWeight R.params h y z ≤ 1 := by
  unfold blockBaseWeight; split_ifs with hz
  · have hc : 1 ≤ (baseSitesAt R.params.baseDepth h y).card := Finset.card_pos.mpr ⟨z, hz⟩
    have hc' : (1 : ℝ) ≤ ((baseSitesAt R.params.baseDepth h y).card : ℝ) := by exact_mod_cast hc
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hc'⟩
  · exact ⟨le_refl _, zero_le_one⟩
private theorem prod_mem_unit {ι : Type} {S : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ (∏ i ∈ S, f i) ∧ (∏ i ∈ S, f i) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i hi => (h i hi).1, Finset.prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩
theorem coarseFactor_bounds {n : ℕ} [NeZero n] (hexp : R.HasExpansions) (hbf : IsBlockTorusSide R.params
    (n * R.params.side)) (hp : IsCutoff R.ballRadius R.barrierFn) (V : TorusField n) (q : CoarseState R n)
    (X : Finset (TorusSite n)) : 0 ≤ coarseFactor V q X ∧ coarseFactor V q X ≤ clusterFactorProduct q X := by
  have hl : 0 ≤ clusterFactorProduct q X := Finset.prod_nonneg fun _ _ => hexp.2.factor_nonneg _ hbf _ _ _ _
  obtain ⟨t0, t1⟩ : 0 ≤ admissibilityIndicator V q X ∧ admissibilityIndicator V q X ≤ 1 := by
    unfold admissibilityIndicator
    split_ifs <;> norm_num
  obtain ⟨m0, m1⟩ : 0 ≤ markFactorProduct V q X ∧ markFactorProduct V q X ≤ 1 :=
    ClusterExpansionOfAStep.prod_marks_bounds R hp V (q.restrict X).storedField
      (markedBonds R (hotNeighbourhoodOn R X V) ∩ bondsOverBlocks R.params.side (q.restrict X).markedZone)
      (q.restrict X).storedBadBonds
  obtain ⟨b0, b1⟩ : 0 ≤ baseFactorProduct q X ∧ baseFactorProduct q X ≤ 1 := by
    refine prod_mem_unit fun y _ => ?_
    cases (q.restrict X).markAt y with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some s => exact blockBaseWeight_mem_unit (R := R) (n := n) _ _ _
  unfold coarseFactor; refine ⟨by positivity, ?_⟩
  calc admissibilityIndicator V q X * clusterFactorProduct q X * markFactorProduct V q X * baseFactorProduct q X
      ≤ 1 * clusterFactorProduct q X * 1 * 1 := by gcongr
    _ = clusterFactorProduct q X := by ring
-- Read
variable {n : ℕ} [NeZero n] {V V' : TorusField n} {X : Finset (TorusSite n)}
theorem hotNeighbourhoodOn_congr (hfit : R.params.Admissible) (hL : R.params.side ∣ n)
    (hV : ∀ b : TorusBond n, b.1 ∈ X → b.1 + TorusFields.unitStep n b.2 ∈ X → V b.1 b.2 = V' b.1 b.2) :
    hotNeighbourhoodOn R X V = hotNeighbourhoodOn R X V' := by
  have hc {x : TorusSite n} {μ ν : Fin 4} (h : ∀ z ∈ plaquetteVertices x μ ν, z ∈ X) :=
    TorusFields.curvature_eq_on_vertices (P := fun z => z ∈ X) (W := V) (W' := V') (fun z i => hV (z, i)) h
  have : hotLumpsOn R.params X V = hotLumpsOn R.params X V' := by
    ext l; rw [mem_hotLumpsOn_iff R.params hfit hL, mem_hotLumpsOn_iff R.params hfit hL]
    constructor <;> rintro ⟨x, μ, ν, h1, h2, h3, z, hz, rfl⟩
    · exact ⟨x, μ, ν, h1, by rwa [← hc h3], h3, z, hz, rfl⟩
    · exact ⟨x, μ, ν, h1, by rwa [hc h3], h3, z, hz, rfl⟩
  unfold hotNeighbourhoodOn; rw [this]
theorem coarseFactor_eq_of_fieldsAgree (hframe : FrameLocality.FrameCoordLocal)
    (hR : R.IsWellPosed) (hb : IsBlockTorusSide R.params n) {q q' : CoarseState R n} (hp : q.restrict X = q'.restrict X)
    (hV : ∀ b : TorusBond n, b.1 ∈ X → b.1 + TorusFields.unitStep n b.2 ∈ X → V b.1 b.2 = V' b.1 b.2) :
    coarseFactor V q X = coarseFactor V' q' X := by
  unfold coarseFactor admissibilityIndicator clusterFactorProduct markFactorProduct baseFactorProduct
  rw [← hp, ← hotNeighbourhoodOn_congr hR.admissible hb.1 hV]
  by_cases A : (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X
  · rw [if_pos A]; refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun b hb' => ?_)) rfl
    have hz := (Finset.mem_filter.mp (Finset.mem_inter.mp hb').2).2.1
    have hr1 := hR.range_le; have hr2 := hR.range_ge_side
    have hr3 := hR.admissible.L_ge; have hm₀ : R.frameReach = R.range / 2 ^ 11 := rfl
    have e : bondMark R V (q.restrict X).storedField b = bondMark R V' (q.restrict X).storedField b := by
      refine TorusFieldLocality.bondMark_eq_of_agree_on_parent_balls hframe hR.admissible b (by omega)
        (fun c hs ht => ?_) (fun _ _ _ => rfl)
      rw [A.eq_thickening] at hV
      exact hV c ((mem_thickening _ _ _).mpr ⟨_, hz, hs.trans (by omega)⟩)
        ((mem_thickening _ _ _).mpr ⟨_, hz, ht.trans (by omega)⟩)
    rw [e]
  · simp [A]
end CoarseFactorLocality
namespace ClusterExpansionOfAStep
open BlockAverages LumpContours TorusFields TorusLumps StepSettings CongruentAdmission CoarseFactorLocality
theorem coarseStates_formHullExpansion (hSum : StepSettings.coarseStatesSumStatement)
    (hGauge : CoarseWeightExpansionGaugeInvariant) (hTrans : CoarseWeightExpansionTranslationInvariant)
    (h₁ : FrameLocality.FrameCoordLocal) (h₂ : BlockDataIsLocal) : CoarseStatesFormHullExpansion := by
  intro R hR hF h
  refine
    { nonneg := fun n _ hs W Y ω hY => ?_
      sum := fun n _ hs W => ?_
      gauge := fun n _ hs W Y ω g hY => hGauge R hR hF n hs W Y ω g hY
      translation := fun n _ hs W Y ω u hu hY => hTrans R hR hF n hs W Y ω u hu hY
      factor_nonneg := ?_
      one_rule := ?_
      reads_class := ?_ }
  · unfold coarseWeightExpansion
    rw [dif_neg (NeZero.ne n)]; exact ENNReal.toReal_nonneg
  · rw [← hSum R hR n hs W]; refine Finset.sum_congr rfl fun Y _ => MeasureTheory.lintegral_congr fun ω => ?_
    show ENNReal.ofReal (coarseWeightExpansion R n W Y ω) = _
    unfold coarseWeightExpansion; rw [dif_neg (NeZero.ne n)]
  · intro n _ hb V Y ω X; erw [coarseFactorExpansion_eq]
    exact (coarseFactor_bounds hR.hasExpansions hb.mul_side hR.isCutoff V _ X).1
  · intro n n' _ _ hb hb' V V' Y Y' ω ω' X X' y y' m hn hn' hXY hXY' hblk hbox hf hl
    refine (coarseFactorExpansion_eq R n V Y X ω).trans (Eq.trans ?_ (coarseFactorExpansion_eq R n' V' Y' X' ω').symm)
    exact coarseFactor_eq_of_matched h₁ h₂ ⟨hR, hb, hb', hn, hn', hblk, hbox, hf, recordsAgree_of_labelsAgree hXY hXY' hbox hl⟩
  · intro n _ hb V V' Y Y' ω ω' X hX hX' hV hl
    refine (coarseFactorExpansion_eq R n V Y X ω).trans (Eq.trans ?_ (coarseFactorExpansion_eq R n V' Y' X ω').symm)
    refine coarseFactor_eq_of_fieldsAgree h₁ hR hb (coarseState_ext _ _ ?_ fun z => ?_) hV
    · show Y ∩ X = Y' ∩ X; rw [Finset.inter_eq_right.mpr hX, Finset.inter_eq_right.mpr hX']
    · rw [markAt_restrict, markAt_restrict]; refine if_ctx_congr Iff.rfl (fun h => ?_) (fun _ => rfl)
      exact markAt_eq_of_label_eq (hX h) (hX' h) (hl z (hX h) (hX' h) h)
end ClusterExpansionOfAStep
end YangMills.Construction

namespace YangMills.Construction.ConvexMeasures
open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames
namespace LocalCovariance
section Cutoff
variable {J : Type} [Fintype J] {ρ : ℝ} {p : ℝ → ℝ}
theorem continuous_radialWeightProd (hr : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)) :
    Continuous (radialWeightProd (ι := J) (cutoffFactor ρ p)) := by
  simpa using! (continuous_finsetProd Finset.univ fun b _ => hr.smooth.continuous.comp (continuous_apply b).norm :
      Continuous fun z : BondField J => ∏ b, cutoffFactor ρ p (max ‖z b‖ 0))
theorem continuous_ballDensity (hr : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0))
    {Ψ : BondField J → ℝ} (hΨ : Continuous Ψ) : Continuous (ballDensity (cutoffFactor ρ p) Ψ) :=
  (continuous_radialWeightProd hr).mul (Real.continuous_exp.comp hΨ.neg)
theorem hasCompactSupport_ballDensity (hρ : 0 < ρ) (Ψ : BondField J → ℝ) :
    HasCompactSupport (ballDensity (cutoffFactor ρ p) Ψ) :=
  hasCompactSupport_ballDensity_of_zero hρ.le fun u hu => by simp [cutoffFactor, not_lt.mpr hu]
variable (hρ : 0 < ρ) (hr : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0))
include hρ hr
theorem integrable_mul_ballDensity {Ψ h : BondField J → ℝ} (hΨ : Continuous Ψ) (hh : Continuous h) :
    Integrable fun z => h z * ballDensity (cutoffFactor ρ p) Ψ z := Continuous.integrable_of_hasCompactSupport
    (hh.mul (continuous_ballDensity hr hΨ)) (hasCompactSupport_ballDensity hρ Ψ).mul_left
theorem integral_ballDensity_pos {Ψ : BondField J → ℝ} (hΨ : Continuous Ψ) :
    0 < ∫ z, ballDensity (cutoffFactor ρ p) Ψ z := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (continuous_ballDensity hr hΨ) (hasCompactSupport_ballDensity hρ Ψ) (CutoffExpectation.density_nonneg ρ p Ψ) ?_
  refine (mul_pos (Finset.prod_pos fun b _ => ?_) (Real.exp_pos _)).ne'; simp [cutoffFactor, hρ, Real.exp_pos]
end Cutoff
-- Block
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset ι)
abbrev Complement : Type := {b : ι // b ∉ X}
abbrev extendByZero : BondField (Complement X) →L[ℝ] BondField ι :=
  LocalCalculus.pushforwardFieldCLM (fun b : Complement X => b.val)
theorem extendByZero_apply_compl (z : BondField (Complement X)) (b : Complement X) : extendByZero X z b = z b :=
  LocalCalculus.pushforwardField_apply_image (fun a : Complement X => a.val) Subtype.val_injective z b
theorem extendByZero_apply_mem {b : ι} (hb : b ∈ X) (z : BondField (Complement X)) : extendByZero X z b = 0 :=
  LocalCalculus.pushforwardField_apply_of_not_mem_range (fun a : Complement X => a.val) z b
    fun a e => a.2 (e.symm ▸ hb)
theorem extendByZero_single (b : Complement X) (e : BondVector) :
    extendByZero X (Pi.single b e) = (Pi.single (b : ι) e : BondField ι) :=
  LocalCalculus.pushforwardField_bondVariation (fun a : Complement X => a.val) Subtype.val_injective b e
variable {X} {ρ : ℝ} {p : ℝ → ℝ}
structure SupportedInBalls (X : Finset ι) (ρ : ℝ) (ξ : BondField ι) : Prop where
  vanishes : ∀ b, b ∉ X → ξ b = 0
  norm_lt : ∀ b, b ∈ X → ‖ξ b‖ < ρ
theorem shift_apply_compl {ξ : BondField ι} (h0 : ∀ b, b ∉ X → ξ b = 0)
    (z : BondField (Complement X)) (b : Complement X) : (ξ + extendByZero X z) b = z b := by
  simp [extendByZero_apply_compl, h0 b b.2]
theorem shift_apply_mem (ξ : BondField ι) (z : BondField (Complement X)) {b : ι} (hb : b ∈ X) :
    (ξ + extendByZero X z) b = ξ b := by simp [extendByZero_apply_mem X hb]
theorem shift_norm_lt {ξ : BondField ι} (hξ : SupportedInBalls X ρ ξ) {z : BondField (Complement X)}
    (hz : ∀ b, ‖z b‖ < ρ) (b : ι) : ‖(ξ + extendByZero X z) b‖ < ρ := by
  by_cases hb : b ∈ X
  · simpa only [shift_apply_mem ξ z hb] using hξ.norm_lt b hb
  · have := shift_apply_compl hξ.vanishes z ⟨b, hb⟩; simp only at this; exact this.symm ▸ hz _
def blockWeight (X : Finset ι) (ρ : ℝ) (p : ℝ → ℝ) (ξ : BondField ι) : ℝ := ∏ b ∈ X, cutoffFactor ρ p ‖ξ b‖
theorem ballDensity_shift {ξ : BondField ι} (h0 : ∀ b, b ∉ X → ξ b = 0) (Ψ : BondField ι → ℝ)
    (z : BondField (Complement X)) : ballDensity (cutoffFactor ρ p) Ψ (ξ + extendByZero X z) =
      blockWeight X ρ p ξ * ballDensity (cutoffFactor ρ p) (fun z => Ψ (ξ + extendByZero X z)) z := by
  unfold ballDensity radialWeightProd blockWeight
  rw [← Finset.prod_mul_prod_compl X, mul_assoc]; congr 1
  · exact Finset.prod_congr rfl fun b hb => by rw [shift_apply_mem ξ z hb]
  · congr 1
    rw [Finset.prod_subtype Xᶜ (p := fun b => b ∉ X) (by simp)
      (fun b => cutoffFactor ρ p ‖(ξ + extendByZero X z) b‖)]
    exact Finset.prod_congr rfl fun b _ => by rw [shift_apply_compl h0 z b]
open ClusterExpansionOfAStep.BallLaws (fderiv_comp_affine differentiable_fderiv_apply)
theorem secondDerivAlong_eq_fderiv_fderiv {Ψ : BondField ι → ℝ} (hΨ : ContDiff ℝ 3 Ψ)
    (ζ u v : BondField ι) : secondDerivAlong Ψ ζ u v = fderiv ℝ (fderiv ℝ Ψ) ζ v u :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.secondDerivAlong_of_differentiableAt _ _ _ _
    ((hΨ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) ζ)
alias pseudoMetric_nonneg := _root_.YangMills.Construction.ColdStepAtMirrorFrames.LocalCalculus.pseudoMetric_nonneg
theorem restrict_complement {m κ : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d)
    (hC : IsUniformlyConvexDecaying ρ m κ d Ψ K) {ξ : BondField ι} (hξ : SupportedInBalls X ρ ξ) :
    IsUniformlyConvexDecaying ρ m κ (fun b b' : Complement X => d b b')
      (fun z => Ψ (ξ + extendByZero X z)) (fun b b' : Complement X => K b b') :=
  ClusterExpansionOfAStep.SharedMarginal.isUniformlyConvexDecaying_comp_affine
    (j := fun b : Complement X => b.val) hρ hκ (pseudoMetric_nonneg hd) Subtype.val_injective
    (fun _ _ => rfl) hC ξ (fun _ hz => shift_norm_lt hξ hz)
theorem bondGradNorm_comp_shift {G : BondField ι → ℝ} (hG : Differentiable ℝ G) (ξ : BondField ι)
    (z : BondField (Complement X)) (b : Complement X) :
    bondGradNorm (fun z => G (ξ + extendByZero X z)) b z = bondGradNorm G b (ξ + extendByZero X z) := by
  unfold bondGradNorm; rw [fderiv_comp_affine hG]
  congr 1; ext v
  exact congrArg (fderiv ℝ G (ξ + extendByZero X z)) (extendByZero_single X b v)
def conditionalExpectation (X : Finset ι) (ρ : ℝ) (p : ℝ → ℝ) (Ψ G : BondField ι → ℝ) (ξ : BondField ι) : ℝ :=
  ballExpectation (cutoffFactor ρ p) (fun z => Ψ (ξ + extendByZero X z)) (fun z => G (ξ + extendByZero X z))
def extendFromBlock (x : BondField {b : ι // b ∈ X}) : BondField ι := fun b => if h : b ∈ X then x ⟨b, h⟩ else 0
theorem piEquivPiSubtypeProd_symm_apply_eq (x : BondField {b : ι // b ∈ X}) (z : BondField (Complement X)) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => BondVector) (· ∈ X)).symm (x, z) =
      extendFromBlock x + extendByZero X z := funext fun b => by
  by_cases hb : b ∈ X
  · have := extendByZero_apply_mem X hb z
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, extendFromBlock, hb, this]
  · have := extendByZero_apply_compl X z ⟨b, hb⟩; simp only at this
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, extendFromBlock, hb, this]
theorem integral_eq_integral_split {h : BondField ι → ℝ} (hi : Integrable h) :
    (∫ η, h η = ∫ x : BondField {b : ι // b ∈ X}, ∫ z : BondField (Complement X),
    h (extendFromBlock x + extendByZero X z)) ∧ Integrable (fun x : BondField {b : ι // b ∈ X} =>
    ∫ z : BondField (Complement X), h (extendFromBlock x + extendByZero X z)) := by
  have mp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => BondVector) (fun b => b ∈ X)
  rw [show (Subtype.fintype fun b => b ∈ X) = Finset.Subtype.fintype X from Subsingleton.elim _ _] at mp
  have hp := mp.symm _; have hi' := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  constructor
  · simpa only [Function.comp_apply, piEquivPiSubtypeProd_symm_apply_eq] using!
      (hp.integral_comp' h).symm.trans (integral_prod _ hi')
  · simpa only [Function.comp_apply, piEquivPiSubtypeProd_symm_apply_eq] using! hi'.integral_prod_left
theorem integrable_mul_mul_ballDensity {Ψ T h : BondField ι → ℝ} {β : ℝ} (hρ : 0 < ρ)
    (hr : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)) (hΨ : Continuous Ψ)
    (hT : Measurable T) (hβ : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |T η| ≤ β)
    (hh : Continuous h) : Integrable fun η => T η * h η * ballDensity (cutoffFactor ρ p) Ψ η := by
  have hball : MeasurableSet {η : BondField ι | ∀ b, ‖η b‖ < ρ} :=
    (YangMills.isOpen_coordinateNorm_lt ρ).measurableSet
  simp only [mul_assoc]
  exact integrable_bounded_mul_supported hball (integrable_mul_ballDensity hρ hr hΨ hh)
    (fun η he => by rw [CutoffExpectation.density_eq_zero_off (x := η) (p := p) (Ψ := Ψ) he, mul_zero])
    hT.aestronglyMeasurable hβ
theorem abs_integral_mul_sub_le {Ψ G T : BondField ι → ℝ} {c S β : ℝ} (hρ : 0 < ρ)
    (hr : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)) (hΨ : Continuous Ψ)
    (hGc : Continuous G) (hT : Measurable T) (hread : ∀ η η' : BondField ι, (∀ b ∈ X, η b = η' b) → T η = T η')
    (hβ : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |T η| ≤ β)
    (hQ : ∀ ξ, SupportedInBalls X ρ ξ → |conditionalExpectation X ρ p Ψ G ξ - c| ≤ S) :
    |∫ η, T η * (G η - c) * ballDensity (cutoffFactor ρ p) Ψ η| ≤ β * S * ∫ η, ballDensity (cutoffFactor ρ p) Ψ η := by
  set ϱ := ballDensity (cutoffFactor ρ p) Ψ with hϱd
  have hϱi : Integrable ϱ :=
    (continuous_ballDensity hr hΨ).integrable_of_hasCompactSupport (hasCompactSupport_ballDensity hρ Ψ)
  have hi1 : Integrable fun η => T η * (G η - c) * ϱ η :=
    integrable_mul_mul_ballDensity hρ hr hΨ hT hβ (hGc.sub continuous_const)
  obtain ⟨eϱ, hi2⟩ := integral_eq_integral_split (X := X) hϱi
  rw [(integral_eq_integral_split (X := X) hi1).1, eϱ, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi2.const_mul (β * S)) (Filter.Eventually.of_forall fun x => ?_)
  set ξ := extendFromBlock x with hξd; have h0 : ∀ b, b ∉ X → ξ b = 0 := fun b hb => dif_neg hb
  have hz : Continuous fun z : BondField (Complement X) => ξ + extendByZero X z :=
    continuous_const.add (extendByZero X).continuous
  set Ψz : BondField (Complement X) → ℝ := fun z => Ψ (ξ + extendByZero X z) with hΨz
  have hΨzc : Continuous Ψz := hΨ.comp hz
  set g : BondField (Complement X) → ℝ := fun z => G (ξ + extendByZero X z) with hg
  have hgc : Continuous g := hGc.comp hz
  set a := blockWeight X ρ p ξ with ha
  have hT' (z) : T (ξ + extendByZero X z) = T ξ := hread _ _ fun b hb => shift_apply_mem ξ z hb
  have hs (z) : ϱ (ξ + extendByZero X z) = a * ballDensity (cutoffFactor ρ p) Ψz z := ballDensity_shift h0 Ψ z
  set D := ∫ z, ballDensity (cutoffFactor ρ p) Ψz z with hD
  set N := ∫ z, g z * ballDensity (cutoffFactor ρ p) Ψz z with hN
  have iN : Integrable fun z => g z * ballDensity (cutoffFactor ρ p) Ψz z := integrable_mul_ballDensity hρ hr hΨzc hgc
  have iD : Integrable (ballDensity (cutoffFactor ρ p) Ψz) :=
    (continuous_ballDensity hr hΨzc).integrable_of_hasCompactSupport (hasCompactSupport_ballDensity hρ Ψz)
  -- On this fibre the test and the interior part of the density are constant.
  simp only [hT', hs, mul_mul_mul_comm (T ξ) _ a, sub_mul]
  rw [integral_const_mul, integral_sub iN (iD.const_mul c), integral_const_mul, integral_const_mul]
  change ‖T ξ * a * (N - c * D)‖ ≤ β * S * (a * D); by_cases ha0 : a = 0
  · simp [ha0]
  have hb (b) (hb : b ∈ X) : ‖ξ b‖ < ρ := lt_of_not_ge fun h => ha0 (Finset.prod_eq_zero hb (by simp [cutoffFactor, h]))
  have hTξ : |T ξ| ≤ β := hβ ξ fun b => by
    by_cases hm : b ∈ X
    · exact hb b hm
    · simpa only [h0 b hm, norm_zero] using hρ
  have hDp : 0 < D := integral_ballDensity_pos hρ hr hΨzc
  have ha1 : 0 ≤ a := Finset.prod_nonneg fun _ _ => CoarseFactorLocality.cutoffFactor_nonneg _
  have hq : |N / D - c| ≤ S := hQ ξ ⟨h0, hb⟩
  have he : N - c * D = (N / D - c) * D := by rw [sub_mul, div_mul_cancel₀ _ hDp.ne']
  rw [he, mul_mul_mul_comm (T ξ) a, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ha1 hDp.le)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hTξ hq (abs_nonneg _) ((abs_nonneg _).trans hTξ)) (mul_nonneg ha1 hDp.le)
theorem oscillation_sum_le {m κ A : ℝ} {d : ι → ι → ℝ} {K : ι → ι → ℝ} {B : ι → ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d) (hK : ∀ b b', 0 ≤ K b b') (hsym : ∀ b b', K b b' = K b' b)
    (hB : ∀ b, 0 ≤ B b) (hA : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ A * m) :
    ∑ b ∈ X, B b * ρ + m⁻¹ * ∑ b' : Complement X, ∑ b'' : Complement X, B b' * Real.exp (-(κ * d b' b'')) *
    ∑ b ∈ X, K b'' b * ρ ≤ ρ * (1 + A) * ∑ b ∈ X, ∑ b', B b' * Real.exp (-(κ * d b b')) := by
  let w (b c : ι) := B c * Real.exp (-(κ * d b c))
  have hw b c : 0 ≤ w b c := mul_nonneg (hB _) (Real.exp_pos _).le
  -- Charge each path through u to b. The sum over its endpoint then separates
  -- from the sum over u, where the diagonal is excluded since b belongs to X.
  have e : ∑ c : Complement X, ∑ u : Complement X, B c * Real.exp (-(κ * d c u)) * ∑ b ∈ X, K u b * ρ =
      ∑ b ∈ X, ∑ c : Complement X, ∑ u : Complement X, B c * Real.exp (-(κ * d c u)) * (K u b * ρ) := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm_cycle
  rw [e, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
  have hdiag : B b ≤ ∑ c, w b c := by
    simpa only [w, hd.self, mul_zero, neg_zero, Real.exp_zero, mul_one] using
      Finset.single_le_sum (f := w b) (fun c _ => hw b c) (Finset.mem_univ b)
  let k (u : ι) := K b u * Real.exp (κ * d b u)
  have hk (u) : 0 ≤ k u := mul_nonneg (hK _ _) (Real.exp_pos _).le
  have hrow : ∑ u : Complement X, k u ≤ A * m := by
    rw [← Finset.sum_subtype Xᶜ (p := fun b => b ∉ X) (by simp) k]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hk u) (hA b)
    exact fun u hu => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp hu) (h.symm ▸ hb), Finset.mem_univ _⟩
  have hprod := mul_le_mul (BlockComparison.sum_comp_le_sum_of_injective (fun b : Complement X => b.val)
      Subtype.val_injective _ (hw b)) hrow
    (Finset.sum_nonneg fun u _ => hk u) (Finset.sum_nonneg fun c _ => hw b c)
  have hscaled := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ρ)
  have htail : ∑ c : Complement X, ∑ u : Complement X, w b c * k u * ρ ≤ ((∑ c, w b c) * (A * m)) * ρ := by
    rw [Finset.sum_mul_sum] at hscaled; simpa only [Finset.sum_mul] using hscaled
  calc
    _ ≤ (∑ c, w b c) * ρ + m⁻¹ * (((∑ c, w b c) * (A * m)) * ρ) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hdiag (by positivity))
        (mul_le_mul_of_nonneg_left (le_trans ?_ htail) (by positivity))
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun u _ => ?_
      have he : Real.exp (-(κ * d c u)) ≤ Real.exp (-(κ * d b c)) * Real.exp (κ * d b u) := by
        rw [← Real.exp_add, Real.exp_le_exp, hd.symm c u]
        linarith [mul_le_mul_of_nonneg_left (hd.triangle b u c) hκ]
      rw [hsym u b]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (hB c))
        (mul_nonneg (hK b u) (by positivity : 0 ≤ ρ))).trans_eq (by ring)
    _ = _ := by change _ = ρ * (1 + A) * ∑ c, w b c; field_simp
end LocalCovariance

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ballL2Norm_le {ρ B : ℝ} {p : ℝ → ℝ} {Ψ f : BondField ι → ℝ} (hB : 0 ≤ B)
    (hb : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |f η| ≤ B) : ballL2Norm (cutoffFactor ρ p) Ψ f ≤ B := by
  unfold ballL2Norm; apply Real.sqrt_le_iff.mpr ⟨hB, ?_⟩
  refine (le_abs_self _).trans (CutoffExpectation.abs_le (sq_nonneg B) fun η hη => ?_)
  have h := abs_le.mp (hb η hη)
  rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (by linarith [h.1]) h.2
theorem covarianceSupNormBound_of_ballCovarianceBound (hcov : BallCovarianceBound) : covarianceSupNormBound := by
  intro ι _ _ ρ m κ d Ψ K p hρ hm hκ hp hd hC f g Bf Bg hf hg hBf hBg
  have h0 (b) : ‖(0 : BondField ι) b‖ < ρ := by simpa using hρ
  have hf0 (b) : 0 ≤ Bf b := (norm_nonneg _).trans (hBf 0 h0 b)
  have grad_bound (u : BondField ι → ℝ) (b : ι) {M : ℝ}
      (h : ∀ η : BondField ι, (∀ c, ‖η c‖ < ρ) → bondGradNorm u b η ≤ M) :
      ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm u b) ≤ M :=
    ballL2Norm_le ((norm_nonneg _).trans (h 0 h0)) fun η hη => by
      rw [abs_of_nonneg (show 0 ≤ bondGradNorm _ b η from norm_nonneg _)]; exact h η hη
  refine (hcov ι ρ m κ d Ψ K p hρ hm hκ hp hd hC f g hf hg).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
  have e0 := Real.exp_pos (-(κ * d b b'))
  have n0 : 0 ≤ ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm g b') := Real.sqrt_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (grad_bound f b (M := Bf b) fun η h => hBf η h b) e0.le)
    (grad_bound g b' (M := Bg b') fun η h => hBg η h b') n0 (mul_nonneg (hf0 b) e0.le)
end YangMills.Construction.ConvexMeasures
end
