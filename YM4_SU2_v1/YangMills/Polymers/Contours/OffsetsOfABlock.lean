import YangMills.Polymers.Contours.BlocksOnATorus
namespace YangMills.Construction.BlockOffsets
set_option linter.unusedSectionVars false
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.StepSettings YangMills.Construction.StepCosts
open YangMills.Construction.ColdStepAtMirrorFrames hiding StepParameters
section
variable {L n : ℕ}
theorem period_zero (i : Fin 4) : (stepBlockFrame L n).period 0 i = n * L := by
  simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
theorem period_one (i : Fin 4) : (stepBlockFrame L n).period 1 i = n := by
  simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
variable [NeZero L] [NeZero n]
theorem readAtLevel_siteOfCoords (W : TorusField (n * L)) (z : Fin 4 → ℤ) (i : Fin 4) :
    readAtLevel (stepBlockFrame L n) 0 W (siteOfCoords 0 z) i = W (siteOfInt z) i := by
  exact congrArg (fun x => W x i) (TopLevelSites.toTorusSite_siteOfCoords period_zero z)
theorem torusSiteInFrame_siteOfInt (z : Fin 4 → ℤ) : torusSiteInFrame (stepBlockFrame L n) 0
    (siteOfInt z : TorusSite (n * L)) = siteOfCoords 0 z := TopLevelSites.torusSiteInFrame_siteOfInt period_zero z
section
omit [NeZero L] [NeZero n]
theorem siteOfCoords_add (j : ℕ) (z w : Fin 4 → ℤ) : (siteOfCoords (F := stepBlockFrame L n) j (z + w)) =
    siteOfCoords j z + siteOfCoords j w := (BlockLines.siteOfCoords_add_fun z w).symm
theorem mem_centredCube_iff (o : Fin 4 → ℤ) :
    o ∈ centredCube L ↔ ∀ i, -(((L : ℤ) - 1) / 2) ≤ o i ∧ o i ≤ ((L : ℤ) - 1) / 2 := by apply LumpContours.CutAction.mem_centredCube
noncomputable def blockPoint (L : ℕ) (A o : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => (L : ℤ) * A i + o i
theorem cellCentre_depth_siteOfCoords {F : BlockFrame} (A : Fin 4 → ℤ) :
    cellCentre F.depth (siteOfCoords F.top A : F.Cell) = siteOfCoords F.depth (fun i => (F.blockSide : ℤ) * A i) := by
  rw [← GaugeFixing.refineSite_eq_cellCentre]
  exact BlockLines.refineSite_siteOfCoords (by simp [BlockFrame.top]) A

theorem siteOfCoords_blockPoint_depth {F : BlockFrame} (A o : Fin 4 → ℤ) : siteOfCoords (F := F) F.depth
    (blockPoint F.blockSide A o) = cellCentre F.depth (siteOfCoords F.top A) + siteOfCoords F.depth o := by
  rw [cellCentre_depth_siteOfCoords]; exact (BlockLines.siteOfCoords_add_fun _ _).symm

theorem enclosingCell_blockPoint_depth {F : BlockFrame} (hodd : Odd F.blockSide)
    (A o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) :
    enclosingCell (siteOfCoords (F := F) F.depth (blockPoint F.blockSide A o)) = siteOfCoords F.top A := by
  rw [siteOfCoords_blockPoint_depth]
  exact BlockLines.enclosingCell_cellCentre_add hodd _ _ (by simpa [BlockFrame.top] using ho)

theorem cellOffset_blockPoint_depth {F : BlockFrame} (hodd : Odd F.blockSide) (A o : Fin 4 → ℤ) (ho : o ∈
    centredCube F.blockSide) : cellOffset (siteOfCoords (F := F) F.depth (blockPoint F.blockSide A o)) = o := by
  apply BlockAverages.cellOffset_of_centered_decomposition ho
  rw [enclosingCell_blockPoint_depth hodd A o ho]; exact siteOfCoords_blockPoint_depth A o

end
theorem enclosingCell_blockPoint (hodd : Odd L) (A o : Fin 4 → ℤ) (ho : o ∈ centredCube L) :
    enclosingCell (siteOfCoords (F := stepBlockFrame L n) 0 (blockPoint L A o)) = siteOfCoords 1 A :=
  enclosingCell_blockPoint_depth hodd A o ho

theorem cellCentre_siteOfCoords (A : Fin 4 → ℤ) : cellCentre (F := stepBlockFrame L n) 0
    (siteOfCoords 1 A) = siteOfCoords 0 fun i => (L : ℤ) * A i := cellCentre_depth_siteOfCoords A

theorem cellOffset_blockPoint (hodd : Odd L) (A o : Fin 4 → ℤ) (ho : o ∈ centredCube L) : cellOffset
    (F := stepBlockFrame L n) (siteOfCoords 0 (blockPoint L A o)) = o := cellOffset_blockPoint_depth hodd A o ho
theorem mem_centredCube_after_crossing {L : ℕ} (hodd : Odd L) {o : Fin 4 → ℤ} {i : Fin 4} (ho : o ∈ centredCube L)
    (hcube : o + Pi.single i 1 ∉ centredCube L) : o + Pi.single i 1 - (L : ℤ) • Pi.single i 1 ∈ centredCube L := by
  have hi : o i = GaugeFixing.halfSide L := le_antisymm (GaugeFixing.mem_centredCube.mp ho i).2
      (not_lt.mp (mt (GaugeFixing.mem_centredCube_step_iff ho i).mpr hcube))
  have h := GaugeFixing.crossedOffset_mem (F := stepBlockFrame L 1) hodd ho hi
  simpa only [stepBlockFrame, sub_smul, one_smul, ← add_sub_assoc] using h
theorem isCrossingBond_blockPoint_iff (hodd : Odd L) (hn : 2 ≤ n) (A o : Fin 4 → ℤ) (ho : o ∈ centredCube L)
    (i : Fin 4) : IsCrossingBond (F := stepBlockFrame L n) (siteOfCoords 0 (blockPoint L A o), i) ↔
      o + Pi.single i 1 ∉ centredCube L := by
  refine (GaugeFixing.isCrossingBond_iff (F := stepBlockFrame L n) (fun _ => hn) hodd
    (siteOfCoords 0 (blockPoint L A o)) i).trans ?_
  change cellOffset (F := stepBlockFrame L n) (siteOfCoords 0 (blockPoint L A o)) i = GaugeFixing.halfSide L ↔ _
  rw [cellOffset_blockPoint hodd A o ho, GaugeFixing.mem_centredCube_step_iff ho i]
  exact ⟨fun h => not_lt.mpr h.ge, fun h => le_antisymm (GaugeFixing.mem_centredCube.mp ho i).2 (not_lt.mp h)⟩
theorem axisHolonomy_congr {F F' : BlockFrame} {j j' M : ℕ} (X : F.GaugeField j) (X' : F'.GaugeField j')
    (x : F.Site j) (x' : F'.Site j') (he : ∀ v i, v ∈ centredCube M → v + Pi.single i 1 ∈ centredCube M →
      (∀ k, i < k → v k = 0) → X (x + siteOfCoords j v) i = X' (x' + siteOfCoords j' v) i)
    (z : Fin 4 → ℤ) (hz : z ∈ centredCube M) : pathHolonomy X x (axisPath z 1) = pathHolonomy X' x' (axisPath z 1) := by
  let P (v : Fin 4 → ℤ) := pathHolonomy X x (axisPath v 1) = pathHolonomy X' x' (axisPath v 1)
  have step (v : Fin 4 → ℤ) (i : Fin 4) (h0 : v ∈ centredCube M)
      (h1 : v + Pi.single i 1 ∈ centredCube M) (ht : ∀ k, i < k → v k = 0) : P v = P (v + Pi.single i 1) := by
    unfold P
    rw [GaugeFixing.pathHolonomy_last X x v i ht, GaugeFixing.pathHolonomy_last X' x' v i ht, he v i h0 h1 ht]
    exact propext ⟨fun h => by rw [h], fun h => mul_right_cancel h⟩
  change P z; rw [RunningCouplingSlope.apply_eq_apply_zero_of_tree_moves M P step z hz]
  simp [P, GaugeFixing.axisPath_zero, pathHolonomy]
theorem parentBlock_blockPoint (hodd : Odd L) (A o : Fin 4 → ℤ) (ho : o ∈ centredCube L) :
    parentBlock L (siteOfInt (blockPoint L A o) : TorusSite (n * L)) = siteOfInt A := by
  exact funext fun i => parentBlock_intCast_of_offset (n := n) (L := L) (A i) (o i)
    (abs_le.mpr ((mem_centredCube_iff o).mp ho i))
omit [NeZero L] in
theorem siteOfInt_cast_add (Y : TorusSite n) (kk : Fin 4 → ℤ) :
    (siteOfInt (fun i => ((Y i).cast : ℤ) + kk i) : TorusSite n) = Y + siteOfInt kk := funext fun i => by
  simp [siteOfInt]
alias siteOfInt_add := TorusFields.siteOfInt_add
omit [NeZero L] [NeZero n] in
theorem unitStep_eq_siteOfInt (N : ℕ) (i : Fin 4) : TorusFields.unitStep N i = siteOfInt (Pi.single i 1) :=
  TorusLumps.unitStep_eq_siteOfInt i
theorem parentBlock_fineSite (hodd : Odd L) (Y : TorusSite n) (h o : Fin 4 → ℤ) (ho : o ∈ centredCube L) :
    parentBlock L (fineSite L Y h o) = Y + siteOfInt h := by
  show parentBlock L (siteOfInt (blockPoint L (fun i => ((Y i).cast : ℤ) + h i) o) : TorusSite (n * L)) = _
  rw [parentBlock_blockPoint hodd _ o ho, siteOfInt_cast_add]
theorem parentBlock_fineSite_zero (hodd : Odd L) (Y : TorusSite n) {o : Fin 4 → ℤ}
    (ho : o ∈ centredCube L) : parentBlock L (fineSite L Y 0 o) = Y := by
  rw [parentBlock_fineSite hodd Y 0 o ho, TorusLumps.siteOfInt_zero_offset, add_zero]
theorem isCrossingBond_fineSite_iff (hodd : Odd L) (hn : 2 ≤ n) (Y : TorusSite n) (kk o : Fin 4 → ℤ)
    (ho : o ∈ centredCube L) (i : Fin 4) : IsCrossingBond (F := stepBlockFrame L n)
    (torusSiteInFrame (stepBlockFrame L n) 0 (fineSite L Y kk o), i) ↔ o + Pi.single i 1 ∉ centredCube L := by
  show IsCrossingBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0
    (siteOfInt (blockPoint L (fun j => ((Y j).cast : ℤ) + kk j) o)), i) ↔ _
  rw [torusSiteInFrame_siteOfInt]; exact isCrossingBond_blockPoint_iff hodd hn _ o ho i
end
section
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
def CoordsAgreeNear (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n')
    (k : ℕ) (η : FreeCoords s.free) (η' : FreeCoords s'.free) : Prop :=
  ∀ q, IsNearIndex R.params.side k q → s.coordsByIndex Y η q = s'.coordsByIndex Y' η' q
section
variable {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
  {k : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free}
theorem CoordsAgreeNear.eq_of_free (h : CoordsAgreeNear s s' Y Y' k η η') {q : NearBondIndex}
    (hq : IsNearIndex R.params.side k q) (hf : nearBond R.params.side Y q ∈ s.free)
    (hf' : nearBond R.params.side Y' q ∈ s'.free) : η ⟨_, hf⟩ = η' ⟨_, hf'⟩ := by
  simpa only [ChartSetting.coordsByIndex, dif_pos hf, dif_pos hf'] using h q hq
theorem CoordsAgreeNear.of_free (hfree : ∀ q, IsNearIndex R.params.side k q →
      (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free))
    (h : ∀ q, IsNearIndex R.params.side k q → ∀ (hf : nearBond R.params.side Y q ∈ s.free)
      (hf' : nearBond R.params.side Y' q ∈ s'.free), η ⟨_, hf⟩ = η' ⟨_, hf'⟩) :
    CoordsAgreeNear s s' Y Y' k η η' := fun q hq => by
  unfold ChartSetting.coordsByIndex
  exact dite_congr (propext (hfree q hq)) (fun hf' => h q hq ((hfree q hq).mpr hf') hf') (fun _ => rfl)
end

theorem supDist_translated_offsets (Z : TorusSite n) {a b : Fin 4 → ℤ} (hd : ∀ i, 2 * |(a - b) i| < n) :
    TorusFields.supDist (Z + siteOfInt a) (Z + siteOfInt b) = offsetSupNorm (a - b) := by
  refine Finset.sup_congr rfl fun i _ => ?_
  have e : (Z + siteOfInt a : TorusSite n) i - (Z + siteOfInt b : TorusSite n) i = ((a - b) i : ZMod n) := by
    simp [siteOfInt]
  rw [e, BlockAverages.valMinAbs_intCast_of_small (Or.inr (hd i))]
theorem offsetInBox_step_of_margin {k : ℕ} {kk : Fin 4 → ℤ} (i : Fin 4)
    (hkk : ∀ l, |kk l| + 1 ≤ (k : ℤ)) : OffsetInBox k kk ∧ OffsetInBox k (kk + Pi.single i 1) := by
  refine ⟨fun l => by have := hkk l; omega, fun l => ?_⟩
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans
    ((add_le_add le_rfl (PeriodicLattice.IsometryInvariance.abs_single_one_le i l)).trans (hkk l))
theorem gaugeAt_blockPoint (hodd : Odd R.params.side) (W : TorusField (n * R.params.side)) (A o : Fin 4 → ℤ)
    (ho : o ∈ centredCube R.params.side) : gaugeAt (R := R) W (siteOfInt (blockPoint R.params.side A o)) =
      pathHolonomy (readAtLevel (stepBlockFrame R.params.side n) 0 W)
        (siteOfCoords 0 fun i => (R.params.side : ℤ) * A i) (axisPath o 1) := by
  unfold gaugeAt axialGauge; rw [torusSiteInFrame_siteOfInt]
  have hc := enclosingCell_blockPoint (n := n) hodd A o ho
  show pathHolonomy _ (cellCentre (F := stepBlockFrame R.params.side n) 0
    (@enclosingCell (stepBlockFrame R.params.side n) 0 (siteOfCoords 0 (blockPoint R.params.side A o)))) (axisPath
    (cellOffset (F := stepBlockFrame R.params.side n) (siteOfCoords 0 (blockPoint R.params.side A o))) 1) = _
  rw [hc, cellCentre_siteOfCoords, cellOffset_blockPoint (n := n) hodd A o ho]
theorem gaugeAt_fineSite_eq_of_axial {W : TorusField (n * R.params.side)} {W' : TorusField (n' * R.params.side)}
    {Y : TorusSite n} {Y' : TorusSite n'} {kk o : Fin 4 → ℤ} (hodd : Odd R.params.side) (ho : o ∈ centredCube R.params.side)
    (h : ∀ v i, v ∈ centredCube R.params.side → v + Pi.single i 1 ∈ centredCube R.params.side →
      (∀ k, i < k → v k = 0) → W (fineSite R.params.side Y kk v) i = W' (fineSite R.params.side Y' kk v) i) :
    gaugeAt (R := R) W (fineSite R.params.side Y kk o) = gaugeAt (R := R) W' (fineSite R.params.side Y' kk o) := by
  let A : Fin 4 → ℤ := fun i => ((Y i).cast : ℤ) + kk i
  let A' : Fin 4 → ℤ := fun i => ((Y' i).cast : ℤ) + kk i
  show gaugeAt (R := R) W (siteOfInt (blockPoint R.params.side A o)) =
    gaugeAt (R := R) W' (siteOfInt (blockPoint R.params.side A' o))
  rw [gaugeAt_blockPoint hodd _ A o ho, gaugeAt_blockPoint hodd _ A' o ho]
  refine axisHolonomy_congr _ _ _ _ (fun v i hv hv' ht => ?_) o ho
  rw [← siteOfCoords_add, ← siteOfCoords_add, readAtLevel_siteOfCoords, readAtLevel_siteOfCoords]
  exact h v i hv hv' ht
theorem gaugeAt_fineSite_eq_of_fixed_bonds {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m : ℕ} (hodd : Odd R.params.side) (hn : 2 ≤ n) (hf : s.free ⊆ chartBonds R.params.side n)
    (hfixed : ∀ q, IsNearIndex R.params.side m q → nearBond R.params.side Y q ∉ s.free →
      s.fine (nearBond R.params.side Y q).1 q.2.2 = s'.fine (nearBond R.params.side Y' q).1 q.2.2) (kk o : Fin 4 → ℤ) (hkk : OffsetInBox m kk)
    (ho : o ∈ centredCube R.params.side) : gaugeAt (R := R) s.fine (fineSite R.params.side Y kk o) =
      gaugeAt (R := R) s'.fine (fineSite R.params.side Y' kk o) := by
  classical
  refine gaugeAt_fineSite_eq_of_axial (R := R) hodd ho fun v i hv hv' ht => ?_
  refine hfixed (kk, v, i) ⟨hkk, hv⟩ fun h => (Finset.mem_filter.mp (hf h)).2 ?_
  let A : Fin 4 → ℤ := fun j => ((Y j).cast : ℤ) + kk j
  show IsAxialTreeBond (F := stepBlockFrame R.params.side n)
    (torusSiteInFrame (stepBlockFrame R.params.side n) 0 (siteOfInt (blockPoint R.params.side A v)), i)
  rw [torusSiteInFrame_siteOfInt]
  refine ⟨fun hc => ((isCrossingBond_blockPoint_iff hodd hn A v hv i).mp hc) hv', fun l hl => ?_⟩
  exact (cellOffset_blockPoint (n := n) hodd A v hv).symm ▸ ht l hl
theorem fineSite_add_unitStep (L : ℕ) (Y : TorusSite n) (kk o : Fin 4 → ℤ) (i : Fin 4) :
    fineSite L Y kk o + TorusFields.unitStep (n * L) i = fineSite L Y kk (o + Pi.single i 1) := by
  rw [unitStep_eq_siteOfInt]; show siteOfInt _ + siteOfInt _ = siteOfInt _
  rw [← siteOfInt_add]; congr 1; funext l
  simp only [Pi.add_apply]; ring
theorem fineSite_wrap (L : ℕ) (Y : TorusSite n) (kk o : Fin 4 → ℤ) (i : Fin 4) : fineSite L Y kk (o + Pi.single i 1) =
      fineSite L Y (kk + Pi.single i 1) (o + Pi.single i 1 - (L : ℤ) • Pi.single i 1) := by
  show siteOfInt _ = siteOfInt _
  congr 1; funext l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem field_fineSite_eq_of_bond_data {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m k : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free}
    (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hf : s.free ⊆ chartBonds R.params.side n) (hcoarse : FieldsAgreeNear s.coarse s'.coarse Y Y' m)
    (hfree : ∀ q, IsNearIndex R.params.side m q →
      (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free))
    (hfixed : ∀ q, IsNearIndex R.params.side m q → nearBond R.params.side Y q ∉ s.free →
      s.fine (nearBond R.params.side Y q).1 q.2.2 = s'.fine (nearBond R.params.side Y' q).1 q.2.2) (hk : k ≤ m)
    (hnear : CoordsAgreeNear s s' Y Y' k η η') (kk o : Fin 4 → ℤ) (i : Fin 4)
    (ho : o ∈ centredCube R.params.side) (hin : OffsetInBox k kk)
    (hframe : nearBond R.params.side Y (kk, o, i) ∈ s.free →
      s.frame (nearBond R.params.side Y (kk, o, i)) = s'.frame (nearBond R.params.side Y' (kk, o, i)))
    (hout : o + Pi.single i 1 ∉ centredCube R.params.side → OffsetInBox k (kk + Pi.single i 1)) :
    s.field η (fineSite R.params.side Y kk o) i = s'.field η' (fineSite R.params.side Y' kk o) i := by
  have hinm : OffsetInBox m kk := fun l => (hin l).trans (by exact_mod_cast hk)
  have hnr : IsNearIndex R.params.side k (kk, o, i) := ⟨hin, ho⟩
  have hnm : IsNearIndex R.params.side m (kk, o, i) := ⟨hinm, ho⟩
  unfold ChartSetting.field; refine dite_congr (propext (hfree _ hnm)) (fun hfr' => ?_) (fun hfr' => ?_)
  · have hfr := (hfree _ hnm).mpr hfr'; have h1 := hnear.eq_of_free hnr hfr hfr'
    have hfm := hframe hfr; simp only [nearBond] at h1 hfm
    rw [h1, hfm]; unfold chartLink
    rw [gaugeAt_fineSite_eq_of_fixed_bonds hodd hn hf hfixed kk o hinm ho, fineSite_add_unitStep, fineSite_add_unitStep]
    by_cases hcube : o + Pi.single i 1 ∈ centredCube R.params.side
    · rw [if_neg (fun h => ((isCrossingBond_fineSite_iff hodd hn Y kk o ho i).mp h) hcube), if_neg (fun h => ((isCrossingBond_fineSite_iff hodd hn' Y' kk o ho i).mp h) hcube),
        gaugeAt_fineSite_eq_of_fixed_bonds hodd hn hf hfixed kk _ hinm hcube]
    · have hin1 : OffsetInBox m (kk + Pi.single i 1) := fun l => (hout hcube l).trans (by exact_mod_cast hk)
      have hV : s.coarse (parentBlock R.params.side (fineSite R.params.side Y kk o)) i =
          s'.coarse (parentBlock R.params.side (fineSite R.params.side Y' kk o)) i := by
        rw [parentBlock_fineSite hodd Y kk o ho, parentBlock_fineSite hodd Y' kk o ho]
        exact hcoarse (kk, i) ⟨hinm, hin1⟩
      rw [if_pos ((isCrossingBond_fineSite_iff hodd hn Y kk o ho i).mpr hcube), if_pos ((isCrossingBond_fineSite_iff hodd hn' Y' kk o ho i).mpr hcube), hV, fineSite_wrap, fineSite_wrap]
      rw [gaugeAt_fineSite_eq_of_fixed_bonds hodd hn hf hfixed _ _ hin1 (mem_centredCube_after_crossing hodd ho hcube)]
  · exact hfixed _ hnm (mt (hfree _ hnm).mp hfr')
theorem field_fineSite_eq {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
    {m k : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free} (hodd : Odd R.params.side) (hn : 2 ≤ n)
    (hn' : 2 ≤ n') (hf : s.free ⊆ chartBonds R.params.side n) (hag : SettingsAgreeNear s s' Y Y' m) (hk : k ≤ m)
    (hnear : CoordsAgreeNear s s' Y Y' k η η') (kk o : Fin 4 → ℤ) (i : Fin 4)
    (ho : o ∈ centredCube R.params.side) (hkk : ∀ l, |kk l| + 1 ≤ (k : ℤ)) :
    s.field η (fineSite R.params.side Y kk o) i = s'.field η' (fineSite R.params.side Y' kk o) i := by
  obtain ⟨hin, hstep⟩ := offsetInBox_step_of_margin i hkk
  exact field_fineSite_eq_of_bond_data hodd hn hn' hf hag.coarse_agree hag.free_iff hag.fine_eq hk hnear kk o i ho hin
    (hag.frame_eq _ ⟨fun l => (hin l).trans (by exact_mod_cast hk), ho⟩) (fun _ => hstep)
end
section
variable {L n : ℕ} [NeZero L] [NeZero n]
omit [NeZero L] in
theorem siteOfInt_cast_self {N : ℕ} [NeZero N] (x : TorusSite N) :
    (siteOfInt (fun i => ((x i).cast : ℤ)) : TorusSite N) = x := funext fun i => by
  simp [siteOfInt]
theorem siteOfInt_blockPoint (kk o : Fin 4 → ℤ) :
    (siteOfInt (blockPoint L kk o) : TorusSite (n * L)) = fineSite L (siteOfInt kk : TorusSite n) 0 o := funext fun i => by
  simp only [siteOfInt, fineSite, blockPoint, Pi.zero_apply, add_zero, Int.cast_add]
  exact congrArg (· + (o i : ZMod (n * L)))
    (CongruentBoxes.intCast_mul_congr (L := L) (n := n) (c := kk i) (c' := ((kk i : ZMod n).cast : ℤ)) (by simp))
theorem exists_fineSite_of_parentBlock (hodd : Odd L) (Y : TorusSite n) (x : TorusSite (n * L))
    (hx : parentBlock L x = Y) : ∃ o ∈ centredCube L, x = fineSite L Y 0 o := by
  refine ⟨_, CongruentAdmission.refinedOffset_mem_centredCube hodd (siteOffset x), ?_⟩; rw [← hx]
  simpa [fineSite, CongruentBoxes.refinedOffset, blockSite] using (BlockPlaces.blockSite_parentBlock_siteOffset x).symm
theorem fineSite_injective (Y : TorusSite n) (h : Fin 4 → ℤ) (hodd : Odd L) {o o' : Fin 4 → ℤ}
    (ho : o ∈ centredCube L) (ho' : o' ∈ centredCube L)
    (e : (fineSite L Y h o : TorusSite (n * L)) = fineSite L Y h o') : o = o' := by
  have offset (p) (hp : p ∈ centredCube L) :
      cellOffset (torusSiteInFrame (stepBlockFrame L n) 0 (fineSite L Y h p)) = p := by
    change cellOffset (torusSiteInFrame (stepBlockFrame L n) 0
      (siteOfInt (blockPoint L (fun j => ((Y j).cast : ℤ) + h j) p))) = p
    rw [torusSiteInFrame_siteOfInt, cellOffset_blockPoint hodd _ _ hp]
  have h' := offset o ho; rw [e, offset o' ho'] at h'; exact h'.symm
theorem sum_sitesInBlocks {M : Type} [AddCommMonoid M] (hodd : Odd L) (Y : TorusSite n)
    (f : TorusSite (n * L) → M) : ∑ y ∈ sitesInBlocks L {Y}, f y = ∑ o ∈ centredCube L, f (fineSite L Y 0 o) := by
  symm
  refine Finset.sum_bij (fun o _ => fineSite L Y 0 o) (fun o ho => ?_)
    (fun _ ho _ ho' => fineSite_injective Y 0 hodd ho ho') (fun x hx => ?_) (fun _ _ => rfl)
  · simpa [sitesInBlocks] using parentBlock_fineSite_zero hodd Y ho
  · obtain ⟨o, ho, e⟩ := exists_fineSite_of_parentBlock hodd Y x (by simpa [sitesInBlocks] using hx)
    exact ⟨o, ho, e.symm⟩
open Classical in
theorem sum_freeBonds_offsets {R : StepSetup} (hodd : Odd R.params.side) (free : Finset (TorusBond (n * R.params.side)))
    (Y : TorusSite n) {M : Type} [AddCommMonoid M] (g : free → M) :
    ∑ b ∈ Finset.univ.filter (fun b : free => bondBlock (R := R) b.1 = Y), g b = ∑ p ∈ centredCube R.params.side ×ˢ (Finset.univ : Finset (Fin 4)),
      (if h : nearBond R.params.side Y ((0 : Fin 4 → ℤ), p.1, p.2) ∈ free then g ⟨_, h⟩ else 0) := by
  let F (b : TorusBond (n * R.params.side)) := if h : b ∈ free then g ⟨b, h⟩ else 0
  -- Extend the summand by zero, then change the site coordinate to its block offset.
  calc
    _ = ∑ b ∈ sitesInBlocks R.params.side {Y} ×ˢ (Finset.univ : Finset (Fin 4)), F b := by
      refine Finset.sum_bij_ne_zero (fun b _ _ => b.1) (fun b hb _ => ?_) ?_ (fun b hb hnz => ?_) ?_
      · simpa [sitesInBlocks, bondBlock] using (Finset.mem_filter.mp hb).2
      · exact fun _ _ _ _ _ _ e => Subtype.ext e
      · have h : b ∈ free := by by_contra h; exact hnz (dif_neg h)
        refine ⟨⟨b, h⟩, ?_, by simpa only [F, dif_pos h] using hnz, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; simpa [sitesInBlocks, bondBlock] using hb
      · intro b _ _; simp only [F, dif_pos b.2]
    _ = _ := by rw [Finset.sum_product, sum_sitesInBlocks hodd, Finset.sum_product] <;> rfl
omit [NeZero L] [NeZero n] in
theorem card_centredCube (hodd : Odd L) : (centredCube L).card = L ^ 4 := by apply LatticePaths.card_centredCube <;> assumption
omit [NeZero n] in
theorem exists_fineSite_add (hodd : Odd L) {k : ℕ} (hk1 : 1 ≤ k) {o e : Fin 4 → ℤ} (ho : o ∈ centredCube L)
    (he : OffsetInBox (L * k - L) e) : ∃ kk o' : Fin 4 → ℤ, o' ∈ centredCube L ∧ (∀ l, |kk l| + 1 ≤ (k : ℤ)) ∧
      ∀ (N : ℕ) (Z : TorusSite N) (h : Fin 4 → ℤ), fineSite L Z h o + siteOfInt e = fineSite L Z (h + kk) o' := by
  have hbox : OffsetInBox (CongruentBoxes.refinedRadius L (k - 1)) (o + e) := by
    intro i; have h := abs_le.mpr ((mem_centredCube_iff o).mp ho i)
    rw [Pi.add_apply, CongruentBoxes.refinedRadius, Nat.mul_sub, Nat.mul_one, Nat.cast_add,
      CongruentBoxes.natCast_half hodd]
    exact (abs_add_le _ _).trans ((add_le_add h (he i)).trans_eq (add_comm _ _))
  obtain ⟨kk, o', hkk, ho', hdec, -⟩ := InBoxTransfer.exists_split_of_offsetInBox hodd hbox
  refine ⟨kk, o', ho', fun i => by have := hkk i; omega, ?_⟩
  intro N Z h; show siteOfInt _ + siteOfInt _ = siteOfInt _
  rw [← siteOfInt_add]; congr 1; funext l
  have h2 := congrFun hdec l; simp only [Pi.add_apply] at h2 ⊢; linarith
theorem sameBlockPosition_fineSite (ℓ : StepParameters) {n n' : ℕ} [NeZero n] [NeZero n'] (Y : TorusSite n)
    (Y' : TorusSite n') (h o : Fin 4 → ℤ) :
    SameBlockPosition ℓ (fineSite ℓ.side Y h o) (fineSite ℓ.side Y' h o) := fun i => by
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]; simp only [fineSite, siteOfInt]
  rw [BlockPlaces.cast_intCast_emod, BlockPlaces.cast_intCast_emod, add_comm, Int.add_mul_emod_self_left, add_comm,
    Int.add_mul_emod_self_left]
end
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem fieldsAgreeNear_of_settings {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m k : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free} {o : Fin 4 → ℤ}
    (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n') (hf : s.free ⊆ chartBonds R.params.side n)
    (hag : SettingsAgreeNear s s' Y Y' m) (hk1 : 1 ≤ k) (hk : k ≤ m) (hnear : CoordsAgreeNear s s' Y Y' k η η')
    (ho : o ∈ centredCube R.params.side) :
    FieldsAgreeNear (s.field η) (s'.field η') (fineSite R.params.side Y 0 o) (fineSite R.params.side Y' 0 o)
      (R.params.side * k - R.params.side) := by
  rintro ⟨e, i⟩ hb; obtain ⟨kk, o', ho', hkk, hx⟩ := exists_fineSite_add hodd hk1 ho hb.1
  show s.field η (fineSite R.params.side Y 0 o + siteOfInt e) i =
    s'.field η' (fineSite R.params.side Y' 0 o + siteOfInt e) i
  rw [hx, hx, zero_add]; exact field_fineSite_eq hodd hn hn' hf hag hk hnear kk o' i ho' hkk
theorem statesAgreeNear_of_chartSettings {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m k d : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free} {o : Fin 4 → ℤ}
    (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n') (hf : s.free ⊆ chartBonds R.params.side n)
    (hag : SettingsAgreeNear s s' Y Y' m) (hk1 : 1 ≤ k) (hk : k ≤ m) (hnear : CoordsAgreeNear s s' Y Y' k η η')
    (ho : o ∈ centredCube R.params.side) (hd : d ≤ R.params.side * k - R.params.side) :
    StatesAgreeNear R.params (s.field η) (s'.field η') s.support s'.support s.labelling s'.labelling
      (fineSite R.params.side Y 0 o) (fineSite R.params.side Y' 0 o) d := by
  have hL : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  have hside (N : ℕ) (hN : 2 * m + 2 < N) : 2 * d + 2 < N * R.params.side := by
    have h1 : (2 * m + 3) * R.params.side ≤ N * R.params.side := Nat.mul_le_mul_right _ hN
    have h2 : R.params.side * k ≤ R.params.side * m := Nat.mul_le_mul_left _ hk
    have h3 : (2 * m + 3) * R.params.side = 2 * (R.params.side * m) + 3 * R.params.side := by ring
    omega
  have hfa := fieldsAgreeNear_of_settings hodd hn hn' hf hag hk1 hk hnear ho
  refine ⟨hside n hag.lt_extent, hside n' hag.lt_extent', ?_, @fun e hh => ?_, ?_, ?_⟩
  · exact fun b hbb => hfa b ⟨fun l => (hbb.1 l).trans (by exact_mod_cast hd),
      fun l => (hbb.2 l).trans (by exact_mod_cast hd)⟩
  · obtain ⟨kk, o', ho', hkk, hx⟩ := exists_fineSite_add hodd hk1 ho
      (fun l => (hh l).trans (by exact_mod_cast hd) :
        OffsetInBox (R.params.side * k - R.params.side) e)
    rw [hx, hx, zero_add]; exact hag.support_iff kk o' (fun l => by have := hkk l; omega) ho'
  · intro e hh hz hz' _
    obtain ⟨kk, o', ho', hkk, hx⟩ := exists_fineSite_add hodd hk1 ho
      (fun l => (hh l).trans (by exact_mod_cast hd) :
        OffsetInBox (R.params.side * k - R.params.side) e)
    have e1 := hx _ Y 0
    have e2 := hx _ Y' 0; rw [zero_add] at e1 e2
    have hz1 : fineSite R.params.side Y kk o' ∈ s.support := e1 ▸ hz
    have hz2 : fineSite R.params.side Y' kk o' ∈ s'.support := e2 ▸ hz'
    have := hag.labelling_eq kk o' hz1 hz2 (fun l => by have := hkk l; omega) ho'
    calc s.labelling ⟨_, hz⟩ = s.labelling ⟨_, hz1⟩ := by congr 1; exact Subtype.ext e1
      _ = s'.labelling ⟨_, hz2⟩ := this
      _ = s'.labelling ⟨_, hz'⟩ := by congr 1; exact Subtype.ext e2.symm
  · exact fun _ => sameBlockPosition_fineSite R.params Y Y' 0 o
end YangMills.Construction.BlockOffsets

namespace YangMills.Construction.StepSettings
open TorusFields TorusLumps StepSettings BlockOffsets BlockAverages LumpContours
def BlockDensitiesClose : Prop :=
  ∀ (R : StepSetup) (n n' : ℕ) [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n')
    (Y : TorusSite n) (Y' : TorusSite n') (m k : ℕ) (η : FreeCoords s.free) (η' : FreeCoords s'.free),
    R.params.Admissible → R.HasExpansions → R.params.n₀ ≤ n → R.params.n₀ ≤ n' → s.IsAdmissible →
    s'.IsAdmissible → SettingsAgreeNear s s' Y Y' m →
    2 ≤ k → k ≤ m → (R.range : ℝ) / 64 ≤ ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ) →
    CoordsAgreeNear s s' Y Y' k η η' → s.InBalls η → s'.InBalls η' → |s.blockDensityAt Y η - s'.blockDensityAt Y' η'| ≤
      (R.params.side : ℝ) ^ 4 * Real.exp (-R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ))
end YangMills.Construction.StepSettings

namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages TorusFields TorusLumps StepSettings BlockOffsets ColdStepAtMirrorFrames
private theorem blockDensityAt_sub_le {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
    {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n} {Y' : TorusSite n'}
    {η : FreeCoords s.free} {η' : FreeCoords s'.free} {C : ℝ} (hodd : Odd R.params.side)
    (hterm : ∀ o ∈ centredCube R.params.side,
      |R.siteDensity (n * R.params.side) (fineSite R.params.side Y 0 o) (s.field η) s.support s.labelling -
        R.siteDensity (n' * R.params.side) (fineSite R.params.side Y' 0 o) (s'.field η') s'.support s'.labelling| ≤ C) :
    |s.blockDensityAt Y η - s'.blockDensityAt Y' η'| ≤ (R.params.side : ℝ) ^ 4 * C := by
  unfold ChartSetting.blockDensityAt ChartSetting.blockDensity
  rw [sum_sitesInBlocks hodd Y, sum_sitesInBlocks hodd Y', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, card_centredCube hodd, nsmul_eq_mul, Nat.cast_pow]
theorem abs_siteDensity_of_far (h3 : ExpansionBasicBounds) {R : StepSetup} {n : ℕ} [NeZero n]
    {s : ChartSetting R n} (hs : s.IsAdmissible) (hfit : R.params.Admissible) (hrow : R.HasExpansions)
    (hx : 0 < R.coupling) (hr : 4 * R.params.n₀ + 2 ^ 16 ≤ R.range) (hn : R.params.n₀ ≤ n)
    {η : FreeCoords s.free} (hη : s.InBalls η) (y : TorusSite (n * R.params.side))
    (hfar : ∀ z ∈ s.support, (R.range : ℝ) / 4 ≤ supDist y z) :
    |R.siteDensity (n * R.params.side) y (s.field η) s.support s.labelling| ≤ 2 * R.params.E :=
  (h3 R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight R.clusterFactor
    R.siteDensity hfit hfit.E_ge hx hr hrow.1 hrow.2).2.1 _ (IsBlockTorusSide.of_coarse_floor hn)
    (s.field η) s.support s.labelling y (hs.isHull η hη) (hs.factor_ne_zero η hη) hfar
theorem blockDensityOscillationBound_of_expansionBasicBounds (h3 : ExpansionBasicBounds) :
    BlockDensityOscillationBound := by
  intro R n _ s hfit hE hx hr hLr hrow hn hs Y η η' hη hη'
  refine blockDensityAt_sub_le hfit.L_odd fun o _ => ?_
  let y := fineSite R.params.side Y 0 o
  let D (ζ : FreeCoords s.free) := R.siteDensity (n * R.params.side) y (s.field ζ) s.support s.labelling
  change |D η - D η'| ≤ _; by_cases hfar : ∀ z ∈ s.support, (R.range : ℝ) / 4 ≤ supDist y z
  · have bound (ζ : FreeCoords s.free) (hζ : s.InBalls ζ) : |D ζ| ≤ 2 * R.params.E :=
      abs_siteDensity_of_far h3 hs hfit hrow hx hr hn hζ y hfar
    linarith [abs_sub (D η) (D η'), bound η hη, bound η' hη']
  · push_neg at hfar; obtain ⟨z, hz, hlt⟩ := hfar
    linarith [s.abs_siteDensity_sub_le_one_of_close hs hfit hrow hn hLr η η' hη hη' y z hz hlt]

theorem blockDensitiesClose : BlockDensitiesClose := by
  intro R n n' _ _ s s' Y Y' m k η η' hadm hexp hn hn' hs hs' hag hk2 hk hr hnear hb hb'
  have hodd := hadm.L_odd; have hn0 := hadm.n₀_ge
  have h2 : 2 ≤ n := by omega
  have h2' : 2 ≤ n' := by omega
  set m₂ := R.params.side * k - 2 * R.params.side
  have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hbs' : IsBlockTorusSide R.params (n' * R.params.side) := IsBlockTorusSide.of_coarse_floor hn'
  refine blockDensityAt_sub_le hodd fun o ho => ?_
  refine hexp.2.forget (n * R.params.side) (n' * R.params.side) hbs hbs' _ _ _ _ _ _ _ _ m₂
    (hs.isHull η hb) (hs'.isHull η' hb') (hs.factor_ne_zero η hb) (hs'.factor_ne_zero η' hb') hr ?_
  exact statesAgreeNear_of_chartSettings hodd h2 h2' hs.subset_chart hag (by omega) hk hnear ho (by dsimp [m₂]; omega)
end YangMills.Construction.ClusterExpansionOfAStep
