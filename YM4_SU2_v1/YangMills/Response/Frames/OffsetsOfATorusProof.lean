import YangMills.Polymers.Defects.BlocksOfTheLevels
import YangMills.Polymers.Contours.DistancesAndClasses
import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
namespace TorusOffsets
open FlatResponseSums
variable {F : BlockFrame} {r : ℕ} (Y : F.Cell) {v : Fin 4 → ℤ}
theorem recover_offset (hv : WithinRadius r v) (hs : ∀ i, 2 * r < F.extent i) :
    siteOffset Y (Y + siteOfCoords F.top v) = v :=
  siteOffset_add_siteOfCoords Y v fun i => by
    rw [GaugeFixing.period_top]; have := hv i
    have := hs i; omega
theorem cellSupDist_add_siteOfCoords (hv : WithinRadius r v) (hs : ∀ i, 2 * r < F.extent i) :
    cellSupDist (Y + siteOfCoords F.top v) Y = (Finset.univ.sup fun i => (v i).natAbs) ∧
      cellSupDist Y (Y + siteOfCoords F.top v) = (Finset.univ.sup fun i => (v i).natAbs) := by
  have hshift := congrArg (fun w : Fin 4 → ℤ => Finset.univ.sup (fun i => (w i).natAbs)) (recover_offset Y hv hs)
  exact ⟨hshift, (BlockLines.cellSupDist_comm _ _).trans hshift⟩
end TorusOffsets
open TorusOffsets in
theorem torusOffsetsAboutCell_holds (F : BlockFrame) (r : ℕ) (Y : F.Cell)
    (hodd : Odd F.blockSide) (hs : ∀ i, 2 * r + 2 < F.extent i) :
    (∀ (h o : Fin 4 → ℤ) (i : Fin 4), o ∈ centredCube F.blockSide →
      enclosingCell (fineBondAt Y h o i).1 = Y + siteOfCoords F.top h ∧ cellOffset (fineBondAt Y h o i).1 = o) ∧
    (∀ (h h₁ o o₁ : Fin 4 → ℤ) (i i₁ : Fin 4), WithinRadius r h → WithinRadius r h₁ →
      o ∈ centredCube F.blockSide → o₁ ∈ centredCube F.blockSide →
      (fineBondAt Y h o i).1 = (fineBondAt Y h₁ o₁ i₁).1 → h = h₁ ∧ o = o₁) ∧
    (∀ h : Fin 4 → ℤ, WithinRadius r h →
      cellSupDist (Y + siteOfCoords F.top h) Y = (Finset.univ.sup fun i => (h i).natAbs) ∧
      cellSupDist Y (Y + siteOfCoords F.top h) = (Finset.univ.sup fun i => (h i).natAbs)) ∧
    (∀ x : F.Site F.depth, cellSupDist (enclosingCell x) Y ≤ r → ∃ h o : Fin 4 → ℤ, WithinRadius r h ∧
      o ∈ centredCube F.blockSide ∧ ∀ i, fineBondAt Y h o i = (x, i)) ∧
    (∀ (x : F.Site F.depth) (i : Fin 4),
      cellSupDist (enclosingCell (x + unitStep F.depth i)) Y ≤ cellSupDist (enclosingCell x) Y + 1) := by
  have hs2 : ∀ i, 2 ≤ F.extent i := fun i => by have := hs i; omega
  have hp : ∀ i, 0 < F.extent i := F.extent_ge_of_lower hs2 (by omega)
  have hsize : ∀ i, 2 * r < F.extent i := fun i => by have := hs i; omega
  have cell (v o : Fin 4 → ℤ) (i : Fin 4) (ho : o ∈ centredCube F.blockSide) :
      enclosingCell (fineBondAt Y v o i).1 = Y + siteOfCoords F.top v ∧ cellOffset (fineBondAt Y v o i).1 = o :=
    ⟨BlockOffsets.enclosingCell_offset hodd hs2 _ _ ho, BlockOffsets.cellOffset_offset hodd hs2 _ _ ho⟩
  refine ⟨cell, ?_, fun v hv => cellSupDist_add_siteOfCoords Y hv hsize, @fun x hx => ?_, ?_⟩
  · intro v w o o₁ i i₁ hv hw ho ho₁ e
    obtain ⟨c1, c2⟩ := cell v o i ho; obtain ⟨d1, d2⟩ := cell w o₁ i₁ ho₁
    rw [e] at c1 c2; have e2 := congrArg (siteOffset Y) (c1.symm.trans d1)
    rw [recover_offset Y hv hsize, recover_offset Y hw hsize] at e2; exact ⟨e2, c2.symm.trans d2⟩
  · obtain ⟨ho, hxoff⟩ := GaugeFixing.cellOffset_mem_and_eq hp hodd x
    refine ⟨siteOffset Y (enclosingCell x), cellOffset x, fun i => ?_, ho, fun i => ?_⟩
    · have : (siteOffset Y (enclosingCell x) i).natAbs ≤ r :=
        (Finset.le_sup (f := fun j => (siteOffset Y (enclosingCell x) j).natAbs) (Finset.mem_univ i)).trans hx
      rw [Int.abs_eq_natAbs]; omega
    · unfold fineBondAt; rw [FlatResponseSums.add_siteOfCoords_siteOffset, hxoff]
  · intro x i; rcases LumpContours.BlockLevels.enclosingCell_add_unitStep (Nat.le_succ _) hodd x i with e | e
    · rw [e]; exact Nat.le_succ _
    · rw [e]; have hstep := BlockWeights.cellSupDist_add_unitStep_le (enclosingCell x) i
      rw [BlockLines.cellSupDist_comm] at hstep
      exact (BlockAverages.PatchLocality.cellSupDist_triangle _ (enclosingCell x) Y).trans (by omega)

variable {F : BlockFrame}
namespace TorusOffsets
variable {Y : F.Cell} {q r r' : ℕ} {h o : Fin 4 → ℤ} {i : Fin 4}
theorem fineBond_cellDist_eq (hodd : Odd F.blockSide)
    (hs : ∀ i, 2 * q + 2 < F.extent i) (hq : WithinRadius q h) (ho : o ∈ centredCube F.blockSide) :
    cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) = Finset.univ.sup (fun l => (h l).natAbs) := by
  obtain ⟨cell, _, dist, _⟩ := torusOffsetsAboutCell_holds F q Y hodd hs; rw [(cell h o i ho).1, (dist h hq).2]
theorem fineBondWithinRadius (hodd : Odd F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i)
    (hr : r + 1 ≤ r') (hrq : r' ≤ q) (hh : WithinRadius r h) (ho : o ∈ centredCube F.blockSide)
    (hb : fineBondAt Y h o i ∈ chordBonds (finiteCells F)) : IsFineBondWithinRadius Y r' h o i := by
  have hq : WithinRadius q h := fun l => (hh l).trans (by exact_mod_cast (by omega : r ≤ q))
  have hd := (fineBond_cellDist_eq (Y := Y) (i := i) hodd hs hq ho).trans_le hh.sup_natAbs_le
  refine ⟨ho, hb, fun l => (hh l).trans (by exact_mod_cast (by omega : r ≤ r')), by omega, ?_⟩
  obtain ⟨_, _, _, _, step⟩ := torusOffsetsAboutCell_holds F q Y hodd hs
  have hstep := step (fineBondAt Y h o i).1 i
  rw [BlockLines.cellSupDist_comm] at hd ⊢; omega
theorem fineBondAt_site_eq_iff {g u : Fin 4 → ℤ} (hodd : Odd F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i)
    (hg : WithinRadius q g) (hh : WithinRadius q h) (hu : u ∈ centredCube F.blockSide)
    (ho : o ∈ centredCube F.blockSide) (k i : Fin 4) :
    (fineBondAt Y g u k).1 = (fineBondAt Y h o i).1 ↔ g = h ∧ u = o :=
  ⟨(torusOffsetsAboutCell_holds F q Y hodd hs).2.1 g h u o k i hg hh hu ho, by rintro ⟨rfl, rfl⟩; rfl⟩
end TorusOffsets

variable {F' : BlockFrame}
open scoped Classical in
/-- Step coordinates sum over the fibre of a bond. On the tree the fibre is empty. -/
private theorem stepCoordinates_pushforward {ι : Type} [Fintype ι] (j : ι → FrameChordBond F)
    (ξ : BondField ι) (b : F.Site F.depth × Fin 4) :
    stepCoordinates (pushforwardField j ξ) b.1 b.2 = toImaginary (∑ k, if (j k).1 = b then ξ k else 0) := by
  by_cases hb : b ∈ chordBonds (finiteCells F)
  · rw [stepCoordinates, dif_pos hb, pushforwardField]
    exact congrArg toImaginary (Finset.sum_congr rfl fun _ _ => if_congr Subtype.ext_iff rfl rfl)
  · have hne : ∀ k, (j k).1 ≠ b := fun k h => hb (h ▸ (j k).2)
    rw [stepCoordinates, dif_neg hb, Finset.sum_eq_zero (fun k _ => if_neg (hne k))]
    exact (bondImaginaryIsometry.map_zero).symm

theorem AreOffsetPaired.stepCoordinates_eq {Y : F.Cell} {Y' : F'.Cell} {q : ℕ} {ι : Type} [Fintype ι]
    {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} {h o : Fin 4 → ℤ}
    (hp : AreOffsetPaired Y Y' q j j') (ξ : BondField ι) (i : Fin 4)
    (hside : F.blockSide = F'.blockSide) (hodd : Odd F.blockSide)
    (hs : ∀ i, 2 * q + 2 < F.extent i) (hs' : ∀ i, 2 * q + 2 < F'.extent i)
    (hh : WithinRadius q h) (ho : o ∈ centredCube F.blockSide) :
    stepCoordinates (pushforwardField j ξ) (fineBondAt Y h o i).1 i =
      stepCoordinates (pushforwardField j' ξ) (fineBondAt Y' h o i).1 i := by
  refine (stepCoordinates_pushforward j ξ (fineBondAt Y h o i)).trans
    (Eq.trans ?_ (stepCoordinates_pushforward j' ξ (fineBondAt Y' h o i)).symm)
  refine congrArg toImaginary (Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl)
  obtain ⟨g, u, k, hu, hg, e, e'⟩ := hp l
  rw [e, e', Prod.ext_iff, Prod.ext_iff, TorusOffsets.fineBondAt_site_eq_iff (Y := Y) hodd hs hg hh hu ho k i,
    TorusOffsets.fineBondAt_site_eq_iff (Y := Y') (hside ▸ hodd) hs' hg hh (hside ▸ hu) (hside ▸ ho) k i] <;>
    rfl

open scoped Classical in
theorem twoChartsGlue (F F' : BlockFrame) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) (θ : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions)
    (hodd : Odd F.blockSide) (hs : ∀ i, 2 * r + 2 < F.extent i) (hθ : 0 ≤ θ)
    (hnear : CoordinatesCloseOnBall F.blockSide Y Y' r θ w w') : ∃ Δ : StepVariable (finiteCells F), (∀ b, ‖Δ b‖ ≤ θ) ∧
      ∀ (h o : Fin 4 → ℤ) (i : Fin 4), WithinRadius r h → o ∈ centredCube F.blockSide →
        fineBondAt Y h o i ∈ chordBonds (finiteCells F) →
        shiftCoordinates w Δ (fineBondAt Y h o i).1 i = w' (fineBondAt Y' h o i).1 i := by
  obtain ⟨-, inj, -⟩ := torusOffsetsAboutCell_holds F r Y hodd hs
  let P (x : F.Site F.depth) := ∃ p : (Fin 4 → ℤ) × (Fin 4 → ℤ), WithinRadius r p.1 ∧
    p.2 ∈ centredCube F.blockSide ∧ (fineBondAt Y p.1 p.2 0).1 = x
  let Δ : StepVariable (finiteCells F) := fun b => if H : P b.1.1 then
    bondImaginaryIsometry.symm (w' (fineBondAt Y' H.choose.1 H.choose.2 b.1.2).1 b.1.2 - w b.1.1 b.1.2)
    else 0
  refine ⟨Δ, fun b => ?_, fun h o i hh ho hc => ?_⟩
  · unfold Δ; split_ifs with hp
    · obtain ⟨h₁, h₂, h₃⟩ := hp.choose_spec
      have e : fineBondAt Y hp.choose.1 hp.choose.2 b.1.2 = b.1 := Prod.ext h₃ rfl
      have hbound := hnear _ _ b.1.2 h₁ h₂ (by rw [e]; exact b.2)
      rw [e] at hbound; rwa [LinearIsometryEquiv.norm_map, norm_sub_rev]
    · rwa [norm_zero]
  · have hp : P (fineBondAt Y h o i).1 := ⟨(h, o), hh, ho, rfl⟩
    obtain ⟨q₁, q₂⟩ := inj _ _ _ _ 0 i hp.choose_spec.1 hh hp.choose_spec.2.1 ho hp.choose_spec.2.2
    unfold shiftCoordinates stepCoordinates
    rw [dif_pos (show ((fineBondAt Y h o i).1, i) ∈ chordBonds (finiteCells F) from hc)]
    have he (u) : toImaginary (bondImaginaryIsometry.symm u) = u := bondImaginaryIsometry.apply_symm_apply _
    simp only [Δ, dif_pos hp, q₁, q₂, he]; abel
end YangMills.Construction.ColdStepAtMirrorFrames
