import YangMills.Polymers.Contours.LumpsAreFibres
import YangMills.Polymers.Defects.BlocksOfTheLevels
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
namespace YangMills.Construction
open BlockAverages hiding cellBall
open LumpContours
variable {F : BlockFrame}
theorem HoleSites.mem_lumpOf {L : ℕ} (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) {j : ℕ} (x : F.Site j) :
    x ∈ lumpOf g x := by
  refine Finset.mem_image.mpr ⟨siteCoords x, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,
    BlockAverages.siteOfCoords_siteCoords x⟩
  obtain ⟨-, hb⟩ := TorusLumps.offsetFromCentre_spec hL hodd (siteCoords x i)
  obtain ⟨-, hlo, hhi, -⟩ := g.mem_interval _ hb
  dsimp only
  constructor <;> omega
namespace HoleSavings
theorem CrowdedCells.nonempty_of_mem_hotLumps {L : ℕ} (hL : Odd L) (g : LumpGrid L) (s : ℝ) {j : ℕ}
    (X : Finset (F.Site j)) (W : F.GaugeField j) {l : Finset (F.Site j)} (hl : l ∈ hotLumps g s X W) : l.Nonempty := by
  simp only [hotLumps, Finset.mem_biUnion, Finset.mem_image] at hl
  obtain ⟨p, _, x, _, rfl⟩ := hl; exact ⟨x, HoleSites.mem_lumpOf hL.pos hL g x⟩
attribute [local irreducible] cellBall cutBelow
theorem crowdedCellsBound_holds : CrowdedCellsBound := by
  classical
  intro F L g a s θ J₀ D hFL hL hT; subst hFL
  have h1 := BlockLevels.sum_sum_le_mul_sum_of_card_le D.crowdedCells (nearbyLumps D.hotFineLumps) D.hotFineLumps
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) 625 (fun y _ => Finset.filter_subset _ _) ?_
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    suffices h2 : ((J₀ * (D.crowdedCells).card : ℕ) : ℝ) ≤
        ∑ y ∈ D.crowdedCells, ((nearbyLumps D.hotFineLumps y).card : ℝ) by exact_mod_cast h2.trans h1
    · have : ∀ y ∈ D.crowdedCells, (J₀ : ℝ) ≤ ((nearbyLumps D.hotFineLumps y).card : ℝ) := fun y hy => by
        exact_mod_cast (Finset.mem_filter.1 hy).2
      have h3 := Finset.sum_le_sum this; simp only [Finset.sum_const, nsmul_eq_mul] at h3
      push_cast; linarith
  · intro l hl; obtain ⟨x0, hx0⟩ := CrowdedCells.nonempty_of_mem_hotLumps hL g s _ D.fineField hl
    have hi : F.depth ≤ F.top := Nat.le_succ _
    refine (BlockLevels.card_cells_meeting_cutBelow_le hi hL _ {x0} 2 (@fun y hy => ?_)).trans ?_
    · have hnear : l ∈ nearbyLumps D.hotFineLumps y := (Finset.mem_filter.1 hy).2
      have hsub : l ⊆ cutBelow F.depth (cellBall y 2) := (Finset.mem_filter.1 hnear).2
      exact ⟨x0, Finset.mem_singleton_self x0, @hsub x0 hx0⟩
    · norm_num
end HoleSavings
end YangMills.Construction
