import YangMills.Polymers.Contours.ContoursFromBases
import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
set_option linter.unusedSectionVars false
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.TorusFrame
open BlockAverages TorusFields TorusLumps TorusShares StepCosts
section CellsAsSites
variable {L t m : ℕ} [sizeNonzero : NeZero m]
theorem period_torusFrame (i : Fin 4) : (torusFrame L t m).period (torusFrame L t m).top i = m := by
  simp [BlockFrame.period, torusFrame, BlockFrame.top]
instance neZero_period_torusFrame (i : Fin 4) : NeZero ((torusFrame L t m).period (torusFrame L t m).top i) :=
  ⟨by rw [period_torusFrame]; exact NeZero.ne m⟩
def siteOfCell (x : (torusFrame L t m).Cell) : TorusSite m := fun k => ((siteCoords x k : ℤ) : ZMod m)
theorem readAtLevel_torusFrame (W : TorusField m) (x : (torusFrame L t m).Cell) (i : Fin 4) :
    readAtLevel (torusFrame L t m) (torusFrame L t m).top W x i = W (siteOfCell x) i := rfl
theorem siteOfCell_torusSiteInFrame (y : TorusSite m) : siteOfCell (torusSiteInFrame
    (torusFrame L t m) (torusFrame L t m).top y) = y := TopLevelSites.toTorusSite_torusSiteInFrame period_torusFrame y
theorem torusSiteInFrame_siteOfCell (x : (torusFrame L t m).Cell) : torusSiteInFrame (torusFrame L t m)
    (torusFrame L t m).top (siteOfCell x) = x := TopLevelSites.torusSiteInFrame_toTorusSite period_torusFrame x
theorem cellSupDist_torusFrame (x z : (torusFrame L t m).Cell) :
    cellSupDist x z = supDist (siteOfCell x) (siteOfCell z) := by
  rw [← TorusChain.cellSupDist_torusSiteInFrame (F := torusFrame L t m) period_torusFrame,
    torusSiteInFrame_siteOfCell, torusSiteInFrame_siteOfCell]
theorem isOrthantRegular_torusFrame {X : Finset (TorusSite m)} {k : ℕ} (h : IsLocallyOrthantClosed X k) :
    IsOrthantRegular (cellsOfSites (torusFrame L t m) X) k :=
  TorusChain.isOrthantRegular_of_isRegularRegion (F := torusFrame L t m) period_torusFrame h
theorem isCold_torusFrame {X : Finset (TorusSite m)} {s : ℝ} {W : TorusField m} (h : IsColdOn X s W) :
    BlockAverages.IsCold (cellsOfSites (torusFrame L t m) X) (torusFrame L t m).top s
      (readAtLevel (torusFrame L t m) (torusFrame L t m).top W) := by
  refine TorusChain.isCold_of_isColdOn (F := torusFrame L t m) period_torusFrame (@fun p hp => ?_)
  obtain ⟨-, hlt, hc⟩ := Finset.mem_filter.mp hp; exact h _ _ _ hlt hc
theorem isAdmissibleAmbient_torusFrame (h : 64 ≤ m) : IsAdmissibleAmbient (torusFrame L t m) := Or.inr fun _ => h
end CellsAsSites
variable {m : ℕ}
theorem plaquetteEnergy_le_two (W : TorusField m) (x : TorusSite m) (μ ν : Fin 4) : plaquetteEnergy W x μ ν ≤ 2 := by
  unfold plaquetteEnergy
  have h := VariationRates.quaternion_abs_re_le_norm ((TorusFields.holonomy W x μ ν : UnitQuaternion) : ℍ[ℝ])
  rw [norm_unitQuaternion] at h; linarith [(abs_le.mp h).1]
theorem expUnit_smul_mul (v : imaginaryQuaternions) (p q : ℝ) : expUnit (p • v) *
    expUnit (q • v) = expUnit ((p + q) • v) := (YangMills.Construction.BlockAverages.expUnit_line_add v p q).symm
end YangMills.Construction.TorusFrame
end
