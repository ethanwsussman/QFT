import YangMills.Polymers.Contours.ImageStateKeepsTranslationsProof
set_option linter.unusedSectionVars false  noncomputable section  open scoped Quaternion  namespace YangMills.Construction.TorusFrame  open BlockAverages TorusFields TorusShares StepCosts  variable {L t m : ℕ} [sizeNonzero : NeZero m]
theorem period_torusFrame (i : Fin 4) : (torusFrame L t m).period (torusFrame L t m).top i = m := by simp [BlockFrame.period, torusFrame, BlockFrame.top]
instance neZero_period_torusFrame (i : Fin 4) : NeZero ((torusFrame L t m).period (torusFrame L t m).top i) := ⟨by rw [period_torusFrame]; exact NeZero.ne m⟩
def siteOfCell (x : (torusFrame L t m).Cell) : TorusSite m := fun k => ((siteCoords x k : ℤ) : ZMod m)
theorem siteOfCell_torusSiteInFrame (y : TorusSite m) : siteOfCell (torusSiteInFrame (torusFrame L t m) (torusFrame L t m).top y) = y := TopLevelSites.toTorusSite_torusSiteInFrame period_torusFrame y
theorem torusSiteInFrame_siteOfCell (x : (torusFrame L t m).Cell) : torusSiteInFrame (torusFrame L t m) (torusFrame L t m).top (siteOfCell x) = x := TopLevelSites.torusSiteInFrame_toTorusSite period_torusFrame x
theorem cellSupDist_torusFrame (x z : (torusFrame L t m).Cell) : cellSupDist x z = supDist (siteOfCell x) (siteOfCell z) := by rw [← TorusChain.cellSupDist_torusSiteInFrame (F := torusFrame L t m) period_torusFrame, torusSiteInFrame_siteOfCell, torusSiteInFrame_siteOfCell]
theorem isOrthantRegular_torusFrame {X : Finset (TorusSite m)} {k : ℕ} (h : IsLocallyOrthantClosed X k) : IsOrthantRegular (cellsOfSites (torusFrame L t m) X) k := TorusChain.isOrthantRegular_of_isRegularRegion (F := torusFrame L t m) period_torusFrame h
theorem isCold_torusFrame {X : Finset (TorusSite m)} {s : ℝ} {W : TorusField m} (h : IsColdOn X s W) : BlockAverages.IsCold (cellsOfSites (torusFrame L t m) X) (torusFrame L t m).top s (readAtLevel (torusFrame L t m) (torusFrame L t m).top W) := by refine TorusChain.isCold_of_isColdOn (F := torusFrame L t m) period_torusFrame (@fun p hp => ?_); obtain ⟨-, hlt, hc⟩ := Finset.mem_filter.mp hp; exact h _ _ _ hlt hc
theorem isAdmissibleAmbient_torusFrame (h : 64 ≤ m) : IsAdmissibleAmbient (torusFrame L t m) := Or.inr fun _ => h
