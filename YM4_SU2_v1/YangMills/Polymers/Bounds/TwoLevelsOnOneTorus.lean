import YangMills.Polymers.Contours.SitesOfTheTopOfAStep
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts FrameTorusAction
namespace RunningCouplingSlope.TorusComparison
variable {F : BlockFrame} {m j : ℕ}
noncomputable def torusBondOfBond (m : ℕ) (c : F.Site j × Fin 4) : TorusBond m := (toTorusSite m c.1, c.2)
noncomputable def bondOfTorusBond (j : ℕ) (c : TorusBond m) : F.Site j × Fin 4 := (siteOfTorusSite j c.1, c.2)
theorem torusBondOfBond_bondOfTorusBond (hp : ∀ i, F.period j i = m) (c : TorusBond m) :
    torusBondOfBond (F := F) (j := j) m (bondOfTorusBond j c) = c := Prod.ext (toTorusSite_siteOfTorusSite hp c.1) rfl
theorem bondSpread_siteOfTorusSite (hp : ∀ i, F.period j i = m) {k : ℕ} (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (x : TorusSite m) (i : Fin 4) :
    bondSpread c X τ (siteOfTorusSite j x) i = ∑ l, if torusBondOfBond m (c l) = (x, i) then τ l • X l else 0 := by
  refine Finset.sum_congr rfl fun l _ => ?_
  suffices hiff : c l = (siteOfTorusSite j x, i) ↔ torusBondOfBond m (c l) = (x, i) by simp only [hiff]
  · constructor <;> intro h
    · rw [torusBondOfBond, h]; simp [toTorusSite_siteOfTorusSite hp]
    · have h1 : toTorusSite m (c l).1 = x := congrArg Prod.fst h
      have h2 : (c l).2 = i := congrArg (fun b : TorusBond m => b.2) h
      exact Prod.ext (by rw [← h1, siteOfTorusSite_toTorusSite hp]) h2
theorem restrictToTorus_leftTranslate (hp : ∀ i, F.period j i = m) {k : ℕ} (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (W : F.GaugeField j) :
    restrictToTorus m (leftTranslate (bondSpread c X τ) W) =
      perturb (fun l => torusBondOfBond m (c l)) X τ (restrictToTorus m W) := funext fun x => funext fun i => by
  show expUnit (bondSpread c X τ (siteOfTorusSite j x) i) * W (siteOfTorusSite j x) i = _
  rw [bondSpread_siteOfTorusSite hp]; rfl
theorem readAtLevel_restrictToTorus (hp : ∀ i, F.period j i = m) (W : F.GaugeField j) :
    readAtLevel F j (restrictToTorus m W) = W := funext fun x => funext fun i =>
  congrFun (congrArg W (siteOfTorusSite_toTorusSite hp x)) i
theorem readAtLevel_perturb (hp : ∀ i, F.period j i = m) {k : ℕ} (c : Fin k → TorusBond m)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (V : TorusField m) : readAtLevel F j (perturb c X τ V) =
      leftTranslate (bondSpread (fun l => bondOfTorusBond j (c l)) X τ) (readAtLevel F j V) := by
  have h := restrictToTorus_leftTranslate hp (fun l => bondOfTorusBond j (c l)) X τ (readAtLevel F j V)
  rw [FrameTorusAction.restrictToTorus_readAtLevel hp] at h
  simp only [torusBondOfBond_bondOfTorusBond hp] at h; rw [← h, readAtLevel_restrictToTorus hp]
end RunningCouplingSlope.TorusComparison
end YangMills.Construction
