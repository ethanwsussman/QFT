import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelowProof
import YangMills.Response.Contours.ThreeFactsOfAnExpansionProof
import YangMills.Polymers.Frames.SecondOrderOfADensityAtConstantCurvatureProof
namespace YangMills.Construction.RunningCouplingSlope.TorusComparison
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps RenormalizationStepParameters
open FrameTorusAction
-- Transfer
variable {F : BlockFrame} {m j : ℕ}
theorem isSmallCurvature_readAtLevel (hp : ∀ i, F.period j i = m) {s : ℝ} {V : TorusField m}
    (h : IsCold s V) : IsSmallCurvature s (readAtLevel F j V) := by
  rintro ⟨y, μ, ν⟩ hμν
  exact lt_of_eq_of_lt (FrameTorusAction.plaquetteDefect_readAtLevel_eq hp V y μ ν) (h _ μ ν hμν)
theorem mixedDeriv_eq_bondDeriv (hp : ∀ i, F.period j i = m) {G : F.GaugeField j → ℝ}
    {G' : TorusField m → ℝ} (hG : ∀ V, G' V = G (readAtLevel F j V)) {k : ℕ} (V : TorusField m)
    (c : Fin k → TorusBond m) (X : Fin k → imaginaryQuaternions) :
    mixedDeriv G' V c X = bondDeriv G (readAtLevel F j V) (fun l => bondOfTorusBond j (c l)) X := by
  simp only [mixedDeriv, bondDeriv, hG, readAtLevel_perturb hp]
theorem readAtLevel_translate (hp : ∀ i, F.period j i = m) (u : TorusSite m) (V : TorusField m) :
    readAtLevel F j (TorusFields.translate u V) = translateField (-siteOfTorusSite j u) (readAtLevel F j V) :=
  funext fun x => funext fun i => by
    show V (toTorusSite m x + u) i = V (toTorusSite m (x - -siteOfTorusSite j u)) i
    rw [sub_neg_eq_add, toTorusSite_add hp, toTorusSite_siteOfTorusSite hp]
theorem bondOfTorusBond_bondFrom (hp : ∀ i, F.period j i = m) {k : ℕ} (z : TorusSite m)
    (h : Fin k → (Fin 4 → ℤ) × Fin 4) :
    (fun l => bondOfTorusBond (F := F) j (bondFrom z (h l))) = bondsAt (siteOfTorusSite j z) h :=
  funext fun l => by
    simp only [bondOfTorusBond, bondFrom, bondsAt, siteOfTorusSite_add hp, siteOfTorusSite_siteOfInt hp]
theorem siteOfTorusSite_zero (hp : ∀ i, F.period j i = m) : siteOfTorusSite (F := F) j (0 : TorusSite m) = 0 :=
  toTorusSite_injective hp (by rw [toTorusSite_siteOfTorusSite hp, toTorusSite_zero hp])
theorem bondPair_zero (hp : ∀ i, F.period j i = m) (b b' : (Fin 4 → ℤ) × Fin 4) : (fun l =>
    bondOfTorusBond (F := F) j ((![bondFrom 0 b, bondFrom 0 b'] : Fin 2 → TorusBond m) l)) = bondsAt 0 ![b, b'] := by
  rw [← siteOfTorusSite_zero hp, ← bondOfTorusBond_bondFrom hp]; funext l
  fin_cases l <;> rfl
theorem toTorusSite_offset (hp : ∀ i, F.period j i = m) (y : TorusSite m) (b : (Fin 4 → ℤ) × Fin 4) :
    toTorusSite m (siteOfTorusSite (F := F) j y + siteOfCoords j b.1) = (bondFrom y b).1 := by
  rw [toTorusSite_add hp, toTorusSite_siteOfTorusSite hp, toTorusSite_siteOfCoords hp]; rfl
end YangMills.Construction.RunningCouplingSlope.TorusComparison
