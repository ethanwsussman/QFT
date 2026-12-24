import YangMills.Gibbs.Fields.PeriodGroupsAndCompactness
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAtASpacing
import YangMills.Polymers.Fields.DilationToSpacingOneProof
namespace YangMills.Construction
open MeasureTheory Filter NormalFamilies UnitSpacing LatticeConventions
open LatticeConventions.NormalHyperplane
open scoped NNReal ComplexOrder
namespace InfiniteLattice.PeriodicGibbsAtSpacing
variable {a : ℝ}
variable (hMirrors : UnitMeshReflectionPositivity.Statement) (hcopy : Dilation.DilatedStateProperties)
include hMirrors hcopy
theorem periodicGibbsSymmetric (hElem : ElementaryLatticeFacts) (hFacts : BasicStructure.Statement)
    (ha : 0 < a) {β : ℝ} (hβ : 0 < β) : PeriodicGibbsSymmetric a β := by
  intro ν _ hν; have facts := hFacts.1 a ha β hβ
  obtain ⟨⟨e, he⟩, hDil⟩ := hcopy a a⁻¹ 1 ha (inv_pos.2 ha) (one_eq_inv_mul_spacing ha)
  obtain ⟨hM, hSh⟩ := hMirrors β hβ _ ((hFacts.1 1 one_pos β hβ).periodic.symm.subset (hDil β hβ ν hν))
  change ⇑e = fieldRescale ha at he
  obtain ⟨hsur, hobs⟩ := observablesTransfer ha e he
    (hElem 1 β one_pos hβ).2.2.2.2.2.2.1 (hElem a β ha hβ).2.2.2.2.2.2.1
  have hemb : MeasurableEmbedding (fieldRescale ha) := he ▸ e.measurableEmbedding
  have heval (F : GaugeField 1 → ℂ) : stateEval (dilatedState ha ν) F = stateEval ν (precompRescale ha F) :=
    hemb.integral_map F
  have hinv (r : LatticeSymmetry a) (r' : LatticeSymmetry 1) (hr : r'.toFun = conjugateByScaling a r.toFun)
    (h : IsSymmetricUnder (dilatedState ha ν) r') : IsSymmetricUnder ν r := by
    intro G hG; obtain ⟨F, hF, rfl⟩ := hsur hG
    have h₀ : stateEval (dilatedState ha ν) (r'.actOn F) = stateEval (dilatedState ha ν) F := h F hF
    rw [heval, heval] at h₀; rwa [actOn_precompRescale ha r r' hr]
  have hIso := symmetryConjugates ha
  have hshift : IsShiftInvariant ν := fun v => hinv (shift v) (shift (pointRescale ha v)) (hIso.1 v).symm (hSh _)
  have hmirror : MirrorFacts ν := by
    intro Q hQ; obtain ⟨P, ς, hrefl, hconj, hplus, hminus⟩ := facts.mirrors Q hQ
    let P₁ : NormalLevelPair 1 := ⟨P.normal, P.normal_mem, P.level / a, (isAllowedLevel_iff_div ha _ _).1 P.allowed⟩
    have hθ := hIso.2 P.normal P.normal_mem P.level
    have hsymQ : IsSymmetricUnder ν (reflectSymmetry hQ) :=
      (hinv (reflectSymmetry hQ) P₁.reflectSymmetry (by
        change reflectAcross P₁.normal P₁.level = conjugateByScaling a Q.reflect
        rw [hrefl, hθ])) fun A hA => (hM P₁).1 A hA
    have hpos (ε : ℤˣ) : ∀ F ∈ halfSpaceObservables a P.normal P.level ε,
        0 ≤ stateEval ν (P.conjReflectObservable F * F) := fun G hG => by
      obtain ⟨F, hF, rfl⟩ := hobs (NormalFamilies.closedHalfSpace P.normal P.level ε) hG
      rw [scaleByInvImage_closedHalfSpace ha] at hF
      have hp := (hM P₁).2 F (by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact Or.inl hF
        · exact Or.inr hF)
      change 0 ≤ stateEval (dilatedState ha ν) (P₁.conjReflectObservable F * F) at hp
      rw [heval] at hp
      suffices hact : P.conjReflectObservable (precompRescale ha F) =
          precompRescale ha (P₁.conjReflectObservable F) by rwa [hact]
      funext U; unfold NormalLevelPair.conjReflectObservable NormalLevelPair.reflectObservable
      rw [actOn_precompRescale ha P.reflectSymmetry P₁.reflectSymmetry hθ.symm]; rfl
    have hpair (F : GaugeField a → ℂ) (hF : IsBoundedObservable F) :
        mirrorPairing hQ F = P.conjReflectObservable F * F := funext fun U => by
      simp only [mirrorPairing, Pi.mul_apply]; rw [← congrFun (hconj F hF) U]; rfl
    have hupper (F) (hF : F ∈ regionObservables a Q.upperHalfSpace) : 0 ≤ stateEval ν (mirrorPairing hQ F) := by
      rw [hpair F hF.1]; exact hpos ς F (hplus ▸ hF)
    refine ⟨hsymQ, hupper, fun F hF => ?_, fun F => ?_⟩
    · rw [hpair F hF.1]; exact hpos (-ς) F (hminus ▸ hF)
    · obtain ⟨F, hF⟩ := F; obtain ⟨B, _, hFB⟩ := Set.mem_iUnion₂.1 hF
      have h0 := hupper F (show F ∈ regionObservables a Q.upperHalfSpace from
        ⟨hFB.1, hFB.2.mono (biSup_mono fun _ hb => ⟨hb.1.1, hb.2.1⟩) le_rfl⟩)
      change (stateEval ν (mirrorPairing hQ F)).im = 0 ∧ 0 ≤ (stateEval ν (mirrorPairing hQ F)).re
      exact ⟨by simpa using (Complex.le_def.1 h0).2.symm, by simpa using (Complex.le_def.1 h0).1⟩
  have hall := SymmetryGeneration.induction_on_generators ha.ne' (IsSymmetricUnder ν)
    (facts.states.2.2.2 ν hν.1.1) hshift (fun Q hQ => (hmirror Q hQ).1)
  exact ⟨hshift, hall, hmirror⟩
theorem statement_holds (hElem : ElementaryLatticeFacts) (hFacts : BasicStructure.Statement) : Statement :=
  fun _ ha _ hβ => periodicGibbsSymmetric hMirrors hcopy hElem hFacts ha hβ
end InfiniteLattice.PeriodicGibbsAtSpacing
end YangMills.Construction
