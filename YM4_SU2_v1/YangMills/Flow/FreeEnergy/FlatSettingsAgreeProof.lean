import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
namespace YangMills.Construction.FlatTops
open StepSettings TorusFields
def TrivialFieldSettingsAgree : Prop := ∀ (R : StepSetup) (n n' : ℕ) [NeZero n] [NeZero n'] (m : ℕ),
    Odd R.params.side → 2 ≤ n → 2 ≤ n' → 2 * m + 2 < n → 2 * m + 2 < n' → ∀ (Y : TorusSite n) (Y' : TorusSite n'),
    SettingsAgreeAwayFromFrames (coldChartSetting R (trivialField n)) (coldChartSetting R (trivialField n')) Y Y' m
end YangMills.Construction.FlatTops
namespace YangMills.Construction.FreeEnergiesOfTheFlow
open TorusFields TorusLumps StepSettings StepCosts BlockAverages ColdStepAtMirrorFrames
theorem trivialFieldSettingsAgree : FlatTops.TrivialFieldSettingsAgree := by
  intro R n n' _ _ m hL hn hn' hs hs' Y Y'
  refine ⟨hs, hs', fun _ _ => rfl, ?_, fun _ _ _ => rfl, fun h o _ _ => ?_, fun h o hz => ?_, ?_⟩
  · rintro ⟨h, o, i⟩ ⟨_, ho⟩; exact BoxAgreement.fineSite_mem_chartBonds_iff hL hn hn' Y Y' h o ho i
  · simp [coldChartSetting]
  · exact absurd hz (by simp [coldChartSetting])
  · intro h _
    have h0 : (0 : Fin 4 → ℤ) ∈ centredCube R.params.side :=
      YangMills.Construction.BlockAverages.centredCube_origin (Nat.pos_of_ne_zero (NeZero.ne _))
    exact ⟨0, h0, BoxAgreement.toTorusSite_cellCentre Y h, BoxAgreement.toTorusSite_cellCentre Y' h⟩
end YangMills.Construction.FreeEnergiesOfTheFlow
