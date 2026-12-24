import YangMills.Polymers.Observables.SettingsOfConfigurationsAgreeProof
import YangMills.Polymers.Contours.DifferencesOfTheDensities
import YangMills.Polymers.Contours.FactorsAtACaseProof
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction
open Dobrushin TorusFields TorusLumps StepGas StepSettings StepCosts BlockOffsets BlockTrees BlockZones CongruentBoxes
  CongruentAdmission BoxAgreement
namespace ClusterExpansionOfAStep
namespace GasColumns
variable {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n)
theorem agree_of_one_far_spin (hodd : Odd R.params.side) {i : G.GasSpin} {Y : TorusSite n}
    {m : ℕ} (hfar : ∀ z ∈ i.1.core, m + 2 ≤ supDist Y z) {σ τ : G.Config} (hd : ∀ j, j ≠ i → σ j = τ j) :
    SettingsAgreeNear (G.settingOf (G.familyOf σ)) (G.settingOf (G.familyOf τ)) Y Y m := by
  obtain ⟨a, ha⟩ := core_nonempty_of_gasSpin G i
  have hn : 2 * m + 2 < n := by
    have := hfar a ha
    have := TorusFields.two_mul_supDist_le Y a; omega
  refine ConfigurationSettings.localSettingsAgree R n G σ τ Y m hodd hn ?_; rintro j ⟨e, he, hc⟩
  apply hd; rintro rfl; have hnear := TorusFields.supDist_add_le_of_offsetInBox Y he
  have := hfar _ hc; omega
end GasColumns
namespace SharedGasSettings
-- Grounds
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n'] {G : GasGround R n} {G' : GasGround R n'}
  {Y : TorusSite n} {Y' : TorusSite n'} {N m : ℕ} {A : Finset (TorusSite n)} {A' : Finset (TorusSite n')}
section Shared
variable {g : SharedInnerGas G G' Y Y' N m A A'}
theorem exists_occupies_of_apply_eq_inr {p : ℕ} [NeZero p] {H : GasGround R p} {σ : H.Config} {i : H.GasSpin}
    {st : H.SpinState i} (e : σ i = Sum.inr st) : ∃ h : (H.familyOf σ).Occupies i.1, (H.familyOf σ).state h = st.1 := by
  obtain ⟨θ₀, h₀⟩ := i
  have e1 : H.familyOf σ θ₀ = Sum.inr st.1 := by simp only [GasGround.familyOf, dif_pos h₀, e]
  suffices hh : (H.familyOf σ).Occupies θ₀ from ⟨hh, Sum.inr.inj ((InBoxTransfer.eq_inr_state hh).symm.trans e1)⟩
  · unfold GasFamily.Occupies; exact e1.symm ▸ (by rfl)
theorem exists_inner_of_occupies_first (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config} {θ : GasSupport R n}
    (h : (G.familyOf (g.extendFirst τ)).Occupies θ) : ∃ j : G.InnerSpin Y m A, j.1.1 = θ ∧ τ j ≠ Sum.inl () := by
  obtain ⟨i, rfl, hi⟩ := G.exists_spin_of_occupies h
  if hin : G.IsInnerSpin Y m A i then ?pos else exact absurd (extendFirst_of_not_inner g τ hin) hi
  · refine ⟨⟨i, hin⟩, rfl, fun e => hi ?_⟩; rwa [← extendFirst_apply g τ ⟨i, hin⟩] at e
theorem exists_inner_of_occupies_second (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config}
    {θ : GasSupport R n'} (h : (G'.familyOf (g.extendSecond τ)).Occupies θ) :
    ∃ j : G.InnerSpin Y m A, (g.spinEquiv j).1.1 = θ ∧ τ j ≠ Sum.inl () := by
  obtain ⟨i, rfl, hi⟩ := G'.exists_spin_of_occupies h
  by_cases hin : ∃ j : G.InnerSpin Y m A, (g.spinEquiv j).1 = i
  · obtain ⟨j, rfl⟩ := hin
    exact ⟨j, rfl, fun e => hi (by rw [extendSecond_apply g τ j, (valueEquiv_eq_inl_iff g j).2 e])⟩
  · exact absurd (extendSecond_of_forall_ne g τ fun j hj => hin ⟨j, hj⟩) hi
theorem exists_sameStateNear (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) (j : G.InnerSpin Y m A)
    (hj : τ j ≠ Sum.inl ()) : ∃ (h₁ : (G.familyOf (g.extendFirst τ)).Occupies j.1.1)
    (h₂ : (G'.familyOf (g.extendSecond τ)).Occupies (g.spinEquiv j).1.1), SameStateNear j.1.1 (g.spinEquiv j).1.1
    ((G.familyOf (g.extendFirst τ)).state h₁) ((G'.familyOf (g.extendSecond τ)).state h₂) Y Y' N := by
  obtain ⟨st, hst⟩ : ∃ st, τ j = Sum.inr st := by
    cases h : τ j with
    | inl u => exact absurd (by rw [h]) hj
    | inr st => exact ⟨st, rfl⟩
  obtain ⟨s', hv, hss⟩ := g.map_occupied j st
  have e1 : g.extendFirst τ j.1 = Sum.inr st := by rw [extendFirst_apply g τ j, hst]
  have e2 : g.extendSecond τ (g.spinEquiv j).1 = Sum.inr s' := by rwa [extendSecond_apply g τ j, hst]
  obtain ⟨h₁, a₁⟩ := exists_occupies_of_apply_eq_inr e1
  obtain ⟨h₂, a₂⟩ := exists_occupies_of_apply_eq_inr e2
  exact ⟨h₁, h₂, by rw [a₁, a₂]; exact hss⟩
theorem settingsAgree_of_shared (hodd : Odd R.params.side) (hag : GroundsAgreeNear G G' Y Y' N)
    (hr : R.params.side ≤ 2 * R.range) (g : SharedInnerGas G G' Y Y' N m A A') {τ : g.Config} (hτ : IsCompatible g τ) :
    SettingsAgreeAwayFromFrames (G.settingOf (G.familyOf (g.extendFirst τ)))
      (G'.settingOf (G'.familyOf (g.extendSecond τ))) Y Y' N := by
  refine settingsAgreeAwayFromFrames_of_match hodd (by have := hag.lt_extent; omega)
    (by have := hag.lt_extent'; omega) hag ?_
  have sep := G.coresDisjoint_familyOf (admissible_extendFirst g hτ) hr
  exact InBoxTransfer.match_of_pairs hodd hag sep (G'.coresDisjoint_familyOf (admissible_extendSecond g hτ) hr)
    (fun j : G.InnerSpin Y m A => j.1.1) (fun j => (g.spinEquiv j).1.1) (fun j => τ j ≠ Sum.inl ())
    (exists_inner_of_occupies_first g) (exists_inner_of_occupies_second g)
    g.sameSupport g.core_iff (exists_sameStateNear g τ)
end Shared
theorem pairedSettings_update (hFr : FrameLocality.FrameCoordLocal)
    (hag : GroundsAgreeNear G G' Y Y' N) (hm : m ≤ N) (hgap : R.frameReach ≤ N) (hfit : R.params.Admissible)
    (hm₀ : 0 < R.frameReach) (hr2 : R.params.side ≤ 2 * R.range)
    (hside : 4 * R.frameReach + 5 < n) (hside' : 4 * R.frameReach + 5 < n')
    (g : SharedInnerGas G G' Y Y' N m A A') (τ : g.Config) (j : G.InnerSpin Y m A)
    (s : G.SpinValue j.1) (d k : ℕ) (hadm : G.pairConstraint.IsAdmissible (g.extendFirst (Function.update τ j s)))
    (hpl : ∀ h ∈ G.coreOffsets Y m j.1, ∀ l, |h l| ≤ ((N - R.frameReach - (k + d) : ℕ) : ℤ))
    (hkd : k + d ≤ N - R.frameReach) : PairedSettings
        (G.settingOf (G.familyOf (g.extendFirst (Function.update τ j (Sum.inl ())))))
        (G.settingOf (G.familyOf (g.extendFirst (Function.update τ j s))))
        (G'.settingOf (G'.familyOf (g.extendSecond (Function.update τ j (Sum.inl ())))))
        (G'.settingOf (G'.familyOf (g.extendSecond (Function.update τ j s))))
        (G.coreOffsets Y m j.1) Y Y' d k := by
  have hodd := hfit.L_odd; have hn := hag.lt_extent
  have hn' := hag.lt_extent'
  have sh1 := isCompatible_of_admissible g hadm
  have sh0 : IsCompatible g (Function.update τ j (Sum.inl ())) :=
    isAdmissible_update_vacant_of_isAdmissible_update (A := innerConstraint G Y m A) (σ := τ) (i := j) (s := s) sh1
  have agreement {σ : g.Config} (hσ : IsCompatible g σ) :=
    (settingsAgree_of_shared hodd hag hr2 g hσ).withFrames (k := N - R.frameReach) hFr hfit hm₀ (by omega) hside hside'
  have ag₁ := agreement sh1
  have ag₀ := agreement sh0; have hcs := g.core_iff j
  have memH (h) (hh : OffsetInBox m h) (hc : Y + siteOfInt h ∈ j.1.1.core) : h ∈ G.coreOffsets Y m j.1 := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hh i)), hc⟩
  have hbound (h) (hh : h ∈ G.coreOffsets Y m j.1) (g₁) (hg : OffsetInBox (d - 1) g₁) (l) :
      |(h + g₁) l| + k ≤ ((N - R.frameReach : ℕ) : ℤ) := by
    have b1 := hpl h hh l; have b2 := hg l
    have b3 : |(h + g₁) l| ≤ |h l| + |g₁ l| := abs_add_le _ _; omega
  have hboxN : ∀ h ∈ G.coreOffsets Y m j.1, ∀ g₁, OffsetInBox (d - 1) g₁ → OffsetInBox N (h + g₁) := fun h hh g₁ hg l => by
    have b1 := hbound h hh g₁ hg l; omega
  refine ⟨fun y₀ k₀ hfar => ?_, fun y₀ k₀ hfar => ?_, fun h hh g₁ hg => SettingShifts.settingsAgreeNear_shift ag₀
    (hbound h hh g₁ hg), fun h hh g₁ hg => SettingShifts.settingsAgreeNear_shift ag₁ (hbound h hh g₁ hg),
    fun h hh h₂ hh₂ g₁ g₂ hg hg₂ => ?_, fun h hh h₂ hh₂ g₁ g₂ hg hg₂ => ?_⟩
  · refine GasColumns.agree_of_one_far_spin G hodd (i := j.1) ?_
      (PairConstraint.embedConfig_update_of_ne G.pairConstraint (fun _ s => s) Subtype.val_injective τ j (Sum.inl ()) s)
    intro y₁ hy₁; obtain ⟨h, hh, rfl⟩ := j.2.core_near y₁ hy₁; exact hfar h (memH h hh hy₁)
  · refine GasColumns.agree_of_one_far_spin G' hodd (i := (g.spinEquiv j).1) ?_
      (PairConstraint.embedConfig_update_of_ne G'.pairConstraint (e := fun j => (g.spinEquiv j).1)
      (fun j => g.valueEquiv j) (extendSecond_index_injective g) τ j (Sum.inl ()) s)
    intro y₁ hy₁; obtain ⟨h, hh, rfl⟩ := (g.spinEquiv j).2.core_near y₁ hy₁
    exact hfar h (memH h hh ((hcs h (InBoxTransfer.offsetInBox_mono hm hh)).2 hy₁))
  · exact ⟨fun e => eq_of_add_siteOfInt_eq hn (hboxN h hh g₁ hg) (hboxN h₂ hh₂ g₂ hg₂) e, fun e => by rw [e]⟩
  · exact ⟨fun e => eq_of_add_siteOfInt_eq hn' (hboxN h hh g₁ hg) (hboxN h₂ hh₂ g₂ hg₂) e, fun e => by rw [e]⟩
end SharedGasSettings
end ClusterExpansionOfAStep
end YangMills.Construction
