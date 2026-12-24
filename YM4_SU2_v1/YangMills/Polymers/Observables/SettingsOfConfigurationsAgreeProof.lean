import YangMills.Polymers.Contours.AllowedStatesReadTheirBoxProof
namespace YangMills.Construction.ConfigurationSettings
open TorusFields TorusLumps StepSettings StepGas BlockAverages
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {γ γ' : GasFamily R n}
private theorem mem_sites_iff_of_congr {z : TorusSite (n * R.params.side)}
    (h : ∀ θ : GasSupport R n, z ∈ θ.2 → γ θ = γ' θ) : z ∈ γ.sites ↔ z ∈ γ'.sites := by
  rw [InBoxTransfer.mem_sites_iff, InBoxTransfer.mem_sites_iff]
  exact exists_congr fun θ => and_congr_left fun hz => InBoxTransfer.occupies_congr (h θ hz)
theorem labelAt_congr {z : TorusSite (n * R.params.side)} (h : ∀ θ : GasSupport R n, z ∈ θ.2 → γ θ = γ' θ)
    (hz : z ∈ γ.sites) (hz' : z ∈ γ'.sites) : γ.labelAt hz = γ'.labelAt hz' := by
  have he := InBoxTransfer.readState_congr (fun θ => z ∈ θ.2) (fun _ s m => s.2.1 ⟨z, m⟩) h
  unfold GasFamily.readState at he
  rw [dif_pos (GasFamily.exists_of_mem_sites hz), dif_pos (GasFamily.exists_of_mem_sites hz')] at he
  exact Sum.inr.inj he
theorem labelling_congr {G : GasGround R n} {z : TorusSite (n * R.params.side)} (h₁ : z ∈ (G.settingOf γ).support)
    (h₂ : z ∈ (G.settingOf γ').support) (hs : ∀ θ : GasSupport R n, z ∈ θ.2 → γ θ = γ' θ) :
    (G.settingOf γ).labelling ⟨z, h₁⟩ = (G.settingOf γ').labelling ⟨z, h₂⟩ := by
  have hiff := mem_sites_iff_of_congr hs
  show (G.settingWithFamily γ).labelling ⟨z, h₁⟩ = (G.settingWithFamily γ').labelling ⟨z, h₂⟩
  simp only [GasGround.settingWithFamily]; by_cases hz : z ∈ γ.sites
  · rw [dif_pos hz, dif_pos (hiff.mp hz)]; exact labelAt_congr hs _ _
  · rw [dif_neg hz, dif_neg fun c => hz (hiff.mpr c)]
theorem settingsAgreeNear_settingOf (G : GasGround R n) (γ γ' : GasFamily R n) (Y : TorusSite n) (m : ℕ)
    (hodd : Odd R.params.side) (hside : 2 * m + 2 < n)
    (hbox : ∀ (θ : GasSupport R n) (h : Fin 4 → ℤ), OffsetInBox m h → Y + siteOfInt h ∈ θ.core → γ θ = γ' θ) :
    SettingsAgreeNear (G.settingOf γ) (G.settingOf γ') Y Y m := by
  have hsite (h) (o) (hh : OffsetInBox m h) (ho : o ∈ centredCube R.params.side) (θ : GasSupport R n)
      (hz : fineSite R.params.side Y h o ∈ θ.2) : γ θ = γ' θ := hbox θ h hh (by
    have := GasSupport.parentBlock_mem_core_of_mem_sites hz
    rwa [BlockOffsets.parentBlock_fineSite hodd Y h o ho] at this)
  have hag : GroundsAgreeNear G G Y Y m := ⟨hside, hside, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  have matchFamilies : BoxAgreement.FamiliesMatchNear γ γ' Y Y m := by
    refine ⟨?_, fun h o hh ho => mem_sites_iff_of_congr (hsite h o hh ho), fun h o hz hz' hh ho =>
      labelAt_congr (hsite h o hh ho) hz hz', fun h hh => InBoxTransfer.baseAt_congr fun θ ht => hbox θ h hh ht⟩
    rintro ⟨h, o, i⟩ ⟨hh, ho⟩; refine InBoxTransfer.fieldAt_congr fun θ hb => hbox θ h hh ?_
    rw [← BlockOffsets.parentBlock_fineSite hodd Y h o ho]; exact (Finset.mem_filter.mp hb).2.1
  have hn : 2 ≤ n := by omega
  have off := BoxAgreement.settingsAgreeAwayFromFrames_of_match hodd hn hn hag matchFamilies
  have hV : (G.settingOf γ).coarse = (G.settingOf γ').coarse := rfl
  exact ⟨off, fun q _ _ => by simp only [ChartSetting.frame, hV]⟩
theorem localSettingsAgree (R : StepSetup) (n : ℕ) [NeZero n] (G : GasGround R n)
    (σ σ' : G.Config) (Y : TorusSite n) (m : ℕ) (hodd : Odd R.params.side) (hside : 2 * m + 2 < n)
    (hag : ∀ i : G.GasSpin, (∃ h, OffsetInBox m h ∧ Y + siteOfInt h ∈ i.1.core) → σ i = σ' i) :
    SettingsAgreeNear (G.settingOf (G.familyOf σ)) (G.settingOf (G.familyOf σ')) Y Y m := by
  refine settingsAgreeNear_settingOf G _ _ Y m hodd hside fun θ h hh hc => ?_
  unfold GasGround.familyOf; by_cases hs : G.IsGasSupport θ
  · rw [dif_pos hs, dif_pos hs, hag ⟨θ, hs⟩ ⟨h, hh, hc⟩]
  · rw [dif_neg hs, dif_neg hs]
end YangMills.Construction.ConfigurationSettings
