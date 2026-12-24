import YangMills.Moments.FreeEnergy.ResponseParameterFilter
import YangMills.Moments.Correlations.MeanScoresHaveMoments

namespace YangMills.Construction.MomentLaw
open Filter RenormalizationStepParameters HullTrees WeightedResponses FreeEnergies

/-- The allowed moment data over a fixed table, response and expansion floor. -/
def profilesAt (T : ParameterAssignment) (K : ResponseParameters) (y : ℝ) : Filter MomentParameters :=
  𝓟 {Λ | Λ.table = T ∧ Λ.response = K ∧ Λ.floor = y ∧ 0 < Λ.g ∧ y ≤ (Λ.g ^ 2)⁻¹ ∧ 2 ≤ Λ.k ∧ Λ.k ≤ 8 ∧ 0 < Λ.d}

private theorem eventually_profilesAt {T : ParameterAssignment} {K : ResponseParameters} {y : ℝ}
    {P : MomentParameters → Prop} : (∀ᶠ Λ in profilesAt T K y, P Λ) ↔ ∀ g : ℝ, 0 <
    g → y ≤ (g ^ 2)⁻¹ → ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d → P ⟨T, K, y, g, k, R, d⟩ := by
  rw [profilesAt, eventually_principal]; constructor
  · intro h g hg hy k _ hk hk' R d hd; exact h _ ⟨rfl, rfl, rfl, hg, hy, hk, hk', hd⟩
  · rintro h Λ ⟨rfl, rfl, rfl, hg, hy, hk, hk', hd⟩; exact h Λ.g hg hy Λ.k hk hk' Λ.R Λ.d hd

def momentTriples : Filter (ParameterAssignment × ResponseParameters × ℝ) :=
  assignmentFilter.bind fun T => (𝓟 {K : ResponseParameters | ∀ y, K.Admissible (T.stepParameters y)}).bind fun K =>
    (expansionFloor T).map fun y => (T, K, y)

def momentFilter : Filter MomentParameters := momentTriples.bind fun x => profilesAt x.1 x.2.1 x.2.2

def hullMomentFilter : Filter MomentParameters := hullParameterFilter.bind fun x => profilesAt x.1 x.2.1 x.2.2

theorem forAllHullParameters_iff {P : MomentParameters → Prop} :
    ForAllHullParameters P ↔ ∀ᶠ Λ in hullMomentFilter, P Λ := by
  rw [ForAllHullParameters, eventuallyInParameters_filter]
  simp only [hullMomentFilter, eventually_bind, eventually_profilesAt]

theorem forAllParameters_iff {P : MomentParameters → Prop} : ForAllParameters P ↔ ∀ᶠ Λ in momentFilter, P Λ := by
  simp only [momentFilter, momentTriples, eventually_bind, eventually_principal, eventually_map,
    eventually_profilesAt, expansionFloor, eventually_inf_principal, eventually_atTop, Set.mem_ofPred_eq,
    expansionHolds_iff, and_imp]
  rfl

theorem hullMomentFilter_le : hullMomentFilter ≤ momentFilter := by
  intro s hs; change ∀ᶠ Λ in hullMomentFilter, Λ ∈ s
  change ∀ᶠ Λ in momentFilter, Λ ∈ s at hs
  simp only [momentFilter, hullMomentFilter, momentTriples, hullParameterFilter, eventually_bind,
    eventually_principal, eventually_map, Set.mem_ofPred_eq] at hs ⊢
  exact hs.mono fun T hT => largeResponses_iff.2 ⟨0, fun K _ hK => hT K hK.2.2.1⟩

structure MomentConditions (Λ : MomentParameters) : Prop where
  table : Λ.table.Admissible
  floor : Λ.table.floorMin ≤ Λ.floor
  response : ∀ y, Λ.response.Admissible (Λ.table.stepParameters y)
  floor_le : Λ.floor ≤ (Λ.g ^ 2)⁻¹
  min_order : 2 ≤ Λ.k
  max_order : Λ.k ≤ 8
  d_pos : 0 < Λ.d

theorem eventually_momentConditions : ∀ᶠ Λ in momentFilter, MomentConditions Λ := by
  simp only [momentFilter, momentTriples, eventually_bind, eventually_map, eventually_principal,
    Set.mem_ofPred_eq, eventually_profilesAt]
  filter_upwards [assignmentFilter_admissible] with T hT
  intro K hK; filter_upwards [expansionFloor_ge T] with y hy
  intro g _ hf k _ h₂ h₈ R d hd; exact ⟨hT, hy, hK, hf, h₂, h₈, hd⟩

theorem eventually_hullMomentConditions : ∀ᶠ Λ in hullMomentFilter, MomentConditions Λ :=
  eventually_momentConditions.filter_mono hullMomentFilter_le


theorem ForAllPoints.eventually {Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop}
    (h : ForAllPoints Q) : ∀ᶠ Λ in momentFilter,
    ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S := forAllParameters_iff.mp h

theorem ForAllParameters.mono_on {P Q : MomentParameters → Prop} (h : ForAllParameters P)
    (f : ∀ Λ, MomentConditions Λ → P Λ → Q Λ) : ForAllParameters Q := by
  rw [forAllParameters_iff] at h ⊢
  filter_upwards [eventually_momentConditions, h] with Λ hΛ hp using f Λ hΛ hp



theorem ForAllPoints.onHull {Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop}
    (h : ForAllPoints Q) : ∀ᶠ Λ in hullMomentFilter, ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧
    Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S := (ForAllPoints.eventually h).filter_mono hullMomentFilter_le

theorem ForAllHullPoints.eventually {Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop}
    (h : ForAllHullPoints Q) : ∀ᶠ Λ in hullMomentFilter, ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 <
    c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S := forAllHullParameters_iff.mp h

theorem ForAllParameters.inter {P Q : MomentParameters → Prop} (hP : ForAllParameters P)
    (hQ : ForAllParameters Q) : ForAllParameters fun Λ => P Λ ∧ Q Λ :=
  forAllParameters_iff.mpr ((forAllParameters_iff.mp hP).and (forAllParameters_iff.mp hQ))

theorem ForAllParameters.of_admissible {P : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop}
    (h : WeightedResponses.HoldsAtAdmissibleParameters P) : ForAllParameters fun Λ => P Λ.table Λ.floor := by
  intro a ha; obtain ⟨L₀, r₀, hr, H⟩ := h a ha; refine ⟨L₀, r₀, 0, hr, ?_⟩
  intro L hodd hL Tb hTa hTL hD _ _ hrt _ Kr _
  exact match H L hodd hL Tb hTa hTL hD hrt with | ⟨y₀, Y⟩ => ⟨y₀, fun y hy hR hW g _ _ k _ _ _ R d _ => Y y hy hR hW⟩

theorem ForAllParameters.of_response {P : ParameterAssignment → ResponseParameters → ℝ → Prop}
    (h : FreeEnergies.AtResponseParameters P) : ForAllParameters fun Λ => P Λ.table Λ.response Λ.floor := by
  rw [atResponseParameters_iff] at h; rw [forAllParameters_iff]
  simp only [responseFilter, momentFilter, momentTriples, eventually_bind, eventually_map, eventually_iSup,
    eventually_principal, Set.mem_ofPred_eq, eventually_profilesAt] at h ⊢
  exact h.mono fun T hT K _ => (hT K).mono fun _ hy _ _ _ _ _ _ _ _ _ _ => hy

theorem forAllParameters_of_holdsOnParameters {P : ParameterAssignment → ℝ → Prop}
    (h : ResponseInTheExpansion.HoldsOnParameterFamilies P) : ForAllParameters fun Λ => P Λ.table Λ.floor :=
  ForAllParameters.of_response (RenormalizationStepParameters.atResponseParameters_of_family h)

theorem ForAllParameters.cold_regime : ForAllParameters fun Λ => Λ.table.HoldsFrom SelectedColdRegimeAt := by
  intro a _
  refine ⟨0, fun _ => 1, 0, fun _ => one_pos, fun L _ _ T _ _ _ _ h _ _ K _ =>
    ⟨0, fun y _ _ _ g _ _ k _ _ _ R d _ => h⟩⟩

theorem eventually_hullFamily {P : ParameterAssignment → ℝ → Prop}
    (h : ResponseInTheExpansion.HoldsOnParameterFamilies P) : ∀ᶠ Λ in hullMomentFilter, P Λ.table Λ.floor :=
  (forAllParameters_iff.mp (forAllParameters_of_holdsOnParameters h)).filter_mono hullMomentFilter_le

end YangMills.Construction.MomentLaw
