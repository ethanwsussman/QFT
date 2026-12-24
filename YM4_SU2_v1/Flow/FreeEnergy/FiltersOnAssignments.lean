import YangMills.Response.Observables.MomentsOfTheFlow

namespace YangMills.Construction.RenormalizationStepParameters
open Filter

/-- Eventual validity for parameter assignments, with the three thresholds chosen together
at each fixed coupling. The radius threshold is a function of the chain parameters. -/
def assignmentFilterWith (Q : ColdStepAtMirrorFrames.StepParameters → Prop) : Filter ParameterAssignment where
  sets := {s | ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧
      ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ T : ParameterAssignment,
        T.coupling = a → T.side = L → T.Admissible → T.ColdStepHolds → T.HoldsFrom Q →
        T.rt ≤ rt₀ T.toChainParameters → C₀ ≤ T.derivBound → T ∈ s}
  univ_sets := fun _ _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, by intros; trivial⟩
  sets_of_superset := by
    rintro s u hs hsu a ha; obtain ⟨L₀, r, C, hr, h⟩ := hs a ha
    exact ⟨L₀, r, C, hr, fun L ho hL T h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      hsu (h L ho hL T h₁ h₂ h₃ h₄ h₅ h₆ h₇)⟩
  inter_sets := by
    rintro s u hs hu a ha; obtain ⟨L₁, r₁, C₁, hr₁, h₁⟩ := hs a ha
    obtain ⟨L₂, r₂, C₂, hr₂, h₂⟩ := hu a ha
    refine ⟨max L₁ L₂, fun c => min (r₁ c) (r₂ c), max C₁ C₂, fun c => lt_min (hr₁ c) (hr₂ c), ?_⟩
    intro L ho hL T e₁ e₂ hD hS hH hr hC
    obtain ⟨hl₁, hl₂⟩ := max_le_iff.mp hL; obtain ⟨ht₁, ht₂⟩ := le_min_iff.mp hr
    obtain ⟨hc₁, hc₂⟩ := max_le_iff.mp hC
    exact ⟨h₁ L ho hl₁ T e₁ e₂ hD hS hH ht₁ hc₁, h₂ L ho hl₂ T e₁ e₂ hD hS hH ht₂ hc₂⟩

/-- Use admissibility already required at each assignment, keeping its three witnesses. -/
theorem assignmentFilterWith.mono_admissible {S : ColdStepAtMirrorFrames.StepParameters → Prop}
    {P Q : ParameterAssignment → Prop} (hp : ∀ᶠ T in assignmentFilterWith S, P T)
    (f : ∀ T, T.Admissible → P T → Q T) : ∀ᶠ T in assignmentFilterWith S, Q T := by
  have hA : ∀ᶠ T in assignmentFilterWith S, T.Admissible :=
    fun _ _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, by intros; assumption⟩
  exact (hA.and hp).mono fun T h => f T h.1 h.2

/-- Join a side-and-radius estimate to a full assignment estimate. The derivative
threshold is inherited from the full estimate alone. -/
theorem assignmentFilterWith.and_side_radius
    {S : ColdStepAtMirrorFrames.StepParameters → Prop} {P Q : ParameterAssignment → Prop}
    (hp : ∀ᶠ T in assignmentFilterWith S, P T)
    (hq : ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (r : ChainParameters → ℝ), (∀ c, 0 < r c) ∧
      ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ T : ParameterAssignment, T.coupling = a → T.side = L →
        T.Admissible → T.rt ≤ r T.toChainParameters → Q T) :
    ∀ᶠ T in assignmentFilterWith S, P T ∧ Q T := by
  refine hp.and (@fun a ha => ?_); obtain ⟨L, r, hr, h⟩ := hq a ha
  exact ⟨L, r, 0, hr, fun l ho hl T e₁ e₂ hD _ _ ht _ => h l ho hl T e₁ e₂ hD ht⟩

/-- Intersect with an estimate uniform in the coupling and side. -/
theorem assignmentFilterWith.and_radius {S : ColdStepAtMirrorFrames.StepParameters → Prop}
    {P Q : ParameterAssignment → Prop} (hp : ∀ᶠ T in assignmentFilterWith S, P T)
    (hq : ∃ r : ChainParameters → ℝ, (∀ c, 0 < r c) ∧ ∀ T : ParameterAssignment,
    T.Admissible → T.rt ≤ r T.toChainParameters → Q T) : ∀ᶠ T in assignmentFilterWith S, P T ∧ Q T := by
  obtain ⟨r, hr, h⟩ := hq
  exact assignmentFilterWith.and_side_radius hp fun _ _ => ⟨0, r, hr, fun _ _ _ T _ _ hD ht => h T hD ht⟩

abbrev assignmentFilter := assignmentFilterWith WeightedResponses.SelectedColdRegimeAt

theorem assignmentFilter_admissible : ∀ᶠ T in assignmentFilter, T.Admissible :=
  fun _ _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, by intros; assumption⟩

open FreeEnergies ResponseInTheExpansion WeightedResponses

/-- Above the floor of an assignment, only levels supporting the two expansion hypotheses enter. -/
def expansionFloor (T : ParameterAssignment) : Filter ℝ :=
  atTop ⊓ 𝓟 {y | ExpansionHolds (T.stepParameters y)}

/-- Thresholds for a family of expansions on parameter assignments. -/
def familyFilter : Filter (ParameterAssignment × ℝ) :=
  assignmentFilter.bind fun T => (expansionFloor T).map (Prod.mk T)

/-- The level threshold may depend on the response parameters as well as the assignment. -/
def responseFilter : Filter (ParameterAssignment × ResponseParameters × ℝ) :=
  assignmentFilter.bind fun T => ⨆ K : ResponseParameters, (expansionFloor T).map fun y => (T, K, y)

theorem atResponseParameters_iff {P : ParameterAssignment → ResponseParameters → ℝ → Prop} :
    AtResponseParameters P ↔ ∀ᶠ x in responseFilter, P x.1 x.2.1 x.2.2 := by
  simp only [responseFilter, eventually_bind, eventually_iSup, eventually_map,
    expansionFloor, eventually_inf_principal, Set.mem_ofPred_eq, eventually_atTop]
  rfl

theorem holdsOnParameterFamilies_iff {P : ParameterAssignment → ℝ → Prop} :
    HoldsOnParameterFamilies P ↔ ∀ᶠ x in familyFilter, P x.1 x.2 := by
  simp only [familyFilter, eventually_bind, eventually_map, expansionFloor, eventually_inf_principal,
    Set.mem_ofPred_eq, eventually_atTop]
  change (∀ᶠ T in assignmentFilter, _) ↔ _
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun T => exists_congr fun y₀ => forall_congr' fun y =>
    imp_congr_right fun _ => ⟨fun h e => h e.returns_at e.wilson_expansion, fun h hr hw => h ⟨hr, hw⟩⟩

theorem expansionFloor_ge (T : ParameterAssignment) : ∀ᶠ y in expansionFloor T, T.floorMin ≤ y :=
  Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop T.floorMin)

theorem responseFilter_admissible : ∀ᶠ x in responseFilter, x.1.Admissible ∧ x.1.floorMin ≤ x.2.2 := by
  rw [responseFilter, eventually_bind]; filter_upwards [assignmentFilter_admissible] with T hT
  simp only [eventually_iSup, eventually_map]; exact fun _ => (expansionFloor_ge T).mono fun _ h => ⟨hT,h⟩


theorem atResponseParameters_of_family {P : ParameterAssignment → ℝ → Prop} (h : HoldsOnParameterFamilies P) :
    AtResponseParameters fun T _ y => P T y := by
  rw [holdsOnParameterFamilies_iff] at h; rw [atResponseParameters_iff]
  simp only [familyFilter, responseFilter, eventually_bind, eventually_iSup, eventually_map] at h ⊢
  exact h.mono fun T hy _ => hy

end YangMills.Construction.RenormalizationStepParameters
