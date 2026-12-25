import Solution.Expansion.FreeEnergy.LocalHullOfAChain  import Solution.Expansion.Observables.LocalChainAboveALevel  set_option autoImplicit false
namespace YangMills.Construction.MomentLaw  open Filter RenormalizationStepParameters
/-- Finitely many scalar estimates use the same table and floor. -/
def momentFilter : Filter MomentParameters where
  sets := {s | ForAllParameters fun Λ => Λ ∈ s}
  univ_sets := by intro a ha; exact ⟨0, fun _ => 1, fun _ => one_pos, fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ _ _ _ _ _ _ _ _ => Set.mem_univ _⟩⟩
  sets_of_superset := by intro s t hs hst a ha; obtain ⟨L, r, hr, H⟩ := hs a ha; refine ⟨L, r, hr, ?_⟩; intro M ho hM T hTa hTL hD hc hrt; obtain ⟨y₀, f⟩ := H M ho hM T hTa hTL hD hc hrt; exact ⟨y₀, fun y hy k _ h₂ h₈ R d hd => hst (f y hy k h₂ h₈ R d hd)⟩
  inter_sets := by intro s t hs ht a ha; obtain ⟨⟨L, r, hr, H⟩, ⟨M, q, hq, G⟩⟩ := hs a ha, ht a ha; refine ⟨max L M, fun c => min (r c) (q c), fun c => lt_min (hr c) (hq c), ?_⟩; intro N ho hN T hTa hTN hD hc hrt; obtain ⟨⟨hL,hM⟩, ⟨hr',hq'⟩⟩ := max_le_iff.mp hN, le_min_iff.mp hrt; obtain ⟨⟨y₁,f⟩, ⟨y₂,g⟩⟩ := H N ho hL T hTa hTN hD hc hr', G N ho hM T hTa hTN hD hc hq'; exact ⟨max y₁ y₂, fun y hy k _ h₂ h₈ R d hd => ⟨f y (max_le_iff.mp hy).1 k h₂ h₈ R d hd, g y (max_le_iff.mp hy).2 k h₂ h₈ R d hd⟩⟩
theorem forAllParameters_iff {P : MomentParameters → Prop} : ForAllParameters P ↔ ∀ᶠ Λ in momentFilter, P Λ := Iff.rfl
structure MomentConditions (Λ : MomentParameters) : Prop where
  table : Λ.table.Admissible
  floor : Λ.table.floorMin ≤ Λ.floor
  min_order : 2 ≤ Λ.k
  max_order : Λ.k ≤ 8
  d_pos : 0 < Λ.d
theorem eventually_momentConditions : ∀ᶠ Λ in momentFilter, MomentConditions Λ := by apply forAllParameters_iff.mp; intro a ha; exact ⟨0, fun _ => 1, fun _ => one_pos, fun _ _ _ T _ _ hD _ _ => ⟨T.floorMin, fun _ hy _ _ hk hk' _ _ hd => ⟨hD, hy, hk, hk', hd⟩⟩⟩
theorem ForAllPoints.eventually {Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop} (h : ForAllPoints Q) : ∀ᶠ Λ in momentFilter,
    ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S := forAllParameters_iff.mp h
theorem forAllParameters_of_holdsOnParameters {P : ParameterAssignment → ℝ → Prop} (h : ScalarTables P) : ForAllParameters fun Λ => P Λ.table Λ.floor := by intro a ha; obtain ⟨L,r,hr,H⟩ := h a ha; refine ⟨L,r,hr,?_⟩; intro N ho hN T hTa hTN hD hc hrt; obtain ⟨y₀,f⟩ := H N ho hN T hTa hTN hD hc hrt; exact ⟨y₀, fun y hy _ _ _ _ _ _ _ => f y hy⟩
