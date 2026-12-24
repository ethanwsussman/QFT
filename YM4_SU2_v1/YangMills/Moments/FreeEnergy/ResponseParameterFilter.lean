import YangMills.Flow.FreeEnergy.FiltersOnAssignments
import YangMills.Expansion.FreeEnergy.LocalHullOfAChain

namespace YangMills.Construction.HullTrees
open Filter RenormalizationStepParameters WeightedResponses ColdStepAtMirrorFrames FreeEnergies

/-- Response parameters compatible with the table at every floor. -/
def responseConditions (T : ParameterAssignment) (Kr : ResponseParameters) : Prop :=
  Kr.η₃ = T.η₃ ∧ Kr.N₀ = T.N 0 ∧ (∀ y : ℝ, Kr.Admissible (T.stepParameters y)) ∧
    ∃ Cs y₁ : ℝ, 0 ≤ Cs ∧ ∀ y : ℝ, y₁ ≤ y → ReturnsAtParameters T Kr Cs y

/-- The lower bound on `Kc` can depend on the table. -/
def largeResponses (T : ParameterAssignment) : Filter ResponseParameters :=
  Filter.comap ResponseParameters.Kc atTop ⊓ 𝓟 {K | responseConditions T K}

def hullParameterFilter : Filter (ParameterAssignment × ResponseParameters × ℝ) :=
  assignmentFilter.bind fun T => (largeResponses T).bind fun K => (expansionFloor T).map fun y => (T, K, y)

theorem largeResponses_iff {T : ParameterAssignment} {P : ResponseParameters → Prop} :
    (∀ᶠ K in largeResponses T, P K) ↔ ∃ M : ℝ, ∀ K : ResponseParameters, M ≤ K.Kc → responseConditions T K → P K := by
  rw [largeResponses, eventually_inf_principal, (atTop_basis.comap ResponseParameters.Kc).eventually_iff]; simp

/-- Unpack the expansion assumptions shared by the hull and moment filters. -/
theorem expansionHolds_iff {p : TorusLumps.StepParameters} : ExpansionHolds p ↔ StepReturn.ExpansionReturnsAt p ∧
      ∀ β : ℝ, p.y₁ ≤ β → TorusLumps.HasExpansion p 0 β (TorusLumps.wilsonWeight β) :=
  ⟨fun h => ⟨h.returns_at, h.wilson_expansion⟩, fun h => ⟨h.1, h.2⟩⟩

theorem eventuallyInParameters_filter {P : ParameterAssignment → ResponseParameters → ℝ → Prop} :
    EventuallyInParameters P ↔ ∀ᶠ x in hullParameterFilter, P x.1 x.2.1 x.2.2 := by
  simp only [hullParameterFilter, eventually_bind, largeResponses_iff, eventually_map, expansionFloor,
    eventually_inf_principal, Set.mem_ofPred_eq, eventually_atTop, responseConditions, expansionHolds_iff, and_imp]
  rfl

/-- Intersect hull estimates at a common assignment, response and expansion floor. -/
theorem EventuallyInParameters.inter {P Q : ParameterAssignment → ResponseParameters → ℝ → Prop}
    (hp : EventuallyInParameters P) (hq : EventuallyInParameters Q) :
    EventuallyInParameters fun T K y => P T K y ∧ Q T K y :=
  eventuallyInParameters_filter.2 ((eventuallyInParameters_filter.1 hp).and (eventuallyInParameters_filter.1 hq))

/-- A table-dependent argument above a further floor preserves the side, radius,
derivative and response thresholds of a hull estimate. -/
theorem EventuallyInParameters.mono_above {P Q : ParameterAssignment → ResponseParameters → ℝ → Prop}
    (hp : EventuallyInParameters P) (f : ∀ T : ParameterAssignment, T.Admissible → ∃ b : ℝ, ∀ y : ℝ,
    b ≤ y → ∀ K : ResponseParameters, (T.stepParameters y).Admissible → K.Admissible (T.stepParameters y) →
    ExpansionHolds (T.stepParameters y) → P T K y → Q T K y) : EventuallyInParameters Q := by
  change ∀ᶠ T in assignmentFilter, _ at hp ⊢
  refine assignmentFilterWith.mono_admissible hp ?_
  rintro T hD ⟨M, hM⟩; obtain ⟨b, h⟩ := f T hD
  refine ⟨M, fun K hC hη hN hA hR => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hM K hC hη hN hA hR; refine ⟨max y₀ (max b T.floorMin), fun y hy hr hw => ?_⟩
  obtain ⟨hy₀', hb, hf⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  exact h y hb K (hD.fits y hf) (hA y) ⟨hr, hw⟩ (hy₀ y hy₀' hr hw)

theorem EventuallyInParameters.of_floor {Q : ParameterAssignment → ResponseParameters → ℝ → Prop}
    (h : ∀ T : ParameterAssignment, T.Admissible → ∃ b : ℝ, ∀ y : ℝ, b ≤ y → ∀ K : ResponseParameters,
    (T.stepParameters y).Admissible → K.Admissible (T.stepParameters y) → Q T K y) : EventuallyInParameters Q := by
  refine EventuallyInParameters.mono_above (P := fun _ _ _ => True) ?_ fun T hD => ?_
  · exact fun _ _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, fun _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨0, fun _ _ _ _ _ _ => ⟨0, fun _ _ _ _ => trivial⟩⟩⟩
  obtain ⟨b, hb⟩ := h T hD; exact ⟨b, fun y hy K hfit hK _ _ => hb y hy K hfit hK⟩
end YangMills.Construction.HullTrees
