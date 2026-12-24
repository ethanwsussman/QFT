import YangMills.Lattice.Coordinates.GaugeConfigurations
open Filter Set
open scoped Topology
noncomputable section
namespace YangMills.Construction.Coordinates
abbrev ComplexCoordinates (N : ℕ) : Type := Fin N → ℂ
namespace ComplexCoordinates
def stdBasisVector {N : ℕ} (j : Fin N) : ComplexCoordinates N := Pi.single j 1
def IsHolomorphicIn {N N' : ℕ} (O : Set (ComplexCoordinates N))
    (f : ComplexCoordinates N → ComplexCoordinates N') : Prop := IsOpen O ∧ ContinuousOn f O ∧
    ∀ a ∈ O, ∀ j : Fin N, ∀ᶠ ζ in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun ζ : ℂ => f (a + ζ • stdBasisVector j)) ζ
theorem IsHolomorphicIn.of_differentiableOn {N N' : ℕ}
    {O : Set (ComplexCoordinates N)} {f : ComplexCoordinates N → ComplexCoordinates N'}
    (hO : IsOpen O) (h : DifferentiableOn ℂ f O) :
    ComplexCoordinates.IsHolomorphicIn O f := ⟨hO, h.continuousOn, fun a ha j => by
  have hline : Continuous fun ζ : ℂ => a + ζ • stdBasisVector j := by fun_prop
  have hnear : ∀ᶠ ζ in 𝓝 (0 : ℂ), a + ζ • stdBasisVector j ∈ O :=
    hline.continuousAt.eventually_mem (hO.mem_nhds (by simpa using ha))
  filter_upwards [hnear] with ζ hζ
  have hd : DifferentiableAt ℂ (fun ζ : ℂ => a + ζ • stdBasisVector j) ζ := by fun_prop
  exact (h.differentiableAt (hO.mem_nhds hζ)).comp ζ hd⟩
def IsHolomorphicVia {E E' : Type} {N N' : ℕ} (e : E ≃ ComplexCoordinates N)
    (e' : E' ≃ ComplexCoordinates N') (O : Set E) (f : E → E') : Prop := IsHolomorphicIn (e '' O) (e' ∘ f ∘ e.symm)
end ComplexCoordinates
end YangMills.Construction.Coordinates


