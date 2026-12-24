import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Tests.SchwingerFunctions
import YangMills.Response.Model.BoundedRuns
noncomputable section

namespace YangMills.Construction.TopAux.NonemptyTestClasses

def unitBump (y : Fin 4 → ℝ) : ℝ := Real.smoothTransition (2 - ∑ i, y i ^ 2)

def scaledBump (d : ℝ) (c : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := unitBump ((32 / d) • (x - c))

def lineCentre (d : ℝ) (i : Fin 4) : Fin 4 → ℝ := Pi.single 0 (5 / 4 * d * ((i : ℕ) : ℝ))

def bumpQuadruple (d : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i => scaledBump d (lineCentre d i)

end YangMills.Construction.TopAux.NonemptyTestClasses

namespace YangMills

open Construction Construction.TopAux.NonemptyTestClasses

open Construction.TestFunctions Construction.PeriodicLattice

/-- The smooth bump is supported in the ball of radius 3/40, and the other
test is its translate by three units along axis zero. -/
def fixedReferenceBump (x : Fin 4 → ℝ) : ℝ := scaledBump (6 / 5) 0 x

def fixedReferenceTests (L M : ℕ) : Fin 2 → FourTorus L M → ℝ := fun i => periodize (torusSide L M)
    (![fixedReferenceBump, fun x => fixedReferenceBump (x - Pi.single 0 3)] i)

end YangMills

namespace YangMills.BranchHot
open Set Construction Construction.TestFunctions Construction.PeriodicLattice

/-- A positive lower bound for flows with a controlled endpoint, in the units of the fixed pair. -/
def FiniteReferencePairLowerBoundAt (p : TorusLumps.StepParameters) (Bs G : ℝ) (mFloor : ℕ) : Prop := ∃ d₀ ∈
    Ioc (0 : ℝ) (1 / 40), ∀ m : ℕ+, mFloor ≤ (m : ℕ) → ∀ u : ℕ, (6 / 5 : ℝ) * meshSize p.side (u : ℤ) ∈ Ioc
    (0 : ℝ) d₀ → ∃ ρ > (0 : ℝ), ∃ k₀ : ℕ, ∀ (K : ℕ+) (β : ℝ), k₀ ≤ (K : ℕ) → TotalDensities.BoundedRun p Bs G K β →
    ρ ≤ (SchwingerFunctions.connectedSchwinger p.side ((m:ℕ)+u) ((K:ℕ)-u) β (fixedReferenceTests p.side ((m:ℕ)+u))).re
end YangMills.BranchHot
