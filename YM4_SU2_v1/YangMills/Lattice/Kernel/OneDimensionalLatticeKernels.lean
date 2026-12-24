import Mathlib
noncomputable section
namespace YangMills.Construction.LatticeKernel
open Complex
def laplacianSymbol (θ : ℝ) : ℝ := 2 - 2 * Real.cos θ
def discreteHeatKernel (t : ℝ) (m : ℤ) : ℂ := (1 / (2 * (Real.pi : ℂ))) *
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (I * (m : ℂ) * (θ : ℂ)) * (Real.exp (-t * laplacianSymbol θ) : ℂ)
def gaussianHeatKernel (t ξ : ℝ) : ℝ := Real.exp (-ξ ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)
def fwdDiff (f : ℤ → ℂ) (m : ℤ) : ℂ := f (m + 1) - f m
def bwdDiff (f : ℤ → ℂ) (m : ℤ) : ℂ := f m - f (m - 1)
inductive DiffKind
  | identity
  | forward
  | backward
  | laplacian
  deriving DecidableEq
def diffOp : DiffKind → (ℤ → ℂ) → ℤ → ℂ
  | .identity, f => f
  | .forward, f => fwdDiff f
  | .backward, f => bwdDiff f
  | .laplacian, f => fwdDiff (bwdDiff f)
def diffOrder : DiffKind → ℕ
  | .identity => 0
  | .forward => 1
  | .backward => 1
  | .laplacian => 2
def diffMultiplier : DiffKind → ℝ → ℂ
  | .identity, _ => 1
  | .forward, θ => Complex.exp (I * (θ : ℂ)) - 1
  | .backward, θ => 1 - Complex.exp (-(I * (θ : ℂ)))
  | .laplacian, θ => -(laplacianSymbol θ : ℂ)
def axisWeight (n : ℕ) (C s : ℝ) (a : DiffKind) (j : ℤ) : ℝ := C * s ^ (diffOrder a + 1) * ((1 + |(j : ℝ)| * s) ^ n)⁻¹

def AxisEstimate (n : ℕ) (C : ℝ) : Prop := 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (a : DiffKind) (j : ℤ),
    let s := (Real.sqrt t)⁻¹; let D := diffOp a (discreteHeatKernel t) j
    let G := ((iteratedDeriv (diffOrder a) (gaussianHeatKernel t) (j : ℝ) : ℝ) : ℂ)
    ‖D‖ ≤ axisWeight n C (Real.sqrt (max t 1))⁻¹ a j ∧ ‖G‖ ≤ axisWeight n C s a j ∧
    (1 ≤ t → ‖D - G‖ ≤ axisWeight n C s a j * s)

end YangMills.Construction.LatticeKernel
