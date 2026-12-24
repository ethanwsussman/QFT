import YangMills.Gibbs.Chessboard.ChessboardEstimateAndSubadditivityProof
import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori
namespace YangMills.Construction.ReflectedCopies
open YangMills.Construction.ChessboardTori
/-- Grow a cube from the minimal torus by the same factor on each axis.
The exponent is the product of the four stretch factors. -/
theorem tiledIntegralFallsWithPeriods_of_stretch (hl : TorusStretchBound.Statement) :
    TiledIntegralFallsWithPeriods := fun D g _ S hS F hF j => by
  have hd : 1 ≤ D.L ^ j := Nat.one_le_pow _ _ (by have := D.isAdmissible.2; omega)
  let z (v : EvenIndexVector) := tiledIntegral g v S F
  let v₀ := minimalCounts D; let v₁ := v₀.stretch 0 hd
  let v₂ := v₁.stretch 1 hd; let v₃ := v₂.stretch 2 hd
  have he : v₃.stretch 3 hd = cubicCounts D j := by
    apply EvenIndexVector.ext; funext μ
    fin_cases μ <;>
      simp [v₃, v₂, v₁, v₀, EvenIndexVector.stretch, scaleCoord, Function.update, minimalCounts, cubicCounts, mul_comm]
  have step (v : EvenIndexVector) (μ : Fin 4) : (z (v.stretch μ hd)).im = 0 ∧ 0 ≤ (z (v.stretch μ hd)).re ∧
    (z (v.stretch μ hd)).re ≤ (z v).re ^ (D.L ^ j) := (hl ⟨D, g⟩ v μ _ hd S hS F hF).2
  obtain ⟨-, p₁, h₁⟩ := step v₀ 0
  obtain ⟨-, p₂, h₂⟩ := step v₁ 1
  obtain ⟨-, p₃, h₃⟩ := step v₂ 2
  obtain ⟨hi, p₄, h₄⟩ := step v₃ 3; rw [he] at hi p₄ h₄
  have h₁₂ := h₂.trans (pow_le_pow_left₀ p₁ h₁ _); have h₁₂₃ := h₃.trans (pow_le_pow_left₀ p₂ h₁₂ _)
  refine ⟨hi, p₄, (h₄.trans (pow_le_pow_left₀ p₃ h₁₂₃ _)).trans_eq ?_⟩
  rw [← pow_mul, ← pow_mul, ← pow_mul]; exact congrArg (fun n : ℕ => (z v₀).re ^ n) (by ring)
end YangMills.Construction.ReflectedCopies
