import YangMills.Continuum.Tests.LocalFunctionalsOfAForm
noncomputable section
open Set
open scoped ENNReal ContDiff

namespace YangMills.Construction.Grid
open Bumps ConfigSpace
variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin n → Fin 4 → ℤ
abbrev Pair (n : ℕ) := Idx n × Idx n
def mesh (j : ℕ) : ℝ := PieceScales.dyadicScale j / 16
theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh PieceScales.dyadicScale; positivity
theorem mesh_scale (j : ℕ) : mesh j * (16 * 2 ^ j) = 1 := by
  unfold mesh PieceScales.dyadicScale; rw [zpow_neg, zpow_natCast]; field_simp
theorem mesh_le (j : ℕ) : mesh j ≤ 1 / 16 :=
  div_le_div_of_nonneg_right (zpow_le_one_of_nonpos₀ (by norm_num) (by simp)) (by norm_num)
theorem mesh_succ (j : ℕ) : mesh j = 2 * mesh (j+1) := by
  simp only [mesh, PieceScales.dyadicScale, zpow_neg, zpow_natCast, pow_succ]; field_simp
def block (j : ℕ) (z : Fin 4 → ℤ) (y : Fin 4 → ℝ) := ∏ c, mollifiedIndicator (y c / mesh j - z c)
/-- At level j this asks for separation at least 2^(-j) between centres.
    The outer boxes extend only two mesh units from their centres. -/
def Good (z : Idx n) : Prop := ∀ i k, i ≠ k → ∃ c, 16 ≤ |z i c - z k c|
def factor (j : ℕ) : ℤ := if j = 0 then 1 else 2
def Overlap (j : ℕ) (p : Pair n) : Prop :=
  ∀ i c, |p.1 i c - factor j * p.2 i c| ≤ 3
/-- Keep a fine box paired with an overlapping coarse box when the fine box
    is separated and the coarse box is not. Level zero uses the full second grid. -/
def Active (j : ℕ) (p : Pair n) : Prop := Good p.1 ∧ (j ≠ 0 → ¬Good p.2) ∧ Overlap j p
def activeIndices (n : ℕ) : Set (ℕ × Pair n) := {p | Active p.1 p.2}
def piece (j : ℕ) (p : Pair n) (x : Config n) : ℂ :=
  ((∏ i, block j (p.1 i) (x i) : ℝ) : ℂ) * ((∏ i, block (j-1) (p.2 i) (x i) : ℝ) : ℂ)
def centre (j : ℕ) (z : Idx n) : Config n := fun i c => mesh j * z i c
def radius (j : ℕ) (z : Idx n) := max 0 (‖centre j z‖ - mesh j)
def Near (j : ℕ) (z : Idx n) (x : Config n) := ∀ i c, |x i c - mesh j * z i c| ≤ mesh j
def leibnizBase : ℝ := (2^12)^3 * (derivativeBound^4)^2
def leibnizConst (n : ℕ) := leibnizBase ^ n
def taylorConst (n : ℕ) := (5 ^ 5 * Real.exp 32) ^ n
def countConst (n : ℕ) := ((7 * 65 : ℝ) ^ 4) ^ n
end YangMills.Construction.Grid

namespace YangMills.Construction.ExtensionConstants
open ConfigSpace Grid Bumps LocalKernel
/-- The local estimate and the count of boxes contribute a fixed factor per
point. No additional factorial is needed when extending the moments. -/
def extBase : ℝ := 8 * localConst * leibnizBase * (5^5 * Real.exp 32) * (7 * 65)^4
theorem extBase_pos : 0 < extBase := by unfold extBase localConst envelope leibnizBase derivativeBound; positivity
def extConst (n a : ℕ) : ℝ := 4 * 2 ^ a * extBase ^ n
end YangMills.Construction.ExtensionConstants
