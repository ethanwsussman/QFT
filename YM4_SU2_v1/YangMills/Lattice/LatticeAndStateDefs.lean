import Mathlib
noncomputable section
namespace YangMills.Construction.LatticeConventions
abbrev Spacing : Type := {a : ℝ // 0 < a}
abbrev Point : Type := Fin 4 → ℝ
abbrev Direction : Type := Fin 4
def timeAxis : Direction := 3
abbrev SpatialDirection : Type := Fin 3
def SpatialDirection.toDirection (j : SpatialDirection) : Direction := j.castSucc
def basisVector (μ : Direction) : Point := Pi.single μ 1
def euclidDot (x y : Point) : ℝ := ∑ μ, x μ * y μ
def euclidNorm (x : Point) : ℝ := (euclidDot x x) ^ (1 / 2 : ℝ)
def supNorm (x : Point) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
def translateSet (S : Set Point) (v : Point) : Set Point := (fun x => x + v) '' S
theorem supNorm_eq_norm (x : Point) : supNorm x = ‖x‖ := by
  refine le_antisymm (Finset.sup'_le _ _ fun μ _ => norm_le_pi_norm x μ) ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun μ => ?_
    · exact (abs_nonneg _).trans (Finset.le_sup' (fun μ => |x μ|) (Finset.mem_univ 0))
    · exact Finset.le_sup' (fun μ => |x μ|) (Finset.mem_univ μ)
section Functions
variable {X M : Type*}
def conjFun (F : X → ℂ) : X → ℂ := fun x => (starRingEnd ℂ) (F x)
end Functions
end YangMills.Construction.LatticeConventions
end
