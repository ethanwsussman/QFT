import YangMills.Continuum.Tests.DyadicPieceScales
import YangMills.Continuum.Tests.DiagonalFlatSchwartz
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
import YangMills.Foundations.Analysis.SmoothBumps
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal Matrix

namespace YangMills.Construction.ShellPieces
def closedBox (a : Fin 4 → ℝ) (s : ℝ) : Set (Fin 4 → ℝ) := {y | ∀ c, |y c - a c| ≤ s / 2}
theorem mem_closedBox_iff (z a : Fin 4 → ℝ) (s : ℝ) : z ∈ closedBox a s ↔ ∀ c, |z c - a c| ≤ s / 2 := Iff.rfl
end YangMills.Construction.ShellPieces

namespace YangMills.Construction.ConfigSpace
variable {n : ℕ}
structure PointSystem (n : ℕ) where
  base : Config n
  scale : ℝ
  scale_pos : 0 < scale
  scale_le_half : scale ≤ 1 / 2
namespace PointSystem
variable (Q : PointSystem n)
def midBox (i : Fin n) : Set (Fin 4 → ℝ) := ShellPieces.closedBox (Q.base i) (3 / 2 * Q.scale)
def outerBox (i : Fin n) : Set (Fin 4 → ℝ) := ShellPieces.closedBox (Q.base i) (2 * Q.scale)
def boxGap : ℝ≥0∞ := ⨅ (i : Fin n) (i' : Fin n) (_ : i ≠ i'), TestFunctions.setDistR4 (Q.outerBox i) (Q.outerBox i')
def IsSeparated : Prop := 0 < Q.boxGap
def supportedClass : Set (Config n → ℂ) := {Φ | ContDiff ℝ ∞ Φ ∧ tsupport Φ ⊆ {x | ∀ i, x i ∈ Q.midBox i}}
end PointSystem
end YangMills.Construction.ConfigSpace

namespace YangMills.Construction.ConfigSpace.BoxGeometry
open TestFunctions TorusMetric
variable {n : ℕ}

theorem sqrt_sum_sq_le_two_mul {v : Fin 4 → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ c, |v c| ≤ b) :
    Real.sqrt (∑ c, v c ^ 2) ≤ 2 * b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hc (c) : v c ^ 2 ≤ b ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h c) 2
  calc ∑ c, v c ^ 2 ≤ ∑ _c : Fin 4, b ^ 2 := Finset.sum_le_sum fun c _ => hc c
    _ = (2 * b) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

theorem setDistR4_anti {A A' B B' : Set (Fin 4 → ℝ)} (hA : A ⊆ A') (hB : B ⊆ B') : setDistR4 A' B' ≤ setDistR4 A B := by
  unfold setDistR4
  exact le_iInf₂ fun a ha => le_iInf₂ fun b hb => iInf₂_le_of_le a (hA ha) (iInf₂_le_of_le b (hB hb) le_rfl)
theorem base_mem_outerBox (Q : PointSystem n) (i : Fin n) : Q.base i ∈ Q.outerBox i := fun c => by
  simp only [sub_self, abs_zero]; linarith [Q.scale_pos]
theorem boxGap_ne_top (Q : PointSystem n) (hn : 2 ≤ n) : Q.boxGap ≠ ⊤ := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h1 : Q.boxGap ≤ setDistR4 (Q.outerBox ⟨0, by omega⟩) (Q.outerBox ⟨1, by omega⟩) :=
    iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ hne))
  have h2 : setDistR4 (Q.outerBox ⟨0, by omega⟩) (Q.outerBox ⟨1, by omega⟩) ≤
      ENNReal.ofReal (euclidNormVec (Q.base ⟨0, by omega⟩ - Q.base ⟨1, by omega⟩)) :=
    iInf₂_le_of_le _ (base_mem_outerBox Q _) (iInf₂_le _ (base_mem_outerBox Q _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1.trans h2)
theorem outerBox_subset_closedBallR4 (Q : PointSystem n) (i : Fin n) :
    Q.outerBox i ⊆ closedBallR4 (Q.base i) 1 := fun ⦃y⦄ hy => by
  have hm := Q.scale_pos
  have hc (c) : |(y - Q.base i) c| ≤ Q.scale := (hy c).trans (by linarith)
  have h := sqrt_sum_sq_le_two_mul hm.le hc
  have h2 := Q.scale_le_half
  show euclidNormVec (y - Q.base i) ≤ 1; unfold euclidNormVec; linarith

theorem mem_closedBox_iff {a y : Fin 4 → ℝ} {s : ℝ} :
    y ∈ ShellPieces.closedBox a s ↔ ∀ c, |y c - a c| ≤ s / 2 := ShellPieces.mem_closedBox_iff y a s
theorem closedBox_eq_pi (a : Fin 4 → ℝ) (s : ℝ) :
    ShellPieces.closedBox a s = Set.pi univ (fun c => Icc (a c - s / 2) (a c + s / 2)) := by
  ext y; rw [mem_closedBox_iff]
  simp only [Set.mem_pi, mem_univ, forall_true_left, mem_Icc, abs_le]
  constructor <;> intro h c
  · have := h c
    constructor <;> linarith [this.1, this.2]
  · have := h c
    constructor <;> linarith [this.1, this.2]
theorem isCompact_closedBox (a : Fin 4 → ℝ) (s : ℝ) : IsCompact (ShellPieces.closedBox a s) := by
  exact (closedBox_eq_pi a s).symm ▸ isCompact_univ_pi fun _ => isCompact_Icc
end YangMills.Construction.ConfigSpace.BoxGeometry
