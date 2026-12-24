import YangMills.Polymers.Contours.TopFieldOffTheHull
import YangMills.Polymers.Contours.TopFrameOfATorus
namespace YangMills.Construction.ColdFieldAction
open RenormalizationStepParameters TorusFields in
def ColdActionBound : Prop :=
  ∀ P : ParameterAssignment, P.Admissible → ∃ C : ℝ, 0 ≤ C ∧ ∀ (t n : ℕ) [NeZero n], P.n₀ ≤ n → ∀ (s : ℝ) (A : TorusField n), 0 < s → s ≤ P.threshold →
    IsCold s A → actionAtLevel P.coupling P.side t Finset.univ A ≤ C * s ^ 2 * (n : ℝ) ^ 4
open TorusFields StepCosts BlockAverages TopLevelSites TorusFrame RenormalizationStepParameters
theorem levelShare_bounds_of_cold {T : ParameterAssignment} (hT : T.Admissible)
    (t : ℕ) {n : ℕ} [NeZero n] (hn : T.n₀ ≤ n) {s : ℝ} (hs : 0 < s) (hsσ : s ≤ T.threshold)
    {U : TorusField n} (hcold : TorusFields.IsCold s U) (z : TorusSite n) : 0 ≤ levelShare T.coupling T.side
    (t + 1) Finset.univ z U ∧ levelShare T.coupling T.side (t + 1) Finset.univ z U ≤ T.N 0 * s ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, hchain⟩ := hT.chain
  have hn4 : 4096 ≤ n := hT.n₀_ge.trans hn
  have hext : ∀ i, (torusFrame T.side t n).extent i = n := fun _ => rfl
  have hamb : IsAdmissibleAmbient (torusFrame T.side t n) := isAdmissibleAmbient_torusFrame (by omega)
  have hreg : IsOrthantRegular (cellsOfSites (torusFrame T.side t n) (Finset.univ : Finset (TorusSite n))) 2047 := by
    rw [cellsOfSites_univ hext]; exact isOrthantRegular_finiteCells (fun i => show 0 < n from NeZero.pos n) _
  have hcoldFrame : IsCold (cellsOfSites (torusFrame T.side t n) (Finset.univ : Finset (TorusSite n)))
    (torusFrame T.side t n).top s (readAtLevel (torusFrame T.side t n) (torusFrame T.side t n).top U) := by
    simpa only [cellsOfSites_univ hext] using! isCold_readAtLevel hext hcold
  have hle : s ≤ T.σA := by linarith [hT.σ_le, hT.σ_pos]
  have hall := hchain (torusFrame T.side t n) 2047 _ rfl hamb (by norm_num) hreg s _ hs hle hcoldFrame
  exact hall.2.2.1.2.2.2.2.2.2.2.1 (torusSiteInFrame (torusFrame T.side t n) (torusFrame T.side t n).top z)

theorem coldActionBound_of_sharesSumToAction (hShares : SharesSumToAction) : ColdActionBound := fun T hT => by
  obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := hT.chain
  have hN0 := hN 0; refine ⟨T.N 0 + 8, by positivity, ?_⟩
  intro t n _ hn s U hs hsσ hcold; have hn4 : 4096 ≤ n := hT.n₀_ge.trans hn
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 4 := by simp [TorusSite, ZMod.card]
  cases t with
  | zero =>
    show wilsonAction Finset.univ U ≤ _
    calc
      wilsonAction Finset.univ U ≤ 8 * s ^ 2 * (n : ℝ) ^ 4 :=
        wilsonAction_le_of_curvature U s fun x μ ν h => (hcold x μ ν h).le
      _ ≤ (T.N 0 + 8) * s ^ 2 * (n : ℝ) ^ 4 := by nlinarith [(show 0 ≤ T.N 0 * s ^ 2 * (n : ℝ) ^ 4 by positivity)]
  | succ t =>
    have hsum := hShares T.coupling T.side t n Finset.univ U (by linarith [hT.a_ge])
      (Nat.pos_of_ne_zero (NeZero.ne _)) (by omega)
    rw [← hsum]
    have hsite (z : TorusSite n) : levelShare T.coupling T.side (t + 1) Finset.univ z U ≤ T.N 0 * s ^ 2 :=
      (levelShare_bounds_of_cold hT t hn hs hsσ hcold z).2
    calc ∑ y : TorusSite n, levelShare T.coupling T.side (t + 1) Finset.univ y U ≤
          ∑ _y : TorusSite n, T.N 0 * s ^ 2 :=
          Finset.sum_le_sum fun z _ => hsite z
      _ = (Fintype.card (TorusSite n) : ℝ) * (T.N 0 * s ^ 2) := by simp
      _ = T.N 0 * s ^ 2 * (n : ℝ) ^ 4 := by rw [hcard]; ring
      _ ≤ (T.N 0 + 8) * s ^ 2 * (n : ℝ) ^ 4 := by nlinarith [(show 0 ≤ s ^ 2 * (n : ℝ) ^ 4 by positivity)]
end YangMills.Construction.ColdFieldAction
