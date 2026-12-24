import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import YangMills.Flow.Towers.PowersOfTheMassivePropagatorProof
import YangMills.Expansion.Coupling.OrderedSlopeData
import YangMills.StepBounds.StepResponse

noncomputable section

open scoped Topology
namespace YangMills.Construction.Tower.ConstantProbe
open MeasureTheory Set
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open MassivePropagator

attribute [local irreducible] MassivePropagator.resolvent latticeSymbol in
private theorem resolvent_derivative {z : ℝ} (hz : 0 < z) (q : AmbientSpace) : ∃ L : AmbientSpace →L[ℝ] ℝ,
    HasFDerivAt (resolvent z) L q ∧ ∀ i : Fin 4, L (Pi.single i 1) = -2 * Real.sin (q i) * resolvent z q ^ 2 := by
  have hsym : HasFDerivAt latticeSymbol
      (∑ i, (2 * Real.sin (q i)) • (ContinuousLinearMap.proj i : AmbientSpace →L[ℝ] ℝ)) q := by
    unfold latticeSymbol; refine HasFDerivAt.fun_sum fun i _ => ?_
    have h : HasFDerivAt (fun q : AmbientSpace => 2 - 2 * Real.cos (q i)) _ q :=
      (((hasFDerivAt_apply i q).cos).const_mul 2).const_sub 2
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_); simp; ring
  have hne : latticeSymbol q + z ≠ 0 := (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz).ne'
  have hD := (hasDerivAt_inv hne).comp_hasFDerivAt q (hsym.add_const z)
  rw [show resolvent z = fun x => (latticeSymbol x + z)⁻¹ from funext (resolvent_eq z)]
  refine ⟨_, hD, fun i => ?_⟩
  have hsum : (∑ j, (2 * Real.sin (q j)) • (ContinuousLinearMap.proj j : AmbientSpace →L[ℝ] ℝ))
      (Pi.single i 1) = 2 * Real.sin (q i) := by simp [Pi.single_apply]
  simp [hsum, inv_pow]; ring

/-- Integrate a coordinate derivative whose primitive vanishes on the two corresponding faces. -/
private theorem integral_partial_zero (i : Fin 4) (f d : AmbientSpace → ℝ)
    (hd : Continuous d) (hb : ∀ q, Real.sin (q i) = 0 → f q = 0) (h : ∀ q, ∃ L : AmbientSpace →L[ℝ] ℝ,
    HasFDerivAt f L q ∧ L (Pi.single i 1) = d q) : ∫ q in brillouinZone, d q = 0 := by
  choose L hL he using h
  have hc : Continuous f := continuous_iff_continuousAt.2 fun q => (hL q).continuousAt
  let F : AmbientSpace → Fin 4 → ℝ := fun q => Pi.single i (f q)
  let F' : AmbientSpace → AmbientSpace →L[ℝ] Fin 4 → ℝ := fun q =>
    (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) i).comp (L q)
  have hsum (q) : ∑ j, F' q (Pi.single j 1) j = d q := by rw [← he q]; simp [F', Pi.single_apply]
  have hF : Continuous F := (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) i).continuous.comp hc
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable (fun _ : Fin 4 => -Real.pi)
    (fun _ => Real.pi) (fun _ => by linarith [Real.pi_pos]) F F' ∅ countable_empty hF.continuousOn
    (fun q _ => (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp q (hL q))
    (by simp_rw [hsum]; exact integrableOn_brillouinZone hd)
  simp_rw [hsum] at hdiv; rw [brillouinZone, hdiv]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hface (c : ℝ) (hc : Real.sin c = 0) (x : Fin 3 → ℝ) : F (Fin.insertNth j c x) j = 0 := by
    by_cases e : j = i
    · subst j; simp only [F, Pi.single_eq_same]
      apply hb; simp [hc]
    · simp [F, e]
  simp only [hface _ Real.sin_pi, hface _ (show Real.sin (-Real.pi) = 0 from by simp)]; simp

def divergencePart (z : ℝ) (i j : Fin 4) (q : AmbientSpace) : ℝ :=
  let r := resolvent z q
  16/3 * (Real.cos (q i) * Real.cos (q j) * r^2
    - 4*Real.sin (q i)^2 * Real.cos (q j) * r^3
    - 2*Real.cos (q i) * Real.sin (q j)^2 * r^3
    + 12*Real.sin (q i)^2 * Real.sin (q j)^2 * r^4)

private theorem integral_divergencePart {z : ℝ} (hz : 0 < z) {i j : Fin 4} (hne : j ≠ i) :
    ∫ q in brillouinZone, divergencePart z i j q = 0 := by
  have hG := continuous_resolvent hz
  refine integral_partial_zero i (fun q =>
    (16/3)*(Real.sin (q i) * (Real.cos (q j)*resolvent z q^2 - 2*(Real.sin (q j)^2*resolvent z q^3)))) _
    (by unfold divergencePart; fun_prop) (fun q h => by simp [h]) fun q => ?_
  obtain ⟨L, hL, he⟩ := resolvent_derivative hz q
  have hbc := (hasFDerivAt_apply j q).cos; have hbs := (hasFDerivAt_apply j q).sin
  refine ⟨_, (((hasFDerivAt_apply i q).sin).mul ((hbc.mul (hL.pow 2)).sub
    (((hbs.pow 2).mul (hL.pow 3)).const_mul (2:ℝ)))).const_mul ((16:ℝ)/3), ?_⟩
  simp [he, divergencePart, hne]; ring

/-- Use the singular coefficient directly, keeping the two total derivatives
so that the pointwise remainder is only of order one propagator. -/
def quartic (z : ℝ) (q : AmbientSpace) : ℝ :=
  88/3 * resolvent z q ^ 2 + (divergencePart z 0 1 q + divergencePart z 1 0 q)

theorem quartic_reduction {z : ℝ} (hz : 0 < z) :
    brillouinAverage (quartic z) = 88/3 * brillouinAverage (fun q => resolvent z q ^ 2) := by
  have hG := continuous_resolvent hz
  have hd (i j : Fin 4) : Continuous (divergencePart z i j) := by unfold divergencePart; fun_prop
  have hc : Continuous (fun q => (88/3:ℝ) * resolvent z q ^ 2) := by fun_prop
  have hsum : (∫ q in brillouinZone, divergencePart z 0 1 q + divergencePart z 1 0 q) = 0 := by
    exact (integral_add (integrableOn_brillouinZone (hd 0 1)) (integrableOn_brillouinZone (hd 1 0))).trans
      ((congrArg₂ (· + ·) (integral_divergencePart (i:=0) (j:=1) hz (by decide))
        (integral_divergencePart (i:=1) (j:=0) hz (by decide))).trans (zero_add _))
  have hq : (∫ q in brillouinZone, quartic z q) = 88/3 * ∫ q in brillouinZone, resolvent z q ^ 2 := by
    refine (integral_add (integrableOn_brillouinZone hc) (integrableOn_brillouinZone ((hd 0 1).add (hd 1 0)))).trans ?_
    simp only [Pi.add_apply, hsum, add_zero]; rw [integral_const_mul]
  unfold brillouinAverage
  unfold brillouinZone at hq; rw [hq]; ring

/-- The logarithmic coefficient, independent of the lattice spacing. -/
theorem scalar_uv : ∃ C : ℝ, ∀ z : ℝ, 0 < z → z ≤ 1 →
      |brillouinAverage (quartic z) - 11 / (6 * Real.pi ^ 2) * Real.log (1 / z)| ≤ C := by
  obtain ⟨C,h⟩ := powerBounds_holds; refine ⟨88/3*C,fun z hz hz1 => ?_⟩
  have e : 11 / (6 * Real.pi ^ 2) * Real.log (1 / z) =
      (88/3) * (1 / (16 * Real.pi ^ 2) * Real.log (1 / z)) := by ring
  rw [quartic_reduction hz,e,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 88/3)]
  exact mul_le_mul_of_nonneg_left ((h z hz).2 hz1) (by norm_num)
end YangMills.Construction.Tower.ConstantProbe

namespace YangMills.Construction.RunningCouplingSlope
open Filter Tower Matrices

/-! Extracting the common slope from the constant-link probe.
`CellProof` combines the fixed-depth winding transfer and the uniform
comparison with the scalar integral to discharge both hypotheses. -/

def Quiet.axis (L k : ℕ) (x : ℝ) (i : Fin 3) : ComplexMatrix2 :=
  ComplexMatrix2.matExp (Complex.I • (((finestMesh L k * x : ℝ) : ℂ) • ComplexMatrix2.pauliFamily i))

def Helix.linkAxis (L k : ℕ) (s t : ℝ) (μ : Fin 4) : ComplexMatrix2 :=
  if μ = 0 then Quiet.axis L k s 2 else if μ = 1 then Quiet.axis L k t 1 else 1

def Quiet.linkValue (L n k : ℕ) (p : ℝ × ℝ) (e : PositiveEdge L n k 0) : ComplexMatrix2 :=
  Helix.linkAxis L k p.1 p.2 e.property.choose
end YangMills.Construction.RunningCouplingSlope

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Filter RenormalizationStepParameters SlopeCoefficient CouplingFlow
open Tower Tower.MassivePropagator Tower.ConstantProbe Matrices

theorem grows {L : ℕ} (hl : 1 < L) : Tendsto (fun n : ℕ => 2*L^n) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hl).const_mul_atTop' two_pos

/-- The constant two-colour probe at the bottom mesh. -/
def links (L n k : ℕ) (s t : ℝ) : Edge L n k 0 → ComplexMatrix2 :=
  fieldOfPositiveValues (Quiet.linkValue L n k (s,t))

/-- The quiet determinant with zero multiplier per top cell. -/
def energy (a : ℝ) (L k n : ℕ) (s t : ℝ) : ℝ :=
  chainFreeEnergy a (quietPoint (links L n k s t)) 0 / ((2 * L ^ n : ℕ) : ℝ)^4

/-- Half the coefficient of s² t². -/
def response (a : ℝ) (L k n : ℕ) : ℝ := deriv (deriv (fun s => deriv (deriv (energy a L k n s)) 0)) 0 / 8

/-- At each fixed depth the quiet response tends to the sum of the step slopes. -/
def TwistTransfer (a : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∀ b : ℕ → ℝ, (∀ j, HasSlopeCoefficient atTop (stepGaugeTotal a 1 L j) (b j)) → ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun n => response a L k n) atTop (𝓝 (∑ j ∈ Finset.range k, b j))

def UniformComparison (a : ℝ) (L : ℕ) : Prop := ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
    |response a L k n - brillouinAverage (quartic (((L : ℝ)^k)⁻¹ ^ 2))| ≤ B

theorem of_probes {a : ℝ} {L : ℕ} [NeZero L] (hL : 1 < L) (hT : TwistTransfer a L) (hU : UniformComparison a L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ → ℝ, (∀ j, HasSlopeCoefficient atTop (stepGaugeTotal a 1 L j) (b j)) →
      HasAverageSlope b (slopeConst L) C := by
  obtain ⟨B,hB⟩ := hU; obtain ⟨D,hD⟩ := scalar_uv
  refine ⟨max 0 (B+D),le_max_left ..,fun b hb => ?_⟩
  have hp (k : ℕ) : |∑ j ∈ Finset.range k, b j - (k:ℝ)*slopeConst L| ≤ max 0 (B+D) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have ht := hT b hb k hk; let z := (((L : ℝ)^k)⁻¹)^2
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL.le
    have hz : 0 < z := by unfold z; positivity
    have hle : z ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
    have hx : 11 / (6 * Real.pi ^ 2) * Real.log (1 / z) = (k:ℝ)*slopeConst L := by
      unfold z slopeConst; rw [one_div, Real.log_inv, Real.log_pow, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hy := hx ▸ hD z hz hle
    have hv := le_of_tendsto (ht.sub_const (brillouinAverage (quartic z))).abs (hB k hk)
    exact (abs_sub_le _ (brillouinAverage (quartic z)) _).trans ((add_le_add hv hy).trans (le_max_right ..))
  intro i j hij; rw [Finset.sum_Ico_eq_sub _ hij, abs_le]
  constructor <;> linarith only [abs_le.mp (hp i),abs_le.mp (hp j)]

end YangMills.Construction.RunningCouplingSlope.Helix
end
