import YangMills.Foundations.Analysis.FiniteMoments
import YangMills.Foundations.Analysis.ExponentialPowerBounds
open Matrix
namespace YangMills.Construction.LinearAlgebra.DecayingInverse
variable {X : Type} [Fintype X]
/-- An exponential increment of size at most a x loses any positive rate b.
The final exponent may also account for a change of distance or an additive offset. -/
theorem weighted_exp_increment {u a b x w z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x)
    (hu : |u| ≤ a * x) (hz : w + (a + b) * x ≤ z) : Real.exp w * |Real.exp u - 1| ≤ (a / b) * Real.exp z := by
  have h₁ : |Real.exp u - 1| ≤ a * x * Real.exp (a * x) :=
    (ExponentialPowerBounds.abs_exp_sub_one_le_of_abs_le hu).trans (ExponentialPowerBounds.exp_sub_one_le_mul_exp _)
  have h₂ : x * Real.exp (w + a * x) ≤ (1 / b) * Real.exp (b * x + (w + a * x)) := by
    simpa using ExponentialPowerBounds.pow_mul_exp_le 1 hb hx (w + a * x)
  calc Real.exp w * |Real.exp u - 1| ≤ Real.exp w * (a * x * Real.exp (a * x)) :=
        mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    _ = a * (x * Real.exp (w + a * x)) := by rw [Real.exp_add]; ring
    _ ≤ a * ((1 / b) * Real.exp (b * x + (w + a * x))) := mul_le_mul_of_nonneg_left h₂ ha
    _ = (a / b) * Real.exp (w + (a + b) * x) := by
      rw [show b * x + (w + a * x) = w + (a + b) * x by ring]; ring
    _ ≤ (a / b) * Real.exp z := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by positivity)

theorem exp_increment {a b x w z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) (hz : w + (a + b) * x ≤ z) :
    Real.exp w * (Real.exp (a * x) - 1) ≤ (a / b) * Real.exp z :=
  (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos w).le).trans
    (weighted_exp_increment (u := a * x) ha hb hx (by rw [abs_of_nonneg (mul_nonneg ha hx)]) hz)

/-- Conjugate the Green equation by the exponential weight.
Symmetry lets us charge both endpoints of each error term to the same row bound. -/
theorem decay_of_symmetric_system {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (S : Matrix ι ι ℝ) (lam r : ℝ) (hlam : 0 < lam) (hr : 0 ≤ r) (hd0 : ∀ i, d i i = 0)
    (hds : ∀ i j, d i j = d j i) (hdt : ∀ i j k, d i k ≤ d i j + d j k) (hs : ∀ i j, S i j = S j i)
    (hfloor : ∀ u : ι → ℝ, lam * ∑ i, u i ^ 2 ≤ ∑ i, ∑ j, u i * S i j * u j)
    (hrow : ∀ i, ∑ j, |S i j| * (Real.exp (r * d i j) - 1) ≤ lam / 2)
    (x : ι → ℝ) (b₀ : ι) (hx : S.mulVec x = Pi.single b₀ 1) (b : ι) : |x b| ≤ 2 / lam * Real.exp (-(r * d b b₀)) := by
  let ρ (i : ι) := Real.exp (r * d i b₀)
  let u (i : ι) := ρ i * x i
  let t (i j) := r * (d i b₀ - d j b₀)
  let K (i j) := |S i j| * (Real.exp (r * d i j) - 1)
  let T (i j) := u i * S i j * u j - u i * ρ i * (S i j * x j)
  have ht (i j) : |1 - Real.exp (t i j)| ≤ Real.exp (r * d i j) - 1 := by
    rw [abs_sub_comm]; apply ExponentialPowerBounds.abs_exp_sub_one_le_of_abs_le
    unfold t; rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hdt j i b₀, hds j i], by linarith [hdt i j b₀]⟩) hr
  have edge (i j) : |T i j| ≤ K i j * |u i| * |u j| := by
    have hratio : Real.exp (t i j) * ρ j = ρ i := by
      unfold t ρ; rw [← Real.exp_add]
      congr 1; ring
    have h : T i j = S i j * (1 - Real.exp (t i j)) * u i * u j := by
      unfold T u; rw [← hratio]; ring
    rw [h, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ht i j) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have hK (i j) : 0 ≤ K i j := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  have symm (i j) : K i j = K j i := by unfold K; rw [hs i j, hds i j]
  have err := FinitePowerEstimates.abs_sum_sum_le_of_row_bound (g := fun i => |u i|) hK symm hrow edge
  have green : ∑ i, ∑ j, u i * ρ i * (S i j * x j) = u b₀ := by
    simp_rw [← Finset.mul_sum]
    change ∑ i, u i * ρ i * S.mulVec x i = u b₀; simp [hx, Pi.single_apply, ρ, hd0]
  let U := ∑ i, u i ^ 2
  have energy : lam / 2 * U ≤ u b₀ := by
    simp only [T, Finset.sum_sub_distrib, green, sq_abs] at err
    unfold U; linarith only [hfloor u, (abs_le.mp err).2]
  have hsq (i) : u i ^ 2 ≤ U :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hub : |u b| ≤ 2 / lam := by
    rw [le_div_iff₀ hlam, ← sq_le_sq₀ (by positivity : 0 ≤ |u b| * lam) (by norm_num : (0:ℝ) ≤ 2), mul_pow, sq_abs]
    have hs' (i) := mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg lam)
    nlinarith only [hs' b, hs' b₀, mul_le_mul_of_nonneg_left energy hlam.le, sq_nonneg (lam * u b₀ - 2)]
  rw [show x b = Real.exp (-(r * d b b₀)) * u b by
    unfold u ρ
    rw [Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne'],
    abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hub (Real.exp_pos _).le

end YangMills.Construction.LinearAlgebra.DecayingInverse
