import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Response.Observables.LawOfTheDrawsBelow
import YangMills.Response.Observables.PairsAtALevel
import YangMills.Response.Bounds.OneNumberOfOneTotalProof
namespace YangMills.Construction.AbelianSecondOrder
open BlockAverages TorusLumps
noncomputable def decayWeight (b : ℝ) (p : ℕ) (u : LatticeBond) : ℝ :=
  (1 + (offsetSupNorm u.1 : ℝ)) ^ p * Real.exp (-b * offsetSupNorm u.1)
theorem decayWeight_nonneg (b : ℝ) (p : ℕ) (u : LatticeBond) : 0 ≤ decayWeight b p u := by
  unfold decayWeight; positivity
theorem summable_decayWeight {b : ℝ} (hb : 0 < b) (p : ℕ) : Summable (decayWeight b p) := by
  have h := LatticeProductSums.summable_on_finite_fibre (J := Fin 4)
    (LatticeProductSums.summable_exp_sup_pow (ι := Fin 4) hb p) (fun _ => by positivity)
  exact h.congr fun u => by simp only [decayWeight, offsetSupNorm, neg_mul, mul_comm]
theorem growth_linearPotential (A : Fin 4 → Fin 4 → imaginaryQuaternions) :
    HasPolynomialGrowth (linearPotential A) := by
  refine HasPolynomialGrowth.of_affine (fun μ ν => (1 / 2 : ℝ) • A ν μ) 0 fun x μ => ?_
  simp only [linearPotential, Pi.zero_apply, add_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _

/-- Polynomially growing bond probes are summable against exponential
locality in any diameter that bounds both distances from the origin. -/
theorem summable_probes {B B' : LatticeBond → imaginaryQuaternions}
    (hB : HasPolynomialGrowth B) (hB' : HasPolynomialGrowth B') {r : ℝ} (hr : 0 < r)
    (D : LatticeBond → LatticeBond → ℕ) (hD : ∀ c c', max (offsetSupNorm c.1) (offsetSupNorm c'.1) ≤ D c c') :
    Summable fun cc : LatticeBond × LatticeBond => ‖B cc.1‖ * ‖B' cc.2‖ * Real.exp (-(r * D cc.1 cc.2)) := by
  have one {A : LatticeBond → imaginaryQuaternions} (hA : HasPolynomialGrowth A) :
      Summable fun c : LatticeBond => ‖A c‖ * Real.exp (-(r / 2 * offsetSupNorm c.1)) := by
    obtain ⟨K, p, hp⟩ := hA
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun c => ?_)
      ((summable_decayWeight (half_pos hr) p).mul_left K)
    rw [decayWeight, ← mul_assoc, neg_mul]; exact mul_le_mul_of_nonneg_right (hp c) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun cc => ?_)
    ((one hB).mul_of_nonneg (one hB') (fun _ => by positivity) (fun _ => by positivity))
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h := hD cc.1 cc.2
  have ha := Nat.cast_le (α := ℝ) |>.mpr ((le_max_left _ _).trans h)
  have hb := Nat.cast_le (α := ℝ) |>.mpr ((le_max_right _ _).trans h)
  nlinarith
end YangMills.Construction.AbelianSecondOrder

namespace YangMills.Construction.TorusLumps.PotentialSums
open AbelianSecondOrder
theorem summable_potentialNorm_pairs {r : ℝ} (hr : 0 < r) : Summable fun cc : LatticeBond × LatticeBond =>
    potentialNorm cc.1 * potentialNorm cc.2 * Real.exp (-(r * bondPairDiam cc.1 cc.2)) :=
  summable_probes (growth_linearPotential unitPlaneCurvature)
    (growth_linearPotential unitPlaneCurvature) hr bondPairDiam (fun _ _ => le_max_left _ _)
theorem exp_le_expansionWeight (rt n₁ : ℝ) (m : ℕ) : Real.exp (rt / 2 ^ 10 * m) ≤ expansionWeight rt n₁ m := by
  unfold expansionWeight
  generalize (16000 : ℕ) = k; exact le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
attribute [local irreducible] expansionWeight in
theorem expansionWeight_pos (rt n₁ : ℝ) (m : ℕ) : 0 < expansionWeight rt n₁ m :=
  (Real.exp_pos _).trans_le (exp_le_expansionWeight rt n₁ m)
theorem bddAbove_expansionWeight_mul_exp {rt n₁ : ℝ} (hrt : 0 < rt) (hn : 0 < n₁) :
    BddAbove (Set.range fun m : ℕ => expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m))) := by
  have h := (ColdStepAtMirrorFrames.TransportConditions.tendsto_weight_mul_exp_neg 16000 n₁
    (show 0 < rt / 2 ^ 10 by positivity)).comp tendsto_natCast_atTop_atTop
  exact h.bddAbove_range
attribute [local irreducible] expansionWeight in
theorem potentialSumsFinite : PotentialSumsFinite := fun rt n₁ hrt hn => by
  have hB := summable_potentialNorm_pairs (r := rt / 2 ^ 6) (by positivity)
  have hG0 := summable_potentialNorm_pairs (r := rt / 2 ^ 10) (by positivity)
  have nn (c) : 0 ≤ potentialNorm c := norm_nonneg _
  have hG : Summable (fun cc : LatticeBond × LatticeBond => potentialNorm cc.1 * potentialNorm cc.2 /
      expansionWeight rt n₁ (bondPairDiam cc.1 cc.2)) := by
    refine Summable.of_nonneg_of_le (fun cc => ?_) (fun cc => ?_) hG0
    · exact div_nonneg (mul_nonneg (nn _) (nn _)) (expansionWeight_pos _ _ _).le
    · rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (nn _) (nn _))
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (exp_le_expansionWeight _ _ _)
  have hb := bddAbove_expansionWeight_mul_exp hrt hn
  have hle (m : ℕ) : expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m)) ≤
      weightGrowthSup rt n₁ := le_ciSup hb m
  refine ⟨hB, hG, hb, hle, ?_, ?_, ?_⟩
  · exact tsum_nonneg fun cc => mul_nonneg (mul_nonneg (nn _) (nn _)) (Real.exp_pos _).le
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun cc =>
      div_nonneg (mul_nonneg (nn _) (nn _)) (expansionWeight_pos _ _ _).le)
  · simpa [expansionWeight] using hle 0
end YangMills.Construction.TorusLumps.PotentialSums
