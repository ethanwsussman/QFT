import YangMills.Continuum.Tests.SeparatedTupleFunctionals
import YangMills.Moments.Correlations.NumbersOfTheLaw

noncomputable section

namespace YangMills.Construction.LevelTestFunctions

private abbrev E4 : Type := TestFunctions.EuclideanFourSpace

def centeredLevelData {n : ℕ} (K s m : ℕ) (φ : Fin n → E4 → ℝ) : LevelTestFunctions.LevelData n where
  fn := φ
  windowLevel := K
  scaleLevel := s
  sideExponent := m
  center := fun _ => 0
theorem supAdmissible_centeredLevelData {n : ℕ} {L K s m : ℕ} (hL : 1 < L) {R d : ℝ} {φ : Fin n → E4 → ℝ} (hφ : MomentLaw.IsSupTestFamily R d φ)
    (hs : s ≤ K) (hR : 0 ≤ R) (hm : 4 * (R + 1) ≤ (L : ℝ) ^ m) : (centeredLevelData K s m φ).SupAdmissible L R d := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL.le
  have hKp : (0 : ℝ) < (L : ℝ) ^ K := by positivity
  refine ⟨hφ, hs, ?_, rfl, hR⟩
  · show 2 * R * (L : ℝ) ^ s ≤ ((2 * L ^ m : ℕ) : ℝ) / 4 * (L : ℝ) ^ K; push_cast
    have h1 : 2 * R ≤ 2 * (L : ℝ) ^ m / 4 := by linarith
    calc 2 * R * (L : ℝ) ^ s ≤ 2 * R * (L : ℝ) ^ K := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hs) (by positivity)
      _ ≤ 2 * (L : ℝ) ^ m / 4 * (L : ℝ) ^ K := mul_le_mul_of_nonneg_right h1 hKp.le

private lemma dist_ofLp_le_supDist (x y : E4) : dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ MomentLaw.supDist x y := by
  refine dist_pi_le_iff'.mpr fun a => ?_
  rw [Real.dist_eq]; exact le_ciSup (f := fun a => |x a - y a|) (Set.finite_range _).bddAbove a

def scaledFamily {n : ℕ} (c r : ℝ) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Fin n → E4 → ℝ :=
  fun i x => c * f i (r • WithLp.ofLp x)
private theorem tsupport_scaledFamily {n : ℕ} {c r : ℝ} {f : Fin n → (Fin 4 → ℝ) → ℝ} {i : Fin n} {x : E4}
    (hx : x ∈ tsupport (scaledFamily c r f i)) : r • WithLp.ofLp x ∈ tsupport (f i) := by
  exact tsupport_comp_subset_preimage (f i) (show Continuous fun y : E4 => r • WithLp.ofLp y by fun_prop)
    (tsupport_mul_subset_right (f := fun _ => c) (g := fun y : E4 => f i (r • WithLp.ofLp y)) hx)

theorem exists_scaling_constants {n : ℕ} [NeZero n] (X : TestSpaces.SepTupleOfCard n) {L : ℝ} (hL : 1 ≤ L) :
    ∃ c R d : ℝ, 0 < c ∧ 0 ≤ R ∧ 0 < d ∧ ∀ r : ℝ, 1 / L ≤ r → r ≤ 1 → MomentLaw.IsSupTestFamily R d (scaledFamily c r X.1) := by
  classical
  have hcpt (k) : HasCompactSupport (X.1 k) := (X.2.1 k).2.1
  have hcd (k) : ContDiff ℝ 1 (X.1 k) := (X.2.1 k).1.of_le (by simp)
  obtain ⟨d, hd, hdis⟩ := SeparatedTuplesR4.exists_disjoint_cthickenings
    (A := fun k => tsupport (X.1 k)) hcpt X.2.2
  choose Lp hLp using fun k => ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hcpt k) (hcd k) one_ne_zero
  choose M hM using fun k => (hcpt k).exists_bound_of_continuous (hcd k).continuous
  obtain ⟨B, hB⟩ := (Set.finite_range fun k => max (Lp k : ℝ) (M k)).bddAbove
  let W := max 1 B; have hW0 : 0 < W := lt_of_lt_of_le one_pos (le_max_left ..)
  have hW (k) : (Lp k : ℝ) ≤ W ∧ M k ≤ W := max_le_iff.mp ((hB (Set.mem_range_self k)).trans (le_max_right _ _))
  obtain ⟨R, hR0, hR⟩ := (isCompact_iUnion fun k => hcpt k).isBounded.exists_pos_norm_le
  have hL0 := lt_of_lt_of_le zero_lt_one hL
  refine ⟨W⁻¹, R * L, d, inv_pos.2 hW0, mul_nonneg hR0.le hL0.le, hd, fun r hr1 hr2 => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  refine ⟨fun i x => ?_, fun i x y => ?_, fun i => ?_, fun i x hx a => ?_, fun i j hij x hx y hy => ?_⟩
  · show |W⁻¹ * X.1 i (r • WithLp.ofLp x)| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.2 hW0), inv_mul_le_iff₀ hW0, mul_one]
    simpa only [Real.norm_eq_abs] using (hM i (r • WithLp.ofLp x)).trans (hW i).2
  · show |W⁻¹ * X.1 i (r • WithLp.ofLp x) - W⁻¹ * X.1 i (r • WithLp.ofLp y)| ≤ MomentLaw.supDist x y
    have h1 := (hLp i).dist_le_mul (r • WithLp.ofLp x) (r • WithLp.ofLp y)
    rw [dist_smul₀, Real.norm_of_nonneg hr0.le, Real.dist_eq] at h1
    have h2 : r * dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ MomentLaw.supDist x y :=
      (mul_le_of_le_one_left dist_nonneg hr2).trans (dist_ofLp_le_supDist x y)
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hW0), inv_mul_le_iff₀ hW0]
    exact h1.trans (mul_le_mul (hW i).1 h2 (by positivity) hW0.le)
  · have h1 : HasCompactSupport (fun z : Fin 4 → ℝ => X.1 i (r • z)) :=
      (hcpt i).comp_homeomorph (Homeomorph.smulOfNeZero r hr0.ne')
    suffices h2 : HasCompactSupport (fun x : E4 => X.1 i (r • WithLp.ofLp x)) from h2.mul_left
    · exact h1.comp_homeomorph (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  · have h1 := hR _ (Set.mem_iUnion.2 ⟨i, tsupport_scaledFamily hx⟩)
    have h2 : |r * x a| ≤ R := by
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using (norm_le_pi_norm (r • WithLp.ofLp x) a).trans h1
    rw [abs_mul, abs_of_pos hr0] at h2
    have hrL : 1 ≤ r * L := by rwa [div_le_iff₀ hL0] at hr1
    calc |x a| ≤ (r * L) * |x a| := le_mul_of_one_le_left (abs_nonneg _) hrL
      _ = (r * |x a|) * L := by ring
      _ ≤ R * L := mul_le_mul_of_nonneg_right h2 hL0.le
  · -- A smaller distance would place the scaled point in both closed collars.
    by_contra! h
    refine Set.disjoint_left.mp (hdis hij) (Metric.self_subset_cthickening _ (tsupport_scaledFamily hx))
      (Metric.mem_cthickening_of_dist_le _ _ _ _ (tsupport_scaledFamily hy) ?_)
    rw [dist_smul₀, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_left dist_nonneg hr2).trans ((dist_ofLp_le_supDist x y).trans h.le)

end YangMills.Construction.LevelTestFunctions
