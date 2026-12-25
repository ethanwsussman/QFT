import Solution.Response.Observables.CardinalityOfTorusBalls  import Solution.Minimizers.Chains.RegularityInSmallCoordinates  import Solution.Polymers.Contours.ClassesOfTheGas  import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  import Solution.Polymers.Contours.GradientsOfTwoSettingsProof  set_option autoImplicit false
namespace YangMills.Construction  open scoped Quaternion  open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps FieldMoves StepSettings ExponentialSums TorusMirror DensityDifferences
noncomputable abbrev MirrorDensities.offset {m : ℕ} (z y : TorusSite m) : Fin 4 → ℤ := offsetFrom z y
open MirrorDensities
theorem MirrorDensities.add_siteOfInt_offset {m : ℕ} [NeZero m] (z y : TorusSite m) : z + siteOfInt (offset z y) = y := add_siteOfInt_offsetFrom z y
theorem MirrorDensities.abs_offset_le {m : ℕ} [NeZero m] (z y : TorusSite m) (i : Fin 4) : |offset z y i| ≤ (_root_.YangMills.Construction.TorusFields.supDist y z : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast (show (offset z y i).natAbs ≤ TorusFields.supDist y z from (TorusFields.supDist_le_iff y z _).mp le_rfl i)
noncomputable def MirrorDensities.mirrorBond {N : ℕ} (r : ℕ) (z : TorusSite N) (b : TorusBond N) : TorusBond (4 * r) := (siteOfInt (offset z b.1), b.2)
theorem MirrorDensities.supDist_le_supportDiam {m k : ℕ} (y : TorusSite m) (c : Fin k → TorusBond m) (l : Fin k) : _root_.YangMills.Construction.TorusFields.supDist y (c l).1 ≤ supportDiam y c := (Finset.le_sup (f := fun l : Fin k => _root_.YangMills.Construction.TorusFields.supDist y (c l).1) (Finset.mem_univ l)).trans (le_max_left _ _)
theorem MirrorDensities.supDist_bonds_le_supportDiam {m k : ℕ} (y : TorusSite m) (c : Fin k → TorusBond m) (l l' : Fin k) : TorusFields.supDist (c l).1 (c l').1 ≤ supportDiam y c := (LevelAction.supDist_le_bondListSpread c l l').trans (le_max_right _ _)
theorem MirrorDensities.div_weight_le_mul_exp (ℓ : TorusLumps.StepParameters) {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : A / ℓ.weight m ≤ A * Real.exp (-ℓ.weightRate * m) := by rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hA (Real.exp_pos _) (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
end YangMills.Construction  namespace YangMills.Construction.StepSettings  open scoped Quaternion  open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps FieldMoves MirrorDensities ExponentialSums
-- Spend rate r on summing over centres and keep d for the separation of the two bonds.
-- After scaling by the interpolation step only one exponential remains.
theorem mul_exp_neg_le_self {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) : τ * Real.exp (-a) ≤ τ := mul_le_of_le_one_right hτ.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
-- At distance d we interpolate at scale r, using the range for nearby
-- bonds and d itself for distant bonds. Both leave the same decay margin.
theorem bound_of_empty {v main T δ ρ d rr : ℝ} (hT : 0 ≤ T) (hmain : 0 ≤ main) (hρ : δ / 32 ≤ ρ) (hd : 0 ≤ d) (hb : v ≤ main * Real.exp (-ρ * d)) : v ≤ (main + T * Real.exp (-δ * rr / 64)) * Real.exp (-(δ / 32) * d) := by exact hb.trans (mul_le_mul (le_add_of_nonneg_right (by positivity)) (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity))
