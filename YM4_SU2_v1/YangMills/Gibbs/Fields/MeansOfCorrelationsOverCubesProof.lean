import YangMills.Lattice.Coordinates.ClosedFormsWithVanishingAveragesAreDifferencesProof
import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
import YangMills.Gibbs.Fields.ReflectionsOfOneFamily
import YangMills.Gibbs.Towers.SumsOverThePointsOfThePlaneWavesProof
open Filter MeasureTheory YangMills.Construction.InfiniteLattice
open scoped Topology ComplexConjugate InnerProductSpace
namespace YangMills.Construction.LatticePhases.CubeErgodic
section MeanErgodic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

/-- Among vectors with the prescribed mean and limiting correlations take one
of least norm. Its translates satisfy the same constraints, so strict convexity
forces them all to coincide. -/
theorem fixed_representative (T : (Fin 4 → ℤ) → H →ₗᵢ[ℂ] H) (hadd : ∀ k l x, T (k + l) x = T k (T l x))
    (X Y C : H) (hC : ∀ k, T k C = C) (w : ℕ → Fin 4 → ℤ) {L : ℂ} (h : ∀ k, Tendsto
    (fun n => ⟪X, T (w n) (T k Y)⟫_ℂ) atTop (𝓝 L)) : ∃ Q, (∀ k, T k Q = Q) ∧ ⟪C, Q⟫_ℂ = ⟪C, Y⟫_ℂ ∧ ⟪X, Q⟫_ℂ = L := by
  let F := fun k n Z => ⟪X, T (w n) (T k Z)⟫_ℂ
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let S := {Z : H | ⟪C, Z⟫_ℂ = ⟪C, Y⟫_ℂ ∧ ∀ k, Tendsto (fun n => F k n Z) atTop (𝓝 L)}
  have hc : Convex ℝ S := by
    intro U hu V hv a b _ _ hab
    have havg (z : ℂ) : (a : ℂ) * z + (b : ℂ) * z = z := by
      rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
    rw [← Complex.coe_smul, ← Complex.coe_smul b]
    refine ⟨by rw [inner_add_right, inner_smul_right, inner_smul_right, hu.1, hv.1, havg], fun k => ?_⟩
    simpa only [F, map_add, map_smul, inner_add_right, inner_smul_right, havg] using
      ((hu.2 k).const_mul (a : ℂ)).add ((hv.2 k).const_mul (b : ℂ))
  have hs : IsClosed S := by
    change IsClosed ({Z | ⟪C, Z⟫_ℂ = ⟪C, Y⟫_ℂ} ∩ {Z | ∀ k, Tendsto (fun n => F k n Z) atTop (𝓝 L)})
    refine (isClosed_eq (continuous_const.inner (𝕜 := ℂ) continuous_id) continuous_const).inter ?_
    rw [Set.ofPred_forall]; refine isClosed_iInter fun k => ?_
    have hlip (n) : LipschitzWith ‖X‖₊ (F k n) := LipschitzWith.of_dist_le_mul fun U V => by
      simpa only [F, dist_eq_norm, coe_nnNorm, ← inner_sub_right, ← map_sub, LinearIsometry.norm_map] using
        norm_inner_le_norm X (T (w n) (T k (U - V))) (𝕜 := ℂ)
    exact (LipschitzWith.uniformEquicontinuous _ _ hlip).equicontinuous.isClosed_setOfPred_tendsto continuous_const
  obtain ⟨Q, hQ, hmin⟩ := exists_norm_eq_iInf_of_complete_convex (K := S) ⟨Y, rfl, h⟩ hs.isComplete hc 0
  have hfix (j) : T j Q = Q := by
    have hj : T j Q ∈ S := by
      refine ⟨?_, fun k => ?_⟩
      · rw [← hC j, (T j).inner_map_map, hC j, hQ.1]
      · simpa only [F, hadd] using hQ.2 (k+j)
    by_contra hne; have hm := hc hj hQ (one_half_pos.le) (one_half_pos.le) (add_halves 1)
    have hle := hmin.le.trans (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨_, hm⟩ : S))
    exact ((norm_midpoint_lt_iff ((T j).norm_map Q)).mpr hne).not_ge (by
        simpa only [zero_sub, norm_neg, smul_add, LinearIsometry.norm_map] using hle)
  refine ⟨Q, hfix, hQ.1, tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℕ))) ?_⟩
  simpa only [F, hfix] using hQ.2 0
end MeanErgodic
variable {a : ℝ}
noncomputable def latticePointOf (a : ℝ) (k : Fin 4 → ℤ) : LatticePoint a := ⟨fun μ => (k μ : ℝ) * a, k, fun _ => rfl⟩
theorem latticePointOf_add (k l : Fin 4 → ℤ) :
    latticePointOf a (k + l) = latticePointOf a k + latticePointOf a l := map_add (latticePointHom a) k l
theorem latticePointOf_zero : latticePointOf a 0 = 0 := map_zero (latticePointHom a)
theorem exists_latticePointOf (v : LatticePoint a) : ∃ k, latticePointOf a k = v := latticePointHom_surjective a v
variable {ν : Measure (GaugeField a)} [IsProbabilityMeasure ν]
noncomputable def l2Shift (h : IsShiftInvariant ν) (k : Fin 4 → ℤ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (h (latticePointOf a k)).measurePreserving
theorem coeFn_l2Shift (h : IsShiftInvariant ν) (k : Fin 4 → ℤ) (X : Lp ℂ 2 ν) :
    l2Shift h k X =ᵐ[ν] fun U => X ((shift (latticePointOf a k)).pullbackField U) :=
  Lp.coeFn_compMeasurePreserving X (h (latticePointOf a k)).measurePreserving
theorem l2Shift_add (h : IsShiftInvariant ν) (k l : Fin 4 → ℤ) (X : Lp ℂ 2 ν) :
    l2Shift h (k + l) X = l2Shift h k (l2Shift h l X) := by
  have hk := (h (latticePointOf a k)).measurePreserving
  have hl := (h (latticePointOf a l)).measurePreserving
  refine Eq.trans ?_ (Lp.compMeasurePreserving_comp_apply X hl hk)
  refine Lp.ext ((coeFn_l2Shift h (k + l) X).trans ?_)
  simpa only [Function.comp_def, latticePointOf_add, shift_pullbackField_add] using
    (Lp.coeFn_compMeasurePreserving X (hl.comp hk)).symm
omit [IsProbabilityMeasure ν] in
theorem inner_eq_integral_conj_mul {X Y : Lp ℂ 2 ν} {X' Y' : GaugeField a → ℂ} (hX : X =ᵐ[ν] X')
    (hY : Y =ᵐ[ν] Y') : ⟪X, Y⟫_ℂ = ∫ U, conj (X' U) * Y' U ∂ν := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hX, hY] with U h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
theorem l2Shift_toLp_ae (h : IsShiftInvariant ν) (k : Fin 4 → ℤ) {A : GaugeField a → ℂ}
    (hA : MemLp A 2 ν) : l2Shift h k (hA.toLp A) =ᵐ[ν] (shift (latticePointOf a k)).actOn A :=
  (hA.comp_measurePreserving (h (latticePointOf a k)).measurePreserving).coeFn_toLp
end YangMills.Construction.LatticePhases.CubeErgodic
