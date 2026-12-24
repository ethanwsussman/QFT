import YangMills.Foundations.LinearAlgebra.MatrixCycleExpansion
import YangMills.Moments.Correlations.NumbersOfTheLaw
import YangMills.Moments.Correlations.FarLevelNearTheScale
import YangMills.Expansion.Observables.LocalRestrictionOfATupleProof
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses
open GaussianEnergy (levelEnergyForm)
section Coefficients
variable {L : ℕ} [NeZero L]
open MvPolynomial in
/-- Polynomial integration by parts for coordinates represented by the chain
energy. The same construction applies to curls and to block defects. -/
theorem stein_of_energy_representatives {V : Type} [MeasurableSpace V] {μ : Measure V}
    {ι : Type} [Fintype ι] [DecidableEq ι] {s n : ℕ} [NeZero n] [Fintype (LevelBond L s n)]
    {W : V → LevelChain L s n} (hW : Measurable W) {a : ℝ} (ha : 0 ≤ a)
    (h : IsCanonicalGaussian (levelEnergy a s n) (μ.map W))
    (f : ι → LevelChain L s n →ₗ[ℝ] ℝ) (z : ι → LevelChain L s n) (hz : ∀ i, f i = levelEnergyForm ha s n (z i)) :
    ∃ E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ, (∀ P, E P = ∫ x, eval (fun i => f i (W x)) P ∂μ) ∧
      ∀ i P, E (X i * P) = ∑ j, levelEnergyForm ha s n (z i) (z j) * E (pderiv j P) := by
  let B := levelEnergyForm (L := L) ha s n
  have hB := GaussianEnergy.levelEnergyForm_psd (L := L) ha s n
  let K i j := B (z i) (z j); let U x i := f i (W x)
  have hfm : Measurable fun x i => f i x := Measurable.of_eval fun i => (f i).continuous_of_finiteDimensional.measurable
  have hU : Measurable U := hfm.comp hW
  let v (t : ι → ℝ) := ∑ i, t i • z i
  have he (t) : B (v t) (v t) = ∑ i, ∑ j, t i * K i j * t j := by
    simp only [v, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      have hsym : B (z j) (z i) = B (z i) (z j) := hB.comm _ _
      unfold K; rw [hsym]; ring
  have hg : WickMoments.IsCenteredGaussian K (μ.map U) := by
    haveI := h.isProbabilityMeasure
    have hu : μ.map U = (μ.map W).map (fun x i => f i x) := (Measure.map_map hfm hW).symm
    refine ⟨by rw [hu]; infer_instance, fun t => ?_⟩
    have hc : charFun ((μ.map W).map (B (v t))) 1 = charFun (gaussianReal 0 (B (v t) (v t)).toNNReal) 1 :=
      congrArg (fun ν => charFun ν 1) (GaussianEnergy.map_levelEnergyForm ha h (v t))
    rw [charFun_gaussianReal, charFun_apply,
      integral_map (B (v t)).continuous_of_finiteDimensional.measurable.aemeasurable (by fun_prop),
      Real.coe_toNNReal _ (hB.nonneg _)] at hc
    have hv (x) : B (v t) x = ∑ i, t i * f i x := by
      simp only [v, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hz, B]
    have ht : Continuous (fun ξ : ι → ℝ => Complex.exp (Complex.I * ↑(∑ i, t i * ξ i))) := by fun_prop
    rw [hu, integral_map hfm.aemeasurable ht.aestronglyMeasurable, ← he]; refine Eq.trans ?_ (hc.trans ?_)
    · simp [hv, mul_comm _ Complex.I]
    · congr 1; push_cast; ring
  obtain ⟨hi, hs⟩ := MomentMethod.integrable_and_stein_of_centeredGaussian hg
    (fun i j => hB.comm _ _) (fun t => by rw [← he]; exact hB.nonneg _)
  let E : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun P => ∫ y, eval y P ∂μ.map U
      map_add' := fun P Q => by simp only [map_add]; exact integral_add (hi P) (hi Q)
      map_smul' := fun r P => by simp [smul_eval, integral_const_mul] }
  exact ⟨E, fun P => integral_map hU.aemeasurable (hi P).aestronglyMeasurable, hs⟩
end Coefficients
section Kernel
variable {m : ℕ} [NeZero m]
open Classical in
private theorem torusCurvatureProjection_eq_inner (p p' : OrientedPlaquette m) : torusCurvatureProjection p p' =
    inner ℝ ((curvatureSubspace m).starProjection (EuclideanSpace.single p (1 : ℝ)))
      ((curvatureSubspace m).starProjection (EuclideanSpace.single p' (1 : ℝ))) := by
  rw [Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]; rfl
variable (m) in
private def projectionMatrix : Matrix (OrientedPlaquette m) (OrientedPlaquette m) ℝ := fun a b =>
  torusCurvatureProjection a b
end Kernel
section Law

variable {L m : ℕ} [NeZero L] [NeZero m]
private theorem bottom_energy (X : LevelChain L 0 m) : levelEnergy 0 0 m X = ∑ e, ‖curlVec (X e)‖ ^ 2 := by
  simp only [levelEnergy, curlNorm_sq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq, ResponseInTheExpansion.sum_plaquettesIn_eq] <;> rfl
private theorem bottom_form (X Y : LevelChain L 0 m) :
    GaussianEnergy.levelEnergyForm (a := 0) le_rfl 0 m X Y = ∑ e, inner ℝ (curlVec (X e)) (curlVec (Y e)) := by
  have h := GaussianEnergy.levelEnergyForm_polar (a := 0) le_rfl 0 m X Y
  have hm (e) : curlVec ((X + Y) e) = curlVec (X e) + curlVec (Y e) := curlLinearMap.map_add _ _
  simp only [bottom_energy, hm, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at h; linarith

open GaussianSquareCalculus
private theorem curl_representatives : ∃ z : OrientedPlaquette m × Fin 3 → LevelChain L 0 m,
      (∀ i X, levelEnergyForm (a := 0) le_rfl 0 m (z i) X = curl (X i.2) i.1.1) ∧
      ∀ i j, levelEnergyForm (a := 0) le_rfl 0 m (z i) (z j) = threeCopies (projectionMatrix m) i j := by
  classical
  let v (p : OrientedPlaquette m) := EuclideanSpace.single p (1 : ℝ)
  have hex (p) : ∃ w, curlVec w = (curvatureSubspace m).starProjection (v p) :=
    Submodule.starProjection_apply_mem (curvatureSubspace m) (v p)
  choose w hw using hex
  let z : OrientedPlaquette m × Fin 3 → LevelChain L 0 m := fun i e => if i.2 = e then w i.1 else 0
  have h0 : curlVec (0 : TorusBond m → ℝ) = 0 := curlLinearMap.map_zero
  have row (i X) : levelEnergyForm (a := 0) le_rfl 0 m (z i) X = inner ℝ (v i.1) (curlVec (X i.2)) := by
    rw [bottom_form, Fintype.sum_eq_single i.2]
    · rw [show z i i.2 = w i.1 from if_pos rfl, hw, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (curlVec_mem (X i.2))]
    · intro e he
      rw [show z i e = (0 : TorusBond m → ℝ) from if_neg (Ne.symm he), h0, inner_zero_left]
  refine ⟨z, fun i X => ?_, fun i j => ?_⟩
  · rw [row]; simp [v, EuclideanSpace.inner_single_left, curlVec]
  · rw [row, threeCopies, Matrix.blockDiagonal_apply]; by_cases h : i.2 = j.2
    · rw [show z j i.2 = w j.1 from if_pos h.symm, hw]; simp [h, projectionMatrix, torusCurvatureProjection, v]
    · rw [show z j i.2 = (0 : TorusBond m → ℝ) from if_neg (Ne.symm h), h0, inner_zero_right]
      simp [h]
end Law
theorem trace_list_ofFn_prod {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) [NeZero k] (A : Fin k → Matrix ι ι ℝ) :
    Matrix.trace (List.ofFn A).prod = ∑ b : Fin k → ι, ∏ c : Fin k, A c (b c) (b (c + 1)) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => simpa only [finRotate_apply] using MatrixCycleExpansion.trace_list_prod_eq m A
section Main
variable {L : ℕ} [NeZero L] {K n : ℕ} [NeZero n]
private def weightDiagonal {m : ℕ} [NeZero m] (h : PlaquetteWeight m) : Matrix (OrientedPlaquette m) (OrientedPlaquette m) ℝ :=
  Matrix.diagonal fun a => h a.1
private theorem baseObservable_eq_quadratic (h : PlaquetteWeight (fineSide L K n)) (X : LevelChain L K n) :
    baseObservable h X = ∑ e : Fin 3, (1 / 2) *
      ((fun a : OrientedPlaquette (fineSide L K n) => curl (chainBottom K n X e) a.1) ⬝ᵥ
      (weightDiagonal h).mulVec fun a => curl (chainBottom K n X e) a.1) := by
  simp only [baseObservable, ResponseInTheExpansion.sum_plaquettesIn_eq, curlNorm_sq, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
  simp only [dotProduct, weightDiagonal, Matrix.mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring
private theorem trace_weight_projection_prod {m k : ℕ} [NeZero m] [NeZero k] (h : Fin k → PlaquetteWeight m) (σ : Equiv.Perm (Fin k)) :
    Matrix.trace (List.ofFn fun c : Fin k => weightDiagonal (h (σ c)) * projectionMatrix m).prod =
      ∑ p : Fin k → OrientedPlaquette m, (∏ i, h i (p i).1) * ∏ c : Fin k, torusCurvatureProjection (p (σ c)) (p (σ (c + 1))) := by
  rw [trace_list_ofFn_prod, ← (σ.symm.arrowCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.diagonal_mul, weightDiagonal, projectionMatrix, Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_apply,
    Equiv.symm_symm, Equiv.refl_apply, Finset.prod_mul_distrib]
  congr 1; exact Equiv.prod_comp σ fun i => h i (p i).1
end Main
open MvPolynomial in
theorem baseCurvatureCumulant_of_gaussianQuadratic {L : ℕ} [NeZero L] {a : ℝ} {K n k : ℕ} [NeZero n]
    [NeZero k] (hk : 2 ≤ k) (h : Fin k → PlaquetteWeight (fineSide L K n))
    {μ : Measure (LevelChain L K n)} [IsProbabilityMeasure μ]
    (hn : IsCanonicalGaussian (levelEnergy (L := L) a 0 (fineSide L K n)) (μ.map (chainBottom K n))) :
    jointCumulant μ (fun i X => baseObservable (h i) X) =
      3 * (if k = 2 then 1 / 2 else 1) * ∑ σ ∈ CyclicFormula.unorientedCyclicOrders k,
        ∑ p : Fin k → OrientedPlaquette (fineSide L K n),
        (∏ i, h i (p i).1) * ∏ c : Fin k, torusCurvatureProjection (p (σ c)) (p (σ (c + 1))) := by
  classical
  let m := fineSide L K n; letI : Fintype (LevelBond L 0 m) := inferInstanceAs (Fintype (TorusBond m))
  obtain ⟨z, hz, hcov⟩ := curl_representatives (L := L) (m := m)
  obtain ⟨E, he, hs⟩ := stein_of_energy_representatives (measurable_chainBottom (L := L) K n) (a := 0) le_rfl
    hn (fun i => levelEnergyForm (a := 0) le_rfl 0 m (z i)) z (fun _ => rfl)
  have he' (P) : E P = ∫ X, eval (fun i : OrientedPlaquette m × Fin 3 =>
      curl (chainBottom K n X i.2) i.1.1) P ∂μ := by
    rw [he P]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
      congrArg (fun u => eval u P) (funext fun i => hz i (chainBottom K n X)))
  have hs' (i P) : E (X i * P) = ∑ j, GaussianSquareCalculus.threeCopies (projectionMatrix m) i j * E (pderiv j P) := by
    rw [hs i P]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * E (pderiv j P)) (hcov i j)
  have hrev (π : Equiv.Perm (Fin k)) :
      Matrix.trace (List.ofFn fun c : Fin k => weightDiagonal (h (π (-c))) * projectionMatrix m).prod =
      Matrix.trace (List.ofFn fun c : Fin k => weightDiagonal (h (π c)) * projectionMatrix m).prod := by
    change Matrix.trace (List.ofFn fun c : Fin k =>
      weightDiagonal (h (((Equiv.neg (Fin k)).trans π) c)) * projectionMatrix m).prod = _
    rw [trace_weight_projection_prod h ((Equiv.neg (Fin k)).trans π), trace_weight_projection_prod h π]
    refine Finset.sum_congr rfl fun p _ => ?_; congr 1
    refine Fintype.prod_equiv ((Equiv.neg (Fin k)).trans (Equiv.subRight 1)) _ _ fun c => ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, sub_add_cancel,
      neg_add, ← sub_eq_add_neg, torusCurvatureProjection_eq_inner]
    exact real_inner_comm _ _
  simp only [baseObservable_eq_quadratic]
  rw [gaussianQuadraticCumulant hk (projectionMatrix m) (fun i => weightDiagonal (h i))
    (fun _ => Matrix.isSymm_diagonal _) (ν := μ) (fun X i => curl (chainBottom K n X i.2) i.1.1) E he' hs' hrev]
  congr 1; exact Finset.sum_congr rfl fun π _ => trace_weight_projection_prod h π
end YangMills.Construction.MomentLaw
end
