import YangMills.Polymers.Bounds.KernelsAtTheFramesBetween
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem smul_mem_openPolyball {ρ t : ℝ} {ξ : BondField ι} (hξ : ξ ∈ openPolyball ι ρ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • ξ ∈ openPolyball ι ρ := fun b => by
  exact (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (ξ b)).trans_lt (hξ b)
namespace BondPartialDiff
theorem add_smul_bondVariation_mem {r₁ r₂ δ : ℝ} (hr : r₁ + δ ≤ r₂) {ξ : BondField ι}
    (hξ : ξ ∈ openPolyball ι r₁) (k : ι) {e : BondVector} (he : ‖e‖ = 1) {u : ℝ} (hu : u ∈ Set.Icc 0 δ) :
    ξ + u • bondVariation k e ∈ openPolyball ι r₂ := fun b => by
  refine lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add_of_lt_of_le (hξ b) ?_).trans_le hr)
  refine (norm_le_pi_norm (u • bondVariation k e) b).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, show ‖bondVariation k e‖ = ‖e‖ from Pi.norm_single _, he, mul_one]
  exact hu.2
theorem hasDerivAt_line_and_fderiv {r : ℝ} {G : BondField ι → ℝ}
    (hG : ContDiffOn ℝ 2 G (openPolyball ι r)) {ξ a : BondField ι} {u : ℝ} (hm : ξ + u • a ∈ openPolyball ι r) :
    HasDerivAt (fun s : ℝ => G (ξ + s • a)) (fderiv ℝ G (ξ + u • a) a) u ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ G (ξ + s • a) a) (secondDerivAlong G (ξ + u • a) a a) u := by
  have h := hG.contDiffAt ((isOpen_openPolyball r).mem_nhds hm)
  have hD := LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two h
  exact ⟨LineCalculus.hasDerivAt_comp_affineLine (h.differentiableAt (by norm_num)),
    LineCalculus.hasDerivAt_comp_affineLine (hD.differentiableAt.clm_apply (differentiableAt_const a))⟩
end BondPartialDiff
theorem bondPartialDiffBound_holds :
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ₁ ρ₂ h M₀ M₂ : ℝ) (F₁ F₂ : BondField ι → ℝ),
    0 < h → 0 < ρ₁ → ρ₁ + h ≤ ρ₂ → ContDiffOn ℝ 2 F₁ (openPolyball ι ρ₂) → ContDiffOn ℝ 2 F₂ (openPolyball ι ρ₂) →
    (∀ x ∈ openPolyball ι ρ₂, |F₁ x - F₂ x| ≤ M₀) → (∀ x ∈ openPolyball ι ρ₂, ∀ (b : ι) (e : BondVector), ‖e‖ = 1 →
      |secondDerivAlong F₁ x (bondVariation b e) (bondVariation b e)| ≤ M₂) →
    (∀ x ∈ openPolyball ι ρ₂, ∀ (b : ι) (e : BondVector), ‖e‖ = 1 →
      |secondDerivAlong F₂ x (bondVariation b e) (bondVariation b e)| ≤ M₂) →
    ∀ x ∈ openPolyball ι ρ₁, ∀ (b : ι) (e : BondVector), ‖e‖ = 1 →
      |bondPartialDeriv F₁ b x e - bondPartialDeriv F₂ b x e| ≤ 2 * M₀ / h + 2 * M₂ * h := by
  intro ι _ _ r₁ r₂ δ M₀ M₂ G₁ G₂ hδ hr₁ hr h₁ h₂ hM h2₁ h2₂ ξ hξ k e he
  have hmem := fun u (hu : u ∈ Set.Icc 0 δ) => BondPartialDiff.add_smul_bondVariation_mem hr hξ k he hu
  let z (s : ℝ) := ξ + s • bondVariation k e; let f (s : ℝ) := G₁ (z s) - G₂ (z s)
  let d (s : ℝ) := fderiv ℝ G₁ (z s) (bondVariation k e) - fderiv ℝ G₂ (z s) (bondVariation k e)
  let a (s : ℝ) := secondDerivAlong G₁ (z s) (bondVariation k e) (bondVariation k e) -
    secondDerivAlong G₂ (z s) (bondVariation k e) (bondVariation k e)
  have D (s) (hs : s ∈ Set.Icc 0 δ) : HasDerivAt f (d s) s ∧ HasDerivAt d (a s) s := by
    obtain ⟨h, h'⟩ := BondPartialDiff.hasDerivAt_line_and_fderiv h₁ (hmem s hs)
    obtain ⟨g, g'⟩ := BondPartialDiff.hasDerivAt_line_and_fderiv h₂ (hmem s hs); exact ⟨h.sub g, h'.sub g'⟩
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f d hδ
    (fun s hs => (D s hs).1.continuousAt.continuousWithinAt) (fun s hs => (D s (Set.Ioo_subset_Icc_self hs)).1)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hd : |d t| ≤ 2 * M₀ / δ := by
    rw [heq, sub_zero, abs_div, abs_of_pos hδ]; refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hδ.le
    rw [two_mul]; exact add_le_add (hM _ (hmem δ ⟨hδ.le, le_rfl⟩)) (hM _ (hmem 0 h0))
  have ha (s) (hs : s ∈ Set.Icc 0 δ) : ‖a s‖ ≤ 2 * M₂ := by
    rw [Real.norm_eq_abs, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h2₁ _ (hmem s hs) k e he) (h2₂ _ (hmem s hs) k e he))
  have hw := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (D s hs).2.hasDerivWithinAt) ha (Set.Ioo_subset_Icc_self ht) h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos ht.1] at hw
  have hM₂ : 0 ≤ 2 * M₂ := (norm_nonneg _).trans (ha 0 h0)
  suffices |d 0| ≤ 2 * M₀ / δ + 2 * M₂ * δ by simpa [d, z, bondPartialDeriv] using this
  linarith [abs_sub_abs_le_abs_sub (d 0) (d t), mul_le_mul_of_nonneg_left ht.2.le hM₂]

open MeasureTheory
section
open IteratedDerivative.ParametricIntegral
namespace RadialSlope
variable {ρ : ℝ} {D : BondField ι → ℝ}
noncomputable def bondProjection (k : ι) : BondField ι →L[ℝ] BondField ι := (ContinuousLinearMap.single ℝ
    (fun _ : ι => BondVector) k).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) k)
theorem hasFDerivAt_fderiv (hD : ContDiffOn ℝ 2 D (openPolyball ι ρ)) {η : BondField ι}
    (hη : η ∈ openPolyball ι ρ) : HasFDerivAt (fderiv ℝ D) (fderiv ℝ (fderiv ℝ D) η) η :=
  LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two (hD.contDiffAt ((isOpen_openPolyball (ι := ι) ρ).mem_nhds hη))
variable {r : ℝ} {f : BondField ι → ℝ}
private noncomputable def integrand (f : BondField ι → ℝ) (k : ι) (p : ℝ × BondField ι) : ℝ :=
  bondPartialDeriv f k (p.1 • p.2) (p.2 k)

private theorem smooth_integrand (hf : ContDiffOn ℝ 2 f (openPolyball ι r))
    {x : BondField ι} (hx : x ∈ openPolyball ι r) (k : ι) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (integrand f k) (t, x) := by
  have h := hf.contDiffAt ((isOpen_openPolyball r).mem_nhds (smul_mem_openPolyball hx ht))
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × BondField ι => fderiv ℝ f (p.1 • p.2)) (t, x) :=
    (h.fderiv_right (m := 1) (by norm_num)).comp (t, x) (f := fun p => p.1 • p.2) (by fun_prop)
  exact h1.clm_apply ((bondProjection k).contDiff.contDiffAt.comp (t, x) contDiffAt_snd)

private theorem integrand_deriv (hf : ContDiffOn ℝ 2 f (openPolyball ι r)) {x : BondField ι} {t : ℝ}
    (hx : t • x ∈ openPolyball ι r) (k l : ι) (e : BondVector) :
    fderiv ℝ (fun y => integrand f k (t, y)) x (bondVariation l e) =
      (if l = k then bondPartialDeriv f k (t • x) e else 0) +
        t * secondDerivAlong f (t • x) (bondVariation k (x k)) (bondVariation l e) := by
  have h1 : HasFDerivAt (fun y : BondField ι => t • y) (t • ContinuousLinearMap.id ℝ _) x :=
    (ContinuousLinearMap.id ℝ (BondField ι)).hasFDerivAt.const_smul t
  have hD := hasFDerivAt_fderiv hf hx
  have hd := (hD.comp x h1).clm_apply (bondProjection k).hasFDerivAt
  have he : bondProjection k (bondVariation l e) = if l = k then bondVariation k e else 0 := by
    change bondVariation k (bondVariation l e k) = _
    by_cases h : l = k <;> simp [bondVariation, h]
  rw [show fderiv ℝ (fun y => integrand f k (t, y)) x = _ from hd.fderiv,
    secondDerivAlong_of_differentiableAt _ _ _ _ hD.differentiableAt]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, he]
  by_cases h : l = k <;> simp [ContinuousLinearMap.flip_apply, h, bondPartialDeriv,
    show bondProjection k x = bondVariation k (x k) from rfl]

private theorem unit_integral_le {g : ℝ → ℝ} {M : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M) : |∫ t in (0 : ℝ)..1, g t| ≤ M := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := g)
    (C := M) (fun t ht => by rw [Set.uIoc_of_le zero_le_one] at ht; exact hb t ⟨ht.1.le, ht.2⟩)

end RadialSlope
open RadialSlope in
theorem exponentDifferenceBound_holds :
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Finset ι) (ρ x B₀ A : ℝ) (g g' H : BondField ι → ℝ),
    0 < ρ → 0 ≤ x → 0 ≤ B₀ → 0 ≤ A → ContDiffOn ℝ 2 g (openPolyball ι ρ) → ContDiffOn ℝ 2 g' (openPolyball ι ρ) →
    (∀ k ∈ B, ∀ e, |bondPartialDeriv g' k 0 e - bondPartialDeriv g k 0 e| ≤ B₀ * ‖e‖) →
    (∀ ξ ∈ openPolyball ι ρ, ∀ k ∈ B, ∀ l e e',
      |secondDerivAlong g' ξ (bondVariation k e) (bondVariation l e') -
        secondDerivAlong g ξ (bondVariation k e) (bondVariation l e')| ≤ A * ‖e‖ * ‖e'‖) →
    (∀ ξ ∈ openPolyball ι ρ, H ξ = x * radialSlopeIntegral B g' ξ - x * radialSlopeIntegral B g ξ) →
    ContDiffOn ℝ 1 H (openPolyball ι ρ) ∧ ∀ ξ ∈ openPolyball ι ρ,
      |H ξ| ≤ x * ((∑ k, ‖ξ k‖) * (B₀ + A * ∑ l, ‖ξ l‖)) ∧
      ∀ l, bondGradNorm H l ξ ≤ x * ((B₀ + A * ∑ k, ‖ξ k‖) + A * ∑ k, ‖ξ k‖) := by
  intro ι _ _ B ρ a B₀ A f f' H hρ ha hB hA hf hf' h0 h2 heq
  let P (k : ι) (p : ℝ × BondField ι) := integrand f' k p - integrand f k p
  let R (k : ι) (y : BondField ι) := ∫ t in (0 : ℝ)..1, P k (t, y)
  let D (y : BondField ι) := ∑ k ∈ B, R k y; have ho := isOpen_openPolyball (ι := ι) ρ
  have hD (x) (hx : x ∈ openPolyball ι ρ) : H x = a * D x := by
    have hi {g : BondField ι → ℝ} (hg : ContDiffOn ℝ 2 g (openPolyball ι ρ)) (k : ι) :
        IntervalIntegrable (fun t : ℝ => bondPartialDeriv g k (t • x) (x k)) volume 0 1 :=
      ClusterExpansionOfAStep.intervalIntegrable_fderiv_smul_segment ho
        (hg.of_le (by norm_num)) (fun t ht => smul_mem_openPolyball hx ht) (bondVariation k (x k))
    rw [heq x hx, ← mul_sub]; unfold D R P integrand radialSlopeIntegral
    rw [← Finset.sum_sub_distrib]; refine congrArg (a * ·) (Finset.sum_congr rfl fun k _ => ?_)
    exact (intervalIntegral.integral_sub (hi hf' k) (hi hf k)).symm
  -- Integrate the difference and its derivative together.
  have jets (k : ι) {x} (hx : x ∈ openPolyball ι ρ) : ContDiffAt ℝ 1 (R k) x ∧
      ∀ u, fderiv ℝ (R k) x u = ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => P k (t, y)) x u := by
    obtain ⟨hs, hd⟩ := interval_jets 1 (M := fun _ => 1) continuous_const (P k) x
      (fun t ht => (smooth_integrand hf' hx k t ht).sub (smooth_integrand hf hx k t ht))
    simp only [one_smul] at hs hd
    exact ⟨hs, fun u => by simpa only [iteratedFDeriv_one_apply] using hd 1 le_rfl (fun _ => u)⟩
  have hs : ContDiffOn ℝ 1 D (openPolyball ι ρ) := by
    exact ContDiffOn.sum fun k _ x hx => (jets k hx).1.contDiffWithinAt
  refine ⟨(contDiffOn_const.mul hs).congr hD, fun x hx => ?_⟩
  have hd := (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hev : H =ᶠ[nhds x] fun y => a * D y := by
    filter_upwards [ho.mem_nhds hx] with y hy using hD y hy
  have first (k) (hk : k ∈ B) (e : BondVector) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |bondPartialDeriv f' k (t • x) e - bondPartialDeriv f k (t • x) e| ≤ (B₀ + A * ∑ l, ‖x l‖) * ‖e‖ := by
    let G (y : BondField ι) := bondPartialDeriv f' k y e - bondPartialDeriv f k y e
    have hm (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 + s • (t • x - 0) ∈ openPolyball ι ρ := by
      simpa only [sub_zero, zero_add] using smul_mem_openPolyball (smul_mem_openPolyball hx ht) hs
    have d {g : BondField ι → ℝ} (hg : ContDiffOn ℝ 2 g (openPolyball ι ρ)) {y} (hy : y ∈ openPolyball ι ρ) :
        DifferentiableAt ℝ (fun z => bondPartialDeriv g k z e) y :=
      (hasFDerivAt_fderiv hg hy).differentiableAt.clm_apply (differentiableAt_const _)
    have hv := IteratedDerivative.norm_sub_le_sum_of_single_fderiv G 0 (t • x) (fun _ => A * ‖e‖)
      (fun s hs => (d hf' (hm s hs)).sub (d hf (hm s hs))) (fun s hs l u => by
        unfold G; rw [Real.norm_eq_abs, fderiv_fun_sub (d hf' (hm s hs)) (d hf (hm s hs))]
        exact h2 _ (hm s hs) k hk l e u)
    simp only [Real.norm_eq_abs, Pi.zero_apply, sub_zero] at hv
    have hb : ∑ l, A * ‖e‖ * ‖(t • x) l‖ ≤ A * ‖e‖ * ∑ l, ‖x l‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (x l)) (by positivity)
    change |G (t • x)| ≤ _
    linarith only [hv.trans hb, show |G 0| ≤ B₀ * ‖e‖ from h0 k hk e, abs_sub_abs_le_abs_sub (G (t • x)) (G 0)]
  have hsum : ∑ k ∈ B, ‖x k‖ ≤ ∑ k, ‖x k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
  have hbase : 0 ≤ B₀ + A * ∑ k, ‖x k‖ := by positivity
  refine ⟨?_, fun l => ?_⟩
  · rw [hev.self_of_nhds, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right hsum hbase)) ha
    unfold D R; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_); rw [mul_comm]
    exact unit_integral_le (first k hk (x k))
  · unfold bondGradNorm
    rw [hev.fderiv_eq, fderiv_const_mul hd, ContinuousLinearMap.smul_comp,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_) ha
    have hv (k) (hk : k ∈ B) : |fderiv ℝ (R k) x (bondVariation l e)| ≤
        (if l = k then (B₀ + A * ∑ l', ‖x l'‖) * ‖e‖ else 0) + A * ‖x k‖ * ‖e‖ := by
      rw [(jets k hx).2]; refine unit_integral_le fun t ht => ?_
      have hm := smul_mem_openPolyball hx ht
      have d {g : BondField ι → ℝ} (hg : ContDiffOn ℝ 2 g (openPolyball ι ρ)) :
          DifferentiableAt ℝ (fun y => integrand g k (t, y)) x :=
        ((smooth_integrand hg hx k t ht).differentiableAt (by simp)).comp x
          (hasFDerivAt_prodMk_right t x).differentiableAt
      unfold P
      rw [fderiv_fun_sub (d hf') (d hf), _root_.sub_apply, integrand_deriv hf' hm,
        integrand_deriv hf hm, add_sub_add_comm, ← mul_sub]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · exact first k hk e t ht
        · simp
      · rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h2 _ hm k hk l (x k) e)
    show ‖fderiv ℝ D x (bondVariation l e)‖ ≤ _; unfold D
    rw [fderiv_fun_sum (fun k _ => (jets k hx).1.differentiableAt (by simp)), _root_.sum_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_mul, ← Finset.mul_sum, add_mul (B₀ + A * ∑ k, ‖x k‖)]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hA) (norm_nonneg _))
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hbase (norm_nonneg _)
end

set_option linter.unusedSectionVars false
open FrozenPotentialFactorization in
theorem frozenPotentialExpectationFactorizes_of_cutoff (hlaw : ConvexObservables.normalizedBallLawIsProbabilityStatement) :
    FrozenPotentialExpectationFactorizes := by
  intro ι κ _ _ _ _ Λ e ρ μ p Ψ H hρ hp hΨ hμ
  let Q := fun ζ : BondField {b // b ∉ Λ} => ∑ c, μ / 2 * ‖ζ c‖ ^ 2
  have hQ : Continuous Q := continuous_finsetSum _ fun c _ =>
    ((continuous_apply (A := fun _ : {b // b ∉ Λ} => BondVector) c).norm.pow 2).const_mul (μ / 2)
  obtain ⟨_, _, _, _, _, _, _, hC, _⟩ := hlaw _ ρ p Q hρ hp hQ
  simpa only [← restrictToBonds_eq_pushforward Λ e] using expectation_frozenPotential Λ e μ (cutoffFactor ρ p) Ψ
      (fun ξ => H (pushforwardField (fun k => (e k).1) ξ)) hC.ne'
open LocalCalculus in
theorem admissibleMomentBoundsHold_of_cutoff (hgauss : GaussianMomentBound)
    (hlaw : ConvexObservables.normalizedBallLawIsProbabilityStatement) : AdmissibleMomentBoundsHold := by
  rintro ι P _ _ _ ρ m r S p pos D Ψ hρ hm0 hr hp hD ⟨K, hK, hsl⟩ hS
  obtain ⟨_, _, _, _, _, _, _, hMass, _⟩ := hlaw ι ρ p Ψ hρ hp hK.smooth.continuous
  have hd := (open Classical in hD.comp pos)
  have weights (u : ℝ) (hu : r / 4 ≤ u) (z) : ∑ b, Real.exp (-(u * D (pos b) z)) ≤ S := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hS z)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu (pseudoMetric_nonneg hD _ _)))
  have hrw := cutoffFactor_isRadialCutoff ρ p hρ hp
  have moment (b) : ballExpectation (cutoffFactor ρ p) Ψ (fun η => ‖η b‖ ^ 2) ≤ 8 * S / m := by
    have hW (b₀) : ∑ b, Real.exp (-(2 * r * (fun b b' => D (pos b) (pos b')) b b₀)) ≤ S :=
      weights _ (by linarith) (pos b₀)
    have h := hgauss ι ρ m r S (fun b b' => D (pos b) (pos b')) Ψ K _ hρ hm0 hr.le hrw hd hK hW hsl 1 b
    simpa [Finset.prod_range_succ, ballExpectation, ballDensity, radialWeightProd, max_eq_left (norm_nonneg _)] using h
  intro z; have hS0 : 0 ≤ S := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hS z)
  refine (expectation_weightedSq_le hρ hMass moment
    (fun b => Real.exp (-(2 ^ 5 * r * D (pos b) z))) (fun _ => (Real.exp_pos _).le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (weights _ (by linarith) z) (by positivity)).trans_eq ?_; ring
end YangMills.Construction.ColdStepAtMirrorFrames
