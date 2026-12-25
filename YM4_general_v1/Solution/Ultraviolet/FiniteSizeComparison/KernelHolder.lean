import Solution.Ultraviolet.FiniteSizeComparison.CutSubsequences
section
/-!
# Finite quadrature of continuous kernels

Finite-range approximations of the identity supply genuine positive
quadrature weights.  Product integrals of continuous functions converge
along these quadratures by dominated convergence on the compact space.
No Lean or Lake command was run when this source was written.
-/
set_option autoImplicit false  set_option maxHeartbeats 800000  open MeasureTheory Filter  open scoped Topology  noncomputable section
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace YangMills.IndependenceOfTheSide.NearbyLattices.KernelQuadrature  variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
/-- One finite-range approximation of the identity. -/ def approximation (x₀ : X) (n : ℕ) : X →ₛ X := SimpleFunc.approxOn id measurable_id Set.univ x₀ (Set.mem_univ _) n
theorem approximation_tendsto (x₀ x : X) : Tendsto (fun n => approximation x₀ n x) atTop (𝓝 x) := SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ x₀) (by simp)
/-- The finite set of nodes actually attained by a simple approximation. -/ abbrev Nodes (s : X →ₛ X) := {x : X // x ∈ s.range}
def nodeMap (s : X →ₛ X) (x : X) : Nodes s := ⟨s x, s.mem_range_self x⟩
theorem measurable_nodeMap (s : X →ₛ X) : Measurable (nodeMap s) := s.measurable.subtype_mk
instance nodes_nonempty (s : X →ₛ X) [Nonempty X] : Nonempty (Nodes s) := ⟨nodeMap s (Classical.choice inferInstance)⟩
/-- The probability of a quadrature node is the measure of its inverse image. -/ def nodeLaw (μ : Measure X) (s : X →ₛ X) : Measure (Nodes s) := μ.map (nodeMap s)
instance nodeLaw_probability (μ : Measure X) [IsProbabilityMeasure μ] (s : X →ₛ X) : IsProbabilityMeasure (nodeLaw μ s) := (Measure.isProbabilityMeasure_map_iff (measurable_nodeMap s).aemeasurable).mpr inferInstance
def nodeWeight (μ : Measure X) (s : X →ₛ X) (x : Nodes s) : ℝ := (nodeLaw μ s).real {x}
theorem nodeWeight_nonneg (μ : Measure X) (s : X →ₛ X) (x : Nodes s) : 0 ≤ nodeWeight μ s x := ENNReal.toReal_nonneg
private theorem integrable_on_finite {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] (F : Y → ℂ) : Integrable F ν := by
  classical
  apply Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable (∑ y, ‖F y‖); exact Eventually.of_forall fun y => Finset.single_le_sum (fun z _ => norm_nonneg (F z)) (Finset.mem_univ y)
/-- Exact finite quadrature identity at one approximation.  The joint node weights are products because the input measure is the product measure. -/ theorem integral_approximation_eq_sum (μ : Measure X) [IsProbabilityMeasure μ] (s : X →ₛ X) (j : ℕ) (F : (Fin j → X) → ℂ) : (∫ x : Fin j → X, F (fun d => s (x d)) ∂(Measure.pi fun _ => μ)) = ∑ a : Fin j → Nodes s, ((∏ d, nodeWeight μ s (a d) : ℝ) : ℂ) * F (fun d => (a d).val) := by
  classical
  let g : (Fin j → X) → (Fin j → Nodes s) := fun x d => nodeMap s (x d); let H : (Fin j → Nodes s) → ℂ := fun a => F (fun d => (a d).val); have hg : Measurable g := Measurable.of_eval fun d => (measurable_nodeMap s).comp (measurable_pi_apply d); have hi := integral_map (μ := Measure.pi fun _ : Fin j => μ) hg.aemeasurable ((measurable_of_countable H).aestronglyMeasurable); rw [(show (Measure.pi fun _ : Fin j => μ).map g = Measure.pi (fun _ : Fin j => nodeLaw μ s) from Measure.pi_map_pi (fun _ => (measurable_nodeMap s).aemeasurable))] at hi; change (∫ x, H (g x) ∂(Measure.pi fun _ : Fin j => μ)) = _; rw [← hi, integral_fintype (integrable_on_finite _ H)]; apply Finset.sum_congr rfl; intro a _; simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Complex.real_smul, H, nodeWeight]
/-- Simultaneous quadrature of an arbitrary continuous function of finitely many independent field configurations. -/ theorem tendsto_product_integral_approximation (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (j : ℕ) (F : (Fin j → X) → ℂ) (hF : Continuous F) : Tendsto (fun n => ∫ x : Fin j → X, F (fun d => approximation x₀ n (x d)) ∂(Measure.pi fun _ => μ)) atTop (𝓝 (∫ x : Fin j → X, F x ∂(Measure.pi fun _ => μ))) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn; apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · { intro n; exact (hF.measurable.comp (Measurable.of_eval fun d => (approximation x₀ n).measurable.comp (measurable_pi_apply d))).aestronglyMeasurable }; · { exact integrable_const C }; · { intro n; exact Eventually.of_forall fun x => hC _ (Set.mem_univ _) }; · { exact Eventually.of_forall fun x => hF.continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun d => approximation_tendsto x₀ (x d)) }
theorem tendsto_quadrature_sum (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (j : ℕ) (F : (Fin j → X) → ℂ) (hF : Continuous F) : Tendsto (fun n => ∑ a : Fin j → Nodes (approximation x₀ n), ((∏ d, nodeWeight μ (approximation x₀ n) (a d) : ℝ) : ℂ) * F (fun d => (a d).val)) atTop (𝓝 (∫ x : Fin j → X, F x ∂(Measure.pi fun _ => μ))) := by simpa only [integral_approximation_eq_sum] using tendsto_product_integral_approximation μ x₀ j F hF
/-- A cyclic kernel integral, defined directly on the product probability space. -/ def cyclicIntegral (μ : Measure X) {j : ℕ} (K : Fin j → X → X → ℂ) : ℂ := ∫ x : Fin j → X, ∏ d, K d (x d) (x (finRotate j d)) ∂(Measure.pi fun _ => μ)
theorem continuous_cyclicIntegrand {j : ℕ} {K : Fin j → X → X → ℂ} (hK : ∀ d, Continuous (Function.uncurry (K d))) : Continuous (fun x : Fin j → X => ∏ d, K d (x d) (x (finRotate j d))) := by apply continuous_finsetProd; intro d _; exact (hK d).comp (show Continuous (fun x : Fin j → X => (x d, x (finRotate j d))) from (continuous_apply d).prodMk (continuous_apply (finRotate j d)))
/-- Every continuous cyclic kernel integral is a limit of finite weighted cyclic sums, using the same one-coordinate quadrature for every factor. -/ theorem tendsto_cyclic_quadrature (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) {j : ℕ} (K : Fin j → X → X → ℂ) (hK : ∀ d, Continuous (Function.uncurry (K d))) : Tendsto (fun n => ∑ a : Fin j → Nodes (approximation x₀ n), ((∏ d, nodeWeight μ (approximation x₀ n) (a d) : ℝ) : ℂ) * ∏ d, K d (a d).val (a (finRotate j d)).val) atTop (𝓝 (cyclicIntegral μ K)) := by have hc : Continuous (fun x : Fin j → X => ∏ d : Fin j, K d (x d) (x (finRotate j d))) := continuous_cyclicIntegrand hK; simpa only [cyclicIntegral] using tendsto_quadrature_sum μ x₀ j (fun x : Fin j → X => ∏ d : Fin j, K d (x d) (x (finRotate j d))) hc
end YangMills.IndependenceOfTheSide.NearbyLattices.KernelQuadrature  end  end  section
/-!
# Even cyclic Holder for continuous integral kernels

Positive quadrature weights are split into square roots on the two ends
of each matrix entry.  A cyclic product contains each node weight exactly
once.  The existing finite-matrix inequality therefore passes to the
continuous product integral.  This source has not been compiled.
-/
set_option autoImplicit false  open MeasureTheory Filter ComplexConjugate  open scoped Topology  noncomputable section
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace YangMills.IndependenceOfTheSide.NearbyLattices.KernelQuadrature  open YangMills.Construction.SquareSummable  variable {X : Type} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
def weightedKernel (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) : Matrix (Nodes s) (Nodes s) ℂ := fun a b => (Real.sqrt (nodeWeight μ s a) : ℂ) * K a.val b.val * (Real.sqrt (nodeWeight μ s b) : ℂ)
def kernelAdjoint (K : X → X → ℂ) : X → X → ℂ := fun x y => conj (K y x)
def alternatingFamily (K : X → X → ℂ) (j : ℕ) : Fin j → X → X → ℂ := fun d => if Even (d : ℕ) then K else kernelAdjoint K
def alternatingIntegral (μ : Measure X) (K : X → X → ℂ) (j : ℕ) : ℂ := cyclicIntegral μ (alternatingFamily K j)
def integralEvenNorm (μ : Measure X) (K : X → X → ℂ) (j : ℕ) : ℝ := ‖alternatingIntegral μ K j‖ ^ (1 / (j : ℝ))
theorem weightedKernel_adjoint (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) : adjointKernel (weightedKernel μ s K) = weightedKernel μ s (kernelAdjoint K) := by exact funext fun a => funext fun b => by simp only [adjointKernel, weightedKernel, kernelAdjoint, map_mul, Complex.conj_ofReal]; ring
theorem weightedKernel_alternating (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) (j : ℕ) : alternatingKernels (weightedKernel μ s K) j = fun d => weightedKernel μ s (alternatingFamily K j d) := by
  funext d; change (if Even (d : ℕ) then weightedKernel μ s K else adjointKernel (weightedKernel μ s K)) = weightedKernel μ s (if Even (d : ℕ) then K else kernelAdjoint K)
  open Classical in exact if hd : Even (d : ℕ) then (by erw [if_pos hd, if_pos hd]) else (by erw [if_neg hd, if_neg hd, weightedKernel_adjoint])
/-- Splitting the node weights by square roots reproduces the exact weighted cyclic sum, including zero-weight nodes. -/ theorem cyclicTrace_weightedKernel (μ : Measure X) (s : X →ₛ X) {j : ℕ} (K : Fin j → X → X → ℂ) : cyclicTrace (fun d => weightedKernel μ s (K d)) = ∑ a : Fin j → Nodes s, ((∏ d, nodeWeight μ s (a d) : ℝ) : ℂ) * ∏ d, K d (a d).val (a (finRotate j d)).val := by
  classical
  change (∑' a : Fin j → Nodes s, ∏ d : Fin j, weightedKernel μ s (K d) (a d) (a (finRotate j d))) = _; rw [tsum_fintype]; apply Finset.sum_congr rfl; intro a _; let r : Fin j → ℂ := fun d => (Real.sqrt (nodeWeight μ s (a d)) : ℂ); have hs (d : Fin j) : r d * r d = (nodeWeight μ s (a d) : ℂ) := (by dsimp only [r]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nodeWeight_nonneg μ s (a d))]); have hsq : (∏ d, r d) * (∏ d, r d) = ((∏ d, nodeWeight μ s (a d) : ℝ) : ℂ) := (by rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun d _ => hs d); change (∏ d, r d * K d (a d).val (a (finRotate j d)).val * r (finRotate j d)) = _; simp only [Finset.prod_mul_distrib]; rw [(show (∏ d, r (finRotate j d)) = ∏ d, r d from Equiv.prod_comp (finRotate j) r)]
  rw [mul_right_comm,hsq]
theorem tendsto_weighted_cyclicTrace (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) {j : ℕ} (K : Fin j → X → X → ℂ) (hK : ∀ d, Continuous (Function.uncurry (K d))) : Tendsto (fun n => cyclicTrace (fun d => weightedKernel μ (approximation x₀ n) (K d))) atTop (𝓝 (cyclicIntegral μ K)) := by simpa only [cyclicTrace_weightedKernel] using tendsto_cyclic_quadrature μ x₀ K hK
theorem continuous_alternatingFamily {K : X → X → ℂ} (hK : Continuous (Function.uncurry K)) (j : ℕ) (d : Fin j) : Continuous (Function.uncurry (alternatingFamily K j d)) := by open Classical in exact if hd : Even (d : ℕ) then (by simpa only [alternatingFamily, if_pos hd] using hK) else (by simp only [alternatingFamily, if_neg hd]; exact show Continuous (fun p : X × X => conj (K p.2 p.1)) from Complex.continuous_conj.comp (hK.comp continuous_swap))
theorem tendsto_weighted_alternatingTrace (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (j : ℕ) : Tendsto (fun n => alternatingCyclicTrace (weightedKernel μ (approximation x₀ n) K) j) atTop (𝓝 (alternatingIntegral μ K j)) := by
  simpa only [alternatingCyclicTrace, weightedKernel_alternating, alternatingIntegral] using tendsto_weighted_cyclicTrace μ x₀ (alternatingFamily K j) (continuous_alternatingFamily hK j)
theorem tendsto_weighted_evenNorm (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (j : ℕ) : Tendsto (fun n => schattenEvenNorm (weightedKernel μ (approximation x₀ n) K) j) atTop (𝓝 (integralEvenNorm μ K j)) := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (j : ℝ))).continuousAt.tendsto.comp (tendsto_weighted_alternatingTrace μ x₀ K hK j).norm
/-- Even cyclic Holder for the actual continuous-kernel integrals on a compact probability space, obtained from the proved finite-matrix theorem. -/ theorem norm_cyclicIntegral_le_prod_evenNorm (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) {j : ℕ} (hj : 2 ≤ j) (heven : Even j) (K : Fin j → X → X → ℂ) (hK : ∀ d, Continuous (Function.uncurry (K d))) : ‖cyclicIntegral μ K‖ ≤ ∏ d, integralEvenNorm μ (K d) j := by have hleft := (tendsto_weighted_cyclicTrace μ x₀ K hK).norm; apply le_of_tendsto_of_tendsto' hleft (tendsto_finsetProd Finset.univ (fun d _ => tendsto_weighted_evenNorm μ x₀ (K d) (hK d) j)); intro n; exact quadrature_holder hj heven (fun d => weightedKernel μ (approximation x₀ n) (K d))
