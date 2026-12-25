import Solution.Continuum.ReflectionPositivity.BoundaryWords  import Solution.Renormalization.Kernels.FirstStep
/-! A genuine transition kernel with independent sampled links. The loss of score makes sense on every input, including means with several nearest points. -/  noncomputable section  namespace YangMills.GaugeGroups  open ProbabilityTheory MeasureTheory  open scoped RealInnerProductSpace ENNReal
private theorem measurable_product {ι Ω α : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace α] (f : Ω → ι → Measure α) [∀ x i, IsProbabilityMeasure (f x i)] (hf : ∀ i, Measurable fun x => f x i) : Measurable fun x => Measure.pi (f x) := by rw [Measure.measurable_measure]; exact MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi (by simp) (by rintro t ⟨s,hs,rfl⟩; simp only [Measure.pi_pi]; exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hs i (Set.mem_univ _))).comp (hf i))) (by intro t ht h; simp_rw [measure_compl ht (measure_ne_top _ _),measure_univ]; exact measurable_const.sub h) (by intro s hd hm h; simp_rw [measure_iUnion hd hm]; exact Measurable.tsum h)
namespace SimpleModel  open Wilson Construction TorusContours TorusFields  variable (S : SimpleModel) {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]
theorem plain_continuous (c : TorusBond n) : Continuous fun U : Wilson.Field S.model (n*L) => S.plainMean L U c := by unfold plainMean; exact continuous_finsetSum _ fun e _ => ((GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D).comp (S.path_continuous (contourWord L c.1 c.2 e))).const_smul (contourWeight L)
private theorem coarse_measurable (s : ℝ) (c : TorusBond n) : Measurable fun U : Wilson.Field S.model (n*L) => S.coarseLink s (S.plainMean L U c) := by let : SecondCountableTopology S.model.Carrier := S.secondCountable; let : SecondCountableTopology S.D.G := S.secondCountable; let Ω := Wilson.Field S.model (n*L); let F (z : Ω × S.D.G) := Real.exp (s * ⟪S.plainMean L z.1 c,S.D.toSpace z.2⟫); let Z (U : Ω) := ∫ g, F (U,g) ∂S.D.haar; have hF : Measurable F := (continuous_const.mul (((S.plain_continuous (L := L) c).comp continuous_fst).inner ((GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D).comp continuous_snd))).rexp.measurable; have hZ : Measurable Z := (hF.stronglyMeasurable.integral_prod_right' (ν := S.D.haar)).measurable; exact measurable_withDensity (μ := S.D.haar) (f := fun U g => ENNReal.ofReal (F (U,g)/Z U)) (hF.div (hZ.comp measurable_fst)).ennreal_ofReal
def draw (L n : ℕ) [NeZero L] [NeZero n] (s : ℝ) : Kernel (Wilson.Field S.model (n*L)) (TorusBond n → S.D.G) where
  toFun U := Measure.pi (fun c => S.coarseLink s (S.plainMean L U c))
  measurable' := measurable_product _ (S.coarse_measurable s)
instance (s : ℝ) : IsMarkovKernel (S.draw L n s) := ⟨fun U => show IsProbabilityMeasure (Measure.pi (fun c => S.coarseLink s (S.plainMean L U c)))
    by infer_instance⟩
def sampled (L : ℕ) [NeZero L] (s : ℝ) (μ : Measure (Wilson.Field S.model (n*L))) : Measure (Wilson.Field S.model n) := (μ ⊗ₘ S.draw L n s).map (fun z => Function.curry z.2)
instance (s : ℝ) (μ : Measure (Wilson.Field S.model (n*L))) [IsProbabilityMeasure μ] : IsProbabilityMeasure (S.sampled L s μ) := by unfold sampled; infer_instance
omit [NeZero n] [NeZero L] in
theorem norm_plain (hL : Odd L) (U : Wilson.Field S.model (n*L)) (c : TorusBond n) : ‖S.plainMean L U c‖ ≤ 1 := by have hu := S.link_norm_one; unfold plainMean; refine (norm_sum_le _ _).trans ?_; simp only [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg (contourWeight_nonneg L), Finset.sum_const,nsmul_eq_mul]; rw [mul_comm,contourWeight_mul_card hL]
end SimpleModel  end YangMills.GaugeGroups  end  /-! A bad coarse plaquette requires a bad fine plaquette in a fixed translated set or an excessive deviation on one of its four edges. All the translations are injective on the coarse sites. -/  /-! Iteration of the rare-event estimate under the conditional contour laws. No claim of uniformity in the number of steps is needed here. -/  namespace YangMills.GaugeGroups  open Wilson MeasureTheory ProbabilityTheory  namespace SimpleModel  open Construction TorusFields  variable (S : SimpleModel) {n L : ℕ} [NeZero n] [NeZero L]
/-- k steps ending on the n-torus. The input torus has side n L^k and the strength used in transition j is s j. -/ noncomputable def sampledLaw (L : ℕ) [NeZero L] (β : ℝ) (s : ℕ → ℝ) : ℕ → (n : ℕ) → [NeZero n] → Measure (Wilson.Field S.model n)
  | 0, n, _ => law S.model n β
  | k+1, n, _ => S.sampled L (s k) (sampledLaw L β s k (n*L))
noncomputable instance (β : ℝ) (s : ℕ → ℝ) (k n : ℕ) [NeZero n] : IsProbabilityMeasure (S.sampledLaw L β s k n) := by
  induction k generalizing n with
  | zero => let : SecondCountableTopology S.model.Carrier := S.secondCountable; rw [sampledLaw]; exact law_isProbability _ S.trace_continuous _ _
  | succ k ih =>
    rw [sampledLaw]; have := ih (n*L)
    infer_instance
