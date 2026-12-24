import Solution.GaugeGroups.TreePinning
/-! The source correction in the expanded proof is the support gap centered at its one-link mean. Conditional on the fine field and the chosen bases, its covariance is diagonal in the output bonds. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.Blocking  open MeasureTheory ProbabilityTheory Construction TorusFields TorusLumps Wilson StepCosts  variable (S : SimpleModel)
def linkScore (s : ℝ) (M : S.D.TraceMatrix) (u : S.D.G) : ℝ := S.D.supportGap M (S.D.toSpace u) - ∫ v, S.D.supportGap M (S.D.toSpace v) ∂S.coarseLink s M
private theorem gap_continuous (M : S.D.TraceMatrix) : Continuous fun u => S.D.supportGap M (S.D.toSpace u) := continuous_const.sub (continuous_const.inner (GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D))
theorem linkScore_mean (s : ℝ) (M : S.D.TraceMatrix) : ∫ u, linkScore S s M u ∂S.coarseLink s M = 0 := by unfold linkScore; rw [integral_sub ((gap_continuous S M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const,probReal_univ,one_smul,sub_self]
variable {ι : Type} [Fintype ι] (s : ℝ) (M : ι → S.D.TraceMatrix)
def source (a : ι → ℝ) (V : ι → S.D.G) := ∑ i, a i * linkScore S s (M i) (V i)
def productLaw := Measure.pi fun i => S.coarseLink s (M i)
instance : IsProbabilityMeasure (productLaw S s M) := by unfold productLaw; infer_instance
omit [Fintype ι] in
private theorem linkScore_continuous (i : ι) : Continuous (fun V : ι → S.D.G => linkScore S s (M i) (V i)) := ((gap_continuous S _).sub continuous_const).comp (continuous_apply i)
theorem source_continuous (a : ι → ℝ) : Continuous (source S s M a) := continuous_finsetSum _ fun i _ => continuous_const.mul (linkScore_continuous S s M i)
private theorem score_zero (i : ι) : (∫ V, linkScore S s (M i) (V i) ∂productLaw S s M) = 0 := (integral_comp_eval (μ := fun j => S.coarseLink s (M j)) (f := linkScore S s (M i)) (i := i) ((gap_continuous S _).sub continuous_const).aestronglyMeasurable).trans (linkScore_mean S s _)
theorem source_zero (a : ι → ℝ) : (∫ V, source S s M a V ∂productLaw S s M) = 0 := by let : SecondCountableTopology S.D.G := S.secondCountable; unfold source; have h (i : ι) : Integrable (fun V => a i * linkScore S s (M i) (V i)) (productLaw S s M) := (continuous_const.mul (linkScore_continuous S s M i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _); rw [integral_finsetSum _ fun i _ => h i]; exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul,score_zero,mul_zero]
/-- Distinct insertions use disjoint sets of output bonds. Conditioning on the fine field and the bases leaves a product law on those bonds. -/ theorem corrected_product {κ : Type} (a : κ → ι → ℝ) (u : κ → ℝ) (hd : ∀ i j, i ≠ j → ∀ b, a i b * a j b = 0) (J : Finset κ) : (∫ V, ∏ i ∈ J, (u i + source S s M (a i) V) ∂productLaw S s M) = ∏ i ∈ J, u i := by
  classical
  let : SecondCountableTopology S.D.G := S.secondCountable; let X (i : κ) (V : ι → S.D.G) := u i + source S s M (a i) V; have hx (i : κ) : Continuous (X i) := continuous_const.add (source_continuous S s M (a i)); let fill (A : Set ι) (V : A → S.D.G) := fun b => if h : b ∈ A then V ⟨b,h⟩ else 1; have hf (A : Set ι) : Measurable (fill A) := by refine Measurable.of_eval fun b => ?_; open Classical in exact if h : b ∈ A then (by simp only [fill,dif_pos h]; exact measurable_pi_apply _) else (by simp only [fill,dif_neg h]; exact measurable_const)
  have he (A : Set ι) (i : κ) (ha : ∀ b, b ∉ A → a i b = 0) (V : ι → S.D.G) : X i (fill A (fun b => V b)) = X i V := by unfold X source; refine congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => ?_); open Classical in exact if hb : b ∈ A then (by simp [fill,hb]) else (by simp [ha b hb])
  have hind := iIndepFun_pi (μ := fun i => S.coarseLink s (M i)) (X := fun _ => id) fun _ => aemeasurable_id
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let A : Set ι := {b | a i b ≠ 0}; let Y (V : ι → S.D.G) := ∏ j ∈ J, X j V; have hy : Continuous Y := continuous_finsetProd _ fun j _ => hx j; have h := (hind.indepFun_set A Aᶜ disjoint_compl_right (fun _ => measurable_pi_apply _)).comp ((hx i).measurable.comp (hf A)) (hy.measurable.comp (hf Aᶜ))
    have h' : IndepFun (X i) Y (productLaw S s M) := by rw [← (show (X i ∘ fill A) ∘ (fun V : ι → S.D.G => fun b : A => V b) = X i from
      funext fun V => he A i (fun b hb => not_ne_iff.mp hb) V),← (show (Y ∘ fill Aᶜ) ∘ (fun V : ι → S.D.G => fun b : (Aᶜ : Set ι) => V b) = Y by
      funext V; apply Finset.prod_congr rfl; intro j hj; apply he; intro b hb
      exact (mul_eq_zero.mp (hd i j (fun hij => hi (hij ▸ hj)) b)).resolve_left (not_not.mp hb))]; exact h
    simp only [Finset.prod_insert hi]
    exact (h'.integral_mul_eq_mul_integral (hx i).aestronglyMeasurable hy.aestronglyMeasurable).trans (congrArg₂ (· * ·) (show (∫ V, X i V ∂productLaw S s M) = u i by
      unfold X
      rw [integral_add (integrable_const _) ((source_continuous S s M (a i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),source_zero,integral_const,probReal_univ,one_smul,add_zero]) ih)
end YangMills.GaugeGroups.SimpleModel.Blocking  end  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.Blocking  open MeasureTheory ProbabilityTheory Construction TorusFields TorusLumps Wilson StepCosts  open scoped ENNReal  variable (S : SimpleModel) (p : StepParameters) {n : ℕ} [NeZero n] (x : ℝ) (W : Wilson.Field S.model (n*p.side))
def stepAverage (F : BaseChoice p.side n → (TorusBond n → S.D.G) → ℝ) := let H := hot S p W
  1 / ((bases p H).card : ℝ) * ∑ b ∈ bases p H, ∫ V, F b V ∂productLaw S (p.coupling*x) (fun c => mean S p H b c W)
def stepSource (a : TorusBond n → ℝ) (b : BaseChoice p.side n) (V : TorusBond n → S.D.G) := source S (p.coupling*x) (fun c => mean S p (hot S p W) b c W) a V
variable (hp : p.Admissible)  include hp
theorem stepSource_product {κ : Type} (a : κ → TorusBond n → ℝ) (u : κ → ℝ) (hd : ∀ i j, i ≠ j → ∀ b, a i b * a j b = 0) (J : Finset κ) : stepAverage S p x W (fun z V => ∏ i ∈ J, (u i + stepSource S p x W (a i) z V)) = ∏ i ∈ J, u i := by have hB : 0 < ((bases p (hot S p W)).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (bases_nonempty S p hp W)); unfold stepAverage stepSource; simp only [corrected_product S _ _ a u hd J,Finset.sum_const,nsmul_eq_mul,one_div, inv_mul_cancel_left₀ hB.ne']
