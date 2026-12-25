import Solution.Ultraviolet.GaussianIntegrals.UVCompactLogResolvent  import Solution.PolymerEstimates.ComponentRule  import Solution.Fluctuations.Gaussian.DeterminantLaw
namespace YangMills.GaugeGroups.LengthJet  open Matrix Construction TorusFields SimpleModel.RG.StepSetup MeasureTheory ProbabilityTheory  variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n] {H : Matrix I I ℝ} {lam : ℝ}
/-- Quadratic part of the exponent increment when the free coordinates are switched on according to the order of their enclosing cells. -/ noncomputable def gaussianIncrement (u : I → TorusSite n) (H : Matrix I I ℝ) (lam : ℝ) (y : TorusSite n) (v : EuclideanSpace ℝ I) : ℝ := blockShare (fun A => ∑ i, ∑ j, ((-(1/2:ℝ)) • (H - lam • 1)) i j * ((if u i ∈ A then v i else 0) * (if u j ∈ A then v j else 0))) y
theorem gaussian_increment_mean (u : I → TorusSite n) (y : TorusSite n) (h : H.PosDef) (hl : 0 < lam) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (∫ v, gaussianIncrement u H lam y v ∂multivariateGaussian 0 (segment H lam t)⁻¹) = -(1/2:ℝ) * ∑ i, if u i = y then logKernel H lam t i i else 0 := by
  have hb := ((show H.IsSymm from Matrix.IsSymm.ext fun i j => by simpa only [star_trivial] using h.isHermitian.apply i j).sub (Matrix.isSymm_one.smul lam)).smul (-(1/2:ℝ))
  rw [(show gaussianIncrement u H lam y = rowEnergy u ((-(1/2:ℝ)) • (H - lam • 1)) y from funext fun v => quadratic_share u _ hb v y), row_mean u _ y _ (segment_pos h hl ht), Matrix.smul_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [logKernel,Matrix.smul_apply]
private theorem kernel_continuous (i : I) (h : H.PosDef) (hl : 0 < lam) : ContinuousOn (fun t => logKernel H lam t i i) (Set.Icc 0 1) := fun t ht => by have hc := kernel_regular (P:=ℝ) (x:=0) (N:=fun _ => H) (r:=1) hl ht (fun _ _ => contDiffAt_const) h i i; exact (hc.continuousAt.comp (f:=fun t => (t,(0:ℝ))) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
theorem gaussian_cell (u : I → TorusSite n) (y : TorusSite n) (h : H.PosDef) (hl : 0 < lam) : (∫ t in (0:ℝ)..1, ∫ v, gaussianIncrement u H lam y v
        ∂multivariateGaussian 0 (segment H lam t)⁻¹) = -(1/2:ℝ) * ∑ i, if u i = y then logDiagonal H i - Real.log lam else 0 := by
  refine Eq.trans (b := ∫ t in (0:ℝ)..1, -(1/2:ℝ) * ∑ i, if u i = y then logKernel H lam t i i else 0) (intervalIntegral.integral_congr fun t ht => gaussian_increment_mean u y h hl (by rwa [Set.uIcc_of_le zero_le_one] at ht)) ?_
  simp only [← Finset.sum_filter]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => (kernel_continuous i h hl).intervalIntegrable_of_Icc zero_le_one)]
  simp only [logDiagonal_resolvent h hl,add_sub_cancel_left]
end YangMills.GaugeGroups.LengthJet  /-! The Gaussian ratio after scaling the free logarithms. The coordinate integral is on the product of Euclidean bond spaces. Its mean of a mask increment equals the corresponding row of the inverse precision matrix. -/  section  set_option autoImplicit false  noncomputable section  open MeasureTheory ProbabilityTheory Filter  open scoped Classical Topology  namespace YangMills.GaugeGroups.SimpleModel.RG.TraceIntegral  open Construction TorusFields StepSetup LengthJet GaugeGroup Laplace Laplace.GaussianMeans
variable [GaugeGroup] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
local notation "I" => (ι × Fin dim)
local notation "E" => Laplace.BondField ι
variable {H : Matrix (ι × Fin dim) (ι × Fin dim) ℝ} {a c t : ℝ}
def size (v : E) := ∑ i, ‖v i‖^2
def cut (u : ι → TorusSite n) (A : Finset (TorusSite n)) (v : E) : E := fun i => if u i ∈ A then v i else 0
def start (a : ℝ) (v : E) := -(1/2*(a*size v))
def share (u : ι → TorusSite n) (z : TorusSite n) (a : ℝ) (F : E → ℝ) (v : E) := blockShare (fun A => F (cut u A v) - start a (cut u A v)) z
def weight (a : ℝ) (W F : E → ℝ) (t : ℝ) (v : E) := W v * Real.exp ((1-t)*start a v + t*F v)
def mean (u : ι → TorusSite n) (z : TorusSite n) (a : ℝ) (W F : E → ℝ) (t : ℝ) := (∫ v, share u z a F v * weight a W F t v) / (∫ v, weight a W F t v)
def limitPhase (H : Matrix I I ℝ) (v : E) := -(1/2*quadraticForm H v)
theorem size_nonneg (v : E) : 0 ≤ size v := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem size_one (v : E) : quadraticForm 1 v = size v := by simp only [quadraticForm,Matrix.one_apply,ite_mul,one_mul,zero_mul, Finset.sum_ite_eq,Finset.mem_univ,ite_true]; rw [Fintype.sum_prod_type]; simp only [size,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,← sq]
theorem scalar_form (r : ℝ) (v : E) : quadraticForm (r • 1) v = r * size v := by rw [← size_one]; simp only [quadraticForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
theorem segment_form (H : Matrix I I ℝ) (a t : ℝ) (v : E) : quadraticForm (LengthJet.segment H a t) v = t*quadraticForm H v + (1-t)*(a*size v) := by rw [← scalar_form]; simp only [LengthJet.segment,quadraticForm,Matrix.add_apply,Matrix.smul_apply, smul_eq_mul,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
theorem weight_gaussian (H : Matrix I I ℝ) (a t : ℝ) : weight a 1 (limitPhase H) t = gaussWeight (LengthJet.segment H a t) := by funext v; rw [weight,Pi.one_apply,one_mul,gaussWeight,segment_form,start,limitPhase]; congr 1; ring
theorem segment_floor (hf : ∀ v : E, c * size v ≤ quadraticForm H v) (ht : t ∈ Set.Icc (0:ℝ) 1) (v : E) : min c a * size v ≤ quadraticForm (LengthJet.segment H a t) v := by rw [segment_form]; have h := size_nonneg v; have h₁ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_left c a) h).trans (hf v)) ht.1; linarith only [h₁,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right c a) h) (sub_nonneg.mpr ht.2))]
theorem gaussian_pos (hc : 0 < c) (hf : ∀ v : E, c * size v ≤ quadraticForm H v) : 0 < ∫ v, gaussWeight H v := by refine (integral_pos_iff_support_of_nonneg (fun v => (Real.exp_pos _).le) (integrable_gaussWeight hc hf)).mpr ?_; change 0 < volume (Function.support (gaussWeight H)); rw [(show Function.support (gaussWeight H) = Set.univ from Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne')]; exact isOpen_univ.measure_pos volume Set.univ_nonempty
private def rows (u : ι → TorusSite n) (z : TorusSite n) (M : Matrix I I ℝ) := Matrix.of fun i j => if u i.1 = z then M i j else 0
private theorem share_gaussian (u : ι → TorusSite n) (z : TorusSite n) (hH : H.PosDef) (a : ℝ) : share u z a (limitPhase H) = quadraticForm (rows u z ((-(1/2:ℝ)) • (H-a • 1))) := by
  let B := (-(1/2:ℝ)) • (H-a • 1); have hB : B.IsSymm := (hH.isHermitian.isSymm.sub (Matrix.isSymm_one.smul a)).smul (-(1/2:ℝ))
  have he (v : E) : limitPhase H v - start a v = quadraticForm B v := by rw [limitPhase,start,← scalar_form]; simp only [B,quadraticForm,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,sub_mul,mul_sub,neg_mul,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib,mul_assoc] <;> ring
  funext v; let w : I → ℝ := fun i => v i.1 i.2; have hw (A : Finset (TorusSite n)) (i : I) : cut u A v i.1 i.2 = if u i.1 ∈ A then w i else 0 := by by_cases h : u i.1 ∈ A <;> simp [cut,h,w]
  unfold share; simp_rw [he]; simp_rw [(fun (A : Finset (TorusSite n)) => show quadraticForm B (cut u A v) = ∑ i, ∑ j, B i j * ((if u i.1 ∈ A then w i else 0) * (if u j.1 ∈ A then w j else 0)) by exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw A i,hw A j])]; rw [quadratic_share (fun i : I => u i.1) B hB w z]; exact Finset.sum_congr rfl fun i _ => (by by_cases hi : u i.1 = z <;> simp [rows,hi,w,B])
theorem mean_gaussian (u : ι → TorusSite n) (z : TorusSite n) (hH : H.PosDef) (ha : 0 < a) (hc : 0 < c) (hf : ∀ v : E, c * size v ≤ quadraticForm H v) (ht : t ∈ Set.Icc (0:ℝ) 1) : mean u z a 1 (limitPhase H) t = ∫ v, gaussianIncrement (fun i : I => u i.1) H a z v ∂multivariateGaussian 0 (LengthJet.segment H a t)⁻¹ := by
  let M := LengthJet.segment H a t; let B := (-(1/2:ℝ)) • (H-a • 1); have hM : M.PosDef := segment_pos hH ha ht; have hB : B.IsSymm := (hH.isHermitian.isSymm.sub (Matrix.isSymm_one.smul a)).smul (-(1/2:ℝ)); have hfloor := segment_floor (a:=a) hf ht; have hu := gaussian_pos (lt_min hc ha) hfloor; have hm := integral_quadraticForm_mul_gaussWeight (lt_min hc ha) hfloor hM.isHermitian.isSymm (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')) (rows u z B)
  rw [(show gaussianIncrement (fun i : I => u i.1) H a z = rowEnergy (fun i : I => u i.1) B z from funext fun v => quadratic_share _ _ hB v z),row_mean _ B z M hM,mean,share_gaussian u z hH,weight_gaussian,hm,mul_div_cancel_right₀ _ hu.ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  open Classical in refine if hi : u i.1 = z then ?_ else (by simp [rows,hi])
  · simp only [rows,Matrix.of_apply,if_pos hi,Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_; have hij := hM.inv.isHermitian.apply i j; simp only [star_trivial] at hij; rw [hij]
