import Mathlib.Analysis.Calculus.MeanValue
import YangMills.ConstantLinks.RankProfile
import YangMills.ConstantLinks.WilsonJacobi


namespace HelixRank
open Filter Topology Matrix Metric
open scoped Matrix.Norms.L2Operator
section
variable {ι E F : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C r : ℝ}
local notation "A" => Matrix ι ι ℂ

def UniformJet (f : E → F) (r C : ℝ) : Prop := ∀ x ∈ ball (0:E) r, Jet (fun z => f (x+z)) 5 C

theorem jet_lipschitz {f : E → F} (h : ∀ x ∈ ball (0:E) r, Jet (fun z => f (x+z)) 1 C)
    {x y : E} (hx : x ∈ ball (0:E) r) (hy : y ∈ ball (0:E) r) : ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  have hd (y) (hy : y ∈ ball (0:E) r) : DifferentiableAt ℝ f y := by
    have hh := (h y hy).smooth.differentiableAt (by simp); rwa [differentiableAt_comp_add_left,add_zero] at hh
  have hb (y) (hy : y ∈ ball (0:E) r) : ‖fderiv ℝ f y‖ ≤ C := by
    have hh := (h y hy).der.base; rwa [fderiv_comp_add_left,add_zero] at hh
  exact (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

noncomputable def stableRadius (r C : ℝ) := min r ((1/2) / C^2)

theorem stableRadius_pos (hr : 0 < r) (hc : 0 < C) : 0 < stableRadius r C := lt_min hr (by positivity)

theorem UniformJet.inverse {f : E → A} (h : UniformJet f r C) (hc : 0 < C) (hu : IsUnit (f 0))
    (hi : ‖(f 0)⁻¹‖ ≤ C) {x : E} (hx : x ∈ ball (0:E) (stableRadius r C)) : IsUnit (f x) ∧ ‖(f x)⁻¹‖ ≤ 2*C := by
  rw [mem_ball_zero_iff,stableRadius,lt_min_iff] at hx; apply inverse_stable hu hi
  have hr := (norm_nonneg x).trans_lt hx.1
  have hd := jet_lipschitz (f:=f) (fun z hz => (h z hz).restrict (by decide))
    (mem_ball_zero_iff.mpr hx.1) (mem_ball_self hr)
  rw [zero_sub,norm_neg] at hd; refine (mul_le_mul_of_nonneg_left hd hc.le).trans ?_
  rw [← mul_assoc,← sq,mul_comm]; exact (le_div_iff₀ (by positivity : 0 < C^2)).mp hx.2.le

section
variable {D : ℝ} {f g : E → ℝ}

/-! Derivatives of order one to five suffice for the periodic directions.
The field-independent part of the energy never enters the estimates. -/
structure CostJet (f : E → ℝ) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ 5 f 0
  gradient : Jet (fderiv ℝ f) 4 C

theorem Jet.cost (h : Jet f 5 C) : CostJet f C := ⟨by simpa using h.smooth, h.der⟩

theorem CostJet.add (h : CostJet f C) (h' : CostJet g D) : CostJet (fun x => f x + g x) (C+D) := by
  refine ⟨h.smooth.add h'.smooth, (h.gradient.add h'.gradient).congr ?_⟩
  filter_upwards [h.smooth.eventually (by simp), h'.smooth.eventually (by simp)] with x hf hg
  exact fderiv_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))

theorem CostJet.mul (a : ℝ) (h : CostJet f C) : CostJet (fun x => a * f x) (|a| * C) := by
  refine ⟨contDiffAt_const.mul h.smooth, (h.gradient.smul a).congr ?_⟩
  filter_upwards [h.smooth.eventually (by simp)] with x hf
  exact fderiv_const_smul (hf.differentiableAt (by norm_num)) a

theorem CostJet.slice {f : ℝ × E → ℝ} {d : ℝ} {x : E}
    (h : CostJet (fun z => f ((d,x)+z)) C) : CostJet (fun y => f (d,x+y)) C := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let g := fun z => f ((d,x)+z)
  have he : g ∘ L = (fun y => f (d,x+y)) := funext fun y => by change f (d+0,x+y) = _; rw [add_zero]
  rw [← he]
  have hs : ContDiffAt ℝ 5 g (L 0) := by rw [map_zero];exact h.smooth
  have ht : ContDiffAt ℝ 5 (g ∘ L) 0 := hs.comp 0 L.contDiff.contDiffAt
  refine ⟨ht, ht.fderiv_right (by norm_num), fun i hi => ?_⟩; rw [norm_iteratedFDeriv_fderiv]
  have hb := YangMills.Construction.ScaleDerivatives.norm_iteratedFDeriv_affine_le
    (n:=5) (f:=g) (x:=0) L.toContinuousAffineMap (ContinuousLinearMap.norm_inr_le_one ℝ _ _) hs
    (show i + 1 ≤ 5 by omega)
  rw [ContinuousLinearMap.coe_toContinuousAffineMap, map_zero] at hb; refine hb.trans ?_
  rw [← norm_iteratedFDeriv_fderiv]; exact h.gradient.bound i hi
end

section
open ContinuousLinearMap
open scoped InnerProductSpace

/-! A dimension-linear bound for the differential of the log of the
absolute determinant. Dividing by the volume cancels this single trace. -/
noncomputable def realTrace (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap

theorem realTrace_bound (ι : Type) [Fintype ι] [DecidableEq ι] : ‖realTrace ι‖ ≤ Fintype.card ι := by
  refine opNorm_le_bound _ (by positivity) fun M => ?_; change |M.trace.re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_; rw [Matrix.trace]
  exact (norm_sum_le_of_le (f := M.diag) (n := fun _ => ‖M‖) Finset.univ
    (fun i _ => Matrix.norm_apply_le_l2_opNorm M i i)).trans_eq (by simp)

theorem jacobi_log {M : A} (hu : IsUnit M.det) : fderiv ℝ logDet M = (realTrace ι).comp (mul ℝ A M⁻¹) := by
  refine ContinuousLinearMap.ext fun V => ?_
  let γ := fun t : ℝ => M + t • V; have he : γ 0 = M := by simp [γ]
  have hg : HasDerivAt γ V 0 := by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add M)
  have hd : WilsonJacobi.D γ V 0 := fun i j =>
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hg
  have hs := ((smooth_logDet hu 1).differentiableAt (by simp)).hasFDerivAt
  have eq := (hs.comp_hasDerivAt_of_eq 0 hg he.symm).unique (hd.log (he.symm ▸ hu)); rwa [he] at eq

noncomputable def traceBound (C : ℝ) (n : ℕ) := 2^n * (1 * invPrice C n) * C

private theorem Jet.trace_mul_derivative {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {g f : E → R} {C D B : ℝ} {n : ℕ} (hg : Jet g n C) (hf : Jet f (n+1) D) (tr : R →L[ℝ] ℝ) (htr : ‖tr‖ ≤ B) :
    Jet (fun x => tr.comp ((mul ℝ R (g x)).comp (fderiv ℝ f x))) n (B * (2^n * (1 * C) * D)) := by
  have h₂ := Jet.apply₂ (compL ℝ E R R) (norm_compL_le ℝ E R R) (Jet.post (mul ℝ R) (opNorm_mul_le ..) hg) hf.der
  have ht : ‖compL ℝ E R ℝ tr‖ ≤ B :=
    opNorm_le_bound _ ((norm_nonneg tr).trans htr) fun X =>
      (tr.opNorm_comp_le X).trans (mul_le_mul_of_nonneg_right htr (norm_nonneg X))
  exact Jet.post _ ht h₂

theorem Jet.log_gradient {f : E → A} {C : ℝ} {n : ℕ} (h : Jet f (n+1) C) (hu : IsUnit (f 0).det) (hi : ‖(f 0)⁻¹‖ ≤ C) :
    Jet (fderiv ℝ (logDet ∘ f)) n (Fintype.card ι * traceBound C n) := by
  apply (((h.restrict (Nat.le_succ n)).matInv hu hi).trace_mul_derivative h (realTrace ι) (realTrace_bound ι)).congr
  have ht : ∀ᶠ x in 𝓝 (0:E), IsUnit (f x) :=
    h.smooth.continuousAt.eventually (Units.isOpen.mem_nhds ((Matrix.isUnit_iff_isUnit_det _).mpr hu))
  filter_upwards [ht,h.smooth.eventually (by simp)] with x hx hd
  have hd' := (Matrix.isUnit_iff_isUnit_det _).mp hx
  rw [fderiv_comp x ((smooth_logDet hd' 1).differentiableAt (by simp))
    (hd.differentiableAt (by simp)),jacobi_log hd']
  rfl
end

variable {K V : ℝ} {f : E → Matrix ι ι ℂ}

/-! Uniform C⁵ bounds on the positive derivatives per top site. The size
of the matrix is a fixed multiple of the volume, which drops out exactly. -/
theorem Jet.log_cost (h : Jet f 5 C) (hu : IsUnit (f 0)) (hi : ‖(f 0)⁻¹‖ ≤ C) :
    CostJet (logDet ∘ f) (Fintype.card ι * traceBound C 4) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨by simpa using (smooth_logDet hd 5).comp 0 h.smooth, h.log_gradient (n:=4) hd hi⟩

theorem UniformJet.log_cost (h : UniformJet f r C) (hc : 0 < C) (hu : IsUnit (f 0))
    (hi : ‖(f 0)⁻¹‖ ≤ C) (hV : 0 < V) (hk : (Fintype.card ι : ℝ) = K*V) {x : E}
    (hx : x ∈ ball (0:E) (stableRadius r C)) : CostJet (fun y => logDet (f (x+y)) / V) (K * traceBound (2*C) 4) := by
  obtain ⟨hu',hi'⟩ := h.inverse hc hu hi hx
  have h' := (h x (ball_subset_ball (min_le_left ..) hx)).mono (show C ≤ 2*C by linarith)
  have he : IsUnit (f (x+0)) := by rwa [add_zero]
  have hb : ‖(f (x+0))⁻¹‖ ≤ 2*C := by rwa [add_zero]
  have hj := (h'.log_cost he hb).mul V⁻¹
  rw [abs_of_pos (inv_pos.mpr hV),hk,
    show V⁻¹ * (K*V * traceBound (2*C) 4) = K * traceBound (2*C) 4 by field_simp] at hj
  simpa only [div_eq_inv_mul,Function.comp_def] using hj
end

open HelixCompression

/-- Compute the change of log determinant on the small block. The same
trace estimate as for the extensive energy now costs only the update rank. -/
theorem uniform_correction (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (C : ℝ) :
    ∃ K : ℝ, ∀ u : Correction ι κ C, ContDiffAt ℝ 4 u.energy 0 ∧ |mixed u.energy| ≤ K := by
  let r := ι ⊕ κ ⊕ ι ⊕ ι; let j := joinPrice 4
  let H := max (max C (bulkPrice 4 C))
    (max (j (j C 1) (j (j C 1) (j (j C (C+1)) (j 1 1)))) (j (j C 1) (j (j C 1) (j (j 1 1) (j C 1)))))
  let D := max (‖(1 : Matrix r r ℂ)‖ + price H 4) (‖(1 : Matrix r r ℂ)‖ + H*H*H)
  refine ⟨Fintype.card r * traceBound D 3, fun u => ?_⟩
  have hU : Jet (fun _ : Plane => u.d.U) 4 C := (constant _).mono u.d.hU
  let F x := bulkBlock (u.d.K x) u.d.U u.d.Uᴴ
  let U x := borderLeft u.d.U (u.d.A x) (u.X x) (u.N x)
  let V x := borderRight u.d.Uᴴ (u.d.B x) (u.Y x)
  have hf : Jet F 4 H := (u.d.hK.bulk hU hU.adjoint).mono (le_max_of_le_left (le_max_right ..))
  have hl : Jet U 4 H := by
    have a := hU.neg.rows (zeroJet Plane ι ι 4)
    have b := u.hX.neg.rows (zeroJet Plane ι κ 4)
    have c := u.d.hA.rows (u.hN.neg.add (oneJet Plane ι 4).neg)
    have d := (zeroJet Plane u.d.m ι 4).rows (oneJet Plane ι 4)
    exact (a.cols (b.cols (c.cols d))).mono (le_max_of_le_right (le_max_left ..))
  have hr : Jet V 4 H := by
    have a := hU.adjoint.cols (zeroJet Plane ι ι 4); have b := u.hY.cols (zeroJet Plane κ ι 4)
    have c := (zeroJet Plane ι u.d.m 4).cols (oneJet Plane ι 4)
    exact (a.rows (b.rows (c.rows (u.d.hB.cols (zeroJet Plane ι ι 4))))).mono (le_max_of_le_right (le_max_right ..))
  have hH : C ≤ H := le_max_of_le_left (le_max_left ..)
  have hS : IsUnit (F 0 + U 0 * V 0).det := by unfold F U V; simpa only [← saddle_split] using! u.hS
  have hI : ‖(F 0 + U 0 * V 0)⁻¹‖ ≤ H := by unfold F U V; simpa only [← saddle_split] using! u.hiS.trans hH
  let B (x : Plane) := block (F x) (U x) (V x)
  have hb : Jet B 4 D := (hf.blockJet hl hr u.d.hF (u.d.hiF.trans hH)).mono (le_max_left ..)
  have hu : IsUnit (B 0).det := by rw [factor _ _ _ u.d.hF] at hS; exact isUnit_of_mul_isUnit_right hS
  have hi : ‖(B 0)⁻¹‖ ≤ D := (small_inv u.d.hF hS hl.base hr.base hI).trans (le_max_right ..)
  have he : u.energy =ᶠ[𝓝 0] logDet ∘ B := by
    have h₁ : ∀ᶠ x in 𝓝 (0:Plane), IsUnit (F x) :=
      hf.smooth.continuousAt.eventually (Units.isOpen.mem_nhds ((Matrix.isUnit_iff_isUnit_det _).mpr u.d.hF))
    have h₂ : ∀ᶠ x in 𝓝 (0:Plane), IsUnit (F x + U x * V x) := (hf.add (hl.matMul hr)).smooth.continuousAt.eventually
      (Units.isOpen.mem_nhds ((Matrix.isUnit_iff_isUnit_det _).mpr hS))
    filter_upwards [h₁,h₂] with x hx hy
    rw [Correction.energy,Correction.saddle,saddle_split _ u.d.U u.d.Uᴴ]
    exact log_factor _ _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hx) ((Matrix.isUnit_iff_isUnit_det _).mp hy)
  have hs : ContDiffAt ℝ 4 (logDet ∘ B) 0 := (smooth_logDet hu 4).comp 0 hb.smooth
  refine ⟨hs.congr_of_eventuallyEq he,?_⟩
  rw [mixed_congr he hs]; refine (mixed_bound hs).trans ?_
  rw [← norm_iteratedFDeriv_fderiv (n:=3)]; exact (hb.log_gradient (n:=3) hu hi).bound 3 le_rfl
end HelixRank
