import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
open Filter
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages
theorem analyticAt_component {F : BlockFrame} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    [Fintype (F.Site k)] {q : X → F.Site k → Fin 4 → ℍ[ℝ]} {e : X} (h : AnalyticAt ℝ q e) (x : F.Site k) (i : Fin 4) :
    AnalyticAt ℝ (fun y => q y x i) e := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h x) i
-- Normalization
def normalize : ℍ[ℝ] → UnitQuaternion := polarUnit
def quatReCLM : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
def quatStarCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ⟨{ toFun := star, map_add' := star_add, map_smul' := fun r q => Quaternion.star_smul r q }, continuous_star⟩
@[simp] theorem quatStarCLM_apply (q : ℍ[ℝ]) : quatStarCLM q = star q := rfl
theorem coe_inv_unitQuaternion (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (g : ℍ[ℝ]) := rfl
section Analyticity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem analyticAt_quat_star {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) :
    AnalyticAt ℝ (fun x => star (f x)) e := (quatStarCLM.analyticAt _).comp hf
theorem analyticAt_quat_re {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) : AnalyticAt ℝ (fun x => (f x).re) e :=
  (quatReCLM.analyticAt _).comp hf
theorem analyticAt_quat_norm {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) (h0 : f e ≠ 0) :
    AnalyticAt ℝ (fun x => ‖f x‖) e := by
  have hq : AnalyticAt ℝ (fun x => ‖f x‖ ^ 2) e := by
    simpa only [Pi.mul_apply, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
      using analyticAt_quat_re (hf.mul (analyticAt_quat_star hf))
  have hlog := (analyticAt_log (pow_pos (norm_pos_iff.2 h0) 2)).comp (f := fun x => ‖f x‖ ^ 2) hq
  have hl : AnalyticAt ℝ (fun x => Real.exp (Real.log (‖f x‖ ^ 2) * (1 / 2))) e :=
    analyticAt_rexp.comp (hlog.mul analyticAt_const)
  refine hl.congr ?_; filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
  rw [Real.log_pow]; push_cast
  rw [show (2 : ℝ) * Real.log ‖f x‖ * (1 / 2) = Real.log ‖f x‖ by ring, Real.exp_log (norm_pos_iff.2 hx)]
theorem analyticAt_normalize {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) (h0 : f e ≠ 0) :
    AnalyticAt ℝ (fun x => ((normalize (f x) : UnitQuaternion) : ℍ[ℝ])) e := by
  refine (((analyticAt_quat_norm hf h0).inv (norm_ne_zero_iff.2 h0)).smul hf).congr ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with x hx using (coe_polarUnit hx).symm
end Analyticity
variable {F : BlockFrame} {k : ℕ}
def trivialBlockField (F : BlockFrame) (k : ℕ) : F.GaugeField k := fun _ _ => 1
def fieldOfQuaternions (Y : F.Site k → Fin 4 → ℍ[ℝ]) : F.GaugeField k := fun x i => normalize (Y x i)
def quaternionsOfField (W : F.GaugeField k) : F.Site k → Fin 4 → ℍ[ℝ] := fun x i => (W x i : ℍ[ℝ])
theorem fieldOfQuaternions_quaternionsOfField (W : F.GaugeField k) : fieldOfQuaternions (quaternionsOfField W) = W :=
  funext fun x => funext fun i => BlockLines.polarUnit_coe _
def IsAnalyticFieldFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → F.GaugeField k) (e : E) : Prop :=
  ∀ x i, AnalyticAt ℝ (fun y => ((φ y x i : UnitQuaternion) : ℍ[ℝ])) e
end YangMills.Construction.RunningCouplingSlope
end
