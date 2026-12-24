import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Recentering a field-dependent potential before differentiation only changes its parameter derivatives by constants in the free variables. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  open Filter  open scoped Topology  variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem recenter_derivative {φ A : P → E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (he : ∀ τ η, A τ η = φ τ η - φ τ 0) {j : ℕ} (v : Fin j → P) (hs : ∀ η, ‖η‖ < ρ → ContDiffAt ℝ j (fun τ => φ τ η) 0) (η : E) (hη : ‖η‖ < ρ) : fderiv ℝ (fun u => -iteratedFDeriv ℝ j (fun τ => φ τ u) 0 v) η = fderiv ℝ (fun u => -iteratedFDeriv ℝ j (fun τ => A τ u) 0 v) η := by
  let G := fun u => -iteratedFDeriv ℝ j (fun τ => φ τ u) 0 v
  suffices h : (fun u => -iteratedFDeriv ℝ j (fun τ => A τ u) 0 v) =ᶠ[𝓝 η]
      fun u => G u - G 0 by rw [h.fderiv_eq,fderiv_sub_const]
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hη)] with u hu; simp only [he,G,fun_iteratedFDeriv_sub_apply (hs u (mem_ball_zero_iff.mp hu)) (hs 0 (by simpa using hρ)),_root_.sub_apply,neg_sub]; abel
