import Mathlib  set_option autoImplicit false
open MeasureTheory Measure Pointwise  namespace YangMills.GaugeGroups
private theorem scalar_eq_one_of_eq_smul_of_univ {α : Type*} [MeasurableSpace α] (μ' μ : Measure α) [IsProbabilityMeasure μ] {c : NNReal} (hμ' : μ' = c • μ) (hu : μ' Set.univ = 1) : c = 1 := by rw [hμ', Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu; exact_mod_cast hu
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
omit [SecondCountableTopology Γ] in
private theorem isMulRightInvariant_of_isProbabilityMeasure (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant := ⟨fun g => by
  have : IsFiniteMeasureOnCompacts (μ.map (· * g)) := ⟨fun K _ => measure_lt_top _ K⟩
  have hc := isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
  have hu : (μ.map (· * g)) Set.univ = 1 := by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hc, scalar_eq_one_of_eq_smul_of_univ _ μ hc hu, one_smul]⟩
omit [SecondCountableTopology Γ] in
theorem isInvInvariant_of_isProbabilityMeasure (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsInvInvariant := by have := isMulRightInvariant_of_isProbabilityMeasure μ; refine ⟨?_⟩; have hc := isMulInvariant_eq_smul_of_compactSpace μ.inv μ; rw [hc, scalar_eq_one_of_eq_smul_of_univ _ μ hc (show μ.inv Set.univ = 1 by rw [Measure.inv_apply, Set.inv_univ, measure_univ]), one_smul]
theorem measure_mul_haar_eq_of_forall_measure_smul_eq (μ : Measure Γ) [μ.IsHaarMeasure] (hμ : μ Set.univ = 1) (ν : Measure Γ) [IsFiniteMeasure ν] (Ω : Set Γ) (hν : ∀ (y : Γ) (A : Set Γ), MeasurableSet A → A ⊆ Ω → y • A ⊆ Ω → ν (y • A) = ν A) {E W : Set Γ} (hE : MeasurableSet E) (hW : MeasurableSet W) (hEΩ : E ⊆ Ω) (hWΩ : W ⊆ Ω) : ν E * μ W = ν W * μ E := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩; have := isMulRightInvariant_of_isProbabilityMeasure μ; have := isInvInvariant_of_isProbabilityMeasure μ
  let F (A B : Set Γ) (y : Γ) := A ∩ (fun x => y * x) ⁻¹' B
  have avg {A B : Set Γ} (ha : MeasurableSet A) (hb : MeasurableSet B) : ν A * μ B = ∫⁻ y, ν (F A B y) ∂μ := by
    let R : Set (Γ × Γ) := {p | p.1 ∈ A ∧ p.2 * p.1 ∈ B}; have hr : MeasurableSet R := (measurable_fst ha).inter ((measurable_snd.mul measurable_fst) hb)
    suffices h : (ν.prod μ) R = ν A * μ B by exact h.symm.trans (Measure.prod_apply_symm hr)
    rw [Measure.prod_apply hr]; simp_rw [(show ∀ x, μ (Prod.mk x ⁻¹' R) = A.indicator (fun _ => μ B) x by
      intro x; by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' R = (fun v => v * x) ⁻¹' B by ext y; simp [R,hx], measure_preimage_mul_right]
      · rw [show Prod.mk x ⁻¹' R = ∅ by ext y; simp [R,hx], measure_empty]; simp [hx])]; rw [lintegral_indicator ha, setLIntegral_const, mul_comm]
  rw [avg hE hW, avg hW hE, ← lintegral_inv_eq_self (fun y => ν (F E W y))]
  refine lintegral_congr fun y => ?_
  have flip : F E W y⁻¹ = y • F W E y := by ext z; simp only [F, Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_inv_cancel_left]; exact and_comm
  rw [flip]; exact hν y _ (hW.inter (measurable_const_mul y hE)) (fun _ hx => hWΩ hx.1) (by rw [← flip]; exact fun _ hx => hEΩ hx.1)
