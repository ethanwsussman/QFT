import YangMills.Foundations.LinearAlgebra.SemidefiniteFormHilbertSpace
open MeasureTheory Set  open scoped ComplexConjugate ComplexOrder  namespace YangMills.GaugeGroups.InfiniteLattice.Copies  open Construction.HilbertSpaceBasics  variable {X : Type}
noncomputable def tests (B : MeasurableSpace X) [MeasurableSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {F | (Measurable F ∧ ∃ M : ℝ, ∀ U, ‖F U‖ ≤ M) ∧ Measurable[B] F}
  zero_mem' := ⟨⟨measurable_const,0,fun _ => by simp⟩,measurable_const⟩
  add_mem' := by rintro F G ⟨⟨hf,M,hm⟩,hf'⟩ ⟨⟨hg,N,hn⟩,hg'⟩; exact ⟨⟨hf.add hg,M+N,fun U => (norm_add_le _ _).trans (add_le_add (hm U) (hn U))⟩,hf'.add hg'⟩
  smul_mem' := by rintro z F ⟨⟨hf,M,hm⟩,hf'⟩; exact ⟨⟨hf.const_mul z,‖z‖*M,fun U => (norm_mul_le z (F U)).trans (mul_le_mul_of_nonneg_left (hm U) (norm_nonneg _))⟩,hf'.const_mul z⟩
noncomputable def pair [MeasurableSpace X] (ν : Measure X) (s : X → X) (F G : X → ℂ) := ∫ U, F U * conj (G (s U)) ∂ν
theorem pair_bound (B : MeasurableSpace X) [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (s : X → X) (hs : Measurable s) (hp : ∀ F ∈ tests B, 0 ≤ pair ν s F F) {F G : X → ℂ} (hF : F ∈ tests B) (hG : G ∈ tests B) : ‖pair ν s F G‖ ^ 2 ≤ ‖pair ν s F F‖ * ‖pair ν s G G‖ := by
  let q := fun A C : tests B => pair ν s C.val A.val; have ht (A C : tests B) : Integrable (fun U => C.val U * conj (A.val (s U))) ν := by obtain ⟨⟨M,hM⟩, ⟨N,hN⟩, hm⟩ := C.property.1.2, A.property.1.2, (Complex.continuous_conj.measurable.comp (A.property.1.1.comp hs) : Measurable fun U => conj (A.val (s U))); refine Integrable.of_bound (C.property.1.1.mul hm).aestronglyMeasurable (M*N) (ae_of_all _ fun U => ?_); rw [norm_mul,Complex.norm_conj]; exact mul_le_mul (hM U) (hN _) (norm_nonneg _) ((norm_nonneg _).trans (hM U))
  have hb := (show IsPosSemidef q by
    refine ⟨⟨(by intro A A' C; simp only [q,pair,Submodule.coe_add,Pi.add_apply,map_add,mul_add]; exact integral_add (ht A C) (ht A' C)),(by intro z A C; simp only [q,pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,map_mul]; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun U => by ring)),(by intro A C C'; simp only [q,pair,Submodule.coe_add,Pi.add_apply,add_mul]; exact integral_add (ht A C) (ht A C')),?_⟩,fun A => hp _ A.property⟩
    · intro z A C
      simp only [q,pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]).norm_sq_le_diagonal ⟨G,hG⟩ ⟨F,hF⟩
  rw [mul_comm] at hb; exact hb.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) (Complex.nonneg_iff.mp (hp _ hG)).1 (norm_nonneg _))
