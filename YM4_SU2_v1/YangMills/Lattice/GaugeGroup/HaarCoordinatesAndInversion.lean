import YangMills.Lattice.GaugeGroup.SpecialUnitaryTwo
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace YangMills.Construction.Matrices.ComplexMatrix2
def HaarInvarianceProperties : Prop :=
  (∀ T T' : specialUnitary, Measure.map (fun U : specialUnitary => T * U * T') haarProb = haarProb) ∧
    Measure.map (fun U : specialUnitary => U⁻¹) haarProb = haarProb

noncomputable def relabelInvert {M M' : Type} (σ : M → M') (ε : M → ℤ) (X : M' → specialUnitary) : M → specialUnitary :=
  fun b => X (σ b) ^ ε b
end YangMills.Construction.Matrices.ComplexMatrix2

namespace YangMills.Construction.Matrices.ComplexMatrix2.HaarRelabel
private theorem zpow_zpow_of_sign {e : ℤ} (he : e = 1 ∨ e = -1) (x : specialUnitary) : (x ^ e) ^ e = x := by
  rcases he with rfl | rfl <;> simp
theorem map_haarPi_reindex {ι κ : Type} [Countable ι] [Countable κ] (e : ι ≃ κ)
    (g : ι → specialUnitary → specialUnitary) (hm : ∀ i, Measurable (g i))
    (hg : ∀ i, haarProb.map (g i) = haarProb) : (haarPi κ).map (fun z i => g i (z (e i))) = haarPi ι := by
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ι => specialUnitary) e.symm
  have hr (z : κ → specialUnitary) (i : ι) : reindex z i = z (e i) := by
    simpa only [Equiv.symm_apply_apply] using!
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => specialUnitary) e.symm z (e i)
  have hR : (haarPi κ).map reindex = haarPi ι := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ι => haarProb) e.symm
  have hG : Measurable fun (z : ι → specialUnitary) i => g i (z i) :=
    measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i)
  have hGG : (haarPi ι).map (fun z i => g i (z i)) = haarPi ι := by
    simpa only [haarPi, hg] using Measure.infinitePi_map_pi (μ := fun _ : ι => haarProb) hm
  have heq : (fun (z : κ → specialUnitary) i => g i (z (e i))) =
      (fun (z : ι → specialUnitary) i => g i (z i)) ∘ reindex := by
    funext z i; exact congrArg (g i) (hr z i).symm
  rw [heq, ← Measure.map_map hG reindex.measurable, hR, hGG]
theorem map_haarPi_relabelInvert {ι κ : Type} [Countable ι] [Countable κ] (hF : HaarInvarianceProperties)
    (e : ι ≃ κ) (ε : ι → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) : (haarPi κ).map (relabelInvert e ε) = haarPi ι := by
  apply map_haarPi_reindex e (fun i x => x ^ ε i) (fun i => (continuous_zpow (ε i)).measurable)
  intro i; rcases hε i with hi | hi
  · simp [hi]
  · simpa [hi] using hF.2
theorem relabelInvert_homeomorph {M M' : Type} (e : M ≃ M') (ε : M → ℤ)
    (hε : ∀ b, ε b = 1 ∨ ε b = -1) : IsHomeomorph (relabelInvert e ε) := by
  let h : (M' → specialUnitary) ≃ₜ (M → specialUnitary) :=
    { toFun := relabelInvert e ε
      invFun := fun Y b' => Y (e.symm b') ^ ε (e.symm b')
      left_inv := fun X => funext fun b' => by
        simp only [relabelInvert, e.apply_symm_apply, zpow_zpow_of_sign (hε (e.symm b'))]
      right_inv := fun Y => funext fun b => by
        simp only [relabelInvert, e.symm_apply_apply, zpow_zpow_of_sign (hε b)]
      continuous_toFun := continuous_pi fun b => (continuous_apply (e b)).zpow (ε b)
      continuous_invFun := continuous_pi fun b' => (continuous_apply (e.symm b')).zpow (ε (e.symm b')) }
  exact h.isHomeomorph
end YangMills.Construction.Matrices.ComplexMatrix2.HaarRelabel
