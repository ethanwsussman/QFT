import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  set_option autoImplicit false
section  open MeasureTheory Set  namespace YangMills.Construction.InfiniteLattice  variable {a c lam : ℝ}  namespace ElementaryPlaquette
theorem corner_mem_cornerSet (p : ElementaryPlaquette a) : p.corner ∈ p.cornerSet := mem_insert _ _
theorem corner_le_of_mem (ha : 0 < a) (p : ElementaryPlaquette a) {y : LatticePoint a} (hy : y ∈ p.cornerSet) : (p.corner : AmbientSpace) ≤ (y : AmbientSpace) := by
  have step (x : LatticePoint a) (i : Fin 4) : (x : AmbientSpace) ≤ ↑(x + axisStep a i) := show (x : AmbientSpace) ≤ (x : AmbientSpace) + Pi.single i a from le_add_of_nonneg_right (Pi.single_nonneg.mpr ha.le)
  simp only [cornerSet, mem_insert_iff, mem_singleton_iff] at hy; rcases hy with rfl | rfl | rfl | rfl
  · { exact le_rfl }; · { exact step p.corner p.lowAxis }; · { exact (step p.corner p.lowAxis).trans (step _ p.highAxis) }; · { exact step p.corner p.highAxis }
theorem cornerSet_injective (ha : 0 < a) : Function.Injective (cornerSet (a := a)) := fun ⦃p⦄ ⦃q⦄ h => by
  have hcorner : p.corner = q.corner := Subtype.ext (le_antisymm (p.corner_le_of_mem ha (by rw [h]; exact q.corner_mem_cornerSet)) (q.corner_le_of_mem ha (by rw [← h]; exact p.corner_mem_cornerSet))); have axes (r : ElementaryPlaquette a) (i : Fin 4) : i ∈ ({r.lowAxis, r.highAxis} : Set (Fin 4)) ↔ ∃ x ∈ r.cornerSet, (x : AmbientSpace) i ≠ (r.corner : AmbientSpace) i := by simp only [cornerSet, Set.exists_mem_insert, Set.exists_mem_singleton, AddSubgroup.coe_add, Pi.add_apply, axisStep_apply]; by_cases hl : i = r.lowAxis <;> by_cases hh : i = r.highAxis <;> simp [hl, hh, ha.ne']
  have he : ({p.lowAxis, p.highAxis} : Set (Fin 4)) = {q.lowAxis, q.highAxis} := Set.ext fun i => by rw [axes p i, axes q i, h, hcorner]
  rcases Set.pair_eq_pair_iff.mp he with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · exact ElementaryPlaquette.ext hcorner hl hh
  have hp := p.lowAxis_lt_highAxis; rw [hl, hh] at hp; exact absurd hp q.lowAxis_lt_highAxis.not_gt
end ElementaryPlaquette  end YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice.Dilation  variable {a c lam : ℝ}
theorem euclidNormVec_smul (u : ℝ) (x : AmbientSpace) : TorusMetric.euclidNormVec (u • x) = |u| * TorusMetric.euclidNormVec x := by simp only [TorusMetric.euclidNormVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
end YangMills.Construction.InfiniteLattice.Dilation  namespace YangMills.Construction.InfiniteLattice  end YangMills.Construction.InfiniteLattice  end  section  variable [YangMills.GaugeGroups.GaugeGroup]  section  open MeasureTheory Filter  open scoped Topology  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
noncomputable def periodSubgroup (ν : Measure (GaugeField a)) : AddSubgroup (LatticePoint a) where
  carrier := {v | IsSymmetricUnder ν (shift v)}
  zero_mem' := fun A _ => by rw [shift_actOn_zero]
  add_mem' := fun {v w} hv hw A hA => by rw [shift_actOn_add, hv _ (hA.actOn _), hw A hA]
  neg_mem' := fun {v} hv A hA => by rw [← hv _ (hA.actOn _), ← shift_actOn_add, add_neg_cancel, shift_actOn_zero]
end YangMills.Construction.InfiniteLattice  end  section  open MeasureTheory  open scoped ComplexConjugate  noncomputable section  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
def halfSpaceAbove (t : ℝ) : Set AmbientSpace := {x | t < x timeAxis}
def IsBoundedlyLocalizedIn (H : Set AmbientSpace) (A : GaugeField a → ℂ) : Prop := IsBoundedObservable A ∧ ∃ S ⊆ H, Bornology.IsBounded S ∧ IsRegionMeasurable S A
def upperAlgebra (t : halfSpacingTimes a) : Set (GaugeField a → ℂ) := {A | IsBoundedlyLocalizedIn (halfSpaceAbove t) A}
def reflectionPairing (μ : Measure (GaugeField a)) (t : halfSpacingTimes a) (B A : GaugeField a → ℂ) : ℂ := ∫ U, conj ((timeReflect t).actOn B U) * A U ∂μ
def reflectionPairingRoot (μ : Measure (GaugeField a)) (t : halfSpacingTimes a) (A : GaugeField a → ℂ) : ℝ := Real.sqrt (reflectionPairing μ t A A).re
end YangMills.Construction.InfiniteLattice  end  end  end  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
noncomputable def positiveMultiples (a : ℝ) : Set ℝ := {u | ∃ n : ℕ, 0 < n ∧ u = (n : ℝ) * a}
noncomputable def timeStep (u : positiveMultiples a) : LatticePoint a := ⟨Pi.single timeAxis (u : ℝ), by
    obtain ⟨n, -, hn⟩ := u.2; refine ⟨Pi.single timeAxis (n : ℤ), fun k => ?_⟩
    open Classical in rcases Decidable.em (k = timeAxis) with rfl | h
    · simp [hn]
    · simp [Pi.single_eq_of_ne h]⟩
