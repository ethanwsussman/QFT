import Solution.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof  import Solution.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof  set_option autoImplicit false
noncomputable section  open Set  namespace YangMills.Construction.ReflectionPositivity.AxisMirror  namespace Ambient
abbrev FnList := List SeparatedTuples.RealValued
abbrev IsSeparatedList := SeparatedTuples.IsDisjointlySupported
def separatedN (n : ℕ) : Set FnList := {X | X.length = n ∧ IsSeparatedList X}
abbrev separatedAll : Set FnList := {X | IsSeparatedList X}
def separatedWithin (O : Set InfiniteLattice.AmbientSpace) : Set FnList := {X | X ∈ separatedAll ∧ ∀ f ∈ X, tsupport f ⊆ O}
theorem nil_mem_separatedWithin (O : Set InfiniteLattice.AmbientSpace) : [] ∈ separatedWithin O := ⟨SeparatedTuples.SepTuple.nil.2, by simp⟩
def emptyList : separatedAll := SeparatedTuples.SepTuple.nil
def evalOrZero {A : Set FnList} (φ : A → ℝ) (X : FnList) : ℝ := open Classical in if hX : X ∈ A then φ ⟨X, hX⟩ else 0
end Ambient  end YangMills.Construction.ReflectionPositivity.AxisMirror  end  section  open Matrix Set  namespace YangMills.Construction.SeparatedTuplesR4  open TorusMetric
theorem norm_le_euclidNormVec (v : Fin 4 → ℝ) : ‖v‖ ≤ euclidNormVec v := TestFunctions.Periodized.norm_le_euclidean v
theorem setDistR4_pos_of_disjoint {A B : Set (Fin 4 → ℝ)} (hA : IsCompact A) (hB : IsClosed B) (h : Disjoint A B) : 0 < TestFunctions.setDistR4 A B := by obtain ⟨δ, hδ, hdisj⟩ := h.exists_thickenings hA hB; refine (ENNReal.ofReal_pos.2 hδ).trans_le (le_iInf₂ fun a ha => le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_); by_contra hlt; rw [not_le] at hlt; exact Set.disjoint_left.1 hdisj (Metric.mem_thickening_iff.2 ⟨a, ha, (show dist b a < δ by rw [dist_comm, dist_eq_norm]; exact (norm_le_euclidNormVec _).trans_lt hlt)⟩) (Metric.self_subset_thickening hδ B hb)
theorem iInf_setDistR4_pos {n : ℕ} {A : Fin n → Set (Fin 4 → ℝ)} (hc : ∀ i, IsCompact (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) : 0 < ⨅ i, ⨅ j, ⨅ _ : i ≠ j, TestFunctions.setDistR4 (A i) (A j) := by let d (p : {p : Fin n × Fin n // p.1 ≠ p.2}) := TestFunctions.setDistR4 (A p.1.1) (A p.1.2); have h : 0 < Finset.univ.inf d := (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun p _ => setDistR4_pos_of_disjoint (hc p.1.1) (hc p.1.2).isClosed (hd p.2); exact h.trans_le (le_iInf fun i => le_iInf fun j => le_iInf fun hij => Finset.inf_le (f := d) (Finset.mem_univ ⟨(i, j), hij⟩))
open InfiniteLattice Metric Filter Topology
/-- A finite disjoint family of compact supports has a common positive collar. -/ theorem exists_disjoint_cthickenings {n : ℕ} {A : Fin n → Set AmbientSpace} (hc : ∀ i, IsCompact (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) : ∃ r > 0, Pairwise fun i j => Disjoint (cthickening r (A i)) (cthickening r (A j)) := by
  obtain ⟨r, hr, hs⟩ := (eventually_mem_nhdsWithin.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → Disjoint (cthickening r (A i)) (cthickening r (A j)) by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_; obtain ⟨r, hr, hs⟩ := (hd hij).exists_cthickenings (hc i) (hc j).isClosed; filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    exact hs.mono (cthickening_mono hδ.2.le _) (cthickening_mono hδ.2.le _))).exists; exact ⟨r, hr, fun ⦃i j⦄ => hs i j⟩
noncomputable def SeparatedInBalls {n : ℕ} (A : Fin n → Set AmbientSpace) (R d : ℝ) : Prop := (∀ l, ∃ x, A l ⊆ TestFunctions.closedBallR4 x R) ∧ Pairwise fun k l => ENNReal.ofReal d ≤ TestFunctions.setDistR4 (A k) (A l)
theorem SeparatedInBalls.mono {n : ℕ} {A B : Fin n → Set AmbientSpace} {R d : ℝ} (h : SeparatedInBalls A R d) (hs : ∀ i, B i ⊆ A i) : SeparatedInBalls B R d := by exact ⟨fun i => (by obtain ⟨x, hx⟩ := h.1 i; exact ⟨x, (hs i).trans hx⟩), fun i j hne => (h.2 hne).trans (le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf₂_le_of_le x (hs i hx) (iInf₂_le y (hs j hy)))⟩
theorem exists_separatedInBalls {q : ℕ} {A : Fin q → Set AmbientSpace} (hc : ∀ l, IsCompact (A l)) (hd : Pairwise fun k l => Disjoint (A k) (A l)) : ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ SeparatedInBalls A R d := by obtain ⟨C, hC⟩ := (isCompact_iUnion hc).isBounded.exists_norm_le; obtain ⟨d, -, hd₀, hd₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 (iInf_setDistR4_pos hc hd); refine ⟨2 * |C| + 1, d, by positivity, ENNReal.ofReal_pos.1 hd₀, fun i => ⟨0, fun x hx => ?_⟩, ?_⟩; · { change TorusMetric.euclidNormVec (x - 0) ≤ _; rw [sub_zero]; linarith [((hC x (Set.mem_iUnion.2 ⟨i, hx⟩)).trans (le_abs_self C)), Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm x] }; · { simpa only [Pairwise, le_iInf_iff] using hd₁.le }
end YangMills.Construction.SeparatedTuplesR4  end  section  open scoped ENNReal Topology  open Set YangMills.Construction.TorusMetric  namespace YangMills.Construction.LimitSpaces.AmbientMetric
theorem euclidNormVec_zero : euclidNormVec 0 = 0 := by simp [euclidNormVec]
variable {F : (Fin 4 → ℝ) → ℝ}
theorem partialDerivR4_eq_fderiv (hF : ContDiff ℝ 1 F) (i : Fin 4) (y : Fin 4 → ℝ) : TestFunctions.partialDerivR4 i F y = fderiv ℝ F y (Pi.single i 1) := ((hF.differentiable one_ne_zero) y).lineDeriv_eq_fderiv
