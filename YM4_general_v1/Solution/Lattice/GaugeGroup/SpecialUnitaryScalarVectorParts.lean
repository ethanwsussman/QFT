import Solution.Lattice.Coordinates.PeriodicLattices  import Solution.Lattice.GaugeGroup.SpecialUnitaryTwo  set_option autoImplicit false
section  universe u  noncomputable section  namespace YangMills.Construction.Conventions
def IsAdmissibleBlockingFactor (L : ℕ) : Prop := Odd L ∧ 13 ≤ L
theorem IsAdmissibleBlockingFactor.two_le {L : ℕ} (h : IsAdmissibleBlockingFactor L) : 2 ≤ L := (by decide : 2 ≤ 13).trans h.2
theorem IsAdmissibleBlockingFactor.pos {L : ℕ} (h : IsAdmissibleBlockingFactor L) : 0 < L := (by decide : 0 < 2).trans_le h.two_le
structure StandingParameters where
  L : ℕ
  isAdmissible : IsAdmissibleBlockingFactor L
  K : ℕ+
  m : ℕ+
namespace StandingParameters
abbrev gaugeGroup : Submonoid Matrices.ComplexMatrix2 := Matrices.ComplexMatrix2.specialUnitary
abbrev Torus (p : StandingParameters) : Type := PeriodicLattice.FourTorus p.L p.m
end StandingParameters  end YangMills.Construction.Conventions  end  end  namespace YangMills.Construction.PeriodicLattice
def LevelBondOrientationDichotomy : Prop := ∀ L m K : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → 0 < K → ∀ j : ℕ, j ≤ K → ∀ b : BondAtLevel L m K j, Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented
theorem levelBondOrientationDichotomy_holds : LevelBondOrientationDichotomy := by intro L m K hL hm _ j hj b; have := hL.2; exact Bond.xor_positive_opposite (by omega) (by unfold levelDepth; omega) b
end YangMills.Construction.PeriodicLattice  noncomputable section  namespace YangMills.Construction.OneLoop
def pauliX : Matrices.ComplexMatrix2 := !![0, 1; 1, 0]
def pauliY : Matrices.ComplexMatrix2 := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrices.ComplexMatrix2 := !![1, 0; 0, -1]
end YangMills.Construction.OneLoop  end  section  open Set  namespace YangMills.Construction.OneLoop
noncomputable def pauliCoordinateEquiv : Matrices.ComplexMatrix2.traceless ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![((X : Matrices.ComplexMatrix2) 0 1 + (X : Matrices.ComplexMatrix2) 1 0) / 2, ((X : Matrices.ComplexMatrix2) 1 0 - (X : Matrices.ComplexMatrix2) 0 1) / (2 * Complex.I), (X : Matrices.ComplexMatrix2) 0 0]
  map_add' X Y := funext fun a => by fin_cases a <;> simp <;> ring
  map_smul' c X := funext fun a => by fin_cases a <;> simp <;> ring
  invFun z := ⟨z 0 • pauliX + z 1 • pauliY + z 2 • pauliZ, by exact show Matrix.trace _ = 0 by simp [pauliX, pauliY, pauliZ, Matrix.trace_fin_two]⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j => by
    have h₁₁ : X.val 1 1 = -X.val 0 0 := eq_neg_of_add_eq_zero_right (by simpa only [Matrix.trace_fin_two] using (show Matrix.trace X.val = 0 from X.2))
    fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ,h₁₁] <;> field_simp <;> ring
  right_inv z := funext fun a => by fin_cases a <;> simp [pauliX, pauliY, pauliZ] <;> field_simp <;> ring
end YangMills.Construction.OneLoop  end  namespace YangMills.Construction.Matrices.ComplexMatrix2
noncomputable def pauliFamily : Fin 3 → ComplexMatrix2 := ![OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ]
theorem pauliFamily_apply : pauliFamily 0 = !![0, 1; 1, 0] ∧ pauliFamily 1 = !![0, -Complex.I; Complex.I, 0] ∧ pauliFamily 2 = !![1, 0; 0, -1] := ⟨rfl, rfl, rfl⟩
theorem sum_smul_pauliFamily (x : Fin 3 → ℂ) : ∑ γ, x γ • pauliFamily γ = !![x 2, x 0 - Complex.I * x 1; x 0 + Complex.I * x 1, -x 2] := Matrix.ext (by simp [Fin.forall_fin_two, Fin.sum_univ_three, pauliFamily, OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ, sub_eq_add_neg, mul_comm] <;> (repeat' apply And.intro) <;> ring)
theorem coe_symm_pauliCoordinateEquiv (x : Fin 3 → ℂ) : (OneLoop.pauliCoordinateEquiv.symm x : ComplexMatrix2) = ∑ a, x a • pauliFamily a := by rw [Fin.sum_univ_three]; rfl
theorem halfTrace_mul_pauliSums (x y : Fin 3 → ℂ) : halfTrace ((∑ a, x a • pauliFamily a) * ∑ a, y a • pauliFamily a) = ∑ a, x a * y a := by rw [sum_smul_pauliFamily, sum_smul_pauliFamily, Fin.sum_univ_three]; simp [halfTrace, fullTrace, Matrix.trace_fin_two]; linear_combination (-(x 1 * y 1)) * Complex.I_sq
theorem existsUnique_traceless_eq_sum_pauliFamily {A : ComplexMatrix2} (hA : A ∈ traceless) : ∃! x : Fin 3 → ℂ, A = ∑ γ, x γ • pauliFamily γ := by let X : traceless := ⟨A, hA⟩; simp only [← coe_symm_pauliCoordinateEquiv]; exact ⟨OneLoop.pauliCoordinateEquiv X, congrArg Subtype.val (OneLoop.pauliCoordinateEquiv.symm_apply_apply X).symm, fun y hy => (by apply OneLoop.pauliCoordinateEquiv.symm.injective; rw [LinearEquiv.symm_apply_apply]; exact Subtype.ext hy.symm)⟩
