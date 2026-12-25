import Solution.Gibbs.Reflection.CrossingWeightExpansionHolds  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof  set_option autoImplicit false
section  open MeasureTheory  namespace YangMills.Construction.ChessboardTori  section  open ReflectionPositivity.CrossingWeight (Word wordMonomial wordCoeff)
/-- The same crossing expansion as for reflection positivity, including the constant term in the Wilson action on each edge. -/ noncomputable def poissonWeight {n : ℕ} (β : ℝ) (γ : Word n) : ℝ := Real.exp (-β) * wordCoeff β γ
end  open YangMills.Construction.SquareSummable
noncomputable def SlabCount.scale (j : ℕ) (hj : 1 ≤ j) (m : SlabCount) : SlabCount := ⟨j * (m : ℕ), by have := m.2; nlinarith⟩
theorem SlabCount.even_scale (j : ℕ) (hj : 1 ≤ j) {m : SlabCount} (hm : Even (m : ℕ)) : Even ((SlabCount.scale j hj m : SlabCount) : ℕ) := hm.mul_left j
end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori.KernelExpansion  open ReflectionPositivity.CrossingWeight (Entries Word wordMonomial)
noncomputable def wordSeriesTerm {n : ℕ} {G : Type} [TopologicalSpace G] [Entries G n] (β : ℝ) (u u' : G) (γ : Word n) : ℂ := (poissonWeight β γ : ℂ) * starRingEnd ℂ (wordMonomial γ u) * wordMonomial γ u'
end YangMills.Construction.ChessboardTori.KernelExpansion  namespace YangMills.Construction.ChessboardTori.CyclicTraceFormula  open SquareSummable  section BoundedIntegrals  variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem integrable_of_norm_le [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {h : X → E} (hm : Measurable h) (C : ℝ) (hb : ∀ x, ‖h x‖ ≤ C) : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
/-- A summable majorant works both before and after averaging. -/ theorem integrate_series [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] {f : ι → X → ℂ} (hm : ∀ i, Measurable (f i)) {W : ι → ℝ} (hs : Summable W) (hb : ∀ i x, ‖f i x‖ ≤ W i) : HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) ∧ ∀ i, ‖∫ x, f i x ∂μ‖ ≤ W i := by have hi (i) : Integrable (f i) μ := integrable_of_norm_le (hm i) _ (hb i); have hle (i) : (∫ x, ‖f i x‖ ∂μ) ≤ W i := (by simpa using integral_mono (hi i).norm (integrable_const (W i)) (hb i)); exact ⟨hasSum_integral_of_summable_integral_norm hi (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hs), fun i => (norm_integral_le_integral_norm _).trans (hle i)⟩
end BoundedIntegrals  variable {D : ChessboardSetup} (T : TransferSetup D)  variable {T}
-- Cyclic Indices
open scoped Fin.CommRing in
theorem finEquiv_apply (m : SlabCount) (k : Fin (m : ℕ)) : (ZMod.finEquiv (m : ℕ)).toEquiv k = ((k : ℕ) : ZMod (m : ℕ)) := (congrArg (ZMod.finEquiv _) (Fin.cast_val_eq_self k)).symm.trans (map_natCast (ZMod.finEquiv (m : ℕ)) k.val)
theorem hasSum_cyclicTraceTerm {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (m : SlabCount) (M : ZMod (m : ℕ) → 𝔸 → 𝔸 → ℂ) {z : ℂ} (h : HasSum (fun α : ZMod (m : ℕ) → 𝔸 => ∏ k, M k (α k) (α (k + 1))) z) : HasSum (cyclicTraceTerm (fun k : Fin (m : ℕ) => M (((k : ℕ) : ZMod (m : ℕ))))) z := by
  let e := (ZMod.finEquiv (m : ℕ)).toEquiv; let E : (Fin (m : ℕ) → 𝔸) ≃ (ZMod (m : ℕ) → 𝔸) := e.arrowCongr (Equiv.refl 𝔸); refine (E.hasSum_iff.mpr h).congr_fun fun β => show cyclicTraceTerm _ β = ∏ k, M k (E β k) (E β (k+1)) from ?_
  symm; rw [cyclicTraceTerm, ← e.prod_comp]; refine Finset.prod_congr rfl fun k _ => ?_
  have rotate : e k + 1 = e (finRotate (m : ℕ) k) := by rw [finRotate_apply]; change ZMod.finEquiv _ k + 1 = ZMod.finEquiv _ (k + 1); rw [map_add, map_one]
  simp only [E, Equiv.arrowCongr_apply, Function.comp, Equiv.coe_refl, id, rotate, e.symm_apply_apply]
  rw [show e k = ((k : ℕ) : ZMod (m : ℕ)) from finEquiv_apply m k]
end YangMills.Construction.ChessboardTori.CyclicTraceFormula  namespace YangMills.Construction.ChessboardTori.KernelExpansion  open YangMills.Construction.Conventions
open ReflectionPositivity.CrossingWeight in
theorem wordSeriesTerm_hasSum {n : ℕ} {G : Type} [TopologicalSpace G] [Entries G n] {β : ℝ} (hb : 0 ≤ β) (u u' : G) : HasSum (wordSeriesTerm β u u') ((Real.exp (-β) : ℂ) * weightAt β (u',u)) := by exact ((hasSum_wordSummand hb (u',u)).mul_left (Real.exp (-β) : ℂ)).congr_fun fun γ => by simp only [wordSeriesTerm, wordSummand, poissonWeight, Complex.ofReal_mul]; ring
-- Index
-- Expansion
-- Kernel
