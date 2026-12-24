import YangMills.Gibbs.Reflection.CrossingWeightExpansionHolds
import YangMills.Foundations.Analysis.CyclicTraceBounds
import YangMills.Foundations.Analysis.LatticeSums
import YangMills.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof
noncomputable section
open MeasureTheory

namespace YangMills.Construction.ChessboardTori
section
open ReflectionPositivity.CrossingWeight (EntryLabelSequence wordMonomial wordCoeff)

/-- The same crossing expansion as for reflection positivity, including
the constant term in the Wilson action on each edge. -/
def poissonWeight (D : ChessboardSetup) (γ : EntryLabelSequence) : ℝ := Real.exp (-D.β) * wordCoeff D.β γ

namespace TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
def transferKernel (ξ ξ' : T.EdgeField) : ℂ :=
  ∫ V, ∏ e : T.PositiveTransverseEdge, boltzmannFactor D (T.axialHolonomy ξ ξ' V e) ∂T.siteHaar
abbrev WordIndex : Type := T.PositiveTransverseEdge → EntryLabelSequence
def indexMonomial (α : T.WordIndex) (ξ : T.EdgeField) : ℂ := ∏ e : T.PositiveTransverseEdge, wordMonomial (α e) (ξ e)
def indexWeight (α : T.WordIndex) : ℝ := ∏ e : T.PositiveTransverseEdge, poissonWeight D (α e)
theorem indexWeight_nonneg (α : T.WordIndex) : 0 ≤ T.indexWeight α := Finset.prod_nonneg fun e _ =>
    mul_nonneg (Real.exp_pos (-D.β)).le (ReflectionPositivity.CrossingWeight.wordCoeff_nonneg D.beta_pos.le (α e))
def gaugeAct (V : T.SiteField) (ξ : T.EdgeField) : T.EdgeField := fun e => V e.1.source * ξ e * (V e.1.target)⁻¹
def averagedMonomial (α : T.WordIndex) (ξ : T.EdgeField) : ℂ := ∫ V, T.indexMonomial α (T.gaugeAct V ξ) ∂T.siteHaar
def normalizedMonomial (α : T.WordIndex) (ξ : T.EdgeField) : ℂ :=
  (Real.sqrt (T.indexWeight α) : ℂ) * T.averagedMonomial α ξ
def slabFirst (η : T.SlabConfig) : T.EdgeField :=
  η.1 ⟨0, by have := T.two_le_ratioNat; omega⟩
def slabLast (η : T.SlabConfig) : T.EdgeField :=
  η.1 ⟨T.ratioNat - 1, by have := T.two_le_ratioNat; omega⟩
def slabKernelMatrix (Φ : T.SlabConfig → ℂ) (α α' : T.WordIndex) : ℂ :=
  ∫ η, T.normalizedMonomial α (T.slabFirst η) * Φ η * starRingEnd ℂ (T.normalizedMonomial α' (T.slabLast η)) ∂T.slabHaar
end TransferSetup
end

open YangMills.Construction.SquareSummable
noncomputable def SlabCount.scale (j : ℕ) (hj : 1 ≤ j) (m : SlabCount) : SlabCount :=
  ⟨j * (m : ℕ), by have := m.2; nlinarith⟩
theorem SlabCount.even_scale (j : ℕ) (hj : 1 ≤ j) {m : SlabCount} (hm : Even (m : ℕ)) :
    Even ((SlabCount.scale j hj m : SlabCount) : ℕ) := hm.mul_left j
namespace TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
noncomputable def slabKernels (m : SlabCount) (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) :
    Fin (m : ℕ) → T.WordIndex → T.WordIndex → ℂ := fun k => T.slabKernelMatrix (Φ (((k : ℕ) : ZMod (m : ℕ))))
end TransferSetup
def CyclicTraceFormula.Statement : Prop :=
  ∀ (D : ChessboardSetup) (T : TransferSetup D) (m : SlabCount) (hm : Even (m : ℕ)),
      (∀ Φ : T.SlabConfig → ℂ, T.IsBoundedMeasurable Φ →
        T.alternatingSlabIntegral m hm Φ = (‖T.alternatingSlabIntegral m hm Φ‖ : ℂ) ∧
        T.alternatingSlabIntegral m hm (T.reflectConj Φ) = T.alternatingSlabIntegral m hm Φ) ∧
      (∀ Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ, (∀ k, T.IsBoundedMeasurable (Φ k)) → ‖T.slabProductIntegral m Φ‖ ≤
          ∏ k : ZMod (m : ℕ), (T.alternatingSlabIntegral m hm (Φ k)).re ^ (1 / ((m : ℕ) : ℝ))) ∧
      (∀ Φ : T.SlabConfig → ℂ, T.IsBoundedMeasurable Φ → ∀ (j : ℕ) (hj : 1 ≤ j),
        (T.alternatingSlabIntegral (SlabCount.scale j hj m) (SlabCount.even_scale j hj hm) Φ).im = 0 ∧
        0 ≤ (T.alternatingSlabIntegral (SlabCount.scale j hj m) (SlabCount.even_scale j hj hm) Φ).re ∧
        (T.alternatingSlabIntegral (SlabCount.scale j hj m)
          (SlabCount.even_scale j hj hm) Φ).re ≤ (T.alternatingSlabIntegral m hm Φ).re ^ j)
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori.KernelExpansion
open TransferSetup
open ReflectionPositivity.CrossingWeight (EntryLabelSequence wordMonomial)
noncomputable def wordSeriesTerm (D : ChessboardSetup) (u u' : Conventions.StandingParameters.gaugeGroup)
    (γ : EntryLabelSequence) : ℂ := (poissonWeight D γ : ℂ) * starRingEnd ℂ (wordMonomial γ u) * wordMonomial γ u'
noncomputable def indexSeriesTerm {D : ChessboardSetup} (T : TransferSetup D) (x y : T.EdgeField)
    (α : T.WordIndex) : ℂ := (T.indexWeight α : ℂ) * starRingEnd ℂ (T.indexMonomial α x) * T.indexMonomial α y
def Bounds {D : ChessboardSetup} (T : TransferSetup D) : Prop := (∀ α : T.WordIndex,
    Continuous (T.normalizedMonomial α)) ∧ ∀ x y : T.EdgeField, HasSum (fun α : T.WordIndex =>
    starRingEnd ℂ (T.normalizedMonomial α x) * T.normalizedMonomial α y) (T.transferKernel x y) ∧
    ∀ α, ‖starRingEnd ℂ (T.normalizedMonomial α x) * T.normalizedMonomial α y‖ ≤ T.indexWeight α
def Statement : Prop := ∀ (D : ChessboardSetup) (T : TransferSetup D), Bounds T
end YangMills.Construction.ChessboardTori.KernelExpansion
noncomputable section
namespace YangMills.Construction.ChessboardTori.CyclicTraceFormula
open SquareSummable TransferSetup
section BoundedIntegrals
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem integrable_of_norm_le [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {h : X → E} (hm : Measurable h)
    (C : ℝ) (hb : ∀ x, ‖h x‖ ≤ C) : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
/-- A summable majorant works both before and after averaging. -/
theorem integrate_series [IsProbabilityMeasure μ] {ι : Type*} [Countable ι]
    {f : ι → X → ℂ} (hm : ∀ i, Measurable (f i)) {W : ι → ℝ} (hs : Summable W) (hb : ∀ i x, ‖f i x‖ ≤ W i) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) ∧ ∀ i, ‖∫ x, f i x ∂μ‖ ≤ W i := by
  have hi (i) : Integrable (f i) μ := integrable_of_norm_le (hm i) _ (hb i)
  have hle (i) : (∫ x, ‖f i x‖ ∂μ) ≤ W i := by simpa using integral_mono (hi i).norm (integrable_const (W i)) (hb i)
  exact ⟨hasSum_integral_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hs),
    fun i => (norm_integral_le_integral_norm _).trans (hle i)⟩
end BoundedIntegrals
variable {D : ChessboardSetup} (T : TransferSetup D)
theorem measurable_slabFirst : Measurable T.slabFirst := (measurable_pi_apply _).comp measurable_fst
theorem measurable_slabLast : Measurable T.slabLast := (measurable_pi_apply _).comp measurable_fst
def edgeWeight (T : TransferSetup D) (ξ ξ' : T.EdgeField) (V : T.SiteField) : ℂ :=
  ∏ b : T.PositiveTransverseEdge, boltzmannFactor D (T.axialHolonomy ξ ξ' V b)
theorem continuous_edgeWeight :
    Continuous fun p : T.EdgeField × T.EdgeField × T.SiteField => edgeWeight T p.1 p.2.1 p.2.2 := by
  refine continuous_finsetProd _ fun b _ => (continuous_boltzmannFactor (D := D)).comp ?_
  unfold axialHolonomy; fun_prop
abbrev ExpansionBounds : Prop := KernelExpansion.Bounds T
variable {T}
theorem ExpansionBounds.measurable (hK : ExpansionBounds T) (α : T.WordIndex) :
    Measurable (T.normalizedMonomial α) := (hK.1 α).measurable
theorem slabFirst_slabReverse (η : T.SlabConfig) : T.slabFirst (T.slabReverse η) = T.slabLast η := by
  simp only [slabFirst, slabLast, slabReverse]; exact congrArg η.1 (Fin.ext (by simp only [Fin.val_rev]))
theorem slabLast_slabReverse (η : T.SlabConfig) : T.slabLast (T.slabReverse η) = T.slabFirst η := by
  rw [← slabFirst_slabReverse, T.slabReverse_involutive η]
theorem adjointKernel_slabKernelMatrix (hRev : T.SlabReversalProperties) (Φ : T.SlabConfig → ℂ) :
    adjointKernel (T.slabKernelMatrix Φ) = T.slabKernelMatrix (T.reflectConj Φ) := by
  obtain ⟨hinv, hmp, -⟩ := hRev
  have he : MeasurableEmbedding T.slabReverse :=
    (MeasurableEquiv.ofInvolutive _ hinv hmp.measurable).measurableEmbedding
  funext α α'; simp only [adjointKernel, slabKernelMatrix]
  rw [← integral_conj, ← hmp.integral_comp he (fun η =>
    T.normalizedMonomial α (T.slabFirst η) * T.reflectConj Φ η *
      starRingEnd ℂ (T.normalizedMonomial α' (T.slabLast η)))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [slabFirst_slabReverse, slabLast_slabReverse, reflectConj, hinv η, map_mul, Complex.conj_conj]; ring
-- Cyclic Indices
open scoped Fin.CommRing in
theorem finEquiv_apply (m : SlabCount) (k : Fin (m : ℕ)) :
    (ZMod.finEquiv (m : ℕ)).toEquiv k = ((k : ℕ) : ZMod (m : ℕ)) :=
  (congrArg (ZMod.finEquiv _) (Fin.cast_val_eq_self k)).symm.trans (map_natCast (ZMod.finEquiv (m : ℕ)) k.val)
theorem hasSum_cyclicTraceTerm {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (m : SlabCount)
    (M : ZMod (m : ℕ) → 𝔸 → 𝔸 → ℂ) {z : ℂ} (h : HasSum (fun α : ZMod (m : ℕ) → 𝔸 => ∏ k, M k (α k) (α (k + 1))) z) :
    HasSum (cyclicTraceTerm (fun k : Fin (m : ℕ) => M (((k : ℕ) : ZMod (m : ℕ))))) z := by
  let e := (ZMod.finEquiv (m : ℕ)).toEquiv
  let E : (Fin (m : ℕ) → 𝔸) ≃ (ZMod (m : ℕ) → 𝔸) := e.arrowCongr (Equiv.refl 𝔸)
  refine (E.hasSum_iff.mpr h).congr_fun fun β => ?_
  change cyclicTraceTerm _ β = ∏ k, M k (E β k) (E β (k+1))
  symm; rw [cyclicTraceTerm, ← e.prod_comp]; refine Finset.prod_congr rfl fun k _ => ?_
  have h : e.symm (e k + 1) = finRotate (m : ℕ) k := by
    apply e.injective; rw [e.apply_symm_apply, finRotate_apply]
    change ZMod.finEquiv _ k + 1 = ZMod.finEquiv _ (k + 1); rw [map_add, map_one]
  simp only [E, Equiv.arrowCongr_apply, Function.comp, Equiv.coe_refl, id, e.symm_apply_apply, h]
  rw [show e k = ((k : ℕ) : ZMod (m : ℕ)) from finEquiv_apply m k]
section SlabVariables
variable (T) (m : SlabCount)
def periodIntegrand (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ)
    (p : (ZMod (m : ℕ) → T.SlabConfig) × (ZMod (m : ℕ) → T.SiteField)) : ℂ :=
  ∏ k, (Φ k (p.1 k) * edgeWeight T (T.slabLast (p.1 (k - 1))) (T.slabFirst (p.1 k)) (p.2 k))
theorem measurable_periodIntegrand {Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ}
    (hΦ : ∀ k, Measurable (Φ k)) : Measurable (periodIntegrand T m Φ) := by
  unfold periodIntegrand; refine Finset.measurable_fun_prod _ fun k _ => ?_
  refine ((hΦ k).comp ((measurable_pi_apply k).comp measurable_fst)).mul ?_
  unfold edgeWeight; refine Finset.measurable_fun_prod _ fun b _ => ?_
  refine (continuous_boltzmannFactor (D := D)).measurable.comp ?_
  unfold axialHolonomy slabLast slabFirst; fun_prop
variable {T m}
theorem slabProductIntegral_eq_integral_transferKernel {Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ}
    (hΦ : ∀ k, Measurable (Φ k)) {C : ZMod (m : ℕ) → ℝ} (hC : ∀ k η, ‖Φ k η‖ ≤ C k) :
    T.slabProductIntegral m Φ = ∫ ζ, ∏ k, (Φ k (ζ k) * T.transferKernel (T.slabLast (ζ (k - 1)))
    (T.slabFirst (ζ k))) ∂(Measure.pi fun _ : ZMod (m : ℕ) => T.slabHaar) := by
  have hdec := T.measurePreserving_slabDecomposition m
  have hmeas := measurable_periodIntegrand T m hΦ
  have h1 : T.slabProductIntegral m Φ = ∫ p, periodIntegrand T m Φ p
      ∂(Measure.map (T.slabDecomposition m) (T.torusPeriods m).haarMeasure) := by
    rw [integral_map hdec.measurable.aemeasurable hmeas.aestronglyMeasurable]
    unfold slabProductIntegral periodIntegrand
    have hlast : (((T.ratioNat - 1 : ℕ) : ℤ) + 1) = (T.ratioNat : ℤ) := by
      have := T.two_le_ratioNat; omega
    refine integral_congr_ae (ae_of_all _ fun U => Finset.prod_congr rfl fun k _ => ?_)
    simp only [slabDecomposition, edgeWeight, slabLast, slabFirst, slabRestriction, hlast,
      Nat.cast_zero, zero_add, ← T.slabSliceIndex_succ_zero, sub_add_cancel]
  rw [h1, hdec.map_eq, integral_prod]
  swap
  · obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_edgeWeight T).continuousOn
    refine integrable_of_norm_le hmeas (∏ k, C k * M) fun p => ?_; rw [periodIntegrand, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_; rw [norm_mul]
    have h := hM (T.slabLast (p.1 (k - 1)), T.slabFirst (p.1 k), p.2 k) (Set.mem_univ _)
    exact mul_le_mul (hC k (p.1 k)) h (norm_nonneg _) ((norm_nonneg _).trans (hC k (p.1 k)))
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have h2 := integral_fintype_prod_eq_prod (E := fun _ : ZMod (m : ℕ) => T.SiteField) (μ := fun _ => T.siteHaar) (fun
    (k : ZMod (m : ℕ)) (w : T.SiteField) => Φ k (ζ k) * edgeWeight T (T.slabLast (ζ (k - 1))) (T.slabFirst (ζ k)) w)
  simp only [periodIntegrand]; refine h2.symm ▸ Finset.prod_congr rfl fun k _ => ?_
  rw [integral_const_mul]; rfl
end SlabVariables
section KernelSeries
theorem summable_indexWeight (T : TransferSetup D) : Summable T.indexWeight :=
  LatticeProductSums.summable_coordinate_product (fun _ : T.PositiveTransverseEdge => poissonWeight D)
    fun _ => (ReflectionPositivity.CrossingWeight.hasSum_wordCoeff D.beta_pos.le).summable.mul_left (Real.exp (-D.β))

variable {m : SlabCount}
def expansionSummand (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) (α : ZMod (m : ℕ) → T.WordIndex)
    (ζ : ZMod (m : ℕ) → T.SlabConfig) : ℂ :=
  ∏ k, (Φ k (ζ k) * (starRingEnd ℂ (T.normalizedMonomial (α k) (T.slabLast (ζ (k - 1)))) *
    T.normalizedMonomial (α k) (T.slabFirst (ζ k))))
theorem hasSum_expansionSummand (hK : ExpansionBounds T)
    (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) (ζ : ZMod (m : ℕ) → T.SlabConfig) : HasSum (fun α => expansionSummand Φ α ζ)
      (∏ k, Φ k (ζ k) * T.transferKernel (T.slabLast (ζ (k - 1))) (T.slabFirst (ζ k))) := by
  set g : ZMod (m : ℕ) → T.WordIndex → ℂ := fun k a => Φ k (ζ k) *
    (starRingEnd ℂ (T.normalizedMonomial a (T.slabLast (ζ (k - 1)))) *
      T.normalizedMonomial a (T.slabFirst (ζ k))) with hg
  have hs (k) : HasSum (g k) (Φ k (ζ k) * T.transferKernel (T.slabLast (ζ (k - 1)))
    (T.slabFirst (ζ k))) := ((hK.2 _ _).1).mul_left _
  simpa only [fun k => (hs k).tsum_eq] using!
    (LatticeProductSums.hasSum_pi_prod_fintype g (fun k => (hs k).summable.norm)).2
theorem measurable_expansionSummand (hK : ExpansionBounds T) {Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ}
    (hΦ : ∀ k, Measurable (Φ k)) (α : ZMod (m : ℕ) → T.WordIndex) : Measurable (expansionSummand Φ α) := by
  unfold expansionSummand; refine Finset.measurable_fun_prod _ fun k _ => ?_
  have hpi (i : ZMod (m : ℕ)) : Measurable fun ζ : ZMod (m : ℕ) → T.SlabConfig => ζ i := measurable_pi_apply i
  have hlast := (hK.measurable (α k)).comp ((measurable_slabLast T).comp (hpi (k - 1)))
  have hfirst := (hK.measurable (α k)).comp ((measurable_slabFirst T).comp (hpi k))
  exact ((hΦ k).comp (hpi k)).mul ((Complex.continuous_conj.measurable.comp hlast).mul hfirst)
theorem integral_expansionSummand (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) (α : ZMod (m : ℕ) → T.WordIndex) :
    ∫ ζ, expansionSummand Φ α ζ ∂(Measure.pi fun _ : ZMod (m : ℕ) => T.slabHaar) =
      ∏ k, T.slabKernelMatrix (Φ k) (α k) (α (k + 1)) := by
  have h1 (ζ) : expansionSummand Φ α ζ = ∏ k, (T.normalizedMonomial (α k) (T.slabFirst (ζ k)) *
      Φ k (ζ k) * starRingEnd ℂ (T.normalizedMonomial (α (k + 1)) (T.slabLast (ζ k)))) := by
    have h2 : ∏ k, starRingEnd ℂ (T.normalizedMonomial (α k) (T.slabLast (ζ (k - 1)))) =
        ∏ k, starRingEnd ℂ (T.normalizedMonomial (α (k + 1)) (T.slabLast (ζ k))) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod (m : ℕ)))
        (fun k => starRingEnd ℂ (T.normalizedMonomial (α k) (T.slabLast (ζ (k - 1)))))]
      simp
    simp only [expansionSummand, Finset.prod_mul_distrib]; rw [h2]; ring
  simp only [h1]
  exact integral_fintype_prod_eq_prod (E := fun _ : ZMod (m : ℕ) => T.SlabConfig) (μ := fun _ => T.slabHaar)
    (fun (k : ZMod (m : ℕ)) (η : T.SlabConfig) => T.normalizedMonomial (α k) (T.slabFirst η) *
    Φ k η * starRingEnd ℂ (T.normalizedMonomial (α (k + 1)) (T.slabLast η)))
theorem hasSum_slabProductIntegral (hK : ExpansionBounds T) {Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ}
    (hΦ : ∀ k, T.IsBoundedMeasurable (Φ k)) : HasSum (fun α : ZMod (m : ℕ) → T.WordIndex =>
    ∏ k, T.slabKernelMatrix (Φ k) (α k) (α (k + 1))) (T.slabProductIntegral m Φ) := by
  have hm (k) : Measurable (Φ k) := (hΦ k).1
  choose C hC using fun k => (hΦ k).2
  have hW := LatticeProductSums.summable_coordinate_product
    (fun k α => C k * T.indexWeight α) (fun _ => (summable_indexWeight T).mul_left _)
  obtain ⟨h, -⟩ := integrate_series (μ := Measure.pi fun _ : ZMod (m : ℕ) => T.slabHaar)
    (measurable_expansionSummand hK hm) hW (fun α ζ => by
      rw [expansionSummand, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_; rw [norm_mul]
      exact mul_le_mul (hC k _) ((hK.2 _ _).2 (α k)) (norm_nonneg _) ((norm_nonneg _).trans (hC k (ζ k))))
  simp only [integral_expansionSummand] at h; rw [slabProductIntegral_eq_integral_transferKernel hm hC]
  have he : (fun ζ : ZMod (m : ℕ) → T.SlabConfig => ∏ k, (Φ k (ζ k) * T.transferKernel
      (T.slabLast (ζ (k - 1))) (T.slabFirst (ζ k)))) = fun ζ => ∑' α, expansionSummand Φ α ζ :=
    funext fun ζ => (hasSum_expansionSummand hK Φ ζ).tsum_eq.symm
  simpa only [he] using h
end KernelSeries
theorem statement_holds (hExp : ChessboardTori.KernelExpansion.Statement)
    (hHaar : Matrices.ComplexMatrix2.HaarInvarianceProperties) (hTrace : CyclicTraceProductBounds) :
    CyclicTraceFormula.Statement := fun D T => by
  have hK : ExpansionBounds T := hExp D T
  have hRev := T.slabReversalProperties hHaar.2
  have hrevb (Φ : T.SlabConfig → ℂ) (hΦ : T.IsBoundedMeasurable Φ) :
      T.IsBoundedMeasurable (T.reflectConj Φ) := hRev.2.2 Φ hΦ
  have hform (m : SlabCount) (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) (hΦ : ∀ k, T.IsBoundedMeasurable (Φ k)) :
      HasSum (cyclicTraceTerm (T.slabKernels m Φ)) (T.slabProductIntegral m Φ) :=
    hasSum_cyclicTraceTerm m (fun k => T.slabKernelMatrix (Φ k)) (hasSum_slabProductIntegral hK hΦ)
  have halt (m : SlabCount) (hm : Even (m : ℕ)) (Φ : T.SlabConfig → ℂ) (hΦ : T.IsBoundedMeasurable Φ) : HasSum
    (cyclicTraceTerm (alternatingKernels (T.slabKernelMatrix Φ) (m : ℕ))) (T.alternatingSlabIntegral m hm Φ) := by
    have hb (k : ZMod (m : ℕ)) : T.IsBoundedMeasurable (if Even k.val then Φ else T.reflectConj Φ) := by
      split_ifs
      · exact hΦ
      · exact hrevb Φ hΦ
    have h := hform m _ hb
    have hfac : T.slabKernels m (fun k => if Even k.val then Φ else T.reflectConj Φ) =
        alternatingKernels (T.slabKernelMatrix Φ) (m : ℕ) := funext fun k => by
      simp only [slabKernels, alternatingKernels, ZMod.val_natCast_of_lt k.2]; split_ifs with h
      · rfl
      · exact (adjointKernel_slabKernelMatrix hRev Φ).symm
    rwa [hfac] at h
  intro m hm; obtain ⟨halternating, hproduct⟩ := hTrace T.WordIndex (m : ℕ) m.2 hm
  have hbound Φ hΦ := halternating _ _ (halt m hm Φ hΦ)
  refine ⟨fun Φ hΦ => ⟨(hbound Φ hΦ).1, ?_⟩, fun Φ hΦ => ?_, fun Φ hΦ j hj => ?_⟩
  · apply (hbound Φ hΦ).2.1
    rw [adjointKernel_slabKernelMatrix hRev Φ]; exact halt m hm _ (hrevb Φ hΦ)
  · rw [← (ZMod.finEquiv (m : ℕ)).toEquiv.prod_comp (fun k : ZMod (m : ℕ) =>
      (T.alternatingSlabIntegral m hm (Φ k)).re ^ (1 / ((m : ℕ) : ℝ)))]
    simp only [finEquiv_apply]
    exact hproduct (T.slabKernels m Φ) _ (fun k => T.alternatingSlabIntegral m hm (Φ (k.val : ZMod (m : ℕ))))
      (hform m Φ hΦ) (fun k => halt m hm _ (hΦ _))
  · exact (hbound Φ hΦ).2.2 j hj _ (halt (SlabCount.scale j hj m) (SlabCount.even_scale j hj hm) Φ hΦ)
end YangMills.Construction.ChessboardTori.CyclicTraceFormula
end
