import YangMills.Response.Bounds.CumulantOfMomentsUnderAShiftProof
import YangMills.Response.Bounds.AGapAmongFinitelyManyPointsProof
import YangMills.Foundations.Analysis.CompositionAtAPoint
import YangMills.Response.Correlations.WeightedLaplaceTransform
import YangMills.Gibbs.Fields.StandingDataAndSigns
import YangMills.Continuum.CumulantsMomentsAndCentredMoments
noncomputable section
namespace YangMills.Construction.DensityMeans
open Filter Topology
section Calculus
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {n k : ℕ} (d : Fin n → Fin k → 𝕜)
def mixedPartial (f : (Fin k → 𝕜) → 𝕜) (I : Finset (Fin n)) (τ : Fin k → 𝕜) : 𝕜 :=
  iteratedFDeriv 𝕜 I.card f τ fun j => d (I.orderEmbOfFin rfl j)
def partialAlong (f : (Fin k → 𝕜) → 𝕜) (a : Fin n) : (Fin k → 𝕜) → 𝕜 := fun τ => fderiv 𝕜 f τ (d a)
private theorem mixedPartial_of_card (f : (Fin k → 𝕜) → 𝕜) (I : Finset (Fin n)) (τ : Fin k → 𝕜) {m : ℕ} (h : I.card = m) :
    mixedPartial d f I τ = iteratedFDeriv 𝕜 m f τ fun j => d (I.orderEmbOfFin h j) := by subst h; rfl
theorem mixedPartial_empty (f : (Fin k → 𝕜) → 𝕜) (τ : Fin k → 𝕜) : mixedPartial d f ∅ τ = f τ :=
  iteratedFDeriv_zero_apply _
private theorem snoc_orderEmbOfFin_insert {a : Fin n} {U : Finset (Fin n)} (ha : ∀ b ∈ U, b < a) {c : ℕ} (h : U.card = c)
    (h' : (insert a U).card = c + 1) :
    Fin.snoc (α := fun _ => Fin n) (⇑(U.orderEmbOfFin h)) a = ⇑((insert a U).orderEmbOfFin h') := by
  refine Finset.orderEmbOfFin_unique h' (fun x => ?_) ?_
  · induction x using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.snoc_castSucc]; exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem U h i)
  · cases c with
    | zero => exact Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
    | succ c =>
      rw [← Fin.insertNth_last']
      exact Fin.strictMono_insertNth_last (U.orderEmbOfFin h).strictMono a (ha _ (Finset.orderEmbOfFin_mem U h _))
theorem mixedPartial_insert {f : (Fin k → 𝕜) → 𝕜} {a : Fin n} {U : Finset (Fin n)} (ha : ∀ b ∈ U, b < a)
    {τ : Fin k → 𝕜} (hf : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) f τ) :
    mixedPartial d f (insert a U) τ = mixedPartial d (partialAlong d f a) U τ := by
  have hc : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h)
  rw [mixedPartial_of_card d f _ τ hc, iteratedFDeriv_succ_apply_right, ← snoc_orderEmbOfFin_insert ha rfl hc]
  have hat : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) (fderiv 𝕜 f) τ := hf.fderiv_right (by push_cast; exact le_rfl)
  let ev : ((Fin k → 𝕜) →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 (d a)
  have e := ev.iteratedFDeriv_comp_left hat (i := U.card) le_rfl
  have e' : iteratedFDeriv 𝕜 U.card (partialAlong d f a) τ =
      ev.compContinuousMultilinearMap (iteratedFDeriv 𝕜 U.card (fderiv 𝕜 f) τ) := e
  rw [mixedPartial, e']
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, ev,
    ContinuousLinearMap.apply_apply, Fin.snoc_last]
  refine congrArg (fun v => iteratedFDeriv 𝕜 U.card (fderiv 𝕜 f) τ v (d a)) (funext fun j => ?_)
  simp [Fin.init, Fin.snoc_castSucc]
theorem mixedPartial_congr {f g : (Fin k → 𝕜) → 𝕜} {τ : Fin k → 𝕜} (h : f =ᶠ[𝓝 τ] g) (U : Finset (Fin n)) :
    mixedPartial d f U τ = mixedPartial d g U τ := by
  rw [mixedPartial, (h.iteratedFDeriv 𝕜 U.card).eq_of_nhds]; rfl
private theorem contDiffAt_partialAlong {f : (Fin k → 𝕜) → 𝕜} {a : Fin n} {τ : Fin k → 𝕜} {m : ℕ}
    (hf : ContDiffAt 𝕜 ((m + 1 : ℕ) : WithTop ℕ∞) f τ) : ContDiffAt 𝕜 (m : WithTop ℕ∞) (partialAlong d f a) τ :=
  (hf.fderiv_right (by push_cast; exact le_rfl)).clm_apply contDiffAt_const
private theorem mixedPartial_add {f g : (Fin k → 𝕜) → 𝕜} {U : Finset (Fin n)} {τ : Fin k → 𝕜}
    (hf : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ) (hg : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ) :
    mixedPartial d (fun x => f x + g x) U τ = mixedPartial d f U τ + mixedPartial d g U τ := by
  exact congrArg (fun T => T (fun j => d (U.orderEmbOfFin rfl j))) (iteratedFDeriv_add_apply (i := U.card) hf hg)
theorem eventually_differentiableAt {f : (Fin k → 𝕜) → 𝕜} {τ : Fin k → 𝕜} {m : ℕ}
    (hf : ContDiffAt 𝕜 ((m + 1 : ℕ) : WithTop ℕ∞) f τ) : ∀ᶠ x in 𝓝 τ, DifferentiableAt 𝕜 f x := by
  have h1 : ContDiffAt 𝕜 (1 : WithTop ℕ∞) f τ := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  filter_upwards [h1.eventually (by simp)] with x hx using hx.differentiableAt (by simp)
theorem mixedPartial_mul (U : Finset (Fin n)) : ∀ (f g : (Fin k → 𝕜) → 𝕜) (τ : Fin k → 𝕜),
    ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ → ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ →
    mixedPartial d (fun x => f x * g x) U τ = ∑ T ∈ U.powerset, mixedPartial d f T τ * mixedPartial d g (U \ T) τ := by
  induction U using Finset.induction_on_max with
  | empty => intro f g τ _ _; simp [mixedPartial_empty]
  | insert a U ha ih =>
    intro f g τ hf hg; have haU : a ∉ U := fun h => lt_irrefl a (ha a h)
    rw [(Finset.card_insert_of_notMem haU : (insert a U).card = U.card + 1)] at hf hg
    have hf0 : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) f τ := hf.of_le (by exact_mod_cast Nat.le_succ _)
    have hg0 : ContDiffAt 𝕜 (U.card : WithTop ℕ∞) g τ := hg.of_le (by exact_mod_cast Nat.le_succ _)
    have hfa := contDiffAt_partialAlong d (a := a) hf
    have hga := contDiffAt_partialAlong d (a := a) hg
    rw [mixedPartial_insert d ha (hf.mul hg)]
    have hev : partialAlong d (fun x => f x * g x) a =ᶠ[𝓝 τ]
        fun x => partialAlong d f a x * g x + f x * partialAlong d g a x := by
      filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with x h1 h2
      simp only [partialAlong]; rw [fderiv_fun_mul h1 h2]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
    rw [mixedPartial_congr d hev, mixedPartial_add d (hfa.mul hg0) (hf0.mul hga), ih _ _ _ hfa hg0, ih _ _ _ hf0 hga,
      Finset.sum_powerset_insert haU]
    rw [add_comm]; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.insert_sdiff_of_notMem _ (Finset.notMem_of_mem_powerset_of_notMem hT haU),
        mixedPartial_insert d (fun b hb => ha b (Finset.mem_sdiff.1 hb).1)
          (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card (show U \ T ⊆ U from Finset.sdiff_subset))))]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have ht := Finset.mem_powerset.1 hT
      rw [mixedPartial_insert d (fun b hb => ha b (ht hb))
        (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card ht))),
        Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem haU]
theorem iteratedFDeriv_eq_mixedPartial_univ (f : (Fin k → 𝕜) → 𝕜) (x : Fin k → 𝕜) :
    iteratedFDeriv 𝕜 n f x d = mixedPartial d f Finset.univ x := by
  rw [mixedPartial_of_card d f Finset.univ x (Finset.card_fin n)]
  suffices e : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id by simp only [e, id]
  exact (Finset.orderEmbOfFin_unique (Finset.card_fin n) (f := id) (by simp) strictMono_id).symm

/-- If the first derivatives satisfy df = f dg, the higher derivatives satisfy
the moment-cumulant recursion. Insert the largest index last to keep the
canonical ordering of mixed partials. -/
theorem mixedPartial_log_rule {f g : (Fin k → 𝕜) → 𝕜} {a : Fin n} {U : Finset (Fin n)}
    (ha : ∀ b ∈ U, b < a) {τ : Fin k → 𝕜} (hf : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) f τ)
    (hg : ContDiffAt 𝕜 ((U.card + 1 : ℕ) : WithTop ℕ∞) g τ)
    (hd : ∀ᶠ x in 𝓝 τ, fderiv 𝕜 f x (d a) = fderiv 𝕜 g x (d a) * f x) : mixedPartial d f (insert a U) τ =
      ∑ V ∈ U.powerset, mixedPartial d g (insert a V) τ * mixedPartial d f (U \ V) τ := by
  have he : partialAlong d f a =ᶠ[𝓝 τ] fun z => partialAlong d g a z * f z := hd
  rw [mixedPartial_insert d ha hf, mixedPartial_congr d he, mixedPartial_mul d U _ _ τ
    (contDiffAt_partialAlong d hg) (hf.of_le (by exact_mod_cast Nat.le_succ _))]
  refine Finset.sum_congr rfl fun V hV => ?_
  have h := Finset.mem_powerset.mp hV
  rw [mixedPartial_insert d (fun b hb => ha b (h hb))
    (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card h)))]
end Calculus
end YangMills.Construction.DensityMeans

namespace YangMills.Construction.Cumulants.MomentCumulantFormulas
open MeasureTheory Set
open YangMills.Construction.SetPartition YangMills.Construction.Probability
variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} in
theorem finsetMoment_eq_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Fin n → Ω → ℝ)
    (J : Finset (Fin n)) : finsetMoment μ y J = ((∫ ω, ∏ l ∈ J, y l ω ∂μ : ℝ) : ℂ) := by
  unfold finsetMoment; split_ifs with hJ
  · subst hJ; simp
  · exact integral_complex_ofReal
section Formulas
variable {Ω : Type} [MeasurableSpace Ω]
open LaplaceTransform DensityMeans
/-- Each mixed derivative inserts one coordinate into the Laplace weight.
At zero this gives the corresponding product moment. -/
private theorem mixedPartial_laplace_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℕ} {X : Fin q → Ω → ℂ} {C : Fin q → ℝ} (hm : ∀ p, Measurable (X p)) (hb : ∀ p ω, ‖X p ω‖ ≤ C p)
    (S : Finset (Fin q)) : ∀ Z : Ω → ℂ, Measurable Z → (∃ D, ∀ ω, ‖Z ω‖ ≤ D) →
    mixedPartial (fun i => Pi.single i 1) (finiteWeightedLaplace μ X Z) S 0 = ∫ ω, Z ω * ∏ i ∈ S, X i ω ∂μ := by
  induction S using Finset.induction_on_max with
  | empty => intro Z _ _; simp [mixedPartial_empty, finiteWeightedLaplace]
  | insert a S ha ih =>
    rintro Z hZ ⟨D, hD⟩
    have hd : partialAlong (fun i => Pi.single i 1) (finiteWeightedLaplace μ X Z) a =
        finiteWeightedLaplace μ X (fun ω => Z ω * X a ω) := funext fun z => by
      rw [partialAlong, (hasFDerivAt_finiteWeightedLaplace (ν := μ) hm hb hZ hD z).fderiv]
      simp [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite]
    have hZa (ω) : ‖Z ω * X a ω‖ ≤ D * C a := by
      rw [norm_mul]; exact mul_le_mul (hD ω) (hb a ω) (norm_nonneg _) ((norm_nonneg _).trans (hD ω))
    rw [mixedPartial_insert _ ha (contDiff_finiteWeightedLaplace (ν := μ) hm hb (S.card + 1) Z hZ ⟨D, hD⟩).contDiffAt,
      hd, ih (fun ω => Z ω * X a ω) (hZ.mul (hm a)) ⟨D * C a, hZa⟩]
    simp only [Finset.prod_insert (show a ∉ S from fun h => lt_irrefl _ (ha a h)), mul_assoc]

open OrderedPartitionRecursion Filter Topology in
/-- The logarithmic definition agrees with the real moment polynomial.
From here on we can use the same inversion and shift laws as for Gaussian moments. -/
theorem mixedCumulant_eq_joint (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (hq : 1 ≤ q) (x : Fin q → Ω → ℝ)
    (hx : ∀ i, IsBoundedRealRV (x i)) : mixedCumulant μ x = (MomentLaw.jointCumulant μ x : ℂ) := by
  classical
  let d (i : Fin q) := (Pi.single i (1 : ℂ) : Fin q → ℂ); let M := MomentLaw.blockMoment μ x
  have h0 : M ∅ = 1 := by simp [M, MomentLaw.blockMoment]
  let X (i : Fin q) (ω) := (x i ω : ℂ)
  choose C hC using fun i => (hx i).bounded
  have hm (i) : Measurable (X i) := Complex.measurable_ofReal.comp (hx i).measurable
  have hb (i ω) : ‖X i ω‖ ≤ C i := by simpa [X] using hC i ω
  let F := finiteWeightedLaplace μ X (fun _ => 1)
  have h1 : ∃ D : ℝ, ∀ _ : Ω, ‖(1 : ℂ)‖ ≤ D := ⟨1, fun _ => by simp⟩
  have hF (B : Finset (Fin q)) : mixedPartial d F B 0 = (M B : ℂ) := by
    unfold M MomentLaw.blockMoment; rw [← integral_complex_ofReal]
    simpa [d, F, X, Complex.ofReal_prod] using mixedPartial_laplace_zero μ hm hb B (fun _ => 1) measurable_const h1
  have he : momentGeneratingFunction μ x = F := funext fun z => by
    simp only [F, X, finiteWeightedLaplace, one_mul, Complex.exp_eq_exp_ℂ, momentGeneratingFunction]
  have hs : F 0 ∈ Complex.slitPlane := by simp [F, finiteWeightedLaplace]
  have hS : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  let a := Finset.univ.max' hS; let P (B : Finset (Fin q)) := ∀ b ∈ B, b < a
  have hU : P (Finset.univ.erase a) := fun b hb =>
    lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.1 hb).2) (Finset.mem_erase.1 hb).1
  rw [mixedCumulant, he, iteratedFDeriv_eq_mixedPartial_univ (d := d),
    MomentLaw.jointCumulant_eq_partitionCumulant, ← Finset.insert_erase (Finset.mem_univ a)]
  refine convolution_unique P (fun B => mixedPartial d (fun z => Complex.log (F z)) (insert a B) 0)
    (fun B => (partitionCumulant M (insert a B) : ℂ)) (fun B => (M B : ℂ)) (by rw [h0, Complex.ofReal_one]) ?_ hU
  intro B hB
  rw [Finset.filter_true_of_mem (show ∀ A ∈ B.powerset, P A from
    fun A hA b hb => hB b (Finset.mem_powerset.mp hA hb))]
  have hf : ContDiffAt ℂ ((B.card + 1 : ℕ) : WithTop ℕ∞) F 0 :=
    (contDiff_finiteWeightedLaplace (ν := μ) hm hb (B.card + 1) (fun _ => 1) measurable_const h1).contDiffAt
  have hg := (Complex.contDiffAt_log hs).comp 0 hf
  have rule := mixedPartial_log_rule d (g := fun z => Complex.log (F z)) (a := a) (U := B) hB hf hg (by
    filter_upwards [eventually_differentiableAt hf,
      hf.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)] with z hz hz'
    rw [(hz.hasFDerivAt.clog hz').fderiv, _root_.smul_apply, smul_eq_mul]
    field_simp [Complex.slitPlane_ne_zero hz'])
  simp only [hF] at rule; refine rule.symm.trans ?_
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal
    (moment_eq_sum_partitionCumulant_insert M h0 (z := a) (X := B) (fun h => lt_irrefl a (hB a h)))

private theorem finsetCumulant_eq_joint (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) {B : Finset (Fin q)} (hB : B.Nonempty) :
    finsetCumulant μ x B = (jointCumulant (fun f : Ω → ℝ => ∫ ω, f ω ∂μ) B x : ℂ) := by
  rw [finsetCumulant, mixedCumulant_eq_joint μ (Finset.card_pos.mpr hB)
    (restrictTuple x B) (fun j => hx (B.orderEmbOfFin rfl j))]
  apply congrArg Complex.ofReal
  simpa only [Finset.map_orderEmbOfFin_univ] using!
    (SetIndexedCumulants.jointCumulant_map (fun f : Ω → ℝ => ∫ ω, f ω ∂μ) (B.orderEmbOfFin rfl).toEmbedding x).symm

theorem finsetCumulant_singleton (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i,
    IsBoundedRealRV (x i)) (l : Fin q) : finsetCumulant μ x {l} = complexExpectation μ fun ω => (x l ω : ℂ) := by
  rw [finsetCumulant_eq_joint μ x hx (Finset.singleton_nonempty l), ScaledMeanBounds.jointCumulant_singleton,
    complexExpectation, integral_complex_ofReal]

open OrderedPartitionRecursion in
theorem moment_eq_sum_mixedCumulants (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (x : Fin q → Ω → ℝ)
    (hx : ∀ i, IsBoundedRealRV (x i)) : (complexExpectation μ fun ω => ((∏ l, x l ω : ℝ) : ℂ)) =
    ∑ π : PartitionsFin q, ∏ J ∈ π.parts, finsetCumulant μ x J := by
  let M (B : Finset (Fin q)) := ∫ ω, ∏ i ∈ B, x i ω ∂μ
  rw [complexExpectation, integral_complex_ofReal]; change (M Finset.univ : ℂ) = _
  rw [sum_partitionProducts M (by simp [M]), Complex.ofReal_sum]; refine Finset.sum_congr rfl fun π _ => ?_
  rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun J hJ => ?_
  rw [finsetCumulant_eq_joint μ x hx (π.nonempty_of_mem_parts hJ), partitionCumulant,
    ← sum_finpartition_eq_sum_setPartitions J (fun P => signedFactorial (P.card - 1) * ∏ D ∈ P, M D)]
  rfl

private theorem bounded_shiftTuple {q : ℕ} {x : Fin q → Ω → ℝ} (hx : ∀ i, IsBoundedRealRV (x i))
    (c : Fin q → ℝ) (i : Fin q) : IsBoundedRealRV (shiftTuple x c i) := by
  simpa only [sub_neg_eq_add] using! (hx i).sub_const (-c i)

theorem mixedCumulant_shiftTuple (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : Fin n → Ω → ℝ)
    (hy : ∀ i, IsBoundedRealRV (y i)) (c : Fin n → ℝ) : mixedCumulant μ (shiftTuple y c) = mixedCumulant μ y := by
  rw [mixedCumulant_eq_joint μ (by omega) (shiftTuple y c) (bounded_shiftTuple hy c),
    mixedCumulant_eq_joint μ (by omega) y hy]
  exact congrArg Complex.ofReal (MomentLaw.jointCumulant_add_const (μ := μ) hn y c fun a D =>
    (IsBoundedRealRV.finset_prod D (X := shiftTuple y a) fun i _ => bounded_shiftTuple hy a i).integrable μ)
theorem finsetCumulant_shiftTuple (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) (J : Finset (Fin q))
    (c : Fin q → ℝ) (hJ : 2 ≤ J.card) : finsetCumulant μ (shiftTuple x c) J = finsetCumulant μ x J :=
  mixedCumulant_shiftTuple μ hJ (restrictTuple x J) (fun _ => hx _) fun a => c (J.orderEmbOfFin rfl a)
theorem centredMoment_eq_sum_mixedCumulants (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℕ} (x : Fin q → Ω → ℝ) (hx : ∀ i, IsBoundedRealRV (x i)) :
    (complexExpectation μ fun ω => ∏ l, ((x l ω : ℂ) - complexExpectation μ fun ω' => (x l ω' : ℂ))) =
    ∑ π ∈ singletonFree q, ∏ J ∈ π.parts, finsetCumulant μ x J := by
  let c := fun l => -(∫ ω, x l ω ∂μ)
  have hy := bounded_shiftTuple hx c
  have h := moment_eq_sum_mixedCumulants μ (shiftTuple x c) hy
  simp only [complexExpectation, integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_prod] at h ⊢
  simp only [sub_eq_add_neg]; refine h.trans ?_; rw [singletonFree, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_; split_ifs with hπ
  · exact Finset.prod_congr rfl fun B hB => finsetCumulant_shiftTuple μ x hx B c (by
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB); have := hπ B hB
      omega)
  · push_neg at hπ
    obtain ⟨B, hB, h1⟩ := hπ; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine Finset.prod_eq_zero hB ?_
    rw [finsetCumulant_singleton μ _ hy, complexExpectation, integral_complex_ofReal,
      show shiftTuple x c i = (fun ω => x i ω + c i) from rfl,
      integral_add ((hx i).integrable μ) (integrable_const _)]
    simp [c]
end Formulas
theorem cumulantMomentRelations : CumulantMomentRelations := by
  intro Ω _ μ _ q x hx
  refine ⟨finsetCumulant_singleton μ x hx, finsetCumulant_shiftTuple μ x hx,
    fun n y c hn hy => mixedCumulant_shiftTuple μ hn y hy c, moment_eq_sum_mixedCumulants μ x hx,
    centredMoment_eq_sum_mixedCumulants μ x hx, fun hq => ?_⟩
  rw [mixedCumulant_eq_joint μ hq x hx]
  simp only [MomentLaw.jointCumulant, blockCount, finsetMoment_eq_integral, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
end YangMills.Construction.Cumulants.MomentCumulantFormulas
end
