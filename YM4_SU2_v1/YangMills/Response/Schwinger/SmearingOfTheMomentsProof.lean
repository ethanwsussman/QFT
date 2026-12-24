import YangMills.Response.Schwinger.ExpansionTranslationsContinuityAndSmearingOfTheInsertionValueProof
open Filter Topology MeasureTheory
open scoped Pointwise
namespace YangMills.Construction
noncomputable section
namespace EuclideanFunctionals.Smearing
alias mem_C1c_iff := _root_.YangMills.Construction.EuclideanFunctionals.Moments.mem_C1c_iff_contDiff
theorem actFn_transl_eq_comp (y : R4) (h : R4 → ℂ) :
    (EuclidMotion.transl y).actFn h = h ∘ Homeomorph.subRight y := funext fun x => by
  simpa using EuclidMotion.actFn_transl y h x
theorem mem_supp_actFn_transl (y : R4) (h : R4 → ℂ) (x : R4) :
    x ∈ supp ((EuclidMotion.transl y).actFn h) ↔ x - y ∈ supp h := by
  rw [Moments.supp_eq_tsupport, Moments.supp_eq_tsupport, actFn_transl_eq_comp, tsupport_comp_eq_preimage]; rfl
section Convergence
theorem tendstoUniformly_comp_sub {V : Type*} [MetricSpace V] {u : R4 → V} (hu : UniformContinuous u) {ys : ℕ → R4}
    {y : R4} (hy : Tendsto ys atTop (𝓝 y)) : TendstoUniformly (fun j x => u (x - ys j)) (fun x => u (x - y)) atTop := by
  have h : UniformContinuous₂ (fun y x : R4 => u (x - y)) := hu.comp (uniformContinuous_sub.comp uniformContinuous_swap)
  exact fun s hs => hy.eventually (h.tendstoUniformly (x := y) s hs)
variable {h : R4 → ℂ}
theorem tendstoC1_actFn_transl (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) {ys : ℕ → R4}
    {y : R4} (hy : Tendsto ys atTop (𝓝 y)) : TendstoC1 (fun j => (EuclidMotion.transl (ys j)).actFn h)
      ((EuclidMotion.transl y).actFn h) := by
  have e (w : R4) : (EuclidMotion.transl w).actFn h = fun x => h (x - w) := funext (EuclidMotion.actFn_transl w h)
  simp only [e]
  refine ⟨tendstoUniformly_comp_sub (hc.uniformContinuous_of_continuous hh.continuous) hy, fun m => ?_⟩
  simp only [fderiv_comp_sub]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single m 1 : R4)).uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_comp_sub ((hc.fderiv ℝ).uniformContinuous_of_continuous (hh.continuous_fderiv one_ne_zero)) hy)
end Convergence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (e : E →L[ℝ] R4)

/-- Integrate a family of translates. The two instances are translations
in all four dimensions and in the time-space plane. -/
def conv (b : E → ℂ) (h : R4 → ℂ) (x : R4) : ℂ := ∫ y, b y * h (x - e y) ∂μ

section OneSlot
omit [FiniteDimensional ℝ E]
def testsIn (A : Set R4) : Set (R4 → ℂ) := {u | u ∈ C1c ℂ ∧ supp u ⊆ A}
variable {A : Set R4} {L : (R4 → ℂ) → ℂ} {b : E → ℂ} {h : R4 → ℂ}
omit [MeasurableSpace E] [BorelSpace E] in
theorem actFn_transl_mem_testsIn (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) {z : E} (hz : z ∈ tsupport b) :
    (EuclidMotion.transl (e z)).actFn h ∈ testsIn A :=
  ⟨MotionProofs.actFn_mem_C1c (EuclidMotion.transl (e z)) hh, fun x hx =>
    hA (Set.mem_add.2 ⟨x - e z, (mem_supp_actFn_transl _ _ _).1 hx, e z, ⟨z, hz, rfl⟩, by simp⟩)⟩
open scoped BoundedContinuousFunction
private theorem continuous_translates {W : Type} [NormedAddCommGroup W] {u : R4 → W}
    (hu : Continuous u) (hc : HasCompactSupport u) : ∃ T : R4 → R4 →ᵇ W, Continuous T ∧ ∀ y x, T y x = u (x - y) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hu
  let T (y : R4) : R4 →ᵇ W := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => u (x - y)) (hu.comp (continuous_id.sub (continuous_const (y := y)))) C fun x => hC (x - y)
  refine ⟨T, continuous_iff_seqContinuous.mpr fun ys y hy => ?_, fun _ _ => rfl⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformly_comp_sub (hc.uniformContinuous_of_continuous hu) hy)

private abbrev TestData := ℂ × (R4 →ᵇ ℂ) × (R4 →ᵇ (R4 →L[ℝ] ℂ))

private def Compatible (K : Set R4) (q : TestData) : Prop := (∀ x ∉ K, q.2.1 x = 0) ∧ ∀ x, HasFDerivAt q.2.1 (q.2.2 x) x

private theorem Compatible.test {K : Set R4} {q : TestData} (hq : Compatible K q)
    (hK : IsCompact K) (hs : K ⊆ A) : ⇑q.2.1 ∈ testsIn A := by
  have hsub : tsupport q.2.1 ⊆ K := by
    refine closure_minimal (@fun x hx => ?_) hK.isClosed; by_contra hn; exact hx (hq.1 x hn)
  refine ⟨(mem_C1c_iff _).2 ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub⟩, ?_⟩
  · refine contDiff_one_iff_fderiv.2 ⟨fun x => (hq.2 x).differentiableAt, ?_⟩
    rw [show fderiv ℝ q.2.1 = ⇑q.2.2 from funext fun x => (hq.2 x).fderiv]; exact q.2.2.continuous
  · rw [Moments.supp_eq_tsupport]; exact hsub.trans hs

/-- The graph records a functional, its input and the derivative of that input. -/
private def testGraph {K : Set R4} (hK : IsCompact K) (hs : K ⊆ A) (hl : ∀ u v,
    u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v) : Submodule ℂ TestData := by
  refine Submodule.ofLinearComb {q : TestData | Compatible K q ∧ L q.2.1 = q.1} ?_ ?_
  · exact ⟨(L 0, 0, 0), ⟨fun _ _ => rfl, fun x => hasFDerivAt_const 0 x⟩, rfl⟩
  · rintro q ⟨hq, hq'⟩ r ⟨hr, hr'⟩ a b
    refine ⟨⟨fun x hx => ?_, fun x => ((hq.2 x).const_smul a).add ((hr.2 x).const_smul b)⟩, ?_⟩
    · change a • q.2.1 x + b • r.2.1 x = 0; rw [hq.1 x hx, hr.1 x hx, smul_zero, smul_zero, add_zero]
    · change L (a • ⇑q.2.1 + b • ⇑r.2.1) = a * q.1 + b * r.1
      rw [hl _ _ (hq.test hK hs) (hr.test hK hs), hq', hr']

private theorem testGraph_closed {K : Set R4} (hK : IsCompact K) (hs : K ⊆ A)
    (hl : ∀ u v, u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v)
    (hc : ∀ (g : R4 → ℂ) (gs : ℕ → R4 → ℂ), g ∈ testsIn A → (∀ j : ℕ, gs j ∈ testsIn A) → TendstoC1 gs g →
      Tendsto (fun j => L (gs j)) atTop (𝓝 (L g))) :
    IsClosed (testGraph hK hs hl : Set TestData) := IsSeqClosed.isClosed fun q r hq ht => by
  change ∀ n, Compatible K (q n) ∧ L (q n).2.1 = (q n).1 at hq
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.fst_nhds
  have hv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.snd_nhds
  have hr : Compatible K r := by
    refine ⟨fun x hx => ?_, hasFDerivAt_of_tendstoUniformly hv (fun n => (hq n).1.2) hu.tendsto_at⟩
    exact tendsto_nhds_unique (hu.tendsto_at x) (tendsto_const_nhds.congr fun n => ((hq n).1.1 x hx).symm)
  refine ⟨hr, tendsto_nhds_unique
    (hc r.2.1 (fun n => (q n).2.1) (hr.test hK hs) (fun n => (hq n).1.test hK hs) ⟨hu, fun i => ?_⟩)
    (ht.fst_nhds.congr fun n => (hq n).2.symm)⟩
  simp only [fun n x => ((hq n).1.2 x).fderiv, fun x => (hr.2 x).fderiv]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1 : R4)).uniformContinuous.comp_tendstoUniformly hv

omit [NormedSpace ℝ E] in
private theorem integral_smul_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [CompleteSpace V] {G : E → V} (hb : Continuous b) (hbc : HasCompactSupport b) (hg : ContinuousOn G (tsupport b))
    (Q : Submodule ℂ V) (hQ : IsClosed (Q : Set V)) (hG : ∀ z ∈ tsupport b, G z ∈ Q) : (∫ z, b z • G z ∂μ) ∈
    Q ∧ ∀ T : V →L[ℂ] ℂ, Integrable (fun z => b z * T (G z)) μ ∧ T (∫ z, b z • G z ∂μ) = ∫ z, b z * T (G z) ∂μ := by
  have hrestr : IntegrableOn (fun z => b z • G z) (tsupport b) μ :=
    (hb.continuousOn.smul hg).integrableOn_compact hbc.isCompact
  have hi : Integrable (fun z => b z • G z) μ := by
    refine hrestr.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have : IsScalarTower ℝ ℂ V := Real.isScalarTower
  let U := Q.restrictScalars ℝ
  have : CompleteSpace U := hQ.isComplete.completeSpace_coe; refine ⟨?_, fun T => ?_⟩
  · let H (z : E) : U := ⟨b z • G z, by
      by_cases hz : z ∈ tsupport b
      · exact Q.smul_mem _ (hG z hz)
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
        exact U.zero_mem⟩
    have eI : (∫ z, b z • G z ∂μ) = (∫ z, H z ∂μ).1 := U.subtypeₗᵢ.integral_comp_comm H
    exact eI.symm ▸ (∫ z, H z ∂μ).2
  · rw [show (fun z => b z * T (G z)) = fun z => T (b z • G z) by simp only [map_smul, smul_eq_mul]]
    exact ⟨T.integrable_comp hi, (T.integral_comp_comm hi).symm⟩

/-- Integrate the graph of the functional along the translates. Closedness
keeps the derivative and the functional value attached to the convolution. -/
theorem conv_and_integral
    (hL₁ : ∀ u v, u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v)
    (hL₂ : ∀ (g : R4 → ℂ) (gs : ℕ → R4 → ℂ), g ∈ testsIn A → (∀ j, gs j ∈ testsIn A) → TendstoC1 gs g →
      Tendsto (fun j => L (gs j)) atTop (𝓝 (L g)))
    (hb : Continuous b) (hbc : HasCompactSupport b) (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) :
    Smearing.conv μ e b h ∈ testsIn A ∧ Integrable (fun z => b z * L ((EuclidMotion.transl (e z)).actFn h)) μ ∧
    L (Smearing.conv μ e b h) = ∫ z : E, b z * L ((EuclidMotion.transl (e z)).actFn h) ∂μ := by
  obtain ⟨hh₁, hc⟩ := (mem_C1c_iff h).1 hh
  have hK : IsCompact (supp h + e '' tsupport b) := by
    rw [Moments.supp_eq_tsupport]; exact hc.isCompact.add (hbc.isCompact.image e.continuous)
  obtain ⟨u, hu, eu⟩ := continuous_translates hh₁.continuous hc
  obtain ⟨v, hv, ev⟩ := continuous_translates (hh₁.continuous_fderiv one_ne_zero) (hc.fderiv ℝ)
  let G (z : E) : TestData := (L ((EuclidMotion.transl (e z)).actFn h), u (e z), v (e z))
  have hL : ContinuousOn (fun z : E => L ((EuclidMotion.transl (e z)).actFn h)) (tsupport b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro zs z hz; have hy := ((e.continuous.comp continuous_subtypeVal).tendsto z).comp hz
    exact hL₂ _ _ (actFn_transl_mem_testsIn e hh hA z.2)
      (fun j => actFn_transl_mem_testsIn e hh hA (zs j).2) (tendstoC1_actFn_transl hh₁ hc hy)
  have hg : ContinuousOn G (tsupport b) := hL.prodMk ((hu.prodMk hv).comp e.continuous).continuousOn
  let Q := testGraph hK hA hL₁
  have hG (z : E) (hz : z ∈ tsupport b) : G z ∈ Q := by
    have ht : ⇑(u (e z)) = (EuclidMotion.transl (e z)).actFn h :=
      funext fun x => (eu (e z) x).trans (EuclidMotion.actFn_transl _ _ _).symm
    change Compatible (supp h + e '' tsupport b) (G z) ∧ L (u (e z)) = (G z).1
    refine ⟨⟨fun x hx => ?_, fun x => ?_⟩, congrArg L ht⟩
    · have hm := (actFn_transl_mem_testsIn (b := b) e hh Set.Subset.rfl hz).2
      rw [Moments.supp_eq_tsupport, ← ht] at hm; exact image_eq_zero_of_notMem_tsupport (fun hx' => hx (hm hx'))
    · change HasFDerivAt (u (e z)) (v (e z) x) x; rw [funext (eu (e z)), ev]
      exact (hasFDerivAt_comp_sub (e z)).2 (hh₁.differentiable one_ne_zero _).hasFDerivAt
  obtain ⟨hm, hproj⟩ := integral_smul_mem (V := TestData) (G := G) μ hb hbc hg Q
    (testGraph_closed hK hA hL₁ hL₂) hG
  let I := ∫ z, b z • G z ∂μ
  have hI : Compatible (supp h + e '' tsupport b) I ∧ L I.2.1 = I.1 := hm
  have he : ⇑I.2.1 = Smearing.conv μ e b h := funext fun x => by
    let value : TestData →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ x).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
    refine (hproj value).2.trans ?_
    change (∫ z, b z * u (e z) x ∂μ) = ∫ z, b z * h (x - e z) ∂μ; simp only [eu]
  rw [← he, hI.2]
  let first : TestData →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ _
  exact ⟨hI.1.test hK hA, hproj first⟩

theorem conv_mem_testsIn (hb : Continuous b) (hbc : HasCompactSupport b)
    (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) : Smearing.conv μ e b h ∈ testsIn A :=
  (conv_and_integral μ e (L := fun _ => 0) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => tendsto_const_nhds) hb hbc hh hA).1
end OneSlot
section Slots
open Moments (EntriesSupportedIn MomentContinuous momentAt)
open TensorComponents (IsComplexMultilinear)
theorem tendstoC1_const (f : R4 → ℂ) : TendstoC1 (fun _ => f) f := by
  have h (g : R4 → ℂ) : TendstoUniformly (fun (_ : ℕ) => g) g atTop :=
    fun _ hs => Eventually.of_forall fun _ _ => refl_mem_uniformity hs
  exact ⟨h f, fun _ => h _⟩
variable {S : ConnFamily} {q : ℕ} {A : Fin q → Set R4}
theorem componentsSupportedIn_update {g : Fin q → R4 → ℂ} {l : Fin q}
    (hg : ∀ k, k ≠ l → g k ∈ testsIn (A k)) {u : R4 → ℂ} (hu : u ∈ testsIn (A l)) :
    EntriesSupportedIn A (Function.update g l u) := fun k => by
  open Classical in rcases Decidable.em (k = l) with rfl | hk
  · rwa [Function.update_self]
  · simpa only [Function.update_of_ne hk] using! hg k hk
omit [FiniteDimensional ℝ E] in
theorem momentAt_update_conv (hd : Pairwise fun k l => Disjoint (A k) (A l))
    (hlin : IsComplexMultilinear S) (hcont : ∀ f, EntriesSupportedIn A f → MomentContinuous S A f)
    {g : Fin q → R4 → ℂ} {l : Fin q} (hg : ∀ k, k ≠ l → g k ∈ testsIn (A k))
    {b : E → ℂ} {h : R4 → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A l) : momentAt S (Function.update g l (Smearing.conv μ e b h)) =
      ∫ z : E, b z * momentAt S
        (Function.update g l ((EuclidMotion.transl (e z)).actFn h)) ∂μ := by
  refine (conv_and_integral μ e (L := fun u => momentAt S (Function.update g l u)) ?_ ?_ hb hbc hh hA).2.2
  · intro u v hu hv a a'
    have hc {w : R4 → ℂ} (hw : w ∈ testsIn (A l)) : ComplexComponents (Function.update g l w) :=
      let h := componentsSupportedIn_update hg hw
      ⟨Nat.zero_lt_of_lt l.isLt, fun i => (h i).1, fun _ _ hij => (hd hij).mono (h _).2 (h _).2⟩
    have ht := (hlin q l a a' (Function.update g l u) v (hc hu) (by rw [Function.update_idem]; exact hc hv)).2
    simp only [Function.update_self, Function.update_idem] at ht; exact ht
  · intro g₀ gs h₀ hs hc
    refine hcont _ (componentsSupportedIn_update hg h₀) (fun j => Function.update g l (gs j))
      (fun j _ => componentsSupportedIn_update hg (hs j)) fun k => ?_
    rcases (open Classical in Decidable.em (k = l)) with rfl | hk
    · simpa only [Function.update_self] using hc
    · simp only [Function.update_of_ne hk]; exact tendstoC1_const _

/-- A one-coordinate integration rule can be applied simultaneously in
all slots. After the first variable is fixed, the remaining functional
obeys the same rule. -/
private theorem integrate_slots {F : Type} {n : ℕ} (P : Fin n → Set F) (u : Fin n → E → F) (v : Fin n → F)
    (b : Fin n → E → ℂ) (L : (Fin n → F) → ℂ) (hb : ∀ i, Continuous (b i)) (hbc : ∀ i, HasCompactSupport (b i))
    (hu : ∀ i, ∀ z ∈ tsupport (b i), u i z ∈ P i) (hv : ∀ i, v i ∈ P i)
    (hc : ContinuousOn (fun y : Fin n → E => L fun i => u i (y i)) (Set.univ.pi fun i => tsupport (b i)))
    (hstep : ∀ i w, (∀ j, j ≠ i → w j ∈ P j) → L (Function.update w i (v i)) =
        ∫ z, b i z * L (Function.update w i (u i z)) ∂μ) :
    L v = ∫ y : Fin n → E, (∏ i, b i (y i)) * L (fun i => u i (y i)) ∂(Measure.pi fun _ => μ) := by
  have : SigmaFinite μ := inferInstance
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), integral_dirac]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]; exact congrArg L (Subsingleton.elim _ _)
  | succ n ih =>
    let g (y : Fin (n + 1) → E) := (∏ i, b i (y i)) * L (fun i => u i (y i))
    have hint : Integrable g (Measure.pi fun _ => μ) := by
      have h := (continuous_finsetProd Finset.univ fun i _ =>
        (hb i).comp (continuous_apply i) :
          Continuous fun y : Fin (n+1) → E => ∏ i, b i (y i)).continuousOn.mul hc
      refine (h.integrableOn_compact (isCompact_univ_pi fun i => (hbc i).isCompact)).integrable_of_forall_notMem_eq_zero ?_
      intro y hy; obtain ⟨i, hi⟩ : ∃ i, y i ∉ tsupport (b i) := by simpa [Set.mem_pi] using hy
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (show b i (y i) = 0 from image_eq_zero_of_notMem_tsupport hi)) _
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have he (z : E) (y : Fin n → E) :
        (Fin.cons (u 0 z) (fun j => u j.succ (y j)) : Fin (n+1) → F) = fun i => u i ((Fin.cons z y : Fin (n+1) → E) i) :=
      funext fun i => by cases i using Fin.cases <;> simp
    have htail (z : E) (hz : z ∈ tsupport (b 0)) : L (Fin.cons (u 0 z) (Fin.tail v)) = ∫ y : Fin n →
      E, (∏ j, b j.succ (y j)) * L (Fin.cons (u 0 z) fun j => u j.succ (y j)) ∂(Measure.pi fun _ => μ) := by
      refine ih (Fin.tail P) (Fin.tail u) (Fin.tail v) (Fin.tail b)
        (fun w => L (Fin.cons (u 0 z) w)) (fun _ => hb _) (fun _ => hbc _) (fun _ => hu _) (fun _ => hv _) ?_ ?_
      · have hp : Continuous fun y : Fin n → E => (Fin.cons z y : Fin (n+1) → E) :=
          continuous_const.finCons continuous_id
        have hm : Set.MapsTo (fun y : Fin n → E => (Fin.cons z y : Fin (n+1) → E))
            (Set.univ.pi fun j => tsupport (b j.succ)) (Set.univ.pi fun i => tsupport (b i)) := by
          intro y hy i _
          cases i using Fin.cases with
          | zero => simpa using hz
          | succ j => simpa using hy j (Set.mem_univ _)
        exact (hc.comp hp.continuousOn hm).congr fun y _ => congrArg L (he z y)
      · intro j w hw; simp only [Fin.cons_update]
        apply hstep; intro i hi
        cases i using Fin.cases with
        | zero => simpa using hu 0 z hz
        | succ l => simpa using! hw l (fun h => hi (congrArg Fin.succ h))
    have hs := hstep 0 v (fun i _ => hv i); rw [Function.update_eq_self] at hs
    change L v = ∫ y, g y ∂(Measure.pi fun _ => μ); rw [hs, ← hμ.integral_comp' g]
    refine Eq.trans ?_ (integral_prod _ ((hμ.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint)).symm
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases hz : z ∈ tsupport (b 0)
    · rw [← Fin.cons_self_tail v, Fin.update_cons_zero, htail z hz, ← integral_const_mul]
      simp only [mul_assoc, he]
    · simp [image_eq_zero_of_notMem_tsupport hz]

theorem integrate_moments {b : Fin q → E → ℂ} {h : Fin q → R4 → ℂ} (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hlin : IsComplexMultilinear S) (hcont : ∀ f, EntriesSupportedIn A f → MomentContinuous S A f)
    (hh : ∀ i, h i ∈ C1c ℂ) (hb : ∀ i, Continuous (b i)) (hbc : ∀ i, HasCompactSupport (b i))
    (hs : ∀ i, supp (h i) + e '' tsupport (b i) ⊆ A i) :
    momentAt S (fun i => Smearing.conv μ e (b i) (h i)) = ∫ y : Fin q → E, (∏ i, b i (y i)) *
        momentAt S (fun i => (EuclidMotion.transl (e (y i))).actFn (h i)) ∂(Measure.pi fun _ => μ) := by
  have hu (i) {z} (hz : z ∈ tsupport (b i)) := actFn_transl_mem_testsIn e (hh i) (hs i) hz
  refine integrate_slots μ (fun i => testsIn (A i)) (fun i z => (EuclidMotion.transl (e z)).actFn (h i))
    (fun i => Smearing.conv μ e (b i) (h i)) b (momentAt S) hb hbc
    (fun i z hz => hu i hz) (fun i => conv_mem_testsIn μ e (hb i) (hbc i) (hh i) (hs i))
    ?_ fun i g hg => momentAt_update_conv μ e hd hlin hcont hg (hb i) (hbc i) (hh i) (hs i)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro ys y hy
  refine hcont (fun i => (EuclidMotion.transl (e (y.1 i))).actFn (h i)) (fun i => hu i (y.2 i (Set.mem_univ _)))
    (fun j i => (EuclidMotion.transl (e ((ys j).1 i))).actFn (h i))
    (fun j _ i => hu i ((ys j).2 i (Set.mem_univ _))) fun i => ?_
  have ht := (mem_C1c_iff _).1 (hh i); refine tendstoC1_actFn_transl ht.1 ht.2 ?_
  exact (e.continuous.tendsto _).comp (((continuous_apply i).tendsto _).comp
    ((continuous_subtypeVal.tendsto _).comp hy))
end Slots
end EuclideanFunctionals.Smearing
end
end YangMills.Construction

namespace YangMills.Construction.EuclideanFunctionals.InsertionForm
variable {M : SharpScale} {S : ConnFamily} {c : ℝ} {F A : FreeSep}

private theorem termMoment_tendsto (hmoments : Moments.MomentBoundsTheorem) (σ : EuclidFunctionalWithRecon M S)
    {X Y : FnList} (hc : 0 < c) (t : PairSpec c X Y) {Q : Set R4} (hQ : IsCompact Q) (hQc : Q ⊆ timeSlab c) {hs : ℕ →
    R4 → ℂ} {h : R4 → ℂ} (hhs : ∀ j, 1 ≤ j → hs j ∈ C1c ℂ ∧ supp (hs j) ⊆ Q) (hh : h ∈ C1c ℂ) (hsupp : supp h ⊆ Q)
    (hconv : TendstoC1 hs h) : Tendsto (fun j => termMoment S X Y (hs j)) atTop (𝓝 (termMoment S X Y h)) := by
  obtain ⟨b, hb, hQb⟩ := coveringTest hQ hQc
  have hB := complexFamily_componentFn hc t hb
  let K i := supp (entryFn X Y b i)
  have hK (i) : IsCompact (K i) := by
    rw [show K i = tsupport (entryFn X Y b i) from supp_eq_tsupport _]; exact ((mem_C1c_iff _).1 (hB.mem i)).2
  have hm (g) (hg : g ∈ C1c ℂ) (hs : supp g ⊆ Q) : Moments.EntriesSupportedIn K (entryFn X Y g) := fun l => by
    refine ⟨(complexFamily_componentFn hc t ⟨hg, hs.trans hQc⟩).mem l, ?_⟩
    by_cases hl : l = insertIdx X Y
    · simpa [hl, K, componentFn_insertIdx] using hs.trans hQb
    · rw [componentFn_of_ne X Y g b hl]
  have h₀ := hm h hh hsupp; simp only [termMoment]
  refine hmoments M S σ _ (by omega) _ hK hB.disjoint _ h₀
    (fun j => entryFn X Y (hs j)) (fun j hj => hm _ (hhs j hj).1 (hhs j hj).2) fun l => ?_
  by_cases hl : l = insertIdx X Y
  · simpa only [hl, componentFn_insertIdx] using hconv
  · simp only [componentFn_of_ne X Y _ 0 hl]; exact Smearing.tendstoC1_const _

theorem continuousUnderC1 (hmoments : Moments.MomentBoundsTheorem) (σ : EuclidFunctionalWithRecon M S)
    (hc : 0 < c) (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c)) :
    ContinuousUnderC1 S c F A := fun Q hQ hQc hs h hhs hh hsupp hconv => by
  simp only [insertion_eq_sum]; refine tendsto_finsetSum _ fun X hX => tendsto_finsetSum _ fun Y hY => ?_
  have hp := pairSpec_of (mem_finCombIn_iff.mp hF X hX) (mem_finCombIn_iff.mp hA Y hY)
  exact (termMoment_tendsto hmoments σ hc hp hQ hQc hhs hh hsupp hconv).const_mul _

theorem smearingFormula (hlin : LinearInInsert S c F A) (hcont : ContinuousUnderC1 S c F A) :
    SmearingFormula S c F A := fun φ k hφ hφc hk hsum => by
  let Q := supp φ + supp k
  have hQ : IsCompact Q := by
    unfold Q; rw [supp_eq_tsupport, supp_eq_tsupport]
    exact hφc.isCompact.add ((mem_C1c_iff _).1 hk).2.isCompact
  let e := ContinuousLinearMap.id ℝ R4
  have hsub : supp k + e '' tsupport φ ⊆ Q := by
    change supp k + id '' supp φ ⊆ supp φ + supp k; rw [Set.image_id, add_comm]
  obtain ⟨hmem, hi, he⟩ := Smearing.conv_and_integral volume e (L := fun g => insertion S F g A) (A := Q)
    (b := φ) (h := k) (fun u v hu hv a b => hlin a b u v ⟨hu.1, hu.2.trans hsum⟩ ⟨hv.1, hv.2.trans hsum⟩)
    (fun g gs hg hgs => hcont Q hQ hsum gs g (fun j _ => hgs j) hg.1 hg.2) hφ hφc hk hsub
  exact ⟨hmem.1, hmem.2, hi, he⟩

theorem insertionFormTheorem_holds (hmoments : Moments.MomentBoundsTheorem)
    (htensor : TensorComponents.MomentMultilinearity) (hinvariance : MomentSymmetry.ReductionHolds)
    : InsertionFormTheorem := fun M S σ c hc F hF A hA => by
  have hcont := continuousUnderC1 hmoments σ hc hF hA
  exact ⟨translationCovariance (hinvariance M S σ).2 hF hA,
    hcont, smearingFormula (linearInInsert ((htensor S).1) hc hF hA) hcont⟩
end YangMills.Construction.EuclideanFunctionals.InsertionForm
