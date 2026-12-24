import YangMills.Continuum.Tests.TaylorFormulaAtAPointOfTheDiagonalsProof
import YangMills.Continuum.Tests.SchwartzTestsAndMollifiers
open scoped ContDiff ENNReal
open MeasureTheory
namespace YangMills.Construction.TestSpaces.Elementary
variable {n : ℕ}
section Derivatives
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
open ConfigSpace.SchwartzOps in
theorem multiDeriv_zero_idx (g : PointTuple n → F) : multiDeriv (0 : MultiIdx4 n) g = g := by
  have h : indexList (0 : MultiIdx4 n) = [] := List.length_eq_zero_iff.mp (by
    rw [length_indexList]
    simp [ConfigSpace.MultiIndex.order])
  rw [multiDeriv_eq_foldr, h, List.foldr_nil]
theorem multiDeriv_zero_fun (α : MultiIdx4 n) : multiDeriv α (fun _ : PointTuple n => (0 : F)) = fun _ => 0 := by
  simpa using (multiDeriv_clm_comp (0 : F →L[ℝ] F) (g := fun _ : PointTuple n => (0 : F)) contDiff_const α :)
theorem multiDeriv_eq_zero_of_not_mem {g : PointTuple n → F}
    {T : Set (PointTuple n)} (hT : IsClosed T) (hv : ∀ x, x ∉ T → g x = 0) (α : MultiIdx4 n) :
    ∀ x, x ∉ T → multiDeriv α g x = 0 := fun x hx => by
  have h : g =ᶠ[nhds x] (fun _ => 0) := Filter.eventually_of_mem (hT.isOpen_compl.mem_nhds hx) hv
  have he := multiDeriv_induction (fun f f' => f =ᶠ[nhds x] f')
    (fun i μ _ _ e => e.eventuallyEq_nhds.mono fun _ hy => hy.lineDeriv_eq) α h
  exact he.self_of_nhds.trans (congrFun (multiDeriv_zero_fun α) _)
end Derivatives
-- Operations
theorem contDiff_linComb (c c' : ℂ) {φ φ' : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ContDiff ℝ ∞ φ') : ContDiff ℝ ∞ (linComb c φ c' φ') := (contDiff_const.mul hφ).add (contDiff_const.mul hφ')
theorem weightedSeminorm_mono (φ : PointTuple n → ℂ) {k k' : ℕ} (hk : k ≤ k') :
    weightedSeminorm k φ ≤ weightedSeminorm k' φ := iSup_le fun x => iSup_le fun α => iSup_le fun hα => by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (weightedTerm_le_seminorm k' φ x α (hα.trans hk))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (tupleNorm x)]) ?_
  linarith [(show (k : ℝ) ≤ k' by exact_mod_cast hk)]
theorem weightedSeminorm_linComb_le (c c' : ℂ) {φ φ' : PointTuple n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') (k : ℕ) : weightedSeminorm k (linComb c φ c' φ') ≤
      ENNReal.ofReal ‖c‖ * weightedSeminorm k φ + ENNReal.ofReal ‖c'‖ * weightedSeminorm k φ' := by
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
  let w := (1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2)
  have hw : 0 ≤ w := by unfold w; positivity
  have bound (d : ℂ) (g : PointTuple n → ℂ) :
      ENNReal.ofReal (w * ‖d * multiDeriv α g x‖) ≤ ENNReal.ofReal ‖d‖ * weightedSeminorm k g := by
    rw [norm_mul, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl (weightedTerm_le_seminorm k g x α hα)
  rw [multiDeriv_linComb c c' hφ hφ' α]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw)).trans ?_
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]; exact add_le_add (bound c φ) (bound c' φ')
theorem linComb_mem_schwartzSet (c c' : ℂ) {φ φ' : PointTuple n → ℂ}
    (hφ : φ ∈ schwartzSet n) (hφ' : φ' ∈ schwartzSet n) :
    linComb c φ c' φ' ∈ schwartzSet n := ⟨contDiff_linComb c c' hφ.1 hφ'.1, fun k hk => by
  refine (weightedSeminorm_linComb_le c c' hφ.1 hφ'.1 k).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.2 k hk),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ'.2 k hk)⟩⟩
theorem vanishesToInfiniteOrderOff_of_multiDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : PointTuple n → F} {V : Set (PointTuple n)} (hs : ContDiff ℝ ∞ ψ)
    (hV : IsOpen V) (h : ∀ x ∈ Vᶜ, ∀ α : MultiIdx4 n, multiDeriv α ψ x = 0) : VanishesToInfiniteOrderOff ψ V :=
  ⟨hs, hV, fun x hx => ⟨hs, by simpa [multiDeriv_zero_idx] using h x hx 0, h x hx⟩⟩
theorem linComb_vanishesToInfiniteOrderOff (c c' : ℂ) {φ φ' : PointTuple n → ℂ}
    {V : Set (PointTuple n)} (hφ : VanishesToInfiniteOrderOff φ V) (hφ' : VanishesToInfiniteOrderOff φ' V) :
    VanishesToInfiniteOrderOff (linComb c φ c' φ') V := by
  refine vanishesToInfiniteOrderOff_of_multiDeriv (contDiff_linComb c c' hφ.1 hφ'.1) hφ.2.1 fun x hx α => ?_
  rw [multiDeriv_linComb c c' hφ.1 hφ'.1 α]; simp [(hφ.2.2 x hx).2.2 α, (hφ'.2.2 x hx).2.2 α]
def schwartzSubmodule {V : Set (PointTuple n)} (hV : IsOpen V) : Submodule ℂ (PointTuple n → ℂ) := by
  refine { carrier := {φ | φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ V}
           add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩; have e : a + b = linComb 1 a 1 b := funext fun x => by simp [linComb]
    exact e.symm ▸ ⟨linComb_mem_schwartzSet 1 1 ha hb, linComb_vanishesToInfiniteOrderOff 1 1 hfa hfb⟩
  · have hz (α : MultiIdx4 n) : multiDeriv α (0 : PointTuple n → ℂ) = fun _ => 0 := multiDeriv_zero_fun α
    refine ⟨⟨contDiff_const, fun k _ => ?_⟩, ?_⟩
    · have : weightedSeminorm k (0 : PointTuple n → ℂ) = 0 := by simp [weightedSeminorm, hz]
      exact this.symm ▸ ENNReal.zero_lt_top
    · exact vanishesToInfiniteOrderOff_of_multiDeriv contDiff_const hV fun x _ α => by rw [hz α]
  · rintro c a ⟨ha, hfa⟩; have e : c • a = linComb c a 0 a := funext fun x => by simp [linComb]
    exact e.symm ▸ ⟨linComb_mem_schwartzSet c 0 ha ha, linComb_vanishesToInfiniteOrderOff c 0 hfa hfa⟩
theorem mem_flatSchwartzSet_of_subset {φ : PointTuple n → ℂ} {V : Set (PointTuple n)}
    (hV : V ⊆ distinctLocus n) (hφ : φ ∈ schwartzSet n) (hf : VanishesToInfiniteOrderOff φ V) : φ ∈ flatSchwartzSet n :=
  ⟨hφ, fun α x hx => (hf.2.2 x fun hxV => hx (hV hxV)).2.2 α⟩
theorem flatSchwartzSet_eq (n : ℕ) :
    flatSchwartzSet n = {φ | φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ (distinctLocus n)} := by
  ext φ; refine ⟨fun ⟨hφ, hz⟩ => ?_, ?_⟩
  · exact ⟨hφ, vanishesToInfiniteOrderOff_of_multiDeriv hφ.1 ConfigSpace.isOpen_distinctArgs fun x hx α => hz α x hx⟩
  · exact fun ⟨hφ, hf⟩ => mem_flatSchwartzSet_of_subset subset_rfl hφ hf

def flatSubmodule (n : ℕ) : Submodule ℂ (PointTuple n → ℂ) := (schwartzSubmodule
    (V := distinctLocus n) ConfigSpace.isOpen_distinctArgs).copy (flatSchwartzSet n) (flatSchwartzSet_eq n)
section CompactSupport
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem derivSupNorm_lt_top {φ : PointTuple n → F} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (p : ℕ) : derivSupNorm p φ < ⊤ := by
  have hb (α : MultiIdx4 n) : ∃ C : ℝ, ∀ x, ‖multiDeriv α φ x‖ ≤ C := by
    have hcs : HasCompactSupport (multiDeriv α φ) := HasCompactSupport.intro hc.isCompact
        (multiDeriv_eq_zero_of_not_mem (g := φ) (isClosed_tsupport φ)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx) α)
    exact (contDiff_multiDeriv α hs).continuous.bounded_above_of_compact_support hcs
  choose C hC using hb
  obtain ⟨M, hM⟩ := ((finite_setOf_idxOrder_le n p).image C).bddAbove
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
  exact iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal ((hC α x).trans (hM ⟨α, hα, rfl⟩))
theorem weightedSeminorm_le_of_closedBall {φ : PointTuple n → F} {ρ : ℝ}
    (hv : ∀ x, x ∉ {x : PointTuple n | tupleNorm x ≤ ρ} → φ x = 0) (k : ℕ) :
    weightedSeminorm k φ ≤ ENNReal.ofReal ((1 + ρ ^ 2) ^ ((k : ℝ) / 2)) * derivSupNorm k φ := by
  have hT : IsClosed {x : PointTuple n | tupleNorm x ≤ ρ} :=
    isClosed_le SchwartzTruncation.continuous_tupleNorm continuous_const
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
  by_cases hx : x ∈ {x : PointTuple n | tupleNorm x ≤ ρ}
  · have hx' : tupleNorm x ≤ ρ := hx; have hnn : 0 ≤ tupleNorm x := Real.sqrt_nonneg _
    have hW : (1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) ≤ (1 + ρ ^ 2) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hnn hx' 2)) (by positivity)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hW) (le_iSup_of_le x (le_iSup_of_le α (le_iSup_of_le hα le_rfl)))
  · exact (multiDeriv_eq_zero_of_not_mem (g := φ) hT hv α x hx).symm ▸ (by simp)
end CompactSupport
theorem smoothCompactSupp_facts {V : Set (PointTuple n)} (hV : IsOpen V) {φ : PointTuple n → ℂ}
    (hφ : φ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ))) :
    φ ∈ schwartzSet n ∧ VanishesToInfiniteOrderOff φ V ∧ (∀ p : ℕ, derivSupNorm p φ < ⊤) := by
  obtain ⟨hs, hc, hsub⟩ := hφ
  have hfin := derivSupNorm_lt_top hs hc; refine ⟨⟨hs, fun k _ => ?_⟩, ?_, hfin⟩
  · obtain ⟨C, hC⟩ := (hc.isCompact.image SchwartzTruncation.continuous_tupleNorm).bddAbove
    have hv (x) (hx : x ∉ {x : PointTuple n | tupleNorm x ≤ C}) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hxt => hx (hC ⟨x, hxt, rfl⟩)
    exact (weightedSeminorm_le_of_closedBall (φ := φ) hv k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin k))
  · exact vanishesToInfiniteOrderOff_of_multiDeriv hs hV fun x hx α =>
      multiDeriv_eq_zero_of_not_mem (g := φ) (isClosed_tsupport φ)
        (fun y hy => image_eq_zero_of_notMem_tsupport hy) α x fun hxt => hx (hsub hxt)
-- Tuples
theorem isOpen_setPower {O : Set (Fin 4 → ℝ)} (hO : IsOpen O) : IsOpen (setPower O : Set (PointTuple n)) :=
  isOpen_set_pi Set.finite_univ fun _ _ => hO
theorem tensorProd_mem_smoothCompactSupp {O : Set (Fin 4 → ℝ)} {f : Fin n → (Fin 4 → ℝ) → ℝ}
    (hf : f ∈ disjointSupportTuples O n) (hs : HasSmoothComponents O f) : tensorProd f ∈
    (smoothCompactSupp (setPower O ∩ TestFunctions.injectiveTuples (Fin 4 → ℝ) n) : Set (PointTuple n → ℝ)) := by
  set C : Set (PointTuple n) := Set.pi Set.univ fun i => tsupport (f i) with hCdef
  have hC : IsCompact C := isCompact_univ_pi fun i => (hs i).2.1
  have hsub : tsupport (tensorProd f) ⊆ C := closure_minimal (fun x hx i _ => subset_tsupport _ fun hi =>
    hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)) hC.isClosed
  refine ⟨?_, hC.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans (@fun x hx => ?_)⟩
  · exact contDiff_prod fun i _ => (hs i).1.comp (contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) i)
  · refine ⟨fun i _ => (hs i).2.2 (hx i (Set.mem_univ i)), fun ⦃i⦄ ⦃j⦄ hij => ?_⟩
    by_contra hne; exact Set.disjoint_left.1 (hf.2 hne) (hx i (Set.mem_univ i)) (hij ▸ hx j (Set.mem_univ j))
theorem subtupleTensorFacts (n : ℕ) (O : Set (Fin 4 → ℝ)) (hO : IsOpen O) (f : Fin n → (Fin 4 → ℝ) → ℝ)
    (hf : f ∈ disjointSupportTuples O n) (hs : HasSmoothComponents O f) : tensorProdComplex f ∈ flatSchwartzSet n ∧
    (O = upperHalfSpace → VanishesToInfiniteOrderOff (tensorProdComplex f) (positiveTimeLocus n)) := by
  have hU := (isOpen_setPower (n := n) hO).inter ConfigSpace.isOpen_distinctArgs
  have h := tensorProd_mem_smoothCompactSupp hf hs
  obtain ⟨h1, h2, -⟩ := smoothCompactSupp_facts hU (φ := tensorProdComplex f)
    ⟨Complex.ofRealCLM.contDiff.comp h.1, h.2.1.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero,
      (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero (tensorProd f)).trans h.2.2⟩
  refine ⟨mem_flatSchwartzSet_of_subset Set.inter_subset_right h1 h2, ?_⟩; rintro rfl
  exact vanishesToInfiniteOrderOff_of_multiDeriv h1.1 ConfigSpace.isOpen_posTimeSet
    fun x hx => (h2.2.2 x (fun h => hx ⟨h.2, fun i => h.1 i (Set.mem_univ i)⟩)).2.2
-- Constant
noncomputable def weightIntegrand (k : ℕ) (u : Fin 4 → ℝ) : ℝ := (1 + TorusMetric.euclidNormVec u ^ 2) ^ (-(k : ℝ) / 2)
theorem one_le_one_add_euclidNormVec_sq (u : Fin 4 → ℝ) : 1 ≤ 1 + TorusMetric.euclidNormVec u ^ 2 := by
  nlinarith [sq_nonneg (TorusMetric.euclidNormVec u)]
theorem continuous_weightIntegrand (k : ℕ) : Continuous (weightIntegrand k) := by
  refine Continuous.rpow_const (by have := SeparatedTuples.continuous_euclidNormVec; fun_prop) fun u => Or.inl ?_
  exact (lt_of_lt_of_le one_pos (one_le_one_add_euclidNormVec_sq u)).ne'
theorem weightIntegrand_pos (k : ℕ) (u : Fin 4 → ℝ) : 0 < weightIntegrand k u :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_one_add_euclidNormVec_sq u)) _
theorem integrable_weightIntegrand (k : ℕ) (hk : 4 < k) : Integrable (weightIntegrand k) := by
  have hint : Integrable (fun u : Fin 4 → ℝ => (1 + ‖u‖ ^ 2) ^ (-(k : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (r := (k : ℝ)) (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact_mod_cast hk)
  refine hint.mono_nonneg (continuous_weightIntegrand k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (weightIntegrand_pos k u).le) (Filter.Eventually.of_forall fun u => ?_)
  unfold weightIntegrand
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg u) (SeparatedTuplesR4.norm_le_euclidNormVec u) 2))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
end YangMills.Construction.TestSpaces.Elementary
