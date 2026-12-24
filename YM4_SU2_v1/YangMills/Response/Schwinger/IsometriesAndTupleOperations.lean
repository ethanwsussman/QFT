import YangMills.Response.Schwinger.BoundsAndContinuityOfTheMomentsProof
import YangMills.Continuum.Schwinger.RulesForTheTensorComponentsProof
import YangMills.Continuum.Schwinger.ExpansionTranslationsContinuityAndSmearingOfTheInsertionValue
noncomputable section
open YangMills.Construction.ReflectionPositivity.AxisMirror YangMills.Construction.TorusMetric
open scoped ComplexConjugate

namespace YangMills.Construction.EuclideanFunctionals
namespace InsertionForm
theorem re_mem_C1c {h : R4 → ℂ} (hh : h ∈ C1c ℂ) :
    (fun x => (h x).re) ∈ C1c ℝ := ⟨Complex.reCLM.contDiff.comp hh.1, hh.2.comp_left (g := Complex.re) (by simp)⟩
theorem im_mem_C1c {h : R4 → ℂ} (hh : h ∈ C1c ℂ) :
    (fun x => (h x).im) ∈ C1c ℝ := ⟨Complex.imCLM.contDiff.comp hh.1, hh.2.comp_left (g := Complex.im) (by simp)⟩
theorem supp_re_subset (h : R4 → ℂ) : supp (fun x => (h x).re) ⊆ supp h := by
  exact closure_mono fun x hx hz => hx (by simp [hz])
theorem supp_im_subset (h : R4 → ℂ) : supp (fun x => (h x).im) ⊆ supp h := by
  exact closure_mono fun x hx hz => hx (by simp [hz])
theorem freeConj_smul (z : ℂ) (F : FreeSep) : freeConj (z • F) = conj z • freeConj F := by ext X; simp [freeConj]
def freeConjHom : FreeSep →+ FreeSep := AddMonoidHom.mk' freeConj fun F G => Finsupp.mapRange_add (map_add _) F G
end InsertionForm
namespace MotionProofs
theorem contDiff_motion (r : EuclidMotion) : ContDiff ℝ 1 fun x => r x :=
  (LinearMap.toContinuousLinearMap r.lin).contDiff.add contDiff_const
theorem supp_actFn {𝕜 : Type*} [RCLike 𝕜] (g : EuclidMotion) (f : R4 → 𝕜) : supp (g.actFn f) = g '' supp f := by
  exact (tsupport_comp_eq_preimage f g.toHomeomorph.symm).trans (g.toHomeomorph.image_eq_preimage_symm _).symm
theorem actFn_mem_C1c {𝕜 : Type*} [RCLike 𝕜] (r : EuclidMotion) {f : R4 → 𝕜} (hf : f ∈ C1c 𝕜) : r.actFn f ∈ C1c 𝕜 := by
  exact ⟨hf.1.comp (contDiff_motion r⁻¹), hf.2.comp_homeomorph r.toHomeomorph.symm⟩
theorem actFn_mul {α : Type*} (r r' : EuclidMotion) (f : R4 → α) :
    (r * r').actFn f = r.actFn (r'.actFn f) := funext fun x => by
  simp only [EuclidMotion.actFn, mul_inv_rev, EuclidMotion.mul_apply]
theorem actFn_one {α : Type*} (f : R4 → α) : (1 : EuclidMotion).actFn f = f := funext fun x => by
  simp only [EuclidMotion.actFn, inv_one, EuclidMotion.one_apply]
theorem actList_mem_sepAll (r : EuclidMotion) {X : FnList} (hX : X ∈ sepAll) : r.actList X ∈ sepAll := by
  have s := isSeparatedList_of_mem_sepAll hX; refine ⟨@fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact actFn_mem_C1c r (s.1 g hg)
  · have key : ∀ f g : R4 → ℝ, Disjoint (supp f) (supp g) →
        Disjoint (supp (r.actFn f)) (supp (r.actFn g)) := fun f g hfg => by
      rw [supp_actFn, supp_actFn]; exact (Set.disjoint_image_iff r.toPerm.injective).2 hfg
    exact List.pairwise_map.2 (s.2.imp (key _ _))
theorem actList_mem_sepIn (r : EuclidMotion) {O : Set R4} {X : FnList}
    (hX : X ∈ sepIn O) : r.actList X ∈ sepIn (r '' O) := ⟨actList_mem_sepAll r hX.1, by
  intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  show supp (r.actFn g) ⊆ _; rw [supp_actFn]
  exact Set.image_mono (hX.2 g hg)⟩
theorem actList_mul (r r' : EuclidMotion) (X : FnList) : (r * r').actList X = r.actList (r'.actList X) := by
  simp only [EuclidMotion.actList, List.map_map]; exact List.map_congr_left fun f _ => actFn_mul r r' f
theorem actList_one (X : FnList) : (1 : EuclidMotion).actList X = X := by
  have e : EuclidMotion.actFn (α := ℝ) 1 = id := funext actFn_one; rw [EuclidMotion.actList, e, List.map_id]
theorem actFree_toFree (r : EuclidMotion) {X : FnList} (hX : X ∈ sepAll) :
    r.actFree (toFree X) = toFree (r.actList X) := liftLin_toFree _ ⟨X, hX⟩
theorem actFree_mul (r r' : EuclidMotion) (F : FreeSep) : (r * r').actFree F = r.actFree (r'.actFree F) := by
  have hc : (r * r').actFree = r.actFree ∘ₗ r'.actFree := freeBasis.ext fun X => by
    rw [freeBasis_apply, LinearMap.comp_apply, actFree_toFree _ X.2, actFree_toFree _ X.2,
      actFree_toFree _ (actList_mem_sepAll r' X.2), actList_mul]
  rw [hc, LinearMap.comp_apply]
theorem actFree_mem_finCombIn (r : EuclidMotion) {O : Set R4} {F : FreeSep}
    (hF : F ∈ finCombIn O) : r.actFree F ∈ finCombIn (r '' O) := by
  refine (Submodule.span_le (p := (finCombIn (r '' O)).comap r.actFree)).2 ?_ hF
  rintro _ ⟨X, rfl⟩; change r.actFree (SeparatedTuples.basisVec X.1) ∈ finCombIn (r '' O)
  rw [← show toFree X.1.1 = SeparatedTuples.basisVec X.1 from toFree_of_mem X.1.2, actFree_toFree r X.1.2]
  exact toFree_mem_finCombIn (actList_mem_sepIn r ⟨X.1.2, X.2⟩)
theorem freeConj_sum {ι : Type*} (s : Finset ι) (f : ι → FreeSep) :
    freeConj (∑ i ∈ s, f i) = ∑ i ∈ s, freeConj (f i) := map_sum InsertionForm.freeConjHom f s
theorem freeConj_toFree (X : FnList) : freeConj (toFree X) = toFree X := by
  if hX : X ∈ sepAll then ?pos else simp [toFree, hX, freeConj]
  · exact (toFree_of_mem hX).symm ▸ (by simp [freeConj])
theorem freeConj_actFree (r : EuclidMotion) (F : FreeSep) : freeConj (r.actFree F) = r.actFree (freeConj F) := by
  rw [← sum_toFree F]
  simp only [map_sum, freeConj_sum, map_smul, InsertionForm.freeConj_smul, freeConj_toFree,
    show ∀ X : sepAll, r.actFree (toFree X.1) = toFree (r.actList X.1) from fun X => actFree_toFree r X.2]
theorem freeMul_toFree {X Y : FnList} (hX : X ∈ sepAll) (hY : Y ∈ sepAll) :
    freeMul (toFree X) (toFree Y) = toFree (listAppend X Y) := by apply TensorCompRules.freeMul_toFree <;> assumption
theorem timeFlip_apply_three (x : R4) : timeFlip x 3 = -x 3 :=
  (_root_.YangMills.Construction.EuclideanFunctionals.spatialProj_timeFlip x).2
theorem timeFlip_mul_self : timeFlip * timeFlip = 1 :=
  EuclidMotion.ext_of_apply fun x => by
    rw [EuclidMotion.mul_apply, EuclidMotion.one_apply, timeFlip_apply (timeFlip x),
      timeFlip_apply_three, timeFlip_apply x]
    funext μ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem timeFlip_inv : timeFlip⁻¹ = timeFlip := inv_eq_of_mul_eq_one_left timeFlip_mul_self
theorem timeFlip_image_above (c : ℝ) : timeFlip '' {x | c < x 3} = {x | x 3 < -c} := by
  refine (timeFlip.toHomeomorph.image_eq_preimage_symm _).trans ?_
  ext x; change c < timeFlip⁻¹ x 3 ↔ x 3 < -c
  rw [timeFlip_inv, timeFlip_apply_three, ← neg_lt_neg_iff, neg_neg]
end MotionProofs
namespace TupleRules
theorem supp_reImPart_subset (ε : Fin 2) (u : R4 → ℂ) : supp (reOrImPart ε u) ⊆ supp u := by
  rw [reOrImPart]; split_ifs
  · exact InsertionForm.supp_re_subset u
  · exact InsertionForm.supp_im_subset u
theorem actFree_toFree (r : EuclidMotion) (T : FnList) : r.actFree (toFree T) = toFree (r.actList T) := by
  by_cases hT : T ∈ sepAll
  · exact MotionProofs.actFree_toFree r hT
  have hn : r.actList T ∉ sepAll := fun h => hT (by
    simpa only [← MotionProofs.actList_mul, inv_mul_cancel, MotionProofs.actList_one] using
      MotionProofs.actList_mem_sepAll r⁻¹ h)
  rw [toFree_of_not_mem hT, map_zero, toFree_of_not_mem hn]
/-- The zero extension of concatenation preserves every support subspace. -/
theorem freeMul_mem_finCombIn {S : Set R4} {F A : FreeSep}
    (hF : F ∈ finCombIn S) (hA : A ∈ finCombIn S) : freeMul F A ∈ finCombIn S := by
  rw [freeMul_apply]; simp only [Finsupp.sum]
  refine Submodule.sum_mem _ fun X hX => Submodule.sum_mem _ fun Y hY => Submodule.smul_mem _ _ ?_
  by_cases hs : listAppend X.1 Y.1 ∈ sepAll
  · exact toFree_mem_finCombIn ⟨hs, fun f hf => (List.mem_append.1 hf).elim
      ((mem_finCombIn_iff.mp hF X hX).2 f) ((mem_finCombIn_iff.mp hA Y hY).2 f)⟩
  · rw [toFree_of_not_mem hs]; exact Submodule.zero_mem _
theorem actFree_freeMul (r : EuclidMotion)
    (F A : FreeSep) : r.actFree (freeMul F A) = freeMul (r.actFree F) (r.actFree A) := by
  rw [← sum_toFree F, ← sum_toFree A]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, freeMul_toFree,
    actFree_toFree, EuclidMotion.actList, listAppend, List.map_append]
theorem freeMul_assoc (F A A' : FreeSep) : freeMul (freeMul F A) A' = freeMul F (freeMul A A') := by
  rw [← sum_toFree F, ← sum_toFree A, ← sum_toFree A']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, freeMul_toFree,
    show ∀ X Y Z, listAppend (listAppend X Y) Z = listAppend X (listAppend Y Z) from List.append_assoc]
section ComplexComponentsLemmas
variable {n : ℕ} {h : Fin n → R4 → ℂ}
theorem reImParts_mem_sepIn (A : ComplexComponents h) {S : Set R4} (hS : ∀ l, supp (h l) ⊆ S) (ε : Fin n → Fin 2) :
    List.ofFn (fun l => reOrImPart (ε l) (h l)) ∈ sepIn S := by
  refine ⟨⟨@fun f hf => ?_, ?_⟩, @fun f hf => ?_⟩
  · obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hf
    dsimp only [reOrImPart]; split_ifs
    · exact InsertionForm.re_mem_C1c (A.mem l)
    · exact InsertionForm.im_mem_C1c (A.mem l)
  · exact List.pairwise_ofFn.2 fun i j hij =>
      (A.disjoint hij.ne).mono (supp_reImPart_subset _ _) (supp_reImPart_subset _ _)
  · obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hf; exact (supp_reImPart_subset _ _).trans (hS l)
theorem complexTuple_mem_finCombIn (A : ComplexComponents h) {S : Set R4}
    (hS : ∀ l, supp (h l) ⊆ S) : complexTuple h ∈ finCombIn S := by
  rw [complexTuple]
  exact Submodule.sum_mem _ fun ε _ => Submodule.smul_mem _ _ (toFree_mem_finCombIn (reImParts_mem_sepIn A hS ε))
theorem actFree_complexTuple (r : EuclidMotion) (h : Fin n → R4 → ℂ) :
    r.actFree (complexTuple h) = complexTuple (fun l => r.actFn (h l)) := by
  have hr (l) : IsRealValued (r.actFn (h l)) ↔ IsRealValued (h l) := by
    constructor <;> intro hl x
    · simpa only [EuclidMotion.actFn, EuclidMotion.inv_apply_apply] using (hl (r x))
    · exact hl _
  have he : admissibleSigns (fun l => r.actFn (h l)) = admissibleSigns h := by
    ext ε; simp only [admissibleSigns, Finset.mem_filter, hr]
  rw [complexTuple, complexTuple, he, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_; rw [map_smul, actFree_toFree]
  suffices e : r.actList (reImList h ε) = reImList (fun l => r.actFn (h l)) ε by rw [e]
  rw [EuclidMotion.actList, reImList, reImList, List.map_ofFn]
  refine congrArg List.ofFn (funext fun k => ?_); simp only [Function.comp_apply, reOrImPart]
  split_ifs <;> rfl
end ComplexComponentsLemmas
end TupleRules
end YangMills.Construction.EuclideanFunctionals

namespace YangMills.Construction
open ReflectionPositivity.AxisMirror TorusMetric RealPlane MeasureTheory
open scoped ComplexConjugate Pointwise
namespace EuclideanFunctionals.MotionMulRules
open TupleRules MotionProofs
theorem finCombIn_mono {U V : Set R4} (h : U ⊆ V) {F : FreeSep} (hF : F ∈ finCombIn U) : F ∈ finCombIn V :=
  mem_finCombIn_iff.2 fun X hX => by
    have hX' := mem_finCombIn_iff.1 hF X hX; exact ⟨hX'.1, fun f hf => (hX'.2 f hf).trans h⟩
theorem freeConj_mem_finCombIn {U : Set R4} {F : FreeSep} (hF : F ∈ finCombIn U) : freeConj F ∈ finCombIn U :=
  mem_finCombIn_iff.2 fun X hX => mem_finCombIn_iff.1 hF X (by
    rw [freeConj, Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hX; rw [Finsupp.mem_support_iff]
    exact fun h => hX (by rw [h, map_zero]))
theorem nil_mem_sepAll : ([] : FnList) ∈ sepAll := SeparatedTuples.SepTuple.nil.2
theorem actFree_nil (g : EuclidMotion) : g.actFree (toFree []) = toFree [] :=
  liftLin_toFree (fun X : sepAll => toFree (g.actList X.1)) ⟨[], nil_mem_sepAll⟩
theorem freeConj_nil : freeConj (toFree []) = toFree [] := by
  rw [toFree_of_mem nil_mem_sepAll, freeConj, Finsupp.mapRange_single, map_one]
theorem flipConj_nil : flipConj (toFree []) = toFree [] := by rw [flipConj, freeConj_nil, actFree_nil]
theorem freeMul_nil_left (F : FreeSep) : freeMul (toFree []) F = F := by
  rw [freeMul, liftLin_toFree (V := FreeSep →ₗ[ℂ] FreeSep) _ ⟨[], nil_mem_sepAll⟩]; exact sum_toFree F
theorem shiftFree_add (v w : R4) (F : FreeSep) : shiftFree v (shiftFree w F) = shiftFree (v + w) F := by
  have he : EuclidMotion.transl v * EuclidMotion.transl w = EuclidMotion.transl (v + w) :=
    EuclidMotion.ext_of_apply fun x => by
      rw [EuclidMotion.mul_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply]
      abel
  rw [shiftFree, shiftFree, ← actFree_mul, he]
theorem timeFlip_add (x v : R4) : timeFlip (x + v) = timeFlip x + timeFlip v := by
  rw [timeFlip_apply, timeFlip_apply, timeFlip_apply]; funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem shiftFree_flipConj (b : R4) (F : FreeSep) : shiftFree b (flipConj F) = flipConj (shiftFree (timeFlip b) F) := by
  have hmm : timeFlip (timeFlip b) = b := by
    have h := EuclidMotion.inv_apply_apply timeFlip b; rwa [timeFlip_inv] at h
  have hcomm : EuclidMotion.transl b * timeFlip = timeFlip * EuclidMotion.transl (timeFlip b) :=
    EuclidMotion.ext_of_apply fun x => by
      rw [EuclidMotion.mul_apply, EuclidMotion.mul_apply, EuclidMotion.transl_apply,
        EuclidMotion.transl_apply, timeFlip_add, hmm]
  unfold shiftFree flipConj; rw [freeConj_actFree, ← actFree_mul, ← actFree_mul, hcomm]
theorem transl_image_time_gt (b : R4) (c : ℝ) :
    (EuclidMotion.transl b) '' {x : R4 | c < x 3} = {x | c + b 3 < x 3} := by
  ext x; refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, hy, rfl⟩; change c + b 3 < (y + b) 3; simpa using (hy : c < y 3)
  · refine ⟨x - b, ?_, ?_⟩
    · have : c + b 3 < x 3 := hx; change c < (x - b) 3
      simp only [Pi.sub_apply]; linarith
    · rw [EuclidMotion.transl_apply, sub_add_cancel]
theorem shiftFree_mem_above (b : R4) (c : ℝ) {F : FreeSep}
    (hF : F ∈ finCombIn {x | c < x 3}) : shiftFree b F ∈ finCombIn {x | c + b 3 < x 3} := by
  simpa only [transl_image_time_gt] using! actFree_mem_finCombIn (EuclidMotion.transl b) hF
theorem smul_timeVec_time (c : ℝ) : (c • timeVec) 3 = c := by simp [PeriodicLattice.coordVec]
theorem prependComponent_mem {c : ℝ} (hc : 0 < c) {h : R4 → ℂ} (hh : h ∈ C1c ℂ)
    (hs : supp h ⊆ {x | |x 3| < c}) {A : FreeSep} (hA : A ∈ finCombIn upperHalf) :
    OneInsertionOperator.prependComponent c h A ∈ finCombIn upperHalf := by
  have hmem := actFn_mem_C1c (EuclidMotion.transl (c • timeVec)) hh
  have hE : ComplexComponents (fun _ : Fin 1 => shiftFn (c • timeVec) h) :=
    ⟨le_rfl, fun _ => hmem, fun k l hkl => (hkl (Subsingleton.elim k l)).elim⟩
  refine freeMul_mem_finCombIn (complexTuple_mem_finCombIn hE (fun _ => ?_)) ?_
  · rw [supp_actFn]; rintro _ ⟨y, hy, rfl⟩; change 0 < y 3 + (c • timeVec) 3
    rw [smul_timeVec_time]; linarith [(abs_lt.mp (show |y 3| < c from hs hy)).1]
  · have hraise := shiftFree_mem_above ((2 * c) • timeVec) 0 hA; rw [zero_add, smul_timeVec_time] at hraise
    exact finCombIn_mono (fun _ hx => lt_trans (by positivity : 0 < 2*c) hx) hraise
theorem vac_norm {M : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon M S) : ‖σ.recon.vac‖ = 1 := by
  have hinner := σ.recon.inner_cls emptyComb emptyComb
  have hform : osForm S (toFree []) (toFree []) = 1 := by
    rw [osForm, freeConj_nil, actFree_nil, freeMul_nil_left]
    have e := liftLin_toFree (fun X : sepAll => ((centeredFn S X : ℝ) : ℂ)) (Ambient.emptyList)
    have h1 : centeredFn S Ambient.emptyList = 1 := by
      change ∑ P ∈ SetPartition.nonSingletonPartitions 0, ∏ B ∈ P.parts,
        S.evalAt B.card (Ambient.subList ([] : FnList) B) = 1
      rw [SetPartition.nonSingletonPartitions_zero, Finset.sum_singleton,
        SetPartition.empty_partition_parts, Finset.prod_empty]
    rw [h1] at e; change liftLin (fun X : sepAll => ((centeredFn S X : ℝ) : ℂ)) (toFree []) = 1
    exact e.trans Complex.ofReal_one
  suffices hsq : ‖σ.recon.vac‖ ^ 2 = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
  · have hvac : inner ℂ σ.recon.vac σ.recon.vac = 1 := hinner.trans hform
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hvac]; simp
theorem continuous_planeComponent : Continuous planeComponent :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_apply 3
    · exact continuous_apply 0)
theorem continuous_orthogonalComponent : Continuous orthogonalComponent :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_apply 1
    · exact continuous_apply 2)
theorem supp_productFunction_subset (α : RealPlane → ℂ) (φ : RealPlane → ℝ) : supp (productFunction α φ) ⊆
      {x | planeComponent x ∈ tsupport α ∧ orthogonalComponent x ∈ tsupport φ} := by
  have hclosed := ((isClosed_tsupport α).preimage continuous_planeComponent).inter
    ((isClosed_tsupport φ).preimage continuous_orthogonalComponent)
  rw [Moments.supp_eq_tsupport, tsupport]; refine closure_minimal (fun ⦃x⦄ hx => ?_) hclosed
  have hx' : α (planeComponent x) * (φ (orthogonalComponent x) : ℂ) ≠ 0 := hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx'), subset_tsupport _ fun h => hx' (by simp [h])⟩
def coordPerm : Fin 2 ⊕ Fin 2 ≃ Fin 4 := Equiv.ofBijective (Sum.elim ![3, 0] ![1, 2]) (by decide)
theorem measurePreserving_components : MeasurePreserving
    (fun x : R4 => (planeComponent x, orthogonalComponent x)) volume ((volume : Measure RealPlane).prod volume) := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin 4 => (volume : Measure ℝ)) coordPerm).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (fun _ => (volume : Measure ℝ))
  have h₃ := (PiLp.volume_preserving_toLp (Fin 2)).prod (PiLp.volume_preserving_toLp (Fin 2))
  refine (h₃.comp (h₂.comp h₁)).congr
    (continuous_planeComponent.measurable.prodMk continuous_orthogonalComponent.measurable)
    (Filter.Eventually.of_forall fun x => ?_)
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl
theorem integral_norm_productFunction {α : RealPlane → ℂ} {φ : RealPlane → ℝ} (hα : α ∈ complexProfiles)
    (hφ : φ ∈ realLabels) : ∫ x : R4, ‖productFunction α φ x‖ = profileL1Norm α * ∫ y, ‖φ y‖ := by
  have hαc := hα.1.continuous; have hφc := hφ.1.continuous
  have hc : Continuous fun p : RealPlane × RealPlane => ‖α p.1‖ * ‖φ p.2‖ := by fun_prop
  have e := integral_map (μ := (volume : Measure R4))
    measurePreserving_components.measurable.aemeasurable hc.aestronglyMeasurable
  rw [measurePreserving_components.map_eq] at e
  have e' (x : R4) :
      ‖productFunction α φ x‖ = ‖α (planeComponent x)‖ * ‖φ (orthogonalComponent x)‖ := by simp [productFunction]
  simp only [e']; rw [← e]; exact integral_prod_mul (fun y => ‖α y‖) (fun w => ‖φ w‖)
end EuclideanFunctionals.MotionMulRules
end YangMills.Construction
