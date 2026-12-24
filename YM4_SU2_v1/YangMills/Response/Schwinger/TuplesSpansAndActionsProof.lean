import YangMills.Response.Symmetry.MotionsOfPlatesAndQuarterRotationsProof
open scoped InnerProductSpace Classical
namespace YangMills.Construction.EuclideanFunctionals.SmallDiscProduct
open RealPlane
variable {m : SharpScale} {S : ConnFamily}
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (σ : EuclidFunctionalWithRecon m S) (p c : ℝ)
    (hp : 0 < p) (hc : c ∈ productBoundFractions), ∀ φ ∈ realLabels, ∀ C, ProductBoundWith σ hp hc φ C →
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ α ∈ complexProfiles, tsupport α ⊆ openDiscAt 0 (c * η) →
    (∀ F ∈ finCombIn upperHalf, productOperator σ φ α η (reconClass σ F) =
    reconClass σ (productTimesLifted η α φ F)) ∧ ‖productOperator σ φ α η‖ ≤ C * η ^ (-p) * profileL1Norm α
end YangMills.Construction.EuclideanFunctionals.SmallDiscProduct

namespace YangMills.Construction.EuclideanFunctionals.OneInsertionOperator
open MotionMulRules
theorem timeFlip_neg_smul_timeVec (c : ℝ) : timeFlip ((-c) • timeVec) = c • timeVec := by
  rw [timeFlip_apply, smul_timeVec_time]; funext μ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem pullDown_liftOnce (c : ℝ) (F : FreeSep) : pullDown c (liftOnce c F) = F := by
  have h := shiftFree_add ((-c) • timeVec) (c • timeVec) F
  rw [← add_smul, neg_add_cancel, zero_smul] at h; exact h.trans (one_actFree F)
theorem liftOnce_pullDown (c : ℝ) (F : FreeSep) : liftOnce c (pullDown c F) = F := by
  simpa only [pullDown, liftOnce, neg_neg] using pullDown_liftOnce (-c) F
theorem liftOnce_mem (c : ℝ) {F : FreeSep} (hF : F ∈ finCombIn upperHalf) :
    liftOnce c F ∈ finCombIn {x | c < x 3} := by
  simpa only [smul_timeVec_time, zero_add] using! shiftFree_mem_above (c • timeVec) 0 hF
theorem pullDown_mem (c : ℝ) {F : FreeSep} (hF : F ∈ finCombIn {x | c < x 3}) :
    pullDown c F ∈ finCombIn upperHalf := by
  simpa only [smul_timeVec_time, add_neg_cancel] using! shiftFree_mem_above ((-c) • timeVec) c hF
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S) in
theorem reconClass_of_mem {F : FreeSep} (hF : F ∈ finCombIn upperHalf) : reconClass σ F = σ.recon.cls ⟨F, hF⟩ :=
  dite_eq_left hF
-- Main
variable (hI : MomentSymmetry.ReductionHolds)
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S) {c : ℝ} {h : R4 → ℂ}
include hI in
theorem inner_reconClass_prependInsertion {F A : FreeSep} (hF : F ∈ finCombIn upperHalf)
    (hP : prependComponent c h A ∈ finCombIn upperHalf) :
    ⟪reconClass σ F, reconClass σ (prependComponent c h A)⟫_ℂ = insertion S (liftOnce c F) h (liftOnce c A) := by
  rw [reconClass_of_mem σ hF, reconClass_of_mem σ hP, σ.recon.inner_cls]
  have step : osForm S F (prependComponent c h A) = centeredFnFree S (freeMul (freeMul (flipConj F)
        (singleComponent (liftComponent c h))) (liftTwice c A)) := by
    rw [TupleRules.freeMul_assoc]; rfl
  have t₃ : (EuclidMotion.transl ((-c) • timeVec)).actFree (flipConj F) = flipConj (liftOnce c F) := by
    simpa only [timeFlip_neg_smul_timeVec] using! shiftFree_flipConj ((-c) • timeVec) F
  have t₄ : (EuclidMotion.transl ((-c) • timeVec)).actFree (singleComponent (liftComponent c h)) =
      singleComponent h := by
    have he : (EuclidMotion.transl ((-c) • timeVec)).actFn (liftComponent c h) = h := funext fun x => by
      simp only [liftComponent, EuclidMotion.actFn_transl, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
    simp only [singleComponent, TupleRules.actFree_complexTuple, he]
  have t₅ : (EuclidMotion.transl ((-c) • timeVec)).actFree (liftTwice c A) = liftOnce c A := by
    have e := shiftFree_add ((-c) • timeVec) ((2 * c) • timeVec) A
    rwa [← add_smul, show -c + 2 * c = c by ring] at e
  -- Associativity and covariance hold even on formal products with overlapping supports.
  rw [step, ← ((hI m S σ).2 _).1 ((-c) • timeVec), TupleRules.actFree_freeMul,
    TupleRules.actFree_freeMul, t₃, t₄, t₅] <;> rfl
include hI in
theorem norm_reconClass_cons_le {b : ℝ} (hb : 0 ≤ b) (hB : InsertionBounded σ c h b) {A : FreeSep}
    (hA : A ∈ finCombIn upperHalf) (hP : prependComponent c h A ∈ finCombIn upperHalf) :
    ‖reconClass σ (prependComponent c h A)‖ ≤ b * ‖reconClass σ A‖ := by
  have e := inner_reconClass_prependInsertion hI σ hP hP
  have hv := hB _ (liftOnce_mem c hP) _ (liftOnce_mem c hA)
  rw [← e, heightNorm, heightNorm, pullDown_liftOnce, pullDown_liftOnce, inner_self_eq_norm_sq_to_K] at hv
  simp [sq] at hv
  by_contra! hlt; nlinarith [mul_lt_mul_of_pos_left hlt ((mul_nonneg hb (norm_nonneg _)).trans_lt hlt)]
private theorem extension_on_dense_range {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (e L : E →ₗ[ℂ] H) (hd : DenseRange e) {b : ℝ} (hb : 0 ≤ b) (hL : ∀ x, ‖L x‖ ≤ b * ‖e x‖) :
    (∃ Z : H →L[ℂ] H, ∀ x, Z (e x) = L x) ∧ ∀ Z : H →L[ℂ] H, (∀ x, Z (e x) = L x) → ‖Z‖ ≤ b := by
  refine ⟨⟨L.extendOfNorm e, LinearMap.extendOfNorm_eq hd ⟨b, hL⟩⟩, fun Z hZ => ?_⟩
  rw [← LinearMap.extendOfNorm_unique hd b hL Z (LinearMap.ext hZ)]
  exact LinearMap.opNorm_extendOfNorm_le hd hb hL
theorem statement_holds (hI : MomentSymmetry.ReductionHolds) : statement := fun m S σ c h b hc hh hs hb hB => by
  have hPm : ∀ A ∈ finCombIn upperHalf,
      prependComponent c h A ∈ finCombIn upperHalf := fun _ hA => prependComponent_mem hc hh hs hA
  let P := freeMul (singleComponent (liftComponent c h)) ∘ₗ (EuclidMotion.transl ((2 * c) • timeVec)).actFree
  let L := σ.recon.cls ∘ₗ LinearMap.restrict P hPm
  have hL (A : finCombIn upperHalf) : L A = reconClass σ (prependComponent c h A.1) :=
    (reconClass_of_mem σ (hPm A.1 A.2)).symm
  have cls (A : finCombIn upperHalf) : σ.recon.cls A = reconClass σ A.1 := (reconClass_of_mem σ A.2).symm
  have hLb (A : finCombIn upperHalf) : ‖L A‖ ≤ b * ‖σ.recon.cls A‖ := by
    rw [hL, cls A]; exact norm_reconClass_cons_le hI σ hb hB A.2 (hPm A.1 A.2)
  obtain ⟨⟨Z, hZ⟩, hBound⟩ := extension_on_dense_range (E := ↥(finCombIn upperHalf))
    (H := σ.space) σ.recon.cls L σ.recon.denseRange_cls hb hLb
  have hActs : ActsOnReconClasses σ c h Z := by
    intro A hA; rw [reconClass_of_mem σ hA, hZ, hL]
  have hEps : ActsOnReconClasses σ c h (insertionOp σ c h) := Classical.epsilon_spec ⟨_, hActs⟩
  refine ⟨hEps, hBound _ ?_, fun F hF A hA => ?_⟩
  · intro A; rw [cls A, hEps _ A.2, hL]
  have mA := pullDown_mem c hA
  rw [hEps _ mA, inner_reconClass_prependInsertion hI σ (pullDown_mem c hF) (hPm _ mA),
    liftOnce_pullDown, liftOnce_pullDown]
end YangMills.Construction.EuclideanFunctionals.OneInsertionOperator

namespace YangMills.Construction.EuclideanFunctionals.SmallDiscProduct
open ReflectionPositivity.AxisMirror RealPlane
variable {m : SharpScale} {S : ConnFamily}
theorem abs_lt_of_mem_openDiscAt {y : RealPlane} {ρ : ℝ} (hy : y ∈ openDiscAt 0 ρ) : |y 0| < ρ := by
  have h : ‖y - 0‖ < ρ := hy; rw [sub_zero] at h
  exact lt_of_le_of_lt (PiLp.norm_apply_le y 0) h
private theorem product_in_slab {c η : ℝ} (hc : c ∈ productBoundFractions) (hη : 0 < η)
    {φ : RealPlane → ℝ} (hφ : φ ∈ realLabels) {f : RealPlane → ℂ} (hf : f ∈ complexProfiles)
    (hs : tsupport f ⊆ openDiscAt 0 (c * η)) :
    productFunction f φ ∈ C1c ℂ ∧ supp (productFunction f φ) ⊆ {x | |x 3| < η / 4} := by
  obtain ⟨hm, hp⟩ := ProductMotions.productFunctionsCompactC1 f hf φ hφ; refine ⟨hm, fun x hx => ?_⟩
  exact (abs_lt_of_mem_openDiscAt (hs (hp hx).1)).trans (show c * η < η / 4 by nlinarith [hc.2])

/-- Apply the insertion theorem directly at the quarter gap. Testing against
the vacuum on both sides gives nonnegativity of the actual norm bound. -/
theorem holds (hOp : OneInsertionOperator.statement)
    : SmallDiscProduct.Holds := by
  intro m S σ p c hp hc φ hφ C hC η hη hη1 f hf hs
  obtain ⟨hC1, hslab⟩ := product_in_slab hc hη hφ hf hs
  have hstrip : tsupport f ⊆ planeStrip c η := fun _ hy => abs_lt_of_mem_openDiscAt (hs hy)
  have bound := hC η ⟨hη, hη1⟩ f hf hstrip
  have hb : 0 ≤ C * η ^ (-p) * profileL1Norm f := by
    have hm := OneInsertionOperator.liftOnce_mem (η / 4) emptyComb.2
    have hn : heightNorm σ (η / 4) (OneInsertionOperator.liftOnce (η / 4) emptyComb.1) = 1 := by
      rw [heightNorm, OneInsertionOperator.pullDown_liftOnce, reconClass, readClass, dite_eq_left emptyComb.2]
      exact MotionMulRules.vac_norm σ
    have h := bound _ hm _ hm; rw [hn, mul_one, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨hAct, hN, -⟩ := hOp m S σ (η / 4) _ _ (by positivity) hC1 hslab hb bound; refine ⟨fun F hF => ?_, hN⟩
  have e := hAct F hF
  rw [OneInsertionOperator.prependComponent, OneInsertionOperator.liftTwice,
    show 2 * (η / 4) = η / 2 by ring] at e
  exact e
end YangMills.Construction.EuclideanFunctionals.SmallDiscProduct

namespace YangMills.Construction.EuclideanFunctionals.PlateVectorsProduct
open Set Filter ForwardTube RealPlane EuclidFunctionalWithRecon TupleConcat
variable {m : SharpScale} {S : ConnFamily}
theorem mem_shiftedTuples_iff (A : Set (ℂ × ℂ)) (n : ℕ) (η : ℝ) (x : Fin n → ℂ × ℂ) :
    x ∈ shiftedTuples A n η ↔ ∀ a, productArgs η x a ∈ A := by
  refine ⟨fun ⟨h0, hs⟩ ⟨a, ha⟩ => ?_, fun H => ?_⟩
  · cases a with
    | zero => simpa [productArgs] using h0 ha
    | succ i => simpa [productArgs] using hs i ha
  · refine ⟨fun h => by simpa [productArgs] using H ⟨0, h⟩, fun i h => ?_⟩
    simpa [productArgs] using H ⟨i + 1, h⟩
noncomputable def successiveDifferences (n : ℕ) : (Fin n → ℂ × ℂ) →ₗ[ℂ] (Fin n → ℂ × ℂ) where
  toFun x a := if h : (a : ℕ) = 0 then x a else x a - x ⟨a - 1, by omega⟩
  map_add' x y := funext fun a => by
    if h : (a : ℕ) = 0 then simp [h] else ?neg
    · simp only [h, dite_false, Pi.add_apply]; abel
  map_smul' c x := funext fun a => by
    by_cases h : (a : ℕ) = 0
    · simp [h]
    · simp only [h, dite_false, Pi.smul_apply, RingHom.id_apply, smul_sub]
noncomputable def argumentOffset (n : ℕ) (η : ℝ) (a : Fin n) : ℂ × ℂ :=
  if (a : ℕ) = 0 then -timeTranslate (η / 4) else -timeTranslate (η / 2)
theorem productArgs_eq {n : ℕ} (η : ℝ) (x : Fin n → ℂ × ℂ) :
    productArgs η x = successiveDifferences n x + argumentOffset n η := funext fun a => by
  by_cases h : (a : ℕ) = 0 <;> simp [productArgs, successiveDifferences, argumentOffset, h, sub_eq_add_neg]
theorem embedPlane_sub (y y' : RealPlane) : embedPlane (y - y') = embedPlane y - embedPlane y' := by
  simp [embedPlane]
theorem embedPlane_smul_unitX (s : ℝ) : embedPlane (s • unitX) = timeTranslate s := by
  simp [embedPlane, timeTranslate, unitX]
theorem smul_unitX_apply_zero (s : ℝ) : (s • unitX : RealPlane) 0 = s := by simp [unitX]
private theorem shifted_components {c η : ℝ} {q : ℕ} (hc : c ∈ productBoundFractions) (hη : 0 < η)
    {α : Fin (q + 1) → RealPlane → ℂ} {φ : Fin (q + 1) → RealPlane → ℝ} (h : LabelsProfilesInDisc c η α φ) {x : Fin
    (q + 1) → RealPlane} (hx : ∀ i, η / 2 ≤ successiveDiffs x i 0) : ComplexComponents (shiftedProducts x α φ) := by
  have slab (i) := SmallDiscProduct.product_in_slab hc hη (h i).1 (h i).2.1 (h i).2.2
  have time (i) {p} (hp : p ∈ supp (shiftedProducts x α φ i)) : |p 3 - x i 0| < η / 4 := by
    rw [shiftedProducts, MotionProofs.supp_actFn] at hp; obtain ⟨y, hy, rfl⟩ := hp
    rw [planeShift, EuclidMotion.transl_apply]; simpa [embedFour, PeriodicLattice.coordVec] using ((slab i).2 hy)
  have hmono : Monotone fun i => x i 0 := Fin.monotone_iff_le_succ.mpr fun i =>
    sub_nonneg.mp ((half_pos hη).le.trans (hx i))
  have disj (a b : Fin (q + 1)) (hab : a < b) :
      Disjoint (supp (shiftedProducts x α φ a)) (supp (shiftedProducts x α φ b)) := by
    let i : Fin q := ⟨a, by omega⟩
    have gap : η / 2 ≤ x b 0 - x a 0 := (hx i).trans (sub_le_sub (hmono (show i.succ ≤ b from hab)) le_rfl)
    refine Set.disjoint_left.2 fun p ha hb => ?_; linarith [(abs_lt.mp (time a ha)).2, (abs_lt.mp (time b hb)).1]
  exact ⟨Nat.succ_pos _, fun i => MotionProofs.actFn_mem_C1c _ (slab i).1, fun a b hab =>
    (lt_or_gt_of_ne hab).elim (disj a b) (fun h => (disj b a h).symm)⟩

private theorem planeShift_add (w v : RealPlane) (G : FreeSep) :
    (planeShift w).actFree ((planeShift v).actFree G) = (planeShift (w + v)).actFree G := by
  rw [planeShift, planeShift, planeShift, show embedFour (w + v) = embedFour w + embedFour v from
    map_add PlateSmearing.embedFourLinear w v]
  exact MotionMulRules.shiftFree_add _ _ _

private theorem shifted_mem {w : RealPlane} (hw : 0 ≤ w 0) (G : finCombIn upperHalf) :
    (planeShift w).actFree G.1 ∈ finCombIn upperHalf := by
  have ht : 0 ≤ 0 + embedFour w 3 := by simpa [embedFour, PeriodicLattice.coordVec] using hw
  exact MotionMulRules.finCombIn_mono (fun _ hx => ht.trans_lt hx)
    (MotionMulRules.shiftFree_mem_above (embedFour w) 0 G.2)

/-- Reconstruct the word starting at the first plate, keeping its common
translation separate. Both the vector and the vacuum kernel use this word. -/
private theorem real_word (σ : EuclidFunctionalWithRecon m S) (hE : SmallDiscProduct.Holds)
    {p c : ℝ} (hp : 0 < p) (hc : c ∈ productBoundFractions) {C : (RealPlane → ℝ) → ℝ}
    (hAll : ∀ φ ∈ realLabels, ProductBoundWith σ hp hc φ (C φ))
    {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {q : ℕ} {α : Fin (q + 1) → RealPlane → ℂ}
    {φ : Fin (q + 1) → RealPlane → ℝ} (h : LabelsProfilesInDisc c η α φ)
    (x : Fin (q + 1) → RealPlane) (hx : ∀ i, η / 2 ≤ successiveDiffs x i 0) : ∃ G : finCombIn upperHalf,
      TubeSemigroup.word σ q (σ.productOps η α φ)
        (fun i => embedPlane (successiveDiffs x i) - timeTranslate (η / 2)) = σ.recon.cls G ∧
      (planeShift (x 0 - (η / 4) • unitX)).actFree G.1 = complexTuple (shiftedProducts x α φ) := by
  obtain ⟨A, hA, hshift⟩ : ∃ A : finCombIn upperHalf, σ.alternatingVec _ (fun i => embedPlane
    (successiveDiffs x i) - timeTranslate (η / 2)) (Fin.tail (σ.productOps η α φ)) = σ.recon.cls A ∧
    (planeShift (x 0 + (η / 4) • unitX)).actFree A.1 = complexTuple (Fin.tail (shiftedProducts x α φ)) := by
      cases q with
      | zero => exact ⟨emptyComb, rfl, ((MotionMulRules.actFree_nil _).trans (entryProduct_zero _).symm)⟩
      | succ q =>
        obtain ⟨G, hG, hmove⟩ := real_word σ hE hp hc hAll h0 h1 (α := Fin.tail α) (φ := Fin.tail φ) (fun i => h i.succ)
          (Fin.tail x) (fun i => hx i.succ)
        let v := successiveDiffs x 0 - (η / 2) • unitX
        have hv : 0 ≤ v 0 := sub_nonneg.mpr ((smul_unitX_apply_zero _).trans_le (hx 0))
        refine ⟨⟨_, shifted_mem hv G⟩, ?_, ?_⟩
        · rw [alternatingVec, show embedPlane (successiveDiffs x 0) - timeTranslate (η / 2) = embedPlane v by
            simp only [v, embedPlane_sub, embedPlane_smul_unitX]]
          change σ.wedgeIntegralOp (embedPlane v) (TubeSemigroup.word σ _ (σ.productOps η (Fin.tail α) (Fin.tail φ))
            (fun i => embedPlane (successiveDiffs (Fin.tail x) i) - timeTranslate (η / 2))) = _
          rw [hG, TubeSemigroup.real_point σ v hv, readClass, dite_eq_left (shifted_mem hv G)]
        · change (planeShift _).actFree ((planeShift v).actFree G.1) = _
          have he : x 0 + (η / 4) • unitX + v = Fin.tail x 0 - (η / 4) • unitX := by
            change x 0 + (η / 4) • unitX + (Fin.tail x 0 - x 0 - (η / 2) • unitX) = _; module
          rwa [planeShift_add, he]
  obtain ⟨hm, hs⟩ := SmallDiscProduct.product_in_slab hc h0 (h 0).1 (h 0).2.1 (h 0).2.2
  have hY := MotionMulRules.prependComponent_mem (by positivity) hm hs A.2
  rw [OneInsertionOperator.prependComponent, OneInsertionOperator.liftTwice,
    show 2 * (η / 4) = η / 2 by ring] at hY
  refine ⟨⟨productTimesLifted η (α 0) (φ 0) A.1, hY⟩, ?_, ?_⟩
  · have hact := (hE m S σ p c hp hc (φ 0) (h 0).1 _ (hAll _ (h 0).1) η h0 h1 (α 0) (h 0).2.1 (h 0).2.2).1 _ A.2
    rw [TubeSemigroup.word, hA, ← OneInsertionOperator.reconClass_of_mem σ A.2]
    exact hact.trans (OneInsertionOperator.reconClass_of_mem σ hY)
  · let w := x 0 - (η / 4) • unitX; change (planeShift w).actFree (productTimesLifted _ _ _ _) = _
    have head : (planeShift w).actFree (singleComponent (liftedProduct η (α 0) (φ 0))) =
        singleComponent (shiftedProducts x α φ 0) := by
      have act (v : RealPlane) := TupleRules.actFree_complexTuple (planeShift v)
        (fun _ : Fin 1 => productFunction (α 0) (φ 0))
      rw [singleComponent, singleComponent, liftedProduct, ← TranslationRules.planeShift_time,
        ← act, planeShift_add, show w + (η / 4) • unitX = x 0 from sub_add_cancel _ _, act]
      rfl
    rw [productTimesLifted, TupleRules.actFree_freeMul, head, liftedElement, ← TranslationRules.planeShift_time,
      planeShift_add, show w + (η / 2) • unitX = x 0 + (η / 4) • unitX by unfold w; module, hshift,
      singleComponent, freeMul_complexTuple]
    exact complexTuple_congr (by simp [List.ofFn_fin_append, List.ofFn_succ]; rfl)
termination_by q
section Items
variable (σ : EuclidFunctionalWithRecon m S)
variable (hE : SmallDiscProduct.Holds)
include hE
variable (hO : IsOpen forwardTube) (hCv : Convex ℝ forwardTube)
variable (hI : MomentSymmetry.MotionInvariant S) {p c : ℝ}
variable (hp : 0 < p) (hc : c ∈ productBoundFractions) {C : (RealPlane → ℝ) → ℝ}
variable (hAll : ∀ φ ∈ realLabels, ProductBoundWith σ hp hc φ (C φ))
variable (hcone : σ.ConeCondition) (hvac : ‖σ.recon.vac‖ = 1) {η : ℝ}
include p c hp hc C hAll hcone η
include hO hCv in
theorem vectorBounds_of (h0 : 0 < η) (h1 : η ≤ 1) {n : ℕ} {α : Fin n → RealPlane → ℂ}
    {φ : Fin n → RealPlane → ℝ} (h : LabelsProfilesInDisc c η α φ) : VectorProperties σ η α φ := by
  let A := Fin.cons (α := fun _ => σ.space →L[ℂ] σ.space) 1 (σ.productOps η α φ)
  have hΨ (x) : σ.productVec η α φ x = TubeSemigroup.word σ n A (productArgs η x) := by
    simp [TubeSemigroup.word, A, productVec, Fin.tail_cons]
  have hdiff := (TubeSemigroup.word_bounds σ hcone n A).2
  have hset : shiftedForwardTube n η = productArgs η ⁻¹' (Set.pi univ fun _ => forwardTube) := by
    ext x
    simp only [shiftedForwardTube, mem_shiftedTuples_iff, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff]
  have hargs : Differentiable ℂ (fun x : Fin n → ℂ × ℂ => productArgs η x) := by
    simp_rw [productArgs_eq]
    exact ((successiveDifferences n).toContinuousLinearMap.differentiable).add (differentiable_const _)
  refine ⟨hset.symm ▸ (isOpen_set_pi finite_univ fun _ _ => hO).preimage hargs.continuous, ?_, ?_, ?_⟩
  · have hv : Convex ℝ (Set.pi univ fun _ : Fin n => forwardTube) := convex_pi fun _ _ => hCv
    rw [hset, show (productArgs η : (Fin n → ℂ × ℂ) → Fin n → ℂ × ℂ) =
        (fun x => successiveDifferences n x + argumentOffset n η) from funext (productArgs_eq η)]
    exact (hv.translate_preimage_left (argumentOffset n η)).linear_preimage
      ((successiveDifferences n).restrictScalars ℝ)
  · exact (hdiff.comp hargs.differentiableOn (by rw [hset]; exact fun _ hx => hx)).congr fun x _ => hΨ x
  · intro x hx
    cases n with
    | zero =>
      rw [entryProduct_zero]; exact ⟨emptyComb.2, (OneInsertionOperator.reconClass_of_mem σ emptyComb.2).symm⟩
    | succ q =>
      obtain ⟨G, hG, he⟩ := real_word σ hE hp hc hAll h0 h1 h x fun i => hx.2 i (Nat.succ_lt_succ i.isLt)
      let w := x 0 - (η / 4) • unitX
      have hw : 0 ≤ w 0 := sub_nonneg.mpr ((smul_unitX_apply_zero _).trans_le (hx.1 (Nat.succ_pos q)))
      have ha : productArgs η (fun a => embedPlane (x a)) 0 = embedPlane w := by
        simp [productArgs, w, embedPlane_sub, embedPlane_smul_unitX]
      have ht : Fin.tail (productArgs η fun a => embedPlane (x a)) =
          fun i => embedPlane (successiveDiffs x i) - timeTranslate (η / 2) := funext fun i => by
        simp [Fin.tail, productArgs, successiveDiffs, embedPlane_sub]; rfl
      rw [entryProduct, ← he]; refine ⟨shifted_mem hw G, ?_⟩
      rw [productVec, alternatingVec, ha, ht]; unfold TubeSemigroup.word at hG
      rw [hG]; exact TubeSemigroup.real_point σ w hw G
include hI hO hvac in
theorem kernelFormula_of (h0 : 0 < η) (h1 : η ≤ 1) {q : ℕ} {α : Fin (q + 1) → RealPlane → ℂ}
    {φ : Fin (q + 1) → RealPlane → ℝ} (h : LabelsProfilesInDisc c η α φ) : KernelFormula σ p η C α φ := by
  set B := σ.productOps η α φ with hBdef
  let Ξ := TubeSemigroup.word σ q B
  obtain ⟨hbound, hdiff⟩ := TubeSemigroup.word_bounds σ hcone q B
  have hK (v) : σ.productKernel η α φ v = ⟪σ.recon.vac, Ξ fun i => v i - timeTranslate (η / 2)⟫_ℂ := rfl
  have hpow (v) : v ∈ shiftedForwardTubePow q η ↔ ∀ i, v i - timeTranslate (η / 2) ∈ forwardTube := by
    simp [shiftedForwardTubePow, translatedPower, Set.mem_pi, Set.image_add_left, neg_add_eq_sub]
  refine ⟨?_, @fun v hv => ?_, @fun y hy => ?_⟩
  · let D : (Fin q → ℂ × ℂ) → (Fin q → ℂ × ℂ) := fun v i => v i - timeTranslate (η / 2)
    have hD : Differentiable ℂ D := differentiable_pi.2 fun i => (differentiable_apply i).sub_const _
    have hmap : MapsTo D (shiftedForwardTubePow q η) (Set.pi univ fun _ => forwardTube) :=
      fun v hv i _ => (hpow v).1 hv i
    have hset : shiftedForwardTubePow q η = D ⁻¹' (Set.pi univ fun _ => forwardTube) := by
      ext v; simp [Set.mem_pi, hpow, D]
    refine holomorphicOnTuples_iff_differentiableOn.2 ⟨hset.symm ▸
      (isOpen_set_pi finite_univ fun _ _ => hO).preimage hD.continuous, ?_⟩
    exact (((innerSL ℂ σ.recon.vac).differentiable.differentiableOn.comp
      (hdiff.comp hD.differentiableOn hmap) (mapsTo_univ _ _))).congr fun v _ => hK v
  · have h2 := hbound (fun i => v i - timeTranslate (η / 2)) (fun i _ => ((hpow v).1 hv) i)
    rw [hvac, mul_one] at h2; rw [hK]
    calc ‖⟪σ.recon.vac, Ξ fun i => v i - timeTranslate (η / 2)⟫_ℂ‖
        ≤ ‖σ.recon.vac‖ * ‖Ξ fun i => v i - timeTranslate (η / 2)‖ := norm_inner_le_norm _ _
      _ = ‖Ξ fun i => v i - timeTranslate (η / 2)‖ := by rw [hvac, one_mul]
      _ ≤ ∏ i, ‖B i‖ := h2
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ =>
        (hE m S σ p c hp hc (φ a) (h a).1 _ (hAll _ (h a).1) η h0 h1 (α a) (h a).2.1 (h a).2.2).2
  · have eqP : productsOfShiftedProfiles y α φ = shiftedProducts y α φ := funext fun a =>
      (ProductMotions.shift_product _ _ (y a)).symm
    obtain ⟨G, hG, he⟩ := real_word σ hE hp hc hAll h0 h1 h y hy
    refine ⟨by rw [eqP]; exact shifted_components hc h0 h hy, ?_⟩
    rw [eqP, ← he, hK]; change centeredFnFree S ((planeShift _).actFree G.1) = ⟪σ.recon.cls emptyComb, _⟫_ℂ
    rw [planeShift, (hI G.1).1, show Ξ _ = _ from hG, σ.recon.inner_cls]
    change centeredFnFree S G.1 = centeredFnFree S (freeMul (flipConj (toFree [])) _)
    rw [MotionMulRules.flipConj_nil, MotionMulRules.freeMul_nil_left]
end Items
theorem holds_of (hE : SmallDiscProduct.Holds) (hI : MomentSymmetry.ReductionHolds) :
    Holds := fun m S d η h0 h1 δ hδ j => by
  obtain ⟨hO, hCv⟩ := TubeSemigroup.forwardTube_open_convex
  have hAll (ψ) (hψ : ψ ∈ realLabels) :
      ProductBoundWith d.base.sigma d.base.expo_pos d.base.frac_mem ψ (labelConstExt d ψ) := by
    simp only [labelConstExt, dite_eq_left hψ]; exact d.base.boundWith_labelConst ⟨ψ, hψ⟩
  have hdisc {n : ℕ} (φ : Fin n → realLabels) : LabelsProfilesInDisc d.base.frac η
    (fun _ => ofRealFun (δ j)) (fun i => (φ i).1) := fun i => ⟨(φ i).2, hδ.ofRealFun_mem h0 j⟩
  exact ⟨fun n φ => vectorBounds_of d.base.sigma hE hO hCv d.base.expo_pos d.base.frac_mem
      hAll d.base.cone h0 h1 (hdisc φ),
    fun q φ => kernelFormula_of d.base.sigma hE hO (hI m S d.base.sigma).2 d.base.expo_pos d.base.frac_mem
      hAll d.base.cone (MotionMulRules.vac_norm d.base.sigma) h0 h1 (hdisc φ)⟩
end YangMills.Construction.EuclideanFunctionals.PlateVectorsProduct
