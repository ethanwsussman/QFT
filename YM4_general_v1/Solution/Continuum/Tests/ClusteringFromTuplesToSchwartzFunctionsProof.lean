import Solution.Moments.Correlations.FactsOfAReflectionProof  import Solution.Continuum.Schwinger.SharpNormOnFunctionsOfClassC1  import Solution.Gibbs.Reflection.ReflectionFormsAndContraction  set_option autoImplicit false
section  open scoped ComplexConjugate Classical  namespace YangMills.Construction.ReflectionPositivityFromValues
def IsFormPositive (σ : TestSpaces.SepTuple → ℝ) : Prop := ∀ F : ReflectionPositivity.TupleForm.PositiveSpan, (WightmanReconstruction.linearExtension σ (SeparatedTuples.formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1)).im = 0 ∧ 0 ≤ (WightmanReconstruction.linearExtension σ (SeparatedTuples.formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1)).re
def Statement : Prop := ∀ (σ : TestSpaces.SepTuple → ℝ) (S : ConfigSpace.FlatSequence), TestSpaces.IsSepFunctional σ → TestSpaces.IsSchwingerFamily σ S → IsFormPositive σ → ConfigSpace.IsOSPositive S
end YangMills.Construction.ReflectionPositivityFromValues  namespace YangMills.Construction.AdmissibleForm  open ConfigSpace  open SeparatedTuples (pushList)
theorem pushList_timeReflection {q : ℕ} (X : Fin q → (Fin 4 → ℝ) → ℝ) : pushList TimeAxis.timeReflection (List.ofFn X) = List.ofFn (Motions.reflectTuple X) := by rw [pushList, List.map_ofFn, ReflectionPositivity.LatticeScalarProduct.invMap_timeReflection]; congr 1; funext i; simp only [Function.comp_apply, Motions.reflectTuple]; rw [Motions.reflectFun_eq]; rfl
end YangMills.Construction.AdmissibleForm  namespace YangMills.Construction.WightmanReconstruction  open TestSpaces Motions  open TupleLists (ofList toList ofList_toList)  open SeparatedTuples (push pushList)
abbrev Tuple (n : ℕ) := Fin n → (Fin 4 → ℝ) → ℝ
variable {p q : ℕ} {X : Tuple p} {Y : Tuple q}
def Good {p : ℕ} (x : Tuple p) := x ∈ disjointSupportTuples upperHalfSpace p ∧ HasSmoothComponents upperHalfSpace x
noncomputable def Good.list (hX : Good X) : SeparatedTuples.SepTuple := toList ⟨p, X, fun i => ⟨(hX.1.1 i).1,(hX.1.1 i).2.1,Set.subset_univ _⟩, hX.1.2⟩
theorem Good.supported (hX : Good X) : hX.list ∈ smoothSupportedIn upperHalfSpace := by constructor <;> intro f hf <;> obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hf; · { exact (hX.2 i).2.2 }; · { exact hX.2 i }
theorem Good.join (hX : Good X) (hY : Good Y) (Z : SepTupleOfCard (p+q)) (hZ : Z.1 = concatTuple (reflectTuple X) Y) : ofList (SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection hX.list) hY.list) = ⟨_,Z⟩ := by have hl : (toList ⟨_, Z⟩).1 = List.ofFn (reflectTuple X) ++ hY.list.1 := (congrArg List.ofFn hZ).trans (List.ofFn_fin_append (reflectTuple X) Y); have h₂ := (toList ⟨_,Z⟩).2; rw [hl] at h₂; have he : (push TimeAxis.timeReflection hX.list).1 = List.ofFn (reflectTuple X) := (by have e : pushList TimeAxis.timeReflection hX.list.1 = List.ofFn (reflectTuple X) := AdmissibleForm.pushList_timeReflection X; have hd : SeparatedTuples.IsDisjointlySupported (pushList TimeAxis.timeReflection hX.list.1) := e.symm ▸ ⟨fun f hf => h₂.1 f (List.mem_append_left _ hf), (List.pairwise_append.1 h₂.2).1⟩; rwa [push,dif_pos hd]); rw [(show SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection hX.list) hY.list = toList ⟨_,Z⟩ from Subtype.ext (by rw [SeparatedTuples.SepTuple.juxt_val (show SeparatedTuples.SepTuple.Composable (push TimeAxis.timeReflection hX.list) hY.list from fun f hf g hg => (List.pairwise_append.1 h₂.2).2.2 f (he ▸ hf) g hg), he, hl])),ofList_toList]
end YangMills.Construction.WightmanReconstruction  namespace YangMills.Construction.ReflectionPositivityFromValues  open ConfigSpace (FlatSequence zeroOfDegree)  open SeparatedTuples (SepTuple push pushSpan pushList formalMul basisVec supportedIn)
theorem evalAt_zero_fn {σ : TestSpaces.SepTuple → ℝ} {S : FlatSequence} (hS : TestSpaces.IsSchwingerFamily σ S) {n : ℕ} : S.evalAt (zeroOfDegree n) = 0 := by
  rw [S.evalAt_of_mem (show zeroOfDegree n ∈ TestSpaces.flatSchwartzSet n from (TestSpaces.Elementary.flatSubmodule n).zero_mem)]
  cases n with
  | zero => exact hS.2 _
  | succ m => exact map_zero (hS.1 (m+1) (Nat.succ_pos _)).1.toLinearMap
-- Form
theorem sepTupleReflectionPositive_of_isFormPositive {σ : TestSpaces.SepTuple → ℝ} (h : IsFormPositive σ) : TestSpaces.SepTupleReflectionPositive σ := by
  intro I _ c X Z hX hZ; have hg (i) : WightmanReconstruction.Good (X i).2.1 := ⟨(X i).2.2,hX i⟩; let L : I → SepTuple := fun i => (hg i).list; have hL : ∀ i, L i ∈ supportedIn TimeAxis.upperHalfSpace := fun i => (hg i).supported.1; let F : ReflectionPositivity.TupleForm.PositiveSpan := ⟨∑ ι, c ι • basisVec (L ι), Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨L ι, hL ι⟩, rfl⟩)⟩; have hjuxt (i j : I) : TupleLists.ofList (SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection (L i)) (L j)) = ⟨_, Z i j⟩ := (hg i).join (hg j) _ (hZ i j)
  suffices hF : WightmanReconstruction.linearExtension σ
      (formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1) = ∑ ι, ∑ ι', conj (c ι) * c ι' * (σ ⟨_, Z ι ι'⟩ : ℂ) by simpa only [hF] using h F
  have hr : ReflectionPositivity.TupleForm.reflectConj F = ∑ ι, conj (c ι) • basisVec (push TimeAxis.timeReflection (L ι)) := (by change pushSpan TimeAxis.timeReflection (SeparatedTuples.conjugation (∑ ι, c ι • basisVec (L ι))) = _; rw [SeparatedTuples.conjugation_sum, map_sum]; exact Finset.sum_congr rfl fun ι _ => by rw [map_smul, pushSpan, SeparatedTuples.linearExtend_basisVec]); rw [hr]; change WightmanReconstruction.linearExtension σ (formalMul _ (∑ ι, c ι • basisVec (L ι))) = _; rw [SeparatedTuples.formalMul_sum, map_sum]; refine Finset.sum_congr rfl fun ι _ => ?_; rw [map_sum]; exact Finset.sum_congr rfl fun ι' _ => by rw [map_smul, WightmanReconstruction.linearExtension, SeparatedTuples.linearExtend_basisVec, hjuxt, smul_eq_mul]
open ConfigSpace
/-- The OS pairing only sees degrees in the two supports, also after translating the right test. Both positivity and clustering use this finite sum. -/ theorem pairing_eq_sum {σ : TestSpaces.SepTuple → ℝ} {S : FlatSequence} (hSch : TestSpaces.IsSchwingerFamily σ S) {Φ Ψ : PosTimeSeq} (hΦ : Φ.IsFinitelySupported) (hΨ : Ψ.IsFinitelySupported) (g : (q : ℕ) → Config q → ℂ) (hg : ∀ q, (Ψ q).1 = zeroOfDegree q → g q = zeroOfDegree q) : S.reflectionPairing (fun i => (Φ i).1) g = ∑ i ∈ hΦ.toFinset, ∑ j ∈ hΨ.toFinset, S.evalAt (TestSpaces.tensorFun (Motions.reflectConj (Φ i).1) (g j)) := by
  rw [← Finset.sum_product', FlatSequence.reflectionPairing]; refine finsum_eq_sum_of_support_subset _ ?_; rintro ⟨i,j⟩ h
  exact Finset.mem_product.mpr ⟨hΦ.mem_toFinset.mpr fun hi => h (by
    simp only [hi,ConditionDomains.flipConj_zeroOfDegree,ConditionDomains.tensorFn_zero_left,evalAt_zero_fn hSch]),
    hΨ.mem_toFinset.mpr fun hj => h (by
    simp only [hg j hj,ConditionDomains.tensorFn_zero_right,evalAt_zero_fn hSch])⟩
theorem statement_holds (hD : TestSpaces.TestSpaceFacts.Statement) : Statement := by intro σ S hσ hSch hF Φ hΦ; obtain ⟨k, c, hb⟩ := TestSpaces.bounds_of_schwinger_family hσ hSch; have h := TestSpaces.SchwartzPassage.finite_positive hD hb (sepTupleReflectionPositive_of_isFormPositive hF) (fun q : ↥hΦ.toFinset => q.val) (fun q => (Φ q).1) (fun q => (Φ q).2); rw [pairing_eq_sum hSch hΦ hΦ _ (fun _ h => h)]; simpa only [← Finset.sum_coe_sort hΦ.toFinset] using! h
end YangMills.Construction.ReflectionPositivityFromValues  end  section  open Filter Topology  namespace YangMills.Construction.WightmanReconstruction
def IsTranslationInvariant (σ : TestSpaces.SepTuple → ℝ) : Prop := ∀ y : Fin 4 → ℝ, IsMotionInvariant σ (UpperHalfTensors.translateMotion y)
def TupleClusteringAlong (σ : TestSpaces.SepTuple → ℝ) (v : Fin 4 → ℝ) : Prop := ∀ A ∈ smoothSupportedIn TestSpaces.upperHalfSpace, ∀ B ∈ smoothSupportedIn TestSpaces.upperHalfSpace, Tendsto (fun t : ℝ => σ (TupleLists.ofList (SeparatedTuples.SepTuple.juxt (SeparatedTuples.push TimeAxis.timeReflection A) (SeparatedTuples.push (SeparatedTuples.translate (t • v)) B)))) atTop (𝓝 (σ (TupleLists.ofList (SeparatedTuples.push TimeAxis.timeReflection A)) * σ (TupleLists.ofList B)))
def SchwingerClusteringAlong (S : ConfigSpace.FlatSequence) (v : Fin 4 → ℝ) : Prop := ∀ f g : ConfigSpace.PosTimeSeq, ConfigSpace.PosTimeSeq.IsFinitelySupported f → ConfigSpace.PosTimeSeq.IsFinitelySupported g → Tendsto (fun t : ℝ => S.reflectionPairing (fun q => (f q).1) fun q => ConfigSpace.shiftAct (t • v) (g q).1) atTop (𝓝 ((∑ᶠ q : ℕ, S.evalAt (Motions.reflectConj (f q).1)) * ∑ᶠ q : ℕ, S.evalAt (g q).1))
def ClusteringTransfer.Statement : Prop := ∀ (σ : TestSpaces.SepTuple → ℝ) (S : ConfigSpace.FlatSequence) (v : Fin 4 → ℝ), TestSpaces.IsSepFunctional σ → IsTranslationInvariant σ → ReflectionPositivityFromValues.IsFormPositive σ → TestSpaces.IsSchwingerFamily σ S → v ∈ ConfigSpace.zeroTimeHyperplane → TupleClusteringAlong σ v → SchwingerClusteringAlong S v
end YangMills.Construction.WightmanReconstruction  end  section  open scoped ComplexConjugate ComplexOrder Classical  open Filter Topology  noncomputable section  namespace YangMills.Construction.WightmanReconstruction  open TestSpaces TestSpaces.SchwartzPassage TestSpaces.TestSpaceFacts Motions HilbertSpaceBasics UpperHalfTensors
abbrev Test (n : ℕ) := PointTuple n → ℂ
abbrev Maps := (n : ℕ) → flatSchwartzSet n → ℂ
variable {σ : SepTuple → ℝ} {T : Maps} {k : ℕ → ℕ} {c : ℕ → ℝ}
structure Data (σ : SepTuple → ℝ) (T : Maps) (k : ℕ → ℕ) (c : ℕ → ℝ) : Prop where
  dense : TestSpaceFacts.Statement
  carry : SchwingerPropertiesTransfer
  bound : IsBoundedExtensionFamily σ T k c
  pos : SepTupleReflectionPositive σ
  inv : IsTranslationInvariant σ
variable (H : Data σ T k c) {p q : ℕ} {f f' : Test p} {g g' : Test q}
def val (T : Maps) {p : ℕ} (f : Test p) := SchwartzPassage.extendByZero T p f
def pair (T : Maps) {p q : ℕ} (f : Test p) (g : Test q) := val T (tensorFun (reflectConj f) g)
def size (T : Maps) {p : ℕ} (f : Test p) := Real.sqrt (pair T f f).re
open ConfigSpace (shiftAct)  include H
theorem Data.mem (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) : tensorFun (reflectConj f) g ∈ flatSchwartzSet (p+q) := (reflectConj_tensorFun_mem_and_le H.dense hf hg).1
theorem Data.sub (hf : IsPositiveTimeTest p f) (hf' : IsPositiveTimeTest p f') : IsPositiveTimeTest p (f - f') := (positiveTimeSubmodule p).sub_mem hf hf'
theorem Data.smul (hf : IsPositiveTimeTest p f) (a : ℂ) : IsPositiveTimeTest p (a • f) := by exact (positiveTimeSubmodule p).smul_mem a hf
theorem Data.pair_smul (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) (a b : ℂ) : pair T (a • f) (b • g) = conj a * b * pair T f g := by
  have h := H.mem hf hg
  have e : tensorFun (reflectConj (a • f)) (b • g) = (conj a * b) • tensorFun (reflectConj f) g :=
    funext fun x => by simp [tensorFun, reflectConj]; ring
  have he := e ▸ H.mem (H.smul hf a) (H.smul hg b); unfold pair val; rw [e, extendByZero_of_mem he, extendByZero_of_mem h]; exact map_smul (H.bound (p+q)).1.toLinearMap (conj a * b) ⟨_, h⟩
/-- Apply positivity to just the two selected tests, allowing unequal degrees. -/ theorem Data.cauchy (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) : ‖pair T f g‖ ≤ size T f * size T g := by
  let d : Bool → ℕ := fun b => if b then p else q
  let F : ∀ b, Test (d b) := fun b => match b with
    | true => f
    | false => g
  have hF (b) : IsPositiveTimeTest (d b) (F b) := by cases b; exact hg; exact hf
  let B (x y : Bool → ℂ) := ∑ i, ∑ j, conj (x i) * y j * pair T (F i) (F j)
  suffices hb : IsPosSemidef B by simpa [formSeminorm, B, Fintype.sum_bool, F, size] using (hb.norm_le_formSeminorm_mul (fun i => if i then 1 else 0) (fun i => if i then 0 else 1))
  exact ⟨(by constructor <;> intros <;> simp [B] <;> ring), fun x => (by have h := finite_positive H.dense H.bound H.pos d _ (fun i => H.smul (hF i) (x i)); exact (show B x x = ∑ i, ∑ j, pair T (x i • F i) (x j • F j) from Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (H.pair_smul (hF i) (hF j) _ _).symm).symm ▸ Complex.le_def.mpr ⟨h.2,h.1.symm⟩)⟩
theorem Data.size_shift (hg : IsPositiveTimeTest q g) {w : Fin 4 → ℝ} (hw : w 3 = 0) : size T (shiftAct w g) = size T g := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [show shiftAct w g = g from funext fun _ => congrArg g (Subsingleton.elim _ _)]
  have hinv : SepTupleInvariant σ (q+q) (translateMotion w) := (by rintro X ⟨_, _⟩ _ rfl; exact H.inv w ⟨_,X⟩); have hm := H.mem hg hg; obtain ⟨hm', e⟩ := ((H.carry σ T k c H.bound) (q+q) (by omega) ⟨_,hm⟩).1 (translateMotion w) hinv
  have eq : tensorFun (reflectConj (shiftAct w g)) (shiftAct w g) = actOnFun (translateMotion w) (tensorFun (reflectConj g) g) := funext fun x => by rw [actOnFun_translateMotion]; unfold tensorFun reflectConj shiftAct; congr 3; funext i; show timeReflect (x _ ) - w = timeReflect (x _ - w); funext μ; fin_cases μ <;> simp [timeReflect, hw]
  unfold size pair val; rw [eq, extendByZero_of_mem hm', e, extendByZero_of_mem hm]
omit H
def Combo {p : ℕ} (f : Test p) : Prop := ∃ (m : ℕ) (a : Fin m → ℂ) (X : Fin m → Tuple p), (∀ i, Good (X i)) ∧ f = tensorCombination a X
def vac : Test 0 := fun _ => 1
theorem vac_pos : IsPositiveTimeTest 0 vac := positiveTimeTest_zero _
theorem pair_vac (T : Maps) (f : Test p) : pair T f vac = val T (reflectConj f) := by unfold pair; rw [(show tensorFun (reflectConj f) vac = reflectConj f from funext fun x => mul_one _)]
theorem vac_pair (T : Maps) (g : Test q) : pair T vac g = val T g := tensorFun_of_left_fin_zero (P := fun n a => val T a = val T g) (reflectConj vac) g (by rw [show scalarTensorLeft (reflectConj vac 0) g = g by funext; simp [scalarTensorLeft, reflectConj, vac]])
def corr (T : Maps) {p q : ℕ} (f : Test p) (g : Test q) (w : Fin 4 → ℝ) := pair T f (shiftAct w g) - pair T f vac * pair T vac g
include H
theorem Data.bound_corr (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) {w : Fin 4 → ℝ} (hw : w 3 = 0) : ‖corr T f g w‖ ≤ size T f * size T g * (1 + size T vac ^ 2) := by have h := H.cauchy hf (TestFunctionOps.shift_pos hw hg); rw [H.size_shift hg hw] at h; exact (norm_sub_le _ _).trans ((add_le_add h (show _ ≤ size T f * size T vac * (size T vac * size T g) from (by rw [norm_mul]; exact mul_le_mul (H.cauchy hf vac_pos) (H.cauchy vac_pos hg) (norm_nonneg _) (by unfold size; positivity)))).trans (le_of_eq (by ring)))
theorem Data.pair_sub_left (hf : IsPositiveTimeTest p f) (hf' : IsPositiveTimeTest p f') (hg : IsPositiveTimeTest q g) : pair T (f - f') g = pair T f g - pair T f' g := by unfold pair val; rw [← extendByZero_sub H.bound (H.mem hf hg) (H.mem hf' hg)]; congr 1; funext x; simp [tensorFun, reflectConj, sub_mul]
theorem Data.pair_sub_right (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) (hg' : IsPositiveTimeTest q g') : pair T f (g - g') = pair T f g - pair T f g' := by unfold pair val; rw [← extendByZero_sub H.bound (H.mem hf hg) (H.mem hf hg')]; congr 1; funext x; simp [tensorFun, mul_sub]
theorem Data.approx (hf : IsPositiveTimeTest p f) {ε : ℝ} (hε : 0 < ε) : ∃ f' : Test p, Combo f' ∧ IsPositiveTimeTest p f' ∧ size T (f - f') ≤ ε := by
  obtain ⟨-, hk, hc, -, -⟩ := H.bound (p+p); set δ := ε / Real.sqrt (c (p+p) + 1); have hd : 0 < δ := (by unfold δ; positivity); obtain ⟨m,a,X,hX,hclose⟩ := exists_tensorCombination_close H.dense hf hk hd; let f' := tensorCombination a X; have hf' : IsPositiveTimeTest p f' := tensorCombination_positiveTimeTest a hX; obtain ⟨hm,hb⟩ := reflectConj_tensorFun_mem_and_le H.dense (H.sub hf hf') (H.sub hf hf'); refine ⟨f',⟨m,a,X,hX,rfl⟩,hf', Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩⟩
  have h := norm_extendByZero_le H.bound hm (sq_nonneg δ) (by
    rw [sq, ENNReal.ofReal_mul hd.le]
    exact (hb _ hk).trans (mul_le_mul' hclose hclose))
  refine (Complex.re_le_norm _).trans (h.trans ?_); unfold δ; rw [div_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
/-- Choose the second approximation after the first. The constants in the two applications of Cauchy–Schwarz then involve only fixed tests. -/ theorem Data.transfer {v : Fin 4 → ℝ} (hv : v 3 = 0) (hc : ∀ a : Test p, Combo a → ∀ b : Test q, Combo b → Tendsto (fun t : ℝ => corr T a b (t • v)) atTop (𝓝 0)) (hf : IsPositiveTimeTest p f) (hg : IsPositiveTimeTest q g) : Tendsto (fun t : ℝ => corr T f g (t • v)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let D (n : ℕ) (a : Test n) := size T a * (1 + size T vac ^ 2); have hd (n) (a : Test n) : 0 ≤ D n a := (by unfold D size; positivity); have hd' (n) (a : Test n) : 0 < ε / 3 / (D n a + 1) := div_pos (by positivity) (by linarith [hd n a]); obtain ⟨f',hf'c,hf',h₁⟩ := H.approx hf (hd' _ g); obtain ⟨g',hg'c,hg',h₂⟩ := H.approx hg (hd' _ f'); obtain ⟨r,hr⟩ := Metric.tendsto_atTop.mp (hc _ hf'c _ hg'c) (ε/3) (by positivity); refine ⟨r, fun t ht => ?_⟩; have hw : (t • v) 3 = 0 := (by simp [hv]); have bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ ε / 3 / (y + 1)) : x * y ≤ ε / 3 := by rw [le_div_iff₀ (by positivity)] at h; linarith
  have hA : ‖corr T (f-f') g (t • v)‖ ≤ ε / 3 := (H.bound_corr (H.sub hf hf') hg hw).trans (by rw [mul_assoc]; exact bound (Real.sqrt_nonneg _) (hd _ _) h₁); have hB : ‖corr T f' (g-g') (t • v)‖ ≤ ε / 3 := (H.bound_corr hf' (H.sub hg hg') hw).trans (by rw [mul_comm (size T f'), mul_assoc]; exact bound (Real.sqrt_nonneg _) (hd _ _) h₂); have hC := hr t ht; rw [dist_zero_right] at hC ⊢
  suffices eq : corr T f g (t • v) = corr T (f-f') g (t • v) + corr T f' (g-g') (t • v) + corr T f' g' (t • v) from eq.symm ▸ (norm_add₃_le ..).trans_lt (by linarith)
  unfold corr
  rw [H.pair_sub_left hf hf' (TestFunctionOps.shift_pos hw hg), H.pair_sub_left hf hf' vac_pos, show shiftAct (t • v) (g-g') = shiftAct (t • v) g - shiftAct (t • v) g' from rfl, H.pair_sub_right hf' (TestFunctionOps.shift_pos hw hg) (TestFunctionOps.shift_pos hw hg'), H.pair_sub_right vac_pos hg hg']
  ring
omit H  open SeparatedTuples (push pushList)  open ReflectionPositivity.FormProperties (juxt_nil nil_juxt)  variable {X : Tuple p} {Y : Tuple q}
def moved (w : Fin 4 → ℝ) (X : Tuple p) : Tuple p := fun i u => X i (u-w)
theorem Good.moved_good {w : Fin 4 → ℝ} (hw : w 3 = 0) (hX : Good X) : Good (moved w X) := by
  have he (i) : tsupport (moved w X i) = (Homeomorph.subRight w) ⁻¹' tsupport (X i) := tsupport_comp_eq_preimage _ (Homeomorph.subRight w)
  have hs : HasSmoothComponents upperHalfSpace (moved w X) := fun i => ⟨(hX.2 i).1.comp (contDiff_id.sub contDiff_const), ((hX.2 i).2.1.comp_homeomorph (Homeomorph.subRight w)), by
    · rw [he]; intro y hy; have : 0 < (y-w) 3 := (hX.2 i).2.2 hy; exact show 0 < y 3 by simpa [hw] using this⟩
  refine ⟨⟨fun i => ⟨(hs i).1.of_le (by simp), (hs i).2⟩, fun i j hij => (show Disjoint (tsupport (moved w X i)) (tsupport (moved w X j)) from ?_)⟩, hs⟩; rw [he,he]; exact (hX.1.2 hij).preimage _
theorem Good.moved_list {w : Fin 4 → ℝ} (hw : w 3 = 0) (hX : Good X) : (hX.moved_good hw).list = push (SeparatedTuples.translate w) hX.list := by have he : pushList (SeparatedTuples.translate w) hX.list.1 = (hX.moved_good hw).list.1 := (by rw [SeparatedTuples.pushList_translate]; change (List.ofFn X).map _ = List.ofFn _; rw [List.map_ofFn]; rfl); rw [push,dif_pos (he.symm ▸ (hX.moved_good hw).list.2 : SeparatedTuples.IsDisjointlySupported (pushList (SeparatedTuples.translate w) hX.list.1))]; exact Subtype.ext he.symm
include H
theorem Data.pair_sum {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) {X : Fin m → Tuple p} {Y : Fin n → Tuple q} (hX : ∀ i, Good (X i)) (hY : ∀ j, Good (Y j)) : pair T (tensorCombination a X) (tensorCombination b Y) = ∑ i, ∑ j, conj (a i) * b j * (σ (TupleLists.ofList (SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection (hX i).list) (hY j).list)) : ℂ) := by have hc (i j) := TestFunctionOps.reflected_product (hX i).1 (hX i).2 (hY j).1 (hY j).2; unfold pair val; rw [pairing_tensorCombinations H.bound a b hc]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(hX i).join (hY j) ⟨_, (hc i j).1⟩ rfl]
theorem Data.combo {v : Fin 4 → ℝ} (hv : v 3 = 0) (hcl : TupleClusteringAlong σ v) (f : Test p) (hf : Combo f) (g : Test q) (hg : Combo g) : Tendsto (fun t : ℝ => corr T f g (t • v)) atTop (𝓝 0) := by
  obtain ⟨m,a,X,hX,rfl⟩ := hf; obtain ⟨n,b,Y,hY,rfl⟩ := hg; let Z : Fin 1 → Tuple 0 := fun _ i => i.elim0; have hz : ∀ i, Good (Z i) := fun _ => ⟨⟨fun i => i.elim0,fun i => i.elim0⟩, fun i => i.elim0⟩; have hn (i) : (hz i).list = SeparatedTuples.SepTuple.nil := Subtype.ext (by change List.ofFn _ = []; simp); have he : vac = tensorCombination (fun _ : Fin 1 => 1) Z := funext fun x => by simp [vac, tensorCombination, tensorProd]
  have e (t : ℝ) : pair T (tensorCombination a X) (shiftAct (t • v) (tensorCombination b Y)) = ∑ i, ∑ j, conj (a i) * b j * (σ (TupleLists.ofList (SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection (hX i).list) (push (SeparatedTuples.translate (t • v)) (hY j).list))) : ℂ) := (by have hw : (t • v) 3 = 0 := (by simp [hv]); change pair T _ (tensorCombination b (fun j => moved (t • v) (Y j))) = _; rw [H.pair_sum a b hX (fun j => (hY j).moved_good hw)]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Good.moved_list hw (hY j)]); unfold corr
  suffices h : Tendsto (fun t : ℝ => pair T (tensorCombination a X) (shiftAct (t • v) (tensorCombination b Y))) atTop
      (𝓝 (pair T (tensorCombination a X) vac * pair T vac (tensorCombination b Y))) by
    simpa using h.sub_const (pair T (tensorCombination a X) vac * pair T vac (tensorCombination b Y))
  rw [he, H.pair_sum a _ hX hz, H.pair_sum _ b hz hY]; simp only [Fintype.sum_unique, map_one, mul_one, one_mul, Finset.sum_mul_sum, e]; refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_; have h := (Complex.continuous_ofReal.tendsto _).comp (hcl _ (hX i).supported _ (hY j).supported)
  rw [hn default, SeparatedTuples.push_nil, juxt_nil, nil_juxt]; convert h.const_mul (conj (a i) * b j) using 2
  · rfl
  push_cast; ring
omit H  open ConfigSpace  variable {S : FlatSequence}
theorem term {σ : TestSpaces.SepTuple → ℝ} {k : ℕ → ℕ} {c : ℕ → ℝ} (H : Data σ S k c) {v : Fin 4 → ℝ} (hv : v 3 = 0) (hcl : TupleClusteringAlong σ v) {p q : ℕ} (f : flatOffPosTimeAt p) (g : flatOffPosTimeAt q) : Tendsto (fun t : ℝ => S.evalAt (TestSpaces.tensorFun (Motions.reflectConj f.1) (shiftAct (t • v) g.1))) atTop (𝓝 (S.evalAt (Motions.reflectConj f.1) * S.evalAt g.1)) := by have h := H.transfer (f := f.1) (g := g.1) hv (H.combo hv hcl) f.2 g.2; unfold corr at h; simp only [pair_vac, vac_pair] at h; have heq := h.add_const (val S (reflectConj f.1) * val S g.1); simpa only [sub_add_cancel, zero_add, pair] using! heq
theorem ClusteringTransfer.proof (hD : TestSpaceFacts.Statement) (hC : SchwingerPropertiesTransfer) : ClusteringTransfer.Statement := by
  intro σ S v hσ hinv hpos hSch hv hcl Φ Ψ hΦ hΨ; obtain ⟨k, c, hB⟩ := bounds_of_schwinger_family hσ hSch; have H : Data σ S k c := ⟨hD,hC,hB,ReflectionPositivityFromValues.sepTupleReflectionPositive_of_isFormPositive hpos,hinv⟩; have hz := fun n => ReflectionPositivityFromValues.evalAt_zero_fn hSch (n := n); let A := hΦ.toFinset; let B := hΨ.toFinset; have hL : (Function.support fun i => S.evalAt (Motions.reflectConj (Φ i).1)) ⊆ ↑A := fun {i} hi => by exact hΦ.mem_toFinset.mpr fun he => hi (by simp only [he,ConditionDomains.flipConj_zeroOfDegree,hz])
  have hR : (Function.support fun j => S.evalAt (Ψ j).1) ⊆ ↑B := (by exact @fun j hj => hΨ.mem_toFinset.mpr fun he => hj (by simp only [he,hz])); have he (t : ℝ) : S.reflectionPairing (fun i => (Φ i).1) (fun j => shiftAct (t • v) (Ψ j).1) = ∑ i ∈ A, ∑ j ∈ B, S.evalAt (TestSpaces.tensorFun (Motions.reflectConj (Φ i).1) (shiftAct (t • v) (Ψ j).1)) := (by exact ReflectionPositivityFromValues.pairing_eq_sum hSch hΦ hΨ _ (fun j hj => by rw [hj,ConditionDomains.shiftAct_zeroOfDegree])); simp only [he, finsum_eq_sum_of_support_subset _ hL, finsum_eq_sum_of_support_subset _ hR, Finset.sum_mul_sum]; exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => term H hv hcl (Φ i) (Ψ j)
