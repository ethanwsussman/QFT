import Solution.Response.Schwinger.BoundsAndContinuityOfTheMomentsProof  import Solution.Continuum.Symmetry.TopFrequencyOfTheHarmonics  set_option autoImplicit false
section  open YangMills.Construction.ReflectionPositivity.AxisMirror  open scoped ComplexConjugate  namespace YangMills.Construction.EuclideanFunctionals  namespace InsertionForm
theorem re_mem_C1c {h : R4 → ℂ} (hh : h ∈ C1c ℂ) : (fun x => (h x).re) ∈ C1c ℝ := ⟨Complex.reCLM.contDiff.comp hh.1, hh.2.comp_left (g := Complex.re) (by simp)⟩
theorem im_mem_C1c {h : R4 → ℂ} (hh : h ∈ C1c ℂ) : (fun x => (h x).im) ∈ C1c ℝ := ⟨Complex.imCLM.contDiff.comp hh.1, hh.2.comp_left (g := Complex.im) (by simp)⟩
theorem supp_re_subset (h : R4 → ℂ) : supp (fun x => (h x).re) ⊆ supp h := by exact closure_mono fun x hx hz => hx (by simp [hz])
theorem supp_im_subset (h : R4 → ℂ) : supp (fun x => (h x).im) ⊆ supp h := by exact closure_mono fun x hx hz => hx (by simp [hz])
theorem freeConj_smul (z : ℂ) (F : FreeSep) : freeConj (z • F) = conj z • freeConj F := by ext X; simp [freeConj]
noncomputable def freeConjHom : FreeSep →+ FreeSep := AddMonoidHom.mk' freeConj fun F G => Finsupp.mapRange_add (map_add _) F G
end InsertionForm  namespace MotionProofs
theorem contDiff_motion (r : EuclidMotion) : ContDiff ℝ 1 fun x => r x := (LinearMap.toContinuousLinearMap r.lin).contDiff.add contDiff_const
theorem supp_actFn {𝕜 : Type*} [RCLike 𝕜] (g : EuclidMotion) (f : R4 → 𝕜) : supp (g.actFn f) = g '' supp f := by exact (tsupport_comp_eq_preimage f g.toHomeomorph.symm).trans (g.toHomeomorph.image_eq_preimage_symm _).symm
theorem actFn_mem_C1c {𝕜 : Type*} [RCLike 𝕜] (r : EuclidMotion) {f : R4 → 𝕜} (hf : f ∈ C1c 𝕜) : r.actFn f ∈ C1c 𝕜 := by exact ⟨hf.1.comp (contDiff_motion r⁻¹), hf.2.comp_homeomorph r.toHomeomorph.symm⟩
theorem actFn_mul {α : Type*} (r r' : EuclidMotion) (f : R4 → α) : (r * r').actFn f = r.actFn (r'.actFn f) := funext fun x => by simp only [EuclidMotion.actFn, mul_inv_rev, EuclidMotion.mul_apply]
theorem actFn_one {α : Type*} (f : R4 → α) : (1 : EuclidMotion).actFn f = f := funext fun x => by simp only [EuclidMotion.actFn, inv_one, EuclidMotion.one_apply]
theorem actList_mem_sepAll (r : EuclidMotion) {X : FnList} (hX : X ∈ sepAll) : r.actList X ∈ sepAll := by
  have s := isSeparatedList_of_mem_sepAll hX; refine ⟨@fun f hf => (by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact actFn_mem_C1c r (s.1 g hg)), ?_⟩
  · have key : ∀ f g : R4 → ℝ, Disjoint (supp f) (supp g) → Disjoint (supp (r.actFn f)) (supp (r.actFn g)) := fun f g hfg => by rw [supp_actFn, supp_actFn]; exact (Set.disjoint_image_iff r.toPerm.injective).2 hfg
    exact List.pairwise_map.2 (s.2.imp (key _ _))
theorem actList_mem_sepIn (r : EuclidMotion) {O : Set R4} {X : FnList} (hX : X ∈ sepIn O) : r.actList X ∈ sepIn (r '' O) := ⟨actList_mem_sepAll r hX.1, by
  intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  show supp (r.actFn g) ⊆ _; rw [supp_actFn]
  exact Set.image_mono (hX.2 g hg)⟩
theorem actList_mul (r r' : EuclidMotion) (X : FnList) : (r * r').actList X = r.actList (r'.actList X) := by simp only [EuclidMotion.actList, List.map_map]; exact List.map_congr_left fun f _ => actFn_mul r r' f
theorem actList_one (X : FnList) : (1 : EuclidMotion).actList X = X := by have e : EuclidMotion.actFn (α := ℝ) 1 = id := funext actFn_one; rw [EuclidMotion.actList, e, List.map_id]
theorem actFree_toFree (r : EuclidMotion) {X : FnList} (hX : X ∈ sepAll) : r.actFree (toFree X) = toFree (r.actList X) := liftLin_toFree _ ⟨X, hX⟩
theorem actFree_mul (r r' : EuclidMotion) (F : FreeSep) : (r * r').actFree F = r.actFree (r'.actFree F) := by rw [(show (r * r').actFree = r.actFree ∘ₗ r'.actFree from freeBasis.ext fun X => by rw [freeBasis_apply, LinearMap.comp_apply, actFree_toFree _ X.2, actFree_toFree _ X.2, actFree_toFree _ (actList_mem_sepAll r' X.2), actList_mul]), LinearMap.comp_apply]
theorem actFree_mem_finCombIn (r : EuclidMotion) {O : Set R4} {F : FreeSep} (hF : F ∈ finCombIn O) : r.actFree F ∈ finCombIn (r '' O) := by refine (Submodule.span_le (p := (finCombIn (r '' O)).comap r.actFree)).2 ?_ hF; rintro _ ⟨X, rfl⟩; change r.actFree (SeparatedTuples.basisVec X.1) ∈ finCombIn (r '' O); rw [← show toFree X.1.1 = SeparatedTuples.basisVec X.1 from toFree_of_mem X.1.2, actFree_toFree r X.1.2]; exact toFree_mem_finCombIn (actList_mem_sepIn r ⟨X.1.2, X.2⟩)
theorem freeConj_sum {ι : Type*} (s : Finset ι) (f : ι → FreeSep) : freeConj (∑ i ∈ s, f i) = ∑ i ∈ s, freeConj (f i) := map_sum InsertionForm.freeConjHom f s
theorem freeConj_toFree (X : FnList) : freeConj (toFree X) = toFree X := by
  if hX : X ∈ sepAll then ?pos else simp [toFree, hX, freeConj]
  · exact (toFree_of_mem hX).symm ▸ (by simp [freeConj])
theorem freeConj_actFree (r : EuclidMotion) (F : FreeSep) : freeConj (r.actFree F) = r.actFree (freeConj F) := by
  rw [← sum_toFree F]
  simp only [map_sum, freeConj_sum, map_smul, InsertionForm.freeConj_smul, freeConj_toFree, show ∀ X : sepAll, r.actFree (toFree X.1) = toFree (r.actList X.1) from fun X => actFree_toFree r X.2]
theorem freeMul_toFree {X Y : FnList} (hX : X ∈ sepAll) (hY : Y ∈ sepAll) : freeMul (toFree X) (toFree Y) = toFree (listAppend X Y) := by apply TensorCompRules.freeMul_toFree <;> assumption
theorem timeFlip_apply_three (x : R4) : timeFlip x 3 = -x 3 := (_root_.YangMills.Construction.EuclideanFunctionals.spatialProj_timeFlip x).2
theorem timeFlip_mul_self : timeFlip * timeFlip = 1 := EuclidMotion.ext_of_apply fun x => by rw [EuclidMotion.mul_apply, EuclidMotion.one_apply, timeFlip_apply (timeFlip x), timeFlip_apply_three, timeFlip_apply x]; funext μ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem timeFlip_inv : timeFlip⁻¹ = timeFlip := inv_eq_of_mul_eq_one_left timeFlip_mul_self
theorem timeFlip_image_above (c : ℝ) : timeFlip '' {x | c < x 3} = {x | x 3 < -c} := (timeFlip.toHomeomorph.image_eq_preimage_symm _).trans (by
  ext x; change c < timeFlip⁻¹ x 3 ↔ x 3 < -c
  rw [timeFlip_inv, timeFlip_apply_three, ← neg_lt_neg_iff, neg_neg])
end MotionProofs  namespace TupleRules
theorem supp_reImPart_subset (ε : Fin 2) (u : R4 → ℂ) : supp (reOrImPart ε u) ⊆ supp u := by rw [reOrImPart]; split_ifs; · { exact InsertionForm.supp_re_subset u }; · { exact InsertionForm.supp_im_subset u }
theorem actFree_toFree (r : EuclidMotion) (T : FnList) : r.actFree (toFree T) = toFree (r.actList T) := by
  open Classical in refine if hT : T ∈ sepAll then MotionProofs.actFree_toFree r hT else ?_
  rw [toFree_of_not_mem hT, map_zero, toFree_of_not_mem (show r.actList T ∉ sepAll from fun h => hT (by
    simpa only [← MotionProofs.actList_mul, inv_mul_cancel, MotionProofs.actList_one] using MotionProofs.actList_mem_sepAll r⁻¹ h))]
/-- The zero extension of concatenation preserves every support subspace. -/ theorem freeMul_mem_finCombIn {S : Set R4} {F A : FreeSep} (hF : F ∈ finCombIn S) (hA : A ∈ finCombIn S) : freeMul F A ∈ finCombIn S := by
  rw [freeMul_apply]; simp only [Finsupp.sum]; refine Submodule.sum_mem _ fun X hX => Submodule.sum_mem _ fun Y hY => Submodule.smul_mem _ _ ?_; by_cases hs : listAppend X.1 Y.1 ∈ sepAll
  · { exact toFree_mem_finCombIn ⟨hs, fun f hf => (List.mem_append.1 hf).elim ((mem_finCombIn_iff.mp hF X hX).2 f) ((mem_finCombIn_iff.mp hA Y hY).2 f)⟩ }; · { rw [toFree_of_not_mem hs]; exact Submodule.zero_mem _ }
theorem actFree_freeMul (r : EuclidMotion) (F A : FreeSep) : r.actFree (freeMul F A) = freeMul (r.actFree F) (r.actFree A) := by rw [← sum_toFree F, ← sum_toFree A]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, freeMul_toFree, actFree_toFree, EuclidMotion.actList, listAppend, List.map_append]
theorem freeMul_assoc (F A A' : FreeSep) : freeMul (freeMul F A) A' = freeMul F (freeMul A A') := by
  rw [← sum_toFree F, ← sum_toFree A, ← sum_toFree A']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, freeMul_toFree, show ∀ X Y Z, listAppend (listAppend X Y) Z = listAppend X (listAppend Y Z) from List.append_assoc]
variable {n : ℕ} {h : Fin n → R4 → ℂ}
theorem reImParts_mem_sepIn (A : ComplexComponents h) {S : Set R4} (hS : ∀ l, supp (h l) ⊆ S) (ε : Fin n → Fin 2) : List.ofFn (fun l => reOrImPart (ε l) (h l)) ∈ sepIn S := by
  refine ⟨⟨@fun f hf => ?_, ?_⟩, @fun f hf => ?_⟩
  · obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hf; dsimp only [reOrImPart]; split_ifs
    · { exact InsertionForm.re_mem_C1c (A.mem l) }; · { exact InsertionForm.im_mem_C1c (A.mem l) }
  · { exact List.pairwise_ofFn.2 fun i j hij => (A.disjoint hij.ne).mono (supp_reImPart_subset _ _) (supp_reImPart_subset _ _) }; · { obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hf; exact (supp_reImPart_subset _ _).trans (hS l) }
theorem complexTuple_mem_finCombIn (A : ComplexComponents h) {S : Set R4} (hS : ∀ l, supp (h l) ⊆ S) : complexTuple h ∈ finCombIn S := by rw [complexTuple]; exact Submodule.sum_mem _ fun ε _ => Submodule.smul_mem _ _ (toFree_mem_finCombIn (reImParts_mem_sepIn A hS ε))
theorem actFree_complexTuple (r : EuclidMotion) (h : Fin n → R4 → ℂ) : r.actFree (complexTuple h) = complexTuple (fun l => r.actFn (h l)) := by
  have hs : Function.Surjective (fun x : R4 => r⁻¹ x) := fun x => ⟨r x, EuclidMotion.inv_apply_apply r x⟩
  have hr (l) : IsRealValued (r.actFn (h l)) ↔ IsRealValued (h l) := (hs.forall (p := fun x => (h l x).im = 0)).symm
  rw [complexTuple, complexTuple, (show admissibleSigns (fun l => r.actFn (h l)) = admissibleSigns h by ext ε; simp only [admissibleSigns, Finset.mem_filter, hr]), map_sum]; refine Finset.sum_congr rfl fun ε _ => ?_; rw [map_smul, actFree_toFree]
  suffices e : r.actList (reImList h ε) = reImList (fun l => r.actFn (h l)) ε by rw [e]
  rw [EuclidMotion.actList, reImList, reImList, List.map_ofFn]; refine congrArg List.ofFn (funext fun k => ?_); simp only [Function.comp_apply, reOrImPart]
  split_ifs <;> rfl
end TupleRules  end YangMills.Construction.EuclideanFunctionals  namespace YangMills.Construction  open ReflectionPositivity.AxisMirror RealPlane MeasureTheory  open scoped ComplexConjugate Pointwise  namespace EuclideanFunctionals.MotionMulRules  open TupleRules MotionProofs
theorem finCombIn_mono {U V : Set R4} (h : U ⊆ V) {F : FreeSep} (hF : F ∈ finCombIn U) : F ∈ finCombIn V := mem_finCombIn_iff.2 fun X hX => by have hX' := mem_finCombIn_iff.1 hF X hX; exact ⟨hX'.1, fun f hf => (hX'.2 f hf).trans h⟩
theorem freeConj_mem_finCombIn {U : Set R4} {F : FreeSep} (hF : F ∈ finCombIn U) : freeConj F ∈ finCombIn U := mem_finCombIn_iff.2 fun X hX => mem_finCombIn_iff.1 hF X (by
    rw [freeConj, Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hX; rw [Finsupp.mem_support_iff]
    exact fun h => hX (by rw [h, map_zero]))
theorem nil_mem_sepAll : ([] : FnList) ∈ sepAll := SeparatedTuples.SepTuple.nil.2
theorem actFree_nil (g : EuclidMotion) : g.actFree (toFree []) = toFree [] := liftLin_toFree (fun X : sepAll => toFree (g.actList X.1)) ⟨[], nil_mem_sepAll⟩
theorem freeConj_nil : freeConj (toFree []) = toFree [] := by rw [toFree_of_mem nil_mem_sepAll, freeConj, Finsupp.mapRange_single, map_one]
theorem flipConj_nil : flipConj (toFree []) = toFree [] := by rw [flipConj, freeConj_nil, actFree_nil]
theorem freeMul_nil_left (F : FreeSep) : freeMul (toFree []) F = F := by rw [freeMul, liftLin_toFree (V := FreeSep →ₗ[ℂ] FreeSep) _ ⟨[], nil_mem_sepAll⟩]; exact sum_toFree F
theorem shiftFree_add (v w : R4) (F : FreeSep) : shiftFree v (shiftFree w F) = shiftFree (v + w) F := by
  rw [shiftFree, shiftFree, ← actFree_mul, (show EuclidMotion.transl v * EuclidMotion.transl w = EuclidMotion.transl (v + w) from EuclidMotion.ext_of_apply fun x => by
      rw [EuclidMotion.mul_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply]
      abel)]
theorem timeFlip_add (x v : R4) : timeFlip (x + v) = timeFlip x + timeFlip v := by rw [timeFlip_apply, timeFlip_apply, timeFlip_apply]; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem shiftFree_flipConj (b : R4) (F : FreeSep) : shiftFree b (flipConj F) = flipConj (shiftFree (timeFlip b) F) := by
  have hmm : timeFlip (timeFlip b) = b := (by have h := EuclidMotion.inv_apply_apply timeFlip b; rwa [timeFlip_inv] at h); have hcomm : EuclidMotion.transl b * timeFlip = timeFlip * EuclidMotion.transl (timeFlip b) := EuclidMotion.ext_of_apply fun x => by rw [EuclidMotion.mul_apply, EuclidMotion.mul_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply, timeFlip_add, hmm]
  unfold shiftFree flipConj; rw [freeConj_actFree, ← actFree_mul, ← actFree_mul, hcomm]
theorem transl_image_time_gt (b : R4) (c : ℝ) : (EuclidMotion.transl b) '' {x : R4 | c < x 3} = {x | c + b 3 < x 3} := by
  ext x; refine ⟨by rintro ⟨y, hy, rfl⟩; change c + b 3 < (y + b) 3; simpa using (hy : c < y 3), fun hx => ?_⟩
  · refine ⟨x - b, ?_, ?_⟩
    · { have : c + b 3 < x 3 := hx; change c < (x - b) 3; simp only [Pi.sub_apply]; linarith }; · { rw [EuclidMotion.transl_apply, sub_add_cancel] }
theorem shiftFree_mem_above (b : R4) (c : ℝ) {F : FreeSep} (hF : F ∈ finCombIn {x | c < x 3}) : shiftFree b F ∈ finCombIn {x | c + b 3 < x 3} := by simpa only [transl_image_time_gt] using! actFree_mem_finCombIn (EuclidMotion.transl b) hF
theorem smul_timeVec_time (c : ℝ) : (c • timeVec) 3 = c := by simp [PeriodicLattice.coordVec]
theorem prependComponent_mem {c : ℝ} (hc : 0 < c) {h : R4 → ℂ} (hh : h ∈ C1c ℂ) (hs : supp h ⊆ {x | |x 3| < c}) {A : FreeSep} (hA : A ∈ finCombIn upperHalf) : OneInsertionOperator.prependComponent c h A ∈ finCombIn upperHalf := by
  have hmem := actFn_mem_C1c (EuclidMotion.transl (c • timeVec)) hh; have hE : ComplexComponents (fun _ : Fin 1 => shiftFn (c • timeVec) h) := ⟨le_rfl, fun _ => hmem, fun k l hkl => (hkl (Subsingleton.elim k l)).elim⟩; exact freeMul_mem_finCombIn (complexTuple_mem_finCombIn hE (fun _ => (by rw [supp_actFn]; rintro _ ⟨y, hy, rfl⟩; change 0 < y 3 + (c • timeVec) 3; rw [smul_timeVec_time]; linarith [(abs_lt.mp (show |y 3| < c from hs hy)).1]))) (by have hraise := shiftFree_mem_above ((2 * c) • timeVec) 0 hA; rw [zero_add, smul_timeVec_time] at hraise; exact finCombIn_mono (fun _ hx => lt_trans (by positivity : 0 < 2*c) hx) hraise)
theorem vac_norm {M : SharpScale} {S : PhaseFamily} (σ : EuclidFunctionalWithRecon M S) : ‖σ.recon.vac‖ = 1 := by
  have hinner := σ.recon.inner_cls emptyComb emptyComb; have hform : osForm S (toFree []) (toFree []) = 1 := by rw [osForm, freeConj_nil, actFree_nil, freeMul_nil_left]; have e := liftLin_toFree (fun X : sepAll => ((momentFn S X : ℝ) : ℂ)) (Ambient.emptyList); rw [(show momentFn S Ambient.emptyList = 1 from S.phase.map_nil)] at e; change liftLin (fun X : sepAll => ((momentFn S X : ℝ) : ℂ)) (toFree []) = 1; exact e.trans Complex.ofReal_one
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (show ‖σ.recon.vac‖ ^ 2 = 1 by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (show inner ℂ σ.recon.vac σ.recon.vac = 1 from hinner.trans hform)]; simp)
theorem continuous_planeComponent : Continuous planeComponent := (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_apply 3,continuous_apply 0⟩))
theorem continuous_orthogonalComponent : Continuous orthogonalComponent := (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_apply 1,continuous_apply 2⟩))
theorem supp_productFunction_subset (α : RealPlane → ℂ) (φ : RealPlane → ℝ) : supp (productFunction α φ) ⊆ {x | planeComponent x ∈ tsupport α ∧ orthogonalComponent x ∈ tsupport φ} := by have hclosed := ((isClosed_tsupport α).preimage continuous_planeComponent).inter ((isClosed_tsupport φ).preimage continuous_orthogonalComponent); rw [Moments.supp_eq_tsupport, tsupport]; refine closure_minimal (fun ⦃x⦄ hx => ?_) hclosed; have hx' : α (planeComponent x) * (φ (orthogonalComponent x) : ℂ) ≠ 0 := hx; exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx'), subset_tsupport _ fun h => hx' (by simp [h])⟩
noncomputable def coordPerm : Fin 2 ⊕ Fin 2 ≃ Fin 4 := Equiv.ofBijective (Sum.elim ![3, 0] ![1, 2]) (by decide)
theorem measurePreserving_components : MeasurePreserving (fun x : R4 => (planeComponent x, orthogonalComponent x)) volume ((volume : Measure RealPlane).prod volume) := by have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin 4 => (volume : Measure ℝ)) coordPerm).symm; have h₂ := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (fun _ => (volume : Measure ℝ)); have h₃ := (PiLp.volume_preserving_toLp (Fin 2)).prod (PiLp.volume_preserving_toLp (Fin 2)); refine (h₃.comp (h₂.comp h₁)).congr (continuous_planeComponent.measurable.prodMk continuous_orthogonalComponent.measurable) (Filter.Eventually.of_forall fun x => ?_); refine Prod.ext ?_ ?_ <;> exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
theorem integral_norm_productFunction {α : RealPlane → ℂ} {φ : RealPlane → ℝ} (hα : α ∈ complexProfiles) (hφ : φ ∈ realLabels) : ∫ x : R4, ‖productFunction α φ x‖ = profileL1Norm α * ∫ y, ‖φ y‖ := by have hαc := hα.1.continuous; have hφc := hφ.1.continuous; have hc : Continuous fun p : RealPlane × RealPlane => ‖α p.1‖ * ‖φ p.2‖ := (by fun_prop); have e := integral_map (μ := (volume : Measure R4)) measurePreserving_components.measurable.aemeasurable hc.aestronglyMeasurable; rw [measurePreserving_components.map_eq] at e; have e' (x : R4) : ‖productFunction α φ x‖ = ‖α (planeComponent x)‖ * ‖φ (orthogonalComponent x)‖ := (by simp [productFunction]); simp only [e']; rw [← e]; exact integral_prod_mul (fun y => ‖α y‖) (fun w => ‖φ w‖)
end EuclideanFunctionals.MotionMulRules  end YangMills.Construction  end  section  open Filter Topology MeasureTheory  open scoped ComplexConjugate Pointwise ENNReal  noncomputable section  namespace YangMills.Construction.EuclideanFunctionals.InsertionForm  open MotionMulRules (shiftFree shiftFn)  open Moments (momentAt)  open TensorComponents (IsComplexMultilinear)
theorem supp_eq_tsupport {𝕜 : Type*} [RCLike 𝕜] (f : R4 → 𝕜) : supp f = tsupport f := rfl
alias mem_C1c_iff := _root_.YangMills.Construction.EuclideanFunctionals.Moments.mem_C1c_iff_contDiff
def insertIdx (X Y : FnList) : Fin ((X.map timeFlip.actFn).length + 1 + Y.length) := Fin.castAdd Y.length (Fin.natAdd (X.map timeFlip.actFn).length (0 : Fin 1))
theorem componentFn_insertIdx (X Y : FnList) (h : R4 → ℂ) : entryFn X Y h (insertIdx X Y) = h := by rw [entryFn, insertIdx, Fin.append_left, Fin.append_right]
theorem componentFn_of_ne (X Y : FnList) (h h' : R4 → ℂ) {l : Fin ((X.map timeFlip.actFn).length + 1 + Y.length)} (hl : l ≠ insertIdx X Y) : entryFn X Y h l = entryFn X Y h' l := by
  induction l using Fin.addCases with
  | right j => simp only [entryFn, Fin.append_right]
  | left i =>
    induction i using Fin.addCases with
    | left k => simp only [entryFn, Fin.append_left]
    | right k => exact (hl (by simp only [insertIdx, Subsingleton.elim k (0 : Fin 1)])).elim
theorem componentFn_eq_update (X Y : FnList) (h h' : R4 → ℂ) : entryFn X Y h = Function.update (entryFn X Y h') (insertIdx X Y) h := funext fun l => by
  if hl : l = insertIdx X Y then ?pos else rw [Function.update_of_ne hl, componentFn_of_ne X Y h h' hl]
  · subst hl; simp [componentFn_insertIdx]
theorem disjoint_lowerHalf_timeSlab {c : ℝ} : Disjoint (lowerHalf (-c)) (timeSlab c) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show x 3 < -c from h1) (abs_lt.mp (show |x 3| < c from h2)).1
theorem disjoint_timeSlab_upperHalf {c : ℝ} : Disjoint (timeSlab c) (upperOpenHalf c) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show c < x 3 from h2) (abs_lt.mp (show |x 3| < c from h1)).2
theorem disjoint_lowerHalf_upperHalf {c : ℝ} (hc : 0 < c) : Disjoint (lowerHalf (-c)) (upperOpenHalf c) := Set.disjoint_left.2 fun x h1 h2 => (not_lt_of_ge ((neg_nonpos.mpr hc.le).trans hc.le)) (lt_trans (show c < x 3 from h2) h1)
structure PairSpec (c : ℝ) (X Y : FnList) : Prop where
  flip_mem : X.map timeFlip.actFn ∈ sepIn (lowerHalf (-c))
  right_mem : Y ∈ sepIn (upperOpenHalf c)
open OrthogonalInvariance in
theorem complexFamily_componentFn {c : ℝ} {X Y : FnList} {h : R4 → ℂ} (hc : 0 < c) (t : PairSpec c X Y) (hh : IsSlabInsert c h) : ComplexComponents (entryFn X Y h) := by
  have suppIn {Z : FnList} {O : Set R4} (hz : Z ∈ sepIn O) (i) : supp (complexify Z i) ⊆ O := (RealTuples.supp_ofReal _).subset.trans (hz.2 _ (List.get_mem Z i)); have hs : (fun _ : Fin 1 => h) ∈ disjointComplexTuples 1 := ⟨fun _ => hh.1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩; refine (mem_disjointComplexTuples_iff (h := entryFn X Y h) (by omega)).mp (append_mem_disjointComplexTuples (append_mem_disjointComplexTuples (complexify_mem t.flip_mem.1) hs (fun i _ => disjoint_lowerHalf_timeSlab.mono (suppIn t.flip_mem i) hh.2)) (complexify_mem t.right_mem.1) (fun i j => ?_))
  induction i using Fin.addCases with
  | left k => rw [Fin.append_left]; exact (disjoint_lowerHalf_upperHalf hc).mono (suppIn t.flip_mem k) (suppIn t.right_mem j)
  | right k => rw [Fin.append_right]; exact disjoint_timeSlab_upperHalf.mono hh.2 (suppIn t.right_mem j)
theorem singleton_mem_sepIn {f : R4 → ℝ} (hf : f ∈ C1c ℝ) {O : Set R4} (hO : supp f ⊆ O) : [f] ∈ sepIn O := by exact ⟨⟨by simpa only [List.mem_singleton, forall_eq] using! hf, List.pairwise_singleton _ _⟩, by simpa only [List.mem_singleton, forall_eq] using hO⟩
theorem pairSpec_of {c : ℝ} {X Y : FnList} (hX : X ∈ sepIn (upperOpenHalf c)) (hY : Y ∈ sepIn (upperOpenHalf c)) : PairSpec c X Y := by exact ⟨by simpa only [upperOpenHalf, MotionProofs.timeFlip_image_above] using! MotionProofs.actList_mem_sepIn timeFlip hX, hY⟩
theorem flipConj_eval (F : FreeSep) : flipConj F = ∑ X ∈ F.support, conj (F X) • toFree (X.1.map timeFlip.actFn) := by
  conv_lhs => rw [← sum_toFree F]
  simp only [flipConj, MotionProofs.freeConj_sum, freeConj_smul, MotionProofs.freeConj_toFree, map_sum, map_smul, TupleRules.actFree_toFree, EuclidMotion.actList]
theorem singleComponent_ofRealFn (f : R4 → ℝ) : singleComponent (ofRealFn f) = toFree [f] := by rw [singleComponent, complexTuple_of_real _ (show ∀ _ : Fin 1, IsRealValued (ofRealFn f) from fun _ x => by simp [ofRealFn])]; simp [ofRealFn]
section Term  variable {c : ℝ} {X Y : FnList}
theorem momentAt_componentFn_linComb (hc : 0 < c) (t : PairSpec c X Y) {S : PhaseFamily} (hlin : IsComplexMultilinear S) {h h' : R4 → ℂ} (hh : IsSlabInsert c h) (hh' : IsSlabInsert c h') (z z' : ℂ) : momentAt S (entryFn X Y (z • h + z' • h')) = z * momentAt S (entryFn X Y h) + z' * momentAt S (entryFn X Y h') := by have A2 : ComplexComponents (Function.update (entryFn X Y h) (insertIdx X Y) h') := (componentFn_eq_update X Y h' h) ▸ complexFamily_componentFn hc t hh'; have key := (hlin _ (insertIdx X Y) z z' (entryFn X Y h) h' (complexFamily_componentFn hc t hh) A2).2; rwa [componentFn_insertIdx, ← componentFn_eq_update, ← componentFn_eq_update] at key
/-- Inserting a test between two real words is concatenation in the free space. This identity is independent of the slab and of the functional. -/ theorem freeMul3_singleEntry (X Y : FnList) (h : R4 → ℂ) : freeMul3 (toFree (X.map timeFlip.actFn)) (singleComponent h) (toFree Y) = complexTuple (entryFn X Y h) := by rw [freeMul3, singleComponent, ← complexTuple_complexify (X.map timeFlip.actFn), ← complexTuple_complexify Y, TupleConcat.freeMul_complexTuple, TupleConcat.freeMul_complexTuple]; rfl
end Term  section Expansion  variable {c : ℝ} {S : PhaseFamily}
theorem insertion_eq_sum (F A : FreeSep) (h : R4 → ℂ) : insertion S F h A = ∑ X ∈ F.support, ∑ Y ∈ A.support, conj (F X) * A Y * termMoment S X.1 Y.1 h := by
  conv_lhs => rw [insertion, flipConj_eval F, ← sum_toFree A]
  simp only [freeMul3, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun κ _ => by rw [termMoment, momentAt, ← freeMul3_singleEntry, freeMul3]; ring
theorem linearInInsert (hlin : IsComplexMultilinear S) (hc : 0 < c) {F A : FreeSep} (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c)) : LinearInInsert S c F A := by intro z z' h h' hh hh'; simp only [insertion_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_; rw [termMoment, termMoment, termMoment, momentAt_componentFn_linComb hc (pairSpec_of (mem_finCombIn_iff.mp hF X hX) (mem_finCombIn_iff.mp hA Y hY)) hlin hh hh' z z']; ring
end Expansion
theorem timeFlip_neg (x : R4) : timeFlip (-x) = -timeFlip x := by rw [timeFlip_apply, timeFlip_apply]; funext μ; simp; ring
theorem shiftFn_neg_shiftFn (x : R4) (k : R4 → ℂ) : shiftFn (-x) (shiftFn x k) = k := funext fun y => by simp [shiftFn, EuclidMotion.actFn_transl]
theorem translationCovariance {S : PhaseFamily} (hinv : MomentSymmetry.MotionInvariant S) {c : ℝ} {F A : FreeSep} (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c)) : TranslationCovariance S c F A := fun x d hle => by
  have up {G : FreeSep} (hg : G ∈ finCombIn (upperOpenHalf c))
      (y : R4) (hy : |y 3| = |x 3|) : shiftFree (-y) G ∈ finCombIn (upperOpenHalf d) := by
    refine MotionMulRules.finCombIn_mono (fun z hz => (show d < z 3 from ?_)) (MotionMulRules.shiftFree_mem_above (-y) c hg); change c + (-y) 3 < z 3 at hz; rw [Pi.neg_apply] at hz; linarith [le_abs_self (y 3)]
  refine ⟨up hF _ (by rw [(spatialProj_timeFlip x).2,abs_neg]), up hA x rfl, fun k => ?_⟩; rw [insertion, freeMul3, ← (hinv _).1 (-x), TupleRules.actFree_freeMul, TupleRules.actFree_freeMul, MotionMulRules.shiftFree_flipConj, timeFlip_neg, singleComponent, TupleRules.actFree_complexTuple]; simp only [shiftFn_neg_shiftFn]; rfl
/-- A single smooth test in the slab supplies a common support bound at the insertion slot. The other slots stay fixed. -/ theorem coveringTest {Q : Set R4} {c : ℝ} (hQ : IsCompact Q) (hc : Q ⊆ timeSlab c) : ∃ f, IsSlabInsert c f ∧ Q ⊆ supp f := by
  obtain ⟨K, hK, hQK, hKc⟩ := exists_compact_between hQ (show IsOpen (timeSlab c) from isOpen_lt (continuous_apply 3).abs continuous_const) hc; obtain ⟨g, hg, hd, -⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := 1); have sub : tsupport g ⊆ K := closure_minimal (hg.subset.trans interior_subset) hK.isClosed; have hm : g ∈ C1c ℝ := (mem_C1c_iff _).2 ⟨hd, hK.of_isClosed_subset (isClosed_tsupport _) sub⟩; exact ⟨fun x => (g x : ℂ), ⟨RealTuples.ofReal_mem_C1c hm, by rw [RealTuples.supp_ofReal, supp_eq_tsupport]; exact sub.trans hKc⟩, (by rw [RealTuples.supp_ofReal, supp_eq_tsupport]; exact hQK.trans (hg.symm.subset.trans (subset_tsupport g)))⟩
end YangMills.Construction.EuclideanFunctionals.InsertionForm  end  end  section  open Filter Topology  namespace YangMills.Construction.EuclideanFunctionals.SharpNormC1
theorem sharpNorm_comp_le {f : R4 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (s : SharpScale) (p : ℂ →L[ℝ] ℝ) (hp : ∀ a, ‖p a‖ ≤ ‖a‖) : s.sharpNorm (fun x => p (f x)) ≤ s.sharpNorm f := by obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hc; have hbdd : BddAbove (Set.range fun x => ‖f x‖) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩; have hsup : TestFunctions.uniformNorm (fun x => p (f x)) ≤ TestFunctions.uniformNorm f := ciSup_le fun x => (hp _).trans (le_ciSup hbdd x); refine max_le_max hsup (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 40 * s.M by linarith [s.one_le])); obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hc hf one_ne_zero; refine csInf_le_csInf ⟨0, fun _ hK => hK.1⟩ ⟨K, K.2, fun x y => (by have h := hK.dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at h; exact h.trans (mul_le_mul_of_nonneg_left (Moments.norm_le_euclidNormVec _) K.2))⟩ ?_; refine fun D hD => ⟨hD.1, fun x y => ?_⟩; rw [← map_sub]; exact (hp _).trans (hD.2 x y)
theorem reImParts_holds (s : SharpScale) : ReImParts s := fun h hh => by exact ⟨InsertionForm.re_mem_C1c hh, InsertionForm.im_mem_C1c hh, Set.union_subset (InsertionForm.supp_re_subset h) (InsertionForm.supp_im_subset h), sharpNorm_comp_le hh.1 hh.2 s Complex.reCLM Complex.abs_re_le_norm, sharpNorm_comp_le hh.1 hh.2 s Complex.imCLM Complex.abs_im_le_norm⟩
open ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
/-- If every first partial of the difference is bounded by δ, its Lipschitz constant in four dimensions is at most 2δ. -/ theorem sharpTendstoOfC1_holds (s : SharpScale) : SharpTendstoOfC1 s := fun hs h hmem hh hconv => by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le (Moments.sharp_nonneg s _), fun a ha => ?_⟩; have hM := s.one_le; let δ := a / (2 * (80 * s.M + 1)); have hδ : 0 < δ := (by positivity); have hδa : δ * (80 * s.M + 1) = a / 2 := (by unfold δ; field_simp); filter_upwards [eventually_ge_atTop 1, Metric.tendstoUniformly_iff.1 hconv.1 δ hδ, eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hconv.2 i) δ hδ] with j hj h0 hd; have h₁ := (hmem j hj).1.differentiable one_ne_zero; have h₂ := hh.1.differentiable one_ne_zero; have hs₀ : TestFunctions.uniformNorm (hs j - h) ≤ δ := ciSup_le fun x => by simpa only [dist_eq_norm, Pi.sub_apply] using (dist_comm _ _).trans_le (h0 x).le
  have hs₁ : TestFunctions.lipConstR4 (hs j - h) ≤ 2 * δ := (by refine csInf_le ⟨0, fun _ hK => hK.1⟩ ⟨by positivity, norm_sub_le_two_mul_of_fderiv_coord_bound (h₁.sub h₂) hδ.le (@fun z i => ?_)⟩; rw [fderiv_sub (h₁ z) (h₂ z)]; simpa only [dist_eq_norm] using! (dist_comm _ _).trans_le (hd i z).le); exact max_lt (hs₀.trans_lt (by nlinarith)) ((mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 40 * s.M by linarith)).trans_lt (by nlinarith))
theorem main_holds : Main := fun s => ⟨reImParts_holds s, sharpTendstoOfC1_holds s⟩
end YangMills.Construction.EuclideanFunctionals.SharpNormC1  end  section  open Filter Topology MeasureTheory  open scoped Pointwise  namespace YangMills.Construction  noncomputable section  namespace EuclideanFunctionals.Smearing
alias mem_C1c_iff := _root_.YangMills.Construction.EuclideanFunctionals.Moments.mem_C1c_iff_contDiff
theorem actFn_transl_eq_comp (y : R4) (h : R4 → ℂ) : (EuclidMotion.transl y).actFn h = h ∘ Homeomorph.subRight y := funext fun x => by simpa using EuclidMotion.actFn_transl y h x
theorem mem_supp_actFn_transl (y : R4) (h : R4 → ℂ) (x : R4) : x ∈ supp ((EuclidMotion.transl y).actFn h) ↔ x - y ∈ supp h := by rw [Moments.supp_eq_tsupport, Moments.supp_eq_tsupport, actFn_transl_eq_comp, tsupport_comp_eq_preimage]; rfl
section Convergence
theorem tendstoUniformly_comp_sub {V : Type*} [MetricSpace V] {u : R4 → V} (hu : UniformContinuous u) {ys : ℕ → R4} {y : R4} (hy : Tendsto ys atTop (𝓝 y)) : TendstoUniformly (fun j x => u (x - ys j)) (fun x => u (x - y)) atTop := by have h : UniformContinuous₂ (fun y x : R4 => u (x - y)) := hu.comp (uniformContinuous_sub.comp uniformContinuous_swap); exact fun s hs => hy.eventually (h.tendstoUniformly (x := y) s hs)
variable {h : R4 → ℂ}
theorem tendstoC1_actFn_transl (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) {ys : ℕ → R4} {y : R4} (hy : Tendsto ys atTop (𝓝 y)) : TendstoC1 (fun j => (EuclidMotion.transl (ys j)).actFn h) ((EuclidMotion.transl y).actFn h) := by simp only [(fun (w : R4) => show (EuclidMotion.transl w).actFn h = fun x => h (x - w) from funext (EuclidMotion.actFn_transl w h))]; refine ⟨tendstoUniformly_comp_sub (hc.uniformContinuous_of_continuous hh.continuous) hy, fun m => ?_⟩; simp only [fderiv_comp_sub]; exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single m 1 : R4)).uniformContinuous.comp_tendstoUniformly (tendstoUniformly_comp_sub ((hc.fderiv ℝ).uniformContinuous_of_continuous (hh.continuous_fderiv one_ne_zero)) hy)
end Convergence  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (e : E →L[ℝ] R4)
/-- Integrate a family of translates. The two instances are translations in all four dimensions and in the time-space plane. -/ def conv (b : E → ℂ) (h : R4 → ℂ) (x : R4) : ℂ := ∫ y, b y * h (x - e y) ∂μ
section OneSlot
omit [FiniteDimensional ℝ E]
def testsIn (A : Set R4) : Set (R4 → ℂ) := {u | u ∈ C1c ℂ ∧ supp u ⊆ A}
variable {A : Set R4} {L : (R4 → ℂ) → ℂ} {b : E → ℂ} {h : R4 → ℂ}
omit [MeasurableSpace E] [BorelSpace E] in
theorem actFn_transl_mem_testsIn (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) {z : E} (hz : z ∈ tsupport b) : (EuclidMotion.transl (e z)).actFn h ∈ testsIn A := ⟨MotionProofs.actFn_mem_C1c (EuclidMotion.transl (e z)) hh, fun x hx => hA (Set.mem_add.2 ⟨x - e z, (mem_supp_actFn_transl _ _ _).1 hx, e z, ⟨z, hz, rfl⟩, by simp⟩)⟩
open scoped BoundedContinuousFunction
private theorem continuous_translates {W : Type} [NormedAddCommGroup W] {u : R4 → W} (hu : Continuous u) (hc : HasCompactSupport u) : ∃ T : R4 → R4 →ᵇ W, Continuous T ∧ ∀ y x, T y x = u (x - y) := by obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hu; let T (y : R4) : R4 →ᵇ W := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => u (x - y)) (hu.comp (continuous_id.sub (continuous_const (y := y)))) C fun x => hC (x - y); refine ⟨T, continuous_iff_seqContinuous.mpr fun ys y hy => ?_, fun _ _ => rfl⟩; exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr (tendstoUniformly_comp_sub (hc.uniformContinuous_of_continuous hu) hy)
private abbrev TestData := ℂ × (R4 →ᵇ ℂ) × (R4 →ᵇ (R4 →L[ℝ] ℂ))
private def Compatible (K : Set R4) (q : TestData) : Prop := (∀ x ∉ K, q.2.1 x = 0) ∧ ∀ x, HasFDerivAt q.2.1 (q.2.2 x) x
private theorem Compatible.test {K : Set R4} {q : TestData} (hq : Compatible K q) (hK : IsCompact K) (hs : K ⊆ A) : ⇑q.2.1 ∈ testsIn A := by
  have hsub : tsupport q.2.1 ⊆ K := (by refine closure_minimal (@fun x hx => ?_) hK.isClosed; by_contra hn; exact hx (hq.1 x hn)); exact ⟨(mem_C1c_iff _).2 ⟨(by exact contDiff_one_iff_fderiv.2 ⟨fun x => (hq.2 x).differentiableAt, by rw [show fderiv ℝ q.2.1 = ⇑q.2.2 from funext fun x => (hq.2 x).fderiv]; exact q.2.2.continuous⟩), hK.of_isClosed_subset (isClosed_tsupport _) hsub⟩, (by rw [Moments.supp_eq_tsupport]; exact hsub.trans hs)⟩
/-- The graph records a functional, its input and the derivative of that input. -/ private def testGraph {K : Set R4} (hK : IsCompact K) (hs : K ⊆ A) (hl : ∀ u v, u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v) : Submodule ℂ TestData := by
  refine Submodule.ofLinearComb {q : TestData | Compatible K q ∧ L q.2.1 = q.1} (⟨(L 0, 0, 0), ⟨fun _ _ => rfl, fun x => hasFDerivAt_const 0 x⟩, rfl⟩) ?_
  · rintro q ⟨hq, hq'⟩ r ⟨hr, hr'⟩ a b; refine ⟨⟨fun x hx => ?_, fun x => ((hq.2 x).const_smul a).add ((hr.2 x).const_smul b)⟩, ?_⟩
    · { change a • q.2.1 x + b • r.2.1 x = 0; rw [hq.1 x hx, hr.1 x hx, smul_zero, smul_zero, add_zero] }; · { change L (a • ⇑q.2.1 + b • ⇑r.2.1) = a * q.1 + b * r.1; rw [hl _ _ (hq.test hK hs) (hr.test hK hs), hq', hr'] }
private theorem testGraph_closed {K : Set R4} (hK : IsCompact K) (hs : K ⊆ A) (hl : ∀ u v, u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v) (hc : ∀ (g : R4 → ℂ) (gs : ℕ → R4 → ℂ), g ∈ testsIn A → (∀ j : ℕ, gs j ∈ testsIn A) → TendstoC1 gs g → Tendsto (fun j => L (gs j)) atTop (𝓝 (L g))) : IsClosed (testGraph hK hs hl : Set TestData) := IsSeqClosed.isClosed fun q r hq ht => by change ∀ n, Compatible K (q n) ∧ L (q n).2.1 = (q n).1 at hq; have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.fst_nhds; have hv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.snd_nhds; have hr : Compatible K r := (by refine ⟨fun x hx => ?_, hasFDerivAt_of_tendstoUniformly hv (fun n => (hq n).1.2) hu.tendsto_at⟩; exact tendsto_nhds_unique (hu.tendsto_at x) (tendsto_const_nhds.congr fun n => ((hq n).1.1 x hx).symm)); refine ⟨hr, tendsto_nhds_unique (hc r.2.1 (fun n => (q n).2.1) (hr.test hK hs) (fun n => (hq n).1.test hK hs) ⟨hu, fun i => ?_⟩) (ht.fst_nhds.congr fun n => (hq n).2.symm)⟩; simp only [fun n x => ((hq n).1.2 x).fderiv, fun x => (hr.2 x).fderiv]; exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1 : R4)).uniformContinuous.comp_tendstoUniformly hv
omit [NormedSpace ℝ E] in
private theorem integral_smul_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [CompleteSpace V] {G : E → V} (hb : Continuous b) (hbc : HasCompactSupport b) (hg : ContinuousOn G (tsupport b)) (Q : Submodule ℂ V) (hQ : IsClosed (Q : Set V)) (hG : ∀ z ∈ tsupport b, G z ∈ Q) : (∫ z, b z • G z ∂μ) ∈ Q ∧ ∀ T : V →L[ℂ] ℂ, Integrable (fun z => b z * T (G z)) μ ∧ T (∫ z, b z • G z ∂μ) = ∫ z, b z * T (G z) ∂μ := by
  have hrestr : IntegrableOn (fun z => b z • G z) (tsupport b) μ := (hb.continuousOn.smul hg).integrableOn_compact hbc.isCompact; have hi : Integrable (fun z => b z • G z) μ := hrestr.integrable_of_forall_notMem_eq_zero fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have : IsScalarTower ℝ ℂ V := Real.isScalarTower; let U := Q.restrictScalars ℝ; have : CompleteSpace U := hQ.isComplete.completeSpace_coe; refine ⟨?_, fun T => ?_⟩
  · let H (z : E) : U := ⟨b z • G z, by
      open Classical in refine if hz : z ∈ tsupport b then Q.smul_mem _ (hG z hz) else ?_
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]; exact U.zero_mem⟩
    exact (show (∫ z, b z • G z ∂μ) = (∫ z, H z ∂μ).1 from U.subtypeₗᵢ.integral_comp_comm H).symm ▸ (∫ z, H z ∂μ).2
  · rw [show (fun z => b z * T (G z)) = fun z => T (b z • G z) by simp only [map_smul, smul_eq_mul]]; exact ⟨T.integrable_comp hi, (T.integral_comp_comm hi).symm⟩
/-- Integrate the graph of the functional along the translates. Closedness keeps the derivative and the functional value attached to the convolution. -/ theorem conv_and_integral (hL₁ : ∀ u v, u ∈ testsIn A → v ∈ testsIn A → ∀ a a' : ℂ, L (a • u + a' • v) = a * L u + a' * L v) (hL₂ : ∀ (g : R4 → ℂ) (gs : ℕ → R4 → ℂ), g ∈ testsIn A → (∀ j, gs j ∈ testsIn A) → TendstoC1 gs g → Tendsto (fun j => L (gs j)) atTop (𝓝 (L g))) (hb : Continuous b) (hbc : HasCompactSupport b) (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) : Smearing.conv μ e b h ∈ testsIn A ∧ Integrable (fun z => b z * L ((EuclidMotion.transl (e z)).actFn h)) μ ∧ L (Smearing.conv μ e b h) = ∫ z : E, b z * L ((EuclidMotion.transl (e z)).actFn h) ∂μ := by
  obtain ⟨hh₁, hc⟩ := (mem_C1c_iff h).1 hh; have hK : IsCompact (supp h + e '' tsupport b) := (by rw [Moments.supp_eq_tsupport]; exact hc.isCompact.add (hbc.isCompact.image e.continuous)); obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := continuous_translates hh₁.continuous hc, continuous_translates (hh₁.continuous_fderiv one_ne_zero) (hc.fderiv ℝ); let G (z : E) : TestData := (L ((EuclidMotion.transl (e z)).actFn h), u (e z), v (e z)); have hL : ContinuousOn (fun z : E => L ((EuclidMotion.transl (e z)).actFn h)) (tsupport b) := (by rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro zs z hz; have hy := ((e.continuous.comp continuous_subtypeVal).tendsto z).comp hz; exact hL₂ _ _ (actFn_transl_mem_testsIn e hh hA z.2) (fun j => actFn_transl_mem_testsIn e hh hA (zs j).2) (tendstoC1_actFn_transl hh₁ hc hy)); have hg : ContinuousOn G (tsupport b) := hL.prodMk ((hu.prodMk hv).comp e.continuous).continuousOn; let Q := testGraph hK hA hL₁; have hG (z : E) (hz : z ∈ tsupport b) : G z ∈ Q := by
    have ht : ⇑(u (e z)) = (EuclidMotion.transl (e z)).actFn h := funext fun x => (eu (e z) x).trans (EuclidMotion.actFn_transl _ _ _).symm; exact show Compatible (supp h + e '' tsupport b) (G z) ∧ L (u (e z)) = (G z).1 from ⟨⟨fun x hx => (by have hm := (actFn_transl_mem_testsIn (b := b) e hh Set.Subset.rfl hz).2; rw [Moments.supp_eq_tsupport, ← ht] at hm; exact image_eq_zero_of_notMem_tsupport (fun hx' => hx (hm hx'))), fun x => (by change HasFDerivAt (u (e z)) (v (e z) x) x; rw [funext (eu (e z)), ev]; exact (hasFDerivAt_comp_sub (e z)).2 (hh₁.differentiable one_ne_zero _).hasFDerivAt)⟩, congrArg L ht⟩
  obtain ⟨hm, hproj⟩ := integral_smul_mem (V := TestData) (G := G) μ hb hbc hg Q (testGraph_closed hK hA hL₁ hL₂) hG; let I := ∫ z, b z • G z ∂μ; have hI : Compatible (supp h + e '' tsupport b) I ∧ L I.2.1 = I.1 := hm; have he : ⇑I.2.1 = Smearing.conv μ e b h := funext fun x => by let value : TestData →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ x).comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)); exact (hproj value).2.trans (by change (∫ z, b z * u (e z) x ∂μ) = ∫ z, b z * h (x - e z) ∂μ; simp only [eu])
  rw [← he, hI.2]
  let first : TestData →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ _
  exact ⟨hI.1.test hK hA, hproj first⟩
theorem conv_mem_testsIn (hb : Continuous b) (hbc : HasCompactSupport b) (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A) : Smearing.conv μ e b h ∈ testsIn A :=
  (conv_and_integral μ e (L := fun _ => 0) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => tendsto_const_nhds) hb hbc hh hA).1
end OneSlot  open Moments (EntriesSupportedIn MomentContinuous momentAt)
theorem tendstoC1_const (f : R4 → ℂ) : TendstoC1 (fun _ => f) f := by have h (g : R4 → ℂ) : TendstoUniformly (fun (_ : ℕ) => g) g atTop := fun _ hs => Eventually.of_forall fun _ _ => refl_mem_uniformity hs; exact ⟨h f, fun _ => h _⟩
variable {S : PhaseFamily} {q : ℕ} {A : Fin q → Set R4}
theorem componentsSupportedIn_update {g : Fin q → R4 → ℂ} {l : Fin q} (hg : ∀ k, k ≠ l → g k ∈ testsIn (A k)) {u : R4 → ℂ} (hu : u ∈ testsIn (A l)) : EntriesSupportedIn A (Function.update g l u) := fun k => by
  open Classical in rcases Decidable.em (k = l) with rfl | hk
  · { rwa [Function.update_self] }; · { simpa only [Function.update_of_ne hk] using! hg k hk }
omit [FiniteDimensional ℝ E] in
theorem momentAt_update_conv (hd : Pairwise fun k l => Disjoint (A k) (A l)) (hlin : TensorComponents.IsComplexMultilinear S) (hcont : ∀ f, EntriesSupportedIn A f → MomentContinuous S A f) {g : Fin q → R4 → ℂ} {l : Fin q} (hg : ∀ k, k ≠ l → g k ∈ testsIn (A k)) {b : E → ℂ} {h : R4 → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b) (hh : h ∈ C1c ℂ) (hA : supp h + e '' tsupport b ⊆ A l) : momentAt S (Function.update g l (Smearing.conv μ e b h)) = ∫ z : E, b z * momentAt S (Function.update g l ((EuclidMotion.transl (e z)).actFn h)) ∂μ := by
  refine (conv_and_integral μ e (L := fun u => momentAt S (Function.update g l u)) ?_ ?_ hb hbc hh hA).2.2
  · intro u v hu hv a a'
    have hc {w : R4 → ℂ} (hw : w ∈ testsIn (A l)) : ComplexComponents (Function.update g l w) :=
      let h := componentsSupportedIn_update hg hw
      ⟨Nat.zero_lt_of_lt l.isLt, fun i => (h i).1, fun _ _ hij => (hd hij).mono (h _).2 (h _).2⟩
    have ht := (hlin q l a a' (Function.update g l u) v (hc hu) (by rw [Function.update_idem]; exact hc hv)).2; simp only [Function.update_self, Function.update_idem] at ht; exact ht
  · intro g₀ gs h₀ hs hc; refine hcont _ (componentsSupportedIn_update hg h₀) (fun j => Function.update g l (gs j)) (fun j _ => componentsSupportedIn_update hg (hs j)) fun k => ?_; rcases (open Classical in Decidable.em (k = l)) with rfl | hk
    · { simpa only [Function.update_self] using hc }; · { simp only [Function.update_of_ne hk]; exact tendstoC1_const _ }
/-- A one-coordinate integration rule can be applied simultaneously in all slots. After the first variable is fixed, the remaining functional obeys the same rule. -/ private theorem integrate_slots {F : Type} {n : ℕ} (P : Fin n → Set F) (u : Fin n → E → F) (v : Fin n → F) (b : Fin n → E → ℂ) (L : (Fin n → F) → ℂ) (hb : ∀ i, Continuous (b i)) (hbc : ∀ i, HasCompactSupport (b i)) (hu : ∀ i, ∀ z ∈ tsupport (b i), u i z ∈ P i) (hv : ∀ i, v i ∈ P i) (hc : ContinuousOn (fun y : Fin n → E => L fun i => u i (y i)) (Set.univ.pi fun i => tsupport (b i))) (hstep : ∀ i w, (∀ j, j ≠ i → w j ∈ P j) → L (Function.update w i (v i)) = ∫ z, b i z * L (Function.update w i (u i z)) ∂μ) : L v = ∫ y : Fin n → E, (∏ i, b i (y i)) * L (fun i => u i (y i)) ∂(Measure.pi fun _ => μ) := by
  have : SigmaFinite μ := inferInstance
  induction n with
  | zero => rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), integral_dirac]; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]; exact congrArg L (Subsingleton.elim _ _)
  | succ n ih =>
    let g (y : Fin (n + 1) → E) := (∏ i, b i (y i)) * L (fun i => u i (y i)); have hint : Integrable g (Measure.pi fun _ => μ) := (by have h := (continuous_finsetProd Finset.univ fun i _ => (hb i).comp (continuous_apply i) : Continuous fun y : Fin (n+1) → E => ∏ i, b i (y i)).continuousOn.mul hc; refine (h.integrableOn_compact (isCompact_univ_pi fun i => (hbc i).isCompact)).integrable_of_forall_notMem_eq_zero ?_; intro y hy; obtain ⟨i, hi⟩ : ∃ i, y i ∉ tsupport (b i) := (by simpa [Set.mem_pi] using hy); exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (show b i (y i) = 0 from image_eq_zero_of_notMem_tsupport hi)) _); have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have he (z : E) (y : Fin n → E) : (Fin.cons (u 0 z) (fun j => u j.succ (y j)) : Fin (n+1) → F) = fun i => u i ((Fin.cons z y : Fin (n+1) → E) i) :=
      funext fun i => by cases i using Fin.cases <;> simp
    have htail (z : E) (hz : z ∈ tsupport (b 0)) : L (Fin.cons (u 0 z) (Fin.tail v)) = ∫ y : Fin n → E, (∏ j, b j.succ (y j)) * L (Fin.cons (u 0 z) fun j => u j.succ (y j)) ∂(Measure.pi fun _ => μ) := by
      refine ih (Fin.tail P) (Fin.tail u) (Fin.tail v) (Fin.tail b) (fun w => L (Fin.cons (u 0 z) w)) (fun _ => hb _) (fun _ => hbc _) (fun _ => hu _) (fun _ => hv _) ?_ ?_
      · have hp : Continuous fun y : Fin n → E => (Fin.cons z y : Fin (n+1) → E) := continuous_const.finCons continuous_id
        exact (hc.comp hp.continuousOn (show Set.MapsTo (fun y : Fin n → E => (Fin.cons z y : Fin (n+1) → E)) (Set.univ.pi fun j => tsupport (b j.succ)) (Set.univ.pi fun i => tsupport (b i)) by
          intro y hy i _
          cases i using Fin.cases with
          | zero => simpa using hz
          | succ j => simpa using hy j (Set.mem_univ _))).congr fun y _ => congrArg L (he z y)
      · intro j w hw; simp only [Fin.cons_update]; apply hstep; intro i hi
        cases i using Fin.cases with
        | zero => simpa using hu 0 z hz
        | succ l => simpa using! hw l (fun h => hi (congrArg Fin.succ h))
    have hs := hstep 0 v (fun i _ => hv i); rw [Function.update_eq_self] at hs; change L v = ∫ y, g y ∂(Measure.pi fun _ => μ); rw [hs, ← hμ.integral_comp' g]; refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (integral_prod _ ((hμ.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint)).symm; simp only [Function.comp_apply, g, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; by_cases hz : z ∈ tsupport (b 0)
    · { rw [← Fin.cons_self_tail v, Fin.update_cons_zero, htail z hz, ← integral_const_mul]; simp only [mul_assoc, he] }; · { simp [image_eq_zero_of_notMem_tsupport hz] }
theorem integrate_moments {b : Fin q → E → ℂ} {h : Fin q → R4 → ℂ} (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hlin : TensorComponents.IsComplexMultilinear S) (hcont : ∀ f, EntriesSupportedIn A f → MomentContinuous S A f) (hh : ∀ i, h i ∈ C1c ℂ) (hb : ∀ i, Continuous (b i)) (hbc : ∀ i, HasCompactSupport (b i)) (hs : ∀ i, supp (h i) + e '' tsupport (b i) ⊆ A i) : momentAt S (fun i => Smearing.conv μ e (b i) (h i)) = ∫ y : Fin q → E, (∏ i, b i (y i)) * momentAt S (fun i => (EuclidMotion.transl (e (y i))).actFn (h i)) ∂(Measure.pi fun _ => μ) := by
  have hu (i) {z} (hz : z ∈ tsupport (b i)) := actFn_transl_mem_testsIn e (hh i) (hs i) hz
  refine integrate_slots μ (fun i => testsIn (A i)) (fun i z => (EuclidMotion.transl (e z)).actFn (h i)) (fun i => Smearing.conv μ e (b i) (h i)) b (momentAt S) hb hbc (fun i z hz => hu i hz) (fun i => conv_mem_testsIn μ e (hb i) (hbc i) (hh i) (hs i))
    ?_ fun i g hg => momentAt_update_conv μ e hd hlin hcont hg (hb i) (hbc i) (hh i) (hs i)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro ys y hy; refine hcont (fun i => (EuclidMotion.transl (e (y.1 i))).actFn (h i)) (fun i => hu i (y.2 i (Set.mem_univ _))) (fun j i => (EuclidMotion.transl (e ((ys j).1 i))).actFn (h i)) (fun j _ i => hu i ((ys j).2 i (Set.mem_univ _))) fun i => ?_; have ht := (mem_C1c_iff _).1 (hh i); refine tendstoC1_actFn_transl ht.1 ht.2 ?_; exact (e.continuous.tendsto _).comp (((continuous_apply i).tendsto _).comp ((continuous_subtypeVal.tendsto _).comp hy))
end EuclideanFunctionals.Smearing  end  end YangMills.Construction  namespace YangMills.Construction.EuclideanFunctionals.InsertionForm  variable {M : SharpScale} {S : PhaseFamily} {c : ℝ} {F A : FreeSep}
private theorem termMoment_tendsto (hmoments : Moments.MomentBoundsTheorem) (σ : EuclidFunctionalWithRecon M S) {X Y : FnList} (hc : 0 < c) (t : PairSpec c X Y) {Q : Set R4} (hQ : IsCompact Q) (hQc : Q ⊆ timeSlab c) {hs : ℕ → R4 → ℂ} {h : R4 → ℂ} (hhs : ∀ j, 1 ≤ j → hs j ∈ C1c ℂ ∧ supp (hs j) ⊆ Q) (hh : h ∈ C1c ℂ) (hsupp : supp h ⊆ Q) (hconv : TendstoC1 hs h) : Tendsto (fun j => termMoment S X Y (hs j)) atTop (𝓝 (termMoment S X Y h)) := by
  obtain ⟨b, hb, hQb⟩ := coveringTest hQ hQc; have hB := complexFamily_componentFn hc t hb; let K i := supp (entryFn X Y b i); have hK (i) : IsCompact (K i) := by rw [show K i = tsupport (entryFn X Y b i) from supp_eq_tsupport _]; exact ((mem_C1c_iff _).1 (hB.mem i)).2
  have hm (g) (hg : g ∈ C1c ℂ) (hs : supp g ⊆ Q) : Moments.EntriesSupportedIn K (entryFn X Y g) := fun l => by refine ⟨(complexFamily_componentFn hc t ⟨hg, hs.trans hQc⟩).mem l, ?_⟩; open Classical in exact if hl : l = insertIdx X Y then (by simpa [hl, K, componentFn_insertIdx] using hs.trans hQb) else (by rw [componentFn_of_ne X Y g b hl])
  have h₀ := hm h hh hsupp; simp only [termMoment]; refine hmoments M S σ _ (by omega) _ hK hB.disjoint _ h₀ (fun j => entryFn X Y (hs j)) (fun j hj => hm _ (hhs j hj).1 (hhs j hj).2) fun l => ?_
  open Classical in exact if hl : l = insertIdx X Y then (by simpa only [hl, componentFn_insertIdx] using hconv) else (by simp only [componentFn_of_ne X Y _ 0 hl]; exact Smearing.tendstoC1_const _)
theorem continuousUnderC1 (hmoments : Moments.MomentBoundsTheorem) (σ : EuclidFunctionalWithRecon M S) (hc : 0 < c) (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c)) : ContinuousUnderC1 S c F A := fun Q hQ hQc hs h hhs hh hsupp hconv => by simp only [insertion_eq_sum]; refine tendsto_finsetSum _ fun X hX => tendsto_finsetSum _ fun Y hY => ?_; exact (termMoment_tendsto hmoments σ hc (pairSpec_of (mem_finCombIn_iff.mp hF X hX) (mem_finCombIn_iff.mp hA Y hY)) hQ hQc hhs hh hsupp hconv).const_mul _
theorem smearingFormula (hlin : LinearInInsert S c F A) (hcont : ContinuousUnderC1 S c F A) : SmearingFormula S c F A := fun φ k hφ hφc hk hsum => by let Q := supp φ + supp k; have hQ : IsCompact Q := (by unfold Q; rw [supp_eq_tsupport, supp_eq_tsupport]; exact hφc.isCompact.add ((mem_C1c_iff _).1 hk).2.isCompact); let e := ContinuousLinearMap.id ℝ R4; have hsub : supp k + e '' tsupport φ ⊆ Q := (by change supp k + id '' supp φ ⊆ supp φ + supp k; rw [Set.image_id, add_comm]); obtain ⟨hmem, hi, he⟩ := Smearing.conv_and_integral volume e (L := fun g => insertion S F g A) (A := Q) (b := φ) (h := k) (fun u v hu hv a b => hlin a b u v ⟨hu.1, hu.2.trans hsum⟩ ⟨hv.1, hv.2.trans hsum⟩) (fun g gs hg hgs => hcont Q hQ hsum gs g (fun j _ => hgs j) hg.1 hg.2) hφ hφc hk hsub; exact ⟨hmem.1, hmem.2, hi, he⟩
theorem insertionFormTheorem_holds (hmoments : Moments.MomentBoundsTheorem) (htensor : TensorComponents.MomentMultilinearity) (hinvariance : MomentSymmetry.ReductionHolds) : InsertionFormTheorem := fun M S σ c hc F hF A hA => by have hcont := continuousUnderC1 hmoments σ hc hF hA; exact ⟨translationCovariance (hinvariance M S σ).2 hF hA, hcont, smearingFormula (linearInInsert ((htensor S).1) hc hF hA) hcont⟩
