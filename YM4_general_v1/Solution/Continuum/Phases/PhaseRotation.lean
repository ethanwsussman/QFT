import Solution.Continuum.Phases.LatticePhases  import Solution.Continuum.ReflectionPositivity.ConeAtLimit  import Solution.Continuum.Phases.PhaseInsertion
noncomputable section  open Filter MeasureTheory Set  section  open scoped Topology ComplexOrder ComplexConjugate  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.SeparatedTuples Construction.InfiniteLattice Construction.ReflectionPositivity Construction.ReflectionPositivity.TupleForm Construction.ReflectionPositivity.Reconstruction Construction.TheStatementsProvedTogether Construction.LimitTheorem  variable {σ : TupleFunctional} {τ : ℕ → TupleFunctional}
/-- The signed frames and mirrors here are genuine lattice symmetries. The transfer inequality follows from the axial and diagonal forms after taking the limit. -/
structure MirrorLaws (W : PhaseWindow) : Prop where
  frame : ∀ j, ∀ σ ∈ W.states j, ∀ f : PeriodicLattice.SignedFrame, σ.IsInvariant f.actOnVector
  mirror : ∀ j, ∀ σ ∈ W.states j, ∀ H : Mirrors.ReflectingHyperplane, H.offset = 0 → ∀ {ι : Type} [Fintype ι] (X : ι → SepTuple), (∀ b, X b ∈ supportedIn H.positiveSide) → ∀ c : ι → ℂ, 0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (σ (SepTuple.juxt (SeparatedTuples.push H.reflect (X b)) (X b')) : ℂ)
variable {W : PhaseWindow} {j : ℕ → ℕ}
theorem MirrorLaws.limit (h : W.MirrorLaws) (hs : ∀ i, τ i ∈ W.states (j i)) (hc : ∀ X, Tendsto (fun i => τ i X) atTop (𝓝 (σ X))) (hsym : TupleSymmetries σ) : LimitSymmetries.HasSymmetriesAndMirrors σ := ⟨hsym.perm,⟨hsym.translate,fun f X => (tendsto_nhds_unique (hc _) ((hc X).congr fun i => (h.frame _ _ (hs i) f X).symm))⟩,by
  intro H hH ι _ X hX c
  refine ge_of_tendsto' (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun b' _ => Tendsto.const_mul _ ((Complex.continuous_ofReal.tendsto _).comp (hc _))) ?_
  exact fun i => h.mirror _ _ (hs i) H hH X hX c⟩
theorem reconstruct (hm : LimitSymmetries.HasSymmetriesAndMirrors σ) (hsym : TupleSymmetries σ) (hcl : ComponentConditions.ClustersAtInfinity σ) : ∃ (p : HilbertSpaceBasics.IsPosSemidef (reflectionForm σ)), ∃ E, Reconstructed σ p E := by
  let hp := hsym.positive; have S : ShiftInputs σ hp := ⟨separatedTuples_basic.2,hsym.translate,contraction_of_cluster hsym hcl⟩; obtain ⟨C,hCone,hr⟩ := DirectSpectrum.build (timeShift σ hp) (spaceShift σ hp) (isOpSemigroup_timeShift S).1 (isOpSemigroup_timeShift S).2 (isSelfAdjoint_timeShift S) (fun t => (timeShift_spec S t).2) (spaceShift_zero S) (spaceShift_mul S) (fun v => Unitary.mem_iff.mpr (isUnitaryOp_spaceShift S v)) (spaceShift_comm_timeShift S) (fun t i => Rotated.five_point hsym hcl i (hm.2.2 (Rotated.plane i) rfl) t); refine ⟨hp,C,hCone,fun v hv F => ?_⟩
  have e : v 3 • timeBasisVec + embedSpatial (DirectSpectrum.spatial v) = v := funext fun i => by
    fin_cases i <;> simp [timeBasisVec, PeriodicLattice.coordVec, TimeAxis.timeIdx,
      embedSpatial, DirectSpectrum.spatial]
  rw [hr v hv, _root_.mul_apply_eq_comp,spaceShift_posClass S,timeShift_posClass S, FormProperties.shiftedSpan_shiftedSpan S.push (timeComponent_timeVec_nonneg _) (timeComponent_embedSpatial_nonneg _),spanClass_pushSpan S.push σ hp hv]; exact congrArg (posClass σ hp) (congrArg (fun w => FormProperties.shiftedSpan w F) e)
end YangMills.Wilson.MomentLimits.PhaseWindow  end  section  open scoped Topology  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.LimitTheorem  open Construction.SeparatedTuples hiding conjugation  open Construction.TestSpaces (SepTupleOfCard)  open Construction.TupleLists (ofList toList)  open Construction.TheStatementsProvedTogether Construction.LimitSequences.BoundedApprox
/-- Bounds for the phases measured relative to the common mean. -/
structure Estimates (W : PhaseWindow) (L : ℕ) (K : ℕ → ℕ) : Prop where
  laws : W.LatticeLaws L K
  cubes : W.CubeBound L K
  mirrors : W.MirrorLaws
  slab : W.SlabBound L
variable {W : PhaseWindow} {L : ℕ} {K j : ℕ → ℕ} {σ : TupleFunctional}
open EuclideanFunctionals in
private theorem products_decide_rotation : TwoPointRotationCriterion.ProductBoundCriterion := TwoPointRotationCriterion.productBoundCriterion_holds invariant_two_point_top_frequency_zero top_frequency_law (FullOrthogonalInvariance.holds_of_parts moments_invariant_reduce_timePlane rotation_invariance_plates_to_separated)
variable {ξ : W.Hull} {τ : ℕ → TupleFunctional}
private theorem higher_moment_rotation (h : W.Estimates L K) (hL : Conventions.IsAdmissibleBlockingFactor L) (hK : Tendsto K atTop atTop) (hj : Tendsto j atTop atTop) (hs : ∀ i, τ i ∈ W.states (j i)) (hc : ∀ X, Tendsto (fun i => τ i X) atTop (𝓝 (W.phase ξ X))) (hU : PairFunctions.HasVanishingAxialMoment (W.phase ξ)) : EuclideanFunctionals.TwoPointRotationCriterion.OrthogonalInvariantMoments ⟨W.phase ξ,W.phase_linear ξ⟩ := by
  let S : EuclideanFunctionals.PhaseFamily := ⟨W.phase ξ,W.phase_linear ξ⟩; have hz : EuclideanFunctionals.SlabInsertionTransfer.AgreesWithMomentFn (W.phase ξ) S := fun _ => rfl; have hsym := h.laws.symmetries hL.two_le hK hj hs hc; obtain ⟨hm, hcl⟩ := h.mirrors.limit hs hc hsym, h.cubes.cluster hL.two_le hK hj hs hc; obtain ⟨p,E,hE⟩ := reconstruct hm hsym hcl; obtain ⟨R,hR⟩ := direct_reconstruction separatedTuples_basic hz hE; let c : EuclideanFunctionals.SharpScale := ⟨W.M,W.hM⟩
  let A := @EuclideanFunctionals.EuclidFunctionalWithRecon.mk c S (moment_symmetric hz hm) (motion_invariant hz hm) W.N.momentBound
    (show EuclideanFunctionals.HasMomentBounds S c W.N.momentBound by intro n Rr d hR hd f hf hball hsep; obtain ⟨Y,hY⟩ := (TestSpaces.sepTupleListEquiv n).surjective ⟨List.ofFn f,hf⟩; have eY : Y.1 = f := List.ofFn_injective (congrArg Subtype.val hY); subst f; have key := W.eval_bound ξ Y hd hR hball ⟨hd,fun _ _ h => hsep h⟩; rw [← W.eval_phase] at key; exact key)
    (ReflectionPositivity.Reconstruction.PhysicalSpace (W.phase ξ) p) inferInstance inferInstance inferInstance R
  have cone : A.ConeCondition := (by change DirectSpectrum.Cone R.op; simpa only [hR] using hE.1); obtain ⟨b,B,c₀,hi⟩ := h.slab.insertion hL hj hs hc hsym.translate hz A cone; obtain ⟨C,hC⟩ := EuclideanFunctionals.PlateAverages.main insertionValue_properties one_insertion_operator c S A b B c₀ cone hi
  exact products_decide_rotation c S A cone _ C _ hC (mirror_gram separatedTuples_basic hz hm) (show PairFunctions.HasVanishingAxialPair (S.fn 2 le_rfl) by
    suffices he : (fun z => evalOnMap (W.phase ξ) ⟨2,(TestSpaces.sepTupleListEquiv 2).symm z⟩) = S.fn 2 le_rfl by rw [← he]; exact hU
    exact funext fun z => congrArg (S.fn 2 le_rfl) ((TestSpaces.sepTupleListEquiv 2).apply_symm_apply z))
/-- Orders two and higher are now the actual moments. Only the singleton has to be handled separately. -/ private theorem rotate_moments (hm : σ.IsEntrywiseLinear) {c : ℝ} (hc : ∀ X : SepTupleOfCard 1, evalOnMap σ ⟨1,X⟩ = c * ∫ u, X.1 0 u) (hV : EuclideanFunctionals.TwoPointRotationCriterion.OrthogonalInvariantMoments ⟨σ,hm⟩) : IsO4InvariantFunctional σ := fun Qm => by
  rw [show orthogonalMap Qm = OrthogonalAction.matMap Qm from funext fun x => add_zero (OrthogonalAction.matMap Qm x)]
  have step {m n : ℕ} (Y : SepTupleOfCard m) (X : SepTupleOfCard n) (he : toList ⟨m,Y⟩ =
    push (OrthogonalAction.matMap Qm) (toList ⟨n,X⟩)) : evalOnMap σ ⟨m,Y⟩ = evalOnMap σ ⟨n,X⟩ := by
    have hl : List.ofFn Y.1 = (List.ofFn X.1).map (Orthogonal.orthogonalAct Qm) := (congrArg Subtype.val he).trans (OrthogonalAction.Laws.push_matMap_coe Qm _); have hmn : m = n := (by simpa using congrArg List.length hl); subst m; rw [List.map_ofFn] at hl; have hYX := List.ofFn_injective hl; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact congrArg (evalOnMap σ) (TestSpaces.sepTuple_ext Y X rfl fun i => i.elim0)
    have hn₁ : 1 ≤ n := hn; rcases hn₁.eq_or_lt with rfl | hn
    · rw [hc, hc, hYX, Function.comp_apply, OrthogonalAction.Laws.integral_orthogonalAct]
    have hact : (EuclideanFunctionals.EuclidMotion.ofOrthogonalMatrix Qm).actList (List.ofFn X.1) = List.ofFn Y.1 := (by rw [EuclideanFunctionals.EuclidMotion.actList, List.map_ofFn, hYX]; exact congrArg List.ofFn (funext fun i => LimitSequences.CenteredLimitRotation.actFn_ofOrthogonalMatrix Qm (X.1 i))); have h := hV n hn Qm _ (TestSpaces.ofFn_mem_ambientSeparatedN X); rw [hact, ReflectionPositivity.AxisMirror.Ambient.evalOrZero, dite_eq_left (TestSpaces.ofFn_mem_ambientSeparatedN Y), ReflectionPositivity.AxisMirror.Ambient.evalOrZero, dite_eq_left (TestSpaces.ofFn_mem_ambientSeparatedN X)] at h; exact h
  intro T; have h := step (ofList (push (OrthogonalAction.matMap Qm) T)).2 (ofList T).2 (by exact show toList (ofList _) = push _ (toList (ofList _)) by rw [TupleLists.toList_ofList, TupleLists.toList_ofList]); change σ (toList (ofList (push (OrthogonalAction.matMap Qm) T))) = σ (toList (ofList T)) at h; simpa only [TupleLists.toList_ofList] using h
theorem Estimates.rotations (h : W.Estimates L K) (hL : Conventions.IsAdmissibleBlockingFactor L) (hK : Tendsto K atTop atTop) (hj : Tendsto j atTop atTop) (hs : ∀ i, τ i ∈ W.states (j i)) (hc : ∀ X, Tendsto (fun i => τ i X) atTop (𝓝 (W.phase ξ X))) (hU : PairFunctions.HasVanishingAxialMoment (W.phase ξ)) : IsO4InvariantFunctional (W.phase ξ) := by obtain ⟨c,_,h₁⟩ := h.laws.scalar hL hK hj hs hc; exact rotate_moments (W.phase_linear ξ) h₁ (higher_moment_rotation h hL hK hj hs hc hU)
