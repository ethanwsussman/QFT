import YangMills.Gibbs.Fields.ReflectionPositivityAndOneTranslationProof
import YangMills.Gibbs.Fields.LatticeIsometriesOfFourSpaceAsBijections
import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
open Filter MeasureTheory Topology
open scoped ComplexConjugate ComplexOrder Matrix InnerProductSpace
namespace YangMills.Construction.ReflectionPositivity.LimitSymmetryArgument
open YangMills.Construction.ReflectionPositivity.RepresentativeCovariance
open YangMills.Construction.InfiniteLattice (IsSymmetricUnder LatticeSymmetry AmbientSpace refinedSpacing
  frameSymmetry hyperplaneReflect)
open YangMills.Construction.LimitConventions (ApproxTriple)
open YangMills.Construction.LatticeConventions (NormalHyperplane supNorm)
open YangMills.Construction.Mirrors (ReflectingHyperplane)
open YangMills.Construction.SeparatedTuples (SepTuple push pushSpan basisVec supportedIn)
section Spacing
variable {L : ℕ}
theorem exists_tendsto_int_mul_refinedSpacing_le (hL : 1 < L) (c : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, ∃ q : ℤ, u n = (q : ℝ) * refinedSpacing L n) ∧ (∀ n, u n ≤ c) ∧ Tendsto u atTop (𝓝 c) := by
  let u (n : ℕ) := (⌊c / refinedSpacing L n⌋ : ℝ) * refinedSpacing L n
  have hu (n) : u n ≤ c := (le_div_iff₀ (refinedSpacing_pos hL n)).mp (Int.floor_le _)
  have hlow : Tendsto (fun n : ℕ => c - refinedSpacing L n) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (tendsto_refinedSpacing_zero hL)
  refine ⟨u, fun n => ⟨_, rfl⟩, hu,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) hu⟩
  have h := (div_lt_iff₀ (refinedSpacing_pos hL n)).mp (Int.lt_floor_add_one (c / refinedSpacing L n))
  rw [add_mul, one_mul] at h; exact sub_le_iff_le_add.mpr h.le
theorem closure_posAdicGridPoints (hL : 1 < L) : closure (SeparatedTuples.posAdicGridPoints L) = Set.Ici 0 := by
  rw [← closure_Ioi]
  refine subset_antisymm (closure_mono Set.inter_subset_right) (closure_minimal ?_ isClosed_closure)
  intro x hx; obtain ⟨u, hu, -, ht⟩ := exists_tendsto_int_mul_refinedSpacing_le hL x
  exact mem_closure_of_tendsto ht ((ht.eventually (lt_mem_nhds (show 0 < x from hx))).mono
    fun k hk => ⟨Set.mem_iUnion.2 ⟨k, hu k⟩, hk⟩)
end Spacing
section Mirrors
noncomputable def toNormalHyperplane (M : ReflectingHyperplane) (c : ℝ) : NormalHyperplane where
  normal := M.normalVec
  level := c
  normal_valid := by
    rcases M.normalVec_mem with ⟨μ, h⟩ | ⟨μ, ν, hlt, h⟩
    · exact Or.inl ⟨μ, h⟩
    · exact Or.inr ⟨μ, ν, hlt.ne, h⟩
theorem toNormalHyperplane_reflect (M : ReflectingHyperplane) :
    (toNormalHyperplane M M.offset).reflect = M.reflect := by
  rw [NormalHyperplane.reflect_eq_hyperplaneReflect, M.reflect_eq_hyperplaneReflect]; rfl
/-- Compact support on the open side leaves room for the plaquette halo. -/
theorem eventually_halo_in_halfSpace {L : ℕ} (T : ApproxTriple L) (hL : 1 < L)
    (M : ReflectingHyperplane) {X : SepTuple} (hX : X ∈ supportedIn M.positiveSide) :
    ∀ᶠ j in atTop, supportHalo (refinedSpacing L (T.cutoff j)) X ⊆ (toNormalHyperplane M M.offset).upperHalfSpace := by
  have hK := SepTuple.isCompact_union_tsupport X
  have hU : IsOpen M.positiveSide := isOpen_lt continuous_const (by
    change Continuous (fun x : AmbientSpace => M.normalVec ⬝ᵥ x); simp only [dotProduct]
    fun_prop)
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open hU (Set.iUnion₂_subset fun f hf => hX f hf)
  filter_upwards [(tendsto_refinedSpacing_scale T hL).eventually_le_const hδ] with j hj
  intro y hy; change M.offset ≤ M.normalVec ⬝ᵥ y
  apply le_of_lt; apply h; rw [supportHalo_eq_cthickening] at hy
  exact Metric.cthickening_mono (show refinedSpacing L (T.cutoff j) / 2 ≤ δ by linarith) _ hy
end Mirrors
section Values
variable {L : ℕ} (T : ApproxTriple L)
theorem actOn_tupleRep {j : ℕ+} (hb : RepsCompatible T j) (r : LatticeSymmetry (refinedSpacing L (T.cutoff j)))
    (X : SepTuple) : r.actOn (fun U => (T.tupleRep j X U : ℂ)) = fun U => (T.tupleRep j (push r.toFun X) U : ℂ) := by
  have h := hb.1 r (basisVec X)
  rwa [LatticeScalarProduct.spanRep_basisVec, FormProperties.pushSpan_basisVec, LatticeScalarProduct.spanRep_basisVec] at h
/-- The finite quadratic form is a Gram form in the lattice mirror space. -/
theorem reflection_sum_nonneg_at {ι : Type} [Fintype ι] (X : ι → SepTuple) (c : ι → ℂ) {j : ℕ+}
    (hb : RepsCompatible T j) (hl : RepsLocalized T j)
    {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror (refinedSpacing L (T.cutoff j)))
    (hrp : NormalHyperplane.IsReflectionPositiveAcrossMirror hQ (T.state j))
    (hprod : ∀ b b', SepTuple.Composable (push Q.reflect (X b)) (X b'))
    (hside : ∀ b, supportHalo (refinedSpacing L (T.cutoff j)) (X b) ⊆ Q.upperHalfSpace) :
    0 ≤ ∑ b, ∑ b', conj (c b) * c b' * ((∫ U, T.tupleRep j (SepTuple.juxt (push Q.reflect (X b)) (X b')) U
        ∂T.state j : ℝ) : ℂ) := by
  let F (b : ι) : NormalHyperplane.upperObservables (refinedSpacing L (T.cutoff j)) Q :=
    ⟨fun U => (T.tupleRep j (X b) U : ℂ), Set.mem_iUnion₂.2
      ⟨_, (hl (X b)).2.2, by rw [Set.inter_eq_right.2 (hside b)]; exact (hl (X b)).2.1⟩⟩
  have hpos := LatticeConventions.TranslationReflectionProof.upperReflectionForm_isPosSemidef hQ (T.state j) hrp
  have hpair (b b' : ι) : NormalHyperplane.upperReflectionForm hQ (T.state j) (F b) (F b') =
      ((∫ U, T.tupleRep j (SepTuple.juxt (push Q.reflect (X b)) (X b')) U ∂T.state j : ℝ) : ℂ) := by
    dsimp only [NormalHyperplane.upperReflectionForm, NormalHyperplane.reflectionForm, F]
    rw [actOn_tupleRep T hb, hb.2.1 _ _ (hprod b b'), ← integral_complex_ofReal]
    simp only [LatticeConventions.conjFun, Complex.conj_ofReal, Pi.mul_apply, Complex.ofReal_mul]; rfl
  have h := hpos.nonneg (∑ b, c b • F b); rw [← FormCompletion.inner_classVec hpos, map_sum, sum_inner] at h
  simpa only [map_smul, inner_sum, Finset.mul_sum, inner_smul_left, inner_smul_right,
    FormCompletion.inner_classVec hpos, hpair, mul_assoc, mul_left_comm] using h
end Values
-- The temporal and diagonal reflections both fix the origin. At this level
-- every refining lattice has the required mirror.
private theorem reflection_sum_nonneg {L : ℕ} (T : ApproxTriple L) {σ : SepTuple → ℝ} (hL : 1 < L)
    (hlim : T.ConvergesTo σ) (hrp : T.IsReflPos) (hreps : ∀ j, RepsCompatible T j ∧ RepsLocalized T j)
    (hfacts : SeparatedTuples.BasicFacts.MainFacts) (M : ReflectingHyperplane) (hM : M.offset = 0)
    {ι : Type} [Fintype ι] (X : ι → SepTuple) (hX : ∀ b, X b ∈ supportedIn M.positiveSide) (c : ι → ℂ) :
    0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (σ (SepTuple.juxt (push M.reflect (X b)) (X b')) : ℂ) := by
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun b' _ =>
    ((Complex.continuous_ofReal.tendsto _).comp
      (hlim (SepTuple.juxt (push M.reflect (X b)) (X b')))).const_mul (conj (c b) * c b')) ?_
  filter_upwards [eventually_all.2 fun b => eventually_halo_in_halfSpace T hL M (hX b)] with j hj
  have hQ : (toNormalHyperplane M M.offset).IsLatticeMirror (refinedSpacing L (T.cutoff j)) :=
    ⟨fun _ => ⟨0, by simp [toNormalHyperplane, hM]⟩, fun _ => ⟨0, by simp [toNormalHyperplane, hM]⟩⟩
  have h := reflection_sum_nonneg_at T X c (hreps j).1 (hreps j).2 hQ ((hrp j).2 _ hQ)
    (fun b b' => by
      rw [toNormalHyperplane_reflect]
      exact (hfacts.1 M (X b) (X b') (hX b) (hX b')).2) hj
  rw [toNormalHyperplane_reflect] at h; exact h
theorem limitHasSymmetries (hMove : MovingTests.TranslatesTendsto)
    (hcovariance : ReflectionPositivity.RepresentativeCovariance.RepresentativesCovariantAndLocal)
    (hstates : LatticeConventions.ReflectionPositiveStates.Statement) (hfacts : SeparatedTuples.BasicFacts.MainFacts) :
    ReflectionPositivity.LimitSymmetries.LimitHasSymmetries := fun D T σ hcont hrp hlim => by
  have hL := D.isAdmissible
  have hL1 : 1 < D.L := lt_of_lt_of_le (by norm_num) hL.2
  have hsym : σ.IsPermInvariant := fun X ς =>
    tendsto_nhds_unique (hlim (X.reorder ς)) ((hlim X).congr fun j => by
      obtain ⟨τ, he, hp, -⟩ := (hcovariance D.L hL T j).2.2.2
      rw [← he, ← he, hp X ς])
  have hcov := hcovariance D.L hL T
  have invariant {ρ : AmbientSpace → AmbientSpace}
      (h : ∀ᶠ j in atTop, ∃ r : LatticeSymmetry (refinedSpacing D.L (T.cutoff j)), r.toFun = ρ) :
      σ.IsInvariant ρ := fun X => by
    refine tendsto_nhds_unique_of_eventuallyEq (hlim (push ρ X)) (hlim X) ?_
    filter_upwards [h] with j hj
    obtain ⟨r, rfl⟩ := hj
    have hr := (hstates ⟨refinedSpacing D.L (T.cutoff j), refinedSpacing_pos hL1 _⟩ (T.state j)
      (hrp j).1 (hrp j).2).1.1 r _ ((hcov j).2.2.1 X).2.1.1
    rw [actOn_tupleRep T (hcov j).2.1, integral_complex_ofReal, integral_complex_ofReal] at hr
    exact Complex.ofReal_inj.mp hr
  refine ⟨hsym, ⟨fun v X => ?_, fun f => invariant (Eventually.of_forall fun _ => ⟨frameSymmetry f, rfl⟩)⟩,
    fun M hM _ _ X hX c => reflection_sum_nonneg T hL1 hlim hrp
      (fun j => ⟨(hcov j).2.1, (hcov j).2.2.1⟩) hfacts M hM X hX c⟩
  choose u hu _ ht using fun μ => exists_tendsto_int_mul_refinedSpacing_le hL1 (v μ)
  have hlim' : Tendsto (fun n μ => u μ n) atTop (𝓝 v) := tendsto_pi_nhds.2 ht
  obtain ⟨r, hr⟩ := hMove X _ v hlim' SepTuple.nil (fun f hf => by simp [SepTuple.nil] at hf)
  have hinv (n : ℕ) : σ (push (SeparatedTuples.translate fun μ => u μ n) X) = σ X := by
    refine invariant ?_ X
    have hall : ∀ᶠ j in atTop, ∀ μ : Fin 4, ∃ q : ℤ, u μ n = (q : ℝ) * refinedSpacing D.L (T.cutoff j) :=
      eventually_all.2 fun μ => eventually_int_mul_refinedSpacing_scale T hL1 (hu μ n)
    filter_upwards [hall] with j hj
    choose q hq using hj
    exact ⟨InfiniteLattice.shift ⟨fun μ => u μ n, q, hq⟩, rfl⟩
  have h := hcont r _ _ hr; simp only [FormProperties.nil_juxt] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hinv n).symm)
end YangMills.Construction.ReflectionPositivity.LimitSymmetryArgument
namespace YangMills.Construction.ReflectionPositivity.LimitContraction
open TupleForm (reflectedCorrelation)
theorem contractionBound_holds (hFormula : LatticeScalarProduct.LatticeFormula)
    (hFacts : SeparatedTuples.BasicFacts.MainFacts) (hMove : MovingTests.TranslatesTendsto)
    (hOne : LatticeConventions.ReflectionPositiveStates.Statement) :
    ContractionBound := fun D T σ hcont hRP hLim Z t ht => by
  obtain ⟨⟨δ, hδ, hZδ, -⟩, hall⟩ := hFormula D T σ hLim Z Z
  obtain ⟨hrep, hadic⟩ := hall δ hδ hZδ hZδ
  obtain ⟨hRefl, hPush⟩ := hFacts
  have hc : ContinuousOn (fun v => reflectedCorrelation σ Z v) {v | 0 ≤ TimeAxis.timeComponent v} :=
    FormProperties.continuousOn_spanExtension_value hPush hRefl hMove hcont Z.2 Z.2
  have hgrid := LimitSymmetryArgument.closure_posAdicGridPoints D.isAdmissible.two_le
  have hm : Set.MapsTo (fun s => reflectedCorrelation σ Z (twiceTimeShift s))
      (SeparatedTuples.posAdicGridPoints D.L) (Set.Icc 0 (reflectedCorrelation σ Z 0)) :=
    fun _ hs => contraction_of_mem_adicGridPoints hOne D T σ hRP Z hδ hrep hadic hs.1 hs.2.le
  have hbound := hm.closure_of_continuousOn (by
    rw [hgrid]
    have ht : Continuous twiceTimeShift := by unfold twiceTimeShift; fun_prop
    refine hc.comp ht.continuousOn fun r hr => ?_; change 0 ≤ TimeAxis.timeComponent (twiceTimeShift r)
    rw [twiceTimeShift, timeComponent_smul_basisVector]
    exact mul_nonneg (by norm_num) hr)
  rw [hgrid, isClosed_Icc.closure_eq] at hbound; obtain ⟨h₀, h₁⟩ := hbound (show t ∈ Set.Ici 0 from ht)
  rw [← reflectedCorrelation_zero]; exact ⟨h₀.2.symm, (h₀.2.trans h₁.2).symm, h₀.1, h₁.1⟩
end YangMills.Construction.ReflectionPositivity.LimitContraction
