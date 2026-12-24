import YangMills.Moments.Model.CanonicalDecompositionAlongStatesProof  import Mathlib.Analysis.LocallyConvex.Separation
noncomputable section  open Filter MeasureTheory Set  open scoped Topology  namespace YangMills.Wilson.MomentLimits  open Construction Construction.InfiniteLattice Construction.TestFunctions Construction.LimitTheorem Construction.SystemsWithFiveBounds  open Construction.SeparatedTuples (TupleFunctional)  open Construction.TestSpaces (SepTuple SepTupleOfCard)
/-- One set of candidate phase functionals at each cutoff. No topology or measure on the phases is required. The estimates hold at the cutoff itself. -/
structure PhaseWindow where
  states : ℕ → Set TupleFunctional
  M : ℝ
  N : BoundConstants
  hM : 1 ≤ M
  hN : N.Admissible
  linear : ∀ j, ∀ σ ∈ states j, σ.IsEntrywiseLinear
  ball : ∀ j, ∀ σ ∈ states j, ∀ {n} (X : SepTupleOfCard n) {d R : ℝ}, 0 < d → 0 < R → (∀ i, ∃ x, tsupport (X.1 i) ⊆ closedBallR4 x R) → HasSeparatedSupportsR4 X.1 d → |evalOnMap σ ⟨n,X⟩| ≤ N.momentBound n d R * ∏ i, sharpNormR4 M (X.1 i)
namespace PhaseWindow  variable (W : PhaseWindow)
def values : Set (SepTuple → ℝ) := {v | ∃ j, ∃ σ ∈ W.states j, v = evalOnMap σ}
def Hull : Type := ↥(closure W.values)
instance : TopologicalSpace W.Hull := inferInstanceAs (TopologicalSpace ↥(closure W.values))
instance : T2Space W.Hull := inferInstanceAs (T2Space ↥(closure W.values))
instance : MeasurableSpace W.Hull := borel _
instance : BorelSpace W.Hull := ⟨rfl⟩
def eval (s : W.Hull) (X : SepTuple) := s.1 X
theorem continuous_eval (X : SepTuple) : Continuous fun s : W.Hull => W.eval s X := (continuous_apply X).comp continuous_subtypeVal
theorem induction {P : (SepTuple → ℝ) → Prop} (closed : IsClosed {s | P s})
    (h : ∀ j, ∀ σ ∈ W.states j, P (evalOnMap σ)) (s : W.Hull) : P s.1 :=
  closure_minimal (t := {s | P s}) (by
    rintro _ ⟨j,σ,hσ,rfl⟩
    exact h j σ hσ) closed s.2
def phase (s : W.Hull) : TupleFunctional where
  toFun X := W.eval s (TupleLists.ofList X)
  map_nil := W.induction (P := fun v => v (TupleLists.ofList SeparatedTuples.SepTuple.nil) = 1)
    (isClosed_eq (continuous_apply _) continuous_const) (fun _ σ _ => by rw [evalOnMap, TupleLists.toList_ofList, σ.map_nil]) s
theorem eval_phase (s : W.Hull) (X : SepTuple) : evalOnMap (W.phase s) X = W.eval s X := by change W.eval s (TupleLists.ofList (TupleLists.toList X)) = _; rw [TupleLists.ofList_toList]
theorem phase_linear (s : W.Hull) : (W.phase s).IsEntrywiseLinear := by intro k i a b f g h hf hg hh hfg hi hhf; refine W.induction (P := fun v => v (TupleLists.ofList ⟨_,hh⟩) = a * v (TupleLists.ofList ⟨_,hf⟩) + b * v (TupleLists.ofList ⟨_,hg⟩)) (isClosed_eq (continuous_apply _) (by fun_prop)) ?_ s; intro j σ hσ; simp only [evalOnMap, TupleLists.toList_ofList]; exact W.linear j σ hσ k i a b f g h hf hg hh hfg hi hhf
theorem phase_multilinear (s : W.Hull) : TestSpaces.IsSepFunctional (evalOnMap (W.phase s)) := ReflectionPositivity.LimitSymmetries.isMultilinearSepFunctional_of_tupleFunctional
    _ _ (fun X => (by rw [evalOnMap, TupleLists.toList_ofList])) (W.phase_linear s)
theorem eval_bound (s : W.Hull) {n} (X : SepTupleOfCard n) {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hb : ∀ i, ∃ x, tsupport (X.1 i) ⊆ closedBallR4 x R) (hs : HasSeparatedSupportsR4 X.1 d) : |W.eval s ⟨n,X⟩| ≤ W.N.momentBound n d R * ∏ i, sharpNormR4 W.M (X.1 i) := W.induction (P := fun v => |v ⟨n,X⟩| ≤ W.N.momentBound n d R * ∏ i, sharpNormR4 W.M (X.1 i)) (isClosed_le (continuous_apply _).abs continuous_const)
    (fun j σ hσ => W.ball j σ hσ X hd hR hb hs) s
private theorem coordinateBound (X : SepTuple) : ∃ C : ℝ, ∀ j, ∀ σ ∈ W.states j, |evalOnMap σ X| ≤ C := by obtain ⟨R,d,hR,hd,hs⟩ := SeparatedTuplesR4.exists_separatedInBalls (A := fun i => tsupport (X.2.1 i)) (fun i => (X.2.2.1 i).2.1) X.2.2.2; exact ⟨_,fun j σ hσ => W.ball j σ hσ X.2 hd hR hs.1 ⟨hd,fun _ _ h => hs.2 h⟩⟩
instance compact : CompactSpace W.Hull := by choose C hC using W.coordinateBound; have hbox : IsCompact (Set.pi Set.univ fun X => Icc (-C X) (C X)) := isCompact_univ_pi fun _ => isCompact_Icc; exact isCompact_iff_compactSpace.1 (hbox.of_isClosed_subset isClosed_closure (closure_minimal (by rintro _ ⟨j,σ,hσ,rfl⟩ X -; exact abs_le.1 (hC X j σ hσ)) hbox.isClosed))
open Construction.AdmissibleConstants.DiagonalSubsequence  open TopologicalSpace (Compacts denseSeq denseRange_denseSeq)  open Construction.C1Banach Construction.ReflectionPositivity.LimitContinuity
private def compactCover (t : Finset (ℕ × ℕ)) : Compacts AmbientSpace := ⟨ballUnion t, isCompact_ballUnion t⟩
private abbrev SupportFamily (n : ℕ) := {t : Fin n → Finset (ℕ × ℕ) // Pairwise fun i j => Disjoint (ballUnion (P := AmbientSpace) (t i)) (ballUnion (t j))}
private abbrev Tests {n : ℕ} (t : SupportFamily n) := (i : Fin n) → Supported (compactCover (t.1 i))
private def tupleOn {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)) (z : ∀ i, Supported (O i)) : SepTuple := by let f (i) : c1Supported (O i) := z i; exact ⟨n, fun i => (f i).1, fun i => ⟨(f i).2.1, C1Banach.hasCompactSupport_of_mem (f i), Set.subset_univ _⟩, fun i j h => (hd h).mono (f i).2.2 (f j).2.2⟩
private theorem onSupports_eq (s : W.Hull) {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)) (z : ∀ i, Supported (O i)) : W.eval s (tupleOn O hd z) = onSupports (W.phase_linear s) O hd z := (W.eval_phase s (tupleOn O hd z)).symm
open Construction.ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
theorem continuous_onSupports (s : W.Hull) {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hD : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)) : Continuous (onSupports (W.phase_linear s) O hD) := by
  let Φ := onSupports (W.phase_linear s) O hD; obtain ⟨R,d,hR,hd,hS⟩ := SeparatedTuplesR4.exists_separatedInBalls (A := fun i => O i) (fun i => (O i).isCompact) hD
  suffices hb : ∀ z : (∀ i, Supported (O i)), ‖Φ z‖ ≤ |W.N.momentBound n d R| * (80 * W.M) ^ n * ∏ i, ‖z i‖ from (Φ.mkContinuous _ hb).cont
  intro z; rw [Real.norm_eq_abs, ← W.onSupports_eq s O hD z]; let f (i) : c1Supported (O i) := z i; have hs := hS.mono fun i => (f i).2.2; refine (W.eval_bound s (tupleOn O hD z).2 hd hR hs.1 ⟨hd,fun _ _ h => hs.2 h⟩).trans ?_; have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => sharpNormR4_nonneg W.M (f i).1) (fun i _ => sharpNormR4_le_c1NormR4 W.hM ⟨(f i).2.1, C1Banach.hasCompactSupport_of_mem (f i)⟩); rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp; rw [mul_assoc]; exact mul_le_mul (le_abs_self _) hp (Finset.prod_nonneg fun _ _ => sharpNormR4_nonneg _ _) (abs_nonneg _)
theorem phase_continuous (s : W.Hull) : (W.phase s).IsAdmissiblyContinuous := isAdmissiblyContinuous_of_continuous _ (W.phase_linear s) (fun O hd => W.continuous_onSupports s O hd)
/-- A countable family of evaluations separates the hull. Each test tuple belongs to one of countably many products of disjoint compact supports. On each such product the multilinear bound gives continuity in the tests. -/ instance metrizable : TopologicalSpace.MetrizableSpace W.Hull := by
  classical
  let e : W.Hull → (Σ n, SupportFamily n) → ℕ → ℝ := fun s t i => W.eval s (tupleOn (fun i => compactCover (t.2.1 i)) t.2.2 (denseSeq (Tests t.2) i)); refine ((show Continuous e from continuous_pi fun _ => continuous_pi fun _ => W.continuous_eval _).isClosedEmbedding ?_).isEmbedding.metrizableSpace; refine @fun s s' h => Subtype.ext (funext ?_); rintro ⟨n,X⟩; have hc (i) : IsCompact (tsupport (X.1 i)) := (X.2.1 i).2.1; obtain ⟨r, hr, hD⟩ := SeparatedTuplesR4.exists_disjoint_cthickenings hc X.2.2; choose t ht hu using fun i => exists_ballUnion_cover (hc i) hr; have hsub (i) : ballUnion (t i) ⊆ Metric.cthickening r (tsupport (X.1 i)) := fun y hy => Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr (hu i y hy)); let T : SupportFamily n := ⟨t, fun i j hij => (hD hij).mono (hsub i) (hsub j)⟩; let z : Tests T := fun i => ⟨X.1 i, (X.2.1 i).1, ht i⟩; let O i := compactCover (T.1 i); have hc (p : W.Hull) : Continuous fun u : Tests T => W.eval p (tupleOn O T.2 u) := (by simp only [W.onSupports_eq p O T.2]; exact W.continuous_onSupports p O T.2); exact congrFun ((denseRange_denseSeq (Tests T)).equalizer (hc s) (hc s') (congrFun h ⟨n,T⟩)) z
/-- Comparison at a fixed cutoff, before the thermodynamic limit. The phase may depend on the linear statistic, the volume and the tolerance. -/ def Dominates (j : ℕ) (m : ℕ → SepTuple → ℝ) : Prop := ∀ q : (SepTuple → ℝ) →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ σ ∈ W.states j, q (m k) ≤ q (evalOnMap σ) + ε
theorem mem_closedHull {j : ℕ} {m : ℕ → SepTuple → ℝ} {z : SepTuple → ℝ} (h : W.Dominates j m) (hz : ∀ X, Tendsto (fun k => m k X) atTop (𝓝 (z X))) : z ∈ closure (convexHull ℝ (evalOnMap '' W.states j)) := by
  by_contra hnot; obtain ⟨q,u,hu,huz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hnot; obtain ⟨⟨v,huv,hvz⟩, hq⟩ := exists_between huz, (show Tendsto (fun k => q (m k)) atTop (𝓝 (q z)) from (q.continuous.tendsto z).comp (tendsto_pi_nhds.mpr hz)); obtain ⟨k,⟨σ,hσ,hk⟩,hk'⟩ := ((h q (v-u) (sub_pos.mpr huv)).and_eventually (hq.eventually (lt_mem_nhds hvz))).exists; have hs := hu (evalOnMap σ) (subset_closure (subset_convexHull ℝ _ ⟨σ,hσ,rfl⟩)); linarith
theorem represent {j : ℕ} {z : SepTuple → ℝ} (hz : z ∈ closure (convexHull ℝ (evalOnMap '' W.states j))) : ∃ μ : ProbabilityMeasure W.Hull, (∀ X, ∫ s, W.eval s X ∂(μ : Measure W.Hull) = z X) ∧ ∀ U : Set W.Hull, IsOpen U → 0 < (μ : Measure W.Hull) U → ∃ s ∈ U, ∃ σ ∈ W.states j, ∀ X, W.eval s X = evalOnMap σ X := by
  let A : Set W.Hull := {s | ∃ σ ∈ W.states j, ∀ X, W.eval s X = evalOnMap σ X}
  obtain ⟨μ,hm,ho⟩ := ErgodicMixtures.represent A (fun X s => W.eval s X) W.continuous_eval z (closure_mono (convexHull_mono (by
    rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨(show W.Hull from ⟨evalOnMap σ,subset_closure ⟨j,σ,hσ,rfl⟩⟩), ⟨σ,hσ,fun _ => rfl⟩,rfl⟩ : evalOnMap '' W.states j ⊆ (fun s X => W.eval s X) '' A)) hz)
  refine ⟨μ,hm,fun U hU hμ => ?_⟩; obtain ⟨s,hs,hu⟩ := ho U hU hμ; exact ⟨s,hu,hs⟩
end PhaseWindow  end YangMills.Wilson.MomentLimits  namespace YangMills.Wilson.MomentLimits.PhaseWindow  section  variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Set Ω} {P : Set C(Ω,ℝ)}
/-- In applications B is shift invariant and P consists of functions supported in the positive half-space. -/ def Approximated (μ : Measure Ω) (P : Set C(Ω,ℝ)) (B : Set Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ F ∈ P, (∀ x, F x ∈ Icc 0 1) ∧ (∫ x, |B.indicator (fun _ => (1:ℝ)) x - F x| ∂μ) ≤ ε
end  open Construction Construction.LimitTheorem  open Construction.TestSpaces (SepTuple)
/-- A separating linear form on the product of the moment coordinates can only inspect finitely many of them. -/ private theorem finite_statistic {ι : Type} (q : (ι → ℝ) →L[ℝ] ℝ) : ∃ (I : Finset ι) (a : ι → ℝ), ∀ f, q f = ∑ x ∈ I, f x * a x := by
  classical
  have hu : q ⁻¹' Set.Iio 1 ∈ 𝓝 (0 : ι → ℝ) := q.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simp)); rw [nhds_pi,Filter.mem_pi'] at hu; obtain ⟨I,t,ht,hsub⟩ := hu; have vanish (g : ι → ℝ) (hg : ∀ x ∈ I, g x = 0) : q g = 0 := by
    by_contra hn
    have hh : q ((q g)⁻¹ • g) < 1 := hsub (by
      intro x hx; rw [Pi.smul_apply,hg x hx,smul_zero]
      exact mem_of_mem_nhds (ht x))
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn] at hh; exact lt_irrefl _ hh
  refine ⟨I,fun i => q (Pi.single i 1),fun f => ?_⟩; let v := ∑ i ∈ I, f i • (Pi.single i (1 : ℝ)); have hv : q (f-v) = 0 := vanish _ fun x hx => by simp [v,Finset.sum_apply,Pi.single_apply,hx]
  rw [map_sub,sub_eq_zero] at hv; rw [hv]; simp [v,map_sum,smul_eq_mul]
/-- For each linear combination of finitely many tests one can choose a phase separately. There is no simultaneous approximation requirement. -/ def Compares (W : PhaseWindow) (j : ℕ) (m : ℕ → SepTuple → ℝ) : Prop := ∀ (I : Finset SepTuple) (a : SepTuple → ℝ), ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
    ∃ σ ∈ W.states j, ∑ X ∈ I, m k X * a X ≤ (∑ X ∈ I, evalOnMap σ X * a X) + ε
theorem Compares.dominates {W : PhaseWindow} {j : ℕ} {m : ℕ → SepTuple → ℝ} (h : W.Compares j m) : W.Dominates j m := fun q ε hε => by obtain ⟨I,a,he⟩ := finite_statistic q; simp_rw [he]; exact h I a ε hε
variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
def expectation (ν : ProbabilityMeasure Ω) (F : C(Ω,ℝ)) : ℝ := ∫ x, F x ∂(ν : Measure Ω)
def Extreme (P : Set (ProbabilityMeasure Ω)) (ν : ProbabilityMeasure Ω) : Prop := ν ∈ P ∧ expectation ν ∈ (expectation '' P).extremePoints ℝ
/-- A single extreme state can maximize any chosen finite statistic. The phase space need not itself be closed. Only the full state space is compact. -/ theorem maximize {P : Set (ProbabilityMeasure Ω)} (hP : IsCompact P) {ν : ProbabilityMeasure Ω} (hν : ν ∈ P) (F : SepTuple → C(Ω,ℝ)) (I : Finset SepTuple) (a : SepTuple → ℝ) : ∃ ρ, Extreme P ρ ∧ ∑ X ∈ I, expectation ν (F X) * a X ≤ ∑ X ∈ I, expectation ρ (F X) * a X := by
  let T := expectation '' P; have hk : IsCompact T := hP.image (continuous_pi fun f => ProbabilityMeasure.continuous_integral_of_compactSpace f); let q : (C(Ω,ℝ) → ℝ) →L[ℝ] ℝ := ∑ X ∈ I, a X • ContinuousLinearMap.proj (F X); have hq (v : C(Ω,ℝ) → ℝ) : q v = ∑ X ∈ I, v (F X) * a X := (by simp [q,mul_comm]); have hx : expectation ν ∈ T := mem_image_of_mem _ hν; have he : IsExposed ℝ T {y ∈ T | ∀ z ∈ T, q z ≤ q y} := fun _ => ⟨q,rfl⟩; obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨_,hx⟩ q.continuous.continuousOn; obtain ⟨y,hy⟩ := (he.isCompact hk).extremePoints_nonempty ⟨z,hz,hmax⟩; obtain ⟨ρ,hρ,rfl⟩ := hy.1.1
  exact ⟨ρ,⟨hρ,he.isExtreme.extremePoints_subset_extremePoints hy⟩, by simpa only [hq] using hy.1.2 _ hx⟩
/-- Take the volume limit along any convergent subsequence. It is enough to realize the same observables in each extreme state, with their constants of centring fixed by the original limit ν. -/ theorem compares_of_weakLimit {W : PhaseWindow} {j : ℕ} {P : Set (ProbabilityMeasure Ω)} (hP : IsCompact P) {ν : ProbabilityMeasure Ω} (hν : ν ∈ P) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) {m : ℕ → SepTuple → ℝ} (F : SepTuple → C(Ω,ℝ)) (hm : ∀ X, Tendsto (fun k => m (v k) X) atTop (𝓝 (expectation ν (F X)))) (hs : ∀ ρ, Extreme P ρ → ∃ σ ∈ W.states j, ∀ X, evalOnMap σ X = expectation ρ (F X)) : W.Compares j m := fun I a ε hε => by obtain ⟨ρ,hρ,hmax⟩ := maximize hP hν F I a; obtain ⟨⟨σ,hσ,e⟩, hu⟩ := hs ρ hρ, (tendsto_finsetSum I fun X _ => (hm X).mul_const (a X)).eventually (gt_mem_nhds (lt_add_of_le_of_pos hmax hε)); rw [frequently_atTop]; intro N; obtain ⟨k,hk,hk'⟩ := ((hv.eventually (eventually_ge_atTop N)).and hu).exists; exact ⟨v k,hk,σ,hσ,by simpa only [e] using le_of_lt hk'⟩
