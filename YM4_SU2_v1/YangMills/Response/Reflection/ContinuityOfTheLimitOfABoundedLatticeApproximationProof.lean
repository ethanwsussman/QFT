import YangMills.Continuum.Tests.FunctionsOfClassC1SupportedInACompactSetFormABanachSpaceProof
open Filter Function Topology
namespace YangMills.Construction.ReflectionPositivity.LimitContinuity
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open YangMills.Construction.SeparatedTuples
private theorem componentAt_eq (Y : SepTuple) {i : ℕ} (hi : i < Y.1.length) : Y.componentAt i = Y.1[i] :=
  List.getD_eq_getElem _ _ hi
private theorem componentAt_isC1c (Y : SepTuple) {i : ℕ} (hi : i < Y.1.length) :
    IsC1c (Y.componentAt i) := (componentAt_eq Y hi).symm ▸ Y.2.1 _ (List.getElem_mem hi)
private theorem ofFn_componentAt (Y : SepTuple) {k : ℕ} (h : Y.size = k) :
    List.ofFn (fun i : Fin k => Y.componentAt i) = Y.1 := by
  subst h; apply List.ext_getElem
  · simp [SepTuple.size]
  · intro i h1 h2; simp only [List.getElem_ofFn]; exact componentAt_eq Y h2
open TestFunctions (c1Supported)
open TopologicalSpace (Compacts)
private theorem isDisjointlySupported_ofFn {k : ℕ} {O : Fin k → Compacts AmbientSpace}
    (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j)))
    (f : (i : Fin k) → c1Supported (O i)) : IsDisjointlySupported (List.ofFn fun i => (f i : RealValued)) := by
  refine ⟨fun g hg => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    exact ⟨(f i).2.1, (O i).isCompact.of_isClosed_subset (isClosed_tsupport _) (f i).2.2⟩
  · exact Disjoint.mono (f i).2.2 (f j).2.2 (hd (ne_of_lt hij))
private noncomputable def multilinearOfEntrywise {σ : TupleFunctional} (hσ : σ.IsEntrywiseLinear) {k : ℕ}
    (O : Fin k → Compacts AmbientSpace) (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j))) :
    MultilinearMap (RingHom.id ℝ) (fun i => c1Supported (O i)) ℝ := by
  let T : ((i : Fin k) → c1Supported (O i)) → SepTuple := fun f =>
    ⟨List.ofFn fun i => (f i : RealValued), isDisjointlySupported_ofFn hd f⟩
  have linear [DecidableEq (Fin k)] (m : (i : Fin k) → c1Supported (O i)) (i : Fin k) (x y : c1Supported (O i))
    (a b : ℝ) : σ (T (update m i (a • x + b • y))) = a * σ (T (update m i x)) + b * σ (T (update m i y)) := by
    refine hσ k i a b _ _ _ (isDisjointlySupported_ofFn hd (update m i x)) (isDisjointlySupported_ofFn hd
      (update m i y)) (isDisjointlySupported_ofFn hd (update m i (a • x + b • y))) ?_ ?_ ?_
    · intro j hj; rw [update_of_ne hj, update_of_ne hj]
    · rw [update_self, update_self, update_self]; rfl
    · intro j hj; rw [update_of_ne hj, update_of_ne hj]
  exact { toFun := fun f => σ (T f)
          map_update_add' := fun m i x y => by simpa using linear m i x y 1 1
          map_update_smul' := fun m i c x => by simpa using linear m i x x c 0 }

noncomputable def onSupports {F : TupleFunctional} (hm : F.IsEntrywiseLinear)
    {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j))) :
    MultilinearMap (RingHom.id ℝ) (fun i => C1Banach.Supported (O i)) ℝ := multilinearOfEntrywise hm O hd

theorem isAdmissiblyContinuous_of_continuous (F : TupleFunctional) (hm : F.IsEntrywiseLinear) (hC : ∀ {n : ℕ}
    (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)),
    Continuous (onSupports hm O hd)) : F.IsAdmissiblyContinuous := by
  classical
  rintro r₀ s X ⟨-, hlen, A, hAc, hAd, hsup, hconv⟩
  let O (i : Fin X.size) : Compacts AmbientSpace := ⟨A i, hAc i⟩; let Φ := onSupports hm O hAd
  let w (i : Fin X.size) : C1Banach.Supported (O i) :=
    ⟨X.componentAt i, (componentAt_isC1c X i.2).1, Set.subset_union_right.trans (hsup r₀ le_rfl i)⟩
  have hi (r) (hr : r₀ ≤ r) (i : Fin X.size) : i.val < (s r).1.length := lt_of_lt_of_eq i.isLt (hlen r hr).symm
  let v (r : ℕ) (i : Fin X.size) : C1Banach.Supported (O i) :=
    if hr : r₀ ≤ r then
      ⟨(s r).componentAt i, (componentAt_isC1c (s r) (hi r hr i)).1,
        Set.subset_union_left.trans (hsup r hr i)⟩
    else w i
  have hv' (r) (hr : r₀ ≤ r) (i : Fin X.size) :
      ((show c1Supported (O i) from v r i) : RealValued) = (s r).componentAt i := by
    have h : v r i = (⟨(s r).componentAt i, (componentAt_isC1c (s r) (hi r hr i)).1,
        Set.subset_union_left.trans (hsup r hr i)⟩ : c1Supported (O i)) := dite_eq_left hr
    exact congrArg (fun x : c1Supported (O i) => x.1) h
  have evaluate (z : ∀ i, c1Supported (O i)) (Y : SepTuple)
      (h : List.ofFn (fun i => (z i : RealValued)) = Y.1) : Φ z = F Y := by
    have he : (⟨_, isDisjointlySupported_ofFn (O := O) hAd z⟩ : SepTuple) = Y := Subtype.ext h
    exact congrArg F he
  have hw := evaluate w X (ofFn_componentAt X rfl); have hΦ : Continuous Φ := hC O hAd
  have hv : Tendsto v atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_iff_norm_sub_tendsto_zero.mpr ((hconv i).congr' ?_)
    filter_upwards [eventually_ge_atTop r₀] with r hr
    rw [← hv' r hr i]; rfl
  have ht := (hΦ.tendsto _).comp hv; rw [hw] at ht
  refine ht.congr' ?_; filter_upwards [eventually_ge_atTop r₀] with r hr
  refine evaluate (v r) (s r) ?_
  simp only [hv' r hr]; exact ofFn_componentAt (s r) (hlen r hr)
end YangMills.Construction.ReflectionPositivity.LimitContinuity
