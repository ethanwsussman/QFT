import YangMills.Continuum.Schwinger.ReconstructionOfCentredFunctionals
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.InvarianceComparison
open ReflectionPositivity.AxisMirror
theorem subList_univ {α : Type*} (L : List α) : Ambient.subList L Finset.univ = L := by
  have hcard : (Finset.univ : Finset (Fin L.length)).card = L.length := by simp
  have hemb : ((Finset.univ : Finset (Fin L.length)).orderEmbOfFin rfl : _ → Fin L.length) = Fin.cast hcard :=
    (Finset.orderEmbOfFin_unique rfl (f := Fin.cast hcard) (fun _ => Finset.mem_univ _) (fun _ _ h => h)).symm
  rw [Ambient.subList, hemb]; refine List.ext_get (by simp) fun i h₁ h₂ => ?_
  simp; rfl
def blockTerm (S : ConnFamily) {n : ℕ} (f : Fin n → R4 → ℝ) (J : Finset (Fin n)) : ℝ :=
  Ambient.ConnectedFamily.evalAt S J.card (List.ofFn fun k : Fin J.card => f (J.orderEmbOfFin rfl k))
def nonSingletonSum (S : ConnFamily) (n : ℕ) (f : Fin n → R4 → ℝ) : ℝ :=
  ∑ π ∈ SetPartition.nonSingletonPartitions n, ∏ J ∈ π.parts, blockTerm S f J
def FixesConnAt (S : ConnFamily) (r : EuclidMotion) (k : ℕ) : Prop :=
  ∀ Y ∈ sepN k, Ambient.ConnectedFamily.evalAt S k (r.actList Y) = Ambient.ConnectedFamily.evalAt S k Y
theorem centeredAt_eq_nonSingletonSum (S : ConnFamily) {X : FnList} (hX : X ∈ sepAll) :
    centeredAt S X = nonSingletonSum S X.length X.get := by
  exact show centeredAt S X = centeredFn S ⟨X, hX⟩ from by
    exact dif_pos hX
theorem nonSingletonSum_congr (S : ConnFamily) {n m : ℕ} (h : n = m) (f : Fin n → R4 → ℝ)
    (g : Fin m → R4 → ℝ) (hfg : ∀ i, f i = g (Fin.cast h i)) : nonSingletonSum S n f = nonSingletonSum S m g := by
  subst h; rw [(funext hfg : f = g)]
theorem centeredAt_actList (S : ConnFamily) (r : EuclidMotion) {X : FnList} (hY : r.actList X ∈ sepAll) :
    centeredAt S (r.actList X) = nonSingletonSum S X.length fun i => r.actFn (X.get i) := by
  rw [centeredAt_eq_nonSingletonSum S hY]
  exact nonSingletonSum_congr S (by simp [EuclidMotion.actList]) _ _ fun i => by
    simp [EuclidMotion.actList]; erw [List.get_eq_getElem, List.getElem_map]; rfl
theorem blockTerm_actFn (S : ConnFamily) (r : EuclidMotion) {X : FnList} (J : Finset (Fin X.length)) :
    blockTerm S (fun i => r.actFn (X.get i)) J = S.evalAt J.card (r.actList (Ambient.subList X J)) := by
  rw [EuclidMotion.actList, Ambient.subList, List.map_ofFn]; rfl
theorem card_lt_of_ne_indiscrete {n : ℕ} (hne : (Finset.univ : Finset (Fin n)) ≠ ⊥)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π ≠ Finpartition.indiscrete hne)
    {J : Finset (Fin n)} (hJ : J ∈ π.parts) : J.card < n := by
  suffices hne' : J ≠ Finset.univ by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne')
  rintro rfl
  exact hπ (le_antisymm (fun _ h => ⟨_, Finset.mem_singleton_self _, π.le h⟩)
    (fun _ _ => ⟨_, hJ, Finset.subset_univ _⟩))
theorem centeredAt_actList_sub (S : ConnFamily) (r : EuclidMotion) {X : FnList} (hX : X ∈ sepAll)
    (hY : r.actList X ∈ sepAll) (hlen : 2 ≤ X.length) (hlow : ∀ k, k < X.length → FixesConnAt S r k) :
    centeredAt S (r.actList X) - centeredAt S X = Ambient.ConnectedFamily.evalAt S X.length (r.actList X) -
        Ambient.ConnectedFamily.evalAt S X.length X := by
  have hne : (Finset.univ : Finset (Fin X.length)) ≠ ⊥ := (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩).ne_empty
  have hP : Finpartition.indiscrete hne ∈ SetPartition.nonSingletonPartitions X.length := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun J hJ => ?_⟩
    rw [(Finset.mem_singleton.1 hJ : J = Finset.univ)]; simpa using hlen
  rw [centeredAt_actList S r hY, centeredAt_eq_nonSingletonSum S hX,
    nonSingletonSum, nonSingletonSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem _ hP]
  · simp only [Finpartition.indiscrete_parts, Finset.prod_singleton]; rw [blockTerm_actFn (X := X)]
    let J := (Finset.univ : Finset (Fin X.length))
    change S.evalAt J.card (r.actList (Ambient.subList X J)) - S.evalAt J.card (Ambient.subList X J) = _
    unfold J; erw [subList_univ X, Finset.card_univ, Fintype.card_fin]
  · refine @fun π _ hπ => sub_eq_zero.mpr (Finset.prod_congr rfl fun J hJ => ?_); rw [blockTerm_actFn (X := X)]
    exact hlow _ (card_lt_of_ne_indiscrete hne hπ hJ) _
      (Ambient.subList_mem_separatedN (isSeparatedList_of_mem_sepAll hX) J)
theorem fixesConn_of_centered_ge_two (S : ConnFamily) (r : EuclidMotion) (hr : ∀ n, ∀ X ∈ sepN n, r.actList X ∈ sepN n)
    (h : ∀ n, 2 ≤ n → ∀ X ∈ sepN n, centeredAt S (r.actList X) = centeredAt S X) (k : ℕ) : FixesConnAt S r k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : 2 ≤ k
    · intro Y hY; obtain rfl : Y.length = k := hY.1
      have hd := centeredAt_actList_sub S r (Ambient.separatedN_subset_separatedAll _ hY)
        (Ambient.separatedN_subset_separatedAll _ (hr _ Y hY)) hk ih
      rw [h _ hk Y hY, sub_self] at hd; exact sub_eq_zero.1 hd.symm
    · intro Y _; simp only [Ambient.ConnectedFamily.evalAt, dif_neg hk]

end YangMills.Construction.EuclideanFunctionals.InvarianceComparison
