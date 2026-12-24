import YangMills.Lattice.LogMomentGeneratingFunction  import YangMills.Gibbs.Fields.IsometriesAndPlaquetteMeans  import YangMills.Gibbs.Fields.TransferOperatorWithAnInsertion  import YangMills.Response.Bounds.SeparatedMomentBounds  import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacing  import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
section  open MeasureTheory YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice.OneSpacing  variable {a : ℝ}
theorem axisStep_ne_zero (ha : 0 < a) (μ : Fin 4) : axisStep a μ ≠ 0 := fun h => by have h' := congrFun (congrArg Subtype.val h) μ; simp [axisStep] at h'; exact ha.ne' h'
end YangMills.Construction.InfiniteLattice.OneSpacing  end  namespace YangMills.Construction.InfiniteLattice.PlaquetteProperties  open Set  variable {a : ℝ}
noncomputable def cyclicCorner (p : ElementaryPlaquette a) : Fin 4 → LatticePoint a := ![p.corner, p.corner + axisStep a p.lowAxis, p.corner + axisStep a p.lowAxis + axisStep a p.highAxis, p.corner + axisStep a p.highAxis]
noncomputable def cyclicEdge (p : ElementaryPlaquette a) : Fin 4 → Link a := ![Link.forwardFrom p.corner p.lowAxis, Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis, (Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis).opposite, (Link.forwardFrom p.corner p.highAxis).opposite]
theorem cyclicEdge_ends (p : ElementaryPlaquette a) (i : Fin 4) : (cyclicEdge p i).initial = cyclicCorner p i ∧ (cyclicEdge p i).terminal = cyclicCorner p (i + 1) := by fin_cases i; · { exact ⟨rfl, rfl⟩ }; · { exact ⟨rfl, rfl⟩ }; · { exact ⟨add_right_comm _ _ _, rfl⟩ }; · { exact ⟨rfl, rfl⟩ }
theorem mem_cornerSet_iff (p : ElementaryPlaquette a) (x : LatticePoint a) : x ∈ p.cornerSet ↔ ∃ i, x = cyclicCorner p i := by simp [ElementaryPlaquette.cornerSet, cyclicCorner, Fin.exists_fin_succ]
theorem coord_eq_zero_or_of_axis {d : LatticePoint a} {ν : Fin 4} (h : d = axisStep a ν ∨ d = -axisStep a ν) {μ κ : Fin 4} (hμκ : μ ≠ κ) : (d : AmbientSpace) μ = 0 ∨ (d : AmbientSpace) κ = 0 := by
  have disj : μ ≠ ν ∨ κ ≠ ν := by grind
  rcases h with rfl | rfl <;> rcases disj with h | h <;> simp [_root_.YangMills.Construction.InfiniteLattice.axisStep_apply, h]
theorem cyclicCorner_injective (ha : 0 < a) (p : ElementaryPlaquette a) : Function.Injective (cyclicCorner p) := by
  have hne : p.lowAxis ≠ p.highAxis := p.lowAxis_lt_highAxis.ne; have ha0 : a ≠ 0 := ha.ne'; intro i j h; have h₁ := congrArg (fun x : LatticePoint a => (x : AmbientSpace) p.lowAxis) h; have h₂ := congrArg (fun x : LatticePoint a => (x : AmbientSpace) p.highAxis) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp [cyclicCorner, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hne, hne.symm, ha0] at h₁ h₂)
theorem consecutive_of_link_ends (ha : 0 < a) (p : ElementaryPlaquette a) (b : Link a) (i j : Fin 4) (ht : b.initial = cyclicCorner p i) (hh : b.terminal = cyclicCorner p j) : j = i + 1 ∨ i = j + 1 := by
  obtain ⟨hne, ha0, ⟨ν, hν⟩⟩ := (p.lowAxis_lt_highAxis.ne : p.lowAxis ≠ p.highAxis), (ha.ne' : a ≠ 0), b.isAdjacent; have hd := coord_eq_zero_or_of_axis hν hne; have hne0 : b.terminal - b.initial ≠ 0 := by rcases hν with h | h <;> simp [h, OneSpacing.axisStep_ne_zero ha ν]
  rw [ht, hh] at hd hne0
  fin_cases i <;> fin_cases j <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact False.elim (hne0 (sub_self _))
    | simp [cyclicCorner, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hne, hne.symm, ha0] at hd
theorem eq_cyclicEdge {p : ElementaryPlaquette a} {b : Link a} {i : Fin 4} (ht : b.initial = cyclicCorner p i) (hh : b.terminal = cyclicCorner p (i + 1)) : b = cyclicEdge p i := Link.ext (ht.trans (cyclicEdge_ends p i).1.symm) (hh.trans (cyclicEdge_ends p i).2.symm)
theorem cyclic_order_of_consecutive : ∀ i₀ i₁ i₂ i₃ : Fin 4, (∀ j : Fin 4, j = i₀ ∨ j = i₁ ∨ j = i₂ ∨ j = i₃) → (i₁ = i₀ + 1 ∨ i₀ = i₁ + 1) → (i₂ = i₁ + 1 ∨ i₁ = i₂ + 1) → (i₃ = i₂ + 1 ∨ i₂ = i₃ + 1) → (i₁ = i₀ + 1 ∧ i₂ = i₀ + 2 ∧ i₃ = i₀ + 3) ∨ (i₁ = i₀ + 3 ∧ i₂ = i₀ + 2 ∧ i₃ = i₀ + 1) := by decide
theorem fin_four_add_one_add_one : ∀ i : Fin 4, i + 1 + 1 = i + 2 := by decide
theorem fin_four_add_two_add_one : ∀ i : Fin 4, i + 2 + 1 = i + 3 := by decide
theorem fin_four_add_three_add_one : ∀ i : Fin 4, i + 3 + 1 = i := by decide
end YangMills.Construction.InfiniteLattice.PlaquetteProperties  namespace YangMills.Construction.GibbsAtFixedSpacing  open Set YangMills.Construction.InfiniteLattice  namespace SymmetryTransport  variable {a : ℝ}
theorem finsum_mem_cornerSet (ha : 0 < a) (p : ElementaryPlaquette a) {M : Type*} [AddCommMonoid M] (f : LatticePoint a → M) : ∑ᶠ x ∈ p.cornerSet, f x = f p.corner + (f (p.corner + axisStep a p.lowAxis) + (f (p.corner + axisStep a p.lowAxis + axisStep a p.highAxis) + f (p.corner + axisStep a p.highAxis))) := by have h : p.cornerSet = range (PlaquetteProperties.cyclicCorner p) := (by ext x; simpa only [mem_range, eq_comm] using PlaquetteProperties.mem_cornerSet_iff p x); rw [h, finsum_mem_range (PlaquetteProperties.cyclicCorner_injective ha p), finsum_eq_sum_of_fintype, Fin.sum_univ_four]; rw [add_assoc, add_assoc]; rfl
theorem sum_corners_eq_four_smul_center (p : ElementaryPlaquette a) : (p.corner : AmbientSpace) + (((p.corner + axisStep a p.lowAxis : LatticePoint a) : AmbientSpace) + (((p.corner + axisStep a p.lowAxis + axisStep a p.highAxis : LatticePoint a) : AmbientSpace) + ((p.corner + axisStep a p.highAxis : LatticePoint a) : AmbientSpace))) = (4 : ℝ) • p.center := funext fun μ => by simp [ElementaryPlaquette.center, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, Pi.single_apply]; split_ifs <;> ring
theorem center_plaquetteMap (ha : 0 < a) (r : LatticeSymmetry a) (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace) (v : LatticePoint a) (hr : r.toFun = latticeMotion w v) (hs : Function.Injective r.pointMap) {p : ElementaryPlaquette a} (hcorn : (r.plaquetteMap p).cornerSet = r.pointMap '' p.cornerSet) : (r.plaquetteMap p).center = r.toFun p.center := by have hmap (x : LatticePoint a) : ((r.pointMap x : LatticePoint a) : AmbientSpace) = w x + v := congrFun hr x; have h1 := finsum_mem_cornerSet ha (r.plaquetteMap p) (fun x : LatticePoint a => (x : AmbientSpace)); rw [hcorn, finsum_mem_image hs.injOn, finsum_mem_cornerSet ha p] at h1; simp only [hmap] at h1; have h2 := sum_corners_eq_four_smul_center (r.plaquetteMap p); have h3 := congrArg w (sum_corners_eq_four_smul_center p); rw [map_add, map_add, map_add, map_smul] at h3; rw [hr]; change (r.plaquetteMap p).center = w p.center + v; exact smul_right_injective AmbientSpace (four_ne_zero : (4 : ℝ) ≠ 0) (show (4 : ℝ) • (r.plaquetteMap p).center = (4 : ℝ) • (w p.center + v) by rw [← h2, ← h1, smul_add, ← h3]; module)
