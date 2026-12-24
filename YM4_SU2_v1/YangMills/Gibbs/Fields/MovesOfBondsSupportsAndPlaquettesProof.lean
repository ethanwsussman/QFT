import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacingProof
import YangMills.Gibbs.Fields.PlaquetteSymmetries
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
noncomputable section
namespace YangMills.Construction.InfiniteLattice.PlaquetteProperties
open Set
variable {a : ℝ}
def cyclicCorner (p : ElementaryPlaquette a) : Fin 4 → LatticePoint a := ![p.corner, p.corner +
    axisStep a p.lowAxis, p.corner + axisStep a p.lowAxis + axisStep a p.highAxis, p.corner + axisStep a p.highAxis]
def cyclicEdge (p : ElementaryPlaquette a) : Fin 4 → Link a :=
  ![Link.forwardFrom p.corner p.lowAxis, Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis,
    (Link.forwardFrom (p.corner + axisStep a p.highAxis) p.lowAxis).opposite,
    (Link.forwardFrom p.corner p.highAxis).opposite]
def halfReTrace (g : Matrices.ComplexMatrix2.specialUnitary) : ℝ :=
  (1 / 2) * (Matrices.ComplexMatrix2.fullTrace (g : Matrices.ComplexMatrix2)).re
theorem cyclicEdge_ends (p : ElementaryPlaquette a) (i : Fin 4) :
    (cyclicEdge p i).initial = cyclicCorner p i ∧ (cyclicEdge p i).terminal = cyclicCorner p (i + 1) := by
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨add_right_comm _ _ _, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem mem_cornerSet_iff (p : ElementaryPlaquette a) (x : LatticePoint a) :
    x ∈ p.cornerSet ↔ ∃ i, x = cyclicCorner p i := by
  simp [ElementaryPlaquette.cornerSet, cyclicCorner, Fin.exists_fin_succ]
theorem coord_eq_zero_or_of_axis {d : LatticePoint a} {ν : Fin 4} (h : d = axisStep a ν ∨ d = -axisStep a ν)
    {μ κ : Fin 4} (hμκ : μ ≠ κ) : (d : AmbientSpace) μ = 0 ∨ (d : AmbientSpace) κ = 0 := by
  by_cases hμ : μ = ν
  · right
    have hκ : κ ≠ ν := fun e => hμκ (hμ.trans e.symm)
    rcases h with rfl | rfl <;> simp [_root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hκ]
  · left
    rcases h with rfl | rfl <;> simp [_root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hμ]
theorem cyclicCorner_injective (ha : 0 < a) (p : ElementaryPlaquette a) : Function.Injective (cyclicCorner p) := by
  have hne : p.lowAxis ≠ p.highAxis := p.lowAxis_lt_highAxis.ne; have ha0 : a ≠ 0 := ha.ne'
  intro i j h; have h₁ := congrArg (fun x : LatticePoint a => (x : AmbientSpace) p.lowAxis) h
  have h₂ := congrArg (fun x : LatticePoint a => (x : AmbientSpace) p.highAxis) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp [cyclicCorner, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hne, hne.symm, ha0] at h₁ h₂)
theorem consecutive_of_link_ends (ha : 0 < a) (p : ElementaryPlaquette a) (b : Link a) (i j : Fin 4)
    (ht : b.initial = cyclicCorner p i) (hh : b.terminal = cyclicCorner p j) : j = i + 1 ∨ i = j + 1 := by
  have hne : p.lowAxis ≠ p.highAxis := p.lowAxis_lt_highAxis.ne
  have ha0 : a ≠ 0 := ha.ne'
  obtain ⟨ν, hν⟩ := b.isAdjacent
  have hd := coord_eq_zero_or_of_axis hν hne
  have hne0 : b.terminal - b.initial ≠ 0 := by
    rcases hν with h | h <;> simp [h, OneSpacing.axisStep_ne_zero ha ν]
  rw [ht, hh] at hd hne0
  fin_cases i <;> fin_cases j <;> first
    | (left; rfl)
    | (right; rfl)
    | (exfalso; exact hne0 (sub_self _))
    | (exfalso
       simp [cyclicCorner, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, hne, hne.symm, ha0] at hd)
theorem eq_cyclicEdge {p : ElementaryPlaquette a} {b : Link a} {i : Fin 4}
    (ht : b.initial = cyclicCorner p i) (hh : b.terminal = cyclicCorner p (i + 1)) : b = cyclicEdge p i :=
  Link.ext (ht.trans (cyclicEdge_ends p i).1.symm) (hh.trans (cyclicEdge_ends p i).2.symm)
theorem halfReTrace_mul_comm (g h : Matrices.ComplexMatrix2.specialUnitary) :
    halfReTrace (g * h) = halfReTrace (h * g) := by
  exact congrArg (fun t : ℂ => (1 / 2 : ℝ) * t.re)
    (Matrix.trace_mul_comm (g : Matrices.ComplexMatrix2) (h : Matrices.ComplexMatrix2))
theorem halfReTrace_inv (g : Matrices.ComplexMatrix2.specialUnitary) : halfReTrace g⁻¹ = halfReTrace g := by
  simpa only using! congrArg (fun t : ℂ => (1 / 2 : ℝ) * t.re) (Matrix.trace_conjTranspose (g : Matrices.ComplexMatrix2))
theorem halfReTrace_rotate (g : Fin 4 → Matrices.ComplexMatrix2.specialUnitary) (i : Fin 4) :
    halfReTrace (g i * g (i + 1) * g (i + 2) * g (i + 3)) = halfReTrace (g 0 * g 1 * g 2 * g 3) := by
  fin_cases i
  · rfl
  · change halfReTrace (g 1 * g 2 * g 3 * g 0) = _
    rw [halfReTrace_mul_comm]; simp only [mul_assoc]
  · change halfReTrace (g 2 * g 3 * g 0 * g 1) = _
    rw [halfReTrace_mul_comm, ← mul_assoc, halfReTrace_mul_comm]; simp only [mul_assoc]
  · change halfReTrace (g 3 * g 0 * g 1 * g 2) = _; rw [mul_assoc (g 3), mul_assoc (g 3), halfReTrace_mul_comm]
theorem prod_cyclicEdge_eq_faceHolonomy (U : GaugeField a) (p : ElementaryPlaquette a) :
    U (cyclicEdge p 0) * U (cyclicEdge p 1) * U (cyclicEdge p 2) * U (cyclicEdge p 3) = faceHolonomy U p := by
  simp [cyclicEdge, faceHolonomy, U.2]
theorem cyclic_order_of_consecutive : ∀ i₀ i₁ i₂ i₃ : Fin 4, (∀ j : Fin 4, j = i₀ ∨ j = i₁ ∨ j = i₂ ∨ j = i₃) →
    (i₁ = i₀ + 1 ∨ i₀ = i₁ + 1) → (i₂ = i₁ + 1 ∨ i₁ = i₂ + 1) → (i₃ = i₂ + 1 ∨ i₂ = i₃ + 1) →
    (i₁ = i₀ + 1 ∧ i₂ = i₀ + 2 ∧ i₃ = i₀ + 3) ∨ (i₁ = i₀ + 3 ∧ i₂ = i₀ + 2 ∧ i₃ = i₀ + 1) := by decide
theorem fin_four_add_one_add_one : ∀ i : Fin 4, i + 1 + 1 = i + 2 := by decide
theorem fin_four_add_two_add_one : ∀ i : Fin 4, i + 2 + 1 = i + 3 := by decide
theorem fin_four_add_three_add_one : ∀ i : Fin 4, i + 3 + 1 = i := by decide
theorem halfReTrace_closed_loop (ha : 0 < a) (p : ElementaryPlaquette a) (U : GaugeField a) (b₀ b₁ b₂ b₃ : Link a)
    (hc : ({b₀.initial, b₁.initial, b₂.initial, b₃.initial} : Set (LatticePoint a)) = p.cornerSet)
    (h₀ : b₀.terminal = b₁.initial) (h₁ : b₁.terminal = b₂.initial) (h₂ : b₂.terminal = b₃.initial)
    (h₃ : b₃.terminal = b₀.initial) : halfReTrace (U b₀ * U b₁ * U b₂ * U b₃) = halfReTrace (faceHolonomy U p) := by
  obtain ⟨i₀, t₀⟩ := (mem_cornerSet_iff p b₀.initial).1 (hc ▸ by simp)
  obtain ⟨i₁, t₁⟩ := (mem_cornerSet_iff p b₁.initial).1 (hc ▸ by simp)
  obtain ⟨i₂, t₂⟩ := (mem_cornerSet_iff p b₂.initial).1 (hc ▸ by simp)
  obtain ⟨i₃, t₃⟩ := (mem_cornerSet_iff p b₃.initial).1 (hc ▸ by simp)
  have hcover (j : Fin 4) : j = i₀ ∨ j = i₁ ∨ j = i₂ ∨ j = i₃ := by
    have hj : cyclicCorner p j ∈ p.cornerSet := (mem_cornerSet_iff p _).2 ⟨j, rfl⟩; rw [← hc] at hj
    simpa only [mem_insert_iff, mem_singleton_iff, t₀, t₁, t₂, t₃, (cyclicCorner_injective ha p).eq_iff] using hj
  have a₀ := consecutive_of_link_ends ha p b₀ i₀ i₁ t₀ (h₀.trans t₁)
  have a₁ := consecutive_of_link_ends ha p b₁ i₁ i₂ t₁ (h₁.trans t₂)
  have a₂ := consecutive_of_link_ends ha p b₂ i₂ i₃ t₂ (h₂.trans t₃)
  rw [← prod_cyclicEdge_eq_faceHolonomy, ← halfReTrace_rotate (fun j => U (cyclicEdge p j)) i₀]
  rcases cyclic_order_of_consecutive i₀ i₁ i₂ i₃ hcover a₀ a₁ a₂ with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩
  · subst e₁ e₂ e₃
    rw [eq_cyclicEdge t₀ (h₀.trans t₁),
      eq_cyclicEdge t₁ (by simpa only [fin_four_add_one_add_one] using h₁.trans t₂),
      eq_cyclicEdge t₂ (by simpa only [fin_four_add_two_add_one] using h₂.trans t₃),
      eq_cyclicEdge t₃ (by simpa only [fin_four_add_three_add_one] using h₃.trans t₀)]
  · subst e₁ e₂ e₃
    -- Reverse the loop so that both orientations use the same edge description.
    rw [← halfReTrace_inv (U b₀ * U b₁ * U b₂ * U b₃)]; simp only [mul_inv_rev, ← U.2]
    rw [eq_cyclicEdge (b := b₃.opposite) (h₃.trans t₀) t₃,
      eq_cyclicEdge (b := b₂.opposite) (h₂.trans t₃) (by simpa only [Link.opposite, fin_four_add_one_add_one] using t₂),
      eq_cyclicEdge (b := b₁.opposite) (h₁.trans t₂) (by simpa only [Link.opposite, fin_four_add_two_add_one] using t₁),
      eq_cyclicEdge (b := b₀.opposite) (h₀.trans t₁) (by simpa only [Link.opposite, fin_four_add_three_add_one] using t₀)]
    simp only [mul_assoc]
theorem mem_linkSet_iff_ends (ha : 0 < a) (p : ElementaryPlaquette a) (b : Link a) :
    b ∈ p.linkSet ↔ b.IsPositivelyOriented ∧ b.initial ∈ p.cornerSet ∧ b.terminal ∈ p.cornerSet :=
  (mem_edgesOf_iff_mem_edges ha p b).symm.trans (and_congr mem_positiveLinks_iff Iff.rfl)
theorem exists_link_of_mem_cornerSet (p : ElementaryPlaquette a) (x : LatticePoint a)
    (hx : x ∈ p.cornerSet) : ∃ b ∈ p.linkSet, x = b.initial ∨ x = b.terminal := by
  obtain ⟨i, rfl⟩ := (mem_cornerSet_iff p x).1 hx
  fin_cases i
  · exact ⟨Link.forwardFrom p.corner p.lowAxis, List.mem_cons_self, Or.inl rfl⟩
  · exact ⟨Link.forwardFrom p.corner p.lowAxis, List.mem_cons_self, Or.inr rfl⟩
  · exact ⟨Link.forwardFrom (p.corner + axisStep a p.lowAxis) p.highAxis,
      by simp [ElementaryPlaquette.linkSet, ElementaryPlaquette.edges], Or.inr rfl⟩
  · exact ⟨Link.forwardFrom p.corner p.highAxis,
      by simp [ElementaryPlaquette.linkSet, ElementaryPlaquette.edges], Or.inr rfl⟩
theorem of_measurableIffDependsOnly (ha : 0 < a) (hM : MeasurableIffDependsOnly a) : PlaquetteProperties a := by
  refine ⟨fun p U => FieldsAtSpacing.LinkFunctions.faceEnergy_mem_Icc U p, halfReTrace_closed_loop ha,
    mem_linkSet_iff_ends ha, exists_link_of_mem_cornerSet, ?_, fun W => WilsonOperator.facesTouching_finite W.links⟩
  · intro p; have hobs := LatticeConventions.SymmetryGeneration.isBoundedObservable_faceEnergy p
    have hdep : DependsOnlyOn p.linkSet fun U : GaugeField a => (faceEnergy U p : ℂ) :=
      fun U V h => congrArg Complex.ofReal (WilsonOperator.faceEnergy_congr p h)
    refine ⟨⟨hobs, ?_, Complex.continuous_ofReal.comp (continuous_faceEnergy p)⟩, hdep⟩
    exact (hM.2.2.2 _ hobs).2
      ⟨p.linkSet, fun _ hb => ((mem_linkSet_iff_ends ha p _).mp hb).1, List.finite_toSet p.edges, hdep⟩
end YangMills.Construction.InfiniteLattice.PlaquetteProperties
end

namespace YangMills.Construction.GibbsAtFixedSpacing
open Set YangMills.Construction.InfiniteLattice
namespace SymmetryTransport
variable {a : ℝ}
theorem finsum_mem_cornerSet (ha : 0 < a) (p : ElementaryPlaquette a) {M : Type*} [AddCommMonoid M]
    (f : LatticePoint a → M) : ∑ᶠ x ∈ p.cornerSet, f x = f p.corner + (f (p.corner + axisStep a p.lowAxis) +
    (f (p.corner + axisStep a p.lowAxis + axisStep a p.highAxis) + f (p.corner + axisStep a p.highAxis))) := by
  have h : p.cornerSet = range (PlaquetteProperties.cyclicCorner p) := by
    ext x; simpa only [mem_range, eq_comm] using PlaquetteProperties.mem_cornerSet_iff p x
  rw [h, finsum_mem_range (PlaquetteProperties.cyclicCorner_injective ha p),
    finsum_eq_sum_of_fintype, Fin.sum_univ_four]
  rw [add_assoc, add_assoc]; rfl
theorem sum_corners_eq_four_smul_center (p : ElementaryPlaquette a) :
    (p.corner : AmbientSpace) + (((p.corner + axisStep a p.lowAxis : LatticePoint a) : AmbientSpace) +
      (((p.corner + axisStep a p.lowAxis + axisStep a p.highAxis : LatticePoint a) : AmbientSpace) +
        ((p.corner + axisStep a p.highAxis : LatticePoint a) : AmbientSpace))) =
      (4 : ℝ) • p.center := funext fun μ => by
  simp [ElementaryPlaquette.center, _root_.YangMills.Construction.InfiniteLattice.axisStep_apply, Pi.single_apply]
  split_ifs <;> ring
theorem center_plaquetteMap (ha : 0 < a) (r : LatticeSymmetry a) (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace)
    (v : LatticePoint a) (hr : r.toFun = latticeMotion w v) (hs : Function.Injective r.pointMap)
    {p : ElementaryPlaquette a} (hcorn : (r.plaquetteMap p).cornerSet = r.pointMap '' p.cornerSet) :
    (r.plaquetteMap p).center = r.toFun p.center := by
  have hmap (x : LatticePoint a) : ((r.pointMap x : LatticePoint a) : AmbientSpace) = w x + v := congrFun hr x
  have h1 := finsum_mem_cornerSet ha (r.plaquetteMap p) (fun x : LatticePoint a => (x : AmbientSpace))
  rw [hcorn, finsum_mem_image hs.injOn, finsum_mem_cornerSet ha p] at h1; simp only [hmap] at h1
  have h2 := sum_corners_eq_four_smul_center (r.plaquetteMap p)
  have h3 := congrArg w (sum_corners_eq_four_smul_center p); rw [map_add, map_add, map_add, map_smul] at h3
  rw [hr]; change (r.plaquetteMap p).center = w p.center + v
  have h4 : (4 : ℝ) • (r.plaquetteMap p).center = (4 : ℝ) • (w p.center + v) := by
    rw [← h2, ← h1, smul_add, ← h3]; module
  exact smul_right_injective AmbientSpace (four_ne_zero : (4 : ℝ) ≠ 0) h4
end SymmetryTransport
open SymmetryTransport in
theorem symmetriesTransportLinksSupportsAndPlaquettes_holds (hSpace : InfiniteLattice.FieldSpace.SymmetryProperties)
    (hPlaq : FaceEnergyIndependentOfBasepointAndOrientation) :
    SymmetriesTransportLinksSupportsAndPlaquettes := fun a ha => by
  obtain ⟨-, hSite, hCorners, hPl⟩ := hSpace a ha
  have hP := (hPlaq a ha).1
  intro r; have hcorn := (hPl r).1
  obtain ⟨w, -, v, hwv⟩ := r.toFun_mem_latticeMotions ha.ne'
  refine ⟨fun p => ⟨⟨r.plaquetteMap p, hcorn p, fun q hq => hCorners (hq.trans (hcorn p).symm)⟩,
    hcorn p⟩, (hPl r).2, fun r' p => ?_, fun p => ?_, fun p => ?_⟩
  · refine hCorners ?_; rw [(hPl (r.comp r')).1, (hPl r).1, (hPl r').1, image_image]; rfl
  · exact funext fun U => faceEnergy_pullbackField_of_cycleTrace hP r (hcorn p) U
  · exact center_plaquetteMap ha r w v hwv (hSite r) (hcorn p)
end YangMills.Construction.GibbsAtFixedSpacing
