import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.InfiniteLattice.WilsonOperator
variable {a : ℝ}
def gaugeFieldHomeomorph (ha : 0 < a) :
    GaugeField a ≃ₜ LinkVariables (positiveLinkSet a) where
  toFun U := restrictField U (positiveLinkSet a)
  invFun v := gluedField ha subset_rfl v (trivialField a)
  left_inv U := (eq_gluedField ha subset_rfl _ _ U (fun _ => rfl)
    fun _ he => absurd he.1 he.2).symm
  right_inv v := funext fun e => gluedField_apply_of_mem ha subset_rfl v _ e
  continuous_toFun := continuous_pi fun e : positiveLinkSet a => GaugeField.continuous_link e.1
  continuous_invFun := continuous_fillLinks ha subset_rfl
@[reducible] def linkSigmaAlgebra (S : Set (Link a)) : MeasurableSpace (GaugeField a) := linkSigma S
theorem borel_eq_linkSigmaAlgebra (ha : 0 < a) :
    (inferInstance : MeasurableSpace (GaugeField a)) = linkSigmaAlgebra (positiveLinkSet a) := by
  have h := (gaugeFieldHomeomorph ha).toMeasurableEquiv.measurableEmbedding.comap_eq
  exact h.symm.trans (linkSigma_eq_comap_pi (positiveLinkSet a)).symm
theorem linkSigma_eq_positive_of_opposite (S : Set (Link a)) (hS : ∀ b ∈ S, b.opposite ∈ S) :
    linkSigma S = linkSigma (positiveLinkSet a ∩ S) := by
  refine le_antisymm ?_ (biSup_mono fun b hb => hb.2)
  · refine iSup₂_le fun b hb => ?_; rcases mem_positiveLinks_or_opposite_mem b with h | h
    · exact le_iSup₂_of_le (f := fun (b : Link a) (_ : b ∈ positiveLinkSet a ∩ S) =>
        MeasurableSpace.comap (fun U : GaugeField a => U b) inferInstance) b ⟨h, hb⟩ le_rfl
    · have hb' : b.opposite ∈ positiveLinkSet a ∩ S := ⟨h, hS b hb⟩
      refine le_trans ?_ (le_iSup₂ (f := fun (b : Link a) (_ : b ∈ positiveLinkSet a ∩ S) =>
        MeasurableSpace.comap (fun U : GaugeField a => U b) inferInstance) b.opposite hb')
      have e : (fun U : GaugeField a => U b) =
          (fun g : Matrices.ComplexMatrix2.specialUnitary => g⁻¹) ∘ fun U : GaugeField a => U b.opposite :=
        funext fun U => U.2 b.opposite
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.comap_le continuous_inv.measurable)
theorem mem_positiveLinks_of_mem_edgeList (p : ElementaryPlaquette a) {e : Link a}
    (he : e ∈ p.edges) : e ∈ positiveLinkSet a := by
  simp only [ElementaryPlaquette.edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
theorem faceEnergy_congr {U U' : Link a → Matrices.ComplexMatrix2.specialUnitary}
    (p : ElementaryPlaquette a) (h : ∀ e ∈ p.edges, U e = U' e) : faceEnergy U p = faceEnergy U' p := by
  simp only [ElementaryPlaquette.edges, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h; simp only [faceEnergy, faceHolonomy, h₁, h₂, h₃, h₄]
theorem facesTouching_finite (Λ : Finset (Link a)) : (facesTouching Λ).Finite := by
  have hfin : (⋃ e ∈ (Λ : Set (Link a)), ⋃ κ : Fin 4, ⋃ ν : Fin 4, ⋃ h : κ < ν,
      ({⟨e.initial, κ, ν, h⟩, ⟨e.initial - axisStep a κ, κ, ν, h⟩,
        ⟨e.initial - axisStep a ν, κ, ν, h⟩} : Set (ElementaryPlaquette a))).Finite :=
    Λ.finite_toSet.biUnion fun e _ => finite_iUnion fun κ => finite_iUnion fun ν => finite_iUnion fun h => by simp
  refine hfin.subset ?_
  rintro ⟨z, κ, ν, h⟩ ⟨e, he, hΛ⟩; simp only [mem_iUnion]; refine ⟨e, hΛ, κ, ν, h, ?_⟩
  simp only [ElementaryPlaquette.edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [Link.forwardFrom]
def thickenedLinks (Λ : Finset (Link a)) : Set (Link a) :=
  (Λ : Set (Link a)) ∪ ⋃ p ∈ facesTouching Λ, {e | e ∈ p.edges}
theorem thickenedLinks_finite (Λ : Finset (Link a)) : (thickenedLinks Λ).Finite :=
  Λ.finite_toSet.union ((facesTouching_finite Λ).biUnion fun p _ => p.edges.finite_toSet)
theorem thickenedLinks_subset {Λ : Finset (Link a)} (hΛ : (Λ : Set (Link a)) ⊆ positiveLinkSet a) :
    thickenedLinks Λ ⊆ positiveLinkSet a :=
  union_subset hΛ (iUnion₂_subset fun p _ => fun e he => mem_positiveLinks_of_mem_edgeList p he)
end YangMills.Construction.InfiniteLattice.WilsonOperator
