import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacingProof
import YangMills.Expansion.Towers.ComplexAveragesFormedLevelByLevelProof
open Set
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace YangMills.Construction.InfiniteLattice.FieldSymmetries
variable {a : ℝ}
theorem pointMap_injective (g : LatticeSymmetry a) : Function.Injective g.pointMap :=
  fun _ _ h => Subtype.ext (g.toFun_bijective.1 (congrArg Subtype.val h))
noncomputable def quadSet (z u u' : LatticePoint a) : Set (LatticePoint a) := {z, z + u, z + u + u', z + u'}
theorem quadSet_comm (z u u' : LatticePoint a) : quadSet z u u' = quadSet z u' u := by
  unfold quadSet; rw [add_right_comm z u u']; ext x
  simp only [mem_insert_iff, mem_singleton_iff]; tauto
theorem quadSet_neg (z u u' : LatticePoint a) : quadSet z (-u) u' = quadSet (z - u) u u' := by
  have e₁ : z - u + u = z := sub_add_cancel _ _
  have e₂ : z + -u = z - u := (sub_eq_add_neg _ _).symm; ext y
  simp only [quadSet, mem_insert_iff, mem_singleton_iff, e₁, e₂]; tauto
theorem exists_plaquette_of_axisSteps (z : LatticePoint a) {ρ ρ' : Fin 4} (h : ρ ≠ ρ') :
    ∃ p : ElementaryPlaquette a, p.cornerSet = quadSet z (axisStep a ρ) (axisStep a ρ') :=
  (lt_or_gt_of_ne h).elim (fun h => ⟨⟨z, ρ, ρ', h⟩, rfl⟩) (fun h => ⟨⟨z, ρ', ρ, h⟩, quadSet_comm _ _ _⟩)
theorem exists_plaquette_of_signedAxes (z : LatticePoint a) {u v : LatticePoint a}
    {ρ ρ' : Fin 4} (h : ρ ≠ ρ') (hu : u = axisStep a ρ ∨ u = -axisStep a ρ)
    (hv : v = axisStep a ρ' ∨ v = -axisStep a ρ') : ∃ p : ElementaryPlaquette a, p.cornerSet = quadSet z u v := by
  have pos (w : LatticePoint a) : ∃ p : ElementaryPlaquette a, p.cornerSet = quadSet w (axisStep a ρ) v := by
    rcases hv with rfl | rfl
    · exact exists_plaquette_of_axisSteps _ h
    · rw [quadSet_comm, quadSet_neg]; exact exists_plaquette_of_axisSteps _ h.symm
  rcases hu with rfl | rfl
  · exact pos z
  · rw [quadSet_neg]; exact pos _
theorem exists_axisStep_image (ha : a ≠ 0) (g : LatticeSymmetry a) : ∃ (σ : Fin 4 → Fin 4)
    (D : Fin 4 → LatticePoint a), Function.Injective σ ∧ (∀ ρ, D ρ = axisStep a (σ ρ) ∨ D ρ = -axisStep a (σ ρ)) ∧
    ∀ z ρ, g.pointMap (z + axisStep a ρ) = g.pointMap z + D ρ := by
  obtain ⟨w, hw, v, hv⟩ := g.toFun_mem_latticeMotions ha
  obtain ⟨σ, hi, hs⟩ := signed_axes w hw
  have hfun (x) : g.toFun x = w x + (v : AmbientSpace) := congrFun hv x
  have hD (ρ) : ∃ D : LatticePoint a, (D = axisStep a (σ ρ) ∨ D = -axisStep a (σ ρ)) ∧
      (D : AmbientSpace) = w (Pi.single ρ a) := by
    have hscale (i : Fin 4) : (Pi.single i a : AmbientSpace) = a • (Pi.single i 1 : AmbientSpace) := by
      simp [← Pi.single_smul]
    rw [hscale, map_smul]; rcases hs ρ with e | e
    · exact ⟨_, Or.inl rfl, by rw [show w (Pi.single ρ 1) = _ from e]; exact hscale _⟩
    · exact ⟨_, Or.inr rfl, by rw [show w (Pi.single ρ 1) = _ from e, smul_neg]; exact congrArg Neg.neg (hscale _)⟩
  choose D hD₁ hD₂ using hD
  refine ⟨σ, D, hi, hD₁, fun z ρ => Subtype.ext ?_⟩
  change g.toFun ((z : AmbientSpace) + Pi.single ρ a) = g.toFun z + (D ρ : AmbientSpace)
  rw [hfun, hfun, map_add, hD₂]; abel
theorem cornerSet_plaquetteMap (ha : 0 < a) (g : LatticeSymmetry a) (p : ElementaryPlaquette a) :
    (g.plaquetteMap p).cornerSet = g.pointMap '' p.cornerSet := by
  have h : ∃ p' : ElementaryPlaquette a, p'.cornerSet = g.pointMap '' p.cornerSet := by
    obtain ⟨σ, D, hσ, hD, h⟩ := exists_axisStep_image ha.ne' g
    change ∃ q : ElementaryPlaquette a, q.cornerSet = g.pointMap '' {p.corner, p.corner + axisStep a p.lowAxis,
      p.corner + axisStep a p.lowAxis + axisStep a p.highAxis, p.corner + axisStep a p.highAxis}
    simp only [image_insert_eq, image_singleton, h]
    exact exists_plaquette_of_signedAxes _ (hσ.ne p.lowAxis_lt_highAxis.ne) (hD _) (hD _)
  unfold LatticeSymmetry.plaquetteMap; simpa only [dif_pos h] using h.choose_spec
theorem plaquetteMap_bijective (ha : 0 < a) (g : LatticeSymmetry a) :
    Function.Bijective g.plaquetteMap := ⟨fun ⦃p⦄ ⦃q⦄ h => by
    refine ElementaryPlaquette.cornerSet_injective ha ?_
    have hc := congrArg ElementaryPlaquette.cornerSet h
    rw [cornerSet_plaquetteMap ha, cornerSet_plaquetteMap ha] at hc
    exact (pointMap_injective g).image_injective hc,
    fun q => by
      obtain ⟨r, -, hr⟩ := SymmetryAction.exists_isInverse g
      refine ⟨r.plaquetteMap q, ElementaryPlaquette.cornerSet_injective ha ?_⟩
      rw [cornerSet_plaquetteMap ha, cornerSet_plaquetteMap ha, image_image]
      have he : (fun x => g.pointMap (r.pointMap x)) = id := funext fun x => Subtype.ext (hr x)
      rw [he, image_id]⟩
theorem symmetryProperties : FieldSpace.SymmetryProperties := fun a ha => by
  exact ⟨SymmetryAction.actOn_mem_regionObservables, pointMap_injective,
    ElementaryPlaquette.cornerSet_injective ha, fun g => ⟨cornerSet_plaquetteMap ha g, plaquetteMap_bijective ha g⟩⟩
end YangMills.Construction.InfiniteLattice.FieldSymmetries
