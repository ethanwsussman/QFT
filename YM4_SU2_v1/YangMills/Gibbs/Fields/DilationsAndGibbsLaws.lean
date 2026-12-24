import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
noncomputable section
open MeasureTheory Set
open YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice.Dilation
def DilatedStateProperties : Prop := ∀ a r c : ℝ, 0 < a → ∀ (hr : 0 < r) (hsc : c = r * a),
    (∃ e : GaugeField a ≃ₜ GaugeField c, ⇑e = gaugeFieldScale hr hsc) ∧
    ∀ β : ℝ, 0 < β → ∀ μ : Measure (GaugeField a), IsPeriodicGibbs β μ → IsPeriodicGibbs β (scaledState hr hsc μ)
variable {a c lam : ℝ}

private def inverseLinkEquiv (hlam : 0 < lam) (hc : c = lam * a) : Link c ≃ Link a where
  toFun := linkScale lam⁻¹ (spacing_eq_inv_mul hlam hc)
  invFun := linkScale lam hc
  left_inv l := Link.ext ((pointScaleAddEquiv hlam hc).apply_symm_apply l.initial)
    ((pointScaleAddEquiv hlam hc).apply_symm_apply l.terminal)
  right_inv := linkScale_inv_linkScale hlam hc

private def scaleHomeomorph (hlam : 0 < lam) (hc : c = lam * a) : GaugeField a ≃ₜ GaugeField c where
  toFun := gaugeFieldScale hlam hc
  invFun U := ⟨fun l => U (linkScale lam hc l), fun l => U.2 (linkScale lam hc l)⟩
  left_inv U := Subtype.ext (funext fun l => congrArg U.1 ((inverseLinkEquiv hlam hc).apply_symm_apply l))
  right_inv U := Subtype.ext (funext fun l => congrArg U.1 ((inverseLinkEquiv hlam hc).symm_apply_apply l))
  continuous_toFun := GaugeField.continuous_of_links fun l => GaugeField.continuous_link (inverseLinkEquiv hlam hc l)
  continuous_invFun := GaugeField.continuous_of_links fun l => GaugeField.continuous_link (linkScale lam hc l)

/-- The inverse dilation carries a window and its touching faces back to spacing a. -/
private theorem isGibbs_scaledState (hlam : 0 < lam) (hc : c = lam * a) (hc' : 0 < c)
    {β : ℝ} {ν : Measure (GaugeField a)} (h : IsGibbs β ν) : IsGibbs β (scaledState hlam hc ν) := by
  obtain ⟨hp, ha, hν⟩ := h; refine ⟨inferInstance, hc', fun W F hF => ?_⟩
  let d := (pointScaleAddEquiv hlam hc).symm; let L := inverseLinkEquiv hlam hc
  have hpos (b : Link c) (hb : b.IsPositivelyOriented) : (L b).IsPositivelyOriented :=
    isPositivelyOriented_linkScale (spacing_eq_inv_mul hlam hc) b hb
  let W' : LinkWindow a := ⟨W.links.map L.toEmbedding, fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
    exact hpos x (W.isPositive x hx)⟩
  have hmem (b : Link c) : L b ∈ W'.links ↔ b ∈ W.links := Finset.mem_map' L.toEmbedding
  let links : W.links ≃ W'.links := L.subtypeEquiv fun b => (hmem b).symm
  let e : W'.Assignments ≃ᵐ W.Assignments := MeasurableEquiv.piCongrLeft
    (fun _ => Matrices.ComplexMatrix2.specialUnitary) links.symm
  have hm : W'.haarProd.map e = W.haarProd :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ => Matrices.ComplexMatrix2.haarProb) links.symm
  have hg (V : W'.Assignments) (U : GaugeField a) :
      gaugeFieldScale hlam hc (W'.glue ha V U) = W.glue hc' (e V) (gaugeFieldScale hlam hc U) := by
    refine eq_gluedField hc' (S := W.links) (fun _ hb => mem_positiveLinks_iff.2 (W.isPositive _ hb))
      (e V) _ _ (fun b => ?_) (fun b hb => ?_)
    · have he : e V b = V (links b) := by
        simpa [e] using! MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ => Matrices.ComplexMatrix2.specialUnitary) links.symm V (links b)
      rw [he]; exact dite_eq_left ((hmem b).2 b.2)
    · exact gluedField_apply_of_notMem ha (S := W'.links)
        (fun _ ht => mem_positiveLinks_iff.2 (W'.isPositive _ ht)) V U (b := L b)
        ⟨mem_positiveLinks_iff.2 (hpos b (mem_positiveLinks_iff.1 hb.1)), mt (hmem b).1 hb.2⟩
  have hw (U : GaugeField a) : W'.localWeight β U = W.localWeight β (gaugeFieldScale hlam hc U) := by
    let face (q : ElementaryPlaquette c) : ElementaryPlaquette a :=
      ⟨d q.corner, q.lowAxis, q.highAxis, q.lowAxis_lt_highAxis⟩
    let E : ElementaryPlaquette c ≃ ElementaryPlaquette a := {
      toFun := face
      invFun q := ⟨d.symm q.corner, q.lowAxis, q.highAxis, q.lowAxis_lt_highAxis⟩
      left_inv q := ElementaryPlaquette.ext (d.symm_apply_apply q.corner) rfl rfl
      right_inv q := ElementaryPlaquette.ext (d.apply_symm_apply q.corner) rfl rfl }
    have step (x : LatticePoint c) (i : Fin 4) : d (x + axisStep c i) = d x + axisStep a i :=
      (map_add d x (axisStep c i)).trans (congrArg (d x + ·) (pointScale_axisStep (spacing_eq_inv_mul hlam hc) i))
    have forward (x : LatticePoint c) (i : Fin 4) : L (Link.forwardFrom x i) = Link.forwardFrom (d x) i :=
      Link.ext rfl (step x i)
    have touch (q : ElementaryPlaquette c) : E q ∈ W'.faces ↔ q ∈ W.faces := by
      change (∃ b ∈ (face q).edges, b ∈ W'.links) ↔ ∃ b ∈ q.edges, b ∈ W.links
      have hedges : (face q).edges = q.edges.map L := by
        simp only [ElementaryPlaquette.edges, face, List.map_cons, List.map_nil, forward, step]
      simp only [hedges, List.mem_map, exists_exists_and_eq_and, hmem]
    unfold LinkWindow.localWeight
    refine congrArg (fun z => Real.exp (-β * z)) (finsum_mem_eq_of_bijOn E (E.bijOn touch) ?_).symm
    intro q _; change faceEnergy (U.1 ∘ L) q = faceEnergy U (face q)
    simp only [faceEnergy, faceHolonomy, face, Function.comp_apply, forward, step]
  have he : MeasurableEmbedding (gaugeFieldScale hlam hc) := (scaleHomeomorph hlam hc).measurableEmbedding
  have hd := hν W' _ (hF.comp_measurable he.measurable)
  unfold scaledState; rw [he.integral_map, he.integral_map]
  rw [LinkWindow.conditionalExpectation_transport hc' ha W W' (gaugeFieldScale hlam hc) e
    e.measurableEmbedding hm hg hw] at hd
  exact hd
theorem dilatedStateProperties : DilatedStateProperties := by
  intro a lam c ha hlam hc
  refine ⟨⟨scaleHomeomorph hlam hc, rfl⟩, fun β _ ν h =>
    ⟨isGibbs_scaledState hlam hc (hc.symm ▸ mul_pos hlam ha) h.1, ?_⟩⟩
  let d := (pointScaleAddEquiv hlam hc).symm
  obtain ⟨H, hH, hinv⟩ := h.2
  refine ⟨H.comap (d : LatticePoint c →+ LatticePoint a), ⟨?_⟩, fun v hv A hA => ?_⟩
  · rw [H.index_comap_of_surjective (f := (d : LatticePoint c →+ LatticePoint a)) d.surjective]; exact hH.index_ne_zero
  · have he : MeasurableEmbedding (gaugeFieldScale hlam hc) := (scaleHomeomorph hlam hc).measurableEmbedding
    unfold scaledState; rw [he.integral_map, he.integral_map]
    refine Eq.trans ?_ (hinv (d v) hv _ (hA.comp_measurable he.measurable))
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg A ?_)
    exact Subtype.ext (funext fun (b : Link c) =>
      congrArg U.1 (Link.ext (map_add d b.initial v) (map_add d b.terminal v)))
end YangMills.Construction.InfiniteLattice.Dilation
