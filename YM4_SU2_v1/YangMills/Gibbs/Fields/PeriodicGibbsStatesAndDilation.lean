import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
noncomputable section
open MeasureTheory Set

namespace YangMills.Construction.InfiniteLattice
variable {a c lam : ℝ}
def pointScale (lam : ℝ) (hc : c = lam * a) : LatticePoint a →+ LatticePoint c where
  toFun x := ⟨lam • (x : AmbientSpace), by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, hn μ, hc]
      ring⟩⟩
  map_zero' := Subtype.ext (show lam • (0 : AmbientSpace) = 0 from smul_zero lam)
  map_add' x y := Subtype.ext (smul_add lam (x : AmbientSpace) y)
theorem pointScale_axisStep (hc : c = lam * a) (μ : Fin 4) : pointScale lam hc (axisStep a μ) = axisStep c μ := by
  exact Subtype.ext (by simp [pointScale, axisStep, hc, ← Pi.single_smul'])
def linkScale (lam : ℝ) (hc : c = lam * a) (l : Link a) : Link c where
  initial := pointScale lam hc l.initial
  terminal := pointScale lam hc l.terminal
  isAdjacent := by
    obtain ⟨μ, h | h⟩ := l.isAdjacent
    · exact ⟨μ, Or.inl (by rw [← map_sub, h, pointScale_axisStep])⟩
    · exact ⟨μ, Or.inr (by rw [← map_sub, h, map_neg, pointScale_axisStep])⟩
theorem spacing_eq_inv_mul (hlam : 0 < lam) (hc : c = lam * a) : a = lam⁻¹ * c := by
  rw [hc, inv_mul_cancel_left₀ hlam.ne']
theorem linkScale_inv_linkScale (hlam : 0 < lam) (hc : c = lam * a) (l : Link a) :
    linkScale lam⁻¹ (spacing_eq_inv_mul hlam hc) (linkScale lam hc l) = l := by
  apply Link.ext <;> refine Subtype.ext ?_ <;>
    simp [linkScale, pointScale, smul_smul, inv_mul_cancel₀ hlam.ne']
namespace ElementaryPlaquette
theorem corner_mem_cornerSet (p : ElementaryPlaquette a) : p.corner ∈ p.cornerSet := mem_insert _ _
theorem corner_le_of_mem (ha : 0 < a) (p : ElementaryPlaquette a) {y : LatticePoint a}
    (hy : y ∈ p.cornerSet) : (p.corner : AmbientSpace) ≤ (y : AmbientSpace) := by
  have step (x : LatticePoint a) (i : Fin 4) : (x : AmbientSpace) ≤ ↑(x + axisStep a i) :=
    show (x : AmbientSpace) ≤ (x : AmbientSpace) + Pi.single i a from
      le_add_of_nonneg_right (Pi.single_nonneg.mpr ha.le)
  simp only [cornerSet, mem_insert_iff, mem_singleton_iff] at hy; rcases hy with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact step p.corner p.lowAxis
  · exact (step p.corner p.lowAxis).trans (step _ p.highAxis)
  · exact step p.corner p.highAxis
theorem cornerSet_injective (ha : 0 < a) : Function.Injective (cornerSet (a := a)) := fun ⦃p⦄ ⦃q⦄ h => by
  have hcorner : p.corner = q.corner := Subtype.ext (le_antisymm
    (p.corner_le_of_mem ha (by rw [h]; exact q.corner_mem_cornerSet))
    (q.corner_le_of_mem ha (by rw [← h]; exact p.corner_mem_cornerSet)))
  have axes (r : ElementaryPlaquette a) (i : Fin 4) : i ∈ ({r.lowAxis, r.highAxis} : Set (Fin 4)) ↔
        ∃ x ∈ r.cornerSet, (x : AmbientSpace) i ≠ (r.corner : AmbientSpace) i := by
    simp only [cornerSet, Set.exists_mem_insert, Set.exists_mem_singleton, AddSubgroup.coe_add,
      Pi.add_apply, axisStep_apply]
    by_cases hl : i = r.lowAxis <;> by_cases hh : i = r.highAxis <;> simp [hl, hh, ha.ne']
  have he : ({p.lowAxis, p.highAxis} : Set (Fin 4)) = {q.lowAxis, q.highAxis} :=
    Set.ext fun i => by rw [axes p i, axes q i, h, hcorner]
  rcases Set.pair_eq_pair_iff.mp he with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · exact ElementaryPlaquette.ext hcorner hl hh
  have hp := p.lowAxis_lt_highAxis; rw [hl, hh] at hp
  exact absurd hp q.lowAxis_lt_highAxis.not_gt
end ElementaryPlaquette
def gaugeFieldScale (hlam : 0 < lam) (hc : c = lam * a) (U : GaugeField a) : GaugeField c := ⟨fun l =>
    U (linkScale lam⁻¹ (spacing_eq_inv_mul hlam hc) l), fun l => U.2 (linkScale lam⁻¹ (spacing_eq_inv_mul hlam hc) l)⟩
def scaledState (hlam : 0 < lam) (hc : c = lam * a) (ν : Measure (GaugeField a)) : Measure (GaugeField c) :=
  ν.map (gaugeFieldScale hlam hc)
instance isProbabilityMeasure_scaledState (hlam : 0 < lam) (hc : c = lam * a)
    (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (scaledState hlam hc ν) :=
  inferInstanceAs (IsProbabilityMeasure (ν.map (gaugeFieldScale hlam hc)))
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice.Dilation
variable {a c lam : ℝ}
def pointScaleAddEquiv (hlam : 0 < lam) (hc : c = lam * a) : LatticePoint a ≃+ LatticePoint c where
  toFun := pointScale lam hc
  invFun := pointScale lam⁻¹ (spacing_eq_inv_mul hlam hc)
  left_inv x := Subtype.ext (inv_smul_smul₀ hlam.ne' (x : AmbientSpace))
  right_inv x := Subtype.ext (smul_inv_smul₀ hlam.ne' (x : AmbientSpace))
  map_add' := map_add (pointScale lam hc)
theorem isPositivelyOriented_linkScale (hc : c = lam * a) (b : Link a)
    (hb : b.IsPositivelyOriented) : (linkScale lam hc b).IsPositivelyOriented := by
  obtain ⟨μ, h⟩ := hb
  refine ⟨μ, show pointScale lam hc b.terminal - pointScale lam hc b.initial = axisStep c μ from ?_⟩
  rw [← map_sub, h, pointScale_axisStep]
theorem euclidNormVec_smul (u : ℝ) (x : AmbientSpace) :
    TorusMetric.euclidNormVec (u • x) = |u| * TorusMetric.euclidNormVec x := by
  simp only [TorusMetric.euclidNormVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]

def scaleSymmetry {back : ℝ} (hc : c = lam * a) (hback : back * lam = 1)
    (r : LatticeSymmetry a) : LatticeSymmetry c where
  toFun x := lam • r.toFun (back • x)
  preservesDist x y := by
    change TorusMetric.euclidNormVec (lam • r.toFun (back • x) - lam • r.toFun (back • y)) = _
    rw [← smul_sub, euclidNormVec_smul, r.preservesDist, ← smul_sub,
      euclidNormVec_smul, ← mul_assoc, ← abs_mul, mul_comm lam back, hback, abs_one, one_mul]
  image_eq := by
    have hspacing : a = back * c := by rw [hc, ← mul_assoc, hback, one_mul]
    ext y; refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact (pointScale lam hc (r.pointMap (pointScale back hspacing ⟨x, hx⟩))).2
    · have h : back • y ∈ (latticeSubgroup a : Set AmbientSpace) := (pointScale back hspacing ⟨y, hy⟩).2
      rw [← r.image_eq] at h; obtain ⟨z, hz, hzy⟩ := h
      refine ⟨lam • z, (pointScale lam hc ⟨z, hz⟩).2, ?_⟩; change lam • r.toFun (back • lam • z) = y
      rw [smul_smul back lam, hback, one_smul, hzy, smul_smul, mul_comm lam back, hback, one_smul]
end YangMills.Construction.InfiniteLattice.Dilation

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
abbrev PositiveLink (a : ℝ) : Type := {b : Link a // b.IsPositivelyOriented}
def PositiveLink.translate (b : PositiveLink a) (γ : LatticePoint a) : PositiveLink a :=
  ⟨b.1.translate γ, Link.translate_positive b.2 γ⟩

theorem one_eq_inv_mul_spacing (ha : 0 < a) : (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
def scaleByInv (a : ℝ) (x : AmbientSpace) : AmbientSpace := a⁻¹ • x
def scaleByInvImage (a : ℝ) (S : Set AmbientSpace) : Set AmbientSpace := scaleByInv a '' S
def pointRescale (ha : 0 < a) : LatticePoint a →+ LatticePoint 1 := pointScale a⁻¹ (one_eq_inv_mul_spacing ha)
def rescaledLink (ha : 0 < a) (b : Link a) : Link 1 := linkScale a⁻¹ (one_eq_inv_mul_spacing ha) b
def fieldRescale (ha : 0 < a) (U : GaugeField a) : GaugeField 1 :=
  gaugeFieldScale (inv_pos.2 ha) (one_eq_inv_mul_spacing ha) U
theorem fieldRescale_rescaledLink (ha : 0 < a) (U : GaugeField a) (b : Link a) : fieldRescale ha U
    (rescaledLink ha b) = U b := congrArg U.1 (linkScale_inv_linkScale (inv_pos.2 ha) (one_eq_inv_mul_spacing ha) b)
theorem fieldRescale_apply (ha : 0 < a) (U : GaugeField a) (b : Link 1) :
    fieldRescale ha U b = U (linkScale a (mul_one a).symm b) := by
  refine congrArg U.1 (Link.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
    simp [linkScale, pointScale]

def dilatedState (ha : 0 < a) (μ : Measure (GaugeField a)) : Measure (GaugeField 1) :=
  scaledState (inv_pos.2 ha) (one_eq_inv_mul_spacing ha) μ
instance (ha : 0 < a) (μ : Measure (GaugeField a)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (dilatedState ha μ) :=
  inferInstanceAs (IsProbabilityMeasure (scaledState (inv_pos.2 ha) (one_eq_inv_mul_spacing ha) μ))
end YangMills.Construction.InfiniteLattice
