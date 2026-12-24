import YangMills.Continuum.Tests.TensorBumps
import YangMills.Polymers.Fields.FivePointInequality
import YangMills.Gibbs.Reflection.SeparatedTuples
import YangMills.Gibbs.TheLeastTorusLawUnderLatticeIsometriesProof
import YangMills.Gibbs.Fields.DilationsAndGibbsLaws
import YangMills.Gibbs.Fields.DilationToSpacingOne
open MeasureTheory Set YangMills.Construction.InfiniteLattice YangMills.Construction.NormalFamilies
open scoped Matrix Pointwise
noncomputable section
namespace YangMills.Construction.UnitSpacing
variable {a : ℝ}
theorem rescaledLink_mem_linksInside (ha : 0 < a) {S : Set AmbientSpace} {b : Link a}
    (hb : b ∈ linksInside a S) : rescaledLink ha b ∈ linksInside 1 (scaleByInvImage a S) := by
  refine ⟨Dilation.isPositivelyOriented_linkScale (one_eq_inv_mul_spacing ha) b hb.1, ?_⟩
  rintro _ (rfl : _ = rescaledLink ha b)
  have h := hb.2 b (Set.mem_singleton _); exact ⟨⟨_, h.1, rfl⟩, ⟨_, h.2, rfl⟩⟩
theorem observablesTransfer (ha : 0 < a) (e : GaugeField a ≃ₜ GaugeField 1) (he : ⇑e = fieldRescale ha)
    (h₁ : MeasurableIffDependsOnly 1) (h₂ : MeasurableIffDependsOnly a) : ObservablesTransfer ha := by
  have right (G : GaugeField a → ℂ) : precompRescale ha (G ∘ e.symm) = G := by
    funext U; change G (e.symm (fieldRescale ha U)) = G U; rw [← he, e.symm_apply_apply]
  refine ⟨@fun G hG => ⟨G ∘ e.symm, IsBoundedObservable.comp_measurable hG e.symm.continuous.measurable,
    right G⟩, fun S => ?_⟩
  rw [h₂.2.2.1 S, h₁.2.2.1 (scaleByInvImage a S)]; rintro G ⟨hG, hd⟩
  refine ⟨G ∘ e.symm, ⟨IsBoundedObservable.comp_measurable hG e.symm.continuous.measurable,
    fun W W' h => hd _ _ fun b hb => ?_⟩, right G⟩
  have link (U : GaugeField 1) : e.symm U b = U (rescaledLink ha b) := by
    have h₄ := fieldRescale_rescaledLink ha (e.symm U) b
    rw [← he, e.apply_symm_apply] at h₄; exact h₄.symm
  rw [link, link]; exact h _ (rescaledLink_mem_linksInside ha hb)
theorem euclidNormVec_smul (t : ℝ) (v : AmbientSpace) :
    TorusMetric.euclidNormVec (t • v) = |t| * TorusMetric.euclidNormVec v := Dilation.euclidNormVec_smul t v
def conjugateSymmetry (ha : 0 < a) (r : LatticeSymmetry a) : LatticeSymmetry 1 :=
  Dilation.scaleSymmetry (one_eq_inv_mul_spacing ha) (mul_inv_cancel₀ ha.ne') r
theorem fieldRescale_pullbackField (ha : 0 < a) (r : LatticeSymmetry a) (U : GaugeField a) :
    fieldRescale ha (r.pullbackField U) = (conjugateSymmetry ha r).pullbackField (fieldRescale ha U) := by
  refine Subtype.ext (funext fun b => ?_)
  change fieldRescale ha (r.pullbackField U) b = fieldRescale ha U ((conjugateSymmetry ha r).linkMap b)
  rw [fieldRescale_apply, fieldRescale_apply]
  refine congrArg U.1 (InfiniteLattice.Link.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change r.toFun (a • (b.initial : AmbientSpace)) = a • a⁻¹ • r.toFun (a • (b.initial : AmbientSpace))
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · change r.toFun (a • (b.terminal : AmbientSpace)) = a • a⁻¹ • r.toFun (a • (b.terminal : AmbientSpace))
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
theorem actOn_precompRescale (ha : 0 < a) (r : LatticeSymmetry a) (r' : LatticeSymmetry 1)
    (hr : r'.toFun = conjugateByScaling a r.toFun) (F : GaugeField 1 → ℂ) :
    r.actOn (precompRescale ha F) = precompRescale ha (r'.actOn F) := by
  have he : r' = conjugateSymmetry ha r := ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext hr
  subst r'; exact funext fun U => congrArg F (fieldRescale_pullbackField ha r U)
theorem symmetryConjugates (ha : 0 < a) : SymmetryConjugates ha := by
  refine ⟨fun v => ?_, fun n _ c => ?_⟩ <;> funext x
  · change a⁻¹ • (a • x + (v : AmbientSpace)) = x + a⁻¹ • (v : AmbientSpace)
    rw [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · change a⁻¹ • (a • x - (2 * (n ⬝ᵥ (a • x) - c)) • dualVector n) = x - (2 * (n ⬝ᵥ x - c / a)) • dualVector n
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    congr 2; field_simp
theorem isAllowedLevel_iff_div (ha : 0 < a) (n : AmbientSpace) (c : ℝ) :
    IsAllowedLevel a n c ↔ IsAllowedLevel 1 n (c / a) := by
  have h₁ (k : ℤ) : c = (k : ℝ) * (a / 2) ↔ c / a = (k : ℝ) * (1 / 2) := by
    rw [div_eq_iff ha.ne']
    constructor <;> intro h <;> rw [h] <;> ring
  have h₂ (k : ℤ) : c = (k : ℝ) * a ↔ c / a = (k : ℝ) * 1 := by rw [mul_one, div_eq_iff ha.ne']
  simp only [IsAllowedLevel, h₁, h₂]
theorem scaleByInvImage_closedHalfSpace (ha : 0 < a) (n : AmbientSpace) (c : ℝ) (ε : ℤˣ) :
    scaleByInvImage a (NormalFamilies.closedHalfSpace n c ε) = NormalFamilies.closedHalfSpace n (c / a) ε := by
  have key (x : AmbientSpace) : n ⬝ᵥ scaleByInv a x - c / a = a⁻¹ * (n ⬝ᵥ x - c) := by
      simp only [scaleByInv, dotProduct_smul, smul_eq_mul]; field_simp
  ext y; refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩; change 0 ≤ _ * (n ⬝ᵥ scaleByInv a x - c / a)
    rw [key, mul_left_comm]; exact mul_nonneg (inv_pos.2 ha).le hx
  · have hy' : scaleByInv a (a • y) = y := by simp [scaleByInv, smul_smul, inv_mul_cancel₀ ha.ne']
    refine ⟨a • y, ?_, hy'⟩; have h := hy' ▸ key (a • y)
    change 0 ≤ _ * (n ⬝ᵥ y - c / a) at hy
    rw [h, mul_left_comm] at hy; exact (mul_nonneg_iff_of_pos_left (inv_pos.2 ha)).1 hy
def shiftedFace {a' : ℝ} (p : ElementaryPlaquette a') (γ : LatticePoint a') : ElementaryPlaquette a' :=
  ⟨p.corner + γ, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
theorem cornerSet_shiftedFace {a' : ℝ} (p : ElementaryPlaquette a') (γ : LatticePoint a') :
    (shiftedFace p γ).cornerSet = (shift γ).pointMap '' p.cornerSet := by apply _root_.YangMills.Construction.InfiniteLattice.CubicSublatticeFineMesh.cornerSet_plaquetteShift
theorem plaquetteMap_shift {a' : ℝ} (ha : 0 < a') (p : ElementaryPlaquette a')
    (γ : LatticePoint a') : (shift γ).plaquetteMap p = shiftedFace p γ := by
  have h : ∃ p' : ElementaryPlaquette a', p'.cornerSet = (shift γ).pointMap '' p.cornerSet :=
    ⟨_, cornerSet_shiftedFace p γ⟩
  unfold LatticeSymmetry.plaquetteMap; rw [dif_pos h]
  exact ElementaryPlaquette.cornerSet_injective ha (h.choose_spec.trans (cornerSet_shiftedFace p γ).symm)
end YangMills.Construction.UnitSpacing
