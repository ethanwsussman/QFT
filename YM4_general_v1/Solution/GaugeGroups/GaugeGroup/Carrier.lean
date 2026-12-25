import Solution.GaugeGroups.Datum  set_option autoImplicit false
open MeasureTheory  noncomputable section  namespace YangMills.GaugeGroups
class GaugeGroup : Type where
  datum : GaugeDatum
namespace GaugeGroup
theorem d_pos (D : GaugeDatum) : 0 < D.d := by obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp D.G_ne_bot; by_contra! h; exact hg (Subtype.ext (Subtype.ext (by ext i j; exact absurd i.isLt (by omega))))
abbrev normalize (D : GaugeDatum) : GaugeDatum := { d := D.d, c := D.d, c_pos := Nat.cast_pos.mpr (d_pos D), G := D.G, isClosed_G := D.isClosed_G, isConnected_G := D.isConnected_G, G_ne_bot := D.G_ne_bot }
theorem normalize_eq_self (D : GaugeDatum) (h : D.c = D.d) : normalize D = D := by obtain ⟨d, c, c_pos, G, h₁, h₂, h₃⟩ := D; simp only at h; subst h; rfl
variable [GaugeGroup]
abbrev normalizedDatum : GaugeDatum := normalize datum
abbrev degree : ℕ := normalizedDatum.d
theorem degree_pos : 0 < degree := d_pos datum
instance degree_neZero : NeZero degree := ⟨degree_pos.ne'⟩
abbrev Mat : Type := normalizedDatum.TraceMatrix
instance instAlgebraReal : Algebra ℝ Mat := inferInstanceAs (Algebra ℝ (Matrix (Fin degree) (Fin degree) ℂ))
instance instAlgebraRat : Algebra ℚ Mat := inferInstanceAs (Algebra ℚ (Matrix (Fin degree) (Fin degree) ℂ))
instance instInv : Inv Mat := inferInstanceAs (Inv (Matrix (Fin degree) (Fin degree) ℂ))
def toMatrixLinearEquiv : Mat ≃ₗ[ℝ] Matrix (Fin degree) (Fin degree) ℂ := LinearEquiv.refl ℝ _
def matrixEquiv : Mat ≃L[ℝ] Matrix (Fin degree) (Fin degree) ℂ := toMatrixLinearEquiv.toContinuousLinearEquiv
@[simp] theorem matrixEquiv_apply (A : Mat) : matrixEquiv A = normalizedDatum.toMatrix A := rfl
@[simp] theorem matrixEquiv_symm_apply (M : Matrix (Fin degree) (Fin degree) ℂ) : matrixEquiv.symm M = normalizedDatum.toMatrix.symm M := rfl
instance instContinuousMul : ContinuousMul Mat where
  continuous_mul := (matrixEquiv.symm.continuous.comp ((matrixEquiv.continuous.comp continuous_fst).mul (matrixEquiv.continuous.comp continuous_snd))).congr fun _ => rfl
instance instIsTopologicalRing : IsTopologicalRing Mat where
instance instContinuousStar : ContinuousStar Mat where
  continuous_star := (matrixEquiv.symm.continuous.comp (continuous_star.comp matrixEquiv.continuous)).congr fun _ => rfl
instance instMeasurableSpace : MeasurableSpace Mat := borel Mat
instance instBorelSpace : BorelSpace Mat := ⟨rfl⟩
instance instSecondCountableTopology : SecondCountableTopology Mat := inferInstance
theorem continuous_toSpace : Continuous normalizedDatum.toSpace := (matrixEquiv.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun _ => rfl
theorem toSpace_mul (g h : normalizedDatum.G) : normalizedDatum.toSpace (g * h) = normalizedDatum.toSpace g * normalizedDatum.toSpace h := rfl
theorem toSpace_one : normalizedDatum.toSpace 1 = 1 := rfl
theorem toSpace_inv (g : normalizedDatum.G) : normalizedDatum.toSpace g⁻¹ = star (normalizedDatum.toSpace g) := by show (((g⁻¹ : normalizedDatum.G) : Matrix.unitaryGroup (Fin degree) ℂ) : Matrix (Fin degree) (Fin degree) ℂ) = star ((g : Matrix.unitaryGroup (Fin degree) ℂ) : Matrix (Fin degree) (Fin degree) ℂ); rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
theorem toSpace_injective : Function.Injective normalizedDatum.toSpace := @fun g h hgh => Subtype.ext (Subtype.ext hgh)
theorem star_toSpace_mul_self (g : normalizedDatum.G) : star (normalizedDatum.toSpace g) * normalizedDatum.toSpace g = 1 := by rw [← toSpace_inv, ← toSpace_mul, inv_mul_cancel, toSpace_one]
theorem toSpace_mul_star_self (g : normalizedDatum.G) : normalizedDatum.toSpace g * star (normalizedDatum.toSpace g) = 1 := by rw [← toSpace_inv, ← toSpace_mul, mul_inv_cancel, toSpace_one]
def G : Submonoid Mat where
  carrier := normalizedDatum.groupSet
  mul_mem' := by rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩; exact ⟨g * h, rfl⟩
  one_mem' := ⟨1, rfl⟩
theorem mem_G {A : Mat} : A ∈ G ↔ ∃ g : normalizedDatum.G, normalizedDatum.toSpace g = A := Iff.rfl
theorem coe_G : (G : Set Mat) = Set.range normalizedDatum.toSpace := rfl
theorem toSpace_mem_G (g : normalizedDatum.G) : normalizedDatum.toSpace g ∈ G := ⟨g, rfl⟩
theorem star_mem_G {A : Mat} (hA : A ∈ G) : star A ∈ G := by obtain ⟨g, rfl⟩ := hA; exact ⟨g⁻¹, toSpace_inv g⟩
theorem star_mul_self_of_mem {A : Mat} (hA : A ∈ G) : star A * A = 1 := by obtain ⟨g, rfl⟩ := hA; exact star_toSpace_mul_self g
theorem mul_star_self_of_mem {A : Mat} (hA : A ∈ G) : A * star A = 1 := by obtain ⟨g, rfl⟩ := hA; exact toSpace_mul_star_self g
theorem isCompact_G : IsCompact (G : Set Mat) := by rw [coe_G]; exact isCompact_range continuous_toSpace
instance instStar : Star G := ⟨fun g => ⟨star (g : Mat), star_mem_G g.2⟩⟩
@[simp] theorem coe_star (g : G) : ((star g : G) : Mat) = star (g : Mat) := rfl
instance instGroup : Group G := { (inferInstance : Monoid G) with
    inv := star
    inv_mul_cancel := fun g => Subtype.ext (star_mul_self_of_mem g.2) }
@[simp] theorem coe_inv (g : G) : ((g⁻¹ : G) : Mat) = star (g : Mat) := rfl
theorem coe_inv_eq_inv (g : G) : ((g⁻¹ : G) : Mat) = (g : Mat)⁻¹ := (Matrix.inv_eq_right_inv (mul_star_self_of_mem g.2)).symm
@[simp] theorem star_coe_mul_coe (g : G) : star (g : Mat) * (g : Mat) = 1 := star_mul_self_of_mem g.2
@[simp] theorem coe_mul_star_coe (g : G) : (g : Mat) * star (g : Mat) = 1 := mul_star_self_of_mem g.2
instance instStarMul : StarMul G where
  star_involutive g := Subtype.ext (star_star (g : Mat))
  star_mul a b := Subtype.ext (star_mul (a : Mat) (b : Mat))
instance instContinuousInv : ContinuousInv G where
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk fun g => star_mem_G g.2
instance instIsTopologicalGroup : IsTopologicalGroup G where
instance instCompactSpace : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_G
instance instSecondCountableTopologyG : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology _
instance instMeasurableSpaceG : MeasurableSpace G := Subtype.instMeasurableSpace
instance instBorelSpaceG : BorelSpace G := Subtype.borelSpace _
theorem continuous_coe : Continuous ((↑) : G → Mat) := continuous_subtype_val
private def ofDatumGroupFun (h : normalizedDatum.G) : G := ⟨normalizedDatum.toSpace h, h, rfl⟩
private theorem continuous_ofDatumGroupFun : Continuous ofDatumGroupFun := continuous_toSpace.subtype_mk _
private theorem bijective_ofDatumGroupFun : Function.Bijective ofDatumGroupFun := by exact ⟨fun a b hab => by have hv := congrArg Subtype.val hab; exact toSpace_injective hv, by rintro ⟨A, h, rfl⟩; exact ⟨h, rfl⟩⟩
private def ofDatumGroup : normalizedDatum.G ≃ₜ* G := { Equiv.ofBijective ofDatumGroupFun bijective_ofDatumGroupFun with
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_ofDatumGroupFun
    continuous_invFun := (continuous_ofDatumGroupFun.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ofDatumGroupFun bijective_ofDatumGroupFun)).symm.continuous }
def toDatumGroup : G ≃ₜ* normalizedDatum.G := ofDatumGroup.symm
@[simp] theorem coe_toDatumGroup_symm (h : normalizedDatum.G) : ((toDatumGroup.symm h : G) : Mat) = normalizedDatum.toSpace h := rfl
@[simp] theorem toSpace_toDatumGroup (g : G) : normalizedDatum.toSpace (toDatumGroup g) = g := by rw [← coe_toDatumGroup_symm, ContinuousMulEquiv.symm_apply_apply]
theorem measurable_toDatumGroup : Measurable toDatumGroup := toDatumGroup.continuous.measurable
theorem measurable_toDatumGroup_symm : Measurable toDatumGroup.symm := toDatumGroup.symm.continuous.measurable
open Classical in
def ofMat (A : Mat) : G := if h : A ∈ G then ⟨A, h⟩ else 1
theorem coe_ofMat {A : Mat} (h : A ∈ G) : (ofMat A : Mat) = A := by rw [ofMat, dif_pos h]
@[simp] theorem ofMat_coe (g : G) : ofMat (g : Mat) = g := Subtype.ext (coe_ofMat g.2)
def haar : Measure G := Measure.haarMeasure ⊤
instance haar_isHaarMeasure : haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance haar_isProbabilityMeasure : IsProbabilityMeasure haar := by constructor; have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)); rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
theorem map_toDatumGroup_haar : haar.map toDatumGroup = normalizedDatum.haar := by have : normalizedDatum.haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _; have : IsProbabilityMeasure (haar.map toDatumGroup) := (Measure.isProbabilityMeasure_map_iff measurable_toDatumGroup.aemeasurable).mpr inferInstance; exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
theorem map_toDatumGroup_symm_haar : normalizedDatum.haar.map toDatumGroup.symm = haar := by
  rw [← map_toDatumGroup_haar, Measure.map_map measurable_toDatumGroup_symm measurable_toDatumGroup]
  rw [(show (toDatumGroup.symm ∘ toDatumGroup : G → G) = id from funext fun g => ContinuousMulEquiv.symm_apply_apply _ g), Measure.map_id]
private theorem eq_haar_of_isMulLeftInvariant (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] (h : μ Set.univ = 1) : μ = haar := by have e := Measure.isMulInvariant_eq_smul_of_compactSpace μ haar; have Z := congrArg (fun ν : Measure G => ν Set.univ) e; simp only [h, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.one_eq_coe] at Z; exact e.trans (by rw [← Z, one_smul])
instance haar_isMulLeftInvariant : haar.IsMulLeftInvariant := inferInstance
instance haar_isMulRightInvariant : haar.IsMulRightInvariant := by constructor; intro g; exact eq_haar_of_isMulLeftInvariant _ (by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, measure_univ])
instance haar_isInvInvariant : haar.IsInvInvariant := by
  constructor
  suffices IsFiniteMeasure haar.inv from eq_haar_of_isMulLeftInvariant _ (by rw [Measure.inv_apply, Set.inv_univ, measure_univ])
  rw [Measure.inv]
  infer_instance
def haarFinitePi (ι : Type*) [Fintype ι] : Measure (ι → G) := Measure.pi fun _ => haar
instance haarFinitePi_isProbabilityMeasure (ι : Type*) [Fintype ι] : IsProbabilityMeasure (haarFinitePi ι) := by
  unfold haarFinitePi
  infer_instance
def haarPi (ι : Type*) [Countable ι] : Measure (ι → G) := Measure.infinitePi fun _ => haar
instance haarPi_isProbabilityMeasure (ι : Type*) [Countable ι] : IsProbabilityMeasure (haarPi ι) := by
  unfold haarPi
  infer_instance
theorem haarPi_eq_haarFinitePi (ι : Type*) [Fintype ι] : haarPi ι = haarFinitePi ι := by unfold haarPi haarFinitePi; exact Measure.infinitePi_eq_pi _
