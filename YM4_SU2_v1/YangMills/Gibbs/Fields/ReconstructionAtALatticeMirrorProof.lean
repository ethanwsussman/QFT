import YangMills.Foundations.LinearAlgebra.DenseLinearExtension
import YangMills.Gibbs.Fields.ActionOfTheLatticeIsometriesOnObservables
import YangMills.Gibbs.Fields.LinkAndSiteReconstruction
open MeasureTheory
open scoped InnerProductSpace ComplexOrder
namespace YangMills.Construction
open OneLoopNotation ComplexHilbert ContractionUnitary
open FormCompletion
open HilbertSpaceBasics (IsPosSemidef formSeminorm)
namespace LatticeConventions.MirrorReconstructionProof
section Iteration
variable {𝒜 : Type} (q : 𝒜 → 𝒜 → ℂ) (T : 𝒜 → 𝒜)
theorem form_iterate_comm (hsym : ∀ F F', q F (T F') = q (T F) F') (n : ℕ) (G G' : 𝒜) :
    q (T^[n] G) G' = q G (T^[n] G') := by
  induction n generalizing G G' with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← hsym, ih, Function.iterate_succ_apply]
theorem re_form_apply_le_of_symm (hsym : ∀ F F', q F (T F') = q (T F) F')
    (cs : ∀ F F', ‖q F F'‖ ^ 2 ≤ (q F F).re * (q F' F').re) (nn : ∀ F, 0 ≤ (q F F).re)
    (F : 𝒜) (M : ℝ) (hM : ∀ n : ℕ, (q (T^[n] F) (T^[n] F)).re ≤ M) : (q (T F) (T F)).re ≤ (q F F).re := by
  let b : ℕ → ℝ := fun n => (q (T^[n] F) (T^[n] F)).re
  have hb : BddAbove (Set.range b) := ⟨M, Set.forall_mem_range.mpr hM⟩
  have hsup : (⨆ n, b n) ≤ Real.sqrt (b 0 * ⨆ n, b n) := by
    refine ciSup_le fun n => Real.le_sqrt_of_sq_le ?_
    have hstep : q (T^[n] F) (T^[n] F) = q F (T^[2 * n] F) := by
      rw [form_iterate_comm q T hsym, two_mul, Function.iterate_add_apply]
    have hnorm : |b n| ≤ ‖q F (T^[2 * n] F)‖ := hstep ▸ Complex.abs_re_le_norm _
    rw [← sq_abs (b n)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hnorm 2).trans
      ((cs _ _).trans (mul_le_mul_of_nonneg_left (le_ciSup hb (2 * n)) (nn F)))
  have h0 : 0 ≤ b 0 := nn _
  have hB := h0.trans (le_ciSup hb 0)
  have hsq := (Real.le_sqrt hB (mul_nonneg h0 hB)).mp hsup; refine (le_ciSup hb 1).trans ?_
  change (⨆ n, b n) ≤ b 0; by_contra! h
  exact (not_lt_of_ge hsq) (by rw [sq]; exact mul_lt_mul_of_pos_right h (h0.trans_lt h))
end Iteration
section Completion
variable {𝒜 : Type} [AddCommGroup 𝒜] [Module ℂ 𝒜] {q : 𝒜 → 𝒜 → ℂ}
theorem exists_bddOp_of_seminorm_le (hq : IsPosSemidef q) (T : 𝒜 →ₗ[ℂ] 𝒜) (hT : ∀ F, formSeminorm q (T F) ≤
    formSeminorm q F) : ∃ B : BddOp (FormHilbertSpace q), (∀ F, B (classVec q F) = classVec q (T F)) ∧ ‖B‖ ≤ 1 := by
  refine ⟨_, DenseLinearExtension.contraction (classVec q) (classVec q ∘ₗ T) (denseRange_classVec q) ?_⟩
  intro F
  change ‖classVec q (T F)‖ ≤ ‖classVec q F‖; simpa only [norm_classVec hq] using! hT F
theorem exists_unitary_of_seminorm_eq (hq : IsPosSemidef q) (T S : 𝒜 →ₗ[ℂ] 𝒜)
    (hT : ∀ F, formSeminorm q (T F) = formSeminorm q F) (hS : ∀ F, T (S F) = F) : ∃ B : BddOp (FormHilbertSpace q),
    (∀ F, B (classVec q F) = classVec q (T F)) ∧ IsUnitaryMap (B : FormHilbertSpace q →ₗ[ℂ] FormHilbertSpace q) := by
  obtain ⟨B, hB, -⟩ := exists_bddOp_of_seminorm_le hq T (fun F => (hT F).le)
  have hd := denseRange_classVec q
  have hi (x) : ‖B x‖ = ‖x‖ := by
    refine hd.induction_on x (isClosed_eq B.continuous.norm continuous_norm) fun F => ?_
    rw [hB, norm_classVec hq, norm_classVec hq, hT]
  refine ⟨B, hB, hi, fun x => ?_⟩; change x ∈ Set.range B
  refine hd.induction_on x (AddMonoidHomClass.isometry_of_norm B hi).isClosedEmbedding.isClosed_range
    fun F => ⟨classVec q (S F), ?_⟩
  rw [hB, hS]
end Completion
section Dense
variable {H 𝒜 : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem symm_nonneg_le_one_of_denseRange {e : 𝒜 → H} (he : DenseRange e) (B : BddOp H)
    (hnorm : ‖B‖ ≤ 1) (hsym : ∀ F F', ⟪e F, B (e F')⟫_ℂ = ⟪B (e F), e F'⟫_ℂ)
    (hpos : ∀ F, 0 ≤ (⟪e F, B (e F)⟫_ℂ).re) : IsSymmetricOp B ∧ OpGE B 0 ∧ OpLE B (idOp H) := by
  have hsa : IsSymmetricOp B := fun φ ψ => by
    refine he.induction_on₂ (p := fun φ ψ => ⟪φ, B ψ⟫_ℂ = ⟪B φ, ψ⟫_ℂ) ?_ hsym φ ψ
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hre (ψ) : 0 ≤ (⟪ψ, B ψ⟫_ℂ).re :=
    he.induction_on (p := fun ψ => 0 ≤ (⟪ψ, B ψ⟫_ℂ).re) ψ (isClosed_le continuous_const (by fun_prop)) hpos
  have hp : B.IsPositive := by
    refine ⟨fun x y => (hsa x y).symm, fun ψ => ?_⟩
    change 0 ≤ (⟪B ψ, ψ⟫_ℂ).re; rw [← hsa ψ ψ]; exact hre ψ
  have h1 := (CStarAlgebra.norm_le_one_iff_of_nonneg B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp)).mp hnorm
  refine ⟨hsa, ⟨fun x y => by simp, hsa, fun x => ?_⟩, ⟨hsa, fun _ _ => rfl, fun x => ?_⟩⟩
  · simpa using hp.inner_nonneg_right x
  · have hx := (ContinuousLinearMap.le_def.mp h1).inner_nonneg_right x
    rw [sub_apply, inner_sub_right] at hx; exact sub_nonneg.mp hx
end Dense
section Lattice
open InfiniteLattice (Link GaugeField IsSymmetricUnder IsBoundedObservable LatticeSymmetry
  LatticePoint localRegionObservables observableSupNorm shift)
variable {a : ℝ}
alias latticeSymmetry_eq_of_toFun := _root_.YangMills.Construction.ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
theorem actOn_comp (r r' : LatticeSymmetry a) (F : GaugeField a → ℂ) : (r.comp r').actOn F = r.actOn (r'.actOn F) := rfl
alias actOn_shift_add := InfiniteLattice.shift_actOn_add
alias actOn_shift_zero := InfiniteLattice.shift_actOn_zero
theorem isBoundedObservable_of_mem_local {S : Set InfiniteLattice.AmbientSpace}
    {F : GaugeField a → ℂ} (hF : F ∈ localRegionObservables a S) : IsBoundedObservable F := by
  obtain ⟨Q, -, oF, -⟩ := Set.mem_iUnion₂.1 hF; exact oF
theorem integral_conj_mul_actOn {ν : Measure (GaugeField a)} {r s θ : LatticeSymmetry a} (hinv : IsSymmetricUnder ν r)
    (hc : r.comp θ = θ.comp s) {F F' : GaugeField a → ℂ} (hF : IsBoundedObservable F) (hF' : IsBoundedObservable F') :
    ∫ U, conjFun (θ.actOn (s.actOn F)) U * r.actOn F' U ∂ν = ∫ U, conjFun (θ.actOn F) U * F' U ∂ν := by
  rw [← actOn_comp, ← hc]; exact hinv (conjFun (θ.actOn F) * F') ((hF.actOn θ).conj.mul hF')
end Lattice
section Geometry
theorem reflect_midPlane_add (Q : NormalHyperplane) (h x : Point)
    (hh : h = ((euclidNorm Q.normal ^ 2)⁻¹ * euclidDot Q.normal h) • Q.normal) :
    (Q.midPlane h).reflect (x + h) = Q.reflect x := by
  simp only [NormalHyperplane.reflect, NormalHyperplane.midPlane, euclidDot_add]; funext μ
  have hμ : h μ = ((euclidNorm Q.normal ^ 2)⁻¹ * euclidDot Q.normal h) * Q.normal μ := congrFun hh μ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ]; ring
end Geometry
section Carrying
open InfiniteLattice (GaugeField IsSymmetricUnder IsBoundedObservable LatticeSymmetry LatticePoint
  localRegionObservables observableSupNorm shift)
open NormalHyperplane
variable {a : ℝ} {Q : NormalHyperplane} {hQ : Q.IsLatticeMirror a} {ν : Measure (GaugeField a)} [IsProbabilityMeasure ν]
theorem transports_mul {v v' : LatticePoint a} {B B' : BddOp (MirrorHilbertSpace hQ ν)}
    (h : TransportsClassesBy hQ ν v B) (h' : TransportsClassesBy hQ ν v' B') :
    TransportsClassesBy hQ ν (v + v') (B * B') := fun F => by
  obtain ⟨F₁, e₁, b₁⟩ := h' F
  obtain ⟨F₂, e₂, b₂⟩ := h F₁; refine ⟨F₂, by rw [e₂, e₁, actOn_shift_add], ?_⟩
  · change B (B' _) = _; rw [b₁, b₂]
theorem transports_pow {v : LatticePoint a} {B : BddOp (MirrorHilbertSpace hQ ν)}
    (h : TransportsClassesBy hQ ν v B) (n : ℕ) : TransportsClassesBy hQ ν (n • v) (B ^ n) := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero]; exact fun F => ⟨F, (actOn_shift_zero F.1).symm, rfl⟩
  | succ n ih => simpa only [succ_nsmul, pow_succ] using! transports_mul ih h
theorem transports_zpowOp {v : LatticePoint a} {V : BddOp (MirrorHilbertSpace hQ ν)}
    (h : TransportsClassesBy hQ ν v V) (h' : TransportsClassesBy hQ ν (-v) (opInv V))
    (y : ℤ) : TransportsClassesBy hQ ν (y • v) (zpowOp V y) := by
  by_cases hy : 0 ≤ y
  · rw [zpowOp, if_pos hy, show y • v = y.toNat • v by rw [← natCast_zsmul, Int.toNat_of_nonneg hy]]
    exact transports_pow h _
  · have h₁ : y • v = (-y).toNat • (-v) := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), smul_neg, neg_smul, neg_neg]
    rw [zpowOp, if_neg hy, h₁]; exact transports_pow h' _
theorem eq_of_transports (hd : DenseRange (mirrorClass hQ ν)) {v : LatticePoint a} {B B' : BddOp
    (MirrorHilbertSpace hQ ν)} (h : TransportsClassesBy hQ ν v B) (h' : TransportsClassesBy hQ ν v B') : B = B' := by
  apply DFunLike.coe_injective; refine hd.equalizer B.continuous B'.continuous (funext fun F => ?_)
  obtain ⟨F₁, e₁, b₁⟩ := h F
  obtain ⟨F₂, e₂, b₂⟩ := h' F; have h₁ : F₁ = F₂ := Subtype.ext (e₁.trans e₂.symm)
  change B _ = B' _; rw [b₁, b₂, h₁]
noncomputable def shiftLinear (Q : NormalHyperplane) (v : LatticePoint a)
    (hv : ∀ F ∈ localRegionObservables a Q.upperHalfSpace,
      (shift v).actOn F ∈ localRegionObservables a Q.upperHalfSpace) :
    upperObservables a Q →ₗ[ℂ] upperObservables a Q where
  toFun F := ⟨(shift v).actOn F.1, hv _ F.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Carrying
open InfiniteLattice (IsSymmetricUnder LatticePoint localRegionObservables observableSupNorm shift)
open NormalHyperplane
theorem mirrorReconstruction_proof (hAct : InfiniteLattice.SymmetryActionOnObservables)
    (hRP : ReflectionPositivityWithTranslation) : MirrorReconstruction := by
  intro a S S' hS hS' h ι w ν _ hhalf hdotw hinvh hinvw hrp hrp'; have action := hAct a
  obtain ⟨-, ⟨-, hlinh, hposh⟩, rfl⟩ := hhalf; have hMir := MirrorReflections.mirrorReflections S
  have hrefl := hMir.reflect_add; have hfix := hMir.fix_tangent
  have hh := hMir.normal_of_neg _ hlinh; have hform := (hRP a S hS ν hrp).1
  have hd : DenseRange (mirrorClass hS ν) := denseRange_classVec (upperReflectionForm hS ν)
  have hinner : ∀ F F', ⟪mirrorClass hS ν F, mirrorClass hS ν F'⟫_ℂ =
      upperReflectionForm hS ν F F' := inner_classVec hform.1
  have hmove (v : LatticePoint (a : ℝ)) (Q : NormalHyperplane) (hn : Q.normal = S.normal)
      (hl : Q.level ≤ S.level + euclidDot S.normal (v : Point)) : ∀ F ∈ localRegionObservables (a : ℝ) S.upperHalfSpace,
        (shift v).actOn F ∈ localRegionObservables (a : ℝ) Q.upperHalfSpace := fun F hF => by
    refine action.mono ?_ (action.transport (shift v) hF)
    rintro _ ⟨x, hx, rfl⟩; change Q.level ≤ euclidDot Q.normal (x + (v : Point))
    rw [hn, euclidDot_add]; exact hl.trans (add_le_add hx le_rfl)
  have hmaph' := hmove h (S.midPlane (h : Point)) rfl (by simp only [midPlane]; linarith)
  have hmaph := hmove h S rfl (le_add_of_nonneg_right hposh.le)
  have hinvneg : IsSymmetricUnder ν (shift (-h)) := by
    simpa only [neg_one_zsmul] using! (action.symmetries ν inferInstance).2 h hinvh (-1)
  have hcommh : (shift (-h)).comp (reflectSymmetry hS) = (reflectSymmetry hS).comp (shift h) := by
    refine latticeSymmetry_eq_of_toFun (funext fun x => ?_)
    change S.reflect x + ((-h : LatticePoint (a : ℝ)) : Point) = S.reflect (x + (h : Point))
    rw [hrefl, hlinh]; rfl
  set T := shiftLinear S h hmaph with hTdef
  have hsym (F) (F') : upperReflectionForm hS ν F (T F') = upperReflectionForm hS ν (T F) F' := by
    have h₁ := integral_conj_mul_actOn hinvneg hcommh (isBoundedObservable_of_mem_local F.2)
      ((isBoundedObservable_of_mem_local F'.2).actOn (shift h))
    rw [← actOn_shift_add, neg_add_cancel, actOn_shift_zero] at h₁; exact h₁.symm
  have hθ : reflectSymmetry hS = (reflectSymmetry hS').comp (shift h) :=
    latticeSymmetry_eq_of_toFun (funext fun x => (reflect_midPlane_add S (h : Point) x hh).symm)
  have hpos (F) : 0 ≤ (upperReflectionForm hS ν F (T F)).re := by
    change 0 ≤ (∫ U, conjFun ((reflectSymmetry hS).actOn F.1) U * (shift h).actOn F.1 U ∂ν).re
    rw [hθ, actOn_comp]; exact (hrp' ⟨(shift h).actOn F.1, hmaph' F.1 F.2⟩).2
  have hnormiter (n : ℕ) := Function.iterate_invariant (f := T)
    (g := fun F : upperObservables (a : ℝ) S => observableSupNorm F.1) (funext fun F => action.norm (shift h) F.1) n
  have hcontr (F) : formSeminorm (upperReflectionForm hS ν) (T F) ≤
      formSeminorm (upperReflectionForm hS ν) F := Real.sqrt_le_sqrt (by
    refine re_form_apply_le_of_symm (upperReflectionForm hS ν) T hsym
      hform.1.norm_sq_le_diagonal (fun x => (Complex.le_def.mp (hform.1.nonneg x)).1) F (observableSupNorm F.1 ^ 2) fun n => ?_
    exact (hform.2 (T^[n] F)).trans_eq (congrArg (· ^ 2) (congrFun (hnormiter n) F)))
  obtain ⟨B, hBc, hBn⟩ := exists_bddOp_of_seminorm_le hform.1 T hcontr
  have hcarB : TransportsClassesBy hS ν h B := fun F => ⟨T F, rfl, hBc F⟩
  have hspecT : TransportsClassesBy hS ν h (stepOperator hS ν h) := Classical.epsilon_spec ⟨B, hcarB⟩
  have hTB : stepOperator hS ν h = B := eq_of_transports hd hspecT hcarB
  have htransport (F : upperObservables (a : ℝ) S) : B (mirrorClass hS ν F) = mirrorClass hS ν (T F) := hBc F
  obtain ⟨hsa, h0, h1⟩ := symm_nonneg_le_one_of_denseRange hd B hBn
    (fun F F' => by simpa only [htransport, hinner] using hsym F F')
    (fun F => by simpa only [htransport, hinner] using hpos F)
  have hunit (v : LatticePoint (a : ℝ)) (hv : euclidDot S.normal (v : Point) = 0)
    (hinvv : IsSymmetricUnder ν (shift v)) : (TransportsClassesBy hS ν v (vectorUnitary hS ν v) ∧
    IsUnitaryMap (vectorUnitary hS ν v : MirrorHilbertSpace hS ν →ₗ[ℂ] MirrorHilbertSpace hS ν)) ∧
    TransportsClassesBy hS ν (-v) (opInv (vectorUnitary hS ν v)) := by
    have hv' : euclidDot S.normal ((-v : LatticePoint (a : ℝ)) : Point) = 0 := by
      exact (dotProduct_neg S.normal (v : Point)).trans ((congrArg Neg.neg hv).trans neg_zero)
    set W := shiftLinear S v (hmove v S rfl (le_add_of_nonneg_right hv.ge)) with hWdef
    set W' := shiftLinear S (-v) (hmove (-v) S rfl (le_add_of_nonneg_right hv'.ge)) with hW'def
    have hcommv : (shift v).comp (reflectSymmetry hS) = (reflectSymmetry hS).comp (shift v) := by
      refine latticeSymmetry_eq_of_toFun (funext fun x => ?_)
      change S.reflect x + (v : Point) = S.reflect (x + (v : Point)); rw [hrefl, hfix _ hv]
    have hkeepform (F) : upperReflectionForm hS ν (W F) (W F) = upperReflectionForm hS ν F F :=
      integral_conj_mul_actOn hinvv hcommv (isBoundedObservable_of_mem_local F.2) (isBoundedObservable_of_mem_local F.2)
    have hiso (F) : formSeminorm (upperReflectionForm hS ν) (W F) = formSeminorm (upperReflectionForm hS ν) F := by
      rw [formSeminorm, formSeminorm, hkeepform]
    have hright (F) : W (W' F) = F := by
      apply Subtype.ext; change (shift v).actOn ((shift (-v)).actOn F.1) = F.1
      rw [← actOn_shift_add, add_neg_cancel, actOn_shift_zero]
    obtain ⟨V, hVc, hVu⟩ := exists_unitary_of_seminorm_eq hform.1 W W' hiso hright
    have hcarV : TransportsClassesBy hS ν v V := fun F => ⟨W F, rfl, hVc F⟩
    have hspec := Classical.epsilon_spec (p := fun U : BddOp (MirrorHilbertSpace hS ν) =>
      TransportsClassesBy hS ν v U ∧
        IsUnitaryMap (U : MirrorHilbertSpace hS ν →ₗ[ℂ] MirrorHilbertSpace hS ν)) ⟨V, hcarV, hVu⟩
    have he : vectorUnitary hS ν v = V := eq_of_transports hd hspec.1 hcarV
    refine he.symm ▸ ⟨⟨hcarV, hVu⟩, fun F => ⟨W' F, rfl, ?_⟩⟩
    have h₁ := (hVc (W' F)).trans (congrArg (mirrorClass hS ν) (hright F))
    exact h₁ ▸ DFunLike.congr_fun (isTwoSidedInverse_opInv hVu).2 _
  have hcarV (i) : TransportsClassesBy hS ν (w i) (vectorUnitary hS ν (w i)) := (hunit (w i) (hdotw i) (hinvw i)).1.1
  refine ⟨hTB.symm ▸ hsa, hTB.symm ▸ h0, hTB.symm ▸ h1,
    fun i => (hunit (w i) (hdotw i) (hinvw i)).1.2, ?_, ?_, hd, ?_⟩
  · refine fun i => eq_of_transports hd (transports_mul hspecT (hcarV i)) ?_
    rw [add_comm]; exact transports_mul (hcarV i) hspecT
  · refine @fun i j => eq_of_transports hd (transports_mul (hcarV i) (hcarV j)) ?_
    rw [add_comm]; exact transports_mul (hcarV j) (hcarV i)
  · intro F F' i n y
    obtain ⟨F'', e, b⟩ := transports_mul (transports_pow hspecT n)
      (transports_zpowOp (hcarV i) (hunit (w i) (hdotw i) (hinvw i)).2 y) F'
    rw [b, hinner]; change ∫ U, conjFun ((reflectSymmetry hS).actOn F.1) U * F''.1 U ∂ν = _
    rw [e]
end LatticeConventions.MirrorReconstructionProof
end YangMills.Construction
