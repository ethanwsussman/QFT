import YangMills.Response.RulesOfTheOrthogonalActionProof
import YangMills.Response.Schwinger.SharpNormOnFunctionsOfClassC1Proof
import YangMills.Response.Symmetry.InvariantTwoPointFunctionHasTopFrequencyZeroProof
import YangMills.Response.Schwinger.InvarianceOfTheMomentsAndReductionToTheTimePlaneProof
namespace YangMills.Construction.EuclideanFunctionals.OrthogonalInvariance
open scoped Matrix
open YangMills.Construction.RealPlane
theorem ofOrthogonalMatrix_rotateOrth (t : ℝ) : EuclidMotion.ofOrthogonalMatrix (rotateOrth t) = rotateMotion t := rfl
theorem ofOrthogonalMatrix_mul_transl (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (u : R4) :
    EuclidMotion.ofOrthogonalMatrix Q * EuclidMotion.transl u =
      EuclidMotion.transl (EuclidMotion.ofOrthogonalMatrix Q u) * EuclidMotion.ofOrthogonalMatrix Q :=
  EuclidMotion.ext_of_apply fun x => by
    simp only [EuclidMotion.mul_apply, EuclidMotion.transl_apply,
      EuclidMotion.ofOrthogonalMatrix_apply, Matrix.mulVec_add]
theorem actFn_mem_disjointComplexTuples (g : EuclidMotion) {n : ℕ} {h : Fin n → R4 → ℂ}
    (hh : h ∈ disjointComplexTuples n) : (fun l => g.actFn (h l)) ∈ disjointComplexTuples n := by
  refine ⟨fun l => MotionProofs.actFn_mem_C1c g (hh.1 l), fun k l hkl => ?_⟩
  show Disjoint (supp (g.actFn (h k))) (supp (g.actFn (h l)))
  rw [MotionProofs.supp_actFn, MotionProofs.supp_actFn]
  exact (Set.disjoint_image_iff g.toPerm.injective).2 (hh.2 hkl)
theorem actList_mem_sepN (g : EuclidMotion) {n : ℕ} {X : FnList} (h : X ∈ sepN n) : g.actList X ∈ sepN n := by
  exact ⟨(List.length_map (f := g.actFn)).trans h.1,
    isSeparatedList_of_mem_sepAll (MotionProofs.actList_mem_sepAll g h.2)⟩
theorem translationCompat (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (f : R4 → ℂ) (u : R4) :
    (EuclidMotion.ofOrthogonalMatrix Q).actFn ((EuclidMotion.transl u).actFn f) = (EuclidMotion.transl
    (EuclidMotion.ofOrthogonalMatrix Q u)).actFn ((EuclidMotion.ofOrthogonalMatrix Q).actFn f) := by
  rw [← MotionProofs.actFn_mul, ← MotionProofs.actFn_mul, ofOrthogonalMatrix_mul_transl]
theorem plateRotation (t : ℝ) (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (hα : α ∈ complexProfiles) :
    (rotateMotion t).actFn (RealPlane.productFunction α φ) = RealPlane.productFunction
    (α ∘ RealPlane.rotate (-t)) φ ∧ α ∘ RealPlane.rotate (-t) ∈ RealPlane.complexProfiles ∧
    tsupport (α ∘ RealPlane.rotate (-t)) = RealPlane.rotate t '' tsupport α := by
  refine ⟨ProductMotions.rotate_product α φ t, ProductMotions.comp_mem_complexProfiles hα
    (rotateIsometry (-t)).toHomeomorph (ProductMotions.contDiff_rotate (-t)), ?_⟩
  exact (tsupport_comp_eq_preimage α (rotateIsometry t).toHomeomorph.symm).trans
    ((rotateIsometry t).toHomeomorph.image_eq_preimage_symm _).symm
end YangMills.Construction.EuclideanFunctionals.OrthogonalInvariance

noncomputable section
namespace YangMills.Construction.EuclideanFunctionals
open Matrix
namespace OrthogonalClosure
open OrthogonalInvariance
open EuclideanAnalysis.GivensGeneration (givensMatrix orthogonal_induction)
def Stabilizes (S : ConnFamily) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ f ∈ disjointComplexTuples n,
    centeredFnFree S ((EuclidMotion.ofOrthogonalMatrix Q).actFree (complexTuple f)) = centeredFnFree S (complexTuple f)
theorem Stabilizes.cancel {S : ConnFamily} {Q : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hQ : Stabilizes S Q) (Q' : Matrix.orthogonalGroup (Fin 4) ℝ) : Stabilizes S (Q * Q') ↔ Stabilizes S Q' := by
  refine forall_congr' fun n => forall_congr' fun hn => forall_congr' fun f => forall_congr' fun hf => ?_
  have h₁ := actFn_mem_disjointComplexTuples (EuclidMotion.ofOrthogonalMatrix Q') hf
  have h₂ := TupleRules.actFree_complexTuple (EuclidMotion.ofOrthogonalMatrix Q') f
  rw [map_mul EuclidMotion.ofOrthogonalMatrix, MotionProofs.actFree_mul, h₂, hQ n hn _ h₁, ← h₂]
open PeriodicLattice.SignedFrame (toMatrix)
open InfiniteLattice (signedPermOrth)
theorem stabilizes_signedPerm {S : ConnFamily} (hW : MomentSymmetry.MotionInvariant S)
    (w : PeriodicLattice.SignedFrame) : Stabilizes S (signedPermOrth w) := fun n _ f _ =>
  (hW _).2 (ofSignedFrame w) ⟨w, rfl⟩
theorem signedPerm_mul_mul_signedPerm (π : Equiv.Perm (Fin 4)) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    toMatrix (π, fun _ => 1) * B * toMatrix (π⁻¹, fun _ => 1) = B.submatrix π π := by
  ext μ ν; simp [toMatrix, Matrix.mul_apply, Equiv.eq_symm_apply]
/-- Signed permutations account for diagonal signs and move the model rotation
to either coordinate of a Givens step. -/
theorem stabilizes_all {S : ConnFamily} (hW : MomentSymmetry.MotionInvariant S)
    (hrot : ∀ t : ℝ, Stabilizes S (rotateOrth t)) (Q : orthogonalGroup (Fin 4) ℝ) : Stabilizes S Q := by
  classical
  refine orthogonal_induction (Stabilizes S) (@fun M hdiag hsq => ?_) (@fun i j hij t => ?_) Q
  · let s : Fin 4 → ℤˣ := fun i => if M.1 i i = 1 then 1 else -1
    have he : M = signedPermOrth (1,s) := by
      apply Subtype.ext; ext i j
      change M.1 i j = toMatrix (1,s) i j; by_cases h : i = j
      · subst j
        rcases sq_eq_one_iff.mp (hsq i) with e | e <;> norm_num [toMatrix,s,e]
      · simp [toMatrix, Ne.symm h, hdiag j i h]
    exact he.symm ▸ stabilizes_signedPerm hW _
  · obtain ⟨π, hπj, hπi⟩ := MulAction.is_two_pretransitive_iff.mp
      (Equiv.Perm.isMultiplyPretransitive (Fin 4) 2) hij.symm (by decide : (3 : Fin 4) ≠ 0)
    let G := signedPermOrth (π, fun _ => 1) * rotateOrth t * signedPermOrth (π⁻¹, fun _ => 1)
    have hleft := ((stabilizes_signedPerm hW (π, fun _ => 1)).cancel _).mpr (hrot t)
    have hG : Stabilizes S G := (hleft.cancel _).mpr (stabilizes_signedPerm hW _)
    refine ⟨G, ?_, ?_⟩
    · change toMatrix (π, fun _ => 1) * givensMatrix 0 3 (Real.cos t) (Real.sin t) * toMatrix (π⁻¹, fun _ => 1) = _
      rw [signedPerm_mul_mul_signedPerm, ← hπi, ← hπj]
      ext μ ν; simp [givensMatrix, Matrix.single_apply, Matrix.one_apply]
    · exact fun M => (hG.cancel M).mp
end OrthogonalClosure
open OrthogonalClosure OrthogonalInvariance in
theorem FullOrthogonalInvariance.holds_of_parts
    (hinv : MomentSymmetry.ReductionHolds) (hpass : RotationFromProducts.InvariantOnComplexTuples) :
    FullOrthogonalInvariance.Holds := fun m S d hm n hn R => by
  have hrot (t : ℝ) : Stabilizes S (rotateOrth t) := fun k hk f hf => by
    simpa only [TupleRules.actFree_complexTuple, ofOrthogonalMatrix_rotateOrth] using! hpass m S d hm k hk t f hf
  have hG := stabilizes_all ((hinv m S d.base.sigma).2) hrot
  -- Recover real moments on separated tuples, then invert the partition expansion.
  suffices h : InvarianceComparison.FixesConnAt S (EuclidMotion.ofOrthogonalMatrix R) n by
    intro X hX
    simpa only [ReflectionPositivity.AxisMirror.Ambient.ConnectedFamily.evalAt, dif_pos hn] using h X hX
  refine InvarianceComparison.fixesConn_of_centered_ge_two S (EuclidMotion.ofOrthogonalMatrix R)
    (fun _ _ h => actList_mem_sepN _ h) ?_ n
  intro k hk Y hY; have hYs : Y ∈ sepAll := hY.2
  have hlen : Y.length = k := hY.1
  have heq := hG R Y.length (by omega) (complexify Y) (complexify_mem hYs)
  rw [complexTuple_complexify, MotionProofs.actFree_toFree _ hYs,
    TensorComponents.centeredFnFree_toFree, TensorComponents.centeredFnFree_toFree] at heq
  exact Complex.ofReal_injective heq
end YangMills.Construction.EuclideanFunctionals

namespace YangMills.Construction.EuclideanFunctionals.RotationFromProductsProof
open YangMills.Construction.TestFunctions YangMills.Construction.RealPlane YangMills.Construction.ForwardTube MeasureTheory
abbrev sigmaAt (S : ConnFamily) {n : ℕ} (h : Fin n → R4 → ℂ) : ℂ := centeredFnFree S (complexTuple h)
theorem sigmaAt_products_rotate
    (hsing : HarmonicDensity.Holds) {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ}
    (hq : 1 ≤ q) (htop : maxFrequency S d.angle (q + 1) = 0)
    (y : Fin (q + 1) → RealPlane) (hy : y ∈ orderedRealTuples q) :
    ∃ ε > 0, ∀ (t : ℝ) (α : Fin (q + 1) → RealPlane → ℂ), (∀ i, α i ∈ complexProfiles) → (∀ i, α i ≠ 0) →
      (∀ i z, z ∈ tsupport (α i) → ‖z - y i‖ < ε ∧ ‖rotate t z - y i‖ < ε) → ∀ φ : Fin (q + 1) → realLabels,
    sigmaAt S (fun l => (rotateMotion t).actFn (productFunction (α l) (φ l))) =
      sigmaAt S (fun l => productFunction (α l) (φ l)) := by
  obtain ⟨near, expansion⟩ := hsing m S d q hq htop
  obtain ⟨δ, hd, hδ⟩ := near y hy; refine ⟨δ, hd, fun t α hα hne hs φ => ?_⟩
  have hR := fun l => OrthogonalInvariance.plateRotation t (α l) (φ l) (hα l)
  have e0 : (fun l => (rotateMotion t).actFn (productFunction (α l) (φ l))) =
      fun l => productFunction (α l ∘ RealPlane.rotate (-t)) (φ l) := funext fun l => (hR l).1
  rw [e0]
  have hne' (i) : α i ∘ RealPlane.rotate (-t) ≠ 0 := (rotateIsometry (-t)).surjective.injective_comp_right.ne (hne i)
  have e1 := hδ φ _ (fun l => (hR l).2.1) hne' (by
    intro i z hz; rw [(hR i).2.2] at hz; obtain ⟨w, hw, rfl⟩ := hz
    exact (hs i w hw).2)
  obtain ⟨hdis, e2⟩ := hδ φ _ hα hne (fun i z h => (hs i z h).1)
  change centeredFnAtProducts S _ φ = centeredFnAtProducts S α φ
  rw [e1.2, e2, HarmonicDensity.profileIntegral_rotate]
  exact HarmonicDensity.profileIntegral_congr fun y hy =>
    expansion φ y (HarmonicDensity.pi_tsupport_subset_injective hdis hy) t
def rotationDefect (S : ConnFamily) (Q : EuclidMotion) {n : ℕ} (h : Fin n → R4 → ℂ) : ℂ :=
  sigmaAt S (fun l => Q.actFn (h l)) - sigmaAt S h
open HarmonicDensity (blockVec separateByCuts shiftedPart shiftedPart_extension)
end YangMills.Construction.EuclideanFunctionals.RotationFromProductsProof

/-! Translates of a single unit-mass radial product stay in the class of
plate functions. Integrating their translates against the entries gives
the approximating convolution for an arbitrary separated tuple. -/
namespace YangMills.Construction.EuclideanFunctionals.RotationPulse
open YangMills.Construction.TestFunctions YangMills.Construction.RealPlane YangMills.Construction.ForwardTube MeasureTheory Filter Metric Topology
open scoped Pointwise Convolution
open RotationFromProductsProof InsertionForm Smearing RadialMollifiers
def pulse (r : ℝ) (x : R4) := normalizedBump r (planeComponent x) * normalizedBump r (orthogonalComponent x)
def test (r : ℝ) (x : R4) := (pulse r x : ℂ)

theorem pulse_norm {r : ℝ} (hr : 0 < r) : ∫ x, pulse r x = 1 := by
  have e := integral_map (μ := (volume : Measure R4))
    MotionMulRules.measurePreserving_components.measurable.aemeasurable
    (f := fun p : RealPlane × RealPlane => normalizedBump r p.1 * normalizedBump r p.2)
    (((normalizedBump_contDiff r).continuous.comp continuous_fst).mul
      ((normalizedBump_contDiff r).continuous.comp continuous_snd)).aestronglyMeasurable
  rw [MotionMulRules.measurePreserving_components.map_eq, integral_prod_mul, normalizedBump_integral hr, mul_one] at e
  exact e.symm

theorem pulse_support {r : ℝ} (hr : 0 < r) : Function.support (pulse r) ⊆ ball 0 r := fun {x} hx => by
  have h := mul_ne_zero_iff.1 hx
  have hb (a : RealPlane) (ha : normalizedBump r a ≠ 0) : ‖a‖ < r := by
    have hmem := normalizedBump_tsupport_subset hr (subset_tsupport (normalizedBump r) (show a ∈ Function.support (normalizedBump r) from ha))
    exact (show ‖a‖ ≤ r / 2 by simpa using hmem).trans_lt (half_lt_self hr)
  have h₁ i := (PiLp.norm_apply_le (planeComponent x) i).trans_lt (hb _ h.1)
  have h₂ i := (PiLp.norm_apply_le (orthogonalComponent x) i).trans_lt (hb _ h.2)
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]; intro i
  fin_cases i
  · exact h₁ 1
  · exact h₂ 0
  · exact h₂ 1
  · exact h₁ 0

theorem pulse_smooth (r : ℝ) : ContDiff ℝ 1 (pulse r) := by
  have h : ContDiff ℝ 1 (normalizedBump r) := (normalizedBump_contDiff r).of_le (by simp)
  exact (h.comp planeComponentCLM.contDiff).mul (h.comp orthogonalComponentCLM.contDiff)

theorem test_support {r : ℝ} (hr : 0 < r) : tsupport (test r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun x hx => ball_subset_closedBall (pulse_support hr ?_)) isClosed_closedBall
  exact fun h => hx (by simp [test,h])

theorem test_mem {r : ℝ} (hr : 0 < r) : test r ∈ C1c ℂ :=
  (Moments.mem_C1c_iff_contDiff _).2 ⟨Complex.ofRealCLM.contDiff.comp (pulse_smooth r),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (test_support hr)⟩

variable {n : ℕ} {m : SharpScale} {S : ConnFamily}
def wave (r : ℝ) (x : R4) := (EuclidMotion.transl x).actFn (test r)
def smearedValue (S : ConnFamily) (f : Fin n → R4 → ℂ) (r : ℝ) : ℂ :=
  ∫ y : Fin n → R4, (∏ i, f i (y i)) * Moments.momentAt S (fun i => wave r (y i))

theorem supp_compact {f : Fin n → R4 → ℂ} (hf : f ∈ disjointComplexTuples n) (i : Fin n) :
    IsCompact (supp (f i)) := (hf.1 i).2

theorem smear_limit (hb : Moments.MomentBoundsTheorem) (hs : TensorComponents.MomentMultilinearity)
    (σ : EuclidFunctionalWithRecon m S) (hn : 2 ≤ n) {f : Fin n → R4 → ℂ} (hf : f ∈ disjointComplexTuples n) :
    ∃ δ > 0, ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → (∀ j, r j ≤ δ) → Tendsto r atTop (𝓝 0) →
    (∀ j, ∀ y ∈ Set.univ.pi (fun i => supp (f i)), (fun i => wave (r j) (y i)) ∈ disjointComplexTuples n) ∧
    Tendsto (fun j => smearedValue S f (r j)) atTop (𝓝 (Moments.momentAt S f)) := by
  let e := ContinuousLinearMap.id ℝ R4
  have hc (i) := (Moments.mem_C1c_iff_contDiff _).1 (hf.1 i)
  obtain ⟨δ,hδ,hD⟩ := SeparatedTuplesR4.exists_disjoint_cthickenings (supp_compact hf) hf.2
  let K i := cthickening δ (supp (f i))
  have hF : Moments.EntriesSupportedIn K f := fun i => ⟨hf.1 i, self_subset_cthickening _⟩
  have hlim := hb m S σ n (by omega) K (fun i => (supp_compact hf i).cthickening) hD f hF
  refine ⟨δ, hδ, fun r hr hrδ hr₀ => ?_⟩
  have hsup (j i) : supp (test (r j)) + e '' tsupport (f i) ⊆ K i := by
    rintro _ ⟨x, hx, _, ⟨z,hz,rfl⟩, rfl⟩; refine mem_cthickening_of_dist_le _ z _ _ hz ?_
    change dist (x + z) z ≤ δ; rw [dist_eq_norm, add_sub_cancel_right]
    exact (show ‖x‖ ≤ r j by simpa using test_support (hr j) hx).trans (hrδ j)
  constructor
  · intro j y hy; have hw i := actFn_transl_mem_testsIn e (test_mem (hr j)) (hsup j i) (hy i (Set.mem_univ i))
    exact ⟨fun i => (hw i).1, fun i k h => (hD h).mono (hw i).2 (hw k).2⟩
  let g j i := Smearing.conv volume e (f i) (test (r j))
  have he (j) : Moments.momentAt S (g j) = smearedValue S f (r j) := integrate_moments volume e hD (hs S).1
      (hb m S σ n (by omega) K (fun i => (supp_compact hf i).cthickening) hD)
      (fun _ => test_mem (hr j)) (fun i => (hc i).1.continuous) (fun i => (hc i).2) (hsup j)
  simp_rw [← he]
  refine hlim g (fun j _ i => conv_mem_testsIn volume e (hc i).1.continuous
    (hc i).2 (test_mem (hr j)) (hsup j i)) fun i => ?_
  have hconv (j) : g j i = pulse (r j) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f i := funext fun x => by
    rw [convolution_lsmul_swap]
    simp [g, Smearing.conv, e, test, Complex.real_smul, mul_comm]
  have hl := tendstoUniformly_kernel_C1 (μ := volume) (k := fun j => pulse (r j)) hr₀ (fun j => pulse_support (hr j))
    (fun j x => mul_nonneg (normalizedBump_nonneg (hr j) _) (normalizedBump_nonneg (hr j) _))
    (fun j => pulse_norm (hr j)) (fun j => (pulse_smooth _).continuous.locallyIntegrable) (hc i).1 (hc i).2
  simp_rw [hconv]; exact ⟨hl.1, fun μ => hl.2 (Pi.single μ 1)⟩

def profile (r : ℝ) (u y : RealPlane) := normalizedBump r (y - u)

theorem profile_mem {r : ℝ} (hr : 0 < r) (u : RealPlane) : profile r u ∈ realLabels :=
  ⟨(show ContDiff ℝ 1 (normalizedBump r) from (normalizedBump_contDiff r).of_le (by simp)).comp
    (contDiff_id.sub contDiff_const),
    (show HasCompactSupport (normalizedBump r) from
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (normalizedBump_tsupport_subset hr)).comp_homeomorph
      (Homeomorph.subRight u)⟩

theorem wave_prod (r : ℝ) (x : R4) : wave r x =
    productFunction (fun y => profile r (planeComponent x) y) (profile r (orthogonalComponent x)) := by
  funext y
  simp [wave, EuclidMotion.actFn_transl, test, pulse, productFunction, profile,
    ← RadialMollifiers.planeComponentCLM_apply, ← RadialMollifiers.orthogonalComponentCLM_apply, map_sub]

theorem test_fixed (r t : ℝ) : (rotateMotion t).actFn (test r) = test r := by
  have hnorm (v : RealPlane) : ‖rotate (-t) v‖ = ‖v‖ := (rotateIsometry (-t)).norm_map v
  funext x
  simp only [EuclidMotion.actFn, ProductMotions.rotateMotion_inv, rotateMotion_apply, test, pulse,
    rotateFour, planeComponent_ofComponents, orthogonalComponent_ofComponents, normalizedBump, bumpProfile, hnorm]

theorem rotate_preserving (t : ℝ) : MeasurePreserving (rotateMotion t) volume volume := by
  rw [show (rotateMotion t : R4 → R4) = OrthogonalAction.matMap (OrthogonalInvariance.rotateOrth t)
    from funext (EuclidMotion.ofOrthogonalMatrix_apply _)]
  exact OrthogonalAction.Laws.measurePreserving_matMap _

/-- Vary the angle and the pulse radius together with the centres. This gives
one neighbourhood for both tuples, before and after the rotation. -/
private def LocalPulse (S : ConnFamily) (x : Fin n → R4) :=
  ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), x), 0 < p.1.2 → (fun i => wave p.1.2 (p.2 i)) ∈ disjointComplexTuples n →
    rotationDefect S (rotateMotion p.1.1) (fun i => wave p.1.2 (p.2 i)) = 0

/-- An open condition at each centre holds on small balls both before and
after a small motion. The radius and the centres may vary simultaneously. -/
private theorem near_centres {E : Type} [NormedAddCommGroup E] (x : Fin n → R4) (f : R4 → E)
    (hf : Continuous f) (U : ℝ → E → E) (hU : Continuous fun q : ℝ × E => U q.1 q.2) (h0 : ∀ z, U 0 z = z)
    (P : Fin n → E → Prop) (h : ∀ i, ∀ᶠ z in 𝓝 (f (x i)), P i z) : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), x),
    ∀ i z, ‖z - f (p.2 i)‖ ≤ p.1.2 → P i z ∧ P i (U p.1.1 z) := by
  refine eventually_all.mpr fun i => ?_; let b := ((0 : ℝ), f (x i))
  have ht : Tendsto (fun q : ℝ × E => U q.1 q.2) (𝓝 b) (𝓝 (f (x i))) := by
    simpa only [b, h0] using (hU.continuousAt (x := b)).tendsto
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_snd.continuousAt (x := b)).eventually (h i)).and (ht.eventually (h i)))
  let a := (((0 : ℝ), (0 : ℝ)), x)
  have hs : Continuous fun p : (ℝ × ℝ) × (Fin n → R4) => p.1.2 + dist (p.1.1, f (p.2 i)) b := by fun_prop
  have haε : a.1.2 + dist (a.1.1, f (a.2 i)) b < ε := by simpa [a, b] using hε
  filter_upwards [(hs.continuousAt (x := a)).tendsto.eventually_lt_const haε] with p hp z hz
  refine hball (y := (p.1.1, z)) ((dist_triangle _ (p.1.1, f (p.2 i)) _).trans_lt ((add_le_add ?_ le_rfl).trans_lt hp))
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]

private theorem pulse_base (hsing : HarmonicDensity.Holds)
    (a : PlaneDataWithAperture m S) (htop : ∀ k, 2 ≤ k → maxFrequency S a.angle k = 0)
    (hn : 2 ≤ n) (x : Fin n → R4) (hx : Function.Injective (fun i => x i 3)) : LocalPulse S x := by
  obtain ⟨q,rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ε,hε,H⟩ := sigmaAt_products_rotate hsing a (by omega) (htop _ hn)
    (fun i => planeComponent (x i)) (RotationRules.mem_orderedRealTuples_of_injective (.inl hx))
  have near := near_centres x planeComponent planeComponentCLM.continuous rotate ProductMotions.continuous_rotate ProductMotions.rotate_zero
    (fun i z => ‖z - planeComponent (x i)‖ < ε) fun i => by
      simpa only [mem_ball, dist_eq_norm] using (eventually_mem_set.mpr (ball_mem_nhds (planeComponent (x i)) hε))
  unfold LocalPulse; filter_upwards [near] with p hp hd _
  let d := p.1.2; let y := p.2
  let α (i) (z) : ℂ := profile d (planeComponent (y i)) z
  have ha (i) : α i ∈ complexProfiles :=
    ⟨Complex.ofRealCLM.contDiff.comp (profile_mem hd _).1, (profile_mem hd _).2.comp_left Complex.ofReal_zero⟩
  have hsu (i z) (hz : z ∈ tsupport (α i)) :
      ‖z - planeComponent (x i)‖ < ε ∧ ‖rotate p.1.1 z - planeComponent (x i)‖ < ε := by
    refine hp i z ?_
    have he : z ∈ tsupport (normalizedBump d ∘ Homeomorph.subRight (planeComponent (y i))) :=
      closure_mono (show Function.support (α i) ⊆ Function.support
        (normalizedBump d ∘ Homeomorph.subRight (planeComponent (y i))) from
        fun z hz h => hz (congrArg Complex.ofReal h |>.trans Complex.ofReal_zero)) hz
    rw [tsupport_comp_eq_preimage] at he
    suffices hu : ‖z - planeComponent (y i)‖ ≤ d / 2 from hu.trans (half_le_self hd.le)
    simpa using (show z - planeComponent (y i) ∈ closedBall 0 (d/2) from normalizedBump_tsupport_subset hd he)
  rw [show (fun i => wave d (y i)) = fun i => productFunction (α i) (profile d (orthogonalComponent (y i))) from
    funext fun i => wave_prod d (y i)]
  have hne (i) : α i ≠ 0 := by
    have hpos : 0 < normalizedBump d 0 := mul_pos (inv_pos.mpr (bumpProfile_integral_pos hd)) (bumpProfile_zero hd)
    exact fun h => hpos.ne' (by simpa [α, profile] using congrFun h (planeComponent (y i)))
  exact sub_eq_zero.mpr (H _ α ha hne hsu (fun i => ⟨_,profile_mem hd _⟩))

open HarmonicDensity (blockVec shiftedPart shiftedPart_extension)

/- A gap in coordinate μ is stable under small rotations and perturbations.
Translate one side of the gap in a tangential direction and continue back to zero. -/
private theorem move_cut (hslide : TangentialAnalyticity.Holds) (hinv : MomentSymmetry.ReductionHolds)
    (d : PlaneDataWithAperture m S) (x : Fin n → R4) (μ a : Fin 4) (htan : ∀ t, rotateMotion t
    (PeriodicLattice.coordVec a) μ = 0) (J : Finset (Fin n)) (i j : Fin n) (hi : i ∉ J) (hj : j ∈ J)
    (lo top : ℝ) (hgap : lo < top) (hlow : ∀ l, l ∉ J → x l μ ≤ lo) (hhigh : ∀ l, l ∈ J → top ≤ x l μ)
    (r₀ : ℝ) (hv : LocalPulse S (x + r₀ • blockVec J (PeriodicLattice.coordVec a))) : LocalPulse S x := by
  let c := (lo + top) / 2; let δ := (top - lo) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  let side := fun l t => (l ∉ J → t < c - δ) ∧ (l ∈ J → c + δ < t)
  have hside (l) : ∀ᶠ t in 𝓝 (x l μ), side l t := by
    by_cases h : l ∈ J
    · have hs : c + δ < x l μ := by unfold c δ; linarith [hhigh l h]
      filter_upwards [lt_mem_nhds hs] with t ht using ⟨fun hn => (hn h).elim, fun _ => ht⟩
    · have hs : x l μ < c - δ := by unfold c δ; linarith [hlow l h]
      filter_upwards [gt_mem_nhds hs] with t ht using ⟨fun _ => ht, fun hy => (h hy).elim⟩
  have hc : Continuous fun p : ℝ × R4 => rotateMotion p.1 p.2 := by
    simp_rw [rotateMotion_apply]; refine continuous_pi fun i => ?_
    fin_cases i <;>
      simp [rotateFour, ofComponents, RealPlane.rotate,
        planeComponent, orthogonalComponent] <;> fun_prop
  have near := near_centres x id continuous_id (fun t z => rotateMotion t z) hc
    (fun z => by rw [ProductMotions.rotateMotion_zero, EuclidMotion.one_apply])
    (fun l z => side l (z μ)) (fun l => (continuous_apply μ).continuousAt.eventually (hside l))
  let u := PeriodicLattice.coordVec a
  let z := (((0 : ℝ), (0 : ℝ)), x)
  have ht : Continuous fun p : ((ℝ × ℝ) × (Fin n → R4)) × ℝ => (p.1.1, p.1.2 + p.2 • blockVec J u) := by fun_prop
  unfold LocalPulse at hv ⊢
  have shifted := (ht.continuousAt (x := (z, r₀))).eventually hv; rw [nhds_prod_eq] at shifted
  filter_upwards [near, shifted.curry] with p hp hv hd hg
  let g := fun l => wave p.1.2 (p.2 l)
  let R := rotateMotion p.1.1; let rg := fun l => R.actFn (g l)
  have hp' (l) (w) (hw : w ∈ supp (g l)) : side l (w μ) ∧ side l (R w μ) := by
    rw [Moments.supp_eq_tsupport] at hw
    refine hp l w ?_; simpa using test_support hd ((Smearing.mem_supp_actFn_transl (p.2 l) (test p.1.2) w).mp hw)
  have hR (l) (w) (hw : w ∈ supp (rg l)) : side l (w μ) := by
    rw [show supp (rg l) = R '' supp (g l) from MotionProofs.supp_actFn R (g l)] at hw
    obtain ⟨v, hv, rfl⟩ := hw; exact (hp' l v hv).2
  have he : u μ = 0 := by simpa only [ProductMotions.rotateMotion_zero, EuclidMotion.one_apply] using htan 0
  have hsym := (hinv m S d.base.sigma).1
  obtain ⟨hwT, hGa⟩ := shiftedPart_extension d.base.sigma d.base.cone hsym hslide μ (c := c) hδ J hi hj hg
      (fun l hl w hw => (hp' l w hw).1.1 hl) (fun l hl w hw => (hp' l w hw).1.2 hl) u he
  obtain ⟨-, hGb⟩ := shiftedPart_extension d.base.sigma d.base.cone hsym hslide μ (c := c) hδ J hi hj
      (show rg ∈ disjointComplexTuples n from OrthogonalInvariance.actFn_mem_disjointComplexTuples R hg)
      (fun l hl w hw => (hR l w hw).1 hl) (fun l hl w hw => (hR l w hw).2 hl) (R u) (htan _)
  let w := shiftedPart J g u
  have hall : AnalyticOnNhd ℝ (fun s => rotationDefect S R (w s)) Set.univ := by
    refine (hGb.sub hGa).congr isOpen_univ fun s _ => ?_
    have eq : (fun l => R.actFn (w s l)) = shiftedPart J rg (R u) s := funext fun l => by
      have hQ := OrthogonalInvariance.ofOrthogonalMatrix_rotateOrth p.1.1
      have hsm : R (s • blockVec J u l) = s • blockVec J (R u) l := by
        simp only [R, ← hQ, EuclidMotion.ofOrthogonalMatrix_apply, Matrix.mulVec_smul, blockVec]
        split <;> simp
      have ht := OrthogonalInvariance.translationCompat (OrthogonalInvariance.rotateOrth p.1.1)
        (g l) (s • blockVec J u l)
      rw [hQ] at ht; exact ht.trans (congrArg (fun v => (EuclidMotion.transl v).actFn (rg l)) hsm)
    simp only [rotationDefect, eq, sigmaAt, Pi.sub_apply]; rfl
  have hw (s : ℝ) : w s = fun l => wave p.1.2 (p.2 l + s • blockVec J u l) := by
    funext l y; simp only [w, shiftedPart, g, wave, EuclidMotion.actFn_transl]
    congr 1; abel
  have hsmall : (fun s => rotationDefect S R (w s)) =ᶠ[𝓝 r₀] 0 := by
    filter_upwards [hv] with s hs
    have hm : w s ∈ disjointComplexTuples n := hwT s
    change rotationDefect S R (w s) = 0; rw [hw] at hm ⊢; exact hs hd hm
  have hfinal : w 0 = g := by simp only [hw, zero_smul, add_zero, g]
  have hz := hall.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hsmall (Set.mem_univ 0)
  change rotationDefect S R (w 0) = 0 at hz; rwa [hfinal] at hz

private theorem invariant_at (hs : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem)
    (d : PlaneDataWithAperture m S) (hn : 2 ≤ n) (t : ℝ) (f : Fin n → R4 → ℂ) (hf : f ∈ disjointComplexTuples n)
    (hV : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Set.univ.pi (fun i => supp (f i)), 0 < r → (fun i => wave r (x i)) ∈
    disjointComplexTuples n → rotationDefect S (rotateMotion t) (fun i => wave r (x i)) = 0) :
    sigmaAt S (fun i => (rotateMotion t).actFn (f i)) = sigmaAt S f := by
  let Q := OrthogonalInvariance.rotateOrth t
  have hQ := OrthogonalInvariance.ofOrthogonalMatrix_rotateOrth t
  let R := rotateMotion t; let g i := R.actFn (f i)
  obtain ⟨δ,hδ,hf'⟩ := smear_limit hb hs d.base.sigma hn hf
  obtain ⟨ε,hε,hg'⟩ := smear_limit hb hs d.base.sigma hn (OrthogonalInvariance.actFn_mem_disjointComplexTuples R hf)
  obtain ⟨r, -, hr, hr₀⟩ := exists_seq_strictAnti_tendsto' (lt_min hδ hε)
  have hrpos j := (hr j).1
  obtain ⟨hdis,h₁⟩ := hf' r hrpos (fun j => (hr j).2.le.trans (min_le_left _ _)) hr₀
  have h₂ := (hg' r hrpos (fun j => (hr j).2.le.trans (min_le_right _ _)) hr₀).2
  refine tendsto_nhds_unique_of_eventuallyEq h₂ h₁ ?_
  filter_upwards [hr₀.eventually hV] with j hj
  have hΦ : MeasurePreserving (fun y : Fin n → R4 => fun i => R (y i)) volume volume :=
    volume_preserving_pi fun _ => rotate_preserving t
  have hemb := (Homeomorph.piCongrRight (fun _ : Fin n => R.toHomeomorph)).measurableEmbedding
  dsimp only [smearedValue]; rw [← hΦ.integral_comp hemb]; apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have he (i) : g i (R (y i)) = f i (y i) := congrArg (f i) (R.inv_apply_apply _)
  have hw (i) : wave (r j) (R (y i)) = R.actFn (wave (r j) (y i)) := by
    have h := OrthogonalInvariance.translationCompat Q (test (r j)) (y i)
    rw [show EuclidMotion.ofOrthogonalMatrix Q = rotateMotion t from hQ, test_fixed (r j)] at h; exact h.symm
  change (∏ i, g i (R (y i))) * Moments.momentAt S (fun i => wave (r j) (R (y i))) =
    (∏ i, f i (y i)) * Moments.momentAt S (fun i => wave (r j) (y i))
  simp_rw [he, hw]; refine mul_eq_mul_left_iff.mpr (or_iff_not_imp_right.mpr fun h => ?_)
  have hy : y ∈ Set.univ.pi (fun i => supp (f i)) := fun i _ =>
    subset_tsupport (f i) (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  exact sub_eq_zero.mp (hj y hy (hrpos j) (hdis j y hy))

/-- First split coincidences along an axis fixed by the rotation. The cuts on
that axis then let us separate the time coordinates. -/
private theorem local_pulse (hsing : HarmonicDensity.Holds) (hslide : TangentialAnalyticity.Holds)
    (hinv : MomentSymmetry.ReductionHolds) (d : PlaneDataWithAperture m S) (htop : ∀ k, 2 ≤
    k → maxFrequency S d.angle k = 0) (hn : 2 ≤ n) (x : Fin n → R4) (hx : Function.Injective x) : LocalPulse S x := by
  refine HarmonicDensity.separateByCuts 1 (· ≠ 1) (LocalPulse S) (@fun y hy => ?_) ?_ x ?_
  · refine HarmonicDensity.separateByCuts 3 (· = 1) (LocalPulse S) ?_ ?_ y (fun i j _ h => hy (h 1 rfl))
    · exact fun z hz => pulse_base hsing d htop hn z hz
    · intro z μ hμ; subst μ
      exact move_cut hslide hinv d z 1 3 (fun t => by
        refine (congrFun (rotateMotion_apply t (PeriodicLattice.coordVec 3)) 1).trans ?_
        simp [rotateFour, ofComponents, orthogonalComponent, PeriodicLattice.coordVec])
  · exact @fun y μ hμ => move_cut hslide hinv d y μ 1 (fun t => by
      refine (congrFun (rotateMotion_apply t (PeriodicLattice.coordVec 1)) μ).trans ?_
      fin_cases μ <;> simp [rotateFour, ofComponents,
        RealPlane.rotate, planeComponent, orthogonalComponent, PeriodicLattice.coordVec] at hμ ⊢)
  · intro i j e h; apply hx; funext μ
    by_cases he : μ = 1
    · subst μ; exact e
    · exact h μ he

theorem invariantOnComplexTuples (hsing : HarmonicDensity.Holds) (hslide : TangentialAnalyticity.Holds)
    (hs : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem)
    (hinv : MomentSymmetry.ReductionHolds) :
    RotationFromProducts.InvariantOnComplexTuples := fun m S d htop n hn t f hf => by
  have small (g : Fin n → R4 → ℂ) (hg : g ∈ disjointComplexTuples n) :
      ∀ᶠ s in 𝓝 (0 : ℝ), sigmaAt S (fun i => (rotateMotion s).actFn (g i)) = sigmaAt S g := by
    let K : Set (Fin n → R4) := Set.univ.pi (fun i => supp (g i))
    have hK : IsCompact K := isCompact_univ_pi (supp_compact hg)
    have hV : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ y ∈ K, 0 < p.2 → (fun i => wave p.2 (y i)) ∈ disjointComplexTuples n →
        rotationDefect S (rotateMotion p.1) (fun i => wave p.2 (y i)) = 0 := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => local_pulse hsing hslide hinv d htop hn x ?_
      exact fun ⦃i j⦄ h => by
        by_contra hne; exact Set.disjoint_left.mp (hg.2 hne) (hx i (Set.mem_univ i)) (h ▸ hx j (Set.mem_univ j))
    rw [nhds_prod_eq] at hV; exact hV.curry.mono fun s h => invariant_at hs hb d hn s g hg h
  let F := fun s => sigmaAt S (fun i => (rotateMotion s).actFn (f i))
  have hc : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).mpr fun s => by
    have h := small _ (OrthogonalInvariance.actFn_mem_disjointComplexTuples (rotateMotion s) hf)
    have hl : Tendsto (fun u => u - s) (𝓝 s) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 s)).sub (tendsto_const_nhds (x := s))
    filter_upwards [hl.eventually h] with u hu
    simpa only [F, ← MotionProofs.actFn_mul, ← ProductMotions.rotateMotion_add, sub_add_cancel] using hu
  simpa only [F, ProductMotions.rotateMotion_zero, MotionProofs.actFn_one] using hc.apply_eq_of_preconnectedSpace t 0

end YangMills.Construction.EuclideanFunctionals.RotationPulse

namespace YangMills.Construction.EuclideanFunctionals.TangentialAnalyticity
open SpectralPoint
open MotionMulRules (freeConj_mem_finCombIn finCombIn_mono)
theorem transl_mul_transl (a b : R4) : EuclidMotion.transl a * EuclidMotion.transl b = EuclidMotion.transl (a + b) :=
  EuclidMotion.ext_of_apply fun x => by
    rw [EuclidMotion.mul_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply, EuclidMotion.transl_apply]
    abel
/-- Lower the upper vector by δ so that the affine line lies in the open cone. -/
theorem shift_extension {m : SharpScale} {S : ConnFamily}
    (σ : EuclidFunctionalWithRecon m S) (hcone : σ.ConeCondition) {δ : ℝ} (hδ : 0 < δ)
    {A B : FreeSep} (hA : A ∈ finCombIn {x | x 3 < -δ}) (hB : B ∈ finCombIn {x | δ < x 3})
    (v : R4) (hv : v 3 = 0) : AnalyticOnNhd ℝ
      (fun r : ℝ => centeredFnFree S (freeMul A ((EuclidMotion.transl (r • v)).actFree B))) Set.univ := by
  let F := timeFlip.actFree (freeConj A)
  have hF : F ∈ finCombIn upperHalf := by
    refine finCombIn_mono ?_ (MotionProofs.actFree_mem_finCombIn timeFlip (freeConj_mem_finCombIn hA))
    rintro _ ⟨x, hx, rfl⟩; change 0 < timeFlip x 3
    rw [(spatialProj_timeFlip x).2]; linarith only [show x 3 < -δ from hx, hδ]
  have hFF : timeFlip.actFree (freeConj F) = A := by
    unfold F
    rw [MotionProofs.freeConj_actFree, ← MotionProofs.actFree_mul, MotionProofs.timeFlip_mul_self, one_actFree]
    ext X; simp [freeConj]
  let a := δ • timeVec
  have ha : a 3 = δ := by simp [a, PeriodicLattice.coordVec]
  let D := (EuclidMotion.transl (-a)).actFree B
  have hD : D ∈ finCombIn upperHalf := by
    simpa only [D,a,pullDown,neg_smul] using OneInsertionOperator.pullDown_mem δ hB
  let φ := σ.recon.cls ⟨F, hF⟩; let ψ := σ.recon.cls ⟨D, hD⟩
  let line := fun z : ℂ => ofRealPoint a + z • ofRealPoint v
  let G := fun z : ℂ => inner ℂ φ (σ.coneOp (line z) ψ)
  have hoLine : IsOpen {z | 0 < coneMargin (line z)} := by
    apply isOpen_lt continuous_const; unfold coneMargin spatialComplex line; fun_prop
  have hOp : DifferentiableOn ℂ (fun z => σ.coneOp (line z)) {z | 0 < coneMargin (line z)} :=
    fun z hz => ((hcone.diff _ hz).comp z
      (show DifferentiableAt ℂ line z by unfold line; fun_prop)).differentiableWithinAt
  have hdLine : DifferentiableOn ℂ G {z | 0 < coneMargin (line z)} :=
    (innerSL ℂ φ).differentiable.comp_differentiableOn (hOp.clm_apply (differentiableOn_const ψ))
  have hana : AnalyticOnNhd ℝ (fun r : ℝ => G r) Set.univ := by
    intro r _
    have hr : 0 < coneMargin (line r) := by simpa [coneMargin, spatialComplex, line, ofRealPoint, ha, hv] using hδ
    exact (hdLine.analyticOnNhd hoLine _ hr).restrictScalars.comp (Complex.ofRealCLM.analyticAt r)
  refine hana.congr isOpen_univ (@fun r _ => ?_)
  have hline : line r = ofRealPoint (a + r • v) := funext fun i => by simp [line, ofRealPoint]
  have hr : 0 ≤ (a + r • v) 3 := by simp [ha, hv, hδ.le]
  have hmove : (EuclidMotion.transl (a + r • v)).actFree D = (EuclidMotion.transl (r • v)).actFree B := by
    unfold D; rw [← MotionProofs.actFree_mul, transl_mul_transl, add_comm a, add_neg_cancel_right]
  have hupper : (EuclidMotion.transl (r • v)).actFree B ∈ finCombIn upperHalf := by
    exact finCombIn_mono (fun x hx => hδ.trans (by simpa [hv] using hx))
      (MotionMulRules.shiftFree_mem_above (r • v) δ hB)
  have htranslate := σ.coneOp_cls _ hr ⟨D, hD⟩
  change σ.coneOp _ ψ = readClass _ ((EuclidMotion.transl (a + r • v)).actFree D) at htranslate
  rw [hmove, readClass, dif_pos hupper] at htranslate
  change inner ℂ (σ.recon.cls ⟨F, hF⟩) (σ.coneOp (line r) ψ) = _
  rw [hline, htranslate, σ.recon.inner_cls ⟨F, hF⟩ ⟨_, hupper⟩, osForm]
  change centeredFnFree S (freeMul (timeFlip.actFree (freeConj F)) _) = _; rw [hFF]
theorem holds (hInv : MomentSymmetry.ReductionHolds) : Holds := by
  intro m S σ hcone μ c δ hδ p p' hp hp' a ha b hb hAs hBs u hu
  have hsets : Disjoint {x : R4 | x μ < c - δ} {x : R4 | c + δ < x μ} :=
    Set.disjoint_left.2 fun x h1 h2 => by
      change x μ < c - δ at h1
      change c + δ < x μ at h2; linarith only [h1, h2, hδ]
  have hmove (r : ℝ) (k : Fin p') : supp ((EuclidMotion.transl (r • u)).actFn (b k)) ⊆ {x | c + δ < x μ} := by
    rw [MotionProofs.supp_actFn]; rintro _ ⟨x, hx, rfl⟩
    change c + δ < EuclidMotion.transl (r • u) x μ
    rw [EuclidMotion.transl_apply]; simpa [hu] using (hBs k hx : c + δ < x μ)

  let tA := complexTuple a; let tB := complexTuple b
  let M := fun r : ℝ => (EuclidMotion.transl (r • u)).actFree tB
  let w := ofSignedFrame (Equiv.swap μ 3, fun _ => 1)
  have hw (x : R4) (i : Fin 4) : w x i = x (Equiv.swap μ 3 i) := by
    refine (congrFun (ofSignedFrame_apply (Equiv.swap μ 3, fun _ => 1) x) i).trans ?_
    simp [PeriodicLattice.SignedFrame.actOnVector]
  have hwc (x : R4) : w x 3 = x μ := by rw [hw, Equiv.swap_apply_right]
  -- One affine motion takes the chosen cut to the time mirror.
  let U := EuclidMotion.transl ((-c) • timeVec) * w
  have hU (x : R4) : U x 3 = x μ - c := by
    unfold U
    rw [EuclidMotion.mul_apply, EuclidMotion.transl_apply, Pi.add_apply, hwc,
      MotionMulRules.smul_timeVec_time, sub_eq_add_neg]
  have hI (F : FreeSep) : centeredFnFree S (U.actFree F) = centeredFnFree S F := by
    have hi := (hInv m S σ).2; unfold U
    rw [MotionProofs.actFree_mul, (hi _).1, (hi F).2 w ⟨(Equiv.swap μ 3, fun _ => 1), rfl⟩]
  have hAin := TupleRules.complexTuple_mem_finCombIn ((mem_disjointComplexTuples_iff hp a).1 ha) hAs
  have hBin := TupleRules.complexTuple_mem_finCombIn ((mem_disjointComplexTuples_iff hp' b).1 hb) hBs
  have hA (r : ℝ) : shiftedComponents a b u r ∈ disjointComplexTuples (p + p') :=
    OrthogonalInvariance.append_mem_disjointComplexTuples ha (OrthogonalInvariance.actFn_mem_disjointComplexTuples
    (EuclidMotion.transl (r • u)) hb) fun l k => hsets.mono (hAs l) (hmove r k)
  have hA' : U.actFree tA ∈ finCombIn {x | x 3 < -δ} := by
    refine finCombIn_mono ?_ (MotionProofs.actFree_mem_finCombIn U hAin)
    rintro _ ⟨x, hx, rfl⟩; change U x 3 < -δ
    rw [hU]; linarith only [show x μ < c - δ from hx]
  have hB' : U.actFree tB ∈ finCombIn {x | δ < x 3} := by
    refine finCombIn_mono ?_ (MotionProofs.actFree_mem_finCombIn U hBin)
    rintro _ ⟨x, hx, rfl⟩; change δ < U x 3
    rw [hU]; linarith only [show c + δ < x μ from hx]
  refine ⟨hA, (shift_extension σ hcone hδ hA' hB' (w u) (by rw [hwc, hu])).congr isOpen_univ fun r _ => ?_⟩
  have hconcat : freeMul tA (M r) = complexTuple (shiftedComponents a b u r) := by
    unfold M tB tA
    rw [TupleRules.actFree_complexTuple, TupleConcat.freeMul_complexTuple] <;> rfl
  have hcomm : U * EuclidMotion.transl (r • u) = EuclidMotion.transl (r • w u) * U := by
    have hvec : r • w u = w (r • u) := funext fun i => by rw [Pi.smul_apply, hw, hw, Pi.smul_apply]
    unfold U; rw [hvec]; unfold w ofSignedFrame
    rw [mul_assoc, OrthogonalInvariance.ofOrthogonalMatrix_mul_transl,
      ← mul_assoc, transl_mul_transl, add_comm, ← transl_mul_transl, mul_assoc]
  rw [← hconcat, ← hI (freeMul tA (M r)), TupleRules.actFree_freeMul]
  simp only [M, ← MotionProofs.actFree_mul, hcomm]
end YangMills.Construction.EuclideanFunctionals.TangentialAnalyticity
end
