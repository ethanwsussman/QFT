import YangMills.Lattice.Coordinates.GaugeConfigurations  import YangMills.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts
section  open Filter Set  open scoped Topology  noncomputable section  namespace YangMills.Construction.Coordinates
abbrev ComplexCoordinates (N : ℕ) : Type := Fin N → ℂ
namespace ComplexCoordinates
def stdBasisVector {N : ℕ} (j : Fin N) : ComplexCoordinates N := Pi.single j 1
def IsHolomorphicIn {N N' : ℕ} (O : Set (ComplexCoordinates N)) (f : ComplexCoordinates N → ComplexCoordinates N') : Prop := IsOpen O ∧ ContinuousOn f O ∧ ∀ a ∈ O, ∀ j : Fin N, ∀ᶠ ζ in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun ζ : ℂ => f (a + ζ • stdBasisVector j)) ζ
theorem IsHolomorphicIn.of_differentiableOn {N N' : ℕ} {O : Set (ComplexCoordinates N)} {f : ComplexCoordinates N → ComplexCoordinates N'} (hO : IsOpen O) (h : DifferentiableOn ℂ f O) : ComplexCoordinates.IsHolomorphicIn O f := ⟨hO, h.continuousOn, fun a ha j => by
  have hline : Continuous fun ζ : ℂ => a + ζ • stdBasisVector j := by fun_prop
  have hnear : ∀ᶠ ζ in 𝓝 (0 : ℂ), a + ζ • stdBasisVector j ∈ O := hline.continuousAt.eventually_mem (hO.mem_nhds (by simpa using ha))
  filter_upwards [hnear] with ζ hζ
  have hd : DifferentiableAt ℂ (fun ζ : ℂ => a + ζ • stdBasisVector j) ζ := by fun_prop
  exact (h.differentiableAt (hO.mem_nhds hζ)).comp ζ hd⟩
def IsHolomorphicVia {E E' : Type} {N N' : ℕ} (e : E ≃ ComplexCoordinates N) (e' : E' ≃ ComplexCoordinates N') (O : Set E) (f : E → E') : Prop := IsHolomorphicIn (e '' O) (e' ∘ f ∘ e.symm)
end ComplexCoordinates  end YangMills.Construction.Coordinates  end  end  section  open Set  namespace YangMills.Construction  namespace Matrices.GroupLieProduct  variable {σ : Type}
noncomputable def Subspaces.AnalyticCalculus.scalarEquiv : ℂ ≃ Coordinates.ComplexCoordinates 1 := (Equiv.funUnique (Fin 1) ℂ).symm
noncomputable def hermitianTracelessFunctions (σ : Type) : Submodule ℝ (σ → ComplexMatrix2) := Submodule.pi univ fun _ => ComplexMatrix2.hermitianTraceless
end Matrices.GroupLieProduct  namespace OrientedField
/-- Read a field from the chosen orientation of a bond, inverting the reversed value when needed. -/ theorem recoverFromPositive {ι M : Type*} [Inv M] [One M] (opp : ι → ι) (positive : ι → Prop) (W : ι → M) {b : ι} {forward : Decidable (positive b)} {backward : Decidable (positive (opp b))} (hor : ¬ positive b → positive (opp b)) (hinv : (W (opp b))⁻¹ = W b) : dite (h := forward) (positive b) (fun _ => W b) (fun _ => dite (h := backward) (positive (opp b)) (fun _ => (W (opp b))⁻¹) (fun _ => 1)) = W b := by
  open Classical in exact if hp : positive b then (by rw [dif_pos hp]) else (by rwa [dif_neg hp, dif_pos (hor hp)])
end OrientedField  end YangMills.Construction  end  section  open Filter Set Metric MeasureTheory  open scoped ContDiff Topology Real NNReal ENNReal  open Asymptotics Topology  namespace YangMills.Construction.Coordinates.ComplexCoordinates.PowerSeriesHolomorphy  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Integrate a continuous function on a compact space along a continuous family of circles. The bound is the circumference times the uniform norm. -/ private theorem circleOperator {K : Type} [TopologicalSpace K] [CompactSpace K] (c : ℂ) {r : ℝ} (hr : 0 < r) (u : C(K × ↥(sphere c r), K)) : ∃ T : C(K, E) →L[ℂ] C(K, E), ∀ (g : C(K, E)) (x : K) (h : ℂ → E), (∀ t : ↥(sphere c r), g (u (x, t)) = h t) → T g x = ∮ t in C(c, r), h t := by
  classical
  let : Nonempty ↥(sphere c r) := (NormedSpace.sphere_nonempty.mpr hr.le).coe_sort
  -- Only the restriction of this extension to the circle enters the integral.
  let q := Function.invFun (Subtype.val : ↥(sphere c r) → ℂ); have hq (t : ↥(sphere c r)) : q t = t := Function.leftInverse_invFun Subtype.val_injective t
  let integral (g : C(↥(sphere c r), E)) : E := ∮ t in C(c, r), g (q t)
  have hi (g : C(↥(sphere c r), E)) : CircleIntegrable (fun t => g (q t)) c r := by apply ContinuousOn.circleIntegrable hr.le; rw [continuousOn_iff_continuous_domRestrict]; change Continuous (fun t : ↥(sphere c r) => g (q t.val)); simpa only [hq] using g.continuous
  let L : C(↥(sphere c r), E) →ₗ[ℂ] E := {
      toFun := integral, map_add' := fun g h => circleIntegral.integral_add (hi g) (hi h)
      map_smul' := fun a g => circleIntegral.integral_smul a (fun t => g (q t)) c r }
  let J := L.mkContinuous (2 * π * r) fun g => circleIntegral.norm_integral_le_of_norm_le_const (c := c) (f := fun t => g (q t)) hr.le
      (fun t _ => g.norm_coe_le_norm (q t))
  let T : C(K, E) →ₗ[ℂ] C(K, E) := {
      toFun := fun g => ⟨fun x => J ((g.comp u).curry x), J.continuous.comp (g.comp u).curry.continuous⟩
      map_add' := fun g h => ContinuousMap.ext fun x => J.map_add ((g.comp u).curry x) ((h.comp u).curry x)
      map_smul' := fun a g => ContinuousMap.ext fun x => J.map_smul a ((g.comp u).curry x) }
  refine ⟨T.mkContinuous _ (fun g => show ‖T g‖ ≤ 2 * π * r * ‖g‖ from (ContinuousMap.norm_le (T g) (by positivity)).mpr fun x => circleIntegral.norm_integral_le_of_norm_le_const (c := c) (f := fun t => g (u (x, q t))) hr.le fun t _ => g.norm_coe_le_norm (u (x, q t))), fun g x h he => ?_⟩; change (∮ t in C(c, r), g (u (x, q t))) = _; exact circleIntegral.integral_congr hr.le fun t ht => by rw [show q t = ⟨t, ht⟩ from hq ⟨t, ht⟩]; exact he ⟨t, ht⟩
/-- Multiplication by the Cauchy kernel is analytic in the evaluation point. All denominators are units in the algebra of continuous functions on the boundary. -/ private theorem kernelFamily {K : Type} [TopologicalSpace K] [CompactSpace K] {n : ℕ} (a : ComplexCoordinates n) (j : Fin n) {r : ℝ} (X : C(K, ℂ)) (hX : ∀ w, X w ∈ sphere (a j) r) (hr : 0 < r) {G : ComplexCoordinates n → C(K, E)} (hG : AnalyticAt ℂ G a) : ∃ H : ComplexCoordinates n → C(K, E), AnalyticAt ℂ H a ∧ ∀ z, z j ∈ ball (a j) r → ∀ w, H z w = (X w - z j)⁻¹ • G z w := by
  let : IsScalarTower ℂ C(K, ℂ) C(K, E) := ⟨fun b g h => ContinuousMap.ext fun w => smul_assoc b (g w) (h w)⟩
  let : IsBoundedSMul C(K, ℂ) C(K, E) := IsBoundedSMul.of_norm_smul_le fun g h => (ContinuousMap.norm_le (g • h) (by positivity)).mpr fun w => (norm_smul_le (g w) (h w)).trans (mul_le_mul (g.norm_coe_le_norm w) (h.norm_coe_le_norm w) (norm_nonneg _) (norm_nonneg _))
  let D (z : ComplexCoordinates n) := X - z j • (1 : C(K, ℂ)); have eval (z w) : D z w = X w - z j := (by simp [D]); have hu (z : ComplexCoordinates n) (hz : z j ∈ ball (a j) r) : IsUnit (D z) := (by exact (D z).isUnit_iff_forall_ne_zero.mpr fun w => by rw [eval]; exact sub_ne_zero.mpr fun e => (mem_ball.mp hz).ne (e ▸ mem_sphere.mp (hX w))); let p : ComplexCoordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj j; have hD : AnalyticAt ℂ D a := (analyticAt_const (v := X)).sub ((p.analyticAt a).smul (analyticAt_const (v := (1 : C(K, ℂ))))); have hI : AnalyticAt ℂ (fun z => Ring.inverse (D z)) a := (analyticOnNhd_inverse (𝕜 := ℂ) (D a) (hu a (mem_ball_self hr))).comp hD; refine ⟨fun z => Ring.inverse (D z) • G z, hI.smul hG, fun z hz w => ?_⟩; have he : (D z w) * (Ring.inverse (D z) w) = 1 := congrArg (fun g : C(K, ℂ) => g w) (Ring.mul_inverse_cancel _ (hu z hz)); rw [eval] at he; exact congrArg (fun b : ℂ => b • G z w) (inv_eq_of_mul_eq_one_right he).symm
variable [CompleteSpace E]
/-- On a polydisk, recover the interior values by integrating out one boundary coordinate at a time. The parameter is always the full point z. -/ private theorem analyticAt_on_polydisk {n : ℕ} {f : ComplexCoordinates n → E} {a : ComplexCoordinates n} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (closedBall a r)) (hd : ∀ x ∈ closedBall a r, ∀ j, DifferentiableOn ℂ (fun t => f (Function.update x j t)) (closedBall (a j) r)) : AnalyticAt ℂ f a := by
  classical
  let A := fun j => ↥(sphere (a j) r); let K := ∀ j, A j; let patch (s : Finset (Fin n)) (z : ComplexCoordinates n) (w : K) : ComplexCoordinates n := fun i => if i ∈ s then z i else (w i).val; have hw (w : K) (i) : dist (w i).val (a i) ≤ r := (mem_sphere.mp (w i).property).le
  -- G is analytic in z and still continuous in the unused boundary coordinates w.
  have build (s : Finset (Fin n)) : ∃ G : ComplexCoordinates n → C(K, E), AnalyticAt ℂ G a ∧ ∀ z ∈ ball a r, ∀ w, G z w = f (patch s z w) := by
    induction s using Finset.induction_on with
    | empty => let v (w : K) : ComplexCoordinates n := fun i => (w i).val; have hv : Continuous v := continuous_pi fun i => (continuous_apply (A := A) i).subtypeVal; let g : C(K, E) := ⟨f ∘ v, hf.comp_continuous hv fun w => mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr (hw w))⟩; exact ⟨fun _ => g, analyticAt_const, fun z _ w => by change f (v w) = _; simp [patch, v]⟩
    | @insert j s hj ih =>
      obtain ⟨G, hG, he⟩ := ih; let X : C(K, ℂ) := ⟨fun w => (w j).val, (continuous_apply (A := A) j).subtypeVal⟩; obtain ⟨H, hH, hker⟩ := kernelFamily a j X (fun w => (w j).property) hr hG; let u : C(K × ↥(sphere (a j) r), K) := ⟨fun x => Function.update x.1 j x.2, continuous_update (A := A) j⟩; obtain ⟨T, hT⟩ := circleOperator (E := E) (a j) hr u; let c := (2 * π * Complex.I : ℂ)⁻¹; refine ⟨fun z => c • T (H z), (analyticAt_const (v := c)).smul ((T.analyticAt _).comp hH), fun z hz w => ?_⟩; have hz' := (dist_pi_lt_iff hr).mp (mem_ball.mp hz)
      have hx : patch s z w ∈ closedBall a r := mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr fun i => by
        unfold patch; split
        · exact (hz' i).le
        · exact hw w i)
      let g (t : ℂ) := f (Function.update (patch s z w) j t); have hg : DiffContOnCl ℂ g (ball (a j) r) := ((hd _ hx j).mono closure_ball_subset_closedBall).diffContOnCl
      have hint : T (H z) w = ∮ t in C(a j, r), (t - z j)⁻¹ • g t := by
        refine hT _ _ _ fun t => ?_; rw [hker z (mem_ball.mpr (hz' j)), he z hz]
        rw [(show patch s z (u (w, t)) = Function.update (patch s z w) j t.val by
          funext i; by_cases hi : i = j
          · subst i; simp [patch, u, hj]
          · simp [patch, u, hi]), show X (u (w, t)) = t.val from congrArg Subtype.val (Function.update_self j t w)]
      change (2 * π * Complex.I : ℂ)⁻¹ • T (H z) w = _; rw [hint, hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball.mpr (hz' j))]; change f (Function.update (patch s z w) j (z j)) = f (patch (insert j s) z w); apply congrArg f; funext i; by_cases hi : i = j
      · { subst i; simp [patch] }; · { simp [patch, hi] }
  obtain ⟨G, hG, he⟩ := build Finset.univ; let w : K := fun i => Classical.choice ((NormedSpace.sphere_nonempty (x := a i)).mpr hr.le).coe_sort; let ev : C(K, E) →L[ℂ] E := ContinuousMap.evalCLM ℂ w; refine ((ev.analyticAt _).comp hG).congr ?_; filter_upwards [ball_mem_nhds a hr] with z hz; change G z w = _; rw [he z hz]; simp [patch]
theorem update_eq_update_add_smul {N : ℕ} (z : ComplexCoordinates N) (j : Fin N) (s t : ℂ) : Function.update z j s = Function.update z j t + (s - t) • stdBasisVector j := by rw [stdBasisVector, ← Pi.single_smul', smul_eq_mul, mul_one, Pi.single_sub, Pi.update_eq_sub_add_single, Pi.update_eq_sub_add_single, add_assoc, add_comm (Pi.single j t : ComplexCoordinates N), sub_add_cancel]
/-- The same coordinate test works for all Banach targets. -/ theorem analyticOnNhd_of_partials {n : ℕ} {f : ComplexCoordinates n → E} {U : Set (ComplexCoordinates n)} (hU : IsOpen U) (hf : ContinuousOn f U) (hd : ∀ x ∈ U, ∀ j, DifferentiableAt ℂ (fun t : ℂ => f (x + t • stdBasisVector j)) 0) : AnalyticOnNhd ℂ f U := fun a ha => by obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha); refine analyticAt_on_polydisk hρ (hf.mono hsub) fun z hz j t ht => ?_; apply DifferentiableAt.differentiableWithinAt; let w := Function.update z j t; let v := stdBasisVector j; have h0 : DifferentiableAt ℂ (fun s : ℂ => f (w + s • v)) (t - t) := (by simpa only [sub_self] using hd w (show w ∈ U by exact hsub (mem_closedBall.mpr ((dist_pi_le_iff hρ.le).mpr ((Function.forall_update_iff z (a := j) (b := t) (fun i u => dist u (a i) ≤ ρ)).mpr ⟨mem_closedBall.mp ht, fun i _ => (dist_pi_le_iff hρ.le).mp (mem_closedBall.mp hz) i⟩)))) j); refine (h0.comp (f := fun s : ℂ => s - t) t (differentiableAt_id.sub_const t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_); exact congrArg f (update_eq_update_add_smul z j s t)
theorem analyticOnNhd_of_isHolomorphicIn {N N' : ℕ} {O : Set (ComplexCoordinates N)} {f : ComplexCoordinates N → ComplexCoordinates N'} (hf : IsHolomorphicIn O f) : AnalyticOnNhd ℂ f O := analyticOnNhd_of_partials hf.1 hf.2.1 fun x hx j => (hf.2.2 x hx j).self_of_nhds
theorem analyticOnNhd_of_limit {n : ℕ} {U : Set (ComplexCoordinates n)} {F : ℕ → ComplexCoordinates n → E} {f : ComplexCoordinates n → E} (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (F i) U) (h : TendstoLocallyUniformlyOn F f atTop U) : AnalyticOnNhd ℂ f U := by refine analyticOnNhd_of_partials hU (h.continuousOn (Frequently.of_forall fun i => (hF i).continuousOn)) (@fun x hx j => ?_); let L (t : ℂ) := x + t • stdBasisVector j; have hL : Differentiable ℂ L := (by unfold L; fun_prop); have ho := hU.preimage hL.continuous; exact ((h.comp L (mapsTo_preimage L U) hL.continuous.continuousOn).differentiableOn (Eventually.of_forall fun i => (hF i).comp hL.differentiableOn (mapsTo_preimage L U)) ho).differentiableAt (ho.mem_nhds (by simpa [L] using hx))
end YangMills.Construction.Coordinates.ComplexCoordinates.PowerSeriesHolomorphy  namespace YangMills.Construction.Coordinates.ComplexCoordinates.HolomorphicDifferentiable  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
theorem holomorphicIn_iff {n k : ℕ} {O : Set (ComplexCoordinates n)} {f : ComplexCoordinates n → ComplexCoordinates k} : IsHolomorphicIn O f ↔ IsOpen O ∧ DifferentiableOn ℂ f O := ⟨fun h => ⟨h.1, (PowerSeriesHolomorphy.analyticOnNhd_of_isHolomorphicIn h).differentiableOn⟩, fun h => IsHolomorphicIn.of_differentiableOn h.1 h.2⟩
theorem holomorphicVia_linearEquiv_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {n m : ℕ} (e : E ≃L[ℂ] ComplexCoordinates n) (c : F ≃L[ℂ] ComplexCoordinates m) {O : Set E} {f : E → F} : IsHolomorphicVia e.toEquiv c.toEquiv O f ↔ IsOpen O ∧ DifferentiableOn ℂ f O := show IsHolomorphicIn (e '' O) (c ∘ (f ∘ e.symm)) ↔ _ by rw [holomorphicIn_iff, (show IsOpen (e '' O) ↔ IsOpen O from e.toHomeomorph.isOpen_image), c.comp_differentiableOn_iff, (show e '' O = e.symm ⁻¹' O from e.toEquiv.image_eq_preimage_symm O), e.symm.comp_right_differentiableOn_iff]
theorem holomorphicIn_scalar_iff {n : ℕ} {O : Set (ComplexCoordinates n)} {f : ComplexCoordinates n → ℂ} : IsHolomorphicIn (N' := 1) O (fun z _ => f z) ↔ IsOpen O ∧ DifferentiableOn ℂ f O := by rw [holomorphicIn_iff]; exact and_congr_right fun _ => (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.comp_differentiableOn_iff (f := f) (s := O)
end YangMills.Construction.Coordinates.ComplexCoordinates.HolomorphicDifferentiable  namespace YangMills.Construction.Coordinates.ComplexCoordinates
/-- Schwarz's lemma on the ambient ball gives one neighbourhood for every holomorphic function with the same bound. -/ theorem variation_lt_of_bounded {n : ℕ} {O : Set (ComplexCoordinates n)} (hO : IsOpen O) {x : ComplexCoordinates n} (hx : x ∈ O) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ f : ComplexCoordinates n → ℂ, IsHolomorphicIn (N' := 1) O (fun z _ => f z) → (∀ z ∈ O, ‖f z‖ ≤ M) → ∀ z ∈ ball x δ, dist (f z) (f x) < ε := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO x hx; have hcont : Continuous (fun z => 2 * M / r * dist z x) := (by fun_prop); obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds (x := x) (t := Iio ε) (gt_mem_nhds (by simpa using hε))); refine ⟨min r s, lt_min hr hs, fun f hf hb z hz => ?_⟩; have hd := (HolomorphicDifferentiable.holomorphicIn_scalar_iff.mp hf).2.mono hsub
  have hz' := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (show MapsTo f (ball x r) (closedBall (f x) (2 * M)) by
    intro y hy; rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb y (hsub hy)) (hb x hx))) (Metric.ball_subset_ball (min_le_left r s) hz)
  exact hz'.trans_lt (hsmall (Metric.ball_subset_ball (min_le_right r s) hz))
end YangMills.Construction.Coordinates.ComplexCoordinates  end  section  open Set  section  open scoped ContDiff Matrix.Norms.L2Operator Topology  namespace YangMills.Construction.Matrices.PowerExpCharts
noncomputable def pauliFamily : Fin 3 → ComplexMatrix2 := ![OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ]
theorem pauliFamily_mem_hermitianTraceless (k : Fin 3) : pauliFamily k ∈ ComplexMatrix2.hermitianTraceless := by refine ⟨Matrix.ext ?_,?_⟩ <;> fin_cases k <;> simp [Fin.forall_fin_two,pauliFamily, OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ, Matrix.conjTranspose_apply, ComplexMatrix2.fullTrace, Matrix.trace_fin_two]
end YangMills.Construction.Matrices.PowerExpCharts  end  section  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction  open Matrices  namespace PeriodicLattice.TransposeFormulas  variable {L m : ℕ} {j : ℤ}
theorem opposite_opposite (b : Bond L m j) : b.opposite.opposite = b := rfl
theorem det_eq_one_of_compact {V : ComplexMatrix2} (h : V ∈ compactGaugeGroup) : V.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 h).2
