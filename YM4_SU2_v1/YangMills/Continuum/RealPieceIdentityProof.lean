import YangMills.Continuum.Symmetry.RadialMollifiers
import YangMills.Continuum.Spectrum.EntireContinuationInTheRotationAngleProof
open Filter Topology Set Complex YangMills.Construction.Coordinates
open YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus (scalarEquiv)
namespace YangMills.Construction.ForwardTube
theorem analyticOnNhd_of_holomorphicOnTuples {n : ℕ} {W : Set (Fin n → ℂ × ℂ)} {G : (Fin n → ℂ × ℂ) → ℂ}
    (hf : HolomorphicOnTuples W G) : AnalyticOnNhd ℂ G W := fun x hx => by
  let e := pairTupleEquiv n; let g := scalarEquiv ∘ G ∘ e.symm
  have hg : ComplexCoordinates.IsHolomorphicIn (e '' W) g := hf
  have ha : e x ∈ e '' W := ⟨x, hx, rfl⟩
  have han := ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_isHolomorphicIn hg _ ha
  have hg0 : AnalyticAt ℂ (fun z => g z 0) (e x) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).comp han
  have he : AnalyticAt ℂ e x := (pairTupleCLE n).toContinuousLinearMap.analyticAt x
  have heq : ((fun z => g z 0) ∘ e) = G := funext fun z => by
    simp only [g, Function.comp_apply, Equiv.symm_apply_apply]; rfl
  exact heq ▸ hg0.comp he
theorem tupleRe_embedPlaneTuple {p : ℕ} (y : Fin p → RealPlane) : tupleRe (embedPlaneTuple y) = y :=
  funext fun i => vecRe_embedPlane (y i)
/-- Near a real point where the function vanishes on the real slice, use
the complex line through a tuple and its real part. The identity theorem
on that line gives a complex neighborhood of zeros. -/
theorem eq_zero_of_eq_zero_on_real_slice {p : ℕ} {D : Set (Fin p → ℂ × ℂ)} {f : (Fin p → ℂ × ℂ) → ℂ}
    (hf : HolomorphicOnTuples D f) (hc : IsPreconnected D)
    {A : Set (Fin p → RealPlane)} (hA : IsOpen A) (hne : A.Nonempty)
    (hsub : ∀ a ∈ A, embedPlaneTuple a ∈ D) (hzero : ∀ a ∈ A, f (embedPlaneTuple a) = 0) : ∀ z ∈ D, f z = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hD := (holomorphicOnTuples_iff_differentiableOn.1 hf).1
  have hF := analyticOnNhd_of_holomorphicOnTuples hf
  have hcont : Continuous (tupleRe : (Fin p → ℂ × ℂ) → _) := by unfold tupleRe vecRe; fun_prop
  have hproj : Continuous fun z : Fin p → ℂ × ℂ => embedPlaneTuple (tupleRe z) :=
    (embedPlaneTupleCLM p).continuous.comp hcont
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hD.inter (hA.preimage hcont))
    (embedPlaneTuple a) ⟨hsub a ha, by simpa [tupleRe_embedPlaneTuple] using ha⟩
  let B := Metric.ball (embedPlaneTuple a) δ
  have hBo : IsOpen B := Metric.isOpen_ball
  have hba : embedPlaneTuple a ∈ B := Metric.mem_ball_self hδ
  refine fun z hz => hF.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0)) hc (hsub a ha) ?_ hz
  have hr : embedPlaneTuple (tupleRe (embedPlaneTuple a)) ∈ B := by rwa [tupleRe_embedPlaneTuple]
  filter_upwards [hBo.mem_nhds hba, hproj.continuousAt (hBo.mem_nhds hr)] with w hw hx
  let x := embedPlaneTuple (tupleRe w); let y := -I • (w - x)
  let L (t : ℂ) := x + t • y
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hzero' : L 0 = x := by simp [L]
  have hI : L I = w := by simp [L, y, smul_smul]
  have ho : IsOpen (L ⁻¹' B) := hBo.preimage hL.continuous
  have hconv : Convex ℝ (L ⁻¹' B) := by
    intro u hu v hv s t hs ht hst
    have he : L (s • u + t • v) = s • L u + t • L v := by
      simp only [L, add_smul, smul_assoc, smul_add]; rw [add_add_add_comm (s • x), ← add_smul, hst, one_smul]
    change L _ ∈ B; exact he.symm ▸ convex_ball (embedPlaneTuple a) δ hu hv hs ht hst
  have h0 : ((0 : ℝ) : ℂ) ∈ L ⁻¹' B := by simpa only [Complex.ofReal_zero, Set.mem_preimage, hzero'] using hx
  have hd : DifferentiableOn ℂ (f ∘ L) (L ⁻¹' B) := hF.differentiableOn.comp hL.differentiableOn fun _ hu => (hb hu).1
  change f w = 0; rw [← hI]
  refine TwoPoints.EntireAngleContinuationProof.eqOn_of_eventuallyEq_ofReal ho hconv.isPreconnected
    hd (differentiableOn_const 0) h0 ?_ (show I ∈ L ⁻¹' B by rwa [Set.mem_preimage, hI])
  filter_upwards [Complex.continuous_ofReal.continuousAt (ho.mem_nhds h0)] with t ht
  have he : embedPlaneTuple (tupleRe (L t)) = L t := by
    ext i <;> apply Complex.ext <;> simp [L, y, x, embedPlaneTuple, tupleRe, vecRe, embedPlane]
  exact (congrArg f he).symm.trans (hzero _ (hb ht).2)
end YangMills.Construction.ForwardTube
