import YangMills.Response.Frames.OffsetsOfATorusProof
import YangMills.Response.Frames.ExponentsFromSlopesProof
import YangMills.Polymers.Contours.TwoSettingsOnABoxProof
import YangMills.Response.Bounds.GroupGapHasItsTail
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
namespace ChartedEnergyLocal
section Calculus
variable {ι : Type} [Fintype ι]
theorem secondDerivAlong_eq_iteratedFDeriv {f : BondField ι → ℝ} {p : BondField ι} (h : ContDiffAt ℝ 2 f p)
    (u v : BondField ι) : secondDerivAlong f p u v = iteratedFDeriv ℝ 2 f p ![v, u] :=
  (IteratedDerivative.iteratedFDeriv_eventuallyEq_derivAlong f p 2 ![v, u] h).self_of_nhds.symm
end Calculus
theorem secondDerivAlong_shift {ι : Type} [Fintype ι] {A G : BondField ι → ℝ} {η : BondField ι}
    (h : ∀ ζ, A ζ = G (η + ζ)) (ζ u v : BondField ι) : secondDerivAlong A ζ u v = secondDerivAlong G (η + ζ) u v := by
  have hf (ζ) : fderiv ℝ A ζ = fderiv ℝ G (η + ζ) := (funext h).symm ▸ fderiv_comp_add_left η
  unfold secondDerivAlong
  have e2 : (fun ξ => fderiv ℝ A ξ u) = fun ξ => (fun y => fderiv ℝ G y u) (η + ξ) := funext fun ξ => by rw [hf]
  exact e2.symm ▸ congrArg (fun T => T v) (fderiv_comp_add_left (𝕜 := ℝ) (f := fun y => fderiv ℝ G y u) (x := ζ) η)
end ChartedEnergyLocal
open ChartedEnergyLocal ChartEnergyRows in
theorem chartEnergyDerivBounds_of_kernelBound (hK : ChartEnergyKernelBound) :
    ChartEnergyDerivBounds := fun a L c ha hodd hL hc => by
  obtain ⟨Ck, hCk, hker⟩ := hK a L c ha hodd hL hc; refine ⟨Ck 2 + Ck 3, add_pos (hCk 2) (hCk 3), ?_⟩
  rintro F w η V ⟨hFL, n, hn, hside⟩ hsm
  have hcd : ContDiffAt ℝ 3 (chartedEnergyAt a (shiftCoordinates w η) V) 0 :=
    ChartEnergyRows.contDiffAt_chartedEnergyAt fun k q =>
      (hker F (shiftCoordinates w η) V ⟨hFL, n, hn, hside⟩ hsm k q).1
  have hshift : chartedEnergyAt a (shiftCoordinates w η) V = fun ζ => chartedEnergyAt a w V (η + ζ) :=
    funext fun ζ => congrArg (fun p => chartedEnergy a p V) (shiftCoordinates_add F w η ζ)
  have hfd : fderiv ℝ (chartedEnergyAt a w V) η = fderiv ℝ (chartedEnergyAt a (shiftCoordinates w η) V) 0 := by
    rw [hshift, fderiv_comp_add_left, add_zero]
  have hcdw : ContDiffAt ℝ 3 (chartedEnergyAt a w V) η := Calculus.contDiffAt_of_comp_add_left (hshift ▸ hcd)
  have hdiff := hcd.differentiableAt (by norm_num); have hδ : 0 ≤ c.δ₁ := hc.positivity.1.le
  have hbound (k : ℕ) (hk : 2 ≤ k) (q : Fin k → ChartDirection F) :=
    (hker F (shiftCoordinates w η) V ⟨hFL, n, hn, hside⟩ hsm k q).2 hk
  refine ⟨hcdw, fun b e => ?_, fun b b' e e' => ?_, fun b b' b'' e e' e'' => ?_⟩
  · exact hfd.symm ▸ (ExponentConvexity.bondPartialDeriv_eq_chartedSlope hdiff b e).symm
  · have h := chartDerivative_le (hcd.of_le (by norm_num)) (hbound 2 le_rfl) ![b', b] ![e', e]
        (C := (Ck 2 + Ck 3) * Real.exp (-(c.δ₁ * chordBondDist F b b'))) (by
      intro d hd; have hx := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hd 1 0) hδ))
      exact mul_le_mul (le_add_of_nonneg_right (hCk 3).le) hx (Real.exp_pos _).le (by linarith [hCk 2, hCk 3]))
    rw [hshift, iteratedFDeriv_comp_add_left, add_zero, iteratedFDeriv_two_apply] at h
    rw [secondDerivAlong, LineCalculus.second_fderiv_apply_const (hcdw.of_le (by norm_num))]
    simpa [Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm] using! h
  · have h := chartDerivative_le hcd (hbound 3 (by decide)) ![b'', b', b] ![e'', e', e] (C := Ck 2 + Ck 3) (by
      intro d _
      have hx : Real.exp (-(c.δ₁ * d)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ (Nat.cast_nonneg _)))
      exact (mul_le_of_le_one_right (hCk 3).le hx).trans (le_add_of_nonneg_left (hCk 2).le))
    have eq (v : Fin 3 → StepVariable (finiteCells F)) :
        iteratedFDeriv ℝ 3 (chartedEnergyAt a w V) η v = thirdDerivAlong (chartedEnergyAt a w V) η (v 2) (v 1) (v 0) :=
      (IteratedDerivative.iteratedFDeriv_eventuallyEq_derivAlong _ _ 3 v hcdw).self_of_nhds
    rw [hshift, iteratedFDeriv_comp_add_left, add_zero, eq] at h
    simpa [Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm] using! h

namespace PairedEnergies
private theorem thirdDerivAlong_comp_pushforward {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (j : κ → ι) {f : BondField ι → ℝ} {ξ : BondField κ} (hf : ContDiffAt ℝ 3 f (pushforwardField j ξ))
    (u v z : BondField κ) : thirdDerivAlong (fun z => f (pushforwardField j z)) ξ u v z = thirdDerivAlong f
    (pushforwardField j ξ) (pushforwardField j u) (pushforwardField j v) (pushforwardField j z) := by
  have h := IteratedDerivative.derivAlong_comp_affine_eventually f (LocalCalculus.pushforwardFieldCLM j) 0 ξ [z, v, u]
    (by simpa [LocalCalculus.pushforwardFieldCLM_apply] using hf)
  simpa [LocalCalculus.pushforwardFieldCLM_apply, IteratedDerivative.derivAlong, secondDerivAlong, thirdDerivAlong] using h.self_of_nhds
end PairedEnergies
open PairedEnergies in
theorem pairedEnergiesCompare_holds (hEn : ChartEnergyDerivBounds)
    (hSC : ChartSlopeBoundNearBall) : PairedEnergiesCompare := fun a L c ha hodd hL hc => by
  obtain ⟨Ce, hCe, hE⟩ := hEn a L c ha hodd hL hc
  obtain ⟨Cs, hCs, hS⟩ := hSC a L c ha hodd hL hc; refine ⟨Cs + Ce, by positivity, ?_⟩
  intro F F' w w' V V' Y Y' r r₂ hh ρ ι _ _ j j' hT hT' ht hh0 hρ hr1 hr hs hs' inj1 inj2 hm
  intro ρ₂ θ hfar hgood hgood' hag hnear g g'
  have hθ : 0 ≤ θ := mul_nonneg hh0.le hh0.le
  classical
  obtain ⟨hFL, _⟩ := id hT; obtain ⟨hFL', _⟩ := id hT'
  have hoddF : Odd F.blockSide := hFL ▸ hodd; have hs₀ : 0 < c.s₀ := hc.classical.1.2.2.1
  have hs₀σ : c.s₀ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  have mono : ∀ {F₀ : BlockFrame} {p : F₀.Site F₀.depth → Fin 4 → imaginaryQuaternions} {V₀ : F₀.GaugeField F₀.top},
      IsAdmissibleChartPoint L c.s₀ p V₀ → IsAdmissibleChartPoint L c.σA p V₀ := fun h =>
    ⟨h.coord_small, fun p hp => (h.small_curvature p hp).trans_le hs₀σ⟩
  have pulled {G : BlockFrame} (w : G.Site G.depth → Fin 4 → imaginaryQuaternions)
      (V : G.GaugeField G.top) (j : ι → FrameChordBond G) (hT : IsBlockTorus L G)
      (hinj : Function.Injective j) (hg : ∀ ξ ∈ openPolyball ι ρ₂,
        IsAdmissibleChartPoint L c.s₀ (shiftCoordinates w (pushforwardField j ξ)) V) :
      let P := fun ξ => chartedEnergyAt a w V (pushforwardField j ξ)
      (∀ ξ ∈ openPolyball ι ρ₂, ContDiffAt ℝ 3 P ξ) ∧
      (∀ ξ ∈ openPolyball ι ρ₂, ∀ k u, chartedSlope a (shiftCoordinates w (pushforwardField j ξ))
        V (j k).1 (toImaginary u) = bondPartialDeriv P k ξ u) ∧
      ∀ k u, ‖u‖ = 1 → ∀ ξ ∈ openPolyball ι ρ₂, ∀ l v, ‖v‖ = 1 →
        |secondDerivAlong (fun z => bondPartialDeriv P k z u) ξ (bondVariation l v) (bondVariation l v)| ≤ Cs + Ce := by
    have push := LocalCalculus.pushforwardField_bondVariation j hinj
    have en := fun ξ hξ => hE G w (pushforwardField j ξ) V hT (mono (hg ξ hξ))
    have diff := fun ξ hξ => LocalCalculus.pushforward_jet j (en ξ hξ).1
    refine ⟨fun ξ hξ => (diff ξ hξ).1, @fun ξ hξ k u => ?_, ?_⟩
    · have h := (diff ξ hξ).2 (bondVariation k u)
      rw [push] at h; exact ((en ξ hξ).2.1 (j k) u).trans h.symm
    · intro k u hu ξ hξ l v hv
      have h := thirdDerivAlong_comp_pushforward j (en ξ hξ).1
        (bondVariation k u) (bondVariation l v) (bondVariation l v)
      rw [push, push] at h
      have hb := (en ξ hξ).2.2.2 (j k) (j l) (j l) u v v
      rw [← h, hu, hv, mul_one, mul_one, mul_one] at hb; exact hb.trans (le_add_of_nonneg_left hCs.le)
  obtain ⟨c1, hslope1, d1⟩ := pulled w V j hT inj1 fun ξ hξ => by
    simpa only [shiftCoordinates_zero] using! hgood ξ hξ 0 (fun b => by simpa using hθ)
  obtain ⟨c2, hslope2, d2⟩ := pulled w' V' j' hT' inj2 hgood'
  have hnearξ : ∀ ξ, CoordinatesCloseOnBall L Y Y' r₂ θ (shiftCoordinates w (pushforwardField j ξ)) (shiftCoordinates w' (pushforwardField j' ξ)) := by
    intro ξ h₁ o₁ i₁ hh₁ ho₁ hch
    have hh₁' : WithinRadius r h₁ := fun i => (hh₁ i).trans (by exact_mod_cast hr)
    have hco := hm.stepCoordinates_eq ξ i₁ (hFL.trans hFL'.symm) hoddF hs hs' hh₁'
      (o := o₁) (by rw [hFL]; exact ho₁)
    have := hnear h₁ o₁ i₁ hh₁ ho₁ hch; simp only [shiftCoordinates]
    refine hco.symm ▸ le_trans (le_of_eq ?_) this; congr 1
    simp only [Submodule.coe_add]; abel
  have hball {ξ} (hξ : ξ ∈ openPolyball ι ρ) : ξ ∈ openPolyball ι ρ₂ :=
    fun b => (hξ b).trans_le (le_add_of_nonneg_right hh0.le)
  refine ⟨fun ξ hξ => ((c1 ξ (hball hξ)).of_le (by norm_num)).contDiffWithinAt,
    fun ξ hξ => ((c2 ξ (hball hξ)).of_le (by norm_num)).contDiffWithinAt, fun ξ hξ k u =>
    ⟨hslope1 ξ (hball hξ) k u, hslope2 ξ (hball hξ) k u⟩, @fun k h o i hbox hk hek => ?_⟩
  have hnearP (û : BondVector) (hû : ‖û‖ = 1) (ζ) (hζ : ζ ∈ openPolyball ι ρ₂) :
      |bondPartialDeriv g' k ζ û - bondPartialDeriv g k ζ û| ≤ 2 * (Cs + Ce) * θ := by
    have h1 := hS F F' (shiftCoordinates w (pushforwardField j ζ)) (shiftCoordinates w' (pushforwardField j' ζ)) V V' Y Y' r₂ θ hr1 hT hT' ht hθ
      (hgood ζ hζ) (hgood' ζ hζ) hag (hnearξ ζ) h o i (toImaginary û) hbox (by rw [ImaginaryCoordinates.norm_toImaginary, hû])
    rw [← hk, ← hek, hslope1 ζ hζ k û, hslope2 ζ hζ k û, abs_sub_comm] at h1
    refine h1.trans ?_; linarith only [mul_le_mul_of_nonneg_left hfar hCs.le, mul_nonneg hCe.le hθ]
  refine ⟨fun u hu => hnearP u hu 0 (hball fun b => by simpa using hρ), @fun ξ hξ l u u' => ?_⟩
  have dg := LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two ((c1 ξ (hball hξ)).of_le (by norm_num))
  have dg' := LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two ((c2 ξ (hball hξ)).of_le (by norm_num))
  rw [secondDerivAlong_of_differentiableAt _ _ _ _ dg'.differentiableAt,
    secondDerivAlong_of_differentiableAt _ _ _ _ dg.differentiableAt, mul_right_comm _ ‖u‖]
  refine UnitSphereBounds.abs_bilinear_single_le (fderiv ℝ (fderiv ℝ g') ξ - fderiv ℝ (fderiv ℝ g) ξ) l k ?_ u' u
  intro û' û hû' hû
  have P1 : ContDiffOn ℝ 2 (fun ζ => bondPartialDeriv g k ζ û) (openPolyball _ ρ₂) :=
    fun ζ hζ => (((c1 ζ hζ).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  have P2 : ContDiffOn ℝ 2 (fun ζ => bondPartialDeriv g' k ζ û) (openPolyball _ ρ₂) :=
    fun ζ hζ => (((c2 ζ hζ).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  have key := bondPartialDiffBound_holds _ ρ ρ₂ hh _ _ _ _ hh0 hρ le_rfl P2 P1 (hnearP û hû)
    (d2 k û hû) (d1 k û hû) ξ hξ l û' hû'
  change |secondDerivAlong g' ξ (bondVariation k û) (bondVariation l û') -
    secondDerivAlong g ξ (bondVariation k û) (bondVariation l û')| ≤ 2 * (2 * (Cs + Ce) * θ) / hh + 2 * (Cs + Ce) * hh at key
  rw [secondDerivAlong_of_differentiableAt _ _ _ _ dg'.differentiableAt,
    secondDerivAlong_of_differentiableAt _ _ _ _ dg.differentiableAt] at key
  refine key.trans_eq ?_; dsimp only [θ]
  field_simp
  <;> ring
end YangMills.Construction.ColdStepAtMirrorFrames
