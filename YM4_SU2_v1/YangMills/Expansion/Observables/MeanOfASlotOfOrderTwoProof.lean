import YangMills.Expansion.Observables.FamilyAtANearFlatTopProof
noncomputable section
open scoped Topology
open MeasureTheory
namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames WeightedResponses Interpolation Cumulants ConvexObservables LinearResponse
namespace WeightedResponses.KernelSlots
variable {F : BlockFrame}
theorem contDiffAt_alongSpread {n : WithTop ℕ∞} {V : F.GaugeField F.top} {G : AboveFrames F} {k : ℕ} {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    {η : StepVariable (finiteCells F)}
    (hJ : ContDiffAt ℝ n (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η)) :
    ContDiffAt ℝ n (fun τ : Fin k → ℝ => G η (leftTranslate (bondSpread c X τ) V)) 0 :=
  ContDiffAt.comp (g := fun q : (Fin k → ℝ) × StepVariable (finiteCells F) => G q.2 (leftTranslate (bondSpread c X q.1) V))
    (f := fun τ : Fin k → ℝ => (τ, η)) 0 hJ (contDiff_id.prodMk contDiff_const).contDiffAt
end WeightedResponses.KernelSlots
namespace ResponseInTheExpansion.SecondOrderSlotMean
open scoped Classical
variable {F : BlockFrame}
/-- On a cubic torus, a convex extension of the cold exponent has uniform cumulant bounds
through order nine, with one constant depending on the bond count and decay parameters. -/
theorem exists_coldLaw_cumulantBounds (hCum : cumulantDecayBound) (hFew : Estimates.cellBondsCardStatement) :
    ∃ B : ℕ → ℝ → ℝ → ℝ, ∀ {T : ColdStepAtMirrorFrames.StepParameters} {F : BlockFrame} {t : ℕ} {x : ℝ}
      {Φ : StepVariable (finiteCells F) → ℝ}, T.IsOrdered → 64 ≤ T.n₀ → 0 < x → IsCubicTopTorus T.L t T.n₀ F →
      HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct (chordBondDist F) Φ →
      let b := B (4 * T.L ^ 4) T.κ T.chainParams.lam
      let r := cutoffFactor T.ballRadius T.p
      0 ≤ b ∧ Finite F.Cell ∧
        (∀ z : F.Cell, (Finset.univ.filter fun e : FrameChordBond F => enclosingCell e.1.1 = z).card ≤ 4 * T.L ^ 4) ∧
        ∃ Ψ : StepVariable (finiteCells F) → ℝ, Continuous Ψ ∧ ballDensity r Φ = ballDensity r Ψ ∧
          CumulantBoundsHold T.ballRadius x T.κ b r Ψ (fun e : FrameChordBond F => enclosingCell e.1.1) := by
  choose! B hB hbound using hCum
  refine ⟨B, ?_⟩; intro T F t x Φ hT hn hx htorus hconv
  obtain ⟨Ψ, K, he, hc, hs, -⟩ := hconv; obtain ⟨hfin, hN⟩ := cubicTorus_cell_bounds htorus hn hT.odd_L hFew
  have hlam := hT.chain_admissible.positivity.2.2.1
  refine ⟨hB _ _ _ hT.κ_pos hlam, hfin, hN, Ψ, hc.smooth.continuous, cutoffDensity_congr (p := T.p) he, ?_⟩
  exact hbound _ _ _ hT.κ_pos hlam F _ (fun e : FrameChordBond F => enclosingCell e.1.1) T.ballRadius x T.p Ψ K
    (ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of (T := T) hT.σ_pos) hx hT.cutoff hN hc

def translatedExponent (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (x : ℝ) (f : LocalFamily) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ)
    (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ Y ∈ finiteCells F, cellExponent false T.a T.chainParams.ρA x (frameRadius x) Y (leftTranslate (bondSpread c X τ) V) η -
    ∑ y ∈ sitesOfCells (finiteCells F) F.depth,
      centredExpansion false T.a T.chainParams.ρA (frameRadius x) f y η (leftTranslate (bondSpread c X τ) V)
theorem coldHalfLaw_exponent_eq (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) {x : ℝ} {f : LocalFamily}
    {V' : F.GaugeField F.top}
    (hX : CellExponentBounds false T.a T.chainParams.ρA T.ballRadius x T.κ T.Ct (frameRadius x) V')
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) : (coldHalfLawAt T x f).exponent V' η =
      ∑ Y ∈ finiteCells F, cellExponent false T.a T.chainParams.ρA x (frameRadius x) Y V' η -
        ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion false T.a T.chainParams.ρA (frameRadius x) f y η V' := by
  show familyLawExponent 1 T.a T.chainParams.ρA x (frameRadius x) f V' η = _
  rw [Interpolation.familyLawExponent_one, ← hX.sum_eq η hη]; simp [stepExponent]

theorem slot_bondDeriv_eq_paramIteratedDeriv {Q : ColdHalfLaw} {Cq : ℕ → ℝ} {m j k : ℕ}
    {h : ℝ} {Y : F.Cell} {K : AboveFrames F} {V : F.GaugeField F.top} (hs : IsSmoothBoundedSlot Q Cq m h Y K V)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (ι : Fin j → Fin k) (hj : j ≤ m)
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ Q.ballRadius) : bondDeriv (K η) V (c ∘ ι) (X ∘ ι) =
    paramIteratedDeriv (fun τ ξ => K ξ (leftTranslate (bondSpread c X τ) V)) (fun l => Pi.single (ι l) 1) 0 η := by
  have ht := KernelSlots.contDiffAt_alongSpread (hs.smooth η k c X hη)
  exact (Subfamily.iteratedFDeriv_bondSpread_subfamily (K η) V c X ι (ht.of_le (by exact_mod_cast hj))).symm

end ResponseInTheExpansion.SecondOrderSlotMean

namespace ResponseInTheExpansion.SlotExpectation
open SecondOrderSlotMean
variable {F : BlockFrame}
theorem hasLocalSize_zero {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    {Cq : ℕ → ℝ} {d : ι → ℝ} (hh : 0 ≤ h) (hCq : ∀ q, 0 ≤ Cq q) : HasLocalSize ρ r Ψ Cq x κ h d 0 := by
  refine ⟨fun _ _ => differentiableAt_const _, 0, fun q hq => ?_⟩
  have hz {u : ℝ} (hu : 0 ≤ u) : MomentBound r Ψ (fun _ => 0) q u := by
    simpa [MomentBound, ballExpectation, zero_pow (by omega : q ≠ 0)] using pow_nonneg hu q
  refine ⟨?_, fun b => ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using hz (mul_nonneg (hCq q) hh)
  · have ez : bondGradNorm (0 : BondField ι → ℝ) b = fun _ => 0 := funext fun η => by simp [bondGradNorm]
    rw [ez]; exact hz (by positivity [hCq q])

-- Only the full third derivative needs the separate covariance estimate.
theorem slot_expectation_deriv_bound {ord : ℕ} (hlo : 2 ≤ ord) (hhi : ord ≤ 3) (hRim : CutoffMeanIsGibbsMean)
    (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (hρ : 0 < T.ballRadius) (hcut : IsCutoff T.ballRadius T.p) (hκ : 0 < T.κ) {Cq Cp : ℕ → ℝ}
    (hCq : ∀ q, 0 ≤ Cq q) (hCp : ∀ q, 0 ≤ Cp q) {A B₃ T₀ : ℝ} (hA : 0 ≤ A) (hB₃ : 0 ≤ B₃) (hT₀ : 0 ≤ T₀) {t : ℕ}
    {x h : ℝ} {f : LocalFamily} {V : F.GaugeField F.top} {Y : F.Cell} {K : AboveFrames F}
    (hst : IsAdmissibleAt T t x f F V) (hrow : IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f)
    (hh : 0 ≤ h) (hfin : Finite F.Cell) (Ψ' : StepVariable (finiteCells F) → ℝ)
    (hd : ballDensity (cutoffFactor T.ballRadius T.p) ((coldHalfLawAt T x f).exponent V) =
      ballDensity (cutoffFactor T.ballRadius T.p) Ψ')
    (cb : CumulantBoundsHold T.ballRadius x T.κ T₀ (cutoffFactor T.ballRadius T.p) Ψ'
      (fun b : ↥(chordBonds (finiteCells F)) => enclosingCell b.1.1))
    (hXb : CellExponentsBoundedAt T) (hRb : CentredExpansionsBoundedAt T) (hEL : IsLocalExponentAt T Cp A)
    (hTO : ord = 3 → ∀ (c : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions), AreUnitVectors X →
      |(coldHalfLawAt T x f).covariance V (fun η => K η V)
          (fun η => bondDeriv (fun V' => (coldHalfLawAt T x f).exponent V' η) V c X)| ≤
        B₃ * h * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)))
    (hsl : (Calculus.IteratedFDerivParamDiff ∧ IsSmoothBoundedSlot (coldHalfLawAt T x f) Cq ord h Y K V) ∨
      ∃ G : StepVariable (finiteCells F) → ℝ, K = (fun η _ => G η) ∧ Measurable G ∧
        Integrable G (cutoffLaw F T.ballRadius T.p) ∧ (∀ η, (∀ b, ‖η b‖ < T.ballRadius) → 0 ≤ G η) ∧
        SizedObservable T.ballRadius x T.κ (cutoffFactor T.ballRadius T.p) Ψ'
          (fun b : ↥(chordBonds (finiteCells F)) => enclosingCell b.1.1) Cq h Y G) :
    (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
      ContDiffAt ℝ ord (fun τ : Fin k → ℝ =>
        (coldHalfLawAt T x f).expectationOf K (leftTranslate (bondSpread c X τ) V)) 0) ∧
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ ord →
      AreUnitVectors X → |bondDeriv ((coldHalfLawAt T x f).expectationOf K) V c X -
          (coldHalfLawAt T x f).expectation V (fun η => bondDeriv (K η) V c X)| ≤
        TiltedMeans.GibbsCalculus.slotCount * (T₀ * (sizeConstantSum Cq 4 * (sizeConstantSum Cp 4 * (1 + A)) ^ 3) + B₃) * h *
          Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) := by
  classical
  set Q := coldHalfLawAt T x f with hQ; set r := cutoffFactor T.ballRadius T.p with hr
  set y : ↥(chordBonds (finiteCells F)) → F.Cell := fun b => enclosingCell b.1.1 with hy
  have hXc (V' : F.GaugeField F.top) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') :=
    (hXb t x F V' false hst.coupling_le hst.torus hV').1
  have hR := hRb t x f F V false hst.coupling_le hrow hst.torus hst.small_curvature
  obtain ⟨hfinμ, hμ0, hμb, hμm⟩ := hRim F T.ballRadius T.p hρ hcut
  set μ := cutoffLaw F T.ballRadius T.p with hμ
  -- A singular multiplier is put into the numerator measure. Only H is differentiated.
  obtain ⟨H, R, ν, hν, hac, hw, htilt, hdata⟩ : ∃ (H : AboveFrames F) (R : StepVariable (finiteCells F) → ℝ)
    (ν : Measure (StepVariable (finiteCells F))), IsFiniteMeasure ν ∧ ν ≪ μ ∧
    (∀ η W, K η W = R η * H η W) ∧ (∀ A g, TiltedMeans.tiltedMean ν μ A g = gibbsMean μ A (R * g)) ∧
    ((R = 1 ∧ H = K ∧ Calculus.IteratedFDerivParamDiff ∧ IsSmoothBoundedSlot Q Cq ord h Y K V) ∨
    (H = (fun _ _ => 1) ∧ SizedObservable T.ballRadius x T.κ r Ψ' y Cq h Y R)) := by
    rcases hsl with hs | ⟨G, hGd, hGm, hGμ, hG0, hobs⟩
    · exact ⟨K, 1, μ, hfinμ, Measure.AbsolutelyContinuous.rfl, fun _ _ => (one_mul _).symm,
        fun _ _ => by rw [one_mul] <;> rfl, Or.inl ⟨rfl, rfl, hs⟩⟩
    refine ⟨fun _ _ => 1, G, μ.withDensity (fun η => ENNReal.ofReal |G η|),
      isFiniteMeasure_withDensity_ofReal hGμ.abs.2, withDensity_absolutelyContinuous _ _,
      fun η W => by rw [hGd]; exact (mul_one _).symm, ?_, Or.inr ⟨rfl, hobs⟩⟩
    intro A₀ g; unfold TiltedMeans.tiltedMean gibbsMean
    refine congrArg (fun z : ℝ => z / ∫ ω, Real.exp (-A₀ ω) ∂μ) ?_
    rw [integral_withDensity_eq_integral_toReal_smul hGm.abs.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_; filter_upwards [hμb] with η hη
    simp only [ENNReal.toReal_ofReal (hG0 η hη), smul_eq_mul, Pi.mul_apply, abs_of_nonneg (hG0 η hη)]; ring
  -- Use the same neighbourhood and dominating constants for both conclusions.
  simp only [← forall_and]; intro k c X; let Af := translatedExponent T x f V c X
  let Hf : (Fin k → ℝ) → StepVariable (finiteCells F) → ℝ := fun τ η => H η (leftTranslate (bondSpread c X τ) V)
  have agree : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ), ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) →
      Q.exponent (leftTranslate (bondSpread c X τ) V) η = Af τ η := by
    filter_upwards [eventually_isSmallCurvature_of_bondSpread hst.small_curvature c X] with τ hτ
    exact coldHalfLaw_exponent_eq T (hXc _ hτ)
  have heq : (fun τ => Q.expectationOf K (leftTranslate (bondSpread c X τ) V)) =ᶠ[𝓝 0]
      fun τ => TiltedMeans.tiltedMean ν μ (Af τ) (Hf τ) := by
    filter_upwards [agree] with τ hτ
    show cutoffMean T.ballRadius T.p _ _ = _; rw [hμm, htilt]
    exact InterpolatedBirths.gibbsMean_congr_ae (hμb.mono fun η hη => hτ η hη)
      (Filter.Eventually.of_forall fun η => hw η _)
  have hμc : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ T.ballRadius := hμb.mono fun _ h b => (h b).le
  have joint (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) : ContDiffAt ℝ 3
    (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) => Af q.1 q.2) (0, η) := (ContDiffAt.sum fun Y _ =>
    (hXc V hst.small_curvature).smooth Y η k c X hη).sub (ContDiffAt.sum fun y _ => hR.smooth y η k c X hη)
  obtain ⟨r₁, M₁, hr₁, d₁⟩ := dominatedSmoothFamilyOnClosedBondBall (ord := ord)
    (fun q => Af q.1 q.2) hμc (fun η hη => (joint η hη).of_le (by exact_mod_cast hhi))
  obtain ⟨r₂, M₂, hr₂, d₂⟩ := dominatedSmoothFamilyOnClosedBondBall (ord := ord)
    (fun q => Hf q.1 q.2) hμc (fun η hη => by
      unfold Hf; rcases hdata with ⟨_, e, _, hs⟩ | ⟨e, _⟩
      · rw [e]; exact hs.smooth η k c X hη
      · rw [e]
        exact contDiffAt_const)
  let B := Metric.ball (0 : Fin k → ℝ) (min r₁ r₂)
  have hB0 : (0 : Fin k → ℝ) ∈ B := Metric.mem_ball_self (lt_min hr₁ hr₂)
  have dA : IsDominatedSmoothFamily μ ord B (max M₁ M₂) Af :=
    d₁.mono (Metric.ball_subset_ball (min_le_left _ _)) (le_max_left _ _)
  have dH : IsDominatedSmoothFamily μ ord B (max M₁ M₂) Hf :=
    d₂.mono (Metric.ball_subset_ball (min_le_right _ _)) (le_max_right _ _)
  have hBo : IsOpen B := Metric.isOpen_ball
  have hcd := (TiltedMeans.GibbsCalculus.tiltedMeanDerivative_rooted μ ν hμ0 hac hBo hB0 (fun _ : Fin ord => 0) dA dH).1
  refine ⟨hcd.congr_of_eventuallyEq heq, fun hk1 hk3 hX => ?_⟩
  have hwm (g) : gibbsMean μ (Af 0) g = ballExpectation r Ψ' g := by
    rw [← hμm]; change ballExpectation r (Af 0) g = _
    have he : ballDensity r (Af 0) = ballDensity r (Q.exponent V) :=
      cutoffDensity_congr fun η hη => by simpa only [leftTranslate_bondSpread_at_zero] using agree.self_of_nhds η hη
    unfold ballExpectation; rw [he, hd]
  let GA {j : ℕ} (ι : Fin j → Fin k) := slotParamDeriv Af ι
  have eqA {j : ℕ} (ι : Fin j → Fin k) (hj : j ≤ 3) (η : StepVariable (finiteCells F))
      (hη : ∀ b, ‖η b‖ < T.ballRadius) : bondDeriv (fun V' => Q.exponent V' η) V (c ∘ ι) (X ∘ ι) = GA ι η := by
    let E := fun τ : Fin k → ℝ => Q.exponent (leftTranslate (bondSpread c X τ) V) η
    have ev : E =ᶠ[𝓝 0] fun τ => Af τ η := agree.mono fun _ h => h η hη
    have sm : ContDiffAt ℝ 3 (fun τ => Af τ η) 0 := (joint η fun b => (hη b).le).comp
      (f := fun τ : Fin k → ℝ => (τ, η)) 0 (contDiff_id.prodMk contDiff_const).contDiffAt
    have smE : ContDiffAt ℝ j E 0 := (sm.congr_of_eventuallyEq ev).of_le (by exact_mod_cast hj)
    rw [← Subfamily.iteratedFDeriv_bondSpread_subfamily (fun V' => Q.exponent V' η) V c X ι smE,
      (Filter.EventuallyEq.iteratedFDeriv ℝ ev j).eq_of_nhds]
    rfl
  have hMeq : bondDeriv (Q.expectationOf K) V c X = iteratedFDeriv ℝ k (fun τ => TiltedMeans.tiltedMean ν μ
    (Af τ) (Hf τ)) 0 (fun l => Pi.single l 1) := bondDeriv_eq_iteratedFDeriv_of_eventuallyEq heq
  have hmain : Q.expectation V (fun η => bondDeriv (K η) V c X) =
      TiltedMeans.tiltedMean ν μ (Af 0) (paramIteratedDeriv Hf (fun l => Pi.single l 1) 0) := by
    rw [htilt]; rcases hdata with ⟨hr, he, _, hs⟩ | ⟨he, _⟩
    · unfold Hf; rw [hr, one_mul, he, hwm]
      have hmean (g : StepVariable (finiteCells F) → ℝ) : Q.expectation V g = ballExpectation r Ψ' g := by
        change ballExpectation r (Q.exponent V) g = _
        unfold ballExpectation; rw [hd]
      rw [hmean]; apply CutoffExpectation.ballExpectation_congr_on_ball; intro η hη
      simpa only [Function.comp_id, id] using slot_bondDeriv_eq_paramIteratedDeriv hs c X id hk3 η (fun b => (hη b).le)
    · have hc : K = fun η _ => R η := funext fun η => funext fun W => by rw [hw, he, mul_one]
      rw [hc]
      simp [ColdHalfLaw.expectation, ballExpectation, Hf, he, paramIteratedDeriv, bondDeriv,
        iteratedFDeriv_const_of_ne (show k ≠ 0 by omega), gibbsMean]
  rw [hmain, hMeq]
  refine mixedSlotBound (c := c) (Y := Y) (Af := Af) (Hf := Hf) (R := R)
    hκ hT₀ hh hA hB₃ hCq hCp cb (cap := 2) le_rfl
    (δ := 2 ^ 3 * T.κ) (by linarith only [hκ])
    (rad := fun {_} l _ => BlockAverages.bondListDiameter (c ∘ l))
    (fun l => cellSupDist_le_bondListDiameter (c ∘ l)) hμ0 hac hBo hB0 (TiltedMeans.GibbsCalculus.dominated_mono dA hk3)
    (TiltedMeans.GibbsCalculus.dominated_mono dH hk3) (htilt _) hwm (hk3.trans hhi) ?_ ?_ ?_
  · intro j l hj; rcases hdata with ⟨hr, he, hTwo, hs⟩ | ⟨he, hobs⟩
    · unfold Hf; rw [hr, one_mul, he]
      have hjord : j < ord := by omega
      have eqb := fun (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < Q.ballRadius) =>
        slot_bondDeriv_eq_paramIteratedDeriv hs c X l hjord.le η (fun b => (hη b).le)
      have hc : ContDiffOn ℝ 1 (fun η => bondDeriv (K η) V (c ∘ l) (X ∘ l))
          {η : StepVariable (finiteCells F) | ∀ b, ‖η b‖ < Q.ballRadius} := fun η hη => by
        have hsm := hs.smooth η j (c ∘ l) (X ∘ l) fun b => (hη b).le
        exact ((hTwo (Fin j → ℝ) (StepVariable (finiteCells F)) j
          (fun q => K q.2 (leftTranslate (bondSpread (c ∘ l) (X ∘ l) q.1) V)) η (fun i => Pi.single i 1)
          (hsm.of_le (by exact_mod_cast (show j + 1 ≤ ord from hjord)))).1).contDiffWithinAt
      refine ⟨hc.congr fun η hη => (eqb η hη).symm, ?_, mul_nonneg hh (Real.exp_pos _).le, hCq⟩
      exact cutoffLocalSize_congr hd eqb (hs.deriv_bound j (c ∘ l) (X ∘ l) hjord fun i => hX (l i))
    by_cases hj0 : j = 0
    · subst j
      have h0 : slotParamDeriv Hf l = 1 := funext fun η => by simp [slotParamDeriv, paramIteratedDeriv, Hf, he]
      simpa [h0, bondSpan] using hobs
    have hz : slotParamDeriv Hf l = 0 := funext fun η => by
      simp [slotParamDeriv, paramIteratedDeriv, Hf, he, iteratedFDeriv_const_of_ne hj0]
    rw [hz, mul_zero]
    exact ⟨contDiffOn_const, hasLocalSize_zero (by positivity) hCq, mul_nonneg hh (Real.exp_pos _).le, hCq⟩
  · intro j l i hj
    obtain ⟨hs, hsize⟩ := hEL t x f F V j (c ∘ l) (X ∘ l) i hst hrow (by omega) fun a => hX (l a)
    unfold regularExponentDeriv at hs hsize; simp only [hj, ite_true] at hs hsize
    have eqb := eqA l (by omega)
    exact ⟨hs.congr fun η hη => (eqb η hη).symm, cutoffLocalSize_congr hd eqb hsize,
      mul_nonneg hA (Real.exp_pos _).le, hCp⟩
  intro h3 _; obtain rfl : k = 3 := h3
  have hcv : Q.covariance V (fun η => K η V) (fun η => bondDeriv (fun V' => Q.exponent V' η) V c X) =
      ballCovariance r Ψ' (R * Hf 0) (GA (id : Fin 3 → Fin 3)) := by
    show ballCovariance r (Q.exponent V) _ _ = _
    trans ballCovariance r (Q.exponent V) (R * Hf 0) (GA (id : Fin 3 → Fin 3))
    · refine LocalCalculus.ballCovariance_congr (fun η _ => ?_) (fun η hη => ?_)
      · simpa only [Pi.mul_apply, Hf, leftTranslate_bondSpread_at_zero] using hw η V
      · simpa only [Function.comp_id] using eqA (id : Fin 3 → Fin 3) le_rfl η hη
    unfold ballCovariance ballExpectation; rw [hd]
  rw [← hcv]; exact hTO (by omega) c X hX
end ResponseInTheExpansion.SlotExpectation
end YangMills.Construction
end

noncomputable section
namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation TorusComparison ConvexObservables SmoothSlices ResponseInTheExpansion
namespace KernelSlots
open Estimates (fieldDeriv)
open SumBounds (openBondBall isOpen_openBondBall BallLawFacts aestronglyMeasurable_of_continuousOn)
section TopDerivatives
variable {F : BlockFrame}
theorem bondGradNorm_le_of_unit {g : StepVariable (finiteCells F) → ℝ} {ζ : StepVariable (finiteCells F)}
    {b : ↥(chordBonds (finiteCells F))} {D : ℝ} (hD0 : 0 ≤ D)
    (h : ∀ u : BondVector, ‖u‖ = 1 → |fderiv ℝ g ζ (Pi.single b u)| ≤ D) : bondGradNorm g b ζ ≤ D := by
  unfold bondGradNorm; exact ContinuousLinearMap.opNorm_le_of_unit_norm hD0 fun e he => h e he
end TopDerivatives
section Growth
variable {F : BlockFrame}
/-- One envelope works for the centred smooth moves and the cubic remainders.
The moment constants only depend on the parameters of the reference law. -/
structure GrowthLaw (Q : ColdHalfLaw) (Y : F.Cell) (V : F.GaugeField F.top) (Cq : ℕ → ℝ) : Prop where
  law : BallLawFacts Q.ballRadius Q.cutoff (Q.exponent V)
  coupling : 1 ≤ Q.coupling
  rate : 0 < Q.rate
  radius : 0 < Q.ballRadius
  moment : ∀ {g : StepVariable (finiteCells F) → ℝ} {D : ℝ}, 0 ≤ D → ContinuousOn g (openBondBall _ Q.ballRadius) →
    (∀ η, (∀ b, ‖η b‖ < Q.ballRadius) → |g η| ≤ D * weightedBallGrowth Q.rate Q.coupling Y η ^ 3) →
    ∀ q : ℕ, 1 ≤ q → MomentBound Q.radialWeight (Q.exponent V) g q (Cq q * D)

theorem law_of_convex_extension (hLaw : normalizedBallLawIsProbabilityStatement)
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ lam x κ C : ℝ} {d : ι → ι → ℝ} {p : ℝ → ℝ} {Φ : BondField ι → ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) (h : HasUniformlyConvexLaw ρ lam x κ C d Φ) : BallLawFacts ρ p Φ := by
  obtain ⟨Ψ, _, he, hc, -⟩ := h
  obtain ⟨hprob, ha, hi, hb, -⟩ := hLaw _ _ _ Ψ hρ hp hc.smooth.continuous
  have hd := cutoffDensity_congr (p := p) he
  have heq : normalizedBallLaw (cutoffFactor ρ p) Φ = normalizedBallLaw (cutoffFactor ρ p) Ψ := by
    unfold normalizedBallLaw; rw [hd]
  refine ⟨heq.symm ▸ hprob, fun g => ?_, fun g => ?_, heq.symm ▸ hb⟩
  · rw [heq, ha]; unfold ballExpectation; rw [hd]
  · rw [heq, hi, hd]

theorem growthLaws (hFB : interpolatedFramesStatement) (hLaw : normalizedBallLawIsProbabilityStatement)
    (hG : CubicTorusCellGeometry) : ∃ Cq : StepParameters → ℕ → ℝ, (∀ T q, 0 < Cq T q) ∧
    EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (Y : F.Cell), IsAdmissibleAt T t x f F V → GrowthLaw (coldHalfLawAt T x f) Y V (Cq (sizeParameters T)) := by
  obtain ⟨Cm, _, _, hP⟩ := hFB
  choose! W hW0 hW using hG.exists_chordBondDecayBound
  let S (U : StepParameters) := |W U.κ * (U.L : ℝ) ^ 4|
  let M (U : StepParameters) (q : ℕ) := (1 + |Cm U (3 * q)|) * (1 + 3 * S U)
  have hM (U q) : 0 < M U q := by unfold M S; positivity
  refine ⟨fun U q => M U q ^ 3, fun U q => pow_pos (hM U q) _, ?_⟩
  have large : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 64 1
  refine EventuallyInParameters.mono_ordered (hP.and large) ?_
  rintro T hT ⟨hPT, hn₀, hx₀⟩ t x f F V Y hst
  let Q := coldHalfLawAt T x f; let U := sizeParameters T
  have hρ := StepParameters.ballRadius_pos_of hT.σ_pos
  have hx1 := hx₀.trans hst.coupling_le; have hx := zero_lt_one.trans_le hx1
  obtain ⟨hc, hm, -⟩ := singleColdLaw_bounds (hPT t x hst.coupling_le) hst
  have hL := law_of_convex_extension hLaw hρ hT.cutoff hc; refine ⟨hL, hx1, hT.κ_pos, hρ, ?_⟩
  letI := hL.isProbability
  let w := fun b : FrameChordBond F => Real.exp (-(T.κ * (cellSupDist (enclosingCell b.1.1) Y : ℝ)))
  have hw (b) : 0 ≤ w b := (Real.exp_pos _).le
  have hS : ∑ b, w b ≤ S U := by
    obtain ⟨hLF, -, n, hside, hn⟩ := hst.torus
    have h := hW T.κ hT.κ_pos F (by rw [hLF]; exact hT.odd_L) ⟨n, hn₀.trans hn, hside⟩ Y
    rw [hLF] at h; exact h.trans (le_abs_self _)
  have hS0 : 0 ≤ S U := abs_nonneg _
  intro g D hD hg hb q hq; let A := weightedBallGrowth T.κ x Y
  have hA : Continuous A := by unfold A weightedBallGrowth; fun_prop
  have hbound : MomentBound Q.radialWeight (Q.exponent V) A (3 * q) (M U q) := by
    let E := 1 + 3 * S U - ∑ b, w b
    have he : 0 ≤ E := by unfold E; linarith
    have heq : M U q = (1 + |Cm U (3 * q)|) * 1 * (E + ∑ b, w b) := by simp only [M, E, mul_one, sub_add_cancel]
    rw [heq]
    refine QuadraticBoundMoment.momentBound_of_scaled_quadratic
      hL.integral_eq hL.integrable_iff hL.ae_mem_ball hx (3 * q) (by omega)
      (abs_nonneg (Cm U (3 * q))) (fun b => (hm.moments _ b).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hA.continuousOn he zero_le_one hw ?_
    intro η _; rw [abs_of_nonneg (zero_le_one.trans (one_le_weightedBallGrowth _ _ _ _)), one_mul]
    have hi (b) : 1 + Real.sqrt x * ‖η b‖ ≤ 2 + x * ‖η b‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt x * ‖η b‖ - 1 / 2),
        congrArg (fun z : ℝ => z * ‖η b‖ ^ 2) (Real.sq_sqrt hx.le)]
    change 1 + ∑ b, w b * (1 + Real.sqrt x * ‖η b‖) ≤ _
    refine (add_le_add_right (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hi b) (hw b)) 1).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, E]; linarith
  refine MomentBound.of_ae_le hL.integral_eq hL.integrable_iff (aestronglyMeasurable_of_continuousOn hL hg)
    (((hL.integrable_iff _).2 hbound.1).const_mul (D ^ q)) (hL.ae_mem_ball.mono fun η hη => ?_) ?_
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hb η hη).trans
      (mul_le_mul_of_nonneg_left (by rw [← abs_pow]; exact le_abs_self _) hD)) q
  · rw [BallExpectation.const_mul, mul_comm (M U q ^ 3), mul_pow D, ← pow_mul]
    exact mul_le_mul_of_nonneg_left hbound.2 (by positivity)

variable {Q : ColdHalfLaw} {V : F.GaugeField F.top} {Y : F.Cell} {Cq : ℕ → ℝ} {K : AboveFrames F} {H : ℝ}
abbrev spanWeight {k : ℕ} (κ : ℝ) (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) :=
  Real.exp (-(2 ^ 5 * κ * bondSpan Y c))
abbrev bondWeight (κ : ℝ) (Y : F.Cell) (b : FrameChordBond F) := Real.exp (-(2 * κ * bondDistToCell Y b))

/-- A slot of order m needs gradients through m-1. The last mean may also
be needed at order m, where continuity alone suffices for the integral. -/
theorem GrowthLaw.slot {m n : ℕ} (h : GrowthLaw Q Y V Cq) (hm : m ≤ n + 1) (hn : n ≤ m)
    (hH : 0 ≤ H) (center : ∀ {k : ℕ}, (Fin k → F.Site F.top × Fin 4) → (Fin k → imaginaryQuaternions) → ℝ)
    (hs : ∀ (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
      (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
      ContDiffAt ℝ m (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        K q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η))
    (hv : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ n →
      AreUnitVectors X → ∀ η, (∀ b, ‖η b‖ < Q.ballRadius) →
      |fieldDeriv K V c X η - center c X| ≤ H * spanWeight Q.rate Y c * weightedBallGrowth Q.rate Q.coupling Y η ^ 3)
    (hg : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k < m →
      AreUnitVectors X → ∀ η b, (∀ i, ‖η i‖ < Q.ballRadius) →
      bondGradNorm (fieldDeriv K V c X) b η ≤ Real.sqrt Q.coupling * (H * spanWeight Q.rate Y c) *
        bondWeight Q.rate Y b * weightedBallGrowth Q.rate Q.coupling Y η ^ 3) :
    IsSmoothBoundedSlot Q Cq m H Y K V ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ n →
      AreUnitVectors X → Integrable (fun η => fieldDeriv K V c X η * ballDensity Q.radialWeight (Q.exponent V) η) ∧
      |Q.expectation V (fieldDeriv K V c X) - center c X| ≤ Cq 1 * (H * spanWeight Q.rate Y c) := by
  have smooth {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (j : ℕ) (hj : j + k ≤ m) (η) (hη : ∀ b, ‖η b‖ < Q.ballRadius) : ContDiffAt ℝ j (fieldDeriv K V c X) η :=
    contDiffAt_iteratedFDeriv_slice (P := Fin k → ℝ) (Q := StepVariable (finiteCells F))
      (fun q => K q.2 (leftTranslate (bondSpread c X q.1) V)) k j (fun l => Pi.single l 1) η
      ((hs η k c X fun b => (hη b).le).of_le (by exact_mod_cast hj))
  have cont {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ n) :
      ContinuousOn (fieldDeriv K V c X) (openBondBall _ Q.ballRadius) := fun η hη =>
    (smooth c X 0 (by omega) η hη).continuousAt.continuousWithinAt
  have val (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hk : k ≤ n) (hX : AreUnitVectors X) := h.moment (g := fun η => fieldDeriv K V c X η - center c X)
    (mul_nonneg hH (Real.exp_pos _).le) ((cont c X hk).sub continuousOn_const) (hv k c X hk hX)
  refine ⟨⟨hs, fun k c X hk hX => ?_⟩, fun k c X hk hX => ?_⟩
  · have hc : ContDiffOn ℝ 1 (fieldDeriv K V c X) (openBondBall _ Q.ballRadius) := fun η hη =>
      (smooth c X 1 (by omega) η hη).contDiffWithinAt
    refine ⟨fun η hη => (smooth c X 1 (by omega) η hη).differentiableAt (by norm_num),
      center c X, fun q hq => ⟨val k c X (by omega) hX q hq, fun b => ?_⟩⟩
    rw [mul_assoc (Cq q) (Real.sqrt Q.coupling), mul_assoc (Cq q)]
    refine h.moment (by positivity) (bondGradNorm_continuousOn_of_isOpen (isOpen_openBondBall _) hc b) ?_ q hq
    intro η hη; rw [abs_of_nonneg (show 0 ≤ bondGradNorm (fieldDeriv K V c X) b η from norm_nonneg _)]
    exact hg k c X hk hX η b hη
  · letI := h.law.isProbability
    have h1 := val k c X hk hX 1 le_rfl
    have ha := aestronglyMeasurable_of_continuousOn h.law
      ((cont c X hk).sub (continuousOn_const (c := center c X)))
    have hi := (integrable_norm_iff ha).1 (((h.law.integrable_iff _).2 h1.1).congr
      (Filter.Eventually.of_forall fun η => by simp))
    have hi' : Integrable (fieldDeriv K V c X)
        (normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) (Q.exponent V)) := by
      simpa only [Pi.add_apply, sub_add_cancel] using hi.add (integrable_const (center c X))
    refine ⟨(h.law.integrable_iff _).1 hi', ?_⟩
    have h2 := abs_integral_le_integral_abs (f := fun η => fieldDeriv K V c X η - center c X)
      (μ := normalizedBallLaw (cutoffFactor Q.ballRadius Q.cutoff) (Q.exponent V))
    rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul,
      h.law.integral_eq, h.law.integral_eq] at h2
    exact h2.trans (by simpa using! h1.2)

theorem growth_sum {κ x : ℝ} (hκ : 0 ≤ κ) (Y : F.Cell) (η : StepVariable (finiteCells F)) :
    1 + Real.sqrt x * (∑ b, bondWeight κ Y b * ‖η b‖) ≤ weightedBallGrowth κ x Y η := by
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun b _ => ?_); rw [mul_left_comm]
  refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ?_)) (le_add_of_nonneg_left zero_le_one)
    (by positivity) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by linarith : κ ≤ 2 * κ) (Nat.cast_nonneg _)

theorem growth_sqrt {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) (Y : F.Cell) (η : StepVariable (finiteCells F)) :
    x * Real.sqrt (localSqNorm κ Y η) + 1 ≤ Real.sqrt x * weightedBallGrowth κ x Y η := by
  have h : Real.sqrt (localSqNorm κ Y η) ≤ ∑ b, bondWeight κ Y b * ‖η b‖ := by
    have hw (b : FrameChordBond F) : 0 ≤ bondWeight κ Y b := (Real.exp_pos _).le
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (norm_nonneg _), ?_⟩
    unfold localSqNorm
    refine le_trans (Finset.sum_le_sum fun b _ => ?_)
      (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => mul_nonneg (hw b) (norm_nonneg _))
    rw [mul_pow, bondWeight, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    unfold bondDistToCell; norm_num
    nlinarith [mul_nonneg hκ (Nat.cast_nonneg (cellSupDist (enclosingCell b.1.1) Y) : (0 : ℝ) ≤ _)]
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (growth_sum (x := x) hκ Y η) (Real.sqrt_nonneg x))
  rw [mul_add, mul_one, ← mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hx), add_comm]
  exact add_le_add hs (mul_le_mul_of_nonneg_left h (zero_le_one.trans hx))

/-- The same first derivative estimate gives the variation along a ray and
the gradient in each bond. This also applies to a non-centred block sum. -/
theorem GrowthLaw.slopeSlot {n : ℕ} (h : GrowthLaw Q Y V Cq) (hn : 2 ≤ n) (hn' : n ≤ 3) (hH : 0 ≤ H)
    (hs : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
      ContDiffAt ℝ (n + 1 : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        K q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η))
    (hd : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ n →
      AreUnitVectors X → ∀ η, (∀ b, ‖η b‖ < Q.ballRadius) → ∀ b (u : BondVector), ‖u‖ = 1 →
      |fderiv ℝ (fieldDeriv K V c X) η (Pi.single b u)| ≤ Real.sqrt Q.coupling * (H * spanWeight Q.rate Y c) *
        bondWeight Q.rate Y b * weightedBallGrowth Q.rate Q.coupling Y η) :
    IsSlot Q Cq H Y K V ∧ ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ n →
      AreUnitVectors X → |Q.expectation V (fieldDeriv K V c X) - fieldDeriv K V c X 0| ≤
        Cq 1 * (H * spanWeight Q.rate Y c) := by
  suffices hs' : IsSlot Q Cq H Y K V ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ n →
      AreUnitVectors X → Integrable (fun η => fieldDeriv K V c X η * ballDensity Q.radialWeight (Q.exponent V) η) ∧
      |Q.expectation V (fieldDeriv K V c X) - fieldDeriv K V c X 0| ≤ Cq 1 * (H * spanWeight Q.rate Y c) from
    ⟨hs'.1, fun k c X hk hX => (hs'.2 k c X hk hX).2⟩
  refine h.slot (m := 3) (n := n) (by omega) hn' hH (fun c X => fieldDeriv K V c X 0)
    (fun η k c X hη => (hs k c X η hη).of_le (by exact_mod_cast (show 3 ≤ n + 1 by omega)))
    (fun k c X hk hX η hη => ?_) (fun k c X hk hX η b hη => ?_)
  · let A := H * spanWeight Q.rate Y c; let M := weightedBallGrowth Q.rate Q.coupling Y η
    have hM : 1 ≤ M := one_le_weightedBallGrowth _ _ _ _
    have hA : 0 ≤ A := mul_nonneg hH (Real.exp_pos _).le
    have ray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (b) : ‖(t • η) b‖ ≤ ‖η b‖ :=
      IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (η b)
    let D := fun b => Real.sqrt Q.coupling * A * bondWeight Q.rate Y b * M
    have hv := IteratedDerivative.norm_sub_le_sum_of_unit_single_fderiv (fieldDeriv K V c X) 0 η D
    simp only [sub_zero, zero_add, Pi.zero_apply, Real.norm_eq_abs] at hv
    refine (hv (fun t ht => ?_) (fun t ht b u hu => ?_)).trans ?_
    · have h1 := contDiffAt_iteratedFDeriv_slice (P := Fin k → ℝ) (Q := StepVariable (finiteCells F))
        (fun q => K q.2 (leftTranslate (bondSpread c X q.1) V)) k 1 (fun i => Pi.single i 1) (t • η)
        ((hs k c X _ fun b => (ray t ht b).trans (hη b).le).of_le (by exact_mod_cast (show 1 + k ≤ n + 1 by omega)))
      exact h1.differentiableAt (by norm_num)
    · refine (hd k c X hk hX _ (fun b => (ray t ht b).trans_lt (hη b)) b u hu).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (ray t ht i) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    · have hi : Real.sqrt Q.coupling * (∑ b, bondWeight Q.rate Y b * ‖η b‖) ≤ M :=
        (le_add_of_nonneg_left zero_le_one).trans (growth_sum h.rate.le Y η)
      calc
        _ = A * M * (Real.sqrt Q.coupling * (∑ b, bondWeight Q.rate Y b * ‖η b‖)) := by
          simp only [Finset.mul_sum, D]; exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ A * M * M := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = A * M ^ 2 := by ring
        _ ≤ A * M ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 2 ≤ 3)) hA
  · have hM := one_le_weightedBallGrowth Q.rate Q.coupling Y η
    have hA : 0 ≤ Real.sqrt Q.coupling * (H * spanWeight Q.rate Y c) * bondWeight Q.rate Y b :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hH (Real.exp_pos _).le)) (Real.exp_pos _).le
    refine bondGradNorm_le_of_unit (mul_nonneg hA (pow_nonneg (zero_le_one.trans hM) _)) fun u hu => ?_
    exact (hd k c X (by omega) hX η hη b u hu).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by decide : 3 ≠ 0)) hA)
end Growth

section Slopes
variable {F : BlockFrame} {K : AboveFrames F} {Q : ColdHalfLaw} {V : F.GaugeField F.top}
  {Y : F.Cell} {B C : ℝ} {n k : ℕ}
theorem kernel_distances (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) (b : Fin n → FrameChordBond F) :
    let P := ({Y} ∪ chordBondCells b ∪ topBondCells c : Finset F.Cell)
    bondSpan Y c ≤ cellSetDiameter P ∧ ∀ i, cellSupDist (enclosingCell (b i).1.1) Y ≤ cellSetDiameter P := by
  let P := ({Y} ∪ chordBondCells b ∪ topBondCells c : Finset F.Cell)
  have hy : Y ∈ P := by simp [P]
  exact ⟨Interpolation.bondSpan_le_cellSetDiameter hy
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))),
    fun i => Interpolation.cellSupDist_le_cellSetDiameter (show enclosingCell (b i).1.1 ∈ P from
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) hy⟩
theorem split_weight {κ a b c d s : ℝ} (h : 0 ≤ κ) (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) (hd : d ≤ s) (hs : 0 ≤ s) :
    Real.exp (-(2 ^ 7 * (κ * s))) ≤ Real.exp (-(2 ^ 5 * (κ * a))) *
      (Real.exp (-(2 * (κ * b))) * (Real.exp (-(2 * (κ * c))) * Real.exp (-(2 * (κ * d))))) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ha h, mul_le_mul_of_nonneg_left hb h,
    mul_le_mul_of_nonneg_left hc h, mul_le_mul_of_nonneg_left hd h, mul_nonneg h hs]

theorem kernelSlope (hκ : 0 < Q.rate) (hB : 0 ≤ B) (hK : KernelBoundsThrough n Q.ballRadius B (2 ^ 7 * Q.rate) Y K V)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ n)
    (hX : AreUnitVectors X) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < Q.ballRadius)
    (b : FrameChordBond F) (u : BondVector) (hu : ‖u‖ = 1) :
    |fderiv ℝ (fieldDeriv K V c X) η (Pi.single b u)| ≤ B * spanWeight Q.rate Y c * bondWeight Q.rate Y b := by
  obtain ⟨hspan, hd⟩ := kernel_distances Y c ![b]
  have hcl := fun b => (hη b).le; unfold fieldDeriv
  rw [ChartDisplacement.fderiv_joint_single (G := K) (V := V) c X
    ((hK.smooth k c X η hcl).of_le (by exact_mod_cast (show 1 + k ≤ n + 1 by omega))) b u, mul_assoc]
  refine (hK.deriv_one k c X η b u hk hcl hu hX).trans (mul_le_mul_of_nonneg_left ?_ hB)
  simpa only [spanWeight, bondWeight, bondDistToCell, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc] using!
    split_weight hκ.le (Nat.cast_le.mpr hspan) (Nat.cast_le.mpr (hd 0))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sqrt_mul_neg_half {x : ℝ} (hx : 0 < x) : Real.sqrt x * x ^ (-(1 / 2) : ℝ) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
theorem scaledKernelSlope {x E D M : ℝ} (hx : 0 < x) (hB : 0 ≤ B) (hC : B ≤ C)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hM : 1 ≤ M) : B * E * D ≤ Real.sqrt x * (C * x ^ (-(1 / 2) : ℝ) * E) * D * M := by
  calc
    _ ≤ C * E * D * M := by
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hE) hD) hM zero_le_one (mul_nonneg (mul_nonneg (hB.trans hC) hE) hD)
    _ = _ := by linear_combination -(C * E * D * M) * sqrt_mul_neg_half hx
end Slopes
theorem contDiffAt_top_of_joint {F : BlockFrame}
    {n : WithTop ℕ∞} {V : F.GaugeField F.top} {G : AboveFrames F} {ζ : StepVariable (finiteCells F)}
    (h1 : ContDiffAt ℝ n (fun q : (Fin 0 → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (bondSpread ![] ![] q.1) V)) (0, ζ)) : ContDiffAt ℝ n (fun η => G η V) ζ := by
  have h2 := h1.comp (f := fun η => ((0 : Fin 0 → ℝ), η)) ζ (contDiff_const.prodMk contDiff_id).contDiffAt
  simpa only [Function.comp_def, leftTranslate_bondSpread_at_zero] using h2
end KernelSlots
end YangMills.Construction.WeightedResponses
end

open scoped Classical
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation WeightedResponses TorusComparison
open WeightedResponses.KernelSlots
namespace SmoothIncrementBounds
variable {F : BlockFrame}
theorem exists_bound_on_ball {ρ : ℝ} {A : StepVariable (finiteCells F) → ℝ}
    (hc : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → ContinuousAt A η) :
    ∃ M : ℝ, ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → |A η| ≤ M := by
  have hK := isCompact_bondField_le (ι := FrameChordBond F) ρ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := A) fun η hη => (hc η hη).continuousWithinAt
  exact ⟨M, fun η hη => hM η fun b => (hη b).le⟩
theorem exp_bound {κ r : ℝ} {d : ℕ} {Y : F.Cell} {b : FrameChordBond F}
    (hκ : 0 < κ) (hr : 2 ^ 5 ≤ r) (hd : cellSupDist (enclosingCell b.1.1) Y ≤ d) :
    Real.exp (-(r * κ * d)) ≤ Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b)) := by
  rw [bondDistToCell, Real.exp_le_exp, neg_le_neg_iff]; gcongr

theorem kernelPartial {order : ℕ} {κ B ρ : ℝ} {Y : F.Cell} {G : AboveFrames F} {V : F.GaugeField F.top}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hK : KernelBoundsThrough order ρ B (2 ^ 7 * κ) Y G V)
    {η : StepVariable (finiteCells F)} (hη : ∀ b, ‖η b‖ ≤ ρ) (b : FrameChordBond F) (e : BondVector) (he : ‖e‖ = 1) :
    |fderiv ℝ (fun ζ => G ζ V) η (Pi.single b e)| ≤ B * Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b)) := by
  have h := hK.deriv_one 0 ![] ![] η b e (Nat.zero_le _) hη he (fun i => i.elim0)
  rw [← ChartDisplacement.fderiv_joint_single (G := G) (V := V) ![] ![]
    ((hK.smooth 0 ![] ![] η hη).of_le (by exact_mod_cast (show 1 + 0 ≤ order + 1 by omega))) b e] at h
  simp only [StepDensities.bondDeriv_of_order_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_bound (b := b) hκ (by norm_num)
    (Interpolation.cellSupDist_le_cellSetDiameter (by simp [chordBondCells]) (by simp))) hB)

theorem kernelMove {order : ℕ} {κ B C D ρ x : ℝ} {Y : F.Cell} {G : AboveFrames F} {V : F.GaugeField F.top}
    (hκ : 0 < κ) (hx : 0 ≤ x) (hB : 0 ≤ B) (hC : B ≤ C) (hD : 0 ≤ D) (hK : KernelBoundsThrough order ρ B
    (2 ^ 7 * κ) Y G V) (a : ℝ) : IsMoveWithGradient ρ x κ C D Y (fun η => G η V - a) := by
  have hd (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ ρ) : ContDiffAt ℝ 1 (fun ζ => G ζ V - a) η :=
    ((contDiffAt_top_of_joint (hK.smooth 0 ![] ![] η hη)).of_le
      (by exact_mod_cast (show 1 ≤ order + 1 by omega))).sub
      contDiffAt_const
  refine ⟨fun η hη => (hd η fun b => (hη b).le).contDiffWithinAt,
    exists_bound_on_ball fun η hη => (hd η hη).continuousAt, fun η hη b => ?_⟩
  have hC0 := hB.trans hC
  refine bondGradNorm_le_of_unit (by positivity) fun e he => ?_; rw [fderiv_sub_const]
  exact (kernelPartial hκ hB hK (fun j => (hη j).le) b e he).trans (mul_le_mul_of_nonneg_right
    (hC.trans (le_add_of_nonneg_right (by positivity))) (Real.exp_pos _).le)

theorem linearBlockPart_zero (Q : ColdHalfLaw) (Y : F.Cell) (V : F.GaugeField F.top) : Q.linearBlockPart Y 0 V = 0 := by
  simp [ColdHalfLaw.linearBlockPart, chartedSlope, BondCoordinates.toImaginary_zero]
theorem linearBlockPart_eq (Q : ColdHalfLaw) (Y : F.Cell) :
    Q.linearBlockPart Y = fun η V => Q.blockExponent Y η V + Q.blockGapTerms Y η V := by
  funext η V
  simp only [ColdHalfLaw.linearBlockPart, ColdHalfLaw.blockExponent, interpolatedBlockExponent, ColdHalfLaw.blockGapTerms]
  ring
end SmoothIncrementBounds
open SmoothIncrementBounds in
theorem smoothIncrementBounds_holds (hK : costKernelBoundsStatement) (hF : interpolatedFramesStatement)
    (hP : interpolatedPartsSmoothStatement) : smoothIncrementBounds := by
  obtain ⟨B, hB, hKt⟩ := hK
  obtain ⟨_, _, _, hFt⟩ := hF
  have hp : EventuallyInParameters fun T => 0 < T.κ ∧ 0 ≤ T.Cs ∧ 0 ≤ T.coupling :=
    .of_floors (fun _ => 0) 0 0 fun _ h c _ x => ⟨h.κ_pos, c, x⟩
  refine ⟨fun U => B U + |U.Cs|, fun U => add_nonneg (hB U).le (abs_nonneg _), (hp.and (hKt.and (hFt.and hP))).mono ?_⟩
  rintro T ⟨⟨hκ, hs, hx⟩, hkt, hft, hpt⟩ t x f F V Y hst _
  let Q := coldHalfLawAt T x f; let U := parametersBeforeSide T
  have hb := (hB U).le; have hx0 := hx.trans hst.coupling_le
  obtain ⟨hc, hsc, hg, -⟩ := hkt t x f F V Y hst
  have hle : B U ≤ B U + |U.Cs| := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨kernelMove hκ hx0 hb hle le_rfl hc (Q.blockCost Y 0 V), ?_,
    fun i back => by simpa using kernelMove hκ hx0 hb hle le_rfl (hsc i back).1 0⟩
  have hone := (hft t x hst.coupling_le).one_torus F V 1 hst.torus hst.small_curvature zero_le_one le_rfl
  have hparts := hpt t x F V 1 hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl
  have hd (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) : ContDiffAt ℝ 1 (fun ζ =>
    Q.blockExponent Y ζ V) η := contDiffAt_top_of_joint (G := Q.blockExponent Y) (hparts.smooth 1 Y η 0 ![] ![] hη)
  have hg' (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
      ContDiffAt ℝ 1 (fun ζ => Q.blockGapTerms Y ζ V) η :=
    (contDiffAt_top_of_joint (hg.smooth 0 ![] ![] η hη)).of_le (by norm_num)
  change IsMoveWithGradient T.ballRadius x T.κ (B U + |T.Cs|) (B U + |T.Cs|) Y (fun η => Q.linearBlockPart Y η V)
  rw [linearBlockPart_eq Q Y, abs_of_nonneg hs]
  refine ⟨fun η hη => ((hd η fun b => (hη b).le).add (hg' η fun b => (hη b).le)).contDiffWithinAt,
    exists_bound_on_ball fun η hη => ((hd η hη).add (hg' η hη)).continuousAt, fun η hη b => ?_⟩
  have hcl := fun b => (hη b).le
  refine bondGradNorm_le_of_unit (by positivity) fun e he => ?_
  rw [fderiv_fun_add ((hd η hcl).differentiableAt (by norm_num)) ((hg' η hcl).differentiableAt (by norm_num)),
    _root_.add_apply]
  have h := hone.exponent.deriv_top_partial Y η b e 0 ![] ![] hη (by norm_num) (fun i => i.elim0) he
  rw [StepDensities.bondDeriv_of_order_zero] at h
  have hspan := (bondSpanWithCell_bounds Y (enclosingCell b.1.1) ![]).2.1
  rw [PatchLocality.cellSupDist_comm] at hspan
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (exp_bound (b := b) hκ (by norm_num) hspan) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add h₁ (kernelPartial hκ hb hg (fun j => (hη j).le) b e he)).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hb (mul_nonneg hx0 (Real.sqrt_nonneg (localSqNorm T.κ Y η))))
    (Real.exp_pos (-(2 ^ 5 * T.κ * bondDistToCell Y b))).le]
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation ConvexObservables
theorem expectationBounded (hLaw : normalizedBallLawIsProbabilityStatement) (hFB : interpolatedFramesStatement) :
    ResponseInTheExpansion.expectationBoundedStatement := by
  obtain ⟨Cm, Cz, Cr, hP⟩ := hFB; refine EventuallyInParameters.mono_ordered hP ?_
  intro T hDr hPT t x f F V g M hst hg
  have hc := (ResponseInTheExpansion.singleColdLaw_bounds (hPT t x hst.coupling_le) hst).1
  have hL := KernelSlots.law_of_convex_extension hLaw (StepParameters.ballRadius_pos_of hDr.σ_pos) hDr.cutoff hc
  letI := hL.isProbability
  have h := norm_integral_le_of_norm_le_const (f := g) (C := M) (hL.ae_mem_ball.mono fun η hη => hg η hη)
  rwa [hL.integral_eq, probReal_univ, mul_one, Real.norm_eq_abs] at h
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames WeightedResponses Interpolation TorusComparison
open WeightedResponses.KernelSlots ConvexObservables SmoothSlices
open WeightedResponses.SumBounds (openBondBall isOpen_openBondBall)
open scoped Topology
open Estimates (fieldDeriv)
/-- The two slope estimates have the same geometric decay. Absorb the
constant contribution using the lower bound on the growth factor. -/
private theorem combineSlotSlopes {A B C a D E x M : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hbc : B + A ≤ C)
    (ha : 1 ≤ a) (hm : a ≤ Real.sqrt x * M) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    A * a * (D * E) + B * D * E ≤ Real.sqrt x * (C * D) * E * M := by
  have h : A * a + B ≤ C * (Real.sqrt x * M) := by
    refine le_trans ?_ (mul_le_mul hbc hm (zero_le_one.trans ha) hC)
    rw [add_mul, add_comm (B * a)]; exact add_le_add le_rfl (le_mul_of_one_le_right hB ha)
  rw [mul_assoc B, ← add_mul]; exact (mul_le_mul_of_nonneg_right h (mul_nonneg hD hE)).trans_eq (by ring)

theorem smoothIncrementsAreSlots (hLaw : normalizedBallLawIsProbabilityStatement)
    (hTwo : Calculus.IteratedFDerivParamDiff) (hCost : costKernelBoundsStatement)
    (hSm : interpolatedPartsSmoothStatement) (hFB : interpolatedFramesStatement)
    (hG : CubicTorusCellGeometry) : SmoothIncrementsAreSlots := by
  obtain ⟨B, hB, hK⟩ := hCost
  obtain ⟨Cq, hCq, hL⟩ := growthLaws hFB hLaw hG
  obtain ⟨_, _, _, hP⟩ := hFB
  let C (U : StepParameters) := Cq (sizeParameters U) 1 + 1 + (B U + |U.Cs|)
  have hp : EventuallyInParameters fun T => 0 ≤ T.Cs := .of_floors (fun _ => 0) 0 0 fun _ _ hs _ _ => hs
  refine ⟨Cq, C, fun U q => (hCq U q).le, fun U =>
    add_pos (add_pos (hCq _ _) one_pos) (add_pos_of_pos_of_nonneg (hB _) (abs_nonneg _)), ?_⟩
  refine (hL.and (hK.and (hP.and (hSm.and hp)))).mono ?_
  rintro T ⟨hl, hk, hpt, hsm, hCs⟩ t x f F V Y hst _
  let U := parametersBeforeSide T; let Q := coldHalfLawAt T x f
  have h := hl t x f F V Y hst; have hb := (hB U).le
  have hm : Cq (sizeParameters T) 1 + 1 ≤ C U := le_add_of_nonneg_right (add_nonneg hb (abs_nonneg _))
  have hbc : B U + T.Cs ≤ C U :=
    (add_le_add le_rfl (le_abs_self T.Cs)).trans (le_add_of_nonneg_left (add_nonneg (hCq _ _).le zero_le_one))
  have hle : B U ≤ C U := (le_add_of_nonneg_right hCs).trans hbc
  have hC := hb.trans hle; have hx : 0 < x := zero_lt_one.trans_le h.coupling
  have h00 (b : FrameChordBond F) : ‖(0 : StepVariable (finiteCells F)) b‖ ≤ Q.ballRadius := by
    simpa using h.radius.le
  obtain ⟨kc, ks, kg, -⟩ := hk t x f F V Y hst
  have slot {G : AboveFrames F} {D : ℝ} (hD : 0 ≤ D)
      (h0 : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
        1 ≤ k → k ≤ 3 → AreUnitVectors X → |fieldDeriv G V c X 0| ≤ D * spanWeight T.κ Y c)
      (hs : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
        (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
        ContDiffAt ℝ 4 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
          G q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η))
      (hd : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 3 →
        AreUnitVectors X → ∀ η, (∀ b, ‖η b‖ < Q.ballRadius) → ∀ b (u : BondVector), ‖u‖ = 1 →
        |fderiv ℝ (fieldDeriv G V c X) η (Pi.single b u)| ≤ Real.sqrt x * (D * spanWeight T.κ Y c) *
          bondWeight T.κ Y b * weightedBallGrowth T.κ x Y η) :
      IsSmoothSlotOfSize T x f (Cq (sizeParameters T)) (C U) D Y G V := by
    obtain ⟨hslot, hmean⟩ := h.slopeSlot (n := 3) (K := G) (by decide) le_rfl hD hs hd
    refine ⟨hslot, fun k c X hk0 hk hX => ?_⟩
    have hdiff := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hmean k c X hk hX))
    have hu := mul_le_mul_of_nonneg_right hm (mul_nonneg hD (Real.exp_pos (-(2 ^ 5 * T.κ * bondSpan Y c))).le)
    rw [add_mul, one_mul, ← mul_assoc (C U)] at hu
    exact hdiff.trans ((add_le_add le_rfl (h0 k c X hk0 hk hX)).trans hu)
  have move (G : AboveFrames F) (hG : HasDecayingKernels Q.ballRadius (B U) (2 ^ 7 * Q.rate) Y G V) :
      IsSmoothSlotOfSize T x f (Cq (sizeParameters T)) (C U) (C U * x ^ (-(1 / 2) : ℝ)) Y
        (fun η W => G η W - G 0 W) V := by
    refine slot (by positivity) (fun k c X _ _ _ => ?_) (fun k c X η hη => ?_) ?_
    · simp only [fieldDeriv, sub_self, ZeroFamilyRegular.bondDeriv_zero, abs_zero]
      unfold spanWeight; positivity
    · exact (hG.smooth k c X η hη).sub
        (ContDiffAt.comp (f := Prod.fst) (g := fun τ => G 0 (leftTranslate (bondSpread c X τ) V))
          (0, η) (contDiffAt_alongSpread (hG.smooth k c X 0 h00)) contDiffAt_fst)
    intro k c X hk hX η hη b u hu
    have he : fieldDeriv (fun ζ W => G ζ W - G 0 W) V c X =ᶠ[𝓝 η]
        fun ζ => fieldDeriv G V c X ζ - fieldDeriv G V c X 0 := by
      filter_upwards [(isOpen_openBondBall _).mem_nhds (show η ∈ openBondBall _ Q.ballRadius from hη)]
        with ζ hζ
      have hk' : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
      have h₁ := (contDiffAt_alongSpread (hG.smooth k c X ζ fun i => (hζ i).le)).of_le hk'
      have h₀ := (contDiffAt_alongSpread (hG.smooth k c X 0 h00)).of_le hk'
      exact congrArg (fun A => A (fun l => Pi.single l 1)) (iteratedFDeriv_sub_apply (i := k) h₁ h₀)
    rw [he.fderiv_eq, fderiv_sub_const]
    exact (kernelSlope (Q := Q) h.rate hb hG c X hk hX η hη b u hu).trans
      (scaledKernelSlope hx hb hle (Real.exp_pos _).le (Real.exp_pos _).le (one_le_weightedBallGrowth _ _ _ _))
  refine ⟨move _ kc, slot hC ?_ ?_ ?_, fun i back => slot hC ?_ (ks i back).1.smooth ?_⟩
  · intro k c X _ _ _; change |bondDeriv (Q.linearBlockPart Y 0) V c X| ≤ _
    rw [(funext (SmoothIncrementBounds.linearBlockPart_zero Q Y)), ZeroFamilyRegular.bondDeriv_zero, abs_zero]
    exact mul_nonneg hC (Real.exp_pos _).le
  · have hs := hsm t x F V 1 hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl
    rw [SmoothIncrementBounds.linearBlockPart_eq Q Y]
    exact fun k c X η hη => (hs.smooth 4 Y η k c X hη).add (kg.smooth k c X η hη)
  · intro k c X hk hX η hη b u hu
    have hs := hsm t x F V 1 hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl
    have hE := ((hpt t x hst.coupling_le).one_torus F V 1 hst.torus hst.small_curvature zero_le_one le_rfl).exponent
    have he : fieldDeriv (Q.linearBlockPart Y) V c X =ᶠ[𝓝 η]
        fun ζ => fieldDeriv (Q.blockExponent Y) V c X ζ + fieldDeriv (Q.blockGapTerms Y) V c X ζ := by
      rw [SmoothIncrementBounds.linearBlockPart_eq Q Y]
      filter_upwards [(isOpen_openBondBall _).mem_nhds (show η ∈ openBondBall _ Q.ballRadius from hη)] with ζ hζ
      have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      have h₁ := (contDiffAt_alongSpread (G := Q.blockExponent Y) (hs.smooth 3 Y ζ k c X fun i => (hζ i).le)).of_le hk'
      have h₂ := (contDiffAt_alongSpread (kg.smooth k c X ζ fun i => (hζ i).le)).of_le (hk'.trans (by norm_num))
      exact congrArg (fun A => A (fun l => Pi.single l 1)) (iteratedFDeriv_add_apply (i := k) h₁ h₂)
    have comm (G : AboveFrames F)
        (hs : ContDiffAt ℝ 4 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
          G q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η)) :=
      hTwo (Fin k → ℝ) (StepVariable (finiteCells F)) k
        (fun q => G q.2 (leftTranslate (bondSpread c X q.1) V)) η (fun i => Pi.single i 1)
        (hs.of_le (by exact_mod_cast (show k + 1 ≤ 4 by omega)))
    have h1 := comm (Q.blockExponent Y) (hs.smooth 4 Y η k c X fun i => (hη i).le)
    have h2 := comm (Q.blockGapTerms Y) (kg.smooth k c X η fun i => (hη i).le)
    have ha : |fderiv ℝ (fieldDeriv (Q.blockExponent Y) V c X) η (Pi.single b u)| ≤
        T.Cs * (x * Real.sqrt (localSqNorm T.κ Y η) + 1) * (spanWeight T.κ Y c * bondWeight T.κ Y b) := by
      refine (congrArg abs (h1.2 (Pi.single b u))).le.trans
        ((hE.deriv_top_partial Y η b u k c X hη hk hX hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      obtain ⟨w₁, w₂, -⟩ := bondSpanWithCell_bounds Y (enclosingCell b.1.1) c
      rw [PatchLocality.cellSupDist_comm] at w₂; exact PartsSizes.exp_decay_split_two h.rate w₁ w₂
    have d₁ : DifferentiableAt ℝ (fieldDeriv (Q.blockExponent Y) V c X) η := h1.1.differentiableAt (by norm_num)
    have d₂ : DifferentiableAt ℝ (fieldDeriv (Q.blockGapTerms Y) V c X) η := h2.1.differentiableAt (by norm_num)
    rw [he.fderiv_eq, fderiv_fun_add d₁ d₂, _root_.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add ha (kernelSlope (Q := Q) h.rate hb kg c X hk hX η hη b u hu)).trans ?_)
    let a := x * Real.sqrt (localSqNorm T.κ Y η) + 1; have h1a : 1 ≤ a := le_add_of_nonneg_left (by positivity)
    exact combineSlotSlopes hb hC hbc h1a (growth_sqrt h.rate.le h.coupling Y η) (Real.exp_pos _).le (Real.exp_pos _).le
  · intro k c X h1 hk hX
    exact ((ks i back).2 k c X h1 hk hX).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  · intro k c X hk hX η hη b u hu
    refine (kernelSlope (Q := Q) h.rate hb (ks i back).1 c X hk hX η hη b u hu).trans ?_
    have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr h.coupling
    have h2 := one_le_weightedBallGrowth T.κ x Y η
    rw [← one_mul (B U * spanWeight Q.rate Y c), ← mul_one (1 * _ * _)]
    gcongr <;> exact le_rfl
end YangMills.Construction.ResponseInTheExpansion
