import YangMills.Expansion.Coupling.DensityOfTheStepIsAnalyticAtParametersProof
import YangMills.Expansion.Observables.FamilyAtANearFlatTopProof
noncomputable section
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames Interpolation Calculus
-- Lines
variable {F : BlockFrame}
def chartLine (E : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (b : F.Site F.depth × Fin 4) (X : imaginaryQuaternions)
    (τ : ℝ) : ℝ := E fun x i => w x i + τ • directionCoordinate (Sum.inl (b.1, b.2, X) : ChartDirection F) x i
theorem iteratedFDeriv_comp_sum {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (k : ℕ) :
    iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => φ (∑ l, σ l)) 0 (fun l => Pi.single l 1) = iteratedDeriv k φ 0 := by
  let g : (Fin k → ℝ) →L[ℝ] ℝ := ∑ l, ContinuousLinearMap.proj l
  have hg (σ) : g σ = ∑ l, σ l := by simp [g]
  have e : (φ ∘ g) = fun σ : Fin k → ℝ => φ (∑ l, σ l) := funext fun σ => by simp [hg]
  have hd : ContDiffAt ℝ k φ (g 0) := by rw [map_zero]; exact hφ.contDiffAt
  rw [← e, IteratedDerivative.iteratedFDeriv_comp_linearAt g hd,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, iteratedDeriv_eq_iteratedFDeriv]
  congr 1; funext m; simp [hg]
/-- Repeated differentiation in one chart coordinate is the pullback of
the corresponding energy kernel along addition of the parameters. -/
theorem cellEnergyShare_line_bounds {a δ : ℝ} {Y : F.Cell}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top} {Ck : ℕ → ℝ}
    (hk : ∀ (k : ℕ) (q : Fin k → ChartDirection F), AnalyticAt ℝ (cellEnergyAlong a Y w V q) 0 ∧
      (1 ≤ k → (∀ l, ‖directionVector (q l)‖ = 1) →
        |cellEnergyKernel a Y w V q| ≤ Ck k * Real.exp (-(δ * directionReach Y q))))
    (b : F.Site F.depth × Fin 4) {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {k : ℕ} (h : 1 ≤ k) :
    AnalyticAt ℝ (chartLine (fun u => cellEnergyShare a Y u V) w b X) 0 ∧
      |iteratedDeriv k (chartLine (fun u => cellEnergyShare a Y u V) w b X) 0| ≤
        Ck k * Real.exp (-(δ * cellSupDist Y (enclosingCell b.1))) := by
  let q : ChartDirection F := Sum.inl (b.1, b.2, X)
  let φ := chartLine (fun u => cellEnergyShare a Y u V) w b X
  have pull (j : ℕ) : cellEnergyAlong a Y w V (fun _ : Fin j => q) = fun σ => φ (∑ l, σ l) := funext fun σ => by
    have e : leftTranslate (fun y i => ∑ l, σ l • directionMove q y i) V = V := by
      funext y i; simp [q, leftTranslate, directionMove, TorusFields.expUnit_zero]
    unfold cellEnergyAlong; rw [e]
    simp only [φ, chartLine, ← Finset.sum_smul] <;> rfl
  have han : AnalyticAt ℝ φ 0 := by
    have e : φ = cellEnergyAlong a Y w V (fun _ : Fin 1 => q) ∘
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) := funext fun τ => by
      simp [pull]
    exact e.symm ▸ AnalyticAt.comp (hk 1 _).1 (ContinuousLinearMap.analyticAt _ _)
  refine ⟨han, ?_⟩
  have hd := (hk k (fun _ => q)).2 h (fun _ => hX); have : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
  have hr : directionReach Y (fun _ : Fin k => q) = cellSupDist Y (directionCell q) :=
    Finset.sup_const Finset.univ_nonempty _
  rwa [cellEnergyKernel, pull, iteratedFDeriv_comp_sum han, hr] at hd
theorem abs_sub_le_sum_of_line_derivs {E : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → ℝ}
    {D : Set (F.Site F.depth → Fin 4 → imaginaryQuaternions)}
    {B₁ : F.Site F.depth × Fin 4 → ℝ} {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (S : Finset (F.Site F.depth × Fin 4)) (hline : ∀ u ∈ D, ∀ b ∈ S, ∀ X : imaginaryQuaternions, ‖X‖ = 1 →
      AnalyticAt ℝ (chartLine E u b X) 0 ∧ |deriv (chartLine E u b X) 0| ≤ B₁ b)
    (hoff : ∀ b, b ∉ S → w' b.1 b.2 = w b.1 b.2) (hseg : ∀ u : F.Site F.depth → Fin 4 → imaginaryQuaternions,
      (∀ z i, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ u z i = w z i + θ • (w' z i - w z i)) → u ∈ D) :
    |E w' - E w| ≤ ∑ b ∈ S, B₁ b * ‖w' b.1 b.2 - w b.1 b.2‖ := by
  classical
  refine IteratedDerivative.abs_sub_le_sum_of_coordinate_moves (fun u => E fun z i => u (z, i))
    (fun b => w b.1 b.2) (fun b => w' b.1 b.2) B₁ S (D := {u | (fun z i => u (z, i)) ∈ D}) hoff
    (fun u hu => hseg _ fun z i => hu (z, i)) ?_
  intro u b hb X hX t ht hstay
  let move (r : ℝ) := fun z i => u (z, i) + r • directionCoordinate (Sum.inl (b.1, b.2, X) : ChartDirection F) z i
  have hk (r : ℝ) (hr₀ : 0 ≤ r) (hrt : r ≤ t) :=
    hline (move r) (by simpa only [Set.mem_ofPred_eq, curry_add_smul_single_bond, move] using hstay r ⟨hr₀, hrt⟩)
      b hb X hX
  let φ (r : ℝ) := E (move r)
  have shift (θ) : chartLine E (move θ) b X = fun τ => φ (θ + τ) := funext fun τ => by
    simp only [chartLine, φ, move, add_smul, add_assoc]
  have hder (θ) (hθ : θ ∈ Set.Icc (0 : ℝ) t) : HasDerivWithinAt φ (deriv φ θ) (Set.Icc 0 t) θ := by
    have h := (hk θ hθ.1 hθ.2).1; rw [shift] at h
    exact (Calculus.contDiffAt_of_comp_add_left (g := φ) (k := 1)
      h.contDiffAt).differentiableAt one_ne_zero |>.hasDerivAt.hasDerivWithinAt
  have hbound (θ) (hθ : θ ∈ Set.Ico (0 : ℝ) t) : ‖deriv φ θ‖ ≤ B₁ b := by
    have h := (hk θ hθ.1 hθ.2.le).2; rwa [shift, deriv_comp_const_add, add_zero, ← Real.norm_eq_abs] at h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) hder hbound t (Set.right_mem_Icc.2 ht)
  simpa only [sub_zero, Real.norm_eq_abs, φ, move, zero_smul, add_zero, curry_add_smul_single_bond] using hmv
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ChartTransfer
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison WeightedResponses
variable {F F' : BlockFrame}
structure PairFloors (T : StepParameters) : Prop where
  ordered : T.IsOrdered
  side_ge : 2 ^ 40 ≤ T.L
  Ct_pos : 0 < T.Ct
  δ₂_pos : 0 < T.chainParams.δ₂
  rate_le : 2 ^ 10 * T.κ ≤ T.chainParams.δ₂ / 8
  blockIndex_ge : 16 ≤ T.blockIndex
  far : ∀ q : ℕ, T.blockIndex ≤ q → 64 * T.Ct * Real.exp (-(T.chainParams.δ₂ / 8 * q)) ≤ 1
  room_le : (T.Ct + 1) * T.σ ≤ 1 / (64 * (T.L : ℝ))
  σ_le : T.σ ≤ T.chainParams.σA
  n₀_ge : 64 ≤ T.n₀
  coupling_ge : 2 / T.a ≤ T.coupling

def chartPoint (T : ColdStepAtMirrorFrames.StepParameters) (x : ℝ) (V : F.GaugeField F.top) {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (ζ : BondField ι) : F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  interpolatedCoords 1 T.a T.chainParams.ρA (frameRadius x) V (toTorus j ζ)
def frameGap (T : ColdStepAtMirrorFrames.StepParameters) (q : ℕ) : ℝ := T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ / 8 * q))
structure TorusPairData (T : ColdStepAtMirrorFrames.StepParameters) (x : ℝ) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell)
    (Y' : F'.Cell) (q : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
    (j' : ι → (FrameChordBond F')) : Prop extends PairFloors T where
  torus : IsBlockTorus T.L F
  torus' : IsBlockTorus T.L F'
  depth_eq : F'.depth = F.depth
  one_le_half : 1 ≤ q / 2
  extent_gt : ∀ i, 2 * q + 2 < F.extent i
  two_le_extent : ∀ i, 2 ≤ F.extent i
  two_le_extent' : ∀ i, 2 ≤ F'.extent i
  agreeOnBall_half : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' (q / 2)
  short : IsShortPairing Y Y' q j j'
  small : InterpolatedFrameSmall 1 T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) V
  small' : InterpolatedFrameSmall 1 T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) V'
  close : ∀ ζ, CoordinatesCloseOnBall F.blockSide Y Y' (q / 2) (frameGap T q)
    (chartPoint T x V j ζ) (chartPoint T x V' j' ζ)
  gap_le : 64 * T.Ct * Real.exp (-(T.chainParams.δ₂ / 8 * q)) ≤ 1

theorem eventually_pairFloors : EventuallyInParameters PairFloors :=
  fun a ha => by
    refine ⟨2 ^ 40, fun L hL hL0 c hc => ⟨1, fun Ct hCt => ?_⟩⟩
    have hδ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
    refine ⟨c.δ₂ / 2 ^ 13, by positivity, fun κ hκ hκ' => ⟨1, one_pos, fun η₃ hη₃ hη₃₁ _ => ?_⟩⟩
    have hCt0 : 0 < Ct := by linarith
    obtain ⟨M, hM⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0 (64 * Ct) 0
      (by positivity : 0 < c.δ₂ / 8) one_pos
    refine ⟨max 16 M, fun n hn => ?_⟩
    have hg (q : ℕ) (hq : n ≤ q) : 64 * Ct * Real.exp (-(c.δ₂ / 8 * q)) ≤ 1 := by
      simpa only [pow_zero, mul_one] using (hM q ((le_of_max_le_right hn).trans hq)).le
    have hσA : 0 < c.σA := hc.positivity.2.2.2.1
    refine ⟨min c.σA (1 / (64 * (L : ℝ) * (Ct + 1))), lt_min hσA (by positivity),
      fun σ hσ hσ' p hp => ⟨0, fun Cs _ E hE =>
        ⟨64, fun n₀ hn₀ => ⟨0, fun CE _ => ⟨2 / a, fun x hx => ?_⟩⟩⟩⟩⟩
    have h2 : σ ≤ 1 / (64 * (L : ℝ) * (Ct + 1)) := hσ'.trans (min_le_right _ _)
    have he : 1 / (64 * (L : ℝ)) = (Ct + 1) * (1 / (64 * (L : ℝ) * (Ct + 1))) := by field_simp
    refine ⟨⟨ha, hL, hc, hκ, hη₃, hη₃₁, hσ, hp, hE⟩, hL0, hCt0, hδ, ?_,
      (le_max_left _ _).trans hn, hg, he.symm ▸ mul_le_mul_of_nonneg_left h2 (by positivity),
      hσ'.trans (min_le_left _ _), hn₀, hx⟩
    linarith

theorem torusPairData_of_controlled {T : StepParameters} (fl : PairFloors T) {F F' : BlockFrame} {t : ℕ} {x : ℝ}
    (near : InterpolatedFramesControlledAt T t x)
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {q : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'}
    (st : InterpolatedComparisonSetting T t x 1 V V' Y Y' q j j' 0) : TorusPairData T x V V' Y Y' q j j' := by
  have torus {G : BlockFrame} (h : IsCubicTopTorus T.L t T.n₀ G) : IsBlockTorus T.L G := by
    obtain ⟨hL, _, n, hn, hn₀⟩ := h; exact ⟨hL, n, fl.n₀_ge.trans hn₀, hn⟩
  have h2 : 2 ≤ T.n₀ := (by decide : 2 ≤ 64).trans fl.n₀_ge
  have hF := st.top; have hF' := st.top'
  have hq16 := fl.blockIndex_ge.trans st.radius_le
  obtain ⟨hs, hs'⟩ := st.extent_bounds (by omega)
  refine ⟨fl, torus hF, torus hF', hF'.2.1.trans hF.2.1.symm, by omega,
    hs, hF.extent_ge h2, hF'.extent_ge h2, st.agree.mono (Nat.div_le_self q 2), st.short,
    (near.single F V 1 hF st.small zero_le_one le_rfl).2, (near.single F' V' 1 hF' st.small' zero_le_one le_rfl).2,
    ?_, fl.far q st.radius_le⟩
  have hodd : Odd F.blockSide := hF.1 ▸ fl.ordered.odd_L
  have hnear := st.closeOnHalfBall (r := q / 2) hodd hs near
    (mul_nonneg fl.Ct_pos.le fl.ordered.σ_pos.le) fl.δ₂_pos (by omega) (by omega)
  intro ζ h o i hh ho hb
  have hq' : WithinRadius q h := fun l => (hh l).trans (by exact_mod_cast Nat.div_le_self q 2)
  have eq := AreOffsetPaired.stepCoordinates_eq st.paired ζ i (hF.1.trans hF'.1.symm) hodd hs hs' hq' ho
  unfold chartPoint interpolatedCoords toTorus
  change stepCoordinates (extendByZero j Finset.univ ζ) _ _ = stepCoordinates (extendByZero j' Finset.univ ζ) _ _ at eq
  rw [eq]; simp only [Submodule.coe_add, add_sub_add_right_eq_sub]
  simpa only [frameGap, div_mul_eq_mul_div] using! hnear h o i hh ho hb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ColdStepAtMirrorFrames.StepParameters} {x : ℝ} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {q : ℕ} {j : ι → (FrameChordBond F)}
  {j' : ι → (FrameChordBond F')}
theorem TorusPairData.odd_blockSide (P : TorusPairData T x V V' Y Y' q j j') : Odd F.blockSide :=
  P.torus.1.symm ▸ P.ordered.odd_L
theorem TorusPairData.odd_blockSide' (P : TorusPairData T x V V' Y Y' q j j') : Odd F'.blockSide :=
  P.torus'.1.symm ▸ P.ordered.odd_L
theorem frameGap_nonneg (P : TorusPairData T x V V' Y Y' q j j') : 0 ≤ frameGap T q := by
  exact mul_nonneg (mul_nonneg P.Ct_pos.le P.ordered.σ_pos.le) (Real.exp_pos _).le
private theorem chartPoint_bounds {G : BlockFrame} {T : ColdStepAtMirrorFrames.StepParameters}
    {x : ℝ} {W : G.GaugeField G.top} {ι : Type}
    [Fintype ι] [DecidableEq ι] {l : ι → ↥(chordBonds (finiteCells G))} (hl : Function.Injective l) {ζ : BondField ι}
    (hs : InterpolatedFrameSmall 1 T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) W) (hσ : 0 < T.σ)
    (hζ : ∀ i, ‖ζ i‖ ≤ T.ballRadius) :
    (∀ b ∈ chordBonds (finiteCells G), ‖chartPoint T x W l ζ b.1 b.2‖ ≤ T.Ct * T.σ + T.ballRadius) ∧
    IsSmallCurvature (3 / 4 * T.σ) (chartedField (chartPoint T x W l ζ) W) := by
  have hρ : 0 ≤ T.ballRadius := div_nonneg hσ.le (by norm_num)
  have hz := LocalCalculus.norm_pushforwardField_apply_le l hl ζ hρ hζ
  refine ⟨fun b hb => ?_, hs.small_curvature_nearby (toTorus l ζ) hz⟩
  exact (norm_add_le _ _).trans (add_le_add (hs.norm_le b hb) (ChartShift.norm_stepCoordinates_le _ hz hρ b.1 b.2))

theorem chartPoint_admissible {G : BlockFrame} {T : ColdStepAtMirrorFrames.StepParameters} {x : ℝ} {W : G.GaugeField G.top} {ι : Type}
    [Fintype ι] [DecidableEq ι] {l : ι → ↥(chordBonds (finiteCells G))} (hl : Function.Injective l) {ζ : BondField ι}
    (hs : InterpolatedFrameSmall 1 T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) W) (hσ : 0 < T.σ)
    (hζ : ∀ i, ‖ζ i‖ ≤ T.ballRadius) (hr : (T.Ct + 1) * T.σ ≤ 1 / (64 * (T.L : ℝ))) (hc : T.σ ≤ T.chainParams.σA) :
    IsAdmissibleChartPoint T.L T.chainParams.σA (chartPoint T x W l ζ) W := by
  obtain ⟨hn, hp⟩ := chartPoint_bounds (T := T) (x := x) hl hs hσ hζ
  refine ⟨fun b hb => (hn b hb).trans ?_, fun p h => (hp p h).trans_le (by linarith)⟩
  unfold StepParameters.ballRadius; linarith

theorem admissible_of_between (hM : ChartLipschitz.ChartedFieldLipschitz) (P : TorusPairData T x V V' Y Y' q j j')
    {ζ : BondField ι} (hζ : ∀ i, ‖ζ i‖ ≤ T.ballRadius) {u : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hu : ∀ z i, ‖u z i - chartPoint T x V j ζ z i‖ ≤ frameGap T q) (v : F.Site F.depth →
    Fin 4 → imaginaryQuaternions) (hv : ∀ z i, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ v z i = chartPoint T x V j ζ z i +
    θ • (u z i - chartPoint T x V j ζ z i)) : IsAdmissibleChartPoint T.L T.chainParams.σA v V := by
  obtain ⟨hn, hsmall⟩ := chartPoint_bounds (T := T) (x := x)
    P.short.isBoxPairing.injective_left P.small P.ordered.σ_pos hζ
  have h16 : 16 * frameGap T q ≤ T.σ := by
    unfold frameGap; nlinarith [mul_le_mul_of_nonneg_right P.gap_le P.ordered.σ_pos.le, P.ordered.σ_pos]
  have hmove (z) (i) : ‖v z i - chartPoint T x V j ζ z i‖ ≤ frameGap T q := by
    obtain ⟨θ, t0, t1, e⟩ := hv z i; rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0]
    exact (mul_le_of_le_one_left (norm_nonneg _) t1).trans (hu z i)
  refine ⟨fun b hb => ?_, fun p hp => ?_⟩
  · have h3 := hn b hb
    have h4 := (norm_sub_norm_le (v b.1 b.2) (chartPoint T x V j ζ b.1 b.2)).trans (hmove b.1 b.2)
    have hs := P.ordered.σ_pos
    suffices h5 : T.ballRadius + frameGap T q ≤ T.σ by nlinarith [P.room_le]
    · unfold StepParameters.ballRadius; linarith
  · have hc := (hM.2 F v (chartPoint T x V j ζ) V (frameGap T q) hmove (frameGap_nonneg P)).2 p
    linarith only [hsmall p hp, hc, h16, P.σ_le]
open Interpolation.CoordinateExtension in
theorem chartPoint_add_single (hE : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → ℝ) (ζ : BondField ι) (i : ι)
    (e : BondVector) (τ : ℝ) : hE (chartPoint T x V j (ζ + Pi.single i (τ • e))) =
      chartLine hE (chartPoint T x V j ζ) (j i).1 (toImaginary e) τ := by
  unfold chartPoint chartLine toTorus
  rw [← extendByZeroCLM_apply, map_add, extendByZeroCLM_apply, extendByZeroCLM_apply,
    extendByZero_single, if_pos (Finset.mem_univ i)]
  refine congrArg hE (funext fun z => funext fun k => ?_); simp only [interpolatedCoords]
  rw [Pi.single_smul, stepCoordinates_affine, add_assoc,
    ← ExponentConvexity.stepCoordinates_bondDirection (j i) e z k] <;> rfl
-- Values
def valueRate (T : StepParameters) : ℝ := T.chainParams.δ₂ / 8
theorem exp_half_radius_le (P : TorusPairData T x V V' Y Y' q j j') :
    Real.exp (-(T.chainParams.δ₁ * ((q / 2 : ℕ) : ℝ))) ≤ Real.exp (-(valueRate T * q)) := by
  have hq : (q : ℝ) ≤ 3 * ((q / 2 : ℕ) : ℝ) := by
    have := P.one_le_half
    exact_mod_cast (show q ≤ 3 * (q / 2) by omega)
  have hδ := P.δ₂_pos
  have hrate : valueRate T * 3 ≤ T.chainParams.δ₁ := by
    unfold valueRate; linarith [P.ordered.chain_admissible.inequalities.2.1]
  exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left hq
    (show 0 ≤ valueRate T by unfold valueRate; positivity)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrate (by positivity))))
theorem exp_mul_sum_norm_le_weight (P : TorusPairData T x V V' Y Y' q j j') (ζ : BondField ι) :
    Real.exp (-(valueRate T / 2 * q)) * ∑ i, ‖ζ i‖ ≤ Real.exp (-(4 * T.κ * q)) * weightedBondNorm T.κ Y j ζ := by
  unfold weightedBondNorm; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_; rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have hm : (j i) ∈ bondsNearCell Y q := (P.short.isBoxPairing.mem_left_iff (j i)).2 ⟨i, rfl⟩
  simp only [bondsNearCell, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hd : 2 * bondDistToCell Y (j i) ≤ q := by unfold bondDistToCell; exact_mod_cast hm
  have hκ := P.ordered.κ_pos
  have hκ2 : T.κ ≤ T.chainParams.δ₂ / 2 ^ 8 := by linarith [P.rate_le, P.δ₂_pos]
  unfold valueRate; nlinarith
abbrev ChartComparison (T : ColdStepAtMirrorFrames.StepParameters) :=
  ChartResponse.CellAndContourComparison T.a T.L T.chainParams
def CellEnergyKernels (T : ColdStepAtMirrorFrames.StepParameters) (Ck : ℕ → ℝ) : Prop :=
  ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
    IsBlockTorus T.L F → IsAdmissibleChartPoint T.L T.chainParams.σA w V →
    ∀ (Y : F.Cell) (k : ℕ) (q : Fin k → ChartDirection F), AnalyticAt ℝ (cellEnergyAlong T.a Y w V q) 0 ∧
      (1 ≤ k → (∀ l, ‖directionVector (q l)‖ = 1) →
        |cellEnergyKernel T.a Y w V q| ≤ Ck k * Real.exp (-(T.chainParams.δ₁ * directionReach Y q)))
private def TorusPairData.depthFintype (P : TorusPairData T x V V' Y Y' q j j') : Fintype (F.Site F.depth) :=
  BlockFrame.siteFintypeOfPos F P.odd_blockSide.pos (fun i => lt_of_lt_of_le (by decide) (P.two_le_extent i)) F.depth
theorem exp_neg_δ₁_le_one (P : TorusPairData T x V V' Y Y' q j j') (d : ℕ) :
    Real.exp (-(T.chainParams.δ₁ * d)) ≤ 1 := by
  exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity [P.ordered.chain_admissible.positivity.1]))
def valueConstant (T : StepParameters) (A B W : ℝ) : ℝ := A + B * W * (T.Ct * T.σ) + 1
theorem chartPoint_zero (T : ColdStepAtMirrorFrames.StepParameters) (x : ℝ) (V : F.GaugeField F.top) (j : ι → (FrameChordBond F)) :
    chartPoint T x V j (0 : BondField ι) = interpolatedCoords 1 T.a T.chainParams.ρA (frameRadius x) V 0 := by
  rw [chartPoint, toTorus, ← Interpolation.CoordinateExtension.extendByZeroCLM_apply, map_zero]
end YangMills.Construction.ChartTransfer
namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses
theorem scoreValueAndLipschitz (hT : ScoreRemainderExpansion) (a : ℝ) (ha : 1 ≤ a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ Q : ColdHalfLaw, Q.a = a → 2 / a ≤ Q.coupling →
      (∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, |Q.scoreRemainder r| ≤ M) ∧
      ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ r' ∈ Set.Icc (1 / 2 : ℝ) 1,
        |Q.scoreRemainder r - Q.scoreRemainder r'| ≤ M * |r - r'| := by
  obtain ⟨M₀, hb₀⟩ := hT.2 a ha 0
  obtain ⟨M₁, hb₁⟩ := hT.2 a ha 1
  let M := max 1 (max M₀ M₁); refine ⟨M, le_max_left _ _, fun Q hQa hQx => ⟨?_, @fun r hr r' hr' => ?_⟩⟩
  · intro r hr; have hz := (hb₀ Q hQa hQx).2 r hr; rw [iteratedDerivWithin_zero] at hz
    exact hz.trans ((le_max_left M₀ M₁).trans (le_max_right _ _))
  · have hd := (hb₁ Q hQa hQx).1.differentiableOn (by norm_num)
    have hb (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 1) : ‖derivWithin Q.scoreRemainder (Set.Icc (1 / 2) 1) u‖ ≤ M := by
      have h := (hb₁ Q hQa hQx).2 u hu; rw [iteratedDerivWithin_one] at h
      exact h.trans ((le_max_right M₀ M₁).trans (le_max_right _ _))
    exact Convex.norm_image_sub_le_of_norm_derivWithin_le hd hb (convex_Icc _ _) hr' hr
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison ChartTransfer SecondOrderMoves
variable {F F' : BlockFrame}
section Values
-- Scores
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ColdStepAtMirrorFrames.StepParameters} {x : ℝ} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {q : ℕ} {j : ι → (FrameChordBond F)}
  {j' : ι → (FrameChordBond F')}
def contourSize (T : ColdStepAtMirrorFrames.StepParameters) (x : ℝ) {G : BlockFrame} (W : G.GaugeField G.top) {ι : Type}
    [Fintype ι] [DecidableEq ι] (l : ι → ↥(chordBonds (finiteCells G))) (ζ : BondField ι)
    (c : G.Site G.top × Fin 4) : ℝ := ‖BlockAverages.contourAverage (chartedField (chartPoint T x W l ζ) W) c‖
theorem contourSize_mem_Icc (hCC : ChartedFieldContourBound) {G : BlockFrame}
    {T : ColdStepAtMirrorFrames.StepParameters} {x : ℝ} {W : G.GaugeField G.top}
    {l : ι → FrameChordBond G} (hl : Function.Injective l) (hG : Odd G.blockSide)
    (hGL : G.blockSide = T.L) (h2 : ∀ i, 2 ≤ G.extent i)
    (hs : InterpolatedFrameSmall 1 T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) W)
    (hσ : 0 < T.σ) (hr : (T.Ct + 1) * T.σ ≤ 1 / (64 * (T.L : ℝ))) (hc : T.σ ≤ T.chainParams.σA)
    {ζ : BondField ι} (hζ : ∀ i, ‖ζ i‖ ≤ T.ballRadius) (c : G.Site G.top × Fin 4) :
    1 / 2 ≤ contourSize T x W l ζ c ∧ contourSize T x W l ζ c ≤ 1 := by
  have hcoord := (chartPoint_admissible hl hs hσ hζ hr hc).coord_small
  have hL : (0 : ℝ) < T.L := hGL ▸ (by exact_mod_cast hG.pos)
  refine ColdStepAtMirrorFrames.GapTerms.norm_contourAverage_mem_shell hG _ W c fun h π hh => ?_
  refine (hCC G _ W _ hG h2 (by positivity) hcoord c h π hh).trans ?_; rw [hGL]
  field_simp; norm_num
private theorem cellBond_eq (Y : F.Cell) (i : Fin 4) (back : Bool) :
    cellBond Y i back = (Y + siteOfCoords F.top (if back then -(Pi.single i 1) else 0), i) := by
  cases back
  · simp [cellBond, BlockAverages.siteOfCoords_zero]
  · have hunit : (unitStep F.top i : F.Cell) = siteOfCoords F.top (Pi.single i 1) := rfl
    simp only [cellBond, if_true, sub_eq_add_neg, hunit, BlockAverages.siteOfCoords_neg]
private theorem cell_and_score_comparison (hCC : ChartedFieldContourBound) (hM : ChartLipschitz.ChartedFieldLipschitz)
    (P : TorusPairData T x V V' Y Y' q j j') {C : ℝ} {Ck : ℕ → ℝ} (hC : 0 ≤ C) (hCk : ∀ k, 0 < Ck k)
    {W : ℝ} (hwgt : letI := P.depthFintype
      ∑ b : F.Site F.depth × Fin 4, Real.exp (-(T.chainParams.δ₁ * cellSupDist (enclosingCell b.1) Y)) ≤ W)
    (hB : ChartComparison T C) (hK : CellEnergyKernels T Ck) (f : LocalFamily) {M : ℝ} (hM0 : 0 ≤ M)
    (lip : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ r' ∈ Set.Icc (1 / 2 : ℝ) 1,
      |(coldHalfLawAt T x f).scoreRemainder r - (coldHalfLawAt T x f).scoreRemainder r'| ≤ M * |r - r'|)
    (ζ : BondField ι) (hζ : ∀ i, ‖ζ i‖ ≤ T.ballRadius) :
    |cellEnergyShare T.a Y (chartPoint T x V j ζ) V - cellEnergyShare T.a Y' (chartPoint T x V' j' ζ) V'| ≤
      valueConstant T C (Ck 1) W * Real.exp (-(valueRate T * q)) ∧ ∀ (i : Fin 4) (back : Bool),
    |(coldHalfLawAt T x f).scoreRemainderAt (cellBond Y i back) (toTorus j ζ) V -
      (coldHalfLawAt T x f).scoreRemainderAt (cellBond Y' i back) (toTorus j' ζ) V'| ≤
      M * (5 * (T.L : ℝ) * frameGap T q) := by
  obtain ⟨Δ, hΔ, eq⟩ := twoChartsGlue F F' Y Y' (q / 2) _ _ _ P.odd_blockSide
    (fun i => by have := P.extent_gt i; omega) (frameGap_nonneg P) (P.close ζ)
  rw [P.torus.1] at eq
  let U := shiftCoordinates (chartPoint T x V j ζ) Δ
  have hu (z : F.Site F.depth) (i : Fin 4) : ‖U z i - chartPoint T x V j ζ z i‖ ≤ frameGap T q := by
    simp only [U, shiftCoordinates, add_sub_cancel_left]
    exact ChartShift.norm_stepCoordinates_le Δ hΔ (frameGap_nonneg P) z i
  obtain ⟨hw, hcontour⟩ := hB F F' U (chartPoint T x V' j' ζ) V V' Y Y' (q / 2) P.one_le_half
    P.torus P.torus' P.depth_eq
    (admissible_of_between hM P hζ hu _ fun z i => ⟨1, zero_le_one, le_rfl, by simp⟩)
    (chartPoint_admissible P.short.isBoxPairing.injective_right P.small' P.ordered.σ_pos hζ P.room_le P.σ_le)
    P.agreeOnBall_half eq
  constructor
  · -- The decaying first derivative is summable over the full chart.
    letI := P.depthFintype
    let w (b : F.Site F.depth × Fin 4) := Real.exp (-(T.chainParams.δ₁ * cellSupDist (enclosingCell b.1) Y))
    have hn := abs_sub_le_sum_of_line_derivs (E := fun u => cellEnergyShare T.a Y u V)
      (D := {u | IsAdmissibleChartPoint T.L T.chainParams.σA u V})
      (B₁ := fun b => Ck 1 * w b) (w := chartPoint T x V j ζ)
      (w' := U) Finset.univ
      (fun u hu b _ X hX => by
        obtain ⟨h1, h2⟩ := cellEnergyShare_line_bounds (fun k l => hK F u V P.torus hu Y k l) b hX le_rfl
        rw [iteratedDeriv_one, BlockLines.cellSupDist_comm Y] at h2
        exact ⟨h1, h2⟩)
      (fun b hb => (hb (Finset.mem_univ b)).elim) (fun u hv => admissible_of_between hM P hζ hu u hv)
    refine (abs_sub_le _ (cellEnergyShare T.a Y U V) _).trans ?_
    rw [abs_sub_comm (cellEnergyShare T.a Y _ V) (cellEnergyShare T.a Y U V), add_comm]
    have hgap := frameGap_nonneg P
    have hm := hn.trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (hu b.1 b.2) (mul_nonneg (hCk 1).le (Real.exp_pos _).le))
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hm
    refine (add_le_add (hw.trans (mul_le_mul_of_nonneg_left (exp_half_radius_le P) hC))
      (hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwgt (hCk 1).le) hgap))).trans ?_
    unfold valueConstant ChartTransfer.frameGap valueRate; rw [add_mul, add_mul, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le); exact le_of_eq (by ring)
  · intro i back
    have h₁ := contourSize_mem_Icc hCC P.short.isBoxPairing.injective_left P.odd_blockSide
      P.torus.1 P.two_le_extent P.small P.ordered.σ_pos P.room_le P.σ_le hζ (cellBond Y i back)
    have h₂ := contourSize_mem_Icc hCC P.short.isBoxPairing.injective_right P.odd_blockSide'
      P.torus'.1 P.two_le_extent' P.small' P.ordered.σ_pos P.room_le P.σ_le hζ (cellBond Y' i back)
    refine (lip _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left ?_ hM0); have h2 := P.one_le_half
    have hbox : WithinRadius (q / 2) (if back then -(Pi.single i 1) else (0 : Fin 4 → ℤ)) ∧
        WithinRadius (q / 2) ((if back then -(Pi.single i 1) else (0 : Fin 4 → ℤ)) + Pi.single i 1) := by
      cases back <;> constructor <;> intro l <;>
        by_cases hl : l = i <;> simp [hl] <;> omega
    have he := hcontour _ i hbox.1 hbox.2
    unfold contourSize; rw [cellBond_eq Y, cellBond_eq Y']
    have h3 := norm_contourAverage_sub_le hM P.odd_blockSide _ _ V (frameGap_nonneg P) hu
      ((Y + siteOfCoords F.top (if back then -(Pi.single i 1) else 0), i) : F.Site F.top × Fin 4)
    rw [P.torus.1] at h3; rw [← he, abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans h3

private def cellEnergyConstant (T : ColdStepAtMirrorFrames.StepParameters) (C : ℝ) (Ck : ℕ → ℝ) (W : ℝ) : ℝ :=
  bondMoveConstant (valueConstant T C (Ck 1) W) (2 * Ck 2) T.ballRadius
private def scoreConstant (T : ColdStepAtMirrorFrames.StepParameters) (M : ℝ) : ℝ := M * (5 * (T.L : ℝ) * (T.Ct * T.σ))
end Values
theorem smoothIncrementsOnTwoTori_holds (hFr : interpolatedFramesControlled)
    (hCh : ChartResponse.SharesAndContoursAgreeOnTwoTori) (hKB : CellEnergyKernelBound)
    (hTC : interpolatedSlopesCompareStatement) (hM : ChartLipschitz.ChartedFieldLipschitz)
    (hTS : ScoreRemainderExpansion) (hCC : ChartedFieldContourBound) : SmoothIncrementsOnTwoTori := by
  choose! N hN using CellCounting.bondsPerCellBounded_holds
  choose! W hW₀ hDecay using CellCounting.expDecaySumBounded_holds
  choose! Cc hCc using hCh
  choose! Kb hKb using hKB
  choose! M hTl using ResponseInTheExpansion.scoreValueAndLipschitz hTS
  let Cv : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T =>
    max (cellEnergyConstant T (Cc T.a T.L T.chainParams) (Kb T.a T.L T.chainParams) (W (N T.L) T.chainParams.δ₁))
      (max (scoreConstant T (M T.a)) (max (2 * M T.a) |T.Ct / 3|))
  have hCv0 (T) : 0 ≤ Cv T :=
    (abs_nonneg _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨Cv, hCv0, ?_⟩
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and hFr
    (EventuallyInParameters.and hTC eventually_pairFloors)) (fun T hT h => ?_)
  obtain ⟨frames, terms, fl⟩ := h; rw [(rfl : Cv (parametersBeforeSide T) = Cv T)]
  obtain ⟨cc0, cc⟩ := hCc T.a T.L T.chainParams hT.one_le_a hT.odd_L fl.side_ge hT.chain_admissible
  obtain ⟨kb0, kb⟩ := hKb T.a T.L T.chainParams hT.one_le_a hT.odd_L fl.side_ge hT.chain_admissible
  have hCb1 : cellEnergyConstant T (Cc T.a T.L T.chainParams) (Kb T.a T.L T.chainParams) (W (N T.L) T.chainParams.δ₁) ≤ Cv T :=
    le_max_left _ _
  have hCt1 : scoreConstant T (M T.a) ≤ Cv T := (le_max_left _ _).trans (le_max_right _ _)
  have hCl1 : T.Ct / 3 ≤ Cv T := (le_abs_self _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  constructor
  · intro t x f F V Y i back hs; let j : Fin 0 → FrameChordBond F := Fin.elim0
    have hsmall := ((frames t x hs.coupling_le).single F V 1 hs.torus hs.small_curvature zero_le_one le_rfl).2
    have hm := contourSize_mem_Icc hCC (fun ⦃e⦄ => e.elim0) (hs.torus.1 ▸ hT.odd_L)
      hs.torus.1 (hs.torus.extent_ge (le_trans (by decide : 2 ≤ 64) fl.n₀_ge))
      hsmall hT.σ_pos fl.room_le fl.σ_le (ζ := (0 : BondField (Fin 0)))
      (fun e => e.elim0) (cellBond Y i back) (l := j)
    unfold contourSize at hm; rw [ChartTransfer.chartPoint_zero] at hm
    refine ((hTl T.a hT.one_le_a).2 (coldHalfLawAt T x f) rfl (fl.coupling_ge.trans hs.coupling_le)).1 _ hm |>.trans ?_
    rw [le_div_iff₀' (by norm_num)]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  intro t x f F F' V V' Y Y' q ι _ _ j j' ζ hs hs' _ hag hn hq hζ
  have st : InterpolatedComparisonSetting T t x 1 V V' Y Y' q j j' 0 :=
    ⟨hs.coupling_le, ⟨zero_le_one, le_rfl⟩, hs.torus, hs'.torus, hs.small_curvature, hs'.small_curvature,
      hag, hq, hn, fun i => by simp⟩
  have P := torusPairData_of_controlled fl (frames t x hs.coupling_le) st
  have hW : 0 ≤ weightedBondNorm T.κ Y j ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hQ : 0 ≤ weightedBondNormSq T.κ Y j ζ := Finset.sum_nonneg fun _ _ => by positivity
  have he : 0 < Real.exp (-(4 * T.κ * q)) := Real.exp_pos _
  have hx : 2 / T.a ≤ x := fl.coupling_ge.trans hs.coupling_le
  have ha : 0 < T.a := by linarith [hT.one_le_a]
  have hx0 : 0 ≤ x := by linarith [(show 0 ≤ 2 / T.a by positivity)]
  obtain ⟨hM1, hTail⟩ := hTl T.a hT.one_le_a; have hLip := (hTail (coldHalfLawAt T x f) rfl hx).2
  letI := P.depthFintype
  have hweight := hDecay (N T.L) _ hT.chain_admissible.positivity.1 F (F.Site F.depth × Fin 4)
    (fun b => enclosingCell b.1) (hN T.L hT.odd_L F P.torus.1 _ id Function.injective_id) Y
  have cmp := cell_and_score_comparison hCC hM P cc0.le kb0 hweight cc kb f (zero_le_one.trans hM1) hLip
  refine ⟨?_, ?_, fun i back => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCb1 hW) he.le)
    let Ck := Kb T.a T.L T.chainParams; let wall := W (N T.L) T.chainParams.δ₁
    have hK : CellEnergyKernels T Ck := kb
    have hw : 0 ≤ wall := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hweight
    have hCt := P.Ct_pos; let E := fun u => cellEnergyShare T.a Y u V
    let E' := fun u => cellEnergyShare T.a Y' u V'
    have hρ := StepParameters.ballRadius_pos_of P.ordered.σ_pos
    have hK₀ : 0 < valueConstant T (Cc T.a T.L T.chainParams) (Ck 1) wall := by
      unfold valueConstant; positivity [P.ordered.σ_pos, (show 0 < Ck 1 from kb0 1)]
    have hA : 0 ≤ 2 * Ck 2 := mul_nonneg (by norm_num) (kb0 2).le
    have h := abs_sub_zero_le_of_exp_small
      (g := fun ζ => E (chartPoint T x V j ζ) - E' (chartPoint T x V' j' ζ)) (q := q) hρ hK₀ hA
      (show 0 ≤ valueRate T from div_nonneg P.δ₂_pos.le (by norm_num))
      (fun ζ hζ => (cmp ζ (fun i => (hζ i).le)).1)
      (fun ζ hζ i e he => by
        have hX : ‖toImaginary e‖ = 1 := by rw [ImaginaryCoordinates.norm_toImaginary, he]
        have e1 : (fun τ : ℝ => E (chartPoint T x V j (ζ + Pi.single i (τ • e))) -
            E' (chartPoint T x V' j' (ζ + Pi.single i (τ • e)))) =
            fun τ => chartLine E (chartPoint T x V j ζ) (j i).1 (toImaginary e) τ -
              chartLine E' (chartPoint T x V' j' ζ) (j' i).1 (toImaginary e) τ := funext fun τ => by
          rw [chartPoint_add_single E ζ i e τ, chartPoint_add_single E' ζ i e τ]
        have s1 := chartPoint_admissible P.short.isBoxPairing.injective_left P.small P.ordered.σ_pos
          (fun i => (hζ i).le) P.room_le P.σ_le
        have s2 := chartPoint_admissible P.short.isBoxPairing.injective_right P.small' P.ordered.σ_pos
          (fun i => (hζ i).le) P.room_le P.σ_le
        obtain ⟨a1, d1⟩ := cellEnergyShare_line_bounds (hK F _ V P.torus s1 Y) (j i).1 hX (k := 2) (by decide)
        obtain ⟨a2, d2⟩ := cellEnergyShare_line_bounds (hK F' _ V' P.torus' s2 Y') (j' i).1 hX (k := 2) (by decide)
        refine e1.symm ▸ ⟨a1.contDiffAt.sub a2.contDiffAt, ?_⟩
        rw [iteratedDeriv_fun_sub a1.contDiffAt a2.contDiffAt, two_mul]
        exact (abs_sub _ _).trans (add_le_add (d1.trans (mul_le_of_le_one_right (kb0 2).le (exp_neg_δ₁_le_one P _)))
          (d2.trans (mul_le_of_le_one_right (kb0 2).le (exp_neg_δ₁_le_one P _))))) hζ
    simp only [chartPoint_zero] at h; rw [mul_assoc (bondMoveConstant _ _ _)] at h
    unfold ColdHalfLaw.blockIncrement; rw [sub_sub_sub_comm, mul_left_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (exp_mul_sum_norm_le_weight P ζ) (by unfold bondMoveConstant; positivity))
  · have tc := terms t x 1 F F' V V' Y Y' q ι j j' 0 st
    simp only [BlockAverages.siteOfCoords_zero, add_zero] at tc
    have hterm := (tc.2 ζ hζ).1; rw [abs_sub_comm] at hterm
    refine hterm.trans ?_; have hSq : 0 ≤ x * weightedBondNormSq T.κ Y j ζ + 1 := by positivity
    rw [mul_comm (T.Ct / 3), mul_assoc _ (T.Ct / 3)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hCl1 hSq).trans (le_add_of_nonneg_left (mul_nonneg (hCv0 T) hW))) he.le
  · have hM0 : 0 ≤ M T.a := zero_le_one.trans hM1
    have hplus := (cmp ζ (fun b => (hζ b).le)).2 i back
    have hrate : 4 * T.κ ≤ T.chainParams.δ₂ / 8 := by linarith [P.rate_le, P.δ₂_pos]
    have hC : 0 ≤ scoreConstant T (M T.a) := by unfold scoreConstant; positivity [P.Ct_pos, P.ordered.σ_pos]
    refine hplus.trans (le_trans (le_of_eq ?_) (mul_le_mul
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg q)))) hCt1 hC he.le))
    unfold ChartTransfer.frameGap scoreConstant; ring
end YangMills.Construction.WeightedResponses
