import YangMills.Response.Contours.DensitiesAgainstAMirror
import YangMills.Response.Contours.CountsOnATorus
noncomputable section
namespace YangMills.Construction
open scoped Quaternion
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps BondCoordinates ExponentialSums
  StepCosts FieldMoves
namespace StepSettings
open Calculus FreeBondMoves FreeBondCharts
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n}
namespace ChartSetting
open Classical
theorem abs_secondDeriv_single_le {f : (s.free → imaginaryQuaternions) → ℝ} (hC : ContDiffAt ℝ 3 f 0) {M : ℝ}
    (b b' : s.free) (hM : ∀ X X' : imaginaryQuaternions, ‖X‖ = 1 → ‖X'‖ = 1 → (b ≠ b' ∨ X = X') →
      |fderiv ℝ (fderiv ℝ f) 0 (Pi.single b X) (Pi.single b' X')| ≤ M) (hM0 : 0 ≤ M)
    (u v : imaginaryQuaternions) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |fderiv ℝ (fderiv ℝ f) 0 (Pi.single b u) (Pi.single b' v)| ≤ 2 * M := by
  let Q := fderiv ℝ (fderiv ℝ f) 0
  by_cases hbb : b = b'
  · subst b'
    -- Polarization recovers the two distinct directions at the same bond.
    let d (z : imaginaryQuaternions) := Q (Pi.single b z) (Pi.single b z)
    have diag (z : imaginaryQuaternions) (hz : ‖z‖ ≤ 2) : |d z| ≤ 4 * M := by
      obtain ⟨w, hw, he⟩ := UnitSphereBounds.exists_unit_smul_of_unit u hu z
      unfold d; rw [he]
      simp only [Pi.single_smul, map_smul, _root_.smul_apply, smul_eq_mul, abs_mul, abs_norm]
      calc
        _ ≤ 2 * (2 * M) := mul_le_mul hz (mul_le_mul hz (hM _ _ hw hw (Or.inr rfl)) (abs_nonneg _) (by norm_num))
          (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (by norm_num)
        _ = 4 * M := by ring
    have hpol : d (u + v) - d (u - v) = 4 * Q (Pi.single b u) (Pi.single b v) := by
      have hsym : Q (Pi.single b v) (Pi.single b u) = Q (Pi.single b u) (Pi.single b v) :=
        (hC.isSymmSndFDerivAt (by simp; norm_num)).eq _ _
      simp only [d, Pi.single_add, Pi.single_sub, map_add, map_sub, _root_.add_apply, _root_.sub_apply, hsym]
      ring
    have h := (abs_sub _ _).trans (add_le_add (diag (u + v) ((norm_add_le _ _).trans (by rw [hu, hv]; norm_num)))
      (diag (u - v) ((norm_sub_le _ _).trans (by rw [hu, hv]; norm_num))))
    rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h; linarith
  · exact (hM u v hu hv (Or.inl hbb)).trans (by linarith)
end ChartSetting

def ChartSetting.pointAt (s : ChartSetting R n) (η : FreeCoords s.free) (b : s.free) : imaginaryQuaternions :=
  s.frame b.1 + toImaginary (η b)
def ChartSetting.startGauge (s : ChartSetting R n) (b : s.free) : UnitQuaternion := gaugeAt s.fine b.1.1
def ChartSetting.logMoves (s : ChartSetting R n) (η : FreeCoords s.free) :=
  leftMoveCoords s.free (s.pointAt η) s.startGauge η
theorem ChartSetting.field_eventually (s : ChartSetting R n) (η : FreeCoords s.free) :
    ∀ᶠ v in nhds η, s.field v = leftMovesAt s.free (s.logMoves η v) (s.field η) := by
  have hb (b : s.free) : ∀ᶠ v in nhds η, expUnit (s.logMoves η v b) =
      bondMove (s.pointAt η b) (s.startGauge b) (v b - η b) := by
    have ht : Filter.Tendsto (fun v : FreeCoords s.free => v b - η b) (nhds η) (nhds 0) := by
      simpa using (show Continuous fun v : FreeCoords s.free => v b - η b by fun_prop).tendsto η
    exact ht.eventually (expUnit_bondLogMove (s.pointAt η b) (s.startGauge b))
  filter_upwards [Filter.eventually_all.mpr hb] with v hv
  funext x i; unfold leftMovesAt ChartSetting.field
  by_cases h : (x, i) ∈ s.free
  · simp only [dif_pos h, hv, ChartSetting.startGauge, ChartSetting.pointAt, chartLink, bondMove]
    rw [add_assoc, ← toImaginary_add, add_sub_cancel]
    split_ifs <;> group
  · simp only [dif_neg h]
theorem ChartSetting.Hypotheses.isNear_field (h : s.Hypotheses) {η : FreeCoords s.free} (hη : s.InBalls η) :
    s.IsNear (R.params.threshold / 4) (s.field η) :=
  ⟨h.isAdmissible.hotLumps_eq η hη, fun x i hx => s.field_apply_of_not_mem η x i hx, h.isAdmissible.curvature_lt η hη⟩
theorem ChartSetting.Hypotheses.totalDensity_coords (h : s.Hypotheses) {N₃ : ℝ} (hA : s.ActionSmooth N₃)
    {η : FreeCoords s.free} (hη : s.InBalls η) :
    ContDiffAt ℝ 3 (alongMoves s.free s.densityAt (s.field η)) 0 ∧ ContDiffAt ℝ 3 s.totalDensity η ∧
      (∀ u, fderiv ℝ s.totalDensity η u =
        fderiv ℝ (alongMoves s.free s.densityAt (s.field η)) 0 (fderiv ℝ (s.logMoves η) η u)) ∧
      ∀ u v, fderiv ℝ (fderiv ℝ s.totalDensity) η u v =
        fderiv ℝ (fderiv ℝ (alongMoves s.free s.densityAt (s.field η))) 0 (fderiv ℝ (s.logMoves η) η u)
            (fderiv ℝ (s.logMoves η) η v) +
          fderiv ℝ (alongMoves s.free s.densityAt (s.field η)) 0 (fderiv ℝ (fderiv ℝ (s.logMoves η)) η u v) := by
  have hg := h.isNear_field hη; have hσ := h.threshold_pos
  have hf : ContDiffAt ℝ 3 (alongMoves s.free s.densityAt (s.field η)) 0 :=
    contDiffAt_alongMoves_of_free s.free (G := s.densityAt) (W := s.field η) fun k c X hc => (hg.densityAt_smooth h hA (by linarith) hc X).1
  have hΞ : ContDiffAt ℝ 3 (s.logMoves η) η := contDiffAt_leftMoveCoords s.free (s.pointAt η) s.startGauge η
  have hΞ0 : s.logMoves η η = 0 := leftMoveCoords_self s.free (s.pointAt η) s.startGauge η
  have hf' : ContDiffAt ℝ 3 (alongMoves s.free s.densityAt (s.field η)) (s.logMoves η η) := by rwa [hΞ0]
  have ev : s.totalDensity =ᶠ[nhds η] alongMoves s.free s.densityAt (s.field η) ∘ s.logMoves η := by
    filter_upwards [s.field_eventually η] with v hv
    simp only [Function.comp, alongMoves, ChartSetting.totalDensity_eq_densityAt, hv]
  refine ⟨hf, (hf'.comp η hΞ).congr_of_eventuallyEq ev, fun u => ?_, fun u v => ?_⟩
  · rw [LineCalculus.fderiv_of_eventuallyEq_comp ev (hf'.differentiableAt (by norm_num))
      (hΞ.differentiableAt (by norm_num)), hΞ0]
    rfl
  · rw [LineCalculus.second_fderiv_of_eventuallyEq_comp ev (hf'.of_le (by norm_num))
      (hΞ.of_le (by norm_num)) u v, hΞ0]
variable {τ : ℝ} {W : TorusField (n * R.params.side)}
theorem block_exp_arith {rt c d bd L : ℝ} (hrt : 0 < rt) (hc : c = rt / 2 ^ 18) (hd : 0 ≤ d) (hbd : 0 ≤ bd)
    (hL : 2 ^ 19 ≤ L) (hb : L * bd ≤ d + L) : 2 * rt * bd ≤ c * d + 2 * rt := by
  have h1 : (bd - 1) * 2 ^ 19 ≤ d := by
    by_cases h : 1 ≤ bd
    · have : (bd - 1) * 2 ^ 19 ≤ (bd - 1) * L := mul_le_mul_of_nonneg_left hL (by linarith); nlinarith
    · have : bd - 1 < 0 := by linarith
      nlinarith
  exact hc.symm ▸ (by nlinarith)
variable (h : s.Hypotheses) {N₃ : ℝ} (hA : s.ActionSmooth N₃) (hN₃ : 0 ≤ N₃) (hτ : 0 < τ)
    (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ →
      ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ R.params.threshold / 64)
    (hx : 0 ≤ R.coupling)
include h hA hN₃ hτ hx hstep
section
variable (hg : s.IsNear (R.params.threshold / 4) W) (hf : ContDiffAt ℝ 3 (alongMoves s.free s.densityAt W) 0)
include hg hf
theorem ChartSetting.Hypotheses.abs_secondDeriv_chartFn_le (b b' : s.free) (P P' : imaginaryQuaternions)
    (hP : ‖P‖ = 1) (hP' : ‖P'‖ = 1) (hc : b ≠ b' ∨ P = P') :
    |fderiv ℝ (fderiv ℝ (alongMoves s.free s.densityAt W)) 0 (Pi.single b P) (Pi.single b' P')| ≤
      (R.mainConstant + R.tailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 64)) *
        Real.exp (-(R.params.decayRate / 32) * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1) := by
  have key := h.abs_mixedDeriv_le_exp hA hN₃ hτ hstep hx hg (c := fun l =>
    ((![b, b'] l : s.free) : TorusBond (n * R.params.side))) (X := ![P, P']) (fun l => (![b, b'] l).2)
    (ClusterExpansionOfAStep.areUnitVectors_pair hP hP') (hc.imp_left fun h e => h (Subtype.ext e))
  unfold alongPair at key
  rwa [iteratedFDeriv_alongMoves s.free hf ![b, b'] ![P, P'] (k := 2) (by norm_num) (fun j => j),
    iteratedFDeriv_two_apply] at key
theorem ChartSetting.Hypotheses.abs_fderiv_chartFn_le (b : s.free) (P : imaginaryQuaternions) (hP : ‖P‖ = 1) :
    |fderiv ℝ (alongMoves s.free s.densityAt W) 0 (Pi.single b P)| ≤ R.params.E * expLatticeSum R.params.weightRate +
        R.firstTailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 8) := by
  have key := h.abs_firstDeriv_le hA hN₃ hτ hstep hx hg
    (c := fun l => ((![b, b] l : s.free) : TorusBond (n * R.params.side)))
    (X := ![P, P]) (fun l => (![b, b] l).2) (ClusterExpansionOfAStep.areUnitVectors_pair hP hP) (Or.inr rfl) rfl
  unfold alongPair at key
  rwa [iteratedFDeriv_alongMoves s.free hf ![b, b] ![P, P] (k := 1) (by norm_num) (fun _ => 0),
    iteratedFDeriv_one_apply] at key
end
theorem ChartSetting.Hypotheses.isPotentialPiece_totalDensity {C : ℝ} (hC : 0 < C)
    (hξ : ∀ (w : imaginaryQuaternions) (t : UnitQuaternion), ‖w‖ ≤ 3 →
      (∀ u, ‖fderiv ℝ (bondLogMove w t) 0 u‖ ≤ C * ‖u‖) ∧
      ∀ u v, ‖fderiv ℝ (fderiv ℝ (bondLogMove w t)) 0 u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hw : ∀ η, s.InBalls η → ∀ b, ‖s.pointAt η b‖ ≤ 3) (hL : 2 ^ 19 ≤ R.params.side) : s.IsPotentialPiece s.totalDensity
      (2 * (R.mainConstant + R.tailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 64)) * C ^ 2 *
          (Real.exp (2 * R.params.rt) * (4 * expLatticeSum (R.params.decayRate / 64))) +
        (R.params.E * expLatticeSum R.params.weightRate +
          R.firstTailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 8)) * C) := by
  set A := R.mainConstant + R.tailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 64) with hAdef
  set K₁ := R.params.E * expLatticeSum R.params.weightRate +
    R.firstTailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 8) with hK₁
  have hδ := decayRate_pos h; have hrt := h.admissible.rt_pos
  have hA0 : 0 ≤ A := add_nonneg (mainConstant_nonneg h)
    (mul_nonneg (tailConstant_nonneg h hτ hN₃ hx) (Real.exp_pos _).le)
  have hK0 : 0 ≤ K₁ := add_nonneg (mul_nonneg h.admissible.E_pos.le (expLatticeSum_pos (weightRate_pos h)).le)
    (mul_nonneg (firstTailConstant_nonneg h hN₃ hτ hx) (Real.exp_pos _).le)
  have hLc : 0 < expLatticeSum (R.params.decayRate / 64) := expLatticeSum_pos (by linarith)
  have entry (η) (hη : s.InBalls η) (b b' : s.free) (X) (X') (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) :
      |fderiv ℝ (fderiv ℝ s.totalDensity) η (Pi.single b X) (Pi.single b' X')| ≤
        2 * (A * Real.exp (-(R.params.decayRate / 32) * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1)) * C ^ 2 +
          if b = b' then K₁ * C else 0 := by
    obtain ⟨hf, -, -, h2⟩ := h.totalDensity_coords hA hη
    have hg := h.isNear_field hη
    let F := alongMoves s.free s.densityAt (s.field η)
    have hM0 : 0 ≤ A * Real.exp (-(R.params.decayRate / 32) * TorusFields.supDist b.1.1 b'.1.1) := by positivity
    rw [h2, ChartSetting.logMoves, mul_comm _ (C ^ 2), mul_comm K₁ C]
    exact abs_second_leftMoveCoords_le s.free (s.pointAt η) s.startGauge η
      (fun i => hξ _ _ (hw η hη i)) (fderiv ℝ F 0) (fderiv ℝ (fderiv ℝ F) 0) b b' X X' hX hX'
      (h.abs_fderiv_chartFn_le hA hN₃ hτ hstep hx hg hf b)
      (ChartSetting.abs_secondDeriv_single_le hf b b' (h.abs_secondDeriv_chartFn_le hA hN₃ hτ hstep hx hg hf b b') hM0)
  refine ⟨fun η hη => (h.totalDensity_coords hA hη).2.1,
    ⟨fun b b' => 2 * (A * Real.exp (-(R.params.decayRate / 32) * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1)) * C ^ 2 +
    if b = b' then K₁ * C else 0, entry, fun b => ?_⟩, ?_⟩
  · have hc2 : R.params.decayRate / 64 = R.params.rt / 2 ^ 18 := by unfold TorusLumps.StepParameters.decayRate; ring
    have term : ∀ b' : s.free, Real.exp (-(R.params.decayRate / 32) * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1) *
        Real.exp (2 * R.params.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) ≤
        Real.exp (2 * R.params.rt) * Real.exp (-(R.params.decayRate / 64) * _root_.YangMills.Construction.TorusFields.supDist b'.1.1 b.1.1) := by
      intro b'; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hb0 := _root_.YangMills.Construction.ExponentialSums.supDist_parentBlock_le R.params.side b.1.1 b'.1.1
      have hb1 : (R.params.side : ℝ) * (bondBlockDist (R := R) (n := n) b.1 b'.1 : ℝ) ≤
          (_root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1 : ℝ) + R.params.side := by exact_mod_cast hb0
      have := block_exp_arith hrt hc2 (by positivity) (by positivity) (by exact_mod_cast hL) hb1
      rw [_root_.YangMills.Construction.TorusFields.supDist_comm b'.1.1 b.1.1]; nlinarith
    simp only [add_mul, Finset.sum_add_distrib]; refine add_le_add ?_ ?_
    · have h3 := sum_bonds_exp_le (c := R.params.decayRate / 64) (by linarith) b.1.1 s.free
      rw [← Finset.sum_coe_sort s.free
        (fun β => Real.exp (-(R.params.decayRate / 64) * TorusFields.supDist β.1 b.1.1))] at h3
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        (by positivity : 0 ≤ 2 * A * C ^ 2))
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun b' _ =>
        le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (term b') (by positivity : 0 ≤ 2 * A * C ^ 2))
    · simp [ite_mul, bondBlockDist, TorusFields.supDist_self]
  · intro η hη b X hX; obtain ⟨hf, -, h1, -⟩ := h.totalDensity_coords hA hη
    rw [h1, ChartSetting.logMoves, fderiv_leftMoveCoords_single]
    have ha := (hξ _ (s.startGauge b) (hw η hη b)).1 X; rw [hX, mul_one] at ha
    have t2 := UnitSphereBounds.abs_linear_single_le (fderiv ℝ (alongMoves s.free s.densityAt (s.field η)) 0) b
      (fun P hP => h.abs_fderiv_chartFn_le hA hN₃ hτ hstep hx (h.isNear_field hη) hf b P hP)
      (fderiv ℝ (bondLogMove (s.pointAt η b) (s.startGauge b)) 0 X)
    exact (t2.trans (mul_le_mul_of_nonneg_left ha hK0)).trans (le_add_of_nonneg_left (by positivity))
end StepSettings
end YangMills.Construction
end

namespace YangMills.Construction.StepSettings
open scoped Quaternion
open BlockAverages TorusFields TorusLumps LevelAction RenormalizationStepParameters FieldMoves BondCoordinates ExponentialSums
variable {S : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting S n}
open Filter in
private theorem eventually_tail_le_one (k : ℕ) (A v D B C τ δ d : ℝ) (hδ : 0 < δ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, (A + v * ((D * x) ^ k + x * B + C) * τ) * Real.exp (-δ * (clusterRange x : ℝ) / d) ≤ 1 := by
  have term (a : ℝ) (j : ℕ) : ∀ᶠ x : ℝ in atTop, a * x ^ j * Real.exp (-δ * (clusterRange x : ℝ) / d) ≤ 1 / 3 := by
    filter_upwards [StepFloors.eventually_exp_clusterRange_le |a| j (δ / d) (1 / 3)
      (abs_nonneg _) (by positivity) (by norm_num), eventually_ge_atTop 0] with x hx h0
    rw [Real.rpow_natCast, show -(δ / d * (clusterRange x : ℝ)) = -δ * (clusterRange x : ℝ) / d by ring] at hx
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)) hx
  filter_upwards [term (A + v * C * τ) 0, term (v * D ^ k * τ) k, term (v * B * τ) 1] with x h₀ h₁ h₂
  rw [mul_pow]; linarith only [h₀, h₁, h₂]
theorem totalDensityPieceBound_holds (hAct : ActionSmoothAlongMoves)
    (hreg : LumpContours.ComplementOfThickenedLumpsRegular) :
    totalDensityPieceBound := fun T hT => by
  have chain := hT.chain
  have hρ0 : 0 < T.ρA := chain.2.2.2.1
  have hρ1 : T.ρA ≤ 1 := chain.2.2.2.2.1
  have hσ := hT.σ_pos; have hrt := hT.rt_pos
  obtain ⟨CA, hCA, hact⟩ := hAct T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N
    (by linarith [hT.a_ge]) hT.L_odd chain
  obtain ⟨Cξ, hCξ, hξ⟩ := exists_bound_deriv_bondLogMove
  let τ := T.threshold / 128
  have hτ : 0 < τ := by unfold τ; positivity
  set δ₂ : ℝ := T.rt / 2 ^ 12 with hδ₂
  set rate : ℝ := T.rt / 2 ^ 10 with hrate
  set D : ℝ := 4 * Real.exp (3 * δ₂) * expLatticeSum (δ₂ / 2) with hD
  set Z : ℝ := Real.exp (2 * T.rt) * (4 * expLatticeSum (δ₂ / 64)) with hZ
  set C₀ : ℝ := 2 * (T.E * expLatticeSum (rate / 2) + 1) * Cξ ^ 2 * Z + (T.E * expLatticeSum rate + 1) * Cξ
  obtain ⟨y₀, htail⟩ := Filter.eventually_atTop.mp
    ((eventually_tail_le_one 3 (D / τ ^ 2) 2 T.derivBound CA (T.E₃ * expLatticeSum rate)
      τ δ₂ 64 (by positivity) (by norm_num)).and
      (eventually_tail_le_one 2 (D / τ) 1 T.derivBound CA (T.E * expLatticeSum rate)
        τ δ₂ 8 (by positivity) (by norm_num)))
  set B : ℕ := 2 ^ 20 * (T.side + T.n₀ + 1)
  refine ⟨max C₀ 1, max T.floorMin (max y₀ ((B : ℝ) ^ 100)), by positivity, ?_⟩
  intro y hy S hS n _ hn s hs; obtain ⟨hy0, hy₀, hyB⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  have hxy : y ≤ S.coupling := hS.le_coupling; have hxB : (B : ℝ) ^ 100 ≤ S.coupling := hyB.trans hxy
  have hx0 := (show 0 ≤ (B : ℝ) ^ 100 by positivity).trans hxB
  have hadm := hS.params_admissible hT hy0
  have hbig : 2 ^ 20 * (S.params.side + S.params.n₀ + 1) ≤ S.range := by
    rw [hS.side_eq, hS.n₀_eq]; exact TorusLumps.le_clusterRange_of_nat_pow_le hxB
  have h : s.Hypotheses := ⟨hadm, hS.isStep.1, hs, hbig, hS.n₀_eq.trans_le hn⟩
  have hσA : S.params.threshold ≤ T.σA := by rw [hS.threshold_eq]; linarith [hT.σ_le]
  have hA : s.ActionSmooth CA := by
    intro θ W _ hnear k c X _
    have hn' := (by decide : 64 ≤ 4096).trans (hadm.n₀_ge.trans h.isBlockTorusSide.coarse_floor)
    obtain ⟨hsmooth, hder, -⟩ := hact S.depth _ hn' s.coolRegion W (FreeBonds.isRegularRegion_coolRegion hreg hadm s)
      (FreeBonds.isColdOn_coolRegion hadm hσA s (by
        unfold torusHotSites
        rw [hnear.torusHotLumps_eq]))
    rw [← hS.coupling_eq, ← hS.side_eq] at hsmooth hder
    refine ⟨hsmooth k c X, fun hk1 hk3 hu => (hder k c X (by omega) hk3 hu).trans ?_⟩
    exact mul_le_of_le_one_right hCA.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr chain.1.le) (by positivity)))
  have hw (η) (hη : s.InBalls η) (b : s.free) : ‖s.pointAt η b‖ ≤ 3 := by
    refine (s.norm_frame_perturbed_le (hS.anchorRadius_eq.symm ▸ hρ0.le) hη b).trans ?_
    rw [StepSetup.ballRadius, hS.anchorRadius_eq, hS.threshold_eq]; linarith only [hρ1, hT.σ_one]
  have hL19 : 2 ^ 19 ≤ S.params.side := by
    rw [hS.side_eq]
    have := hT.L_ge; omega
  have hstep' : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ →
      ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ S.params.threshold / 64 := by
    rw [hS.threshold_eq]
    exact fun a ha => (GaugeFixing.expUnit_dist_one_le a).trans (ha.trans_eq (by unfold τ; ring))
  have piece := h.isPotentialPiece_totalDensity hA hCA.le hτ hstep' hx0 hCξ hξ hw hL19
  obtain ⟨h₃, h₂⟩ := htail S.coupling (hy₀.trans hxy); rw [one_mul] at h₂
  have hZ0 : 0 ≤ Z := by
    have : 0 < expLatticeSum (δ₂ / 64) := expLatticeSum_pos (by positivity); positivity
  refine piece.mono (le_trans ?_ (le_max_left C₀ 1))
  unfold StepSetup.mainConstant StepSetup.tailConstant StepSetup.firstTailConstant StepSetup.differenceConstant
  rw [hS.params_eq]
  change 2 * (T.E * expLatticeSum (rate / 2) + _) * Cξ ^ 2 * Z + (T.E * expLatticeSum rate + _) * Cξ ≤ _
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg Cξ)) hZ0)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂) hCξ.le)
end YangMills.Construction.StepSettings
open scoped Classical
noncomputable section
open scoped Quaternion Topology
open Filter
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames BondMeans TorusFields TorusLumps TorusContours
  TopLevelSites StepSettings StepCosts LineCalculus RenormalizationStepParameters HaarDensity
namespace ClusterExpansionOfAStep
namespace LogJacobianBounds
def gapOfNorm (A : ℝ) (z : ℍ[ℝ]) : ℝ := logPartitionGap (A * ‖z‖)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem gap_comp_bounds {Q : ℍ[ℝ] → ℝ} {m : E → ℍ[ℝ]} {p : E} {A₀ B₀ K : ℝ} (hK : 0 ≤ K) (hs : ContDiff ℝ 3 m)
    (ha : ‖iteratedFDeriv ℝ 1 m p‖ ≤ A₀) (hb : ‖iteratedFDeriv ℝ 2 m p‖ ≤ B₀)
    (hQ : ContDiffAt ℝ 3 Q (m p)) (h1 : ∀ a, |fderiv ℝ Q (m p) a| ≤ K * ‖a‖)
    (h2 : ∀ a b, |fderiv ℝ (fderiv ℝ Q) (m p) a b| ≤ K * ‖a‖ * ‖b‖) :
    ContDiffAt ℝ 3 (Q ∘ m) p ∧ (∀ u, |fderiv ℝ (Q ∘ m) p u| ≤ K * A₀ * ‖u‖) ∧
      (∀ u v, |fderiv ℝ (fderiv ℝ (Q ∘ m)) p u v| ≤ K * (A₀ ^ 2 + B₀) * ‖u‖ * ‖v‖) := by
  have hms : ContDiffAt ℝ 3 m p := hs.contDiffAt
  have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans ha
  have hn1 : ‖fderiv ℝ m p‖ ≤ A₀ := by rwa [← norm_iteratedFDeriv_one]
  have hD (u) : ‖fderiv ℝ m p u‖ ≤ A₀ * ‖u‖ := (fderiv ℝ m p).le_of_opNorm_le hn1 u
  have hDD (u) (v) : ‖fderiv ℝ (fderiv ℝ m) p u v‖ ≤ B₀ * ‖u‖ * ‖v‖ := by
    have h := (iteratedFDeriv ℝ 2 m p).le_opNorm ![u, v]; rw [iteratedFDeriv_two_apply] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h; refine h.trans ?_
    rw [mul_assoc B₀]; exact mul_le_mul_of_nonneg_right hb (by positivity)
  have he : Q ∘ m =ᶠ[𝓝 p] Q ∘ m := EventuallyEq.rfl
  have f1 := fderiv_of_eventuallyEq_comp he (hQ.differentiableAt (by norm_num)) (hms.differentiableAt (by norm_num))
  have f2 := second_fderiv_of_eventuallyEq_comp he (hQ.of_le (by norm_num)) (hms.of_le (by norm_num))
  refine ⟨hQ.comp p hms, fun u => ?_, fun u v => ?_⟩
  · rw [f1, ContinuousLinearMap.comp_apply]
    calc _ ≤ K * ‖fderiv ℝ m p u‖ := h1 _
      _ ≤ K * (A₀ * ‖u‖) := mul_le_mul_of_nonneg_left (hD u) hK
      _ = _ := by ring
  · rw [f2 u v]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (h2 (fderiv ℝ m p u) (fderiv ℝ m p v)) (h1 (fderiv ℝ (fderiv ℝ m) p u v))
      _ ≤ K * (A₀ * ‖u‖) * (A₀ * ‖v‖) + K * (B₀ * ‖u‖ * ‖v‖) := by
        gcongr
        · exact hD u
        · exact hD v
        · exact hDD u v
      _ = _ := by ring
/-- Pulling back a local potential estimates both derivatives with the norms of
the projected directions. In particular every absent coordinate contributes zero. -/
theorem bounds_affine {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : D → ℝ} (P : E →L[ℝ] D) (a : D) (p : E) {K₁ K₂ : ℝ} (hs : ContDiffAt ℝ 3 g (a + P p))
    (h1 : ∀ u, |fderiv ℝ g (a + P p) u| ≤ K₁ * ‖u‖)
    (h2 : ∀ u v, |fderiv ℝ (fderiv ℝ g) (a + P p) u v| ≤ K₂ * ‖u‖ * ‖v‖) :
    ContDiffAt ℝ 3 (fun η => g (a + P η)) p ∧ (∀ u, |fderiv ℝ (fun η => g (a + P η)) p u| ≤ K₁ * ‖P u‖) ∧
      ∀ u v, |fderiv ℝ (fderiv ℝ fun η => g (a + P η)) p u v| ≤ K₂ * ‖P u‖ * ‖P v‖ := by
  refine ⟨hs.comp p (contDiff_const.add P.contDiff).contDiffAt, fun u => ?_, fun u v => ?_⟩
  · have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp p (P.hasFDerivAt.const_add a)
    exact (congrArg (fun l => |l u|) hd.fderiv).trans_le (h1 _)
  · rw [second_fderiv_comp_affine a P (hs.of_le (by norm_num))]; exact h2 _ _
variable {R : StepSetup} {n : ℕ}
open LocalCalculus
def IsNearBond (R : StepSetup) (c : TorusBond n) (b : TorusBond (n * R.params.side)) : Prop :=
  bondBlock (R := R) b = c.1 ∨ bondBlock (R := R) b = c.1 + TorusFields.unitStep n c.2
def nearBonds (s : ChartSetting R n) (c : TorusBond n) := Finset.univ.filter fun b : s.free => IsNearBond R c b.1
theorem bondMean_restrictCoords [NeZero n] (hread : ContourMeanReadsTwoBlocks) (hodd : Odd R.params.side)
    (hn : 16 ≤ n) (s : ChartSetting R n) {J₀ : ℕ} {h₁ : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))}
    (hb : IsBaseChoice (F := stepBlockFrame R.params.side n) J₀ h₁ s.bases)
    (h : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))) (c : TorusBond n) (η : FreeCoords s.free) :
    bondMean s h c (restrictToBondsCLM (nearBonds s c) η) = bondMean s h c η := by
  refine SettingFits.contourMean_eq_on_blocks hread hodd (by omega) s hb c
    (h := h) (h' := h) (b' := s.bases) (W' := s.field η)
    (W := s.field (restrictToBondsCLM (nearBonds s c) η)) (fun _ _ => ⟨rfl, rfl⟩) (@fun x k hx => ?_)
  unfold ChartSetting.field; by_cases hf : (x, k) ∈ s.free
  · have hx' : (⟨(x, k), hf⟩ : s.free) ∈ nearBonds s c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    simp only [dif_pos hf, restrictToBondsCLM_apply, restrictToBonds, if_pos hx']
  · rw [dif_neg hf, dif_neg hf]
theorem supDist_parentBlock_le_of_isNearBond {c : TorusBond n} {b : TorusBond (n * R.params.side)} [NeZero n]
    (h : IsNearBond R c b) : supDist (parentBlock R.params.side b.1) c.1 ≤ 1 := by
  rcases h with h | h
  · have e : parentBlock R.params.side b.1 = c.1 := h; rw [e, supDist_self]; omega
  · have e : parentBlock R.params.side b.1 = c.1 + TorusFields.unitStep n c.2 := h
    rw [e, _root_.YangMills.Construction.TorusFields.supDist_comm]; exact supDist_add_unitStep_le _ _
def logHaar (w : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.log (haarLogDensity w)
theorem exists_logHaar_bounds (hlog : logHaarDensityContDiffOnBall) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : EuclideanSpace ℝ (Fin 3),
    ‖z‖ ≤ 3 / 2 → ContDiffAt ℝ 3 logHaar z ∧ ‖fderiv ℝ logHaar z‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ logHaar) z‖ ≤ K := by
  have hπ := Real.pi_gt_three
  have hs : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ≤ 3 / 2 → ContDiffAt ℝ 3 logHaar z := fun z hz => hlog z (by linarith)
  obtain ⟨K, hK, h⟩ := exists_bound_fderiv_of_isCompact (f := logHaar)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2)) fun z hz => hs z (by simpa using hz)
  exact ⟨K, hK, fun z hz => ⟨hs z hz, h z (by simpa using hz)⟩⟩
-- Counting neighbouring bonds
variable [NeZero n]
theorem card_isNearBond_le (b : TorusBond (n * R.params.side)) :
    (Finset.univ.filter fun c : TorusBond n => IsNearBond R c b).card ≤ 8 := by
  set B := bondBlock (R := R) b with hB
  have hsub : (Finset.univ.filter fun c : TorusBond n => IsNearBond R c b) ⊆ (Finset.univ : Finset (Fin 4 × Bool)).image
        fun q => ((if q.2 then B else B - TorusFields.unitStep n q.1), q.1) := by
    rintro ⟨y, i⟩ hc; have hn : IsNearBond R (y, i) b := (Finset.mem_filter.mp hc).2
    refine Finset.mem_image.mpr ?_; rcases hn with h | h
    · refine ⟨(i, true), Finset.mem_univ _, ?_⟩; simp only [if_true]; exact Prod.ext h rfl
    · refine ⟨(i, false), Finset.mem_univ _, ?_⟩
      have h' : B = y + TorusFields.unitStep n i := h
      simp only [Bool.false_eq_true, if_false]; exact Prod.ext (by rw [h']; simp) rfl
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = 8 := by simp
theorem bondBlockDist_le_one_of_isNearBond {c : TorusBond n} {b b' : TorusBond (n * R.params.side)}
    (h : IsNearBond R c b) (h' : IsNearBond R c b') : bondBlockDist (R := R) (n := n) b b' ≤ 1 := by
  unfold bondBlockDist
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h']
  · rw [supDist_self]; omega
  · exact supDist_add_unitStep_le _ _
  · rw [_root_.YangMills.Construction.TorusFields.supDist_comm]; exact supDist_add_unitStep_le _ _
  · rw [supDist_self]; omega
theorem card_bondBlockDist_le_one (s : ChartSetting R n) (b : s.free) :
    (((Finset.univ.filter fun b' : s.free => bondBlockDist (R := R) (n := n) b.1 b'.1 ≤ 1).card : ℕ) : ℝ) ≤
      3 ^ 4 * (R.params.side : ℝ) ^ 4 * 4 := by
  let B := bondBlock (R := R) b.1
  let T := Finset.univ.filter fun b' : s.free => bondBlockDist (R := R) (n := n) b.1 b'.1 ≤ 1
  have h := BlockPlaces.card_bonds_inBlocks_le (S := thickening 1 {B})
    (T.image Subtype.val) (fun c hc => by
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hc
      refine (mem_thickening _ _ _).mpr ⟨B, Finset.mem_singleton_self _, ?_⟩; rw [TorusFields.supDist_comm]
      exact (Finset.mem_filter.mp hb').2)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
  have hball : (thickening 1 {B}).card ≤ 3 ^ 4 := TorusBalls.card_thickening_singleton_le 1 B
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hball))
theorem norm_near_single (s : ChartSetting R n) (c : TorusBond n) (b : s.free) (X : BondVector) (hX : ‖X‖ = 1) :
    ‖restrictToBondsCLM (nearBonds s c) (Pi.single b X)‖ = if IsNearBond R c b.1 then 1 else 0 := by
  change ‖restrictToBondsCLM (nearBonds s c) (bondVariation b X)‖ = _
  rw [restrictToBondsCLM_apply]; split_ifs with hb
  · rw [restrictToBonds_bondVariation_of_mem (nearBonds s c) (b := b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)]
    change ‖(Pi.single b X : FreeCoords s.free)‖ = 1; rwa [Pi.norm_single]
  · rw [restrictToBonds_bondVariation_of_not_mem (nearBonds s c) (b := b) (fun h => hb (Finset.mem_filter.mp h).2), norm_zero]
theorem sum_norm_near_single_le (s : ChartSetting R n) (b : s.free) (X : BondVector) (hX : ‖X‖ = 1) (B : ℝ) (hB : 0 ≤ B) :
    ∑ c : TorusBond n, B * ‖restrictToBondsCLM (nearBonds s c) (Pi.single b X)‖ ≤ 8 * B := by
  simp only [fun c => norm_near_single s c b X hX, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_isNearBond_le b.1) hB
end LogJacobianBounds
open LogJacobianBounds LocalCalculus in
theorem logJacobianIsPotentialPiece_holds (hread : ContourMeanReadsTwoBlocks)
    (hgap : HaarGapScaleBounds) (hweyl : WeylIntegrationFormula)
    (hsm : HaarGapSmoothStatement) (hlog : logHaarDensityContDiffOnBall) : LogJacobianIsPotentialPiece := by
  intro T hT; obtain ⟨Kq, hKq, houter⟩ := NormNearOne.exists_gap_norm_bounds hsm hgap
  rw [← show logPartitionGap = haarGap from funext hweyl.2.2] at houter
  obtain ⟨K, hK, hexp⟩ := exists_bound_quaternionExp; obtain ⟨Ke, hKe, hpath⟩ := exists_contourBound T.side K
  obtain ⟨Kh, hKh, hhaar⟩ := exists_logHaar_bounds hlog
  let B₁ := Kq * Ke; let B₂ := Kq * (Ke ^ 2 + Ke)
  have hB₁0 : 0 ≤ B₁ := by positivity
  let Cnt := 3 ^ 4 * (T.side : ℝ) ^ 4 * 4
  have hrt0 : 0 ≤ T.rt := hT.rt_pos.le; have hE0 : 0 ≤ 8 * B₂ * Real.exp (2 * T.rt) := by positivity
  set C : ℝ := 8 * B₁ + Kh + (Cnt * (8 * B₂ * Real.exp (2 * T.rt)) + Kh) + 1 with hC
  refine ⟨C, 2, by positivity, fun y hy R hR n _ hn s hs => ?_⟩
  have hx : 2 ≤ R.coupling := hy.trans hR.le_coupling; have ha1 := hT.a_ge
  have hσ0 : 0 < R.params.threshold := hR.threshold_eq.symm ▸ hT.σ_pos
  have hodd : Odd R.params.side := hR.side_eq.symm ▸ hT.L_odd
  have hn16 : 16 ≤ n := (show 16 ≤ 4096 by decide).trans (hT.n₀_ge.trans hn)
  have hA : 2 ≤ R.params.coupling * R.coupling := hR.coupling_eq.symm ▸ (by nlinarith)
  have hr : 1 ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (m := 1) (by
    norm_num
    linarith)
  obtain ⟨hρ, hradius⟩ := StepSetup.chartRadius_bounds hT hR.params_eq hR.anchorRadius_eq
  have hside : ContourBound K R.params.side Ke := by rwa [hR.side_eq]
  have pt (p : FreeCoords s.free) (hp : s.InBalls p) :
      ContDiffAt ℝ 3 (fun η : FreeCoords s.free => ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y) p ∧
      (∀ (b : s.free) (X : EuclideanSpace ℝ (Fin 3)), ‖X‖ = 1 →
        |fderiv ℝ (fun η : FreeCoords s.free => ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y) p
          (Pi.single b X)| ≤ 8 * B₁ + Kh) ∧
      ∀ (b b' : s.free) (X X' : EuclideanSpace ℝ (Fin 3)), ‖X‖ = 1 → ‖X'‖ = 1 →
        |fderiv ℝ (fderiv ℝ fun η : FreeCoords s.free => ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y) p
          (Pi.single b X) (Pi.single b' X')| ≤
          (if bondBlockDist (R := R) (n := n) b.1 b'.1 ≤ 1 then 8 * B₂ else 0) + (if b = b' then Kh else 0) := by
    let h₀ := stepHotLumps R.params (s.field p)
    let f := fun c η => gapOfNorm (R.params.coupling * R.coupling) (bondMean s h₀ c η)
    let P (c) := restrictToBondsCLM (nearBonds s c)
    have hmean (c : TorusBond n) : ContDiffAt ℝ 3 (f c) p ∧ (∀ u, |fderiv ℝ (f c) p u| ≤ B₁ * ‖P c u‖) ∧
        ∀ u v, |fderiv ℝ (fderiv ℝ (f c)) p u v| ≤ B₂ * ‖P c u‖ * ‖P c v‖ := by
      have hkeep (η) : bondMean s h₀ c (P c η) = bondMean s h₀ c η :=
        bondMean_restrictCoords hread hodd hn16 s hs.isBaseChoice h₀ c η
      by_cases hex : ∃ b : s.free, IsNearBond R c b.1
      · obtain ⟨b, hb⟩ := hex
        have hp' : s.InBalls (P c p) := by
          rw [show P c p = restrictToBonds (nearBonds s c) p from restrictToBondsCLM_apply _ _]
          exact Restriction.inBalls_restrictTo s (nearBonds s c) (div_nonneg hσ0.le (by norm_num : (0 : ℝ) ≤ 64)) p hp
        obtain ⟨hm, hjet⟩ := bondMean_bounds s hK hexp hKe hside (P c p)
          (fun b => (s.norm_frame_perturbed_le hρ hp' b).trans (hradius.trans (by norm_num)))
          (by omega) hs.isBaseChoice h₀ c
        have hlow : 1 / 2 ≤ ‖bondMean s h₀ c (P c p)‖ := by
          rw [hkeep]
          exact hs.half_le_meanNorm p hp b.1 b.2 c ((supDist_parentBlock_le_of_isNearBond hb).trans (by norm_num))
        obtain ⟨q1, q2, q3⟩ := houter _ hA _ hlow (WeightedResponses.norm_contourMean_le _ _ _ _ _)
        obtain ⟨r1, r2, r3⟩ := gap_comp_bounds hKq.le hm (hjet 1 (by norm_num)) (hjet 2 le_rfl) q1 q2 q3
        rw [show f c = fun η => f c (0 + P c η) from funext fun η => by simp only [f, zero_add, hkeep]]
        refine bounds_affine (g := f c) (P c) 0 p (K₁ := B₁) (K₂ := B₂) ?_ ?_ ?_ <;> rw [zero_add]
        · exact r1
        · exact r2
        · exact r3
      · have hz (η : FreeCoords s.free) : P c η = 0 := funext fun b => by
          simp [P, restrictToBondsCLM_apply, restrictToBonds, nearBonds, not_exists.mp hex b]
        rw [show f c = fun _ => f c 0 from funext fun η => by unfold f; rw [← hkeep η, hz]]
        refine ⟨contDiffAt_const, fun u => ?_, fun u v => ?_⟩
        · simp only [fderiv_fun_const, _root_.zero_apply, abs_zero, hz, norm_zero, mul_zero, le_refl]
        · simp only [fderiv_fun_const]; simp [hz]
    have hlogs := fun b : s.free =>
      let Q : FreeCoords s.free →L[ℝ] BondVector := ContinuousLinearMap.proj b
      let h := hhaar (toCoords (s.frame b.1) + Q p) (LogJacobianBound.norm_frame_add_le hρ hradius hp b)
      bounds_affine (g := logHaar) Q (toCoords (s.frame b.1)) p (K₁ := Kh) (K₂ := Kh) h.1
        (fun u => by rw [← Real.norm_eq_abs]; exact (fderiv ℝ logHaar _).le_of_opNorm_le h.2.1 u)
        (fun u v => by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ (fderiv ℝ logHaar) _).le_opNorm₂ u v).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg _)) (norm_nonneg _)))
    set piece : TorusBond n ⊕ s.free → FreeCoords s.free → ℝ :=
      Sum.elim f (fun b η => logHaar (toCoords (s.frame b.1) + η b)) with hpiece
    have hsm : ∀ i ∈ (Finset.univ : Finset (TorusBond n ⊕ s.free)), ContDiffAt ℝ 3 (piece i) p := by
      rintro (c | b) _
      · exact (hmean c).1
      · exact (hlogs b).1
    have d1 := fderiv_fun_sum fun i hi => (hsm i hi).differentiableAt (by norm_num)
    have d2 (u v : FreeCoords s.free) := congrArg (fun t => t ![u,v])
      (iteratedFDeriv_fun_sum_apply (n := 2) fun i hi => (hsm i hi).of_le (by norm_num))
    simp only [_root_.sum_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at d2
    have hg : (fun η => ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y) =ᶠ[𝓝 p] fun η => ∑ i, piece i η := by
      filter_upwards [StepCostLocality.stepHotLumps_eventually_eq hs hσ0 hr hp] with η hη
      simp only [hpiece, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [s.sum_logJacobian, Fintype.sum_prod_type]
      simp only [f, meanNorm, gapOfNorm, bondMean, hη, logHaar, h₀]
    refine ⟨(ContDiffAt.sum hsm).congr_of_eventuallyEq hg, fun b X hX => ?_, fun b b' X X' hX hX' => ?_⟩
    · rw [hg.fderiv_eq, d1, Fintype.sum_sum_type]; simp only [_root_.add_apply, _root_.sum_apply]
      refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun c _ => (hmean c).2.1 (Pi.single b X)).trans (sum_norm_near_single_le s b X hX _ hB₁0))) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => (hlogs j).2.1 (Pi.single b X)).trans ?_)
      simp [ContinuousLinearMap.proj_apply, Pi.single_apply, hX, apply_ite norm, mul_ite]
    · rw [hg.fderiv.fderiv_eq, d2, Fintype.sum_sum_type]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← mul_ite_zero]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ =>
          (hmean c).2.2 (Pi.single b X) (Pi.single b' X')).trans
            ((Finset.sum_le_sum fun c _ => ?_).trans (sum_norm_near_single_le s b X hX _ (by split <;> positivity))))
        unfold P; rw [norm_near_single s c b X hX, norm_near_single s c b' X' hX']
        split_ifs with hb hb' hd <;> simp only [mul_zero, mul_one, le_refl]
        · exact False.elim (hd (bondBlockDist_le_one_of_isNearBond hb hb'))
        · positivity
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ => (hlogs j).2.2 (Pi.single b X) (Pi.single b' X')).trans ?_)
        rw [Fintype.sum_eq_single b]
        · simp [ContinuousLinearMap.proj_apply, Pi.single_apply, hX, hX', apply_ite norm, mul_ite]
        · intro j hj; simp [ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hj]
  refine ⟨fun η hη => (pt η hη).1, ⟨fun b b' =>
    (if bondBlockDist (R := R) (n := n) b.1 b'.1 ≤ 1 then 8 * B₂ else 0) + (if b = b' then Kh else 0), ?_, ?_⟩, ?_⟩
  · exact fun η hη => (pt η hη).2.2
  · intro b; simp only [hR.rt_eq, add_mul, Finset.sum_add_distrib]
    have hdiag : ∑ b' : s.free, (if b = b' then Kh else 0) *
        Real.exp (2 * T.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) = Kh := by
      simp [ite_mul, bondBlockDist, supDist_self]
    rw [hdiag]; simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    refine (add_le_add (Finset.sum_le_card_nsmul _ _ (8 * B₂ * Real.exp (2 * T.rt)) ?_) le_rfl).trans ?_
    · intro b' hb'; have hd : bondBlockDist (R := R) (n := n) b.1 b'.1 ≤ 1 := (Finset.mem_filter.mp hb').2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast hd)
    rw [nsmul_eq_mul]
    have h1 := card_bondBlockDist_le_one s b
    rw [show (R.params.side : ℝ) = T.side by rw [hR.side_eq]] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hE0
    rw [hC]; linarith [(show 0 ≤ 8 * B₁ + Kh by positivity)]
  · refine @fun η hη b X hX => ((pt η hη).2.1 b X hX).trans ?_
    rw [hC]; linarith [(show 0 ≤ Cnt * (8 * B₂ * Real.exp (2 * T.rt)) + Kh by positivity)]
end ClusterExpansionOfAStep
end YangMills.Construction
end
