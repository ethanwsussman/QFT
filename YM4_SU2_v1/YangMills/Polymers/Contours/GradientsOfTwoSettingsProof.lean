import YangMills.Minimizers.Chains.HomotopyFormulaProof
import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
noncomputable section
open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusFields TorusLumps RenormalizationStepParameters BlockOffsets
  TorusBalls SettingShifts
namespace ClusterExpansionOfAStep
namespace SettingGradients
set_option linter.unusedSectionVars false
section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
-- A linear functional controlled by short increments in the ball is small
-- in every direction, even at a boundary point.
theorem abs_linear_le_of_increments {L : E →L[ℝ] ℝ} {ρ M Q t : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {v : E} (hv : v ∈ Metric.closedBall (0 : E) ρ)
    (segment : ∀ w, v + w ∈ Metric.closedBall (0 : E) ρ → |L w| ≤ Q * t ^ 2 + M * ‖w‖ ^ 2)
    {X : E} (hX : ‖X‖ = 1) : |L X| ≤ (Q + 4 * M * ρ ^ 2) / ρ * t := by
  -- Use the same interpolation fraction along both segments, including at the boundary.
  have ht0 := ht.1
  have bound (x : E) (hx : ‖x‖ = ρ) : |L (t • (x - v))| ≤ Q * t ^ 2 + M * (t * (ρ + ρ)) ^ 2 := by
    refine (segment _ ((convex_closedBall (0 : E) ρ).add_smul_sub_mem hv
      (mem_closedBall_zero_iff.mpr hx.le) ⟨ht.1.le, ht.2⟩)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have := (norm_sub_le x v).trans (add_le_add hx.le (mem_closedBall_zero_iff.mp hv)); gcongr
  have hn : ‖ρ • X‖ = ρ := by rw [norm_smul, hX, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have ha := bound _ hn
  have hb := bound (-(ρ • X)) (by rwa [norm_neg])
  simp only [map_smul, map_sub, map_neg, smul_eq_mul, abs_le] at ha hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ, ← abs_of_pos hρ, ← abs_mul, abs_le, abs_of_pos hρ]
  constructor <;> apply le_of_mul_le_mul_left _ ht0 <;> linarith only [ha.1, ha.2, hb.1, hb.2]
end Calculus
section Sums
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
def LocallyClosePair (s : ChartSetting R n) (s' : ChartSetting R n') (A : TorusSite n → FreeCoords s.free → ℝ)
    (A' : TorusSite n' → FreeCoords s'.free → ℝ) (J : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ (Z : TorusSite n) (Z' : TorusSite n') (m' j : ℕ) (ζ : FreeCoords s.free) (ζ' : FreeCoords s'.free),
    SettingsAgreeNear s s' Z Z' m' → j ≤ m' → J ≤ j → CoordsAgreeNear s s' Z Z' j ζ ζ' → s.InBalls ζ → s'.InBalls ζ' →
    |A Z ζ - A' Z' ζ'| ≤ e j
theorem coordsAgreeNear_update_far (s : ChartSetting R n) {Z : TorusSite n} {j : ℕ} {η : FreeCoords s.free} (b : s.free)
    (v v₂ : EuclideanSpace ℝ (Fin 3)) (hb : ∀ q, IsNearIndex R.params.side j q → nearBond R.params.side Z q ≠ b.1) :
    CoordsAgreeNear s s Z Z j (Function.update η b v) (Function.update η b v₂) := fun q hq => by
  simp only [ChartSetting.coordsByIndex]
  if hf : nearBond R.params.side Z q ∈ s.free then ?pos else rw [dif_neg hf, dif_neg hf]
  · rw [dif_pos hf, dif_pos hf, Function.update_of_ne (fun e => hb q hq (congrArg Subtype.val e)),
      Function.update_of_ne (fun e => hb q hq (congrArg Subtype.val e))]
theorem far_update_le (hodd : Odd R.params.side) (s : ChartSetting R n) (hs : s.IsAdmissible)
    {A : TorusSite n → FreeCoords s.free → ℝ} {J : ℕ} {E₀ c : ℝ}
    (h11 : LocallyClosePair s s A A J fun j => E₀ * Real.exp (-(c * j))) {Y : TorusSite n} {q₀ : NearBondIndex}
    (hb : nearBond R.params.side Y q₀ ∈ s.free) (hq₀ : q₀.2.1 ∈ centredCube R.params.side) {η : FreeCoords s.free}
    (hη : s.InBalls η)
    {v v₂ : EuclideanSpace ℝ (Fin 3)} (hv : coordNorm v ≤ R.ballRadius) (hv₂ : coordNorm v₂ ≤ R.ballRadius) {k₁ : ℕ}
    (hk : J + 1 ≤ k₁) (Z : TorusSite n) (D : ℕ) (hD : k₁ + 1 ≤ D)
    (hd : ∀ h ∈ ({q₀.1} : Finset (Fin 4 → ℤ)), D ≤ _root_.YangMills.Construction.TorusFields.supDist Z (Y + siteOfInt h)) :
    |A Z (Function.update η ⟨_, hb⟩ v₂) - A Z (Function.update η ⟨_, hb⟩ v)| ≤
      E₀ * Real.exp (-(c * ((D : ℝ) - 2))) := by
  have hdist := hd q₀.1 (Finset.mem_singleton_self _)
  have hhalf := two_mul_supDist_le Z (Y + siteOfInt q₀.1)
  have hag : SettingsAgreeNear s s Z Z (D - 2) := settingsAgreeNear_refl s hs Z (D - 2) (by omega)
  have hnear : ∀ q, IsNearIndex R.params.side (D - 2) q → nearBond R.params.side Z q ≠ (⟨_, hb⟩ : s.free).1 := by
    rintro ⟨h, o, i⟩ hq e; simp only [nearBond, Prod.mk.injEq] at e
    have b1 := parentBlock_fineSite hodd Z h o hq.2
    rw [e.1, (parentBlock_fineSite hodd Y q₀.1 q₀.2.1 hq₀)] at b1
    suffices _root_.YangMills.Construction.TorusFields.supDist Z (Y + siteOfInt q₀.1) ≤ D - 2 by omega
    · rw [b1]; exact TorusFields.supDist_add_le_of_offsetInBox Z hq.1
  have key := h11 Z Z (D - 2) (D - 2) _ _ hag le_rfl (by omega) (coordsAgreeNear_update_far s ⟨_, hb⟩ v₂ v hnear)
    (inBalls_update s hη _ hv₂) (inBalls_update s hη _ hv)
  simpa only [Nat.cast_sub (show 2 ≤ D by omega), Nat.cast_ofNat] using key
end Sums
section Derivative
private theorem bondDifferential_sub_step {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n}
    {u : FreeCoords s.free → ℝ} {μ row B M : ℝ}
    (h : s.DecayBounds u μ row B) (hB : B ≤ M) {η : FreeCoords s.free} (hη : s.InBalls η)
    (b : s.free) {w : EuclideanSpace ℝ (Fin 3)} (hw : η b + w ∈ Metric.closedBall 0 R.ballRadius) :
    |bondDifferential u η b w - (u (Function.update η b (η b + w)) - u η)| ≤ M * ‖w‖ ^ 2 := by
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : s.InBalls (η + t • (Pi.single b w : FreeCoords s.free)) := by
    rw [← LineCalculus.update_coord_add_smul]; refine inBalls_update s hη b ?_
    have h0 : η b ∈ Metric.closedBall 0 R.ballRadius :=
      mem_closedBall_zero_iff.mpr (by rw [← coordNorm_eq_norm]; exact hη b)
    have hx := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R.ballRadius).add_smul_sub_mem h0 hw ht
    simpa only [coordNorm_eq_norm, add_sub_cancel_left, mem_closedBall_zero_iff] using hx
  obtain ⟨K, hK, hKB, -⟩ := h.decay
  have hs := Calculus.abs_fderiv_sub_slope_le (G := u) (x := η) (u := Pi.single b w)
    (M := M * ‖w‖ ^ 2) one_pos (fun t ht => (h.smooth _ (hline t ht)).of_le (by norm_num)) (fun t ht => by
      rw [sq, ← mul_assoc]; refine UnitSphereBounds.abs_bilinear_single_le _ b b (M := M) ?_ w w
      exact fun x y hx hy => (hK _ (hline t ht) b b x y hx hy).trans ((hKB b b).trans hB))
  rwa [← LineCalculus.update_coord_add_smul, one_smul, div_one, mul_one] at hs
end Derivative
section Main
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem pow_mul_le_mul_sub_of_large {L j : ℕ} (hL : 2 ^ 40 ≤ L) (hj : 4 ≤ j) : 2 ^ 32 * j ≤ L * j - 2 * L := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
  have : 2 ^ 32 * (i + 4) + 2 * L ≤ L * (i + 4) := by nlinarith
  omega
theorem pow_mul_rt_le_δ₁ {T : ParameterAssignment} (hT : T.Admissible) : 2 ^ 20 * T.rt ≤ T.δ₁ := by
  linarith [hT.rt_le, hT.δc_le]
theorem N_zero_pos {T : ParameterAssignment} (hT : T.Admissible) : 0 < T.N 0 := hT.chain.2.2.2.2.2.2.2.1 0
theorem blockCost_locallyClose (hc2 : BlockCostsAgree) {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ}
    (hy : T.floorMin ≤ y) (hR : R.params = T.stepParameters y) (hn : T.n₀ ≤ n) (hn' : T.n₀ ≤ n') {s : ChartSetting R n}
    {s' : ChartSetting R n'} (hs : s.IsAdmissible) (hs' : s'.IsAdmissible) {J : ℕ} (hJ : 5 ≤ J) :
    LocallyClosePair s s' s.blockCostAt s'.blockCostAt J fun j =>
      ((T.side : ℝ) ^ 4 * T.threshold ^ 2 * T.N 0) * Real.exp (-((2 ^ 20 * T.rt) * j)) := fun Z Z' m' j ζ ζ' hag hjm hJj near hζ hζ' => by
  have h := (hc2 T hT y R hy hR n n' hn hn' s s' Z Z' m' j ζ ζ' hs hs' hag (by omega) hjm near hζ hζ').1
  refine h.trans ?_; have hscale := pow_mul_le_mul_sub_of_large hT.L_ge (show 4 ≤ j by omega)
  have hj : j ≤ T.side * j - T.side - 2 ^ 16 := by have := hT.L_ge; omega
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) (N_zero_pos hT).le)
  rw [neg_mul]; apply neg_le_neg
  have hpos : 0 ≤ 2 ^ 20 * T.rt := mul_nonneg (by norm_num) hT.rt_pos.le
  have h2 := pow_mul_rt_le_δ₁ hT; exact mul_le_mul h2 (Nat.cast_le.mpr hj) (Nat.cast_nonneg _) (hpos.trans h2)
theorem potentialPart_locallyClose (hc2 : BlockCostsAgree) (hphi : BlockDensitiesClose)
    {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ} (hy : T.floorMin ≤ y) (hR : R.params = T.stepParameters y)
    (hrow : R.HasExpansions) (hx : 0 ≤ R.coupling)
    (hn : T.n₀ ≤ n) (hn' : T.n₀ ≤ n') {s : ChartSetting R n} {s' : ChartSetting R n'} (hs : s.IsAdmissible)
    (hs' : s'.IsAdmissible)
    {J : ℕ} (hJ : 5 ≤ J) (hr : (R.range : ℝ) / 64 ≤ ((T.side * J - 2 * T.side : ℕ) : ℝ)) {ν : ℝ} (h0 : 0 ≤ ν)
    (h1 : ν ≤ 1) :
    LocallyClosePair s s' (fun Z ζ => R.coupling * s.blockCostAt Z ζ - ν * s.blockDensityAt Z ζ - s.logJacobianAt Z ζ)
      (fun Z ζ => R.coupling * s'.blockCostAt Z ζ - ν * s'.blockDensityAt Z ζ - s'.logJacobianAt Z ζ) J fun j =>
      (R.coupling * ((T.side : ℝ) ^ 4 * T.threshold ^ 2 * T.N 0) + (T.side : ℝ) ^ 4) *
        Real.exp (-((2 ^ 20 * T.rt) * j)) := fun Z Z' m' j ζ ζ' hag hjm hJj near hζ hζ' => by
  have hL : R.params.side = T.side := by rw [hR]; rfl
  have hrt : R.params.rt = T.rt := by rw [hR]; rfl
  have hn0 : R.params.n₀ = T.n₀ := by rw [hR]; rfl
  have hfit : R.params.Admissible := by rw [hR]; exact hT.fits y hy
  have hc := blockCost_locallyClose hc2 hT hy hR hn hn' hs hs' hJ Z Z' m' j ζ ζ' hag hjm hJj near hζ hζ'
  obtain ⟨-, hj, -⟩ := hc2 T hT y R hy hR n n' hn hn' s s' Z Z' m' j ζ ζ' hs hs' hag (by omega) hjm near hζ hζ'
  have hmono : ((T.side * J - 2 * T.side : ℕ) : ℝ) ≤ ((T.side * j - 2 * T.side : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hJj : T.side * J ≤ T.side * j) _
  have hp := hphi R n n' s s' Z Z' m' j ζ ζ' hfit hrow (by rw [hn0]; exact hn) (by rw [hn0]; exact hn') hs hs' hag
    (by omega) hjm (by rw [hL]; exact hr.trans hmono) near hζ hζ'
  rw [hL] at hp
  have hp2 : |s.blockDensityAt Z ζ - s'.blockDensityAt Z' ζ'| ≤
      (T.side : ℝ) ^ 4 * Real.exp (-((2 ^ 20 * T.rt) * j)) := by
    refine hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h2 : (2 : ℝ) ^ 32 * j ≤ ((T.side * j - 2 * T.side : ℕ) : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr (pow_mul_le_mul_sub_of_large hT.L_ge (show 4 ≤ j by omega))
      rwa [Nat.cast_mul, show ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 by norm_num] at this
    have h3 := hT.rt_pos; simp only [TorusLumps.StepParameters.decayRate, hrt]
    suffices h4 : (T.rt / 2 ^ 12) * (2 ^ 32 * j) ≤ (T.rt / 2 ^ 12) * ((T.side * j - 2 * T.side : ℕ) : ℝ) by linarith
    · gcongr
  simp only []; rw [hj, sub_sub_sub_cancel_right, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg h0, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hc hx) ((mul_le_of_le_one_left (abs_nonneg _) h1).trans hp2)
private def tailMass (c : ℝ) : ℝ := (2 / (1 - Real.exp (-(c / 16)))) ^ 4

theorem sum_error_le {k : ℕ} {E₀ c : ℝ} (hE : 0 ≤ E₀) (hc : 0 < c) (hk : 1 ≤ k / 4) :
    (2 * ((k / 4 + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * (E₀ * Real.exp (-(c * (k / 4 : ℕ))))) +
      2 * (E₀ * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * (k / 4 + 1 : ℕ))) * tailMass c) ≤
      E₀ * (2 + 2 * Real.exp (2 * c) * tailMass c) * ((k : ℝ) + 1) ^ 4 * Real.exp (-(c * k / 8)) := by
  have hA : 0 ≤ tailMass c := by unfold tailMass; positivity
  set d := k / 4 with hd
  have hsize : 2 * ((d + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 * (d + 1) + 1 ≤ k + 1 by omega)
  have hpoly : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by simp)
  let E := Real.exp (-(c * k / 8))
  have h1 : Real.exp (-(c * d)) ≤ E := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 8 * d by exact_mod_cast (show k ≤ 8 * d by omega)) hc.le]
  have h2 : Real.exp (-(3 / 4 * c * (d + 1 : ℕ))) ≤ E := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 6 * (d + 1 : ℕ) by
      exact_mod_cast (show k ≤ 6 * (d + 1) by omega)) hc.le]
  calc
    _ ≤ ((k : ℝ) + 1) ^ 4 * (2 * (E₀ * E)) +
        ((k : ℝ) + 1) ^ 4 * (2 * (E₀ * Real.exp (2 * c) * E * tailMass c)) := by
      refine add_le_add ?_ (le_trans ?_ (le_mul_of_one_le_left (by positivity) hpoly)) <;> gcongr
    _ = _ := by unfold E; ring

section LocalComparison
variable (hodd : Odd R.params.side) {s : ChartSetting R n} {s' : ChartSetting R n'}
    (hs : s.IsAdmissible) (hs' : s'.IsAdmissible)
    {A : TorusSite n → FreeCoords s.free → ℝ} {A' : TorusSite n' → FreeCoords s'.free → ℝ} {J : ℕ} {E₀ c : ℝ}
    (hE : 0 ≤ E₀) (hc : 0 < c) (h12 : LocallyClosePair s s' A A' J fun j => E₀ * Real.exp (-(c * j)))
    (h11 : LocallyClosePair s s A A J fun j => E₀ * Real.exp (-(c * j)))
    (h22 : LocallyClosePair s' s' A' A' J fun j => E₀ * Real.exp (-(c * j)))
    {Y : TorusSite n} {Y' : TorusSite n'} {m k : ℕ} (hag : SettingsAgreeNear s s' Y Y' m) (hkm : k ≤ m)
    {η : FreeCoords s.free} {η' : FreeCoords s'.free} (hη : s.InBalls η) (hη' : s'.InBalls η')
    (hn : CoordsAgreeNear s s' Y Y' k η η') {q₀ : NearBondIndex} (hb : nearBond R.params.side Y q₀ ∈ s.free)
    (hb' : nearBond R.params.side Y' q₀ ∈ s'.free) (hq₀ : IsNearIndex R.params.side (k / 2) q₀)
include hodd hs hs' hE hc h12 h11 h22 hag hkm hη hη' hn hb hb' hq₀
theorem abs_sum_update_sub_le
    {v v₂ : EuclideanSpace ℝ (Fin 3)} (hv : coordNorm v ≤ R.ballRadius) (hv₂ : coordNorm v₂ ≤ R.ballRadius)
    (hk : J + 1 ≤ k / 4) : |(∑ Z, A Z (Function.update η ⟨_, hb⟩ v₂) - ∑ Z, A Z (Function.update η ⟨_, hb⟩ v)) -
        (∑ Z, A' Z (Function.update η' ⟨_, hb'⟩ v₂) - ∑ Z, A' Z (Function.update η' ⟨_, hb'⟩ v))| ≤
      (2 * ((k / 4 + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * (E₀ * Real.exp (-(c * (k / 4 : ℕ))))) +
        2 * (E₀ * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * (k / 4 + 1 : ℕ))) * tailMass c) := by
  classical
  set k₁ := k / 4 with hk₁
  have side := hag.lt_extent; have side' := hag.lt_extent'
  have hq₀k := DeepCutoff.isNearIndex_mono hq₀ (Nat.div_le_self k 2)
  have hfree (q) (hq : IsNearIndex R.params.side k q) := hag.free_iff q (DeepCutoff.isNearIndex_mono hq hkm)
  have nearv (w) : CoordsAgreeNear s s' Y Y' k (Function.update η ⟨_, hb⟩ w)
      (Function.update η' ⟨_, hb'⟩ w) :=
    coordsAgreeNear_update hodd (by omega) (by omega) hfree hn hq₀k w
  have bound {h g} (hh : h ∈ ({q₀.1} : Finset (Fin 4 → ℤ))) (hg : OffsetInBox (k₁ + 1 - 1) g) (l) :
      |(h + g) l| + k₁ ≤ k := by
    rw [Finset.mem_singleton] at hh; rw [hh, Pi.add_apply]
    have := hq₀.1 l; have := hg l
    have := abs_add_le (q₀.1 l) (g l); omega
  have inj {N : ℕ} [NeZero N] (U : TorusSite N) (hlt : 2 * k + 2 < N) :
      ∀ h ∈ ({q₀.1} : Finset (Fin 4 → ℤ)), ∀ h' ∈ ({q₀.1} : Finset (Fin 4 → ℤ)), ∀ g g',
      OffsetInBox (k₁ + 1 - 1) g → OffsetInBox (k₁ + 1 - 1) g' →
        (U + siteOfInt (h + g) = U + siteOfInt (h' + g') ↔ h + g = h' + g') :=
    fun h hh h' hh' g g' hg hg' => ⟨TorusLumps.offset_eq_of_box_lifts hlt (fun l => by have := bound hh hg l; omega)
      (fun l => by have := bound hh' hg' l; omega), fun e => by rw [e]⟩
  set f : TorusSite n → ℝ := fun Z => A Z (Function.update η ⟨_, hb⟩ v₂) - A Z (Function.update η ⟨_, hb⟩ v) with hf
  set f' : TorusSite n' → ℝ := fun Z => A' Z (Function.update η' ⟨_, hb'⟩ v₂) - A' Z (Function.update η' ⟨_, hb'⟩ v)
    with hf'
  have hJ : J ≤ k₁ := by omega
  have near (a) (ha : a ∈ ({q₀.1} : Finset (Fin 4 → ℤ))) (g) (hg : OffsetInBox (k₁ + 1 - 1) g) :
      |f (Y + siteOfInt (a + g)) - f' (Y' + siteOfInt (a + g))| ≤ 2 * (E₀ * Real.exp (-(c * k₁))) := by
    have hsh : SettingsAgreeNear s s' (Y + siteOfInt (a + g)) (Y' + siteOfInt (a + g)) k₁ :=
      settingsAgreeNear_shift hag fun l => by have := bound ha hg l; omega
    have n1 := coordsAgreeNear_shift (nearv v₂) (bound ha hg)
    have n2 := coordsAgreeNear_shift (nearv v) (bound ha hg)
    have a := h12 _ _ k₁ k₁ _ _ hsh le_rfl hJ n1 (inBalls_update s hη _ hv₂) (inBalls_update s' hη' _ hv₂)
    have b := h12 _ _ k₁ k₁ _ _ hsh le_rfl hJ n2 (inBalls_update s hη _ hv) (inBalls_update s' hη' _ hv)
    simp only [hf, hf']
    rw [sub_sub_sub_comm, two_mul]; exact (abs_sub _ _).trans (add_le_add a b)
  have hsums := TorusSums.twoTorusSumsBound n n' f f' {q₀.1} Y Y' (k₁ + 1) c
    (2 * (E₀ * Real.exp (-(c * k₁)))) E₀ hc (by positivity) hE (by omega) (Finset.singleton_nonempty _)
    (inj Y (by omega)) (inj Y' (by omega))
    (far_update_le hodd s hs h11 hb hq₀.2 hη hv hv₂ hk) (far_update_le hodd s' hs' h22 hb' hq₀.2 hη' hv hv₂ hk) near
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul, mul_one, tailMass] using hsums
theorem bondDifferential_close_of_locallyClose
    {M Q t : ℝ} (hk : J + 1 ≤ k / 4) (hρ : 0 < R.ballRadius) (hM : 0 < M) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hQ₁ : E₀ * (2 + 2 * Real.exp (2 * c) * tailMass c) * ((k : ℝ) + 1) ^ 4 * Real.exp (-(c * k / 8)) ≤ Q * t ^ 2)
    {μ row B : ℝ} (hd : s.DecayBounds (fun ζ => ∑ Z, A Z ζ) μ row B)
    (hd' : s'.DecayBounds (fun ζ => ∑ Z, A' Z ζ) μ row B) (hB : B ≤ M)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : ‖X‖ = 1) :
    |bondDifferential (fun ζ => ∑ Z, A Z ζ) η ⟨_, hb⟩ X - bondDifferential (fun ζ => ∑ Z, A' Z ζ) η' ⟨_, hb'⟩ X| ≤
      (Q + 4 * (2 * M) * R.ballRadius ^ 2) / R.ballRadius * t := by
  let b : s.free := ⟨_, hb⟩
  let b' : s'.free := ⟨_, hb'⟩
  have hval : η b = η' b' := hn.eq_of_free (DeepCutoff.isNearIndex_mono hq₀ (Nat.div_le_self k 2)) hb hb'
  have hv : η b ∈ Metric.closedBall 0 R.ballRadius :=
    mem_closedBall_zero_iff.mpr (by rw [← coordNorm_eq_norm]; exact hη b)
  refine abs_linear_le_of_increments
    (L := bondDifferential (fun ζ => ∑ Z, A Z ζ) η b - bondDifferential (fun ζ => ∑ Z, A' Z ζ) η' b')
    hρ (by positivity : 0 ≤ 2 * M) ht hv (fun w hw => ?_) hX
  have hstep := bondDifferential_sub_step hd hB hη b (w := w) hw
  have hstep' := bondDifferential_sub_step hd' hB hη' b' (w := w) (hval ▸ hw); rw [← hval] at hstep'
  have hosc := (abs_sum_update_sub_le (v := η b) (v₂ := η b + w) hodd hs hs' hE hc h12 h11 h22 hag hkm hη hη' hn hb hb' hq₀
    (hη b) (by rw [coordNorm_eq_norm]; exact mem_closedBall_zero_iff.mp hw) hk).trans
      ((sum_error_le (k := k) hE hc (by omega)).trans hQ₁)
  have hupd : Function.update η' b' (η b) = η' := by rw [hval, Function.update_eq_self]
  rw [Function.update_eq_self, hupd] at hosc; rw [_root_.sub_apply, abs_le]
  constructor <;> linarith only [abs_le.mp hosc, abs_le.mp hstep, abs_le.mp hstep']
end LocalComparison
end Main
theorem settingGradientsClose_of (hconv : SettingsUniformlyConvex) (hcost : CostHessianFloor) (hc2 : BlockCostsAgree)
    (hphi : BlockDensitiesClose) (hnum : PolynomialBelowExponential) : SettingGradientsClose := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hconv hcost) ?_
  rintro T hT ⟨⟨C₁, y₁, hC₁, H1⟩, ⟨C₂, y₂, hC₂, H2⟩⟩
  have hrt0 := hT.rt_pos; have hσ := hT.σ_pos
  have hLpos : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  set c : ℝ := 2 ^ 20 * T.rt with hc; have hc0 : 0 < c := by positivity
  have hA : 0 ≤ tailMass c := by unfold tailMass; positivity
  set Ec : ℝ := (T.side : ℝ) ^ 4 * T.threshold ^ 2 * T.N 0 with hEc
  have hN0 := N_zero_pos hT; have hEc0 : 0 ≤ Ec := by positivity
  set E : ℝ := Ec + (T.side : ℝ) ^ 4 with hE; have hE0 : 0 < E := by positivity
  set C₃ : ℝ := 2 + 2 * Real.exp (2 * c) * tailMass c with hC₃; have hC₃0 : 0 < C₃ := by positivity
  set M₀ : ℝ := C₁ + C₂ + 1 with hM₀; have hM₀0 : 0 < M₀ := by positivity
  set ρ : ℝ := T.threshold / 64 with hρ; have hρ0 : 0 < ρ := by positivity
  obtain ⟨y₃, hy₃, N⟩ := hnum ((E * C₃ + 8 * M₀ * ρ ^ 2) / ρ) T.rt (2 ^ 8 * T.side) 2 4 hrt0 (by positivity)
  refine ⟨max T.floorMin (max y₁ (max y₂ (max y₃ ((2 ^ 14 * (T.side : ℝ)) ^ 100)))), fun y hy R hOT n n' _ _ hn hn'
    s s' Y Y' m k η η' hs hs' hag hkm hkr near hη hη' q h h' X hq hX => ?_⟩
  obtain ⟨hR, hρA, hp, hyx, hstep⟩ := id hOT; simp only [max_le_iff] at hy
  obtain ⟨hyT, hy1, hy2, hy3', hy4⟩ := hy; have hy3 := hy3'.trans hyx
  have hx1 : 1 ≤ R.coupling := hy₃.trans hy3
  have hL : R.params.side = T.side := by rw [hR]; rfl
  have hodd : Odd R.params.side := by rw [hL]; exact hT.L_odd
  have hRρ : R.ballRadius = ρ := by show R.params.threshold / 64 = _; exact hR.symm ▸ (by rfl)
  have hrfloor : 2 ^ 14 * (T.side : ℝ) ≤ R.range :=
    (le_rpow_hundredth_of_pow_le (by positivity) (hy4.trans hyx)).trans (Nat.le_ceil _)
  have hk64 : 64 ≤ k := by
    suffices h64 : (64 : ℝ) ≤ k by exact_mod_cast h64
    refine le_trans ?_ hkr; rw [le_div_iff₀ (by positivity)]; linarith only [hrfloor]
  set J : ℕ := k / 4 - 1 with hJ; have hJ5 : 5 ≤ J := by omega
  have hJk : J + 1 ≤ k / 4 := by omega
  have hnum' := N R.coupling hy3 k hkr
  -- Pick a fraction small enough that the comparison error is quadratic in it.
  let W := ((k : ℝ) + 1) ^ 4; let t := Real.exp (-(T.rt * k)) * Real.exp (-(4 * T.rt * k))
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := by
    unfold t; rw [← Real.exp_add]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (add_nonpos (by simp; positivity) (by simp; positivity))⟩
  let Q := R.coupling * E * C₃ * W; let M := M₀ * R.coupling * W
  have hsize {A : ℝ} (hA : A ≤ R.coupling * E) : A * C₃ * ((k : ℝ) + 1) ^ 4 * Real.exp (-(c * k / 8)) ≤ Q * t ^ 2 := by
    unfold Q W t; rw [← Real.exp_add, ← Real.exp_nat_mul]; gcongr
    rw [hc]; push_cast; linarith only [mul_nonneg hrt0.le (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hF : R.coupling * ((Q + 4 * (2 * M) * R.ballRadius ^ 2) / R.ballRadius * t) ≤ Real.exp (-(4 * T.rt * k)) := by
    rw [hRρ]; unfold Q M W t
    convert mul_le_mul_of_nonneg_right hnum' (Real.exp_pos (-(4 * T.rt * k))).le using 1 <;> ring
  have hE' : R.coupling * Ec + (T.side : ℝ) ^ 4 ≤ R.coupling * E := by
    rw [hE, mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hx1)
  have hM0 : 0 < M := by unfold M W; positivity
  have hρR : 0 < R.ballRadius := by rw [hRρ]; exact hρ0
  have hMW : M₀ * R.coupling ≤ M := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  have hC₁x : C₁ * R.coupling ≤ M :=
    (mul_le_mul_of_nonneg_right (by unfold M₀; linarith : C₁ ≤ M₀) (by positivity)).trans hMW
  have hC₂x : C₂ ≤ M := (show C₂ ≤ M₀ by unfold M₀; linarith).trans ((le_mul_of_one_le_right hM₀0.le hx1).trans hMW)
  refine ⟨?_, fun hkr4 ν h0 h1 => ?_⟩
  · have standingConstraints := H2 y hy2 R hOT; have cs := standingConstraints n hn s hs
    have cs' := standingConstraints n' hn' s' hs'
    have key := bondDifferential_close_of_locallyClose (A := s.blockCostAt) (A' := s'.blockCostAt) (J := J)
      (E₀ := Ec) (c := c)
      (M := M) (Q := Q) hodd hs hs' hEc0 hc0
      (blockCost_locallyClose hc2 hT hyT hR hn hn' hs hs' hJ5) (blockCost_locallyClose hc2 hT hyT hR hn hn hs hs hJ5)
      (blockCost_locallyClose hc2 hT hyT hR hn' hn' hs' hs' hJ5) hag hkm hη hη' near h h' hq hJk hρR hM0 ht
      (hsize ((le_mul_of_one_le_left hEc0 hx1).trans ((le_add_of_nonneg_right (by positivity)).trans hE')))
      cs.toDecayBounds cs'.toDecayBounds hC₂x hX
    exact (mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ R.coupling)).trans hF
  · have standingConstraints := H1 y hy1 R hOT; have cs := (standingConstraints n hn s hs).2 ν h0 h1
    have cs' := (standingConstraints n' hn' s' hs').2 ν h0 h1
    have hxnn : 0 ≤ R.coupling := by linarith
    have hr : (R.range : ℝ) / 64 ≤ ((T.side * J - 2 * T.side : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 2 * T.side ≤ T.side * J by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))]
      push_cast
      have hkJ : (k : ℝ) ≤ 4 * (J : ℝ) + 8 := by exact_mod_cast (show k ≤ 4 * J + 8 by omega)
      rw [div_le_iff₀ (by positivity)] at hkr4
      linarith only [hrfloor, hkr4, mul_le_mul_of_nonneg_right hkJ hLpos.le]
    have key := bondDifferential_close_of_locallyClose
      (A := fun Z ζ => R.coupling * s.blockCostAt Z ζ - ν * s.blockDensityAt Z ζ - s.logJacobianAt Z ζ)
      (A' := fun Z ζ => R.coupling * s'.blockCostAt Z ζ - ν * s'.blockDensityAt Z ζ - s'.logJacobianAt Z ζ) (J := J)
      (E₀ := R.coupling * Ec + (T.side : ℝ) ^ 4) (c := c)
      (M := M) (Q := Q) hodd hs hs' (by positivity) hc0
      (potentialPart_locallyClose hc2 hphi hT hyT hR hstep.1 hxnn hn hn' hs hs' hJ5 hr h0 h1)
      (potentialPart_locallyClose hc2 hphi hT hyT hR hstep.1 hxnn hn hn hs hs hJ5 hr h0 h1)
      (potentialPart_locallyClose hc2 hphi hT hyT hR hstep.1 hxnn hn' hn' hs' hs' hJ5 hr h0 h1)
      hag hkm hη hη' near h h' hq hJk hρR hM0 ht
      (hsize hE')
      cs cs' hC₁x hX
    exact key.trans ((le_mul_of_one_le_left (by positivity) hx1).trans hF)
end SettingGradients
alias settingGradientsClose_holds := _root_.YangMills.Construction.ClusterExpansionOfAStep.SettingGradients.settingGradientsClose_of
end ClusterExpansionOfAStep
end YangMills.Construction
end
