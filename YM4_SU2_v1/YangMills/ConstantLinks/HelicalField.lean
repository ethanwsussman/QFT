import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Ring
import YangMills.ConstantLinks.Helix

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.HelicalTwist
open scoped Quaternion Real Topology
open BlockAverages TorusFields SlopeCoefficient
open LocalDensityCoefficient (hessianAtTrivial_eq_inner_mul)

/-! A periodic flat connection and its transverse helix. The gauge winds
in the (1,i) plane so that the transverse generator is j. An integer lift
of a lattice coordinate gives the same phase across the periodic seam. -/

def axis : ℍ := ⟨0, 0, 1, 0⟩
def phase (x : ℝ) : ℍ := ⟨Real.cos x, Real.sin x, 0, 0⟩
def helix (x : ℝ) : ℍ := ⟨0, 0, Real.cos x, Real.sin x⟩

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  ext <;> simp <;> simp [phase, Real.cos_add, Real.sin_add]
  ring

@[simp] theorem phase_zero : phase 0 = 1 := by ext <;> simp [phase]

@[simp] theorem phase_normSq (x : ℝ) : Quaternion.normSq (phase x) = 1 := by
  rw [Quaternion.normSq_def']; simp [phase]

theorem phase_rotates (x : ℝ) : phase x * axis * star (phase x) = helix (2 * x) := by
  ext <;> simp <;> simp [phase, axis, helix, Real.cos_two_mul', Real.sin_two_mul] <;> ring

section
variable {M : ℕ} {d : ℝ}

/-- The lattice angle uses the same centred representatives as the plane waves. -/
def winding (d : ℝ) (x : ZMod M) : ℍ := phase (d * x.valMinAbs)

/-- Any integer lift gives the same value as the centred lift, including at the seam. -/
theorem winding_cast (hd : d * M = 2 * π) (x : ℤ) : winding d (x : ZMod M) = phase (d * x) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x (x : ZMod M).valMinAbs M).mp (ZMod.coe_valMinAbs _).symm
  have he : d * ((x : ZMod M).valMinAbs : ℝ) = d * x + m * (2 * π) := by
    rw [← hd, show (x : ZMod M).valMinAbs = x + M * m by
      rw [← hm]
      ring]
    push_cast; ring
  unfold winding
  rw [he]; simp [phase, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem winding_step (hd : d * M = 2 * π) (x : ZMod M) : winding d (x + 1) = winding d x * phase d := by
  have hs := winding_cast hd (x.valMinAbs + 1)
  rwa [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs, Int.cast_add, Int.cast_one, mul_add,
    mul_one, phase_add] at hs

/-! Exact helical probe on TorusFields. -/

def directionI : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def directionJ : imaginaryQuaternions := ⟨axis, rfl⟩

theorem norm_directionI : ‖directionI‖ = 1 := Pullback.norm_quaternionI

theorem exp_I (d : ℝ) : (expUnit (d • directionI) : ℍ) = phase d := by
  rw [ColdStepAtMirrorFrames.coe_expUnit_smul norm_directionI]
  ext <;> simp <;> simp [directionI, phase]

def torusGauge (d : ℝ) (x : TorusSite M) : UnitQuaternion := expUnit ((d * (x 0).valMinAbs) • directionI)

def uniformField (M : ℕ) (d t : ℝ) : TorusField M := fun _ i =>
  if i = 0 then expUnit (d • directionI) else if i = 1 then expUnit (t • directionJ) else 1

def wave (d : ℝ) (c : TorusBond M) : imaginaryQuaternions :=
  if c.2 = 1 then ⟨helix (2 * d * (c.1 0).valMinAbs), rfl⟩ else 0

theorem coe_gauge (d : ℝ) (x : TorusSite M) : (torusGauge d x : ℍ) = winding d (x 0) := exp_I _

theorem torusGauge_step [NeZero M] (hd : d = 2*π/M ∨ d = 0) (x : TorusSite M) :
    torusGauge d (x + TorusFields.unitStep M 0) = torusGauge d x * expUnit (d • directionI) := by
  rcases hd with rfl|rfl
  · apply Subtype.ext; rw [coe_gauge, Submonoid.coe_mul, coe_gauge, exp_I]
    have h : (2 * π / M) * M = 2 * π := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
    simp [TorusFields.unitStep, winding_step h]
  · simp [torusGauge,expUnit_at_zero]

theorem torusGauge_side (d : ℝ) (x : TorusSite M) {i : Fin 4} (hi : i ≠ 0) :
    torusGauge d (x + TorusFields.unitStep M i) = torusGauge d x := by
  simp [torusGauge, TorusFields.unitStep, Ne.symm hi]

theorem wave_conj (d t : ℝ) (x : TorusSite M) :
    expUnit (t • wave d (x, 1)) = torusGauge d x * expUnit (t • directionJ) * (torusGauge d x)⁻¹ := by
  apply expUnit_conjugation; rw [Submodule.coe_smul, Submodule.coe_smul, mul_smul_comm, smul_mul_assoc]
  congr 1; change helix _ = (torusGauge d x : ℍ) * axis * star (torusGauge d x : ℍ)
  rw [coe_gauge, winding, phase_rotates, mul_assoc (2 : ℝ)]

/-- Exact equality of the whole transverse path for every t. -/
theorem gauge_uniform_eq_wave [NeZero M] (hd : d = 2*π/M ∨ d = 0) (t : ℝ) :
    TorusFields.gaugeTransform (torusGauge d) (uniformField M d t) = expAlong M (wave d) t := by
  funext x i; unfold TorusFields.gaugeTransform expAlong uniformField
  by_cases hi : i = 0
  · subst i; rw [torusGauge_step hd]; simp [wave, expUnit_at_zero]
  rw [torusGauge_side d x hi, if_neg hi]; by_cases hj : i = 1
  · subst i; rw [if_pos rfl, wave_conj]
  simp [wave, hj, expUnit_at_zero]
end

open Filter Diagonal

section
variable {m : ℕ} [NeZero m] {H : GaugeTotal} {d : ℝ}

/-! The finite helical contraction in the torus chart. -/
private theorem inner_imaginary (X X' : imaginaryQuaternions) : inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) =
    (X : ℍ[ℝ]).imI * (X' : ℍ[ℝ]).imI + (X : ℍ[ℝ]).imJ * (X' : ℍ[ℝ]).imJ + (X : ℍ[ℝ]).imK * (X' : ℍ[ℝ]).imK := by
  have h1 : (X : ℍ[ℝ]).re = 0 := X.2
  have h2 : (X' : ℍ[ℝ]).re = 0 := X'.2
  rw [Quaternion.inner_def]; simp [h1, h2]

lemma cosine_one (t : ℝ) : cosine (m := m) t 1 = cosinePhase t := funext fun x => by
  simp [cosine, Diagonal.phase, cosinePhase, Complex.exp_re]
lemma cosine_I (t : ℝ) : cosine (m := m) t (-Complex.I * 1) = sinePhase t := funext fun x => by
  simp [cosine, Diagonal.phase, sinePhase, Complex.mul_re, Complex.exp_im]

noncomputable def projectJ (X : Velocity m) : Velocity m := fun b => (X b : ℍ).imJ • thirdGenerator

noncomputable def projectK (X : Velocity m) : Velocity m := fun b => (X b : ℍ).imK • thirdGenerator

omit [NeZero m] in
theorem project_wave (d : ℝ) : projectJ (wave (M := m) d) = planeWaveOnTorus (cosinePhase (2*d)) ∧
    projectK (wave (M := m) d) = planeWaveOnTorus (sinePhase (2*d)) := by
  constructor <;> funext b <;> by_cases hb : b.2 = 1 <;>
    simp [projectJ, projectK, planeWaveOnTorus, secondAxis, wave, hb, helix, cosinePhase, sinePhase, centredCoords]

theorem mixed_wave (ht : IsGaugeTotalAt H m) (X : Velocity m) (d : ℝ) : d₂ H m X (wave d) = d₂ H m (projectJ X)
    (planeWaveOnTorus (cosinePhase (2*d))) + d₂ H m (projectK X) (planeWaveOnTorus (sinePhase (2*d))) := by
  rw [expand ht _ _ 0, expand ht _ _ 0, expand ht _ _ 0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_; simp only [Diagonal.gradient, Pi.zero_apply, sub_zero]
  rw [hessianAtTrivial_eq_inner_mul ht, hessianAtTrivial_eq_inner_mul ht b c (projectJ X b),
      hessianAtTrivial_eq_inner_mul ht b c (projectK X b)]
  simp only [inner_imaginary]
  have zi (r : ℝ) : (r • (thirdGenerator : ℍ)).imI = r := by change r * 1 = r; exact mul_one r
  have zj (r : ℝ) : (r • (thirdGenerator : ℍ)).imJ = 0 := by change r * 0 = 0; exact mul_zero r
  have zk (r : ℝ) : (r • (thirdGenerator : ℍ)).imK = 0 := by change r * 0 = 0; exact mul_zero r
  by_cases hh : c.2 = 1 <;>
    simp [projectJ, projectK, zi, zj, zk, planeWaveOnTorus, secondAxis,
      wave, hh, helix, cosinePhase, sinePhase, centredCoords, add_mul]

theorem wave_contraction (ht : IsGaugeTotalAt H m) (hd : d*m = 2*π) :
    d₂ H m (wave d) (wave d) - d₂ H m (wave 0) (wave 0) = (m:ℝ)^4 * ((2*d)^2 * finiteProbe H m (2*d)) := by
  have h (s : ℝ) (j : ℤ) (hs : 2*s*m = 2*π*j) : d₂ H m (wave s) (wave s) = (m:ℝ)^4 * cosineTotal H m (2*s) := by
    rw [mixed_wave ht, (project_wave s).1, (project_wave s).2]
    simpa only [cosine_one, cosine_I, show ‖(1:ℂ)‖ = 1 by simp, one_pow, one_mul] using (paired ht hs 1)
  rw [h d 2 (by push_cast; linarith), h 0 0 (by simp), mul_zero, ← mul_sub, probe_mul]

/-! Stability of the helical contraction under perturbed velocities modulo gauge. -/
omit [NeZero m] in
theorem projection_bound (X : Velocity m) (b : TorusBond m) : ‖projectJ X b‖ ≤ ‖X b‖ ∧ ‖projectK X b‖ ≤ ‖X b‖ := by
  change ‖(X b : ℍ).imJ • thirdGenerator‖ ≤ ‖(X b : ℍ)‖ ∧ ‖(X b : ℍ).imK • thirdGenerator‖ ≤ ‖(X b : ℍ)‖
  simp only [norm_smul, show ‖thirdGenerator‖ = 1 from Pullback.norm_quaternionI, mul_one]
  have h (i : Fin 4) := (PiLp.norm_apply_le (WithLp.toLp 2 (Quaternion.equivTuple ℝ (X b : ℍ))) i).trans_eq
    (Quaternion.norm_toLp_equivTuple _)
  exact ⟨h 2, h 3⟩

variable {C θ u D : ℝ}

theorem mixed_helix_bound (ht : IsGaugeTotalAt H m) (hd : Decay H m C θ) (hc : 0 ≤ C) (hθ : 0 < θ) (hu : 1 ≤ u*m)
    {j : ℤ} (hfreq : 2*d*m = 2*π*j) (hd' : |2*d| ≤ u) (X : Velocity m) :
    |d₂ H m X (wave d)| ≤ (68*u*C*cellMass θ) * ∑ b, ‖X b‖ := by
  have hp : 0 ≤ u := (abs_nonneg _).trans hd'
  have h₁ := slow hfreq hd' 1 (by simp)
  have h₂ := slow hfreq hd' (-Complex.I * 1) (by simp); rw [cosine_one] at h₁
  rw [cosine_I] at h₂
  have hm := cellMass_nn θ
  have he₁ := (mixed_bound ht hd hc hθ hu h₁ (projectJ X)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => (projection_bound X b).1)) (by positivity))
  have he₂ := (mixed_bound ht hd hc hθ hu h₂ (projectK X)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => (projection_bound X b).2)) (by positivity))
  rw [mixed_wave ht]; exact (abs_add_le _ _).trans ((add_le_add he₁ he₂).trans_eq (by ring))

noncomputable def cost (C θ D : ℝ) := C * cellMass θ * (136 * (D + 4) + D)

theorem stable_helix (ht : IsGaugeTotalAt H m) (hd : Decay H m C θ)
    (hc : 0 ≤ C) (hθ : 0 < θ) (hu : 1 ≤ u*m) (hu1 : u ≤ 1) {j : ℤ} (hfreq : 2*d*m = 2*π*j) (hd' : |2*d| ≤ u)
    (hD : 0 ≤ D) {A : Velocity m} (ha : Close u D A (wave d)) :
    |d₂ H m A A - d₂ H m (wave d) (wave d)| ≤ cost C θ D * m^4*u^3 := by
  have hu' : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hu) (by positivity)
  obtain ⟨φ, X, hx, hE⟩ := ha; rw [← gauge_remove ht A φ, hx]
  simp only [map_add, add_apply, symmetric ht (wave d) X]; have hm := cellMass_nn θ
  have hm₁ := (mixed_helix_bound ht hd hc hθ hu hfreq hd' X).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le X hu' hE) (by positivity))
  have hm₂ := (self_bound ht hd hc hθ X).trans (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu'.le hu1 (by norm_num : 3 ≤ 4)) (by positivity))) (by positivity))
  rw [abs_le]; unfold cost
  constructor <;> linarith only [abs_le.mp hm₁,abs_le.mp hm₂]
end

variable {m : ℕ} [NeZero m] {H : GaugeTotal} {D : ℝ}

/-! Fixed-depth stability. The tangent velocities are in units of the
corresponding step mesh. They may include arbitrary gradients. -/
noncomputable def readout (H : GaugeTotal) (m : ℕ) [NeZero m] (A B : Velocity m) : ℝ :=
  (d₂ H m A A - d₂ H m B B) / ((m:ℝ)^4 * (4*π/m)^2)

/-- Physical normalization cancels the mesh once the velocities have been rescaled. -/
theorem readout_physical {r N s : ℝ} (hr : (m:ℝ)*r = N) (hs : s*N = 2*π) (A B : Velocity m) :
    (d₂ H m (r • A) (r • A) - d₂ H m (r • B) (r • B)) / (4*s^2*N^4) = readout H m A B := by
  have hN : N ≠ 0 := right_ne_zero_of_mul (hs ▸ (by positivity : (2:ℝ)*π ≠ 0) : s*N ≠ 0)
  have hS : s ≠ 0 := left_ne_zero_of_mul (hs ▸ (by positivity : (2:ℝ)*π ≠ 0) : s*N ≠ 0)
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hd : r*s*m = 2*π := by rw [← hs, ← hr]; ring
  have hd' : 2*(r*s) = 4*π/m := (eq_div_iff hm).mpr (by linarith)
  simp only [map_smul, smul_apply, smul_eq_mul, readout]
  rw [div_eq_div_iff (by positivity) (by positivity), ← hd', ← hr]; ring

/-- A pair of winding and untwisted tangent vectors, each perturbed by
a gradient and a linkwise error of order O(m⁻²) in root-mean-square. -/
def Nearby (H : GaugeTotal) (m : ℕ) [NeZero m] (D y : ℝ) : Prop := ∃ A B : Velocity m,
    Close (4*π/m) D A (wave (2*π/m)) ∧ Close (4*π/m) D B (wave 0) ∧ y = readout H m A B

theorem nearby_bound {C θ y : ℝ} (ht : IsGaugeTotalAt H m) (hd : Decay H m C θ)
    (hc : 0 ≤ C) (hθ : 0 < θ) (hD : 0 ≤ D) (hm : 4*π/m ≤ 1) (hy : Nearby H m D y) :
    |y - finiteProbe H m (4*π/m)| ≤ 2 * cost C θ D * (4*π/m) := by
  obtain ⟨A,B,hA,hB,rfl⟩ := hy
  let d : ℝ := 2*π/m
  let u : ℝ := 4*π/m
  have hmp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hup : 0 < u := by unfold u; positivity
  have he : 2*d = u := by unfold d u; ring
  have hdm : d*m = 2*π := div_mul_cancel₀ _ hmp.ne'
  have hu : 1 ≤ u*m := by rw [← he, mul_assoc, hdm]; linarith [Real.pi_gt_three]
  have h₁ := stable_helix ht hd hc hθ hu hm (j := 2)
    (d := d) (by rw [mul_assoc, hdm]; push_cast; ring) (by rw [he, abs_of_pos hup]) hD hA
  have h₂ := stable_helix ht hd hc hθ hu hm (j := 0) (d := 0) (by simp) (by simpa using hup.le) hD hB
  have hx := he ▸ wave_contraction ht hdm
  change |(d₂ H m A A - d₂ H m B B) / ((m:ℝ)^4 * u^2) - finiteProbe H m u| ≤ _
  rw [div_sub' (by positivity : (m:ℝ)^4*u^2 ≠ 0), abs_div, abs_of_pos (show 0 < (m:ℝ)^4*u^2 by positivity),
      div_le_iff₀ (by positivity), abs_le]
  change -(2 * cost C θ D * u * ((m:ℝ)^4 * u^2)) ≤ _ ∧ _ ≤ 2 * cost C θ D * u * ((m:ℝ)^4 * u^2)
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, hx]

theorem nearby_limit {w : ℕ → ℕ} [∀ n, NeZero (w n)] {v : ℝ} {y : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (hv : HasSlopeCoefficient atTop H v)
    (hD : 0 ≤ D) (hy : ∀ᶠ n in atTop, Nearby H (w n) D (y n)) : Tendsto y atTop (𝓝 v) := by
  have hu : Tendsto (fun n => 4*π/(w n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hw)
  have ht : Tendsto (fun n => 4*π/(w n : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hu, ?_⟩; filter_upwards with n
    change 4 * π / (w n : ℝ) ≠ 0
    have : 0 < w n := NeZero.pos _; positivity
  suffices hd : Tendsto (fun n => y n - finiteProbe H (w n) (4*π/w n)) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hd.add (finiteProbe_tendsto hv hw ht)
  obtain ⟨_,hK,_⟩ := hv
  obtain ⟨C,θ,hθ,hd⟩ := hK.exp_decay
  have he := hu.const_mul (2 * cost |C| θ D); rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hy, hw.eventually hK.eventually_isGaugeTotalAt, hw.eventually hd,
    hu.eventually_lt_const zero_lt_one] with n hn ht hc h
  have he' : Decay H (w n) |C| θ := fun b b' x x' hx hx' =>
    (hc b b' x x' hx hx').trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs]; exact nearby_bound ht he' (abs_nonneg C) hθ hD h.le hn
end YangMills.Construction.RunningCouplingSlope.HelicalTwist
