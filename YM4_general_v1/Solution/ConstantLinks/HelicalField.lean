import Mathlib.Analysis.Quaternion  import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds  import Mathlib.Data.ZMod.ValMinAbs  import Mathlib.Tactic.Ring  import Solution.ConstantLinks.Helix  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.RunningCouplingSlope.HelicalTwist  open scoped Quaternion Real Topology  open BlockAverages TorusFields SlopeCoefficient  /-! A periodic flat connection and its transverse helix. The gauge winds in the (1,i) plane so that the transverse generator is j. An integer lift of a lattice coordinate gives the same phase across the periodic seam. -/
def axis : ℍ := ⟨0, 0, 1, 0⟩
def phase (x : ℝ) : ℍ := ⟨Real.cos x, Real.sin x, 0, 0⟩
def helix (x : ℝ) : ℍ := ⟨0, 0, Real.cos x, Real.sin x⟩
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by ext <;> simp [phase, Real.cos_add, Real.sin_add] <;> ring
@[simp] theorem phase_zero : phase 0 = 1 := by ext <;> simp [phase]
@[simp] theorem phase_normSq (x : ℝ) : Quaternion.normSq (phase x) = 1 := by rw [Quaternion.normSq_def']; simp [phase]
theorem phase_rotates (x : ℝ) : phase x * axis * star (phase x) = helix (2 * x) := by ext <;> simp [phase, axis, helix, Real.cos_two_mul', Real.sin_two_mul] <;> ring
section  variable {M : ℕ} {d : ℝ}
/-- The lattice angle uses the same centred representatives as the plane waves. -/ def winding (d : ℝ) (x : ZMod M) : ℍ := phase (d * x.valMinAbs)
/-- Any integer lift gives the same value as the centred lift, including at the seam. -/ theorem winding_cast (hd : d * M = 2 * π) (x : ℤ) : winding d (x : ZMod M) = phase (d * x) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x (x : ZMod M).valMinAbs M).mp (ZMod.coe_valMinAbs _).symm; unfold winding
  rw [(show d * ((x : ZMod M).valMinAbs : ℝ) = d * x + m * (2 * π) by
    rw [← hd, show (x : ZMod M).valMinAbs = x + M * m by
      rw [← hm]
      ring]
    push_cast; ring)]; simp [phase, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
theorem winding_step (hd : d * M = 2 * π) (x : ZMod M) : winding d (x + 1) = winding d x * phase d := by have hs := winding_cast hd (x.valMinAbs + 1); rwa [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs, Int.cast_add, Int.cast_one, mul_add, mul_one, phase_add] at hs
/-! Exact helical probe on TorusFields. -/
def directionI : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def directionJ : imaginaryQuaternions := ⟨axis, rfl⟩
theorem norm_directionI : ‖directionI‖ = 1 := Pullback.norm_quaternionI
theorem exp_I (d : ℝ) : (expUnit (d • directionI) : ℍ) = phase d := by rw [ColdStepAtMirrorFrames.coe_expUnit_smul norm_directionI]; ext <;> simp <;> simp [directionI, phase]
def torusGauge (d : ℝ) (x : TorusSite M) : UnitQuaternion := expUnit ((d * (x 0).valMinAbs) • directionI)
def uniformField (M : ℕ) (d t : ℝ) : TorusField M := fun _ i => if i = 0 then expUnit (d • directionI) else if i = 1 then expUnit (t • directionJ) else 1
def wave (d : ℝ) (c : TorusBond M) : imaginaryQuaternions := if c.2 = 1 then ⟨helix (2 * d * (c.1 0).valMinAbs), rfl⟩ else 0
theorem coe_gauge (d : ℝ) (x : TorusSite M) : (torusGauge d x : ℍ) = winding d (x 0) := exp_I _
theorem torusGauge_step [NeZero M] (hd : d = 2*π/M ∨ d = 0) (x : TorusSite M) : torusGauge d (x + TorusFields.unitStep M 0) = torusGauge d x * expUnit (d • directionI) := by rcases hd with rfl|rfl; · { apply Subtype.ext; rw [coe_gauge, Submonoid.coe_mul, coe_gauge, exp_I]; simp [TorusFields.unitStep, winding_step (show (2 * π / M) * M = 2 * π from div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M)))] }; · { simp [torusGauge,expUnit_at_zero] }
theorem torusGauge_side (d : ℝ) (x : TorusSite M) {i : Fin 4} (hi : i ≠ 0) : torusGauge d (x + TorusFields.unitStep M i) = torusGauge d x := by simp [torusGauge, TorusFields.unitStep, Ne.symm hi]
theorem wave_conj (d t : ℝ) (x : TorusSite M) : expUnit (t • wave d (x, 1)) = torusGauge d x * expUnit (t • directionJ) * (torusGauge d x)⁻¹ := by apply expUnit_conjugation; rw [Submodule.coe_smul, Submodule.coe_smul, mul_smul_comm, smul_mul_assoc]; congr 1; change helix _ = (torusGauge d x : ℍ) * axis * star (torusGauge d x : ℍ); rw [coe_gauge, winding, phase_rotates, mul_assoc (2 : ℝ)]
/-- Exact equality of the whole transverse path for every t. -/ theorem gauge_uniform_eq_wave [NeZero M] (hd : d = 2*π/M ∨ d = 0) (t : ℝ) : TorusFields.gaugeTransform (torusGauge d) (uniformField M d t) = expAlong M (wave d) t := by
  funext x i; unfold TorusFields.gaugeTransform expAlong uniformField; by_cases hi : i = 0
  · subst i; rw [torusGauge_step hd]; simp [wave, expUnit_at_zero]
  rw [torusGauge_side d x hi, if_neg hi]; by_cases hj : i = 1
  · subst i; rw [if_pos rfl, wave_conj]
  simp [wave, hj, expUnit_at_zero]
end  open Filter Diagonal  section  variable {m : ℕ} [NeZero m] {H : GaugeTotal} {d : ℝ}  /-! The finite helical contraction in the torus chart. -/
noncomputable def projectJ (X : Velocity m) : Velocity m := fun b => (X b : ℍ).imJ • thirdGenerator
noncomputable def projectK (X : Velocity m) : Velocity m := fun b => (X b : ℍ).imK • thirdGenerator
/-! Stability of the helical contraction under perturbed velocities modulo gauge. -/
omit [NeZero m] in
theorem projection_bound (X : Velocity m) (b : TorusBond m) : ‖projectJ X b‖ ≤ ‖X b‖ ∧ ‖projectK X b‖ ≤ ‖X b‖ := by change ‖(X b : ℍ).imJ • thirdGenerator‖ ≤ ‖(X b : ℍ)‖ ∧ ‖(X b : ℍ).imK • thirdGenerator‖ ≤ ‖(X b : ℍ)‖; simp only [norm_smul, show ‖thirdGenerator‖ = 1 from Pullback.norm_quaternionI, mul_one]; have h (i : Fin 4) := (PiLp.norm_apply_le (WithLp.toLp 2 (Quaternion.equivTuple ℝ (X b : ℍ))) i).trans_eq (Quaternion.norm_toLp_equivTuple _); exact ⟨h 2, h 3⟩
end  /-! Fixed-depth stability. The tangent velocities are in units of the corresponding step mesh. They may include arbitrary gradients. -/
