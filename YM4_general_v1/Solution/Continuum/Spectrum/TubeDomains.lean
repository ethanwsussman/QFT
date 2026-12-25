import Solution.Lattice.Coordinates.PeriodicLattices  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  set_option autoImplicit false
section  open Filter  open scoped Topology  namespace YangMills.BranchHot  open Construction.PeriodicLattice
/-- At every sufficiently large shift u, the reference pair has a uniform positive response as the cutoff k grows. The run has depth k + u. -/ def FiniteReferencePairLowerBoundFor (bounded : ℕ → ℝ → Prop) (response : ℕ → ℕ → ℝ → ℝ) (mFloor : ℕ) : Prop := ∀ᶠ u : ℕ in atTop, ∀ m : ℕ+, mFloor ≤ (m : ℕ) → ∃ ρ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ β, bounded (k + u) β → ρ ≤ response ((m : ℕ) + u) k β
variable {L : ℕ} {bounded : ℕ → ℝ → Prop} {response : ℕ → ℕ → ℝ → ℝ}
/-- At a fixed shift the running inverse coupling is comparable to σ log(Lᵘ). Choose u large enough to make the comparison error small, then keep u fixed so that removing the normalization leaves a strictly positive lower bound. -/ theorem finiteReferencePair_of_comparison (hL : 1 < L) (x : ℝ → ℕ → ℝ) {a q σ : ℝ} (ha : 0 < a) (hq : 0 < q) (hσ : 0 < σ) (V X : ℝ) (hscale : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ K β, bounded K β → ∀ u ≤ K, ∀ r : ℝ, 1 < r → r ≤ (L : ℝ) ^ u → (L : ℝ) ^ u ≤ L * r → |x β (K-u) / (σ * Real.log r) - 1| ≤ e r) (err : ℝ → ℕ → ℝ) (herr : Tendsto (fun z : ℝ × ℕ => err z.1 z.2) atTop (𝓝 0)) (hcompare : ∀ m : ℕ+, V ≤ (L : ℝ) ^ (m : ℕ) → ∀ (u K : ℕ) (β : ℝ), u ≤ K → bounded K β → X ≤ x β (K-u) → |x β (K-u) ^ 2 * (a ^ 2 * response ((m : ℕ)+u) (K-u) β) - q| ≤ err (x β (K-u)) (K-u)) : ∃ mFloor : ℕ, FiniteReferencePairLowerBoundFor bounded response mFloor := by
  obtain ⟨⟨e, he, hdist⟩, ⟨⟨x₀,k₀⟩, h₀⟩⟩ := hscale, eventually_atTop.mp (herr.eventually_le_const (half_pos hq)); have hLr : (1 : ℝ) < L := (by exact_mod_cast hL); obtain ⟨mFloor, hmFloor⟩ := pow_unbounded_of_one_lt V hLr; let c (u : ℕ) := σ * Real.log ((L : ℝ)^u); have hpow := tendsto_pow_atTop_atTop_of_one_lt hLr; have hc : Tendsto c atTop atTop := (Real.tendsto_log_atTop.comp hpow).const_mul_atTop hσ; let X₁ := max (max X 1) x₀; refine ⟨mFloor, ?_⟩; filter_upwards [hpow.eventually_gt_atTop 1, hc.eventually_ge_atTop (2 * X₁), (he.comp hpow).eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with u hR hu he'
  have h1 : 1 ≤ X₁ := (le_max_right ..).trans (le_max_left ..); have hcu : 0 < c u := (by linarith only [h1, hu]); intro m hm; refine ⟨q / (2 * (2 * c u)^2 * a^2), by positivity, ?_⟩; filter_upwards [eventually_ge_atTop k₀] with k hk β hb; have h := hdist (k+u) β hb u (Nat.le_add_left ..) _ hR le_rfl (le_mul_of_one_le_left (zero_lt_one.trans hR).le hLr.le); rw [Nat.add_sub_cancel] at h; change |x β k / c u - 1| ≤ _ at h; obtain ⟨hl,hh⟩ := abs_le.mp (h.trans he'); have hx : X₁ ≤ x β k := (by linarith only [hu, ((le_div_iff₀ hcu).mp (show 1/2 ≤ x β k / c u by linarith only [hl]))]); have hcap : x β k ≤ 2 * c u := (div_le_iff₀ hcu).mp (by linarith only [hh])
  have hcomp := hcompare m (hmFloor.le.trans (pow_le_pow_right₀ hLr.le hm)) u (k+u) β (Nat.le_add_left ..) hb; rw [Nat.add_sub_cancel] at hcomp; obtain ⟨hsmall, hX⟩ := h₀ (x β k,k) ⟨(le_max_right ..).trans hx, hk⟩, ((le_max_left X 1).trans ((le_max_left ..).trans hx) : X ≤ x β k); have heq := (abs_le.mp ((hcomp hX).trans hsmall)).1; obtain ⟨hlow, hx'⟩ := (show q / 2 ≤ x β k ^ 2 * (a ^ 2 * response ((m : ℕ)+u) k β) by linarith only [heq]), zero_lt_one.trans_le (h1.trans hx); have hpos := nonneg_of_mul_nonneg_right ((half_pos hq).le.trans hlow) (sq_pos_of_pos hx'); exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hlow, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le hcap 2) hpos])
/-- Fix one shift for all cutoffs. Colder runs retain every property P that holds up to the depth of the trial. -/ theorem all_cutoff_trial_of_finitePairLowerBound {P : ℕ → ℝ → Prop} (hL : 4 ≤ L) (hPair : ∃ mFloor : ℕ, FiniteReferencePairLowerBoundFor bounded response mFloor) (b : ℕ → ℝ) (hBounded : ∀ K, bounded K (b K)) (hpos : ∀ K, 0 < b K) (htail : ∀ K k, k ≤ K → ∀ β ≥ b K, P k β) : ∃ (M : ℕ+) (ρ : ℝ), 8 ≤ torusSide L M ∧ 0 < ρ ∧ ∀ᶠ k : ℕ in atTop, ∃ β : ℝ, 0 < β ∧ ρ < response M k β ∧ ∀ t ≥ β, P k t := by
  obtain ⟨mFloor, h⟩ := hPair; obtain ⟨u, hu⟩ := Filter.Eventually.exists h; let m : ℕ+ := ⟨mFloor + 1, Nat.succ_pos _⟩; obtain ⟨ρ, hρ, hbound⟩ := hu m (Nat.le_succ _); let M : ℕ+ := ⟨(m : ℕ) + u, m.pos.trans_le (Nat.le_add_right ..)⟩; refine ⟨M, ρ/2, (by unfold torusSide; have hp : L ≤ L ^ (M : ℕ) := Nat.le_self_pow M.pos.ne' _; exact_mod_cast (show 8 ≤ 2 * L ^ (M : ℕ) by omega)), half_pos hρ, ?_⟩
  filter_upwards [hbound] with k hk using ⟨b (k+u), hpos _, (half_lt_self hρ).trans_le (hk _ (hBounded _)), htail _ k (Nat.le_add_right ..)⟩
end YangMills.BranchHot  end  noncomputable section  namespace YangMills.Construction.RealPlane
def planeComponent (x : Fin 4 → ℝ) : RealPlane := !₂[x 3, x 0]
def orthogonalComponent (x : Fin 4 → ℝ) : RealPlane := !₂[x 1, x 2]
def ofComponents (y z : RealPlane) : Fin 4 → ℝ := ![y 1, z 0, z 1, y 0]
def embedFour (y : RealPlane) : Fin 4 → ℝ := y 0 • PeriodicLattice.coordVec 3 + y 1 • PeriodicLattice.coordVec 0
def rotate (t : ℝ) (y : RealPlane) : RealPlane := !₂[y 0 * Real.cos t - y 1 * Real.sin t, y 0 * Real.sin t + y 1 * Real.cos t]
private def complexRotation (t : ℝ) : RealPlane ≃ₗᵢ[ℝ] RealPlane := let e := Complex.orthonormalBasisOneI.repr
  e.symm.trans ((_root_.rotation (Circle.exp t)).trans e)
private theorem rotate_eq (t : ℝ) (x : RealPlane) : rotate t x = complexRotation t x := by
  ext i
  fin_cases i <;> simp [rotate, complexRotation, Complex.orthonormalBasisOneI_repr_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
private theorem rotate_symm (t : ℝ) : (complexRotation t).symm = complexRotation (-t) := by simp [complexRotation, Circle.exp_neg]; rfl
/-- Plane rotations as linear isometries, for use on functions and their supports. -/
def rotateIsometry (t : ℝ) : RealPlane ≃ₗᵢ[ℝ] RealPlane where
  toFun := RealPlane.rotate t
  invFun := RealPlane.rotate (-t)
  left_inv x := by simp only [rotate_eq, ← rotate_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by simp only [rotate_eq, ← rotate_symm, LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := by simp only [rotate_eq, map_add]
  map_smul' c x := by simp [rotate_eq]
  norm_map' x := by simp [rotate_eq]
def rotateFour (t : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := ofComponents (rotate t (planeComponent x)) (orthogonalComponent x)
theorem ofComponents_planeComponent_orthogonalComponent (x : Fin 4 → ℝ) : ofComponents (planeComponent x) (orthogonalComponent x) = x := funext fun i => by fin_cases i <;> simp [ofComponents, planeComponent, orthogonalComponent]
theorem planeComponent_ofComponents (y z : RealPlane) : planeComponent (ofComponents y z) = y := by ext i; fin_cases i <;> simp [ofComponents, planeComponent]
theorem orthogonalComponent_ofComponents (y z : RealPlane) : orthogonalComponent (ofComponents y z) = z := by ext i; fin_cases i <;> simp [ofComponents, orthogonalComponent]
theorem embedFour_eq_ofComponents (y : RealPlane) : embedFour y = ofComponents y 0 := funext fun i => by fin_cases i <;> simp [embedFour, ofComponents, PeriodicLattice.coordVec]
open MeasureTheory
def complexProfiles : Set (RealPlane → ℂ) := {α | ContDiff ℝ 1 α ∧ HasCompactSupport α}
def realLabels : Set (RealPlane → ℝ) := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ}
def productFunction (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (x : Fin 4 → ℝ) : ℂ := α (planeComponent x) * (φ (orthogonalComponent x) : ℂ)
def translateProfile (u : RealPlane) (α : RealPlane → ℂ) : RealPlane → ℂ := fun y => α (y - u)
def profileL1Norm (α : RealPlane → ℂ) : ℝ := ∫ y, ‖α y‖
end YangMills.Construction.RealPlane  section  open Complex ComplexConjugate  namespace YangMills.Construction.ForwardTube
def lightConePlus (v : ℂ × ℂ) : ℂ := v.1 + I * v.2
def lightConeMinus (v : ℂ × ℂ) : ℂ := v.1 - I * v.2
def ofLightConeCoords (a b : ℂ) : ℂ × ℂ := (1 / 2 * (a + b), 1 / (2 * I) * (a - b))
theorem ofLightConeCoords_lightConePlus_lightConeMinus (v : ℂ × ℂ) : ofLightConeCoords (lightConePlus v) (lightConeMinus v) = v := by obtain ⟨x, y⟩ := v; have hI : (I : ℂ) ≠ 0 := I_ne_zero; simp only [ofLightConeCoords, lightConePlus, lightConeMinus, Prod.mk.injEq]; constructor <;> field_simp <;> ring
theorem lightConePlus_ofLightConeCoords (a b : ℂ) : lightConePlus (ofLightConeCoords a b) = a := by have hI : (I : ℂ) ≠ 0 := I_ne_zero; simp only [ofLightConeCoords, lightConePlus]; field_simp; ring
theorem lightConeMinus_ofLightConeCoords (a b : ℂ) : lightConeMinus (ofLightConeCoords a b) = b := by have hI : (I : ℂ) ≠ 0 := I_ne_zero; simp only [ofLightConeCoords, lightConeMinus]; field_simp; ring
def forwardTube : Set (ℂ × ℂ) := {v | (lightConePlus v).re > 0 ∧ (lightConeMinus v).re > 0}
def tubeStar (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, -conj v.2)
def complexBoost (z : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := ofLightConeCoords (exp (I * z) * lightConePlus v) (exp (-(I * z)) * lightConeMinus v)
theorem lightConePlus_complexBoost (z : ℂ) (v : ℂ × ℂ) : lightConePlus (complexBoost z v) = exp (I * z) * lightConePlus v := lightConePlus_ofLightConeCoords _ _
theorem lightConeMinus_complexBoost (z : ℂ) (v : ℂ × ℂ) : lightConeMinus (complexBoost z v) = exp (-(I * z)) * lightConeMinus v := lightConeMinus_ofLightConeCoords _ _
namespace GramKernelArgs
theorem eq_of_lightCone {u v : ℂ × ℂ} (hp : lightConePlus u = lightConePlus v) (hm : lightConeMinus u = lightConeMinus v) : u = v := by rw [← ofLightConeCoords_lightConePlus_lightConeMinus u, ← ofLightConeCoords_lightConePlus_lightConeMinus v, hp, hm]
end GramKernelArgs  namespace RotationRules
theorem complexBoost_eq (z : ℂ) (v : ℂ × ℂ) : complexBoost z v = (v.1 * Complex.cos z - v.2 * Complex.sin z, v.1 * Complex.sin z + v.2 * Complex.cos z) := by refine GramKernelArgs.eq_of_lightCone ?_ ?_; · { rw [lightConePlus_complexBoost, mul_comm I z, Complex.exp_mul_I]; unfold lightConePlus; linear_combination (v.2 * Complex.sin z) * Complex.I_sq }; · { rw [lightConeMinus_complexBoost, mul_comm I z, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; unfold lightConeMinus; linear_combination (v.2 * Complex.sin z) * Complex.I_sq }
theorem isLinearMap_complexBoost (z : ℂ) : IsLinearMap ℂ (complexBoost z) := by
  refine ⟨fun v w => ?_, fun c v => ?_⟩ <;>
    ext1 <;> simp only [complexBoost_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
end RotationRules
def conjPair (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, conj v.2)
def timeTranslate (s : ℝ) : ℂ × ℂ := ((s : ℂ), 0)
def shiftedTuples (A : Set (ℂ × ℂ)) (n : ℕ) (η : ℝ) : Set (Fin n → ℂ × ℂ) := {x | (∀ h : 0 < n, x ⟨0, h⟩ - timeTranslate (η / 4) ∈ A) ∧ ∀ (i : ℕ) (h : i + 1 < n), x ⟨i + 1, h⟩ - x ⟨i, by omega⟩ - timeTranslate (η / 2) ∈ A}
def shiftedForwardTube (n : ℕ) (η : ℝ) : Set (Fin n → ℂ × ℂ) := shiftedTuples forwardTube n η
noncomputable def tubeMargin {p : ℕ} (v : Fin p → ℂ × ℂ) : ℝ := min 1 (⨅ i, min (lightConePlus (v i)).re (lightConeMinus (v i)).re)
def rightAngleMultiples : Set ℝ := {θ | ∃ k : ℤ, θ = k * (Real.pi / 2)}
def rightAngleZero : rightAngleMultiples := ⟨0, 0, by simp⟩
def embedPlane (y : RealPlane) : ℂ × ℂ := ((y 0 : ℂ), (y 1 : ℂ))
def rotatedUnitVector (θ : rightAngleMultiples) : ℂ × ℂ := complexBoost ((θ : ℝ) : ℂ) (embedPlane RealPlane.unitX)
theorem rotatedUnitVector_eq_cos_sin (θ : rightAngleMultiples) : rotatedUnitVector θ = ((Real.cos θ : ℂ), (Real.sin θ : ℂ)) := by simp [rotatedUnitVector, RotationRules.complexBoost_eq, embedPlane, RealPlane.unitX]
def rotatedDirection (θ : rightAngleMultiples) : RealPlane := !₂[(rotatedUnitVector θ).1.re, (rotatedUnitVector θ).2.re]
theorem rotatedDirection_rightAngleZero : rotatedDirection rightAngleZero = RealPlane.unitX := by
  ext j
  fin_cases j <;>
    simp [rotatedDirection, rotatedUnitVector_eq_cos_sin, rightAngleZero, RealPlane.unitX]
def rotatedForwardTube (θ : rightAngleMultiples) : Set (ℂ × ℂ) := complexBoost ((θ : ℝ) : ℂ) '' forwardTube
def successiveDomain (n : ℕ) : Set (Fin n → ℂ × ℂ) := {z | (∀ hn : 0 < n, z ⟨0, hn⟩ ∈ forwardTube) ∧ ∀ (k : ℕ) (hk : k + 1 < n), z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩ ∈ forwardTube}
def imagBoost (t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ := complexBoost (I * (t : ℂ)) v
def imagBoostTuple {n : ℕ} (t : ℝ) (z : Fin n → ℂ × ℂ) : Fin n → ℂ × ℂ := fun k => imagBoost t (z k)
namespace GramKernelArgs
theorem lightConePlus_imagBoost (s : ℝ) (v : ℂ × ℂ) : lightConePlus (imagBoost s v) = ((Real.exp (-s) : ℝ) : ℂ) * lightConePlus v := by rw [imagBoost, lightConePlus_complexBoost, ← mul_assoc I, Complex.I_mul_I]; push_cast; congr 2; ring
theorem lightConeMinus_imagBoost (s : ℝ) (v : ℂ × ℂ) : lightConeMinus (imagBoost s v) = ((Real.exp s : ℝ) : ℂ) * lightConeMinus v := by rw [imagBoost, lightConeMinus_complexBoost, ← mul_assoc I, Complex.I_mul_I]; push_cast; congr 2; ring
theorem imagBoost_sub (s : ℝ) (p q : ℂ × ℂ) : imagBoost s (p - q) = imagBoost s p - imagBoost s q := (RotationRules.isLinearMap_complexBoost _).map_sub p q
end GramKernelArgs  open GramKernelArgs
theorem imagBoost_mem_forwardTube (t : ℝ) {v : ℂ × ℂ} (hv : v ∈ forwardTube) : imagBoost t v ∈ forwardTube := by refine ⟨by rw [lightConePlus_imagBoost, re_ofReal_mul]; exact mul_pos (Real.exp_pos _) hv.1, ?_⟩; · rw [lightConeMinus_imagBoost, re_ofReal_mul]; exact mul_pos (Real.exp_pos _) hv.2
theorem imagBoostTuple_mem {n : ℕ} (t : ℝ) {z : Fin n → ℂ × ℂ} (hz : z ∈ successiveDomain n) : imagBoostTuple t z ∈ successiveDomain n := ⟨fun hn => imagBoost_mem_forwardTube t (hz.1 hn), fun k hk => by simpa only [imagBoostTuple, imagBoost_sub] using imagBoost_mem_forwardTube t (hz.2 k hk)⟩
