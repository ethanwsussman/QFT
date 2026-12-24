import Mathlib
import YangMills.Gibbs.Cone
import YangMills.Continuum.Spectrum.Coordinates
import YangMills.Foundations.Analysis.ExponentialPowerBounds
noncomputable section
open Set Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal
open Asymptotics
open scoped ComplexConjugate

namespace YangMills.Construction.DirectSpectrum
/-- A nonzero positive semicharacter of the half-line has a single decay rate.
A character annihilating time one annihilates every strictly positive time. -/
theorem heat (a : ℝ≥0 → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) (h₀ : a 0 = 1) (h : ∀ s t, a (s+t) = a s * a t) :
    (a 1 = 0 → ∀ t > 0, a t = 0) ∧ (a 1 ≠ 0 → ∀ t, a t = Real.exp (t * Real.log (a 1))) := by
  have hm : Antitone a := fun {s t} hst => by
    rw [← add_tsub_cancel_of_le hst, h]; exact mul_le_of_le_one_right (ha s).1 (ha _).2
  have hp (n : ℕ) (t : ℝ≥0) : a (n • t) = a t ^ n := by
    induction n with
    | zero => simpa using h₀
    | succ n ih => rw [succ_nsmul, h, ih, pow_succ]
  constructor
  · intro hz t ht; obtain ⟨n,hn⟩ := exists_lt_nsmul ht (1 : ℝ≥0)
    have hz' := (hm hn.le).trans_eq hz
    exact eq_zero_of_pow_eq_zero (show a t ^ n = 0 by rw [← hp]; exact le_antisymm hz' (ha _).1)
  intro hne t; have hp₁ := lt_of_le_of_ne (ha 1).1 hne.symm
  have hp' (x : ℝ≥0) : 0 < a x := by
    obtain ⟨n,hn⟩ := exists_lt_nsmul (one_pos : 0 < (1:ℝ≥0)) x
    exact lt_of_lt_of_le (by rw [hp]; exact pow_pos hp₁ _) (hm hn.le)
  let g : ℝ≥0 → ℝ := fun x => -Real.log (a x)
  have hg : Monotone g := fun x y hxy => neg_le_neg (Real.log_le_log (hp' _) (hm hxy))
  have hgp (n : ℕ) (x : ℝ≥0) : g (n • x) = n * g x := by simp only [g, hp, Real.log_pow, mul_neg]
  have hg₁ : 0 ≤ g 1 := neg_nonneg.mpr (Real.log_nonpos (ha _).1 (ha _).2)
  have eq : g t = (t:ℝ) * g 1 := by
    by_contra hne
    obtain ⟨n,hn⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hne)) (g 1); rw [nsmul_eq_mul] at hn
    let m : ℕ := ⌊n • t⌋₊
    have h₁ : m • (1 : ℝ≥0) ≤ n • t := by simpa [m] using Nat.floor_le (show (0:ℝ≥0) ≤ n • t by positivity)
    have h₂ : n • t < (m+1) • (1 : ℝ≥0) := by simpa [m] using Nat.lt_floor_add_one (n • t)
    have hl := hg h₁
    have hu := hg h₂.le; rw [hgp, hgp] at hl hu; push_cast at hu
    have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h₁) hg₁
    have h₄ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h₂.le) hg₁
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one, mul_one,
      Nat.cast_add, Nat.cast_one] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul] at hn
    exact (not_le.mpr hn) (abs_le.mpr ⟨by linarith, by linarith⟩)
  dsimp [g] at eq; rw [← Real.exp_log (hp' t), show Real.log (a t) = (t:ℝ) * Real.log (a 1) by linarith]

theorem phase (u : ℝ → ℂ) (hu : ∀ t, ‖u t‖ = 1) (h₀ : u 0 = 1) (h : ∀ s t, u (s+t) = u s * u t) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ t > 0, Real.exp (-(t * E)) * ‖u t - 1‖ ^ 2 ≤ (1 - Real.exp (-(t * E))) ^ 2) :
    ∃ p : ℝ, |p| ≤ E ∧ ∀ t, u t = Complex.exp ((t * p : ℝ) * Complex.I) := by
  have hneg (s : ℝ) : ‖u (-s) - 1‖ = ‖u s - 1‖ := by
    rw [← one_mul ‖_‖, ← hu s, ← norm_mul, mul_sub, ← h, add_neg_cancel, h₀, mul_one, norm_sub_rev]
  have hb' (t : ℝ) : Real.exp (-(|t| * E)) * ‖u t - 1‖ ^ 2 ≤ (1 - Real.exp (-(|t| * E))) ^ 2 := by
    rcases lt_trichotomy t 0 with ht|ht|ht
    · simpa only [abs_of_neg ht, hneg] using hb (-t) (neg_pos.mpr ht)
    · simp [ht,h₀]
    · simpa only [abs_of_pos ht] using hb t ht
  have hlim : Tendsto u (𝓝 0) (𝓝 1) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-(|t| * E))) (𝓝 0) (𝓝 1) := by
      simpa using ((continuous_id.abs.mul (continuous_const (y := E))).neg.rexp.tendsto 0)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hupp : Tendsto (fun t : ℝ => Real.sqrt ((1 - Real.exp (-(|t| * E))) ^ 2 /
          Real.exp (-(|t| * E)))) (𝓝 0) (𝓝 0) := by
        simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub he).pow 2).div he one_ne_zero).sqrt
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀' (Real.exp_pos _)).mpr (hb' t))) hupp
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => by
    have hl : Tendsto (fun x => x - t) (𝓝 t) (𝓝 (0:ℝ)) := by simpa using (tendsto_id (x := 𝓝 t)).sub_const t
    change Tendsto u (𝓝 t) (𝓝 (u t)); simpa [Function.comp_def, ← h] using (hlim.comp hl).mul_const (u t)
  let f : C(ℝ, Circle) := ⟨fun t => ⟨u t, mem_sphere_zero_iff_norm.mpr (hu t)⟩, hc.subtype_mk _⟩
  have hf : Circle.exp 0 = f 0 := by rw [Circle.exp_zero]; exact Subtype.ext h₀.symm
  obtain ⟨g, ⟨hg₀,hg⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf
  have hmul (t s : ℝ) : g (t+s) = g t + g s := by
    let k : C(ℝ,ℝ) := ⟨fun x => g (t+x) - g t, by fun_prop⟩
    have hk : k = g := huniq k ⟨by simp [k], funext fun x => by
      change Circle.exp (g (t+x) - g t) = f x
      rw [Circle.exp_sub, show Circle.exp (g (t+x)) = f (t+x) from congrFun hg _,
        show Circle.exp (g t) = f t from congrFun hg _,
        show f (t+x) = f t * f x from Subtype.ext (h t x)]
      simp⟩
    exact sub_eq_iff_eq_add'.mp (show g (t+s) - g t = g s from DFunLike.congr_fun hk s)
  let G : ℝ →+ ℝ := ⟨⟨g, hg₀⟩,hmul⟩
  let p := g 1
  have hp (t : ℝ) : u t = Complex.exp ((t*p : ℝ) * Complex.I) := by
    rw [← show g t = t*p by simpa [G,p] using (map_real_smul G g.continuous t 1), ← Circle.coe_exp]
    exact congrArg Subtype.val (congrFun hg t).symm
  refine ⟨p, ?_, hp⟩
  have hd : HasDerivAt u ((p:ℂ)*Complex.I) 0 := by
    rw [funext hp]
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (p:ℂ)).mul_const Complex.I).cexp
  have hd' : HasDerivAt (fun t : ℝ => Real.exp (-(t*E))) (-E) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const E).neg.exp)
  have h₁ := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  have h₂ := hd'.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  have h₃ := hd'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := le_of_tendsto_of_tendsto (h₃.mul (h₁.norm.pow 2)) (h₂.pow 2) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, h₀, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul,
      zero_mul, neg_zero, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg t⁻¹)])
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    zero_mul, neg_zero, Real.exp_zero, one_mul, neg_sq] at hh
  exact (sq_le_sq₀ (abs_nonneg _) hE).mp hh

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

private lemma exp_remainder (w : ℂ) : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  simpa [Finset.sum_range_succ, sub_sub] using Complex.norm_exp_sub_sum_le_norm_mul_exp w 2

theorem derivative (f : Z → C(X, ℂ)) (z : Z) (c : X → Z) (E : X → ℝ) (d : ℝ) (hd : 0 < d) (hc : ∀ x i, ‖c x i‖ ≤ E x)
    (hf : ∀ x, ‖f z x‖ ≤ Real.exp (-(d * E x))) (hg : ∀ i, Continuous fun x => f z x * c x i)
    (he : ∀ᶠ h : Z in 𝓝 0, ∀ x, f (z+h) x = f z x * Complex.exp (∑ i, h i * c x i)) : DifferentiableAt ℂ f z := by
  let g (i : Fin 4) : C(X, ℂ) := ⟨_,hg i⟩
  let D : Z →L[ℂ] C(X, ℂ) := ∑ i, (ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).smulRight (g i)
  have hD (h : Z) (x : X) : D h x = f z x * (∑ i, h i * c x i) := by
    simp only [D, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  refine ⟨D, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (show 1 < 2 by decide))
  rw [isBigO_iff]; refine ⟨16 * ((2:ℕ).factorial / (d/2)^2), ?_⟩
  filter_upwards [he, (Metric.ball_mem_nhds (0:Z) (show 0 < d/8 by positivity))] with h hh hb
  have hb' : ‖h‖ < d/8 := by simpa using hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  let w := ∑ i, h i * c x i; have hp := (norm_nonneg _).trans (hc x 0)
  have hw : ‖w‖ ≤ 4 * ‖h‖ * E x := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖h‖ * E x) fun i _ => ?_).trans ?_)
    · rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm h i) (hc x i) (norm_nonneg _) (norm_nonneg _)
    · simp [mul_assoc]
  have he' : -(d * E x) + ‖w‖ ≤ -(d/2 * E x) := by nlinarith [mul_le_mul_of_nonneg_right hb'.le hp]
  rw [_root_.sub_apply, _root_.sub_apply, hh, hD]
  rw [show f z x * Complex.exp (∑ i, h i * c x i) - f z x -
      f z x * (∑ i, h i * c x i) = f z x * (Complex.exp w - 1 - w) by unfold w; ring, norm_mul]
  refine (mul_le_mul (hf x) (exp_remainder w) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  calc
    _ ≤ Real.exp (-(d * E x)) * ((4 * ‖h‖ * E x)^2 * Real.exp ‖w‖) := by gcongr
    _ = 16 * (E x ^ 2 * Real.exp (-(d * E x) + ‖w‖)) * ‖h‖ ^ 2 := by rw [Real.exp_add]; ring
    _ ≤ 16 * (E x ^ 2 * Real.exp (-(d/2 * E x))) * ‖h‖ ^ 2 := by gcongr
    _ ≤ _ := by gcongr; exact ExponentialPowerBounds.pow_mul_exp_neg_le 2 (half_pos hd) hp

end YangMills.Construction.DirectSpectrum
end
open Set Filter Topology MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProductSpace NNReal
noncomputable section
namespace YangMills.Construction.DirectSpectrum
open EuclideanFunctionals.SpectralPoint
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- Characters for which the time-one multiplier vanishes are at infinite energy.
Only real translations without damping can see them. -/
structure Data (X : Type) [TopologicalSpace X] where
  a : ℝ≥0 → C(X, ℂ)
  b : W → C(X, ℂ)
  a_nn : ∀ t x, (a t x).re ∈ Icc 0 1
  a_real : ∀ t x, ((a t x).re : ℂ) = a t x
  a_zero : ∀ x, a 0 x = 1
  a_add : ∀ t s x, a (t+s) x = a t x * a s x
  b_norm : ∀ w x, ‖b w x‖ = 1
  b_zero : ∀ x, b 0 x = 1
  b_add : ∀ u v x, b (u+v) x = b u x * b v x
  bound : ∀ t : ℝ≥0, ∀ j : Fin 3, ∀ x, (a t x).re * ‖b ((t:ℝ) • Pi.single j 1) x - 1‖ ^ 2 ≤ (1 - (a t x).re) ^ 2

namespace Data
open scoped Classical
variable (d : Data X)
def live : Set X := {x | (d.a 1 x).re ≠ 0}
def E (x : X) : ℝ := -Real.log (d.a 1 x).re
theorem E_nn (x : X) : 0 ≤ d.E x := neg_nonneg.mpr (Real.log_nonpos (d.a_nn _ _).1 (d.a_nn _ _).2)
theorem a_eq (x : X) (t : ℝ≥0) : (x ∉ d.live → 0 < t → (d.a t x).re = 0) ∧
    (x ∈ d.live → (d.a t x).re = Real.exp (-((t:ℝ) * d.E x))) := by
  obtain ⟨hz,h⟩ := heat (fun s => (d.a s x).re) (fun s => d.a_nn s x)
    (by rw [d.a_zero]; rfl) (fun s r => by
      rw [d.a_add, ← d.a_real s, ← d.a_real r]; simp)
  exact ⟨fun hn => hz (not_not.mp hn) t, fun hp => by simpa [E] using h hp t⟩
theorem live_open : IsOpen d.live := isOpen_ne_fun (Complex.continuous_re.comp (d.a 1).continuous) continuous_const
theorem E_cont {x : X} (hx : x ∈ d.live) : ContinuousAt d.E x :=
  (((Complex.continuous_re.comp (d.a 1).continuous).continuousAt.log hx).neg)
theorem exists_p (x : X) (j : Fin 3) : ∃ p : ℝ, |p| ≤ d.E x ∧ (x ∈ d.live → ∀ t : ℝ, d.b (t • Pi.single j 1) x =
      Complex.exp ((t*p : ℝ) * Complex.I)) := by
  by_cases hx : x ∈ d.live
  · obtain ⟨p,hp,he⟩ := phase (fun t => d.b (t • Pi.single j 1) x)
      (fun _ => d.b_norm _ x) (by rw [zero_smul, d.b_zero]) (fun s t => by rw [add_smul, d.b_add])
      (d.E_nn x) (fun t ht => by
        have h := d.bound ⟨t,ht.le⟩ j x; rw [(d.a_eq x ⟨t,ht.le⟩).2 hx] at h
        exact h)
    exact ⟨p,hp,fun _ => he⟩
  · exact ⟨0,by simpa using d.E_nn x,fun h => False.elim (hx h)⟩
def p (x : X) (j : Fin 3) : ℝ := (d.exists_p x j).choose
theorem p_le (x : X) (j : Fin 3) : |d.p x j| ≤ d.E x := (d.exists_p x j).choose_spec.1
theorem p_cont {x : X} (hx : x ∈ d.live) (j : Fin 3) : ContinuousAt (fun y => d.p y j) x := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ t * d.E x < Real.pi := by
    have h := ((continuous_id.mul (continuous_const (y := d.E x))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    exact ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds (by simpa using Real.pi_pos)))).exists
  let g := d.b (t • Pi.single j 1)
  have harg (y : X) (hy : y ∈ d.live) (h : t * d.E y < Real.pi) : (g y).arg = t * d.p y j := by
    have hp : |t * d.p y j| < Real.pi := by
      rw [abs_mul, abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left (d.p_le y j) ht.le).trans_lt h
    rw [show g y = _ from (d.exists_p y j).choose_spec.2 hy t]
    exact Circle.arg_exp (neg_lt_of_abs_lt hp) (lt_of_abs_lt hp).le
  have hh : g x ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,norm_ne_zero_iff.mp ((d.b_norm _ _).trans_ne one_ne_zero)⟩
    · rw [harg x hx he]
      exact ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (d.p_le x j)) ht.le).trans_lt he).ne
  refine ((Complex.continuousAt_arg hh |>.comp g.continuous.continuousAt).div_const t).congr ?_
  filter_upwards [d.live_open.mem_nhds hx,
    ((d.E_cont hx).const_mul t).eventually (gt_mem_nhds he)] with y hy h
  exact (div_eq_iff ht.ne').mpr ((harg y hy h).trans (mul_comm _ _))

def coeff (x : X) : Z :=
  ![(d.p x 0 : ℂ) * Complex.I, (d.p x 1 : ℂ) * Complex.I, (d.p x 2 : ℂ) * Complex.I, -(d.E x : ℂ)]
theorem coeff_le (x : X) (i : Fin 4) : ‖d.coeff x i‖ ≤ d.E x := by
  fin_cases i <;> simp [coeff, d.p_le, abs_of_nonneg (d.E_nn x)]
theorem coeff_cont {x : X} (hx : x ∈ d.live) (i : Fin 4) : ContinuousAt (fun y => d.coeff y i) x := by
  have hp := d.p_cont hx; have hE := d.E_cont hx
  fin_cases i <;> simp [coeff] <;> fun_prop
def f (z : Z) (x : X) : ℂ :=
  if x ∈ d.live then Complex.exp (∑ i, z i * d.coeff x i) else 0
theorem f_le (z : Z) (x : X) : ‖d.f z x‖ ≤ Real.exp (-(coneMargin z * d.E x)) := by
  by_cases hx : x ∈ d.live
  · have hp (j : Fin 3) : -(z j.castSucc).im * d.p x j ≤ |(z j.castSucc).im| * d.E x :=
      (le_abs_self _).trans (by rw [abs_mul,abs_neg]; gcongr; exact d.p_le x j)
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j; rw [← Finset.sum_mul] at h
    rw [f, ite_eq_left hx, Complex.norm_exp, Real.exp_le_exp]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, coeff, coneMargin, spatialComplex] at h ⊢; linarith
  · rw [f, ite_eq_right hx, norm_zero]; exact (Real.exp_pos _).le
/-- Reserve half the damping for a multiplier of polynomial energy growth. -/
theorem damped_cont {z : Z} (hz : 0 < coneMargin z) (k : ℕ) (m : X → ℂ)
    (hm : ∀ x ∈ d.live, ContinuousAt m x) (hb : ∀ x, ‖m x‖ ≤ d.E x ^ k) : Continuous fun x => d.f z x * m x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_; by_cases hx : x ∈ d.live
  · have hc := d.coeff_cont hx
    have hg : ContinuousAt (fun y => Complex.exp (∑ i, z i * d.coeff y i)) x := by fun_prop
    refine ContinuousAt.mul (hg.congr ?_) (hm x hx)
    filter_upwards [d.live_open.mem_nhds hx] with y hy
    exact (ite_eq_left hy).symm
  · let t : ℝ≥0 := ⟨coneMargin z / 2, (half_pos hz).le⟩; have ht : 0 < (t : ℝ) := half_pos hz
    have h := ((Complex.continuous_re.comp (d.a t).continuous).tendsto x).const_mul ((k.factorial : ℝ) / (t : ℝ) ^ k)
    simp only [Function.comp_apply] at h
    rw [(d.a_eq x t).1 hx ht, mul_zero] at h; unfold ContinuousAt
    dsimp only; rw [show d.f z x = 0 from ite_eq_right hx, zero_mul]
    refine squeeze_zero_norm (fun y => ?_) h; by_cases hy : y ∈ d.live
    · rw [(d.a_eq y t).2 hy, norm_mul]
      refine (mul_le_mul (d.f_le z y) (hb y) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      have e : coneMargin z = (t : ℝ) + t := (add_halves _).symm
      rw [e, add_mul, neg_add, Real.exp_add, mul_right_comm, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (ExponentialPowerBounds.pow_mul_exp_neg_le k ht (d.E_nn y)) (Real.exp_pos _).le
    · rw [show d.f z y = 0 from ite_eq_right hy, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (d.a_nn t y).1
theorem f_cont {z : Z} (hz : 0 < coneMargin z) : Continuous (d.f z) := by
  simpa using d.damped_cont hz 0 (fun _ => 1) (fun _ _ => continuousAt_const) (by simp)

def symbol (z : Z) : C(X, ℂ) :=
  if hz : 0 < coneMargin z then ⟨d.f z, d.f_cont hz⟩
  else d.a (Real.toNNReal (z 3).re) * d.b (fun j => (z j.castSucc).re)
theorem symbol_eq {z : Z} (hz : 0 < coneMargin z) (x : X) : d.symbol z x = d.f z x := by
  rw [symbol,dite_eq_left hz]; rfl
theorem diff {z : Z} (hz : 0 < coneMargin z) : DifferentiableAt ℂ d.symbol z := by
  apply derivative d.symbol z d.coeff d.E _ hz d.coeff_le
  · intro x; rw [d.symbol_eq hz]; exact d.f_le z x
  · intro i; simp_rw [d.symbol_eq hz]
    exact d.damped_cont hz 1 (fun y => d.coeff y i) (fun _ hy => d.coeff_cont hy i)
      (fun y => by simpa using d.coeff_le y i)
  · have h : Continuous fun w => coneMargin (z+w) := by unfold coneMargin spatialComplex; fun_prop
    filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds (by simpa using hz))] with w hw x
    rw [d.symbol_eq hw, d.symbol_eq hz]
    by_cases hx : x ∈ d.live <;> simp [f,hx,add_mul,Finset.sum_add_distrib,Complex.exp_add]
end Data
end YangMills.Construction.DirectSpectrum
end
namespace YangMills.Construction.DirectSpectrum
open EuclideanFunctionals.SpectralPoint
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Data
variable (d : Data X)
theorem b_eq {x : X} (hx : x ∈ d.live) (v : W) : d.b v x =
    Complex.exp (∑ j, ((v j * d.p x j : ℝ) : ℂ) * Complex.I) := by
  have he : v 0 • Pi.single 0 (1:ℝ) + (v 1 • Pi.single 1 (1:ℝ) + v 2 • Pi.single 2 (1:ℝ)) = v := by
    funext i; fin_cases i <;> simp
  have h (j) := (d.exists_p x j).choose_spec.2 hx (v j)
  conv_lhs => rw [← he,d.b_add,d.b_add,h 0,h 1,h 2]
  simp [Fin.sum_univ_three, Complex.exp_add, mul_assoc,p]

theorem real_symbol (v : V) (hv : 0 ≤ v 3) : d.symbol (ofRealPoint v) = d.a (NNReal.mk (v 3) hv) * d.b (spatial v) := by
  by_cases ht : 0 < v 3
  case neg =>
    rw [symbol, dite_eq_right (by simpa [coneMargin, spatialComplex, ofRealPoint] using ht),
      show Real.toNNReal ((ofRealPoint v 3).re) = NNReal.mk (v 3) hv from Real.toNNReal_of_nonneg hv]
    rfl
  ext x
  rw [d.symbol_eq (by simpa [coneMargin, spatialComplex, ofRealPoint] using ht), _root_.mul_apply, ← d.a_real]
  by_cases hx : x ∈ d.live
  · rw [f, ite_eq_left hx, (d.a_eq x _).2 hx, d.b_eq hx, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    simp [Fin.sum_univ_three,Fin.sum_univ_four,coeff,ofRealPoint,spatial]; ring
  · rw [f, ite_eq_right hx, (d.a_eq x _).1 hx ht,Complex.ofReal_zero,zero_mul]

theorem norm_damped (z : Z) (t : ℝ≥0) (hz : t ≤ coneMargin z) (x : X) : ‖d.symbol z x‖ ≤ ‖d.a t x‖ := by
  by_cases hc : 0 < coneMargin z
  case neg =>
    have ht : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (hz.trans (not_lt.mp hc)) t.2)
    rw [symbol, dite_eq_right hc, ht, d.a_zero, norm_one, _root_.mul_apply, norm_mul,
      d.b_norm, mul_one, ← d.a_real, Complex.norm_real, Real.norm_of_nonneg (d.a_nn _ _).1]
    exact (d.a_nn _ _).2
  rw [d.symbol_eq hc]; by_cases hx : x ∈ d.live
  · rw [← d.a_real, Complex.norm_real, Real.norm_of_nonneg (d.a_nn _ _).1, (d.a_eq _ _).2 hx]
    exact (d.f_le _ _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz (d.E_nn x))))
  · rw [f, ite_eq_right hx,norm_zero]; exact norm_nonneg _
end Data

private theorem norm_compare (Φ : C(X, ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (f g : C(X,ℂ))
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) (v : H) : ‖Φ f v‖ ≤ ‖Φ g v‖ := by
  have hfg : star f * f ≤ star g * g := by
    intro x; change conj (f x) * f x ≤ conj (g x) * g x
    rw [Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    exact_mod_cast pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  have hp : 0 ≤ Φ (star g * g - star f * f) := map_nonneg Φ (sub_nonneg.mpr hfg)
  rw [map_sub, sub_nonneg, map_mul, map_mul, map_star, map_star] at hp
  exact (ContinuousLinearMap.norm_map_le_norm_map_iff_le (Φ f) (Φ g)).mpr hp v

noncomputable def spatialBack (x : V) : V := ![-x 0,-x 1,-x 2,x 3]
theorem build (T : ℝ≥0 → H →L[ℂ] H) (U : W → H →L[ℂ] H) (hT₀ : T 0 = 1) (hT : ∀ t s, T t * T s = T (t+s))
    (hsa : ∀ t, IsSelfAdjoint (T t)) (hn : ∀ t, ‖T t‖ ≤ 1) (hU₀ : U 0 = 1) (hU : ∀ u v, U u * U v = U (u+v))
    (hu : ∀ v, U v ∈ unitary (H →L[ℂ] H)) (hcom : ∀ v t, U v * T t = T t * U v) (h5 : ∀ t i, 0 ≤ five T U t i) :
    ∃ C, Cone C ∧ ∀ (v : V) (hv : 0 ≤ v 3), C (ofRealPoint v) = T (NNReal.mk (v 3) hv) * U (spatial v) := by
  let A : ℝ≥0 ⊕ W → H →L[ℂ] H := Sum.elim T U
  obtain ⟨X,τ,κ,hX,Φ,f,hΦ,hi,hs⟩ := calculus A (by
    rintro (i|i)
    · exact (hsa i).isStarNormal
    · exact isStarNormal_of_mem_unitary (hu i)) (by
    rintro (i|i) (j|j)
    · exact (hT i j).trans ((congrArg T (add_comm i j)).trans (hT j i).symm)
    · exact (hcom _ _).symm
    · exact hcom _ _
    · exact (hU i j).trans ((congrArg U (add_comm i j)).trans (hU j i).symm))
  let a (t : ℝ≥0) := f (.inl t)
  let b (v : W) := f (.inr v)
  have ha (t) : Φ (a t) = T t := hΦ _
  have hb (v) : Φ (b v) = U v := hΦ _
  have has (t x) : a t x ∈ spectrum ℂ (T t) := ha t ▸ hs _ x
  have hbs (v x) : b v x ∈ spectrum ℂ (U v) := hb v ▸ hs _ x
  have hbar (t x) : ((a t x).re : ℂ) = a t x := ((hsa t).mem_spectrum_eq_re (has t x)).symm
  have had (t s) : a (t+s) = a t * a s := hi (by rw [ha, map_mul,ha,ha,hT])
  have hbd (v w) : b (v+w) = b v * b w := hi (by rw [hb, map_mul,hb,hb,hU])
  have hba (v) : star (U v) = U (-v) := by
    have hne : U v * U (-v) = 1 := by rw [hU,add_neg_cancel,hU₀]
    exact left_inv_eq_right_inv (hu v).1 hne
  have hbb (v x) : ‖b v x‖ = 1 := mem_sphere_zero_iff_norm.mp (Unitary.spectrum_subset_circle ⟨_,hu v⟩ (hbs v x))
  have ha₀ : a 0 = 1 := hi (by rw [ha,hT₀,map_one])
  have hb₀ : b 0 = 1 := hi (by rw [hb,hU₀,map_one])
  have hbneg (v) : b (-v) = star (b v) := hi (by rw [hb,map_star,hb,hba])
  have hd (t : ℝ≥0) (j : Fin 3) (x : X) :
      (a t x).re * ‖b ((t:ℝ) • Pi.single j 1) x - 1‖ ^ 2 ≤ (1 - (a t x).re) ^ 2 := by
    let v := (t:ℝ) • Pi.single j (1 : ℝ)
    have h := hs (1 - (4:ℂ) • a t + a (2*t) + a t * b v + a t * b (-v)) x
    rw [map_add,map_add,map_add,map_sub,map_smul,map_one,map_mul,map_mul,ha,ha,hb,hb] at h
    have h5' := h5 t j; unfold five at h5'; rw [neg_smul] at h5'
    have hp := (Complex.le_def.mp (spectrum_nonneg_of_nonneg h5' h)).1; rw [two_mul,had,hbneg] at hp
    have him : (a t x).im = 0 := (congrArg Complex.im (hbar t x)).symm
    simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply,
      _root_.one_apply,_root_.mul_apply,ContinuousMap.star_apply,smul_eq_mul] at hp
    norm_num [Complex.mul_re, him] at hp; rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (hbb _ _)]
    unfold v at hp; linarith
  have hnn (t : ℝ≥0) (x : X) : (a t x).re ∈ Icc 0 1 := by
    have hp : 0 ≤ T t := by
      have h := star_mul_self_nonneg (T (t/2)); rwa [(hsa _).star_eq,hT,add_halves] at h
    exact ⟨(Complex.le_def.mp (spectrum_nonneg_of_nonneg hp (has t x))).1,
      (Complex.le_def.mp ((CFC.le_one_iff (R := ℂ) _ (hsa t).isStarNormal).mp
        ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp (hn t)) _ (has t x))).1⟩
  let d : Data X := ⟨a,b,hnn,hbar,fun x => DFunLike.congr_fun ha₀ x, fun t s x => DFunLike.congr_fun
    (had t s) x, hbb, fun x => DFunLike.congr_fun hb₀ x, fun t s x => DFunLike.congr_fun (hbd t s) x,hd⟩
  let C (z : Z) := Φ (d.symbol z)
  have real (v : V) (hv : 0 ≤ v 3) : C (ofRealPoint v) = T (NNReal.mk (v 3) hv) * U (spatial v) := by
    unfold C; rw [d.real_symbol v hv, map_mul]; exact congrArg₂ (· * ·) (ha _) (hb _)
  refine ⟨C,⟨fun z hz => ?_, fun v w hv hw => ?_, fun v hv => ?_, ?_, fun z t ht hz v => ?_, fun z hz => ?_⟩,real⟩
  · refine (NonUnitalStarAlgHom.norm_apply_le Φ _).trans ((ContinuousMap.norm_le _ zero_le_one).mpr ?_)
    exact fun x => by simpa only [d.a_zero, norm_one] using d.norm_damped z 0 hz x
  · have h : ofRealPoint v + ofRealPoint w = ofRealPoint (v+w) := by funext i; simp [ofRealPoint]
    rw [real v hv,real w hw,h,real (v+w) (add_nonneg hv hw),mul_assoc,
      ← mul_assoc (U _),hcom,mul_assoc (T _),hU,← mul_assoc,hT]
    rfl
  · have h : reflectConj (ofRealPoint v) = ofRealPoint (spatialBack v) := by
      funext i; fin_cases i <;> simp [reflectConj,spatialComplex,ofRealPoint,spatialBack,Fin.snoc]
    have e : spatial (spatialBack v) = -spatial v := by funext i; fin_cases i <;> rfl
    rw [real v hv,h,real (spatialBack v) hv,star_mul,(hsa _).star_eq,hba,hcom,e]; rfl
  · rw [show (0:Z) = ofRealPoint 0 by ext; simp [ofRealPoint],real _ le_rfl]
    change T 0 * U 0 = 1; rw [hT₀,hU₀,one_mul]
  · have h : C (axis t) = T (NNReal.mk t ht.le) := by
      rw [axis_eq,real _ ht.le,show spatial ![(0:ℝ),0,0,t] = 0 by funext i; fin_cases i <;> rfl,
        hU₀,mul_one]
      rfl
    rw [h, ← ha]; exact norm_compare Φ _ _ (d.norm_damped z (NNReal.mk t ht.le) hz) v
  · let L : C(X,ℂ) →L[ℂ] H →L[ℂ] H :=
      Φ.toLinearMap.mkContinuous 1 fun g => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le Φ _
    exact L.differentiableAt.comp z (d.diff hz)

end YangMills.Construction.DirectSpectrum
