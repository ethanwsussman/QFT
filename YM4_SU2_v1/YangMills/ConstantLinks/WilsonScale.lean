import YangMills.ConstantLinks.WilsonGrid
import YangMills.ConstantLinks.WilsonJacobi
import YangMills.ConstantLinks.WilsonAngular

noncomputable section

namespace YangMills.Construction.Tower.ConstantProbe.Wilson
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open WilsonTrace MassivePropagator Matrix

/-! Match the mixed trace polynomial of the 6 by 6 block to Wilson.bulk. -/
def lp (q : AmbientSpace) : ℂ := 4 * Complex.I * Real.sin (q 0)
def lr (q : AmbientSpace) : ℂ := 4 * Complex.I * Real.sin (q 1)
def left (q : AmbientSpace) : ℂ := (c q : ℂ) + Complex.I * Real.sin (q 0)
def right (q : AmbientSpace) : ℂ := (d q : ℂ) + Complex.I * Real.sin (q 1)
def leftInv (q : AmbientSpace) : ℂ := (c q : ℂ) - Complex.I * Real.sin (q 0)
def rightInv (q : AmbientSpace) : ℂ := (d q : ℂ) - Complex.I * Real.sin (q 1)

theorem phase_product (q : AmbientSpace) :
    (2*(1+left q)*(1+rightInv q)) * (2*(1+leftInv q)*(1+right q)) = 16*(1 + (c q : ℂ))*(1 + (d q : ℂ)) := by
  have aux (t : ℝ) : (1 + (Real.cos t : ℂ) + Complex.I * Real.sin t) *
        (1 + (Real.cos t : ℂ) - Complex.I * Real.sin t) = 2 * (1 + (Real.cos t : ℂ)) := by
    have e : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]; linear_combination e
  unfold left rightInv leftInv right c d
  calc
    _ = 4 * ((1 + (Real.cos (q 0) : ℂ) + Complex.I * Real.sin (q 0)) *
        (1 + (Real.cos (q 0) : ℂ) - Complex.I * Real.sin (q 0))) *
        ((1 + (Real.cos (q 1) : ℂ) + Complex.I * Real.sin (q 1)) *
        (1 + (Real.cos (q 1) : ℂ) - Complex.I * Real.sin (q 1))) := by ring
    _ = _ := by rw [aux,aux]; ring

def logJet (g : ℂ) (W : Jet (WilsonTrace.Edge ℂ)) : ℂ :=
  (-g)/4 * trace W.xxyy + g^2/8 * word2 W - g^3/12 * word3 W + g^4/16 * word4 W

def calculatedJet (q : AmbientSpace) :=
  Angular.jet (lp q) (lr q) (c q : ℂ) (d q : ℂ) (left q) (leftInv q) (right q) (rightInv q)

/-- In the mixed trace only the diagonal blocks of the quartic term contribute. -/
theorem wilsonJet_value (z : ℝ) (q : AmbientSpace) : logJet (resolvent z q) (calculatedJet q) = (bulk z q : ℂ) := by
  have hj : trace (calculatedJet q).xxyy = -24-4*(c q:ℂ)-4*(d q:ℂ) := by
    simp only [calculatedJet,Angular.jet,block_trace]
    simp [Matrix.trace,Matrix.diag,Angular.fourth0,Angular.fourth1, Fin.sum_univ_three,left,right,leftInv,rightInv]
    ring
  have hh (t : ℝ) : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
  have hs (s : ℝ) : (4 * Complex.I * s)^2 = -16 * (s : ℂ)^2 := by rw [mul_pow,mul_pow,Complex.I_sq]; ring
  obtain ⟨h₂,h₃,h₄⟩ := Angular.trace_words (lp q) (lr q) (c q:ℂ) (d q:ℂ)
    (left q) (leftInv q) (right q) (rightInv q)
  rw [logJet,hj,calculatedJet,h₂,h₃,h₄,phase_product]
  unfold bulk w a3 a4 c d u v lp lr; push_cast
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos]; rw [hs,hs]
  linear_combination -4 * (resolvent z q : ℂ)^2 * hh (q 0)
    -4 * (resolvent z q : ℂ)^2 * hh (q 1)
end YangMills.Construction.Tower.ConstantProbe.Wilson

namespace WilsonJacobi
open Topology

section
open Matrix WilsonTrace Filter YangMills.Construction.Tower.ConstantProbe.Wilson

noncomputable abbrev E := WilsonTrace.Edge ℂ

theorem rot4 (P Q R S : E) : trace (P*Q*R*S) = trace (S*P*Q*R) := by
  rw [trace_mul_comm (P*Q*R) S, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem trace_jacobi (g : ℂ) (W : Jet E) :
    trace (mixedJac (g • 1) W.x W.y ((2:ℂ) • W.xx) ((2:ℂ) • W.yy) W.xy
      ((2:ℂ) • W.xxy) ((2:ℂ) • W.xyy) ((4:ℂ) • W.xxyy)) =
    -16 * logJet g W := by
  unfold logJet mixedJac word2 word3 word4
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,
    trace_add,trace_sub,trace_neg,trace_smul,smul_eq_mul]
  rw [trace_mul_comm W.xxy W.y,trace_mul_cycle W.x W.xy W.y,trace_mul_cycle W.xy W.x W.y,
    trace_mul_cycle W.y W.xy W.x,trace_mul_cycle W.xx W.y W.y, trace_mul_cycle W.y W.xx W.y,← rot4 W.x W.x W.y W.y]
  ring

noncomputable def mixedLog (U : ℝ → ℝ → E) : ℝ :=
  deriv (deriv (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)) 0

end

section
open HelixRank WilsonTrace YangMills.Construction.Tower.ConstantProbe.Wilson

/-! The h⁴ scaling of the physical derivatives cancels the relative site
density h⁻⁴. The edge determinant carries the factor −1/2. -/
theorem scaled_twice (a h : ℝ) (f : ℝ → ℝ) : deriv (deriv (fun x => a * f (h*x))) 0 = (a*h^2) * deriv (deriv f) 0 := by
  have e : deriv (fun x => f (h*x)) = fun x => h * deriv f (h*x) := funext fun x => deriv_comp_mul_left h f x
  rw [deriv_const_mul_field',e,deriv_const_mul_field,deriv_const_mul_field,
    deriv_comp_mul_left h (deriv f),smul_eq_mul,mul_zero]
  ring

noncomputable def physical (h : ℝ) (U : ℝ → ℝ → E) (p : Plane) : ℝ := (-1/(2*h^4)) * Real.log ‖(U (h*p.1) (h*p.2)).det‖

theorem physical_mixed (h : ℝ) (hh : h ≠ 0) (U : ℝ → ℝ → E) : mixed (physical h U) = -(1/2:ℝ) * mixedLog U := by
  let F := fun x y => Real.log ‖(U x y).det‖; let G := fun x => deriv (deriv (F x)) 0
  have e : (fun x => deriv (deriv (fun y => physical h U (x,y))) 0) = fun x => (-1/(2*h^4) * h^2) * G (h*x) := by
    exact funext fun x => scaled_twice _ _ (F (h*x))
  unfold mixed; rw [e, scaled_twice _ h G]
  change _ * mixedLog U = _; field_simp
end

open Filter Matrix HelixRank
open scoped Matrix.Norms.L2Operator
open WilsonTrace (Jet)

/-! Exact bidegree harmonics of the active pair of links. A plaquette
contains two occurrences of each active link, so the angular dependence
in each variable lies in the span of 1, sin(t)cos(t), sin(t)^2. -/
def s (t : ℝ) : ℂ := ((Real.sin (2*t)/2 : ℝ) : ℂ)
def r (t : ℝ) : ℂ := ((Real.sin t ^ 2 : ℝ) : ℂ)
def ds (t : ℝ) : ℂ := Real.cos (2*t)
def dr (t : ℝ) : ℂ := Real.sin (2*t)
theorem s_der (t : ℝ) : HasDerivAt s (ds t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).sin.div_const 2)
  have h' : HasDerivAt (fun x : ℝ => Real.sin (2*x)/2) (Real.cos (2*t)) t := by simpa using! h
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h'
theorem r_der (t : ℝ) : HasDerivAt r (dr t) t := by
  have h : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (Real.sin (2*t)) t := by
    simpa [Real.sin_two_mul, mul_assoc] using! (Real.hasDerivAt_sin t).pow 2
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
theorem ds_der : HasDerivAt ds 0 0 := by
  have h : HasDerivAt (fun x : ℝ => Real.cos (2*x)) 0 0 := by simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul 2).cos
  simpa only [map_zero] using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h
theorem dr_der : HasDerivAt dr 2 0 := by
  have h : HasDerivAt (fun x : ℝ => Real.sin (2*x)) 2 0 := by simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul 2).sin
  simpa [dr] using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h

def line (a p b : E) (t : ℝ) : E := a + s t • p + r t • b
def dline (p b : E) (t : ℝ) : E := ds t • p + dr t • b
theorem line_zero (a p b : E) : line a p b 0 = a := by simp [line,s,r]
theorem dline_zero (p b : E) : dline p b 0 = p := by simp [dline,ds,dr]

theorem line_two (a p b : E) : Two (line a p b) (dline p b) ((2:ℂ) • b) := by
  refine ⟨?_, @fun i j => ?_⟩
  · refine Eventually.of_forall fun t i j => ?_
    simpa [line,dline,smul_eq_mul] using! (((s_der t).mul_const (p i j)).const_add
      (a i j)).add ((r_der t).mul_const (b i j))
  · simpa [dline,smul_eq_mul] using! (ds_der.mul_const (p i j)).add (dr_der.mul_const (b i j))

def harmonics (a : ℂ) (W : Jet E) (x : ℝ) :=
  line (line (a • 1) W.x W.xx x) (line W.y W.xy W.xxy x) (line W.yy W.xyy W.xxyy x)

theorem line_scaled (a p b : E) (x : ℝ) : (2:ℂ) • line a p b x = line ((2:ℂ) • a) ((2:ℂ) • p) ((2:ℂ) • b) x := by
  simp only [line,smul_add]; rw [smul_comm (2:ℂ) (s x), smul_comm (2:ℂ) (r x)]

theorem harmonic_unit {a : ℂ} (ha : a ≠ 0) : IsUnit (a • (1 : E)).det := by
  rw [det_smul,det_one,mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)

/-- Apply Jacobi directly to the three harmonic coefficient lines.
The third one is doubled, since it is the second angular derivative. -/
theorem harmonic_mixed {a : ℂ} (ha : a ≠ 0) (W : Jet E) : mixedLog (harmonics a W) =
      -16 * (YangMills.Construction.Tower.ConstantProbe.Wilson.logJet a⁻¹ W).re := by
  have hu : IsUnit (line (a • 1) W.x W.xx 0).det := by simpa only [line_zero] using! harmonic_unit ha
  have hi : (a • (1 : E))⁻¹ = a⁻¹ • (1 : E) := by
    apply Matrix.inv_eq_right_inv; rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  let V x := dline (line W.y W.xy W.xxy x) (line W.yy W.xyy W.xxyy x); unfold mixedLog
  rw [mixedJac_eq _ _ _ _ _ _ _ _ _ _ V (line_two (a • 1) W.x W.xx)
    (line_two W.y W.xy W.xxy) (line_two ((2:ℂ) • W.yy) ((2:ℂ) • W.xyy) ((2:ℂ) • W.xxyy)) hu]
  · simp only [line_zero,dline_zero,hi]
    rw [show (2:ℂ) • (2:ℂ) • W.xxyy = (4:ℂ) • W.xxyy by rw [smul_smul]; norm_num,
      trace_jacobi]
    simp [Complex.mul_re]
  refine Eventually.of_forall fun x => ⟨?_,line_zero _ _ _,dline_zero _ _⟩
  rw [← line_scaled]; exact line_two _ _ _

theorem smooth_s : ContDiff ℝ 5 s := Complex.ofRealCLM.contDiff.comp (f:=fun t : ℝ => Real.sin (2*t)/2) (by fun_prop)
theorem smooth_r : ContDiff ℝ 5 r := Complex.ofRealCLM.contDiff.comp (f:=fun t : ℝ => Real.sin t ^ 2) (by fun_prop)

theorem physical_smooth (h : ℝ) {a : ℂ} (ha : a ≠ 0) (W : Jet E) : ContDiffAt ℝ 4 (physical h (harmonics a W)) 0 := by
  let U := fun p : Plane => harmonics a W (h*p.1) (h*p.2)
  have hu : ContDiffAt ℝ 4 U 0 := by
    have hs : ContDiff ℝ 4 s := smooth_s.of_le (by norm_num)
    have hr : ContDiff ℝ 4 r := smooth_r.of_le (by norm_num)
    unfold U harmonics line; fun_prop
  have hd : IsUnit (U 0).det := by
    simpa only [U,harmonics,Prod.fst_zero,Prod.snd_zero,mul_zero,line_zero] using harmonic_unit ha
  exact contDiffAt_const.mul ((smooth_logDet hd 4).comp 0 hu)
end WilsonJacobi
end
