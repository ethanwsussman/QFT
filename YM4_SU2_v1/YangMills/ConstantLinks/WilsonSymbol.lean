import YangMills.ConstantLinks.HermitianPairing
import YangMills.ConstantLinks.TangentLevels

noncomputable section

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli
open Matrix Tower Matrices
open ComplexMatrix2 (pauliFamily matExp)
local notation "M" => ComplexMatrix2
local notation "ι" => Complex.I

/-! Compact rotations in the actual 2 by 2 representation. The ordered
imaginary basis is iσz, iσy, iσx. All four coordinates may be complex. -/
def rep (a b c d : ℂ) : M := !![a+ι*b,c+ι*d; -c+ι*d,a-ι*b]
def C (θ : ℝ) : ℂ := Real.cos θ
def S (θ : ℝ) : ℂ := Real.sin θ
def A (θ : ℝ) := rep (C θ) (S θ) 0 0
def B (φ : ℝ) := rep (C φ) 0 (S φ) 0

theorem rep_mul (a b c d e f g h : ℂ) :
    rep a b c d * rep e f g h = rep (a*e-b*f-c*g-d*h) (b*e+a*f+c*h-d*g) (c*e+a*g+d*f-b*h) (d*e+a*h+b*g-c*f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep,mul_apply,Fin.sum_univ_two] <;> ring_nf
  all_goals rw [Complex.I_sq]; ring

theorem norm_pauliFamily (a : Fin 3) : ‖ComplexMatrix2.pauliFamily a‖ = 1 := by
  refine CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr ?_); rw [Matrix.star_eq_conjTranspose]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ComplexMatrix2.pauliFamily, OneLoop.pauliX, OneLoop.pauliY,
      OneLoop.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem real_pauli_mem (t : ℝ) (j : Fin 3) : (t : ℂ) • pauliFamily j ∈ ComplexMatrix2.hermitianTraceless := by
  rw [Complex.coe_smul]
  exact ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless j)

theorem axis_closed (L k : ℕ) (x : ℝ) (j : Fin 3) :
    Quiet.axis L k x j = C (finestMesh L k * x) • (1:M) + (ι * S (finestMesh L k * x)) • pauliFamily j := by
  let t := finestMesh L k * x
  have hs : Real.sinc |t| = Real.sinc t := by
    rcases abs_choice t with e|e <;> simp only [e,Real.sinc_neg]
  change matExp (ι • ((t:ℂ) • pauliFamily j)) = C t • (1:M) + (ι * S t) • pauliFamily j
  rw [ComplexMatrix2.matExp_I_smul _ (real_pauli_mem t j), norm_smul,norm_pauliFamily,
    mul_one,Complex.norm_real,Real.norm_eq_abs,Real.cos_abs,hs,smul_smul,mul_assoc,
    ← Complex.ofReal_mul,PeriodicLattice.ElementaryStepFacts.sinc_mul_self_eq_sin]
  rfl

theorem axis_A (L k : ℕ) (x : ℝ) : Quiet.axis L k x 2 = A (finestMesh L k * x) := by
  rw [axis_closed,ComplexMatrix2.pauliFamily_apply.2.2]; ext i j
  fin_cases i <;> fin_cases j <;> simp [A,rep]; ring

theorem axis_B (L k : ℕ) (y : ℝ) : Quiet.axis L k y 1 = B (finestMesh L k * y) := by
  rw [axis_closed,ComplexMatrix2.pauliFamily_apply.2.1]; ext i j
  fin_cases i <;> fin_cases j <;> simp [B,rep] <;> ring_nf
  all_goals rw [Complex.I_sq]; ring

theorem C_sq (θ : ℝ) : C θ ^ 2 = 1 - S θ ^ 2 := by unfold C S; exact_mod_cast (Real.cos_sq' θ)
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix HelixRank WilsonJacobi WilsonTrace.Angular
open InfiniteLattice Tower Tower.MassivePropagator Tower.ConstantProbe
open Wilson (left leftInv right rightInv lp lr c d calculatedJet)

/-! The active Wilson block satisfies all fine-symbol conditions for an
admissible choice of mass. No entrywise derivative hypothesis is needed. -/
def compactSymbol (μ : AmbientSpace → ℝ) (q : AmbientSpace) (θ φ : ℝ) : WilsonJacobi.E :=
  stencil ((latticeSymbol q + μ q : ℝ) : ℂ) (left q) (leftInv q) (right q) (rightInv q) (s θ) (r θ) (s φ) (r φ)

theorem sc_identity (θ : ℝ) : (s θ)^2 = r θ - r θ^2 := by
  have h : (Real.sin (2*θ)/2)^2 = (Real.sin θ)^2 - ((Real.sin θ)^2)^2 := by
    rw [Real.sin_two_mul]; linear_combination (Real.sin θ)^2 * Real.sin_sq_add_cos_sq θ
  unfold s r; exact_mod_cast h

theorem harmonicCombination (a : ℂ) (W : WilsonTrace.Jet WilsonJacobi.E) (θ φ : ℝ) :
    combination a (s θ) (r θ) (s φ) (r φ) W = harmonics a W θ φ := by
  simp only [combination, harmonics, line, smul_add,smul_smul,mul_comm (s φ),mul_comm (r φ)]; abel

theorem compact_eq (μ : AmbientSpace → ℝ) (q : AmbientSpace) :
    compactSymbol μ q = harmonics ((latticeSymbol q + μ q : ℝ) : ℂ) (calculatedJet q) := by
  funext θ φ; rw [← harmonicCombination]; apply stencil_eq
  · unfold Wilson.lp Wilson.left Wilson.leftInv; ring
  · unfold Wilson.lr Wilson.right Wilson.rightInv; ring
  · unfold Wilson.left Wilson.leftInv; ring
  · unfold Wilson.right Wilson.rightInv; ring
  · exact sc_identity θ
  · exact sc_identity φ

theorem bulkMass_nonzero {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ)
    (q : AmbientSpace) : ((latticeSymbol q + μ q : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr; rcases hm q with h|⟨h,hl⟩
  · rw [h]; exact (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz).ne'
  · rw [h,add_zero]; exact (hz.trans_le hl).ne'

theorem compact_smooth {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ)
    (h : ℝ) (q : AmbientSpace) : ContDiffAt ℝ 4 (physical h (compactSymbol μ q)) 0 := by
  rw [compact_eq]; exact physical_smooth h (bulkMass_nonzero hz hm q) _

theorem compact_mixed {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ)
    (h : ℝ) (hh : h ≠ 0) (q : AmbientSpace) : mixed (physical h (compactSymbol μ q)) = 8 * Wilson.bulk (μ q) q := by
  rw [compact_eq,physical_mixed h hh,harmonic_mixed (bulkMass_nonzero hz hm q),
    ← Complex.ofReal_inv,← resolvent_eq,Wilson.wilsonJet_value,Complex.ofReal_re]
  ring
end YangMills.Construction.RunningCouplingSlope.Helix

namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli
open Matrix WilsonTrace.Angular Tower Matrices ComplexMatrix2 NormedSpace
open Wilson (tr)
open FlatMode InfiniteLattice Tower.MassivePropagator Tower.ConstantProbe

section
open WilsonJacobi

/-! Identify the rotations and Wilson insertion directly in matrix
coordinates. Columns are multiplied by the matrices of the compact stencil. -/
noncomputable def color (p : Fin 3 → ℂ) := rep 0 (p 0) (p 1) (p 2)
noncomputable def spin (a b c d : ℂ) : WilsonTrace.Color ℂ := !![a,d,-c; -d,a,b; c,-b,a]

theorem spin_pair (a b c d : ℂ) (p q : Fin 3 → ℂ) :
    -halfTrace (color p * color q * rep a b c d) = p ⬝ᵥ (spin a b c d *ᵥ q) := by
  unfold color; rw [rep_mul, rep_mul]
  simp [halfTrace,fullTrace,Matrix.trace_fin_two,rep,spin,mulVec,dotProduct,Fin.sum_univ_three]; ring

theorem sc (θ : ℝ) : s θ = S θ * C θ := by
  unfold s S C; rw [Real.sin_two_mul]
  push_cast; ring

theorem ss (θ : ℝ) : r θ = S θ ^ 2 := by simp [r,S]

theorem rep_identity : rep 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep]

private theorem rep_congr {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    rep a b c d = rep a' b' c' d' := by rw [ha, hb, hc, hd]

theorem rep_mul_conj {a b c d : ℂ} (h : a^2 + b^2 + c^2 + d^2 = 1) : rep a b c d * rep a (-b) (-c) (-d) = 1 := by
  rw [rep_mul,← rep_identity]; apply rep_congr
  · linear_combination h
  all_goals ring

theorem A_mul_conj (θ : ℝ) : A θ * rep (C θ) (-S θ) 0 0 = 1 := by
  simpa only [A,neg_zero] using
    (rep_mul_conj (a:=C θ) (b:=S θ) (c:=0) (d:=0) (by rw [C_sq]; ring))

theorem B_mul_conj (θ : ℝ) : B θ * rep (C θ) 0 (-S θ) 0 = 1 := by
  simpa only [B,neg_zero] using
    (rep_mul_conj (a:=C θ) (b:=0) (c:=S θ) (d:=0) (by rw [C_sq]; ring))

theorem A_inv (θ : ℝ) : (A θ)⁻¹ = rep (C θ) (-S θ) 0 0 := Matrix.inv_eq_right_inv (A_mul_conj θ)

theorem B_inv (θ : ℝ) : (B θ)⁻¹ = rep (C θ) 0 (-S θ) 0 := Matrix.inv_eq_right_inv (B_mul_conj θ)

theorem rotation_A (θ : ℝ) (p : Fin 3 → ℂ) : A θ * color p * (A θ)⁻¹ = color (rx (s θ) (r θ) *ᵥ p) := by
  rw [A_inv,sc,ss]; unfold A color; rw [rep_mul,rep_mul]
  apply rep_congr <;> simp [rx,mulVec,dotProduct,Fin.sum_univ_three] <;> ring_nf
  all_goals rw [C_sq]; ring

theorem rotation_B (φ : ℝ) (p : Fin 3 → ℂ) : B φ * color p * (B φ)⁻¹ = color (ry (s φ) (r φ) *ᵥ p) := by
  rw [B_inv,sc,ss]; unfold B color; rw [rep_mul,rep_mul]
  apply rep_congr <;> simp [ry,mulVec,dotProduct,Fin.sum_univ_three] <;> ring_nf
  all_goals rw [C_sq]; ring

theorem face (θ φ : ℝ) : A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹ = rep (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ) := by
  rw [A_inv,B_inv,sc,sc,ss,ss]; unfold A B; rw [rep_mul,rep_mul,rep_mul]
  apply rep_congr <;> ring_nf
  all_goals simp only [C_sq]; ring

theorem face_spin_matrix (θ φ : ℝ) : spin (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ) =
      (1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,N] <;> ring

theorem face_spin (θ φ : ℝ) (p q : Fin 3 → ℂ) : -halfTrace (color p * color q * (A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹)) =
    p ⬝ᵥ (((1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ)) *ᵥ q) := by
  rw [face,spin_pair,face_spin_matrix]

/-! The adjoint rotation of the plaquette and the two spin identities
used in the four-corner matrix calculation. -/
def adRep (a b c d : ℂ) : WilsonTrace.Color ℂ :=
  !![a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c);
     2*(b*c+a*d),a^2-b^2+c^2-d^2,2*(c*d-a*b);
     2*(b*d-a*c),2*(c*d+a*b),a^2-b^2-c^2+d^2]

theorem adRep_action (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) (p : Fin 3 → ℂ) :
    rep a b c d * color p * (rep a b c d)⁻¹ = color (adRep a b c d *ᵥ p) := by
  rw [Matrix.inv_eq_right_inv (rep_mul_conj h)]; unfold color; rw [rep_mul,rep_mul]
  apply rep_congr <;> simp [adRep,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem spin_adRep (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) : spin a b c d * adRep a b c d = (spin a b c d)ᵀ := by
  suffices spin a b c d * adRep a b c d = (a^2 + b^2 + c^2 + d^2) • (spin a b c d)ᵀ by
    simpa [h] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,adRep,mul_apply,Fin.sum_univ_three] <;> ring

theorem unit_face (θ φ : ℝ) : (1-2*r θ*r φ)^2 + (2*s θ*r φ)^2 + (-2*r θ*s φ)^2 + (2*s θ*s φ)^2 = 1 := by
  simp only [mul_pow,sc_identity]; ring

def F (θ φ : ℝ) := adRep (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ)
def T (θ φ : ℝ) := (1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ)

theorem rotation_face (θ φ : ℝ) (p : Fin 3 → ℂ) :
    let P := A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹
    P * color p * P⁻¹ = color (F θ φ *ᵥ p) := by
  dsimp only
  rw [face]; exact adRep_action _ _ _ _ (unit_face θ φ) p

theorem T_mul_F (θ φ : ℝ) : T θ φ * F θ φ = (T θ φ)ᵀ := by
  rw [T,← face_spin_matrix]; exact spin_adRep _ _ _ _ (unit_face θ φ)

theorem Ft_mul_Tt (θ φ : ℝ) : (F θ φ)ᵀ * (T θ φ)ᵀ = T θ φ := by rw [← transpose_mul, T_mul_F,transpose_transpose]

local notation "R" => WilsonTrace.Color ℂ

/-! The four corners of a left-increment Wilson plaquette. U and V
are the rotations of the two background links with Fourier phases.
The row phases are reversed. The final summand on each block is DD*.
The free mass and the two inactive directions add a scalar shift. -/
def U (u : ℂ) (θ : ℝ) : R := u • rx (s θ) (r θ)
def Ur (ur : ℂ) (θ : ℝ) : R := ur • rx (-s θ) (r θ)
def V (v : ℂ) (φ : ℝ) : R := v • ry (s φ) (r φ)
def Vr (vr : ℂ) (φ : ℝ) : R := vr • ry (-s φ) (r φ)
def alpha (θ φ : ℝ) : R := (1-2*r θ*r φ) • (1:R)

def slot0 (u ur v vr : ℂ) (θ φ : ℝ) :=
  2*alpha θ φ + T θ φ * (-(F θ φ * V v φ)) + (-(Vr vr φ * (F θ φ)ᵀ)) * (T θ φ)ᵀ + (U u θ - 1) * (Ur ur θ - 1)
def slot1 (u ur v vr : ℂ) (θ φ : ℝ) :=
  2*alpha θ φ + Ur ur θ * T θ φ * (-F θ φ) + (-(F θ φ)ᵀ) * (T θ φ)ᵀ * U u θ + (V v φ - 1) * (Vr vr φ - 1)
def slot01 (u vr : ℂ) (θ φ : ℝ) := T θ φ * U u θ + T θ φ * (-F θ φ) + (-(Vr vr φ * (F θ φ)ᵀ)) * (T θ φ)ᵀ * U u θ +
    (-(Vr vr φ * (F θ φ)ᵀ)) * T θ φ * (-F θ φ) + (U u θ - 1) * (Vr vr φ - 1)

def fourCorners (a u ur v vr : ℂ) (θ φ : ℝ) :=
  let m := (a - 4 + u + ur + v + vr) • (1:R)
  fromBlocks (m + slot0 u ur v vr θ φ) (slot01 u vr θ φ) (slot01 ur v θ φ)ᵀ (m + slot1 u ur v vr θ φ)

variable (a u ur v vr : ℂ) (θ φ : ℝ)

theorem rotation_units (hu : u * ur = 1) : U u θ * Ur ur θ = 1 ∧ V u θ * Vr ur θ = 1 := by
  have hr : ur * u = 1 := (mul_comm ur u).trans hu
  constructor <;> simp only [U,Ur,V,Vr,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu,hr,one_smul]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rx,ry,mul_apply,Fin.sum_univ_three] <;> ring_nf
  all_goals rw [sc_identity]; ring

theorem laplace_sum : delta a u ur v vr (s θ) (r θ) (s φ) (r φ) =
      (a - 4 + u + ur + v + vr) • (1:R) + (2-U u θ-Ur ur θ) + (2-V v φ-Vr vr φ) := by
  unfold delta pure0 pure1 U Ur V Vr
  rw [show (2:R) = (2:ℂ) • (1:R) by simp [two_smul,one_add_one_eq_two]]; module

theorem corner_to_stencil (hu : u * ur = 1) (hv : v * vr = 1) :
    fourCorners a u ur v vr θ φ = stencil a u ur v vr (s θ) (r θ) (s φ) (r φ) := by
  have dir (X Y : R) (e : X*Y=1) : (X-1)*(Y-1) = 2-X-Y := by
    rw [sub_mul,mul_sub,e,one_mul,mul_one,← one_add_one_eq_two]; abel
  have al : 2*(alpha θ φ-1) = (-4*r θ*r φ) • (1:R) := by rw [two_mul,alpha]; module
  have o (x y : ℂ) : slot01 x y θ φ = off x y (s θ) (r θ) (s φ) (r φ) := by
    rw [slot01, WilsonTrace.cross01 _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ)]
    unfold off T U Vr; rw [transpose_add,transpose_one,add_sub_cancel_left,add_sub_add_left_eq_sub]
  unfold fourCorners stencil slot0 slot1
  dsimp only
  rw [WilsonTrace.corner0 _ _ _ _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ),
      WilsonTrace.corner1 _ _ _ _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ),
      dir _ _ (rotation_units u ur θ hu).1,dir _ _ (rotation_units v vr φ hv).2,al, o u vr,o ur v,laplace_sum]
  unfold T diag0 diag1 U Ur V Vr; rw [transpose_add,transpose_one,add_sub_cancel_left,add_sub_cancel_left]
  refine congrArg₂ (fun x y : R => fromBlocks x
    (off u vr (s θ) (r θ) (s φ) (r φ)) (off ur v (s θ) (r θ) (s φ) (r φ))ᵀ y) ?_ ?_ <;> abel
end

section
local notation "M" => ComplexMatrix2

/-! Reuse the entrywise second-derivative rule for Jacobi in the
four-insertion plaquette. The order of the six cross terms matters. -/
open WilsonJacobi

noncomputable def increment (X : M) (t : ℝ) := exp (t • X)

theorem increment_two (X : M) : Two (increment X) (fun t => increment X t * X) (X*X) := by
  constructor
  · exact Filter.Eventually.of_forall fun t i j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const X t)
  have h : HasDerivAt (fun t => increment X t * X) (X*X) 0 := by
    simpa using! (hasDerivAt_exp_smul_const X (0:ℝ)).mul_const X
  exact fun i j => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

noncomputable def ordered (X Y Z W : M) := X*X+Y*Y+Z*Z+W*W+2*(X*Y+X*Z+X*W+Y*Z+Y*W+Z*W)

theorem local_second (X Y Z W C : M) :
    deriv (deriv (fun t => 1-tr (increment X t * increment Y t * increment Z t * increment W t * C))) 0 =
      -tr (ordered X Y Z W * C) := by
  have hc : Two (fun _ => C) (fun _ => 0) 0 :=
    ⟨Filter.Eventually.of_forall fun t _ _ => hasDerivAt_const t _,fun _ _ => hasDerivAt_const _ _⟩
  have h := ((((increment_two X).mul (increment_two Y)).mul (increment_two Z)).mul (increment_two W)).mul hc
  have step {f f' : ℝ → M} {V : M} (hf : Two f f' V) : deriv (deriv (fun t => 1-tr (f t))) 0 = -tr V := by
    change deriv (deriv (fun t => 1 - 1/2 * (f t).trace.re)) 0 = -(1/2 * V.trace.re)
    rw [deriv_const_sub',deriv.fun_neg,deriv_const_mul_field',deriv_const_mul_field,hf.trace_deriv]
  rw [step h]; refine congrArg (fun A : M => -tr A) ?_
  simp only [increment,zero_smul,exp_zero,one_mul,mul_one,mul_zero,add_zero,ordered]
  noncomm_ring
end

open WilsonJacobi

section
local notation "M" => ComplexMatrix2
local notation "Vec" => Fin 3 → ℂ

/-! Exact second variation of a plaquette with the two physical links
A, B. The inverse links move their increments to the right with a minus
sign. Conjugation by the corresponding prefix puts all four insertions
before the original face. -/
theorem move (P X : M) (hp : IsUnit P) (t : ℝ) : P * increment X t = increment (P * X * P⁻¹) t * P := by
  rw [increment,increment,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_conj _ _ hp,
    mul_assoc _ P⁻¹ P,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp), mul_one]

theorem change_word (J K X Y Z W : M) (hj : IsUnit J) (hk : IsUnit K) (t : ℝ) :
    let D := J*K*J⁻¹; let G := D*K⁻¹
    increment X t * J * (increment Y t * K) * (increment Z t * J)⁻¹ * (increment W t * K)⁻¹ =
      increment X t * increment (J*Y*J⁻¹) t * increment (D*(-Z)*D⁻¹) t * increment (G*(-W)*G⁻¹) t * G := by
  let D := J*K*J⁻¹; let G := D*K⁻¹
  have hd : IsUnit D := (hj.mul hk).mul (Matrix.isUnit_nonsing_inv_iff.mpr hj)
  have hg : IsUnit G := hd.mul (Matrix.isUnit_nonsing_inv_iff.mpr hk)
  have hi (Z : M) : (increment Z t)⁻¹ = increment (-Z) t := by rw [increment,increment,smul_neg,Matrix.exp_neg]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hi,hi]
  calc
    _ = increment X t * (J * increment Y t) * K * J⁻¹ * increment (-Z) t * K⁻¹ *
          increment (-W) t := by simp only [mul_assoc]
    _ = increment X t * increment (J*Y*J⁻¹) t * (D * increment (-Z) t) * K⁻¹ *
          increment (-W) t := by rw [move J Y hj]; simp only [D,mul_assoc]
    _ = increment X t * increment (J*Y*J⁻¹) t * increment (D*(-Z)*D⁻¹) t *
         (G * increment (-W) t) := by rw [move D _ hd]; simp only [G,mul_assoc]
    _ = _ := by rw [move G _ hg]; simp only [D,G,mul_assoc]

theorem A_unit (θ : ℝ) : IsUnit (A θ) := IsUnit.of_mul_eq_one _ (A_mul_conj θ)

theorem B_unit (φ : ℝ) : IsUnit (B φ) := IsUnit.of_mul_eq_one _ (B_mul_conj φ)

theorem neg_color (p : Vec) : color (-p) = -color p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [color,rep] <;> ring

noncomputable def loop (θ φ : ℝ) := A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹

theorem third_slot (θ φ : ℝ) (p : Vec) :
    let D := A θ * B φ * (A θ)⁻¹
    D * (-color p) * D⁻¹ = color (-(F θ φ * ry (s φ) (r φ)) *ᵥ p) := by
  have h : A θ * B φ * (A θ)⁻¹ = loop θ φ * B φ := by
    rw [loop,mul_assoc _ (B φ)⁻¹ (B φ),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (B_unit φ)),mul_one]
  dsimp only
  rw [h, Matrix.mul_inv_rev,neg_mulVec,neg_color,← mulVec_mulVec,← rotation_face,← rotation_B]
  simp only [loop,mul_neg,neg_mul,mul_assoc]

noncomputable def price (J K : M) (p q u v : Vec) (t : ℝ) := 1 - tr (increment (color p) t *
    J * (increment (color q) t * K) * (increment (color u) t * J)⁻¹ * (increment (color v) t * K)⁻¹)

theorem price_second (θ φ : ℝ) (p q u v : Vec) : deriv (deriv (price (A θ) (B φ) p q u v)) 0 = -tr (ordered (color p)
    (color (rx (s θ) (r θ) *ᵥ q)) (color (-(F θ φ * ry (s φ) (r φ)) *ᵥ u)) (color (-(F θ φ) *ᵥ v)) * loop θ φ) := by
  have e : A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹ * (-color v) * (A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹)⁻¹ =
      color (-(F θ φ) *ᵥ v) := by rw [mul_neg,neg_mul,rotation_face,neg_mulVec,neg_color]
  unfold price
  simp only [change_word (A θ) (B φ) _ _ _ _ (A_unit θ) (B_unit φ),rotation_A,third_slot,e]
  exact local_second _ _ _ _ _
end

open HelixRank

/-! Specialize the four-corner calculation to the physical Fourier
phases. The scalar shift contains only the other two directions and mass. -/
theorem ph_val (x : ℝ) : ph x = (Real.cos x : ℂ) + Complex.I * Real.sin x := by
  rw [ph,mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,mul_comm]

theorem ph_inv (x : ℝ) : (ph x)⁻¹ = (Real.cos x : ℂ) - Complex.I * Real.sin x := by
  rw [show (ph x)⁻¹ = ph (-x) by rw [ph,ph,Complex.ofReal_neg,mul_neg,Complex.exp_neg],
      ph_val,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,sub_eq_add_neg]

noncomputable def spectator (μ : AmbientSpace → ℝ) (q : AmbientSpace) : ℂ :=
  (((2 - 2 * Real.cos (q 2)) + (2 - 2 * Real.cos (q 3)) + μ q : ℝ) : ℂ)

theorem spectator_val (μ : AmbientSpace → ℝ) (q : AmbientSpace) :
    spectator μ q = ((latticeSymbol q + μ q : ℝ) : ℂ) - 4 + ph (q 0) + (ph (q 0))⁻¹ + ph (q 1) + (ph (q 1))⁻¹ := by
  rw [spectator,latticeSymbol,Fin.sum_univ_four,ph_inv,ph_inv,ph_val,ph_val]; push_cast; ring

noncomputable def cornersAt (μ : AmbientSpace → ℝ) (q : AmbientSpace) (θ φ : ℝ) : WilsonJacobi.E :=
  let m := spectator μ q • (1:WilsonTrace.Color ℂ)
  let u := ph (q 0); let v := ph (q 1)
  fromBlocks (m + slot0 u u⁻¹ v v⁻¹ θ φ) (slot01 u v⁻¹ θ φ) (slot01 u⁻¹ v θ φ)ᵀ (m + slot1 u u⁻¹ v v⁻¹ θ φ)

theorem cornersAt_eq (μ : AmbientSpace → ℝ) (q : AmbientSpace) : cornersAt μ q = compactSymbol μ q := by
  funext θ φ; have h (x : ℝ) : ph x * (ph x)⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  rw [cornersAt,spectator_val]; refine (corner_to_stencil _ _ _ _ _ θ φ (h (q 0)) (h (q 1))).trans ?_
  rw [ph_inv,ph_inv,ph_val,ph_val]; rfl
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli
end
