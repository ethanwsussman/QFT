import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section

namespace HelixCompression
open Matrix
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
variable (D : Matrix n n ℂ) (U : Matrix n r ℂ) (V : Matrix r n ℂ)

/-! The dimension reduction for one real-momentum fiber. Each factor may
depend on the two background parameters. The ambient index type can grow.
Only r, the index of the top corrections and the lowest mode, must stay fixed. -/
def block := (1 : Matrix r r ℂ) + V * D⁻¹ * U

theorem factor (h : IsUnit D.det) : (D + U * V).det = D.det * (block D U V).det := Matrix.det_add_mul U V h

theorem inverse_formula (h : IsUnit D.det) (hS : IsUnit (D + U * V).det) :
    (block D U V)⁻¹ = 1 - V * (D + U * V)⁻¹ * U := by
  have hD := Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr h)
  simpa only [block, inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.nonsing_inv_nonsing_inv D h] using
    Matrix.add_mul_mul_inv_eq_sub 1 V D⁻¹ U isUnit_one hD
      (by simpa only [inv_one, Matrix.mul_one, Matrix.nonsing_inv_nonsing_inv D h] using
        (Matrix.isUnit_iff_isUnit_det _).mpr hS)

theorem log_factor (h : IsUnit D.det) (hS : IsUnit (D + U * V).det) :
    Real.log ‖(D + U * V).det‖ - Real.log ‖D.det‖ = Real.log ‖(block D U V).det‖ := by
  rw [factor D U V h] at hS ⊢; have hh := (mul_ne_zero_iff.mp hS.ne_zero).2
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h.ne_zero) (norm_ne_zero_iff.mpr hh)]
  exact add_sub_cancel_left _ _
end HelixCompression

namespace HelixRank
open Filter Topology
section
open Set ContinuousLinearMap
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! Dimension-free estimates for the jets of bilinear and inverse operations.
Only values of the derivatives at zero are bounded. The neighborhoods on
which the maps are smooth may be arbitrarily small. -/
structure Jet (f : E → F) (n : ℕ) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ n f 0
  bound : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i f 0‖ ≤ C
variable {n : ℕ} {C D : ℝ} {f : E → F}
section
variable {g : E → G}

theorem Jet.base (hf : Jet f n C) : ‖f 0‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using hf.bound 0 (Nat.zero_le _)

theorem Jet.nonneg (hf : Jet f n C) : 0 ≤ C := (norm_nonneg _).trans hf.base

theorem Jet.restrict (hf : Jet f n C) {k : ℕ} (h : k ≤ n) : Jet f k C :=
  ⟨hf.smooth.of_le (by exact_mod_cast h),fun i hi => hf.bound i (hi.trans h)⟩

theorem Jet.der (hf : Jet f (n+1) C) : Jet (fderiv ℝ f) n C := by
  refine ⟨hf.smooth.fderiv_right (by simp), fun i hi => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]; exact hf.bound _ (by omega)

theorem Jet.neg (hf : Jet f n C) : Jet (-f) n C := by
  refine ⟨hf.smooth.neg, fun i hi => ?_⟩; simpa only [iteratedFDeriv_neg_apply, norm_neg] using hf.bound i hi

theorem Jet.add {g : E → F} (hf : Jet f n C) (hg : Jet g n D) : Jet (f+g) n (C+D) := by
  refine ⟨hf.smooth.add hg.smooth, fun i hi => ?_⟩
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (by exact_mod_cast hi)) (hg.smooth.of_le (by exact_mod_cast hi))]
  exact (norm_add_le ..).trans (add_le_add (hf.bound i hi) (hg.bound i hi))

theorem constant (x : F) : Jet (fun _ : E => x) n ‖x‖ := by
  refine ⟨contDiffAt_const, fun i hi => ?_⟩
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ i => simp [iteratedFDeriv_succ_const]

theorem open_germ {x : E} (hf : ContDiffAt ℝ n f x) : ∃ s : Set E, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  obtain ⟨u, hu, hf⟩ := hf.contDiffOn le_rfl (by simp)
  exact ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, hf.mono interior_subset⟩

theorem Jet.apply₂ (B : F →L[ℝ] G →L[ℝ] H) (hb : ‖B‖ ≤ 1)
    (hf : Jet f n C) (hg : Jet g n D) : Jet (fun x => B (f x) (g x)) n (2^n * C * D) := by
  refine ⟨(hf.smooth.continuousLinearMap_comp B).clm_apply hg.smooth, fun i hi => ?_⟩
  obtain ⟨s, op, hm, hfg⟩ := open_germ (hf.smooth.prodMk hg.smooth)
  have he := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (f := f) (g := g)
    hfg.fst hfg.snd op.uniqueDiffOn hm (n := i) (by exact_mod_cast hi) hb
  simp only [iteratedFDerivWithin_of_isOpen _ op hm] at he; refine he.trans ?_
  have hc := hf.nonneg; have hd := hg.nonneg
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * C * D := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj); gcongr
      · exact hf.bound _ (by omega)
      · exact hg.bound _ (by omega)
    _ = 2^i * C * D := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp
    _ ≤ _ := by gcongr; norm_num

noncomputable def invPrice (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => max C (2^n * (2^n * invPrice C n * invPrice C n) * C)
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R] {u : E → R}

theorem smooth_inv {x : R} (hx : IsUnit x) : ContDiffAt ℝ n Ring.inverse x := contDiffAt_ringInverse ℝ hx.unit

theorem Jet.invert (hu : Jet u n C) (hx : IsUnit (u 0)) (hi : ‖Ring.inverse (u 0)‖ ≤ C) :
    Jet (fun x => Ring.inverse (u x)) n (invPrice C n) := by
  induction n with
  | zero =>
    refine ⟨(smooth_inv hx).comp 0 hu.smooth, fun i h => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simpa only [norm_iteratedFDeriv_zero, invPrice] using hi
  | succ n ih =>
    have hj := ih (hu.restrict (Nat.le_succ n))
    have hj₂ := Jet.apply₂ (mulLeftRight ℝ R) (opNorm_mulLeftRight_le _ _) hj hj
    have hj₃ := Jet.apply₂ (compL ℝ E R R) (norm_compL_le ..) hj₂.neg hu.der
    refine ⟨(smooth_inv hx).comp 0 hu.smooth, fun i h => ?_⟩; rw [invPrice]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hi.trans (le_max_left ..)
    | succ i =>
      have he : fderiv ℝ (fun x => Ring.inverse (u x)) =ᶠ[𝓝 0]
          fun x => (-(mulLeftRight ℝ R (Ring.inverse (u x)) (Ring.inverse (u x)))).comp (fderiv ℝ u x) := by
        have hev : ∀ᶠ x in 𝓝 (0:E), IsUnit (u x) := hu.smooth.continuousAt.eventually (Units.isOpen.mem_nhds hx)
        filter_upwards [hev, hu.smooth.eventually (by simp)] with x hunit hu'
        have hdiff : DifferentiableAt ℝ Ring.inverse (u x) := (smooth_inv (n := 1) hunit).differentiableAt (by simp)
        rw [show (fun y => Ring.inverse (u y)) = Ring.inverse ∘ u from rfl,
          fderiv_comp x hdiff (hu'.differentiableAt (by simp))]
        rw [← hunit.unit_spec, fderiv_inverse, Ring.inverse_unit]
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (hj₃.bound i (by omega)).trans (le_max_right ..)
end

variable {g : F → G}
/-! A bound at the point of composition suffices for the outer function. -/
theorem Jet.comp_bound (hf : Jet f n C) (hg : ContDiffAt ℝ n g (f 0)) (hb : ∀ i : ℕ,
    i ≤ n → ‖iteratedFDeriv ℝ i g (f 0)‖ ≤ D) : ‖iteratedFDeriv ℝ n (g ∘ f) 0‖ ≤ n.factorial * D * (max 1 C)^n := by
  obtain ⟨s, hs, h₀, hfs⟩ := open_germ hf.smooth
  obtain ⟨t, ht, h₁, hgt⟩ := open_germ hg
  obtain ⟨u, hu, huop, h₂⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds h₀) (hf.smooth.continuousAt (ht.mem_nhds h₁)))
  rw [← iteratedFDerivWithin_of_isOpen n huop h₂]
  apply norm_iteratedFDerivWithin_comp_le hgt (hfs.mono (hu.trans inter_subset_left))
    le_rfl ht.uniqueDiffOn huop.uniqueDiffOn (fun x hx => (hu hx).2) h₂
  · intro i hi; rw [iteratedFDerivWithin_of_isOpen _ ht h₁]; exact hb i hi
  · intro i h1 hi; rw [iteratedFDerivWithin_of_isOpen _ huop h₂]
    refine (hf.bound i hi).trans ((le_max_right 1 C).trans ?_)
    simpa using pow_le_pow_right₀ (le_max_left 1 C) h1

theorem derivatives_at (g : F → G) (a : F) (n : ℕ) : ∃ D : ℝ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i g a‖ ≤ D := by
  obtain ⟨D, hD⟩ := ((Set.finite_Iic n).image (fun i => ‖iteratedFDeriv ℝ i g a‖)).bddAbove
  exact ⟨D, fun i hi => hD (mem_image_of_mem _ hi)⟩
end

section
open Set Matrix
open scoped Matrix.Norms.L2Operator
section
variable {r : Type} [Fintype r] [DecidableEq r]

/-- Smoothness of real and complex determinants from their coefficients. -/
theorem jet_det {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike K] {n : ℕ} {M : E → Matrix r r K}
    {a : E} (h : ∀ i j, ContDiffAt ℝ n (fun x => M x i j) a) : ContDiffAt ℝ n (fun x => (M x).det) a := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

noncomputable def logDet (M : Matrix r r ℂ) := Real.log ‖M.det‖

theorem smooth_logDet {M : Matrix r r ℂ} (hu : IsUnit M.det) (n : ℕ) : ContDiffAt ℝ n logDet M := by
  have hdet : ContDiffAt ℝ n (fun A : Matrix r r ℂ => A.det) M := jet_det (M := fun A : Matrix r r ℂ => A)
    (a := M) fun i j => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
  exact (hdet.norm ℝ hu.ne_zero).log (norm_ne_zero_iff.mpr hu.ne_zero)
end

open HelixCompression
variable {E r m l p : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype r] [Fintype m] [Fintype l] [Fintype p] {C D : ℝ} {n : ℕ}

private abbrev BilinearContraction (V W U : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] := {B : V →L[ℝ] W →L[ℝ] U // ‖B‖ ≤ 1}

/-! The correction produced by a rank-r update has bounded derivatives at zero.
The bound depends on the rank type, derivative order and input bounds, never
on the ambient dimension or a common radius of regularity. -/
noncomputable def matrixProduct (l m p : Type) [Fintype l] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] : BilinearContraction (Matrix l m ℂ) (Matrix m p ℂ) (Matrix l p ℂ) := by
  let B : Matrix l m ℂ →ₗ[ℝ] Matrix m p ℂ →ₗ[ℝ] Matrix l p ℂ := LinearMap.mk₂ ℝ
    (fun x y => x*y) Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun c x y => Matrix.mul_smul x c y)
  have h (x : Matrix l m ℂ) (y : Matrix m p ℂ) : ‖B x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    simpa only [one_mul] using! Matrix.l2_opNorm_mul x y
  exact ⟨B.mkContinuous₂ 1 h, B.mkContinuous₂_norm_le zero_le_one h⟩

theorem Jet.matMul [DecidableEq m] [DecidableEq p] {f : E → Matrix l m ℂ} {g : E → Matrix m p ℂ}
    (hf : Jet f n C) (hg : Jet g n D) : Jet (fun x => f x * g x) n (2^n*C*D) := by
  let B := matrixProduct l m p; exact Jet.apply₂ B.1 B.2 hf hg
variable [DecidableEq r] [DecidableEq m]

theorem Jet.matInv {f : E → Matrix m m ℂ} (hf : Jet f n C) (h : IsUnit (f 0).det) (hi : ‖(f 0)⁻¹‖ ≤ C) :
    Jet (fun x => (f x)⁻¹) n (invPrice C n) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse] at hi ⊢
  exact hf.invert ((Matrix.isUnit_iff_isUnit_det _).mpr h) hi

noncomputable def price (C : ℝ) (n : ℕ) := 2^n * (2^n*C*invPrice C n) * C

theorem Jet.blockJet {F : E → Matrix m m ℂ} {U : E → Matrix m r ℂ} {V : E → Matrix r m ℂ}
    (hf : Jet F n C) (hu : Jet U n C) (hv : Jet V n C) (h : IsUnit (F 0).det) (hi : ‖(F 0)⁻¹‖ ≤ C) :
    Jet (fun x => block (F x) (U x) (V x)) n (‖(1 : Matrix r r ℂ)‖ + price C n) :=
  (constant (1 : Matrix r r ℂ)).add ((hv.matMul (hf.matInv h hi)).matMul hu)

theorem small_inv {F : Matrix m m ℂ} {U : Matrix m r ℂ} {V : Matrix r m ℂ}
    (h : IsUnit F.det) (hS : IsUnit (F + U*V).det) (hu : ‖U‖ ≤ C) (hv : ‖V‖ ≤ C) (hi : ‖(F+U*V)⁻¹‖ ≤ C) :
    ‖(block F U V)⁻¹‖ ≤ ‖(1 : Matrix r r ℂ)‖ + C*C*C := by
  rw [inverse_formula _ _ _ h hS]; refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
  have hc := (norm_nonneg _).trans hv
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hv hi (norm_nonneg _) hc)) hu (norm_nonneg _) (mul_nonneg hc hc))
end

/-! Convert bounds on the full fourth derivative to v186's nested univariate
derivative convention. -/
abbrev Plane := ℝ × ℝ
def ds : Plane := (1,0)
def dt : Plane := (0,1)

def dir (v : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x v

def mixed (f : Plane → ℝ) : ℝ := deriv (deriv (fun s => deriv (deriv (fun t => f (s,t))) 0)) 0
variable {f g : Plane → ℝ} {n : ℕ} {x : Plane}

theorem smooth_dir (v : Plane) (hf : ContDiffAt ℝ (↑(n + 1 : ℕ)) f x) : ContDiffAt ℝ n (dir v f) x :=
  (hf.fderiv_right (by simp : ↑n + 1 ≤ (↑(n + 1 : ℕ) : WithTop ℕ∞))).clm_apply contDiffAt_const

private theorem iterated_dir (hf : ContDiffAt ℝ (↑(n + 1 : ℕ)) f x) (m : Fin (n+1) → Plane) :
    iteratedFDeriv ℝ (n+1) f x m = iteratedFDeriv ℝ n (dir (m (Fin.last n)) f) x (Fin.init m) := by
  let A := ContinuousLinearMap.apply ℝ ℝ (m (Fin.last n))
  change _ = iteratedFDeriv ℝ n (A ∘ fderiv ℝ f) x (Fin.init m)
  rw [iteratedFDeriv_succ_apply_right, A.iteratedFDeriv_comp_left
    (hf.fderiv_right (by simp : ↑n + 1 ≤ (↑(n + 1 : ℕ) : WithTop ℕ∞))) le_rfl] <;> rfl

theorem dir_twice (v : Plane) {γ : ℝ → Plane} (hγ : ∀ t, HasDerivAt γ v t)
    (hf : ContDiffAt ℝ 2 f (γ 0)) : deriv (deriv (f ∘ γ)) 0 = dir v (dir v f) (γ 0) := by
  have he : deriv (f ∘ γ) =ᶠ[𝓝 0] (dir v f ∘ γ) := by
    filter_upwards [(hγ 0).continuousAt.eventually (hf.eventually (by norm_num))] with t ht
    exact (((ht.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [he.deriv_eq]
  exact (((smooth_dir (n := 1) v hf).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).deriv

def mixedAxes (i : Fin 4) : Plane := if i.val < 2 then ds else dt

theorem mixed_eq (hf : ContDiffAt ℝ 4 f 0) : mixed f = iteratedFDeriv ℝ 4 f 0 mixedAxes := by
  let γ : ℝ → Plane := fun s => (s,0)
  have hγ : ∀ s, HasDerivAt γ ds s := fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℝ))
  have he : (fun s => deriv (deriv (fun t => f (s,t))) 0) =ᶠ[𝓝 0] (dir dt (dir dt f) ∘ γ) := by
    have hf' : ContDiffAt ℝ 4 f (γ 0) := hf
    filter_upwards [(hγ 0).continuousAt.eventually (hf'.eventually (by norm_num))] with s hs
    exact dir_twice dt (γ := fun t => (s,t))
      (fun t => (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) (hs.of_le (by norm_num))
  unfold mixed; rw [he.deriv.deriv_eq]
  have h₁ := smooth_dir (n := 3) dt hf; have h₂ := smooth_dir (n := 2) dt h₁
  rw [dir_twice ds hγ h₂]; symm
  refine (iterated_dir (n := 3) hf mixedAxes).trans ?_
  refine (iterated_dir (n := 2) h₁ (Fin.init mixedAxes)).trans ?_
  refine (iterated_dir (n := 1) h₂ (Fin.init (Fin.init mixedAxes))).trans ?_
  exact iterated_dir (n := 0) (smooth_dir (n := 1) ds h₂) (Fin.init (Fin.init (Fin.init mixedAxes)))

theorem mixed_bound (hf : ContDiffAt ℝ 4 f 0) : |mixed f| ≤ ‖iteratedFDeriv ℝ 4 f 0‖ := by
  rw [mixed_eq hf, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm ..).trans (mul_le_of_le_one_right
    (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_))
  intro i _; unfold mixedAxes
  split <;> simp [ds,dt,Prod.norm_def]

theorem mixed_sub (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0) : mixed (f-g) = mixed f - mixed g := by
  rw [mixed_eq (f := f-g) (hf.sub hg), mixed_eq hf, mixed_eq hg,
    iteratedFDeriv_sub_apply hf hg] <;> rfl
end HelixRank

open scoped Matrix.Norms.L2Operator
namespace HelixRank
open Matrix
section
variable {n b r : Type} [Fintype b] [DecidableEq b] [Fintype r]
  (K : Matrix n n ℂ) (L : Matrix n b ℂ) (J : Matrix b n ℂ) (A : Matrix n b ℂ) (B : Matrix b n ℂ)
  (X : Matrix n r ℂ) (Y : Matrix r n ℂ) (C : Matrix b b ℂ)

/-! Explicit low-alias and border corrections. Every input is already
expressed in weighted orthonormal coordinates. The two border maps may
differ, as happens in the ghost saddle. -/
/-- The bulk, with a mass only on the low alias and a top identity. -/
def bulkBlock : Matrix (n ⊕ b) (n ⊕ b) ℂ := fromBlocks (K+L*J) 0 0 1

def borderLeft : Matrix (n ⊕ b) (b ⊕ r ⊕ b ⊕ b) ℂ := fromCols (fromRows (-L) 0)
    (fromCols (fromRows (-X) 0) (fromCols (fromRows A (-C - 1)) (fromRows 0 1)))

def borderRight : Matrix (b ⊕ r ⊕ b ⊕ b) (n ⊕ b) ℂ := fromRows (fromCols J 0)
    (fromRows (fromCols Y 0) (fromRows (fromCols 0 1) (fromCols B 0)))

/-- L J is the low-alias projection and X Y is the divergence correction.
For the ghost saddle the latter factors through the empty index type
and the lower right block vanishes. -/
theorem saddle_split : fromBlocks (K-X*Y) A B (-C) = bulkBlock K L J + borderLeft L A X C * borderRight J B Y := by
  simp only [bulkBlock,borderLeft,borderRight,fromCols_mul_fromRows,fromRows_mul_fromCols, fromBlocks_add,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  congr 1 <;> abel
end

section
variable {E F m n p : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C D : ℝ} {k : ℕ}

/-! Assemble rectangular matrix jets with no factor from the fine dimension.
Coordinate inclusions have operator norm at most one. -/
theorem Jet.mono {f : E → F} (hf : Jet f k C) (h : C ≤ D) : Jet f k D :=
  ⟨hf.smooth, fun i hi => (hf.bound i hi).trans h⟩
variable [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]

theorem one_le_one (m : Type) [Fintype m] [DecidableEq m] : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp)

omit [DecidableEq m] in
theorem iso_bound {A : Matrix m n ℂ} (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, h]; exact one_le_one n

theorem inclusion_bounds (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ‖fromRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ)‖ ≤ 1 ∧ ‖fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ)‖ ≤ 1 := by
  constructor <;> apply iso_bound <;>
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

section
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ} {g : E → G}

theorem Jet.post (A : G →L[ℝ] H) (hA : ‖A‖ ≤ C) (hg : Jet g r D) : Jet (fun x => A (g x)) r (C*D) := by
  refine ⟨hg.smooth.continuousLinearMap_comp A,fun i hi => ?_⟩
  exact (A.norm_iteratedFDeriv_comp_left (n := i) hg.smooth (by exact_mod_cast hi)).trans
    (mul_le_mul hA (hg.bound i hi) (norm_nonneg _) ((norm_nonneg _).trans hA))

theorem Jet.contract (hg : Jet g r D) (T : G →ₗ[ℝ] H) (ht : ∀ z, ‖T z‖ ≤ ‖z‖) : Jet (fun x => T (g x)) r D := by
  have h : ∀ z, ‖T z‖ ≤ 1 * ‖z‖ := by simpa only [one_mul] using ht
  exact (hg.post (T.mkContinuous 1 h) (T.mkContinuous_norm_le zero_le_one h)).mono (one_mul _).le

theorem Jet.adjoint {R : E → Matrix m n ℂ} (h : Jet R r C) : Jet (fun x => (R x)ᴴ) r C :=
  h.contract (conjTransposeLinearEquiv m n ℝ ℂ).toLinearMap (fun M => (Matrix.l2_opNorm_conjTranspose M).le)
end

noncomputable def joinPrice (k : ℕ) (C D : ℝ) := 2^k * C + 2^k * D

theorem Jet.rows {f : E → Matrix m p ℂ} {g : E → Matrix n p ℂ} (hf : Jet f k C) (hg : Jet g k D) :
    Jet (fun x => fromRows (f x) (g x)) k (joinPrice k C D) := by
  obtain ⟨hu,hl⟩ := inclusion_bounds m n
  have a := ((constant _).mono hu).matMul hf
  have b := ((constant _).mono hl).matMul hg
  have join (M : Matrix m p ℂ) (N : Matrix n p ℂ) :
      fromRows M (0 : Matrix n p ℂ) + fromRows (0 : Matrix m p ℂ) N = fromRows M N := by
    ext i j
    cases i <;> simp
  simpa only [Pi.add_def,fromRows_mul,Matrix.one_mul,Matrix.zero_mul,join,mul_one,joinPrice] using a.add b

omit [DecidableEq p] in
theorem Jet.cols {f : E → Matrix p m ℂ} {g : E → Matrix p n ℂ} (hf : Jet f k C) (hg : Jet g k D) :
    Jet (fun x => fromCols (f x) (g x)) k (joinPrice k C D) := by
  classical
  simpa only [conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.conjTranspose_conjTranspose]
    using (hf.adjoint.rows hg.adjoint).adjoint

noncomputable def bulkPrice (k : ℕ) (C : ℝ) := joinPrice k (joinPrice k (C+2^k*C*C) 1) (joinPrice k 1 1)

omit [DecidableEq m] in
theorem zeroJet (E m n : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [DecidableEq n] (k : ℕ) :
    Jet (fun _ : E => (0 : Matrix m n ℂ)) k 1 := (constant _).mono (by simp)

theorem oneJet (E m : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [DecidableEq m] (k : ℕ) :
    Jet (fun _ : E => (1 : Matrix m m ℂ)) k 1 := (constant _).mono (one_le_one _)

theorem Jet.bulk {K : E → Matrix m m ℂ} {L : E → Matrix m n ℂ} {J : E → Matrix n m ℂ} (hK : Jet K k C)
    (hL : Jet L k C) (hJ : Jet J k C) : Jet (fun x => bulkBlock (K x) (L x) (J x)) k (bulkPrice k C) := by
  have h := ((hK.add (hL.matMul hJ)).cols (zeroJet E m n k)).rows ((zeroJet E n m k).cols (oneJet E n k))
  simpa only [bulkBlock,bulkPrice,fromRows_fromCols_eq_fromBlocks,Pi.add_apply] using h
end

section
open Filter Topology
open scoped Classical
variable {f g : Plane → ℝ} {n : ℕ}

/-! Passing through finite sums at the germ level. No common radius across
depths or volumes is involved. -/
theorem mixed_congr (he : f =ᶠ[𝓝 0] g) (hg : ContDiffAt ℝ 4 g 0) : mixed f = mixed g := by
  rw [mixed_eq (hg.congr_of_eventuallyEq he),mixed_eq hg, (he.iteratedFDeriv ℝ 4).eq_of_nhds]

theorem mixed_const (c : ℝ) : mixed (fun _ => c) = 0 := by simp [mixed]

theorem mixed_add (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0) :
    mixed (fun x => f x + g x) = mixed f + mixed g := by
  change mixed (f + g) = _
  rw [mixed_eq (f := f + g) (hf.add hg), mixed_eq hf, mixed_eq hg,
    iteratedFDeriv_add_apply hf hg] <;> rfl

theorem mixed_mul (c : ℝ) (hf : ContDiffAt ℝ 4 f 0) : mixed (fun x => c * f x) = c * mixed f := by
  change mixed (c • f) = _
  rw [mixed_eq (f := c • f) (hf.const_smul c), mixed_eq hf,
    iteratedFDeriv_const_smul_apply hf] <;> rfl

theorem mixed_sum {ι : Type} {F : ι → Plane → ℝ} (s : Finset ι) (h : ∀ i, ContDiffAt ℝ 4 (F i) 0) :
    mixed (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mixed (F i) := by
  have hs := fun i (_ : i ∈ s) => h i
  rw [mixed_eq (ContDiffAt.sum (f := F) hs), iteratedFDeriv_fun_sum_apply (n := 4) hs,
    ContinuousMultilinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (mixed_eq (h i)).symm
end


/-! The full correction estimate from individual weighted blocks. The input
bounds apply to separate operators, before concatenating or inverting anything.
Only the two nonsingularity tests and inverse estimates at the origin remain. -/
structure Fine (b : Type) [Fintype b] [DecidableEq b] (C : ℝ) where
  m : Type
  [fin : Fintype m] [dec : DecidableEq m]
  K : Plane → Matrix m m ℂ
  U : Matrix m b ℂ
  A : Plane → Matrix m b ℂ
  B : Plane → Matrix b m ℂ
  hK : Jet K 4 C
  hU : ‖U‖ ≤ C
  hA : Jet A 4 C
  hB : Jet B 4 C
  hF : IsUnit (bulkBlock (K 0) U Uᴴ).det
  hiF : ‖(bulkBlock (K 0) U Uᴴ)⁻¹‖ ≤ C

attribute [instance] Fine.fin Fine.dec

/-- Both determinant corrections have the same form. Only the sizes of
the border and of the divergence correction differ. -/
structure Correction (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (C : ℝ) where
  d : Fine ι C
  X : Plane → Matrix d.m κ ℂ
  Y : Plane → Matrix κ d.m ℂ
  N : Plane → Matrix ι ι ℂ
  hX : Jet X 4 C
  hY : Jet Y 4 C
  hN : Jet N 4 C
  hS : IsUnit (fromBlocks (d.K 0 - X 0 * Y 0) (d.A 0) (d.B 0) (-N 0)).det
  hiS : ‖(fromBlocks (d.K 0 - X 0 * Y 0) (d.A 0) (d.B 0) (-N 0))⁻¹‖ ≤ C

abbrev Ghost := Correction (Fin 3) Empty
abbrev Edge := Correction (Fin 3 × Fin 4) (Fin 3)
variable {C : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! Operator inversion on a common ball, with radius and inverse bound
independent of the matrix size. -/
theorem inverse_stable {X Y : Matrix ι ι ℂ} (hx : IsUnit X) (hi : ‖X⁻¹‖ ≤ C)
    (hd : C * ‖X - Y‖ ≤ 1/2) : IsUnit Y ∧ ‖Y⁻¹‖ ≤ 2*C := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hx
  have he : ‖X⁻¹ * (X - Y)‖ ≤ 1/2 := (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans hd)
  have hy : IsUnit Y := by
    have h := hx.mul (Units.oneSub _ (he.trans_lt (by norm_num : (1:ℝ)/2 < 1))).isUnit
    change IsUnit (X * (1 - X⁻¹ * (X - Y))) at h
    rwa [mul_sub,mul_one,← mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul,sub_sub_cancel] at h
  have heq : Y⁻¹ = X⁻¹ * (X - Y) * Y⁻¹ + X⁻¹ := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ hu,sub_mul,one_mul,mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hy),mul_one,sub_add_cancel]
  have hb := (norm_add_le (X⁻¹ * (X - Y) * Y⁻¹) X⁻¹).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) hi)
  rw [← heq] at hb; exact ⟨hy,by linarith⟩

def Correction.saddle (u : Correction ι κ C) (x : Plane) :=
  fromBlocks (u.d.K x - u.X x * u.Y x) (u.d.A x) (u.d.B x) (-u.N x)

def Correction.energy (u : Correction ι κ C) (x : Plane) :=
  logDet (u.saddle x) - logDet (bulkBlock (u.d.K x) u.d.U u.d.Uᴴ)

end HelixRank
end
