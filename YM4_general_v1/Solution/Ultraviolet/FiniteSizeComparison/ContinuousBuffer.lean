import Solution.Ultraviolet.FiniteSizeComparison.KernelHolder
section
/-!
# Vacuum pressure monotonicity for continuous positive kernels

Finite quadrature matrices are positive semidefinite.  Their traces are
power sums of nonnegative eigenvalues, whose power means decrease with the
exponent.  Passing to quadrature limits gives monotonicity between arbitrary
positive integer periods, without a divisibility or parity condition.

The finite path expansion below reuses the argument from
Construction/Analysis/CyclicTraceProductBoundsOfHolder.lean.
This source has not been compiled.
-/
set_option autoImplicit false  open MeasureTheory Filter Matrix ComplexConjugate  open scoped Topology ComplexOrder  noncomputable section
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace YangMills.IndependenceOfTheSide.NearbyLattices.KernelQuadrature  open YangMills.Construction.SquareSummable  section  section GramTraces  variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem power_path_entry (A : Matrix ι ι ℂ) (N : ℕ) (a b : ι) : (A ^ N) a b = ∑ α : Fin (N + 1) → ι, if α 0 = a ∧ α (Fin.last N) = b then
        ∏ k : Fin N, A (α k.castSucc) (α k.succ) else 0 := by
  induction N generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]; simp [pow_zero, Matrix.one_apply, ite_and]
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, Finset.sum_mul, ite_mul, zero_mul]
    conv_rhs => rw [← (Fin.snocEquiv (fun _ : Fin (N + 2) => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Fin.snocEquiv_apply, Fin.snoc_apply_zero, Fin.snoc_last, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc]
    by_cases h : β 0 = a <;> simp [h]
/-- Identification of a finite cyclic sum with the trace of a matrix power. -/ theorem cyclicTrace_constant_eq_trace_pow (A : Matrix ι ι ℂ) {n : ℕ} (hn : 0 < n) [Nonempty ι] : cyclicTrace (fun _ : Fin n => A) = Matrix.trace (A ^ n) := by
  classical
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change (∑' a : Fin (N + 1) → ι, ∏ d : Fin (N + 1), A (a d) (a (finRotate (N + 1) d))) = _
  rw [tsum_fintype]
  have hrot : ∀ k : Fin N, finRotate (N + 1) k.castSucc = k.succ := fun k => finRotate_of_lt k.2
  rw [pow_succ, Matrix.trace]; simp only [Matrix.diag, Matrix.mul_apply]; simp_rw [power_path_entry, Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_; rw [Fin.prod_univ_castSucc]; simp only [hrot,finRotate_last]; simp [ite_and]
/-- Every power trace of a Hermitian matrix uses the same eigenvalue list. -/ theorem trace_pow_re_eq_sum_eigenvalues_pow {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (n : ℕ) : (Matrix.trace (A ^ n)).re = ∑ i, hA.eigenvalues i ^ n := by have h := congrArg (fun B : Matrix ι ι ℂ => Matrix.trace (B ^ n)) hA.spectral_theorem; rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal] at h; simpa only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using (congrArg Complex.re h)
end GramTraces  variable {X : Type} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
/-- The finite mesh index uses classical equality when forming matrix powers. -/ noncomputable instance nodesDecidableEq (s : X →ₛ X) : DecidableEq (Nodes s) := Classical.decEq _
/-- Positive definiteness on every finite list of configurations. -/ def PositiveKernel (K : X → X → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef
open scoped MatrixOrder in
private theorem real_posSemidef_complex {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : (Matrix.of fun i j => (A i j : ℂ)).PosSemidef := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg; let C : Matrix ι ι ℂ := Matrix.of fun i j => (B i j : ℂ)
  rw [(show (Matrix.of fun i j => ((star B * B) i j : ℂ)) = Cᴴ * C by ext i j; simp only [C, Matrix.of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal])]; exact Matrix.posSemidef_conjTranspose_mul_self C
/-- Real positive definite Wilson kernels are positive definite in the complex Hilbert-space convention used for the trace inequalities. -/ theorem positiveKernel_of_real (K : X → X → ℝ) (h : ∀ (ι : Type) [Fintype ι] (x : ι → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef) : PositiveKernel (fun x y => (K x y : ℂ)) := @fun ι _ x => real_posSemidef_complex _ (h ι x)
theorem weightedKernel_posSemidef (μ : Measure X) (s : X →ₛ X) {K : X → X → ℂ} (hK : PositiveKernel K) : Matrix.PosSemidef (weightedKernel μ s K) := by
  classical
  let A : Matrix (Nodes s) (Nodes s) ℂ := fun a b => K a.val b.val; let D : Matrix (Nodes s) (Nodes s) ℂ := Matrix.diagonal fun a => (Real.sqrt (nodeWeight μ s a) : ℂ); have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose, Pi.star_apply, Complex.star_def]
  rw [← (show D * A * Dᴴ = weightedKernel μ s K by rw [hD]; ext a b; change ((Matrix.diagonal (fun c => (Real.sqrt (nodeWeight μ s c) : ℂ)) * A) * Matrix.diagonal (fun c => (Real.sqrt (nodeWeight μ s c) : ℂ))) a b = _; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl)]; exact (show A.PosSemidef from hK (Nodes s) Subtype.val).mul_mul_conjTranspose_same D
def vacuumIntegral (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : ℝ := (cyclicIntegral μ (fun _ : Fin n => K)).re
theorem tendsto_weighted_trace_pow (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) {n : ℕ} (hn : 0 < n) : Tendsto (fun q => (Matrix.trace ((weightedKernel μ (approximation x₀ q) K) ^ n)).re) atTop (𝓝 (vacuumIntegral μ K n)) := by have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_weighted_cyclicTrace μ x₀ (fun _ : Fin n => K) (fun _ => hK)); simpa only [Function.comp_def, cyclicTrace_constant_eq_trace_pow _ hn, vacuumIntegral] using h
theorem vacuum_log_antitone (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (hpos : PositiveKernel K) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hZn : 0 < vacuumIntegral μ K n) (hZm : 0 < vacuumIntegral μ K m) : Real.log (vacuumIntegral μ K m) / (m : ℝ) ≤ Real.log (vacuumIntegral μ K n) / (n : ℝ) := by
  have hm := hn.trans_le hnm
  have h := Real.log_le_log (Real.rpow_pos_of_pos hZm _) (show vacuumIntegral μ K m ^ ((m : ℝ)⁻¹) ≤ vacuumIntegral μ K n ^ ((n : ℝ)⁻¹) by
    have hleft := (Real.continuous_rpow_const (by positivity : 0 ≤ (m : ℝ)⁻¹)).continuousAt.tendsto.comp (tendsto_weighted_trace_pow μ x₀ K hK hm); apply le_of_tendsto_of_tendsto' hleft ((Real.continuous_rpow_const (by positivity : 0 ≤ (n : ℝ)⁻¹)).continuousAt.tendsto.comp (tendsto_weighted_trace_pow μ x₀ K hK hn))
    intro q; classical
    simp only [Function.comp_apply]; have hA := weightedKernel_posSemidef μ (approximation x₀ q) hpos; rw [trace_pow_re_eq_sum_eigenvalues_pow hA.isHermitian, trace_pow_re_eq_sum_eigenvalues_pow hA.isHermitian]
    simpa only [Real.rpow_natCast, one_div] using Real.rpow_sum_rpow_le Finset.univ (f := hA.isHermitian.eigenvalues) (fun i _ => hA.eigenvalues_nonneg i) (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) (Nat.cast_le.mpr hnm : (n : ℝ) ≤ m))
  rw [Real.log_rpow hZm, Real.log_rpow hZn] at h; simpa only [div_eq_mul_inv, mul_comm] using h
end
/-!
# Finite positive-matrix buffer estimates

The buffer is an actual difference of powers of a positive matrix.  Its
even Schatten norm is identified with the scalar spectral sum and bounded
by the previously proved scalar buffer estimate.  Matrix size is absent
from the resulting constant.  This source has not been compiled.
-/
section Finite  variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
private theorem trace_conjugated_diagonal_pow (U : unitary (Matrix ι ι ℂ)) (x : ι → ℝ) (q : ℕ) : Matrix.trace ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal fun i => (x i : ℂ))) ^ q) = ((∑ i, x i ^ q : ℝ) : ℂ) := by rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_pow (x i) q).symm
private theorem trace_power_difference_pow {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p r q : ℕ) : Matrix.trace ((A ^ p - A ^ r) ^ q) = ((∑ i, (hA.eigenvalues i ^ p - hA.eigenvalues i ^ r) ^ q : ℝ) : ℂ) := by let E := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary; have hD : (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix ι ι ℂ) ^ p - (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix ι ι ℂ) ^ r = Matrix.diagonal fun i => ((hA.eigenvalues i ^ p - hA.eigenvalues i ^ r : ℝ) : ℂ) := (by rw [Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_sub]; congr 1; exact funext fun i => by simp only [Pi.sub_apply, Pi.pow_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, Complex.ofReal_pow]); have hC := congrArg (fun B : Matrix ι ι ℂ => B ^ p - B ^ r) hA.spectral_theorem; rw [← map_pow, ← map_pow, ← map_sub, hD] at hC; rw [hC]; exact trace_conjugated_diagonal_pow hA.eigenvectorUnitary _ q
/-- For a Hermitian difference of powers, the even Schatten norm is the root of the corresponding sum of absolute spectral powers. -/ theorem schattenEvenNorm_power_difference {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p r : ℕ) {q : ℕ} (hq : 0 < q) (heven : Even q) : schattenEvenNorm (A ^ p - A ^ r) q = (∑ i, |hA.eigenvalues i ^ p - hA.eigenvalues i ^ r| ^ q) ^ ((q : ℝ)⁻¹) := by
  have hC : (A ^ p - A ^ r).IsHermitian := (hA.pow p).sub (hA.pow r); have hs : 0 ≤ ∑ i, (hA.eigenvalues i ^ p - hA.eigenvalues i ^ r) ^ q := Finset.sum_nonneg fun i _ => heven.pow_nonneg _; unfold schattenEvenNorm alternatingCyclicTrace
  rw [(show alternatingKernels (A ^ p - A ^ r) q = fun _ : Fin q => A ^ p - A ^ r by
    funext k; change (if Even (k : ℕ) then A ^ p - A ^ r else (A ^ p - A ^ r)ᴴ) = _; rw [hC.eq,ite_self]), cyclicTrace_constant_eq_trace_pow _ hq, trace_power_difference_pow hA, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  simp only [heven.pow_abs, one_div]
/-- Extra unchanged empty layers can remain attached to the buffer; in particular the original empty length need not be even. -/ theorem schattenEvenNorm_buffer_le_of_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {P q h d g : ℕ} (hP : 0 < P) (hq : 0 < q) (heven : Even q) (hPq : P ≤ h * q) (hg : 2 * h ≤ g) (htrace : (Matrix.trace (A ^ P)).re ≤ 1) : schattenEvenNorm (A ^ (g + d) - A ^ g) q ≤ (d : ℝ) / ((h : ℝ) + 1) := by
  let x := hA.isHermitian.eigenvalues; have hx0 : ∀ i, 0 ≤ x i := fun i => hA.eigenvalues_nonneg i; have hsum : (∑ i, x i ^ P) ≤ 1 := (by simpa only [trace_pow_re_eq_sum_eigenvalues_pow hA.isHermitian] using htrace); have hx1 (i : ι) : x i ≤ 1 := (by exact (pow_le_pow_iff_left₀ (hx0 i) zero_le_one hP.ne').mp (by rw [one_pow]; exact (Finset.single_le_sum (fun j _ => pow_nonneg (hx0 j) P) (Finset.mem_univ i)).trans hsum))
  rw [schattenEvenNorm_power_difference hA.isHermitian _ _ hq heven]; refine le_trans (b:=bufferedSpectralQNorm x q d h) ?_ (bufferedSpectralQNorm_le x hq hx0 hx1 hPq Summable.of_finite (by simpa only [tsum_fintype] using hsum))
  rw [bufferedSpectralQNorm,tsum_fintype]; refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) ?_ q) (by positivity)
  change |x i ^ (g + d) - x i ^ g| ≤ bufferedMode (x i) d h
  rw [show x i ^ (g + d) - x i ^ g = (x i ^ d - 1) * x i ^ g by rw [pow_add]; ring, abs_mul,abs_of_nonneg (pow_nonneg (hx0 i) g)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hx0 i) (hx1 i) hg) (abs_nonneg _)
/-- Rank-independent buffer bound for a positive matrix normalized by a shorter vacuum trace.  No spectral representation is an extra hypothesis. -/ theorem schattenEvenNorm_buffer_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {P q h d : ℕ} (hP : 0 < P) (hq : 0 < q) (heven : Even q) (hPq : P ≤ h * q) (htrace : (Matrix.trace (A ^ P)).re ≤ 1) : schattenEvenNorm (A ^ (2 * h + d) - A ^ (2 * h)) q ≤ (d : ℝ) / ((h : ℝ) + 1) := schattenEvenNorm_buffer_le_of_le hA hP hq heven hPq le_rfl htrace
/-- One actual buffered factor in a finite cyclic trace.  The remaining factors retain their exact even Schatten norms. -/ theorem cyclicTrace_buffer_le_of_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {P q h d g : ℕ} (hP : 0 < P) (hq : 2 ≤ q) (heven : Even q) (hPq : P ≤ h * q) (hg : 2 * h ≤ g) (htrace : (Matrix.trace (A ^ P)).re ≤ 1) (B : Fin q → Matrix ι ι ℂ) (slot : Fin q) (hslot : B slot = A ^ (g + d) - A ^ g) : ‖cyclicTrace B‖ ≤ (d : ℝ) / ((h : ℝ) + 1) * ∏ k ∈ Finset.univ.erase slot, schattenEvenNorm (B k) q := by
  refine (quadrature_holder hq heven B).trans ?_; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ slot), hslot]
  exact mul_le_mul_of_nonneg_right (schattenEvenNorm_buffer_le_of_le hA hP (by omega) heven hPq hg htrace) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
/-- A finite quadrature may overshoot a limiting vacuum bound slightly. This scalar normalization makes the finite bound exact. -/ def traceNormalizer (A : Matrix ι ι ℂ) (P : ℕ) : ℝ := max 1 ((Matrix.trace (A ^ P)).re ^ ((P : ℝ)⁻¹))
theorem traceNormalizer_pos (A : Matrix ι ι ℂ) (P : ℕ) : 0 < traceNormalizer A P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem normalized_trace_le_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {P : ℕ} (hP : 0 < P) : (Matrix.trace ((((traceNormalizer A P)⁻¹ : ℝ) • A) ^ P)).re ≤ 1 := by let r := traceNormalizer A P; have hr : 0 < r := traceNormalizer_pos A P; have hS : 0 ≤ (Matrix.trace (A ^ P)).re := (by rw [trace_pow_re_eq_sum_eigenvalues_pow hA.isHermitian]; exact Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) P); change (Matrix.trace (((r⁻¹ : ℝ) • A) ^ P)).re ≤ 1; rw [smul_pow, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos hr P), mul_one]; exact (Real.rpow_inv_natCast_pow hS hP.ne').symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hS _) (le_max_right _ _) P)
private theorem cyclicTrace_update {q : ℕ} (B : Fin q → Matrix ι ι ℂ) (slot : Fin q) (C : Matrix ι ι ℂ) : cyclicTrace (Function.update B slot C) = ∑ a : Fin q → ι, C (a slot) (a (finRotate q slot)) * ∏ k ∈ Finset.univ.erase slot, B k (a k) (a (finRotate q k)) := by classical change (∑' a : Fin q → ι, ∏ k : Fin q, (Function.update B slot C) k (a k) (a (finRotate q k))) = _; rw [tsum_fintype]; apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ slot), Function.update_self]; exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
theorem cyclicTrace_update_smul_sub {q : ℕ} (B : Fin q → Matrix ι ι ℂ) (slot : Fin q) (C D : Matrix ι ι ℂ) (u v : ℝ) : cyclicTrace (Function.update B slot (u • C - v • D)) = (u : ℂ) * cyclicTrace (Function.update B slot C) - (v : ℂ) * cyclicTrace (Function.update B slot D) := by classical rw [cyclicTrace_update, cyclicTrace_update, cyclicTrace_update, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]; ring
end Finite
/-- The exact finite normalizers tend to one if the limiting shorter vacuum trace is at most one.  The matrix dimensions may change. -/ theorem tendsto_traceNormalizer {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] (A : (i : ℕ) → Matrix (I i) (I i) ℂ) {P : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (htrace : Tendsto (fun i => (Matrix.trace ((A i) ^ P)).re) atTop (𝓝 z)) : Tendsto (fun i => traceNormalizer (A i) P) atTop (𝓝 1) := by have hroot := (Real.continuous_rpow_const (by positivity : 0 ≤ (P : ℝ)⁻¹)).continuousAt.tendsto.comp htrace; simpa only [traceNormalizer, Function.comp_def, max_eq_left (show z ^ ((P : ℝ)⁻¹) ≤ 1 by simpa only [Real.one_rpow] using Real.rpow_le_rpow hz0 hz1 (by positivity : 0 ≤ (P : ℝ)⁻¹))] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).max hroot
/-- Passage of the buffered finite estimate to limits of cylinder traces.

The two marked traces and the remaining factor norms may be supplied by
the concrete quadrature convergence theorems.  The finite matrices need
not themselves satisfy a unit vacuum bound: their vanishing normalization
error is removed inside this proof. -/
theorem limit_cyclicTrace_buffer_le_of_le {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] (A : (i : ℕ) → Matrix (I i) (I i) ℂ) (hA : ∀ i, (A i).PosSemidef) {P q h d g : ℕ} (hP : 0 < P) (hq : 2 ≤ q) (heven : Even q) (hPq : P ≤ h * q) (hg : 2 * h ≤ g) (B : (i : ℕ) → Fin q → Matrix (I i) (I i) ℂ) (slot : Fin q) {z : ℝ} {zp zr : ℂ} {b : Fin q → ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (htrace : Tendsto (fun i => (Matrix.trace ((A i) ^ P)).re) atTop (𝓝 z)) (hp : Tendsto (fun i => cyclicTrace (Function.update (B i) slot ((A i) ^ (g + d)))) atTop (𝓝 zp)) (hr : Tendsto (fun i => cyclicTrace (Function.update (B i) slot ((A i) ^ g))) atTop (𝓝 zr)) (hb : ∀ k, k ≠ slot → Tendsto (fun i => schattenEvenNorm (B i k) q) atTop (𝓝 (b k))) : ‖zp - zr‖ ≤ (d : ℝ) / ((h : ℝ) + 1) * ∏ k ∈ Finset.univ.erase slot, b k := by
  classical
  let r (i : ℕ) := traceNormalizer (A i) P; let C (i : ℕ) := (r i)⁻¹ • A i; let D (i : ℕ) := Function.update (B i) slot ((C i) ^ (g + d) - (C i) ^ g); have hi : Tendsto (fun i => (r i)⁻¹) atTop (𝓝 1) := (by simpa only [inv_one] using (show Tendsto r atTop (𝓝 1) from tendsto_traceNormalizer A hz0 hz1 htrace).inv₀ one_ne_zero); have hcp (t : ℕ) : Tendsto (fun i => (((r i)⁻¹ ^ t : ℝ) : ℂ)) atTop (𝓝 1) := by simpa only [Function.comp_def, one_pow, Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hi.pow t)
  apply le_of_tendsto_of_tendsto' (show Tendsto (fun i => cyclicTrace (D i)) atTop (𝓝 (zp - zr)) by
    have hl := ((hcp (g + d)).mul hp).sub ((hcp g).mul hr); simp only [one_mul] at hl; refine hl.congr fun i => ?_; dsimp only [D, C]; rw [smul_pow, smul_pow]
    exact (cyclicTrace_update_smul_sub (B i) slot ((A i) ^ (g + d)) ((A i) ^ g) ((r i)⁻¹ ^ (g + d)) ((r i)⁻¹ ^ g)).symm).norm (show Tendsto (fun i => (d : ℝ) / ((h : ℝ) + 1) * ∏ k ∈ Finset.univ.erase slot, schattenEvenNorm (B i k) q)
      atTop (𝓝 ((d : ℝ) / ((h : ℝ) + 1) * ∏ k ∈ Finset.univ.erase slot, b k)) from tendsto_const_nhds.mul (tendsto_finsetProd _ fun k hk => hb k (Finset.ne_of_mem_erase hk))); intro i
  have hCi : (C i).PosSemidef := (hA i).smul (inv_nonneg.mpr (traceNormalizer_pos (A i) P).le); have hbound := cyclicTrace_buffer_le_of_le (d := d) hCi hP hq heven hPq hg (normalized_trace_le_one (hA i) hP) (D i) slot (by simp [D])
  refine hbound.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => ?_)); simp only [D, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
variable {X : Type} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
/-- The open path with exactly `m` interior nodes, each integrated against the finite quadrature law.  The endpoints are prescribed and carry no node weight in this definition. -/ def meshOpenKernel (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) : ℕ → X → X → ℂ
  | 0, x, y => K x y
  | m + 1, x, y => ∑ a : Nodes s, (nodeWeight μ s a : ℂ) *
      meshOpenKernel μ s K m x a.val * K a.val y
/-- Exact finite matrix-power expansion.  This uses mesh integration of the interior, rather than sampling the already Haar-integrated kernel. -/ theorem weightedKernel_pow_succ_apply (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) (m : ℕ) (a b : Nodes s) : ((weightedKernel μ s K : Matrix (Nodes s) (Nodes s) ℂ) ^ (m + 1)) a b = (Real.sqrt (nodeWeight μ s a) : ℂ) * meshOpenKernel μ s K m a.val b.val * (Real.sqrt (nodeWeight μ s b) : ℂ) := by
  classical
  induction m generalizing a b with
  | zero => simp only [Nat.zero_add, pow_one, meshOpenKernel, weightedKernel]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih]; change (∑ c : Nodes s, ((Real.sqrt (nodeWeight μ s a) : ℂ) * meshOpenKernel μ s K m a.val c.val * (Real.sqrt (nodeWeight μ s c) : ℂ)) * ((Real.sqrt (nodeWeight μ s c) : ℂ) * K c.val b.val * (Real.sqrt (nodeWeight μ s b) : ℂ))) = _; simp only [meshOpenKernel]; rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _; rw [← (show (Real.sqrt (nodeWeight μ s c) : ℂ) * (Real.sqrt (nodeWeight μ s c) : ℂ) = (nodeWeight μ s c : ℂ) by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nodeWeight_nonneg μ s c)])]; ring
end YangMills.IndependenceOfTheSide.NearbyLattices.KernelQuadrature  end  end  /-! A slab consists of its two boundary fields and all independent interior and temporal links. Its integrand can contain several real plaquette marks. These sewing and reversal identities hold before a particular finite link labelling or localization of the marks is chosen. -/  section  set_option autoImplicit false  open Filter MeasureTheory ComplexConjugate  open scoped Topology  noncomputable section
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace YangMills.IndependenceOfTheSide.NearbyLattices.HaarSlabs  open KernelQuadrature  variable {X : Type} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
def boundaryKernel {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (F : X → X → Y → ℂ) (x y : X) : ℂ := ∫ z, F x y z ∂ν
/-- The field integral on a cycle of slabs enumerated by shared boundaries and independent interiors. Different slabs may have different numbers of links. -/ def sewn {q : ℕ} {Y : Fin q → Type} [∀ j, MeasurableSpace (Y j)] (μ : Measure X) (ν : (j : Fin q) → Measure (Y j)) (F : (j : Fin q) → X → X → Y j → ℂ) : ℂ := ∫ b : Fin q → X, ∫ z : (j : Fin q) → Y j, ∏ j, F j (b j) (b (finRotate q j)) (z j) ∂(Measure.pi ν) ∂(Measure.pi fun _ => μ)
/-- Exact gluing, including simultaneous, nonfactorized marks in one slab. -/ theorem sewn_eq_cyclicIntegral {q : ℕ} {Y : Fin q → Type} [∀ j, MeasurableSpace (Y j)] (μ : Measure X) (ν : (j : Fin q) → Measure (Y j)) [∀ j, SigmaFinite (ν j)] (F : (j : Fin q) → X → X → Y j → ℂ) : sewn μ ν F = cyclicIntegral μ (fun j => boundaryKernel (ν j) (F j)) := by unfold sewn cyclicIntegral boundaryKernel; apply integral_congr_ae; exact Eventually.of_forall fun b => integral_fintype_prod_eq_prod (fun j z => F j (b j) (b (finRotate q j)) z)
/-- Order the interior variables of an open path from the first endpoint to the last. The new last node contributes precisely the final edge. -/ def openWord (K : X → X → ℂ) : (m : ℕ) → X → X → (Fin m → X) → ℂ
  | 0, x, y, _ => K x y
  | m+1, x, y, a => openWord K m x (a (Fin.last m)) (fun j => a j.castSucc) *
      K (a (Fin.last m)) y
theorem meshOpenKernel_eq_sum (μ : Measure X) (s : X →ₛ X) (K : X → X → ℂ) (m : ℕ) (x y : X) : meshOpenKernel μ s K m x y = ∑ a : Fin m → Nodes s, ((∏ j, nodeWeight μ s (a j) : ℝ) : ℂ) * openWord K m x y (fun j => (a j).val) := by
  classical
  induction m generalizing x y with
  | zero => simp [meshOpenKernel, openWord]
  | succ m ih =>
    let H (a : Fin (m+1) → Nodes s) := ((∏ j, nodeWeight μ s (a j) : ℝ) : ℂ) * openWord K (m+1) x y (fun j => (a j).val)
    change meshOpenKernel μ s K (m+1) x y = ∑ a, H a; rw [(show ∑ a, H a = ∑ d : Nodes s, ∑ a : Fin m → Nodes s, H (Fin.snoc a d) by
      rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => Nodes s)).sum_comp, Fintype.sum_prod_type]
      rfl), meshOpenKernel]
    refine Finset.sum_congr rfl fun d _ => ?_; rw [ih, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; simp only [H, openWord, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_mul]; ring
theorem continuous_openWord (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (m : ℕ) : Continuous (fun p : (X × X) × (Fin m → X) => openWord K m p.1.1 p.1.2 p.2) := by
  induction m with
  | zero => exact hK.comp continuous_fst
  | succ m ih =>
    apply Continuous.mul; · { exact ih.comp (by fun_prop : Continuous (fun p : (X × X) × (Fin (m+1) → X) => ((p.1.1, p.2 (Fin.last m)), fun j : Fin m => p.2 j.castSucc))) }; · { exact hK.comp (by fun_prop : Continuous (fun p : (X × X) × (Fin (m+1) → X) => (p.2 (Fin.last m), p.1.2))) }
end YangMills.IndependenceOfTheSide.NearbyLattices.HaarSlabs  end  end  section
/-!
# A buffered insertion in a continuous cyclic kernel integral

The empty factor is a genuine power of the positive one-step kernel.
The finite matrix power integrates its interior against the finite mesh;
the whole marked cycle converges by dominated convergence on its boundary
and interior configurations together.  The other factors are arbitrary
continuous marked kernels and retain their exact alternating integral norms.

This file was written without invoking Lean or Lake.
-/
set_option autoImplicit false  open Filter MeasureTheory Matrix  open scoped Topology ComplexOrder
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
namespace YangMills.IndependenceOfTheSide.NearbyLattices.ContinuousBuffer  open KernelQuadrature HaarSlabs YangMills.Construction.SquareSummable  variable {X : Type} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
/-- The kernel of a positive integer power.  Only strictly positive exponents are used below; its value at zero is immaterial. -/ noncomputable def openPowerKernel (μ : Measure X) (K : X → X → ℂ) (n : ℕ) (x y : X) : ℂ := ∫ a : Fin (n - 1) → X, openWord K (n - 1) x y a ∂(Measure.pi fun _ => μ)
private theorem meshOpenKernel_eq_integral (μ : Measure X) [IsProbabilityMeasure μ] (s : X →ₛ X) (K : X → X → ℂ) (m : ℕ) (x y : X) : meshOpenKernel μ s K m x y = ∫ a : Fin m → X, openWord K m x y (fun j => s (a j)) ∂(Measure.pi fun _ => μ) := by rw [integral_approximation_eq_sum, meshOpenKernel_eq_sum]
/-- Simultaneous quadrature of the boundary and interior fields. -/ private theorem tendsto_double_quadrature (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (q m : ℕ) (F : (Fin q → X) × (Fin m → X) → ℂ) (hF : Continuous F) : Tendsto (fun n => ∫ b : Fin q → X, ∫ a : Fin m → X, F ((fun k => approximation x₀ n (b k)), (fun j => approximation x₀ n (a j))) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ)) atTop (𝓝 (∫ b : Fin q → X, ∫ a : Fin m → X, F (b,a) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ))) := by
  let ν := (Measure.pi fun _ : Fin q => μ).prod (Measure.pi fun _ : Fin m => μ); let A (n : ℕ) (p : (Fin q → X) × (Fin m → X)) := ((fun k => approximation x₀ n (p.1 k)), (fun j => approximation x₀ n (p.2 j))); have hA (n : ℕ) : Measurable (A n) := (Measurable.of_eval fun k => (approximation x₀ n).measurable.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk (Measurable.of_eval fun j => (approximation x₀ n).measurable.comp ((measurable_pi_apply j).comp measurable_snd)); obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn; have hi (n : ℕ) : Integrable (fun p => F (A n p)) ν := Integrable.of_bound (hF.measurable.comp (hA n)).aestronglyMeasurable C (Eventually.of_forall fun p => hC _ (Set.mem_univ _)); have ht : Tendsto (fun n => ∫ p, F (A n p) ∂ν) atTop (𝓝 (∫ p, F p ∂ν)) := by apply tendsto_integral_of_dominated_convergence (fun _ => C); · { exact fun n => (hi n).aestronglyMeasurable }; · { exact integrable_const _ }; · { exact fun n => Eventually.of_forall fun p => hC _ (Set.mem_univ _) }; · { apply Eventually.of_forall; intro p; exact hF.continuousAt.tendsto.comp ((tendsto_pi_nhds.2 fun k => approximation_tendsto x₀ (p.1 k)).prodMk_nhds (tendsto_pi_nhds.2 fun j => approximation_tendsto x₀ (p.2 j))) }
  have he (n : ℕ) := integral_prod (fun p => F (A n p)) (hi n); have heF := integral_prod F (show Integrable F ν from Integrable.of_bound hF.measurable.aestronglyMeasurable C (Eventually.of_forall fun p => hC _ (Set.mem_univ _))); simp only [ν, A] at he heF ht; simpa only [he, heF] using ht
private theorem cyclicIntegrand_update {q : ℕ} (B : Fin q → X → X → ℂ) (slot : Fin q) (C : X → X → ℂ) (b : Fin q → X) : (∏ k, (Function.update B slot C) k (b k) (b (finRotate q k))) = C (b slot) (b (finRotate q slot)) * ∏ k ∈ Finset.univ.erase slot, B k (b k) (b (finRotate q k)) := by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ slot), Function.update_self]; exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
private noncomputable def markedOpenIntegrand {q : ℕ} (B : Fin q → X → X → ℂ) (slot : Fin q) (K : X → X → ℂ) (m : ℕ) (p : (Fin q → X) × (Fin m → X)) : ℂ := openWord K m (p.1 slot) (p.1 (finRotate q slot)) p.2 * ∏ k ∈ Finset.univ.erase slot, B k (p.1 k) (p.1 (finRotate q k))
private theorem continuous_markedOpenIntegrand {q : ℕ} (B : Fin q → X → X → ℂ) (hB : ∀ k, Continuous (Function.uncurry (B k))) (slot : Fin q) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (m : ℕ) : Continuous (markedOpenIntegrand B slot K m) := by apply Continuous.mul; · { exact (continuous_openWord K hK m).comp (by fun_prop : Continuous (fun p : (Fin q → X) × (Fin m → X) => ((p.1 slot, p.1 (finRotate q slot)), p.2))) }; · { exact continuous_finsetProd _ fun k _ => (hB k).comp (by fun_prop : Continuous (fun p : (Fin q → X) × (Fin m → X) => (p.1 k, p.1 (finRotate q k)))) }
private theorem cyclicTrace_update_power_eq_double (μ : Measure X) [IsProbabilityMeasure μ] (s : X →ₛ X) {q : ℕ} (B : Fin q → X → X → ℂ) (slot : Fin q) (K : X → X → ℂ) (m : ℕ) : cyclicTrace (Function.update (fun k => weightedKernel μ s (B k)) slot ((weightedKernel μ s K : Matrix (Nodes s) (Nodes s) ℂ) ^ (m + 1))) = ∫ b : Fin q → X, ∫ a : Fin m → X, markedOpenIntegrand B slot K m ((fun k => s (b k)), (fun j => s (a j))) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := by
  classical
  erw [(show Function.update (fun k => weightedKernel μ s (B k)) slot ((weightedKernel μ s K : Matrix (Nodes s) (Nodes s) ℂ) ^ (m + 1)) = fun k => weightedKernel μ s ((Function.update B slot (meshOpenKernel μ s K m)) k) by
    funext k a b; by_cases hk : k = slot
    · subst k; simpa only [Function.update_self, weightedKernel] using weightedKernel_pow_succ_apply μ s K m a b
    · simp only [Function.update_of_ne hk]), cyclicTrace_weightedKernel]
  rw [← integral_approximation_eq_sum μ s q (fun b : Fin q → X => ∏ k : Fin q, (Function.update B slot (meshOpenKernel μ s K m)) k (b k) (b (finRotate q k)))]; apply integral_congr_ae; refine Eventually.of_forall fun b => ?_; dsimp only; rw [cyclicIntegrand_update, meshOpenKernel_eq_integral]; simp only [markedOpenIntegrand, integral_mul_const]
private theorem cyclicIntegral_update_openPower_eq_double (μ : Measure X) {q : ℕ} (B : Fin q → X → X → ℂ) (slot : Fin q) (K : X → X → ℂ) (m : ℕ) : cyclicIntegral μ (Function.update B slot (openPowerKernel μ K (m + 1))) = ∫ b : Fin q → X, ∫ a : Fin m → X, markedOpenIntegrand B slot K m (b,a) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := by unfold cyclicIntegral; apply integral_congr_ae; refine Eventually.of_forall fun b => ?_; dsimp only; rw [cyclicIntegrand_update]; simp [openPowerKernel, markedOpenIntegrand, integral_mul_const]
/-- The actual grouped matrix-power trace converges to the marked cyclic integral.  There are no assumed matrix-power convergence hypotheses. -/ theorem tendsto_cyclicTrace_update_power (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) {q : ℕ} (B : Fin q → X → X → ℂ) (hB : ∀ k, Continuous (Function.uncurry (B k))) (slot : Fin q) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) {n : ℕ} (hn : 0 < n) : Tendsto (fun t => cyclicTrace (Function.update (fun k => weightedKernel μ (approximation x₀ t) (B k)) slot ((weightedKernel μ (approximation x₀ t) K : Matrix (Nodes (approximation x₀ t)) (Nodes (approximation x₀ t)) ℂ) ^ n))) atTop (𝓝 (cyclicIntegral μ (Function.update B slot (openPowerKernel μ K n)))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [cyclicTrace_update_power_eq_double, cyclicIntegral_update_openPower_eq_double] using tendsto_double_quadrature μ x₀ q m (markedOpenIntegrand B slot K m) (continuous_markedOpenIntegrand B hB slot K hK m)
/-- Quantitative insertion of `d` extra empty layers into a buffered marked cycle.  The other slabs enter through their actual alternating integrals. -/ theorem cyclicIntegral_buffer_le_of_le (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (hpos : PositiveKernel K) {q P h d g : ℕ} (B : Fin q → X → X → ℂ) (hB : ∀ k, Continuous (Function.uncurry (B k))) (slot : Fin q) (hP : 0 < P) (hq : 2 ≤ q) (heven : Even q) (hPq : P ≤ h * q) (hg : 2 * h ≤ g) (hvac : vacuumIntegral μ K P ≤ 1) : ‖cyclicIntegral μ (Function.update B slot (openPowerKernel μ K (g + d))) - cyclicIntegral μ (Function.update B slot (openPowerKernel μ K g))‖ ≤ (d : ℝ) / ((h : ℝ) + 1) * ∏ k ∈ Finset.univ.erase slot, integralEvenNorm μ (B k) q := by
  classical
  have hh : 0 < h := (by by_contra hh; have hz : h = 0 := Nat.eq_zero_of_not_pos hh; simp only [hz, Nat.zero_mul] at hPq; omega); have ht := tendsto_weighted_trace_pow μ x₀ K hK hP; have hvac0 : 0 ≤ vacuumIntegral μ K P := by apply ge_of_tendsto' ht; intro t; have hA := weightedKernel_posSemidef μ (approximation x₀ t) hpos; rw [trace_pow_re_eq_sum_eigenvalues_pow hA.isHermitian]; exact Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) P
  exact limit_cyclicTrace_buffer_le_of_le (fun t => weightedKernel μ (approximation x₀ t) K) (fun t => weightedKernel_posSemidef μ (approximation x₀ t) hpos)
    hP hq heven hPq hg
    (fun t k => weightedKernel μ (approximation x₀ t) (B k)) slot hvac0 hvac ht (tendsto_cyclicTrace_update_power μ x₀ B hB slot K hK (by omega)) (tendsto_cyclicTrace_update_power μ x₀ B hB slot K hK (by omega)) (fun k _ => tendsto_weighted_evenNorm μ x₀ (B k) (hB k) q)
