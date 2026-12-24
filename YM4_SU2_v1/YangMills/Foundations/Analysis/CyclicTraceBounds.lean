import Mathlib
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.OfFn
import YangMills.Foundations.LinearAlgebra.MatrixCycleExpansion
noncomputable section
open ComplexConjugate
open Matrix

namespace YangMills.Construction.SquareSummable
def adjointKernel {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) : 𝔸 → 𝔸 → ℂ := fun a b => conj (K b a)
def cyclicTraceTerm {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] {m : ℕ} (K : Fin m → 𝔸 → 𝔸 → ℂ)
    (a : Fin m → 𝔸) : ℂ := ∏ k : Fin m, K k (a k) (a (finRotate m k))
def alternatingKernels {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) (m : ℕ) : Fin m → 𝔸 → 𝔸 → ℂ :=
  fun k => if Even (k : ℕ) then K else adjointKernel K

/-- Trace inequalities for cyclic series whose sums are already known from the
kernel expansion. Only the alternating sums and the mixed series are needed. -/
def CyclicTraceProductBounds : Prop := ∀ (𝔸 : Type) [Countable 𝔸] [Nonempty 𝔸] (m : ℕ), 2 ≤ m → Even m →
    (∀ (A : 𝔸 → 𝔸 → ℂ) (z : ℂ), HasSum (cyclicTraceTerm (alternatingKernels A m)) z → z = (‖z‖ : ℂ) ∧
      (∀ w, HasSum (cyclicTraceTerm (alternatingKernels (adjointKernel A) m)) w → w = z) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ w, HasSum (cyclicTraceTerm (alternatingKernels A (j*m))) w →
        w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ z.re ^ j) ∧
    ∀ (B : Fin m → 𝔸 → 𝔸 → ℂ) (z : ℂ) (w : Fin m → ℂ), HasSum (cyclicTraceTerm B) z →
      (∀ k, HasSum (cyclicTraceTerm (alternatingKernels (B k) m)) (w k)) → ‖z‖ ≤ ∏ k, (w k).re ^ (1 / (m : ℝ))
end YangMills.Construction.SquareSummable

namespace YangMills.Construction.SquareSummable.CyclicTraceProducts
section Holder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private def orderedProd (f : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ := (List.ofFn fun i : Fin n => f i).prod
private theorem orderedProd_succ (f : ℕ → Matrix ι ι ℂ) (n : ℕ) : orderedProd f (n + 1) = orderedProd f n * f n := by
  simp only [orderedProd, List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_castSucc, Fin.val_last]
private theorem orderedProd_congr {f g : ℕ → Matrix ι ι ℂ} {N : ℕ} (h : ∀ i < N, f i = g i) : orderedProd f N =
    orderedProd g N := congrArg (fun u : Fin N → Matrix ι ι ℂ => (List.ofFn u).prod) (funext fun i => h i i.isLt)
private theorem orderedProd_add (f : ℕ → Matrix ι ι ℂ) (a b : ℕ) :
    orderedProd f (a + b) = orderedProd f a * orderedProd (fun i => f (a + i)) b := by
  simp only [orderedProd, List.ofFn_add, List.prod_append, Fin.val_castLE, Fin.val_natAdd]
private theorem orderedProd_succ' (f : ℕ → Matrix ι ι ℂ) (n : ℕ) :
    orderedProd f (n + 1) = f 0 * orderedProd (fun i => f (i + 1)) n := by
  simp only [orderedProd, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ]
private theorem orderedProd_mul_adjoint (g : ℕ → Matrix ι ι ℂ) (n : ℕ)
    (h : ∀ i, i + 1 < n → g (i + 1) = (g i)ᴴ) : orderedProd g n * (orderedProd g n)ᴴ = (g 0 * (g 0)ᴴ) ^ n := by
  induction n generalizing g with
  | zero => simp [orderedProd]
  | succ n ih =>
    rw [orderedProd_succ', conjTranspose_mul, mul_assoc, ← mul_assoc _ _ (g 0)ᴴ,
      ih (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]
    by_cases hn : n = 0
    · simp [hn]
    · rw [h 0 (by omega), conjTranspose_conjTranspose, ← mul_assoc, ← mul_pow_mul, mul_assoc, pow_succ]
private theorem orderedProd_alternating (C : Matrix ι ι ℂ) (n : ℕ) :
    orderedProd (fun i => if Even i then C else Cᴴ) (2 * n) = (C * Cᴴ) ^ n := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih => rw [Nat.mul_succ, orderedProd_succ, orderedProd_succ, ih, pow_succ]; simp [mul_assoc]

-- Gram traces
private def gramTrace (A : Matrix ι ι ℂ) (n : ℕ) : ℝ := (Matrix.trace ((A * Aᴴ) ^ n)).re
open Unitary in
private theorem trace_gram_eigen (A : Matrix ι ι ℂ) (n : ℕ) :
    Matrix.trace ((A * Aᴴ) ^ n) = (↑(∑ i, (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n) : ℂ) := by
  conv_lhs =>
    rw [(isHermitian_mul_conjTranspose_self A).spectral_theorem, ← map_pow, diagonal_pow,
      conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp
private theorem gramTrace_eq_sum (A : Matrix ι ι ℂ) (n : ℕ) :
    gramTrace A n = ∑ i, (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n := by
  rw [gramTrace, trace_gram_eigen, Complex.ofReal_re]
private theorem gramTrace_nonneg (A : Matrix ι ι ℂ) (n : ℕ) : 0 ≤ gramTrace A n := by
  rw [gramTrace_eq_sum]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) _
private theorem trace_gram_pow (A : Matrix ι ι ℂ) (n : ℕ) :
    Matrix.trace ((A * Aᴴ) ^ n) = ((gramTrace A n : ℝ) : ℂ) := by rw [gramTrace_eq_sum, trace_gram_eigen]
private theorem gramTrace_mul_le (A : Matrix ι ι ℂ) (n j : ℕ) (hj : 1 ≤ j) :
    gramTrace A (j * n) ≤ gramTrace A n ^ j := by
  rw [gramTrace_eq_sum, gramTrace_eq_sum, Nat.mul_comm j n]; simp_rw [pow_mul]
  simpa only [Real.rpow_natCast] using Real.sum_rpow_le_rpow_sum Finset.univ
    (f := fun i => (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n)
    (fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) n) (show (1 : ℝ) ≤ j by exact_mod_cast hj)
open scoped ComplexOrder in
private theorem eq_zero_of_gramTrace_eq_zero {A : Matrix ι ι ℂ} {n : ℕ} (h : gramTrace A n = 0) : A = 0 := by
  rw [gramTrace_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) n)] at h
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  exact (isHermitian_mul_conjTranspose_self A).eigenvalues_eq_zero_iff.mp
    (funext fun i => eq_zero_of_pow_eq_zero (h i (Finset.mem_univ _)))
private theorem gramTrace_conjTranspose (A : Matrix ι ι ℂ) (n : ℕ) : gramTrace Aᴴ n = gramTrace A n := by
  rw [gramTrace, gramTrace, conjTranspose_conjTranspose, Matrix.trace_mul_pow_comm]
private theorem gramTrace_smul (A : Matrix ι ι ℂ) (c : ℝ) (n : ℕ) :
    gramTrace ((c : ℂ) • A) n = c ^ (2 * n) * gramTrace A n := by
  have h : ((c : ℂ) • A) * ((c : ℂ) • A)ᴴ = ((c : ℂ) ^ 2) • (A * Aᴴ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [sq]
  rw [gramTrace, gramTrace, h, smul_pow, Matrix.trace_smul, ← pow_mul, ← Complex.ofReal_pow,
    smul_eq_mul, Complex.re_ofReal_mul]

/- The squared Frobenius norm is the first Gram trace. Apply Cauchy–Schwarz
to the matrix inner product with weight one. -/
open scoped Matrix.Norms.Frobenius in
private theorem norm_trace_mul_sq_le (X Y : Matrix ι ι ℂ) :
    ‖Matrix.trace (X * Y)‖ ^ 2 ≤ gramTrace X 1 * gramTrace Y 1 := by
  have hnorm (A : Matrix ι ι ℂ) : gramTrace A 1 = ‖A‖ ^ 2 := by
    rw [gramTrace, pow_one, ← Matrix.frobenius_norm_sq_eq_trace, ← RCLike.ofReal_pow,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  rw [hnorm, hnorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_trace_mul_le_frobenius_norm X Y) 2
private theorem trace_gram_one (X : Matrix ι ι ℂ) : Matrix.trace (X * Xᴴ) = (gramTrace X 1 : ℂ) := by
  simpa only [pow_one] using trace_gram_pow X 1

-- The finite Hölder bound
/-- Maximize the squared Frobenius norm among words of half the desired length.
Rotating the first letter past the trace appends the adjoint of the last letter.
Cauchy–Schwarz preserves maximality, so the alternating suffix can fill the word. -/
private theorem norm_trace_le_one_of_normalized {𝒜 : Set (Matrix ι ι ℂ)} (hfin : 𝒜.Finite)
    (hadj : ∀ C ∈ 𝒜, Cᴴ ∈ 𝒜) {n : ℕ} (hn : 1 ≤ n) (h1 : ∀ C ∈ 𝒜, gramTrace C n ≤ 1)
    (f : ℕ → Matrix ι ι ℂ) (hf : ∀ i < 2 * n, f i ∈ 𝒜) : ‖Matrix.trace (orderedProd f (2 * n))‖ ≤ 1 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have : Finite 𝒜 := hfin
  let extend (c : Fin (n + 1) → 𝒜) (i : ℕ) : Matrix ι ι ℂ :=
    if h : i < n + 1 then c ⟨i, h⟩ else 0
  have : Nonempty (Fin (n + 1) → 𝒜) := ⟨fun _ => ⟨f 0, hf 0 (by omega)⟩⟩
  obtain ⟨c, hmax⟩ := Finite.exists_max (fun c => gramTrace (orderedProd (extend c) (n + 1)) 1)
  let M := gramTrace (orderedProd (extend c) (n + 1)) 1
  have hle (g : ℕ → Matrix ι ι ℂ) (hg : ∀ i ≤ n, g i ∈ 𝒜) : gramTrace (orderedProd g (n + 1)) 1 ≤ M := by
    have he : orderedProd g (n + 1) = orderedProd (extend (fun i => ⟨g i, hg i (by omega)⟩)) (n + 1) :=
      orderedProd_congr fun i hi => by simp only [extend, dif_pos hi]
    rw [he]; exact hmax (fun i => ⟨g i, hg i (by omega)⟩)
  have hchain (k : ℕ) (hk : k ≤ n) : ∃ g : ℕ → Matrix ι ι ℂ, (∀ i ≤ n, g i ∈ 𝒜) ∧
      gramTrace (orderedProd g (n + 1)) 1 = M ∧ ∀ i, n - k ≤ i → i < n → g (i + 1) = (g i)ᴴ := by
    induction k with
    | zero =>
      refine ⟨extend c, fun i hi => ?_, rfl, fun i h2 h3 => by omega⟩
      simp only [extend, dif_pos (Nat.lt_succ_of_le hi)]; exact (c _).2
    | succ k ih =>
      obtain ⟨g, hg, hM, hc⟩ := ih (by omega)
      let S := fun i => if i < n then g (i + 1) else (g n)ᴴ
      let T := fun i => if i = 0 then (g 0)ᴴ else g (i - 1)
      have hS (i) (_ : i ≤ n) : S i ∈ 𝒜 := ite_mem.mpr ⟨fun hi => hg (i + 1) hi, fun _ => hadj _ (hg n le_rfl)⟩
      have hT (i) (hi : i ≤ n) : T i ∈ 𝒜 :=
        ite_mem.mpr ⟨fun _ => hadj _ (hg 0 (Nat.zero_le _)), fun _ => hg (i - 1) ((Nat.sub_le i 1).trans hi)⟩
      refine ⟨S, hS, le_antisymm (hle S hS) ?_, fun i h2 h3 => ?_⟩
      · have eS : orderedProd S (n + 1) = orderedProd (fun i => g (i + 1)) n * (g n)ᴴ := by
          rw [orderedProd_succ, show S n = (g n)ᴴ by simp [S]]
          exact congrArg (· * (g n)ᴴ) (orderedProd_congr fun i hi => if_pos hi)
        have eT : orderedProd T (n + 1) = (g 0)ᴴ * orderedProd g n := by rw [orderedProd_succ']; simp [T]
        have he : Matrix.trace (orderedProd S (n + 1) * (orderedProd T (n + 1))ᴴ) = (M : ℂ) := by
          rw [eS, eT, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, Matrix.trace_mul_comm,
            ← hM, ← trace_gram_one]
          nth_rw 1 [orderedProd_succ' g]
          rw [orderedProd_succ g, conjTranspose_mul]; simp only [mul_assoc]
        have hcs := norm_trace_mul_sq_le (orderedProd S (n + 1)) (orderedProd T (n + 1))ᴴ
        rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, gramTrace_conjTranspose _ 1] at hcs
        have hbound := hcs.trans (mul_le_mul_of_nonneg_left (hle T hT) (gramTrace_nonneg _ 1))
        by_contra! hlt; rw [sq] at hbound
        exact (not_lt.mpr hbound) (mul_lt_mul_of_pos_right hlt ((gramTrace_nonneg _ 1).trans_lt hlt))
      · simp only [S, if_pos h3]; split
        · exact hc (i + 1) (by omega) (by omega)
        · rw [show i + 1 = n by omega]
  obtain ⟨g, hg, hM, hc⟩ := hchain n le_rfl
  have hM1 : M ≤ 1 := by
    have h := h1 _ (hg 0 (Nat.zero_le _))
    rw [gramTrace, ← orderedProd_mul_adjoint g _ (fun i hi => hc i (by omega) (by omega)),
      trace_gram_one, Complex.ofReal_re, hM] at h
    exact h
  rw [two_mul, orderedProd_add, ← sq_le_one_iff₀ (norm_nonneg _)]
  exact (norm_trace_mul_sq_le _ _).trans (mul_le_one₀
    ((hle f (fun i hi => hf _ (by omega))).trans hM1) (gramTrace_nonneg _ 1)
    ((hle _ (fun i hi => hf _ (by omega))).trans hM1))

private theorem orderedProd_smul (f : ℕ → Matrix ι ι ℂ) (c : ℕ → ℝ) (N : ℕ) :
    orderedProd (fun k => (c k : ℂ) • f k) N = ((∏ k ∈ Finset.range N, c k : ℝ) : ℂ) • orderedProd f N := by
  induction N with
  | zero => simp [orderedProd]
  | succ N ih =>
    rw [orderedProd_succ, orderedProd_succ, ih, Finset.prod_range_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; rfl
private theorem norm_trace_orderedProd_le_holder {n : ℕ} (hn : 1 ≤ n) (f : ℕ → Matrix ι ι ℂ) : ‖Matrix.trace
    (orderedProd f (2 * n))‖ ≤ ∏ k ∈ Finset.range (2 * n), gramTrace (f k) n ^ (1 / ((2 * n : ℕ) : ℝ)) := by
  classical
  let c (k) := gramTrace (f k) n ^ (1 / ((2 * n : ℕ) : ℝ)); let g (k) := (((c k)⁻¹ : ℝ) : ℂ) • f k
  have hp (k) : c k ^ (2 * n) = gramTrace (f k) n := by
    unfold c; rw [one_div, Real.rpow_inv_natCast_pow (gramTrace_nonneg _ _) (by omega)]
  have hg1 (k) : gramTrace (g k) n ≤ 1 := by
    unfold g; rw [gramTrace_smul, inv_pow, hp]; exact inv_mul_le_one
  have hrec (k) : f k = (c k : ℂ) • g k := by
    by_cases h : c k = 0
    · have hf := eq_zero_of_gramTrace_eq_zero ((hp k).symm.trans (by rw [h, zero_pow (show 2 * n ≠ 0 by omega)]))
      simp [h, hf]
    · simp [g, smul_smul, h]
  let 𝒜 := g '' Set.Iio (2 * n) ∪ (fun k => (g k)ᴴ) '' Set.Iio (2 * n)
  have hfin : 𝒜.Finite := ((Set.finite_Iio _).image g).union ((Set.finite_Iio _).image fun k => (g k)ᴴ)
  have hadj : ∀ C ∈ 𝒜, Cᴴ ∈ 𝒜 := by
    rintro C (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl ⟨k, hk, (conjTranspose_conjTranspose _).symm⟩
  have h1 : ∀ C ∈ 𝒜, gramTrace C n ≤ 1 := by
    rintro C (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
    · exact hg1 k
    · exact (gramTrace_conjTranspose _ n).trans_le (hg1 k)
  have hmain := norm_trace_le_one_of_normalized hfin hadj hn h1 g (fun k hk => Or.inl ⟨k, hk, rfl⟩)
  have hP : 0 ≤ ∏ k ∈ Finset.range (2 * n), c k :=
    Finset.prod_nonneg fun k _ => Real.rpow_nonneg (gramTrace_nonneg _ _) _
  rw [orderedProd_congr (fun i _ => hrec i), orderedProd_smul, Matrix.trace_smul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hP]
  exact mul_le_of_le_one_right hP hmain
end Holder

section Kernels
open Filter Topology
variable {𝔸 : Type} [Countable 𝔸] [Nonempty 𝔸] [DecidableEq 𝔸]
private def restrictKernel (A : 𝔸 → 𝔸 → ℂ) (D : Finset 𝔸) : Matrix D D ℂ := fun a b => A a b
private theorem restrictKernel_adjointKernel (A : 𝔸 → 𝔸 → ℂ) (D : Finset 𝔸) :
    restrictKernel (adjointKernel A) D = (restrictKernel A D)ᴴ := by
  ext a b; simp [restrictKernel, adjointKernel, Matrix.conjTranspose_apply]
private theorem sum_piFinset_eq_trace_restrict (Bn : ℕ → 𝔸 → 𝔸 → ℂ) {m : ℕ} (hm : 1 ≤ m) (D : Finset 𝔸) :
    ∑ α ∈ Fintype.piFinset (fun _ : Fin m => D), cyclicTraceTerm (fun k : Fin m => Bn k) α =
      Matrix.trace (orderedProd (fun i => restrictKernel (Bn i) D) m) := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  rw [orderedProd, MatrixCycleExpansion.trace_list_prod_eq]; symm
  refine Finset.sum_bij (fun a _ k => ((a k : D) : 𝔸)) ?_ ?_ ?_ ?_
  · exact fun a _ => by simp [Fintype.mem_piFinset]
  · exact fun a _ b _ h => funext fun k => Subtype.ext (congrFun h k)
  · exact fun α hα => ⟨fun k => ⟨α k, Fintype.mem_piFinset.mp hα k⟩, Finset.mem_univ _, rfl⟩
  · exact fun a _ => rfl
private theorem tendsto_partial_cyclicTrace {m : ℕ} {B : Fin m → 𝔸 → 𝔸 → ℂ}
    {z : ℂ} (hB : HasSum (cyclicTraceTerm B) z) : Tendsto (fun D : Finset 𝔸 =>
    ∑ α ∈ Fintype.piFinset (fun _ : Fin m => D), cyclicTraceTerm B α) atTop (𝓝 z) := by
  rw [HasSum, SummationFilter.unconditional_filter] at hB
  refine hB.comp (f := fun D : Finset 𝔸 => Fintype.piFinset (fun _ : Fin m => D)) ?_
  refine tendsto_atTop.mpr fun S => ?_
  filter_upwards [eventually_ge_atTop (S.biUnion fun α => Finset.univ.image α)] with D hD
  intro α hα
  exact Fintype.mem_piFinset.mpr fun k => hD (Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)

private theorem sum_piFinset_alternating (A : 𝔸 → 𝔸 → ℂ) {n : ℕ} (hn : 1 ≤ n) (D : Finset 𝔸) :
    ∑ α ∈ Fintype.piFinset (fun _ : Fin (2 * n) => D), cyclicTraceTerm (alternatingKernels A (2 * n)) α =
      ((gramTrace (restrictKernel A D) n : ℝ) : ℂ) := by
  refine (sum_piFinset_eq_trace_restrict (fun i => if Even i then A else adjointKernel A)
    (by omega : 1 ≤ 2 * n) D).trans ?_
  rw [← trace_gram_pow, ← orderedProd_alternating]; congr 2; funext i
  simp only [apply_ite (fun B => restrictKernel B D), restrictKernel_adjointKernel]
private theorem alternating_limit {n : ℕ} (hn : 1 ≤ n) {A : 𝔸 → 𝔸 → ℂ} {z : ℂ}
    (hs : HasSum (cyclicTraceTerm (alternatingKernels A (2 * n))) z) :
    z = (‖z‖ : ℂ) ∧ Tendsto (fun D : Finset 𝔸 => gramTrace (restrictKernel A D) n) atTop (𝓝 z.re) := by
  have ht := tendsto_partial_cyclicTrace hs; simp_rw [sum_piFinset_alternating A hn] at ht
  have h := ht.norm; simp only [Complex.norm_real, Real.norm_of_nonneg (gramTrace_nonneg _ _)] at h
  have hz : z = (‖z‖ : ℂ) := tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp h)
  exact ⟨hz, by rwa [hz, Complex.ofReal_re]⟩
end Kernels

open Filter Topology in
theorem cyclicTraceProductBounds_holds : CyclicTraceProductBounds := fun 𝔸 _ _ m hm hEven => by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := even_iff_exists_two_mul.mp hEven; have hn : 1 ≤ n := by omega
  refine ⟨@fun A z hA => ?_, @fun B z w hs hw => ?_⟩
  · obtain ⟨hx, hxt⟩ := alternating_limit hn hA; refine ⟨hx, fun w hw => ?_, fun j hj w hw => ?_⟩
    · obtain ⟨hy, hyt⟩ := alternating_limit hn hw; apply Complex.ext
      · exact tendsto_nhds_unique hyt (hxt.congr fun D => by
          rw [restrictKernel_adjointKernel, gramTrace_conjTranspose _ n])
      · rw [hx, hy, Complex.ofReal_im, Complex.ofReal_im]
    · rw [show j * (2 * n) = 2 * (j * n) by ring] at hw
      obtain ⟨hy, hyt⟩ := alternating_limit (Nat.mul_pos hj hn) hw
      refine ⟨by rw [hy, Complex.ofReal_im], by rw [hy, Complex.ofReal_re]; exact norm_nonneg _, ?_⟩
      exact le_of_tendsto_of_tendsto' hyt (hxt.pow j) fun D => gramTrace_mul_le _ n j hj
  · have hR : Tendsto (fun D : Finset 𝔸 => ∏ k : Fin (2*n),
        gramTrace (restrictKernel (B k) D) n ^ (1 / ((2*n : ℕ) : ℝ))) atTop
        (𝓝 (∏ k, (w k).re ^ (1 / ((2*n : ℕ) : ℝ)))) :=
      tendsto_finsetProd _ fun k _ => (alternating_limit hn (hw k)).2.rpow_const (Or.inr (by positivity))
    refine le_of_tendsto_of_tendsto' (tendsto_partial_cyclicTrace hs).norm hR fun D => ?_
    let f (i : ℕ) := if h : i < 2 * n then B ⟨i, h⟩ else 0
    have hf (i : Fin (2*n)) : f i = B i := by simp [f]
    have hsum := sum_piFinset_eq_trace_restrict f (by omega : 1 ≤ 2 * n) D
    rw [show (fun i : Fin (2*n) => f i) = B from funext hf] at hsum
    have hbound := norm_trace_orderedProd_le_holder hn (fun i => restrictKernel (f i) D)
    rw [← Fin.prod_univ_eq_prod_range
      (fun i => gramTrace (restrictKernel (f i) D) n ^ (1 / ((2*n : ℕ) : ℝ))) (2*n)] at hbound
    simpa only [hsum, hf] using hbound
end YangMills.Construction.SquareSummable.CyclicTraceProducts
