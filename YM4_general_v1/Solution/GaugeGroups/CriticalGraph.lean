import Solution.GaugeGroups.SlopeWords  import Solution.GaugeGroups.Gradient
section  open scoped Kronecker Matrix RealInnerProductSpace  open Filter Topology  noncomputable section  namespace YangMills.GaugeGroups  namespace ColourJet  section PartialTrace  variable {ι I J K : Type*} [Fintype ι]
def partialTrace (M : Matrix (J × ι) (I × ι) ℝ) : Matrix J I ℝ := Matrix.of fun j i => ∑ a, M (j, a) (i, a)
theorem partialTrace_apply (M : Matrix (J × ι) (I × ι) ℝ) (j : J) (i : I) : partialTrace M j i = ∑ a, M (j, a) (i, a) := rfl
def partialTraceLinearMap : Matrix (J × ι) (I × ι) ℝ →ₗ[ℝ] Matrix J I ℝ where
  toFun := partialTrace
  map_add' M N := by ext j i; simp only [partialTrace_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' r M := by ext j i; simp only [partialTrace_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
theorem partialTraceLinearMap_apply (M : Matrix (J × ι) (I × ι) ℝ) : partialTraceLinearMap M = partialTrace M := rfl
theorem partialTrace_kronecker (P : Matrix J I ℝ) (Q : Matrix ι ι ℝ) : partialTrace (P ⊗ₖ Q) = Q.trace • P := by ext j i; rw [partialTrace_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [Matrix.kronecker_apply, Matrix.diag_apply, mul_comm]
theorem partialTrace_transpose (M : Matrix (J × ι) (I × ι) ℝ) : partialTrace Mᵀ = (partialTrace M)ᵀ := rfl
theorem partialTrace_submatrix {I' J' : Type*} (M : Matrix (J × ι) (I × ι) ℝ) (e : J' → J) (f : I' → I) : partialTrace (M.submatrix (Prod.map e id) (Prod.map f id)) = (partialTrace M).submatrix e f := rfl
theorem partialTrace_kronecker_one_mul [Fintype J] [DecidableEq ι] (P : Matrix K J ℝ) (M : Matrix (J × ι) (I × ι) ℝ) : partialTrace ((P ⊗ₖ (1 : Matrix ι ι ℝ)) * M) = P * partialTrace M := by ext k i; simp only [partialTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]; exact Finset.sum_comm
theorem partialTrace_mul_kronecker_one [Fintype I] [DecidableEq ι] (M : Matrix (J × ι) (I × ι) ℝ) (P : Matrix I K ℝ) : partialTrace (M * (P ⊗ₖ (1 : Matrix ι ι ℝ))) = partialTrace M * P := by ext j k; simp only [partialTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]; exact Finset.sum_comm
theorem trace_eq_trace_partialTrace [Fintype I] (M : Matrix (I × ι) (I × ι) ℝ) : M.trace = (partialTrace M).trace := by simp only [Matrix.trace, Matrix.diag_apply, partialTrace_apply, Fintype.sum_prod_type]
def tracelessSpan (J' I' ι' : Type*) [Fintype ι'] : Submodule ℝ (Matrix (J' × ι') (I' × ι') ℝ) := Submodule.span ℝ {M | ∃ (P : Matrix J' I' ℝ) (Q : Matrix ι' ι' ℝ), Q.trace = 0 ∧ M = P ⊗ₖ Q}
theorem kronecker_mem_tracelessSpan (P : Matrix J I ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.trace = 0) : P ⊗ₖ Q ∈ tracelessSpan J I ι := Submodule.subset_span ⟨P, Q, hQ, rfl⟩
theorem mem_tracelessSpan_iff [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {M : Matrix (J × ι) (I × ι) ℝ} : M ∈ tracelessSpan J I ι ↔ partialTrace M = 0 := by
  constructor <;> intro hM
  · suffices hle : tracelessSpan J I ι ≤ LinearMap.ker (partialTraceLinearMap (ι := ι) (J := J) (I := I)) from hle hM
    exact Submodule.span_le.mpr (by rintro _ ⟨P, Q, hQ, rfl⟩; simp only [SetLike.mem_coe, LinearMap.mem_ker, partialTraceLinearMap_apply, partialTrace_kronecker, hQ, zero_smul])
  · rw [(show M = ∑ j, ∑ i, (Matrix.of fun j' i' => if j' = j ∧ i' = i then (1 : ℝ) else 0) ⊗ₖ
        (Matrix.of fun a b => M (j, a) (i, b)) by
      ext ⟨j, a⟩ ⟨i, b⟩; simp [Matrix.sum_apply, ite_and])]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => kronecker_mem_tracelessSpan _ ?_; have h := congrFun (congrFun hM j) i; rw [partialTrace_apply] at h; simpa [Matrix.trace] using h
section Closure  variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq ι]
theorem kronecker_one_mul_mem {M : Matrix (J × ι) (I × ι) ℝ} (hM : M ∈ tracelessSpan J I ι) (P : Matrix K J ℝ) : (P ⊗ₖ (1 : Matrix ι ι ℝ)) * M ∈ tracelessSpan K I ι := by rw [mem_tracelessSpan_iff] at hM ⊢; rw [partialTrace_kronecker_one_mul, hM, Matrix.mul_zero]
theorem mul_kronecker_one_mem {M : Matrix (J × ι) (I × ι) ℝ} (hM : M ∈ tracelessSpan J I ι) (P : Matrix I K ℝ) : M * (P ⊗ₖ (1 : Matrix ι ι ℝ)) ∈ tracelessSpan J K ι := by rw [mem_tracelessSpan_iff] at hM ⊢; rw [partialTrace_mul_kronecker_one, hM, Matrix.zero_mul]
omit [DecidableEq ι] in
theorem transpose_mem {M : Matrix (J × ι) (I × ι) ℝ} (hM : M ∈ tracelessSpan J I ι) : Mᵀ ∈ tracelessSpan I J ι := by rw [mem_tracelessSpan_iff] at hM ⊢; rw [partialTrace_transpose, hM, Matrix.transpose_zero]
omit [DecidableEq ι] in
theorem submatrix_mem {I' J' : Type*} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J'] {M : Matrix (J × ι) (I × ι) ℝ} (hM : M ∈ tracelessSpan J I ι) (e : J' → J) (f : I' → I) : M.submatrix (Prod.map e id) (Prod.map f id) ∈ tracelessSpan J' I' ι := by rw [mem_tracelessSpan_iff] at hM ⊢; rw [partialTrace_submatrix, hM]; rfl
theorem trace_kronecker_one_mul_eq_zero {M : Matrix (I × ι) (I × ι) ℝ} (hM : M ∈ tracelessSpan I I ι) (P : Matrix I I ℝ) : ((P ⊗ₖ (1 : Matrix ι ι ℝ)) * M).trace = 0 := by rw [mem_tracelessSpan_iff] at hM; rw [trace_eq_trace_partialTrace, partialTrace_kronecker_one_mul, hM, Matrix.mul_zero, Matrix.trace_zero]
end Closure
omit [Fintype ι]
theorem neg_kronecker_eq (P : Matrix J I ℝ) (Q : Matrix ι ι ℝ) : (-P) ⊗ₖ Q = -(P ⊗ₖ Q) := by ext ⟨j, a⟩ ⟨i, b⟩; simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]
theorem kronecker_neg_eq (P : Matrix J I ℝ) (Q : Matrix ι ι ℝ) : P ⊗ₖ (-Q) = (-P) ⊗ₖ Q := by ext ⟨j, a⟩ ⟨i, b⟩; simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul, mul_neg]
end PartialTrace  variable {l m n : Type*}
def matrixDeriv (F : ℝ → Matrix m n ℝ) (s : ℝ) : Matrix m n ℝ := Matrix.of fun i j => deriv (fun t => F t i j) s
def HasMatrixDerivAt (F : ℝ → Matrix m n ℝ) (F' : Matrix m n ℝ) (s : ℝ) : Prop := ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) s
theorem hasMatrixDerivAt_const (M : Matrix m n ℝ) (s : ℝ) : HasMatrixDerivAt (fun _ => M) 0 s := fun i j => hasDerivAt_const s (M i j)
namespace HasMatrixDerivAt  variable {F G : ℝ → Matrix m n ℝ} {F' G' : Matrix m n ℝ} {s : ℝ}
theorem matrixDeriv_eq (h : HasMatrixDerivAt F F' s) : matrixDeriv F s = F' := by ext i j; exact (h i j).deriv
theorem add (hF : HasMatrixDerivAt F F' s) (hG : HasMatrixDerivAt G G' s) : HasMatrixDerivAt (fun t => F t + G t) (F' + G') s := fun i j => (hF i j).add (hG i j)
theorem neg (hF : HasMatrixDerivAt F F' s) : HasMatrixDerivAt (fun t => -F t) (-F') s := fun i j => (hF i j).neg
theorem const_smul (r : ℝ) (hF : HasMatrixDerivAt F F' s) : HasMatrixDerivAt (fun t => r • F t) (r • F') s := fun i j => (hF i j).const_mul r
theorem congr_of_eventuallyEq (hF : HasMatrixDerivAt F F' s) (h : G =ᶠ[𝓝 s] F) : HasMatrixDerivAt G F' s := fun i j => (hF i j).congr_of_eventuallyEq (h.mono fun _ ht => congrFun (congrFun ht i) j)
theorem mul [Fintype m] {F : ℝ → Matrix l m ℝ} {G : ℝ → Matrix m n ℝ} {F' : Matrix l m ℝ} {G' : Matrix m n ℝ} (hF : HasMatrixDerivAt F F' s) (hG : HasMatrixDerivAt G G' s) : HasMatrixDerivAt (fun t => F t * G t) (F' * G s + F s * G') s := fun i k => by have e : (F' * G s + F s * G') i k = ∑ j, (F' i j * G s j k + F s i j * G' j k) := (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]); rw [e]; exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hF i j).mul (hG j k))
theorem trace [Fintype m] {F : ℝ → Matrix m m ℝ} {F' : Matrix m m ℝ} (hF : HasMatrixDerivAt F F' s) : HasDerivAt (fun t => (F t).trace) F'.trace s := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hF i i
end HasMatrixDerivAt
theorem eventually_hasMatrixDerivAt [Finite m] [Finite n] {F : ℝ → Matrix m n ℝ} (hF : ∀ i j, ContDiffAt ℝ 2 (fun s => F s i j) 0) : ∀ᶠ s in 𝓝 0, HasMatrixDerivAt F (matrixDeriv F s) s := by unfold HasMatrixDerivAt; exact eventually_all.2 fun i => eventually_all.2 fun j => ((hF i j).eventually (by simp)).mono fun s hs => (hs.differentiableAt (by simp)).hasDerivAt
theorem hasMatrixDerivAt_matrixDeriv {F : ℝ → Matrix m n ℝ} (hF : ∀ i j, ContDiffAt ℝ 2 (fun s => F s i j) 0) : HasMatrixDerivAt (matrixDeriv F) (matrixDeriv (matrixDeriv F) 0) 0 := fun i j => by have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun t => F t i j)) 0 := (hF i j).fderiv_right (le_of_eq one_add_one_eq_two); exact ((show ContDiffAt ℝ 1 (fun t => fderiv ℝ (fun u => F u i j) t 1) 0 from h1.clm_apply contDiffAt_const).differentiableAt (by simp)).hasDerivAt
theorem contDiffAt_det [Fintype m] [DecidableEq m] {F : ℝ → Matrix m m ℝ} {k : WithTop ℕ∞} {x : ℝ} (hF : ∀ i j, ContDiffAt ℝ k (fun s => F s i j) x) : ContDiffAt ℝ k (fun s => (F s).det) x := by simp only [Matrix.det_apply']; exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hF (σ i) i)
theorem contDiffAt_inv [Fintype m] [DecidableEq m] {F : ℝ → Matrix m m ℝ} (hF : ∀ i j, ContDiffAt ℝ 2 (fun s => F s i j) 0) (h0 : (F 0).det ≠ 0) : ∀ i j, ContDiffAt ℝ 2 (fun s => (F s)⁻¹ i j) 0 := fun i j => by
  have hdet := contDiffAt_det hF; have hadj : ContDiffAt ℝ 2 (fun s => (F s).adjugate i j) 0 := by simp only [Matrix.adjugate_apply]; refine contDiffAt_det fun p q => ?_; open Classical in exact if hp : p = j then (by subst hp; simp only [Matrix.updateRow_self]; exact contDiffAt_const) else (by simp only [Matrix.updateRow_ne hp]; exact hF p q)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]; exact (hdet.inv h0).mul hadj
theorem hasDerivAt_det [Fintype m] [DecidableEq m] {F : ℝ → Matrix m m ℝ} {F' : Matrix m m ℝ} {s : ℝ} (hF : HasMatrixDerivAt F F' s) : HasDerivAt (fun t => (F t).det) ((F s).adjugate * F').trace s := by
  have hσ : ∀ σ : Equiv.Perm m, HasDerivAt (fun t => ∏ i, F t (σ i) i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, F s (σ j) j) * F' (σ i) i) s := fun σ => by
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i t => F t (σ i) i) (f' := fun i => F' (σ i) i) (x := s)
      fun i _ => hF (σ i) i
  have hfun : (fun t => (F t).det) = fun t => ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, F t (σ i) i := (by funext t; exact Matrix.det_apply' (F t)); have key : ∀ i, ((F s).adjugate * F') i i = ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ j ∈ Finset.univ.erase i, F s (σ j) j) * F' (σ i) i) := fun i => by rw [(show ((F s).adjugate * F') i i = Matrix.cramer (F s) (fun k => F' k i) i by rw [Matrix.cramer_eq_adjugate_mulVec]; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]), Matrix.cramer_apply, Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1; rw [← Finset.mul_prod_erase Finset.univ (fun j => (F s).updateCol i (fun k => F' k i) (σ j) j) (Finset.mem_univ i), Matrix.updateCol_self, mul_comm]; congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]; refine (HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => (hσ σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv ?_; symm; simp only [Matrix.trace, Matrix.diag_apply, key]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
theorem hasDerivAt_logDet [Fintype m] [DecidableEq m] {F : ℝ → Matrix m m ℝ} {F' : Matrix m m ℝ} {s : ℝ} (hF : HasMatrixDerivAt F F' s) (hs : (F s).det ≠ 0) : HasDerivAt (fun t => Real.log (F t).det) ((F s)⁻¹ * F').trace s := by
  convert (hasDerivAt_det hF).log hs using 1; rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
structure HasTwoJet (F : ℝ → Matrix m n ℝ) (M₀ M₁ M₂ : Matrix m n ℝ) : Prop where
  contDiffAt : ∀ i j, ContDiffAt ℝ 2 (fun s => F s i j) 0
  apply_zero : F 0 = M₀
  matrixDeriv_zero : matrixDeriv F 0 = M₁
  secondDeriv_zero : matrixDeriv (matrixDeriv F) 0 = M₂
namespace HasTwoJet  variable [Fintype l] [Fintype m] [Fintype n] {F G : ℝ → Matrix m n ℝ} {M₀ M₁ M₂ N₀ N₁ N₂ : Matrix m n ℝ}
theorem hasMatrixDerivAt (h : HasTwoJet F M₀ M₁ M₂) : HasMatrixDerivAt F M₁ 0 := by rw [← h.matrixDeriv_zero]; exact (eventually_hasMatrixDerivAt h.contDiffAt).self_of_nhds
omit [Fintype m] [Fintype n] in
theorem hasMatrixDerivAt_second (h : HasTwoJet F M₀ M₁ M₂) : HasMatrixDerivAt (matrixDeriv F) M₂ 0 := by rw [← h.secondDeriv_zero]; exact ColourJet.hasMatrixDerivAt_matrixDeriv h.contDiffAt
omit [Fintype m] [Fintype n] in
theorem congr (h : HasTwoJet F M₀ M₁ M₂) (hG : G =ᶠ[𝓝 0] F) : HasTwoJet G M₀ M₁ M₂ := by
  have hC : ∀ i j, ContDiffAt ℝ 2 (fun s => G s i j) 0 := fun i j => (h.contDiffAt i j).congr_of_eventuallyEq (hG.mono fun _ hs => congrFun (congrFun hs i) j); have h1 : matrixDeriv G =ᶠ[𝓝 0] matrixDeriv F := (Filter.Eventually.eventually_nhds hG).mono fun s hs => by ext i j; exact Filter.EventuallyEq.deriv_eq (hs.mono fun t ht => congrFun (congrFun ht i) j)
  have h2 : matrixDeriv (matrixDeriv G) 0 = matrixDeriv (matrixDeriv F) 0 := (by ext i j; exact Filter.EventuallyEq.deriv_eq (h1.mono fun t ht => congrFun (congrFun ht i) j)); refine ⟨hC, by rw [hG.self_of_nhds]; exact h.apply_zero, ?_, ?_⟩
  · { rw [h1.self_of_nhds]; exact h.matrixDeriv_zero }; · { rw [h2]; exact h.secondDeriv_zero }
omit [Fintype m] [Fintype n] in
theorem const (M : Matrix m n ℝ) : HasTwoJet (fun _ => M) M 0 0 := by have h : matrixDeriv (fun _ : ℝ => M) = fun _ => 0 := funext fun s => (hasMatrixDerivAt_const M s).matrixDeriv_eq; refine ⟨fun i j => contDiffAt_const, rfl, by rw [h], ?_⟩; rw [h]; exact (hasMatrixDerivAt_const (0 : Matrix m n ℝ) 0).matrixDeriv_eq
theorem mul {F : ℝ → Matrix l m ℝ} {G : ℝ → Matrix m n ℝ} {M₀ M₁ M₂ : Matrix l m ℝ} {N₀ N₁ N₂ : Matrix m n ℝ} (hF : HasTwoJet F M₀ M₁ M₂) (hG : HasTwoJet G N₀ N₁ N₂) : HasTwoJet (fun s => F s * G s) (M₀ * N₀) (M₁ * N₀ + M₀ * N₁) (M₂ * N₀ + (2 : ℝ) • (M₁ * N₁) + M₀ * N₂) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasMatrixDerivAt (fun s => F s * G s)
      (matrixDeriv F s * G s + F s * matrixDeriv G s) s := (eventually_hasMatrixDerivAt hF.contDiffAt).mp ((eventually_hasMatrixDerivAt hG.contDiffAt).mono fun s hGs hFs => hFs.mul hGs)
  have heq : matrixDeriv (fun s => F s * G s) =ᶠ[𝓝 0]
      fun s => matrixDeriv F s * G s + F s * matrixDeriv G s := hev.mono fun s hs => hs.matrixDeriv_eq
  have h0 : HasMatrixDerivAt (fun s => F s * G s) (matrixDeriv F 0 * G 0 + F 0 * matrixDeriv G 0) 0 := hev.self_of_nhds; have h2 : HasMatrixDerivAt (fun s => matrixDeriv F s * G s + F s * matrixDeriv G s) (M₂ * G 0 + matrixDeriv F 0 * N₁ + (M₁ * matrixDeriv G 0 + F 0 * N₂)) 0 := (hF.hasMatrixDerivAt_second.mul hG.hasMatrixDerivAt).add (hF.hasMatrixDerivAt.mul hG.hasMatrixDerivAt_second)
  refine ⟨(show ∀ i k, ContDiffAt ℝ 2 (fun s => (F s * G s) i k) 0 from fun i k => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (hF.contDiffAt i j).mul (hG.contDiffAt j k)), ?_, ?_, ?_⟩
  · { rw [hF.apply_zero, hG.apply_zero] }; · { rw [h0.matrixDeriv_eq, hF.matrixDeriv_zero, hG.matrixDeriv_zero, hF.apply_zero, hG.apply_zero] }; · { rw [(h2.congr_of_eventuallyEq heq).matrixDeriv_eq, hF.matrixDeriv_zero, hG.matrixDeriv_zero, hF.apply_zero, hG.apply_zero, two_smul]; abel }
theorem inv [DecidableEq m] {F : ℝ → Matrix m m ℝ} {M₀ M₁ M₂ : Matrix m m ℝ} (hF : HasTwoJet F M₀ M₁ M₂) (h0 : IsUnit M₀.det) : HasTwoJet (fun s => (F s)⁻¹) M₀⁻¹ (-(M₀⁻¹ * M₁ * M₀⁻¹)) (-(M₀⁻¹ * M₂ * M₀⁻¹) + (2 : ℝ) • (M₀⁻¹ * M₁ * M₀⁻¹ * M₁ * M₀⁻¹)) := by
  have hdet0 : (F 0).det ≠ 0 := (by rw [hF.apply_zero]; exact h0.ne_zero); obtain ⟨X₁, hX₁d⟩ : ∃ X, matrixDeriv (fun s => (F s)⁻¹) 0 = X := ⟨_, rfl⟩; obtain ⟨X₂, hX₂d⟩ : ∃ X, matrixDeriv (matrixDeriv fun s => (F s)⁻¹) 0 = X := ⟨_, rfl⟩
  have hI : HasTwoJet (fun s => (F s)⁻¹) M₀⁻¹ X₁ X₂ := ⟨contDiffAt_inv hF.contDiffAt hdet0, by
      show (F 0)⁻¹ = M₀⁻¹
      rw [hF.apply_zero], hX₁d, hX₂d⟩
  have hP := hF.mul hI
  have hC := (HasTwoJet.const (1 : Matrix m m ℝ)).congr (show (fun s => F s * (F s)⁻¹) =ᶠ[𝓝 0] fun _ => (1 : Matrix m m ℝ) by
    have hc : ContinuousAt (fun s => (F s).det) 0 := (contDiffAt_det hF.contDiffAt).continuousAt
    exact (hc.eventually_ne hdet0).mono fun s hs => Matrix.mul_nonsing_inv (F s) (isUnit_iff_ne_zero.mpr hs))
  have e2 : M₂ * M₀⁻¹ + (2 : ℝ) • (M₁ * X₁) + M₀ * X₂ = 0 := hP.secondDeriv_zero.symm.trans hC.secondDeriv_zero; have hX₁ : X₁ = -(M₀⁻¹ * M₁ * M₀⁻¹) := by have h : M₀ * X₁ = -(M₁ * M₀⁻¹) := eq_neg_of_add_eq_zero_right (show M₁ * M₀⁻¹ + M₀ * X₁ = 0 from hP.matrixDeriv_zero.symm.trans hC.matrixDeriv_zero); exact Eq.trans (b := M₀⁻¹ * (M₀ * X₁)) ((Matrix.nonsing_inv_mul_cancel_left (A := M₀) X₁ h0).symm) (by rw [h]; simp only [Matrix.mul_neg, Matrix.mul_assoc])
  suffices hX₂ : X₂ = -(M₀⁻¹ * M₂ * M₀⁻¹) + (2 : ℝ) • (M₀⁻¹ * M₁ * M₀⁻¹ * M₁ * M₀⁻¹) by rw [hX₁, hX₂] at hI; exact hI
  have h : M₀ * X₂ = -(M₂ * M₀⁻¹ + (2 : ℝ) • (M₁ * X₁)) := eq_neg_of_add_eq_zero_right e2
  exact Eq.trans (b := M₀⁻¹ * (M₀ * X₂)) ((Matrix.nonsing_inv_mul_cancel_left (A := M₀) X₂ h0).symm) (by rw [h, hX₁]; simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, neg_add, smul_neg, neg_neg])
end HasTwoJet  end ColourJet  open ColourJet  variable {ι : Type*} [Fintype ι] [DecidableEq ι]
structure HasColourJet {J I : Type*} (A T : Matrix ι ι ℝ) (F : ℝ → Matrix (J × ι) (I × ι) ℝ) (c : Coefficients J I) : Prop where
  contDiffAt : ∀ p q, ContDiffAt ℝ 2 (fun s => F s p q) 0
  apply_zero : F 0 = c.constant ⊗ₖ (1 : Matrix ι ι ℝ)
  matrixDeriv_zero : matrixDeriv F 0 = c.linear ⊗ₖ A
  secondDeriv_sub_mem : matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T) ∈ tracelessSpan J I ι
namespace HasColourJet  variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] {A T : Matrix ι ι ℝ}
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem hasTwoJet {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} (h : HasColourJet A T F c) : HasTwoJet F (c.constant ⊗ₖ (1 : Matrix ι ι ℝ)) (c.linear ⊗ₖ A) (matrixDeriv (matrixDeriv F) 0) := ⟨h.contDiffAt, h.apply_zero, h.matrixDeriv_zero, rfl⟩
theorem det_apply_zero_pos {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : 0 < c.constant.det) : 0 < (F 0).det := by rw [hF.apply_zero, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]; exact pow_pos hc _
theorem contDiffAt_logDet {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : 0 < c.constant.det) : ContDiffAt ℝ 2 (fun s => Real.log (F s).det) 0 := (contDiffAt_det hF.contDiffAt).log (hF.det_apply_zero_pos hc).ne'
theorem hasDerivAt_logDet {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : 0 < c.constant.det) : HasDerivAt (fun s => Real.log (F s).det) ((c.constant⁻¹ * c.linear).trace * A.trace) 0 := by have h := ColourJet.hasDerivAt_logDet hF.hasTwoJet.hasMatrixDerivAt (hF.det_apply_zero_pos hc).ne'; rwa [hF.apply_zero, Matrix.inv_kronecker, inv_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker] at h
theorem deriv_logDet_eq_zero {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : 0 < c.constant.det) (hA : A.trace = 0) : deriv (fun s => Real.log (F s).det) 0 = 0 := by rw [(hF.hasDerivAt_logDet hc).deriv, hA, mul_zero]
theorem secondDeriv_logDet {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : 0 < c.constant.det) : deriv (deriv fun s => Real.log (F s).det) 0 = ((c.constant⁻¹ * c.quadratic).trace - (c.constant⁻¹ * c.linear * c.constant⁻¹ * c.linear).trace) * (A * A).trace + (c.constant⁻¹ * c.representation).trace * T.trace := by
  obtain ⟨hJ, hdet⟩ := hF.hasTwoJet, (hF.det_apply_zero_pos hc).ne'; have hM : IsUnit (c.constant ⊗ₖ (1 : Matrix ι ι ℝ)).det := (by rw [← hF.apply_zero]; exact isUnit_iff_ne_zero.mpr hdet); have hinv : (c.constant ⊗ₖ (1 : Matrix ι ι ℝ))⁻¹ = c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ) := (by rw [Matrix.inv_kronecker, inv_one]); have hcont : ContinuousAt (fun s => (F s).det) 0 := (contDiffAt_det hF.contDiffAt).continuousAt; have hZ := trace_kronecker_one_mul_eq_zero hF.secondDeriv_sub_mem c.constant⁻¹; rw [(show deriv (fun s => Real.log (F s).det) =ᶠ[𝓝 0] fun s => ((F s)⁻¹ * matrixDeriv F s).trace from ((eventually_hasMatrixDerivAt hF.contDiffAt).and (hcont.eventually_ne hdet)).mono fun s hs => (ColourJet.hasDerivAt_logDet hs.1 hs.2).deriv).deriv_eq]; refine (((hJ.inv hM).hasMatrixDerivAt.mul hJ.hasMatrixDerivAt_second).trace).deriv.trans ?_; simp only [hF.apply_zero, hF.matrixDeriv_zero, hinv]
  rw [(show -((c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (c.linear ⊗ₖ A) * (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ))) * (c.linear ⊗ₖ A) + (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * matrixDeriv (matrixDeriv F) 0 = (-(c.constant⁻¹ * c.linear * c.constant⁻¹ * c.linear)) ⊗ₖ (A * A) + (c.constant⁻¹ * c.quadratic) ⊗ₖ (A * A) + (c.constant⁻¹ * c.representation) ⊗ₖ T + (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T)) by
    rw [Matrix.mul_sub]; simp only [Matrix.neg_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, neg_kronecker_eq]
    abel), Matrix.trace_add, hZ, add_zero, Matrix.trace_add, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_neg]
  ring
theorem secondDeriv_logDet_of_posDef {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : c.constant.PosDef) : deriv (deriv fun s => Real.log (F s).det) 0 = ((c.constant⁻¹ * c.quadratic).trace - (c.constant⁻¹ * c.linear * c.constant⁻¹ * c.linear).trace) * (A * A).trace + (c.constant⁻¹ * c.representation).trace * T.trace := hF.secondDeriv_logDet hc.det_pos
end HasColourJet  end YangMills.GaugeGroups  end  end  section  open scoped Kronecker Matrix  open Filter Topology  namespace YangMills.GaugeGroups.ColourJet.HasTwoJet  variable {m n : Type*} [Fintype m] [Fintype n] {F G : ℝ → Matrix m n ℝ} {M₀ M₁ M₂ N₀ N₁ N₂ : Matrix m n ℝ}
theorem add (hF : HasTwoJet F M₀ M₁ M₂) (hG : HasTwoJet G N₀ N₁ N₂) : HasTwoJet (fun s => F s + G s) (M₀ + N₀) (M₁ + N₁) (M₂ + N₂) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasMatrixDerivAt (fun s => F s + G s)
      (matrixDeriv F s + matrixDeriv G s) s := (eventually_hasMatrixDerivAt hF.contDiffAt).mp ((eventually_hasMatrixDerivAt hG.contDiffAt).mono fun s hGs hFs => hFs.add hGs)
  have heq : matrixDeriv (fun s => F s + G s) =ᶠ[𝓝 0]
      fun s => matrixDeriv F s + matrixDeriv G s := hev.mono fun s hs => hs.matrixDeriv_eq
  have h0 : HasMatrixDerivAt (fun s => F s + G s) (matrixDeriv F 0 + matrixDeriv G 0) 0 := hev.self_of_nhds; refine ⟨fun i j => (hF.contDiffAt i j).add (hG.contDiffAt i j), by rw [hF.apply_zero, hG.apply_zero], ?_, ?_⟩
  · { rw [h0.matrixDeriv_eq, hF.matrixDeriv_zero, hG.matrixDeriv_zero] }; · { exact ((hF.hasMatrixDerivAt_second.add hG.hasMatrixDerivAt_second).congr_of_eventuallyEq heq).matrixDeriv_eq }
theorem neg (hF : HasTwoJet F M₀ M₁ M₂) : HasTwoJet (fun s => -F s) (-M₀) (-M₁) (-M₂) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasMatrixDerivAt (fun s => -F s) (-matrixDeriv F s) s := (eventually_hasMatrixDerivAt hF.contDiffAt).mono fun s hFs => hFs.neg
  have heq : matrixDeriv (fun s => -F s) =ᶠ[𝓝 0] fun s => -matrixDeriv F s := hev.mono fun s hs => hs.matrixDeriv_eq; have h0 : HasMatrixDerivAt (fun s => -F s) (-matrixDeriv F 0) 0 := hev.self_of_nhds; refine ⟨fun i j => (hF.contDiffAt i j).neg, by rw [hF.apply_zero], ?_, ?_⟩
  · { rw [h0.matrixDeriv_eq, hF.matrixDeriv_zero] }; · { exact (hF.hasMatrixDerivAt_second.neg.congr_of_eventuallyEq heq).matrixDeriv_eq }
theorem const_smul (r : ℝ) (hF : HasTwoJet F M₀ M₁ M₂) : HasTwoJet (fun s => r • F s) (r • M₀) (r • M₁) (r • M₂) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), HasMatrixDerivAt (fun s => r • F s) (r • matrixDeriv F s) s := (eventually_hasMatrixDerivAt hF.contDiffAt).mono fun s hFs => hFs.const_smul r
  have heq : matrixDeriv (fun s => r • F s) =ᶠ[𝓝 0] fun s => r • matrixDeriv F s := hev.mono fun s hs => hs.matrixDeriv_eq; have h0 : HasMatrixDerivAt (fun s => r • F s) (r • matrixDeriv F 0) 0 := hev.self_of_nhds; refine ⟨fun i j => contDiffAt_const.mul (hF.contDiffAt i j), by rw [hF.apply_zero], ?_, ?_⟩
  · { rw [h0.matrixDeriv_eq, hF.matrixDeriv_zero] }; · { exact ((hF.hasMatrixDerivAt_second.const_smul r).congr_of_eventuallyEq heq).matrixDeriv_eq }
omit [Fintype m] [Fintype n]
theorem transpose (hF : HasTwoJet F M₀ M₁ M₂) : HasTwoJet (fun s => (F s)ᵀ) M₀ᵀ M₁ᵀ M₂ᵀ := by have e1 : matrixDeriv (fun s => (F s)ᵀ) = fun s => (matrixDeriv F s)ᵀ := funext fun _ => Matrix.ext fun _ _ => rfl; have e2 : matrixDeriv (fun s => (matrixDeriv F s)ᵀ) = fun s => (matrixDeriv (matrixDeriv F) s)ᵀ := funext fun _ => Matrix.ext fun _ _ => rfl; refine ⟨fun i j => hF.contDiffAt j i, by rw [hF.apply_zero], ?_, ?_⟩; · { rw [e1]; exact congrArg Matrix.transpose hF.matrixDeriv_zero }; · { rw [e1, e2]; exact congrArg Matrix.transpose hF.secondDeriv_zero }
theorem submatrix {m' n' : Type*} (hF : HasTwoJet F M₀ M₁ M₂) (e : m' → m) (f : n' → n) : HasTwoJet (fun s => (F s).submatrix e f) (M₀.submatrix e f) (M₁.submatrix e f) (M₂.submatrix e f) := by have e1 : matrixDeriv (fun s => (F s).submatrix e f) = fun s => (matrixDeriv F s).submatrix e f := funext fun _ => Matrix.ext fun _ _ => rfl; have e2 : matrixDeriv (fun s => (matrixDeriv F s).submatrix e f) = fun s => (matrixDeriv (matrixDeriv F) s).submatrix e f := funext fun _ => Matrix.ext fun _ _ => rfl; refine ⟨fun i j => hF.contDiffAt (e i) (f j), by rw [hF.apply_zero], ?_, ?_⟩; · { rw [e1]; exact congrArg (fun M => Matrix.submatrix M e f) hF.matrixDeriv_zero }; · { rw [e1, e2]; exact congrArg (fun M => Matrix.submatrix M e f) hF.secondDeriv_zero }
end YangMills.GaugeGroups.ColourJet.HasTwoJet  namespace YangMills.GaugeGroups  open ColourJet  variable {ι : Type*} [Fintype ι] [DecidableEq ι]  namespace HasColourJet  variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] {A T : Matrix ι ι ℝ}
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem of_hasTwoJet {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} {M₀ M₁ M₂ : Matrix (J × ι) (I × ι) ℝ} (h : HasTwoJet F M₀ M₁ M₂) (h0 : M₀ = c.constant ⊗ₖ (1 : Matrix ι ι ℝ)) (h1 : M₁ = c.linear ⊗ₖ A) (h2 : M₂ - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T) ∈ tracelessSpan J I ι) : HasColourJet A T F c := ⟨h.contDiffAt, h.apply_zero.trans h0, h.matrixDeriv_zero.trans h1, by
    rw [h.secondDeriv_zero]
    exact h2⟩
section
omit [DecidableEq I] [DecidableEq J]
theorem add {F G : ℝ → Matrix (J × ι) (I × ι) ℝ} {c d : Coefficients J I} (hF : HasColourJet A T F c) (hG : HasColourJet A T G d) : HasColourJet A T (fun s => F s + G s) (c + d) := by
  refine of_hasTwoJet (hF.hasTwoJet.add hG.hasTwoJet) (by rw [Coefficients.add_constant, Matrix.add_kronecker]) (by rw [Coefficients.add_linear, Matrix.add_kronecker]) ?_
  · rw [(show matrixDeriv (matrixDeriv F) 0 + matrixDeriv (matrixDeriv G) 0 - ((c + d).quadratic ⊗ₖ (A * A) + (c + d).representation ⊗ₖ T) = (matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T)) + (matrixDeriv (matrixDeriv G) 0 - (d.quadratic ⊗ₖ (A * A) + d.representation ⊗ₖ T)) by
      rw [Coefficients.add_quadratic, Coefficients.add_representation, Matrix.add_kronecker, Matrix.add_kronecker]
      abel)]; exact Submodule.add_mem _ hF.secondDeriv_sub_mem hG.secondDeriv_sub_mem
theorem neg {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} (hF : HasColourJet A T F c) : HasColourJet A T (fun s => -F s) (-c) := by
  refine of_hasTwoJet hF.hasTwoJet.neg (by rw [Coefficients.neg_constant, neg_kronecker_eq]) (by rw [Coefficients.neg_linear, neg_kronecker_eq]) ?_
  · suffices e : -matrixDeriv (matrixDeriv F) 0 - ((-c).quadratic ⊗ₖ (A * A) + (-c).representation ⊗ₖ T) = -(matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T)) by rw [e]; exact Submodule.neg_mem _ hF.secondDeriv_sub_mem
    rw [Coefficients.neg_quadratic, Coefficients.neg_representation, neg_kronecker_eq, neg_kronecker_eq]; abel
theorem sub {F G : ℝ → Matrix (J × ι) (I × ι) ℝ} {c d : Coefficients J I} (hF : HasColourJet A T F c) (hG : HasColourJet A T G d) : HasColourJet A T (fun s => F s - G s) (c - d) := by
  have h := hF.add hG.neg
  suffices e2 : c + -d = c - d by rw [← (show (fun s => F s + -G s) = fun s => F s - G s from funext fun s => (sub_eq_add_neg _ _).symm), ← e2]; exact h
  ext1 <;> simp [sub_eq_add_neg]
theorem const_smul (r : ℝ) {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} (hF : HasColourJet A T F c) : HasColourJet A T (fun s => r • F s) (r • c) := by
  refine of_hasTwoJet (hF.hasTwoJet.const_smul r) (by rw [Coefficients.smul_constant, Matrix.smul_kronecker]) (by rw [Coefficients.smul_linear, Matrix.smul_kronecker]) ?_
  · suffices e : r • matrixDeriv (matrixDeriv F) 0 - ((r • c).quadratic ⊗ₖ (A * A) + (r • c).representation ⊗ₖ T) = r • (matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T)) by rw [e]; exact Submodule.smul_mem _ r hF.secondDeriv_sub_mem
    rw [Coefficients.smul_quadratic, Coefficients.smul_representation, Matrix.smul_kronecker, Matrix.smul_kronecker, smul_sub, smul_add]
end
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem const (P : Matrix J I ℝ) : HasColourJet A T (fun _ => P ⊗ₖ (1 : Matrix ι ι ℝ)) (Coefficients.const P) := by
  refine of_hasTwoJet (HasTwoJet.const _) rfl ((Matrix.zero_kronecker A).symm) ?_
  · show (0 : Matrix (J × ι) (I × ι) ℝ) - ((0 : Matrix J I ℝ) ⊗ₖ (A * A) + (0 : Matrix J I ℝ) ⊗ₖ T) ∈ tracelessSpan J I ι
    rw [Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, sub_zero]; exact Submodule.zero_mem _
theorem mul {F : ℝ → Matrix (K × ι) (J × ι) ℝ} {G : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients K J} {d : Coefficients J I} (hF : HasColourJet A T F c) (hG : HasColourJet A T G d) : HasColourJet A T (fun s => F s * G s) (c.mul d) := by
  refine of_hasTwoJet (hF.hasTwoJet.mul hG.hasTwoJet) (show _ = (c.constant * d.constant) ⊗ₖ (1 : Matrix ι ι ℝ) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]) (show _ = (c.linear * d.constant + c.constant * d.linear) ⊗ₖ A by simp only [Matrix.add_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]) ?_
  · rw [← (show (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T) * (d.constant ⊗ₖ (1 : Matrix ι ι ℝ)) + (2 : ℝ) • ((c.linear ⊗ₖ A) * (d.linear ⊗ₖ A)) + (c.constant ⊗ₖ (1 : Matrix ι ι ℝ)) * (d.quadratic ⊗ₖ (A * A) + d.representation ⊗ₖ T) = (c.mul d).quadratic ⊗ₖ (A * A) + (c.mul d).representation ⊗ₖ T by
      simp only [Coefficients.mul_quadratic, Coefficients.mul_representation, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_kronecker, Matrix.smul_kronecker]
      abel)]; convert (Submodule.add_mem _ (mul_kronecker_one_mem hF.secondDeriv_sub_mem d.constant) (kronecker_one_mul_mem hG.secondDeriv_sub_mem c.constant)) using 1
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
theorem transpose (hA : Aᵀ = -A) (hT : Tᵀ = T) {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} (hF : HasColourJet A T F c) : HasColourJet A T (fun s => (F s)ᵀ) c.transpose := by
  refine of_hasTwoJet hF.hasTwoJet.transpose (show _ = c.constantᵀ ⊗ₖ (1 : Matrix ι ι ℝ) by rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]) (show _ = (-c.linearᵀ) ⊗ₖ A by rw [← Matrix.kroneckerMap_transpose, hA, kronecker_neg_eq]) ?_
  · suffices e : (matrixDeriv (matrixDeriv F) 0)ᵀ - (c.transpose.quadratic ⊗ₖ (A * A) + c.transpose.representation ⊗ₖ T) = (matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T))ᵀ by rw [e]; exact transpose_mem hF.secondDeriv_sub_mem
    show _ - (c.quadraticᵀ ⊗ₖ (A * A) + c.representationᵀ ⊗ₖ T) = _
    rw [Matrix.transpose_sub, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_mul, hA, hT, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
theorem submatrix {I' J' : Type*} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J'] {F : ℝ → Matrix (J × ι) (I × ι) ℝ} {c : Coefficients J I} (hF : HasColourJet A T F c) (e : J' → J) (f : I' → I) : HasColourJet A T (fun s => (F s).submatrix (Prod.map e id) (Prod.map f id)) (c.submatrix e f) := by exact of_hasTwoJet (hF.hasTwoJet.submatrix _ _) (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl) (by rw [(show (matrixDeriv (matrixDeriv F) 0).submatrix (Prod.map e id) (Prod.map f id) - ((c.submatrix e f).quadratic ⊗ₖ (A * A) + (c.submatrix e f).representation ⊗ₖ T) = (matrixDeriv (matrixDeriv F) 0 - (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T)).submatrix (Prod.map e id) (Prod.map f id) from Matrix.ext fun _ _ => rfl)]; exact submatrix_mem hF.secondDeriv_sub_mem e f)
theorem inv {F : ℝ → Matrix (I × ι) (I × ι) ℝ} {c : Coefficients I I} (hF : HasColourJet A T F c) (hc : IsUnit c.constant.det) : HasColourJet A T (fun s => (F s)⁻¹) c.inv := by
  have hM : IsUnit (c.constant ⊗ₖ (1 : Matrix ι ι ℝ)).det := (by rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]; exact hc.pow _); have hinv : (c.constant ⊗ₖ (1 : Matrix ι ι ℝ))⁻¹ = c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ) := (by rw [Matrix.inv_kronecker, inv_one]); refine of_hasTwoJet (hF.hasTwoJet.inv hM) hinv (show _ = (-(c.constant⁻¹ * c.linear * c.constant⁻¹)) ⊗ₖ A by simp only [hinv, neg_kronecker_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]) ?_
  · rw [hinv, ← (show -((c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (c.quadratic ⊗ₖ (A * A) + c.representation ⊗ₖ T) * (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ))) + (2 : ℝ) • ((c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (c.linear ⊗ₖ A) * (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (c.linear ⊗ₖ A) * (c.constant⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ))) = c.inv.quadratic ⊗ₖ (A * A) + c.inv.representation ⊗ₖ T by
      simp only [Coefficients.inv_quadratic, Coefficients.inv_representation, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.add_kronecker, Matrix.smul_kronecker, neg_kronecker_eq, neg_add]
      abel)]; convert (neg_mem (mul_kronecker_one_mem (kronecker_one_mul_mem hF.secondDeriv_sub_mem c.constant⁻¹) c.constant⁻¹)) using 1
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
theorem schurComplement {F₁₁ : ℝ → Matrix (I × ι) (I × ι) ℝ} {F₁₂ : ℝ → Matrix (I × ι) (J × ι) ℝ} {F₂₁ : ℝ → Matrix (J × ι) (I × ι) ℝ} {F₂₂ : ℝ → Matrix (J × ι) (J × ι) ℝ} {a : Coefficients I I} {b : Coefficients I J} {c : Coefficients J I} {d : Coefficients J J} (h₁₁ : HasColourJet A T F₁₁ a) (h₁₂ : HasColourJet A T F₁₂ b) (h₂₁ : HasColourJet A T F₂₁ c) (h₂₂ : HasColourJet A T F₂₂ d) (hd : IsUnit d.constant.det) : HasColourJet A T (fun s => F₁₁ s - F₁₂ s * (F₂₂ s)⁻¹ * F₂₁ s) (Coefficients.schurComplement a b c d) := h₁₁.sub ((h₁₂.mul (h₂₂.inv hd)).mul h₂₁)
end HasColourJet  end YangMills.GaugeGroups  end  section  open scoped Matrix Topology  open Filter  noncomputable section  namespace YangMills.GaugeGroups  namespace LeastValue  section Apply  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem app_add (f g : E →L[ℝ] F) (x : E) : (f + g) x = f x + g x := rfl
theorem app_smul (r : ℝ) (f : E →L[ℝ] F) (x : E) : (r • f) x = r • f x := rfl
end Apply  variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
def secondPartialMatrix (f : (K → ℝ) → ℝ) (x : K → ℝ) : Matrix K K ℝ := fun k l => fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1)
def graphPoint (ζ : (J → ℝ) → I → ℝ) (σ : J → ℝ) : I ⊕ J → ℝ := Sum.elim (ζ σ) σ
def leftInclusion : (I → ℝ) →L[ℝ] (I ⊕ J → ℝ) := LinearMap.toContinuousLinearMap ((LinearEquiv.sumArrowLequivProdArrow I J ℝ ℝ).symm.toLinearMap.comp (LinearMap.inl ℝ (I → ℝ) (J → ℝ)))
def rightInclusion : (J → ℝ) →L[ℝ] (I ⊕ J → ℝ) := LinearMap.toContinuousLinearMap ((LinearEquiv.sumArrowLequivProdArrow I J ℝ ℝ).symm.toLinearMap.comp (LinearMap.inr ℝ (I → ℝ) (J → ℝ)))
theorem leftInclusion_apply (u : I → ℝ) : leftInclusion (J := J) u = Sum.elim u 0 := rfl
theorem rightInclusion_apply (v : J → ℝ) : rightInclusion (I := I) v = Sum.elim (0 : I → ℝ) v := rfl
theorem graphPoint_eq (ζ : (J → ℝ) → I → ℝ) (σ : J → ℝ) : graphPoint ζ σ = leftInclusion (ζ σ) + rightInclusion σ := by ext x; cases x <;> simp [graphPoint, leftInclusion_apply, rightInclusion_apply]
theorem hasFDerivAt_graphPoint {ζ : (J → ℝ) → I → ℝ} {ζ' : (J → ℝ) →L[ℝ] (I → ℝ)} {σ : J → ℝ} (h : HasFDerivAt ζ ζ' σ) : HasFDerivAt (graphPoint ζ) (leftInclusion.comp ζ' + rightInclusion) σ := by
  rw [(show graphPoint ζ = fun τ => leftInclusion (ζ τ) + rightInclusion τ from funext (graphPoint_eq ζ))]; exact (leftInclusion.hasFDerivAt.comp σ h).add rightInclusion.hasFDerivAt
theorem sum_smul_single_eq (x : K → ℝ) : x = ∑ k, x k • Pi.single k (1 : ℝ) := by ext l; simp [Finset.sum_apply, Pi.single_apply]
theorem apply_eq_sum (B : (K → ℝ) →L[ℝ] (K → ℝ) →L[ℝ] ℝ) (v w : K → ℝ) : B v w = ∑ k, v k * B (Pi.single k 1) w := by
  conv_lhs => rw [sum_smul_single_eq v]
  simp [map_sum, map_smul]
theorem sumElim_single_zero (i : I) : (Sum.elim (Pi.single i (1 : ℝ)) 0 : I ⊕ J → ℝ) = Pi.single (Sum.inl i) 1 := by ext x; cases x <;> simp [Pi.single_apply]
theorem sumElim_zero_single (j : J) : (Sum.elim 0 (Pi.single j (1 : ℝ)) : I ⊕ J → ℝ) = Pi.single (Sum.inr j) 1 := by ext x; cases x <;> simp [Pi.single_apply]
variable {f : (I ⊕ J → ℝ) → ℝ} {ζ : (J → ℝ) → I → ℝ} (hf : ContDiffAt ℝ 2 f (graphPoint ζ 0)) (hζ : ∀ᶠ σ in 𝓝 0, DifferentiableAt ℝ ζ σ) (hcrit : ∀ᶠ σ in 𝓝 0, ∀ u : I → ℝ, fderiv ℝ f (graphPoint ζ σ) (Sum.elim u 0) = 0)
    (hD : ((secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inl Sum.inl).det ≠ 0)
include hf hζ hcrit hD
/-- Differentiating stationarity gives the entire first block row. Its transpose determines the critical graph, and its product with the upper right block gives the Hessian correction. -/
private theorem graph_variation : let H := secondPartialMatrix f (graphPoint ζ 0)
    let Z : Matrix I J ℝ := fun i j => fderiv ℝ ζ 0 (Pi.single j 1) i; Z = -((H.submatrix Sum.inl Sum.inl)⁻¹ * H.submatrix Sum.inl Sum.inr) ∧ secondPartialMatrix (fun σ => f (graphPoint ζ σ)) 0 = H.submatrix Sum.inr Sum.inr - H.submatrix Sum.inr Sum.inl * (H.submatrix Sum.inl Sum.inl)⁻¹ * H.submatrix Sum.inl Sum.inr := by
  intro H Z; set x₀ := graphPoint ζ 0 with hx₀; have hsymm : IsSymmSndFDerivAt ℝ f x₀ := hf.isSymmSndFDerivAt (by simp); have hj0 : HasFDerivAt (graphPoint ζ) (leftInclusion.comp (fderiv ℝ ζ 0) + rightInclusion) 0 := hasFDerivAt_graphPoint (show DifferentiableAt ℝ ζ 0 from hζ.self_of_nhds).hasFDerivAt
  set Dj : (J → ℝ) →L[ℝ] (I ⊕ J → ℝ) := leftInclusion.comp (fderiv ℝ ζ 0) + rightInclusion
    with hDj
  have hΦ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀) x₀ := (by exact ((show ContDiffAt ℝ 1 (fderiv ℝ f) x₀ from hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt); set Φ' := fderiv ℝ (fderiv ℝ f) x₀ with hΦ'; have hΦj : HasFDerivAt (fun σ => fderiv ℝ f (graphPoint ζ σ)) (Φ'.comp Dj) 0 := hΦ.comp 0 hj0; have hcrit' : ∀ (k : J → ℝ) (u : I → ℝ), Φ' (Dj k) (leftInclusion (J := J) u) = 0 := fun k u => by have h1 : HasFDerivAt (fun σ => fderiv ℝ f (graphPoint ζ σ) (leftInclusion (J := J) u)) ((Φ'.comp Dj).flip (leftInclusion (J := J) u)) 0 := (by have h0 := hΦj.clm_apply (hasFDerivAt_const (leftInclusion (J := J) u) (0 : J → ℝ)); rw [ContinuousLinearMap.comp_zero, zero_add] at h0; exact h0); simpa using (congrArg (fun L : (J → ℝ) →L[ℝ] ℝ => L k) (h1.unique (show HasFDerivAt (fun σ => fderiv ℝ f (graphPoint ζ σ) (leftInclusion (J := J) u)) (0 : (J → ℝ) →L[ℝ] ℝ) 0 by apply (hasFDerivAt_const (0 : ℝ) (0 : J → ℝ)).congr_of_eventuallyEq; filter_upwards [hcrit] with σ hσ using hσ u)))
  have hexp : ∀ (j' : J) (w : I ⊕ J → ℝ), Φ' (Dj (Pi.single j' 1)) w = ∑ i', Z i' j' * Φ' (Pi.single (Sum.inl i') 1) w + Φ' (Pi.single (Sum.inr j') 1) w := by intro j' w; rw [apply_eq_sum, Fintype.sum_sum_type]; congr 1; · { simp [hDj, Z, leftInclusion_apply, rightInclusion_apply] }; · { simp [hDj, leftInclusion_apply, rightInclusion_apply, Pi.single_apply] }
  have hcritM : Zᵀ * H.submatrix Sum.inl Sum.inl = -H.submatrix Sum.inr Sum.inl := (by ext j i; have h := hcrit' (Pi.single j 1) (Pi.single i 1); rw [leftInclusion_apply,sumElim_single_zero,hexp] at h; rw [Matrix.neg_apply,eq_neg_iff_add_eq_zero,Matrix.mul_apply]; exact h); have hunit : IsUnit (H.submatrix Sum.inl Sum.inl).det := isUnit_iff_ne_zero.mpr hD; have hZT : Zᵀ = -(H.submatrix Sum.inr Sum.inl * (H.submatrix Sum.inl Sum.inl)⁻¹) := (by rw [← Matrix.neg_mul,← hcritM,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hunit,Matrix.mul_one]); constructor
  · have hHsymm : Hᵀ = H := (by ext k l; exact hsymm (Pi.single l 1) (Pi.single k 1)); have hz := congrArg Matrix.transpose hZT; rwa [Matrix.transpose_transpose,Matrix.transpose_neg,Matrix.transpose_mul, Matrix.transpose_nonsing_inv,Matrix.transpose_submatrix,Matrix.transpose_submatrix,hHsymm] at hz
  have hg : ∀ᶠ σ in 𝓝 (0 : J → ℝ), fderiv ℝ (fun τ => f (graphPoint ζ τ)) σ = (fderiv ℝ f (graphPoint ζ σ)).comp (rightInclusion (I := I)) := by
    filter_upwards [hζ, hcrit, (show ∀ᶠ σ in 𝓝 (0 : J → ℝ), DifferentiableAt ℝ f (graphPoint ζ σ) by
      exact (hj0.continuousAt.tendsto.eventually (hf.eventually (by simp) : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 f y)).mono fun σ hσ => hσ.differentiableAt two_ne_zero)] with σ hσ hcσ hfσ
    rw [show (fun τ => f (graphPoint ζ τ)) = f ∘ graphPoint ζ from rfl, ((hfσ.hasFDerivAt.comp σ (hasFDerivAt_graphPoint hσ.hasFDerivAt)).fderiv)]; exact ContinuousLinearMap.ext fun v => by simp only [ContinuousLinearMap.comp_apply, app_add, map_add]; rw [leftInclusion_apply, hcσ, zero_add]
  have hgg : fderiv ℝ (fderiv ℝ (fun τ => f (graphPoint ζ τ))) 0 = fderiv ℝ (fun σ => (fderiv ℝ f (graphPoint ζ σ)).comp (rightInclusion (I := I))) 0 := Filter.EventuallyEq.fderiv_eq hg; have hψ := hΦj.clm_comp (hasFDerivAt_const (rightInclusion (I := I) (J := J)) (0 : J → ℝ)); have hentry : ∀ k h : J → ℝ, fderiv ℝ (fderiv ℝ (fun τ => f (graphPoint ζ τ))) 0 k h = Φ' (Dj k) (rightInclusion h) := (by intro k h; rw [hgg, hψ.fderiv]; simp); have key : H.submatrix Sum.inr Sum.inl * (H.submatrix Sum.inl Sum.inl)⁻¹ * H.submatrix Sum.inl Sum.inr = -(Zᵀ * H.submatrix Sum.inl Sum.inr) := (by rw [hZT,Matrix.neg_mul,neg_neg]); ext j j'
  show fderiv ℝ (fderiv ℝ (fun τ => f (graphPoint ζ τ))) 0 (Pi.single j 1) (Pi.single j' 1) = _
  rw [hentry, rightInclusion_apply, sumElim_zero_single, hexp, key, sub_neg_eq_add, Matrix.add_apply, Matrix.mul_apply, add_comm]; rfl
theorem fderiv_single_apply_eq_neg_inv_mul (i : I) (j : J) : fderiv ℝ ζ 0 (Pi.single j 1) i = (-(((secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inl Sum.inl)⁻¹ * (secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inl Sum.inr)) i j := congrFun (congrFun (graph_variation hf hζ hcrit hD).1 i) j
theorem secondPartialMatrix_graph_eq_schur : secondPartialMatrix (fun σ => f (graphPoint ζ σ)) 0 = (secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inr Sum.inr - (secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inr Sum.inl * ((secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inl Sum.inl)⁻¹ * (secondPartialMatrix f (graphPoint ζ 0)).submatrix Sum.inl Sum.inr := (graph_variation hf hζ hcrit hD).2
end LeastValue  end YangMills.GaugeGroups  end  end  section  open Filter Matrix  open scoped Topology ContDiff  namespace YangMills.GaugeGroups.LeastValue  variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
private noncomputable def forceAndBoundary : (((I ⊕ J → ℝ) →L[ℝ] ℝ) × (I ⊕ J → ℝ)) →L[ℝ] (I ⊕ J → ℝ) := ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.apply ℝ ℝ (Pi.single (Sum.inl i) 1 : I ⊕ J → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)) (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ⊕ J => ℝ) (Sum.inr j)).comp (ContinuousLinearMap.snd ℝ _ _)))
/-- The Jacobian is block triangular with the restricted Hessian in the upper left corner and the identity in the lower right. -/ private theorem force_injective {f : (I ⊕ J → ℝ) → ℝ} (hd : ((secondPartialMatrix f 0).submatrix Sum.inl Sum.inl).det ≠ 0) : Function.Injective (forceAndBoundary.comp ((fderiv ℝ (fderiv ℝ f) 0).prod (ContinuousLinearMap.id ℝ _))) := by
  let M := (secondPartialMatrix f 0).submatrix Sum.inl Sum.inl; let B := fderiv ℝ (fderiv ℝ f) 0; intro x y h; have hj (j : J) : x (Sum.inr j) = y (Sum.inr j) := congrFun h (Sum.inr j); have hx := Matrix.mulVec_injective_of_det_ne_zero (show Mᵀ.det ≠ 0 by rw [det_transpose]; exact hd) (show Mᵀ *ᵥ (x ∘ Sum.inl) = Mᵀ *ᵥ (y ∘ Sum.inl) by funext i; have he : B x (Pi.single (Sum.inl i) 1) = B y (Pi.single (Sum.inl i) 1) := congrFun h (Sum.inl i); rw [apply_eq_sum, apply_eq_sum B y, Fintype.sum_sum_type, Fintype.sum_sum_type] at he; simp only [hj,add_left_inj] at he; simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, Function.comp_apply, M]; simpa only [mul_comm, B, secondPartialMatrix] using he); funext ij
  cases ij with
  | inl i => exact congrFun hx i
  | inr j => exact hj j
/-- The fine components of every nearby critical point with prescribed coarse coordinates depend analytically on those coordinates. -/ theorem criticalGraph {f : (I ⊕ J → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (hd : ((secondPartialMatrix f 0).submatrix Sum.inl Sum.inl).det ≠ 0) : ∃ ζ : (J → ℝ) → I → ℝ, AnalyticAt ℝ ζ 0 ∧ ζ 0 = 0 ∧ ∀ᶠ x in 𝓝 0, (∀ i, fderiv ℝ f x (Pi.single (Sum.inl i) 1) =
        fderiv ℝ f 0 (Pi.single (Sum.inl i) 1)) → ζ (x ∘ Sum.inr) = x ∘ Sum.inl := by
  let K := fun x => forceAndBoundary (fderiv ℝ f x,x); have hc : ContDiffAt ℝ ω K 0 := (((forceAndBoundary (I := I) (J := J)).analyticAt _).comp (hf.fderiv.prod analyticAt_id)).contDiffAt; let D := forceAndBoundary.comp ((fderiv ℝ (fderiv ℝ f) 0).prod (ContinuousLinearMap.id ℝ _)); let A : (I ⊕ J → ℝ) ≃L[ℝ] (I ⊕ J → ℝ) := (LinearMap.linearEquivOfInjective D.toLinearMap (force_injective hd) rfl).toContinuousLinearEquiv; have hD : HasFDerivAt K (A : (I ⊕ J → ℝ) →L[ℝ] (I ⊕ J → ℝ)) 0 := (forceAndBoundary (I := I) (J := J)).hasFDerivAt.comp 0 (hf.fderiv.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_id _)); have hn : (ω : WithTop ℕ∞) ≠ 0 := (by simp); let r := hc.localInverse hD hn; have hr : AnalyticAt ℝ r (K 0) := (hc.to_localInverse hD hn).analyticAt
  have hleft : ∀ᶠ x in 𝓝 0, r (K x) = x := (hc.hasStrictFDerivAt hD hn).eventually_left_inverse
  let b := fun y : J → ℝ => K 0 + rightInclusion y; have hb : AnalyticAt ℝ b 0 := analyticAt_const.add ((rightInclusion (I := I) (J := J)).analyticAt (0 : J → ℝ)); have hb0 : b 0 = K 0 := (by simp [b]); refine ⟨fun y => r (b y) ∘ Sum.inl, (AnalyticAt.pi fun i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ⊕ J => ℝ) (Sum.inl i)).analyticAt _).comp (hr.comp_of_eq hb hb0)), (congrArg (fun w : I ⊕ J → ℝ => w ∘ Sum.inl) ((congrArg r hb0).trans hleft.self_of_nhds)), ?_⟩
  · filter_upwards [hleft] with x hx h
    suffices e : b (x ∘ Sum.inr) = K x by rw [e,hx]
    funext k
    cases k with
    | inl i => exact (add_zero _).trans (h i).symm
    | inr j => exact zero_add _
