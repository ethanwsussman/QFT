import Solution.GaugeGroups.OneColour  import Solution.GaugeGroups.TreeTransport
open Filter Matrix  open scoped Topology RealInnerProductSpace Kronecker  noncomputable section  namespace YangMills.GaugeGroups  namespace LoopHessian  open GaugeGroup OneColour ColourRecursion  section
theorem sum_sum_lt_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → M) : (∑ i, ∑ j, if i < j then g i j else 0) =
      ∑ j : Fin n, g 0 j.succ + ∑ i : Fin n, ∑ j : Fin n, if i < j then g i.succ j.succ else 0 := by simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff]
variable [GaugeGroup] {β : Type*} [Fintype β] [DecidableEq β]
theorem re_sum {κ : Type*} (s : Finset κ) (f : κ → Mat) : re (∑ k ∈ s, f k) = ∑ k ∈ s, re (f k) := by simpa only [reCLM_apply] using map_sum reCLM f s
theorem star_mul_mul_of_mem {A : Mat} (hA : A ∈ G) (C : Mat) : star A * (A * C) = C := by rw [← mul_assoc, star_mul_self_of_mem hA, one_mul]
theorem mul_star_mul_of_mem {A : Mat} (hA : A ∈ G) (C : Mat) : A * (star A * C) = C := by rw [← mul_assoc, mul_star_self_of_mem hA, one_mul]
def signedValue (U : β → Mat) (e : β × Bool) : Mat := if e.2 then U e.1 else star (U e.1)
def loopValue (L : List (β × Bool)) (U : β → Mat) : Mat := (L.map (signedValue U)).prod
theorem loopValue_nil (U : β → Mat) : loopValue [] U = 1 := rfl
theorem loopValue_cons (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) : loopValue (e :: L) U = signedValue U e * loopValue L U := by simp [loopValue]
theorem signedValue_mem {U : β → Mat} (hU : ∀ b, U b ∈ G) (e : β × Bool) : signedValue U e ∈ G := by unfold signedValue; split_ifs <;> first | exact hU e.1 | exact star_mem_G (hU e.1)
theorem loopValue_mem {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) : loopValue L U ∈ G := Submonoid.list_prod_mem G (l:=L.map (signedValue U)) (List.forall_mem_map.2 fun e _ => signedValue_mem hU e)
def colourForm (x : β × Fin dim → ℝ) (b : β) : Mat := ∑ a, x (b, a) • (lieBasis a : Mat)
theorem colourForm_mem (x : β × Fin dim → ℝ) (b : β) : colourForm x b ∈ lieAlgebra := Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (lieBasis_mem a)
theorem colourForm_smul (τ : ℝ) (x : β × Fin dim → ℝ) (b : β) : colourForm (τ • x) b = τ • colourForm x b := by simp only [colourForm, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
def leftChart (x : β × Fin dim → ℝ) (U : β → Mat) : β → Mat := fun b => NormedSpace.exp (colourForm x b) * U b
theorem leftChart_mem {U : β → Mat} (hU : ∀ b, U b ∈ G) (x : β × Fin dim → ℝ) (b : β) : leftChart x U b ∈ G := G.mul_mem (exp_mem_G (colourForm_mem x b)) (hU b)
def loopEnergy (L : List (β × Bool)) (U : β → Mat) : ℝ := (1 / 2) * ‖loopValue L U - 1‖ ^ 2
theorem loopEnergy_eq {L : List (β × Bool)} {U : β → Mat} (hU : ∀ b, U b ∈ G) : loopEnergy L U = 1 - re (loopValue L U) := by have h1 : ‖loopValue L U‖ ^ 2 = 1 := (by rw [← real_inner_self_eq_norm_sq, inner_eq_re_mul_star, mul_star_self_of_mem (loopValue_mem hU L), re_one]); rw [loopEnergy, norm_sub_sq_real, h1, norm_mat_one, real_inner_comm]; exact show (1 / 2) * (1 - 2 * re (loopValue L U) + 1 ^ 2) = 1 - re (loopValue L U) by ring
def hessianForm (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) : ℝ := deriv (deriv fun τ : ℝ => loopEnergy L (leftChart (τ • x) U)) 0
def loopHessian (L : List (β × Bool)) (U : β → Mat) : Matrix (β × Fin dim) (β × Fin dim) ℝ := Matrix.of fun p q => (1 / 2) * (hessianForm L U (Pi.single p 1 + Pi.single q 1) - hessianForm L U (Pi.single p 1) - hessianForm L U (Pi.single q 1))
def partialValue (L : List (β × Bool)) (U : β → Mat) (i : Fin L.length) : Mat := loopValue (L.take i) U * (if (L.get i).2 then 1 else star (U (L.get i).1))
def movedForm (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) (i : Fin L.length) : Mat := signOf (L.get i).2 • (partialValue L U i * colourForm x (L.get i).1 * star (partialValue L U i))
def movedSum (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) : Mat := ∑ i, movedForm L U x i
def movedBracketSum (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) : Mat := ∑ i, ∑ j, if i < j then ⁅movedForm L U x i, movedForm L U x j⁆ else 0
theorem partialValue_mem {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (i : Fin L.length) : partialValue L U i ∈ G := G.mul_mem (loopValue_mem hU _) (by split_ifs <;> first | exact G.one_mem | exact star_mem_G (hU _))
theorem movedForm_mem {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) (i : Fin L.length) : movedForm L U x i ∈ lieAlgebra := by have h := adjointAction_mem_lieAlgebra ⟨partialValue L U i, partialValue_mem hU L i⟩ (colourForm_mem x (L.get i).1); rw [adjointAction_apply] at h; exact Submodule.smul_mem _ _ h
theorem partialValue_cons_zero (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) : partialValue (e :: L) U (0 : Fin (L.length + 1)) = if e.2 then 1 else star (U e.1) := by unfold partialValue; rw [show ((0 : Fin (L.length + 1)) : ℕ) = 0 from rfl, List.take_zero, loopValue_nil, one_mul]; rfl
theorem partialValue_cons_succ (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) (i : Fin L.length) : partialValue (e :: L) U i.succ = signedValue U e * partialValue L U i := by simp only [partialValue, Fin.val_succ, List.take_succ_cons, loopValue_cons, List.get_cons_succ', mul_assoc]
theorem movedForm_cons_zero (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) : movedForm (e :: L) U x (0 : Fin (L.length + 1)) = signOf e.2 • ((if e.2 then 1 else star (U e.1)) * colourForm x e.1 *
        star (if e.2 then 1 else star (U e.1))) := by rw [movedForm, partialValue_cons_zero]; rfl
theorem movedForm_cons_succ (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) (i : Fin L.length) : movedForm (e :: L) U x i.succ = signedValue U e * movedForm L U x i * star (signedValue U e) := by simp only [movedForm, partialValue_cons_succ, List.get_cons_succ', star_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
theorem movedSum_cons (e : β × Bool) (L : List (β × Bool)) (U : β → Mat) (x : β × Fin dim → ℝ) : movedSum (e :: L) U x = movedForm (e :: L) U x (0 : Fin (L.length + 1)) + signedValue U e * movedSum L U x * star (signedValue U e) := by show ∑ i : Fin (L.length + 1), movedForm (e :: L) U x i = _; rw [Fin.sum_univ_succ, movedSum, Finset.mul_sum, Finset.sum_mul]; simp only [movedForm_cons_succ]
theorem lie_conj {s : Mat} (hs : s ∈ G) (A B : Mat) : ⁅s * A * star s, s * B * star s⁆ = s * ⁅A, B⁆ * star s := by simp only [Ring.lie_def, mul_assoc, star_mul_mul_of_mem hs, mul_sub, sub_mul]
theorem lie_sum_right (A : Mat) {κ : Type*} (t : Finset κ) (f : κ → Mat) : ⁅A, ∑ k ∈ t, f k⁆ = ∑ k ∈ t, ⁅A, f k⁆ := by simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
theorem movedBracketSum_cons {U : β → Mat} (hU : ∀ b, U b ∈ G) (e : β × Bool) (L : List (β × Bool)) (x : β × Fin dim → ℝ) : movedBracketSum (e :: L) U x = ⁅movedForm (e :: L) U x (0 : Fin (L.length + 1)), signedValue U e * movedSum L U x * star (signedValue U e)⁆ + signedValue U e * movedBracketSum L U x * star (signedValue U e) := by have hs := signedValue_mem hU e; show (∑ i : Fin (L.length + 1), ∑ j : Fin (L.length + 1), if i < j then ⁅movedForm (e :: L) U x i, movedForm (e :: L) U x j⁆ else 0) = _; rw [sum_sum_lt_succ]; simp only [movedForm_cons_succ, lie_conj hs]; rw [movedSum, Finset.mul_sum, Finset.sum_mul, lie_sum_right, movedBracketSum, Finset.mul_sum, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (by split_ifs <;> simp)
theorem hasJet_signedValue_leftChart {U : β → Mat} (hU : ∀ b, U b ∈ G) (x : β × Fin dim → ℝ) (e : β × Bool) (L : List (β × Bool)) : HasJet (fun τ : ℝ => signedValue (leftChart (τ • x) U) e) (signedValue U e) (movedForm (e :: L) U x (0 : Fin (L.length + 1)) * signedValue U e) (movedForm (e :: L) U x (0 : Fin (L.length + 1)) * movedForm (e :: L) U x (0 : Fin (L.length + 1)) * signedValue U e) := by
  obtain ⟨hZ, hE, hu⟩ := star_eq_neg_of_mem_lieAlgebra (colourForm_mem x e.1), (hasJet_exp_smul (colourForm x e.1)).matMul (HasJet.const (U e.1)), hU e.1; rw [movedForm_cons_zero]; obtain ⟨b, ς⟩ := e
  cases ς
  · refine (hE.star.congr (Eventually.of_forall fun τ => ?_)).of_eq ?_ ?_ ?_
    · { simp [signedValue, leftChart, colourForm_smul] }; · { simp [signedValue] }; · { simp only [signedValue, signOf, Bool.false_eq_true, if_false, star_star, star_mul, star_add, star_zero, mul_zero, add_zero, hZ, neg_one_smul, neg_mul, mul_neg, mul_assoc, mul_star_mul_of_mem hu, mul_star_self_of_mem hu, mul_one] }; · { simp only [signedValue, signOf, Bool.false_eq_true, if_false, star_star, star_mul, star_add, star_zero, mul_zero, add_zero, smul_zero, hZ, neg_one_smul, neg_mul, mul_neg, neg_neg, mul_assoc, mul_star_mul_of_mem hu, mul_star_self_of_mem hu, mul_one] }
  · refine (hE.congr (Eventually.of_forall fun τ => ?_)).of_eq ?_ ?_ ?_
    · { simp [signedValue, leftChart, colourForm_smul] }; · { simp [signedValue] }; · { simp [signedValue, signOf] }; · { simp [signedValue, signOf, mul_assoc] }
theorem hasJet_loopValue_leftChart {U : β → Mat} (hU : ∀ b, U b ∈ G) (x : β × Fin dim → ℝ) : ∀ L : List (β × Bool), HasJet (fun τ : ℝ => loopValue L (leftChart (τ • x) U)) (loopValue L U) (movedSum L U x * loopValue L U) ((movedSum L U x * movedSum L U x + movedBracketSum L U x) * loopValue L U)
  | [] => by
    refine (HasJet.const (1 : Mat)).of_eq rfl ?_ ?_ <;>
      simp [movedSum, movedBracketSum, loopValue_nil]
  | e :: L => by
    have hs := signedValue_mem hU e
    have k := (hasJet_signedValue_leftChart hU x e L).matMul (hasJet_loopValue_leftChart hU x L)
    refine (k.congr (Eventually.of_forall fun τ => loopValue_cons e L _)).of_eq (loopValue_cons e L U).symm (by rw [movedSum_cons, loopValue_cons]; simp only [add_mul, mul_assoc, star_mul_mul_of_mem hs]) ?_
    · rw [movedSum_cons, movedBracketSum_cons hU, loopValue_cons]
      simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, star_mul_mul_of_mem hs, two_smul]
      abel
theorem hessianForm_eq {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) : hessianForm L U x = -re ((movedSum L U x * movedSum L U x + movedBracketSum L U x) * loopValue L U) := by
  have h2 := (HasJet.const (1 : ℝ)).sub ((hasJet_loopValue_leftChart hU x L).clm reCLM)
  rw [hessianForm, (show (fun τ : ℝ => loopEnergy L (leftChart (τ • x) U)) = fun τ => 1 - reCLM (loopValue L (leftChart (τ • x) U)) from funext fun τ => by rw [reCLM_apply, loopEnergy_eq (leftChart_mem hU (τ • x))]), h2.deriv_deriv_zero, reCLM_apply, zero_sub]
end  variable [GaugeGroup] {β : Type*} [Fintype β] [DecidableEq β]
def colourVector (v : Unit × Fin dim → ℝ) : Mat := ∑ c, v ((), c) • (lieBasis c : Mat)
theorem colourVector_sum {κ : Type*} (t : Finset κ) (v : κ → Unit × Fin dim → ℝ) : colourVector (∑ k ∈ t, v k) = ∑ k ∈ t, colourVector (v k) := by simp only [colourVector, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm
def transportMatrix (L : List (β × Bool)) (U : β → Mat) (i : Fin L.length) : Matrix (Unit × Fin dim) (β × Fin dim) ℝ := Matrix.of fun p q => if q.1 = (L.get i).1 then signOf (L.get i).2 *
    ⟪(lieBasis p.2 : Mat), partialValue L U i * (lieBasis q.2 : Mat) * star (partialValue L U i)⟫
    else 0
def sumMatrix (L : List (β × Bool)) (U : β → Mat) : Matrix (Unit × Fin dim) (β × Fin dim) ℝ := ∑ i, transportMatrix L U i
def symmetricColourMatrix (V : Mat) : Matrix (Unit × Fin dim) (Unit × Fin dim) ℝ := Matrix.of fun p q => -(1 / 2) * re (((lieBasis p.2 : Mat) * lieBasis q.2 + (lieBasis q.2 : Mat) * lieBasis p.2) * V)
def bracketColourMatrix (V : Mat) : Matrix (Unit × Fin dim) (Unit × Fin dim) ℝ := Matrix.of fun p q => -re (((lieBasis p.2 : Mat) * lieBasis q.2 - (lieBasis q.2 : Mat) * lieBasis p.2) * V)
def pairMatrix (L : List (β × Bool)) (U : β → Mat) (V : Mat) : Matrix (β × Fin dim) (β × Fin dim) ℝ := ∑ i, ∑ j, if i < j then
    (transportMatrix L U i)ᵀ * bracketColourMatrix V * transportMatrix L U j else 0
def hessianMatrix (L : List (β × Bool)) (U : β → Mat) (V : Mat) : Matrix (β × Fin dim) (β × Fin dim) ℝ := (sumMatrix L U)ᵀ * symmetricColourMatrix V * sumMatrix L U + (1 / 2 : ℝ) • (pairMatrix L U V + (pairMatrix L U V)ᵀ)
theorem sum_ite_fst {M : Type*} [AddCommMonoid M] (b : β) (g : β × Fin dim → M) : (∑ q : β × Fin dim, if q.1 = b then g q else 0) = ∑ a, g (b, a) := by rw [Fintype.sum_prod_type, Finset.sum_eq_single b]; · { simp }; · { intro b' _ hb'; simp [hb'] }; · { simp }
theorem movedForm_eq {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) (i : Fin L.length) : movedForm L U x i = colourVector (transportMatrix L U i *ᵥ x) := by
  conv_lhs => rw [eq_sum_lieBasis (movedForm_mem hU L x i)]
  refine Finset.sum_congr rfl fun c _ => ?_; congr 1; rw [movedForm, real_inner_smul_right, colourForm, Finset.mul_sum, Finset.sum_mul, inner_sum, Finset.mul_sum]; simp only [mulVec, dotProduct, transportMatrix, of_apply, ite_mul, zero_mul]; rw [sum_ite_fst]; exact Finset.sum_congr rfl fun a _ => by rw [mul_smul_comm, smul_mul_assoc, real_inner_smul_right]; ring
theorem movedSum_eq {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) : movedSum L U x = colourVector (sumMatrix L U *ᵥ x) := by rw [movedSum, sumMatrix, sum_mulVec, colourVector_sum]; exact Finset.sum_congr rfl fun i _ => movedForm_eq hU L x i
theorem re_colourVector_mul (u v : Unit × Fin dim → ℝ) (W : Mat) : re (colourVector u * colourVector v * W) = ∑ c, ∑ c', u ((), c) * v ((), c') * re ((lieBasis c : Mat) * lieBasis c' * W) := by rw [colourVector, colourVector, Finset.sum_mul_sum, Finset.sum_mul, re_sum]; refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_mul, re_sum]; exact Finset.sum_congr rfl fun c' _ => by rw [smul_mul_smul_comm, smul_mul_assoc, re_smul]
theorem dotProduct_mulVec_colour (K : Matrix (Unit × Fin dim) (Unit × Fin dim) ℝ) (u v : Unit × Fin dim → ℝ) : u ⬝ᵥ (K *ᵥ v) = ∑ c, ∑ c', u ((), c) * K ((), c) ((), c') * v ((), c') := by simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
theorem dotProduct_symmetricColourMatrix (u v : Unit × Fin dim → ℝ) (V : Mat) : u ⬝ᵥ (symmetricColourMatrix V *ᵥ v) = -(1 / 2) * re ((colourVector u * colourVector v + colourVector v * colourVector u) * V) := by rw [dotProduct_mulVec_colour, add_mul, re_add, re_colourVector_mul, re_colourVector_mul, Finset.sum_comm (f := fun c c' => v ((), c) * u ((), c') * re ((lieBasis c : Mat) * lieBasis c' * V)), ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun c' _ => by simp only [symmetricColourMatrix, of_apply, add_mul, re_add]; ring
theorem dotProduct_bracketColourMatrix (u v : Unit × Fin dim → ℝ) (V : Mat) : u ⬝ᵥ (bracketColourMatrix V *ᵥ v) = -re (⁅colourVector u, colourVector v⁆ * V) := by rw [dotProduct_mulVec_colour, Ring.lie_def, sub_mul, re_sub, re_colourVector_mul, re_colourVector_mul, Finset.sum_comm (f := fun c c' => v ((), c) * u ((), c') * re ((lieBasis c : Mat) * lieBasis c' * V)), ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c' _ => by simp only [bracketColourMatrix, of_apply, sub_mul, re_sub]; ring
theorem dotProduct_mul_mulVec (x : β × Fin dim → ℝ) (A : Matrix (Unit × Fin dim) (β × Fin dim) ℝ) (K : Matrix (Unit × Fin dim) (Unit × Fin dim) ℝ) (B : Matrix (Unit × Fin dim) (β × Fin dim) ℝ) : x ⬝ᵥ ((Aᵀ * K * B) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (K *ᵥ (B *ᵥ x)) := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem neg_re_mul_eq_dotProduct {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) (V : Mat) : -re ((movedSum L U x * movedSum L U x + movedBracketSum L U x) * V) = x ⬝ᵥ (hessianMatrix L U V *ᵥ x) := by
  have hT : x ⬝ᵥ ((pairMatrix L U V)ᵀ *ᵥ x) = x ⬝ᵥ (pairMatrix L U V *ᵥ x) := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hessianMatrix, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, hT, (show x ⬝ᵥ (pairMatrix L U V *ᵥ x) = -re (movedBracketSum L U x * V) by
      rw [pairMatrix, movedBracketSum, sum_mulVec, dotProduct_sum, Finset.sum_mul, re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [sum_mulVec, dotProduct_sum, Finset.sum_mul, re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs
      · rw [dotProduct_mul_mulVec, dotProduct_bracketColourMatrix, movedForm_eq hU, movedForm_eq hU]
      · simp [re_zero]), dotProduct_mul_mulVec, dotProduct_symmetricColourMatrix, ← movedSum_eq hU, smul_eq_mul, add_mul, add_mul, re_add, re_add]
  ring
theorem hessianForm_eq_dotProduct {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) (x : β × Fin dim → ℝ) : hessianForm L U x = x ⬝ᵥ (hessianMatrix L U (loopValue L U) *ᵥ x) := by rw [hessianForm_eq hU, neg_re_mul_eq_dotProduct hU]
theorem symmetricColourMatrix_transpose (V : Mat) : (symmetricColourMatrix V)ᵀ = symmetricColourMatrix V := by ext p q; simp only [transpose_apply, symmetricColourMatrix, of_apply, add_comm]
theorem hessianMatrix_transpose (L : List (β × Bool)) (U : β → Mat) (V : Mat) : (hessianMatrix L U V)ᵀ = hessianMatrix L U V := by simp only [hessianMatrix, transpose_add, transpose_smul, transpose_mul, transpose_transpose, symmetricColourMatrix_transpose, Matrix.mul_assoc]; rw [add_comm (pairMatrix L U V)ᵀ]
theorem loopHessian_eq {U : β → Mat} (hU : ∀ b, U b ∈ G) (L : List (β × Bool)) : loopHessian L U = hessianMatrix L U (loopValue L U) := by have hs := hessianMatrix_transpose L U (loopValue L U); ext p q; have hqp : hessianMatrix L U (loopValue L U) q p = hessianMatrix L U (loopValue L U) p q := (by rw [← transpose_apply (hessianMatrix L U (loopValue L U)) p q, hs]); simp only [loopHessian, of_apply, hessianForm_eq_dotProduct hU, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_dotProduct, col_apply, one_mul, hqp]; ring
