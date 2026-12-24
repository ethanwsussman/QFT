import YangMills.Polymers.Contours.BondInCoordinates
import YangMills.Polymers.Contours.AMoveReadAtZero
import YangMills.Gibbs.DerivativesAlongAListProof
noncomputable section
open scoped Quaternion Topology
open Filter
namespace YangMills.Construction.QuaternionLogarithm
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open BondCoordinates
theorem eventually_expUnit_add_eq (w : imaginaryQuaternions) : ∀ᶠ v in 𝓝 (0 : ImaginaryCoord),
    expUnit (w + toImaginary v) = expUnit (bondLogMove w 1 v) * expUnit w := by
  filter_upwards [expUnit_bondLogMove w 1] with v hv
  rw [hv]; simp [bondMove]
end YangMills.Construction.QuaternionLogarithm
namespace YangMills.Construction.Calculus
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem contDiffAt_pi_apply_zero {ξ : ι → E → G} {k : WithTop ℕ∞} (hξ : ∀ b, ContDiffAt ℝ k (ξ b) 0) :
    ContDiffAt ℝ k (fun (v : ι → E) b => ξ b (v b)) 0 := contDiffAt_pi.mpr fun b => by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) b
  exact (show ContDiffAt ℝ k (ξ b) (p 0) by simpa using hξ b).comp 0 p.contDiff.contDiffAt
/-- A componentwise change of coordinates differentiates one component at a time. -/
theorem iteratedFDeriv_pi_apply_zero {ξ : ι → E → G} {k : ℕ} (hξ : ∀ b, ContDiffAt ℝ k (ξ b) 0)
    (u : Fin k → ι → E) (b : ι) : iteratedFDeriv ℝ k (fun (v : ι → E) b => ξ b (v b)) 0 u b =
      iteratedFDeriv ℝ k (ξ b) 0 (fun j => u j b) := by
  let πb := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => G) b
  let pb := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) b
  have e : πb ∘ (fun (v : ι → E) b => ξ b (v b)) = ξ b ∘ pb := rfl
  have hx : ContDiffAt ℝ k (ξ b) (pb 0) := by rw [map_zero]; exact hξ b
  have h := πb.iteratedFDeriv_comp_left (contDiffAt_pi_apply_zero hξ) (i := k) le_rfl
  rw [e, IteratedDerivative.iteratedFDeriv_comp_linearAt pb hx, map_zero] at h
  exact congrArg (fun T => T u) h.symm
end YangMills.Construction.Calculus

namespace YangMills.Construction.FreeBondCharts
open BlockAverages BondCoordinates QuaternionLogarithm
variable {m : ℕ} (I : Finset (TorusFields.TorusBond m)) (w : I → imaginaryQuaternions) (g : I → UnitQuaternion)
-- Both the field and its gauge-fixed chart move by a left translation on each free bond.
def leftMoveCoords (p η : I → ImaginaryCoord) : I → imaginaryQuaternions := fun b => bondLogMove (w b) (g b) (η b - p b)
theorem leftMoveCoords_self (p : I → ImaginaryCoord) : leftMoveCoords I w g p p = 0 := funext fun b => by
  simp [leftMoveCoords, bondLogMove, bondMove_zero, QuaternionLog.logNearOne_one]
private theorem leftMoveCoords_shift (p : I → ImaginaryCoord) :
    (fun v => leftMoveCoords I w g p (p + v)) = fun v b => bondLogMove (w b) (g b) (v b) := by
  funext v b; simp [leftMoveCoords]
theorem contDiffAt_leftMoveCoords (p : I → ImaginaryCoord) : ContDiffAt ℝ 3 (leftMoveCoords I w g p) p := by
  apply Calculus.contDiffAt_of_comp_add_left
  rw [leftMoveCoords_shift]; exact Calculus.contDiffAt_pi_apply_zero fun b => contDiffAt_bondLogMove _ _
theorem iteratedFDeriv_leftMoveCoords_apply (b : I) (p : I → ImaginaryCoord) {k : ℕ} (hk : k ≤ 3)
    (v : Fin k → I → ImaginaryCoord) : iteratedFDeriv ℝ k (leftMoveCoords I w g p) p v b =
      iteratedFDeriv ℝ k (bondLogMove (w b) (g b)) 0 (fun j => v j b) := by
  have h := Calculus.iteratedFDeriv_pi_apply_zero (k := k)
    (ξ := fun b : I => bondLogMove (w b) (g b)) (fun b => (contDiffAt_bondLogMove _ _).of_le (by exact_mod_cast hk)) v b
  rwa [← leftMoveCoords_shift I w g p, iteratedFDeriv_comp_add_left, add_zero] at h
theorem fderiv_leftMoveCoords_single (p : I → ImaginaryCoord) (b : I) (X : ImaginaryCoord) :
    fderiv ℝ (leftMoveCoords I w g p) p (Pi.single b X) =
      Pi.single b (fderiv ℝ (bondLogMove (w b) (g b)) 0 X) := funext fun i => by
  have e := iteratedFDeriv_leftMoveCoords_apply I w g i p (k := 1) (by norm_num) ![Pi.single b X]
  by_cases h : i = b <;> simpa [iteratedFDeriv_one_apply, Pi.single_apply, h] using e
theorem second_fderiv_leftMoveCoords_single (p : I → ImaginaryCoord) (b b' : I) (X X' : ImaginaryCoord) :
    fderiv ℝ (fderiv ℝ (leftMoveCoords I w g p)) p (Pi.single b X) (Pi.single b' X') =
      if b = b' then Pi.single b (fderiv ℝ (fderiv ℝ (bondLogMove (w b) (g b))) 0 X X') else 0 := funext fun i => by
  have e := iteratedFDeriv_leftMoveCoords_apply I w g i p (k := 2) (by norm_num) ![Pi.single b X, Pi.single b' X']
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  rw [e]; by_cases h : i = b
  · subst i
    by_cases h' : b = b' <;> simp [Pi.single_apply, h']
  · split_ifs <;> simp [Pi.single_eq_of_ne h]
-- A coordinate change contributes a Hessian term on every pair of bonds,
-- and a first derivative term only on the diagonal.
theorem abs_second_leftMoveCoords_le (p : I → ImaginaryCoord) {C D B : ℝ}
    (hξ : ∀ b : I, (∀ v, ‖fderiv ℝ (bondLogMove (w b) (g b)) 0 v‖ ≤ C * ‖v‖) ∧
      ∀ v v', ‖fderiv ℝ (fderiv ℝ (bondLogMove (w b) (g b))) 0 v v'‖ ≤ C * ‖v‖ * ‖v'‖)
    (F : (I → imaginaryQuaternions) →L[ℝ] ℝ) (H : (I → imaginaryQuaternions) →L[ℝ] (I → imaginaryQuaternions) →L[ℝ] ℝ)
    (b b' : I) (X X' : ImaginaryCoord) (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1)
    (hF : ∀ v : imaginaryQuaternions, ‖v‖ = 1 → |F (Pi.single b v)| ≤ B)
    (hH : ∀ v v' : imaginaryQuaternions, ‖v‖ = 1 → ‖v'‖ = 1 → |H (Pi.single b v) (Pi.single b' v')| ≤ D) :
    |H (fderiv ℝ (leftMoveCoords I w g p) p (Pi.single b X))
        (fderiv ℝ (leftMoveCoords I w g p) p (Pi.single b' X')) +
      F (fderiv ℝ (fderiv ℝ (leftMoveCoords I w g p)) p (Pi.single b X) (Pi.single b' X'))| ≤
      C ^ 2 * D + if b = b' then C * B else 0 := by
  rw [fderiv_leftMoveCoords_single, fderiv_leftMoveCoords_single, second_fderiv_leftMoveCoords_single]
  have hu := (ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map X).trans hX
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hx := (hξ b).1 X; have hy := (hξ b').1 X'
    rw [hX, mul_one] at hx
    rw [hX', mul_one] at hy
    refine (UnitSphereBounds.abs_bilinear_single_le H b b' hH _ _).trans ?_; rw [mul_assoc, mul_comm (C ^ 2), sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
      ((abs_nonneg _).trans (hH _ _ hu hu))
  · split_ifs
    · have hq := (hξ b).2 X X'; rw [hX, hX', mul_one, mul_one] at hq; rw [mul_comm C]
      exact (UnitSphereBounds.abs_linear_single_le F b hF _).trans
        (mul_le_mul_of_nonneg_left hq ((abs_nonneg _).trans (hF _ hu)))
    · simp
end YangMills.Construction.FreeBondCharts
end

noncomputable section
namespace YangMills.Construction.FreeBondMoves
open BondMoves (directions directions_apply directions_single contDiffAt_of_directions)
open scoped Quaternion
open TorusFields QuaternionLogarithm LineCalculus ColdStepAtMirrorFrames
open BlockAverages (imaginaryQuaternions)
variable {m : ℕ}
def leftMovesAt (I : Finset (TorusBond m)) (a : I → imaginaryQuaternions) (W : TorusField m) : TorusField m := fun x i =>
  if h : (x, i) ∈ I then BlockAverages.expUnit (a ⟨(x, i), h⟩) * W x i else W x i
def alongMoves (I : Finset (TorusBond m)) (G : TorusField m → ℝ) (W : TorusField m) (a : I → imaginaryQuaternions) : ℝ :=
  G (leftMovesAt I a W)
theorem toImaginary_add (v w : ImaginaryCoord) : toImaginary (v + w) = toImaginary v + toImaginary w :=
  bondImaginaryIsometry.map_add v w
theorem toImaginary_smul (c : ℝ) (v : ImaginaryCoord) : toImaginary (c • v) = c • toImaginary v :=
  bondImaginaryIsometry.map_smul c v
theorem toImaginary_zero : toImaginary (0 : ImaginaryCoord) = 0 := bondImaginaryIsometry.map_zero
section Smooth
variable (I : Finset (TorusBond m))
section Evaluation
variable {r : ℕ}
theorem eval_perturb (G : TorusField m → ℝ) (W : TorusField m) (c : Fin r → I) (X : Fin r → imaginaryQuaternions) :
    (fun σ => G (perturb (fun j => (c j).1) X σ W)) = alongMoves I G W ∘ directions c X := by
  funext σ; rw [Function.comp_apply]
  unfold alongMoves leftMovesAt; apply congrArg G
  funext x i; unfold perturb
  by_cases h : (x, i) ∈ I
  · have hi (j) : (c j).1 = (x, i) ↔ c j = ⟨(x, i), h⟩ := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    rw [dif_pos h, directions_apply]; simp_rw [hi]
  · have hn (j) : (c j).1 ≠ (x, i) := fun he => h (he ▸ (c j).2); simp [h, hn, expUnit_zero]
theorem contDiffAt_alongMoves_of_free {G : TorusField m → ℝ} {W : TorusField m}
    (h : ∀ k (c : Fin k → TorusBond m) (X : Fin k → imaginaryQuaternions), (∀ l, c l ∈ I) →
      ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => G (perturb c X σ W)) 0) :
    ContDiffAt ℝ 3 (alongMoves I G W) 0 := contDiffAt_of_directions (order := 3) fun q c X => by
  rw [← eval_perturb]; exact h q (fun j => (c j).1) X (fun j => (c j).2)
end Evaluation
theorem contDiffAt_alongMoves {G : TorusField m → ℝ} {W : TorusField m} (h : ContDiffThreeAt G W) :
    ContDiffAt ℝ 3 (alongMoves I G W) 0 := contDiffAt_alongMoves_of_free I (G := G) (W := W) fun k c X _ => h k c X
end Smooth
-- Mixed
variable {I : Finset (TorusBond m)}
section Directions
variable {r k : ℕ}
theorem iteratedFDeriv_alongMoves (I : Finset (TorusBond m))
    {G : TorusField m → ℝ} {W : TorusField m} (hf : ContDiffAt ℝ 3 (alongMoves I G W) 0)
    (c : Fin r → I) (X : Fin r → imaginaryQuaternions) (hk : (k : WithTop ℕ∞) ≤ 3) (ι : Fin k → Fin r) :
    (iteratedFDeriv ℝ k (fun σ => G (perturb (fun j => (c j).1) X σ W)) 0 fun j => Pi.single (ι j) 1) =
    (iteratedFDeriv ℝ k (alongMoves I G W) 0 fun j => Pi.single (c (ι j)) (X (ι j))) := by
  have hd : ContDiffAt ℝ k (alongMoves I G W) (directions c X 0) := by simpa only [map_zero] using hf.of_le hk
  rw [eval_perturb I G W c X, IteratedDerivative.iteratedFDeriv_comp_linearAt _ hd, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, directions_single]
end Directions
theorem fderiv_alongMoves {G : TorusField m → ℝ} {W : TorusField m} (h : ContDiffThreeAt G W) (b : I)
    (p : imaginaryQuaternions) :
    fderiv ℝ (alongMoves I G W) 0 (Pi.single b p) = mixedDeriv G W ![(b : TorusBond m)] ![p] := by
  have hc : (fun j => ((![b] j : I) : TorusBond m)) = ![(b : TorusBond m)] := funext fun j => by
    fin_cases j
    rfl
  unfold mixedDeriv; rw [← hc]
  have hd := iteratedFDeriv_alongMoves I (G := G) (W := W)
    (contDiffAt_alongMoves I h) ![b] ![p] (k := 1) (by norm_num) id
  exact (hd.trans (by rw [iteratedFDeriv_one_apply] <;> rfl)).symm
theorem second_fderiv_alongMoves {G : TorusField m → ℝ} {W : TorusField m} (h : ContDiffThreeAt G W)
    (b b' : I) (p p' : imaginaryQuaternions) : fderiv ℝ (fderiv ℝ (alongMoves I G W)) 0
    (Pi.single b p) (Pi.single b' p') = mixedDeriv G W ![(b : TorusBond m), (b' : TorusBond m)] ![p, p'] := by
  have hc : (fun j => ((![b, b'] j : I) : TorusBond m)) = ![(b : TorusBond m), (b' : TorusBond m)] := by
    funext j
    fin_cases j <;> rfl
  unfold mixedDeriv; rw [← hc]
  have hd := iteratedFDeriv_alongMoves I (G := G) (W := W)
    (contDiffAt_alongMoves I h) ![b, b'] ![p, p'] (k := 2) (by norm_num) id
  exact (hd.trans (by rw [iteratedFDeriv_two_apply] <;> rfl)).symm
end YangMills.Construction.FreeBondMoves

namespace YangMills.Construction.TorusPaths
open scoped Quaternion
section
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.QuaternionLogarithm YangMills.Construction.ColdStepAtMirrorFrames
variable {n k : ℕ}
abbrev BondWord (n : ℕ) : Type := List (TorusBond n × Bool)
def orientedValue (s : Bool) (g : UnitQuaternion) : UnitQuaternion := if s then g else g⁻¹
def wordHolonomy (U : TorusField n) : BondWord n → UnitQuaternion
  | [] => 1
  | e :: r => orientedValue e.2 (U e.1.1 e.1.2) * wordHolonomy U r
open BondMoves QuaternionExponential
def orientedFactor (s : Bool) (g : UnitQuaternion) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  let L := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (g : ℍ[ℝ])
  if s then L else ChartCoordinates.starCLM.comp L

theorem norm_orientedFactor_le (s : Bool) (g : UnitQuaternion) : ‖orientedFactor s g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  cases s
  · change ‖star (q * (g : ℍ[ℝ]))‖ ≤ _; rw [norm_star, norm_mul, norm_unitQuaternion, mul_one, one_mul]
  · change ‖q * (g : ℍ[ℝ])‖ ≤ _; rw [norm_mul, norm_unitQuaternion, mul_one, one_mul]
def letterValue (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n)
    (e : TorusBond n × Bool) (t : Fin k → ℝ) : ℍ[ℝ] :=
  orientedFactor e.2 (U e.1.1 e.1.2) (NormedSpace.exp ((bondMoveLinear c X e.1 t : imaginaryQuaternions) : ℍ[ℝ]))
theorem letterValue_eq (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n)
    (e : TorusBond n × Bool) (t : Fin k → ℝ) :
    letterValue c X U e t = ((orientedValue e.2 (perturb c X t U e.1.1 e.1.2) : UnitQuaternion) : ℍ[ℝ]) := by
  rw [perturb_eq_expUnit_mul]; unfold letterValue orientedFactor orientedValue
  cases e.2 <;> rfl
theorem contDiff_letterValue (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n)
    (e : TorusBond n × Bool) : ContDiff ℝ ⊤ (letterValue c X U e) :=
  (orientedFactor e.2 (U e.1.1 e.1.2)).contDiff.comp (contDiff_exp_imaginary.comp (bondMoveLinear c X e.1).contDiff)
def letterDerivBound : ℝ := ((iteratedDerivBounded_holds 3).choose * 3) ^ 3
theorem one_le_letterDerivBound : 1 ≤ letterDerivBound :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (iteratedDerivBounded_holds 3).choose_spec.1 (by norm_num))
theorem norm_iteratedFDeriv_letterValue_le (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (hk : k ≤ 3) (U : TorusField n) (e : TorusBond n × Bool) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (letterValue c X U e) 0‖ ≤ letterDerivBound := by
  let C := (iteratedDerivBounded_holds 3).choose
  have hc : 1 ≤ C := (iteratedDerivBounded_holds 3).choose_spec.1
  have h : ‖bondMoveLinear c X e.1‖ ≤ k :=
    (norm_bondMoveLinear_le c X e.1).trans (by simp [show ∀ i, ‖X i‖ = 1 from hX])
  refine (norm_iteratedFDeriv_moved_le _ (norm_orientedFactor_le e.2 (U e.1.1 e.1.2))
    (bondMoveLinear c X e.1) 0 ((iteratedDerivBounded_holds 3).choose_spec.2 j hj _)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (norm_nonneg (bondMoveLinear c X e.1)))
    (mul_le_mul_of_nonneg_left (h.trans (show (k : ℝ) ≤ 3 by exact_mod_cast hk)) (zero_le_one.trans hc)) j).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc (show (1 : ℝ) ≤ 3 by norm_num)) hj)
def perturbedHolonomy (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n)
    (w : BondWord n) (t : Fin k → ℝ) : ℍ[ℝ] := ((wordHolonomy (perturb c X t U) w : UnitQuaternion) : ℍ[ℝ])
theorem perturbedHolonomy_cons (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n)
    (e : TorusBond n × Bool) (w : BondWord n) :
    perturbedHolonomy c X U (e :: w) = fun t => letterValue c X U e t * perturbedHolonomy c X U w t := funext fun t => by
  exact (@letterValue_eq _ k c X U e t).symm ▸ (by rfl)
theorem contDiff_perturbedHolonomy (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (U : TorusField n) (w : BondWord n) : ContDiff ℝ ⊤ (perturbedHolonomy c X U w) := by
  induction w with
  | nil => exact contDiff_const
  | cons e r ih => rw [perturbedHolonomy_cons]; exact (contDiff_letterValue c X U e).mul ih
theorem norm_iteratedFDeriv_perturbedHolonomy_le (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (hk : k ≤ 3) (U : TorusField n) (w : BondWord n) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (perturbedHolonomy c X U w) 0‖ ≤ (8 * letterDerivBound) ^ w.length := by
  have hA := one_le_letterDerivBound
  induction w generalizing j with
  | nil =>
    have hc : perturbedHolonomy c X U ([] : BondWord n) = fun _ => (1 : ℍ[ℝ]) := funext fun t => by rfl
    rw [hc]
    cases j with
    | zero => simp
    | succ i => simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (1 : ℍ[ℝ])]
  | cons e r ih =>
    rw [perturbedHolonomy_cons]; set B := (8 * letterDerivBound) ^ r.length with hB
    have h := _root_.YangMills.Construction.FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add
      (contDiff_letterValue c X U e) (contDiff_perturbedHolonomy c X U r) 0 (n := j) (by exact_mod_cast le_top)
      (p := 1) (q := 1) (F := letterDerivBound) (G := B)
      (fun i hi => by simpa using norm_iteratedFDeriv_letterValue_le c X hX hk U e (j := i) (hi.trans hj))
      (fun i hi => by simpa [B] using ih (j := i) (hi.trans hj))
    have h' : ‖iteratedFDeriv ℝ j (fun t => letterValue c X U e t * perturbedHolonomy c X U r t) 0‖ ≤ 2 ^ j * (letterDerivBound * B) := by
      simpa only [one_add_one_eq_two] using h
    refine h'.trans ?_; rw [List.length_cons, pow_succ, ← hB]
    have h2 := calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
        _ = 8 := by norm_num
    calc (2 : ℝ) ^ j * (letterDerivBound * B) ≤ 8 * (letterDerivBound * B) := by gcongr
      _ = B * (8 * letterDerivBound) := by ring
theorem _root_.YangMills.Construction.TorusContours.wordHolonomy_congr {m : ℕ} {W W' : TorusField m} (l : BondWord m)
    (h : ∀ e ∈ l, W e.1.1 e.1.2 = W' e.1.1 e.1.2) : wordHolonomy W l = wordHolonomy W' l := by
  induction l with
  | nil => rfl
  | cons e r ih =>
    show orientedValue e.2 _ * _ = orientedValue e.2 _ * _
    rw [h e List.mem_cons_self, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
theorem wordHolonomy_perturb_update (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (t : Fin k → ℝ) (U : TorusField n) (w : BondWord n) (i₀ : Fin k) (s : ℝ) (hw : ∀ e ∈ w, c i₀ ≠ e.1) :
    wordHolonomy (perturb c X (Function.update t i₀ s) U) w = wordHolonomy (perturb c X t U) w := by
  refine TorusContours.wordHolonomy_congr w fun e he => ?_; unfold TorusFields.perturb
  apply congrArg (fun z => BlockAverages.expUnit z * U e.1.1 e.1.2)
  refine Finset.sum_congr rfl fun i _ => ?_; by_cases hi : i = i₀
  · subst i; rw [if_neg (hw e he), if_neg (hw e he)]
  · rw [Function.update_of_ne hi]
end

open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.LineCalculus YangMills.Construction.QuaternionLogarithm
variable {m k : ℕ} {ι : Type}
def wordAverage (κ : ℝ) (I : Finset ι) (ws : ι → BondWord m) (W : TorusField m) : ℍ[ℝ] :=
  κ • ∑ e ∈ I, ((wordHolonomy W (ws e) : UnitQuaternion) : ℍ[ℝ])
def alignmentDefect (v : UnitQuaternion) (q : ℍ[ℝ]) : ℝ := ‖q‖ - (q * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re
def perturbedWordAverage (κ : ℝ) (I : Finset ι) (ws : ι → BondWord m) (c : Fin k → TorusBond m) (X : Fin k →
    imaginaryQuaternions) (W : TorusField m) (t : Fin k → ℝ) : ℍ[ℝ] := wordAverage κ I ws (perturb c X t W)
theorem contDiff_perturbedWordAverage (κ : ℝ) (I : Finset ι) (ws : ι → BondWord m) (c : Fin k → TorusBond m)
    (X : Fin k → imaginaryQuaternions) (W : TorusField m) : ContDiff ℝ ⊤ (perturbedWordAverage κ I ws c X W) := by
  exact (ContDiff.sum fun e _ => contDiff_perturbedHolonomy c X W (ws e)).const_smul κ
private theorem norm_scaled_sum_le {E : Type} [NormedAddCommGroup E] (f : ι → E) {I : Finset ι}
    {κ B : ℝ} (hκ : 0 ≤ κ) (hI : κ * I.card ≤ 1) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) : κ * ‖∑ i ∈ I, f i‖ ≤ B := by
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hf)) hκ).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc]; exact mul_le_of_le_one_left hB hI

theorem norm_iteratedFDeriv_perturbedWordAverage_le {κ : ℝ} (hκ : 0 ≤ κ) (I : Finset ι) (ws : ι → BondWord m)
    (hI : κ * I.card ≤ 1) {N : ℕ} (hN : ∀ e ∈ I, (ws e).length ≤ N) (c : Fin k → TorusBond m)
    (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (hk : k ≤ 3) (W : TorusField m) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (perturbedWordAverage κ I ws c X W) 0‖ ≤ (8 * letterDerivBound) ^ N := by
  have hA := one_le_letterDerivBound
  have hS : ContDiffAt ℝ j (fun t => ∑ e ∈ I, perturbedHolonomy c X W (ws e) t) 0 :=
    ((ContDiff.sum fun e _ => contDiff_perturbedHolonomy c X W (ws e)).of_le le_top).contDiffAt
  change ‖iteratedFDeriv ℝ j (fun t => κ • ∑ e ∈ I, perturbedHolonomy c X W (ws e) t) 0‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ,
    iteratedFDeriv_fun_sum_apply fun e _ => ((contDiff_perturbedHolonomy c X W (ws e)).of_le le_top).contDiffAt]
  exact norm_scaled_sum_le _ hκ hI (by positivity) fun e he =>
    (norm_iteratedFDeriv_perturbedHolonomy_le c X hX hk W (ws e) hj).trans (pow_le_pow_right₀ (by linarith) (hN e he))
theorem norm_wordAverage_le {κ : ℝ} (hκ : 0 ≤ κ) (I : Finset ι) (ws : ι → BondWord m) (hI : κ * I.card ≤ 1)
    (W : TorusField m) : ‖wordAverage κ I ws W‖ ≤ 1 := by
  rw [wordAverage, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
  exact norm_scaled_sum_le _ hκ hI zero_le_one fun _ _ => (norm_unitQuaternion _).le
private def defect (w p : ℍ[ℝ]) : ℝ := ‖p‖ - (p * w).re
private theorem defect_smooth (w p : ℍ[ℝ]) (hp : p ≠ 0) : ContDiffAt ℝ 3 (Function.uncurry defect) (w, p) := by
  exact ((contDiffAt_norm ℝ hp).comp (w, p) contDiffAt_snd).sub
    (ChartCoordinates.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.mul contDiffAt_fst))
theorem contDiffAt_alignmentDefect (v : UnitQuaternion) {p : ℍ[ℝ]} (hp : p ≠ 0) :
    ContDiffAt ℝ 3 (alignmentDefect v) p :=
  (defect_smooth ((v⁻¹ : UnitQuaternion) : ℍ[ℝ]) p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem exists_alignmentDefect_bound {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k ≤
    2 → ∀ v : UnitQuaternion, ∀ q : (Fin k → ℝ) → ℍ[ℝ], ContDiff ℝ ⊤ q → 1 / 2 ≤ ‖q 0‖ →
    ‖q 0‖ ≤ 2 → (∀ i, i ≤ k → ‖iteratedFDeriv ℝ i q 0‖ ≤ B) → ‖iteratedFDeriv ℝ k (alignmentDefect v ∘ q) 0‖ ≤ C := by
  let A : Set ℍ[ℝ] := Metric.closedBall 0 2 ∩ {p | 1 / 2 ≤ ‖p‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hne (p : ℍ[ℝ]) (h : 1 / 2 ≤ ‖p‖) : p ≠ 0 := fun e => by norm_num [e] at h
  obtain ⟨K, hK, hb⟩ := exists_bound_partial_derivatives defect (isCompact_unitary_quaternion.prod hA)
    fun z hz => defect_smooth z.1 z.2 (hne z.2 hz.2.2)
  refine ⟨(Nat.factorial 2 : ℝ) * K * B ^ 2, by positivity, fun {k} hk v q hq hl hu hd => ?_⟩
  refine BondMoves.norm_iteratedFDeriv_comp_at (g := alignmentDefect v) (f := q) (x := 0) hk
    ((contDiffAt_alignmentDefect v (hne _ hl)).of_le (by norm_num))
    (hq.contDiffAt.of_le le_top) hK.le hB ?_ ?_
  · exact fun i hi => hb (((v⁻¹ : UnitQuaternion) : ℍ[ℝ]), q 0)
      ⟨(v⁻¹ : UnitQuaternion).2, by simpa using hu, hl⟩ i (hi.trans hk)
  · exact fun i hi hik => (hd i hik).trans (le_self_pow₀ hB (by omega))
end YangMills.Construction.TorusPaths

open scoped Quaternion
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields
variable {n : ℕ}
theorem mixedDeriv_sum {k : ℕ} {ι : Type} (s : Finset ι) (w : ι → ℝ) (F : ι → TorusField n → ℝ)
    (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions)
    (hF : ∀ i ∈ s, ContDiff ℝ ⊤ fun σ : Fin k → ℝ => F i (perturb c X σ W)) :
    mixedDeriv (fun W' => ∑ i ∈ s, w i * F i W') W c X = ∑ i ∈ s, w i * mixedDeriv (F i) W c X := by
  unfold mixedDeriv
  have hs (i) (hi : i ∈ s) : ContDiffAt ℝ k (fun σ => w i * F i (perturb c X σ W)) 0 :=
    (((contDiff_const (c := w i)).mul (hF i hi)).of_le le_top).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply hs, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hf : ContDiffAt ℝ k (fun σ => F i (perturb c X σ W)) 0 := ((hF i hi).of_le le_top).contDiffAt
  exact congrArg (fun T => T (fun l => Pi.single l 1)) (iteratedFDeriv_const_smul_apply' (a := w i) hf)
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.LevelAction
open BlockAverages hiding unitStep
open TorusFields TorusPaths
open scoped Classical
variable {n k : ℕ}
def plaquetteWord (p : TorusPlaquette n) : BondWord n := [((p.1, p.2.1), true),
    ((p.1 + unitStep n p.2.1, p.2.2), true), ((p.1 + unitStep n p.2.2, p.2.1), false), ((p.1, p.2.2), false)]
theorem holonomy_eq_wordHolonomy_plaquetteWord (W : TorusField n) (p : TorusPlaquette n) :
    holonomy W p.1 p.2.1 p.2.2 = wordHolonomy W (plaquetteWord p) := by
  simp [holonomy, wordHolonomy, plaquetteWord, orientedValue, mul_assoc]
abbrev realPartCLM := ChartCoordinates.reCLM
theorem norm_realPartCLM_le : ‖realPartCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  change ‖q.re‖ ≤ 1 * ‖q‖; simpa [Quaternion.inner_def] using abs_real_inner_le_norm q (1 : ℍ[ℝ])
def perturbedPlaquetteEnergy (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n)
    (p : TorusPlaquette n) (σ : Fin k → ℝ) : ℝ := plaquetteEnergy (perturb c Xs σ W) p.1 p.2.1 p.2.2
theorem perturbedPlaquetteEnergy_eq (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n)
    (p : TorusPlaquette n) : perturbedPlaquetteEnergy c Xs W p =
      (fun σ => (-(realPartCLM ∘ perturbedHolonomy c Xs W (plaquetteWord p))) σ + 1) := funext fun σ => by
  change 1 - ((holonomy (perturb c Xs σ W) p.1 p.2.1 p.2.2 : UnitQuaternion) : ℍ[ℝ]).re = _
  rw [holonomy_eq_wordHolonomy_plaquetteWord, sub_eq_add_neg]; exact add_comm _ _
theorem contDiff_perturbedPlaquetteEnergy (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions)
    (W : TorusField n) (p : TorusPlaquette n) : ContDiff ℝ ⊤ (perturbedPlaquetteEnergy c Xs W p) := by
  rw [perturbedPlaquetteEnergy_eq]
  exact (realPartCLM.contDiff.comp (contDiff_perturbedHolonomy c Xs W _)).neg.add contDiff_const
def plaquetteEnergyMixedDeriv (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n)
    (p : TorusPlaquette n) : ℝ := iteratedFDeriv ℝ k (perturbedPlaquetteEnergy c Xs W p) 0 fun l => Pi.single l 1
theorem abs_plaquetteEnergyMixedDeriv_le (hk1 : 1 ≤ k) (hk : k ≤ 3) (c : Fin k → TorusBond n)
    (Xs : Fin k → imaginaryQuaternions) (hX : AreUnitVectors Xs) (W : TorusField n) (p : TorusPlaquette n) :
    |plaquetteEnergyMixedDeriv c Xs W p| ≤ (8 * letterDerivBound) ^ 4 := by
  refine (CoordinateJetScaling.norm_apply_basis_le (iteratedFDeriv ℝ k (perturbedPlaquetteEnergy c Xs W p) 0)).trans ?_
  rw [perturbedPlaquetteEnergy_eq, iteratedFDeriv_add_const_apply hk1, iteratedFDeriv_neg_apply, norm_neg]
  refine (realPartCLM.norm_iteratedFDeriv_comp_left
    (contDiff_perturbedHolonomy c Xs W (plaquetteWord p)).contDiffAt (n := k) le_top).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_realPartCLM_le).trans
    (norm_iteratedFDeriv_perturbedHolonomy_le c Xs hX hk W (plaquetteWord p) hk)
theorem plaquetteEnergyMixedDeriv_eq_zero (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions)
    (W : TorusField n) (p : TorusPlaquette n) (l₀ : Fin k) (hl : ∀ e ∈ plaquetteWord p, c l₀ ≠ e.1) :
    plaquetteEnergyMixedDeriv c Xs W p = 0 := by
  refine CoordinateJetScaling.fullJet_eq_zero_of_update (f := perturbedPlaquetteEnergy c Xs W p) l₀ fun σ => ?_
  unfold perturbedPlaquetteEnergy plaquetteEnergy
  rw [holonomy_eq_wordHolonomy_plaquetteWord, holonomy_eq_wordHolonomy_plaquetteWord,
    wordHolonomy_perturb_update c Xs σ W _ l₀ 0 hl]
theorem fst_fst_mem_plaquetteVertices (p : TorusPlaquette n) {e : TorusBond n × Bool} (he : e ∈ plaquetteWord p) :
    e.1.1 ∈ plaquetteVertices p.1 p.2.1 p.2.2 := by
  simp only [plaquetteWord, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [plaquetteVertices]
theorem card_plaquettes_with_vertex_le [NeZero n] (y : TorusSite n) :
    (Finset.univ.filter fun p : TorusPlaquette n => y ∈ plaquetteVertices p.1 p.2.1 p.2.2).card ≤ 64 := by
  set I : Finset (Fin 4 × Fin 4 × Fin 4) := Finset.univ with hI
  set f : Fin 4 × Fin 4 × Fin 4 → TorusPlaquette n := fun q =>
    ((![y, y - unitStep n q.1, y - unitStep n q.2.1, y - unitStep n q.1 - unitStep n q.2.1] q.2.2), q.1, q.2.1)
    with hf
  have hsub : (Finset.univ.filter fun p : TorusPlaquette n => y ∈ plaquetteVertices p.1 p.2.1 p.2.2) ⊆ I.image f := by
    rintro ⟨x, μ, ν⟩ hp; have hy : y ∈ plaquetteVertices x μ ν := (Finset.mem_filter.mp hp).2
    simp only [plaquetteVertices, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨(μ, ν, 0), Finset.mem_univ _, by simp [hf]⟩
    · exact Finset.mem_image.mpr ⟨(μ, ν, 1), Finset.mem_univ _, by simp [hf]⟩
    · exact Finset.mem_image.mpr ⟨(μ, ν, 2), Finset.mem_univ _, by simp [hf]⟩
    · exact Finset.mem_image.mpr ⟨(μ, ν, 3), Finset.mem_univ _, by simp [hf, add_assoc, sub_sub]⟩
  calc _ ≤ (I.image f).card := Finset.card_le_card hsub
    _ ≤ I.card := Finset.card_image_le
    _ = 64 := by simp [hI]
theorem weighted_plaquette_estimate [NeZero n] (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (P : Finset (TorusPlaquette n)) (w : TorusPlaquette n → ℝ) (c : Fin k → TorusBond n)
    (Xs : Fin k → imaginaryQuaternions) (hX : AreUnitVectors Xs) (W : TorusField n) (hw : ∀ p, |w p| ≤ 1) :
    let S := mixedDeriv (fun U => ∑ p ∈ P, w p * plaquetteEnergy U p.1 p.2.1 p.2.2) W c Xs
    |S| ≤ 64 * (8 * letterDerivBound) ^ 4 ∧
      (S ≠ 0 → ∃ p ∈ P, w p ≠ 0 ∧ ∀ l, (c l).1 ∈ plaquetteVertices p.1 p.2.1 p.2.2) := by
  dsimp only
  rw [ResponseInTheExpansion.mixedDeriv_sum P w (fun p U => plaquetteEnergy U p.1 p.2.1 p.2.2)
    W c Xs (fun p _ => contDiff_perturbedPlaquetteEnergy c Xs W p)]
  let f (p : TorusPlaquette n) := w p * plaquetteEnergyMixedDeriv c Xs W p
  have support (p : TorusPlaquette n) (hp : f p ≠ 0) (l : Fin k) : (c l).1 ∈ plaquetteVertices p.1 p.2.1 p.2.2 := by
    by_contra h; apply hp; unfold f
    rw [plaquetteEnergyMixedDeriv_eq_zero c Xs W p l ?_, mul_zero]
    exact fun e he hce => h (by rw [hce]; exact fst_fst_mem_plaquetteVertices p he)
  refine ⟨?_, fun h => ?_⟩
  · let y := (c ⟨0, hk1⟩).1; let Q := P.filter fun p => y ∈ plaquetteVertices p.1 p.2.1 p.2.2
    have hsum : ∑ p ∈ Q, f p = ∑ p ∈ P, f p :=
      Finset.sum_subset (Finset.filter_subset _ _) fun p hp hq => by
        by_contra h; exact hq (Finset.mem_filter.mpr ⟨hp, support p h ⟨0, hk1⟩⟩)
    have hcard : Q.card ≤ 64 := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        (card_plaquettes_with_vertex_le y)
    change |∑ p ∈ P, f p| ≤ _; refine hsum ▸ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul Q _ ((8 * letterDerivBound) ^ 4) fun p _ => ?_).trans ?_
    · unfold f; rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw p)).trans (abs_plaquetteEnergyMixedDeriv_le hk1 hk c Xs hX W p)
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · obtain ⟨p, hp, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, hp, left_ne_zero_of_mul hn, support p hn⟩
end YangMills.Construction.LevelAction
namespace YangMills.Construction.WilsonDerivativeBounds
open TorusFields TorusPaths WilsonDerivatives LevelAction
theorem boundedDerivativesOfWilsonAction_holds : BoundedDerivativesOfWilsonAction := by
  refine ⟨64 * (8 * letterDerivBound) ^ 4, by positivity [one_le_letterDerivBound], fun n _ W => ⟨?_, ?_⟩⟩
  · intro k c X; simp only [wilsonAction]
    exact (ContDiff.sum fun (p : TorusPlaquette n) _ =>
      (contDiff_perturbedPlaquetteEnergy c X W p).of_le le_top).contDiffAt
  · intro k c X hk1 hk hX
    change |mixedDeriv (fun U => ∑ p ∈ plaquettesIn Finset.univ, plaquetteEnergy U p.1 p.2.1 p.2.2) W c X| ≤ _
    simpa only [one_mul] using
      (weighted_plaquette_estimate hk1 hk (plaquettesIn Finset.univ) (fun _ => 1) c X hX W (by simp)).1
end YangMills.Construction.WilsonDerivativeBounds
end
