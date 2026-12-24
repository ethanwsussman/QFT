import YangMills.Minimizers.Chains.EvaluationsOfAChain
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.ComplexifiedQuaternions
open scoped Matrix.Norms.L2Operator
abbrev ComplexQuat : Type := Matrix (Fin 2) (Fin 2) ℂ
def ofQuat (q : ℍ[ℝ]) : ComplexQuat := !![(⟨q.re, q.imI⟩ : ℂ), ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
theorem ofQuat_add (p q : ℍ[ℝ]) : ofQuat (p + q) = ofQuat p + ofQuat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofQuat, Complex.ext_iff, add_comm]
theorem ofQuat_mul (p q : ℍ[ℝ]) : ofQuat (p * q) = ofQuat p * ofQuat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofQuat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring
theorem ofQuat_one : ofQuat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofQuat, Complex.ext_iff]
theorem ofQuat_smul (r : ℝ) (q : ℍ[ℝ]) : ofQuat (r • q) = (r : ℂ) • ofQuat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofQuat, Complex.ext_iff]
def ofQuatCLM : ℍ[ℝ] →L[ℝ] ComplexQuat := LinearMap.toContinuousLinearMap
    { toFun := ofQuat
      map_add' := ofQuat_add
      map_smul' := fun r q => by
        rw [ofQuat_smul]
        rfl }
theorem ofQuat_zero : ofQuat 0 = 0 := map_zero ofQuatCLM
theorem ofQuat_star (q : ℍ[ℝ]) : ofQuat (star q) = star (ofQuat q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofQuat, Complex.ext_iff]
theorem adjugate_ofQuat (q : ℍ[ℝ]) : Matrix.adjugate (ofQuat q) = ofQuat (star q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofQuat, Matrix.adjugate_fin_two, Complex.ext_iff]
theorem det_ofQuat (q : ℍ[ℝ]) : (ofQuat q).det = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  simp [ofQuat, Matrix.det_fin_two, Complex.ext_iff, Quaternion.normSq_def', sq]
  constructor <;> ring
theorem trace_ofQuat (q : ℍ[ℝ]) : (ofQuat q).trace = ((2 * q.re : ℝ) : ℂ) := by
  simp [ofQuat, Matrix.trace_fin_two, Complex.ext_iff]; ring
theorem norm_ofQuat (q : ℍ[ℝ]) : ‖ofQuat q‖ = ‖q‖ := by
  apply (pow_left_inj₀ (norm_nonneg (ofQuat q)) (norm_nonneg q) two_ne_zero).mp
  rw [sq, ← CStarRing.norm_star_mul_self, ← ofQuat_star, ← adjugate_ofQuat, Matrix.adjugate_mul, det_ofQuat,
    norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
theorem ofQuat_mem_unitary (g : unitary ℍ[ℝ]) : ofQuat (g : ℍ[ℝ]) ∈ unitary ComplexQuat := by
  rw [Unitary.mem_iff, ← ofQuat_star, ← ofQuat_mul, ← ofQuat_mul, g.property.1, g.property.2, ofQuat_one]
  exact ⟨rfl, rfl⟩
theorem adjugate_eq_trace_smul_sub (a : ComplexQuat) : Matrix.adjugate a = a.trace • (1 : ComplexQuat) - a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
theorem adjugate_map_add (a b : ComplexQuat) : Matrix.adjugate (a + b) = Matrix.adjugate a + Matrix.adjugate b := by
  simp only [adjugate_eq_trace_smul_sub, Matrix.trace_add, add_smul, add_sub_add_comm]
theorem adjugate_map_sub (a b : ComplexQuat) : Matrix.adjugate (a - b) = Matrix.adjugate a - Matrix.adjugate b := by
  rw [adjugate_eq_trace_smul_sub, Matrix.trace_sub, sub_smul, sub_sub_sub_comm,
    adjugate_eq_trace_smul_sub a, adjugate_eq_trace_smul_sub b]
theorem adjugate_map_smul (z : ℂ) (a : ComplexQuat) : Matrix.adjugate (z • a) = z • Matrix.adjugate a := by
  simp [Matrix.adjugate_smul]
theorem adjugate_adjugate_eq_self (a : ComplexQuat) : Matrix.adjugate (Matrix.adjugate a) = a := by
  simp [Matrix.adjugate_adjugate']
-- In dimension two the adjugate is an involutive star anti-automorphism.
-- As an equivalence to the opposite algebra it is automatically isometric.
private def adjugateEquiv : ComplexQuat ≃⋆ₐ[ℂ] ComplexQuatᵐᵒᵖ where
  toFun a := MulOpposite.op a.adjugate
  invFun a := a.unop.adjugate
  left_inv := adjugate_adjugate_eq_self
  right_inv a := congrArg MulOpposite.op (adjugate_adjugate_eq_self a.unop)
  map_mul' a b := congrArg MulOpposite.op (Matrix.adjugate_mul_distrib a b)
  map_add' a b := congrArg MulOpposite.op (adjugate_map_add a b)
  map_smul' z a := congrArg MulOpposite.op (adjugate_map_smul z a)
  map_star' a := congrArg MulOpposite.op (Matrix.adjugate_conjTranspose a).symm
theorem norm_adjugate (a : ComplexQuat) : ‖Matrix.adjugate a‖ = ‖a‖ := StarAlgEquiv.norm_map adjugateEquiv a
def purePart (e : ComplexQuat) : ComplexQuat := (1 / 2 : ℂ) • (e - Matrix.adjugate e)
theorem norm_purePart_le (e : ComplexQuat) : ‖purePart e‖ ≤ ‖e‖ := by
  have h := norm_sub_le e e.adjugate; rw [norm_adjugate] at h
  rw [purePart, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]; linarith
theorem purePart_add (a b : ComplexQuat) : purePart (a + b) = purePart a + purePart b := by
  unfold purePart; rw [adjugate_map_add, add_sub_add_comm, smul_add]
theorem purePart_sub (a b : ComplexQuat) : purePart (a - b) = purePart a - purePart b := by
  unfold purePart; rw [adjugate_map_sub, sub_sub_sub_comm, smul_sub]
theorem purePart_smul (z : ℂ) (a : ComplexQuat) : purePart (z • a) = z • purePart a := by
  simp only [purePart, adjugate_map_smul, ← smul_sub, smul_comm z]
theorem purePart_ofQuat (q : ℍ[ℝ]) : purePart (ofQuat q) = ofQuat ((1 / 2 : ℝ) • (q - star q)) := by
  have h : ofQuat (q - star q) = ofQuat q - ofQuat (star q) := map_sub ofQuatCLM q (star q)
  simp only [purePart, adjugate_ofQuat, ofQuat_smul, h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
theorem trace_smul_one_eq_add_adjugate (e : ComplexQuat) : e.trace • (1 : ComplexQuat) = e + Matrix.adjugate e := by
  rw [adjugate_eq_trace_smul_sub, add_comm, sub_add_cancel]
theorem norm_trace_le (e : ComplexQuat) : ‖e.trace‖ ≤ 2 * ‖e‖ := by
  have h := norm_add_le e e.adjugate
  rw [← trace_smul_one_eq_add_adjugate, norm_smul, norm_one, mul_one, norm_adjugate] at h; rwa [two_mul]
theorem norm_det_le (e : ComplexQuat) : ‖e.det‖ ≤ ‖e‖ ^ 2 := by
  simpa only [Matrix.mul_adjugate, norm_smul, norm_one, mul_one, norm_adjugate, sq] using norm_mul_le e e.adjugate
theorem det_one_add (e : ComplexQuat) : ((1 : ComplexQuat) + e).det = 1 + (e.trace + e.det) := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
theorem purePart_eq_sub_half_trace (e : ComplexQuat) : purePart e = e - (e.trace / 2) • (1 : ComplexQuat) := by
  rw [purePart, adjugate_eq_trace_smul_sub]; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring
abbrev principalSqrt (w : ℂ) : ℂ := Complex.sqrt w
theorem principalSqrt_sq (w : ℂ) : principalSqrt w ^ 2 = w := by simp [principalSqrt, Complex.sqrt]
theorem principalSqrt_ne_zero {w : ℂ} (hw : w ≠ 0) : principalSqrt w ≠ 0 :=
  fun h => hw (by simpa [h] using (principalSqrt_sq w).symm)
theorem principalSqrt_ofReal_sq {x : ℝ} (hx : 0 ≤ x) : principalSqrt ((x ^ 2 : ℝ) : ℂ) = (x : ℂ) := by
  conv_rhs => rw [← Real.sqrt_sq hx, Real.sqrt_eq_rpow, Complex.ofReal_cpow (sq_nonneg x)]
  simp [principalSqrt, Complex.sqrt, one_div]
-- Normalize on the invertible locus and keep determinant one also at singular inputs.
def unitPart (q : ComplexQuat) : ComplexQuat := if q.det = 0 then 1 else (principalSqrt q.det)⁻¹ • q

theorem norm_principalSqrt_sub_real_le (z : ℂ) (r : ℝ) : r * ‖principalSqrt z - r‖ ≤ ‖z - (r : ℂ) ^ 2‖ := by
  have hre : 0 ≤ (principalSqrt z).re := by rw [principalSqrt, Complex.sqrt, Complex.cpow_inv_two_re]; positivity
  have h : r ≤ ‖principalSqrt z + r‖ :=
    le_trans (by rw [Complex.add_re, Complex.ofReal_re]; linarith) (Complex.re_le_norm _)
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq ?_
  rw [← norm_mul, ← sq_sub_sq, principalSqrt_sq]

theorem norm_invSqrt_one_add_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(principalSqrt (1 + w))⁻¹ - 1 + w / 2‖ ≤ 2 * ‖w‖ ^ 2 := by
  set z := principalSqrt (1 + w)
  have hz : z ^ 2 = 1 + w := principalSqrt_sq _
  have h : 1 / 2 ≤ ‖z‖ ^ 2 := by
    rw [← norm_pow, hz]
    have hlo := norm_sub_norm_le (1 : ℂ) (1 + w); simp at hlo; linarith
  have hpos : 0 < ‖z‖ := by nlinarith [norm_nonneg z]
  have hi : ‖z⁻¹‖ ≤ 3 / 2 := by
    rw [norm_inv, inv_le_comm₀ hpos (by norm_num)]; norm_num; nlinarith
  have e : z⁻¹ - 1 + w / 2 = (z⁻¹ + 1 / 2) * (z - 1) ^ 2 := by
    rw [show w = z ^ 2 - 1 by rw [hz]; ring]
    field_simp [norm_pos_iff.mp hpos]; ring
  rw [e, norm_mul, norm_pow]
  have hb : ‖z⁻¹ + 1 / 2‖ ≤ 2 := (norm_add_le_of_le hi (show ‖(1 : ℂ) / 2‖ ≤ 1 / 2 by simp)).trans (by norm_num)
  exact mul_le_mul hb
    (pow_le_pow_left₀ (norm_nonneg _) (show ‖principalSqrt (1 + w) - 1‖ ≤ ‖w‖ by
      simpa [add_sub_cancel_left] using norm_principalSqrt_sub_real_le (1 + w) 1) 2) (by positivity) (by norm_num)
theorem det_one_add_ne_zero_of_norm_lt_one {e : ComplexQuat} (he : ‖e‖ < 1) : ((1 : ComplexQuat) + e).det ≠ 0 := by
  rw [← sub_neg_eq_add]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.oneSub (-e) (by rwa [norm_neg])).isUnit).ne_zero
theorem norm_unitPart_one_add_sub_le {e : ComplexQuat} (he : ‖e‖ ≤ 1 / 8) :
    ‖unitPart (1 + e) - 1 - purePart e‖ ≤ 17 * ‖e‖ ^ 2 := by
  have hne := det_one_add_ne_zero_of_norm_lt_one (lt_of_le_of_lt he (by norm_num))
  set w : ℂ := e.trace + e.det with hw
  have he0 := norm_nonneg e
  have hw3 : ‖w‖ ≤ 9 / 4 * ‖e‖ := by nlinarith [norm_add_le e.trace e.det, norm_trace_le e, norm_det_le e]
  have hw2 : ‖w‖ ≤ 1 / 2 := by linarith
  have h1 := norm_invSqrt_one_add_sub_le hw2
  set ε : ℂ := (principalSqrt (1 + w))⁻¹ - 1 + w / 2 with hε
  have hinv : (principalSqrt (1 + w))⁻¹ = 1 - w / 2 + ε := hε.symm ▸ (by ring)
  have h2 : unitPart (1 + e) - 1 - purePart e =
      ε • (1 : ComplexQuat) + (-(e.det / 2)) • (1 : ComplexQuat) + (ε - w / 2) • e := by
    rw [unitPart, if_neg hne, det_one_add, ← hw, hinv, purePart_eq_sub_half_trace, hw]; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h3 : ‖ε • (1 : ComplexQuat)‖ ≤ 11 * ‖e‖ ^ 2 := by
    rw [norm_smul, norm_one, mul_one]; nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw3 2]
  have h4 : ‖(-(e.det / 2)) • (1 : ComplexQuat)‖ ≤ ‖e‖ ^ 2 / 2 := by
    simpa [norm_smul, norm_div] using div_le_div_of_nonneg_right (norm_det_le e) (show (0:ℝ) ≤ 2 by norm_num)
  have h5 : ‖(ε - w / 2) • e‖ ≤ 4 * ‖e‖ ^ 2 := by
    have herr : ‖ε‖ ≤ 11 * ‖e‖ ^ 2 := by simpa [norm_smul] using h3
    have hw' : ‖w / 2‖ ≤ 9 / 4 * ‖e‖ / 2 := by
      simpa [norm_div] using div_le_div_of_nonneg_right hw3 (show (0:ℝ) ≤ 2 by norm_num)
    rw [norm_smul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_sub_le_of_le herr hw']) he0
  rw [h2]; exact (norm_add_le_of_le (norm_add_le_of_le h3 h4) h5).trans (by nlinarith [sq_nonneg ‖e‖])
end YangMills.Construction.ComplexifiedQuaternions

namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
section Plain
variable {E : Type} [AddCommMonoid E] [Module ℝ E]
def bondLineAverage {j : ℕ} (f : F.Site j → Fin 4 → E) (c : F.Site (j + 1) × Fin 4) : E :=
  (1 / (F.blockSide : ℝ) ^ 4) • ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide,
    f (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2
def nestedAverage (f : F.Site 0 → Fin 4 → E) : (j : ℕ) → F.Site j → Fin 4 → E
  | 0 => f
  | j + 1 => fun y i => bondLineAverage (nestedAverage f j) (y, i)
end Plain
theorem nestedAverage_nonneg {g0 : F.Site 0 → Fin 4 → ℝ} (h : ∀ x i, 0 ≤ g0 x i) :
    ∀ j x i, 0 ≤ nestedAverage g0 j x i := fun j => by
  induction j with
  | zero => exact h
  | succ j ih => exact fun y i => lineBlockAverage_nonneg ih (y, i)
def patchFrameForm (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) {j : ℕ} (f : F.Site j → Fin 4 → ℍ[ℝ]) :
    F.Site j → Fin 4 → ℍ[ℝ] := fun x i => adjointAction (GaugeMap.frameChange S V z (baseSite x))⁻¹ (f x i)
def patchNestedAverageStatement : Prop :=
  ∃ (C c : ℝ) (L1 : ℕ), 0 < C ∧ 0 < c ∧ OnLargeColdTopFields L1 c fun F S s V =>
      ∀ z ∈ S, ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, ∀ k, k ≤ F.top → ∀ b ∈ innerBonds S k,
        enclosingCell b.1 ∈ cellBall S z 10 → enclosingCell (b.1 + unitStep k b.2) ∈ cellBall S z 10 →
        ‖patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) k) b.1 b.2 -
            nestedAverage (patchFrameForm S V z (fun x i => ((u x i : imaginaryQuaternions) : ℍ[ℝ]))) k b.1 b.2‖ ≤
          C * s * (1 / (F.blockSide : ℝ)) ^ (F.top - k) *
            nestedAverage (fun x i => ‖((u x i : imaginaryQuaternions) : ℍ[ℝ])‖) k b.1 b.2

def sliceFormCurlBoundStatement : Prop :=
  UniformColdEstimate fun C F S _ V =>
    OnClassWeights F fun p w =>
      ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) u →
        cellwiseL4Norm S (w 0) (fun x i => (u x i : ℍ[ℝ])) + weightedBondL2Norm S (fun x => w 0 x / scaleRadius F 0 p x)
            (fun x i => (u x i : ℍ[ℝ])) ≤
        C * (Real.sqrt (∑ q ∈ plaquettesOver S S 0, (w 0 q.1 * ‖linearizedCurl (referenceFieldChain S V 0) u q‖) ^ 2) +
            Real.sqrt (∑ b ∈ innerBonds S F.top, (w F.top b.1 *
              ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top b.1 b.2‖) ^ 2))

def gaugeFormCurlBoundStatement : Prop :=
  UniformColdEstimate fun C F S s V =>
    OnClassWeights F fun p w =>
      ∀ (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (v : F.Site 0 → Fin 4 → ℍ[ℝ]),
        (∀ b ∈ innerBonds S 0, formPlusGaugeDiff S V u b.1 b.2 = v b.1 b.2) → cellwiseL4Norm S (w 0) v +
          weightedBondL2Norm S (fun x => w 0 x / scaleRadius F 0 p x)
            v ≤
        C * (Real.sqrt (∑ q ∈ plaquettesOver S S 0, (w 0 q.1 * ‖linearizedCurl (referenceFieldChain S V 0) u q‖) ^ 2) +
            Real.sqrt (∑ b ∈ innerBonds S F.top, (w F.top b.1 *
              ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top b.1 b.2‖) ^ 2)) +
        C * s * cellwiseL4Norm S (w 0) (fun x i => (u x i : ℍ[ℝ]))

def covariantDiffNearlyFlatStatement : Prop :=
  UniformColdEstimate fun C F S s V =>
    OnClassWeights F fun _ w =>
      ∀ (ξ : F.Site 0 → ℍ[ℝ]) (v : F.Site 0 → Fin 4 → imaginaryQuaternions), GaugeMap.CellMeanFree S V ξ →
        (∀ x i, ((v x i : imaginaryQuaternions) : ℍ[ℝ]) = covariantDiff (referenceFieldChain S V 0) ξ x i) →
        Real.sqrt (∑ q ∈ plaquettesOver S S 0, (w 0 q.1 * ‖linearizedCurl (referenceFieldChain S V 0) v q‖) ^ 2) +
          Real.sqrt (∑ c ∈ innerBonds S F.top, (w F.top c.1 *
            ‖linearPart (referenceFieldChain S V) (baseOnlyChart v) F.top c.1 c.2‖) ^ 2) ≤
        C * s * cellwiseL4Norm S (w 0) (fun x i => v x i) ∧ Real.sqrt (∑ z ∈ S, cellSiteNorm 4 S (w 0) ξ z ^ 2) ≤
          C * (GaugeMap.cellSideLength F : ℝ) * cellwiseL4Norm S (w 0) (fun x i => v x i)

/-- The exact component of the decomposition is also a bounded projection
in every admissible exponential weight. -/
def sliceDecompositionStatement : Prop :=
  UniformColdEstimate fun C F S _ V =>
    ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions,
      ∃ (u₁ : F.Site 0 → Fin 4 → imaginaryQuaternions) (ξ : F.Site 0 → ℍ[ℝ]),
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) u₁ ∧ GaugeMap.CellMeanFree S V ξ ∧
      (∀ x, (ξ x).re = 0) ∧ (∀ x i, ((u x i : imaginaryQuaternions) : ℍ[ℝ]) =
        u₁ x i + covariantDiff (referenceFieldChain S V 0) ξ x i) ∧
      ∀ (φ : F.Cell → ℝ) (δ : ℝ) (p : F.Site 0), 0 ≤ δ → δ ≤ 1 / 8 → (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') →
        weightedNorm S (referenceFieldChain S V) (baseOnlyChart fun x i => u x i - u₁ x i) (classWeight F φ 0 p) ≤
          C * cellwiseL4Norm S (classWeight F φ 0 p 0) (covariantDiff (referenceFieldChain S V 0)
            (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun x i => u x i))

def sliceNormRadiusBoundStatement : Prop := ∀ a : ℝ, 0 < a → UniformColdEstimate fun Ca F S _ V =>
    OnClassWeights F fun p w =>
      ∀ U : ChainChart F, GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) U.fine →
        weightedNorm S (referenceFieldChain S V) U w + weightedBondL2Norm S (fun x => w 0 x / scaleRadius F 0 p x)
            (fun x i => U.fine x i) ≤
          Ca * Real.sqrt (quadraticFormNormSq a S (referenceFieldChain S V) U w)

def gaugeMapDifferenceNearCellStatement : Prop :=
  UniformColdEstimate fun C F S _ V =>
    ∀ (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (M : ℝ), 0 ≤ M →
      (∀ z ∈ S, localNorm S (referenceFieldChain S V) (baseOnlyChart u) (constOneWeights F) z ≤ M) → ∀ z₀ ∈ S,
      Real.sqrt (Real.sqrt (∑ b ∈ bondsOver S {z₀} 0, ‖covariantDiff (referenceFieldChain S V 0)
          (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) fun x i => u x i) b.1 b.2‖ ^ 4)) ≤
        C * M

def minimalChartSizesStatement : Prop := ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, 0 < Ca ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ r0 : ℝ, 0 < r0 ∧ OnColdTopFields L r0 fun F m S r V =>
    ∃ U : ChainChart F, chartAction a S (referenceFieldChain S V) U V = minimalAction a S F.top V ∧
    ∀ z ∈ S, localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ Ca * r

open YangMills.Construction.GaugeMap
def ReferenceFormWeightedEstimate (a θ δ Ca : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∀ (φ : F.Cell → ℝ) (p : F.Site 0) (θ' : ℝ), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
    (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') →
    ∀ (U : ChainChart F) (B : ℝ), 0 ≤ B → GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) U.fine →
      (∀ A : ChainChart F, GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) A.fine →
        |referenceSecondDeriv a S (referenceFieldChain S V) V U A| ≤
          B * weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p))) →
      weightedNorm S (referenceFieldChain S V) U (classWeight F φ θ' p) ≤ Ca * B
def ReferenceFormWeightedEstimateHolds (a θ δ Ca : ℝ) : Prop := ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
    OnColdTopFields L c fun F m S s V => ReferenceFormWeightedEstimate a θ δ Ca S V
def weightedSliceEstimateStatement : Prop := ∀ a : ℝ, 0 < a → ∃ θ δ Cₐ : ℝ, 0 <
    θ ∧ θ ≤ 1 / 8 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Cₐ ∧ ReferenceFormWeightedEstimateHolds a θ δ Cₐ

def sliceCriticalImpliesCriticalStatement : Prop :=
  ∀ a del θ : ℝ, 0 < a → 0 < del → del ≤ 1 / 8 → 0 < θ → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
    OnRegularBlockFrames L fun F m S =>
      ∀ (s : ℝ) (V W : F.GaugeField F.top), 0 < s → s ≤ c → IsCold S F.top s V →
        ∀ U : ChainChart F, WeightedChartBound S (referenceFieldChain S V) U del θ c →
          (∀ A : ChainChart F, GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) A.fine →
            IsStationaryAlong a S (referenceFieldChain S V) W U A) →
          ∀ A : ChainChart F, IsStationaryAlong a S (referenceFieldChain S V) W U A

open scoped Matrix.Norms.L2Operator
open ComplexifiedQuaternions
def ofUnit (g : UnitQuaternion) : ComplexQuat := ofQuat (g : ℍ[ℝ])
theorem ofUnit_mul (g h : UnitQuaternion) : ofUnit (g * h) = ofUnit g * ofUnit h := by simp [ofUnit, ofQuat_mul]
theorem ofUnit_one : ofUnit 1 = 1 := by simp [ofUnit, ofQuat_one]
theorem ofUnit_inv (g : UnitQuaternion) : ofUnit g⁻¹ = Matrix.adjugate (ofUnit g) := (adjugate_ofQuat (g : ℍ[ℝ])).symm
theorem det_ofUnit (g : UnitQuaternion) : (ofUnit g).det = 1 := by
  simp [ofUnit, det_ofQuat, CStarRing.norm_coe_unitary]
theorem ofUnit_inv_mul (g : UnitQuaternion) : ofUnit g⁻¹ * ofUnit g = 1 := by
  rw [← ofUnit_mul, inv_mul_cancel, ofUnit_one]
theorem ofUnit_mul_inv (g : UnitQuaternion) : ofUnit g * ofUnit g⁻¹ = 1 := by
  rw [← ofUnit_mul, mul_inv_cancel, ofUnit_one]
theorem norm_ofUnit_mul (g : UnitQuaternion) (e : ComplexQuat) : ‖ofUnit g * e‖ = ‖e‖ :=
  CStarRing.norm_coe_unitary_mul ⟨_, ofQuat_mem_unitary g⟩ e
theorem norm_mul_ofUnit (g : UnitQuaternion) (e : ComplexQuat) : ‖e * ofUnit g‖ = ‖e‖ :=
  CStarRing.norm_mul_coe_unitary e ⟨_, ofQuat_mem_unitary g⟩
def conjByUnit (g : UnitQuaternion) (e : ComplexQuat) : ComplexQuat := ofUnit g * e * ofUnit g⁻¹
theorem norm_conjByUnit (g : UnitQuaternion) (e : ComplexQuat) : ‖conjByUnit g e‖ = ‖e‖ := by
  rw [conjByUnit, norm_mul_ofUnit, norm_ofUnit_mul]
theorem purePart_conjByUnit (g : UnitQuaternion) (e : ComplexQuat) :
    purePart (conjByUnit g e) = conjByUnit g (purePart e) := by
  simp only [conjByUnit, ofUnit_inv, purePart, Matrix.adjugate_mul_distrib, adjugate_adjugate_eq_self,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
def ofQuatRingHom : ℍ[ℝ] →+* ComplexQuat where
  toFun := ofQuat
  map_one' := ofQuat_one
  map_mul' := ofQuat_mul
  map_zero' := ofQuat_zero
  map_add' := ofQuat_add
theorem ofQuat_sum {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]) : ofQuat (∑ i ∈ s, f i) = ∑ i ∈ s, ofQuat (f i) :=
  map_sum ofQuatRingHom f s
theorem ofQuat_exp (w : ℍ[ℝ]) : ofQuat (NormedSpace.exp w) = NormedSpace.exp (ofQuat w) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ofQuatRingHom ofQuatCLM.continuous w (by
    rw [NormedSpace.expSeries_radius_eq_top ℝ ℍ[ℝ]]
    exact edist_lt_top _ _)
theorem unitPart_ofQuat (q : ℍ[ℝ]) : unitPart (ofQuat q) = ofUnit (polarUnit q) := by
  by_cases h : q = 0
  · simp [unitPart, polarUnit, h, ofQuat_zero, ofUnit_one]
  · have hn : 0 < ‖q‖ := norm_pos_iff.2 h
    have hd : (ofQuat q).det ≠ 0 := by rw [det_ofQuat]; exact_mod_cast (pow_ne_zero 2 hn.ne')
    rw [unitPart, if_neg hd, det_ofQuat, principalSqrt_ofReal_sq hn.le]
    simp only [polarUnit, dif_neg h, ofUnit, ofQuat_smul, Complex.ofReal_inv]
structure ComplexChainChart (F : BlockFrame) where
  re : ChainChart F
  im : ChainChart F
def complexifiedImaginary (a b : imaginaryQuaternions) : ComplexQuat :=
  ofQuat (a : ℍ[ℝ]) + Complex.I • ofQuat (b : ℍ[ℝ])
-- Exponentiating the traceless part gives an entire extension with determinant one.
def unitExp (e : ComplexQuat) : ComplexQuat := NormedSpace.exp (purePart e)
abbrev BlockFrame.ComplexField (F : BlockFrame) (j : ℕ) : Type := F.Site j → Fin 4 → ComplexQuat
def complexLinkValue {j : ℕ} (X : F.ComplexField j) (x : F.Site j) (st : PathStep) : ComplexQuat :=
  if st.2 then X x st.1 else Matrix.adjugate (X (x - unitStep j st.1) st.1)
def complexPathHolonomy {j : ℕ} (X : F.ComplexField j) : F.Site j → List PathStep → ComplexQuat
  | _, [] => 1
  | x, st :: r => complexLinkValue X x st * complexPathHolonomy X (x + stepDisplacement j st) r
def contourWeight (F : BlockFrame) : ℂ := ((1 / (24 * (F.blockSide : ℝ) ^ 4) : ℝ) : ℂ)
def complexContourAverage {j : ℕ} (X : F.ComplexField j) (c : F.Site (j + 1) × Fin 4) : ComplexQuat :=
  contourWeight F • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    complexPathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2)
def complexRelativePathAverage {j : ℕ} (X : F.ComplexField j) (R : F.GaugeField j) (y : F.Site (j + 1)) : ComplexQuat :=
  contourWeight F • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    complexPathHolonomy X (refineSite y) (axisPath h π) * ofUnit (pathHolonomy R (refineSite y) (axisPath h π))⁻¹
def complexBalancingGauge {j : ℕ} (X : F.ComplexField j) (R : F.GaugeField j) (y : F.Site (j + 1)) : ComplexQuat :=
  Matrix.adjugate (unitPart (complexRelativePathAverage X R y))
def complexGaugedContourAverage {j : ℕ} (X : F.ComplexField j) (k : F.Site (j + 1) → ComplexQuat)
    (c : F.Site (j + 1) × Fin 4) : ComplexQuat :=
  k c.1 * complexContourAverage X c * Matrix.adjugate (k (c.1 + unitStep (j + 1) c.2))
def complexChartField (R : F.FieldChain) (W : ComplexChainChart F) : (j : ℕ) → F.ComplexField j
  | 0 => fun x i => unitExp (complexifiedImaginary (W.re.fine x i) (W.im.fine x i)) * ofUnit (R 0 x i)
  | j + 1 => fun y i =>
      unitExp (complexifiedImaginary (W.re.coarse j y i) (W.im.coarse j y i)) * ofUnit (referenceDefect R j (y, i)) *
      unitPart (complexGaugedContourAverage (complexChartField R W j)
        (complexBalancingGauge (complexChartField R W j) (R j)) (y, i))
def complexifyField {j : ℕ} (X : F.GaugeField j) : F.ComplexField j := fun x i => ofUnit (X x i)
def complexFieldChain (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top) :
    (j : ℕ) → F.ComplexField j := by
  classical exact Function.update (complexChartField R W) F.top (complexifyField V)
def complexBalancingGauges (R : F.FieldChain) (W : ComplexChainChart F) : (j : ℕ) → F.Site j → ComplexQuat
  | 0 => fun _ => 1
  | j + 1 => complexBalancingGauge (complexChartField R W j) (R j)
def topBondGaugedAverage (R : F.FieldChain) (W : ComplexChainChart F) (e : F.Site F.top × Fin 4) :
    ComplexifiedQuaternions.ComplexQuat := complexGaugedContourAverage (complexChartField R W F.depth)
    (complexBalancingGauge (complexChartField R W F.depth) (R F.depth)) e
def complexBlockFit (m X' : ComplexQuat) : ℂ := principalSqrt m.det - (m * Matrix.adjugate X').trace / 2
def complexPlaquetteHolonomy {j : ℕ} (X : F.ComplexField j) (p : F.Site j × Fin 4 × Fin 4) : ComplexQuat :=
  complexPathHolonomy X p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
def complexPlaquetteTerm (X : F.ComplexField 0) (p : F.Site 0 × Fin 4 × Fin 4) : ℂ :=
  1 - (complexPlaquetteHolonomy X p).trace / 2
def complexBondTerm (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top) (j : ℕ)
    (c : F.Site (j + 1) × Fin 4) : ℂ := complexBlockFit (complexGaugedContourAverage
    (complexFieldChain R W V j) (complexBalancingGauges R W (j + 1)) c) (complexFieldChain R W V (j + 1) c.1 c.2)
def complexCellTerms (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top)
    (z : F.Cell) : ℂ := ∑ p ∈ plaquettesOver S {z} 0, complexPlaquetteTerm (complexChartField R W 0) p +
    (a : ℂ) * ∑ j ∈ Finset.range F.top, ∑ c ∈ bondsOver S {z} (j + 1), complexBondTerm R W V j c
def realChart (U : ChainChart F) : ComplexChainChart F := ⟨U, ⟨fun _ _ => 0, fun _ _ _ => 0⟩⟩
theorem complexLinkValue_complexify {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (st : PathStep) :
    complexLinkValue (complexifyField X) x st = ofUnit (linkValue X x st) := by
  by_cases h : st.2 <;> simp [complexLinkValue, linkValue, h, complexifyField, ofUnit_inv]
theorem complexPathHolonomy_complexify {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (l : List PathStep) :
    complexPathHolonomy (complexifyField X) x l = ofUnit (pathHolonomy X x l) := by
  induction l generalizing x with
  | nil => simp [complexPathHolonomy, pathHolonomy, ofUnit_one]
  | cons st r ih => simp only [complexPathHolonomy, pathHolonomy, complexLinkValue_complexify, ih, ofUnit_mul]
theorem complexContourAverage_complexify {j : ℕ} (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    complexContourAverage (complexifyField X) c = ofQuat (contourAverage X c) := by
  simp only [complexContourAverage, contourAverage, ofQuat_smul, ofQuat_sum, complexPathHolonomy_complexify,
    contourWeight, ofUnit]
theorem complexRelativePathAverage_complexify {j : ℕ} (X R : F.GaugeField j) (y : F.Site (j + 1)) :
    complexRelativePathAverage (complexifyField X) R y = ofQuat (relativePathAverage X R y) := by
  simp only [complexRelativePathAverage, relativePathAverage, ofQuat_smul, ofQuat_sum,
    complexPathHolonomy_complexify, contourWeight, ← ofUnit_mul]
  rfl
theorem complexBalancingGauge_complexify {j : ℕ} (X R : F.GaugeField j) (y : F.Site (j + 1)) :
    complexBalancingGauge (complexifyField X) R y = ofUnit (balancingGauge X R y) := by
  simp only [complexBalancingGauge, balancingGauge, complexRelativePathAverage_complexify, unitPart_ofQuat, ofUnit_inv]
theorem complexGaugedContourAverage_complexify {j : ℕ} (X : F.GaugeField j) (k : F.Site (j + 1) → UnitQuaternion)
    (c : F.Site (j + 1) × Fin 4) : complexGaugedContourAverage (complexifyField X) (fun y => ofUnit (k y)) c =
      ofQuat (gaugedContourAverage X k c) := by
  simp only [complexGaugedContourAverage, gaugedContourAverage, complexContourAverage_complexify, ofQuat_mul]
  show _ = ofUnit _ * _ * ofUnit _; rw [ofUnit_inv]
theorem complexifiedImaginary_zero (a : imaginaryQuaternions) :
    complexifiedImaginary a 0 = ofQuat (a : ℍ[ℝ]) := by simp [complexifiedImaginary, ofQuat_zero]
theorem purePart_ofQuat_imaginary (w : imaginaryQuaternions) : purePart (ofQuat (w : ℍ[ℝ])) = ofQuat (w : ℍ[ℝ]) := by
  simp [purePart_eq_sub_half_trace, trace_ofQuat, show (w : ℍ[ℝ]).re = 0 from w.2]
theorem unitExp_complexifiedImaginary_zero (a : imaginaryQuaternions) :
    unitExp (complexifiedImaginary a 0) = ofUnit (expUnit a) := by
  rw [unitExp, complexifiedImaginary_zero, purePart_ofQuat_imaginary]; exact (ofQuat_exp _).symm
theorem complexChartField_realChart (R : F.FieldChain) (U : ChainChart F) (j : ℕ) :
    complexChartField R (realChart U) j = complexifyField (chartField R U j) := by
  induction j with
  | zero =>
    funext x i
    simp [complexChartField, realChart, chartField, complexifyField, unitExp_complexifiedImaginary_zero, ofUnit_mul]
  | succ j ih =>
    funext y i; change _ = ofUnit (chartField R U (j + 1) y i)
    simp only [complexChartField, chartField, ih, ofUnit_mul]
    rw [funext (complexBalancingGauge_complexify (chartField R U j) (R j)),
      complexGaugedContourAverage_complexify, unitPart_ofQuat]
    simp only [realChart, unitExp_complexifiedImaginary_zero]

def complexTwistedTop {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (ζ : Fin k → ℂ) (V : F.GaugeField F.top) : F.ComplexField F.top :=
  fun y i => NormedSpace.exp (∑ l, if c l = (y, i) then
      ζ l • ComplexifiedQuaternions.ofQuat (X l : ℍ[ℝ]) else 0) * ofUnit (V y i)
def complexChainOverTop (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top) :
    (j : ℕ) → F.ComplexField j := by
  classical exact Function.update (complexChartField R W) F.top T
def complexBondTermOverTop (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top) (j : ℕ)
    (c : F.Site (j + 1) × Fin 4) : ℂ := complexBlockFit (complexGaugedContourAverage
    (complexChainOverTop R W T j) (complexBalancingGauges R W (j + 1)) c) (complexChainOverTop R W T (j + 1) c.1 c.2)
def complexTotalOverTop (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (T : F.ComplexField F.top) : ℂ := ∑ p ∈ innerPlaquettes S 0, complexPlaquetteTerm (complexChartField R W 0) p +
    (a : ℂ) * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1), complexBondTermOverTop R W T j c
def complexSpan {m : ℕ} (A : Fin m → ChainChart F) (t : Fin m → ℂ) : ComplexChainChart F :=
  ⟨chartShiftAlong (zeroChart F) A fun l => (t l).re, chartShiftAlong (zeroChart F) A fun l => (t l).im⟩
def complexChartMove (W : ComplexChainChart F) (A : ChainChart F) (τ : ℂ) : ComplexChainChart F :=
  ⟨chartMove W.re A τ.re, chartMove W.im A τ.im⟩
def complexChartSub (W W' : ComplexChainChart F) : ComplexChainChart F :=
  ⟨chartMove W.re W'.re (-1), chartMove W.im W'.im (-1)⟩
def complexFirstVariation (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (T : F.ComplexField F.top) (A : ChainChart F) : ℂ :=
  deriv (fun τ : ℂ => complexTotalOverTop a S R (complexChartMove W A τ) T) 0
def complexReferenceSecondDeriv (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (W : ComplexChainChart F) (A : ChainChart F) : ℂ :=
  (referenceSecondDeriv a S R V W.re A : ℂ) + Complex.I * (referenceSecondDeriv a S R V W.im A : ℂ)
def complexSupWeightedNorm (S : Finset F.Cell) (δ : ℝ) (R : F.FieldChain) (W : ComplexChainChart F) : ℝ :=
  supWeightedNorm S δ R W.re + supWeightedNorm S δ R W.im
def complexWeightedNorm (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (w : F.SiteWeights) : ℝ :=
  weightedNorm S R W.re w + weightedNorm S R W.im w
structure TwistedTotalBounds (a θ δ Ca c C s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : Prop where
  analytic : ∀ (m : ℕ) (A : Fin m → ChainChart F) (t : Fin m → ℂ) (ζ : Fin k → ℂ),
    complexSupWeightedNorm S δ (referenceFieldChain S V) (complexSpan A t) ≤ c → ∑ l, ‖ζ l‖ ≤ c →
    AnalyticAt ℂ (fun q : (Fin m → ℂ) × (Fin k → ℂ) =>
      complexTotalOverTop a S (referenceFieldChain S V) (complexSpan A q.1) (complexTwistedTop b X q.2 V)) (t, ζ)
  lipschitz : ∀ (W W' : ComplexChainChart F) (ζ : Fin k → ℂ),
    complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c →
    complexSupWeightedNorm S δ (referenceFieldChain S V) W' ≤ c → ∑ l, ‖ζ l‖ ≤ c →
    ∀ (φ : F.Cell → ℝ) (θ' : ℝ) (p : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
      (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') → ∀ A : ChainChart F,
      ‖complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ V) A -
          complexFirstVariation a S (referenceFieldChain S V) W' (complexTwistedTop b X ζ V) A -
          complexReferenceSecondDeriv a S (referenceFieldChain S V) V (complexChartSub W W') A‖ ≤
        C * (complexSupWeightedNorm S δ (referenceFieldChain S V) W +
            complexSupWeightedNorm S δ (referenceFieldChain S V) W' + ∑ l, ‖ζ l‖) *
          complexWeightedNorm S (referenceFieldChain S V) (complexChartSub W W') (classWeight F φ θ' p) *
          weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p))
  localTwist : ∀ (W : ComplexChainChart F) (ζ ζ' : Fin k → ℂ) (l : Fin k),
    complexSupWeightedNorm S δ (referenceFieldChain S V) W ≤ c → ∑ l, ‖ζ l‖ ≤ c → ∑ l, ‖ζ' l‖ ≤ c →
    (∀ l', l' ≠ l → ζ l' = ζ' l') → ∀ A : ChainChart F,
      ‖complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ V) A -
          complexFirstVariation a S (referenceFieldChain S V) W (complexTwistedTop b X ζ' V) A‖ ≤
        C * ‖ζ l - ζ' l‖ * localNorm S (referenceFieldChain S V) A (constOneWeights F) (b l).1
  twistSource : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ ≤ c →
    ∀ (A : ChainChart F) (p : F.Site 0) (y0 : F.Cell) (θ' : ℝ), θ' = θ ∨ θ' = 0 →
      ‖complexFirstVariation a S (referenceFieldChain S V) (realChart (zeroChart F)) (complexTwistedTop b X ζ V) A -
        complexFirstVariation a S (referenceFieldChain S V) (realChart (zeroChart F)) (complexTwistedTop b X 0 V) A‖ ≤
        Ca * (∑ l, ‖ζ l‖) * weightedNorm S (referenceFieldChain S V) A (invertedWeights (decayWeights F δ θ' p y0))

def rotatedTopTaylorBoundsStatement : Prop := ∀ a θ δ : ℝ, 0 < a → 0 ≤ θ → θ ≤ 1 / 8 →
    0 < δ → δ ≤ 1 / 8 → ∃ Ca : ℝ, 0 < Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    OnColdTopFields L c fun F m S s V => ∀ (k : ℕ) (b : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), AreUnitVectors X → TwistedTotalBounds a θ δ Ca c C s S V b X

def IsInnerOffset (L n : ℕ) (r : ℕ) (j : ℕ) (p : Fin 4 → ℤ) : Prop :=
  ∀ i, (L : ℤ) ^ j * |p i| ≤ ((r : ℤ) - 100) * (L : ℤ) ^ n
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.ComplexLevels
open BlockAverages ComplexRemainders ComplexContours
variable {F : BlockFrame} {j : ℕ}
theorem complexPathHolonomy_congr {X X' : F.ComplexField j} {x : F.Site j} {l : List PathStep} (hX : PathBondsSatisfy
    (fun b i => X b i = X' b i) x l) : complexPathHolonomy X x l = complexPathHolonomy X' x l := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih =>
    simp only [complexPathHolonomy]; rw [ih hX.2]; congr 1
    have h1 := hX.1
    rcases hs : st.2 with _ | _
    · simp only [crossedBond, hs, Bool.false_eq_true, if_false] at h1
      simp only [complexLinkValue, hs, Bool.false_eq_true, if_false, h1]
    · simp only [crossedBond, hs, if_true] at h1; simp only [complexLinkValue, hs, if_true, h1]
end YangMills.Construction.ComplexLevels
end
