import YangMills.StepBounds.GaugeCovariance

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Quiet
open scoped Topology Classical
open Tower Matrices Filter GaugeChangeHessian FibreActionProof CompactPointChain
open TheStatementsProvedTogether

variable {L n k : ℕ}
section
open Matrix

section
variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]

theorem saddle_real (Φ : LevelForms L n k ≃ₗ[ℝ] (I → ℝ)) (Ψ : edgeFormSpace L n k k ≃ₗ[ℝ] (T → ℝ))
    (hp : ∀ ξ ξ', levelPairing (formValues ξ) (formValues ξ') = Φ ξ ⬝ᵥ Φ ξ')
    (ht : ∀ μ μ' : edgeFormSpace L n k k, (edgeFormPairing (μ : Edge L n k k → ComplexMatrix2)
      (μ' : Edge L n k k → ComplexMatrix2)).re = Ψ μ ⬝ᵥ Ψ μ')
    (X : LevelForms L n k →ₗ[ℝ] LevelForms L n k) (M : LevelForms L n k →ₗ[ℝ] edgeFormSpace L n k k)
    (H : Matrix I I ℝ) (Q : Matrix T I ℝ) (hX : ∀ ξ, Φ (X ξ) = H *ᵥ Φ ξ) (hM : ∀ ξ, Ψ (M ξ) = Q *ᵥ Φ ξ) :
    |levelSaddleDet X M| = |(fromBlocks H Qᵀ Q 0).det| := by
  have hA : LevelFormsEuclidean L n k := PauliCoordinates.euclidean Φ
    (fun ξ η => levelPairing (formValues ξ) (formValues η)) hp
  have hC : EdgeFormsEuclidean L n k k := PauliCoordinates.euclidean Ψ (fun f g => (edgeFormPairing f.val g.val).re) ht
  have := hA.1
  have := hC.1
  letI := hA.2.choose.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore hA.2.choose.toCore
  letI := hC.2.choose.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore hC.2.choose.toCore
  have hi (x y) : inner ℝ x y = Φ x ⬝ᵥ Φ y := (hA.2.choose_spec x y).trans (hp x y)
  have ht' (x y) : inner ℝ x y = Ψ x ⬝ᵥ Ψ y := (hC.2.choose_spec x y).trans (ht x y)
  have hadj (y) : Φ (LinearMap.adjoint M y) = Qᵀ *ᵥ Ψ y := dotProduct_eq _ _ fun v => by
    obtain ⟨x,rfl⟩ := Φ.surjective v
    rw [← hi,LinearMap.adjoint_inner_left,ht',hM,dotProduct_mulVec,mulVec_transpose]
  let e := (Φ.prodCongr Ψ).trans (LinearEquiv.sumArrowLequivProdArrow I T ℝ ℝ).symm
  let S := GaussianConstraint.saddlePointOperator X M
  have he : LinearMap.toMatrix' (e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap) = fromBlocks H Qᵀ Q 0 := by
    refine Matrix.mulVec_injective (funext fun v => ?_)
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
    rw [LinearMap.toMatrix'_mulVec,fromBlocks_mulVec,zero_mulVec,add_zero]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change Sum.elim (Φ (X x + LinearMap.adjoint M y)) (Ψ (M x)) = Sum.elim (H *ᵥ Φ x + Qᵀ *ᵥ Ψ y) (Q *ᵥ Φ x)
    rw [map_add,hX,hadj,hM]
  rw [levelSaddleDet,dif_pos (And.intro hA hC),← he,LinearMap.det_toMatrix']
  exact congrArg abs (LinearMap.det_conj S e).symm

theorem operator_of_matrix {a : ℝ} {U : ChainPoint L n k} {μ : edgeFormSpace L n k k}
    (Φ : LevelForms L n k ≃ₗ[ℝ] (I → ℝ)) (hp : ∀ ξ ξ', levelPairing (formValues ξ) (formValues ξ') = Φ ξ ⬝ᵥ Φ ξ')
    {H : Matrix I I ℝ} (hs : Hᵀ = H) (hq : ∀ ξ, gaugedRightValue a U μ ξ = Φ ξ ⬝ᵥ H *ᵥ Φ ξ) :
    IsGaugedOperator a U μ (gaugedOperator a U μ) ∧ ∀ ξ, Φ (gaugedOperator a U μ ξ) = H *ᵥ Φ ξ := by
  let M := Φ.symm.toLinearMap ∘ₗ H.toLin' ∘ₗ Φ.toLinearMap
  have hM (ξ) : Φ (M ξ) = H *ᵥ Φ ξ := by simp [M]
  have h : IsGaugedOperator a U μ M := by
    refine ⟨@fun ξ η => ?_, fun ξ => by rw [hp, hM, hq]⟩
    rw [hp, hp, hM, hM, dotProduct_mulVec, ← mulVec_transpose, hs]
  rw [gaugedOperator_eq_of_pairing Φ hp h]; exact ⟨h,hM⟩

variable {J : Type} [Fintype J] [DecidableEq J]

/-! Real noise elimination in the quiet chain. The first lemma adapts the
Schur step from v186's SoftSaddleIsTheMixedSaddleProof to real coordinates.
No noise-kernel representation or full tower analyticity is needed. -/
theorem det_schur_diagonal (X' : Matrix I I ℝ) (Mq : Matrix T I ℝ) (Mn : Matrix T J ℝ) (d : J → ℝ) (hd : ∀ j, d j ≠ 0) :
    det (fromBlocks (fromBlocks X' 0 0 (diagonal d)) (fromCols Mq Mn).transpose (fromCols Mq Mn) (0 : Matrix T T ℝ)) =
      (∏ j, d j) * det (fromBlocks X' Mq.transpose Mq (-(Mn * diagonal (fun j => (d j)⁻¹) * Mn.transpose))) := by
  have hu : IsUnit d := Pi.isUnit_iff.mpr fun j => isUnit_iff_ne_zero.mpr (hd j)
  let _ : Invertible (diagonal d) := (Matrix.isUnit_diagonal.mpr hu).invertible
  have hinv : (diagonal d)⁻¹ = diagonal fun j => (d j)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [diagonal_mul_diagonal]
    have : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := funext fun j => mul_inv_cancel₀ (hd j)
    rw [this, diagonal_one])
  let e := (Equiv.sumCongr (Equiv.sumComm I J) (Equiv.refl T)).trans (Equiv.sumAssoc J I T)
  have e1 : fromBlocks (fromBlocks X' 0 0 (diagonal d)) (fromCols Mq Mn).transpose (fromCols Mq Mn)
      (0 : Matrix T T ℝ) = (fromBlocks (diagonal d) (fromCols 0 Mn.transpose) (fromRows 0 Mn)
        (fromBlocks X' Mq.transpose Mq 0)).submatrix e e := by
    ext x y
    rcases x with (i | j) | t <;> rcases y with (i' | j') | t' <;> simp [e,Equiv.sumCongr_apply]
  rw [e1, det_submatrix_equiv_self, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hinv, det_diagonal]
  congr 2; ext x y
  rcases x with i | t <;> rcases y with i' | t' <;>
    simp [Matrix.mul_apply]
end

open scoped Matrix.Norms.L2Operator

abbrev Fine (L n k : ℕ) := Fin 3 × PositiveEdge L n k 0
abbrev Top (L n k : ℕ) := Fin 3 × PositiveEdge L n k k
abbrev Noise (L n k : ℕ) := Σ i : Fin k, Fin 3 × PositiveEdge L n k (i + 1)
abbrev Field (L n k : ℕ) := Edge L n k 0 → ComplexMatrix2

def radius (U : Field L n k) (j : Noise L n k) : ℝ := (meanRadius (meanIterate U j.1) j.2.2.1).re

def weight (a : ℝ) (U : Field L n k) (j : Noise L n k) : ℝ := a * radius U j

/-- Continuity of the level recursion at the identity keeps all radii positive. -/
theorem regular (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    (∀ j ≤ k, Tendsto (fun V : Field L n k => meanIterate V j) (𝓝[fieldSpace L n k 0] (fun _ => 1))
    (𝓝[fieldSpace L n k j] (fun _ => 1))) ∧ EventuallyNearIdentity (fieldSpace L n k 0)
    (fun U => IsCompactValued (quietPoint U) ∧ ∀ j, 0 < radius U j) := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  let _ : Fintype (Edge L n k 0) := Fintype.ofFinite _
  let U : Field L n k := fun _ => 1
  have hunit : ∀ j ≤ k, levelField (quietPoint U) j = fun _ => 1 := normalized_mean_deriv_at_one.level hL hn
  have hc : IsCompactValued (quietPoint U) := by
    refine ⟨fun _ _ => one_mem _, fun j hj => ?_⟩
    rw [hunit j hj]; exact ⟨fun _ _ => one_mem _, fun _ _ => by simp⟩
  have hs : SmoothChain.SmoothAt quietPoint 1 U :=
    ⟨fun b => (ContinuousLinearMap.proj b : Field L n k →L[ℝ] ComplexMatrix2).contDiff.contDiffAt,
      fun _ _ => contDiffAt_const, hc⟩
  have hr : ∀ᶠ V in 𝓝 U, ∀ j, 0 < radius V j := eventually_all.2 fun ⟨i, _, c⟩ => by
    have ht := (Complex.continuous_re.continuousAt.comp (hs.radius i c).continuousAt).tendsto
    rw [Function.comp_apply, hunit i i.2.le,
      (normalized_mean_deriv_at_one L hL n k i hn i.2 c.1 c.2).2.1, Complex.one_re] at ht
    exact ht.eventually (lt_mem_nhds zero_lt_one)
  have hm : ∀ᶠ V in 𝓝[fieldSpace L n k 0] U, IsCompactValued (quietPoint V) := by
    filter_upwards [self_mem_nhdsWithin, hr.filter_mono nhdsWithin_le_nhds] with V hV hp
    exact isCompactValued_of_meanRadius_ne_zero (X' := quietPoint V)
      (Tower.RealLinearMaps.orientationThroughTop hL hn) hV (fun _ _ => one_mem _)
      fun i c he => (hp ⟨i, 0, c⟩).ne' (congrArg Complex.re he)
  refine ⟨fun j hj => tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun b => ?_,
    hm.mono fun _ h => h.2 j hj⟩, hm.and (hr.filter_mono nhdsWithin_le_nhds)⟩
  have hb := (hs.level j hj b).continuousAt.tendsto
  rw [hunit j hj] at hb; exact hb.mono_left nhdsWithin_le_nhds

section
variable [∀ j, Fintype (PositiveEdge L n k j)]

theorem prod_weights {a : ℝ} {U : Field L n k} (hr : ∀ j, 0 < radius U j) :
    ∏ j, weight a U j = a ^ Fintype.card (Noise L n k) * Real.exp (3 * logRadiusSum (quietPoint U)) := by
  simp only [weight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1; rw [logRadiusSum, Finset.mul_sum, Real.exp_sum, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [finsum_eq_sum_of_fintype, Fintype.prod_prod_type_right, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hp : 0 < (meanRadius (levelField (quietPoint U) i) c.1).re := hr ⟨i, 0, c⟩
  have e : ∀ x : Fin 3, radius U ⟨i, (x,c)⟩ = (meanRadius (levelField (quietPoint U) i) c.1).re := fun _ => rfl
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa only [Nat.cast_ofNat, Real.exp_log hp] using
    (Real.exp_natCast_mul 3 (Real.log (meanRadius (levelField (quietPoint U) i) c.1).re)).symm

variable [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]

/-! A counting-coordinate reduction of v186's real quiet chainFreeEnergy.
The only field-dependent matrices left after elimination are the fine
gauge-fixed Hessian, the actual shifted map and the ghost. -/
def fineForm (U : Field L n k) (B : edgeFormSpace L n k 0) : ℝ := Tower.leftSecondDeriv (plaquetteAction L n k) U B B +
    traceFinsumNorm (gaugeSliceResidual U B : Vertex L n k 0 → ComplexMatrix2) ^ 2

def base (P : PauliCoordinates L n k) (ξ : LevelForms L n k) : Fine L n k → ℝ := fun i => P.formCoords ξ (.inl i)

theorem right_value [NeZero L] {U : Field L n k} (hu : IsCompactValued (quietPoint U))
    (a : ℝ) (P : PauliCoordinates L n k) (ξ : LevelForms L n k) : gaugedRightValue a (quietPoint U) 0 ξ =
    fineForm U ξ.1 + ∑ j : Noise L n k, P.formCoords ξ (.inr j) * (weight a U j * P.formCoords ξ (.inr j)) := by
  rw [gaugedRightValue, gaugedFormValue_zero, (quiet_derivatives hu a ξ).2, fineForm, add_right_comm]
  congr 1; rw [Fintype.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hx : ((ξ.2 i).1 c.1) ∈ ComplexMatrix2.traceless := ((ξ.2 i).2.1 c.1 c.2).2
  have hp (b : Fin 3) : pauliCoeff b ((ξ.2 i).1 c.1) =
      (P.formCoords ξ (.inr ⟨i,b,c⟩) : ℂ) := P.formCoords_level ξ i (b,c)
  rw [HessianOfFormMatrix.halfTrace_mul_eq_sum hx hx]
  simp only [hp, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weight,radius]; ring

section
variable [DecidableEq (GhostCoordIndex L n k)]

def ghostReal (P : PauliCoordinates L n k) (X : ChainPoint L n k) :=
  LinearMap.toMatrix' (P.ghostCoords.toLinearMap ∘ₗ ghostBlockOperator X ∘ₗ P.ghostCoords.symm.toLinearMap)

theorem ghostReal_det (P : PauliCoordinates L n k) (X : ChainPoint L n k) :
    (ghostReal P X).det = LinearMap.det (ghostBlockOperator X) := by
  rw [ghostReal,LinearMap.det_toMatrix']; exact LinearMap.det_conj _ P.ghostCoords
end

section
variable [∀ j, DecidableEq (PositiveEdge L n k j)]

def axisMap (P : PauliCoordinates L n k) (X : ChainPoint L n k) :=
  LinearMap.toMatrix' (P.topFormCoords.toLinearMap ∘ₗ shiftedGaugeMap X ∘ₗ P.formCoords.symm.toLinearMap)

theorem axis_apply (P : PauliCoordinates L n k) (X : ChainPoint L n k) (ξ : LevelForms L n k) :
    P.topFormCoords (shiftedGaugeMap X ξ) = axisMap P X *ᵥ P.formCoords ξ := by
  simp [axisMap,LinearMap.toMatrix'_mulVec]

def mixedMap (P : PauliCoordinates L n k) (U : Field L n k) :
    Matrix (Top L n k) (LevelFormIndex L n k) ℝ := axisMap P (quietPoint U)

def fineMap (P : PauliCoordinates L n k) (U : Field L n k) :
    Matrix (Top L n k) (Fine L n k) ℝ := (mixedMap P U).submatrix id Sum.inl

def noiseMap (P : PauliCoordinates L n k) (U : Field L n k) :
    Matrix (Top L n k) (Noise L n k) ℝ := (mixedMap P U).submatrix id Sum.inr

def covariance (P : PauliCoordinates L n k) (a : ℝ) (U : Field L n k) : Matrix (Top L n k) (Top L n k) ℝ :=
  noiseMap P U * diagonal (fun j => (weight a U j)⁻¹) * (noiseMap P U)ᵀ

def edgeBlock (P : PauliCoordinates L n k) (a : ℝ) (U : Field L n k) (H : Matrix (Fine L n k) (Fine L n k) ℝ) :=
  fromBlocks H (fineMap P U)ᵀ (fineMap P U) (-covariance P a U)

def RepresentsQuiet (P : PauliCoordinates L n k) (U : Field L n k) (a : ℝ)
    (H : Matrix (Fine L n k) (Fine L n k) ℝ) : Prop :=
  let A := fromBlocks H 0 0 (diagonal (weight a U))
  Aᵀ = A ∧ (∀ ξ, P.formCoords ξ ⬝ᵥ A *ᵥ P.formCoords ξ = gaugedRightValue a (quietPoint U) 0 ξ) ∧
    ∀ ξ, P.formCoords (gaugedOperator a (quietPoint U) 0 ξ) = A *ᵥ P.formCoords ξ

/-- Eliminate the noise slots. The radius determinants cancel and
the remaining offset depends only on the coupling and the size. -/
theorem chain_energy {a : ℝ} (ha : 0 < a) (P : PauliCoordinates L n k)
    [DecidableEq (GhostCoordIndex L n k)] {U : Field L n k} (hu : ∀ j, 0 < radius U j)
    {H : Matrix (Fine L n k) (Fine L n k) ℝ} (hh : RepresentsQuiet P U a H) (hnz : (edgeBlock P a U H).det ≠ 0) :
    chainFreeEnergy a (quietPoint U) 0 =
      Real.log |(ghostReal P (quietPoint U)).det| - Real.log |(edgeBlock P a U H).det| / 2 -
        (Fintype.card (Noise L n k) : ℝ) * Real.log a / 2 := by
  have hd (j) : weight a U j ≠ 0 := (mul_pos ha (hu j)).ne'
  have hmap : fromCols (fineMap P U) (noiseMap P U) = mixedMap P U := by
    ext t j
    cases j <;> rfl
  have hm (ξ) : P.topFormCoords (shiftedGaugeMap (quietPoint U) ξ) =
      fromCols (fineMap P U) (noiseMap P U) *ᵥ P.formCoords ξ := by
    rw [hmap, mixedMap, ← axis_apply]
  rw [chainFreeEnergy, saddle_real P.formCoords P.topFormCoords P.formCoords_pairing P.topFormCoords_pairing
      _ _ _ _ hh.2.2 hm,
    det_schur_diagonal H (fineMap P U) (noiseMap P U) (weight a U) hd,
    prod_weights hu, abs_mul, abs_of_pos (mul_pos (pow_pos ha _) (Real.exp_pos _))]
  change -(1 / 2) * Real.log ((a ^ Fintype.card (Noise L n k) * Real.exp (3 * logRadiusSum (quietPoint U))) *
      |(edgeBlock P a U H).det|) + _ + _ = _
  rw [ghostReal_det, Real.log_mul (by positivity) (abs_ne_zero.mpr hnz),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  ring
end

/-! Construct the real symmetric quadratic matrix from the ordinary local
Hessian of the finite action. This avoids using the background tower theorem. -/
def residual (U : ChainPoint L n k) : LevelForms L n k →ₗ[ℝ] vertexFunctionSpace L n k 0 where
  toFun ξ := chainGaugeResidual U ξ.1
  map_add' ξ η := by simp [chainGaugeResidual, smul_add]; abel
  map_smul' c ξ := by
    simp only [chainGaugeResidual, Prod.smul_fst, map_smul, RingHom.id_apply, smul_sub]; rw [smul_comm c]

def lower (P : PauliCoordinates L n k) : vertexFunctionSpace L n k 0 →ₗ[ℝ] (Fin 3 × Vertex L n k 0 → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : GhostCoordIndex L n k => ℝ) (.inl i)).comp
    (P.ghostCoords.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)

theorem lower_pair (P : PauliCoordinates L n k) (x y : vertexFunctionSpace L n k 0) :
    lower P x ⬝ᵥ lower P y = (traceFinsumPairing x.val y.val).re := (P.lower_pairing (x,0) (y,0)).symm

theorem lower_square (P : PauliCoordinates L n k) (x : vertexFunctionSpace L n k 0) :
    traceFinsumNorm x.val ^ 2 = lower P x ⬝ᵥ lower P x := by
  change Real.sqrt (traceFinsumPairing x.val x.val).re ^ 2 = _
  rw [← lower_pair P,Real.sq_sqrt]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

variable [NeZero L]

theorem matrix_on {X : ChainPoint L n k} (hx : IsCompactValued X) (a : ℝ)
    (P : PauliCoordinates L n k) {I : Type} [Fintype I] [DecidableEq I] (j : (I → ℝ) →ₗ[ℝ] LevelForms L n k)
    (μ : edgeFormSpace L n k k) (T : LinearMap.BilinForm ℝ (LevelForms L n k))
    (hT : ∀ ξ, gaugedFormValue a X μ ξ = leftSecondDeriv (chainAction a) X ξ ξ - T ξ ξ) :
    ∃ H : Matrix I I ℝ, Hᵀ = H ∧ ∀ v, gaugedRightValue a X μ (j v) = v ⬝ᵥ H *ᵥ v := by
  let D := fderiv ℝ (fderiv ℝ (pullChart (chainActionCoords a) (toCoordinates X))) 0
  let E := toAlgebraValues ∘ₗ j; let G := lower P ∘ₗ residual X ∘ₗ j
  let B : LinearMap.BilinForm ℝ (I → ℝ) := D.toLinearMap₁₂.compl₁₂ E E - T.compl₁₂ j j + (dotProductBilin ℝ ℝ).compl₁₂ G G
  have hb (v) : gaugedRightValue a X μ (j v) = B v v := by
    rw [gaugedRightValue, hT, leftSecondDeriv_eq_hessian hx, lower_square P]; rfl
  let M := B.toMatrix'
  refine ⟨(1/2 : ℝ) • (M + Mᵀ), by rw [transpose_smul, transpose_add, transpose_transpose, add_comm], fun v => ?_⟩
  have he : B v v = v ⬝ᵥ M *ᵥ v := by rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  rw [hb, he, smul_mulVec, add_mulVec, mulVec_transpose, dotProduct_smul, dotProduct_add,
    dotProduct_comm v (v ᵥ* M), ← dotProduct_mulVec, smul_eq_mul]
  ring
end

variable [NeZero L]

/-! Linear drift lets us vary the field and its gauge simultaneously.
The top constraint contributes a single Hessian on this product space. -/
def topVertexFintype : Fintype (Vertex L n k k) := Fintype.ofFinite _

attribute [local instance] topVertexFintype

abbrev TopDirections (L n k : ℕ) := (Coordinate L n k → ComplexMatrix2) × (Vertex L n k k → ComplexMatrix2)

def topChart (X : ChainPoint L n k) (c : PositiveEdge L n k k) (v : TopDirections L n k) : ComplexMatrix2 :=
  Complex.I⁻¹ • (PeriodicLattice.gaugeTransform (fun y => ComplexMatrix2.matExp (Complex.I • (-v.2 y)))
    (levelField (ofCoordinates (expChart (toCoordinates X) v.1)) k) c.1 * (levelField X k c.1)⁻¹)

theorem top_chart_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : WithTop ℕ∞} {x : P} {d : P → Vertex L n k k → ComplexMatrix2}
    {F G : P → ComplexMatrix2} (u v : Vertex L n k k) (hd : ContDiffAt ℝ m d x) (h0 : d x = 0)
    (hf : ContDiffAt ℝ m F x) (hg : ContDiffAt ℝ m G x) : ContDiffAt ℝ m (fun p => Complex.I⁻¹ •
      (ComplexMatrix2.matExp (Complex.I • (-d p u)) * F p *
        (ComplexMatrix2.matExp (Complex.I • (-d p v)))⁻¹ * G p)) x := by
  have h (w : Vertex L n k k) : ContDiffAt ℝ m (fun p => ComplexMatrix2.matExp (Complex.I • (-d p w))) x :=
    SmoothChain.contDiffAt_matExp_I (((contDiff_apply ℝ (fun _ => ComplexMatrix2) w).contDiffAt.comp x hd).neg)
  have hi : IsUnit (ComplexMatrix2.matExp (Complex.I • (-d x v))).det := by simp [h0, ComplexMatrix2.matExp]
  exact ((((h u).mul hf).mul (SmoothChain.contDiffAt_matInv (h v) hi)).mul hg).const_smul _

theorem top_smooth {X : ChainPoint L n k} (hX : IsCompactValued X)
    (c : PositiveEdge L n k k) : ContDiffAt ℝ 2 (topChart X c) 0 := by
  have h : ContDiffAt ℝ 2 (fun w => levelField (ofCoordinates w) k c.1)
      (expChart (toCoordinates X) 0) := by
    rw [expChart_zero]; exact MinimizerDrift.contDiffAt_levelField_coords hX le_rfl c.1
  have hf := (h.comp 0 (FibreActionProof.contDiffAt_expChart (toCoordinates X) 0)).comp
    (f:=Prod.fst) (0 : TopDirections L n k) contDiffAt_fst
  exact top_chart_smooth (P:=TopDirections L n k) (d:=Prod.snd) (G:=fun _ => (levelField X k c.1)⁻¹)
    c.1.source c.1.target contDiffAt_snd rfl hf contDiffAt_const

def topLift (D : LevelForms L n k →ₗ[ℝ] vertexFunctionSpace L n k k) : LevelForms L n k →ₗ[ℝ] TopDirections L n k :=
  LinearMap.prod toAlgebraValues ((vertexFunctionSpace L n k k).subtype ∘ₗ D)

theorem top_second {X : ChainPoint L n k} (hX : IsCompactValued X)
    {D : LevelForms L n k →ₗ[ℝ] vertexFunctionSpace L n k k} (hD : IsChainDriftMap X D)
    (ξ η : LevelForms L n k) (c : PositiveEdge L n k k) :
    topSecondVariation X ξ η c = fderiv ℝ (fderiv ℝ (topChart X c)) 0 (topLift D ξ) (topLift D η) := by
  have e (ζ : LevelForms L n k) : topRelativeField X ζ c = topChart X c (topLift D ζ) := by
    change topRelativeField X ζ c = topChart X c (toAlgebraValues ζ, (D ζ).val)
    rw [hD]; unfold topRelativeField
    rw [← FibreActionProof.ofCoordinates_expChart]; rfl
  simp only [topSecondVariation, e, map_add, map_smul]
  exact (Calculus.hasDerivAt_iterated_directional (top_smooth hX c) (topLift D ξ) (topLift D η)).deriv

def pairTop (μ : edgeFormSpace L n k k) :
    (PositiveEdge L n k k → ComplexMatrix2) →ₗ[ℝ] ℝ where
  toFun W := (traceFinsumPairing (restrictToPositiveEdges (μ : Edge L n k k → ComplexMatrix2)) W).re
  map_add' A B := by
    have h : HasFiniteSupp (restrictToPositiveEdges (μ : Edge L n k k → ComplexMatrix2)) := Set.toFinite _
    rw [TraceFieldPairing.add_right _ _ _ (Or.inl h) (Or.inl h), Complex.add_re]
  map_smul' c A := by rw [← Complex.coe_smul, TraceFieldPairing.smul_right, Complex.re_ofReal_mul]; rfl

omit [NeZero L] in
theorem Orbit.full_operator (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ) (μ : edgeFormSpace L n k k) :
    IsGaugedOperator a X μ (gaugedOperator a X μ) := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hD := (TheStatementsProvedTogether.chain_maps_at_compact_point L hL k n hk hn _ hX).drift_spec
  let E := topLift (chainDriftMap X)
  let A (c) := (fderiv ℝ (fderiv ℝ (topChart X c)) 0).toLinearMap₁₂
  let assemble := LinearEquiv.linearMapPi (R:=ℝ) (M₂:=TopDirections L n k)
    (φ:=fun _ : PositiveEdge L n k k => ComplexMatrix2) ℝ
  let H := assemble.toLinearMap ∘ₗ LinearMap.pi A
  let T : LinearMap.BilinForm ℝ (LevelForms L n k) := (H.compl₁₂ E E).compr₂ (pairTop μ)
  have hT (ξ) : gaugedFormValue a X μ ξ = leftSecondDeriv (chainAction a) X ξ ξ - T ξ ξ := by
    have e : topSecondVariation X ξ ξ = fun c => A c (E ξ) (E ξ) := funext fun c => top_second hX hD ξ ξ c
    rw [gaugedFormValue,e]; rfl
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : Fintype (Fin 3 × Vertex L n k 0) := Fintype.ofFinite _
  let _ : Fintype (Fin 3 × Vertex L n k k) := Fintype.ofFinite _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k := k) hL hn
  let Φ := P.formCoords
  obtain ⟨B,hs,hq⟩ := matrix_on hX a P Φ.symm.toLinearMap μ T hT
  refine (operator_of_matrix (a:=a) (U:=X) (μ:=μ) Φ P.formCoords_pairing hs (fun ξ => ?_)).1
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hq (Φ ξ)
end

open scoped Matrix.Norms.L2Operator
variable {j : ℕ}

theorem one_field : (fun _ => (1 : ComplexMatrix2)) ∈ fieldSpace L n k j :=
  ⟨fun _ _ => one_mem _,fun _ _ => by simp⟩

/-! The gauge shift at a quiet point is the exact linearized step. -/

theorem shifted_correct (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) {U : Field L n k} (hc : IsCompactValued (quietPoint U)) (ξ : LevelForms L n k) : (∀ j ≤ k,
    tangentForms U ξ j ∈ edgeFormSpace L n k j) ∧ (shiftedGaugeMap (quietPoint U) ξ).val = tangentForms U ξ k := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hx : OrientationDichotomyThroughTop L n k := RealLinearMaps.orientationThroughTop hL hn
  set X := quietPoint U; change IsCompactValued X at hc
  have hσ (j : ℕ) (hj : j ≤ k) : chainDrift X ξ j ∈ vertexFunctionSpace L n k j := by
    obtain ⟨T,hT⟩ := MinimizerDrift.exists_chainDrift_linear hL hn hc j hj; simpa only [← hT] using! (T ξ).2
  have hm (j : ℕ) (hj : j ≤ k) := MinimizerDrift.tangentTransport_mem_edgeFormSpace hx hc ξ hj
  have key (j : ℕ) (hj : j ≤ k) : tangentForms U ξ j = tangentTransport X ξ j +
      covDiff (meanIterate U j) (chainDrift X ξ j) := by
    induction j with
    | zero => simp only [tangentForms, tangentTransport, chainDrift, IterRelationsProof.covDiff_zero, add_zero]
    | succ j ih =>
      have hlt : j < k := hj; obtain ⟨A,hA⟩ := quiet_linear hL hn hc hlt
      let V := meanIterate U j; let m := tangentTransport X ξ j
      let σ := chainDrift X ξ j; have hV : V ∈ fieldSpace L n k j := hc.2 j hlt.le
      have hDc := (RealLinearMaps.covDiffOnRealForms V (fun b _ => hV.1 b trivial) (hx j hlt.le) ⟨σ, hσ j hlt.le⟩).2
      have hl (x) : σ x ∈ ComplexMatrix2.hermitianTraceless := hσ j hlt.le x trivial
      have hcomm : meanCovariantStep V (covDiff V σ) = covDiff (meanIterate U (j+1)) (adjointCubeAverage V σ) := by
        have horb : holLeftDifferential normalizedMean V (covDiff V σ) =
            covDiff (normalizedMean V) (restrictVertexFunction (j+1) σ) := by
          refine SharedProofs.eq_of_eq_on_positive
            (extendOddly_rev (hx _ hj) _) (extendOddly_rev (hx _ hj) _) fun c hc' => ?_
          exact MeanOrbit.normalizedMean_covDiff plain_average_gauge_covariant hL hn hlt hV σ hl c hc'
            (SharedProofs.meanRadius_ne_zero hc ⟨j,hlt⟩ ⟨c,hc'⟩)
        rw [meanCovariantStep,horb,← IterRelationsProof.covDiff_add,covDiff_next hlt,
          covariant_difference_step_relations L hL n k j hn hlt V hV σ hl,add_sub_cancel]
      have hadd : meanCovariantStep V (m + covDiff V σ) =
          meanCovariantStep V m + meanCovariantStep V (covDiff V σ) := by
        let B : edgeFormSpace L n k j := ⟨m, hm j hlt.le⟩
        let C : edgeFormSpace L n k j := ⟨covDiff V σ, hDc⟩
        exact (hA (B + C)).symm.trans ((congrArg Subtype.val (map_add A B C)).trans (congrArg₂ (· + ·) (hA B) (hA C)))
      rw [tangentForms,dif_pos hlt,ih hlt.le,hadd,hcomm,quiet_step hx hc hlt, chainDrift,IterRelationsProof.covDiff_add]
      abel
  refine ⟨fun j hj => ?_, ((chain_maps_at_compact_point L hL k n hk hn X hc).shifted_spec ξ).trans (key k le_rfl).symm⟩
  rw [key j hj]
  exact (edgeFormSpace L n k j).add_mem (hm j hj) (RealLinearMaps.covDiffOnRealForms
    (levelField X j) (fun b _ => (hc.2 j hj).1 b trivial) (hx j hj) ⟨chainDrift X ξ j, hσ j hj⟩).2
end YangMills.Construction.RunningCouplingSlope.Quiet
end
