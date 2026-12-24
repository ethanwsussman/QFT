import YangMills.Moments.Correlations.ExactSquareOfAStepProof
import YangMills.Moments.Correlations.GaussianFluctuationMoments
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof

noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open scoped Classical
open ResponseInTheExpansion WeightedResponses CompletedForms in
def chainBuiltDownwardStatement : Prop := HoldsOnParameterFamilies fun Tb y =>
    (∀ (u n : ℕ) [NeZero n], 64 ≤ n → (fluctuationCov Tb.coupling (Tb.stepParameters y).side 1 u n).PosSemidef) ∧
    ∀ (s n : ℕ) [NeZero n], 64 ≤ n → ∃ μ : Measure (LevelChain (Tb.stepParameters y).side s n),
    IsCanonicalGaussian (levelEnergy Tb.coupling s n) μ ∧ AdjacentLevelFactorization Tb.coupling Tb.ρA μ

set_option linter.unusedSectionVars false
namespace ChainDownward
open GaussianEnergy
open TorusFields TorusPaths TorusLumps StepCosts TopLevelSites BlockAverages WeightedResponses CompletedForms
open ColdStepAtMirrorFrames MomentMethod
section Forms
variable {V : Type} [AddCommGroup V] [Module ℝ V]
/-- Only test polar forms whose representing direction lies in the indicated set.
The measure itself need not be restricted to this set. -/
private structure Carries [MeasurableSpace V] (T : Set V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (μ : Measure V) : Prop where
  prob : IsProbabilityMeasure μ
  law : ∀ w ∈ T, μ.map (B w) = gaussianReal 0 (B w w).toNNReal
/-- Sample a standard Gaussian in the range of the energy factor and lift it
by a linear section. Every polar form then reads one inner product. -/
private theorem carries_of_squares [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {E : V → ℝ} (hE : IsSumOfSquares E) :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (μ : Measure V), IsPsd B ∧ (∀ x, B x x = E x) ∧ Carries Set.univ B μ := by
  obtain ⟨J, _, T, hT⟩ := hE.factor
  let U := T.rangeRestrict
  let B := (innerₗ (LinearMap.range T)).compl₁₂ U U
  obtain ⟨R, hR⟩ := U.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict T)
  have hdiag (x) : B x x = ‖U x‖ ^ 2 := real_inner_self_eq_norm_sq (U x)
  refine ⟨B, (stdGaussian (LinearMap.range T)).map R, ⟨fun x y => real_inner_comm (U y) (U x),
    fun x => real_inner_self_nonneg (x := U x)⟩, fun x => (hdiag x).trans (hT x).symm, inferInstance, fun x _ => ?_⟩
  have hc : B x ∘ R = innerSL ℝ (U x) := funext fun y => by
    change inner ℝ (U x) (U (R y)) = inner ℝ (U x) y; rw [show U (R y) = y from LinearMap.congr_fun hR y]
  rw [Measure.map_map (B x).continuous_of_finiteDimensional.measurable R.continuous_of_finiteDimensional.measurable, hc,
    IsGaussian.map_eq_gaussianReal (innerSL ℝ (U x)), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hdiag]
private theorem Carries.step {W U : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace U]
    (hV : ∀ f : V →ₗ[ℝ] ℝ, Measurable f) (hW : ∀ f : W →ₗ[ℝ] ℝ, Measurable f) (hU : ∀ f : U →ₗ[ℝ] ℝ, Measurable f)
    {T : Set V} {T' : Set U} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {B' : U →ₗ[ℝ] U →ₗ[ℝ] ℝ} {μ : Measure V} {ν : Measure W}
    (hB : IsPsd B) (hC : IsPsd C) (hB' : IsPsd B') (hμ : Carries T B μ) (hν : Carries Set.univ C ν)
    (g : V × W →ₗ[ℝ] U) (hg : Measurable g) (hE : ∀ x y, B' (g (x, y)) (g (x, y)) = B x x + C y y)
    (hout : ∀ z ∈ T', ∃ x ∈ T, ∃ y, g (x, y) = z) : Carries T' B' ((μ.prod ν).map g) := by
  have := hμ.prob
  have := hν.prob
  have hpol (x) (y) (x') (y') : B' (g (x, y)) (g (x', y')) = B x x' + C y y' := by
    have e1 := hE (x + x') (y + y')
    have e2 : g (x + x', y + y') = g (x, y) + g (x', y') := by rw [← map_add]; rfl
    rw [e2] at e1; simp only [map_add, LinearMap.add_apply] at e1
    have c1 := hB.comm x' x; have c2 := hC.comm y' y
    have c3 := hB'.comm (g (x', y')) (g (x, y))
    rw [hE, hE] at e1; linarith
  refine ⟨inferInstance, fun w' hw' => ?_⟩
  obtain ⟨w, hw, y₀, rfl⟩ := hout w' hw'
  have hsplit : ⇑(B' (g (w, y₀))) ∘ ⇑g = (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (B w) (C y₀) :=
    funext fun p => hpol w y₀ p.1 p.2
  have hprod := Measure.map_prod_map μ ν (hV (B w)) (hW (C y₀))
  rw [Measure.map_map (hU (B' (g (w, y₀)))) hg, hpol, Real.toNNReal_add (hB.nonneg w) (hC.nonneg y₀), hsplit,
    ← Measure.map_map (by fun_prop) ((hV (B w)).prodMap (hW (C y₀))), ← hprod, hμ.law w hw, hν.law y₀ (Set.mem_univ _)]
  simpa only [add_zero] using! @gaussianReal_conv_gaussianReal 0 0 (B w w).toNNReal (C y₀ y₀).toNNReal
private theorem Carries.canonical [MeasurableSpace V] [FiniteDimensional ℝ V] {T : Set V} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {μ : Measure V} (hB : IsPsd B) (h : Carries T B μ)
    (hT : ∀ w, ∃ k, B k k = 0 ∧ w - k ∈ T) : IsCanonicalGaussian (fun x => B x x) μ := by
  refine ⟨h.prob, fun f hf => ?_⟩
  obtain ⟨w, hw⟩ := exists_representing_of_diagonal_kernel B ⟨hB.comm⟩ f hf; obtain ⟨k, hk, ht⟩ := hT w
  have he : f = B (w - k) := LinearMap.ext fun x => by rw [map_sub, LinearMap.sub_apply, hB.vanish hk, sub_zero, hw]
  rw [he, h.law _ ht, variance_of_form hB]
end Forms
section Blocks
variable {ι : Type} [Fintype ι]
private def blockForm (H : Matrix ι ι ℝ) : EuclideanSpace ℝ (Fin 3 × ι) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × ι) →ₗ[ℝ] ℝ :=
  let P (e : Fin 3) : EuclideanSpace ℝ (Fin 3 × ι) →ₗ[ℝ] (ι → ℝ) :=
    (LinearMap.pi fun b => LinearMap.proj (e, b)) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 3 × ι → ℝ)).toLinearMap
  ∑ e, (Matrix.toBilin' H).compl₁₂ (P e) (P e)
private theorem blockForm_apply (H : Matrix ι ι ℝ) (η ζ : EuclideanSpace ℝ (Fin 3 × ι)) :
    blockForm H η ζ = ∑ e : Fin 3, (fun b => η (e, b)) ⬝ᵥ H.mulVec (fun b => ζ (e, b)) := by
  simp only [blockForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply',
    LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply] <;> rfl
variable [DecidableEq ι]
private theorem blockForm_psd {H : Matrix ι ι ℝ} (hH : H.PosDef) : IsPsd (blockForm H) := by
  refine ⟨fun η ζ => ?_, fun η => ?_⟩
  · rw [blockForm_apply, blockForm_apply]
    exact Finset.sum_congr rfl fun e _ => hH.isHermitian.isSymm.dotProduct_mulVec_comm
  · rw [blockForm_apply]; refine Finset.sum_nonneg fun e _ => ?_
    simpa using (hH.posSemidef.dotProduct_mulVec_nonneg (fun b => η (e, b)) :)
private theorem block_mulVec {S : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ} {G : Matrix ι ι ℝ}
    (hS : ∀ i j, S i j = if i.1 = j.1 then G i.2 j.2 else 0) (c : Fin 3 × ι → ℝ) (i : Fin 3 × ι) :
    S.mulVec c i = G.mulVec (fun b => c (i.1, b)) i.2 := by
  simp only [Matrix.mulVec, dotProduct, hS, Fintype.sum_prod_type]; rw [Fintype.sum_eq_single i.1]
  · simp
  · intro e he; simp [Ne.symm he]
end Blocks
attribute [local instance] TreeGaugeSubspace.levelBondFintype
section Chains
variable {L : ℕ} [NeZero L]
variable {n : ℕ}
private theorem chain_ext {s : ℕ} {X Y : LevelChain L (s + 1) n}
    (hl : chainLower X = chainLower Y) (ht : chainTop (s + 1) n X = chainTop (s + 1) n Y) : X = Y :=
  funext fun e => funext fun c => by
    rcases c with c | c
    · exact congrFun (congrFun hl e) c
    · exact congrFun (congrFun ht e) c
private def attachTopLinear (s n : ℕ) :
    (LevelChain L s (n * L) × ColourForm n) →ₗ[ℝ] LevelChain L (s + 1) n where
  toFun w := attachTop w.1 w.2
  map_add' _ _ := funext fun _ => funext fun c => by cases c <;> rfl
  map_smul' _ _ := funext fun _ => funext fun c => by cases c <;> rfl

-- At the bottom, add the lifted fluctuation once. All higher bonds are just copied.
private theorem linear_extendChain (a ρA : ℝ) (u : ℕ) : ∀ (j n : ℕ) [NeZero n],
    IsLinearMap ℝ (fun w : LevelChain L j n × StepFluctuation L u (fineSide L j n) =>
      extendChain a ρA u j n w.1 w.2) := fun j => by
  induction j with
  | zero =>
    intro n _; let B := (pushColoursLinear (n := n) a ρA L u).coprod (GaussianDescent.extendLin (L := L) u n)
    exact (attachTopLinear (L := L) 0 n ∘ₗ B.prod (LinearMap.fst ℝ _ _)).isLinear
  | succ j ih =>
    intro n _; let π := LinearMap.fst ℝ (LevelChain L (j + 1) n) (StepFluctuation L u (fineSide L (j + 1) n))
    let π' := LinearMap.snd ℝ (LevelChain L (j + 1) n) (StepFluctuation L u (fineSide L (j + 1) n))
    let H := (ih (n * L)).mk' _ ∘ₗ (chainLowerLinear j n ∘ₗ π).prod π'
    exact (attachTopLinear (L := L) (j + 1) n ∘ₗ H.prod (chainTopLinear (j + 1) n ∘ₗ π)).isLinear
private def growLinear (a ρA : ℝ) (u j n : ℕ) [NeZero n] : LevelChain L j n × StepFluctuation L u
    (fineSide L j n) →ₗ[ℝ] LevelChain L (j + 1) n := (linear_extendChain (L := L) a ρA u j n).mk' _
theorem measurable_extendChain (a ρA : ℝ) (u j n : ℕ) [NeZero n] :
    Measurable fun w : LevelChain L j n × StepFluctuation L u (fineSide L j n) => extendChain a ρA u j n w.1 w.2 :=
  (growLinear (L := L) a ρA u j n).continuous_of_finiteDimensional.measurable
theorem chainTop_extendChain (a ρA : ℝ) (u : ℕ) : ∀ (j n : ℕ) [NeZero n] (Z : LevelChain L j n)
    (η : StepFluctuation L u (fineSide L j n)), chainTop (j + 1) n (extendChain a ρA u j n Z η) = chainTop j n Z
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl
theorem chainDefect_extendChain (a ρA : ℝ) (u j n : ℕ) [NeZero n] (Z : LevelChain L (j + 1) n)
    (η : StepFluctuation L u (fineSide L (j + 1) n)) (e : Fin 3) (c : TorusBond n) :
    chainDefect (extendChain a ρA u (j + 1) n Z η) e c = chainDefect Z e c := by
  cases j with
  | zero => rfl
  | succ => rfl
theorem measurable_truncateTop : ∀ (j s n : ℕ) [NeZero n] (h : j ≤ s), Measurable (truncateTop (L := L) j s n h)
  | 0, s, n, _, _ => measurable_chainTop s n
  | _ + 1, 0, _, _, h => absurd h (by omega)
  | j + 1, s + 1, n, _, h => by
    have hB := (measurable_truncateTop j s (n * L) (Nat.le_of_succ_le_succ h)).comp (measurable_chainLower s n)
    refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun c => ?_; rcases c with c | c
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply e).comp hB)
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply e).comp (measurable_chainTop (s + 1) n))
private theorem top_of_grow (a ρA : ℝ) (u : ℕ) : ∀ (j n : ℕ) [NeZero n] (h : j ≤ j + 1) (Z : LevelChain L j n)
    (η : StepFluctuation L u (fineSide L j n)), truncateTop j (j + 1) n h (extendChain a ρA u j n Z η) = Z
  | 0, _, _, _, _, _ => rfl
  | j + 1, n, _, h, Z, η =>
    chain_ext (top_of_grow a ρA u j (n * L) (Nat.le_of_succ_le_succ h) (chainLower Z) η) rfl
theorem levelPair_truncateTop : ∀ (j s n : ℕ) (h : j + 1 ≤ s) (X : LevelChain L s n),
    levelPair j (j + 1) n le_rfl (truncateTop (j + 1) s n h X) = levelPair j s n h X
  | _, 0, _, h, _ => absurd h (by omega)
  | 0, _ + 1, _, _, _ => rfl
  | j + 1, s + 1, n, h, X =>
    levelPair_truncateTop j s (n * L) (Nat.le_of_succ_le_succ h) (chainLower X)
theorem levelPair_extendChain (a ρA : ℝ) (u : ℕ) : ∀ (j n : ℕ) [NeZero n] (Z : LevelChain L j n)
    (η : StepFluctuation L u (fineSide L j n)),
    levelPair j (j + 1) n le_rfl (extendChain a ρA u j n Z η) =
      (chainBottom j n Z, fun e b => pushColours a ρA L u (chainBottom j n Z) e b + extendFluctuation η e b)
  | 0, _, _, _, _ => rfl
  | j + 1, n, _, Z, η => levelPair_extendChain a ρA u j (n * L) (chainLower Z) η
private theorem truncateTop_comp : ∀ (i j s n : ℕ) (hij : i ≤ j) (hjs : j ≤ s) (X : LevelChain L s n),
    truncateTop i j n hij (truncateTop j s n hjs X) = truncateTop i s n (hij.trans hjs) X
  | 0, j, s, n, _, hjs, X => chainTop_truncateTop j s n hjs X
  | _ + 1, 0, _, _, hij, _, _ => absurd hij (by omega)
  | _ + 1, _ + 1, 0, _, _, hjs, _ => absurd hjs (by omega)
  | i + 1, j + 1, s + 1, n, hij, hjs, X =>
    congrArg (fun B => attachTop (L := L) (s := i) B (chainTop (s + 1) n X))
      (truncateTop_comp i j s (n * L) (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hjs) (chainLower X))

theorem truncateTop_self : ∀ (s n : ℕ) (h : s ≤ s) (X : LevelChain L s n), truncateTop s s n h X = X
  | 0, _, _, _ => rfl
  | s + 1, n, h, X => chain_ext (truncateTop_self s (n * L) (Nat.le_of_succ_le_succ h) (chainLower X)) rfl
end Chains
structure ChainFacts (a ρA : ℝ) (L N : ℕ) [NeZero L] : Prop where
  a_pos : 0 < a
  side_odd : Odd L
  period_ge : 2 ≤ N
  square : ∀ (u n : ℕ) [NeZero n], N ≤ n → ∀ (Y : TorusBond n → ℝ) (η : ChartBondIndex L u n → ℝ),
    maxwellForm a L u (fun b => responseMap a ρA L u Y b + extendChart η b)
        (fun b => responseMap a ρA L u Y b + extendChart η b) +
      a * ∑ c : TorusBond n, (contourAverage L (fun b => responseMap a ρA L u Y b + extendChart η b) c - Y c) ^ 2 =
    maxwellForm a L (u + 1) Y Y + η ⬝ᵥ ((trivialHessian a L u n).mulVec η)
  bare : ∀ (m : ℕ) [NeZero m] (A A' : TorusBond m → ℝ), maxwellForm a L 0 A A' =
    ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), curl A p * curl A' p
  posDef : ∀ (u n : ℕ) [NeZero n], N ≤ n → (trivialHessian a L u n).PosDef
section Energy
variable {a ρA : ℝ} {L N : ℕ} [NeZero L]
private def partEnergy (a : ℝ) (u : ℕ) : (j n : ℕ) → [NeZero n] → LevelChain L j n → ℝ
  | 0, n, _, X => kineticForm a L u (chainTop 0 n X)
  | j + 1, n, _, X => partEnergy a u j (n * L) (chainLower X) + a * ∑ c : TorusBond n, ∑ e : Fin 3, chainDefect X e c ^ 2
private theorem side_step (P : ChainFacts a ρA L N) {n : ℕ} (hn : N ≤ n) : N ≤ n * L :=
  hn.trans (Nat.le_mul_of_pos_right n P.side_odd.pos)
private theorem part_zero (P : ChainFacts a ρA L N) : ∀ (s n : ℕ) [NeZero n] (X : LevelChain L s n),
    partEnergy a 0 s n X = levelEnergy a s n X
  | 0, n, _, X =>
    (ChainMinimum.levelEnergy_zero (a := a) n X (fun A => by simp only [P.bare, sq])).symm
  | s + 1, n, _, X => by simp only [partEnergy, levelEnergy]; rw [part_zero P s (n * L)]
private theorem energy_grow (P : ChainFacts a ρA L N) (u : ℕ) : ∀ (j n : ℕ) [NeZero n], N ≤ n → ∀ (Z : LevelChain L j n)
    (η : StepFluctuation L u (fineSide L j n)),
    partEnergy a u (j + 1) n (extendChain a ρA u j n Z η) =
      partEnergy a (u + 1) j n Z + blockForm (trivialHessian a L u (fineSide L j n)) η η
  | 0, n, _, hn, Z, η => by
    change StepFluctuation L u n at η
    let A := chainTop 0 n Z; let V := pushColours a ρA L u A + extendFluctuation (n := n) η
    change (∑ e : Fin 3, maxwellForm a L u (V e) (V e)) +
        a * ∑ c : TorusBond n, ∑ e : Fin 3, (A e c - contourAverage L (V e) c) ^ 2 =
      ∑ e : Fin 3, maxwellForm a L (u + 1) (A e) (A e) + blockForm (trivialHessian a L u n) η η
    rw [blockForm_apply, Finset.sum_comm (s := (Finset.univ : Finset (TorusBond n))), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [← P.square u n hn (A e) (fun c => η (e, c))]
    congr 2; exact Finset.sum_congr rfl fun c _ => sub_sq_comm _ _
  | j + 1, n, _, hn, Z, η => by
    show partEnergy a u (j + 1) (n * L) (extendChain a ρA u j (n * L) (chainLower Z) η) +
        a * ∑ c : TorusBond n, ∑ e : Fin 3, chainDefect (extendChain a ρA u (j + 1) n Z η) e c ^ 2 =
      (partEnergy a (u + 1) j (n * L) (chainLower Z) + a * ∑ c : TorusBond n, ∑ e : Fin 3, chainDefect Z e c ^ 2) +
        blockForm (trivialHessian a L u (fineSide L j (n * L))) η η
    rw [energy_grow P u j (n * L) (side_step P hn) (chainLower Z) η]
    simp only [chainDefect_extendChain]; ring
/-- The partial energy is a pullback of the full one. Growing by zero
fluctuation preserves energy, so no separate Maxwell factorization is needed. -/
private theorem sos_part (P : ChainFacts a ρA L N) :
    ∀ (u j n : ℕ) [NeZero n], N ≤ n → IsSumOfSquares (partEnergy (L := L) a u j n)
  | 0, j, n, _, _ => by
    rw [show partEnergy (L := L) a 0 j n = levelEnergy a j n from funext (part_zero P j n)]
    exact levelEnergy_sumOfSquares P.a_pos.le j n
  | u + 1, j, n, _, hn => by
    let g := (growLinear (L := L) a ρA u j n).comp (LinearMap.inl ℝ _ _)
    have he (Z : LevelChain L j n) : partEnergy a (u + 1) j n Z = partEnergy a u (j + 1) n (g Z) := by
      change _ = partEnergy a u (j + 1) n (extendChain a ρA u j n Z 0)
      rw [energy_grow P u j n hn, map_zero, add_zero]
    rw [funext he]; exact (sos_part P u (j + 1) n hn).comp g
end Energy
variable {L n u : ℕ} [NeZero L] [NeZero n] in
open ResponseInTheExpansion.MaxwellStepProof (frameBond toTorus_frameBond) in
private theorem lift_of_read (hL : Odd L) (h2 : 2 ≤ n) (X : ColourForm (n * L)) (e : Fin 3)
    (hX : ∀ b ∉ chartBonds L n, X e b = 0) :
    extendChart (u := u) (fun b => chartValues (u := u) X e b) = X e := funext fun c => by
  by_cases hc : c ∈ chartBonds L n
  · let b : ChartBondIndex L u n :=
      ⟨frameBond L u c, (ResponseInTheExpansion.SharedEstimates.mem_chartBonds_iff hL h2 u c).mp hc⟩
    rw [extendChart_read (b := b) rfl]; exact congrArg (X e) (toTorus_frameBond L u n c)
  · rw [extendChart_of_not_mem hL h2 _ hc, hX c hc]
section Tree
variable {a ρA : ℝ} {L N : ℕ} [NeZero L]
private theorem peel_one (P : ChainFacts a ρA L N) (u n : ℕ) [NeZero n] (hn : N ≤ n) (A : ColourForm n) (X : ColourForm (n * L))
    (h1 : ∀ e, ∀ b ∉ chartBonds L n, X e b = 0) : ∃ η : StepFluctuation L u n,
      ∀ e b, responseMap a ρA L u (A e) b + extendChart (fun c => η (e, c)) b = X e b := by
  have hn₂ := P.period_ge.trans hn
  let R : ColourForm (n * L) := fun e b => X e b - responseMap a ρA L u (A e) b
  have hR : ∀ e, ∀ b ∉ chartBonds L n, R e b = 0 := fun e b hb => by
    show X e b - responseMap a ρA L u (A e) b = 0
    rw [h1 e b hb, ResponseInTheExpansion.responseMap_eq_zero_of_tree P.side_odd hn₂ a ρA u _ b hb, sub_zero]
  refine ⟨WithLp.toLp 2 fun i => chartValues (u := u) R i.1 i.2, fun e b => ?_⟩
  have h2 := congrFun (lift_of_read (u := u) P.side_odd hn₂ R e (hR e)) b
  have h3 : extendChart (fun c => (WithLp.toLp 2 (fun i : Fin 3 × ChartBondIndex L u n => chartValues (u := u) R i.1 i.2) :
      StepFluctuation L u n) (e, c)) b = R e b := h2
  rw [h3]; show _ + (X e b - _) = _; ring
private theorem peel (P : ChainFacts a ρA L N) (u : ℕ) : ∀ (j n : ℕ) [NeZero n], N ≤ n → ∀ X : LevelChain L (j + 1) n,
    IsTreeGauge (j + 1) n X → ∃ Z : LevelChain L j n, IsTreeGauge j n Z ∧
      ∃ η : StepFluctuation L u (fineSide L j n), extendChain a ρA u j n Z η = X
  | 0, n, _, hn, X, ⟨h1, _⟩ => by
    obtain ⟨η, hη⟩ := peel_one P u n hn (chainTop 1 n X) (chainTop 0 (n * L) (chainLower X)) h1
    exact ⟨chainTop 1 n X, trivial, η, chain_ext (funext fun e => funext (hη e)) rfl⟩
  | j + 1, n, _, hn, X, ⟨h1, h2⟩ => by
    obtain ⟨Z', hZ', η, hη⟩ := peel P u j (n * L) (side_step P hn) (chainLower X) h2
    refine ⟨attachTop Z' (chainTop (j + 1 + 1) n X), ⟨fun e b hb => ?_, hZ'⟩, η, chain_ext hη rfl⟩
    have h3 := h1 e b hb; rwa [← hη, chainTop_extendChain] at h3
end Tree
private theorem carries_block {ι : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq (Fin 3 × ι)] {S : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ} {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (hSp : S.PosSemidef) (hS : ∀ i j, S i j = if i.1 = j.1 then H⁻¹ i.2 j.2 else 0) :
    Carries Set.univ (blockForm H) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3 × ι)) S) := by
  refine ⟨inferInstance, fun w _ => ?_⟩
  let c : Fin 3 × ι → ℝ := fun i => H.mulVec (fun b => w (i.1, b)) i.2
  have hfc : ⇑(blockForm H w) = fun x => ∑ i, x i * c i := funext fun x => by
    rw [blockForm_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => hH.isHermitian.isSymm.dotProduct_mulVec_comm
  have hSc : S.mulVec c = fun i => w i := by
    have hU := (Matrix.isUnit_iff_isUnit_det _).1 hH.isUnit
    funext i; rw [block_mulVec hS]; change H⁻¹.mulVec (H.mulVec fun b => w (i.1, b)) i.2 = w i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  let v : EuclideanSpace ℝ (Fin 3 × ι) := WithLp.toLp 2 c
  have hl : (fun x : EuclideanSpace ℝ (Fin 3 × ι) => ∑ i, x i * c i) = fun x => inner ℝ v x :=
    funext fun x => by simp [v, PiLp.inner_apply, mul_comm]
  have hdiag : blockForm H w w = c ⬝ᵥ S.mulVec c := by rw [hSc, dotProduct_comm]; exact congrFun hfc w
  rw [hdiag, hfc, hl, (measurePreserving_inner_multivariateGaussian hSp v).map_eq, inner_zero_right] <;> rfl
-- Built
variable {a ρA : ℝ} {L N : ℕ} [NeZero L]
private theorem carries_fluctuation (P : ChainFacts a ρA L N) (u m : ℕ) [NeZero m] (hm : N ≤ m) :
    Carries Set.univ (blockForm (trivialHessian a L u m)) (fluctuationGaussian a L 1 u m) :=
  carries_block (P.posDef u m hm) (GoodStateColdLaw.fluctuationCov_posSemidef (P.posDef u m hm))
    (fun _ _ => by simp [fluctuationCov])
private theorem measurable_fluctuation (u m : ℕ) (f : StepFluctuation L u m →ₗ[ℝ] ℝ) : Measurable f :=
  (LinearMap.continuous_of_finiteDimensional f).measurable
private def builtLaw (a ρA : ℝ) (L : ℕ) [NeZero L] (s n : ℕ) [NeZero n] (ρ₀ : Measure (LevelChain L 0 n)) :
    (j : ℕ) → Measure (LevelChain L j n)
  | 0 => ρ₀
  | j + 1 => ((builtLaw a ρA L s n ρ₀ j).prod (fluctuationGaussian a L 1 (s - j - 1) (fineSide L j n))).map
      fun w => extendChain a ρA (s - j - 1) j n w.1 w.2
private theorem built (P : ChainFacts a ρA L N) (s n : ℕ) [NeZero n] (hn : N ≤ n) : ∃ μ : Measure
    (LevelChain L s n), IsCanonicalGaussian (levelEnergy a s n) μ ∧ AdjacentLevelFactorization a ρA μ := by
  obtain ⟨B₀, ρ₀, hB₀, hE₀, hρ₀⟩ := carries_of_squares (sos_part P s 0 n hn)
  have hV (j : ℕ) (f : LevelChain L j n →ₗ[ℝ] ℝ) : Measurable f := (LinearMap.continuous_of_finiteDimensional f).measurable
  have hstage (j) : j ≤ s → ∃ B : LevelChain L j n →ₗ[ℝ] LevelChain L j n →ₗ[ℝ] ℝ, IsPsd B ∧
      (∀ x, B x x = partEnergy a (s - j) j n x) ∧ Carries {w | IsTreeGauge j n w} B (builtLaw a ρA L s n ρ₀ j) := by
    induction j with
    | zero => exact fun _ => ⟨B₀, hB₀, hE₀, hρ₀⟩
    | succ j ih =>
      intro hj; obtain ⟨B, hB, hBE, hC⟩ := ih (by omega)
      have hm := WeightedResponses.le_fineSide_of_pos P.side_odd.pos hn j
      have hu : s - j - 1 + 1 = s - j := by omega
      have hu' : s - (j + 1) = s - j - 1 := by omega
      obtain ⟨B', hB', hBE'⟩ := form_of_squares (sos_part P (s - j - 1) (j + 1) n hn)
      refine ⟨B', hB', fun x => by rw [hu']; exact hBE' x, ?_⟩
      refine Carries.step (hV j) (measurable_fluctuation (s - j - 1) _) (hV (j + 1)) hB
        (blockForm_psd (P.posDef _ _ hm)) hB' hC (carries_fluctuation P _ _ hm) (growLinear a ρA (s - j - 1) j n)
        (measurable_extendChain (L := L) a ρA (s - j - 1) j n) (fun x y => ?_) (peel P (s - j - 1) j n hn)
      · show B' (extendChain a ρA (s - j - 1) j n x y) (extendChain a ρA (s - j - 1) j n x y) = _
        rw [hBE', energy_grow P _ j n hn, hu, hBE]
  obtain ⟨B, hB, hBE, hC⟩ := hstage s le_rfl
  have hfun : (fun x => B x x) = levelEnergy a s n := funext fun x => by rw [hBE, Nat.sub_self, part_zero P]
  have hcan : IsCanonicalGaussian (fun x => B x x) (builtLaw a ρA L s n ρ₀ s) :=
    hC.canonical hB fun w => by
      obtain ⟨k, hk, -, ht⟩ := TreeGaugeConstruction.exists_flat_gauge P.side_odd a s n (P.period_ge.trans hn) w fun _ _ => 0
      exact ⟨k, (congrFun hfun k).trans hk, ht⟩
  -- Truncating one extension forgets exactly the independent fluctuation.
  have hdown (j : ℕ) (h : j ≤ s) : (builtLaw a ρA L s n ρ₀ s).map (truncateTop j s n h) = builtLaw a ρA L s n ρ₀ j := by
    induction h using Nat.decreasingInduction with
    | self =>
      rw [show truncateTop (L := L) s s n le_rfl = id from funext (truncateTop_self s n le_rfl), Measure.map_id]
    | of_succ j hj ih =>
      have e : truncateTop (L := L) j s n (Nat.le_of_succ_le hj) =
          truncateTop j (j + 1) n (Nat.le_succ j) ∘ truncateTop (j + 1) s n hj :=
        funext fun X => (truncateTop_comp j (j + 1) s n (Nat.le_succ j) hj X).symm
      have := (carries_fluctuation P (s - j - 1) _ (WeightedResponses.le_fineSide_of_pos P.side_odd.pos hn j)).prob
      rw [e, ← Measure.map_map (measurable_truncateTop _ _ _ _) (measurable_truncateTop _ _ _ _), ih,
        builtLaw, Measure.map_map (measurable_truncateTop _ _ _ _) (measurable_extendChain (L := L) a ρA (s - j - 1) j n)]
      simp only [Function.comp_def, top_of_grow]; exact measurePreserving_fst.map_eq
  refine ⟨builtLaw a ρA L s n ρ₀ s, hfun ▸ hcan, fun j hj => ?_⟩
  rw [hdown (j + 1) hj, hdown j (Nat.le_of_succ_le hj)]; rfl
end ChainDownward
open ChainDownward TorusFields TorusPaths TorusLumps StepCosts TopLevelSites BlockAverages WeightedResponses CompletedForms
open ColdStepAtMirrorFrames MomentMethod
theorem chainBuiltDownward (hB : bareMaxwellFormStatement)
    (hH : trivialHessianPosDefStatement) : chainBuiltDownwardStatement := by
  refine @fun a _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, fun _ _ _ Tb _ _ hD hCS _ _ _ => ?_⟩
  obtain ⟨c₀, nss, hT, -⟩ := id hCS; have hcH : c₀.Admissible Tb.coupling Tb.side := hT.2.2.2.2.2.2.2
  have hρ : 0 < c₀.ρA := by simpa only [hT.2.2.1] using hD.chain.2.2.2.1
  refine ⟨0, fun y _ _ _ => ?_⟩
  have P : ChainFacts Tb.coupling Tb.ρA (Tb.stepParameters y).side 64 :=
    { a_pos := lt_of_lt_of_le one_pos hD.a_ge
      side_odd := hD.L_odd
      period_ge := by decide
      square := fun u n _ hn Y η => by
        obtain ⟨P, hf, hc⟩ := admissibleMaxwellStep Tb hD u n hn
        exact ResponseInTheExpansion.MaxwellStepProof.maxwellStep_identity P hf hc Y η
      bare := fun m _ A A' => hB _ _ m A A'
      posDef := fun u n _ hn => (hH Tb.coupling Tb.side c₀ hD.a_ge hD.L_odd hD.L_ge hcH hρ u n hn).1 }
  exact ⟨fun u n _ hn => GoodStateColdLaw.fluctuationCov_posSemidef (P.posDef u n hn), fun s n _ hn => built P s n hn⟩
end YangMills.Construction.MomentLaw
end
