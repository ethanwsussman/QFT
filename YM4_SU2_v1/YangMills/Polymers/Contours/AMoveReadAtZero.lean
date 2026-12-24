import YangMills.Minimizers.FiniteBondPerturbations
import YangMills.Lattice.Analysis.FiniteProductEstimates
import YangMills.Polymers.Frames.SmoothNearACompactSetProof
noncomputable section
open scoped Quaternion Topology
namespace YangMills.Construction.BondMoves
open BlockAverages TorusFields
variable {n : ℕ}
theorem norm_imaginaryBasis (i : Fin 3) : ‖imaginaryBasis i‖ = 1 := by
  have h : Quaternion.normSq ((imaginaryBasis i : imaginaryQuaternions) : ℍ[ℝ]) = 1 := by
    fin_cases i <;> (rw [Quaternion.normSq_def']; simp [imaginaryBasis])
  change ‖((imaginaryBasis i : imaginaryQuaternions) : ℍ[ℝ])‖ = 1
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, h, Real.sqrt_one]
-- A list of directions can repeat a bond. Sum its contributions before exponentiating.
section Directions
variable {β V : Type} [Fintype β] [DecidableEq β] [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
def directions (c : Fin r → β) (X : Fin r → V) : (Fin r → ℝ) →L[ℝ] (β → V) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).smulRight (Pi.single (c j) (X j))
theorem directions_single (c : Fin r → β) (X : Fin r → V) (l : Fin r) :
    directions c X (Pi.single l 1) = Pi.single (c l) (X l) := by simp [directions, Pi.single_apply, ite_smul]
theorem directions_apply (c : Fin r → β) (X : Fin r → V) (σ : Fin r → ℝ) (b : β) :
    directions c X σ b = ∑ j, if c j = b then σ j • X j else 0 := by
  simp only [directions, _root_.sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, eq_comm (a := b)]

/-- The coordinate section lets one test smoothness on lists of individual bonds. -/
theorem contDiffAt_of_directions {order : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (β → imaginaryQuaternions) → E} (h : ∀ q (c : Fin q → β) (X : Fin q → imaginaryQuaternions),
    ContDiffAt ℝ order (f ∘ directions c X) 0) : ContDiffAt ℝ order f 0 := by
  obtain ⟨q, c, X, s, hs⟩ := LocalReparametrization.exists_coordinateSection β
    (ContinuousLinearMap.id ℝ imaginaryQuaternions)
  have key (A) : directions c X (s A) = A := funext fun b => (directions_apply c X (s A) b).trans (hs A b)
  have he : f = (f ∘ directions c X) ∘ s := funext fun A => congrArg f (key A).symm
  have hc : ContDiffAt ℝ order (f ∘ directions c X) (s 0) := by rw [map_zero]; exact h q c X
  rw [he]
  exact hc.comp 0 (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := order)
    (E := β → imaginaryQuaternions) (F := Fin q → ℝ) s).contDiffAt
end Directions
def bondMoveLinear {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (β : TorusBond n) :
    (Fin k → ℝ) →L[ℝ] imaginaryQuaternions :=
  ∑ l, if c l = β then (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) l).smulRight (X l) else 0
theorem bondMoveLinear_apply {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (β : TorusBond n)
    (τ : Fin k → ℝ) : bondMoveLinear c X β τ = ∑ l, if c l = β then τ l • X l else 0 := by
  simp only [bondMoveLinear, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
theorem norm_bondMoveLinear_le {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (β : TorusBond n) : ‖bondMoveLinear c X β‖ ≤ ∑ l, ‖X l‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun τ => ?_
  rw [bondMoveLinear_apply, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  split_ifs
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm τ l) (norm_nonneg _)
  · rw [norm_zero]; positivity
theorem contDiff_exp_imaginary : ContDiff ℝ ⊤ fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ]) := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) Set.univ := fun x _ => NormedSpace.exp_analytic x
  exact h.contDiff.comp imaginaryQuaternions.subtypeL.contDiff
theorem norm_iteratedFDeriv_exp_comp_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ξ : E →L[ℝ] imaginaryQuaternions) {j : ℕ} {C : ℝ}
    (τ : E) (hC : ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) (Ξ τ)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun σ => NormedSpace.exp ((Ξ σ : imaginaryQuaternions) : ℍ[ℝ])) τ‖ ≤ C * ‖Ξ‖ ^ j := by
  exact (ScaleDerivatives.norm_iteratedFDeriv_affine_le_mul (x := τ) (n := j)
    Ξ.toContinuousAffineMap (R := ‖Ξ‖) le_rfl (contDiff_exp_imaginary.of_le le_top).contDiffAt
    le_rfl).trans (mul_le_mul_of_nonneg_right hC (by positivity))
theorem norm_iteratedFDeriv_moved_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : ℍ[ℝ] →L[ℝ] F) (hL : ‖L‖ ≤ 1) (Ξ : E →L[ℝ] imaginaryQuaternions) {j : ℕ} {C : ℝ}
    (τ : E) (hC : ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) (Ξ τ)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun σ => L (NormedSpace.exp ((Ξ σ : imaginaryQuaternions) : ℍ[ℝ]))) τ‖ ≤ C * ‖Ξ‖ ^ j := by
  have hd := (contDiff_exp_imaginary.comp Ξ.contDiff).contDiffAt (x := τ)
  exact (L.norm_iteratedFDeriv_comp_left hd (n := j) le_top).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (norm_iteratedFDeriv_exp_comp_le Ξ τ hC))

/-- Bound a finite jet of a composition using only smoothness at the two points. -/
theorem norm_iteratedFDeriv_comp_at {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F}
    {x : E} {j N : ℕ} {C D : ℝ} (hj : j ≤ N) (hg : ContDiffAt ℝ N g (f x)) (hf : ContDiffAt ℝ N f x)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hb : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) (hd : ∀ i, 1 ≤ i → i ≤
    j → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) : ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ (Nat.factorial N : ℝ) * C * D ^ N := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn (m := N) le_rfl (by simp)
  obtain ⟨t, htu, ht, ht'⟩ := mem_nhds_iff.mp hu
  obtain ⟨v, hv, hfv⟩ := hf.contDiffOn (m := N) le_rfl (by simp)
  have hpre := hf.continuousAt.preimage_mem_nhds (ht.mem_nhds ht')
  obtain ⟨s, hsub, hs, hs'⟩ := mem_nhds_iff.mp (Filter.inter_mem hv hpre)
  have hfs : ContDiffOn ℝ N f s := hfv.mono fun _ hw => (hsub hw).1
  have hm := norm_iteratedFDerivWithin_comp_le (n := j) (C := C) (D := D)
    (hgu.mono htu) hfs (by exact_mod_cast hj) ht.uniqueDiffOn hs.uniqueDiffOn
    (fun _ hw => (hsub hw).2) hs' (fun i hi => by simpa only [iteratedFDerivWithin_of_isOpen i ht ht'] using hb i hi)
    (fun i h1 hi => by simpa only [iteratedFDerivWithin_of_isOpen i hs hs'] using hd i h1 hi)
  rw [iteratedFDerivWithin_of_isOpen j hs hs'] at hm
  have hfac : (Nat.factorial j : ℝ) ≤ Nat.factorial N := by exact_mod_cast Nat.factorial_le hj
  exact hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC)
    (pow_le_pow_right₀ hD hj) (by positivity) (by positivity))

theorem perturb_eq_expUnit_mul {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (σ : Fin k → ℝ) (W : TorusField n) (x : TorusSite n) (i : Fin 4) :
    perturb c X σ W x i = expUnit (bondMoveLinear c X (x, i) σ) * W x i := by rw [bondMoveLinear_apply]; rfl
abbrev PerturbReparametrization {n k : ℕ} (a : ℕ → ℝ) (V : TorusField n) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (τ₀ : Fin k → ℝ) : Prop := ∃ (q : ℕ) (C : Fin q → TorusBond n)
    (Y : Fin q → imaginaryQuaternions) (A : (Fin k → ℝ) → (Fin q → ℝ)), q ≤ k * 3 ∧ AreUnitVectors Y ∧
    ContDiffAt ℝ 40 A τ₀ ∧ A τ₀ = 0 ∧ (∀ᶠ τ in 𝓝 τ₀, perturb c X τ V = perturb C Y (A τ) (perturb c X τ₀ V)) ∧
    (k ≤ 3 → AreUnitVectors X → ∀ j, 1 ≤ j → j ≤ 40 → ‖iteratedFDeriv ℝ j A τ₀‖ ≤ a j)
abbrev PerturbReparametrizationBounds (a : ℕ → ℝ) : Prop := ∀ (n : ℕ) (V : TorusField n) (k : ℕ)
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ₀ : Fin k → ℝ), PerturbReparametrization a V c X τ₀
def PerturbLocallyReparametrized : Prop := ∃ a, PerturbReparametrizationBounds a
end YangMills.Construction.BondMoves
end

namespace YangMills.Construction.WilsonDerivatives
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
def BoundedDerivativesOfWilsonAction : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (W : TorusField n),
    ContDiffThreeAt (wilsonAction Finset.univ) W ∧
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      |mixedDeriv (wilsonAction Finset.univ) W c X| ≤ C
end YangMills.Construction.WilsonDerivatives

namespace YangMills.Construction.QuaternionExponential
open scoped Quaternion
open BlockAverages BondMoves
def IteratedDerivBounded : Prop := ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ N, ∀ v : imaginaryQuaternions,
    ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ C ^ j
noncomputable def expImaginary : imaginaryQuaternions → ℍ[ℝ] := fun w => NormedSpace.exp (w : ℍ[ℝ])
noncomputable def halveImaginary : imaginaryQuaternions →L[ℝ] imaginaryQuaternions :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ imaginaryQuaternions
theorem expImaginary_eq_sq_halve (v : imaginaryQuaternions) :
    expImaginary v = (expImaginary ∘ halveImaginary) v * (expImaginary ∘ halveImaginary) v := by
  unfold expImaginary; have hr := NormedSpace.expSeries_radius_eq_top ℝ ℍ[ℝ]
  rw [Function.comp_apply, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _)
    (by rw [hr]; simp) (by rw [hr]; simp)]
  simp only [halveImaginary, _root_.smul_apply, ContinuousLinearMap.id_apply, Submodule.coe_smul, ← add_smul]
  norm_num
theorem norm_halveImaginary_le : ‖halveImaginary‖ ≤ 1 / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp [halveImaginary, norm_smul]
/-- A geometric bound on the jets survives doubling the ball. Halving the
argument gives rate C/2, and Leibniz's formula adds the two rates. -/
theorem iteratedDerivBounded_holds : IteratedDerivBounded := fun N => by
  have hs : ContDiff ℝ ⊤ expImaginary := contDiff_exp_imaginary
  obtain ⟨M, hM, hb⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := N)
    (F := expImaginary) (isCompact_closedBall (0 : imaginaryQuaternions) 1) fun _ _ => (hs.of_le le_top).contDiffAt
  let C := 1 + M; have hC : 1 ≤ C := le_add_of_nonneg_right hM.le
  have hstep (m : ℕ) : ∀ v : imaginaryQuaternions, ‖v‖ ≤ 2 ^ m → ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j expImaginary v‖ ≤ C ^ j := by
    induction m with
    | zero =>
      intro v hv j hj; by_cases h : j = 0
      · subst j
        simp [norm_iteratedFDeriv_zero, expImaginary, CStarRing.norm_of_mem_unitary (exp_imaginary_mem_unitary v)]
      exact (hb j hj v (by simpa using hv)).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hC (by omega)))
    | succ m ih =>
      intro v hv j hj
      have hu : ‖halveImaginary v‖ ≤ 2 ^ m := by
        rw [pow_succ] at hv
        exact (halveImaginary.le_of_opNorm_le_of_le norm_halveImaginary_le hv).trans_eq (by ring)
      have bound (i : ℕ) (hi : i ≤ j) :
          ‖iteratedFDeriv ℝ i (expImaginary ∘ halveImaginary) v‖ ≤ (C * (1/2)) ^ i * 1 := by
        rw [mul_one, mul_pow]
        exact (norm_iteratedFDeriv_exp_comp_le halveImaginary v (ih _ hu i (hi.trans hj))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg halveImaginary) norm_halveImaginary_le i)
            (pow_nonneg (zero_le_one.trans hC) i))
      have hd := hs.comp halveImaginary.contDiff
      have h := FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add hd hd v (n := j)
        (by exact_mod_cast le_top) (p := C * (1/2)) (q := C * (1/2)) (F := 1) (G := 1) bound bound
      rwa [← funext expImaginary_eq_sq_halve, show C * (1/2) + C * (1/2) = C by ring, one_mul, mul_one] at h
  refine ⟨C, hC, fun j hj v => ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_two : (1 : ℝ) < 2); exact hstep m v hm.le j hj
end YangMills.Construction.QuaternionExponential
