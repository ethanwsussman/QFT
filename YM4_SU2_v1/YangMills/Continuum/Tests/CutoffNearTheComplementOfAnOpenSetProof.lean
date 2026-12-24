import YangMills.Continuum.Tests.FirstFactsOnTheTestSpacesProof
open scoped ContDiff ENNReal
noncomputable section
namespace YangMills.Construction.TestSpaces
namespace TensorApprox
open BumpApprox Elementary
variable {n : ℕ}
theorem abs_apply_le_euclidNormVec (v : Fin 4 → ℝ) (μ : Fin 4) :
    |v μ| ≤ TorusMetric.euclidNormVec v := Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i)) (Finset.mem_univ μ))
theorem dist_le_of_forall_euclidNormVec_le {x z : PointTuple n} {r : ℝ} (hr : 0 ≤ r)
    (hxz : ∀ i, TorusMetric.euclidNormVec (x i - z i) ≤ r) : dist x z ≤ r := by
  refine (dist_pi_le_iff hr).2 fun i => (dist_pi_le_iff hr).2 fun μ => ?_
  simpa only [Real.dist_eq] using! (abs_apply_le_euclidNormVec (x i - z i) μ).trans (hxz i)
theorem rescaledBump_mem_disjointSupportTuples {V : Set (PointTuple n)} {O : Set (Fin 4 → ℝ)}
    (hV : ∀ x ∈ V, (∀ i, x i ∈ O) ∧ Function.Injective x) {ψ : (Fin 4 → ℝ) → ℝ} {r : ℝ} {z : PointTuple n} (hr : 0 ≤ r)
    (hz : ∀ x : PointTuple n, (∀ i, TorusMetric.euclidNormVec (x i - z i) ≤ r) → x ∈ V)
    (hs : ∀ v, rescaledBump ψ r v ∈ (smoothCompactSupp Set.univ : Set ((Fin 4 → ℝ) → ℝ)) ∧
      tsupport (rescaledBump ψ r v) ⊆ {u | TorusMetric.euclidNormVec (u - v) ≤ r}) :
    (fun i => rescaledBump ψ r (z i)) ∈ disjointSupportTuples O n ∧
      HasSmoothComponents O fun i => rescaledBump ψ r (z i) := by
  -- Move every coordinate whose bump meets u to u at once. The new tuple
  -- still lies in V, so injectivity allows at most one such coordinate.
  classical
  let y (u) (i) := if u ∈ tsupport (rescaledBump ψ r (z i)) then u else z i
  have hy u := hV (y u) (hz _ fun i => by
    unfold y; split
    · exact (hs _).2 ‹_›
    · simpa [TorusMetric.euclidNormVec] using hr)
  have hsm (i) : rescaledBump ψ r (z i) ∈ (smoothCompactSupp O : Set ((Fin 4 → ℝ) → ℝ)) := by
    exact ⟨(hs _).1.1, (hs _).1.2.1, fun u hu => by simpa [y, hu] using (hy u).1 i⟩
  refine ⟨⟨fun i => ⟨(hsm i).1.of_le (by simp), (hsm i).2⟩, @fun i j hij => ?_⟩, hsm⟩
  exact Set.disjoint_left.mpr fun u hi hj => hij ((hy u).2 (by simp only [y, ite_eq_left hi, ite_eq_left hj]))
private theorem exists_standardBumpR4 : ∃ b : (Fin 4 → ℝ) → ℝ, IsStandardBumpR4 b := by
  obtain ⟨j, hj⟩ := exists_standardBump 1; refine ⟨fun u => j fun _ => u, ?_⟩
  have hsame : (fun x : PointTuple 1 => j fun _ => x 0) = j := funext fun x => by
    congr 1; funext i; rw [Subsingleton.elim i 0]
  show IsStandardBump (fun x : PointTuple 1 => j fun _ => x 0); exact hsame.symm ▸ hj
theorem approxByTensorSums_of_injective (k : ℕ) {V : Set (PointTuple n)} {O : Set (Fin 4 → ℝ)} (hVo : IsOpen V)
    (hV : ∀ x ∈ V, (∀ i, x i ∈ O) ∧ Function.Injective x) : ApproxByTensorSums V O k := by
  rintro φ ⟨hφs, hφc, hφV⟩ ε hε; obtain ⟨ψ, hψ⟩ := exists_standardBumpR4
  have hKc : IsCompact (tsupport φ) := hφc; obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open hVo hφV
  have hK' : IsCompact (Metric.cthickening 1 (tsupport φ)) := hKc.cthickening
  obtain ⟨ρ, hρ⟩ := (hK'.image SchwartzTruncation.continuous_tupleNorm).bddAbove
  have hW : 0 < (1 + ρ ^ 2) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨ε₁, hε₁, hap⟩ := tensorBumpApproximation_holds n φ ⟨hφs, hφc, Set.subset_univ _⟩ k
    (ε / (1 + ρ ^ 2) ^ ((k : ℝ) / 2)) (div_pos hε hW)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε₁ (lt_min hδ one_pos))
  obtain ⟨hr₁, hrδ, hr1⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).mp hr'
  obtain ⟨m, z, c, hTK, hnear⟩ := hap ψ hψ r hr hr₁.le; have hs := rescaledBump_props hψ hr
  let f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ := fun j i => rescaledBump ψ r (z j i)
  have hsep (j) : f j ∈ disjointSupportTuples O n ∧ HasSmoothComponents O (f j) := by
    refine rescaledBump_mem_disjointSupportTuples hV hr.le (fun x hx => hδV ?_) hs
    exact Metric.mem_thickening_iff.2 ⟨z j, hTK j, (dist_le_of_forall_euclidNormVec_le hr.le hx).trans_lt hrδ⟩
  have hvan (x) (hx : x ∉ Metric.cthickening 1 (tsupport φ)) : (φ - tensorSum ψ r z c) x = 0 := by
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (Metric.self_subset_cthickening _ hm)
    suffices hRx : tensorSum ψ r z c x = 0 by simp [hφx, hRx]
    · refine Finset.sum_eq_zero fun j _ => ?_
      suffices ht : tensorProd (f j) x = 0 by
        change c j * ((tensorProd (f j) x : ℝ) : ℂ) = 0; simp [ht]
      by_contra ht; apply hx
      refine Metric.mem_cthickening_of_dist_le x (z j) 1 _ (hTK j)
        ((dist_le_of_forall_euclidNormVec_le hr.le fun i => ?_).trans hr1.le)
      apply (hs (z j i)).2; exact subset_tsupport _ fun hi => ht (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨m, c, f, hsep, ?_⟩
  have hb := weightedSeminorm_le_of_closedBall (φ := φ - tensorSum ψ r z c) (ρ := ρ)
    (fun x hx => hvan x fun hm => hx (hρ ⟨x, hm, rfl⟩)) k
  exact hb.trans ((mul_le_mul' le_rfl hnear).trans_eq (by
    rw [← ENNReal.ofReal_mul hW.le, mul_div_cancel₀ _ hW.ne']))
end TensorApprox
open MeasureTheory BumpApprox Elementary SchwartzTruncation
variable {n : ℕ}
private theorem sub_triangle (x y z : PointTuple n) : tupleNorm (x - z) ≤ tupleNorm (x - y) + tupleNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using tupleNorm_add_le (x - y) (y - z)
private theorem near_support {f : PointTuple n → ℝ} {x : PointTuple n}
    (hx : x ∈ tsupport f) {e : ℝ} (he : 0 < e) : ∃ y, tupleNorm (x - y) < e ∧ f y ≠ 0 :=
  mem_closure_iff.1 hx {y | tupleNorm (x - y) < e}
    (isOpen_lt (continuous_tupleNorm.comp (continuous_const.sub continuous_id)) continuous_const)
    (by simpa [tupleNorm] using he)

-- Smooth the union of the exterior and the forbidden points at one common scale.
private theorem exists_cutoff {j : PointTuple n → ℝ} (hj : IsStandardBump j)
    (V : Set (PointTuple n)) {φ : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) {e : ℝ} (he : 0 < e) :
    ∃ χ : PointTuple n → ℝ, ContDiff ℝ ∞ χ ∧
      (fun x => ((1 - χ x : ℝ) : ℂ) * φ x) ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)) ∧
      (∀ x ∈ tsupport χ, tupleNorm x < e⁻¹ → ∃ z ∈ Vᶜ, tupleNorm (x - z) ≤ 4 * e) ∧
      ∀ γ x, |multiDeriv γ χ x| ≤ derivL1Mass j γ * (e ^ idxOrder γ)⁻¹ := by
  let R := e⁻¹ + 4 * e
  let U := {x : PointTuple n | R ≤ tupleNorm x ∨ x ∈ Vᶜ}
  let Z := {y : PointTuple n | ∃ z ∈ U, tupleNorm (y - z) < 2 * e}
  have hop (z : PointTuple n) (r : ℝ) : IsOpen {y | tupleNorm (y - z) < r} :=
    isOpen_lt (continuous_tupleNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hZ : IsOpen Z := by
    apply isOpen_iff_forall_mem_open.2; rintro y ⟨z, hz, hy⟩
    exact ⟨_, fun w hw => ⟨z, hz, hw⟩, hop z (2 * e), hy⟩
  obtain ⟨-, hs, -, hone, hzero, hd⟩ := regularizedIndicator_props hj hZ.measurableSet he
  generalize regularizedIndicator j Z e = χ at hs hone hzero hd
  let ψ := fun x => ((1 - χ x : ℝ) : ℂ) * φ x
  have hsub (x) (hx : x ∈ tsupport ψ) : x ∉ U := fun hU => by
    obtain ⟨y, hy, hψ⟩ := mem_closure_iff.1 hx _ (hop x e) (by simpa [tupleNorm] using he)
    have h1 := hone y fun w hw =>
      ⟨x, hU, (sub_triangle w y x).trans_lt (add_lt_add hw hy |>.trans_eq (two_mul e).symm)⟩
    exact hψ (by simp [ψ, h1])
  refine ⟨χ, hs, ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul hφ,
    (isCompact_closedBall (0 : PointTuple n) R).of_isClosed_subset (isClosed_tsupport ψ) ?_,
    fun x hx => by_contra fun h => hsub x hx (Or.inr h)⟩, ?_, fun γ x => (hd γ).2 x⟩
  · intro x hx; rw [mem_closedBall_zero_iff]
    exact (SharedEstimates.norm_le_tupleNorm x).trans (le_of_not_ge fun h => hsub x hx (Or.inl h))
  · intro x hx hsmall; obtain ⟨y, hy, hχ⟩ := near_support hx he
    obtain ⟨w, hw, z, hz, hwz⟩ := Set.nonempty_iff_ne_empty.2 (mt (hzero y) hχ)
    change tupleNorm (w - y) < e at hw; rw [BumpApprox.tupleNorm_sub_comm] at hw
    have hdist : tupleNorm (x - z) ≤ 4 * e := by linarith [sub_triangle x y z, sub_triangle y w z]
    refine ⟨z, Or.resolve_left hz ?_, hdist⟩
    have h := tupleNorm_add_le (z - x) x; rw [sub_add_cancel, BumpApprox.tupleNorm_sub_comm] at h
    unfold R; linarith

private def radius (x : PointTuple n) := Real.sqrt (1 + tupleNorm x ^ 2)
private theorem radius_pow (x : PointTuple n) (p : ℕ) : (1 + tupleNorm x ^ 2) ^ ((p : ℝ) / 2) = radius x ^ p := by
  rw [radius, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]; congr 1; ring
private theorem one_le_radius (x : PointTuple n) : 1 ≤ radius x :=
  (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg (tupleNorm x)])
private theorem radius_pos (x : PointTuple n) : 0 < radius x := zero_lt_one.trans_le (one_le_radius x)

-- At infinity use Schwartz decay. Near a forbidden point Taylor gives 2k+1 powers,
-- of which k absorb the weight and k absorb derivatives of the cutoff.
private theorem exists_decay (k : ℕ) {V : Set (PointTuple n)} {φ : PointTuple n → ℂ}
    (hφ : φ ∈ schwartzSet n) (hflat : VanishesToInfiniteOrderOff φ V) : ∃ B : ℝ, 0 ≤
    B ∧ ∀ e : ℝ, 0 < e → ∀ x : PointTuple n, (tupleNorm x < e⁻¹ → ∃ z ∈ Vᶜ, tupleNorm (x - z) ≤ 4 * e) →
    ∀ β : MultiIdx4 n, idxOrder β ≤ k → ‖multiDeriv β φ x‖ ≤ B * e ^ (k + 1) / radius x ^ k := by
  let r := k + (k + 1); let M := (weightedSeminorm (k + r) φ).toReal
  let A := (4 * (n : ℝ)) ^ r / (r.factorial : ℝ)
  have hm : 0 ≤ M := ENNReal.toReal_nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  have hM (x) (β) (hβ : idxOrder β ≤ k + r) : radius x ^ (k + r) * ‖multiDeriv β φ x‖ ≤ M := by
    rw [← radius_pow]
    exact (ENNReal.ofReal_le_iff_le_toReal (hφ.2 (k + r) (by unfold r; omega)).ne).1
      (weightedTerm_le_seminorm _ _ _ _ hβ)
  refine ⟨max M (A * 4 ^ r * M), hm.trans (le_max_left _ _), fun e he x hx β hβ => ?_⟩
  have hpos := radius_pos x; rw [le_div_iff₀ (by positivity), mul_comm]
  rcases le_or_gt e⁻¹ (radius x) with h | h
  · have ht : 1 ≤ radius x * e := (inv_le_iff_one_le_mul₀ he).1 h
    have hs := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_radius x) (Nat.le_add_left r k))
      (norm_nonneg _)).trans (hM x β (by omega))
    refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=k+1) ht)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hs.trans (le_max_left _ _)) (by positivity))
    simp only [r, pow_add, mul_pow]; ring
  · have hnorm : tupleNorm x ≤ radius x :=
      (Real.le_sqrt (show 0 ≤ tupleNorm x from Real.sqrt_nonneg _) (by positivity)).2 (by linarith)
    obtain ⟨z, hz, hdist⟩ := hx (hnorm.trans_lt h)
    have ht : radius x * e ≤ 1 := (le_div_iff₀ he).1 (h.le.trans_eq (one_div e).symm)
    have hT : ‖multiDeriv β φ x‖ ≤ A * tupleNorm (x - z) ^ r * M := by
      refine ConfigSpace.TaylorNearDiagonal.norm_iteratedPartial_le hφ.1
        (hflat.2.2 z hz).2.2 β x r (C := M) fun w _ γ hγ => ?_
      refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_radius w))).trans (hM w (β + γ) ?_)
      change ConfigSpace.MultiIndex.order _ ≤ _
      rw [ConfigSpace.TaylorNearDiagonal.order_add_eq, hγ]; exact Nat.add_le_add_right hβ _
    calc radius x ^ k * ‖multiDeriv β φ x‖
        ≤ radius x ^ k * (A * (4 * e) ^ r * M) := by
          refine mul_le_mul_of_nonneg_left (hT.trans ?_) (by positivity); gcongr
          exact Real.sqrt_nonneg _
      _ = (radius x * e) ^ k * (A * 4 ^ r * M * e ^ (k + 1)) := by simp only [r, pow_add, mul_pow]; ring
      _ ≤ A * 4 ^ r * M * e ^ (k + 1) := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ht)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem approxByCompactSuppInOpen_holds (k : ℕ) {V : Set (PointTuple n)} {φ : PointTuple n → ℂ}
    (hφ : φ ∈ schwartzSet n) (hflat : VanishesToInfiniteOrderOff φ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)), weightedSeminorm k (φ - ψ) ≤ ENNReal.ofReal ε := by
  obtain ⟨j, hj⟩ := exists_standardBump n
  obtain ⟨B, hB, hdecay⟩ := exists_decay k hφ hflat
  obtain ⟨C, hC⟩ := ((finite_setOf_idxOrder_le n k).image (derivL1Mass j)).bddAbove
  let T := 2 ^ k * |C| * B
  let e := min 1 (ε / (T + 1)); have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heε : T * e ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < T + 1)).1 (show e ≤ ε / (T + 1) from min_le_right _ _); nlinarith
  obtain ⟨χ, hs, hψ, hnear, hd⟩ := exists_cutoff hj V hφ.1 he; refine ⟨_, hψ, ?_⟩
  have hc : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have hdiff : φ - (fun y => ((1 - χ y : ℝ) : ℂ) * φ y) = fun y => (χ y : ℂ) * φ y := funext fun y => by
    simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hdiff]; refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ tsupport χ
  · have hχ (γ) (hγ : idxOrder γ ≤ k) : ‖multiDeriv γ (fun y => (χ y : ℂ)) x‖ ≤ |C| / e ^ k := by
      have h := multiDeriv_clm_comp Complex.ofRealCLM hs γ
      change multiDeriv γ (fun y => (χ y : ℂ)) = fun y => ((multiDeriv γ χ y : ℝ) : ℂ) at h
      rw [h, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
      exact (hd γ x).trans (mul_le_mul ((hC ⟨γ, hγ, rfl⟩).trans (le_abs_self _))
        (inv_anti₀ (by positivity) (pow_le_pow_of_le_one he.le he1 hγ)) (by positivity) (abs_nonneg _))
    have hprod := ConfigSpace.norm_iteratedPartial_mul_le k _ _ _ _ x hc hφ.1 hχ (hdecay e he x (hnear x hx)) α hα
    have hpos := radius_pos x
    rw [radius_pow]; refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (le_trans ?_ heε)
    unfold T; rw [pow_succ]
    apply le_of_eq; field_simp
  · rw [multiDeriv_eq_zero_of_not_mem (g := fun y => (χ y : ℂ) * φ y) (isClosed_tsupport χ)
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) α x hx, norm_zero, mul_zero]
    exact hε.le
end YangMills.Construction.TestSpaces
end

namespace YangMills.Construction.TestSpaces.TestSpaceFacts
open Set
variable {n : ℕ}
theorem tensorDenseAt_of_injective (k : ℕ) {U : Set (PointTuple n)} {W : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hW : ∀ x ∈ U, (∀ i, x i ∈ W) ∧ Function.Injective x) :
    TensorDenseAt U W k := fun ψ hψ hflat δ hδ => by
  have hhalf := half_pos hδ
  obtain ⟨φ, hm, h₁⟩ := approxByCompactSuppInOpen_holds k hψ hflat hhalf
  obtain ⟨m, a, g, hg, h₂⟩ := TensorApprox.approxByTensorSums_of_injective k hU hW φ hm _ hhalf
  have hc : ContDiff ℝ ∞ (tensorCombination a g) := by
    unfold tensorCombination; refine ContDiff.sum fun j _ => ?_
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Elementary.tensorProd_mem_smoothCompactSupp (hg j).1 (hg j).2).1)
  refine ⟨m, a, g, hg, ?_⟩
  have h := Elementary.weightedSeminorm_linComb_le (φ := ψ - φ)
    (φ' := φ - tensorCombination a g) 1 1 (hψ.1.sub hm.1) (hm.1.sub hc) k
  have e : Elementary.linComb 1 (ψ - φ) 1 (φ - tensorCombination a g) = ψ - tensorCombination a g := by
    funext x; simp [Elementary.linComb]
  rw [e, norm_one, ENNReal.ofReal_one, one_mul, one_mul] at h
  exact (h.trans (add_le_add h₁ h₂)).trans_eq (by
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves])
open MeasureTheory Elementary in
theorem singleIntegralBound : SingleIntegralBound := by
  intro k hk φ; have hp (u) := (weightIntegrand_pos k u).le
  have hi := integrable_weightIntegrand k hk; let A := (weightedSeminorm k φ.1).toReal
  have h (u : Fin 4 → ℝ) : ‖φ.1 fun _ => u‖ ≤ weightIntegrand k u * A := by
    have hw := weightedTerm_le_seminorm k φ.1 (fun _ => u) 0 (by simp [idxOrder])
    rw [multiDeriv_zero_idx, tupleNorm_sq, Fin.sum_univ_one] at hw
    have h' := (ENNReal.ofReal_le_iff_le_toReal (φ.2.1.2 k (by omega)).ne).1 hw
    unfold weightIntegrand
    rwa [neg_div, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  have hA := hi.mul_const A
  refine ⟨hA.mono' (φ.2.1.1.continuous.comp (by fun_prop : Continuous
    (fun u : Fin 4 → ℝ => (fun _ : Fin 1 => u)))).aestronglyMeasurable (Filter.Eventually.of_forall h), ?_⟩
  refine (norm_integral_le_of_norm_le hA (Filter.Eventually.of_forall h)).trans_eq ?_
  have he : weightIntegral k = ENNReal.ofReal (∫ u, weightIntegrand k u) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp)).symm
  rw [integral_mul_const, he, ENNReal.toReal_ofReal (integral_nonneg hp)]

theorem statement_holds (hTens : TensorProductBound ∧ FlatTensorProduct) : TestSpaceFacts.Statement :=
  ⟨hTens.1, hTens.2, singleIntegralBound, fun n k _ _ =>
    ⟨tensorDenseAt_of_injective k (U := distinctLocus n) (W := univ) ConfigSpace.isOpen_distinctArgs
       fun _ hx => ⟨fun _ => trivial, hx⟩,
     tensorDenseAt_of_injective k (U := positiveTimeLocus n) (W := upperHalfSpace) ConfigSpace.isOpen_posTimeSet
       fun _ hx => ⟨hx.2, hx.1⟩⟩⟩
end YangMills.Construction.TestSpaces.TestSpaceFacts
