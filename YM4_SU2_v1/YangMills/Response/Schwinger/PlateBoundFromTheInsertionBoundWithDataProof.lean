import YangMills.Response.Symmetry.MotionsOfPlatesAndQuarterRotationsProof
noncomputable section
open Filter Topology MeasureTheory Metric Set
open scoped Pointwise Convolution
namespace YangMills.Construction.EuclideanFunctionals.PlateAverages
/- At a fixed separation we can average a fine kernel against a coarser
one. The coarse bound controls the result. The error is paid for by
a small decrease in separation, using the cone semigroup estimate. -/
structure Kernel (r : ℝ) (k : R4 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 k
  supp : Function.support k ⊆ ball 0 r
  pos : ∀ x, 0 ≤ k x
  mass : ∫ x, k x = 1

section
variable {r : ℝ} {k : R4 → ℝ}
theorem Kernel.subset (h : Kernel r k) : tsupport k ⊆ closedBall 0 r :=
  closure_minimal (h.supp.trans ball_subset_closedBall) isClosed_closedBall
theorem Kernel.compact (h : Kernel r k) : HasCompactSupport k :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.subset
theorem Kernel.integrable (h : Kernel r k) : Integrable k :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact
theorem Kernel.norm_le (h : Kernel r k) {x : R4} (hx : x ∈ tsupport k) : ‖x‖ ≤ r := by simpa using h.subset hx
theorem Kernel.coord_le (h : Kernel r k) {x : R4} (hx : x ∈ tsupport k) :
    |x 3| ≤ r := (norm_le_pi_norm x 3).trans (h.norm_le hx)
open Moments (mem_C1c_iff_contDiff supp_eq_tsupport)
def dilate (k : R4 → ℝ) (r : ℝ) (x : R4) : ℝ := (r^4)⁻¹ * k (r⁻¹ • x)
theorem dilate_kernel (hk : Kernel 1 k) (hr : 0 < r) : Kernel r (dilate k r) := by
  refine ⟨contDiff_const.mul (hk.smooth.comp (show ContDiff ℝ 1 (fun x : R4 => r⁻¹ • x) by fun_prop)), ?_,
    fun x => mul_nonneg (by positivity) (hk.pos _), ?_⟩
  · intro x hx; have ht : r⁻¹ • x ∈ Function.support k := fun h => hx (by simp [dilate, h])
    have h : ‖r⁻¹ • x‖ < 1 := by simpa using hk.supp ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr, mul_one] at h; simpa using h
  · unfold dilate
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le, hk.mass]; simp [R4, hr.ne']

theorem kernels (m : SharpScale) : ∃ (k : ℝ → R4 → ℝ) (D : ℝ), 0 ≤ D ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Kernel r (k r) ∧ m.sharpNorm (k r) ≤ D * (r^5)⁻¹ := by
  let φ : ContDiffBump (0 : R4) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f := φ.normed volume
  have hf : Kernel 1 f := ⟨φ.contDiff_normed, φ.support_normed_eq.subset, φ.nonneg_normed, φ.integral_normed⟩
  obtain ⟨C, hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hf.compact hf.smooth one_ne_zero
  have hM : 0 ≤ 40 * m.M := by linarith [m.one_le]
  refine ⟨dilate f, max C (40 * m.M * K), ((norm_nonneg _).trans (hC 0)).trans (le_max_left _ _),
    fun r hr hr' => ⟨dilate_kernel hf hr, max_le ?_ ?_⟩⟩
  · refine ciSup_le fun x => ?_
    unfold dilate; rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have hc : (r^4)⁻¹ ≤ (r^5)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one hr.le hr' (by decide))
    rw [mul_comm]; exact mul_le_mul ((hC _).trans (le_max_left _ _)) hc (by positivity) (by positivity)
  · have hl : TestFunctions.lipConstR4 (dilate f r) ≤ K * (r^5)⁻¹ := by
      refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by positivity, fun x y => ?_⟩
      have h := hK.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (show 0 ≤ r⁻¹ by positivity)] at h
      unfold dilate; rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (r^4)⁻¹)).trans ?_
      change _ ≤ _ * TorusMetric.euclidNormVec (x-y)
      rw [show (r^4)⁻¹ * (↑K * (r⁻¹ * ‖x - y‖)) = (K : ℝ) * (r^5)⁻¹ * ‖x-y‖ by
        field_simp]
      exact mul_le_mul_of_nonneg_left (Moments.norm_le_euclidNormVec _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hl hM).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

abbrev cpx (k : R4 → ℝ) : R4 → ℂ := fun x => (k x : ℂ)

theorem Kernel.cpx_mem (hk : Kernel r k) : cpx k ∈ C1c ℂ :=
  (mem_C1c_iff_contDiff _).mpr ⟨Complex.ofRealCLM.contDiff.comp hk.smooth, hk.compact.comp_left Complex.ofReal_zero⟩
theorem supp_cpx (k : R4 → ℝ) : supp (cpx k) = tsupport k := by
  rw [supp_eq_tsupport]; simp [tsupport, Function.support, cpx]
theorem conv_comm (a b : R4 → ℂ) : «conv» a b = «conv» b a :=
  convolution_symm (f := a) (f' := b) (μ := volume) (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => mul_comm y x)

open scoped InnerProductSpace
open MotionMulRules (shiftFn shiftFree)
open SpectralPoint OneInsertionOperator
variable {m : SharpScale} {S : ConnFamily} {σ : EuclidFunctionalWithRecon m S} {c d B η : ℝ} {F A : FreeSep}

private def moved (σ : EuclidFunctionalWithRecon m S) (c d : ℝ) (x : R4) (G : FreeSep) :=
  σ.coneOp (ofRealPoint ((c-d) • timeVec - x)) (reconClass σ (pullDown c G))

private theorem moved_eq {G : FreeSep} (hG : G ∈ finCombIn (upperOpenHalf c))
    (x : R4) (hx : |x 3| ≤ c-d) : reconClass σ (pullDown d (shiftFree (-x) G)) = moved σ c d x G := by
  let v := (c-d) • timeVec - x
  have hv : 0 ≤ v 3 := by simpa [v, PeriodicLattice.coordVec] using sub_nonneg.mpr (abs_le.mp hx).2
  have hp : pullDown c G ∈ finCombIn upperHalf := by
    simpa only [MotionMulRules.smul_timeVec_time, add_neg_cancel] using!
      MotionMulRules.shiftFree_mem_above ((-c) • timeVec) c hG
  have hcls : reconClass σ (pullDown c G) = σ.recon.cls ⟨_, hp⟩ := dite_eq_left hp
  unfold moved; rw [hcls,σ.coneOp_cls _ hv]
  change readClass σ.recon.cls (shiftFree ((-d) • timeVec) (shiftFree (-x) G)) =
    readClass σ.recon.cls (shiftFree v (shiftFree ((-c) • timeVec) G))
  have he : (-d) • timeVec + -x = v + (-c) • timeVec := by unfold v; module
  rw [MotionMulRules.shiftFree_add, MotionMulRules.shiftFree_add, he]

private theorem moved_bounds (hσ : σ.ConeCondition) (hcd : d < c)
    (x : R4) (hx : |x 3| ≤ c-d) (G : FreeSep) : ‖moved σ c d x G‖ ≤ heightNorm σ c G ∧ (‖x‖ ≤ (c-d)/2048 →
      ‖moved σ c d 0 G - moved σ c d x G‖ ≤ (1/256) * heightNorm σ c G) := by
  let z := ofRealPoint ((c-d) • timeVec - x)
  have ht := sub_pos.mpr hcd
  have hz : 0 ≤ coneMargin z := by simpa [z, PeriodicLattice.coordVec] using sub_nonneg.mpr (abs_le.mp hx).2
  constructor
  · exact ((σ.coneOp z).le_of_opNorm_le (hσ.bound z hz) _).trans (one_mul _).le
  intro h
  have he : ofRealPoint ((c-d) • timeVec - 0) = AxialSmoothing.time (c-d) := funext fun i => by
    fin_cases i <;> simp [ofRealPoint,AxialSmoothing.time,PeriodicLattice.coordVec]
  have hd : dist z (AxialSmoothing.time (c-d)) ≤ (c-d)/2048 := by
    rw [← he, dist_eq_norm_sub]
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (c-d)/2048)).mpr fun i => ?_
    simpa [z, ofRealPoint, sub_sub_cancel_left] using (norm_le_pi_norm x i).trans h
  unfold moved; rw [he]; apply (σ.coneOp _ - σ.coneOp z).le_of_opNorm_le
  refine (AxialSmoothing.near_time σ hσ ht (hd.trans_lt (by linarith))).trans ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_; field_simp; ring

theorem heightNorm_mono (hσ : σ.ConeCondition) (hcd : d < c) {G : FreeSep} (hG : G ∈ finCombIn (upperOpenHalf c)) :
    heightNorm σ d G ≤ heightNorm σ c G := by
  have h₀ : |(0 : R4) 3| ≤ c-d := by simpa using (sub_nonneg.mpr hcd.le)
  have he := moved_eq (σ := σ) hG 0 h₀; rw [neg_zero, show shiftFree 0 G = G from one_actFree _] at he
  exact (congrArg norm he).trans_le (moved_bounds hσ hcd 0 h₀ G).1

/-- Moving the insertion across the gap from d to c acts on the two
reconstructed vectors by cone translations, one on either side. -/
private theorem shift_bound (hop : OneInsertionOperator.statement) (hσ : σ.ConeCondition)
    (htr : InsertionForm.TranslationCovariance S c F A)
    (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c))
    (hd : 0 < d) (hcd : d < c) (hk : Kernel r k) (hr : r < d) (hB : 0 ≤ B) (hb : InsertionBounded σ d (cpx k) B)
    (x : R4) (hx : |x 3| ≤ c-d) :
    ‖insertion S F (shiftFn x (cpx k)) A‖ ≤ B * heightNorm σ c F * heightNorm σ c A ∧ (‖x‖ ≤ (c-d)/2048 →
      ‖insertion S F (cpx k) A - insertion S F (shiftFn x (cpx k)) A‖ ≤
        B / 128 * heightNorm σ c F * heightNorm σ c A) := by
  have hs : supp (cpx k) ⊆ timeSlab d := by
    rw [supp_cpx]; exact fun _ hy => (hk.coord_le hy).trans_lt hr
  let T := insertionOp σ d (cpx k)
  obtain ⟨-,hT,hmat⟩ := hop _ _ σ d _ B hd hk.cpx_mem hs hB hb
  have hf (y : R4) (hy : |y 3| ≤ c-d) : |timeFlip y 3| ≤ c-d := by rwa [(spatialProj_timeFlip y).2,abs_neg]
  have he (y : R4) (hy : |y 3| ≤ c-d) :
      insertion S F (shiftFn y (cpx k)) A = ⟪moved σ c d (timeFlip y) F,T (moved σ c d y A)⟫_ℂ := by
    obtain ⟨hf',ha',eq⟩ := htr y d (by linarith)
    rw [eq,← hmat _ hf' _ ha',moved_eq hF _ (hf y hy),moved_eq hA _ hy]
  have hi (u v : σ.space) : ‖⟪u,T v⟫_ℂ‖ ≤ B * ‖u‖ * ‖v‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (T.le_of_opNorm_le hT v) (norm_nonneg u)).trans_eq (by ring))
  obtain ⟨h₁,h₁'⟩ := moved_bounds hσ hcd (timeFlip x) (hf x hx) F
  obtain ⟨h₂,h₂'⟩ := moved_bounds hσ hcd x hx A
  have h₀ : |(0:R4) 3| ≤ c-d := by simpa using sub_nonneg.mpr hcd.le
  have hu := (moved_bounds hσ hcd 0 h₀ F).1
  have hn : 0 ≤ heightNorm σ c F := norm_nonneg _
  have hna : 0 ≤ heightNorm σ c A := norm_nonneg _
  rw [he x hx]; refine ⟨(hi _ _).trans (by gcongr), fun h => ?_⟩
  have hf' : ‖timeFlip x‖ ≤ (c-d)/2048 := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans h)).mpr fun i => ?_
    rw [timeFlip,ofSignedFrame_apply]
    by_cases hi : i = 3 <;> simpa [PeriodicLattice.SignedFrame.actOnVector, hi] using
      (norm_le_pi_norm x i).trans h
  have hzero := he 0 h₀
  rw [show timeFlip 0 = 0 by rw [timeFlip_apply]; simp,
      show shiftFn 0 (cpx k) = cpx k by funext y; simp [shiftFn, EuclidMotion.actFn_transl]] at hzero
  rw [hzero]; refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪moved σ c d 0 F,T (moved σ c d x A)⟫_ℂ _).trans ?_
  rw [← inner_sub_right,← map_sub,← inner_sub_left]; specialize h₁' hf'
  specialize h₂' h; refine (add_le_add (hi _ _) (hi _ _)).trans ?_
  calc
    _ ≤ B * heightNorm σ c F * (1/256 * heightNorm σ c A) +
        B * (1/256 * heightNorm σ c F) * heightNorm σ c A := by gcongr
    _ = _ := by ring

/-- The same support estimate controls normalized averages and the final test. -/
private theorem weighted_bound {g f : R4 → ℂ} (hg : Integrable g)
    (h : ∀ x ∈ tsupport g, ‖f x‖ ≤ B) : ‖∫ x, g x * f x‖ ≤ B * ∫ x, ‖g x‖ := by
  rw [← integral_const_mul]; refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport g
  · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem Kernel.avg_bound (hk : Kernel r k) {f : R4 → ℂ}
    (h : ∀ x ∈ tsupport k, ‖f x‖ ≤ B) : ‖∫ x, cpx k x * f x‖ ≤ B := by
  have ht : tsupport (cpx k) = tsupport k := (supp_eq_tsupport _).symm.trans (supp_cpx k)
  simpa only [cpx, Complex.norm_real, Real.norm_of_nonneg (hk.pos _), hk.mass, mul_one] using
    weighted_bound (g := cpx k) (f := f) (B := B) hk.integrable.ofReal (by rwa [ht])

private theorem Kernel.avg_error (hk : Kernel r k) (v : ℂ) (f : R4 → ℂ) (hi : Integrable (fun x => cpx k x * f x))
    (hb : ∀ x ∈ tsupport k, ‖v - f x‖ ≤ B) : ‖v - ∫ x, cpx k x * f x‖ ≤ B := by
  have hmass : (∫ x, cpx k x * v) = v := by
    change (∫ x, (k x : ℂ) * v) = v
    rw [integral_mul_const,integral_complex_ofReal,hk.mass,Complex.ofReal_one,one_mul]
  have h := hk.avg_bound (f := fun x => v - f x) hb
  have hv : Integrable fun x => cpx k x * v := hk.integrable.ofReal.mul_const v
  simp_rw [mul_sub] at h; rwa [integral_sub hv hi, hmass] at h

/-- A fine kernel k may be averaged against l, or vice versa. Use the
coarse bound D for the average, and only B/128 for the displacement. -/
private theorem average_step (hop : OneInsertionOperator.statement) (hσ : σ.ConeCondition)
    (hE : InsertionForm.InsertionFormTheorem) {s D : ℝ} {l : R4 → ℝ} (hd : 0 < d) (hcd : d < c)
    (hk : Kernel r k) (hl : Kernel s l) (hr : r < d) (hs : s < d) (hr' : r ≤ c-d) (hs' : s ≤ (c-d)/2048)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hb : InsertionBounded σ d (cpx k) B) (he : InsertionBounded σ d (cpx l) D) :
    InsertionBounded σ c (cpx k) (D + B / 128) := by
  intro F hF A hA; obtain ⟨htr,-,hsm⟩ := hE _ _ σ c (hd.trans hcd) F hF A hA
  have hsum : supp (cpx l) + supp (cpx k) ⊆ timeSlab c := by
    rw [supp_cpx,supp_cpx]; rintro _ ⟨x,hx,y,hy,rfl⟩
    change |x 3 + y 3| < c; linarith [abs_add_le (x 3) (y 3),hl.coord_le hx,hk.coord_le hy]
  have hw := hsm _ _ hl.cpx_mem.1.continuous hl.cpx_mem.2 hk.cpx_mem hsum
  have hw' := hsm _ _ hk.cpx_mem.1.continuous hk.cpx_mem.2 hl.cpx_mem (by rwa [add_comm])
  let J := insertion S F («conv» (cpx l) (cpx k)) A
  refine (norm_le_norm_sub_add _ J).trans ?_
  rw [add_comm D, add_mul, add_mul]; refine add_le_add ?_ ?_
  · unfold J; rw [hw.2.2.2]
    refine hl.avg_error _ (fun x => insertion S F (shiftFn x (cpx k)) A) hw.2.2.1 fun x hx => ?_
    exact (shift_bound hop hσ htr hF hA hd hcd hk hr hB hb x
      ((hl.coord_le hx).trans (by linarith))).2 ((hl.norm_le hx).trans hs')
  · unfold J; rw [conv_comm, hw'.2.2.2]
    exact hk.avg_bound fun x hx => (shift_bound hop hσ htr hF hA hd hcd hl hs hD he x ((hk.coord_le hx).trans hr')).1

theorem tendstoC1_conv (a : ℕ → ℝ) (k : ℕ → R4 → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hk : ∀ n, Kernel (a n) (k n)) {h : R4 → ℂ} (hc : ContDiff ℝ 1 h)
    (hcomp : HasCompactSupport h) : TendstoC1 (fun n => «conv» (cpx (k n)) h) h := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  have heq (n : ℕ) (g : R4 → ℂ) : «conv» (cpx (k n)) g = k n ⋆[L, volume] g := funext fun x => by
    simp [«conv», cpx, convolution_def, L, Complex.real_smul]
  have ht := RadialMollifiers.tendstoUniformly_kernel_C1 (μ := volume) (k := k) ha (fun n => (hk n).supp)
    (fun n => (hk n).pos) (fun n => (hk n).mass) (fun n => (hk n).integrable.locallyIntegrable) hc hcomp
  simp_rw [heq]; exact ⟨ht.1, fun i => ht.2 (Pi.single i 1)⟩

private theorem weaken {D : ℝ} (h : InsertionBounded σ c (cpx k) B) (hle : B ≤ D) :
    InsertionBounded σ c (cpx k) D := fun F hF A hA => (h _ hF _ hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _))

/-- Descend from the natural estimate at scale n. At step j the loss
of 32 from the finer scale is absorbed by the factor 1/128 in the
displacement bound, and the cost in time is summable. -/
private theorem improve (hop : OneInsertionOperator.statement) (hσ : σ.ConeCondition)
    (hE : InsertionForm.InsertionFormTheorem) (hη : 0 < η) (hB : 0 ≤ B) {a : ℕ → ℝ} {k : ℕ → R4 → ℝ}
    (ha : ∀ n, a n ≤ η/65536 * (1/2 : ℝ)^n) (hk : ∀ n, Kernel (a n) (k n)) (hb : ∀ n t, η/8 ≤ t → t ≤ η/4 →
    InsertionBounded σ t (cpx (k n)) (B * 32^n)) (n : ℕ) : InsertionBounded σ (η/8 + η/16) (cpx (k n)) (2 * B) := by
  let t (j : ℕ) := η/8 + η/16 * (1/2 : ℝ)^j
  have hlo (j) : η/8 ≤ t j := le_add_of_nonneg_right (by positivity)
  have hhi (j) : t j ≤ η/4 := by
    unfold t; nlinarith [show (1/2:ℝ)^j ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  have hr (j) : a j < η/8 := (ha j).trans_lt (by
    nlinarith [show (1/2:ℝ)^j ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)])
  have h (j : ℕ) (hj : j ≤ n) : InsertionBounded σ (t j) (cpx (k n)) (2 * B * 32^j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact weaken (hb _ _ (hlo _) (hhi _)) (by nlinarith [show 0 ≤ B * 32^n by positivity])
    | of_succ j hj ih =>
      have he : t j - t (j+1) = η/32 * (1/2:ℝ)^j := by simp only [t,pow_succ]; ring
      have ht : t (j+1) < t j := sub_pos.mp (he.symm ▸ (by positivity : 0 < η/32 * (1/2:ℝ)^j))
      have hr' : a n ≤ t j - t (j+1) := by
        refine he.symm ▸ (ha n).trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_succ_le hj)
      have hs : a j ≤ (t j - t (j+1))/2048 := by rw [he]; linarith [ha j]
      refine weaken (average_step hop hσ hE (by linarith [hlo (j+1)]) ht (hk n) (hk j)
        ((hr n).trans_le (hlo _)) ((hr j).trans_le (hlo _)) hr' hs
        (by positivity) (by positivity) ih (hb j _ (hlo _) (hhi _))) ?_
      rw [pow_succ]; linarith [show 0 ≤ B * 32^j by positivity]
  simpa only [t,pow_zero,mul_one] using h 0 (Nat.zero_le _)

theorem take_limit (hη : 0 < η) (hsm : InsertionForm.SmearingFormula S (η/4) F A)
    (hcon : InsertionForm.ContinuousUnderC1 S (η/4) F A) (a : ℕ → ℝ) (k : ℕ → R4 → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hr : ∀ n, a n ≤ η / 128) (hk : ∀ n, Kernel (a n) (k n))
    (hb : ∀ n (x : R4), |x 3| ≤ η/64 → ‖insertion S F (shiftFn x (cpx (k n))) A‖ ≤ B)
    {h : R4 → ℂ} (hh : h ∈ C1c ℂ) (hs : ∀ x ∈ supp h, |x 3| ≤ η/64) : ‖insertion S F h A‖ ≤ B * ∫ x, ‖h x‖ := by
  rw [supp_eq_tsupport] at hs; obtain ⟨hc, hcomp⟩ := (mem_C1c_iff_contDiff _).mp hh
  let Q := tsupport h + closedBall (0 : R4) (η/128)
  have hQ : Q ⊆ timeSlab (η/4) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩; have h3 : |y 3| ≤ η/128 := (norm_le_pi_norm y 3).trans (by simpa using hy)
    change |x 3 + y 3| < η / 4; linarith [abs_add_le (x 3) (y 3), hs x hx]
  have hadd (n) : supp h + supp (cpx (k n)) ⊆ Q := by
    rw [supp_cpx]
    exact Set.add_subset_add Subset.rfl ((hk n).subset.trans (closedBall_subset_closedBall (hr n)))
  have ht (n) := hsm h _ hc.continuous hcomp (hk n).cpx_mem ((hadd n).trans hQ)
  have hlim := hcon Q (hcomp.isCompact.add (isCompact_closedBall _ _)) hQ
    (fun n => «conv» h (cpx (k n))) h (fun n _ => ⟨(ht n).1, (ht n).2.1.trans (hadd n)⟩)
    hh (fun x hx => ⟨x, hx, 0, mem_closedBall_self (by positivity), add_zero _⟩)
    (by simp_rw [conv_comm h]; exact tendstoC1_conv a k ha hk hc hcomp)
  apply le_of_tendsto hlim.norm; filter_upwards with n
  rw [(ht n).2.2.2]
  exact weighted_bound (hc.continuous.integrable_of_hasCompactSupport hcomp) fun x hx => hb n x (hs x hx)

theorem bound (hE : InsertionForm.InsertionFormTheorem) (hop : OneInsertionOperator.statement)
    {p C c : ℝ} (hcone : σ.ConeCondition) (hI : InsertionBoundHolds σ p C c) : ∃ H : ℝ, 0 ≤ H ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ F ∈ finCombIn {y | η / 4 < y 3}, ∀ A ∈ finCombIn {y | η / 4 < y 3},
    ∀ h ∈ C1c ℂ, (∀ x ∈ supp h, |x 3| ≤ η/64) →
      ‖insertion S F h A‖ ≤ H * η ^ (-(p+5)) * heightNorm σ (η/4) F * heightNorm σ (η/4) A * ∫ x, ‖h x‖ := by
  obtain ⟨f, D, hD, hf⟩ := kernels m
  let d := min (c / 4) (1 / 65536)
  have hc := hI.pos_fraction
  have hd : 0 < d := by unfold d; positivity
  have hC := hI.nonneg_constant
  let H := (2:ℝ)^p * C * D * (d^5)⁻¹
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨2 * H, by positivity, fun η hη hη1 F hF A hA h hh hs => ?_⟩
  let a (n : ℕ) := d * η * (1/2 : ℝ)^n; let k (n : ℕ) := f (a n)
  have ha (n : ℕ) : a n ≤ d * η := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have ha' (n : ℕ) : a n ≤ η / 65536 * (1/2 : ℝ)^n :=
    mul_le_mul_of_nonneg_right (by nlinarith [show d ≤ 1/65536 from min_le_right _ _]) (by positivity)
  have hr (n : ℕ) : a n ≤ η / 128 := by nlinarith [ha n, show d ≤ 1/65536 from min_le_right _ _]
  have hf' (n : ℕ) := hf (a n) (by unfold a; positivity) ((hr n).trans (by linarith))
  have hk (n : ℕ) : Kernel (a n) (k n) := (hf' n).1; let B := H * η ^ (-(p+5))
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (n : ℕ) (t : ℝ) (hlo : η/8 ≤ t) (hhi : t ≤ η/4) : InsertionBounded σ t (cpx (k n)) (B * 32^n) := by
    have ht : 0 < 4*t := by linarith
    have hu : η/2 ≤ 4*t := by linarith
    have hkn : m.sharpNorm (k n) ≤ D * (a n ^ 5)⁻¹ := (hf' n).2
    have hid : C * (η/2)^(-p) * (D * (a n ^ 5)⁻¹) = B * 32^n := by
      have he : η ^ (-(p+5)) = η ^ (-p) * (η^5)⁻¹ := by
        rw [neg_add, Real.rpow_add hη, Real.rpow_neg hη.le]; norm_num
      have hs : (a n ^ 5)⁻¹ = (d^5)⁻¹ * (η^5)⁻¹ * 32^n := by
        unfold a
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 5, pow_mul, mul_inv, mul_inv,
          ← inv_pow _ n, show ((1/2:ℝ)^5)⁻¹ = 32 by norm_num]
      unfold B H
      rw [he, Real.div_rpow hη.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) p, div_inv_eq_mul, hs]
      ring
    have he := hI.le_bound (4*t) ht (by linarith) (k n)
      ⟨(hk n).smooth,(hk n).compact⟩ (by
        intro x hx; change TorusMetric.euclidNormVec x ≤ _
        nlinarith [Moments.euclidNormVec_le_two_mul_norm x, (hk n).norm_le hx,
          ha n, show d ≤ c/4 from min_le_left _ _])
    rw [show 4*t/4 = t by ring] at he
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < η/2) hu (neg_nonpos.mpr hI.nonneg_exponent)
    have hn := Moments.sharp_nonneg m (k n)
    exact weaken he ((mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hkn hn (by positivity)).trans_eq hid)
  obtain ⟨htr, hcon, hsm⟩ := hE m S σ (η/4) (by positivity) F hF A hA
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (d*η)
  rw [mul_assoc 2 H]; refine take_limit hη hsm hcon a k ht hr hk ?_ hh hs
  exact @fun n x hx => (shift_bound hop hcone htr hF hA (by positivity) (by linarith) (hk n)
    (by linarith [hr n]) (by positivity) (improve hop hcone hE hη hB ha' hk hb n) x (by linarith)).1
end

open MeasureTheory YangMills.Construction.RealPlane
theorem main (hE : InsertionForm.InsertionFormTheorem) (hop : OneInsertionOperator.statement)
    : ProductBoundFromInsertion.Main := by
  intro m S σ p C c hcone hI; obtain ⟨H, hH, hb⟩ := bound hE hop hcone hI
  have hp := hI.nonneg_exponent
  refine ⟨fun φ => H * ∫ y, ‖φ y‖, by linarith, fun φ _ =>
    mul_nonneg hH (integral_nonneg fun _ => norm_nonneg _), by norm_num, by norm_num, ?_⟩
  intro η hη hη1 φ hφ α hα hsupp F hF A hA
  obtain ⟨hmem, hps⟩ := ProductMotions.productFunctionsCompactC1 α hα φ hφ
  have hs (x : R4) (hx : x ∈ supp (productFunction α φ)) : |x 3| ≤ η/64 := by
    have h : |planeComponent x 0| < 1/64 * η := hsupp (hps hx).1
    change |x 3| < _ at h; linarith
  apply (hb η hη hη1 F hF A hA _ hmem hs).trans_eq
  rw [MotionMulRules.integral_norm_productFunction hα hφ]; ring
end YangMills.Construction.EuclideanFunctionals.PlateAverages
end
