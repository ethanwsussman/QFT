import Mathlib
open scoped Classical
open MeasureTheory Finset

namespace YangMills.Construction.FinitePowerEstimates
theorem sum_comp_le_of_injOn {α β : Type} {A : Finset α} {B : Finset β} {T : α → β} {g : β → ℝ}
    (hinj : Set.InjOn T A) (hmap : ∀ a ∈ A, T a ∈ B) (hg : ∀ b ∈ B, 0 ≤ g b) : ∑ a ∈ A, g (T a) ≤ ∑ b ∈ B, g b := by
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmap) fun b hb _ => hg b hb

theorem sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ p ∈ s, (f p + g p) ^ 2) ≤ Real.sqrt (∑ p ∈ s, f p ^ 2) + Real.sqrt (∑ p ∈ s, g p ^ 2) := by
  let v (u : ι → ℝ) : EuclideanSpace ℝ s := WithLp.toLp 2 fun i => u i
  have size (u : ι → ℝ) : ‖v u‖ = Real.sqrt (∑ i ∈ s, u i ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (v u)), EuclideanSpace.real_norm_sq_eq]
    exact congrArg Real.sqrt (Finset.sum_attach s (fun i => u i ^ 2))
  rw [← size (fun i => f i + g i), ← size f, ← size g]; exact norm_add_le (v f) (v g)

theorem weighted_sum_sq_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {W : ℝ} (hW : ∑ i ∈ s, w i ≤ W) : (∑ i ∈ s, w i * a i) ^ 2 ≤ W * ∑ i ∈ s, w i * a i ^ 2 := by
  have hnonneg (i) (hi : i ∈ s) : 0 ≤ w i * a i ^ 2 := mul_nonneg (hw i hi) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => w i * a i) (f := w)
    (g := fun i => w i * a i ^ 2) hw hnonneg (fun i _ => le_of_eq (by ring))
  exact h.trans (mul_le_mul_of_nonneg_right hW (Finset.sum_nonneg hnonneg))


theorem weighted_sum_pow_le {ι : Type*} (s : Finset ι) (a t : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (p : ℕ) (hp : 1 ≤ p) : (∑ i ∈ s, a i * t i) ^ p ≤ (∑ i ∈ s, a i) ^ (p - 1) * ∑ i ∈ s, a i * t i ^ p := by
  have hW0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rcases hW0.eq_or_lt with hW | hW
  · have hz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hW.symm
    simp only [Finset.sum_eq_zero (f := fun i => a i * t i) (s := s) (fun i hi => by rw [hz i hi, zero_mul]),
      zero_pow (show p ≠ 0 by omega)]
    exact mul_nonneg (pow_nonneg hW0 _) (Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (pow_nonneg (ht i hi) _))
  · set W := ∑ i ∈ s, a i with hWd
    have h1 := Real.pow_arith_mean_le_arith_mean_pow s (fun i => a i / W) t (fun i hi => div_nonneg (ha i hi) hW.le)
      (by rw [← Finset.sum_div]; exact div_self hW.ne') ht p
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_pow] at h1
    rw [div_le_div_iff₀ (pow_pos hW p) hW,
      show W ^ p = W ^ (p - 1) * W by rw [← pow_succ, Nat.sub_add_cancel hp], ← mul_assoc] at h1
    exact (le_of_mul_le_mul_right h1 hW).trans_eq (mul_comm _ _)

theorem sum_pow_le_of_pos_weights {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (p : ℕ) (hp : 1 ≤ p)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, a i) ^ p ≤ (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, a i ^ p / w i ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have h := weighted_sum_pow_le s w (fun i => a i / w i) (fun i hi => (hw i hi).le)
    (fun i hi => div_nonneg (ha i hi) (hw i hi).le) (k + 1) (by omega)
  have h1 : ∑ i ∈ s, w i * (a i / w i) = ∑ i ∈ s, a i := Finset.sum_congr rfl fun i hi => by field_simp [(hw i hi).ne']
  have h2 : ∑ i ∈ s, w i * (a i / w i) ^ (k + 1) = ∑ i ∈ s, a i ^ (k + 1) / w i ^ k :=
    Finset.sum_congr rfl fun i hi => by rw [div_pow, pow_succ (w i)]; field_simp [(hw i hi).ne']
  simpa only [h1, h2, Nat.add_sub_cancel] using h

section WeightedMoments

/-- A finite weighted majorant bounds both absolute-moment integrability and its integral. -/
theorem integrable_abs_pow_le_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {q : ℕ} (hq : 1 ≤ q) (a : ι → ℝ) (g : ι → Ω → ℝ) {f : Ω → ℝ} {D : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : AEStronglyMeasurable f μ) (hint : ∀ i ∈ s, Integrable (fun x => |g i x| ^ q) μ)
    (hmom : ∀ i ∈ s, ∫ x, |g i x| ^ q ∂μ ≤ D) (hle : ∀ᵐ x ∂μ, |f x| ≤ ∑ i ∈ s, a i * |g i x|) :
    Integrable (fun x => |f x| ^ q) μ ∧ ∫ x, |f x| ^ q ∂μ ≤ (∑ i ∈ s, a i) ^ q * D := by
  let A := ∑ i ∈ s, a i
  let F (x : Ω) := A ^ (q - 1) * ∑ i ∈ s, a i * |g i x| ^ q
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hF : Integrable F μ := (integrable_finsetSum s fun i hi => (hint i hi).const_mul _).const_mul _
  have hdom : ∀ᵐ x ∂μ, |f x| ^ q ≤ F x := hle.mono fun x hx =>
    (pow_le_pow_left₀ (abs_nonneg _) hx q).trans
      (weighted_sum_pow_le s a (fun i => |g i x|) ha (fun _ _ => abs_nonneg _) q hq)
  have hfq : AEStronglyMeasurable (fun x => |f x| ^ q) μ := (hf.norm.pow q).congr (ae_of_all _ fun x => by simp)
  have hfi : Integrable (fun x => |f x| ^ q) μ := hF.mono' hfq
    (hdom.mono fun x hx => (Real.norm_of_nonneg (by positivity)).trans_le hx)
  refine ⟨hfi, (integral_mono_ae hfi hF hdom).trans ?_⟩; dsimp only [F]
  rw [integral_const_mul, integral_finsetSum s fun i hi => (hint i hi).const_mul _]
  simp only [integral_const_mul]
  calc _ ≤ A ^ (q - 1) * ∑ i ∈ s, a i * D :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmom i hi) (ha i hi))
            (pow_nonneg hA _)
    _ = A ^ q * D := by rw [← Finset.sum_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]

end WeightedMoments

/-- A nonnegative rectangular kernel acts on finite ℓᵖ with its row and column sums as bounds. -/
theorem sum_kernel_pow_le {ι κ : Type*} (rows : Finset ι) (cols : Finset κ) (K : ι → κ → ℝ)
    (u : κ → ℝ) (p : ℕ) (hp : 1 ≤ p) (A B : ℝ) (hK : ∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ K i j) (hu : ∀ j ∈ cols, 0 ≤ u j)
    (hA : 0 ≤ A) (hr : ∀ i ∈ rows, ∑ j ∈ cols, K i j ≤ A) (hc : ∀ j ∈ cols, ∑ i ∈ rows, K i j ≤ B) :
    ∑ i ∈ rows, (∑ j ∈ cols, K i j * u j) ^ p ≤ A ^ (p - 1) * B * ∑ j ∈ cols, u j ^ p := by
  calc _ ≤ ∑ i ∈ rows, A ^ (p - 1) * ∑ j ∈ cols, K i j * u j ^ p := by
         refine Finset.sum_le_sum fun i hi => (weighted_sum_pow_le cols (K i) u (hK i hi) hu p hp).trans ?_
         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg (hK i hi)) (hr i hi) _)
           (Finset.sum_nonneg fun j hj => mul_nonneg (hK i hi j hj) (pow_nonneg (hu j hj) p))
    _ = A ^ (p - 1) * ∑ j ∈ cols, (∑ i ∈ rows, K i j) * u j ^ p := by
         rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ A ^ (p - 1) * ∑ j ∈ cols, B * u j ^ p := by
         exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
           mul_le_mul_of_nonneg_right (hc j hj) (pow_nonneg (hu j hj) p)) (pow_nonneg hA _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

theorem norm_sum_kernel_pow_le {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (rows : Finset ι)
    (cols : Finset κ) (K : ι → κ → ℝ) (u : κ → E) (p : ℕ) (hp : 1 ≤ p) (A B : ℝ) (hK : ∀ i ∈ rows, ∀ j ∈ cols,
    0 ≤ K i j) (hA : 0 ≤ A) (hr : ∀ i ∈ rows, ∑ j ∈ cols, K i j ≤ A) (hc : ∀ j ∈ cols, ∑ i ∈ rows, K i j ≤ B) :
    ∑ i ∈ rows, ‖∑ j ∈ cols, K i j • u j‖ ^ p ≤ A ^ (p - 1) * B * ∑ j ∈ cols, ‖u j‖ ^ p := by
  refine (Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ p).trans
    (sum_kernel_pow_le rows cols K (fun j => ‖u j‖) p hp A B hK (fun _ _ => norm_nonneg _) hA hr hc)
  exact norm_sum_le_of_le cols fun j hj => (by rw [norm_smul, Real.norm_of_nonneg (hK i hi j hj)])

/-- A symmetric nonnegative kernel with row sum at most M bounds its quadratic form on ℓ². -/
theorem sum_sum_mul_le_of_row_bound {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {M : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, K i j ≤ M) (g : ι → ℝ) :
    ∑ i, ∑ j, K i j * g i * g j ≤ M * ∑ i, g i ^ 2 := by
  let Q (i j : ι) := K i j * g i ^ 2
  have hQ : ∑ i, ∑ j, Q i j ≤ M * ∑ i, g i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    simp only [Q, ← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hpair (i j) : K i j * g i * g j ≤ (Q i j + Q j i) / 2 := by
    unfold Q; rw [hs j i]; nlinarith [mul_nonneg (hK i j) (sq_nonneg (g i - g j))]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j).trans ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rwa [Finset.sum_comm (f := fun i j => Q j i), add_self_div_two]

/-- The entries of the form need only be dominated by the symmetric kernel. -/
theorem abs_sum_sum_le_of_row_bound {ι : Type*} [Fintype ι] {K T : ι → ι → ℝ} {M : ℝ} {g : ι → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (hr : ∀ i, ∑ j, K i j ≤ M)
    (hT : ∀ i j, |T i j| ≤ K i j * g i * g j) : |∑ i, ∑ j, T i j| ≤ M * ∑ i, g i ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hT i j)).trans (sum_sum_mul_le_of_row_bound hK hs hr g)

theorem add_pow_le_two_pow_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  refine (add_pow_le ha hb q).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le q 1)
theorem abs_add_pow_le (a b : ℝ) (q : ℕ) : |a + b| ^ q ≤ 2 ^ q * (|a| ^ q + |b| ^ q) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) q).trans
    (add_pow_le_two_pow_mul _ _ (abs_nonneg a) (abs_nonneg b) q)

theorem bounds_of_positive_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E → ℝ} (d : ℕ) (hc : Continuous q) (hpos : ∀ x, x ≠ 0 → 0 < q x) (hh : ∀ (t : ℝ) x, 0 ≤ t → q (t • x) =
    t ^ (d + 1) * q x) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x, c * ‖x‖ ^ (d + 1) ≤ q x ∧ q x ≤ C * ‖x‖ ^ (d + 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hs := isCompact_sphere (0 : E) 1
  obtain ⟨c, hc', hlo⟩ := hs.exists_forall_le' hc.continuousOn (a := 0)
    (fun u hu => hpos u (by rintro rfl; simp at hu))
  obtain ⟨C, hhi⟩ := hs.bddAbove_image hc.continuousOn; refine ⟨c, max C 0, hc', le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · have hzero : q 0 = 0 := by simpa using hh 0 (0 : E) le_rfl
    simp [hx, hzero]
  · let u := ‖x‖⁻¹ • x
    have hn := norm_ne_zero_iff.mpr hx; have hu : u ∈ Metric.sphere (0 : E) 1 := by simp [u, norm_smul, hn]
    have hrec : ‖x‖ • u = x := by simp [u, smul_smul, hn]
    have hq : ‖x‖ ^ (d + 1) * q u = q x := (hh ‖x‖ u (norm_nonneg x)).symm.trans (congrArg q hrec)
    rw [← hq, mul_comm _ (q u)]
    exact ⟨mul_le_mul_of_nonneg_right (hlo u hu) (by positivity),
      mul_le_mul_of_nonneg_right ((hhi (Set.mem_image_of_mem q hu)).trans (le_max_left _ _)) (by positivity)⟩

theorem sum_le_of_card_and_sum_pow_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} {C U R : ℝ} (hR : 0 ≤ R) (hC : (s.card : ℝ) ≤ C)
    (hU : ∑ i ∈ s, f i ^ (p + 1) ≤ U) (hbound : C ^ p * U ≤ R ^ (p + 1)) : ∑ i ∈ s, f i ≤ R := by
  have h0 : 0 ≤ ∑ i ∈ s, f i ^ (p + 1) := Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _
  apply (pow_le_pow_iff_left₀ (Finset.sum_nonneg hf) hR (Nat.succ_ne_zero p)).mp
  exact (pow_sum_le_card_mul_sum_pow hf p).trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hC _) hU h0
      (pow_nonneg ((Nat.cast_nonneg _).trans hC) _)).trans hbound)

theorem sum_sq_sum_nbhd_le {ι κ : Type*} [DecidableEq κ] (rows : Finset ι) (cols : Finset κ) (nbhd : ι → Finset κ)
    (N M : ℝ) (hN : 0 ≤ N) (hsub : ∀ z, nbhd z ⊆ cols) (hrow : ∀ z ∈ rows, ((nbhd z).card : ℝ) ≤ N)
    (hcol : ∀ y ∈ cols, ((rows.filter fun z => y ∈ nbhd z).card : ℝ) ≤ M) (f : κ → ℝ) :
    ∑ z ∈ rows, (∑ y ∈ nbhd z, f y) ^ 2 ≤ N * M * ∑ y ∈ cols, f y ^ 2 := by
  let K : ι → κ → ℝ := fun x y => if y ∈ nbhd x then 1 else 0
  have row_sum (x : ι) (g : κ → ℝ) : ∑ y ∈ cols, K x y * g y = ∑ y ∈ nbhd x, g y := by
    simp only [K, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub x)]
  have hrow' (x : ι) (hx : x ∈ rows) : ∑ y ∈ cols, K x y ≤ N := by
    simpa using (row_sum x (fun _ => 1)).le.trans (by simpa using hrow x hx)
  have hcol' (y : κ) (hy : y ∈ cols) : ∑ x ∈ rows, K x y ≤ M := by simpa [K, ← Finset.sum_filter] using hcol y hy
  have h := norm_sum_kernel_pow_le rows cols K f 2 (by norm_num) N M
    (fun x _ y _ => by simp [K]; positivity) hN hrow' hcol'
  simpa only [smul_eq_mul, row_sum, Real.norm_eq_abs, sq_abs, Nat.reduceSub, pow_one] using h
end YangMills.Construction.FinitePowerEstimates

namespace YangMills.Construction.Cumulants
-- Moments
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
structure HasAllMoments (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  aesm : AEStronglyMeasurable f ν
  integrable_pow : ∀ q : ℕ, Integrable (fun ω => |f ω| ^ q) ν
theorem aestronglyMeasurable_abs {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun ω => |f ω|) ν := by simpa [Real.norm_eq_abs] using hf.norm
theorem HasAllMoments.const [IsFiniteMeasure ν] (c : ℝ) : HasAllMoments ν fun _ => c :=
  ⟨aestronglyMeasurable_const, fun _ => integrable_const _⟩
theorem HasAllMoments.mul {f g : Ω → ℝ} (hf : HasAllMoments ν f) (hg : HasAllMoments ν g) :
    HasAllMoments ν fun ω => f ω * g ω := ⟨hf.aesm.mul hg.aesm, fun q => by
  refine Integrable.mono' ((hf.integrable_pow (q * 2)).add (hg.integrable_pow (q * 2)))
    ((aestronglyMeasurable_abs (hf.aesm.mul hg.aesm)).pow q) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, pow_mul]; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_mul, mul_pow]
  nlinarith [sq_nonneg (|f ω| ^ q - |g ω| ^ q)]⟩
theorem HasAllMoments.add {f g : Ω → ℝ} (hf : HasAllMoments ν f) (hg : HasAllMoments ν g) :
    HasAllMoments ν fun ω => f ω + g ω := ⟨hf.aesm.add hg.aesm, fun q => by
  refine Integrable.mono' (((hf.integrable_pow q).add (hg.integrable_pow q)).const_mul (2 ^ q))
    ((aestronglyMeasurable_abs (hf.aesm.add hg.aesm)).pow q) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact FinitePowerEstimates.abs_add_pow_le _ _ q⟩
theorem HasAllMoments.abs {f : Ω → ℝ} (hf : HasAllMoments ν f) : HasAllMoments ν fun ω => |f ω| :=
  ⟨aestronglyMeasurable_abs hf.aesm, fun q => by simpa only [abs_abs] using hf.integrable_pow q⟩
theorem HasAllMoments.prod [IsFiniteMeasure ν] {M : ℕ} (s : Finset (Fin M)) {u : Fin M → Ω → ℝ}
    (hu : ∀ i ∈ s, HasAllMoments ν (u i)) : HasAllMoments ν fun ω => ∏ i ∈ s, u i ω := by
  simpa only [Finset.prod_fn] using
    Finset.prod_induction u (HasAllMoments ν) (fun _ _ ha hb => ha.mul hb) (HasAllMoments.const 1) hu
theorem HasAllMoments.integrable {f : Ω → ℝ} (hf : HasAllMoments ν f) : Integrable f ν := by
  apply (integrable_norm_iff hf.aesm).mp; simpa only [Real.norm_eq_abs, pow_one] using hf.integrable_pow 1
theorem HasAllMoments.integrable_sq {f : Ω → ℝ} (hf : HasAllMoments ν f) :
    Integrable (fun ω => f ω ^ 2) ν := by simpa only [sq_abs] using hf.integrable_pow 2
end YangMills.Construction.Cumulants
