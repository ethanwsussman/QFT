import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Ultraviolet.FiniteSizeComparison.SpectralBuffer
noncomputable section  namespace YangMills.Construction.SquareSummable
def cyclicTrace {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] {m : ℕ} (K : Fin m → 𝔸 → 𝔸 → ℂ) : ℂ := ∑' a : Fin m → 𝔸, cyclicTraceTerm K a
def alternatingCyclicTrace {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) (m : ℕ) : ℂ := cyclicTrace (alternatingKernels K m)
def schattenEvenNorm {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) (m : ℕ) : ℝ := ‖alternatingCyclicTrace K m‖ ^ (1 / (m : ℝ))
/-- Finite quadrature already gives summable traces. Apply the compact cyclic bound to the actual sums and identify their nonnegative real parts. -/ theorem quadrature_holder {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m) (he : Even m) (B : Fin m → ι → ι → ℂ) : ‖cyclicTrace B‖ ≤ ∏ j, schattenEvenNorm (B j) m := by have hc := CyclicTraceProducts.cyclicTraceProductBounds_holds ι m hm he; have hs (A : ι → ι → ℂ) : HasSum (cyclicTraceTerm (alternatingKernels A m)) (alternatingCyclicTrace A m) := (hasSum_fintype (cyclicTraceTerm (alternatingKernels A m))).summable.hasSum; have hb : HasSum (cyclicTraceTerm B) (cyclicTrace B) := (hasSum_fintype (cyclicTraceTerm B)).summable.hasSum; refine (hc.2 B _ (fun j => alternatingCyclicTrace (B j) m) hb (fun j => hs (B j))).trans_eq ?_; apply Finset.prod_congr rfl; intro j _; rw [schattenEvenNorm, congrArg Complex.re ((hc.1 _ _ (hs (B j))).1), Complex.ofReal_re]
end YangMills.Construction.SquareSummable  end  section
/-!
# Spectral sums and an empty factor in a cyclic trace

For a nonnegative contractive spectrum, a bounded trace of a lower power controls
the Schatten quantity of a buffered power difference. The final theorem combines
this estimate with the project's proved even cyclic Holder inequality.

The spectral representation of the distinguished factor is an explicit equality
hypothesis. This module does not identify Wilson transfer operators with that
representation or prove estimates for their other, marked factors.
-/
set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices
/-- Absolute value of a buffered change in one nonnegative spectral mode. -/ noncomputable def bufferedMode (x : ℝ) (d h : ℕ) : ℝ := |x ^ d - 1| * x ^ (2 * h)
/-- The spectral expression for the `q`-norm of a buffered power difference. -/ noncomputable def bufferedSpectralQNorm {ι : Type*} (x : ι → ℝ) (q d h : ℕ) : ℝ := (∑' i, bufferedMode (x i) d h ^ q) ^ ((q : ℝ)⁻¹)
theorem bufferedMode_nonneg {x : ℝ} (hx0 : 0 ≤ x) (d h : ℕ) : 0 ≤ bufferedMode x d h := mul_nonneg (abs_nonneg _) (pow_nonneg hx0 _)
/-- A lower trace power dominates the buffered mode after raising to `q`. -/ theorem bufferedMode_pow_le {x : ℝ} {P q d h : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hP : P ≤ h * q) : bufferedMode x d h ^ q ≤ ((d : ℝ) / ((h : ℝ) + 1)) ^ q * x ^ P := by
  have hm := buffered_power_difference_le_of_le_one hx0 hx1 d h
  rw [bufferedMode,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx1))]
  exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx1)) (pow_nonneg hx0 _)) hm q).trans (by rw [mul_pow,← pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hP) (by positivity))
/-- The lower trace power proves summability and bounds the full spectral sum. -/ theorem buffered_spectral_sum_le {ι : Type*} (x : ι → ℝ) {P q d h : ℕ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hP : P ≤ h * q) (hsum : Summable (fun i => x i ^ P)) : Summable (fun i => bufferedMode (x i) d h ^ q) ∧ (∑' i, bufferedMode (x i) d h ^ q) ≤ ((d : ℝ) / ((h : ℝ) + 1)) ^ q * ∑' i, x i ^ P := by
  have hbound : ∀ i, bufferedMode (x i) d h ^ q ≤ ((d : ℝ) / ((h : ℝ) + 1)) ^ q * x i ^ P := fun i => bufferedMode_pow_le (hx0 i) (hx1 i) hP; have hmajor : Summable (fun i => ((d : ℝ) / ((h : ℝ) + 1)) ^ q * x i ^ P) := hsum.mul_left _; have hsmall : Summable (fun i => bufferedMode (x i) d h ^ q) := Summable.of_nonneg_of_le (fun i => pow_nonneg (bufferedMode_nonneg (hx0 i) d h) q) hbound hmajor; exact ⟨hsmall,(hsmall.tsum_le_tsum hbound hmajor).trans_eq (hsum.tsum_mul_left _)⟩
/-- A trace bounded by one yields the inverse-buffer bound on the spectral norm. -/ theorem bufferedSpectralQNorm_le {ι : Type*} (x : ι → ℝ) {P q d h : ℕ} (hq : 0 < q) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hP : P ≤ h * q) (hsum : Summable (fun i => x i ^ P)) (htrace : (∑' i, x i ^ P) ≤ 1) : bufferedSpectralQNorm x q d h ≤ (d : ℝ) / ((h : ℝ) + 1) := by
  have hcoef : 0 ≤ (d : ℝ) / ((h : ℝ)+1) := by positivity
  have hb := (buffered_spectral_sum_le (d:=d) x hx0 hx1 hP hsum).2.trans (mul_le_of_le_one_right (pow_nonneg hcoef q) htrace)
  exact (Real.rpow_le_rpow (tsum_nonneg fun i => pow_nonneg (bufferedMode_nonneg (hx0 i) d h) q) hb (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq (Real.pow_rpow_inv_natCast hcoef hq.ne')
end YangMills.IndependenceOfTheSide.NearbyLattices  end  /-! Bounds and vanishing of separated moments under iterated reflection. At a single cut the gluing identities give a cyclic trace for the numerator and an alternating trace for every marked factor. The lower bound on the vacuum denominator and cyclic Hölder give a geometric mean. The induction below starts with reference moments at depth zero. Intermediate moments need no independent boundedness or convergence hypotheses. -/  section  set_option autoImplicit false  open Filter  open scoped Topology
namespace YangMills.IndependenceOfTheSide.NearbyLattices.ReflectedMoments
/-- A cutoff sequence of moments is bounded on its tail. When the tuple has a distinguished vanishing test the moment must also tend to zero. -/ noncomputable def Controlled (small : Prop) (v : ℕ → ℂ) : Prop := (∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, ‖v i‖ ≤ H) ∧ (small → Tendsto v atTop (𝓝 0))
/-- A single rooted product of reflected moments. Different child bounds and nonconvergent bounded children are allowed. -/ theorem one_cut {q : ℕ} (hq : 0 < q) {A : ℝ} (hA : 0 ≤ A) {small : Prop} {tag : Fin q → Prop} {v : ℕ → ℂ} {r : Fin q → ℕ → ℂ} (hchild : ∀ j, Controlled (tag j) (r j)) (hsmall : small → ∃ j, tag j) (hstep : ∀ᶠ i in atTop, ‖v i‖ ≤ A * ∏ j, ‖r j i‖ ^ (1 / (q : ℝ))) : Controlled small v := by
  classical
  let e : ℝ := 1 / (q : ℝ); have he : 0 < e := (by dsimp [e]; positivity); choose H hH hbound using fun j => (hchild j).1
  have hev : ∀ᶠ i in atTop, ∀ j, ‖r j i‖ ≤ H j := eventually_all.2 hbound
  constructor
  · refine ⟨A * ∏ j, (H j) ^ e, mul_nonneg hA (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH j) _), ?_⟩; filter_upwards [hev, hstep] with i hi hs; exact hs.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (fun j _ => Real.rpow_le_rpow (norm_nonneg _) (hi j) he.le)) hA)
  · intro hp; obtain ⟨s, hs⟩ := hsmall hp; let major (j : Fin q) (i : ℕ) : ℝ := if j = s then ‖r s i‖ ^ e else H j ^ e; let lim (j : Fin q) : ℝ := if j = s then 0 else H j ^ e; have hlim (j : Fin q) : Tendsto (major j) atTop (𝓝 (lim j)) := by
      open Classical in exact if hj : j = s then (by subst j; simpa [major, lim, norm_zero, Real.zero_rpow he.ne'] using (((hchild s).2 hs).norm.rpow_const (Or.inr he.le))) else (by simpa [major, lim, hj] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => H j ^ e) atTop (𝓝 (H j ^ e))))
    have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin q)) (fun j _ => hlim j); have hzero : ∏ j, lim j = 0 := Finset.prod_eq_zero (Finset.mem_univ s) (by simp [lim]); have ha : Tendsto (fun i => A * ∏ j, major j i) atTop (𝓝 0) := (by simpa only [hzero, mul_zero] using hprod.const_mul A); apply squeeze_zero_norm' _ ha; filter_upwards [hev, hstep] with i hi hv; refine hv.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (fun j _ => ?_)) hA); by_cases hj : j = s
    · { subst j; simp [major, e] }; · { simpa only [major, if_neg hj] using Real.rpow_le_rpow (norm_nonneg (r j i)) (hi j) he.le }
/-! Slabs can move at every cutoff. Their integer coordinates vary freely, whereas the assignment of the finitely many named insertions to the finitely many slots can be fixed on a further cofinal sequence. -/
/-- A single value of a finite label occurs along a cofinal sequence. -/ theorem freeze_labels {A : Type*} [Finite A] (a : ℕ → A) : ∃ (x : A) (u : ℕ → ℕ), Tendsto u atTop atTop ∧ ∀ i, a (u i) = x := by
  classical
  obtain ⟨x,hx⟩ := (show ∃ x, ∃ᶠ i in atTop, a i = x by
    by_contra! h; obtain ⟨i, hi⟩ := (show ∀ᶠ i in atTop, ∀ x, a i ≠ x from eventually_all.2 h).exists; exact hi (a i) rfl)
  have hit (k : ℕ) : ∃ i ≥ k, a i = x := (by by_contra! h; exact hx (eventually_atTop.2 ⟨k, h⟩)); choose u hu he using hit; exact ⟨x,u,tendsto_atTop_mono hu tendsto_id,he⟩
/-- Tail bounds and small-slot limits descend from further subsequences. The bound may depend on the extracted subsequence. -/ theorem controlled_of_subsequences {small : Prop} {v : ℕ → ℂ} (H : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ Controlled small (fun i => v (a (b i)))) : Controlled small v := by
  constructor
  · by_contra h; have bad (k : ℕ) : ∃ i, k ≤ i ∧ (k : ℝ) < ‖v i‖ := by
      have ht : ¬ (∀ᶠ i in atTop, ‖v i‖ ≤ (k : ℝ)) := fun ht => h ⟨k, Nat.cast_nonneg k, ht⟩; by_contra! hb; exact ht (eventually_atTop.2 ⟨k, fun i hi => hb i hi⟩)
    choose a ha hv using bad; obtain ⟨b,hb,⟨B,_,hB⟩,_⟩ := H a (tendsto_atTop_mono ha tendsto_id); obtain ⟨K,hK⟩ := exists_nat_gt B; obtain ⟨i,hi,hi'⟩ := (hB.and (hb.eventually_ge_atTop K)).exists; exact (not_lt_of_ge hi) ((hK.trans_le (show (K : ℝ) ≤ (b i : ℝ) by exact_mod_cast hi')).trans (hv (b i)))
  · intro hs; apply tendsto_of_subseq_tendsto; intro a ha; obtain ⟨b,_,_,h⟩ := H a ha; exact ⟨b,h hs⟩
/-- Use this form when a child test tuple has fixed arity only after all original marks have been assigned to their occupied slots. -/ theorem controlled_by_labels {A : Type*} [Finite A] (a : ℕ → A) {small : Prop} {v : ℕ → ℂ} (H : ∀ (u : ℕ → ℕ) (z : A), Tendsto u atTop atTop → (∀ i, a (u i) = z) → Controlled small (fun i => v (u i))) : Controlled small v := by apply controlled_of_subsequences; intro f hf; obtain ⟨z,g,hg,he⟩ := freeze_labels (fun i => a (f i)); exact ⟨g,hg,H (fun i => f (g i)) z (hf.comp hg) he⟩
theorem controlled_finset_sum {A : Type*} (t : Finset A) {small : Prop} (v : A → ℕ → ℂ) (h : ∀ a ∈ t, Controlled small (v a)) : Controlled small (fun i => ∑ a ∈ t, v a i) := by classical choose! B hB hb using fun a ha => (h a ha).1; exact ⟨⟨∑ a ∈ t, B a, Finset.sum_nonneg hB, ((eventually_all_finset t).2 hb).mono fun i hi => (norm_sum_le _ _).trans (Finset.sum_le_sum hi)⟩,fun hs => (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (fun a ha => (h a ha).2 hs))⟩
theorem controlled_congr {v w : ℕ → ℂ} {small : Prop} (he : v =ᶠ[atTop] w) (hv : Controlled small v) : Controlled small w := by obtain ⟨⟨B,hB,hvB⟩,h⟩ := hv; refine ⟨⟨B,hB,?_⟩,fun hs => (h hs).congr' he⟩; filter_upwards [he,hvB] with i hi hb; rwa [← hi]
theorem controlled_tail {v : ℕ → ℂ} {small : Prop} (T : ℕ) (hv : Controlled small (fun i => v (i+T))) : Controlled small v := by obtain ⟨⟨B,hB,hb⟩,h⟩ := hv; obtain ⟨j,hj⟩ := eventually_atTop.1 hb; refine ⟨⟨B,hB,eventually_atTop.2 ⟨j+T,?_⟩⟩,fun hs => (tendsto_add_atTop_iff_nat T).1 (h hs)⟩; intro k hk; simpa only [Nat.sub_add_cancel (by omega : T ≤ k)] using hj (k-T) (by omega)
