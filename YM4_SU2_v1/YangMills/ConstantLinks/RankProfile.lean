import YangMills.Gibbs.Towers.TowersOfLattices
import YangMills.Polymers.Frames.SmoothNearACompactSetProof
import YangMills.ConstantLinks.RankFiber


namespace HelixRank
open scoped Matrix.Norms.L2Operator
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

section
variable {n : ℕ} {C D : ℝ} {f : E → F} {g : E → G}

/-! Products and covariance recursions with rectangular matrices of changing
sizes. Separate each flat contraction from its positive-order derivatives.
This avoids losing a fixed multiplicative factor on every level. -/
/-- A contraction at the origin with small positive derivatives. -/
structure Step (f : E → F) (n : ℕ) (C : ℝ) : Prop where
  flat : ‖f 0‖ ≤ 1
  change : Jet (fun x => f x - f 0) n C

theorem step_of_pos (h0 : ‖f 0‖ ≤ 1) (hc : 0 ≤ C) (h : ContDiffAt ℝ n f 0)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f 0‖ ≤ C) : Step f n C := by
  refine ⟨h0, h.sub contDiffAt_const,fun i hi => ?_⟩
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero,sub_self,norm_zero]
  | succ i =>
    rw [iteratedFDeriv_sub_const_apply (i := i+1) (by omega) (f := f) (f 0)]; exact hp (i+1) (by omega) hi

theorem Jet.smul (a : ℝ) (hg : Jet g n D) : Jet (fun x => a • g x) n (|a| * D) := by
  apply Jet.post (a • ContinuousLinearMap.id ℝ G) _ hg
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

theorem Jet.scale {a : ℝ} (ha : 0 ≤ a) (hg : Jet g n D) : Jet (fun x => a • g x) n (a*D) := by
  simpa only [abs_of_nonneg ha] using hg.smul a

theorem Step.apply₂ (B : F →L[ℝ] G →L[ℝ] H) (hb : ‖B‖ ≤ 1) (hf : Step f n C) (hg : Jet g n D) :
    Jet (fun x => B (f x) (g x)) n (Real.exp (2^n*C) * D) := by
  have hc : ‖B (f 0)‖ ≤ 1 :=
    (B.le_opNorm _).trans ((mul_le_mul hb hf.flat (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h := (Jet.apply₂ B hb hf.change hg).add (hg.post (B (f 0)) hc)
  have he : (fun x => B (f x) (g x)) = (fun x => B (f x - f 0) (g x)) + (fun x => B (f 0) (g x)) := by
    funext x; simp [map_sub]
  rw [he]; apply h.mono
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hg.nonneg
variable {l m p : Type} [Fintype l] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : E → Matrix l m ℂ} {B : E → Matrix m p ℂ}

theorem Step.mul (ha : Step A n C) (hb : Jet B n D) : Jet (fun x => A x * B x) n (Real.exp (2^n*C)*D) := by
  let M := matrixProduct l m p; exact Step.apply₂ M.1 M.2 ha hb

open YangMills.Construction.Tower
variable {ι : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {Q : ∀ j, E → Matrix (ι (j+1)) (ι j) ℂ} {L k : ℕ}

/-! The total cost is bounded uniformly in the
depth k and in all intermediate lattice sizes. -/
theorem mesh_cost (hL : 1 < L) (hC : 0 ≤ C) (k : ℕ) : (∑ j ∈ Finset.range k, C * meshAt L k j) ≤ C / (L - (1:ℝ)) := by
  have hl : 1 < (L:ℝ) := by exact_mod_cast hL
  have hp : 0 < (L : ℝ) := by linarith
  simp only [meshAt,zpow_sub₀ hp.ne',zpow_natCast,← Finset.mul_sum, ← Finset.sum_div]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith),mul_assoc,geom_sum_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC

/-- Sums of the one-step derivative costs control the whole product. -/
theorem product_uniform (hL : 1 < L) (hC : 0 ≤ C) (P : ∀ i, E → Matrix (ι i) (ι 0) ℂ)
    (h₀ : Jet (P 0) n 1) (hP : ∀ i < k, P (i+1) = fun x => Q i x * P i x)
    (hq : ∀ i < k, Step (Q i) n (C * meshAt L k i)) : Jet (P k) n (Real.exp (2^n * (C / (L - (1:ℝ))))) := by
  suffices h : ∀ m ≤ k, Jet (P m) n (Real.exp (2^n * ∑ j ∈ Finset.range m, C * meshAt L k j)) by
    exact (h k le_rfl).mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mesh_cost hL hC k) (by positivity)))
  intro m hm
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    have h := (hq m hm).mul (ih (Nat.le_of_succ_le hm))
    rwa [hP m hm, Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm]
end

open Filter Topology
section
variable {n : ℕ} {C D : ℝ} {f g : E → F}

/-! Smooth profiles in mesh units. Scaling back gives one mesh factor
per derivative, independently of domain and range dimensions. -/
theorem Jet.congr (hf : Jet f n C) (he : g =ᶠ[𝓝 0] f) : Jet g n C := by
  refine ⟨hf.smooth.congr_of_eventuallyEq he, fun i hi => ?_⟩
  simpa only [(he.iteratedFDeriv ℝ i).eq_of_nhds] using! hf.bound i hi

theorem Jet.sum {ι : Type} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, Jet (f i) n C) : Jet (fun x => ∑ i ∈ s, f i x) n (s.card * C) := by
  refine ⟨ContDiffAt.sum (f := f) fun i hi => (hf i hi).smooth, fun j hj => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (f := f) (u := s) (n := j) fun i hi => ((hf i hi).restrict hj).smooth]
  rw [← nsmul_eq_mul, ← Finset.sum_const]; exact norm_sum_le_of_le s fun i hi => (hf i hi).bound j hj

theorem Jet.proj {ι : Type} [Fintype ι] {f : E → ι → F} (hf : Jet f n C) (j : ι) : Jet (fun x => f x j) n C :=
  hf.contract (LinearMap.proj j : (ι → F) →ₗ[ℝ] F) (fun z => norm_le_pi_norm z j)

theorem Jet.pi {ι : Type} [Fintype ι] {f : E → ι → F}
    (hc : 0 ≤ C) (hf : ∀ j, Jet (fun x => f x j) n C) : Jet f n C := by
  have h : ContDiffAt ℝ n f 0 := contDiffAt_pi.mpr fun j => (hf j).smooth
  refine ⟨h,fun i hi => ContinuousMultilinearMap.opNorm_le_bound hc fun v => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  let A : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj j
  change ‖A.compContinuousMultilinearMap (iteratedFDeriv ℝ i f 0) v‖ ≤ _
  rw [← A.iteratedFDeriv_comp_left h (by exact_mod_cast hi)]
  exact (ContinuousMultilinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right ((hf j).bound i hi) (by positivity))

theorem jet_exists (hf : ContDiffAt ℝ n f 0) : ∃ C : ℝ, Jet f n C := by
  obtain ⟨C,hC⟩ := derivatives_at f 0 n; exact ⟨C,hf,hC⟩

theorem jet_comp_all (C : ℝ) {a : F} {g : F → G} (hg : ContDiffAt ℝ n g a) : ∃ D : ℝ,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → F), Jet f n C → f 0 = a → Jet (g ∘ f) n D := by
  obtain ⟨B,hB⟩ := derivatives_at g a n
  obtain ⟨D,hD⟩ := ((Set.finite_Iic n).image (fun i : ℕ => (i.factorial : ℝ) * B * (max 1 C)^i)).bddAbove
  refine ⟨D,?_⟩; intro E _ _ f hf ha; subst a
  refine ⟨hg.comp 0 hf.smooth, fun i hi => ?_⟩
  exact ((hf.restrict hi).comp_bound (hg.of_le (by exact_mod_cast hi))
    (fun j hj => hB j (hj.trans hi))).trans (hD (Set.mem_image_of_mem _ hi))

theorem norm_rescale (hf : ContDiffAt ℝ n f 0) {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun x => f (h • x)) 0‖ ≤ ‖iteratedFDeriv ℝ i f 0‖ * h^i := by
  let A : E →L[ℝ] E := h • ContinuousLinearMap.id ℝ E
  have ha : ‖A‖ ≤ h := by
    unfold A
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh ContinuousLinearMap.norm_id_le
  have hd : ContDiffAt ℝ n f (A 0) := by rwa [map_zero]
  simpa only [ContinuousLinearMap.coe_toContinuousAffineMap, map_zero] using!
    YangMills.Construction.ScaleDerivatives.norm_iteratedFDeriv_affine_le_mul
      (f := f) (x := 0) A.toContinuousAffineMap ha hd hi

theorem Jet.rescale (hf : Jet f n C) {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun x => f (h • x)) 0‖ ≤ C * h^i :=
  (norm_rescale hf.smooth hh i hi).trans (mul_le_mul_of_nonneg_right (hf.bound i hi) (pow_nonneg hh i))

theorem Jet.shrink (hf : Jet f n C) {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1) : Jet (fun x => f (h • x)) n C := by
  refine ⟨hf.smooth.comp_contDiffWithinAt_of_eq 0 (f := fun x : E => h • x)
    (contDiffAt_const.smul contDiffAt_id) (smul_zero _), fun i hi => ?_⟩
  exact (hf.rescale hh i hi).trans (mul_le_of_le_one_right hf.nonneg (pow_le_one₀ hh hu))

theorem Jet.toStep (hf : Jet f n C) (h0 : ‖f 0‖ ≤ 1) {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1) :
    Step (fun x => f (h • x)) n (C*h) := by
  refine step_of_pos (by simpa) (mul_nonneg hf.nonneg hh) (hf.shrink hh hu).smooth fun i h1 hi => ?_
  exact (hf.rescale hh i hi).trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hh hu (by omega)) hf.nonneg)
end

open ContinuousLinearMap

/-! The chain rule turns the derivative of a rescaled iteration into a
product of contractions. At scale t each positive-order derivative of
the next factor costs O(t/L), so these costs form a geometric series. -/
theorem profile_fixed {N : ℕ} {L A : ℝ} {v : F} (F₀ : F → F) (hL : 1 < L) (hs : ContDiffAt ℝ N F₀ v)
    (hl : ‖fderiv ℝ F₀ v‖ ≤ L) : ∃ C, ∀ (u : ℕ → E → F) (k : ℕ), Jet (u 0) N A → (∀ j ≤ k, u j 0 = v) →
    (∀ j < k, u (j+1) =ᶠ[𝓝 0] fun p => F₀ (u j (L⁻¹ • p))) → ∀ j ≤ k, Jet (u j) N C := by
  have hp : 0 < L := zero_lt_one.trans hL
  let T (s : ℝ) : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  induction N with
  | zero =>
    refine ⟨A,fun u k hu h₀ he j hj => ?_⟩
    induction j with
    | zero => exact hu
    | succ i ih =>
      have hd := ih (Nat.le_of_succ_le hj)
      have h : ContDiffAt ℝ 0 (F₀ ∘ u i) (T L⁻¹ 0) := by
        rw [map_zero]; exact (h₀ i (Nat.le_of_succ_le hj) ▸ hs : ContDiffAt ℝ 0 F₀ (u i 0)).comp 0 hd.smooth
      refine ⟨(h.comp 0 (T L⁻¹).contDiff.contDiffAt).congr_of_eventuallyEq (he i hj),fun m hm => ?_⟩
      rw [Nat.eq_zero_of_le_zero hm,norm_iteratedFDeriv_zero,h₀ _ hj,← h₀ 0 (Nat.zero_le k)]; exact hu.base
  | succ n ih =>
    let G (y : F) := L⁻¹ • fderiv ℝ F₀ y
    have hg : ContDiffAt ℝ n G v := (contDiffAt_const (c:=L⁻¹)).smul (hs.fderiv_right (m:=n) (by simp))
    obtain ⟨C,hC⟩ := ih (hs.of_le (by simp))
    obtain ⟨D,hD⟩ := jet_comp_all C hg; let B (t : ℝ) := Real.exp (2^n * D * t / (L-1)) * A
    refine ⟨max C (B 1),fun u k hu h₀ he => ?_⟩
    have hj := hC u k (hu.restrict (Nat.le_succ n)) h₀ he
    have hd (j : ℕ) (hj' : j ≤ k) : ContDiffAt ℝ (↑(n+1:ℕ)) (u j) 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Jet (fun x => fderiv ℝ (u j) (t • x)) n (B t) := by
      induction j with
      | zero =>
        refine ⟨hu.smooth,fun t ht ht' => ?_⟩
        have hpos := (hD _ (hj 0 (Nat.zero_le k)) (h₀ _ (Nat.zero_le k))).nonneg
        exact (hu.der.shrink ht ht').mono
          (le_mul_of_one_le_left hu.nonneg (Real.one_le_exp (by have := sub_pos.mpr hL; positivity)))
      | succ i ih' =>
        have hi := Nat.le_of_succ_le hj'; obtain ⟨hsu,hdu⟩ := ih' hi
        have hF : ContDiffAt ℝ (↑(n+1:ℕ)) F₀ (u i 0) := by rw [h₀ _ hi]; exact hs
        have hf : ContDiffAt ℝ (↑(n+1:ℕ)) (F₀ ∘ u i) (T L⁻¹ 0) := by rw [map_zero]; exact hF.comp 0 hsu
        refine ⟨(hf.comp 0 (T L⁻¹).contDiff.contDiffAt).congr_of_eventuallyEq (he i hj'),fun t ht ht' => ?_⟩
        have ht₀ : 0 ≤ L⁻¹ * t := by positivity
        have ht₁ : L⁻¹ * t ≤ 1 := (mul_le_of_le_one_left ht (inv_le_one_of_one_le₀ hL.le)).trans ht'
        have hflat : ‖(G ∘ u i) 0‖ ≤ 1 := by
          unfold G
          rwa [Function.comp_apply,h₀ _ hi,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
        have ha := (hD _ (hj _ hi) (h₀ _ hi)).toStep hflat ht₀ ht₁
        have hb := ha.apply₂ (compL ℝ E F F) (norm_compL_le ..) (hdu _ ht₀ ht₁)
        have eq : Real.exp (2^n*(D*(L⁻¹*t))) * B (L⁻¹*t) = B t := by
          unfold B; rw [← mul_assoc,← Real.exp_add]; congr 2
          have := sub_pos.mpr hL
          field_simp; ring
        rw [eq] at hb; apply hb.congr
        have hlim (s : ℝ) : Tendsto (T s) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (T s).continuous.tendsto 0
        filter_upwards [(hlim t).eventually ((he i hj').fderiv (𝕜:=ℝ)),
          (hlim (L⁻¹*t)).eventually (hsu.eventually (by simp)),
          (hlim (L⁻¹*t)).eventually (hsu.continuousAt.eventually (hF.eventually (by simp)))] with x he' hx hy
        rw [show t • x = T t x from rfl,he']
        have hc := (hy.differentiableAt (by simp)).hasFDerivAt.comp _ (hx.differentiableAt (by simp)).hasFDerivAt
        rw [show T (L⁻¹*t) x = T L⁻¹ (T t x) from mul_smul _ _ _] at hc
        refine ((hc.comp (T t x) (T L⁻¹).hasFDerivAt).fderiv).trans ?_
        ext y; simp [G,T,mul_smul,smul_comm t L⁻¹]
    intro j h; obtain ⟨h₁,h₂⟩ := hd j h; refine ⟨h₁,fun i hi => ?_⟩
    cases i with
    | zero => exact ((hj j h).bound 0 (Nat.zero_le _)).trans (le_max_left ..)
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact ((by simpa using h₂ 1 zero_le_one le_rfl : Jet (fderiv ℝ (u j)) n (B 1)).bound i
        (Nat.le_of_succ_le_succ hi)).trans (le_max_right ..)
open Matrix Finset
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {C R S : ℝ}

/-! Schur's test in the Euclidean operator norm, directly on the derivatives.
Neither the row nor the column estimates require a dimension bound. -/
omit [DecidableEq n] in
theorem schur_mulVec_sq {𝕜 : Type} [NormedField 𝕜] (M : Matrix m n 𝕜) (x : n → 𝕜) (hR : 0 ≤ R)
    (hr : ∀ i, ∑ j, ‖M i j‖ ≤ R) (hs : ∀ j, ∑ i, ‖M i j‖ ≤ S) : ∑ i, ‖(M *ᵥ x) i‖^2 ≤ R * S * ∑ j, ‖x j‖^2 := by
  calc
    _ ≤ ∑ i, R * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := by
      refine sum_le_sum fun i _ => ?_; change ‖∑ j, M i j * x j‖ ^ 2 ≤ _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun j => ‖M i j‖)
        (g := fun j => ‖M i j‖ * ‖x j‖^2) (fun _ _ => norm_nonneg _)
        (fun _ _ => by positivity) ?_).trans (mul_le_mul_of_nonneg_right (hr i) (by positivity))
      intro j _; rw [norm_mul,mul_pow,sq ‖M i j‖,mul_assoc]
    _ ≤ R * S * ∑ j, ‖x j‖ ^ 2 := by
      rw [← mul_sum,sum_comm,mul_assoc]; apply mul_le_mul_of_nonneg_left _ hR
      rw [mul_sum]; refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs j) (sq_nonneg _)

theorem schur_bound (M : Matrix m n ℂ) (hR : 0 ≤ R) (hC : 0 ≤ C) (h : R * S ≤ C^2)
    (hr : ∀ i, ∑ j, ‖M i j‖ ≤ R) (hs : ∀ j, ∑ i, ‖M i j‖ ≤ S) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  change ‖M.toEuclideanLin x‖ ≤ C * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
  exact (schur_mulVec_sq M x.ofLp hR hr hs).trans (mul_le_mul_of_nonneg_right h (by positivity))

variable {k : ℕ}

theorem jet_schur (f : E → Matrix m n ℂ) (c : m → n → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (h : R * S ≤ C^2) (hr : ∀ i,
    ∑ j, c i j ≤ R) (hs : ∀ j, ∑ i, c i j ≤ S) (hf : ∀ i j, Jet (fun x => f x i j) k (c i j)) : Jet f k C := by
  let A := (Matrix.ofLinearEquiv ℝ : (m → n → ℂ) ≃ₗ[ℝ] Matrix m n ℂ).toLinearMap.toContinuousLinearMap
  have ht : ContDiffAt ℝ k (fun x i j => f x i j) 0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hf i j).smooth
  have hu : ContDiffAt ℝ k f 0 := ht.continuousLinearMap_comp A
  refine ⟨hu,fun l hl => ContinuousMultilinearMap.opNorm_le_bound hC fun v => ?_⟩
  let q := ∏ i, ‖v i‖
  have hq : 0 ≤ q := by unfold q;positivity
  have hb (i : m) (j : n) : ‖iteratedFDeriv ℝ l f 0 v i j‖ ≤ c i j * q := by
    let P : Matrix m n ℂ →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    change ‖P.compContinuousMultilinearMap (iteratedFDeriv ℝ l f 0) v‖ ≤ _
    rw [← P.iteratedFDeriv_comp_left hu (by exact_mod_cast hl)]
    exact (ContinuousMultilinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right ((hf i j).bound l hl) hq)
  refine schur_bound _ (R := R*q) (S := S*q) (mul_nonneg hR hq) (mul_nonneg hC hq) ?_ ?_ ?_
  · rw [mul_mul_mul_comm,mul_pow,← sq q]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · exact fun i => (sum_le_sum fun j _ => hb i j).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hr i) hq)
  · exact fun j => (sum_le_sum fun i _ => hb i j).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs j) hq)
end

/-! Averaging a block diagonal matrix over arbitrary permutations
of its input coordinates preserves its Schur contraction. -/
theorem average_permutations {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype A] [Fintype B] {R S : ℝ} {N : ℕ} (hN : 0 < N) (u : Fin 4 × A ≃ I) (v : Fin 4 × B ≃ J)
    (σ : Fin 4 → ℕ → B ≃ B) (K : Matrix A B ℂ) (H : Matrix I J ℂ) (hr : 0 ≤ R) (hp : R*S ≤ 1^2)
    (ha : ∀ a, ∑ b, ‖K a b‖ ≤ R) (hb : ∀ b, ∑ a, ‖K a b‖ ≤ S) (he : ∀ μ ν a b, H (u (μ,a)) (v (ν,b)) =
      if μ = ν then (N:ℝ)⁻¹ • (∑ r ∈ range N, K a (σ μ r b)) else 0) :
    ‖H‖ ≤ 1 := by
  let F (r : ℕ) : Matrix I J ℂ := Matrix.of fun i j =>
    if (u.symm i).1 = (v.symm j).1 then K (u.symm i).2 (σ (u.symm i).1 r (v.symm j).2) else 0
  have hf (r : ℕ) : ‖F r‖ ≤ 1 := by
    refine schur_bound _ hr zero_le_one hp (fun i => ?_) (fun j => ?_)
    · obtain ⟨⟨μ,a⟩,rfl⟩ := u.surjective i
      rw [← Equiv.sum_comp v,Fintype.sum_prod_type]; simp [F,apply_ite norm,Finset.sum_ite_irrel]
      rw [Equiv.sum_comp (σ μ r) (fun x => ‖K a x‖)]; exact ha a
    · obtain ⟨⟨ν,b⟩,rfl⟩ := v.surjective j
      rw [← Equiv.sum_comp u,Fintype.sum_prod_type]
      simp [F,apply_ite norm,Finset.sum_ite_irrel]; exact hb _
  have hh : H = (N:ℝ)⁻¹ • (∑ r ∈ range N, F r) := by
    ext i j; obtain ⟨⟨μ,a⟩,rfl⟩ := u.surjective i; obtain ⟨⟨ν,b⟩,rfl⟩ := v.surjective j
    by_cases h : μ = ν <;> simp [he,F,Matrix.sum_apply,h]
  rw [hh,norm_smul_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le (range N) (f := F) (n := fun _ => 1) (fun r _ => hf r))
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans ?_
  simp [inv_mul_cancel₀ (by positivity : (N:ℝ) ≠ 0)]
end HelixRank
