import Mathlib.Algebra.Order.Field.GeomSum
import YangMills.Minimizers.Chains.DensityUnderAChangeOfFramingProof
import YangMills.Minimizers.IntegerSegmentPrimitives
import YangMills.Minimizers.Chains.NearlyFlatPairingProof
open scoped Classical
noncomputable section
namespace YangMills.Construction.LatticeFractionalIntegration
def cube (x : Lattice4) (R : ℕ) : Finset Lattice4 := Fintype.piFinset fun i => Finset.Icc (x i - R) (x i + R)
theorem mem_cube {x y : Lattice4} {R : ℕ} : y ∈ cube x R ↔ ∀ i, |y i - x i| ≤ (R : ℤ) := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]; exact forall_congr' fun i => by omega
theorem card_cube (x : Lattice4) (R : ℕ) : ((cube x R).card : ℝ) = (2 * (R : ℝ) + 1) ^ 4 := by
  have h (i : Fin 4) : (Finset.Icc (x i - R) (x i + R)).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  simp only [cube, Fintype.card_piFinset, h]; simp
theorem supNorm_le_iff {v : Lattice4} {R : ℕ} : supNorm v ≤ R ↔ ∀ i, |v i| ≤ (R : ℤ) := by
  simp only [supNorm, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff, Int.abs_eq_natAbs, Int.ofNat_le]
namespace PowerWeightKernel
theorem abs_apply_le_supNorm (v : Lattice4) (i : Fin 4) : |v i| ≤ (supNorm v : ℤ) := supNorm_le_iff.mp le_rfl i
theorem supNorm_sub_comm (a b : Lattice4) : supNorm (a - b) = supNorm (b - a) := by
  rw [← neg_sub b a]; simp only [supNorm, Pi.neg_apply, Int.natAbs_neg]
theorem mem_cube {x y : Lattice4} {R : ℕ} : y ∈ cube x R ↔ supNorm (y - x) ≤ R :=
  LatticeFractionalIntegration.mem_cube.trans supNorm_le_iff.symm
theorem card_le_of_supNorm_sub_le (A : Finset Lattice4) (p : Lattice4) (B : ℕ)
    (h : ∀ x ∈ A, supNorm (x - p) ≤ B) : (A.card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 4 := by
  rw [← card_cube p B]; exact_mod_cast Finset.card_le_card fun x hx => mem_cube.2 (h x hx)
theorem cubicKernel_nonneg (v : Lattice4) : 0 ≤ cubicKernel v := PatchDifferences.cubicKernel_nonneg_apply v
/-- The same summable radial profile controls both the potential and the
tilted kernel. Its mass telescopes with primitive 2r/(u(u+1)), u = √(1+tr). -/
private def damped (t : ℝ) (v : Lattice4) := cubicKernel v / Real.sqrt (1 + t * (max 1 (supNorm v) : ℕ)) ^ 3
private theorem damped_sum (x : Lattice4) (S : Finset Lattice4) {t : ℝ} (ht : 0 ≤ t)
    (r : ℕ) (hd : ∀ y ∈ S, supNorm (y - x) ≤ r) : ∑ y ∈ S, damped t (y - x) ≤ 1 / Real.sqrt (1 + t) ^ 3 +
      160 * (r : ℝ) / (Real.sqrt (1 + t * r) * (Real.sqrt (1 + t * r) + 1)) := by
  have hs : S ⊆ cube x r := fun y hy => mem_cube.mpr (hd y hy)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => damped t (y - x)) hs fun y _ _ =>
    div_nonneg (cubicKernel_nonneg _) (by positivity)).trans ?_
  clear hd hs
  induction r with
  | zero =>
    have : cube x 0 = {x} := by ext v; simp [LatticeFractionalIntegration.mem_cube, funext_iff, sub_eq_zero]
    simp [this, damped, cubicKernel, supNorm]
  | succ r ih =>
    have hs : cube x r ⊆ cube x (r + 1) := fun _ h => mem_cube.mpr (Nat.le_succ_of_le (mem_cube.mp h))
    have h (y) (hy : y ∈ cube x (r + 1) \ cube x r) :
        damped t (y - x) ≤ 1 / ((r : ℝ) + 1) ^ 3 / Real.sqrt (1 + t * (r + 1)) ^ 3 := by
      rw [Finset.mem_sdiff, mem_cube, mem_cube] at hy
      rw [damped, cubicKernel, show max 1 (supNorm (y - x)) = r + 1 by omega, Nat.cast_add, Nat.cast_one]
    have ha := Finset.sum_le_card_nsmul _ _ _ h
    rw [nsmul_eq_mul, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs),
      card_cube, card_cube, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc, mul_one] at ha
    have hr : (0 : ℝ) ≤ r := by positivity
    have hw : ((2 * ((r : ℝ) + 1) + 1) ^ 4 - (2 * r + 1) ^ 4) / ((r : ℝ) + 1) ^ 3 ≤ 80 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (r : ℝ), pow_nonneg hr 3]
    rw [← Finset.sum_sdiff hs, Nat.cast_add, Nat.cast_one]
    refine (add_le_add (ha.trans (div_le_div_of_nonneg_right hw (by positivity))) ih).trans ?_
    set u := Real.sqrt (1 + t * r); set v := Real.sqrt (1 + t * ((r : ℝ) + 1))
    have hu : u ^ 2 = 1 + t * r := Real.sq_sqrt (by positivity)
    have hv : v ^ 2 = 1 + t * ((r : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hu0 : 0 < u := by unfold u; positivity
    have hv0 : 0 < v := by unfold v; positivity
    have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
    have ht' : 80 / v ^ 3 ≤ 160 * ((r : ℝ) + 1) / (v * (v + 1)) - 160 * r / (u * (u + 1)) := by
      calc _ ≤ 160 / (u * v * (u + v)) := by field_simp; nlinarith
           _ = _ := by field_simp; linear_combination (u + v + 1) * ((r : ℝ) * hv - (r + 1) * hu)
    linarith only [ht']
theorem sum_cube_le (x : Lattice4) (S : Finset Lattice4) (a : ℕ) (ha : 1 ≤ a) (hd : ∀ y ∈ S, supNorm (y - x) ≤ a) :
    ∑ y ∈ S, cubicKernel (y - x) ≤ 81 * a := by
  have h := damped_sum x S (le_refl 0) a hd; norm_num [damped] at h
  linarith [show (1 : ℝ) ≤ a by exact_mod_cast ha]
private theorem damped_mass (x : Lattice4) (S : Finset Lattice4) {t : ℝ} (ht : 0 ≤ t) :
    (∑ y ∈ S, damped t (y - x)) * t ≤ 161 := by
  let n := S.sup fun y => supNorm (y - x)
  have h := damped_sum x S ht n fun y hy => Finset.le_sup (f := fun y => supNorm (y - x)) hy
  refine (mul_le_mul_of_nonneg_right h ht).trans ?_
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hu : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have hv := Real.sq_sqrt (show 0 ≤ 1 + t * (n : ℝ) by positivity)
  refine le_trans (add_le_add (b := 1) (d := 160) ?_ ?_) (by norm_num)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_right₀ hu (by decide : 2 ≤ 3), Real.sq_sqrt (show 0 ≤ 1 + t by positivity)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg (1 + t * n)]
private def charge (v : Lattice4) (t : ℝ) := damped t v * t ^ 5
private theorem sum_charge (x : Lattice4) (S : Finset Lattice4) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y ∈ S, charge (y - x) t ≤ 161 * t ^ 4 := by
  unfold charge; rw [← Finset.sum_mul, pow_succ, mul_comm (t ^ 4), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (damped_mass x S ht) (by positivity)
/-- Charge each pair to its larger endpoint. At long distances a single
Young inequality supplies the product of the two fourth powers. -/
private theorem charge_pair (v : Lattice4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cubicKernel v * a ^ 2 * b ^ 3 ≤ 3 * charge v a + 3 * charge v b + a ^ 4 * b ^ 4 := by
  let d : ℝ := ((max 1 (supNorm v) : ℕ) : ℝ)
  have hd : 0 < d := by
    unfold d; exact_mod_cast (show 0 < max 1 (supNorm v) by omega)
  have hk := cubicKernel_nonneg v
  have hn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ charge v x := by unfold charge damped; positivity
  have main {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : cubicKernel v * s ^ 2 * t ^ 3 ≤ 3 * charge v t + s ^ 4 * t ^ 4 := by
    have ht := hs.trans hst
    change 1 / d ^ 3 * _ * _ ≤ 3 * (1 / d ^ 3 / Real.sqrt (1 + t * d) ^ 3 * t ^ 5) + _
    have scale {r : ℝ} (hr : 1 ≤ r) (h : t * d ≤ r) : Real.sqrt (1 + t * d) ^ 3 ≤ 3 * r ^ 3 := by
      have hu : Real.sqrt (1 + t * d) ≤ 10 / 7 * r := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 3).trans (by nlinarith [pow_nonneg (by linarith : 0 ≤ r) 3])
    rcases le_total (t * d) 1 with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have h2 := scale le_rfl h; rw [one_pow, mul_one] at h2
      have hw := mul_le_mul (pow_le_pow_left₀ hs hst 2) h2 (by positivity) (sq_nonneg t)
      field_simp
      rw [mul_comm d t]; linarith only [hw, mul_le_mul_of_nonneg_right hw (pow_nonneg ht 3)]
    · have h2 := scale h le_rfl
      have young : 1 / d ^ 3 * s ^ 2 * t ^ 3 ≤ (t / d ^ 3) ^ 2 + s ^ 4 * t ^ 4 := by
        rw [one_div, div_eq_mul_inv]
        linarith only [sq_nonneg (t * (d ^ 3)⁻¹ - s ^ 2 * t ^ 2), sq_nonneg (t * (d ^ 3)⁻¹), sq_nonneg (s ^ 2 * t ^ 2)]
      refine young.trans (add_le_add_left ?_ _)
      field_simp; linarith only [h2, mul_le_mul_of_nonneg_right h2 (sq_nonneg t)]
  rcases le_total a b with h | h
  · linarith only [main ha h, hn ha]
  · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ cubicKernel v * a ^ 2 * b ^ 2 by positivity)
    linarith only [main hb h, h', hn hb]
end PowerWeightKernel
open PowerWeightKernel
theorem hardyLittlewoodSobolev : hardyLittlewoodSobolevStatement := by
  refine ⟨16384 ^ 4, by positivity, ?_⟩
  intro α β D E u v hD hE f hf; let B := ∑ y ∈ D, f y ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _; rcases hB.eq_or_lt with h0 | hB'
  · have hz := (Finset.sum_sq_eq_zero_iff D f).mp h0.symm
    have zero (x : β) : ∑ y ∈ D, cubicKernel (v x - u y) * f y = 0 :=
      Finset.sum_eq_zero fun y hy => mul_eq_zero_of_right _ (hz y hy)
    simp only [zero, zero_pow (by decide : 4 ≠ 0), Finset.sum_const_zero]; positivity
  let a (y) := Real.sqrt (f y / Real.sqrt B); let b (x) := (∑ y ∈ D, cubicKernel (v x - u y) * a y ^ 2) / 16384
  have ha (y) : 0 ≤ a y := Real.sqrt_nonneg _
  have hb (x) : 0 ≤ b x := div_nonneg (Finset.sum_nonneg fun y _ =>
    mul_nonneg (cubicKernel_nonneg _) (sq_nonneg _)) (by norm_num)
  have ha2 y : a y ^ 2 = f y / Real.sqrt B := Real.sq_sqrt (div_nonneg (hf y) (Real.sqrt_nonneg _))
  have ha4 : ∑ y ∈ D, a y ^ 4 = 1 := by
    simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ha2, div_pow, Real.sq_sqrt hB, ← Finset.sum_div]
    exact div_self hB'.ne'
  have h (x) (_ : x ∈ E) : 16384 * b x ^ 4 ≤
      ∑ y ∈ D, (3 * charge (v x - u y) (a y) + 3 * charge (u y - v x) (b x) + a y ^ 4 * b x ^ 4) := by
    have eq : 16384 * b x = ∑ y ∈ D, cubicKernel (v x - u y) * a y ^ 2 := by unfold b; ring
    rw [show 16384 * b x ^ 4 = 16384 * b x * b x ^ 3 by ring, eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    have symm : charge (u y - v x) (b x) = charge (v x - u y) (b x) := by
      unfold charge damped cubicKernel; rw [supNorm_sub_comm (u y) (v x)]
    rw [symm]; exact charge_pair _ (ha y) (hb x)
  have ht := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ha4, one_mul, ← Finset.mul_sum] at ht
  rw [Finset.sum_comm (s := E) (t := D)] at ht
  have bound {ι : Type} {S : Finset ι} {w : ι → Lattice4} (hw : BoundedMultiplicity S w)
      (z : Lattice4) {t : ℝ} (ht : 0 ≤ t) : ∑ x ∈ S, charge (w x - z) t ≤ 2576 * t ^ 4 := by
    obtain ⟨T,hT⟩ := hw
    have h0 (p) : 0 ≤ charge (p - z) t :=
      mul_nonneg (div_nonneg (cubicKernel_nonneg _) (by positivity)) (pow_nonneg ht _)
    exact (hT _ h0).trans ((mul_le_mul_of_nonneg_left (sum_charge z T ht)
      (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))
  have h1 := Finset.sum_le_sum (s := D) fun y _ => bound hE (u y) (ha y)
  have h2 := Finset.sum_le_sum (s := E) fun x _ => bound hD (v x) (hb x)
  rw [← Finset.mul_sum, ha4] at h1
  rw [← Finset.mul_sum] at h2; have small : ∑ x ∈ E, b x ^ 4 ≤ 1 := by linarith only [ht, h1, h2]
  have eq (x) : (∑ y ∈ D, cubicKernel (v x - u y) * f y) = (16384 * Real.sqrt B) * b x := by
    simp only [b, ha2, ← mul_div_assoc, ← Finset.sum_div]; field_simp
  simp only [eq, mul_pow, ← Finset.mul_sum]; refine (mul_le_of_le_one_right (by positivity) small).trans_eq ?_
  rw [show (Real.sqrt B) ^ 4 = B ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hB]]
end YangMills.Construction.LatticeFractionalIntegration

namespace YangMills.Construction.LatticeFractionalIntegration
namespace StaircaseHomotopy
section Dyadic
def pathOffset (K : ℕ) (x ω : Lattice4) (k : Fin 4) (m : ℕ) : ℤ :=
  dyadicPathPoint K (x + basisVector k) ω m k - dyadicPathPoint K x ω m k
theorem ediv_sub_cases (A B D : ℤ) (hB : 0 ≤ B) (hBD : B ≤ D) (hD : 0 < D) :
    (A - B) / D = A / D ∨ (A - B) / D = A / D - 1 := by
  have h1 : (A - B) / D ≤ A / D := Int.ediv_le_ediv hD (by omega)
  have h2 : (A - D) / D ≤ (A - B) / D := Int.ediv_le_ediv hD (by omega)
  rw [Int.sub_ediv_of_dvd _ (dvd_refl D), Int.ediv_self hD.ne'] at h2; omega
theorem pathOffset_mem (K : ℕ) (x ω : Lattice4) (k : Fin 4) (m : ℕ) :
    pathOffset K x ω k m = 0 ∨ pathOffset K x ω k m = 1 := by
  cases m with
  | zero => simp [pathOffset, dyadicPathPoint, basisVector_apply]
  | succ m =>
    simp only [pathOffset, dyadicPathPoint, Pi.add_apply, basisVector_apply, if_true, ← sub_sub]
    have hD : (0 : ℤ) < 2 ^ (K - m) := by positivity
    rcases ediv_sub_cases (ω k - x k) 1 (2 ^ (K - m)) zero_le_one (by omega) hD with h | h <;> omega
theorem dyadicPathPoint_add_basisVector (K : ℕ) (x ω : Lattice4) (k : Fin 4) (m : ℕ) :
    dyadicPathPoint K (x + basisVector k) ω m =
      dyadicPathPoint K x ω m + pathOffset K x ω k m • basisVector k := funext fun i => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVector_apply]
  open Classical in rcases Decidable.em (i = k) with rfl | h
  · simp [pathOffset]
  · simp only [h, if_false, mul_zero, add_zero]
    cases m <;> simp [dyadicPathPoint, basisVector_apply, h]
theorem dyadicPathPoint_last (K : ℕ) (x ω : Lattice4) : dyadicPathPoint K x ω (K + 1) = ω := funext fun i => by
  simp only [dyadicPathPoint, Nat.sub_self, pow_zero, Int.ediv_one]; omega
theorem pathOffset_last (K : ℕ) (x ω : Lattice4) (k : Fin 4) : pathOffset K x ω k (K + 1) = 0 := by
  simp [pathOffset, dyadicPathPoint_last]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (w : Lattice4 → Fin 4 → E)
def stageStripSum (K : ℕ) (x ω : Lattice4) (k : Fin 4) (m : ℕ) : E := ∑ s : Fin 4, if s = k then 0 else
    - stageOffset k (pathOffset K x ω k m) (pathOffset K x ω k (m + 1)) s • lineSum (fun z _ => plaquetteCurl w z s k)
        (staircasePoint (dyadicPathPoint K x ω m) (dyadicPathPoint K x ω (m + 1)) s) s
        (dyadicPathPoint K x ω (m + 1) s - dyadicPathPoint K x ω m s)
theorem dyadicPathSum_strip (K : ℕ) (x ω : Lattice4) (k : Fin 4) : w x k + dyadicPathSum K w
    (x + basisVector k) ω - dyadicPathSum K w x ω = ∑ m ∈ Finset.range (K + 1), stageStripSum w K x ω k m := by
  have htel := Finset.sum_range_sub' (fun m => pathOffset K x ω k m • w (dyadicPathPoint K x ω m) k) (K + 1)
  have e0 : pathOffset K x ω k 0 = 1 := by simp [pathOffset, dyadicPathPoint, basisVector_apply]
  have ep : dyadicPathPoint K x ω 0 = x := rfl
  rw [pathOffset_last K x ω k, zero_smul, e0, one_smul, sub_zero, ep] at htel; simp only [dyadicPathSum]
  rw [← htel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
  rw [dyadicPathPoint_add_basisVector K x ω k m, dyadicPathPoint_add_basisVector K x ω k (m + 1)]
  refine Eq.trans ?_ (staircaseSum_strip w _ _ (pathOffset_mem K x ω k m) (pathOffset_mem K x ω k (m + 1)) k _ _)
  abel
theorem dyadicPathSum_latticeDifference (K : ℕ) (φ : Lattice4 → E) (x ω : Lattice4) :
    dyadicPathSum K (latticeDifference φ) x ω = φ ω - φ x := by
  simp only [dyadicPathSum, staircaseSum_latticeDifference]
  rw [Finset.sum_range_sub (fun m => φ (dyadicPathPoint K x ω m)), dyadicPathPoint_last K x ω]; rfl
end Dyadic
-- Coefficients
def lineCoefficient {ι : Type} [DecidableEq ι] (e : ℤ → ι) (n : ℤ) (τ : ι) : ℝ :=
  (∑ r ∈ Finset.Ico (0 : ℤ) n, if τ = e r then (1 : ℝ) else 0) -
    ∑ r ∈ Finset.Ico n (0 : ℤ), if τ = e r then (1 : ℝ) else 0
theorem sum_lineCoefficient_smul {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : ℤ → ι) (n : ℤ) (T : Finset ι) (f : ι → E)
    (h : ∀ r, (r ∈ Finset.Ico (0 : ℤ) n ∨ r ∈ Finset.Ico n (0 : ℤ)) → e r ∈ T) : ∑ τ ∈ T, lineCoefficient e n τ • f τ =
      ∑ r ∈ Finset.Ico (0 : ℤ) n, f (e r) - ∑ r ∈ Finset.Ico n (0 : ℤ), f (e r) := by
  simp only [lineCoefficient, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  have key (R : Finset ℤ) (hR : ∀ r ∈ R, e r ∈ T) :
      ∑ τ ∈ T, ∑ r ∈ R, (if τ = e r then (1 : ℝ) else 0) • f τ = ∑ r ∈ R, f (e r) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.sum_ite_eq' T (e r) f, if_pos (hR r hr), ite_smul, one_smul, zero_smul]
  rw [key _ fun r hr => h r (Or.inl hr), key _ fun r hr => h r (Or.inr hr)]
theorem abs_lineCoefficient_le {ι : Type} [DecidableEq ι] (e : ℤ → ι)
    (he : Function.Injective e) (n : ℤ) (τ : ι) (Q : Prop)
    (hQ : ∀ r, (r ∈ Finset.Ico (0 : ℤ) n ∨ r ∈ Finset.Ico n (0 : ℤ)) → τ = e r → Q)
    [Decidable Q] : |lineCoefficient e n τ| ≤ if Q then 1 else 0 := by
  have bound (R : Finset ℤ) (hq : ∀ r ∈ R, τ = e r → Q) :
      ((R.filter fun r => τ = e r).card : ℝ) ≤ if Q then 1 else 0 := by
    split_ifs with h
    · norm_cast
      exact Finset.card_le_one.mpr fun a ha b hb =>
        he ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    · rw [Finset.filter_false_of_mem (s := R) (p := fun r => τ = e r) (fun r hr heq => h (hq r hr heq))]; simp
  rw [lineCoefficient, Finset.sum_boole, Finset.sum_boole]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (bound _ fun r hr => hQ r (Or.inl hr)),
     (sub_le_self _ (Nat.cast_nonneg _)).trans (bound _ fun r hr => hQ r (Or.inr hr))⟩
-- Geometry
theorem dyadicPathPoint_between (K : ℕ) (x ω : Lattice4) (m : ℕ) (i : Fin 4) :
    min (x i) (ω i) ≤ dyadicPathPoint K x ω m i ∧ dyadicPathPoint K x ω m i ≤ max (x i) (ω i) := by
  cases m with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ m =>
    let D : ℤ := 2 ^ (K - m); have hD : 0 < D := by positivity
    let d := ω i - x i; change min (x i) (ω i) ≤ x i + d / D ∧ x i + d / D ≤ max (x i) (ω i)
    rcases le_total 0 d with hd | hd
    · have := Int.ediv_nonneg hd hD.le
      have := Int.ediv_le_self D hd; omega
    · have := Int.ediv_nonpos_of_nonpos_of_neg hd hD
      have := Int.self_le_ediv_of_nonpos_of_nonneg hd hD.le; omega
-- Counts
theorem dyadicDepth_bounds (l : ℕ) (hl : 1 ≤ l) :
    81 * (l : ℤ) ≤ 2 ^ dyadicDepth l ∧ (2 : ℤ) ^ dyadicDepth l < 162 * l := by
  have h1 : 81 * l ≤ 2 ^ dyadicDepth l := Nat.le_pow_clog (by norm_num) _
  have hx : 1 < 81 * l := by omega
  have h2 : 2 ^ (dyadicDepth l).pred < 81 * l := Nat.pow_pred_clog_lt_self 2 hx
  have hK : 0 < dyadicDepth l := Nat.clog_pos (by norm_num) (by omega)
  have h3 : 2 ^ dyadicDepth l = 2 * 2 ^ (dyadicDepth l).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hK]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast (show 2 ^ dyadicDepth l < 162 * l by omega)
def pathCoordinate (K : ℕ) (xj : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => xj
  | g + 1, a => xj + (a - xj) / 2 ^ (K - g)
theorem dyadicPathPoint_apply_eq (K : ℕ) (x ω : Lattice4) (g : ℕ) (j : Fin 4) :
    dyadicPathPoint K x ω g j = pathCoordinate K (x j) g (ω j) := by
  cases g <;> rfl
theorem card_filter_pathCoordinate_le (l : ℕ) (hl : 1 ≤ l) (ci xj zj : ℤ) (g m : ℕ) (hg : g ≤ dyadicDepth l + 1)
    (hmg : m ≤ g) : (((Finset.Ico ci (ci + l)).filter fun a => zj = pathCoordinate (dyadicDepth l) xj g a).card : ℝ) ≤
    ((Finset.Ico ci (ci + l)).card : ℝ) * (1296 / 2 ^ m) := by
  set K := dyadicDepth l; set A := Finset.Ico ci (ci + l)
  cases g with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    refine le_trans (b := (A.card : ℝ)) ?_ (le_mul_of_one_le_right (by positivity) (by norm_num))
    exact_mod_cast Finset.card_filter_le _ _
  | succ g =>
    -- The prescribed point fixes the quotient, so the remainder identifies the endpoint.
    let D : ℤ := 2 ^ (K - g); have hD : 0 < D := by positivity
    have inj : (A.filter fun a => zj = pathCoordinate K xj (g + 1) a).card ≤ (Finset.Ico (0 : ℤ) D).card := by
      refine Finset.card_le_card_of_injOn (fun a => (a - xj) % D)
        (fun _ _ => Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩) ?_
      intro a ha b hb hab; change (a - xj) % D = (b - xj) % D at hab
      have he : (a - xj) / D = (b - xj) / D :=
        add_left_cancel (a := xj) ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      have h := Int.emod_add_mul_ediv (a - xj) D
      rw [hab, he, Int.emod_add_mul_ediv] at h; omega
    have hA : (A.card : ℝ) = l := by simp [A, Int.card_Ico]
    rw [hA, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hcount : ((A.filter fun a => zj = pathCoordinate K xj (g + 1) a).card : ℝ) ≤ 2 ^ (K - g) := by
      rw [Int.card_Ico, sub_zero] at inj
      have hd : ((2 : ℤ) ^ (K - g)).toNat = 2 ^ (K - g) := by exact_mod_cast Int.toNat_natCast (2 ^ (K - g))
      exact_mod_cast inj.trans_eq hd
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    have hfact : (2 : ℝ) ^ K < 162 * l := by exact_mod_cast (dyadicDepth_bounds l hl).2
    calc _ = (2 : ℝ) ^ (K - g + m) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [pow_succ]; linarith
-- Stages
def StageHits (K : ℕ) (x z : Lattice4) (s : Fin 4) (m : ℕ) (ω : Lattice4) : Prop :=
  ∀ j, j ≠ s → z j = staircasePoint (dyadicPathPoint K x ω m) (dyadicPathPoint K x ω (m + 1)) s j
theorem card_filter_stageHits_le (l : ℕ) (hl : 1 ≤ l) (c x z : Lattice4) (s : Fin 4) (m : ℕ)
    (hm : m ≤ dyadicDepth l) : (((cornerCube l c).filter fun ω => StageHits (dyadicDepth l) x z s m ω).card : ℝ) ≤
      ((cornerCube l c).card : ℝ) * (1296 / 2 ^ m) ^ 3 := by
  set K := dyadicDepth l with hK
  set A : Fin 4 → Finset ℤ := fun i => Finset.Ico (c i) (c i + l) with hA
  set g : Fin 4 → ℕ := fun j => if (j : ℕ) < s then m + 1 else m with hg
  set B : Fin 4 → Finset ℤ := fun j =>
    if j = s then A j else (A j).filter fun a => z j = pathCoordinate K (x j) (g j) a with hB
  have hsub : ((cornerCube l c).filter fun ω => StageHits K x z s m ω) ⊆ Fintype.piFinset B := by
    intro ω hω; obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
    refine Fintype.mem_piFinset.2 fun j => ?_
    have hAj : ω j ∈ A j := (Fintype.mem_piFinset.1 h1) j
    by_cases hj : j = s
    · simpa only [hB, if_pos hj] using hAj
    · simp only [hB, if_neg hj]; refine Finset.mem_filter.2 ⟨hAj, ?_⟩
      rw [h2 j hj]; simp only [staircasePoint, hg]
      split_ifs <;> exact dyadicPathPoint_apply_eq _ _ _ _ _
  set R : ℝ := 1296 / 2 ^ m with hR
  set f : Fin 4 → ℝ := fun j => if j = s then 1 else R with hf
  have hb (j) : ((B j).card : ℝ) ≤ ((A j).card : ℝ) * f j := by
    if hj : j = s then simp [hB, hf, hj] else ?neg
    · simp only [hB, hf, if_neg hj]
      apply card_filter_pathCoordinate_le l hl <;> simp only [hg] <;> split_ifs <;> omega
  have hprod : ∏ j, f j = R ^ 3 := by
    fin_cases s <;> simp [hf, Fin.prod_univ_four] <;> ring
  calc _ ≤ ((Fintype.piFinset B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ j, ((B j).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ j, (((A j).card : ℝ) * f j) := Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => hb j
    _ = (∏ j, ((A j).card : ℝ)) * ∏ j, f j := Finset.prod_mul_distrib
    _ = _ := by simp only [hprod, cornerCube, Fintype.card_piFinset, hA, hK, Nat.cast_prod]
theorem sum_dyadic_scales_le (ρ n : ℕ) :
    ∑ m ∈ Finset.range n, (if ρ ≤ 2 ^ m then (1 / 8 : ℝ) ^ m else 0) ≤ 2 * (1 / ((max 1 ρ : ℕ) : ℝ) ^ 3) := by
  set ρ' := max 1 ρ with hρ'
  have hρpos : 0 < ρ' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let m1 := Nat.clog 2 ρ'
  have hf : (Finset.range n).filter (fun m => ρ ≤ 2 ^ m) = Finset.Ico m1 n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, m1,
      Nat.clog_le_iff_le_pow (by decide : 1 < 2), hρ', max_le_iff, Nat.one_le_two_pow, true_and, and_true, and_comm]
  rw [← Finset.sum_filter, hf]
  have hρ2 : (ρ' : ℝ) ≤ 2 ^ m1 := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ρ'
  have h8 : (ρ' : ℝ) ^ 3 ≤ 8 ^ m1 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg ρ') hρ2 3).trans_eq ?_
    rw [← pow_mul, mul_comm m1 3, pow_mul]; norm_num
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_; rw [one_div_pow]
  have := one_div_le_one_div_of_le (by positivity) h8
  rw [div_le_iff₀ (by norm_num : 0 < (1 : ℝ) - 1 / 8)]; linarith [show (0 : ℝ) ≤ 1 / (ρ' : ℝ) ^ 3 by positivity]
theorem dyadicPathPoint_near (l : ℕ) (hl : 1 ≤ l) (c x : Lattice4)
    (hx : ∀ i, |x i - c i| ≤ 40 * (l : ℤ)) (ω : Lattice4) (hω : ω ∈ cornerCube l c)
    (m g : ℕ) (hg : g ≤ m + 1) (i : Fin 4) : |dyadicPathPoint (dyadicDepth l) x ω g i - x i| ≤ ((2 ^ m : ℕ) : ℤ) := by
  cases g with
  | zero => simp [dyadicPathPoint]
  | succ g =>
    simp only [dyadicPathPoint, add_sub_cancel_left]
    have hωi : c i ≤ ω i ∧ ω i < c i + l := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hω i)
    have hxi := abs_le.1 (hx i)
    let D : ℤ := 2 ^ (dyadicDepth l - g); let M : ℤ := 2 ^ g
    have hD : 0 < D := by positivity
    have hf : 81 * (l : ℤ) ≤ M * D := by
      rw [show M * D = 2 ^ (g + (dyadicDepth l - g)) from (pow_add _ _ _).symm]
      exact (dyadicDepth_bounds l hl).1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1 : (ω i - x i) / D < M + 1 := Int.ediv_lt_of_lt_mul hD (by linarith)
    have h2 : -M ≤ (ω i - x i) / D := Int.le_ediv_of_mul_le hD (by linarith)
    have hMm : M ≤ ((2 ^ m : ℕ) : ℤ) := by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_le]; unfold D at h1 h2
    constructor <;> omega
section Assembly
def stageStart (K : ℕ) (x ω : Lattice4) (m : ℕ) (s : Fin 4) : Lattice4 :=
  staircasePoint (dyadicPathPoint K x ω m) (dyadicPathPoint K x ω (m + 1)) s
def stageLength (K : ℕ) (x ω : Lattice4) (m : ℕ) (s : Fin 4) : ℤ :=
  dyadicPathPoint K x ω (m + 1) s - dyadicPathPoint K x ω m s
def stageBond (K : ℕ) (x ω : Lattice4) (m : ℕ) (s : Fin 4) : ℤ → Lattice4 × Fin 4 :=
  fun r => (stageStart K x ω m s + r • basisVector s, s)
def stagePlaquette (K : ℕ) (x ω : Lattice4) (m : ℕ) (s k : Fin 4) : ℤ → Lattice4 × Fin 4 × Fin 4 :=
  fun r => (stageStart K x ω m s + r • basisVector s, s, k)
theorem translate_line_injective (y : Lattice4) (s : Fin 4) :
    Function.Injective fun r : ℤ => y + r • basisVector s := fun ⦃r⦄ ⦃r'⦄ h => by
  simpa [basisVector_apply] using (congrFun h s)
theorem segment_bounds_of_mem_Ico {r n : ℤ} (h : r ∈ Finset.Ico (0 : ℤ) n ∨ r ∈ Finset.Ico n (0 : ℤ)) :
    ((0 ≤ r ∧ r ≤ n) ∨ (n ≤ r ∧ r ≤ 0)) ∧ ((0 ≤ r + 1 ∧ r + 1 ≤ n) ∨ (n ≤ r + 1 ∧ r + 1 ≤ 0)) := by
  rw [Finset.mem_Ico, Finset.mem_Ico] at h; omega
variable {l : ℕ} {c : Lattice4}
theorem cornerCube_card_pos (l : ℕ) (c : Lattice4) (hl : 1 ≤ l) : 0 < ((cornerCube l c).card : ℝ) := by
  have hne : (cornerCube l c).Nonempty := ⟨c, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact_mod_cast Finset.card_pos.2 hne
/-- Each coordinate along a stage stays in any interval containing its two endpoint values. -/
private theorem stageLine_interval (K : ℕ) (x ω : Lattice4) (m : ℕ) (s : Fin 4) (r : ℤ)
    (hr : (0 ≤ r ∧ r ≤ stageLength K x ω m s) ∨ (stageLength K x ω m s ≤ r ∧ r ≤ 0))
    (i : Fin 4) {a b : ℤ} (hu : a ≤ dyadicPathPoint K x ω m i ∧ dyadicPathPoint K x ω m i ≤ b)
    (hv : a ≤ dyadicPathPoint K x ω (m + 1) i ∧ dyadicPathPoint K x ω (m + 1) i ≤ b) :
    a ≤ (stageStart K x ω m s + r • basisVector s) i ∧ (stageStart K x ω m s + r • basisVector s) i ≤ b := by
  simp only [stageStart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVector_apply, staircasePoint]
  by_cases hi : i = s
  · subst i; simp only [lt_irrefl, if_false, if_true, mul_one]; unfold stageLength at hr
    rcases hr with hr | hr <;> constructor <;> omega
  · simp only [hi, if_false, mul_zero, add_zero]; split_ifs
    · exact hv
    · exact hu
theorem stageLine_mem {P : Finset Lattice4} (hP : IsFilledToward l c P) {x : Lattice4} (hx : x ∈ P)
    {ω : Lattice4} (hω : ω ∈ cornerCube l c) (m : ℕ) (s : Fin 4) (r : ℤ)
    (hr : (0 ≤ r ∧ r ≤ stageLength (dyadicDepth l) x ω m s) ∨ (stageLength (dyadicDepth l) x ω m s ≤ r ∧ r ≤ 0)) :
    stageStart (dyadicDepth l) x ω m s + r • basisVector s ∈ P := hP.2.2 x hx ω hω _ fun i =>
    stageLine_interval _ x ω m s r hr i (dyadicPathPoint_between _ x ω m i) (dyadicPathPoint_between _ x ω (m + 1) i)
theorem stageBond_mem {P : Finset Lattice4} (hP : IsFilledToward l c P) {x : Lattice4} (hx : x ∈ P)
    {ω : Lattice4} (hω : ω ∈ cornerCube l c) (m : ℕ) (s : Fin 4) (r : ℤ) (hr : r ∈ Finset.Ico (0 : ℤ)
    (stageLength (dyadicDepth l) x ω m s) ∨ r ∈ Finset.Ico (stageLength (dyadicDepth l) x ω m s) (0 : ℤ)) :
    stageBond (dyadicDepth l) x ω m s r ∈ bondsOf P := by
  obtain ⟨h1, h2⟩ := segment_bounds_of_mem_Ico hr
  have a := stageLine_mem hP hx hω m s r h1
  have b := stageLine_mem hP hx hω m s (r + 1) h2
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, Finset.mem_univ _⟩, ?_⟩
  simp only [stageBond]; rwa [add_smul, one_smul, ← add_assoc] at b
theorem stagePlaquette_mem {P : Finset Lattice4} (hP : IsFilledToward l c P) {x : Lattice4}
    (hx : x ∈ P) {k : Fin 4} (hx' : x + basisVector k ∈ P) {ω : Lattice4}
    (hω : ω ∈ cornerCube l c) (m : ℕ) (s : Fin 4) (hs : s ≠ k)
    (h1 : stageOffset k (pathOffset (dyadicDepth l) x ω k m) (pathOffset (dyadicDepth l) x ω k (m + 1)) s = 1)
    (r : ℤ) (hr : r ∈ Finset.Ico (0 : ℤ) (stageLength (dyadicDepth l) x ω m s) ∨
      r ∈ Finset.Ico (stageLength (dyadicDepth l) x ω m s) (0 : ℤ)) :
    stagePlaquette (dyadicDepth l) x ω m s k r ∈ orientedPlaquettesOf P := by
  obtain ⟨g1, g2⟩ := segment_bounds_of_mem_Ico hr
  set K := dyadicDepth l
  have hstart : stageStart K (x + basisVector k) ω m s = stageStart K x ω m s + basisVector k := by
    simp only [stageStart]
    rw [dyadicPathPoint_add_basisVector K x ω k m, dyadicPathPoint_add_basisVector K x ω k (m + 1),
      staircasePoint_add_basisVector, h1, one_smul]
  have hlen : stageLength K (x + basisVector k) ω m s = stageLength K x ω m s := by
    simp only [stageLength]
    rw [dyadicPathPoint_add_basisVector K x ω k m, dyadicPathPoint_add_basisVector K x ω k (m + 1)]
    simp [basisVector_apply, hs]
  have a := stageLine_mem hP hx hω m s r g1
  have b := stageLine_mem hP hx hω m s (r + 1) g2
  have a' := stageLine_mem hP hx' hω m s r (by rw [hlen]; exact g1)
  have b' := stageLine_mem hP hx' hω m s (r + 1) (by rw [hlen]; exact g2)
  rw [hstart] at a' b'; rw [add_smul, one_smul, ← add_assoc] at b b'
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, Finset.mem_univ _⟩, hs, b, ?_, ?_⟩
  · simp only [stagePlaquette]
    have e : stageStart K x ω m s + r • basisVector s + basisVector k =
        stageStart K x ω m s + basisVector k + r • basisVector s := by abel
    rwa [e]
  · simp only [stagePlaquette]
    have e : stageStart K x ω m s + r • basisVector s + basisVector s + basisVector k =
        stageStart K x ω m s + basisVector k + r • basisVector s + basisVector s := by abel
    rwa [e]
theorem abs_stage_mean_le (l : ℕ) (hl : 1 ≤ l) (c x z : Lattice4) (P : Finset Lattice4) (T : Lattice4 → ℕ → Fin 4 → ℝ)
    (ht : x ∈ P → ∀ ω ∈ cornerCube l c, ∀ m, m ≤ dyadicDepth l → ∀ s, |T ω m s| ≤
      if StageHits (dyadicDepth l) x z s m ω ∧ supNorm (x - z) ≤ 2 ^ m then 1 else 0) :
    |if x ∈ P then 1 / ((cornerCube l c).card : ℝ) * ∑ ω ∈ cornerCube l c,
      ∑ m ∈ Finset.range (dyadicDepth l + 1), ∑ s, T ω m s else 0| ≤
        8 * 1296 ^ 3 * cubicKernel (x - z) := by
  by_cases hx : x ∈ P
  case neg =>
    rw [if_neg hx, abs_zero]; exact mul_nonneg (by norm_num) (PowerWeightKernel.cubicKernel_nonneg _)
  have hT := ht hx
  set K := dyadicDepth l
  set n : ℝ := ((cornerCube l c).card : ℝ) with hn
  have hn0 : 0 < n := cornerCube_card_pos l c hl
  rw [if_pos hx, abs_mul, abs_of_nonneg (by positivity), Finset.sum_comm]
  set ρ := supNorm (x - z) with hρ
  have hone (m) (hm : m ∈ Finset.range (K + 1)) (s) : ∑ ω ∈ cornerCube l c, |T ω m s| ≤
      n * (1296 ^ 3 * if ρ ≤ 2 ^ m then (1 / 8 : ℝ) ^ m else 0) := by
    rw [Finset.mem_range] at hm; by_cases hnear : ρ ≤ 2 ^ m
    · rw [if_pos hnear]
      calc _ ≤ ∑ ω ∈ cornerCube l c, if StageHits K x z s m ω then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun ω hω => ?_; simpa only [hnear, and_true] using hT ω hω m (by omega) s
        _ = (((cornerCube l c).filter fun ω => StageHits K x z s m ω).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ n * (1296 / 2 ^ m) ^ 3 := card_filter_stageHits_le l hl c x z s m (by omega)
        _ = _ := by
            congr 1; rw [div_pow, ← pow_mul, mul_comm m 3, pow_mul, one_div_pow]
            norm_num; ring
    · rw [if_neg hnear, mul_zero, mul_zero]; refine Finset.sum_nonpos fun ω hω => ?_
      simpa only [hnear, and_false, if_false] using hT ω hω m (by omega) s
  have hsc := sum_dyadic_scales_le ρ (K + 1)
  calc _ ≤ 1 / n * ∑ m ∈ Finset.range (K + 1), ∑ s : Fin 4,
        n * (1296 ^ 3 * if ρ ≤ 2 ^ m then (1 / 8 : ℝ) ^ m else 0) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun m hm => ?_; rw [Finset.sum_comm]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (hone m hm s)
    _ = 4 * 1296 ^ 3 * ∑ m ∈ Finset.range (K + 1), (if ρ ≤ 2 ^ m then (1 / 8 : ℝ) ^ m else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp
        norm_num; ring
    _ ≤ 4 * 1296 ^ 3 * (2 * (1 / ((max 1 ρ : ℕ) : ℝ) ^ 3)) := by gcongr
    _ = _ := by simp only [cubicKernel, hρ]; ring
end Assembly
-- Kernels
open Classical
def pathKernel (l : ℕ) (c : Lattice4) (P : Finset Lattice4) (x : Lattice4) (b : Lattice4 × Fin 4) : ℝ :=
  if x ∈ P then 1 / ((cornerCube l c).card : ℝ) * ∑ ω ∈ cornerCube l c,
    ∑ m ∈ Finset.range (dyadicDepth l + 1), ∑ s : Fin 4,
      lineCoefficient (stageBond (dyadicDepth l) x ω m s) (stageLength (dyadicDepth l) x ω m s) b
  else 0
def stripCoefficient (K : ℕ) (x : Lattice4) (k : Fin 4) (ω : Lattice4) (m : ℕ) (s : Fin 4)
    (p : Lattice4 × Fin 4 × Fin 4) : ℝ :=
  if s = k then 0 else
    -(stageOffset k (pathOffset K x ω k m) (pathOffset K x ω k (m + 1)) s : ℝ) *
      lineCoefficient (stagePlaquette K x ω m s k) (stageLength K x ω m s) p
def curlKernel (l : ℕ) (c : Lattice4) (P : Finset Lattice4) (b : Lattice4 × Fin 4) (p : Lattice4 × Fin 4 × Fin 4) : ℝ :=
  if b.1 ∈ P then 1 / ((cornerCube l c).card : ℝ) * ∑ ω ∈ cornerCube l c,
    ∑ m ∈ Finset.range (dyadicDepth l + 1), ∑ s : Fin 4, stripCoefficient (dyadicDepth l) b.1 b.2 ω m s p
  else 0
private theorem abs_stageLineCoefficient_le {ι : Type} [DecidableEq ι]
    {P : Finset Lattice4} {l : ℕ} {c x : Lattice4} (hl : 1 ≤ l)
    (hP : IsFilledToward l c P) (hx : x ∈ P) {ω : Lattice4} (hω : ω ∈ cornerCube l c)
    (m : ℕ) (s : Fin 4) (dir : ι) (a : Lattice4 × ι) :
    |lineCoefficient (fun r => (stageStart (dyadicDepth l) x ω m s + r • basisVector s, dir))
        (stageLength (dyadicDepth l) x ω m s) a| ≤
      if StageHits (dyadicDepth l) x a.1 s m ω ∧ supNorm (x - a.1) ≤ 2 ^ m then 1 else 0 := by
  -- The site alone determines the step, for both bonds and plaquettes.
  refine abs_lineCoefficient_le _ ?_ _ _ _ ?_
  · exact fun _ _ he => translate_line_injective _ s (congrArg Prod.fst he)
  intro r hr ha; obtain ⟨hbound, -⟩ := segment_bounds_of_mem_Ico hr
  have hloc : a.1 = stageStart (dyadicDepth l) x ω m s + r • basisVector s := congrArg Prod.fst ha
  refine ⟨@fun j hj => ?_, ?_⟩
  · rw [hloc]; simp [stageStart, basisVector_apply, hj]
  · rw [hloc, supNorm_le_iff]; intro i
    have near (g : ℕ) (hg : g ≤ m + 1) := abs_le.mp (dyadicPathPoint_near l hl c x (hP.2.1 x hx) ω hω m g hg i)
    have hu := near m (Nat.le_succ m); have hv := near (m + 1) le_rfl
    have h := stageLine_interval (dyadicDepth l) x ω m s r hbound i
      (a := x i - ((2 ^ m : ℕ) : ℤ)) (b := x i + ((2 ^ m : ℕ) : ℤ)) (by omega) (by omega)
    rw [Pi.sub_apply, abs_le]
    constructor <;> omega
theorem abs_pathKernel_le {P : Finset Lattice4} {l : ℕ} {c : Lattice4} (hl : 1 ≤ l)
    (hP : IsFilledToward l c P) (x : Lattice4) (b : Lattice4 × Fin 4) :
    |pathKernel l c P x b| ≤ 8 * 1296 ^ 3 * cubicKernel (x - b.1) := by
  apply abs_stage_mean_le l hl c x b.1 P
  exact fun hx ω hω m _ s => abs_stageLineCoefficient_le hl hP hx hω m s s b
theorem abs_curlKernel_le {P : Finset Lattice4} {l : ℕ} {c : Lattice4} (hl : 1 ≤ l)
    (hP : IsFilledToward l c P) (b : Lattice4 × Fin 4) (p : Lattice4 × Fin 4 × Fin 4) :
    |curlKernel l c P b p| ≤ 8 * 1296 ^ 3 * cubicKernel (b.1 - p.1) := by
  apply abs_stage_mean_le l hl c b.1 p.1 P; intro hx ω hω m _ s; unfold stripCoefficient
  by_cases hsk : s = b.2
  · rw [if_pos hsk, abs_zero]
    split_ifs <;> norm_num
  · rw [if_neg hsk, abs_mul, abs_neg]
    have hs : |(stageOffset b.2 (pathOffset (dyadicDepth l) b.1 ω b.2 m)
        (pathOffset (dyadicDepth l) b.1 ω b.2 (m + 1)) s : ℝ)| ≤ 1 := by
      rcases stageOffset_mem b.2 _ _ (pathOffset_mem (dyadicDepth l) b.1 ω b.2 m)
        (pathOffset_mem (dyadicDepth l) b.1 ω b.2 (m + 1)) s with h | h <;>
        rw [h] <;> simp
    refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
    exact abs_stageLineCoefficient_le hl hP hx hω m s (s, b.2) p
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem smul_triple_sum_comm {ι : Type} (Ω : Finset Lattice4) (M : Finset ℕ)
    (B : Finset ι) (L : Lattice4 → ℕ → Fin 4 → ι → ℝ) (f : ι → E) (a : ℝ) :
    ∑ b ∈ B, (a * ∑ ω ∈ Ω, ∑ m ∈ M, ∑ s, L ω m s b) • f b = a • ∑ ω ∈ Ω, ∑ m ∈ M, ∑ s, ∑ b ∈ B, L ω m s b • f b := by
  simp only [mul_smul, Finset.sum_smul, Finset.smul_sum]
  simp_rw [Finset.sum_comm (s := B) (t := Ω), Finset.sum_comm (s := B) (t := M),
    Finset.sum_comm (s := B) (t := Finset.univ (α := Fin 4))]
theorem randomPathMean_eq_sum {P : Finset Lattice4} {l : ℕ} {c : Lattice4}
    (hP : IsFilledToward l c P) (w : Lattice4 → Fin 4 → E) (x : Lattice4) (hx : x ∈ P) :
    randomPathMean l c w x = ∑ b ∈ bondsOf P, pathKernel l c P x b • w b.1 b.2 := by
  simp only [pathKernel, if_pos hx]
  rw [smul_triple_sum_comm (cornerCube l c) (Finset.range (dyadicDepth l + 1)) (bondsOf P)
    (fun ω m s b => lineCoefficient (stageBond (dyadicDepth l) x ω m s) (stageLength (dyadicDepth l) x ω m s) b)
    (fun b => w b.1 b.2)]
  unfold randomPathMean; congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  rw [sum_lineCoefficient_smul _ _ _ _ fun r hr => stageBond_mem hP hx hω m s r hr]; rfl
private theorem cornerCube_mean_const {l : ℕ} (hl : 1 ≤ l) (c : Lattice4) (v : E) :
    v = (1 / ((cornerCube l c).card : ℝ)) • ∑ _ω ∈ cornerCube l c, v := by
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel (cornerCube_card_pos l c hl).ne', one_smul]
theorem curl_add_randomPathMean_sub_eq_sum {P : Finset Lattice4} {l : ℕ} {c : Lattice4}
    (hl : 1 ≤ l) (hP : IsFilledToward l c P) (w : Lattice4 → Fin 4 → E) (x : Lattice4) (k : Fin 4) (hx : x ∈ P)
    (hx' : x + basisVector k ∈ P) : w x k + (randomPathMean l c w (x + basisVector k) - randomPathMean l c w x) =
    ∑ p ∈ orientedPlaquettesOf P, curlKernel l c P (x, k) p • plaquetteCurl w p.1 p.2.1 p.2.2 := by
  simp only [curlKernel, if_pos hx]
  rw [smul_triple_sum_comm (cornerCube l c) (Finset.range (dyadicDepth l + 1)) (orientedPlaquettesOf P)
    (fun ω m s p => stripCoefficient (dyadicDepth l) x k ω m s p) (fun p => plaquetteCurl w p.1 p.2.1 p.2.2)]
  unfold randomPathMean
  nth_rw 1 [cornerCube_mean_const hl c (w x k)]
  rw [← smul_sub, ← smul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_; rw [← add_sub_assoc, dyadicPathSum_strip w _ x ω k]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  if hs : s = k then simp [stripCoefficient, hs] else ?neg
  · rw [if_neg hs]; simp only [stripCoefficient, if_neg hs]
    rcases stageOffset_mem k _ _ (pathOffset_mem (dyadicDepth l) x ω k m)
      (pathOffset_mem (dyadicDepth l) x ω k (m + 1)) s with h | h
    · exact h.symm ▸ (by simp)
    · rw [h]; simp only [Int.cast_one, neg_mul, one_mul, neg_smul, one_smul, Finset.sum_neg_distrib]
      rw [sum_lineCoefficient_smul _ _ _ (fun p => plaquetteCurl w p.1 p.2.1 p.2.2)
        fun r hr => stagePlaquette_mem hP hx hx' hω m s hs h r hr]
      rfl
theorem sub_endpointMean_eq {l : ℕ} {c : Lattice4} (hl : 1 ≤ l) (φ : Lattice4 → E) (x : Lattice4) :
    φ x - endpointMean l c φ = - randomPathMean l c (latticeDifference φ) x := by
  unfold randomPathMean endpointMean
  nth_rw 1 [cornerCube_mean_const hl c (φ x)]
  rw [← smul_sub, ← smul_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun ω hω => ?_
  rw [dyadicPathSum_latticeDifference _ φ x ω]; abel
end StaircaseHomotopy
theorem randomStaircaseHomotopy : randomStaircaseHomotopyStatement := by
  refine ⟨8 * 1296 ^ 3, by norm_num, fun l c P hl hP => ?_⟩
  refine ⟨StaircaseHomotopy.curlKernel l c P, StaircaseHomotopy.pathKernel l c P,
    ⟨fun b p => StaircaseHomotopy.abs_curlKernel_le hl hP b p,
    fun x b => StaircaseHomotopy.abs_pathKernel_le hl hP x b,
    fun w x hx => StaircaseHomotopy.randomPathMean_eq_sum hP w x hx,
    fun w x i hx hx' => StaircaseHomotopy.curl_add_randomPathMean_sub_eq_sum hl hP w x i hx hx',
    fun φ x _ => StaircaseHomotopy.sub_endpointMean_eq hl φ x⟩⟩

namespace PowerWeightKernel
variable {N : ℕ} (R : ℕ) (p : Lattice4)
private abbrev radius (N : ℕ) (p x : Lattice4) : ℝ := clippedRadius N p x
private abbrev tilt (N : ℕ) (p : Lattice4) (t : ℝ) (x y : Lattice4) :=
  cubicKernel (x - y) * (radius N p x / radius N p y) ^ t
private theorem triangle (x y z : Lattice4) : supNorm (x - z) ≤ supNorm (x - y) + supNorm (y - z) := by
  simpa using LatticePaths.supNorm_add_le (x - y) (y - z)
private theorem radius_le (N : ℕ) (x y : Lattice4) : clippedRadius N p x ≤ clippedRadius N p y + supNorm (x - y) := by
  have := triangle x y p
  unfold clippedRadius; omega
private theorem ksym (x y : Lattice4) : cubicKernel (x - y) = cubicKernel (y - x) := by
  simp only [cubicKernel, supNorm_sub_comm x y]
private theorem rpow_le_cube {a b t : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (h : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 3) : a ^ t ≤ b ^ 3 := by
  refine (Real.rpow_le_rpow ha h ht).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le hb ht').trans_eq (by norm_cast)
private theorem radius_pos (hN : 1 ≤ N) (x : Lattice4) : 0 < radius N p x := by
  exact_mod_cast (show 0 < clippedRadius N p x from le_min hN (le_max_left _ _))
private theorem far_pointwise (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3)
    (x y : Lattice4) (k : ℕ) (hd : clippedRadius N p y ≤ k * max 1 (supNorm (x - y))) :
    tilt N p t x y ≤ ((k : ℝ) + 1) ^ 3 / radius N p y ^ 3 := by
  let d : ℝ := ((max 1 (supNorm (x - y)) : ℕ) : ℝ)
  have hy := radius_pos p hN y
  have hd0 : 0 < d := by unfold d; positivity
  have hx : radius N p x ≤ (k + 1 : ℝ) * d := by
    unfold d
    exact_mod_cast (show clippedRadius N p x ≤ (k + 1) * max 1 (supNorm (x - y)) by
      rw [add_mul, one_mul]; have := radius_le p N x y; omega)
  have h : radius N p y ≤ (k + 1 : ℝ) * d := by
    unfold d
    exact_mod_cast (show clippedRadius N p y ≤ (k + 1) * max 1 (supNorm (x - y)) by rw [add_mul]; omega)
  refine (mul_le_mul_of_nonneg_left (rpow_le_cube (div_nonneg (radius_pos p hN x).le hy.le)
    ((one_le_div hy).mpr h) (div_le_div_of_nonneg_right hx hy.le) ht ht') (cubicKernel_nonneg _)).trans_eq ?_
  change 1 / d ^ 3 * _ = _; field_simp
private def rowCost (R : ℕ) := 8 * 161 * (2 * R + 4 : ℝ)
private theorem rowCost_pos : 0 < rowCost R := by unfold rowCost; positivity
/-- On 3 rₓ ≤ 4 rᵧ the tilt is dominated by a single damped kernel at scale (2R+4)rₓ. -/
private theorem outside_le (hN : 1 ≤ N) (x : Lattice4) {t : ℝ} (ht : 3 / 2 ≤ t) (ht' : t ≤ 3)
    (S : Finset Lattice4) (hS : ∀ y ∈ S, supNorm (x - y) ≤ R * N) (hs : ∀ y ∈ S,
    3 * clippedRadius N p x ≤ 4 * clippedRadius N p y) : ∑ y ∈ S, tilt N p t x y ≤ rowCost R * radius N p x := by
  have hx := radius_pos p hN x
  let A := (2 * (R : ℝ) + 4) * radius N p x
  have hA : 0 < A := by unfold A; positivity
  have mass := damped_mass x S (inv_pos.mpr hA).le; rw [← div_eq_mul_inv, div_le_iff₀ hA] at mass
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left mass (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by unfold rowCost A; ring))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
  let d := max 1 (supNorm (y - x))
  have hd : 3 * d ≤ 2 * (2 * R + 4) * clippedRadius N p y := by
    have h1 := hS y hy
    have h2 := triangle x p y; rw [supNorm_sub_comm p y] at h2
    have h3 := hs y hy; unfold d
    rw [supNorm_sub_comm y x, mul_add, add_mul, ← mul_assoc 2 2, mul_assoc (2 * 2) R]
    by_cases h : 3 * N ≤ 4 * clippedRadius N p y
    · have hle := Nat.mul_le_mul_left R h
      rw [mul_left_comm R 3, mul_left_comm R 4] at hle; omega
    · unfold clippedRadius at h h3 ⊢; omega
  let z := 1 + A⁻¹ * (d : ℝ); have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hy' := radius_pos p hN y
  have hratio : z * (radius N p x / radius N p y) ≤ 2 := by
    have h1 : 3 * radius N p x ≤ 4 * radius N p y := by exact_mod_cast hs y hy
    have h2 : 3 * (d : ℝ) ≤ 2 * (2 * R + 4 : ℝ) * radius N p y := by exact_mod_cast hd
    unfold z A; field_simp
    linarith only [h2, mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * R + 4 by positivity)]
  have hpow := rpow_le_cube (by positivity) (by norm_num) hratio (by linarith) ht'
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  have hl : Real.sqrt z ^ 3 ≤ z ^ t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ z)]
    exact Real.rpow_le_rpow_of_exponent_le hz (by push_cast; linarith)
  have hyx := cubicKernel_nonneg (y - x)
  unfold tilt; rw [ksym x y]; change _ ≤ 8 * (cubicKernel (y - x) / Real.sqrt z ^ 3)
  rw [mul_div_left_comm]; refine mul_le_mul_of_nonneg_left ?_ hyx
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (div_nonneg hx.le hy'.le) _)).trans
    (hpow.trans_eq (by norm_num))
private theorem row_le (hN : 1 ≤ N) (x : Lattice4) (S : Finset Lattice4) (hS : ∀ y ∈ S, supNorm (x - y) ≤ R * N)
    {t : ℝ} (ht : 3 / 2 ≤ t) (ht' : t ≤ 3) : ∑ y ∈ S, tilt N p t x y ≤ (5184 + rowCost R) * radius N p x := by
  set r := clippedRadius N p x
  have hr : 1 ≤ r := le_min hN (le_max_left _ _)
  let P y := 4 * clippedRadius N p y < 3 * r
  have hs (y) (hy : y ∈ S.filter P) : supNorm (y - p) ≤ r ∧ clippedRadius N p y = max 1 (supNorm (y - p)) ∧
      clippedRadius N p y ≤ 3 * max 1 (supNorm (x - y)) := by
    have h := (Finset.mem_filter.mp hy).2; unfold P at h
    have he : r ≤ N := min_le_left _ _
    have hd : r ≤ clippedRadius N p y + supNorm (x - y) := radius_le p N x y
    unfold clippedRadius at h hd ⊢; omega
  rw [← Finset.sum_filter_add_sum_filter_not S P, add_mul]
  refine add_le_add ?_ (outside_le R p hN x ht ht' _ (fun y hy => hS y (Finset.mem_filter.mp hy).1)
    (fun y hy => le_of_not_gt (Finset.mem_filter.mp hy).2))
  have hc := sum_cube_le p (S.filter P) r hr (fun y hy => (hs y hy).1)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 64)).trans_eq (by unfold radius r; ring))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨_, he, hd⟩ := hs y hy; refine (far_pointwise p hN (by linarith : 0 ≤ t) ht' x y 3 hd).trans_eq ?_
  unfold cubicKernel; rw [← he]
  unfold radius; norm_num [div_eq_mul_inv]
private theorem tilt_nonneg (hN : 1 ≤ N) (t : ℝ) (x y : Lattice4) : 0 ≤ tilt N p t x y :=
  mul_nonneg (cubicKernel_nonneg (x - y)) (Real.rpow_nonneg (div_nonneg (radius_pos p hN x).le (radius_pos p hN y).le) _)
-- Cauchy–Schwarz leaves the transpose of the same kernel with a fixed power.
private theorem cauchy (hN : 1 ≤ N) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (g : Lattice4 → ℝ)
    (x : Lattice4) (D : Finset Lattice4) (hD : ∀ y ∈ D, supNorm (x - y) ≤ R * N) :
    (∑ y ∈ D, tilt N p (-θ) x y * g y) ^ 2 ≤ (5184 + rowCost R) * radius N p x *
      ∑ y ∈ D, tilt N p (7 / 4) y x * g y ^ 2 := by
  let t := 7 / 4 - 2 * θ
  have ht : 3 / 2 ≤ t ∧ t ≤ 3 := by unfold t; constructor <;> linarith [(abs_le.mp hθ).1, (abs_le.mp hθ).2]
  have hrow := row_le R p hN x D hD ht.1 ht.2
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun y _ => tilt_nonneg p hN t x y)
    (fun y _ => mul_nonneg (tilt_nonneg p hN (7 / 4) y x) (sq_nonneg (g y))) ?_).trans ?_
  · intro y _; have hd := div_pos (radius_pos p hN x) (radius_pos p hN y)
    unfold tilt
    have hinv : radius N p y / radius N p x = (radius N p x / radius N p y)⁻¹ := by rw [inv_div]
    rw [ksym y x, hinv, ← Real.rpow_neg_eq_inv_rpow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hd.le]
    apply le_of_eq
    have he : (radius N p x / radius N p y) ^ (-θ * (2 : ℕ)) =
        (radius N p x / radius N p y) ^ t * (radius N p x / radius N p y) ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hd]; congr 1; unfold t
      push_cast; ring
    rw [he]; ring
  · exact mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun y _ =>
      mul_nonneg (tilt_nonneg p hN _ y x) (sq_nonneg _))
private theorem near_pointwise (hN : 1 ≤ N) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (x y : Lattice4)
    (hd : 2 * supNorm (x - y) < clippedRadius N p x) : tilt N p (-θ) x y ≤ cubicKernel (x - y) * 2 := by
  have hx := radius_pos p hN x; have hy := radius_pos p hN y
  have h := radius_le p N y x; rw [supNorm_sub_comm y x] at h
  refine mul_le_mul (le_refl (cubicKernel (x - y))) ?_ (by positivity) (cubicKernel_nonneg _)
  have aux {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2 * b) (ht : 0 ≤ t) (ht' : t ≤ 1) : (a / b) ^ t ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hb).mpr hab) ht).trans
      (Real.rpow_le_self_of_one_le (by norm_num) ht')
  rcases le_total θ 0 with h' | h'
  · refine aux hx hy ?_ (by linarith) (by linarith [(abs_le.mp hθ).1])
    exact_mod_cast (show clippedRadius N p x ≤ 2 * clippedRadius N p y by
      have := radius_le p N x y
      omega)
  · rw [Real.rpow_neg_eq_inv_rpow, inv_div]; refine aux hy hx ?_ h' (by linarith [(abs_le.mp hθ).2])
    exact_mod_cast (show clippedRadius N p y ≤ 2 * clippedRadius N p x by omega)
end PowerWeightKernel
open PowerWeightKernel in
theorem powerWeightKernelStatement_of_hardyLittlewoodSobolev : powerWeightKernelStatement := by
  obtain ⟨CH, hCH, hH4⟩ := hardyLittlewoodSobolev
  intro R; let C := 5184 + rowCost R; have hC : 0 < C := add_pos (by norm_num) (rowCost_pos R)
  let J := 4 ^ 4 * CH + 108 * C * C ^ 2 + C ^ 2
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨1 + J, by positivity, fun N p θ D E w f A hN hθ hA hD hw => ?_⟩; let r := radius N p
  let g y := |w y * f y|
  let T (x) := ∑ y ∈ D, tilt N p (-θ) x y * g y; let B := ∑ y ∈ D, g y ^ 2
  have hr (x) : 0 < r x := radius_pos p hN x; have hg (y) : 0 ≤ g y := abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun y _ => sq_nonneg _
  have h2 : ∑ x ∈ E, (T x / r x) ^ 2 ≤ C ^ 2 * B := by
    calc _ ≤ ∑ x ∈ E, ∑ y ∈ D, tilt N p (11 / 4) y x * (C * g y ^ 2 / r y) := by
          refine Finset.sum_le_sum fun x hx => ?_; rw [div_pow]
          refine (div_le_div_of_nonneg_right (cauchy R p hN hθ g x D (hD x hx)) (sq_nonneg _)).trans_eq ?_
          rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_
          change C * r x * (cubicKernel (y - x) * (r y / r x) ^ (7 / 4 : ℝ) * g y ^ 2) / r x ^ 2 =
            cubicKernel (y - x) * (r y / r x) ^ (11 / 4 : ℝ) * _
          rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.rpow_add (div_pos (hr y) (hr x)), Real.rpow_one]
          have hx := hr x; have hy := hr y
          field_simp
      _ ≤ _ := by
          rw [Finset.sum_comm]; unfold B; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y hyE => ?_; rw [← Finset.sum_mul]
          have hy := hr y
          refine (mul_le_mul_of_nonneg_right
            (row_le R p hN y E (fun x hx => by rw [supNorm_sub_comm]; exact hD x hx y hyE)
              (t := 11 / 4) (by norm_num) (by norm_num))
            (by positivity : 0 ≤ C * g y ^ 2 / r y)).trans_eq ?_
          change C * r y * _ = _; field_simp
  have h4 (x) (hxe : x ∈ E) : T x ^ 4 ≤ 4 ^ 4 * (∑ y ∈ D, cubicKernel (x - y) * g y) ^ 4 +
      108 * C * B * (T x / r x) ^ 2 := by
    let U := ∑ y ∈ D, cubicKernel (x - y) * g y
    have hT0 : 0 ≤ T x := Finset.sum_nonneg fun y _ => mul_nonneg (tilt_nonneg p hN _ x y) (hg y)
    rcases le_or_gt (T x) (4 * U) with h | h
    · rw [← mul_pow]; exact (pow_le_pow_left₀ hT0 h 4).trans (le_add_of_nonneg_right (by positivity))
    let P y := 2 * supNorm (x - y) < clippedRadius N p x; let S := D.filter fun y => ¬ P y
    have hn : ∑ y ∈ D with P y, tilt N p (-θ) x y * g y ≤ 2 * U := by
      unfold U; rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P D)
        (fun y _ _ => mul_nonneg (by norm_num) (mul_nonneg (cubicKernel_nonneg _) (hg y))))
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← mul_assoc (2 : ℝ) (cubicKernel (x - y)) (g y), mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (near_pointwise p hN hθ x y (Finset.mem_filter.mp hy).2) (hg y)
    have hfar : T x ≤ 2 * ∑ y ∈ S, tilt N p (-θ) x y * g y := by
      have hd : T x = (∑ y ∈ D with P y, tilt N p (-θ) x y * g y) +
          ∑ y ∈ S, tilt N p (-θ) x y * g y := (Finset.sum_filter_add_sum_filter_not D P _).symm
      linarith
    have hx := hr x
    have hh : ∑ y ∈ S, tilt N p (7 / 4) y x * g y ^ 2 ≤ 27 / r x ^ 3 * B := by
      refine (Finset.sum_le_sum (g := fun y => 27 / r x ^ 3 * g y ^ 2) fun y hy => mul_le_mul_of_nonneg_right
        (by
          have hd : clippedRadius N p x ≤ 2 * supNorm (x - y) := le_of_not_gt (Finset.mem_filter.mp hy).2
          convert far_pointwise p hN (by norm_num : (0 : ℝ) ≤ 7 / 4) (by norm_num) y x 2
            (by rw [supNorm_sub_comm y x]; omega) using 1 <;> norm_num [r]) (sq_nonneg (g y))).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => sq_nonneg _)) (by positivity)
    have hsq : T x ^ 2 ≤ 4 * (C * r x * (27 / r x ^ 3 * B)) := by
      refine (pow_le_pow_left₀ hT0 hfar 2).trans ?_; rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left ((cauchy R p hN hθ g x S
        (fun y hy => hD x hxe y (Finset.mem_filter.mp hy).1)).trans
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * r x))) (by norm_num)
    refine le_add_of_nonneg_of_le (by positivity) ?_; rw [show T x ^ 4 = T x ^ 2 * T x ^ 2 by ring]
    refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq ?_; field_simp; ring
  have hfour : ∑ x ∈ E, T x ^ 4 ≤ J * B ^ 2 := by
    unfold J; refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have sites (S : Finset Lattice4) : BoundedMultiplicity S id :=
      ⟨S, fun f hf => le_mul_of_one_le_left (Finset.sum_nonneg fun x _ => hf x) (by norm_num)⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (hH4 (sites D) (sites E) g hg) (by norm_num : (0 : ℝ) ≤ 4 ^ 4))
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 108 * C * B))).trans ?_
    change 4 ^ 4 * (CH * B ^ 2) + _ ≤ _; nlinarith only [sq_nonneg (C * B)]
  intro U
  have point (x) (hx : x ∈ E) : |w x * U x| ≤ A * T x := by
    unfold U T; rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    have he : radialPowerWeight N p θ x = (r x / r y) ^ (-θ) * radialPowerWeight N p θ y := by
      change (r x / N) ^ (-θ) = _ * (r y / N) ^ (-θ)
      rw [← Real.mul_rpow (div_pos (hr x) (hr y)).le (div_nonneg (hr y).le (by positivity)),
        div_mul_div_cancel₀ (hr y).ne']
    have comp := hw x hx y hy; rw [he, ← mul_assoc, mul_right_comm _ (radialPowerWeight N p θ y)] at comp
    have hy0 : 0 < radialPowerWeight N p θ y := Real.rpow_pos_of_pos (div_pos (hr y) (by positivity)) _
    have hxy := le_of_mul_le_mul_right comp hy0
    change |w x * (cubicKernel (x - y) * f y)| ≤ A * (cubicKernel (x - y) * (r x / r y) ^ (-θ) * |w y * f y|)
    rw [abs_mul, abs_mul, abs_of_nonneg (cubicKernel_nonneg (x - y)), abs_mul]
    exact (mul_le_mul_of_nonneg_right hxy (mul_nonneg (cubicKernel_nonneg (x - y)) (abs_nonneg (f y)))).trans_eq (by ring)
  let Y := B ^ (1 / (2 : ℝ))
  have hY2 : Y ^ 2 = B := by rw [show Y = √B from (Real.sqrt_eq_rpow _).symm, Real.sq_sqrt hB]
  have bound (n : ℕ) (hn : 1 ≤ n) (u v : Lattice4 → ℝ) (hu : ∀ x ∈ E, |u x| ≤ A * v x)
      (hv : ∑ x ∈ E, v x ^ (2 * n) ≤ J * B ^ n) :
      (∑ x ∈ E, |u x| ^ ((2 * n : ℕ) : ℝ)) ^ (1 / ((2 * n : ℕ) : ℝ)) ≤ A * (1 + J) * Y := by
    have hC : J ≤ (1 + J) ^ (2 * n) := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by omega))
    have hs : ∑ x ∈ E, |u x| ^ (2 * n) ≤ (A * (1 + J) * Y) ^ (2 * n) := by
      calc
        _ ≤ A ^ (2 * n) * ∑ x ∈ E, v x ^ (2 * n) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun x hx => by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x hx) _
        _ ≤ A ^ (2 * n) * ((1 + J) ^ (2 * n) * B ^ n) :=
          mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hC (by positivity))) (by positivity)
        _ = _ := by rw [mul_pow, mul_pow, pow_mul Y, hY2, mul_assoc]
    simp only [← Real.rpow_natCast] at hs
    have h := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hs
      (by positivity : (0 : ℝ) ≤ 1 / ((2 * n : ℕ) : ℝ))
    rwa [← Real.rpow_mul (by positivity : 0 ≤ A * (1 + J) * Y),
      mul_one_div_cancel (by positivity : ((2 * n : ℕ) : ℝ) ≠ 0), Real.rpow_one] at h
  have ht : ∑ x ∈ E, (T x / r x) ^ 2 ≤ J * B :=
    h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB)
  have he : (∑ y ∈ D, |w y * f y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Y := by simp only [Real.rpow_two, Y, B, g]
  rw [he, mul_assoc (2 : ℝ), two_mul]; refine add_le_add ?_ ?_
  · simpa using bound 2 (by decide) (fun x => w x * U x) T point hfour
  · have hp (x) (hx : x ∈ E) : |w x / r x * U x| ≤ A * (T x / r x) := by
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (hr x), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (point x hx) (hr x).le
    simpa using bound 1 le_rfl (fun x => w x / r x * U x) (fun x => T x / r x) hp (by simpa using ht)
end YangMills.Construction.LatticeFractionalIntegration
end
