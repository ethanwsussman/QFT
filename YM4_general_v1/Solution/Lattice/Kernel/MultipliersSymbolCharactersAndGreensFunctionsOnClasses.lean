import Solution.Foundations.TorusMetric  import Mathlib.Analysis.Fourier.ZMod  set_option autoImplicit false
section  open MeasureTheory  noncomputable section  namespace YangMills.Construction.FourVector
def inner4 (v w : Fin 4 → ℝ) : ℝ := ∑ μ, v μ * w μ
def euclidNorm (v : Fin 4 → ℝ) : ℝ := Real.sqrt (inner4 v v)
theorem exists_coordinate_sq_ge_average (v : Fin 4 → ℝ) : ∃ i, (∑ j, v j ^ 2) / 4 ≤ v i ^ 2 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (show (∑ _i : Fin 4, (∑ j, v j ^ 2) / 4) ≤ ∑ j, v j ^ 2 by
    simp [Finset.sum_const, nsmul_eq_mul]
    <;> linarith); exact ⟨i, hi⟩
open Classical in
def propIndicator (P : Prop) : ℝ := if P then 1 else 0
def kronecker (ν ν' : Fin 4) : ℝ := propIndicator (ν = ν')
end YangMills.Construction.FourVector  end  end  section  open Set  noncomputable section  namespace YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint
abbrev IntegerTorus (n : ℕ) : Type := Fin 4 → ZMod n
section Differences  variable {A R : Type*} [Ring A] [AddCommGroup R]
def unitVector (μ : Fin 4) : Fin 4 → A := Pi.single μ 1
def forwardDiff (μ : Fin 4) (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := fun z => f (z + unitVector μ) - f z
def backwardDiff (μ : Fin 4) (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := fun z => f z - f (z - unitVector μ)
def discreteLaplacian (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := -∑ μ, backwardDiff μ (forwardDiff μ f)
def discreteLaplacianLinear (K : Type*) [Semiring K] [Module K R] : ((Fin 4 → A) → R) →ₗ[K] (Fin 4 → A) → R where
  toFun := discreteLaplacian
  map_add' f g := funext fun z => by simp only [discreteLaplacian, backwardDiff, forwardDiff, Pi.neg_apply, Finset.sum_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← neg_add]; congr 1; exact Finset.sum_congr rfl fun μ _ => by abel
  map_smul' c f := by funext z; simp only [discreteLaplacian, backwardDiff, forwardDiff, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_neg, smul_sub]
end Differences
def laplacianSymbol (k : Fin 4 → ℝ) : ℝ := ∑ μ, 4 * Real.sin (k μ / 2) ^ 2
def wavePairing (k : Fin 4 → ℝ) (z : Fin 4 → ℤ) : ℝ := ∑ μ, k μ * (z μ : ℝ)
def expWave (k : Fin 4 → ℝ) (z : Fin 4 → ℤ) : ℂ := Complex.exp (Complex.I * (wavePairing k z : ℝ))
def momentumSet (n : ℕ) : Set (Fin 4 → ℝ) := {k | (∃ N : Fin 4 → ℤ, ∀ μ, k μ = 2 * Real.pi / n * (N μ : ℝ)) ∧ ∀ μ, k μ ∈ Ioc (-Real.pi) Real.pi}
def residueLift {n : ℕ} (z : IntegerTorus n) : Fin 4 → ℤ := fun μ => ((z μ).val : ℤ)
def zmodClass (n : ℕ) (N : Fin 4 → ℤ) : IntegerTorus n := fun μ => (N μ : ZMod n)
theorem zmodClass_residueLift {n : ℕ} [NeZero n] (z : IntegerTorus n) : zmodClass n (residueLift z) = z := funext fun μ => by simp [zmodClass, residueLift]
def expWaveOnTorus {n : ℕ} (k : Fin 4 → ℝ) (z : IntegerTorus n) : ℂ := expWave k (residueLift z)
def latticeGreenFunction (n : ℕ) (z : IntegerTorus n) : ℂ := (1 / (n : ℂ) ^ 4) * ∑ᶠ k ∈ momentumSet n \ {0}, expWaveOnTorus k z / (laplacianSymbol k : ℂ)
def momentumRange (n : ℕ) : Finset ℤ := Finset.Ioc ((n : ℤ) / 2 - n) ((n : ℤ) / 2)
theorem mem_momentumRange {n : ℕ} {N : ℤ} : N ∈ momentumRange n ↔ -(n : ℤ) < 2 * N ∧ 2 * N ≤ n := by simp only [momentumRange, Finset.mem_Ioc]; omega
def momentumVec (n : ℕ) (N : Fin 4 → ℤ) : Fin 4 → ℝ := fun μ => 2 * Real.pi / n * (N μ : ℝ)
theorem momentumSet_eq_image {n : ℕ} (hn : n ≠ 0) : momentumSet n = momentumVec n '' (Fintype.piFinset fun _ : Fin 4 => momentumRange n : Finset (Fin 4 → ℤ)) := by
  have hn' : (0 : ℝ) < n := (by exact_mod_cast Nat.pos_of_ne_zero hn); have key (N : ℤ) : 2 * Real.pi / n * (N : ℝ) ∈ Ioc (-Real.pi) Real.pi ↔ N ∈ momentumRange n := by rw [mem_momentumRange, mem_Ioc, show 2 * Real.pi / n * (N : ℝ) = Real.pi * (2 * N / n) by field_simp]; rw [(show -Real.pi < Real.pi * (2 * N / n) ↔ -1 < (2 : ℝ) * N / n by simpa only [mul_neg_one] using (mul_lt_mul_iff_right₀ Real.pi_pos : Real.pi * (-1) < Real.pi * (2 * N / n) ↔ _)),(show Real.pi * (2 * N / n) ≤ Real.pi ↔ (2 : ℝ) * N / n ≤ 1 by simpa only [mul_one] using (mul_le_mul_iff_right₀ Real.pi_pos : Real.pi * (2 * N / n) ≤ Real.pi * 1 ↔ _)),lt_div_iff₀ hn',div_le_iff₀ hn',neg_one_mul,one_mul]; norm_cast
  ext k; simp only [momentumSet, Set.mem_ofPred_eq, mem_image, Finset.mem_coe, Fintype.mem_piFinset]; constructor
  · { rintro ⟨⟨N, hN⟩, hk⟩; exact ⟨N, fun μ => (by rw [← key, ← hN μ]; exact hk μ), funext fun μ => (hN μ).symm⟩ }; · { rintro ⟨N, hN, rfl⟩; exact ⟨⟨N, fun μ => rfl⟩, fun μ => (key (N μ)).2 (hN μ)⟩ }
theorem momentumVec_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (momentumVec n) := fun ⦃N⦄ ⦃N'⦄ h => by funext μ; have h' := congrFun h μ; simpa [momentumVec, (show 2 * Real.pi / n ≠ 0 by positivity)] using h'
theorem momentumSet_finite {n : ℕ} (hn : n ≠ 0) : (momentumSet n).Finite := (momentumSet_eq_image hn).symm ▸ (Finset.finite_toSet _).image _
theorem expWaveOnTorus_zmodClass {n : ℕ} [NeZero n] {k : Fin 4 → ℝ} (hk : k ∈ momentumSet n) (N : Fin 4 → ℤ) : expWaveOnTorus k (zmodClass n N) = expWave k N := by
  obtain ⟨⟨M, hM⟩, -⟩ := hk; have hn' : (n : ℝ) ≠ 0 := (by exact_mod_cast NeZero.ne n); have hres (μ) : residueLift (zmodClass n N) μ = N μ - n * (N μ / n) := by simp only [residueLift, zmodClass, ZMod.val_intCast]; exact Int.emod_def _ _
  simp only [expWaveOnTorus, expWave, (show wavePairing k (residueLift (zmodClass n N)) = wavePairing k N - 2 * Real.pi * ((∑ μ, M μ * (N μ / n) : ℤ) : ℝ) by
    simp only [wavePairing, hres, hM]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by field_simp)]; push_cast; rw [mul_sub, Complex.exp_sub]
  rw [(show Complex.exp (Complex.I * (2 * Real.pi * ∑ μ, (M μ : ℂ) * ((N μ / n : ℤ) : ℂ))) = 1 by rw [Complex.exp_eq_one_iff]; exact ⟨∑ μ, M μ * (N μ / n), by push_cast; ring⟩), div_one]
theorem laplacianSymbol_pos {n : ℕ} {k : Fin 4 → ℝ} (hk : k ∈ momentumSet n \ {0}) : 0 < laplacianSymbol k := by
  obtain ⟨⟨-, hI⟩, h0⟩ := hk; obtain ⟨μ, hμ⟩ : ∃ μ, k μ ≠ 0 := (by by_contra h; push Not at h; exact h0 (funext h)); refine Finset.sum_pos' (fun ν _ => by positivity) ⟨μ, Finset.mem_univ _, ?_⟩; have hpi := Real.pi_pos
  suffices hs : Real.sin (k μ / 2) ≠ 0 by positivity
  · intro h; have h1 := (hI μ).1; have h2 := (hI μ).2; exact hμ (by linarith [((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h)])
end YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint  end  end  namespace YangMills.Construction.PeriodicLattice.VectorClasses  open YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint  section  variable {n : ℕ}
theorem zmodClass_eq_zmodClass_iff (N N' : Fin 4 → ℤ) : zmodClass n N = zmodClass n N' ↔ ∃ w : Fin 4 → ℤ, N' = N + (n : ℤ) • w := by exact ⟨fun h => (by have hd (μ) : (n : ℤ) ∣ N' μ - N μ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h μ); choose w hw using hd; exact ⟨w, funext fun μ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hw μ]⟩), (by rintro ⟨w, rfl⟩; funext μ; simp [zmodClass])⟩
noncomputable def greenOnVectors (n : ℕ) (N : Fin 4 → ℤ) : ℂ := latticeGreenFunction n (zmodClass n N)
theorem greenOnVectors_apply [NeZero n] (N : Fin 4 → ℤ) : greenOnVectors n N = (1 / (n : ℂ) ^ 4) * ∑ᶠ k ∈ momentumSet n \ {0}, expWave k N / (laplacianSymbol k : ℂ) := by
  simp only [greenOnVectors, latticeGreenFunction]; apply congrArg ((1 / (n : ℂ) ^ 4) * ·)
  exact finsum_mem_congr rfl fun k hk => by rw [expWaveOnTorus_zmodClass hk.1]
end  open YangMills.Construction.FourVector
def ExpWaveDifferenceBound : Prop := ∀ (i j : Fin 4) (k : Fin 4 → ℝ) (z : Fin 4 → ℤ), ‖forwardDiff i (backwardDiff j (expWave k)) z‖ ≤ laplacianSymbol k
/-- Fourier projection onto one residue class, in the normalization of the heat kernel. -/ def MomentumResolution (n : ℕ) : Prop := ∀ z x : Fin 4 → ℤ, ∑ᶠ k ∈ momentumSet n, expWave k z * Complex.exp (-(Complex.I * (wavePairing k x : ℝ))) = if zmodClass n x = zmodClass n z then (n : ℂ) ^ 4 else 0
noncomputable def deltaAtZeroClass (n : ℕ) (z : Fin 4 → ℤ) : ℂ := (FourVector.propIndicator (ShortDistanceTwoPoint.zmodClass n z = ShortDistanceTwoPoint.zmodClass n 0) : ℂ)
def DiscreteLaplacianOfGreen (n : ℕ) : Prop := ShortDistanceTwoPoint.discreteLaplacian (greenOnVectors n) = fun z => deltaAtZeroClass n z - ((n : ℂ) ^ 4)⁻¹
def FourierFactsAndGreenIdentities.Statement : Prop := ∀ (n : ℕ) [NeZero n], 2 ≤ n → ExpWaveDifferenceBound ∧ MomentumResolution n ∧ DiscreteLaplacianOfGreen n
namespace FourierFactsAndGreenIdentities
theorem expWave_sub (k : Fin 4 → ℝ) (z a : Fin 4 → ℤ) : expWave k (z - a) = expWave k z * Complex.exp (-(Complex.I * (wavePairing k a : ℝ))) := by have h : wavePairing k (z - a) = wavePairing k z - wavePairing k a := (by simp [wavePairing, mul_sub, Finset.sum_sub_distrib]); rw [expWave, expWave, h, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
open scoped ComplexConjugate in
/-- Both estimates use the same symbol. The backward multiplier is the negative conjugate of the forward multiplier. -/ theorem expWave_estimates (k : Fin 4 → ℝ) : (∀ i j z, ‖forwardDiff i (backwardDiff j (expWave k)) z‖ ≤ laplacianSymbol k) ∧ discreteLaplacian (expWave k) = fun z => (laplacianSymbol k : ℂ) * expWave k z := by
  let m (i) := Complex.exp (Complex.I * (k i : ℂ)) - 1; have hf (i z) : forwardDiff i (expWave k) z = m i * expWave k z := (by have he : wavePairing k (-(unitVector i : Fin 4 → ℤ)) = -k i := (by simp [wavePairing, unitVector, Pi.single_apply, apply_ite, mul_ite]); rw [forwardDiff, ← sub_neg_eq_add, expWave_sub, he, Complex.ofReal_neg, mul_neg, neg_neg]; unfold m; ring); have hb (i z) : backwardDiff i (expWave k) z = -conj (m i) * expWave k z := (by have he : wavePairing k (unitVector i) = k i := (by simp [wavePairing, unitVector, Pi.single_apply, apply_ite, mul_ite]); simp only [backwardDiff,expWave_sub,he,m,map_sub,← Complex.exp_conj,map_mul, Complex.conj_I,Complex.conj_ofReal,neg_mul,map_one]; ring); have hs : laplacianSymbol k = ∑ i, ‖m i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by unfold m; rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs,mul_pow]; norm_num
  refine ⟨@fun i j z => ?_, ?_⟩
  · have h (i) : ‖m i‖ ^ 2 ≤ laplacianSymbol k := hs.symm ▸ Finset.single_le_sum (f := fun j => ‖m j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i); have e : forwardDiff i (backwardDiff j (expWave k)) z = -conj (m j) * (m i * expWave k z) := by rw [← hf]; simp only [forwardDiff,hb,mul_sub]
    rw [e,norm_mul,norm_mul,norm_neg,RCLike.norm_conj, show ‖expWave k z‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one]
    nlinarith [h i,h j,sq_nonneg (‖m i‖ - ‖m j‖)]
  · funext z
    simp only [discreteLaplacian,Pi.neg_apply,Finset.sum_apply,(fun i => show backwardDiff i (forwardDiff i (expWave k)) z = -((‖m i‖ ^ 2 : ℝ) : ℂ) * expWave k z by
      simp only [backwardDiff,hf]
      rw [← mul_sub, show expWave k z - expWave k (z - ShortDistanceTwoPoint.unitVector i) = _
        from hb i z,Complex.sq_norm,← Complex.mul_conj]
      ring),hs,Complex.ofReal_sum, neg_mul,Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]
/-- The allowed frequencies are the centered representatives of the cyclic group. -/ theorem sum_momentumRange_char (n : ℕ) [NeZero n] (b : ZMod n) : ∑ l ∈ momentumRange n, ZMod.stdAddChar ((l : ZMod n) * b) = if b = 0 then (n : ℂ) else 0 := by
  exact Eq.trans (b := ∑ a : ZMod n, ZMod.stdAddChar (a * b)) (by exact Finset.sum_bij' (fun l _ => (l : ZMod n)) (fun a _ => a.valMinAbs) (fun _ _ => Finset.mem_univ _) (by intro a _; rw [mem_momentumRange, mul_comm 2]; exact a.valMinAbs_mem_Ioc) (by intro l hl; apply (ZMod.valMinAbs_spec _ _).mpr; exact ⟨rfl, by rw [mul_comm l]; exact mem_momentumRange.mp hl⟩) (fun a _ => a.coe_valMinAbs) (fun _ _ => rfl)) (by simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar n))
theorem expWave_momentumVec (n : ℕ) [NeZero n] (d z : Fin 4 → ℤ) : expWave (momentumVec n d) z = ∏ μ, ZMod.stdAddChar ((d μ : ZMod n) * (z μ : ZMod n)) := by simp only [expWave, wavePairing, momentumVec, ← Int.cast_mul, ZMod.stdAddChar_coe]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
noncomputable def momentumFinset (n : ℕ) : Finset (Fin 4 → ℝ) := (Fintype.piFinset fun _ : Fin 4 => momentumRange n).image (momentumVec n)
theorem coe_momentumFinset {n : ℕ} (hn : n ≠ 0) : (momentumFinset n : Set (Fin 4 → ℝ)) = momentumSet n := by rw [momentumSet_eq_image hn, momentumFinset, Finset.coe_image]
theorem sum_momentumFinset_expWave (n : ℕ) [NeZero n] (z : Fin 4 → ℤ) : ∑ k ∈ momentumFinset n, expWave k z = if zmodClass n z = zmodClass n 0 then (n : ℂ) ^ 4 else 0 := by rw [momentumFinset, Finset.sum_image fun _ _ _ _ h => momentumVec_injective (NeZero.ne n) h]; simp only [expWave_momentumVec]; rw [← Finset.prod_univ_sum (fun _ : Fin 4 => momentumRange n) (fun μ l => ZMod.stdAddChar ((l : ZMod n) * (z μ : ZMod n)))]; simp only [sum_momentumRange_char, Finset.prod_ite_zero]; simp [zmodClass, funext_iff]
theorem momentumResolution (n : ℕ) [NeZero n] : MomentumResolution n := by
  intro z x; have h := sum_momentumFinset_expWave n (z - x)
  simp only [(show zmodClass n (z - x) = zmodClass n 0 ↔ zmodClass n x = zmodClass n z by
    conv_rhs => rw [eq_comm]
    simp [zmodClass, funext_iff, sub_eq_zero])] at h; rw [← coe_momentumFinset (NeZero.ne n), finsum_mem_coe_finset, ← h]
  exact Finset.sum_congr rfl fun k _ => (expWave_sub k z x).symm
theorem zero_mem_momentumFinset (n : ℕ) [NeZero n] : (0 : Fin 4 → ℝ) ∈ momentumFinset n := by have h : (0 : Fin 4 → ℝ) ∈ momentumSet n := ⟨⟨0, by simp⟩, fun μ => ⟨by simpa using Real.pi_pos, by simpa using Real.pi_pos.le⟩⟩; rwa [← coe_momentumFinset (NeZero.ne n)] at h
theorem discreteLaplacianOfGreen (n : ℕ) [NeZero n] : DiscreteLaplacianOfGreen n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hF : (((momentumFinset n).erase 0 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) = momentumSet n \ {0} := by rw [Finset.coe_erase, coe_momentumFinset (NeZero.ne n)]
  have hΦ : greenOnVectors n = (1 / (n : ℂ) ^ 4) • ∑ k ∈ (momentumFinset n).erase 0, ((laplacianSymbol k : ℂ)⁻¹) • expWave k := funext fun a => by rw [greenOnVectors_apply, ← hF, finsum_mem_coe_finset]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  have hterm (k) (hk : k ∈ (momentumFinset n).erase 0) : discreteLaplacianLinear ℂ (((laplacianSymbol k : ℂ)⁻¹) • expWave k) = expWave k := by have hpos : (laplacianSymbol k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (laplacianSymbol_pos (show k ∈ momentumSet n \ {0} from hF ▸ hk)).ne'; rw [map_smul]; exact show ((laplacianSymbol k : ℂ)⁻¹) • discreteLaplacian (expWave k) = expWave k by simpa only [(expWave_estimates k).2] using! inv_smul_smul₀ hpos (expWave k)
  funext z; change discreteLaplacianLinear ℂ (greenOnVectors n) z = _; rw [hΦ, map_smul, map_sum, Finset.sum_congr rfl hterm]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; have hs := Finset.add_sum_erase (momentumFinset n) (fun k => expWave k z) (zero_mem_momentumFinset n); rw [sum_momentumFinset_expWave, show expWave 0 z = 1 by simp [expWave, wavePairing]] at hs; rw [eq_sub_of_add_eq' hs, deltaAtZeroClass]; simp only [propIndicator]
  split_ifs <;> simp
  field_simp
end FourierFactsAndGreenIdentities
open FourierFactsAndGreenIdentities in
theorem FourierFactsAndGreenIdentities.holds : FourierFactsAndGreenIdentities.Statement := fun n _ _ => ⟨fun i j k => (expWave_estimates k).1 i j, momentumResolution n, discreteLaplacianOfGreen n⟩
