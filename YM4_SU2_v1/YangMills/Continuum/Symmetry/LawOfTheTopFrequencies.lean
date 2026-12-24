import YangMills.Continuum.Symmetry.TopFrequencyOfTheHarmonics
import YangMills.Continuum.Spectrum.GramKernelArguments
open scoped ComplexOrder InnerProductSpace Classical
noncomputable section
namespace YangMills.Construction
open RealPlane
namespace EuclideanFunctionals
def MaxFrequencyDivisible.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily)
    (d : PlaneDataWithAperture m S) (k : ℕ), 1 ≤ k → k ∣ 2 * maxFrequency S d.angle (2 * k)
def MaxFrequencyConvex.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (k l : ℕ),
    1 ≤ k → 1 ≤ l → 2 * maxFrequency S d.angle (k + l) ≤ maxFrequency S d.angle (2 * k) + maxFrequency S d.angle (2 * l)
def MaxFrequencyLaw.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S),
    maxFrequency S d.angle 2 = 0 → ∀ n : ℕ, maxFrequency S d.angle n = 0
open Complex (I)
namespace PencilHarmonics
def harmonicBound {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S) (q : ℕ) : ℝ :=
  d.base.expo * ((q + 1 : ℕ) : ℝ) / 4
def VanishAbove {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ}
    (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop :=
  ∀ n : ℤ, harmonicBound d q < |(n : ℝ)| → angleHarmonic S d.angle y φ n = 0
def FiniteFourierExpansion {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ}
    (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop :=
  ∀ F : Finset ℤ, (∀ n ∉ F, angleHarmonic S d.angle y φ n = 0) → ∀ z : ℂ, angleFunction S d.angle y φ z =
      ∑ n ∈ F, angleHarmonic S d.angle y φ n * Complex.exp (4 * I * (n : ℂ) * z)
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ y ∈ pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → realLabels, VanishAbove d y φ ∧ FiniteFourierExpansion d y φ ∧
      ∀ n : ℤ, angleHarmonic S d.angle y φ (-n) = (starRingEnd ℂ) (angleHarmonic S d.angle y φ n)
end PencilHarmonics
namespace MaxFrequencyFacts
def symmIcc (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
def FiniteHarmonicSum (S : ConnFamily) (θ : RealPlane.openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane)
    (φ : Fin (q + 1) → RealPlane.realLabels) : Prop := ∀ s : ℝ, angleFunction S θ y φ (I * (s : ℂ)) =
    ∑ ν ∈ symmIcc (maxFrequency S θ (q + 1)), angleHarmonic S θ y φ ν * Complex.exp (-(4 * (ν : ℂ) * (s : ℂ)))
def MaxFrequencyAttained (S : ConnFamily) (θ : RealPlane.openingAngles) : Prop :=
  ∀ q : ℕ, 1 ≤ q → 1 ≤ maxFrequency S θ (q + 1) → ∃ y ∈ RealPlane.pencilSet θ (q + 1),
    ∃ φ : Fin (q + 1) → RealPlane.realLabels, angleHarmonic S θ y φ (-(maxFrequency S θ (q + 1) : ℤ)) ≠ 0
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S),
    (∀ n : ℕ, (maxFrequency S d.angle n : ℝ) ≤ d.base.expo * (n : ℝ) / 4) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ y ∈ RealPlane.pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → RealPlane.realLabels,
    FiniteHarmonicSum S d.angle y φ) ∧ MaxFrequencyAttained S d.angle
end MaxFrequencyFacts

open ForwardTube
def HasHarmonicExpansion (S : ConnFamily) (θ : RealPlane.openingAngles) {q : ℕ}
    (φ : Fin (q + 1) → RealPlane.realLabels) (c : ℤ → (Fin (q + 1) → ℂ × ℂ) → ℂ) : Prop := ∀ z ∈
    ForwardTube.orderedTubeUnion q, ∀ s : ℝ, unionKernel S φ (ForwardTube.imagBoostTuple s z) = ∑ h ∈ Finset.Icc
    (-(maxFrequency S θ (q + 1) : ℤ)) (maxFrequency S θ (q + 1) : ℤ), c h z * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def IsSampleInversion (F : Finset ℤ) {p : ℕ} (W : ℤ → Fin p → ℂ) : Prop := ∀ b : ℤ → ℂ, ∀ h ∈ F,
    ∑ j : Fin p, W h j * ∑ k ∈ F, b k * Complex.exp (-(4 * (k : ℂ) * (((j : ℕ) : ℝ) : ℂ))) = b h
theorem exists_sampleInversion (F : Finset ℤ) :
    ∃ W : ℤ → Fin F.card → ℂ, IsSampleInversion F W ∧ ∀ h ∉ F, ∀ j, W h j = 0 := by
  let e := F.equivFin
  let v : Fin F.card → ℂ := fun i => (Real.exp (-(4 * (((e.symm i : F) : ℤ) : ℝ))) : ℂ)
  have hv : Function.Injective v := fun {i j} h => by
    apply e.symm.injective; apply Subtype.ext
    have hx := Real.exp_injective (Complex.ofReal_injective h)
    exact_mod_cast mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (neg_injective hx)
  let A := Matrix.vandermonde v
  have hdet : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun h j => if hh : h ∈ F then A⁻¹ j (e ⟨h, hh⟩) else 0, ?_,
    fun h hh j => dif_neg hh⟩
  intro b h hh
  have hsum (j : Fin F.card) :
      ∑ k ∈ F, b k * Complex.exp (-(4 * (k : ℂ) * (((j : ℕ) : ℝ) : ℂ))) = ∑ i, b (e.symm i) * A i j := by
    rw [← Finset.sum_coe_sort F, ← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; simp only [A, v, Matrix.vandermonde_apply, Complex.ofReal_exp]
    rw [← Complex.exp_nat_mul]; congr 1
    push_cast; ring
  let u : Fin F.card → ℂ := fun i => b (e.symm i)
  have hinv : Matrix.vecMul (Matrix.vecMul u A) A⁻¹ = u := by rw [Matrix.vecMul_vecMul, hAinv, Matrix.vecMul_one]
  simp only [dif_pos hh, hsum]
  simpa only [Matrix.vecMul_apply_eq_sum, u, Equiv.symm_apply_apply, mul_comm] using congrFun hinv (e ⟨h, hh⟩)
def sampleCombination {p : ℕ} (W : ℤ → Fin p → ℂ) (S : ConnFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels)
    (h : ℤ) (z : Fin (q + 1) → ℂ × ℂ) : ℂ := ∑ j : Fin p, W h j * unionKernel S φ (imagBoostTuple ((j : ℕ) : ℝ) z)
/-- Recover the coefficients by sampling at integer imaginary boosts. -/
def tubeUnionHarmonic (S : ConnFamily) (θ : RealPlane.openingAngles) {q : ℕ}
    (φ : Fin (q + 1) → RealPlane.realLabels) : ℤ → (Fin (q + 1) → ℂ × ℂ) → ℂ := sampleCombination
    (Classical.choose (exists_sampleInversion (MaxFrequencyFacts.symmIcc (maxFrequency S θ (q + 1))))) S φ
namespace TubeUnionHarmonics
variable {q : ℕ}
def EqAngleHarmonicOnPencils (S : ConnFamily) (θ : RealPlane.openingAngles) (φ : Fin (q + 1) → RealPlane.realLabels) :
    Prop := ∀ y ∈ RealPlane.pencilSet θ (q + 1), ∀ h ∈ MaxFrequencyFacts.symmIcc (maxFrequency S θ (q + 1)),
    tubeUnionHarmonic S θ φ h (ForwardTube.embedPlaneTuple y) = angleHarmonic S θ y φ h
def Symmetry (S : ConnFamily) (θ : RealPlane.openingAngles) (φ : Fin (q + 1) → RealPlane.realLabels) : Prop :=
  ∀ h : ℤ, ∀ z ∈ ForwardTube.orderedTubeUnion q, (∀ σ : Equiv.Perm (Fin (q + 1)),
      tubeUnionHarmonic S θ (RealPlane.permuteTuple σ φ) h (RealPlane.permuteTuple σ z) = tubeUnionHarmonic S θ φ h z) ∧
    (∀ u : ℂ × ℂ, tubeUnionHarmonic S θ φ h (ForwardTube.addConstTuple z u) = tubeUnionHarmonic S θ φ h z) ∧
    (∀ s : ℝ, tubeUnionHarmonic S θ φ h (ForwardTube.imagBoostTuple s z) =
        Complex.exp (-(4 * (h : ℂ) * (s : ℂ))) * tubeUnionHarmonic S θ φ h z)
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ φ : Fin (q + 1) → RealPlane.realLabels, (HasHarmonicExpansion S d.angle φ (tubeUnionHarmonic S d.angle φ) ∧
       ∀ h : ℤ, ForwardTube.HolomorphicOnTuples (ForwardTube.orderedTubeUnion q) (tubeUnionHarmonic S d.angle φ h)) ∧
      EqAngleHarmonicOnPencils S d.angle φ ∧ Symmetry S d.angle φ
end TubeUnionHarmonics
namespace HarmonicRotationCovariance
variable {q : ℕ}
def RotationFactor (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (x : Fin (q + 1) → RealPlane)
    (s : ℝ) : Prop := ∀ k : ℤ, tubeUnionHarmonic S θ₀ ψ k (embedPlaneTuple (mapPoints (rotate s) x)) =
    Complex.exp (4 * I * (k : ℂ) * (s : ℂ)) * tubeUnionHarmonic S θ₀ ψ k (embedPlaneTuple x)
def CovariantBetweenOrdered (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) : Prop :=
  ∀ x ∈ orderedRealTuples q, ∀ s : ℝ, mapPoints (rotate s) x ∈ orderedRealTuples q → RotationFactor S θ₀ ψ x s
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (D : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ ψ : Fin (q + 1) → realLabels, CovariantBetweenOrdered S D.angle ψ
end HarmonicRotationCovariance
def rotatedHarmonic (S : ConnFamily) (φ₀ : openingAngles) {q : ℕ} (φ : Fin (q + 1) → realLabels) (h : ℤ)
    (t : ℝ) (y : Fin (q + 1) → RealPlane) : ℂ :=
  Complex.exp (-(4 * I * (h : ℂ) * (t : ℂ))) * tubeUnionHarmonic S φ₀ φ h (embedPlaneTuple (mapPoints (rotate t) y))
def distinctHarmonic (S : ConnFamily) (θ₀ : openingAngles) {q : ℕ}
    (ψ : Fin (q + 1) → realLabels) (k : ℤ) : (Fin (q + 1) → RealPlane) → ℂ :=
  fun y => rotatedHarmonic S θ₀ ψ k (Classical.epsilon fun t : ℝ => mapPoints (rotate t) y ∈ orderedRealTuples q) y
namespace DistinctHarmonics
variable {q : ℕ}
def IsAnalyticOnConnectedOpen (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop :=
  AnalyticOnNhd ℝ (distinctHarmonic S θ₀ ψ k) (injectivePointTuples (q + 1)) ∧
    IsConnected (injectivePointTuples (q + 1)) ∧ IsOpen (injectivePointTuples (q + 1))
def IsLabelInvariant (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (q + 1))), ∀ x ∈ injectivePointTuples (q + 1),
    distinctHarmonic S θ₀ (permuteTuple σ ψ) k (permuteTuple σ x) = distinctHarmonic S θ₀ ψ k x
def IsTranslationInvariant (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop :=
  ∀ v : RealPlane, ∀ x ∈ injectivePointTuples (q + 1),
    distinctHarmonic S θ₀ ψ k (translateTuple x v) = distinctHarmonic S θ₀ ψ k x
def IsRotationCovariant (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop :=
  ∀ x ∈ injectivePointTuples (q + 1), ∀ s : ℝ, distinctHarmonic S θ₀ ψ k (mapPoints (rotate s) x) =
      Complex.exp (4 * I * (k : ℂ) * (s : ℂ)) * distinctHarmonic S θ₀ ψ k x
def ExpansionOnOrdered (S : ConnFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) : Prop :=
  ∀ y ∈ orderedRealTuples q, ∀ s : ℝ, unionKernel S ψ (imagBoostTuple s (embedPlaneTuple y)) =
      ∑ h ∈ MaxFrequencyFacts.symmIcc (maxFrequency S θ₀ (q + 1)),
        distinctHarmonic S θ₀ ψ h y * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def MaxHarmonicNonvanishing (S : ConnFamily) (θ₀ : openingAngles) (q : ℕ) : Prop := 1 ≤ maxFrequency S θ₀ (q + 1) →
    ∃ ψ : Fin (q + 1) → realLabels, ∃ x ∈ injectivePointTuples (q + 1),
      distinctHarmonic S θ₀ ψ (-(maxFrequency S θ₀ (q + 1) : ℤ)) x ≠ 0
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (D : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ (k : ℤ) (ψ : Fin (q + 1) → realLabels), ExpansionOnOrdered S D.angle ψ ∧
      IsAnalyticOnConnectedOpen S D.angle ψ k ∧ IsLabelInvariant S D.angle ψ k ∧
      IsTranslationInvariant S D.angle ψ k ∧ IsRotationCovariant S D.angle ψ k ∧ MaxHarmonicNonvanishing S D.angle q
end DistinctHarmonics
end EuclideanFunctionals

open ForwardTube
namespace RealPlane
variable {n n' : ℕ}
def LabelledPoints.labelVec (c : LabelledPoints n) : Fin n → realLabels := fun i => ⟨c.labels i, c.labels_mem i⟩
def LabelledPoints.IsInjectiveIn (A : Set RealPlane) (c : LabelledPoints n) : Prop := c.points ∈ injectiveTuplesIn A n
def mapAppend (a : RealPlane → RealPlane)
    (x : Fin n → RealPlane) (y : Fin n' → RealPlane) : Fin (n + n') → RealPlane := Fin.append (mapPoints a x) y
theorem reflectFirst_involutive (x : RealPlane) : reflectFirst (reflectFirst x) = x := by
  ext i
  fin_cases i <;> simp [reflectFirst]
theorem reflectFirst_mem_left {x : RealPlane} (hx : x ∈ openRightHalf) : reflectFirst x ∈ openLeftHalf := by
  simpa [openLeftHalf, reflectFirst, openRightHalf] using hx
theorem mapAppend_reflectFirst_injective {x : Fin n → RealPlane}
    {y : Fin n' → RealPlane} (hx : x ∈ injectiveTuplesIn openRightHalf n)
    (hy : y ∈ injectiveTuplesIn openRightHalf n') : mapAppend reflectFirst x y ∈ injectivePointTuples (n + n') := by
  refine Fin.append_injective_iff.2 ⟨(Function.LeftInverse.injective
    reflectFirst_involutive).comp hx.1, hy.1, @fun i j e => ?_⟩
  have h : reflectFirst (x i) 0 < 0 := reflectFirst_mem_left (hx.2 i)
  rw [show reflectFirst (x i) = y j from e] at h; exact (lt_asymm h (hy.2 j))
end RealPlane
namespace EuclideanFunctionals
def vacuumHarmonic (h : ℤ) : ℂ := if h = 0 then 1 else 0
def pointHarmonic (S : ConnFamily) (θ : openingAngles) (h : ℤ) :
    (n : ℕ) → (Fin n → realLabels) → (Fin n → RealPlane) → ℂ
  | 0, _, _ => vacuumHarmonic h
  | 1, _, _ => 0
  | _ + 2, φ, y => distinctHarmonic S θ φ h y
def harmonicSum (S : ConnFamily) (φ₀ : openingAngles) (s : ℝ) (N : ℕ) (φ : Fin N → realLabels)
    (y : Fin N → RealPlane) : ℂ := ∑ h ∈ Finset.Icc (-(maxFrequency S φ₀ N : ℤ)) (maxFrequency S φ₀ N : ℤ),
    pointHarmonic S φ₀ h N φ y * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def harmonicGramKernel (S : ConnFamily) (φ₀ : openingAngles) (s : ℝ) {n n' : ℕ}
    (x : LabelledPoints n) (y : LabelledPoints n') : ℂ :=
  harmonicSum S φ₀ s (n + n') (Fin.append x.labelVec y.labelVec) (mapAppend RealPlane.reflectFirst x.points y.points)

namespace TopCoeffLinePositivity
abbrev InjectiveConfigs (A : Set RealPlane) (k : ℕ) : Type := {c : LabelledPoints k // c.IsInjectiveIn A}
open Filter Topology
/-- Only a pair of Gram vectors is needed, including in the limit. -/
def GramBound (a b c : ℂ) : Prop := 0 ≤ a ∧ ‖b‖ ^ 2 ≤ ‖a * c‖

theorem GramBound.of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    GramBound ⟪x,x⟫_ℂ ⟪x,y⟫_ℂ ⟪y,y⟫_ℂ := by
  rw [GramBound, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; refine ⟨?_, ?_⟩
  · change 0 ≤ (‖x‖ : ℂ) ^ 2
    rw [← Complex.ofReal_pow]; exact Complex.zero_le_real.mpr (sq_nonneg _)
  simpa [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2

theorem GramBound.limit {ι : Type} {l : Filter ι} [l.NeBot] {a b c : ℂ} {f g h : ι → ℂ}
    (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b)) (hc : Tendsto h l (𝓝 c))
    (hlim : ∀ᶠ i in l, GramBound (f i) (g i) (h i)) : GramBound a b c := ⟨ge_of_tendsto ha (hlim.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hb.norm.pow 2) (ha.mul hc).norm (hlim.mono fun _ h => h.2)⟩

def AllPositivity : Prop := ∀ (M : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture M S) (s : ℝ)
    {k l : ℕ} (x : LabelledPoints k) (y : LabelledPoints l), 1 ≤ k → 1 ≤ l →
    x.IsInjectiveIn openRightHalf → y.IsInjectiveIn openRightHalf → GramBound
    (harmonicGramKernel S d.angle s x x) (harmonicGramKernel S d.angle s x y) (harmonicGramKernel S d.angle s y y)
end TopCoeffLinePositivity

theorem MaxFrequencyLaw.holds_of (hConvex : MaxFrequencyConvex.Holds) (hTop : MaxFrequencyFacts.Holds)
    (hDiv : MaxFrequencyDivisible.Holds) : MaxFrequencyLaw.Holds := fun m S d h₂ n => by
  -- Comparing with the two-point function strictly improves every positive
  -- integral bound on the doubled slopes, since (2k - 1)/(2k) < 1.
  let f := maxFrequency S d.angle
  have grow (k : ℕ) (hk : 1 ≤ k) : 2 * f (k + 1) ≤ f (2 * k) := by
    simpa only [Nat.add_comm 1 k, Nat.mul_one, h₂, Nat.zero_add] using hConvex m S d 1 k le_rfl hk
  have vanish (B : ℕ) (hB : ∀ k ≥ 1, 2 * f (2 * k) ≤ k * B) : f n = 0 := by
    induction B with
    | zero =>
      obtain _ | _ | k := n
      · rfl
      · rfl
      have := grow (k + 1) (by omega)
      have := hB (k + 1) (by omega); omega
    | succ b ih =>
      apply ih; intro k hk
      obtain ⟨r, hr⟩ := hDiv m S d k hk; change 2 * f (2 * k) = k * r at hr
      have hc := grow (2 * k - 1) (by omega); rw [Nat.sub_add_cancel (by omega)] at hc
      have hu := hB (2 * k - 1) (by omega)
      have hs := Nat.mul_lt_mul_of_pos_right (show 2 * k - 1 < 2 * k by omega) (Nat.succ_pos b)
      rw [Nat.succ_eq_add_one, Nat.mul_assoc] at hs
      have hlt : k * r < k * (b + 1) := by omega
      exact hr.le.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)))
  apply vanish ⌈d.base.expo⌉₊; intro k _
  have h := (hTop m S d).1 (2 * k); push_cast at h
  suffices h' : 2 * (f (2 * k) : ℝ) ≤ k * (⌈d.base.expo⌉₊ : ℝ) by exact_mod_cast h'
  unfold f; linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil d.base.expo) (Nat.cast_nonneg k)]

def gramLabelOrder {n n' : ℕ} (φ : Fin n → realLabels) (φ' : Fin n' → realLabels) : Fin (n + n') → realLabels :=
  Fin.append (fun i => φ (Fin.rev i)) φ'
def gramKernelOfPoints (S : ConnFamily) {n n' : ℕ} (x : Fin n → ℂ × ℂ) (φ : Fin n → realLabels)
    (y : Fin n' → ℂ × ℂ) (φ' : Fin n' → realLabels) : ℂ :=
  if h : 2 ≤ n + n' then
    planeKernel S (q := n + n' - 1)
      (fun k => gramLabelOrder φ φ' (Fin.cast (by omega) k)) (gramKernelArgs x y)
  else if n + n' = 0 then 1 else 0
namespace PlaneDataWithAperture
variable {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
def mollifierVector {n : ℕ} (ε : ℝ) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+) (ψ : Fin n → realLabels) (x : Fin n → ℂ × ℂ) :
    d.base.sigma.space := d.base.sigma.productVec ε (fun _ => ofRealFun (ρ j)) (fun i => (ψ i : RealPlane → ℝ)) x
def mollifierGramValue {n n' : ℕ} (ε : ℝ) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+)
    (ψ : Fin n → realLabels) (ψ' : Fin n' → realLabels) (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) : ℂ :=
  if h : 2 ≤ n + n' then
    d.mollifiedKernel (q := n + n' - 1) ε ρ
      (fun k => (gramLabelOrder ψ ψ' (Fin.cast (by omega) k) : RealPlane → ℝ)) j
      (gramKernelArgs x y)
  else if n + n' = 0 then 1 else 0
end PlaneDataWithAperture
def MollifierInnerAtRealPoints.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S)
    (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier ε ρ →
    ∀ (j : ℕ+) (n n' : ℕ), 2 ≤ n + n' → ∀ (ψ : Fin n → realLabels) (ψ' : Fin n' → realLabels),
    ∀ a ∈ orderedTimeTuples n ε, ∀ b ∈ orderedTimeTuples n' ε, ⟪d.mollifierVector ε ρ j ψ (realTuple a),
    d.mollifierVector ε ρ j ψ' (realTuple b)⟫_ℂ = d.mollifierGramValue ε ρ j ψ ψ' (realTuple a) (realTuple b)
def MollifierInnerAtComplexPoints.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily)
    (d : PlaneDataWithAperture m S) (η : ℝ), η ∈ Set.Ioc (0 : ℝ) 1 → ∀ δ : ℕ+ → RealPlane →
    ℝ, d.IsRadialMollifier η δ → ∀ (j : ℕ+) (n n' : ℕ), 2 ≤ n + n' → ∀ (φ : Fin n → realLabels)
    (φ' : Fin n' → realLabels), ∀ x ∈ shiftedForwardTube n η, ∀ y ∈ shiftedForwardTube n' η,
    ⟪d.mollifierVector η δ j φ x, d.mollifierVector η δ j φ' y⟫_ℂ = d.mollifierGramValue η δ j φ φ' x y

open Filter Topology
namespace GramKernelPositivity
theorem eventually_sub_timeTranslate_mem_forwardTube {w : ℂ × ℂ} (hw : w ∈ forwardTube) (r : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), w - timeTranslate (ε / r) ∈ forwardTube := by
  have hlim : Tendsto (fun ε : ℝ => ε / r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.div_const r).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hlim.eventually (Iio_mem_nhds hw.1), hlim.eventually (Iio_mem_nhds hw.2)]
    with ε hp hm
  exact (ShiftedTubeCoords.sub_timeTranslate_mem_forwardTube_iff _ _).mpr ⟨hp, hm⟩
theorem eventually_mem_shiftedForwardTube {n : ℕ} {z : Fin n → ℂ × ℂ} (hz : z ∈ successiveDomain n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ shiftedForwardTube n ε := by
  have hfirst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : 0 < n, z ⟨0, h⟩ - timeTranslate (ε / 4) ∈ forwardTube := by
    exact eventually_all.2 fun h => eventually_sub_timeTranslate_mem_forwardTube (hz.1 h) 4
  have hnext : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n,
      z ⟨(i : ℕ) + 1, h⟩ - z ⟨i, i.2⟩ - timeTranslate (ε / 2) ∈ forwardTube := by
    exact eventually_all.2 fun i => eventually_all.2 fun h => eventually_sub_timeTranslate_mem_forwardTube (hz.2 i h) 2
  filter_upwards [hfirst, hnext] with ε ha hb using ⟨ha, fun i h => hb ⟨i, by omega⟩ h⟩
theorem tendsto_mollifierGramValue (hKer : PlaneKernelProps.Holds) (hShift : ForwardTube.GramArgsInShiftedTubes.Holds)
    {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {ρ : ℕ+ → RealPlane → ℝ}
    (hρ : d.IsRadialMollifier ε ρ) {n n' : ℕ} (α : Fin n → realLabels)
    (α' : Fin n' → realLabels) {z : Fin n → ℂ × ℂ} {w : Fin n' → ℂ × ℂ}
    (hz : z ∈ shiftedForwardTube n ε) (hw : w ∈ shiftedForwardTube n' ε) (h : 2 ≤ n + n') :
    Tendsto (fun j => d.mollifierGramValue ε ρ j α α' z w) atTop
      (𝓝 (gramKernelOfPoints S z α w α')) := by
  simp only [PlaneDataWithAperture.mollifierGramValue, gramKernelOfPoints, dif_pos h]
  exact (hKer m S d (n + n' - 1) (by omega)
    (fun k => gramLabelOrder α α' (Fin.cast (by omega) k))).tendsto ε hε.1 hε.2 ρ hρ
    (gramKernelArgs z w) (hShift n n' ε hε.1 hε.2 h z hz w hw)
open TopCoeffLinePositivity in
theorem gramKernel_bound (hMol : RadialMollifiers.ExistAndConvergeC1)
    (hKer : PlaneKernelProps.Holds) (hShift : GramArgsInShiftedTubes.Holds)
    (hInner : MollifierInnerAtComplexPoints.Holds) {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
    {n n' : ℕ} (φ : Fin n → realLabels) (ψ : Fin n' → realLabels) {x : Fin n → ℂ × ℂ} {y : Fin n' → ℂ × ℂ}
    (hx : x ∈ successiveDomain n) (hy : y ∈ successiveDomain n') (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    GramBound (gramKernelOfPoints S x φ x φ) (gramKernelOfPoints S x φ y ψ)
      (gramKernelOfPoints S y ψ y ψ) := by
  obtain ⟨ε,he,hx',hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and
    ((eventually_mem_shiftedForwardTube hx).and (eventually_mem_shiftedForwardTube hy))).exists
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨he.1, he.2.le⟩
  obtain ⟨ρ,hρ⟩ := (hMol m S d ε hε).1
  refine GramBound.limit (tendsto_mollifierGramValue hKer hShift d hε hρ φ φ hx' hx' (by omega))
    (tendsto_mollifierGramValue hKer hShift d hε hρ φ ψ hx' hy' (by omega))
    (tendsto_mollifierGramValue hKer hShift d hε hρ ψ ψ hy' hy' (by omega)) (Eventually.of_forall fun j => ?_)
  have h := hInner m S d ε hε ρ hρ j
  rw [← h n n (by omega) φ φ _ hx' _ hx', ← h n n' (by omega) φ ψ _ hx' _ hy',
    ← h n' n' (by omega) ψ ψ _ hy' _ hy']
  exact GramBound.of_inner _ _
end GramKernelPositivity

namespace MaxFrequencyFacts
open Complex (I)
open PencilHarmonics
theorem holds_of_pencilHarmonics (h : PencilHarmonics.Holds) : Holds := by
  intro m S d; have hpos := d.base.expo_pos
  have bound {q k : ℕ} (hq : 1 ≤ q) (hk : k ∈ harmonicFrequencies S d.angle q) : (k : ℝ) ≤ harmonicBound d q := by
    rcases hk with hk | ⟨ν, rfl, y, hy, φ, hne⟩
    · rw [(hk : k = 0), Nat.cast_zero]; unfold harmonicBound; positivity
    · rw [Nat.cast_natAbs, Int.cast_abs]; exact le_of_not_gt fun hgt => hne ((h m S d q hq y hy φ).1 ν hgt)
  have greatest {q : ℕ} (hq : 1 ≤ q) :
      IsGreatest (harmonicFrequencies S d.angle q) (maxFrequency S d.angle (q + 1)) := by
    have hb : BddAbove (harmonicFrequencies S d.angle q) :=
      ⟨⌈harmonicBound d q⌉₊, fun _ hk => Nat.cast_le (α := ℝ).mp ((bound hq hk).trans (Nat.le_ceil _))⟩
    rw [maxFrequency, if_pos hq]; exact ⟨Nat.sSup_mem ⟨0, Or.inl rfl⟩ hb, fun _ hk => le_csSup hb hk⟩
  refine ⟨fun n => ?_, @fun q hq y hy φ s => ?_, @fun q hq hn => ?_⟩
  · match n with
    | 0 => simp [maxFrequency]
    | 1 => simp [maxFrequency] <;> positivity
    | q + 2 => exact bound (q := q+1) (by omega) (greatest (q := q+1) (by omega)).1
  · have hF (ν : ℤ) (hν : ν ∉ symmIcc (maxFrequency S d.angle (q + 1))) : angleHarmonic S d.angle y φ ν = 0 := by
      by_contra hne; have := (greatest hq).2 (Or.inr ⟨ν, rfl, y, hy, φ, hne⟩)
      simp only [symmIcc, Finset.mem_Icc, not_and_or, not_le] at hν; omega
    rw [(h m S d q hq y hy φ).2.1 _ hF]; refine Finset.sum_congr rfl fun ν _ => ?_
    congr 2; linear_combination (4 * (ν : ℂ) * (s : ℂ)) * Complex.I_mul_I
  · rcases (greatest hq).1 with h0 | ⟨ν, hν, y, hy, φ, hne⟩
    · have hzero : maxFrequency S d.angle (q + 1) = 0 := h0; omega
    refine ⟨y, hy, φ, ?_⟩; rcases Int.natAbs_eq ν with hpos | hneg
    · rw [show -(maxFrequency S d.angle (q + 1) : ℤ) = -ν by omega, (h m S d q hq y hy φ).2.2 ν]
      exact (map_ne_zero _).mpr hne
    · rwa [show -(maxFrequency S d.angle (q + 1) : ℤ) = ν by omega]
end MaxFrequencyFacts
end EuclideanFunctionals
end YangMills.Construction
end

namespace YangMills.Construction.ForwardTube.RotationRules
open Complex (I)
open YangMills.Construction.RealPlane
open YangMills.Construction.EuclideanFunctionals.TubeSemigroup
theorem complexBoost_ofReal_embedPlane (t : ℝ) (x : RealPlane) :
    complexBoost (t : ℂ) (embedPlane x) = embedPlane (RealPlane.rotate t x) :=
  Eq.trans (complexBoost_eq _ _) (by simp [embedPlane, RealPlane.rotate])
theorem mem_forwardTube_iff_abs (v : ℂ × ℂ) : v ∈ forwardTube ↔ v.1.re > |v.2.im| := by
  rw [mem_forwardTube_iff, gt_iff_lt, abs_lt]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
theorem differences_boost {q : ℕ} (α : ℂ) (z : Fin (q + 1) → ℂ × ℂ) :
    complexDifferences (complexBoostTuple α z) = complexBoostTuple α (complexDifferences z) :=
  funext fun i => ((isLinearMap_complexBoost α).map_sub (z i.succ) (z i.castSucc)).symm
theorem complexBoost_comm (z z' : ℂ) (v : ℂ × ℂ) :
    complexBoost z (complexBoost z' v) = complexBoost z' (complexBoost z v) := by
  rw [complexBoost_complexBoost, complexBoost_complexBoost, add_comm]
theorem complexBoost_neg_right (z : ℂ) (v : ℂ × ℂ) : complexBoost z (complexBoost (-z) v) = v := by
  rw [complexBoost_complexBoost, add_neg_cancel, complexBoost_zero]
theorem rotatedForwardTube_eq_preimage (θ : rightAngleMultiples) :
    rotatedForwardTube θ = complexBoost ((-(θ : ℝ) : ℝ) : ℂ) ⁻¹' forwardTube := by
  ext w; rw [Set.mem_preimage, Complex.ofReal_neg]
  refine ⟨?_, fun h => ⟨_, h, complexBoost_neg_right _ _⟩⟩
  rintro ⟨v, hv, rfl⟩; rwa [complexBoost_comm, complexBoost_neg_right]
theorem embedPlane_mem_of_openRightHalf (x : RealPlane) (hx : x ∈ openRightHalf) :
    embedPlane x ∈ forwardTube := (GramKernelArgs.embedPlane_mem_iff _).2 hx
theorem embedPlane_mem_rotatedForwardTube_iff (θ : rightAngleMultiples) (y : RealPlane) :
    embedPlane y ∈ rotatedForwardTube θ ↔ inner ℝ (rotatedDirection θ) y > 0 := by
  rw [rotatedForwardTube_eq_preimage, Set.mem_preimage, complexBoost_ofReal_embedPlane,
    GramKernelArgs.embedPlane_mem_iff, inner_eq_coord_sum]
  simp [RealPlane.rotate, rotatedDirection, rotatedUnitVector_eq_cos_sin, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  constructor <;> intro h <;> linarith
theorem coneSector_subset_openRightHalf (φ : RealPlane.openingAngles) :
    RealPlane.coneSector φ ⊆ RealPlane.openRightHalf := by
  rintro v ⟨hv, harg⟩
  have hne : lightConePlus (embedPlane v) ≠ 0 := fun h => by
    apply hv; ext i
    fin_cases i
    · simpa [lightConePlus, embedPlane] using congrArg Complex.re h
    · simpa [lightConePlus, embedPlane] using congrArg Complex.im h
  have hφ : (φ : ℝ) < Real.pi / 2 := by linarith [φ.2.2, Real.pi_pos]
  show 0 < v 0
  simpa [lightConePlus, embedPlane] using (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans hφ)).resolve_right hne
theorem isOpen_coneSector (φ : RealPlane.openingAngles) : IsOpen (RealPlane.coneSector φ) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hp : 0 < v 0 := coneSector_subset_openRightHalf φ hv
  have hsl : lightConePlus (embedPlane v) ∈ Complex.slitPlane := Or.inl (by simpa [lightConePlus, embedPlane] using hp)
  have hc : Continuous fun x => lightConePlus (embedPlane x) := by unfold lightConePlus embedPlane; fun_prop
  have ha := ((Complex.continuousAt_arg hsl).comp (f := fun x => lightConePlus (embedPlane x)) hc.continuousAt).abs
  exact Filter.inter_mem (isOpen_ne.mem_nhds hv.1) (ha.eventually (gt_mem_nhds hv.2))
theorem isOpen_pencilSet (φ : RealPlane.openingAngles) (n : ℕ) : IsOpen (RealPlane.pencilSet φ n) := by
  have he : RealPlane.pencilSet φ n =
      ⋂ i, (fun y => RealPlane.successiveDifferences y i) ⁻¹' RealPlane.coneSector φ := by
    ext y; simp [RealPlane.pencilSet]
  refine he.symm ▸ isOpen_iInter_of_finite fun i => (isOpen_coneSector φ).preimage ?_
  exact (continuous_apply _).sub (continuous_apply _)
theorem vecRe_complexBoost_ofReal (t : ℝ) (w : ℂ × ℂ) :
    vecRe (complexBoost (t : ℂ) w) = RealPlane.rotate t (vecRe w) := by
  rw [complexBoost_eq]; ext i
  fin_cases i <;> simp [vecRe, RealPlane.rotate, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem reflectFirst_linear : IsLinearMap ℝ RealPlane.reflectFirst := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩
  · ext i
    fin_cases i <;> simp [reflectFirst]
    ring
  · ext i
    fin_cases i <;> simp [reflectFirst]
theorem rotatedForwardTube_properties (υ : rightAngleMultiples) : IsOpen (rotatedForwardTube υ) ∧ Convex ℝ
    (rotatedForwardTube υ) ∧ (∀ (s : ℝ), ∀ v ∈ rotatedForwardTube υ, imagBoost s v ∈ rotatedForwardTube υ) ∧
    ∀ v ∈ rotatedForwardTube υ, embedPlane (vecRe v) ∈ rotatedForwardTube υ := by
  obtain ⟨hopen, hconv⟩ := forwardTube_open_convex; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rotatedForwardTube_eq_preimage]
    exact hopen.preimage ((isLinearMap_complexBoost ((-(υ : ℝ) : ℝ) : ℂ)).mk' _).continuous_of_finiteDimensional
  · exact hconv.is_linear_image (f := complexBoost ((υ : ℝ) : ℂ))
      (((isLinearMap_complexBoost ((υ : ℝ) : ℂ)).mk' _).restrictScalars ℝ).isLinear
  · rintro s w ⟨v, hv, rfl⟩; exact ⟨imagBoost s v, imagBoost_mem_forwardTube s hv, complexBoost_comm _ _ _⟩
  · rintro w ⟨v, hv, rfl⟩
    have hp : 0 < v.1.re := lt_of_le_of_lt (abs_nonneg _) ((mem_forwardTube_iff_abs v).1 hv)
    refine ⟨embedPlane (vecRe v), embedPlane_mem_of_openRightHalf _ ?_, ?_⟩
    · simpa [RealPlane.openRightHalf, vecRe] using hp
    · rw [complexBoost_ofReal_embedPlane, vecRe_complexBoost_ofReal]
theorem unitSteps_mem_pencilSet (φ₀ : RealPlane.openingAngles) (q : ℕ) :
    (fun l : Fin (q + 1) => (((l : ℕ) : ℝ) + 1) • unitX) ∈ pencilSet φ₀ (q + 1) := by
  have hfirst : unitX ∈ coneSector φ₀ := by
    refine ⟨fun h => ?_, ?_⟩
    · simpa [unitX] using congrArg (fun x : RealPlane => x 0) h
    · simpa [lightConePlus, embedPlane, unitX] using φ₀.2.1
  intro i
  have hd : successiveDifferences (fun l : Fin (q + 1) => (((l : ℕ) : ℝ) + 1) • unitX) i = unitX := by
    simp [successiveDifferences, ← sub_smul]
  exact hd.symm ▸ hfirst

variable {q : ℕ}
theorem embedPlaneTuple_mem_orderedTube_iff
    (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) (y : Fin (q + 1) → RealPlane) :
    embedPlaneTuple y ∈ orderedTube υ ς ↔ ∀ i : Fin q, inner ℝ (rotatedDirection υ) (y (ς i.castSucc)) <
        inner ℝ (rotatedDirection υ) (y (ς i.succ)) := forall_congr' fun i => by
  simp only [embedPlaneTuple, ← GramKernelArgs.embedPlane_sub,
    embedPlane_mem_rotatedForwardTube_iff, inner_sub_right, gt_iff_lt, sub_pos]
theorem inner_unitX (y : RealPlane) : inner ℝ unitX y = y 0 := Eq.trans (inner_eq_coord_sum _ _) (by simp [unitX])
theorem inner_unitY (y : RealPlane) : inner ℝ unitY y = y 1 := Eq.trans (inner_eq_coord_sum _ _) (by simp [unitY])
theorem embedPlaneTuple_mem_orderedTubeUnion_of_injective (υ : rightAngleMultiples) {y : Fin (q + 1) → RealPlane}
    (h : Function.Injective fun i => inner ℝ (rotatedDirection υ) (y i)) : embedPlaneTuple y ∈ orderedTubeUnion q := by
  let f : Fin (q + 1) → ℝ := fun i => inner ℝ (rotatedDirection υ) (y i)
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hstrict : StrictMono (f ∘ Tuple.sort f) := hmono.strictMono_of_injective (h.comp (Tuple.sort f).injective)
  exact Set.mem_iUnion₂.mpr ⟨υ, Tuple.sort f, (embedPlaneTuple_mem_orderedTube_iff υ _ y).2 fun i =>
    hstrict (Fin.castSucc_lt_succ (i := i))⟩
theorem mem_orderedRealTuples_of_injective {y : Fin (q + 1) → RealPlane}
    (h : Function.Injective (fun i => y i 0) ∨ Function.Injective (fun i => y i 1)) : y ∈ orderedRealTuples q := by
  rcases h with h | h
  · refine embedPlaneTuple_mem_orderedTubeUnion_of_injective rightAngleZero ?_
    simpa only [rotatedDirection_rightAngleZero, inner_unitX] using h
  · refine embedPlaneTuple_mem_orderedTubeUnion_of_injective rightAngle ?_
    simpa only [rotatedDirection_rightAngle, inner_unitY] using h
open YangMills.Construction.EuclideanFunctionals
variable {m : SharpScale} {S : ConnFamily}
theorem boosted_kernel (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) (hq : 1 ≤ q)
    (φ : Fin (q + 1) → realLabels) (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) (z : Fin (q + 1) → ℂ × ℂ)
    (v : Fin q → ℂ × ℂ) (hd : v = complexBoostTuple ((-(υ : ℝ) : ℝ) : ℂ) (complexDifferences (permuteTuple ς z)))
    (hv : ∀ i, v i ∈ forwardTube) : z ∈ orderedTube υ ς ∧ ∀ s : ℝ, unionKernel S φ (imagBoostTuple s z) =
    planeKernel S (permuteTuple ς φ) (complexBoostTuple (I * (s : ℂ)) v) := by
  have hz : z ∈ orderedTube υ ς := fun i => by
    rw [rotatedForwardTube_eq_preimage]; rw [hd] at hv; exact hv i
  obtain ⟨hcone, -, hone, -⟩ := hO m S d q hq φ υ ς
  refine ⟨hz, fun s => ?_⟩; rw [hone.1 υ ς _ ((hcone.2.2 z hz).2.1 s)]
  change planeKernel S (permuteTuple ς φ) (unrotate υ
    (complexDifferences (complexBoostTuple (I * (s : ℂ)) (permuteTuple ς z)))) = _
  rw [differences_boost, hd]; apply congrArg (planeKernel S (permuteTuple ς φ))
  exact funext fun i => complexBoost_comm _ _ (complexDifferences (permuteTuple ς z) i)
theorem boosted_plane_kernel (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) (hq : 1 ≤ q)
    (φ : Fin (q + 1) → realLabels) (y : Fin (q + 1) → RealPlane) (hy : ∀ i, planeTupleDiffs y i ∈ forwardTube) :
    embedPlaneTuple y ∈ orderedTube rightAngleZero 1 ∧ ∀ s : ℝ, unionKernel S φ (imagBoostTuple s (embedPlaneTuple y)) =
        planeKernel S φ (complexBoostTuple (I * (s : ℂ)) (planeTupleDiffs y)) := by
  refine boosted_kernel hO d hq φ rightAngleZero 1 (embedPlaneTuple y) (planeTupleDiffs y) ?_ hy
  change planeTupleDiffs y = complexBoostTuple ((-(0 : ℝ) : ℝ) : ℂ) (complexDifferences (embedPlaneTuple y))
  rw [complexDifferences_embedPlaneTuple, neg_zero, Complex.ofReal_zero]
  exact funext fun i => (complexBoost_zero _).symm
end YangMills.Construction.ForwardTube.RotationRules
