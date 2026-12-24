import Mathlib
import YangMills.Continuum.Symmetry.ProductFunctionsOnFourSpace
noncomputable section
open Complex ComplexConjugate

namespace YangMills.Construction.ForwardTube
def lightConePlus (v : ℂ × ℂ) : ℂ := v.1 + I * v.2
def lightConeMinus (v : ℂ × ℂ) : ℂ := v.1 - I * v.2
def ofLightConeCoords (a b : ℂ) : ℂ × ℂ := (1 / 2 * (a + b), 1 / (2 * I) * (a - b))
theorem ofLightConeCoords_lightConePlus_lightConeMinus (v : ℂ × ℂ) :
    ofLightConeCoords (lightConePlus v) (lightConeMinus v) = v := by
  obtain ⟨x, y⟩ := v
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  simp only [ofLightConeCoords, lightConePlus, lightConeMinus, Prod.mk.injEq]
  constructor <;> field_simp <;> ring
theorem lightConePlus_ofLightConeCoords (a b : ℂ) : lightConePlus (ofLightConeCoords a b) = a := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  simp only [ofLightConeCoords, lightConePlus]; field_simp; ring
theorem lightConeMinus_ofLightConeCoords (a b : ℂ) : lightConeMinus (ofLightConeCoords a b) = b := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero; simp only [ofLightConeCoords, lightConeMinus]
  field_simp; ring
def forwardTube : Set (ℂ × ℂ) := {v | (lightConePlus v).re > 0 ∧ (lightConeMinus v).re > 0}
def tubeStar (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, -conj v.2)
def complexBoost (z : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ofLightConeCoords (exp (I * z) * lightConePlus v) (exp (-(I * z)) * lightConeMinus v)
theorem lightConePlus_complexBoost (z : ℂ) (v : ℂ × ℂ) :
    lightConePlus (complexBoost z v) = exp (I * z) * lightConePlus v := lightConePlus_ofLightConeCoords _ _
theorem lightConeMinus_complexBoost (z : ℂ) (v : ℂ × ℂ) :
    lightConeMinus (complexBoost z v) = exp (-(I * z)) * lightConeMinus v := lightConeMinus_ofLightConeCoords _ _

namespace GramKernelArgs
theorem eq_of_lightCone {u v : ℂ × ℂ} (hp : lightConePlus u = lightConePlus v)
    (hm : lightConeMinus u = lightConeMinus v) : u = v := by
  rw [← ofLightConeCoords_lightConePlus_lightConeMinus u, ← ofLightConeCoords_lightConePlus_lightConeMinus v, hp, hm]
end GramKernelArgs
namespace RotationRules
theorem complexBoost_eq (z : ℂ) (v : ℂ × ℂ) : complexBoost z v =
    (v.1 * Complex.cos z - v.2 * Complex.sin z, v.1 * Complex.sin z + v.2 * Complex.cos z) := by
  refine GramKernelArgs.eq_of_lightCone ?_ ?_
  · rw [lightConePlus_complexBoost, mul_comm I z, Complex.exp_mul_I]
    unfold lightConePlus; linear_combination (v.2 * Complex.sin z) * Complex.I_sq
  · rw [lightConeMinus_complexBoost, mul_comm I z, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    unfold lightConeMinus; linear_combination (v.2 * Complex.sin z) * Complex.I_sq
theorem isLinearMap_complexBoost (z : ℂ) : IsLinearMap ℂ (complexBoost z) := by
  refine ⟨fun v w => ?_, fun c v => ?_⟩ <;>
    ext1 <;> simp only [complexBoost_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
end RotationRules

def conjPair (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, conj v.2)
def timeTranslate (s : ℝ) : ℂ × ℂ := ((s : ℂ), 0)
def shiftedTuples (A : Set (ℂ × ℂ)) (n : ℕ) (η : ℝ) : Set (Fin n → ℂ × ℂ) :=
  {x | (∀ h : 0 < n, x ⟨0, h⟩ - timeTranslate (η / 4) ∈ A) ∧
    ∀ (i : ℕ) (h : i + 1 < n), x ⟨i + 1, h⟩ - x ⟨i, by omega⟩ - timeTranslate (η / 2) ∈ A}
def shiftedForwardTube (n : ℕ) (η : ℝ) : Set (Fin n → ℂ × ℂ) := shiftedTuples forwardTube n η

noncomputable def tubeMargin {p : ℕ} (v : Fin p → ℂ × ℂ) : ℝ :=
  min 1 (⨅ i, min (lightConePlus (v i)).re (lightConeMinus (v i)).re)

def rightAngleMultiples : Set ℝ := {θ | ∃ k : ℤ, θ = k * (Real.pi / 2)}
def rightAngleZero : rightAngleMultiples := ⟨0, 0, by simp⟩
def embedPlane (y : RealPlane) : ℂ × ℂ := ((y 0 : ℂ), (y 1 : ℂ))
def rotatedUnitVector (θ : rightAngleMultiples) : ℂ × ℂ := complexBoost ((θ : ℝ) : ℂ) (embedPlane RealPlane.unitX)
theorem rotatedUnitVector_eq_cos_sin (θ : rightAngleMultiples) :
    rotatedUnitVector θ = ((Real.cos θ : ℂ), (Real.sin θ : ℂ)) := by
  simp [rotatedUnitVector, RotationRules.complexBoost_eq, embedPlane, RealPlane.unitX]
def rotatedDirection (θ : rightAngleMultiples) : RealPlane := !₂[(rotatedUnitVector θ).1.re, (rotatedUnitVector θ).2.re]
theorem rotatedDirection_rightAngleZero : rotatedDirection rightAngleZero = RealPlane.unitX := by
  ext j
  fin_cases j <;>
    simp [rotatedDirection, rotatedUnitVector_eq_cos_sin, rightAngleZero, RealPlane.unitX]
def rotatedForwardTube (θ : rightAngleMultiples) : Set (ℂ × ℂ) := complexBoost ((θ : ℝ) : ℂ) '' forwardTube

def successiveDomain (n : ℕ) : Set (Fin n → ℂ × ℂ) :=
  {z | (∀ hn : 0 < n, z ⟨0, hn⟩ ∈ forwardTube) ∧
    ∀ (k : ℕ) (hk : k + 1 < n), z ⟨k + 1, hk⟩ - z ⟨k, by omega⟩ ∈ forwardTube}
def imagBoost (t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ := complexBoost (I * (t : ℂ)) v
def imagBoostTuple {n : ℕ} (t : ℝ) (z : Fin n → ℂ × ℂ) : Fin n → ℂ × ℂ := fun k => imagBoost t (z k)
namespace GramKernelArgs
theorem lightConePlus_imagBoost (s : ℝ) (v : ℂ × ℂ) :
    lightConePlus (imagBoost s v) = ((Real.exp (-s) : ℝ) : ℂ) * lightConePlus v := by
  rw [imagBoost, lightConePlus_complexBoost, ← mul_assoc I, Complex.I_mul_I]; push_cast
  congr 2; ring
theorem lightConeMinus_imagBoost (s : ℝ) (v : ℂ × ℂ) :
    lightConeMinus (imagBoost s v) = ((Real.exp s : ℝ) : ℂ) * lightConeMinus v := by
  rw [imagBoost, lightConeMinus_complexBoost, ← mul_assoc I, Complex.I_mul_I]; push_cast
  congr 2; ring
theorem imagBoost_sub (s : ℝ) (p q : ℂ × ℂ) : imagBoost s (p - q) = imagBoost s p - imagBoost s q :=
  (RotationRules.isLinearMap_complexBoost _).map_sub p q
end GramKernelArgs
open GramKernelArgs
theorem imagBoost_mem_forwardTube (t : ℝ) {v : ℂ × ℂ} (hv : v ∈ forwardTube) : imagBoost t v ∈ forwardTube := by
  refine ⟨?_, ?_⟩
  · rw [lightConePlus_imagBoost, re_ofReal_mul]; exact mul_pos (Real.exp_pos _) hv.1
  · rw [lightConeMinus_imagBoost, re_ofReal_mul]; exact mul_pos (Real.exp_pos _) hv.2
theorem imagBoostTuple_mem {n : ℕ} (t : ℝ) {z : Fin n → ℂ × ℂ}
    (hz : z ∈ successiveDomain n) : imagBoostTuple t z ∈ successiveDomain n :=
  ⟨fun hn => imagBoost_mem_forwardTube t (hz.1 hn),
    fun k hk => by simpa only [imagBoostTuple, imagBoost_sub] using imagBoost_mem_forwardTube t (hz.2 k hk)⟩
end YangMills.Construction.ForwardTube
