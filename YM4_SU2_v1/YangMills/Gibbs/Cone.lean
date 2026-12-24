import Mathlib
open Set
open scoped ComplexConjugate NNReal
noncomputable section
namespace YangMills.Construction
namespace EuclideanFunctionals.SpectralPoint
def spatialComplex (z : Fin 4 → ℂ) : Fin 3 → ℂ := fun j => z j.castSucc
def coneMargin (z : Fin 4 → ℂ) : ℝ := (z 3).re - ∑ j, |(spatialComplex z j).im|
def reflectConj (ζ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (fun i => -conj (spatialComplex ζ i)) (conj (ζ 3))
def ofRealPoint (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (x i : ℂ)
end EuclideanFunctionals.SpectralPoint
namespace DirectSpectrum
open EuclideanFunctionals.SpectralPoint
abbrev Z := Fin 4 → ℂ
abbrev V := Fin 4 → ℝ
abbrev W := Fin 3 → ℝ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def axis (t : ℝ) : Z := ![0,0,0,t]
theorem axis_eq (t : ℝ) : axis t = ofRealPoint ![0,0,0,t] := by funext i; fin_cases i <;> simp [axis,ofRealPoint]

def spatial (x : V) : W := fun i => x i.castSucc
def five (T : ℝ≥0 → H →L[ℂ] H) (U : W → H →L[ℂ] H) (t : ℝ≥0) (j : Fin 3) :=
  1 - (4 : ℂ) • T t + T (2*t) + T t * U ((t:ℝ) • Pi.single j 1) + T t * U ((-(t:ℝ)) • Pi.single j 1)
structure Cone (C : Z → H →L[ℂ] H) : Prop where
  bound : ∀ z, 0 ≤ coneMargin z → ‖C z‖ ≤ 1
  add : ∀ x y : V, 0 ≤ x 3 → 0 ≤ y 3 → C (ofRealPoint x) * C (ofRealPoint y) = C (ofRealPoint x + ofRealPoint y)
  adj : ∀ x : V, 0 ≤ x 3 → star (C (ofRealPoint x)) = C (reflectConj (ofRealPoint x))
  zero : C 0 = 1
  damp : ∀ z t, 0 < t → t ≤ coneMargin z → ∀ v, ‖C z v‖ ≤ ‖C (axis t) v‖
  diff : ∀ z, 0 < coneMargin z → DifferentiableAt ℂ C z
end DirectSpectrum
end YangMills.Construction
