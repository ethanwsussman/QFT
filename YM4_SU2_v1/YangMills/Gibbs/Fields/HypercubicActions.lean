import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Lattice.Coordinates.SignedPermutationMatricesAndAffineHypercubicMaps
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
open Matrix
theorem orthogonal_norm_mulVec (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : AmbientSpace) :
    TorusMetric.euclidNormVec (Q.1.mulVec y) = TorusMetric.euclidNormVec y := by
  have hQQ : Q.1ᵀ * Q.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 Q.2
  have hdot : (Q.1.mulVec y) ⬝ᵥ (Q.1.mulVec y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hsum : ∑ μ, (Q.1.mulVec y) μ ^ 2 = ∑ μ, y μ ^ 2 := by simpa [dotProduct, sq] using hdot
  simp only [TorusMetric.euclidNormVec, hsum]

theorem intUnit_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
open PeriodicLattice.SignedFrame (toMatrix)
theorem signedPermMatrix_mem (w : PeriodicLattice.SignedFrame) : w.toMatrix ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext μ κ
  rcases (open Classical in Decidable.em (μ = κ)) with rfl | h
  · simp [toMatrix, Matrix.mul_apply, intUnit_mul_self]
  · simp [toMatrix, Matrix.mul_apply, h, (show w.1 κ ≠ w.1 μ from fun e => h (w.1.injective e).symm)]
def signedPermOrth (w : PeriodicLattice.SignedFrame) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨w.toMatrix, signedPermMatrix_mem w⟩

/-- Each signed coordinate frame acts on every lattice spacing. -/
def frameSymmetry (f : PeriodicLattice.SignedFrame) : LatticeSymmetry a where
  toFun := f.actOnVector
  preservesDist x y := by
    rw [← f.toMatrix_mulVec, ← f.toMatrix_mulVec, ← Matrix.mulVec_sub]
    exact orthogonal_norm_mulVec (signedPermOrth f) _
  image_eq := by
    ext y; refine ⟨?_, fun ⟨n, hn⟩ => ?_⟩
    · rintro ⟨x, ⟨n, hn⟩, rfl⟩; refine ⟨fun μ => (f.2 μ : ℤ) * n (f.1 μ), fun μ => ?_⟩
      simp [PeriodicLattice.SignedFrame.actOnVector, hn, mul_assoc]
    · refine ⟨fun κ => ((f.2 (f.1.symm κ) : ℤ) : ℝ) * (n (f.1.symm κ) * a),
        ⟨fun κ => (f.2 (f.1.symm κ) : ℤ) * n (f.1.symm κ), fun κ => by simp [mul_assoc]⟩, ?_⟩
      funext μ; simp only [PeriodicLattice.SignedFrame.actOnVector, Equiv.symm_apply_apply]
      rw [← mul_assoc, intUnit_mul_self, one_mul, hn μ]

def timeConj (t : halfSpacingTimes a) (B : GaugeField a → ℂ) : GaugeField a → ℂ :=
  fun U => conj ((timeReflect t).actOn B U)
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
namespace LatticeSymmetry
variable (r : LatticeSymmetry a)
theorem toFun_injective : Function.Injective r.toFun := fun ⦃x⦄ ⦃y⦄ hxy => by
  have hd := r.preservesDist x y; rw [hxy, sub_self] at hd
  have hz : TorusMetric.euclidNormVec (x - y) = 0 := hd.symm.trans (by simp [TorusMetric.euclidNormVec])
  rw [TorusMetric.euclidNormVec, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_sq_eq_zero_iff] at hz
  exact sub_eq_zero.mp (funext fun μ => hz μ (Finset.mem_univ μ))
def pushforwardFun {E : Type*} (f : AmbientSpace → E) : AmbientSpace → E := f ∘ Function.invFun r.toFun
theorem pushforwardFun_apply_toFun {E : Type*} (f : AmbientSpace → E) (x : AmbientSpace) :
    r.pushforwardFun f (r.toFun x) = f x := by
  simp only [pushforwardFun, Function.comp_apply]; rw [Function.leftInverse_invFun r.toFun_injective]
end LatticeSymmetry

def abovePlane (s : ℝ) : Set AmbientSpace := {x | s < x timeAxis}
def localObsAbove (s : halfSpacingTimes a) : Set (GaugeField a → ℂ) :=
  {F | IsBoundedObservable F ∧
    ∃ R : Set AmbientSpace, R ⊆ abovePlane s ∧ Bornology.IsBounded R ∧ IsRegionMeasurable R F}
def reflectionForm (μ : Measure (GaugeField a)) (s : halfSpacingTimes a) (G F : GaugeField a → ℂ) : ℂ :=
  ∫ U, timeConj s G U * F U ∂μ
def reflectionSeminorm (μ : Measure (GaugeField a)) (s : halfSpacingTimes a) (F : GaugeField a → ℂ) : ℝ :=
  Real.sqrt (reflectionForm μ s F F).re
end YangMills.Construction.InfiniteLattice
