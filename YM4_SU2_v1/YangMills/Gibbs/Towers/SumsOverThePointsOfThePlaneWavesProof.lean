import YangMills.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts
import YangMills.Gibbs.Coordinates.PeriodicIndexSetsOperatorsAndSymbols
import YangMills.Gibbs.Towers.WilsonActionOnTowers
open Set
noncomputable section
namespace YangMills.Construction
open YangMills.Construction.Matrices
namespace Tower
/-- Linear matrix entries extending the Pauli coordinates. On traceless
matrices they agree with the inverse of the Pauli expansion. -/
def pauliCoeff (a : Fin 3) : ComplexMatrix2 →ₗ[ℂ] ℂ where
  toFun X := ![(X 0 1 + X 1 0) / 2, (X 1 0 - X 0 1) / (2 * Complex.I), X 0 0] a
  map_add' X Y := by fin_cases a <;> simp <;> ring
  map_smul' c X := by fin_cases a <;> simp <;> ring

namespace PauliCoefficients

theorem of_sum (x : Fin 3 → ℂ) (a : Fin 3) : pauliCoeff a (∑ b, x b • ComplexMatrix2.pauliFamily b) = x a := by
  rw [← ComplexMatrix2.coe_symm_pauliCoordinateEquiv]
  exact congrFun (OneLoop.pauliCoordinateEquiv.apply_symm_apply x) a

theorem of_family (a' a : Fin 3) : pauliCoeff a' (ComplexMatrix2.pauliFamily a) = if a' = a then 1 else 0 := by
  simpa [Pi.single_apply, ite_smul] using of_sum (Pi.single a 1) a'

end PauliCoefficients
namespace HessianOfFormMatrix
open OneLoop (pauliCoordinateEquiv)
theorem pauliCoeff_eq_coord {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless) (a : Fin 3) :
    pauliCoeff a X = pauliCoordinateEquiv ⟨X, hX⟩ a := rfl
theorem halfTrace_mul_eq_sum {X Y : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless)
    (hY : Y ∈ ComplexMatrix2.traceless) : ComplexMatrix2.halfTrace (X * Y) = ∑ a, pauliCoeff a X * pauliCoeff a Y := by
  simpa only [← ComplexMatrix2.coe_symm_pauliCoordinateEquiv, LinearEquiv.symm_apply_apply,
    pauliCoeff_eq_coord hX, pauliCoeff_eq_coord hY] using
    ComplexMatrix2.halfTrace_mul_pauliSums (pauliCoordinateEquiv ⟨X, hX⟩) (pauliCoordinateEquiv ⟨Y, hY⟩)
end HessianOfFormMatrix
theorem eq_sum_pauliCoeff_smul_of_traceless {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.traceless) :
    X = ∑ a, pauliCoeff a X • ComplexMatrix2.pauliFamily a := by
  simp only [HessianOfFormMatrix.pauliCoeff_eq_coord hX,
    ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv, LinearEquiv.symm_apply_apply]
def toPauliCoeffs {σ : Type} (B : σ → ComplexMatrix2) : Fin 3 × σ → ℂ := fun x => pauliCoeff x.1 (B x.2)
def ofPauliCoeffs {σ : Type} (c : Fin 3 × σ → ℂ) : σ → ComplexMatrix2 :=
  fun b => ∑ a, c (a, b) • ComplexMatrix2.pauliFamily a
theorem ofPauliCoeffs_mem_traceless {σ : Type} (c : Fin 3 × σ → ℂ) (b : σ) :
    ofPauliCoeffs c b ∈ ComplexMatrix2.traceless := by
  rw [ofPauliCoeffs, ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv]; exact Subtype.property _
def basisForm {L n k j : ℕ} (a : Fin 3) (b : PositiveEdge L n k j) : Edge L n k j → ComplexMatrix2 :=
  open Classical in
  extendOddly fun b' => if b' = b.1 then ComplexMatrix2.pauliFamily a else 0
end Tower
end YangMills.Construction
end
