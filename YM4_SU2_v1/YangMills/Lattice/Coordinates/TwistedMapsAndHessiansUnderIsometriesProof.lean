import YangMills.Lattice.Coordinates.AxialGauges
open Set
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.PeriodicLattice.TwistedTransport
open Matrices
variable {L m : ℕ} {j : ℤ}


def OrientationDichotomy (L m : ℕ) (j : ℤ) : Prop :=
  ∀ b : Bond L m j, Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented

theorem matExp_mem_compactGaugeGroup {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.hermitianTraceless) :
    ComplexMatrix2.matExp (Complex.I • X) ∈ compactGaugeGroup :=
  ComplexMatrix2.ExpSurjective.matExp_I_smul_mem_specialUnitary hX

theorem expTwist_isGaugeField_compact {A V : Bond L m j → ComplexMatrix2} {ℬ : Set (Bond L m j)}
    (hH : OrientationDichotomy L m j) (hℬ : IsReversalClosed ℬ) (hV : IsGaugeField compactGaugeGroup ℬ V)
    (hA : IsBondForm compactLieAlgebra A) : IsGaugeField compactGaugeGroup ℬ (expTwist A V) := by
  let positive (b : ℬ) : Prop := b.val.IsPositivelyOriented
  let rev (b : ℬ) : ℬ := ⟨b.val.opposite, hℬ b.val b.property⟩
  let value (b : ℬ) : ComplexMatrix2 := ComplexMatrix2.matExp (Complex.I • A b.val) * V b.val
  have hrev (b : ℬ) : positive (rev b) ↔ ¬ positive b := by
    change b.val.opposite.IsPositivelyOriented ↔ ¬ b.val.IsPositivelyOriented
    rcases hH b.val with h | h <;> tauto
  have hpos (b : ℬ) (hb : positive b) : value b ∈ compactGaugeGroup :=
    ComplexMatrix2.specialUnitary.mul_mem (matExp_mem_compactGaugeGroup (hA.1 b.val hb)) (hV.1 b.val b.property)
  have hdet (b : ℬ) (hb : positive b) : IsUnit (value b).det :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (hpos b hb)).2.symm ▸ isUnit_one
  exact ⟨fun b hb =>
    OrientedLinks.mem_of_positive positive rev value
      (fun _ => OrientedLinks.inv_mem_compact) (fun e => (hrev e).2) hpos ⟨b, hb⟩,
    fun b hb => OrientedLinks.eq_inverse_on_reverse positive rev value
      (fun _ => Subtype.ext rfl) hrev hdet ⟨b, hb⟩⟩

end YangMills.Construction.PeriodicLattice.TwistedTransport
