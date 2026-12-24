import YangMills.Gibbs.Coordinates.GaugeCovarianceOfHolonomyProof
import YangMills.Gibbs.LinearMapsCompositesAndCoordinatesOfRealAnalyticMapsProof
import YangMills.Lattice.Coordinates.AmbientSpaceOfTheRealPairsOnADomain
import YangMills.Lattice.Coordinates.FirstDerivativeOfTheContourVariablesProof
import YangMills.Expansion.Towers.RelationAndBoundsOfTheIteratesOnTheWholeLatticeProof

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.Tower.TrivialFieldProof
open PeriodicLattice Matrices
variable {L m : ℕ} {j j' : ℤ}
theorem contour_one (y : PeriodicLattice.Site L m j) (x : PeriodicLattice.Site L m j') :
    anchorMeanContourHolonomy (fun _ => (1 : ComplexMatrix2)) y x = 1 := by
  have h : PeriodicLattice.contourHolonomies trivialGaugeField y x = fun _ => 1 :=
    funext fun σ => SharedProofs.pathHolonomy_trivial (orderedContour y x σ)
  exact (congrArg anchorMean h).trans (anchorMean_const 1)
end YangMills.Construction.Tower.TrivialFieldProof

namespace YangMills.Construction.Tower
open Matrices
theorem LevelwiseMeans.hasDerivAt_ofReal_of_complex {g : ℂ → ComplexMatrix2} {d : ComplexMatrix2}
    (h : HasDerivAt g d 0) : HasDerivAt (fun t : ℝ => g (t : ℂ)) d 0 := by
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt g d ((0 : ℝ) : ℂ) := by simpa using h
  simpa only [one_smul] using! HasDerivAt.scomp (0 : ℝ) hg hr

variable {L n k : ℕ}
theorem LevelwiseMeans.mem_complexEdgeForms_of_mem {j : ℕ} {B : Edge L n k j → ComplexMatrix2}
    (hB : B ∈ edgeFormSpace L n k j) : B ∈ complexEdgeForms L n k j := ⟨fun b hb => (hB.1 b hb).2, hB.2⟩
theorem LevelwiseMeans.mem_fieldsIn_of_mem {j : ℕ} {V : Edge L n k j → ComplexMatrix2}
    (hV : V ∈ fieldSpace L n k j) : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup :=
  ⟨fun b hb => (Matrix.mem_specialUnitaryGroup_iff.1 (hV.1 b hb)).2, hV.2⟩

theorem RealLinearMaps.orientationThroughTop (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) : OrientationDichotomyThroughTop L n k :=
  fun j hj => PeriodicLattice.Bond.xor_positive_opposite hL.two_le (by simp only [PeriodicLattice.levelDepth]; omega)

theorem MeanStableFields.fieldOfPositiveValues_of_pos {i : ℕ} (w : PositiveEdge L n k i → ComplexMatrix2)
    {b : Edge L n k i} (h : b.IsPositivelyOriented) : fieldOfPositiveValues w b = w ⟨b, h⟩ := by
  simp only [fieldOfPositiveValues, dif_pos h]
end YangMills.Construction.Tower
namespace YangMills.Construction.Tower.SmoothingDerivOnSides
open Set Filter PeriodicLattice Matrices
variable {L m K n : ℕ}
variable {B : BondAtLevel L m K n → ComplexMatrix2}
theorem expTwist_trivial (hC : B ∈ complexEdgeForms L m K n) (t : ℂ) (b : BondAtLevel L m K n) :
    expTwist (t • B) (trivialField L m K n) b = ComplexMatrix2.matExp (t • (Complex.I • B b)) := by
  simp only [expTwist, trivialField, Pi.smul_apply, mul_one]; split_ifs
  · rw [smul_comm]
  · rw [← Matrix.exp_neg, hC.2 b, smul_neg, smul_neg, neg_neg, smul_comm]

private theorem deriv_contour_eq (hC : B ∈ complexEdgeForms L m K n)
    (y : SiteAtLevel L m K (n + 1)) (x : SiteAtLevel L m K n) : logDirectionalDeriv
      (fun X => anchorMeanContourHolonomy (expTwist X (trivialField L m K n)) y x)
      (anchorMeanContourHolonomy (trivialField L m K n) y x) B = contourFormAverage B y x := by
  let C (t : ℂ) := expTwist (t • B) (trivialField L m K n)
  let W (t : ℂ) := anchorMeanContourHolonomy (C t) y x
  have htr (b : BondAtLevel L m K n) : ComplexMatrix2.fullTrace (B b) = 0 :=
    ComplexCoarsening.bondForm_apply_mem ComplexCoarsening.tracelessReal hC b
  have hd : HasDerivAt W (Complex.I • contourFormAverage B y x) 0 :=
    ContourHolonomyDerivative.statement_holds (A := B) (C := C) (expTwist_trivial hC) htr y x
  have hone : anchorMeanContourHolonomy (trivialField L m K n) y x = 1 := TrivialFieldProof.contour_one y x
  simp only [logDirectionalDeriv, hone, inv_one, mul_one]; change Complex.I⁻¹ • deriv W 0 = _
  rw [hd.deriv, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

theorem contourLogDrift_trivial (hB : B ∈ complexEdgeForms L m K n) :
    contourLogDrift (trivialField L m K n) B = cubeContourAverage L m K n B := funext fun y => by
  unfold contourLogDrift cubeContourAverage; congr 1
  exact finsum_mem_congr rfl fun x _ => deriv_contour_eq hB y x
end YangMills.Construction.Tower.SmoothingDerivOnSides
