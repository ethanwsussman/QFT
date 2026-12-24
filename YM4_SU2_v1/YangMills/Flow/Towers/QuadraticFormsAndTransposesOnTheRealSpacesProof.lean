import YangMills.Gibbs.Coordinates.AveragingMapIsABorelMapProof
import YangMills.Flow.Towers.LinearMapsOnTheRealSpacesProof
namespace YangMills.Construction.Tower.RealFieldKernels
open Matrices (ComplexMatrix2)
theorem _root_.YangMills.SharedProofs.pauliCoeff_im_eq_zero {X : ComplexMatrix2}
    (hX : X ∈ ComplexMatrix2.hermitianTraceless) (a : Fin 3) : (pauliCoeff a X).im = 0 := by
  obtain ⟨hh, ht⟩ := id hX
  have h₁₀ : X 1 0 = star (X 0 1) := congrFun (congrFun hh 1) 0
  have hi : (X 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hh 0) 0); simp at this; linarith
  rw [HessianOfFormMatrix.pauliCoeff_eq_coord (ht : X ∈ ComplexMatrix2.traceless)]
  fin_cases a
  · simp [OneLoop.pauliCoordinateEquiv, h₁₀]
  · simp [OneLoop.pauliCoordinateEquiv, h₁₀, Complex.div_im]
  · simpa [OneLoop.pauliCoordinateEquiv] using hi
end YangMills.Construction.Tower.RealFieldKernels
namespace YangMills.Construction.Tower.RealQuadraticTransposes
open scoped Matrix.Norms.L2Operator
open Matrices
theorem halfI_smul_bracket_mem {X Y : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.hermitianTraceless)
    (hY : Y ∈ ComplexMatrix2.hermitianTraceless) : (Complex.I / 2) • ⁅X, Y⁆ ∈ ComplexMatrix2.hermitianTraceless := by
  refine ⟨?_, ?_⟩
  · have hs : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.ext_iff]; norm_num
    simp only [Ring.lie_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, ← hX.1, ← hY.1, hs]
    rw [neg_smul, ← smul_neg, neg_sub]
  · show Matrix.trace _ = 0
    rw [Matrix.trace_smul, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
end YangMills.Construction.Tower.RealQuadraticTransposes
namespace YangMills.Construction.Tower
open Matrices PeriodicLattice

/-- Pull the test field back from the unique block containing each site,
conjugating by the inverse transport. The two conjugations cancel on
averaging. Cyclicity of the trace gives the transpose identity. -/
theorem adjointCubeAverageMulTranspose_proof (hBlocks : BlockStructure) :
    AdjointCubeAverageMulTranspose := fun L hL n k j hn hj V hV => by
  classical
  letI : NeZero L := ⟨hL.pos.ne'⟩
  let X := Vertex L n k j; let Y := Vertex L n k (j + 1)
  let B (y : Y) := sitesInBlock (levelDepth k j) y
  let W (y : Y) (x : X) := anchorMeanContourHolonomy V y x; let w := inverseFourthPowerWeight L
  have hW (y x) : W y x ∈ compactGaugeGroup := anchorMeanContourHolonomy_mem_compact (fun b => hV.1 b trivial) y x
  have hu (y x) : IsUnit (W y x).det := by rw [(Matrix.mem_specialUnitaryGroup_iff.mp (hW y x)).2]; exact isUnit_one
  have hc := hBlocks L n k j hL hn hj
  have hcard (y : Y) : (B y).ncard = L ^ 4 := (ncard_vertices_in_subtype (hc.subset_sublattice y)).trans (hc.ncard_eq y)
  choose Yof hYof huniq using (show ∀ x : X, ∃! y : Y, x ∈ B y from hc.existsUnique_mem)
  have hY (y : Y) (x : X) : x ∈ B y ↔ Yof x = y := ⟨fun h => (huniq x y h).symm,fun h => h ▸ hYof x⟩
  have hfin (y : Y) := Set.toFinite (B y)
  constructor
  · intro c f; funext y
    change w • ∑ᶠ x ∈ B y, ComplexMatrix2.conjugateBy (W y x) (c • f x) =
      c • w • ∑ᶠ x ∈ B y, ComplexMatrix2.conjugateBy (W y x) (f x)
    simp only [finsum_mem_eq_finite_toFinset_sum _ (hfin y),
      GaugeCovarianceProof.conjugateBy_smul,← Finset.smul_sum,smul_comm c w]
  intro g; let F (x : X) := w • ComplexMatrix2.conjugateBy (W (Yof x) x)⁻¹ (g.1 (Yof x))
  have hF : F ∈ (pairedFunctions X).realSubmodule := Submodule.mem_pi.2 fun x _ => by
    dsimp only [F,w,inverseFourthPowerWeight]; rw [Complex.coe_smul]
    exact ComplexMatrix2.hermitianTraceless.smul_mem _ (ComplexMatrix2.conjugateBy_mem_hermitianTraceless
        (BlockAverageContinuity.inv_mem_compactGaugeGroup (hW _ _)) _ (g.2 _ trivial))
  refine ⟨⟨F,hF⟩,fun f => ?_,funext fun y => ?_⟩
  · letI := Fintype.ofFinite X; letI := Fintype.ofFinite Y
    change traceFinsumPairing (ι := X) F f = traceFinsumPairing (ι := Y) g.1 (adjointCubeAverage V f)
    unfold traceFinsumPairing
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := Yof) (fun x _ => Finset.mem_univ (Yof x))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hf : (hfin y).toFinset = Finset.univ.filter (fun x => Yof x = y) := by
      ext x; simpa only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hY y x
    unfold adjointCubeAverage; rw [finsum_mem_eq_finite_toFinset_sum _ (hfin y),hf,mul_smul_comm,Finset.mul_sum]
    simp only [ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace,Matrix.trace_smul,Matrix.trace_sum,
      smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxy : Yof x = y := (Finset.mem_filter.1 hx).2
    have ht : Matrix.trace ((W y x)⁻¹ * g.1 y * W y x * f x) = Matrix.trace (g.1 y * (W y x * f x * (W y x)⁻¹)) := by
      rw [mul_assoc,mul_assoc,Matrix.trace_mul_comm]; simp only [mul_assoc]
    simp only [F,hxy,ComplexMatrix2.conjugateBy,Matrix.nonsing_inv_nonsing_inv _ (hu y x),
      smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
    rw [ht]
  · have hterm (x : X) (hx : x ∈ B y) : ComplexMatrix2.conjugateBy (W y x) (F x) = w • g.1 y := by
      simp only [F,(hY y x).mp hx,GaugeCovarianceProof.conjugateBy_smul,
        ComplexMatrix2.conjugateBy_conjugateBy_inv_of_isUnit (hu y x)]
    change w • ∑ᶠ x ∈ B y, ComplexMatrix2.conjugateBy (W y x) (F x) = w • g.1 y
    rw [finsum_mem_congr rfl hterm]; exact blockWeight_smul_finsum_const hL.pos.ne' (hcard y) _
end YangMills.Construction.Tower
