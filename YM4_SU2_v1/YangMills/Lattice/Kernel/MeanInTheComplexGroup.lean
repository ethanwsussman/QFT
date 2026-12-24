import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
namespace YangMills.Construction.PeriodicLattice
open Matrices
variable {ι : Type} [Fintype ι]

/-- For the auxiliary gauge, use a single anchor corrected by the mean
skew difference of the paths. The adjugate in dimension two is linear,
so this is entire even away from the group. -/
def anchorGenerator (V : ι → ComplexMatrix2) (a : ι) : ComplexMatrix2 :=
  (2 * (Fintype.card ι : ℂ))⁻¹ • ∑ i, (V i * (V a).adjugate - V a * (V i).adjugate)

variable [One ι]

/-- The identity permutation is the anchor. -/
def anchorMean (V : ι → ComplexMatrix2) : ComplexMatrix2 := ComplexMatrix2.matExp (anchorGenerator V 1) * V 1

theorem anchorMean_const (W : ComplexMatrix2) : anchorMean (fun _ : ι => W) = W := by
  simp [anchorMean, anchorGenerator, ComplexMatrix2.matExp, NormedSpace.exp_zero]

theorem analyticAt_anchorMean (V : ι → ComplexMatrix2) : AnalyticAt ℂ anchorMean V := by
  let a : ι := 1
  have hp (i : ι) : AnalyticAt ℂ (fun W : ι → ComplexMatrix2 => W i) V :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ComplexMatrix2) i).analyticAt V
  have ha (i : ι) : AnalyticAt ℂ (fun W : ι → ComplexMatrix2 => (W i).adjugate) V :=
    (ComplexMatrix2.adjugateContinuousLinear.analyticAt _).comp (hp i)
  have hg : AnalyticAt ℂ (fun W => anchorGenerator W a) V := by
    unfold anchorGenerator
    exact AnalyticAt.fun_smul analyticAt_const (Finset.analyticAt_fun_sum _ fun i _ =>
      ((hp i).mul (ha a)).sub ((hp a).mul (ha i)))
  exact (AnalyticAt.comp (g := ComplexMatrix2.matExp) (NormedSpace.exp_analytic _) hg).mul (hp a)

private theorem anchor_trace (X Y : ComplexMatrix2) : (X * Y.adjugate - Y * X.adjugate).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem anchorMean_mem_group (V : ι → ComplexMatrix2) (hV : ∀ i, V i ∈ complexGaugeGroup) :
    anchorMean V ∈ complexGaugeGroup := by
  change (anchorMean V).det = 1; rw [anchorMean, Matrix.det_mul, show (V 1).det = 1 from hV _, mul_one]
  apply SpinHarmonics.det_matExp_of_trace_eq_zero
  simp only [anchorGenerator, ComplexMatrix2.fullTrace, Matrix.trace_smul, Matrix.trace_sum,
    anchor_trace, Finset.sum_const_zero, smul_zero]

theorem anchorMean_mem_compact (V : ι → ComplexMatrix2) (hV : ∀ i, V i ∈ compactGaugeGroup) :
    anchorMean V ∈ compactGaugeGroup := by
  have hd (i) : (V i).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (hV i)).2
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, anchorMean_mem_group V hd⟩
  rw [anchorMean]; refine Submonoid.mul_mem _ ?_ ((Matrix.mem_specialUnitaryGroup_iff.mp (hV _)).1)
  have hstar (i) : (V i).adjugate = star (V i) := by
    rw [← ComplexMatrix2.inv_eq_star_of_mem_specialUnitary (hV i), Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  let : NormedAlgebra ℚ ComplexMatrix2 := NormedAlgebra.restrictScalars ℚ ℝ ComplexMatrix2
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  simp only [skewAdjoint.mem_iff, anchorGenerator, hstar, star_smul, star_sum, star_sub, star_mul, star_star,
    star_inv₀, star_natCast, star_ofNat, mul_comm (Fintype.card ι : ℂ), ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]

theorem anchorMean_covariant (V : ι → ComplexMatrix2) {g h : ComplexMatrix2} (hg : g ∈ complexGaugeGroup)
    (hh : h ∈ complexGaugeGroup) : anchorMean (fun i => g * V i * h) = g * anchorMean V * h := by
  change g.det = 1 at hg; change h.det = 1 at hh
  have hu : IsUnit g.det := by rw [hg]; exact isUnit_one
  have cancel (X : ComplexMatrix2) : h * (h.adjugate * X) = X := by
    rw [← mul_assoc, Matrix.mul_adjugate, hh, one_smul, one_mul]
  have ht (A B : ComplexMatrix2) : g * A * h * (g * B * h).adjugate = g * (A * B.adjugate) * g⁻¹ := by
    simp only [Matrix.adjugate_mul_distrib, mul_assoc, cancel, Matrix.inv_def, hg, Ring.inverse_one, one_smul]
  have hgen (a) : anchorGenerator (fun i => g * V i * h) a = g * anchorGenerator V a * g⁻¹ := by
    simp only [anchorGenerator, ht, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]
  rw [anchorMean, anchorMean, hgen, ComplexMatrix2.matExp, Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).2 hu)]
  simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

variable {L m : ℕ} {j j' : ℤ}
def anchorMeanContourHolonomy (U : Bond L m j' → ComplexMatrix2) (y : Site L m j)
    (x : Site L m j') : ComplexMatrix2 := anchorMean (contourHolonomies U y x)

theorem analyticAt_pathHolonomy [Fintype (Bond L m j')]
    (U : Bond L m j' → ComplexMatrix2) (p : List (Bond L m j')) : AnalyticAt ℂ (fun V => pathHolonomy V p) U := by
  induction p with
  | nil => simpa [pathHolonomy] using
      (show AnalyticAt ℂ (fun _ => (1 : ComplexMatrix2)) U from analyticAt_const)
  | cons b p ih =>
    have h : AnalyticAt ℂ (fun V : Bond L m j' → ComplexMatrix2 => V b) U :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Bond L m j' => ComplexMatrix2) b).analyticAt U
    simpa only [pathHolonomy, List.map_cons, List.prod_cons] using! h.mul ih

theorem analyticAt_anchorMeanContourHolonomy [Fintype (Bond L m j')] (U : Bond L m j' → ComplexMatrix2)
    (y : Site L m j) (x : Site L m j') : AnalyticAt ℂ (fun V => anchorMeanContourHolonomy V y x) U := by
  refine (analyticAt_anchorMean (contourHolonomies U y x)).comp
    (f := fun V => contourHolonomies V y x) (analyticAt_pi_iff.2 fun i => ?_)
  exact analyticAt_pathHolonomy U (orderedContour y x i)

theorem anchorMeanContourHolonomy_mem_compact {U : Bond L m j' → ComplexMatrix2}
    (hU : ∀ b, U b ∈ compactGaugeGroup) (y : Site L m j) (x : Site L m j') : anchorMeanContourHolonomy U y x ∈
    compactGaugeGroup := anchorMean_mem_compact (contourHolonomies U y x) fun i =>
    pathHolonomy_mem_submonoid ComplexMatrix2.specialUnitary (γ := orderedContour y x i) fun b _ => hU b

theorem anchorMeanContourHolonomy_gauge {U : Bond L m j' → ComplexMatrix2}
    {u : Site L m j' → ComplexMatrix2} (hu : ∀ z, u z ∈ compactGaugeGroup) {y : Site L m j}
    {x : Site L m j'} (hc : ContourCoordinates y x) : anchorMeanContourHolonomy (gaugeTransform u U) y x =
    u (y.toSublattice j') * anchorMeanContourHolonomy U y x * (u x)⁻¹ := by
  have hd (z) : (u z).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (hu z)).2
  have hi (z) : IsUnit (u z).det := by rw [hd]; exact isUnit_one
  have he : contourHolonomies (gaugeTransform u U) y x =
      fun i => u (y.toSublattice j') * contourHolonomies U y x i * (u x)⁻¹ :=
    funext fun i => pathHolonomy_gaugeTransform_of_isUnit U u _ _ _
      (hc i) (hi _) (fun _ _ => hi _)
  unfold anchorMeanContourHolonomy
  rw [he, anchorMean_covariant _ (hd _) (show ((u x)⁻¹).det = 1 by
    rw [Matrix.det_nonsing_inv, hd, Ring.inverse_one])]
end YangMills.Construction.PeriodicLattice
end
