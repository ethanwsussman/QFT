import YangMills.Flow.Towers.RelationsOfTheCovariantIteratesOnTheSidesProof
import YangMills.Lattice.Coordinates.TwistedMapsAndHessiansUnderIsometriesProof
open scoped Topology Matrix.Norms.L2Operator
namespace YangMills.Construction.Tower.RealLinearMaps
open Set Filter Matrices Matrices.GroupLieProduct
open GaugeCovarianceProof (det_eq_one_of_mem_compact)
section Level
variable {L n k j : ℕ}
theorem fieldOfPositiveValues_exp_mul (V A : Edge L n k j → ComplexMatrix2) :
    fieldOfPositiveValues (fun b : PositiveEdge L n k j =>
      ComplexMatrix2.matExp (Complex.I • A b.1) * V b.1) = PeriodicLattice.expTwist A V := by
  classical
  funext b; unfold fieldOfPositiveValues PeriodicLattice.expTwist
  if hb : b.IsPositivelyOriented then simp [hb] else ?neg
  · simp [hb, PeriodicLattice.Bond.opposite_isPositivelyOriented hb]

theorem analyticAt_expTwist [Fintype (Edge L n k j)] {V : Edge L n k j → ComplexMatrix2}
    (hV : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup) (A₀ : Edge L n k j → ComplexMatrix2) :
    AnalyticAt ℂ (fun A => PeriodicLattice.expTwist A V) A₀ := by
  have h (b : Edge L n k j) : AnalyticAt ℂ (fun A : Edge L n k j → ComplexMatrix2 =>
      ComplexMatrix2.matExp (Complex.I • A b) * V b) A₀ := by
    have hb : AnalyticAt ℂ (fun A : Edge L n k j → ComplexMatrix2 => Complex.I • A b) A₀ :=
      (Complex.I • (ContinuousLinearMap.proj b : (Edge L n k j → ComplexMatrix2) →L[ℂ] ComplexMatrix2)).analyticAt _
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hb).mul analyticAt_const
  refine AnalyticAt.pi fun b => ?_; by_cases hb : b.IsPositivelyOriented
  · simpa only [PeriodicLattice.expTwist, if_pos hb] using h b
  · simp only [PeriodicLattice.expTwist, if_neg hb]
    refine ComplexMatrix2.analyticAt_matrix_inverse (h b.opposite) ?_
    have hd : (V b.opposite).det = 1 := hV.1 b.opposite (Set.mem_univ _)
    rw [Matrix.det_mul,hd,mul_one]; exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)

theorem contDiffAt_expTwist_line [NeZero L] {U : Edge L n k j → ComplexMatrix2}
    (hU : U ∈ fieldSpace L n k j) (X : Edge L n k j → ComplexMatrix2) (t : ℝ) (m : WithTop ℕ∞) (b : Edge L n k j) :
    ContDiffAt ℝ m (fun s : ℝ => PeriodicLattice.expTwist (s • X) U b) t := by
  letI := Fintype.ofFinite (Edge L n k j)
  have ht : ContDiffAt ℝ m (fun s : ℝ => s • X) t := contDiffAt_id.smul contDiffAt_const
  have ha := analyticAt_expTwist (LevelwiseMeans.mem_fieldsIn_of_mem hU) (t • X)
  exact contDiffAt_pi.mp ((ha.contDiffAt.restrict_scalars ℝ).comp t ht) b

theorem expTwist_zero_smul {V : Edge L n k j → ComplexMatrix2}
    (hV : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup) (B : Edge L n k j → ComplexMatrix2) :
    PeriodicLattice.expTwist ((0 : ℂ) • B) V = V := by rw [zero_smul,CurveDifferentialsProof.expTwist_zero hV]
-- Lie Algebra
theorem inv_I_smul_deriv_mem {m : ℝ → ComplexMatrix2} {m' : ComplexMatrix2} (hm : HasDerivAt m m' 0) (h0 : m 0 = 1)
    (hr : ∀ᶠ r in 𝓝 (0 : ℝ), m r ∈ PeriodicLattice.compactGaugeGroup) :
    Complex.I⁻¹ • m' ∈ ComplexMatrix2.hermitianTraceless := by
  have hc : (m * fun r => star (m r)) =ᶠ[𝓝 0] fun _ => (1 : ComplexMatrix2) :=
    Filter.Eventually.mono hr fun r h => Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 h).1
  have h1 := ((hm.mul hm.star).congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ComplexMatrix2))
  rw [h0] at h1; simp only [star_one, mul_one, one_mul] at h1
  have h2 : star m' = -m' := eq_neg_of_add_eq_zero_right h1
  have hdet : HasDerivAt (fun t => (m t).det) (ComplexMatrix2.fullTrace m') 0 :=
    (ComplexMatrix2.hasFDerivAt_matrix_det_one.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hm h0.symm
  have h3 := hdet.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
    (show (fun t => (m t).det) =ᶠ[𝓝 0] fun _ => (1 : ℂ) from
      hr.mono fun _ ht => det_eq_one_of_mem_compact ht))
  refine ⟨?_, ?_⟩
  · change _ = star _; rw [star_smul, h2]; simp [Complex.inv_I]
  · simp only [ComplexMatrix2.fullTrace, Matrix.trace_smul] at h3 ⊢; rw [h3, smul_zero]
variable [Fintype (Edge L n k j)]
theorem exists_real_linear_log_deriv
    {h : (Edge L n k j → ComplexMatrix2) → ComplexMatrix2} {V : Edge L n k j → ComplexMatrix2}
    (hh : AnalyticAt ℂ h V) (hVc : V ∈ fieldsIn L n k j PeriodicLattice.complexGaugeGroup)
    (hcurve : ∀ B ∈ edgeFormSpace L n k j, ∀ᶠ t : ℝ in 𝓝 0,
      h (PeriodicLattice.expTwist ((t : ℂ) • B) V) ∈ PeriodicLattice.compactGaugeGroup) :
    ∃ Λ : edgeFormSpace L n k j →ₗ[ℝ] ComplexMatrix2.hermitianTraceless, ∀ B : edgeFormSpace L n k j,
        (Λ B : ComplexMatrix2) = logDirectionalDeriv (fun X => h (PeriodicLattice.expTwist X V)) (h V) B.1 := by
  have hW0 := (hcurve 0 (edgeFormSpace L n k j).zero_mem).self_of_nhds
  have he := CurveDifferentialsProof.expTwist_zero hVc; rw [Complex.ofReal_zero, zero_smul, he] at hW0
  have hunit : IsUnit (h V).det := by rw [det_eq_one_of_mem_compact hW0]; exact isUnit_one
  let H (A : Edge L n k j → ComplexMatrix2) := h (PeriodicLattice.expTwist A V) * (h V)⁻¹
  have hH : AnalyticAt ℂ H 0 := (hh.comp_of_eq (analyticAt_expTwist hVc 0) he).mul analyticAt_const
  let D := fderiv ℂ H 0
  have hd (B : edgeFormSpace L n k j) : HasDerivAt (fun t : ℂ => H (t • B.1)) (D B.1) 0 := by
    simpa only [HasLineDerivAt, zero_add] using hH.differentiableAt.hasFDerivAt.hasLineDerivAt B.1
  have hz (B : edgeFormSpace L n k j) : H ((0 : ℂ) • B.1) = 1 := by
    simp only [H,zero_smul,he,Matrix.mul_nonsing_inv _ hunit]
  let f := (Complex.I⁻¹ • D.toLinearMap).restrictScalars ℝ ∘ₗ (edgeFormSpace L n k j).subtype
  have hmem (B : edgeFormSpace L n k j) : f B ∈ ComplexMatrix2.hermitianTraceless := by
    refine inv_I_smul_deriv_mem (LevelwiseMeans.hasDerivAt_ofReal_of_complex (hd B))
      (by simpa only [Complex.ofReal_zero] using hz B) ?_
    exact (hcurve B.1 B.2).mono fun _ ht => ComplexMatrix2.specialUnitary.mul_mem ht
      (PeriodicLattice.BlockAverageContinuity.inv_mem_compactGaugeGroup hW0)
  refine ⟨f.codRestrict ComplexMatrix2.hermitianTraceless hmem, fun B => ?_⟩
  exact congrArg (Complex.I⁻¹ • ·) (hd B).deriv.symm
end Level
section Side
open scoped Classical
variable {L n k : ℕ}
variable {j : ℕ}
theorem inverseFourthPowerWeight_smul (X : ComplexMatrix2) : PeriodicLattice.inverseFourthPowerWeight L •
    X = ((L : ℝ) ^ (-4 : ℤ)) • X := algebraMap_smul ℂ ((L : ℝ) ^ (-4 : ℤ)) X
theorem exists_linear_block_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {i : ℕ}
    (hfin : ∀ y : Vertex L n k (i + 1), (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y).Finite)
    (F : Vertex L n k (i + 1) → Vertex L n k i → E → ComplexMatrix2)
    (hF : ∀ y, ∀ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y,
      ∃ Λ : E →ₗ[ℝ] ComplexMatrix2.hermitianTraceless, ∀ e, (Λ e : ComplexMatrix2) = F y x e) :
    ∃ T : E →ₗ[ℝ] vertexFunctionSpace L n k (i + 1), ∀ e, (T e : Vertex L n k (i + 1) → ComplexMatrix2) =
      fun y => PeriodicLattice.inverseFourthPowerWeight L •
        ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y, F y x e := by
  choose! Λ hΛ using hF
  let S : ∀ y : Vertex L n k (i + 1), E →ₗ[ℝ] ComplexMatrix2.hermitianTraceless := fun y =>
    ((L : ℝ) ^ (-4 : ℤ)) • ∑ x ∈ (hfin y).toFinset, Λ y x
  have hS (e) (y) : (S y e : ComplexMatrix2) = PeriodicLattice.inverseFourthPowerWeight L •
      ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y, F y x e := by
    rw [inverseFourthPowerWeight_smul, finsum_mem_eq_finite_toFinset_sum _ (hfin y)]
    simp only [S, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum]
    congr 1; exact Finset.sum_congr rfl fun x hx => hΛ y x ((hfin y).mem_toFinset.1 hx) e
  let M := LinearMap.pi fun y => ComplexMatrix2.hermitianTraceless.subtype ∘ₗ S y
  exact ⟨M.codRestrict _ (fun e => Submodule.mem_pi.2 fun y _ => (S y e).2), fun e => funext (hS e)⟩
noncomputable def conjugateAtPoint {ι : Type} {g : ComplexMatrix2} (hg : g ∈ ComplexMatrix2.specialUnitary) (x : ι) :
    hermitianTracelessFunctions ι →ₗ[ℝ] ComplexMatrix2.hermitianTraceless :=
  ((ComplexMatrix2.conjugateByLinear g).restrictScalars ℝ ∘ₗ
    LinearMap.proj x ∘ₗ (hermitianTracelessFunctions ι).subtype).codRestrict _
      fun l => ComplexMatrix2.conjugateBy_mem_hermitianTraceless hg _ (Submodule.mem_pi.1 l.2 x (mem_univ x))
noncomputable def covDiffOnRealForms (W : Edge L n k j → ComplexMatrix2)
    (hW : ∀ e, e.IsPositivelyOriented → W e ∈ PeriodicLattice.compactGaugeGroup)
    (hx : OrientationDichotomyAtLevel L n k j) :
    vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j where
  toFun l := ⟨covDiff W l, extendOddly_edgeForm hx fun e he =>
    ComplexMatrix2.hermitianTraceless.sub_mem
      (ComplexMatrix2.conjugateBy_mem_hermitianTraceless (hW e he) _ (l.2 _ (mem_univ _)))
      (l.2 _ (mem_univ _))⟩
  map_add' l l' := Subtype.ext (IterRelationsProof.covDiff_add W l.1 l'.1)
  map_smul' r l := Subtype.ext (funext fun e => by
    change covDiff W (r • l.1) e = r • covDiff W l.1 e
    simp only [covDiff, extendOddly, Pi.smul_apply, LeftChartGauge.conjugateBy_smul, smul_sub]
    split_ifs <;> simp only [smul_neg, smul_sub])

open PeriodicLattice in
theorem average_linear [NeZero L] {i : ℕ} {U : Edge L n k i → ComplexMatrix2} (hu : U ∈ fieldSpace L n k i) :
    ∃ A : vertexFunctionSpace L n k i →ₗ[ℝ] vertexFunctionSpace L n k (i+1),
      ∀ z, (A z).val = adjointCubeAverage U z.val :=
  exists_linear_block_sum (E := vertexFunctionSpace L n k i)
    (L:=L) (n:=n) (k:=k) (i:=i) (fun _ => Set.toFinite _)
    (fun y x l => ComplexMatrix2.conjugateBy (anchorMeanContourHolonomy U y x) (l.val x))
    (fun y x _ => ⟨conjugateAtPoint (anchorMeanContourHolonomy_mem_compact
      (fun b => hu.1 b trivial) y x) x, fun _ => rfl⟩)
theorem drift_linear (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {i : ℕ} (hi : i < k) {V : Edge L n k i → ComplexMatrix2} (hv : V ∈ fieldSpace L n k i) :
    ∃ T : edgeFormSpace L n k i →ₗ[ℝ] vertexFunctionSpace L n k (i+1), ∀ B, (T B).val = contourLogDrift V B.val := by
  letI : NeZero L := ⟨hL.pos.ne'⟩
  letI : Fintype (Edge L n k i) := Fintype.ofFinite _
  refine exists_linear_block_sum (E := edgeFormSpace L n k i) (L:=L) (n:=n)
    (k:=k) (i:=i) (fun y => Set.toFinite _) (fun y x B => logDirectionalDeriv
    (fun X => PeriodicLattice.anchorMeanContourHolonomy (PeriodicLattice.expTwist X V) y x)
    (PeriodicLattice.anchorMeanContourHolonomy V y x) (B : Edge L n k i → ComplexMatrix2)) (fun y x _ => ?_)
  refine exists_real_linear_log_deriv (L:=L) (n:=n) (k:=k) (j:=i) (V:=V)
    (h := fun W => PeriodicLattice.anchorMeanContourHolonomy W y x)
    (PeriodicLattice.analyticAt_anchorMeanContourHolonomy V y x) (LevelwiseMeans.mem_fieldsIn_of_mem hv) ?_
  refine @fun B hB => Eventually.of_forall fun t => ?_
  have hm := PeriodicLattice.TwistedTransport.expTwist_isGaugeField_compact (V := V) (A := t • B) (ℬ := Set.univ)
    (orientationThroughTop hL hn i hi.le) (fun _ _ => Set.mem_univ _) hv ((edgeFormSpace L n k i).smul_mem t hB)
  simpa only [Complex.coe_smul] using!
    PeriodicLattice.anchorMeanContourHolonomy_mem_compact (fun b => hm.1 b trivial) y x
end Side

theorem covDiffAt_apply {L n k j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j ≤ k) {U : Edge L n k j → ComplexMatrix2} (hU : U ∈ fieldSpace L n k j)
    (l : vertexFunctionSpace L n k j) : (covDiffAt U l).val = covDiff U l.val := Classical.epsilon_spec
    (p := fun T : vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j => ∀ f, (T f).val = covDiff U f.val)
    ⟨covDiffOnRealForms U (fun b _ => hU.1 b trivial) (orientationThroughTop hL hn j hj), fun _ => rfl⟩ l
end YangMills.Construction.Tower.RealLinearMaps
