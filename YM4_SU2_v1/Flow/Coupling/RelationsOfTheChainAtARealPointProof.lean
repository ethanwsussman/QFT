import YangMills.Flow.Coupling.ColourCoordinatesOfATowerProof
import YangMills.Flow.Towers.StepOfTheCovariantAveragesAtOneAtTheSideInfinityProof
import YangMills.Flow.Coupling.FormAfterTheChangeOfGaugeProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.ChainMapsAtMinimizersProof
noncomputable section
open Filter Tower Matrices
section Basics
variable {L n k j : ℕ} [NeZero L]
instance {L n k j : ℕ} [NeZero L] : Fintype (Edge L n k j) := Fintype.ofFinite _
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
instance {j : ℕ} : Fintype (Face L n k j) := Fintype.ofFinite _
instance {j : ℕ} : Fintype (PositiveEdge L n k j) := Fintype.ofFinite _
end Basics

variable {L n k : ℕ} [NeZero L]

theorem pairing_extendByZero (g : Vertex L n k k → ComplexMatrix2) (l : Vertex L n k 0 → ComplexMatrix2) :
    traceFinsumPairing (_root_.YangMills.Construction.Tower.extendByZero g) l = traceFinsumPairing g (restrictVertexFunction k l) := by
  classical
  haveI : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  haveI : Fintype (Vertex L n k k) := Fintype.ofFinite _
  have hle : PeriodicLattice.levelDepth k k ≤ PeriodicLattice.levelDepth k 0 := by
    simp only [PeriodicLattice.levelDepth]; omega
  let e : Vertex L n k k → Vertex L n k 0 := fun y => y.toSublattice (PeriodicLattice.levelDepth k 0)
  have he : Function.Injective e := fun ⦃a⦄ ⦃b⦄ h => by
    have h1 := congrArg (fun x : Vertex L n k 0 => (x : PeriodicLattice.FourTorus L n)) h
    simp only [e, SharedProofs.coe_toSublattice (NeZero.pos L) hle] at h1; exact Subtype.ext h1
  unfold traceFinsumPairing; rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]; symm
  refine Fintype.sum_of_injective e he _ _ (fun x hx => ?_) (fun y => ?_)
  · have h0 : _root_.YangMills.Construction.Tower.extendByZero g x = 0 := by
      simp only [_root_.YangMills.Construction.Tower.extendByZero]
      exact dif_neg fun ⟨y, hy⟩ => hx ⟨y, Subtype.ext ((SharedProofs.coe_toSublattice (NeZero.pos L) hle y).trans hy)⟩
    exact h0.symm ▸ (by simp [ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace])
  · have h1 : _root_.YangMills.Construction.Tower.extendByZero g (e y) = g y := congrFun (FibreActionProof.restrictVertexFunction_extendByZero g) y
    exact h1.symm ▸ (by rfl)
end
end YangMills.Construction.RunningCouplingSlope.ChainMapsAtMinimizersProof
namespace YangMills.Construction.RunningCouplingSlope.ChainRelationsProof
open Filter Tower Matrices
open MinimizerHessian (gaugeExpCurve gaugeExpCurve_mem_compact)
open GaugeChangeHessian (topDeriv_spec exists_gaugeOrbit_linear)
open MinimizerDrift (exists_chainDrift_linear)
section GaugeLevels
variable {L n k : ℕ} [NeZero L]
theorem adjointCubeAverage_add {j : ℕ} (W : Edge L n k j → ComplexMatrix2) (a b : Vertex L n k j → ComplexMatrix2) :
    adjointCubeAverage W (a + b) = adjointCubeAverage W a + adjointCubeAverage W b := funext fun y => by
  simp only [adjointCubeAverage, Pi.add_apply, LeftChartGauge.conjugateBy_add]
  rw [finsum_mem_add_distrib (Set.toFinite _), smul_add]
theorem gaugeOrbit_levels (hStep : Tower.CovDiffStepRelations) (hC : ContourMeanGaugeCovariant)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hxor : Tower.OrientationDichotomyThroughTop L n k) {X : ChainPoint L n k} (hX : IsCompactValued X)
    (l : vertexFunctionSpace L n k 0) {ζ : LevelForms L n k}
    (hζ : formValues ζ = gaugeOrbitValues X (l : Vertex L n k 0 → ComplexMatrix2)) : ∀ j, j ≤ k →
      tangentTransport X ζ j = covDiff (levelField X j)
          (restrictVertexFunction j (l : Vertex L n k 0 → ComplexMatrix2)) ∧
        composedCubeAverage X j l =
          restrictVertexFunction j (l : Vertex L n k 0 → ComplexMatrix2) + chainDrift X ζ j := fun j => by
  induction j with
  | zero =>
    intro _; rw [GaugeCovarianceProof.restrictVertexFunction_zero hL.pos]
    exact ⟨congrArg Prod.fst hζ,(add_zero _).symm⟩
  | succ j ih =>
    intro hj; have h : j < k := hj
    have hr : ∀ z, restrictVertexFunction j (l : Vertex L n k 0 → ComplexMatrix2) z ∈
        ComplexMatrix2.hermitianTraceless := fun _ => MinimizerDrift.vertexFunction_apply_mem l _
    refine ⟨?_,?_⟩
    · refine SharedProofs.eq_of_eq_on_positive (MinimizerDrift.tangentTransport_mem_edgeFormSpace hxor hX ζ hj).2
        (extendOddly_rev (hxor _ hj) _) fun b hb => ?_
      have horbit := MeanOrbit.normalizedMean_covDiff hC hL hn h (hX.2 j h.le) _ hr b hb
        (SharedProofs.meanRadius_ne_zero hX ⟨j,h⟩ ⟨b,hb⟩)
      have he : (ζ.2 ⟨j,h⟩ : Edge L n k (j+1) → ComplexMatrix2) =
          (gaugeOrbitValues X l.val).2 ⟨j,h⟩ := congrFun (congrArg Prod.snd hζ) _
      rw [MinimizerDrift.tangentTransport_succ_pos X ζ h hb,(ih h.le).1,horbit,
        GaugeCovarianceProof.restrictVertexFunction_succ hL.pos j,he]
      simp only [covDiff,gaugeOrbitValues,extendOddly,if_pos hb,dif_pos hb,
        TransportLocality.levelField_positive X h hb,
        ComplexMatrix2.conjugateBy,Matrix.mul_inv_rev,mul_sub,sub_mul,mul_assoc]
      abel
    have hdrift := hStep L hL n k j hn h _ (hX.2 j h.le) _ hr
    rw [composedCubeAverage, chainDrift, (ih h.le).2, adjointCubeAverage_add, (ih h.le).1, hdrift,
      GaugeCovarianceProof.restrictVertexFunction_succ hL.pos j]
    abel
end GaugeLevels
theorem contourDriftAtCompactPoint
    (hB : PeriodicLattice.BlockPaths.ForAverages) (hBlk : Tower.BlockStructure) : Tower.CovDiffStepRelations := by
  intro L hL n k j hn hj V hV l hl; haveI : NeZero L := ⟨hL.pos.ne'⟩
  funext y; have hp := hBlk L n k j hL hn hj
  let B := PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y
  have hcard : B.ncard = L ^ 4 :=
    (PeriodicLattice.ncard_vertices_in_subtype (hp.subset_sublattice y)).trans (hp.ncard_eq y)
  have hterm (x : Vertex L n k j) (hxy : x ∈ B) : logDirectionalDeriv
    (fun X => PeriodicLattice.anchorMeanContourHolonomy (PeriodicLattice.expTwist X V) y x)
    (PeriodicLattice.anchorMeanContourHolonomy V y x) (covDiff V l) = ComplexMatrix2.conjugateBy
    (PeriodicLattice.anchorMeanContourHolonomy V y x) (l x) - restrictVertexFunction (j + 1) l y := by
    have hc := (((hB L n k hL.1 hL.2 hn j hj).1 y).2 x hxy).2
    have hg := PeriodicLattice.anchorMeanContourHolonomy_mem_compact (fun b => hV.1 b trivial) y x
    exact MeanOrbit.logDirectionalDeriv_of_covariance hV l hl (fun U => PeriodicLattice.anchorMeanContourHolonomy U y x)
      (y.toSublattice (PeriodicLattice.levelDepth k j)) x (FibreActionProof.isUnit_det_of_compact hg)
      (fun r => PeriodicLattice.anchorMeanContourHolonomy_gauge (gaugeExpCurve_mem_compact hl r) hc)
      (PeriodicLattice.analyticAt_anchorMeanContourHolonomy V y x)
  simp only [contourLogDrift,adjointCubeAverage,Pi.sub_apply]
  rw [finsum_mem_congr rfl hterm,finsum_mem_sub_distrib _ _ (Set.toFinite B),smul_sub,
    PeriodicLattice.blockWeight_smul_finsum_const hL.pos.ne' hcard]
open ChainMapsAtMinimizersProof in
theorem chainMapsAtCompactPoints (hC : ContourMeanGaugeCovariant)
    (hStep : Tower.CovDiffStepRelations) (hIter : Tower.AdjointCubeAverageMulTranspose) :
    ChainMapsAtCompactPoints := fun L hL k n hk hn X hX => by
  haveI : NeZero L := ⟨hL.pos.ne'⟩
  have hxor : Tower.OrientationDichotomyThroughTop L n k := RealLinearMaps.orientationThroughTop hL hn
  have hOrb : IsGaugeOrbitMap X (gaugeOrbitMap X) :=
    Classical.epsilon_spec (p := IsGaugeOrbitMap X) (exists_gaugeOrbit_linear hxor hX)
  have hDr : IsChainDriftMap X (chainDriftMap X) :=
    Classical.epsilon_spec (p := IsChainDriftMap X) (exists_chainDrift_linear hL hn hX k le_rfl)
  have hTop := topDeriv_spec hxor hX
  have hLev (l) := gaugeOrbit_levels hStep hC hL hn hxor hX l (hOrb l)
  have htd := RealLinearMaps.covDiffAt_apply hL hn le_rfl (hX.2 k le_rfl)
  have hcd : ∀ l : vertexFunctionSpace L n k 0, (covDiffLinear L n k X.fine l).val = covDiff X.fine l.val :=
    RealLinearMaps.covDiffAt_apply hL hn (Nat.zero_le k) (hX.2 0 (Nat.zero_le _))
  have hshift (ξ) : (shiftedGaugeMap X ξ).val = shiftedGaugeValues X ξ := by
    exact congrArg₂ (· + ·) (hTop ξ) ((htd (chainDriftMap X ξ)).trans (congrArg (covDiff (levelField X k)) (hDr ξ)))
  obtain ⟨_, hlift⟩ := IterRelationsProof.iterate_average_transpose (Vertex L n k) (fun i =>
    adjointCubeAverage (levelField X i)) (composedCubeAverage X) (PeriodicLattice.inverseFourthPowerWeight L)
    (fun _ => rfl) (fun _ _ => rfl) (fun i hi => hIter L hL n k i hn hi _ (hX.2 i hi.le)) k le_rfl
  have hgt := Quiet.average_pair X
  have hwt (g : Vertex L n k k → ComplexMatrix2) :
      PeriodicLattice.inverseFourthPowerWeight L ^ k • g = ((L : ℝ) ^ (4 * k))⁻¹ • g := by
    rw [PeriodicLattice.inverseFourthPowerWeight, ← Complex.ofReal_pow, Complex.coe_smul, zpow_neg, inv_pow, pow_mul]
    norm_cast
  have htop_orbit (l) : topDeriv X (gaugeOrbitMap X l) = covDiffAt (levelField X k) (restrictToTopLinear L n k l) := by
    exact Subtype.ext ((hTop _).trans ((hLev l k le_rfl).1.trans ((htd (restrictToTopLinear L n k l)).symm)))
  have hia (l : vertexFunctionSpace L n k 0) : (composedCubeAverageLinear X l).val = composedCubeAverage X k l.val := by
    rw [(hLev l k le_rfl).2]; exact congrArg (restrictVertexFunction k l.val + ·) (hDr (gaugeOrbitMap X l))
  have hfirst (l) : (gaugeOrbitMap X l).1 = covDiffLinear L n k X.fine l :=
    Subtype.ext ((congrArg Prod.fst (hOrb l)).trans (hcd l).symm)
  have hga (g) : composedCubeAverageLinear X
      (composedTranspose X g) = ((L : ℝ) ^ (4 * k))⁻¹ • g := Subtype.ext (by
    obtain ⟨r, hr, hr'⟩ := hlift g
    have e : composedTranspose X g = r := Quiet.vertex_eq_of_pairings fun f => by
      have hp := hgt g f; rw [hia] at hp; exact hp.trans (hr f.1).symm
    exact (hia _).trans ((congrArg (fun u => composedCubeAverage X k u)
      (congrArg Subtype.val e)).trans (hr'.trans (hwt _))))
  exact
    { topDeriv_spec := hTop
      orbit_spec := hOrb
      shifted_spec := hshift
      drift_spec := hDr
      extend_pairing := fun g l => pairing_extendByZero g.val l.val
      restrict_extend := fun g => Subtype.ext (FibreActionProof.restrictVertexFunction_extendByZero g.val)
      orbit_levels := fun l j hj => (hLev l j hj).1
      topDeriv_surjective := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < k from hk).ne'
        exact fun β => ⟨singleNoiseTangent (Fin.last k') β, Subtype.ext
          ((hTop _).trans (tangentTransport_singleNoise_at X (Fin.last k') β))⟩
      topDeriv_orbit := htop_orbit
      mean_apply := hia
      fine_apply := hcd
      orbit_fst := hfirst
      iterTranspose_pairing := hgt
      iterAverage_transpose := hga }
end YangMills.Construction.RunningCouplingSlope.ChainRelationsProof
