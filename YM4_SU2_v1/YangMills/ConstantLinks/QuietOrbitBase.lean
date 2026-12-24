import YangMills.ConstantLinks.StationaryLift
import YangMills.ConstantLinks.WaveTarget

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open scoped Matrix.Norms.L2Operator
open Set Filter Matrices TheStatementsProvedTogether YangMills.Construction.Tower
open Tower.GaugeCovarianceProof (det_eq_one_of_mem_compact
  conjugateBy_smul conjugateBy_zero restrictVertexFunction_mem)
open Tower.LeftChartGauge (adjointForm_add adjointVertexFn_add adjointForm_of_positive conjugateBy_add)
open Tower.GaugeCovarianceProof (TowerData)

/-! Geometric identities for gauge covariance of the chain. -/
alias inv_mem_compact := _root_.YangMills.Construction.PeriodicLattice.BlockAverageContinuity.inv_mem_compactGaugeGroup
alias conj_conj_gauge := _root_.YangMills.Construction.Tower.GaugeCovarianceProof.conjugateBy_conjugateBy_gauge

variable {L n k i : ℕ} {V : Edge L n k i → ComplexMatrix2} {u : Vertex L n k i → ComplexMatrix2} in
theorem det_of_gauge (hu : u ∈ gaugeGroupAt L n k i) (x : Vertex L n k i) : (u x).det = 1 :=
  det_eq_one_of_mem_compact (hu x)

section
variable {L n k j : ℕ} {v : Vertex L n k 0 → ComplexMatrix2}

-- Chain Facts
theorem det_restrict (hd : ∀ x, (v x).det = 1) (i : ℕ) (x : Vertex L n k i) :
    (restrictVertexFunction i v x).det = 1 := hd _
theorem restrict_toSublattice (T : TowerData L n k) (y : Vertex L n k (j + 1)) :
    restrictVertexFunction j v (y.toSublattice (PeriodicLattice.levelDepth k j)) = restrictVertexFunction (j + 1) v y :=
  congrFun (Tower.GaugeCovarianceProof.restrictVertexFunction_succ T.admissible.pos j v) y
theorem levelField_gauge (T : TowerData L n k) (hd : ∀ x, (v x).det = 1) (X : ChainPoint L n k) : ∀ j ≤ k, levelField
    (gaugeTransformPoint v X) j = PeriodicLattice.gaugeTransform (restrictVertexFunction j v) (levelField X j) := by
  exact FibreActionProof.levelField_gaugeTransformPoint plain_average_gauge_covariant T.admissible T.side_pos X hd
theorem logRadiusSum_gauge (T : TowerData L n k) (hd : ∀ x, (v x).det = 1) (X : ChainPoint L n k) :
    logRadiusSum (gaugeTransformPoint v X) = logRadiusSum X := by
  unfold logRadiusSum; refine Finset.sum_congr rfl fun i _ => finsum_congr fun c => ?_
  rw [FibreActionProof.meanRadius_gaugeTransformPoint plain_average_gauge_covariant T.admissible T.side_pos X hd]
theorem chainAction_gauge (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) (a : ℝ)
    (X : ChainPoint L n k) (hX : X.fine ∈ fieldSpace L n k 0) :
    chainAction a (gaugeTransformPoint v X) = chainAction a X :=
  FibreActionProof.chainAction_gaugeTransformPoint plain_average_gauge_covariant
    T.admissible T.side_pos tower_action_properties a hX hv
theorem conjugated_level {ξ ξ' : LevelForms L n k} (h : IsConjugatedCurrent v ξ ξ') (i : Fin k)
    {c : Edge L n k (i+1)} (hc : c.IsPositivelyOriented) : (ξ'.2 i).val c = ComplexMatrix2.conjugateBy
    (restrictVertexFunction (i+1) v c.source) ((ξ.2 i).val c) := (congrFun (congrFun (congrArg Prod.snd h) i) c).trans
    (adjointForm_of_positive (restrictVertexFunction (i+1) v) (ξ.2 i).val hc)
theorem expMove_gauge (hd : ∀ x, (v x).det = 1) (X : ChainPoint L n k)
    {ξ ξ' : LevelForms L n k} (h : IsConjugatedCurrent v ξ ξ') :
    expMove ξ' (gaugeTransformPoint v X) = gaugeTransformPoint v (expMove ξ X) := by
  have h1 : (ξ'.1 : Edge L n k 0 → ComplexMatrix2) = adjointForm v ξ.1 := congrArg Prod.fst h
  unfold expMove gaugeTransformPoint; congr 1
  · exact h1.symm ▸ LeftChartGauge.expTwist_adjointForm_gaugeTransform v hd _ _
  · funext i c; rw [conjugated_level h i c.2]
    exact LeftChartGauge.matExp_conjugateBy_mul _ _ _ _ (det_restrict hd _ _)
theorem expMove_fine_mem (T : TowerData L n k) {X : ChainPoint L n k}
    (hX : X.fine ∈ fieldSpace L n k 0) (η : LevelForms L n k) : (expMove η X).fine ∈ fieldSpace L n k 0 :=
  PeriodicLattice.expTwist_compact_of_positive (A := η.1.val) (U := X.fine)
    (PeriodicLattice.Bond.opposite_positive_iff_of_exclusive (fun _ hb => T.opposite_not_pos (Nat.zero_le k) hb))
    (Tower.expMul_mem_compact_of_realForm (k := k) (j := 0) (A := η.1.val) η.1.2.1 hX)
theorem leftSecondDeriv_gauge (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) (a : ℝ)
    {X : ChainPoint L n k} (hX : X.fine ∈ fieldSpace L n k 0) (A : LevelForms L n k →ₗ[ℝ] LevelForms L n k)
    (hA : ∀ ξ, IsConjugatedCurrent v ξ (A ξ)) (ξ ξ' : LevelForms L n k) : leftSecondDeriv
    (chainAction a) (gaugeTransformPoint v X) (A ξ) (A ξ') = leftSecondDeriv (chainAction a) X ξ ξ' := by
  have key (s t : ℝ) : chainAction a (expMove (s • A ξ + t • A ξ') (gaugeTransformPoint v X)) =
      chainAction a (expMove (s • ξ + t • ξ') X) := by
    have hb := expMove_fine_mem T hX (s • ξ + t • ξ')
    have e : s • A ξ + t • A ξ' = A (s • ξ + t • ξ') := by rw [map_add, map_smul, map_smul]
    rw [e, expMove_gauge (det_of_gauge hv) X (hA _), chainAction_gauge T hv a _ hb]
  simp only [leftSecondDeriv, key]
-- Rotated Values
noncomputable def conjEquivReal {g : ComplexMatrix2} (hg : g.det = 1) : ComplexMatrix2 ≃L[ℝ] ComplexMatrix2 :=
  (Tower.GaugeCovarianceProof.conjEquiv hg).restrictScalars ℝ
theorem conjEquivReal_apply {g : ComplexMatrix2} (hg : g.det = 1) (Y : ComplexMatrix2) :
    conjEquivReal hg Y = ComplexMatrix2.conjugateBy g Y := Tower.GaugeCovarianceProof.conjEquiv_apply hg Y
noncomputable def rotateValues (v : Vertex L n k 0 → ComplexMatrix2) (x : LevelValues L n k) : LevelValues L n k :=
  (adjointForm v x.1, fun i => adjointForm (restrictVertexFunction ((i : ℕ) + 1) v) (x.2 i))
theorem levelPairing_rotateValues (hd : ∀ x, (v x).det = 1) (x y : LevelValues L n k) :
    levelPairing (rotateValues v x) (rotateValues v y) = levelPairing x y := by
  unfold levelPairing rotateValues
  simp only [Tower.LeftChartGauge.edgeFormPairing_adjointForm _ hd, Tower.LeftChartGauge.edgeFormPairing_adjointForm _ (det_restrict hd _)]
theorem holLeftDifferential_gauge (T : TowerData L n k) (hj : j < k) {u : Vertex L n k j → ComplexMatrix2}
    (hd : ∀ x, (u x).det = 1) (W B : Edge L n k j → ComplexMatrix2) {c : Edge L n k (j + 1)}
    (hc : c.IsPositivelyOriented) : holLeftDifferential normalizedMean (PeriodicLattice.gaugeTransform u W)
    (adjointForm u B) c = ComplexMatrix2.conjugateBy (u (c.source.toSublattice (PeriodicLattice.levelDepth k j)))
    (holLeftDifferential normalizedMean W B c) := by
  have hg := hd (c.source.toSublattice (PeriodicLattice.levelDepth k j))
  simp only [holLeftDifferential, extendOddly, if_pos hc]
  refine Tower.GaugeCovarianceProof.logDirectionalDeriv_conj hg fun t => ?_
  have transport (V : Edge L n k j → ComplexMatrix2) :=
    (plain_average_gauge_covariant L T.admissible n k j T.side_pos hj V u hd c hc).2
  rw [Tower.GaugeCovarianceProof.smul_adjointForm, LeftChartGauge.expTwist_adjointForm_gaugeTransform u hd,
    transport, transport, Tower.GaugeCovarianceProof.mul_inv_gauge_conj (hd _)]
theorem tangentTransport_gauge (T : TowerData L n k) (hd : ∀ x, (v x).det = 1) (X : ChainPoint L n k)
    {ξ ξ' : LevelForms L n k} (h : IsConjugatedCurrent v ξ ξ') : ∀ j ≤ k, tangentTransport
    (gaugeTransformPoint v X) ξ' j = adjointForm (restrictVertexFunction j v) (tangentTransport X ξ j) := by
  haveI : NeZero L := ⟨T.admissible.pos.ne'⟩
  intro j
  induction j with
  | zero =>
    intro _; show (ξ'.1 : Edge L n k 0 → ComplexMatrix2) = adjointForm (restrictVertexFunction 0 v) ξ.1
    exact (@Tower.GaugeCovarianceProof.restrictVertexFunction_zero _ n k T.admissible.pos v).symm ▸ congrArg Prod.fst h
  | succ j ih =>
    intro hj; have hlt : j < k := hj
    refine SharedProofs.eq_of_eq_on_positive
      (by simp only [tangentTransport,dif_pos hlt]; exact extendOddly_rev (T.orientation _ hj) _)
      (extendOddly_rev (T.orientation _ hj) _) fun c hc => ?_
    rw [MinimizerDrift.tangentTransport_succ_pos _ _ hlt hc, adjointForm_of_positive _ _ hc,
      MinimizerDrift.tangentTransport_succ_pos _ _ hlt hc, ih hlt.le,
      levelField_gauge T hd X j hlt.le, holLeftDifferential_gauge T hlt (det_restrict hd j) _ _ hc,
      restrict_toSublattice T, conjugated_level h ⟨j, hlt⟩ hc, conjugateBy_add]
    show ComplexMatrix2.conjugateBy (restrictVertexFunction (j + 1) v c.source * X.noise ⟨j, hlt⟩ ⟨c, hc⟩ *
      (restrictVertexFunction (j + 1) v c.source)⁻¹) _ + _ = _
    rw [conj_conj_gauge _ _ (det_restrict hd _ _)]
/-- Both the drift and the homogeneous transport use the same covariant cube step. -/
theorem transport_gauge (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) (X : ChainPoint L n k) : ∀ j ≤ k,
    (∀ {ξ ξ' : LevelForms L n k}, IsConjugatedCurrent v ξ ξ' → chainDrift (gaugeTransformPoint v X) ξ' j =
        adjointVertexFn (restrictVertexFunction j v) (chainDrift X ξ j)) ∧
    (∀ l, composedCubeAverage (gaugeTransformPoint v X) j (adjointVertexFn v l) =
      adjointVertexFn (restrictVertexFunction j v) (composedCubeAverage X j l)) := by
  have hd : ∀ x, (v x).det = 1 := det_of_gauge hv
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨?_, fun l => ?_⟩
    · exact fun {ξ ξ'} h => funext fun _ => (conjugateBy_zero _).symm
    · simp only [composedCubeAverage,Tower.GaugeCovarianceProof.restrictVertexFunction_zero T.admissible.pos]
  | succ j ih =>
    intro hj; have hlt : j < k := hj; obtain ⟨drift,mean⟩ := ih hlt.le
    refine ⟨@fun ξ ξ' h => ?_, fun l => ?_⟩
    · simp only [chainDrift,levelField_gauge T hd X j hlt.le,drift h, tangentTransport_gauge T hd X h j hlt.le,
        Tower.GaugeCovarianceProof.adjointCubeAverage_gauge T hlt (restrictVertexFunction_mem hv j),
        Tower.GaugeCovarianceProof.contourLogDrift_gauge T hlt (restrictVertexFunction_mem hv j),
        Tower.GaugeCovarianceProof.restrictVertexFunction_succ T.admissible.pos,adjointVertexFn_add]
    · simp only [composedCubeAverage,levelField_gauge T hd X j hlt.le,mean l,
        Tower.GaugeCovarianceProof.adjointCubeAverage_gauge T hlt (restrictVertexFunction_mem hv j),
        Tower.GaugeCovarianceProof.restrictVertexFunction_succ T.admissible.pos]
theorem gauge_drift_conjugate {g : Vertex L n k k → ComplexMatrix2} (hg : ∀ x, (g x).det = 1)
    (l : Vertex L n k k → ComplexMatrix2) (U : Edge L n k k → ComplexMatrix2) :
    PeriodicLattice.gaugeTransform (fun x => ComplexMatrix2.matExp (Complex.I • (-adjointVertexFn g l x)))
    (PeriodicLattice.gaugeTransform g U) = PeriodicLattice.gaugeTransform g
    (PeriodicLattice.gaugeTransform (fun x => ComplexMatrix2.matExp (Complex.I • (-l x))) U) := by
  have key (x) : ComplexMatrix2.matExp (Complex.I • (-adjointVertexFn g l x)) * g x =
      g x * ComplexMatrix2.matExp (Complex.I • (-l x)) := by
    have e : -adjointVertexFn g l x = ComplexMatrix2.conjugateBy (g x) (-l x) := by
      simp [adjointVertexFn, ComplexMatrix2.conjugateBy]
    rw [e]; simpa only [mul_one] using LeftChartGauge.matExp_conjugateBy_mul (g x) 1 (-l x) 1 (hg x)
  funext c; simp only [PeriodicLattice.gaugeTransform, mul_assoc]
  rw [← mul_assoc, key, ← Matrix.mul_inv_rev, key, Matrix.mul_inv_rev]; simp only [mul_assoc]
theorem topRelativeField_gauge (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) (X : ChainPoint L n k)
    {ξ ξ' : LevelForms L n k} (h : IsConjugatedCurrent v ξ ξ') (c : PositiveEdge L n k k) :
    topRelativeField (gaugeTransformPoint v X) ξ' c =
      ComplexMatrix2.conjugateBy (restrictVertexFunction k v c.1.source) (topRelativeField X ξ c) := by
  have hd := det_of_gauge hv; unfold topRelativeField
  rw [expMove_gauge hd X h, levelField_gauge T hd _ k le_rfl, levelField_gauge T hd X k le_rfl]
  rw [(transport_gauge T hv X k le_rfl).1 h, gauge_drift_conjugate (det_restrict hd k)]
  show Complex.I⁻¹ • ((restrictVertexFunction k v c.1.source * _ * (restrictVertexFunction k v c.1.target)⁻¹) *
        (restrictVertexFunction k v c.1.source * _ * (restrictVertexFunction k v c.1.target)⁻¹)⁻¹) = _
  rw [Tower.GaugeCovarianceProof.mul_inv_gauge_conj (det_restrict hd _ _), conjugateBy_smul]; rfl
end

variable {L n k : ℕ} {v : Vertex L n k 0 → ComplexMatrix2} {X : ChainPoint L n k}

theorem gaugedFormValue_gauge (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) (a : ℝ)
    (hX : X.fine ∈ fieldSpace L n k 0) (A : LevelForms L n k →ₗ[ℝ] LevelForms L n k)
    (hA : ∀ ξ, IsConjugatedCurrent v ξ (A ξ)) {μ μ' : edgeFormSpace L n k k}
    (hμ : (μ' : Edge L n k k → ComplexMatrix2) = adjointForm (restrictVertexFunction k v) μ)
    (ξ : LevelForms L n k) : gaugedFormValue a (gaugeTransformPoint v X) μ' (A ξ) = gaugedFormValue a X μ ξ := by
  unfold gaugedFormValue; rw [leftSecondDeriv_gauge T hv a hX A hA, hμ]
  refine congrArg (fun z : ℂ => leftSecondDeriv (chainAction a) X ξ ξ - z.re) ?_
  have hd := det_restrict (det_of_gauge hv) k
  refine Tower.LeftChartGauge.traceFinsumPairing_conjugateBy
    (v := fun c : PositiveEdge L n k k => restrictVertexFunction k v c.1.source)
    (fun c => hd _) (fun c => adjointForm_of_positive (restrictVertexFunction k v) μ c.2) (fun c => ?_)
  have hg := hd c.1.source
  have key (s t : ℝ) : topRelativeField (gaugeTransformPoint v X) (s • A ξ + t • A ξ) c =
      conjEquivReal hg (topRelativeField X (s • ξ + t • ξ) c) := by
    have e : s • A ξ + t • A ξ = A (s • ξ + t • ξ) := by rw [map_add, map_smul, map_smul]
    rw [e, topRelativeField_gauge T hv X (hA _) c, conjEquivReal_apply]
  simp only [topSecondVariation, key, Tower.GaugeCovarianceProof.deriv_continuousLinearEquiv]
  exact conjEquivReal_apply hg _

theorem compact_rotation (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0)
    (hX : IsCompactValued X) : IsCompactValued (gaugeTransformPoint v X) := by
  refine ⟨fun i c => Submonoid.mul_mem _ (Submonoid.mul_mem _ (hv _) (hX.1 i c))
    (inv_mem_compact (hv _)), fun j hj => ?_⟩
  rw [levelField_gauge T (det_of_gauge hv) X j hj]
  exact LiftGaugeCovariance.gaugeTransform_mem_fieldSpace (fun x => hv _) (hX.2 j hj)

/-- Each pointwise conjugation is injective, so its restriction to either
finite-dimensional real field space is already an equivalence. -/
theorem adjoint_equivs (T : TowerData L n k) {j : ℕ} (hj : j ≤ k) {u : Vertex L n k j → ComplexMatrix2}
    (hu : u ∈ gaugeGroupAt L n k j) : (∃ B : edgeFormSpace L n k j ≃ₗ[ℝ] edgeFormSpace L n k j, ∀ f,
    (B f).val = adjointForm u f.val) ∧ (∃ S : vertexFunctionSpace L n k j ≃ₗ[ℝ] vertexFunctionSpace L n k j,
    ∀ f, (S f).val = adjointVertexFn u f.val) := by
  let : NeZero L := ⟨T.admissible.pos.ne'⟩
  letI := Fintype.ofFinite (Edge L n k j)
  letI := Fintype.ofFinite (Vertex L n k j)
  have inj (x) : Function.Injective (ComplexMatrix2.conjugateBy (u x)) := (conjEquivReal (det_of_gauge hu x)).injective
  let B : edgeFormSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j :=
    { toFun := fun f => ⟨adjointForm u f.val,extendOddly_edgeForm (T.orientation j hj) fun b hb =>
        ComplexMatrix2.conjugateBy_mem_hermitianTraceless (hu _) _ (f.2.1 b hb)⟩
      map_add' := fun f g => Subtype.ext (adjointForm_add u f.val g.val)
      map_smul' := fun r f => Subtype.ext (by
        simpa only [Complex.coe_smul] using! (Tower.GaugeCovarianceProof.smul_adjointForm u (r : ℂ) f.val).symm) }
  let S : vertexFunctionSpace L n k j →ₗ[ℝ] vertexFunctionSpace L n k j :=
    { toFun := fun f => ⟨adjointVertexFn u f.val,fun x _ =>
        ComplexMatrix2.conjugateBy_mem_hermitianTraceless (hu x) _ (f.2 x trivial)⟩
      map_add' := fun f g => Subtype.ext (adjointVertexFn_add u f.val g.val)
      map_smul' := fun r f => Subtype.ext (funext fun x => LeftChartGauge.conjugateBy_smul _ _ _) }
  have hB : Function.Injective B := by
    refine @fun f g h => FibreActionProof.edgeForm_ext fun b hb => inj b.source ?_
    rw [← adjointForm_of_positive _ _ hb,← adjointForm_of_positive _ _ hb]
    exact congrFun (congrArg Subtype.val h) b
  have hS : Function.Injective S := fun _ _ h =>
    Subtype.ext (funext fun x => inj x (congrFun (congrArg Subtype.val h) x))
  exact ⟨⟨LinearEquiv.ofInjectiveEndo B hB,fun _ => rfl⟩,⟨LinearEquiv.ofInjectiveEndo S hS,fun _ => rfl⟩⟩

theorem level_rotation (T : TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0) :
    ∃ A : LevelForms L n k ≃ₗ[ℝ] LevelForms L n k, ∀ ξ, IsConjugatedCurrent v ξ (A ξ) := by
  obtain ⟨B,hB⟩ := (adjoint_equivs T (Nat.zero_le k) hv).1
  choose Ai hAi using fun i : Fin k => (adjoint_equivs T (j := i + 1) i.2
    (restrictVertexFunction_mem hv (i + 1))).1
  exact ⟨B.prodCongr (LinearEquiv.piCongrRight Ai),fun ξ =>
    Prod.ext (hB ξ.1) (funext fun i => hAi i (ξ.2 i))⟩
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open scoped Quaternion Real
open Tower Matrices TheStatementsProvedTogether GaussianConstraint
open Tower.LeftChartGauge (adjointForm_add)
open Helix HelicalTwist TorusFields
open BlockAverages (UnitQuaternion)

section
variable {L n k : ℕ}

theorem tower_data (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) :
    Tower.GaugeCovarianceProof.TowerData L n k :=
  ⟨hL, hn, fun i hi y x hx => (((torus_block_paths L n k hL.1 hL.2 hn i hi).1 y).2 x hx).2⟩

/-- Gauge covariance of the chain free energy at any compact point. -/
theorem energy_covariant (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    {X : ChainPoint L n k} (hP : IsCompactValued X) {a : ℝ} {μ μ' : edgeFormSpace L n k k}
    {v : Vertex L n k 0 → ComplexMatrix2} (hv : v ∈ gaugeGroupAt L n k 0) (hμ : (μ' : Edge L n k k → ComplexMatrix2) =
      adjointForm (restrictVertexFunction k v) (μ : Edge L n k k → ComplexMatrix2)) :
    chainFreeEnergy a (gaugeTransformPoint v X) μ' = chainFreeEnergy a X μ := by
  classical
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hA := PauliCoordinates.levelFormsEuclidean_of (k := k) hL hn
  have hC := PauliCoordinates.edgeFormsEuclidean_of (k := k) hL hn
  let T := tower_data hL hk hn; have hd : ∀ x, (v x).det = 1 := det_of_gauge hv
  have hdk : ∀ x, (restrictVertexFunction k v x).det = 1 := det_restrict hd k
  obtain ⟨⟨B,hB⟩,⟨S,hS⟩⟩ := adjoint_equivs T (Nat.zero_le k) hv
  obtain ⟨⟨C,hCt⟩,⟨R,hR⟩⟩ := adjoint_equivs T le_rfl (GaugeCovarianceProof.restrictVertexFunction_mem hv k)
  obtain ⟨A,hAT⟩ := level_rotation T hv
  have hval : ∀ ξ, formValues (A ξ) = rotateValues v (formValues ξ) := hAT
  have hm := chain_maps_at_compact_point L hL k n hk hn X hP

  have hop := full_operator hL hk hn hP a μ
  have hX : X.fine ∈ fieldSpace L n k 0 := hP.2 0 (Nat.zero_le _)
  let Y : ChainPoint L n k := gaugeTransformPoint v X
  have hy := chain_maps_at_compact_point L hL k n hk hn Y (compact_rotation T hv hP)
  have hb (l) : composedCubeAverageLinear Y (S l) = R (composedCubeAverageLinear X l) := by
    apply Subtype.ext
    rw [hy.mean_apply,hR,hm.mean_apply,hS]; exact (transport_gauge T hv X k le_rfl).2 _
  have hg (l) : covDiffLinear L n k Y.fine (S l) = B (covDiffLinear L n k X.fine l) := by
    apply Subtype.ext
    rw [hy.fine_apply,hB,hm.fine_apply,hS]; exact GaugeCovarianceProof.covDiff_gauge hd X.fine _
  -- Test the two transpose identities against all transformed vertex functions.
  have hbt (g) : composedTranspose Y (R g) = S (composedTranspose X g) := by
    refine Quiet.vertex_eq_of_pairings fun l => ?_; obtain ⟨l,rfl⟩ := S.surjective l
    rw [hy.iterTranspose_pairing,hb,hR,hR,hS,hS,BackgroundGaugeInvariance.pairing_adjointVertexFn hdk,
      BackgroundGaugeInvariance.pairing_adjointVertexFn hd,hm.iterTranspose_pairing]
  have hgt (b) : covDiffRealTranspose L n k Y.fine (B b) = S (covDiffRealTranspose L n k X.fine b) := by
    have hp := adjoint_pair_local (k:=k) hL hn
    refine Quiet.vertex_eq_of_pairings fun l => ?_; obtain ⟨l,rfl⟩ := S.surjective l
    rw [hp,hg,hB,hB,hS,hS,Tower.LeftChartGauge.edgeFormPairing_adjointForm _ hd,
      BackgroundGaugeInvariance.pairing_adjointVertexFn hd,hp]
  have hRf (ξ) : gaugedRightValue a (gaugeTransformPoint v X) μ' (A ξ) = gaugedRightValue a X μ ξ := by
    have hfst : (A ξ).1 = B ξ.1 := Subtype.ext ((congrArg Prod.fst (hAT ξ)).trans (hB ξ.1).symm)
    have e : chainGaugeResidual Y (A ξ).1 = S (chainGaugeResidual X ξ.1) := by
      rw [hfst,chainGaugeResidual,hgt,hb,hbt,chainGaugeResidual,map_sub,map_smul]
    change gaugedRightValue a Y μ' (A ξ) = _
    rw [gaugedRightValue, e,hS,BackgroundGaugeInvariance.norm_adjointVertexFn hd]
    exact congrArg (· + _) (gaugedFormValue_gauge T hv a hX A.toLinearMap hAT hμ ξ)
  have hAi (ξ ξ') : levelPairing (formValues (A ξ)) (formValues (A ξ')) =
      levelPairing (formValues ξ) (formValues ξ') := by
    rw [hval, hval, levelPairing_rotateValues hd]
  have hQc (ξ) : shiftedGaugeMap Y (A ξ) = C (shiftedGaugeMap X ξ) := by
    apply Subtype.ext; rw [hy.shifted_spec,hCt,hm.shifted_spec]; unfold Y shiftedGaugeValues
    rw [tangentTransport_gauge T hd X (hAT ξ) k le_rfl, levelField_gauge T hd X k le_rfl,
      (transport_gauge T hv X k le_rfl).1 (hAT ξ), Tower.GaugeCovarianceProof.covDiff_gauge hdk, adjointForm_add]
  have hdet : LinearMap.det (ghostBlockOperator Y) = LinearMap.det (ghostBlockOperator X) := by
    refine BackgroundGaugeInvariance.det_eq_of_intertwine _ _ (S.prodCongr R) fun y => ?_
    refine Prod.ext ?_ (hb y.1)
    change covDiffRealTranspose L n k Y.fine (covDiffLinear L n k Y.fine (S y.1)) + composedTranspose Y
      (R y.2) = S (covDiffRealTranspose L n k X.fine (covDiffLinear L n k X.fine y.1) + composedTranspose X y.2)
    rw [hg,hgt,hbt,map_add]
  let op := gaugedOperator a X μ
  let T' : LevelForms L n k →ₗ[ℝ] LevelForms L n k := A.toLinearMap ∘ₗ op ∘ₗ A.symm.toLinearMap
  have hT' (ξ) : T' (A ξ) = A (op ξ) := by simp [T']
  have ht' : IsGaugedOperator a (gaugeTransformPoint v X) μ' T' := by
    refine ⟨@fun ξ η => ?_, fun ξ => ?_⟩
    · obtain ⟨ξ, rfl⟩ := A.surjective ξ; obtain ⟨η, rfl⟩ := A.surjective η
      rw [hT', hT', hAi, hAi, hop.1]
    · obtain ⟨ξ, rfl⟩ := A.surjective ξ; rw [hT', hAi, hop.2, hRf]
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : Fintype (Fin 3 × Vertex L n k 0) := Fintype.ofFinite _
  let _ : Fintype (Fin 3 × Vertex L n k k) := Fintype.ofFinite _
  obtain ⟨Q⟩ := PauliCoordinates.nonempty_pauliCoordinates (k := k) hL hn
  have ht := gaugedOperator_eq_of_pairing Q.formCoords Q.formCoords_pairing ht'
  have := hA.1; have := hC.1
  have hAc (ξ ξ') : hA.2.choose.inner (A ξ) (A ξ') = hA.2.choose.inner ξ ξ' := by
    rw [hA.2.choose_spec (A ξ) (A ξ'),hA.2.choose_spec ξ ξ',hAi]
  have hFc (c c') : hC.2.choose.inner (C c) (C c') = hC.2.choose.inner c c' := by
    rw [hC.2.choose_spec (C c) (C c'),hC.2.choose_spec c c',hCt,hCt,
      Tower.LeftChartGauge.edgeFormPairing_adjointForm _ hdk]
  have hsad := BackgroundGaugeInvariance.saddleDetOfCores_conj_eq hA.2.choose hC.2.choose A C hAc hFc hT' hQc
  unfold Y at hdet hsad
  simp only [chainFreeEnergy,logRadiusSum_gauge T hd X,hdet,ht,levelSaddleDet, dif_pos (And.intro hA hC),hsad]
  rfl
end

open Filter

section
variable {L n k : ℕ} {a : ℝ}

/-- The stationary branch and energy identity used along a winding. -/
structure Reads (a : ℝ) (V : TorusFields.TorusField (2 * L ^ n)) (X : ChainPoint L n k)
    (μ : edgeFormSpace L n k k) : Prop where
  minimum : ∃ W, RepresentsTorusField W V ∧ IsMinimizerOver a W X
  levels : RepresentsMinimizerChain a 1 V X
  stationary : IsTopMultiplier a X μ
  energy : SlopeCoefficient.chainLogarithm a 1 L k (2 * L ^ n) V =
    chainFreeEnergy a X μ - chainFreeEnergy a (unitPoint L n k) 0
end

variable {L n k : ℕ}

/-! Lift a top quaternion gauge to a genuine gauge of the fine tower.
Use its inverse winding to align the prescribed top field. Values on
non-top sites are arbitrary, leaving freedom to choose a tree gauge. -/
def embed (L n k : ℕ) (x : TorusSite (2 * L ^ n)) : Vertex L n k 0 :=
  (topVertexOf (L := L) (n := n) (k := k) x).toSublattice (PeriodicLattice.levelDepth k 0)

theorem level_offset_iff (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {j m : ℕ} (hj : j ≤ k) (hm : m = (2*L^n) * L^(k-j)) (p q : Fin 4 → ℤ) : (PeriodicLattice.offsetSite
    (0 : Vertex L n k j) p = PeriodicLattice.offsetSite 0 q) ↔ ∀ i, (p i : ZMod m) = (q i : ZMod m) := by
  have hc : PeriodicLattice.SublatticeCoordinates L n (PeriodicLattice.levelDepth k j) :=
    (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 _ (by unfold PeriodicLattice.levelDepth; omega)
  have hp : 2 * PeriodicLattice.halfPeriod L n (PeriodicLattice.levelDepth k j) = m := by
    rw [hm,mul_assoc,← pow_add]; simp only [PeriodicLattice.halfPeriod,PeriodicLattice.levelDepth]
    congr 2; omega
  rw [hc.2,hp]; exact forall_congr' fun i => (ZMod.intCast_eq_intCast_iff _ _ _).symm

theorem offset_iff (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p q : Fin 4 → ℤ) :
    (PeriodicLattice.offsetSite (0 : Vertex L n k k) p = PeriodicLattice.offsetSite 0 q) ↔
      ∀ i, (p i : ZMod (2 * L ^ n)) = (q i : ZMod (2 * L ^ n)) :=
  level_offset_iff hL hn (le_refl k) (by simp) p q

theorem level_step (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {j m : ℕ} [NeZero m] (hj : j ≤ k)
    (hm : m = (2*L^n) * L^(k-j)) (x : TorusSite m) (i : Fin 4) : levelVertexOfTorusSite (L := L) (n := n)
    (k := k) j (x + unitStep _ i) = (PeriodicLattice.Bond.forwardFrom (levelVertexOfTorusSite j x) i).target := by
  have he := PeriodicLattice.BlockPaths.offsetSite_single (levelVertexOfTorusSite (L:=L) (n:=n) (k:=k) j x) i 1
  rw [one_smul] at he
  change levelVertexOfTorusSite j _ = levelVertexOfTorusSite j x +
    PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k j) i
  rw [← he,levelVertexOfTorusSite,levelVertexOfTorusSite,PeriodicLattice.BlockPaths.offsetSite_offsetSite]
  refine (level_offset_iff hL hn hj hm _ _).2 fun l => ?_
  by_cases hl : l = i
  · subst l; simp [unitStep]
  · simp [unitStep, Pi.single_eq_of_ne hl]

def qmat (g : UnitQuaternion) : ComplexMatrix2 := SoftAverages.quaternionToMatrix (g : ℍ[ℝ])

def Lifts (v : Vertex L n k 0 → ComplexMatrix2) (g : TorusSite (2 * L ^ n) → UnitQuaternion) : Prop :=
  v ∈ gaugeGroupAt L n k 0 ∧ ∀ x, restrictVertexFunction k v (topVertexOf x) = qmat (g x)

theorem qmul (g h : UnitQuaternion) : qmat (g * h) = qmat g * qmat h := SoftAverages.quaternionToMatrix_mul _ _

theorem qinv (g : UnitQuaternion) : qmat g⁻¹ = (qmat g)⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  rw [← qmul,mul_inv_cancel]; exact SoftAverages.quaternionToMatrix_one

theorem lifted_field (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {v : Vertex L n k 0 →
    ComplexMatrix2} {g : TorusSite (2 * L ^ n) → UnitQuaternion} (hv : Lifts v g) {W : Edge L n k k → ComplexMatrix2}
    {V : TorusField (2 * L ^ n)} (hW : RepresentsTorusField W V) : RepresentsTorusField
    (PeriodicLattice.gaugeTransform (restrictVertexFunction k v) W) (TorusFields.gaugeTransform g V) := by
  refine ⟨LiftGaugeCovariance.gaugeTransform_mem_fieldSpace (fun x => hv.1 _) hW.1,fun x i => ?_⟩
  change restrictVertexFunction k v (topVertexOf x) * W (PeriodicLattice.Bond.forwardFrom (topVertexOf x) i) *
    (restrictVertexFunction k v (PeriodicLattice.Bond.forwardFrom (topVertexOf x) i).target)⁻¹ =
    qmat (g x * V x i * (g (x + unitStep _ i))⁻¹)
  have : NeZero L := ⟨hL.pos.ne'⟩
  rw [← level_step hL hn (le_refl k) (by simp) x i,hv.2,hv.2,hW.2,qmul,qmul,qinv]; rfl
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
end
