import YangMills.ConstantLinks.FiberReadout
import YangMills.ConstantLinks.StationaryLift

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Quiet
open Filter Matrix
open scoped Topology
open Tower Matrices TheStatementsProvedTogether
variable {L n k : ℕ}
section
open scoped Matrix.Norms.L2Operator

/-! Carry the real determinant reduction to the actual two-colour probe. -/
theorem axis_mem (L k : ℕ) (x : ℝ) (i : Fin 3) : axis L k x i ∈ PeriodicLattice.compactGaugeGroup := by
  rw [axis, Complex.coe_smul]
  exact FibreActionProof.matExp_I_smul_mem_compact
    (ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless i))

theorem linkAxis_mem (L k : ℕ) (p : ℝ × ℝ) (μ : Fin 4) :
    Helix.linkAxis L k p.1 p.2 μ ∈ PeriodicLattice.compactGaugeGroup := by
  unfold Helix.linkAxis; split_ifs
  · exact axis_mem _ _ _ _
  · exact axis_mem _ _ _ _
  · exact one_mem _

theorem links_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : ℝ × ℝ) :
    Helix.links L n k p.1 p.2 ∈ fieldSpace L n k 0 := by
  exact FibreActionProof.fieldOfPositiveValues_mem_fieldSpace (fun c => linkAxis_mem L k p c.property.choose)
    (Tower.RealLinearMaps.orientationThroughTop hL hn 0 (Nat.zero_le _))

theorem links_zero : Helix.links L n k 0 0 = fun _ => 1 := funext fun b => by
  simp [Helix.links,fieldOfPositiveValues,linkValue,Helix.linkAxis,axis,ComplexMatrix2.matExp]

theorem linkAxis_smooth {m : WithTop ℕ∞} (L k : ℕ) (μ : Fin 4) (z : ℝ × ℝ) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ => Helix.linkAxis L k p.1 p.2 μ) z := by
  simp only [Helix.linkAxis,axis,Complex.coe_smul]; split_ifs
  · apply SmoothChain.contDiffAt_matExp_I; fun_prop
  · apply SmoothChain.contDiffAt_matExp_I; fun_prop
  exact contDiffAt_const

theorem links_smooth {m : WithTop ℕ∞} (z : ℝ × ℝ) (b : Edge L n k 0) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ => Helix.links L n k p.1 p.2 b) z := by
  by_cases h : b.IsPositivelyOriented
  · simp only [Helix.links,fieldOfPositiveValues,dif_pos h,linkValue]; exact linkAxis_smooth _ _ _ _
  have h' := PeriodicLattice.Bond.opposite_isPositivelyOriented h
  simp only [Helix.links,fieldOfPositiveValues,dif_neg h,dif_pos h',linkValue]
  exact SmoothChain.contDiffAt_matInv (linkAxis_smooth _ _ _ _)
    (PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem (linkAxis_mem _ _ _ _))

theorem tendsto_links (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    Tendsto (fun p : ℝ × ℝ => Helix.links L n k p.1 p.2) (𝓝 0) (𝓝[fieldSpace L n k 0] (fun _ => 1)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (links_mem hL hn)⟩
  rw [← links_zero]; exact tendsto_pi_nhds.2 fun b => (links_smooth (m:=0) 0 b).continuousAt.tendsto
end

variable [∀ j, Fintype (PositiveEdge L n k j)]
    [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]

/-! Polarize the fine quadratic form to read the link energy from two determinants. -/
def fineMatrix (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ :=
  let Q (x : Fine L n k → ℝ) := fineForm U (P.formCoords.symm (Sum.elim x 0)).1
  Matrix.of (fun i j =>
    (Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1)) / 2)

theorem quiet_realization (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k)
    {U : Field L n k} (hu : IsCompactValued (quietPoint U)) (a : ℝ) : RepresentsQuiet P U a (fineMatrix P U) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨Φ,hΦ,_⟩ := PauliCoordinates.edgeCoordinates hL hn (Nat.zero_le k)
  let j : (Fine L n k → ℝ) →ₗ[ℝ] LevelForms L n k := Φ.symm.toLinearMap.prod 0
  obtain ⟨H,hH,hq⟩ := matrix_on hu 0 P j 0 0 (by simp [gaugedFormValue_zero])
  have hf (ξ : LevelForms L n k) : fineForm U ξ.1 = base P ξ ⬝ᵥ H *ᵥ base P ξ := by
    have he : base P ξ = Φ ξ.1 := funext fun i => by
      apply Complex.ofReal_injective; exact (P.formCoords_base ξ i).symm.trans (hΦ ξ.1 i)
    rw [he, ← hq, right_value hu 0 P]; simp [weight,j]
  suffices fineMatrix P U = H by
    rw [this]
    let A := fromBlocks H 0 0 (diagonal (weight a U)); have hs : Aᵀ = A := by simp [A,fromBlocks_transpose,hH]
    have hv (ξ) : P.formCoords ξ ⬝ᵥ A *ᵥ P.formCoords ξ = gaugedRightValue a (quietPoint U) 0 ξ := by
      rw [right_value hu a P, hf]; simp [A,dotProduct, mulVec, Fintype.sum_sum_type, base, diagonal_apply]
    exact ⟨hs,hv,(operator_of_matrix (a:=a) (U:=quietPoint U) (μ:=0)
      P.formCoords P.formCoords_pairing hs (fun ξ => (hv ξ).symm)).2⟩
  have hc (x : Fine L n k → ℝ) : fineForm U (P.formCoords.symm (Sum.elim x 0)).1 = x ⬝ᵥ H *ᵥ x := by
    have he : base P (P.formCoords.symm (Sum.elim x 0)) = x := funext fun i => by
      rw [base, LinearEquiv.apply_symm_apply]; rfl
    rw [hf,he]
  ext i j; have hji : H j i = H i j := congrFun (congrFun hH i) j
  simp only [fineMatrix,of_apply,hc,Matrix.mulVec_add,add_dotProduct,dotProduct_add,
    single_dotProduct,one_mul,Matrix.mulVec_single_one,Matrix.col_apply,hji]
  ring

def edgeDet (P : PauliCoordinates L n k) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  let U := Helix.links L n k p.1 p.2
  (edgeBlock P a U (fineMatrix P U)).det
variable [DecidableEq (GhostCoordIndex L n k)]

def reducedEnergy (P : PauliCoordinates L n k) (a s t : ℝ) : ℝ :=
  (Real.log |(ghostReal P (quietPoint (Helix.links L n k s t))).det| - Real.log |edgeDet P a (s,t)| / 2) /
    ((2 * L ^ n : ℕ) : ℝ)^4

theorem link_energy (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (P : PauliCoordinates L n k) : ∀ᶠ p : ℝ × ℝ in 𝓝 0, edgeDet P a p ≠ 0 → Helix.energy a L k n p.1 p.2 =
    reducedEnergy P a p.1 p.2 - ((Fintype.card (Noise L n k) : ℝ) * Real.log a / 2) / ((2 * L ^ n : ℕ) : ℝ)^4 := by
  filter_upwards [(tendsto_links (k := k) hL hn).eventually (regular (k:=k) hL hn).2] with p ⟨hu,hr⟩ hnz
  rw [Helix.energy,chain_energy ha P hr (quiet_realization hL hn P hu a) hnz,sub_div]; rfl

theorem flat_pair (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (a : ℝ) (P : PauliCoordinates L n k) :
    let U := Helix.links L n k 0 0
    RepresentsQuiet P U a (fineMatrix P U) :=
  quiet_realization hL hn P ((tendsto_links (k:=k) hL hn).eventually (regular hL hn).2).self_of_nhds.1 a
end YangMills.Construction.RunningCouplingSlope.Quiet

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology
open Tower Matrices PeriodicLattice TheStatementsProvedTogether
local notation "M" => ComplexMatrix2
section
variable {L n k : ℕ}

theorem backward_neg {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j ≤ k) (u : Vertex L n k j) (μ : Fin 4) : ¬(Bond.backwardFrom u μ).IsPositivelyOriented := by
  have ho : (Bond.backwardFrom u μ).opposite.IsPositivelyOriented := by
    rw [AxialReversal.opposite_backwardFrom]; exact ⟨μ,by simp [Bond.forwardFrom]⟩
  rcases Tower.RealLinearMaps.orientationThroughTop hL hn _ hj (Bond.backwardFrom u μ) with h|h
  · exact (h.2 ho).elim
  · exact h.2
section
local notation "S" => Vertex L n k 0

/-! Direction and scaling identities for the two-axis test links. -/
theorem links_forward (hL : Conventions.IsAdmissibleBlockingFactor L) (s t : ℝ) (x : S) (μ : Fin 4) :
    links L n k s t (Bond.forwardFrom x μ) = linkAxis L k s t μ := by
  have h : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  have hμ : h.choose = μ := by
    apply unitStep_injective_of_level (m := n) (j := levelDepth k 0) hL.pos (by unfold levelDepth; omega)
    simpa [Bond.forwardFrom] using h.choose_spec.symm
  change fieldOfPositiveValues (Quiet.linkValue L n k (s,t)) (Bond.forwardFrom x μ) = _
  simp only [fieldOfPositiveValues,dif_pos h,Quiet.linkValue,hμ,linkAxis]

theorem linkAxis_power (hL : Conventions.IsAdmissibleBlockingFactor L)
    (s t : ℝ) (μ : Fin 4) : (linkAxis L (k+1) s t μ)^L = linkAxis L k s t μ := by
  have hmesh : (L : ℝ) * finestMesh L (k+1) = finestMesh L k := by
    have h := meshAt_eq_pow_mul_of_le (k := k+1) hL.pos (show 0 ≤ (1:ℕ) by decide)
    simp only [finestMesh,Nat.sub_zero,pow_one] at h ⊢; rw [← h]; simp [meshAt]
  have ha (x : ℝ) (i : Fin 3) : (Quiet.axis L (k+1) x i)^L = Quiet.axis L k x i := by
    let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
    unfold Quiet.axis ComplexMatrix2.matExp
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
      smul_comm (L:ℝ) Complex.I, Complex.coe_smul, Complex.coe_smul, smul_smul, ← mul_assoc,hmesh]
  unfold linkAxis
  split_ifs <;> simp only [ha,one_pow]
end

namespace Wilson

/-! Matrix conventions for left Wilson variations. -/
def tr : M →L[ℝ] ℝ := (1/2 : ℝ) • Complex.reCLM.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap

theorem cyclic (X Y : M) : tr (X * Y) = tr (Y * X) := by
  change (1/2 : ℝ) * (Matrix.trace (X * Y)).re = (1/2 : ℝ) * (Matrix.trace (Y * X)).re
  rw [Matrix.trace_mul_comm]

def turn (X : M) (u : ℝ) : M := ComplexMatrix2.matExp (Complex.I • ((u : ℂ) • X))
theorem turn_deriv (X : M) : HasDerivAt (turn X) (Complex.I • X) 0 :=
  Tower.LevelwiseMeans.hasDerivAt_ofReal_of_complex (HolDifferentialAtOneProof.hasDerivAt_matExp_I_smul X)

theorem turn_deriv_inv (X : M) : HasDerivAt (fun u => (turn X u)⁻¹) (-(Complex.I • X)) 0 := by
  have h : (fun u => (turn X u)⁻¹) = turn (-X) := funext fun u => by simp [turn, ComplexMatrix2.inv_matExp]
  rw [h]; simpa using turn_deriv (-X)

theorem turn_zero (X : M) : turn X 0 = 1 := by simp [turn,ComplexMatrix2.matExp]

/-- Expand the two forward and two reversed sides before differentiating the face. -/
theorem twisted_face (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (A U : Edge L n k 0 → M) (p : Face L n k 0) :
    let f (x : Vertex L n k 0) (μ : Fin 4) :=
      ComplexMatrix2.matExp (Complex.I • A (Bond.forwardFrom x μ)) * U (Bond.forwardFrom x μ)
    plaquetteHolonomy (expTwist A U) p =
      f p.origin p.firstAxis * f (p.origin + unitStep L n _ p.firstAxis) p.secondAxis *
      (f (p.origin + unitStep L n _ p.secondAxis) p.firstAxis)⁻¹ * (f p.origin p.secondAxis)⁻¹ := by
  have hp (x : Vertex L n k 0) (μ : Fin 4) :
      (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  have hr (x : Vertex L n k 0) (μ : Fin 4) : ¬ (Bond.forwardFrom x μ).opposite.IsPositivelyOriented := by
    rw [AxialReversal.opposite_forwardFrom]; exact backward_neg hL hn (Nat.zero_le k) _ _
  have ho (q : Edge L n k 0) : q.opposite.opposite = q := rfl
  simp only [plaquetteHolonomy,pathHolonomy,Plaquette.boundaryBonds,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,expTwist,if_pos (hp _ _),if_neg (hr _ _),ho,mul_assoc]

theorem axis_det (L k : ℕ) (s t : ℝ) (μ : Fin 4) : (linkAxis L k s t μ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (Quiet.linkAxis_mem L k (s,t) μ)).2

end Wilson
end

section
variable {L n k j : ℕ}
local notation "S" => Vertex L n k j
local notation "B" => Edge L n k j

/-! Path identities for configurations that depend only on the direction. -/
theorem forward_const (U : B → M) (v : Fin 4 → M) (hf : ∀ z μ, U (Bond.forwardFrom z μ) = v μ)
    (x : S) (μ : Fin 4) (d : ℕ) : pathHolonomy U (forwardAxisPath x μ d) = (v μ)^d := by
  simp [pathHolonomy,forwardAxisPath_eq_map_range,Function.comp_def,hf]

structure Directional (U : Edge L n k j → M) (v : Fin 4 → M) : Prop where
  front : ∀ x μ, U (Bond.forwardFrom x μ) = v μ
  back : ∀ x μ, U (Bond.backwardFrom x μ) = (v μ)⁻¹

theorem Directional.of_values {U : B → M} {v : Fin 4 → M}
    (hf : ∀ z μ, U (Bond.forwardFrom z μ) = v μ) (hr : ∀ b, U b.opposite = (U b)⁻¹) : Directional U v := by
  refine ⟨hf, fun z μ => ?_⟩; have he := hr (Bond.backwardFrom z μ).opposite
  rwa [Bond.opposite_opposite, AxialReversal.opposite_backwardFrom, hf] at he

theorem Directional.of_positive (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j ≤ k) {w : PositiveEdge L n k j → M} {v : Fin 4 → M}
    (hf : ∀ z μ, fieldOfPositiveValues w (Bond.forwardFrom z μ) = v μ) : Directional (fieldOfPositiveValues w) v := by
  refine ⟨hf,fun x μ => ?_⟩; let b := Bond.backwardFrom x μ
  have h : ¬b.IsPositivelyOriented := backward_neg hL hn hj x μ; have ho := Bond.opposite_isPositivelyOriented h
  have he : fieldOfPositiveValues w b = (fieldOfPositiveValues w b.opposite)⁻¹ := by
    simp only [fieldOfPositiveValues,dif_neg h,dif_pos ho]
  unfold b at he; rwa [AxialReversal.opposite_backwardFrom,hf] at he

/-- For directional links the holonomy of an ordered leg is the product
of signed powers. Neither the starting point nor the torus occurs. -/
def segmentPower (v : Fin 4 → M) (p : Fin 4 → ℤ) (μ : Fin 4) : M :=
  if 0 ≤ p μ then (v μ)^(p μ).toNat else ((v μ)⁻¹)^(-p μ).toNat

theorem Directional.leg {U : B → M} {v : Fin 4 → M} (h : Directional U v) (p : Fin 4 → ℤ) (l : List (Fin 4)) (x : S) :
    pathHolonomy U (stepsThroughAxes p x l) = (l.map (segmentPower v p)).prod := by
  induction l generalizing x with
  | nil => rfl
  | cons μ l ih =>
    have hf : pathHolonomy U (flowAlong x μ (p μ)) = segmentPower v p μ := by
      unfold flowAlong segmentPower; split_ifs
      · exact forward_const _ _ h.front _ _ _
      · simp [pathHolonomy, backwardAxisPath_eq_map_range, Function.comp_def, h.back]
    simp only [pathHolonomy] at ih hf
    simp only [stepsThroughAxes,pathHolonomy,List.map_append,List.prod_append,hf,ih, List.map_cons,List.prod_cons]

private theorem Directional.leg_det {U : B → M} {v : Fin 4 → M} (h : Directional U v)
    (hc : U ∈ fieldSpace L n k j) (p : Fin 4 → ℤ) (l : List (Fin 4)) : (l.map (segmentPower v p)).prod.det = 1 := by
  rw [← h.leg p l 0]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp
    (QuaternionicContourMeans.pathHolonomy_mem_compact (fun b => hc.1 b trivial) _)).2

private theorem segmentPower_flip {v : Fin 4 → M} (hv : ∀ μ, (v μ).det = 1) (p : Fin 4 → ℤ) :
    segmentPower (fun μ => (v μ)⁻¹) (-p) = segmentPower v p := funext fun μ => by
  have hi : (v μ)⁻¹⁻¹ = v μ := Matrix.nonsing_inv_nonsing_inv _ (by simp [hv])
  rcases lt_trichotomy (p μ) 0 with h|h|h
  · simp [segmentPower, h.not_ge, h.le]
  · simp [segmentPower, h]
  · simp [segmentPower, h.le, h.not_ge, hi]

private theorem box_finite (L : ℕ) : (blockIndexBox L).Finite := Set.Finite.pi'
    (t := fun _ : Fin 4 => Set.Icc (-centreToFaceSteps L) (centreToFaceSteps L)) (fun _ => Set.finite_Icc _ _)

/-! Homogeneous quiet fields are exactly independent of the torus volume,
on every level. The argument uses only the positive and backward links.
It is valid for the total normalized-mean definition even at a singular
contour sum. -/
/-! The block average as an explicit sum over offsets. -/
theorem Tube.offset_sum (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (a : Vertex L n k (j+1)) (f : Vertex L n k j → ComplexMatrix2) : ∑ᶠ x ∈ sitesInBlock
    (levelDepth k j) a, f x = ∑ᶠ p ∈ blockIndexBox L, f (offsetSite (a.toSublattice (levelDepth k j)) p) := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  symm
  refine finsum_mem_eq_of_bijOn (offsetSite (a.toSublattice (levelDepth k j))) ⟨?_,?_,?_⟩ (fun _ _ => rfl)
  · exact fun p hp => (P.mem_sitesInBlock _).2 ⟨p,hp,rfl⟩
  · intro p hp q hq he; have h := congrArg (blockOffset a) he
    rwa [P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hq] at h
  · intro x hx; obtain ⟨p,hp,rfl⟩ := (P.mem_sitesInBlock _).1 hx; exact ⟨p,hp,rfl⟩

theorem Directional.contour_formula (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) {U : Edge L n k j → M} {v : Fin 4 → M}
    (hU : Directional U v) (x : Vertex L n k (j+1)) (μ : Fin 4) : contourMean U (Bond.forwardFrom x μ) =
      ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • ∑ᶠ p ∈ blockIndexBox L, ∑ σ : Equiv.Perm (Fin 4),
          let A := (((List.finRange 4).map σ).map (segmentPower v p)).prod
          A * (v μ)^L * A⁻¹ := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  let e := Bond.forwardFrom x μ
  have he : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ := by simp [e,Bond.forwardFrom]
  unfold contourMean; rw [Tube.offset_sum hL hn hj]
  refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) ?_
  refine finsum_mem_congr rfl fun p hp => Finset.sum_congr rfl fun σ _ => ?_
  change contourHolonomy U e _ σ = _; unfold contourHolonomy contourLeg
  rw [P.crossingPath_eq he,P.shiftAcross_eq he,← P.offsetSite_target he,
    P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hp, hU.leg, hU.leg, forward_const _ _ hU.front]

/-! Any one-direction constant link is preserved under blocking
by taking its L-th power. This treats both axes with one proof. -/
def singleAxis (r : Fin 4) (A : M) (μ : Fin 4) := if μ = r then A else 1

theorem linkAxis_single (L k : ℕ) {s t : ℝ} (h : s = 0 ∨ t = 0) : ∃ r A, linkAxis L k s t = singleAxis r A := by
  rcases h with rfl|rfl
  · refine ⟨1,Quiet.axis L k t 1,funext fun μ => ?_⟩
    by_cases hμ : μ = 0 <;> simp [hμ,linkAxis,singleAxis,Quiet.axis,ComplexMatrix2.matExp]
  · exact ⟨0,Quiet.axis L k s 2,funext fun μ => by
      simp [linkAxis,singleAxis,Quiet.axis,ComplexMatrix2.matExp]⟩

variable {r : Fin 4}

theorem bond_direction (b : B) : ∃ μ, b = Bond.forwardFrom b.source μ ∨ b = Bond.backwardFrom b.source μ := by
  obtain ⟨μ,h|h⟩ := b.isNeighbour
  · exact ⟨μ, Or.inl (Bond.ext rfl (sub_eq_iff_eq_add'.mp h))⟩
  · refine ⟨μ, Or.inr (Bond.ext rfl ?_)⟩; change b.target = b.source - unitStep L n (levelDepth k j) μ
    rw [sub_eq_add_neg, ← h, add_comm, sub_add_cancel]

theorem Directional.eq {U V : B → M} {v : Fin 4 → M}
    (hu : Directional U v) (hv : Directional V v) : U = V := funext fun b => by
  obtain ⟨μ,h|h⟩ := bond_direction b
  · rw [h,hu.front,hv.front]
  · rw [h,hu.back,hv.back]

private theorem leg_commutes {A : M} (hA : A ∈ compactGaugeGroup) (p : Fin 4 → ℤ) (l : List (Fin 4)) (μ : Fin 4) :
    Commute (l.map (segmentPower (singleAxis r A) p)).prod ((singleAxis r A μ)^L) := by
  have hi : Commute A⁻¹ A := (inv_mul_self_of_mem_compact hA).trans (mul_inv_self_of_mem_compact hA).symm
  apply Commute.pow_right
  apply Commute.list_prod_left; intro x hx
  obtain ⟨ν,_,rfl⟩ := List.mem_map.mp hx; unfold segmentPower
  split <;> apply Commute.pow_left <;> unfold singleAxis <;> split_ifs <;>
    simp [Commute,SemiconjBy,show A⁻¹ * A = A * A⁻¹ from hi]

theorem single_normalized (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    {U : B → M} (hU : U ∈ fieldSpace L n k j) {A : M} (hf : ∀ z μ, U (Bond.forwardFrom z μ) = singleAxis r A μ)
    {e : Edge L n k (j+1)} {μ : Fin 4} (he : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ) :
    normalizedMean U e = (singleAxis r A μ)^L := by
  have hmean : contourMean U e = (singleAxis r A μ)^L := by
    have hA : A ∈ compactGaugeGroup := by simpa [hf,singleAxis] using hU.1 (Bond.forwardFrom 0 r) trivial
    have hd := Directional.of_values hf (fun b => hU.2 b trivial)
    have ht : Directional (fun _ : B => 1) (fun _ => 1) := ⟨fun _ _ => rfl,by simp⟩
    have he' : e = Bond.forwardFrom e.source μ := Bond.ext rfl (sub_eq_iff_eq_add'.mp he)
    have h1 := (normalized_mean_deriv_at_one L hL n k j hn hj e ⟨μ,he⟩).1
    rw [← one_mul ((singleAxis r A μ)^L), ← h1, he',
      hd.contour_formula hL hn hj, ht.contour_formula hL hn hj, smul_mul_assoc, finsum_mem_mul' _ _ (box_finite L)]
    refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) ?_
    refine finsum_mem_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    let l := (List.finRange 4).map σ
    have hu : IsUnit (l.map (segmentPower (singleAxis r A) p)).prod.det := by rw [hd.leg_det hU]; exact isUnit_one
    rw [(leg_commutes (L:=L) (r:=r) hA p l μ).eq,mul_assoc, Matrix.mul_nonsing_inv _ hu, ← ht.leg p l 0]
    simp [pathHolonomy]
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp (hU.1 (Bond.forwardFrom 0 μ) trivial)).2
  rw [hf] at hd; simp [normalizedMean,meanRadius,hmean,Matrix.det_pow,hd]

theorem single_level (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (k : ℕ) {s t : ℝ} (h : s = 0 ∨ t = 0) (j : ℕ) (hj : j ≤ k) :
    let U := levelField (quietPoint (links L n k s t)) j
    U ∈ fieldSpace L n k j ∧ ∀ z μ, U (Bond.forwardFrom z μ) = linkAxis L (k-j) s t μ := by
  induction j with
  | zero => exact ⟨Quiet.links_mem hL hn (s,t),links_forward hL s t⟩
  | succ j ih =>
    obtain ⟨hu,hf⟩ := ih (Nat.le_of_succ_le hj); let U := levelField (quietPoint (links L n k s t)) j
    obtain ⟨r,A,he⟩ := linkAxis_single L (k-j) h
    have hV (e : Edge L n k (j+1)) (μ : Fin 4) (hb : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ) :
        normalizedMean U e = linkAxis L (k-(j+1)) s t μ := by
      rw [← linkAxis_power hL,show k-(j+1)+1 = k-j by omega,he]
      rw [he] at hf; exact single_normalized hL hn (show j < k from hj) hu hf hb
    have hC (c : PositiveEdge L n k (j+1)) : normalizedMean U c.1 ∈ compactGaugeGroup := by
      obtain ⟨μ,hμ⟩ := c.property; rw [hV _ μ hμ]; exact Quiet.linkAxis_mem _ _ (s,t) μ
    dsimp only; rw [levelField,dif_pos (show j < k from hj)]; simp only [quietPoint,one_mul]
    refine ⟨FibreActionProof.fieldOfPositiveValues_mem_fieldSpace hC
      (Tower.RealLinearMaps.orientationThroughTop hL hn _ hj),?_⟩
    intro z μ
    have he : (Bond.forwardFrom z μ).target - (Bond.forwardFrom z μ).source =
        unitStep L n (levelDepth k (j+1)) μ := by simp [Bond.forwardFrom]
    rw [fieldOfPositiveValues,dif_pos (show (Bond.forwardFrom z μ).IsPositivelyOriented from ⟨μ,he⟩)]
    exact hV _ μ he

theorem quiet_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (s : ℝ) :
    IsCompactValued (quietPoint (links L n k s 0)) :=
  ⟨fun _ _ => one_mem _,fun j hj => (single_level hL hn k (s := s) (t := 0) (.inr rfl) j hj).1⟩
end

variable {L n m k j k₂ j₂ : ℕ}

theorem Directional.contour_eq (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hm : 0 < m)
    (hj : j < k) (hj₂ : j₂ < k₂) {U : Edge L n k j → M} {V : Edge L m k₂ j₂ → M} {v : Fin 4 → M}
    (hU : Directional U v) (hV : Directional V v) (x : Vertex L n k (j+1)) (y : Vertex L m k₂ (j₂+1))
    (μ : Fin 4) : contourMean U (Bond.forwardFrom x μ) = contourMean V (Bond.forwardFrom y μ) := by
  rw [hU.contour_formula hL hn hj,hV.contour_formula hL hm hj₂]

private theorem inv_adj {A : M} (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def,h,Ring.inverse_one,one_smul]

/-- In two dimensions the adjugate commutes with arithmetic averaging.
Reflection of all offsets turns the new crossing into the adjugate of
the old one, while the ordered legs are unchanged. -/
theorem Directional.flip (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    {U V : Edge L n k j → M} {v : Fin 4 → M} (hU : Directional U v) (hV : Directional V (fun μ => (v μ)⁻¹))
    (hc : U ∈ fieldSpace L n k j) (x : Vertex L n k (j+1)) (μ : Fin 4) :
    normalizedMean V (Bond.forwardFrom x μ) = (normalizedMean U (Bond.forwardFrom x μ)).adjugate := by
  have hd (q : Edge L n k j) := (Matrix.mem_specialUnitaryGroup_iff.mp (hc.1 q trivial)).2
  have hv (i) : (v i).det = 1 := by rw [← hU.front 0 i,hd]
  let J := ComplexMatrix2.adjugateLinear
  have he : contourMean V (Bond.forwardFrom x μ) = J (contourMean U (Bond.forwardFrom x μ)) := by
    have hm : MapsTo Neg.neg (blockIndexBox L) (blockIndexBox L) :=
      fun p hp i => abs_le.mp (by simpa using abs_le.mpr (hp i))
    have hi : Function.Involutive (Neg.neg : (Fin 4 → ℤ) → _) := neg_neg
    have hb : BijOn Neg.neg (blockIndexBox L) (blockIndexBox L) := ⟨hm, hi.injective.injOn, fun p hp => ⟨-p,hm hp,hi p⟩⟩
    have hfin := box_finite L
    rw [hU.contour_formula hL hn hj,hV.contour_formula hL hn hj,map_smul]
    refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) ?_
    have map (f : (Fin 4 → ℤ) → M) : J (∑ᶠ p ∈ blockIndexBox L, f p) = ∑ᶠ p ∈ blockIndexBox L, J (f p) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,map_sum]
    rw [map]; symm
    refine finsum_mem_eq_of_bijOn _ hb fun p hp => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
    let A := (((List.finRange 4).map σ).map (segmentPower v p)).prod
    dsimp only; rw [segmentPower_flip hv p]
    change (A * (v μ)^L * A⁻¹).adjugate = A * ((v μ)⁻¹)^L * A⁻¹
    have ha : A.det = 1 := hU.leg_det hc p _
    have hai : (A⁻¹).det = 1 := by rw [Matrix.det_nonsing_inv,ha,Ring.inverse_one]
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,← inv_adj hai,
      Matrix.nonsing_inv_nonsing_inv A (by simp [ha]),← inv_adj ha,Matrix.adjugate_pow,
      ← inv_adj (hv μ),mul_assoc]
  unfold normalizedMean meanRadius; rw [he]
  have hjd (A : M) : (J A).det = A.det := by change A.adjugate.det = A.det; simp [Matrix.det_adjugate]
  rw [hjd]; exact (map_smul J _ _).symm

abbrev quietLevel (L n k j : ℕ) (s t : ℝ) := levelField (quietPoint (links L n k s t)) j

def reference (L k j : ℕ) (s t : ℝ) (μ : Fin 4) := quietLevel L 1 k j s t (Bond.forwardFrom 0 μ)

theorem quiet_forward (hj : j < k) (s t : ℝ) (x : Vertex L n k (j+1)) (μ : Fin 4) : quietLevel L n k
    (j+1) s t (Bond.forwardFrom x μ) = normalizedMean (quietLevel L n k j s t) (Bond.forwardFrom x μ) := by
  have h : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  unfold quietLevel
  rw [levelField,dif_pos hj,fieldOfPositiveValues,dif_pos h]; simp [quietPoint]

theorem quiet_directional (hL : Conventions.IsAdmissibleBlockingFactor L) (s t : ℝ) (hj : j ≤ k) :
    ∀ n, 0 < n → Directional (quietLevel L n k j s t) (reference L k j s t) := by
  induction j with
  | zero =>
    intro n hn; have hr (μ : Fin 4) : reference L k 0 s t μ = linkAxis L k s t μ := links_forward hL s t 0 μ
    refine Directional.of_values ?_ fun b => (Quiet.links_mem (k := k) hL hn (s,t)).2 b trivial
    intro x μ; simpa only [hr] using! links_forward hL s t x μ
  | succ j ih =>
    intro n hn; have hu := ih (Nat.le_of_succ_le hj)
    have hfront (x : Vertex L n k (j+1)) (μ : Fin 4) :
        quietLevel L n k (j+1) s t (Bond.forwardFrom x μ) = reference L k (j+1) s t μ := by
      rw [reference, quiet_forward hj,quiet_forward hj,normalizedMean,normalizedMean,meanRadius,meanRadius,
        (hu n hn).contour_eq hL hn Nat.one_pos hj hj (hu 1 Nat.one_pos) x 0 μ]
    unfold quietLevel at hfront ⊢
    rw [levelField,dif_pos (show j < k from hj)] at hfront ⊢; exact Directional.of_positive hL hn hj hfront
end YangMills.Construction.RunningCouplingSlope.Helix
end
