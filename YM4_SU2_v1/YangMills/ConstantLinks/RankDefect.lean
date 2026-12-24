import YangMills.ConstantLinks.TangentPure
import YangMills.ConstantLinks.WilsonPhysical

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Matrix.Norms.L2Operator
open Filter Topology Tower Matrices Quiet.Orbit TheStatementsProvedTogether GaugeChangeHessian
open SmoothChain PeriodicLattice
variable {L n k : ℕ} {a : ℝ}

/-! Reconciliation of the shifted top derivative and physical top
derivative. The shift is an actual infinitesimal gauge orbit, on
which the action Hessian at the unit point vanishes. -/
theorem unit_maps (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) : ChainLinearMapsAt (unitPoint L n k) := by
  exact chain_maps_at_compact_point L hL k n hk hn _ (unit_compact hL hn k)

noncomputable def correction (u : LevelForms L n k) : LevelForms L n k :=
  gaugeOrbitMap (unitPoint L n k) (extendFromTopLinear L n k (chainDriftMap (unitPoint L n k) u))

theorem correct_top (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) (u : LevelForms L n k) :
    tangentTransport (unitPoint L n k) (u + correction u) k = (shiftedGaugeMap (unitPoint L n k) u).val := by
  have hm := unit_maps hL hk hn
  rw [← hm.topDeriv_spec _, map_add, correction, hm.topDeriv_orbit, hm.restrict_extend]; rfl

section
open Pauli
local notation "M" => ComplexMatrix2

/-- At the identity the plaquette Hessian only sees the discrete curl.
The trace cancels the ordering of the four matrix insertions. -/
private theorem bare_energy (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (X : Edge L n k 0 → M) :
    Tower.leftSecondDeriv (plaquetteAction L n k) (fun _ => 1) X X = ∑ᶠ p : Face L n k 0,
        -Wilson.tr ((Complex.I • edgeCoboundary X p) * (Complex.I • edgeCoboundary X p)) := by
  let V (t : ℝ) := expTwist ((t:ℂ) • X) (fun _ => 1)
  let g (p : Face L n k 0) (t : ℝ) := plaquetteCost (V t) p
  rw [action_second_sum hL (Quiet.one_field (n := n) (k := k) (j := 0)) X]
  refine finsum_congr fun p => ?_; change deriv (deriv (g p)) 0 = _
  let Z (x : Vertex L n k 0) (μ : Fin 4) := Complex.I • X (Bond.forwardFrom x μ)
  let i := p.firstAxis
  let j := p.secondAxis; let y := p.origin
  have hg : g p = fun t => 1 - Wilson.tr (increment (Z y i) t * increment (Z (y + unitStep L n _ i) j) t *
    increment (-Z (y + unitStep L n _ j) i) t * increment (-Z y j) t * 1) := by
    have he (z : M) (t : ℝ) : ComplexMatrix2.matExp (Complex.I • ((t : ℂ) • z)) =
        increment (Complex.I • z) t := by rw [smul_comm Complex.I (t:ℂ), Complex.coe_smul]; rfl
    have hi (z : M) (t : ℝ) : (increment z t)⁻¹ = increment (-z) t := by
      rw [increment,increment,smul_neg,Matrix.exp_neg]
    funext t
    simp only [g,V,plaquetteCost,Wilson.twisted_face hL hn,mul_one,Pi.smul_apply,he,hi,Z,y,i,j,mul_assoc]; rfl
  rw [hg,local_second,mul_one,ordered_flat]
  simp only [edgeCoboundary,smul_add,smul_sub,smul_neg,sub_eq_add_neg,Z,y,i,j]
end

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
include hL hk hn
theorem orbit_fine (l : vertexFunctionSpace L n k 0) : (gaugeOrbitMap (unitPoint L n k) l).1.val =
    vertexCoboundary l.val := (congrArg Prod.fst ((unit_maps hL hk hn).orbit_spec l)).trans
    (TrivialFieldRescaledRelations.covDiff_trivialField l.val)

theorem orbit_noise (l : vertexFunctionSpace L n k 0) (i : Fin k) : (gaugeOrbitMap (unitPoint L n k) l).2 i = 0 := by
  apply Subtype.ext; funext b
  have hi := congrFun (congrFun (congrArg Prod.snd ((unit_maps hL hk hn).orbit_spec l)) i) b
  simpa [formValues,gaugeOrbitValues,unitPoint,ComplexMatrix2.conjugateBy,extendOddly] using hi

theorem gauge_energy (u : LevelForms L n k) (l : vertexFunctionSpace L n k 0) :
    let ξ := gaugeOrbitMap (unitPoint L n k) l
    flatH a (u + ξ) (u + ξ) = flatH a u u := by
  intro ξ; have hs : ξ.1.val = vertexCoboundary l.val := orbit_fine hL hk hn l
  have hnz (i : Fin k) : ξ.2 i = 0 := orbit_noise hL hk hn l i
  have hm : noiseMass (u+ξ) = noiseMass u := by
    simp only [noiseMass,levelPairing,fineMass,formValues,add_sub_cancel_left,Prod.snd_add, Pi.add_apply,hnz,add_zero]
  have hc : edgeCoboundary (u.1.val + ξ.1.val) = edgeCoboundary u.1.val := funext fun p => by
    rw [hs]; simp only [edgeCoboundary,Pi.add_apply,vertexCoboundary,PeriodicLattice.Bond.forwardFrom]
    rw [congrArg l.val (add_right_comm p.origin
      (PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k 0) p.firstAxis)
      (PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k 0) p.secondAxis))]
    abel
  rw [flat_decompose hL hn,flat_decompose hL hn,hm,bare_energy hL hn,bare_energy hL hn,
    Prod.fst_add,Submodule.coe_add,hc]

end YangMills.Construction.RunningCouplingSlope.Helix

namespace FlatMode
open scoped ComplexConjugate InnerProductSpace
open Finset Topology YangMills.Construction.PeriodicLattice YangMills.Construction.Matrices
open YangMills.Construction.TheStatementsProvedTogether
open YangMills.Construction.Tower.TrivialLinearization

noncomputable def axisVector (μ : Fin 4) : Edge := WithLp.toLp 2 fun ν => if μ = ν then 1 else 0

section
variable {m : ℕ}

/-! Fourier measurement of the crossing and its adjoint. -/
theorem adjoint_segment (q : Fin 4 → Fin m → ℝ) (i : Alias m) (X : Edge) (μ : Fin 4) :
    LinearMap.adjoint (segmentMap q i) X μ = conj (seg m (ph (q μ (i μ)))) * X μ := by
  have he := LinearMap.adjoint_inner_right (segmentMap q i) (axisVector μ) X
  simp only [PiLp.inner_apply,RCLike.inner_apply',segment_apply,axisVector,
    apply_ite,map_one,map_zero,mul_one,mul_zero,ite_mul,one_mul,zero_mul, Finset.sum_ite_eq,mem_univ,if_true] at he
  exact he
end

open Filter YangMills.Construction YangMills.Construction.Tower
open YangMills.Construction.RunningCouplingSlope
variable {L n k j : ℕ}

/-! At the identity, the chain drift obeys an exact, real coboundary
recurrence. The one-step linearization suffices, including for noise
input at intermediate levels. -/
theorem mean_one (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) :
    meanIterate (trivialField L n k 0) j = trivialField L n k j := normalized_mean_deriv_at_one.level hL hn j hj

theorem mean_covariant_one (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) {B : Tower.Edge L n k j → ComplexMatrix2} (hB : B ∈ edgeFormSpace L n k j) :
    meanCovariantStep (trivialField L n k j) B = crossingSmoothing L n k j B := by
  have hcB := LevelwiseMeans.mem_complexEdgeForms_of_mem hB
  have ho := RealLinearMaps.orientationThroughTop hL hn (j+1) hj
  refine YangMills.SharedProofs.eq_of_eq_on_positive (fun b => ?_) (extendOddly_rev ho _) ?_
  · simp only [meanCovariantStep,Pi.add_apply,holLeftDifferential,covDiff,extendOddly_rev ho,neg_add]
  intro c hc; have hd := normalized_mean_deriv_at_one L hL n k j hn hj c hc
  have he : normalizedMean (trivialField L n k j) c = 1 := hd.2.2.1; have hh := hd.2.2.2 B hcB
  have hlin : linearSmoothing L n k j B c =
      crossingSmoothing L n k j B c - vertexCoboundary (cubeContourAverage L n k j B) c := by
    obtain ⟨μ,hμ⟩ := hc
    let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
    have hb : Set.BijOn (shiftAcross c : Vertex L n k j → Vertex L n k j)
        (sitesInBlock (levelDepth k j) c.source) (sitesInBlock (levelDepth k j) c.target) := by
      refine ⟨?_,fun x _ y _ e => add_right_cancel (b := (c.target - c.source).toSublattice (levelDepth k j)) e,?_⟩
      · intro x hx; obtain ⟨p,hp,rfl⟩ := (P.mem_sitesInBlock _).mp hx
        exact (P.mem_sitesInBlock _).mpr ⟨p,hp,by rw [P.shiftAcross_eq hμ,P.offsetSite_target hμ]⟩
      · intro y hy; obtain ⟨p,hp,rfl⟩ := (P.mem_sitesInBlock _).mp hy
        refine ⟨_,(P.mem_sitesInBlock _).mpr ⟨p,hp,rfl⟩,?_⟩; rw [P.shiftAcross_eq hμ,P.offsetSite_target hμ]
    have hfin := (BlockPaths.block_count torus_block_paths hL hn hj c.source).1
    simp only [crossingSmoothing,extendOddly,if_pos (show c.IsPositivelyOriented from ⟨μ,hμ⟩)]
    exact TrivialLinearization.weighted_contour_decomposition hfin hb
      (contourFormAverage B c.source) (fun x => bondFormSumAlong B (crossingPath c x)) (contourFormAverage B c.target)
  simp only [meanCovariantStep,Pi.add_apply,hh,hlin,SmoothingDerivOnSides.contourLogDrift_trivial hcB,
    covDiff,extendOddly,if_pos hc,he,ComplexMatrix2.conjugateBy,one_mul,inv_one,
    mul_one,vertexCoboundary,sub_add_cancel]

/-! The flat shift is the value of the quiet shift identity at the unit field. -/
theorem unit_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) (ξ : LevelForms L n k) :
    (∀ j ≤ k, tangentForms (trivialField L n k 0) ξ j ∈ edgeFormSpace L n k j) ∧ (shiftedGaugeMap
    (unitPoint L n k) ξ).val = tangentForms (trivialField L n k 0) ξ k := Quiet.shifted_correct hL hk hn
    (U := trivialField L n k 0) ((Quiet.regular hL hn).2.self_of_nhdsWithin Quiet.one_field).1 ξ

theorem tangent_next (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (ξ : LevelForms L n k) : tangentForms (trivialField L n k 0) ξ (j+1) =
      crossingSmoothing L n k j (tangentForms (trivialField L n k 0) ξ j) + (ξ.2 ⟨j,hj⟩).val := by
  have hs := unit_shift hL (by omega) hn ξ
  rw [tangentForms,dif_pos hj,mean_one hL hn hj.le,mean_covariant_one hL hn hj (hs.1 j hj.le)]

/-! Fourier response of the entire flat edge transport Q. -/
/-- At the trivial field, the physical crossing map is the shifted gauge
map restricted to a perturbation of the fine field with zero noise. -/
noncomputable def flatCrossingMap (L n k : ℕ) : edgeFormSpace L n k 0 →ₗ[ℝ] edgeFormSpace L n k k :=
  shiftedGaugeMap (unitPoint L n k) ∘ₗ LinearMap.inl ℝ _ _

theorem crossing_iterate (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (f : edgeFormSpace L n k 0) : (flatCrossingMap L n k f).val = crossingSmoothingIter L n k k f.val := by
  have he (j : ℕ) (hj : j ≤ k) : tangentForms (trivialField L n k 0) (f,0) j = crossingSmoothingIter L n k j f.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [tangent_next hL hn hj, ih (Nat.le_of_succ_le hj)]; change _ + 0 = _
      rw [add_zero]; rfl
  exact (unit_shift hL hk hn (f,0)).2.trans (he k le_rfl)

theorem crossing_spec (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (f : edgeFormSpace L n k 0) (y : Vertex L n k k) (μ : Fin 4) : (flatCrossingMap L n k f).val
    (Bond.forwardFrom y μ) = TrivialLinearization.setAverage (TrivialLinearization.baseVerticesOfCube L n k k y)
    (fun x => edgeFormPathSum f.val (forwardAxisPath x μ (L^k))) := by
  rw [crossing_iterate hL hn hk f]
  exact IteratedSmoothingMeans.forward_average torus_block_partition_properties
    torus_lattice_coordinate_description hL hn f.val y μ

open Matrix
open YangMills.Construction.RunningCouplingSlope.Helix in
theorem average_digit (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (X : Vertex L n k 0 → ComplexMatrix2) (y : Vertex L n k k) :
    setAverage (baseVerticesOfCube L n k k y) X = (((L^k:ℕ):ℂ)^4)⁻¹ • ∑ t, X (cellIndex hL hn k (t,y)) := by
  have hs {i i' : ℤ} (he : i' = i + ↑k) (hc : RefinedBlockCoordinates L n i k) (y : Site L n i)
      (F : Site L n i' → ComplexMatrix2) : setAverage (sitesIn (refinedBlock k y)) F =
      (((L^k:ℕ):ℂ)^4)⁻¹ • ∑ t : Alias (L^k), F (offsetSite (y.toSublattice i') (digit t)) := by
    subst i'; have hb := block_bij hL.1 hc y
    have hf := finsum_mem_eq_of_bijOn _ hb
      (g := F) (f := fun t => F (refinedOffsetSite k y (digit t))) fun _ _ => rfl
    rw [setAverage, ← hb.ncard_eq, ← hf, finsum_mem_univ, finsum_eq_sum_of_fintype]
    simp [Alias, Set.ncard_univ,Nat.card_eq_fintype_card,refinedOffsetSite]
  exact hs (by unfold levelDepth;omega)
    ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).2 (levelDepth k k) k
      (by unfold levelDepth;omega)) y X

noncomputable abbrev GhostData (L n k : ℕ) := vertexFunctionSpace L n k 0 × vertexFunctionSpace L n k k

variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
variable (P : PauliCoordinates L n k)

/-! In the quiet coordinates the action on a fine field is the physical
crossing map with zero noise input. -/
def fineCoords (X : edgeFormSpace L n k 0) (i : Quiet.Fine L n k) : ℝ := P.formCoords (X,0) (.inl i)

theorem noise_zero (X : edgeFormSpace L n k 0) (i : Quiet.Noise L n k) : P.formCoords (X,0) (.inr i) = 0 := by
  have he := (P.formCoords_level (X,0) i.1 i.2).symm.trans (P.formCoords_level 0 i.1 i.2)
  simpa using Complex.ofReal_injective he

theorem fine_pair (X Y : edgeFormSpace L n k 0) :
    (edgeFormPairing X.val Y.val).re = fineCoords P X ⬝ᵥ fineCoords P Y := by
  have he := P.formCoords_pairing (X,0) (Y,0); rw [Fintype.sum_sum_type] at he
  simp only [noise_zero,zero_mul,sum_const_zero,add_zero,levelPairing,formValues,
    Pi.zero_apply,Submodule.coe_zero,Helix.edgeFormPairing_zero_left,Complex.zero_re] at he
  exact he

end FlatMode

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Matrix Filter Topology HelixRank Tower PeriodicLattice Matrices Quiet RankTransport
variable {L n k j : ℕ}

/-! The rectangular blocks of the physical ghost are the transport matrix and its adjoint. -/
theorem zero_coeffs [Fintype (Vertex L n k j)] (v : vertexFunctionSpace L n k j)
    (h : toPauliCoeffs v.val = 0) : v = 0 := by
  apply Subtype.ext; have he := sum_pauli (B:=v.val) fun x => (v.property x trivial).2
  rw [h] at he; simpa using he

section
variable [∀ j, Fintype (PositiveEdge L n k j)]
    [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [DecidableEq (GhostCoordIndex L n k)]

noncomputable def spikeG (P : PauliCoordinates L n k) (i : GhostCoordIndex L n k) : FlatMode.GhostData L n k :=
  P.ghostCoords.symm (Pi.single i 1)
end

variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)] [DecidableEq (GhostCoordIndex L n k)]

theorem spikeG_coords (P : PauliCoordinates L n k) (i : GhostCoordIndex L n k) :
    P.ghostCoords (spikeG P i) = Pi.single i 1 := P.ghostCoords.apply_symm_apply _

theorem spike_top (P : PauliCoordinates L n k) (i : Idx L n k k) : (spikeG P (.inr i)).1 = 0 := by
  apply zero_coeffs; funext j; simp [P.ghostCoords_fst,spikeG_coords]

theorem raw_column (P : PauliCoordinates L n k) (X : ChainPoint L n k) (i j : GhostCoordIndex L n k) :
    ghostReal P X i j = P.ghostCoords (ghostBlockOperator X (spikeG P j)) i := rfl

theorem spike_coeffs [DecidableEq (Idx L n k 0)] (P : PauliCoordinates L n k) (i : Idx L n k 0) :
    toPauliCoeffs (spikeG P (.inl i)).1.val = Pi.single i 1 := funext fun j => by
  simp [P.ghostCoords_fst,spikeG_coords,Pi.single_apply,apply_ite Complex.ofReal]

theorem spike_unit (P : PauliCoordinates L n k) (i : Idx L n k 0) : (spikeG P (.inl i)).1.val = unitSite i := by
  classical
  let v := (spikeG P (.inl i)).1; have he := sum_pauli (B:=v.val) fun x => (v.property x trivial).2
  rw [spike_coeffs P i] at he; simpa [Pi.single_apply,ite_smul] using he

open FlatMode
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k)

theorem spike_fine (i : Idx L n k 0) : (spikeG P (.inl i)).2 = 0 := by
  apply zero_coeffs; funext j; simp [P.ghostCoords_snd,spikeG_coords]

theorem spike_pair (i : Idx L n k 0) (z : vertexFunctionSpace L n k 0) :
    toPauliCoeffs z.val i = ((traceFinsumPairing z.val (spikeG P (.inl i)).1.val).re:ℂ) := by
  classical
  have he := P.lower_pairing (z,0) (spikeG P (.inl i)); rw [spikeG_coords] at he
  simp [Pi.single_apply,mul_ite] at he; simpa only [he] using! P.ghostCoords_fst (z,0) i

include hL hn in
theorem fine_pair_entry (X : ChainPoint L n k) (i j : Idx L n k 0) :
    let G := covDiffLinear L n k X.fine
    (ghostReal P X (.inl i) (.inl j):ℂ) =
      ((edgeFormPairing (G (spikeG P (.inl j)).1).val (G (spikeG P (.inl i)).1).val).re:ℂ) := by
  intro G; rw [raw_column,← P.ghostCoords_fst]
  change toPauliCoeffs (covDiffRealTranspose L n k X.fine (G (spikeG P (.inl j)).1) +
    composedTranspose X (spikeG P (.inl j)).2).val i = _
  rw [spike_fine,map_zero,add_zero,spike_pair P,adjoint_pair_local hL hn X.fine]
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology HelixRank FlatMode Tower PeriodicLattice Matrices RankTransport
open Helix.Uniform Quiet

variable {L n k : ℕ}
variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)] [DecidableEq (GhostCoordIndex L n k)]
section
open scoped Matrix.Norms.L2Operator

def divergence (P : PauliCoordinates L n k) (X : ChainPoint L n k) : Matrix (Idx L n k 0) (Quiet.Fine L n k) ℂ :=
  Matrix.of fun i b => (fineCoords P (covDiffLinear L n k X.fine (spikeG P (.inl i)).1) b : ℂ)

def avgMatrix (P : PauliCoordinates L n k) (X : ChainPoint L n k) : Matrix (Idx L n k k) (Idx L n k 0) ℂ :=
  Matrix.of fun i j => (P.ghostCoords (0,composedCubeAverageLinear X (spikeG P (.inl j)).1) (.inr i) : ℂ)

theorem avgMatrix_apply (P : PauliCoordinates L n k) (X : ChainPoint L n k) (i : Idx L n k k) (j : Idx L n k 0) :
    avgMatrix P X i j = toPauliCoeffs (composedCubeAverageLinear X (spikeG P (.inl j)).1).val i :=
  (P.ghostCoords_snd (0,composedCubeAverageLinear X (spikeG P (.inl j)).1) i).symm

theorem top_coordinate (P : PauliCoordinates L n k) (j : Idx L n k k) (z : vertexFunctionSpace L n k k) :
    (traceFinsumPairing (spikeG P (.inr j)).2.val z.val).re = Quiet.upper P z j := by
  classical
  have he := P.upper_pairing (spikeG P (.inr j)) (0,z); rw [spikeG_coords] at he
  simp [Pi.single_apply,ite_mul] at he; exact he

theorem upper_pair (P : PauliCoordinates L n k) (X : ChainPoint L n k) (i : Idx L n k 0) (j : Idx L n k k) :
    toPauliCoeffs (composedTranspose X (spikeG P (.inr j)).2).val i = (avgMatrix P X)ᴴ i j := by
  let u := (spikeG P (.inl i)).1; let v := (spikeG P (.inr j)).2
  let z := composedCubeAverageLinear X u
  have hd := Quiet.average_pair X v u
  rw [spike_pair P,hd,avgMatrix,conjTranspose_apply,of_apply,Complex.star_def,Complex.conj_ofReal]
  exact congrArg Complex.ofReal (top_coordinate P j z)

variable (P : PauliCoordinates L n k) (X : ChainPoint L n k)
local notation "F" => vertexFunctionSpace L n k 0
local notation "T" => vertexFunctionSpace L n k k
local notation "A" => avgMatrix P X
local notation "R" => composedCubeAverageLinear X
local notation "Rt" => composedTranspose X

/-! The physical transpose and the ordinary matrix adjoint agree on
the Pauli coordinates used in the gauge residual. -/
theorem avg_read (u : F) :
    (fun i => (Quiet.upper P (R u) i : ℂ)) = A *ᵥ (fun i => (Quiet.lower P u i : ℂ)) := funext fun i => by
  let v := (spikeG P (.inr i)).2
  have hv (j) : (Quiet.lower P (Rt v) j : ℂ) = A i j := by
    change (P.ghostCoords (Rt v,0) (.inl j) : ℂ) = _
    rw [← P.ghostCoords_fst,show toPauliCoeffs (Rt v).val j = _ from upper_pair P X j i]
    simp [avgMatrix,Complex.star_def]
  have hr : Quiet.upper P (R u) i = Quiet.lower P (Rt v) ⬝ᵥ Quiet.lower P u := (top_coordinate P i _).symm.trans
      ((congrArg Complex.re (average_pair X v u)).symm.trans (lower_pair P _ _).symm)
  simp only [hr,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,hv]

theorem transpose_read (v : T) :
    (fun i => (Quiet.lower P (Rt v) i : ℂ)) = Aᴴ *ᵥ (fun i => (Quiet.upper P v i : ℂ)) := funext fun i => by
  let u := (spikeG P (.inl i)).1
  have hr : (Quiet.lower P (Rt v) i : ℂ) = ((Quiet.upper P (R u) ⬝ᵥ Quiet.upper P v : ℝ) : ℂ) := by
    change (P.ghostCoords (Rt v,0) (.inl i) : ℂ) = _; rw [← P.ghostCoords_fst,spike_pair P]
    exact congrArg Complex.ofReal ((congrArg Complex.re (average_pair X v u)).trans
      ((Quiet.upper_pair P _ _).symm.trans (dotProduct_comm _ _)))
  rw [hr]
  simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,conjTranspose_apply,avgMatrix,
    of_apply,Complex.star_def,Complex.conj_ofReal]
  rfl

/-- Both the full cell and its fine restriction use this same residual column. -/
theorem gauge_column (b : edgeFormSpace L n k 0) :
    let d := fun i => (Quiet.lower P (covDiffRealTranspose L n k X.fine b) i : ℂ)
    d - ((L:ℝ)^(4*k)) • (Aᴴ *ᵥ (A *ᵥ d)) = fun i => (Quiet.lower P (chainGaugeResidual X b) i : ℂ) := by
  dsimp only; rw [← avg_read P X,← transpose_read P X]; funext i
  simp only [chainGaugeResidual,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.real_smul]
end

/-! Exact factorization of the unweighted ghost by its local gradients
and its two differently transported vertex averages. -/
theorem ghost_factor (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (X : ChainPoint L n k) : realLift (Quiet.ghostReal P X) =
    fromBlocks (divergence P X * (divergence P X)ᴴ) (avgMatrix P X)ᴴ (avgMatrix P X) 0 := by
  ext (i|i) (j|j)
  · change (Quiet.ghostReal P X (.inl i) (.inl j):ℂ) = (divergence P X * (divergence P X)ᴴ) i j
    rw [fine_pair_entry hL hn,fine_pair P,dotProduct_comm]
    simp only [Matrix.mul_apply,conjTranspose_apply,divergence,of_apply,Complex.star_def,
      Complex.conj_ofReal,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  · change (Quiet.ghostReal P X (.inl i) (.inr j):ℂ) = (avgMatrix P X)ᴴ i j; rw [raw_column,← P.ghostCoords_fst]
    change toPauliCoeffs (covDiffRealTranspose L n k X.fine
      (covDiffLinear L n k X.fine (spikeG P (.inr j)).1) + composedTranspose X (spikeG P (.inr j)).2).val i = _
    rw [spike_top P j,map_zero,map_zero,zero_add,upper_pair]
  · change (Quiet.ghostReal P X (.inr i) (.inl j):ℂ) = avgMatrix P X i j
    rw [raw_column,← P.ghostCoords_snd,avgMatrix_apply]; rfl
  · change (Quiet.ghostReal P X (.inr i) (.inr j):ℂ) = 0; rw [raw_column,← P.ghostCoords_snd]
    change toPauliCoeffs (composedCubeAverageLinear X (spikeG P (.inr j)).1).val i = 0
    rw [spike_top,map_zero]; simp [toPauliCoeffs]
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open HelixRank Tower Matrices
variable {L n k : ℕ}

section
open scoped Matrix.Norms.L2Operator
section
open Filter Topology PeriodicLattice Helix TheStatementsProvedTogether MeanIteratesHolomorphicOfNear
variable {j : ℕ}
local notation "M" => ComplexMatrix2

/-! All steps of either branch induce a single smooth germ on the
four forward links. One reference step at n = k = 1 suffices. -/
theorem regular_sample [Fintype (Tower.Edge L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    AnalyticAt ℂ (sampleLinks (n:=n) hL hj) 1 ∧ sampleLinks (n:=n) hL hj 1 = 1 := by
  classical
  constructor
  · refine AnalyticAt.pi fun b => ?_
    have hp (e : PositiveEdge L n k j) := (ContinuousLinearMap.proj ((axisIndex hL hj).symm e).1 :
      AxisInput →L[ℂ] M).analyticAt 1
    by_cases h : b.IsPositivelyOriented
    · simpa only [sampleLinks,fieldOfPositiveValues,dif_pos h] using! hp ⟨b,h⟩
    · have h' := Bond.opposite_isPositivelyOriented h
      simp only [sampleLinks,fieldOfPositiveValues,dif_neg h,dif_pos h']
      exact ComplexMatrix2.analyticAt_inv (hp ⟨b.opposite,h'⟩) (by simp)
  · funext b; simp [sampleLinks,fieldOfPositiveValues]

def centralField (hL : Conventions.IsAdmissibleBlockingFactor L) := sampleLinks (n:=1) hL (show 0 ≤ 1 by decide)

def centralEdge (L : ℕ) (μ : Fin 4) : Tower.Edge L 1 1 (0+1) := Bond.forwardFrom 0 μ

def central (hL : Conventions.IsAdmissibleBlockingFactor L) (v : AxisInput) (μ : Fin 4) :=
  normalizedMean (centralField hL v) (centralEdge L μ)

def centralRadius (hL : Conventions.IsAdmissibleBlockingFactor L) (v : AxisInput) (μ : Fin 4) :=
  meanRadius (centralField hL v) (centralEdge L μ)

theorem central_analytic (hL : Conventions.IsAdmissibleBlockingFactor L) (μ : Fin 4) : AnalyticAt ℂ
    (fun v => central hL v μ) 1 ∧ AnalyticAt ℂ (fun v => centralRadius hL v μ) 1 ∧ centralRadius hL 1 μ = 1 := by
  letI : NeZero L := ⟨hL.pos.ne'⟩
  letI : Fintype (Tower.Edge L 1 1 0) := Fintype.ofFinite _
  obtain ⟨hU,h0⟩ := regular_sample (n:=1) hL (show 0 ≤ 1 by decide)
  have hc : (centralEdge L μ).IsPositivelyOriented := ⟨μ,by simp [centralEdge,Bond.forwardFrom]⟩
  obtain ⟨hr,hn⟩ := mean_at_one normalized_mean_deriv_at_one hL Nat.one_pos Nat.one_pos _ hc
  refine ⟨hn.comp_of_eq hU h0,hr.comp_of_eq hU h0,?_⟩; rw [centralRadius,centralField,h0]
  exact (normalized_mean_deriv_at_one L hL 1 1 0 Nat.one_pos Nat.one_pos _ hc).2.1

theorem sample_directional (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j ≤ k) (v : AxisInput) : Directional (sampleLinks (n:=n) hL hj v) v := by
  unfold sampleLinks; apply Directional.of_positive hL hn hj
  intro x μ; have hh : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  rw [fieldOfPositiveValues,dif_pos hh]
  exact congrArg (fun y => v y.1) ((axisIndex hL hj).symm_apply_apply (μ,x))

private theorem sample_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    {v : AxisInput} (hv : v ∈ axisSet) :
    sampleLinks (n:=n) hL hj v ∈ fieldSpace L n k j :=
  FibreActionProof.fieldOfPositiveValues_mem_fieldSpace (fun _ => hv _)
    (Tower.RealLinearMaps.orientationThroughTop hL hn _ hj)

private theorem central_single_axis (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∀ r v, v ∈ axisSet → central hL (singleAxis r (v r)) = (singleAxis r (v r))^L := by
  intro r v hv
  let u := singleAxis r (v r)
  have hm : u ∈ axisSet := by
    intro μ
    unfold u singleAxis
    split_ifs
    · exact hv r
    · exact one_mem _
  have hf := sample_mem hL Nat.one_pos Nat.one_pos.le hm
  have hd := sample_directional hL Nat.one_pos Nat.one_pos.le u
  funext μ
  exact single_normalized hL Nat.one_pos Nat.one_pos hf hd.front
    (e := centralEdge L μ) (μ := μ) (by simp [centralEdge,Bond.forwardFrom])

/-! Iterating the common four-axis update controls all homogeneous profiles
uniformly in the number and size of blocks. -/
theorem corrected_update (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ F : AxisInput → AxisInput, ContDiffAt ℝ 5 F 1 ∧ central hL =ᶠ[𝓝[axisSet] 1] F ∧ ‖fderiv ℝ F 1‖ ≤ (L:ℝ) := by
  have hs : ContDiffAt ℝ 5 (central hL) 1 :=
    contDiffAt_pi.mpr fun μ => (central_analytic hL μ).1.contDiffAt.restrict_scalars ℝ
  obtain ⟨F,hF,hc,hd⟩ := correct_axes hs (central_single_axis hL)
  refine ⟨F,hF,hc,ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_⟩
  rw [hd]; exact norm_nsmul_le

def axes (L n k j : ℕ) (p : Plane) (μ : Fin 4) := physical L n k j p (Bond.forwardFrom 0 μ)

theorem axes_direction (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) (p : Plane) :
    Directional (physical L n k j p) (axes L n k j p) := by
  suffices ∃ v, Directional (physical L n k j p) v by
    obtain ⟨v,h⟩ := this; rwa [show axes L n k j p = v from funext fun μ => h.front 0 μ]
  exact ⟨_,quiet_directional hL _ _ hj n hn⟩

theorem central_contour (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (p : Plane) (x : Vertex L n k (j+1)) (μ : Fin 4) : contourMean (physical L n k j p)
    (Bond.forwardFrom x μ) = contourMean (centralField hL (axes L n k j p)) (centralEdge L μ) :=
  (axes_direction hL hn hj.le p).contour_eq hL hn Nat.one_pos hj Nat.one_pos
    (sample_directional hL Nat.one_pos Nat.one_pos.le _) x 0 μ

theorem axes_recur (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {F : AxisInput → AxisInput} (hF : central hL =ᶠ[𝓝[axisSet] 1] F) (hj : j < k) : axes L n k (j+1) =ᶠ[𝓝 0]
      fun p => F (axes L n k j ((L:ℝ)⁻¹ • p)) := by
  have ht : Tendsto (fun p : Plane => (L:ℝ)⁻¹ • p) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x:=𝓝 (0:Plane))).const_smul (L:ℝ)⁻¹
  obtain ⟨h₁,h₂⟩ := tendsto_nhdsWithin_iff.mp (physical_lim hL hn j hj.le)
  have ha : Tendsto (axes L n k j) (𝓝 0) (𝓝[axisSet] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pi_nhds.mpr fun μ => tendsto_pi_nhds.mp h₁ _, h₂.mono fun _ h μ => h.1 _ trivial⟩
  filter_upwards [(ha.comp ht).eventually hF] with p hp
  rw [← show central hL _ = F (axes L n k j ((L:ℝ)⁻¹ • p)) from hp]
  funext μ; unfold axes; rw [physical_forward hL hj]
  simp only [central,normalizedMean,meanRadius,central_contour hL hn hj] <;> rfl

theorem zero_axes (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j ≤ k) : axes L n k j 0 = 1 := funext fun μ => by
  simp [axes,physical_zero hL hn hj]

theorem seed (hL : Conventions.IsAdmissibleBlockingFactor L) : ∃ A : ℝ, ∀ n k : ℕ, Jet (axes L n k 0) 5 A := by
  let seed (p : Plane) := linkAxis L 0 p.1 p.2
  have hs : ContDiffAt ℝ (↑(5:ℕ)) seed 0 := contDiffAt_pi.mpr fun μ => Quiet.linkAxis_smooth L 0 μ 0
  obtain ⟨A,hA⟩ := jet_exists hs; refine ⟨A,fun n k => ?_⟩
  suffices he : axes L n k 0 = seed from he.symm ▸ hA
  funext p μ; have hp := meshAt_pos_of_pos hL.pos k 0
  have he : axes L n k 0 p μ = linkAxis L k ((meshAt L k 0)⁻¹ * p.1) ((meshAt L k 0)⁻¹ * p.2) μ := by
    exact links_forward hL _ _ (0:Vertex L n k 0) μ
  rw [he]
  simp only [
    seed,linkAxis,Quiet.axis,
    finestMesh,mul_inv_cancel_left₀ hp.ne',show meshAt L 0 0 = 1 by simp [meshAt],one_mul]

theorem axes_bound (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ C : ℝ, ∀ {n k : ℕ}, 0 < n → ∀ j ≤ k, Jet (axes L n k j) 5 C := by
  obtain ⟨F,hF,hf,hl⟩ := corrected_update hL
  obtain ⟨A,hA⟩ := seed hL
  have hp : 1 < (L:ℝ) := by exact_mod_cast (by have := hL.2;omega : 1 < L)
  obtain ⟨D,hD⟩ := profile_fixed (E:=Plane) (N:=5) (A:=A) F hp hF hl
  exact ⟨D,fun {n k} hn => hD (axes L n k) k (hA n k) (fun _ hj => zero_axes hL hn hj)
    (fun _ hj => axes_recur hL hn hf hj)⟩

end

open Matrix

theorem mesh_bounds {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    0 < meshAt L k j ∧ meshAt L k j ≤ 1 :=
  ⟨meshAt_pos_of_pos hL.pos k j,
    zpow_le_one_of_nonpos₀ (by exact_mod_cast (show 1 ≤ L from hL.pos) : 1 ≤ (L:ℝ)) (by omega)⟩

abbrev projectedKernel (L n k : ℕ) [∀ j, Fintype (Vertex L n k j)]
    [∀ j, DecidableEq (Idx L n k j)] := cubeProduct (physical L n k) k
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]

theorem product_action (hL : Conventions.IsAdmissibleBlockingFactor L) (p : Plane)
    {B : Vertex L n k 0 → ComplexMatrix2} (hB : ∀ x, B x ∈ ComplexMatrix2.traceless) (j : ℕ) :
    let T := actAt (Helix.links L n k p.1 p.2) j B
    (∀ x, T x ∈ ComplexMatrix2.traceless) ∧ cubeProduct (physical L n k) j p *ᵥ toPauliCoeffs B =
        ((L:ℝ)^2)^j • toPauliCoeffs T := by
  dsimp only
  induction j with
  | zero => rw [cubeProduct,one_mulVec,pow_zero,one_smul]; exact ⟨hB,rfl⟩
  | succ j ih =>
    rw [cubeProduct,physical_apply hL]
    refine ⟨cube_traceless (meanIterate (Helix.links L n k p.1 p.2) j) ih.1,?_⟩
    rw [← mulVec_mulVec,ih.2,Matrix.mulVec_smul,cube_action _ ih.1,smul_smul,← pow_succ] <;> rfl

theorem product_pauli (hL : Conventions.IsAdmissibleBlockingFactor L) (p : Plane) (x : Idx L n k 0 → ℂ) :
    cubeProduct (physical L n k) k p *ᵥ x =
      ((L:ℝ)^2)^k • toPauliCoeffs (actAt (Helix.links L n k p.1 p.2) k (ofPauliCoeffs x)) := by
  have h := (product_action hL p (Tower.ofPauliCoeffs_mem_traceless x) k).2
  rwa [show toPauliCoeffs (ofPauliCoeffs x) = x from
    funext fun i => PauliCoefficients.of_sum (fun a => x (a,i.2)) i.1] at h

open Filter Topology PeriodicLattice Helix Helix.Uniform TheStatementsProvedTogether
open scoped ComplexConjugate
variable {p : Plane}
local notation "U" => links L n k (Prod.fst p) (Prod.snd p)

/-! Identify both matrix actions on real vertex fields, including
the transpose specified by the actual v186 paired spaces. -/
theorem projected_apply (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hr : Realized U) (x : vertexFunctionSpace L n k 0) : projectedKernel L n k p *ᵥ toPauliCoeffs x.val =
      ((L:ℝ)^2)^k • toPauliCoeffs (iterAverageLinear L n k U x).val := by
  rw [hr]; exact (product_action hL p (B := x.val) (fun t => (Submodule.mem_pi.mp x.property t trivial).2) k).2

variable [∀ j, Fintype (PositiveEdge L n k j)] (P : PauliCoordinates L n k)

theorem projected_avg [DecidableEq (GhostCoordIndex L n k)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hr : Realized U) :
    projectedKernel L n k p = ((L:ℝ)^2)^k • CellMove.avgMatrix P (quietPoint U) := by
  ext i j
  have h := projected_apply hL hr (spikeG P (.inl j)).1; rw [spike_coeffs P j,mulVec_single_one] at h
  simpa only [Matrix.smul_apply,CellMove.avgMatrix_apply] using! congrFun h i

end

open scoped ComplexConjugate
open Matrix Helix Helix.Uniform Quiet
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (P : PauliCoordinates L n k) (p : Plane)
local notation "U" => links L n k (Prod.fst p) (Prod.snd p)

/-! Covariant divergence in fine Pauli coordinates. -/
def divergence : Matrix (Idx L n k 0) (Quiet.Fine L n k) ℂ := Matrix.of fun i b =>
  toPauliCoeffs (covDiffRealTranspose L n k U (basisFine P b)).val i

end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix.NoiseJet
open Matrix Filter Topology HelixRank
open scoped Matrix.Norms.L2Operator
open Tower Matrices RankTransport Quiet
variable {a : ℝ} {L : ℕ}

/-! Noise weights use the same four-link reference step as the normalized
mean. Its analytic radius gives a uniform bound at every scale. -/
def invWeight (a : ℝ) (L n k : ℕ) (x : Plane) (i : Noise L n k) : ℂ := ((weight a (links L n k x.1 x.2) i)⁻¹ : ℝ)

theorem weight_uniform (ha : 0 < a) (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n k : ℕ}, 0 < n → ∀ i, Jet (fun x => invWeight a L n k x i) 4 D := by
  obtain ⟨C,hC⟩ := axes_bound hL
  let g (v : AxisInput) (μ : Fin 4) : ℂ := ((a * (centralRadius hL v μ).re)⁻¹ : ℝ)
  have hs : ContDiffAt ℝ (↑(4:ℕ)) g 1 := by
    refine contDiffAt_pi.mpr fun μ => ?_
    obtain ⟨_,hr,h0⟩ := central_analytic hL μ
    have hc : ContDiffAt ℝ (↑(4:ℕ)) (fun v => centralRadius hL v μ) 1 := hr.contDiffAt.restrict_scalars ℝ
    have hm := (contDiffAt_const (c := a)).mul (hc.continuousLinearMap_comp Complex.reCLM)
    exact (hm.inv (by simp [h0,ha.ne'])).continuousLinearMap_comp Complex.ofRealCLM
  obtain ⟨D,hD⟩ := jet_comp_all C hs; refine ⟨max 0 D,le_max_left ..,?_⟩
  intro n k hn i
  let j := i.1.val; have hj : j < k := i.1.isLt
  obtain ⟨⟨μ,z⟩,he⟩ := (axisIndex (n:=n) hL hj).surjective i.2.2; let f (p) := g (axes L n k j p) μ
  have hf : Jet f 4 D := (hD _ ((hC hn j hj.le).restrict (by decide)) (zero_axes hL hn hj.le)).proj μ
  let d := meshAt L k j
  obtain ⟨hd,hu⟩ := mesh_bounds hL hj.le; apply ((hf.shrink hd.le hu).mono (le_max_right ..)).congr
  refine Eventually.of_forall fun x => ?_; unfold invWeight weight radius
  dsimp only; rw [← he,← physical_apply (n:=n) (k:=k) hL j x]
  change (((a * (meanRadius (physical L n k j (d • x)) (PeriodicLattice.Bond.forwardFrom z μ)).re)⁻¹ : ℝ) : ℂ) = _
  unfold f g centralRadius meanRadius; rw [central_contour hL hn hj]
end YangMills.Construction.RunningCouplingSlope.Helix.NoiseJet

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open Matrix HelixRank Tower Matrices PeriodicLattice Helix Helix.Uniform Helix.Pauli
variable {L n k : ℕ} [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) (p : Plane)
local notation "I" => Vertex L n k 0

/-! One incidence formula covers the flat field and both rotated directions. -/
noncomputable def turnEntry (μ : Fin 4) (a b : Fin 3) (p : Plane) := rot p.1 p.2 μ b.rev a.rev - rot 0 0 μ b.rev a.rev
open WilsonTrace.Angular WilsonJacobi

theorem rot_flat (μ : Fin 4) : rot 0 0 μ = 1 := by
  unfold rot; split_ifs
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rx,s,r]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ry,s,r]
  · rfl

include hn hk in
theorem divergence_formula (i z : I) (a b : Fin 3) (μ : Fin 4) :
    divergence P p (a,i) (b,axisIndex hL (Nat.zero_le k) (μ,z)) =
      (turnEntry μ a b (finestMesh L k • p) + (if a = b then 1 else 0)) *
        (if i - unitStep L n (levelDepth k 0) μ = z then 1 else 0) -
        (if a = b then 1 else 0) * (if i = z then 1 else 0) := by
  let j := (b,axisIndex hL (Nat.zero_le k) (μ,z))
  let X := spinField (Quiet.basisFine P j)
  have he (q : Plane) : divergence P q (a,i) j = divAt (finestMesh L k*q.1) (finestMesh L k*q.2) X i a.rev := by
    rw [divergence,of_apply,linear_divergence hL hn hk q.1 q.2 _ X (spinField_eq _)]
    change pauliCoeff a (generator _) = _
    rw [generator_coords]; exact PauliCoefficients.of_sum _ a
  have hs (x : I) (ν : Fin 4) (c : Fin 3) :
      readAt X x ν c = if c = b.rev then if ν = μ then if x = z then 1 else 0 else 0 else 0 := by
    unfold X j; rw [basis_at hL]
    have hb : c.rev = b ↔ c = b.rev := ⟨fun h => by rw [← h,Fin.rev_rev],
      fun h => by rw [h,Fin.rev_rev]⟩
    simp only [Pi.single_apply,Prod.mk.injEq,Equiv.apply_eq_iff_eq,hb,ite_and,
      apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  change divergence P p (a,i) j = _; rw [he,divAt,Finset.sum_apply,Fintype.sum_eq_single μ]
  · have heq : b.rev = a.rev ↔ a = b := Fin.rev_inj.trans eq_comm
    simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,hs,ite_true,mul_ite,
      mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,turnEntry,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,rot_flat,Matrix.one_apply,heq,Fin.rev_inj]
    split_ifs <;> simp_all
  · intro ν hν; simp [Pi.sub_apply,Matrix.mulVec,dotProduct,hs,hν]
end YangMills.Construction.RunningCouplingSlope.RankTransport
end
