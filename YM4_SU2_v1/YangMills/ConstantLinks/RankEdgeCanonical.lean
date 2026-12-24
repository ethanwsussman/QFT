import YangMills.ConstantLinks.RankCrossEntries

noncomputable section

open scoped ComplexConjugate
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix Filter Topology HelixRank Tower
variable {L n k : ℕ}

namespace Uniform
open Quiet RankTransport
local notation "I" => Vertex L n k 0
local notation "T" => Vertex L n k k

/-! Match the fine block of the actual ghost with the physical
Pauli stencil, including the reversal between the two color bases. -/
open FlatMode PeriodicLattice Matrices Pauli in
theorem ghost_atom_real [Fintype I] (θ φ : ℝ) (i j : Idx L n k 0) :
    let z := Pauli.ghostForm θ φ (atom i.2 i.1.rev) (atom j.2 j.1.rev)
    (z.re:ℂ) = z := by
  intro z; apply Complex.conj_eq_iff_re.mp
  change star (∑ y : I, ∑ μ : Fin 4, grad θ φ (atom i.2 i.1.rev) y μ ⬝ᵥ grad θ φ (atom j.2 j.1.rev) y μ) = _
  simp only [star_sum,star_dot,Pauli.grad,star_sub,star_rot,star_atom]; rfl

variable [∀ j, Fintype (PositiveEdge L n k j)]

private theorem fine_column [∀ j, DecidableEq (PositiveEdge L n k j)] [Fintype (Fin 3 × I)] [Fintype (Fin 3 × T)]
    (P : PauliCoordinates L n k) (b : Fine L n k) : P.formCoords (basisFine P b,0) = Pi.single (.inl b) 1 := by
  let Z := P.formCoords.symm (Sum.elim (Pi.single b 1) 0)
  funext a
  cases a with
  | inl a =>
    have he := (P.formCoords_base (Z.1,0) a).symm.trans (P.formCoords_base Z a)
    simp only [Z, LinearEquiv.apply_symm_apply, Sum.elim_inl] at he
    simpa [Pi.single_apply, basisFine] using Complex.ofReal_injective he
  | inr a => simp [FlatMode.noise_zero]

theorem divergence_gradient [∀ j, DecidableEq (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)] [DecidableEq
    (GhostCoordIndex L n k)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k)
    (p : Plane) : divergence P p = CellMove.divergence P (quietPoint (links L n k p.1 p.2)) := by
  ext i b
  have hb : FlatMode.fineCoords P (basisFine P b) = Pi.single b 1 := funext fun a => by
    simp [FlatMode.fineCoords, fine_column, Pi.single_apply]
  rw [divergence,of_apply,spike_pair P,adjoint_pair_local hL hn,
    FlatMode.fine_pair P,hb,single_one_dotProduct] <;> rfl

theorem ghost_periodic [∀ j, DecidableEq (PositiveEdge L n k j)] [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [DecidableEq (GhostCoordIndex L n k)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) : ∀ᶠ p in 𝓝 0, PeriodicRows (ghostIndex hL hn k) (realGhost P p) := by
  let _ : ∀ j, DecidableEq (Idx L n k j) := fun _ => Classical.typeDecidableEq _
  filter_upwards [maps_near hL hn hk] with p hr
  let U := links L n k p.1 p.2; have hd := divergence_shift hL hn hk P p
  have hp : shiftedCells (Equiv.refl _) (vertexDigits hL hn k)
      (CellMove.avgMatrix P (quietPoint U)) := by
    intro i j t s
    apply smul_right_injective _ (show ((L:ℝ)^2)^k ≠ 0 by have := hL.pos; positivity)
    have hg : shiftedCells (Equiv.refl _) (vertexDigits hL hn k) (projectedKernel L n k p) := vertex_rows hL hn p
    rw [projected_avg P hL hr.mean_apply] at hg; exact hg i j t s
  rw [realGhost,CellMove.ghost_factor hL hn,← divergence_gradient hL hn P p]; rintro (a|a) (b|b) y t
  · exact (hd.mul hd.adjoint) a b t y
  · exact hp.adjoint a b t y
  · exact hp a b t y
  · rfl

open PeriodicLattice Matrices
variable [∀ j, Fintype (Vertex L n k j)] [DecidableEq (GhostCoordIndex L n k)]
section
open FlatMode Pauli
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k)

theorem spike_generator (i : Idx L n k 0) : (spikeG P (.inl i)).1.val = generator ∘ atom i.2 i.1.rev := by
  classical
  funext y; rw [spike_unit]
  by_cases hy : y = i.2
  · have hrs (c : Fin 3) : c.rev = i.1.rev ↔ c = i.1 := ⟨fun h => by simpa using congrArg Fin.rev h,congrArg Fin.rev⟩
    simp [unitSite,atom,generator_coords,hy,Pi.single_apply,hrs,ite_smul]
  · simp [unitSite,atom,generator_coords,hy]

include hL hn hk in
theorem bare_ghost_entry (x : Plane) (i j : Idx L n k 0) :
    (ghostReal P (quietPoint (links L n k x.1 x.2)) (.inl i) (.inl j):ℂ) =
    Pauli.ghostForm (finestMesh L k*x.1) (finestMesh L k*x.2) (atom i.2 i.1.rev) (atom j.2 j.1.rev) := by
  rw [fine_pair_entry hL hn,← ghost_atom_real]
  apply congrArg Complex.ofReal; apply congrArg Complex.re
  simp only [edgeFormPairing,traceFinsumPairing,finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp (axisIndex hL (Nat.zero_le k)),Fintype.sum_prod_type,Finset.sum_comm]
  let D := covDiffLinear L n k (links L n k x.1 x.2)
  change (∑ y : I, ∑ μ, ComplexMatrix2.halfTrace ((D (spikeG P (.inl j)).1).val (Bond.forwardFrom y μ) *
    (D (spikeG P (.inl i)).1).val (Bond.forwardFrom y μ))) = _
  unfold D
  simp only [linear_gradient hL hn hk x.1 x.2 _ _ (spike_generator P i),
    linear_gradient hL hn hk x.1 x.2 _ _ (spike_generator P j),generator_pair]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun μ _ => dotProduct_comm _ _

def reverseColor : Fin 3 ≃ Fin 3 := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

include hk in
theorem bare_ghost_row [NeZero L] (x : Plane) (ψ : T → ℂ) :
    let e := Equiv.prodCongr reverseColor (Equiv.refl (Alias (L^k)))
    reindex e e (blockRow (ghostIndex hL hn k) ψ (realGhost P x)).toBlocks₁₁ =
      cellRow hL hn ψ (bareGhost (finestMesh L k*x.1) (finestMesh L k*x.2)) := by
  intro e; ext ⟨a,u⟩ ⟨b,v⟩
  simp only [reindex_apply,submatrix_apply,toBlocks₁₁,blockRow,of_apply,cellRow]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (ghostReal P (quietPoint (links L n k x.1 x.2)) (.inl (a.rev,cellIndex hL hn k (u,0)))
    (.inl (b.rev,cellIndex hL hn k (v,t))) : ℂ) * ψ t = _
  rw [bare_ghost_entry hL hn hk,Fin.rev_rev,Fin.rev_rev]; rfl
end

variable [NeZero L] [∀ j, DecidableEq (Idx L n k j)]

/-! Read both rectangular blocks of the physical ghost and the zero
corner directly from the normalized coarse-cell transports. -/
noncomputable def scaledGhost (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (P : PauliCoordinates L n k) (ψ : Vertex L n k k → ℂ) (x : Plane) :=
  ((L:ℝ)^2)^k • blockRow (ghostIndex hL hn k) ψ (realGhost P x)

theorem scaledGhost_parts (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k)
    {ψ : TopLabel L n → Vertex L n k k → ℂ} (hs : TopWaves ψ) (p : TopLabel L n) : ∀ᶠ x in 𝓝 0,
      let G := scaledGhost hL hn P (ψ p) x
      G = fromBlocks G.toBlocks₁₁ (vertexRow hL hn (ψ p) x)ᴴ
        (vertexRow hL hn (ψ p) x) 0 := by
  filter_upwards [maps_near hL hn hk] with x hR
  intro G
  have hp : shiftedCells (Equiv.refl _) (vertexDigits hL hn k) (projectedKernel L n k x) := vertex_rows hL hn x
  let X := quietPoint (links L n k x.1 x.2); let V := vertexDigits hL hn k
  let s := ((L:ℝ)^2)^k; let H := realGhost P x
  have ht : H = fromBlocks (CellMove.divergence P X * (CellMove.divergence P X)ᴴ)
      (CellMove.avgMatrix P X)ᴴ (CellMove.avgMatrix P X) 0 := CellMove.ghost_factor hL hn P X
  have h12 : G.toBlocks₁₂ = (vertexRow hL hn (ψ p) x)ᴴ := by
    change s • waveRow V (Equiv.refl _) H.toBlocks₁₂ (ψ p) = (waveRow (Equiv.refl _) V (projectedKernel L n k x) (ψ p))ᴴ
    rw [← waveRow_adjoint hp (hs.conj_neg hL hn p),ht,toBlocks_fromBlocks₁₂,
      projected_avg P hL hR.mean_apply,conjTranspose_smul,star_trivial,waveRow_smul]
  have h21 : G.toBlocks₂₁ = vertexRow hL hn (ψ p) x := by
    change s • waveRow (Equiv.refl _) V H.toBlocks₂₁ (ψ p) = waveRow (Equiv.refl _) V (projectedKernel L n k x) (ψ p)
    rw [ht,toBlocks_fromBlocks₂₁,projected_avg P hL hR.mean_apply,waveRow_smul]
  suffices h22 : G.toBlocks₂₂ = 0 by rw [← h22,← h12,← h21,fromBlocks_toBlocks]
  change s • waveRow (Equiv.refl _) (Equiv.refl _) H.toBlocks₂₂ (ψ p) = 0; rw [ht,toBlocks_fromBlocks₂₂]
  ext; simp [waveRow]
end Uniform

open FlatMode
variable [NeZero L]
open PeriodicLattice Matrices
variable {m : ℕ}

noncomputable def forceWeight (q : Fin 4 → Fin m → ℝ) : Matrix (slots (Fin 3) m) (slots (Fin 3) m) ℂ :=
  fromBlocks (cellWeight (Fin 3) q) 0 0 1

theorem forceWeight_unit [NeZero m] {q : Fin 4 → Fin m → ℝ} {a : Alias m}
    (hq : Frequencies a q) : IsUnit (forceWeight q) := by
  rw [isUnit_iff_isUnit_det,forceWeight,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact (isUnit_iff_isUnit_det _).mp (cellWeight_unit hq)

open RankTransport Helix.Uniform

/-- Use a Wilson spectator for the fine block and the same vertex transport
as in the divergence projection for the two border blocks. -/
noncomputable def weightedGhost [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) (x : Plane) :
    Matrix (slots (Fin 3) (L^k)) (slots (Fin 3) (L^k)) ℂ :=
  let q := gridBranch (L^k) (mom _ p)
  let ψ := (top_system hL hn k).choose p
  let R := vertexRow hL hn ψ x; let W := cellWeight (Fin 3) q
  let e := Prod.map (fun c : Fin 3 => (c, (2 : Fin 4))) (id : Alias (L^k) → Alias (L^k))
  fromBlocks ((weightedStencil hL hn ψ q x).submatrix e e) (W * Rᴴ) (R * Wᴴ) 0

end YangMills.Construction.RunningCouplingSlope.Helix
end

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped Kronecker ComplexConjugate InnerProductSpace
open Matrix HelixRank FlatMode Helix Helix.Uniform Tower Topology Matrices PeriodicLattice
open TheStatementsProvedTogether

section
variable {m : ℕ}

/-! Explicit coupling and covariance in the flat, normalized edge basis. -/
def edgeCoarse (q : Fin 4 → Fin m → ℝ) : Matrix Axes (EdgeColors m) ℂ :=
  Matrix.of fun a b => if a = b.1 then
    cube q b.2 * seg m (ph (q a.2 (b.2 a.2))) / (scale (direction q b.2):ℂ) else 0

def edgeReadFine (x : EdgeColors m → ℂ) (c : Fin 3) (i : Alias m) : FlatMode.Edge := WithLp.toLp 2 fun μ => x ((c,μ),i)

def edgeReadTop (x : Axes → ℂ) (c : Fin 3) : FlatMode.Edge := WithLp.toLp 2 fun μ => x (c,μ)

def splitEdge (x : EuclideanSpace ℂ (slots Axes m)) (c : Fin 3) : Joint (Alias m) FlatMode.Edge FlatMode.Edge :=
  (edgeReadFine (fun i => x (.inl i)) c, edgeReadTop (fun i => x (.inr i)) c)

theorem splitEdge_norm (x : EuclideanSpace ℂ (slots Axes m)) : ‖x‖^2 = ∑ c, jointSq (splitEdge x c) := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,
    jointSq,ell_sq,splitEdge,edgeReadFine,edgeReadTop,Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-! At zero field the actual v186 projection agrees exactly with the
outer product of the weighted mean divergence. -/
def meanSymbol (q : Fin 4 → Fin m → ℝ) := ghostB (cube q) * divSymbol q

theorem flat_reduction [NeZero m] {a : Alias m} {q : Fin 4 → Fin m → ℝ}
    (hq : Frequencies a q) (R : Matrix (Fin 3) (Fin 3 × Alias m) ℂ) (D : Matrix (Fin 3 × Alias m) (EdgeColors m) ℂ)
    (hr : R * aliasChange (Fin 3) q = ghostB (cube q)) (hd : D * edgeColumns q = aliasChange (Fin 3) q * divSymbol q) :
    let W := edgeColumns q
    Wᴴ * (residualFactor R (R*D) * (R*D)) * W = (meanSymbol q)ᴴ * meanSymbol q := by
  have ht := hq.aliasChange_unitary (Fin 3)
  have hu := cube_ortho hq
  rw [← hr,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc R,ht,Matrix.mul_one] at hu
  dsimp only
  rw [residual_weight,hd,← Matrix.mul_assoc R,hr,residualFactor,Matrix.mul_assoc _ R,hu,
    Matrix.mul_one,add_sub_cancel_right]
  rfl

variable (q : Fin 4 → Fin m → ℝ) (x : EdgeColors m → ℂ) (y : Axes → ℂ) (c : Fin 3) (μ : Fin 4) (i : Alias m)

/-! Explicit action of the three-color defect and the two coupling
blocks on one color of the normalized edge coefficients. -/
theorem div_action :
    (divSymbol q *ᵥ x) (c,i) = FlatMode.div (direction q) (weight (direction q) (edgeReadFine x c)) i := by
  simp [mulVec,dotProduct,divSymbol,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,
    FlatMode.div,weight,edgeReadFine,PiLp.inner_apply,div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_action :
    (meanSymbol q *ᵥ x) c = meanDiv (direction q) (cube q) (weight (direction q) (edgeReadFine x c)) := by
  rw [meanSymbol,← mulVec_mulVec]
  simp only [meanDiv,mulVec,dotProduct,ghostB,Fintype.sum_prod_type,of_apply,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [mulVec,dotProduct,Fintype.sum_prod_type] using congrArg (cube q j * ·) (div_action q x c j)

theorem mean_adjoint (z : Fin 3 → ℂ) :
    ((meanSymbol q)ᴴ *ᵥ z) ((c,μ),i) = direction q i μ / (scale (direction q i):ℂ) * (conj (cube q i) * z c) := by
  rw [meanSymbol,conjTranspose_mul,← mulVec_mulVec]
  simp [mulVec,dotProduct,divSymbol,ghostB,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,
    apply_ite (starRingEnd ℂ)]

theorem coupling_action :
    (edgeCoarse q *ᵥ x) (c,μ) = coarse (cube q) (segmentMap q) (weight (direction q) (edgeReadFine x c)) μ := by
  let e := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin 4 => ℂ) μ
  change _ = e (∑ j, cube q j • segmentMap q j (weight (direction q) (edgeReadFine x c) j)); rw [map_sum]
  simp [mulVec,dotProduct,edgeCoarse,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,
    e,PiLp.projₗ,weight,edgeReadFine,segment_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem coupling_adjoint : ((edgeCoarse q)ᴴ *ᵥ y) ((c,μ),i) = conj (cube q i) / (scale (direction q i):ℂ) *
        LinearMap.adjoint (segmentMap q i) (edgeReadTop y c) μ := by
  simp [mulVec,dotProduct,edgeCoarse,ite_mul, apply_ite (starRingEnd ℂ),adjoint_segment,edgeReadTop]; ring
/-! Identify the normalized canonical edge saddle with the weighted
one-color inverse problem for each of the three Pauli coordinates. -/
noncomputable def edgeBare (q : Fin 4 → Fin m → ℝ) := bareDiagonal Axes (direction q) - (meanSymbol q)ᴴ * meanSymbol q

theorem fine_action : (edgeBare q *ᵥ x + (edgeCoarse q)ᴴ *ᵥ y) ((c,μ),i) =
    edgeFine (direction q) (cube q) (segmentMap q) (edgeReadFine x c) (edgeReadTop y c) i μ := by
  rw [edgeBare,sub_mulVec,← mulVec_mulVec,bareDiagonal,Pi.add_apply,Pi.sub_apply,
    Matrix.mulVec_diagonal,coupling_adjoint,mean_adjoint,mean_action]
  simp only [edgeFine,edgeAction,weight,PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,
    smul_eq_mul,weightedD,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_pos (scale_pos _),Complex.ofReal_div]
  change _ = _ * (_ * (_ * x ((c,μ),i)) - _ * _ + _ * _); ring

variable (d : ℝ)

theorem top_action : (edgeCoarse q *ᵥ x + (-(d • (1 : Matrix Axes Axes ℂ))) *ᵥ y) (c,μ) =
    edgeTop (direction q) (cube q) (segmentMap q) (fun v => d • v) (edgeReadFine x c) (edgeReadTop y c) μ := by
  rw [Pi.add_apply,coupling_action,neg_mulVec,Pi.neg_apply,Matrix.smul_mulVec,Matrix.one_mulVec, ← sub_eq_add_neg]
  rfl

noncomputable def edgeCanonical (q : Fin 4 → Fin m → ℝ) :=
  fromBlocks (edgeBare q) (edgeCoarse q)ᴴ (edgeCoarse q) (-(d • (1 : Matrix Axes Axes ℂ)))

theorem canonical_edge : Realizes (edgeCanonical d q)
      (edgeMap (direction q) (cube q) (segmentMap q) (fun v => d • v)) := by
  refine ⟨splitEdge,splitEdge_norm,fun z b => ?_⟩; apply Prod.ext
  · funext j; ext ν; change (edgeCanonical d q *ᵥ z.ofLp) (.inl ((b,ν),j)) = _
    rw [edgeCanonical,fromBlocks_mulVec]; exact fine_action q (z.ofLp ∘ Sum.inl) (z.ofLp ∘ Sum.inr) b ν j
  · ext ν; change (edgeCanonical d q *ᵥ z.ofLp) (.inr (b,ν)) = _
    rw [edgeCanonical,fromBlocks_mulVec]; exact top_action q (z.ofLp ∘ Sum.inl) (z.ofLp ∘ Sum.inr) b ν d
end

variable {L n k : ℕ}
section
variable [NeZero L] [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (Idx L n k j)]

/-! The fine cell in the flat vertex average is exactly the block at the origin.
A Pauli coordinate contributes once there and vanishes on every other block. -/

theorem vertexRow_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {ψ : TopLabel L n → Vertex L n k k → ℂ} (hw : TopWaves ψ) (p : TopLabel L n) :
    let q := gridBranch (L^k) (mom _ p)
    vertexRow hL hn (ψ p) 0 * aliasChange (Fin 3) q = ghostB (cube q) := by
  classical
  intro q; rw [cube_matrix]
  refine congrArg (fun B : Matrix (Fin 3) (Fin 3 × Alias (L^k)) ℂ => B * aliasChange (Fin 3) q) ?_
  ext i ⟨c,j⟩; let u := vertexDigits hL hn k
  have entry (t : Vertex L n k k) : cubeProduct (physical L n k) k 0 (i,0) (u ((c,j),t)) =
        if i = c ∧ t = 0 then (((L^k:ℕ):ℂ)^2)⁻¹ else 0 := by
    rw [cube_element hL]; dsimp only [Prod.fst_zero,Prod.snd_zero]; rw [Quiet.links_zero]
    change ((L:ℝ)^2)^k • pauliCoeff i
      (composedCubeAverage (unitPoint L n k) k (ofPauliCoeffs (Pi.single (u ((c,j),t)) 1)) 0) = _
    rw [flatAverage hL hn _ k le_rfl,
      IteratedSmoothingMeans.vertex_average TheStatementsProvedTogether.torus_block_partition_properties hL hn,
      average_digit hL hn,show u ((c,j),t) = (c,cellIndex hL hn k (j,t)) from rfl]
    unfold ofPauliCoeffs; rw [Finset.sum_comm,Finset.smul_sum]
    simp_rw [← Finset.sum_smul,← mul_smul]; rw [PauliCoefficients.of_sum]
    by_cases h : i = c
    case neg => simp [Pi.single_apply,h]
    by_cases ht : t = 0
    case neg => simp [Pi.single_apply,h,Ne.symm ht,ht]
    simp [Pi.single_apply,h,ht]; have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.pos.ne'
    rw [← pow_mul,mul_comm 2 k,pow_mul]; field_simp
  change (∑ t, cubeProduct (physical L n k) k 0 (i,0) (u ((c,j),t)) * ψ p t) = _; simp_rw [entry]
  by_cases h : i = c <;> simp [ghostB,h,ite_mul,hw.at_zero]
end

open Quiet
section
open Filter
open scoped Matrix.Norms.L2Operator
variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]

/-! The scaled product of all crossing steps is precisely the actual
fine-to-top coupling, multiplied by the inverse mesh. -/
def crossingProduct (L n k : ℕ) [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)] :
    ∀ j, Plane → Matrix (EdgeIdx L n k j) (EdgeIdx L n k 0) ℂ
  | 0, _ => 1
  | j+1, x => crossStep L n k j x * crossingProduct L n k j x

theorem product_jet (hL : Conventions.IsAdmissibleBlockingFactor L) {C : ℝ} (hC : 0 ≤ C) (hs : ∀ j < k, Step
    (crossStep L n k j) 4 (C * meshAt L k j)) : Jet (crossingProduct L n k k) 4 (Real.exp (2^4*(C / (L-(1:ℝ))))) := by
  apply product_uniform (ι := EdgeIdx L n k) hL.two_le hC (crossingProduct L n k) (Q := crossStep L n k)
  · exact (HelixRank.constant (1 : Matrix (EdgeIdx L n k 0) (EdgeIdx L n k 0) ℂ)).mono (HelixRank.one_le_one _)
  · intro j _; rfl
  · exact hs
open Helix.NoiseJet in
theorem crossing_eq [∀ j, Fintype (Vertex L n k j)] (P : PauliCoordinates L n k)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) : ∀ᶠ x : Plane in 𝓝 0,
    crossingProduct L n k k x = (L:ℝ)^k • (fineMap P (links L n k x.1 x.2)).map Complex.ofReal := by
  filter_upwards [propagation P hL hn hk] with x hx
  ext b c
  have he (j : ℕ) (hj : j ≤ k) : (crossingProduct L n k j x).col c = (L:ℝ)^j • propagated P x (.inl c) j := by
    induction j with
    | zero =>
      funext i; rw [pow_zero,one_smul,propagated,tangentForms,P.formCoords_base]
      simp [crossingProduct,Matrix.col_apply,Matrix.one_apply,spike,Pi.single_apply,apply_ite Complex.ofReal]
    | succ j ih =>
      change crossStep L n k j x *ᵥ (crossingProduct L n k j x).col c = _
      rw [ih (Nat.le_of_succ_le hj),Matrix.mulVec_smul,(hx (.inl c)).2 j hj,pow_succ,mul_smul]
      simp [smul_inv_smul₀ (show (L:ℝ) ≠ 0 by exact_mod_cast hL.pos.ne'),
        show L ≠ 0 from hL.pos.ne']
      rfl
  exact (congrFun (he k le_rfl) b).trans (congrArg ((L:ℝ)^k • ·) ((hx (.inl c)).1 b))
end

variable [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
local notation "U" => cellIndex hL hn k
local notation "m" => (L^k : ℕ)

/-! The physical coupling at zero probe acts by the weighted
cube and straight-segment multiplier on every alias. -/
/-- Measure the physical crossing on a single Fourier column. Each fine-edge
coordinate propagates by translation down one axis, so the geometric series
appears before the block average. -/
private theorem crossing_column
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) {q : Fin 4 → Fin m → ℝ} {ψ : Vertex L n k k → ℂ} (hψ : ψ 0 = 1)
    {j : Alias m} {φ : Vertex L n k 0 → ℂ} (hw : IsWave q j φ)
    (hr : ∀ y : Vertex L n k k, φ (y.toSublattice (levelDepth k 0)) = ψ y) (i b : Axes) :
    (∑ t, edgeCoupling hL hn P ψ 0 i (b,t) * aliasMatrix q t j) =
      if i = b then (m:ℂ)⁻¹ * cube q j * seg m (ph (q i.2 (j i.2))) else 0 := by
  let u := topEdges (n:=n) hL k; let v := fineIndex (n:=n) hL hn k
  let H := fineMap P (trivialField L n k 0)
  let X (r : Alias m × Vertex L n k k) := basisFine P (v ((b,r.1),r.2))
  let F := pauliCoeff i.1
  let path (x : Vertex L n k 0) (d : ℕ) (r : Alias m × Vertex L n k k) :=
    F (edgeFormPathSum (X r).val (forwardAxisPath x i.2 d))
  have hpath (x : Vertex L n k 0) (d : ℕ) r : path x (d+1) r = (if i = b then if x = U r then 1 else 0 else 0) +
          path (x + unitStep L n (levelDepth k 0) i.2) d r := by
    change F ((X r).val (Bond.forwardFrom x i.2) +
      edgeFormPathSum (X r).val (forwardAxisPath (x + unitStep L n _ i.2) i.2 d)) = _
    rw [map_add]; refine congrArg₂ (· + ·) ?_ rfl
    obtain ⟨⟨t,s⟩,rfl⟩ := (U).surjective x
    have h : F ((X r).val (Bond.forwardFrom (U (t,s)) i.2)) =
        ↑(fineCoords P (X r) (v ((i,t),s))) := P.formCoords_base (X r,0) (v ((i,t),s))
    rw [h,fineCoords,show P.formCoords (X r,0) = _ from fine_column P _]; obtain ⟨r,s'⟩ := r
    by_cases e : i = b <;> simp [Pi.single_apply,apply_ite Complex.ofReal,ite_and,e]
  let Z (r : Alias m × Vertex L n k k) := ψ r.2 * aliasMatrix q r.1 j
  let z := ph (q i.2 (j i.2))
  have wave (x : Vertex L n k 0) (d : ℕ) : ∑ r, path x d r * Z r =
      if i = b then ((m:ℂ)^2)⁻¹ * φ x * ∑ l ∈ Finset.range d, z^l else 0 := by
    induction d generalizing x with
    | zero => simp [path,edgeFormPathSum,bondFormSumAlong,forwardAxisPath]
    | succ d ih =>
      simp only [hpath,add_mul,Finset.sum_add_distrib]; rw [ih]
      by_cases h : i = b
      · simp only [if_pos h]; rw [Fintype.sum_prod_type]
        simp only [Z,← mul_assoc]; rw [wave_delta hL hn hw hr,hw.step,Finset.sum_range_succ']
        simp only [pow_succ,pow_zero,← Finset.sum_mul,z]; ring
      · simp [h]
  have col (r : Alias m × Vertex L n k k) :
      ↑(H (u (i,0)) (v ((b,r.1),r.2))) = (((m:ℂ)^4)⁻¹ * ∑ t, path (U (t,0)) m r : ℂ) := by
    have h := (axis_apply P (unitPoint L n k) (X r,0)).symm
    rw [show P.formCoords (X r,0) = _ from fine_column P _,mulVec_single_one] at h
    let Y := flatCrossingMap L n k (X r); have hy := P.topFormCoords_apply Y (u (i,0))
    change pauliCoeff i.1 (Y.val (Bond.forwardFrom 0 i.2)) = ↑(P.topFormCoords Y (u (i,0))) at hy
    have hcol : H.col (v ((b,r.1),r.2)) = P.topFormCoords Y := h; rw [← hcol] at hy
    refine hy.symm.trans ?_
    unfold Y; rw [crossing_spec hL hn hk (X r) 0 i.2,average_digit hL hn,map_smul,map_sum,smul_eq_mul]
  have phase t : φ (U (t,0)) = phaseProd q j (digit t) := by
    change φ (offsetSite ((0 : Vertex L n k k).toSublattice _) (digit t)) = _; rw [hw,hr,hψ,mul_one]
  rw [edgeCoupling,Prod.fst_zero,Prod.snd_zero,links_zero]
  change (∑ t, rectRow u v H ψ i (b,t) * aliasMatrix q t j) = _
  have hrow : (∑ t, rectRow u v H ψ i (b,t) * aliasMatrix q t j) =
      ∑ r : Alias m × Vertex L n k k, (H (u (i,0)) (v ((b,r.1),r.2)) : ℂ) * Z r := by
    simp only [rectRow,of_apply,Fintype.sum_prod_type,Finset.sum_mul,Z,mul_assoc]
  rw [hrow]; simp only [col,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [wave,phase]
  by_cases h : i = b
  · simp only [if_pos h,← Finset.sum_mul,← Finset.mul_sum,seg]
    have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    unfold z; rw [← cube_sum]; field_simp
  · simp [h]

theorem edgeCoarse_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k)
    {ψ : TopLabel L n → Vertex L n k k → ℂ} (hw : TopWaves ψ) (p : TopLabel L n) :
    let q := gridBranch (L^k) (mom _ p)
    weightedCoupling hL hn P (ψ p) q 0 = edgeCoarse q := by
  intro q; rw [weightedCoupling,edgeColumns,Matrix.mul_smul,← Matrix.mul_assoc]; ext i ⟨b,j⟩
  obtain ⟨_,hφ,hr⟩ := hw.aliases hL hn p
  have he : (edgeCoupling hL hn P (ψ p) 0 * aliasChange Axes q) i (b,j) =
      if i = b then ((L^k:ℕ):ℂ)⁻¹ * cube q j * seg (L^k) (ph (q i.2 (j i.2))) else 0 := by
    rw [← crossing_column hL hn hk P (hw.at_zero p) (hφ j) (hr j) i b,Matrix.mul_apply]
    obtain ⟨c,ν⟩ := b
    simp [Fintype.sum_prod_type,aliasChange,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]; rfl
  have h : ((L^k:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (L^k)
  rw [Matrix.smul_apply,Matrix.mul_diagonal,he,Complex.real_smul,Complex.ofReal_natCast]
  by_cases hb : i = b
  · simp only [if_pos hb,edgeCoarse,of_apply]; field_simp
  · simp [hb,edgeCoarse]
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Kronecker ComplexConjugate
open Matrix Filter Topology HelixRank FlatMode Tower RankTransport Helix.Uniform
variable {L n k m : ℕ} [NeZero L]

/-! Explicit weighted variables for the actual physical edge matrix.
The complete first-row criterion follows for this family. -/
theorem edgeChange_unit [NeZero m] {q : Fin 4 → Fin m → ℝ} {a : Alias m}
    (hq : Frequencies a q) : IsUnit (edgeChange q) := by
  rw [isUnit_iff_isUnit_det,edgeChange,det_fromBlocks_zero₂₁,det_one,mul_one,
    edgeColumns_eq,← Complex.coe_smul,det_smul,Complex.ofReal_natCast,det_conjTranspose]
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ h))
    (isUnit_star.mpr ((isUnit_iff_isUnit_det _).mp (cellWeight_unit hq)))

variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]

noncomputable def weightedEdge (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (a : ℝ) (p : TopLabel L n) (x : Plane) :
    Matrix (slots Axes (L^k)) (slots Axes (L^k)) ℂ :=
  let W := edgeChange (gridBranch (L^k) (mom _ p))
  let ψ := (top_system hL hn k).choose
  Wᴴ * blockRow (edgeIndex hL hn k) (ψ p) (realEdge P a x) * W

theorem weightedEdge_rows (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) (a : ℝ) : Splits (realEdge P a) (weightedEdge hL hn P a) := by
  let W (p : TopLabel L n) := edgeChange (gridBranch (L^k) (mom _ p))
  refine (top_system hL hn k).choose_spec.split hL hn (A:=realEdge P a) (u:=edgeIndex hL hn k)
    ((edge_periodic hL hn hk).mono (fun _ h => h P a)) (fun p => (W p)ᴴ) W (fun p => ?_)
  obtain ⟨b,hq⟩ := (grid_frequencies hL k p).1
  have hu : IsUnit (W p) := edgeChange_unit hq; exact ⟨(Matrix.isUnit_conjTranspose _).mpr hu,hu⟩

open scoped Matrix.Norms.L2Operator
namespace Modal
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Keep the two normalization losses separate. Their product costs two
inverse meshes in both sectors, independently of the normalized inverse. -/
theorem raw_inverse (S M T : Matrix I I ℂ) (hs : IsUnit S) {A B C : ℝ} (hS : ‖S‖ ≤ A) (hT : ‖T‖ ≤ B)
    (h : IsUnit (S * M * T).det ∧ ‖(S * M * T)⁻¹‖ ≤ C) : IsUnit M ∧ ‖M⁻¹‖ ≤ B*C*A := by
  have hr : M * (T * (S * M * T)⁻¹ * S) = 1 := by
    apply hs.mul_left_cancel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv _ h.1, one_mul,mul_one]
  refine ⟨IsUnit.of_mul_eq_one _ hr,?_⟩; rw [Matrix.inv_eq_right_inv hr]
  have hb := (norm_nonneg _).trans hT
  exact (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul hT h.2 (norm_nonneg _) hb)) hS (norm_nonneg _) (mul_nonneg hb ((norm_nonneg _).trans h.2)))

theorem bordered {J : Type} [Fintype J] [DecidableEq J] {A : Matrix I I ℂ} {C : ℝ} (ha : ‖A‖ ≤ C) :
    ‖fromBlocks A 0 0 (1 : Matrix J J ℂ)‖ ≤ C+3 := by
  have h := ((((constant A).mono ha).cols (zeroJet ℝ I J 0)).rows ((zeroJet ℝ J I 0).cols (oneJet ℝ J 0))).base
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks]
  exact h.trans_eq (by unfold joinPrice;ring)
end Modal

/-! The weighted physical edge row has bounded fourth jets in the two
rank-three factors, uniformly across all allowed momenta and depths. -/
theorem weightedEdge_parts (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ C : ℝ, ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)]
      [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
      [∀ j, DecidableEq (Idx L n k j)], ∀ hn : 0 < n, 1 ≤ k → ∀ (P : PauliCoordinates L n k) (p : TopLabel L n),
      let ψ := (top_system hL hn k).choose p
      let q := gridBranch (L^k) (mom _ p)
      ∃ (X : Plane → Matrix (EdgeColors (L^k)) (Fin 3) ℂ) (Y : Plane → Matrix (Fin 3) (EdgeColors (L^k)) ℂ),
        Jet X 4 C ∧ Jet Y 4 C ∧ ∀ᶠ x in 𝓝 (0:Plane), ∀ a : ℝ,
          let M := weightedCoupling hL hn P ψ q x
          weightedEdge hL hn P a p x = fromBlocks (weightedStencil hL hn ψ q x - X x * Y x)
              Mᴴ M (-edgeCovariance hL P ψ a x) := by
  obtain ⟨M,hM⟩ := vertex_uniform hL
  obtain ⟨C,hC⟩ := weightedDiv_uniform hL
  let N := 2^4*M*C; refine ⟨max (N+N+2^4*(2^4*N*M)*M) N,?_⟩
  intro n k _ _ _ _ _ hn hk P p ψ q; have hw := (top_system hL hn k).choose_spec
  let R := vertexRow hL hn ψ; let D := divRow hL hn P ψ
  let Y (x) := R x * (D x * edgeColumns q)
  have hr := hM hn hk hw p; have hy : Jet Y 4 N := hr.matMul (hC hn hk P hw p)
  refine ⟨fun x => residualFactor (R x) (Y x),Y,
    (residual_jet hr hy).mono (le_max_left ..),hy.mono (le_max_right ..),?_⟩
  unfold weightedEdge
  dsimp only
  filter_upwards [physical_cell hL hn hk] with x hx a
  rw [hx P a hw p]; apply weighted_blocks; exact residual_weight (R x) (D x) (edgeColumns q)
end YangMills.Construction.RunningCouplingSlope.Helix
end
