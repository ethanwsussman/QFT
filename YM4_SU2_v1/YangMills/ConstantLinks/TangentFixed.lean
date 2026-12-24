import YangMills.ConstantLinks.WilsonMass

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Matrix.Norms.L2Operator
section
open Matrix
variable {I J : Type} [Fintype I] [Fintype J] {C : ℝ}

/-- A single application of the complex inverse bounds the two real unknowns
by the force and the constraint, even for an indefinite saddle. -/
theorem saddle_estimate [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (T : Matrix J I ℝ)
    (hs : IsUnit (realLift (fromBlocks A Tᵀ T 0)))
    (hi : ‖(realLift (fromBlocks A Tᵀ T 0))⁻¹‖ ≤ C) (x : I → ℝ) (p : J → ℝ) :
    let y := A *ᵥ x - Tᵀ *ᵥ p
    x ⬝ᵥ x + p ⬝ᵥ p ≤ C^2 * (y ⬝ᵥ y + T *ᵥ x ⬝ᵥ T *ᵥ x) := by
  let S := fromBlocks A Tᵀ T 0
  let v := Sum.elim x (-p); let M := realLift S
  let u := WithLp.toLp 2 (fun i => (v i : ℂ))
  have he : M⁻¹ *ᵥ (M *ᵥ u.ofLp) = u.ofLp := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs),Matrix.one_mulVec]
  have h := (M⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 (M *ᵥ u.ofLp))).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hv : M *ᵥ u.ofLp = fun i => ((S *ᵥ v) i : ℂ) := by ext i : 1; simp [M,realLift,u,mulVec,dotProduct]
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2, he,hv] at h₂
  simpa [v,u,S,fromBlocks_mulVec,Matrix.mulVec_neg,sub_eq_add_neg,dotProduct,Fintype.sum_sum_type,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq] using h₂
end

open Tower
variable {L n k : ℕ}
section
open Matrix Filter Topology HelixRank FlatMode
open RankTransport Helix.Uniform
variable [NeZero L] {a : ℝ}

theorem TopWaves.normalized {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    (Modal.basis (topIndex L n k) ψ)ᴴ * Modal.basis (topIndex L n k) ψ = 1 := Modal.normalized (h.gram hL hn)

/-- The ghost bound is independent of the coupling and the noise. -/
theorem ghost_inverse_uniform (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n : ℕ, 0 < n → ∀ [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k),
      IsUnit (realGhost P 0) ∧ ‖(realGhost P 0)⁻¹‖ ≤ G := by
  let G := ((L^k:ℕ):ℝ)^2 * 4 * ghostPrice * 4
  have hp : 0 ≤ G := by unfold G ghostPrice; positivity
  refine ⟨G,hp,?_⟩; intro n hn _ _ _ _ P
  let _ : ∀ j, DecidableEq (Idx L n k j) := fun _ => Classical.typeDecidableEq _
  let ψ := (top_system hL hn k).choose; have hψ : TopWaves ψ := (top_system hL hn k).choose_spec
  refine Modal.transfer (ghostIndex hL hn k) (topIndex L n k) ψ (hψ.multiplicative hL hn)
    (hψ.conj_neg hL hn) (hψ.normalized hL hn) (realGhost P 0) (ghost_periodic hL hn hk P |>.self_of_nhds) hp ?_
  intro p; let q := gridBranch (L^k) (mom _ p)
  obtain ⟨i,hq⟩ := (grid_frequencies hL k p).1
  have hS : ‖forceWeight q‖ ≤ 4 := (Modal.bordered (cellWeight_bound (Fin 3) hq)).trans_eq (by norm_num)
  refine Modal.raw_inverse (forceWeight q) _ (((L^k:ℕ):ℂ)^2 • (forceWeight q)ᴴ) (forceWeight_unit hq) hS ?_ ?_
  · rw [norm_smul,norm_pow,Complex.norm_natCast,Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  rw [← (weightedGhost_row hL hn hk P p).self_of_nhds]
  exact (weightedGhost_realizes (k:=k) hL hn p).inverse (ghost_invertible _ (mom_box p)) le_rfl

/-- Transfer the Fourier inverse bound, then restore the noise by Schur elimination. -/
theorem full_inverse (ha : 0 < a) [WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k),
      IsUnit (fullFlat P a) ∧ ‖(fullFlat P a)⁻¹‖ ≤ C := by
  let D := ((L^k:ℕ):ℝ) + 3
  have hp : 0 ≤ D * edgePrice a * D := by unfold D edgePrice; positivity
  refine ⟨Schur.cost a (D * edgePrice a * D),by unfold Schur.cost; positivity,?_⟩
  intro n hn _ _ _ _ P; let _ : ∀ j, DecidableEq (Idx L n k j) := fun _ => Classical.typeDecidableEq _
  let ψ := (top_system hL hn k).choose; have hψ : TopWaves ψ := (top_system hL hn k).choose_spec
  have edge : IsUnit (realEdge P a 0) ∧ ‖(realEdge P a 0)⁻¹‖ ≤ D * edgePrice a * D := by
    refine Modal.transfer (edgeIndex hL hn k) (topIndex L n k) ψ (hψ.multiplicative hL hn)
      (hψ.conj_neg hL hn) (hψ.normalized hL hn) (realEdge P a 0) (edge_periodic hL hn hk |>.self_of_nhds P a) hp ?_
    intro p; let W := edgeChange (gridBranch (L^k) (mom _ p))
    obtain ⟨i,hq⟩ := (grid_frequencies hL k p).1; have hW : ‖W‖ ≤ D := Modal.bordered (edgeColumns_bound hq)
    exact Modal.raw_inverse Wᴴ _ W ((Matrix.isUnit_conjTranspose W).mpr (edgeChange_unit hq))
      ((l2_opNorm_conjTranspose W).le.trans hW) hW (weightedEdge_inverse hL hn hk P ha p)
  exact full_of_reduced P ha hL hn hk edge.1 edge.2

open PeriodicLattice Pauli

/-! The ghost splitting, for every permitted Pauli basis
and every positive volume, with one threshold on the uniform jet bound. -/
def GhostHalf [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)]
    [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]
    (P : PauliCoordinates L n k) (C : ℝ) : Prop := ∃ g : TopLabel L n → Ghost C, Splits (realGhost P) (fun p =>
    (g p).saddle) ∧ ∀ p : TopLabel L n, Splits (g p).d.bare (ghostFiber (L^k/2) (centralMass (L^k)) (mom _ p))

theorem ghost_half (hL : Conventions.IsAdmissibleBlockingFactor L) : ∃ M : ℝ, ∀ C : ℝ, M ≤ C → ∀ {n k : ℕ},
    ∀ hn : 0 < n, 1 ≤ k → ∀ [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (Tower.Edge L n k j)] [∀ j, DecidableEq (Idx L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k), GhostHalf P C := by
  obtain ⟨M,hM⟩ := stencil_uniform hL (fun c : Fin 3 => (c, (2 : Fin 4)))
  obtain ⟨N,hN⟩ := vertex_uniform hL; refine ⟨max 2 (max ghostPrice (max M (2^4*N))),?_⟩
  intro C hc n k hn hk _ _ _ _ _ _ P; let G := weightedGhost hL hn (k:=k)
  simp only [max_le_iff] at hc; obtain ⟨h2,hg,hM',hN'⟩ := hc
  have hB (p) : Jet (fun x => (G p x).toBlocks₁₂) 4 C ∧ Jet (fun x => (G p x).toBlocks₂₁) 4 C := by
    obtain ⟨a,hq⟩ := (grid_frequencies hL k p).1
    have hV := hN hn hk (top_system hL hn k).choose_spec p
    have hw := (HelixRank.constant (E:=Plane) (n:=4) _).mono (cellWeight_bound (Fin 3) hq)
    have ha := hw.matMul hV.adjoint
    have hb := hV.matMul hw.adjoint; rw [mul_one] at ha hb; exact ⟨ha.mono hN',hb.mono hN'⟩
  have h0 (p : TopLabel L n) : (G p 0).toBlocks₁₁ = bareDiagonal (Fin 3) (direction (gridBranch (L^k) (mom _ p))) := by
    unfold G; rw [weightedGhost_zero hL hn]; rfl
  let g (p : TopLabel L n) := diagonalFine (m:=L^k) hL.1.pow (mom _ p) (mom_box p) h2 (fun x => (G p x).toBlocks₁₁)
    (fun x => (G p x).toBlocks₁₂) (fun x => (G p x).toBlocks₂₁) ((hM hn p).mono hM') (hB p).1 (hB p).2 (h0 p)
  refine ⟨fun p => makeGhost (L^k/2) (mom_box p) (g p) (weightedGhost_realizes hL hn p) hg,?_,?_⟩
  · refine (weightedGhost_rows hL hn hk P).congr fun p => ?_
    filter_upwards with x
    simp only [Correction.saddle,makeGhost,neg_zero]; erw [Matrix.zero_mul,sub_zero]; rfl
  · intro p
    refine weighted_split (Nat.two_mul_div_two_add_one_of_odd hL.1.pow).symm (mom_box p) reverseColor
      (fun x => (G p x).toBlocks₁₁) (fun μ q θ φ => Pauli.ghostAt q θ φ μ) ghost_mass ?_
    intro q h x a b t i
    simp only [G,weightedGhost,Matrix.toBlocks_fromBlocks₁₁,Matrix.submatrix_apply]
    simpa only [mesh_inverse] using! weighted_entries hL hn p x (a,2) (b,2) t i
end

open Matrices TheStatementsProvedTogether

/-- The complex Fourier inverse also certifies nonsingularity of the real
ghost operator. Its action is independent of the positive coupling. -/
theorem flat_ghost (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) : LinearMap.det (ghostBlockOperator (unitPoint L n k)) ≠ 0 := by
  classical
  let : NeZero L := ⟨hL.pos.ne'⟩
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, DecidableEq (PositiveEdge L n k j) := fun _ => Classical.typeDecidableEq _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k:=k) hL hn
  obtain ⟨_,_,hi⟩ := ghost_inverse_uniform hL hk
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (hi n hn P).1).ne_zero
  rw [realGhost,realLift,← RingHom.map_det,Quiet.ghostReal_det] at hd
  simp only [Prod.fst_zero,Prod.snd_zero,Quiet.links_zero] at hd
  exact fun he => hd ((congrArg Complex.ofRealHom he).trans (map_zero Complex.ofRealHom))

def fluxSlice (X : edgeFormSpace L n k 0) : Prop := gaugeSliceResidual (unitPoint L n k).fine X = 0

/-! The two equations of the zero-field ghost block are precisely the
equations for moving a variation into the flux slice. Restoring the
physical drift leaves the gauge generator identically zero on the top. -/
theorem fix_flux (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) (v : LevelForms L n k) :
    ∃ (w : topVanishingGauges L n k) (u : LevelForms L n k), fluxSlice u.1 ∧
      v + gaugeOrbitMap (unitPoint L n k) w.1 = u + correction u := by
  let X := unitPoint L n k
  have hm := unit_maps hL hk hn
  let D := covDiffLinear L n k X.fine
  let Dt := covDiffRealTranspose L n k X.fine
  let Rt := composedTranspose X
  have := (vertex_functions_euclidean L n k 0 hL hn (Nat.zero_le k)).1
  have := (vertex_functions_euclidean L n k k hL hn le_rfl).1
  have hs : Function.Surjective (ghostBlockOperator X) := ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (flat_ghost hL hk hn)))).2
  obtain ⟨⟨l,g⟩,he⟩ := hs (-Dt v.1,-chainDriftMap X v)
  have hh : Dt (D l) + Rt g = -Dt v.1 := congrArg Prod.fst he
  have hz : Dt (v.1 + D l) = Rt (-g) := by
    rw [map_add,map_neg]; rw [eq_neg_iff_add_eq_zero] at hh ⊢
    rw [add_assoc,add_comm]; exact hh
  have hl : composedCubeAverageLinear X l = -chainDriftMap X v := congrArg Prod.snd he
  have hs : fluxSlice (v + gaugeOrbitMap X l).1 := by
    have hr : (L:ℝ)^(4*k) ≠ 0 := by have := hL.pos; positivity
    rw [Prod.fst_add,hm.orbit_fst,fluxSlice,gaugeSliceResidual]
    change Dt (v.1 + D l) - (L:ℝ)^(4*k) • Rt (composedCubeAverageLinear X (Dt (v.1 + D l))) = 0
    rw [hz,hm.iterAverage_transpose,map_smul,smul_inv_smul₀ hr,sub_self]
  let u := v + gaugeOrbitMap X l
  let w := l + extendFromTopLinear L n k (chainDriftMap X u)
  have hz : restrictToTopLinear L n k w = 0 := by
    rw [composedCubeAverageLinear,LinearMap.add_apply,LinearMap.comp_apply] at hl
    unfold w u; rw [map_add,hm.restrict_extend,map_add,← add_assoc,add_right_comm, hl,neg_add_cancel]
  refine ⟨⟨w,hz⟩,u,hs,?_⟩; change v + gaugeOrbitMap X (l + _) = (v + gaugeOrbitMap X l) + correction u
  rw [map_add,← add_assoc]; rfl


section
open Matrix Quiet GaugeChangeHessian FibreActionProof CompactPointChain Quiet.Orbit
variable {a : ℝ}
local notation "X" => unitPoint L n k
/-- Recover the mixed variation at any compact background from its diagonal values. -/
theorem chain_polarization [NeZero L] {Y : ChainPoint L n k} (hY : IsCompactValued Y) (a : ℝ) (u v : LevelForms L n k) :
    let H := RunningCouplingSlope.leftSecondDeriv (chainAction a) Y
    H (u+v) (u+v) = H u u + H v v + 2 * H u v := by
  have hc : ContDiffAt ℝ 2 (pullChart (chainActionCoords a) (toCoordinates Y)) 0 :=
    contDiffAt_pullChart (contDiffAt_chainAction_coords hY a)
  have hs := hc.isSymmSndFDerivAt (by norm_num) (toAlgebraValues v) (toAlgebraValues u)
  simp only [leftSecondDeriv_eq_hessian hY,map_add,add_apply,hs]; ring

variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)
local notation "U" => links L n k 0 0
local notation "A" => fromBlocks (fineMatrix P U) 0 0 (diagonal (weight a U))
local notation "T" => mixedMap P U

/-- On the flux slice the gauge penalty vanishes in the mixed variation.
Both physical arguments may be shifted by independent gauge directions. -/
private theorem action_pair (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    {u : LevelForms L n k} (hu : fluxSlice u.1) (l : vertexFunctionSpace L n k 0) (ξ : LevelForms L n k) :
    P.formCoords ξ ⬝ᵥ A *ᵥ P.formCoords u = flatH a (u + gaugeOrbitMap X l) (ξ + correction ξ) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨hs,he,_⟩ := flat_pair hL hn a P
  let v := u + gaugeOrbitMap X l; let w := ξ + correction ξ
  have hd (z : LevelForms L n k) : P.formCoords z ⬝ᵥ A *ᵥ P.formCoords z =
        flatH a z z + traceFinsumNorm (gaugeSliceResidual (unitPoint L n k).fine z.1).val ^ 2 := by
    rw [he,gaugedRightValue,gaugedFormValue_zero, links_zero]; rfl
  have hp := hd (u+ξ)
  have hsym : P.formCoords u ⬝ᵥ A *ᵥ P.formCoords ξ = P.formCoords ξ ⬝ᵥ A *ᵥ P.formCoords u := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  unfold fluxSlice at hu
  rw [map_add,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hsym,hd,hd,
    Prod.fst_add,residual_add,hu,zero_add,Submodule.coe_zero,traceFinsumNorm,
    TrivialFieldGauge.traceFinsumPairing_zero_left,Complex.zero_re,Real.sqrt_zero,
    zero_pow (by decide : 2 ≠ 0)] at hp
  have h : flatH a (v+w) (v+w) = flatH a v v + flatH a w w + 2 * flatH a v w :=
    chain_polarization (unit_compact hL hn k) a v w
  dsimp only [v,w] at h
  unfold correction at h ⊢
  rw [gauge_energy hL hk hn u l, gauge_energy hL hk hn ξ, add_add_add_comm, ← map_add, gauge_energy hL hk hn] at h
  linarith only [hp,h]

theorem flat_force_sq (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) {r B : ℝ}
    (hb : 0 ≤ B) (hB : ∀ z : LevelForms L n k,
      levelPairing (formValues (z+correction z)) (formValues (z+correction z)) ≤
        B * levelPairing (formValues z) (formValues z))
    {u : LevelForms L n k} (hu : fluxSlice u.1)
    {v : LevelForms L n k} {l : vertexFunctionSpace L n k 0} (hv : v = u + gaugeOrbitMap X l)
    {p : edgeFormSpace L n k k} (hf : ∀ ξ, |linearForce a X v p ξ| ≤ r * Wilson.weight ξ.1.val) :
    let y := A *ᵥ P.formCoords u - Tᵀ *ᵥ P.topFormCoords p
    y ⬝ᵥ y ≤ faceLoss L k * B * (boundaryCount L n k * r^2) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  intro y; obtain ⟨ξ,hξ⟩ := P.formCoords.surjective y
  have he : linearForce a X v p (ξ+correction ξ) = y ⬝ᵥ y := by
    conv_rhs => lhs; rw [← hξ]
    unfold y
    rw [dotProduct_sub,action_pair P hL hk hn hu l,dotProduct_mulVec _ Tᵀ, vecMul_transpose,dotProduct_comm _
      (P.topFormCoords p),linearForce,hv, correct_top hL hk hn,P.topFormCoords_pairing]
    change _ - _ = _ - P.topFormCoords p ⬝ᵥ axisMap P (quietPoint U) *ᵥ P.formCoords ξ
    rw [← axis_apply,links_zero]; rfl
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf (ξ+correction ξ)) 2; rw [he,sq_abs,mul_pow] at h
  have hF : 0 ≤ faceLoss L k := by unfold faceLoss; positivity
  have hN := boundaryCount_pos L n k
  have hm := (sub_nonneg.mp (noise_mass_nonneg (ξ+correction ξ))).trans (hB ξ)
  rw [P.formCoords_pairing,hξ] at hm
  have hh := (weight_sq hL hn (ξ+correction ξ)).trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hF hN.le))
  by_contra! hlt; apply hlt.not_ge
  apply le_of_mul_le_mul_right _ (lt_of_le_of_lt (by positivity) hlt); rw [← sq]
  exact h.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg r)).trans_eq (by unfold dotProduct; ring))
end
open Finset PeriodicLattice Helix.Uniform
variable {j : ℕ}
local notation "T" => Vertex L n k k
local notation "V" => Vertex L n k j
local notation "M" => ComplexMatrix2

namespace Drift
local notation "B" => Edge L n k j

/-! Translation by a top vertex acts by permutation at every level. -/
def moveBond (x : V) (b : B) : B :=
  ⟨b.source + x,b.target + x,by simpa only [add_sub_add_right_eq_sub] using b.isNeighbour⟩

def translate (X : edgeFormSpace L n k j) (x : V) : edgeFormSpace L n k j := ⟨fun b => X.val (moveBond x b),
    fun b hb => X.2.1 _ (by simpa only [Bond.IsPositivelyOriented,moveBond,
      add_sub_add_right_eq_sub] using hb),fun b => X.2.2 (moveBond x b)⟩
end Drift

namespace CellMove

def step (y : T) (j : ℕ) : Vertex L n k j := y.toSublattice (levelDepth k j)

theorem step_val (hL : 0 < L) (hj : j ≤ k) (y : T) : (step y j).val = y.val :=
  YangMills.SharedProofs.coe_toSublattice hL (by unfold levelDepth;omega) _

def pull (y : T) (f : edgeFormSpace L n k j) := Drift.translate f (step y j)

def transport (y : T) (u : LevelForms L n k) : LevelForms L n k := (pull y u.1,fun i => pull y (u.2 i))

theorem slide (hL : 0 < L) (hj : j ≤ k) (y : T) (f : edgeFormSpace L n k j) : Slide y.val (pull y f).val f.val := by
  intro x z h μ
  have he : z = x + step y j := by
    apply Subtype.ext; rw [AddSubgroup.coe_add,step_val hL hj]; exact sub_eq_iff_eq_add'.mp h
  exact congrArg f.val (Bond.ext he.symm (by simp only [Drift.moveBond,Bond.forwardFrom,he];abel))

theorem moves (hL : 0 < L) (y : T) (u : LevelForms L n k) : MovesForms y.val (transport y u) u :=
  ⟨slide hL (Nat.zero_le k) y u.1,fun i => slide hL i.isLt y (u.2 i)⟩

theorem pushes (hL : 0 < L) (y : T) (u : LevelForms L n k) : MovesForms y.val u (transport (-y) u) := by
  have h := moves hL (-y) u
  exact ⟨fun x z e μ => (h.1 z x (by rw [←neg_sub,e];rfl) μ).symm,
    fun i x z e μ => (h.2 i z x (by rw [←neg_sub,e];rfl) μ).symm⟩

theorem along (hL : 0 < L) (hj : j ≤ k) (y : T) (x : V) : (x + step y j).val - x.val = y.val := by simp [step_val hL hj]

theorem edge_sum {A : Type} [AddCommMonoid A] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hj : j ≤ k) (y : T) (f g : PositiveEdge L n k j → A) (h : ∀ x z : V, z.val - x.val = y.val → ∀ μ,
    f (axisIndex hL hj (μ,x)) = g (axisIndex hL hj (μ,z))) : ∑ᶠ c, f c = ∑ᶠ c, g c := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype V := Fintype.ofFinite _
  let e := axisIndex (n:=n) hL hj
  let : Fintype (PositiveEdge L n k j) := Fintype.ofEquiv _ e
  simp only [finsum_eq_sum_of_fintype,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_; rw [← Equiv.sum_comp (Equiv.addRight (step y j)) (fun z => g (e (μ,z)))]
  exact sum_congr rfl fun x _ => h x _ (along hL.pos hj y x) μ

theorem pairing (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) {y : T} {u v u' v' : Edge L n k j → M}
    (h : Slide y.val u v) (h' : Slide y.val u' v') : edgeFormPairing u u' = edgeFormPairing v v' := by
  refine edge_sum hL hj y (fun c => ComplexMatrix2.halfTrace (u c.1 * u' c.1))
    (fun c => ComplexMatrix2.halfTrace (v c.1 * v' c.1)) ?_
  exact fun x z he μ => congrArg ComplexMatrix2.halfTrace (congrArg₂ (· * ·) (h x z he μ) (h' x z he μ))
open Quiet.Orbit

/-! The fixed space for translations of the top lattice. -/
def periodic : Submodule ℝ (FullForms L n k) where
  carrier := {x | ∀ r : Vertex L n k k, transport r x.1 = x.1 ∧ pull r x.2 = x.2}
  zero_mem' := fun _ => ⟨rfl,rfl⟩
  add_mem' := by
    exact @fun x y hx hy r => ⟨congrArg₂ (· + ·) (hx r).1 (hy r).1,congrArg₂ (· + ·) (hx r).2 (hy r).2⟩
  smul_mem' := by exact @fun c x hx r => ⟨congrArg (c • ·) (hx r).1,congrArg (c • ·) (hx r).2⟩
end CellMove
end YangMills.Construction.RunningCouplingSlope.Helix
end
