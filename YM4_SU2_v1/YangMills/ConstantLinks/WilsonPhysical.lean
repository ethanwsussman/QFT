import YangMills.ConstantLinks.RankTubeMean

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Tower PeriodicLattice Matrices
variable {L n k : ℕ}

section
open Quiet Pauli

def Realized (U : Field L n k) : Prop := ∀ z : vertexFunctionSpace L n k 0,
    (iterAverageLinear L n k U z).val = composedCubeAverage (quietPoint U) k z.val

variable {j : ℕ} {d : FourTorus L n}
variable {U V X Y : Edge L n k j → ComplexMatrix2}

theorem moves_extension (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    {A B : PositiveEdge L n k j → ComplexMatrix2} (h : ∀ x y : Vertex L n k j, y.val-x.val = d → ∀ μ,
    A ⟨Bond.forwardFrom x μ,TrivialFieldSmoothingStep.forwardFrom_pos _ _⟩ =
    B ⟨Bond.forwardFrom y μ,TrivialFieldSmoothingStep.forwardFrom_pos _ _⟩) :
    Moves d (fieldOfPositiveValues A) (fieldOfPositiveValues B) := by
  refine ⟨@fun x y he μ => ?_, @fun x y he μ => ?_⟩
  · simp only [fieldOfPositiveValues,dif_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _),h x y he μ]
  · rw [ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ (backward_neg hL hn hj x μ),
      ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ (backward_neg hL hn hj y μ)]
    simpa only [AxialReversal.opposite_backwardFrom] using
      congrArg Inv.inv (h (x - unitStep L n _ μ) (y - unitStep L n _ μ) (by simp [he]) μ)

theorem Slide.exp (h : Slide d X Y) (hu : Moves d U U) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j ≤ k) (t : ℂ) : Moves d (expTwist (t • X) U) (expTwist (t • Y) U) := by
  rw [← RealLinearMaps.fieldOfPositiveValues_exp_mul,← RealLinearMaps.fieldOfPositiveValues_exp_mul]
  refine moves_extension hL hn hj fun x y he μ => ?_
  simp only [Pi.smul_apply,h x y he μ,hu.pos x y he μ]
end

section
local notation "M" => ComplexMatrix2
variable {j : ℕ} {d : FourTorus L n} {U V X Y : Edge L n k j → M}
section
variable {a b : Vertex L n k (j+1)}

/-! Translation commutes with the complex contour drift and the
normalized arithmetic mean. -/
theorem Slide.drift (h : Slide d X Y) (hu : Moves d U U) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) (hab : b.val-a.val=d) : contourLogDrift U X a = contourLogDrift U Y b := by
  rw [contourLogDrift,contourLogDrift,Tube.offset_sum hL hn hj,Tube.offset_sum hL hn hj]
  refine congrArg (fun m : M => inverseFourthPowerWeight L • m) (finsum_mem_congr rfl fun z hz => ?_)
  have hh (t : ℂ) := (h.exp hu hL hn hj.le t).contour hL hn hj hab hz
  simp only [logDirectionalDeriv,hu.contour hL hn hj hab hz,hh]
theorem Moves.normalized (h : Moves d U V) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) : Slide d (normalizedMean U) (normalizedMean V) := by
  intro x y he μ
  rw [normalizedMean,normalizedMean,meanRadius,meanRadius, (h.paired hL.pos he).mean hL hn hj x y μ]
end


/-! Translation passes through the full real tangent and gauge drift
recursions before the projection onto the final constraint. -/
theorem Slide.left (h : Slide d X Y) (hu : Moves d U U) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) : Slide d (holLeftDifferential normalizedMean U X) (holLeftDifferential normalizedMean U Y) := by
  intro x y he μ; have hm := hu.normalized hL hn hj x y he μ
  have hc (t : ℂ) := (h.exp hu hL hn hj.le t).normalized hL hn hj x y he μ
  rw [holLeftDifferential,holLeftDifferential,extendOddly,extendOddly,
    if_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _), if_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _)]
  simp only [logDirectionalDeriv,hc,hm]

def MovesForms (d : FourTorus L n) (ξ η : LevelForms L n k) : Prop :=
  Slide d ξ.1.val η.1.val ∧ ∀ i : Fin k, Slide d (ξ.2 i).val (η.2 i).val

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
include hL hn
theorem MovesForms.tangent (x y : ℝ) {ξ η : LevelForms L n k} (h : MovesForms d ξ η) (hj : j ≤ k) :
    let W := quietPoint (links L n k x y)
    Slide d (tangentTransport W ξ j) (tangentTransport W η j) := by
  induction j with
  | zero => exact h.1
  | succ i ih =>
    have hi : i < k := hj; have hh := Slide.left (ih hi.le) (quiet_motion hL hn x y hi.le d) hL hn hi
    intro W a b hab μ; have ha := TrivialFieldSmoothingStep.forwardFrom_pos a μ
    have hb := TrivialFieldSmoothingStep.forwardFrom_pos b μ
    rw [tangentTransport,tangentTransport,dif_pos hi,dif_pos hi,extendOddly,extendOddly,
      if_pos ha,if_pos hb,dif_pos ha,dif_pos hb]
    unfold W; rw [hh a b hab μ,h.2 ⟨i,hi⟩ a b hab μ]; rfl

theorem MovesForms.drift (x y : ℝ) {ξ η : LevelForms L n k} (h : MovesForms d ξ η) (hj : j ≤ k) :
    let W := quietPoint (links L n k x y)
    ∀ a b : Vertex L n k j, b.val-a.val=d → chainDrift W ξ j a = chainDrift W η j b := by
  induction j with
  | zero => intros; rfl
  | succ i ih =>
    have hi : i < k := hj
    intro W a b hab
    have hu := quiet_motion hL hn x y hi.le d; have ht := h.tangent hL hn x y hi.le
    rw [chainDrift,chainDrift,Pi.add_apply,Pi.add_apply]
    exact congrArg₂ (· + ·) (hu.average hL hn hi hab (ih hi.le)) (Slide.drift ht hu hL hn hi hab)

theorem MovesForms.shifted (x y : ℝ) {ξ η : LevelForms L n k} (h : MovesForms d ξ η) :
    let W := quietPoint (links L n k x y)
    Slide d (shiftedGaugeValues W ξ) (shiftedGaugeValues W η) := by
  intro W a b hab μ; have ht := h.tangent hL hn x y le_rfl a b hab μ
  have hd := h.drift hL hn x y le_rfl; have hu := quiet_motion (k:=k) hL hn x y le_rfl d
  let c := Bond.forwardFrom a μ; let f := Bond.forwardFrom b μ
  have he : f.target.val - c.target.val = d := by simp [f,c,Bond.forwardFrom,hab]
  change shiftedGaugeValues W ξ c = shiftedGaugeValues W η f
  rw [shiftedGaugeValues,shiftedGaugeValues,Pi.add_apply,Pi.add_apply, covDiff,covDiff,extendOddly,extendOddly,if_pos
    (TrivialFieldSmoothingStep.forwardFrom_pos a μ), if_pos (TrivialFieldSmoothingStep.forwardFrom_pos b μ)]
  unfold W c f; rw [ht,hu.pos a b hab μ,hd _ _ he,hd c.source f.source hab]
end

open Quiet
section
open Matrix Pauli

/-! Polarization of the full physical fine Hessian, prior to the rank-three
projection. The result has no reality side condition or leftover real part. -/
theorem plus_spin (b c : edgeFormSpace L n k 0) : generator ∘ (spinField b + spinField c) = (b+c).val := by
  rw [Submodule.coe_add,spin_exact b,spin_exact c]; funext i
  simp only [Function.comp_apply,Pi.add_apply,generator_coords,add_smul,Finset.sum_add_distrib]
variable [Fintype (Vertex L n k 0)]
variable [∀ j, Fintype (PositiveEdge L n k j)]
  [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k)

omit [Fintype (Vertex L n k 0)] in
include hL in
theorem real_basis (i : Fine L n k) : RealForm (spinField (basisFine P i)) := by
  intro z μ; funext c
  change star (readAt (spinField (basisFine P i)) z μ c) = readAt (spinField (basisFine P i)) z μ c
  rw [basis_at hL]; exact Complex.conj_ofReal _

include hL hn hk in
theorem unprojected_entry (x y : ℝ) (i j : Fine L n k) : (unprojectedMatrix P (links L n k x y) i j : ℂ) =
    edgeForm (finestMesh L k*x) (finestMesh L k*y) (spinField (basisFine P i)) (spinField (basisFine P j)) := by
  let b := basisFine P i; let c := basisFine P j
  let U := links L n k x y; let D := covDiffRealTranspose L n k U
  let θ := finestMesh L k*x; let φ := finestMesh L k*y
  have ha := H_plus hL hn x y (spinField b) (spinField c); unfold H at ha
  rw [plus_spin,← spin_exact b,← spin_exact c] at ha
  have hc : lower P (D b) ⬝ᵥ lower P (D c) = (correction θ φ (spinField b) (spinField c)).re := by
    rw [lower_pair,linear_divergence hL hn hk x y _ _ (spinField_eq _),
      linear_divergence hL hn hk x y _ _ (spinField_eq _)]
    simp only [traceFinsumPairing,finsum_eq_sum_of_fintype,Function.comp_apply,generator_pair, θ,φ,correction]
  rw [← (real_basis hL P i).edge (real_basis hL P j)]; apply congrArg Complex.ofReal
  change (unprojected U (b+c) - unprojected U b - unprojected U c)/2 =
    ((∑ z, sitePair θ φ (spinField b) (spinField c) z) + correction θ φ (spinField b) (spinField c)).re
  simp only [unprojected,lower_square P,map_add,add_dotProduct,dotProduct_add,Complex.add_re]
  rw [ha,dotProduct_comm (lower P (D c)) (lower P (D b)),hc]; ring
end

local notation "TopV" => Vertex L n k k
section
open Matrix FlatMode Pauli
local notation "I" => Vertex L n k 0
local notation "B" => Tower.Edge L n k 0

/-! Matching the physical basis and the normalized Wilson cell stencil.
The two color conventions differ by reversal. The spectators come first. -/
def palette : Fin 3 × Fin 4 ≃ Twelve where
  toFun q := ![.inr (.inl q.1.rev),.inr (.inr q.1.rev),.inl (.inl q.1.rev),.inl (.inr q.1.rev)] q.2
  invFun := Sum.elim (Sum.elim (fun c => (c.rev,2)) (fun c => (c.rev,3)))
    (Sum.elim (fun c => (c.rev,0)) (fun c => (c.rev,1)))
  left_inv := by rintro ⟨c,μ⟩; fin_cases μ <;> simp
  right_inv := by rintro ((c|c)|(c|c)) <;> simp

theorem unpack_palette (v : Twelve → ℂ) (μ : Fin 4) (c : Fin 3) : unpack v μ c = v (palette (c.rev,μ)) := by
  fin_cases μ <;> simp [palette,unpack]

theorem edge_congr [Fintype I] (θ φ : ℝ) (d : I) {X Y U V : B → Col}
    (hx : ∀ i μ, X (Bond.forwardFrom (i+d) μ) = U (Bond.forwardFrom i μ))
    (hy : ∀ i μ, Y (Bond.forwardFrom (i+d) μ) = V (Bond.forwardFrom i μ)) : edgeForm θ φ X Y = edgeForm θ φ U V := by
  have move (f g : I → ℂ) (h : ∀ i, f (i+d) = g i) : ∑ i, f i = ∑ i, g i := by
    rw [← Equiv.sum_comp (Equiv.addRight d) f]; exact Finset.sum_congr rfl fun i _ => h i
  change ((∑ i, sitePair θ φ X Y i) + correction θ φ X Y) = ((∑ i, sitePair θ φ U V i) + correction θ φ U V)
  unfold correction; refine congrArg₂ (· + ·) (move _ _ (fun i => ?_)) (move _ _ (fun i => ?_))
  · simp only [sitePair,facePair,Pauli.curl,bySite,Equiv.coe_fn_mk,add_right_comm i d,hx,hy]; rfl
  · simp only [divAt,readAt,add_sub_right_comm i d,hx,hy]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)

variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)

theorem basis_atom (a : EdgeColors (L^k)) (t : TopV) (i : I) (μ : Fin 4) :
    spinField (basisFine P (fineIndex hL hn k (a,t))) (Bond.forwardFrom i μ) =
      edgeAtom hL (cellIndex hL hn k (a.2,t)) (palette a.1) (Bond.forwardFrom i μ) := funext fun c => by
  change readAt (spinField _) i μ c = readAt (edgeAtom hL _ _) i μ c; rw [basis_at hL,read_atom,unpack_palette]
  have h : fineIndex hL hn k (a,t) = (a.1.1,axisIndex hL (Nat.zero_le k) (a.1.2,cellIndex hL hn k (a.2,t))) := rfl
  rw [h]; rcases a with ⟨⟨u,v⟩,a⟩
  by_cases he : i = cellIndex hL hn k (a,t) <;>
    simp [atom,he,Pi.single_apply,apply_ite]

def paletteCell (m : ℕ) : EdgeColors m ≃ Cells Twelve m := Equiv.prodCongr palette (Equiv.refl _)

include hk in
theorem bare_row [Fintype I] [Fintype TopV] (x y : ℝ) (ψ : TopV → ℂ) : rectRow (fineIndex hL hn k)
    (fineIndex hL hn k) (unprojectedMatrix P (links L n k x y)) ψ = reindex (paletteCell _).symm
    (paletteCell _).symm (cellRow hL hn ψ (bareEdge hL (finestMesh L k*x) (finestMesh L k*y))) := by
  ext a b
  simp only [rectRow,of_apply,reindex_apply,Equiv.symm_symm,submatrix_apply, cellRow,paletteCell,Equiv.prodCongr_apply]
  refine Finset.sum_congr rfl fun s _ => ?_; rw [unprojected_entry hL hn hk]
  refine congrArg (· * ψ s) ?_; apply edge_congr _ _ 0
  · simpa only [add_zero] using! basis_atom hL hn P a 0
  · simpa only [add_zero] using! basis_atom hL hn P b s

include hk in
theorem unprojected_shift [Fintype I] (x y : ℝ) :
    shiftRows (fineIndex hL hn k) (fineIndex hL hn k) (unprojectedMatrix P (links L n k x y)) := by
  intro i j t s; apply Complex.ofReal_injective
  rw [unprojected_entry hL hn hk,unprojected_entry hL hn hk]
  apply edge_congr _ _ (t.toSublattice (levelDepth k 0))
  · simpa only [zero_add,readAt] using basis_shift hL hn P i 0 t
  · exact basis_shift hL hn P j s t
end

variable {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
section

/-! The permutation of every noise coordinate induced by translation
on the top lattice, and its exact effect on the actual Pauli vectors. -/
def carry (hj : j ≤ k) (t : TopV) : Equiv.Perm (Fin 3 × PositiveEdge L n k j) :=
  let e := axisIndex (n:=n) hL hj
  Equiv.prodCongr (Equiv.refl _) (e.symm.trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.addRight (t.toSublattice (levelDepth k j)))).trans e))

theorem carry_at (hj : j ≤ k) (t : TopV) (c : Fin 3) (μ : Fin 4) (a : Vertex L n k j) :
    carry hL hj t (c,axisIndex hL hj (μ,a)) = (c,axisIndex hL hj (μ,a+t.toSublattice (levelDepth k j))) := by
  simp [carry]

include hL in
theorem carried_site (hj : j ≤ k) (t : TopV) (a b : Vertex L n k j) (e : b.val-a.val=t.val) :
    b = a + t.toSublattice (levelDepth k j) := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add,YangMills.SharedProofs.coe_toSublattice hL.pos
    (show levelDepth k k ≤ levelDepth k j by unfold levelDepth;omega)]
  exact sub_eq_iff_eq_add'.mp e

def carryNoise (t : TopV) : Equiv.Perm (Noise L n k) := Equiv.sigmaCongrRight (fun i : Fin k => carry hL i.isLt t)

def carryInput (t : TopV) : Equiv.Perm (LevelFormIndex L n k) :=
  Equiv.sumCongr (carry hL (Nat.zero_le k) t) (carryNoise hL t)

def spikeValue (f : Fin 3 → Bool) : ComplexMatrix2 :=
  ∑ a, (if f a then (1:ℂ) else 0) • ComplexMatrix2.pauliFamily a

theorem edge_recover (B : edgeFormSpace L n k j) (c : PositiveEdge L n k j) :
    B.val c.1 = ∑ a, toPauliCoeffs (restrictToPositiveEdges B.val) (a,c) • ComplexMatrix2.pauliFamily a :=
  eq_sum_pauliCoeff_smul_of_traceless (B.2.1 c.1 c.2).2

variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)

def spike (q : LevelFormIndex L n k) := P.formCoords.symm (Pi.single q 1)

variable (i : LevelFormIndex L n k)

theorem spike_base (c : PositiveEdge L n k 0) :
    (spike P i).1.val c.1 = spikeValue (fun a => decide (Sum.inl (a,c) = i)) := by
  rw [edge_recover]; simp [spikeValue,P.formCoords_base,spike,Pi.single_apply]

theorem spike_part (r : Fin k) (c : PositiveEdge L n k (r+1)) :
    ((spike P i).2 r).val c.1 = spikeValue (fun a => decide (Sum.inr ⟨r,(a,c)⟩ = i)) := by
  rw [edge_recover]; simp [spikeValue,P.formCoords_level,spike,Pi.single_apply]

include hL in
theorem spike_moves (q : LevelFormIndex L n k) (t : TopV) :
    MovesForms t.val (spike P q) (spike P (carryInput hL t q)) := by
  have he (r : LevelFormIndex L n k) : decide (r = q) = decide (carryInput hL t r = carryInput hL t q) := by simp
  refine ⟨@fun a b e μ => ?_, @fun j a b e μ => ?_⟩
  · let g := axisIndex (n:=n) hL (Nat.zero_le k)
    change (spike P q).1.val (g (μ,a)).1 = (spike P _).1.val (g (μ,b)).1
    rw [spike_base,spike_base,carried_site hL (Nat.zero_le k) t a b e]
    refine congrArg spikeValue (funext fun c => ?_); unfold g
    rw [← carry_at hL]; exact he _
  · let g := axisIndex (n:=n) hL j.isLt
    change ((spike P q).2 j).val (g (μ,a)).1 = ((spike P _).2 j).val (g (μ,b)).1
    rw [spike_part,spike_part,carried_site hL j.isLt t a b e]; refine congrArg spikeValue (funext fun c => ?_)
    unfold g; rw [← carry_at hL]; exact he _
end

open Matrix Filter Topology
variable (hn : 0 < n)

/-! Every actual column of the mixed edge block and the Schur
noise covariance respects translation on the top lattice. -/
def edgeSlot (i : Fin 3 × Fin 4) (s : TopV) : Top L n k := (i.1,axisIndex hL (le_refl k) (i.2,s))

include hn in
theorem weight_shift (x y a : ℝ) (t : TopV) (q : Noise L n k) :
    weight a (links L n k x y) (carryNoise hL t q) = weight a (links L n k x y) q := by
  obtain ⟨j,c,b⟩ := q
  obtain ⟨⟨μ,z⟩,rfl⟩ := (axisIndex hL j.isLt).surjective b
  have hh := quiet_directional hL x y j.isLt.le n hn
  change weight _ _ ⟨j,carry hL j.isLt t (c,axisIndex hL j.isLt (μ,z))⟩ = _
  rw [carry_at]; unfold weight radius meanRadius
  dsimp only
  let w := z+t.toSublattice (levelDepth k (j+1))
  have he : contourMean (meanIterate (links L n k x y) j) (axisIndex hL j.isLt (μ,w)).val =
      contourMean (meanIterate (links L n k x y) j) (axisIndex hL j.isLt (μ,z)).val :=
    hh.contour_eq hL hn hn j.isLt j.isLt hh w z μ
  rw [he]
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)
variable {x y : ℝ} (h : let W := quietPoint (links L n k x y); IsShiftedGaugeMap W (shiftedGaugeMap W))

private theorem mixed_entry (U : Field L n k) (i : Top L n k) (q : LevelFormIndex L n k) :
    mixedMap P U i q = P.topFormCoords (shiftedGaugeMap (quietPoint U) (spike P q)) i := rfl

include hn h
theorem mixed_shift (i : Fin 3 × Fin 4) (s t : TopV) (q : LevelFormIndex L n k) : mixedMap P (links L n k x y)
    (edgeSlot hL i (s+t)) (carryInput hL t q) = mixedMap P (links L n k x y) (edgeSlot hL i s) q := by
  have hh := (spike_moves hL P q t).shifted hL hn x y s (s+t) (by simp) i.2
  rw [mixed_entry,mixed_entry]; apply Complex.ofReal_injective
  rw [← P.topFormCoords_apply,← P.topFormCoords_apply,h _,h _]; exact congrArg (pauliCoeff i.1) hh.symm

theorem noise_shift (a : ℝ) (i j : Fin 3 × Fin 4) (s u t : TopV) : covariance P a (links L n k x y) (edgeSlot hL i
    (s+t)) (edgeSlot hL j (u+t)) = covariance P a (links L n k x y) (edgeSlot hL i s) (edgeSlot hL j u) := by
  rw [covariance,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (carryNoise hL t)]
  refine Finset.sum_congr rfl fun q _ => ?_; rw [mul_diagonal,mul_diagonal,weight_shift hL hn]
  have h1 := mixed_shift hL hn P h i s t (.inr q)
  have h2 := mixed_shift hL hn P h j u t (.inr q)
  simp only [carryInput,Equiv.sumCongr_apply,Sum.map_inr] at h1 h2
  simp only [noiseMap,submatrix_apply,transpose_apply,id_eq,h1,h2]

open HelixRank

/-! Both halves and both couplings of the actual projected saddle
are periodic on one open neighbourhood, independent of n. -/
theorem map_shift (i : Fin 3 × Fin 4) (j : EdgeColors (L^k)) (s u t : TopV) :
    fineMap P (links L n k x y) (edgeSlot hL i (s+t)) (fineIndex hL hn k (j,u+t)) =
    fineMap P (links L n k x y) (edgeSlot hL i s) (fineIndex hL hn k (j,u)) := by
  have he : carry hL (Nat.zero_le k) t (fineIndex hL hn k (j,u)) = fineIndex hL hn k (j,u+t) := by
    have hv (z : TopV) : fineIndex hL hn k (j,z) =
      (j.1.1,axisIndex hL (Nat.zero_le k) (j.1.2,cellIndex hL hn k (j.2,z))) := rfl
    rw [hv,hv,carry_at,cell_shift]
  have hm := mixed_shift hL hn P h i s t (.inl (fineIndex hL hn k (j,u)))
  rwa [carryInput,Equiv.sumCongr_apply,Sum.map_inl,he] at hm

theorem edge_shift (a : ℝ) (hf : shiftRows (fineIndex hL hn k) (fineIndex hL hn k) (fineMatrix P (links L n k x y))) :
    shiftRows (edgeIndex hL hn k) (edgeIndex hL hn k)
      (edgeBlock P a (links L n k x y) (fineMatrix P (links L n k x y))) := by
  rintro (i|i) (j|j) t s
  · exact hf i j t s
  · simpa only [zero_add] using! map_shift hL hn P h j i s 0 t
  · simpa only [zero_add] using! map_shift hL hn P h i j 0 s t
  · simpa only [zero_add] using! congrArg Neg.neg (noise_shift hL hn P h a i j 0 s t)

end YangMills.Construction.RunningCouplingSlope.Helix.Uniform
end
