import YangMills.ConstantLinks.ModeFourierTransfer
import YangMills.ConstantLinks.WilsonGauge

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix
variable {L n k : ℕ}
local notation "I" => Tower.Vertex L n k 0
local notation "B" => Tower.Edge L n k 0

namespace Pauli
open scoped Matrix.Norms.L2Operator Classical
section
open FlatMode WilsonTrace.Angular WilsonJacobi HelixRank InfiniteLattice
variable (q : AmbientSpace) (θ φ : ℝ)

/-- At zero momentum and a flat winding, a constant transverse colour
is an eigenvector of the Wilson Hessian. Only the 01 face contributes. -/
theorem transverse_mode (θ z : ℝ) (x : Ray) :
    let p : Col := ![0,z,0]
    sixRows 0 θ 0 x (Pi.single 1 p) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (x 1 ⬝ᵥ p) := by
  intro p
  have hf : F θ 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F,adRep,s,r]
  have ht : T θ 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T,N,s,r]
  have hv : V 1 0 = 1 ∧ Vr 1 0 = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [V,Vr,ry,s,r]
  have hz : slot01 1 1 θ 0 = 0 := by simp [slot01,ht,hf,hv.2]
  have he : slot1 1 1 1 1 θ 0 *ᵥ p = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) • p := by
    have ha : alpha θ 0 = 1 := by simp [alpha,r]
    simp only [slot1,ha,hf,ht,hv.1,hv.2,transpose_one,mul_one,neg_mul,mul_neg,
      one_mul,sub_self,zero_mul,add_zero,show (2:Mat) = 1+1 from one_add_one_eq_two.symm,
      add_mulVec,neg_mulVec,one_mulVec]
    funext i; simp only [Pi.add_apply,Pi.neg_apply,mulVec_apply_eq_sum,Fin.sum_univ_three]
    fin_cases i <;> simp [p,U,Ur,rx,r]
    ring
  have h (i j : Fin 4) (hj : 1 < j) : pairμν 0 θ 0 x (Pi.single 1 p) i j = 0 := by
    have h1 : rot θ 0 j = 1 := by simp [rot,hj.ne',show j ≠ 0 by omega]
    simp [pairμν,curlPair,diff,diffR,h1,ph,Pi.single_apply,hj.ne']
  simp only [sixRows,h 0 2 (by decide),h 0 3 (by decide),h 1 2 (by decide), h 1 3 (by decide),h 2 3 (by decide)]
  simp [pair01,active0,active1,ph,hv.1,hv.2,hz,he,dotProduct_smul]

/-! The exact cancellation of longitudinal cross terms in the six
orientations. Each of the two spectator rows is the same ghost operator. -/
theorem rot_inv (i : Fin 4) : rot θ φ i * (rot θ φ i)ᵀ = 1 := by
  have h (t : ℝ) := rotation_units 1 1 t (by simp)
  unfold rot; split_ifs
  · simpa only [rxT,U,Ur,one_smul] using (h θ).1
  · simpa only [ryT,V,Vr,one_smul] using (h φ).2
  · simp

theorem normal (i : Fin 4) : diffR q θ φ i * diff q θ φ i = diff q θ φ i * diffR q θ φ i := by
  have h : ph (q i) • rot θ φ i * ((ph (q i))⁻¹ • (rot θ φ i)ᵀ) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ (show ph (q i) ≠ 0 from Complex.exp_ne_zero _),
        one_smul,rot_inv]
  simp only [diff,diffR,sub_mul,mul_sub,one_mul,mul_one,h,(mul_eq_one_comm.mp h)]; abel

theorem flat_comm (a : ℂ) (T : Mat) : (a • (1:Mat)-1)*T = T*(a • (1:Mat)-1) := by
  rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]

theorem flat_rot (j : Fin 4) (hj : 1 < j) : rot θ φ j = 1 := by simp [rot,show j ≠ 0 by omega,show j ≠ 1 by omega]

theorem pair_rows (f p : Ray) (i j : Fin 4) (hj : 1 < j) :
    let D := diff q θ φ; let R := diffR q θ φ
    pairμν q θ φ f p i j = f i ⬝ᵥ ((D j*R j) *ᵥ p i - (D i*R j) *ᵥ p j) +
      f j ⬝ᵥ ((D i*R i) *ᵥ p j - (D j*R i) *ᵥ p i) := by
  refine curl_rows _ _ _ _ (normal q θ φ i) (normal q θ φ j) ?_ ?_ _ _ _ _
  · rw [diffR,flat_rot θ φ j hj,transpose_one,flat_comm]
  · rw [diff,flat_rot θ φ j hj,flat_comm]

theorem lap_flat (j : Fin 4) (hj : rot θ φ j = 1) :
    diff q θ φ j * diffR q θ φ j = ((2-2*Real.cos (q j):ℝ):ℂ) • (1:Mat) := by
  have h : (ph (q j)-1)*((ph (q j))⁻¹-1) = ((2-2*Real.cos (q j):ℝ):ℂ) := by
    rw [sub_mul,mul_sub,mul_inv_cancel₀ (show ph (q j) ≠ 0 from Complex.exp_ne_zero _),ph_inv,ph_val]
    push_cast; ring
  rw [diff,diffR,hj,transpose_one,← h]
  simp only [sub_mul,mul_sub,sub_smul,mul_smul,Matrix.mul_smul,one_smul, mul_one,one_mul]
  rw [smul_comm (ph (q j))⁻¹ (ph (q j))]

theorem spec_mass (μ : AmbientSpace → ℝ) :
    spectator μ q • (1:Mat) = diff q θ φ 2 * diffR q θ φ 2 + diff q θ φ 3 * diffR q θ φ 3 + (μ q:ℂ) • (1:Mat) := by
  rw [lap_flat _ _ _ 2 (flat_rot θ φ 2 (by decide)), lap_flat _ _ _ 3 (flat_rot θ φ 3 (by decide))]
  simp only [spectator,Complex.ofReal_add,add_smul]

def pack (f : Ray) := Sum.elim (Sum.elim (f 2) (f 3)) (Sum.elim (f 0) (f 1))
def ghostAt (μ : AmbientSpace → ℝ) : Mat := (∑ i, diff q θ φ i * diffR q θ φ i) + (μ q:ℂ) • (1:Mat)
def divergence (p : Ray) := ∑ i, diffR q θ φ i *ᵥ p i
def fix (f p : Ray) := ∑ i, f i ⬝ᵥ (diff q θ φ i *ᵥ divergence q θ φ p)

theorem pack_rows (f p : Ray) : sixRows q θ φ f p + fix q θ φ f p =
      pack f ⬝ᵥ (spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) *ᵥ pack p) := by
  have h0 : diff q θ φ 0 = U (ph (q 0)) θ - 1 := rfl
  have h1 : diff q θ φ 1 = V (ph (q 1)) φ - 1 := rfl
  have h0r : diffR q θ φ 0 = Ur (ph (q 0))⁻¹ θ - 1 := by
    rw [diffR,show rot θ φ 0 = rx (s θ) (r θ) from rfl,rxT];rfl
  have h1r : diffR q θ φ 1 = Vr (ph (q 1))⁻¹ φ - 1 := by
    rw [diffR,show rot θ φ 1 = ry (s φ) (r φ) from rfl,ryT];rfl
  rw [← cornersAt_eq]
  simp only [sixRows,pair_rows q θ φ f p _ 2 (by decide),pair_rows q θ φ f p _ 3 (by decide),
    pair01,active0,active1,← h0,← h1,← h0r,← h1r,fix,divergence,Fin.sum_univ_four]
  simp only [pack,spectators,cornersAt,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,
    Sum.elim_comp_inl,Sum.elim_comp_inr,sumElim_dotProduct_sumElim,
    ghostAt,Fin.sum_univ_four,spec_mass q θ φ 0,Pi.zero_apply,Complex.ofReal_zero,zero_smul]
  simp only [add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_mulVec,dotProduct_add,dotProduct_sub]; abel
end

section
open FlatMode Tower PeriodicLattice InfiniteLattice

/-! The same three-color block that occurs twice in the Wilson edge
matrix acts on a plane-wave column of the ghost form. -/
theorem ghost_direction [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ)
    (z : I → Col) (p : Col) (j : Fin 4) : ∑ i, grad θ φ z i j ⬝ᵥ grad θ φ (fun t => ψ t • p) i j =
      ∑ i, ψ i * (z i ⬝ᵥ ((diff q θ φ j * diffR q θ φ j) *ᵥ p)) := by
  simp only [grad_wave q θ φ ψ hw p,← normal q θ φ j,← mulVec_mulVec]
  have h := pull_shift ψ (unitStep L n _ j) (ph (q j)) (Complex.exp_ne_zero _) (fun i => hw i j)
    (rot θ φ j) z (diff q θ φ j *ᵥ p)
  simp only [grad,dotProduct_smul,smul_eq_mul,sub_dotProduct,mul_sub,Finset.sum_sub_distrib]
  rw [h]; simp only [diffR,sub_mulVec,one_mulVec,dotProduct_sub,mul_sub,Finset.sum_sub_distrib]

open HelixRank

/-- Polarization on the physical lattice uses the unweighted divergence.
The spectral mass enters only after the alias change of coordinates. -/
noncomputable def correction [Fintype I] (θ φ : ℝ) (X Y : B → Col) := ∑ i, divAt θ φ X i ⬝ᵥ divAt θ φ Y i

theorem column [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (X Y : B → Col) (p : Ray) (ψ : I → ℂ) (hw : Wave q ψ)
    (hy : ∀ i j, Y (Bond.forwardFrom i j) = ψ i • p j) : (∑ i, sitePair θ φ X Y i) + correction θ φ X Y =
    ∑ i, ψ i * (pack (readAt X i) ⬝ᵥ (spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) *ᵥ pack p)) := by
  have e : divAt θ φ Y = fun i => ψ i • divergence q θ φ p := funext (div_wave q θ φ ψ hw Y p hy)
  rw [site_column q θ φ X Y p ψ hw hy,correction,pairing_grad,e,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← pack_rows,mul_add,fix,Finset.mul_sum,grad_wave q θ φ ψ hw, dotProduct_smul,smul_eq_mul]
end

open Tower PeriodicLattice Matrices TheStatementsProvedTogether

/-! Identify the unprojected v186 ghost derivative and its actual real
transpose at the noncommuting links. The transpose is tested on every
real site basis vector. -/
theorem generator_exists (M : ComplexMatrix2) (hm : M ∈ ComplexMatrix2.hermitianTraceless) : ∃ p, generator p = M := by
  obtain ⟨p,hp,_⟩ := ComplexMatrix2.existsUnique_traceless_eq_sum_pauliFamily hm.2; refine ⟨fun j => p j.rev,?_⟩
  rw [generator_coords]; simpa only [Fin.rev_rev] using hp.symm

theorem linear_gradient (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (x y : ℝ) (Z : vertexFunctionSpace L n k 0) (z : I → Col) (hz : Z.val = generator ∘ z) (i : I) (j : Fin 4) :
    (covDiffLinear L n k (links L n k x y) Z).val (Bond.forwardFrom i j) =
      generator (grad (finestMesh L k*x) (finestMesh L k*y) z i j) := by
  let U := links L n k x y
  have hu : U ∈ fieldSpace L n k 0 := Quiet.links_mem hL hn (x,y)
  have e : (covDiffLinear L n k U Z).val = covDiff U Z.val :=
    RealLinearMaps.covDiffAt_apply hL hn (Nat.zero_le k) hu Z
  rw [e, hz]; exact covDiff_generator hL _ _ _ _ _

theorem linear_divergence [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hk : 1 ≤ k) (x y : ℝ) (b : edgeFormSpace L n k 0) (X : B → Col)
    (hx : ∀ i j, b.val (Bond.forwardFrom i j) = generator (readAt X i j)) : (covDiffRealTranspose L n k
    (links L n k x y) b).val = generator ∘ divAt (finestMesh L k*x) (finestMesh L k*y) X := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype (PositiveEdge L n k 0) := Fintype.ofEquiv _ (axisIndex hL (Nat.zero_le k))
  let U := links L n k x y; let t := covDiffRealTranspose L n k U b
  choose z hz using fun i : I => generator_exists (t.val i) (Submodule.mem_pi.mp t.property i trivial)
  have ht (p : I → Fin 3 → ℝ) : ∑ i, z i ⬝ᵥ (fun j => (p i j:ℂ)) =
      ∑ i, divAt (finestMesh L k*x) (finestMesh L k*y) X i ⬝ᵥ (fun j => (p i j:ℂ)) := by
    let w (i : I) (j : Fin 3) : ℂ := p i j
    let Z : vertexFunctionSpace L n k 0 := ⟨generator ∘ w, Submodule.mem_pi.mpr (fun i _ => generator_real (p i))⟩
    have h := Quiet.adjoint_pair_local hL hn U b Z
    change (∑ i, z i ⬝ᵥ w i) = ∑ i, divAt _ _ X i ⬝ᵥ w i; rw [pairing_grad]
    simp only [edgeFormPairing,traceFinsumPairing,finsum_eq_sum_of_fintype] at h
    rw [← Equiv.sum_comp (axisIndex hL (Nat.zero_le k)),Fintype.sum_prod_type,Finset.sum_comm] at h
    change (∑ i, ComplexMatrix2.halfTrace (t.val i * generator (w i))) = ∑ i, ∑ j, ComplexMatrix2.halfTrace
      (b.val (Bond.forwardFrom i j) * (covDiffLinear L n k (links L n k x y) Z).val (Bond.forwardFrom i j)) at h
    simp only [← hz,hx,linear_gradient hL hn hk x y Z w rfl,generator_pair] at h; exact h
  funext i; change t.val i = generator _; rw [← hz]
  refine congrArg generator (funext fun j => ?_)
  have h := ht (fun a l => if a = i then if l = j then 1 else 0 else 0)
  simpa [dotProduct,apply_ite,mul_ite,Finset.sum_ite_irrel] using h
end Pauli

namespace Uniform
open FlatMode Tower PeriodicLattice Matrices Quiet Pauli
local notation "T" => Vertex L n k k

/-! Translating an actual Pauli basis edge translates the true
covariant divergence. -/
theorem cell_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (a : Alias (L^k)) (s t : T) :
    cellIndex hL hn k (a,s+t) = cellIndex hL hn k (a,s) + t.toSublattice (levelDepth k 0) := by
  change offsetSite ((s+t).toSublattice _) (digit a) = offsetSite (s.toSublattice _) (digit a) + _
  have hh : levelDepth k k ≤ levelDepth k 0 := by unfold levelDepth;omega
  unfold offsetSite; apply Subtype.ext
  simp only [AddSubgroup.coe_add,YangMills.SharedProofs.coe_toSublattice hL.pos hh]; abel

def spinField (b : edgeFormSpace L n k 0) (a : Tower.Edge L n k 0) : Col := fun j => pauliCoeff j.rev (b.val a)

theorem spin_exact (b : edgeFormSpace L n k 0) : b.val = generator ∘ spinField b := funext fun e => by
  let X := b.val e
  have ht : X ∈ ComplexMatrix2.traceless := by
    by_cases he : e.IsPositivelyOriented
    · exact (b.property.1 _ he).2
    have h := (b.property.1 _ (Bond.opposite_isPositivelyOriented he)).2
    rw [b.property.2] at h; exact neg_mem_iff.mp h
  rw [Function.comp_apply,generator_coords]
  change X = ∑ j : Fin 3, pauliCoeff j.rev.rev X • ComplexMatrix2.pauliFamily j
  simp only [Fin.rev_rev,HessianOfFormMatrix.pauliCoeff_eq_coord ht,
    ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv,LinearEquiv.symm_apply_apply]

theorem spinField_eq (b : edgeFormSpace L n k 0) (i : I) (μ : Fin 4) : b.val (Bond.forwardFrom i μ) =
    generator (readAt (spinField b) i μ) := congrFun (spin_exact b) (Bond.forwardFrom i μ)
variable [∀ j, Fintype (PositiveEdge L n k j)]
  [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]

theorem basis_at (hL : Conventions.IsAdmissibleBlockingFactor L) (P : PauliCoordinates L n k)
    (b : Fine L n k) (i : I) (μ : Fin 4) (a : Fin 3) : readAt (spinField (basisFine P b)) i μ a =
    ((Pi.single b 1 : Fine L n k → ℝ) (a.rev,axisIndex hL (Nat.zero_le k) (μ,i)):ℂ) := by
  have h := P.formCoords_base (P.formCoords.symm (Sum.elim (Pi.single b 1) 0))
    (a.rev,axisIndex hL (Nat.zero_le k) (μ,i))
  rwa [LinearEquiv.apply_symm_apply] at h

theorem basis_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (a : EdgeColors (L^k)) (s t : T) (i : I) (μ : Fin 4) :
    readAt (spinField (basisFine P (fineIndex hL hn k (a,s+t)))) (i+t.toSublattice (levelDepth k 0)) μ =
    readAt (spinField (basisFine P (fineIndex hL hn k (a,s)))) i μ := funext fun j => by
  rw [basis_at hL,basis_at hL]
  have he (s : T) : fineIndex hL hn k (a,s) =
      (a.1.1,axisIndex hL (Nat.zero_le k) (a.1.2,cellIndex hL hn k (a.2,s))) := rfl
  simp only [he,Pi.single_apply,Prod.mk.injEq,Equiv.apply_eq_iff_eq,cell_shift,add_left_inj]

theorem defect_input_shift [Fintype (Vertex L n k 0)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) (x y : ℝ) (a : EdgeColors (L^k)) (s t : T) (i : I) :
    let D := covDiffRealTranspose L n k (links L n k x y)
    (D (basisFine P (fineIndex hL hn k (a,s+t)))).val (i+t.toSublattice (levelDepth k 0)) =
      (D (basisFine P (fineIndex hL hn k (a,s)))).val i := by
  dsimp only
  rw [linear_divergence hL hn hk x y _ _ (spinField_eq _), linear_divergence hL hn hk x y _ _ (spinField_eq _)]
  simp only [Function.comp_apply,divAt,add_sub_right_comm i (t.toSublattice _), basis_shift hL hn P a s t]
end Uniform

namespace Pauli
open FlatMode HelixRank Tower PeriodicLattice
section

/-! Bilinearity in the column variable of the raw finite Wilson and
ghost forms. We work with the unprojected difference throughout. -/
theorem face_add (θ φ : ℝ) (X Y Z : B → Col) (p : Face L n k 0) :
    facePair θ φ X (Y+Z) p = facePair θ φ X Y p + facePair θ φ X Z p := by
  simp only [facePair]; split
  · simp only [activePair,paired,Pi.add_apply,mulVec_add,dotProduct_add]; abel
  · have h : curl θ φ (Y+Z) p = curl θ φ Y p + curl θ φ Z p := by simp only [curl,Pi.add_apply,mulVec_add]; abel
    rw [h,dotProduct_add]

theorem face_scale (θ φ : ℝ) (X Y : B → Col) (a : ℂ) (p : Face L n k 0) :
    facePair θ φ X (a • Y) p = a * facePair θ φ X Y p := by
  simp only [facePair]; split
  · simp only [activePair,Pi.smul_apply,mulVec_smul,paired_scale]
  · have h : curl θ φ (a • Y) p = a • curl θ φ Y p := by
      simp only [curl,Pi.smul_apply,mulVec_smul,smul_add,smul_sub]
    rw [h,dotProduct_smul,smul_eq_mul]
variable [Fintype (Vertex L n k 0)]

def edgeForm (θ φ : ℝ) (X : B → Col) : (B → Col) →ₗ[ℂ] ℂ where
  toFun Y := (∑ i, sitePair θ φ X Y i) + correction θ φ X Y
  map_add' Y Z := by
    simp only [sitePair,face_add,correction,divAt,readAt,Pi.add_apply,mulVec_add,
      add_sub_add_comm,Finset.sum_add_distrib,dotProduct_add]
    abel
  map_smul' a Y := by
    simp only [sitePair,face_scale,correction,divAt,readAt,Pi.smul_apply,mulVec_smul,
      ← smul_sub,← Finset.smul_sum,dotProduct_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_add]

def ghostForm (θ φ : ℝ) (z : I → Col) : (I → Col) →ₗ[ℂ] ℂ where
  toFun y := ∑ i, ∑ j, grad θ φ z i j ⬝ᵥ grad θ φ y i j
  map_add' y v := by
    simp only [grad,Pi.add_apply,mulVec_add,add_sub_add_comm,dotProduct_add,Finset.sum_add_distrib]
  map_smul' a Y := by
    simp only [grad,Pi.smul_apply,mulVec_smul,← smul_sub,dotProduct_smul,smul_eq_mul, RingHom.id_apply,Finset.mul_sum]
end

open InfiniteLattice
section

/-! Bare physical rows in the three-color vertex and twelve-component
edge coordinates. A test supported on one site reads one output entry. -/
abbrev Twelve := (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)

def unpack (v : Twelve → ℂ) : Ray := ![fun a => v (.inr (.inl a)),fun a => v (.inr (.inr a)),
    fun a => v (.inl (.inl a)),fun a => v (.inl (.inr a))]

theorem pack_unpack (v : Twelve → ℂ) : pack (unpack v) = v := by
  funext a; rcases a with (a|a)|(a|a) <;> rfl

variable [Fintype (Vertex L n k 0)]

open Classical in
def atom {J : Type} [DecidableEq J] (i : I) (j : J) : I → J → ℂ := fun y => if y = i then Pi.single j 1 else 0

theorem atom_sum {J : Type} [Fintype J] [DecidableEq J] (i : I) (j : J) (ψ : I → ℂ) (p : J → ℂ) :
    ∑ y, ψ y * (atom i j y ⬝ᵥ p) = ψ i * p j := by
  classical
  rw [Fintype.sum_eq_single i]
  · simp [atom]
  · intro y h; simp [atom,h]

open Classical in
def edgeAtom (hL : Conventions.IsAdmissibleBlockingFactor L) (i : I) (j : Twelve) (b : B) : Col :=
  if h : b.IsPositivelyOriented then
    let d := (axisIndex (n:=n) hL (Nat.zero_le k)).symm ⟨b,h⟩
    unpack (atom i j d.2) d.1
  else 0

omit [Fintype (Vertex L n k 0)] in
theorem read_atom (hL : Conventions.IsAdmissibleBlockingFactor L) (x : I) (a : Twelve) (i : I) :
    readAt (edgeAtom hL x a) i = unpack (atom x a i) := funext fun j => by
  let e := axisIndex (n:=n) hL (Nat.zero_le k)
  change edgeAtom hL x a (e (j,i)).1 = _; simp [edgeAtom,dite_eq_left (e (j,i)).2,e]

def bareEdge (hL : Conventions.IsAdmissibleBlockingFactor L) (θ φ : ℝ) (x : I) (a : Twelve) (y : I) (b : Twelve) :=
  edgeForm θ φ (edgeAtom hL x a) (edgeAtom hL y b)

def bareGhost (θ φ : ℝ) (x : I) (a : Fin 3) (y : I) (b : Fin 3) := ghostForm θ φ (atom x a) (atom y b)

theorem edge_wave (hL : Conventions.IsAdmissibleBlockingFactor L) (θ φ : ℝ)
    (q : AmbientSpace) (ψ : I → ℂ) (hw : Wave q ψ) (x : I) (a b : Twelve) :
    ∑ y, bareEdge hL θ φ x a y b * ψ y = ψ x * spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) a b := by
  let Y := ∑ y, ψ y • edgeAtom hL y b
  have hy (i j) : Y (Bond.forwardFrom i j) = ψ i • unpack (Pi.single b 1) j := by
    simp only [Y,Finset.sum_apply,Pi.smul_apply]; rw [Fintype.sum_eq_single i]
    · change ψ i • readAt (edgeAtom hL i b) i j = _
      rw [read_atom];simp [atom]
    · intro y h; change ψ y • readAt (edgeAtom hL y b) i j = _; rw [read_atom]
      simp [atom,Ne.symm h,show unpack 0 = 0 by funext μ;fin_cases μ <;> rfl]
  have h := column q θ φ (edgeAtom hL x a) Y (unpack (Pi.single b 1)) ψ hw hy
  change edgeForm θ φ (edgeAtom hL x a) Y = _ at h
  simp only [Y,map_sum,map_smul,smul_eq_mul,read_atom,pack_unpack,atom_sum,mulVec_single_one] at h
  exact (Finset.sum_congr rfl fun y _ => mul_comm (bareEdge hL θ φ x a y b) (ψ y)).trans h

theorem ghost_column (q : AmbientSpace) (θ φ : ℝ) (z : I → Col) (p : Col) (ψ : I → ℂ) (hw : Wave q ψ) :
    ghostForm θ φ z (fun t => ψ t • p) = ∑ i, ψ i * (z i ⬝ᵥ (ghostAt q θ φ 0 *ᵥ p)) := by
  change (∑ i, ∑ j, grad θ φ z i j ⬝ᵥ grad θ φ (fun t => ψ t • p) i j) = _; rw [Finset.sum_comm]
  simp only [ghost_direction q θ φ ψ hw z p,ghostAt,Pi.zero_apply,Complex.ofReal_zero,
    zero_smul,add_zero,sum_mulVec,dotProduct_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ghost_wave (θ φ : ℝ) (q : AmbientSpace) (ψ : I → ℂ) (hw : Wave q ψ)
    (x : I) (a b : Fin 3) : ∑ y, bareGhost θ φ x a y b * ψ y = ψ x * ghostAt q θ φ 0 a b := by
  classical
  have he : (fun y => ψ y • Pi.single b (1:ℂ)) = ∑ y, ψ y • atom y b := funext fun z => by
    simp [Finset.sum_apply,atom,smul_ite]
  have h := ghost_column q θ φ (atom x a) (Pi.single b 1) ψ hw; rw [he,map_sum,atom_sum,mulVec_single_one] at h
  simp only [map_smul,smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun y _ => mul_comm (bareGhost θ φ x a y b) (ψ y)).trans h
end

/-! The spectral mass acts by the same scalar in both sectors. -/
theorem ghost_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) :
    ghostAt q θ φ 0 + (μ q:ℂ) • (1:Mat) = ghostAt q θ φ μ := by simp [ghostAt]

theorem compact_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) :
    compactSymbol 0 q θ φ + (μ q:ℂ) • (1:WilsonJacobi.E) = compactSymbol μ q θ φ := by
  have h : spectator μ q = spectator 0 q + (μ q:ℂ) := by simp [spectator]
  rw [← cornersAt_eq,← cornersAt_eq]
  have e : (1:WilsonJacobi.E) = fromBlocks (1:Mat) 0 0 (1:Mat) := fromBlocks_one.symm
  simp only [cornersAt,h,e,add_smul,fromBlocks_smul,fromBlocks_add,smul_zero,add_zero]
  rw [add_right_comm (spectator 0 q • (1:Mat)) _ ((μ q:ℂ) • 1),
    add_right_comm (spectator 0 q • (1:Mat)) _ ((μ q:ℂ) • 1)]

theorem both_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) :
    spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) + (μ q:ℂ) • (1:Matrix Twelve Twelve ℂ) =
      spectators (ghostAt q θ φ μ) (compactSymbol μ q θ φ) := by
  have e : (1:WilsonJacobi.E) = fromBlocks (1:Mat) 0 0 (1:Mat) := fromBlocks_one.symm
  rw [← ghost_mass q θ φ μ,← compact_mass q θ φ μ,← fromBlocks_one (l:=Fin 3 ⊕ Fin 3) (m:=Fin 3 ⊕ Fin 3)]
  simp only [spectators,e,fromBlocks_smul,fromBlocks_add,smul_zero,add_zero]

end Pauli

namespace Uniform
open WilsonTrace.Angular WilsonJacobi Tower Pauli

/-! The real form underlying the complex Pauli stencil. -/
theorem star_dot (x y : Col) : star (x ⬝ᵥ y) = star x ⬝ᵥ star y := by rw [star_dotProduct_star,dotProduct_comm]

theorem star_atom {J : Type} [DecidableEq J] (i : Vertex L n k 0) (j : J)
    (y : Vertex L n k 0) : star (atom i j y) = atom i j y := by
  unfold atom; split
  · funext c; simp [Pi.single_apply,apply_ite]
  · exact star_zero _

noncomputable def IsReal (A : Mat) := ∀ i j, star (A i j) = A i j

theorem IsReal.mulVec {A : Mat} (h : IsReal A) (x : Col) : star (A *ᵥ x) = A *ᵥ star x := funext fun i => by
  have hx : star (A i) = A i := funext (h i)
  change star (A i ⬝ᵥ x) = _; rw [star_dot,hx]; rfl

theorem IsReal.transpose {A : Mat} (h : IsReal A) : IsReal Aᵀ := fun i j => h j i

theorem star_s (θ : ℝ) : starRingEnd ℂ (s θ) = s θ := Complex.conj_ofReal _
theorem star_r (θ : ℝ) : starRingEnd ℂ (r θ) = r θ := Complex.conj_ofReal _

theorem real_axes (θ : ℝ) : IsReal (rx (s θ) (r θ)) ∧ IsReal (ry (s θ) (r θ)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [rx,ry,star_s,star_r]

theorem real_rot (θ φ : ℝ) (μ : Fin 4) : IsReal (rot θ φ μ) := by
  unfold rot; split_ifs
  · exact (real_axes _).1
  · exact (real_axes _).2
  · intro i j; simp [Matrix.one_apply,apply_ite]

theorem star_rot (θ φ : ℝ) (μ : Fin 4) (v : Col) : star (rot θ φ μ *ᵥ v) = rot θ φ μ *ᵥ star v :=
  (real_rot θ φ μ).mulVec _

open PeriodicLattice

/-! The complexified Wilson form evaluates to a real scalar on real
Pauli coordinates, including the commutator face. -/
theorem real_F (θ φ : ℝ) : IsReal (F θ φ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [F,adRep,star_s,star_r]

theorem real_T (θ φ : ℝ) : IsReal (T θ φ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [T,N,star_s,star_r]

theorem real_alpha (θ φ : ℝ) : IsReal (alpha θ φ) := by
  intro i j; by_cases h : i = j <;> simp [alpha,Matrix.one_apply,h,star_r]

theorem star_active (θ φ : ℝ) (a b c d u v w z : Col) : star (activePair θ φ a b c d u v w z) =
      activePair θ φ (star a) (star b) (star c) (star d) (star u) (star v) (star w) (star z) := by
  simp only [activePair,paired,star_add,star_dot,(real_alpha θ φ).mulVec,(real_T θ φ).mulVec,
    (real_T θ φ).transpose.mulVec,(real_axes θ).1.mulVec,neg_mulVec,star_neg,
    ← mulVec_mulVec,(real_F θ φ).mulVec,(real_axes φ).2.mulVec]

noncomputable def RealForm (X : B → Col) := ∀ (i : I) (μ : Fin 4),
  star (X (Bond.forwardFrom i μ)) = X (Bond.forwardFrom i μ)
variable {X Y : Tower.Edge L n k 0 → Col}

theorem RealForm.div (hx : RealForm X) (θ φ : ℝ) (i : I) : star (divAt θ φ X i) = divAt θ φ X i := by
  unfold divAt; rw [star_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [star_sub,(real_rot θ φ μ).transpose.mulVec]; simp only [readAt,hx _ _]

theorem RealForm.face (hx : RealForm X) (hy : RealForm Y) (θ φ : ℝ) (p : Face L n k 0) :
    star (facePair θ φ X Y p) = facePair θ φ X Y p := by
  simp only [facePair]; split
  · simp only [star_active,hx _ _,hy _ _]
  · simp only [curl,star_dot,star_sub,star_add,star_rot,hx _ _,hy _ _]

theorem RealForm.edge [Fintype I] (hx : RealForm X) (hy : RealForm Y) (θ φ : ℝ) :
    ((edgeForm θ φ X Y).re : ℂ) = edgeForm θ φ X Y := by
  apply Complex.conj_eq_iff_re.mp; change star ((∑ i, sitePair θ φ X Y i) + correction θ φ X Y) = _
  change _ = ((∑ i, sitePair θ φ X Y i) + correction θ φ X Y)
  simp only [sitePair,correction,star_add,star_sum,hx.face hy,star_dot,hx.div,hy.div]
end Uniform
end YangMills.Construction.RunningCouplingSlope.Helix
end
