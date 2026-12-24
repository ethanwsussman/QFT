import YangMills.ConstantLinks.ModeMassRow
import YangMills.ConstantLinks.RankDefect

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped ComplexConjugate
open Matrix Filter Topology HelixRank FlatMode Tower Matrices PeriodicLattice Helix
open Helix.Uniform TheStatementsProvedTogether Quiet

section
open scoped Matrix.Norms.L2Operator
variable {L n k : ℕ}

/-! The two weighted transports are rectangular periodic matrices
in the same physical cell coordinates, including at nonzero probe. -/
noncomputable def vertexDigits (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    (Fin 3 × Alias (L^k)) × Vertex L n k k ≃ Idx L n k 0 :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (cellIndex hL hn k))

section
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]

theorem cube_element (hL : Conventions.IsAdmissibleBlockingFactor L)
    (p : Plane) (i : Idx L n k k) (j : Idx L n k 0) : cubeProduct (physical L n k) k p i j =
      ((L:ℝ)^2)^k • pauliCoeff i.1 (actAt (links L n k p.1 p.2) k (ofPauliCoeffs (Pi.single j 1)) i.2) := by
  have h := product_pauli hL p (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h; exact congrFun h i

theorem vertex_rows (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (p : Plane) (i : Fin 3) (j : Fin 3 × Alias (L^k)) (t s : Vertex L n k k) :
    let K := cubeProduct (physical L n k) k p
    K (i,t) (vertexDigits hL hn k (j,s+t)) = K (i,0) (vertexDigits hL hn k (j,s)) := by
  dsimp only; rw [cube_element hL,cube_element hL]
  let V (r : Vertex L n k k) := ofPauliCoeffs (Pi.single (vertexDigits hL hn k (j,r)) 1 : Idx L n k 0 → ℂ)
  have hv (x y : Vertex L n k 0) (he : y.val-x.val = t.val) : V s x = V (s+t) y := by
    have hy : y = x + t.toSublattice (levelDepth k 0) := by
      apply Subtype.ext
      rw [AddSubgroup.coe_add,YangMills.SharedProofs.coe_toSublattice hL.pos
        (by unfold levelDepth;omega : levelDepth k k ≤ levelDepth k 0)]
      exact sub_eq_iff_eq_add'.mp he
    have hj (r) : vertexDigits hL hn k (j,r) = (j.1,cellIndex hL hn k (j.2,r)) := rfl
    simp only [V,ofPauliCoeffs,Pi.single_apply,hj,Prod.mk.injEq,hy,cell_shift,add_left_inj]
  have ht : t.val-(0 : Vertex L n k k).val = t.val := by simp
  have ha : actAt (links L n k p.1 p.2) k (V s) 0 =
      actAt (links L n k p.1 p.2) k (V (s+t)) t := actAt_shift hL hn p.1 p.2 (V s) (V (s+t)) t.val hv le_rfl 0 t ht
  exact congrArg (fun M => ((L:ℝ)^2)^k • pauliCoeff i M) ha.symm
end

/-! The vertex matrix in a single cell satisfies
the same uniform fourth-order bounds as the full physical operators. -/
noncomputable def vertexRow [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (ψ : Vertex L n k k → ℂ) (x : Plane) :=
  waveRow (Equiv.refl _) (vertexDigits hL hn k) (cubeProduct (physical L n k) k x) ψ
end

variable {L n k : ℕ} [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) (p : Plane)
local notation "U" => links L n k (Prod.fst p) (Prod.snd p)
local notation "V" => vertexDigits hL hn k
local notation "E" => fineIndex hL hn k
local notation "S" => Vertex L n k k

/-! Pointwise reduction of the two actual projected terms to R and
the divergence, in a single normalized cell. -/
noncomputable def divRow (ψ : S → ℂ) (p : Plane) := waveRow V E (divergence P p) ψ

omit [NeZero L] in
include hk in
theorem divergence_shift : shiftedCells V E (divergence P p) := by
  rintro ⟨i,b⟩ a t s; have ht := cell_shift hL hn b 0 t; rw [zero_add] at ht
  let z (r : S) := covDiffRealTranspose L n k U (basisFine P (E (a,r)))
  change pauliCoeff i ((z (s+t)).val (cellIndex hL hn k (b,t))) = pauliCoeff i ((z s).val (cellIndex hL hn k (b,0)))
  rw [ht]; exact congrArg (pauliCoeff i) (defect_input_shift hL hn hk P p.1 p.2 a s t _)

theorem rect_wave {A B I J T : Type} [AddCommGroup T] [Fintype T] (u : A × T ≃ I)
    (v : B × T ≃ J) (X : Matrix I J ℝ) (w : T → ℂ) : rectRow u v X w = waveRow u v (X.map Complex.ofReal) w := rfl

variable [∀ j, DecidableEq (Idx L n k j)]

/-- The whole correction factors through the three averaged colours.
The same formula determines the physical row and its weighted bounds. -/
noncomputable def residualRow (ψ : S → ℂ) (x : Plane) :=
  let R := vertexRow hL hn ψ x; let Z := R * divRow hL hn P ψ x
  residualFactor R Z * Z

include hL in
/-- Cancel the scaling before taking a Fourier row. This also gives periodicity
of the projected correction without a second argument about the real adjoint. -/
theorem correction_eq (hr : Realized U) :
    let R := projectedKernel L n k p; let Z := R * divergence P p
    (defect P U).map Complex.ofReal = residualFactor R Z * Z := by
  classical
  intro R Z
  let D := divergence P p; let G := D - Rᴴ * (R * D)
  have hd (b i) : D i b = (lower P (covDiffRealTranspose L n k U (basisFine P b)) i : ℂ) := P.ghostCoords_fst (_,0) i
  have hg (b i) : G i b = (lower P (gaugeSliceResidual U (basisFine P b)) i : ℂ) := by
    have he : (((L:ℝ)^2)^k)^2 = (L:ℝ)^(4*k) := by rw [← pow_mul,← pow_mul];congr 1;ring
    change (D.col b - Rᴴ *ᵥ (R *ᵥ D.col b)) i = _; unfold R
    rw [projected_avg P hL hr,conjTranspose_smul,star_trivial,Matrix.smul_mulVec,
      Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,← sq,he]
    rw [show D.col b = _ from funext (hd b)]
    exact congrFun (CellMove.gauge_column P (quietPoint U) (basisFine P b)) i
  trans Dᴴ * D - Gᴴ * G
  · ext i j
    simp only [Matrix.map_apply,defect,of_apply,Matrix.sub_apply,Complex.ofReal_sub,
      Matrix.mul_apply,conjTranspose_apply,hd,hg,Complex.star_def,Complex.conj_ofReal,dotProduct,
      Complex.ofReal_sum,Complex.ofReal_mul]
  · simp only [Z,G,D,residualFactor,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel

include hk in
theorem projected_cell (hr : Realized U) {ψ : TopLabel L n → S → ℂ} (hw : TopWaves ψ) (q : TopLabel L n) :
    rectRow E E (defect P U) (ψ q) = residualRow hL hn P (ψ q) p := by
  have hR : shiftedCells (Equiv.refl _) V (projectedKernel L n k p) := vertex_rows hL hn p
  rw [rect_wave,correction_eq hL P p hr]
  exact projected_row (ψ := ψ q) hR (divergence_shift hL hn hk P p) (hw.multiplicative hL hn q) (hw.conj_neg hL hn q)

include hk in
theorem fine_shift (hr : Realized U) : shiftRows E E (fineMatrix P U) := by
  have hR : shiftedCells (Equiv.refl _) V (projectedKernel L n k p) := vertex_rows hL hn p
  have hc : shiftedCells E E ((defect P U).map Complex.ofReal) := by
    simpa only [correction_eq hL P p hr] using! hR.residual (hR.mul (divergence_shift hL hn hk P p))
  intro i j t s
  rw [fineMatrix_factor,Matrix.sub_apply,Matrix.sub_apply,unprojected_shift hL hn hk P p.1 p.2 i j t s]
  rw [Complex.ofReal_injective (hc i j t s)]
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Tower Filter Topology HelixRank RankTransport Quiet

theorem edge_periodic {L n k : ℕ} [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]
    (P : PauliCoordinates L n k) (a : ℝ), PeriodicRows (edgeIndex hL hn k) (realEdge P a p) := by
  filter_upwards [maps_near hL hn hk] with p hm _ _ _ _ P a i j s t
  let _ : ∀ j, DecidableEq (Idx L n k j) := fun _ => Classical.typeDecidableEq _
  exact congrArg Complex.ofReal (edge_shift hL hn P hm.shifted_spec a (fine_shift hL hn hk P p hm.mean_apply) i j t s)
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open Matrix HelixRank FlatMode Tower Matrices PeriodicLattice Helix
variable {L n k : ℕ} [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k)
local notation "I" => Vertex L n k 0
local notation "U" => cellIndex hL hn k
local notation "m" => (L^k : ℕ)

/-! At general probe angles, a fine wave still diagonalizes translations.
Only the color coefficient of the transported endpoint changes. -/
theorem wave_delta {q : Fin 4 → Fin m → ℝ} {ψ : Vertex L n k k → ℂ} {j : Alias m} {φ : I → ℂ} (hw : IsWave q j φ)
    (hr : ∀ y : Vertex L n k k, φ (y.toSublattice (levelDepth k 0)) = ψ y) (x : I) :
      (∑ t, ∑ s, (if x = U (t,s) then 1 else 0) * ψ s * aliasMatrix q t j) = ((m:ℂ)^2)⁻¹ * φ x := by
    obtain ⟨⟨t,s⟩,rfl⟩ := (U).surjective x
    have h : φ (U (t,s)) = phaseProd q j (digit t) * ψ s := by
      change φ (offsetSite (s.toSublattice _) (digit t)) = _; rw [hw,hr]
    simp [ite_and,ite_mul,Finset.sum_ite_irrel,h,aliasMatrix]; ring

include hk in
theorem divRow_rotated {q : Fin 4 → Fin m → ℝ} {ψ : Vertex L n k k → ℂ}
    (hψ : ψ 0 = 1) {j : Alias m} {φ : I → ℂ} (hw : IsWave q j φ)
    (hr : ∀ y : Vertex L n k k, φ (y.toSublattice (levelDepth k 0)) = ψ y)
    (a c : Fin 3) (b : Alias m) (μ : Fin 4) (x : Plane) :
    (∑ t, divRow hL hn P ψ x (a,b) ((c,μ),t) * aliasMatrix q t j) = aliasMatrix q b j * ((ph (q μ (j μ)))⁻¹ *
        (turnEntry μ a c (finestMesh L k • x) + (if a = c then 1 else 0)) - (if a = c then 1 else 0)) := by
  have hu := wave_delta hL hn hw hr
  let i := U (b,0)
  have hi : ((m:ℂ)^2)⁻¹ * φ i = aliasMatrix q b j := by
    change _ * φ (offsetSite ((0 : Vertex L n k k).toSublattice _) (digit b)) = _
    rw [hw,hr,hψ,mul_one]; rfl
  let d := unitStep L n (levelDepth k 0) μ
  have hs : φ (i-d) = (ph (q μ (j μ)))⁻¹ * φ i := by
    have h := hw.step (i-d) μ; rw [sub_add_cancel] at h
    rw [h,← mul_assoc,inv_mul_cancel₀ (show ph (q μ (j μ)) ≠ 0 from Complex.exp_ne_zero _),one_mul]
  let v : ℂ := if a = c then 1 else 0
  let w := turnEntry μ a c (finestMesh L k • x) + v
  have he (t) (s) : divergence P x (vertexDigits hL hn k ((a,b),0)) (fineIndex hL hn k (((c,μ),t),s)) =
        w * (if i-d = U (t,s) then 1 else 0) - v * (if i = U (t,s) then 1 else 0) := by
    exact divergence_formula hL hn hk P x _ _ a c μ
  have hwave (z : I) (u : ℂ) :
      (∑ t, ∑ s, u * (if z = U (t,s) then 1 else 0) * ψ s * aliasMatrix q t j) = u * (((m:ℂ)^2)⁻¹ * φ z) := by
    rw [← hu]; simp only [Finset.mul_sum,mul_assoc]
  simp only [divRow,waveRow,of_apply,he,Finset.sum_mul,sub_mul,Finset.sum_sub_distrib,hwave,hs]
  rw [← hi]; unfold w v; ring
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Matrix HelixRank Pauli WilsonTrace.Angular WilsonJacobi
open scoped Matrix.Norms.L2Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type} [Fintype J] [DecidableEq J]

theorem smooth_matrix {A : E → Matrix J J ℂ} (h : ∀ i j, ContDiff ℝ 5 fun z => A z i j) : ContDiff ℝ 5 A := by
  let T := (Matrix.ofLinearEquiv ℝ : (J → J → ℂ) ≃ₗ[ℝ] Matrix J J ℂ).toLinearMap.toContinuousLinearMap
  exact T.contDiff.comp (f:=fun z i j => A z i j) (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j)

theorem smooth_slot {A : E → Matrix J J ℂ} (h : ContDiff ℝ 5 A) (i j : J) : ContDiff ℝ 5 fun z => A z i j :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp h

theorem smooth_T {A : E → Matrix J J ℂ} (h : ContDiff ℝ 5 A) : ContDiff ℝ 5 fun z => (A z)ᵀ :=
  smooth_matrix fun i j => smooth_slot h j i

theorem smooth_axes {x u : E → ℂ} (hx : ContDiff ℝ 5 x) (hu : ContDiff ℝ 5 u) :
    (ContDiff ℝ 5 fun z => rx (x z) (u z)) ∧ (ContDiff ℝ 5 fun z => ry (x z) (u z)) := by
  constructor <;> apply smooth_matrix <;> intro i j
  all_goals fin_cases i <;> fin_cases j <;> simp [rx,ry] <;> fun_prop

theorem smooth_rotation (i : Fin 4) : ContDiff ℝ 5 fun z : Plane => rot z.1 z.2 i := by
  unfold rot; split_ifs
  · exact (smooth_axes (smooth_s.comp contDiff_fst) (smooth_r.comp contDiff_fst)).1
  · exact (smooth_axes (smooth_s.comp contDiff_snd) (smooth_r.comp contDiff_snd)).2
  · exact contDiff_const
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
open Matrix HelixRank Helix.Uniform Tower Matrices PeriodicLattice Helix Topology FlatMode

/-- Each changed incidence coefficient is smooth in the mesh-scaled angles. -/
theorem turn_smooth (μ : Fin 4) (a b : Fin 3) : ContDiffAt ℝ (↑(4:ℕ)) (turnEntry μ a b) 0 := by
  unfold turnEntry; refine ContDiffAt.sub ?_ contDiffAt_const
  exact (smooth_slot (smooth_rotation μ) b.rev a.rev).contDiffAt.of_le (by norm_num)

theorem turn_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ a b, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      Jet (fun x => turnEntry μ a b (h • x)) 4 (C*h) := by
  choose c hc using fun i : Fin 4 × Fin 3 × Fin 3 => jet_exists (turn_smooth i.1 i.2.1 i.2.2)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove; refine ⟨max 0 C,le_max_left ..,fun μ a b h hp hu => ?_⟩
  have he : turnEntry μ a b 0 = 0 := sub_self _
  have hb : Jet (turnEntry μ a b) 4 (max 0 C) := (hc (μ,a,b)).mono ((hC (Set.mem_range_self _)).trans (le_max_right ..))
  simpa only [smul_zero,he,sub_zero] using
    (hb.toStep (by rw [he,norm_zero];exact zero_le_one) hp hu).change

theorem mesh_inverse (L k : ℕ) : finestMesh L k = ((L^k:ℕ):ℝ)⁻¹ := by
  simp [finestMesh, meshAt, _root_.zpow_neg, zpow_natCast]

section
variable {m : ℕ} {a : Alias m} {q : Fin 4 → Fin m → ℝ}

/-! The physical edge normalization. Its Fourier multiplier is the
inverse square root of one plus the squared gradient symbol. -/
theorem aliasChange_bound [NeZero m] (A : Type) [Fintype A] [DecidableEq A]
    (hq : Frequencies a q) : ‖aliasChange A q‖ ≤ 1 := iso_bound (mul_eq_one_comm.mp (hq.aliasChange_unitary A))

def edgeColumns (q : Fin 4 → Fin m → ℝ) : Matrix (EdgeColors m) (EdgeColors m) ℂ :=
  (m:ℝ) • (aliasChange (Fin 3 × Fin 4) q * diagonal (fun j => (scale (direction q j.2):ℂ)⁻¹))

theorem edgeColumns_eq (q : Fin 4 → Fin m → ℝ) : edgeColumns q = (m:ℝ) • (cellWeight (Fin 3 × Fin 4) q)ᴴ := by
  rw [edgeColumns,cellWeight,conjTranspose_conjTranspose]

theorem cellWeight_bound [NeZero m] (A : Type) [Fintype A] [DecidableEq A]
    (hq : Frequencies a q) : ‖cellWeight A q‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_conjTranspose,cellWeight,conjTranspose_conjTranspose]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ (aliasChange_bound _ hq) (norm_nonneg _) ?_)
  rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
  exact inv_le_one_of_one_le₀ (scale_ge _)

theorem edgeColumns_bound [NeZero m] (hq : Frequencies a q) : ‖edgeColumns q‖ ≤ m := by
  rw [edgeColumns_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity), Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_right (by positivity) (cellWeight_bound _ hq)

def divSymbol (q : Fin 4 → Fin m → ℝ) : Matrix (Fin 3 × Alias m) (EdgeColors m) ℂ :=
  Matrix.of fun i j => if i.1 = j.1.1 then if i.2 = j.2 then
    conj (direction q i.2 j.1.2) / (scale (direction q i.2):ℂ) else 0 else 0

/-- After weighting, each alias carries only a three by twelve matrix.
The mesh gain in the change of rotation cancels the column weight. -/
def incidence (q : Fin 4 → Fin m → ℝ) (x : Plane) : Matrix (Fin 3 × Alias m) (EdgeColors m) ℂ :=
  Matrix.of fun i j =>
    let d := direction q j.2; let z := ph (q j.1.2 (j.2 j.1.2))
    if i.2 = j.2 then
      (if i.1 = j.1.1 then conj (d j.1.2) / (scale d:ℂ) else 0) +
        (z⁻¹ * m / (scale d:ℂ)) * turnEntry j.1.2 i.1 j.1.1 ((m:ℝ)⁻¹ • x)
    else 0

theorem incidence_zero (q : Fin 4 → Fin m → ℝ) : incidence q 0 = divSymbol q := by
  ext ⟨a,i⟩ ⟨⟨c,μ⟩,j⟩
  by_cases h : i = j <;> simp [incidence,divSymbol,h,turnEntry]

/-- For an alias-diagonal symbol only the colour and direction indices enter
the Schur estimate, even when the two colour spaces differ. -/
theorem alias_jet {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (F : Plane → Matrix (A × Alias m) (B × Alias m) ℂ) {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hb : (Fintype.card B * C) * (Fintype.card A * C) ≤ R^2)
    (h : ∀ a b i j, Jet (fun x => F x (a,i) (b,j)) 4 (if i=j then C else 0)) : Jet F 4 R :=
  jet_schur F (fun i j => if i.2 = j.2 then C else 0) (by positivity) hr hb
    (fun _ => by simp [Fintype.sum_prod_type]) (fun _ => by simp [Fintype.sum_prod_type])
    (fun i j => h i.1 j.1 i.2 j.2)

theorem incidence_uniform : ∃ B : ℝ, ∀ {m : ℕ} [NeZero m] (q : Fin 4 → Fin m → ℝ), Jet (incidence q) 4 B := by
  obtain ⟨C,hC,hc⟩ := turn_uniform; refine ⟨6*(1+C),?_⟩; intro m _ q
  refine alias_jet _ (C:=1+C) (by positivity) (by positivity) ?_ ?_
  · simp [Fintype.card_prod]; exact le_of_eq (by ring)
  rintro a ⟨b,μ⟩ i j; by_cases h : i = j
  case neg => simpa [incidence,h] using (constant (E:=Plane) (n:=4) (0:ℂ))
  let d := direction q j
  have hd : ‖(if a = b then conj (d μ) / (scale d:ℂ) else 0)‖ ≤ 1 := by
    split
    · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (scale_pos _),div_le_one (scale_pos _)]
      exact (PiLp.norm_apply_le d μ).trans (by nlinarith [scale_sq d,scale_pos d])
    · simp
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  let c := (ph (q μ (j μ)))⁻¹ * (m:ℂ) / (scale d:ℂ)
  have hT : ‖ContinuousLinearMap.mul ℝ ℂ c‖ ≤ (m:ℝ) := by
    refine ((ContinuousLinearMap.mul ℝ ℂ).le_opNorm c).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ..)).trans ?_
    simp only [c,norm_div,norm_mul,norm_inv,ph_norm,inv_one,one_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
    exact div_le_self (by positivity) (scale_ge d)
  have ht := (hc μ a b _ (by positivity) (inv_le_one_of_one_le₀ hm)).post _ hT
  rw [show (m:ℝ) * (C * (m:ℝ)⁻¹) = C by field_simp] at ht
  simp only [incidence,of_apply,h,ite_true]; exact ((constant _).mono hd).add ht
end

section
variable {L n k : ℕ} [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (hw : TopWaves ψ) (p : TopLabel L n)

include hk hw in
theorem divRow_incidence (x : Plane) :
    let q := gridBranch (L^k) (mom _ p)
    divRow hL hn P (ψ p) x * edgeColumns q = aliasChange (Fin 3) q * incidence q x := by
  intro q
  have hc (x) : conj (ph x) = (ph x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ph_norm,one_pow,Complex.ofReal_one]
  obtain ⟨_,hφ,hr⟩ := hw.aliases hL hn p
  rw [edgeColumns,Matrix.mul_smul,← Matrix.mul_assoc]; ext ⟨a,b⟩ ⟨⟨c,μ⟩,j⟩
  have he : (divRow hL hn P (ψ p) x * aliasChange (Fin 3 × Fin 4) q) (a,b) ((c,μ),j) =
      ∑ t, divRow hL hn P (ψ p) x (a,b) ((c,μ),t) * aliasMatrix q t j := by
    rw [Matrix.mul_apply]
    simp [Fintype.sum_prod_type,aliasChange,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]
  have hh := divRow_rotated hL hn hk P (hw.at_zero p) (hφ j) (hr j) a c b μ x
  rw [Matrix.smul_apply,Matrix.mul_diagonal,he,hh,Matrix.mul_apply,mesh_inverse]
  by_cases h : a = c <;>
    simp [q,aliasChange,incidence,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,h,
      direction,FlatMode.slope,hc,Complex.real_smul,div_eq_mul_inv] <;> ring

include hk hw in
theorem divRow_edgeColumns :
    let q := gridBranch (L^k) (mom _ p)
    divRow hL hn P (ψ p) 0 * edgeColumns q = aliasChange (Fin 3) q * divSymbol q := by
  simpa only [incidence_zero] using divRow_incidence hL hn hk P hw p 0
end

open Filter
variable {L : ℕ} [NeZero L]

/-! The divergence changes by a mesh factor. This offsets the inverse
mesh factor in the edge columns. -/
theorem weightedDiv_uniform (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ C : ℝ, ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)]
      [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
      [∀ j, DecidableEq (Idx L n k j)], ∀ hn : 0 < n, 1 ≤ k →
      ∀ (P : PauliCoordinates L n k) {ψ : TopLabel L n → Vertex L n k k → ℂ}, TopWaves ψ → ∀ p : TopLabel L n,
      let W := edgeColumns (gridBranch (L^k) (mom _ p))
      Jet (fun x => divRow hL hn P (ψ p) x * W) 4 C := by
  obtain ⟨C,hC⟩ := incidence_uniform; refine ⟨2^4*1*C,?_⟩
  intro n k _ _ _ _ _ hn hk P ψ hw p W; obtain ⟨a,hq⟩ := (grid_frequencies hL k p).1
  apply (((HelixRank.constant _).mono (aliasChange_bound (Fin 3) hq)).matMul (hC _)).congr
  exact Filter.Eventually.of_forall fun x => divRow_incidence hL hn hk P hw p x
end YangMills.Construction.RunningCouplingSlope.RankTransport
end
