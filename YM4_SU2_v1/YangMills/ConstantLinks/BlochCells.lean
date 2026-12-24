import YangMills.ConstantLinks.ModePull
import YangMills.ConstantLinks.WilsonSymbol

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Quiet
open Matrix Tower Matrices

section
variable {L n k : ℕ} [∀ j, Fintype (PositiveEdge L n k j)]
  [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]

/-! The gauge correction factors through one three-color field on the
top lattice. R is the actual iterated average. No isometry identity
for R is used. -/
abbrev TopColor (L n k : ℕ) := Fin 3 × Vertex L n k k
def upper (P : PauliCoordinates L n k) : vertexFunctionSpace L n k k →ₗ[ℝ] (TopColor L n k → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : GhostCoordIndex L n k => ℝ) (.inr i)).comp
    (P.ghostCoords.toLinearMap ∘ₗ LinearMap.inr ℝ _ _)

theorem upper_pair (P : PauliCoordinates L n k) (x y : vertexFunctionSpace L n k k) :
    upper P x ⬝ᵥ upper P y = (traceFinsumPairing x.val y.val).re := (P.upper_pairing (0,x) (0,y)).symm

end

variable {L n k : ℕ}

/-! Before the gauge projection the fine form has a local Wilson stencil. -/
def unprojected (U : Field L n k) (b : edgeFormSpace L n k 0) : ℝ :=
  Tower.leftSecondDeriv (plaquetteAction L n k) U b b + traceFinsumNorm (covDiffRealTranspose L n k U b).val ^ 2

theorem residual_add (U : Field L n k) (b c : edgeFormSpace L n k 0) :
    gaugeSliceResidual U (b+c) = gaugeSliceResidual U b + gaugeSliceResidual U c := by
  simp only [gaugeSliceResidual,map_add,smul_add]; abel
variable [∀ j, Fintype (PositiveEdge L n k j)]
  [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]

def basisFine (P : PauliCoordinates L n k) (i : Fine L n k) := (P.formCoords.symm (Sum.elim (Pi.single i 1) 0)).1

def unprojectedMatrix (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ :=
  Matrix.of fun i j => (unprojected U (basisFine P i + basisFine P j) -
    unprojected U (basisFine P i) - unprojected U (basisFine P j))/2

/-- The projection changes only the Gram matrix of the divergence. -/
def defect (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ :=
  let D := fun i => lower P (covDiffRealTranspose L n k U (basisFine P i))
  let G := fun i => lower P (gaugeSliceResidual U (basisFine P i))
  Matrix.of fun i j => D i ⬝ᵥ D j - G i ⬝ᵥ G j

theorem fineMatrix_factor (P : PauliCoordinates L n k) (U : Field L n k) :
    fineMatrix P U = unprojectedMatrix P U - defect P U := by
  ext i j
  have h : (Sum.elim (Pi.single i (1:ℝ) + Pi.single j 1) 0 : LevelFormIndex L n k → ℝ) =
      Sum.elim (Pi.single i 1) 0 + Sum.elim (Pi.single j 1) 0 := funext fun z => by
    cases z <;> simp only [Pi.add_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,add_zero]
  simp only [fineMatrix,of_apply,h,map_add,Prod.fst_add,Matrix.sub_apply]
  change (fineForm U (basisFine P i + basisFine P j) - fineForm U (basisFine P i) - fineForm U (basisFine P j))/2 = _
  simp only [fineForm,unprojectedMatrix,unprojected,defect,of_apply,lower_square P,
    residual_add,map_add,add_dotProduct,dotProduct_add]
  rw [dotProduct_comm (lower P (gaugeSliceResidual U (basisFine P j)))
    (lower P (gaugeSliceResidual U (basisFine P i))), dotProduct_comm
    (lower P (covDiffRealTranspose L n k U (basisFine P j))) (lower P (covDiffRealTranspose L n k U (basisFine P i)))]
  ring
end YangMills.Construction.RunningCouplingSlope.Quiet

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Tower Matrix
variable {L n k : ℕ}
section
open Filter Topology HelixRank InfiniteLattice
open scoped Matrix.Norms.L2Operator
variable {C a : ℝ}

/-! The comparison now follows from pointwise matrix actions. There are
no determinant identities, Taylor coefficients or summation identities
in the hypotheses. Bulk masses and the six-dimensional symbol are fixed. -/
def realLift {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) := Complex.ofRealHom.mapMatrix A
theorem realLift_log {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    logDet (realLift A) = Real.log |A.det| := by rw [logDet,realLift,← RingHom.map_det]; simp

theorem grid_change {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) (B : AmbientSpace → Plane → ℝ) (x : Plane) :
    gridEnergy u (B ∘ mom u) x = gridEnergy v (B ∘ mom v) x := by subst v; rfl
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]

def realGhost (P : PauliCoordinates L n k) (x : Plane) :=
  realLift (Quiet.ghostReal P (quietPoint (links L n k x.1 x.2)))

def realEdge (P : PauliCoordinates L n k) (a : ℝ) (x : Plane) :=
  let U := links L n k x.1 x.2
  realLift (Quiet.edgeBlock P a U (Quiet.fineMatrix P U))

omit [DecidableEq (GhostCoordIndex L n k)] in
theorem realEdge_ne (P : PauliCoordinates L n k) (x : Plane) (h : (realEdge P a x).det ≠ 0) :
    Quiet.edgeDet P a x ≠ 0 := by
  unfold realEdge realLift at h; dsimp only at h; rw [← RingHom.map_det] at h
  exact fun hz => h ((congrArg Complex.ofRealHom hz).trans (map_zero _))

theorem reduced_lift (P : PauliCoordinates L n k) (a : ℝ) (x : Plane) :
    (logDet (realGhost P x) - logDet (realEdge P a x)/2) / ((2*L^n : ℕ):ℝ)^4 = Quiet.reducedEnergy P a x.1 x.2 := by
  unfold realGhost realEdge
  dsimp only
  rw [realLift_log,realLift_log]; rfl

theorem energy_of_actions [NeZero L] {r : ℕ} (hr : L^k = 2*r+1)
    (ha : 0 < a) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (g : Momentum (2*L^n) → Ghost C) (e : Momentum (2*L^n) → HelixRank.Edge C)
    {U : Stencil} (hd : MatrixActions (2*L^n) r (realGhost P) (realEdge P a) g e U) :
    ∃ c, (fun x : Plane => energy a L k n x.1 x.2) =ᶠ[𝓝 0]
      (fun x => c + (gridEnergy (2*L^(n+k)) ((fun q => WilsonJacobi.physical ((L:ℝ)^k)⁻¹ (U q)) ∘ mom _) x +
        gridEnergy (2*L^n) (fiberEnergy g e) x)) := by
  obtain ⟨c,h⟩ := hd.readout
  let w := ((Fintype.card (Quiet.Noise L n k) : ℝ) * Real.log a / 2) / ((2 * L ^ n : ℕ) : ℝ)^4; refine ⟨c-w, ?_⟩
  filter_upwards [h,(Quiet.link_energy hL hn ha P)] with x hx hy
  have he := hx.2.2; rw [reduced_lift] at he
  have hs : 2*L^(n+k) = 2*L^n*(2*r+1) := by rw [pow_add,hr,mul_assoc]
  rw [hy (realEdge_ne P x hx.1),he,grid_change hs,
    show (L : ℝ)^k = (↑(2*r+1:ℕ):ℝ) by rw [← hr,Nat.cast_pow]]
  exact (sub_add_eq_add_sub ..).symm
end

section
open FlatMode PeriodicLattice TheStatementsProvedTogether

/-! Real v186 ghost and edge coordinates indexed by a cell variable
and a top site. Every fine site occurs exactly once, with the same
centered site representative used in the local Parseval identity. -/
theorem cell_bijective (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (k : ℕ) (i i' : ℤ) (hi : -(n : ℤ) ≤ i) (he : i' = i + k) : Function.Bijective
    (fun x : Alias (L^k) × Site L n i => offsetSite (x.2.toSublattice i') (digit x.1)) := by
  subst i'; have hb := block_bij hL.1 ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).2 i k hi)
  have hc := (torus_block_partition_properties L n hL hn i k 0 hi).2.1
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨s,y⟩ ⟨t,z⟩ h; change refinedOffsetSite k y (digit s) = refinedOffsetSite k z (digit t) at h
    have hy := (hb y).mapsTo (Set.mem_univ s)
    have hz := (hb z).mapsTo (Set.mem_univ t)
    rw [Function.comp_apply, ← h] at hz
    obtain rfl : y = z := (hc _ hy.2).unique hy hz
    exact Prod.ext ((hb y).injOn (Set.mem_univ s) (Set.mem_univ t) h) rfl
  · obtain ⟨y,hy⟩ := (hc x x.property).exists
    obtain ⟨s,_,h⟩ := (hb y).surjOn (show x ∈ sitesIn (refinedBlock k y) from hy); exact ⟨(s,y),h⟩

def cellIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    Alias (L^k) × Vertex L n k k ≃ Vertex L n k 0 :=
  Equiv.ofBijective _ (cell_bijective hL hn k _ _ (by unfold levelDepth; omega) (by unfold levelDepth; omega))

abbrev slots (A : Type) (m : ℕ) := (A × Alias m) ⊕ A

def siteIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (A : Type) :
    slots A (L^k) × Vertex L n k k ≃ (A × Vertex L n k 0 ⊕ A × Vertex L n k k) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl A) (cellIndex hL hn k))) (Equiv.refl _))

def ghostIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    slots (Fin 3) (L^k) × Vertex L n k k ≃ GhostCoordIndex L n k := siteIndex hL hn k _

def edgeIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : slots (Fin 3 × Fin 4)
    (L^k) × Vertex L n k k ≃ (Quiet.Fine L n k ⊕ Quiet.Top L n k) := (siteIndex hL hn k _).trans
    (Equiv.sumCongr ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (Nat.zero_le k))))
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (le_refl k)))))

open Filter Topology HelixRank
variable [NeZero L]

/-! A single row of physical cells determines each reduced determinant.
The only changes of coordinates left to supply act inside one block,
so their dimension is independent of the number of top sites. -/
theorem TopWaves.unit_norm {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (p : TopLabel L n) (t : Vertex L n k k) : ‖ψ p t‖ = 1 := by
  obtain ⟨z,hz⟩ := ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k)
    (by unfold levelDepth;omega)).1 0 t
  simp [hz,h.shift,h.at_zero,norm_prod,norm_zpow,ph_norm]

theorem TopWaves.multiplicative {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (p : TopLabel L n) (x y : Vertex L n k k) : ψ p (x+y) = ψ p x * ψ p y := by
  have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k)
    (by unfold levelDepth;omega)
  obtain ⟨z,rfl⟩ := hc.1 0 x
  rw [show offsetSite 0 z + y = offsetSite y z by simp [offsetSite,add_comm],
    h.shift,h.shift,h.at_zero,mul_one]

/-- Shifting one site separates distinct momenta. This Gram identity
gives both the determinant split and Parseval with the same waves. -/
theorem TopWaves.gram {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    let F := Matrix.of fun x p => ψ p (topIndex L n k x)
    Fᴴ * F = (Fintype.card (TopLabel L n) : ℝ) • (1 : Matrix _ _ ℂ) := by
  intro F; ext p q
  simp only [Matrix.mul_apply,F,Matrix.conjTranspose_apply,of_apply,
    Matrix.smul_apply,Matrix.one_apply,Complex.real_smul,Complex.star_def]
  by_cases he : p = q
  · subst q; simp [mul_comm (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit_norm hL hn]
  rw [ite_eq_right he,mul_zero]; obtain ⟨μ,hμ⟩ := mom_separate he
  let e := topIndex L n k; let u := unitStep L n (levelDepth k k) μ
  let σ := e.trans ((Equiv.addRight u).trans e.symm)
  have hs (x r : TopLabel L n) : ψ r (e (σ x)) = ph (mom _ r μ) * ψ r (e x) := by
    have hx : e (σ x) = offsetSite (e x) (fun ν => if ν = μ then 1 else 0) := by simp [σ,offsetSite,ite_smul,u]
    rw [hx,h.shift,Fintype.prod_eq_single μ]
    · simp
    · intro ν hn; simp [hn]
  let f := fun x => starRingEnd ℂ (ψ p (e x)) * ψ q (e x)
  have ht : ph (mom _ p μ) * ∑ x, f x = ph (mom _ q μ) * ∑ x, f x := by
    conv_lhs => rw [← Equiv.sum_comp σ f]
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp only [f,hs,map_mul]
    rw [← mul_assoc,← mul_assoc (ph _) (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,ph_norm,
      one_pow,Complex.ofReal_one,one_mul,mul_left_comm]
  exact (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr ht))).resolve_left
    (sub_ne_zero.mpr hμ)

theorem TopWaves.split [Fintype (Vertex L n k k)] {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {I H : Type} [Fintype H] [DecidableEq H] {u : H × Vertex L n k k ≃ I}
    {A : Plane → Matrix I I ℂ} (hp : ∀ᶠ x in 𝓝 0, PeriodicRows u (A x))
    (S T : TopLabel L n → Tile H) (hu : ∀ p, IsUnit (S p) ∧ IsUnit (T p)) :
    Splits A (fun p x => S p * blockRow u (ψ p) (A x) * T p) :=
  split_by_row (topIndex L n k) u ψ (fourier_unit (h.gram hL hn)) (h.multiplicative hL hn) S T hu hp
end

section
open HelixRank
variable {A B C J K S : Type} [AddCommGroup S] [Fintype S]

/-! Fourier coefficients of a rectangular real block. -/
def rectRow (u : A × S ≃ J) (v : B × S ≃ K) (X : Matrix J K ℝ) (ψ : S → ℂ) : Matrix A B ℂ :=
  Matrix.of fun i j => ∑ t, (X (u (i,0)) (v (j,t)) : ℂ) * ψ t

def shiftRows (u : A × S ≃ J) (v : B × S ≃ K) (X : Matrix J K ℝ) :=
  ∀ i j t s, X (u (i,t)) (v (j,s+t)) = X (u (i,0)) (v (j,s))

theorem rect_sub (u : A × S ≃ J) (v : B × S ≃ K) (X Y : Matrix J K ℝ) (ψ : S → ℂ) :
    rectRow u v (X-Y) ψ = rectRow u v X ψ - rectRow u v Y ψ := by
  ext i j; simp only [rectRow,Matrix.sub_apply,of_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
end

open FlatMode Quiet
variable [NeZero L] [∀ j, Fintype (PositiveEdge L n k j)]
  [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]

/-! Exactly three top colors intervene in the first-row correction at
each momentum if the averaged divergence commutes with translation. -/
abbrev EdgeColors (m : ℕ) := (Fin 3 × Fin 4) × Alias m
def fineIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    EdgeColors (L^k) × Vertex L n k k ≃ Quiet.Fine L n k :=
  ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (cellIndex hL hn k))).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (Nat.zero_le k))))
end YangMills.Construction.RunningCouplingSlope.Helix
end
