import YangMills.ConstantLinks.WaveCell

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology HelixRank Tower Quiet Quiet.Orbit Matrices
open scoped Matrix.Norms.L2Operator
variable {L n k : ℕ}

def actionPart (a : ℝ) (X : ChainPoint L n k) (ξ : LevelForms L n k) : ℝ := leftSecondDeriv (chainAction a) X ξ ξ

def topPart (X : ChainPoint L n k) (p : edgeFormSpace L n k k) (ξ : LevelForms L n k) : ℝ :=
  (traceFinsumPairing (restrictToPositiveEdges (p : Edge L n k k → ComplexMatrix2)) (topSecondVariation X ξ ξ)).re

def residualPart (X : ChainPoint L n k) (ξ : LevelForms L n k) : ℝ :=
  traceFinsumNorm (chainGaugeResidual X ξ.1 : Vertex L n k 0 → ComplexMatrix2) ^ 2

abbrev Part (L k : ℕ) := ∀ {n : ℕ}, ChainPoint L n k → edgeFormSpace L n k k → LevelForms L n k → ℝ

section
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
section
variable (P : PauliCoordinates L n k)

/-! Polarization of each summand of the actual gauge-fixed Hessian.
The point, multiplier and test directions use the original chart. -/
def polar (Q : LevelForms L n k → ℝ) := Matrix.of fun i j : LevelFormIndex L n k =>
    (Q (Uniform.spike P i + Uniform.spike P j) - Q (Uniform.spike P i) - Q (Uniform.spike P j)) / 2

def mainBlock (a : ℝ) (X : ChainPoint L n k) (p : edgeFormSpace L n k k) :=
  LinearMap.toMatrix' (P.formCoords.toLinearMap ∘ₗ gaugedOperator a X p ∘ₗ P.formCoords.symm.toLinearMap)

def saddleMatrix (a : ℝ) (X : ChainPoint L n k) (p : edgeFormSpace L n k k) :=
  realLift (fromBlocks (mainBlock P a X p) (axisMap P X)ᵀ (axisMap P X) 0)

variable (a : ℝ) (X : ChainPoint L n k) (p : edgeFormSpace L n k k)

/-! Assemble the three physical terms by polarization. Tracking the entire
bordered matrix avoids any elimination at nonzero multiplier. -/
theorem saddle_log : logDet (saddleMatrix P a X p) =
      Real.log |levelSaddleDet (gaugedOperator a X p) (shiftedGaugeMap X)| := by
  rw [saddleMatrix,realLift_log,
    saddle_real P.formCoords P.topFormCoords P.formCoords_pairing P.topFormCoords_pairing
      _ _ (mainBlock P a X p) (axisMap P X)]
  · intro ξ; rw [mainBlock,LinearMap.toMatrix'_mulVec]; simp
  · exact axis_apply P X

theorem main_quadratic (h : IsGaugedOperator a X p (gaugedOperator a X p)) :
    mainBlock P a X p = polar P (gaugedRightValue a X p) := by
  ext i j
  have hq := gauged_polarization P.formCoords P.formCoords_pairing h (Uniform.spike P i) (Uniform.spike P j)
  simpa only [Uniform.spike,LinearEquiv.apply_symm_apply,single_dotProduct,one_mul] using! hq

theorem polar_parts (h : IsGaugedOperator a X p (gaugedOperator a X p)) :
    (mainBlock P a X p).map Complex.ofReal = (polar P (actionPart a X)).map Complex.ofReal +
        -(polar P (topPart X p)).map Complex.ofReal + (polar P (residualPart X)).map Complex.ofReal := by
  rw [main_quadratic P a X p h]
  have he : gaugedRightValue a X p = actionPart a X - topPart X p + residualPart X := rfl
  ext i j
  simp only [polar,Matrix.of_apply,map_apply,Matrix.add_apply,Matrix.neg_apply,he,Pi.add_apply,Pi.sub_apply]
  push_cast; ring

theorem saddle_rows : saddleMatrix P a X p = fromRows (fromCols ((mainBlock P a X p).map Complex.ofReal)
    ((axisMap P X).map Complex.ofReal)ᴴ) (fromCols ((axisMap P X).map Complex.ofReal) 0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [saddleMatrix,realLift]
end

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k)

def localPolar (Q : Part L k) (w : Input L k) :=
  let X := cellPoint hL hn w; let p := (extendCell hL hn k w.2).2
  polar P (Q X p)

/-! The physical bordered matrix has a uniform fifth-order jet once its
three quadratic pieces and the shifted constraint have such jets. -/
def cellSaddle (a : ℝ) (w : Input L k) :=
  let X := cellPoint hL hn w; let p := (extendCell hL hn k w.2).2
  saddleMatrix P a X p

theorem cellSaddle_zero [NeZero L] (a : ℝ) : cellSaddle hL hn P a 0 = fullFlat P a := by
  have he : fullFlat P a = saddleMatrix P a (quietPoint (links L n k 0 0)) 0 := full_coordinates P a hL hn
  rw [he,links_zero,cellSaddle,cellPoint_zero]
  simp only [Prod.snd_zero,map_zero] <;> rfl
end

def PolarBound (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) (Q : Part L k) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, ∀ [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (P : PauliCoordinates L n k), Jet (fun y => (localPolar hL hn P Q (w+y)).map Complex.ofReal) 5 C

section
open PeriodicLattice RankTransport
/-! Locality and smoothness enter separately. A summand need not be
smooth away from the actual input configurations. -/

def PolarRegular (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) (Q : Part L k) : Prop := ∀ n : ℕ, ∀ hn : 0 <
    n, ∀ ξ : LevelForms L n k, ContDiffAt ℝ 5 (fun w => Q (cellPoint hL hn w) (extendCell hL hn k w.2).2 ξ) 0
variable {ι : ℕ → Type}

def CountSite (s : Shifts L) (site : ∀ n, ι n → FourTorus L n) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, 0 < n → ∀ y : FourTorus L n, ∃ S : Finset (ι n), S.card ≤ N ∧ ∀ c ∉ S, Away s y (site n c)

def PolarPieces (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) (Q : Part L k)
    (s : Shifts L) (T : Choices (Input L k → ℝ)) (site : ∀ n, ι n → FourTorus L n) : Prop :=
  ∃ U ∈ 𝓝 (0 : Input L k), ∀ n : ℕ, ∀ hn : 0 < n,
    ∀ [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k) (i j : LevelFormIndex L n k),
      ∃ g : ι n → Input L k → ℝ, (∀ c, g c ∈ T) ∧
        (∀ c, Away s (inputSite i) (site n c) ∨ Away s (inputSite j) (site n c) → g c = 0) ∧
        ∀ w ∈ U, localPolar hL hn P Q w i j = ∑ᶠ c, g c w

open Choices
variable {s : Shifts L}

/-! The polarized matrix is supported on the difference of two copies
of the same finite displacement set. This controls both the row and
column sums of its operator derivatives. -/
theorem away_split {u v t : FourTorus L n} (h : Away (s.pair s (· - ·)) u v) : Away s u t ∨ Away s v t := by
  by_contra! he; unfold Away at he; push Not at he
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := he; apply h _ (fromPair (· - ·) ha hb)
  rw [Pi.sub_apply,← ea,← eb]; abel

/-- Transfer a count of geometric exceptions to a support bound. -/
theorem support_bound {I : Type} {r t : ℕ} {A B : I → Prop} (h : ∃ S : Finset I, S.card ≤ r ∧ ∀ i ∉ S, A i) (hr : r ≤ t)
    (hab : ∀ i, A i → B i) : ∃ S : Finset I, S.card ≤ t ∧ ∀ i ∉ S, B i := by
  obtain ⟨S,hs,ha⟩ := h; exact ⟨S,hs.trans hr,fun i hi => hab i (ha i hi)⟩

theorem polar_bound {hL : Conventions.IsAdmissibleBlockingFactor L}
    {Q : Part L k} {T : Choices (Input L k → ℝ)} {site : ∀ n, ι n → FourTorus L n}
    (hr : PolarRegular hL k Q) (hc : CountSite s site) (hp : PolarPieces hL k Q s T site) : PolarBound hL k Q := by
  obtain ⟨N,hN⟩ := hc
  obtain ⟨U,hU,hP⟩ := hp
  obtain ⟨C,hC,h⟩ := bounded_pieces T N U hU
  let r := s.pair s (· - ·)
  let R := r.vals.ncard * ((k+1)*12); refine ⟨R*C,by positivity,?_⟩
  filter_upwards [h,eventually_mem_nhds_iff.mpr hU] with x hx hu n hn _ _ _ P
  let F := localPolar hL hn P Q; let M (y : Input L k) := (F y).map Complex.ofReal
  have hz (i j : LevelFormIndex L n k) (ha : Away r (inputSite i) (inputSite j)) : ∀ᶠ z in 𝓝 x, M z i j = 0 := by
    obtain ⟨g,_,hs,he⟩ := hP n hn P i j; have hg (c) : g c = 0 := hs c (away_split ha)
    filter_upwards [hu] with z hz
    change (↑(localPolar hL hn P Q z i j) : ℂ) = 0; simp [he z hz,hg]
  refine sparse_jet M x (N:=R) hC ?_ (fun i => support_bound (level_out_sparse k r (inputSite i)) le_rfl (hz i))
    (fun j => support_bound (level_sparse k r (inputSite j)) le_rfl (fun i => hz i j))
  intro i j; obtain ⟨g,hg,hz,he⟩ := hP n hn P i j
  obtain ⟨S,hs,ha⟩ := hN n hn (inputSite i); have hd := hr n hn
  exact hx g S hs hg (fun c h => hz c (Or.inl (ha c h))) _
    ((((hd (Uniform.spike P i + Uniform.spike P j)).sub (hd (Uniform.spike P i))).sub
      (hd (Uniform.spike P j))).div_const 2) he
end

section
open FlatMode PeriodicLattice RankTransport Helix.Uniform
variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)] (P : PauliCoordinates L n k)
variable [∀ j, DecidableEq (PositiveEdge L n k j)]

theorem residual_polar (X : ChainPoint L n k) (i j : LevelFormIndex L n k) : polar P (residualPart X) i j =
      Quiet.lower P (residual X (spike P i)) ⬝ᵥ Quiet.lower P (residual X (spike P j)) := by
  let R := (Quiet.lower P).comp (residual X)
  let B : LinearMap.BilinForm ℝ (LevelForms L n k) := (dotProductBilin ℝ ℝ).compl₁₂ R R
  have hs : B.IsSymm := ⟨fun x y => dotProduct_comm (R x) (R y)⟩
  have hd (x) : B x x = residualPart X x := (Quiet.lower_square P (residual X x)).symm
  simpa only [hd] using! (hs.polarization (spike P i) (spike P j)).symm
end

open PeriodicLattice TheStatementsProvedTogether Helix.Uniform
local notation "M" => ComplexMatrix2
local notation "I" => LevelFormIndex L n k
local notation "V" => LevelForms L n k

/-! Reading a Pauli coordinate at one form slot. -/
noncomputable def pickForm (u : LevelValues L n k) : I → M
  | .inl b => u.1 b.2.1
  | .inr b => u.2 b.1 b.2.2.1

noncomputable def pickAxis : I → Fin 3
  | .inl b => b.1
  | .inr b => b.2.1
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] (P : PauliCoordinates L n k)

theorem pick_coord (ξ : V) (c : I) : P.formCoords ξ c = (pauliCoeff (pickAxis c) (pickForm (formValues ξ) c)).re := by
  rcases c with b|b
  · exact congrArg Complex.re (P.formCoords_base ξ b).symm
  · exact congrArg Complex.re (P.formCoords_level ξ b.1 b.2).symm
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
