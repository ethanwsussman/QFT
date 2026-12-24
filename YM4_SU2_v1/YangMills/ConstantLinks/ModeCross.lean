import YangMills.ConstantLinks.RankEdgeWeight
import YangMills.ConstantLinks.RankTubeStep

noncomputable section

namespace HelixRank
open Filter Topology
open scoped Matrix.Norms.L2Operator
theorem tendsto_translate_zero {E : Type} [NormedAddCommGroup E] (x : E) :
    Tendsto (fun z => x + z) (𝓝 (0:E)) (𝓝 x) := by
  simpa using (show ContinuousAt (fun z => x + z) (0:E) by fun_prop).tendsto

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! A finite set of smooth entries gives one radius and derivative bound.
The Schur test then pays only for the number of entries in a row or column,
even if the row and column index types depend on the volume. -/
theorem finite_jet (S : Set (E → F)) (hS : S.Finite) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0:E), ∀ g ∈ S, ContDiffAt ℝ k g 0 → Jet (fun y => g (x+y)) k C := by
  let a (gi : (E → F) × ℕ) := ‖iteratedFDeriv ℝ gi.2 gi.1 0‖
  obtain ⟨B,hB⟩ := ((hS.prod (Set.finite_Iic k)).image a).bddAbove
  let C := max 0 B + 1; refine ⟨C,by unfold C; positivity, (eventually_all_finite hS).mpr ?_⟩
  intro g hg; by_cases h : ContDiffAt ℝ k g 0
  · have hb : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ Set.Iic k, ‖iteratedFDeriv ℝ i g x‖ < C := by
      refine (eventually_all_finite (Set.finite_Iic k)).mpr fun i hi => ?_; have hi' : i ≤ k := hi
      apply (h.continuousAt_iteratedFDeriv (by exact_mod_cast hi')).norm.eventually_lt_const
      have hh : ‖iteratedFDeriv ℝ i g 0‖ ≤ B := hB (Set.mem_image_of_mem a (show (g,i) ∈ S ×ˢ Set.Iic k from ⟨hg,hi⟩))
      exact lt_of_le_of_lt (hh.trans (le_max_right 0 B)) (lt_add_one _)
    filter_upwards [hb,h.eventually (by simp)] with x hx h₁ _
    refine ⟨h₁.comp_contDiffWithinAt_of_eq 0 (f := fun y => x + y)
      (contDiffAt_const.add contDiffAt_id) (add_zero x),fun i hi => ?_⟩
    simpa only [iteratedFDeriv_comp_add_left,add_zero] using! (hx i hi).le
  exact Eventually.of_forall fun _ hh => (h hh).elim

theorem finite_complex_jet (S : Set (E → ℝ)) (hS : S.Finite) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0:E), ∀ g ∈ S, ContDiffAt ℝ k g 0 → Jet (fun y => (g (x+y) : ℂ)) k C := by
  obtain ⟨C,hC,h⟩ := finite_jet _ (hS.image (fun g => fun z => (g z : ℂ))) k; refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx g hg hs
  exact hx _ (Set.mem_image_of_mem _ hg) (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hs)
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {N k : ℕ} {C : ℝ}

/-- Count the exceptions to a vanishing criterion, whether pointwise or on a neighbourhood. -/
theorem sum_le_of_sparse {ι : Type} [Fintype ι] {P : ι → Prop} (b : ι → ℝ) (hC : 0 ≤ C) (hb : ∀ i, b i ≤ C)
    (hs : ∃ s : Finset ι, s.card ≤ N ∧ ∀ i ∉ s, P i) (hz : ∀ i, P i → b i = 0) : ∑ i, b i ≤ N * C := by
  obtain ⟨s, hcard, h⟩ := hs; rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hz i (h i hi))]
  exact (Finset.sum_le_card_nsmul s b C (fun i _ => hb i)).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)

theorem sparse_jet (f : E → Matrix m n ℂ) (x : E) (hC : 0 ≤ C) (h : ∀ i j, Jet (fun y => f (x+y) i j) k C)
    (hr : ∀ i, ∃ s : Finset n, s.card ≤ N ∧ ∀ j ∉ s, ∀ᶠ z in 𝓝 x, f z i j = 0)
    (hc : ∀ j, ∃ s : Finset m, s.card ≤ N ∧ ∀ i ∉ s, ∀ᶠ z in 𝓝 x, f z i j = 0) : Jet (fun y => f (x+y)) k (N*C) := by
  classical
  let c (i : m) (j : n) := if ∀ᶠ z in 𝓝 x, f z i j = 0 then 0 else C
  have hle (i j) : c i j ≤ C := by unfold c; split <;> simp [hC]
  refine jet_schur _ c (R:=N*C) (S:=N*C) (by positivity) (by positivity) (by rw [sq]) ?_ ?_ ?_
  · exact fun i => sum_le_of_sparse (c i) hC (hle i) (hr i) fun _ h => if_pos h
  · exact fun j => sum_le_of_sparse (fun i => c i j) hC (fun i => hle i j) (hc j) fun _ h => if_pos h
  intro i j; unfold c
  split
  · rename_i hz
    have h0 : Jet (fun _ : E => (0:ℂ)) k 0 := by simpa using (constant (E:=E) (n:=k) (0:ℂ))
    exact h0.congr ((tendsto_translate_zero x).eventually hz)
  exact h i j
end HelixRank

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Matrix Filter Topology HelixRank FlatMode Tower Quiet Pauli RankTransport
variable {L n k m : ℕ} [NeZero L]

/-! First row of the complete edge saddle. The unprojected block is the
explicit cell stencil. All gauge projections act through three coordinates,
and the upper coupling is the conjugate transpose of the lower coupling. -/
def topEdges (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) : (Fin 3 × Fin 4) × Vertex L n k k ≃ Top L n k :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (le_refl k)))

section
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (ψ : Vertex L n k k → ℂ)

def edgeCoupling (x : Plane) := rectRow (topEdges hL k) (fineIndex hL hn k) (fineMap P (links L n k x.1 x.2)) ψ

def edgeCovariance (a : ℝ) (x : Plane) :=
  rectRow (topEdges hL k) (topEdges hL k) (covariance P a (links L n k x.1 x.2)) ψ

def stencilRow (x : Plane) := reindex (paletteCell _).symm (paletteCell _).symm
    (cellRow hL hn ψ (bareEdge hL (finestMesh L k*x.1) (finestMesh L k*x.2)))

theorem edge_adjoint (x : Plane)
    (hs : let W := quietPoint (links L n k x.1 x.2); IsShiftedGaugeMap W (shiftedGaugeMap W))
    {w : TopLabel L n → Vertex L n k k → ℂ} (hw : TopWaves w) (q : TopLabel L n) :
    let U := links L n k x.1 x.2
    rectRow (fineIndex hL hn k) (topEdges hL k) (fineMap P U)ᵀ (w q) = (edgeCoupling hL hn P (w q) x)ᴴ := by
  intro U
  have hp : shiftedCells (topEdges hL k) (fineIndex hL hn k) ((fineMap P U).map Complex.ofReal) := by
    intro i j t s; have e := map_shift hL hn P hs i j 0 s t
    rw [zero_add] at e; exact congrArg Complex.ofReal e
  unfold edgeCoupling
  rw [rect_wave,rect_wave,← waveRow_adjoint hp (hw.conj_neg hL hn q)]; congr 1

variable (q : Fin 4 → Fin (L^k) → ℝ)

def weightedStencil (x : Plane) := (edgeColumns q)ᴴ * stencilRow hL hn ψ x * edgeColumns q

def weightedCoupling (x : Plane) := edgeCoupling hL hn P ψ x * edgeColumns q
end

theorem physical_cell (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) : ∀ᶠ x : Plane in 𝓝 0,
    ∀ [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)] [∀ j, DecidableEq (Idx L n k j)]
      (P : PauliCoordinates L n k) (a : ℝ) {ψ : TopLabel L n → Vertex L n k k → ℂ}, TopWaves ψ →
    ∀ q : TopLabel L n,
      let R := vertexRow hL hn (ψ q) x; let Z := R * divRow hL hn P (ψ q) x
      let C := edgeCoupling hL hn P (ψ q) x
      blockRow (edgeIndex hL hn k) (ψ q) (realEdge P a x) =
        fromBlocks (stencilRow hL hn (ψ q) x - residualFactor R Z * Z)
          Cᴴ C (-edgeCovariance hL P (ψ q) a x) := by
  filter_upwards [maps_near hL hn hk] with x hm _ _ _ _ P a ψ hw q
  intro R Z C
  let G := blockRow (edgeIndex hL hn k) (ψ q) (realEdge P a x); let U := links L n k x.1 x.2
  have h11 : G.toBlocks₁₁ = stencilRow hL hn (ψ q) x - residualFactor R Z * Z := by
    change rectRow (fineIndex hL hn k) (fineIndex hL hn k) (fineMatrix P U) (ψ q) = _
    rw [fineMatrix_factor,rect_sub,bare_row hL hn hk,projected_cell hL hn hk P x hm.mean_apply hw q] <;> rfl
  have h12 : G.toBlocks₁₂ = Cᴴ := edge_adjoint hL hn P x hm.shifted_spec hw q
  have h21 : G.toBlocks₂₁ = C := rfl
  have h22 : G.toBlocks₂₂ = -edgeCovariance hL P (ψ q) a x := by
    change rectRow (topEdges hL k) (topEdges hL k) (-covariance P a U) (ψ q) = _; ext i j
    simp only [edgeCovariance,rectRow,of_apply,Matrix.neg_apply,Complex.ofReal_neg,neg_mul, Finset.sum_neg_distrib,U]
  rw [← h11,← h12,← h21,← h22,fromBlocks_toBlocks]

/-! The one fixed change of variables on both sides of the edge row
leaves the noise covariance unchanged. -/
abbrev Axes := Fin 3 × Fin 4

def edgeChange (q : Fin 4 → Fin m → ℝ) : Matrix (slots Axes m) (slots Axes m) ℂ := fromBlocks (edgeColumns q) 0 0 1

theorem weighted_blocks (q : Fin 4 → Fin m → ℝ) {J : Type} [Fintype J] (K D : Matrix (EdgeColors m) (EdgeColors m) ℂ)
    (M : Matrix Axes (EdgeColors m) ℂ) (N : Matrix Axes Axes ℂ)
    (X : Matrix (EdgeColors m) J ℂ) (Y : Matrix J (EdgeColors m) ℂ) (h : (edgeColumns q)ᴴ * D * edgeColumns q = X * Y) :
    let W := edgeColumns q
    (edgeChange q)ᴴ * fromBlocks (K-D) Mᴴ M (-N) * edgeChange q =
      fromBlocks (Wᴴ * K * W - X * Y) (M * W)ᴴ (M * W) (-N) := by
  intro W; rw [edgeChange,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [conjTranspose_one,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    sub_zero,zero_add,Matrix.mul_one,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_mul,h,conjTranspose_mul,W]
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open Matrix Filter Topology HelixRank Tower Helix
open scoped Matrix.Norms.L2Operator

/-! The Pauli-coordinate derivative at one level, scaled for the
counting norm on positive edges. -/
abbrev EdgeIdx (L n k j : ℕ) := Fin 3 × PositiveEdge L n k j

def crossStep (L n k j : ℕ) (x : Plane) : Matrix (EdgeIdx L n k (j+1)) (EdgeIdx L n k j) ℂ := Matrix.of fun i b =>
    (L:ℝ) • pauliCoeff i.1 (meanCovariantStep (meanIterate (links L n k x.1 x.2) j) (basisForm b.1 b.2) i.2.1)

open Matrices PeriodicLattice
variable {L n k j : ℕ}

/-! A single step evaluated on four independent directional links. -/
def sampleResponse (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j < k)
    (c : PositiveEdge L n k (j+1)) (b : EdgeIdx L n k j) (v : AxisInput) : ComplexMatrix2 :=
  meanCovariantStep (sampleLinks hL hj.le v) (basisForm b.1 b.2) c.1

open Helix.CellMove Helix.Tube BlockPaths TheStatementsProvedTogether

/-! The source and target windows both fit in a single box about the source.
The same displacement bound therefore controls row and column support. -/
private abbrev StepOffset (L : ℕ) := {z // nearOrigin (7*L) z}

private def stepCount (L : ℕ) := Nat.card (StepOffset L) * Fintype.card (Fin 3 × Fin 4)
def pairPrice (L : ℕ) (C : ℝ) := stepCount L * C

private def delta (k j : ℕ) (z : StepOffset L) : FourTorus L n := (offsetSite (0 : Vertex L n k j) z.val).val

private theorem cross_vanish (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (i : EdgeIdx L n k (j+1)) (b : EdgeIdx L n k j) (h : ∀ z : StepOffset L,
    b.2.1.source.val - i.2.1.source.val ≠ delta k j z) (x : Plane) : crossStep L n k j x i b = 0 := by
  let y := i.2.1.source; let u := y.toSublattice (levelDepth k j)
  let B := basisForm b.1 b.2
  have hz (z : Fin 4 → ℤ) (hz : nearOrigin (7*L) z) (ν : Fin 4) : B (Bond.forwardFrom (offsetSite u z) ν) = 0 := by
    have he : Bond.forwardFrom (offsetSite u z) ν ≠ b.2.1 := fun e => by
      apply h ⟨z,hz⟩
      have hq : levelDepth k (j+1) ≤ levelDepth k j := by unfold levelDepth; omega
      rw [← e]
      simp only [Bond.forwardFrom,u,y,offsetSite,delta,zero_add,AddSubgroup.coe_add,
        YangMills.SharedProofs.coe_toSublattice hL.pos hq,add_sub_cancel_left]
    simp only [B,basisForm,extendOddly,if_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _),if_neg he]
  have hs : QuietWindow y B := fun z h ν => hz z (fun μ => (h μ).trans (by omega)) ν
  let μ := i.2.property.choose
  have hm : i.2.1.target - y = unitStep L n (levelDepth k (j+1)) μ := i.2.property.choose_spec
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  have ht : QuietWindow i.2.1.target B := by
    intro z hν ν; have hg := (nearOrigin.step (L:=L) μ (a:=(L:ℤ)) (by simp)).add hν
    rw [show (L:ℤ)+6*L=7*L by ring] at hg
    have hv := hz _ hg ν; rw [← offsetSite_offsetSite,offsetSite_single] at hv
    rwa [P.toSublattice_target i.2.1 μ hm]
  let V := meanIterate (links L n k x.1 x.2) j
  have hl : holLeftDifferential normalizedMean V B i.2.1 = 0 := by
    have he : i.2.1 = Bond.forwardFrom y μ := Bond.ext rfl (eq_add_of_sub_eq' hm)
    exact he.symm ▸ hs.left hL hn hj V μ
  change (L:ℝ) • pauliCoeff i.1 (meanCovariantStep V B i.2.1) = 0
  simp only [meanCovariantStep,Pi.add_apply,hl,covDiff,extendOddly,if_pos i.2.2,
    ht.drift hL hn hj V,show contourLogDrift V B i.2.1.source = 0 from hs.drift hL hn hj V,
    ComplexMatrix2.conjugateBy,mul_zero,zero_mul,sub_zero,add_zero,map_zero,smul_zero]

theorem local_schur [Fintype (PositiveEdge L n k j)] [Fintype (PositiveEdge L n k (j+1))]
    [DecidableEq (PositiveEdge L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (p : Plane → Plane) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ (i : EdgeIdx L n k (j+1)) (b : EdgeIdx L n k j),
    Jet (fun x => crossStep L n k j (p x) i b) 4 C) : Jet (fun x => crossStep L n k j (p x)) 4 (pairPrice L C) := by
  classical
  letI : Fintype (StepOffset L) := (near_finite L 7).fintype
  suffices h : Jet (fun x : Plane => crossStep L n k j (p (0+x))) 4 (stepCount L * C) by
    simpa [pairPrice] using h
  refine sparse_jet (N:=stepCount L) (fun x => crossStep L n k j (p x)) 0 hc (fun i b => by simpa using hf i b) ?_ ?_
  · intro i
    obtain ⟨S,hs,hz⟩ := index_sparse_of_map (delta (L:=L) (n:=n) k j)
      (fun b : EdgeIdx L n k j => b.2.1.source.val - i.2.1.source.val) (fun b => (b.1,b.2.property.choose))
      (fun b c h e => Prod.ext (Prod.mk.inj e).1
        (edge_tag (by simpa using congrArg (· + i.2.1.source.val) h) (Prod.mk.inj e).2))
    exact ⟨S,hs,fun b hb => Eventually.of_forall fun x => cross_vanish hL hn hj i b (hz b hb) (p x)⟩
  · intro b
    obtain ⟨S,hs,hz⟩ := index_sparse_of_map (delta (L:=L) (n:=n) k j)
      (fun i : EdgeIdx L n k (j+1) => b.2.1.source.val - i.2.1.source.val) (fun i => (i.1,i.2.property.choose))
      (fun i m h e => Prod.ext (Prod.mk.inj e).1
        (edge_tag (by simpa using congrArg (b.2.1.source.val - ·) h) (Prod.mk.inj e).2))
    exact ⟨S,hs,fun i hi => Eventually.of_forall fun x => cross_vanish hL hn hj i b (hz i hi) (p x)⟩

/-! Elementary finite families. A bounded path in any one of the tori
is evaluated using only finitely many possible letter functions. -/
structure Choices (α : Type) where
  vals : Set α
  fin : vals.Finite

namespace Choices
variable {α β γ ι : Type}

instance : Membership α (Choices α) := ⟨fun s x => x ∈ s.vals⟩

def allOf [Finite ι] (f : ι → α) : Choices α := ⟨Set.range f,Set.finite_range f⟩
theorem fromAll [Finite ι] (f : ι → α) (i : ι) : f i ∈ allOf f := Set.mem_range_self _

def pair (s : Choices α) (t : Choices β) (f : α → β → γ) : Choices γ :=
  ⟨(Function.uncurry f) '' (s.vals ×ˢ t.vals),(s.fin.prod t.fin).image _⟩

theorem fromPair {s : Choices α} {t : Choices β} {a : α} {b : β} (f : α → β → γ)
    (ha : a ∈ s) (hb : b ∈ t) : f a b ∈ pair s t f := ⟨(a,b),⟨ha,hb⟩,rfl⟩

def map (s : Choices α) (f : α → β) : Choices β := ⟨f '' s.vals,s.fin.image _⟩
theorem fromMap {s : Choices α} {x : α} (f : α → β) (hx : x ∈ s) : f x ∈ map s f := ⟨x,hx,rfl⟩

def casesOf [Finite ι] (s : ι → Choices α) : Choices α := ⟨⋃ i, (s i).vals,Set.finite_iUnion fun i => (s i).fin⟩
theorem fromCase [Finite ι] (s : ι → Choices α) (i : ι) {x : α} (h : x ∈ s i) :
    x ∈ casesOf s := Set.mem_iUnion.mpr ⟨i,h⟩

def tuples (s : Choices α) (ι : Type) [Finite ι] : Choices (ι → α) := by
  let _ := s.fin.fintype
  exact allOf fun f : ι → s.vals => fun i => (f i).val

theorem tuple [Finite ι] {s : Choices α} {f : ι → α} (h : ∀ i, f i ∈ s) : f ∈ tuples s ι := ⟨fun i => ⟨f i,h i⟩,rfl⟩

def sums [AddCommMonoid α] (s : Choices α) (m : ℕ) : Choices α := (s.tuples (Fin m)).map fun f => ∑ t, f t

theorem sum_mem [AddCommMonoid α] {s : Choices α} (S : Finset ι) (f : ι → α)
    {m : ℕ} (hm : S.card = m) (h : ∀ i ∈ S, f i ∈ s) : ∑ i ∈ S, f i ∈ s.sums m := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card S = m by simpa)
  have he : ∑ i ∈ S, f i = ∑ i : Fin m, f (e.symm i).val :=
    (S.sum_attach f).symm.trans (e.symm.sum_comp (fun i : S => f i.val)).symm
  rw [he]
  exact fromMap (fun g : Fin m → α => ∑ i, g i)
    (tuple (f := fun i => f (e.symm i).val) (fun i => h _ (e.symm i).property))

def paths [Monoid α] (s : Choices α) : ℕ → Choices α
  | 0 => allOf fun _ : Unit => (1:α)
  | n+1 =>
    let t := paths s n
    ⟨insert (1:α) (s.pair t (· * ·)).vals,(s.pair t (· * ·)).fin.insert _⟩

theorem path_mem [Monoid α] {s : Choices α} (f : ι → α) (hf : ∀ i, f i ∈ s)
    (l : List ι) (m : ℕ) (hm : l.length ≤ m) : (l.map f).prod ∈ s.paths m := by
  induction m generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm); exact ⟨(),rfl⟩
  | succ m ih =>
    cases l with
    | nil => exact Or.inl rfl
    | cons i l => exact Or.inr (fromPair (· * ·) (hf i) (ih l (Nat.le_of_succ_le_succ hm)))
end Choices
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix
open FlatMode Tower Helix.Uniform
variable {L n k : ℕ}

namespace Uniform
open Pauli InfiniteLattice PeriodicLattice RankTransport

/-! Exact multiplicities per top cell for the complete Pauli matrices,
including all intermediate noise variables. -/
abbrev Bundle (L k j : ℕ) := EdgeColors (L^(k-j))

def stepCells (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (j : ℕ) (hj : j ≤ k) :
    Bundle L k j × Vertex L n k k ≃ EdgeIdx L n k j :=
  let C : Alias (L^(k-j)) × Vertex L n k k ≃ Vertex L n k j :=
    Equiv.ofBijective _ (cell_bijective hL hn (k-j) _ _ (by unfold levelDepth; omega)
      (by unfold levelDepth; omega))
  ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) C)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL hj)))
end Uniform

abbrev LevelSlots (L k : ℕ) := Bundle L k 0 ⊕ Σ i : Fin k, Bundle L k (i+1)
abbrev SaddleSlots (L k : ℕ) := LevelSlots L k ⊕ Axes

def levelCells (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    LevelSlots L k × Vertex L n k k ≃ LevelFormIndex L n k :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (stepCells hL hn 0 (Nat.zero_le k))
    ((Equiv.sigmaProdDistrib (fun i : Fin k => Bundle L k (i+1)) _).trans
      (Equiv.sigmaCongrRight fun i => stepCells hL hn (i+1) i.isLt)))

def saddleCells (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    SaddleSlots L k × Vertex L n k k ≃ SaddlePointIndex L n k :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (levelCells hL hn k) (topEdges hL k))

def ghostCount (L k : ℕ) : ℝ := Fintype.card (slots (Fin 3) (L^k))
def saddleCount (L k : ℕ) : ℝ := Fintype.card (SaddleSlots L k)

theorem cells_card {A I : Type} [Fintype A] [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (e : A × Vertex L n k k ≃ I) : (Fintype.card I : ℝ) = (Fintype.card A : ℝ) * ((2*L^n:ℕ):ℝ)^4 := by
  let _ : NeZero L := ⟨hL.pos.ne'⟩
  let f := (Equiv.prodCongr (Equiv.refl A) (topIndex L n k)).trans e
  rw [← Fintype.card_congr f,Fintype.card_prod]; simp [TopLabel,Momentum]
end YangMills.Construction.RunningCouplingSlope.Helix


namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology HelixRank
open scoped Matrix.Norms.L2Operator
open RankTransport Choices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Only a bounded number of summands of each entry can contribute.
A single finite set therefore bounds the derivatives of all entries. -/
theorem bounded_pieces (T : Choices (E → ℝ)) (N : ℕ) (U : Set E) (hu : U ∈ 𝓝 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝
    (0:E), ∀ {ι : Type} (g : ι → E → ℝ) (S : Finset ι), S.card ≤ N → (∀ c, g c ∈ T) → (∀ c ∉ S, g c = 0) →
    ∀ f : E → ℝ, ContDiffAt ℝ 5 f 0 → (∀ y ∈ U, f y = ∑ᶠ c, g c y) → Jet (fun z => (f (x+z) : ℂ)) 5 C := by
  let H := casesOf fun r : Fin (N+1) => T.sums r.val
  obtain ⟨C,hC,hj⟩ := HelixRank.finite_complex_jet _ H.fin 5; refine ⟨C,hC,?_⟩
  filter_upwards [hj,eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 0, y ∈ U from hu)] with x hx hxU ι g S hS hg hz f hf he
  let F := ∑ c ∈ S, g c
  have hF : F ∈ H := fromCase (fun r : Fin (N+1) => T.sums r.val) ⟨S.card,by omega⟩ (sum_mem S g rfl fun i _ => hg i)
  have eq (y : E) (hy : y ∈ U) : f y = F y := by
    rw [he y hy,show F y = ∑ c ∈ S, g c y from Finset.sum_apply y S g]
    exact finsum_eq_sum_of_support_subset _ fun c hc => Classical.byContradiction fun h => hc (congrFun (hz c h) y)
  have h0 : F =ᶠ[𝓝 0] f := (show ∀ᶠ y in 𝓝 0, y ∈ U from hu).mono fun y hy => (eq y hy).symm
  apply (hx F hF (hf.congr_of_eventuallyEq h0)).congr
  filter_upwards [(tendsto_translate_zero x).eventually hxU] with z hz
  exact congrArg Complex.ofReal (eq _ hz)
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
