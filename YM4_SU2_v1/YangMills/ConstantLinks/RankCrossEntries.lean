import YangMills.ConstantLinks.ModeCross

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.RankTransport.Cross
open Matrix Filter Topology Tower PeriodicLattice Matrices TheStatementsProvedTogether Choices
open ContourMeanDerivative
variable {L n k j : ℕ}
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)

/-! Block sums preserve finite families over any input type. -/
include hL hn hj in
theorem block_sum {α : Type} {s : Choices (α → ComplexMatrix2)} (y : Vertex L n k (j+1))
    (f : Vertex L n k j → α → ComplexMatrix2) (hf : ∀ x ∈ sitesInBlock (levelDepth k j) y, f x ∈ s) :
    (fun a => ∑ᶠ x ∈ sitesInBlock (levelDepth k j) y, f x a) ∈ s.sums (L^4) := by
  obtain ⟨hs,he⟩ := BlockPaths.block_count torus_block_paths hL hn hj y
  have heq : (fun a => ∑ᶠ x ∈ sitesInBlock (levelDepth k j) y, f x a) =
      ∑ᶠ x ∈ sitesInBlock (levelDepth k j) y, f x := funext fun a => by
    simp only [finsum_mem_eq_finite_toFinset_sum _ hs,Finset.sum_apply]
  rw [heq,finsum_mem_eq_finite_toFinset_sum _ hs]
  exact sum_mem _ _ ((Set.ncard_eq_toFinset_card _ hs).symm.trans he) fun i hi => hf i ((hs.mem_toFinset).mp hi)
end YangMills.Construction.RunningCouplingSlope.RankTransport.Cross

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology Tower PeriodicLattice Matrices TheStatementsProvedTogether
open RankTransport Choices ContourMeanDerivative TrivialFieldRescaledRelations Helix.Uniform
variable {L n k j : ℕ} {E : Type}
local notation "M" => ComplexMatrix2

section
variable {s t : Choices (E → M)} {U : E → Tower.Edge L n k j → M}

/-! Finitely many full functions of the ambient parameter suffice to
evaluate every ordered contour in any volume. -/
theorem path_mem (hu : ∀ b, (fun w => U w b) ∈ s) (l : List (Tower.Edge L n k j))
    {m : ℕ} (hl : l.length ≤ m) : (fun w => pathHolonomy (U w) l) ∈ s.paths m := by
  have he : (fun w => pathHolonomy (U w) l) = (l.map fun b w => U w b).prod := funext fun w => by
    rw [Pi.list_prod_apply,List.map_map] <;> rfl
  rw [he]; exact Choices.path_mem _ hu _ _ hl

def contourSet (L : ℕ) (s : Choices (E → M)) : Choices (E → M) :=
  let t := s.paths (2*L)
  (t.pair t (· * ·)).pair t fun f g w => f w * (g w)⁻¹

def meanScale (L : ℕ) (f : E → M) : E → M := fun w => ((1/24:ℂ)*inverseFourthPowerWeight L) • f w

def meanSet (L : ℕ) (s : Choices (E → M)) : Choices (E → M) :=
  ((((contourSet L s).tuples (Equiv.Perm (Fin 4))).map (fun f w => ∑ σ, f σ w)).sums (L^4)).map (meanScale L)

def normalize (f : E → M) : E → M := fun w => ((f w).det ^ (1/2:ℂ))⁻¹ • f w
def normalizedSet (L : ℕ) (s : Choices (E → M)) : Choices (E → M) := (meanSet L s).map normalize

theorem mean_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) (hu : ∀ b,
    (fun w => U w b) ∈ s) (c : PositiveEdge L n k (j+1)) : (fun w => contourMean (U w) c.1) ∈ meanSet L s := by
  refine fromMap (meanScale L) (Cross.block_sum hL hn hj c.1.source
    (fun x w => ∑ σ : Equiv.Perm (Fin 4), contourHolonomy (U w) c.1 x σ) (@fun x hx => ?_))
  refine fromMap (fun f : Equiv.Perm (Fin 4) → E → M => fun w => ∑ σ, f σ w)
    (tuple (f := fun σ w => contourHolonomy (U w) c.1 x σ) (fun σ => ?_))
  have step := (torus_block_paths L n k hL.1 hL.2 hn j hj).2 c.1 c.2 x hx
  have leg := leg_geometry (k:=k) torus_block_paths hL hn hj; have ha := path_mem hu _ (leg c.1.source x hx σ).1
  have hb := path_mem hu (crossingPath c.1 x) (m := 2*L) (by rw [step.2.2]; omega)
  have hc := path_mem hu _ (leg c.1.target (shiftAcross c.1 x) step.1 σ).1
  exact fromPair (fun f g w => f w * (g w)⁻¹) (fromPair (· * ·) ha hb) hc

theorem normalized_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (hu : ∀ b, (fun w => U w b) ∈ s) (c : PositiveEdge L n k (j+1)) :
    (fun w => normalizedMean (U w) c.1) ∈ normalizedSet L s := fromMap normalize (mean_mem hL hn hj hu c)
variable {V : E → Vertex L n k j → M}

/-! Finite alphabets are stable under logarithmic mean contours
and the corresponding adjoint cube averages. -/
def legSet (L : ℕ) (s : Choices (E → M)) : Choices (E → M) := ((s.paths (2*(L-1))).tuples (Equiv.Perm (Fin 4))).map
    fun f w => anchorMean (fun i => f i w)

theorem leg_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (hu : ∀ b, (fun w => U w b) ∈ s) (y : Vertex L n k (j+1)) (x : Vertex L n k j)
    (hx : x ∈ sitesInBlock (levelDepth k j) y) : (fun w => anchorMeanContourHolonomy (U w) y x) ∈ legSet L s := by
  refine fromMap (fun f : Equiv.Perm (Fin 4) → E → M => fun w => anchorMean (fun i => f i w))
    (tuple (s := s.paths (2*(L-1))) (f := fun σ w => contourHolonomies (U w) y x σ) ?_)
  exact fun σ => path_mem hu (orderedContour y x σ) ((((torus_block_paths L n k hL.1 hL.2 hn j hj).1 y).2 x hx).1 σ)

def avgSet (L : ℕ) (s t : Choices (E → M)) : Choices (E → M) :=
  (((legSet L s).pair t (fun f g w => ComplexMatrix2.conjugateBy (f w) (g w))).sums (L^4)).map
    (fun f w => inverseFourthPowerWeight L • f w)

theorem avg_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (hu : ∀ b, (fun w => U w b) ∈ s) (hv : ∀ y, (fun w => V w y) ∈ t) (y : Vertex L n k (j+1)) :
    (fun w => adjointCubeAverage (U w) (V w) y) ∈ avgSet L s t := by
  have hh (x : Vertex L n k j) (hx : x ∈ sitesInBlock (levelDepth k j) y) :=
    fromPair (fun f g w => ComplexMatrix2.conjugateBy (f w) (g w)) (leg_mem hL hn hj hu y x hx) (hv x)
  have hs := Cross.block_sum hL hn hj y (fun x w =>
      ComplexMatrix2.conjugateBy (anchorMeanContourHolonomy (U w) y x) (V w x)) hh
  exact fromMap (fun f : E → M => fun w => inverseFourthPowerWeight L • f w) hs
end

section
local notation "I" => LevelFormIndex L n k

/-! Coordinate spikes have a single source site and one of finitely
many matrix values at each edge. -/
def inputSite : I → FourTorus L n
  | .inl b => b.2.1.source.val
  | .inr p => p.2.2.1.source.val

def spikeSet (E : Type) : Choices (E → M) := allOf fun f _ => spikeValue f

variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k) (i : LevelFormIndex L n k)

theorem base_zero (c : PositiveEdge L n k 0) (h : inputSite i ≠ c.1.source.val) : (spike P i).1.val c.1 = 0 := by
  rw [spike_base]
  have e (a : Fin 3) : (Sum.inl (a,c) : I) ≠ i := fun eq => h (congrArg inputSite eq.symm); simp [spikeValue,e]

theorem part_zero (r : Fin k) (c : PositiveEdge L n k (r+1)) (h : inputSite i ≠ c.1.source.val) :
    ((spike P i).2 r).val c.1 = 0 := by
  rw [spike_part]
  have e (a : Fin 3) : (Sum.inr ⟨r,(a,c)⟩ : I) ≠ i := fun eq => h (congrArg inputSite eq.symm)
  simp [spikeValue,e]
end

/-! A real left derivative can be read off a pair of finite families
even before verifying smoothness at the actual cell point. -/
def oriented (s : Choices (E → M)) : Choices (E → M) :=
  ⟨s.vals ∪ ((fun f : E → M => fun w => (f w)⁻¹) '' s.vals),s.fin.union (s.fin.image _)⟩

theorem oriented_mem {s : Choices (E → M)} {U : E → PositiveEdge L n k j → M} (hu : ∀ c, (fun w => U w c) ∈ s)
    (b : Tower.Edge L n k j) : (fun w => fieldOfPositiveValues (U w) b) ∈ oriented s := by
  by_cases h : b.IsPositivelyOriented
  · simp only [fieldOfPositiveValues, dif_pos h]; exact Or.inl (hu ⟨b,h⟩)
  have ho := Bond.opposite_isPositivelyOriented h
  simp only [fieldOfPositiveValues,dif_neg h,dif_pos ho]; exact Or.inr ⟨_,hu ⟨b.opposite,ho⟩,rfl⟩

theorem oriented_twist_mem {s : Choices (E → M)} {U X : E → Tower.Edge L n k j → M}
    (hu : ∀ c : PositiveEdge L n k j, (fun w => ComplexMatrix2.matExp (Complex.I • X w c.1) * U w c.1) ∈ s)
    (b : Tower.Edge L n k j) : (fun w => expTwist (X w) (U w) b) ∈ oriented s := by
  simp only [← Tower.RealLinearMaps.fieldOfPositiveValues_exp_mul]
  exact oriented_mem (U := fun w c => ComplexMatrix2.matExp (Complex.I • X w c.1) * U w c.1) hu b

def twistSet (s t : Choices (E → M)) : Choices (E × ℂ → M) :=
  oriented (s.pair t fun f g (w : E × ℂ) => ComplexMatrix2.matExp (Complex.I • (w.2 • g w.1)) * f w.1)

variable {s t : Choices (E → M)} {U X : E → Tower.Edge L n k j → M}

theorem twist_mem (hu : ∀ c : PositiveEdge L n k j, (fun w => U w c.1) ∈ s)
    (hx : ∀ c : PositiveEdge L n k j, (fun w => X w c.1) ∈ t)
    (b : Tower.Edge L n k j) : (fun w : E × ℂ => expTwist (w.2 • X w.1) (U w.1) b) ∈ twistSet s t := by
  refine oriented_twist_mem (U:=fun w : E × ℂ => U w.1) (X:=fun w => w.2 • X w.1) (fun c => ?_) b
  exact ⟨((fun w => U w c.1),(fun w => X w c.1)),⟨hu c,hx c⟩,rfl⟩

def profileSlope (f : E × ℂ → M) (g : E → M) : E → M := fun w => Complex.I⁻¹ • deriv (fun r : ℂ => f (w,r) * (g w)⁻¹) 0

def leftSet (L : ℕ) (s t : Choices (E → M)) : Choices (E → M) :=
  (normalizedSet L (twistSet s t)).pair (normalizedSet L s) profileSlope

theorem left_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) (hu : ∀ b,
    (fun w => U w b) ∈ s) (hx : ∀ c : PositiveEdge L n k j, (fun w => X w c.1) ∈ t) (c : PositiveEdge L n k (j+1)) :
    (fun w => holLeftDifferential normalizedMean (U w) (X w) c.1) ∈ leftSet L s t := by
  simp only [holLeftDifferential,extendOddly,if_pos c.2]
  let V (w : E × ℂ) := expTwist (w.2 • X w.1) (U w.1)
  have h₁ : (fun w => normalizedMean (V w) c.1) ∈ normalizedSet L (twistSet s t) :=
    normalized_mem hL hn hj (U:=V) (twist_mem (U:=U) (X:=X) (fun d => hu d.1) hx) c
  have h₂ := normalized_mem hL hn hj (U:=U) hu c
  change profileSlope (fun w => normalizedMean (V w) c.1) (fun w => normalizedMean (U w) c.1) ∈ _
  exact fromPair profileSlope h₁ h₂
/-! Finite profiles for the linearized contour step, in both real
edge and complex vertex coordinates. -/
def localDriftSet (L : ℕ) (s t : Choices (E → M)) : Choices (E → M) :=
  (((legSet L (twistSet s t)).pair (legSet L s) profileSlope).sums (L^4)).map
    (fun f w => inverseFourthPowerWeight L • f w)

theorem localDrift_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (hu : ∀ b, (fun w => U w b) ∈ s) (hx : ∀ c : PositiveEdge L n k j, (fun w => X w c.1) ∈ t)
    (y : Vertex L n k (j+1)) : (fun w => contourLogDrift (U w) (X w) y) ∈ localDriftSet L s t := by
  let W := fun w : E × ℂ => expTwist (w.2 • X w.1) (U w.1)
  let f (x : Vertex L n k j) : E → M := profileSlope (fun w => anchorMeanContourHolonomy (W w) y x)
    (fun w => anchorMeanContourHolonomy (U w) y x)
  have ht : ∀ b, (fun w => W w b) ∈ twistSet s t := twist_mem (U:=U) (X:=X) (fun d => hu d.1) hx
  have hf (x : Vertex L n k j) (he : x ∈ sitesInBlock (levelDepth k j) y) :=
    fromPair profileSlope (leg_mem hL hn hj ht y x he) (leg_mem hL hn hj hu y x he)
  have hi := Cross.block_sum (s:=(legSet L (twistSet s t)).pair (legSet L s) profileSlope) hL hn hj y f hf
  exact fromMap (fun g : E → M => fun w => inverseFourthPowerWeight L • g w) hi

def conjSet (s t : Choices (E → M)) : Choices (E → M) := s.pair t fun f g w => ComplexMatrix2.conjugateBy (f w) (g w)

theorem conj_mem {f g : E → M} (hf : f ∈ s) (hg : g ∈ t) :
    (fun w => ComplexMatrix2.conjugateBy (f w) (g w)) ∈ conjSet s t := ⟨(f,g),⟨hf,hg⟩,rfl⟩

def driftDiffSet (s t : Choices (E → M)) : Choices (E → M) := (conjSet s t).pair t (· - ·)

theorem drift_diff_mem {V : E → Vertex L n k j → M} (c : PositiveEdge L n k j) (hu : (fun w => U w c.1) ∈ s)
    (hv : ∀ x, (fun w => V w x) ∈ t) : (fun w => covDiff (U w) (V w) c.1) ∈ driftDiffSet s t := by
  simp only [covDiff,extendOddly,if_pos c.2]
  exact fromPair (· - ·) (conj_mem hu (hv c.1.target)) (hv c.1.source)

def spikes (F : Type) : Choices (F → M) := allOf fun a : Option (Fin 3) => fun _ => a.elim 0 ComplexMatrix2.pauliFamily
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open Tower PeriodicLattice Matrices Helix
variable {L n k j : ℕ}
section
open Choices Helix.CellMove
local notation "M" => ComplexMatrix2

/-! Four-link response profiles follow by specializing the general
periodic-cell calculus. The only extra finite datum is the source colour. -/
def responseAxisChoices : Choices (AxisInput → M) := oriented (allOf fun μ : Fin 4 => fun v : AxisInput => v μ)

def responseFamily (L : ℕ) : Choices (AxisInput → M) := (leftSet L responseAxisChoices (spikes AxisInput)).pair
    (driftDiffSet (normalizedSet L responseAxisChoices) (localDriftSet L responseAxisChoices (spikes AxisInput))) (· + ·)

theorem sample_choices (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k)
    (e : Edge L n k j) : (fun v => sampleLinks hL hj v e) ∈ responseAxisChoices := by
  refine oriented_mem (U := fun (v : AxisInput) c => v ((axisIndex hL hj).symm c).1)
    (s := allOf fun μ : Fin 4 => fun v : AxisInput => v μ) (fun c => ?_) e
  exact ⟨((axisIndex hL hj).symm c).1, rfl⟩

theorem response_profile (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (c : PositiveEdge L n k (j+1)) (b : EdgeIdx L n k j) : sampleResponse hL hj c b ∈ responseFamily L := by
  let U := sampleLinks (n:=n) hL hj.le
  let B := fun _ : AxisInput => basisForm b.1 b.2
  have hu := sample_choices (n:=n) hL hj.le
  have hb (e : PositiveEdge L n k j) : (fun v => B v e.1) ∈ spikes AxisInput := by
    by_cases h : e.1 = b.2.1
    · exact ⟨some b.1,funext fun v => by simp [B,basisForm,extendOddly,h,b.2.2]⟩
    · exact ⟨none,funext fun v => by simp [B,basisForm,extendOddly,e.2,h]⟩
  have hl := left_mem (U:=U) (X:=B) hL hn hj hu hb c
  have ht := normalized_mem (U:=U) hL hn hj hu c
  have hd := localDrift_mem (U:=U) (X:=B) hL hn hj hu hb
  have he := drift_diff_mem (U := fun w => normalizedMean (U w))
    (V := fun w => contourLogDrift (U w) (B w)) c ht hd
  exact fromPair (· + ·) hl he
end

open Matrix HelixRank FlatMode
open TheStatementsProvedTogether Filter Topology TrivialFieldRescaledRelations

section
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
local notation "V" => Vertex L n k j

/-! At identity, a positive-edge basis vector restricted to an axial
crossing is a sum of translated point-source vertex fields. -/
include hL hn hj in
theorem cross_basis_mem (a : Fin 3) (b : PositiveEdge L n k j) : basisForm a b ∈ edgeFormSpace L n k j := by
  apply extendOddly_edgeForm (bond_or_reverse_positive_exclusive L n k hL hn (by omega) j hj.le)
  intro z _; split
  · exact PowerExpCharts.pauliFamily_mem_hermitianTraceless a
  · exact ComplexMatrix2.hermitianTraceless.zero_mem

noncomputable def shiftFine (μ : Fin 4) (r : ℕ) : Idx L n k j ≃ Idx L n k j :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (r • unitStep L n (levelDepth k j) μ))

theorem basis_on_axis (a : Fin 3) (μ ν : Fin 4) (x z : V) :
    basisForm a (axisIndex hL hj.le (ν,z)) (Bond.forwardFrom x μ) =
      if μ = ν then unitSite (a,z) x else 0 := by
  have he : Bond.forwardFrom x μ = (axisIndex hL hj.le (ν,z)).val ↔ μ = ν ∧ x = z := by
    change (axisIndex hL hj.le (μ,x)).val = _ ↔ _; rw [← Subtype.ext_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  simp only [basisForm,extendOddly,if_pos (TrivialFieldSmoothingStep.forwardFrom_pos x μ), he,ite_and,unitSite]

theorem basis_forward (a : Fin 3) (μ ν : Fin 4) (z x : V) (d : ℕ) :
    edgeFormPathSum (basisForm a (axisIndex hL hj.le (ν,z))) (forwardAxisPath x μ d) =
      if μ = ν then ∑ r ∈ Finset.range d, unitSite (shiftFine μ r (a,z)) x else 0 := by
  simp only [edgeFormPathSum,bondFormSumAlong,forwardAxisPath_eq_map_range,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Function.comp_apply,
    basis_on_axis hL hj,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [unitSite,shiftFine,eq_sub_iff_add_eq]

variable [Fintype (Vertex L n k j)]
local notation "T" => trivialField L n k j

/-! Exact formula for the flat crossing derivative as the average
of L translated copies of the weighted site matrix. -/
include hn in
theorem crossing_basis (b : Fin 3) (μ ν : Fin 4) (z : V) (y : Vertex L n k (j+1)) :
    crossingSmoothing L n k j (basisForm b (axisIndex hL hj.le (ν,z))) (Bond.forwardFrom y μ) =
      if μ = ν then ∑ r ∈ Finset.range L, adjointCubeAverage T (unitSite (shiftFine μ r (b,z))) y else 0 := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  have hc : (Bond.forwardFrom y μ).target - (Bond.forwardFrom y μ).source =
      unitStep L n _ μ := by simp [Bond.forwardFrom]
  have hf : (sitesInBlock (levelDepth k j) y).Finite := Set.toFinite _
  have hp : (Bond.forwardFrom y μ).IsPositivelyOriented := ⟨μ,hc⟩
  simp only [crossingSmoothing,extendOddly,if_pos hp,P.crossingPath_eq hc,basis_forward hL hj,plain_average]
  by_cases h : μ = ν
  · simp only [if_pos h,vertexSmoothing,Bond.forwardFrom,finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.smul_sum]
    exact congrArg (inverseFourthPowerWeight L • ·) Finset.sum_comm
  · simp [h]

include hn in
theorem crossStep_entry (a b : Fin 3) (μ ν : Fin 4) (z : V) (y : Vertex L n k (j+1)) :
    crossStep L n k j 0 (a,axisIndex hL hj (μ,y)) (b,axisIndex hL hj.le (ν,z)) =
      if μ = ν then (L:ℝ)⁻¹ • (∑ r ∈ Finset.range L,
        cubeOp T (a,y) (shiftFine μ r (b,z))) else 0 := by
  rw [crossStep,of_apply,Prod.fst_zero,Prod.snd_zero,Quiet.links_zero]
  change (L:ℝ) • pauliCoeff a (meanCovariantStep (meanIterate (trivialField L n k 0) j)
    (basisForm b (axisIndex hL hj.le (ν,z))) (Bond.forwardFrom y μ)) = _
  rw [mean_one hL hn hj.le,mean_covariant_one hL hn hj (cross_basis_mem hL hn hj _ _), crossing_basis hL hn hj]
  by_cases h : μ = ν
  · rw [if_pos h,if_pos h,map_sum]; simp only [cubeOp_eq,← Finset.smul_sum,smul_smul]
    rw [show (L:ℝ)⁻¹ * (L:ℝ)^2 = L by have := hL.pos;field_simp]
    rfl
  · rw [if_neg h,if_neg h,map_zero,smul_zero]
end

section
local notation "E" => EdgeIdx L n k j
local notation "F" => EdgeIdx L n k (j+1)

/-! Action of the one-level arithmetic derivative in Pauli coordinates.
All intermediate levels at one fixed volume share this neighbourhood. -/
theorem cross_matrix [Fintype (PositiveEdge L n k j)] [DecidableEq (PositiveEdge L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) (x : Plane)
    (T : edgeFormSpace L n k j →ₗ[ℝ] edgeFormSpace L n k (j+1))
    (hT : ∀ B, (T B).1 = meanCovariantStep (meanIterate (links L n k x.1 x.2) j) B.1) (B : edgeFormSpace L n k j) :
    crossStep L n k j x *ᵥ toPauliCoeffs (restrictToPositiveEdges B.val) =
      (L:ℝ) • toPauliCoeffs (restrictToPositiveEdges
        (meanCovariantStep (meanIterate (links L n k x.1 x.2) j) B.val)) := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  let e (b : E) : edgeFormSpace L n k j := ⟨basisForm b.1 b.2,cross_basis_mem hL hn hj _ _⟩
  let v := toPauliCoeffs (restrictToPositiveEdges B.val)
  have hv (b : E) : ((v b).re : ℂ) = v b :=
    Complex.ext rfl (SharedProofs.pauliCoeff_im_eq_zero (B.property.1 _ b.2.2) b.1).symm
  have expand : B = ∑ b, (v b).re • e b := FibreActionProof.edgeForm_ext fun c hc => by
    rw [eq_sum_pauliCoeff_smul_of_traceless (B.2.1 c hc).2,Fintype.sum_prod_type]
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,← Complex.coe_smul,hv]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Fintype.sum_eq_single (⟨c,hc⟩ : PositiveEdge L n k j)]
    · simp [e,v,toPauliCoeffs,restrictToPositiveEdges,basisForm,extendOddly,hc]
    · intro d hd
      have hne : c ≠ d.1 := fun h => hd (Subtype.ext h.symm); simp [e,basisForm,extendOddly,hc,hne]
  funext i
  let J := (pauliCoeff i.1).restrictScalars ℝ ∘ₗ LinearMap.proj i.2.1 ∘ₗ (edgeFormSpace L n k (j+1)).subtype ∘ₗ T
  have hs : J B = ∑ b, v b * J (e b) := by
    conv_lhs => rw [expand,map_sum]
    simp only [map_smul,← Complex.coe_smul,hv,smul_eq_mul]
  rw [Pi.smul_apply,← hT B]; change _ = (L:ℝ) • J B; rw [hs,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_; change crossStep L n k j x i b * v b = _
  have he : J (e b) = pauliCoeff i.1 ((T (e b)).1 i.2.1) := rfl
  rw [he,hT,mul_comm (v b),← smul_mul_assoc]; rfl
end

open scoped Matrix.Norms.L2Operator

/-! The sharp L² contraction for the true crossing derivative at
the unit field. A bound larger than one would accumulate over depth. -/
noncomputable def axesOrder (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    Fin 4 × Idx L n k j ≃ EdgeIdx L n k j :=
  ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL hj)))

variable [∀ i, Fintype (Vertex L n k i)] [∀ i, Fintype (PositiveEdge L n k i)]
    [∀ i, DecidableEq (PositiveEdge L n k i)] in
theorem crossStep_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) :
    ‖crossStep L n k j 0‖ ≤ 1 := by
  obtain ⟨_,_,hr,hp,ha,hb⟩ := flat_cost hL hn hj
  refine average_permutations hL.pos (axesOrder hL hj) (axesOrder hL hj.le)
    shiftFine (cubeOp (trivialField L n k j)) _ hr hp ha hb ?_
  rintro μ ν ⟨a,y⟩ ⟨b,z⟩; exact crossStep_entry hL hn hj a b μ ν z y

variable [∀ i, Fintype (PositiveEdge L n k i)] [∀ i, DecidableEq (PositiveEdge L n k i)]

theorem cross_scaled (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ (i : EdgeIdx L n k (j+1)) (b : EdgeIdx L n k j),
      Jet (fun x => crossStep L n k j ((meshAt L k j)⁻¹ • x) i b) 4 C)
    (hflat : ‖crossStep L n k j 0‖ ≤ 1) : Step (crossStep L n k j) 4 (pairPrice L C * meshAt L k j) := by
  have hs := local_schur hL hn hj (fun x => (meshAt L k j)⁻¹ • x) hc hf
  obtain ⟨hm,hu⟩ := mesh_bounds hL hj.le
  simpa only [inv_smul_smul₀ hm.ne'] using hs.toStep (by simpa using hflat) hm.le hu
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped Matrix.Norms.L2Operator
open Filter Topology Tower Matrices Matrix TheStatementsProvedTogether PeriodicLattice Helix
open MeanIteratesHolomorphicOfNear TrivialFieldRescaledRelations Helix.CellMove
open SideVertexSmoothingBound

section
open HelixRank

/-! A finite family of ambient responses gives a common jet bound. -/
noncomputable def smoothResponse (f : AxisInput → ComplexMatrix2) := ContDiffAt ℝ (↑(4:ℕ)) f 1

theorem sampled_jet {R : Set (AxisInput → ComplexMatrix2)} (hR : R.Finite) {L : ℕ}
    (hL : Conventions.IsAdmissibleBlockingFactor L) (d : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {n k j : ℕ}, 0 <
    n → j ≤ k → ∀ f ∈ R, smoothResponse f → ∀ a : Fin 3, Jet (fun p => d • pauli a (f (axes L n k j p))) 4 D := by
  obtain ⟨C,hC⟩ := axes_bound hL
  let S := {f ∈ R | smoothResponse f}
  let _ := (hR.subset (show S ⊆ R from fun _ h => h.1)).fintype
  let g (i : S × Fin 3) (v : AxisInput) := d • pauli i.2 (i.1.val v)
  have hg (i : S × Fin 3) : ContDiffAt ℝ (↑(4:ℕ)) (g i) 1 := by
    have hf : ContDiffAt ℝ (↑(4:ℕ)) i.1.val 1 := i.1.property.2
    exact (contDiffAt_const (c := d)).smul (hf.continuousLinearMap_comp (pauli i.2))
  choose b hb using fun i => jet_comp_all C (hg i)
  obtain ⟨D,hD⟩ := (Set.finite_range b).bddAbove; refine ⟨max 0 D,le_max_left ..,?_⟩
  intro n k j hn hj f hf hs a
  exact (hb (⟨f,hf,hs⟩,a) _ ((hC hn j hj).restrict (by decide)) (zero_axes hL hn hj)).mono
    ((hD (Set.mem_range_self _)).trans (le_max_right ..))
end

theorem sample_germ {L n k j : ℕ} [NeZero L] [∀ i, Fintype (Tower.Edge L n k i)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    (c : PositiveEdge L n k (j+1)) (b : EdgeIdx L n k j) : smoothResponse (sampleResponse hL hj c b) := by
  obtain ⟨hv,h0⟩ := regular_sample (n:=n) hL hj.le
  have h := step_analytic normalized_mean_deriv_at_one hL hn hj hv h0
    (B := fun _ => basisForm b.1 b.2) analyticAt_const c.1 c.2
  exact h.contDiffAt.restrict_scalars ℝ

open HelixRank

/-! The finite family of directional responses supplies a uniform
step estimate at the natural scale. -/
theorem cross_uniform {L : ℕ} [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)]
      [∀ j, Fintype (Tower.Edge L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)], 0 < n → ∀ j < k, Step (crossStep L n k j) 4 (D * meshAt L k j) := by
  obtain ⟨D,hD,hd⟩ := sampled_jet (responseFamily L).fin hL L
  refine ⟨pairPrice L D,by unfold pairPrice;positivity,?_⟩
  intro n k _ _ _ _ hn j hj
  refine cross_scaled hL hn hj hD (@fun i b => ?_) (crossStep_flat hL hn hj)
  apply (hd hn hj.le _ (response_profile hL hn hj i.2 b) (sample_germ hL hn hj i.2 b) i.1).congr
  refine Eventually.of_forall fun x => ?_
  have he := (axes_direction hL hn hj.le x).eq (sample_directional hL hn hj.le _)
  unfold sampleResponse
  dsimp only; rw [← he]; rfl

/-! The same finite family argument applies to the adjoint cube. Each
nonzero entry is a colour component of one conjugated Pauli matrix. -/
theorem cube_step {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {n k j : ℕ}
    [∀ r, Fintype (Vertex L n k r)] [∀ r, DecidableEq (Idx L n k r)] [∀ r, Fintype (Tower.Edge L n k r)],
    0 < n → j < k → Step (fun p => cubeOp (physical L n k j (meshAt L k j • p))) 4 (D * meshAt L k j) := by
  obtain ⟨M,hm,hM⟩ := sampled_jet (conjSet (legSet L responseAxisChoices) (spikes AxisInput)).fin hL 1
  let c : Fin 3 → Fin 3 → ℝ := fun _ _ => M
  have hd : ∀ a, ∑ b, c a b ≤ 3 * M := by simp [c]
  have he : ∀ b, ∑ a, c a b ≤ 3 * M := by simp [c]
  refine ⟨3*M,by positivity,?_⟩
  intro n k j _ _ _ hn hj; let U := sampleLinks (n:=n) hL hj.le
  obtain ⟨hU,h0⟩ := regular_sample (n:=n) hL hj.le
  have hjet : Jet (fun p => cubeOp (physical L n k j p)) 4 (3*M) := by
    refine jet_schur _ (bound c) (by positivity) (by positivity) (weight_cost hL (3*M))
      (row_cost hL hn hj hd) (col_cost hL hn hj he) (@fun u v => ?_)
    by_cases h : v.2 ∈ sitesInBlock (levelDepth k j) u.2
    · let B := ComplexMatrix2.pauliFamily v.1; let A (w) := anchorMeanContourHolonomy (U w) u.2 v.2
      have ha : AnalyticAt ℂ A 1 := (analyticAt_anchorMeanContourHolonomy (U 1) u.2 v.2).comp hU
      have h₁ : A 1 = 1 := by
        unfold A U; rw [h0]; exact TrivialFieldProof.contour_one _ _
      have hs : smoothResponse (fun w => ComplexMatrix2.conjugateBy (A w) B) :=
        ((ha.mul (analyticAt_const (v:=B))).mul
          (ComplexMatrix2.analyticAt_inv ha (by simp [h₁]))).contDiffAt.restrict_scalars ℝ
      have hb : (fun _ : AxisInput => B) ∈ spikes AxisInput := ⟨some v.1,rfl⟩
      have hmem := conj_mem (leg_mem (U:=U) hL hn hj (sample_choices hL hj.le) u.2 v.2 h) hb
      have hp := hM hn hj.le _ hmem hs u.1; simp only [one_smul] at hp
      have ht := Jet.scale (a := (L:ℝ)^2 * (L:ℝ)^(-4:ℤ)) (by positivity) hp
      have hcost : (L:ℝ)^2 * (L:ℝ)^(-4:ℤ) * M = bound c u v := by simp only [bound,c,blockMajorant,if_pos h]; ring
      apply (ht.mono hcost.le).congr; refine Eventually.of_forall fun p => ?_
      dsimp only
      rw [(axes_direction hL hn hj.le p).eq (sample_directional hL hn hj.le _)]
      simp only [cubeOp,Matrix.of_apply,if_pos h,U,B]
    · simpa [cubeOp,h,bound,blockMajorant] using (constant (n := 4) (E := Plane) (0:ℂ))
  obtain ⟨_,_,hr,hp,ha,hb⟩ := flat_cost (k:=k) hL hn hj
  have hflat : ‖cubeOp (physical L n k j 0)‖ ≤ 1 := by
    rw [physical_zero hL hn hj.le]; exact schur_bound _ hr zero_le_one hp ha hb
  obtain ⟨hm,hu⟩ := mesh_bounds hL hj.le; exact hjet.toStep hflat hm.le hu

variable {L : ℕ}

theorem vertex_uniform [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ M : ℝ, ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]
      [∀ j, Fintype (Tower.Edge L n k j)], ∀ hn : 0 < n, 1 ≤ k → ∀ {ψ : TopLabel L n → Vertex L n k k → ℂ}, TopWaves ψ →
      ∀ (p : TopLabel L n), Jet (vertexRow hL hn (ψ p)) 4 M := by
  obtain ⟨D,hd,hD⟩ := cube_step hL; refine ⟨Real.exp (2^4 * (D / (L - (1:ℝ)))),?_⟩
  intro n k _ _ _ hn hk ψ hw p
  have hc := product_uniform (ι := Idx L n k) (k:=k) (n:=4) hL.two_le hd (cubeProduct (physical L n k))
    (Q := fun j p => cubeOp (physical L n k j (meshAt L k j • p)))
    ((constant (1 : Matrix (Idx L n k 0) (Idx L n k 0) ℂ)).mono (one_le_one _)) (fun _ _ => rfl) (fun _ hj => hD hn hj)
  exact waveRow_jet hc (hw.unit_norm hL hn p) (hw.multiplicative hL hn p)
    (Eventually.of_forall fun x => vertex_rows hL hn x)
end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix Filter Topology HelixRank
variable {L n k : ℕ}

namespace NoiseJet
open Tower Quiet RankTransport Matrices TheStatementsProvedTogether
section
variable [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)
local notation "J" => Noise L n k

/-- Fine inputs and noise inputs follow the same tangent equation.
Only a noise spike contributes a source at a later level. -/
def propagated (x : Plane) (c : LevelFormIndex L n k) (j : ℕ) :=
  toPauliCoeffs (restrictToPositiveEdges (tangentForms (links L n k x.1 x.2) (Uniform.spike P c) j))

theorem propagation (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) :
    ∀ᶠ x : Plane in 𝓝 0, ∀ c, (∀ b, propagated P x c k b = Complex.ofReal (mixedMap P (links L n k x.1 x.2) b c)) ∧
      ∀ j, ∀ hj : j < k, propagated P x c (j+1) = (L:ℝ)⁻¹ • (crossStep L n k j x *ᵥ propagated P x c j) +
          fun b => if c = .inr ⟨⟨j,hj⟩,b⟩ then 1 else 0 := by
  filter_upwards [(tendsto_links (k:=k) hL hn).eventually (Quiet.regular hL hn).2] with x ⟨hc,_⟩ c
  have hs := shifted_correct hL hk hn hc
  let U := links L n k x.1 x.2; let ξ := Uniform.spike P c
  constructor
  · intro b; change _ = Complex.ofReal (P.topFormCoords (shiftedGaugeMap (quietPoint U) ξ) b)
    rw [← P.topFormCoords_apply,(hs ξ).2] <;> rfl
  intro j hj; let B : edgeFormSpace L n k j := ⟨tangentForms U ξ j,(hs ξ).1 j hj.le⟩
  let T := meanCovariantStep (meanIterate U j) B.val
  obtain ⟨A,hA⟩ := quiet_linear hL hn hc hj
  have he : crossStep L n k j x *ᵥ propagated P x c j =
      (L:ℝ) • toPauliCoeffs (restrictToPositiveEdges T) := cross_matrix hL hn hj x A hA B
  rw [he,inv_smul_smul₀ (show (L:ℝ) ≠ 0 by exact_mod_cast hL.pos.ne')]
  funext b; rw [propagated,tangentForms,dif_pos hj,Pi.add_apply]
  change pauliCoeff b.1 (T b.2.1 + (ξ.2 ⟨j,hj⟩).val b.2.1) = pauliCoeff b.1 (T b.2.1) + _
  rw [map_add,add_right_inj]; change toPauliCoeffs (restrictToPositiveEdges (ξ.2 ⟨j,hj⟩).val) b = _
  rw [P.formCoords_level]; simp [ξ,Uniform.spike,Pi.single_apply,apply_ite Complex.ofReal,eq_comm]

def response (j : ℕ) (x : Plane) : Matrix (EdgeIdx L n k j) J ℂ := Matrix.of fun b c => propagated P x (.inr c) j b

theorem response_zero (x : Plane) : response P 0 x = 0 := by
  ext b c
  simp only [response,propagated,Matrix.of_apply,tangentForms,P.formCoords_base]; simp [Uniform.spike]

theorem response_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) : ∀ᶠ x : Plane in 𝓝 0,
      (response P k x = (noiseMap P (links L n k x.1 x.2)).map Complex.ofReal) ∧ ∀ j, ∀ hj : j < k, response P (j+1) x =
        (L:ℝ)⁻¹ • (crossStep L n k j x * response P j x) + inject (EdgeIdx L n k) ⟨j,hj⟩ := by
  filter_upwards [propagation P hL hn hk] with x hx
  constructor
  · ext b c; exact (hx (.inr c)).1 b
  intro j hj; ext b c; change propagated P x (.inr c) (j+1) b = _
  rw [(hx (.inr c)).2 j hj,Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply]
  simp only [Sum.inr.injEq,inject,Matrix.of_apply] <;> rfl
end

open scoped Matrix.Norms.L2Operator

variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]

/-! The most recent noise enters isometrically. The response to every
earlier level together has norm at most 2/L. -/
theorem flat_response (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) :
    let X := (noiseMap P (links L n k 0 0)).map Complex.ofReal
    ‖X‖ ≤ 2 ∧ ‖X * Xᴴ - 1‖ ≤ 6 / (L:ℝ) := by
  obtain ⟨he,hr⟩ := (response_shift P hL hn hk).self_of_nhds
  have hc (j) (hj : j ≤ k) : ‖response P j 0‖ ≤ 2 ∧ (1 ≤ j → ‖response P j 0 * (response P j 0)ᴴ - 1‖ ≤ 6 / (L:ℝ)) := by
    induction j with
    | zero =>
      rw [response_zero,norm_zero]; exact ⟨by norm_num,by omega⟩
    | succ i ih =>
      let X := response P (i+1) 0; let Y := inject (EdgeIdx L n k) ⟨i,hj⟩
      have hy : ‖Y‖ ≤ 1 := inject_bound _ _
      have hd : ‖X-Y‖ ≤ 2 / (L:ℝ) := by
        unfold X Y
        rw [hr i hj,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (crossStep_flat hL hn hj)).trans
            (ih (Nat.le_of_succ_le hj)).1)) (by positivity)
      have hx : ‖X‖ ≤ 2 := by
        have hl : 2 ≤ (L:ℝ) := by exact_mod_cast hL.two_le
        have hd' := hd.trans (div_le_one_of_le₀ hl (by positivity))
        exact (norm_le_norm_sub_add X Y).trans ((add_le_add hd' hy).trans_eq (by norm_num))
      refine ⟨hx, fun _ => ?_⟩
      have h : X * Xᴴ - 1 = (X-Y) * Xᴴ + Y * (X-Y)ᴴ := by
        rw [Matrix.sub_mul,conjTranspose_sub,Matrix.mul_sub,show Y * Yᴴ = 1 from inject_iso _ _]; abel
      change ‖X * Xᴴ - 1‖ ≤ _; rw [h]
      refine (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)).trans ?_)
      rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
      exact (add_le_add (mul_le_mul hd hx (norm_nonneg _) (by positivity))
        (mul_le_mul hy hd (norm_nonneg _) zero_le_one)).trans_eq (by ring)
  dsimp only; simp only [Prod.fst_zero,Prod.snd_zero] at he
  rw [← he]; exact ⟨(hc k le_rfl).1,(hc k le_rfl).2 hk⟩
end NoiseJet

open scoped Matrix.Norms.L2Operator
section
open FlatMode Tower Matrices TheStatementsProvedTogether PeriodicLattice Quiet RankTransport NoiseJet
variable {a : ℝ}

/-! A uniform fourth jet for the actual covariance follows by summing
the independent noises in operator norm before compressing to one mode. -/
theorem NoiseJet.complex_covariance [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (P : PauliCoordinates L n k) (a : ℝ) (x : Plane) : (covariance P a (links L n k x.1 x.2)).map Complex.ofReal =
      gram (invWeight a L n k x) ((noiseMap P (links L n k x.1 x.2)).map Complex.ofReal) := by
  ext b c; rw [Matrix.map_apply,covariance,gram,Matrix.mul_apply,Matrix.mul_apply]
  simp [Matrix.mul_diagonal,invWeight]

theorem edgeCovariance_of_steps [NeZero L] (ha : 0 < a) (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ C : ℝ, ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)]
      [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
      [∀ j, DecidableEq (Idx L n k j)], ∀ hn : 0 < n, 1 ≤ k → ∀ (P : PauliCoordinates L n k) (p : TopLabel L n),
        Jet (Uniform.edgeCovariance hL P ((top_system hL hn k).choose p) a) 4 C := by
  obtain ⟨C,hC,hq⟩ := cross_uniform hL
  obtain ⟨M,hM,hw⟩ := weight_uniform ha hL
  let B := 2 * Real.exp (2^4 * (C / (L - (1:ℝ))))
  let D := 2^4 * (2^4 * B * M) * B; refine ⟨D,?_⟩
  intro n k _ _ _ _ _ hn hk P p; have hr := response_shift P hL hn hk
  let X (x : Plane) := (covariance P a (links L n k x.1 x.2)).map Complex.ofReal
  have hx : Jet X 4 D := by
    have hR := response_jet (ι := EdgeIdx L n k) (k := k) hL.two_le hC (crossStep L n k) (NoiseJet.response P) (hq hn)
      (hr.mono fun x hh => ⟨response_zero P x,hh.2⟩)
    have hd := (Jet.pi (f := invWeight a L n k) hM (hw hn)).contract
      (Matrix.diagonalLinearMap _ ℝ ℂ) (fun z => (Matrix.l2_opNorm_diagonal z).le)
    apply ((hR.matMul hd).matMul hR.adjoint).congr; filter_upwards [hr] with x hh
    unfold X
    rw [hh.1,complex_covariance,NoiseJet.gram] <;> rfl
  let ψ := (top_system hL hn k).choose
  have ht : TopWaves ψ := (top_system hL hn k).choose_spec; have hu := ht.unit_norm hL hn p
  apply waveRow_jet (u := Uniform.topEdges hL k) (v := Uniform.topEdges hL k) hx hu (ht.multiplicative hL hn p)
  filter_upwards [Uniform.maps_near hL hn hk] with x hs i j t s
  have e := Uniform.noise_shift hL hn P hs.shifted_spec a i j 0 s t
  rw [zero_add] at e; exact congrArg Complex.ofReal e
end

namespace Schur

noncomputable def cost (a C : ℝ) := (1+a⁻¹*2)*C*(1+a⁻¹*2)+a⁻¹

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T] {a C : ℝ}

/-! Embed retained coordinates by P, noise by Q. Correcting P to R
cancels the noise row of F. The inverse is the sum of the corrected
reduced inverse and the free noise covariance. -/
theorem lift (ha : 0 < a) (H : Matrix I I ℂ) (M : Matrix T I ℂ) (N : Matrix T J ℂ) (hn : ‖N‖ ≤ 2)
    (hs : IsUnit (fromBlocks H Mᴴ M (-(a⁻¹ • (N * Nᴴ))))) (hi : ‖(fromBlocks H Mᴴ M (-(a⁻¹ • (N * Nᴴ))))⁻¹‖ ≤ C) :
    let F := fromBlocks (fromBlocks H 0 0 (a • (1 : Matrix J J ℂ))) (fromCols M N)ᴴ (fromCols M N) 0
    IsUnit F ∧ ‖F⁻¹‖ ≤ cost a C := by
  intro F; let P : Matrix ((I ⊕ J) ⊕ T) (I ⊕ T) ℂ := fromBlocks (fromRows 1 0) 0 0 1
  let Q : Matrix ((I ⊕ J) ⊕ T) J ℂ := fromRows (fromRows 0 1) 0
  let B : Matrix (I ⊕ T) J ℂ := fromRows 0 N
  let S := fromBlocks H Mᴴ M (-(a⁻¹ • (N * Nᴴ))); let R := P - a⁻¹ • (Q * Bᴴ)
  have hr : F * R = P * S := by
    unfold R; rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc F Q]
    simp [F,P,Q,S,B,fromBlocks_multiply,fromCols_mul_fromRows,fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.smul_mul]
    ext ((i|j)|t) (b|u) <;> simp [ha.ne']
  let G := R * S⁻¹ * Rᴴ + a⁻¹ • (Q * Qᴴ)
  have he : F * G = 1 := by
    have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hs; unfold G
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.mul_assoc P S,
      Matrix.mul_nonsing_inv S hu,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc F Q]
    unfold R
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc P B]
    simp [F,P,Q,B,fromBlocks_conjTranspose,fromBlocks_multiply,fromCols_mul_fromRows,
      fromBlocks_mul_fromRows,conjTranspose_fromRows_eq_fromCols_conjTranspose]
    ext ((i|j)|t) ((i'|j')|t') <;> simp [Matrix.one_apply,ha.ne']
  have hq : ‖Q‖ ≤ 1 := by
    apply iso_bound; simp [Q,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse he), ?_⟩
  rw [Matrix.inv_eq_right_inv he]
  have hr' : ‖R‖ ≤ 1 + a⁻¹*2 := by
    have hp : ‖P‖ ≤ 1 := by
      apply iso_bound
      simp [P,fromBlocks_conjTranspose,conjTranspose_fromRows_eq_fromCols_conjTranspose,
        fromBlocks_multiply,fromCols_mul_fromRows]
    have hb : ‖B‖ ≤ 2 := by
      rw [show B = fromRows (0 : Matrix I T ℂ) 1 * N by simp [B,fromRows_mul]]
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (HelixRank.inclusion_bounds I T).2).trans hn)
    refine (norm_sub_le _ _).trans (add_le_add hp ?_)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    refine mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans ?_) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans ((Matrix.l2_opNorm_conjTranspose B).le.trans hb)
  have hc : 0 ≤ C := (norm_nonneg _).trans hi
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hr' hi (norm_nonneg _) (by positivity)))
        ((Matrix.l2_opNorm_conjTranspose R).le.trans hr') (norm_nonneg _) (by positivity))
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_of_le_one_right (by positivity) ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_one₀ hq (norm_nonneg _) ((Matrix.l2_opNorm_conjTranspose Q).le.trans hq)))
end Schur

open Tower Quiet RankTransport NoiseJet Matrices TheStatementsProvedTogether
variable {a C : ℝ}

/-! Reverse the actual Pauli-coordinate elimination at the flat point.
The only needed analytic input is a bound for the reduced edge saddle. -/
theorem weight_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (i : Noise L n k) : weight a (links L n k 0 0) i = a := by
  rw [links_zero]; change weight a (trivialField L n k 0) i = a
  rw [weight,radius,FlatMode.mean_one hL hn i.1.isLt.le]
  have ht := (normalized_mean_deriv_at_one L hL n k i.1 hn i.1.isLt _ i.2.2.property).2.1
  change a * (meanRadius (fun _ : Tower.Edge L n k i.1 => (1:ComplexMatrix2)) _).re = _
  rw [ht,Complex.one_re,mul_one]

variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)
local notation "U" => links L n k 0 0
local notation "H" => Matrix.map (fineMatrix P U) Complex.ofReal
local notation "M" => Matrix.map (fineMap P U) Complex.ofReal
local notation "N" => Matrix.map (noiseMap P U) Complex.ofReal

noncomputable def fullFlat (a : ℝ) :=
  realLift (fromBlocks (fromBlocks (fineMatrix P U) 0 0 (diagonal (weight a U))) (mixedMap P U)ᵀ (mixedMap P U) 0)

theorem flat_covariance (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    (covariance P a U).map Complex.ofReal = a⁻¹ • (N * Nᴴ) := by
  have hd : diagonal (invWeight a L n k 0) = a⁻¹ • (1 : Matrix (Noise L n k) _ ℂ) := by
    ext i j
    by_cases he : i = j <;> simp [he,invWeight,weight_flat hL hn,Matrix.one_apply,Complex.real_smul]
  have he := complex_covariance P a 0
  rw [NoiseJet.gram,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at he
  change (covariance P a U).map Complex.ofReal = a⁻¹ • (N * Nᴴ) at he; exact he

theorem reduced_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    realEdge P a 0 = fromBlocks H Mᴴ M (-(a⁻¹ • (N * Nᴴ))) := by
  change (fromBlocks (fineMatrix P U) (fineMap P U)ᵀ (fineMap P U) (-covariance P a U)).map Complex.ofReal = _
  rw [← flat_covariance (a:=a) P hL hn]
  ext (i|t) (i'|t') <;> simp

theorem full_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) : fullFlat P a =
    fromBlocks (fromBlocks H 0 0 (a • (1 : Matrix (Noise L n k) _ ℂ))) (fromCols M N)ᴴ (fromCols M N) 0 := by
  change (fromBlocks (fromBlocks (fineMatrix P U) 0 0 (diagonal (weight a U)))
    (mixedMap P U)ᵀ (mixedMap P U) 0).map Complex.ofReal = _
  ext ((i|j)|t) ((i'|j')|t') <;>
    simp [fineMap,noiseMap,Matrix.one_apply,Matrix.diagonal_apply,weight_flat hL hn,
      Complex.real_smul,apply_ite Complex.ofReal]

theorem full_of_reduced (ha : 0 < a) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hk : 1 ≤ k) (hs : IsUnit (realEdge P a 0)) (hi : ‖(realEdge P a 0)⁻¹‖ ≤ C) :
    IsUnit (fullFlat P a) ∧ ‖(fullFlat P a)⁻¹‖ ≤ Schur.cost a C := by
  rw [full_flat P hL hn]
  rw [reduced_flat P hL hn] at hs hi; exact Schur.lift ha H M N (flat_response hL hn hk P).1 hs hi

/-! The lifted flat matrix is the actual uneliminated saddle in the
Pauli coordinates of any compatible basis. -/
theorem full_coordinates (a : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    fullFlat P a = realLift (fromBlocks (LinearMap.toMatrix'
      (P.formCoords.toLinearMap ∘ₗ gaugedOperator a (quietPoint U) 0 ∘ₗ P.formCoords.symm.toLinearMap))
      (mixedMap P U)ᵀ (mixedMap P U) 0) := by
  unfold fullFlat
  refine congrArg (fun A => realLift (fromBlocks A (mixedMap P U)ᵀ (mixedMap P U) 0)) ?_; symm
  apply Matrix.mulVec_injective; funext y
  obtain ⟨ξ,rfl⟩ := P.formCoords.surjective y; rw [LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact (flat_pair hL hn a P).2.2 ξ
end YangMills.Construction.RunningCouplingSlope.Helix
end
