import YangMills.ConstantLinks.QuietCellJet
import YangMills.ConstantLinks.TangentResidualReadout

noncomputable section

open scoped Matrix.Norms.L2Operator Classical
namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology HelixRank Tower PeriodicLattice Matrices RankTransport
open TheStatementsProvedTogether
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

section
open FlatMode
open Helix.Uniform Choices Quiet.Orbit

/-! The divergence entries are local in one bond and its two endpoints. -/
theorem unit_mem {E : Type} (i : Idx L n k 0) (y : Vertex L n k 0) : (fun _ : E => unitSite i y) ∈ spikes E := by
  by_cases h : y = i.2
  · exact ⟨some i.1,funext fun _ => by simp [unitSite,h]⟩
  exact ⟨none,funext fun _ => by simp [unitSite,h]⟩

def rowChoices {E : Type} (s : Choices (E → M)) : Choices (E → ℂ) :=
  casesOf fun a : Fin 3 => s.map fun f w => pauli a (f w)

theorem row_mem {E : Type} {s : Choices (E → M)} {f : E → M} (a : Fin 3) (h : f ∈ s) :
    (fun w => pauli a (f w)) ∈ rowChoices s :=
  fromCase (fun a : Fin 3 => s.map fun f w => pauli a (f w)) a (x := fun w => pauli a (f w)) ⟨f, h, rfl⟩

def diffSet (L k : ℕ) : Choices (Input L k → ℂ) := rowChoices (driftDiffSet (fineSet L k) (spikes (Input L k)))

def diffEntry (U : Tower.Edge L n k 0 → M) (i : Idx L n k 0) (b : Quiet.Fine L n k) :=
  pauli b.1 (covDiff U (unitSite i) b.2.1)

theorem diff_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (i : Idx L n k 0) (b : Quiet.Fine L n k) :
    (fun w : Input L k => diffEntry (cellPoint hL hn w).fine i b) ∈ diffSet L k := by
  exact row_mem b.1 (drift_diff_mem (U := fun w : Input L k => (cellPoint hL hn w).fine)
    (V := fun _ => unitSite i) b.2 (fine_mem hL hn b.2.1) (unit_mem i))

theorem diff_smooth [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (i : Idx L n k 0) (b : Quiet.Fine L n k) :
    ContDiffAt ℝ (5:ℕ) (fun w : Input L k => diffEntry (cellPoint hL hn w).fine i b) 0 := by
  simp only [diffEntry,covDiff,extendOddly,if_pos b.2.2]
  have hf : ContDiffAt ℝ (5:ℕ) (fun w : Input L k => (cellPoint hL hn w).fine b.2.1) 0 :=
    (cell_jet hL hk hn).level (Nat.zero_le k) b.2.1
  have hu : IsUnit ((cellPoint hL hn (0:Input L k)).fine b.2.1).det := by rw [cellPoint_zero]; simp [unitPoint]
  exact (pauli b.1).contDiff.contDiffAt.comp 0 (((hf.mul contDiffAt_const).mul
    (SmoothChain.contDiffAt_matInv hf hu)).sub contDiffAt_const)

theorem diff_zero (hL : Conventions.IsAdmissibleBlockingFactor L) (U : Tower.Edge L n k 0 → M) (i : Idx L n k 0)
    (b : Quiet.Fine L n k) (h : Away (totalReach L k 0) i.2.val b.2.1.source.val) : diffEntry U i b = 0 := by
  obtain ⟨hs,ht⟩ := away_endpoints hL b.2 h
  have hs' : b.2.1.source ≠ i.2 := fun e => reach_ne hs (congrArg Subtype.val e.symm)
  have ht' : b.2.1.target ≠ i.2 := fun e => reach_ne ht (congrArg Subtype.val e.symm)
  simp [diffEntry,covDiff,extendOddly,b.2.2,unitSite,hs',ht',ComplexMatrix2.conjugateBy]

variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)] [DecidableEq (GhostCoordIndex L n k)]

theorem divergence_apply (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) {X : ChainPoint L n k} (hX : X.fine ∈ fieldSpace L n k 0)
    (i : Idx L n k 0) (b : Quiet.Fine L n k) : divergence P X i b = diffEntry X.fine i b := by
  rw [divergence,of_apply,fineCoords,← P.formCoords_base]
  change pauliCoeff b.1 ((covDiffAt X.fine (spikeG P (.inl i)).1).val b.2.1) = _
  rw [RealLinearMaps.covDiffAt_apply hL hn (Nat.zero_le k) hX,spike_unit]; rfl

end

section
open Quiet.Orbit
variable [NeZero L]

/-! The compact field and opposite-edge tests involve at most two entries.
Finitely many possible entry functions suffice on one neighbourhood of zero. -/
theorem finite_test {E F : Type} [TopologicalSpace E] [Zero E] (s : Choices (E → F)) (P : F → Prop) :
    ∀ᶠ w in 𝓝 (0:E), ∀ f ∈ s, (∀ᶠ z in 𝓝 (0:E), P (f z)) → P (f w) := by
  exact (eventually_all_finite s.fin).mpr fun _ _ => eventually_imp_distrib_left.mpr id

theorem uniform_point_facts (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w) := by
  let P (v : M × M) := v.1 ∈ compactGaugeGroup ∧ v.2 = v.1⁻¹
  let pair (f g : Input L k → M) := fun w => (f w, g w)
  have hf := (eventually_all_finite (Set.finite_Iic k)).mpr (fun j _ =>
    finite_test ((levelSet L k j).pair (levelSet L k j) pair) P)
  filter_upwards [finite_test (noiseSet L k) (· ∈ compactGaugeGroup),hf] with w hw ht n hn
  have hg := (cell_jet (k:=k) hL hk hn).germ
  constructor
  · exact fun i c => hw (fun z => (cellPoint hL hn z).noise i c) (noise_mem hL hn i c) (hg.mono fun _ h => h.1 i c)
  intro j hj; let f (b : Tower.Edge L n k j) := fun z : Input L k => levelField (cellPoint hL hn z) j b
  have hb (b : Tower.Edge L n k j) : P (f b w, f b.opposite w) := by
    refine ht j hj (pair (f b) (f b.opposite))
      (Choices.fromPair pair (level_mem hL hn hj b) (level_mem hL hn hj b.opposite)) ?_
    exact hg.mono fun _ h => ⟨(h.2 j hj).1 b trivial,(h.2 j hj).2 b trivial⟩
  exact ⟨fun b _ => (hb b).1,fun b _ => (hb b).2⟩

open Choices Helix.Uniform

/-! On one neighbourhood of the repeated cell, each shifted
constraint matrix has a fifth jet bounded independently of the volume. -/
theorem axis_entry (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k)
    {X : ChainPoint L n k} (h : IsCompactValued X) (c : Fin 3 × PositiveEdge L n k k) (i : LevelFormIndex L n k) :
    (Quiet.axisMap P X).map Complex.ofReal c i = pauli c.1 (shiftedGaugeValues X (spike P i) c.2.1) := by
  let B := shiftedGaugeMap X (spike P i); change Complex.ofReal (P.topFormCoords B c) = _
  rw [← P.topFormCoords_apply]; change pauliCoeff c.1 (B.val c.2.1) = _
  have hs := (chain_maps_at_compact_point L hL k n hk hn _ h).shifted_spec
  exact congrArg (pauli c.1) (congrFun (hs (spike P i)) c.2.1)

theorem axis_of_points (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hpoint : ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, IsCompactValued (cellPoint hL hn w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, ∀ [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)] (P : PauliCoordinates L n k),
    Jet (fun y => (Quiet.axisMap P (cellPoint hL hn (w+y))).map Complex.ofReal) 5 C := by
  obtain ⟨C,hC,hj⟩ := finite_jet _ (rowChoices (shiftSet L k)).fin 5
  let s := totalReach L k k
  let N := max (s.vals.ncard * ((k+1)*12)) (s.vals.ncard * 12); refine ⟨N*C,by positivity,?_⟩
  filter_upwards [hj,hpoint.eventually_nhds] with w hw hf n hn _ _ _ P
  let F (y : Input L k) := (Quiet.axisMap P (cellPoint hL hn y)).map Complex.ofReal
  have hz (c : Fin 3 × PositiveEdge L n k k) (i : LevelFormIndex L n k)
      (he : Away s (inputSite i) c.2.1.source.val) : ∀ᶠ y in 𝓝 w, F y c i = 0 := by
    filter_upwards [hf] with y hy
    unfold F; rw [axis_entry hL hk hn P (hy n hn),shift_zero hL hn P i _ c.2 he,map_zero]
  refine sparse_jet F w hC ?_ (fun c => support_bound (level_sparse k s c.2.1.source.val) (le_max_left ..) (hz c))
    (fun i => support_bound (edge_sparse k k s (inputSite i)) (le_max_right ..) (fun c => hz c i))
  intro c i; let G := fun z : Input L k => shiftedGaugeValues (cellPoint hL hn z) (spike P i) c.2.1
  have hg := row_mem c.1 (shift_mem hL hn P i c.2)
  have h₀ : ContDiffAt ℝ 5 G 0 := (cell_jet hL hk hn).shifted hL hk hn (spike P i) c.2
  apply (hw _ hg ((pauli c.1).contDiff.contDiffAt.comp (f:=G) 0 h₀)).congr
  filter_upwards [(tendsto_translate_zero w).eventually hf] with y hy
  exact axis_entry hL hk hn P (hy n hn) c i
end

section
open Choices
variable {j : ℕ}

/-! Each row of the averaging map reads just its own
refined block, using one of finitely many fixed functions of the input. -/
def readSet (L k : ℕ) : ℕ → Choices (Input L k → M)
  | 0 => spikes _
  | j+1 => avgSet L (levelSet L k j) (readSet L k j)

theorem read_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    (i : Idx L n k 0) (y : Vertex L n k j) :
    (fun w : Input L k => composedCubeAverage (cellPoint hL hn w) j (unitSite i) y) ∈ readSet L k j := by
  induction j with
  | zero => exact unit_mem i y
  | succ j ih =>
    have h : j < k := hj; simp only [composedCubeAverage]
    exact avg_mem (U:=fun w => levelField (cellPoint hL hn w) j)
      (V:=fun w => composedCubeAverage (cellPoint hL hn w) j (unitSite i)) hL hn h (level_mem hL hn h.le) (ih h.le) y

theorem read_zero (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) (X : ChainPoint L n k)
    (i : Idx L n k 0) (y : Vertex L n k j)
    (h : Away (reach L k j) i.2.val y.val) : composedCubeAverage X j (unitSite i) y = 0 := by
  induction j with
  | zero =>
    have hy : y ≠ i.2 := fun e => reach_ne h (congrArg Subtype.val e.symm)
    change unitSite i y = 0; simp [unitSite,hy]
  | succ j ih => simpa only [composedCubeAverage] using! average_zero hL hn hj h (ih (Nat.le_of_succ_le hj))
end

open Helix.Uniform

/-! Uniform fifth jets for the two rectangular blocks of the full ghost. -/
def readMatrix (X : ChainPoint L n k) : Matrix (Idx L n k k) (Idx L n k 0) ℂ :=
  Matrix.of fun u v => pauli u.1 (composedCubeAverage X k (unitSite v) u.2)

theorem readMatrix_eq [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k) (X : ChainPoint L n k)
    (h : ∀ z : vertexFunctionSpace L n k 0, (composedCubeAverageLinear X z).val = composedCubeAverage X k z.val) :
    avgMatrix P X = readMatrix X := by
  ext u v; rw [avgMatrix_apply]
  change pauliCoeff u.1 ((composedCubeAverageLinear X (spikeG P (.inl v)).1).val u.2) = _
  rw [h,spike_unit]; rfl

theorem ghost_entries [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ D A : ℝ, 0 ≤ D ∧ 0 ≤ A ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ {n : ℕ}
      [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
      [∀ j, DecidableEq (PositiveEdge L n k j)] [∀ j, DecidableEq (Idx L n k j)]
      [DecidableEq (GhostCoordIndex L n k)] (hn : 0 < n) (P : PauliCoordinates L n k),
      Jet (fun y => divergence P (cellPoint hL hn (w+y))) 5 D ∧
      Jet (fun y => avgMatrix P (cellPoint hL hn (w+y))) 5 A := by
  obtain ⟨D,hD,hd⟩ := finite_jet _ (diffSet L k).fin 5
  obtain ⟨A,hA,ha⟩ := finite_jet _ (rowChoices (readSet L k k)).fin 5
  let N := (reach L k k).vals.ncard * Fintype.card (Fin 3)
  -- The same finite window covers both endpoints of every fine bond.
  let R := totalReach L k 0; refine ⟨((R.vals.ncard * 12 : ℕ):ℝ)*D,(N:ℝ)*A,by positivity,by positivity,?_⟩
  filter_upwards [hd,ha,(uniform_point_facts hL hk).eventually_nhds] with w hd ha hr
  intro n _ _ _ _ _ hn P
  have sites (s : Shifts L) (p : FourTorus L n) := index_sparse s (fun v : Idx L n k 0 => v.2.val - p) Prod.fst
      (fun a b h e => Prod.ext e (Subtype.ext (by simpa using congrArg (· + p) h)))
  constructor
  · refine (sparse_jet (fun x => Matrix.of (diffEntry (cellPoint hL hn x).fine)) w hD ?_ ?_ ?_).congr ?_
    · exact fun i b => hd _ (diff_mem hL hn i b) (diff_smooth hL hk hn i b)
    · exact fun i => support_bound (edge_sparse k 0 R i.2.val) le_rfl
        (fun b h => Eventually.of_forall fun _ => diff_zero hL _ i b h)
    · exact fun b => support_bound (sites R b.2.1.source.val) (Nat.mul_le_mul_left _ (by simp))
        (fun i h => Eventually.of_forall fun _ => diff_zero hL _ i b h)
    · filter_upwards [(tendsto_translate_zero w).eventually hr] with y hy
      exact Matrix.ext fun i b => divergence_apply hL hn P (X:=cellPoint hL hn (w+y))
        ((hy n hn).2 0 (Nat.zero_le _)) i b
  · have hz (u : Idx L n k k) (v : Idx L n k 0) (h : Away (reach L k k) v.2.val u.2.val) :
        ∀ᶠ z in 𝓝 w, readMatrix (cellPoint hL hn z) u v = 0 := Eventually.of_forall fun z => by
      rw [readMatrix,of_apply,read_zero hL hn le_rfl _ _ _ h,map_zero]
    refine (sparse_jet (fun x => readMatrix (cellPoint hL hn x)) w hA (@fun u v => ?_) ?_ ?_).congr ?_
    · have h := (Quiet.Orbit.cell_jet hL hk hn).jet_mean hL hn (l:=fun _ => unitSite v)
        (fun _ => contDiffAt_const) le_rfl u.2
      exact ha _ (row_mem u.1 (read_mem hL hn le_rfl v u.2)) ((pauli u.1).contDiff.contDiffAt.comp 0 h)
    · exact fun u => support_bound (sites (reach L k k) u.2.val) le_rfl (hz u)
    · exact fun v => support_bound (index_sparse (reach L k k) (fun u : Idx L n k k => v.2.val - u.2.val) Prod.fst
        (fun a b h e => Prod.ext e (Subtype.ext (by simpa using congrArg (v.2.val - ·) h))))
        le_rfl (fun u => hz u v)
    · filter_upwards [(tendsto_translate_zero w).eventually hr] with y hy
      exact readMatrix_eq P _ (chain_maps_at_compact_point L hL k n hk hn _ (hy n hn)).mean_apply

section
open FlatMode Quiet
variable [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [DecidableEq (GhostCoordIndex L n k)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (P : PauliCoordinates L n k) (X : ChainPoint L n k)
local notation "F" => vertexFunctionSpace L n k 0
local notation "A" => avgMatrix P X
local notation "B" => divergence P X
local notation "H" => gaugeRows (Quiet.Noise L n k) ((L:ℝ)^(4*k)) B A

/-! Factor the actual polarized residual as the Gram matrix of the
projected divergence in the fine vertex Pauli basis. -/
theorem residual_column (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (q : LevelFormIndex L n k) :
    (H).col q = fun i => (Quiet.lower P (residual X (spike P q)) i : ℂ) := by
  let G := fromCols B (0 : Matrix (Idx L n k 0) (Quiet.Noise L n k) ℂ)
  change G.col q - ((L:ℝ)^(4*k)) • (Aᴴ *ᵥ (A *ᵥ G.col q)) = _
  unfold G; simpa only [← divergence_read P X hL hn] using! gauge_column P X (spike P q).1

theorem residual_gram (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    (polar P (residualPart X)).map Complex.ofReal = Hᴴ * H := by
  have he (i : Idx L n k 0) (q : LevelFormIndex L n k) : H i q = (Quiet.lower P (residual X (spike P q)) i : ℂ) :=
    congrFun (residual_column P X hL hn q) i
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply,residual_polar,Matrix.mul_apply,conjTranspose_apply,he,Complex.star_def,
    Complex.conj_ofReal,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
end

variable [NeZero L]

/-! Both the ghost and the gauge projection have bounded derivatives through
fifth order in operator norm independently of the torus side length. -/
theorem ghostMatrix_jet (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ w : Input L k in 𝓝 0, ∀ {n : ℕ} [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    [∀ j, DecidableEq (Idx L n k j)] [DecidableEq (GhostCoordIndex L n k)],
    ∀ (hn : 0 < n) (P : PauliCoordinates L n k), Jet (fun y => ghostMatrix hL hn P (w+y)) 5 C := by
  obtain ⟨D,A,hD,hA,he⟩ := ghost_entries hL hk
  refine ⟨joinPrice 5 (joinPrice 5 (2^5*D*D) A) (joinPrice 5 A 0),
    by unfold joinPrice; positivity,?_⟩
  filter_upwards [he] with w hw n _ _ _ _ _
  let dG : DecidableEq (GhostCoordIndex L n k) :=
    inferInstanceAs (DecidableEq (Idx L n k 0 ⊕ Idx L n k k))
  intro d hn P; cases Subsingleton.elim dG d
  obtain ⟨hd,ha⟩ := hw hn P
  simpa only [ghostMatrix,ghost_factor hL hn,Matrix.fromRows_fromCols_eq_fromBlocks] using!
    (hd.matMul hd.adjoint).bordered ha

theorem residual_bound (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    PolarBound hL k (fun {_} X _ => residualPart X) := by
  obtain ⟨C,D,hC,hD,he⟩ := ghost_entries hL hk
  refine ⟨gaugePrice 5 C D ((L:ℝ)^(4*k)),by dsimp only [gaugePrice,joinPrice]; positivity,?_⟩
  filter_upwards [he] with w hw n hn fV fP dP P
  obtain ⟨hB,hA⟩ := hw hn P
  apply (Jet.gaugeGram (Quiet.Noise L n k) (c:=(L:ℝ)^(4*k)) (by positivity) hB hA).congr
  exact Eventually.of_forall fun y => residual_gram P (cellPoint hL hn (w+y)) hL hn
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
