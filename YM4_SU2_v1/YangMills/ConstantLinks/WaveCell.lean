import YangMills.ConstantLinks.TangentFixed

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Tower Matrices
local notation "M" => ComplexMatrix2
section
open FlatMode PeriodicLattice TheStatementsProvedTogether FibreActionProof Quiet.Orbit
variable {L n k j : ℕ}
local notation "T" => Vertex L n k k

/-! Store one representative on each top-cell orbit. For depth k every
periodic field and multiplier is determined by data independent of n. -/
abbrev CellEdge (L k j : ℕ) := Fin 4 → Alias (L^(k-j)) → ComplexMatrix2.hermitianTraceless
abbrev CellData (L k : ℕ) := (CellEdge L k 0 × ((i : Fin k) → CellEdge L k (i+1))) × CellEdge L k k

def cellSite (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) :
    Alias (L^(k-j)) × T ≃ Vertex L n k j :=
  Equiv.ofBijective _ (cell_bijective hL hn (k-j) _ _ (by unfold levelDepth; omega)
    (by unfold levelDepth; omega))

def edgeSample (f : edgeFormSpace L n k j) : CellEdge L k j := fun μ a => ⟨f.val
    (Bond.forwardFrom (offsetSite 0 (digit a)) μ), f.property.1 _ (TrivialFieldSmoothingStep.forwardFrom_pos _ _)⟩

theorem cellSite_eq (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j ≤ k) (a : Alias (L^(k-j))) (r : T) : cellSite hL hn hj (a,r) = offsetSite 0 (digit a) + step r j := by
  change offsetSite (step r j) (digit a) = offsetSite 0 (digit a) + step r j; simp [offsetSite,add_comm]

theorem recover (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    (f : edgeFormSpace L n k j) (hf : ∀ r : T, pull r f = f) (μ : Fin 4) (a : Alias (L^(k-j))) (r : T) :
    f.val (Bond.forwardFrom (cellSite hL hn hj (a,r)) μ) = (edgeSample f μ a).val := by
  let x : Vertex L n k j := offsetSite 0 (digit a)
  have he := slide hL.pos hj r f x _ (along hL.pos hj r x) μ
  rw [hf] at he; simpa only [cellSite_eq] using! he.symm

theorem cell_ext (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) {f g : edgeFormSpace L n k j}
    (h : ∀ μ a r, f.val (Bond.forwardFrom (cellSite hL hn hj (a,r)) μ) =
      g.val (Bond.forwardFrom (cellSite hL hn hj (a,r)) μ)) : f = g := by
  apply edgeForm_ext; rintro b ⟨μ,hμ⟩
  have he : b = Bond.forwardFrom b.source μ := Bond.ext rfl (sub_eq_iff_eq_add'.mp hμ)
  obtain ⟨⟨a,r⟩,hs⟩ := (cellSite hL hn hj).surjective b.source; rw [he,← hs,h]

def sample : (periodic (L:=L) (n:=n) (k:=k)) →ₗ[ℝ] CellData L k where
  toFun x := ((edgeSample x.val.1.1,fun i => edgeSample (x.val.1.2 i)),edgeSample x.val.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

instance cellEdge_finite (L k j : ℕ) : Module.Finite ℝ (CellEdge L k j) := by
  have : Module.Finite ℝ M := by unfold ComplexMatrix2; infer_instance
  have : Module.Finite ℝ ComplexMatrix2.hermitianTraceless := inferInstance
  have : Module.Finite ℝ (Alias (L^(k-j)) → ComplexMatrix2.hermitianTraceless) := inferInstance
  exact inferInstanceAs (Module.Finite ℝ (Fin 4 → Alias (L^(k-j)) → ComplexMatrix2.hermitianTraceless))

instance cellData_finite (L k : ℕ) : Module.Finite ℝ (CellData L k) := by
  have : Module.Finite ℝ ((i : Fin k) → CellEdge L k (i+1)) := inferInstance
  unfold CellData; infer_instance

/-- Tile positive edges with the same data in every translated cell.
The odd extension is linear because the positive edges determine a form. -/
private theorem tile (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) :
    ∃ F : CellEdge L k j →ₗ[ℝ] edgeFormSpace L n k j, ∀ g μ a (t : T),
      (F g).val (Bond.forwardFrom (cellSite hL hn hj (a,t)) μ) = (g μ a).val := by
  let e := axisIndex (n:=n) hL hj; let p := cellSite hL hn hj
  let b (g : CellEdge L k j) (c : PositiveEdge L n k j) := g (e.symm c).1 (p.symm (e.symm c).2).1
  have hx := Tower.RealLinearMaps.orientationThroughTop hL hn j hj
  choose f hf using fun g => pack hx (fun c => (b g c).val) (fun c => (b g c).property)
  have h (g) (μ : Fin 4) (a : Alias (L^(k-j))) (t : T) : (f g).val (Bond.forwardFrom (p (a,t)) μ) = (g μ a).val := by
    simpa only [b,Equiv.symm_apply_apply] using! hf g (e (μ,p (a,t)))
  let F : CellEdge L k j →ₗ[ℝ] edgeFormSpace L n k j :=
    { toFun := f
      map_add' := fun x y => cell_ext hL hn hj fun μ a t =>
        (h (x+y) μ a t).trans (congrArg₂ (· + ·) (h x μ a t).symm (h y μ a t).symm)
      map_smul' := fun c x => cell_ext hL hn hj fun μ a t =>
        (h (c • x) μ a t).trans (congrArg (c • ·) (h x μ a t).symm) }
  exact ⟨F,h⟩
end

section
open scoped Matrix.Norms.L2Operator
section
open Filter Topology TheStatementsProvedTogether Quiet.Orbit
variable {L k n : ℕ}

/-! The orbit chart as a joint function of the winding angle and a
single periodic cell of variation data. -/
def unitProbe (L k : ℕ) (i : Fin 3) : ComplexMatrix2.hermitianTraceless :=
  ⟨permanent L k i,ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless i)⟩

def probe (L k : ℕ) (μ : Fin 4) (i : Fin 3) : CellData L k :=
  ((fun ν _ => if ν = μ then unitProbe L k i else 0,0),0)

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
def extendCell (k : ℕ) : CellData L k →ₗ[ℝ] FullForms L n k := ((tile hL hn (Nat.zero_le k)).choose.prodMap
    (LinearMap.piMap fun i : Fin k => (tile hL hn i.isLt).choose)).prodMap (tile hL hn (le_refl k)).choose

abbrev Input (L k : ℕ) := ℝ × CellData L k

def cellPoint (w : Input L k) : ChainPoint L n k :=
  let Z := extendCell hL hn k
  expMove ((Z w.2).1 - w.1 • (Z (probe L k 0 2)).1) (quietPoint (links L n k w.1 0))

theorem cellPoint_zero : cellPoint hL hn (0 : Input L k) = unitPoint L n k := by
  simp [cellPoint,Quiet.links_zero,expMove,quietPoint,unitPoint,ComplexMatrix2.matExp]
  funext b; simp [PeriodicLattice.expTwist,ComplexMatrix2.matExp]

open FlatMode PeriodicLattice RankTransport RankTransport.Choices

variable (z : CellData L k)

/-! On a fixed periodic cell the input letters are read directly from a
finite collection of samples, regardless of the number of translated cells. -/
theorem extend_fine (μ : Fin 4) (a : Alias (L^(k-0))) (r : Vertex L n k k) :
    (extendCell hL hn k z).1.1.val (Bond.forwardFrom (cellSite hL hn (Nat.zero_le _) (a,r)) μ) =
      (z.1.1 μ a).val := (tile hL hn (Nat.zero_le k)).choose_spec z.1.1 μ a r

theorem extend_noise (i : Fin k) (μ : Fin 4) (a : Alias (L^(k-(i+1)))) (r : Vertex L n k k) :
    ((extendCell hL hn k z).1.2 i).val (Bond.forwardFrom (cellSite hL hn i.isLt (a,r)) μ) =
      (z.1.2 i μ a).val := (tile hL hn i.isLt).choose_spec (z.1.2 i) μ a r

theorem extend_multiplier (μ : Fin 4) (a : Alias (L^(k-k))) (r : Vertex L n k k) :
    (extendCell hL hn k z).2.val (Bond.forwardFrom (cellSite hL hn le_rfl (a,r)) μ) =
      (z.2 μ a).val := (tile hL hn (le_refl k)).choose_spec z.2 μ a r

/-- The sampled periodic tangent is recovered exactly. -/
theorem extend_sample (x : periodic (L:=L) (n:=n) (k:=k)) : extendCell hL hn k (sample x) = x.val := by
  have ht {j} (hj : j ≤ k) (f : edgeFormSpace L n k j) (hf : ∀ t : Vertex L n k k, pull t f = f) :
      (tile hL hn hj).choose (edgeSample f) = f :=
    cell_ext hL hn hj fun μ a r => ((tile hL hn hj).choose_spec _ μ a r).trans (recover hL hn hj f hf μ a r).symm
  exact Prod.ext (Prod.ext (ht (Nat.zero_le k) _ (fun t => congrArg Prod.fst (x.property t).1))
    (funext fun i => ht i.isLt _ (fun t => congrFun (congrArg Prod.snd (x.property t).1) i)))
    (ht le_rfl _ fun t => (x.property t).2)

def noiseSet (L k : ℕ) : Choices (Input L k → M) := allOf fun t : Σ i : Fin k, Fin 4 × Alias
    (L^(k-(i+1))) => fun w : Input L k => ComplexMatrix2.matExp (Complex.I • (w.2.1.2 t.1 t.2.1 t.2.2).val)

theorem noise_mem (i : Fin k) (c : PositiveEdge L n k (i+1)) :
    (fun w : Input L k => (cellPoint hL hn w).noise i c) ∈ noiseSet L k := by
  obtain ⟨⟨μ,y⟩,rfl⟩ := (axisIndex hL i.isLt).surjective c
  obtain ⟨⟨a,r⟩,rfl⟩ := (cellSite hL hn i.isLt).surjective y; refine ⟨⟨i,μ,a⟩,funext fun w => ?_⟩
  change _ = ComplexMatrix2.matExp (Complex.I •
    (((extendCell hL hn k w.2).1.2 i).val (Bond.forwardFrom (cellSite hL hn i.isLt (a,r)) μ) -
      w.1 • ((extendCell hL hn k (probe L k 0 2)).1.2 i).val (Bond.forwardFrom (cellSite hL hn i.isLt (a,r)) μ))) * 1
  rw [extend_noise,extend_noise]; simp [probe]

def fineLetter (L k : ℕ) (μ : Fin 4) (a : Alias (L^(k-0))) (w : Input L k) :=
  ComplexMatrix2.matExp (Complex.I • ((w.2.1.1 μ a).val - w.1 • ((probe L k 0 2).1.1 μ a).val)) * linkAxis L k w.1 0 μ

def fineSet (L k : ℕ) : Choices (Input L k → M) :=
  oriented (allOf fun t : Fin 4 × Alias (L^(k-0)) => fineLetter L k t.1 t.2)

theorem fine_mem (b : Tower.Edge L n k 0) : (fun w : Input L k => (cellPoint hL hn w).fine b) ∈ fineSet L k := by
  let A (w : Input L k) := (extendCell hL hn k w.2).1.1.val - w.1 • (extendCell hL hn k (probe L k 0 2)).1.1.val
  simp only [cellPoint,expMove,quietPoint,fineSet,Prod.fst_sub,Prod.smul_fst, Submodule.coe_sub,Submodule.coe_smul]
  refine oriented_twist_mem (X:=A) (U:=fun w => links L n k w.1 0)
    (s:=allOf fun t : Fin 4 × Alias (L^(k-0)) => fineLetter L k t.1 t.2) ?_ b
  intro c; obtain ⟨⟨μ,y⟩,rfl⟩ := (axisIndex hL (Nat.zero_le k)).surjective c
  obtain ⟨⟨a,r⟩,rfl⟩ := (cellSite hL hn (Nat.zero_le k)).surjective y; refine ⟨(μ,a),funext fun w => ?_⟩
  let e := Bond.forwardFrom (cellSite hL hn (Nat.zero_le k) (a,r)) μ
  change fineLetter L k μ a w = ComplexMatrix2.matExp (Complex.I • A w e) * links L n k w.1 0 e
  simp only [e,A,Pi.sub_apply,Pi.smul_apply,extend_fine,links_forward hL,fineLetter]
end

open Matrix Filter Topology HelixRank
variable {L n k : ℕ} [∀ j, Fintype (PositiveEdge L n k j)]
    [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [DecidableEq (GhostCoordIndex L n k)]

/-! Unweighted physical ghost operator along a repeated-cell perturbation. -/
def ghostMatrix (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) (w : Input L k) := realLift (Quiet.ghostReal P (cellPoint hL hn w))

theorem ghostMatrix_zero (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (P : PauliCoordinates L n k) : ghostMatrix hL hn P 0 = realGhost P 0 := by
  rw [ghostMatrix,cellPoint_zero,realGhost]
  simp only [Prod.fst_zero, Prod.snd_zero, Quiet.links_zero]; rfl
end

open PeriodicLattice Matrix Filter Topology TheStatementsProvedTogether RankTransport
variable {L n k j : ℕ}
section
open Choices
variable {E : Type}

/-! Finite families of arithmetic chain fields on the repeated cell. -/
/-- Fine fields and noises may come from any fixed families of profiles.
This recursion applies to the original cell and to each of its variations. -/
def levelProfiles (L : ℕ) (f g : Choices (E → M)) : ℕ → Choices (E → M)
  | 0 => f
  | j+1 => oriented (g.pair (normalizedSet L (levelProfiles L f g j)) (· * ·))

theorem level_mem_of (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (Y : E → ChainPoint L n k)
    {f g : Choices (E → M)} (hf : ∀ b, (fun w => (Y w).fine b) ∈ f) (hg : ∀ i c, (fun w => (Y w).noise i c) ∈ g)
    (hj : j ≤ k) (b : Tower.Edge L n k j) : (fun w => levelField (Y w) j b) ∈ levelProfiles L f g j := by
  induction j with
  | zero => exact hf b
  | succ j ih =>
    have h : j < k := hj; simp only [levelField,dif_pos h,levelProfiles]
    refine oriented_mem (U:=fun w c => (Y w).noise ⟨j,h⟩ c * normalizedMean (levelField (Y w) j) c.1) (fun c => ?_) b
    exact fromPair (· * ·) (hg ⟨j,h⟩ c) (normalized_mem (U:=fun w => levelField (Y w) j) hL hn h (ih h.le) c)

def levelSet (L k : ℕ) := levelProfiles L (fineSet L k) (noiseSet L k)

theorem level_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) (b : Tower.Edge L n k j) :
    (fun w : Input L k => levelField (cellPoint hL hn w) j b) ∈ levelSet L k j :=
  level_mem_of hL hn (cellPoint hL hn) (fine_mem hL hn) (noise_mem hL hn) hj b

/-! The positive tangent, contour drift and full shifted constraint
use fixed finite collections of cell profiles at every volume. -/
def tangentSet (L k : ℕ) : ℕ → Choices ((Input L k) → M)
  | 0 => spikeSet (Input L k)
  | j+1 => (conjSet (noiseSet L k) (leftSet L (levelSet L k j) (tangentSet L k j))).pair
      (spikeSet (Input L k)) (· + ·)

def driftSet (L k : ℕ) : ℕ → Choices ((Input L k) → M)
  | 0 => allOf fun _ : Unit => (0 : (Input L k) → M)
  | j+1 => (avgSet L (levelSet L k j) (driftSet L k j)).pair
      (localDriftSet L (levelSet L k j) (tangentSet L k j)) (· + ·)

def shiftSet (L k : ℕ) : Choices ((Input L k) → M) :=
  (tangentSet L k k).pair (driftDiffSet (levelSet L k k) (driftSet L k k)) (· + ·)

open Tube
local notation "D" => Fin 4 → ℤ

/-! The finite windows of lattice displacements visited in the recursive
evaluation are uniform in the torus period. -/
abbrev Shifts (L : ℕ) := Choices (∀ n : ℕ, FourTorus L n)

def window (L k j : ℕ) : Shifts L := by
  let _ : Fintype {z // nearOrigin (6*L) z} := (near_finite L 6).fintype
  exact allOf fun z : {z // nearOrigin (6*L) z} => fun n => (offsetSite (0 : Vertex L n k j) z.1).val

def spread (s : Shifts L) : Shifts L := ⟨{0} ∪ s.vals,(Set.finite_singleton _).union s.fin⟩

def reach (L k : ℕ) : ℕ → Shifts L
  | 0 => allOf fun _ : Unit => 0
  | j+1 => spread ((reach L k j).pair (window L k j) (· + ·))

def totalReach (L k j : ℕ) : Shifts L := (reach L k k).pair (window L k j) (· + ·)

def Away (s : Shifts L) (p y : FourTorus L n) : Prop := ∀ g ∈ s, p - y ≠ g n

theorem reach_ne {p y : FourTorus L n} (h : Away (reach L k j) p y) : p ≠ y := fun e => by
  suffices hz : (0 : ∀ n : ℕ, FourTorus L n) ∈ reach L k j from h _ hz (sub_eq_zero.mpr e)
  cases j with
  | zero => exact ⟨(),rfl⟩
  | succ i => exact Or.inl rfl

theorem Away.drop {p : FourTorus L n} {s : Shifts L} {q : ℤ} {y : Site L n q}
    (h : Away (s.pair (window L k j) (· + ·)) p y.val) (hL : 0 < L) (hq : q ≤ levelDepth k j)
    {z : D} (hz : nearOrigin (6*L) z) : Away s p (offsetSite (y.toSublattice (levelDepth k j)) z).val := by
  intro g hg he; let t : ∀ n, FourTorus L n := fun n => (offsetSite (0:Vertex L n k j) z).val
  have ht : t ∈ window L k j := ⟨⟨z,hz⟩,rfl⟩; apply h _ (fromPair (· + ·) hg ht)
  rw [Pi.add_apply,← he]
  simp only [t, offsetSite,zero_add,AddSubgroup.coe_add,YangMills.SharedProofs.coe_toSublattice hL hq]; abel

theorem next_away {p : FourTorus L n} {y : Vertex L n k (j+1)} (h : Away (reach L k (j+1)) p y.val) (hL : 0 < L)
    {z : D} (hz : nearOrigin (6*L) z) : Away (reach L k j) p (offsetSite (y.toSublattice (levelDepth k j)) z).val := by
  refine Away.drop (k:=k) (j:=j) (y:=y) ?_ hL (by unfold levelDepth;omega) hz
  exact fun g hg => h g (Or.inr hg)

open BlockPaths Helix.Uniform

/-! Recursive locality of the tangent and gauge correction. No
smoothness, positivity or compactness of the background is used. -/
theorem away_endpoints {p : FourTorus L n} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (c : PositiveEdge L n k j) (h : Away (totalReach L k j) p c.1.source.val) :
    Away (reach L k k) p c.1.source.val ∧ Away (reach L k k) p c.1.target.val := by
  have hw {z} (hz : nearOrigin (6*L) z) : Away (reach L k k) p
      (offsetSite c.1.source z).val := by
    have he : c.1.source.toSublattice (levelDepth k j) = c.1.source := by
      apply Subtype.ext; rw [YangMills.SharedProofs.coe_toSublattice hL.pos le_rfl]
    have hd := Away.drop (s:=reach L k k) (k:=k) (j:=j) (y:=c.1.source) h hL.pos le_rfl hz; rwa [he] at hd
  have hs := hw (z:=0) (fun μ => by simp); rw [offsetSite_zero] at hs
  obtain ⟨ν,hν⟩ := c.2
  have ht := hw (z:=Pi.single ν 1) (fun μ => by
    have hu := nearOrigin.step (L:=L) ν (a:=1) (by simp;exact hL.pos) μ
    exact hu.trans (by omega))
  rw [offsetSite_single,one_smul,← sub_eq_iff_eq_add'.mp hν] at ht; exact ⟨hs,ht⟩

/-- Averaging enlarges the set of possible input displacements by just one window. -/
theorem average_zero (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) {y : Vertex L n k
    (j+1)} {p : FourTorus L n} (h : Away (reach L k (j+1)) p y.val) {V : Edge L n k j → M} {f : Vertex L n k j → M}
    (hf : ∀ x : Vertex L n k j, Away (reach L k j) p x.val → f x = 0) : adjointCubeAverage V f y = 0 := by
  rw [adjointCubeAverage,offset_sum hL hn hj]
  suffices (∑ᶠ z ∈ blockIndexBox L, ComplexMatrix2.conjugateBy
      (anchorMeanContourHolonomy V y (offsetSite (y.toSublattice (levelDepth k j)) z))
      (f (offsetSite (y.toSublattice (levelDepth k j)) z))) = 0 by rw [this,smul_zero]
  refine Eq.trans (finsum_mem_congr rfl (g:=fun _ => (0 : M)) (fun z hz => ?_)) (by simp)
  have he := hf _ (next_away h hL.pos (fun μ => (nearOrigin.from_box hz μ).trans (by omega)))
  simp [ComplexMatrix2.conjugateBy,he]
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
  [∀ j, DecidableEq (PositiveEdge L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
  (P : PauliCoordinates L n k) (i : LevelFormIndex L n k)

theorem tangent_mem (hj : j ≤ k) (c : PositiveEdge L n k j) :
    (fun w : (Input L k) => tangentTransport (cellPoint hL hn w) (spike P i) j c.1) ∈ tangentSet L k j := by
  induction j with
  | zero =>
    simp only [tangentTransport,spike_base]; exact ⟨(fun a => decide (Sum.inl (a,c) = i)),rfl⟩
  | succ j ih =>
    have h : j < k := hj
    have he := left_mem (U:=fun w : (Input L k) => levelField (cellPoint hL hn w) j) (X:=fun w : (Input L k) =>
      tangentTransport (cellPoint hL hn w) (spike P i) j) hL hn h (level_mem hL hn h.le) (ih h.le) c
    simp only [tangentTransport,dif_pos h,extendOddly,if_pos c.2,dif_pos c.2,spike_part]
    have hs : (fun _ : Input L k => spikeValue (fun a => decide (Sum.inr ⟨⟨j,h⟩,(a,c)⟩ = i))) ∈ spikeSet (Input L k) :=
      ⟨(fun a => decide (Sum.inr ⟨⟨j,h⟩,(a,c)⟩ = i)),rfl⟩
    exact fromPair (· + ·) (conj_mem (noise_mem hL hn ⟨j,h⟩ c) he) hs

theorem drift_mem (hj : j ≤ k) (y : Vertex L n k j) :
    (fun w : (Input L k) => chainDrift (cellPoint hL hn w) (spike P i) j y) ∈ driftSet L k j := by
  induction j with
  | zero => exact fromAll (fun _ : Unit => (0 : (Input L k) → M)) ()
  | succ j ih =>
    have h : j < k := hj; let U := fun w : (Input L k) => levelField (cellPoint hL hn w) j
    have ha := avg_mem (U:=U) (V:=fun w => chainDrift (cellPoint hL hn w) (spike P i) j)
      hL hn h (level_mem hL hn h.le) (ih h.le) y
    have he := localDrift_mem (U:=U) (X:=fun w => tangentTransport (cellPoint hL hn w) (spike P i) j) hL hn h
      (level_mem hL hn h.le) (tangent_mem hL hn P i h.le) y
    exact fromPair (· + ·) ha he

theorem shift_mem (c : PositiveEdge L n k k) :
    (fun w : (Input L k) => shiftedGaugeValues (cellPoint hL hn w) (spike P i) c.1) ∈ shiftSet L k := by
  have he := drift_diff_mem (U:=fun w : (Input L k) => levelField (cellPoint hL hn w) k) (V:=fun w =>
    chainDrift (cellPoint hL hn w) (spike P i) k) c (level_mem hL hn le_rfl c.1) (drift_mem hL hn P i le_rfl)
  exact fromPair (· + ·) (tangent_mem hL hn P i le_rfl c) he

variable (X : ChainPoint L n k)

include hL hn in
theorem tangent_zero (hj : j ≤ k) (c : PositiveEdge L n k j)
    (h : Away (reach L k j) (inputSite i) c.1.source.val) : tangentTransport X (spike P i) j c.1 = 0 := by
  induction j with
  | zero => exact base_zero P i c (reach_ne h)
  | succ j ih =>
    have hl : j < k := hj
    have hq : QuietWindow c.1.source (tangentTransport X (spike P i) j) := by
      exact fun z hz μ => ih hl.le (axisIndex hL hl.le (μ,_)) (next_away h hL.pos hz)
    have he : holLeftDifferential normalizedMean (levelField X j)
        (tangentTransport X (spike P i) j) c.1 = 0 := by
      obtain ⟨⟨μ,y⟩,rfl⟩ := (axisIndex hL hj).surjective c; exact hq.left hL hn hl _ μ
    simp only [tangentTransport,dif_pos hl,extendOddly,if_pos c.2,dif_pos c.2,he,
      part_zero P i ⟨j,hl⟩ c (reach_ne h),ComplexMatrix2.conjugateBy,mul_zero,zero_mul,add_zero]

include hL hn in
theorem drift_zero (hj : j ≤ k) (y : Vertex L n k j) (h : Away (reach L k j) (inputSite i) y.val) :
    chainDrift X (spike P i) j y = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hl : j < k := hj
    have hq : QuietWindow y (tangentTransport X (spike P i) j) := by
      exact fun z hz μ => tangent_zero hL hn P i X hl.le (axisIndex hL hl.le (μ,_)) (next_away h hL.pos hz)
    rw [chainDrift,Pi.add_apply,hq.drift hL hn hl,add_zero]; exact average_zero hL hn hl h (ih hl.le)

include hL hn in
theorem shift_zero (c : PositiveEdge L n k k) (h : Away (totalReach L k k) (inputSite i) c.1.source.val) :
    shiftedGaugeValues X (spike P i) c.1 = 0 := by
  obtain ⟨hs,ht⟩ := away_endpoints hL c h
  simp only [shiftedGaugeValues,Pi.add_apply,covDiff,extendOddly,if_pos c.2,
    tangent_zero hL hn P i X le_rfl c hs,drift_zero hL hn P i X le_rfl _ hs,
    drift_zero hL hn P i X le_rfl _ ht,ComplexMatrix2.conjugateBy,mul_zero,zero_mul,sub_zero,add_zero]
end

/-! A displacement and the colour, axis and scale determine each index.
Consequently profile support can be counted without a volume factor. -/
theorem index_sparse {I T : Type} [Fintype T] (s : Shifts L) (d : I → FourTorus L n) (t : I → T)
    (hi : ∀ i j, d i = d j → t i = t j → i = j) :
    ∃ S : Finset I, S.card ≤ s.vals.ncard * Fintype.card T ∧ ∀ i ∉ S, ∀ g ∈ s, d i ≠ g n := by
  let := s.fin.fintype
  obtain ⟨S,hs,hz⟩ := index_sparse_of_map (fun z : s.vals => z.val n) d t hi
  rw [Nat.card_coe_set_eq] at hs; exact ⟨S,hs,fun i h g hg => hz i h ⟨g,hg⟩⟩

private noncomputable def levelTag : LevelFormIndex L n k → Option (Fin k) × Fin 3 × Fin 4
  | .inl b => (none,b.1,b.2.property.choose)
  | .inr p => (some p.1,p.2.1,p.2.2.property.choose)

private theorem level_tag (i j : LevelFormIndex L n k) (hp : inputSite i = inputSite j)
    (ht : levelTag i = levelTag j) : i = j := by
  rcases i with a|⟨i,a⟩ <;> rcases j with b|⟨j,b⟩ <;> simp only [levelTag,Prod.mk.injEq,
    Option.some.injEq,reduceCtorEq,false_and,true_and] at ht
  · exact congrArg Sum.inl (Prod.ext ht.1 (edge_tag hp ht.2))
  obtain ⟨rfl,hh,he⟩ := ht; exact congrArg (fun z => Sum.inr (Sigma.mk i z)) (Prod.ext hh (edge_tag hp he))

theorem level_sparse (k : ℕ) (s : Shifts L) (p : FourTorus L n) :
    ∃ S : Finset (LevelFormIndex L n k), S.card ≤ s.vals.ncard * ((k+1)*12) ∧ ∀ i ∉ S, Away s (inputSite i) p := by
  simpa only [Away, show 3 * 4 = 12 from rfl,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using
    index_sparse s (fun i : LevelFormIndex L n k => inputSite i - p) levelTag
      (fun i j h => level_tag i j (by simpa using congrArg (· + p) h))

theorem level_out_sparse (k : ℕ) (s : Shifts L) (p : FourTorus L n) :
    ∃ S : Finset (LevelFormIndex L n k), S.card ≤ s.vals.ncard * ((k+1)*12) ∧ ∀ i ∉ S, Away s p (inputSite i) := by
  simpa only [Away, show 3 * 4 = 12 from rfl,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using
    index_sparse s (fun i : LevelFormIndex L n k => p - inputSite i) levelTag
      (fun i j h => level_tag i j (by simpa using congrArg (p - ·) h))

theorem edge_sparse (k j : ℕ) (s : Shifts L) (p : FourTorus L n) :
    ∃ S : Finset (Fin 3 × PositiveEdge L n k j), S.card ≤ s.vals.ncard * 12 ∧ ∀ i ∉ S, Away s p i.2.1.source.val := by
  simpa only [Away, show 3 * 4 = 12 from rfl,Fintype.card_prod,Fintype.card_fin] using
    index_sparse s (fun i : Fin 3 × PositiveEdge L n k j => p - i.2.1.source.val)
      (fun i => (i.1,i.2.property.choose)) (fun _ _ h e =>
        Prod.ext (Prod.mk.inj e).1 (edge_tag (by simpa using congrArg (p - ·) h) (Prod.mk.inj e).2))

theorem top_bare_sparse (k : ℕ) (s : Shifts L) (p : FourTorus L n) :
    ∃ S : Finset (PositiveEdge L n k k), S.card ≤ s.vals.ncard * 4 ∧ ∀ i ∉ S, Away s p i.1.source.val := by
  simpa only [Away,Fintype.card_fin] using index_sparse s (fun i : PositiveEdge L n k k => p - i.1.source.val)
      (fun i => i.property.choose) (fun _ _ h => edge_tag (by simpa using congrArg (p - ·) h))
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
