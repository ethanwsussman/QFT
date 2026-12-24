import YangMills.Gibbs.Coordinates.ElementaryBoundsOfOneStepProof
import YangMills.Gibbs.Towers.TheFunctionalInTheBackgroundGauge
import YangMills.Lattice.Coordinates.AmbientSpaceOfTheRealPairsOnADomain
open Set
namespace YangMills.Construction.Tower
namespace CubeAverages
variable {L n k : ℕ}
private theorem nsmul_pointOnAxis (N : ℕ) (μ : Fin 4) (t : ℝ) :
    N • PeriodicLattice.pointOnAxis L n μ t = PeriodicLattice.pointOnAxis L n μ ((N : ℝ) * t) := by
  unfold PeriodicLattice.pointOnAxis; rw [← nsmul_eq_mul, AddCircle.coe_nsmul, Pi.single_smul']
theorem coe_pow_nsmul_unitStep (hL : 0 < L) {j j' : ℤ} (r : ℕ) (e : j' = j + r) (μ : Fin 4) :
    (((L ^ r) • PeriodicLattice.unitStep L n j' μ : PeriodicLattice.Site L n j') : PeriodicLattice.FourTorus L n) =
      (PeriodicLattice.unitStep L n j μ : PeriodicLattice.Site L n j) := by
  subst e; have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [AddSubgroup.coe_nsmul]
  show (L ^ r) • PeriodicLattice.pointOnAxis L n μ (PeriodicLattice.meshSize L (j + r)) =
    PeriodicLattice.pointOnAxis L n μ (PeriodicLattice.meshSize L j)
  rw [nsmul_pointOnAxis]; congr 1; simp only [PeriodicLattice.meshSize, Nat.cast_pow]
  rw [neg_add, zpow_add₀ hL', zpow_neg _ (r : ℤ), zpow_natCast]; field_simp
private theorem neg_le_levelDepth {a : ℕ} (ha : a ≤ k) :
    -(n : ℤ) ≤ PeriodicLattice.levelDepth k a := PeriodicLattice.le_levelDepth_of_add_le (by omega)
end CubeAverages

namespace IteratedSmoothingMeans
open YangMills.Construction.PeriodicLattice (FourTorus refinedBlock crossingPath sitesIn)
open YangMills.Construction.Matrices (ComplexMatrix2)
variable {L n k : ℕ}
open CubeAverages (neg_le_levelDepth)
open PeriodicLattice (Bond forwardAxisPath unitStep levelDepth)
noncomputable abbrev blockVertices (r : ℕ) (y : Vertex L n k r) : Set (Vertex L n k 0) := sitesIn (refinedBlock r y)
private theorem levelDepth_add_self (r : ℕ) : levelDepth k r + (r : ℤ) = levelDepth k 0 := by
  unfold levelDepth; omega
private theorem mem_blockVertices {r : ℕ} (y : Vertex L n k r) (z : Vertex L n k 0) :
    z ∈ blockVertices r y ↔ (z : FourTorus L n) ∈ PeriodicLattice.cubeAround r y := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩; rw [levelDepth_add_self]; exact z.2
theorem ncard_blockVertices (hP : PeriodicLattice.BlockPartition.Properties)
    (hLs : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {r : ℕ} (hm : r ≤ k)
    (y : Vertex L n k r) : (blockVertices r y).ncard = L ^ (4 * r) := by
  have h := ((hP L n hLs hn (PeriodicLattice.levelDepth k r) r 0 (neg_le_levelDepth hm)).1 y).2.2
  refine Eq.trans (PeriodicLattice.ncard_vertices_in_subtype ?_) h
  rw [← levelDepth_add_self r]; exact Set.inter_subset_right
private theorem blockVertices_add {r : ℕ} (x t : Vertex L n k r) (t' : Vertex L n k 0)
    (ht : (t' : FourTorus L n) = t) : blockVertices r (x + t) = (fun z => z + t') '' blockVertices r x := by
  have key (z : Vertex L n k 0) : z - t' ∈ blockVertices r x ↔ z ∈ blockVertices r (x + t) := by
    rw [mem_blockVertices, mem_blockVertices]
    have e : (((z - t' : Vertex L n k 0) : FourTorus L n) - (x : FourTorus L n)) =
        (z : FourTorus L n) - ((x + t : Vertex L n k r) : FourTorus L n) := by
      rw [AddSubgroup.coe_sub, AddSubgroup.coe_add, ht]; abel
    simp only [PeriodicLattice.cubeAround, Set.mem_ofPred_eq, e]
  ext z; refine ⟨fun hz => ⟨z - t', (key z).2 hz, sub_add_cancel z t'⟩, ?_⟩
  · rintro ⟨u, hu, rfl⟩; apply (key _).1; simpa using hu
private theorem mem_refinedBlock_succ {j j' : ℤ} (e : j' = j + ((1 : ℕ) : ℤ)) {m : ℕ} (y : PeriodicLattice.Site L n j)
    (h : PeriodicLattice.RefinedBlockOfSumOrder L n j 1 m y) (p : FourTorus L n) : p ∈ refinedBlock (m + 1) y ↔
    ∃ x : PeriodicLattice.Site L n j', (x : FourTorus L n) ∈ PeriodicLattice.unitBlock y ∧ p ∈ refinedBlock m x := by
  subst e
  rw [Nat.add_comm m 1, show refinedBlock (1 + m) y = _ from h]; simp only [mem_iUnion, exists_prop]
private theorem finsum_blockVertices_succ (hP : PeriodicLattice.BlockPartition.Properties)
    (hLs : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {r : ℕ} (hm : r + 1 ≤ k)
    (y : Vertex L n k (r + 1)) (f : Vertex L n k 0 → ComplexMatrix2) : ∑ᶠ z ∈ blockVertices (r + 1) y, f z =
      ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k r) y, ∑ᶠ z ∈ blockVertices r x, f z := by
  letI : NeZero L := ⟨hLs.pos.ne'⟩
  have hU : blockVertices (r + 1) y =
      ⋃ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k r) y, blockVertices r x := by
    ext z
    have hsum := (hP L n hLs hn (PeriodicLattice.levelDepth k (r + 1)) 1 r (neg_le_levelDepth hm)).2.2 y
    simp only [mem_iUnion, exists_prop]
    exact mem_refinedBlock_succ (PeriodicLattice.levelDepth_succ_add_one k r).symm y hsum z
  have hdis : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k r) y).PairwiseDisjoint
      (blockVertices r) := by
    intro x _ x' _ hne
    have hd := (hP L n hLs hn (PeriodicLattice.levelDepth k r) r 0 (neg_le_levelDepth (by omega))).2.1
    exact Set.disjoint_left.2 fun z hz hz' => hne ((hd _ hz.2).unique hz hz')
  rw [hU, finsum_mem_biUnion hdis (Set.toFinite _) fun _ _ => Set.toFinite _]
private theorem blockMean_succ (hP : PeriodicLattice.BlockPartition.Properties)
    (hLs : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {r : ℕ} (hm : r + 1 ≤ k)
    (y : Vertex L n k (r + 1)) (f : Vertex L n k 0 → ComplexMatrix2) : PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k r) y, ((L : ℂ) ^ (4 * r))⁻¹ •
    ∑ᶠ z ∈ blockVertices r x, f z = ((L : ℂ) ^ (4 * (r + 1)))⁻¹ • ∑ᶠ z ∈ blockVertices (r + 1) y, f z := by
  letI : NeZero L := ⟨hLs.pos.ne'⟩
  rw [← smul_finsum_mem (Set.toFinite _), smul_smul, finsum_blockVertices_succ hP hLs hn hm y f,
    PeriodicLattice.inverseFourthPowerWeight_mul_iterate]
private theorem blockVertices_zero (hP : PeriodicLattice.BlockPartition.Properties)
    (hLs : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (y : Vertex L n k 0) : blockVertices 0 y = {y} := by
  letI : NeZero L := ⟨hLs.pos.ne'⟩
  symm; refine Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr ?_) ?_
  · exact ⟨⟨0, fun _ => by simp, by simp [PeriodicLattice.gridPoint, funext_iff]⟩,
      by simpa using y.2⟩
  · simp [ncard_blockVertices hP hLs hn (Nat.zero_le k) y]

/-- Forward links concatenate along a fixed axis. A single coarse step
expands to L translates of the same fine segment. -/
private theorem forward_append {r : ℕ} (μ : Fin 4) (a b : ℕ) : ∀ x : Vertex L n k r, forwardAxisPath x μ (a + b) =
      forwardAxisPath x μ a ++ forwardAxisPath (x + a • unitStep L n (levelDepth k r) μ) μ b := by
  induction a with
  | zero => intro x; simp [forwardAxisPath]
  | succ a ih =>
    intro x; rw [Nat.succ_add,forwardAxisPath,forwardAxisPath,ih,List.cons_append,succ_nsmul]
    rw [add_assoc, add_comm (unitStep L n (levelDepth k r) μ)]

private theorem path_mean [NeZero L] (hL : 0 < L) {r : ℕ} (B : Edge L n k 0 → ComplexMatrix2)
    (Q : Edge L n k r → ComplexMatrix2) (μ : Fin 4) (w : ℂ) (hQ : ∀ x, Q (Bond.forwardFrom x μ) = w •
    ∑ᶠ z ∈ blockVertices r x, edgeFormPathSum B (forwardAxisPath z μ (L ^ r))) (N : ℕ) : ∀ x, edgeFormPathSum Q
    (forwardAxisPath x μ N) = w • ∑ᶠ z ∈ blockVertices r x, edgeFormPathSum B (forwardAxisPath z μ (N * L ^ r)) := by
  induction N with
  | zero => intro x; simp [edgeFormPathSum,PeriodicLattice.bondFormSumAlong,forwardAxisPath]
  | succ N ih =>
    intro x
    let d := unitStep L n (levelDepth k r) μ; let D := L^r • unitStep L n (levelDepth k 0) μ
    have hd : (D : FourTorus L n) = d :=
      CubeAverages.coe_pow_nsmul_unitStep hL r (levelDepth_add_self (k := k) r).symm μ
    change Q (Bond.forwardFrom x μ) + edgeFormPathSum Q (forwardAxisPath (x + d) μ N) = _
    rw [hQ, ih, blockVertices_add x d D hd, finsum_mem_image (add_left_injective D).injOn,
      ← smul_add, ← finsum_mem_add_distrib (Set.toFinite _)]
    congr 1; refine finsum_mem_congr rfl fun z _ => ?_
    rw [show (N + 1) * L^r = L^r + N * L^r by ring, forward_append (k:=k) (r:=0)]
    simp only [edgeFormPathSum, PeriodicLattice.bondFormSumAlong, List.map_append, List.sum_append, D]

private theorem mean_eq_setAverage (hP : PeriodicLattice.BlockPartition.Properties)
    (hLs : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (y : Vertex L n k k) (f : Vertex L n k 0 → ComplexMatrix2) : ((L : ℂ) ^ (4 * k))⁻¹ • ∑ᶠ z ∈ blockVertices k y, f z =
      TrivialLinearization.setAverage (TrivialLinearization.baseVerticesOfCube L n k k y) f := by
  change _ = ((blockVertices k y).ncard : ℂ)⁻¹ • ∑ᶠ z ∈ blockVertices k y, f z
  rw [ncard_blockVertices hP hLs hn le_rfl y, Nat.cast_pow]

theorem forward_average (hP : PeriodicLattice.BlockPartition.Properties)
    (hS : PeriodicLattice.CoordinateDescription) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (B : Edge L n k 0 → ComplexMatrix2) (y : Vertex L n k k) (μ : Fin 4) :
    crossingSmoothingIter L n k k B (Bond.forwardFrom y μ) = TrivialLinearization.setAverage
    (TrivialLinearization.baseVerticesOfCube L n k k y) (fun x => edgeFormPathSum B (forwardAxisPath x μ (L^k))) := by
    letI : NeZero L := ⟨hL.pos.ne'⟩
    have h (r : ℕ) (hr : r ≤ k) (x : Vertex L n k r) : crossingSmoothingIter L n k r B (Bond.forwardFrom x μ) =
          ((L : ℂ) ^ (4 * r))⁻¹ • ∑ᶠ z ∈ blockVertices r x, edgeFormPathSum B (forwardAxisPath z μ (L ^ r)) := by
      induction r with
      | zero =>
        rw [blockVertices_zero hP hL hn, finsum_mem_singleton]; change B (Bond.forwardFrom x μ) = _
        simp [edgeFormPathSum, PeriodicLattice.bondFormSumAlong, forwardAxisPath]
      | succ r ih =>
        let Q := crossingSmoothingIter L n k r B; let c := Bond.forwardFrom x μ
        have hc : c.target - c.source = unitStep L n (levelDepth k (r+1)) μ := by simp [c, Bond.forwardFrom]
        have hpath := (PeriodicLattice.BlockPaths.levelPair hS hL.1 hL.2 hn (show r < k from hr)).crossingPath_eq
          (c := c) (μ := μ) hc
        refine Eq.trans ?_ (blockMean_succ hP hL hn hr x (fun z => edgeFormPathSum B (forwardAxisPath z μ (L ^ (r+1)))))
        change crossingSmoothing L n k r Q c = _
        have hcpos : c.IsPositivelyOriented := ⟨μ,hc⟩
        simp only [crossingSmoothing,extendOddly,if_pos hcpos]; congr 1
        refine finsum_mem_congr rfl fun u _ => ?_
        rw [hpath, pow_succ']; exact path_mean hL.pos B Q μ _ (ih (Nat.le_of_succ_le hr)) L u
    exact (h k le_rfl y).trans (mean_eq_setAverage hP hL hn y _)

theorem vertex_average (hP : PeriodicLattice.BlockPartition.Properties)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (f : Vertex L n k 0 → ComplexMatrix2) (y : Vertex L n k k) : vertexSmoothingIter L n k k f y =
      TrivialLinearization.setAverage (TrivialLinearization.baseVerticesOfCube L n k k y) f := by
    have h (r : ℕ) (hr : r ≤ k) (x : Vertex L n k r) :
        vertexSmoothingIter L n k r f x = ((L : ℂ) ^ (4 * r))⁻¹ • ∑ᶠ z ∈ blockVertices r x, f z := by
      induction r with
      | zero =>
        rw [blockVertices_zero hP hL hn, finsum_mem_singleton]; change f x = _; simp
      | succ r ih =>
        refine Eq.trans ?_ (blockMean_succ hP hL hn hr x f)
        change vertexSmoothing L n k r (vertexSmoothingIter L n k r f) x = _
        simp only [vertexSmoothing]; congr 1
        exact finsum_mem_congr rfl fun u _ => ih (Nat.le_of_succ_le hr) u
    exact (h k le_rfl y).trans (mean_eq_setAverage hP hL hn y f)
end IteratedSmoothingMeans
end YangMills.Construction.Tower
