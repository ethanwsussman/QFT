import YangMills.Minimizers.Defects.MeanOfAProductOfGroupVariablesProof
import YangMills.Polymers.Defects.BlocksOfTheLevels
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
import YangMills.Minimizers.Chains.PlaquettesInAnyOrientation
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.CornerCounting
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
open YangMills.Construction.LumpContours.BlockLevels
theorem card_oriented_corners_le {j : ℕ} (P : Finset (F.Site j × Fin 4 × Fin 4))
    (hP : ∀ p ∈ P, p.2.1 < p.2.2) (y : F.Site j) : (P.filter fun p => y ∈ plaquetteCorners p).card ≤ 24 := by
  let planes : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun d => d.1 < d.2
  let through (d : Fin 4 × Fin 4) : Finset (F.Site j × Fin 4 × Fin 4) :=
    {(y, d), (y - unitStep j d.1, d), (y - unitStep j d.2, d), (y - unitStep j d.2 - unitStep j d.1, d)}
  have hcard : planes.card = 6 := by decide
  refine (Finset.card_le_card ?_).trans
    ((Finset.card_biUnion_le_card_mul planes through 4 fun _ _ => Finset.card_le_four).trans (by rw [hcard]))
  rintro ⟨x, d⟩ hp; obtain ⟨hp, hy⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_biUnion.2 ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ hp⟩, ?_⟩
  simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp [through]

/-- Every term downstairs has a unique owner at level j. Charge that
term only to plaquettes meeting its owner. -/
theorem sum_cutChainEnergy_corners_le {a : ℝ} (ha : 0 ≤ a) {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide)
    (X : Finset (F.Site j)) (P : Finset (F.Site j × Fin 4 × Fin 4)) (U : F.FieldChain) (hP : P ⊆ cutPlaquettes X) :
    ∑ p ∈ P, cutChainEnergy a j (plaquetteCorners p) U ≤ 24 * cutChainEnergy a j X U := by
  have hsub (p) (hp : p ∈ P) := (mem_cutPlaquettes.mp (hP hp)).2.2
  have count {i : ℕ} (hi : i ≤ j) {z : F.Site i} (hz : z ∈ cutBelow i X) {Q : Finset (F.Site j × Fin 4 × Fin 4)}
    (hs : Q ⊆ P) (hQ : ∀ p ∈ Q, z ∈ cutBelow i (plaquetteCorners p)) : Q.card ≤ 24 := by
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 hz
    refine (Finset.card_le_card ?_).trans
      (card_oriented_corners_le P (fun _ hp => (mem_cutPlaquettes.mp (hP hp)).2.1) y)
    intro p hp; obtain ⟨y', hy', hu⟩ := Finset.mem_biUnion.1 (hQ p hp)
    exact Finset.mem_filter.2 ⟨hs hp, eq_of_mem_sitesBelow_of_mem_sitesBelow hi hj hL hu hy ▸ hy'⟩
  simp only [cutChainEnergy, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; refine add_le_add ?_ ?_
  · simpa using sum_sum_le_mul_sum_of_card_le P (fun p => cutPlaquettes (cutBelow 0 (plaquetteCorners p)))
      (cutPlaquettes (cutBelow 0 X)) (plaquetteEnergy (U 0)) (CutAction.plaquetteEnergy_nonneg _) 24 (fun p hp =>
      cutPlaquettes_mono (cutBelow_mono 0 (hsub p hp))) (fun q hq => count (Nat.zero_le j) (mem_cutPlaquettes.mp hq).1
      (Finset.filter_subset _ _) (fun _ hp => (mem_cutPlaquettes.mp (Finset.mem_filter.mp hp).2).1))
  · rw [mul_left_comm (24 : ℝ) a, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa using sum_sum_le_mul_sum_of_card_le P (fun p => cutBonds (cutBelow (i + 1) (plaquetteCorners p)))
      (cutBonds (cutBelow (i + 1) X)) (blockFit (U i) (U (i + 1))) (blockFit_nonneg _ _) 24
      (fun p hp => cutBonds_mono (cutBelow_mono (i + 1) (hsub p hp)))
      (fun q hq => count (show i + 1 ≤ j from Finset.mem_range.mp hi) (mem_cutBonds.mp hq).1 (Finset.filter_subset _ _)
        (fun _ hp => (mem_cutBonds.mp (Finset.mem_filter.mp hp).2).1))
end YangMills.Construction.CornerCounting

namespace YangMills.Construction
open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_replicate pathHolonomy_append
  pathHolonomy_reversePath)
open BlockAverages LumpContours SquareDescent GroupMeans
namespace BondContours
def transportDeviation {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (P : List PathStep) (i : Fin 4) (M : ℕ) : ℝ :=
  ‖((pathHolonomy X x (P ++ List.replicate M (i, true) ++ reversePath P) : UnitQuaternion) : ℍ[ℝ]) -
    (pathHolonomy X x (List.replicate M (i, true)) : UnitQuaternion)‖
/-- Exchange two consecutive paths without changing their endpoints. -/
private def exchange {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (P Q : List PathStep) : ℝ :=
  ‖(pathHolonomy X x (P ++ Q) : ℍ[ℝ]) - pathHolonomy X x (Q ++ P)‖

private theorem exchange_append {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (P Q R : List PathStep) :
    exchange X x (P ++ Q) R ≤ exchange X x P R + exchange X (x + pathDisplacement j P) Q R := by
  unfold exchange; rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pathHolonomy X x (P ++ R ++ Q) : ℍ[ℝ]) _).trans ?_
  apply add_le_add
  · rw [List.append_assoc, List.append_assoc, pathHolonomy_append X P, pathHolonomy_append X P,
      GaugeFixing.coe_mul_unitQuaternion, GaugeFixing.coe_mul_unitQuaternion, ← mul_sub, GaugeFixing.norm_coe_mul]
  · rw [← List.append_assoc R P Q, pathHolonomy_append X (P ++ R), pathHolonomy_append X (R ++ P),
      pathDisplacement_append, pathDisplacement_append, add_comm (pathDisplacement j R),
      GaugeFixing.coe_mul_unitQuaternion, GaugeFixing.coe_mul_unitQuaternion, ← sub_mul, GaugeFixing.norm_mul_coe]

private theorem exchange_replicate {j : ℕ} (X : F.GaugeField j) (st : PathStep) (R : List PathStep) (m : ℕ) :
    ∀ x : F.Site j, exchange X x (List.replicate m st) R ≤
      ∑ r ∈ Finset.range m, exchange X (x + r • stepDisplacement j st) [st] R := by
  induction m with
  | zero => simp [exchange]
  | succ m ih =>
    intro x; rw [List.replicate_add, Finset.sum_range_succ]
    exact (exchange_append X x _ [st] R).trans (add_le_add (ih x) (by rw [pathDisplacement_replicate]))

private theorem transportDeviation_eq {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (P : List PathStep)
    (i : Fin 4) (M : ℕ) : transportDeviation X x P i M = exchange X x P (List.replicate M (i, true)) := by
  unfold transportDeviation exchange; set R := List.replicate M (i, true)
  rw [pathHolonomy_append X (P ++ R), pathDisplacement_append, add_comm (pathDisplacement j P),
    ← add_assoc, pathHolonomy_reversePath, pathHolonomy_append X R P]
  rw [← GaugeFixing.norm_mul_coe (pathHolonomy X (x + pathDisplacement j R) P), sub_mul,
    ← GaugeFixing.coe_mul_unitQuaternion, inv_mul_cancel_right, ← GaugeFixing.coe_mul_unitQuaternion]

def squareBase {j : ℕ} (z : F.Site j) (st : PathStep) : F.Site j :=
  if st.2 then z else z - unitStep j st.1
def squarePlaquette {j : ℕ} (z : F.Site j) (st : PathStep) (i : Fin 4) : F.Site j × Fin 4 × Fin 4 :=
  (squareBase z st, min st.1 i, max st.1 i)
private theorem squarePlaquette_ordered {j : ℕ} (z : F.Site j) (st : PathStep) (i : Fin 4) :
    squarePlaquette z st i = SignedPlaquette.ordered z st (i, true) := by
  obtain ⟨d, b⟩ := st
  cases b <;> simp [squarePlaquette, squareBase, SignedPlaquette.ordered,
    SignedPlaquette.offset, sub_eq_add_neg]

/-- Exchange the two sides one edge at a time. The signed plaquette
formula also covers a backwards leg and the case of parallel sides. -/
private theorem transportDeviation_rectangle_le {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (st : PathStep)
    (i : Fin 4) (m M : ℕ) : transportDeviation X x (List.replicate m st) i M ≤ ∑ r ∈ Finset.range m, ∑ s ∈
    Finset.range M, plaquetteDefect X (squarePlaquette (x + r • stepDisplacement j st + s • unitStep j i) st i) := by
  rw [transportDeviation_eq]; refine (exchange_replicate X st _ m x).trans (Finset.sum_le_sum fun r _ => ?_)
  let z := x + r • stepDisplacement j st
  rw [show exchange X z [st] (List.replicate M (i, true)) =
    exchange X z (List.replicate M (i, true)) [st] from norm_sub_rev _ _]
  refine (exchange_replicate X (i, true) [st] M z).trans_eq (Finset.sum_congr rfl fun s _ => ?_)
  let y := z + s • unitStep j i; rw [squarePlaquette_ordered, ← SignedPlaquette.defect]
  change ‖(pathHolonomy X y [(i, true), st] : ℍ[ℝ]) - pathHolonomy X y [st, (i, true)]‖ = _
  rw [norm_sub_rev, SignedPlaquette.holonomy, mul_assoc (_ * _) _ _, ← mul_inv_rev, GaugeFixing.norm_mul_inv_sub_one]
  simp only [pathHolonomy, mul_one]; rfl

theorem natCast_zmod_injective_of_lt {p n r r' : ℕ} (hp : p = 0 ∨ n ≤ p)
    (hr : r < n) (hr' : r' < n) (h : (r : ZMod p) = r') : r = r' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h; rcases hp with rfl | hn
  · simpa using h
  · rwa [Nat.mod_eq_of_lt (hr.trans_le hn), Nat.mod_eq_of_lt (hr'.trans_le hn)] at h
theorem squarePlaquette_injOn {j : ℕ} (x : F.Site j) (st : PathStep) (i : Fin 4) (m M : ℕ) (hne : st.1 ≠ i)
    (hp : ∀ k, F.period j k = 0 ∨ (m ≤ F.period j k ∧ M ≤ F.period j k)) : Set.InjOn
      (fun q : ℕ × ℕ => squarePlaquette (x + q.1 • stepDisplacement j st + q.2 • unitStep j i) st i)
      (Finset.range m ×ˢ Finset.range M : Finset (ℕ × ℕ)) := by
  rintro ⟨r1, r2⟩ h1 ⟨r1', r2'⟩ h2 he
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at h1 h2
  have hb := congrArg Prod.fst he; simp only [squarePlaquette, squareBase] at hb
  have hz : x + r1 • stepDisplacement j st + r2 • unitStep j i =
      x + r1' • stepDisplacement j st + r2' • unitStep j i := by
    split_ifs at hb
    · exact hb
    · exact sub_left_injective hb
  rw [add_assoc, add_assoc] at hz; have hz' := add_left_cancel hz
  obtain ⟨d, b⟩ := st; simp only at hne
  refine Prod.ext (natCast_zmod_injective_of_lt ((hp d).imp_right And.left) h1.1 h2.1 ?_)
    (natCast_zmod_injective_of_lt ((hp i).imp_right And.right) h1.2 h2.2 ?_)
  · cases b <;> simpa [stepDisplacement, unitStep, siteOfCoords, Pi.single_apply,
      hne, hne.symm, nsmul_eq_mul] using congrFun hz' d
  · cases b <;> simpa [stepDisplacement, unitStep, siteOfCoords, Pi.single_apply,
      hne, hne.symm, nsmul_eq_mul] using congrFun hz' i
open LumpContours.BlockLevels (WithinBlock withinBlock_of_mem_centredCube
  mem_adjacent_blocks axisPathFlow axisPathOffset_flow_withinBlock add_axisPathFlow)
open GaugeFixing (partialOffset partialOffset_zero)
theorem siteOfCoords_add_stepFlow (j : ℕ) (o : Fin 4 → ℤ) (st : PathStep) (r : ℕ) :
    (siteOfCoords j (o + (if st.2 then (r : ℤ) else -(r : ℤ)) • Pi.single st.1 1) : F.Site j) =
      siteOfCoords j o + r • stepDisplacement j st := by
  obtain ⟨d, b⟩ := st
  cases b <;>
    simp only [stepDisplacement, Bool.false_eq_true, if_false, if_true, GaugeFixing.siteOfCoords_add, GaugeFixing.siteOfCoords_single] <;>
    simp only [neg_smul, smul_neg, natCast_zsmul]
private theorem squarePlaquette_mem_cutPlaquettes_of_vertices {j : ℕ} {X : Finset (F.Site j)}
    {z : F.Site j} {st : PathStep} {i : Fin 4} (hne : st.1 ≠ i) (h00 : z ∈ X) (h10 : z + stepDisplacement j st ∈ X)
    (h01 : z + unitStep j i ∈ X) (h11 : z + stepDisplacement j st + unitStep j i ∈ X) :
    squarePlaquette z st i ∈ cutPlaquettes X := by
  have hc : plaquetteCorners (squarePlaquette z st i) ⊆ X := by
    rw [squarePlaquette_ordered, SignedPlaquette.corners]
    exact Finset.insert_subset_iff.mpr ⟨h00, Finset.insert_subset_iff.mpr
      ⟨h10, Finset.insert_subset_iff.mpr ⟨h01, Finset.singleton_subset_iff.mpr h11⟩⟩⟩
  exact mem_cutPlaquettes.mpr ⟨hc (by simp [plaquetteCorners]), min_lt_max.2 hne, hc⟩
theorem squarePlaquette_mem_cutPlaquettes_of_grid {j : ℕ} {X : Finset (F.Site j)} (x : F.Site j)
    (st : PathStep) (i : Fin 4) (m M : ℕ) (hne : st.1 ≠ i)
    (hgrid : ∀ r ≤ m, ∀ s ≤ M, x + r • stepDisplacement j st + s • unitStep j i ∈ X) : ∀ r < m, ∀ s < M,
      squarePlaquette (x + r • stepDisplacement j st + s • unitStep j i) st i ∈ cutPlaquettes X := by
  refine @fun r hr s hs => squarePlaquette_mem_cutPlaquettes_of_vertices hne (hgrid r hr.le s hs.le) ?_ ?_ ?_
  · convert hgrid (r + 1) hr s hs.le using 1
    simp only [add_smul, one_smul]; abel
  · convert hgrid r hr.le (s + 1) hs using 1
    simp only [add_smul, one_smul]; abel
  · convert hgrid (r + 1) hr (s + 1) hs using 1
    simp only [add_smul, one_smul]; abel
theorem transportDeviation_axisPath_le {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (h : Fin 4 → ℤ)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) (M : ℕ) : transportDeviation X x (axisPath h π) i M ≤ ∑ k : Fin 4,
      transportDeviation X (x + siteOfCoords j (partialOffset h π k)) (axisPathFlow h π k) i M := by
  rw [GaugeFixing.axisPath_eq_append, Fin.sum_univ_four]
  have z0 : x + siteOfCoords j (partialOffset h π ((0 : Fin 4) : ℕ)) = x := by
    simp [partialOffset_zero, GaugeFixing.siteOfCoords_zero]
  have step (k : Fin 4) (P : List PathStep) : transportDeviation X (x + siteOfCoords j (partialOffset h π k))
    (axisPathFlow h π k ++ P) i M ≤ transportDeviation X (x + siteOfCoords j (partialOffset h π k))
    (axisPathFlow h π k) i M + transportDeviation X (x + siteOfCoords j (partialOffset h π ((k : ℕ) + 1))) P i M := by
    rw [← add_axisPathFlow j x h π k]
    simp only [transportDeviation_eq]; exact exchange_append _ _ _ _ _
  have h0 := step 0 (axisPathFlow h π 1 ++ (axisPathFlow h π 2 ++ (axisPathFlow h π 3 ++ [])))
  rw [z0] at h0 ⊢; simp only [add_assoc]; refine h0.trans (add_le_add le_rfl ?_)
  refine (step 1 (axisPathFlow h π 2 ++ (axisPathFlow h π 3 ++ []))).trans (add_le_add le_rfl ?_)
  refine (step 2 (axisPathFlow h π 3 ++ [])).trans (add_le_add le_rfl ?_)
  simp only [List.append_nil, show ((2 : Fin 4) : ℕ) + 1 = ((3 : Fin 4) : ℕ) from rfl, le_refl]
theorem period_eq_zero_or_pow_le {i j : ℕ} (hi : i ≤ j) (hj : j ≤ F.top) (k : Fin 4) :
    F.period i k = 0 ∨ F.blockSide ^ (j - i) ≤ F.period i k := by
  rw [BlockLevels.period_eq_pow_mul hi hj]
  rcases Nat.eq_zero_or_pos (F.period j k) with h | h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (Nat.le_mul_of_pos_right _ h)
/-- Each strip contains at most L² plaquettes. Keeping that restriction gives
both the energy estimate and the estimate from a uniform curvature bound. -/
private theorem transportDeviation_straightFlow_le {j : ℕ} (hj : j < F.top) (X : F.GaugeField j)
    (y : F.Site (j + 1)) (o : Fin 4 → ℤ) (st : PathStep) (i : Fin 4) {m M : ℕ}
    (hm : m ≤ F.blockSide) (hM : M ≤ F.blockSide) (D : Finset (F.Site j))
    (hgrid : st.1 ≠ i → ∀ r ≤ m, ∀ s ≤ M, refineSite y +
      siteOfCoords j (o + (if st.2 then (r : ℤ) else -(r : ℤ)) • Pi.single st.1 1) + s • unitStep j i ∈ D)
    {B : ℝ} (strip : ∀ T ⊆ cutPlaquettes D, T.card ≤ F.blockSide ^ 2 → ∑ p ∈ T, plaquetteDefect X p ≤ B) :
    transportDeviation X (refineSite y + siteOfCoords j o) (List.replicate m st) i M ≤ B := by
  set x := refineSite y + siteOfCoords j o
  have hrect := transportDeviation_rectangle_le X x st i m M
  by_cases hne : st.1 = i
  · have hz : transportDeviation X x (List.replicate m st) i M ≤ 0 := by
      simpa [squarePlaquette, hne, plaquetteDefect, plaquetteHolonomy_eq_four_edges] using hrect
    exact hz.trans (by simpa using strip ∅ (Finset.empty_subset _) (by simp))
  · rw [← Finset.sum_product'] at hrect
    have hp (k) : F.period j k = 0 ∨ (m ≤ F.period j k ∧ M ≤ F.period j k) := by
      have h : F.period j k = 0 ∨ F.blockSide ≤ F.period j k := by
        simpa using period_eq_zero_or_pow_le (F := F) (Nat.le_succ j) hj k
      exact h.imp id fun hk => ⟨hm.trans hk, hM.trans hk⟩
    have hmem := squarePlaquette_mem_cutPlaquettes_of_grid (X := D) x st i m M hne fun r hr s hs => by
      have h := hgrid hne r hr s hs; rwa [siteOfCoords_add_stepFlow, ← add_assoc] at h
    rw [← Finset.sum_image (f := fun p => plaquetteDefect X p) (squarePlaquette_injOn x st i m M hne hp)] at hrect
    refine hrect.trans (strip _ (fun p hp => ?_) (Finset.card_image_le.trans ?_))
    · obtain ⟨⟨r,s⟩, hq, rfl⟩ := Finset.mem_image.1 hp
      exact hmem r (Finset.mem_range.1 (Finset.mem_product.1 hq).1) s (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
    · rw [Finset.card_product, Finset.card_range, Finset.card_range, sq]; exact Nat.mul_le_mul hm hM
theorem natAbs_le_blockSide (hL : Odd F.blockSide) {h : Fin 4 → ℤ} (hh : WithinBlock F.blockSide h)
    (m : Fin 4) : (h m).natAbs ≤ F.blockSide := by
  have h1 := hh m
  obtain ⟨k, hk⟩ := hL; rw [BlockAverages.centredCube_halfWidth k hk] at h1
  suffices h2 : ((h m).natAbs : ℤ) ≤ k by omega
  · simpa only [Int.natCast_natAbs] using h1
theorem contourHolonomy_deviation_le_of_strips (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide) (W : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) (he : e ∈ allContours F)
    {B : ℝ} (strip : ∀ T ⊆ blockPairPlaquettes c, T.card ≤ F.blockSide ^ 2 → ∑ p ∈ T, plaquetteDefect W p ≤ B) :
    ‖((contourHolonomy W c e : UnitQuaternion) : ℍ[ℝ]) -
        (pathHolonomy W (refineSite c.1) (List.replicate F.blockSide (c.2, true)) : UnitQuaternion)‖ ≤ 4 * B := by
  have hh := withinBlock_of_mem_centredCube (Finset.mem_product.1 he).1
  have ht := transportDeviation_axisPath_le W (refineSite c.1) e.1 e.2 c.2 F.blockSide
  refine ht.trans ((Finset.sum_le_sum (g := fun _ => B) ?_).trans_eq (by simp))
  exact @fun k _ => transportDeviation_straightFlow_le hj W c.1 (partialOffset e.1 e.2 k)
    (e.2 k, decide (0 ≤ e.1 (e.2 k))) c.2 (natAbs_le_blockSide hL hh (e.2 k)) le_rfl
    (sitesBelow j c.1 ∪ sitesBelow j (c.1 + unitStep (j + 1) c.2)) (fun _ r hr =>
    mem_adjacent_blocks j hj hL c.1 c.2 (axisPathOffset_flow_withinBlock F.blockSide e.1 hh e.2 k r hr)) strip
theorem contourHolonomy_deviation_sq_le (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide) (W : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) (he : e ∈ allContours F) :
    ‖((contourHolonomy W c e : UnitQuaternion) : ℍ[ℝ]) -
        (pathHolonomy W (refineSite c.1) (List.replicate F.blockSide (c.2, true)) : UnitQuaternion)‖ ^ 2 ≤
      16 * (F.blockSide : ℝ) ^ 2 * ∑ p ∈ blockPairPlaquettes c, plaquetteDefect W p ^ 2 := by
  let E := (F.blockSide : ℝ) ^ 2 * ∑ p ∈ blockPairPlaquettes c, plaquetteDefect W p ^ 2
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (contourHolonomy_deviation_le_of_strips j hj hL W c e he (B := Real.sqrt E) ?_) 2).trans_eq ?_
  · intro T hT hcard
    exact Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := T) (f := plaquetteDefect W)).trans
      (mul_le_mul (by exact_mod_cast hcard) (Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))
  · rw [mul_pow, Real.sq_sqrt hE]; unfold E; ring
theorem squareHolonomyDefect_le_sum {j : ℕ} (W : F.GaugeField j) (x : F.Site j) (N : ℕ) (μ ν : Fin 4) (h : μ < ν) :
    squareHolonomyDefect W x N μ ν ≤ ∑ r ∈ Finset.range N, ∑ r' ∈ Finset.range N,
      plaquetteDefect W (x + r • unitStep j μ + r' • unitStep j ν, μ, ν) := by
  have e1 : squareHolonomyDefect W x N μ ν = transportDeviation W x (List.replicate N (μ, true)) ν N := by
    unfold squareHolonomyDefect transportDeviation squarePath
    have hr : reversePath (List.replicate N (μ, true)) = List.replicate N (μ, false) := by
      simp [reversePath, List.map_replicate]
    rw [hr, pathHolonomy_append]
    set P := List.replicate N (μ, true) ++ List.replicate N (ν, true) ++ List.replicate N (μ, false)
    set a := pathHolonomy W x P; have h1 := pathHolonomy_reversePath W (List.replicate N (ν, true)) x
    have hr2 : reversePath (List.replicate N (ν, true)) = List.replicate N (ν, false) := by
      simp [reversePath, List.map_replicate]
    have e2 : x + pathDisplacement j P = x + pathDisplacement j (List.replicate N (ν, true)) := by
      simp only [P, pathDisplacement_append, pathDisplacement_replicate, stepDisplacement, if_true,
        Bool.false_eq_true, if_false]
      simp only [smul_neg]; abel
    rw [hr2] at h1; rw [e2, h1]; exact GaugeFixing.norm_mul_inv_sub_one _ _
  rw [e1]
  simpa only [squarePlaquette, squareBase, if_true, min_eq_left h.le, max_eq_right h.le,
    stepDisplacement] using transportDeviation_rectangle_le W x (μ, true) ν N N
theorem contourVariance_le_curvature (j : ℕ) (hj : j < F.top) (hL : Odd F.blockSide) (W : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    contourVariance W c ≤ 16 * (F.blockSide : ℝ) ^ 2 * ∑ p ∈ blockPairPlaquettes c, plaquetteDefect W p ^ 2 := by
  have hI := SquareDescent.allContours_nonempty hL
  refine (variance_le_average_sq_dist _ hI (contourHolonomy W c)
    (pathHolonomy W (refineSite c.1) (List.replicate F.blockSide (c.2, true)))).trans ?_
  refine le_trans ?_ (average_const _ hI _).le
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e he => contourHolonomy_deviation_sq_le j hj hL W c e he) (by positivity)
end BondContours
end YangMills.Construction
end
