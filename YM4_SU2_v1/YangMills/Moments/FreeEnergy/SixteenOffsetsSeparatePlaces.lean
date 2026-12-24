import YangMills.Expansion.FreeEnergy.ChessboardOnABareGrid
import YangMills.Expansion.FreeEnergy.LocalHullOfAChain
namespace YangMills.Construction.ChessboardGrids
noncomputable def offsetSeparationStatement : Prop :=
  HullTrees.EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullTrees.HullChainAtLevel Tb y g β K m T u n →
    2 * ChessboardGrids.leastPowerAbove (Tb.stepParameters y).side (40 * HullTrees.stageRange T u) ≤ n →
    ∀ S : Finset (TorusFields.TorusSite n), HullTrees.Separated (30 * HullTrees.stageRange T u) S →
      ∃ (g : ChessboardGrids.MirrorGrid) (I : Finset (TorusFields.TorusSite n)),
        g.side = ChessboardGrids.leastPowerAbove (Tb.stepParameters y).side (40 * HullTrees.stageRange T u) ∧ I ⊆ S ∧
        (S.card : ℝ) ≤ 16 * (2 * ((Tb.stepParameters y).side : ℝ)) ^ 4 * (I.card : ℝ) ∧
        ∃ c : TorusFields.TorusSite n → Fin 4 → ℕ, (∀ z ∈ I, c z ∈ g.cellIndices n ∧
            HullTrees.box z (10 * HullTrees.stageRange T u) ⊆ g.cellSites n (c z)) ∧
          ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → c z ≠ c z'
open HullTrees TorusFields TorusLumps WeightedResponses
variable {n : ℕ} [NeZero n]
/-- A box fits in a cell if its lower corner is in the cell and there is
space for the full diameter in each coordinate. -/
theorem box_subset_cell_of_lower_corner (g : MirrorGrid) (z : TorusSite n) (r : ℕ)
    (k : Fin 4 → ℕ) (hk : k ∈ g.cellIndices n) (h : ∀ i, ∃ p : ℕ, p + 2 * r < g.side ∧ z i - (r : ZMod n) -
    ((g.offset i + 1 : ℤ) : ZMod n) = ((g.side * k i + p : ℕ) : ZMod n)) : box z r ⊆ g.cellSites n k := by
  refine @fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
  obtain ⟨p, hp, hcorner⟩ := h i; have hs := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)
  have hn := (Nat.mul_le_mul_left g.side (show k i + 1 ≤ n / g.side from hs)).trans (Nat.mul_div_le n g.side)
  rw [Nat.mul_succ] at hn
  have hd := (supDist_le_iff x z r).mp (mem_box_iff.mp hx) i
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (x i - z i).valMinAbs + r by omega)
  have he' : (e : ZMod n) = x i - z i + (r : ZMod n) := by
    rw [← Int.cast_natCast, ← he, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
  have heq : x i - ((g.offset i + 1 : ℤ) : ZMod n) = ((p + e + g.side * k i : ℕ) : ZMod n) := by
    rw [show p + e + g.side * k i = g.side * k i + p + e by omega, Nat.cast_add, ← hcorner, he']; abel
  unfold MirrorGrid.cellIndex
  rw [heq, ZMod.val_natCast_of_lt (by omega), Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

-- Quantize the lower corners modulo the cell side in bins as wide as the
-- box diameter. This needs no parity hypothesis. A common color both
-- determines a safe grid offset and forces at most one center per cell.
private theorem exists_grid_of_separated {l L r : ℕ} (hl : l ∣ n) (hr : 40 * r ≤ l) (hr0 : 0 < r)
    (hroom : l ≤ 20 * r * (2 * L)) (S : Finset (TorusSite n)) (hS : Separated (30 * r) S) : ∃ (g : MirrorGrid)
    (I : Finset (TorusSite n)), g.side = l ∧ I ⊆ S ∧ (S.card : ℝ) ≤ (2 * (L : ℝ)) ^ 4 * (I.card : ℝ) ∧
    ∃ c : TorusSite n → Fin 4 → ℕ, (∀ z ∈ I, c z ∈ g.cellIndices n ∧ box z (10 * r) ⊆ g.cellSites n (c z)) ∧
    ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → c z ≠ c z' := by
  classical
  have hl0 : 0 < l := by omega
  let w := 20 * r; let lo (z : TorusSite n) (i : Fin 4) := z i - ((10 * r : ℕ) : ZMod n) - 1
  let c (z : TorusSite n) (i : Fin 4) := (lo z i).val / l
  let color (z : TorusSite n) (i : Fin 4) : Fin (2 * L) :=
    ⟨(lo z i).val % l / w, Nat.div_lt_of_lt_mul ((Nat.mod_lt _ hl0).trans_le hroom)⟩
  have hL : 0 < 2 * L := Nat.pos_of_ne_zero fun he => by simp [he] at hroom; omega
  obtain ⟨b, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 → Fin (2 * L)))
    (fun t => (S.filter fun z => color z = t).card) ⟨fun _ => ⟨0, hL⟩, Finset.mem_univ _⟩
  let I := S.filter fun z => color z = b
  let g : MirrorGrid := ⟨l, fun i => ((w * (b i).val : ℕ) : ℤ)⟩
  refine ⟨g, I, rfl, Finset.filter_subset _ _, ?_, c, @fun z hz => ?_, @fun x hx y hy hne heq => ?_⟩
  · have h := Finset.card_le_mul_card_image (f := color) S I.card (fun t _ => hmax t (Finset.mem_univ t))
    have hc : (S.image color).card ≤ (2 * L) ^ 4 := by simpa using Finset.card_le_univ (S.image color)
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _ hc).trans_eq (Nat.mul_comm _ _))
  · have hc : c z ∈ g.cellIndices n := Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hl (ZMod.val_lt _))
    refine ⟨hc, box_subset_cell_of_lower_corner g z (10 * r) (c z) hc fun i => ?_⟩
    let q := (lo z i).val % l; refine ⟨q % w, ?_, ?_⟩
    · have : q % w < 20 * r := Nat.mod_lt q (by omega)
      change q % w + 2 * (10 * r) < l; omega
    · have hb : w * (b i).val + q % w = q := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.div_add_mod _ _
      have e : l * c z i + q % w + w * (b i).val = (lo z i).val := by
        have hh : l * c z i + q = (lo z i).val := Nat.div_add_mod _ _; omega
      have eq := congrArg (Nat.cast : ℕ → ZMod n) e; rw [Nat.cast_add, ZMod.natCast_zmod_val] at eq
      simp only [g, Int.cast_add, Int.cast_natCast, Int.cast_one]; rw [eq_sub_of_add_eq eq]
      unfold lo; abel
  · obtain ⟨hxS, hxcol⟩ := Finset.mem_filter.mp hx; obtain ⟨hyS, hycol⟩ := Finset.mem_filter.mp hy
    have hd : supDist x y ≤ 20 * r := (supDist_le_iff x y _).mpr fun i => by
      refine (distance_le_shifted_difference (x i) (y i) (((10 * r : ℕ) : ZMod n) + 1)).trans ?_
      rw [← sub_sub, ← sub_sub]; rw [sub_eq_sub_remainders (congrFun heq i)]
      exact (natAbs_sub_lt_of_div_eq (show 0 < 20 * r by omega)
        (congrArg Fin.val (congrFun (hxcol.trans hycol.symm) i))).le
    have := hS x hxS y hyS hne; omega
theorem offsetSeparationStatement_holds : offsetSeparationStatement := by
  refine @fun a _ => ⟨3, fun _ => 1, 0, fun _ => one_pos, ?_⟩
  intro L _ hL3 Tb _ hTL hD _ _ _ _; subst hTL
  refine ⟨0, fun Kr _ _ _ _ _ => ⟨1, fun y hy _ _ => ?_⟩⟩; intro g β K m T u n _ hA hside S hS
  have hr : 0 < stageRange T u := Nat.ceil_pos.2
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hy.trans (hA.chain.reads_flow.onFamily u hA.le).le_coupling)) _)
  let l := leastPowerAbove Tb.side (40 * stageRange T u); have h1 : 1 < Tb.side := by omega
  have hl : l ∣ n := by
    have hn := (hA.dimensions hD).2.1
    obtain ⟨p, -, hp, hs⟩ := isGrid_of_leastPower ⟨l, 0⟩ h1 (show 1 < 40 * stageRange T u by omega) rfl hn hside
    change l = Tb.side ^ p at hs
    rw [hs, hn]; exact Dvd.dvd.mul_left (pow_dvd_pow Tb.side hp) 2
  have hb : l ≤ 20 * stageRange T u * (2 * Tb.side) :=
    (leastPowerAbove_le _ (40 * stageRange T u) h1 (by omega)).trans_eq (by ring)
  obtain ⟨G, I, he, hi, hc, h⟩ := exists_grid_of_separated hl (Nat.le_pow_clog h1 _) hr hb S hS
  refine ⟨G, I, he, hi, hc.trans ?_, h⟩
  rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
end YangMills.Construction.ChessboardGrids
