import YangMills.Foundations.Analysis.LatticeSums
import YangMills.Minimizers.Chains.LevelsAndFields
namespace YangMills.Construction.CellDistanceSums
open BlockAverages
variable {F : BlockFrame}
theorem sum_comp_le_mul_sum_of_fibres {α β : Type} [DecidableEq β] (P : Finset α) (T : Finset β) (φ : α → β)
    (f : β → ℝ) (m : ℕ) (hf : ∀ b, 0 ≤ f b) (hφ : ∀ p ∈ P, φ p ∈ T)
    (hfib : ∀ b ∈ T, (P.filter fun p => φ p = b).card ≤ m) : ∑ p ∈ P, f (φ p) ≤ m * ∑ b ∈ T, f b := by
  rw [← Finset.sum_fiberwise_of_maps_to' hφ f, Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib b hb)) (hf b)
theorem sum_exp_neg_abs_le {c : ℝ} (hc : 0 < c) (U : Finset ℤ) :
    ∑ k ∈ U, Real.exp (-c * |(k : ℝ)|) ≤ 2 / (1 - Real.exp (-c)) := by
  let q := Real.exp (-c)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hc)
  have hs := hasSum_geometric_of_lt_one hq.le hq1
  have hz : HasSum (fun k : ℤ => q ^ k.natAbs) ((1 - q)⁻¹ + (1 - q)⁻¹ * q) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa using hs
    · simpa only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast, pow_succ] using hs.mul_right q
  have hterm (k : ℤ) : Real.exp (-c * |(k : ℝ)|) = q ^ k.natAbs := by
    rw [show |(k : ℝ)| = (k.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs], mul_comm, Real.exp_nat_mul]
  simp_rw [hterm]; refine (hz.summable.sum_le_tsum _ fun _ _ => by positivity).trans ?_
  rw [hz.tsum_eq, ← mul_one_add, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hq1.le)
noncomputable def expCellCount (del : ℝ) : ℝ := (2 / (1 - Real.exp (-(del / 2)))) ^ 4
theorem expCellCount_pos {del : ℝ} (h : 0 < del) : 0 < expCellCount del := by
  exact pow_pos (div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (half_pos h))))) 4
theorem sum_exp_coordinateSupDist_le {period : Fin 4 → ℕ} {rate bound : ℝ} (hrate : 0 < rate)
    (S : Finset (∀ i, ZMod (period i))) (centre : ∀ i, ZMod (period i))
    (hline : ∀ U : Finset ℤ, ∑ k ∈ U, Real.exp (-(rate / 4) * |(k : ℝ)|) ≤ bound) :
    ∑ z ∈ S, Real.exp (-rate * (Finset.univ.sup fun i => ((z i - centre i).valMinAbs).natAbs : ℕ)) ≤
      bound ^ 4 := by
  classical
  let offsets (z : ∀ i, ZMod (period i)) : Fin 4 → ℤ := fun i => (z i - centre i).valMinAbs
  let distance (z : ∀ i, ZMod (period i)) : ℕ := Finset.univ.sup fun i => (offsets z i).natAbs
  have hinj : Set.InjOn offsets (S : Set (∀ i, ZMod (period i))) := by
    intro z _ z' _ h; funext i
    simpa [offsets, ZMod.coe_valMinAbs] using congrArg (fun v : Fin 4 → ℤ => (v i : ZMod (period i))) h
  have hterm (z : ∀ i, ZMod (period i)) : Real.exp (-rate * (distance z : ℝ)) ≤
      ∏ i, Real.exp (-(rate / 4) * |(offsets z i : ℝ)|) := by
    rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
    have hsum : ∑ i, |(offsets z i : ℝ)| ≤ 4 * (distance z : ℝ) := by
      have hb (i : Fin 4) (_ : i ∈ Finset.univ) : |(offsets z i : ℝ)| ≤ (distance z : ℝ) := by
        simpa [distance, Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr
          (Finset.le_sup (f := fun j => (offsets z j).natAbs) (Finset.mem_univ i))
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hb
    nlinarith
  refine LatticeProductSums.sum_le_pow_of_le_coordinate_product (e := offsets) hinj
    (fun _ k => Real.exp (-(rate / 4) * |(k : ℝ)|)) (fun _ _ => (Real.exp_pos _).le)
    (fun _ => hline) (fun z _ => hterm z)
theorem sum_exp_cellSupDist_le {del : ℝ} (hdel : 0 < del) (S : Finset F.Cell) (y0 : F.Cell) :
    ∑ z ∈ S, Real.exp (-(2 * del) * (cellSupDist z y0 : ℝ)) ≤ expCellCount del := by
  apply sum_exp_coordinateSupDist_le (by positivity : 0 < 2 * del) S y0
  simpa only [show 2 * del / 4 = del / 2 by ring] using sum_exp_neg_abs_le (half_pos hdel)
theorem sum_exp_neg_dist_le {ε : ℝ} (hε : 0 < ε) (S : Finset F.Cell) (y : F.Cell) :
    ∑ z ∈ S, Real.exp (-ε * cellSupDist z y) ≤ expCellCount (ε / 2) := by
  simpa only [show 2 * (ε / 2) = ε by ring] using sum_exp_cellSupDist_le (half_pos hε) S y
end YangMills.Construction.CellDistanceSums
