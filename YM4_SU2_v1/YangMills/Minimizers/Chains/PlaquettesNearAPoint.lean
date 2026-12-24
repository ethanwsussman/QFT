import YangMills.Minimizers.Chains.PlaquetteEdgeIncidence
import YangMills.Minimizers.Chains.SitesOfAPatch
import YangMills.Minimizers.Chains.FactsOfTheLogarithm
import YangMills.Minimizers.Chains.RegularityInSmallCoordinates
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.PlaquetteExpansion
open BlockAverages BlockLines BlockWeights LatticePaths
noncomputable def covariantCurlAt {j : ℕ} (R : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ])
    (p : F.Site j × Fin 4 × Fin 4) : ℍ[ℝ] := f p.1 p.2.1 + adjointAction (R p.1 p.2.1)
    (f (p.1 + unitStep j p.2.1) p.2.2) - adjointAction (R p.1 p.2.1 * R (p.1 + unitStep j p.2.1) p.2.2 *
    (R (p.1 + unitStep j p.2.2) p.2.1)⁻¹) (f (p.1 + unitStep j p.2.2) p.2.1) - adjointAction (R p.1 p.2.1 *
    R (p.1 + unitStep j p.2.1) p.2.2 * (R (p.1 + unitStep j p.2.2) p.2.1)⁻¹ * (R p.1 p.2.2)⁻¹) (f p.1 p.2.2)
theorem plaquetteHolonomy_eq {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (μ ν : Fin 4) : plaquetteHolonomy X (x, μ, ν) =
      X x μ * X (x + unitStep j μ) ν * (X (x + unitStep j ν) μ)⁻¹ * (X x ν)⁻¹ := BlockAverages.plaquetteHolonomy_eq_four_edges X x μ ν
theorem pureComponent_coe_inv (g : UnitQuaternion) :
    pureComponent ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = - pureComponent (g : ℍ[ℝ]) := by
  rw [BlockAverages.coe_unitQuaternion_inv, BlockAverages.pureComponent_star]
private theorem norm_unit_sub_one_sub_pure (g : UnitQuaternion) :
    ‖(g : ℍ[ℝ]) - 1 - pureComponent (g : ℍ[ℝ])‖ ≤ ‖(g : ℍ[ℝ]) - 1‖ ^ 2 / 2 := by
  rw [sub_right_comm, sub_eq_of_eq_add (BlockAverages.re_add_pureComponent (g : ℍ[ℝ])).symm,
    norm_coe_sub_one_sq g, ← Quaternion.coe_one, ← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (re_coe_le_one g))]
  linarith
theorem norm_coe_four_mul_sub_one_le (a b c d : UnitQuaternion) : ‖((a * b * c⁻¹ * d⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      ‖pureComponent (a : ℍ[ℝ]) + pureComponent (b : ℍ[ℝ]) - pureComponent (c : ℍ[ℝ]) - pureComponent (d : ℍ[ℝ])‖ +
        2 * (‖(a : ℍ[ℝ]) - 1‖ + ‖(b : ℍ[ℝ]) - 1‖ + ‖(c : ℍ[ℝ]) - 1‖ + ‖(d : ℍ[ℝ]) - 1‖) ^ 2 := by
  let p := pureComponent (a : ℍ[ℝ]) + pureComponent (b : ℍ[ℝ]) - pureComponent (c : ℍ[ℝ]) - pureComponent (d : ℍ[ℝ])
  have h := four_unit_linear_remainder_pairwise a b c⁻¹ d⁻¹ (pureComponent (a : ℍ[ℝ])) (pureComponent (b : ℍ[ℝ]))
    (pureComponent ((c⁻¹ : UnitQuaternion) : ℍ[ℝ])) (pureComponent ((d⁻¹ : UnitQuaternion) : ℍ[ℝ]))
  have hres := add_le_add (add_le_add (add_le_add (norm_unit_sub_one_sub_pure a)
    (norm_unit_sub_one_sub_pure b)) (norm_unit_sub_one_sub_pure c⁻¹)) (norm_unit_sub_one_sub_pure d⁻¹)
  simp only [pureComponent_coe_inv, ← sub_eq_add_neg, BlockAverages.norm_coe_inv_sub_one] at h hres
  have htriangle := norm_sub_norm_le (((a * b * c⁻¹ * d⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1) p
  unfold p at htriangle
  linarith only [h, hres, htriangle,
    sq_nonneg (‖(a : ℍ[ℝ]) - 1‖ + ‖(b : ℍ[ℝ]) - 1‖ + ‖(c : ℍ[ℝ]) - 1‖ + ‖(d : ℍ[ℝ]) - 1‖)]
theorem four_mul_eq_conj_mul (X1 X2 X3 X4 r1 r2 r3 r4 : UnitQuaternion) : X1 * X2 * X3⁻¹ * X4⁻¹ =
    (X1 * r1⁻¹ * (r1 * (X2 * r2⁻¹) * r1⁻¹) * ((r1 * r2 * r3⁻¹) * (X3 * r3⁻¹) * (r1 * r2 * r3⁻¹)⁻¹)⁻¹ *
      ((r1 * r2 * r3⁻¹ * r4⁻¹) * (X4 * r4⁻¹) * (r1 * r2 * r3⁻¹ * r4⁻¹)⁻¹)⁻¹) * (r1 * r2 * r3⁻¹ * r4⁻¹) := by group

-- Compare the four edge errors after transporting them to the base vertex.
private theorem norm_transported_four_le (g1 g2 g3 g4 r1 t3 t4 : UnitQuaternion) :
    ‖((g1 * (r1 * g2 * r1⁻¹) * (t3 * g3 * t3⁻¹)⁻¹ * (t4 * g4 * t4⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      ‖pureComponent (g1 : ℍ[ℝ]) + adjointAction r1 (pureComponent (g2 : ℍ[ℝ])) -
        adjointAction t3 (pureComponent (g3 : ℍ[ℝ])) - adjointAction t4 (pureComponent (g4 : ℍ[ℝ]))‖ +
      2 * (‖(g1 : ℍ[ℝ]) - 1‖ + ‖(g2 : ℍ[ℝ]) - 1‖ + ‖(g3 : ℍ[ℝ]) - 1‖ + ‖(g4 : ℍ[ℝ]) - 1‖) ^ 2 := by
  have hf := norm_coe_four_mul_sub_one_le g1 (r1 * g2 * r1⁻¹) (t3 * g3 * t3⁻¹) (t4 * g4 * t4⁻¹)
  rw [BlockAverages.norm_coe_conj_sub_one r1 g2, BlockAverages.norm_coe_conj_sub_one t3 g3,
    BlockAverages.norm_coe_conj_sub_one t4 g4] at hf
  rw [← BlockLines.pureComponent_adjointAction, ← BlockLines.pureComponent_adjointAction,
    ← BlockLines.pureComponent_adjointAction]
  exact hf

theorem plaquetteDefect_le_add_curl {j : ℕ} (X R : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) :
    plaquetteDefect X p ≤ plaquetteDefect R p +
      ‖covariantCurlAt R (fun x i => pureComponent ((X x i * (R x i)⁻¹ : UnitQuaternion) : ℍ[ℝ])) p‖ +
      2 * (‖((X p.1 p.2.1 * (R p.1 p.2.1)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ +
        ‖((X (p.1 + unitStep j p.2.1) p.2.2 * (R (p.1 + unitStep j p.2.1) p.2.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ +
        ‖((X (p.1 + unitStep j p.2.2) p.2.1 * (R (p.1 + unitStep j p.2.2) p.2.1)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ +
        ‖((X p.1 p.2.2 * (R p.1 p.2.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖) ^ 2 := by
  obtain ⟨x, μ, ν⟩ := p; simp only [plaquetteDefect, plaquetteHolonomy_eq, covariantCurlAt]
  rw [four_mul_eq_conj_mul (X x μ) (X (x + unitStep j μ) ν) (X (x + unitStep j ν) μ)
    (X x ν) (R x μ) (R (x + unitStep j μ) ν) (R (x + unitStep j ν) μ) (R x ν)]
  refine (norm_coe_mul_sub_one_le _ _).trans ?_; rw [add_comm, add_assoc]
  exact add_le_add le_rfl (norm_transported_four_le (X x μ * (R x μ)⁻¹)
    (X (x + unitStep j μ) ν * (R (x + unitStep j μ) ν)⁻¹) (X (x + unitStep j ν) μ * (R (x + unitStep j ν) μ)⁻¹)
    (X x ν * (R x ν)⁻¹) (R x μ) (R x μ * R (x + unitStep j μ) ν * (R (x + unitStep j ν) μ)⁻¹)
    (R x μ * R (x + unitStep j μ) ν * (R (x + unitStep j ν) μ)⁻¹ * (R x ν)⁻¹))

theorem norm_covariantCurlAt_sub_le {j : ℕ} (R : F.GaugeField j) (f g : F.Site j → Fin 4 → ℍ[ℝ])
    (p : F.Site j × Fin 4 × Fin 4) : ‖covariantCurlAt R f p - covariantCurlAt R g p‖ ≤ ‖f p.1 p.2.1 - g p.1 p.2.1‖ +
      ‖f (p.1 + unitStep j p.2.1) p.2.2 - g (p.1 + unitStep j p.2.1) p.2.2‖ +
      ‖f (p.1 + unitStep j p.2.2) p.2.1 - g (p.1 + unitStep j p.2.2) p.2.1‖ + ‖f p.1 p.2.2 - g p.1 p.2.2‖ := by
  have regroup (a b c d x y z w : ℍ[ℝ]) :
      a + b - c - d - (x + y - z - w) = (a - x) + (b - y) - (c - z) - (d - w) := by abel
  unfold covariantCurlAt; rw [regroup]; simp only [← BlockLines.adjointAction_sub]
  exact norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le le_rfl (BlockLines.norm_adjointAction _ _).le)
    (BlockLines.norm_adjointAction _ _).le) (BlockLines.norm_adjointAction _ _).le
theorem plaquetteDefect_expCoord_le {j : ℕ} (R : F.GaugeField j) (u : F.Site j → Fin 4 → imaginaryQuaternions)
    (q : F.Site j × Fin 4 × Fin 4) (E : ℝ) (hE : PlaquetteIncidence.edgeSum (unitStep j)
    (fun b => ‖pureComponent ((expUnit (u b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) - (u b.1 b.2 : ℍ[ℝ])‖) q ≤ E) :
    plaquetteDefect (fun x i => expUnit (u x i) * R x i) q ≤ plaquetteDefect R q + ‖covariantCurlAt R (fun x i =>
    (u x i : ℍ[ℝ])) q‖ + E + 2 * PlaquetteIncidence.edgeSum (unitStep j) (fun b => ‖(u b.1 b.2 : ℍ[ℝ])‖) q ^ 2 := by
  let X : F.GaugeField j := fun x i => expUnit (u x i) * R x i
  let f : F.Site j → Fin 4 → ℍ[ℝ] := fun x i => pureComponent ((expUnit (u x i) : UnitQuaternion) : ℍ[ℝ])
  let g : F.Site j → Fin 4 → ℍ[ℝ] := fun x i => u x i
  let ε : F.Site j × Fin 4 → ℝ := fun b => ‖((expUnit (u b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) - 1‖
  have e (x) (i) : X x i * (R x i)⁻¹ = expUnit (u x i) := by simp [X]
  have hP := plaquetteDefect_le_add_curl X R q; simp only [e] at hP
  change plaquetteDefect X q ≤ plaquetteDefect R q +
    ‖covariantCurlAt R f q‖ + 2 * PlaquetteIncidence.edgeSum (unitStep j) ε q ^ 2 at hP
  have hC := (norm_sub_norm_le (covariantCurlAt R f q) (covariantCurlAt R g q)).trans
    (norm_covariantCurlAt_sub_le R f g q)
  change ‖covariantCurlAt R f q‖ - ‖covariantCurlAt R g q‖ ≤
    PlaquetteIncidence.edgeSum (unitStep j) (fun b => ‖f b.1 b.2 - g b.1 b.2‖) q at hC
  have hsize (x) (i) : ε (x, i) ≤ ‖(u x i : ℍ[ℝ])‖ := norm_exp_sub_one_le (u x i).2
  have hsum : PlaquetteIncidence.edgeSum (unitStep j) ε q ≤ PlaquetteIncidence.edgeSum (unitStep j) (fun b =>
    ‖(u b.1 b.2 : ℍ[ℝ])‖) q := add_le_add (add_le_add (add_le_add (hsize _ _) (hsize _ _)) (hsize _ _)) (hsize _ _)
  have hnonneg : 0 ≤ PlaquetteIncidence.edgeSum (unitStep j) ε q := by
    unfold PlaquetteIncidence.edgeSum ε; positivity
  have hs := pow_le_pow_left₀ hnonneg hsum 2
  change plaquetteDefect X q ≤ plaquetteDefect R q + ‖covariantCurlAt R g q‖ + E + _
  exact le_trans hP (by linarith [hC.trans hE])
end YangMills.Construction.PlaquetteExpansion

namespace YangMills.Construction.BlockAverages.TwistedTop
theorem blockMisfit_rotatedField (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (c : F.Site (F.depth + 1) × Fin 4) :
    chartBondMisfit R U (rotatedField v V) F.depth c = expUnit (v c.1 c.2) * chartBondMisfit R U V F.depth c := by
  unfold chartBondMisfit
  have e1 : chartChain R U (rotatedField v V) (F.depth + 1) = rotatedField v V := ChartCoordinates.chartChain_top R U _
  have e2 : chartChain R U V (F.depth + 1) = V := ChartCoordinates.chartChain_top R U _
  have hin : F.depth < F.top := Nat.lt_succ_self _
  rw [e1, e2, ChartCoordinates.chartChain_of_lt R U _ hin, ChartCoordinates.chartChain_of_lt R U _ hin]
  simp only [rotatedField, mul_assoc]
theorem topMisfit_rotatedField_le (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) (v : F.Site F.top →
    Fin 4 → imaginaryQuaternions) {s : ℝ} (hv : ∀ y i, ‖v y i‖ ≤ s) (b : F.Site (F.depth + 1) × Fin 4) : normSubOne
    (chartBondMisfit R U (rotatedField v V) F.depth b) ≤ s + normSubOne (chartBondMisfit R U V F.depth b) := by
  rw [blockMisfit_rotatedField]
  exact (norm_coe_mul_sub_one_le _ _).trans (add_le_add ((norm_exp_sub_one_le (v b.1 b.2).2).trans (hv _ _)) le_rfl)
end YangMills.Construction.BlockAverages.TwistedTop

namespace YangMills.Construction.BlockAverages.ColdBelowTop
open BlockLines BlockWeights PlaquetteExpansion LatticePaths LatticeFractionalIntegration FlatPairing
theorem mem_twoBlockHull_of_mem_centredCube {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L) (i : Fin 4) :
    h ∈ twoBlockHull L i := by
  simpa only [Nat.cast_zero, zero_smul, add_zero] using
    BlockLines.add_smul_basisVector_mem_twoBlockHull hh i (Nat.zero_le L)
theorem smul_basisVector_add_mem_twoBlockHull {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L) (i : Fin 4) :
    (L : ℤ) • basisVector i + h ∈ twoBlockHull L i := by
  simpa only [add_comm] using BlockLines.add_smul_basisVector_mem_twoBlockHull hh i le_rfl
end YangMills.Construction.BlockAverages.ColdBelowTop

namespace YangMills.Construction.ComplexLevels
open BlockAverages BlockLines LatticePaths LatticeFractionalIntegration
variable {j : ℕ}
theorem holdsOnHull_of_innerBonds {D : Finset F.Cell} (hj : j < F.top) (hodd : Odd F.blockSide)
    {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds D (j + 1)) {Q : F.Site j → Fin 4 → Prop}
    (hQ : ∀ b ∈ innerBonds D j, Q b.1 b.2) : HoldsOnHull c Q := by
  refine ⟨fun g hg k hk => ⟨?_, ?_⟩, fun g hg r hr => ?_⟩
  · exact hQ _ (bond_mem_innerBonds_of_mem_twoBlockHull hj hodd c hc g k
      (ColdBelowTop.mem_twoBlockHull_of_mem_centredCube hg _) (ColdBelowTop.mem_twoBlockHull_of_mem_centredCube hk _))
  · have e : refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j g =
        refineSite c.1 + siteOfCoords j ((F.blockSide : ℤ) • basisVector c.2 + g) := by
      rw [refineSite_add_unitStep hj, siteOfCoords_add, add_assoc]
    refine e.symm ▸ hQ _ (bond_mem_innerBonds_of_mem_twoBlockHull hj hodd c hc _ k (ColdBelowTop.smul_basisVector_add_mem_twoBlockHull hg _) ?_)
    rw [add_assoc]; exact ColdBelowTop.smul_basisVector_add_mem_twoBlockHull hk _
  · exact hQ _ (lineBond_mem_innerBonds hj hodd c hc g hg r (Finset.mem_range.1 hr))
end YangMills.Construction.ComplexLevels
