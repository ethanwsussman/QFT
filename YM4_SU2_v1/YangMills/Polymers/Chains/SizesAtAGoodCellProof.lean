import YangMills.Polymers.Frames.MeansOverContoursOfAFormForm
import YangMills.Polymers.Chains.GaugeMotionsOfAChain
import YangMills.Minimizers.Chains.MeansOfAPotential
open scoped Quaternion
namespace YangMills.Construction.BlockAverages
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockAverages.LowCostPatch
variable {F : BlockFrame}
theorem pathHolonomy_trivialField {j : ℕ} (x : F.Site j) (l : List PathStep) : pathHolonomy (flatField F j) x l = 1 :=
  ChartOverTop.pathHolonomy_one l x
theorem contourAverage_trivialField (hodd : Odd F.blockSide) {j : ℕ} (c : F.Site (j + 1) × Fin 4) :
    contourAverage (flatField F j) c = 1 := by
  simp only [contourAverage, pathHolonomy_trivialField, OneMemClass.coe_one]
  exact NearBlockMean.mean_const hodd 1
end YangMills.Construction.BlockAverages.LowCostPatch

namespace YangMills.Construction.BlockAverages
namespace ShareGaugeInvariance
variable {F : BlockFrame} {S : Finset F.Cell}
noncomputable def cellGaugeChain (γ : F.Cell → UnitQuaternion) (X : F.FieldChain) : F.FieldChain :=
  fun j => gaugeTransform (fun x => γ (enclosingCell x)) (X j)
theorem enclosingCell_refineSite (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top) {y : F.Site (j + 1)}
    : enclosingCell (refineSite y) = enclosingCell y := by
  simpa only [siteOfCoords_zero, add_zero] using BlockLines.enclosingCell_refineSite_add hodd hj y (centredCube_origin hodd.pos)
theorem cellGaugeChain_top (γ : F.Cell → UnitQuaternion) (X : F.FieldChain) :
    cellGaugeChain γ X F.top = gaugeTransform γ (X F.top) := funext fun y => funext fun i => by
  simp only [cellGaugeChain, gaugeTransform, PotentialMeans.enclosingCell_self]
variable (hodd : Odd F.blockSide)
include hodd
theorem plaquetteHolonomy_re_cellGaugeChain (γ : F.Cell → UnitQuaternion) (X : F.FieldChain)
    (p : F.Site 0 × Fin 4 × Fin 4) : ((plaquetteHolonomy (cellGaugeChain γ X 0) p : UnitQuaternion) : ℍ[ℝ]).re =
      ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re := by
  rw [show cellGaugeChain γ X 0 = gaugeTransform (fun x => γ (enclosingCell x)) (X 0) from rfl,
    (gaugeCovarianceStatement_holds F 0 (Nat.succ_pos F.depth) hodd.pos).2.2.1]
  exact TorusFields.re_unitQuaternion_conj _ _
theorem blockFit_cellGaugeChain (γ : F.Cell → UnitQuaternion) (X : F.FieldChain) {j : ℕ} (hj : j < F.top)
    (c : F.Site (j + 1) × Fin 4) :
    blockFit (cellGaugeChain γ X j) (cellGaugeChain γ X (j + 1)) c = blockFit (X j) (X (j + 1)) c := by
  exact (gaugeCovarianceStatement_holds F j hj hodd.pos).2.2.2 (fun x => γ (enclosingCell x)) (fun y => γ (enclosingCell y)) _ _ c
    (congrArg γ (enclosingCell_refineSite hodd hj)) (congrArg γ (enclosingCell_refineSite hodd hj))
theorem chainAction_cellGaugeChain (a : ℝ) (γ : F.Cell → UnitQuaternion) (X : F.FieldChain) :
    chainAction a S (cellGaugeChain γ X) = chainAction a S X := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg (a * ·) (Finset.sum_congr rfl ?_))
  · intro p _; rw [plaquetteHolonomy_re_cellGaugeChain hodd]
  · exact fun j hj => Finset.sum_congr rfl fun c _ => blockFit_cellGaugeChain hodd γ X (Finset.mem_range.1 hj) c
theorem cellShare_cellGaugeChain (a : ℝ) (Y : F.Cell) (γ : F.Cell → UnitQuaternion) (X : F.FieldChain) :
    cellShare a S Y (cellGaugeChain γ X) = cellShare a S Y X := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg (a * ·) (Finset.sum_congr rfl ?_))
  · intro p _; rw [plaquetteHolonomy_re_cellGaugeChain hodd]
  · exact fun j hj => Finset.sum_congr rfl fun c _ => by
      rw [blockFit_cellGaugeChain hodd γ X (Finset.mem_range.1 hj) c]
end ShareGaugeInvariance
theorem gaugeInvarianceOfShare : gaugeInvarianceOfShareStatement := fun F a S V γ ha hodd hone Y => by
  have hback (V₁ : F.GaugeField F.top) : gaugeTransform (fun y => (γ y)⁻¹) (gaugeTransform γ V₁) = V₁ := by
    funext y i; simp only [gaugeTransform]; group
  refine minimalCellShare_eq_of_chainMap (V := V) (V' := gaugeTransform γ V) (ShareGaugeInvariance.cellGaugeChain γ)
    (ShareGaugeInvariance.cellGaugeChain fun y => (γ y)⁻¹) (fun X hX => ?_) (fun X hX => ?_)
    (fun X _ => ShareGaugeInvariance.chainAction_cellGaugeChain hodd a γ X)
    (fun X _ => ShareGaugeInvariance.chainAction_cellGaugeChain hodd a _ X)
    (fun X _ => ShareGaugeInvariance.cellShare_cellGaugeChain hodd a Y _ X) ?_ (fun X hX => hone X hX Y)
  · rw [ShareGaugeInvariance.cellGaugeChain_top, hX]
  · rw [ShareGaugeInvariance.cellGaugeChain_top, hX, hback]
  · obtain ⟨X, hX, -⟩ := (minimalChainExistence F a S ha).2.2.2 (gaugeTransform γ V); exact ⟨X, hX⟩
end YangMills.Construction.BlockAverages
