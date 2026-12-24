import YangMills.Minimizers.Defects.HoleContours
import YangMills.Minimizers.Defects.MeanOfAProductOfGroupVariables
open scoped Quaternion
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.SquareDescent
open BlockAverages GroupMeans LumpContours
theorem allContours_nonempty (hL : Odd F.blockSide) : (allContours F).Nonempty :=
  Finset.Nonempty.product ⟨0, centredCube_origin hL.pos⟩ Finset.univ_nonempty
def squarePath (n : ℕ) (μ ν : Fin 4) : List PathStep := List.replicate n (μ, true) ++ List.replicate n
    (ν, true) ++ List.replicate n (μ, false) ++ List.replicate n (ν, false)
def squareHolonomyDefect {j : ℕ} (A : F.GaugeField j) (x : F.Site j) (n : ℕ) (μ ν : Fin 4) : ℝ :=
  ‖((pathHolonomy A x (squarePath n μ ν) : UnitQuaternion) : ℍ[ℝ]) - 1‖
def contourHolonomy {j : ℕ} (U : F.GaugeField j) (b : F.Site (j + 1) × Fin 4) : (Fin 4 → ℤ) × Equiv.Perm
    (Fin 4) → UnitQuaternion := fun e => pathHolonomy U (refineSite b.1) (bondContour F.blockSide e.1 e.2 b.2)
def contourVariance {j : ℕ} (U : F.GaugeField j) (b : F.Site (j + 1) × Fin 4) : ℝ :=
  variance (allContours F) (contourHolonomy U b)
def sumAroundSquare {j : ℕ} (g : F.Site j × Fin 4 → ℝ) (x : F.Site j) (n : ℕ) (μ ν : Fin 4) : ℝ := ∑ r ∈ Finset.range n,
    (g (x + r • unitStep j μ, μ) + g (x + n • unitStep j μ + r • unitStep j ν, ν) +
      g (x + n • unitStep j μ + n • unitStep j ν - (r + 1) • unitStep j μ, μ) +
      g (x + n • unitStep j ν - (r + 1) • unitStep j ν, ν))
end YangMills.Construction.SquareDescent

namespace YangMills.Construction.BondContours
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
def blockPairPlaquettes {j : ℕ} (c : F.Site (j + 1) × Fin 4) : Finset (F.Site j × Fin 4 × Fin 4) :=
  cutPlaquettes (sitesBelow j c.1 ∪ sitesBelow j (c.1 + unitStep (j + 1) c.2))
end YangMills.Construction.BondContours

namespace YangMills.Construction.CellTerms
open BlockAverages LumpContours
def cellTerms (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) (g : F.SiteGauge) (z : F.Cell) : ℝ :=
  ∑ p ∈ plaquettesOver S {z} 0, plaquetteEnergy (X 0) p +
    a * ∑ j ∈ Finset.range F.top, ∑ c ∈ bondsOver S {z} (j + 1), gaugedBlockFit (X j) (g (j + 1)) (X (j + 1)) c
def chartCellTerms (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    (V : F.GaugeField F.top) (z : F.Cell) : ℝ := cellTerms a S (chartChain R U V) (chartGauge R U) z
-- Reinsertion keeps the top field fixed. Where the two cell sets agree,
-- the reference fields agree on bonds, including at vanishing averages.
def SameReference (C : Finset F.Cell) (R R' : F.FieldChain) : Prop :=
  ∀ j, j < F.top → ∀ x i, x ∈ sitesOfCells C j → x + unitStep j i ∈ sitesOfCells C j → R j x i = R' j x i
def unweightedLocalNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (z : F.Cell) : ℝ :=
  localNorm S R U (fun _ _ => 1) z
def AgreeNear (r : ℕ) (S S' : Finset F.Cell) (z : F.Cell) : Prop := ∀ y, cellSupDist z y ≤ r → (y ∈ S ↔ y ∈ S')

def smallCellTermsStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, 0 < Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ δ : ℝ, 0 < δ → ∃ cL : ℝ, 0 < cL ∧
    OnColdTopFields L cL fun F m S r V =>
        ∀ U : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) U ≤ cL →
          ∀ (β : ℝ) (z : F.Cell), z ∈ S → 0 ≤ β →
            (∀ y ∈ BlockAverages.cellBall S z 5, unweightedLocalNorm S (referenceFieldChain S V) U y ≤ β) →
            chartCellTerms a S (referenceFieldChain S V) U V z ≤ Ca * (r + β) ^ 2
end YangMills.Construction.CellTerms
end
