import YangMills.Foundations.LinearAlgebra.BoundsFromTheUnitSphere
import YangMills.Minimizers.FiniteBondPerturbations
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def imaginaryComponent (e : Fin 3) (w : imaginaryQuaternions) : ℝ := ![(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK] e
def imaginaryComponentLinear (e : Fin 3) : imaginaryQuaternions →ₗ[ℝ] ℝ where
  toFun := imaginaryComponent e
  map_add' X Y := by fin_cases e <;> simp [imaginaryComponent]
  map_smul' r X := by fin_cases e <;> simp [imaginaryComponent]
theorem imaginaryComponent_add (e : Fin 3) (X Y : imaginaryQuaternions) : imaginaryComponent e (X + Y) =
    imaginaryComponent e X + imaginaryComponent e Y := (imaginaryComponentLinear e).map_add X Y
theorem imaginaryComponent_sum {ι : Type} (e : Fin 3) (S : Finset ι) (f : ι → imaginaryQuaternions) :
    imaginaryComponent e (∑ i ∈ S, f i) = ∑ i ∈ S, imaginaryComponent e (f i) :=
  map_sum (imaginaryComponentLinear e) f S
theorem abs_imaginaryComponent_le (e : Fin 3) (w : imaginaryQuaternions) :
    |imaginaryComponent e w| ≤ ‖(w : Quaternion ℝ)‖ := FiniteBondPerturbations.abs_imaginaryCoord_le e w
namespace CriticalChainFirstOrder

def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def imaginaryUnitI : imaginaryQuaternions := ⟨quaternionI, rfl⟩
theorem norm_imaginaryUnitI : ‖imaginaryUnitI‖ = 1 := show ‖quaternionI‖ = 1 by
  suffices h : ‖quaternionI‖ ^ 2 = 1 by nlinarith [norm_nonneg quaternionI]
  · rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [quaternionI]
theorem exists_bondSpread (B : Finset (F.Site F.top × Fin 4)) (v : F.Site F.top → Fin 4 → imaginaryQuaternions)
    (hB : ∀ b, b ∉ B → v b.1 b.2 = 0) :
    ∃ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (α : Fin k → ℝ),
      1 ≤ k ∧ AreUnitVectors X ∧ ∀ τ : ℝ, bondSpread c X (τ • α) = fun y i => τ • v y i := by
  classical
  set B' := insert ((0 : F.Site F.top), (0 : Fin 4)) B with hB'; let e := B'.equivFin
  choose X hX hv using fun l => UnitSphereBounds.exists_unit_smul_of_unit imaginaryUnitI
    norm_imaginaryUnitI (v (e.symm l).1.1 (e.symm l).1.2)
  refine ⟨B'.card, fun l => (e.symm l).1, X, fun l => ‖v (e.symm l).1.1 (e.symm l).1.2‖,
    Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩, hX, ?_⟩
  · intro τ; funext y i
    simp only [bondSpread]; by_cases hm : (y, i) ∈ B'
    · rw [Finset.sum_eq_single_of_mem (e ⟨(y, i), hm⟩) (Finset.mem_univ _)]
      · have hs := hv (e ⟨(y, i), hm⟩); simp only [Equiv.symm_apply_apply] at hs
        simp only [Equiv.symm_apply_apply, if_true, Pi.smul_apply, smul_eq_mul, mul_smul, ← hs]
      · intro l _ hl; rw [if_neg]
        exact fun hc => hl (by rw [← (Subtype.ext hc : e.symm l = ⟨(y, i), hm⟩), Equiv.apply_symm_apply])
    · rw [hB (y, i) (fun h => hm (Finset.mem_insert_of_mem h)), smul_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]; exact fun hc => hm (hc ▸ (e.symm l).2)
end CriticalChainFirstOrder

def mixedDerivConstant (Ck Dk : ℕ → ℝ) (M : ℝ) (m : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition m, Ck c.length * ∏ i, (Dk (c.partSize i) + M)
def partEmbedding {k m : ℕ} (e : Fin m ↪ Fin k) (cP : OrderedFinpartition m) (i : Fin cP.length) :
    Fin (cP.partSize i) ↪ Fin k := ⟨fun l => e (cP.emb i l), e.injective.comp (cP.emb_strictMono i).injective⟩
def partSpread {F : BlockFrame} {k p : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (e : Fin p ↪ Fin k) : F.Site F.top → Fin 4 → imaginaryQuaternions :=
  bondSpread c X (iteratedFDeriv ℝ p (fun ζ : Fin k → ℝ => ζ) 0 fun l => Pi.single (e l) 1)
def localMixedDerivStatement : Prop :=
  ∀ (F : BlockFrame) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (S : Finset F.Cell)
    (R : F.FieldChain) (z : F.Cell) (B : Finset (F.Site F.top × Fin 4)) (Ck Dk : ℕ → ℝ) (U : ChainChart F)
    (Φ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E) (δ : ℝ) (r₀ k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (T : (Fin k → ℝ) → ChainChart F),
    0 ≤ δ → (∀ m, 0 ≤ Ck m) → (∀ m, 0 ≤ Dk m) → IsLocalRepresentation S R z B Ck U Φ → AreUnitVectors X →
    (∀ b ∈ B, cellSupDist z b.1 ≤ r₀) → ChartEqOnBonds S (T 0) U →
    (∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun ζ => (T ζ).fine b.1 b.2) 0) →
    (∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), AnalyticAt ℝ (fun ζ => (T ζ).coarse j b.1 b.2) 0) →
    (∀ (m : ℕ) (e : Fin m ↪ Fin k), 1 ≤ m → localNorm S R (TwistedTops.chartMixedDeriv T e) (oneSiteWeights F) z ≤
        Dk m * Real.exp (-δ * bondListDistance z (c ∘ e))) →
    AnalyticAt ℝ (fun ζ : Fin k → ℝ => Φ (T ζ) (bondSpread c X ζ)) 0 ∧ ∀ (m : ℕ) (e : Fin m ↪ Fin k), 1 ≤ m →
      ‖iteratedFDeriv ℝ m (fun ζ : Fin k → ℝ => Φ (T ζ) (bondSpread c X ζ)) 0 (fun l => Pi.single (e l) 1)‖ ≤
        mixedDerivConstant Ck Dk (Real.exp (δ * r₀)) m * Real.exp (-δ * bondListDistance z (c ∘ e))

variable {F' : BlockFrame}
def offsetChartGapNorm (S : Finset F.Cell) (R : F.FieldChain) (z Y : F.Cell) (Y' : F'.Cell) (A : ChainChart F)
    (A' : ChainChart F') : ℝ :=
  localNorm S R (chartMove A (TwistedTops.chartTranslate Y Y' A') (-1)) (oneSiteWeights F) z
def depthSiteAtSameOffset (Y : F.Cell) (Y' : F'.Cell) (x : F.Site F.depth) : F'.Site F'.depth :=
  cellCentre F'.depth Y' + siteOfCoords F'.depth fun i => ((x - cellCentre F.depth Y) i).valMinAbs
end YangMills.Construction.BlockAverages
end
