import YangMills.Foundations.Analysis.ExponentialPowerBounds
import YangMills.Minimizers.Chains.PropertiesOfTheColdChainForm
open scoped Quaternion Topology Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockLines
open BlockAverages
variable {j : ℕ}
noncomputable def lineBond (c : F.Site (j + 1) × Fin 4) (h : Fin 4 → ℤ) (r : ℕ) : F.Site j × Fin 4 :=
  (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2, c.2)
end YangMills.Construction.BlockLines

namespace YangMills.Construction.ComplexLevels
open BlockAverages BlockLines
variable {j : ℕ}
def HoldsOnHull (c : F.Site (j + 1) × Fin 4) (Q : F.Site j → Fin 4 → Prop) : Prop :=
  (∀ h ∈ centredCube F.blockSide, ∀ k, h + Pi.single k 1 ∈ centredCube F.blockSide →
    Q (refineSite c.1 + siteOfCoords j h) k ∧ Q (refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j h) k) ∧
  ∀ h ∈ centredCube F.blockSide, ∀ r ∈ Finset.range F.blockSide, Q (lineBond c h r).1 (lineBond c h r).2
end YangMills.Construction.ComplexLevels

namespace YangMills.Construction.BlockAverages
def symmetryInvarianceOfShareStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S S' : Finset F.Cell)
    (V V' : F.GaugeField F.top) (g : CubicSymmetry), 0 ≤ a → Odd F.blockSide → g.IsSymmetry F → (∀ z,
    z ∈ S ↔ g.actSite F.top z ∈ S') → g.TransportsField V V' → (∀ X, IsMinimalChain a S V X → ∀ Y, cellShare a S Y X =
    minimalCellShare a S Y V) → ∀ Y, minimalCellShare a S' (g.actSite F.top Y) V' = minimalCellShare a S Y V

def hessianLowerBoundStatement : Prop := ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤
    L → ∃ lam ρ σ : ℝ, 0 < lam ∧ 0 < ρ ∧ 0 < σ ∧ OnColdTopFields L σ fun F m S s V => HasCoerciveHessian a lam ρ σ S V

noncomputable def lineBlockAverage {j : ℕ} (f : F.Site j → Fin 4 → ℝ) (c : F.Site (j + 1) × Fin 4) : ℝ :=
  (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide,
    f (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2

def ExpShiftCurve : Prop := ∃ K ρ₀ : ℝ, 0 < K ∧ 0 < ρ₀ ∧ ∀ v e : imaginaryQuaternions, ‖v‖ ≤ ρ₀ →
    ∃ η : ℝ → imaginaryQuaternions, AnalyticAt ℝ η 0 ∧ η 0 = 0 ∧ (∀ᶠ τ : ℝ in 𝓝 0, expUnit (η τ) *
    expUnit v = expUnit (v + τ • e)) ∧ ‖deriv η 0 - e‖ ≤ K * ‖v‖ * ‖e‖ ∧ ‖deriv (deriv η) 0‖ ≤ K * ‖e‖ ^ 2
theorem minimalCellShare_eq_of_chainMap {a : ℝ} {S S' : Finset F.Cell} {V V' : F.GaugeField F.top} {Y Y' : F.Cell}
    (T T' : F.FieldChain → F.FieldChain) (hT : ∀ X : F.FieldChain, X F.top = V → T X F.top = V')
    (hT' : ∀ X : F.FieldChain, X F.top = V' → T' X F.top = V)
    (hTt : ∀ X : F.FieldChain, X F.top = V → chainAction a S' (T X) = chainAction a S X)
    (hTt' : ∀ X : F.FieldChain, X F.top = V' → chainAction a S (T' X) = chainAction a S' X)
    (hs : ∀ X : F.FieldChain, X F.top = V' → cellShare a S Y (T' X) = cellShare a S' Y' X)
    (hex : ∃ X, IsMinimalChain a S' V' X)
    (hone : ∀ X, IsMinimalChain a S V X → cellShare a S Y X = minimalCellShare a S Y V) :
    minimalCellShare a S' Y' V' = minimalCellShare a S Y V := by
  have hX := hex.choose_spec
  have hmin : IsMinimalChain a S V (T' hex.choose) := by
    refine ⟨hT' _ hX.1, fun X₁ h₁ => ?_⟩
    rw [hTt' _ hX.1, ← hTt X₁ h₁]; exact hX.2 _ (hT X₁ h₁)
  unfold minimalCellShare; rw [dif_pos hex, ← hs _ hX.1]; exact hone _ hmin
def gaugeInvarianceOfShareStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (γ : F.Cell → UnitQuaternion), 0 ≤ a → Odd F.blockSide → (∀ X, IsMinimalChain a S V X → ∀ Y, cellShare a S Y X =
    minimalCellShare a S Y V) → ∀ Y, minimalCellShare a S Y (gaugeTransform γ V) = minimalCellShare a S Y V

def minimalChainExistenceStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell), 0 ≤ a → (∀ (j : ℕ)
    (A : F.GaugeField j) (A' : F.GaugeField (j + 1)) e, 0 ≤ blockFit A A' e) ∧ (∀ (j : ℕ) (A : F.GaugeField j),
    0 ≤ minimalAction a S j A) ∧ (∀ (j : ℕ) (V : F.GaugeField (j + 1)), ∃ W : F.GaugeField j, blockEnergy a S j W V =
    minimalAction a S (j + 1) V ∧ ∀ W', blockEnergy a S j W V ≤ blockEnergy a S j W' V) ∧ ∀ V : F.GaugeField F.top,
    ∃ A : F.FieldChain, IsMinimalChain a S V A ∧ chainAction a S A = minimalAction a S F.top V

def flatField (F : BlockFrame) (j : ℕ) : F.GaugeField j := fun _ _ => 1
def flatTopVanishingStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell), 0 ≤ a → Odd F.blockSide →
    (∀ (j : ℕ) (s : ℝ), 0 < s → IsCold S j s (flatField F j)) ∧ (∀ j, minimalAction a S j (flatField F j) = 0) ∧
    ∀ Y, minimalCellShare a S Y (flatField F F.top) = 0

def gaugeCovarianceStatement : Prop := ∀ (F : BlockFrame) (j : ℕ), j < F.top → 0 < F.blockSide →
    Function.Injective (refineSite (F := F) (j := j)) ∧
    (∀ (g : F.Site j → UnitQuaternion) (A : F.GaugeField j) (e : F.Site (j + 1) × Fin 4),
      contourAverage (gaugeTransform g A) e = (g (refineSite e.1) : ℍ[ℝ]) * contourAverage A e *
        (((g (refineSite (e.1 + unitStep (j + 1) e.2)))⁻¹ : UnitQuaternion) : ℍ[ℝ])) ∧
    (∀ (g : F.Site j → UnitQuaternion) (A : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4),
      plaquetteHolonomy (gaugeTransform g A) p = g p.1 * plaquetteHolonomy A p * (g p.1)⁻¹) ∧
    ∀ (g : F.Site j → UnitQuaternion) (g' : F.Site (j + 1) → UnitQuaternion) (A : F.GaugeField j)
      (A' : F.GaugeField (j + 1)) (e : F.Site (j + 1) × Fin 4), g (refineSite e.1) = g' e.1 →
      g (refineSite (e.1 + unitStep (j + 1) e.2)) = g' (e.1 + unitStep (j + 1) e.2) →
      blockFit (gaugeTransform g A) (gaugeTransform g' A') e = blockFit A A' e

abbrev BlockFrame.SiteGauge (F : BlockFrame) : Type := (j : ℕ) → F.Site j → UnitQuaternion
def gaugedContourAverage {j : ℕ} (X : F.GaugeField j) (k : F.Site (j + 1) → UnitQuaternion)
    (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  (k c.1 : ℍ[ℝ]) * contourAverage X c * (((k (c.1 + unitStep (j + 1) c.2))⁻¹ : UnitQuaternion) : ℍ[ℝ])
def gaugedBlockFit {j : ℕ} (X : F.GaugeField j) (k : F.Site (j + 1) → UnitQuaternion)
    (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) : ℝ :=
  ‖gaugedContourAverage X k c‖ - (gaugedContourAverage X k c * ((X' c.1 c.2)⁻¹ : UnitQuaternion)).re
def gaugedChainAction (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) (k : F.SiteGauge) : ℝ := wilsonAction S
    (X 0) + a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1), gaugedBlockFit (X j) (k (j + 1)) (X (j + 1)) c
def gaugedChainLowerBoundStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell), 0 ≤ a → 0 < F.blockSide →
    (∀ (X : F.FieldChain) (k : F.SiteGauge), minimalAction a S F.top (X F.top) ≤ gaugedChainAction a S X k) ∧
    ∀ X : F.FieldChain, gaugedChainAction a S X (fun _ _ => 1) = chainAction a S X
theorem smul_inv_norm_mem_unitary (q : ℍ[ℝ]) (hq : q ≠ 0) : (‖q‖⁻¹ • q) ∈ unitary ℍ[ℝ] := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  apply UnitQuaternions.mem_unitary_of_normSq_eq_one
  rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]; field_simp
def polarUnit (q : ℍ[ℝ]) : UnitQuaternion :=
  if hq : q = 0 then 1 else ⟨‖q‖⁻¹ • q, smul_inv_norm_mem_unitary q hq⟩
def baseSite {j : ℕ} (y : F.Site j) : F.Site 0 := siteOfCoords 0 fun i => (F.blockSide : ℤ) ^ j * siteCoords y i
def cutoffProfile (t : ℝ) : ℝ := Real.smoothTransition ((0.9 - |t|) / 0.3)
def cellCutoff (x : F.Site 0) (z : F.Cell) : ℝ :=
  ∏ i, cutoffProfile ((((x - cellCentre 0 z) i).valMinAbs : ℝ) / (F.blockSide : ℝ) ^ F.top)
def cellPartition (S : Finset F.Cell) (x : F.Site 0) (z : F.Cell) : ℝ :=
  cellCutoff x z ^ 2 / ∑ y ∈ S, cellCutoff x y ^ 2
def signVectors : List (Fin 4 → ℤ) :=
  let signs : List ℤ := [1, -1]
  signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c => signs.map fun d => ![a, b, c, d]
def IsOrthantClosedNear (S : Finset F.Cell) (z : F.Cell) (e : Fin 4 → ℤ) : Prop :=
  ∀ q ∈ S, cellSupDist q z ≤ 32 → ∀ h : Fin 4 → ℤ, (∀ i, 0 ≤ e i * h i) → (∀ i, |h i| ≤ 32) →
    q + siteOfCoords F.top h ∈ S
def closedOrthant (S : Finset F.Cell) (z : F.Cell) : Fin 4 → ℤ :=
  (signVectors.find? fun e => decide (IsOrthantClosedNear S z e)).getD fun _ => 1
def cellDisplacement (y y' : F.Cell) : Fin 4 → ℤ := fun i => ((y' - y) i).valMinAbs
def orthantPart (e o : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => if 0 ≤ e i * o i then o i else 0
def cellParallelTransport (S : Finset F.Cell) (V : F.GaugeField F.top) (y y' : F.Cell) : UnitQuaternion :=
  pathHolonomy V y (axisPath (orthantPart (closedOrthant S y) (cellDisplacement y y')) 1 ++
    axisPath (cellDisplacement y y' - orthantPart (closedOrthant S y) (cellDisplacement y y')) 1)
/-- Average after parallel transport into the receiving cell. -/
def frameAverage (S : Finset F.Cell) (V : F.GaugeField F.top) (x : F.Site 0) (f : F.Cell → ℍ[ℝ]) (i : F.Cell) : ℍ[ℝ] :=
  ∑ k ∈ S, (cellPartition S x k : ℍ[ℝ]) * ((cellParallelTransport S V i k : ℍ[ℝ]) * f k)
/-- The correction keeps the component at the enclosing cell equal to one.
All finite iterates only read transports between cells meeting the cutoff. -/
def frameIterate (S : Finset F.Cell) (V : F.GaugeField F.top) (x : F.Site 0) : ℕ → F.Cell → ℍ[ℝ]
  | 0 => fun i => cellParallelTransport S V i (enclosingCell x)
  | n + 1 => fun i =>
    let f := frameIterate S V x n; let p := frameAverage S V x f
    p i + f i * (1 - p (enclosingCell x))
def leadingFrame (S : Finset F.Cell) (V : F.GaugeField F.top) (x : F.Site 0) (i : F.Cell) : ℍ[ℝ] :=
  (Real.sqrt (cellPartition S x i) : ℍ[ℝ]) * Filter.limUnder Filter.atTop (fun n => frameIterate S V x n i)
def quaternionPairing (S : Finset F.Cell) (f g : F.Cell → ℍ[ℝ]) : ℍ[ℝ] := ∑ y ∈ S, star (f y) * g y
def referenceGaugeField (S : Finset F.Cell) (V : F.GaugeField F.top) (j : ℕ) : F.GaugeField j := fun y i =>
    polarUnit (quaternionPairing S (leadingFrame S V (baseSite y)) (leadingFrame S V (baseSite (y + unitStep j i))))
def referenceFieldChain (S : Finset F.Cell) (V : F.GaugeField F.top) : F.FieldChain := by
  classical exact Function.update (fun j => referenceGaugeField S V j) F.top V
def referenceDefect (R : F.FieldChain) (j : ℕ) (c : F.Site (j + 1) × Fin 4) : UnitQuaternion :=
  R (j + 1) c.1 c.2 * (polarUnit (contourAverage (R j) c))⁻¹
def relativePathAverage {j : ℕ} (X R : F.GaugeField j) (y : F.Site (j + 1)) : ℍ[ℝ] :=
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    ((pathHolonomy X (refineSite y) (axisPath h π) *
      (pathHolonomy R (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ])
def balancingGauge {j : ℕ} (X R : F.GaugeField j) (y : F.Site (j + 1)) : UnitQuaternion :=
  (polarUnit (relativePathAverage X R y))⁻¹
structure ChainChart (F : BlockFrame) where
  fine : F.Site 0 → Fin 4 → imaginaryQuaternions
  coarse : (j : ℕ) → F.Site (j + 1) → Fin 4 → imaginaryQuaternions
def chartField (R : F.FieldChain) (U : ChainChart F) : (j : ℕ) → F.GaugeField j
  | 0 => fun x i => expUnit (U.fine x i) * R 0 x i
  | j + 1 => fun y i => expUnit (U.coarse j y i) * referenceDefect R j (y, i) *
      polarUnit (gaugedContourAverage (chartField R U j) (balancingGauge (chartField R U j) (R j)) (y, i))
def chartChain (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) : F.FieldChain := by
  classical exact Function.update (chartField R U) F.top V
def chartGauge (R : F.FieldChain) (U : ChainChart F) : F.SiteGauge
  | 0 => fun _ => 1
  | j + 1 => balancingGauge (chartField R U j) (R j)
def chartAction (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) : ℝ :=
  gaugedChainAction a S (chartChain R U V) (chartGauge R U)

def adjointAction (g : UnitQuaternion) (w : ℍ[ℝ]) : ℍ[ℝ] := (g : ℍ[ℝ]) * w * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])
def linearizedCurl (R : F.GaugeField 0) (a : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (p : F.Site 0 × Fin 4 × Fin 4) : ℍ[ℝ] :=
  let μ := p.2.1
  let ν := p.2.2; let x := p.1
  let r1 := R x μ; let r2 := R (x + unitStep 0 μ) ν
  let r3 := R (x + unitStep 0 ν) μ; let r4 := R x ν
  (a x μ : ℍ[ℝ]) + adjointAction r1 (a (x + unitStep 0 μ) ν) -
    adjointAction (r1 * r2 * r3⁻¹) (a (x + unitStep 0 ν) μ) - adjointAction (r1 * r2 * r3⁻¹ * r4⁻¹) (a x ν)
def parallelAverage {j : ℕ} (R : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    ∑ r ∈ Finset.range F.blockSide,
      adjointAction (pathHolonomy R (refineSite c.1) (axisPath h π ++ List.replicate r (c.2, true)))
        (f (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2)
def linearPart (R : F.FieldChain) (U : ChainChart F) : (j : ℕ) → F.Site j → Fin 4 → ℍ[ℝ]
  | 0 => fun x i => U.fine x i
  | j + 1 => fun y i => parallelAverage (R j) (linearPart R U j) (y, i) +
      if j + 1 < F.top then ((U.coarse j y i : imaginaryQuaternions) : ℍ[ℝ]) else 0
namespace CoordinateLinear
theorem parallelAverage_add {j : ℕ} (R : F.GaugeField j) (f g : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) :
    parallelAverage R (fun x i => f x i + g x i) c = parallelAverage R f c + parallelAverage R g c := by
  simp only [parallelAverage, adjointAction, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
theorem linearPart_add_of_components (R : F.FieldChain) {U₁ U₂ U₃ : ChainChart F} (hFine : ∀ x i,
    (U₃.fine x i : ℍ[ℝ]) = U₁.fine x i + U₂.fine x i) (hCoarse : ∀ j y i, (U₃.coarse j y i : ℍ[ℝ]) = U₁.coarse j y i +
    U₂.coarse j y i) (k : ℕ) : linearPart R U₃ k = fun x i => linearPart R U₁ k x i + linearPart R U₂ k x i := by
  induction k with
  | zero => exact funext fun x => funext fun i => hFine x i
  | succ k ih =>
    funext y i; simp only [linearPart, ih, parallelAverage_add]; split_ifs
    · rw [hCoarse]; abel
    · simp
end CoordinateLinear
def bondsOver (S B : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4) := by
  classical exact (innerBonds S j).filter fun b => enclosingCell b.1 ∈ B
def plaquettesOver (S B : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4 × Fin 4) := by
  classical exact (innerPlaquettes S j).filter fun p => enclosingCell p.1 ∈ B
abbrev BlockFrame.SiteWeights (F : BlockFrame) : Type := (j : ℕ) → F.Site j → ℝ
def localNormSq (S B : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) : ℝ :=
  Real.sqrt (∑ b ∈ bondsOver S B 0, (w 0 b.1 * ‖U.fine b.1 b.2‖) ^ 4) +
    ∑ p ∈ plaquettesOver S B 0, (w 0 p.1 * ‖linearizedCurl (R 0) U.fine p‖) ^ 2 +
    ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S B (j + 1), (w (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2
def cellBall (S : Finset F.Cell) (z : F.Cell) (r : ℕ) : Finset F.Cell := by
  classical exact S.filter fun y => cellSupDist z y ≤ r
def localNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) (z : F.Cell) : ℝ :=
  Real.sqrt (localNormSq S (cellBall S z 3) R U w)
namespace ChartNorms
variable (S B : Finset F.Cell) (R' : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
theorem sqrt_sum_pow_four_le_localNormSq :
    Real.sqrt (∑ b ∈ bondsOver S B 0, (w 0 b.1 * ‖U.fine b.1 b.2‖) ^ 4) ≤ localNormSq S B R' U w := by
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
theorem sum_pow_four_le_localNormSq_sq :
    ∑ b ∈ bondsOver S B 0, (w 0 b.1 * ‖U.fine b.1 b.2‖) ^ 4 ≤ localNormSq S B R' U w ^ 2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sum_pow_four_le_localNormSq S B R' U w) 2
  rwa [Real.sq_sqrt (by positivity)] at h
theorem sum_curl_sq_le_localNormSq :
    ∑ p ∈ plaquettesOver S B 0, (w 0 p.1 * ‖linearizedCurl (R' 0) U.fine p‖) ^ 2 ≤ localNormSq S B R' U w := by
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
theorem sum_coarse_sq_le_localNormSq :
    ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S B (j + 1), (w (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2 ≤
      localNormSq S B R' U w := le_add_of_nonneg_left (by positivity)
end ChartNorms
def weightedNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) : ℝ :=
  Real.sqrt (∑ z ∈ S, localNorm S R U w z ^ 2)
def baseDistance {j : ℕ} (x : F.Site j) (p : F.Site 0) : ℕ :=
  Finset.univ.sup fun i => (((baseSite x - p) i).valMinAbs).natAbs
def scaleRadius (F : BlockFrame) (j : ℕ) (p : F.Site 0) (x : F.Site j) : ℝ :=
  min ((F.blockSide : ℝ) ^ F.top) (max ((F.blockSide : ℝ) ^ j) (baseDistance x p))
def decayWeights (F : BlockFrame) (δ θ : ℝ) (p : F.Site 0) (y0 : F.Cell) : F.SiteWeights :=
  fun j x => Real.exp (-δ * cellSupDist (enclosingCell x) y0) * (scaleRadius F j p x / (F.blockSide : ℝ) ^ F.top) ^ (-θ)
def supWeightedNorm (S : Finset F.Cell) (δ : ℝ) (R : F.FieldChain) (U : ChainChart F) : ℝ :=
  ⨆ y0 : F.Cell, weightedNorm S R U (decayWeights F δ 0 0 y0)
def quadraticFormNormSq (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) : ℝ :=
  ∑ p ∈ plaquettesOver S S 0, (w 0 p.1 * ‖linearizedCurl (R 0) U.fine p‖) ^ 2 +
    a * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1), (w (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2 +
    a * ∑ c ∈ bondsOver S S F.top, (w F.top c.1 * ‖linearPart R U F.top c.1 c.2‖) ^ 2

def chartMove (U A : ChainChart F) (τ : ℝ) : ChainChart F :=
  ⟨fun x i => U.fine x i + τ • A.fine x i, fun j y i => U.coarse j y i + τ • A.coarse j y i⟩
def chartSum (U A : ChainChart F) : ChainChart F := chartMove U A 1
def IsStationaryAlong (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (U A : ChainChart F) : Prop := HasDerivAt (fun τ : ℝ => chartAction a S R (chartMove U A τ) V) 0 0
def ChartEqOnBonds (S : Finset F.Cell) (U U' : ChainChart F) : Prop := (∀ b ∈ innerBonds S 0, U.fine b.1 b.2 =
    U'.fine b.1 b.2) ∧ ∀ j, j + 1 < F.top → ∀ c ∈ innerBonds S (j + 1), U.coarse j c.1 c.2 = U'.coarse j c.1 c.2
def oneSiteWeights (F : BlockFrame) : F.SiteWeights := fun _ _ => 1
def chartBondMisfit (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) (j : ℕ)
    (c : F.Site (j + 1) × Fin 4) : UnitQuaternion := chartChain R U V (j + 1) c.1 c.2 *
    (polarUnit (gaugedContourAverage (chartChain R U V j) (chartGauge R U (j + 1)) c))⁻¹
def normSubOne (g : UnitQuaternion) : ℝ := ‖(g : ℍ[ℝ]) - 1‖
def referenceSecondDeriv (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (V : F.GaugeField F.top) (U A : ChainChart F) : ℝ := deriv (fun τ : ℝ =>
    deriv (fun σ : ℝ => chartAction a S R (chartMove (chartMove ⟨fun _ _ => 0, fun _ _ _ => 0⟩ U τ) A σ) V) 0) 0
abbrev WeightedChartBound (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (δ θ B : ℝ) : Prop :=
  ∀ (p : F.Site 0) (z : F.Cell) (t : ℝ), t = θ ∨ t = 0 → weightedNorm S R U (decayWeights F δ t p z) ≤ B

def chartGap (R : F.FieldChain) (U : ChainChart F) (j : ℕ) (x : F.Site j) (i : Fin 4) : UnitQuaternion :=
  chartField R U j x i * (R j x i)⁻¹
def constOneWeights (F : BlockFrame) : F.SiteWeights := fun _ _ => 1
def chartShiftAlong {ι : Type} [Fintype ι] (U : ChainChart F) (A : ι → ChainChart F) (t : ι → ℝ) : ChainChart F :=
  ⟨fun x i => U.fine x i + ∑ l, t l • (A l).fine x i, fun j y i => U.coarse j y i + ∑ l, t l • (A l).coarse j y i⟩
def zeroChart (F : BlockFrame) : ChainChart F := ⟨fun _ _ => 0, fun _ _ _ => 0⟩

def rotatedTopQuadraticForm (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ := ∑ q ∈ plaquettesOver S S 0,
    ‖linearizedCurl (R 0) A.fine q‖ ^ 2 + a * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
    ‖A.coarse j c.1 c.2‖ ^ 2 + a * ∑ c ∈ bondsOver S S F.top, ‖linearPart R A F.top c.1 c.2 - (v c.1 c.2 : ℍ[ℝ])‖ ^ 2
def expRotatedField {j : ℕ} (v : F.Site j → Fin 4 → imaginaryQuaternions) (X : F.GaugeField j) : F.GaugeField j :=
  fun x i => expUnit (v x i) * X x i

/-- A variation supported on a finite set of bonds, written in those coordinates. -/
def supportedVariation {j : ℕ} (B : Finset (F.Site j × Fin 4)) (ζ : B → imaginaryQuaternions)
    (y : F.Site j) (i : Fin 4) : imaginaryQuaternions :=
  if hb : (y, i) ∈ B then ζ ⟨(y, i), hb⟩ else 0

def AnalyticOnBondSets {j : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F.GaugeField j → G) (X : F.GaugeField j) : Prop := ∀ B : Finset (F.Site j × Fin 4),
    AnalyticAt ℝ (fun ζ : B → imaginaryQuaternions => f (expRotatedField (supportedVariation B ζ) X)) 0

def linkValueVariation {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (x : F.Site j)
    (st : PathStep) : ℍ[ℝ] :=
  if st.2 then (v x st.1 : ℍ[ℝ])
  else - adjointAction (X (x - unitStep j st.1) st.1)⁻¹ (v (x - unitStep j st.1) st.1)
def pathHolonomyVariation {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) :
    F.Site j → List PathStep → ℍ[ℝ]
  | _, [] => 0
  | x, st :: r => linkValueVariation X v x st +
      adjointAction (linkValue X x st) (pathHolonomyVariation X v (x + stepDisplacement j st) r)
def variationCurl {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (p : F.Site j × Fin 4 × Fin 4) : ℍ[ℝ] :=
  pathHolonomyVariation X v p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
def bondContourVariation {j : ℕ} (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions)
    (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] := (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide,
    ∑ π : Equiv.Perm (Fin 4), pathHolonomyVariation X v (refineSite c.1) (bondContour F.blockSide h π c.2)
def chartLineShift (w dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) (τ : ℝ) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + τ • dw x i
def SupportedOnChords (S : Finset F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : Prop :=
  ∀ b, b ∉ chordBonds S → w b.1 b.2 = 0
def chordSqNorm (S : Finset F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : ℝ :=
  ∑ b ∈ chordBonds S, ‖w b.1 b.2‖ ^ 2
def chordSqNormOnPair (S : Finset F.Cell) (y y' : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : ℝ :=
  ∑ b ∈ (chordBonds S).filter (fun b => enclosingCell b.1 = y ∨ enclosingCell b.1 = y'), ‖w b.1 b.2‖ ^ 2

def classWeight (F : BlockFrame) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) : F.SiteWeights :=
  fun j x => Real.exp (φ (enclosingCell x)) * (scaleRadius F j p x / (F.blockSide : ℝ) ^ F.top) ^ (-θ)
def invertedWeights (w : F.SiteWeights) : F.SiteWeights := fun j x => (w j x)⁻¹
def covariantDiff (R : F.GaugeField 0) (ξ : F.Site 0 → ℍ[ℝ]) : F.Site 0 → Fin 4 → ℍ[ℝ] :=
  fun x i => adjointAction (R x i) (ξ (x + unitStep 0 i)) - ξ x
def cellwiseL4Norm (S : Finset F.Cell) (w : F.Site 0 → ℝ) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) : ℝ :=
  Real.sqrt (∑ z ∈ S, Real.sqrt (∑ b ∈ bondsOver S {z} 0, (w b.1 * ‖f b.1 b.2‖) ^ 4))
def weightedBondL2Norm (S : Finset F.Cell) (w : F.Site 0 → ℝ) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) : ℝ :=
  Real.sqrt (∑ b ∈ innerBonds S 0, (w b.1 * ‖f b.1 b.2‖) ^ 2)
def baseOnlyChart (u : F.Site 0 → Fin 4 → imaginaryQuaternions) : ChainChart F := ⟨u, fun _ _ _ => 0⟩
def cellBondNorm (q : ℝ) (S : Finset F.Cell) (w : F.Site 0 → ℝ) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    (z : F.Cell) : ℝ := (∑ b ∈ bondsOver S {z} 0, (w b.1 * ‖f b.1 b.2‖) ^ q) ^ (1 / q)
def cellPlaquetteNorm (q : ℝ) (S : Finset F.Cell) (w : F.Site 0 → ℝ) (g : F.Site 0 × Fin 4 × Fin 4 → ℍ[ℝ])
    (z : F.Cell) : ℝ := (∑ p ∈ plaquettesOver S {z} 0, (w p.1 * ‖g p‖) ^ q) ^ (1 / q)
def cellSiteNorm (q : ℝ) (S : Finset F.Cell) (w : F.Site 0 → ℝ) (ξ : F.Site 0 → ℍ[ℝ]) (z : F.Cell) : ℝ := by
  classical exact
    (∑ x ∈ (sitesOfCells S 0).filter (fun x => enclosingCell x = z), (w x * ‖ξ x‖) ^ q) ^ (1 / q)
def cellTopNorm (S : Finset F.Cell) (w : F.Cell → ℝ) (f : F.Cell → Fin 4 → ℍ[ℝ]) (z : F.Cell) : ℝ :=
  Real.sqrt (∑ c ∈ bondsOver S {z} F.top, (w (c.1 : F.Cell) * ‖f c.1 c.2‖) ^ 2)

def principalHessian (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U A : ChainChart F) : ℝ :=
  ∑ q ∈ plaquettesOver S S 0, inner ℝ (linearizedCurl (R 0) U.fine q) (linearizedCurl (R 0) A.fine q) +
    a * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
      inner ℝ ((U.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ]) ((A.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ]) +
    a * ∑ c ∈ bondsOver S S F.top, inner ℝ (linearPart R U F.top c.1 c.2) (linearPart R A F.top c.1 c.2)
def hessianNearPrincipalStatement : Prop := ∀ a θ δ : ℝ, 0 < a → 0 ≤ θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 →
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      OnColdTopFields L c fun F m S s V =>
          ∀ (φ : F.Cell → ℝ) (θ' : ℝ) (p : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
            (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') → ∀ U A : ChainChart F,
              |referenceSecondDeriv a S (referenceFieldChain S V) V U A - principalHessian a S (referenceFieldChain S V) U A| ≤
                C * s * weightedNorm S (referenceFieldChain S V) U (classWeight F φ θ' p) *
                  weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p))

def chartWeightSq (ω : F.Site 0 → ℝ) (W : F.SiteWeights) (U : ChainChart F) : ChainChart F :=
  ⟨fun x i => (ω x ^ 2) • U.fine x i, fun j y i => (W (j + 1) y ^ 2) • U.coarse j y i⟩
def weightAverageCommutatorStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ θ₀ δ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
    ∀ (F : BlockFrame) (S : Finset F.Cell) (R : F.FieldChain), Odd F.blockSide → 5 ≤ F.blockSide → IsAdmissibleAmbient F →
      ∀ (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) (ω : F.Site 0 → ℝ), |θ| ≤ θ₀ →
        (∀ y y', |φ y - φ y'| ≤ δ₀ * cellSupDist y y') →
        (∀ x ∈ sitesOfCells S 0, Real.exp (-δ₀) * classWeight F φ θ p 0 x ≤ ω x ∧
          ω x ≤ Real.exp δ₀ * classWeight F φ θ p 0 x) →
        ∀ U : ChainChart F, ∑ c ∈ innerBonds S F.top, ((classWeight F φ θ p F.top c.1)⁻¹ *
              ‖linearPart R (chartWeightSq ω (classWeight F φ θ p) U) F.top c.1 c.2 -
                (classWeight F φ θ p F.top c.1 ^ 2) • linearPart R U F.top c.1 c.2‖) ^ 2 ≤
            ε ^ 2 * weightedNorm S R U (classWeight F φ θ p) ^ 2

def referenceFirstVariationStatement : Prop :=
  ∀ a θ δ : ℝ, 0 < a → 0 ≤ θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → ∃ (Ca : ℝ) (L₀ : ℕ), 0 < Ca ∧
    ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
      OnColdTopFields L c fun F m S s V =>
        ∀ (A : ChainChart F) (p : F.Site 0) (y0 : F.Cell) (θ' : ℝ), θ' = θ ∨ θ' = 0 →
          |deriv (fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove (zeroChart F) A τ) V) 0| ≤
            Ca * s * weightedNorm S (referenceFieldChain S V) A (invertedWeights (decayWeights F δ θ' p y0))

def levelGapNearCellStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
    OnColdTopFields L c fun F m S ρ V =>
        ∀ (W : ChainChart F) (x : F.Cell) (β : ℝ), x ∈ S → 0 ≤ β → β ≤ c →
          localNorm S (referenceFieldChain S V) W (oneSiteWeights F) x ≤ β → ∀ k, k < F.top →
            ∑ e ∈ innerBonds (cellBall S x 1) k,
              normSubOne (chartGap (referenceFieldChain S V) W k e.1 e.2) ^ 4 ≤ (C * β) ^ 4 ∧
            ∑ e ∈ bondsOver S {x} k, normSubOne (chartGap (referenceFieldChain S V) W k e.1 e.2) ^ 4 ≤ (C * β) ^ 4

def topMisfitNearCellStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 <
    c ∧ OnColdTopFields L c fun F m S r V => ∀ (U : ChainChart F) (z : F.Cell) (β : ℝ), z ∈ S → 0 ≤ β →
    β ≤ c → localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ β → ∀ b ∈ bondsOver S {z} F.top,
    normSubOne (chartBondMisfit (referenceFieldChain S V) U V F.depth b) ≤ C * (r + β)

def wilsonActionSecondVariationStatement : Prop :=
  ∀ (F : BlockFrame) (S : Finset F.Cell) (σ : ℝ) (U : F.GaugeField 0), 0 < σ → IsCold S 0 σ U →
    AnalyticOnBondSets (wilsonAction S) U ∧ ∀ v : F.Site 0 → Fin 4 → imaginaryQuaternions,
      ∑ p ∈ innerPlaquettes S 0, ‖variationCurl U v p‖ ^ 2 - 24 * σ * ∑ b ∈ innerBonds S 0, ‖v b.1 b.2‖ ^ 2 ≤
          deriv (deriv fun τ : ℝ => wilsonAction S (expRotatedField (fun x i => τ • v x i) U)) 0 ∧
        |deriv (fun τ : ℝ => wilsonAction S (expRotatedField (fun x i => τ • v x i) U)) 0| ≤
          6 * σ * ∑ b ∈ innerBonds S 0, ‖v b.1 b.2‖

def linearPartLocalBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : BlockFrame) (S : Finset F.Cell) (R : F.FieldChain), Odd F.blockSide → 5 ≤ F.blockSide →
    IsAdmissibleAmbient F → ∀ (U : ChainChart F) (c : F.Site F.top × Fin 4), c ∈ innerBonds S F.top →
      ‖linearPart R U F.top c.1 c.2‖ ≤ C * localNorm S R U (fun _ _ => 1) (enclosingCell c.1)

noncomputable def pureComponent (q : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (q - star q)
noncomputable def pureComponentHom : ℍ[ℝ] →+ ℍ[ℝ] := AddMonoidHom.mk' pureComponent (fun a b => by
  simp only [pureComponent, star_add, ← smul_add]; congr 1
  abel)
theorem pureComponentHom_apply (q : ℍ[ℝ]) : pureComponentHom q = pureComponent q := rfl
theorem norm_pureComponent_le (q : ℍ[ℝ]) : ‖pureComponent q‖ ≤ ‖q‖ := by
  rw [pureComponent, norm_smul]
  have h := norm_sub_le q (star q); rw [norm_star] at h
  norm_num; linarith
theorem pureComponent_add (a b : ℍ[ℝ]) :
    pureComponent (a + b) = pureComponent a + pureComponent b := pureComponentHom.map_add a b
theorem pureComponent_sub (a b : ℍ[ℝ]) :
    pureComponent (a - b) = pureComponent a - pureComponent b := pureComponentHom.map_sub a b
theorem pureComponent_coe (r : ℝ) : pureComponent (r : ℍ[ℝ]) = 0 := by simp [pureComponent]
theorem pureComponent_one : pureComponent (1 : ℍ[ℝ]) = 0 := by simp [pureComponent]
theorem quaternion_star_real_smul (r : ℝ) (q : ℍ[ℝ]) : star (r • q) = r • star q := Quaternion.star_smul r q
theorem pureComponent_smul (r : ℝ) (q : ℍ[ℝ]) : pureComponent (r • q) = r • pureComponent q := by
  simp only [pureComponent, quaternion_star_real_smul, smul_sub, smul_comm r]
theorem pureComponent_eq_zero {q : ℍ[ℝ]} (h : star q = q) : pureComponent q = 0 := by simp [pureComponent, h]
theorem pureComponent_star (q : ℍ[ℝ]) : pureComponent (star q) = - pureComponent q := by
  simp only [pureComponent, star_star, ← smul_neg, neg_sub]
theorem pureComponent_sum {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    pureComponent (∑ i ∈ s, f i) = ∑ i ∈ s, pureComponent (f i) := map_sum pureComponentHom f s
theorem re_add_pureComponent (q : ℍ[ℝ]) : (q.re : ℍ[ℝ]) + pureComponent q = q := by
  ext <;> simp [pureComponent] <;> ring
theorem pureComponent_eq_im (q : ℍ[ℝ]) : pureComponent q = q.im :=
  add_left_cancel ((re_add_pureComponent q).trans (Quaternion.re_add_im q).symm)
theorem eq_coe_re_of_star_eq {q : ℍ[ℝ]} (h : star q = q) : q = (q.re : ℍ[ℝ]) := by
  simpa only [pureComponent_eq_zero h, add_zero] using (re_add_pureComponent q).symm
theorem quaternion_re_le_norm (q : ℍ[ℝ]) : q.re ≤ ‖q‖ := by
  simpa [Quaternion.inner_def] using real_inner_le_norm q (1 : ℍ[ℝ])
theorem norm_coe_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary g
theorem norm_unitQuaternion_sub_one_sq (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * (g : ℍ[ℝ]).re := by
  rw [norm_sub_sq_real, norm_coe_unitQuaternion, norm_one, Quaternion.inner_def, star_one, mul_one]; ring

theorem coe_unitQuaternion_ne_zero (g : UnitQuaternion) : (g : ℍ[ℝ]) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_coe_unitQuaternion]; exact one_ne_zero)
theorem coe_polarUnit {q : ℍ[ℝ]} (h : q ≠ 0) :
    ((polarUnit q : UnitQuaternion) : ℍ[ℝ]) = ‖q‖⁻¹ • q := by simp [polarUnit, h]
theorem ChartFits.norm_smul_polarUnit (q : ℍ[ℝ]) : ‖q‖ • ((polarUnit q : UnitQuaternion) : ℍ[ℝ]) = q := by
  by_cases h : q = 0
  · simp [h]
  rw [coe_polarUnit h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
theorem ChartFits.norm_radial_error (q : ℍ[ℝ]) (r : ℝ) : ‖r • (polarUnit q : ℍ[ℝ]) - q‖ = |r - ‖q‖| := by
  have h := sub_smul r ‖q‖ (polarUnit q : ℍ[ℝ]); rw [ChartFits.norm_smul_polarUnit] at h
  rw [← h, norm_smul, norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs]
theorem ChartFits.norm_polarUnit_sub (q : ℍ[ℝ]) : ‖(polarUnit q : ℍ[ℝ]) - q‖ = |1 - ‖q‖| := by
  simpa only [one_smul] using ChartFits.norm_radial_error q 1
theorem ChartFits.re_mul_unit_inv (q : ℍ[ℝ]) (u : UnitQuaternion) :
    (q * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = ‖q‖ * ((polarUnit q * u⁻¹ : UnitQuaternion) : ℍ[ℝ]).re := by
  conv_lhs => rw [← ChartFits.norm_smul_polarUnit q]
  rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]; rfl
/-- A unit vector nearest to a quaternion is within twice its distance to
any given unit quaternion. The estimate also holds at zero. -/
theorem ChartOverTop.polarUnit_dist_le (a : ℍ[ℝ]) (b : UnitQuaternion) :
    ‖((polarUnit a : UnitQuaternion) : ℍ[ℝ]) - b‖ ≤ 2 * ‖a - (b : ℍ[ℝ])‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans ?_
  rw [ChartFits.norm_polarUnit_sub, abs_sub_comm, two_mul]
  exact add_le_add (by simpa only [norm_coe_unitQuaternion] using abs_norm_sub_norm_le a (b : ℍ[ℝ])) le_rfl
theorem _root_.YangMills.Construction.BlockLines.polarUnit_coe (g : UnitQuaternion) : polarUnit (g : ℍ[ℝ]) = g := by
  apply Subtype.ext; simp [coe_polarUnit (coe_unitQuaternion_ne_zero g), norm_coe_unitQuaternion]
theorem coe_unitQuaternion_inv (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (g : ℍ[ℝ]) := rfl
theorem polarUnit_mul {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) : polarUnit (a * b) = polarUnit a * polarUnit b := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_polarUnit (mul_ne_zero ha hb), coe_polarUnit ha, coe_polarUnit hb]
  rw [norm_mul, mul_inv, smul_mul_smul_comm]
theorem polarUnit_star (a : ℍ[ℝ]) : polarUnit (star a) = (polarUnit a)⁻¹ := by
  rcases (open Classical in Decidable.em (a = 0)) with rfl | ha
  · simp [polarUnit]
  · apply Subtype.ext; have hs : star a ≠ 0 := star_ne_zero.2 ha
    rw [coe_polarUnit hs, coe_unitQuaternion_inv, coe_polarUnit ha, quaternion_star_real_smul, norm_star]
theorem polarUnit_coe {r : ℝ} (h : 0 < r) : polarUnit (r : ℍ[ℝ]) = 1 := by
  apply Subtype.ext
  have hn : (r : ℍ[ℝ]) ≠ 0 := fun h0 => h.ne' (by simpa using congrArg (fun q : ℍ[ℝ] => q.re) h0)
  rw [coe_polarUnit hn, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos h]
  ext <;> simp [h.ne']
theorem pureComponent_polarUnit {q : ℍ[ℝ]} (h : q ≠ 0) :
    pureComponent ((polarUnit q : UnitQuaternion) : ℍ[ℝ]) = ‖q‖⁻¹ • pureComponent q := by
  rw [coe_polarUnit h, pureComponent_smul]
theorem norm_polarUnit_sub_one_le {q : ℍ[ℝ]} (h : 0 ≤ q.re) (h0 : q ≠ 0) :
    ‖((polarUnit q : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 2 * ‖pureComponent q‖ / ‖q‖ := by
  rw [le_div_iff₀ (norm_pos_iff.2 h0), mul_comm, ← norm_norm q, ← norm_smul, smul_sub,
    ChartFits.norm_smul_polarUnit, ← Quaternion.coe_mul_eq_smul, mul_one, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub q (q.re : ℍ[ℝ]) _).trans ?_
  have hr := abs_norm_sub_norm_le (q.re : ℍ[ℝ]) q
  rw [Quaternion.norm_coe, Real.norm_of_nonneg h, norm_sub_rev] at hr
  rw [← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs]
  rw [sub_eq_of_eq_add' (re_add_pureComponent q).symm] at hr ⊢; exact add_le_add le_rfl hr
theorem norm_coe_mul_sub_one_le (a b : UnitQuaternion) :
    ‖((a * b : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ‖(a : ℍ[ℝ]) - 1‖ + ‖(b : ℍ[ℝ]) - 1‖ := by
  rw [Submonoid.coe_mul, add_comm]; refine (norm_sub_le_norm_sub_add_norm_sub _ (a : ℍ[ℝ]) _).trans ?_
  rw [← mul_sub_one, CStarRing.norm_coe_unitary_mul]
theorem expUnit_linear_remainder_le_sq (w : imaginaryQuaternions) (h : ‖w‖ ≤ 1) :
    ‖((expUnit w : UnitQuaternion) : ℍ[ℝ]) - 1 - (w : ℍ[ℝ])‖ ≤ ‖w‖ ^ 2 := by
  exact _root_.YangMills.Construction.ExponentialPowerBounds.norm_exp_sub_one_sub_le_sq (𝕂 := ℝ) (x := (w : ℍ[ℝ])) h
theorem norm_mul_linear_remainder_le {R : Type*} [NormedRing R] (a b x y : R) :
    ‖a * b - 1 - (x + y)‖ ≤ ‖a - 1 - x‖ + ‖b - 1 - y‖ + ‖a - 1‖ * ‖b - 1‖ := by
  rw [show a * b - 1 - (x + y) = (a - 1 - x) + (b - 1 - y) + (a - 1) * (b - 1) by noncomm_ring]
  exact norm_add_le_of_le (norm_add_le _ _) (norm_mul_le _ _)
theorem four_unit_linear_remainder_pairwise (g h q r : UnitQuaternion) (x y z w : ℍ[ℝ]) :
    ‖((g * h * q * r : UnitQuaternion) : ℍ[ℝ]) - 1 - (x + y + z + w)‖ ≤
      ‖(g : ℍ[ℝ]) - 1 - x‖ + ‖(h : ℍ[ℝ]) - 1 - y‖ + ‖(q : ℍ[ℝ]) - 1 - z‖ + ‖(r : ℍ[ℝ]) - 1 - w‖ +
        ‖(g : ℍ[ℝ]) - 1‖ * ‖(h : ℍ[ℝ]) - 1‖ + (‖(g : ℍ[ℝ]) - 1‖ + ‖(h : ℍ[ℝ]) - 1‖) * ‖(q : ℍ[ℝ]) - 1‖ +
          (‖(g : ℍ[ℝ]) - 1‖ + ‖(h : ℍ[ℝ]) - 1‖ + ‖(q : ℍ[ℝ]) - 1‖) * ‖(r : ℍ[ℝ]) - 1‖ := by
  have u := norm_coe_mul_sub_one_le g h
  have v := (norm_coe_mul_sub_one_le (g * h) q).trans (add_le_add u le_rfl)
  simp only [Submonoid.coe_mul] at u v ⊢
  linarith only [norm_mul_linear_remainder_le (g : ℍ[ℝ]) h x y, norm_mul_linear_remainder_le ((g : ℍ[ℝ]) * h) q
    (x + y) z, norm_mul_linear_remainder_le ((g : ℍ[ℝ]) * h * q) r (x + y + z) w, mul_le_mul_of_nonneg_right u
    (norm_nonneg ((q : ℍ[ℝ]) - 1)), mul_le_mul_of_nonneg_right v (norm_nonneg ((r : ℍ[ℝ]) - 1))]

theorem norm_coe_conj_sub_one (a b : UnitQuaternion) :
    ‖((a * b * a⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ = ‖(b : ℍ[ℝ]) - 1‖ := by
  rw [← CStarRing.norm_coe_unitary_mul a ((b : ℍ[ℝ]) - 1), ← CStarRing.norm_mul_coe_unitary ((a : ℍ[ℝ]) * ((b : ℍ[ℝ]) - 1)) a⁻¹]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_sub_one, sub_mul, coe_unitQuaternion_inv, a.property.2]
theorem norm_coe_inv_sub_one (a : UnitQuaternion) : ‖((a⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ = ‖(a : ℍ[ℝ]) - 1‖ := by
  rw [coe_unitQuaternion_inv, (show star (a : ℍ[ℝ]) - 1 = star ((a : ℍ[ℝ]) - 1) by simp), norm_star]

namespace MinimalChain
theorem blockFit_nonneg {j : ℕ} (X : F.GaugeField j) (X' : F.GaugeField (j + 1))
    (c : F.Site (j + 1) × Fin 4) : 0 ≤ blockFit X X' c := by
  exact sub_nonneg.mpr ((BlockAverages.quaternion_re_le_norm _).trans_eq
    (by rw [norm_mul, BlockAverages.norm_coe_unitQuaternion, mul_one]))
theorem one_sub_re_nonneg (g : UnitQuaternion) : 0 ≤ 1 - (g : ℍ[ℝ]).re :=
  sub_nonneg.mpr ((BlockAverages.quaternion_re_le_norm _).trans_eq (BlockAverages.norm_coe_unitQuaternion g))
theorem sum_blockFit_nonneg (S : Finset F.Cell) (j : ℕ) (W : F.GaugeField j) (V : F.GaugeField (j + 1)) :
    0 ≤ ∑ c ∈ innerBonds S (j + 1), blockFit W V c := Finset.sum_nonneg fun c _ => blockFit_nonneg _ _ _
theorem minimalAction_nonneg (a : ℝ) (ha : 0 ≤ a) (S : Finset F.Cell) :
    ∀ (j : ℕ) (X : F.GaugeField j), 0 ≤ minimalAction a S j X := fun j => by
  induction j with
  | zero => exact fun X => Finset.sum_nonneg fun p _ => one_sub_re_nonneg _
  | succ j ih =>
    exact fun V => Real.iInf_nonneg fun W => add_nonneg (ih W) (mul_nonneg ha (sum_blockFit_nonneg S j W V))

end MinimalChain
def unitQuaternionLog (g : UnitQuaternion) : ℍ[ℝ] :=
  if pureComponent (g : ℍ[ℝ]) = 0 then (if 0 ≤ (g : ℍ[ℝ]).re then 0 else ⟨0, Real.pi, 0, 0⟩)
  else (Real.arccos (g : ℍ[ℝ]).re / ‖pureComponent (g : ℍ[ℝ])‖) • pureComponent (g : ℍ[ℝ])
def gaugedBondAverage (R : F.FieldChain) (U : ChainChart F) (j : ℕ) (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  gaugedContourAverage (chartField R U j) (balancingGauge (chartField R U j) (R j)) c
def bondAverageGap (R : F.FieldChain) (U : ChainChart F) (j : ℕ) (c : F.Site (j + 1) × Fin 4) : UnitQuaternion :=
  polarUnit (gaugedBondAverage R U j c) * (polarUnit (contourAverage (R j) c))⁻¹

def topAverageInDecayWeightStatement : Prop :=
  ∀ del : ℝ, 0 < del → del ≤ 1 / 8 → ∃ K : ℝ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    OnColdTopFields L c fun F m S s V =>
        ∀ (A : ChainChart F) (θ' : ℝ) (p : F.Site 0) (y0 : F.Cell), 0 ≤ θ' → θ' ≤ 1 / 8 → ∀ b ∈ innerBonds S F.top,
            let z := enclosingCell b.1
            let n := Real.exp (-del * cellSupDist z y0) *
              localNorm S (referenceFieldChain S V) A (invertedWeights (decayWeights F del θ' p y0)) z
            ‖linearPart (referenceFieldChain S V) A F.top b.1 b.2‖ ≤ K * n ∧ ∀ q : ℍ[ℝ], HasDerivAt
                (fun τ : ℝ => gaugedBondAverage (referenceFieldChain S V) (chartMove (zeroChart F) A τ) F.depth b) q 0 →
              ‖q * (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - linearPart (referenceFieldChain S V) A F.top b.1 b.2‖ ≤
                C * s * n

end YangMills.Construction.BlockAverages
end
