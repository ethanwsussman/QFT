import YangMills.Minimizers.Chains.LevelsAndFields
noncomputable section
open scoped Quaternion

namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def IsAdmissibleAmbient (F : BlockFrame) : Prop := (∀ i, F.extent i = 0) ∨ ∀ i, 64 ≤ F.extent i
def IsOrthantRegular (S : Finset F.Cell) (m : ℕ) : Prop :=
  ∀ z : F.Cell, ∃ signs : Fin 4 → ℤ, (∀ i, signs i = 1 ∨ signs i = -1) ∧
    ∀ q ∈ S, cellSupDist q z ≤ m → ∀ h : Fin 4 → ℤ, (∀ i, 0 ≤ signs i * h i) →
      (∀ i, |h i| ≤ (m : ℤ)) → q + siteOfCoords F.top h ∈ S
def plaquetteDefect {j : ℕ} (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : ℝ :=
  ‖((plaquetteHolonomy X p : UnitQuaternion) : ℍ[ℝ]) - 1‖
def IsCold (S : Finset F.Cell) (j : ℕ) (s : ℝ) (X : F.GaugeField j) : Prop :=
  ∀ p ∈ innerPlaquettes S j, plaquetteDefect X p < s
abbrev OnRegularBlockFrames (L : ℕ) (P : (F : BlockFrame) → ℕ → Finset F.Cell → Prop) : Prop := ∀ (F : BlockFrame)
    (m : ℕ) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → 1024 ≤ m → IsOrthantRegular S m → P F m S

abbrev OnColdTopFields (L : ℕ) (σ : ℝ) (P : (F : BlockFrame) → ℕ → Finset F.Cell → ℝ → F.GaugeField F.top → Prop) :
    Prop := OnRegularBlockFrames L fun F m S => ∀ (s : ℝ) (V : F.GaugeField F.top),
    0 < s → s ≤ σ → IsCold S F.top s V → P F m S s V

abbrev OnSmallRotationsOfColdTops (L : ℕ) (σ : ℝ) (P : (F : BlockFrame) → ℕ → Finset F.Cell → ℝ → F.GaugeField F.top →
    (F.Site F.top → Fin 4 → imaginaryQuaternions) → Prop) : Prop := OnRegularBlockFrames L fun F m S =>
    ∀ (s : ℝ) (V : F.GaugeField F.top) (v : F.Site F.top → Fin 4 → imaginaryQuaternions),
    0 < s → s ≤ σ → IsCold S F.top s V → (∀ y i, ‖v y i‖ ≤ s) → P F m S s V v

def AgreeOnBonds (S : Finset F.Cell) (j : ℕ) (X X' : F.GaugeField j) : Prop :=
  ∀ b ∈ innerBonds S j, X b.1 b.2 = X' b.1 b.2
def gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) : F.GaugeField j :=
  fun x i => γ x * X x i * (γ (x + unitStep j i))⁻¹
def cellOffset (x : F.Site F.depth) : Fin 4 → ℤ := fun i => ((x - cellCentre F.depth (enclosingCell x)) i).valMinAbs
def IsCrossingBond (b : F.Site F.depth × Fin 4) : Prop := enclosingCell (b.1 + unitStep F.depth b.2) ≠ enclosingCell b.1
def IsAxialTreeBond (b : F.Site F.depth × Fin 4) : Prop := ¬ IsCrossingBond b ∧ ∀ l, b.2 < l → cellOffset b.1 l = 0
open Classical in
def chordBonds (S : Finset F.Cell) : Finset (F.Site F.depth × Fin 4) :=
  (innerBonds S F.depth).filter fun b => ¬ IsAxialTreeBond b
open Classical in
def chartedField (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : F.GaugeField F.depth :=
  fun x i =>
    if IsCrossingBond (x, i) then expUnit (w x i) * V (enclosingCell x) i
    else if IsAxialTreeBond (x, i) then 1 else expUnit (w x i)
theorem analyticAt_coe_expUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → imaginaryQuaternions} {x : E} (h : AnalyticAt ℝ (fun t => (w t : ℍ[ℝ])) x) : AnalyticAt ℝ
    (fun t => ((expUnit (w t) : UnitQuaternion) : ℍ[ℝ])) x := (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h

theorem analyticAt_expUnit_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → imaginaryQuaternions} {x : E} (h : AnalyticAt ℝ w x) :
    AnalyticAt ℝ (fun t => ((expUnit (w t) : UnitQuaternion) : ℍ[ℝ])) x :=
  analyticAt_coe_expUnit ((imaginaryQuaternions.subtypeL.analyticAt _).comp h)

theorem analyticAt_chartedField_of_not_tree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : E → F.GaugeField F.top} {x : E}
    (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → AnalyticAt ℝ (fun t => (w t y i : ℍ[ℝ])) x)
    (hV : ∀ y i, AnalyticAt ℝ (fun t => (V t y i : ℍ[ℝ])) x) :
    ∀ y i, AnalyticAt ℝ (fun t => (chartedField (w t) (V t) y i : ℍ[ℝ])) x := fun y i => by
  by_cases ht : IsAxialTreeBond (y, i)
  · simp only [chartedField, ht.1, ht, if_false, if_true]; exact analyticAt_const
  · have h := analyticAt_coe_expUnit (hw y i ht)
    by_cases hc : IsCrossingBond (y, i)
    · simp only [chartedField, hc, if_true, Submonoid.coe_mul]; exact h.mul (hV _ _)
    · simpa only [chartedField, hc, ht, if_false] using! h
theorem chartedField_eq_of_agree_off_tree (V : F.GaugeField F.top)
    {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (h : ∀ z i, ¬ IsAxialTreeBond ((z, i) : F.Site F.depth × Fin 4) → w z i = w' z i) :
    chartedField w V = chartedField w' V := funext fun x => funext fun i => by
  unfold chartedField; by_cases hc : IsCrossingBond ((x, i) : F.Site F.depth × Fin 4)
  · have : ¬ IsAxialTreeBond ((x, i) : F.Site F.depth × Fin 4) := fun ht => ht.1 hc
    simp only [if_pos hc, h x i this]
  · by_cases ht : IsAxialTreeBond ((x, i) : F.Site F.depth × Fin 4)
    · simp only [if_neg hc, if_pos ht]
    · simp only [if_neg hc, if_neg ht, h x i ht]
def IsMinimizingChart (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (ρ : ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : Prop := (∀ b, b ∉ chordBonds S → w b.1 b.2 = 0) ∧ (∀ b ∈
    chordBonds S, ‖w b.1 b.2‖ ≤ ρ) ∧ ∀ W', blockEnergy a S F.depth (chartedField w V) V ≤ blockEnergy a S F.depth W' V
open Classical in
def minimizingCoordinates (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (ρ : ℝ) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  if h : ∃ w, IsMinimizingChart a S V ρ w then h.choose else fun _ _ => 0
theorem IsMinimizingChart.norm_coordinate_le {a ρ : ℝ} {S : Finset F.Cell}
    {V : F.GaugeField F.top} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hw : IsMinimizingChart a S V ρ w) (hρ : 0 ≤ ρ) (b : F.Site F.depth × Fin 4) : ‖w b.1 b.2‖ ≤ ρ := by
  classical
  by_cases hb : b ∈ chordBonds S
  · exact hw.2.1 b hb
  · rwa [hw.1 b hb, norm_zero]

theorem minimizingCoordinates_norm_le {a ρ : ℝ} (hρ : 0 ≤ ρ) (S : Finset F.Cell)
    (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) : ‖minimizingCoordinates a S V ρ b.1 b.2‖ ≤ ρ := by
  classical
  unfold minimizingCoordinates; split_ifs with h
  · exact h.choose_spec.norm_coordinate_le hρ b
  · simpa only [norm_zero] using hρ

abbrev BlockFrame.FieldChain (F : BlockFrame) : Type := (j : ℕ) → F.GaugeField j
def chainAction (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) : ℝ :=
  wilsonAction S (X 0) + a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1), blockFit (X j) (X (j + 1)) c
def IsMinimalChain (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (X : F.FieldChain) : Prop :=
  X F.top = V ∧ ∀ X' : F.FieldChain, X' F.top = V → chainAction a S X ≤ chainAction a S X'
open Classical in
def cellShare (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (X : F.FieldChain) : ℝ :=
    ∑ p ∈ innerPlaquettes S 0, (∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0) *
        (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) +
      a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1),
        ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
          (if enclosingCell (c.1 + unitStep (j + 1) c.2) = Y then (1 / 2 : ℝ) else 0)) *
        blockFit (X j) (X (j + 1)) c
open Classical in
def minimalCellShare (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (V : F.GaugeField F.top) : ℝ :=
  if h : ∃ X, IsMinimalChain a S V X then cellShare a S Y h.choose else 0
def bondSpread {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (σ : Fin k → ℝ) : F.Site F.top → Fin 4 → imaginaryQuaternions :=
  fun y i => ∑ l, if c l = (y, i) then σ l • X l else 0
def rotatedField (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : F.GaugeField F.top :=
  fun y i => expUnit (v y i) * V y i
def mixedBondDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (G : F.GaugeField F.top → E)
    (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : E :=
  iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c X σ) V)) 0 (fun l => Pi.single l 1)
def IsBondAnalyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.top → E)
    (V : F.GaugeField F.top) : Prop := ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), AnalyticAt ℝ (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c X σ) V)) 0
def bondListDiameter {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) : ℕ :=
  Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => cellSupDist (c l).1 (c l').1
def bondListDistance {k : ℕ} (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) : ℕ :=
  Finset.univ.sup fun l : Fin k => cellSupDist Y (c l).1
def AreUnitVectors {k : ℕ} (X : Fin k → imaginaryQuaternions) : Prop := ∀ l, ‖X l‖ = 1
theorem norm_sum_matching_smul_le {k : ℕ} {β : Type*} [DecidableEq β]
    (c : Fin k → β) {X : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X) (ζ : Fin k → ℝ) (b : β) :
    ‖∑ l, if c l = b then ζ l • X l else 0‖ ≤ ∑ l, |ζ l| := by
  refine norm_sum_le_of_le _ fun l _ => ?_; split_ifs
  · rw [norm_smul, hX l, mul_one, Real.norm_eq_abs]
  · simp

theorem norm_sum_matching_smul_le_card {k : ℕ} {β : Type*} [DecidableEq β]
    (c : Fin k → β) {X : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X) (ζ : Fin k → ℝ) (b : β)
    {σ : ℝ} (hσ : ∀ l, |ζ l| ≤ σ) : ‖∑ l, if c l = b then ζ l • X l else 0‖ ≤ k * σ :=
  (norm_sum_matching_smul_le c hX ζ b).trans (by
    simpa using (Finset.sum_le_sum (fun l _ => hσ l) : ∑ l : Fin k, |ζ l| ≤ ∑ _l : Fin k, σ))
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockWeights
theorem natAbs_valMinAbs_intCast_le {m : ℕ} (A : ℤ) : ((A : ZMod m).valMinAbs).natAbs ≤ A.natAbs := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_of_eq (by simp [ZMod.valMinAbs]; rfl)
  · have : NeZero m := ⟨hm.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two m _ A (by simp) (ZMod.natAbs_valMinAbs_le _)
end YangMills.Construction.BlockWeights

namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def WithinRadius (r : ℕ) (h : Fin 4 → ℤ) : Prop := ∀ i, |h i| ≤ (r : ℤ)
theorem WithinRadius.sup_natAbs_le {r : ℕ} {o : Fin 4 → ℤ} (h : WithinRadius r o) : (Finset.univ.sup fun l => (o l).natAbs) ≤ r :=
  Finset.sup_le fun l _ => by
    have := abs_le.mp (h l); omega
def BondWithinRadius (r : ℕ) (b : (Fin 4 → ℤ) × Fin 4) : Prop :=
  WithinRadius r b.1 ∧ WithinRadius r (b.1 + Pi.single b.2 1)
def offsetBonds (Y : F.Cell) {k : ℕ} (h : Fin k → (Fin 4 → ℤ) × Fin 4) : Fin k → F.Site F.top × Fin 4 :=
  fun l => (Y + siteOfCoords F.top (h l).1, (h l).2)
def AgreeOnBall {F' : BlockFrame} (S : Finset F.Cell) (V : F.GaugeField F.top) (S' : Finset F'.Cell)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop :=
  (∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) ∧ (∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i) ∧
    (∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S')) ∧
    ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2
theorem AgreeOnBall.mono {F' : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {S' : Finset F'.Cell} {V' : F'.GaugeField F'.top}
    {Y : F.Cell} {Y' : F'.Cell} {r r' : ℕ} (hA : AgreeOnBall S V S' V' Y Y' r) (h : r' ≤ r) : AgreeOnBall S V S' V' Y Y' r' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA
  have hbox : ∀ u, WithinRadius r' u → WithinRadius r u := fun u hu i => (hu i).trans (by exact_mod_cast h)
  refine ⟨fun i => (h1 i).imp_right fun e => by omega, fun i => (h2 i).imp_right fun e => by omega,
    fun u hu => h3 u (hbox u hu), fun b hb => h4 b ⟨hbox _ hb.1, hbox _ hb.2⟩⟩
def HasColdMinimizer (a ρ N₀ s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∃ w, IsMinimizingChart a S V (min ρ (N₀ * s)) w ∧ IsCold S F.depth (s / 8) (chartedField w V) ∧ ∀ W',
    (∀ W'', blockEnergy a S F.depth W' V ≤ blockEnergy a S F.depth W'' V) → ∃ γ : F.Site F.depth → UnitQuaternion,
    (∀ z, γ (cellCentre F.depth z) = 1) ∧ AgreeOnBonds S F.depth W' (gaugeTransform γ (chartedField w V))
def HasCoerciveHessian (a κ ρ σ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∀ w dw : F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ b, b ∉ chordBonds S → w b.1 b.2 = 0) →
    (∀ b, b ∉ chordBonds S → dw b.1 b.2 = 0) → (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) →
    IsCold S F.depth σ (chartedField w V) → κ * ∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2 ≤
    deriv (deriv fun τ : ℝ => blockEnergy a S F.depth (chartedField (fun x i => w x i + τ • dw x i) V) V) 0
structure CubicSymmetry where
  perm : Equiv.Perm (Fin 4)
  sign : Fin 4 → ℤ
  shift : Fin 4 → ℤ
def CubicSymmetry.actSite (g : CubicSymmetry) (j : ℕ) (x : F.Site j) : F.Site j :=
  siteOfCoords j fun i => g.sign i * siteCoords x (g.perm i) + (F.blockSide : ℤ) ^ (F.top - j) * g.shift i
def CubicSymmetry.actStep (g : CubicSymmetry) (k : Fin 4) : PathStep :=
  (g.perm.symm k, decide (g.sign (g.perm.symm k) = 1))
def CubicSymmetry.TransportsField (g : CubicSymmetry) (V V' : F.GaugeField F.top) : Prop :=
  ∀ x k, linkValue V' (g.actSite F.top x) (g.actStep k) = V x k
def CubicSymmetry.IsSymmetry (g : CubicSymmetry) (G : BlockFrame) : Prop :=
  (∀ i, g.sign i = 1 ∨ g.sign i = -1) ∧ ∀ i j, G.extent i = G.extent j
def HasRegularCellShares (a δ s : ℝ) (N : ℕ → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  IsBondAnalyticAt (minimalAction a S F.top) V ∧ (∀ Y, IsBondAnalyticAt (minimalCellShare a S Y) V) ∧
    (∀ X, IsMinimalChain a S V X → ∀ Y, cellShare a S Y X = minimalCellShare a S Y V) ∧
    (∀ Y (γ : F.Cell → UnitQuaternion), minimalCellShare a S Y (gaugeTransform γ V) = minimalCellShare a S Y V) ∧
    (∀ (g : CubicSymmetry) (S' : Finset F.Cell) (V' : F.GaugeField F.top), g.IsSymmetry F →
      (∀ z, z ∈ S ↔ g.actSite F.top z ∈ S') → g.TransportsField V V' →
      ∀ Y, minimalCellShare a S' (g.actSite F.top Y) V' = minimalCellShare a S Y V) ∧
    (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 2 ≤ k → AreUnitVectors X →
      |mixedBondDerivative (minimalAction a S F.top) V c X| ≤ N k * Real.exp (-δ * bondListDiameter c)) ∧
    (∀ (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k →
      AreUnitVectors X →
      |mixedBondDerivative (minimalCellShare a S Y) V c X| ≤ N k * Real.exp (-δ * bondListDistance Y c)) ∧
    (∀ Y, 0 ≤ minimalCellShare a S Y V ∧ minimalCellShare a S Y V ≤ N 0 * s ^ 2) ∧
    ∀ (Y : F.Cell) (c : Fin 1 → F.Site F.top × Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X →
      |mixedBondDerivative (minimalCellShare a S Y) V c X| ≤ N 1 * s * Real.exp (-δ * bondListDistance Y c)
def derivativeScale (s : ℝ) (k : ℕ) : ℝ := if k = 0 then s ^ 2 else if k = 1 then s else 1
def HasComparableCellShares (a δ s : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (S : Finset F.Cell)
    (V : F.GaugeField F.top) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell)
    (r : ℕ) : Prop :=
  ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    |mixedBondDerivative (minimalCellShare a S Y) V (offsetBonds Y h) X -
        mixedBondDerivative (minimalCellShare a S' Y') V' (offsetBonds Y' h) X| ≤
      derivativeScale s k * N k * Real.exp (-δ * r)
def minimizingBondCoordinate (a ρ : ℝ) (S : Finset F.Cell) (b : F.Site F.depth × Fin 4)
    (V : F.GaugeField F.top) : imaginaryQuaternions := minimizingCoordinates a S V ρ b.1 b.2
def HasRegularCoordinates (a δ ρ : ℝ) (N : ℕ → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∀ b ∈ chordBonds S, IsBondAnalyticAt (minimizingBondCoordinate a ρ S b) V ∧ ∀ (k : ℕ) (c : Fin k →
    F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖mixedBondDerivative
    (minimizingBondCoordinate a ρ S b) V c X‖ ≤ N k * Real.exp (-δ * bondListDistance (enclosingCell b.1) c)
def fineBondAt (Y : F.Cell) (h o : Fin 4 → ℤ) (i : Fin 4) : F.Site F.depth × Fin 4 :=
  (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o, i)
def HasComparableCoordinates (a δ ρ s : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (S : Finset F.Cell)
    (V : F.GaugeField F.top) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell)
    (r : ℕ) : Prop :=
  ∀ (h o : Fin 4 → ℤ) (i : Fin 4), o ∈ centredCube F.blockSide → fineBondAt Y h o i ∈ chordBonds S →
    WithinRadius r h → cellSupDist Y (enclosingCell ((fineBondAt Y h o i).1 + unitStep F.depth i)) ≤ r →
    ‖(minimizingBondCoordinate a ρ S (fineBondAt Y h o i) V : ℍ[ℝ]) -
        minimizingBondCoordinate a ρ S' (fineBondAt Y' h o i) V'‖ ≤
      N 0 * s * Real.exp (-δ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))) ∧
    ∀ (k : ℕ) (h' : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k →
      (∀ l, BondWithinRadius r (h' l)) → AreUnitVectors X →
      ‖((mixedBondDerivative (minimizingBondCoordinate a ρ S (fineBondAt Y h o i)) V (offsetBonds Y h') X :
            imaginaryQuaternions) : ℍ[ℝ]) -
          ((mixedBondDerivative (minimizingBondCoordinate a ρ S' (fineBondAt Y' h o i)) V'
            (offsetBonds Y' h') X : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        N k * Real.exp (-δ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1)))
def flatTopField : F.GaugeField F.top := fun _ _ => 1
end YangMills.Construction.BlockAverages
