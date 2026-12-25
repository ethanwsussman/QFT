import Solution.Minimizers.Defects.AShellIsFilled  set_option autoImplicit false
noncomputable section  open scoped Quaternion  namespace YangMills.Construction.BlockAverages  variable {F : BlockFrame}
def IsAdmissibleAmbient (F : BlockFrame) : Prop := (∀ i, F.extent i = 0) ∨ ∀ i, 64 ≤ F.extent i
def IsOrthantRegular (S : Finset F.Cell) (m : ℕ) : Prop := ∀ z : F.Cell, ∃ signs : Fin 4 → ℤ, (∀ i, signs i = 1 ∨ signs i = -1) ∧ ∀ q ∈ S, cellSupDist q z ≤ m → ∀ h : Fin 4 → ℤ, (∀ i, 0 ≤ signs i * h i) → (∀ i, |h i| ≤ (m : ℤ)) → q + siteOfCoords F.top h ∈ S
def plaquetteDefect {j : ℕ} (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : ℝ := ‖((plaquetteHolonomy X p : UnitQuaternion) : ℍ[ℝ]) - 1‖
def IsCold (S : Finset F.Cell) (j : ℕ) (s : ℝ) (X : F.GaugeField j) : Prop := ∀ p ∈ innerPlaquettes S j, plaquetteDefect X p < s
def AgreeOnBonds (S : Finset F.Cell) (j : ℕ) (X X' : F.GaugeField j) : Prop := ∀ b ∈ innerBonds S j, X b.1 b.2 = X' b.1 b.2
def gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) : F.GaugeField j := fun x i => γ x * X x i * (γ (x + unitStep j i))⁻¹
def cellOffset (x : F.Site F.depth) : Fin 4 → ℤ := fun i => ((x - cellCentre F.depth (enclosingCell x)) i).valMinAbs
def IsCrossingBond (b : F.Site F.depth × Fin 4) : Prop := enclosingCell (b.1 + unitStep F.depth b.2) ≠ enclosingCell b.1
def IsAxialTreeBond (b : F.Site F.depth × Fin 4) : Prop := ¬ IsCrossingBond b ∧ ∀ l, b.2 < l → cellOffset b.1 l = 0
open Classical in
def chordBonds (S : Finset F.Cell) : Finset (F.Site F.depth × Fin 4) := (innerBonds S F.depth).filter fun b => ¬ IsAxialTreeBond b
open Classical in
def chartedField (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : F.GaugeField F.depth := fun x i => if IsCrossingBond (x, i) then expUnit (w x i) * V (enclosingCell x) i
    else if IsAxialTreeBond (x, i) then 1 else expUnit (w x i)
theorem analyticAt_coe_expUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → imaginaryQuaternions} {x : E} (h : AnalyticAt ℝ (fun t => (w t : ℍ[ℝ])) x) : AnalyticAt ℝ (fun t => ((expUnit (w t) : UnitQuaternion) : ℍ[ℝ])) x := (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h
theorem analyticAt_expUnit_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → imaginaryQuaternions} {x : E} (h : AnalyticAt ℝ w x) : AnalyticAt ℝ (fun t => ((expUnit (w t) : UnitQuaternion) : ℍ[ℝ])) x := analyticAt_coe_expUnit ((imaginaryQuaternions.subtypeL.analyticAt _).comp h)
theorem analyticAt_chartedField_of_not_tree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : E → F.GaugeField F.top} {x : E} (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → AnalyticAt ℝ (fun t => (w t y i : ℍ[ℝ])) x) (hV : ∀ y i, AnalyticAt ℝ (fun t => (V t y i : ℍ[ℝ])) x) : ∀ y i, AnalyticAt ℝ (fun t => (chartedField (w t) (V t) y i : ℍ[ℝ])) x := fun y i => by
  open Classical in refine if ht : IsAxialTreeBond (y, i) then (by simp only [chartedField, ht.1, ht, if_false, if_true]; exact analyticAt_const) else ?_
  · have h := analyticAt_coe_expUnit (hw y i ht)
    open Classical in exact if hc : IsCrossingBond (y, i) then (by simp only [chartedField, hc, if_true, Submonoid.coe_mul]; exact h.mul (hV _ _)) else (by simpa only [chartedField, hc, ht, if_false] using! h)
theorem chartedField_eq_of_agree_off_tree (V : F.GaugeField F.top) {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions} (h : ∀ z i, ¬ IsAxialTreeBond ((z, i) : F.Site F.depth × Fin 4) → w z i = w' z i) : chartedField w V = chartedField w' V := funext fun x => funext fun i => by
  unfold chartedField; by_cases hc : IsCrossingBond ((x, i) : F.Site F.depth × Fin 4)
  · have : ¬ IsAxialTreeBond ((x, i) : F.Site F.depth × Fin 4) := fun ht => ht.1 hc; simp only [if_pos hc, h x i this]
  · by_cases ht : IsAxialTreeBond ((x, i) : F.Site F.depth × Fin 4)
    · { simp only [if_neg hc, if_pos ht] }; · { simp only [if_neg hc, if_neg ht, h x i ht] }
def IsMinimizingChart (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (ρ : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : Prop := (∀ b, b ∉ chordBonds S → w b.1 b.2 = 0) ∧ (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) ∧ ∀ W', blockEnergy a S F.depth (chartedField w V) V ≤ blockEnergy a S F.depth W' V
open Classical in
def minimizingCoordinates (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (ρ : ℝ) : F.Site F.depth → Fin 4 → imaginaryQuaternions := if h : ∃ w, IsMinimizingChart a S V ρ w then h.choose else fun _ _ => 0
theorem IsMinimizingChart.norm_coordinate_le {a ρ : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} (hw : IsMinimizingChart a S V ρ w) (hρ : 0 ≤ ρ) (b : F.Site F.depth × Fin 4) : ‖w b.1 b.2‖ ≤ ρ := by classical open Classical in exact if hb : b ∈ chordBonds S then hw.2.1 b hb else (by rwa [hw.1 b hb, norm_zero])
theorem minimizingCoordinates_norm_le {a ρ : ℝ} (hρ : 0 ≤ ρ) (S : Finset F.Cell) (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) : ‖minimizingCoordinates a S V ρ b.1 b.2‖ ≤ ρ := by classical unfold minimizingCoordinates; split_ifs with h; · { exact h.choose_spec.norm_coordinate_le hρ b }; · { simpa only [norm_zero] using hρ }
abbrev BlockFrame.FieldChain (F : BlockFrame) : Type := (j : ℕ) → F.GaugeField j
def chainAction (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) : ℝ := wilsonAction S (X 0) + a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1), blockFit (X j) (X (j + 1)) c
def IsMinimalChain (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (X : F.FieldChain) : Prop := X F.top = V ∧ ∀ X' : F.FieldChain, X' F.top = V → chainAction a S X ≤ chainAction a S X'
open Classical in
def cellShare (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (X : F.FieldChain) : ℝ := ∑ p ∈ innerPlaquettes S 0, (∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0) * (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) + a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1), ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) + (if enclosingCell (c.1 + unitStep (j + 1) c.2) = Y then (1 / 2 : ℝ) else 0)) * blockFit (X j) (X (j + 1)) c
open Classical in
def minimalCellShare (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (V : F.GaugeField F.top) : ℝ := if h : ∃ X, IsMinimalChain a S V X then cellShare a S Y h.choose else 0
def bondSpread {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ) : F.Site F.top → Fin 4 → imaginaryQuaternions := fun y i => ∑ l, if c l = (y, i) then σ l • X l else 0
def rotatedField (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : F.GaugeField F.top := fun y i => expUnit (v y i) * V y i
def mixedBondDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (G : F.GaugeField F.top → E) (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : E := iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c X σ) V)) 0 (fun l => Pi.single l 1)
def IsBondAnalyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.top → E) (V : F.GaugeField F.top) : Prop := ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), AnalyticAt ℝ (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c X σ) V)) 0
def bondListDiameter {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) : ℕ := Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => cellSupDist (c l).1 (c l').1
def bondListDistance {k : ℕ} (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) : ℕ := Finset.univ.sup fun l : Fin k => cellSupDist Y (c l).1
def AreUnitVectors {k : ℕ} (X : Fin k → imaginaryQuaternions) : Prop := ∀ l, ‖X l‖ = 1
theorem norm_sum_matching_smul_le {k : ℕ} {β : Type*} [DecidableEq β] (c : Fin k → β) {X : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X) (ζ : Fin k → ℝ) (b : β) : ‖∑ l, if c l = b then ζ l • X l else 0‖ ≤ ∑ l, |ζ l| := by refine norm_sum_le_of_le _ fun l _ => ?_; split_ifs; · { rw [norm_smul, hX l, mul_one, Real.norm_eq_abs] }; · { simp }
theorem norm_sum_matching_smul_le_card {k : ℕ} {β : Type*} [DecidableEq β] (c : Fin k → β) {X : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X) (ζ : Fin k → ℝ) (b : β) {σ : ℝ} (hσ : ∀ l, |ζ l| ≤ σ) : ‖∑ l, if c l = b then ζ l • X l else 0‖ ≤ k * σ :=
  (norm_sum_matching_smul_le c hX ζ b).trans (by simpa using (Finset.sum_le_sum (fun l _ => hσ l) : ∑ l : Fin k, |ζ l| ≤ ∑ _l : Fin k, σ))
end YangMills.Construction.BlockAverages  namespace YangMills.Construction.BlockWeights
theorem natAbs_valMinAbs_intCast_le {m : ℕ} (A : ℤ) : ((A : ZMod m).valMinAbs).natAbs ≤ A.natAbs := by rcases Nat.eq_zero_or_pos m with rfl | hm; · { exact le_of_eq (by simp [ZMod.valMinAbs]; rfl) }; · { have : NeZero m := ⟨hm.ne'⟩; exact ZMod.natAbs_min_of_le_div_two m _ A (by simp) (ZMod.natAbs_valMinAbs_le _) }
end YangMills.Construction.BlockWeights  namespace YangMills.Construction.BlockAverages  variable {F : BlockFrame}
def WithinRadius (r : ℕ) (h : Fin 4 → ℤ) : Prop := ∀ i, |h i| ≤ (r : ℤ)
theorem WithinRadius.sup_natAbs_le {r : ℕ} {o : Fin 4 → ℤ} (h : WithinRadius r o) : (Finset.univ.sup fun l => (o l).natAbs) ≤ r := Finset.sup_le fun l _ => by have := abs_le.mp (h l); omega
def BondWithinRadius (r : ℕ) (b : (Fin 4 → ℤ) × Fin 4) : Prop := WithinRadius r b.1 ∧ WithinRadius r (b.1 + Pi.single b.2 1)
def offsetBonds (Y : F.Cell) {k : ℕ} (h : Fin k → (Fin 4 → ℤ) × Fin 4) : Fin k → F.Site F.top × Fin 4 := fun l => (Y + siteOfCoords F.top (h l).1, (h l).2)
def AgreeOnBall {F' : BlockFrame} (S : Finset F.Cell) (V : F.GaugeField F.top) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop := (∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) ∧ (∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i) ∧ (∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S')) ∧ ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2
def HasColdMinimizer (a ρ N₀ s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop := ∃ w, IsMinimizingChart a S V (min ρ (N₀ * s)) w ∧ IsCold S F.depth (s / 8) (chartedField w V) ∧ ∀ W', (∀ W'', blockEnergy a S F.depth W' V ≤ blockEnergy a S F.depth W'' V) → ∃ γ : F.Site F.depth → UnitQuaternion, (∀ z, γ (cellCentre F.depth z) = 1) ∧ AgreeOnBonds S F.depth W' (gaugeTransform γ (chartedField w V))
def HasCoerciveHessian (a κ ρ σ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop := ∀ w dw : F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ b, b ∉ chordBonds S → w b.1 b.2 = 0) → (∀ b, b ∉ chordBonds S → dw b.1 b.2 = 0) → (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) → IsCold S F.depth σ (chartedField w V) → κ * ∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2 ≤ deriv (deriv fun τ : ℝ => blockEnergy a S F.depth (chartedField (fun x i => w x i + τ • dw x i) V) V) 0
structure CubicSymmetry where
  perm : Equiv.Perm (Fin 4)
  sign : Fin 4 → ℤ
  shift : Fin 4 → ℤ
def CubicSymmetry.actSite (g : CubicSymmetry) (j : ℕ) (x : F.Site j) : F.Site j := siteOfCoords j fun i => g.sign i * siteCoords x (g.perm i) + (F.blockSide : ℤ) ^ (F.top - j) * g.shift i
def CubicSymmetry.actStep (g : CubicSymmetry) (k : Fin 4) : PathStep := (g.perm.symm k, decide (g.sign (g.perm.symm k) = 1))
def CubicSymmetry.TransportsField (g : CubicSymmetry) (V V' : F.GaugeField F.top) : Prop := ∀ x k, linkValue V' (g.actSite F.top x) (g.actStep k) = V x k
def CubicSymmetry.IsSymmetry (g : CubicSymmetry) (G : BlockFrame) : Prop := (∀ i, g.sign i = 1 ∨ g.sign i = -1) ∧ ∀ i j, G.extent i = G.extent j
def HasRegularCellShares (a δ s : ℝ) (N : ℕ → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop := IsBondAnalyticAt (minimalAction a S F.top) V ∧ (∀ Y, IsBondAnalyticAt (minimalCellShare a S Y) V) ∧ (∀ X, IsMinimalChain a S V X → ∀ Y, cellShare a S Y X = minimalCellShare a S Y V) ∧ (∀ Y (γ : F.Cell → UnitQuaternion), minimalCellShare a S Y (gaugeTransform γ V) = minimalCellShare a S Y V) ∧ (∀ (g : CubicSymmetry) (S' : Finset F.Cell) (V' : F.GaugeField F.top), g.IsSymmetry F → (∀ z, z ∈ S ↔ g.actSite F.top z ∈ S') → g.TransportsField V V' → ∀ Y, minimalCellShare a S' (g.actSite F.top Y) V' = minimalCellShare a S Y V) ∧ (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 2 ≤ k → AreUnitVectors X →
      |mixedBondDerivative (minimalAction a S F.top) V c X| ≤ N k * Real.exp (-δ * bondListDiameter c)) ∧
    (∀ (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X →
      |mixedBondDerivative (minimalCellShare a S Y) V c X| ≤ N k * Real.exp (-δ * bondListDistance Y c)) ∧
    (∀ Y, 0 ≤ minimalCellShare a S Y V ∧ minimalCellShare a S Y V ≤ N 0 * s ^ 2) ∧ ∀ (Y : F.Cell) (c : Fin 1 → F.Site F.top × Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X → |mixedBondDerivative (minimalCellShare a S Y) V c X| ≤ N 1 * s * Real.exp (-δ * bondListDistance Y c)
def derivativeScale (s : ℝ) (k : ℕ) : ℝ := if k = 0 then s ^ 2 else if k = 1 then s else 1
def HasComparableCellShares (a δ s : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (S : Finset F.Cell) (V : F.GaugeField F.top) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop := ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X → |mixedBondDerivative (minimalCellShare a S Y) V (offsetBonds Y h) X - mixedBondDerivative (minimalCellShare a S' Y') V' (offsetBonds Y' h) X| ≤ derivativeScale s k * N k * Real.exp (-δ * r)
def minimizingBondCoordinate (a ρ : ℝ) (S : Finset F.Cell) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions := minimizingCoordinates a S V ρ b.1 b.2
def HasRegularCoordinates (a δ ρ : ℝ) (N : ℕ → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop := ∀ b ∈ chordBonds S, IsBondAnalyticAt (minimizingBondCoordinate a ρ S b) V ∧ ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖mixedBondDerivative (minimizingBondCoordinate a ρ S b) V c X‖ ≤ N k * Real.exp (-δ * bondListDistance (enclosingCell b.1) c)
def fineBondAt (Y : F.Cell) (h o : Fin 4 → ℤ) (i : Fin 4) : F.Site F.depth × Fin 4 := (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o, i)
def HasComparableCoordinates (a δ ρ s : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (S : Finset F.Cell) (V : F.GaugeField F.top) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop := ∀ (h o : Fin 4 → ℤ) (i : Fin 4), o ∈ centredCube F.blockSide → fineBondAt Y h o i ∈ chordBonds S → WithinRadius r h → cellSupDist Y (enclosingCell ((fineBondAt Y h o i).1 + unitStep F.depth i)) ≤ r → ‖(minimizingBondCoordinate a ρ S (fineBondAt Y h o i) V : ℍ[ℝ]) - minimizingBondCoordinate a ρ S' (fineBondAt Y' h o i) V'‖ ≤ N 0 * s * Real.exp (-δ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))) ∧ ∀ (k : ℕ) (h' : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → (∀ l, BondWithinRadius r (h' l)) → AreUnitVectors X → ‖((mixedBondDerivative (minimizingBondCoordinate a ρ S (fineBondAt Y h o i)) V (offsetBonds Y h') X : imaginaryQuaternions) : ℍ[ℝ]) - ((mixedBondDerivative (minimizingBondCoordinate a ρ S' (fineBondAt Y' h o i)) V' (offsetBonds Y' h') X : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ N k * Real.exp (-δ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1)))
def flatTopField : F.GaugeField F.top := fun _ _ => 1
end YangMills.Construction.BlockAverages  end  namespace YangMills.Construction.BlockAverages
noncomputable def torusDecayFactor (L : ℕ) (δ x : ℝ) : ℝ := max 1 ((x / (L : ℝ) ^ (1 / 640 : ℝ)) ^ 16000) * Real.exp (δ * x)
theorem torusDecayFactor_positive (L : ℕ) (δ x : ℝ) : 0 < torusDecayFactor L δ x :=
  by
    unfold torusDecayFactor
    generalize (16000 : ℕ) = n; exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.exp_pos _)
theorem one_le_torusDecayFactor_of_nonneg (L : ℕ) {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) : 1 ≤ torusDecayFactor L δ x := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (mul_nonneg hδ hx))
def IsLargeCubicTorus (F : BlockFrame) : Prop := ∃ n : ℕ, 64 ≤ n ∧ ∀ i, F.extent i = n
end YangMills.Construction.BlockAverages  noncomputable section  namespace YangMills.Construction  open BlockAverages  namespace ColdStepAtMirrorFrames  variable {F : BlockFrame}
open Classical in
def finiteCells (F : BlockFrame) : Finset F.Cell := if _h : Finite F.Cell then @Finset.univ _ (Fintype.ofFinite _) else ∅
theorem mem_finiteCells_of_pos_extent (hExtent : ∀ i, 0 < F.extent i) (z : F.Cell) : z ∈ finiteCells F := by haveI h := F.finite_cell_of_extent_ne_zero fun i => (hExtent i).ne'; rw [finiteCells, dif_pos h]; exact @Finset.mem_univ _ (Fintype.ofFinite _) z
abbrev FrameChordBond (F : BlockFrame) : Type := ↥(chordBonds (finiteCells F))
def reflectCoord (m : ℕ) (c : ℤ) : ℤ := if |c| ≤ (m : ℤ) then c else if 0 < c then 2 * (m : ℤ) - c else -(2 * (m : ℤ)) - c
def reflectedFrame (F : BlockFrame) (m : ℕ) : BlockFrame := ⟨F.blockSide, F.depth, fun _ => 4 * m⟩
def reflectedField (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) : (reflectedFrame F m).GaugeField (reflectedFrame F m).top := fun z i => let c : Fin 4 → ℤ := fun l => (z l).valMinAbs; let e : Fin 4 → ℤ := fun l => reflectCoord m (c l); let e' : Fin 4 → ℤ := fun l => reflectCoord m (c l + (Pi.single i 1 : Fin 4 → ℤ) l)
    if e' i = e i + 1 then V (y + siteOfCoords F.top e) i else (V (y + siteOfCoords F.top e') i)⁻¹
def reflectedBond (m : ℕ) (b : F.Site F.depth × Fin 4) : (reflectedFrame F m).Site (reflectedFrame F m).depth × Fin 4 := (siteOfCoords (reflectedFrame F m).depth (cellOffset b.1), b.2)
def reflectedBondCoord (a ρ : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions := minimizingBondCoordinate a ρ (finiteCells (reflectedFrame F m)) (reflectedBond m b) (reflectedField m (enclosingCell b.1) V)
open Classical in
def bondFrameCoord (a ρ : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions := if ∀ i, 4 * m + 5 < F.extent i then reflectedBondCoord a ρ m b V
  else minimizingBondCoordinate a ρ (finiteCells F) b V
end ColdStepAtMirrorFrames  end YangMills.Construction  section  open scoped Quaternion Topology  open YangMills.Construction.BlockAverages  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {F : BlockFrame}
def siteSupDist {j : ℕ} (y z : F.Site j) : ℕ := Finset.univ.sup fun i => ((y i - z i).valMinAbs).natAbs
theorem siteSupDist_add_coords_le {j : ℕ} (y : F.Site j) (u : Fin 4 → ℤ) {r : ℕ} (hu : WithinRadius r u) : siteSupDist (y + siteOfCoords j u) y ≤ r := Finset.sup_le fun i _ => by have hi := hu i; rw [Int.abs_eq_natAbs] at hi; simpa only [Pi.add_apply, add_sub_cancel_left, siteOfCoords] using (BlockWeights.natAbs_valMinAbs_intCast_le (m := F.period j i) (u i)).trans (by exact_mod_cast hi : (u i).natAbs ≤ r)
def bondSpan {j k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4) : ℕ := max (Finset.univ.sup fun l : Fin k => siteSupDist y (c l).1) (Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => siteSupDist (c l).1 (c l').1)
theorem bondSpan_le_twice_of_radius {j k R : ℕ} {y : F.Site j} {c : Fin k → F.Site j × Fin 4} (hsym : ∀ u v : F.Site j, siteSupDist u v = siteSupDist v u) (htri : ∀ u v w : F.Site j, siteSupDist u w ≤ siteSupDist u v + siteSupDist v w) (h : ∀ l, siteSupDist y (c l).1 ≤ R) : bondSpan y c ≤ 2 * R := by refine max_le (Finset.sup_le fun l _ => (h l).trans (by omega)) (Finset.sup_le fun i _ => Finset.sup_le fun l _ => ?_); have hdist := htri (c i).1 y (c l).1; rw [hsym (c i).1 y] at hdist; simpa only [two_mul] using hdist.trans (add_le_add (h i) (h l))
def bondSpread {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) : F.Site j → Fin 4 → imaginaryQuaternions := fun y i => ∑ l, if c l = (y, i) then τ l • X l else 0
def leftTranslate {j : ℕ} (v : F.Site j → Fin 4 → imaginaryQuaternions) (W : F.GaugeField j) : F.GaugeField j := fun y i => expUnit (v y i) * W y i
namespace FrameCurves
def bondSpreadCLM {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (y : F.Site j) (i : Fin 4) : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions := ∑ l, (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (if c l = (y, i) then X l else 0)
theorem bondSpreadCLM_apply {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (y : F.Site j) (i : Fin 4) (τ : Fin k → ℝ) : bondSpreadCLM c X y i τ = bondSpread c X τ y i := by simp only [bondSpreadCLM, bondSpread, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]; exact Finset.sum_congr rfl fun l _ => (by split_ifs <;> simp)
theorem analyticAt_bondSpread {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (y : F.Site F.top) (i : Fin 4) : AnalyticAt ℝ (fun τ : Fin k → ℝ => bondSpread c X τ y i) 0 := by simpa only [← bondSpreadCLM_apply] using (bondSpreadCLM c X y i).analyticAt 0
end FrameCurves
theorem leftTranslate_bondSpread_add {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (v : Fin k → ℝ) (s t : ℝ) (W : F.GaugeField j) : leftTranslate (bondSpread c X ((s + t) • v)) W = leftTranslate (bondSpread c X (s • v)) (leftTranslate (bondSpread c X (t • v)) W) := by exact funext fun y => funext fun i => by simp only [leftTranslate, ← FrameCurves.bondSpreadCLM_apply, map_smul]; rw [expUnit_line_add, mul_assoc]
theorem leftTranslate_bondSpread_at_zero {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (W : F.GaugeField j) : leftTranslate (bondSpread c X 0) W = W := by funext y i; simp [leftTranslate, bondSpread, expUnit_at_zero]
def bondDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ} (G : F.GaugeField j → E) (W : F.GaugeField j) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) : E := iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0 (fun l => Pi.single l 1)
theorem iteratedFDeriv_sub_const_eq_of_ne_zero {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} (hk : k ≠ 0) (f : E → G) (a : G) : iteratedFDeriv ℝ k (fun x => f x - a) = iteratedFDeriv ℝ k f := iteratedFDeriv_sub_const (f := f) (Nat.one_le_iff_ne_zero.mpr hk) a
def uniformField (F : BlockFrame) (j : ℕ) : F.GaugeField j := fun _ _ => 1
def IsSmallCurvature {j : ℕ} (s : ℝ) (X : F.GaugeField j) : Prop := ∀ p : F.Site j × Fin 4 × Fin 4, p.2.1 < p.2.2 → plaquetteDefect X p < s
theorem eventually_isSmallCurvature_of_continuous_links {A : Type*} [TopologicalSpace A] {j : ℕ} [Finite (F.Site j)] (W : A → F.GaugeField j) (hW : ∀ y i, Continuous fun a => W a y i) {a₀ : A} {s : ℝ} (hsmall : IsSmallCurvature s (W a₀)) : ∀ᶠ a in 𝓝 a₀, IsSmallCurvature s (W a) := by unfold IsSmallCurvature; exact Filter.eventually_all.mpr fun p => Filter.eventually_imp_distrib_left.mpr fun hp => ((show Continuous fun t => plaquetteDefect (W t) p from ((continuous_subtype_val.comp (BlockAverages.pathHolonomy_continuous_of_links W hW _ _)).sub continuous_const).norm).continuousAt.eventually_lt continuousAt_const (hsmall p hp))
theorem eventually_isSmallCurvature_of_bondSpread {j k : ℕ} [Finite (F.Site j)] {s : ℝ} {W : F.GaugeField j} (hW : IsSmallCurvature s W) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) : ∀ᶠ τ : Fin k → ℝ in 𝓝 0, IsSmallCurvature s (leftTranslate (bondSpread c X τ) W) := by refine eventually_isSmallCurvature_of_continuous_links (fun τ => leftTranslate (bondSpread c X τ) W) (fun y i => ?_) (by simpa only [leftTranslate_bondSpread_at_zero] using hW); exact (TorusFields.continuous_expUnit.comp (by simpa only [← FrameCurves.bondSpreadCLM_apply] using (FrameCurves.bondSpreadCLM c X y i).continuous)).mul continuous_const
theorem uniformField_zero_defect {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (uniformField F j) p = 0 := by simp [plaquetteDefect, plaquetteHolonomy, pathHolonomy, linkValue, uniformField]
theorem uniformField_small {j : ℕ} {s : ℝ} (hs : 0 < s) : IsSmallCurvature s (uniformField F j) := fun p _ => (uniformField_zero_defect p).symm ▸ hs
def translateField {j : ℕ} (h : F.Site j) (X : F.GaugeField j) : F.GaugeField j := fun y i => X (y - h) i
def bondsAt {j k : ℕ} (y : F.Site j) (h : Fin k → (Fin 4 → ℤ) × Fin 4) : Fin k → F.Site j × Fin 4 := fun l => (y + siteOfCoords j (h l).1, (h l).2)
def cubicTorusFrame (L t n : ℕ) : BlockFrame := ⟨L, t, fun _ => n⟩
def AgreeOnBox {F' : BlockFrame} (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth) (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ) : Prop := (∀ i, 2 * r + 2 < F.period F.depth i) ∧ (∀ i, 2 * r + 2 < F'.period F'.depth i) ∧ ∀ b, BondWithinRadius r b → W (y + siteOfCoords F.depth b.1) b.2 = W' (y' + siteOfCoords F'.depth b.1) b.2
abbrev LocalFamily : Type := (F : BlockFrame) → F.Site F.depth → F.GaugeField F.depth → ℝ
def hessianAtTrivial (f : LocalFamily) (L t n : ℕ) (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : ℝ := bondDeriv (f (cubicTorusFrame L t n) 0) (uniformField _ _) (bondsAt 0 ![b, b']) ![X, X']
end YangMills.Construction.ColdStepAtMirrorFrames  end  section  open scoped Quaternion  namespace YangMills.Construction.LumpContours  open BlockAverages  variable {F : BlockFrame}
def sitesBelow (i : ℕ) {j : ℕ} (x : F.Site j) : Finset (F.Site i) := (centredCube (F.blockSide ^ (j - i))).image fun h => siteOfCoords i fun k => (F.blockSide : ℤ) ^ (j - i) * siteCoords x k + h k
def cutBelow (i : ℕ) {j : ℕ} (X : Finset (F.Site j)) : Finset (F.Site i) := X.biUnion (sitesBelow i)
def cutBonds {j : ℕ} (X : Finset (F.Site j)) : Finset (F.Site j × Fin 4) := (X ×ˢ Finset.univ).filter fun b => b.1 + unitStep j b.2 ∈ X
def cutPlaquettes {j : ℕ} (X : Finset (F.Site j)) : Finset (F.Site j × Fin 4 × Fin 4) := (X ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p => p.2.1 < p.2.2 ∧ plaquetteCorners p ⊆ X
def plaquetteEnergy (U : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) : ℝ := 1 - ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]).re
def cutChainEnergy (a : ℝ) (j : ℕ) (X : Finset (F.Site j)) (U : F.FieldChain) : ℝ := ∑ p ∈ cutPlaquettes (cutBelow 0 X), plaquetteEnergy (U 0) p + a * ∑ i ∈ Finset.range j, ∑ c ∈ cutBonds (cutBelow (i + 1) X), blockFit (U i) (U (i + 1)) c
def cutEffectiveAction (a : ℝ) (j : ℕ) (X : Finset (F.Site j)) (V : F.GaugeField j) : ℝ := ⨅ U : {U : F.FieldChain // U j = V}, cutChainEnergy a j X U.1
def plainBlockEnergy (a : ℝ) (X : Finset F.Cell) (W : F.GaugeField F.depth) (V : F.GaugeField F.top) : ℝ := cutEffectiveAction a F.depth (cutBelow F.depth X) W + a * ∑ c ∈ cutBonds X, blockFit W V c
def supDist {j : ℕ} (x y : F.Site j) : ℕ := Finset.univ.sup fun i => ((x i - y i).valMinAbs).natAbs
namespace FrameDistance
theorem supDist_le_iff {j : ℕ} (x y : F.Site j) (m : ℕ) : supDist x y ≤ m ↔ ∀ i, ((x i - y i).valMinAbs).natAbs ≤ m := by unfold supDist; exact Finset.sup_le_iff.trans (by simp)
theorem supDist_comm {j : ℕ} (x y : F.Site j) : supDist x y = supDist y x := by unfold supDist; congr 1; funext i; rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
theorem natAbs_valMinAbs_sub_le_supDist {j : ℕ} (x y : F.Site j) (i : Fin 4) : ((x i - y i).valMinAbs).natAbs ≤ supDist x y := (supDist_le_iff x y _).1 le_rfl i
theorem supDist_triangle {j : ℕ} (x y z : F.Site j) : supDist x z ≤ supDist x y + supDist y z := by rw [supDist_le_iff]; intro i; rw [(show x i - z i = (x i - y i) + (y i - z i) from by ring)]; exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (natAbs_valMinAbs_sub_le_supDist x y i) (natAbs_valMinAbs_sub_le_supDist y z i)))
end FrameDistance
def AreWithin {j : ℕ} (r : ℕ) (X Y : Finset (F.Site j)) : Prop := ∃ x ∈ X, ∃ y ∈ Y, supDist x y ≤ r
def boxSites (j : ℕ) (lo hi : Fin 4 → ℤ) : Finset (F.Site j) := (Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)).image (siteOfCoords j)
def thicken {j : ℕ} (m : ℕ) (X : Finset (F.Site j)) : Finset (F.Site j) := X.biUnion fun x => (centredCube (2 * m + 1)).image fun h => x + siteOfCoords j h
def lumpRange : ℕ := 2 ^ 12
def lumpNeighbourhood {j : ℕ} (l : Finset (F.Site j)) : Finset (F.Site j) := thicken lumpRange l
def lumpsNeighbourhood {j : ℕ} (H : Finset (Finset (F.Site j))) : Finset (F.Site j) := H.biUnion lumpNeighbourhood
structure LumpGrid (L : ℕ) where
  lower : ℤ → ℤ
  upper : ℤ → ℤ
  mem_interval : ∀ o, |o| ≤ ((L : ℤ) - 1) / 2 → -(((L : ℤ) - 1) / 2) ≤ lower o ∧ lower o ≤ o ∧ o ≤ upper o ∧ upper o ≤ ((L : ℤ) - 1) / 2
  interval_eq : ∀ o o', |o| ≤ ((L : ℤ) - 1) / 2 → lower o ≤ o' → o' ≤ upper o → lower o' = lower o ∧ upper o' = upper o
  interval_length : ∀ o, |o| ≤ ((L : ℤ) - 1) / 2 → 2 ^ 14 ≤ upper o - lower o + 1 ∧ upper o - lower o + 1 < 2 ^ 15
  lower_neg : ∀ o, |o| ≤ ((L : ℤ) - 1) / 2 → lower (-o) = - upper o
def offsetFromCentre (L : ℕ) (c : ℤ) : ℤ := (c + ((L : ℤ) - 1) / 2) % (L : ℤ) - ((L : ℤ) - 1) / 2
def lumpOf {L : ℕ} (g : LumpGrid L) {j : ℕ} (x : F.Site j) : Finset (F.Site j) := boxSites j (fun i => siteCoords x i - offsetFromCentre L (siteCoords x i) + g.lower (offsetFromCentre L (siteCoords x i))) (fun i => siteCoords x i - offsetFromCentre L (siteCoords x i) + g.upper (offsetFromCentre L (siteCoords x i)))
def IsLump {L : ℕ} (g : LumpGrid L) {j : ℕ} (l : Finset (F.Site j)) : Prop := ∃ x, l = lumpOf g x
open Classical in
def hotLumps {L : ℕ} (g : LumpGrid L) (s : ℝ) {j : ℕ} (X : Finset (F.Site j)) (W : F.GaugeField j) : Finset (Finset (F.Site j)) := ((cutPlaquettes X).filter fun p => s ≤ plaquetteDefect W p).biUnion fun p => (plaquetteCorners p).image (lumpOf g)
def torusCells (F : BlockFrame) : Finset F.Cell := boxSites F.top 0 fun i => (F.extent i : ℤ) - 1
def cellBall (y : F.Cell) (r : ℕ) : Finset F.Cell := (centredCube (2 * r + 1)).image fun h => y + siteOfCoords F.top h
open Classical in
def nearbyLumps (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) : Finset (Finset (F.Site F.depth)) := h.filter fun l => l ⊆ cutBelow F.depth (cellBall y 2)
def IsCrowded (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) : Prop := J₀ ≤ (nearbyLumps h y).card
def exclusionRadius (L J₀ : ℕ) : ℕ := if (2 ^ 15 + 2 * Nat.sqrt L) * J₀ < L then Nat.sqrt L else 0
theorem exclusionRadius_le (L J₀ : ℕ) : exclusionRadius L J₀ ≤ Nat.sqrt L := by unfold exclusionRadius; split <;> omega
open Classical in
def excludedBoxes (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) : Finset (Finset (F.Site F.depth)) := if IsCrowded J₀ h y then ∅ else (nearbyLumps h y).image (thicken (exclusionRadius F.blockSide J₀))
def IsBaseChoice (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) : Prop := ∀ y, ((nearbyLumps h y = ∅ ∨ IsCrowded J₀ h y) → b y = cellCentre F.depth y) ∧ (¬ (nearbyLumps h y = ∅ ∨ IsCrowded J₀ h y) → b y ∈ sitesBelow F.depth y ∧ ∀ B ∈ excludedBoxes J₀ h y, ∀ x ∈ B, ∀ i, x i ≠ b y i)
def minimalOffset {j : ℕ} (x x' : F.Site j) : Fin 4 → ℤ := fun i => ((x' - x) i).valMinAbs
def contourPath (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : List PathStep := axisPath (minimalOffset (b c.1) (cellCentre F.depth c.1 + siteOfCoords F.depth ξ)) π ++ List.replicate F.blockSide (c.2, true) ++ reversePath (axisPath (minimalOffset (b (c.1 + unitStep F.top c.2)) (cellCentre F.depth (c.1 + unitStep F.top c.2) + siteOfCoords F.depth ξ)) π)
def pathSites {j : ℕ} : F.Site j → List PathStep → List (F.Site j)
  | x, [] => [x]
  | x, st :: r => x :: pathSites (x + stepDisplacement j st) r
def IsGoodContour (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : Prop := ∀ x ∈ pathSites (b c.1) (contourPath b c ξ π), ∀ B ∈ excludedBoxes J₀ h c.1 ∪ excludedBoxes J₀ h (c.1 + unitStep F.top c.2), x ∉ B
def allContours (F : BlockFrame) : Finset ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) := centredCube F.blockSide ×ˢ Finset.univ
open Classical in
def usedContours (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4) : Finset ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) := if IsCrowded J₀ h c.1 ∨ IsCrowded J₀ h (c.1 + unitStep F.top c.2) ∨
      ((allContours F).filter fun e => IsGoodContour J₀ h b c e.1 e.2) = ∅
  then allContours F
  else (allContours F).filter fun e => IsGoodContour J₀ h b c e.1 e.2
def contourMean (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) (W : F.GaugeField F.depth) (c : F.Cell × Fin 4) : ℍ[ℝ] := (1 / ((usedContours J₀ h b c).card : ℝ)) • ∑ e ∈ usedContours J₀ h b c, ((pathHolonomy W (b c.1) (contourPath b c e.1 e.2) : UnitQuaternion) : ℍ[ℝ])
def contourFit (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) (W : F.GaugeField F.depth) (V : F.GaugeField F.top) (c : F.Cell × Fin 4) : ℝ := ‖contourMean J₀ h b W c‖ - (contourMean J₀ h b W c * ((V c.1 c.2)⁻¹ : UnitQuaternion)).re
open Classical in
def minimalLog (g : UnitQuaternion) : imaginaryQuaternions := if h : ∃ w : imaginaryQuaternions, expUnit w = g ∧ ∀ w' : imaginaryQuaternions, expUnit w' = g → ‖(w : ℍ[ℝ])‖ ≤ ‖(w' : ℍ[ℝ])‖
  then h.choose else 0
def axialGauge (π : Equiv.Perm (Fin 4)) (W : F.GaugeField F.depth) (x : F.Site F.depth) : UnitQuaternion := pathHolonomy W (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) π)
open Classical in
def bondCoordinate (π : Equiv.Perm (Fin 4)) (V : F.GaugeField F.top) (W : F.GaugeField F.depth) (b : F.Site F.depth × Fin 4) : imaginaryQuaternions := if IsCrossingBond b then minimalLog (gaugeTransform (axialGauge π W) W b.1 b.2 * (V (enclosingCell b.1) b.2)⁻¹)
  else minimalLog (gaugeTransform (axialGauge π W) W b.1 b.2)
end YangMills.Construction.LumpContours  namespace YangMills.Construction.HoleBounds  open BlockAverages LumpContours  variable {F : BlockFrame}
def IsCubicTorus (F : BlockFrame) (m : ℕ) : Prop := (∀ i, F.extent i = F.extent 0) ∧ m ≤ F.extent 0
def HasLumpWall (S : Finset F.Cell) (h : Finset (Finset (F.Site F.depth))) : Prop := ∀ l ∈ h, ∀ y ∈ S, l ⊆ sitesBelow F.depth y → ∀ z ∈ torusCells F \ S, 2 < cellSupDist y z
open Classical in
def badCells (r : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (W Wl : F.GaugeField F.depth) : Finset F.Cell := S.filter fun y => ∃ e ∈ cutBonds (cutBelow F.depth S), enclosingCell e.1 = y ∧ r ≤ ‖(bondCoordinate 1 V W e : ℍ[ℝ]) - bondCoordinate 1 V Wl e‖
def cellsOffLumps (F : BlockFrame) (H : Finset (Finset (F.Site F.top))) : Finset F.Cell := torusCells F \ lumpsNeighbourhood H
end YangMills.Construction.HoleBounds  end  end  namespace YangMills.Construction.ColdChain  open YangMills.Construction.BlockAverages
def ColdChainConstants (a δ : ℝ) (L : ℕ) (lam ρ σA cg : ℝ) (N : ℕ → ℝ) : Prop := 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < lam ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < σA ∧ 0 < cg ∧ (∀ j, 0 < N j) ∧ ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → 1024 ≤ m → IsOrthantRegular S m → ((∃ n : ℕ, 64 ≤ n ∧ ∀ i, F.extent i = n) ∧ ∀ z, z ∈ S) → ∀ (s : ℝ) (V : F.GaugeField F.top), 0 < s → s ≤ σA → IsCold S F.top s V → HasColdMinimizer a ρ (N 0) s S V ∧ HasCoerciveHessian a lam ρ σA S V ∧ HasRegularCellShares a δ s N S V ∧ HasRegularCoordinates a δ ρ N S V ∧ ∀ (F' : BlockFrame) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ), F'.blockSide = L → F'.depth = F.depth → IsAdmissibleAmbient F' → IsOrthantRegular S' m → ((∃ n : ℕ, 64 ≤ n ∧ ∀ i, F'.extent i = n) ∧ ∀ z, z ∈ S') → IsCold S' F'.top s V' → AgreeOnBall S V S' V' Y Y' r → HasComparableCellShares a δ s N S V S' V' Y Y' r ∧ HasComparableCoordinates a δ ρ s N S V S' V' Y Y' r
end YangMills.Construction.ColdChain  noncomputable section  open scoped Quaternion  open YangMills.Construction.BlockAverages MeasureTheory  namespace YangMills.Construction  namespace ColdStepAtMirrorFrames  variable {F : BlockFrame}
structure IsCutoff (ρ : ℝ) (p : ℝ → ℝ) : Prop where
  vanish_small : ∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → p u = 0
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p (Set.Ico 0 ρ)
  convex : ConvexOn ℝ (Set.Ico 0 ρ) p
  rim_second_deriv : ∃ u₀, u₀ < ρ ∧ ∀ u, u₀ < u → u < ρ → deriv (deriv p) u = ((ρ - u) ^ 4)⁻¹
def cutoffFactor (ρ : ℝ) (p : ℝ → ℝ) (u : ℝ) : ℝ := if u < ρ then Real.exp (- p u) else 0
theorem IsCutoff.nonneg_of_lt {ρ : ℝ} {p : ℝ → ℝ} (h : IsCutoff ρ p) {u : ℝ} (hu : 0 ≤ u) (hρ : u < ρ) : 0 ≤ p u := by
  obtain hsmall | hlarge := le_or_gt u (5 * ρ / 8)
  · rw [h.vanish_small u hu hsmall]
  have hr : 0 < ρ := lt_of_le_of_lt hu hρ; have hm : 0 < 5 * ρ / 8 := (by positivity); have hc := h.convex.secant_mono_aux1 ⟨le_rfl, hr⟩ ⟨hu, hρ⟩ hm hlarge; rw [h.vanish_small _ hm.le le_rfl, h.vanish_small 0 le_rfl hm.le] at hc; exact nonneg_of_mul_nonneg_right (by simpa using hc) hm
theorem IsCutoff.cutoffFactor_nonneg_le_one {ρ : ℝ} {p : ℝ → ℝ} (h : IsCutoff ρ p) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cutoffFactor ρ p u ∧ cutoffFactor ρ p u ≤ 1 := by unfold cutoffFactor; split_ifs with hρ; · { exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg_of_lt hu hρ))⟩ }; · { exact ⟨le_rfl, zero_le_one⟩ }
def toImaginary (v : EuclideanSpace ℝ (Fin 3)) : imaginaryQuaternions := ⟨(⟨0, v 0, v 1, v 2⟩ : ℍ[ℝ]), rfl⟩
/-- The three Euclidean bond coordinates identify isometrically with the purely imaginary quaternions. -/
def bondImaginaryIsometry : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] imaginaryQuaternions where
  toFun := toImaginary
  invFun q := WithLp.toLp 2 ![(q : ℍ[ℝ]).imI, (q : ℍ[ℝ]).imJ, (q : ℍ[ℝ]).imK]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv q := Subtype.ext (Quaternion.ext _ _ q.2.symm rfl rfl rfl)
  map_add' x y := Subtype.ext (Quaternion.ext _ _ (zero_add (0:ℝ)).symm rfl rfl rfl)
  map_smul' r x := Subtype.ext (Quaternion.ext _ _ (mul_zero r).symm rfl rfl rfl)
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (show ‖toImaginary v‖ ^ 2 = ‖v‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Submodule.coe_norm, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp only [toImaginary]; simp [sq_abs])
abbrev StepVariable (S : Finset F.Cell) : Type := ↥(chordBonds S) → EuclideanSpace ℝ (Fin 3)
open Classical in
def stepCoordinates {S : Finset F.Cell} (w : StepVariable S) : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => if h : (x, i) ∈ chordBonds S then toImaginary (w ⟨(x, i), h⟩) else 0
/-- Evaluation of a step variable at one oriented bond, including bonds outside its support. -/ def stepCoordinateMap (S : Finset F.Cell) (x : F.Site F.depth) (i : Fin 4) : StepVariable S →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap {
    toFun := fun η => stepCoordinates η x i, map_add' := fun η ζ => by
      classical unfold stepCoordinates; split_ifs
      · { exact bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap.map_add _ _ }; · { simp },
    map_smul' := fun u η => by
      classical
      simp only [stepCoordinates, RingHom.id_apply]; split_ifs
      · exact bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap.map_smul _ _
      · simp }
end ColdStepAtMirrorFrames  namespace QuaternionLogarithm  open ColdStepAtMirrorFrames
abbrev ImaginaryCoord : Type := EuclideanSpace ℝ (Fin 3)
end QuaternionLogarithm  end YangMills.Construction  end  section  open scoped Quaternion  open YangMills.Construction.BlockAverages  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {F : BlockFrame}
noncomputable def shiftCoordinates (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (Δ : StepVariable (finiteCells F)) : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + stepCoordinates Δ x i
theorem shiftCoordinates_add (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (η ζ : StepVariable (finiteCells F)) : shiftCoordinates (shiftCoordinates w η) ζ = shiftCoordinates w (η + ζ) := by exact funext fun x => funext fun i => by simp only [shiftCoordinates, add_assoc]; exact congrArg (w x i + ·) ((stepCoordinateMap (finiteCells F) x i).map_add η ζ).symm
end YangMills.Construction.ColdStepAtMirrorFrames  end  section  open scoped Quaternion ContDiff Topology  namespace YangMills.Construction.QuaternionCutoff  open YangMills.Construction.ColdStepAtMirrorFrames
noncomputable def edgeBump (t : ℝ) : ℝ := if 0 < t then Real.exp (-((t ^ 2)⁻¹ / 6)) else 0
theorem edgeBump_of_pos (t : ℝ) (ht : 0 < t) : edgeBump t = Real.exp (-((t ^ 2)⁻¹ / 6)) := if_pos ht
theorem edgeBump_of_nonpos (t : ℝ) (ht : t ≤ 0) : edgeBump t = 0 := if_neg (not_lt.mpr ht)
theorem edgeBump_contDiff : ContDiff ℝ ∞ edgeBump := by
  let d (t : ℝ) := 1 - 6 * t + 12 * t ^ 2
  have hd (t : ℝ) : 0 < d t := by unfold d; nlinarith [sq_nonneg (4 * t - 1)]
  have hg : ContDiff ℝ ∞ (fun t : ℝ => 6 * t ^ 2 / d t) := (show ContDiff ℝ ∞ (fun t : ℝ => 6 * t ^ 2) by fun_prop).div (show ContDiff ℝ ∞ d by unfold d; fun_prop) (fun t => (hd t).ne')
  suffices h : edgeBump = fun t => expNegInvGlue t * expNegInvGlue (6 * t ^ 2 / d t) * Real.exp 2 by rw [h]; exact ((expNegInvGlue.contDiff (n := ⊤)).mul (expNegInvGlue.contDiff.comp hg)).mul contDiff_const
  funext t; rcases le_or_gt t 0 with h | h
  · rw [edgeBump_of_nonpos t h, expNegInvGlue.zero_of_nonpos h, zero_mul, zero_mul]
  · have hp : 0 < 6 * t ^ 2 / d t := div_pos (by positivity) (hd t); rw [edgeBump_of_pos t h, expNegInvGlue, if_neg h.not_ge, expNegInvGlue, if_neg hp.not_ge, ← Real.exp_add, ← Real.exp_add, inv_div]; congr 1; unfold d; field_simp <;> ring
theorem cutoff_eq_near_edge (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) : ∃ u₁ α β : ℝ, 0 < u₁ ∧ u₁ < ρ ∧ (∀ u, u₁ < u → u < ρ → deriv p u = α + 1 / 3 * ((ρ - u) ^ 3)⁻¹) ∧ (∀ u, u₁ < u → u < ρ → deriv (deriv p) u = ((ρ - u) ^ 4)⁻¹) ∧ ∀ u, u₁ < u → u < ρ → p u = ((ρ - u) ^ 2)⁻¹ / 6 + α * u + β := by
  obtain ⟨u₀, hu₀, hrim⟩ := hp.rim_second_deriv; set u₁ := max u₀ (ρ / 2) with hu₁; have h1 : 0 < u₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _); have h2 : u₁ < ρ := max_lt hu₀ (by linarith); have hI : IsOpen (Set.Ioo u₁ ρ) := isOpen_Ioo; have hIc : IsPreconnected (Set.Ioo u₁ ρ) := isPreconnected_Ioo
  have hpd : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt p (deriv p u) u := fun u hu =>
    ((hp.smooth.contDiffAt (Ico_mem_nhds (h1.trans hu.1) hu.2)).differentiableAt (by simp)).hasDerivAt
  have hpdd (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (deriv p) (((ρ - u) ^ 4)⁻¹) u := (by have e := hrim u (lt_of_le_of_lt (le_max_left _ _) hu.1) hu.2; exact (differentiableAt_of_deriv_ne_zero (show deriv (deriv p) u ≠ 0 from e.trans_ne (inv_ne_zero (pow_ne_zero 4 (sub_ne_zero.mpr hu.2.ne'))))).hasDerivAt.congr_deriv e); have hw (u) : HasDerivAt (fun u : ℝ => ρ - u) (-1) u := (hasDerivAt_id u).const_sub ρ; have invpow (k : ℕ) (d u : ℝ) (hu : u ∈ Set.Ioo u₁ ρ) := (((hw u).pow k).fun_inv (pow_ne_zero k (sub_ne_zero.mpr hu.2.ne'))).div_const d
  have hw3 (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (fun u : ℝ => ((ρ - u) ^ 3)⁻¹ / 3) (((ρ - u) ^ 4)⁻¹) u := by
    have ht := sub_ne_zero.mpr hu.2.ne'; refine (invpow 3 3 u hu).congr_deriv ?_; simp only [Pi.pow_apply]; push_cast; field_simp <;> ring
  have hw2 (u) (hu : u ∈ Set.Ioo u₁ ρ) : HasDerivAt (fun u : ℝ => ((ρ - u) ^ 2)⁻¹ / 6) (((ρ - u) ^ 3)⁻¹ / 3) u := by
    have ht := sub_ne_zero.mpr hu.2.ne'; refine (invpow 2 6 u hu).congr_deriv ?_; simp only [Pi.pow_apply]; push_cast; field_simp <;> ring
  have primitive {f g d : ℝ → ℝ} (hf : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt f (d u) u)
      (hg : ∀ u ∈ Set.Ioo u₁ ρ, HasDerivAt g (d u) u) : ∃ a, ∀ u ∈ Set.Ioo u₁ ρ, f u = g u + a := by
    exact hI.exists_eq_add_of_deriv_eq hIc (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt) (fun _ hu => (hf _ hu).deriv.trans (hg _ hu).deriv.symm)
  obtain ⟨α, hα⟩ := primitive (d := fun u => ((ρ - u) ^ 4)⁻¹) hpdd hw3; obtain ⟨β, hβ⟩ := primitive hpd (fun u (hu : u ∈ Set.Ioo u₁ ρ) => show HasDerivAt (fun u => ((ρ - u) ^ 2)⁻¹ / 6 + α * u) (deriv p u) u by refine ((hw2 u hu).fun_add ((hasDerivAt_id u).const_mul α)).congr_deriv ?_; rw [mul_one, hα u hu]); exact ⟨u₁, α, β, h1, h2, fun u hu hlt => (by rw [hα u ⟨hu, hlt⟩]; ring), fun u hu hlt => (hpdd u ⟨hu, hlt⟩).deriv, fun u hu hlt => hβ u ⟨hu, hlt⟩⟩
noncomputable def rescaledCutoffFactor (ρ : ℝ) (p : ℝ → ℝ) (a u : ℝ) : ℝ := if u < ρ then Real.exp (-(p u / a)) else 0
theorem rescaledCutoffFactor_contDiffAt (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) (a : ℝ) (ha : 0 < a) (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (rescaledCutoffFactor ρ p a) u := by
  obtain ⟨c, A, B, hc0, hcρ, -, -, hform⟩ := cutoff_eq_near_edge ρ p hρ hp; by_cases hc : c < u
  · have he : rescaledCutoffFactor ρ p a =ᶠ[𝓝 u] fun z => edgeBump (Real.sqrt a * (ρ - z)) * Real.exp (-((A * z + B) / a)) := by
      filter_upwards [Ioi_mem_nhds hc] with z hz; by_cases hi : z < ρ
      · have ht : 0 < Real.sqrt a * (ρ - z) := mul_pos (Real.sqrt_pos.2 ha) (sub_pos.mpr hi); simp only [rescaledCutoffFactor, if_pos hi, edgeBump_of_pos _ ht, ← Real.exp_add, mul_pow, Real.sq_sqrt ha.le]; congr 1; rw [hform z hz hi]; field_simp [ha.ne', sub_ne_zero.mpr hi.ne.symm]
        <;> ring
      · simp [rescaledCutoffFactor, hi, edgeBump_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr (le_of_not_gt hi)) : Real.sqrt a * (ρ - z) ≤ 0)]
    exact (show ContDiffAt ℝ ∞ (fun z => edgeBump (Real.sqrt a * (ρ - z)) * Real.exp (-((A * z + B) / a))) u from (edgeBump_contDiff.comp (by fun_prop)).contDiffAt.mul (by fun_prop)).congr_of_eventuallyEq he
  · have huρ : u < ρ := (not_lt.mp hc).trans_lt hcρ; exact (((hp.smooth.contDiffAt (Ico_mem_nhds hu huρ)).div_const a).neg.exp).congr_of_eventuallyEq (show rescaledCutoffFactor ρ p a =ᶠ[𝓝 u] fun z => Real.exp (-(p z / a)) by filter_upwards [Iio_mem_nhds huρ] with z hz using if_pos hz)
theorem rescaledCutoffFactor_clamped_contDiff (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (fun u => rescaledCutoffFactor ρ p a (max u 0)) := by rw [contDiff_iff_contDiffAt]; intro u; by_cases hu : 0 < u; · { refine (rescaledCutoffFactor_contDiffAt ρ p hρ hp a ha u hu).congr_of_eventuallyEq ?_; filter_upwards [Ioi_mem_nhds hu] with v hv; rw [max_eq_left hv.le] }; · { refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_; have hu' : u < 5 * ρ / 8 := (by linarith); filter_upwards [Iio_mem_nhds hu'] with v hv; have h : max v 0 ≤ 5 * ρ / 8 := max_le hv.le (by positivity); rw [rescaledCutoffFactor, if_pos (by linarith), hp.vanish_small _ (le_max_right _ _) h, zero_div, neg_zero, Real.exp_zero] }
theorem cutoffFactor_clamped_contDiff (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) : ContDiff ℝ ∞ (fun u => cutoffFactor ρ p (max u 0)) := by simpa [rescaledCutoffFactor, cutoffFactor] using rescaledCutoffFactor_clamped_contDiff ρ p hρ hp 1 one_pos
theorem rescaledCutoffFactor_norm_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ) (hp : IsCutoff ρ p) (a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (fun v : E => rescaledCutoffFactor ρ p a ‖v‖) := by
  rw [contDiff_iff_contDiffAt]; intro v
  open Classical in rcases Decidable.em (v = 0) with rfl | hv
  · suffices hev : (fun v : E => rescaledCutoffFactor ρ p a ‖v‖) =ᶠ[𝓝 0] fun _ => 1 from contDiffAt_const.congr_of_eventuallyEq hev
    have : Metric.ball (0 : E) (5 * ρ / 8) ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds _ (by positivity); filter_upwards [this] with z hz; have h1 : ‖z‖ < 5 * ρ / 8 := (by simpa using hz); simp [rescaledCutoffFactor, (show ‖z‖ < ρ by linarith), hp.vanish_small _ (norm_nonneg z) h1.le]
  · exact (rescaledCutoffFactor_contDiffAt ρ p hρ hp a ha ‖v‖ (norm_pos_iff.mpr hv)).comp v (contDiffAt_norm ℝ hv)
