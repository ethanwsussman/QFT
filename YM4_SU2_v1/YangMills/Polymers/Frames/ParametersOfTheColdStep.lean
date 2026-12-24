import YangMills.Polymers.Frames.IntegrandOfTheColdStep
noncomputable section
open scoped Topology
open YangMills.Construction.BlockAverages
open scoped Quaternion
open Set Filter Topology

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
abbrev TopLevelFamily : Type := (F : BlockFrame) → F.Cell → F.GaugeField F.top → ℝ
def IsCubicTopTorus (L t n₀ : ℕ) (F : BlockFrame) : Prop :=
  F.blockSide = L ∧ F.depth = t ∧ ∃ n : ℕ, (∀ i, F.extent i = n) ∧ n₀ ≤ n
theorem IsCubicTopTorus.extent_ge {L t n₀ m : ℕ} (h : IsCubicTopTorus L t n₀ F)
    (hm : m ≤ n₀) (i : Fin 4) : m ≤ F.extent i := by
  obtain ⟨_, _, n, hs, hn⟩ := h; exact (hs i).symm ▸ hm.trans hn
theorem IsCubicTopTorus.extent_ne_zero {L t n₀ : ℕ} (h : IsCubicTopTorus L t n₀ F) (hn : 0 < n₀)
    (i : Fin 4) : F.extent i ≠ 0 := (hn.trans_le (h.extent_ge le_rfl i)).ne'
theorem IsCubicTopTorus.finite_cells {L t n₀ : ℕ} (h : IsCubicTopTorus L t n₀ F) (hn₀ : 0 < n₀) : Finite F.Cell :=
  F.finite_cell_of_extent_ne_zero fun i => (hn₀.trans_le (IsCubicTopTorus.extent_ge h le_rfl i)).ne'
def frameRadius (x : ℝ) : ℕ := ⌈x ^ (1 / 100 : ℝ)⌉₊ / 2 ^ 11
def centredFamily (g : TopLevelFamily) : TopLevelFamily := fun F Y V => g F Y V - g F Y (uniformField F F.top)
def secondDerivAtUniform (g : TopLevelFamily) (L t n : ℕ) (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) :
    ℝ := bondDeriv (g (cubicTorusFrame L t n) 0) (uniformField _ _) (bondsAt 0 ![b, b']) ![X, X']
def constantPlaneCurvature (X : imaginaryQuaternions) (μ ν : Fin 4) : Fin 4 → Fin 4 → imaginaryQuaternions :=
  fun α β => if α = μ ∧ β = ν then X else if α = ν ∧ β = μ then -X else 0
structure IsLocalDensity (L t n₀ : ℕ) (s : ℝ) (g : TopLevelFamily) : Prop where
  smooth : ∀ F, IsCubicTopTorus L t n₀ F → ∀ (Y : F.Cell) (V : F.GaugeField F.top),
    IsSmallCurvature s V → ContDiffThreeAlongBonds (g F Y) V
  gauge_invariant : ∀ F, IsCubicTopTorus L t n₀ F → ∀ (Y : F.Cell) (V : F.GaugeField F.top)
    (γ : F.Cell → UnitQuaternion),
    IsSmallCurvature s V → g F Y (gaugeTransform γ V) = g F Y V
  translation_invariant : ∀ F, IsCubicTopTorus L t n₀ F → ∀ (Y h : F.Cell) (V : F.GaugeField F.top),
    IsSmallCurvature s V → g F (Y + h) (translateField h V) = g F Y V
def IsLocalOnTori (L t n₀ : ℕ) (s : ℝ) (g : TopLevelFamily) (e : ℕ → ℝ) : Prop :=
  ∀ F F', IsCubicTopTorus L t n₀ F → IsCubicTopTorus L t n₀ F' →
    ∀ (Y : F.Cell) (Y' : F'.Cell) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (r k : ℕ)
      (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    IsSmallCurvature s V → IsSmallCurvature s V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → k ≤ 2 → (∀ l, BondWithinRadius r (h l)) →
    AreUnitVectors X → |bondDeriv (g F Y) V (bondsAt Y h) X - bondDeriv (g F' Y') V' (bondsAt Y' h) X| ≤ e r
def DerivDecay (L t n₀ : ℕ) (s : ℝ) (g : TopLevelFamily) (e : ℕ → ℕ → ℝ) : Prop :=
  ∀ F, IsCubicTopTorus L t n₀ F → ∀ (Y : F.Cell) (V : F.GaugeField F.top) (k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), IsSmallCurvature s V →
    1 ≤ k → k ≤ 3 → AreUnitVectors X → |bondDeriv (g F Y) V c X| ≤ e k (bondSpan Y c)

def IsBlockTorus (L : ℕ) (F : BlockFrame) : Prop := F.blockSide = L ∧ IsLargeCubicTorus F
def torusCoordinate (a ρ : ℝ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions :=
  minimizingBondCoordinate a ρ (finiteCells F) b V
def torusMinimizingField (a ρ : ℝ) (V : F.GaugeField F.top) : F.GaugeField F.depth :=
  chartedField (minimizingCoordinates a (finiteCells F) V ρ) V
def contourHolonomyDefect (W : F.GaugeField F.depth) (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4)
    (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : ℍ[ℝ] :=
  ((pathHolonomy W (refineSite c.1) (bondContour F.blockSide h π c.2) * (V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])
def IsFineBondWithinRadius (Y : F.Cell) (r : ℕ) (h o : Fin 4 → ℤ) (i : Fin 4) : Prop := o ∈ centredCube F.blockSide ∧
    fineBondAt Y h o i ∈ chordBonds (finiteCells F) ∧ WithinRadius r h ∧ cellSupDist Y (enclosingCell
    (fineBondAt Y h o i).1) ≤ r ∧ cellSupDist Y (enclosingCell ((fineBondAt Y h o i).1 + unitStep F.depth i)) ≤ r
def HasSmallCoordinatesAndContours (a ρ C s : ℝ) (V : F.GaugeField F.top) : Prop :=
  (∀ b ∈ chordBonds (finiteCells F), ‖torusCoordinate a ρ b V‖ ≤ C * s) ∧ ∀ (c : F.Site F.top × Fin 4)
    (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide → ‖contourHolonomyDefect
    (torusMinimizingField a ρ V) V c h π - 1‖ ≤ C * s ∧ 1 - C * s ≤ ‖contourAverage (torusMinimizingField a ρ V) c‖
def HasCoordinateDerivativeDecay (a ρ κ₂ : ℝ) (Kk : ℕ → ℝ) (V : F.GaugeField F.top) : Prop :=
  ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖bondDeriv (torusCoordinate a ρ b) V c X‖ ≤
      Kk k * Real.exp (-(κ₂ * bondListDistance (enclosingCell b.1) c))
structure ComparesMinimizers (a ρ δ₂ K s : ℝ) (Kk : ℕ → ℝ) {F' : BlockFrame} (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop where
  coordinates : ∀ (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y r h o i →
    ‖(torusCoordinate a ρ (fineBondAt Y h o i) V : ℍ[ℝ]) - torusCoordinate a ρ (fineBondAt Y' h o i) V'‖ ≤
      K * s * Real.exp (-(δ₂ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
  firstDerivative : ∀ (i : Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X →
    |bondDeriv (minimalAction a (finiteCells F) F.top) V (fun _ => (Y, i)) X -
      bondDeriv (minimalAction a (finiteCells F') F'.top) V' (fun _ => (Y', i)) X| ≤ K * s * Real.exp (-(δ₂ * r))
  coordinateDerivatives : ∀ (h o : Fin 4 → ℤ) (i : Fin 4) (k : ℕ)
    (e : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    IsFineBondWithinRadius Y r h o i → 1 ≤ k → k ≤ 3 → (∀ l, BondWithinRadius r (e l)) → AreUnitVectors X →
    ‖bondDeriv (torusCoordinate a ρ (fineBondAt Y h o i)) V (bondsAt Y e) X -
      bondDeriv (torusCoordinate a ρ (fineBondAt Y' h o i)) V' (bondsAt Y' e) X‖ ≤
      Kk 3 * Real.exp (-(δ₂ / 2 * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
def ClassicalEstimatesHold (a : ℝ) (L : ℕ) (ρ s₀ δ₂ κ₂ K C : ℝ) (Kk : ℕ → ℝ) : Prop :=
  (0 < ρ ∧ ρ ≤ 1 ∧ 0 < s₀ ∧ 0 < δ₂ ∧ 2 ^ 6 * δ₂ ≤ κ₂ ∧ 0 < K ∧ 1 ≤ C ∧ ∀ k, 0 < Kk k) ∧
    ∀ (F : BlockFrame) (s : ℝ) (V : F.GaugeField F.top), IsBlockTorus L F → 0 < s → s ≤ s₀ → IsSmallCurvature s V →
      IsMinimizingChart a (finiteCells F) V ρ (minimizingCoordinates a (finiteCells F) V ρ) ∧
      HasSmallCoordinatesAndContours a ρ C s V ∧ HasCoordinateDerivativeDecay a ρ κ₂ Kk V ∧
      ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
        IsBlockTorus L F' → F'.depth = F.depth → IsSmallCurvature s V' →
        AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → ComparesMinimizers a ρ δ₂ K s Kk V V' Y Y' r
structure ColdChainParameters where
  δ₁ : ℝ
  δ' : ℝ
  lam : ℝ
  ρA : ℝ
  σA : ℝ
  cg : ℝ
  s₀ : ℝ
  δ₂ : ℝ
  κ₂ : ℝ
  K : ℝ
  C : ℝ
  N : ℕ → ℝ
  N' : ℕ → ℝ
  Kk : ℕ → ℝ
structure ColdChainParameters.EstimatesAt (c : ColdChainParameters) (a s : ℝ) (V : F.GaugeField F.top) :
    Prop where
  minimizer : HasColdMinimizer a c.ρA (c.N 0) s (finiteCells F) V
  hessian : HasCoerciveHessian a c.lam c.ρA c.σA (finiteCells F) V
  cellShares : HasRegularCellShares a c.δ₁ s c.N (finiteCells F) V
  coordinates : HasRegularCoordinates a c.δ₁ c.ρA c.N (finiteCells F) V
  locality : ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
    F'.blockSide = F.blockSide → F'.depth = F.depth → IsLargeCubicTorus F' → IsSmallCurvature s V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r →
    HasComparableCellShares a c.δ₁ s c.N (finiteCells F) V (finiteCells F') V' Y Y' r ∧
    HasComparableCoordinates a c.δ₁ c.ρA s c.N (finiteCells F) V (finiteCells F') V' Y Y' r
structure ColdChainParameters.Admissible (c : ColdChainParameters) (a : ℝ) (L : ℕ) : Prop where
  positivity : 0 < c.δ₁ ∧ 0 < c.δ' ∧ 0 < c.lam ∧ 0 < c.σA ∧ 0 < c.cg ∧ (∀ k, 0 < c.N k) ∧ ∀ k, 0 < c.N' k
  inequalities : c.δ₁ ≤ 1 / 8 ∧ 2 ^ 6 * c.δ₂ ≤ c.δ₁ ∧ 16 * c.s₀ ≤ c.σA ∧ 2 * c.C * c.s₀ ≤ c.ρA ∧
    2 * c.C * c.s₀ ≤ 1 / 16 ∧ 64 * (L : ℝ) * c.C * c.s₀ ≤ 1
  estimates : ∀ (F : BlockFrame) (s : ℝ) (V : F.GaugeField F.top), IsBlockTorus L F → 0 < s → s ≤ c.σA →
    IsSmallCurvature s V → c.EstimatesAt a s V
  classical : ClassicalEstimatesHold a L c.ρA c.s₀ c.δ₂ c.κ₂ c.K c.C c.Kk
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
structure StepParameters where
  a : ℝ
  L : ℕ
  chainParams : ColdChainParameters
  Ct : ℝ
  κ : ℝ
  η₃ : ℝ
  blockIndex : ℕ
  σ : ℝ
  p : ℝ → ℝ
  Cs : ℝ
  E : ℝ
  n₀ : ℕ
  CE : ℝ
  coupling : ℝ
def StepParameters.decayRate (T : StepParameters) : ℝ := T.κ / 2 ^ 10
def StepParameters.energyRatio (T : StepParameters) : ℝ := T.E / T.η₃
def StepParameters.ballRadius (T : StepParameters) : ℝ := T.σ / 64
theorem StepParameters.ballRadius_pos_of {T : StepParameters} (h : 0 < T.σ) : 0 < T.ballRadius :=
  div_pos h (by norm_num)

theorem StepParameters.ballRadius_nonneg_of {T : StepParameters} (h : 0 ≤ T.σ) : 0 ≤ T.ballRadius :=
  div_nonneg h (by norm_num)
structure StepParameters.IsOrdered (T : StepParameters) : Prop where
  one_le_a : 1 ≤ T.a
  odd_L : Odd T.L
  chain_admissible : T.chainParams.Admissible T.a T.L
  κ_pos : 0 < T.κ
  η₃_pos : 0 < T.η₃
  η₃_le_one : T.η₃ ≤ 1
  σ_pos : 0 < T.σ
  cutoff : IsCutoff (T.σ / 64) T.p
  one_le_E : 1 ≤ T.E
def EventuallyInParameters (P : StepParameters → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ c : ColdChainParameters, c.Admissible a L →
    ∃ Ct₀ : ℝ, ∀ Ct : ℝ, Ct₀ ≤ Ct → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η₃ : ℝ, 0 < η₃ → η₃ ≤ 1 → η₃ ≤ η₀ → ∃ N₀ : ℕ, ∀ blockIndex : ℕ, N₀ ≤ blockIndex →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ p : ℝ → ℝ, IsCutoff (σ / 64) p → ∃ C₀ : ℝ, ∀ Cs : ℝ, C₀ ≤ Cs →
    ∀ E : ℝ, 1 ≤ E → ∃ m₀ : ℕ, ∀ n₀ : ℕ, m₀ ≤ n₀ → ∃ C₁ : ℝ, ∀ CE : ℝ, C₁ ≤ CE →
    ∃ g₀ : ℝ, ∀ coupling : ℝ, g₀ ≤ coupling → P ⟨a, L, c, Ct, κ, η₃, blockIndex, σ, p, Cs, E, n₀, CE, coupling⟩
theorem EventuallyInParameters.of_floors {P : StepParameters → Prop} (Cs : ℝ → ℝ) (n : ℕ) (g : ℝ)
    (h : ∀ T, T.IsOrdered → Cs T.Ct ≤ T.Cs → n ≤ T.n₀ → g ≤ T.coupling → P T) :
    EventuallyInParameters P := fun a ha => by
  refine ⟨0, fun L hL _ c hc => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ hκ _ =>
    ⟨1, one_pos, fun η hη hη1 _ => ⟨0, fun _ _ => ⟨1, one_pos, fun σ hσ _ p hp =>
    ⟨Cs Ct, fun _ hCs E hE => ⟨n, fun _ hn => ⟨0, fun _ _ => ⟨g, fun _ hg => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact h _ ⟨ha, hL, hc, hκ, hη, hη1, hσ, hp, hE⟩ hCs hn hg

theorem EventuallyInParameters.size_floor (n : ℕ) : EventuallyInParameters fun T => n ≤ T.n₀ :=
  .of_floors (fun _ => 0) n 0 fun _ _ _ hn _ => hn

theorem EventuallyInParameters.coupling_floor (g : ℝ) : EventuallyInParameters fun T => g ≤ T.coupling :=
  .of_floors (fun _ => 0) 0 g fun _ _ _ _ hg => hg

theorem EventuallyInParameters.size_and_coupling (n : ℕ) (g : ℝ) : EventuallyInParameters fun T =>
    n ≤ T.n₀ ∧ g ≤ T.coupling := .of_floors (fun _ => 0) n g fun _ _ _ hn hg => ⟨hn, hg⟩
/-- The remaining choices after fixing the width and its cutoff function. -/
def StepParameters.EventuallyAfterCutoff (T : StepParameters) (P : StepParameters → Prop) : Prop :=
  ∃ C₀ : ℝ, ∀ Cs : ℝ, C₀ ≤ Cs → ∀ E : ℝ, 1 ≤ E → ∃ m₀ : ℕ, ∀ n₀ : ℕ, m₀ ≤ n₀ → ∃ C₁ : ℝ, ∀ CE : ℝ, C₁ ≤ CE →
  ∃ g₀ : ℝ, ∀ coupling : ℝ, g₀ ≤ coupling → P { T with Cs := Cs, E := E, n₀ := n₀, CE := CE, coupling := coupling }

theorem EventuallyInParameters.map_after_cutoff {P Q : StepParameters → Prop} (hP : EventuallyInParameters P)
    (h : ∀ T : StepParameters, T.IsOrdered → T.EventuallyAfterCutoff P → T.EventuallyAfterCutoff Q) :
    EventuallyInParameters Q := @fun a ha => (hP a ha).imp fun _ hL L ho hLe c hc => by
  refine (hL L ho hLe c hc).imp fun _ hCt Ct hCt₀ => ?_
  refine (hCt Ct hCt₀).imp fun _ hκ => ⟨hκ.1, fun κ hk hk₀ => ?_⟩
  refine (hκ.2 κ hk hk₀).imp fun _ hη => ⟨hη.1, fun η he he1 he₀ => ?_⟩
  refine (hη.2 η he he1 he₀).imp fun _ hN n hn => ?_
  exact (hN n hn).imp fun _ hσ => ⟨hσ.1, fun σ hs hs₀ p hp =>
    h ⟨a, L, c, Ct, κ, η, n, σ, p, 0, 1, 0, 0, 0⟩ ⟨ha, ho, hc, hk, he, he1, hs, hp, le_rfl⟩ (hσ.2 σ hs hs₀ p hp)⟩

theorem EventuallyInParameters.of_CE_rescaling {P Q : StepParameters → Prop} (M : ℝ → ℝ → ℝ)
    (hM : ∀ κ E, 1 ≤ E → 0 < M κ E) (hPQ : ∀ T, T.IsOrdered → P { T with CE := T.CE / M T.κ T.E } → Q T)
    (H : EventuallyInParameters P) : EventuallyInParameters Q := by
  refine EventuallyInParameters.map_after_cutoff H fun T hT h => ?_
  refine Exists.imp (fun _ h Cs hCs E hE => ?_) h; refine (h Cs hCs E hE).imp fun _ h n₀ hn₀ => ?_
  obtain ⟨C₁, h⟩ := h n₀ hn₀; refine ⟨M T.κ E * C₁, fun CE hCE => ?_⟩
  exact (h (CE / M T.κ E) ((le_div_iff₀' (hM T.κ E hE)).mpr hCE)).imp fun _ h y₁ hy₁ => hPQ _ ⟨hT.one_le_a,
    hT.odd_L, hT.chain_admissible, hT.κ_pos, hT.η₃_pos, hT.η₃_le_one, hT.σ_pos, hT.cutoff, hE⟩ (h y₁ hy₁)


/-- The order of the filter binds is the order in which the scale parameters are chosen. -/
noncomputable def stepParameterFilter : Filter StepParameters :=
  (𝓟 (Ici (1 : ℝ))).bind fun a =>
  (atTop ⊓ 𝓟 {L : ℕ | Odd L}).bind fun L =>
  (𝓟 {c : ColdChainParameters | c.Admissible a L}).bind fun c =>
  atTop.bind fun Ct =>
  (𝓝[>] (0 : ℝ)).bind fun κ =>
  (𝓝[>] (0 : ℝ) ⊓ 𝓟 (Iic 1)).bind fun η =>
  atTop.bind fun n =>
  (𝓝[>] (0 : ℝ)).bind fun σ =>
  (𝓟 {p | IsCutoff (σ / 64) p}).bind fun p =>
  atTop.bind fun Cs =>
  (𝓟 (Ici (1 : ℝ))).bind fun E =>
  atTop.bind fun n₀ =>
  atTop.bind fun CE =>
  atTop.map fun g => ⟨a, L, c, Ct, κ, η, n, σ, p, Cs, E, n₀, CE, g⟩

private theorem eventually_large_odd (P : ℕ → Prop) :
    (∀ᶠ L in atTop ⊓ 𝓟 {L : ℕ | Odd L}, P L) ↔ ∃ b, ∀ L, Odd L → b ≤ L → P L := by
  rw [eventually_inf_principal, eventually_atTop]; exact exists_congr fun b => forall_congr' fun L => forall_comm

private theorem eventually_small (P : ℝ → Prop) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), P x) ↔ ∃ b, 0 < b ∧ ∀ x, 0 < x → x ≤ b → P x := by
  rw [(nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff]; simp only [mem_Ioc, and_imp]

private theorem eventually_small_le_one (P : ℝ → Prop) : (∀ᶠ x in 𝓝[>] (0 : ℝ) ⊓ 𝓟 (Iic 1), P x) ↔
        ∃ b, 0 < b ∧ ∀ x, 0 < x → x ≤ 1 → x ≤ b → P x := by
  rw [eventually_inf_principal, eventually_small]
  exact exists_congr fun b => and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => forall_comm

theorem eventuallyInParameters_iff {P : StepParameters → Prop} :
    EventuallyInParameters P ↔ ∀ᶠ T in stepParameterFilter, P T := by
  simp only [stepParameterFilter, eventually_bind, eventually_map, eventually_large_odd, eventually_small_le_one,
    eventually_small, eventually_principal, eventually_atTop, Set.mem_ofPred_eq, mem_Ici, EventuallyInParameters]

/-- The lower thresholds for `Cs`, `n₀` and the coupling may be increased after choosing `Ct`. -/
theorem stepParameters_eventually_floors (Cs : ℝ → ℝ) (n₀ : ℕ) (g : ℝ) :
    ∀ᶠ T in stepParameterFilter, T.IsOrdered ∧ Cs T.Ct ≤ T.Cs ∧ n₀ ≤ T.n₀ ∧ g ≤ T.coupling :=
  eventuallyInParameters_iff.mp (.of_floors Cs n₀ g fun _ ho hCs hn hg => ⟨ho, hCs, hn, hg⟩)

theorem stepParameters_eventually_ordered : ∀ᶠ T in stepParameterFilter, T.IsOrdered :=
  (stepParameters_eventually_floors (fun _ => 0) 0 0).mono fun _ h => h.1


/-- The cold kernels may be restricted to a common range of scales. The extra width
bound may depend on every displayed parameter chosen before the cutoff width. -/
theorem stepParameters_eventually_kernel_bounds (width : ℝ → ℕ → ColdChainParameters → ℝ → ℝ) :
    ∀ᶠ T in stepParameterFilter, T.IsOrdered ∧ 2 ^ 40 ≤ T.L ∧ 0 ≤ T.Ct ∧ 64 ≤ T.n₀ ∧ 2 ≤ T.coupling ∧
    2 ^ 10 * T.κ ≤ T.chainParams.δ₁ ∧ 2 ^ 10 * T.κ ≤ T.chainParams.κ₂ ∧ T.σ ≤ T.chainParams.σA ∧
    (0 < width T.a T.L T.chainParams T.Ct → T.σ ≤ width T.a T.L T.chainParams T.Ct) := by
  apply eventuallyInParameters_iff.mp
  refine @fun a ha => ⟨2 ^ 40, fun L hL hL₀ c hc => ⟨0, fun Ct hCt => ?_⟩⟩
  obtain ⟨-, -, -, hδ₂, hκδ, -, -, -⟩ := hc.classical.1
  have hδ₁ := hc.positivity.1; have hκ₂ : 0 < c.κ₂ := by nlinarith
  let w := width a L c Ct
  let b := if 0 < w then w else 1
  have hb : 0 < b := by dsimp [b]; split <;> first | assumption | exact one_pos
  refine ⟨min c.δ₁ c.κ₂ / 2 ^ 10, by positivity, fun κ hκ hκ' => ⟨1, one_pos,
    fun η hη hη1 _ => ⟨0, fun n _ => ⟨min c.σA b, lt_min hc.positivity.2.2.2.1 hb,
    fun σ hσ hσ' p hp => ⟨0, fun _ _ E hE => ⟨64, fun _ hn => ⟨0, fun _ _ =>
    ⟨2, fun _ hg => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hk : 2 ^ 10 * κ ≤ min c.δ₁ c.κ₂ := (le_div_iff₀' (by norm_num : (0 : ℝ) < 2 ^ 10)).mp hκ'
  exact ⟨⟨ha, hL, hc, hκ, hη, hη1, hσ, hp, hE⟩, hL₀, hCt, hn, hg, hk.trans (min_le_left _ _),
    hk.trans (min_le_right _ _), hσ'.trans (min_le_left _ _),
    fun hw => by simpa [b, w, hw] using hσ'.trans (min_le_right _ _)⟩

/-- A coefficient fixed before the width can be absorbed into any positive error allowance. -/
theorem stepParameters_eventually_scaled_width (B : ℝ → ℕ → ColdChainParameters → ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in stepParameterFilter, B T.a T.L T.chainParams T.Ct * T.σ ≤ ε := by
  filter_upwards [stepParameters_eventually_kernel_bounds
    (fun a L c Ct => ε / max 1 (B a L c Ct))] with T h
  obtain ⟨ho, _, _, _, _, _, _, _, hw⟩ := h
  have hm : 0 < max 1 (B T.a T.L T.chainParams T.Ct) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 (B T.a T.L T.chainParams T.Ct)) ho.σ_pos.le).trans
    ((le_div_iff₀' hm).mp (hw (div_pos hε hm)))

theorem stepParameters_eventually_chart_room :
    ∀ᶠ T in stepParameterFilter, T.Ct * T.σ + T.σ / 64 ≤ 1 / (64 * (T.L : ℝ)) ∧ 3 / 4 * T.σ ≤ T.chainParams.σA := by
  filter_upwards [stepParameters_eventually_kernel_bounds (fun _ _ _ _ => 1),
    stepParameters_eventually_scaled_width (fun _ L _ Ct => (64 * (L : ℝ)) * (Ct + 1 / 64)) one_pos]
    with T h hw
  obtain ⟨ho, _, _, _, _, _, _, hσ, _⟩ := h
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, by linarith [ho.σ_pos]⟩
  calc (T.Ct * T.σ + T.σ / 64) * (64 * (T.L : ℝ)) = (64 * (T.L : ℝ)) * (T.Ct + 1 / 64) * T.σ := by ring
    _ ≤ 1 := hw

end YangMills.Construction.ColdStepAtMirrorFrames
