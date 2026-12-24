import YangMills.Polymers.Contours.LocalSharesAndCosts
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
noncomputable section
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.BlockAverages YangMills.Construction.StepCosts
variable {n : ℕ}
def siteScore {Ω : Type} (s : Ω → ℝ) (Y : Finset (TorusSite n)) (ω : Y → Ω) (y : TorusSite n) : ℝ :=
  open Classical in if hy : y ∈ Y then s (ω ⟨y, hy⟩) else 0

theorem siteScore_nonneg_of_nonneg {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w)
    (Y : Finset (TorusSite n)) (ω : Y → Ω) (y : TorusSite n) : 0 ≤ siteScore s Y ω y := by
  unfold siteScore; split_ifs
  · exact hs _
  · exact le_rfl
structure PriceBoundsScore (ℓ : StepParameters) (x : ℝ) (Λ : LabelSpace)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (s : Λ.Ω → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ s w
  borel : Measurable s
  gauge : ∀ (n : ℕ) [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) (ω : Y → Λ.Ω) (y : Y),
    s (Λ.act Y g ω y) = s (ω y)
  price : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
    (P : Finset (Finset (TorusSite n))), IsHullState ℓ (clusterRange x) W Y →
    P ⊆ chainComponents (clusterRange x) Y → (∀ X ∈ chainComponents (clusterRange x) Y \ P, Φ n W Y ω X ≠ 0) →
    (open Classical in
      ∫⁻ ν, (if ∃ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X = 0 then 0 else
        ENNReal.ofReal ((∏ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X) *
          Real.exp (∑ y ∈ Finset.univ.filter (fun y : TorusSite n =>
              ∃ z ∈ P.biUnion id, (supDist y z : ℝ) < (clusterRange x : ℝ) / 4),
            φ n y W Y (glueLabel Y (P.biUnion id) ω ν)) *
          Real.exp (∑ y : (P.biUnion id : Finset (TorusSite n)), s (ν y))))
        ∂(Measure.pi fun _ : (P.biUnion id : Finset (TorusSite n)) => Λ.μ)) ≤
      ENNReal.ofReal (Real.exp (-(x * ℓ.κ * ℓ.threshold ^ 2 *
          ((open Classical in (torusHotLumps ℓ W).filter (· ⊆ P.biUnion id)).card : ℝ)) -
        ℓ.κ₁ * x * ℓ.threshold ^ 2 * (excessLength ℓ (clusterRange x) (P.biUnion id) W : ℝ)))
structure ResponseParameters where
  η₃ : ℝ
  N₀ : ℝ
  nr : ℕ
  Kc : ℝ
  C₀ : ℝ
  s₁ : ℝ
  Ka : ℝ
  Kb : ℝ
  Cstar : ℝ
structure ResponseParameters.Admissible (K : ResponseParameters) (ℓ : StepParameters) : Prop where
  η₃_pos : 0 < K.η₃
  η₃_le : K.η₃ ≤ 1
  E₃_eq : ℓ.E₃ = ℓ.E / K.η₃
  N₀_nonneg : 0 ≤ K.N₀
  Kc_ge : 1 ≤ K.Kc
  C₀_eq : K.C₀ = 12 + 40 * ℓ.coupling + 8 * K.N₀ + 2 * K.Kc
  s₁_eq : K.s₁ = 2 * (ℓ.side : ℝ) ^ 4 * (K.C₀ + 2) + 40 * ℓ.coupling
  Ka_nonneg : 0 ≤ K.Ka
  Kb_nonneg : 0 ≤ K.Kb
  Cstar_nonneg : 0 ≤ K.Cstar
theorem ResponseParameters.Admissible.eta_eq_of_energy_ratio {K : ResponseParameters} {ℓ : StepParameters}
    (hK : K.Admissible ℓ) {η : ℝ} (hE : 0 < ℓ.E) (hη : 0 < η) (h : ℓ.E₃ = ℓ.E / η) : K.η₃ = η :=
  mul_left_cancel₀ hE.ne' ((div_eq_div_iff hη.ne' hK.η₃_pos.ne').1 (h.symm.trans hK.E₃_eq))
structure ColdDensityBounds (ℓ : StepParameters) (E E₃ : ℝ) (f : LocalDensity) : Prop where
  smooth : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
    ContDiffThreeAt (f n y) W
  gauge : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (W : TorusField n),
    IsCold ℓ.threshold W → f n y (gaugeTransform g W) = f n y W
  translation : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y u : TorusSite n) (W : TorusField n),
    IsCold ℓ.threshold W → f n y (TorusFields.translate u W) = f n (y + u) W
  decay : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      |mixedDeriv (f n y) W c X| ≤ (if k = 3 then E₃ else E) / ℓ.weight (supportDiam y c)
  local_density : ∀ n n' [NeZero n] [NeZero n'], ℓ.n₀ ≤ n → ℓ.n₀ ≤ n' →
    ∀ (y : TorusSite n) (y' : TorusSite n') (W : TorusField n) (W' : TorusField n') (m : ℕ),
      2 * m + 2 < n → 2 * m + 2 < n' → IsCold ℓ.threshold W → IsCold ℓ.threshold W' → FieldsAgreeNear W W' y y' m →
      ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
        (∀ l, BondOffsetInBox m (h l)) → AreUnitVectors X →
        |mixedDeriv (centered f n y) W (fun l => bondFrom y (h l)) X -
            mixedDeriv (centered f n' y') W' (fun l => bondFrom y' (h l)) X| ≤ E / ℓ.weight m
  no_curvature_term : ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions,
    (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) → ∑' cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4),
      secondDerivLimit f cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2) = 0
abbrev ColdResponse (L t : ℕ) : Type :=
  (n : ℕ) → [NeZero n] → TorusSite n → TorusField n → PlaquetteWeight (fineSide L t n) → ℝ
abbrev HullResponse (L t : ℕ) (Ω : Type) : Type := (n : ℕ) → [NeZero n] → TorusSite n →
    TorusField n → (Y : Finset (TorusSite n)) → (Y → Ω) → PlaquetteWeight (fineSide L t n) → ℝ
def centeredResponse {L t : ℕ} (P : ColdResponse L t) (n : ℕ) [NeZero n] (y : TorusSite n) (W : TorusField n)
    (h : PlaquetteWeight (fineSide L t n)) : ℝ := P n y W h - P n y (trivialField n) h
def centeredHullResponse {L t : ℕ} {Ω : Type} (P : ColdResponse L t) (Q : HullResponse L t Ω) (n : ℕ) [NeZero n]
    (y : TorusSite n) (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Ω)
    (h : PlaquetteWeight (fineSide L t n)) : ℝ := Q n y W Y ω h - P n y (trivialField n) h
def responseRemainder {L t : ℕ} [NeZero L] (P : ColdResponse L t) (n : ℕ) [NeZero n] (y : TorusSite n)
    (h : PlaquetteWeight (fineSide L t n)) (W : TorusField n) : ℝ :=
  P n y W h - blockMean L t n y h * P n y W (constOneWeight _)
def centeredRemainder {L t : ℕ} [NeZero L] (P : ColdResponse L t) (n : ℕ) [NeZero n] (y : TorusSite n)
    (h : PlaquetteWeight (fineSide L t n)) (W : TorusField n) : ℝ :=
  responseRemainder P n y h W - responseRemainder P n y h (trivialField n)
def responseMass (ℓ : StepParameters) (t : ℕ) (x : ℝ) (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n →
    (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (Q : HullResponse ℓ.side t Λ.Ω) (n : ℕ) [NeZero n] (y : TorusSite n)
    (W : TorusField n) : ℝ := open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange x) W),
    ∫ ω, Q n y W Y ω (constOneWeight _) * Dq n W Y ω ∂(Measure.pi fun _ : Y => Λ.μ)
def IsLiveState (ℓ : StepParameters) (x : ℝ) {Ω : Type} (Dq : (n : ℕ) → TorusField n →
    (Y : Finset (TorusSite n)) → (Y → Ω) → ℝ) {n : ℕ} [NeZero n] (W : TorusField n)
    (Y : Finset (TorusSite n)) (ω : Y → Ω) : Prop := IsHullState ℓ (clusterRange x) W Y ∧ 0 < Dq n W Y ω
theorem measurableSet_isLiveState {ℓ : StepParameters} {x : ℝ} {Λ : LabelSpace}
    {Dq : (m : ℕ) → TorusField m → (Y : Finset (TorusSite m)) → (Y → Λ.Ω) → ℝ} [NeZero n] (Y : Finset (TorusSite n))
    (h : open Classical in Measurable fun q : TorusField n × (Y → Λ.Ω) =>
      if IsHullState ℓ (clusterRange x) q.1 Y then Dq n q.1 Y q.2 else 0) :
    MeasurableSet {q : TorusField n × (Y → Λ.Ω) | IsLiveState ℓ x Dq q.1 Y q.2} := by
  classical
  have e : {q : TorusField n × (Y → Λ.Ω) | IsLiveState ℓ x Dq q.1 Y q.2} =
      (fun q : TorusField n × (Y → Λ.Ω) =>
        if IsHullState ℓ (clusterRange x) q.1 Y then Dq n q.1 Y q.2 else 0) ⁻¹' Set.Ioi 0 := by
    ext q
    by_cases hq : IsHullState ℓ (clusterRange x) q.1 Y <;> simp [IsLiveState, hq]
  exact e.symm ▸ h measurableSet_Ioi
theorem centeredHullResponse_borel {ℓ : StepParameters} {x : ℝ} {Λ : LabelSpace} {t : ℕ}
    {Dq : (m : ℕ) → TorusField m → (Y : Finset (TorusSite m)) → (Y → Λ.Ω) → ℝ}
    {P : ColdResponse ℓ.side t} {Q : HullResponse ℓ.side t Λ.Ω} [NeZero n]
    (y : TorusSite n) (Y : Finset (TorusSite n)) (h : PlaquetteWeight (fineSide ℓ.side t n))
    (hset : MeasurableSet {q : TorusField n × (Y → Λ.Ω) | IsLiveState ℓ x Dq q.1 Y q.2})
    (hQ : open Classical in Measurable fun q : TorusField n × (Y → Λ.Ω) =>
      if IsLiveState ℓ x Dq q.1 Y q.2 then Q n y q.1 Y q.2 h else 0) :
    open Classical in Measurable fun q : TorusField n × (Y → Λ.Ω) =>
      if IsLiveState ℓ x Dq q.1 Y q.2 then centeredHullResponse P Q n y q.1 Y q.2 h else 0 := by
  let s : Set (TorusField n × (Y → Λ.Ω)) := {q | IsLiveState ℓ x Dq q.1 Y q.2}
  change Measurable (s.indicator (fun q => Q n y q.1 Y q.2 h - P n y (trivialField n) h))
  rw [Set.indicator_sub]; exact hQ.sub (measurable_const.indicator hset)
structure ResponseDecayBounds (ℓ : StepParameters) (t : ℕ) (x : ℝ) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (s : Λ.Ω → ℝ)
    (P : ColdResponse ℓ.side t) (Q : HullResponse ℓ.side t Λ.Ω) : Prop where
  forget : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → IsBlockTorusSide ℓ n' →
    ∀ (U : TorusField n) (U' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Λ.Ω)
      (ω' : Y' → Λ.Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (f : PlaquetteWeight (fineSide ℓ.side t n))
      (f' : PlaquetteWeight (fineSide ℓ.side t n')),
      IsLiveState ℓ x Dq U Y ω → IsLiveState ℓ x Dq U' Y' ω' →
      (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ U U' Y Y' ω ω' y y' m → WeightsAgreeAt ℓ.side t y y' f f' →
      |centeredHullResponse P Q n y U Y ω f - centeredHullResponse P Q n' y' U' Y' ω' f'| ≤
        (1 + siteScore s Y ω y) * Real.exp (-ℓ.decayRate * m) * weightNorm ℓ.side t f
  forget_cold : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → ℓ.n₀ ≤ n' →
    ∀ (U : TorusField n) (U' : TorusField n') (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
      (ω' : (∅ : Finset (TorusSite n')) → Λ.Ω)
      (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (f : PlaquetteWeight (fineSide ℓ.side t n))
      (f' : PlaquetteWeight (fineSide ℓ.side t n')),
      IsLiveState ℓ x Dq U Y ω → IsCold ℓ.threshold U' →
      (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ U U' Y ∅ ω ω' y y' m → WeightsAgreeAt ℓ.side t y y' f f' →
      |centeredHullResponse P Q n y U Y ω f - centeredResponse P n' y' U' f'| ≤
        (1 + siteScore s Y ω y) * Real.exp (-ℓ.decayRate * m) * weightNorm ℓ.side t f
  forget_both_cold : ∀ n n' [NeZero n] [NeZero n'], ℓ.n₀ ≤ n → ℓ.n₀ ≤ n' →
    ∀ (U : TorusField n) (U' : TorusField n') (y : TorusSite n) (y' : TorusSite n') (m : ℕ)
      (f : PlaquetteWeight (fineSide ℓ.side t n)) (f' : PlaquetteWeight (fineSide ℓ.side t n')),
      IsCold ℓ.threshold U → IsCold ℓ.threshold U' → (clusterRange x : ℝ) / 64 ≤ m → 2 * m + 2 < n →
      2 * m + 2 < n' → FieldsAgreeNear U U' y y' m → WeightsAgreeAt ℓ.side t y y' f f' →
      |centeredResponse P n y U f - centeredResponse P n' y' U' f'| ≤
        Real.exp (-ℓ.decayRate * m) * weightNorm ℓ.side t f
structure ResponseSizeBounds (ℓ : StepParameters) (K : ResponseParameters) (t : ℕ) (x : ℝ) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (s : Λ.Ω → ℝ)
    (P : ColdResponse ℓ.side t) (Q : HullResponse ℓ.side t Λ.Ω) : Prop where
  size_cold : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (U : TorusField n), IsCold ℓ.threshold U →
    ∀ f : PlaquetteWeight (fineSide ℓ.side t n), |centeredResponse P n y U f| ≤ K.C₀ * weightNorm ℓ.side t f
  size_hull : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (U : TorusField n)
    (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω), IsLiveState ℓ x Dq U Y ω → ∀ f : PlaquetteWeight (fineSide ℓ.side t n),
    |centeredHullResponse P Q n y U Y ω f| ≤ (K.C₀ + siteScore s Y ω y) * weightNorm ℓ.side t f
end YangMills.Construction.WeightedResponses
end
