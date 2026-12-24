import YangMills.Response.Observables.ColdPartAtTheParameters
import YangMills.Response.Observables.FamiliesOnOneTorus
noncomputable section
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation
namespace WeightedResponses
variable {F : BlockFrame}
def remainderHat (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (y : F.Site F.depth) (W : F.GaugeField F.depth) : ℝ :=
  r y W - r y (fun _ _ => 1)
structure IsTorusRemainder (L : ℕ) (σ δ e e₃ : ℝ) (r : F.Site F.depth → F.GaugeField F.depth → ℝ) : Prop where
  decaying : IsDecayingSiteFamily L σ δ e e₃ r
  agreement : ∀ (y : F.Site F.depth) (W W' : F.GaugeField F.depth) (m k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4)
    (X : Fin k → imaginaryQuaternions), IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y m → k ≤ 2 →
    (∀ l, BondWithinRadius m (h l)) → AreUnitVectors X →
    |bondDeriv (remainderHat r y) W (bondsAt y h) X - bondDeriv (remainderHat r y) W' (bondsAt y h) X| ≤
      e / torusDecayFactor L δ m
attribute [local irreducible] BlockAverages.torusDecayFactor in
theorem IsTorusRemainder.of_le {L : ℕ} {σ δ e e' η₃ : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e (e / η₃) r) (hee : e ≤ e') (hη : 0 < η₃) :
    IsTorusRemainder L σ δ e' (e' / η₃) r := by
  have hG : ∀ u : ℝ, 0 < torusDecayFactor L δ u := torusDecayFactor_positive L δ
  refine ⟨⟨hr.decaying.smooth, hr.decaying.gauge_invariant, fun y W k c X hW h1 h3 hX => ?_⟩,
    fun y W W' m k h X hW hW' hag hk hb hX => ?_⟩
  · refine (hr.decaying.decay y W k c X hW h1 h3 hX).trans ?_
    have : (if k = 3 then e / η₃ else e) ≤ (if k = 3 then e' / η₃ else e') := by
      split_ifs
      · gcongr
      · exact hee
    gcongr
    exact (hG _).le
  · refine (hr.agreement y W W' m k h X hW hW' hag hk hb hX).trans ?_; gcongr
    exact (hG _).le
open Filter Topology in
theorem IsTorusRemainder.bound_at_scale {L : ℕ} {σ δ e η : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e (e / η) r) (he : 0 ≤ e) (hη : 0 < η) {A : ℝ} {B : ℝ → ℝ} (hB : ContinuousAt B e)
    (h : ∀ d, 0 < d → IsTorusRemainder L σ δ d (d / η) r → A ≤ B d) : A ≤ B e := by
  apply ge_of_tendsto (hB.continuousWithinAt : ContinuousWithinAt B (Set.Ioi e) e)
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun d hd => h d (he.trans_lt hd) (hr.of_le (le_of_lt hd) hη)
structure BlockRemainderBounds (T : StepParameters) (e : ℝ)
    (G : F.Cell → AboveFrames F) (V : F.GaugeField F.top) : Prop where
  low_order : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), InClosedBallProduct T.ballRadius η → 1 ≤ k → k ≤ 2 → AreUnitVectors X →
    |bondDeriv (G Y η) V c X| ≤ 2⁻¹ ^ 7 * ((T.L : ℝ) * e) / torusDecayFactor T.L T.decayRate (bondSpan Y c)
  third_order : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (c : Fin 3 → F.Site F.top × Fin 4)
    (X : Fin 3 → imaginaryQuaternions), InClosedBallProduct T.ballRadius η → AreUnitVectors X →
    |bondDeriv (G Y η) V c X| ≤ 2⁻¹ ^ 7 * ((T.L : ℝ) * e / T.η₃) / torusDecayFactor T.L T.decayRate (bondSpan Y c)
/-- The same derivative and comparison estimates are used before and after
recentering a family and rescaling its size. -/
def BlockRemainderEstimates (T : StepParameters) (e : ℝ) (G : F.Cell → AboveFrames F)
    (V V' : F.GaugeField F.top) : Prop :=
    BlockRemainderBounds T e G V ∧
    ∀ (Y : F.Cell) (q k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
      AgreeOnBall (finiteCells F) V (finiteCells F) V' Y Y q → k ≤ 2 → (∀ l, BondWithinRadius q (h l)) →
      AreUnitVectors X → |bondDeriv (G Y 0) V (bondsAt Y h) X - bondDeriv (G Y 0) V' (bondsAt Y h) X| ≤
        2⁻¹ ^ 6 * ((T.L : ℝ) * e) / torusDecayFactor T.L T.decayRate q
def blockRemainderStatementAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x e : ℝ) (f : LocalFamily)
    (F : BlockFrame) (V V' : F.GaugeField F.top) (r : F.Site F.depth → F.GaugeField F.depth → ℝ),
    T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
    IsSmallCurvature (5 / 4 * T.σ) V' → 0 ≤ e → IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r →
    BlockRemainderEstimates T e ((coldHalfLawAt T x f).blockSum r) V V'
def blockRemainderStatement : Prop := EventuallyInParameters blockRemainderStatementAt
end WeightedResponses
end YangMills.Construction
end
