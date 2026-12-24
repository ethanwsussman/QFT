import YangMills.Polymers.Observables.SizeOfASumOfObservablesProof
section
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
noncomputable def flatResponseSum {k : ℕ} (δ : ℝ) (Y : F.Cell) (W : Fin k → LevelForm F F.depth) : ℝ :=
  ∑ y ∈ blockFineSites Y, ∑ b ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F),
    (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ *
      ∏ i, |localAxialGauge (Real.sqrt F.blockSide) y (W i) (b i).1 (b i).2|
end YangMills.Construction.Interpolation

noncomputable section
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
structure IsTransportBounded (s a ρA κ δ C : ℝ) (Ck : ℕ → ℝ) (L m k nss : ℕ) (e : ℕ → ℝ) (f : LocalFamily)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : Prop where
  smooth : ∀ (y : F.Site F.depth) (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
    (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    ContDiffAt ℝ k (jointDisplacement (interpolatedExpansion s a ρA m f y) η V b u c X) 0
  farDecay : ∀ (Y : F.Cell) (j : ℕ) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
    1 ≤ j → j ≤ k → AreUnitVectors X → nss ≤ bondSpan Y c →
    |bondDeriv (interpolatedBlockExpansion s a ρA m f Y η) V c X| ≤
      2⁻¹ ^ 10 * runningMax e j / torusDecayFactor L δ (bondSpan Y c)
  jointDeriv_le : ∀ (y : F.Site F.depth) (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
    1 ≤ l + j → l + j ≤ k → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    |jointMixedDeriv (interpolatedExpansion s a ρA m f y) η V b u c X| ≤ C * runningMax e (l + j) *
      Real.exp (-(2 ^ 7 * κ * cellSetDiameter (insert (enclosingCell y) (chordBondCells b ∪ topBondCells c))))
  blockDeriv_le : ∀ (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    AreUnitVectors X → |bondDeriv (interpolatedBlockExpansion s a ρA m f Y η) V c X| ≤
      (2⁻¹ ^ 9 * e k + Ck k * runningMax e (k - 1)) / torusDecayFactor L δ (bondSpan Y c)
def rateParameters (T : StepParameters) : StepParameters :=
  { T with η₃ := 0, blockIndex := 0, σ := 0, p := 0, Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 }
def TransportBoundsAt (T : StepParameters) (C : ℝ) (Ck : ℕ → ℝ) : Prop := ∀ (x : ℝ) (t k : ℕ) (e : ℕ → ℝ)
    (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ) (η : StepVariable (finiteCells F)),
    T.coupling ≤ x → 3 ≤ k → k ≤ 6 → (∀ j, 0 ≤ e j) → HasBoundedDerivatives T.L t T.n₀ T.σ T.decayRate k e f →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → (∀ b, ‖η b‖ ≤ T.ballRadius) →
    IsTransportBounded s T.a T.chainParams.ρA T.κ T.decayRate C Ck T.L (frameRadius x) k T.blockIndex e f V η
def transportBoundsStatement : Prop :=
  ∃ (C : StepParameters → ℝ) (Ck : StepParameters → ℕ → ℝ), (∀ T, 0 < C T) ∧ (∀ T k, 0 < Ck T k) ∧
    EventuallyInParameters fun T => TransportBoundsAt T (C (rateParameters T)) (Ck (rateParameters T))

def interpolatedEnergy (s a ρA : ℝ) (m : ℕ) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) : ℝ :=
  chartedEnergy a (interpolatedCoords s a ρA m V η) V
def logContourNorm (s a ρA : ℝ) (m : ℕ) (c : F.Site F.top × Fin 4) (η : StepVariable (finiteCells F))
    (V : F.GaugeField F.top) : ℝ := Real.log ‖contourAverage (interpolatedField s a ρA m V η) c‖
def contourHaarGap (s a ρA x : ℝ) (m : ℕ) (c : F.Site F.top × Fin 4) (η : StepVariable (finiteCells F))
    (V : F.GaugeField F.top) : ℝ := haarGap (a * x * ‖contourAverage (interpolatedField s a ρA m V η) c‖)
def interpolatedHaarLogRatio (s a ρA : ℝ) (m : ℕ) (b : FrameChordBond F) (η : StepVariable (finiteCells F))
    (V : F.GaugeField F.top) : ℝ := haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2)
def HasDecayingKernelAt {l j : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (B r : ℝ)
    (P : Finset F.Cell) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top)
    (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) : Prop :=
  ContDiffAt ℝ (l + j : ℕ) (jointDisplacement G η V b u c X) 0 ∧
    |jointMixedDeriv G η V b u c X| ≤ B * Real.exp (-(r * cellSetDiameter (P ∪ chordBondCells b ∪ topBondCells c)))
structure HasInterpolationKernels (s a ρA κ κ₂ rE x : ℝ) (m : ℕ) (K : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : Prop where
  analytic : ∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (interpolatedFrame s a ρA m b) V
  frame_deriv : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖bondDeriv (interpolatedFrame s a ρA m b) V c X‖ ≤
      K k * Real.exp (-(κ₂ * bondListDistance (enclosingCell b.1) c))
  energy : ∀ (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions), 2 ≤ l → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    HasDecayingKernelAt (interpolatedEnergy s a ρA m) (D l j) rE ∅ η V b u c X
  logContour : ∀ (c₀ : F.Site F.top × Fin 4) (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions), 1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    HasDecayingKernelAt (logContourNorm s a ρA m c₀) (D l j) (2 ^ 8 * κ) {c₀.1} η V b u c X
  gap : ∀ (c₀ : F.Site F.top × Fin 4) (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions), 1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    HasDecayingKernelAt (contourHaarGap s a ρA x m c₀) (D l j) (2 ^ 8 * κ) {c₀.1} η V b u c X
  haar : ∀ (b₀ : FrameChordBond F) (l j : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions), 1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    HasDecayingKernelAt (interpolatedHaarLogRatio s a ρA m b₀) (D l j) (2 ^ 8 * κ)
      {enclosingCell b₀.1.1} η V b u c X
def interpolationKernelBoundsAt (T : StepParameters) (K : ℕ → ℝ) (D : ℕ → ℕ → ℝ) : Prop := ∀ (x : ℝ) (t : ℕ)
    (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ) (η : StepVariable (finiteCells F)), T.coupling ≤ x →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → (∀ b, ‖η b‖ ≤ T.ballRadius) →
    HasInterpolationKernels s T.a T.chainParams.ρA T.κ T.chainParams.κ₂ T.chainParams.δ₂ x (frameRadius x) K D V η
def interpolationKernelBoundsStatement : Prop :=
  ∃ (K : StepParameters → ℕ → ℝ) (D : StepParameters → ℕ → ℕ → ℝ), (∀ T k, 0 < K T k) ∧ (∀ T l j, 0 < D T l j) ∧
    EventuallyInParameters fun T => interpolationKernelBoundsAt T (K (rateParameters T)) (D (rateParameters T))

section
open scoped Topology
open YangMills.Construction.IteratedDerivative
def cellChordBonds (Y : F.Cell) : Finset (FrameChordBond F) := Finset.univ.filter fun b => enclosingCell b.1.1 = Y
def cellExponentRotatedEvalStatement : Prop :=
  (∀ (F : BlockFrame) (s a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F))
    (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (rotatedEval (interpolatedEnergy s a ρA m) V c X) (v • η, 0)) →
    rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X =ᶠ[𝓝 (η, 0)] fun p =>
      x * rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y) p -
      (∑ c₀ ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
        (rotatedEval (contourHaarGap s a ρA x m c₀) V c X p - haarGap (a * x))) -
      ∑ b ∈ cellChordBonds Y, rotatedEval (interpolatedHaarLogRatio s a ρA m b) V c X p) ∧
  ∀ (F : BlockFrame) (s a ρA : ℝ) (m k : ℕ) (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (b : FrameChordBond F) (e : EuclideanSpace ℝ (Fin 3)),
    DifferentiableAt ℝ (rotatedEval (interpolatedEnergy s a ρA m) V c X) (0, τ) →
    interpolatedSlope s a ρA m b.1 (toImaginary e) (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V) =
      fderiv ℝ (rotatedEval (interpolatedEnergy s a ρA m) V c X) (0, τ) (Pi.single b e, 0)
end

structure InterpolatedPartsSmooth (s a ρA ρ x : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop where
  sum_eq : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
    interpolatedExponent s a ρA x m V η = ∑ Y ∈ finiteCells F, interpolatedBlockExponent s a ρA x m Y V η
  smooth : ∀ (order : ℕ) (Y : F.Cell) (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ ≤ ρ) →
    ContDiffAt ℝ order (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      interpolatedBlockExponent s a ρA x m Y (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V) q.2) (0, η)
def InterpolatedPartsSmoothAt (P : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (F : BlockFrame)
    (V : F.GaugeField F.top) (s : ℝ), P.coupling ≤ x → IsCubicTopTorus P.L t P.n₀ F → IsSmallCurvature
    (5 / 4 * P.σ) V → 0 ≤ s → s ≤ 1 → InterpolatedPartsSmooth s P.a P.chainParams.ρA P.ballRadius x (frameRadius x) V
def interpolatedPartsSmoothStatement : Prop := EventuallyInParameters InterpolatedPartsSmoothAt

variable {ι α : Type*}
/-- A set covered by fixed anchors and input cells inherits a partition estimate
whenever the chosen radius bounds distances between the anchors and the assigned cells. -/
theorem sum_basis_choices_le (d : ι → ι → ℕ) (hz : ∀ x, d x x = 0)
    (hsym : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z) {p : ℕ} (T : Finset α)
    (cl : α → ι) (pc : Fin p → ι) (A P : Finset ι) (hP : ∀ u ∈ P, u ∈ A ∨ ∃ i, pc i = u)
    (c : OrderedFinpartition p) (v : Fin c.length → α → ℝ) (M : ℕ → ℝ) (hM : ∀ q, 0 ≤ M q)
    {R r₀ r₁ Cs : ℝ} (a : ℕ) (radius : (Fin c.length → ι) → ℕ)
    (hpair : ∀ z : Fin c.length → ι, ∀ x, x ∈ A ∨ (∃ i, z i = x) → ∀ y, y ∈ A ∨ (∃ i, z i = y) → d x y ≤ a * radius z)
    (hr₀ : 0 ≤ r₀) (h1 : (a : ℝ) * r₀ ≤ r₁) (h2 : 4 * r₀ ≤ R)
    (hv : ∀ (m : Fin c.length) (n : α) (q : Fin (c.partSize m)),
      |v m n| ≤ M (c.partSize m) * Real.exp (-(R * d (cl n) (pc (c.emb m q)))))
    (hs : ∀ z, ∑ n ∈ T, Real.exp (-(R / 2 * d (cl n) z)) ≤ Cs) :
    ∑ n ∈ Fintype.piFinset fun _ : Fin c.length => T, (∏ m, |v m (n m)|) * Real.exp (-(r₁ * radius (cl ∘ n))) ≤
      (∏ m, M (c.partSize m)) * Cs ^ c.length * Real.exp (-(r₀ * (P.sup fun u => P.sup fun u' => d u u' : ℕ))) := by
  -- Pay for the displacement of each input by spending half its decay
  -- before summation.  The remaining factors then sum independently.
  let E (m : Fin c.length) (n : α) := Finset.univ.sup fun q : Fin (c.partSize m) => d (cl n) (pc (c.emb m q))
  let g (m : Fin c.length) (n : α) := |v m n| * Real.exp (2 * r₀ * E m n)
  have hg (m : Fin c.length) : ∑ n ∈ T, g m n ≤ M (c.partSize m) * Cs := by
    let q₀ : Fin (c.partSize m) := ⟨0, c.partSize_pos m⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs (pc (c.emb m q₀))) (hM _))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ => ?_
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨q₀, Finset.mem_univ _⟩
      (fun q : Fin (c.partSize m) => d (cl n) (pc (c.emb m q)))
    have hmax : E m n = d (cl n) (pc (c.emb m q)) := hq
    have hbase : d (cl n) (pc (c.emb m q₀)) ≤ E m n :=
      Finset.le_sup (f := fun j => d (cl n) (pc (c.emb m j))) (Finset.mem_univ q₀)
    refine (mul_le_mul_of_nonneg_right (hv m n q) (Real.exp_pos _).le).trans ?_
    rw [← hmax, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (hM _); apply Real.exp_le_exp.mpr
    have hb : (d (cl n) (pc (c.emb m q₀)) : ℝ) ≤ E m n := by exact_mod_cast hbase
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (E m n)),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ R by linarith)]
  let D := P.sup fun u => P.sup fun v => d u v
  have hsum : ∑ n ∈ Fintype.piFinset (fun _ : Fin c.length => T),
      ∏ m, g m (n m) ≤ (∏ m, M (c.partSize m)) * Cs ^ c.length := by
    rw [← Finset.prod_univ_sum]
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun m _ => Finset.sum_nonneg fun n (_ : n ∈ T) => show 0 ≤ g m n from
          mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (fun m _ => hg m)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-(r₀ * D))).le); rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_; let Δ m := E m (n m)
  have hD : D ≤ a * radius (cl ∘ n) + 2 * ∑ m, Δ m := by
    have hclose (u) (hu : u ∈ P) : ∃ x, (x ∈ A ∨ ∃ m, cl (n m) = x) ∧ d u x ≤ ∑ m, Δ m := by
      rcases hP u hu with h | ⟨i, rfl⟩
      · exact ⟨u, Or.inl h, by rw [hz]; exact Nat.zero_le _⟩
      · refine ⟨cl (n (c.index i)), Or.inr ⟨_, rfl⟩, ?_⟩; rw [hsym]
        have hi : d (cl (n (c.index i))) (pc i) ≤ Δ (c.index i) := by
          have h := Finset.le_sup (f := fun q : Fin (c.partSize (c.index i)) =>
            d (cl (n (c.index i))) (pc (c.emb (c.index i) q))) (Finset.mem_univ (c.invEmbedding i))
          simpa only [Δ, E, c.emb_invEmbedding i] using h
        exact hi.trans (Finset.single_le_sum (f := Δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    refine Finset.sup_le fun u hu => Finset.sup_le fun v hv => ?_
    obtain ⟨x, hx, hux⟩ := hclose u hu
    obtain ⟨y, hy, hvy⟩ := hclose v hv; have hxy := hpair (cl ∘ n) x hx y hy
    rw [hsym v y] at hvy
    have h₁ := htri u x v
    have h₂ := htri x y v; omega
  simp only [g, Finset.prod_mul_distrib, ← Real.exp_sum, mul_assoc, ← Real.exp_add, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hd : (D : ℝ) ≤ a * (radius (cl ∘ n) : ℝ) + 2 * ∑ m, (E m (n m) : ℝ) := by exact_mod_cast hD
  nlinarith only [mul_le_mul_of_nonneg_left hd hr₀,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (radius (cl ∘ n)))]

noncomputable def segmentEnd (star : Bool) : ℝ := if star then 0 else 1
theorem interpolatedFrame_segmentEnd (e : Bool) (a A : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4)
    (V : F.GaugeField F.top) : interpolatedFrame (segmentEnd e) a A m b V = stepFrame e a A m b V := by
  cases e <;> simp [interpolatedFrame, segmentEnd]
theorem interpolatedCoords_segmentEnd (e : Bool) (a A : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) :
    interpolatedCoords (segmentEnd e) a A m V η = coordsAboveFrame e a A m V η := funext fun z => funext fun i => by
  simp only [interpolatedCoords, coordsAboveFrame, interpolatedFrame_segmentEnd]
theorem interpolatedField_segmentEnd (e : Bool) (a A : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : interpolatedField (segmentEnd e) a A m V η = fieldAboveFrame e a A m V η := by
  simp only [interpolatedField, fieldAboveFrame, interpolatedCoords_segmentEnd]
theorem interpolatedExpansion_segmentEnd (e : Bool) (a A : ℝ) (m : ℕ) (f : LocalFamily)
    (y : F.Site F.depth) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) :
    interpolatedExpansion (segmentEnd e) a A m f y η V = centredExpansion e a A m f y η V := by
  simp only [interpolatedExpansion, centredExpansion, interpolatedField_segmentEnd]
theorem interpolatedExponent_segmentEnd (e : Bool) (a A x : ℝ) (m : ℕ) (f : LocalFamily)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    interpolatedExponent (segmentEnd e) a A x m V η = stepExponent e a A x m f 0 V η := by
  simp only [interpolatedExponent, stepExponent, interpolatedCoords_segmentEnd,
    interpolatedField_segmentEnd, zero_mul, sub_zero]
theorem familyLawExponent_segmentEnd (e : Bool) (a A x : ℝ) (m : ℕ) (f : LocalFamily)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    familyLawExponent (segmentEnd e) a A x m f V η = stepExponent e a A x m f 1 V η := by
  have h := interpolatedExponent_segmentEnd e a A x m f V η; simp only [stepExponent, zero_mul, sub_zero] at h
  simp only [familyLawExponent, stepExponent, one_mul, interpolatedExpansion_segmentEnd, h]
theorem interpolatedBlockExponent_segmentEnd (e : Bool) (a A x : ℝ) (m : ℕ) (Y : F.Cell)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    interpolatedBlockExponent (segmentEnd e) a A x m Y V η = cellExponent e a A x m Y V η := by
  simp only [interpolatedBlockExponent, cellExponent, interpolatedCoords_segmentEnd, interpolatedField_segmentEnd]
end YangMills.Construction.Interpolation

namespace YangMills.Construction.DerivativeInterpolation
open BlockAverages ColdStepAtMirrorFrames
/-- Uniform third-order control on the larger small-curvature region. -/
def ThirdDerivativeControl {F : BlockFrame} (G : F.GaugeField F.top → ℝ) (u M : ℝ) : Prop :=
  ∀ V, IsSmallCurvature u V → ContDiffThreeAlongBonds G V ∧
    ∀ (b : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions),
      AreUnitVectors X → |bondDeriv G V b X| ≤ M

/-- Compare the derivatives on a smaller curvature region, leaving room for the line tests. -/
def BondDerivativeDifferenceBound (C : ℝ) : Prop :=
  ∀ {F F' : BlockFrame} {G : F.GaugeField F.top → ℝ} {G' : F'.GaugeField F'.top → ℝ}
    {Y : F.Cell} {Y' : F'.Cell} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {r k : ℕ} {h : Fin k → (Fin 4 → ℤ) × Fin 4} {X : Fin k → imaginaryQuaternions}
    {u w τ M₀ M₃ : ℝ}, k ≤ 2 → 0 < τ → u + 8 * τ ≤ w → 0 < M₀ → 0 ≤ M₃ →
    IsSmallCurvature u V → IsSmallCurvature u V' → AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r →
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    ThirdDerivativeControl G w M₃ → ThirdDerivativeControl G' w M₃ →
    (∀ W W', IsSmallCurvature w W → IsSmallCurvature w W' →
      AgreeOnBall (finiteCells F) W (finiteCells F') W' Y Y' r → |G W - G' W'| ≤ M₀) →
    |bondDeriv G V (bondsAt Y h) X - bondDeriv G' V' (bondsAt Y' h) X| ≤
      C * (M₀ / τ ^ k + M₀ ^ (1 - (k : ℝ) / 3) * M₃ ^ ((k : ℝ) / 3))

def DerivDiffLeOfCloseAlongLines : Prop := ∃ C : ℝ, 0 < C ∧ BondDerivativeDifferenceBound C

/-- With a common envelope for the values and third derivatives, interpolation
loses at most a factor of three in the decay rate. -/
theorem bondDeriv_difference_of_agreement {F F' : BlockFrame} {σ κ C A : ℝ}
    {G : F.GaugeField F.top → ℝ} {G' : F'.GaugeField F'.top → ℝ}
    {Y : F.Cell} {Y' : F'.Cell} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {r k : ℕ} {h : Fin k → (Fin 4 → ℤ) × Fin 4} {X : Fin k → imaginaryQuaternions}
    (hTw : BondDerivativeDifferenceBound C) (hC : 0 < C) (hσ : 0 < σ) (hκ : 0 < κ) (hA : 0 < A) (hk₂ : k ≤ 2)
    (hV : IsSmallCurvature (9 / 8 * σ) V) (hV' : IsSmallCurvature (9 / 8 * σ) V')
    (hag : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r)
    (hbox : ∀ l, BondWithinRadius r (h l)) (hX : AreUnitVectors X)
    (h₃ : ThirdDerivativeControl G (5 / 4 * σ) A) (h₃' : ThirdDerivativeControl G' (5 / 4 * σ) A)
    (hval : ∀ W W', IsSmallCurvature (5 / 4 * σ) W → IsSmallCurvature (5 / 4 * σ) W' →
      AgreeOnBall (finiteCells F) W (finiteCells F') W' Y Y' r → |G W - G' W'| ≤ A * Real.exp (-(κ * r / 2 ^ 7))) :
    |bondDeriv G V (bondsAt Y h) X - bondDeriv G' V' (bondsAt Y' h) X| ≤
      C * (A * (1 + 64 / σ + (64 / σ) ^ 2) + A) * Real.exp (-(κ / 384 * r)) := by
  have hQ : 1 / (σ / 64) ^ k ≤ 1 + 64 / σ + (64 / σ) ^ 2 := by
    rw [one_div, ← inv_pow, inv_div]; have h64 : 0 < 64 / σ := by positivity
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals norm_num <;> nlinarith [sq_nonneg (64 / σ)]
  let E := Real.exp (-(κ * r / 2 ^ 7))
  have hE : 0 < E := Real.exp_pos _
  have hpow (t : ℝ) (ht : (1 : ℝ) / 3 ≤ t) : E ^ t ≤ Real.exp (-(κ / 384 * r)) := by
    unfold E; rw [← Real.exp_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ κ * r by positivity)]
  refine (hTw (τ := σ / 64) (u := 9 / 8 * σ) (w := 5 / 4 * σ) hk₂ (by positivity) (by linarith)
    (mul_pos hA hE) hA.le hV hV' hag hbox hX h₃ h₃' hval).trans ?_
  rw [mul_assoc C]; refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [add_mul]; refine add_le_add ?_ ?_
  · have he : E ≤ Real.exp (-(κ / 384 * r)) := by simpa only [Real.rpow_one] using hpow 1 (by norm_num)
    rw [show A * E / (σ / 64) ^ k = A * (1 / (σ / 64) ^ k) * E by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hQ hA.le) he hE.le (by positivity)
  · rw [Real.mul_rpow hA.le hE.le, mul_right_comm, ← Real.rpow_add hA, sub_add_cancel, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hpow _ (by linarith [(show (k : ℝ) ≤ 2 by exact_mod_cast hk₂)])) hA.le
end YangMills.Construction.DerivativeInterpolation

open scoped Interval
open Set MeasureTheory
namespace YangMills.Construction.IteratedDerivative.ParametricIntegral
open ColdStepAtMirrorFrames.GibbsMeanDerivatives
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem mem_Icc_of_mem_uIoc {t : ℝ} (h : t ∈ Ι (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at h; exact Ioc_subset_Icc_self h
/-- Every derivative on a compact family of slices admits the same local
bound. The weight only has to be continuous in the integration variable. -/
theorem integral_jets {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q]
    [BorelSpace Q] {K : Set Q} (hK : IsCompact K) {μ : Measure Q} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ K) {M : Q → ℝ} (hM : Continuous M) {n : ℕ}
    (A : E × Q → ℝ) (x : E) (hA : ∀ t ∈ K, ContDiffAt ℝ n A (x, t)) :
    ContDiffAt ℝ n (fun y => ∫ t, M t • A (y, t) ∂μ) x ∧ Integrable (fun t => M t • A (x, t)) μ ∧
    ∀ j, j ≤ n → ∀ v : Fin j → E,
      iteratedFDeriv ℝ j (fun y => ∫ t, M t • A (y, t) ∂μ) x v =
        ∫ t, M t • iteratedFDeriv ℝ j (fun y => A (y, t)) x v ∂μ := by
  obtain ⟨r, C, hr, hc, hd⟩ := ScaleDerivatives.exists_uniform_jet_bound A x K hK hA
  have hbound : Integrable (fun t => ‖M t‖ * C) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact (hM.norm.mul continuous_const).continuousOn.integrableOn_compact hK
  have hs t (ht : t ∈ K) j (hj : j ≤ n) y (hy : y ∈ Metric.ball x r) : ContDiffAt ℝ j (fun y => A (y, t)) y :=
    (((hd t ht).1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by exact_mod_cast hj))
  have hint := contDiffOn_integral_of_integrable_bound μ (Metric.isOpen_ball (x := x) (ε := r)) _ hbound n ℝ
    (fun y t => M t • A (y, t)) (fun y hy => ?_) (hμ.mono fun t ht => (hd t ht).1.const_smul (M t)) ?_
  · have h0 := hint.2 x (Metric.mem_ball_self hr)
    refine ⟨hint.1.contDiffAt (Metric.ball_mem_nhds _ hr), ?_, fun j hj v => ?_⟩
    · simpa only [iteratedFDeriv_zero_apply] using (h0 0 (Nat.zero_le _) 0).1
    refine (h0 j hj v).2.trans (integral_congr_ae (hμ.mono fun t ht => ?_))
    dsimp only
    rw [iteratedFDeriv_const_smul_apply' (hs t ht j hj x (Metric.mem_ball_self hr))] <;> rfl
  · rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact (hM.continuousOn.smul (hc y hy)).aestronglyMeasurable hK.measurableSet
  · filter_upwards [hμ] with t ht j hj y hy
    rw [iteratedFDeriv_const_smul_apply' (hs t ht j hj y hy), norm_smul]
    exact mul_le_mul_of_nonneg_left ((hd t ht).2 j hj y hy) (norm_nonneg _)

theorem interval_jets (n : ℕ) {M : ℝ → ℝ} (hM : Continuous M) (A : ℝ × E → ℝ) (x : E) (hA : ∀ t ∈ Icc
    (0 : ℝ) 1, ContDiffAt ℝ n A (t, x)) : ContDiffAt ℝ n (fun y => ∫ t in (0 : ℝ)..1, M t • A (t, y)) x ∧
    ∀ j, j ≤ n → ∀ v : Fin j → E, iteratedFDeriv ℝ j (fun y => ∫ t in (0 : ℝ)..1, M t • A (t, y)) x v =
    ∫ t in (0 : ℝ)..1, M t • iteratedFDeriv ℝ j (fun y => A (t, y)) x v := by
  have h := integral_jets (μ := volume.restrict (Ioc (0 : ℝ) 1)) (n := n) isCompact_Icc
    ((ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht)
    hM (fun p : E × ℝ => A p.swap) x (fun t ht =>
      (hA t ht).comp (x, t) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
  simpa only [intervalIntegral.integral_of_le zero_le_one] using! And.intro h.1 h.2.2

theorem contDiffAt_weighted_parametric_integral (n : ℕ) {M : ℝ → ℝ} (hM : Continuous M)
    (A : ℝ × E → ℝ) (x : E) (hA : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n A (t, x)) :
    ContDiffAt ℝ n (fun y => ∫ t in (0 : ℝ)..1, M t • A (t, y)) x := (interval_jets n hM A x hA).1

theorem contDiffAt_parametric_integral (n : ℕ) (A : ℝ × E → ℝ) (x : E)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n A (t, x)) : ContDiffAt ℝ n (fun y => ∫ t in (0 : ℝ)..1, A (t, y)) x := by
  simpa only [one_smul] using contDiffAt_weighted_parametric_integral n (M := fun _ => 1) continuous_const A x hA

end YangMills.Construction.IteratedDerivative.ParametricIntegral
end

namespace YangMills.Construction.IteratedDerivative
open BlockAverages ColdStepAtMirrorFrames Interpolation
namespace MixedDerivAlong
variable {F : BlockFrame}
private theorem separate_blocks {l k : ℕ} (i : Fin l) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd l j := fun e => absurd (congrArg Fin.val e) (by simp; omega)

theorem jointMixedDeriv_eq_derivAlong (h : DerivAlongRulesHold) (V : F.GaugeField F.top)
    (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (η : StepVariable (finiteCells F)) (k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (l : ℕ)
    (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (hq : ContDiffAt ℝ ((l + k : ℕ) : WithTop ℕ∞) (rotatedEval G V c X) (η, 0)) :
    jointMixedDeriv G η V b u c X = derivAlong (rotatedEval G V c X)
      (pointDirections b u ++ parameterDirections _ _ (parameterBasis k)) (η, 0) := by
  rw [jointMixedDeriv, jointDisplacement_eq_comp,
    iteratedFDeriv_affine_apply h (rotatedEval G V c X) (paramEmbed (k := k) b u) (η, 0) 0 (n := l + k) _
      (by simpa using hq),
    map_zero, add_zero, (h.1 _ ℝ).iteratedFDeriv_eq _ _ _ _ hq]
  congr 1; rw [List.ofFn_add]; congr 1
  · have cast_eq (i : Fin l) (hle : l ≤ l + k) : Fin.castLE hle i = Fin.castAdd k i := rfl
    have left {i j : Fin l} : Fin.castAdd k i = Fin.castAdd k j ↔ i = j := (Fin.castAdd_injective _ _).eq_iff
    refine List.ofFn_inj.2 (funext fun i => Prod.ext ?_ (funext fun j => ?_))
    · simp [paramEmbed_fst, Pi.single_apply, cast_eq, left, ite_smul, variableDirection]
    · simp [paramEmbed, cast_eq, Pi.single_eq_of_ne (separate_blocks i j).symm, variableDirection]
  · have right {i j : Fin k} : Fin.natAdd l i = Fin.natAdd l j ↔ i = j := (Fin.natAdd_injective _ _).eq_iff
    simp only [parameterDirections, parameterBasis, List.map_ofFn]
    refine List.ofFn_inj.2 (funext fun i => Prod.ext ?_ (funext fun j => ?_))
    · simp [paramEmbed_fst, Pi.single_apply, separate_blocks]
    · simp [paramEmbed, Pi.single_apply, right]
end MixedDerivAlong
end YangMills.Construction.IteratedDerivative

namespace YangMills.Construction.GibbsInterpolation
open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames
noncomputable def interpolatedGibbsMean {ι : Type} {k : ℕ} (μ : Measure (BondField ι))
    (A R H : (Fin k → ℝ) × BondField ι → ℝ) (v : ℝ) (τ : Fin k → ℝ) : ℝ :=
  gibbsMean μ (fun η => A (τ, η) - v * R (τ, η)) fun η => H (τ, η)
def InterpolatedGibbsMeanSmooth : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ) (ρ : ℝ) (μ : Measure (BondField ι)) [IsFiniteMeasure μ]
    (A R H : (Fin k → ℝ) × BondField ι → ℝ), μ ≠ 0 → (∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ ρ) → (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) →
      ContDiffAt ℝ 3 A (0, η) ∧ ContDiffAt ℝ 3 R (0, η) ∧ ContDiffAt ℝ 3 H (0, η)) →
    ContDiffAt ℝ 3 (fun τ => ∫ v in (0 : ℝ)..1, interpolatedGibbsMean μ A R H v τ) 0 ∧
      ∀ j, j ≤ 3 → ∀ w : Fin j → Fin k → ℝ,
        ContinuousOn (fun v => iteratedFDeriv ℝ j (interpolatedGibbsMean μ A R H v) 0 w) (Set.Icc (0 : ℝ) 1) ∧
        iteratedFDeriv ℝ j (fun τ => ∫ v in (0 : ℝ)..1, interpolatedGibbsMean μ A R H v τ) 0 w =
          ∫ v in (0 : ℝ)..1, iteratedFDeriv ℝ j (interpolatedGibbsMean μ A R H v) 0 w

open Topology
namespace SliceLemmas
variable {k : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
private theorem continuousOn_iteratedFDeriv_slice {F : (Fin k → ℝ) × Q → ℝ} {K : Set Q}
    (hF : ∀ q ∈ K, ContDiffAt ℝ 3 F (0, q)) {j : ℕ} (hj : j ≤ 3) (w : Fin j → Fin k → ℝ) :
    ContinuousOn (fun q => iteratedFDeriv ℝ j (fun t => F (t, q)) 0 w) K := by
  have h1 : ContinuousOn (fun q : Q => iteratedFDeriv ℝ j F (0, q)) K := fun q hq =>
    ((hF q hq).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).comp_continuousWithinAt
      (f := fun q' : Q => (0, q')) (by fun_prop)
  have h2 : ContinuousOn (fun q : Q => iteratedFDeriv ℝ j F (0, q) fun i => (w i, (0 : Q))) K :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ fun i => (w i, (0 : Q))).continuous.comp_continuousOn h1
  -- Fixing the second argument inserts the first coordinate direction in every slot.
  exact h2.congr fun q hq => congrArg (fun A => A w)
    (ScaleDerivatives.iteratedFDeriv_comp_continuousAffineMap (f := F) (x := 0)
      ((ContinuousAffineMap.id ℝ (Fin k → ℝ)).prod (ContinuousAffineMap.const ℝ (Fin k → ℝ) q)) (hF q hq) hj)
end SliceLemmas
open SliceLemmas IteratedDerivative.ParametricIntegral in
theorem interpolatedGibbsMeanSmooth : InterpolatedGibbsMeanSmooth := by
  intro ι _ k ρ μ _ A R H hμ0 hμ hsm; let K : Set (BondField ι) := {η | ∀ b, ‖η b‖ ≤ ρ}
  have hK : IsCompact K := isCompact_bondField_le ρ
  let P (z : (Fin k → ℝ) × ℝ) := interpolatedGibbsMean μ A R H z.2 z.1
  have hPs (v) (_ : v ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 P (0, v) := by
    let π (z : ((Fin k → ℝ) × ℝ) × BondField ι) := (z.1.1, z.2)
    let W (z : ((Fin k → ℝ) × ℝ) × BondField ι) := Real.exp (-(A (π z) - z.1.2 * R (π z)))
    have lift {G : (Fin k → ℝ) × BondField ι → ℝ} {η} (hg : ContDiffAt ℝ 3 G (0, η)) :
        ContDiffAt ℝ 3 (fun z => G (π z)) ((0, v), η) :=
      hg.comp _ (f := π) (by unfold π; fun_prop)
    have hW η (hη : η ∈ K) : ContDiffAt ℝ 3 W ((0, v), η) :=
      ((lift (hsm η hη).1).sub ((contDiffAt_snd.comp _ contDiffAt_fst).mul (lift (hsm η hη).2.1))).neg.exp
    have hd := integral_jets hK (μ := μ) hμ (M := fun _ => 1) continuous_const (n := 3) W (0, v) hW
    have hn := integral_jets hK (μ := μ) hμ (M := fun _ => 1) continuous_const (n := 3)
      (fun z => H (π z) * W z) (0, v) fun η hη => (lift (hsm η hη).2.2).mul (hW η hη)
    simp only [one_smul] at hd hn
    letI : NeZero μ := ⟨hμ0⟩
    exact hn.1.div hd.1 (integral_exp_pos (f := fun η => -(A (0, η) - v * R (0, η))) hd.2.1).ne'
  have h := interval_jets 3 (M := fun _ => 1) continuous_const (fun z => P z.swap) 0
    (fun v hv => (hPs v hv).comp (v, (0 : Fin k → ℝ)) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
  simp only [one_smul] at h; exact ⟨h.1, fun j hj w => ⟨continuousOn_iteratedFDeriv_slice hPs hj w, h.2 j hj w⟩⟩
end YangMills.Construction.GibbsInterpolation

namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative Interpolation
namespace ColdStepAtMirrorFrames.ExponentBoundsAux
theorem rayGradientSum_univ {ι B T : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (f : (ι → B) × T → ℝ) (η : ι → B)
    (h : ∀ v ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) f (v • η, 0)) :
    rayGradientSum f Finset.univ (η, 0) = f (η, 0) - f (0, 0) := by
  have hs (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 f (v • (η, 0)) := by
    simpa only [Prod.smul_mk, smul_zero] using (h v hv).of_le (show (1 : WithTop ℕ∞) ≤ (2 : ℕ) by norm_num)
  have he := RayGradient.integral_fderiv_ray hs
  have hint := RayGradient.intervalIntegrable_fderiv_ray hs; simp only [Prod.smul_mk, smul_zero] at he hint
  change _ = f (η, 0) - f 0; rw [← he]
  show ∑ b : ι, ∫ v in (0 : ℝ)..1, fderiv ℝ f (v • η, (0 : T)) (Pi.single b (η b), 0) = _
  rw [← intervalIntegral.integral_finsetSum (fun b _ => hint _)]
  refine intervalIntegral.integral_congr fun v _ => ?_
  show ∑ b : ι, fderiv ℝ f (v • η, (0 : T)) (Pi.single b (η b), 0) = fderiv ℝ f (v • η, (0 : T)) (η, 0)
  rw [← map_sum, RayGradient.sum_single_inl]
theorem sum_fiberwise_filter {α β : Type} (S : Finset α) (T : Finset β) (g : α → β) (hg : ∀ a ∈ S, g a ∈ T)
    (w : α → ℝ) (inst : ∀ y, DecidablePred fun a => g a = y) :
    ∑ y ∈ T, ∑ a ∈ @Finset.filter _ (fun a => g a = y) (inst y) S, w a = ∑ a ∈ S, w a := by
  rw [← Finset.sum_fiberwise_of_maps_to hg w]; refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_congr (by ext a; simp [Finset.mem_filter]) fun _ _ => rfl
end ColdStepAtMirrorFrames.ExponentBoundsAux
namespace Interpolation
theorem leftTranslate_empty_bond_list {F : BlockFrame} {j : ℕ} (c : Fin 0 → F.Site j × Fin 4)
    (X : Fin 0 → imaginaryQuaternions) (τ : Fin 0 → ℝ) (V : F.GaugeField j) :
    leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V = V := funext fun y => funext fun i => by
  simp [leftTranslate, ColdStepAtMirrorFrames.bondSpread, BlockAverages.expUnit_at_zero]
theorem interpolatedExponent_eq_sum_of_kernels {F : BlockFrame} (hER : cellExponentRotatedEvalStatement) [Fintype F.Cell] {s a ρA ρ x κ κ₂ rE : ℝ}
    {m : ℕ} {K : ℕ → ℝ} {D : ℕ → ℕ → ℝ} {V : F.GaugeField F.top} (hne : Nonempty ↥(chordBonds (finiteCells F)))
    (hker : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → HasInterpolationKernels s a ρA κ κ₂ rE x m K D V η)
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < ρ) :
    interpolatedExponent s a ρA x m V η = ∑ Y, interpolatedBlockExponent s a ρA x m Y V η := by
  have hX0 : AreUnitVectors (Fin.elim0 : Fin 0 → imaginaryQuaternions) := fun i => i.elim0
  obtain ⟨f, hf⟩ := @_root_.exists_eq _ (rotatedEval (interpolatedEnergy s a ρA m) V
      (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4) (Fin.elim0 : Fin 0 → imaginaryQuaternions))
  have hsm (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : ContDiffAt ℝ (n : WithTop ℕ∞) f (v • η, 0) := by
    have hv' (b) : ‖(v • η) b‖ ≤ ρ := (RayGradient.norm_smul_le_of_mem_unitInterval hv (η b)).trans (hη b).le
    rw [hf]
    exact MixedDerivAlong.contDiffAt_rotatedEval n V _ (v • η) Fin.elim0 Fin.elim0 hne (fun l b u hl hu =>
      ((hker _ hv').energy l 0 b u Fin.elim0 Fin.elim0 hl hu hX0).1)
  have hrow (Y : F.Cell) : interpolatedBlockExponent s a ρA x m Y V η = x * rayGradientSum f (cellChordBonds Y) (η, 0) -
        (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
          haarGapExcess a x (interpolatedField s a ρA m V η) c) -
        ∑ b ∈ cellChordBonds Y, haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2) := by
    have h := (hER.1 F s a ρA x m Y V η 0 Fin.elim0 Fin.elim0 fun v hv => by
      exact hf ▸ hsm v hv 1).self_of_nhds
    rw [← hf] at h
    simp only [rotatedEval, leftTranslate_empty_bond_list, contourHaarGap, interpolatedHaarLogRatio] at h
    exact h
  have sum_chords (w : FrameChordBond F → ℝ) : ∑ Y : F.Cell, ∑ b ∈ cellChordBonds Y, w b = ∑ b, w b := by
    exact ColdStepAtMirrorFrames.ExponentBoundsAux.sum_fiberwise_filter Finset.univ Finset.univ
      (fun b : FrameChordBond F => (enclosingCell b.1.1 : F.Cell)) (fun _ _ => Finset.mem_univ _) w _
  have g1 : ∑ Y : F.Cell, rayGradientSum f (cellChordBonds Y) (η, 0) = f (η, 0) - f (0, 0) := by
    rw [← ColdStepAtMirrorFrames.ExponentBoundsAux.rayGradientSum_univ f η (fun v hv => hsm v hv 2)]
    unfold rayGradientSum; exact sum_chords _
  have g2 : ∑ Y : F.Cell, ∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
    haarGapExcess a x (interpolatedField s a ρA m V η) c = ∑ c ∈ innerBonds (finiteCells F) F.top, haarGapExcess a x
    (interpolatedField s a ρA m V η) c := ColdStepAtMirrorFrames.ExponentBoundsAux.sum_fiberwise_filter
    (β := F.Cell) _ Finset.univ (fun c : F.Site F.top × Fin 4 => c.1) (fun _ _ => Finset.mem_univ _) _ _
  have eval (ξ) : f (ξ, 0) = chartedEnergy a (interpolatedCoords s a ρA m V ξ) V := by
    simp [hf, rotatedEval, leftTranslate_empty_bond_list, interpolatedEnergy]
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [g1, g2, sum_chords, eval, eval]; rfl
end Interpolation
end YangMills.Construction
end
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
open Interpolation (rateParameters)
def TransportConditionsAt (T : StepParameters) (q : ℝ) : Prop :=
  T.IsOrdered ∧ 2 ^ 40 ≤ T.L ∧ 8 * T.blockIndex + 8 ≤ T.n₀ ∧ q * T.η₃ ≤ 2⁻¹ ^ 9
def transportConditionsEventually : Prop :=
  ∀ Q : StepParameters → ℝ, EventuallyInParameters fun T => TransportConditionsAt T (Q (rateParameters T))

open Filter Topology
namespace TransportConditions
theorem tendsto_weight_mul_exp_neg (p : ℕ) (w : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (max 1 ((x / w) ^ p) * Real.exp (b * x)) * Real.exp (-(2 * b * x))) atTop (𝓝 0) := by
  exact ExponentialPowerBounds.tendsto_weighted_pow_mul_exp_neg p w (show b < 2 * b by linarith)
end TransportConditions
theorem transportConditionsEventually_holds : transportConditionsEventually := fun Q a ha => by
  refine ⟨2 ^ 40, fun L hLo hL c hc => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ hκ _ => ?_⟩⟩⟩
  let U : StepParameters := ⟨a, L, c, Ct, κ, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨2⁻¹ ^ 9 / (|Q U| + 1), by positivity, fun η₃ hη hη1 hη0 => ?_⟩
  refine ⟨0, fun nss _ => ⟨1, one_pos, fun σ hσ _ p hp => ?_⟩⟩
  refine ⟨0, fun Cs _ E hE => ⟨8 * nss + 8, fun n₀ hn₀ => ?_⟩⟩
  refine ⟨0, fun CE _ => ⟨0, fun y₁ _ => ?_⟩⟩
  refine ⟨⟨ha, hLo, hc, hκ, hη, hη1, hσ, hp, hE⟩, hL, hn₀, show Q U * η₃ ≤ 2⁻¹ ^ 9 from ?_⟩
  rw [le_div_iff₀ (by positivity)] at hη0; nlinarith [le_abs_self (Q U), abs_nonneg (Q U)]
end YangMills.Construction.ColdStepAtMirrorFrames
