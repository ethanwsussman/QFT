import YangMills.Flow.FreeEnergy.ConditionalMeans
import YangMills.Flow.Observables.ImageOfOneAtABlockProof
import YangMills.Expansion.Observables.ResponseAlongTheFlowProof
section

namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames

variable {F : BlockFrame}

theorem bondDeriv_add {j : ℕ} {g₁ g₂ : F.GaugeField j → ℝ} {W : F.GaugeField j}
    {k : ℕ} {c : Fin k → F.Site j × Fin 4} {X : Fin k → imaginaryQuaternions} (hk : k ≤ 3)
    (h₁ : ContDiffThreeAlongBonds g₁ W) (h₂ : ContDiffThreeAlongBonds g₂ W) :
    bondDeriv (fun U => g₁ U + g₂ U) W c X = bondDeriv g₁ W c X + bondDeriv g₂ W c X := by
  have hs : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  unfold bondDeriv
  rw [fun_iteratedFDeriv_add_apply ((h₁ k c X).of_le hs) ((h₂ k c X).of_le hs)]; rfl

theorem IsTorusRemainder.add {L : ℕ} {σ δ e e₃ f f₃ : ℝ} {r s : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e e₃ r) (hs : IsTorusRemainder L σ δ f f₃ s) :
    IsTorusRemainder L σ δ (e + f) (e₃ + f₃) (fun y W => r y W + s y W) := by
  refine ⟨⟨fun y W hW k c X => (hr.decaying.smooth y W hW k c X).add (hs.decaying.smooth y W hW k c X),
    fun y W γ hW => congrArg₂ (· + ·) (hr.decaying.gauge_invariant y W γ hW)
      (hs.decaying.gauge_invariant y W γ hW), ?_⟩, ?_⟩
  · intro y W k c X hW h₁ h₃ hX; rw [bondDeriv_add h₃ (hr.decaying.smooth y W hW) (hs.decaying.smooth y W hW)]
    refine (abs_add_le _ _).trans ((add_le_add (hr.decaying.decay y W k c X hW h₁ h₃ hX)
      (hs.decaying.decay y W k c X hW h₁ h₃ hX)).trans_eq ?_)
    rw [← add_div]
    split_ifs <;> rfl
  · intro y W W' m k b X hW hW' hag hk hb hX
    have hhat (g : F.Site F.depth → F.GaugeField F.depth → ℝ) (U : F.GaugeField F.depth) (h : ContDiffThreeAlongBonds
      (g y) U) : ContDiffThreeAlongBonds (remainderHat g y) U := fun k c X => (h k c X).sub contDiffAt_const
    have he : remainderHat (fun y W => r y W + s y W) y = fun U => remainderHat r y U + remainderHat s y U := by
      funext U; unfold remainderHat; ring
    rw [he, bondDeriv_add (by omega) (hhat r W (hr.decaying.smooth y W hW)) (hhat s W (hs.decaying.smooth y W hW)),
      bondDeriv_add (by omega) (hhat r W' (hr.decaying.smooth y W' hW')) (hhat s W' (hs.decaying.smooth y W' hW'))]
    have hswap (a b c d : ℝ) : a + b - (c + d) = (a - c) + (b - d) := by ring
    rw [hswap]
    exact (abs_add_le _ _).trans ((add_le_add (hr.agreement y W W' m k b X hW hW' hag hk hb hX)
      (hs.agreement y W W' m k b X hW hW' hag hk hb hX)).trans_eq (by rw [add_div]))

theorem IsTorusRemainder.combined {a al σ δ η e e₂ B S : ℝ} {L : ℕ}
    {r r₂ : F.Site F.depth → F.GaugeField F.depth → ℝ} {w : F.Site F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e (e / η) r) (hr₂ : IsTorusRemainder L σ δ e₂ (e₂ / η) r₂)
    (hs : IsTorusRemainder L σ δ (S * B) (S * B / η) (fun y W => w y * minimalSiteShare a y W)) :
    IsTorusRemainder L σ δ (e + e₂ + |al| * (S * B)) ((e + e₂ + |al| * (S * B)) / η)
      (combinedSiteRemainder a al r r₂ w) := by
  have h := (hr.add hr₂).add (hs.weighted (fun _ => al) (abs_nonneg al) (fun _ => le_rfl))
  rwa [show (e + e₂ + |al| * (S * B)) / η = e / η + e₂ / η + |al| * (S * B / η) by ring]

theorem ColdHalfLaw.blockSum_combined (Q : ColdHalfLaw) (al : ℝ) (r r₂ : F.Site F.depth → F.GaugeField F.depth → ℝ)
    (w : F.Site F.depth → ℝ) (Y : F.Cell) : Q.blockSum (combinedSiteRemainder Q.a al r r₂ w) Y = fun η V =>
    (Q.blockSum r Y η V + Q.blockSum r₂ Y η V) + al * Q.weightedSiteShares w Y η V := by
  funext η V
  simp only [combinedSiteRemainder, blockSum, liftedExpansion, weightedSiteShares,
    Finset.sum_add_distrib, Finset.mul_sum]

end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion.RemainderBounds
open BlockAverages ColdStepAtMirrorFrames Estimates Interpolation WeightedResponses

variable {F : BlockFrame}

theorem rawBlockSum_contDiffAlong {T : ColdStepAtMirrorFrames.StepParameters}
    {M : ℝ} (hDeriv : remainderExpansionAboveFramesAt T M) (hη : 0 < T.η₃) (hσ : 0 < T.σ) {t : ℕ}
    {x e : ℝ} {f : LocalFamily} {V : F.GaugeField F.top} (hst : IsAdmissibleAt T t x f F V) (he : 0 ≤ e)
    {r : F.Site F.depth → F.GaugeField F.depth → ℝ} (hr : IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r)
    (Y : F.Cell) : ContDiffThreeAlongBonds ((coldHalfLawAt T x f).blockSum r Y 0) V := by
  classical
  have he' : e < e + 1 := lt_add_one e
  have h := hDeriv t x (e + 1) f F V r hst.coupling_le hst.torus hst.small_curvature
    (he.trans_lt he') (hr.of_le he'.le hη).decaying
  intro k c X; apply ContDiffAt.sum; intro y _
  have h0 : ∀ b : FrameChordBond F, ‖(0 : StepVariable (finiteCells F)) b‖ ≤ T.ballRadius := fun b => by
    simpa using ColdStepAtMirrorFrames.StepParameters.ballRadius_nonneg_of (T := T) hσ.le
  exact (h.smooth y k c X 0 h0).comp (0 : Fin k → ℝ)
    (f := fun τ : Fin k → ℝ => (τ, (0 : StepVariable (finiteCells F)))) (by fun_prop)

end YangMills.Construction.ResponseInTheExpansion.RemainderBounds
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps BlockAverages ColdStepAtMirrorFrames WeightedResponses
noncomputable def remainderOnFrame {L t : ℕ} [NeZero L] (P : ColdResponse L t) (F : BlockFrame) (m : ℕ) [NeZero m]
    (h : PlaquetteWeight (fineSide L t m)) : F.Site F.depth → F.GaugeField F.depth → ℝ :=
  fun y W => responseRemainder P m (toTorusSite m y) h (restrictToTorus m W)
noncomputable def weightedCenteredOnFrame (f : LocalDensity) (F : BlockFrame) (m : ℕ) [NeZero m] (w : F.Site F.depth → ℝ) :
    F.Site F.depth → F.GaugeField F.depth → ℝ :=
  fun y W => w y * centered f m (toTorusSite m y) (restrictToTorus m W)
open FrameTorusAction RunningCouplingSlope.TorusComparison in
theorem responseRemaindersOnTorus : ∀ (ℓ : TorusLumps.StepParameters) (t : ℕ) (F : BlockFrame) (m : ℕ) [NeZero m],
    ℓ.Admissible → ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ) →
    IsCubicTorusAbove ℓ.side t ℓ.n₀ F → (∀ i, F.period F.depth i = m) →
    (∀ (K : ResponseParameters) (P : ColdResponse ℓ.side t),
      (∀ (y : TorusSite m) (g : TorusSite m → UnitQuaternion) (W : TorusField m), IsCold ℓ.threshold W →
        ∀ h : PlaquetteWeight (fineSide ℓ.side t m), P m y (TorusFields.gaugeTransform g W) h = P m y W h) →
      RemainderBounds ℓ K t P → ∀ h : PlaquetteWeight (fineSide ℓ.side t m),
      IsTorusRemainder ℓ.side ℓ.threshold ℓ.weightRate (K.Kc * weightLipschitz ℓ.side t h)
        (K.Kc * weightLipschitz ℓ.side t h / K.η₃) (remainderOnFrame P F m h)) ∧
    ∀ (E E₃ B : ℝ) (f : LocalDensity) (w : F.Site F.depth → ℝ), ColdDensityBounds ℓ E E₃ f → 0 ≤ B → (∀ y, |w y| ≤ B) →
      IsTorusRemainder ℓ.side ℓ.threshold ℓ.weightRate (B * E) (B * E₃) (weightedCenteredOnFrame f F m w) := by
  intro ℓ t F m _ hfit hn₁ hFr hp
  have hm : ℓ.n₀ ≤ m := hp 0 ▸ (FrameTorus.period_eq_of_isCubicTorusAbove hFr).2
  have hw (s : ℕ) : torusDecayFactor ℓ.side ℓ.weightRate s = ℓ.weight s := by
    unfold torusDecayFactor TorusLumps.StepParameters.weight; rw [hn₁]
  have hb {k : ℕ} (z : F.Site F.depth) (h : Fin k → (Fin 4 → ℤ) × Fin 4) :
      (fun l => torusBondOfBond m (bondsAt z h l)) = fun l => bondFrom (toTorusSite m z) (h l) := funext fun l => by
    simp only [torusBondOfBond, bondsAt, bondFrom, toTorusSite_add hp, toTorusSite_siteOfCoords hp]
  have hagree : ∀ {W W' : F.GaugeField F.depth} {y : F.Site F.depth} {r : ℕ}, AgreeOnBox W W' y y r →
      FieldsAgreeNear (restrictToTorus m W) (restrictToTorus m W') (toTorusSite m y) (toTorusSite m y) r := fun {W} {W'} {y} {r} hA b hbb => by
    have e1 : (bondFrom (toTorusSite m y) b).1 = toTorusSite m (y + siteOfCoords F.depth b.1) := by
      simp only [bondFrom, toTorusSite_add hp, toTorusSite_siteOfCoords hp]
    rw [e1, restrictToTorus_toTorusSite hp, restrictToTorus_toTorusSite hp]; exact hA.2.2 b hbb
  refine ⟨fun K P hg hC h => ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro y W hW k c X
    have h1 := hC.smooth m hm (toTorusSite m y) _ (isCold_restrictToTorus hp hW) h k
      (fun l => torusBondOfBond m (c l)) X
    simpa only [remainderOnFrame, restrictToTorus_leftTranslate hp] using h1
  · intro y W γ hW
    show responseRemainder P m _ h (restrictToTorus m (BlockAverages.gaugeTransform γ W)) =
      responseRemainder P m _ h (restrictToTorus m W)
    rw [restrictToTorus_gaugeTransform hp]; unfold responseRemainder
    rw [hg _ _ _ (isCold_restrictToTorus hp hW), hg _ _ _ (isCold_restrictToTorus hp hW)]
  · intro y W k c X hW h1 h3 hX
    rw [bondDeriv_eq_mixedDeriv hp (G := remainderOnFrame P F m h y)
      (G' := responseRemainder P m (toTorusSite m y) h) (fun _ => rfl), bondSpan_eq hp, hw]
    have h2 := hC.decay m hm (toTorusSite m y) _ (isCold_restrictToTorus hp hW) h k
      (fun l => torusBondOfBond m (c l)) X h1 h3 hX
    split_ifs at h2 ⊢
    · rwa [div_mul_eq_mul_div] at h2
    · exact h2
  · intro y W W' r k hh X hW hW' hA hk hbox hX
    simp only [bondDeriv_eq_mixedDeriv hp (G := remainderHat (remainderOnFrame P F m h) y)
      (G' := centeredRemainder P m (toTorusSite m y) h) (fun _ => rfl)]
    rw [hb, hw]; have h0 : 2 * r + 2 < m := hp 0 ▸ hA.1 0
    exact hC.compare m hm _ _ _ r h0 (isCold_restrictToTorus hp hW) (isCold_restrictToTorus hp hW')
      (hagree hA) h k hh X hk hbox hX
  -- The second remainder is just a weighted, centered local density.
  intro E E₃ B f w hf hB hwB
  have hd := normBoundedLocalFamily_of_density ℓ t E E₃ f hfit hn₁
    ⟨⟨hf.smooth, hf.gauge, hf.translation⟩, hf.decay, hf.local_density⟩
  have hm₀ := hp 0
  subst m; exact (centred_remainder hFr hd).weighted w hB hwB
end YangMills.Construction.ResponseInTheExpansion
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Quaternion Topology
open MeasureTheory Filter
open YangMills.Construction.BlockAverages hiding bondSpread
open YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.Interpolation YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
open YangMills.Construction.StepCosts YangMills.Construction.StepSettings YangMills.Construction.StepGas
open YangMills.Construction.RenormalizationStepParameters YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion
open scoped Classical
namespace RemainderBounds
theorem responseRemainder_eq_of_shift {L t n : ℕ} [NeZero L] [NeZero n]
    (P : ColdResponse L t) (Y : TorusSite n) (V : TorusField n) (h h₁ : PlaquetteWeight (fineSide L t n)) (c : ℝ)
    (linear : ∀ (a : ℝ) (u v : PlaquetteWeight (fineSide L t n)), P n Y V (a • u + v) = a * P n Y V u + P n Y V v)
    (reads : ∀ u v : PlaquetteWeight (fineSide L t n), (∀ p, IsPlaquetteAt L t Y p → u p = v p) → P n Y V u = P n Y V v)
    (agree : ∀ p, IsPlaquetteAt L t Y p → h₁ p = h p - c) (mean : blockMean L t n Y h₁ = blockMean L t n Y h - c) :
    responseRemainder P n Y h₁ V = responseRemainder P n Y h V := by
  have same := reads h₁ ((-c) • constOneWeight _ + h) fun p hp => by
    rw [agree p hp]
    simp only [Pi.add_apply, Pi.smul_apply, constOneWeight, smul_eq_mul]; ring
  unfold responseRemainder; rw [same, linear (-c) (constOneWeight _) h, mean]; ring
section Weights
def clampedShift {m : ℕ} (b c : ℝ) (h : PlaquetteWeight m) : PlaquetteWeight m := fun p => max (-b) (min b (h p - c))
variable {L t m : ℕ}
theorem weightLipschitz_clampedShift_le (b c : ℝ) (h : PlaquetteWeight m) [Finite (TorusPlaquette m)] :
    weightLipschitz L t (clampedShift b c h) ≤ weightLipschitz L t h := by
  unfold weightLipschitz
  rcases isEmpty_or_nonempty (OrientedPlaquette m × OrientedPlaquette m) with he | hne
  · simp
  · refine ciSup_mono (Set.finite_range _).bddAbove fun pp => ?_
    refine div_le_div_of_nonneg_right ?_ (WeightedResponses.barycentreDist_nonneg L t _ _)
    have h1 := abs_max_min_sub_le (-b) b (h pp.1.1 - c) (h pp.2.1 - c)
    rwa [(show h pp.1.1 - c - (h pp.2.1 - c) = h pp.1.1 - h pp.2.1 from by ring)] at h1
theorem blockMean_eq_sub_of_local {n : ℕ} [NeZero L] [NeZero n] (hMW : BlockMeanIsLinearAndLocal)
    (hLodd : Odd L) (Y : TorusSite n) {h h₁ : PlaquetteWeight (fineSide L t n)}
    {c : ℝ} (heq : ∀ p, IsPlaquetteAt L t Y p → h₁ p = h p - c) : blockMean L t n Y h₁ = blockMean L t n Y h - c := by
  have m := hMW L hLodd t n Y
  have e := m.2.2 h₁ (fun p => 1 * h p + (-c) * constOneWeight _ p) (fun p hp => by
    rw [heq p hp]; simp only [constOneWeight]
    ring)
  rw [e, m.2.1 1 (-c) h (constOneWeight _), m.1]; ring
end Weights
section Step
open YangMills.Construction.Dilation
variable {R : StepSetup} {n : ℕ} [NeZero n]
abbrev stepFrame (R : StepSetup) (n : ℕ) : BlockFrame := torusFrame R.params.side R.depth n
theorem period_depth_eq (i : Fin 4) : (stepFrame R n).period (stepFrame R n).depth i = n * R.params.side :=
  TopLevelSites.period_depth i
def levelWeight (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (y : (stepFrame R n).Site (stepFrame R n).depth) : ℝ :=
  blockMean R.params.side R.depth (n * R.params.side) (toTorusSite (n * R.params.side) y) h
theorem clampedFrameWeight_data (hWN : WeightsCloseToBlockMeans) (hMW : BlockMeanIsLinearAndLocal)
    (hLodd : Odd R.params.side) (Y : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    ∃ (lip c : ℝ) (h₁ : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)),
      lip = weightLipschitz R.params.side (R.depth + 1) h ∧ c = blockMean R.params.side (R.depth + 1) n Y h ∧
      0 ≤ lip ∧ 0 ≤ 3 * lip ∧ (∀ p, IsPlaquetteAt R.params.side (R.depth + 1) Y p → h₁ p = h p - c) ∧
      blockMean R.params.side (R.depth + 1) n Y h₁ = 0 ∧
      (∀ z, |levelWeight (R := R) (n := n) h₁ z| ≤ 3 * lip) ∧ 0 ≤ weightLipschitz R.params.side R.depth h₁ ∧
      (R.params.side : ℝ) * weightLipschitz R.params.side R.depth h₁ ≤ lip ∧
      weightNorm R.params.side R.depth h₁ ≤ 3 * lip := by
  let L := R.params.side; let t := R.depth
  let lip := weightLipschitz L (t + 1) h
  let c := blockMean L (t + 1) n Y h
  let h₁ := clampedShift (3 * lip) c h
  have hL : 0 < L := NeZero.pos _
  have hlip0 : 0 ≤ lip := DoubledSites.weightLipschitz_nonneg L (t + 1) h
  have hB : 0 ≤ 3 * lip := by positivity
  have hlocal : ∀ p, IsPlaquetteAt L (t + 1) Y p → h₁ p = h p - c :=
    fun p hp => FreeEnergies.clip_eq_self ((hWN L hLodd (t + 1) n Y).2.1 h p hp)
  have hzero := (blockMean_eq_sub_of_local hMW hLodd Y hlocal).trans (sub_self c)
  have hsup : weightSup h₁ ≤ 3 * lip :=
    Real.iSup_le (fun p : OrientedPlaquette (fineSide L (t + 1) n) => FreeEnergies.abs_clip_le _ (h p.1 - c) hB) hB
  have hlip : weightLipschitz L (t + 1) h₁ ≤ lip := weightLipschitz_clampedShift_le (3 * lip) c h
  refine ⟨lip, c, h₁, rfl, rfl, hlip0, hB, hlocal, hzero, ?_, DoubledSites.weightLipschitz_nonneg L t h₁,
    (WeightedResponses.weightLipschitz_succ (t := t) hL h₁).symm.trans_le hlip, max_le hsup ?_⟩
  · exact fun z => ((hWN L hLodd t (n * L) (toTorusSite _ z)).1 _).trans hsup
  · exact (weightLipschitz_le_succ hL t h₁).trans (hlip.trans (by linarith))
theorem levelWeight_at_torusSite (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (x : TorusSite (n * R.params.side)) : levelWeight h (torusSiteInFrame (stepFrame R n) (stepFrame R n).depth x) =
      blockMean R.params.side R.depth (n * R.params.side) x h := by
  rw [levelWeight, TopLevelSites.toTorusSite_torusSiteInFrame period_depth_eq]

theorem blockSum_on_torus {V : TorusField n} (facts : FrameLawFacts R V)
    (g : (stepFrame R n).Site (stepFrame R n).depth → (stepFrame R n).GaugeField (stepFrame R n).depth → ℝ)
    (f : TorusSite (n * R.params.side) → TorusField (n * R.params.side) → ℝ)
    (hf : ∀ x W, g (torusSiteInFrame (stepFrame R n) (stepFrame R n).depth x) W =
      f x (restrictToTorus (n * R.params.side) W))
    (Y : TorusSite n) (k : StepVariable (finiteCells (stepFrame R n))) :
    (coldHalfLawOf R).blockSum g (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y) k (coldTopField R V) =
      ∑ x ∈ sitesInBlocks R.params.side {Y}, f x (coldFieldAboveFrames R V k) :=
  (ColdImage.EvaluationMaps.sum_sites_in_cell (R := R) facts.odd_side (fun y => g y
    (interpolatedField 1 R.params.coupling R.anchorRadius R.frameReach (coldTopField R V) k)) Y).trans
      (Finset.sum_congr rfl fun x _ => hf x _)

theorem blockSum_remainder_eq {V : TorusField n} (facts : FrameLawFacts R V) (A : ResponseSetup R) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (k : StepVariable (finiteCells (stepFrame R n))) :
    (coldHalfLawOf R).blockSum (remainderOnFrame A.cold (stepFrame R n) (n * R.params.side) h)
        (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y) k (coldTopField R V) =
      ∑ x ∈ sitesInBlocks R.params.side {Y},
        responseRemainder A.cold (n * R.params.side) x h (coldFieldAboveFrames R V k) := by
  refine blockSum_on_torus facts _ _ (fun x W => ?_) Y k
  unfold remainderOnFrame; rw [TopLevelSites.toTorusSite_torusSiteInFrame period_depth_eq]

theorem blockSum_weightedSiteShare_eq {V : TorusField n} (facts : FrameLawFacts R V) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (k : StepVariable (finiteCells (stepFrame R n))) (hk : ∀ b, ‖k b‖ < R.ballRadius) :
    (coldHalfLawOf R).weightedSiteShares (levelWeight h)
        (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y) k (coldTopField R V) =
      ∑ x ∈ sitesInBlocks R.params.side {Y}, blockMean R.params.side R.depth (n * R.params.side) x h *
        levelShare R.params.coupling R.params.side R.depth Finset.univ x (coldFieldAboveFrames R V k) := by
  refine (ColdImage.EvaluationMaps.sum_sites_in_cell (R := R) facts.odd_side (fun y =>
    levelWeight h y * minimalSiteShare (F := stepFrame R n) R.params.coupling y
      (interpolatedField 1 R.params.coupling R.anchorRadius R.frameReach (coldTopField R V) k)) Y).trans
      (Finset.sum_congr rfl fun x _ => ?_)
  rw [facts.share_above k hk x]
  change _ = blockMean R.params.side R.depth (n * R.params.side) x h * minimalSiteShare _ _
    (readAtLevel _ _ (restrictToTorus _ _))
  rw [RunningCouplingSlope.TorusComparison.readAtLevel_restrictToTorus period_depth_eq]
  rw [levelWeight_at_torusSite]

theorem blockExpectations_eq_combinedFrameMean (A : ResponseSetup R) (hr : A.HasControl)
    {T : ParameterAssignment} {y : ℝ} (hT : T.Admissible) (hOn : R.OnParameters T y)
    (hn : R.params.n₀ ≤ n) (V : TorusField n)
    (hlaw : IsBallLaw R.ballRadius (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)))
    (facts : FrameLawFacts R V) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) : ∑ x ∈ sitesInBlocks R.params.side {Y},
        coldExpectationAbove R V (fun W => centeredResponse A.cold (n * R.params.side) x W h) +
        ∑ x ∈ sitesInBlocks R.params.side {Y}, A.cold (n * R.params.side) x (trivialField (n * R.params.side)) h =
      combinedFrameMean (coldHalfLawOf R) A.coeff (remainderOnFrame A.cold (stepFrame R n) (n * R.params.side) h)
          (weightedCenteredOnFrame A.siteRemainder (stepFrame R n) (n * R.params.side) (levelWeight h))
          (levelWeight h) (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y) (coldTopField R V) +
        ∑ x ∈ sitesInBlocks R.params.side {Y}, blockMean R.params.side R.depth (n * R.params.side) x h *
          A.cold (n * R.params.side) x (trivialField (n * R.params.side)) (constOneWeight _) := by
  have hm := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos R.params.side))
  have hside := IsBlockTorusSide.of_coarse_floor (p := R.params) hn
  have hcold := facts.isCold_above
  let S := sitesInBlocks R.params.side {Y}
  let Q := coldHalfLawOf R; let U := coldTopField R V
  let Z := torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y
  let W := coldFieldAboveFrames R V
  let w (z : TorusSite (n * R.params.side)) := blockMean R.params.side R.depth (n * R.params.side) z h
  let f (g : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) (z : TorusSite (n * R.params.side))
    (k : StepVariable (finiteCells (stepFrame R n))) := centeredResponse A.cold (n * R.params.side) z (W k) g
  let a (g : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
      (z : TorusSite (n * R.params.side)) := A.cold (n * R.params.side) z (trivialField _) g
  let I := IntegrableAgainst Q.radialWeight (Q.exponent U)
  have hF (g) (z) : I (f g z) := integrableAgainst_of_bounded hlaw
    (g := fun k => (if IsLiveState R.params R.coupling R.labelWeight (W k) ∅ (emptyLabeling R)
      then A.hull (n * R.params.side) z (W k) ∅ (emptyLabeling R) g else 0) - a g z)
    (((hr.bounds.hull_borel _ hside z ∅ g).comp (facts.continuous.measurable.prodMk measurable_const)).sub_const _)
    (fun k hk => hr.bounds.size_cold _ hm z _ (hcold k hk) g) (fun k hk => by
      have live := isLiveState_empty_of_cold hT hOn hn (hcold k hk) (emptyLabeling R)
      rw [ite_eq_left live, hr.bounds.empty _ hside z _ _ live]
      rfl)
  let H (k) := ∑ z ∈ S, f h z k
  let Kb (k) := Q.blockSum (combinedSiteRemainder Q.a A.coeff
    (remainderOnFrame A.cold (stepFrame R n) (n * R.params.side) h)
    (weightedCenteredOnFrame A.siteRemainder (stepFrame R n) (n * R.params.side) (levelWeight h))
    (levelWeight h)) Z k U
  let d := ∑ z ∈ S, (w z * a (constOneWeight _) z - a h z)
  have eB (k) := blockSum_remainder_eq facts A Y h k
  have eD (k) := blockSum_on_torus facts
    (weightedCenteredOnFrame A.siteRemainder (stepFrame R n) (n * R.params.side) (levelWeight h))
    (fun z U => w z * centered A.siteRemainder (n * R.params.side) z U) (fun z U => by
      simp only [weightedCenteredOnFrame, levelWeight_at_torusSite,
        TopLevelSites.toTorusSite_torusSiteInFrame period_depth_eq, w]) Y k
  have eq (k) (hk : ∀ b, ‖k b‖ < R.ballRadius) : H k = Kb k + d := by
    dsimp only [H, Kb, d]; rw [Q.blockSum_combined]
    dsimp only [Q, U, Z]; rw [eB k, eD k]
    rw [blockSum_weightedSiteShare_eq facts Y h k hk, Finset.mul_sum]
    simp only [S, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ => ?_
    have hs := hr.bounds.share_site _ hm z _ (hcold k hk)
    dsimp only [f, a, w, W]; unfold responseRemainder centeredResponse at hs ⊢
    linear_combination (blockMean R.params.side R.depth (n * R.params.side) z h) * hs
  have iH : I H := IntegrableAgainst.sum S fun z _ => hF h z
  erw [← BallExpectation.finsetSum S (f := f h) fun x _ => hF h x, ballExpectation_split hlaw iH d eq]
  simp only [combinedFrameMean, ColdHalfLaw.expectationOf, ColdHalfLaw.expectation, d, S, w, a, Kb, Q, U, Z,
    Finset.sum_sub_distrib]
  ring

abbrev frameRemainderTerms (A : ResponseSetup R) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :=
  combinedFrameMean (F := stepFrame R n) (coldHalfLawOf R) A.coeff (remainderOnFrame A.cold (stepFrame R n) (n * R.params.side) h)
    (weightedCenteredOnFrame A.siteRemainder (stepFrame R n) (n * R.params.side) (levelWeight (R := R) (n := n) h))
    (levelWeight (R := R) (n := n) h) (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y)
def FrameRemainderDecomposition (A : ResponseSetup R) (V : TorusField n) : Prop :=
  IsCold R.params.threshold (coldFieldAboveFrames R V 0) ∧ FrameLawFacts R V ∧
  ∀ (Y : TorusSite n) (h h₁ : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (c : ℝ),
    c = blockMean R.params.side (R.depth + 1) n Y h →
    (∀ p, IsPlaquetteAt R.params.side (R.depth + 1) Y p → h₁ p = h p - c) →
    blockMean R.params.side (R.depth + 1) n Y h₁ = 0 →
    responseRemainder A.coldStep n Y h V = frameRemainderTerms A Y h₁ (coldTopField R V) +
      gasTermAtBlock A (coldCaseGround R V) Y h₁ +
      ∑ z ∈ sitesInBlocks R.params.side {Y}, blockMean R.params.side R.depth (n * R.params.side) z h₁ *
        A.cold (n * R.params.side) z (trivialField (n * R.params.side)) (constOneWeight _)
end Step
section Read
open YangMills.Construction.TopLevelSites
variable {L t n : ℕ}
open TopFamilyEvaluations (readAtLevel_perturb period_torusFrame_top)
theorem contDiffThreeAt_readAtLevel [NeZero n] {G : (torusFrame L t n).GaugeField (torusFrame L t n).top → ℝ}
    {V : TorusField n} (h : ContDiffThreeAlongBonds G (readAtLevel (torusFrame L t n) (torusFrame L t n).top V)) :
    ContDiffThreeAt (fun W => G (readAtLevel (torusFrame L t n) (torusFrame L t n).top W)) V := fun k c X => by
  simpa only [readAtLevel_perturb] using h k (TopFamilyEvaluations.frameBonds L t c) X
theorem coldFrameThreshold [NeZero n] {s q : ℝ} {V : TorusField n} (hs : 0 < s) (hq : 1 < q) (hV : IsCold s V) :
    IsSmallCurvature (q * s) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) :=
  SharedProofs.isSmallCurvature_readAtLevel fun z μ ν hμ => (hV z μ ν hμ).trans (lt_mul_of_one_lt_left hs hq)
theorem mem_finiteCells_top [NeZero n] (z : (torusFrame L t n).Cell) : z ∈ finiteCells (torusFrame L t n) :=
  TopLevelSites.mem_finiteCells (fun _ => Nat.pos_of_ne_zero (NeZero.ne n)) z
theorem agreeOnBall_readAtLevel [NeZero n] {W W' : TorusField n} {y : TorusSite n} {m : ℕ}
    (h1 : 2 * m + 2 < n) (hA : FieldsAgreeNear W W' y y m) : AgreeOnBall (finiteCells (torusFrame L t n))
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top W) (finiteCells (torusFrame L t n))
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top W') (torusSiteInFrame (torusFrame L t n)
    (torusFrame L t n).top y) (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y) m := by
  refine ⟨fun _ => Or.inr h1, fun _ => Or.inr h1,
    fun _ _ => ⟨fun _ => _root_.YangMills.Construction.ResponseInTheExpansion.RemainderBounds.mem_finiteCells_top _, fun _ => _root_.YangMills.Construction.ResponseInTheExpansion.RemainderBounds.mem_finiteCells_top _⟩, fun c hc => ?_⟩
  have := hA c hc
  show W (toTorusSite n _) c.2 = W' (toTorusSite n _) c.2
  rw [toTorusSite_add period_torusFrame_top, toTorusSite_torusSiteInFrame period_torusFrame_top,
    toTorusSite_siteOfCoords period_torusFrame_top]
  exact this
theorem decomposition_contDiff_mixedDeriv [NeZero n] {G A B : TorusField n → ℝ} {d s : ℝ} {W : TorusField n}
    (hW : IsCold s W) (hkey : ∀ V, IsCold s V → G V = A V + B V + d) (hA : ContDiffThreeAt A W)
    (hB : ContDiffThreeAt B W) :
    ContDiffThreeAt G W ∧ ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), k ≤ 3 →
      mixedDeriv G W c X = mixedDeriv A W c X + mixedDeriv B W c X + mixedDeriv (fun _ => d) W c X := by
  have hev : ∀ {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
      (fun σ : Fin k → ℝ => G (perturb c X σ W)) =ᶠ[𝓝 0]
      fun σ => A (perturb c X σ W) + B (perturb c X σ W) + d := fun c X =>
    (TorusFields.coldNear n W _ c X 0 s (by rwa [TorusFields.perturb_zero])).mono fun σ h => hkey _ h
  refine ⟨fun k c X => (((hA k c X).add (hB k c X)).add contDiffAt_const).congr_of_eventuallyEq (hev c X),
    fun k c X hk => ?_⟩
  unfold mixedDeriv; rw [((hev c X).iteratedFDeriv ℝ k).self_of_nhds]
  have hs : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have a := (hA k c X).of_le hs; have b := (hB k c X).of_le hs
  rw [fun_iteratedFDeriv_add_apply (a.add b) contDiffAt_const, fun_iteratedFDeriv_add_apply a b]; rfl
end Read
end RemainderBounds
open RemainderBounds YangMills.Construction.TopLevelSites YangMills.Construction.Dilation in
theorem RemainderBounds.frameRemainderFrom {P : ParameterAssignment → ∀ R : StepSetup, ResponseSetup R → Prop}
    (hImg : coldStepAboveFramesStatement) (hLaw : coldHalfLawIsLawStatement) (hMW : BlockMeanIsLinearAndLocal)
    (hP : AtEveryControlledStep P) : ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧
      ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → T.rt ≤ rt₀ T.toChainParameters →
      ∀ K : ResponseParameters, ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (R : StepSetup) (A : ResponseSetup R),
      A.responseParams = K → ControlledStep T y A →
      (∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold R.params.threshold V →
        FrameRemainderDecomposition A V) ∧ P T R A := by
  obtain ⟨rt₀, hrt, hstep⟩ := WeightedResponses.atEveryControlledStep_and hImg hP
  refine ⟨rt₀, hrt, fun T hD hCold hr K => ?_⟩
  obtain ⟨y₁, hy₁⟩ := hstep T hD hr K; obtain ⟨y₂, hy₂⟩ := hLaw T hD hCold
  refine ⟨max y₁ y₂, fun y hy R A hK hA => ?_⟩
  obtain ⟨f₁, f₂⟩ := max_le_iff.mp hy; obtain ⟨img, p⟩ := hy₁ y f₁ R A hK hA
  refine ⟨@fun n _ hn V hV => ?_, p⟩; have hσ := hD.σ_pos
  have hn' : T.n₀ ≤ n := by rw [hA.onFamily.params_eq] at hn; exact hn
  have hV9 : IsCold (9 / 8 * T.threshold) V := TopFamilyEvaluations.isCold_mono
    (by rw [hA.onFamily.params_eq]; change T.threshold ≤ 9 / 8 * T.threshold; linarith) hV
  obtain ⟨L1, facts⟩ := (hy₂ y f₂ R hA.onFamily) n hn' V hV9
  refine ⟨facts.isCold_above 0 (fun b => by simpa using facts.radius_pos), facts, ?_⟩
  intro Y h h₁ c hcdef hat_eq hat₀
  have mp := blockExpectations_eq_combinedFrameMean A hA.admissible hD hA.onFamily hn V L1 facts Y h₁
  have hodd : Odd R.params.side := by simpa only [hA.onFamily.side_eq] using hD.L_odd
  have image := img hCold n hn Y V hV
  obtain ⟨hadd, hlocal⟩ := ColdStepLinear.caseMean_linear_local hMW hodd hA.admissible hA.onFamily.isStep.1
    hn ∅ V (emptyCoarseState R) Y fun f => (image f).1
  have shift := responseRemainder_eq_of_shift A.coldStep Y V h h₁ c hadd hlocal hat_eq (by rw [hat₀, ← hcdef]; ring)
  have e : responseRemainder A.coldStep n Y h V = A.coldStep n Y V h₁ := by
    rw [← shift]; simp only [responseRemainder, hat₀, zero_mul, sub_zero]
  rw [e, (image h₁).2]; unfold coldTermAbove; rw [hat₀]
  simp only [mul_zero, zero_mul, add_zero]; dsimp only [frameRemainderTerms]; linarith
end YangMills.Construction.ResponseInTheExpansion
end
end
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open ColdImage.EvaluationMaps (stepTorusFrame meanNorm_of_isCold)
theorem scoresAboveFramesStatement_holds (hlaw : ResponseInTheExpansion.coldHalfLawIsLawStatement)
    (hcontour : ClusterExpansionOfAStep.ContourMeanAtColdField) (hscore : WeightedResponses.BondScoreProperties)
    (hweyl : ColdStepAtMirrorFrames.WeylIntegrationFormula) (htail : WeightedResponses.ScoreRemainderExpansion)
    (hM : TorusLumps.MeasurableContourMeanStatement) :
    ResponseInTheExpansion.scoresAboveFramesStatement := fun T hT hC => by
  obtain ⟨y₁, hl⟩ := hlaw T hT hC
  obtain ⟨y₂, hr⟩ := hcontour T hT; refine ⟨max y₁ (max y₂ (max T.floorMin 2)), fun y hy R hR n _ hn V hV => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨h1, h2, h3, h4⟩ := hy
  obtain ⟨hL, facts⟩ := hl y h1 R hR n hn V hV
  have hfit : R.params.Admissible := hR.params_admissible hT h3
  have hx : 2 ≤ R.coupling := h4.trans hR.le_coupling; have ha := hfit.a_ge
  have hax : 2 ≤ R.params.coupling * R.coupling := hx.trans (le_mul_of_one_le_left (by linarith only [hx]) ha)
  refine ⟨facts, hL, by linarith, zero_lt_one.trans_le ha, fun c => ?_⟩
  let b := (StepSettings.coldChartSetting R V).bases
  have eqn (k : ColdStepAtMirrorFrames.StepVariable (ColdStepAtMirrorFrames.finiteCells (stepTorusFrame R n)))
      (hk : ∀ j, ‖k j‖ < R.ballRadius) :
      WeightedResponses.bondScore R.params R.coupling (coldFieldAboveFrames R V k) V b c =
        StepCosts.bondFit R.params (coldFieldAboveFrames R V k) V b c - 3 / (2 * R.params.coupling * R.coupling) -
          (R.coupling ^ 2)⁻¹ * (coldHalfLawOf R).scoreRemainderAt (torusBondInFrame R c) k (coldTopField R V) := by
    let r := StepCosts.meanNorm R.params (coldFieldAboveFrames R V k) b c
    have hsize : 1 / 2 ≤ r := by
      unfold r b
      obtain ⟨η, hη, e⟩ := facts.chart k hk; exact e ▸ hr y h2 R hR n hn V hV η (fun j => (hη j).le) c
    have hs : (coldHalfLawOf R).contourAverageSize (torusBondInFrame R c) k (coldTopField R V) = r := by
      unfold r b
      rw [show (StepSettings.coldChartSetting R V).bases = fun y => BlockAverages.cellCentre 0 y from rfl,
        meanNorm_of_isCold _ hfit.L_odd _ (facts.isCold_above k hk) c]
      show ‖BlockAverages.contourAverage (Interpolation.interpolatedField 1 R.params.coupling R.anchorRadius
        R.frameReach (coldTopField R V) k) (torusBondInFrame R c)‖ = _
      rw [← readAtLevel_coldFieldAboveFrames]
      let : NeZero (n * (stepTorusFrame R n).blockSide) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne R.params.side)⟩
      exact congrArg _ (TorusContours.contourAverage_readAtLevel (F := stepTorusFrame R n) (n := n) (fun _ => rfl) _ c.1 c.2)
    have hom : TorusLumps.logPartitionGap = ColdStepAtMirrorFrames.haarGap := funext hweyl.2.2
    have tail : r * deriv ColdStepAtMirrorFrames.haarGap (R.params.coupling * R.coupling * r) =
        3 / (2 * R.params.coupling * R.coupling) + (R.coupling ^ 2)⁻¹ * (coldHalfLawOf R).scoreRemainder r :=
      htail.1 (coldHalfLawOf R) r (by
        show 1 ≤ R.params.coupling * R.coupling * r
        nlinarith only [hax, hsize]) (by linarith)
    unfold WeightedResponses.bondScore WeightedResponses.ColdHalfLaw.scoreRemainderAt
    rw [(hscore R.params hfit R.coupling n b c).1, hom, hs, ← sub_add_eq_sub_sub, ← tail]
  have hInt {g : TorusFields.TorusField (n * R.params.side) × TorusFields.TorusField n → ℝ}
      (hg : Measurable g) (hg2 : ∀ W, |g (W, V)| ≤ 2) :
      Integrable fun k => g (coldFieldAboveFrames R V k, V) * coldHalfDensity R V k :=
    hL.integrable.bdd_mul (c := 2) (hg.comp (facts.continuous.measurable.prodMk (measurable_const (a := V)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by simpa only [Real.norm_eq_abs] using hg2 (coldFieldAboveFrames R V k))
  have hfitI := hInt (ClusterExpansionOfAStep.BlockActivityMeasurability.measurable_bondFit hM R.params b c) (by
    intro W; refine (abs_sub _ _).trans ?_
    rw [abs_norm]; refine (add_le_add ?_ ?_).trans (show (1 : ℝ) + 1 ≤ 2 by norm_num)
    · exact WeightedResponses.norm_contourMean_le _ _ _ _ _
    · exact (WeightedResponses.abs_re_mul_inv_le _ _).trans (WeightedResponses.norm_contourMean_le _ _ _ _ _))
  refine ⟨eqn, hfitI, ?_⟩
  -- The score identity expresses the tail in terms of two bounded observables.
  obtain ⟨-, -, hb, hborel⟩ := hscore R.params hfit R.coupling n b c; have hs := hInt hborel (fun W => hb W V)
  have hc : Integrable (coldHalfDensity R V) := hL.integrable
  have hi := ((hfitI.sub (hc.const_mul (3 / (2 * R.params.coupling * R.coupling)))).sub hs).const_mul (R.coupling ^ 2)
  refine hi.congr (Filter.Eventually.of_forall fun k => ?_); simp only [Pi.sub_apply, b]
  by_cases hk : ∀ j, ‖k j‖ < R.ballRadius
  · rw [eqn k hk, ← sub_mul, ← sub_mul, sub_sub_cancel, ← mul_assoc,
      mul_inv_cancel_left₀ (pow_ne_zero 2 (by linarith : R.coupling ≠ 0))]
  · simp only [show coldHalfDensity R V k = 0 from hL.eq_zero_outside k hk, mul_zero, sub_self]
end YangMills.Construction.ResponseInTheExpansion
