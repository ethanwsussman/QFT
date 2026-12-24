import YangMills.Moments.Correlations.CopiesAboutASiteProof
import YangMills.Flow.Coupling.LeastChainsAndExcessAction
import YangMills.Moments.Correlations.CurlOverAReference
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory YangMills.Construction.WeightedResponses
def separatedMarkedMomentsStatement : Prop := ∀ ℓ : TorusLumps.StepParameters, ℓ.Admissible → ∀ T : StageTower ℓ,
    ColdStepAtMirrorFrames.IsCutoff (ℓ.threshold / 64) T.base.barrierFn → T.MarksMeasurable →
    ∀ (p s n : ℕ) [NeZero n] (β : ℝ) (al : ℕ → ℝ) (κ : Fin p → ℝ) (x D : ℕ → ℝ)
      (h : Fin p → PlaquetteWeight (fineSide ℓ.side s n)),
      TransfersOffTheWalk.SeparatedAlongTower ℓ x D s n h →
      ∫ u, ∏ i, (curvatureObservable (h i) (bottomField ℓ s n u) - κ i) ∂(markedSampleLaw T β s n) =
        ∫ u, ∏ i, (completedObservable T al s n (h i) u - κ i) ∂(markedSampleLaw T β s n)
open TorusFields TorusLumps StepCosts
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open MeasureTheory ProbabilityTheory
open YangMills.Construction.TorusFields YangMills.Construction.StepSettings YangMills.Construction.StepCosts YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.ResponseInTheExpansion
section Chain
variable {ℓ : TorusLumps.StepParameters}
noncomputable def TwoPointCovariance.stageStepDensity (T : StageTower ℓ) (s n : ℕ) [NeZero n]
    (u : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n) : ℝ :=
  stepOutcomeDensity (T.stage s).toStepSetup (topField ℓ s (n * ℓ.side) u.1) u.2
open TwoPointCovariance
variable (hS : StepTransitionDensityBounds) (hM : ScoreProductStepMean)
  (hf : ℓ.Admissible) (hfl : 11 * 2 ^ 12 * ℓ.baseDepth < ℓ.side) (T : StageTower ℓ)
  (hcut : IsCutoff (ℓ.threshold / 64) T.base.barrierFn) (hcoin : T.MarksMeasurable) (β : ℝ)
private theorem measurable_on_first {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (f : A → B) (g : B → C → ℝ) (hf : Measurable f)
    (hg : Measurable fun p : B × C => g p.1 p.2) :
    Measurable fun p : A × C => g (f p.1) p.2 :=
  hg.comp ((hf.comp measurable_fst).prodMk measurable_snd)
include hS hcoin in
theorem TwoPointCovariance.measurable_stageStepDensity (s n : ℕ) [NeZero n] : Measurable (stageStepDensity T s n) := by
  exact measurable_on_first (topField ℓ s (n * ℓ.side))
    (stepOutcomeDensity (T.stage s).toStepSetup (n := n))
    (MarkedSample.measurable_topField ℓ s (n * ℓ.side))
    (WeightedResponses.measurable_stepOutcomeDensity (T.stage s).toStepSetup hS (hcoin s n))
include hS hM hf hfl hcut hcoin
private theorem measurePreserving_sampleBelow (s d n : ℕ) [NeZero n] : MeasurePreserving
    (sampleBelow ℓ s d n) (markedSampleLaw T β (s + d) n) (markedSampleLaw T β s (fineSide ℓ.side d n)) :=
  SampleRestriction.measurePreserving_sampleBelow_of_stepMassOne T β (measurable_stageStepDensity hS T hcoin)
    (fun t m _ a => FreeEnergiesOfTheFlow.stepOutcomeDensity_lintegral (T.stage t).toStepSetup hS hM hf hfl
    (SharedProofs.stage_isCutoff T hcut t) (fun bad => hcoin t m bad) (topField ℓ t (m * ℓ.side) a)) s d n
private theorem measurePreserving_bottomField (s : ℕ) : ∀ n [NeZero n],
    MeasurePreserving (bottomField ℓ s n) (markedSampleLaw T β s n) (wilsonLaw β (fineSide ℓ.side s n)) := by
  induction s with
  | zero => intro n _; exact MeasurePreserving.id _
  | succ s ih =>
    exact fun n _ => (ih (n * ℓ.side)).comp (measurePreserving_sampleBelow hS hM hf hfl T hcut hcoin β s 1 n)
theorem markedSampleLaw_isProbability (s n : ℕ) [NeZero n] : IsProbabilityMeasure (markedSampleLaw T β s n) := by
  have h := measurePreserving_bottomField hS hM hf hfl T hcut hcoin β s n
  rw [← Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable, h.map_eq]
  exact QuaternionWilson.wilsonLaw_isProbabilityMeasure β
theorem measurePreserving_fst_markedSample (s n : ℕ) [NeZero n] :
    MeasurePreserving (fun u : MarkedSample ℓ (s + 1) n => u.1) (markedSampleLaw T β (s + 1) n)
      (markedSampleLaw T β s (n * ℓ.side)) := measurePreserving_sampleBelow hS hM hf hfl T hcut hcoin β s 1 n
end Chain
theorem sampleBelowLaw_holds (hS : StepTransitionDensityBounds) (hM : ScoreProductStepMean) :
    YangMills.Construction.ResponseInTheExpansion.sampleBelowLawStatement :=
  fun ℓ hf hfl T hcut hcoin β s d n _ =>
    have h := measurePreserving_sampleBelow hS hM hf hfl T hcut hcoin β s d n
    ⟨h.measurable, h.map_eq⟩

theorem TwoPointCovariance.twoPointByTotalCovariance (hSt : StageStatesMeasurableStatement)
    (hM : ScoreProductStepMean) (hS : StepTransitionDensityBounds) : MarkedChainFacts := by
  intro ℓ hf hfl T hcut hcoin β _ s n _
  exact ⟨markedSampleLaw_isProbability hS hM hf hfl T hcut hcoin β s n, (hSt ℓ hf T s n).comap_le,
    (measurePreserving_bottomField hS hM hf hfl T hcut hcoin β s n).map_eq⟩
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open TorusFields TorusLumps StepCosts WeightedResponses WeightedResponses.TwoPointCovariance
variable {ℓ : StepParameters}
open FreeEnergies (bondSourceCoeff stepSourceTerm_eq_sum)
theorem supDist_bond_ends_le_one {n : ℕ} [NeZero n] (c : TorusBond n) {y y' : TorusSite n}
    (hy : y = c.1 ∨ y = c.1 + unitStep n c.2) (hy' : y' = c.1 ∨ y' = c.1 + unitStep n c.2) : supDist y y' ≤ 1 := by
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
  · simp [supDist_self]
  · exact StateLaws.supDist_unitStep_le_one c
  · rw [supDist_comm]; exact StateLaws.supDist_unitStep_le_one c
  · simp [supDist_self]
theorem bondMeans_disjoint {x D : ℕ → ℝ} {m : ℕ} (s n : ℕ) [NeZero n]
    (h : Fin m → PlaquetteWeight (fineSide ℓ.side (s + 1) n))
    (hs : TransfersOffTheWalk.SeparatedAlongTower ℓ x D (s + 1) n h) (c : TorusBond n) (i j : Fin m) (hij : i ≠ j) :
    bondBlockMean ℓ.side (s + 1) n (h i) c = 0 ∨ bondBlockMean ℓ.side (s + 1) n (h j) c = 0 := by
  by_contra hcon; push_neg at hcon
  have ends (k : Fin m) (hk : bondBlockMean ℓ.side (s + 1) n (h k) c ≠ 0) :
      ∃ y : TorusSite n, (y = c.1 ∨ y = c.1 + unitStep n c.2) ∧ blockMean ℓ.side (s + 1) n y (h k) ≠ 0 := by
    by_contra hzero; push_neg at hzero; apply hk
    unfold bondBlockMean; rw [hzero c.1 (Or.inl rfl), hzero _ (Or.inr rfl)]; simp
  obtain ⟨y, hy, hyn⟩ := ends i hcon.1; obtain ⟨y', hy', hyn'⟩ := ends j hcon.2
  have hsep := hs.1.2.2 i j hij y (StateLaws.mem_weightSupportSites_of_blockMean_ne_zero ℓ.side _ _ _ _ hyn)
    y' (StateLaws.mem_weightSupportSites_of_blockMean_ne_zero ℓ.side _ _ _ _ hyn')
  have he : (supDist y y' : ℝ) ≤ 1 := by exact_mod_cast supDist_bond_ends_le_one c hy hy'
  linarith [hs.1.2.1]
/- Integrate the completed observables one level at a time. Only scores of the last
level depend on the new draw, and no two observables use the same bond. -/
theorem separatedMarkedMoments (hS : StepTransitionDensityBounds) (hStep : ScoreProductStepMean)
    (hB : FreeEnergies.completedObservablesBounded) : separatedMarkedMomentsStatement := by
  intro ℓ hf T hcut hcoin m s n _ β al κ x D; revert n
  induction s with
  | zero => intro n _ h _; simp only [completedObservable, cumulativeSource, add_zero]
  | succ s ih =>
    refine @fun n _ h hsep => Eq.trans ?_ ((ih (n * ℓ.side) h hsep.2).trans ?_)
    · have hπ := measurePreserving_fst_markedSample hS hStep hf hf.depth_lt T hcut hcoin β s n
      have hm : Measurable fun u : MarkedSample ℓ s (n * ℓ.side) =>
          ∏ i, (curvatureObservable (h i) (bottomField ℓ s (n * ℓ.side) u) - κ i) :=
        Finset.measurable_fun_prod _ fun i _ =>
          ((StateLaws.continuous_curvatureObservable (h i)).measurable.comp
            (MarkedSample.measurable_bottomField ℓ s (n * ℓ.side))).sub measurable_const
      rw [← hπ.map_eq]; exact (integral_map hπ.measurable.aemeasurable hm.aestronglyMeasurable).symm
    symm; let F (u : MarkedSample ℓ (s + 1) n) := ∏ i, (completedObservable T al (s + 1) n (h i) u - κ i)
    have hb := (hB ℓ hf T al (s + 1) n).1
    have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ => (hb (h i)).1.sub measurable_const
    choose D hD using fun i => (hb (h i)).2
    let C := ∏ i, (D i + |κ i|)
    have hC (u) : |F u| ≤ C := by
      unfold F; rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (abs_sub _ _).trans (add_le_add (hD i u) le_rfl)
    have hp := markedSampleLaw_isProbability hS hStep hf hf.depth_lt T hcut hcoin β (s + 1) n
    have hp₀ := markedSampleLaw_isProbability hS hStep hf hf.depth_lt T hcut hcoin β s (n * ℓ.side)
    have hIn : Integrable F (markedSampleLaw T β (s + 1) n) := Integrable.of_bound hF.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hC u)
    have e := ConditionalLawAfterADraw.integral_prod (μ₀ := markedSampleLaw T β s (n * ℓ.side))
      (ρ₀ := stepReferenceMeasure ℓ n) (w := stageStepDensity T s n) (measurable_stageStepDensity hS T hcoin s n)
      (fun u => SharedProofs.stepOutcomeDensity_nonneg (T.stage s).toStepSetup hS
        (SharedProofs.stage_isCutoff T hcut s) (topField ℓ s (n * ℓ.side) u.1) u.2)
      (g := fun u : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n => F u) hIn
    refine e.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    let W := topField ℓ s (n * ℓ.side) u
    -- The source reads only the base and field, so we can fix the mark set.
    let bad : BondSet (n * ℓ.side) := (∅ : Finset (TorusBond (n * ℓ.side)))
    let g := fun (b : BaseChoice ℓ.side n) (V : TorusField n) => F (u, b, V, bad)
    have hm : Measurable fun d : StepOutcome ℓ n => g d.1 d.2.1 :=
      hF.comp (show Measurable fun d : StepOutcome ℓ n =>
        ((u, d.1, d.2.1, bad) : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n) from
          measurable_const.prodMk (measurable_fst.prodMk
            ((measurable_fst.comp measurable_snd).prodMk measurable_const)))
    have hslice := SharedProofs.integral_stepOutcomeDensity_mul (T.stage s).toStepSetup (n := n) hS
      (SharedProofs.stage_isCutoff T hcut s) (fun bad => hcoin s n bad)
      W (g := g) hm (C := C) (fun b V => hC (u, b, V, bad))
    have hmean := hStep ℓ hf hf.depth_lt (T.stage s).coupling n W m
      (fun i => completedObservable T al s (n * ℓ.side) (h i) u - κ i) (fun i c => bondSourceCoeff ℓ (al s) s (h i) c)
      (fun c i j hij => by
        have dis := bondMeans_disjoint s n h hsep c i j hij
        simp only [bondBlockMean, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at dis; rcases dis with hi | hj
        · exact Or.inl (by simp [bondSourceCoeff, hi])
        · exact Or.inr (by simp [bondSourceCoeff, hj]))
    refine hslice.trans (Eq.trans ?_ hmean)
    refine Finset.sum_congr rfl fun b _ => integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only [g, F]; congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [completedObservable, bottomField, cumulativeSource, sourceTerm, stepSourceTerm_eq_sum, W]; ring!
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ResponseInTheExpansion.LocalChainSize
open TorusFields
theorem curvature_swap {n : ℕ} (W : TorusField n) (z : TorusSite n) (μ ν : Fin 4) :
    curvature W z ν μ = curvature W z μ ν := by
  have e : holonomy W z ν μ = (holonomy W z μ ν)⁻¹ := by simp only [holonomy]; group
  simp only [curvature]; rw [e, BlockAverages.norm_coe_inv_sub_one]
end YangMills.Construction.ResponseInTheExpansion.LocalChainSize
