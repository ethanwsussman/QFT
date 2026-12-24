import YangMills.Polymers.Contours.SettingsAndStates
import YangMills.Polymers.Contours.DistancesAndClasses
noncomputable section
open MeasureTheory

namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts
namespace StepSettings
variable {R : StepSetup} {n : ℕ}
def ChartSetting.cutoffProduct (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∏ b : s.free, cutoffFactor R.ballRadius R.barrierFn (coordNorm (η b))
def ChartSetting.blockCostAt [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) (η : FreeCoords s.free) : ℝ :=
  blockCost R.params R.depth (s.field η) s.coarse s.bases Y
def ChartSetting.totalCost [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, s.blockCostAt Y η
theorem ChartSetting.inBalls_zero (s : ChartSetting R n) (hρ : 0 ≤ R.ballRadius) : s.InBalls 0 := fun _ => by
  have hzero : toImaginary (0 : EuclideanSpace ℝ (Fin 3)) = 0 := bondImaginaryIsometry.map_zero
  change coordNorm 0 ≤ R.ballRadius; simpa only [coordNorm, hzero, Submodule.coe_zero, norm_zero] using hρ

theorem ChartSetting.abs_siteDensity_sub_le_one_of_close [NeZero n] (s : ChartSetting R n)
    (hs : s.IsAdmissible) (hfit : R.params.Admissible) (hrow : R.HasExpansions)
    (hn : R.params.n₀ ≤ n) (hsideRange : R.params.side + 2 ≤ R.range)
    (η η' : FreeCoords s.free) (hη : s.InBalls η) (hη' : s.InBalls η')
    (y z : TorusSite (n * R.params.side)) (hz : z ∈ s.support) (hy : (supDist y z : ℝ) < (R.range : ℝ) / 4) :
    |R.siteDensity (n * R.params.side) y (s.field η) s.support s.labelling -
      R.siteDensity (n * R.params.side) y (s.field η') s.support s.labelling| ≤ 1 := by
  classical
  by_cases hfree : s.free.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hfree; have hfar := hs.far_from_support b₀ hb₀ z (Finset.mem_union_left _ hz)
    have hhalf := ClusterExpansionOfAStep.supDist_le_half_card b₀.1 z
    have hside : 2 * R.range + 2 < n * R.params.side := by omega
    have hy' : 4 * supDist y z < R.range := by exact_mod_cast (show (4 * (supDist y z : ℝ)) < R.range by linarith)
    have hagree : StatesAgreeNear R.params (s.field η) (s.field η') s.support s.support
        s.labelling s.labelling y y R.range := by
      refine ⟨hside, hside, @fun b hb => ?_, fun _ _ => Iff.rfl, fun _ _ _ _ _ => rfl, fun _ i => by simp⟩
      have hnot : (y + siteOfInt b.1, b.2) ∉ s.free := fun hm => by
        have hfar' : 4 * R.range ≤ supDist (y + siteOfInt b.1) z + R.params.side + 1 :=
          hs.far_from_support _ hm z (Finset.mem_union_left _ hz)
        have htri := supDist_triangle_left (y + siteOfInt b.1) y z
        have hbox := supDist_add_le_of_offsetInBox y hb.1; omega
      have hf (v : FreeCoords s.free) : s.field v (y + siteOfInt b.1) b.2 = s.fine (y + siteOfInt b.1) b.2 :=
        dif_neg hnot
      exact (hf η).trans (hf η').symm
    have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
    have hrt : 0 ≤ R.params.decayRate := div_nonneg hfit.rt_pos.le (by norm_num)
    have hr : (0 : ℝ) ≤ R.range := Nat.cast_nonneg _
    have hm : (R.range : ℝ) / 64 ≤ R.range := by linarith
    exact (hrow.2.forget (n * R.params.side) (n * R.params.side) hbs hbs _ _ _ _ _ _ y y R.range
      (hs.isHull η hη) (hs.isHull η' hη') (hs.factor_ne_zero η hη) (hs.factor_ne_zero η' hη')
      hm hagree).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrt) hr))
  · have he : η = η' := funext fun b => absurd ⟨b.1, b.2⟩ hfree; simp [he]
def ChartSetting.logJacobianAt [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) (η : FreeCoords s.free) : ℝ :=
  s.logJacobian (s.field η) η Y
def ChartSetting.blockDensityAt [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) (η : FreeCoords s.free) : ℝ :=
  s.blockDensity (s.field η) Y
open Classical in
def ChartSetting.freeBondsOf [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) : Finset s.free :=
  Finset.univ.filter fun b => bondBlock (R := R) b.1 = Y
open Classical in
def ChartSetting.restrictToBond (s : ChartSetting R n) (b : s.free) (η : FreeCoords s.free) : FreeCoords s.free :=
  fun b' => if b' = b then η b else 0
def ChartSetting.blockInteraction [NeZero n] (s : ChartSetting R n) (Y : TorusSite n)
    (η : FreeCoords s.free) : ℝ := R.coupling * (∑ b ∈ s.freeBondsOf Y, ∫ v in (0 : ℝ)..1,
    deriv (fun τ : ℝ => s.totalCost (v • η + τ • s.restrictToBond b η)) 0) - s.logJacobianAt Y η + s.logJacobianAt Y 0
def ChartSetting.blockGaussian [NeZero n] (s : ChartSetting R n) (lam : ℝ) (Y : TorusSite n) (η : FreeCoords s.free) : ℝ :=
  R.coupling * lam / 2 * ∑ b ∈ s.freeBondsOf Y, ‖η b‖ ^ 2
def StepSetup.gaussianLogMass (R : StepSetup) (lam : ℝ) : ℝ := Real.log (∫ z : EuclideanSpace ℝ (Fin 3),
    cutoffFactor R.ballRadius R.barrierFn (coordNorm z) * Real.exp (-(R.coupling * lam / 2 * ‖z‖ ^ 2)))
def ChartSetting.totalInteraction [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, s.blockInteraction Y η
def weightedMean {free : Finset (TorusBond n)} (d G : FreeCoords free → ℝ) : ℝ := (∫ η, G η * d η) / ∫ η, d η

namespace WeightedMean
variable {free : Finset (TorusBond n)}

theorem congr_support {d G G' : FreeCoords free → ℝ} (h : ∀ η, d η ≠ 0 → G η = G' η) :
    weightedMean d G = weightedMean d G' := by
  unfold weightedMean; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  if h0 : d η = 0 then simp [h0] else ?neg
  · show G η * d η = G' η * d η; rw [h η h0]

private theorem mul_bound {d G B : FreeCoords free → ℝ} (hd : ∀ η, 0 ≤ d η)
    (hG : ∀ η, d η ≠ 0 → |G η| ≤ B η) (η) : ‖G η * d η‖ ≤ B η * d η := by
  by_cases h : d η = 0
  · simp [h]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd η)]; exact mul_le_mul_of_nonneg_right (hG η h) (hd η)

theorem integrable_mul_of_bound {d G : FreeCoords free → ℝ} {M : ℝ} (hi : Integrable d)
    (hd : ∀ η, 0 ≤ d η) (hGm : Measurable G) (hG : ∀ η, d η ≠ 0 → |G η| ≤ M) : Integrable fun η => G η * d η := by
  exact Integrable.mono' (hi.const_mul M) (hGm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ (mul_bound (B := fun _ => M) hd hG))

theorem add {d G H : FreeCoords free → ℝ} (hG : Integrable fun η => G η * d η) (hH : Integrable fun η => H η * d η) :
    weightedMean d (fun η => G η + H η) = weightedMean d G + weightedMean d H := by
  simp only [weightedMean, add_mul]; rw [integral_add hG hH, add_div]

theorem const_mul {d G : FreeCoords free → ℝ} (a : ℝ) : weightedMean d (fun η => a * G η) = a * weightedMean d G := by
  simp only [weightedMean, mul_assoc]; rw [integral_const_mul, mul_div_assoc]

theorem sum {ι' : Type*} (S : Finset ι') {d : FreeCoords free → ℝ} {g : ι' → FreeCoords free → ℝ} (hg : ∀ i ∈ S,
    Integrable fun η => g i η * d η) : weightedMean d (fun η => ∑ i ∈ S, g i η) = ∑ i ∈ S, weightedMean d (g i) := by
  simp only [weightedMean, Finset.sum_mul]; rw [integral_finsetSum S hg, Finset.sum_div]

theorem sub {d G H : FreeCoords free → ℝ} (hG : Integrable fun η => G η * d η) (hH : Integrable fun η => H η * d η) :
    weightedMean d (fun η => G η - H η) = weightedMean d G - weightedMean d H := by
  simp only [weightedMean, sub_mul]; rw [integral_sub hG hH, sub_div]

theorem const {d : FreeCoords free → ℝ} (hd : ∫ η, d η ≠ 0) (c : ℝ) : weightedMean d (fun _ => c) = c := by
  unfold weightedMean; rw [integral_const_mul, mul_div_assoc, div_self hd, mul_one]

theorem sub_const {d G : FreeCoords free → ℝ} (c : ℝ) (hi : Integrable d) (hZ : ∫ η, d η ≠ 0)
    (h1 : Integrable fun η => G η * d η) : weightedMean d (fun η => G η - c) = weightedMean d G - c := by
  rw [WeightedMean.sub (H := fun _ => c) h1 (hi.const_mul c), WeightedMean.const hZ]

theorem abs_le_mean {d G B : FreeCoords free → ℝ} (hd : ∀ η, 0 ≤ d η)
    (hB : Integrable fun η => B η * d η) (hG : ∀ η, d η ≠ 0 → |G η| ≤ B η) : |weightedMean d G| ≤ weightedMean d B := by
  unfold weightedMean; rw [abs_div, abs_of_nonneg (integral_nonneg hd), ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hB (ae_of_all _ (mul_bound hd hG))) (integral_nonneg hd)

variable {d G : FreeCoords free → ℝ} {M : ℝ}
theorem abs_le_of_pos_mass (hp : 0 < ∫ η, d η) (hd : ∀ η, 0 ≤ d η) (hG : ∀ η, d η ≠ 0 → |G η| ≤ M) :
    |weightedMean d G| ≤ M := by
  have hi : Integrable d := Integrable.of_integral_ne_zero hp.ne'
  exact (abs_le_mean (B := fun _ => M) hd (hi.const_mul M) hG).trans_eq (WeightedMean.const hp.ne' M)

theorem abs_le (hM : 0 ≤ M) (hd : ∀ η, 0 ≤ d η) (hG : ∀ η, d η ≠ 0 → |G η| ≤ M) : |weightedMean d G| ≤ M := by
  rcases (integral_nonneg hd : 0 ≤ ∫ η, d η).eq_or_lt with hz | hp
  · simpa only [weightedMean, ← hz, div_zero, abs_zero] using hM
  exact abs_le_of_pos_mass hp hd hG

end WeightedMean
def ChartSetting.interpolatedDensity [NeZero n] (s : ChartSetting R n) (lam τ : ℝ) (η : FreeCoords s.free) : ℝ :=
  s.cutoffProduct η * Real.exp (-(τ * s.totalInteraction η) - (1 - τ) * ∑ Y : TorusSite n, s.blockGaussian lam Y η)
def ChartSetting.perturbedDensity [NeZero n] (s : ChartSetting R n) (ν : ℝ) (η : FreeCoords s.free) : ℝ :=
  s.cutoffProduct η * Real.exp (-s.totalInteraction η + ν * ∑ Y : TorusSite n, s.blockDensityAt Y η)
def ChartSetting.blockActivity [NeZero n] (s : ChartSetting R n) (lam : ℝ) (Y : TorusSite n) : ℝ :=
  -(R.coupling * s.blockCostAt Y 0) + s.logJacobianAt Y 0 + R.gaussianLogMass lam * (s.freeBondsOf Y).card -
    (∫ τ in (0 : ℝ)..1, weightedMean (s.interpolatedDensity lam τ) fun η => s.blockInteraction Y η - s.blockGaussian lam Y η) +
    ∫ ν in (0 : ℝ)..1, weightedMean (s.perturbedDensity ν) (s.blockDensityAt Y)
section TwoSettings
variable {n' : ℕ}
def fineSite (L : ℕ) (Y : TorusSite n) (h o : Fin 4 → ℤ) : TorusSite (n * L) :=
  siteOfInt fun i => (L : ℤ) * (((Y i).cast : ℤ) + h i) + o i
abbrev NearBondIndex : Type := (Fin 4 → ℤ) × (Fin 4 → ℤ) × Fin 4
def nearBond (L : ℕ) (Y : TorusSite n) (q : NearBondIndex) : TorusBond (n * L) := (fineSite L Y q.1 q.2.1, q.2.2)
def IsNearIndex (L m : ℕ) (q : NearBondIndex) : Prop := OffsetInBox m q.1 ∧ q.2.1 ∈ centredCube L
open Classical in
def ChartSetting.coordsByIndex [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) (η : FreeCoords s.free) (q : NearBondIndex) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : nearBond R.params.side Y q ∈ s.free then η ⟨_, h⟩ else 0
structure SettingsAgreeAwayFromFrames [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n')
    (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ) : Prop where
  lt_extent : 2 * m + 2 < n
  lt_extent' : 2 * m + 2 < n'
  coarse_agree : FieldsAgreeNear s.coarse s'.coarse Y Y' m
  free_iff : ∀ q, IsNearIndex R.params.side m q →
    (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free)
  fine_eq : ∀ q, IsNearIndex R.params.side m q → nearBond R.params.side Y q ∉ s.free →
    s.fine (nearBond R.params.side Y q).1 q.2.2 = s'.fine (nearBond R.params.side Y' q).1 q.2.2
  support_iff : ∀ h o, OffsetInBox m h → o ∈ centredCube R.params.side →
    (fineSite R.params.side Y h o ∈ s.support ↔ fineSite R.params.side Y' h o ∈ s'.support)
  labelling_eq : ∀ h o (hz : fineSite R.params.side Y h o ∈ s.support)
    (hz' : fineSite R.params.side Y' h o ∈ s'.support), OffsetInBox m h →
    o ∈ centredCube R.params.side → s.labelling ⟨_, hz⟩ = s'.labelling ⟨_, hz'⟩
  bases_match : ∀ h, OffsetInBox m h → ∃ o, o ∈ centredCube R.params.side ∧ toTorusSite (n * R.params.side)
        (s.bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 (Y + siteOfInt h))) =
      fineSite R.params.side Y h o ∧
    toTorusSite (n' * R.params.side)
        (s'.bases (torusSiteInFrame (stepBlockFrame R.params.side n') 1 (Y' + siteOfInt h))) =
      fineSite R.params.side Y' h o
structure SettingsAgreeNear [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n)
    (Y' : TorusSite n') (m : ℕ) : Prop extends SettingsAgreeAwayFromFrames s s' Y Y' m where
  frame_eq : ∀ q, IsNearIndex R.params.side m q → nearBond R.params.side Y q ∈ s.free →
    s.frame (nearBond R.params.side Y q) = s'.frame (nearBond R.params.side Y' q)
def DependsWithin (L m : ℕ) (F : (NearBondIndex → EuclideanSpace ℝ (Fin 3)) → ℝ) : Prop :=
  ∀ z z', (∀ q, IsNearIndex L m q → z q = z' q) → F z = F z'
end TwoSettings
end StepSettings
end YangMills.Construction

namespace YangMills.Construction.StepSettings
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.TorusFields
open YangMills.Construction.TorusLumps
variable {n : ℕ}
def coldChartSetting (R : StepSetup) [NeZero n] (V : TorusField n) : ChartSetting R n where
  coarse := V
  region := Finset.univ
  fine := trivialField _
  support := ∅
  labelling := fun z => absurd z.2 (Finset.notMem_empty _)
  bases := fun y => cellCentre 0 y
  free := YangMills.Construction.StepCosts.chartBonds R.params.side n
  bad := ∅
def coldImageIntegral (R : StepSetup) [NeZero n] (V : TorusField n) : ℝ := R.functional (n * R.params.side)
    (trivialField _) * ∫ η, (coldChartSetting R V).cutoffProduct η * Real.exp (-(coldChartSetting R V).potential η)
end YangMills.Construction.StepSettings
namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
abbrev IsSmallDensity (ℓ : StepParameters) (e : ℝ) (g : LocalDensity) : Prop := DensityBounds ℓ e g g
end YangMills.Construction.TorusLumps
