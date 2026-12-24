import YangMills.Expansion.Bounds.TopOrderNearTheBlockProof
namespace YangMills.Construction.ResponseInTheExpansion
section
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses
variable {F : BlockFrame}

/-- Specialize the interpolated estimates to the single cold-half law on the full set of bonds. -/
theorem singleColdLaw_bounds {T : StepParameters} {t : ℕ} {x : ℝ} {f : LocalFamily} {V : F.GaugeField F.top}
    {Cm Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} (bounds : InterpolatedFrameBoundsAt T Cm Cz Cr t x)
    (hst : IsAdmissibleAt T t x f F V) :
    let Φ := (coldHalfLawAt T x f).exponent V
    HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct (chordBondDist F) Φ ∧
      LawMomentBounds T.ballRadius x T.κ T.Cs T.p Cm Cr (chordBondDist F) Φ ∧
      ObservableSizes T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.κ T.Cs T.decayRate
        T.η₃ T.L t T.n₀ (frameRadius x) T.σ T.p Cz Φ (lawAtTop V Φ) := by
  exact bounds.single hst.torus hst.small_curvature (.ofFamily 1 f zero_le_one le_rfl hst.family_bounded)

theorem cubicTorus_cell_bounds {L t n₀ : ℕ} (hT : IsCubicTopTorus L t n₀ F)
    (hn₀ : 64 ≤ n₀) (hL : Odd L) (hFew : Estimates.cellBondsCardStatement) : Finite F.Cell ∧ ∀ z : F.Cell,
    (Finset.univ.filter fun b : ↥(chordBonds (finiteCells F)) => enclosingCell b.1.1 = z).card ≤ 4 * L ^ 4 := by
  refine ⟨hT.finite_cells (by omega), fun z => ?_⟩
  simpa only [hT.1] using hFew F (hT.1 ▸ hL) (hT.extent_ge (by omega)) z

theorem cutoffDensity_congr {ι : Type} [Fintype ι] {ρ : ℝ} {p : ℝ → ℝ} {Φ Ψ : BondField ι → ℝ}
    (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → Ψ η = Φ η) : ballDensity (cutoffFactor ρ p) Φ =
    ballDensity (cutoffFactor ρ p) Ψ := CutoffExpectation.density_congr (fun x hx => (he x hx).symm)

theorem cutoffLocalSize_congr {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h : ℝ} {p : ℝ → ℝ}
    {Φ Ψ H H' : BondField ι → ℝ} {Cq : ℕ → ℝ} {dZ : ι → ℝ}
    (hd : ballDensity (cutoffFactor ρ p) Φ = ballDensity (cutoffFactor ρ p) Ψ)
    (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → H η = H' η) (hs : HasLocalSize ρ (cutoffFactor ρ p) Φ Cq x κ h dZ H) :
    HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ h dZ H' :=
  hasLocalSize_congr_of_eqOn_balls (YangMills.isOpen_coordinateNorm_lt ρ)
    (fun _ hη => CutoffExpectation.density_eq_zero_off hη) he (hasLocalSize_congr_density hd hs)

end
open BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses
open scoped Classical
namespace CostKernelBoundsAux
variable {F : BlockFrame}
def KernelBound (ρ r : ℝ) (P : Finset F.Cell) (A : ℕ → ℕ → ℝ) (G : AboveFrames F) (V : F.GaugeField F.top) : Prop :=
  ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → ∀ (l j : ℕ) (b : Fin l → ↥(chordBonds (finiteCells F)))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
    1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X → HasDecayingKernelAt G (A l j) r P η V b u c X
variable {ρ r : ℝ} {P : Finset F.Cell} {A A' : ℕ → ℕ → ℝ} {G G₁ G₂ : AboveFrames F} {V : F.GaugeField F.top}
private theorem kernelBound_add (h₁ : KernelBound ρ r P A G₁ V) (h₂ : KernelBound ρ r P A' G₂ V) :
    KernelBound ρ r P (fun l j => A l j + A' l j) (fun η V' => G₁ η V' + G₂ η V') V := fun η hη l j b u c X hl hu hX => by
  obtain ⟨a₁, a₂⟩ := h₁ η hη l j b u c X hl hu hX
  obtain ⟨b₁, b₂⟩ := h₂ η hη l j b u c X hl hu hX
  have e : jointDisplacement (fun η V' => G₁ η V' + G₂ η V') η V b u c X =
      jointDisplacement G₁ η V b u c X + jointDisplacement G₂ η V b u c X := rfl
  refine ⟨a₁.add b₁, ?_⟩
  unfold jointMixedDeriv; rw [e, iteratedFDeriv_add_apply a₁ b₁, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a₂ b₂)
private theorem kernelBound_sub_const (k₀ : ℝ) (hk : KernelBound ρ r P A G V) :
    KernelBound ρ r P A (fun η V' => G η V' - k₀) V := by
  intro η hη l j b u c X hl hu hX
  obtain ⟨ha, hb⟩ := hk η hη l j b u c X hl hu hX; refine ⟨ha.sub contDiffAt_const, ?_⟩
  change |iteratedFDeriv ℝ (l+j) (fun τ => jointDisplacement G η V b u c X τ - k₀) 0
    (fun i => Pi.single i 1)| ≤ _
  rw [iteratedFDeriv_sub_const_apply hl]; exact hb
private theorem kernelBound_sum {ι : Type} (s : Finset ι) (H : ι → AboveFrames F)
    {N : ℝ} (hc : (s.card : ℝ) ≤ N) (hA : ∀ l j, 0 < A l j) (h : ∀ i ∈ s, KernelBound ρ r P A (H i) V) :
    KernelBound ρ r P (fun l j => N * A l j) (fun η V' => ∑ i ∈ s, H i η V') V := by
  intro η hη l j b u c X hl hu hX; have hk i hi := h i hi η hη l j b u c X hl hu hX
  have hs i hi := (hk i hi).1; refine ⟨ContDiffAt.sum hs, ?_⟩
  change |iteratedFDeriv ℝ (l+j) (fun τ => ∑ i ∈ s, jointDisplacement (H i) η V b u c X τ) 0
    (fun i => Pi.single i 1)| ≤ _
  rw [iteratedFDeriv_fun_sum_apply hs, ContinuousMultilinearMap.sum_apply, mul_assoc]
  exact CellCounting.abs_sum_le_mul_of_card_le hc (mul_nonneg (hA l j).le (Real.exp_pos _).le) fun i hi => (hk i hi).2
private theorem kernelBound_rate_mono {r' : ℝ} (hr : r' ≤ r) (hA : ∀ l j, 0 ≤ A l j)
    (hk : KernelBound ρ r P A G V) : KernelBound ρ r' P A G V := fun η hη l j b u c X hl hu hX => by
  obtain ⟨h1, h2⟩ := hk η hη l j b u c X hl hu hX
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (hA l j))⟩
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
private theorem kernelBound_shift_anchor {r' : ℝ} {Y y₀ : F.Cell}
    (hd : cellSupDist Y y₀ ≤ 1) (hr' : 0 ≤ r') (hr : r' ≤ r) (hA : ∀ l j, 0 ≤ A l j) (hk : KernelBound ρ r {y₀} A G V) :
    KernelBound ρ r' {Y} (fun l j => Real.exp r' * A l j) G V := fun η hη l j b u c X hl hu hX => by
  obtain ⟨h1, h2⟩ := hk η hη l j b u c X hl hu hX; refine ⟨h1, h2.trans ?_⟩
  have hs : (cellSetDiameter ({Y} ∪ chordBondCells b ∪ topBondCells c) : ℝ) ≤
      cellSetDiameter ({y₀} ∪ chordBondCells b ∪ topBondCells c) + 1 := by
    norm_cast; refine cellSetDiameter_changeAnchor_le hd (by simp) fun v hv => ?_
    simp only [Finset.mem_union, Finset.mem_singleton] at hv ⊢; tauto
  have h0 : (0 : ℝ) ≤ cellSetDiameter ({y₀} ∪ chordBondCells b ∪ topBondCells c) := Nat.cast_nonneg _
  show A l j * _ ≤ Real.exp r' * A l j * _; rw [mul_comm (Real.exp r') (A l j), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hA l j)
  nlinarith [mul_le_mul_of_nonneg_left hs hr', mul_le_mul_of_nonneg_right hr h0]

private theorem hasDecayingKernels_of_kernelBound {Y : F.Cell} {B : ℝ} (hk : KernelBound ρ r {Y} A G V)
    (h1 : ∀ k, k ≤ 3 → A 1 k ≤ B) : HasDecayingKernels ρ B r Y G V := by
  refine ⟨fun k c X η hη => ?_, ?_⟩
  · refine Estimates.joint_contDiffAt_of_high_order_displacements (order := 4) ?_ c X
    exact @fun l j b u c' X' hn hu hX => (hk η hη l j b u c' X' (by omega) hu hX).1.of_le (by exact_mod_cast hn)
  intro k c X η b u hk3 hη hu hX
  have h := (hk η hη 1 k ![b] ![u] c X (by omega) (fun i => by
    rw [Subsingleton.elim i 0]
    simpa using hu) hX).2
  exact h.trans (mul_le_mul_of_nonneg_right (h1 k hk3) (Real.exp_pos _).le)
end CostKernelBoundsAux
theorem costKernelBounds_holds (hK : blockKernelBoundsStatement) (hS : scoreRemainderKernelBoundsStatement)
    (hG : gapKernelBounds) (hcard : Estimates.cellBondsCardStatement) : costKernelBoundsStatement := by
  open CostKernelBoundsAux Interpolation.ExponentBoundSteps in
  obtain ⟨⟨D₁, p₁, gB⟩, ⟨D₂, p₂, gS⟩, ⟨D₃, p₃, gG⟩⟩ := hK, hS, hG
  let Bf (E : StepParameters) := max (derivBoundSum (D₁ E)) (max (Real.exp (2 ^ 7 * E.κ) * derivBoundSum (D₂ E))
      (4 * derivBoundSum (D₃ E) + 4 * (E.L : ℝ) ^ 4 * derivBoundSum (D₁ E)))
  have bound₁ E l k (hl : l ≤ 3) (hk : k ≤ 3) : D₁ E l k ≤ Bf E := le_max_of_le_left (le_derivBoundSum (p₁ E) l k hl hk)
  have pos E : 0 < Bf E := (p₁ E 0 0).trans_le (bound₁ E 0 0 (by decide) (by decide))
  refine ⟨fun T => Bf (rateParameters T), fun T => pos _, ?_⟩
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and (EventuallyInParameters.size_floor 64)
    (EventuallyInParameters.and gB (EventuallyInParameters.and gS gG))) ?_
  rintro T hT ⟨hn, gB, gS, gG⟩; have hκ := hT.κ_pos
  show CostKernelBoundsAt T (Bf (rateParameters T)); intro t x f F V Y hst
  set E := rateParameters T with hE; set Q := coldHalfLawAt T x f with hQ
  set Nn : ℝ := 4 * (T.L : ℝ) ^ 4 with hNn; have hNn0 : 0 ≤ Nn := by positivity
  have hr₀ : (0 : ℝ) ≤ 2 ^ 7 * T.κ := by positivity
  have hr₁ : (2 : ℝ) ^ 7 * T.κ ≤ 2 ^ 8 * T.κ := by nlinarith
  have bound₂ l k (hl : l ≤ 3) (hk : k ≤ 3) : Real.exp (2 ^ 7 * T.κ) * D₂ E l k ≤ Bf E := le_max_of_le_right
    (le_max_of_le_left (mul_le_mul_of_nonneg_left (le_derivBoundSum (p₂ E) l k hl hk) (Real.exp_pos _).le))
  have kCost : KernelBound T.ballRadius (2 ^ 7 * T.κ) {Y} (D₁ E) (Q.blockCost Y) V := fun η hη l j b u c X hl hu hX =>
    (gB x t F V 1 η hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl hη l j b u c X hl hu hX).2.1 Y
  have kScore (i : Fin 4) (back : Bool) : KernelBound T.ballRadius (2 ^ 7 * T.κ) {Y}
      (fun l j => Real.exp (2 ^ 7 * T.κ) * D₂ E l j) (Q.scoreRemainderAt (cellBond Y i back)) V :=
    kernelBound_shift_anchor (cellBond_distance_le Y i back) hr₀ hr₁ (fun l j => (p₂ E l j).le)
      fun η hη => gS x t f F V η hst.coupling_le hst.torus hst.small_curvature hη (cellBond Y i back)
  have kGap (c₀) (hc : c₀ ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y)) :
      KernelBound T.ballRadius (2 ^ 7 * T.κ) {Y} (D₃ E)
      (fun η V' => haarGapExcess Q.a Q.coupling (interpolatedField 1 Q.a Q.chartRadius Q.mirrorRadius V' η) c₀) V := by
    have h1 : c₀.1 = Y := (Finset.mem_filter.1 hc).2; unfold haarGapExcess
    refine kernelBound_rate_mono hr₁ (fun l j => (p₃ E l j).le) (kernelBound_sub_const (haarGap (Q.a * Q.coupling)) ?_)
    intro η hη l j b u c X hl hu hX
    have h := gG x t F V 1 η hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl hη c₀ l j b u c X hl hu hX
    rwa [h1] at h
  have kHaar (b₀) (hb : b₀ ∈ (Finset.univ.filter fun b : ↥(chordBonds (finiteCells F)) => enclosingCell b.1.1 = Y)) :
      KernelBound T.ballRadius (2 ^ 7 * T.κ) {Y} (D₁ E)
        (fun η V' => haarLogRatio (interpolatedCoords 1 Q.a Q.chartRadius Q.mirrorRadius V' η b₀.1.1 b₀.1.2)) V := by
    refine kernelBound_rate_mono hr₁ (fun l j => (p₁ E l j).le) ?_; intro η hη l j b u c X hl hu hX
    have h := (gB x t F V 1 η hst.coupling_le hst.torus hst.small_curvature zero_le_one le_rfl hη l j b u c X hl hu hX).2.2 b₀
    rwa [(Finset.mem_filter.1 hb).2] at h
  have cardBonds : (((innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y)).card : ℝ) ≤ 4 := by
    exact_mod_cast Interpolation.AtTop.card_innerBonds_at_cell_le Y
  have cardChart : (((Finset.univ.filter fun b : ↥(chordBonds (finiteCells F)) =>
      enclosingCell b.1.1 = Y).card : ℕ) : ℝ) ≤ Nn := by
    rw [hNn]; exact_mod_cast (cubicTorus_cell_bounds hst.torus hn hT.odd_L hcard).2 Y
  have kGaps : KernelBound T.ballRadius (2 ^ 7 * T.κ) {Y} (fun l j => 4 * D₃ E l j + Nn * D₁ E l j)
      (Q.blockGapTerms Y) V := by
    have h3 := kernelBound_add (kernelBound_sum _ _ cardBonds (p₃ E) kGap) (kernelBound_sum _ _ cardChart (p₁ E) kHaar)
    unfold ColdHalfLaw.blockGapTerms
    simpa only [Finset.sum_filter] using! h3
  have hgap l k (hl : l ≤ 3) (hk : k ≤ 3) : 4 * D₃ E l k + Nn * D₁ E l k ≤ Bf E :=
    le_max_of_le_right (le_max_of_le_right (add_le_add
      (mul_le_mul_of_nonneg_left (le_derivBoundSum (p₃ E) l k hl hk) (by norm_num : (0 : ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (le_derivBoundSum (p₁ E) l k hl hk) hNn0)))
  refine ⟨hasDecayingKernels_of_kernelBound kCost (fun k hk => bound₁ E 1 k (by decide) hk),
    fun i back => ⟨hasDecayingKernels_of_kernelBound (kScore i back) (fun k hk => bound₂ 1 k (by decide) hk), ?_⟩,
    hasDecayingKernels_of_kernelBound kGaps (fun k hk => hgap 1 k (by decide) hk), ?_, ?_, ?_⟩
  · intro k c X hk hk' hX
    have ker := kScore i back 0 (fun _ => by simpa using (T.ballRadius_nonneg_of hT.σ_pos.le))
      0 k ![] ![] c X (by omega) (fun l => l.elim0) hX
    have hspan : bondSpan Y c ≤ cellSetDiameter ({Y} ∪ chordBondCells (F := F) ![] ∪ topBondCells c) :=
      Interpolation.bondSpan_le_cellSetDiameter (by simp)
        (fun l => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
    have hD := bound₂ 0 k (by decide) hk'
    have hh := ker.2; rw [ContourKernels.jointMixedDeriv_of_no_bulk] at hh
    exact hh.trans (mul_le_mul hD (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul (by linarith : 2 ^ 5 * T.κ ≤ 2 ^ 7 * T.κ) (Nat.cast_le.mpr hspan)
        (Nat.cast_nonneg _) hr₀))) (Real.exp_pos _).le (pos E).le)
  · intro l k b u c X η hl hk hη hu hX
    exact (kGaps η hη l k b u c X (by omega) hu hX).2.trans
      (mul_le_mul_of_nonneg_right (hgap l k (by omega) (by omega)) (Real.exp_pos _).le)
  · refine @fun k c X η hη => Estimates.joint_contDiffAt_of_high_order_displacements (order := 5) ?_ c X
    intro l j b u c' X' hn hu hX
    exact ((kCost η hη l j b u c' X' (by omega) hu hX).1).of_le (by exact_mod_cast hn)
  · intro k b u c X η hk hη hu hX
    exact (kCost η hη 3 k b u c X (by omega) hu hX).2.trans
      (mul_le_mul_of_nonneg_right (bound₁ E 3 k le_rfl (by omega)) (Real.exp_pos _).le)
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses.SingleFrameDerivativeExtension
open BlockAverages ColdStepAtMirrorFrames Interpolation
open scoped Classical
variable {F : BlockFrame}
noncomputable def supportedOn (F : BlockFrame) (r : F.Site F.depth → F.GaugeField F.depth → ℝ) : LocalFamily :=
  fun F' => if h : F' = F then h ▸ r else fun _ _ => 0
theorem supportedOn_self (r : F.Site F.depth → F.GaugeField F.depth → ℝ) : supportedOn F r F = r := dif_pos rfl
theorem hasBoundedDerivatives {L t n₀ : ℕ} {σ δ e e₃ : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsCubicTorusAbove L t n₀ F → IsDecayingSiteFamily L σ δ e e₃ r) (he : 0 ≤ e) (he₃ : 0 ≤ e₃) :
    HasBoundedDerivatives L t n₀ σ δ 3 (fun j => if j = 3 then e₃ else e) (supportedOn F r) := by
  have decay (G) (hG : IsCubicTorusAbove L t n₀ G) : IsDecayingSiteFamily L σ δ e e₃ (supportedOn F r G) := by
    by_cases hg : G = F
    · subst G; simpa only [supportedOn_self] using! hr hG
    rw [supportedOn, dif_neg hg]; refine ⟨fun _ _ _ _ _ _ => contDiffAt_const, fun _ _ _ _ => rfl, ?_⟩
    intro y W j c X _ _ _ _; rw [ZeroFamilyRegular.bondDeriv_zero, abs_zero]
    exact div_nonneg (by split_ifs <;> assumption) (ZeroFamilyRegular.torusDecayWeight_nonneg _ _ _)
  exact ⟨fun G hG y W hW j c X => by exact_mod_cast (decay G hG).smooth y W hW j c X,
    fun G hG => (decay G hG).gauge_invariant, fun G hG => (decay G hG).decay⟩
end YangMills.Construction.WeightedResponses.SingleFrameDerivativeExtension
namespace YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.BlockAverages hiding bondSpread
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation YangMills.Construction.Estimates YangMills.Construction.LinearResponse
open YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets
open ColdStepAtMirrorFrames.AdmissibleParameters (torusDecayFactor_pos)
open ColdStepAtMirrorFrames.ExpansionAtFrameLocalityAux
  (FlowComparisonAt lowOrderBounds siteSupDist_le_bondSpan smooth_subtractTrivial withinRadius_siteOffset)
namespace NearUniformTopSteps
variable {F : BlockFrame}
open CentredExpansionNearUniformTopProof
  (sum_fineBonds_le abs_sum_block_le)
structure ComparisonConstants (T : ColdStepAtMirrorFrames.StepParameters) (R R₁ R₂ R₃ r : ℕ)
    (Cc A Cg Cg₂ CΘ εR ωb K₁ Kc μ ε₁ : ℝ) (M : ℕ → ℝ) : Prop where
  top_radius : 4 * R + 8 ≤ T.n₀
  top_large : 64 ≤ T.n₀
  side_three : 3 ≤ T.L
  cut_radius : R₂ + 3 ≤ R
  block_radius : 4 * (T.blockIndex + R₃ + 1) ≤ R
  box_inside : r + T.L ≤ T.L * R₁
  inner_le_radius : R₁ ≤ R
  nonneg : 0 ≤ Cc ∧ 0 ≤ CΘ ∧ 0 ≤ εR ∧ 0 ≤ ωb ∧ 0 ≤ K₁ ∧ 0 ≤ Kc ∧ 0 ≤ μ ∧ 0 ≤ ε₁ ∧ (∀ q, 0 ≤ M q) ∧ 0 ≤ T.Ct
  first_deriv : 16 * T.chainParams.Kk 1 ≤ K₁
  first_deriv_nonneg : 0 ≤ T.chainParams.Kk 1
  value_bound : 3 * T.E / torusDecayFactor T.L T.decayRate r + Cc * T.energyRatio * (A * (T.L : ℝ) ^ 4 * T.σ) ≤ ε₁
  motion_bound : (M 1 + M 2) * (Cg * (T.L : ℝ) ^ 4) ≤ Kc
  gap_near : CΘ * ((T.Ct + 1) * T.σ + εR + ωb) ≤ Real.exp (-(T.chainParams.κ₂ * R₃))
  gap_bound : (1 + 2 * M 1) * Real.exp (-(T.chainParams.κ₂ / 2 * R₃)) * (Cg₂ * (T.L : ℝ) ^ 4) ≤ μ
  zeroth : (T.L : ℝ) ^ 4 * ε₁ ≤ 2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate T.blockIndex
  first : (T.L : ℝ) ^ 4 * (ε₁ * Kc) ≤ 2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex)
  second : (T.L : ℝ) ^ 4 * (ε₁ * (Kc ^ 2 + Kc) + 2 * T.E * Kc * μ) ≤
    2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex)
def ComparisonData (Cc : ℝ) (T : ColdStepAtMirrorFrames.StepParameters) : Prop :=
  ∃ (R R₁ R₂ R₃ r : ℕ) (A Cg Cg₂ CΘ εR ωb K₁ Kc μ ε₁ : ℝ) (M : ℕ → ℝ),
    ComparisonConstants T R R₁ R₂ R₃ r Cc A Cg Cg₂ CΘ εR ωb K₁ Kc μ ε₁ M ∧ MotionComponentsBoundAt (K₁ + 1) CΘ ∧
    FrameMotionControl 3 (fun k => 16 ^ k * T.chainParams.Kk k) M ∧
    (∀ (G : BlockFrame), Odd G.blockSide → IsLargeCubicTorus G → ∀ z : G.Cell,
      ∑ b ∈ fineBonds G, Real.exp (-(T.chainParams.κ₂ * cellSupDist (enclosingCell b.1) z)) ≤
        Cg * (G.blockSide : ℝ) ^ 4) ∧
    (∀ (G : BlockFrame), Odd G.blockSide → IsLargeCubicTorus G → ∀ z : G.Cell,
      ∑ b ∈ fineBonds G, Real.exp (-(T.chainParams.κ₂ / 2 * cellSupDist (enclosingCell b.1) z)) ≤
        Cg₂ * (G.blockSide : ℝ) ^ 4) ∧
    (∀ x : ℝ, T.coupling ≤ x → frameGapBound T (frameRadius x) ≤ ωb) ∧
    (∀ (F : BlockFrame) (W : F.GaugeField F.depth) (Y : F.Cell), Odd F.blockSide → 3 ≤ F.blockSide →
      IsLargeCubicTorus F → IsSmallCurvature (3 / 4 * T.σ) W →
      (∀ b : F.Site F.depth × Fin 4, cellSupDist (enclosingCell b.1) Y ≤ R₂ + 2 →
        ColdStepAtMirrorFrames.BlockOffsets.distFromOne (W b.1 b.2) ≤ (T.Ct + 5) * (1 + cellSupDist (enclosingCell b.1) Y) * T.σ) →
      ∃ B : F.Site F.depth → Fin 4 → imaginaryQuaternions,
        (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature T.σ (expFlow B (uniformField F F.depth) u)) ∧
        (∀ b : F.Site F.depth × Fin 4, cellSupDist (enclosingCell b.1) Y ≤ R₁ →
          expFlow B (uniformField F F.depth) 1 b.1 b.2 = W b.1 b.2) ∧
        ∑ b ∈ fineBonds F, ‖B b.1 b.2‖ ≤ A * (F.blockSide : ℝ) ^ 4 * T.σ) ∧
    (∀ (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell), IsBlockTorus T.L F → (∀ i, 2 * R + 2 < F.extent i) →
      IsSmallCurvature (5 / 4 * T.σ) V → IsNearUniformAbout (5 / 4 * T.σ) R V Y →
      ∀ (b : F.Site F.depth × Fin 4) (e : F.Site F.top × Fin 4) (X : imaginaryQuaternions),
        b ∈ chordBonds (finiteCells F) → 4 * cellSupDist Y (enclosingCell b.1) ≤ R →
        4 * cellSupDist Y e.1 ≤ R → ‖X‖ = 1 → ‖bondDeriv (torusCoordinate T.a T.chainParams.ρA b) V ![e] ![X] -
          bondDeriv (torusCoordinate T.a T.chainParams.ρA b) (uniformField F F.top) ![e] ![X]‖ ≤ εR)
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem nearUniformTopResponse_of_constants (hAx : AxialGaugeBondBound) (hG : GaugeCovarianceOfFrame)
    (hgeo : CubicTorusCellGeometry) (htwo : SecondDerivAlongMotionsClose)
    {Cc : ℝ} {T : ColdStepAtMirrorFrames.StepParameters}
    (hent : ∀ {t : ℕ} {f : LocalFamily} {F : BlockFrame} (y : F.Site F.depth),
      IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F →
      FlowComparisonAt Cc T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f y y)
    (hd : T.IsOrdered) (hfb : ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → InterpolatedFramesControlledAt T t x)
    (hft : FrameBoundsForParameters T) (hQ : ComparisonData Cc T) : NearUniformTopResponse T := by
  obtain ⟨R, R₁, R₂, R₃, r, A, Cg, Cg₂, CΘ, εR, ωb, K₁, Kc, μ, ε₁, M, hnum, hC, hm, hCg, hCg₂, hω, hcut, hresp⟩ := hQ
  obtain ⟨⟨hρ, hρ1, _, hδ₂, hκ₂c, _⟩, _⟩ := hd.chain_admissible.classical
  have hρ0 := hρ.le
  have hκ : 0 < T.chainParams.κ₂ := by nlinarith
  intro t x f F W hx hf hF hW star
  refine NearFlatExpansion.axialCellBounds hAx hG hd hnum.top_radius (hfb t x hx) f F W hF hW
    star hf.gauge_invariant (@fun V hV Y hn => ?_)
  obtain ⟨hFL, _, n, hsn, hnn⟩ := id hF
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hnum.nonneg
  have hn1 := hnum.top_radius; have hn2 := hnum.top_large
  have hn7 := hnum.inner_le_radius; have hn6 := hnum.box_inside
  have hodd : Odd F.blockSide := by rw [hFL]; exact hd.odd_L
  have hL3 : 3 ≤ F.blockSide := by rw [hFL]; exact hnum.side_three
  have hcub : IsLargeCubicTorus F := ⟨n, hn2.trans hnn, hsn⟩
  have hlow : IsCubicTorusAbove T.L t T.n₀ F := ColdStepAtMirrorFrames.CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus (by omega) hF
  have hs : ∀ i, 2 * R + 2 < F.extent i := fun i => by rw [hsn i]; omega
  have hs2 : ∀ i, 2 ≤ F.extent i := fun i => by have := hs i; omega
  have hpos : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hper' (i) : 2 * r + 2 < F.period F.depth i := by rw [period_depth, hsn i, hFL]; nlinarith
  have hper : ∀ i, F.period F.depth i ≠ 0 := fun i => by have := hper' i; omega
  have hT (b) : b ∈ fineBonds F := Finset.mem_product.mpr ⟨blocksCoverLowerLevel F hodd hpos _, Finset.mem_univ _⟩
  have hch : ∀ d, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F) :=
    fun d => (blocksCoverLowerLevel.mem_chordBonds_iff hodd hpos d).mpr
  have hσ := hd.σ_pos; have hE1 := hd.one_le_E
  have hE0 : 0 ≤ T.E := by linarith
  have hδ : 0 ≤ T.decayRate := div_nonneg hd.κ_pos.le (by norm_num)
  have hEE : T.E ≤ T.energyRatio := le_div_self hE0 hd.η₃_pos hd.η₃_le_one
  obtain ⟨Cf, C, _, _, _, _, _, _, _, _, _, _, _, _, _, hFH⟩ := hft
  have hfac := (hFH t x F V hx hF hV).2.1 star
  have hs0 : 0 ≤ segmentEnd star := by unfold segmentEnd; split_ifs <;> norm_num
  have hs1 : segmentEnd star ≤ 1 := by unfold segmentEnd; split_ifs <;> norm_num
  have hseg := (hfb t x hx).single F V (segmentEnd star) hF hV hs0 hs1; have hnorm := hseg.2.norm_le
  have hcold := hseg.2.small_curvature_nearby
  simp only [interpolatedFrame_segmentEnd] at hnorm
  simp only [interpolatedField_segmentEnd] at hcold
  have motion {st : Bool} {V' : F.GaugeField F.top}
      (h : FrameSmallness st T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk (frameRadius x) V')
      (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.σ / 64) {p : ℕ}
      (c : Fin p → F.Site F.top × Fin 4) (X : Fin p → imaginaryQuaternions) (hX : AreUnitVectors X) :=
    frameMotion_at_endpoint hm st T.a T.chainParams.ρA T.chainParams.κ₂ (frameRadius x) p V' η c X hX hper hκ.le hch
      (fun x' i _ => CentredExpansionNearUniformTopProof.norm_coordsAboveFrame_le st T.a T.chainParams.ρA T.σ
        (frameRadius x) V' η hρ0 hρ1 h.norm_add_le hη x' i) h.analytic h.deriv_bound
  have hflat : IsSmallCurvature (5 / 4 * T.σ) (uniformField F F.top) :=
    ColdStepAtMirrorFrames.uniformField_small (by positivity)
  have hfac0 := (hFH t x F _ hx hF hflat).2.1 true
  have hflatT : IsSmallCurvature T.σ (uniformField F F.depth) := uniformField_small hσ
  have hchain : IsBlockTorus T.L F := ⟨hFL, hcub⟩
  have hz (b : F.Site F.depth × Fin 4) : stepFrame true T.a T.chainParams.ρA (frameRadius x) b
    (uniformField F F.top) = 0 := torusCoordinate_uniformField_zero hd.chain_admissible hFL hcub b
  have hstep0 := fieldAboveFrame_uniform (F := F) true T.a T.chainParams.ρA (frameRadius x) hz
  let U (η) := fieldAboveFrame star T.a T.chainParams.ρA (frameRadius x) V η
  have cold (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.σ / 64) : IsSmallCurvature T.σ (U η) :=
    fun p hp => (hcold η hη p hp).trans (by linarith)
  have entries (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.σ / 64)
      (y : F.Site F.depth) (hy : enclosingCell y = Y)
      (k) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 2) (hX : AreUnitVectors X) :
      |bondDeriv (subtractTrivial f F y) (U η) c X -
        bondDeriv (subtractTrivial f F y) (uniformField F F.depth) c X| ≤ ε₁ := by
    obtain ⟨B, h1, h2, h3⟩ := hcut F _ Y hodd hL3 hcub (hcold η hη) (fun b hb =>
      CentredExpansionNearUniformTopProof.gap_fieldAboveFrame_le star T.a T.chainParams.ρA
        (frameRadius x) hσ p10 hodd hs V Y η hnorm hη hn b (by have := hnum.cut_radius; omega))
    have hE3 : 0 ≤ T.energyRatio := hE0.trans hEE; rw [hFL] at h3
    have hD := torusDecayFactor_pos T.L T.decayRate r
    refine le_trans ?_ hnum.value_bound; by_cases hfar : 1 ≤ k ∧ r ≤ bondSpan y c
    · have hf₁ := (lowOrderBounds hf hlow hδ hE0 y (cold η hη) c X hfar.1 hk hX).2 r hfar.2
      have hf₂ := (lowOrderBounds hf hlow hδ hE0 y hflatT c X hfar.1 hk hX).2 r hfar.2
      have hA := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans h3
      refine (abs_sub _ _).trans ((add_le_add hf₁ hf₂).trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg p1 hE3) hA)))
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hD.le
    let b (l : Fin k) := (siteOffset y (c l).1, (c l).2)
    have hb (l) : BondWithinRadius r (b l) := by
      have hl := l.isLt; have hd := siteSupDist_le_bondSpan y c l
      have ho := withinRadius_siteOffset y (c l).1
      exact ⟨NearUniformTop.withinRadius_mono (by omega) ho,
        NearUniformTop.withinRadius_mono (by omega) (NearUniformTop.withinRadius_add_single _ _ ho)⟩
    have he : bondsAt y b = c := funext fun l => Prod.ext (FlatResponseSums.add_siteOfCoords_siteOffset y (c l).1) rfl
    have hag : AgreeOnBox (expFlow B (uniformField F F.depth) 1) (U η) y y r := by
      refine ⟨hper', hper', fun d hd => h2 (y + siteOfCoords F.depth d.1, d.2) ?_⟩
      have hr : r + F.blockSide ≤ F.blockSide * R₁ := by rw [hFL]; exact hn6
      rw [← hy]
      have h := blockSide_mul_cellSupDist_enclosingCell_le hodd (y + siteOfCoords F.depth d.1) y
      exact Nat.le_of_mul_le_mul_left
        (h.trans ((Nat.add_le_add_right (siteSupDist_add_coords_le y d.1 hd.1) _).trans hr)) hodd.pos
    have hcmp := hent y hf (fineBonds F) (uniformField F F.depth) (U η) B r k b X
      hlow hlow hδ hE0 hEE hT h1 (cold η hη) hag hk hb hX
    rw [he, abs_sub_comm] at hcmp
    exact hcmp.trans (add_le_add (div_le_div_of_nonneg_right (by linarith) hD.le)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 hE3)))
  have compareSite (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.σ / 64)
      (y : F.Site F.depth) (hy : enclosingCell y = Y) :=
    htwo F F.depth (fineBonds F) (subtractTrivial f F y) (U η) (uniformField F F.depth)
      ε₁ T.E Kc μ hT (smooth_subtractTrivial hf hlow (cold η hη) y) (smooth_subtractTrivial hf hlow hflatT y) p8 hE0 p6 p7
      (fun k c X _ => entries η hη y hy k c X)
      (fun c X _ => FlatBondVariation.bondDeriv_eq_zero (subtractTrivial f F y) hσ
        (fun W γ hW => congrArg (fun a => a - f F y (uniformField F F.depth)) (hf.gauge_invariant hlow y W γ hW)) c X)
      (fun c X hX => (lowOrderBounds hf hlow hδ hE0 y hflatT c X (by decide) le_rfl hX).1)
  have hq : (F.blockSide : ℝ) = T.L := by rw [hFL]
  have hCgL : 0 ≤ Cg * (T.L : ℝ) ^ 4 := by
    have h := hCg F hodd hcub 0; rw [hq] at h
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans h
  have hM1 : M 1 * (Cg * (F.blockSide : ℝ) ^ 4) ≤ Kc := by
    rw [hq]; exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (p9 2)) hCgL) hnum.motion_bound
  have hM2 : M 2 * (Cg * (F.blockSide : ℝ) ^ 4) ≤ Kc := by
    rw [hq]; exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (p9 1)) hCgL) hnum.motion_bound
  refine ⟨fun η hη => ?_, fun η c X hη hX hdc => ?_, fun η c X hη hX hdc => ?_⟩
  · unfold cellCentredExpansion
    have h1 := abs_sum_block_le hodd hs2 Y
      (fun y => centredExpansion star T.a T.chainParams.ρA (frameRadius x) f y η V) (q := ε₁)
      (fun y hy => by
        have a := entries η hη y hy 0 Fin.elim0 Fin.elim0 (by decide) (fun i => i.elim0)
        rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero,
          show subtractTrivial f F y (uniformField F F.depth) = 0 from sub_self _, sub_zero] at a
        exact a)
    rw [hq] at h1; exact h1.trans hnum.zeroth
  · obtain ⟨α, h0, hc, -, hid, hP⟩ := motion hfac η hη c X hX
    have hKα : ∑ b ∈ fineBonds F, ‖motionComponent α ![0] b.1 b.2‖ ≤ Kc :=
      (sum_fineBonds_le (p9 1) (hCg F hodd hcub (c 0).1) _ fun b => hP 1 ![0] b.1 b.2 0 (by norm_num)).trans hM1
    have e : (fun l : Fin 1 => (Pi.single l 1 : Fin 1 → ℝ)) = ![Pi.single 0 1] :=
      funext fun l => by fin_cases l; rfl
    have hblock := blockVariationAlongMotion smoothAlongMotion_holds (by decide : 1 ≤ 3)
      id f Y hper h0 hc hid (smooth_subtractTrivial hf hlow (cold η hη))
    simp only [Function.comp_id, id_eq, e] at hblock; rw [hblock]
    refine (abs_sum_block_le hodd hs2 Y _ (q := ε₁ * Kc) (fun y hy => (compareSite η hη y hy).1 α h0 hc hKα)).trans ?_
    rw [hq]; exact hnum.first
  · have hz0 (b) : ‖(0 : StepVariable (finiteCells F)) b‖ ≤ T.σ / 64 := by
      simp only [Pi.zero_apply, norm_zero]; positivity
    obtain ⟨α, h0, hc, htree, hid, hP⟩ := motion hfac η hη c X hX
    obtain ⟨α₀, h00, hc0, htree0, hid0, hP0⟩ := motion hfac0 0 hz0 c X hX
    have hKa (l) : ∑ b ∈ fineBonds F, ‖motionComponent α ![l] b.1 b.2‖ ≤ Kc :=
      (sum_fineBonds_le (p9 1) (hCg F hodd hcub (c l).1) _ fun b => hP 1 ![l] b.1 b.2 0 (by norm_num)).trans hM1
    have hKb (l) : ∑ b ∈ fineBonds F, ‖motionComponent α₀ ![l] b.1 b.2‖ ≤ Kc :=
      (sum_fineBonds_le (p9 1) (hCg F hodd hcub (c l).1) _ fun b => hP0 1 ![l] b.1 b.2 0 (by norm_num)).trans hM1
    have hK01 : ∑ b ∈ fineBonds F, ‖motionComponent α ![0, 1] b.1 b.2‖ ≤ Kc :=
      (sum_fineBonds_le (p9 2) (hCg F hodd hcub (c 0).1) _ fun b => hP 2 ![0, 1] b.1 b.2 0 (by norm_num)).trans hM2
    obtain ⟨_, _, hsym, htri, _⟩ := hgeo.1 F hodd hcub
    have hnear (l : Fin 2) (b : F.Site F.depth × Fin 4) (hD : cellSupDist (enclosingCell b.1) (c l).1 ≤ R₃) :
        ‖motionComponent α ![l] b.1 b.2 - motionComponent α₀ ![l] b.1 b.2‖ ≤ CΘ * ((T.Ct + 1) * T.σ + εR + ωb) := by
      obtain ⟨xb, ib⟩ := b
      have hεb0 : 0 ≤ CΘ * ((T.Ct + 1) * T.σ + εR + ωb) := by positivity
      by_cases ht : IsAxialTreeBond (xb, ib)
      · show ‖motionComponent α ![l] xb ib - motionComponent α₀ ![l] xb ib‖ ≤ _
        rwa [ExpansionAtFrameLocalityAux.motionComponent_eq_zero_of_rest α xb ib (htree xb ib ht),
          ExpansionAtFrameLocalityAux.motionComponent_eq_zero_of_rest α₀ xb ib (htree0 xb ib ht), sub_zero, norm_zero]
      · have hb := hch _ ht
        have hw : ContDiffAt ℝ 3 (fun τ => coordsAboveFrame star T.a T.chainParams.ρA (frameRadius x)
            (leftTranslate (bondSpread c X τ) V) η xb ib) 0 :=
          ((hfac.analytic _ hb 2 c X).contDiffAt).add contDiffAt_const
        have hw0 : ContDiffAt ℝ 3 (fun τ => coordsAboveFrame true T.a T.chainParams.ρA (frameRadius x)
            (leftTranslate (bondSpread c X τ) (uniformField F F.top)) 0 xb ib) 0 :=
          ((hfac0.analytic _ hb 2 c X).contDiffAt).add contDiffAt_const
        have hu := ColdStepAtMirrorFrames.CentredExpansionNearUniformTopProof.norm_coordsAboveFrame_le star T.a T.chainParams.ρA T.σ (frameRadius x) V η hρ0 hρ1
          hfac.norm_add_le
          hη xb ib
        have hu0 := coordsAboveFrame_uniform (F := F) true T.a T.chainParams.ρA (frameRadius x) hz xb ib
        have hK {st : Bool} {U : F.GaugeField F.top}
          (h : FrameSmallness st T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk
          (frameRadius x) U) (ξ : StepVariable (finiteCells F)) (j : Fin 2) : ‖bondDeriv (fun V' =>
          coordsAboveFrame st T.a T.chainParams.ρA (frameRadius x) V' ξ xb ib) U ![c j] ![X j]‖ ≤ K₁ + 1 := by
          simp only [coordsAboveFrame, CentredExpansionNearUniformTopProof.bondDeriv_add_const]
          have a1 := h.deriv_bound _ hb 1 ![c j] ![X j] le_rfl (fun z => by fin_cases z; exact hX j)
          refine a1.trans ?_; rw [pow_one]
          refine (mul_le_of_le_one_right (mul_nonneg (by norm_num) hnum.first_deriv_nonneg)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
            (hnum.first_deriv.trans (le_add_of_nonneg_right zero_le_one))
        have hsz : ‖coordsAboveFrame star T.a T.chainParams.ρA (frameRadius x) V η xb ib‖ ≤ (T.Ct + 1) * T.σ := by
          rw [← interpolatedCoords_segmentEnd]
          exact (Interpolation.TopOrderNearBlock.norm_interpolatedCoords_le hη
            (fun d hd => add_le_add (hseg.2.norm_le d hd) le_rfl) hb).trans (by
              unfold ColdStepAtMirrorFrames.StepParameters.ballRadius
              linarith only [hσ])
        refine (hC F F (fun V' => coordsAboveFrame star T.a T.chainParams.ρA (frameRadius x) V' η)
          (fun V' => coordsAboveFrame true T.a T.chainParams.ρA (frameRadius x) V' 0) V (uniformField F F.top)
          c c X α α₀ xb xb ib ((T.Ct + 1) * T.σ + εR + ωb) (by positivity) hX ht ht h0 h00
          (hc xb ib) (hc0 xb ib) hw hw0 hu (by rw [hu0]; simp) hid hid0 rfl (hK hfac η) (hK hfac0 0)
          ?_ ?_).1 l
        · rw [hu0, sub_zero]; exact hsz.trans ((le_add_of_nonneg_right p3).trans (le_add_of_nonneg_right p4))
        intro j
        have hdl (z) : cellSupDist Y (c z).1 ≤ T.blockIndex :=
          le_trans (Finset.le_sup (f := fun l : Fin 2 => cellSupDist Y (c l).1) (Finset.mem_univ z)) hdc
        have hn5 := hnum.block_radius
        have hdist : 4 * cellSupDist Y (enclosingCell xb) ≤ R := by
          have hdl₁ := hdl l; have h1 := htri Y (c l).1 (enclosingCell xb)
          have h2 := hsym (c l).1 (enclosingCell xb)
          have h3 : cellSupDist (enclosingCell xb) (c l).1 ≤ R₃ := hD; omega
        have hrs := hresp F V Y hchain hs hV hn (xb, ib) (c j) (X j) hb hdist (by have := hdl j; omega) (hX j)
        have hfr := Interpolation.TopOrderNearBlock.interpolatedFrame_response_le hseg.1 hb (hX j) (hω x hx) hrs
        rw [show interpolatedFrame (segmentEnd star) T.a T.chainParams.ρA (frameRadius x) (xb, ib) =
            stepFrame star T.a T.chainParams.ρA (frameRadius x) (xb, ib) from
          funext (interpolatedFrame_segmentEnd _ _ _ _ _)] at hfr
        simp only [coordsAboveFrame, CentredExpansionNearUniformTopProof.bondDeriv_add_const]
        exact hfr.trans (by linarith only [show 0 ≤ (T.Ct + 1) * T.σ by positivity])
    have hμ (l : Fin 2) :
        ∑ b ∈ fineBonds F, ‖motionComponent α ![l] b.1 b.2 - motionComponent α₀ ![l] b.1 b.2‖ ≤ μ := by
      have hm₁ := p9 1
      refine (sum_fineBonds_le (q := (1 + 2 * M 1) * Real.exp (-(T.chainParams.κ₂ / 2 * R₃)))
        (by positivity) (hCg₂ F hodd hcub (c l).1) _ ?_).trans (by rw [hq]; exact hnum.gap_bound)
      intro b
      refine CentredExpansionNearUniformTopProof.join_near_far_bounds hκ hm₁
        (fun hb => (hnear l b hb).trans hnum.gap_near) ?_
      rw [mul_assoc, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hP 1 ![l] b.1 b.2 0 (by decide)) (hP0 1 ![l] b.1 b.2 0 (by decide)))
    have e : (fun l : Fin 2 => (Pi.single l 1 : Fin 2 → ℝ)) = ![Pi.single 0 1, Pi.single 1 1] :=
      funext fun l => by fin_cases l <;> rfl
    have hblock := blockVariationAlongMotion smoothAlongMotion_holds (by decide : 2 ≤ 3)
      id f Y hper h0 hc hid (smooth_subtractTrivial hf hlow (cold η hη))
    rw [hstep0] at hid0
    have hblock0 := blockVariationAlongMotion smoothAlongMotion_holds (by decide : 2 ≤ 3)
      id f Y hper h00 hc0 hid0 (smooth_subtractTrivial hf hlow hflatT)
    simp only [Function.comp_id, id_eq, e] at hblock hblock0; rw [hblock, hblock0, ← Finset.sum_sub_distrib]
    refine (abs_sum_block_le hodd hs2 Y _ (q := ε₁ * (Kc ^ 2 + Kc) + 2 * T.E * Kc * μ)
      (fun y hy => (compareSite η hη y hy).2 α α₀ h0 h00 hc hc0 hKa hKb hK01 hμ)).trans ?_
    rw [hq]; exact hnum.second
open CentredExpansionNearUniformTopProof (exists_mul_exp_neg_le exists_torusDecayFactor_large
  entry_constant_le final_constants_le)
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem eventually_comparisonData (hmot : motionAboveFrameStatement) (hgeo : CubicTorusCellGeometry)
    (hcutS : CutoffNearFlatField) (hrespS : DerivsNearUniformTop) {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hfirst : NearMotionComponentsOfTwoTops) : EventuallyInParameters (ComparisonData Cc) := fun a ha => by
  refine ⟨3, fun L hLo hL c hc => ?_⟩
  obtain ⟨⟨hρ0, hρ1, hs₀, hδ₂, hκ₂c, hK, hC1, hKk⟩, _⟩ := hc.classical
  have hκ₂ : 0 < c.κ₂ := by nlinarith
  obtain ⟨M, hM0, hm⟩ := hmot 3 (fun k => 16 ^ k * c.Kk k) (fun k => mul_nonneg (by positivity) (hKk k).le)
  obtain ⟨Cg, hCgp, hCg⟩ := hgeo.2 c.κ₂ hκ₂; obtain ⟨Cg₂, hCg₂p, hCg₂⟩ := hgeo.2 (c.κ₂ / 2) (by positivity)
  set L4 : ℝ := (L : ℝ) ^ 4 with hL4; have hL4p : 0 < L4 := by positivity
  set Kc : ℝ := (M 1 + M 2) * (Cg * L4) with hKcdef
  have hKc : 0 ≤ Kc := mul_nonneg (add_nonneg (hM0 1) (hM0 2)) (by positivity)
  set K₁ : ℝ := 16 * c.Kk 1 with hK₁; have hK₁0 : 0 ≤ K₁ := mul_nonneg (by norm_num) (hKk 1).le
  obtain ⟨CΘ, hCΘ, hC⟩ := hfirst (K₁ + 1) (by linarith)
  refine ⟨0, fun Ct hCt => ⟨1, one_pos, fun κ hκ _ => ?_⟩⟩
  refine ⟨1, one_pos, fun η₃ hη hη1 _ => ⟨0, fun nss _ => ?_⟩⟩
  have hδ : 0 < κ / 2 ^ 10 := by positivity
  set G₂ : ℝ := torusDecayFactor L (κ / 2 ^ 10) (2 * nss) with hG₂
  have hG₂p : 0 < G₂ := torusDecayFactor_pos _ _ _
  set ε₀ : ℝ := 2⁻¹ ^ 10 / (L4 * (1 + Kc ^ 2 + 3 * Kc) * G₂) with hε₀def; have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨R₃, hR₃⟩ := exists_mul_exp_neg_le (c := c.κ₂ / 2) (q := (1 + 2 * M 1) * (Cg₂ * L4)) (by positivity) hε₀
  rw [mul_right_comm] at hR₃
  let ε₃ := Real.exp (-(c.κ₂ * R₃)) / (CΘ + 1)
  have hε₃ : 0 < ε₃ := by unfold ε₃; positivity
  obtain ⟨R₀, hR₀⟩ := hrespS a L c ha hLo hc (ε₃ / 3) (by positivity)
  obtain ⟨R₁, hR₁4, hR₁G⟩ := exists_torusDecayFactor_large (L := L) hδ (by positivity : 0 < ε₀ / 2) (by omega)
  obtain ⟨R₂, σc, A, hR₁₂, hσc, hA, hcut⟩ := hcutS (Ct + 5) R₁ (by linarith) hR₁4
  set R : ℕ := max R₀ (max (R₂ + 3) (4 * (nss + R₃ + 1))) with hRdef
  obtain ⟨σr, hσr, hresp⟩ := hR₀ R (le_max_left _ _)
  refine ⟨min (min 1 (min σc σr)) (min (ε₀ / 2 * η₃ / (Cc * A * L4 + 1)) (ε₃ / (3 * (Ct + 1)))),
    by positivity, fun σ hσ hσ0 p hp => ?_⟩
  obtain ⟨hσb, ⟨hσ3, hσ4⟩⟩ := (le_min_iff.mp hσ0).imp id le_min_iff.mp
  obtain ⟨hσc', hσr'⟩ := le_min_iff.mp ((le_min_iff.mp hσb).2)
  refine ⟨0, fun Cs _ E hE => ?_⟩; refine ⟨max 64 (4 * R + 8), fun n₀ hn₀ => ⟨0, fun CE _ => ?_⟩⟩
  have hE0 : 0 ≤ E := by linarith
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    (eventually_mul_rpow_exp_neg_frameRadius_le_one (Ct / (ε₃ / 3)) 0 (by positivity : 0 < c.δ₂ / 4))
  refine ⟨x₀, fun y₁ hy => ?_⟩; obtain ⟨hn64, hn8⟩ := max_le_iff.mp hn₀
  have hR₂R : R₂ + 3 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₅ : 4 * (nss + R₃ + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hG1 := torusDecayFactor_pos L (κ / 2 ^ 10) nss
  have hGle : torusDecayFactor L (κ / 2 ^ 10) (nss : ℝ) ≤ G₂ :=
    torusDecayFactor_mono_of_nonneg L hδ.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) nss])
  obtain ⟨f4, f5, f6⟩ := final_constants_le (E := E) hL4p hKc hG1 hGle hE0 hε₀def
  have hGr := torusDecayFactor_pos L (κ / 2 ^ 10) (L * (R₁ - 1) : ℕ)
  have he1 := entry_constant_le (E := E) (η := η₃) (Cc := Cc) (A := A) (L4 := L4) (σ := σ) (ε := ε₀) hE0 hη hGr
    hCc hA hL4p.le hσ hε₀ hR₁G hσ3
  have he3 : CΘ * ((Ct + 1) * σ + ε₃ / 3 + ε₃ / 3) ≤ Real.exp (-(c.κ₂ * R₃)) := by
    rw [le_div_iff₀ (by positivity)] at hσ4
    refine (mul_le_mul_of_nonneg_left (show (Ct + 1) * σ + ε₃ / 3 + ε₃ / 3 ≤ ε₃ by linarith only [hσ4]) hCΘ).trans ?_
    unfold ε₃; rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [Real.exp_pos (-(c.κ₂ * R₃))]
  have hn6 : L * (R₁ - 1) + L ≤ L * R₁ := by
    obtain ⟨q, rfl⟩ : ∃ q, R₁ = q + 1 := ⟨R₁ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one]
  refine ⟨R, R₁, R₂, R₃, L * (R₁ - 1), A, Cg, Cg₂, CΘ, ε₃ / 3, ε₃ / 3, K₁, Kc, ε₀, ε₀ * E, M,
    ⟨hn8, hn64, hL, hR₂R, hR₅, hn6, by omega,
      ⟨hCc, hCΘ, by positivity, by positivity, hK₁0, hKc, hε₀.le, by positivity, hM0, hCt⟩,
      le_rfl, (hKk 1).le, he1, le_rfl, he3, hR₃, f4, f5, f6⟩,
    hC, hm, hCg, hCg₂, fun x hx => ?_, fun F W Y h1 h2 h3 h4 h5 => hcut σ F W Y hσ hσc' h1 h2 h3 h4 h5,
    fun F V Y h1 h2 h3 h4 b e X h5 h6 h7 h8 => hresp σ F V Y hσ hσr' h1 h2 h3 h4 b e X h5 h6 h7 h8⟩
  have hg := hx₀ x (hy.trans hx)
  rwa [Real.rpow_zero, mul_one, div_mul_eq_mul_div, div_le_one (by positivity : 0 < ε₃ / 3)] at hg
end NearUniformTopSteps
open NearUniformTopSteps
theorem nearUniformTopResponseStatement_holds (hAx : AxialGaugeBondBound) (hG : GaugeCovarianceOfFrame)
    (hgeo : CubicTorusCellGeometry) (htwo : SecondDerivAlongMotionsClose) (hflow : DerivBoundAlongFlow)
    (hfirst : NearMotionComponentsOfTwoTops) (hmot : motionAboveFrameStatement) (hcutS : CutoffNearFlatField)
    (hrespS : DerivsNearUniformTop) (hfb : interpolatedFramesControlled)
    (hft : FrameBoundsEventually) : nearUniformTopResponseStatement := by
  obtain ⟨Cc, hCc, hent⟩ := ExpansionAtFrameLocalityAux.exists_flow_comparison hflow
  have hQ := eventually_comparisonData hmot hgeo hcutS hrespS hCc hfirst
  refine EventuallyInParameters.mono_ordered (hQ.and (EventuallyInParameters.and hfb hft)) (fun T hd h => ?_)
  exact nearUniformTopResponse_of_constants hAx hG hgeo htwo
    (fun y hf => hent y y hf (fun h₁ _ => hf.locality h₁ y)) hd h.2.1 h.2.2 h.1
end YangMills.Construction.ResponseInTheExpansion
