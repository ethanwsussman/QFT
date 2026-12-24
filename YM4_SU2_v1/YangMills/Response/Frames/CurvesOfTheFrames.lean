import YangMills.Response.Frames.PlainChainAtLevelZeroProof
import YangMills.Response.Coupling.EnergyAtTheLeastFieldHasKernelsProof
import YangMills.Polymers.Chains.AnalyticSharesOfAColdTopProof
import YangMills.Minimizers.AxialLadder
import YangMills.Response.Observables.AxialGaugeOnABox
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical Quaternion Topology
open BlockAverages Interpolation Calculus
variable {F : BlockFrame}
namespace FrameCurves
theorem chartCoordinates_add_smul (dw₁ dw₂ : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (dv₁ dv₂ : F.Site F.top → Fin 4 → imaginaryQuaternions) (θ : ℝ) :
    chartCoordinates (fun x i => dw₁ x i + θ • dw₂ x i) (fun y i => dv₁ y i + θ • dv₂ y i) =
      chartCoordinates dw₁ dv₁ + θ • chartCoordinates dw₂ dv₂ := funext fun n => by
  simp only [chartCoordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases (chartCoordinateEquiv F).symm n with p | p <;> simp [coordinateOfIndex]
theorem analyticAt_chartCoordinates {k : ℕ} (f : F.Site F.depth → Fin 4 → (Fin k → ℝ) → imaginaryQuaternions)
    (g : F.Site F.top → Fin 4 → (Fin k → ℝ) → imaginaryQuaternions)
    (hf : ∀ b ∈ chordBonds (finiteCells F), AnalyticAt ℝ (f b.1 b.2) 0) (hg : ∀ y i, AnalyticAt ℝ (g y i) 0) :
    AnalyticAt ℝ (fun τ => chartCoordinates (fun x i => f x i τ) (fun y i => g y i τ)) 0 := by
  rw [analyticAt_pi_iff]; intro n; simp only [chartCoordinates]
  rcases (chartCoordinateEquiv F).symm n with p | p
  · exact ((imaginaryCoordCLM p.2).analyticAt _).comp (hf p.1.1 p.1.2)
  · exact ((imaginaryCoordCLM p.2).analyticAt _).comp (hg _ _)
theorem iteratedFDeriv_chartCoordinates {k p : ℕ} (f : F.Site F.depth → Fin 4 → (Fin k → ℝ) → imaginaryQuaternions)
    (g : F.Site F.top → Fin 4 → (Fin k → ℝ) → imaginaryQuaternions) (hf : ∀ b ∈ chordBonds (finiteCells F),
    AnalyticAt ℝ (f b.1 b.2) 0) (hg : ∀ y i, AnalyticAt ℝ (g y i) 0) (vs : Fin p → Fin k → ℝ) :
    iteratedFDeriv ℝ p (fun τ => chartCoordinates (fun x i => f x i τ) (fun y i => g y i τ)) 0 vs =
    chartCoordinates (fun x i => iteratedFDeriv ℝ p (f x i) 0 vs) (fun y i => iteratedFDeriv ℝ p (g y i) 0 vs) := by
  have hΦ := (analyticAt_chartCoordinates f g hf hg).contDiffAt (n := (p : WithTop ℕ∞))
  funext n; rw [Estimates.iteratedFDeriv_proj_apply hΦ]
  have coord (α : Fin 3) (φ : (Fin k → ℝ) → imaginaryQuaternions) (hφ : AnalyticAt ℝ φ 0) :
      iteratedFDeriv ℝ p (fun τ => imaginaryCoord α (φ τ)) 0 vs = imaginaryCoord α (iteratedFDeriv ℝ p φ 0 vs) :=
    congrArg (fun T => T vs) (ContinuousLinearMap.iteratedFDeriv_comp_left (imaginaryCoordCLM α)
      (hφ.contDiffAt (n := (p : WithTop ℕ∞))) (i := p) le_rfl)
  simp only [chartCoordinates]; rcases (chartCoordinateEquiv F).symm n with q | q
  · exact coord q.2 _ (hf q.1.1 q.1.2)
  · exact coord q.2 _ (hg q.1.1.1 q.1.1.2)
theorem weightedNorm_chartCoordinates_le (ψ : F.Cell → ℝ) (hψ : ∀ z, 0 ≤ ψ z)
    (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    _root_.YangMills.Construction.Calculus.weightedNorm (fun n => ψ (directionCell (chartDirections F n))) (chartCoordinates dw dv) ≤
      3 * (∑ b : ↥(chordBonds (finiteCells F)), ‖dw b.1.1 b.1.2‖ * ψ (enclosingCell b.1.1) +
        ∑ b : ↥(innerBonds (finiteCells F) F.top), ‖dv b.1.1 b.1.2‖ * ψ b.1.1) := by
  unfold _root_.YangMills.Construction.Calculus.weightedNorm
  have e1 : ∑ n, |chartCoordinates dw dv n| * ψ (directionCell (chartDirections F n)) =
      ∑ ι : ChartCoordinateIndex F, |coordinateOfIndex dw dv ι| * ψ (directionCell (directionOfIndex ι)) :=
    (chartCoordinateEquiv F).symm.sum_comp
      (fun ι => |coordinateOfIndex dw dv ι| * ψ (directionCell (directionOfIndex ι)))
  rw [e1, Fintype.sum_sum_type, mul_add]
  have coord (v : imaginaryQuaternions) (z : F.Cell) : ∑ α, |imaginaryCoord α v| * ψ z ≤ 3 * (‖v‖ * ψ z) := by
    calc _ ≤ ∑ _ : Fin 3, ‖v‖ * ψ z :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (FiniteBondPerturbations.abs_imaginaryCoord_le α v) (hψ z)
         _ = _ := by simp
  refine add_le_add ?_ ?_ <;> rw [Fintype.sum_prod_type, Finset.mul_sum] <;>
    refine Finset.sum_le_sum fun b _ => ?_
  · exact coord (dw b.1.1 b.1.2) (enclosingCell b.1.1)
  · exact coord (dv b.1.1 b.1.2) b.1.1
theorem chartCoordinates_zero : chartCoordinates (F := F) (fun _ _ => 0) (fun _ _ => 0) = 0 := funext fun n => by
  simp only [chartCoordinates, Pi.zero_apply]
  rcases (chartCoordinateEquiv F).symm n with p | p <;> simp [coordinateOfIndex]
theorem norm_imaginaryUnit (α : Fin 3) : ‖imaginaryUnit α‖ = 1 := by
  have he : imaginaryUnit α = BondMoves.imaginaryBasis α := by fin_cases α <;> rfl
  rw [he, BondMoves.norm_imaginaryBasis]
theorem norm_directionVector_chartDirections (n : Fin (chartDimension F)) :
    ‖directionVector (chartDirections F n)‖ = 1 := by
  unfold chartDirections; generalize (chartCoordinateEquiv F).symm n = ι
  rcases ι with p | p <;> exact norm_imaginaryUnit p.2
def frameCurve (star : Bool) (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) : Fin (chartDimension F) → ℝ :=
  chartCoordinates (fun x i => stepFrame star a ρ m (x, i) (leftTranslate (bondSpread c X τ) V) - stepFrame star a ρ m (x, i) V)
    (bondSpread c X τ)
def frameGapCurve (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) : Fin (chartDimension F) → ℝ :=
  chartCoordinates (fun x i => frameGap a ρ m (x, i) (leftTranslate (bondSpread c X τ) V)) (fun _ _ => 0)
theorem frameCurve_zero (star : Bool) (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : frameCurve star a ρ m V c X 0 = 0 := by
  rw [frameCurve, ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero]
  have e : bondSpread c X 0 = fun _ _ => 0 := funext fun y => funext fun i => by simp [bondSpread]
  simp only [sub_self, e]; exact chartCoordinates_zero
theorem frameGapCurve_zero (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) :
    frameGapCurve a ρ m V c X 0 = chartCoordinates (fun x i => frameGap a ρ m (x, i) V) (fun _ _ => 0) := by
  rw [frameGapCurve, ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero]
theorem interpolatedFrame_eq (θ a ρ : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) :
    interpolatedFrame θ a ρ m b V = stepFrame true a ρ m b V + θ • frameGap a ρ m b V := by
  unfold interpolatedFrame frameGap; module
theorem smul_gapCoordinates (θ a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    θ • chartCoordinates (fun x i => frameGap a ρ m (x, i) V) (fun _ _ => 0) =
      chartCoordinates (fun x i => θ • frameGap a ρ m (x, i) V) (fun _ _ => 0) := by
  simpa only [chartCoordinates_zero, zero_add, smul_zero] using (chartCoordinates_add_smul
    (F := F) (fun _ _ => 0) (fun x i => frameGap a ρ m (x, i) V) (fun _ _ => 0) (fun _ _ => 0) θ).symm
theorem analyticAt_of_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E → ℝ) (p : E)
    (h : ∀ σ, A (p + σ) = B σ) (hB : AnalyticAt ℝ B 0) : AnalyticAt ℝ A p := by
  have e : A = B ∘ fun σ => σ - p := funext fun σ => by simpa only [add_sub_cancel] using! h (σ - p)
  exact e.symm ▸ AnalyticAt.comp_of_eq hB (analyticAt_id.sub analyticAt_const) (sub_self _)
theorem exp_decay_le_prod {l D : ℕ} {δ β : ℝ} (hβ0 : 0 ≤ β) (hβ : (l : ℝ) * β ≤ δ)
    (d : Fin l → ℕ) (hd : ∀ i, d i ≤ D) : Real.exp (-(δ * D)) ≤ ∏ i, Real.exp (-(β * d i)) := by
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff]
  calc ∑ i, β * d i ≤ ∑ _ : Fin l, β * (D : ℝ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd i)) hβ0
       _ = (l : ℝ) * β * D := by simp [mul_assoc]
       _ ≤ δ * D := mul_le_mul_of_nonneg_right hβ (by positivity)
theorem bondListDistance_le_add (Y z : F.Cell) {p : ℕ}
    (e : Fin p → F.Site F.top × Fin 4) : bondListDistance Y e ≤ cellSupDist z Y + bondListDistance z e := by
  refine Finset.sup_le fun l _ => (FlatResponseSums.cellSupDist_triangle Y z (e l).1).trans ?_
  rw [FlatResponseSums.cellSupDist_comm Y z]
  exact Nat.add_le_add le_rfl (Finset.le_sup (f := fun l => cellSupDist z (e l).1) (Finset.mem_univ l))
theorem sum_chordBonds_weighted_le (β β₀ M Sg : ℝ) (Y : F.Cell) {p : ℕ} (e : Fin p → F.Site F.top × Fin 4)
    (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) (hβ₀ : 0 ≤ β₀) (hM : 0 ≤ M)
    (hSg : ∑ b ∈ fineBonds F, Real.exp (-((β - β₀) * cellSupDist (enclosingCell b.1) Y)) ≤ Sg)
    (hdw : ∀ b ∈ chordBonds (finiteCells F),
      ‖dw b.1 b.2‖ ≤ M * Real.exp (-(β₀ * bondListDistance (enclosingCell b.1) e))) :
    ∑ b : ↥(chordBonds (finiteCells F)), ‖dw b.1.1 b.1.2‖ * Real.exp (-(β * cellSupDist Y (enclosingCell b.1.1))) ≤
      M * Sg * Real.exp (-(β₀ * bondListDistance Y e)) := by
  rw [Finset.sum_coe_sort (chordBonds (finiteCells F))
      (fun b => ‖dw b.1 b.2‖ * Real.exp (-(β * cellSupDist Y (enclosingCell b.1)))), mul_right_comm M]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hSg (by positivity)); rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun b hb => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    ColdStepAtMirrorFrames.chordBonds_subset_fineBonds (fun _ _ _ => by positivity))
  have ht : (bondListDistance Y e : ℝ) ≤ cellSupDist (enclosingCell b.1) Y + bondListDistance (enclosingCell b.1) e := by
    exact_mod_cast bondListDistance_le_add Y (enclosingCell b.1) e
  refine le_trans (mul_le_mul_of_nonneg_right (hdw b hb) (Real.exp_pos _).le) ?_
  rw [FlatResponseSums.cellSupDist_comm Y, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht hβ₀])) hM
theorem sum_innerBonds_top_weighted_le (hs : ∀ i, 2 ≤ F.extent i) (β β₀ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ β)
    (Y : F.Cell) {k p : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (e : Fin p → Fin k) (hp : 0 < p) : ∑ b : ↥(innerBonds (finiteCells F) F.top),
    ‖iteratedFDeriv ℝ p (fun τ : Fin k → ℝ => bondSpread c X τ b.1.1 b.1.2) 0 (fun l => Pi.single (e l) 1)‖ *
    Real.exp (-(β * cellSupDist Y b.1.1)) ≤ Real.exp (-(β₀ * bondListDistance Y (c ∘ e))) := by
  have hmap (y i) : (fun τ : Fin k → ℝ => bondSpread c X τ y i) = bondSpreadCLM c X y i := funext fun τ => by
    rw [bondSpreadCLM_apply]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hval (y) (i) : iteratedFDeriv ℝ (0 + 1) (fun τ : Fin k → ℝ => bondSpread c X τ y i) 0
        (fun l => Pi.single (e l) 1) = if c (e 0) = (y, i) then X (e 0) else 0 := by
      rw [hmap]; change iteratedFDeriv ℝ 1 (bondSpreadCLM c X y i) 0 (fun l => Pi.single (e l) 1) = _
      rw [iteratedFDeriv_one_apply, (bondSpreadCLM c X y i).fderiv, bondSpreadCLM_apply]
      exact AnalyticCellShares.bondSpread_single c X (e 0) (y, i)
    simp only [hval]
    have hb : c (e 0) ∈ innerBonds (finiteCells F) F.top := ChartedEnergyCoordinates.mem_innerBonds_top hs _
    rw [Fintype.sum_eq_single (⟨c (e 0), hb⟩ : ↥(innerBonds (finiteCells F) F.top))]
    · simp only [Prod.mk.eta, if_true, hX (e 0), one_mul]; apply Real.exp_le_exp.mpr
      have h1 : bondListDistance Y (c ∘ e) = cellSupDist Y (c (e 0)).1 := by
        simp [bondListDistance, Finset.univ_unique]
      rw [h1]; nlinarith
    · intro b hne; simp [(show c (e 0) ≠ (b.1.1, b.1.2) from fun h => hne (Subtype.ext (by simpa using h.symm)))]
  · have hz (y) (i) : iteratedFDeriv ℝ (q + 1) (fun τ : Fin k → ℝ => bondSpread c X τ y i) 0 = 0 := by
      rw [hmap]
      simpa only [zero_add] using GaugeAlongMotion.iteratedFDeriv_const_add_clm_of_two_le
        (bondSpreadCLM c X y i) 0 (r := q + 1) (Nat.succ_le_succ hq) 0
    simp only [hz, ContinuousMultilinearMap.zero_apply, norm_zero, zero_mul, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
theorem eventually_isSmallCurvature {k : ℕ} (hs : ∀ i, 2 ≤ F.extent i) {s : ℝ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) {V : F.GaugeField F.top} (hV : IsSmallCurvature s V) :
    ∀ᶠ τ : Fin k → ℝ in 𝓝 0, IsSmallCurvature s (leftTranslate (bondSpread c X τ) V) := by
  letI : Finite F.Cell := F.finite_cell_of_extent_ne_zero fun i => by have := hs i; omega
  exact ColdStepAtMirrorFrames.eventually_isSmallCurvature_of_bondSpread hV c X
end FrameCurves

section
open FrameCurves
namespace FrameDensity
open FrameObservable
def observe (G : ChartFunction F) (s a ρ : ℝ) (m : ℕ) (W : F.GaugeField F.top) : ℝ :=
  G (fun z i => interpolatedFrame s a ρ m (z, i) W) W
def partMaxDist (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (I : Finset (Fin k)) : ℕ :=
  I.sup fun l => cellSupDist Y (c l).1
theorem partMaxDist_image (Y : F.Cell) {k p : ℕ} (c : Fin k → F.Site F.top × Fin 4) (e : Fin p → Fin k) :
    partMaxDist Y c (Finset.univ.image e) = bondListDistance Y (c ∘ e) := by
  unfold partMaxDist bondListDistance; rw [Finset.sup_image]; rfl
theorem prod_exp_partMaxDist_le (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (β₀ : ℝ) (hβ₀ : 0 ≤ β₀)
    (P : OrderedFinpartition k) :
    ∏ i, Real.exp (-(β₀ * partMaxDist Y c (Finset.univ.image (P.emb i)))) ≤ Real.exp (-(β₀ * bondListDistance Y c)) := by
  have hd : bondListDistance Y c ≤ ∑ i, partMaxDist Y c (Finset.univ.image (P.emb i)) := by
    refine Finset.sup_le fun l _ => ?_
    have hi : l ∈ Finset.univ.image (P.emb (P.index l)) :=
      Finset.mem_image.mpr ⟨P.invEmbedding l, Finset.mem_univ _, P.emb_invEmbedding l⟩
    exact (Finset.le_sup (f := fun j => cellSupDist Y (c j).1) hi).trans
      (Finset.single_le_sum (f := fun i => partMaxDist Y c (Finset.univ.image (P.emb i)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (P.index l)))
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hβ₀))
private def curveBound (C S : ℝ) := max 1 (max (3 * (C * S + 1)) (3 * S))
private theorem segment_bound {L : ℕ} {a C K : ℝ} {c : ColdChainParameters}
    (hc : c.Admissible a L) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {F : BlockFrame} {k m : ℕ} {σ ω : ℝ} {V : F.GaugeField F.top},
      FramesNearAtTop L a σ C ω c m V → Odd F.blockSide → IsBlockTorus L F →
      (∀ i, 2 ≤ F.extent i) → ∀ Y : F.Cell, 0 ≤ ω → ω ≤ 1 →
      ∀ (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ G : ChartFunction F,
      (∀ (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) W,
        (∀ b ∈ chordBonds (finiteCells F), w b.1 b.2 = w' b.1 b.2) → G w W = G w' W) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (l : ℕ) (q : Fin l → ChartDirection F),
        let w := fun z i => interpolatedFrame θ a c.ρA m (z, i) V
        AnalyticAt ℝ (alongDirections G w V q) 0 ∧ (1 ≤ l → l ≤ 4 → (∀ j, ‖directionVector (q j)‖ = 1) →
          |mixedKernel G w V q| ≤ K * Real.exp (-(c.δ₁ * directionReach Y q)))) →
      AnalyticAt ℝ (fun τ => observe G s a c.ρA m (leftTranslate (bondSpread e X τ) V)) 0 ∧
      AnalyticAt ℝ (fun τ => observe G 0 a c.ρA m (leftTranslate (bondSpread e X τ) V)) 0 ∧ (k ≤ 3 → AreUnitVectors X →
        |bondDeriv (observe G s a c.ρA m) V e X - bondDeriv (observe G 0 a c.ρA m) V e X| ≤
          B * ω * Real.exp (-(c.δ₂ / 4 * bondListDistance Y e))) := by
  let β := c.δ₁ / 4
  have hδ₂ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  have hβ₀ : 0 ≤ c.δ₂ / 4 := by positivity
  have hβ : c.δ₂ / 4 < β := by unfold β; linarith [hc.inequalities.2.1]
  obtain ⟨Cg, -, hsum⟩ := TorusCells.cubicTorusCellGeometry.2 _ (sub_pos.mpr hβ)
  let S := Cg * (L : ℝ) ^ 4
  obtain ⟨B, hB, hseg⟩ := orderBound (fun k => segmentConstant k K (curveBound C S)) 3; refine ⟨B, hB, ?_⟩
  intro F k m σ ω V hfr hodd hF hs2 Y hω hω1 e X s hs G hG hker
  let W (τ : Fin k → ℝ) := leftTranslate (bondSpread e X τ) V
  let w (θ : ℝ) := fun z i => interpolatedFrame θ a c.ρA m (z, i) V
  let f := alongDirections G (fun x i => stepFrame true a c.ρA m (x, i) V) V (chartDirections F)
  let P := frameCurve true a c.ρA m V e X; let D := frameGapCurve a c.ρA m V e X
  have hcoord := ChartedEnergyCoordinates.inCoordinates hs2 G hG; dsimp only at hcoord
  have hform (θ : ℝ) : (fun τ => observe G θ a c.ρA m (W τ)) = f ∘ fun τ => P τ + θ • D τ :=
    funext fun τ => by
      simp only [observe, W, f, P, D, Function.comp, alongDirections, frameCurve, frameGapCurve]
      rw [← chartCoordinates_add_smul, (hcoord _ _ V _).1]
      simp only [interpolatedFrame_eq, smul_zero, add_zero, ← add_assoc, add_sub_cancel]
  have hshift (θ : ℝ) (σ) : f (θ • D 0 + σ) = alongDirections G (w θ) V (chartDirections F) σ := by
    unfold f D alongDirections; rw [frameGapCurve_zero, smul_gapCoordinates, (hcoord _ _ V (fun _ _ => 0)).2 σ]
    simp only [w, interpolatedFrame_eq]
  have ha (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℝ f (θ • D 0) :=
    analyticAt_of_shift _ _ _ (hshift θ) (hker θ hθ _ (chartDirections F)).1
  have an := (hfr.small true).analytic; have an' := (hfr.small false).analytic
  have hP : AnalyticAt ℝ P 0 := analyticAt_chartCoordinates
    (fun x i τ => stepFrame true a c.ρA m (x, i) (W τ) - stepFrame true a c.ρA m (x, i) V)
    (fun y i τ => bondSpread e X τ y i) (fun b hb => (an b hb k e X).sub analyticAt_const) (analyticAt_bondSpread e X)
  have hD : AnalyticAt ℝ D 0 := analyticAt_chartCoordinates (fun x i τ => frameGap a c.ρA m (x, i) (W τ))
    (fun _ _ _ => 0) (fun b hb => (an' b hb k e X).sub (an b hb k e X)) (fun _ _ => analyticAt_const)
  have han (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℝ (fun τ => observe G θ a c.ρA m (W τ)) 0 := by
    rw [hform]; refine AnalyticAt.comp_of_eq (ha θ hθ) (hP.fun_add (hD.fun_const_smul (c := θ))) ?_
    simp [P, frameCurve_zero]
  refine ⟨han s hs, han 0 ⟨le_rfl, zero_le_one⟩, fun hk hX => ?_⟩
  unfold bondDeriv; rw [hform s, hform 0]; simp only [zero_smul, add_zero]
  have hS := hsum F hodd hF.2 Y; rw [hF.1] at hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hseg k hk) hω) (Real.exp_pos _).le)
  have hgap : 3 * (ω * S) ≤ curveBound C S * ω := by
    rw [mul_comm ω, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hω
  have weighted := FrameCurves.weightedNorm_chartCoordinates_le (F := F)
    (fun z => Real.exp (-(β * cellSupDist Y z))) (fun z => (Real.exp_pos _).le)
  let base (x : F.Site F.depth) (i : Fin 4) (τ : Fin k → ℝ) :=
    stepFrame true a c.ρA m (x, i) (W τ) - stepFrame true a c.ρA m (x, i) V
  let gap (x : F.Site F.depth) (i : Fin 4) (τ : Fin k → ℝ) := frameGap a c.ρA m (x, i) (W τ)
  have hbase (b) (hb : b ∈ chordBonds (finiteCells F)) : AnalyticAt ℝ (base b.1 b.2) 0 :=
    (an b hb k e X).sub analyticAt_const
  have hdiff (b) (hb : b ∈ chordBonds (finiteCells F)) : AnalyticAt ℝ (gap b.1 b.2) 0 :=
    (an' b hb k e X).sub (an b hb k e X)
  have hP0 : P 0 = 0 := frameCurve_zero true a c.ρA m V e X
  have hCB : 1 ≤ curveBound C S := le_max_left _ _
  with_reducible
    refine Calculus.iteratedDerivCompSegmentDiffBound_holds (chartDimension F) k f P D
      (fun n => Real.exp (-(β * cellSupDist Y (directionCell (chartDirections F n))))) K (curveBound C S) ω s
      (Real.exp (-(c.δ₂ / 4 * bondListDistance Y e))) (fun I => Real.exp (-(c.δ₂ / 4 * partMaxDist Y e I)))
      (fun _ => (Real.exp_pos _).le) hP0 hP hD ha ?_ ?_ ?_ ?_ ?_ (prod_exp_partMaxDist_le Y e _ hβ₀) hK hCB hω hω1 hs
  · intro θ hθ l hl hl' r
    rw [← iteratedFDeriv_comp_add_left_zero, funext (hshift θ),
      iteratedFDeriv_alongDirections_eq_mixedKernel _ _ _ _ _ (hker θ hθ _ (chartDirections F)).1]
    refine ((hker θ hθ l (chartDirections F ∘ r)).2 hl (by omega)
      (fun j => norm_directionVector_chartDirections _)).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_decay_le_prod (show 0 ≤ β from hβ₀.trans hβ.le) ?_ _ ?_) hK
    · have hl4 : (l : ℝ) ≤ 4 := by exact_mod_cast (show l ≤ 4 by omega)
      unfold β; nlinarith only [hl4, hc.positivity.1]
    · exact fun i => Finset.le_sup (f := fun j => cellSupDist Y (directionCell (chartDirections F (r j))))
        (Finset.mem_univ i)
  · intro p u hp hu; have hpk : p ≤ k := by simpa using Fintype.card_le_of_injective u hu
    rw [partMaxDist_image]; let vs := fun l : Fin p => (Pi.single (u l) 1 : Fin k → ℝ)
    have diff := iteratedFDeriv_chartCoordinates base (fun y i τ => bondSpread e X τ y i)
      hbase (analyticAt_bondSpread e X) vs
    unfold P frameCurve; rw [diff]
    refine (weighted _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 3 * (C * S + 1) ≤ curveBound C S from le_max_of_le_right (le_max_left _ _)) (Real.exp_pos _).le))
    rw [mul_assoc 3, add_mul (C * S) 1, one_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (sum_chordBonds_weighted_le β _ C S Y (e ∘ u)
        (fun x i => iteratedFDeriv ℝ p (base x i) 0 vs) hβ₀ hC hS (@fun b hb => ?_))
      (sum_innerBonds_top_weighted_le hs2 β _ hβ₀ hβ.le Y e X hX u hp)) (by norm_num)
    have h := Subfamily.iteratedFDeriv_bondSpread_subfamily (stepFrame true a c.ρA m b)
      V e X u (an b hb k e X).contDiffAt
    unfold base W vs
    rw [iteratedFDeriv_sub_const_eq_of_ne_zero hp.ne'
      (fun τ : Fin k → ℝ => stepFrame true a c.ρA m b (leftTranslate (bondSpread e X τ) V)), h]
    exact (hfr.small true).deriv_decay b hb p _ _ hp (hpk.trans hk) (fun l => hX _)
  · intro p u hp hu; have hpk : p ≤ k := by simpa using Fintype.card_le_of_injective u hu
    let vs := fun l : Fin p => (Pi.single (u l) 1 : Fin k → ℝ)
    have diff := iteratedFDeriv_chartCoordinates gap (fun _ _ _ => (0 : imaginaryQuaternions))
      hdiff (fun _ _ => analyticAt_const) vs
    unfold D frameGapCurve; rw [partMaxDist_image, diff]
    refine (weighted _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le))
    simp only [iteratedFDeriv_const_of_ne hp.ne', Pi.zero_apply, ContinuousMultilinearMap.zero_apply, norm_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [mul_assoc 3]
    refine mul_le_mul_of_nonneg_left (sum_chordBonds_weighted_le β _ ω S Y (e ∘ u)
      (fun x i => iteratedFDeriv ℝ p (gap x i) 0 vs) hβ₀ hω hS (@fun b hb => ?_)) (by norm_num)
    unfold gap W vs
    rw [Subfamily.iteratedFDeriv_bondSpread_subfamily (frameGap a c.ρA m b) V e X u (hdiff b hb).contDiffAt]
    exact hfr.gap_decay b hb p _ _ hp (hpk.trans hk) (fun l => hX _)
  · unfold D; rw [frameGapCurve_zero]; refine (weighted _ _).trans (le_trans ?_ hgap)
    have h := sum_chordBonds_weighted_le β _ ω S Y (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4)
      (fun x i => frameGap a c.ρA m (x, i) V) hβ₀ hω hS (fun b hb => by
        simpa [bondListDistance] using hfr.gap b hb)
    simpa [bondListDistance] using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 by norm_num)
  · exact fun _ => (Real.exp_pos _).le
theorem iteratedFDeriv_neg_mul_sub {k : ℕ} (x : ℝ) (u v : (Fin k → ℝ) → ℝ) (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (vs : Fin k → Fin k → ℝ) : iteratedFDeriv ℝ k (fun τ => -x * (u τ - v τ)) 0 vs =
      -x * (iteratedFDeriv ℝ k u 0 vs - iteratedFDeriv ℝ k v 0 vs) := by
  have hu' : ContDiffAt ℝ k u 0 := hu.contDiffAt
  have hv' : ContDiffAt ℝ k v 0 := hv.contDiffAt
  change iteratedFDeriv ℝ k ((-x) • (u - v)) 0 vs = _
  rw [iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k (u - v) 0 from hu'.sub hv'), iteratedFDeriv_sub_apply hu' hv']
  rfl
end FrameDensity
open FrameDensity in
theorem frameDensityOnTorus_holds (hKer : CellEnergyKernelBound) : FrameDensityOnTorus := by
  intro a L c ha hL hL40 hc C hC; obtain ⟨Ck, -, hker⟩ := hKer a L c ha hL hL40 hc
  have hσA : c.s₀ ≤ c.σA := by linarith [hc.classical.1.2.2.1, hc.inequalities.2.2.1]
  obtain ⟨Kq, hKq0, hKql⟩ := orderBound Ck 4
  obtain ⟨B, hB, bound⟩ := segment_bound hc (zero_le_one.trans hC) (zero_le_one.trans hKq0)
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩; intro x σ ω s m F V hx hs hss hω0 hω1 hch hV hfr Y
  have hodd : Odd F.blockSide := by rw [hch.1]; exact hL
  have hs2 := hch.2.extent_ge (by decide : 2 ≤ 64)
  have hleastAt (V' : F.GaugeField F.top) (hV' : IsSmallCurvature s V') :
      minimalCellShare a (finiteCells F) Y V' = cellEnergyShare a Y (fun z i => stepFrame true a c.ρA m (z, i) V') V' := by
    have h1 := (hc.classical.2 F s V' hch hs hss hV').1
    have h2 := (hc.estimates F s V' hch hs (hss.trans hσA) hV').cellShares.2.2.1
    rw [← cellEnergyShareAtMinimizingChart_proof F a c.ρA _ V' (by linarith) hodd hs2 h1 h2 Y]; rfl
  let U (θ : ℝ) := observe (cellEnergyShare a Y) θ a c.ρA m
  have hjet {k : ℕ} (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :=
    bound hfr hodd hch hs2 Y hω0 hω1 e X (s := 1) ⟨zero_le_one, le_rfl⟩ (cellEnergyShare a Y)
      (fun w w' W h => by
        unfold cellEnergyShare
        rw [blocksCoverLowerLevel.chartedField_congr hodd (fun i => by have := hs2 i; omega) W h])
      (fun θ hθ l q => by
        obtain ⟨ha, hd⟩ := hker F _ V hch (hfr.between θ hθ) Y l q
        exact ⟨ha, fun h1 h4 hq => (hd h1 hq).trans (mul_le_mul_of_nonneg_right (hKql l h4) (Real.exp_pos _).le)⟩)
  have hform {k : ℕ} (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
      (fun τ => frameDensity false a c.ρA x m Y (leftTranslate (bondSpread e X τ) V)) =ᶠ[𝓝 0]
        fun τ => -x * (U 1 (leftTranslate (bondSpread e X τ) V) - U 0 (leftTranslate (bondSpread e X τ) V)) := by
    filter_upwards [eventually_isSmallCurvature hs2 e X hV] with τ hτ
    simp [frameDensity, hleastAt _ hτ, U, observe, interpolatedFrame]
  refine ⟨@fun k e X => ?_, @fun k e X hk hX => ?_⟩
  · obtain ⟨hu, hv, -⟩ := hjet e X; exact (analyticAt_const.mul (hu.sub hv)).congr (hform e X).symm
  · obtain ⟨hu, hv, hd⟩ := hjet e X; unfold bondDeriv
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (hform e X) k).eq_of_nhds,
      iteratedFDeriv_neg_mul_sub x _ _ hu hv, abs_mul, abs_neg, abs_of_nonneg hx, mul_assoc x _ ω, mul_assoc x]
    exact mul_le_mul_of_nonneg_left (hd hk hX) hx
end
open scoped ContDiff in
open Estimates GaugeAlongMotion in
theorem directionFieldJets {F : BlockFrame} [∀ i, NeZero (F.period F.top i)] {k : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : F.GaugeField F.top → E} {W : F.GaugeField F.top} (hG : IsBondAnalyticAt G W)
    (J : Fin k → Finset (F.Cell × Fin 4)) (ξ : Fin k → F.Cell → Fin 4 → imaginaryQuaternions)
    (hξ : ∀ l z i, (z, i) ∉ J l → ξ l z i = 0) :
    let f := fun τ : Fin k → ℝ => G (leftTranslate (fun z i => ∑ l, τ l • ξ l z i) W)
    AnalyticAt ℝ f 0 ∧ iteratedFDeriv ℝ k f 0 (fun l => Pi.single l 1) =
      ∑ r ∈ Fintype.piFinset J, bondDeriv G W r (fun l => ξ l (r l).1 (r l).2) := by
  dsimp only
  have ha : AnalyticAt ℝ (chartPullback G W) 0 :=
    (contDiffAt_chartPullback (p := ω) (G := G) (W := W) (fun q b X => (hG q b X).contDiffAt)).analyticAt
  refine ⟨?_, mixedDerivAlong_sum ha.contDiffAt J ξ (fun l b => hξ l b.1 b.2)⟩
  let u (l : Fin k) (b : F.Cell × Fin 4) := ξ l b.1 b.2
  have hfun : (fun τ : Fin k → ℝ => G (leftTranslate (fun z i => ∑ l, τ l • ξ l z i) W)) =
      chartPullback G W ∘ coordinateCombination u := funext fun τ => by
    have h : bondCurry (coordinateCombination u τ) = fun z i => ∑ l, τ l • ξ l z i :=
      funext fun z => funext fun i => by simp [bondCurry, coordinateCombination_apply, u, Finset.sum_apply]
    simp only [chartPullback, Function.comp, h]
  rw [hfun]
  exact (show AnalyticAt ℝ (chartPullback G W) (coordinateCombination u 0) by simpa using ha).comp
    ((coordinateCombination u).analyticAt 0)

section
open FrameObservable
namespace InterpolatedSlopeLemmas

private theorem update_slope (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) (u : ℝ) :
    Function.update w b.1 (Function.update (w b.1) b.2 (w b.1 b.2 + u • e)) = fun x i =>
      w x i + u • directionCoordinate (Sum.inl (b.1, b.2, e) : ChartDirection F) x i := by
  funext x i; by_cases hx : x = b.1
  · subst x; by_cases hi : i = b.2
    · simp [directionCoordinate, hi]
    · simp [directionCoordinate, hi, Ne.symm hi]
  · simp [directionCoordinate, hx, Ne.symm hx]

/-- Differentiating a slope in a list of directions appends its bond to the energy kernel. -/
private theorem slope_kernel {l : ℕ} (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) (q : Fin l → ChartDirection F)
    (ha : AnalyticAt ℝ (chartRestriction a w V (Fin.snoc q (Sum.inl (b.1, b.2, e)))) 0) :
    let G : ChartFunction F := fun p W => chartedSlope a p W b e
    AnalyticAt ℝ (alongDirections G w V q) 0 ∧
      mixedKernel G w V q = chartMixedDeriv a w V (Fin.snoc q (Sum.inl (b.1, b.2, e))) := by
  intro G
  let d : ChartDirection F := .inl (b.1, b.2, e); let r : Fin (l + 1) → ChartDirection F := Fin.snoc q d
  let A := chartRestriction a w V r; have ha : AnalyticAt ℝ A 0 := ha
  let L := Subfamily.subfamilyMap (Fin.castSucc : Fin l → Fin (l + 1))
  let v : Fin (l + 1) → ℝ := Pi.single (Fin.last l) 1; let H := fun z => fderiv ℝ A z v
  have hh : AnalyticAt ℝ H 0 := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.fderiv
  have hev : alongDirections G w V q =ᶠ[𝓝 0] H ∘ L := by
    have ht : Filter.Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [ht.eventually ha.eventually_analyticAt] with τ hτ
    change chartedSlope a _ _ b e = fderiv ℝ A (L τ) v
    rw [← hτ.differentiableAt.lineDeriv_eq_fderiv]; unfold lineDeriv chartedSlope
    refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun u => ?_)
    have hsum (g : ChartDirection F → imaginaryQuaternions) :
        ∑ j, (L τ + u • v) j • g (r j) = (∑ j, τ j • g (q j)) + u • g d := by
      simp only [L, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [Subfamily.sum_subfamilyMap_smul _ _ (fun j => g (r j))]
      simp [v, r, Pi.single_apply, mul_ite, smul_ite, ite_smul]
    have ht : (fun y i => ∑ j, (L τ + u • v) j • directionMove (r j) y i) =
        (fun y i => ∑ j, τ j • directionMove (q j) y i) := funext fun y => funext fun i => by
      simpa [d, directionMove] using hsum (fun D => directionMove D y i)
    change _ = chartRestriction a w V r (L τ + u • v); rw [chartRestriction, ht, update_slope]
    congr 1; funext x i; rw [hsum (fun D => directionCoordinate D x i), add_assoc]
  refine ⟨(AnalyticAt.comp_of_eq hh (L.analyticAt 0) (map_zero _)).congr hev.symm, ?_⟩; unfold mixedKernel
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev l).eq_of_nhds,
    FlowDerivative.iteratedFDeriv_comp_clm_zero H L l hh.contDiffAt]
  have hf : ContDiffAt ℝ l (fderiv ℝ A) 0 := ha.fderiv.contDiffAt
  have h := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hf (i := l) le_rfl
  change iteratedFDeriv ℝ l ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ A) 0 _ =
    iteratedFDeriv ℝ (l + 1) A 0 (fun i => Pi.single i 1)
  rw [h, iteratedFDeriv_succ_apply_right]
  simp only [L, Subfamily.subfamilyMap_single] <;> rfl

theorem chartedSlope_eq_zero_of_minimizing {a ρ : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} (hS : S = finiteCells F) (h : IsMinimizingChart a S V ρ w)
    (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) : chartedSlope a w V b e = 0 := by
  subst hS; unfold chartedSlope
  apply IsLocalMin.deriv_eq_zero; refine Filter.Eventually.of_forall fun u => ?_
  simp only [zero_smul, add_zero, Function.update_eq_self]; exact h.2.2 _
end InterpolatedSlopeLemmas
open InterpolatedSlopeLemmas in
theorem interpolatedSlopeBounds_holds (hMF : ReflectedFrameChainBounds) (hKer : ChartEnergyKernelBound)
    (hSm : framesSmallStatement) : interpolatedSlopeBounds := by
  intro a L c ha hL hL40 hc; obtain ⟨⟨hρ0, hρ1, hs₀, hδ, hκ, hK, hC, hKk⟩, hcl⟩ := hc.classical
  have hδ₁ : 0 < c.δ₁ := hc.positivity.1
  obtain ⟨Ck, -, hker⟩ := hKer a L c ha hL hL40 hc; obtain ⟨Csm, σs, hCsm, hσs0, hsmall⟩ := hSm a L c ha hL hc
  obtain ⟨Km, hKm1, hKm⟩ := FrameDensity.orderBound Ck 5
  obtain ⟨Cf, hCf1, bound⟩ := FrameDensity.segment_bound hc (zero_le_one.trans hCsm) (zero_le_one.trans hKm1)
  refine ⟨Cf, min (min σs 1) (min (4 / 5 * c.s₀) (1 / (64 * L * Csm))), hCf1, ?_, ?_⟩
  · refine lt_min (lt_min hσs0 one_pos) (lt_min (by positivity) ?_)
    positivity [(zero_lt_one.trans_le hCsm : 0 < Csm)]
  intro σ m F V hσ hσ₁ hm hgap hF hV s hs b hb e
  obtain ⟨⟨hσsm, hσ1⟩, hσmax, hscaled⟩ := (le_min_iff.mp hσ₁).imp le_min_iff.mp le_min_iff.mp
  have hσs : 5 / 4 * σ ≤ c.s₀ := by linarith only [hσmax]
  have hσL : Csm * σ ≤ 1 / (64 * L) := by
    rw [← div_div] at hscaled
    rw [mul_comm]; exact (le_div_iff₀ (zero_lt_one.trans_le hCsm)).mp hscaled
  have hspos : 0 < 5 / 4 * σ := by positivity
  have hσA : 5 / 4 * σ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  obtain ⟨hOdd, hs2⟩ := SmallFrames.blockSide_odd_and_extent_ge hL hF
  have hsmall := hsmall σ m F V hσ hσsm hm hgap hF hV Csm le_rfl
  have hdiff := frameGap_norm_bounds (fun hbig => (hMF a L c ha hL hc F m σ V hF hm hσ hσs hbig hV).near_minimizer)
    hsmall (SmallFrames.frameBoundConstant_pos hc) hδ.le hσ.le
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = frameDecayBound (frameBoundConstant c) c.δ₂ m := ⟨_, rfl⟩
  rw [← hωdef] at hgap hdiff ⊢; have hω0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hdiff b hb).1) hσ
  have hω : ω ≤ σ / 1024 := by norm_num at hgap; linarith
  have hω1 : ω ≤ 1 := by linarith
  have hfr : FramesNearAtTop L a σ Csm ω c m V := FrameDensity.framesNearAtTop_of_bounds hOdd
    (fun i => lt_of_lt_of_le (by norm_num) (hs2 i)) hsmall
    (fun d hd => (hdiff d hd).1.trans (mul_le_of_le_one_right hω0 hσ1)) (fun d hd => (hdiff d hd).2)
    hσL (by linarith only [hω, hσA, hσ]) hω0
  intro he k c' X hk3 hX; let G : ChartFunction F := fun w W => chartedSlope a w W b e
  have hG (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (W : F.GaugeField F.top)
      (h : ∀ d ∈ chordBonds (finiteCells F), w d.1 d.2 = w' d.1 d.2) : G w W = G w' W := by
    unfold G chartedSlope; refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun u => ?_)
    rw [update_slope, update_slope]; unfold chartedEnergy; congr 1
    exact blocksCoverLowerLevel.chartedField_congr hOdd (fun i => by have := hs2 i; omega) _ fun d hd => by
      rw [h d hd]
  let Y := enclosingCell b.1
  have hbound : |bondDeriv (interpolatedSlope s a c.ρA m b e) V c' X -
      bondDeriv (interpolatedSlope 0 a c.ρA m b e) V c' X| ≤
      Cf * ω * Real.exp (-(c.δ₂ / 4 * bondListDistance Y c')) := by
    refine (bound hfr hOdd hF hs2 Y hω0 hω1 c' X hs G hG (@fun θ hθ l q => ?_)).2.2 hk3 hX
    let r : Fin (l + 1) → ChartDirection F := Fin.snoc q (Sum.inl (b.1, b.2, e))
    obtain ⟨ha, hd⟩ := hker F _ V hF (hfr.between θ hθ) _ r
    obtain ⟨han, hmix⟩ := slope_kernel a _ V b e q ha; refine ⟨han, fun hl hl4 hq => ?_⟩
    have hu (i) : ‖directionVector (r i)‖ = 1 := by
      exact Fin.lastCases (by simpa [r, directionVector] using he) (fun j => by simpa [r] using hq j) i
    have hreach : directionReach Y q ≤ directionDiameter r := Finset.sup_le fun i _ => by
      have h := Finset.le_sup (f := fun j => cellSupDist (directionCell (r (Fin.last l))) (directionCell (r j)))
        (Finset.mem_univ (Fin.castSucc i))
      refine le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun j' =>
        cellSupDist (directionCell (r j)) (directionCell (r j'))) (Finset.mem_univ (Fin.last l)))
      simpa [Y, r, directionCell] using h
    change |mixedKernel (fun w W => chartedSlope a w W b e) _ V q| ≤ _; rw [hmix]
    exact (hd (by omega) hu).trans (mul_le_mul (hKm (l + 1) (by omega))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hreach) hδ₁.le)))
      (Real.exp_pos _).le (zero_le_one.trans hKm1))
  have hz : (fun τ => interpolatedSlope 0 a c.ρA m b e (leftTranslate (bondSpread c' X τ) V)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [FrameCurves.eventually_isSmallCurvature hs2 c' X hV] with τ hτ
    have hl := (hcl F (5 / 4 * σ) (leftTranslate (bondSpread c' X τ) V) hF hspos hσs hτ).1
    simpa [interpolatedSlope, interpolatedFrame, stepFrame, minimizingBondCoordinate] using
      chartedSlope_eq_zero_of_minimizing rfl hl b e
  have h0 : bondDeriv (interpolatedSlope 0 a c.ρA m b e) V c' X = 0 := by
    rw [bondDeriv, (Filter.EventuallyEq.iteratedFDeriv ℝ hz k).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  rw [h0, sub_zero] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (zero_le_one.trans hCf1) hω0))
  nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (bondListDistance Y c'))]
end
theorem ExpansionTransport.axialGaugeRotated_areUnitVectors {F : BlockFrame} {k : ℕ} (V : F.GaugeField F.top) (Y : F.Cell)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) :
    AreUnitVectors (axialGaugeRotated V Y c X) := fun l => by
  show ‖adjointAction _ _‖ = 1; exact Eq.trans (GaugeCovariance.norm_adjointAction _ _) (hX l)

open BlockOffsets in
theorem NearFlatExpansion.unitDist_expUnit_mul_le (Z : imaginaryQuaternions) (a : UnitQuaternion) :
    ‖((expUnit Z * a : UnitQuaternion) : ℍ[ℝ]) - (a : ℍ[ℝ])‖ ≤ ‖Z‖ := by
  rw [← GaugeFixing.norm_mul_inv_sub_one, mul_inv_cancel_right]; exact BlockOffsets.distFromOne_expUnit_le Z
theorem axialGauge_of_local_plaquettes : WeightedResponses.axialGaugeNearOneStatement := by
  intro F V Y s r hs hs0 hcold
  set γ := axialGaugeHolonomy V Y with hγdef; set X := gaugeTransform γ V with hXdef
  let P : (Fin 4 → ℤ) → UnitQuaternion := fun o => pathHolonomy V Y (axisPath o 1)
  have hγ : ∀ o, WithinRadius r o → γ (Y + siteOfCoords F.top o) = P o := fun o ho => by
    simp only [hγdef, axialGaugeHolonomy, P]; rw [NearUniformTop.minimalOffset_add_siteOfCoords Y o ho hs]
  have hpos (o : Fin 4 → ℤ) (i : Fin 4) : Y + siteOfCoords F.top o + unitStep F.top i =
      Y + siteOfCoords F.top (o + Pi.single i 1) := by
    rw [GaugeFixing.siteOfCoords_add, add_assoc]; rfl
  have hX (o : Fin 4 → ℤ) (i : Fin 4) (h1 : WithinRadius r o) (h2 : WithinRadius r (o + Pi.single i 1)) :
      X (Y + siteOfCoords F.top o) i = P o * V (Y + siteOfCoords F.top o) i * (P (o + Pi.single i 1))⁻¹ := by
    simp only [hXdef, gaugeTransform]; rw [hpos, hγ o h1, hγ _ h2]
  have htree (o : Fin 4 → ℤ) (i : Fin 4) (h1 : WithinRadius r o) (h2 : WithinRadius r (o + Pi.single i 1))
      (ho : ∀ l, i < l → o l = 0) : X (Y + siteOfCoords F.top o) i = 1 := by
    rw [hX o i h1 h2]; have := GaugeFixing.pathHolonomy_last V Y o i ho
    simp only [P]; rw [this]; group
  have hplaq (c : Fin 4 → ℤ) (i l : Fin 4) (hil : i < l) (h1 : WithinRadius r c)
      (h2 : WithinRadius r (c + Pi.single i 1)) (h3 : WithinRadius r (c + Pi.single l 1))
      (h4 : WithinRadius r (c + Pi.single i 1 + Pi.single l 1)) (hc : ∀ m, l < m → c m = 0) :
      ‖((X (Y + siteOfCoords F.top c) i : UnitQuaternion) : ℍ[ℝ]) -
        (X (Y + siteOfCoords F.top (c + Pi.single l 1)) i : UnitQuaternion)‖ ≤ s := by
    have hg : plaquetteHolonomy X (Y + siteOfCoords F.top c, i, l) =
        X (Y + siteOfCoords F.top c) i * (X (Y + siteOfCoords F.top (c + Pi.single l 1)) i)⁻¹ := by
      have a1 : X (Y + siteOfCoords F.top (c + Pi.single i 1)) l = 1 := htree _ l h2 h4 fun m hm => by
        simp [Pi.single_eq_of_ne ((hil.trans hm).ne' : m ≠ i), hc m hm]
      rw [plaquetteHolonomy_eq_four_edges, hpos c i, hpos c l, a1, htree c l h1 h3 hc]; simp
    rw [GaugedCriticality.norm_coe_sub_coe, ← hg]; show plaquetteDefect X _ ≤ s
    simpa only [hXdef, GaugeFixing.plaquetteDefect_gaugeTransform] using hcold c i l hil h1 h2 h3 h4
  intro b hb
  exact TorusFields.AxialLadder.norm_sub_le (fun o i => (X (Y + siteOfCoords F.top o) i : ℍ[ℝ])) 1 hs0
    (fun o i ho ho' hz => congrArg (fun g : UnitQuaternion => (g : ℍ[ℝ])) (htree o i ho ho' hz))
    hplaq b.1 b.2 hb.1 hb.2
theorem axialGaugeBondBound_holds : AxialGaugeBondBound := fun F V Y s r hr hs hcurv =>
  axialGauge_of_local_plaquettes F V Y s r hr hs.le
    (fun c i l hil _ _ _ _ => (hcurv (Y + siteOfCoords F.top c, i, l) hil).le)
end YangMills.Construction.ColdStepAtMirrorFrames
end
