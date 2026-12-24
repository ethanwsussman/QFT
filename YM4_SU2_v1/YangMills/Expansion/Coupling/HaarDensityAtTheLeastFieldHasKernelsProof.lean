import YangMills.Polymers.Contours.MovesOfAField
import YangMills.Polymers.HaarExpChartDensityProof
import YangMills.Response.Coupling.EnergyAtTheLeastFieldHasKernelsProof
import YangMills.Expansion.Coupling.ContoursAtTheLeastFieldHaveKernelsProof
import YangMills.Response.Bounds.MoveOfTheTopAlongItsFieldProof
open scoped Quaternion Topology
namespace YangMills.Construction.HaarDensityKernels
open BlockAverages ColdStepAtMirrorFrames Interpolation IteratedDerivative Filter
-- haar Density
theorem haarLogRatio_contDiffAt {v : imaginaryQuaternions} (hv : ‖v‖ < Real.pi) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n haarLogRatio v := by
  have hev : haarLogRatio =ᶠ[𝓝 v] fun w => Real.log (Real.sinc ‖w‖ ^ 2) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hv] with w hw
    rw [haarLogRatio, haarRadialDensity, if_pos hw, haarRadialDensity, if_pos Real.pi_pos,
      Real.sinc_zero, div_div_div_cancel_right₀ (by positivity : (2:ℝ) * Real.pi^2 ≠ 0),
      one_pow, div_one]
  have h : ContDiffAt ℝ n (fun w : imaginaryQuaternions => Real.sinc ‖w‖) v :=
    Matrices.ComplexMatrix2.HaarExpChart.contDiff_sinc_norm.contDiffAt
  have hp := Matrices.ComplexMatrix2.sinc_pos_of_lt_pi (norm_nonneg v) hv
  exact ((h.pow 2).log (pow_ne_zero _ hp.ne')).congr_of_eventuallyEq hev
private theorem iteratedFDeriv_haarLogRatio_bounded (k : ℕ) : ∃ C : ℝ, ∀ v : imaginaryQuaternions, ‖v‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k haarLogRatio v‖ ≤ C := by
  have : ProperSpace imaginaryQuaternions := FiniteDimensional.proper_real imaginaryQuaternions
  have hc : ContinuousOn (iteratedFDeriv ℝ k haarLogRatio) (Metric.closedBall 0 1) := fun v hv => by
    have hv' : ‖v‖ < Real.pi := (show ‖v‖ ≤ 1 by simpa using hv).trans_lt (by linarith [Real.pi_gt_three])
    have h : ContDiffAt ℝ k haarLogRatio v := haarLogRatio_contDiffAt hv'
    exact (h.iteratedFDeriv_right (m := 0) (i := k) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : imaginaryQuaternions) 1).exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k haarLogRatio) hc
  exact ⟨C, fun v hv => hC v (by simpa using hv)⟩
theorem exists_uniform_iteratedFDeriv_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, k ≤ n → ∀ v : imaginaryQuaternions, ‖v‖ ≤ 1 → ‖iteratedFDeriv ℝ k haarLogRatio v‖ ≤ C := by
  choose C hC using iteratedFDeriv_haarLogRatio_bounded
  refine ⟨∑ k ∈ Finset.range (n + 1), |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k hk v hv => ?_⟩
  exact ((hC k v hv).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
variable {F : BlockFrame}
open FrameObservable
noncomputable def spanRadius (y : F.Cell) {k : ℕ} (z : Fin k → F.Cell) : ℕ :=
  cellSetDiameter (insert y (Finset.univ.image z))

/-- The density reads one coordinate only. Any mixed derivative containing an
input from another cell vanishes, so the raw kernel has arbitrary decay. -/
theorem local_kernel (b : FrameChordBond F) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (hw : ‖w b.1.1 b.1.2‖ ≤ 1) {k : ℕ} (q : Fin k → ChartDirection F)
    (δ C : ℝ) (hc : 0 ≤ C) (hC : ‖iteratedFDeriv ℝ k haarLogRatio (w b.1.1 b.1.2)‖ ≤ C) :
    AnalyticAt ℝ (alongDirections (fun z _ => haarLogRatio (z b.1.1 b.1.2)) w V q) 0 ∧
    ((∀ m, ‖directionVector (q m)‖ = 1) → |mixedKernel (fun z _ => haarLogRatio (z b.1.1 b.1.2)) w V q| ≤
        C * Real.exp (-(δ * spanRadius (enclosingCell b.1.1) (fun m => directionCell (q m))))) := by
  classical
  let v := w b.1.1 b.1.2; let d (i : Fin k) := directionCoordinate (q i) b.1.1 b.1.2
  let L : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (d i)
  have hs : ‖v‖ < Real.pi := hw.trans_lt (by linarith [Real.pi_gt_three])
  have ha : alongDirections (fun z _ => haarLogRatio (z b.1.1 b.1.2)) w V q = fun τ => haarLogRatio (v + L τ) := by
    funext τ; simp [alongDirections, L, d, v]
  unfold mixedKernel; rw [ha]; constructor
  · have h : AnalyticAt ℝ haarLogRatio (v + L 0) := by
      simpa only [map_zero, add_zero] using! (haarLogRatio_contDiffAt hs).analyticAt
    exact h.comp (f := fun τ => v + L τ) (x := 0) (analyticAt_const.add (L.analyticAt 0))
  intro hq; have hL (i : Fin k) : L (Pi.single i 1) = d i := by simp [L, Pi.single_apply, ite_smul]
  rw [FieldMoves.iteratedFDeriv_comp_affine_zero L (haarLogRatio_contDiffAt hs)]
  simp only [hL]; by_cases hn : ∀ i, d i ≠ 0
  · have hd (i : Fin k) : directionCell (q i) = enclosingCell b.1.1 ∧ ‖d i‖ = 1 := by
      have h := hn i; have h' := hq i
      unfold d at h ⊢
      cases e : q i with
      | inr p => simp [e, directionCoordinate] at h
      | inl p =>
        simp only [e, directionCoordinate, directionVector] at h h'
        split_ifs at h with he
        · simp [directionCoordinate, directionCell, he, he.1, he.2, h']
        · contradiction
    have hr : spanRadius (enclosingCell b.1.1) (fun m => directionCell (q m)) = 0 := by
      have hm (x : F.Cell) (hx : x ∈ insert (enclosingCell b.1.1) (Finset.univ.image fun m => directionCell (q m))) :
          x = enclosingCell b.1.1 := by
        rcases Finset.mem_insert.mp hx with h | h
        · exact h
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h; exact (hd m).1
      exact Nat.eq_zero_of_le_zero (cellSetDiameter_le_of_pairwise fun p hp t ht => by
        simp only [hm p hp, hm t ht, BlockLines.cellSupDist_self, le_refl])
    rw [hr, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, ← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ k haarLogRatio v).le_opNorm d).trans (by simpa [fun i => (hd i).2] using hC)
  push Not at hn; obtain ⟨i, hi⟩ := hn
  rw [ContinuousMultilinearMap.map_coord_zero _ i hi, abs_zero]; exact mul_nonneg hc (Real.exp_pos _).le
end YangMills.Construction.HaarDensityKernels
