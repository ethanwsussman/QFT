import YangMills.Gibbs.Fields.IsometriesAndPlaquetteMeans
import YangMills.Gibbs.Fields.ReflectionPicturesAndSpectralMeasures
import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
open scoped InnerProductSpace ComplexOrder
open MeasureTheory
open YangMills.Construction.OneLoopNotation YangMills.Construction.ComplexHilbert YangMills.Construction.ContractionUnitary
namespace YangMills.Construction.LatticeConventions.ReflectionPositiveStates
open YangMills.Construction.InfiniteLattice (GaugeField axisStep shift)
open SiteFrame
variable {a : Spacing} {ν : Measure (GaugeField (a : ℝ))} [IsProbabilityMeasure ν]
theorem evenCorrelationBounds (hb : TransferMatrixElements a timeAxis ν) : EvenCorrelationBounds a ν := by
  obtain ⟨-, hnn, hle1, -, -, -, -, hm⟩ := hb
  intro F m
  have hpow (k : ℕ) : reflectedCorrelation a timeAxis ν F.1 (k • axisStep (a : ℝ) timeAxis) =
      ⟪siteClass a timeAxis ν F, (transferOperator a timeAxis ν ^ k) (siteClass a timeAxis ν F)⟫_ℂ := by
    have h := hm F F ⟨_, (timeAxis_ne_toDirection 0).symm⟩ k 0
    simp only [zpowOp_zero, mul_one, zero_zsmul, add_zero] at h; exact h.symm
  have hform : siteForm a timeAxis ν F F = ⟪siteClass a timeAxis ν F, siteClass a timeAxis ν F⟫_ℂ := by
    simpa [reflectedCorrelation, reflectedCorrelationFun, InfiniteLattice.shift_actOn_zero, siteForm] using hpow 0
  obtain ⟨hn, hmono⟩ := HilbertSpaceBasics.inner_pow_nonneg_antitone
    (le_of_opLE hnn) (le_of_opLE hle1) (siteClass a timeAxis ν F)
  have hp := Complex.le_def.mp (hn (2 * m))
  have hq := Complex.le_def.mp (hmono (Nat.zero_le (2 * m))); simp only [pow_zero, one_apply_eq_self] at hq
  rw [hpow, hform]; exact ⟨hp.2.symm, (hp.2.trans hq.2).symm, hp.1, hq.1⟩
theorem statement_holds (hIso : LatticeSymmetryInvarianceAndEqualFaceMeans) (hMat : CoordinatePictureOperators)
    (hCoarse : CoarseStepFivePointBound) : Statement := by
  intro a ν _ hinv hrp; have hst : LinkFrame.IsAdmissibleState a timeAxis ν := ⟨hinv, fun q => hrp _ _⟩
  refine ⟨hIso a ν hinv hrp, evenCorrelationBounds (hMat a timeAxis ν hst), fun i F k hk => ?_⟩
  exact (hCoarse a timeAxis (SpatialDirection.toDirection i) (timeAxis_ne_toDirection i) ν
    ⟨hinv, fun q => hrp _ _, fun q => hrp _ _⟩).2 F k hk
end YangMills.Construction.LatticeConventions.ReflectionPositiveStates
