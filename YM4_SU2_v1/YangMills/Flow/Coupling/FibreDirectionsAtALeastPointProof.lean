import Mathlib.Algebra.Group.Pi.Units
import YangMills.Flow.Towers.FunctionalInTheBackgroundGaugeIsGaugeInvariantProof
import YangMills.Flow.Coupling.DriftOfALeastPointIsLinearProof
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace YangMills.Construction.RunningCouplingSlope.CompactPointChain
open Filter Tower Matrices FibreActionProof
open MinimizerDrift (contDiffAt_levelField_coords)
section Coordinates
variable {L n k : ℕ} [NeZero L]
theorem contDiffAt_chainAction_coords {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ) (r : WithTop ℕ∞ := 2) :
    ContDiffAt ℝ r (fun w => chainAction a (ofCoordinates w)) (toCoordinates X) := (smooth_coordinates hX r).action a
theorem ofCoords_leftChart_line {X : ChainPoint L n k} (ξ : LevelForms L n k) (r : ℝ) :
    ofCoordinates (expChart (toCoordinates X) (r • toAlgebraValues ξ)) = expMove (r • ξ) X := by
  rw [← ofCoordinates_expChart, map_smul]
def chainActionCoords (a : ℝ) (w : Coordinate L n k → ComplexMatrix2) : ℝ := chainAction a (ofCoordinates w)
end Coordinates
-- Fibre
variable {L n k' : ℕ} [NeZero L]
def levelRatio (X : ChainPoint L n (k' + 1)) (a : Coordinate L n (k' + 1) → ComplexMatrix2)
    (i : Fin (k' + 1)) (c : PositiveEdge L n (k' + 1) (i + 1)) : ComplexMatrix2 :=
  levelField (ofCoordinates (expChart (toCoordinates X) a)) (i + 1) c.1 * (levelField X (i + 1) c.1)⁻¹
def topCorrection (X : ChainPoint L n (k' + 1)) (a : Coordinate L n (k' + 1) → ComplexMatrix2) :
    Coordinate L n (k' + 1) → ComplexMatrix2 :=
  Sum.elim (fun _ => 1) fun p => open Classical in if p.1 = Fin.last k' then (levelRatio X a p.1 p.2)⁻¹ else 1
def fibreCoords (X : ChainPoint L n (k' + 1)) (a : Coordinate L n (k' + 1) → ComplexMatrix2) :
    Coordinate L n (k' + 1) → ComplexMatrix2 := topCorrection X a * expChart (toCoordinates X) a
theorem fibreCoords_inl (X : ChainPoint L n (k' + 1)) (a : Coordinate L n (k' + 1) → ComplexMatrix2)
    (b : PositiveEdge L n (k' + 1) 0) :
    fibreCoords X a (Sum.inl b) = expChart (toCoordinates X) a (Sum.inl b) := by simp [fibreCoords, topCorrection]
theorem ofCoords_fibreCoords {X : ChainPoint L n (k' + 1)} (ξ : LevelForms L n (k' + 1)) :
    ofCoordinates (fibreCoords X (toAlgebraValues ξ)) = fibreMove X ξ := by
  rw [fibreMove, ← ofCoordinates_expChart]; refine congrArg₂ ChainPoint.mk ?_ ?_
  · simp only [ofCoordinates, fibreCoords_inl]
  funext i c; have hi : i = Fin.last k' ↔ i.val + 1 = k' + 1 := by simp [Fin.ext_iff]
  simp only [fibreCoords, topCorrection, ofCoordinates, Pi.mul_apply, Sum.elim_inr, hi, levelRatio]

section
variable {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X)
include hX
theorem contDiffAt_levelField_leftChart {j : ℕ} (hj : j ≤ k' + 1) (b : Edge L n (k' + 1) j) :
    ContDiffAt ℝ 2 (fun a => levelField (ofCoordinates (expChart (toCoordinates X) a)) j b) 0 := by
  exact (contDiffAt_levelField_coords hX hj b).comp_contDiffWithinAt_of_eq 0
    (contDiffAt_expChart (toCoordinates X) 0) (expChart_zero _)
theorem levelRatio_zero (i : Fin (k' + 1)) (c : PositiveEdge L n (k' + 1) (i + 1)) : levelRatio X 0 i c = 1 := by
  have hW : levelField X (i + 1) c.1 ∈ PeriodicLattice.compactGaugeGroup := (hX.2 (i + 1) i.2).1 c.1 (Set.mem_univ _)
  rw [levelRatio, expChart_zero, ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))]
  exact Matrix.mul_nonsing_inv _ (FibreActionProof.isUnit_det_of_compact hW)
theorem contDiffAt_topCorrection : ContDiffAt ℝ 2 (topCorrection X) 0 := contDiffAt_pi.2 fun ι => by
  rcases ι with b | ⟨i, c⟩
  · exact contDiffAt_const
  · by_cases hi : i = Fin.last k'
    · simp only [topCorrection, Sum.elim_inr, if_pos hi]
      exact SmoothChain.contDiffAt_matInv
        ((contDiffAt_levelField_leftChart hX i.2 c.1).mul contDiffAt_const) (by rw [levelRatio_zero hX]; simp)
    · simp only [topCorrection, Sum.elim_inr, if_neg hi]; exact contDiffAt_const
theorem topCorrection_zero : topCorrection X 0 = 1 := funext fun ι => by
  rcases ι with b | ⟨i, c⟩ <;> simp [topCorrection, levelRatio_zero hX]
theorem contDiffAt_fibreCoords : ContDiffAt ℝ 2 (fibreCoords X) 0 :=
  (contDiffAt_topCorrection hX).mul (FibreActionProof.contDiffAt_expChart (toCoordinates X) 0)
theorem fibreCoords_zero : fibreCoords X 0 = toCoordinates X := by
  rw [fibreCoords, topCorrection_zero hX, expChart_zero, one_mul]
end
def fibreAction (a : ℝ) (X : ChainPoint L n (k' + 1)) (b : Coordinate L n (k' + 1) → ComplexMatrix2) : ℝ :=
  chainActionCoords a (fibreCoords X b)
theorem contDiffAt_fibreAction {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) (a : ℝ) :
    ContDiffAt ℝ 2 (fibreAction a X) 0 := by
  exact (contDiffAt_chainAction_coords hX a).comp_contDiffWithinAt_of_eq 0
    (contDiffAt_fibreCoords hX) (fibreCoords_zero hX)
end YangMills.Construction.RunningCouplingSlope.CompactPointChain

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Filter Tower Matrices FibreActionProof
open scoped Classical
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

theorem pack {j : ℕ} (hx : OrientationDichotomyAtLevel L n k j)
    (f : PositiveEdge L n k j → M) (hf : ∀ b, f b ∈ ComplexMatrix2.hermitianTraceless) :
    ∃ A : edgeFormSpace L n k j, ∀ c : PositiveEdge L n k j, (A : Edge L n k j → M) c.1 = f c := by
  let g (b : Edge L n k j) := if h : b.IsPositivelyOriented then f ⟨b,h⟩ else 0
  have hg (b) (hb : b.IsPositivelyOriented) : g b ∈ ComplexMatrix2.hermitianTraceless := by
    simp only [g,dif_pos hb]; exact hf _
  refine ⟨⟨extendOddly g,Tower.extendOddly_edgeForm hx hg⟩,fun c => ?_⟩
  exact (IdentityChartCurves.extendOddly_of_pos g c.2).trans (dif_pos c.2)

theorem algebra_coordinates (hx : OrientationDichotomyThroughTop L n k) (H : Coordinate L n k → M) (hH : ∀ i, H i ∈
    ComplexMatrix2.hermitianTraceless) : ∃ ξ : LevelForms L n k, ∀ i, toAlgebraValues ξ i = Complex.I • H i := by
  obtain ⟨A,hA⟩ := pack (hx 0 (Nat.zero_le _)) (fun b => H (Sum.inl b)) (fun _ => hH _)
  choose B hB using fun i : Fin k => pack (hx (i+1) i.isLt)
    (fun b => H (Sum.inr ⟨i,b⟩)) (fun _ => hH _)
  refine ⟨(A,B),?_⟩; rintro (b | ⟨i,c⟩)
  · exact congrArg (Complex.I • ·) (hA b)
  · exact congrArg (Complex.I • ·) (hB i c)

/-! Inverting the left exponential chart on compact C² branches near any
base field. Every edge logarithm is traceless and skew-Hermitian. -/
theorem algebra_inj : Function.Injective (toAlgebraValues (L:=L) (n:=n) (k:=k)) := by
  rw [injective_iff_map_eq_zero]
  refine @fun ξ h => Prod.ext (edgeForm_ext fun b hb => ?_) (funext fun i => edgeForm_ext fun c hc => ?_)
  · have h0 := congrFun h (Sum.inl ⟨b,hb⟩); change Complex.I • (ξ.1 : Edge L n k 0 → M) b = 0 at h0
    exact (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
  · have h0 := congrFun h (Sum.inr ⟨i,⟨c,hc⟩⟩); change Complex.I • (ξ.2 i : Edge L n k (i+1) → M) c = 0 at h0
    exact (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

noncomputable def variation (X : ChainPoint L n k) (v : LevelForms L n k) := toAlgebraValues v * toCoordinates X

variable [NeZero L]

theorem variation_injective {X : ChainPoint L n k} (hX : IsCompactValued X) : Function.Injective (variation X) := by
  have hu : IsUnit (toCoordinates X) := Pi.isUnit_iff.mpr fun i =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_compact (toCoordinates_mem_compact hX i))
  exact hu.mul_left_injective.comp algebra_inj

/-- Take a smooth logarithm relative to the initial coordinates. -/
theorem smooth_log_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : OrientationDichotomyThroughTop L n k) {Y : E → Coordinate L n k → ComplexMatrix2}
    (hy : ContDiffAt ℝ 2 Y x) (hc : ∀ᶠ t in 𝓝 x, ∀ i, Y t i ∈ PeriodicLattice.compactGaugeGroup) : ∃ u : E →
    LevelForms L n k, u x = 0 ∧ ContDiffAt ℝ 2 u x ∧ ∀ᶠ t in 𝓝 x, expChart (Y x) (toAlgebraValues (u t)) = Y t := by
  let g (t : E) (i : Coordinate L n k) := Y t i * (Y x i)⁻¹
  obtain ⟨ψ, hψ, hψ0, hψc⟩ := ComplexMatrix2.ExpLogEstimates.holds
  let f (t : E) (i : Coordinate L n k) := ψ (g t i)
  have hy0 := hc.self_of_nhds
  have hU (i) := isUnit_det_of_compact (hy0 i)
  have h0 (i) : g x i = 1 := Matrix.mul_nonsing_inv _ (hU i)
  have hg (i) : ContDiffAt ℝ 2 (fun t => g t i) x := (contDiffAt_pi.mp hy i).mul contDiffAt_const
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_pi.mpr fun i => by
    exact ContDiffAt.comp (g := ψ) (f := fun t => g t i) x (by rw [h0]; exact hψ) (hg i)
  have hf0 : f x = 0 := by funext i; simp only [f,h0,hψ0,Pi.zero_apply]
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective
    (toAlgebraValues (L:=L) (n:=n) (k:=k)) (LinearMap.ker_eq_bot.mpr algebra_inj)
  refine ⟨P ∘ f,by simp only [Function.comp_apply,hf0,map_zero],?_,?_⟩
  · exact P.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have hs : ∀ᶠ t in 𝓝 x, ∀ i, ComplexMatrix2.CompactLogAt ψ (g t i) := eventually_all.mpr fun i => by
    have hlim : Tendsto (fun t => g t i) (𝓝 x) (𝓝 1) := by simpa only [h0] using (hg i).continuousAt.tendsto
    exact hlim.eventually hψc
  filter_upwards [hs,hc] with t hsmall hyt
  choose H hH hlog hex using fun i => hsmall i
    (compact_mul_mem (hyt i) (compact_inv_mem (hy0 i)))
  obtain ⟨ξ,hξ⟩ := algebra_coordinates hx H hH
  have he : f t = toAlgebraValues ξ := funext fun i => (hlog i).trans (hξ i).symm
  have hu : (P ∘ f) t = ξ := by rw [Function.comp_apply,he]; exact LinearMap.congr_fun hP ξ
  rw [hu]; funext i; rw [expChart_apply,← he]
  change ComplexMatrix2.matExp (ψ (g t i)) * _ = _
  rw [hlog i,hex i,mul_assoc,Matrix.nonsing_inv_mul _ (hU i),mul_one]
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit

namespace YangMills.Construction.RunningCouplingSlope.MinimizerHessian
open Filter Tower Matrices FibreActionProof
open MinimizerDrift (hasDerivAt_leftChart_line levelField_leftChart_zero contDiffAt_levelField_coords
  eventually_isCompactValued eventually_isCompactValued_leftChart)
open CompactPointChain (chainActionCoords contDiffAt_chainAction_coords ofCoords_leftChart_line
  topCorrection topCorrection_zero fibreCoords_inl ofCoords_fibreCoords contDiffAt_fibreCoords
  fibreCoords_zero fibreAction contDiffAt_fibreAction)
abbrev fibreCoords := @CompactPointChain.fibreCoords
section GaugeCoordinates
variable {L n k : ℕ} [NeZero L]
abbrev gaugeExpCurve {ι : Type*} (l : ι → ComplexMatrix2) (t : ℝ) : ι → ComplexMatrix2 :=
  fun x => ComplexMatrix2.matExp (Complex.I • ((t : ℂ) • (-l x)))
theorem gaugeExpCurve_mem_compact {ι : Type*} {l : ι → ComplexMatrix2}
    (hl : ∀ x, l x ∈ ComplexMatrix2.hermitianTraceless) (t : ℝ) (x : ι) :
    gaugeExpCurve l t x ∈ PeriodicLattice.compactGaugeGroup := matExp_I_smul_mem_compact (by
  rw [Complex.coe_smul]
  exact ComplexMatrix2.hermitianTraceless.smul_mem t (ComplexMatrix2.hermitianTraceless.neg_mem (hl x)))
theorem gaugeExpCurve_inv {ι : Type*} (l : ι → ComplexMatrix2) (t : ℝ) (x : ι) :
    (gaugeExpCurve l t x)⁻¹ = ComplexMatrix2.matExp (Complex.I • ((t : ℂ) • l x)) := by
  rw [gaugeExpCurve,ComplexMatrix2.inv_matExp]; congr 1; simp
/-- Noise transforms at the source of its coarse edge, so its two
endpoints coincide in the gauge action. -/
def gaugeSource : Coordinate L n k → Vertex L n k 0 :=
  Sum.elim (fun b => b.1.source) fun p => p.2.1.source.toSublattice (PeriodicLattice.levelDepth k 0)
def gaugeTarget : Coordinate L n k → Vertex L n k 0 :=
  Sum.elim (fun b => b.1.target) fun p => p.2.1.source.toSublattice (PeriodicLattice.levelDepth k 0)
def leftGaugeGenerator (l : Vertex L n k 0 → ComplexMatrix2) (i : Coordinate L n k) := -(Complex.I • l (gaugeSource i))
def rightGaugeGenerator (l : Vertex L n k 0 → ComplexMatrix2) (i : Coordinate L n k) := Complex.I • l (gaugeTarget i)
theorem twoSidedExp_apply (l : Vertex L n k 0 → ComplexMatrix2)
    (w : Coordinate L n k → ComplexMatrix2) (t : ℝ) (i : Coordinate L n k) :
    (NormedSpace.exp (t • leftGaugeGenerator l) * w * NormedSpace.exp (t • rightGaugeGenerator l)) i =
      gaugeExpCurve l t (gaugeSource i) * w i * (gaugeExpCurve l t (gaugeTarget i))⁻¹ := by
  rw [gaugeExpCurve_inv]
  simp only [Pi.mul_apply,normedExp_pi_apply,Pi.smul_apply,leftGaugeGenerator,rightGaugeGenerator,
    gaugeExpCurve,Complex.coe_smul,smul_neg]
  rw [smul_comm t Complex.I,smul_comm t Complex.I]
theorem ofCoords_twoSidedExp (l : Vertex L n k 0 → ComplexMatrix2) (hl : ∀ x, l x ∈ ComplexMatrix2.hermitianTraceless)
    (w : Coordinate L n k → ComplexMatrix2) (t : ℝ) : ofCoordinates (NormedSpace.exp (t • leftGaugeGenerator l) *
    w * NormedSpace.exp (t • rightGaugeGenerator l)) = gaugeTransformPoint (gaugeExpCurve l t) (ofCoordinates w) := by
  simp only [ofCoordinates,gaugeTransformPoint]; congr 1
  · funext b; by_cases hb : b.IsPositivelyOriented
    · rw [MeanStableFields.fieldOfPositiveValues_of_pos _ hb,MeanStableFields.fieldOfPositiveValues_of_pos _ hb,twoSidedExp_apply] <;> rfl
    · rw [ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ hb,
        ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ hb,twoSidedExp_apply,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_compact (gaugeExpCurve_mem_compact hl _ _)),mul_assoc] <;> rfl
  · funext i c; exact twoSidedExp_apply l w t (.inr ⟨i,c⟩)
end GaugeCoordinates
section Curves
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem deriv_comp_curve {Φ : E → F} {x : E} (hΦ : DifferentiableAt ℝ Φ x) {p : ℝ → E} {v : E}
    (hp : HasDerivAt p v 0) (h0 : p 0 = x) : deriv (fun r => Φ (p r)) 0 = fderiv ℝ Φ x v := by
  exact (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm).deriv
theorem second_deriv_comp_sub {Φ : E → F} {x : E} (hΦ : ContDiffAt ℝ 2 Φ x) {p y : ℝ → E} (hp : ContDiffAt ℝ 2 p 0)
    (hy : ContDiffAt ℝ 2 y 0) (hp0 : p 0 = x) (hy0 : y 0 = x) (hv : deriv p 0 = deriv y 0) : deriv (deriv fun r =>
    Φ (p r)) 0 - deriv (deriv fun r => Φ (y r)) 0 = fderiv ℝ Φ x (deriv (deriv p) 0 - deriv (deriv y) 0) := by
  change deriv (deriv (Φ ∘ p)) 0 - deriv (deriv (Φ ∘ y)) 0 = _
  rw [LineCalculus.second_deriv_comp_curve hΦ hp hp0, LineCalculus.second_deriv_comp_curve hΦ hy hy0, hv, map_sub]
  abel
theorem second_deriv_comp_line {Φ : E → F} (hΦ : ContDiffAt ℝ 2 Φ 0) (a : E) :
    deriv (deriv fun r : ℝ => Φ (r • a)) 0 = fderiv ℝ (fderiv ℝ Φ) 0 a a := by
  simpa only [zero_add] using LineCalculus.second_deriv_along_line (d := a) hΦ
end Curves
section Tangents
variable {L n k : ℕ} [NeZero L]
theorem gaugeOrbit_algebra {X : ChainPoint L n k} {l : Vertex L n k 0 → ComplexMatrix2} {ζ : LevelForms L n k}
    (hζ : formValues ζ = gaugeOrbitValues X l) (i : Coordinate L n k) : toAlgebraValues ζ i = Complex.I •
    (ComplexMatrix2.conjugateBy (toCoordinates X i) (l (gaugeTarget i)) - l (gaugeSource i)) := by
  rcases i with b | ⟨j,c⟩
  · have e : (ζ.1 : Edge L n k 0 → ComplexMatrix2) = covDiff X.fine l := congrArg Prod.fst hζ
    change Complex.I • (ζ.1 : Edge L n k 0 → ComplexMatrix2) b.1 = _
    rw [e,covDiff,IdentityChartCurves.extendOddly_of_pos _ b.2] <;> rfl
  · change Complex.I • (ζ.2 j : Edge L n k (j + 1) → ComplexMatrix2) c.1 = _
    rw [(show (ζ.2 j : Edge L n k (j + 1) → ComplexMatrix2) = (gaugeOrbitValues X l).2 j from
        congrFun (congrArg Prod.snd hζ) j),gaugeOrbitValues]
    simp only [IdentityChartCurves.extendOddly_of_pos _ c.2,dif_pos c.2] <;> rfl
theorem conjugateBy_mul {g A : ComplexMatrix2} (hg : g ∈ PeriodicLattice.compactGaugeGroup) :
    ComplexMatrix2.conjugateBy g A * g = g * A := by
  rw [ComplexMatrix2.conjugateBy, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_compact hg), mul_one]
theorem coordsOfForms_gaugeOrbit_mul {X : ChainPoint L n k} (hX : IsCompactValued X)
    {l : Vertex L n k 0 → ComplexMatrix2} {ζ : LevelForms L n k} (hζ : formValues ζ = gaugeOrbitValues X l) :
    toAlgebraValues ζ * toCoordinates X =
      leftGaugeGenerator l * toCoordinates X + toCoordinates X * rightGaugeGenerator l := funext fun ι => by
  simp only [Pi.mul_apply,Pi.add_apply,gaugeOrbit_algebra hζ,leftGaugeGenerator,rightGaugeGenerator]
  rw [smul_sub,sub_mul,Matrix.smul_mul,conjugateBy_mul (toCoordinates_mem_compact hX ι)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,neg_mul]; abel
end Tangents
variable {L n k' : ℕ} [NeZero L]
-- Last
theorem contDiffAt_smul_line (a : Coordinate L n (k' + 1) → ComplexMatrix2) :
    ContDiffAt ℝ 2 (fun r : ℝ => r • a) 0 := (contDiff_id.smul contDiff_const).contDiffAt

-- Fibre
theorem eventually_fibreCoords_line_mem_compact (hxor : OrientationDichotomyThroughTop L n (k' + 1))
    {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) (ζ : LevelForms L n (k' + 1)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ ι, fibreCoords X (r • toAlgebraValues ζ) ι ∈ PeriodicLattice.compactGaugeGroup := by
  filter_upwards [eventually_isCompactValued_leftChart hxor hX ζ] with r hr ι
  have hch := MinimizerDrift.line_mem hX ζ r
  rcases ι with b | ⟨i, c⟩
  · rw [fibreCoords, fibreCoords_inl]; exact hch _
  · simp only [fibreCoords, CompactPointChain.fibreCoords, Pi.mul_apply, topCorrection, Sum.elim_inr]
    by_cases hi : i = Fin.last k'
    · rw [if_pos hi]
      have hW : levelField X (i + 1) c.1 ∈ PeriodicLattice.compactGaugeGroup :=
        (hX.2 (i + 1) i.2).1 c.1 (Set.mem_univ _)
      refine compact_mul_mem (compact_inv_mem (compact_mul_mem ?_ (compact_inv_mem hW))) (hch _)
      exact (hr.2 (i + 1) i.2).1 c.1 (Set.mem_univ _)
    · rw [if_neg hi, one_mul]; exact hch _
theorem contDiffAt_fibreCoords_line {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X)
    (a : Coordinate L n (k' + 1) → ComplexMatrix2) : ContDiffAt ℝ 2 (fun r : ℝ => fibreCoords X (r • a)) 0 := by
  exact ContDiffAt.comp (g := fibreCoords X) 0 (by simpa only [zero_smul] using contDiffAt_fibreCoords hX) (contDiffAt_smul_line a)
theorem fibreCoords_line_zero {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X)
    (a : Coordinate L n (k' + 1) → ComplexMatrix2) : fibreCoords X ((0 : ℝ) • a) = toCoordinates X := by
  rw [fibreCoords, zero_smul, fibreCoords_zero hX]
theorem ofCoords_fibreCoords_line {X : ChainPoint L n (k' + 1)} (ζ : LevelForms L n (k' + 1)) (r : ℝ) :
    ofCoordinates (fibreCoords X (r • toAlgebraValues ζ)) = fibreMove X (r • ζ) := by
  rw [← map_smul, ofCoords_fibreCoords]
/-- On the fibre we need only the second derivative along each line. -/
theorem fibreHessian_eq_line {a : ℝ} {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) :
    IsFibreHessian a X (fibreHessian a X) := by
  let D := fderiv ℝ (fderiv ℝ (fibreAction a X)) 0
  let c := (FibreActionProof.toAlgebraValues (L := L) (n := n) (k := k' + 1)).comp (LinearMap.ker (topDeriv X)).subtype
  refine Classical.epsilon_spec (p := IsFibreHessian a X)
    ⟨(LinearMap.BilinMap.toQuadraticMap D.toLinearMap₁₂).comp c, fun ξ => ?_⟩
  have e := (second_deriv_comp_line (contDiffAt_fibreAction hX a) (toAlgebraValues (ξ : LevelForms L n (k' + 1)))).symm
  simpa only [fibreAction,chainActionCoords,ofCoords_fibreCoords_line] using! e

theorem eventually_fibreMove_line_compact_top (hxor : OrientationDichotomyThroughTop L n (k' + 1))
    {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) (ζ : LevelForms L n (k' + 1)) : ∀ᶠ r in 𝓝 (0 : ℝ),
    IsCompactValued (fibreMove X (r • ζ)) ∧ levelField (fibreMove X (r • ζ)) (k' + 1) = levelField X (k' + 1) := by
  have h1 := eventually_isCompactValued hxor hX (contDiffAt_fibreCoords_line hX (toAlgebraValues ζ)).continuousAt
    (fibreCoords_line_zero hX _) (eventually_fibreCoords_line_mem_compact hxor hX ζ)
  filter_upwards [h1, eventually_isCompactValued_leftChart hxor hX ζ] with r h2 h3
  rw [ofCoords_fibreCoords_line] at h2
  rw [ofCoords_leftChart_line] at h3; exact ⟨h2, ChainActionFibreSmooth.levelField_top_fibreMove hX h3⟩
theorem deriv_fibreCoords_line {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X)
    (a : Coordinate L n (k' + 1) → ComplexMatrix2) (hz : ∀ c : PositiveEdge L n (k' + 1) (k' + 1),
      fderiv ℝ (fun w => levelField (ofCoordinates w) (k' + 1) c.1) (toCoordinates X) (a * toCoordinates X) = 0) :
    deriv (fun r : ℝ => fibreCoords X (r • a)) 0 = a * toCoordinates X := by
  let e := fun r : ℝ => topCorrection X (r • a)
  have he : HasDerivAt e 0 0 := hasDerivAt_pi.2 fun ι => by
    rcases ι with b | ⟨i, c⟩
    · exact hasDerivAt_const (0 : ℝ) (1 : ComplexMatrix2)
    by_cases hi : i = Fin.last k'
    · subst i; simp only [e, topCorrection, Sum.elim_inr, if_true, Pi.zero_apply]
      have hr : HasDerivAt (fun r : ℝ => CompactPointChain.levelRatio X (r • a) (Fin.last k') c) 0 0 := by
        have hd := MinimizerDrift.hasDerivAt_comp_leftChart_line (contDiffAt_levelField_coords hX le_rfl c.1) a
        exact (hd.mul_const (levelField X (k' + 1) c.1)⁻¹).congr_deriv (by rw [hz c, zero_mul])
      exact (ComplexMatrix2.hasDerivAt_matrix_inv hr
        (by simp [CompactPointChain.levelRatio_zero hX])).congr_deriv (by simp)
    · simp only [e, topCorrection, Sum.elim_inr, if_neg hi, Pi.zero_apply]; exact hasDerivAt_const _ _
  have h := (he.mul (hasDerivAt_leftChart_line (toCoordinates X) a)).deriv
  change deriv (e * fun r : ℝ => expChart (toCoordinates X) (r • a)) 0 = _
  rw [h, show e 0 = 1 by simp [e, topCorrection_zero hX], zero_mul, one_mul, zero_add]
-- Orbit
theorem twoSidedExp_mem_compact {k : ℕ} {x : Coordinate L n k → ComplexMatrix2}
    (hx : ∀ ι, x ι ∈ PeriodicLattice.compactGaugeGroup) {l : Vertex L n k 0 → ComplexMatrix2} (hl : ∀ x, l x ∈
    ComplexMatrix2.hermitianTraceless) (r : ℝ) (ι : Coordinate L n k) : (NormedSpace.exp (r • leftGaugeGenerator l) *
    x * NormedSpace.exp (r • rightGaugeGenerator l)) ι ∈ PeriodicLattice.compactGaugeGroup := by
  rw [twoSidedExp_apply]
  exact compact_mul_mem (compact_mul_mem (gaugeExpCurve_mem_compact hl _ _) (hx _))
    (compact_inv_mem (gaugeExpCurve_mem_compact hl _ _))
/-- In the common exponential chart the curves have the same velocity.
Their acceleration difference is therefore a tangent vector controlling
both the action and the constraint. -/
theorem compare_fibre_curve (hxor : Tower.OrientationDichotomyThroughTop L n (k' + 1))
    {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) (a : ℝ)
    (ξ : LevelForms L n (k' + 1)) (y : ℝ → Coordinate L n (k' + 1) → ComplexMatrix2)
    (hy : ContDiffAt ℝ 2 y 0) (y0 : y 0 = toCoordinates X) (yd : deriv y 0 = toAlgebraValues ξ * toCoordinates X)
    (yr : ∀ r ι, y r ι ∈ PeriodicLattice.compactGaugeGroup) (hz₁ : ∀ c : PositiveEdge L n (k' + 1) (k' + 1),
      fderiv ℝ (fun w => levelField (ofCoordinates w) (k' + 1) c.1) (toCoordinates X)
        (toAlgebraValues ξ * toCoordinates X) = 0) :
    ∃ ζ : LevelForms L n (k' + 1),
      deriv (deriv fun r : ℝ => chainAction a (fibreMove X (r • ξ))) 0 -
        deriv (deriv fun r => chainActionCoords a (y r)) 0 =
        fderiv ℝ (chainActionCoords a) (toCoordinates X) (toAlgebraValues ζ * toCoordinates X) ∧
      ∀ c : PositiveEdge L n (k' + 1) (k' + 1),
        fderiv ℝ (fun w => levelField (ofCoordinates w) (k' + 1) c.1) (toCoordinates X)
          (toAlgebraValues ζ * toCoordinates X) =
        -deriv (deriv fun r => levelField (ofCoordinates (y r)) (k' + 1) c.1) 0 := by
  set x := toCoordinates X with hx; set h := toAlgebraValues ξ with hh
  let p : ℝ → Coordinate L n (k' + 1) → ComplexMatrix2 := fun r => fibreCoords X (r • h)
  have hp : ContDiffAt ℝ 2 p 0 := contDiffAt_fibreCoords_line hX h
  have p0 : p 0 = x := fibreCoords_line_zero hX h
  let T : PositiveEdge L n (k' + 1) (k' + 1) → (Coordinate L n (k' + 1) → ComplexMatrix2) → ComplexMatrix2 :=
    fun c w => levelField (ofCoordinates w) (k' + 1) c.1
  have hT (c) : ContDiffAt ℝ 2 (T c) x := contDiffAt_levelField_coords hX le_rfl c.1
  have pdy : deriv p 0 = deriv y 0 := (deriv_fibreCoords_line hX h hz₁).trans yd.symm
  let F (z : LevelForms L n (k' + 1)) := expChart x (toAlgebraValues z)
  letI (j : ℕ) : FiniteDimensional ℝ (edgeFormSpace L n (k' + 1) j) := inferInstance
  have hF : ContDiffAt ℝ 2 F 0 := (contDiffAt_expChart x _).comp 0
      (toAlgebraValues (L:=L) (n:=n) (k:=k'+1)).toContinuousLinearMap.contDiff.contDiffAt
  have hd (z) : fderiv ℝ F 0 z = toAlgebraValues z * x := by
    have e := LineCalculus.hasDerivAt_comp_add_smul_zero (d := z) (hF.differentiableAt (by norm_num))
    simp only [zero_add] at e
    exact e.unique (by simpa only [F,map_smul] using hasDerivAt_leftChart_line x (toAlgebraValues z))
  have lift (q : ℝ → Coordinate L n (k' + 1) → ComplexMatrix2) (hq : ContDiffAt ℝ 2 q 0) (hq0 : q 0 = x)
      (hm : ∀ᶠ r in 𝓝 0, ∀ i, q r i ∈ PeriodicLattice.compactGaugeGroup) :
      ∃ u : ℝ → LevelForms L n (k' + 1), u 0 = 0 ∧ ContDiffAt ℝ 2 u 0 ∧ (fun r => F (u r)) =ᶠ[𝓝 0] q := by
    obtain ⟨u,hu,hu',he⟩ := Quiet.Orbit.smooth_log_coordinates hxor hq hm
    rw [hq0] at he; exact ⟨u,hu,hu',he⟩
  obtain ⟨u,hu,hu',hp'⟩ := lift p hp p0 (eventually_fibreCoords_line_mem_compact hxor hX ξ)
  obtain ⟨v,hv,hv',hy'⟩ := lift y hy y0 (Eventually.of_forall yr)
  have huv : deriv u 0 = deriv v 0 := by
    have he := pdy
    rw [← hp'.deriv_eq,← hy'.deriv_eq,
      deriv_comp_curve (hF.differentiableAt (by norm_num)) (hu'.differentiableAt (by norm_num)).hasDerivAt hu,
      deriv_comp_curve (hF.differentiableAt (by norm_num)) (hv'.differentiableAt (by norm_num)).hasDerivAt hv,
      hd,hd] at he
    exact Quiet.Orbit.variation_injective hX he
  have hD := second_deriv_comp_sub hF hu' hv' hu hv huv; rw [hp'.deriv.deriv_eq,hy'.deriv.deriv_eq,hd] at hD
  refine ⟨deriv (deriv u) 0 - deriv (deriv v) 0,?_,fun c => ?_⟩
  · have hΨ : ContDiffAt ℝ 2 (chainActionCoords a) x := contDiffAt_chainAction_coords hX a
    have h1 := second_deriv_comp_sub hΨ hp hy p0 y0 pdy; rw [hD] at h1
    simpa only [chainActionCoords,p,h,ofCoords_fibreCoords_line] using h1
  · have h1 := second_deriv_comp_sub (hT c) hp hy p0 y0 pdy
    have Tp : (fun r => T c (p r)) =ᶠ[𝓝 0] fun _ => levelField X (k' + 1) c.1 := by
      filter_upwards [eventually_fibreMove_line_compact_top hxor hX ξ] with r hr
      have e : ofCoordinates (p r) = fibreMove X (r • ξ) := ofCoords_fibreCoords_line ξ r
      change levelField (ofCoordinates (p r)) (k' + 1) c.1 = _; rw [e, hr.2]
    rw [hD, Tp.deriv.deriv_eq] at h1; simpa using h1.symm
theorem isLocalMin_chainAction_fibreMove_line (hxor : OrientationDichotomyThroughTop L n (k' + 1)) {a : ℝ}
    {W : Edge L n (k' + 1) (k' + 1) → ComplexMatrix2} {X : ChainPoint L n (k' + 1)} (hX : IsMinimizerOver a W X)
    (ζ : LevelForms L n (k' + 1)) : IsLocalMin (fun r : ℝ => chainAction a (fibreMove X (r • ζ))) 0 := by
  have hr : IsCompactValued X := hX.compact
  have e0 : chainAction a (fibreMove X ((0 : ℝ) • ζ)) = chainAction a X := by
    rw [← ofCoords_fibreCoords_line, fibreCoords_line_zero hr, ofCoordinates_toCoordinates (hr.2 0 (Nat.zero_le _))]
  filter_upwards [eventually_fibreMove_line_compact_top hxor hr ζ] with r h1
  exact le_of_eq_of_le e0 (hX.le _ h1.1 (h1.2.trans hX.top_eq))
end YangMills.Construction.RunningCouplingSlope.MinimizerHessian
end

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace YangMills.Construction.RunningCouplingSlope.MeanOrbit
open Matrices Tower
open MinimizerHessian (gaugeExpCurve)
variable {L n k j : ℕ} [NeZero L]
theorem hasDerivAt_conj_flow (a c H : ComplexMatrix2) : HasDerivAt (fun r : ℝ => ComplexMatrix2.matExp
    (Complex.I • ((r : ℂ) • (-a))) * H * (ComplexMatrix2.matExp (Complex.I • ((r : ℂ) • (-c))))⁻¹)
    ((Complex.I • (-a)) * H + H * (Complex.I • c)) 0 := by
  have h (X : ComplexMatrix2) := LevelwiseMeans.hasDerivAt_ofReal_of_complex
    (HolDifferentialAtOneProof.hasDerivAt_matExp_I_smul X)
  simp only [ComplexMatrix2.inv_matExp,smul_neg,neg_neg]
  simpa [ComplexMatrix2.matExp] using! ((h (-a)).mul_const H).mul (h c)

-- The contour holonomy and the normalized mean are both equivariant at
-- their endpoints. Their logarithmic derivatives use the same two curves.
theorem logDirectionalDeriv_of_covariance [Fintype (Edge L n k j)]
    {W : Edge L n k j → ComplexMatrix2} (hW : W ∈ fieldSpace L n k j)
    (l : Vertex L n k j → ComplexMatrix2) (hl : ∀ x, l x ∈ ComplexMatrix2.hermitianTraceless)
    (F : (Edge L n k j → ComplexMatrix2) → ComplexMatrix2) (a b : Vertex L n k j) (hu : IsUnit (F W).det)
    (hcov : ∀ r, F (PeriodicLattice.gaugeTransform (gaugeExpCurve l r) W) =
      gaugeExpCurve l r a * F W * (gaugeExpCurve l r b)⁻¹)
    (ha : AnalyticAt ℂ F W) : logDirectionalDeriv (fun X => F (PeriodicLattice.expTwist X W)) (F W) (covDiff W l) =
      ComplexMatrix2.conjugateBy (F W) (l b) - l a := by
  let Y (r : ℝ) := PeriodicLattice.gaugeTransform (gaugeExpCurve l r) W
  let d (e : Edge L n k j) := (Complex.I • (-l e.source)) * W e + W e * (Complex.I • l e.target)
  have h0 : Y 0 = W := funext fun e => by
    simp [Y,PeriodicLattice.gaugeTransform,gaugeExpCurve,ComplexMatrix2.matExp]
  have hY : HasDerivAt Y d 0 := hasDerivAt_pi.2 fun e => hasDerivAt_conj_flow (l e.source) (l e.target) (W e)
  have hd := MinimizerDrift.hasDerivAt_expTwist_line hW hY h0
    (fun t e _ => (LiftGaugeCovariance.gaugeTransform_mem_fieldSpace
      (MinimizerHessian.gaugeExpCurve_mem_compact hl t) hW).2 e.opposite trivial)
    (covDiff W l) (fun e he => by
      simp only [d,covDiff,IdentityChartCurves.extendOddly_of_pos _ he,smul_sub,sub_mul,
        smul_mul_assoc,MinimizerHessian.conjugateBy_mul (hW.1 e trivial),mul_smul_comm,smul_neg,neg_mul]
      abel)
  have hA := ha.differentiableAt.hasFDerivAt
  have ht := hA.comp_hasDerivAt_of_eq 0 hd
    (RealLinearMaps.expTwist_zero_smul (LevelwiseMeans.mem_fieldsIn_of_mem hW) _).symm
  have hg := (hA.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hY h0.symm
  let v := fderiv ℂ F W d
  have hgg : F W * (F W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hdir : logDirectionalDeriv (fun X => F (PeriodicLattice.expTwist X W)) (F W) (covDiff W l) =
      Complex.I⁻¹ • (v * (F W)⁻¹) := congrArg (Complex.I⁻¹ • ·) (ht.mul_const (F W)⁻¹).deriv
  change HasDerivAt (fun r : ℝ => F (PeriodicLattice.gaugeTransform (gaugeExpCurve l r) W)) v 0 at hg
  rw [show (fun r => F (PeriodicLattice.gaugeTransform (gaugeExpCurve l r) W)) =
    (fun r => gaugeExpCurve l r a * F W * (gaugeExpCurve l r b)⁻¹) from funext hcov] at hg
  rw [hdir, hg.unique (hasDerivAt_conj_flow (l a) (l b) (F W))]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, smul_neg, neg_mul, smul_add, smul_smul,
    inv_mul_cancel₀ Complex.I_ne_zero, one_smul, mul_assoc, hgg, mul_one, ComplexMatrix2.conjugateBy]
  abel

theorem normalizedMean_covDiff [Fintype (Edge L n k j)] (hC : ContourMeanGaugeCovariant)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    {W : Edge L n k j → ComplexMatrix2} (hW : W ∈ fieldSpace L n k j)
    (l : Vertex L n k j → ComplexMatrix2) (hl : ∀ x, l x ∈ ComplexMatrix2.hermitianTraceless)
    (c : Edge L n k (j + 1)) (hc : c.IsPositivelyOriented) (hr : meanRadius W c ≠ 0) :
    holLeftDifferential normalizedMean W (covDiff W l) c =
      covDiff (normalizedMean W) (restrictVertexFunction (j + 1) l) c := by
  simp only [holLeftDifferential, covDiff, extendOddly, if_pos hc]
  exact logDirectionalDeriv_of_covariance hW l hl (fun U => normalizedMean U c)
    (c.source.toSublattice (PeriodicLattice.levelDepth k j)) (c.target.toSublattice (PeriodicLattice.levelDepth k j))
    (by simp only [NoiseRadiusLocal.det_normalizedMean W c hr, isUnit_one])
    (fun r => (hC L hL n k j hn hj W (gaugeExpCurve l r) (fun x => FibreActionProof.det_eq_one_of_compact
        (MinimizerHessian.gaugeExpCurve_mem_compact hl r x)) c hc).2)
    (MinimizerDrift.compact_mean hW c hr).2.2
end YangMills.Construction.RunningCouplingSlope.MeanOrbit
