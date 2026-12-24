import YangMills.Polymers.Contours.BondInCoordinates
import YangMills.Response.Contours.NumbersOfTheStepAreFiniteProof
import YangMills.Polymers.Contours.ImageStateKeepsTranslationsProof
import YangMills.Polymers.Contours.TopFrameOfATorus
import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBound
import YangMills.Expansion.Coupling.DifferenceOfTheCoefficientsProof

noncomputable section
open scoped Topology Quaternion Classical
namespace YangMills.Construction
open TorusFields TorusLumps Filter
open BlockAverages hiding unitStep gaugeTransform
namespace SlopeCoefficient.Pullback
open RunningCouplingSlope.LocalDensityCoefficient (coordTotal secondDeriv_comp_clm IsTwiceDiffAlongBonds)
section AbelianHessian
open RunningCouplingSlope.LocalDensityCoefficient (contDiffAt_coordTotal hessianCoords
  mixedDeriv_eq_hessianCoords tendsto_expOfCoords)
variable {m : ℕ} [NeZero m]
def lineLift (Y : imaginaryQuaternions) : (TorusBond m → ℝ) →L[ℝ] (TorusBond m → imaginaryQuaternions) :=
  ContinuousLinearMap.pi fun b => (ContinuousLinearMap.proj b).smulRight Y
variable {n : ℕ} [NeZero n]
def abelianField (X : imaginaryQuaternions) (θ : TorusBond n → ℝ) : TorusField n :=
  fun x i => expUnit (θ (x, i) • X)
/-- Restrict the coordinate Hessian along a single Lie algebra direction. -/
def abelianHessian (H : GaugeTotal) (n : ℕ) [NeZero n] (X : imaginaryQuaternions) :
    (TorusBond n → ℝ) →L[ℝ] (TorusBond n → ℝ) →L[ℝ] ℝ := (hessianCoords H n).bilinearComp (lineLift X) (lineLift X)
theorem hessianAtTrivial_eq_abelianHessian {H : GaugeTotal} (X : imaginaryQuaternions)
    (hs : IsTwiceDiffAlongBonds H n) (c c' : TorusBond n) :
    hessianAtTrivial H n c c' X X = abelianHessian H n X (Pi.single c 1) (Pi.single c' 1) := by
  have hL (a : TorusBond n) : lineLift X (Pi.single a 1) = Pi.single a X := funext fun b => by
    by_cases h : b = a <;> simp [lineLift, Pi.single_apply, h]
  rw [abelianHessian, ContinuousLinearMap.bilinearComp_apply, hL, hL]
  exact mixedDeriv_eq_hessianCoords (H := H) hs c c' X X
theorem abelianHessian_symm {H : GaugeTotal} (X : imaginaryQuaternions)
    (hs : IsTwiceDiffAlongBonds H n) (u v : TorusBond n → ℝ) : abelianHessian H n X u v = abelianHessian H n X v u :=
  ((contDiffAt_coordTotal hs).isSymmSndFDerivAt (by simp)) (lineLift X u) (lineLift X v)
def latticeGradient (φ : TorusSite n → ℝ) : TorusBond n → ℝ := fun b => φ (b.1 + unitStep n b.2) - φ b.1
theorem gaugeTransform_abelianField (X : imaginaryQuaternions) (φ : TorusSite n → ℝ) (s : ℝ)
    (θ : TorusBond n → ℝ) : gaugeTransform (fun x => expUnit ((s * φ x) • X)) (abelianField X θ) =
      abelianField X (θ - s • latticeGradient φ) := funext fun x => funext fun i => by
  simp only [gaugeTransform, abelianField, ← expUnit_line_neg, ← expUnit_line_add]
  rw [← neg_smul _ X, ← expUnit_line_add]; congr 2
  simp only [Pi.sub_apply, Pi.smul_apply, latticeGradient, smul_eq_mul]; ring
private theorem tendsto_gauge_abelianField (X : imaginaryQuaternions) (φ : TorusSite n → ℝ) :
    Tendsto (fun p : (TorusBond n → ℝ) × ℝ =>
      (((fun x => expUnit ((p.2 * φ x) • X)) : TorusSite n → UnitQuaternion), abelianField X p.1))
      (𝓝 (0, 0)) (𝓝 (1, trivialField n)) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun x => ?_) ?_
  · have hc : Continuous fun p : (TorusBond n → ℝ) × ℝ => expUnit ((p.2 * φ x) • X) :=
      TorusFields.continuous_expUnit.comp ((continuous_snd.mul continuous_const).smul continuous_const)
    simpa [TorusFields.expUnit_zero] using hc.tendsto (0,0)
  · refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun i => ?_
    have hc : Continuous fun p : (TorusBond n → ℝ) × ℝ => expUnit ((p.1 (x, i)) • X) :=
      TorusFields.continuous_expUnit.comp (((continuous_apply (x, i)).comp continuous_fst).smul continuous_const)
    simpa [abelianField, trivialField, TorusFields.expUnit_zero] using hc.tendsto (0,0)
theorem abelianHessian_latticeGradient_of_gaugeFunctionNear {H : GaugeTotal} (X : imaginaryQuaternions) (hg : IsGaugeFunctionNear H n)
    (φ : TorusSite n → ℝ) (u : TorusBond n → ℝ) : abelianHessian H n X u (latticeGradient φ) = 0 := by
  have hC := contDiffAt_coordTotal hg.contDiffAt_perturb
  let L := lineLift (m := n) X
  let A := ContinuousLinearMap.fst ℝ (TorusBond n → ℝ) ℝ
  have hinv := (tendsto_gauge_abelianField X φ).eventually hg.gauge_invariant_near
  let B := A - (ContinuousLinearMap.snd ℝ (TorusBond n → ℝ) ℝ).smulRight (latticeGradient φ)
  have he : coordTotal H n ∘ L.comp B =ᶠ[𝓝 0] coordTotal H n ∘ L.comp A := by
    filter_upwards [hinv] with p hp
    change H n (abelianField X (p.1 - p.2 • latticeGradient φ)) = H n (abelianField X p.1)
    rwa [gaugeTransform_abelianField] at hp
  have h := secondDeriv_comp_clm hC (L.comp B) (u, 0) (0, 1)
  rw [he.fderiv.fderiv_eq, secondDeriv_comp_clm hC] at h
  simpa [A, B, L, abelianHessian, hessianCoords] using h.symm
end AbelianHessian
section LatticeKernel
variable {H : GaugeTotal} {K : LatticeBond → LatticeBond → ℝ}
theorem norm_quaternionI : ‖quaternionI‖ = 1 := by apply _root_.YangMills.Construction.FamilyNorms.norm_quaternionI
theorem valMinAbs_intCast_of_small {n : ℕ} [NeZero n] {z : ℤ} (h : 2 * z.natAbs + 1 < n) :
    ((z : ZMod n)).valMinAbs = z :=
  BlockAverages.valMinAbs_intCast_of_small (Or.inr (by rw [← Int.natCast_natAbs]; omega))
theorem siteOfInt_sub {n : ℕ} (a b : Fin 4 → ℤ) :
    (siteOfInt (a - b) : TorusSite n) = siteOfInt a - siteOfInt b := funext fun i => by
  simp [siteOfInt]
theorem bondFrom_zero {n : ℕ} (c : LatticeBond) : bondFrom (0 : TorusSite n) c = (siteOfInt c.1, c.2) := by
  simp [bondFrom]
section OnTheTorus
variable {n : ℕ} [NeZero n]
open RunningCouplingSlope.LocalDensityCoefficient in
theorem hessianAtTrivial_translate (ht : IsGaugeTotalAt H n) (X : imaginaryQuaternions) (u : TorusSite n)
    (b b' : TorusBond n) :
    hessianAtTrivial H n (b.1 + u, b.2) (b'.1 + u, b'.2) X X = hessianAtTrivial H n b b' X X := by
  have he : coordTotal H n ∘ coordShift (-u) =ᶠ[𝓝 0] coordTotal H n := by
    let v := RunningCouplingSlope.LocalDensityCoefficient.siteCoords (-u)
    have hv : (siteOfInt v : TorusSite n) = -u := funext fun i => ZMod.coe_valMinAbs _
    filter_upwards [tendsto_expOfCoords.eventually
      (ht.isometry_invariant (TranslationKernel.translation v) rfl (fun _ => rfl))] with θ hθ
    simpa only [hv, translate_expOfCoords] using! hθ _ (TranslationKernel.translation_transports v (expOfCoords θ))
  have h := secondDeriv_comp_clm (contDiffAt_coordTotal ht.contDiffAt_perturb) (coordShift (-u))
    (Pi.single b X : TorusBond n → imaginaryQuaternions) (Pi.single b' X : TorusBond n → imaginaryQuaternions)
  rw [he.fderiv.fderiv_eq, coordShift_single, coordShift_single, sub_neg_eq_add, sub_neg_eq_add] at h
  unfold hessianAtTrivial
  rw [mixedDeriv_eq_hessianCoords ht.contDiffAt_perturb, mixedDeriv_eq_hessianCoords ht.contDiffAt_perturb]
  exact h.symm
theorem latticeGradient_single (y : TorusSite n) : latticeGradient (Pi.single y (1 : ℝ) : TorusSite n → ℝ) =
      ∑ ν : Fin 4, ((Pi.single (y - unitStep n ν, ν) (1 : ℝ) : TorusBond n → ℝ) - Pi.single (y, ν) (1 : ℝ)) := by
  funext ⟨w, μ⟩
  simp only [latticeGradient, Finset.sum_apply, Pi.sub_apply]; rw [Fintype.sum_eq_single μ]
  · simp [Pi.single_apply, eq_sub_iff_add_eq]
  · intro ν hν; simp [Pi.single_apply, hν.symm]
theorem hessianAtTrivial_divergence_of_gaugeFunctionNear (hg : IsGaugeFunctionNear H n)
    (X : imaginaryQuaternions) (b : TorusBond n) (y : TorusSite n) :
    ∑ ν : Fin 4, (hessianAtTrivial H n (y - unitStep n ν, ν) b X X - hessianAtTrivial H n (y, ν) b X X) = 0 := by
  have h := abelianHessian_latticeGradient_of_gaugeFunctionNear X hg (Pi.single y (1 : ℝ)) (Pi.single b (1 : ℝ))
  rw [latticeGradient_single, map_sum] at h; simp_rw [map_sub] at h
  simp_rw [hessianAtTrivial_eq_abelianHessian X hg.contDiffAt_perturb,
    abelianHessian_symm X hg.contDiffAt_perturb _ (Pi.single b 1)]
  exact h
end OnTheTorus
end LatticeKernel
-- Logarithm
abbrev imPart := QuaternionLog.imPartL
theorem imPart_coe (w : imaginaryQuaternions) : imPart (w : ℍ[ℝ]) = w := by
  apply Subtype.ext; rw [QuaternionLog.coe_imPartL]
  ext <;> simp [show (w : ℍ[ℝ]).re = 0 from w.2]
variable {m : ℕ} [NeZero m] {H : GaugeTotal}
-- Exponential Chart
def logPath (V : ℝ → TorusField m) (s : ℝ) (b : TorusBond m) := QuaternionLog.logNearOne (V s b.1 b.2 : ℍ[ℝ])

theorem smooth_logPath {V : ℝ → TorusField m} (h0 : V 0 = trivialField m) (hV : ∀ b : TorusBond m,
    ContDiffAt ℝ 2 (fun s => (V s b.1 b.2 : ℍ[ℝ])) 0) : logPath V 0 = 0 ∧ ContDiffAt ℝ 2 (logPath V) 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), RunningCouplingSlope.LocalDensityCoefficient.expOfCoords (logPath V s) = V s := by
  have hu (b : TorusBond m) : (V 0 b.1 b.2 : ℍ[ℝ]) = 1 := by simp [h0, trivialField]
  refine ⟨funext fun b => by simp [logPath, h0, trivialField, QuaternionLog.logNearOne_one], ?_, ?_⟩
  · refine contDiffAt_pi.mpr fun b => ?_
    have he : ContDiffAt ℝ 2 QuaternionLog.logNearOne (V 0 b.1 b.2 : ℍ[ℝ]) :=
      (hu b).symm ▸ QuaternionLog.contDiffAt_logNearOne.of_le (by norm_num)
    exact he.comp 0 (hV b)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ b : TorusBond m,
      NormedSpace.exp (QuaternionLog.logNearOne (V s b.1 b.2 : ℍ[ℝ]) : ℍ[ℝ]) = (V s b.1 b.2 : ℍ[ℝ]) := by
    refine eventually_all.mpr fun b => ?_
    have h : Tendsto (fun s => (V s b.1 b.2 : ℍ[ℝ])) (𝓝 0) (𝓝 1) := (hu b) ▸ (hV b).continuousAt.tendsto
    filter_upwards [h.eventually QuaternionLog.exp_logNearOne] with s hs
    exact hs (CStarRing.norm_coe_unitary _)
  exact he.mono fun s hs => funext fun x => funext fun i => Subtype.ext (hs (x, i))
open RunningCouplingSlope.LocalDensityCoefficient in
theorem fderiv_coordTotal_zero (ht : IsGaugeTotalAt H m) : fderiv ℝ (coordTotal H m) 0 = 0 := by
  ext w; change fderiv ℝ (coordTotal H m) 0 w = 0
  rw [← Finset.univ_sum_single w, map_sum]; refine Finset.sum_eq_zero fun b _ => ?_
  obtain ⟨g,hg⟩ := ColdStepAtMirrorFrames.FlatBondVariation.exists_conj_eq_neg (w b)
  have hneg : conjAction g (w b) = -(w b) := Subtype.ext hg
  have hd : DifferentiableAt ℝ (coordTotal H m) (coordConj g 0) := by
    rw [map_zero]; exact (contDiffAt_coordTotal ht.contDiffAt_perturb).differentiableAt (by simp)
  have he := (coordTotal_conj ht.constant_gauge_invariant g).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 hd (coordConj g).differentiableAt, (coordConj g).fderiv, map_zero] at he
  have hb := congrArg (fun D => D (Pi.single b (w b))) he
  simp only [ContinuousLinearMap.comp_apply, coordConj_single, hneg, Pi.single_neg, map_neg] at hb; linarith

theorem hessianAtTrivial_eq_fderiv_coordTotal (ht : IsGaugeTotalAt H m) (b b' : TorusBond m)
    (X X' : imaginaryQuaternions) :
    hessianAtTrivial H m b b' X X' = fderiv ℝ (fderiv ℝ (coordTotal H m)) 0 (Pi.single b X) (Pi.single b' X') :=
  RunningCouplingSlope.LocalDensityCoefficient.mixedDeriv_eq_hessianCoords ht.contDiffAt_perturb b b' X X'
-- Bounds
theorem abs_hessianAtTrivial_le (ht : IsGaugeTotalAt H m) {B : ℝ} (b b' : TorusBond m)
    (hB : ∀ Y Y' : imaginaryQuaternions, ‖Y‖ = 1 → ‖Y'‖ = 1 → |hessianAtTrivial H m b b' Y Y'| ≤ B)
    (X X' : imaginaryQuaternions) : |hessianAtTrivial H m b b' X X'| ≤ ‖X‖ * ‖X'‖ * B := by
  rw [RunningCouplingSlope.LocalDensityCoefficient.hessianAtTrivial_eq_inner_mul ht, abs_mul]
  exact mul_le_mul (abs_real_inner_le_norm (X : ℍ[ℝ]) (X' : ℍ[ℝ]))
    (hB _ _ norm_quaternionI norm_quaternionI) (abs_nonneg _) (by positivity)
end SlopeCoefficient.Pullback
end YangMills.Construction
end

open Filter Asymptotics
open scoped Topology Quaternion
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope.Diagonal
open BlockAverages hiding gaugeTransform unitStep
open TorusFields TorusLumps SlopeCoefficient SlopeCoefficient.Pullback
open scoped Classical
variable {m : ℕ} [NeZero m] {H : GaugeTotal}

abbrev Velocity (m : ℕ) := TorusBond m → imaginaryQuaternions
def d₂ (H : GaugeTotal) (m : ℕ) [NeZero m] := fderiv ℝ (fderiv ℝ (LocalDensityCoefficient.coordTotal H m)) 0
def gradient (φ : TorusSite m → imaginaryQuaternions) : Velocity m := fun b => φ (b.1 + unitStep m b.2) - φ b.1
def mass (A : Velocity m) := ∑ b, ‖A b‖ ^ 2
def VelocityOf (V : ℝ → TorusField m) (A : Velocity m) : Prop := V 0 = trivialField m ∧ ∀ b : TorusBond m,
    ∃ q : ℍ[ℝ], HasDerivAt (fun s => ((V s b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) q 0 ∧ imPart q = A b
/-- At a stationary total, the second derivative only sees the velocity. -/
theorem along (h : IsGaugeTotalAt H m) {V : ℝ → TorusField m} {A : Velocity m}
    (hv : VelocityOf V A) (hV : ∀ b : TorusBond m, ContDiffAt ℝ 2 (fun s => (V s b.1 b.2 : ℍ[ℝ])) 0) :
    fderiv ℝ (fderiv ℝ (fun s => H m (V s))) 0 1 1 = d₂ H m A A := by
  let u (b : TorusBond m) (s : ℝ) : ℍ[ℝ] := V s b.1 b.2
  obtain ⟨hc0,hd,hex⟩ := smooth_logPath (V:=V) hv.1 hV
  have h0 (b) : u b 0 = 1 := by simp [u, hv.1, trivialField]
  have hc : HasDerivAt (logPath V) A 0 := hasDerivAt_pi.mpr fun b => by
    obtain ⟨q, hq, he⟩ := hv.2 b
    have hd : HasFDerivAt QuaternionLog.logNearOne imPart (u b 0) := by
      rw [h0]
      simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using!
        imPart.hasFDerivAt.comp (1 : ℍ[ℝ]) QuaternionLog.hasStrictFDerivAt_qlog_one.hasFDerivAt
    rw [← he]; exact hd.comp_hasDerivAt _ hq
  have he : (fun s => H m (V s)) =ᶠ[𝓝 0] LocalDensityCoefficient.coordTotal H m ∘ logPath V :=
    hex.mono fun _ hs => congrArg (H m) hs.symm
  have hf : ContDiffAt ℝ 2 (LocalDensityCoefficient.coordTotal H m) (logPath V 0) := by
    rw [hc0]; exact LocalDensityCoefficient.contDiffAt_coordTotal (H := H) h.contDiffAt_perturb
  rw [LineCalculus.second_fderiv_of_eventuallyEq_comp he hf hd, hc0, fderiv_coordTotal_zero h,
    _root_.zero_apply, add_zero]
  change d₂ H m (deriv (logPath V) 0) (deriv (logPath V) 0) = _; rw [hc.deriv]
theorem symmetric (h : IsGaugeTotalAt H m) (A B : Velocity m) :
    d₂ H m A B = d₂ H m B A := (LocalDensityCoefficient.contDiffAt_coordTotal (H := H) h.contDiffAt_perturb).isSymmSndFDerivAt (by norm_num) A B
theorem smooth_exp (X : imaginaryQuaternions) :
    ContDiffAt ℝ 2 (fun s : ℝ => ((expUnit (s • X) : UnitQuaternion) : ℍ[ℝ])) 0 := by
  change ContDiffAt ℝ 2 (fun s : ℝ => NormedSpace.exp (s • (X : ℍ[ℝ]))) 0
  have he : ContDiff ℝ 2 (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) := AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
  have hu : ContDiff ℝ 2 (fun s : ℝ => s • (X : ℍ[ℝ])) := contDiff_id.smul contDiff_const
  exact (he.comp hu).contDiffAt
omit [NeZero m] in
theorem along_exp (A : Velocity m) : VelocityOf (expAlong m A) A := by
  refine ⟨funext fun x => funext fun i => ?_,
    fun b => ⟨_, GaugedCriticality.hasDerivAt_expUnit_smul (A b), imPart_coe _⟩⟩
  simp [expAlong, trivialField, TorusFields.expUnit_zero]
/-- Project each row onto its colour direction. Gauge cancellation then
follows from the scalar gradient identity for the abelian restriction. -/
theorem gauge_flat (h : IsGaugeTotalAt H m) (A : Velocity m) (φ : TorusSite m → imaginaryQuaternions) :
    d₂ H m A (gradient φ) = 0 := by
  have hg : IsGaugeFunctionNear H m := ⟨h.contDiffAt_perturb,h.gauge_invariant_near⟩
  conv_lhs => arg 1; rw [← Finset.univ_sum_single A]
  rw [map_sum,_root_.sum_apply]; refine Finset.sum_eq_zero fun b _ => ?_
  let f x := inner ℝ (A b : ℍ[ℝ]) (φ x : ℍ[ℝ])
  have hz := abelianHessian_latticeGradient_of_gaugeFunctionNear quaternionI hg f (Pi.single b 1)
  have hs : ∑ c : TorusBond m, latticeGradient f c • Pi.single c (1:ℝ) =
      latticeGradient f := funext fun c => by simp [Finset.sum_apply,Pi.single_apply]
  rw [← hs,map_sum] at hz
  conv_lhs => arg 2; rw [← Finset.univ_sum_single (gradient φ)]
  rw [map_sum]; refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun c _ => ?_; unfold d₂
  rw [← hessianAtTrivial_eq_fderiv_coordTotal h,LocalDensityCoefficient.hessianAtTrivial_eq_inner_mul h,
    hessianAtTrivial_eq_abelianHessian quaternionI h.contDiffAt_perturb,map_smul,smul_eq_mul]
  simp [gradient,latticeGradient,f,inner_sub_right]

theorem gauge_remove (h : IsGaugeTotalAt H m) (A : Velocity m) (φ : TorusSite m → imaginaryQuaternions) :
    d₂ H m (A - gradient φ) (A - gradient φ) = d₂ H m A A := by
  rw [map_sub,gauge_flat h,sub_zero,symmetric h,map_sub,gauge_flat h,sub_zero]

/- The centered coordinate has a single jump around each period. Its gradient cancels a constant wave away from that jump. -/
def ramp (x y : TorusSite m) : ℝ := centredCoords (y - x) secondAxis
theorem jump (x y : TorusSite m) (i : Fin 4) {u : ℝ} (hu : 1 ≤ u*m) :
    |ramp x (y + unitStep m i) - ramp x y - (if i = secondAxis then 1 else 0)| ≤
      16 * u * (1 + (supDist y x : ℝ)) ^ 2 := by
  have hm : 0 < m := NeZero.pos m
  have hu' : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hu) (by positivity)
  let z := (y - x) secondAxis
  have hz : z.valMinAbs.natAbs ≤ supDist y x := LocalDensityCoefficient.natAbs_le_offsetNorm (centredCoords (y-x)) _
  by_cases h : 2 * supDist y x + 3 < m
  · have e : centredCoords (y + unitStep m i - x) secondAxis = z.valMinAbs + if i = secondAxis then 1 else 0 := by
      have hs : (y + unitStep m i - x) secondAxis =
          ((z.valMinAbs + if i = secondAxis then (1 : ℤ) else 0 : ℤ) : ZMod m) := by
        rw [show y + unitStep m i - x = (y-x) + unitStep m i by abel]
        by_cases e : i = secondAxis <;> simp [unitStep, z, e, Ne.symm, Pi.single_apply]
      unfold centredCoords; rw [hs]; apply Pullback.valMinAbs_intCast_of_small
      split <;> omega
    unfold ramp; rw [e]; change |((_ : ℤ) : ℝ) - (z.valMinAbs : ℝ) - _| ≤ _
    split <;> push_cast <;> simp <;> positivity
  · have he : (m : ℝ) ≤ 2 * (supDist y x : ℝ) + 3 := by exact_mod_cast le_of_not_gt h
    have he' : (m : ℝ) + 1 ≤ 4 * (1 + (supDist y x : ℝ)) := by linarith
    have ha (w : TorusSite m) : |ramp x w| ≤ (m : ℝ) / 2 := by
      rw [ramp, centredCoords, le_div_iff₀' two_pos, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (show 2 * ((w - x) secondAxis).valMinAbs.natAbs ≤ m by
        have := ZMod.natAbs_valMinAbs_le ((w-x) secondAxis)
        omega)
    have hb : |(if i = secondAxis then 1 else 0 : ℝ)| ≤ 1 := by split <;> simp
    have hd := (abs_sub _ _).trans (add_le_add (abs_sub _ _ |>.trans
      (add_le_add (ha (y + unitStep m i)) (ha y))) hb)
    refine hd.trans ?_
    calc
      _ = (m : ℝ) + 1 := by ring
      _ ≤ (m + 1) * (u*m) := le_mul_of_one_le_right (by positivity) hu
      _ ≤ 4 * (1 + (supDist y x : ℝ)) * (u * (4 * (1 + (supDist y x : ℝ)))) := by gcongr <;> linarith
      _ = _ := by ring
def weight (θ : ℝ) (x y : TorusSite m) : ℝ := (1 + (supDist x y : ℝ)) ^ 2 * Real.exp (-(θ * supDist x y))
theorem weight_sum {θ : ℝ} (hθ : 0 < θ) (x : TorusSite m) :
    ∑ b : TorusBond m, weight θ b.1 x ≤ 4 * ∑' z, LocalDensityCoefficient.expPolyWeight θ z := by
  rw [Fintype.sum_prod_type, show (∑ y : TorusSite m, ∑ _ : Fin 4, weight θ y x) =
      4 * ∑ y, weight θ y x by simp [Finset.mul_sum]]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let f (y : TorusSite m) := LocalDensityCoefficient.siteCoords (y-x)
  have hf : Function.Injective f := LocalDensityCoefficient.siteCoords_injective.comp (Equiv.subRight x).injective
  refine le_trans ?_ ((LocalDensityCoefficient.summable_expPolyWeight hθ).sum_le_tsum
    (Finset.univ.image f) fun z _ => LocalDensityCoefficient.expPolyWeight_nonneg _ _)
  rw [Finset.sum_image hf.injOn]; refine Finset.sum_le_sum fun y _ => ?_
  change weight θ y x ≤ Real.exp (-(θ * supDist y x)) * (1 + (supDist y x : ℝ)) ^ 4; rw [weight, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by norm_num)) (Real.exp_pos _).le

/- Exponential decay of the Hessian controls its quadratic form by the squared norm of the input. -/
def cellMass (θ : ℝ) := 4 * ∑' z, LocalDensityCoefficient.expPolyWeight θ z
lemma cellMass_nn (θ : ℝ) : 0 ≤ cellMass θ :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => LocalDensityCoefficient.expPolyWeight_nonneg _ _)
def Decay (H : GaugeTotal) (m : ℕ) (C θ : ℝ) : Prop :=
    ∀ (b b' : TorusBond m) (X X' : imaginaryQuaternions), ‖X‖ = 1 → ‖X'‖ = 1 →
      |hessianAtTrivial H m b b' X X'| ≤ C * Real.exp (-(θ * supDist b.1 b'.1))
section
variable {C θ u : ℝ}
lemma expand (ht : IsGaugeTotalAt H m) (X Y : Velocity m) (φ : TorusBond m → TorusSite m → imaginaryQuaternions) :
    d₂ H m X Y = ∑ b, ∑ c, hessianAtTrivial H m b c (X b) (Y c - gradient (φ b) c) := by
  conv_lhs => arg 1; rw [← Finset.univ_sum_single X]
  rw [map_sum, _root_.sum_apply]; refine Finset.sum_congr rfl fun b _ => ?_
  trans d₂ H m (Pi.single b (X b)) (Y - gradient (φ b))
  · rw [map_sub, gauge_flat ht, sub_zero]
  conv_lhs => arg 2; rw [← Finset.univ_sum_single (Y - gradient (φ b))]
  rw [map_sum]; exact Finset.sum_congr rfl fun c _ => (hessianAtTrivial_eq_fderiv_coordTotal ht b c _ _).symm
lemma self_bound (ht : IsGaugeTotalAt H m) (hd : Decay H m C θ) (hc : 0 ≤ C) (hθ : 0 < θ)
    (X : Velocity m) : |d₂ H m X X| ≤ C * cellMass θ * mass X := by
  have hrow : (∑ b : TorusBond m, ∑ c : TorusBond m, ‖X b‖ ^ 2 * weight θ c.1 b.1) ≤ cellMass θ * mass X := by
    rw [mass, Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (weight_sum hθ _) (sq_nonneg _)
  have hcol : (∑ b : TorusBond m, ∑ c : TorusBond m, ‖X c‖ ^ 2 * weight θ c.1 b.1) ≤ cellMass θ * mass X := by
    rw [Finset.sum_comm]; simpa only [weight, TorusFields.supDist_comm] using hrow
  rw [expand ht X X 0]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_
    (show (C/2) * ((∑ b : TorusBond m, ∑ c : TorusBond m, ‖X b‖ ^ 2 * weight θ c.1 b.1) +
      (∑ b : TorusBond m, ∑ c : TorusBond m, ‖X c‖ ^ 2 * weight θ c.1 b.1)) ≤ _ by
        exact (mul_le_mul_of_nonneg_left (add_le_add hrow hcol) (by positivity : 0 ≤ C/2)).trans_eq (by ring)))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_; simp only [gradient, Pi.zero_apply, sub_zero]
  refine (abs_hessianAtTrivial_le ht b c (hd b c) _ _).trans ?_; rw [TorusFields.supDist_comm, weight]
  have hw : (1 : ℝ) ≤ (1 + (supDist c.1 b.1 : ℝ))^2 := one_le_pow₀ (by simp)
  have ha := mul_le_mul_of_nonneg_right hw (show 0 ≤ ‖X b‖^2 + ‖X c‖^2 by positivity)
  have hb := mul_le_mul_of_nonneg_right
    (show 2 * ‖X b‖ * ‖X c‖ ≤ (1 + (supDist c.1 b.1 : ℝ))^2 * (‖X b‖^2 + ‖X c‖^2) by
      nlinarith [sq_nonneg (‖X b‖ - ‖X c‖)])
    (show 0 ≤ C * Real.exp (-(θ * supDist c.1 b.1)) by positivity)
  linarith
end

/- Remove the locally constant part by a gauge transformation before estimating a mixed term. -/
section
variable {C θ u t : ℝ}
def IsSlow (u : ℝ) (f : TorusSite m → ℝ) : Prop := (∀ x, |f x| ≤ 2) ∧ ∀ x y, |f y - f x| ≤ 2 * u * supDist y x
lemma remove_local (hu : 1 ≤ u*m) {f : TorusSite m → ℝ} (hf : IsSlow u f) (x : TorusSite m)
    (c : TorusBond m) : ‖planeWaveOnTorus f c - gradient (fun y => (ramp x y * f x) • thirdGenerator) c‖ ≤
      (34*u) * (1 + (supDist c.1 x : ℝ)) ^ 2 := by
  have hu' : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hu) (by positivity)
  have he : planeWaveOnTorus f c = ((if c.2 = secondAxis then 1 else 0) * f c.1) • thirdGenerator := by
    by_cases h : c.2 = secondAxis <;> simp [planeWaveOnTorus, h]
  erw [he, gradient, ← sub_smul _ _ thirdGenerator, ← sub_smul _ _ thirdGenerator, norm_smul, Real.norm_eq_abs,
    show ‖thirdGenerator‖ = 1 from Pullback.norm_quaternionI, mul_one]
  let d : ℝ := supDist c.1 x
  let b : ℝ := if c.2 = secondAxis then 1 else 0
  have hb : |b| ≤ 1 := by unfold b; split <;> simp
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ := mul_le_mul hb (hf.2 x c.1) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (jump x c.1 c.2 hu) (hf.1 x) (abs_nonneg _) (by positivity)
  let r := ramp x (c.1 + unitStep m c.2) - ramp x c.1
  rw [show (b * f c.1 - (ramp x (c.1 + unitStep m c.2) * f x - ramp x c.1 * f x)) =
    b * (f c.1 - f x) - (r-b) * f x by unfold r; ring]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add h₁ h₂).trans (by
    change 1 * (2*u*d) + 16*u*(1+d)^2 * 2 ≤ 34*u*(1+d)^2
    nlinarith [mul_nonneg hu'.le hd, mul_nonneg hu'.le (sq_nonneg d)])
lemma mixed_bound (ht : IsGaugeTotalAt H m) (hd : Decay H m C θ) (hc : 0 ≤ C) (hθ : 0 < θ)
    (hu : 1 ≤ u*m) {f : TorusSite m → ℝ} (hf : IsSlow u f) (X : Velocity m) :
    |d₂ H m X (planeWaveOnTorus f)| ≤ (34*u*C*cellMass θ) * ∑ b, ‖X b‖ := by
  have hu' : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hu) (by positivity)
  rw [expand ht _ _ (fun b y => (ramp b.1 y * f b.1) • thirdGenerator), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hp := mul_le_mul_of_nonneg_left (weight_sum hθ b.1) (show 0 ≤ 34*u*C*‖X b‖ by positivity)
  rw [Finset.mul_sum] at hp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_) (hp.trans_eq (by
    unfold cellMass; ring)))
  refine @fun c _ => (abs_hessianAtTrivial_le ht b c (hd b c) _ _).trans ?_; rw [TorusFields.supDist_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (remove_local hu hf b.1 c)
    (norm_nonneg _)) (by positivity)).trans_eq (by unfold weight; ring)
lemma norm_sum_le {D : ℝ} (X : Velocity m) (hu : 0 < u) (hx : mass X ≤ D * m^4 * u^4) :
    ∑ b, ‖X b‖ ≤ (D + 4) * m^4 * u^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    show u^2 * ‖X b‖ ≤ ‖X b‖^2 + u^4 by nlinarith [sq_nonneg (‖X b‖ - u^2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const] at h
  have hcard : Fintype.card (TorusBond m) = m^4 * 4 := by simp [TorusBond, TorusSite]
  rw [Finset.card_univ, hcard, nsmul_eq_mul] at h; push_cast at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < u^2); unfold mass at hx; linarith
end

/- Both waves may have arbitrary gradient terms and errors whose mean square is of order four in the frequency. -/
section
variable {C θ u D t : ℝ} {j : ℤ}
def Close (u D : ℝ) (A B : Velocity m) : Prop := ∃ (φ : TorusSite m → imaginaryQuaternions)
    (X : Velocity m), A - gradient φ = B + X ∧ mass X ≤ D * m^4 * u^4
def phase (t : ℝ) (x : TorusSite m) := Complex.exp (Complex.I * ((t * (centredCoords x 0 : ℝ) : ℝ) : ℂ))
def cosine (t : ℝ) (a : ℂ) (x : TorusSite m) := (a * phase t x).re
lemma phase_norm (t : ℝ) (x : TorusSite m) : ‖phase t x‖ = 1 := by simp [phase, Complex.norm_exp]
lemma phase_cast (h : t*m = 2 * Real.pi*j) (x : TorusSite m) {z : ℤ} (hz : (z : ZMod m) = x 0) :
    phase t x = Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)) := by
  have he : (z : ZMod m) = ((centredCoords x 0 : ℤ) : ZMod m) := by simp [centredCoords, hz]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp he
  have h1 : (centredCoords x 0 : ℝ) - z = (m : ℝ) * d := by exact_mod_cast hd
  have h2 : Complex.I * ((t * (centredCoords x 0 : ℝ) : ℝ) : ℂ) =
      Complex.I * ((t * (z : ℝ) : ℝ) : ℂ) + ((j*d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h3 : t * (centredCoords x 0 : ℝ) = t*z + j*d*(2*Real.pi) := by linear_combination t*h1 + d*h
    rw [h3]; push_cast; ring
  rw [phase, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
lemma phase_sub (h : t*m = 2 * Real.pi*j) (x y : TorusSite m) : phase t (x-y) * phase t y = phase t x := by
  rw [phase_cast h _ (z := centredCoords x 0 - centredCoords y 0) (by simp [centredCoords])]; unfold phase
  rw [← Complex.exp_add]; congr 1
  push_cast; ring
lemma slow (h : t*m = 2 * Real.pi*j) (he : |t| ≤ u) (a : ℂ) (ha : ‖a‖ ≤ 2) : IsSlow u (cosine (m := m) t a) := by
  refine ⟨fun x => (Complex.abs_re_le_norm _).trans (by rw [norm_mul, phase_norm, mul_one]; exact ha),
    fun x y => ?_⟩
  rw [cosine, cosine, ← Complex.sub_re, ← mul_sub, ← phase_sub h y x, ← sub_one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, norm_mul, phase_norm, mul_one, mul_assoc]
  refine mul_le_mul ha ?_ (norm_nonneg _) (by norm_num)
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul he (LocalDensityCoefficient.abs_coord_le_offsetNorm _ 0) (abs_nonneg _) ((abs_nonneg _).trans he)
end

/- Pairing the cosine and sine waves removes the dependence on the origin of the torus. -/
variable {C θ u D t : ℝ} {j : ℤ}
def cosineTotal (H : GaugeTotal) (m : ℕ) [NeZero m] (t : ℝ) := ∑ x : TorusSite m,
    hessianAtTrivial H m (0, secondAxis) (x, secondAxis) thirdGenerator thirdGenerator * cosinePhase t x
lemma wave_sum (ht : IsGaugeTotalAt H m) (f : TorusSite m → ℝ) : d₂ H m (planeWaveOnTorus f) (planeWaveOnTorus f) =
    ∑ y, ∑ x, f y * f x * hessianAtTrivial H m (y, secondAxis) (x, secondAxis) thirdGenerator thirdGenerator := by
  have he : planeWaveOnTorus f = ∑ x, f x • (Pi.single (x, secondAxis) thirdGenerator : Velocity m) := by
    funext ⟨x, μ⟩; by_cases h : μ = secondAxis
    · simp [planeWaveOnTorus, h, Finset.sum_apply, Pi.single_apply, smul_ite]
    · simp [planeWaveOnTorus, h, Ne.symm h, Finset.sum_apply, Pi.single_apply]
  rw [he]; simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [hessianAtTrivial_eq_fderiv_coordTotal ht]; unfold d₂; ring
lemma cosine_mul (h : t*m = 2*Real.pi*j) (a : ℂ) (x y : TorusSite m) : cosine t a y *
    cosine t a x + cosine t (-Complex.I * a) y * cosine t (-Complex.I * a) x = ‖a‖ ^ 2 * cosinePhase t (x - y) := by
  have h₁ : (phase t (x-y)).re = cosinePhase t (x-y) := by simp [phase, cosinePhase, Complex.exp_re]
  have h₂ : (phase t y).re ^ 2 + (phase t y).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, phase_norm, one_pow]
  unfold cosine; rw [← phase_sub h x y, ← h₁, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  linear_combination (a.re ^ 2 + a.im ^ 2) * (phase t (x-y)).re * h₂
lemma paired (ht : IsGaugeTotalAt H m) (h : t*m = 2 * Real.pi*j) (a : ℂ) :
    let W := fun z => planeWaveOnTorus (cosine (m := m) t z)
    d₂ H m (W a) (W a) + d₂ H m (W (-Complex.I*a)) (W (-Complex.I*a)) = (m : ℝ)^4 * (‖a‖ ^ 2 * cosineTotal H m t) := by
  dsimp only; rw [wave_sum ht, wave_sum ht, ← Finset.sum_add_distrib]
  have hcard : (m : ℝ)^4 = (Fintype.card (TorusSite m) : ℝ) := by simp [TorusSite]
  rw [hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y _ => ?_; rw [← Finset.sum_add_distrib, cosineTotal, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl)
  have htr : hessianAtTrivial H m (y, secondAxis) (x, secondAxis) thirdGenerator thirdGenerator =
      hessianAtTrivial H m (0, secondAxis) (x-y, secondAxis) thirdGenerator thirdGenerator := by
    simpa only [zero_add, sub_add_cancel] using
      hessianAtTrivial_translate ht thirdGenerator y (0,secondAxis) (x-y,secondAxis)
  rw [htr, ← add_mul, cosine_mul h, mul_assoc, mul_comm (cosinePhase t (x-y))]; rfl

theorem probe_mul (H : GaugeTotal) (m : ℕ) [NeZero m] (t : ℝ) :
    cosineTotal H m t - cosineTotal H m 0 = t^2 * finiteProbe H m t := by
  by_cases h : t = 0
  · simp [h]
  have he : finiteProbe H m t = (cosineTotal H m t - cosineTotal H m 0) / t^2 := by
    unfold finiteProbe cosineTotal; rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cosinePhase, zero_mul, Real.cos_zero, mul_one, ← mul_div_assoc, mul_sub]; rfl
  rw [he, mul_div_cancel₀ _ (pow_ne_zero 2 h)]
end YangMills.Construction.RunningCouplingSlope.Diagonal
end
