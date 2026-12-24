import Mathlib.Analysis.Complex.Schwarz
import YangMills.Continuum.Schwinger.MotionsAndConcatenation
import YangMills.Continuum.Schwinger.OperatorSeries
import YangMills.Foundations.OneLoopLawDefs
import YangMills.Continuum.Symmetry.OrderedTuplesOfFunctionsAndTheCosineOfAnAperture
import YangMills.Continuum.Symmetry.RadialMollifiers
noncomputable section
open scoped InnerProductSpace

namespace YangMills.Construction.EuclideanFunctionals
theorem EuclidFunctionalWithRecon.coneOp_cls {s : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon s S)
    (x : R4) (hx : 0 ≤ x 3) (G : finCombIn upperHalf) : σ.coneOp (SpectralPoint.ofRealPoint x)
    (σ.recon.cls G) = readClass σ.recon.cls ((EuclidMotion.transl x).actFree G.1) := σ.recon.transl_cls x hx G

noncomputable section
namespace AxialSmoothing
open Metric Set SpectralPoint
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
def time (t : ℝ) : Fin 4 → ℂ := ![0,0,0,t]
def T (t : ℝ) : σ.space →L[ℂ] σ.space := σ.coneOp (time t)
@[simp] theorem time_margin (t : ℝ) : coneMargin (time t) = t := by
  simp [coneMargin,time,spatialComplex,Fin.sum_univ_three]
@[simp] theorem ofReal_margin (x : R4) : coneMargin (ofRealPoint x) = x 3 := by
  simp [coneMargin,ofRealPoint,spatialComplex]
theorem T_le (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 ≤ t) : ‖T σ t‖ ≤ 1 :=
  hσ.bound _ ((time_margin t).symm ▸ ht : 0 ≤ coneMargin (time t))
theorem ball_margin {z : Fin 4 → ℂ} {t : ℝ} (hz : z ∈ ball (time t) (t/4)) : 0 < coneMargin z := by
  have h (i : Fin 4) : ‖z i - time t i‖ < t/4 := lt_of_le_of_lt (norm_le_pi_norm (z - time t) i)
    (by simpa only [mem_ball,dist_eq_norm_sub] using hz)
  have hs (j : Fin 3) : |(spatialComplex z j).im| < t/4 := by
    apply lt_of_le_of_lt (Complex.abs_im_le_norm _)
    simpa [spatialComplex,show time t j.castSucc = 0 by fin_cases j <;> simp [time]] using h j.castSucc
  have ht : |(z 3).re - t| < t/4 := by simpa [time] using (Complex.abs_re_le_norm _).trans_lt (h 3)
  rw [coneMargin,Fin.sum_univ_three]; linarith [hs 0,hs 1,hs 2,(abs_lt.mp ht).1]
/-- The cone semigroup changes by O(δ/t) under a perturbation of size δ
of a positive time translation. -/
theorem near_time (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 < t) {z : Fin 4 → ℂ} (hz : dist z (time t) < t/4) :
    ‖σ.coneOp (time t) - σ.coneOp z‖ ≤ 2 / (t/4) * dist z (time t) := by
  have hd : DifferentiableOn ℂ σ.coneOp (ball (time t) (t/4)) :=
    fun z hz => (hσ.diff z (ball_margin hz)).differentiableWithinAt
  have hm : MapsTo σ.coneOp (ball (time t) (t/4)) (closedBall (σ.coneOp (time t)) 2) := by
    intro z hz; rw [mem_closedBall, dist_eq_norm_sub]
    have ha : 0 ≤ coneMargin (time t) := by simpa using ht.le
    exact (norm_sub_le _ _).trans (by linarith [hσ.bound _ ha,hσ.bound z (ball_margin hz).le])
  rw [← dist_eq_norm_sub, dist_comm]; exact Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (mem_ball.mpr hz)
end AxialSmoothing
end

namespace TubeSemigroup
open Complex ComplexConjugate ForwardTube
theorem lightConePlus_re (v : ℂ × ℂ) : (lightConePlus v).re = v.1.re - v.2.im := by
  simp [lightConePlus, sub_eq_add_neg]
theorem lightConeMinus_re (v : ℂ × ℂ) : (lightConeMinus v).re = v.1.re + v.2.im := by simp [lightConeMinus]
theorem mem_forwardTube_iff (v : ℂ × ℂ) : v ∈ forwardTube ↔ 0 < v.1.re - v.2.im ∧ 0 < v.1.re + v.2.im := by
  change ((lightConePlus v).re > 0 ∧ (lightConeMinus v).re > 0) ↔ _; rw [lightConePlus_re, lightConeMinus_re]
theorem complexBoost_complexBoost (z w : ℂ) (v : ℂ × ℂ) :
    complexBoost z (complexBoost w v) = complexBoost (z + w) v := by
  apply GramKernelArgs.eq_of_lightCone <;>
    simp only [lightConePlus_complexBoost, lightConeMinus_complexBoost, mul_add, neg_add, Complex.exp_add, mul_assoc]
theorem complexBoost_zero (v : ℂ × ℂ) : complexBoost 0 v = v := by
  apply GramKernelArgs.eq_of_lightCone <;> simp [lightConePlus_complexBoost, lightConeMinus_complexBoost]
theorem forwardTube_open_convex : IsOpen forwardTube ∧ Convex ℝ forwardTube := by
  let t := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let x := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have half (L : ℂ × ℂ →L[ℝ] ℝ) : IsOpen {v | 0 < L v} ∧ Convex ℝ {v | 0 < L v} :=
    ⟨isOpen_lt continuous_const L.continuous, convex_halfSpace_gt L.toLinearMap.isLinear 0⟩
  rw [show forwardTube = {v | 0 < (t - x) v} ∩ {v | 0 < (t + x) v} from
    Set.ext mem_forwardTube_iff]
  exact ⟨(half (t - x)).1.inter (half (t + x)).1, (half (t - x)).2.inter (half (t + x)).2⟩
theorem lightConePlus_tubeStar_eq_conj (v : ℂ × ℂ) : lightConePlus (tubeStar v) = conj (lightConePlus v) := by
  simp only [lightConePlus, tubeStar, map_add, map_mul, Complex.conj_I]; ring
theorem lightConeMinus_tubeStar_eq_conj (v : ℂ × ℂ) : lightConeMinus (tubeStar v) = conj (lightConeMinus v) := by
  simp only [lightConeMinus, tubeStar, map_sub, map_mul, Complex.conj_I]; ring
end TubeSemigroup

namespace PlateVectorsProduct
open RealPlane ForwardTube
variable {m : SharpScale} {S : ConnFamily}
def LabelsProfilesInDisc {n : ℕ} (c η : ℝ) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) : Prop :=
  ∀ a, φ a ∈ realLabels ∧ α a ∈ complexProfiles ∧ tsupport (α a) ⊆ openDiscAt 0 (c * η)
def plateFactorProduct {n : ℕ} (p η : ℝ) (C : (RealPlane → ℝ) → ℝ)
    (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) : ℝ := ∏ a, C (φ a) * η ^ (-p) * profileL1Norm (α a)
def TimesSpaced {n : ℕ} (η : ℝ) (z : Fin n → RealPlane) : Prop :=
  (∀ hn : 0 < n, η / 4 ≤ z ⟨0, hn⟩ 0) ∧ ∀ (k : ℕ) (hk : k + 1 < n), η / 2 ≤ z ⟨k + 1, hk⟩ 0 - z ⟨k, by omega⟩ 0
def shiftedProducts {n : ℕ} (z : Fin n → RealPlane) (α : Fin n → RealPlane → ℂ)
    (φ : Fin n → RealPlane → ℝ) (a : Fin n) : R4 → ℂ := (planeShift (z a)).actFn (productFunction (α a) (φ a))
def productsOfShiftedProfiles {n : ℕ} (w : Fin n → RealPlane) (α : Fin n → RealPlane → ℂ)
    (φ : Fin n → RealPlane → ℝ) (a : Fin n) : R4 → ℂ := productFunction (translateProfile (w a) (α a)) (φ a)
def successiveDiffs {q : ℕ} (w : Fin (q + 1) → RealPlane) (k : Fin q) : RealPlane := w k.succ - w k.castSucc
def VectorProperties (σ : EuclidFunctionalWithRecon m S) (η : ℝ) {n : ℕ} (α : Fin n → RealPlane → ℂ)
    (φ : Fin n → RealPlane → ℝ) : Prop := IsOpen (shiftedForwardTube n η) ∧
    Convex ℝ (shiftedForwardTube n η) ∧ DifferentiableOn ℂ (σ.productVec η α φ) (shiftedForwardTube n η) ∧
    ∀ z : Fin n → RealPlane, TimesSpaced η z → entryProduct (shiftedProducts z α φ) ∈ finCombIn upperHalf ∧
    σ.productVec η α φ (fun a => embedPlane (z a)) = readClass σ.recon.cls (entryProduct (shiftedProducts z α φ))
def KernelFormula (σ : EuclidFunctionalWithRecon m S) (p η : ℝ)
    (C : (RealPlane → ℝ) → ℝ) {q : ℕ} (α : Fin (q + 1) → RealPlane → ℂ) (φ : Fin (q + 1) → RealPlane → ℝ) : Prop :=
  HolomorphicOnTuples (shiftedForwardTubePow q η) (σ.productKernel η α φ) ∧ (∀ v ∈ shiftedForwardTubePow q η,
      ‖σ.productKernel η α φ v‖ ≤ plateFactorProduct p η C α φ) ∧
    ∀ w : Fin (q + 1) → RealPlane, (∀ k, η / 2 ≤ successiveDiffs w k 0) →
      ComplexComponents (productsOfShiftedProfiles w α φ) ∧
      centeredFnFree S (complexTuple (productsOfShiftedProfiles w α φ)) =
        σ.productKernel η α φ fun k => embedPlane (successiveDiffs w k)
def labelConstExt (d : PlaneDataWithAperture m S) (ψ : RealPlane → ℝ) : ℝ :=
  open Classical in if hψ : ψ ∈ realLabels then d.base.labelConst ⟨ψ, hψ⟩ else 0

/-- Both plate formulas are used at the same radial profile and with the plane's fixed label bounds. -/
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (η : ℝ), 0 < η → η ≤ 1 →
    ∀ (δ : ℕ+ → RealPlane → ℝ), d.IsRadialMollifier η δ → ∀ j : ℕ+, (∀ (n : ℕ) (φ : Fin n → realLabels),
        VectorProperties d.base.sigma η (fun _ => ofRealFun (δ j)) (fun i => (φ i).1)) ∧
      ∀ (q : ℕ) (φ : Fin (q + 1) → realLabels),
        KernelFormula d.base.sigma d.base.expo η (labelConstExt d) (fun _ => ofRealFun (δ j)) (fun i => (φ i).1)
end PlateVectorsProduct

namespace TubeSemigroup
open Set
open ForwardTube (lightConePlus lightConeMinus forwardTube)
open EuclidFunctionalWithRecon
theorem lightConePlus_add (v w : ℂ × ℂ) : lightConePlus (v + w) = lightConePlus v + lightConePlus w := by
  simp only [lightConePlus, Prod.fst_add, Prod.snd_add]; ring

theorem lightConeMinus_add (v w : ℂ × ℂ) : lightConeMinus (v + w) = lightConeMinus v + lightConeMinus w := by
  simp only [lightConeMinus, Prod.fst_add, Prod.snd_add]; ring

open SpectralPoint
private theorem planeEmbed_positive {v : ℂ × ℂ} (hv : v ∈ ForwardTube.forwardTube) : 0 < coneMargin (planeEmbed v) := by
  have he : coneMargin (planeEmbed v) = v.1.re - |v.2.im| := by
    simp [coneMargin, spatialComplex, planeEmbed, Fin.sum_univ_three]
  rw [he, sub_pos, abs_lt]; obtain ⟨hp, hm⟩ := (TubeSemigroup.mem_forwardTube_iff v).1 hv
  exact ⟨by linarith, by linarith⟩


private theorem planeEmbed_real (y : RealPlane) :
    planeEmbed (ForwardTube.embedPlane y) = ofRealPoint (RealPlane.embedFour y) := by
  ext i
  fin_cases i <;> simp [planeEmbed, ofRealPoint, ForwardTube.embedPlane, RealPlane.embedFour,
    PeriodicLattice.coordVec]

variable {c : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon c S)
theorem real_point (y : RealPlane) (hy : 0 ≤ y 0) (G : finCombIn upperHalf) : σ.wedgeIntegralOp
    (ForwardTube.embedPlane y) (σ.recon.cls G) = readClass σ.recon.cls ((planeShift y).actFree G.1) := by
  rw [EuclidFunctionalWithRecon.wedgeIntegralOp, planeEmbed_real]
  exact σ.coneOp_cls (RealPlane.embedFour y) (by simpa [RealPlane.embedFour, PeriodicLattice.coordVec] using hy) G


/-- Start with one insertion, followed by the same alternating vector used in the plate formula. -/
def word (n : ℕ) (A : Fin (n + 1) → σ.space →L[ℂ] σ.space) (v : Fin n → ℂ × ℂ) : σ.space :=
  A 0 (σ.alternatingVec n v (Fin.tail A))

theorem word_bounds (h : σ.ConeCondition) (n : ℕ) (A : Fin (n + 1) → σ.space →L[ℂ] σ.space) :
    (∀ v ∈ pi univ fun _ : Fin n => forwardTube, ‖word σ n A v‖ ≤ (∏ i, ‖A i‖) * ‖σ.recon.vac‖) ∧
    DifferentiableOn ℂ (word σ n A) (pi univ fun _ : Fin n => forwardTube) := by
  induction n with
  | zero =>
    refine ⟨fun v _ => ?_, differentiableOn_const (A 0 σ.recon.vac)⟩
    simpa [word, alternatingVec] using (A 0).le_opNorm σ.recon.vac
  | succ n ih =>
    obtain ⟨hb, hd⟩ := ih (Fin.tail A)
    have tail : MapsTo Fin.tail (pi univ fun _ : Fin (n+1) => forwardTube)
        (pi univ fun _ : Fin n => forwardTube) := fun _ hv i _ => hv i.succ (mem_univ _)
    have head : MapsTo (fun v : Fin (n+1) → ℂ × ℂ => v 0)
        (pi univ fun _ => forwardTube) forwardTube := fun _ hv => hv 0 (mem_univ _)
    refine ⟨@fun v hv => ?_, ?_⟩
    · change ‖A 0 (σ.wedgeIntegralOp (v 0) (word σ n (Fin.tail A) (Fin.tail v)))‖ ≤ _
      rw [Fin.prod_univ_succ, mul_assoc]
      refine ((A 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h₀ : ‖σ.wedgeIntegralOp (v 0)‖ ≤ 1 := h.bound (planeEmbed (v 0)) (planeEmbed_positive (head hv)).le
      exact ((σ.wedgeIntegralOp _).le_of_opNorm_le h₀ _).trans (by
        rw [one_mul]
        exact hb _ (tail hv))
    · have hdiff : DifferentiableOn ℂ σ.coneOp {z | 0 < coneMargin z} :=
        fun z hz => (h.diff z hz).differentiableWithinAt
      have he : Differentiable ℂ planeEmbed := differentiable_pi.2 fun k => by
        fin_cases k <;> simp [planeEmbed]
      have hw : DifferentiableOn ℂ σ.wedgeIntegralOp forwardTube :=
        hdiff.comp he.differentiableOn fun _ hv => planeEmbed_positive hv
      have ht : Differentiable ℂ (Fin.tail : (Fin (n + 1) → ℂ × ℂ) → Fin n → ℂ × ℂ) :=
        differentiable_pi.2 fun i => differentiable_apply i.succ
      have hh : Differentiable ℂ (fun v : Fin (n+1) → ℂ × ℂ => v 0) := differentiable_apply 0
      have h₁ := hw.comp hh.differentiableOn head
      have h₂ := hd.comp ht.differentiableOn tail
      exact (A 0).differentiable.differentiableOn.comp (h₁.clm_apply h₂) (mapsTo_univ _ _)
end TubeSemigroup
end YangMills.Construction.EuclideanFunctionals
