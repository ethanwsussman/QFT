import Mathlib.Analysis.Complex.Schwarz  import Solution.Continuum.Schwinger.BoundsAndContinuityOfTheMoments  import Solution.Continuum.Symmetry.TopFrequencyOfTheHarmonics  set_option autoImplicit false
noncomputable section  open scoped InnerProductSpace  namespace YangMills.Construction.EuclideanFunctionals
theorem EuclidFunctionalWithRecon.coneOp_cls {s : SharpScale} {S : PhaseFamily} (σ : EuclidFunctionalWithRecon s S) (x : R4) (hx : 0 ≤ x 3) (G : finCombIn upperHalf) : σ.coneOp (SpectralPoint.ofRealPoint x) (σ.recon.cls G) = readClass σ.recon.cls ((EuclidMotion.transl x).actFree G.1) := σ.recon.transl_cls x hx G
namespace AxialSmoothing  open Metric Set SpectralPoint  variable {m : SharpScale} {S : PhaseFamily} (σ : EuclidFunctionalWithRecon m S)
noncomputable def time (t : ℝ) : Fin 4 → ℂ := ![0,0,0,t]
noncomputable def T (t : ℝ) : σ.space →L[ℂ] σ.space := σ.coneOp (time t)
@[simp] theorem time_margin (t : ℝ) : coneMargin (time t) = t := by simp [coneMargin,time,spatialComplex,Fin.sum_univ_three]
@[simp] theorem ofReal_margin (x : R4) : coneMargin (ofRealPoint x) = x 3 := by simp [coneMargin,ofRealPoint,spatialComplex]
theorem T_le (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 ≤ t) : ‖T σ t‖ ≤ 1 := hσ.bound _ ((time_margin t).symm ▸ ht : 0 ≤ coneMargin (time t))
theorem ball_margin {z : Fin 4 → ℂ} {t : ℝ} (hz : z ∈ ball (time t) (t/4)) : 0 < coneMargin z := by
  have h (i : Fin 4) : ‖z i - time t i‖ < t/4 := lt_of_le_of_lt (norm_le_pi_norm (z - time t) i) (by simpa only [mem_ball,dist_eq_norm_sub] using hz); have hs (j : Fin 3) : |(spatialComplex z j).im| < t/4 := by apply lt_of_le_of_lt (Complex.abs_im_le_norm _); simpa [spatialComplex,show time t j.castSucc = 0 by fin_cases j <;> simp [time]] using h j.castSucc
  have ht : |(z 3).re - t| < t/4 := (by simpa [time] using (Complex.abs_re_le_norm _).trans_lt (h 3)); rw [coneMargin,Fin.sum_univ_three]; linarith [hs 0,hs 1,hs 2,(abs_lt.mp ht).1]
/-- The cone semigroup changes by O(δ/t) under a perturbation of size δ of a positive time translation. -/ theorem near_time (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 < t) {z : Fin 4 → ℂ} (hz : dist z (time t) < t/4) : ‖σ.coneOp (time t) - σ.coneOp z‖ ≤ 2 / (t/4) * dist z (time t) := by
  have hd : DifferentiableOn ℂ σ.coneOp (ball (time t) (t/4)) := fun z hz => (hσ.diff z (ball_margin hz)).differentiableWithinAt
  rw [← dist_eq_norm_sub, dist_comm]; exact Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (show MapsTo σ.coneOp (ball (time t) (t/4)) (closedBall (σ.coneOp (time t)) 2) by
    intro z hz; rw [mem_closedBall, dist_eq_norm_sub]; have ha : 0 ≤ coneMargin (time t) := by simpa using ht.le
    exact (norm_sub_le _ _).trans (by linarith [hσ.bound _ ha,hσ.bound z (ball_margin hz).le])) (mem_ball.mpr hz)
end AxialSmoothing  namespace TubeSemigroup  open Complex ComplexConjugate ForwardTube
theorem lightConePlus_re (v : ℂ × ℂ) : (lightConePlus v).re = v.1.re - v.2.im := by simp [lightConePlus, sub_eq_add_neg]
theorem lightConeMinus_re (v : ℂ × ℂ) : (lightConeMinus v).re = v.1.re + v.2.im := by simp [lightConeMinus]
theorem mem_forwardTube_iff (v : ℂ × ℂ) : v ∈ forwardTube ↔ 0 < v.1.re - v.2.im ∧ 0 < v.1.re + v.2.im := by change ((lightConePlus v).re > 0 ∧ (lightConeMinus v).re > 0) ↔ _; rw [lightConePlus_re, lightConeMinus_re]
theorem complexBoost_complexBoost (z w : ℂ) (v : ℂ × ℂ) : complexBoost z (complexBoost w v) = complexBoost (z + w) v := by
  apply GramKernelArgs.eq_of_lightCone <;>
    simp only [lightConePlus_complexBoost, lightConeMinus_complexBoost, mul_add, neg_add, Complex.exp_add, mul_assoc]
theorem complexBoost_zero (v : ℂ × ℂ) : complexBoost 0 v = v := by apply GramKernelArgs.eq_of_lightCone <;> simp [lightConePlus_complexBoost, lightConeMinus_complexBoost]
theorem forwardTube_open_convex : IsOpen forwardTube ∧ Convex ℝ forwardTube := by
  let t := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ); let x := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ); have half (L : ℂ × ℂ →L[ℝ] ℝ) : IsOpen {v | 0 < L v} ∧ Convex ℝ {v | 0 < L v} := ⟨isOpen_lt continuous_const L.continuous, convex_halfSpace_gt L.toLinearMap.isLinear 0⟩
  rw [show forwardTube = {v | 0 < (t - x) v} ∩ {v | 0 < (t + x) v} from Set.ext mem_forwardTube_iff]
  exact ⟨(half (t - x)).1.inter (half (t + x)).1, (half (t - x)).2.inter (half (t + x)).2⟩
theorem lightConePlus_tubeStar_eq_conj (v : ℂ × ℂ) : lightConePlus (tubeStar v) = conj (lightConePlus v) := by simp only [lightConePlus, tubeStar, map_add, map_mul, Complex.conj_I]; ring
theorem lightConeMinus_tubeStar_eq_conj (v : ℂ × ℂ) : lightConeMinus (tubeStar v) = conj (lightConeMinus v) := by simp only [lightConeMinus, tubeStar, map_sub, map_mul, Complex.conj_I]; ring
end TubeSemigroup  namespace PlateVectorsProduct  open RealPlane ForwardTube  variable {m : SharpScale} {S : PhaseFamily}
def LabelsProfilesInDisc {n : ℕ} (c η : ℝ) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) : Prop := ∀ a, φ a ∈ realLabels ∧ α a ∈ complexProfiles ∧ tsupport (α a) ⊆ openDiscAt 0 (c * η)
def plateFactorProduct {n : ℕ} (p η : ℝ) (C : (RealPlane → ℝ) → ℝ) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) : ℝ := ∏ a, C (φ a) * η ^ (-p) * profileL1Norm (α a)
def TimesSpaced {n : ℕ} (η : ℝ) (z : Fin n → RealPlane) : Prop := (∀ hn : 0 < n, η / 4 ≤ z ⟨0, hn⟩ 0) ∧ ∀ (k : ℕ) (hk : k + 1 < n), η / 2 ≤ z ⟨k + 1, hk⟩ 0 - z ⟨k, by omega⟩ 0
def shiftedProducts {n : ℕ} (z : Fin n → RealPlane) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) (a : Fin n) : R4 → ℂ := (planeShift (z a)).actFn (productFunction (α a) (φ a))
def productsOfShiftedProfiles {n : ℕ} (w : Fin n → RealPlane) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) (a : Fin n) : R4 → ℂ := productFunction (translateProfile (w a) (α a)) (φ a)
def successiveDiffs {q : ℕ} (w : Fin (q + 1) → RealPlane) (k : Fin q) : RealPlane := w k.succ - w k.castSucc
def VectorProperties (σ : EuclidFunctionalWithRecon m S) (η : ℝ) {n : ℕ} (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) : Prop := IsOpen (shiftedForwardTube n η) ∧ Convex ℝ (shiftedForwardTube n η) ∧ DifferentiableOn ℂ (σ.productVec η α φ) (shiftedForwardTube n η) ∧ ∀ z : Fin n → RealPlane, TimesSpaced η z → entryProduct (shiftedProducts z α φ) ∈ finCombIn upperHalf ∧ σ.productVec η α φ (fun a => embedPlane (z a)) = readClass σ.recon.cls (entryProduct (shiftedProducts z α φ))
def KernelFormula (σ : EuclidFunctionalWithRecon m S) (p η : ℝ) (C : (RealPlane → ℝ) → ℝ) {q : ℕ} (α : Fin (q + 1) → RealPlane → ℂ) (φ : Fin (q + 1) → RealPlane → ℝ) : Prop := HolomorphicOnTuples (shiftedForwardTubePow q η) (σ.productKernel η α φ) ∧ (∀ v ∈ shiftedForwardTubePow q η, ‖σ.productKernel η α φ v‖ ≤ plateFactorProduct p η C α φ) ∧ ∀ w : Fin (q + 1) → RealPlane, (∀ k, η / 2 ≤ successiveDiffs w k 0) → ComplexComponents (productsOfShiftedProfiles w α φ) ∧ momentFnFree S (complexTuple (productsOfShiftedProfiles w α φ)) = σ.productKernel η α φ fun k => embedPlane (successiveDiffs w k)
def labelConstExt (d : PlaneDataWithAperture m S) (ψ : RealPlane → ℝ) : ℝ := open Classical in if hψ : ψ ∈ realLabels then d.base.labelConst ⟨ψ, hψ⟩ else 0
/-- Both plate formulas are used at the same radial profile and with the plane's fixed label bounds. -/ def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (η : ℝ), 0 < η → η ≤ 1 → ∀ (δ : ℕ+ → RealPlane → ℝ), d.IsRadialMollifier η δ → ∀ j : ℕ+, (∀ (n : ℕ) (φ : Fin n → realLabels), VectorProperties d.base.sigma η (fun _ => ofRealFun (δ j)) (fun i => (φ i).1)) ∧ ∀ (q : ℕ) (φ : Fin (q + 1) → realLabels), KernelFormula d.base.sigma d.base.expo η (labelConstExt d) (fun _ => ofRealFun (δ j)) (fun i => (φ i).1)
end PlateVectorsProduct  namespace TubeSemigroup  open Set  open ForwardTube (lightConePlus lightConeMinus forwardTube)  open EuclidFunctionalWithRecon
theorem lightConePlus_add (v w : ℂ × ℂ) : lightConePlus (v + w) = lightConePlus v + lightConePlus w := by simp only [lightConePlus, Prod.fst_add, Prod.snd_add]; ring
theorem lightConeMinus_add (v w : ℂ × ℂ) : lightConeMinus (v + w) = lightConeMinus v + lightConeMinus w := by simp only [lightConeMinus, Prod.fst_add, Prod.snd_add]; ring
open SpectralPoint
private theorem planeEmbed_positive {v : ℂ × ℂ} (hv : v ∈ ForwardTube.forwardTube) : 0 < coneMargin (planeEmbed v) := by have he : coneMargin (planeEmbed v) = v.1.re - |v.2.im| := (by simp [coneMargin, spatialComplex, planeEmbed, Fin.sum_univ_three]); rw [he, sub_pos, abs_lt]; obtain ⟨hp, hm⟩ := (TubeSemigroup.mem_forwardTube_iff v).1 hv; exact ⟨by linarith, by linarith⟩
private theorem planeEmbed_real (y : RealPlane) : planeEmbed (ForwardTube.embedPlane y) = ofRealPoint (RealPlane.embedFour y) := by
  ext i
  fin_cases i <;> simp [planeEmbed, ofRealPoint, ForwardTube.embedPlane, RealPlane.embedFour,
    PeriodicLattice.coordVec]
variable {c : SharpScale} {S : PhaseFamily} (σ : EuclidFunctionalWithRecon c S)
theorem real_point (y : RealPlane) (hy : 0 ≤ y 0) (G : finCombIn upperHalf) : σ.wedgeIntegralOp (ForwardTube.embedPlane y) (σ.recon.cls G) = readClass σ.recon.cls ((planeShift y).actFree G.1) := by rw [EuclidFunctionalWithRecon.wedgeIntegralOp, planeEmbed_real]; exact σ.coneOp_cls (RealPlane.embedFour y) (by simpa [RealPlane.embedFour, PeriodicLattice.coordVec] using hy) G
/-- Start with one insertion, followed by the same alternating vector used in the plate formula. -/ def word (n : ℕ) (A : Fin (n + 1) → σ.space →L[ℂ] σ.space) (v : Fin n → ℂ × ℂ) : σ.space := A 0 (σ.alternatingVec n v (Fin.tail A))
theorem word_bounds (h : σ.ConeCondition) (n : ℕ) (A : Fin (n + 1) → σ.space →L[ℂ] σ.space) : (∀ v ∈ pi univ fun _ : Fin n => forwardTube, ‖word σ n A v‖ ≤ (∏ i, ‖A i‖) * ‖σ.recon.vac‖) ∧ DifferentiableOn ℂ (word σ n A) (pi univ fun _ : Fin n => forwardTube) := by
  induction n with
  | zero => exact ⟨fun v _ => (by simpa [word, alternatingVec] using (A 0).le_opNorm σ.recon.vac), differentiableOn_const (A 0 σ.recon.vac)⟩
  | succ n ih =>
    obtain ⟨hb, hd⟩ := ih (Fin.tail A); have tail : MapsTo Fin.tail (pi univ fun _ : Fin (n+1) => forwardTube) (pi univ fun _ : Fin n => forwardTube) := fun _ hv i _ => hv i.succ (mem_univ _); have head : MapsTo (fun v : Fin (n+1) → ℂ × ℂ => v 0) (pi univ fun _ => forwardTube) forwardTube := fun _ hv => hv 0 (mem_univ _); refine ⟨@fun v hv => ?_, ?_⟩
    · change ‖A 0 (σ.wedgeIntegralOp (v 0) (word σ n (Fin.tail A) (Fin.tail v)))‖ ≤ _; rw [Fin.prod_univ_succ, mul_assoc]; refine ((A 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((σ.wedgeIntegralOp _).le_of_opNorm_le (show ‖σ.wedgeIntegralOp (v 0)‖ ≤ 1 from h.bound (planeEmbed (v 0)) (planeEmbed_positive (head hv)).le) _).trans (by
        rw [one_mul]
        exact hb _ (tail hv))
    · have hdiff : DifferentiableOn ℂ σ.coneOp {z | 0 < coneMargin z} := fun z hz => (h.diff z hz).differentiableWithinAt
      have he : Differentiable ℂ planeEmbed := differentiable_pi.2 fun k => by fin_cases k <;> simp [planeEmbed]
      have hw : DifferentiableOn ℂ σ.wedgeIntegralOp forwardTube := hdiff.comp he.differentiableOn fun _ hv => planeEmbed_positive hv; have ht : Differentiable ℂ (Fin.tail : (Fin (n + 1) → ℂ × ℂ) → Fin n → ℂ × ℂ) := differentiable_pi.2 fun i => differentiable_apply i.succ; have hh : Differentiable ℂ (fun v : Fin (n+1) → ℂ × ℂ => v 0) := differentiable_apply 0; exact (A 0).differentiable.differentiableOn.comp ((hw.comp hh.differentiableOn head).clm_apply (hd.comp ht.differentiableOn tail)) (mapsTo_univ _ _)
end TubeSemigroup  end YangMills.Construction.EuclideanFunctionals  end  noncomputable section  namespace YangMills.Construction.ForwardTube  variable {n n' : ℕ}
def realTuple (a : Fin n → RealPlane) : Fin n → ℂ × ℂ := fun i => embedPlane (a i)
/-- Reverse the left list and reflect it in the time mirror. -/
def gramPath (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) (i : Fin (n + n')) : ℂ × ℂ := if h : (i : ℕ) < n then -tubeStar (x ⟨n - 1 - i, by omega⟩)
  else y ⟨i - n, by omega⟩
def gramKernelArgs (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) : Fin (n + n' - 1) → ℂ × ℂ := fun k => gramPath x y ⟨k + 1, by omega⟩ - gramPath x y ⟨k, by omega⟩
def reflectAppend (a : Fin n → RealPlane) (b : Fin n' → RealPlane) : Fin (n + n') → RealPlane := Fin.append (fun i => RealPlane.reflectFirst (a (Fin.rev i))) b
end YangMills.Construction.ForwardTube  end  namespace YangMills.Construction.ForwardTube  open ComplexConjugate  namespace GramKernelArgs  variable {n n' : ℕ}
alias lightConePlus_tubeStar := _root_.YangMills.Construction.EuclideanFunctionals.TubeSemigroup.lightConePlus_tubeStar_eq_conj
alias lightConeMinus_tubeStar := _root_.YangMills.Construction.EuclideanFunctionals.TubeSemigroup.lightConeMinus_tubeStar_eq_conj
theorem embedPlane_sub (p q : RealPlane) : embedPlane (p - q) = embedPlane p - embedPlane q := by simp [embedPlane]
theorem embedPlane_mem_iff (y : RealPlane) : embedPlane y ∈ forwardTube ↔ 0 < y 0 := by simp [forwardTube, lightConePlus, lightConeMinus, embedPlane]
theorem strictMono_of_succ {m : ℕ} (f : Fin m → ℝ) (h : ∀ (i : ℕ) (hi : i + 1 < m), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ m => exact Fin.strictMono_iff_lt_succ.2 fun i => h i.1 (by omega)
theorem mem_successiveDomain (a : Fin n → RealPlane) (ha : ∀ i, a i ∈ RealPlane.openRightHalf) (hm : StrictMono fun i => a i 0) : realTuple a ∈ successiveDomain n := ⟨fun _ => (embedPlane_mem_iff _).2 (ha _), fun i hi => by
  show embedPlane _ - embedPlane _ ∈ forwardTube; rw [← embedPlane_sub, embedPlane_mem_iff]
  have h : a ⟨i, by omega⟩ 0 < a ⟨i + 1, hi⟩ 0 := hm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  simpa [sub_pos] using h⟩
theorem gramKernelArgs_realTuple (a : Fin n → RealPlane) (b : Fin n' → RealPlane) (k : Fin (n + n' - 1)) : gramKernelArgs (realTuple a) (realTuple b) k = embedPlane (RealPlane.successiveDifferences (reflectAppend a b) k) := by
  have he (i : Fin (n + n')) : gramPath (realTuple a) (realTuple b) i = embedPlane (reflectAppend a b i) := by
    induction i using Fin.addCases with
    | left i => have hr : (⟨n - 1 - i, by omega⟩ : Fin n) = i.rev := Fin.ext (by simp only [Fin.val_rev]; omega); simp only [gramPath, Fin.val_castAdd, dif_pos i.isLt, hr, reflectAppend, Fin.append_left]; simp [tubeStar, realTuple, embedPlane, RealPlane.reflectFirst]
    | right i => simp [gramPath, reflectAppend, realTuple, show ¬ n + (i : ℕ) < n by omega]
  rw [gramKernelArgs, he, he, ← embedPlane_sub] <;> rfl
theorem imagBoost_tubeStar (s : ℝ) (v : ℂ × ℂ) : imagBoost s (tubeStar v) = tubeStar (imagBoost s v) := eq_of_lightCone (by simp only [lightConePlus_imagBoost, lightConePlus_tubeStar, map_mul, Complex.conj_ofReal]) (by simp only [lightConeMinus_imagBoost, lightConeMinus_tubeStar, map_mul, Complex.conj_ofReal])
theorem gramKernelArgs_imagBoostTuple (s : ℝ) (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) (k : Fin (n + n' - 1)) : gramKernelArgs (imagBoostTuple s x) (imagBoostTuple s y) k = imagBoost s (gramKernelArgs x y k) := by
  have hneg (v) : imagBoost s (-v) = -imagBoost s v := (RotationRules.isLinearMap_complexBoost _).map_neg v; have he (i : Fin (n + n')) : gramPath (imagBoostTuple s x) (imagBoostTuple s y) i = imagBoost s (gramPath x y i) := by
    unfold gramPath; split
    · rw [hneg, imagBoost_tubeStar] <;> rfl
    · rfl
  rw [gramKernelArgs, gramKernelArgs, he, he, imagBoost_sub]
end GramKernelArgs  end YangMills.Construction.ForwardTube  namespace YangMills.Construction.ForwardTube.ShiftedTubeCoords  open EuclideanFunctionals.TubeSemigroup (lightConePlus_re lightConeMinus_re)
theorem sub_timeTranslate_mem_forwardTube_iff (u : ℂ × ℂ) (s : ℝ) : u - timeTranslate s ∈ forwardTube ↔ (lightConePlus u).re > s ∧ (lightConeMinus u).re > s := by show (lightConePlus (u - timeTranslate s)).re > 0 ∧ (lightConeMinus (u - timeTranslate s)).re > 0 ↔ _; simp only [lightConePlus_re, lightConeMinus_re, timeTranslate, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.ofReal_re, sub_zero]; constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
end YangMills.Construction.ForwardTube.ShiftedTubeCoords  namespace YangMills.Construction.ForwardTube.GramArgsInShiftedTubes  open GramKernelArgs ShiftedTubeCoords
def Holds : Prop := ∀ (n m : ℕ) (η : ℝ), 0 < η → η ≤ 1 → 2 ≤ n + m → ∀ x ∈ shiftedForwardTube n η, ∀ y ∈ shiftedForwardTube m η, gramKernelArgs x y ∈ shiftedForwardTubePow (n + m - 1) η
private theorem shifted_difference {n m : ℕ} {η : ℝ} {x : Fin n → ℂ × ℂ} {y : Fin m → ℂ × ℂ} (hx : x ∈ shiftedForwardTube n η) (hy : y ∈ shiftedForwardTube m η) (k : Fin (n + m - 1)) : gramKernelArgs x y k - timeTranslate (η / 2) ∈ forwardTube := by
  obtain ⟨hx₀, hxs⟩ := hx; obtain ⟨hy₀, hys⟩ := hy; simp only [sub_timeTranslate_mem_forwardTube_iff] at hx₀ hy₀ hxs hys ⊢; have hk : (k : ℕ) < n + m - 1 := k.2
  have hsub (a b : ℂ × ℂ) : -tubeStar a - -tubeStar b = tubeStar (b - a) := by ext <;> simp [tubeStar] <;> ring
  rcases lt_trichotomy ((k : ℕ) + 1) n with h | h | h
  · have hidx : n - 1 - (k : ℕ) = n - 1 - ((k : ℕ) + 1) + 1 := (by omega); simp only [gramKernelArgs, gramPath, dif_pos h, dif_pos (show (k : ℕ) < n by omega), hsub, lightConePlus_tubeStar, lightConeMinus_tubeStar, Complex.conj_re, hidx]; exact hxs (n - 1 - ((k : ℕ) + 1)) (by omega)
  · simp only [gramKernelArgs, gramPath, dif_neg (show ¬ (k : ℕ) + 1 < n by omega), dif_pos (show (k : ℕ) < n by omega), show (k : ℕ) + 1 - n = 0 by omega, show n - 1 - (k : ℕ) = 0 by omega, sub_neg_eq_add, EuclideanFunctionals.TubeSemigroup.lightConePlus_add, EuclideanFunctionals.TubeSemigroup.lightConeMinus_add, lightConePlus_tubeStar, lightConeMinus_tubeStar, Complex.add_re, Complex.conj_re]
    obtain ⟨hx₁, hx₂⟩ := hx₀ (by omega); obtain ⟨hy₁, hy₂⟩ := hy₀ (by omega)
    constructor <;> linarith
  · have hidx : (k : ℕ) + 1 - n = (k : ℕ) - n + 1 := (by omega); simp only [gramKernelArgs, gramPath, dif_neg (show ¬ (k : ℕ) + 1 < n by omega), dif_neg (show ¬ (k : ℕ) < n by omega), hidx]; exact hys (k - n) (by omega)
theorem holds : Holds := by intro n m η _ _ _ x hx y hy; exact Set.mem_univ_pi.2 fun k => ⟨_, shifted_difference hx hy k, add_sub_cancel _ _⟩
-- The zero shift gives strict time ordering of the reflected real tuple.
theorem reflectAppend_strictMono {n m : ℕ} {a : Fin n → RealPlane} {b : Fin m → RealPlane} (ha : realTuple a ∈ successiveDomain n) (hb : realTuple b ∈ successiveDomain m) : StrictMono fun k => reflectAppend a b k 0 := by
  have ht : timeTranslate 0 = 0 := by ext <;> simp [timeTranslate]
  have zero_shift (j : ℕ) : shiftedForwardTube j 0 = successiveDomain j := (by simp only [shiftedForwardTube, shiftedTuples, successiveDomain, zero_div, ht, sub_zero]); rw [← zero_shift] at ha hb; refine strictMono_of_succ _ fun i hi => ?_; have h := shifted_difference ha hb ⟨i, by omega⟩; rw [gramKernelArgs_realTuple, zero_div, ht, sub_zero, embedPlane_mem_iff] at h; simpa [RealPlane.successiveDifferences, sub_pos] using h
end YangMills.Construction.ForwardTube.GramArgsInShiftedTubes  namespace YangMills.Construction.ForwardTube.ShiftedTubeCoords  open EuclideanFunctionals.TubeSemigroup (lightConePlus_re lightConeMinus_re)
theorem mem_translate_image_iff (u : ℂ × ℂ) (s : ℝ) : u ∈ (fun w => timeTranslate s + w) '' forwardTube ↔ (lightConePlus u).re > s ∧ (lightConeMinus u).re > s := by rw [← sub_timeTranslate_mem_forwardTube_iff]; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨u - timeTranslate s, h, add_sub_cancel _ _⟩⟩
theorem shiftedForwardTubePow_eq (q : ℕ) (η : ℝ) : shiftedForwardTubePow q η = {v | ∀ i, (lightConePlus (v i)).re > η / 2 ∧ (lightConeMinus (v i)).re > η / 2} := by ext v; unfold shiftedForwardTubePow translatedPower; rw [Set.mem_univ_pi]; exact forall_congr' fun i => mem_translate_image_iff (v i) (η / 2)
theorem forwardTubePow_eq (q : ℕ) : forwardTubePow q = {v | ∀ i, (lightConePlus (v i)).re > 0 ∧ (lightConeMinus (v i)).re > 0} := by ext v; unfold forwardTubePow; rw [Set.mem_univ_pi]; exact Iff.rfl
theorem shifted_subset {q : ℕ} {ε η : ℝ} (hle : ε ≤ η) : shiftedForwardTubePow q η ⊆ shiftedForwardTubePow q ε := by rw [shiftedForwardTubePow_eq, shiftedForwardTubePow_eq]; intro v hv i; constructor <;> linarith [(hv i).1, (hv i).2]
theorem shifted_subset_forward {q : ℕ} {η : ℝ} (hη : 0 ≤ η) : shiftedForwardTubePow q η ⊆ forwardTubePow q := by rw [shiftedForwardTubePow_eq, forwardTubePow_eq]; intro v hv i; constructor <;> linarith [(hv i).1, (hv i).2]
theorem margin_mem {q : ℕ} (hq : 1 ≤ q) (v : Fin q → ℂ × ℂ) (hv : v ∈ forwardTubePow q) : tubeMargin v ∈ Set.Ioc (0 : ℝ) 1 ∧ v ∈ shiftedForwardTubePow q (tubeMargin v) := by rw [forwardTubePow_eq] at hv; have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩; have hpos : 0 < tubeMargin v := lt_min one_pos (Finite.lt_ciInf_iff.2 fun i => lt_min (hv i).1 (hv i).2); refine ⟨⟨hpos, min_le_left _ _⟩, ?_⟩; rw [shiftedForwardTubePow_eq]; intro i; apply lt_min_iff.mp; exact (half_lt_self hpos).trans_le ((min_le_right _ _).trans (ciInf_le (Set.finite_range _).bddBelow i))
theorem re_lightConePlus_embedPlane (y : RealPlane) : (lightConePlus (embedPlane y)).re = y 0 := by simp [lightConePlus_re, embedPlane]
theorem re_lightConeMinus_embedPlane (y : RealPlane) : (lightConeMinus (embedPlane y)).re = y 0 := by simp [lightConeMinus_re, embedPlane]
theorem re_lightConePlus_conjPair (v : ℂ × ℂ) : (lightConePlus (conjPair v)).re = (lightConeMinus v).re := by simp [lightConePlus_re, lightConeMinus_re, conjPair]
theorem re_lightConeMinus_conjPair (v : ℂ × ℂ) : (lightConeMinus (conjPair v)).re = (lightConePlus v).re := by simp [lightConePlus_re, lightConeMinus_re, conjPair, sub_eq_add_neg]
theorem conjPair_sub (a b : ℂ × ℂ) : conjPair (a - b) = conjPair a - conjPair b := by simp [conjPair]
theorem conjTuple_conjTuple {p : ℕ} (x : Fin p → ℂ × ℂ) : conjTuple (conjTuple x) = x := funext fun i => by simp [conjTuple, conjPair]
theorem conjTuple_mem_shiftedForwardTube {p : ℕ} {η : ℝ} {x : Fin p → ℂ × ℂ} (hx : x ∈ shiftedForwardTube p η) : conjTuple x ∈ shiftedForwardTube p η := by simp only [shiftedForwardTube, shiftedTuples, Set.mem_setOf_eq, sub_timeTranslate_mem_forwardTube_iff] at hx ⊢; obtain ⟨h₁, h₂⟩ := hx; exact ⟨fun h => (by simp only [conjTuple, re_lightConePlus_conjPair, re_lightConeMinus_conjPair]; exact ⟨(h₁ h).2, (h₁ h).1⟩), fun i h => (by simp only [conjTuple, ← conjPair_sub, re_lightConePlus_conjPair, re_lightConeMinus_conjPair]; exact ⟨(h₂ i h).2, (h₂ i h).1⟩)⟩
theorem embedPlaneTuple_mem_iff (p : ℕ) (η : ℝ) (y : Fin p → RealPlane) : embedPlaneTuple y ∈ shiftedForwardTube p η ↔ y ∈ orderedTimeTuples p η := by simp only [shiftedForwardTube, shiftedTuples, orderedTimeTuples, Set.mem_setOf_eq, sub_timeTranslate_mem_forwardTube_iff, embedPlaneTuple, ← GramKernelArgs.embedPlane_sub, re_lightConePlus_embedPlane, re_lightConeMinus_embedPlane, PiLp.sub_apply, and_self]
theorem orderedTimeTuples_nonempty (p : ℕ) {η : ℝ} (hη : 0 < η) : (orderedTimeTuples p η).Nonempty := by refine ⟨fun i => !₂[((i : ℕ) + 1 : ℝ) * η, 0], fun h => ?_, fun i h => ?_⟩ <;> simp; · { linarith }; · { linarith }
end YangMills.Construction.ForwardTube.ShiftedTubeCoords  section  open scoped ComplexOrder InnerProductSpace Classical  noncomputable section  namespace YangMills.Construction  open RealPlane  namespace EuclideanFunctionals
def MaxFrequencyDivisible.Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (k : ℕ), 1 ≤ k → k ∣ 2 * maxFrequency S d.angle (2 * k)
def MaxFrequencyConvex.Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (k l : ℕ), 1 ≤ k → 1 ≤ l → 2 * maxFrequency S d.angle (k + l) ≤ maxFrequency S d.angle (2 * k) + maxFrequency S d.angle (2 * l)
def MaxFrequencyLaw.Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S), maxFrequency S d.angle 2 = 0 → ∀ n : ℕ, maxFrequency S d.angle n = 0
open Complex (I)  namespace PencilHarmonics
def harmonicBound {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S) (q : ℕ) : ℝ := d.base.expo * ((q + 1 : ℕ) : ℝ) / 4
def VanishAbove {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S) {q : ℕ} (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop := ∀ n : ℤ, harmonicBound d q < |(n : ℝ)| → angleHarmonic S d.angle y φ n = 0
def FiniteFourierExpansion {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S) {q : ℕ} (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop := ∀ F : Finset ℤ, (∀ n ∉ F, angleHarmonic S d.angle y φ n = 0) → ∀ z : ℂ, angleFunction S d.angle y φ z = ∑ n ∈ F, angleHarmonic S d.angle y φ n * Complex.exp (4 * I * (n : ℂ) * z)
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ y ∈ pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → realLabels, VanishAbove d y φ ∧ FiniteFourierExpansion d y φ ∧ ∀ n : ℤ, angleHarmonic S d.angle y φ (-n) = (starRingEnd ℂ) (angleHarmonic S d.angle y φ n)
end PencilHarmonics  namespace MaxFrequencyFacts
def symmIcc (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
def FiniteHarmonicSum (S : PhaseFamily) (θ : RealPlane.openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → RealPlane.realLabels) : Prop := ∀ s : ℝ, angleFunction S θ y φ (I * (s : ℂ)) = ∑ ν ∈ symmIcc (maxFrequency S θ (q + 1)), angleHarmonic S θ y φ ν * Complex.exp (-(4 * (ν : ℂ) * (s : ℂ)))
def MaxFrequencyAttained (S : PhaseFamily) (θ : RealPlane.openingAngles) : Prop := ∀ q : ℕ, 1 ≤ q → 1 ≤ maxFrequency S θ (q + 1) → ∃ y ∈ RealPlane.pencilSet θ (q + 1), ∃ φ : Fin (q + 1) → RealPlane.realLabels, angleHarmonic S θ y φ (-(maxFrequency S θ (q + 1) : ℤ)) ≠ 0
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S), (∀ n : ℕ, (maxFrequency S d.angle n : ℝ) ≤ d.base.expo * (n : ℝ) / 4) ∧ (∀ (q : ℕ), 1 ≤ q → ∀ y ∈ RealPlane.pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → RealPlane.realLabels, FiniteHarmonicSum S d.angle y φ) ∧ MaxFrequencyAttained S d.angle
end MaxFrequencyFacts  open ForwardTube
def HasHarmonicExpansion (S : PhaseFamily) (θ : RealPlane.openingAngles) {q : ℕ} (φ : Fin (q + 1) → RealPlane.realLabels) (c : ℤ → (Fin (q + 1) → ℂ × ℂ) → ℂ) : Prop := ∀ z ∈ ForwardTube.orderedTubeUnion q, ∀ s : ℝ, unionKernel S φ (ForwardTube.imagBoostTuple s z) = ∑ h ∈ Finset.Icc (-(maxFrequency S θ (q + 1) : ℤ)) (maxFrequency S θ (q + 1) : ℤ), c h z * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def IsSampleInversion (F : Finset ℤ) {p : ℕ} (W : ℤ → Fin p → ℂ) : Prop := ∀ b : ℤ → ℂ, ∀ h ∈ F, ∑ j : Fin p, W h j * ∑ k ∈ F, b k * Complex.exp (-(4 * (k : ℂ) * (((j : ℕ) : ℝ) : ℂ))) = b h
theorem exists_sampleInversion (F : Finset ℤ) : ∃ W : ℤ → Fin F.card → ℂ, IsSampleInversion F W ∧ ∀ h ∉ F, ∀ j, W h j = 0 := by
  let e := F.equivFin; let v : Fin F.card → ℂ := fun i => (Real.exp (-(4 * (((e.symm i : F) : ℤ) : ℝ))) : ℂ); have hv : Function.Injective v := fun {i j} h => by apply e.symm.injective; apply Subtype.ext; exact_mod_cast mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (neg_injective (Real.exp_injective (Complex.ofReal_injective h)))
  let A := Matrix.vandermonde v; have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (show A.det ≠ 0 from Matrix.det_vandermonde_ne_zero_iff.mpr hv)); refine ⟨fun h j => if hh : h ∈ F then A⁻¹ j (e ⟨h, hh⟩) else 0, ?_, fun h hh j => dif_neg hh⟩; intro b h hh; let u : Fin F.card → ℂ := fun i => b (e.symm i); have hinv : Matrix.vecMul (Matrix.vecMul u A) A⁻¹ = u := by rw [Matrix.vecMul_vecMul, hAinv, Matrix.vecMul_one]
  simp only [dif_pos hh, (fun (j : Fin F.card) => show ∑ k ∈ F, b k * Complex.exp (-(4 * (k : ℂ) * (((j : ℕ) : ℝ) : ℂ))) = ∑ i, b (e.symm i) * A i j by
    rw [← Finset.sum_coe_sort F, ← e.symm.sum_comp]; refine Finset.sum_congr rfl fun i _ => ?_; congr 1; simp only [A, v, Matrix.vandermonde_apply, Complex.ofReal_exp]; rw [← Complex.exp_nat_mul]; congr 1
    push_cast; ring)]
  simpa only [Matrix.vecMul_apply_eq_sum, u, Equiv.symm_apply_apply, mul_comm] using congrFun hinv (e ⟨h, hh⟩)
def sampleCombination {p : ℕ} (W : ℤ → Fin p → ℂ) (S : PhaseFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels) (h : ℤ) (z : Fin (q + 1) → ℂ × ℂ) : ℂ := ∑ j : Fin p, W h j * unionKernel S φ (imagBoostTuple ((j : ℕ) : ℝ) z)
/-- Recover the coefficients by sampling at integer imaginary boosts. -/ def tubeUnionHarmonic (S : PhaseFamily) (θ : RealPlane.openingAngles) {q : ℕ} (φ : Fin (q + 1) → RealPlane.realLabels) : ℤ → (Fin (q + 1) → ℂ × ℂ) → ℂ := sampleCombination (Classical.choose (exists_sampleInversion (MaxFrequencyFacts.symmIcc (maxFrequency S θ (q + 1))))) S φ
namespace TubeUnionHarmonics  variable {q : ℕ}
def EqAngleHarmonicOnPencils (S : PhaseFamily) (θ : RealPlane.openingAngles) (φ : Fin (q + 1) → RealPlane.realLabels) : Prop := ∀ y ∈ RealPlane.pencilSet θ (q + 1), ∀ h ∈ MaxFrequencyFacts.symmIcc (maxFrequency S θ (q + 1)), tubeUnionHarmonic S θ φ h (ForwardTube.embedPlaneTuple y) = angleHarmonic S θ y φ h
def Symmetry (S : PhaseFamily) (θ : RealPlane.openingAngles) (φ : Fin (q + 1) → RealPlane.realLabels) : Prop := ∀ h : ℤ, ∀ z ∈ ForwardTube.orderedTubeUnion q, (∀ σ : Equiv.Perm (Fin (q + 1)), tubeUnionHarmonic S θ (RealPlane.permuteTuple σ φ) h (RealPlane.permuteTuple σ z) = tubeUnionHarmonic S θ φ h z) ∧ (∀ u : ℂ × ℂ, tubeUnionHarmonic S θ φ h (ForwardTube.addConstTuple z u) = tubeUnionHarmonic S θ φ h z) ∧ (∀ s : ℝ, tubeUnionHarmonic S θ φ h (ForwardTube.imagBoostTuple s z) = Complex.exp (-(4 * (h : ℂ) * (s : ℂ))) * tubeUnionHarmonic S θ φ h z)
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ φ : Fin (q + 1) → RealPlane.realLabels, (HasHarmonicExpansion S d.angle φ (tubeUnionHarmonic S d.angle φ) ∧ ∀ h : ℤ, ForwardTube.HolomorphicOnTuples (ForwardTube.orderedTubeUnion q) (tubeUnionHarmonic S d.angle φ h)) ∧ EqAngleHarmonicOnPencils S d.angle φ ∧ Symmetry S d.angle φ
end TubeUnionHarmonics  namespace HarmonicRotationCovariance  variable {q : ℕ}
def RotationFactor (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (x : Fin (q + 1) → RealPlane) (s : ℝ) : Prop := ∀ k : ℤ, tubeUnionHarmonic S θ₀ ψ k (embedPlaneTuple (mapPoints (rotate s) x)) = Complex.exp (4 * I * (k : ℂ) * (s : ℂ)) * tubeUnionHarmonic S θ₀ ψ k (embedPlaneTuple x)
def CovariantBetweenOrdered (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) : Prop := ∀ x ∈ orderedRealTuples q, ∀ s : ℝ, mapPoints (rotate s) x ∈ orderedRealTuples q → RotationFactor S θ₀ ψ x s
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (D : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ ψ : Fin (q + 1) → realLabels, CovariantBetweenOrdered S D.angle ψ
end HarmonicRotationCovariance
def rotatedHarmonic (S : PhaseFamily) (φ₀ : openingAngles) {q : ℕ} (φ : Fin (q + 1) → realLabels) (h : ℤ) (t : ℝ) (y : Fin (q + 1) → RealPlane) : ℂ := Complex.exp (-(4 * I * (h : ℂ) * (t : ℂ))) * tubeUnionHarmonic S φ₀ φ h (embedPlaneTuple (mapPoints (rotate t) y))
def distinctHarmonic (S : PhaseFamily) (θ₀ : openingAngles) {q : ℕ} (ψ : Fin (q + 1) → realLabels) (k : ℤ) : (Fin (q + 1) → RealPlane) → ℂ := fun y => rotatedHarmonic S θ₀ ψ k (Classical.epsilon fun t : ℝ => mapPoints (rotate t) y ∈ orderedRealTuples q) y
namespace DistinctHarmonics  variable {q : ℕ}
def IsAnalyticOnConnectedOpen (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop := AnalyticOnNhd ℝ (distinctHarmonic S θ₀ ψ k) (injectivePointTuples (q + 1)) ∧ IsConnected (injectivePointTuples (q + 1)) ∧ IsOpen (injectivePointTuples (q + 1))
def IsLabelInvariant (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop := ∀ (σ : Equiv.Perm (Fin (q + 1))), ∀ x ∈ injectivePointTuples (q + 1), distinctHarmonic S θ₀ (permuteTuple σ ψ) k (permuteTuple σ x) = distinctHarmonic S θ₀ ψ k x
def IsTranslationInvariant (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop := ∀ v : RealPlane, ∀ x ∈ injectivePointTuples (q + 1), distinctHarmonic S θ₀ ψ k (translateTuple x v) = distinctHarmonic S θ₀ ψ k x
def IsRotationCovariant (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) (k : ℤ) : Prop := ∀ x ∈ injectivePointTuples (q + 1), ∀ s : ℝ, distinctHarmonic S θ₀ ψ k (mapPoints (rotate s) x) = Complex.exp (4 * I * (k : ℂ) * (s : ℂ)) * distinctHarmonic S θ₀ ψ k x
def ExpansionOnOrdered (S : PhaseFamily) (θ₀ : openingAngles) (ψ : Fin (q + 1) → realLabels) : Prop := ∀ y ∈ orderedRealTuples q, ∀ s : ℝ, unionKernel S ψ (imagBoostTuple s (embedPlaneTuple y)) = ∑ h ∈ MaxFrequencyFacts.symmIcc (maxFrequency S θ₀ (q + 1)), distinctHarmonic S θ₀ ψ h y * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def MaxHarmonicNonvanishing (S : PhaseFamily) (θ₀ : openingAngles) (q : ℕ) : Prop := 1 ≤ maxFrequency S θ₀ (q + 1) → ∃ ψ : Fin (q + 1) → realLabels, ∃ x ∈ injectivePointTuples (q + 1), distinctHarmonic S θ₀ ψ (-(maxFrequency S θ₀ (q + 1) : ℤ)) x ≠ 0
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (D : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ (k : ℤ) (ψ : Fin (q + 1) → realLabels), ExpansionOnOrdered S D.angle ψ ∧ IsAnalyticOnConnectedOpen S D.angle ψ k ∧ IsLabelInvariant S D.angle ψ k ∧ IsTranslationInvariant S D.angle ψ k ∧ IsRotationCovariant S D.angle ψ k ∧ MaxHarmonicNonvanishing S D.angle q
end DistinctHarmonics  end EuclideanFunctionals  open ForwardTube  namespace RealPlane  variable {n n' : ℕ}
def LabelledPoints.labelVec (c : LabelledPoints n) : Fin n → realLabels := fun i => ⟨c.labels i, c.labels_mem i⟩
def LabelledPoints.IsInjectiveIn (A : Set RealPlane) (c : LabelledPoints n) : Prop := c.points ∈ injectiveTuplesIn A n
def mapAppend (a : RealPlane → RealPlane) (x : Fin n → RealPlane) (y : Fin n' → RealPlane) : Fin (n + n') → RealPlane := Fin.append (mapPoints a x) y
theorem reflectFirst_involutive (x : RealPlane) : reflectFirst (reflectFirst x) = x := by ext i; fin_cases i <;> simp [reflectFirst]
theorem reflectFirst_mem_left {x : RealPlane} (hx : x ∈ openRightHalf) : reflectFirst x ∈ openLeftHalf := by simpa [openLeftHalf, reflectFirst, openRightHalf] using hx
theorem mapAppend_reflectFirst_injective {x : Fin n → RealPlane} {y : Fin n' → RealPlane} (hx : x ∈ injectiveTuplesIn openRightHalf n) (hy : y ∈ injectiveTuplesIn openRightHalf n') : mapAppend reflectFirst x y ∈ injectivePointTuples (n + n') := by refine Fin.append_injective_iff.2 ⟨(Function.LeftInverse.injective reflectFirst_involutive).comp hx.1, hy.1, @fun i j e => ?_⟩; have h : reflectFirst (x i) 0 < 0 := reflectFirst_mem_left (hx.2 i); rw [show reflectFirst (x i) = y j from e] at h; exact (lt_asymm h (hy.2 j))
end RealPlane  namespace EuclideanFunctionals
def vacuumHarmonic (h : ℤ) : ℂ := if h = 0 then 1 else 0
def pointHarmonic (S : PhaseFamily) (θ : openingAngles) (h : ℤ) : (n : ℕ) → (Fin n → realLabels) → (Fin n → RealPlane) → ℂ
  | 0, _, _ => vacuumHarmonic h
  | 1, _, _ => 0
  | _ + 2, φ, y => distinctHarmonic S θ φ h y
def harmonicSum (S : PhaseFamily) (φ₀ : openingAngles) (s : ℝ) (N : ℕ) (φ : Fin N → realLabels) (y : Fin N → RealPlane) : ℂ := ∑ h ∈ Finset.Icc (-(maxFrequency S φ₀ N : ℤ)) (maxFrequency S φ₀ N : ℤ), pointHarmonic S φ₀ h N φ y * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))
def harmonicGramKernel (S : PhaseFamily) (φ₀ : openingAngles) (s : ℝ) {n n' : ℕ} (x : LabelledPoints n) (y : LabelledPoints n') : ℂ := harmonicSum S φ₀ s (n + n') (Fin.append x.labelVec y.labelVec) (mapAppend RealPlane.reflectFirst x.points y.points)
namespace TopCoeffLinePositivity
abbrev InjectiveConfigs (A : Set RealPlane) (k : ℕ) : Type := {c : LabelledPoints k // c.IsInjectiveIn A}
open Filter Topology
/-- Only a pair of Gram vectors is needed, including in the limit. -/ def GramBound (a b c : ℂ) : Prop := 0 ≤ a ∧ ‖b‖ ^ 2 ≤ ‖a * c‖
theorem GramBound.of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) : GramBound ⟪x,x⟫_ℂ ⟪x,y⟫_ℂ ⟪y,y⟫_ℂ := by rw [GramBound, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; exact ⟨(by exact show 0 ≤ (‖x‖ : ℂ) ^ 2 by rw [← Complex.ofReal_pow]; exact Complex.zero_le_real.mpr (sq_nonneg _)), (by simpa [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2)⟩
theorem GramBound.limit {ι : Type} {l : Filter ι} [l.NeBot] {a b c : ℂ} {f g h : ι → ℂ} (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b)) (hc : Tendsto h l (𝓝 c)) (hlim : ∀ᶠ i in l, GramBound (f i) (g i) (h i)) : GramBound a b c := ⟨ge_of_tendsto ha (hlim.mono fun _ h => h.1), le_of_tendsto_of_tendsto (hb.norm.pow 2) (ha.mul hc).norm (hlim.mono fun _ h => h.2)⟩
def AllPositivity : Prop := ∀ (M : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture M S) (s : ℝ) {k l : ℕ} (x : LabelledPoints k) (y : LabelledPoints l), 1 ≤ k → 1 ≤ l → x.IsInjectiveIn openRightHalf → y.IsInjectiveIn openRightHalf → GramBound (harmonicGramKernel S d.angle s x x) (harmonicGramKernel S d.angle s x y) (harmonicGramKernel S d.angle s y y)
end TopCoeffLinePositivity
theorem MaxFrequencyLaw.holds_of (hConvex : MaxFrequencyConvex.Holds) (hTop : MaxFrequencyFacts.Holds) (hDiv : MaxFrequencyDivisible.Holds) : MaxFrequencyLaw.Holds := fun m S d h₂ n => by
  -- Comparing with the two-point function strictly improves every positive
  -- integral bound on the doubled slopes, since (2k - 1)/(2k) < 1.
  let f := maxFrequency S d.angle; have grow (k : ℕ) (hk : 1 ≤ k) : 2 * f (k + 1) ≤ f (2 * k) := (by simpa only [Nat.add_comm 1 k, Nat.mul_one, h₂, Nat.zero_add] using hConvex m S d 1 k le_rfl hk); have vanish (B : ℕ) (hB : ∀ k ≥ 1, 2 * f (2 * k) ≤ k * B) : f n = 0 := by
    induction B with
    | zero =>
      obtain _ | _ | k := n
      · { rfl }; · { rfl }
      have := grow (k + 1) (by omega); have := hB (k + 1) (by omega); omega
    | succ b ih => apply ih; intro k hk; obtain ⟨r, hr⟩ := hDiv m S d k hk; change 2 * f (2 * k) = k * r at hr; have hc := grow (2 * k - 1) (by omega); rw [Nat.sub_add_cancel (by omega)] at hc; have hu := hB (2 * k - 1) (by omega); have hs := Nat.mul_lt_mul_of_pos_right (show 2 * k - 1 < 2 * k by omega) (Nat.succ_pos b); rw [Nat.succ_eq_add_one, Nat.mul_assoc] at hs; exact hr.le.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (show k * r < k * (b + 1) by omega))))
  apply vanish ⌈d.base.expo⌉₊; intro k _; have h := (hTop m S d).1 (2 * k); push_cast at h; exact_mod_cast (show 2 * (f (2 * k) : ℝ) ≤ k * (⌈d.base.expo⌉₊ : ℝ) by unfold f; linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil d.base.expo) (Nat.cast_nonneg k)])
def gramLabelOrder {n n' : ℕ} (φ : Fin n → realLabels) (φ' : Fin n' → realLabels) : Fin (n + n') → realLabels := Fin.append (fun i => φ (Fin.rev i)) φ'
def gramKernelOfPoints (S : PhaseFamily) {n n' : ℕ} (x : Fin n → ℂ × ℂ) (φ : Fin n → realLabels) (y : Fin n' → ℂ × ℂ) (φ' : Fin n' → realLabels) : ℂ := if h : 2 ≤ n + n' then
    planeKernel S (q := n + n' - 1) (fun k => gramLabelOrder φ φ' (Fin.cast (by omega) k)) (gramKernelArgs x y)
  else if n + n' = 0 then 1 else 0
namespace PlaneDataWithAperture  variable {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S)
def mollifierVector {n : ℕ} (ε : ℝ) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+) (ψ : Fin n → realLabels) (x : Fin n → ℂ × ℂ) : d.base.sigma.space := d.base.sigma.productVec ε (fun _ => ofRealFun (ρ j)) (fun i => (ψ i : RealPlane → ℝ)) x
def mollifierGramValue {n n' : ℕ} (ε : ℝ) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+) (ψ : Fin n → realLabels) (ψ' : Fin n' → realLabels) (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) : ℂ := if h : 2 ≤ n + n' then
    d.mollifiedKernel (q := n + n' - 1) ε ρ (fun k => (gramLabelOrder ψ ψ' (Fin.cast (by omega) k) : RealPlane → ℝ)) j (gramKernelArgs x y)
  else if n + n' = 0 then 1 else 0
end PlaneDataWithAperture
def MollifierInnerAtRealPoints.Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier ε ρ → ∀ (j : ℕ+) (n n' : ℕ), 2 ≤ n + n' → ∀ (ψ : Fin n → realLabels) (ψ' : Fin n' → realLabels), ∀ a ∈ orderedTimeTuples n ε, ∀ b ∈ orderedTimeTuples n' ε, ⟪d.mollifierVector ε ρ j ψ (realTuple a), d.mollifierVector ε ρ j ψ' (realTuple b)⟫_ℂ = d.mollifierGramValue ε ρ j ψ ψ' (realTuple a) (realTuple b)
def MollifierInnerAtComplexPoints.Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (η : ℝ), η ∈ Set.Ioc (0 : ℝ) 1 → ∀ δ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier η δ → ∀ (j : ℕ+) (n n' : ℕ), 2 ≤ n + n' → ∀ (φ : Fin n → realLabels) (φ' : Fin n' → realLabels), ∀ x ∈ shiftedForwardTube n η, ∀ y ∈ shiftedForwardTube n' η, ⟪d.mollifierVector η δ j φ x, d.mollifierVector η δ j φ' y⟫_ℂ = d.mollifierGramValue η δ j φ φ' x y
open Filter Topology  namespace GramKernelPositivity
theorem eventually_sub_timeTranslate_mem_forwardTube {w : ℂ × ℂ} (hw : w ∈ forwardTube) (r : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w - timeTranslate (ε / r) ∈ forwardTube := by
  have hlim : Tendsto (fun ε : ℝ => ε / r) (𝓝[>] 0) (𝓝 0) := by simpa using ((continuous_id.div_const r).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [hlim.eventually (Iio_mem_nhds hw.1), hlim.eventually (Iio_mem_nhds hw.2)]
    with ε hp hm
  exact (ShiftedTubeCoords.sub_timeTranslate_mem_forwardTube_iff _ _).mpr ⟨hp, hm⟩
theorem eventually_mem_shiftedForwardTube {n : ℕ} {z : Fin n → ℂ × ℂ} (hz : z ∈ successiveDomain n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ shiftedForwardTube n ε := by
  have hfirst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : 0 < n, z ⟨0, h⟩ - timeTranslate (ε / 4) ∈ forwardTube := by exact eventually_all.2 fun h => eventually_sub_timeTranslate_mem_forwardTube (hz.1 h) 4
  filter_upwards [hfirst, (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n, z ⟨(i : ℕ) + 1, h⟩ - z ⟨i, i.2⟩ - timeTranslate (ε / 2) ∈ forwardTube by exact eventually_all.2 fun i => eventually_all.2 fun h => eventually_sub_timeTranslate_mem_forwardTube (hz.2 i h) 2)] with ε ha hb using ⟨ha, fun i h => hb ⟨i, by omega⟩ h⟩
theorem tendsto_mollifierGramValue (hKer : PlaneKernelProps.Holds) (hShift : ForwardTube.GramArgsInShiftedTubes.Holds) {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {ρ : ℕ+ → RealPlane → ℝ} (hρ : d.IsRadialMollifier ε ρ) {n n' : ℕ} (α : Fin n → realLabels) (α' : Fin n' → realLabels) {z : Fin n → ℂ × ℂ} {w : Fin n' → ℂ × ℂ} (hz : z ∈ shiftedForwardTube n ε) (hw : w ∈ shiftedForwardTube n' ε) (h : 2 ≤ n + n') : Tendsto (fun j => d.mollifierGramValue ε ρ j α α' z w) atTop (𝓝 (gramKernelOfPoints S z α w α')) := by simp only [PlaneDataWithAperture.mollifierGramValue, gramKernelOfPoints, dif_pos h]; exact (hKer m S d (n + n' - 1) (by omega) (fun k => gramLabelOrder α α' (Fin.cast (by omega) k))).tendsto ε hε.1 hε.2 ρ hρ (gramKernelArgs z w) (hShift n n' ε hε.1 hε.2 h z hz w hw)
open TopCoeffLinePositivity in
theorem gramKernel_bound (hMol : RadialMollifiers.ExistAndConvergeC1) (hKer : PlaneKernelProps.Holds) (hShift : GramArgsInShiftedTubes.Holds) (hInner : MollifierInnerAtComplexPoints.Holds) {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S) {n n' : ℕ} (φ : Fin n → realLabels) (ψ : Fin n' → realLabels) {x : Fin n → ℂ × ℂ} {y : Fin n' → ℂ × ℂ} (hx : x ∈ successiveDomain n) (hy : y ∈ successiveDomain n') (hn : 1 ≤ n) (hn' : 1 ≤ n') : GramBound (gramKernelOfPoints S x φ x φ) (gramKernelOfPoints S x φ y ψ) (gramKernelOfPoints S y ψ y ψ) := by obtain ⟨ε,he,hx',hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and ((eventually_mem_shiftedForwardTube hx).and (eventually_mem_shiftedForwardTube hy))).exists; have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨he.1, he.2.le⟩; obtain ⟨ρ,hρ⟩ := (hMol m S d ε hε).1; refine GramBound.limit (tendsto_mollifierGramValue hKer hShift d hε hρ φ φ hx' hx' (by omega)) (tendsto_mollifierGramValue hKer hShift d hε hρ φ ψ hx' hy' (by omega)) (tendsto_mollifierGramValue hKer hShift d hε hρ ψ ψ hy' hy' (by omega)) (Eventually.of_forall fun j => ?_); have h := hInner m S d ε hε ρ hρ j; rw [← h n n (by omega) φ φ _ hx' _ hx', ← h n n' (by omega) φ ψ _ hx' _ hy', ← h n' n' (by omega) ψ ψ _ hy' _ hy']; exact GramBound.of_inner _ _
end GramKernelPositivity  namespace MaxFrequencyFacts  open Complex (I)  open PencilHarmonics
theorem holds_of_pencilHarmonics (h : PencilHarmonics.Holds) : Holds := by
  intro m S d; have hpos := d.base.expo_pos; have bound {q k : ℕ} (hq : 1 ≤ q) (hk : k ∈ harmonicFrequencies S d.angle q) : (k : ℝ) ≤ harmonicBound d q := by rcases hk with hk | ⟨ν, rfl, y, hy, φ, hne⟩; · { rw [(hk : k = 0), Nat.cast_zero]; unfold harmonicBound; positivity }; · { rw [Nat.cast_natAbs, Int.cast_abs]; exact le_of_not_gt fun hgt => hne ((h m S d q hq y hy φ).1 ν hgt) }
  have greatest {q : ℕ} (hq : 1 ≤ q) : IsGreatest (harmonicFrequencies S d.angle q) (maxFrequency S d.angle (q + 1)) := (by have hb : BddAbove (harmonicFrequencies S d.angle q) := ⟨⌈harmonicBound d q⌉₊, fun _ hk => Nat.cast_le (α := ℝ).mp ((bound hq hk).trans (Nat.le_ceil _))⟩; rw [maxFrequency, if_pos hq]; exact ⟨Nat.sSup_mem ⟨0, Or.inl rfl⟩ hb, fun _ hk => le_csSup hb hk⟩); refine ⟨fun n => ?_, @fun q hq y hy φ s => ?_, @fun q hq hn => ?_⟩
  · match n with
    | 0 => simp [maxFrequency]
    | 1 => simp [maxFrequency] <;> positivity
    | q + 2 => exact bound (q := q+1) (by omega) (greatest (q := q+1) (by omega)).1
  · have hF (ν : ℤ) (hν : ν ∉ symmIcc (maxFrequency S d.angle (q + 1))) : angleHarmonic S d.angle y φ ν = 0 := (by by_contra hne; have := (greatest hq).2 (Or.inr ⟨ν, rfl, y, hy, φ, hne⟩); simp only [symmIcc, Finset.mem_Icc, not_and_or, not_le] at hν; omega); rw [(h m S d q hq y hy φ).2.1 _ hF]; exact Finset.sum_congr rfl fun ν _ => by congr 2; linear_combination (4 * (ν : ℂ) * (s : ℂ)) * Complex.I_mul_I
  · rcases (greatest hq).1 with h0 | ⟨ν, hν, y, hy, φ, hne⟩
    · have hzero : maxFrequency S d.angle (q + 1) = 0 := h0; omega
    refine ⟨y, hy, φ, ?_⟩; rcases Int.natAbs_eq ν with hpos | hneg
    · { rw [show -(maxFrequency S d.angle (q + 1) : ℤ) = -ν by omega, (h m S d q hq y hy φ).2.2 ν]; exact (map_ne_zero _).mpr hne }; · { rwa [show -(maxFrequency S d.angle (q + 1) : ℤ) = ν by omega] }
end MaxFrequencyFacts  end EuclideanFunctionals  end YangMills.Construction  end  namespace YangMills.Construction.ForwardTube.RotationRules  open Complex (I)  open YangMills.Construction.RealPlane YangMills.Construction.EuclideanFunctionals.TubeSemigroup
theorem complexBoost_ofReal_embedPlane (t : ℝ) (x : RealPlane) : complexBoost (t : ℂ) (embedPlane x) = embedPlane (RealPlane.rotate t x) := Eq.trans (complexBoost_eq _ _) (by simp [embedPlane, RealPlane.rotate])
theorem mem_forwardTube_iff_abs (v : ℂ × ℂ) : v ∈ forwardTube ↔ v.1.re > |v.2.im| := by rw [mem_forwardTube_iff, gt_iff_lt, abs_lt]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
theorem differences_boost {q : ℕ} (α : ℂ) (z : Fin (q + 1) → ℂ × ℂ) : complexDifferences (complexBoostTuple α z) = complexBoostTuple α (complexDifferences z) := funext fun i => ((isLinearMap_complexBoost α).map_sub (z i.succ) (z i.castSucc)).symm
theorem complexBoost_comm (z z' : ℂ) (v : ℂ × ℂ) : complexBoost z (complexBoost z' v) = complexBoost z' (complexBoost z v) := by rw [complexBoost_complexBoost, complexBoost_complexBoost, add_comm]
theorem complexBoost_neg_right (z : ℂ) (v : ℂ × ℂ) : complexBoost z (complexBoost (-z) v) = v := by rw [complexBoost_complexBoost, add_neg_cancel, complexBoost_zero]
theorem rotatedForwardTube_eq_preimage (θ : rightAngleMultiples) : rotatedForwardTube θ = complexBoost ((-(θ : ℝ) : ℝ) : ℂ) ⁻¹' forwardTube := by ext w; rw [Set.mem_preimage, Complex.ofReal_neg]; exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [complexBoost_comm, complexBoost_neg_right], fun h => ⟨_, h, complexBoost_neg_right _ _⟩⟩
theorem embedPlane_mem_of_openRightHalf (x : RealPlane) (hx : x ∈ openRightHalf) : embedPlane x ∈ forwardTube := (GramKernelArgs.embedPlane_mem_iff _).2 hx
theorem embedPlane_mem_rotatedForwardTube_iff (θ : rightAngleMultiples) (y : RealPlane) : embedPlane y ∈ rotatedForwardTube θ ↔ inner ℝ (rotatedDirection θ) y > 0 := by rw [rotatedForwardTube_eq_preimage, Set.mem_preimage, complexBoost_ofReal_embedPlane, GramKernelArgs.embedPlane_mem_iff, inner_eq_coord_sum]; simp [RealPlane.rotate, rotatedDirection, rotatedUnitVector_eq_cos_sin, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; constructor <;> intro h <;> linarith
theorem coneSector_subset_openRightHalf (φ : RealPlane.openingAngles) : RealPlane.coneSector φ ⊆ RealPlane.openRightHalf := by
  rintro v ⟨hv, harg⟩
  have hne : lightConePlus (embedPlane v) ≠ 0 := fun h => by apply hv; ext i; fin_cases i; · { simpa [lightConePlus, embedPlane] using congrArg Complex.re h }; · { simpa [lightConePlus, embedPlane] using congrArg Complex.im h }
  have hφ : (φ : ℝ) < Real.pi / 2 := (by linarith [φ.2.2, Real.pi_pos]); exact show 0 < v 0 by simpa [lightConePlus, embedPlane] using (Complex.abs_arg_lt_pi_div_two_iff.1 (harg.trans hφ)).resolve_right hne
theorem isOpen_coneSector (φ : RealPlane.openingAngles) : IsOpen (RealPlane.coneSector φ) := isOpen_iff_mem_nhds.2 fun v hv => by have hp : 0 < v 0 := coneSector_subset_openRightHalf φ hv; have hsl : lightConePlus (embedPlane v) ∈ Complex.slitPlane := Or.inl (by simpa [lightConePlus, embedPlane] using hp); have hc : Continuous fun x => lightConePlus (embedPlane x) := (by unfold lightConePlus embedPlane; fun_prop); have ha := ((Complex.continuousAt_arg hsl).comp (f := fun x => lightConePlus (embedPlane x)) hc.continuousAt).abs; exact Filter.inter_mem (isOpen_ne.mem_nhds hv.1) (ha.eventually (gt_mem_nhds hv.2))
theorem isOpen_pencilSet (φ : RealPlane.openingAngles) (n : ℕ) : IsOpen (RealPlane.pencilSet φ n) := by refine (show RealPlane.pencilSet φ n = ⋂ i, (fun y => RealPlane.successiveDifferences y i) ⁻¹' RealPlane.coneSector φ by ext y; simp [RealPlane.pencilSet]).symm ▸ isOpen_iInter_of_finite fun i => (isOpen_coneSector φ).preimage ?_; exact (continuous_apply _).sub (continuous_apply _)
theorem vecRe_complexBoost_ofReal (t : ℝ) (w : ℂ × ℂ) : vecRe (complexBoost (t : ℂ) w) = RealPlane.rotate t (vecRe w) := by rw [complexBoost_eq]; ext i; fin_cases i <;> simp [vecRe, RealPlane.rotate, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem reflectFirst_linear : IsLinearMap ℝ RealPlane.reflectFirst := by refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> ext i <;> fin_cases i <;> simp [reflectFirst] <;> ring
theorem rotatedForwardTube_properties (υ : rightAngleMultiples) : IsOpen (rotatedForwardTube υ) ∧ Convex ℝ (rotatedForwardTube υ) ∧ (∀ (s : ℝ), ∀ v ∈ rotatedForwardTube υ, imagBoost s v ∈ rotatedForwardTube υ) ∧ ∀ v ∈ rotatedForwardTube υ, embedPlane (vecRe v) ∈ rotatedForwardTube υ := by
  obtain ⟨hopen, hconv⟩ := forwardTube_open_convex; refine ⟨(by rw [rotatedForwardTube_eq_preimage]; exact hopen.preimage ((isLinearMap_complexBoost ((-(υ : ℝ) : ℝ) : ℂ)).mk' _).continuous_of_finiteDimensional), (hconv.is_linear_image (f := complexBoost ((υ : ℝ) : ℂ)) (((isLinearMap_complexBoost ((υ : ℝ) : ℂ)).mk' _).restrictScalars ℝ).isLinear), (by rintro s w ⟨v, hv, rfl⟩; exact ⟨imagBoost s v, imagBoost_mem_forwardTube s hv, complexBoost_comm _ _ _⟩), ?_⟩
  · rintro w ⟨v, hv, rfl⟩; refine ⟨embedPlane (vecRe v), embedPlane_mem_of_openRightHalf _ ?_, ?_⟩
    · { simpa [RealPlane.openRightHalf, vecRe] using (show 0 < v.1.re from lt_of_le_of_lt (abs_nonneg _) ((mem_forwardTube_iff_abs v).1 hv)) }; · { rw [complexBoost_ofReal_embedPlane, vecRe_complexBoost_ofReal] }
theorem unitSteps_mem_pencilSet (φ₀ : RealPlane.openingAngles) (q : ℕ) : (fun l : Fin (q + 1) => (((l : ℕ) : ℝ) + 1) • unitX) ∈ pencilSet φ₀ (q + 1) := by have hfirst : unitX ∈ coneSector φ₀ := ⟨fun h => (by simpa [unitX] using congrArg (fun x : RealPlane => x 0) h), by simpa [lightConePlus, embedPlane, unitX] using φ₀.2.1⟩; intro i; exact (show successiveDifferences (fun l : Fin (q + 1) => (((l : ℕ) : ℝ) + 1) • unitX) i = unitX by simp [successiveDifferences, ← sub_smul]).symm ▸ hfirst
variable {q : ℕ}
theorem embedPlaneTuple_mem_orderedTube_iff (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) (y : Fin (q + 1) → RealPlane) : embedPlaneTuple y ∈ orderedTube υ ς ↔ ∀ i : Fin q, inner ℝ (rotatedDirection υ) (y (ς i.castSucc)) < inner ℝ (rotatedDirection υ) (y (ς i.succ)) := forall_congr' fun i => by simp only [embedPlaneTuple, ← GramKernelArgs.embedPlane_sub, embedPlane_mem_rotatedForwardTube_iff, inner_sub_right, gt_iff_lt, sub_pos]
theorem inner_unitX (y : RealPlane) : inner ℝ unitX y = y 0 := Eq.trans (inner_eq_coord_sum _ _) (by simp [unitX])
theorem inner_unitY (y : RealPlane) : inner ℝ unitY y = y 1 := Eq.trans (inner_eq_coord_sum _ _) (by simp [unitY])
theorem embedPlaneTuple_mem_orderedTubeUnion_of_injective (υ : rightAngleMultiples) {y : Fin (q + 1) → RealPlane} (h : Function.Injective fun i => inner ℝ (rotatedDirection υ) (y i)) : embedPlaneTuple y ∈ orderedTubeUnion q := by let f : Fin (q + 1) → ℝ := fun i => inner ℝ (rotatedDirection υ) (y i); have hstrict : StrictMono (f ∘ Tuple.sort f) := (show Monotone (f ∘ Tuple.sort f) from Tuple.monotone_sort f).strictMono_of_injective (h.comp (Tuple.sort f).injective); exact Set.mem_iUnion₂.mpr ⟨υ, Tuple.sort f, (embedPlaneTuple_mem_orderedTube_iff υ _ y).2 fun i => hstrict (Fin.castSucc_lt_succ (i := i))⟩
theorem mem_orderedRealTuples_of_injective {y : Fin (q + 1) → RealPlane} (h : Function.Injective (fun i => y i 0) ∨ Function.Injective (fun i => y i 1)) : y ∈ orderedRealTuples q := by rcases h with h | h; · { exact embedPlaneTuple_mem_orderedTubeUnion_of_injective rightAngleZero (by simpa only [rotatedDirection_rightAngleZero, inner_unitX] using h) }; · { exact embedPlaneTuple_mem_orderedTubeUnion_of_injective rightAngle (by simpa only [rotatedDirection_rightAngle, inner_unitY] using h) }
open YangMills.Construction.EuclideanFunctionals  variable {m : SharpScale} {S : PhaseFamily}
theorem boosted_kernel (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) (hq : 1 ≤ q) (φ : Fin (q + 1) → realLabels) (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) (z : Fin (q + 1) → ℂ × ℂ) (v : Fin q → ℂ × ℂ) (hd : v = complexBoostTuple ((-(υ : ℝ) : ℝ) : ℂ) (complexDifferences (permuteTuple ς z))) (hv : ∀ i, v i ∈ forwardTube) : z ∈ orderedTube υ ς ∧ ∀ s : ℝ, unionKernel S φ (imagBoostTuple s z) = planeKernel S (permuteTuple ς φ) (complexBoostTuple (I * (s : ℂ)) v) := by
  have hz : z ∈ orderedTube υ ς := fun i => by rw [rotatedForwardTube_eq_preimage]; rw [hd] at hv; exact hv i
  obtain ⟨hcone, -, hone, -⟩ := hO m S d q hq φ υ ς; refine ⟨hz, fun s => ?_⟩; rw [hone.1 υ ς _ ((hcone.2.2 z hz).2.1 s)]; change planeKernel S (permuteTuple ς φ) (unrotate υ (complexDifferences (complexBoostTuple (I * (s : ℂ)) (permuteTuple ς z)))) = _; rw [differences_boost, hd]; apply congrArg (planeKernel S (permuteTuple ς φ)); exact funext fun i => complexBoost_comm _ _ (complexDifferences (permuteTuple ς z) i)
theorem boosted_plane_kernel (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) (hq : 1 ≤ q) (φ : Fin (q + 1) → realLabels) (y : Fin (q + 1) → RealPlane) (hy : ∀ i, planeTupleDiffs y i ∈ forwardTube) : embedPlaneTuple y ∈ orderedTube rightAngleZero 1 ∧ ∀ s : ℝ, unionKernel S φ (imagBoostTuple s (embedPlaneTuple y)) = planeKernel S φ (complexBoostTuple (I * (s : ℂ)) (planeTupleDiffs y)) := boosted_kernel hO d hq φ rightAngleZero 1 (embedPlaneTuple y) (planeTupleDiffs y) (by
  change planeTupleDiffs y = complexBoostTuple ((-(0 : ℝ) : ℝ) : ℂ) (complexDifferences (embedPlaneTuple y))
  rw [complexDifferences_embedPlaneTuple, neg_zero, Complex.ofReal_zero]
  exact funext fun i => (complexBoost_zero _).symm) hy
