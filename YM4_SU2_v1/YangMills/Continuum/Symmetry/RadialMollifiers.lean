import YangMills.Continuum.Symmetry.ApertureTimeGapsAndComplexAnalysisInThePlane
import YangMills.Continuum.Symmetry.DiscsMotionsAndComplexPositionsOfThePlane
import YangMills.Foundations.Analysis.EuclideanNormsConesAndSummableFamilies
import YangMills.Foundations.Analysis.HaarDilation
import YangMills.Foundations.Analysis.ConvolutionBounds
noncomputable section
open scoped ContDiff

namespace YangMills.Construction
open RealPlane MeasureTheory
namespace ForwardTube
def realTuplesTimeAbove (p : ℕ) (η : ℝ) : Set (Fin p → RealPlane) := {v | ∀ i, η < v i 0}
def ProfilesWithGap {n : ℕ} (δ : ℝ) (g : Fin n → RealPlane → ℂ) : Prop := (∀ i, g i ≠ 0) ∧
    ∀ y : Fin n → RealPlane, (∀ i, y i ∈ tsupport (g i)) → successiveDifferences y ∈ realTuplesTimeAbove (n-1) δ
def complexifyProfiles {n : ℕ} (b : Fin n → RealPlane → ℝ) : Fin n → RealPlane → ℂ := fun i y => (b i y : ℂ)
theorem exists_tuple_in_supports {F : Type} [Zero F] {n : ℕ} {α : Fin n → RealPlane → F}
    (hnon : ∀ i, (tsupport (α i)).Nonempty) {a b : Fin n} (hab : a ≠ b) {x x' : RealPlane} (hx : x ∈ tsupport (α a))
    (hx' : x' ∈ tsupport (α b)) : ∃ y : Fin n → RealPlane, (∀ i, y i ∈ tsupport (α i)) ∧ y a = x ∧ y b = x' := by
  choose c hc using hnon
  refine ⟨Function.update (Function.update c a x) b x', fun i => ?_, ?_, by simp⟩
  · rcases (open Classical in Decidable.em (i = b)) with rfl | h1
    · simpa using hx'
    · rcases (open Classical in Decidable.em (i = a)) with rfl | h2
      · simpa [Function.update_of_ne h1] using hx
      · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hc i
  · simp [Function.update_of_ne hab]
theorem tsupport_nonempty_of_ne_zero {F : Type} [Zero F] {α : RealPlane → F} (h : α ≠ 0) : (tsupport α).Nonempty :=
  match Function.ne_iff.1 h with | ⟨x, hx⟩ => ⟨x, subset_tsupport _ hx⟩
def vecRe (w : ℂ × ℂ) : RealPlane := !₂[w.1.re, w.2.re]
theorem vecRe_embedPlane (x : RealPlane) : vecRe (embedPlane x) = x := by
  ext k
  fin_cases k <;> simp [vecRe, embedPlane]
def embedPlaneTuple {q : ℕ} (x : Fin q → RealPlane) : Fin q → ℂ × ℂ := fun k => embedPlane (x k)
def tupleRe {q : ℕ} (z : Fin q → ℂ × ℂ) : Fin q → RealPlane := fun k => vecRe (z k)
def embedPlaneTupleCLM (q : ℕ) : (Fin q → RealPlane) →L[ℝ] (Fin q → ℂ × ℂ) := LinearMap.toContinuousLinearMap
    { toFun := embedPlaneTuple
      map_add' := fun a b => by ext i <;> simp [embedPlaneTuple, embedPlane]
      map_smul' := fun a b => by ext i <;> simp [embedPlaneTuple, embedPlane, Complex.real_smul] }
end ForwardTube
namespace RealPlane
def injectiveTuplesIn (S : Set RealPlane) (n : ℕ) : Set (Fin n → RealPlane) :=
  {x | x ∈ injectivePointTuples n ∧ ∀ k, x k ∈ S}
def openLeftHalf : Set RealPlane := {x | x 0 < 0}
def ofRealFun (δ : RealPlane → ℝ) : RealPlane → ℂ := fun y => (δ y : ℂ)
def convolve (b δ : RealPlane → ℂ) (y' : RealPlane) : ℂ := ∫ y, b y * δ (y' - y)
end RealPlane
namespace EuclideanFunctionals.PlaneDataWithAperture
variable {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
structure IsRadialMollifier (η : ℝ) (δ : ℕ+ → RealPlane → ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (δ j)
  nonneg : ∀ j y, 0 ≤ δ j y
  hasCompactSupport : ∀ j, HasCompactSupport (δ j)
  tsupport_subset : ∀ j, tsupport (δ j) ⊆ openDiscAt 0 (d.base.frac * η / ((j : ℕ) : ℝ))
  norm_eq : ∀ j y y', ‖y‖ = ‖y'‖ → δ j y = δ j y'
  integral_eq_one : ∀ j, ∫ y, δ j y = 1
variable {d}
theorem IsRadialMollifier.profile_norm {η : ℝ} {δ : ℕ+ → RealPlane → ℝ}
    (h : d.IsRadialMollifier η δ) (j : ℕ+) : profileL1Norm (ofRealFun (δ j)) = 1 := by
  simp only [profileL1Norm, ofRealFun, Complex.norm_real, Real.norm_eq_abs,
    fun y => abs_of_nonneg (h.nonneg j y), h.integral_eq_one j]

theorem IsRadialMollifier.ofRealFun_mem {η : ℝ} {δ : ℕ+ → RealPlane → ℝ} (h : d.IsRadialMollifier η δ) (hη : 0 < η)
    (j : ℕ+) : ofRealFun (δ j) ∈ complexProfiles ∧ tsupport (ofRealFun (δ j)) ⊆ openDiscAt 0 (d.base.frac * η) := by
  have htsupport : tsupport (ofRealFun (δ j)) = tsupport (δ j) := by simp [tsupport, ofRealFun, Function.support]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((h.contDiff j).of_le (by exact_mod_cast le_top))
  · simpa only [HasCompactSupport, htsupport] using h.hasCompactSupport j
  · rw [htsupport]; intro y hy; have hc : 0 < d.base.frac := d.base.frac_mem.1
    have hj : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.one_le_cast.mpr j.pos
    exact (show ‖y - 0‖ < _ from h.tsupport_subset j hy).trans_le (div_le_self (mul_pos hc hη).le hj)
variable (d)
def mollifiedKernel {q : ℕ} (η : ℝ) (δ : ℕ+ → RealPlane → ℝ) (φ : Fin (q + 1) → RealPlane → ℝ)
    (j : ℕ+) (v : Fin q → ℂ × ℂ) : ℂ := d.base.sigma.productKernel η (fun _ => ofRealFun (δ j)) φ v
end EuclideanFunctionals.PlaneDataWithAperture
end YangMills.Construction

namespace YangMills.Construction
open RealPlane
open scoped Pointwise
namespace EuclideanFunctionals.RadialMollifiers
def ExistAndConvergeC1 : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (η : ℝ),
    η ∈ Set.Ioc (0 : ℝ) 1 → (∃ δ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier η δ) ∧
    ∀ δ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier η δ → ∀ b ∈ complexProfiles, ∀ φ ∈ realLabels,
        (∀ j : ℕ+, convolve b (ofRealFun (δ j)) ∈ complexProfiles ∧
          tsupport (convolve b (ofRealFun (δ j))) ⊆ tsupport b + closedDiscAt 0 (d.base.frac * η)) ∧
        TendstoC1
          (fun k : ℕ => RealPlane.productFunction (convolve b (ofRealFun (δ k.succPNat))) φ)
          (RealPlane.productFunction b φ)
end EuclideanFunctionals.RadialMollifiers
end YangMills.Construction

noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.PlateSmearing
open RealPlane ForwardTube
variable {m : SharpScale} {S : ConnFamily}
def mollifiedProfile (f : RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (k : ℕ+) : RealPlane → ℂ :=
  RealPlane.convolve f (RealPlane.ofRealFun (ρ k))
def mollifiedProducts {n : ℕ} (f : Fin n → RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (ψ : Fin n → RealPlane → ℝ)
    (k : ℕ+) (i : Fin n) : R4 → ℂ := RealPlane.productFunction (mollifiedProfile (f i) ρ k) (ψ i)
def complexDifferences {q : ℕ} (x : Fin (q + 1) → RealPlane) : Fin q → ℂ × ℂ :=
  fun i => ForwardTube.embedPlane (RealPlane.successiveDifferences x i)
def IsSeparatedEnvelope {n : ℕ} (K : Fin n → Set R4) (f : Fin n → RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ)
    (ψ : Fin n → RealPlane → ℝ) : Prop := (∀ i, IsCompact (K i)) ∧ (Pairwise fun k l => Disjoint (K k) (K l)) ∧
    ∀ i, supp (RealPlane.productFunction (f i) (ψ i)) ⊆ K i ∧ ∀ k, supp (mollifiedProducts f ρ ψ k i) ⊆ K i
def MollifiedIdentityAt {q : ℕ} (D : PlaneDataWithAperture m S) (ε : ℝ) (f : Fin (q + 1) → RealPlane → ℂ)
    (ρ : ℕ+ → RealPlane → ℝ) (ψ : Fin (q + 1) → RealPlane → ℝ) (k : ℕ+) : Prop := (∀ i, mollifiedProfile
    (f i) ρ k ∈ RealPlane.complexProfiles) ∧ centeredFnFree S (complexTuple (mollifiedProducts f ρ ψ k)) =
    RealPlane.profileIntegral f fun x => D.mollifiedKernel ε ρ ψ k (complexDifferences x)
def PlateSmearingStatement : Prop := ∀ (m : SharpScale) (S : ConnFamily) (D : PlaneDataWithAperture m S)
    (q : ℕ), 1 ≤ q → ∀ ψ : Fin (q + 1) → RealPlane → ℝ, (∀ i, ψ i ∈ RealPlane.realLabels) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, D.IsRadialMollifier ε ρ →
    ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ RealPlane.complexProfiles) → ProfilesWithGap ε f →
    (∃ K : Fin (q + 1) → Set R4, IsSeparatedEnvelope K f ρ ψ) ∧ ∀ k : ℕ+, MollifiedIdentityAt D ε f ρ ψ k
end YangMills.Construction.EuclideanFunctionals.PlateSmearing
end

namespace YangMills.Construction.EuclideanFunctionals.RadialMollifiers
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ContDiff Convolution
open RealPlane
theorem convolve_ofRealFun_eq (b : RealPlane → ℂ) (δ : RealPlane → ℝ) :
    convolve b (ofRealFun δ) = δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b := funext fun y' => by
  rw [convolution_lsmul_swap]; simp [convolve, ofRealFun, Complex.real_smul, mul_comm]
private noncomputable def projectPair (i j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] RealPlane := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x i, x j]
      map_add' := fun x y => by
        ext k
        fin_cases k <;> simp
      map_smul' := fun c x => by
        ext k
        fin_cases k <;> simp }
noncomputable def planeComponentCLM := projectPair 3 0
noncomputable def orthogonalComponentCLM := projectPair 1 2
theorem planeComponentCLM_apply (x : Fin 4 → ℝ) : planeComponentCLM x = planeComponent x := rfl
theorem orthogonalComponentCLM_apply (x : Fin 4 → ℝ) : orthogonalComponentCLM x = orthogonalComponent x := rfl
theorem fderiv_productFunction_apply {α : RealPlane → ℂ} {φ : RealPlane → ℝ} (hα : Differentiable ℝ α)
    (hφ : Differentiable ℝ φ) (x v : Fin 4 → ℝ) : fderiv ℝ (productFunction α φ) x v =
    α (planeComponent x) * ((fderiv ℝ φ (orthogonalComponent x) (orthogonalComponentCLM v) : ℝ) : ℂ) +
    fderiv ℝ α (planeComponent x) (planeComponentCLM v) * (φ (orthogonalComponent x) : ℂ) := by
  have h1 := (hα (planeComponentCLM x)).hasFDerivAt.comp x planeComponentCLM.hasFDerivAt
  have h2 := (hφ (orthogonalComponentCLM x)).hasFDerivAt.comp x orthogonalComponentCLM.hasFDerivAt
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp x h2
  simpa [planeComponentCLM_apply, orthogonalComponentCLM_apply, mul_comm] using! DFunLike.congr_fun (h1.mul h3).fderiv v
theorem tendstoC1_productFunction {αs : ℕ → RealPlane → ℂ} {b : RealPlane → ℂ} {φ : RealPlane → ℝ} (hαs : ∀ k,
    Differentiable ℝ (αs k)) (hb : Differentiable ℝ b) (hφ : φ ∈ realLabels) (H0 : TendstoUniformly αs b atTop)
    (H1 : ∀ w, TendstoUniformly (fun k y => fderiv ℝ (αs k) y w) (fun y => fderiv ℝ b y w) atTop) :
    TendstoC1 (fun k => productFunction (αs k) φ) (productFunction b φ) := by
  have hφd : Differentiable ℝ φ := hφ.1.differentiable one_ne_zero
  have timesLabel {F : ℕ → RealPlane → ℂ} {f : RealPlane → ℂ} (h : TendstoUniformly F f atTop) {g : RealPlane → ℝ}
    (hc : Continuous g) (hs : HasCompactSupport g) : TendstoUniformly (fun k x => F k (planeComponent x) *
    (g (orthogonalComponent x) : ℂ)) (fun x => f (planeComponent x) * (g (orthogonalComponent x) : ℂ)) atTop := by
    obtain ⟨C, hC, hbound⟩ := (hs.isCompact_range hc).isBounded.exists_pos_norm_le
    rw [Metric.tendstoUniformly_iff] at h ⊢; intro ε hε
    filter_upwards [h (ε / C) (div_pos hε hC)] with k hk x
    rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_left (hbound _ (Set.mem_range_self _)) (norm_nonneg _)).trans_lt ?_
    apply (lt_div_iff₀ hC).mp; simpa only [dist_eq_norm] using hk (planeComponent x)
  refine ⟨timesLabel H0 hφ.1.continuous hφ.2, fun μ => ?_⟩; let v : Fin 4 → ℝ := Pi.single μ 1
  have h₁ := timesLabel H0 ((hφ.1.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := orthogonalComponentCLM v))) (hφ.2.fderiv_apply (𝕜 := ℝ) (orthogonalComponentCLM v))
  have h₂ := timesLabel (H1 (planeComponentCLM v)) hφ.1.continuous hφ.2
  simpa only [fderiv_productFunction_apply hb hφd, fderiv_productFunction_apply (hαs _) hφd] using! h₁.add h₂

/-- Shrinking kernels approximate both the input and every fixed directional derivative. -/
theorem tendstoUniformly_kernel_C1 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [SFinite μ] [μ.IsAddLeftInvariant] {k : ℕ → G → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hs : ∀ i, Function.support (k i) ⊆ ball 0 (r i))
    (hn : ∀ i y, 0 ≤ k i y) (hm : ∀ i, ∫ y, k i y ∂μ = 1)
    (hk : ∀ i, LocallyIntegrable (k i) μ) {g : G → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    TendstoUniformly (fun i => k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) g atTop ∧
    ∀ v, TendstoUniformly (fun i x => fderiv ℝ (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v)
      (fun x => fderiv ℝ g x v) atTop := by
  refine ⟨ConvolutionBounds.tendstoUniformly_of_shrinking hr hs hn hm
    (hc.uniformContinuous_of_continuous hg.continuous), fun v => ?_⟩
  have hd (i) (x v : G) : fderiv ℝ (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v =
      (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y => fderiv ℝ g y v) x :=
    ConvolutionBounds.fderiv_apply _ (hk i) hg hc x v
  simp only [hd]
  exact ConvolutionBounds.tendstoUniformly_of_shrinking hr hs hn hm
    ((hc.fderiv_apply (𝕜 := ℝ) v).uniformContinuous_of_continuous
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
/-- A radial unit-mass kernel, shared by the two-dimensional mollifiers and
the product approximation for four-dimensional test functions. -/
noncomputable def bumpProfile (r : ℝ) (y : RealPlane) := expNegInvGlue ((r / 2)^2 - ‖y‖ ^ 2)
noncomputable def normalizedBump (r : ℝ) (y : RealPlane) := (∫ u, bumpProfile r u)⁻¹ * bumpProfile r y

theorem bumpProfile_contDiff (r : ℝ) : ContDiff ℝ ∞ (bumpProfile r) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))
theorem bumpProfile_tsupport {r : ℝ} (hr : 0 < r) : tsupport (bumpProfile r) ⊆ closedBall 0 (r / 2) := by
  refine closure_minimal (@fun y hy => ?_) isClosed_closedBall
  by_contra h; have hlt : r / 2 < ‖y‖ := lt_of_not_ge (by simpa using h)
  exact hy (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (half_pos hr).le hlt.le 2)))
theorem bumpProfile_zero {r : ℝ} (hr : 0 < r) : 0 < bumpProfile r 0 :=
  expNegInvGlue.pos_of_pos (by simpa using sq_pos_of_pos (half_pos hr))
theorem bumpProfile_integral_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ u, bumpProfile r u := by
  have hs : HasCompactSupport (bumpProfile r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bumpProfile_tsupport hr)
  exact (bumpProfile_contDiff r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hs (fun _ => expNegInvGlue.nonneg _) (x := 0) (bumpProfile_zero hr).ne'
theorem normalizedBump_contDiff (r : ℝ) : ContDiff ℝ ∞ (normalizedBump r) := contDiff_const.mul (bumpProfile_contDiff r)
theorem normalizedBump_nonneg {r : ℝ} (hr : 0 < r) (y : RealPlane) : 0 ≤ normalizedBump r y :=
  mul_nonneg (inv_nonneg.mpr (bumpProfile_integral_pos hr).le) (expNegInvGlue.nonneg _)
theorem normalizedBump_tsupport_subset {r : ℝ} (hr : 0 < r) : tsupport (normalizedBump r) ⊆ closedBall 0 (r / 2) :=
  (tsupport_mul_subset_right (f := fun _ => (∫ u, bumpProfile r u)⁻¹) (g := bumpProfile r)).trans
    (bumpProfile_tsupport hr)
theorem normalizedBump_integral {r : ℝ} (hr : 0 < r) : ∫ y, normalizedBump r y = 1 := by
  unfold normalizedBump; simpa only [integral_const_mul] using! inv_mul_cancel₀ (bumpProfile_integral_pos hr).ne'

theorem existAndConvergeC1_holds : ExistAndConvergeC1 := fun m S d η hη => by
  have hcη : 0 < d.base.frac * η := mul_pos (d.base.frac_mem.1 : 0 < d.base.frac) hη.1
  have hjpos (j : ℕ+) : (0 : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_pos.2 j.pos
  refine ⟨?_, @fun δ hδ b hb φ hφ => ?_⟩
  · let r (j : ℕ+) := d.base.frac * η / ((j : ℕ) : ℝ); have hr (j) : 0 < r j := div_pos hcη (hjpos j)
    refine ⟨fun j => normalizedBump (r j), fun j => normalizedBump_contDiff _,
      fun j => normalizedBump_nonneg (hr j), fun j =>
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (normalizedBump_tsupport_subset (hr j)),
      fun j => ?_, fun j y y' hyy => by simp [normalizedBump, bumpProfile, hyy],
      fun j => normalizedBump_integral (hr j)⟩
    simpa only [openDiscAt, Metric.ball, dist_eq_norm] using
      (normalizedBump_tsupport_subset (hr j)).trans (closedBall_subset_ball (half_lt_self (hr j)))
  · have hcont (j) : Continuous (δ j) := (hδ.contDiff j).continuous
    have hsupp : ∀ j : ℕ+, Function.support (δ j) ⊆ ball 0 (d.base.frac * η / ((j : ℕ) : ℝ)) := fun j => by
      simpa only [openDiscAt, Metric.ball, dist_eq_norm] using (subset_tsupport _).trans (hδ.tsupport_subset j)
    have hconv (j) : convolve b (ofRealFun (δ j)) =
        δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b := convolve_ofRealFun_eq b _
    have hbig (j : ℕ+) : d.base.frac * η / ((j : ℕ) : ℝ) ≤ d.base.frac * η := div_le_self hcη.le (Nat.one_le_cast.mpr j.pos)
    have hC1 (j) : ContDiff ℝ 1 (δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) :=
      hb.2.contDiff_convolution_right _ (hcont j).locallyIntegrable hb.1
    have hK : IsCompact (tsupport b + closedDiscAt 0 (d.base.frac * η)) := by
      simpa only [closedDiscAt, Metric.closedBall, dist_eq_norm] using
        hb.2.isCompact.add (isCompact_closedBall (0 : RealPlane) (d.base.frac * η))
    have hts (j) : tsupport (δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) ⊆
        tsupport b + closedDiscAt 0 (d.base.frac * η) := by
      refine closure_minimal ?_ hK.isClosed; refine (support_convolution_subset_swap _).trans ?_
      exact Set.add_subset_add (subset_tsupport _) fun y hy =>
        (show ‖y - 0‖ < _ from hδ.tsupport_subset j (subset_tsupport _ hy)).le.trans (hbig j)
    refine ⟨fun j => ?_, ?_⟩
    · rw [hconv j]; exact ⟨⟨hC1 j, hK.of_isClosed_subset (isClosed_tsupport _) (hts j)⟩, hts j⟩
    · have hr : Tendsto (fun k : ℕ => d.base.frac * η / (((k.succPNat : ℕ+) : ℕ) : ℝ))
          atTop (𝓝 0) := by
        have h' := (tendsto_const_div_atTop_nhds_zero_nat (d.base.frac * η)).comp (tendsto_add_atTop_nat 1)
        exact h'.congr fun k => by simp [Nat.succPNat]
      have h := tendstoUniformly_kernel_C1 (μ := volume) (k := fun k : ℕ => δ k.succPNat) hr
        (fun k => hsupp k.succPNat) (fun k => hδ.nonneg k.succPNat)
        (fun k => hδ.integral_eq_one k.succPNat) (fun k => (hcont k.succPNat).locallyIntegrable) hb.1 hb.2
      simp only [hconv]
      exact tendstoC1_productFunction (fun k => (hC1 k.succPNat).differentiable one_ne_zero)
        (hb.1.differentiable one_ne_zero) hφ h.1 h.2
end YangMills.Construction.EuclideanFunctionals.RadialMollifiers
