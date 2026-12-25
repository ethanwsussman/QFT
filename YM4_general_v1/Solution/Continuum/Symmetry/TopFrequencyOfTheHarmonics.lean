import Solution.Lattice.Coordinates.CovariantAdjointsBySummationByParts  import Solution.Continuum.Schwinger.BoundsAndContinuityOfTheMoments  import Solution.Continuum.Symmetry.OrderedTuplesOfFunctionsAndTheCosineOfAnAperture  import Solution.Continuum.Spectrum.EntireContinuationInTheRotationAngleProof  set_option autoImplicit false
section  open YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus MeasureTheory Filter  noncomputable section  namespace YangMills.Construction  namespace EuclideanFunctionals
structure PlaneDataWithAperture (m : SharpScale) (S : PhaseFamily) where
  base : PlaneStandingData m S
  angle : RealPlane.openingAngles
end EuclideanFunctionals  namespace ForwardTube
def pairTupleLinearEquiv (p : ℕ) : (Fin p → ℂ × ℂ) ≃ₗ[ℂ] Coordinates.ComplexCoordinates (p * 2) := (LinearEquiv.piCongrRight fun _ => (LinearEquiv.finTwoArrow ℂ ℂ).symm).trans ((LinearEquiv.curry ℂ ℂ (Fin p) (Fin 2)).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ finProdFinEquiv.symm))
def pairTupleEquiv (p : ℕ) := (pairTupleLinearEquiv p).toEquiv
def pairTupleCLE (p : ℕ) := (pairTupleLinearEquiv p).toContinuousLinearEquiv
def HolomorphicOnTuples {p : ℕ} (U : Set (Fin p → ℂ × ℂ)) (g : (Fin p → ℂ × ℂ) → ℂ) : Prop := Coordinates.ComplexCoordinates.IsHolomorphicVia (pairTupleEquiv p) scalarEquiv U g
theorem holomorphicOnTuples_iff_differentiableOn {p : ℕ} {U : Set (Fin p → ℂ × ℂ)} {g : (Fin p → ℂ × ℂ) → ℂ} : HolomorphicOnTuples U g ↔ IsOpen U ∧ DifferentiableOn ℂ g U := Coordinates.ComplexCoordinates.HolomorphicDifferentiable.holomorphicVia_linearEquiv_iff (pairTupleCLE p) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
theorem HolomorphicOnTuples.of_locally {p : ℕ} {O : Set (Fin p → ℂ × ℂ)} {f : (Fin p → ℂ × ℂ) → ℂ} (hO : IsOpen O) (h : ∀ a ∈ O, ∃ (U : Set (Fin p → ℂ × ℂ)) (g : (Fin p → ℂ × ℂ) → ℂ), a ∈ U ∧ HolomorphicOnTuples U g ∧ ∀ z ∈ U, f z = g z) : HolomorphicOnTuples O f := holomorphicOnTuples_iff_differentiableOn.2 ⟨hO, fun a ha => by
    obtain ⟨U, g, haU, hg, hfg⟩ := h a ha
    obtain ⟨hU, hd⟩ := holomorphicOnTuples_iff_differentiableOn.1 hg; have hnear := hU.mem_nhds haU
    exact ((hd a haU).differentiableAt hnear |>.congr_of_eventuallyEq (by filter_upwards [hnear] with z hz using hfg z hz)).differentiableWithinAt⟩
theorem HolomorphicOnTuples.sub {p : ℕ} {O : Set (Fin p → ℂ × ℂ)} {f g : (Fin p → ℂ × ℂ) → ℂ} (hf : HolomorphicOnTuples O f) (hg : HolomorphicOnTuples O g) : HolomorphicOnTuples O fun z => f z - g z := by obtain ⟨hO, hf'⟩ := holomorphicOnTuples_iff_differentiableOn.1 hf; exact holomorphicOnTuples_iff_differentiableOn.2 ⟨hO, hf'.sub (holomorphicOnTuples_iff_differentiableOn.1 hg).2⟩
theorem HolomorphicOnTuples.comp {p q : ℕ} {D : Set (Fin p → ℂ × ℂ)} {T : Set (Fin q → ℂ × ℂ)} {K : (Fin q → ℂ × ℂ) → ℂ} (hK : HolomorphicOnTuples T K) (hD : IsOpen D) {F : (Fin p → ℂ × ℂ) → Fin q → ℂ × ℂ} (hF : Differentiable ℂ F) (hmaps : Set.MapsTo F D T) : HolomorphicOnTuples D fun w => K (F w) := holomorphicOnTuples_iff_differentiableOn.2 ⟨hD, (holomorphicOnTuples_iff_differentiableOn.1 hK).2.comp hF.differentiableOn hmaps⟩
theorem HolomorphicOnTuples.comp_linearMap {p q : ℕ} {T : Set (Fin q → ℂ × ℂ)} {K : (Fin q → ℂ × ℂ) → ℂ} (hK : HolomorphicOnTuples T K) (L : (Fin p → ℂ × ℂ) →ₗ[ℂ] (Fin q → ℂ × ℂ)) : HolomorphicOnTuples (L ⁻¹' T) (K ∘ L) := let hL := L.toContinuousLinearMap.differentiable
  hK.comp ((holomorphicOnTuples_iff_differentiableOn.1 hK).1.preimage hL.continuous) hL (fun _ hz => hz)
def realLocus {p : ℕ} (K : Set (Fin p → ℂ × ℂ)) : Set (Fin p → ℂ × ℂ) := {w | w ∈ K ∧ ∃ z : Fin p → RealPlane, ∀ k, w k = embedPlane (z k)}
end ForwardTube  namespace RealPlane
def profileIntegrand {n : ℕ} (a : Fin n → RealPlane → ℂ) (F : (Fin n → RealPlane) → ℂ) : (Fin n → RealPlane) → ℂ := (Set.univ.pi fun k => tsupport (a k)).indicator fun z => (∏ k, a k (z k)) * F z
def profileIntegral {n : ℕ} (a : Fin n → RealPlane → ℂ) (F : (Fin n → RealPlane) → ℂ) : ℂ := ∫ z, profileIntegrand a F z
end RealPlane  end YangMills.Construction  end  end  noncomputable section  open scoped ContDiff  namespace YangMills.Construction  open RealPlane MeasureTheory  namespace ForwardTube
def realTuplesTimeAbove (p : ℕ) (η : ℝ) : Set (Fin p → RealPlane) := {v | ∀ i, η < v i 0}
def ProfilesWithGap {n : ℕ} (δ : ℝ) (g : Fin n → RealPlane → ℂ) : Prop := (∀ i, g i ≠ 0) ∧ ∀ y : Fin n → RealPlane, (∀ i, y i ∈ tsupport (g i)) → successiveDifferences y ∈ realTuplesTimeAbove (n-1) δ
def complexifyProfiles {n : ℕ} (b : Fin n → RealPlane → ℝ) : Fin n → RealPlane → ℂ := fun i y => (b i y : ℂ)
theorem exists_tuple_in_supports {F : Type} [Zero F] {n : ℕ} {α : Fin n → RealPlane → F} (hnon : ∀ i, (tsupport (α i)).Nonempty) {a b : Fin n} (hab : a ≠ b) {x x' : RealPlane} (hx : x ∈ tsupport (α a)) (hx' : x' ∈ tsupport (α b)) : ∃ y : Fin n → RealPlane, (∀ i, y i ∈ tsupport (α i)) ∧ y a = x ∧ y b = x' := by
  choose c hc using hnon; refine ⟨Function.update (Function.update c a x) b x', fun i => ?_, ?_, by simp⟩
  · rcases (open Classical in Decidable.em (i = b)) with rfl | h1
    · simpa using hx'
    · rcases (open Classical in Decidable.em (i = a)) with rfl | h2
      · { simpa [Function.update_of_ne h1] using hx }; · { simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hc i }
  · simp [Function.update_of_ne hab]
theorem tsupport_nonempty_of_ne_zero {F : Type} [Zero F] {α : RealPlane → F} (h : α ≠ 0) : (tsupport α).Nonempty :=
  match Function.ne_iff.1 h with | ⟨x, hx⟩ => ⟨x, subset_tsupport _ hx⟩
def vecRe (w : ℂ × ℂ) : RealPlane := !₂[w.1.re, w.2.re]
theorem vecRe_embedPlane (x : RealPlane) : vecRe (embedPlane x) = x := by ext k; fin_cases k <;> simp [vecRe, embedPlane]
def embedPlaneTuple {q : ℕ} (x : Fin q → RealPlane) : Fin q → ℂ × ℂ := fun k => embedPlane (x k)
def tupleRe {q : ℕ} (z : Fin q → ℂ × ℂ) : Fin q → RealPlane := fun k => vecRe (z k)
def embedPlaneTupleCLM (q : ℕ) : (Fin q → RealPlane) →L[ℝ] (Fin q → ℂ × ℂ) := LinearMap.toContinuousLinearMap { toFun := embedPlaneTuple, map_add' := fun a b => by ext i <;> simp [embedPlaneTuple, embedPlane], map_smul' := fun a b => by ext i <;> simp [embedPlaneTuple, embedPlane, Complex.real_smul] }
end ForwardTube  namespace RealPlane
def injectiveTuplesIn (S : Set RealPlane) (n : ℕ) : Set (Fin n → RealPlane) := {x | x ∈ injectivePointTuples n ∧ ∀ k, x k ∈ S}
def openLeftHalf : Set RealPlane := {x | x 0 < 0}
def ofRealFun (δ : RealPlane → ℝ) : RealPlane → ℂ := fun y => (δ y : ℂ)
def convolve (b δ : RealPlane → ℂ) (y' : RealPlane) : ℂ := ∫ y, b y * δ (y' - y)
end RealPlane  namespace EuclideanFunctionals.PlaneDataWithAperture  variable {m : SharpScale} {S : PhaseFamily} (d : PlaneDataWithAperture m S)
structure IsRadialMollifier (η : ℝ) (δ : ℕ+ → RealPlane → ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (δ j)
  nonneg : ∀ j y, 0 ≤ δ j y
  hasCompactSupport : ∀ j, HasCompactSupport (δ j)
  tsupport_subset : ∀ j, tsupport (δ j) ⊆ openDiscAt 0 (d.base.frac * η / ((j : ℕ) : ℝ))
  norm_eq : ∀ j y y', ‖y‖ = ‖y'‖ → δ j y = δ j y'
  integral_eq_one : ∀ j, ∫ y, δ j y = 1
variable {d}
theorem IsRadialMollifier.profile_norm {η : ℝ} {δ : ℕ+ → RealPlane → ℝ} (h : d.IsRadialMollifier η δ) (j : ℕ+) : profileL1Norm (ofRealFun (δ j)) = 1 := by simp only [profileL1Norm, ofRealFun, Complex.norm_real, Real.norm_eq_abs, fun y => abs_of_nonneg (h.nonneg j y), h.integral_eq_one j]
theorem IsRadialMollifier.ofRealFun_mem {η : ℝ} {δ : ℕ+ → RealPlane → ℝ} (h : d.IsRadialMollifier η δ) (hη : 0 < η) (j : ℕ+) : ofRealFun (δ j) ∈ complexProfiles ∧ tsupport (ofRealFun (δ j)) ⊆ openDiscAt 0 (d.base.frac * η) := by have htsupport : tsupport (ofRealFun (δ j)) = tsupport (δ j) := (by simp [tsupport, ofRealFun, Function.support]); exact ⟨⟨Complex.ofRealCLM.contDiff.comp ((h.contDiff j).of_le (by exact_mod_cast le_top)), by simpa only [HasCompactSupport, htsupport] using h.hasCompactSupport j⟩, (by rw [htsupport]; intro y hy; have hc : 0 < d.base.frac := d.base.frac_mem.1; exact (show ‖y - 0‖ < _ from h.tsupport_subset j hy).trans_le (div_le_self (mul_pos hc hη).le (Nat.one_le_cast.mpr j.pos : (1 : ℝ) ≤ ((j : ℕ) : ℝ))))⟩
variable (d)
def mollifiedKernel {q : ℕ} (η : ℝ) (δ : ℕ+ → RealPlane → ℝ) (φ : Fin (q + 1) → RealPlane → ℝ) (j : ℕ+) (v : Fin q → ℂ × ℂ) : ℂ := d.base.sigma.productKernel η (fun _ => ofRealFun (δ j)) φ v
end EuclideanFunctionals.PlaneDataWithAperture  end YangMills.Construction  namespace YangMills.Construction  open RealPlane  open scoped Pointwise  namespace EuclideanFunctionals.RadialMollifiers
def ExistAndConvergeC1 : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (η : ℝ), η ∈ Set.Ioc (0 : ℝ) 1 → (∃ δ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier η δ) ∧ ∀ δ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier η δ → ∀ b ∈ complexProfiles, ∀ φ ∈ realLabels, (∀ j : ℕ+, convolve b (ofRealFun (δ j)) ∈ complexProfiles ∧ tsupport (convolve b (ofRealFun (δ j))) ⊆ tsupport b + closedDiscAt 0 (d.base.frac * η)) ∧ TendstoC1 (fun k : ℕ => RealPlane.productFunction (convolve b (ofRealFun (δ k.succPNat))) φ) (RealPlane.productFunction b φ)
end EuclideanFunctionals.RadialMollifiers  end YangMills.Construction  noncomputable section  namespace YangMills.Construction.EuclideanFunctionals.PlateSmearing  open RealPlane ForwardTube  variable {m : SharpScale} {S : PhaseFamily}
def mollifiedProfile (f : RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (k : ℕ+) : RealPlane → ℂ := RealPlane.convolve f (RealPlane.ofRealFun (ρ k))
def mollifiedProducts {n : ℕ} (f : Fin n → RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (ψ : Fin n → RealPlane → ℝ) (k : ℕ+) (i : Fin n) : R4 → ℂ := RealPlane.productFunction (mollifiedProfile (f i) ρ k) (ψ i)
def complexDifferences {q : ℕ} (x : Fin (q + 1) → RealPlane) : Fin q → ℂ × ℂ := fun i => ForwardTube.embedPlane (RealPlane.successiveDifferences x i)
def IsSeparatedEnvelope {n : ℕ} (K : Fin n → Set R4) (f : Fin n → RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (ψ : Fin n → RealPlane → ℝ) : Prop := (∀ i, IsCompact (K i)) ∧ (Pairwise fun k l => Disjoint (K k) (K l)) ∧ ∀ i, supp (RealPlane.productFunction (f i) (ψ i)) ⊆ K i ∧ ∀ k, supp (mollifiedProducts f ρ ψ k i) ⊆ K i
def MollifiedIdentityAt {q : ℕ} (D : PlaneDataWithAperture m S) (ε : ℝ) (f : Fin (q + 1) → RealPlane → ℂ) (ρ : ℕ+ → RealPlane → ℝ) (ψ : Fin (q + 1) → RealPlane → ℝ) (k : ℕ+) : Prop := (∀ i, mollifiedProfile (f i) ρ k ∈ RealPlane.complexProfiles) ∧ momentFnFree S (complexTuple (mollifiedProducts f ρ ψ k)) = RealPlane.profileIntegral f fun x => D.mollifiedKernel ε ρ ψ k (complexDifferences x)
def PlateSmearingStatement : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (D : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ ψ : Fin (q + 1) → RealPlane → ℝ, (∀ i, ψ i ∈ RealPlane.realLabels) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, D.IsRadialMollifier ε ρ → ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ RealPlane.complexProfiles) → ProfilesWithGap ε f → (∃ K : Fin (q + 1) → Set R4, IsSeparatedEnvelope K f ρ ψ) ∧ ∀ k : ℕ+, MollifiedIdentityAt D ε f ρ ψ k
end YangMills.Construction.EuclideanFunctionals.PlateSmearing  end  namespace YangMills.Construction.EuclideanFunctionals.RadialMollifiers  open MeasureTheory Set Metric Filter Topology  open scoped Pointwise ContDiff Convolution  open RealPlane
theorem convolve_ofRealFun_eq (b : RealPlane → ℂ) (δ : RealPlane → ℝ) : convolve b (ofRealFun δ) = δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b := funext fun y' => by
  rw [convolution_lsmul_swap]; simp [convolve, ofRealFun, Complex.real_smul, mul_comm]
private noncomputable def projectPair (i j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] RealPlane := LinearMap.toContinuousLinearMap {
      toFun := fun x => !₂[x i, x j],
      map_add' := fun x y => by
        ext k; fin_cases k <;> simp,
      map_smul' := fun c x => by
        ext k
        fin_cases k <;> simp }
noncomputable def planeComponentCLM := projectPair 3 0
noncomputable def orthogonalComponentCLM := projectPair 1 2
theorem planeComponentCLM_apply (x : Fin 4 → ℝ) : planeComponentCLM x = planeComponent x := rfl
theorem orthogonalComponentCLM_apply (x : Fin 4 → ℝ) : orthogonalComponentCLM x = orthogonalComponent x := rfl
theorem fderiv_productFunction_apply {α : RealPlane → ℂ} {φ : RealPlane → ℝ} (hα : Differentiable ℝ α) (hφ : Differentiable ℝ φ) (x v : Fin 4 → ℝ) : fderiv ℝ (productFunction α φ) x v = α (planeComponent x) * ((fderiv ℝ φ (orthogonalComponent x) (orthogonalComponentCLM v) : ℝ) : ℂ) + fderiv ℝ α (planeComponent x) (planeComponentCLM v) * (φ (orthogonalComponent x) : ℂ) := by have h1 := (hα (planeComponentCLM x)).hasFDerivAt.comp x planeComponentCLM.hasFDerivAt; have h3 := Complex.ofRealCLM.hasFDerivAt.comp x ((hφ (orthogonalComponentCLM x)).hasFDerivAt.comp x orthogonalComponentCLM.hasFDerivAt); simpa [planeComponentCLM_apply, orthogonalComponentCLM_apply, mul_comm] using! DFunLike.congr_fun (h1.mul h3).fderiv v
theorem tendstoC1_productFunction {αs : ℕ → RealPlane → ℂ} {b : RealPlane → ℂ} {φ : RealPlane → ℝ} (hαs : ∀ k, Differentiable ℝ (αs k)) (hb : Differentiable ℝ b) (hφ : φ ∈ realLabels) (H0 : TendstoUniformly αs b atTop) (H1 : ∀ w, TendstoUniformly (fun k y => fderiv ℝ (αs k) y w) (fun y => fderiv ℝ b y w) atTop) : TendstoC1 (fun k => productFunction (αs k) φ) (productFunction b φ) := by
  have hφd : Differentiable ℝ φ := hφ.1.differentiable one_ne_zero
  have timesLabel {F : ℕ → RealPlane → ℂ} {f : RealPlane → ℂ} (h : TendstoUniformly F f atTop) {g : RealPlane → ℝ}
    (hc : Continuous g) (hs : HasCompactSupport g) : TendstoUniformly (fun k x => F k (planeComponent x) * (g (orthogonalComponent x) : ℂ)) (fun x => f (planeComponent x) * (g (orthogonalComponent x) : ℂ)) atTop := by
    obtain ⟨C, hC, hbound⟩ := (hs.isCompact_range hc).isBounded.exists_pos_norm_le; rw [Metric.tendstoUniformly_iff] at h ⊢; intro ε hε; filter_upwards [h (ε / C) (div_pos hε hC)] with k hk x; rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_real]; refine (mul_le_mul_of_nonneg_left (hbound _ (Set.mem_range_self _)) (norm_nonneg _)).trans_lt ?_; apply (lt_div_iff₀ hC).mp; simpa only [dist_eq_norm] using hk (planeComponent x)
  refine ⟨timesLabel H0 hφ.1.continuous hφ.2, fun μ => ?_⟩; let v : Fin 4 → ℝ := Pi.single μ 1; have h₁ := timesLabel H0 ((hφ.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := orthogonalComponentCLM v))) (hφ.2.fderiv_apply (𝕜 := ℝ) (orthogonalComponentCLM v)); have h₂ := timesLabel (H1 (planeComponentCLM v)) hφ.1.continuous hφ.2; simpa only [fderiv_productFunction_apply hb hφd, fderiv_productFunction_apply (hαs _) hφd] using! h₁.add h₂
/-- Shrinking kernels approximate both the input and every fixed directional derivative. -/ theorem tendstoUniformly_kernel_C1 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] {k : ℕ → G → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hs : ∀ i, Function.support (k i) ⊆ ball 0 (r i)) (hn : ∀ i y, 0 ≤ k i y) (hm : ∀ i, ∫ y, k i y ∂μ = 1) (hk : ∀ i, LocallyIntegrable (k i) μ) {g : G → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) : TendstoUniformly (fun i => k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) g atTop ∧ ∀ v, TendstoUniformly (fun i x => fderiv ℝ (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v) (fun x => fderiv ℝ g x v) atTop := by refine ⟨ConvolutionBounds.tendstoUniformly_of_shrinking hr hs hn hm (hc.uniformContinuous_of_continuous hg.continuous), fun v => ?_⟩; have hd (i) (x v : G) : fderiv ℝ (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v = (k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y => fderiv ℝ g y v) x := ConvolutionBounds.fderiv_apply _ (hk i) hg hc x v; simp only [hd]; exact ConvolutionBounds.tendstoUniformly_of_shrinking hr hs hn hm ((hc.fderiv_apply (𝕜 := ℝ) v).uniformContinuous_of_continuous ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
/-- A radial unit-mass kernel, shared by the two-dimensional mollifiers and the product approximation for four-dimensional test functions. -/ noncomputable def bumpProfile (r : ℝ) (y : RealPlane) := expNegInvGlue ((r / 2)^2 - ‖y‖ ^ 2)
noncomputable def normalizedBump (r : ℝ) (y : RealPlane) := (∫ u, bumpProfile r u)⁻¹ * bumpProfile r y
theorem bumpProfile_contDiff (r : ℝ) : ContDiff ℝ ∞ (bumpProfile r) := (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))
theorem bumpProfile_tsupport {r : ℝ} (hr : 0 < r) : tsupport (bumpProfile r) ⊆ closedBall 0 (r / 2) := by refine closure_minimal (@fun y hy => ?_) isClosed_closedBall; by_contra h; have hlt : r / 2 < ‖y‖ := lt_of_not_ge (by simpa using h); exact hy (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (half_pos hr).le hlt.le 2)))
theorem bumpProfile_zero {r : ℝ} (hr : 0 < r) : 0 < bumpProfile r 0 := expNegInvGlue.pos_of_pos (by simpa using sq_pos_of_pos (half_pos hr))
theorem bumpProfile_integral_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ u, bumpProfile r u := by
  have hs : HasCompactSupport (bumpProfile r) := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bumpProfile_tsupport hr)
  exact (bumpProfile_contDiff r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hs (fun _ => expNegInvGlue.nonneg _) (x := 0) (bumpProfile_zero hr).ne'
theorem normalizedBump_contDiff (r : ℝ) : ContDiff ℝ ∞ (normalizedBump r) := contDiff_const.mul (bumpProfile_contDiff r)
theorem normalizedBump_nonneg {r : ℝ} (hr : 0 < r) (y : RealPlane) : 0 ≤ normalizedBump r y := mul_nonneg (inv_nonneg.mpr (bumpProfile_integral_pos hr).le) (expNegInvGlue.nonneg _)
theorem normalizedBump_tsupport_subset {r : ℝ} (hr : 0 < r) : tsupport (normalizedBump r) ⊆ closedBall 0 (r / 2) := (tsupport_mul_subset_right (f := fun _ => (∫ u, bumpProfile r u)⁻¹) (g := bumpProfile r)).trans (bumpProfile_tsupport hr)
theorem normalizedBump_integral {r : ℝ} (hr : 0 < r) : ∫ y, normalizedBump r y = 1 := by unfold normalizedBump; simpa only [integral_const_mul] using! inv_mul_cancel₀ (bumpProfile_integral_pos hr).ne'
theorem existAndConvergeC1_holds : ExistAndConvergeC1 := fun m S d η hη => by
  have hcη : 0 < d.base.frac * η := mul_pos (d.base.frac_mem.1 : 0 < d.base.frac) hη.1; have hjpos (j : ℕ+) : (0 : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_pos.2 j.pos; refine ⟨?_, @fun δ hδ b hb φ hφ => ?_⟩
  · let r (j : ℕ+) := d.base.frac * η / ((j : ℕ) : ℝ); have hr (j) : 0 < r j := div_pos hcη (hjpos j); refine ⟨fun j => normalizedBump (r j), fun j => normalizedBump_contDiff _, fun j => normalizedBump_nonneg (hr j), fun j => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (normalizedBump_tsupport_subset (hr j)), fun j => ?_, fun j y y' hyy => by simp [normalizedBump, bumpProfile, hyy], fun j => normalizedBump_integral (hr j)⟩; simpa only [openDiscAt, Metric.ball, dist_eq_norm] using (normalizedBump_tsupport_subset (hr j)).trans (closedBall_subset_ball (half_lt_self (hr j)))
  · have hcont (j) : Continuous (δ j) := (hδ.contDiff j).continuous; have hsupp : ∀ j : ℕ+, Function.support (δ j) ⊆ ball 0 (d.base.frac * η / ((j : ℕ) : ℝ)) := fun j => by simpa only [openDiscAt, Metric.ball, dist_eq_norm] using (subset_tsupport _).trans (hδ.tsupport_subset j)
    have hconv (j) : convolve b (ofRealFun (δ j)) = δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b := convolve_ofRealFun_eq b _
    have hbig (j : ℕ+) : d.base.frac * η / ((j : ℕ) : ℝ) ≤ d.base.frac * η := div_le_self hcη.le (Nat.one_le_cast.mpr j.pos); have hC1 (j) : ContDiff ℝ 1 (δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) := hb.2.contDiff_convolution_right _ (hcont j).locallyIntegrable hb.1; have hK : IsCompact (tsupport b + closedDiscAt 0 (d.base.frac * η)) := (by simpa only [closedDiscAt, Metric.closedBall, dist_eq_norm] using hb.2.isCompact.add (isCompact_closedBall (0 : RealPlane) (d.base.frac * η))); have hts (j) : tsupport (δ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) ⊆ tsupport b + closedDiscAt 0 (d.base.frac * η) := by refine closure_minimal ?_ hK.isClosed; exact (support_convolution_subset_swap _).trans (Set.add_subset_add (subset_tsupport _) fun y hy => (show ‖y - 0‖ < _ from hδ.tsupport_subset j (subset_tsupport _ hy)).le.trans (hbig j))
    exact ⟨fun j => (by rw [hconv j]; exact ⟨⟨hC1 j, hK.of_isClosed_subset (isClosed_tsupport _) (hts j)⟩, hts j⟩), (by have hr : Tendsto (fun k : ℕ => d.base.frac * η / (((k.succPNat : ℕ+) : ℕ) : ℝ)) atTop (𝓝 0) := (by exact ((tendsto_const_div_atTop_nhds_zero_nat (d.base.frac * η)).comp (tendsto_add_atTop_nat 1)).congr fun k => by simp [Nat.succPNat]); have h := tendstoUniformly_kernel_C1 (μ := volume) (k := fun k : ℕ => δ k.succPNat) hr (fun k => hsupp k.succPNat) (fun k => hδ.nonneg k.succPNat) (fun k => hδ.integral_eq_one k.succPNat) (fun k => (hcont k.succPNat).locallyIntegrable) hb.1 hb.2; simp only [hconv]; exact tendstoC1_productFunction (fun k => (hC1 k.succPNat).differentiable one_ne_zero) (hb.1.differentiable one_ne_zero) hφ h.1 h.2)⟩
end YangMills.Construction.EuclideanFunctionals.RadialMollifiers  end  namespace YangMills.Construction.EuclideanFunctionals.RealTuples
theorem supp_ofReal (f : R4 → ℝ) : supp (fun x => (f x : ℂ)) = supp f := by unfold supp tsupport; congr 1; ext x; simp [Function.mem_support]
theorem ofReal_mem_C1c {f : R4 → ℝ} (hf : f ∈ C1c ℝ) : (fun x => (f x : ℂ)) ∈ C1c ℂ := ⟨Complex.ofRealCLM.contDiff.comp hf.1, hf.2.comp_left Complex.ofReal_zero⟩
end YangMills.Construction.EuclideanFunctionals.RealTuples  namespace YangMills.Construction.EuclideanFunctionals
noncomputable def disjointComplexTuples (n : ℕ) : Set (Fin n → R4 → ℂ) := {h | (∀ l, h l ∈ C1c ℂ) ∧ Pairwise fun k l => Disjoint (supp (h k)) (supp (h l))}
theorem mem_disjointComplexTuples_iff {n : ℕ} (hn : 1 ≤ n) (h : Fin n → R4 → ℂ) : h ∈ disjointComplexTuples n ↔ ComplexComponents h := ⟨fun hh => ⟨hn, hh.1, hh.2⟩, fun hh => ⟨hh.mem, hh.disjoint⟩⟩
noncomputable def complexify (X : FnList) : Fin X.length → R4 → ℂ := fun l x => (X.get l x : ℂ)
theorem complexify_mem {X : FnList} (hX : X ∈ sepAll) : complexify X ∈ disjointComplexTuples X.length := by have hs := isSeparatedList_of_mem_sepAll hX; refine ⟨fun l => RealTuples.ofReal_mem_C1c (hs.1 _ (List.get_mem X l)), fun k l hkl => ?_⟩; have e (i) : supp (complexify X i) = supp (X.get i) := RealTuples.supp_ofReal _; show Disjoint (supp (complexify X k)) (supp (complexify X l)); rw [e, e]; exact (lt_or_gt_of_ne hkl).elim (fun h => List.pairwise_iff_get.1 hs.2 k l h) (fun h => (List.pairwise_iff_get.1 hs.2 l k h).symm)
theorem complexTuple_complexify (X : FnList) : complexTuple (complexify X) = toFree X := by rw [complexTuple_of_real _ (show ∀ l, IsRealValued (complexify X l) from fun l x => by simp [complexify])]; congr 1; refine List.ext_get (by simp) fun i h₁ h₂ => ?_; funext x; simp [complexify]
namespace OrthogonalInvariance
theorem append_mem_disjointComplexTuples {n n' : ℕ} {h : Fin n → R4 → ℂ} {h' : Fin n' → R4 → ℂ} (hh : h ∈ disjointComplexTuples n) (hh' : h' ∈ disjointComplexTuples n') (hd : ∀ l k, Disjoint (supp (h l)) (supp (h' k))) : Fin.append h h' ∈ disjointComplexTuples (n + n') := by
  refine ⟨fun i => ?_, TestSpaces.Elementary.disjoint_append (f := h) (g := h') supp hh.2 hh'.2 hd⟩
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hh.1 l
  | right k => rw [Fin.append_right]; exact hh'.1 k
end OrthogonalInvariance  end YangMills.Construction.EuclideanFunctionals  section  open Filter Topology MeasureTheory  open scoped ComplexConjugate Pointwise  noncomputable section  namespace YangMills.Construction.EuclideanFunctionals.InsertionForm
def ofRealFn (f : R4 → ℝ) : R4 → ℂ := fun x => (f x : ℂ)
def entryFn (X Y : FnList) (h : R4 → ℂ) := Fin.append (Fin.append (complexify (X.map timeFlip.actFn)) (fun _ : Fin 1 => h)) (complexify Y)
def termMoment (S : PhaseFamily) (X Y : FnList) (h : R4 → ℂ) : ℂ := Moments.momentAt S (entryFn X Y h)
def IsSlabInsert (c : ℝ) (h : R4 → ℂ) : Prop := h ∈ C1c ℂ ∧ supp h ⊆ timeSlab c
def LinearInInsert (S : PhaseFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ (a b : ℂ) (h h' : R4 → ℂ), IsSlabInsert c h → IsSlabInsert c h' → insertion S F (a • h + b • h') A = a * insertion S F h A + b * insertion S F h' A
def TranslationCovariance (S : PhaseFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ (x : R4) (c' : ℝ), c' ≤ c - |x 3| → MotionMulRules.shiftFree (-timeFlip x) F ∈ finCombIn (upperOpenHalf c') ∧ MotionMulRules.shiftFree (-x) A ∈ finCombIn (upperOpenHalf c') ∧ ∀ k, insertion S F (MotionMulRules.shiftFn x k) A = insertion S (MotionMulRules.shiftFree (-timeFlip x) F) k (MotionMulRules.shiftFree (-x) A)
def ContinuousUnderC1 (S : PhaseFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ Q : Set R4, IsCompact Q → Q ⊆ timeSlab c → ∀ (hs : ℕ → R4 → ℂ) (h : R4 → ℂ), (∀ j, 1 ≤ j → hs j ∈ C1c ℂ ∧ supp (hs j) ⊆ Q) → h ∈ C1c ℂ → supp h ⊆ Q → TendstoC1 hs h → Tendsto (fun j => insertion S F (hs j) A) atTop (𝓝 (insertion S F h A))
def SmearingFormula (S : PhaseFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ φ k : R4 → ℂ, Continuous φ → HasCompactSupport φ → k ∈ C1c ℂ → supp φ + supp k ⊆ timeSlab c →
    conv φ k ∈ C1c ℂ ∧ supp (conv φ k) ⊆ supp φ + supp k ∧
    Integrable (fun x => φ x * insertion S F (MotionMulRules.shiftFn x k) A) ∧ insertion S F (conv φ k) A = ∫ x, φ x * insertion S F (MotionMulRules.shiftFn x k) A
def InsertionFormTheorem : Prop := ∀ (M : SharpScale) (S : PhaseFamily) (_ : EuclidFunctionalWithRecon M S) (c : ℝ), 0 < c → ∀ F ∈ finCombIn (upperOpenHalf c), ∀ A ∈ finCombIn (upperOpenHalf c), TranslationCovariance S c F A ∧ ContinuousUnderC1 S c F A ∧ SmearingFormula S c F A
end YangMills.Construction.EuclideanFunctionals.InsertionForm  end  end  noncomputable section  namespace YangMills.Construction.ForwardTube
def forwardTubePow (q : ℕ) : Set (Fin q → ℂ × ℂ) := Set.univ.pi fun _ => forwardTube
def conjTuple {p : ℕ} (z : Fin p → ℂ × ℂ) : Fin p → ℂ × ℂ := fun i => conjPair (z i)
def orderedTimeTuples (p : ℕ) (η : ℝ) : Set (Fin p → RealPlane) := {w | (∀ hp : 0 < p, w ⟨0, hp⟩ 0 > η / 4) ∧ ∀ (k : ℕ) (hk : k + 1 < p), w ⟨k + 1, hk⟩ 0 - w ⟨k, by omega⟩ 0 > η / 2}
end YangMills.Construction.ForwardTube  end  section  open Filter Topology Set Complex YangMills.Construction.Coordinates YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus  namespace YangMills.Construction.ForwardTube
theorem analyticOnNhd_of_holomorphicOnTuples {n : ℕ} {W : Set (Fin n → ℂ × ℂ)} {G : (Fin n → ℂ × ℂ) → ℂ} (hf : HolomorphicOnTuples W G) : AnalyticOnNhd ℂ G W := fun x hx => by
  let e := pairTupleEquiv n; let g := scalarEquiv ∘ G ∘ e.symm; have han := ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_isHolomorphicIn (hf : ComplexCoordinates.IsHolomorphicIn (e '' W) g) _ (show e x ∈ e '' W from ⟨x, hx, rfl⟩); have hg0 : AnalyticAt ℂ (fun z => g z 0) (e x) := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).comp han; have he : AnalyticAt ℂ e x := (pairTupleCLE n).toContinuousLinearMap.analyticAt x; have heq : ((fun z => g z 0) ∘ e) = G := funext fun z => by simp only [g, Function.comp_apply, Equiv.symm_apply_apply]; rfl
  exact heq ▸ hg0.comp he
theorem tupleRe_embedPlaneTuple {p : ℕ} (y : Fin p → RealPlane) : tupleRe (embedPlaneTuple y) = y := funext fun i => vecRe_embedPlane (y i)
/-- Near a real point where the function vanishes on the real slice, use the complex line through a tuple and its real part. The identity theorem on that line gives a complex neighborhood of zeros. -/ theorem eq_zero_of_eq_zero_on_real_slice {p : ℕ} {D : Set (Fin p → ℂ × ℂ)} {f : (Fin p → ℂ × ℂ) → ℂ} (hf : HolomorphicOnTuples D f) (hc : IsPreconnected D) {A : Set (Fin p → RealPlane)} (hA : IsOpen A) (hne : A.Nonempty) (hsub : ∀ a ∈ A, embedPlaneTuple a ∈ D) (hzero : ∀ a ∈ A, f (embedPlaneTuple a) = 0) : ∀ z ∈ D, f z = 0 := by
  obtain ⟨⟨a, ha⟩, hD, hF⟩ := hne, (holomorphicOnTuples_iff_differentiableOn.1 hf).1, analyticOnNhd_of_holomorphicOnTuples hf; have hcont : Continuous (tupleRe : (Fin p → ℂ × ℂ) → _) := (by unfold tupleRe vecRe; fun_prop); have hproj : Continuous fun z : Fin p → ℂ × ℂ => embedPlaneTuple (tupleRe z) := (embedPlaneTupleCLM p).continuous.comp hcont; obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hD.inter (hA.preimage hcont)) (embedPlaneTuple a) ⟨hsub a ha, by simpa [tupleRe_embedPlaneTuple] using ha⟩; let B := Metric.ball (embedPlaneTuple a) δ; obtain ⟨hBo, hba⟩ := (show IsOpen B from Metric.isOpen_ball), (Metric.mem_ball_self hδ : embedPlaneTuple a ∈ B)
  refine fun z hz => hF.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0)) hc (hsub a ha) ?_ hz; have hr : embedPlaneTuple (tupleRe (embedPlaneTuple a)) ∈ B := (by rwa [tupleRe_embedPlaneTuple]); filter_upwards [hBo.mem_nhds hba, hproj.continuousAt (hBo.mem_nhds hr)] with w hw hx; let x := embedPlaneTuple (tupleRe w); let y := -I • (w - x); let L (t : ℂ) := x + t • y; have hL : Differentiable ℂ L := (by unfold L; fun_prop); have hzero' : L 0 = x := (by simp [L]); obtain ⟨hI, ho⟩ := (show L I = w by simp [L, y, smul_smul]), (show IsOpen (L ⁻¹' B) from hBo.preimage hL.continuous); have hconv : Convex ℝ (L ⁻¹' B) := by
    intro u hu v hv s t hs ht hst; have he : L (s • u + t • v) = s • L u + t • L v := by simp only [L, add_smul, smul_assoc, smul_add]; rw [add_add_add_comm (s • x), ← add_smul, hst, one_smul]
    change L _ ∈ B; exact he.symm ▸ convex_ball (embedPlaneTuple a) δ hu hv hs ht hst
  have h0 : ((0 : ℝ) : ℂ) ∈ L ⁻¹' B := (by simpa only [Complex.ofReal_zero, Set.mem_preimage, hzero'] using hx); have hd : DifferentiableOn ℂ (f ∘ L) (L ⁻¹' B) := hF.differentiableOn.comp hL.differentiableOn fun _ hu => (hb hu).1; change f w = 0; rw [← hI]
  refine TwoPoints.EntireAngleContinuationProof.eqOn_of_eventuallyEq_ofReal ho hconv.isPreconnected
    hd (differentiableOn_const 0) h0 ?_ (show I ∈ L ⁻¹' B by rwa [Set.mem_preimage, hI])
  filter_upwards [Complex.continuous_ofReal.continuousAt (ho.mem_nhds h0)] with t ht
  exact (congrArg f (show embedPlaneTuple (tupleRe (L t)) = L t by ext i <;> apply Complex.ext <;> simp [L, y, x, embedPlaneTuple, tupleRe, vecRe, embedPlane])).symm.trans (hzero _ (hb ht).2)
end YangMills.Construction.ForwardTube  end  noncomputable section  namespace YangMills.Construction  open RealPlane Filter Topology  namespace ForwardTube
def rotatedTubePow (θ : rightAngleMultiples) (q : ℕ) : Set (Fin q → ℂ × ℂ) := Set.univ.pi fun _ => rotatedForwardTube θ
def unrotate (θ : rightAngleMultiples) {q : ℕ} (v : Fin q → ℂ × ℂ) : Fin q → ℂ × ℂ := fun i => complexBoost ((-(θ : ℝ) : ℝ) : ℂ) (v i)
def complexDifferences {q : ℕ} (z : Fin (q + 1) → ℂ × ℂ) : Fin q → ℂ × ℂ := fun i => z i.succ - z i.castSucc
theorem complexDifferences_embedPlaneTuple {q : ℕ} (x : Fin (q + 1) → RealPlane) : complexDifferences (embedPlaneTuple x) = embedPlaneTuple (successiveDifferences x) := funext fun i => by simp [complexDifferences, embedPlaneTuple, successiveDifferences, embedPlane, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
def orderedTube (k : rightAngleMultiples) {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) : Set (Fin (q + 1) → ℂ × ℂ) := {z | ∀ i : Fin q, z (σ i.succ) - z (σ i.castSucc) ∈ rotatedForwardTube k}
def orderedTubeUnion (q : ℕ) : Set (Fin (q + 1) → ℂ × ℂ) := ⋃ (k : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))), orderedTube k σ
def orderedRealTuples (q : ℕ) : Set (Fin (q + 1) → RealPlane) := embedPlaneTuple ⁻¹' orderedTubeUnion q
def addConstTuple {n : ℕ} (z : Fin n → ℂ × ℂ) (u : ℂ × ℂ) : Fin n → ℂ × ℂ := fun i => z i + u
def complexBoostTuple (z : ℂ) {q : ℕ} (v : Fin q → ℂ × ℂ) : Fin q → ℂ × ℂ := fun i => complexBoost z (v i)
def planeTupleDiffs {q : ℕ} (y : Fin (q + 1) → RealPlane) : Fin q → ℂ × ℂ := embedPlaneTuple (successiveDifferences y)
end ForwardTube
def RealPlane.translateTuple {n : ℕ} (y : Fin n → RealPlane) (u : RealPlane) : Fin n → RealPlane := fun i => y i + u
namespace EuclideanFunctionals  open ForwardTube
def momentFnAtProducts (S : PhaseFamily) {n : ℕ} (f : Fin n → RealPlane → ℂ) (ψ : Fin n → realLabels) : ℂ := momentFnFree S (complexTuple fun i => productFunction (f i) (ψ i))
def differenceIntegral {q : ℕ} (f : Fin (q + 1) → RealPlane → ℂ) (g : (Fin q → ℂ × ℂ) → ℂ) : ℂ := profileIntegral f fun y => g (embedPlaneTuple (successiveDifferences y))
structure IsPlaneKernel (S : PhaseFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels) (K : (Fin q → ℂ × ℂ) → ℂ) : Prop where
  holomorphic : HolomorphicOnTuples (forwardTubePow q) K
  integral_eq : ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) → ForwardTube.ProfilesWithGap 0 f → momentFnAtProducts S f ψ = differenceIntegral f K
def planeKernel (S : PhaseFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels) : (Fin q → ℂ × ℂ) → ℂ := Classical.epsilon (IsPlaneKernel S ψ)
namespace PlaneKernelProps  variable {m : SharpScale} {S : PhaseFamily}
def RotatedFrameRep (S : PhaseFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels) (θ : rightAngleMultiples) : Prop := HolomorphicOnTuples (rotatedTubePow θ q) (fun v => planeKernel S ψ (unrotate θ v)) ∧ ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) → FunsDirectionSeparated θ f → momentFnAtProducts S f ψ = differenceIntegral f fun v => planeKernel S ψ (unrotate θ v)
structure Properties (d : PlaneDataWithAperture m S) {q : ℕ} (ψ : Fin (q + 1) → realLabels) : Prop where
  bound : ∀ v ∈ forwardTubePow q, ‖planeKernel S ψ v‖ ≤ (∏ i, d.base.labelConst (ψ i)) * (tubeMargin v) ^ (-(d.base.expo * ((q + 1 : ℕ) : ℝ)))
  real : ∀ v ∈ realLocus (forwardTubePow q), (planeKernel S ψ v).im = 0
  tendsto : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier ε ρ → ∀ v ∈ shiftedForwardTubePow q ε, Tendsto (fun j => d.mollifiedKernel ε ρ (fun i => (ψ i : RealPlane → ℝ)) j v) atTop (𝓝 (planeKernel S ψ v))
  frame : ∀ θ : rightAngleMultiples, RotatedFrameRep S ψ θ
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ ψ : Fin (q + 1) → realLabels, Properties d ψ
end PlaneKernelProps
def orderedFrameKernel (F : PhaseFamily) (k : rightAngleMultiples) {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) (z : Fin (q + 1) → ℂ × ℂ) (a : Fin (q + 1) → realLabels) : ℂ := planeKernel F (permuteTuple σ a) (unrotate k (complexDifferences (permuteTuple σ z)))
def ExtendsOrderedKernels (S : PhaseFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels) (K : (Fin (q + 1) → ℂ × ℂ) → ℂ) : Prop := ∀ (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))), ∀ z ∈ orderedTube υ σ, K z = orderedFrameKernel S υ σ z φ
def unionKernel (S : PhaseFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels) : (Fin (q + 1) → ℂ × ℂ) → ℂ := Classical.epsilon (ExtendsOrderedKernels S φ)
namespace UnionKernel  variable {q : ℕ}
def StableOpenSet (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))) : Prop := IsOpen (orderedTube υ σ) ∧ Convex ℝ (orderedTube υ σ) ∧ ∀ z ∈ orderedTube υ σ, (∀ u : ℂ × ℂ, addConstTuple z u ∈ orderedTube υ σ) ∧ (∀ s : ℝ, imagBoostTuple s z ∈ orderedTube υ σ) ∧ embedPlaneTuple (tupleRe z) ∈ orderedTube υ σ
def IntegralRepresentation (S : PhaseFamily) (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))) (φ : Fin (q + 1) → realLabels) : Prop := ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) → (∀ y : Fin (q + 1) → RealPlane, (∀ i, y i ∈ tsupport (f i)) → embedPlaneTuple y ∈ orderedTube υ σ) → (∀ i, f i ≠ 0) → (Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) ∧ momentFnAtProducts S f φ = profileIntegral f fun y => orderedFrameKernel S υ σ (embedPlaneTuple y) φ
def HolomorphicExtension (S : PhaseFamily) (φ : Fin (q + 1) → realLabels) : Prop := ExtendsOrderedKernels S φ (unionKernel S φ) ∧ IsOpen (orderedTubeUnion q) ∧ HolomorphicOnTuples (orderedTubeUnion q) (unionKernel S φ)
def Invariance (S : PhaseFamily) (σ : Equiv.Perm (Fin (q + 1))) (φ : Fin (q + 1) → realLabels) : Prop := ∀ z ∈ orderedTubeUnion q, (∀ s : ℝ, imagBoostTuple s z ∈ orderedTubeUnion q) ∧ unionKernel S (permuteTuple σ φ) (permuteTuple σ z) = unionKernel S φ z ∧ ∀ u : ℂ × ℂ, unionKernel S φ (addConstTuple z u) = unionKernel S φ z
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q → ∀ (φ : Fin (q + 1) → realLabels) (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))), StableOpenSet υ σ ∧ IntegralRepresentation S υ σ φ ∧ HolomorphicExtension S φ ∧ Invariance S σ φ
end UnionKernel  open Complex (I)
def angleFunction (S : PhaseFamily) (_ : openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) (ζ : ℂ) : ℂ := unionKernel S φ (complexBoostTuple ζ (embedPlaneTuple y))
namespace AngleFunctionOnPencil  variable {m : SharpScale} {S : PhaseFamily}
def GrowthBound (d : PlaneDataWithAperture m S) {q : ℕ} (hq : 1 ≤ q) (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop := ∀ t s : ℝ, ‖angleFunction S d.angle y φ ((t : ℂ) + I * (s : ℂ))‖ ≤ (∏ i, d.base.labelConst (φ i)) * (min 1 (openingAngleCos d.angle * minGapLength (Nat.succ_le_succ hq) y)) ^ (-(d.base.expo * ((q + 1 : ℕ) : ℝ))) * Real.exp (d.base.expo * ((q + 1 : ℕ) : ℝ) * |s|)
def Holds : Prop := ∀ (m : SharpScale) (S : PhaseFamily) (d : PlaneDataWithAperture m S) (q : ℕ) (hq : 1 ≤ q), ∀ y ∈ pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → realLabels, Differentiable ℂ (angleFunction S d.angle y φ) ∧ ((fun ζ : ℂ => angleFunction S d.angle y φ (ζ + ((Real.pi / 2 : ℝ) : ℂ))) = angleFunction S d.angle y φ ∧ ∀ t : ℝ, (angleFunction S d.angle y φ (t : ℂ)).im = 0) ∧ GrowthBound d hq y φ
end AngleFunctionOnPencil
def angleHarmonic (S : PhaseFamily) (θ₀ : openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) (ν : ℤ) : ℂ := ((2 / Real.pi : ℝ) : ℂ) * ∫ t : ℝ in (0 : ℝ)..(Real.pi / 2), angleFunction S θ₀ y φ (t : ℂ) * Complex.exp (-(4 * I * (ν : ℂ) * (t : ℂ)))
def harmonicFrequencies (S : PhaseFamily) (θ : openingAngles) (q : ℕ) : Set ℕ := {0} ∪ {k | ∃ ν : ℤ, ν.natAbs = k ∧ ∃ y ∈ pencilSet θ (q + 1), ∃ φ : Fin (q + 1) → realLabels, angleHarmonic S θ y φ ν ≠ 0}
def maxFrequency (S : PhaseFamily) (θ : openingAngles) : ℕ → ℕ
  | 0 => 0
  | q + 1 => if 1 ≤ q then sSup (harmonicFrequencies S θ q) else 0
