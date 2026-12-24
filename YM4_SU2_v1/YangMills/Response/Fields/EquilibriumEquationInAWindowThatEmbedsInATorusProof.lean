import YangMills.Polymers.Fields.DilationToSpacingOneProof
import YangMills.Gibbs.Fields.PeriodicExtensionOfTheWilsonMeasureIsInvariantUnderMotionsKeepingThePeriodsProof
import YangMills.Gibbs.Fields.PositiveLinkVariables
import YangMills.Response.Fields.PeriodicGibbsLimits
import YangMills.Gibbs.Fields.PlaquetteSymmetries
open MeasureTheory YangMills.Construction.InfiniteLattice YangMills.Construction.Matrices
noncomputable section
namespace YangMills.Construction.InfiniteLattice.CubicCoordinates
open GibbsAtFixedSpacing CutoffLinks PeriodicLift Set
open PeriodicLattice (gaugeFieldOfPositive)
instance isProbabilityMeasure_haarPi (ι : Type) [Countable ι] :
    IsProbabilityMeasure (ComplexMatrix2.haarPi ι) := by unfold ComplexMatrix2.haarPi; infer_instance
theorem finsum_eq_finsum_mem_add_compl_image {C X : Type*} [Finite C] (P : Set X) (π : X → C) (hπ : Set.InjOn π P)
    (f : C → ℝ) (g : X → ℝ) (hfg : ∀ x ∈ P, f (π x) = g x) : ∑ᶠ c, f c = ∑ᶠ x ∈ P, g x + ∑ᶠ c ∈ (π '' P)ᶜ, f c := by
  suffices h₁ : ∑ᶠ c ∈ π '' P, f c = ∑ᶠ x ∈ P, g x by rw [← h₁, Set.compl_eq_univ_sdiff,
    finsum_mem_add_sdiff (Set.subset_univ _) Set.finite_univ, finsum_mem_univ]
  · rw [finsum_mem_image hπ]; exact finsum_mem_congr rfl hfg
variable {a : ℝ}
theorem linkEndpoints_finite (S : Finset (Link a)) : (linkEndpoints S).Finite := by
  refine (S.finite_toSet.biUnion fun b _ =>
    (Set.toFinite ({b.initial, b.terminal} : Set (LatticePoint a)))).subset ?_
  rintro x ⟨b, hb, h⟩; exact Set.mem_biUnion hb (by simpa using h)
variable (d : CutoffData)

abbrev ForwardBond := PeriodicLattice.PositivelyOrientedBond d.L d.m ((d.K : ℕ) : ℤ)
abbrev PositiveField := ForwardBond d → ComplexMatrix2.specialUnitary
abbrev point := projectPoint d.L d.m ((d.K : ℕ) : ℤ)
abbrev face := TorusLifts.projectPlaquette d.L d.m ((d.K : ℕ) : ℤ)
def bond (b : PositiveLink d.spacing) : ForwardBond d :=
  ⟨d.projLink b.1, by
    obtain ⟨μ, h⟩ := b.2; refine ⟨μ, ?_⟩
    change point d b.1.terminal - point d b.1.initial = _; unfold point
    rw [← projectPoint_sub, h, projectPoint_axisStep]⟩

def lift (U : PositiveField d) : GaugeField d.spacing :=
  liftField d.L d.m ((d.K : ℕ) : ℤ) (PeriodicLattice.gaugeFieldOfPositive U)
def cost (U : PositiveField d) : d.PeriodicPlaquette → ℝ :=
  PeriodicLattice.plaquetteCost (PeriodicLattice.gaugeFieldOfPositive U)
def weight (U : PositiveField d) : ℝ :=
  PeriodicLattice.boltzmannWeight d.coupling (PeriodicLattice.gaugeFieldOfPositive U)

theorem compact (U : PositiveField d) :
    PeriodicLattice.gaugeFieldOfPositive U ∈ PeriodicLattice.compactGaugeFields d.L d.m ((d.K : ℕ) : ℤ) :=
  PeriodicLattice.HaarWilsonInvarianceProof.gaugeFieldOfPositive_mem
    (PeriodicLattice.WilsonWeightGaugeInvariance.opposite_not_positivelyOriented
      (lt_of_lt_of_le (by norm_num) d.isAdmissible.2) d.K.pos) U
theorem lift_positive (U : PositiveField d) {b : Link d.spacing} (hb : b.IsPositivelyOriented) :
    lift d U b = U (bond d ⟨b, hb⟩) := by
  apply Subtype.ext
  have hp : (projectLink d.L d.m ((d.K : ℕ) : ℤ) b).IsPositivelyOriented := (bond d ⟨b, hb⟩).2
  rw [lift, liftField_apply_of_mem (compact d U), PeriodicLattice.gaugeFieldOfPositive, dif_pos hp] <;> rfl
theorem cost_face (U : PositiveField d) (p : ElementaryPlaquette d.spacing) :
    cost d U (face d p) = faceEnergy (lift d U) p :=
  (LatticeCovering.faceEnergy_liftCompactField (L := d.L) (m := d.m) (j := ((d.K : ℕ) : ℤ)) ⟨_, compact d U⟩ p).symm

variable {𝓛 𝓢 : Finset (Link d.spacing)}
theorem injective_points (hdiam : endpointDiameter 𝓢 < d.side) : Set.InjOn (point d) (linkEndpoints 𝓢) := by
  intro x hx y hy he
  have h : dist (x : AmbientSpace) (y : AmbientSpace) ≤ endpointDiameter 𝓢 := Metric.dist_le_diam_of_mem
      ((linkEndpoints_finite 𝓢).image fun z : LatticePoint d.spacing => (z : AmbientSpace)).isBounded
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [dist_eq_norm] at h; obtain ⟨k, hk⟩ := (TorusCovering.projectPoint_eq_iff _ _).mp he
  by_contra hne
  exact (h.trans_lt hdiam).not_ge (TorusMetric.le_norm_of_intPeriod hk
    (TorusMetric.periodCoefficients_ne_zero hk fun e => hne (Subtype.ext (sub_eq_zero.mp e))))

theorem injective_links (hd : Set.InjOn (point d) (linkEndpoints 𝓢)) :
    Set.InjOn d.projLink (𝓢 : Set (Link d.spacing)) := fun ⦃b⦄ hb ⦃c⦄ hc he => Link.ext
    (hd ⟨b, hb, Or.inl rfl⟩ ⟨c, hc, Or.inl rfl⟩ (congrArg PeriodicLattice.Bond.source he))
    (hd ⟨b, hb, Or.inr rfl⟩ ⟨c, hc, Or.inr rfl⟩ (congrArg PeriodicLattice.Bond.target he))

theorem injective_faces (hd : Set.InjOn (point d) (linkEndpoints 𝓢)) (hside : ∀ p ∈ plaquettesTouching 𝓛,
    edgesOf p ⊆ (𝓢 : Set (Link d.spacing))) : Set.InjOn (face d) (plaquettesTouching 𝓛) := by
  have hcorner (r : ElementaryPlaquette d.spacing) (hr : r ∈ plaquettesTouching 𝓛) : r.corner ∈ linkEndpoints 𝓢 :=
    ⟨Link.forwardFrom r.corner r.lowAxis, hside r hr
      ⟨⟨_, _, rfl⟩, r.corner_mem_cornerSet, by simp [Link.forwardFrom, ElementaryPlaquette.cornerSet]⟩,
      Or.inl rfl⟩
  intro p hp q hq he
  exact ElementaryPlaquette.ext (hd (hcorner p hp) (hcorner q hq) (congrArg PeriodicLattice.Plaquette.origin he))
    (congrArg PeriodicLattice.Plaquette.firstAxis he) (congrArg PeriodicLattice.Plaquette.secondAxis he)

def windowBond (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (b : (𝓛 : Set (Link d.spacing))) : ForwardBond d :=
  bond d ⟨b.1, hpos _ b.2⟩
def replaceWindow (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (U : PositiveField d)
    (V : LinkVariables (𝓛 : Set (Link d.spacing))) : PositiveField d := Function.extend (windowBond d hpos) V U

theorem windowBond_injective (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (hL : 𝓛 ⊆ 𝓢)
    (hd : Set.InjOn d.projLink (𝓢 : Set (Link d.spacing))) : Function.Injective (windowBond d hpos) :=
  fun ⦃b⦄ ⦃c⦄ h => Subtype.ext (hd (hL b.2) (hL c.2) (congrArg Subtype.val h))

theorem apply_lift_replace {E : Type*} (ha : 0 < d.spacing) (hL : 𝓛 ⊆ 𝓢) (hS : (𝓢 : Set (Link d.spacing)) ⊆
    positiveLinkSet d.spacing) (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (h : HasNoOppositePairs
    (𝓛 : Set (Link d.spacing))) (hd : Set.InjOn d.projLink (𝓢 : Set (Link d.spacing))) {f : GaugeField d.spacing → E}
    (hf : DependsOnlyOnLinks (𝓢 : Set (Link d.spacing)) f) (U : PositiveField d) (V : LinkVariables
    (𝓛 : Set (Link d.spacing))) : f (lift d (replaceWindow d hpos U V)) = f (overwriteLinks h V (lift d U)) := by
  refine hf _ _ (funext fun b => ?_)
  have hp := hS b.2; have hb := mem_positiveLinks_iff.1 hp
  change lift d (replaceWindow d hpos U V) b.1 = overwriteLinks h V (lift d U) b.1; rw [lift_positive d _ hb]
  by_cases hmem : b.1 ∈ (𝓛 : Set (Link d.spacing))
  · simp only [overwriteLinks, dif_pos hmem]
    exact (windowBond_injective d hpos hL hd).extend_apply V U ⟨b.1, hmem⟩
  · have hr : b.1.opposite ∉ (𝓛 : Set (Link d.spacing)) := fun h' => opposite_notMem_positiveLinks ha hp (hS (hL h'))
    simp only [overwriteLinks, dif_neg hmem, dif_neg hr, lift_positive d U hb]
    refine Function.extend_apply' (f := windowBond d hpos) V U (bond d ⟨b.1, hb⟩) ?_
    exact fun ⟨c, hc⟩ => hmem ((hd (hL c.2) b.2 (congrArg Subtype.val hc) : c.1 = b.1) ▸ c.2)

theorem two_mesh_lt_side : 2 * d.spacing < d.side := by
  have h13 : (13 : ℝ) ≤ d.L := by exact_mod_cast d.isAdmissible.2
  have hL : 1 ≤ (d.L : ℝ) := by linarith
  have hs : d.spacing ≤ 1 := by
    rw [CutoffData.spacing, PeriodicLattice.meshSize, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  change _ < 2 * (d.L : ℝ) ^ (d.m : ℕ); linarith [le_self_pow₀ hL d.m.ne_zero]

/-- A changed edge would lift to a translate touching the window. -/
theorem cost_replace (hsurj : Function.Surjective (face d)) (hfun : ∀ p : ElementaryPlaquette d.spacing,
    DependsOnlyOnLinks (edgesOf p) (fun U : GaugeField d.spacing => faceEnergy U p))
    (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (q : d.PeriodicPlaquette)
    (hout : q ∉ face d '' plaquettesTouching 𝓛) (U : PositiveField d)
    (V : LinkVariables (𝓛 : Set (Link d.spacing))) : cost d (replaceWindow d hpos U V) q = cost d U q := by
  obtain ⟨p, rfl⟩ := hsurj q
  rw [cost_face, cost_face]; refine hfun p _ _ (funext fun b => ?_)
  have hb := mem_positiveLinks_iff.1 b.2.1
  change lift d (replaceWindow d hpos U V) b.1 = lift d U b.1; rw [lift_positive d _ hb, lift_positive d _ hb]
  refine Function.extend_apply' (f := windowBond d hpos) V U (bond d ⟨b.1, hb⟩) ?_; rintro ⟨l, hl⟩
  obtain ⟨v, hv, hvb⟩ := PeriodicFieldDescent.exists_shift_linkMap_eq
    (OneSpacing.meshSize_pos d.toStandingParameters).le (two_mesh_lt_side d) (congrArg Subtype.val hl.symm)
  refine hout ⟨UnitSpacing.shiftedFace p v, ⟨l.1, ⟨mem_positiveLinks_iff.2 (hpos _ l.2), ?_, ?_⟩, Or.inl l.2⟩, ?_⟩
  · rw [UnitSpacing.cornerSet_shiftedFace, ← hvb]; exact ⟨_, b.2.2.1, rfl⟩
  · rw [UnitSpacing.cornerSet_shiftedFace, ← hvb]; exact ⟨_, b.2.2.2, rfl⟩
  · refine PeriodicLattice.Plaquette.ext ?_ rfl rfl; change point d (p.corner + v) = point d p.corner
    apply (TorusCovering.projectPoint_eq_iff _ _).2; rwa [AddSubgroup.coe_add, add_sub_cancel_left]

variable [Finite d.PeriodicPlaquette]
theorem continuous_weight : Continuous (weight d) :=
  (PeriodicLattice.WilsonWeightGaugeInvariance.continuous_boltzmannWeight (L := d.L) (m := d.m)
    (j := ((d.K : ℕ) : ℤ)) d.coupling).comp PeriodicLattice.HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive

/-- The lifted integral in the independent positive-bond coordinates of the cutoff. -/
theorem integral_lift {F : GaugeField d.spacing → ℂ} (hF : Measurable F) : ∫ X,
    F X ∂liftedWilsonMeasure d.L d.m d.K d.coupling = (PeriodicLattice.partitionFunction d.L d.m d.K d.coupling)⁻¹ •
    ∫ U, (weight d U : ℂ) * F (lift d U) ∂ComplexMatrix2.haarPi (ForwardBond d) := by
  have hmeas := (PeriodicLattice.WilsonWeightGaugeInvariance.continuous_boltzmannWeight
    (L := d.L) (m := d.m) (j := ((d.K : ℕ) : ℤ)) d.coupling).measurable
  rw [liftedWilsonMeasure,
    integral_map (measurable_liftField d.L d.m ((d.K : ℕ) : ℤ)).aemeasurable hF.aestronglyMeasurable,
    WilsonIntegration.integral (hmeas.ennreal_ofReal.aemeasurable)]
  unfold PeriodicLattice.productHaarMeasure
  rw [PeriodicLattice.HaarWilsonInvarianceProof.measurableEmbedding_gaugeFieldOfPositive.integral_map]
  simp only [Complex.real_smul, PeriodicLattice.gaugeFieldHaar, weight, lift]

def logDensity (U : PositiveField d) : ℝ := -d.coupling * ∑ᶠ p, cost d U p
theorem logDensity_add_wilsonEnergy (hP : Set.InjOn (face d) (plaquettesTouching 𝓛)) (U : PositiveField d) :
    logDensity d U + wilsonLinkEnergy d.coupling 𝓛 (lift d U) =
      -d.coupling * ∑ᶠ c ∈ (face d '' plaquettesTouching 𝓛)ᶜ, cost d U c := by
  have h := finsum_eq_finsum_mem_add_compl_image (plaquettesTouching 𝓛) (face d) hP
    (cost d U) (fun p => faceEnergy (lift d U) p) (fun p _ => cost_face d U p)
  simp only [logDensity, wilsonLinkEnergy, h]; ring

theorem integral_eq_integral_replace (hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented) (he : Function.Injective
    (windowBond d hpos)) {Ξ : PositiveField d → ℂ} (hΞ : Measurable Ξ) (hb : ∃ C : ℝ, ∀ U, ‖Ξ U‖ ≤ C) : ∫ U,
    Ξ U ∂ComplexMatrix2.haarPi (ForwardBond d) = ∫ U, ∫ V, Ξ (replaceWindow d hpos U V) ∂LinkVariables.haarMeasure
    (𝓛 : Set (Link d.spacing)) ∂ComplexMatrix2.haarPi (ForwardBond d) := by
  obtain ⟨C, hC⟩ := hb
  exact (ProductCoordinates.integral_extend (fun _ => ComplexMatrix2.haarProb) he
    (Integrable.of_bound hΞ.aestronglyMeasurable C (ae_of_all _ hC))).symm

theorem kernelInvariant (hsurj : Function.Surjective (face d)) (hplS : ∀ p : ElementaryPlaquette d.spacing,
    FaceEnergyIsLocalInEdges p) : KernelInvariantInWindow d.toStandingParameters d.coupling := by
  intro 𝓛 𝓢 hLS hS hthick hdiam F hFo hFf
  have ha : 0 < d.spacing := OneSpacing.meshSize_pos d.toStandingParameters
  have hL := Finset.coe_subset.mp hLS
  have hpos : ∀ b ∈ 𝓛, b.IsPositivelyOriented := fun b hb => mem_positiveLinks_iff.1 (hS (hLS hb))
  have hhold := hasNoOppositePairs_of_subset_positiveLinks ha (hLS.trans hS)
  have hfunP (p : ElementaryPlaquette d.spacing) : DependsOnlyOnLinks (edgesOf p)
      (fun U : GaugeField d.spacing => faceEnergy U p) := (hplS p).2.1
  have hside : ∀ p ∈ plaquettesTouching 𝓛, edgesOf p ⊆ (𝓢 : Set (Link d.spacing)) := fun p hp e he => by
    have hp' : p ∈ facesTouching 𝓛 := (CutoffStates.plaquettesTouching_eq_facesTouching ha (hLS.trans hS)) ▸ hp
    exact hthick (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp', (mem_edgesOf_iff_mem_edges ha p e).mp he⟩))
  have hpoint := injective_points d hdiam; have hd := injective_links d hpoint
  have hPinj := injective_faces d hpoint hside
  have hPfin : (plaquettesTouching 𝓛).Finite := Set.Finite.of_finite_image (Set.toFinite _) hPinj
  have hPcb (p : ElementaryPlaquette d.spacing) : Continuous fun U : GaugeField d.spacing => faceEnergy U p :=
    (Complex.continuous_re.comp (hplS p).1.1).congr fun U => by simp
  have hHf : DependsOnlyOnLinks (𝓢 : Set (Link d.spacing)) (wilsonLinkEnergy d.coupling 𝓛) := by
    intro U U' h
    exact congrArg (d.coupling * ·) (finsum_mem_congr rfl fun p hp =>
      hfunP p U U' (funext fun b => congrFun h ⟨b.1, hside p hp b.2⟩))
  have hHloc : Continuous (wilsonLinkEnergy d.coupling 𝓛) := by
    unfold wilsonLinkEnergy; simp_rw [finsum_mem_eq_finite_toFinset_sum _ hPfin]
    exact continuous_const.mul (continuous_finsetSum _ fun p _ => hPcb p)
  have hden := LinkKernels.kernelDenominator_pos (h := hhold) hHloc
  have hGo := LinkKernels.isBoundedObservable_linkKernel (h := hhold) hHloc hFo
  have hGread := LinkKernels.isIndependentOfLinks_linkKernel (h := hhold) (W := wilsonLinkEnergy d.coupling 𝓛) F
  have hGf := LinkKernels.dependsOnlyOnLinks_linkKernel (h := hhold) hHf hFf
  have hwc := continuous_weight d
  have hextm : Measurable (lift d) :=
    (measurable_liftField d.L d.m ((d.K : ℕ) : ℤ)).comp PeriodicLattice.IsometryInvariance.measurable_gaugeFieldOfPositive
  obtain ⟨Cw, hCw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  have hΞm : ∀ Ψ : GaugeField d.spacing → ℂ, Measurable Ψ → Measurable fun U =>
      (weight d U : ℂ) * Ψ (lift d U) := fun Ψ hΨ =>
    (Complex.continuous_ofReal.comp hwc).measurable.mul (hΨ.comp hextm)
  have hΞb : ∀ Ψ : GaugeField d.spacing → ℂ, (∃ C : ℝ, ∀ U, ‖Ψ U‖ ≤ C) → ∃ C : ℝ, ∀ U,
      ‖(weight d U : ℂ) * Ψ (lift d U)‖ ≤ C := by
    rintro Ψ ⟨C, hC⟩; refine ⟨Cw * C, fun U => ?_⟩
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hCw U (Set.mem_univ U)) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hCw U (Set.mem_univ U)))
  have he := windowBond_injective d hpos hL hd
  set G := wilsonLinkKernel d.coupling 𝓛 (hasNoOppositePairs_of_subset_positiveLinks ha (hLS.trans hS)) F
    with hG
  have hGm : Measurable G := hGo.1
  change ∫ X, G X ∂liftedWilsonMeasure d.L d.m d.K d.coupling = ∫ X, F X ∂liftedWilsonMeasure d.L d.m d.K d.coupling
  rw [integral_lift d hGm, integral_lift d hFo.1]; congr 1
  rw [integral_eq_integral_replace d hpos he (hΞm G hGm) (hΞb G hGo.2),
    integral_eq_integral_replace d hpos he (hΞm F hFo.1) (hΞb F hFo.2)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  set X := lift d U with hX; set H := wilsonLinkEnergy d.coupling 𝓛 with hHdef
  have hexp (V : LinkVariables (𝓛 : Set (Link d.spacing))) : ((weight d (replaceWindow d hpos U V) : ℝ) : ℂ) =
    ((Real.exp (logDensity d U + H X) : ℝ) : ℂ) * ((Real.exp (-H (overwriteLinks hhold V X)) : ℝ) : ℂ) := by
    have h₁ := logDensity_add_wilsonEnergy d hPinj (replaceWindow d hpos U V)
    have h₄ : ∑ᶠ c ∈ (face d '' plaquettesTouching 𝓛)ᶜ,
        cost d (replaceWindow d hpos U V) c = ∑ᶠ c ∈ (face d '' plaquettesTouching 𝓛)ᶜ, cost d U c :=
      finsum_mem_congr rfl fun c hc => cost_replace d hsurj hfunP hpos c hc U V
    rw [h₄, ← logDensity_add_wilsonEnergy d hPinj U] at h₁
    have h₁' : logDensity d (replaceWindow d hpos U V) +
        H (lift d (replaceWindow d hpos U V)) = logDensity d U + H X := h₁
    rw [apply_lift_replace d ha hL hS hpos hhold hd hHf U V] at h₁'
    have h₆ : logDensity d (replaceWindow d hpos U V) =
        logDensity d U + H X + -H (overwriteLinks hhold V X) := by linarith
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← h₆]; rfl
  have hGext (V : LinkVariables (𝓛 : Set (Link d.spacing))) : G (lift d (replaceWindow d hpos U V)) = G X :=
    (apply_lift_replace d ha hL hS hpos hhold hd hGf U V).trans (hGread V X)
  have hFext := apply_lift_replace d ha hL hS hpos hhold hd hFf U
  let w := fun V : LinkVariables (𝓛 : Set (Link d.spacing)) => Real.exp (-H (overwriteLinks hhold V X))
  have hmean : ∫ V, w V • F (overwriteLinks hhold V X) ∂LinkVariables.haarMeasure (𝓛 : Set (Link d.spacing)) =
      (∫ V, w V ∂LinkVariables.haarMeasure (𝓛 : Set (Link d.spacing))) • G X := by
    change _ = (kernelDenominator 𝓛 hhold H X : ℝ) • G X
    rw [Complex.real_smul, show G X = kernelNumerator 𝓛 hhold H F X /
      (kernelDenominator 𝓛 hhold H X : ℂ) from rfl, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hden X).ne')]
    exact integral_congr_ae (ae_of_all _ fun V => mul_comm ((w V : ℝ) : ℂ) (F (overwriteLinks hhold V X)))
  simp only [hexp, hGext, hFext]
  simpa only [w, mul_comm _ (Real.exp (logDensity d U + H X)), Complex.real_smul, Complex.ofReal_mul] using!
    (ProductCoordinates.factored_integral (LinkVariables.haarMeasure (𝓛 : Set (Link d.spacing))) w
    (Real.exp (logDensity d U + H X)) (fun V => F (overwriteLinks hhold V X)) (G X) hmean).symm
end YangMills.Construction.InfiniteLattice.CubicCoordinates
