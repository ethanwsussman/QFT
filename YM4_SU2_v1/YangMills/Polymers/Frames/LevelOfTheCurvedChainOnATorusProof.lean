import YangMills.Polymers.Frames.FirstVariationAtAFlatField
import YangMills.Polymers.Frames.TopOfTheCurvedChainOnATorus
import YangMills.Polymers.Frames.ThroughTheMovedChart
import YangMills.Polymers.Chains.SecondVariationOfTheWilsonActionProof
import YangMills.Polymers.CurvesOfFieldsAtOne
import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof

open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
def IsAbelianWithFlux {j : ℕ} (X : imaginaryQuaternions) (g : ℝ) (μ ν : Fin 4) (W : F.GaugeField j) : Prop :=
  (∃ β : F.Site j → Fin 4 → ℝ, ∀ x i, W x i = expUnit (β x i • X)) ∧ ∀ (x : F.Site j) (α α' : Fin 4), α < α' →
      plaquetteHolonomy W (x, α, α') = expUnit ((if α = μ ∧ α' = ν then g else 0) • X)
theorem _root_.YangMills.SharedProofs.expUnit_smul_inv (X : imaginaryQuaternions) (s : ℝ) :
    (expUnit (s • X))⁻¹ = expUnit ((-s) • X) := by
  rw [show (-s) • X = -(s • X) from neg_smul s X, BlockAverages.expUnit_line_neg]

open scoped Quaternion in
theorem bareActionCriticalAtAbelianField {X : imaginaryQuaternions} {g : ℝ} {μ ν : Fin 4}
    (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {W : F.GaugeField 0} (hW : IsAbelianWithFlux X g μ ν W) :
    HasFDerivAt (formComposition (innerBonds (finiteCells F) 0) (wilsonAction (finiteCells F)) W)
      (0 : (↥(innerBonds (finiteCells F) 0) → imaginaryQuaternions) →L[ℝ] ℝ) 0 := by
  classical
  set S : Finset F.Cell := finiteCells F with hS; set B : Finset (F.Site 0 × Fin 4) := innerBonds S 0 with hBdef
  have hT (x : F.Site 0) : x ∈ sitesOfCells S 0 :=
    ColdStepAtMirrorFrames.mem_sitesOfCells_finiteCells hodd hs (Nat.zero_le _) x
  have hB (b : F.Site 0 × Fin 4) : b ∈ B := ChartCoordinates.mem_innerBonds (hT _) (hT _)
  let H := formComposition B (wilsonAction S) W
  have hfd := (WilsonSecondVariation.analyticOnBondSets_wilsonAction S W B).differentiableAt.hasFDerivAt
  suffices hz : fderiv ℝ H 0 = 0 by rw [← hz]; exact hfd
  set ℓ := fderiv ℝ H 0 with hℓ
  have hline (A : ↥B → imaginaryQuaternions) : HasDerivAt (fun τ : ℝ => H (τ • A)) (ℓ A) 0 := by
    simpa only [HasLineDerivAt, zero_add] using! hfd.hasLineDerivAt A
  -- Every partial transport commutes with the flux, so the first variation
  -- for each orientation is an ordinary sum of differences on the torus.
  obtain ⟨⟨β, hβ⟩, hpl⟩ := hW
  have pair (s t : ℝ) (q : ℍ[ℝ]) : (BlockAverages.adjointAction (expUnit (s • X)) q * (expUnit (t • X) : ℍ[ℝ])).re =
      (q * (expUnit (t • X) : ℍ[ℝ])).re := by
    have hc : (expUnit (s • X))⁻¹ * expUnit (t • X) = expUnit (t • X) * (expUnit (s • X))⁻¹ := by
      rw [SharedProofs.expUnit_smul_inv, ← expUnit_line_add, ← expUnit_line_add, add_comm]
    rw [BlockAverages.adjointAction, mul_assoc, ← Submonoid.coe_mul, hc, Submonoid.coe_mul, ← mul_assoc,
      mul_assoc (expUnit (s • X) : ℍ[ℝ]) q, GaugedCriticality.re_conj_unit]
  ext A; show ℓ A = 0
  have hd := WilsonSecondVariation.hasDerivAt_wilsonAction S W (extendByZero A)
  have he (τ : ℝ) : H (τ • A) = wilsonAction S (expRotatedField (fun x i => τ • extendByZero A x i) W) := by
    refine congrArg (wilsonAction S) ?_; funext x i
    simp only [leftTranslate, expRotatedField, extendByZero, dif_pos (hB (x, i)), Pi.smul_apply]
  rw [(hline A).unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)), hS,
    sum_innerPlaquettes_finiteCells hodd hs (Nat.zero_le _), Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨i, k⟩ hik => ?_
  have hshift (u : F.Site 0) (l : Fin 4) (q : ℍ[ℝ]) :
      ∑ x ∈ sitesOfCells (finiteCells F) 0, ((extendByZero A (x + u) l : ℍ[ℝ]) * q).re =
      ∑ x ∈ sitesOfCells (finiteCells F) 0, ((extendByZero A x l : ℍ[ℝ]) * q).re := by
    exact Finset.sum_equiv (Equiv.addRight u) (fun _ => iff_of_true (hT _) (hT _)) (fun _ _ => rfl)
  have flux (x : F.Site 0) := hpl x i k (Finset.mem_filter.1 hik).2
  simp only [flux, linearizedCurl, hβ, SharedProofs.expUnit_smul_inv, ← expUnit_line_add,
    sub_mul, add_mul, Quaternion.re_sub, Quaternion.re_add, pair, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift]
  ring
namespace LinearFlux
open YangMills.Construction.TorusFields
theorem linearFluxAngle_circulation (g : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (φ : (Fin 4 → ℤ) → ℝ)
    (z : Fin 4 → ℤ) (i j : Fin 4) (hij : i < j) :
    linearFluxAngle g μ ν φ z i + linearFluxAngle g μ ν φ (z + Pi.single i 1) j -
        linearFluxAngle g μ ν φ (z + Pi.single j 1) i - linearFluxAngle g μ ν φ z j =
      g * (if i = μ ∧ j = ν then 1 else if i = ν ∧ j = μ then -1 else 0) := by
  have hcomm : z + Pi.single j 1 + Pi.single i 1 = z + Pi.single i 1 + Pi.single j 1 := by abel
  simp only [linearFluxAngle, hcomm]; rcases eq_or_ne j ν with rfl | hj
  · rcases eq_or_ne i μ with rfl | hi
    · simp [hij.ne] <;> ring
    · simp [hij.ne, hi, hi.symm] <;> ring
  · rcases eq_or_ne i ν with rfl | hi
    · have h := (hμν.trans hij).ne
      simp [hj, h, h.symm] <;> ring
    · simp [hj, hi]
theorem plaquetteHolonomy_in_plane {j : ℕ} {U : F.GaugeField j} {X : imaginaryQuaternions} {g : ℝ}
    {μ ν : Fin 4} {φ : (Fin 4 → ℤ) → ℝ} (hU : ∀ z i, U (siteOfCoords j z) i =
    expUnit (linearFluxAngle g μ ν φ z i • X)) (hμν : μ < ν) (z : Fin 4 → ℤ) (α β : Fin 4) (hαβ : α < β) :
    plaquetteHolonomy U (siteOfCoords j z, α, β) = expUnit ((g * planeUnitForm μ ν α β) • X) := by
  simp only [plaquetteHolonomy_eq_four_edges, BlockAverages.unitStep, ← BlockAverages.siteOfCoords_add, hU]
  rw [planeUnitForm, ← linearFluxAngle_circulation g μ ν hμν φ z α β hαβ]
  simp only [SharedProofs.expUnit_smul_inv, ← expUnit_line_add, sub_eq_add_neg]
theorem plaquetteHolonomy_of_linear {j : ℕ} {U : F.GaugeField j} {X : imaginaryQuaternions} {g : ℝ}
    {μ ν : Fin 4} {φ : (Fin 4 → ℤ) → ℝ}
    (hU : ∀ z i, U (siteOfCoords j z) i = expUnit (linearFluxAngle g μ ν φ z i • X)) (hμν : μ < ν)
    (x : F.Site j) (α β : Fin 4) (hαβ : α < β) :
    plaquetteHolonomy U (x, α, β) = expUnit ((if α = μ ∧ β = ν then g else 0) • X) := by
  rw [← BlockAverages.siteOfCoords_siteCoords x, plaquetteHolonomy_in_plane hU hμν _ α β hαβ]
  have hrev : ¬ (α = ν ∧ β = μ) := by rintro ⟨rfl, rfl⟩; exact (not_lt_of_ge hμν.le) hαβ
  by_cases h : α = μ ∧ β = ν <;> simp [planeUnitForm, h, hrev]
theorem plaquetteDefect_of_linear_le {j : ℕ} {U : F.GaugeField j} {X : imaginaryQuaternions}
    (hX : ‖X‖ = 1) {g : ℝ} {μ ν : Fin 4} {φ : (Fin 4 → ℤ) → ℝ}
    (hU : ∀ z i, U (siteOfCoords j z) i = expUnit (linearFluxAngle g μ ν φ z i • X)) (hμν : μ < ν)
    (p : F.Site j × Fin 4 × Fin 4) (hp : p.2.1 < p.2.2) : plaquetteDefect U p ≤ |g| := by
  obtain ⟨x, α, β⟩ := p
  unfold plaquetteDefect; rw [plaquetteHolonomy_of_linear hU hμν x α β hp]
  refine (SharedProofs.norm_expUnit_sub_one_le _).trans ?_
  rw [norm_smul, hX, mul_one, Real.norm_eq_abs]; split_ifs
  · exact le_rfl
  · simp
/-- Restriction to a cubic torus preserves the plaquette curvature of a linear-flux field. -/
theorem isAbelianWithCurvature_of_linearAlong {F : BlockFrame} {level M : ℕ}
    (hper : ∀ i, F.period level i = M) {X : imaginaryQuaternions} {g : ℝ} {μ ν : Fin 4}
    (hμν : μ < ν) {U : F.GaugeField level} (h : IsAbelianLinearAlong X g μ ν U) :
    TorusLumps.IsAbelianWithCurvature X (planeUnitForm μ ν) g (restrictToTorus M U) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨⟨fun x i => linearFluxAngle g μ ν φ (fun k => ((x k).cast : ℤ)) i,
    fun x i => hφ (fun k => ((x k).cast : ℤ)) i⟩, fun x i j hij => ?_⟩
  rw [← FrameTorusAction.toTorusSite_siteOfTorusSite hper x, ← FrameTorusAction.plaquetteHolonomy_eq_holonomy hper]
  exact plaquetteHolonomy_in_plane hφ hμν (fun k => ((x k).cast : ℤ)) i j hij
end LinearFlux

theorem constantCurvatureLevelOnTorus_holds (habelian : ConstantCurvatureChainAbelian) :
    ConstantCurvatureLevelOnTorus := fun F A μ ν n l j M hodd hn h0 hA hμν hl hj hM _ => by
  apply LinearFlux.isAbelianWithCurvature_of_linearAlong hM hμν
  simpa only [levelFlux, hM μ] using (habelian F A μ ν n l hodd hn h0 hA hμν hl j hj).1
theorem constantCurvatureTopOnTorus_of_abelian (habelian : ConstantCurvatureChainAbelian) :
    ConstantCurvatureTopOnTorus := fun F X μ ν n l hodd hn h₀ hX hμν hl =>
  constantCurvatureLevelOnTorus_holds habelian F X μ ν n l F.top n hodd hn h₀ hX hμν hl le_rfl
    (fun i => by simp [BlockFrame.period, hn]) h₀
open scoped Classical
private abbrev LatticePoint : Type := Fin 4 → ℤ
private theorem minimal_of_critical_chart (hjet : MinimalOfCriticalJet) (hchart : LinearFieldChartGauge)
    (hgauge : MinimalActionGaugeInvariant)
    {a : ℝ} {L : ℕ} {c : ColdChainParameters} (ha : 1 ≤ a) (hc : c.Admissible a L) {s₁ γ₀ : ℝ} (hs₁ : 0 < s₁)
    (hs₁σ : s₁ ≤ c.σA) (hγ₀ : 0 < γ₀) (hγs : γ₀ < s₁) (hγρ : γ₀ ≤ c.ρA)
    (hbig : 9 * γ₀ + 4 * (c.N 0 * s₁) < c.σA) (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4) (n : ℕ)
    (hodd : Odd F.blockSide)
    (hFL : F.blockSide = L) (hn : ∀ i, F.extent i = n) (h64 : 64 ≤ n) (hX : ‖X‖ = 1) (hμν : μ < ν) {g : ℝ}
    (hg : (F.blockSide : ℝ) ^ 2 * |g| ≤ γ₀) (U : F.GaugeField F.depth) (V : F.GaugeField F.top)
    (U₀ : F.GaugeField 0) (hpair : IsAbelianLinearPair X g μ ν U V) (hfit : ∀ c, blockFit U V c = 0)
    (hcr : ∀ γ : F.Site F.depth → UnitQuaternion, (∀ x, ∃ β : ℝ, γ x = expUnit (β • X)) → |g| ≤ γ₀ →
      HasFDerivAt (formComposition (innerBonds (finiteCells F) F.depth)
          (minimalAction a (finiteCells F) F.depth) (BlockAverages.gaugeTransform γ U))
        (0 : (↥(innerBonds (finiteCells F) F.depth) → imaginaryQuaternions) →L[ℝ] ℝ) 0 ∧
        minimalAction a (finiteCells F) F.depth U = minimalAction a (finiteCells F) 0 U₀) :
    (∀ W' : F.GaugeField F.depth,
        blockEnergy a (finiteCells F) F.depth U V ≤ blockEnergy a (finiteCells F) F.depth W' V) ∧
      minimalAction a (finiteCells F) F.top V = minimalAction a (finiteCells F) F.depth U ∧
      minimalAction a (finiteCells F) F.top V = minimalAction a (finiteCells F) 0 U₀ := by
  set S := finiteCells F with hS
  have hside : ∀ i, 0 < F.extent i := fun i => by rw [hn]; omega
  have hL1 : (1 : ℝ) ≤ (F.blockSide : ℝ) := by exact_mod_cast hodd.pos
  have hg1 : |g| ≤ γ₀ := by nlinarith [(show (1 : ℝ) ≤ (F.blockSide : ℝ) ^ 2 by nlinarith), abs_nonneg g]
  obtain ⟨φ, hU, hV⟩ := hpair
  obtain ⟨γ, w₀, hγ1, hγb, hgeq, htree, hw₀⟩ := hchart F X g μ ν n hodd hn (by omega) hX hμν U V ⟨φ, hU, hV⟩
  have hfield : chartedField w₀ V = BlockAverages.gaugeTransform γ U := (funext fun x => funext (hgeq x)).symm
  have hw₀' (x i) : ‖w₀ x i‖ ≤ γ₀ := (hw₀ x i).trans hg
  have hcoldV : IsSmallCurvature s₁ V := fun p hp => by
    have h1 := LinearFlux.plaquetteDefect_of_linear_le hX hV hμν p hp
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ 2)] at h1; linarith
  have hchain : IsBlockTorus L F := ⟨hFL, n, h64, hn⟩
  have cl := hc.estimates F s₁ V hchain hs₁ hs₁σ hcoldV
  obtain ⟨w₁, hw₁, _, _⟩ := cl.minimizer
  have hN : 0 < c.N 0 := hc.positivity.2.2.2.2.2.1 0
  have hbond : ∀ b : F.Site F.depth × Fin 4, b ∈ innerBonds S F.depth :=
    FrameTorusAction.mem_innerBonds_of_all_sites (mem_sitesOfCells_finiteCells hodd hside F.depth_le_top)
  have hoff₀ (b) (hb : b ∉ chordBonds S) : w₀ b.1 b.2 = 0 := by
    apply htree; exact Decidable.byContradiction fun ht => hb (Finset.mem_filter.2 ⟨hbond b, ht⟩)
  have hw₁b (x) (i) : ‖w₁ x i‖ ≤ c.N 0 * s₁ := by
    exact (hw₁.norm_coordinate_le (le_min (hγ₀.le.trans hγρ) (by positivity)) (x, i)).trans (min_le_right _ _)
  have hseg (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : (∀ b ∈ chordBonds S, ‖w₀ b.1 b.2 + τ • (w₁ b.1 b.2 - w₀ b.1 b.2)‖ ≤
    c.ρA) ∧ IsCold S F.depth c.σA (chartedField (fun x i => w₀ x i + τ • (w₁ x i - w₀ x i)) V) := by
    constructor <;> intro p hp
    · have e₀ := (hw₀' p.1 p.2).trans hγρ
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (convex_closedBall (0 : imaginaryQuaternions) c.ρA).add_smul_sub_mem
          (x := w₀ p.1 p.2) (y := w₁ p.1 p.2) (t := τ)
          (by simpa using e₀) (by simpa using ((hw₁.2.1 p hp).trans (min_le_left _ _))) ⟨h0, h1⟩
    · have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.1 hp).2.1
      have hfieldClose := ChartOverTop.chartedField_dist_le (fun x i => w₀ x i + τ • (w₁ x i - w₀ x i)) w₀ V
        (c.N 0 * s₁ + γ₀) (fun x i => by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
            ((norm_sub_le _ _).trans (add_le_add (hw₁b x i) (hw₀' x i)))) (by positivity)
      have hclose := ChartOverTop.plaquetteDefect_le_add hfieldClose (by positivity) p
      rw [hfield, GaugeFixing.plaquetteDefect_gaugeTransform] at hclose
      nlinarith [LinearFlux.plaquetteDefect_of_linear_le hX hU hμν p hlt]
  have hfits : ∀ c' ∈ innerBonds S F.top, blockFit (chartedField w₀ V) V c' = 0 := fun c' _ => by
    have := GaugeCovariance.blockFit_gaugeTransform F.depth (by simp [BlockFrame.top])
      γ (fun _ => 1) U V c' (by rw [GaugeFixing.refineSite_eq_cellCentre, hγ1])
        (by rw [GaugeFixing.refineSite_eq_cellCentre, hγ1])
    rw [GaugedCriticality.gaugeTransform_one] at this; rw [hfield, this, hfit]
  obtain ⟨hcrit, hbase⟩ := hcr γ hγb hg1; rw [← hfield] at hcrit
  have ha0 : 0 ≤ a := by linarith
  have hkey := hjet F a c.lam c.ρA c.σA S V w₀ w₁ ha0 hc.positivity.2.2.1 hbond cl.hessian hoff₀ hw₁.1 hseg hfits hcrit
  have hEU : blockEnergy a S F.depth U V = minimalAction a S F.depth U := by
    rw [blockEnergy, Finset.sum_eq_zero (fun c' _ => hfit c'), mul_zero, add_zero]
  have hE0 : blockEnergy a S F.depth (chartedField w₀ V) V = minimalAction a S F.depth U := by
    rw [blockEnergy, Finset.sum_eq_zero hfits, mul_zero, add_zero, hfield]
    exact hgauge F a S F.depth (by simp [BlockFrame.top]) hodd.pos γ U
  have hmin (W' : F.GaugeField F.depth) : blockEnergy a S F.depth U V ≤ blockEnergy a S F.depth W' V := by
    rw [hEU, ← hE0]; exact hkey.trans (hw₁.2.2 W')
  obtain ⟨W, he, hW⟩ := (BlockAverages.minimalChainExistence F a S ha0).2.2.1 F.depth V
  have htop := he.symm.trans ((le_antisymm (hW U) (hmin W)).trans hEU); exact ⟨hmin, htop, htop.trans hbase⟩
private theorem transferField_constantCurvatureChain {F G : BlockFrame} {K : ℕ}
    (h : SharePeriods F G K) (X : imaginaryQuaternions) (μ ν : Fin 4) (l : ℕ) :
    ∀ j, j ≤ K → transferField G (constantCurvatureChain F X μ ν l j) = constantCurvatureChain G X μ ν l j := by
  intro j
  induction j with
  | zero =>
    intro _; funext x i
    have hc : siteCoords (transferSite F x) = siteCoords x :=
      FrameTorusAction.siteCoords_transferSite (h.symm.period_eq 0 (Nat.zero_le _)) x
    have hp : F.period 0 μ = G.period 0 μ := h.period_eq 0 (Nat.zero_le _) μ
    show constantCurvatureField F X μ ν l (transferSite F x) i = constantCurvatureField G X μ ν l x i
    unfold constantCurvatureField finestSide; dsimp only; simp only [hc, hp]
  | succ j ih =>
    intro hj; funext x i
    show polarUnit (BlockAverages.contourAverage (constantCurvatureChain F X μ ν l j) (transferSite F x, i)) =
      polarUnit (BlockAverages.contourAverage (constantCurvatureChain G X μ ν l j) (x, i))
    rw [← ih (by omega)]; congr 1
    exact (FrameTorusAction.contourAverage_transferField h.blockSide_eq
      (h.symm.period_eq j (by omega)) (h.symm.period_eq (j + 1) hj)
      (constantCurvatureChain F X μ ν l j) (x, i)).symm
private theorem isAbelianWithFlux_gaugeTransform {j : ℕ} {U : F.GaugeField j} {X : imaginaryQuaternions} {g : ℝ} {μ ν : Fin 4}
    {φ : LatticePoint → ℝ}
    (hU : ∀ z i, U (siteOfCoords j z) i = expUnit (linearFluxAngle g μ ν φ z i • X)) (hμν : μ < ν)
    {γ : F.Site j → UnitQuaternion}
    (hγ : ∀ x, ∃ β : ℝ, γ x = expUnit (β • X)) : IsAbelianWithFlux X g μ ν (_root_.YangMills.Construction.BlockAverages.gaugeTransform γ U) := by
  choose β hβ using hγ
  refine ⟨?_, @fun x α α' hα => ?_⟩
  · refine ⟨fun x i => β x + linearFluxAngle g μ ν φ (siteCoords x) i + - β (x + unitStep j i), fun x i => ?_⟩
    unfold BlockAverages.gaugeTransform
    rw [(show U x i = expUnit (linearFluxAngle g μ ν φ (siteCoords x) i • X) from by
      conv_lhs => rw [← BlockAverages.siteOfCoords_siteCoords x]
      exact hU _ i), hβ, hβ, SharedProofs.expUnit_smul_inv, ← expUnit_line_add, ← expUnit_line_add]
  · rw [GaugeCovariance.plaquetteHolonomy_gaugeTransform]
    dsimp only
    rw [LinearFlux.plaquetteHolonomy_of_linear hU hμν x α α' hα,
      hβ, SharedProofs.expUnit_smul_inv, ← expUnit_line_add, ← expUnit_line_add]
    congr 2; ring
private theorem wilsonAction_of_linear {U : F.GaugeField 0} {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {g : ℝ}
    {μ ν : Fin 4} {φ : LatticePoint → ℝ} (hU : ∀ z i, U (siteOfCoords 0 z) i = expUnit
    (linearFluxAngle g μ ν φ z i • X)) (hμν : μ < ν) (hodd : Odd F.blockSide) {M : ℕ} (hM : ∀ i, F.period 0 i = M)
    (hM0 : 0 < M) (hs : ∀ i, 0 < F.extent i) : wilsonAction (finiteCells F) U = (M : ℝ) ^ 4 * (1 - Real.cos g) := by
  set S := finiteCells F with hS
  have hT (x : F.Site 0) : x ∈ sitesOfCells S 0 :=
    ColdStepAtMirrorFrames.mem_sitesOfCells_finiteCells hodd hs (Nat.zero_le _) x
  have hP := FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites hT
  have hval : ∀ p ∈ innerPlaquettes S 0, 1 - ((plaquetteHolonomy U p : UnitQuaternion) : Quaternion ℝ).re =
      if p.2.1 = μ ∧ p.2.2 = ν then 1 - Real.cos g else 0 := by
    rintro ⟨x, α, β⟩ hp
    rw [LinearFlux.plaquetteHolonomy_of_linear hU hμν x α β ((hP _).1 hp),
      SharedEstimates.re_expUnit, norm_smul, hX, mul_one, Real.norm_eq_abs, Real.cos_abs]
    dsimp only
    split_ifs <;> simp
  unfold wilsonAction; rw [Finset.sum_congr rfl hval, ← Finset.sum_filter]
  have hfil : (innerPlaquettes S 0).filter (fun p => p.2.1 = μ ∧ p.2.2 = ν) =
      (sitesOfCells S 0).image (fun x => ((x, μ, ν) : F.Site 0 × Fin 4 × Fin 4)) := by
    ext p; rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨p.1, hT _, by rw [← h1, ← h2]⟩, ?_⟩
    · rintro ⟨x, _, rfl⟩; exact ⟨(hP _).2 hμν, rfl, rfl⟩
  rw [hfil, Finset.sum_const, Finset.card_image_of_injective _
    (by intro x y h; exact (Prod.ext_iff.1 h).1), nsmul_eq_mul]
  congr 1
  have hne : ∀ i, NeZero (F.period 0 i) := fun i => ⟨by rw [hM]; exact hM0.ne'⟩
  rw [(Finset.eq_univ_of_forall hT : sitesOfCells S 0 = Finset.univ), Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, hM, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast; rfl
private theorem curvature_fit (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4) (l j : ℕ)
    (c : F.Site (j + 1) × Fin 4) :
    blockFit (constantCurvatureChain F X μ ν l j) (constantCurvatureChain F X μ ν l (j + 1)) c = 0 := by
  rw [blockFit, constantCurvatureChain, ChartFits.re_mul_unit_inv, mul_inv_cancel]; simp [Quaternion.re_one]
theorem constantCurvatureMinimalAction_holds (habel : ConstantCurvatureChainAbelian) (hgauge : MinimalActionGaugeInvariant)
    (hchart : LinearFieldChartGauge) (hjet : MinimalOfCriticalJet) (hzero : CriticalAtExactFit) :
    ConstantCurvatureMinimalAction := by
  intro a L c ha hodd hc; have hρ : 0 < c.ρA := hc.classical.1.1
  have hσ : 0 < c.σA := hc.positivity.2.2.2.1
  have hN : 0 < c.N 0 := hc.positivity.2.2.2.2.2.1 0; let s₁ : ℝ := c.σA / (8 * (c.N 0 + 1))
  have hs₁ : 0 < s₁ := by unfold s₁; positivity
  have hs : s₁ * (8 * (c.N 0 + 1)) = c.σA := div_mul_cancel₀ _ (by positivity)
  have hs₁σ : s₁ ≤ c.σA := by nlinarith
  let γ₀ := min (min 1 c.ρA) (s₁ / 2); have hγ₀ : 0 < γ₀ := lt_min (lt_min one_pos hρ) (half_pos hs₁)
  have hγ1 : γ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγρ : γ₀ ≤ c.ρA := (min_le_left _ _).trans (min_le_right _ _)
  have hγhalf : γ₀ ≤ s₁ / 2 := min_le_right _ _; have hγs := hγhalf.trans_lt (half_lt_self hs₁)
  have hbig : 9 * γ₀ + 4 * (c.N 0 * s₁) < c.σA := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  refine ⟨γ₀, hγ₀, fun F X μ ν n l hFL hn h64 hX hμν hl => ?_⟩
  -- Peeling off a level multiplies the extent by L and preserves the period
  -- on every remaining level. The flux label and direction stay fixed.
  have key : ∀ t m : ℕ, 64 ≤ m → 2 * Real.pi * l / (m : ℝ) ^ 2 ≤ γ₀ →
      let G : BlockFrame := ⟨L, t, fun _ => m⟩
      let B j := constantCurvatureChain G X μ ν l j
      let E j := minimalAction a (finiteCells G) j (B j)
      (∀ W : G.GaugeField G.depth, blockEnergy a (finiteCells G) G.depth (B G.depth) (B G.top) ≤
          blockEnergy a (finiteCells G) G.depth W (B G.top)) ∧
      E G.top = E G.depth ∧ E G.top = E 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro m hm64 hm G B E; have hm0 : 0 < m := by omega
      have hLpos := hodd.pos; have hG : 0 < G.blockSide := hLpos
      have hmG : ∀ i, G.extent i = m := fun _ => rfl
      have hflux : (G.blockSide : ℝ) ^ 2 * |levelFlux G μ l G.depth| ≤ γ₀ := by
        rw [levelFlux, G.depth_period_eq_extent_mul_side, hmG, abs_of_nonneg (by positivity)]
        refine le_trans (le_of_eq ?_) hm; push_cast; field_simp
      have hpair := (habel G X μ ν m l hodd hmG hm0 hX hμν (hm.trans hγ1) G.depth G.depth_le_top).2 (Nat.lt_succ_self _)
      refine minimal_of_critical_chart hjet hchart hgauge ha hc hs₁ hs₁σ hγ₀ hγs hγρ hbig G X μ ν m
        hodd rfl hmG hm64 hX hμν hflux _ _ (B 0) hpair (curvature_fit G X μ ν l G.depth) ?_
      intro γ hγb hg; obtain ⟨φ, hU, _⟩ := hpair
      cases t with
      | zero =>
        exact ⟨bareActionCriticalAtAbelianField (F := G) hodd (fun _ => hm0)
          (isAbelianWithFlux_gaugeTransform (F := G) (j := 0) hU hμν hγb), rfl⟩
      | succ k =>
        let H : BlockFrame := ⟨L, k, fun _ => m * L⟩
        have hper : SharePeriods G H (k + 1) := sharePeriods_lowerFrame (j := k) (ext := fun _ => m) hodd (fun _ => hm0)
        have h64' : 64 ≤ m * L := hm64.trans (Nat.le_mul_of_pos_right m hLpos)
        have hl' : 2 * Real.pi * l / ((m * L : ℕ) : ℝ) ^ 2 ≤ γ₀ := by
          rw [levelFlux, G.depth_period_eq_extent_mul_side, hmG, abs_of_nonneg (by positivity)] at hg; exact hg
        obtain ⟨-, hstep, hbase⟩ := ih k (Nat.lt_succ_self k) (m * L) h64' hl'
        have transfer (j) (hj : j ≤ k + 1) : E j =
            minimalAction a (finiteCells H) j (constantCurvatureChain H X μ ν l j) := by
          refine ((minimalActionTransfer G H (k + 1) a hper).1 j (B j) hj).trans ?_
          exact congrArg (minimalAction a (finiteCells H) j) (transferField_constantCurvatureChain hper X μ ν l j hj)
        refine ⟨?_, (transfer _ le_rfl).trans (hbase.trans (transfer 0 (Nat.zero_le _)).symm)⟩
        have hinj := GaugeCovariance.refineSite_injective (F := G) k hper.le_top_left hLpos
        let γ' : G.Site k → UnitQuaternion := Function.extend (BlockAverages.refineSite (F := G) (j := k)) γ 1
        have hγ' (y) : γ' (BlockAverages.refineSite y) = γ y := hinj.extend_apply _ _ _
        let W := BlockAverages.gaugeTransform (F := G) (j := k + 1) γ (B (k + 1))
        have hcold : IsSmallCurvature s₁ (transferField H W) := by
          apply isSmallCurvature_transferField hper; intro p hlt
          unfold W; rw [GaugeFixing.plaquetteDefect_gaugeTransform]
          exact (LinearFlux.plaquetteDefect_of_linear_le (F := G) (j := k + 1) hX hU hμν p hlt).trans_lt (hg.trans_lt hγs)
        have cl := hc.estimates H s₁ (transferField H W) ⟨rfl, m * L, h64', fun _ => rfl⟩ hs₁ hs₁σ hcold
        refine hzero G a (finiteCells G) k (BlockAverages.gaugeTransform γ' (B k)) W ha0
          (fun _ b X => (minimalAction_analyticAt_transfer hper W cl.cellShares.1 b X).contDiffAt) ?_ ?_
        · unfold W
          rw [hgauge G a _ (k + 1) hper.le_top_left hLpos, hgauge G a _ k (Nat.le_of_succ_le hper.le_top_left) hLpos]
          exact (transfer _ le_rfl).trans (hstep.trans (transfer k (Nat.le_succ _)).symm)
        · intro b; unfold W
          rw [GaugeCovariance.blockFit_gaugeTransform k hper.le_top_left γ' γ _ _ b (hγ' _) (hγ' _)]
          exact curvature_fit G X μ ν l k b
  have hoddF : Odd F.blockSide := hFL ▸ hodd; have hn0 : 0 < n := by omega
  have hLpos : 0 < F.blockSide := hoddF.pos
  have hframe : (⟨L, F.depth, fun _ => n⟩ : BlockFrame) = F :=
    congrArg₂ (fun L' side => BlockFrame.mk L' F.depth side) hFL.symm (funext hn).symm
  have h := key F.depth n h64 hl; rw [hframe] at h
  obtain ⟨hmin, _, hbase⟩ := h; refine ⟨hmin, hbase.trans ?_⟩
  obtain ⟨φ, hU⟩ := (habel F X μ ν n l hoddF hn hn0 hX hμν (hl.trans hγ1) 0 (Nat.zero_le _)).1
  have hM (i) : F.period 0 i = n * F.blockSide ^ F.top := by rw [BlockFrame.period, hn]; simp
  have hv := wilsonAction_of_linear hX hU hμν hoddF hM (by positivity) (fun i => by rw [hn]; exact hn0)
  show wilsonAction (finiteCells F) (constantCurvatureChain F X μ ν l 0) = _
  rw [hv]; unfold levelFlux
  rw [hM μ, hFL]; push_cast; rfl
end YangMills.Construction.ColdStepAtMirrorFrames
