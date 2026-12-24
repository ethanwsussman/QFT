import YangMills.Polymers.Chains.RatesOfTheTerms
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.LeastQuarticGauge
open BlockAverages LatticeFractionalIntegration
-- Group
def distOne (g : UnitQuaternion) : ℝ := ‖(g : ℍ[ℝ]) - 1‖
theorem distOne_nonneg (g : UnitQuaternion) : 0 ≤ distOne g := norm_nonneg _
theorem distOne_one : distOne 1 = 0 := by simp [distOne]
theorem distOne_mul_le (g h : UnitQuaternion) : distOne (g * h) ≤ distOne g + distOne h := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_mul_sub_one_le
theorem distOne_inv (g : UnitQuaternion) : distOne g⁻¹ = distOne g := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_inv_sub_one
theorem distOne_conj (a g : UnitQuaternion) : distOne (a * g * a⁻¹) = distOne g := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_conj_sub_one
theorem latticePlaquette_gaugeTransform (γ : Lattice4 → UnitQuaternion)
    (X : Lattice4 → Fin 4 → UnitQuaternion) (y : Lattice4) (μ ν : Fin 4) :
    latticePlaquette (latticeGaugeTransform γ X) y μ ν = γ y * latticePlaquette X y μ ν * (γ y)⁻¹ := by
  simp only [latticePlaquette, latticeGaugeTransform, mul_inv_rev, inv_inv]
  rw [show y + basisVector μ + basisVector ν = y + basisVector ν + basisVector μ by abel]; group
-- Growth
structure LayerStep (P' P'' : Finset Lattice4) (i : Fin 4) : Prop where
  subset : P' ⊆ P''
  newShift : ∀ x ∈ P'', x ∉ P' → x + basisVector i ∈ P'
  oldShift : ∀ y ∈ P', ∀ j, y + basisVector j ∈ P'' → y + basisVector j ∈ P'
  newSide : ∀ x ∈ P'', x ∉ P' → ∀ j, j ≠ i → x + basisVector j ∉ P'
def quarticSum (P : Finset Lattice4) (Y : Lattice4 → Fin 4 → UnitQuaternion) : ℝ :=
  ∑ b ∈ bondsOf P, distOne (Y b.1 b.2) ^ 4
def plaquetteEnergy (P : Finset Lattice4) (Y : Lattice4 → Fin 4 → UnitQuaternion) : ℝ :=
  ∑ p ∈ orientedPlaquettesOf P, distOne (latticePlaquette Y p.1 p.2.1 p.2.2) ^ 2
theorem mem_bondsOf {P : Finset Lattice4} {b : Lattice4 × Fin 4} :
    b ∈ bondsOf P ↔ b.1 ∈ P ∧ b.1 + basisVector b.2 ∈ P := by simp [bondsOf]
theorem mem_orientedPlaquettesOf {P : Finset Lattice4} {p : Lattice4 × Fin 4 × Fin 4} :
    p ∈ orientedPlaquettesOf P ↔ p.1 ∈ P ∧ p.2.1 ≠ p.2.2 ∧ p.1 + basisVector p.2.1 ∈ P ∧
      p.1 + basisVector p.2.2 ∈ P ∧ p.1 + basisVector p.2.1 + basisVector p.2.2 ∈ P := by
  simp [orientedPlaquettesOf]
theorem plaquetteEnergy_gaugeTransform (P : Finset Lattice4) (γ : Lattice4 → UnitQuaternion)
    (X : Lattice4 → Fin 4 → UnitQuaternion) : plaquetteEnergy P (latticeGaugeTransform γ X) = plaquetteEnergy P X := by
  refine Finset.sum_congr rfl fun p _ => ?_; rw [latticePlaquette_gaugeTransform, distOne_conj]
theorem plaquetteEnergy_mono {P' P'' : Finset Lattice4} (h : P' ⊆ P'')
    (Y : Lattice4 → Fin 4 → UnitQuaternion) : plaquetteEnergy P' Y ≤ plaquetteEnergy P'' Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp; rw [mem_orientedPlaquettesOf] at hp ⊢
    exact ⟨h hp.1, hp.2.1, h hp.2.2.1, h hp.2.2.2.1, h hp.2.2.2.2⟩
  · exact fun p _ _ => by positivity
theorem sum_pow_four_le_sq_sum (A : Finset (Lattice4 × Fin 4 × Fin 4)) (f : Lattice4 × Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ A, f p ^ 4 ≤ (∑ p ∈ A, f p ^ 2) ^ 2 := by
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := A) (f := fun p => f p ^ 2) (fun _ _ => sq_nonneg _)
-- Extension
theorem sum_comp_le_of_injOn {α β : Type} [DecidableEq β] (T : Finset α) (φ : α → β) (B : Finset β)
    (f : β → ℝ) (hf : ∀ u, 0 ≤ f u) (hinj : Set.InjOn φ T) (hin : ∀ a ∈ T, f (φ a) ≠ 0 → φ a ∈ B) :
    ∑ a ∈ T, f (φ a) ≤ ∑ u ∈ B, f u := by
  rw [← Finset.sum_filter_ne_zero]
  refine FinitePowerEstimates.sum_comp_le_of_injOn (T := φ) (g := f)
    (fun _ ha _ hb he => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he) ?_ (fun u _ => hf u)
  exact fun a ha => hin a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
def layerGauge (P' : Finset Lattice4) (i : Fin 4) (γ : Lattice4 → UnitQuaternion)
    (X : Lattice4 → Fin 4 → UnitQuaternion) : Lattice4 → UnitQuaternion := by
  classical exact fun x => if x ∈ P' then γ x else γ (x + basisVector i) * (X x i)⁻¹
theorem exists_layer_gauge {P' P'' : Finset Lattice4} {i : Fin 4} (hG : LayerStep P' P'' i)
    (γ : Lattice4 → UnitQuaternion) (X : Lattice4 → Fin 4 → UnitQuaternion) :
    ∃ γ'' : Lattice4 → UnitQuaternion, quarticSum P'' (latticeGaugeTransform γ'' X) ≤
      9 * quarticSum P' (latticeGaugeTransform γ X) + 8 * plaquetteEnergy P'' X ^ 2 := by
  refine ⟨layerGauge P' i γ X, ?_⟩
  set γ'' := layerGauge P' i γ X with hγ''; set Y := latticeGaugeTransform γ'' X with hY
  set Y' := latticeGaugeTransform γ X with hY'
  have hold : ∀ x, x ∈ P' → γ'' x = γ x := fun x hx => if_pos hx
  have hnew : ∀ x, x ∉ P' → γ'' x = γ (x + basisVector i) * (X x i)⁻¹ := fun x hx => if_neg hx
  have hYY' (b) (hb : b ∈ bondsOf P') : Y b.1 b.2 = Y' b.1 b.2 := by
    obtain ⟨h1, h2⟩ := mem_bondsOf.1 hb; simp only [hold _ h1, hold _ h2, hY, hY', latticeGaugeTransform]
  have hone (x) (hx : x ∈ P'') (hx' : x ∉ P') : Y x i = 1 := by
    simp only [hY, latticeGaugeTransform]
    rw [hnew x hx', hold _ (hG.newShift x hx hx')]; group
  have hsubB : bondsOf P' ⊆ bondsOf P'' := fun {b} hb => by
    obtain ⟨h1, h2⟩ := mem_bondsOf.1 hb; exact mem_bondsOf.2 ⟨hG.subset h1, hG.subset h2⟩
  set NB := bondsOf P'' \ bondsOf P' with hNB
  have hNBnew : ∀ b ∈ NB, b.1 ∉ P' := fun b hb h1 =>
    match Finset.mem_sdiff.1 hb with | ⟨h2, h3⟩ => h3 (mem_bondsOf.2 ⟨h1, hG.oldShift _ h1 _ (mem_bondsOf.1 h2).2⟩)
  set pa : Lattice4 × Fin 4 → Lattice4 × Fin 4 × Fin 4 := fun b => (b.1, b.2, i) with hpa
  set pb : Lattice4 × Fin 4 → Lattice4 × Fin 4 := fun b => (b.1 + basisVector i, b.2) with hpb
  set fa : Lattice4 × Fin 4 × Fin 4 → ℝ := fun p => distOne (latticePlaquette Y p.1 p.2.1 p.2.2) with hfa
  set fb : Lattice4 × Fin 4 → ℝ := fun b => distOne (Y b.1 b.2) with hfb
  set NB' := NB.filter fun b => b.2 ≠ i with hNB'
  have hfacts (b) (hb : b ∈ NB') : b.1 ∈ P'' ∧ b.1 ∉ P' ∧ b.2 ≠ i ∧ b.1 + basisVector b.2 ∈ P'' ∧
      b.1 + basisVector i ∈ P' ∧ b.1 + basisVector b.2 + basisVector i ∈ P' := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
    obtain ⟨h3, h4⟩ := mem_bondsOf.1 (Finset.mem_sdiff.1 h1).1
    have h5 := hNBnew b h1
    exact ⟨h3, h5, h2, h4, hG.newShift _ h3 h5, hG.newShift _ h4 (hG.newSide _ h3 h5 _ h2)⟩
  -- Both endpoints of a tangential bond lie on the new face. The two
  -- normal edges are therefore fixed by the same gauge prescription.
  have hNBsum : ∑ b ∈ NB, fb b ^ 4 ≤ 8 * (∑ b ∈ NB', fa (pa b) ^ 4 + ∑ b ∈ NB', fb (pb b) ^ 4) := by
    have e : ∑ b ∈ NB', fb b ^ 4 = ∑ b ∈ NB, fb b ^ 4 := by
      apply Finset.sum_filter_of_ne; intro b hb hne heq; apply hne
      simp only [hfb, heq, hone _ ((mem_bondsOf.1 (Finset.mem_sdiff.1 hb).1).1) (hNBnew b hb), distOne_one]
      norm_num
    rw [← e, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨hx, hn, hj, hx', -, -⟩ := hfacts b hb
    have hform : Y b.1 b.2 = latticePlaquette Y b.1 b.2 i * Y (b.1 + basisVector i) b.2 := by
      rw [latticePlaquette, hone _ hx hn, hone _ hx' (hG.newSide _ hx hn _ hj)]; group
    have hterm : fb b ≤ fa (pa b) + fb (pb b) := by unfold fb; exact hform.symm ▸ distOne_mul_le _ _
    exact (pow_le_pow_left₀ (distOne_nonneg _) hterm 4).trans GeneratorMeans.add_pow_four_le_eight_mul
  have hA : ∑ b ∈ NB', fa (pa b) ^ 4 ≤ plaquetteEnergy P'' X ^ 2 := by
    refine (plaquetteEnergy_gaugeTransform P'' γ'' X) ▸ le_trans ?_ (sum_pow_four_le_sq_sum _ fa)
    refine FinitePowerEstimates.sum_comp_le_of_injOn (T := pa) (g := fun p => fa p ^ 4)
      ?_ ?_ (fun _ _ => by positivity)
    · intro a _ b _ h
      simpa only [hpa, Prod.mk.eta] using congrArg (fun p : Lattice4 × Fin 4 × Fin 4 => (p.1, p.2.1)) h
    · intro b hb; obtain ⟨h1, -, h3, h4, h5, h6⟩ := hfacts b hb
      exact mem_orientedPlaquettesOf.2 ⟨h1, h3, h4, hG.subset h5, hG.subset h6⟩
  have hquart : ∑ u ∈ bondsOf P', fb u ^ 4 = quarticSum P' Y' :=
    Finset.sum_congr rfl fun u hu => by simp only [hfb, hYY' u hu]
  have hB : ∑ b ∈ NB', fb (pb b) ^ 4 ≤ quarticSum P' Y' := by
    rw [← hquart]
    refine FinitePowerEstimates.sum_comp_le_of_injOn (T := pb) (g := fun u => fb u ^ 4)
      ?_ ?_ (fun _ _ => by positivity)
    · intro a _ b _ h
      simpa only [hpb, add_sub_cancel_right, Prod.mk.eta] using
        congrArg (fun p : Lattice4 × Fin 4 => (p.1 - basisVector i, p.2)) h
    · intro b hb; obtain ⟨-, -, -, -, h5, h6⟩ := hfacts b hb
      refine mem_bondsOf.2 ⟨h5, ?_⟩; simpa only [hpb, add_right_comm b.1 (basisVector i)] using h6
  change ∑ u ∈ bondsOf P'', fb u ^ 4 ≤ _
  rw [← Finset.sum_sdiff hsubB, hquart, ← hNB]; linarith
-- Calculus
theorem distOne_sq (g : UnitQuaternion) : distOne g ^ 2 = 2 - 2 * (g : ℍ[ℝ]).re := by apply GaugeFixing.norm_coe_sub_one_sq
theorem norm_im_sq_unit (g : UnitQuaternion) : ‖(g : ℍ[ℝ]).im‖ ^ 2 = distOne g ^ 2 * (1 - distOne g ^ 2 / 4) := by
  have h := GaugeFixing.re_sq_add_norm_im_sq_unit g
  rw [distOne_sq]; nlinarith
theorem expUnit_inv (w : imaginaryQuaternions) : (expUnit w)⁻¹ = expUnit (-w) :=
  (YangMills.Construction.BlockAverages.expUnit_line_neg w).symm
theorem hasDerivAt_re_conjugate_flow (a b Y : ℍ[ℝ]) : HasDerivAt
    (fun τ : ℝ => (NormedSpace.exp (τ • a) * Y * NormedSpace.exp (τ • (-b))).re) ((a * Y - Y * b).re) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0
  have h3 := (h1.mul_const Y).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-b) 0 :)
  have h4 := ChartCoordinates.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h4; exact h4
theorem hasDerivAt_distOne_pow_four (a b : imaginaryQuaternions) (Y : UnitQuaternion) :
    HasDerivAt (fun τ : ℝ => distOne (expUnit (τ • a) * Y * (expUnit (τ • b))⁻¹) ^ 4)
      (-4 * (distOne Y ^ 2 * ((((a : ℍ[ℝ]) - b) * Y).re))) 0 := by
  have e (τ : ℝ) : distOne (expUnit (τ • a) * Y * (expUnit (τ • b))⁻¹) ^ 4 =
      (2 - 2 * (NormedSpace.exp (τ • (a : ℍ[ℝ])) * (Y : ℍ[ℝ]) * NormedSpace.exp (τ • (-(b : ℍ[ℝ])))).re) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, distOne_sq, expUnit_inv]
    simp only [Submonoid.coe_mul, GaugeFixing.coe_expUnit, Submodule.coe_smul, Submodule.coe_neg, smul_neg]
  simp_rw [e, sq]
  have hu := ((hasDerivAt_re_conjugate_flow (a : ℍ[ℝ]) (b : ℍ[ℝ]) (Y : ℍ[ℝ])).const_mul 2).const_sub 2
  refine (hu.fun_mul hu).congr_deriv ?_
  have e2 : ((a : ℍ[ℝ]) * Y - Y * b).re = (((a : ℍ[ℝ]) - b) * Y).re := by
    simp only [GaugedChains.quaternion_re_mul_comm (Y : ℍ[ℝ]) (b : ℍ[ℝ]), Quaternion.re_sub, sub_mul]
  have e3 : (NormedSpace.exp ((0 : ℝ) • (a : ℍ[ℝ])) * (Y : ℍ[ℝ]) *
      NormedSpace.exp ((0 : ℝ) • (-(b : ℍ[ℝ])))).re = (Y : ℍ[ℝ]).re := by simp
  have hd := distOne_sq Y; rw [sq] at hd
  rw [e3, e2, hd]; ring
theorem first_variation_eq_zero (P : Finset Lattice4) (Y : Lattice4 → Fin 4 → UnitQuaternion)
    (hmin : ∀ γ : Lattice4 → UnitQuaternion, quarticSum P Y ≤ quarticSum P (latticeGaugeTransform γ Y))
    (ξ : Lattice4 → imaginaryQuaternions) : ∑ b ∈ bondsOf P, distOne (Y b.1 b.2) ^ 2 *
      ((((ξ b.1 : ℍ[ℝ]) - ξ (b.1 + basisVector b.2)) * Y b.1 b.2).re) = 0 := by
  let Ψ (τ : ℝ) := quarticSum P (latticeGaugeTransform (fun x => expUnit (τ • ξ x)) Y)
  have hder : HasDerivAt Ψ (∑ b ∈ bondsOf P, -4 * (distOne (Y b.1 b.2) ^ 2 *
      ((((ξ b.1 : ℍ[ℝ]) - ξ (b.1 + basisVector b.2)) * Y b.1 b.2).re))) 0 := by
    exact HasDerivAt.fun_sum (u := bondsOf P) fun b _ =>
      hasDerivAt_distOne_pow_four (ξ b.1) (ξ (b.1 + basisVector b.2)) (Y b.1 b.2)
  have h0 : Ψ 0 = quarticSum P Y := by
    simp only [Ψ, quarticSum, latticeGaugeTransform, zero_smul, BlockAverages.expUnit_at_zero,
      inv_one, one_mul, mul_one]
  have hloc : IsLocalMin Ψ 0 := Filter.Eventually.of_forall fun τ => h0.trans_le (hmin (fun x => expUnit (τ • ξ x)))
  have hz := hloc.hasDerivAt_eq_zero hder; rw [← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
-- Curl
def imaginaryField (Y : Lattice4 → Fin 4 → UnitQuaternion) : Lattice4 → Fin 4 → ℍ[ℝ] :=
  fun y i => ((Y y i : UnitQuaternion) : ℍ[ℝ]).im
/-- Compare the two paths across a square. The linear terms in their
difference give the curl and only two products of bond errors remain. -/
theorem norm_curl_sq_le (Y : Lattice4 → Fin 4 → UnitQuaternion) (p : Lattice4 × Fin 4 × Fin 4) :
    ‖plaquetteCurl (imaginaryField Y) p.1 p.2.1 p.2.2‖ ^ 2 ≤ 2 * distOne (latticePlaquette Y p.1 p.2.1 p.2.2) ^ 2 +
      2 * PatchCurls.boundarySum (fun b => distOne (Y b.1 b.2) ^ 4) p := by
  let a := Y p.1 p.2.1; let b := Y (p.1 + basisVector p.2.1) p.2.2
  let c := Y (p.1 + basisVector p.2.2) p.2.1; let d := Y p.1 p.2.2
  let δ (g : UnitQuaternion) := (g : ℍ[ℝ]) - 1
  let M := ((a * b : UnitQuaternion) : ℍ[ℝ]) - ((d * c : UnitQuaternion) : ℍ[ℝ])
  let E := δ a * δ b - δ d * δ c
  have hP : latticePlaquette Y p.1 p.2.1 p.2.2 = a * b * (d * c)⁻¹ := by rw [mul_inv_rev, ← mul_assoc] <;> rfl
  have hcurl : plaquetteCurl (imaginaryField Y) p.1 p.2.1 p.2.2 = (M - E).im := by
    have e : M - E = (a : ℍ[ℝ]) + b - c - d := by
      simp only [M, E, δ, Submonoid.coe_mul, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [e]; change (a : ℍ[ℝ]).im + (b : ℍ[ℝ]).im - (c : ℍ[ℝ]).im - (d : ℍ[ℝ]).im = _
    erw [Quaternion.im_sub, Quaternion.im_sub, Quaternion.im_add]
  have hE : ‖E‖ ≤ distOne a * distOne b + distOne d * distOne c := by
    exact (norm_sub_le (δ a * δ b) (δ d * δ c)).trans_eq (by rw [norm_mul, norm_mul] <;> rfl)
  rw [hcurl, hP, distOne, GaugeFixing.norm_mul_inv_sub_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((GaugeChangeDensity.norm_im_le_norm _).trans
    ((norm_sub_le M E).trans (add_le_add le_rfl hE))) 2).trans ?_
  change (‖M‖ + (distOne a * distOne b + distOne d * distOne c)) ^ 2 ≤
    2 * ‖M‖ ^ 2 + 2 * (distOne a ^ 4 + distOne b ^ 4 + distOne c ^ 4 + distOne d ^ 4)
  nlinarith only [sq_nonneg (‖M‖ - (distOne a * distOne b + distOne d * distOne c)),
    sq_nonneg (distOne a * distOne b - distOne d * distOne c),
    sq_nonneg (distOne a ^ 2 - distOne b ^ 2), sq_nonneg (distOne d ^ 2 - distOne c ^ 2)]
theorem sum_norm_curl_sq_le (P : Finset Lattice4) (Y : Lattice4 → Fin 4 → UnitQuaternion) :
    ∑ p ∈ orientedPlaquettesOf P, ‖plaquetteCurl (imaginaryField Y) p.1 p.2.1 p.2.2‖ ^ 2 ≤
      2 * plaquetteEnergy P Y + 24 * quarticSum P Y := by
  refine (Finset.sum_le_sum fun p _ => norm_curl_sq_le Y p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hb := PatchCurls.sum_boundarySum_le_twelve (P := P) (fun b => distOne (Y b.1 b.2) ^ 4) (fun _ => by positivity)
  unfold plaquetteEnergy quarticSum; linarith
-- APriori
theorem re_mul_eq_re_mul_im (q Y : ℍ[ℝ]) (hq : q.re = 0) : (q * Y).re = (q * Y.im).re := by
  simp [Quaternion.re_mul, hq]
theorem re_mul_self_of_re_eq_zero (q : ℍ[ℝ]) (hq : q.re = 0) : (q * q).re = -‖q‖ ^ 2 := by
  rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hq]; simp [Quaternion.normSq_eq_norm_mul_self, sq]
theorem sum_kernel_curl_pow_four_le {C C4 : ℝ} (h4 : CubicPotentialBound C4)
    (P : Finset Lattice4) (H : Lattice4 × Fin 4 → Lattice4 × Fin 4 × Fin 4 → ℝ)
    (hH : ∀ b p, |H b p| ≤ C * cubicKernel (b.1 - p.1)) (u : Lattice4 × Fin 4 × Fin 4 → ℍ[ℝ]) :
    ∑ b ∈ bondsOf P, ‖∑ p ∈ orientedPlaquettesOf P, H b p • u p‖ ^ 4 ≤
      C ^ 4 * C4 * (∑ p ∈ orientedPlaquettesOf P, ‖u p‖ ^ 2) ^ 2 := by
  have labels {α : Type} [Fintype α] {D : Finset (Lattice4 × α)} (ha : Fintype.card α ≤ 16)
      (hd : ∀ p ∈ D, p.1 ∈ P) : BoundedMultiplicity D Prod.fst := by
    refine ⟨P, fun f hf => ?_⟩
    have sub : D ⊆ P ×ˢ (Finset.univ : Finset α) := fun p hp => Finset.mem_product.2 ⟨hd p hp, Finset.mem_univ _⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => f p.1) sub (fun p _ _ => hf _)).trans ?_
    rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
    change (∑ _ : α, f y) ≤ 16 * f y; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (hf y)
  have hP : BoundedMultiplicity (orientedPlaquettesOf P) Prod.fst :=
    labels (by simp) (fun p hp => (mem_orientedPlaquettesOf.mp hp).1)
  have hB : BoundedMultiplicity (bondsOf P) Prod.fst := labels (by simp) (fun b hb => (mem_bondsOf.mp hb).1)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h4 hP hB (fun p => ‖u p‖) (fun _ => norm_nonneg _))
    (by positivity : 0 ≤ C ^ 4))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_pow, Finset.mul_sum]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) 4
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hH b p) (norm_nonneg _)
-- Main
theorem a_priori_bound (hHom : randomStaircaseHomotopyStatement) (hFrac : hardyLittlewoodSobolevStatement) :
    ∃ K c₁ : ℝ, 0 < K ∧ 0 < c₁ ∧ ∀ (l : ℕ) (c : Lattice4) (P : Finset Lattice4), 1 ≤ l → IsFilledToward l c P →
    ∀ Y : Lattice4 → Fin 4 → UnitQuaternion, (∀ γ : Lattice4 → UnitQuaternion, quarticSum P Y ≤ quarticSum P
    (latticeGaugeTransform γ Y)) → quarticSum P Y ≤ c₁ → quarticSum P Y ≤ K * plaquetteEnergy P Y ^ 2 := by
  obtain ⟨C, hC, hHf⟩ := hHom
  obtain ⟨C4, hC4, h4⟩ := hFrac
  set K0 : ℝ := 2 * (C ^ 4 * C4) with hK0
  have hK0pos : 0 < K0 := by positivity
  refine ⟨16 * K0, min 1 (1 / (4 * K0 * 24 ^ 2)), by positivity, by positivity, ?_⟩
  intro l c P hl hfill Y hmin hsmall; obtain ⟨H, G, hKernels⟩ := hHf l c P hl hfill
  set w := imaginaryField Y with hw; set pm := randomPathMean l c w with hpm
  have him (x) : (pm x).re = 0 := by
    simp [hpm, hw, imaginaryField, randomPathMean, dyadicPathSum, staircaseSum, lineSum,
      Quaternion.re_smul, CoordinateStep.re_finset_sum]
  let ξ : Lattice4 → imaginaryQuaternions := fun x => ⟨pm x, him x⟩
  have hst := first_variation_eq_zero P Y hmin ξ
  set Ψ := quarticSum P Y with hΨ; set E := plaquetteEnergy P Y with hE'
  have hΨ0 : 0 ≤ Ψ := Finset.sum_nonneg fun b _ => by have := distOne_nonneg (Y b.1 b.2); positivity
  obtain ⟨hsm1, hsm2⟩ := le_min_iff.mp hsmall
  set hb : Lattice4 × Fin 4 → ℍ[ℝ] :=
    fun b => ∑ p ∈ orientedPlaquettesOf P, H b p • plaquetteCurl w p.1 p.2.1 p.2.2 with hhb
  have hdle (b) (hb' : b ∈ bondsOf P) : distOne (Y b.1 b.2) ≤ 1 := by
    have h1 : distOne (Y b.1 b.2) ^ 4 ≤ Ψ :=
      Finset.single_le_sum (f := fun b : Lattice4 × Fin 4 => distOne (Y b.1 b.2) ^ 4)
        (fun b _ => by have := distOne_nonneg (Y b.1 b.2); positivity) hb'
    exact le_of_not_gt fun h => (one_lt_pow₀ h (by decide : (4 : ℕ) ≠ 0)).not_ge (h1.trans hsm1)
  have hterm (b) (hb' : b ∈ bondsOf P) : distOne (Y b.1 b.2) ^ 2 *
      ((((ξ b.1 : ℍ[ℝ]) - ξ (b.1 + basisVector b.2)) * Y b.1 b.2).re) =
      distOne (Y b.1 b.2) ^ 2 * (-‖w b.1 b.2‖ ^ 2 - (hb b * w b.1 b.2).re) := by
    obtain ⟨h1, h2⟩ := mem_bondsOf.1 hb'
    have hq : (ξ b.1 : ℍ[ℝ]) - ξ (b.1 + basisVector b.2) = w b.1 b.2 - hb b := by
      simp only [hhb]; rw [← hKernels.curl_formula w b.1 b.2 h1 h2]
      simp only [ξ, hpm]; abel
    have hqre : ((ξ b.1 : ℍ[ℝ]) - ξ (b.1 + basisVector b.2)).re = 0 := by simp [ξ, him]
    have hwre : (w b.1 b.2).re = 0 := Quaternion.re_im (Y b.1 b.2 : ℍ[ℝ])
    congr 1; rw [re_mul_eq_re_mul_im _ _ hqre, hq, sub_mul, Quaternion.re_sub]
    change (w b.1 b.2 * w b.1 b.2).re - (hb b * w b.1 b.2).re = _; rw [re_mul_self_of_re_eq_zero _ hwre]
  rw [Finset.sum_congr rfl hterm] at hst
  have hpt (b) (hb' : b ∈ bondsOf P) : distOne (Y b.1 b.2) ^ 4 ≤
      -8 * (distOne (Y b.1 b.2) ^ 2 * (-‖w b.1 b.2‖ ^ 2 - (hb b * w b.1 b.2).re)) + 2 * ‖hb b‖ ^ 4 := by
    set d := distOne (Y b.1 b.2)
    have hd0 : 0 ≤ d := distOne_nonneg _
    have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0 (hdle b hb')
    have hw2 : ‖w b.1 b.2‖ ^ 2 = d ^ 2 * (1 - d ^ 2 / 4) := norm_im_sq_unit _
    have hre : -(hb b * w b.1 b.2).re ≤ ‖hb b‖ * ‖w b.1 b.2‖ :=
      ((neg_le_abs _).trans (VariationRates.quaternion_abs_re_le_norm _)).trans_eq (norm_mul _ _)
    have hs : 2 * (-(hb b * w b.1 b.2).re) ≤ ‖hb b‖ ^ 2 + ‖w b.1 b.2‖ ^ 2 := by
      nlinarith only [hre, sq_nonneg (‖hb b‖ - ‖w b.1 b.2‖)]
    have hw : 3 * d ^ 4 ≤ 4 * d ^ 2 * ‖w b.1 b.2‖ ^ 2 := by
      rw [hw2]; nlinarith only [mul_nonneg (pow_nonneg hd0 4) (sub_nonneg.mpr hd2)]
    nlinarith only [hw, mul_le_mul_of_nonneg_left hs (sq_nonneg d), sq_nonneg (d ^ 2 - ‖hb b‖ ^ 2)]
  have hmain := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hst, mul_zero, zero_add, ← Finset.mul_sum] at hmain
  have hk := sum_kernel_curl_pow_four_le h4 P H hKernels.plaquette_bound (fun p => plaquetteCurl w p.1 p.2.1 p.2.2)
  set Cu := ∑ p ∈ orientedPlaquettesOf P, ‖plaquetteCurl w p.1 p.2.1 p.2.2‖ ^ 2 with hCu
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hΨK : Ψ ≤ K0 * (2 * E + 24 * Ψ) ^ 2 := by
    have h1 : Ψ ≤ K0 * Cu ^ 2 := by
      rw [hK0, mul_assoc 2]; exact hmain.trans (mul_le_mul_of_nonneg_left hk zero_le_two)
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCu0 (sum_norm_curl_sq_le P Y) 2) hK0pos.le)
  have hsq : (2 * E + 24 * Ψ) ^ 2 ≤ 8 * E ^ 2 + 2 * 24 ^ 2 * Ψ ^ 2 := by nlinarith [sq_nonneg (2 * E - 24 * Ψ)]
  rw [le_div_iff₀ (by positivity)] at hsm2
  nlinarith only [hΨK, mul_le_mul_of_nonneg_left hsq hK0pos.le, mul_le_mul_of_nonneg_right hsm2 hΨ0]
section Reach
theorem continuous_distOne : Continuous distOne := (continuous_subtype_val.sub continuous_const).norm
theorem continuous_quarticSum_gauge (P : Finset Lattice4) (X : Lattice4 → Fin 4 → UnitQuaternion) :
    Continuous fun γ : Lattice4 → UnitQuaternion => quarticSum P (latticeGaugeTransform γ X) := by
  have ev (x : Lattice4) : Continuous fun γ : Lattice4 → UnitQuaternion => γ x := continuous_apply x
  refine continuous_finsetSum (bondsOf P) fun b _ => ?_
  exact (continuous_distOne.comp (((ev b.1).mul_const (X b.1 b.2)).mul (ev (b.1 + basisVector b.2)).inv)).pow 4
inductive LayerReachable : Finset Lattice4 → Prop
  | single (x : Lattice4) : LayerReachable {x}
  | grow (P' P'' : Finset Lattice4) (i : Fin 4) : LayerReachable P' → LayerStep P' P'' i →
      (∃ l c, 1 ≤ l ∧ IsFilledToward l c P'') → LayerReachable P''
open Classical

/-- Intersect the family of boxes with a cube grown downwards from the common
    upper corner. A direction in U has just gained its next layer. -/
theorem layerReachable_of_boxFamily (T : ℤ) {r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ 40 * r)
    {A P : Finset Lattice4} (hA : A.Nonempty) (hb : ∀ a ∈ A, ∀ i, T - m ≤ a i ∧ a i ≤ T + 1 - r)
    (hP : ∀ x, x ∈ P ↔ (∀ i, x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i) : LayerReachable P := by
  let cut (n : ℕ) (U : Finset (Fin 4)) (i : Fin 4) := if i ∈ U then T - n - 1 else T - n
  let R (n : ℕ) (U : Finset (Fin 4)) :=
    (Fintype.piFinset fun i => Finset.Icc (cut n U i) T).filter fun x => ∃ a ∈ A, ∀ i, a i ≤ x i
  have mem (n U x) : x ∈ R n U ↔ (∀ i, cut n U i ≤ x i ∧ x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i := by
    simp only [R, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  have step (n) (U : Finset (Fin 4)) (i : Fin 4) (hi : i ∉ U) : LayerStep (R n U) (R n (insert i U)) i := by
    have old (x) : x ∈ R n U ↔ x ∈ R n (insert i U) ∧ T - n ≤ x i := by
      rw [mem, mem]; refine ⟨fun ⟨h, ha⟩ => ?_, fun ⟨⟨h, ha⟩, hx⟩ => ?_⟩
      · have hx : T - n ≤ x i := by simpa [cut, hi] using (h i).1
        refine ⟨⟨fun j => ?_, ha⟩, hx⟩; by_cases e : j = i
        · subst j; exact ⟨by simp [cut]; omega, (h i).2⟩
        · simpa [cut, e] using h j
      · refine ⟨fun j => ?_, ha⟩; by_cases e : j = i
        · subst j; exact ⟨by simpa [cut, hi] using hx, (h i).2⟩
        · simpa [cut, e] using h j
    refine ⟨fun x hx => ((old x).mp hx).1, @fun x hx hn => ?_, @fun x hx j hj => ?_, ?_⟩
    · have hl : x i < T - n := lt_of_not_ge fun h => hn ((old x).mpr ⟨hx, h⟩)
      obtain ⟨h, a, ha, hax⟩ := (mem _ _ _).mp hx
      refine (mem _ _ _).mpr ⟨fun j => ?_, a, ha, fun j => (hax j).trans ?_⟩
      · by_cases e : j = i
        · subst j
          have h' := h i; simp [cut, hi, basisVector] at h' ⊢; omega
        · simpa [cut, basisVector, e] using h j
      · by_cases e : j = i <;> simp [basisVector, e]
    · refine (old _).mpr ⟨hj, ((old x).mp hx).2.trans ?_⟩
      by_cases e : i = j <;> simp [basisVector, e]
    · intro x hx hn j hj hy
      exact hn ((old x).mpr ⟨hx, by simpa [basisVector, Ne.symm hj] using ((old _).mp hy).2⟩)
  have reach (n : ℕ) (hn : n ≤ m) : LayerReachable (R n ∅) := by
    induction n with
    | zero =>
      have eq : R 0 ∅ = {fun _ => T} := by
        ext x; simp [mem, cut, Finset.mem_singleton, ← le_antisymm_iff]; constructor
        · exact fun h => funext fun i => (h.1 i).symm
        rintro rfl; obtain ⟨a, ha⟩ := hA
        exact ⟨fun _ => rfl, a, ha, fun i => (hb a ha i).2.trans (show T + 1 - r ≤ T by omega)⟩
      rw [eq]; exact LayerReachable.single _
    | succ n ih =>
      have grow (U : Finset (Fin 4)) : LayerReachable (R n U) := by
        induction U using Finset.induction_on with
        | empty => exact ih (by omega)
        | insert i U hi ihU =>
          let l := min (n + 1) r
          have hl : 1 ≤ l := by unfold l; omega
          refine LayerReachable.grow _ _ i ihU (step n U i hi) ⟨l, fun _ => T + 1 - l, hl, ?_⟩
          refine isFilledToward_of_upperCorners l _ (cut n (insert i U)) T A hA ?_ ?_ ?_ ?_ ?_
          · intro a ha j; have := (hb a ha j).2
            unfold l; omega
          all_goals intros; unfold l; first | omega | unfold cut; split <;> omega
      have eq : R n Finset.univ = R (n + 1) ∅ := by simp [R, cut, sub_sub]
      exact eq ▸ grow Finset.univ
  suffices eq : P = R m ∅ by simpa only [eq] using reach m le_rfl
  ext x; rw [hP, mem]
  refine ⟨fun ⟨hx, a, ha, h⟩ => ?_, ?_⟩
  · exact ⟨fun i => ⟨by simpa [cut] using (hb a ha i).1.trans (h i), hx i⟩, a, ha, h⟩
  · exact fun ⟨h, ha⟩ => ⟨fun i => (h i).2, ha⟩
end Reach
private theorem latticeGaugeTransform_comp (γ γ' : Lattice4 → UnitQuaternion)
    (X : Lattice4 → Fin 4 → UnitQuaternion) : latticeGaugeTransform γ (latticeGaugeTransform γ' X) =
      latticeGaugeTransform (fun x => γ x * γ' x) X := funext fun y => funext fun i => by
  simp only [latticeGaugeTransform, mul_inv_rev, mul_assoc]

theorem quarticGaugeStatement_holds (hHom : randomStaircaseHomotopyStatement)
    (hFrac : hardyLittlewoodSobolevStatement) : quarticGaugeStatement := by
  obtain ⟨K, c₁, hK, hc₁, hap⟩ := a_priori_bound hHom hFrac
  have hden : 0 < 9 * K + 8 := by positivity
  refine ⟨K + 1, min 1 (c₁ / (9 * K + 8)), by positivity, by positivity, ?_⟩
  intro T r m A P X ε hr hm hA hb hP hε0 hε hE; obtain ⟨hε1, hε2⟩ := le_min_iff.mp hε
  have hreach := layerReachable_of_boxFamily T hr hm hA hb hP
  have hsmall : (9 * K + 8) * (ε ^ 2) ^ 2 ≤ c₁ := by
    rw [le_div_iff₀ hden] at hε2
    suffices h4 : (ε ^ 2) ^ 2 ≤ ε by nlinarith
    · nlinarith [(show ε ^ 2 ≤ 1 by nlinarith), sq_nonneg ε]
  -- Use the same energy budget at every layer.
  have bound (Q : Finset Lattice4) (hq : LayerReachable Q) (he : plaquetteEnergy Q X ≤ ε ^ 2) :
      ∃ γ, quarticSum Q (latticeGaugeTransform γ X) ≤ K * (ε ^ 2) ^ 2 := by
    induction hq with
    | single x =>
      have hempty : bondsOf ({x} : Finset Lattice4) = ∅ := by
        ext b; simp only [mem_bondsOf, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl h
        have := congrFun (add_eq_left.1 h) b.2; simp [basisVector] at this
      refine ⟨fun _ => 1, ?_⟩; rw [quarticSum, hempty, Finset.sum_empty]; positivity
    | grow Q' Q i _ hs hfill ih =>
      obtain ⟨γ', h1⟩ := ih ((plaquetteEnergy_mono hs.subset X).trans he)
      obtain ⟨γ'', h2⟩ := exists_layer_gauge hs γ' X
      obtain ⟨γ, hγ⟩ := (continuous_quarticSum_gauge Q X).exists_forall_le
        (by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot)
      obtain ⟨l, c, hl, hfl⟩ := hfill
      have hsq := pow_le_pow_left₀ (show 0 ≤ plaquetteEnergy Q X from Finset.sum_nonneg fun p _ => sq_nonneg _) he 2
      have hless : quarticSum Q (latticeGaugeTransform γ X) ≤ c₁ := by linarith only [hγ γ'', h1, h2, hsq, hsmall]
      have h := hap l c Q hl hfl (latticeGaugeTransform γ X)
        (fun η => by rw [latticeGaugeTransform_comp]; exact hγ _) hless
      rw [plaquetteEnergy_gaugeTransform] at h; exact ⟨γ, h.trans (mul_le_mul_of_nonneg_left hsq hK.le)⟩
  obtain ⟨γ, hγ⟩ := bound P hreach hE; refine ⟨γ, hγ.trans ?_⟩
  have h3 : K ≤ (K + 1) ^ 4 := (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg (ε ^ 2))).trans_eq (by ring)
end YangMills.Construction.LeastQuarticGauge
end
