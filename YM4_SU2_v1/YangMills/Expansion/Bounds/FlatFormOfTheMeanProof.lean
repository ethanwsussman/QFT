import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof
import YangMills.Expansion.Bounds.ExpansionsOfAFamilyAboveTheStar
import YangMills.Response.Frames.PlainChainAtLevelZeroProof
open scoped Topology
namespace YangMills.Construction.SummableBounds
open BlockAverages ColdStepAtMirrorFrames BlockMeans Interpolation FamilyNorms Estimates
namespace MeanHessian
variable {F : BlockFrame}
open LatticeFractionalIntegration (supNorm)
open LatticePaths (natAbs_le_supNorm)
theorem supNorm_le_siteSupDist (G : BlockFrame) (z : Fin 4 → ℤ) (hz : ∀ i, 2 * supNorm z < G.period G.top i) :
    supNorm z ≤ siteSupDist (0 : G.Cell) ((0 : G.Cell) + siteOfCoords G.top z) := by
  rw [FlatResponseSums.siteSupDist_comm]
  change supNorm z ≤ supNorm (siteOffset (0 : G.Cell) (0 + siteOfCoords G.top z))
  refine le_of_eq (congrArg supNorm (FlatResponseSums.siteOffset_add_siteOfCoords (0 : G.Cell) z ?_)).symm
  intro i; rw [Int.abs_eq_natAbs]
  have hi := natAbs_le_supNorm z i
  have := hz i; omega
theorem supNorm_le_bondSpan (L t n : ℕ) (b b' : (Fin 4 → ℤ) × Fin 4)
    (hb : 2 * supNorm b.1 < n) (hb' : 2 * supNorm b'.1 < n) :
    max (supNorm b.1) (supNorm b'.1) ≤ bondSpan (0 : (cubicTorusFrame L t n).Cell) (bondsAt 0 ![b, b']) := by
  let G := cubicTorusFrame L t n
  have h0 := bondSpan_ge_siteSupDist (0 : G.Cell) (bondsAt 0 ![b, b']) 0
  have h1 := bondSpan_ge_siteSupDist (0 : G.Cell) (bondsAt 0 ![b, b']) 1
  have hN (i) : G.period G.top i = n := by simp [G, BlockFrame.period, cubicTorusFrame]
  exact max_le ((supNorm_le_siteSupDist G b.1 fun i => by rw [hN]; exact hb).trans h0)
    ((supNorm_le_siteSupDist G b'.1 fun i => by rw [hN]; exact hb').trans h1)

noncomputable def bondWeight (c : ℝ) (b : (Fin 4 → ℤ) × Fin 4) : ℝ :=
  Real.exp (-(c * supNorm b.1)) * (1 + (supNorm b.1 : ℝ))
theorem bondWeight_nonneg (c : ℝ) (b : (Fin 4 → ℤ) × Fin 4) : 0 ≤ bondWeight c b := by unfold bondWeight; positivity
theorem summable_bondWeight {c : ℝ} (hc : 0 < c) : Summable (bondWeight c) := by
  have hs := LatticeProductSums.summable_on_finite_fibre (J := Fin 4)
    (LatticeProductSums.summable_exp_sup_pow (ι := Fin 4) hc 1) (fun _ => by positivity)
  exact hs.congr fun b => by simp only [bondWeight, supNorm, pow_one]
/-- Use the scalar coefficient of the symmetric plane potential throughout. -/
noncomputable def planeCoefficient (μ ν : Fin 4) (b : (Fin 4 → ℤ) × Fin 4) : ℝ :=
  (1 / 2) * (if b.2 = ν then (b.1 μ : ℝ) else if b.2 = μ then -(b.1 ν : ℝ) else 0)
theorem abs_planeCoefficient_le (μ ν : Fin 4) (b : (Fin 4 → ℤ) × Fin 4) :
    |planeCoefficient μ ν b| ≤ 1 + (supNorm b.1 : ℝ) := by
  have h (i) : |(b.1 i : ℝ)| ≤ supNorm b.1 := RunningCouplingSlope.LocalDensityCoefficient.abs_coord_le_offsetNorm b.1 i
  rw [planeCoefficient, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  split_ifs <;> (try simp only [abs_neg, abs_zero]) <;> linarith [h μ, h ν, abs_nonneg (b.1 μ : ℝ)]
theorem planeCoefficient_eq (X : imaginaryQuaternions) {μ ν : Fin 4} (h : μ < ν) (b : (Fin 4 → ℤ) × Fin 4) :
    TorusLumps.linearPotential (constantPlaneCurvature X μ ν) b = planeCoefficient μ ν b • X := by
  have ne := h.ne
  rw [TorusLumps.linearPotential, planeCoefficient, mul_smul]; congr 1
  by_cases hν : b.2 = ν
  · rw [Finset.sum_eq_single μ] <;> simp_all [constantPlaneCurvature, ne.symm]
  by_cases hμ : b.2 = μ
  · rw [Finset.sum_eq_single ν] <;> simp_all [constantPlaneCurvature, ne.symm]
  simp [constantPlaneCurvature, hν, hμ]
def CouplingThresholdAt (T : StepParameters) : Prop := 1 ≤ T.CE ∧ ∀ x : ℝ, T.coupling ≤
    x → T.n₀ ≤ frameRadius x ∧ 0 < x ∧ Real.exp (-(T.decayRate / 2 * frameRadius x)) ≤ x ^ (-(1 / 2 : ℝ))
theorem eventually_couplingThresholdAt : EventuallyInParameters CouplingThresholdAt := by
  intro a _
  refine ⟨0, fun L _ _ c _ => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ hκ _ => ⟨1, one_pos,
    fun η₃ _ _ _ => ⟨0, fun nss _ => ⟨1, one_pos, fun σ _ _ p _ => ⟨0, fun Cs _ E _ =>
      ⟨0, fun n₀ _ => ⟨1, fun CE hCE => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have h1 := eventually_mul_exp_neg_frameRadius_le_rpow 1 (1/2) (show 0 < κ / 2 ^ 10 / 2 by positivity)
  obtain ⟨y₀, hy⟩ := Filter.eventually_atTop.mp (h1.and (tendsto_frameRadius.eventually_ge_atTop (n₀ : ℝ)))
  refine ⟨max y₀ 1, fun y hy₁ => ⟨hCE, fun x hx => ?_⟩⟩
  have hxy : y ≤ x := hx; obtain ⟨h, hn⟩ := hy x (((le_max_left _ _).trans hy₁).trans hxy)
  exact ⟨by exact_mod_cast hn, one_pos.trans_le (((le_max_right _ _).trans hy₁).trans hxy),
    by simpa only [one_mul] using! h⟩

private theorem within_of_lt {m : ℕ} (b : (Fin 4 → ℤ) × Fin 4) (h : supNorm b.1 < m) : BondWithinRadius m b := by
  have h₀ : WithinRadius (supNorm b.1) b.1 := NearUniformTop.withinRadius_offsetSupNorm _
  exact ⟨NearUniformTop.withinRadius_mono h.le h₀,
    NearUniformTop.withinRadius_mono h (NearUniformTop.withinRadius_add_single _ b.2 h₀)⟩

/- At side 4m+5 the two frames are identical on every field. Compare each
Hessian to this common value by locality inside radius m. Outside that
radius the original derivative decay gives the same bound. -/
attribute [local irreducible] torusDecayFactor in
private theorem flat_frame_gap (T : StepParameters) (ht : T.IsOrdered)
    {t n : ℕ} {x ε : ℝ} {h : LocalFamily} (hx : T.coupling ≤ x) (he : 0 < ε)
    (hr : IsRegularFamily T.L t T.n₀ T.σ T.decayRate ε (ε / T.η₃) h)
    (htr : TransportAtScale T ε) (hm : T.n₀ ≤ frameRadius x) (hn : 2 * frameRadius x + 2 < n)
    (b b' : (Fin 4 → ℤ) × Fin 4) (hb : 2 * supNorm b.1 < n) (hb' : 2 * supNorm b'.1 < n)
    {X : imaginaryQuaternions} (hX : ‖X‖ = 1) :
    let d := bondSpan (0 : (cubicTorusFrame T.L t n).Cell) (bondsAt 0 ![b, b'])
    |secondDerivAtUniform (expansionAtFrameFamily T false x h) T.L t n b b' X X -
      secondDerivAtUniform (expansionAtFrameFamily T true x h) T.L t n b b' X X| ≤
        ε / torusDecayFactor T.L T.decayRate (max (frameRadius x) d : ℕ) := by
  let m := frameRadius x; let G := cubicTorusFrame T.L t n
  let H := cubicTorusFrame T.L t (4 * m + 5)
  let u := uniformField G G.top; let v := uniformField H H.top
  let D (star : Bool) (k : ℕ) := secondDerivAtUniform (expansionAtFrameFamily T star x h) T.L t k b b' X X
  intro d; have hG : IsCubicTopTorus T.L t T.n₀ G := ⟨rfl, rfl, n, fun _ => rfl, by omega⟩
  have hH : IsCubicTopTorus T.L t T.n₀ H := ⟨rfl, rfl, 4*m+5, fun _ => rfl, by omega⟩
  have hs : 0 < 5 / 4 * T.σ := by linarith [ht.σ_pos]
  have hu : AreUnitVectors ![X,X] := by intro i; fin_cases i <;> simpa using hX
  have htG := htr t x h G u hx hr hG (uniformField_small hs)
  change |D false n - D true n| ≤ ε / torusDecayFactor T.L T.decayRate (max m d : ℕ)
  rcases le_or_gt m d with hfar | hnear
  · rw [max_eq_right hfar]
    have low (star) : |D star n| ≤ 2⁻¹ ^ 6 * ε / torusDecayFactor T.L T.decayRate d :=
      (htG star).1.lowDeriv 0 2 (bondsAt 0 ![b,b']) ![X,X] (by decide) le_rfl hu
    refine (abs_sub _ _).trans ((add_le_add (low false) (low true)).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (torusDecayFactor_positive _ _ _).le
  rw [max_eq_left hnear.le]
  have hag : AgreeOnBall (finiteCells G) u (finiteCells H) v 0 0 m :=
    ⟨fun _ => Or.inr hn, fun _ => Or.inr (show 2*m+2 < 4*m+5 by omega), fun _ _ =>
      iff_of_true (mem_finiteCells_of_pos_extent (fun _ => show 0 < n by omega) _)
        (mem_finiteCells_of_pos_extent (fun _ => show 0 < 4*m+5 by omega) _), fun _ _ => rfl⟩
  have hbnd : ∀ i : Fin 2, BondWithinRadius m (![b,b'] i) := by
    have hd : max (supNorm b.1) (supNorm b'.1) < m := (supNorm_le_bondSpan T.L t n b b' hb hb').trans_lt hnear
    intro i
    fin_cases i
    · exact within_of_lt b (max_lt_iff.mp hd).1
    · exact within_of_lt b' (max_lt_iff.mp hd).2
  have close (star) : |D star n - D star (4*m+5)| ≤ 2⁻¹ ^ 5 * ε / torusDecayFactor T.L T.decayRate m :=
    (htG star).2 H v 0 0 m hH (uniformField_small hs) hag 2 ![b,b'] ![X,X] le_rfl hbnd hu
  have small : ¬ ∀ i, 4 * frameRadius x + 5 < H.extent i := fun h => lt_irrefl (4*m+5) (h 0)
  have eq : expansionAtFrameFamily T false x h H 0 = expansionAtFrameFamily T true x h H 0 := funext fun V => by
    have e : coordsAboveFrame false T.a T.chainParams.ρA (frameRadius x) V 0 =
        coordsAboveFrame true T.a T.chainParams.ρA (frameRadius x) V 0 := by
      funext z i; simp [coordsAboveFrame, stepFrame, bondFrameCoord, small]
    simp only [expansionAtFrameFamily, cellCentredExpansion, centredExpansion, fieldAboveFrame, e]
  have eq' : D false (4*m+5) = D true (4*m+5) := congrArg (fun g => bondDeriv g v (bondsAt 0 ![b,b']) ![X,X]) eq
  have h₂ := close true; rw [← eq', abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add (close false) h₂).trans ?_)
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (torusDecayFactor_positive _ _ _).le

private theorem div_decay_le_product (L : ℕ) {δ ε z : ℝ} (hδ : 0 < δ) (he : 0 < ε) {m : ℕ} (hz : Real.exp
    (-(δ / 2 * m)) ≤ z) (d : ℕ) : ε / torusDecayFactor L δ (max m d : ℕ) ≤ ε * z * Real.exp (-(δ / 2 * d)) := by
  refine (SeriesExpansionTerms.div_torusDecayFactor_le he.le).trans ?_; rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)) he.le
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have h : (m:ℝ) + d ≤ 2 * ((max m d : ℕ) : ℝ) := by exact_mod_cast (show m + d ≤ 2 * max m d by omega)
  linarith [mul_le_mul_of_nonneg_left h hδ.le]

/-- Translate a finite-torus estimate for two unscaled bond derivatives to the
summed difference of their limiting plane coefficients. -/
theorem sum_plane_comparison {L t n₀ : ℕ} {κ K vF : ℝ} (hκ : 0 < κ) (hK₀ : 0 ≤ K)
    {G H : TopLevelFamily} {q qF : BondBilinearForm} (X : imaginaryQuaternions) (μ ν : Fin 4)
    (hq : ∀ b b' U U', Filter.Tendsto (fun n => secondDerivAtUniform G L t n b b' U U') Filter.atTop (𝓝 (q b b' U U')))
    (hqF : ∀ b b' U U', Filter.Tendsto (fun n => secondDerivAtUniform H L t n b b' U U')
      Filter.atTop (𝓝 (qF b b' U U')))
    (hvF : HasSum (fun e : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
      qF e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X)) vF)
    (hvF' : |vF| ≤ K) (hfin : ∀ n, n₀ ≤ n → ∀ b b' : (Fin 4 → ℤ) × Fin 4,
      2 * supNorm b.1 < n → 2 * supNorm b'.1 < n → |secondDerivAtUniform G L t n b b' X X -
      secondDerivAtUniform H L t n b b' X X| ≤ K * Real.exp (-(κ / 2 ^ 6 *
        (bondSpan (0 : (cubicTorusFrame L t n).Cell) (bondsAt 0 ![b, b']) : ℕ)))) :
    ∃ v₁ : ℝ, HasSum (fun e : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
      q e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X)) v₁ ∧
      |v₁| ≤ K * (1 + (∑' b, bondWeight (κ / 2 ^ 7) b) ^ 2) := by
  have hc : 0 < κ / 2 ^ 7 := by positivity
  have hterm (e : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4)) :
      |q e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X) -
        qF e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X)| ≤
      K * (bondWeight (κ / 2 ^ 7) e.1 * bondWeight (κ / 2 ^ 7) e.2) := by
    have tends := ((hq e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X)).sub
      (hqF e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X))).abs
    refine le_of_tendsto tends ?_
    filter_upwards [Filter.eventually_ge_atTop (n₀ + 2 * supNorm e.1.1 + 2 * supNorm e.2.1 + 1)]
      with n hnn
    have hd := hfin n (by omega) e.1 e.2 (by omega) (by omega)
    have hsc (P : TopLevelFamily) : secondDerivAtUniform P L t n e.1 e.2 (planeCoefficient μ ν e.1 • X)
      (planeCoefficient μ ν e.2 • X) = planeCoefficient μ ν e.1 * planeCoefficient μ ν e.2 *
      secondDerivAtUniform P L t n e.1 e.2 X X := bondDeriv_scale_pair (P (cubicTorusFrame L t n) 0) _ _ X X _ _
    rw [hsc, hsc, ← mul_sub, abs_mul, abs_mul]
    have hspan := supNorm_le_bondSpan L t n e.1 e.2 (by omega) (by omega)
    let s₁ : ℝ := supNorm e.1.1; let s₂ : ℝ := supNorm e.2.1
    let sp : ℝ := (bondSpan (0 : (cubicTorusFrame L t n).Cell) (bondsAt 0 ![e.1, e.2]) : ℕ)
    have h1 : s₁ ≤ sp := Nat.cast_le.mpr ((le_max_left _ _).trans hspan)
    have h2 : s₂ ≤ sp := Nat.cast_le.mpr ((le_max_right _ _).trans hspan)
    have hexp : Real.exp (-(κ / 2 ^ 6 * sp)) ≤ Real.exp (-(κ / 2 ^ 7 * s₁)) * Real.exp (-(κ / 2 ^ 7 * s₂)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (show s₁ + s₂ ≤ 2 * sp by linarith) hc.le]
    refine (mul_le_mul (mul_le_mul (abs_planeCoefficient_le μ ν e.1)
      (abs_planeCoefficient_le μ ν e.2) (abs_nonneg _) (by positivity))
      (hd.trans (mul_le_mul_of_nonneg_left hexp hK₀)) (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [bondWeight, s₁, s₂]; ring
  have hA := summable_bondWeight hc
  have hprod := HasSum.mul hA.hasSum hA.hasSum
    (Summable.mul_of_nonneg hA hA (bondWeight_nonneg _) (bondWeight_nonneg _))
  let E (e : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4)) := q e.1 e.2 (planeCoefficient μ ν e.1 • X)
    (planeCoefficient μ ν e.2 • X) - qF e.1 e.2 (planeCoefficient μ ν e.1 • X) (planeCoefficient μ ν e.2 • X)
  have bound (e) : ‖E e‖ ≤ K * (bondWeight (κ / 2 ^ 7) e.1 * bondWeight (κ / 2 ^ 7) e.2) := by
    rw [Real.norm_eq_abs]; exact hterm e
  have hs : Summable E := Summable.of_norm_bounded (hprod.mul_left K).summable bound
  have hle := HasSum.norm_le_of_bounded hs.hasSum (hprod.mul_left K) bound
  refine ⟨_, (hs.hasSum.add hvF).congr_fun (fun e => (sub_add_cancel _ _).symm), ?_⟩
  rw [Real.norm_eq_abs] at hle
  rw [mul_add, mul_one, sq, add_comm K]; exact (abs_add_le _ _).trans (add_le_add hle hvF')

attribute [local irreducible] torusDecayFactor in
/-- Locality alone makes the flat Hessian a Cauchy sequence. -/
private theorem flat_limit {G : TopLevelFamily} {L t n₀ : ℕ} {σ δ C : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hloc : IsLocalOnTori L t n₀ σ (centredFamily G) (fun m => C / torusDecayFactor L δ m))
    (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) :
    ∃ a, Filter.Tendsto (fun n => secondDerivAtUniform G L t n b b' X X') Filter.atTop (𝓝 a) := by
  obtain ⟨U, hU, hX⟩ := UnitSphereBounds.exists_unit_smul_of_unit TorusLumps.quaternionI _root_.YangMills.Construction.FamilyNorms.norm_quaternionI X
  obtain ⟨V, hV, hX'⟩ := UnitSphereBounds.exists_unit_smul_of_unit TorusLumps.quaternionI _root_.YangMills.Construction.FamilyNorms.norm_quaternionI X'
  suffices hc : CauchySeq (fun n => secondDerivAtUniform G L t n b b' U V) by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc; refine ⟨_, (hv.const_mul (‖X‖ * ‖X'‖)).congr fun n => ?_⟩
    conv_rhs => rw [hX, hX']
    exact (bondDeriv_scale_pair _ _ _ U V _ _).symm
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hlim : Filter.Tendsto (fun m : ℕ => C * Real.exp (-(δ * m))) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, mul_one] using
      (ExponentialPowerBounds.tendsto_shifted_pow_mul_exp_neg 0 C 0 hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, h₁, h₂⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (Filter.eventually_ge_atTop (supNorm b.1 + supNorm b'.1 + 1))).exists
  refine ⟨n₀ + 2 * m + 3, fun n hn n' hn' => ?_⟩; rw [Real.dist_eq]
  let F := cubicTorusFrame L t n; let F' := cubicTorusFrame L t n'
  have h := hloc F F' ⟨rfl, rfl, n, fun _ => rfl, by omega⟩ ⟨rfl, rfl, n', fun _ => rfl, by omega⟩
    0 0 (uniformField F F.top) (uniformField F' F'.top) m 2 ![b,b'] ![U,V]
    (uniformField_small hσ) (uniformField_small hσ)
    ⟨fun _ => Or.inr (show 2*m+2 < n by omega), fun _ => Or.inr (show 2*m+2 < n' by omega), fun _ _ =>
      iff_of_true (mem_finiteCells_of_pos_extent (fun _ => show 0 < n by omega) _)
        (mem_finiteCells_of_pos_extent (fun _ => show 0 < n' by omega) _), fun _ _ => rfl⟩ le_rfl
    (by intro i; fin_cases i; exacts [within_of_lt b (by omega), within_of_lt b' (by omega)])
    (by intro i; fin_cases i; exacts [hU, hV])
  have dc {T : BlockFrame} (c : Fin 2 → T.Site T.top × Fin 4) :
      bondDeriv (centredFamily G T 0) (uniformField T T.top) c ![U,V] =
      bondDeriv (G T 0) (uniformField T T.top) c ![U,V] :=
    bondDeriv_sub_const_of_ne_zero (by decide : (2:ℕ) ≠ 0) (G T 0) (G T 0 (uniformField T T.top)) _ c _
  rw [dc, dc] at h; exact h.trans_lt ((SeriesExpansionTerms.div_torusDecayFactor_le hC).trans_lt h₁)

theorem meanHessian_at (T : StepParameters) (hT : T.IsOrdered) (hone : SingleTorusMeanBoundsAt T)
    (hf : FlatLimitOfFamilyAt T) (ht : ∀ ε, 0 < ε → TransportAtScale T ε) (hy : CouplingThresholdAt T)
    (A : ℝ) (hA : T.CE * (2 * (1 + (∑' b, bondWeight (T.κ / 2 ^ 5 / 2 ^ 7) b) ^ 2)) = A) :
    MeanHessianAtUniform { T with CE := A } := by
  intro t x h ε G hx hε hh hpass hd hdec hloc; refine ⟨hd, hdec, hloc, ?_⟩
  have hσ := hT.σ_pos; have hκ := hT.κ_pos
  have hδ : 0 < T.decayRate := div_pos hκ (by norm_num)
  choose q hq using flat_limit (L := T.L) (t := t) (n₀ := T.n₀) (G := G)
    (σ := 9 / 8 * T.σ) (C := 2⁻¹ ^ 4 * ε) (by positivity) hδ (by positivity) hloc
  obtain ⟨hm, hx0, hfl⟩ := hy.2 x hx; refine ⟨q, hq, fun X μ ν hX hμν => ?_⟩
  have hxr : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hCE : 0 < T.CE := one_pos.trans_le hy.1; obtain ⟨qF, hqF, hqF'⟩ := hf t x ε h hx hε hh
  obtain ⟨vF, hvF, hvFb⟩ := hqF' X μ ν hX hμν; simp only [planeCoefficient_eq X hμν] at hvF ⊢
  let K := T.CE * ε * x ^ (-(1 / 2 : ℝ))
  have hK₀ : 0 ≤ K := by unfold K; positivity
  have hc := sum_plane_comparison (n₀ := max T.n₀ (2 * frameRadius x + 3)) (κ := T.κ / 2 ^ 5)
    (by positivity) (add_nonneg hK₀ hK₀) X μ ν hq hqF hvF (hvFb.trans (add_nonneg hK₀ hK₀))
    (fun n hn b b' hb hb' => by
      let F := cubicTorusFrame T.L t n; let d := bondSpan (0 : F.Cell) (bondsAt 0 ![b,b'])
      let u := secondDerivAtUniform (expansionAtFrameFamily T false x h) T.L t n b b' X X
      have hd : T.κ / 2 ^ 5 / 2 ^ 6 = T.decayRate / 2 := by unfold StepParameters.decayRate; ring
      rw [add_mul, hd]; refine (abs_sub_le _ u _).trans (add_le_add ?_ ?_)
      · refine (hpass n (show T.n₀ ≤ n by omega) b b' X hX u (K * Real.exp (-(T.κ / 2 ^ 6 * d))) ?_).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₀)
        · exact @fun φ hφ => (hone t x φ h ε hx hε hφ hh).near_block F ⟨rfl, rfl, n, fun _ => rfl, by omega⟩ 0
            (uniformField _ _) 2 (bondsAt 0 ![b, b']) ![X, X] (uniformField_small (by positivity))
            le_rfl (by intro l; fin_cases l <;> simpa using hX)
        change -(T.κ / 2 ^ 6 * d) ≤ -(T.decayRate / 2 * d)
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by unfold StepParameters.decayRate; linarith)
          (Nat.cast_nonneg _))
      · refine (flat_frame_gap T hT hx hε hh (ht ε hε) hm (by omega) b b' hb hb' hX).trans ?_
        refine (div_decay_le_product T.L hδ hε hfl d).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε.le hy.1) hxr)
  obtain ⟨v, hv, hvb⟩ := hc; refine ⟨v, hv, ?_⟩
  exact hvb.trans_eq (by rw [← hA]; dsimp [K]; ring)
end MeanHessian
open MeanHessian in
theorem meanHessianAtUniform_holds (hone : singleTorusMeanStatement)
    (hF : flatLimitOfFamilyStatement) (hTr : TransportAtEveryScale) : meanHessianAtUniformStatement := by
  have H := (EventuallyInParameters.and hone hF).and (EventuallyInParameters.and hTr eventually_couplingThresholdAt)
  refine EventuallyInParameters.of_CE_rescaling (fun κ _ => 2 * (1 + (∑' b, bondWeight (κ / 2 ^ 5 / 2 ^ 7) b) ^ 2))
    (fun κ _ _ => by positivity) (fun T hT h => ?_) H
  obtain ⟨⟨h1, hf⟩, ht, hy⟩ := h
  have hT' : StepParameters.IsOrdered
      { T with CE := T.CE / (2 * (1 + (∑' b, bondWeight (T.κ / 2 ^ 5 / 2 ^ 7) b) ^ 2)) } :=
    ⟨hT.one_le_a, hT.odd_L, hT.chain_admissible, hT.κ_pos, hT.η₃_pos, hT.η₃_le_one, hT.σ_pos, hT.cutoff, hT.one_le_E⟩
  exact meanHessian_at _ hT' h1 hf ht hy T.CE (div_mul_cancel₀ _ (by positivity))
end YangMills.Construction.SummableBounds
