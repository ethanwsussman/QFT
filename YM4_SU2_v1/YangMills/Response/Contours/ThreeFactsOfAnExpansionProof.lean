import YangMills.Response.TheArrayPaysItsLumps
import YangMills.Polymers.Contours.FieldOfASettingIsBorel
open scoped Classical
open MeasureTheory
namespace YangMills.Construction.TorusLumps
open BlockAverages TorusFields TorusMirror LumpContours
section Bounds
variable {ℓ : StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional} {f : LocalDensity} {n : ℕ}
theorem StepParameters.weight_zero (ℓ : StepParameters) : ℓ.weight 0 = 1 := by simp [StepParameters.weight]
theorem mixedDeriv_of_fin_zero (G : TorusField n → ℝ) (W : TorusField n) (c : Fin 0 → TorusBond n)
    (X : Fin 0 → imaginaryQuaternions) : mixedDeriv G W c X = G W := by
  rw [mixedDeriv, iteratedFDeriv_zero_apply, perturb_zero]
theorem fieldsAgreeNear_zero (W W' : TorusField n) (y : TorusSite n) : FieldsAgreeNear W W' y y 0 := fun b hb => by
  exfalso; have h1 := hb.1 b.2; have h2 := hb.2 b.2
  simp only [Nat.cast_zero, abs_nonpos_iff] at h1
  simp [h1] at h2
theorem abs_centered_of_flat_comparison {y : TorusSite n} {W : TorusField n} {A : ℝ}
    (h : FieldsAgreeNear W (trivialField n) y y 0 →
      ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
        (∀ l, BondOffsetInBox 0 (b l)) → AreUnitVectors X →
        |mixedDeriv (centered f n y) W (fun l => bondFrom y (b l)) X -
          mixedDeriv (centered f n y) (trivialField n) (fun l => bondFrom y (b l)) X| ≤ A) :
    |centered f n y W| ≤ A := by
  have hz := h (fieldsAgreeNear_zero _ _ _) 0 (fun l => l.elim0) (fun l => l.elim0)
    (by omega) (fun l => l.elim0) (fun l => l.elim0)
  rw [mixedDeriv_of_fin_zero, mixedDeriv_of_fin_zero] at hz; simpa [centered] using hz
theorem abs_centered_le_of_isCold [NeZero n] (hfit : ℓ.Admissible) (hc : ColdExpansion ℓ t x D f)
    (hn : ℓ.n₀ ≤ n) (y : TorusSite n) (W : TorusField n) (hW : IsCold ℓ.threshold W) : |centered f n y W| ≤ ℓ.E := by
  have hn2 : 2 < n := by have := hfit.n₀_ge; omega
  have hflat := TorusFields.isCold_trivialField_of_pos hfit.σ_pos n
  simpa [StepParameters.weight_zero] using abs_centered_of_flat_comparison
    (hc.local_density n n hn hn y y W (trivialField n) 0 (by omega) (by omega) hW hflat)
variable {Λ : LabelSpace} {Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
  {Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ}
  {φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
theorem abs_density_le_of_far_from_hull [NeZero n] (hfit : ℓ.Admissible) (hE : 1 ≤ ℓ.E)
    (hfl : 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange x) (hc : ColdExpansion ℓ t x D f) (hh : HullExpansion ℓ t x D f Λ Dq Φ φ)
    (hs : IsBlockTorusSide ℓ n) (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (y : TorusSite n)
    (hY : IsHullState ℓ (clusterRange x) W Y) (hnz : ∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0)
    (hfar : ∀ z ∈ Y, (clusterRange x : ℝ) / 4 ≤ _root_.YangMills.Construction.TorusFields.supDist y z) : |φ n y W Y ω| ≤ 2 * ℓ.E := by
  by_cases hYe : Y = ∅
  · subst hYe; rw [hh.empty n hs W ω y hY]
    have := abs_centered_le_of_isCold hfit hc hs.coarse_floor y W (isCold_of_isHullState_empty hfit hs.1 hY)
    linarith
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
  set r := clusterRange x with hr; set m := r / 4 - 2 with hm
  have hn₀ := hfit.n₀_ge; have hm3 : 2 ≤ m := by omega
  have hdist (v) (hv : v ∈ Y) : m + 2 ≤ TorusFields.supDist y v := by
    have h : r ≤ 4 * TorusFields.supDist y v := by
      exact_mod_cast (show (r : ℝ) ≤ 4 * TorusFields.supDist y v by linarith [hfar v hv])
    omega
  have hside : 2 * m + 2 < n := by
    have := ClusterExpansionOfAStep.supDist_le_half_card y z
    have := hdist z hz; omega
  have hnotY : ∀ h, OffsetInBox m h → y + siteOfInt h ∉ Y := fun h hh hmem => by
    have := TorusFields.supDist_add_le_of_offsetInBox y hh
    have := hdist _ hmem; omega
  have : NeZero (4 * m) := ⟨by omega⟩
  have hcold : IsCold ℓ.threshold (mirrorField m y W) := by
    refine isCold_mirrorField (by omega) y W hfit.σ_pos fun a μ ν hlt hcorn => ?_; by_contra hcon
    have h1 := mem_torusHotSites_of_mem_plaquetteVertices hfit hs.1 hlt (not_lt.mp hcon)
      (base_mem_plaquetteVertices (y + siteOfInt a) μ ν)
    have hbase : OffsetInBox m a := by simpa using hcorn 0 (by simp [plaquetteOffsets])
    exact hnotY a hbase (hY.1 (subset_thickening_self _ _ h1))
  let ω' : (∅ : Finset (TorusSite (4 * m))) → Λ.Ω := fun u => absurd u.2 (Finset.notMem_empty _)
  have hagree : StatesAgreeNear ℓ W (mirrorField m y W) Y ∅ ω ω' y 0 m := by
    refine ⟨hside, by omega, fun b hb => ?_, fun h hh' => ?_, fun h _ _ hz' _ => ?_, ?_⟩
    · simp only [bondFrom, zero_add]; exact (mirrorField_siteOfInt hm3 y W b hb).symm
    · simp [hnotY h hh']
    · exact absurd hz' (Finset.notMem_empty _)
    · exact fun ⟨h, hh', hmem⟩ => absurd hmem (hnotY h hh')
  have hmfl : (r : ℝ) / 64 ≤ m := by
    have h : (r : ℝ) ≤ 64 * m := by exact_mod_cast (show r ≤ 64 * m by omega)
    linarith
  have hf := hh.forget_cold n (4 * m) hs (by omega) W (mirrorField m y W) Y ω ω' y 0 m hY hcold hnz hmfl hagree
  have hone := abs_centered_le_of_isCold hfit hc (n := 4 * m) (by omega) 0 (mirrorField m y W) hcold
  have hexp : Real.exp (-ℓ.decayRate * m) ≤ 1 := by
    have := hfit.rt_pos
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by unfold StepParameters.decayRate; positivity)) (by positivity))
  linarith [abs_sub_abs_le_abs_sub (φ n y W Y ω) (centered f (4 * m) 0 (mirrorField m y W))]
theorem scoredHullMass_le_price [NeZero n] (hfit : ℓ.Admissible) (hE : 1 ≤ ℓ.E) (hx : 0 < x)
    (hfl : 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange x) (hc : ColdExpansion ℓ t x D f) (hh : HullExpansion ℓ t x D f Λ Dq Φ φ)
    {s : Λ.Ω → ℝ} (hprice : WeightedResponses.PriceBoundsScore ℓ x Λ Φ φ s) (hs : IsBlockTorusSide ℓ n) (W : TorusField n) :
    (∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange x) W),
      ∫⁻ ω, ENNReal.ofReal (Dq n W Y ω * Real.exp (∑ y : Y, s (ω y))) ∂(Measure.pi fun _ : Y => Λ.μ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (TorusSite n) * (D n (trivialField n) *
        Real.exp (2 * ℓ.E * Fintype.card (TorusSite n) -
          x * actionAtLevel ℓ.coupling ℓ.side t (Finset.univ \ TorusLumps.thickening lumpRange (torusHotSites ℓ W)) W -
          x * ℓ.κ * ℓ.threshold ^ 2 * ((torusHotLumps ℓ W).card : ℝ)))) := by
  have hD1 := hc.positive n hs.coarse_floor _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos n)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ Fintype.card (TorusSite n))]
  refine sum_over_finsets_le _ fun Y hYm => ?_
  have hY : IsHullState ℓ (clusterRange x) W Y := (Finset.mem_filter.mp hYm).2
  have hfil : (torusHotLumps ℓ W).filter (· ⊆ Y) = torusHotLumps ℓ W := by
    refine Finset.filter_true_of_mem fun l hl z hz => hY.1 ?_
    exact subset_thickening_self _ _ (Finset.mem_biUnion.mpr ⟨l, hl, hz⟩)
  refine scoredHullLabelIntegral_le_of_density (by linarith : 0 ≤ ℓ.E) hh hprice hs W Y hY hD1.le _ _ le_rfl ?_
    fun ω y hnz hfar => (le_abs_self _).trans (abs_density_le_of_far_from_hull hfit hE hfl hc hh hs W Y ω y hY hnz hfar)
  exact hfil.symm ▸ le_add_of_nonneg_right (by positivity [hfit.κ₁_pos])
theorem scoredHullMass_le : ResponseInTheExpansion.ScoredMassStatement := by
  intro ℓ t x D f Λ Dq Φ φ s hfit hE hx hfl hc hh hprice n _ hs W
  have hD1 := hc.positive n hs.coarse_floor _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos n)
  refine (scoredHullMass_le_price hfit hE hx hfl hc hh hprice hs W).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ Fintype.card (TorusSite n))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  refine (sub_le_self _ ?_).trans (sub_le_self _ ?_)
  · positivity [hfit.κ_pos]
  · exact mul_nonneg hx.le (TorusFields.actionAtLevel_nonneg (by have := hfit.a_ge; linarith) _ _ _ _)
end Bounds
theorem expansionBasicBounds : ExpansionBasicBounds := fun ℓ t x D f Λ Dq Φ φ hfit hE hx hfl hc hh => by
  refine ⟨fun n _ hn y W hW => abs_centered_le_of_isCold hfit hc hn y W hW, fun n _ hs W Y ω y hY hnz hfar =>
    abs_density_le_of_far_from_hull hfit hE hfl hc hh hs W Y ω y hY hnz hfar, fun n _ hs W => ?_⟩
  have hD1 := hc.positive n hs.coarse_floor _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos n)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simpa only [Finset.sum_const_zero, Real.exp_zero, mul_one, hh.sum n hs W] using
    scoredHullMass_le ℓ t x D f Λ Dq Φ φ _ hfit hE hx hfl hc hh
      (WeightedResponses.PriceBoundsScore.zero_of_hull hh) n hs W
theorem functionalBoundByLumpPrice_holds : HullsInEveryVolume.functionalBoundByLumpPrice := by
  intro ℓ t x D f Λ Dq Φ φ hfit hE hx hfl hc hh n _ hs W
  have hD1 := hc.positive n hs.coarse_floor _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos n)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simpa only [Finset.sum_const_zero, Real.exp_zero, mul_one, hh.sum n hs W] using
    scoredHullMass_le_price hfit hE hx hfl hc hh (WeightedResponses.PriceBoundsScore.zero_of_hull hh) hs W
end YangMills.Construction.TorusLumps
