import YangMills.Response.KernelOfTheCurlOnABoxProof
import YangMills.Polymers.Contours.DifferencesOfTheDensities
noncomputable section
namespace YangMills.Construction
open scoped Quaternion
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps FieldMoves StepSettings
  ExponentialSums TorusMirror DensityDifferences
abbrev MirrorDensities.offset {m : ℕ} (z y : TorusSite m) : Fin 4 → ℤ := offsetFrom z y
open MirrorDensities
theorem MirrorDensities.add_siteOfInt_offset {m : ℕ} [NeZero m] (z y : TorusSite m) : z + siteOfInt (offset z y) = y :=
  add_siteOfInt_offsetFrom z y
theorem MirrorDensities.abs_offset_le {m : ℕ} [NeZero m] (z y : TorusSite m) (i : Fin 4) :
    |offset z y i| ≤ (_root_.YangMills.Construction.TorusFields.supDist y z : ℤ) := by
  have : (offset z y i).natAbs ≤ TorusFields.supDist y z := (TorusFields.supDist_le_iff y z _).mp le_rfl i
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
def MirrorDensities.mirrorBond {N : ℕ} (r : ℕ) (z : TorusSite N) (b : TorusBond N) : TorusBond (4 * r) :=
  (siteOfInt (offset z b.1), b.2)
private theorem mirrorBond_eq_iff {N r : ℕ} [NeZero N] [NeZero (4 * r)] (hN : 3 * r < N)
    {z : TorusSite N} {c : TorusBond N} {g : Fin 4 → ℤ} (i : Fin 4) (hc : TorusFields.supDist c.1 z ≤ r / 2)
    (hg : OffsetInBox r g) : c = (z + siteOfInt g, i) ↔ mirrorBond r z c = (siteOfInt g, i) := by
  have eq {m : ℕ} [NeZero m] (hm : 2 * r < m) :
      (siteOfInt (offset z c.1) : TorusSite m) = siteOfInt g ↔ offset z c.1 = g := by
    refine ⟨fun he => TorusLumps.eq_of_siteOfInt_eq he fun j => ?_, congrArg _⟩
    exact (abs_sub _ _).trans_lt (by have := abs_offset_le z c.1 j; have := hg j; omega)
  have hz : c.1 = z + siteOfInt g ↔ (siteOfInt (offset z c.1) : TorusSite N) = siteOfInt g := by
    exact ⟨fun e => add_left_cancel ((add_siteOfInt_offset _ _).trans e),
      fun e => (add_siteOfInt_offset z c.1).symm.trans (congrArg (z + ·) e)⟩
  rw [Prod.ext_iff, Prod.ext_iff]
  exact and_congr ((hz.trans (eq (by omega))).trans (eq (m := 4 * r) (by have := NeZero.ne (4 * r); omega)).symm) Iff.rfl
theorem MirrorDensities.fieldsAgreeNear_perturb_mirror {N r : ℕ} [NeZero N] (hr : 2 ≤ r) (hN : 3 * r < N)
    (z : TorusSite N) (W : TorusField N)
    (c : Fin 2 → TorusBond N) (X : Fin 2 → imaginaryQuaternions) (σ : Fin 2 → ℝ) (hc : ∀ l, _root_.YangMills.Construction.TorusFields.supDist (c l).1 z ≤ r / 2)
    (y : TorusSite N) (hy : _root_.YangMills.Construction.TorusFields.supDist y z ≤ r / 2) (m : ℕ) (hm : m + r / 2 ≤ r) :
    FieldsAgreeNear (perturb c X σ W) (perturb (fun l => mirrorBond r z (c l)) X σ (mirrorField r z W))
      y (siteOfInt (offset z y)) m := by
  have : NeZero (4 * r) := ⟨by omega⟩
  rintro ⟨g, i⟩ hb; set o := offset z y with ho
  have hoy (j) : |o j| ≤ ((r / 2 : ℕ) : ℤ) := (abs_offset_le z y j).trans (by exact_mod_cast hy)
  have hsum : ∀ a : Fin 4 → ℤ, OffsetInBox m a → OffsetInBox r (o + a) := fun a ha j => by
    have h1 := hoy j; have h2 := ha j
    have h3 : ((m : ℤ) + ((r / 2 : ℕ) : ℤ)) ≤ r := by exact_mod_cast hm
    exact le_trans (b := |o j| + |a j|) (abs_add_le _ _) (by linarith)
  have hbox : BondOffsetInBox r (o + g, i) := ⟨hsum g hb.1, by
    have := hsum _ hb.2
    rwa [← add_assoc] at this⟩
  have e1 : (bondFrom y (g, i)).1 = z + siteOfInt (o + g) := by
    simp only [bondFrom]; rw [add_siteOfInt_add, ho, add_siteOfInt_offset]
  have e2 : (bondFrom (siteOfInt o : TorusSite (4 * r)) (g, i)).1 = siteOfInt (o + g) := by
    simp only [bondFrom]; rw [siteOfInt_add]
  show perturb c X σ W (bondFrom y (g, i)).1 i = _
  simp only [show (bondFrom (siteOfInt o : TorusSite (4 * r)) (g, i)).2 = i from rfl]
  rw [e1, e2, BondMoves.perturb_eq_expUnit_mul, BondMoves.perturb_eq_expUnit_mul,
    mirrorField_siteOfInt hr z W (o + g, i) hbox, BondMoves.bondMoveLinear_apply, BondMoves.bondMoveLinear_apply]
  congr 2; exact Finset.sum_congr rfl fun l _ => if_congr (mirrorBond_eq_iff hN i (hc l) hbox.1) rfl rfl
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n}
theorem MirrorDensities.supDist_le_supportDiam {m k : ℕ} (y : TorusSite m) (c : Fin k → TorusBond m) (l : Fin k) :
    _root_.YangMills.Construction.TorusFields.supDist y (c l).1 ≤ supportDiam y c :=
  (Finset.le_sup (f := fun l : Fin k => _root_.YangMills.Construction.TorusFields.supDist y (c l).1) (Finset.mem_univ l)).trans (le_max_left _ _)
theorem MirrorDensities.supDist_bonds_le_supportDiam {m k : ℕ} (y : TorusSite m) (c : Fin k → TorusBond m)
    (l l' : Fin k) : TorusFields.supDist (c l).1 (c l').1 ≤ supportDiam y c :=
  (LevelAction.supDist_le_bondListSpread c l l').trans (le_max_right _ _)
theorem MirrorDensities.div_weight_le_mul_exp (ℓ : TorusLumps.StepParameters) {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    A / ℓ.weight m ≤ A * Real.exp (-ℓ.weightRate * m) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hA (Real.exp_pos _) (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
theorem MirrorDensities.centered_alongPair_bounds {ℓ : TorusLumps.StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional}
    {f : LocalDensity} (hc : ColdExpansion ℓ t x D f)
    {M : ℕ} [NeZero M] (hM : ℓ.n₀ ≤ M) (y : TorusSite M) {c : Fin 2 → TorusBond M} {X : Fin 2 → imaginaryQuaternions}
    {W : TorusField M} (hcomm : CommutingPair c X) {σ : Fin 2 → ℝ} (hcold : IsCold ℓ.threshold (perturb c X σ W)) :
    ContDiffAt ℝ 3 (alongPair (centered f M y) c X W) σ ∧ ∀ (k : ℕ) (ι : Fin k → Fin 2), 1 ≤ k → k ≤ 3 →
      AreUnitVectors X → |iteratedFDeriv ℝ k (alongPair (centered f M y) c X W) σ fun l => Pi.single (ι l) 1| ≤
        (if k = 3 then ℓ.E₃ else ℓ.E) / ℓ.weight (supportDiam y (c ∘ ι)) := by
  have hC : ContDiffAt ℝ 3 (alongPair (centered f M y) c X W) σ :=
    contDiffAt_alongPair hcomm σ ((hc.smooth M hM y (perturb c X σ W) hcold 2 c X).sub contDiffAt_const)
  refine ⟨hC, fun k ι k1 k3 hu => ?_⟩
  have hCk : ContDiffAt ℝ k (alongPair (centered f M y) c X W) σ := hC.of_le (by exact_mod_cast k3)
  rw [← mixedDeriv_perturb_eq_iteratedFDeriv hcomm ι σ hCk]
  unfold mixedDeriv centered; rw [iteratedFDeriv_sub_const_apply k1]
  exact hc.decay M hM y _ hcold k (c ∘ ι) (X ∘ ι) k1 k3 fun l => hu (ι l)
def MirrorDensities.nearBall (R : StepSetup) {N : ℕ} [NeZero N] (z : TorusSite N) : Finset (TorusSite N) :=
  Finset.univ.filter fun y => _root_.YangMills.Construction.TorusFields.supDist y z ≤ R.range / 2
def MirrorDensities.mirrorCentered (R : StepSetup) {N : ℕ} (z : TorusSite N) (c : Fin 2 → TorusBond N) (X : Fin 2 →
    imaginaryQuaternions) (W : TorusField N) (y : TorusSite N) : (Fin 2 → ℝ) → ℝ := alongPair (centered R.density
    (4 * R.range) (siteOfInt (offset z y))) (fun l => mirrorBond R.range z (c l)) X (mirrorField R.range z W)
def StepSettings.ChartSetting.nearSum (s : ChartSetting R n) (z : TorusSite (n * R.params.side)) (c : Fin 2 →
    TorusBond (n * R.params.side)) (X : Fin 2 → imaginaryQuaternions) (W : TorusField (n * R.params.side)) :
    (Fin 2 → ℝ) → ℝ := alongPair s.densityAt c X W - fun σ => ∑ y ∈ nearBall R z, mirrorCentered R z c X W y σ
structure StepSettings.ChartSetting.NearFreePair (s : ChartSetting R n) (τ ε θ : ℝ) (W : TorusField (n * R.params.side))
    (c : Fin 2 → TorusBond (n * R.params.side)) (X : Fin 2 → imaginaryQuaternions) : Prop where
  norm_exp_sub_one_le : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ → ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε
  θ_pos : 0 < θ
  θ_lt : θ + 4 * ε < R.params.threshold
  isNear : s.IsNear θ W
  mem_free : ∀ l, c l ∈ s.free
  areUnitVectors : AreUnitVectors X
  commuting : CommutingPair c X
  supDist_le : ∀ l, _root_.YangMills.Construction.TorusFields.supDist (c l).1 (c 0).1 ≤ R.range / 2
  support_nonempty : s.support.Nonempty
variable {τ ε θ : ℝ} {W : TorusField (n * R.params.side)} {c : Fin 2 → TorusBond (n * R.params.side)}
  {X : Fin 2 → imaginaryQuaternions}
theorem StepSettings.ChartSetting.NearFreePair.three_mul_range_lt (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) : 3 * R.range < n * R.params.side := by
  obtain ⟨z₀, hz⟩ := p.support_nonempty
  have h1 := h.isAdmissible.far_from_support (c 0) (p.mem_free 0) z₀ (Finset.mem_union_left _ hz)
  have h2 := two_mul_supDist_le (c 0).1 z₀
  have h3 := h.range_large; omega
theorem StepSettings.ChartSetting.NearFreePair.isCold_mirrorField (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) : IsCold θ (mirrorField R.range (c 0).1 W) := by
  have hr := h.range_large
  refine TorusMirror.isCold_mirrorField (by omega) _ _ p.θ_pos fun a μ ν hlt hb => ?_
  have h0 : OffsetInBox R.range a := by simpa using hb 0 (by simp [plaquetteOffsets])
  refine p.isNear.curvature_lt (c 0) (p.mem_free 0) _ μ ν hlt ?_
  rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
  have := _root_.YangMills.Construction.TorusFields.supDist_add_le_of_offsetInBox (c 0).1 h0; omega
theorem StepSettings.ChartSetting.NearFreePair.isCold_perturb_mirror (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) : IsCold R.params.threshold
      (perturb (fun l => mirrorBond R.range (c 0).1 (c l)) X σ (mirrorField R.range (c 0).1 W)) := fun x μ ν hlt => by
  have a := p.isCold_mirrorField h x μ ν hlt
  have b := curvature_le_add_of_close (norm_perturb_sub_le p.norm_exp_sub_one_le
    (fun l => mirrorBond R.range (c 0).1 (c l)) p.areUnitVectors hτ (mirrorField R.range (c 0).1 W)) x μ ν
  linarith [p.θ_lt]
theorem StepSettings.ChartSetting.NearFreePair.commutingPair_mirror (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) : CommutingPair (fun l => mirrorBond R.range (c 0).1 (c l)) X := by
  have hr := h.range_large
  have : NeZero (4 * R.range) := ⟨by omega⟩
  refine Or.imp_left (fun hc he => hc ?_) p.commuting
  have hg : OffsetInBox R.range (offset (c 0).1 (c 1).1) := fun i =>
    (abs_offset_le _ _ i).trans (by have := p.supDist_le 1; omega)
  have hEq := (mirrorBond_eq_iff (p.three_mul_range_lt h) (c 1).2 (p.supDist_le 0) hg).mpr he
  rwa [add_siteOfInt_offset] at hEq
theorem StepSettings.ChartSetting.NearFreePair.abs_siteDensity_sub_mirrorCentered_le (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) {σ : Fin 2 → ℝ}
    (hτ : ∀ l, |σ l| ≤ τ) {y : TorusSite (n * R.params.side)} (hy : _root_.YangMills.Construction.TorusFields.supDist y (c 0).1 ≤ R.range / 2) :
    |R.siteDensity (n * R.params.side) y (perturb c X σ W) s.support s.labelling - mirrorCentered R (c 0).1 c X W y σ| ≤
      Real.exp (-R.params.decayRate * ((R.range / 2 - 2 : ℕ) : ℝ)) := by
  have hr := h.range_large; have hN := p.three_mul_range_lt h
  have : NeZero (4 * R.range) := ⟨by omega⟩
  have hg₁ := h.isNear_perturb p.norm_exp_sub_one_le p.θ_lt.le p.isNear p.mem_free p.areUnitVectors hτ
  set m := R.range / 2 - 2 with hm
  have hmr : (R.range : ℝ) / 64 ≤ (m : ℝ) := by
    have : R.range ≤ 64 * m := by omega
    linarith [(show (R.range : ℝ) ≤ 64 * (m : ℝ) by exact_mod_cast this)]
  refine h.expansions.2.forget_cold (n * R.params.side) (4 * R.range) h.isBlockTorusSide (by omega) _ _ s.support
    s.labelling (fun z => (Finset.notMem_empty _ z.2).elim) y (siteOfInt (offset (c 0).1 y)) m (hg₁.isHullState h)
    (p.isCold_perturb_mirror h hτ) (h.clusterFactor_ne_zero hg₁) hmr ?_
  have hclear (a) (ha : OffsetInBox m a) : y + siteOfInt a ∉ s.support := fun hmem => by
    have h1 := h.isAdmissible.far_from_support (c 0) (p.mem_free 0) _ (Finset.mem_union_left _ hmem)
    have h2 := TorusFields.supDist_triangle_left (c 0).1 y (y + siteOfInt a)
    have h3 := TorusFields.supDist_add_le_of_offsetInBox y ha; omega
  exact ⟨by omega, by omega, fieldsAgreeNear_perturb_mirror (by omega) hN _ W c X σ p.supDist_le y hy m (by omega),
    fun a ha => by simp [hclear a ha], fun _ _ _ hz' _ => (Finset.notMem_empty _ hz').elim,
    fun ⟨a, ha, hmem⟩ => (hclear a ha hmem).elim⟩
def StepSettings.ChartSetting.nearTerm (s : ChartSetting R n) (z : TorusSite (n * R.params.side))
    (c : Fin 2 → TorusBond (n * R.params.side)) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField (n * R.params.side)) (y : TorusSite (n * R.params.side)) (σ : Fin 2 → ℝ) : ℝ :=
  R.siteDensity (n * R.params.side) y (perturb c X σ W) s.support s.labelling -
    if _root_.YangMills.Construction.TorusFields.supDist y z ≤ R.range / 2 then mirrorCentered R z c X W y σ else 0
theorem StepSettings.ChartSetting.nearSum_eq_sum (s : ChartSetting R n) (z : TorusSite (n * R.params.side))
    (c : Fin 2 → TorusBond (n * R.params.side)) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField (n * R.params.side)) (σ : Fin 2 → ℝ) : s.nearSum z c X W σ = ∑ y, s.nearTerm z c X W y σ := by
  unfold ChartSetting.nearSum ChartSetting.nearTerm nearBall
  simp only [Pi.sub_apply, alongPair, ChartSetting.densityAt, Finset.sum_sub_distrib, Finset.sum_filter]
private theorem abs_nearTerm_corner_sub_le (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) (hδ : 0 < R.params.decayRate) {t u : ℝ}
    (ht : |t| ≤ τ) (hu : |u| ≤ τ) (y : TorusSite (n * R.params.side)) :
    |s.nearTerm (c 0).1 c X W y ![t, u] - s.nearTerm (c 0).1 c X W y ![0, u]| ≤ 2 * siteWeight R R.range (c 0).1 y := by
  have hr := h.range_large; have hτ0 := (abs_nonneg _).trans ht
  have ht' : ∀ l : Fin 2, |(![t, u] : Fin 2 → ℝ) l| ≤ τ := fun l => by
    fin_cases l <;> simp [ht, hu]
  have hzero : ∀ l : Fin 2, |(![0, u] : Fin 2 → ℝ) l| ≤ τ := fun l => by
    fin_cases l <;> simp [hτ0, hu]
  by_cases hy : _root_.YangMills.Construction.TorusFields.supDist y (c 0).1 ≤ R.range / 2
  · simp only [ChartSetting.nearTerm, if_pos hy]
    have b := exp_le_siteWeight (R := R) (r := R.range) hδ le_rfl hy; rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((p.abs_siteDensity_sub_mirrorCentered_le h ht' hy).trans b)
      ((p.abs_siteDensity_sub_mirrorCentered_le h hzero hy).trans b))
  · simp only [ChartSetting.nearTerm, if_neg hy, sub_zero]
    have gd (σ : Fin 2 → ℝ) (hσ : ∀ l, |σ l| ≤ τ) : s.IsNear (θ + 4 * ε) (perturb c X σ W) :=
      h.isNear_perturb p.norm_exp_sub_one_le p.θ_lt.le p.isNear p.mem_free p.areUnitVectors hσ
    have hm : R.range ≤ 64 * (_root_.YangMills.Construction.TorusFields.supDist y (c 0).1 - 2) := by omega
    have hm' : (R.range : ℝ) ≤ 64 * ((_root_.YangMills.Construction.TorusFields.supDist y (c 0).1 - 2 : ℕ) : ℝ) := by
      exact_mod_cast hm
    have b := (h.abs_siteDensity_sub_le_of_agree (gd _ ht') (gd _ hzero) (c 0)
      (fun x i hne => perturb_corner_fst c X W t u x i hne) y _ (by omega) (by linarith)).trans
      (exp_le_siteWeight (R := R) (r := R.range) (y := y) (z := (c 0).1) hδ (not_le.mp hy).le le_rfl)
    linarith [show 0 ≤ siteWeight R R.range (c 0).1 y by unfold siteWeight; positivity]
theorem StepSettings.ChartSetting.NearFreePair.abs_differences_nearSum_le (p : s.NearFreePair τ ε θ W c X)
    (h : s.Hypotheses) (hδ : 0 < R.params.decayRate) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ) :
    |s.nearSum (c 0).1 c X W ![t, 0] - s.nearSum (c 0).1 c X W 0| ≤
      R.differenceConstant * Real.exp (-R.params.decayRate * R.range / 4) ∧
    |s.nearSum (c 0).1 c X W ![t, t] - s.nearSum (c 0).1 c X W ![t, 0] - s.nearSum (c 0).1 c X W ![0, t] +
        s.nearSum (c 0).1 c X W 0| ≤ R.differenceConstant * Real.exp (-R.params.decayRate * R.range / 4) := by
  have hat : |t| ≤ τ := by rwa [abs_of_nonneg ht0]
  have bound (u : ℝ) (hu : |u| ≤ τ) : |s.nearSum (c 0).1 c X W ![t, u] - s.nearSum (c 0).1 c X W ![0, u]| ≤
        R.differenceConstant * Real.exp (-R.params.decayRate * R.range / 4) / 2 := by
    simp only [ChartSetting.nearSum_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_div_iff₀' zero_lt_two).mpr ?_); rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (sum_siteWeight_le R.range (c 0).1 hδ)
    linarith only [abs_nearTerm_corner_sub_le p h hδ hat hu y]
  rw [← pair_zero]; have h0 := bound 0 (by simpa using ht0.trans ht)
  exact ⟨by linarith only [h0, (abs_nonneg _).trans h0], by linarith only [abs_second_difference_le (bound t hat) h0]⟩
end YangMills.Construction

namespace YangMills.Construction.StepSettings
open scoped Quaternion
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps FieldMoves MirrorDensities
  ExponentialSums
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n}
variable {τ ε θ : ℝ} {W : TorusField (n * R.params.side)} {c : Fin 2 → TorusBond (n * R.params.side)}
  {X : Fin 2 → imaginaryQuaternions}
theorem ChartSetting.NearFreePair.supDist_le_mirror_offset (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses)
    {u v : TorusSite (n * R.params.side)}
    (hu : _root_.YangMills.Construction.TorusFields.supDist u (c 0).1 ≤ R.range / 2) (hv : _root_.YangMills.Construction.TorusFields.supDist v (c 0).1 ≤ R.range / 2) :
    _root_.YangMills.Construction.TorusFields.supDist u v ≤ _root_.YangMills.Construction.TorusFields.supDist (siteOfInt (offset (c 0).1 u) : TorusSite (4 * R.range)) (siteOfInt (offset (c 0).1 v)) := by
  have hr := h.range_large
  have : NeZero (4 * R.range) := ⟨by omega⟩
  let g := offset (c 0).1 u; let g' := offset (c 0).1 v
  have hk (i) : |(g - g') i| ≤ R.range := by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by
      have := abs_offset_le (c 0).1 u i; have := abs_offset_le (c 0).1 v i
      unfold g g'
      omega)
  have hs := BlockOffsets.supDist_translated_offsets (c 0).1 (a := g) (b := g')
    (fun i => by have := hk i; have := p.three_mul_range_lt h; omega)
  have hm := BlockOffsets.supDist_translated_offsets (0 : TorusSite (4 * R.range)) (a := g) (b := g')
    (fun i => by have := hk i; omega)
  simp only [g, g', zero_add, add_siteOfInt_offset] at hs hm; exact hs.le.trans hm.ge
theorem ChartSetting.NearFreePair.mirrorCentered_bounds (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses)
    {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) (y : TorusSite (n * R.params.side)) :
    ContDiffAt ℝ 3 (mirrorCentered R (c 0).1 c X W y) σ ∧ ∀ (k : ℕ) (ι : Fin k → Fin 2), 1 ≤ k → k ≤ 3 →
      |iteratedFDeriv ℝ k (mirrorCentered R (c 0).1 c X W y) σ fun l => Pi.single (ι l) 1| ≤
        (if k = 3 then R.params.E₃ else R.params.E) / R.params.weight
          (supportDiam (siteOfInt (offset (c 0).1 y) : TorusSite (4 * R.range))
            ((fun l => mirrorBond R.range (c 0).1 (c l)) ∘ ι)) := by
  have hr := h.range_large
  have : NeZero (4 * R.range) := ⟨by omega⟩
  have hb := centered_alongPair_bounds h.expansions.1 (M := 4 * R.range) (by omega)
    (siteOfInt (offset (c 0).1 y)) (p.commutingPair_mirror h) (p.isCold_perturb_mirror h hτ)
  exact ⟨hb.1, fun k ι k1 k3 => hb.2 k ι k1 k3 p.areUnitVectors⟩
theorem componentBound_nonneg (h : s.Hypotheses) (k : ℕ) : 0 ≤ (if k = 3 then R.params.E₃ else R.params.E) := by
  split_ifs
  · exact h.admissible.E₃_pos.le
  · exact h.admissible.E_pos.le
theorem weightRate_pos (h : s.Hypotheses) : 0 < R.params.weightRate := by
  unfold TorusLumps.StepParameters.weightRate; positivity [h.admissible.rt_pos]
private theorem sum_le_mul_expLatticeSum {m : ℕ} [NeZero m]
    (sites : Finset (TorusSite m)) (f : TorusSite m → ℝ) (w : TorusSite m) {A r : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hf : ∀ y ∈ sites, f y ≤ A * Real.exp (-r * TorusFields.supDist y w)) : ∑ y ∈ sites, f y ≤ A * expLatticeSum r := by
  calc
    _ ≤ ∑ y ∈ sites, A * Real.exp (-r * TorusFields.supDist y w) := Finset.sum_le_sum hf
    _ ≤ ∑ y : TorusSite m, A * Real.exp (-r * TorusFields.supDist y w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => mul_nonneg hA (Real.exp_pos _).le
    _ = A * ∑ y : TorusSite m, Real.exp (-r * TorusFields.supDist y w) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_torus_exp_le hr w) hA
-- Spend rate r on summing over centres and keep d for the separation of the two bonds.
private theorem sum_le_of_weight {m : ℕ} [NeZero m] (p : TorusLumps.StepParameters) {A r d : ℝ} (hA : 0 ≤ A) (hr : 0 <
    r) (hd : 0 ≤ d) (hrd : r + d = p.weightRate) (u v : TorusSite m) {sites : Finset (TorusSite m)} {f : TorusSite m →
    ℝ} (hf : ∀ y ∈ sites, ∃ k, f y ≤ A / p.weight k ∧ TorusFields.supDist y u ≤ k ∧ TorusFields.supDist u v ≤ k) :
    ∑ y ∈ sites, f y ≤ A * expLatticeSum r * Real.exp (-d * TorusFields.supDist u v) := by
  rw [mul_right_comm A]; refine sum_le_mul_expLatticeSum sites f u hr (by positivity) fun y hy => ?_
  obtain ⟨k, hk, hu, hv⟩ := hf y hy; rw [mul_assoc, ← Real.exp_add]
  refine (hk.trans (div_weight_le_mul_exp p hA k)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  rw [← hrd, neg_add, add_mul, add_comm]
  exact add_le_add (mul_le_mul_of_nonpos_left (by exact_mod_cast hv) (neg_nonpos.mpr hd))
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hu) (neg_nonpos.mpr hr.le))
theorem ChartSetting.NearFreePair.sum_mirrorCentered_le (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses)
    {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) (k : ℕ) (ι : Fin k → Fin 2) (l l' : Fin k) (k3 : k ≤ 3)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hrd : r + d = R.params.weightRate) :
    ∑ y ∈ nearBall R (c 0).1, |iteratedFDeriv ℝ k (mirrorCentered R (c 0).1 c X W y) σ fun j => Pi.single (ι j) 1| ≤
      (if k = 3 then R.params.E₃ else R.params.E) * expLatticeSum r *
        Real.exp (-d * TorusFields.supDist (c (ι l)).1 (c (ι l')).1) := by
  refine sum_le_of_weight R.params (componentBound_nonneg h k) hr hd hrd _ _ fun y hy => ?_
  let b := (fun i => mirrorBond R.range (c 0).1 (c i)) ∘ ι
  let z := (siteOfInt (offset (c 0).1 y) : TorusSite (4 * R.range))
  exact ⟨supportDiam z b, (p.mirrorCentered_bounds h hτ y).2 k ι (Nat.zero_lt_of_lt l.isLt) k3,
    (p.supDist_le_mirror_offset h (Finset.mem_filter.mp hy).2 (p.supDist_le (ι l))).trans
      (MirrorDensities.supDist_le_supportDiam z b l),
    (p.supDist_le_mirror_offset h (p.supDist_le (ι l)) (p.supDist_le (ι l'))).trans
      (MirrorDensities.supDist_bonds_le_supportDiam z b l l')⟩
private theorem ChartSetting.NearFreePair.nearSum_derivatives
    (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses) {N₃ : ℝ}
    (hA : s.ActionSmooth N₃) (hx : 0 ≤ R.coupling) {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) :
    ContDiffAt ℝ 3 (s.nearSum (c 0).1 c X W) σ ∧ ∀ k : ℕ, k ≤ 3 → iteratedFDeriv ℝ k (s.nearSum (c 0).1 c X W) σ =
        iteratedFDeriv ℝ k (alongPair s.densityAt c X W) σ -
          ∑ y ∈ nearBall R (c 0).1, iteratedFDeriv ℝ k (mirrorCentered R (c 0).1 c X W y) σ := by
  have hAb := h.alongPair_bounds hA p.norm_exp_sub_one_le p.θ_lt p.isNear p.mem_free p.areUnitVectors p.commuting hx hτ
  have hG := fun y => (p.mirrorCentered_bounds h hτ y).1
  have hΨ : ContDiffAt ℝ 3 (fun σ' => ∑ y ∈ nearBall R (c 0).1, mirrorCentered R (c 0).1 c X W y σ') σ :=
    ContDiffAt.sum fun y _ => hG y
  refine ⟨hAb.1.sub hΨ, fun k hk => ?_⟩
  have hle : ((k : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  unfold ChartSetting.nearSum
  rw [iteratedFDeriv_sub_apply (hAb.1.of_le hle) (hΨ.of_le hle),
    iteratedFDeriv_fun_sum_apply fun y _ => (hG y).of_le hle]
theorem ChartSetting.NearFreePair.nearSum_bounds (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses) {N₃ : ℝ}
    (hA : s.ActionSmooth N₃) (hx : 0 ≤ R.coupling) {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) :
    ContDiffAt ℝ 3 (s.nearSum (c 0).1 c X W) σ ∧ ∀ (k : ℕ) (ι : Fin k → Fin 2), 2 ≤ k → k ≤ 3 →
      |iteratedFDeriv ℝ k (s.nearSum (c 0).1 c X W) σ fun l => Pi.single (ι l) 1| ≤
        (R.params.derivBound * R.coupling) ^ k + R.coupling * N₃ +
          (if k = 3 then R.params.E₃ else R.params.E) * expLatticeSum R.params.weightRate := by
  have hAb := h.alongPair_bounds hA p.norm_exp_sub_one_le p.θ_lt p.isNear p.mem_free p.areUnitVectors p.commuting hx hτ
  have hd := p.nearSum_derivatives h hA hx hτ; refine ⟨hd.1, fun k ι k2 k3 => ?_⟩
  simp only [hd.2 k k3, sub_apply, sum_apply]; let l : Fin k := ⟨0, by omega⟩
  have b2 := p.sum_mirrorCentered_le h hτ k ι l l k3 (weightRate_pos h) le_rfl (add_zero _)
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at b2
  exact (abs_sub _ _).trans (add_le_add (hAb.2 k ι k2 k3) ((Finset.abs_sum_le_sum_abs _ _).trans b2))
private theorem abs_le_of_mirror_sum {ι : Type*} {f : ι → ℝ} {S : Finset ι} {a D E : ℝ}
    (h : |a - ∑ i ∈ S, f i| ≤ D) (hs : ∑ i ∈ S, |f i| ≤ E) : |a| ≤ D + E := by
  simpa using (abs_add_le (a - ∑ i ∈ S, f i) (∑ i ∈ S, f i)).trans
    (add_le_add h ((Finset.abs_sum_le_sum_abs f S).trans hs))
theorem ChartSetting.NearFreePair.abs_firstDeriv_le (p : s.NearFreePair τ ε θ W c X) (h : s.Hypotheses) {N₃ : ℝ}
    (hA : s.ActionSmooth N₃) (hx : 0 ≤ R.coupling) (hδ : 0 < R.params.decayRate) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ τ) :
    |iteratedFDeriv ℝ 1 (alongPair s.densityAt c X W) 0 fun _ => Pi.single 0 1| ≤
      R.differenceConstant * Real.exp (-R.params.decayRate * R.range / 4) / t +
        ((R.params.derivBound * R.coupling) ^ 2 + R.coupling * N₃ +
          R.params.E * expLatticeSum R.params.weightRate) * t +
        R.params.E * expLatticeSum R.params.weightRate := by
  have sq (u : ℝ) (a : 0 ≤ u) (b : u ≤ t) (l) : |(![u, 0] : Fin 2 → ℝ) l| ≤ τ := by
    fin_cases l
    · simpa [abs_of_nonneg a] using b.trans ht
    · simpa using ht0.le.trans ht
  have h0 (l : Fin 2) : |(0 : Fin 2 → ℝ) l| ≤ τ := by simpa using ht0.le.trans ht
  have hU := abs_iteratedFDeriv_one_le_of_difference (U := s.nearSum (c 0).1 c X W) ht0
    (fun u a b => (p.nearSum_bounds h hA hx (sq u a b)).1.of_le (by norm_num))
    (fun u a b => by
      have := (p.nearSum_bounds h hA hx (sq u a b)).2 2 (fun _ => 0) (by norm_num) (by norm_num)
      rwa [if_neg (by norm_num)] at this)
    (p.abs_differences_nearSum_le h hδ ht0.le ht).1
  rw [(p.nearSum_derivatives h hA hx h0).2 1 (by norm_num)] at hU; simp only [sub_apply, sum_apply] at hU
  have hsum := p.sum_mirrorCentered_le h h0 1 (fun _ => 0) 0 0 (by norm_num) (weightRate_pos h) le_rfl (add_zero _)
  rw [if_neg (by norm_num), neg_zero, zero_mul, Real.exp_zero, mul_one] at hsum
  exact abs_le_of_mirror_sum hU hsum
theorem ChartSetting.Hypotheses.densityAt_eq_of_support_empty (h : s.Hypotheses) (he : s.support = ∅) {θ' : ℝ}
    {W' : TorusField (n * R.params.side)} (hg' : s.IsNear θ' W') :
    s.densityAt W' = ∑ y, centered R.density (n * R.params.side) y W' := by
  have key : ∀ (Y : Finset (TorusSite (n * R.params.side))) (ω : Y → R.labels.Ω), Y = ∅ →
      IsHullState R.params R.range W' Y → ∀ y,
      R.siteDensity (n * R.params.side) y W' Y ω = centered R.density (n * R.params.side) y W' := by
    rintro Y ω rfl hh y; exact h.expansions.2.empty (n * R.params.side) h.isBlockTorusSide W' ω y hh
  exact Finset.sum_congr rfl fun y _ => key _ _ he (hg'.isHullState h) y
theorem ChartSetting.Hypotheses.abs_iteratedFDeriv_le_of_support_empty (h : s.Hypotheses) (he : s.support = ∅)
    (hg : s.IsNear θ W) (hθ : θ < R.params.threshold) (hc : ∀ l, c l ∈ s.free) (hcomm : CommutingPair c X)
    (hu : AreUnitVectors X) (k : ℕ) (ι : Fin k → Fin 2) (l l' : Fin k) (k3 : k ≤ 3)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hrd : r + d = R.params.weightRate) :
    |iteratedFDeriv ℝ k (alongPair s.densityAt c X W) 0 fun j => Pi.single (ι j) 1| ≤
      (if k = 3 then R.params.E₃ else R.params.E) * expLatticeSum r *
        Real.exp (-d * TorusFields.supDist (c (ι l)).1 (c (ι l')).1) := by
  have hcold : IsCold R.params.threshold (perturb c X (0 : Fin 2 → ℝ) W) := by
    rw [perturb_zero]
    have hh := hg.isHullState h; rw [he] at hh
    exact TorusLumps.isCold_of_isHullState_empty h.admissible h.side_dvd hh
  have hG := fun y => centered_alongPair_bounds h.expansions.1 h.isBlockTorusSide.coarse_floor y hcomm hcold
  have hev : alongPair s.densityAt c X W =ᶠ[nhds 0]
      fun σ => ∑ y, alongPair (centered R.density (n * R.params.side) y) c X W σ := by
    filter_upwards [hg.eventually_perturb h hθ hc X] with σ hσ using h.densityAt_eq_of_support_empty he hσ
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun y _ => (hG y).1.of_le (by exact_mod_cast k3)]
  simp only [sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_of_weight R.params (componentBound_nonneg h k) hr hd hrd _ _ fun y _ => ?_)
  exact ⟨supportDiam y (c ∘ ι), (hG y).2 k ι (Nat.zero_lt_of_lt l.isLt) k3 hu,
    MirrorDensities.supDist_le_supportDiam y (c ∘ ι) l, MirrorDensities.supDist_bonds_le_supportDiam y (c ∘ ι) l l'⟩
-- After scaling by the interpolation step only one exponential remains.
private theorem exp_interpolate_two {D M τ w : ℝ} (hD : 0 ≤ D) (hw : 0 ≤ w) : D * Real.exp (-w) / (τ *
    Real.exp (-(w / 4))) ^ 2 + 2 * M * (τ * Real.exp (-(w / 4))) ≤ (D / τ ^ 2 + 2 * M * τ) * Real.exp (-(w / 4)) := by
  rw [mul_pow, mul_div_mul_comm, ← Real.exp_nat_mul, ← Real.exp_sub, add_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) le_rfl
  push_cast; linarith
def StepSetup.mainConstant (R : StepSetup) : ℝ := R.params.E * expLatticeSum (R.params.weightRate / 2)
def StepSetup.tailConstant (R : StepSetup) (τ N₃ : ℝ) : ℝ := R.differenceConstant / τ ^ 2 + 2 *
    ((R.params.derivBound * R.coupling) ^ 3 + R.coupling * N₃ + R.params.E₃ * expLatticeSum R.params.weightRate) * τ
def StepSetup.firstTailConstant (R : StepSetup) (τ N₃ : ℝ) : ℝ := R.differenceConstant / τ +
    ((R.params.derivBound * R.coupling) ^ 2 + R.coupling * N₃ + R.params.E * expLatticeSum R.params.weightRate) * τ
theorem decayRate_pos (h : s.Hypotheses) : 0 < R.params.decayRate := by
  unfold TorusLumps.StepParameters.decayRate; positivity [h.admissible.rt_pos]
theorem differenceConstant_nonneg (h : s.Hypotheses) : 0 ≤ R.differenceConstant := by
  unfold StepSetup.differenceConstant; positivity [expLatticeSum_pos (half_pos (decayRate_pos h))]
theorem mul_exp_neg_le_self {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) : τ * Real.exp (-a) ≤ τ := by
  exact mul_le_of_le_one_right hτ.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
-- At distance d we interpolate at scale r, using the range for nearby
-- bonds and d itself for distant bonds. Both leave the same decay margin.
private theorem bound_mixed {v D M τ δ ρ d rr r main t : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hτ : 0 < τ) (hδ : 0 < δ)
    (hρ : δ / 32 ≤ ρ) (hd : 0 ≤ d) (hr : 0 ≤ r) (hmargin : rr + 2 * d ≤ 4 * r) (hmain : 0 ≤ main) (ht : t = τ *
    Real.exp (-(δ * r / 4 / 4))) (hb : v ≤ D * Real.exp (-δ * r / 4) / t ^ 2 + 2 * M * t + main * Real.exp (-ρ * d)) :
    v ≤ (main + (D / τ ^ 2 + 2 * M * τ) * Real.exp (-δ * rr / 64)) * Real.exp (-(δ / 32) * d) := by
  rw [neg_mul, neg_div] at hb
  have i := exp_interpolate_two (M := M) (τ := τ) (w := δ * r / 4) hD (by positivity); rw [← ht] at i
  rw [add_mul main, mul_assoc (_ + _), add_comm (_ * _)]
  refine hb.trans (add_le_add (i.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hmain))
  rw [← Real.exp_add, Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left hmargin hδ.le]
theorem bound_of_empty {v main T δ ρ d rr : ℝ} (hT : 0 ≤ T) (hmain : 0 ≤ main) (hρ : δ / 32 ≤ ρ) (hd : 0 ≤ d)
    (hb : v ≤ main * Real.exp (-ρ * d)) : v ≤ (main + T * Real.exp (-δ * rr / 64)) * Real.exp (-(δ / 32) * d) := by
  exact hb.trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
    (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity))
theorem decayRate_div_le_weightRate (h : s.Hypotheses) : R.params.decayRate / 32 ≤ R.params.weightRate / 2 := by
  unfold TorusLumps.StepParameters.decayRate TorusLumps.StepParameters.weightRate; linarith [h.admissible.rt_pos]
theorem tailConstant_nonneg (h : s.Hypotheses) {τ N₃ : ℝ} (hτ : 0 < τ) (hN₃ : 0 ≤ N₃) (hx : 0 ≤ R.coupling)
    : 0 ≤ R.tailConstant τ N₃ := by
  unfold StepSetup.tailConstant
  positivity [zero_le_one.trans h.admissible.Cder_ge, differenceConstant_nonneg h,
    expLatticeSum_pos (weightRate_pos h), h.admissible.E₃_pos]
theorem mainConstant_nonneg (h : s.Hypotheses) : 0 ≤ R.mainConstant := by
  unfold StepSetup.mainConstant; positivity [expLatticeSum_pos (half_pos (weightRate_pos h)), h.admissible.E_pos]
variable (h : s.Hypotheses) {N₃ : ℝ} (hA : s.ActionSmooth N₃) (hN₃ : 0 ≤ N₃) (hτ : 0 < τ)
  (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ →
    ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ R.params.threshold / 64)
  (hx : 0 ≤ R.coupling) (hg : s.IsNear (R.params.threshold / 4) W)
  (hc : ∀ l, c l ∈ s.free) (hu : AreUnitVectors X) (hcomm : CommutingPair c X)
include h hN₃ hτ hx in
theorem firstTailConstant_nonneg : 0 ≤ R.firstTailConstant τ N₃ := by
  unfold StepSetup.firstTailConstant
  positivity [differenceConstant_nonneg h, expLatticeSum_pos (weightRate_pos h), h.admissible.E_pos]
include h hstep hg hc hu hcomm
private theorem ChartSetting.Hypotheses.nearPair (hne : s.support ≠ ∅) (hd : TorusFields.supDist
    (c 0).1 (c 1).1 ≤ R.range / 2) : s.NearFreePair τ (R.params.threshold / 64) (R.params.threshold / 4) W c X := by
  have hσ := h.threshold_pos
  refine ⟨hstep, by positivity, by linarith, hg, hc, hu, hcomm, fun l => ?_, Finset.nonempty_iff_ne_empty.mpr hne⟩
  fin_cases l
  · simp [TorusFields.supDist_self]
  · simpa [TorusFields.supDist_comm] using hd
include hA hN₃ hτ hx
theorem ChartSetting.Hypotheses.abs_mixedDeriv_le_exp :
    |iteratedFDeriv ℝ 2 (alongPair s.densityAt c X W) 0 fun l => Pi.single l 1| ≤
      (R.mainConstant + R.tailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 64)) *
        Real.exp (-(R.params.decayRate / 32) * _root_.YangMills.Construction.TorusFields.supDist (c 0).1 (c 1).1) := by
  have hδ := decayRate_pos h
  have hσ := h.threshold_pos
  have hD := differenceConstant_nonneg h
  have hLr : 0 < expLatticeSum R.params.weightRate := expLatticeSum_pos (weightRate_pos h)
  have hE₃ := h.admissible.E₃_pos
  have hθ : R.params.threshold / 4 + 4 * (R.params.threshold / 64) < R.params.threshold := by linarith
  let M := (R.params.derivBound * R.coupling) ^ 3 + R.coupling * N₃ + R.params.E₃ * expLatticeSum R.params.weightRate
  have hM : 0 ≤ M := by positivity [zero_le_one.trans h.admissible.Cder_ge]
  have hd0 : (0 : ℝ) ≤ ((_root_.YangMills.Construction.TorusFields.supDist (c 0).1 (c 1).1 : ℕ) : ℝ) := by positivity
  have hhalf := half_pos (weightRate_pos h)
  by_cases he : s.support = ∅
  · have b := h.abs_iteratedFDeriv_le_of_support_empty he hg (by linarith) hc hcomm hu
      2 id 0 1 (by norm_num) hhalf hhalf.le (add_halves _)
    rw [if_neg (by norm_num)] at b
    exact bound_of_empty (tailConstant_nonneg h hτ hN₃ hx) (mainConstant_nonneg h) (decayRate_div_le_weightRate h) hd0 b
  let d := TorusFields.supDist (c 0).1 (c 1).1; let F := alongPair s.densityAt c X W
  -- Interpolate the residual at the separation scale for distant bonds and
  -- at the mirror radius for nearby bonds.
  have transfer (U : (Fin 2 → ℝ) → ℝ) (r : ℕ) (hr : R.range + 2 * d ≤ 4 * r)
      (hU : ∀ σ : Fin 2 → ℝ, (∀ l, |σ l| ≤ τ) → ContDiffAt ℝ 3 U σ ∧ ∀ ι : Fin 3 → Fin 2,
        |iteratedFDeriv ℝ 3 U σ fun l => Pi.single (ι l) 1| ≤ M)
      (hdiff : ∀ t, 0 ≤ t → t ≤ τ → |U ![t, t] - U ![t, 0] - U ![0, t] + U 0| ≤
        R.differenceConstant * Real.exp (-R.params.decayRate * r / 4))
      (hcmp : |iteratedFDeriv ℝ 2 F 0 fun l => Pi.single l 1| ≤ |iteratedFDeriv ℝ 2 U 0 fun l => Pi.single l 1| +
          R.mainConstant * Real.exp (-(R.params.weightRate / 2) * d)) :
      |iteratedFDeriv ℝ 2 F 0 fun l => Pi.single l 1| ≤
        (R.mainConstant + R.tailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 64)) *
          Real.exp (-(R.params.decayRate / 32) * d) := by
    let t := τ * Real.exp (-(R.params.decayRate * (r : ℝ) / 4 / 4))
    have ht : t ≤ τ := mul_exp_neg_le_self hτ (by positivity)
    have ht0 : 0 < t := by positivity
    have sq (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ t) :=
      hU σ fun i => (abs_of_nonneg (hσ i).1).trans_le ((hσ i).2.trans ht)
    refine bound_mixed (rr := R.range) (d := d) (t := t) hD hM hτ hδ (decayRate_div_le_weightRate h) hd0 (Nat.cast_nonneg r)
      (by exact_mod_cast hr) (mainConstant_nonneg h) rfl (hcmp.trans (add_le_add ?_ le_rfl))
    exact abs_iteratedFDeriv_two_le_of_mixed_difference ht0
      (fun σ hσ => (sq σ hσ).1) (fun σ hσ => (sq σ hσ).2) (hdiff t ht0.le ht)
  by_cases hfar : R.range / 2 < d
  · refine transfer F d (by omega) (fun σ hσ => ?_)
      (fun _ ht0 ht => h.abs_second_difference_alongPair_le hstep hθ.le hg hc hu hfar ht0 ht hδ)
      (le_add_of_nonneg_right (mul_nonneg (mainConstant_nonneg h) (Real.exp_pos _).le))
    have hF := h.alongPair_bounds hA hstep hθ hg hc hu hcomm hx hσ
    exact ⟨hF.1, fun ι => (hF.2 3 ι (by norm_num) le_rfl).trans (le_add_of_nonneg_right (mul_nonneg hE₃.le hLr.le))⟩
  · have p := h.nearPair hstep hg hc hu hcomm he (not_lt.mp hfar)
    refine transfer (s.nearSum (c 0).1 c X W) R.range (by omega) (fun σ hσ => ?_)
      (fun _ ht0 ht => (p.abs_differences_nearSum_le h hδ ht0 ht).2) ?_
    · have hU := p.nearSum_bounds h hA hx hσ
      exact ⟨hU.1, fun ι => by simpa only [M, if_true] using hU.2 3 ι (by norm_num) le_rfl⟩
    · have h0 (l : Fin 2) : |(0 : Fin 2 → ℝ) l| ≤ τ := by simpa using hτ.le
      rw [(p.nearSum_derivatives h hA hx h0).2 2 (by norm_num)]; simp only [sub_apply, sum_apply]
      have b := p.sum_mirrorCentered_le h h0 2 id 0 1 (by norm_num) hhalf hhalf.le (add_halves _)
      rw [if_neg (by norm_num)] at b
      exact abs_le_of_mirror_sum (a := iteratedFDeriv ℝ 2 F 0 fun l => Pi.single l 1) le_rfl b
theorem ChartSetting.Hypotheses.abs_firstDeriv_le (hcc : c 1 = c 0) :
    |iteratedFDeriv ℝ 1 (alongPair s.densityAt c X W) 0 fun _ => Pi.single 0 1| ≤
      R.params.E * expLatticeSum R.params.weightRate +
        R.firstTailConstant τ N₃ * Real.exp (-R.params.decayRate * R.range / 8) := by
  have hδ := decayRate_pos h; have hrate := weightRate_pos h
  have hσ := h.threshold_pos
  have htail := firstTailConstant_nonneg h hN₃ hτ hx
  by_cases he : s.support = ∅
  · have b := h.abs_iteratedFDeriv_le_of_support_empty he hg (by linarith) hc hcomm hu
      1 (fun _ => 0) 0 0 (by norm_num) hrate le_rfl (add_zero _)
    rw [if_neg (by norm_num), neg_zero, zero_mul, Real.exp_zero, mul_one] at b
    exact b.trans (le_add_of_nonneg_right (by positivity))
  · have p := h.nearPair hstep hg hc hu hcomm he (by simp [hcc, TorusFields.supDist_self])
    have hw : 0 ≤ R.params.decayRate * (R.range : ℝ) / 4 / 2 := by positivity
    have b := p.abs_firstDeriv_le h hA hx hδ
      (t := τ * Real.exp (-(R.params.decayRate * (R.range : ℝ) / 4 / 2))) (by positivity)
      (mul_exp_neg_le_self hτ hw)
    rw [mul_div_mul_comm, ← Real.exp_sub] at b
    have e : -(R.params.decayRate * (R.range : ℝ) / 4 / 2) = -R.params.decayRate * R.range / 8 := by ring
    rw [e, show -R.params.decayRate * (R.range : ℝ) / 4 - -R.params.decayRate * R.range / 8 =
      -R.params.decayRate * R.range / 8 by ring] at b
    unfold StepSetup.firstTailConstant; linarith only [b]
end YangMills.Construction.StepSettings
end
