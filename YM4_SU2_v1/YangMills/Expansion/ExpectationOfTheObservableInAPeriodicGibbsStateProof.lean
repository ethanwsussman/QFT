import YangMills.Foundations.CountingLatticePoints
import YangMills.Foundations.Analysis.FiniteCellQuadrature
import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacingProof
import YangMills.Polymers.Fields.MeasurabilityIsDependenceOnVariablesAtEverySpacingProof
import YangMills.Gibbs.Fields.BondsAndCutPlaquettesAtAMirror
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
import YangMills.Response.Bounds.CumulantConditionsFromTheInequalityProof
import YangMills.Gibbs.Reflection.LatticeScalarProducts
import YangMills.Expansion.Correlations.SixteenCopiesAtEveryDatumProof
import YangMills.Gibbs.Fields.ExpectationOfTheObservableInAPeriodicGibbsState
import YangMills.Gibbs.Fields.AllMirrorsOfPeriodicGibbsStates
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.InfiniteLattice.PeriodicExpectation
open scoped Classical
variable {a : ℝ}
def plaquetteEquivAxesPoint (a : ℝ) :
    ElementaryPlaquette a ≃ (Σ μ : Fin 4, ↥(Finset.Ioi μ)) × LatticePoint a where
  toFun p := (⟨p.lowAxis, ⟨p.highAxis, Finset.mem_Ioi.2 p.lowAxis_lt_highAxis⟩⟩, p.corner)
  invFun m := ⟨m.2, m.1.1, m.1.2.1, Finset.mem_Ioi.1 m.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem center_eq (p : ElementaryPlaquette a) : p.center = (p.corner : AmbientSpace) +
      (a / 2) • (Pi.single p.lowAxis 1 + Pi.single p.highAxis 1 : AmbientSpace) := funext fun ν => by
  simp only [ElementaryPlaquette.center, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring
theorem finsum_faces_eq_sum_axes {F : AmbientSpace → ℝ}
    (hF : {p : ElementaryPlaquette a | F p.center ≠ 0}.Finite) : ∑ᶠ p : ElementaryPlaquette a, F p.center =
      ∑ μ : Fin 4, ∑ κ ∈ Finset.Ioi μ, ∑ᶠ x : LatticePoint a,
        F ((x : AmbientSpace) + (a / 2) • (Pi.single μ 1 + Pi.single κ 1 : AmbientSpace)) := by
  have h0 : ∑ᶠ p : ElementaryPlaquette a, F p.center = ∑ᶠ m, F ((plaquetteEquivAxesPoint a).symm m).center :=
    (finsum_comp_equiv (plaquetteEquivAxesPoint a).symm (f := fun p => F p.center)).symm
  have hfin : (Function.support
      fun m => F ((plaquetteEquivAxesPoint a).symm m).center).Finite := by
    refine (hF.image (plaquetteEquivAxesPoint a)).subset fun m hm => ?_
    exact ⟨(plaquetteEquivAxesPoint a).symm m, hm, by simp⟩
  rw [h0, finsum_curry _ hfin, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ => ?_; rw [← Finset.sum_coe_sort (Finset.Ioi μ)]
  refine Finset.sum_congr rfl fun κ _ => finsum_congr fun x => ?_; rw [center_eq]; rfl
def centeredCell (a : ℝ) (c : AmbientSpace) : Set AmbientSpace := Set.pi univ fun μ => Ico (c μ - a / 2) (c μ + a / 2)
theorem volume_centeredCell (ha : 0 < a) (c : AmbientSpace) : volume (centeredCell a c) = ENNReal.ofReal (a ^ 4) := by
  rw [centeredCell, Real.volume_pi_Ico]
  have h (μ : Fin 4) : c μ + a / 2 - (c μ - a / 2) = a := by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [ENNReal.ofReal_pow ha.le]
theorem mem_centeredCell_self (ha : 0 < a) (c : AmbientSpace) : c ∈ centeredCell a c :=
  fun μ _ => ⟨by linarith, by linarith⟩
private theorem mem_centeredCell_iff (ha : 0 < a) (v u : AmbientSpace)
    {x : LatticePoint a} {n : Fin 4 → ℤ} (hn : ∀ μ, (x : AmbientSpace) μ = (n μ : ℝ) * a) :
    u ∈ centeredCell a ((x : AmbientSpace) + v) ↔ ∀ μ, ⌊(u μ - v μ) / a + 1 / 2⌋ = n μ := by
  simp only [centeredCell, Set.mem_pi, Set.mem_univ, true_imp_iff, Pi.add_apply, hn,
    FiniteCellQuadrature.round_eq_iff ha, mem_Ico]
  exact forall_congr' fun μ => by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
theorem disjoint_centeredCell (ha : 0 < a) (v : AmbientSpace) {x x' : LatticePoint a} (hx : x ≠ x') :
    Disjoint (centeredCell a ((x : AmbientSpace) + v)) (centeredCell a ((x' : AmbientSpace) + v)) := by
  refine Set.disjoint_left.2 fun u hu hu' => hx (Subtype.ext (funext fun μ => ?_))
  obtain ⟨n, hn⟩ := x.2; obtain ⟨n', hn'⟩ := x'.2
  rw [hn μ, hn' μ, ← (mem_centeredCell_iff ha v u hn).mp hu μ, ← (mem_centeredCell_iff ha v u hn').mp hu' μ]
theorem exists_mem_centeredCell (ha : 0 < a) (v u : AmbientSpace) :
    ∃ x : LatticePoint a, u ∈ centeredCell a ((x : AmbientSpace) + v) := by
  let n : Fin 4 → ℤ := fun μ => ⌊(u μ - v μ) / a + 1 / 2⌋
  let x : LatticePoint a := ⟨fun μ => (n μ : ℝ) * a, n, fun _ => rfl⟩
  exact ⟨x, (mem_centeredCell_iff ha v u (x := x) (n := n) fun _ => rfl).mpr fun _ => rfl⟩
def closedBox (y : AmbientSpace) (r : ℝ) : Set AmbientSpace := Set.pi univ fun μ => Icc (y μ - r) (y μ + r)
theorem abs_latticeSum_sub_integral_le (ha : 0 < a) (v y : AmbientSpace) {R C : ℝ} (hR : 0 ≤ R)
    (hC : 0 ≤ C) {F : AmbientSpace → ℝ} (hint : Integrable F)
    (hLip : ∀ u w, |F u - F w| ≤ C * dist u w) (hsupp : ∀ u, F u ≠ 0 → u ∈ closedBox y R) :
    |a ^ 4 * ∑ᶠ x : LatticePoint a, F ((x : AmbientSpace) + v) - ∫ u, F u| ≤ (2 * R + 2 * a) ^ 4 * a * C := by
  let T : Set (LatticePoint a) := {x | (centeredCell a ((x : AmbientSpace) + v) ∩ closedBox y R).Nonempty}
  choose coord hcoord using (fun x : LatticePoint a =>
    show ∃ n : Fin 4 → ℤ, ∀ μ, (x : AmbientSpace) μ = (n μ : ℝ) * a from x.2)
  have hinj : Set.InjOn coord T := by
    exact @fun x _ y _ h => Subtype.ext (funext fun μ => by rw [hcoord x, hcoord y, h])
  have hbox : ∀ x ∈ T, ∀ μ, |a * (coord x μ : ℝ) - (y - v) μ| ≤ R + a / 2 := by
    rintro x ⟨u, hu, hy⟩ μ; have h1 := hu μ (mem_univ _); have h2 := hy μ (mem_univ _)
    simp only [Pi.add_apply, Pi.sub_apply, hcoord x, mem_Icc, mem_Ico, abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨hTfin, hcount⟩ := finite_ncard_le_of_lattice_box coord hinj ha (by positivity) (y - v) hbox
  set T' : Finset (LatticePoint a) := hTfin.toFinset with hT'
  have hmem (x) : x ∈ T' ↔ x ∈ T := hTfin.mem_toFinset
  have hdisj : Set.Pairwise (T' : Set (LatticePoint a)) (Function.onFun Disjoint fun x : LatticePoint a =>
    centeredCell a ((x : AmbientSpace) + v)) := fun x _ x' _ hne => disjoint_centeredCell ha v hne
  have hcard : (T'.card : ℝ) * a ^ 4 ≤ (2 * R + 2 * a) ^ 4 := by
    rw [hT', ← Set.ncard_eq_toFinset_card _ hTfin]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ a ^ 4)).trans_eq ?_
    rw [← mul_pow, add_mul, div_mul_cancel₀ _ ha.ne']; ring
  have hsum : ∑ᶠ x : LatticePoint a, F ((x : AmbientSpace) + v) = ∑ x ∈ T', F ((x : AmbientSpace) + v) :=
    finsum_eq_sum_of_support_subset _ fun x hx => (hmem x).2 ⟨_, mem_centeredCell_self ha _, hsupp _ hx⟩
  rw [hsum]
  refine (FiniteCellQuadrature.abs_sum_sub_integral_le hint T'
    (fun x => centeredCell a ((x : AmbientSpace) + v)) (fun x => F ((x : AmbientSpace) + v))
    (m := a ^ 4) (δ := C * a) (by positivity) (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (fun _ => volume_centeredCell ha _) hdisj ?_ ?_).trans ?_
  · intro u hu; obtain ⟨x, hx⟩ := exists_mem_centeredCell ha v u
    exact mem_biUnion ((hmem x).2 ⟨u, hx, hsupp u hu⟩) hx
  · refine @fun x _ u hu => (hLip _ _).trans (mul_le_mul_of_nonneg_left ((dist_pi_le_iff ha.le).2 fun μ => ?_) hC)
    have h := hu μ (mem_univ _); rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h.1, h.2]
  · calc C * a * a ^ 4 * T'.card = (T'.card : ℝ) * a ^ 4 * (a * C) := by ring
      _ ≤ (2 * R + 2 * a) ^ 4 * (a * C) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
theorem spacing_pos_of_admissible {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (K : ℕ) : 0 < refinedSpacing L K := CutoffLattice.spacingAt_pos hL K
open Filter Topology in
theorem tendsto_realRiemannSum {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (F : AmbientSpace → ℝ) (hf : ContDiff ℝ 1 F) (hs : HasCompactSupport F) :
    Tendsto (fun J : ℕ => realRiemannSum L J F) atTop (𝓝 (∫ x, F x)) := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : AmbientSpace)
  have hbox (x) (hx : F x ≠ 0) : x ∈ closedBox 0 |R| := by
    have hn : ‖x‖ ≤ R := by simpa using hR (subset_tsupport F hx)
    intro μ _; simpa [abs_le] using abs_le.mp ((norm_le_pi_norm x μ).trans (hn.trans (le_abs_self R)))
  have hlim := ReflectionPositivity.LimitSymmetryArgument.tendsto_refinedSpacing_zero hL.two_le
  have hb : Tendsto (fun J : ℕ => (2 * |R| + 2 * refinedSpacing L J) ^ 4 * refinedSpacing L J * C)
      atTop (𝓝 0) := by
    simpa using ((((hlim.const_mul 2).const_add (2 * |R|)).pow 4).mul hlim).mul_const (C : ℝ)
  have hi : Integrable F := hf.continuous.integrable_of_hasCompactSupport hs
  have hsum : (1 / 6 : ℝ) * ∑ μ : Fin 4, ∑ _κ ∈ Finset.Ioi μ, (∫ x, F x) = ∫ x, F x := by
    have h6 : ∑ μ : Fin 4, ((Finset.Ioi μ).card : ℝ) = 6 := by
      exact_mod_cast (show ∑ μ : Fin 4, ((Finset.Ioi μ).card : ℕ) = 6 by decide)
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, h6]; ring
  rw [← hsum]; unfold realRiemannSum
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun κ _ => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_) hb; rw [Real.norm_eq_abs]
  exact abs_latticeSum_sub_integral_le (spacing_pos_of_admissible hL J) _ _ (abs_nonneg R) C.2 hi
    (fun u w => by simpa [Real.dist_eq] using hC.dist_le_mul u w) hbox
theorem periodicGibbsState_expectation {L K : ℕ} (ν : Measure (RefinedGaugeField L K))
    [IsProbabilityMeasure ν] (hL : 0 < refinedSpacing L K)
    (hmean : ∀ p : LatticeCutoffPlaquette L K, ∫ U, faceEnergy U p ∂ν = meanFaceEnergy ν)
    (hObs : SmearedEnergyAndSymmetryAction.Main) :
    ∀ F ∈ compactTestFunctions, ExpectObservableEqRiemannMultiple ν F := fun F hF => by
  obtain ⟨hfinF, hobs, -⟩ := hObs _ hL F hF
  have hsum : ∑ᶠ p : LatticeCutoffPlaquette L K, F p.center = ∑ p ∈ hfinF.toFinset, F p.center :=
    finsum_eq_sum_of_support_subset _ fun p hp => hfinF.mem_toFinset.mpr hp
  constructor
  · simp only [hobs, smul_eq_mul]
    rw [integral_finsetSum _ fun p _ =>
      ((InfiniteLattice.continuous_faceEnergy p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _, hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_mul_const, hmean]
  · rw [realRiemannSum, finsum_faces_eq_sum_axes hfinF]
    simp only [← Finset.mul_sum]; field_simp
theorem periodicGibbsObservableExpectation_holds (hsym : PeriodicGibbsSymmetries.Statement)
    (hObs : SmearedEnergyAndSymmetryAction.Main) : PeriodicGibbsObservableExpectation := by
  refine ⟨fun L K β hL hβ ν hν => ?_, fun _ hL => tendsto_realRiemannSum hL⟩
  have : IsProbabilityMeasure ν := hν.1.1; have hpos := spacing_pos_of_admissible hL K
  have hmean (p : LatticeCutoffPlaquette L K) : ∫ U, faceEnergy U p ∂ν = meanFaceEnergy ν :=
    LatticeConventions.SymmetryGeneration.mean_faceEnergy_eq (ν := ν) (hsym _ hpos β hβ ν hν).2.1 p (basePlaquette L K)
  exact ⟨hmean, periodicGibbsState_expectation ν hpos hmean hObs⟩
end YangMills.Construction.InfiniteLattice.PeriodicExpectation
end
