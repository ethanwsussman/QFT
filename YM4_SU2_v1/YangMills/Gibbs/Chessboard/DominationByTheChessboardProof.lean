import YangMills.Foundations.Analysis.RightLimitsOfBounds
import YangMills.Gibbs.Chessboard.ChessboardEstimateAndSubadditivityProof
import YangMills.Gibbs.Chessboard.MirrorGridEstimates
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace YangMills.Construction.MirrorGridsAllSides
open ChessboardTori (ReflectionGrid)
def ChessboardDomination.Statement : Prop := ∀ D : GridSetup, ∀ ν ∈ D.periodicGibbs, ∀ g : ReflectionGrid D,
    ∀ (ι : Type) [Fintype ι] (idx : ι → Fin 4 → ℤ), Function.Injective idx → ∀ (F : ι → D.GaugeField → ℂ)
    (B : ι → ℝ), (∀ i, F i ∈ ReflectionGrid.cellObservables (D := D) (g.cell (idx i))) →
    (∀ i, ∀ j : ℕ+, 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L j →
    (g.withExponent j).chessboardNormOfCell (g.cell (idx i)) (F i) ≤ B i) → ‖∫ U, ∏ i, F i U ∂ν‖ ≤ ∏ i, B i
namespace ChessboardDomination
section CellAlgebra
variable {D : GridSetup} {S : Set InfiniteLattice.AmbientSpace}
theorem prod_mem_cellObservables {ι : Type} [Fintype ι] (F : ι → D.GaugeField → ℂ)
    (hF : ∀ i, F i ∈ ReflectionGrid.cellObservables (D := D) S) :
    (fun U => ∏ i, F i U) ∈ ReflectionGrid.cellObservables (D := D) S := by
  change ∀ i, ∃ f : (ReflectionGrid.interiorLinks (D := D) S → Conventions.StandingParameters.gaugeGroup) → ℂ,
    Measurable f ∧ (∃ C : ℝ, ∀ u, ‖f u‖ ≤ C) ∧ F i = f ∘ ReflectionGrid.restrictField S at hF
  choose f hf hb he using hF
  choose C hC using hb
  refine ⟨fun u => ∏ i, f i u, Finset.measurable_prod _ (fun i _ => hf i), ⟨∏ i, C i, fun u => ?_⟩, ?_⟩
  · rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hC i u)
  · exact funext fun U => Finset.prod_congr rfl fun i _ => congrFun (he i) U

/-- Split off the linear part; the remainder is uniformly 1 + O(ε²). -/
private theorem exp_remainder {c z : ℂ} {ε C : ℝ} (hc : ‖c‖ = 1) (hε : 0 < ε) (hsmall : ε * C ≤ 1) (hz : ‖z‖ ≤ C) :
    ‖((Real.exp (ε * (c * z).re) - ε * (c * z).re : ℝ) : ℂ)‖ ≤ 1 + ε ^ 2 * C ^ 2 := by
  have hy : |ε * (c * z).re| ≤ ε * C := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by rwa [norm_mul, hc, one_mul])) hε.le
  have h := (Real.abs_exp_sub_one_sub_id_le (hy.trans hsmall)).trans (sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2)
  rw [Complex.norm_real, Real.norm_eq_abs, ← mul_pow]; rw [abs_le] at h ⊢
  constructor <;> linarith
end CellAlgebra
section Torus
variable {D : GridSetup}
theorem two_mul_cellSide_le_of_coarsening {g g' : ReflectionGrid D} (hco : g'.IsCoarsening g) (h2 : 2 *
    g'.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m := by
  obtain ⟨⟨k₀, hk⟩, -⟩ := hco
  nlinarith [(one_le_pow₀ D.one_lt_factor.le : (1 : ℝ) ≤ (D.L : ℝ) ^ k₀), g.cellSide_pos]
theorem chessboardNormOfCell_nonneg (g : ReflectionGrid D) (S : Set InfiniteLattice.AmbientSpace)
    (F : D.GaugeField → ℂ) : 0 ≤ g.chessboardNormOfCell S F := Real.rpow_nonneg (norm_nonneg _) _
variable (hC : chessboardEstimate_allSides) (hG : MirrorGridFacts) {g g' : ReflectionGrid D} (hco : g'.IsCoarsening g)
    (h2 : 2 * g'.cellSide ≤ PeriodicLattice.torusSide D.L D.m) {S' : Set InfiniteLattice.AmbientSpace}
    (hS' : S' ∈ g'.cellSet) {ι : Type} [Fintype ι] (idx : ι → Fin 4 → ℤ) (hin : Function.Injective idx)
    (hsub : ∀ i, g.cell (idx i) ⊆ S') (F : ι → D.GaugeField → ℂ)
    (hF : ∀ i, F i ∈ ReflectionGrid.cellObservables (D := D) (g.cell (idx i)))
include hC hG hco h2 hS' hin hsub hF
/-- Lift a finite product inside one coarse cell using the injection of its fine cells. -/
theorem chessboardNorm_prod_le : (fun U => ∏ i, F i U) ∈ ReflectionGrid.cellObservables (D := D) S' ∧
      g'.chessboardNormOfCell S' (fun U => ∏ i, F i U) ≤ ∏ i, g.chessboardNormOfCell (g.cell (idx i)) (F i) := by
  have h2g := two_mul_cellSide_le_of_coarsening hco h2
  have hread := (hG.reduction D g h2g).lifted
  have hiii := (hC.2 D g h2g).2
  obtain ⟨kS, rfl⟩ := hS'
  have hQ : D.proj '' g'.cell kS ∈ g'.torusCellSet := ⟨_, ⟨kS, rfl⟩, rfl⟩
  have hinj : InjOn D.proj (g'.cell kS) := ((hG.basic D g').torus h2).2.2 kS
  let i : ι → {C : Set D.Torus // C ∈ g.torusCellSet ∧ C ⊆ D.proj '' g'.cell kS} :=
    fun S => ⟨D.proj '' g.cell (idx S), ⟨_, ⟨idx S, rfl⟩, rfl⟩, image_mono (hsub S)⟩
  have hi : Function.Injective i := fun ⦃S⦄ ⦃T⦄ hST => by
    exact hin (g.cell_injective ((hinj.image_eq_image_iff (hsub S) (hsub T)).mp (congrArg Subtype.val hST)))
  let f : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := fun S => D.liftedObservable (F S)
  refine ⟨prod_mem_cellObservables F fun j => hG.mono D _ _ (hsub j) (hF j), ?_⟩
  simpa only [finprod_eq_prod_of_fintype] using! hiii g' hco h2 _ hQ i hi f fun j => hread _ ⟨idx j, rfl⟩ _ (hF j)

theorem chessboardNorm_exp_re_le {c : ℂ} (hc : ‖c‖ = 1) {ε C : ℝ} (hε : 0 < ε) (hsmall : ε * C ≤ 1)
    (hb : ∀ U, ‖∏ S, F S U‖ ≤ C) : g'.chessboardNormOfCell S' (fun U => (Real.exp (ε * (c * ∏ S, F S U).re) : ℂ)) ≤
    1 + ε ^ 2 * C ^ 2 + ε * ∏ S, g.chessboardNormOfCell (g.cell (idx S)) (F S) := by
  obtain ⟨hmem, hFlle⟩ := chessboardNorm_prod_le hC hG hco h2 hS' idx hin hsub F hF
  have hFlmem := (hG.reduction D g' h2).lifted _ hS' _ hmem
  let Q := D.proj '' S'
  have hQ : Q ∈ g'.torusCellSet := ⟨_, hS', rfl⟩
  let Fl := D.liftedObservable (fun U => ∏ S, F S U)
  let R (w : ℂ) : ℂ := (Real.exp (ε * (c * w).re) - ε * (c * w).re : ℝ)
  have hR := (hG.reduction D g' h2).lifted _ hS' _
    (cellObservables_comp hmem (p := R) (by unfold R; fun_prop))
  let z : Fin 3 → ℂ := ![1, (ε / 2 : ℝ) * c, (ε / 2 : ℝ) * conj c]
  let H : Fin 3 → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := ![R ∘ Fl, Fl, conjFun Fl]
  have hreading : D.liftedObservable (fun U => (Real.exp (ε * (c * ∏ S, F S U).re) : ℂ)) =
      fun U => ∑ i, z i * H i U := funext fun U => by
    rw [Fin.sum_univ_three]; set w := Fl U
    change (Real.exp (ε * (c * w).re) : ℂ) = 1 * R w + ((ε / 2 : ℝ) * c : ℂ) * w + ((ε / 2 : ℝ) * conj c : ℂ) * conj w
    unfold R; push_cast
    rw [Complex.re_eq_add_conj, map_mul]; ring
  obtain ⟨hrules, -, -, hsum⟩ := (hC.1 D g' h2 Q hQ).2
  have hrem : g'.torusChessboardNorm (R ∘ Fl) ≤ 1 + ε ^ 2 * C ^ 2 :=
    (hrules _ hR).1 _ (by positivity) (fun U _ => exp_remainder hc hε hsmall (hb (D.liftField U)))
  obtain ⟨-, hconj, hconj1⟩ := hrules Fl hFlmem
  have hH : ∀ i, H i ∈ g'.torusCellObservables Q := fun i => by
    fin_cases i
    · exact hR
    · exact hFlmem
    · exact hconj
  have hq := ((hG.basic D g').torus h2).2.1
  rw [ReflectionGrid.chessboardNormOfCell,
    g'.chessboardNorm_eq_torusChessboardNorm (ChessboardAllSides.image_bijOn hq hQ)] at hFlle ⊢
  rw [hreading]; refine (hsum z H hH).trans ?_; rw [Fin.sum_univ_three]
  change ‖(1 : ℂ)‖ * g'.torusChessboardNorm (R ∘ Fl) + ‖((ε / 2 : ℝ) * c : ℂ)‖ * g'.torusChessboardNorm Fl +
    ‖((ε / 2 : ℝ) * conj c : ℂ)‖ * g'.torusChessboardNorm (conjFun Fl) ≤ _
  rw [norm_one, one_mul, hconj1, norm_mul, norm_mul, Complex.norm_conj, hc,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
  linarith [mul_le_mul_of_nonneg_left hFlle hε.le]
end Torus
end ChessboardDomination
theorem ChessboardDomination.holds
    (hC : chessboardEstimate_allSides) (hG : MirrorGridFacts) (hJ : JensenBoundFromReflections.Statement) :
    ChessboardDomination.Statement := fun D ν hν g ι _ idx hidx F B hFalg hB => by
  have hm := ChessboardDomination.sides_tendsto D
  obtain ⟨g', hco, S', hS', hsub'⟩ := hG.coarser D g idx
  have hin (S) : F S ∈ ReflectionGrid.cellObservables (D := D) S' := hG.mono D _ S' (hsub' S) (hFalg S)
  have hFF := ChessboardDomination.prod_mem_cellObservables F hin
  have hobs := (ReflectionGrid.cellObservables_mem hFF).1
  obtain ⟨C,hCb⟩ := hobs.2
  have : IsProbabilityMeasure ν := (show InfiniteLattice.IsPeriodicGibbs D.β ν from hν).1.1
  obtain ⟨k,hk⟩ := (hm.eventually_ge_atTop (2 * g.cellSide)).exists
  have hb0 (i) : 0 ≤ B i := (ChessboardDomination.chessboardNormOfCell_nonneg _ _ _).trans (hB i k hk)
  set z : ℂ := ∫ U, (∏ S, F S U) ∂ν with hz
  obtain ⟨c, hc, hcz⟩ := Complex.exists_norm_eq_mul_self z
  have hstep (ε : ℝ) (hε : 0 < ε) (hsmall : ε * C ≤ 1) : ε * ‖z‖ ≤ ε ^ 2 * C ^ 2 + ε * ∏ i, B i := by
    let P (w : ℂ) := ε * (c * w).re
    have hv : ε * ‖z‖ = ∫ U, P (∏ i, F i U) ∂ν := by
      have hi := (hobs.integrable ν).const_mul c
      unfold P; rw [integral_const_mul]
      exact congrArg (ε * ·) (by
        simpa only [RCLike.re_eq_complex_re, integral_const_mul, ← hz, ← hcz, Complex.ofReal_re] using
          (integral_re hi).symm)
    have hn : 0 < 1 + ε ^ 2 * C ^ 2 + ε * ∏ i, B i := by
      have := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hb0 i); positivity
    rw [hv]
    refine (hJ D ν hν g' S' hS' (fun U => P (∏ i, F i U))
      (cellObservables_comp hFF (p := fun w => (P w : ℂ)) (by unfold P; fun_prop))
      _ ?_).trans ((Real.log_le_sub_one_of_pos hn).trans_eq (by ring))
    intro k hk
    have hch := ChessboardDomination.chessboardNorm_exp_re_le (D := D.withExponent k)
      (g := g.withExponent k) (g' := g'.withExponent k) hC hG hco hk hS' idx hidx hsub' F hFalg hc hε hsmall hCb
    have hk' := ChessboardDomination.two_mul_cellSide_le_of_coarsening
      (g := g.withExponent k) (g' := g'.withExponent k) hco hk
    exact hch.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => ChessboardDomination.chessboardNormOfCell_nonneg _ _ _)
        (fun i _ => hB i k hk')) hε.le))
  -- Sending the perturbation to zero recovers the signed product.
  have hl : Tendsto (fun ε : ℝ => (∏ i, B i) + ε * C ^ 2) (𝓝[>] 0) (𝓝 (∏ i, B i)) := by
    have hc : Continuous (fun ε : ℝ => (∏ i, B i) + ε * C ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto hl ?_
  have hv : ContinuousWithinAt (fun ε : ℝ => ε * C) (Set.Ioi 0) 0 := by fun_prop
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C < 1 := hv.tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hb] with ε hε he
  have he0 : 0 < ε := hε; exact le_of_mul_le_mul_left (by nlinarith only [hstep ε he0 he.le]) he0
end YangMills.Construction.MirrorGridsAllSides
