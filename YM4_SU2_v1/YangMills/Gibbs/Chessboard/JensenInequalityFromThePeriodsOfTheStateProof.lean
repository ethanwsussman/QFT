import YangMills.Gibbs.Chessboard.ChessboardEstimateOnMirrorGridsProof
import YangMills.Gibbs.Chessboard.FromTheInfiniteLatticeToTheTorusProof
import YangMills.Gibbs.Chessboard.BoundaryAndTorusComparison
import YangMills.Gibbs.Fields.AllMirrorsOfPeriodicGibbsStates
namespace YangMills.Construction
open MeasureTheory Set ChessboardTori
open InfiniteLattice (AmbientSpace IsBoundedObservable)
open ChessboardEstimateAndSubadditivity (isBoundedObservable_of_mem_cellObservables)
namespace MirrorGridsAllSides.JensenBoundFromReflections
open Filter

variable (hSym : InfiniteLattice.PeriodicGibbsSymmetries.Statement) (hBox : GibbsBoundByTorusOnBlock.Statement)
    (hWeight : PeriodicLattice.WilsonWeightGaugeInvariance.statement)
    (hCells : CellsBlocksAndSigns.Statement) (hFacts : MirrorGridFacts)
    (hC : ChessboardBoundOnReflectionGrids.Statement)
include hSym hBox hWeight hCells hFacts hC

/-- Place the block in a second, arbitrarily large torus. Its cells remain distinct,
so the chessboard inequality applies with ones on the unused cells. -/
private theorem block_bound (D : GridSetup) (ν : Measure D.GaugeField) (hν : ν ∈ D.periodicGibbs)
    (g : ReflectionGrid D) (S) (hS : S ∈ g.cellSet) (h : D.GaugeField → ℝ)
    (hh : (fun U => (h U : ℂ)) ∈ ReflectionGrid.cellObservables (D := D) S)
    (hside : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    (R : ℝ) (hR : ∀ j : ℕ+, 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L j →
      (g.withExponent j).chessboardNormOfCell S (fun U => (Real.exp (h U) : ℂ)) ≤ R) :
    ∫ U, h U ∂ν ≤ Real.log R +
      96 * D.β * (g.cellSide / D.mesh) ^ 3 * (g.cellSide / PeriodicLattice.torusSide D.L D.m) := by
  classical
  have hGibbs : InfiniteLattice.IsPeriodicGibbs D.β ν := hν
  have : IsProbabilityMeasure ν := hGibbs.1.1; let O := g.cellsWithin g.fundamentalBlock
  have hcard := ((hFacts.basic D g).torus hside).2.1.card_cells
  have hbij : BijOn (fun T => D.proj '' T) O g.torusCellSet := (hCells D g hside).2 _ g.fundamentalBlock_mem_blocks
  rw [← Nat.card_congr (hbij.equiv _)] at hcard
  have hpos := pow_pos (ChessboardBoundOnReflectionGrids.cellsAcross_pos g) 4
  have : Finite O := Nat.finite_of_card_ne_zero fun e => by rw [e, Nat.cast_zero] at hcard; exact hpos.ne hcard
  let _ := Fintype.ofFinite O; rw [Nat.card_eq_fintype_card] at hcard
  let A : D.GaugeField → ℂ := fun U => (h U : ℂ)
  let B (T : O) := (g.toLatticeSym (g.mover S T.1)).actOn A; let H (U : D.GaugeField) := ∑ T, B T U
  have hA : IsBoundedObservable A := isBoundedObservable_of_mem_cellObservables hh; obtain ⟨C, hCb⟩ := hA.2
  have hB (T : O) : IsBoundedObservable (B T) := hA.actOn _
  have hH : IsBoundedObservable H := ⟨Finset.measurable_fun_sum _ (fun T _ => (hB T).1),
    ∑ _T : O, C, fun U => norm_sum_le_of_le (f := fun T => B T U) _ fun T _ => hCb _⟩
  have hreal (U) : (H U).im = 0 := by simp [H, B, InfiniteLattice.LatticeSymmetry.actOn, A, Complex.im_sum]
  have hmean : (∫ U, H U ∂ν).re = g.cellsAcross ^ 4 * ∫ U, h U ∂ν := by
    have hsame (T : O) : ∫ U, B T U ∂ν = ∫ U, A U ∂ν :=
      (hSym D.mesh D.mesh_pos D.β D.beta_pos ν hGibbs).2.1 (g.toLatticeSym (g.mover S T.1)) A hA
    unfold H
    rw [integral_finsetSum _ (fun T _ => (hB T).integrable ν),
      Finset.sum_congr rfl (fun T _ => hsame T), Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hAc : ∫ U, A U ∂ν = ((∫ U, h U ∂ν : ℝ) : ℂ) := integral_ofReal
    rw [hAc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.ofReal_re, hcard]
  have hloc : InfiniteLattice.IsRegionMeasurable g.fundamentalBlockInterior H := by
    unfold InfiniteLattice.IsRegionMeasurable H; refine Finset.measurable_fun_sum _ fun T _ => ?_
    have he : B T = g.transportTo S T.1 A := funext fun U => by
      simp [B, ReflectionGrid.transportTo, ReflectionGrid.transport, Conventions.signedConjFun,
        Conventions.signedConj, InfiniteLattice.LatticeSymmetry.actOn, A]
    rw [he]
    exact (ReflectionGrid.cellObservables_mem (hFacts.mono D T.1 _ T.2.2
      (((hFacts.basic D g).transport S hS _ T.2.1 S hS A hh).1))).2
  obtain ⟨j, hj, hlarge⟩ := ((hBox D g ν hGibbs.1 H hH hreal hloc).and
    ((ChessboardDomination.sides_tendsto D).eventually_ge_atTop (PeriodicLattice.torusSide D.L D.m))).exists
  let D' := D.withExponent j; let G := g.withExponent j
  have hfit : 2 * G.cellSide ≤ PeriodicLattice.torusSide D'.L D'.m := hside.trans hlarge
  have hcell (T : O) : T.1 ∈ G.cellSet := T.2.1
  have hsub (T : O) : T.1 ∈ G.cellsWithin G.fundamentalBlock := by
    exact ⟨hcell T, T.2.2.trans (fun x hx μ => ⟨(hx μ).1, (hx μ).2.trans hlarge⟩)⟩
  let i (T : O) : G.torusCellSet := ⟨D'.proj '' T.1, T.1,hcell T,rfl⟩
  have hi : Function.Injective i := fun T V e => Subtype.ext
    (((hCells D' G hfit).2 _ G.fundamentalBlock_mem_blocks).injOn (hsub T) (hsub V) (congrArg Subtype.val e))
  let E : D.GaugeField → ℂ := fun U => (Real.exp (h U) : ℂ)
  have hE : E ∈ ReflectionGrid.cellObservables (D := D) S := by
    simpa only [E, Complex.ofReal_re] using
      cellObservables_comp hh (p := fun z => (Real.exp z.re : ℂ)) (by fun_prop)
  let P (T : O) := D'.liftedObservable (G.transportTo S T.1 E)
  have hprod : D'.liftedExpectation (fun U => Complex.exp (H U)) = D'.periodicExpectation (fun U => ∏ᶠ T, P T U) := by
    rw [TorusReduction.liftedExpectation_eq D' (H := fun U => Complex.exp (H U)) (Complex.measurable_exp.comp hH.1)]
    refine congrArg D'.periodicExpectation (funext fun U => ?_)
    change Complex.exp (∑ T, B T (D'.liftField U)) = _
    rw [Complex.exp_sum, finprod_eq_prod_of_fintype]; refine Finset.prod_congr rfl fun T _ => ?_
    simp only [P, E, A, B, ChessboardSetup.liftedObservable, ReflectionGrid.transportTo,
      ReflectionGrid.transport, Conventions.signedConjFun, Conventions.signedConj,
      InfiniteLattice.LatticeSymmetry.actOn, ← Complex.ofReal_exp, Complex.conj_ofReal, ite_self]
    rfl
  have hd := (hC D' G hfit).1 i hi P (fun T => (hFacts.reduction D' G hfit).lifted
    _ (hcell T) _ (((hFacts.basic D' G).transport S hS _ (hcell T) _ hS E hE).1))
  have hn : (∏ᶠ T, G.torusChessboardNorm (P T)) ≤ R ^ Fintype.card O := by
    rw [finprod_eq_prod_of_fintype, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun T _ =>
      (TorusReduction.norm_transport hFacts hWeight (g := G) hfit hS (hcell T) (F := E) hE).trans_le (hR j hfit))
  rw [hprod] at hj; have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans (hd.trans hn))
  rw [Real.log_exp, Real.log_pow, hcard, hmean, sub_le_iff_le_add] at hlog
  refine le_of_mul_le_mul_left ?_ hpos; rw [mul_add]
  refine hlog.trans_eq ?_; congr 1
  have hσ : 0 < PeriodicLattice.torusSide D.L D.m := by
    have := D.one_lt_factor
    rw [PeriodicLattice.torusSide]; positivity
  have := D.mesh_pos; have := g.cellSide_pos
  unfold ReflectionGrid.cellsAcross; field_simp

theorem statement_holds : Statement := by
  intro D ν hν g S hS f hf R hR; have hm := ChessboardDomination.sides_tendsto D
  have hz := ((tendsto_const_nhds (x := g.cellSide)).div_atTop hm).const_mul (96 * D.β * (g.cellSide / D.mesh) ^ 3)
  rw [mul_zero] at hz
  have ht := (tendsto_const_nhds (x := Real.log R)).add hz; rw [add_zero] at ht
  refine ge_of_tendsto ht ((hm.eventually_ge_atTop (2 * g.cellSide)).mono fun k hk => ?_)
  exact block_bound hSym hBox hWeight hCells hFacts hC (D.withExponent k) ν hν (g.withExponent k) S hS f hf hk R hR
end MirrorGridsAllSides.JensenBoundFromReflections
end YangMills.Construction
