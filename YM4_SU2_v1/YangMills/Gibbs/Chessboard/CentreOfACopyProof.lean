import YangMills.Gibbs.Chessboard.DominationByTheChessboardProof
import YangMills.Gibbs.MeansAndValuesOfACellFunction
namespace YangMills.Construction.ReflectedCopies
open ChessboardTori
open InfiniteLattice (AmbientSpace smearedEnergy)
variable {D : ChessboardSetup}
section
open Filter MeasureTheory Set
open ReflectionsAndOneInsertion (complexSmeared)
open MirrorGridsAllSides.GridSetup (integralOf)
theorem sub_const_mem_cellObservables {S : Set AmbientSpace} {F : D.GaugeField → ℂ}
    (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) (z : ℂ) :
    (fun U => F U - z) ∈ ReflectionGrid.cellObservables (D := D) S :=
  MirrorGridsAllSides.cellObservables_comp hF (p := fun w => w - z) (continuous_id.sub continuous_const)
theorem cellCount_ne_zero (n : EvenIndexVector) : cellCount n ≠ 0 := Finset.card_ne_zero.mpr ⟨0, by
  simp only [EvenIndexVector.indexBox, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply, le_refl, true_and]
  exact fun κ => by linarith [n.two_le κ]⟩
namespace CellFunctionMeans
private theorem chessboardNormOfCell_add_const_le (hC : MirrorGridsAllSides.chessboardEstimate_allSides)
    (hG : MirrorGridsAllSides.MirrorGridFacts) {D : ChessboardSetup} (g : ReflectionGrid D) (h2 : 2 *
    g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) {S : Set InfiniteLattice.AmbientSpace} (hS : S ∈ g.cellSet)
    {F : D.GaugeField → ℂ} (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) (z : ℂ) {E : D.GaugeField → ℂ}
    (hE : ∀ U, E U = F U + z) : g.chessboardNormOfCell S E ≤ g.chessboardNormOfCell S F + ‖z‖ := by
  have hR := (hG.reduction D g h2).lifted S hS F hF
  have hcell : D.proj '' S ∈ g.torusCellSet := ⟨S, hS, rfl⟩
  obtain ⟨-, h1mem, h1, hsum⟩ := (hC.1 D g h2 _ hcell).2
  let H := ![D.liftedObservable F, fun _ => (1 : ℂ)]
  have hH : ∀ i, H i ∈ g.torusCellObservables (D.proj '' S) := fun i => by
    fin_cases i
    · exact hR
    · exact h1mem
  have heq : D.liftedObservable E = fun U => ∑ i, (![1, z] : Fin 2 → ℂ) i * H i U := funext fun U => by
    simp [Fin.sum_univ_two, H, ChessboardSetup.liftedObservable, hE]
  unfold ReflectionGrid.chessboardNormOfCell
  have hbij := MirrorGridsAllSides.ChessboardAllSides.image_bijOn ((hG.basic D g).torus h2).2.1 hcell
  rw [heq, g.chessboardNorm_eq_torusChessboardNorm hbij, g.chessboardNorm_eq_torusChessboardNorm hbij]
  simpa [Fin.sum_univ_two, H, h1] using hsum ![1, z] H hH
end CellFunctionMeans
theorem cellFunctionMeanBounds_holds (hAM : TiledMeanIsPeriodicExpectation) (hO : SmearedMemCellObservables)
    (hProd : AdmissibleConstants.DistinctCellProductBound)
    (hC : MirrorGridsAllSides.chessboardEstimate_allSides) (hG : MirrorGridsAllSides.MirrorGridFacts) :
    AdmissibleConstants.CellFunctionMeanBounds := fun D A b hA hb hI c ϱ h hh ν hν => by
  obtain ⟨κ, hκ⟩ := hI c ϱ h hh
  set q := copyBound A b c.side ϱ h with hq
  have hq0 : 0 ≤ q := AdmissibleConstants.copyBound_nonneg_of_nonneg hA h
  have hobs := hO D c ϱ h hh
  have hF : centredSmeared D h κ ∈ ReflectionGrid.cellObservables (D := D) c.cell :=
    sub_const_mem_cellObservables hobs (κ : ℂ)
  have hOobs := _root_.YangMills.Construction.ChessboardTori.ChessboardEstimateAndSubadditivity.isBoundedObservable_of_mem_cellObservables hobs
  have hval (m' : ℕ+) (hm' : 2 * c.side ≤ PeriodicLattice.torusSide D.L m') :
      (c.grid.withExponent m').chessboardNormOfCell c.cell (centredSmeared D h κ) ≤ q := by
    let j := (((m' : ℕ) : ℤ) - c.grid.q).toNat
    have hj : PeriodicLattice.torusSide D.L m' = 2 * (D.L : ℝ) ^ j * c.grid.cellSide := by
      have he := CellsBlocksAndSigns.cellsPerTorusSide_mul_cellSide (c.grid.withExponent m') hm'
      unfold ReflectionGrid.cellsPerTorusSide at he; push_cast at he; exact he.symm
    have hfun := hAM D c.grid c.hasAdmissibleSide c.cell c.cell_mem_cellSet _ hF m' j hj
    obtain ⟨him, hre0, hreq⟩ := hκ j
    set z := tiledMean c.grid (cubicCounts D j) c.cell (centredSmeared D h κ) with hz
    have hnorm : ‖z‖ = z.re := (FamilyChessboardBound.re_eq_norm_of_im_eq_zero z him hre0).symm
    have hN := cellCount_ne_zero (cubicCounts D j); rw [hfun, hnorm]
    rw [one_div, Real.rpow_inv_le_iff_of_pos hre0 hq0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)), Real.rpow_natCast]
    exact hreq
  let e := ∫ U, smearedEnergy h U ∂ν
  have he : ‖(κ : ℂ) - e‖ ≤ q := by
    have hprob : IsProbabilityMeasure ν := (show InfiniteLattice.IsPeriodicGibbs D.β ν from hν).1.1
    have hsub : integralOf D ν (centredSmeared D h κ) = integralOf D ν (complexSmeared D h) - (κ : ℂ) := by
      unfold integralOf centredSmeared
      have hi := @InfiniteLattice.IsBoundedObservable.integrable _ _ hOobs ν (inferInstance : IsFiniteMeasure ν)
      have hk : Integrable (fun _ => (κ : ℂ)) ν := integrable_const _
      erw [integral_sub hi hk, show (∫ _, (κ : ℂ) ∂ν) = κ by simp]
    have hv : integralOf D ν (complexSmeared D h) = (e : ℂ) := integral_ofReal; rw [norm_sub_rev, ← hv, ← hsub]
    simpa only [Fintype.prod_unique] using! hProd D c.grid c.hasAdmissibleSide 1 (fun _ => c.index) (fun i j _ =>
      Subsingleton.elim i j) (fun _ => centredSmeared D h κ) (fun _ => q) (fun _ => hF) (fun _ => hval) ν hν
  refine ⟨sub_const_mem_cellObservables hobs (e : ℂ), fun m' hm' => ?_⟩
  have hshift := CellFunctionMeans.chessboardNormOfCell_add_const_le hC hG (D := D.withExponent m')
    (c.grid.withExponent m') hm' c.cell_mem_cellSet hF ((κ : ℂ) - e)
    (E := centredSmeared D h e) fun U => by unfold centredSmeared; ring
  exact hshift.trans ((add_le_add (hval m' hm') he).trans_eq (two_mul q).symm)
end

private theorem le_pow_of_rpow_inv_le {x y R E q₀ q : ℝ} {N : ℕ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hroot : x ^ (1 / (N : ℝ)) ≤ R * y ^ (1 / 16 : ℝ)) (hRE : R ≤ E) (hR : 1 ≤ R)
    (hq₀ : 0 ≤ q₀) (hy₀ : y ≤ q₀ ^ 16) (hq : E * q₀ ≤ q) : x ≤ q ^ N := by
  have h₁ : y ^ (1 / 16 : ℝ) ≤ q₀ := by
    rwa [one_div, Real.rpow_inv_le_iff_of_pos hy hq₀ (by norm_num), Real.rpow_ofNat]
  have h₂ : x ^ (1 / (N : ℝ)) ≤ q :=
    hroot.trans ((mul_le_mul_of_nonneg_left h₁ (by linarith)).trans
      ((mul_le_mul_of_nonneg_right hRE hq₀).trans hq))
  calc x = (x ^ (1 / (N : ℝ))) ^ N := by rw [one_div, Real.rpow_inv_natCast_pow hx hN.ne']
    _ ≤ q ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h₂ N
private theorem exp_mul_copyBound_le {A₀ b₀ b₁ l ϱ : ℝ} (h : AmbientSpace → ℝ) (hA₀ : 0 ≤ A₀) (hb₁ : 0 ≤ b₁)
    (hϱ : 0 < ϱ) (hϱl : ϱ ≤ l / 4) (hn : 0 ≤ radiusNorm ϱ h) : Real.exp (b₁ * l ^ 4 +
    b₁ * TorusBound.logPos (1 / l) ^ (1 / 20 : ℝ)) * copyBound A₀ b₀ l ϱ h ≤ copyBound A₀ (b₀ + b₁) l ϱ h := by
  have hl : ϱ ≤ l := by linarith
  have hlog : TorusBound.logPos (1 / l) ^ (1 / 20 : ℝ) ≤ TorusBound.logPos (1 / ϱ) ^ (1 / 20 : ℝ) :=
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max (Real.log_le_log (one_div_pos.mpr (hϱ.trans_le hl))
        (one_div_le_one_div_of_le hϱ hl)) le_rfl) (by norm_num)
  unfold copyBound copySize; rw [← mul_assoc, mul_left_comm _ A₀, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA₀) hn
  linarith only [mul_le_mul_of_nonneg_left hlog hb₁]
private theorem radiusNorm_nonneg (ϱ : ℝ) (h : AmbientSpace → ℝ) : 0 ≤ radiusNorm ϱ h :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _)
theorem sixteenCopiesImpliesInequality_holds
    (hChess : ChessboardNormBoundedByMinimalTorus) (hTiled : TiledIntegralFallsWithPeriods)
    (hObs : SmearedMemCellObservables) :
    SixteenCopiesImpliesInequality := fun D A₀ b₀ b₁ hA₀ hb₀ hb₁ h16 hRatio c ϱ h hh => by
  obtain ⟨κ, hκ⟩ := h16 c ϱ h hh; refine ⟨κ, fun j => ?_⟩
  have hF : centredSmeared D h κ ∈ ReflectionGrid.cellObservables (D := D) c.cell :=
    ReflectedCopies.sub_const_mem_cellObservables (hObs D c ϱ h hh) (κ : ℂ)
  obtain ⟨him, hre, -⟩ := hTiled D c.grid c.hasAdmissibleSide c.cell c.cell_mem_cellSet _ hF j
  obtain ⟨hR, hchess⟩ := hChess D c.grid c.hasAdmissibleSide j
  have hroot := hchess c.cell c.cell_mem_cellSet _ hF
  have hZ : 0 ≤ torusPartition c.grid (cubicCounts D j) := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have hn := radiusNorm_nonneg ϱ h
  have hq₀ : 0 ≤ copyBound A₀ b₀ c.side ϱ h := mul_nonneg (mul_nonneg hA₀ (Real.exp_pos _).le) hn
  have hRb := hRatio c.grid c.hasAdmissibleSide j
  have hle := le_pow_of_rpow_inv_le (Nat.pos_of_ne_zero (cellCount_ne_zero (cubicCounts D j))) (norm_nonneg _)
    (norm_nonneg _) hroot hRb hR hq₀ hκ (exp_mul_copyBound_le h hA₀ hb₁ hh.radius_pos hh.radius_le hn)
  refine ⟨?_, ?_, (Complex.re_le_norm _).trans hle⟩
  · rw [tiledMean, Complex.div_ofReal_im, him, zero_div]
  · simpa only [tiledMean, Complex.div_ofReal_re] using! div_nonneg hre hZ
end YangMills.Construction.ReflectedCopies
