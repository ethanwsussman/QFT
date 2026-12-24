import YangMills.Polymers.Chessboard.DistanceToFacePlanesAndOpenCellsProof
import YangMills.Response.Bounds.CentredMomentsInTheFineCaseProof
import YangMills.Polymers.States.HatsSumToTheFreeKernelProof
import YangMills.Gibbs.MeansAndValuesOfACellFunction
import YangMills.Moments.Bounds.OneGridForEveryPiece
namespace YangMills.Construction.AdmissibleConstants
open MeasureTheory TestFunctions ChessboardTori ReflectedCopies
open InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergy)
theorem centeredProductBound_holds (hOffset : GridOffsetAvoidsPoints) (hMeans : CellFunctionMeanBounds)
    (hProd : DistinctCellProductBound) : CenteredProductBound := by
  rintro D A b l ε n k hA hb hkn hn hI ⟨j, hlj⟩ hmax hε p α hLip hcube hsep
  have hL1 : (1 : ℝ) < D.L := D.one_lt_factor; have ha : 0 < D.mesh := D.mesh_pos
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < l := lt_of_lt_of_eq (zpow_pos (by linarith) j) hlj.symm
  have hε0 : 0 < ε := hε.symm ▸ (by positivity); obtain ⟨hm1, hm2⟩ := max_le_iff.mp hmax
  have hside : D.IsAdmissibleSide ((D.L : ℝ) ^ j) := ⟨⟨j, rfl⟩, by
    rw [← hlj, le_div_iff₀ (by positivity)]; rw [le_div_iff₀ ha] at hm2
    linarith⟩
  have hhalf : ∀ _ : Fin 4, ∃ i : ℤ, D.mesh * (1 / 2) = D.mesh * ((i : ℝ) + 1 / 2) := fun _ => ⟨0, by simp⟩
  let g₀ : ReflectionGrid D := D.gridOfSide j hside (fun _ => D.mesh * (1 / 2)) hhalf
  have hg₀ : g₀.cellSide = l := hlj.symm
  have hratio : (0 : ℤ) ≤ g₀.cellRatio := by linarith [g₀.two_le_cellRatio]
  set m : ℕ := g₀.cellRatio.toNat with hm
  have hmr : (m : ℝ) = (g₀.cellRatio : ℝ) := by
    suffices ((m : ℤ) : ℝ) = (g₀.cellRatio : ℝ) by exact_mod_cast this
    · rw [hm, Int.toNat_of_nonneg hratio]
  have hlm : l = m * D.mesh := by rw [hmr, ← g₀.cellSide_eq, hg₀]
  have hmla : l / D.mesh = m := hlm.symm ▸ (by field_simp)
  have hcount : (k : ℝ) * (6 * ε / D.mesh + 1) < m := by
    have hkN : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h6 : 6 * ε / D.mesh = 6 * m / (2 ^ 7 * n) := by rw [hε, hlm]; field_simp
    have hterm : 0 ≤ 6 * (m : ℝ) / (2 ^ 7 * n) + 1 := by positivity
    have hNz : (n : ℝ) ≠ 0 := by positivity
    calc (k : ℝ) * (6 * ε / D.mesh + 1) ≤ n * (6 * m / (2 ^ 7 * n) + 1) :=
          h6.symm ▸ mul_le_mul_of_nonneg_right hkN hterm
      _ = 6 * m / 2 ^ 7 + n := by field_simp
      _ < m := by nlinarith [(show (0 : ℝ) < m by nlinarith)]
  choose jj hjj using fun μ : Fin 4 => hOffset D.mesh l ε m k ha hε0 hlm hcount fun i => α i μ
  let c : AmbientSpace := fun μ => D.mesh * ((jj μ : ℝ) + 1 / 2)
  let g : ReflectionGrid D := D.gridOfSide j hside c fun μ => ⟨jj μ, rfl⟩
  have hg : g.HasAdmissibleSide := hside; have hgs : g.cellSide = l := hlj.symm
  have hoff : ∀ μ, g.origin μ = c μ := fun _ => rfl
  have hwall (i) (x : AmbientSpace) (hx : ∀ μ, |x μ - α i μ| ≤ ε) (z) (hz : z ∈ g.walls) :
      2 * ε ≤ TorusMetric.euclidNormVec (x - z) := by
    obtain ⟨μ, t, hz⟩ : ∃ μ t, z ∈ g.wall μ t := by simpa [ReflectionGrid.walls] using hz
    have hzμ : z μ = c μ + l * (t : ℝ) := by rw [(hz : z μ = g.origin μ + t * g.cellSide), hgs, hoff]; ring
    have h1 : 3 * ε ≤ |α i μ - (c μ + l * (t : ℝ))| := hjj μ i t
    have h2 : |x μ - z μ| ≤ TorusMetric.euclidNormVec (x - z) := _root_.YangMills.Construction.StateLaws.abs_apply_le_euclid (x - z) μ
    suffices h4 : |α i μ - (c μ + l * (t : ℝ))| ≤ |x μ - z μ| + ε by
      linarith only [h1, h2, h4]
    · rw [← hzμ, (show α i μ - z μ = (x μ - z μ) - (x μ - α i μ) from by ring)]
      exact (abs_sub _ _).trans (add_le_add le_rfl (hx μ))
  -- Each hat lives in a convex cube disjoint from the walls.
  have cell (i) : ∃ k, ∀ x, p i x ≠ 0 → x ∈ g.cell k := by
    have cube (x : AmbientSpace) : x ∈ Metric.closedBall (α i) ε ↔ ∀ μ, |x μ - α i μ| ≤ ε := by
      simp only [Metric.mem_closedBall, dist_pi_le_iff hε0.le, Real.dist_eq]
    have disj : Disjoint (Metric.closedBall (α i) ε) g.walls := Set.disjoint_left.mpr fun x hx hz => by
      have h := hwall i x ((cube x).mp hx) x hz
      simp [TorusMetric.euclidNormVec] at h; linarith
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := WallDistance.convex_subset_interior_cell g (convex_closedBall _ _) disj
    exact ⟨k, fun x hx => interior_subset (h ((cube x).mpr (hcube i x hx)))⟩
  choose idx hincell using cell
  have hst (i) : SupportedInCell (⟨g, hg, idx i⟩ : GridCell D) (2 * ε) (p i) := by
    refine ⟨by positivity, ?_, hLip i, ⟨α i, fun x hx => ?_⟩, hincell i, fun x hx => hwall i x (hcube i x hx)⟩
    · show 2 * ε ≤ g.cellSide / 4; rw [hgs, hε]
      suffices h128 : l / (2 ^ 7 * (n : ℝ)) ≤ l / 2 ^ 7 by linarith [(show l / 2 ^ 7 = l / 128 by norm_num)]
      · exact div_le_div_of_nonneg_left hl.le (by positivity) (by nlinarith)
    · exact _root_.YangMills.Construction.StateLaws.BlockMeanKernelProof.euclidNormVec_le hε0.le fun μ => hcube i x hx μ
  by_cases hz : ∃ i, p i = 0
  · obtain ⟨i, hi⟩ := hz
    have hnn : 0 ≤ ∏ i, 2 * copyBound A b l (2 * ε) (p i) :=
      Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (copyBound_nonneg_of_nonneg hA _)
    intro ν _ ρ _
    · have h0 (U : InfiniteLattice.GaugeField (PeriodicLattice.meshSize D.L ((D.K : ℕ) : ℤ))) :
          ∏ i', (smearedEnergy (p i') U - ∫ V, smearedEnergy (p i') V ∂ρ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, smearedEnergy])
      simpa only [h0, integral_zero, abs_zero] using hnn
  push Not at hz; choose pt hpt using fun i => Function.ne_iff.mp (hz i)
  have hdiam {x y : AmbientSpace} {t : Fin 4 → ℤ} : x ∈ g.cell t → y ∈ g.cell t →
      euclidDistR4 x y ≤ 2 * l := fun hx hy => show TorusMetric.euclidNormVec (x - y) ≤ 2 * l by
    refine _root_.YangMills.Construction.StateLaws.BlockMeanKernelProof.euclidNormVec_le hl.le fun μ => ?_
    have h1 := hx μ
    have h2 := hy μ; rw [hgs] at h1 h2
    show |x μ - y μ| ≤ l; rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hinj : Function.Injective idx := fun ⦃i⦄ ⦃i'⦄ hii => by
    by_contra hne; have h1 := hsep i i' hne (pt i) (pt i') (hpt i) (hpt i')
    have hx := hincell i _ (hpt i); have hy := hincell i' _ (hpt i')
    rw [← hii] at hy; linarith [hdiam hx hy]
  let cd : Fin k → GridCell D := fun i => ⟨g, hg, idx i⟩
  intro ν hν ρ hρ; let e (i) := ∫ V, smearedEnergy (p i) V ∂ρ
  have hcell (i) := hMeans D A b hA hb hI (cd i) (2 * ε) (p i) (hst i) ρ hρ
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_prod, Complex.ofReal_sub]
  exact hProd D g hg k idx hinj (fun i => centredSmeared D (p i) (e i))
    (fun i => 2 * copyBound A b l (2 * ε) (p i)) (fun i => (hcell i).1)
    (fun i m' hm' => by
      have hside : (cd i).side = l := hgs
      simpa only [hside] using! (hcell i).2 m' (by rwa [hside, ← hgs])) ν hν
end YangMills.Construction.AdmissibleConstants
