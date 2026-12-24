import YangMills.Gibbs.Chessboard.CellsBoxesAndParitiesProof
import YangMills.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof

namespace YangMills.Construction.MirrorGridsAllSides
open ChessboardTori (ReflectionGrid)
def chessboardEstimate_allSides : Prop :=
  ChessboardTori.TorusChessboardSeminorms.Statement ∧ ChessboardTori.ChessboardBoundOnReflectionGrids.Statement
def AllGridsFiniteCellsInCoarserCell : Prop := ∀ (D : GridSetup) (g : ReflectionGrid D) {ι : Type} [Fintype ι]
    (idx : ι → Fin 4 → ℤ), ∃ g' : ReflectionGrid D, g'.IsCoarsening g ∧ ∃ S' ∈ g'.cellSet, ∀ i, g.cell (idx i) ⊆ S'
structure MirrorGridFacts : Prop where
  basic : ChessboardTori.GridBasicProperties.Statement
  reduction : ChessboardTori.TorusReduction.Statement
  mono : ∀ (D : GridSetup) (S S' : Set InfiniteLattice.AmbientSpace), S ⊆ S' →
    ReflectionGrid.cellObservables (D := D) S ⊆ ReflectionGrid.cellObservables (D := D) S'
  coarser : AllGridsFiniteCellsInCoarserCell

open Set
namespace ChessboardAllSides
variable {D : GridSetup} {g : ChessboardTori.ReflectionGrid D}
theorem image_bijOn (hq : g.TorusGroupQuotient) {C : Set D.Torus} (hC : C ∈ g.torusCellSet) :
    BijOn (fun r' : D.Torus → D.Torus => r' '' C) g.inducedTorusMaps g.torusCellSet :=
  ChessboardTori.CellsBlocksAndSigns.bijOn_torusCellImage g hC hq.image_cell hq.unique_map
theorem conj_mem {C : Set D.Torus} {F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ}
    (hF : F ∈ g.torusCellObservables C) : conjFun F ∈ g.torusCellObservables C := by
  obtain ⟨f, hm, ⟨c, hc⟩, hr⟩ := hF
  refine ⟨fun u => starRingEnd ℂ (f u), Complex.continuous_conj.measurable.comp hm,
    ⟨c, fun u => by simpa using hc u⟩, fun U => ?_⟩
  simp only [conjFun, hr U]
theorem one_mem (C : Set D.Torus) : (fun _ => (1 : ℂ)) ∈ g.torusCellObservables C :=
  ⟨fun _ => 1, measurable_const, ⟨1, fun _ => by simp⟩, fun _ => rfl⟩
end ChessboardAllSides

theorem cellObservables_comp {D : GridSetup} {S : Set InfiniteLattice.AmbientSpace}
    {F : D.GaugeField → ℂ} (hF : F ∈ ReflectionGrid.cellObservables (D := D) S)
    {p : ℂ → ℂ} (hp : Continuous p) : (fun U => p (F U)) ∈ ReflectionGrid.cellObservables (D := D) S := by
  obtain ⟨f,hf,⟨C,hC⟩,rfl⟩ := hF
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ) C).exists_bound_of_continuousOn hp.continuousOn
  exact ⟨p ∘ f,hp.measurable.comp hf,⟨M,fun u => hM _ (by simpa using hC u)⟩,rfl⟩

open MeasureTheory
open Filter in
theorem ChessboardDomination.sides_tendsto (D : GridSetup) :
    Tendsto (fun j : ℕ+ => PeriodicLattice.torusSide D.L j) atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt D.one_lt_factor).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).comp tendsto_PNat_val_atTop_atTop

/-- A uniform torus bound on the exponential gives a bound with no surface error. -/
def JensenBoundFromReflections.Statement : Prop := ∀ (D : GridSetup) (ν : Measure D.GaugeField), ν ∈
    D.periodicGibbs → ∀ g : ChessboardTori.ReflectionGrid D, ∀ S ∈ g.cellSet, ∀ f : D.GaugeField → ℝ,
    (fun U => (f U : ℂ)) ∈ ChessboardTori.ReflectionGrid.cellObservables (D := D) S →
    ∀ R : ℝ, (∀ j : ℕ+, 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L j →
    (g.withExponent j).chessboardNormOfCell S (fun U => (Real.exp (f U) : ℂ)) ≤ R) → ∫ U, f U ∂ν ≤ Real.log R
end YangMills.Construction.MirrorGridsAllSides

namespace YangMills.Construction.MirrorGridsAllSides
open ChessboardTori (ReflectionGrid)
theorem cellObservables_mono {D : GridSetup} {S S' : Set InfiniteLattice.AmbientSpace} (hSS : S ⊆ S') :
    ReflectionGrid.cellObservables (D := D) S ⊆ ReflectionGrid.cellObservables (D := D) S' := by
  rintro F ⟨f, hf, ⟨C, hC⟩, rfl⟩
  have hlink (b : ReflectionGrid.interiorLinks (D := D) S) :
      b.1 ∈ ReflectionGrid.interiorLinks (D := D) S' := ⟨interior_mono hSS b.2.1, interior_mono hSS b.2.2⟩
  exact ⟨fun v => f fun b => v ⟨b.1, hlink b⟩,
    hf.comp (Measurable.of_eval fun b => measurable_pi_apply _), ⟨C, fun v => hC _⟩, rfl⟩

open Set
theorem allGridsFiniteCellsInCoarserCell_holds : AllGridsFiniteCellsInCoarserCell := by
  intro D Γ ι _ idx; let M := Finset.univ.sup fun p : ι × Fin 4 => (idx p.1 p.2).natAbs
  have hL1 : (1 : ℝ) < D.L := D.one_lt_factor; have hside := Γ.cellSide_pos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 * M + 1 : ℕ) : ℝ) hL1
  let u : Fin 4 → ℤ := fun _ => -(M : ℤ); let Γ' := Γ.coarsen n u
  have hside' : Γ'.cellSide = (D.L : ℝ) ^ n * Γ.cellSide := Γ.coarsen_cellSide n u
  refine ⟨Γ', Γ.coarsen_isCoarsening n u, Γ'.cell 0, ⟨0, rfl⟩, ?_⟩
  · intro i x hx μ
    have hk : (idx i μ).natAbs ≤ M :=
      Finset.le_sup (f := fun p : ι × Fin 4 => (idx p.1 p.2).natAbs) (Finset.mem_univ (i, μ))
    have hxμ := hx μ; have horigin : Γ'.origin μ = Γ.origin μ + Γ.cellSide * u μ := rfl
    have hkμ : |idx i μ| ≤ (M : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hk
    have hlo : ((-(M : ℤ) : ℤ) : ℝ) ≤ idx i μ := by exact_mod_cast (abs_le.mp hkμ).1
    have hhi : (idx i μ : ℝ) ≤ M := by exact_mod_cast (abs_le.mp hkμ).2
    have hu : ((u μ : ℤ) : ℝ) = -(M : ℝ) := by simp [u]
    obtain ⟨hx0, hx1⟩ := hxμ
    rw [horigin, hside']; simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, hu, mem_Icc]
    push_cast at hlo hn; constructor
    · nlinarith
    · suffices hwide : (2 * (M : ℝ) + 1) * Γ.cellSide ≤ (D.L : ℝ) ^ n * Γ.cellSide by nlinarith
      · exact mul_le_mul_of_nonneg_right hn.le hside.le
end YangMills.Construction.MirrorGridsAllSides
