import YangMills.Gibbs.Chessboard.MirrorGridOrientationsAndReflectionProducts
import YangMills.Gibbs.Chessboard.TransferPicture
import YangMills.Gibbs.Chessboard.ExpectationOnTheSideGroup
import YangMills.Gibbs.Chessboard.ChessboardEstimate
import YangMills.Lattice.Coordinates.WilsonWeightGaugeInvariance
open Set
noncomputable section
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace CellsBlocksAndSigns
abbrev torusLength (D : ChessboardSetup) : ℝ := PeriodicLattice.torusSide D.L D.m
theorem int_eq_of_scaled_bounds {s : ℝ} (hs : 0 < s) {a b : ℤ} (h1 : s * b < s * a + s)
    (h2 : s * a < s * b + s) : a = b := by
  rw [← mul_add_one, mul_lt_mul_iff_right₀ hs] at h1 h2; have hb : b < a + 1 := by exact_mod_cast h1
  have ha : a < b + 1 := by exact_mod_cast h2
  omega
theorem exists_mod_decomp {n : ℤ} (hn : 0 < n) (a k : ℤ) : ∃ i j : ℤ, a ≤ i ∧ i ≤ a + n - 1 ∧ k = i + n * j := by
  have h1 := Int.emod_nonneg (k - a) hn.ne'
  have h2 := Int.emod_lt_of_pos (k - a) hn; have h3 := Int.emod_add_mul_ediv (k - a) n
  exact ⟨a + (k - a) % n, (k - a) / n, by omega, by omega, by linarith⟩
section
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem q_le_m (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : g.q ≤ ((D.m : ℕ) : ℤ) := by
  apply (zpow_le_zpow_iff_right₀ D.one_lt_factor).mp
  rw [zpow_natCast]; exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)
theorem cellsPerTorusSide_mul_cellSide (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) :
    (g.cellsPerTorusSide : ℝ) * g.cellSide = PeriodicLattice.torusSide D.L D.m := by
  have hn := sub_nonneg.mpr (q_le_m g h)
  unfold ReflectionGrid.cellsPerTorusSide ReflectionGrid.cellSide PeriodicLattice.torusSide; push_cast
  rw [mul_assoc, ← zpow_natCast (D.L : ℝ) (((D.m : ℕ) : ℤ) - g.q).toNat, Int.toNat_of_nonneg hn,
    ← zpow_add₀ (zero_lt_one.trans D.one_lt_factor).ne', sub_add_cancel, zpow_natCast]
theorem mem_cell_iff {k : Fin 4 → ℤ} {x : AmbientSpace} : x ∈ g.cell k ↔ ∀ μ, g.origin μ + g.cellSide * k μ ≤ x μ ∧
      x μ ≤ g.origin μ + g.cellSide * k μ + g.cellSide := by
  simp only [ReflectionGrid.cell, Set.mem_ofPred_eq, mem_Icc, sub_nonneg, sub_le_iff_le_add']
def cellCentre (k : Fin 4 → ℤ) : AmbientSpace := fun μ => g.origin μ + g.cellSide * k μ + g.cellSide / 2
def transportMap (k k' : Fin 4 → ℤ) (x : AmbientSpace) : AmbientSpace := fun μ =>
  if Even (k' μ - k μ) then x μ + ((k' μ - k μ : ℤ) : ℝ) * g.cellSide
  else 2 * g.origin μ + ((k μ + k' μ + 1 : ℤ) : ℝ) * g.cellSide - x μ
theorem transportMap_apply (k k' : Fin 4 → ℤ) (x : AmbientSpace) (μ : Fin 4) : transportMap g k k' x μ =
      if Even (k' μ - k μ) then x μ + ((k' μ - k μ : ℤ) : ℝ) * g.cellSide
      else 2 * g.origin μ + ((k μ + k' μ + 1 : ℤ) : ℝ) * g.cellSide - x μ := rfl
theorem transportMap_isProductOfCoordMaps (k k' : Fin 4 → ℤ) :
    g.IsProductOfCoordMaps (transportMap g k k') := fun μ => by
  by_cases h : Even (k' μ - k μ)
  · obtain ⟨t, ht⟩ := h; refine Or.inl ⟨t, fun x => ?_⟩
    rw [transportMap_apply, if_pos (show Even (k' μ - k μ) from ⟨t, ht⟩), ht, ReflectionGrid.coordShift]
    push_cast; ring
  · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp h; refine Or.inr ⟨k μ + t + 1, fun x => ?_⟩
    have hs : k μ + k' μ + 1 = 2 * (k μ + t + 1) := by omega
    rw [transportMap_apply, if_neg h, hs, ReflectionGrid.coordReflect]; push_cast; ring
theorem image_cell_eq {r : Equiv.Perm AmbientSpace} {k k' : Fin 4 → ℤ}
    (h : ∀ x, x ∈ g.cell k ↔ r x ∈ g.cell k') : r '' g.cell k = g.cell k' := by
  ext z
  refine ⟨?_, fun hz => ⟨(r⁻¹ : Equiv.Perm AmbientSpace) z, (h _).2 (by simpa using hz), by simp⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
theorem image_transportMap {k k' : Fin 4 → ℤ} {s : Equiv.Perm AmbientSpace}
    (hf : (s : AmbientSpace → AmbientSpace) = transportMap g k k') :
    s '' g.cell k = g.cell k' := image_cell_eq g fun x => by
  rw [mem_cell_iff, mem_cell_iff, hf]
  refine forall_congr' fun μ => ?_; rw [transportMap_apply]
  split_ifs <;> push_cast <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
theorem exists_mem_reflectionGroup_transport (cf : g.ReflectionGroupCoordForm) (k k' : Fin 4 → ℤ) :
    ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = transportMap g k k' ∧ s '' g.cell k = g.cell k' := by
  obtain ⟨s, hs, hf⟩ := cf.realize _ (transportMap_isProductOfCoordMaps g k k')
  exact ⟨s, hs, hf, image_transportMap g hf⟩
theorem coe_eq_transportMap (cf : g.ReflectionGroupCoordForm) {k k' : Fin 4 → ℤ}
    {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup) (h : r '' g.cell k = g.cell k') :
    (r : AmbientSpace → AmbientSpace) = transportMap g k k' := by
  obtain ⟨s, hs, hf, him⟩ := exists_mem_reflectionGroup_transport g cf k k'
  have e := (cf.unique_map _ ⟨k, rfl⟩ _ ⟨k', rfl⟩).unique (y₁ := ⟨r, hr⟩) (y₂ := ⟨s, hs⟩) h him
  have hrs : r = s := congrArg Subtype.val e; rwa [hrs]
theorem torusCellInterior_image (hsame : g.SameTorusImageCriterion) {S : Set AmbientSpace}
    (hS : S ∈ g.cellSet) : g.torusCellInterior (D.proj '' S) = D.proj '' interior S := by
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec
    (p := fun S' : Set AmbientSpace => S' ∈ g.cellSet ∧ D.proj '' S' = D.proj '' S) ⟨S, hS, rfl⟩
  change D.proj '' interior (g.liftCell (D.proj '' S)) = _
  change g.liftCell (D.proj '' S) ∈ g.cellSet at h1
  change D.proj '' g.liftCell (D.proj '' S) = _ at h2
  obtain ⟨k, rfl⟩ := hS; obtain ⟨k', hk'⟩ := h1
  rw [← hk'] at h2 ⊢; exact ((hsame k k').2 h2.symm).symm ▸ rfl
def shiftIndex (n : ℤ) (k j : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => k μ + n * j μ
variable {g} {n : ℤ}
theorem image_translate_cell (hn : torusLength D = n * g.cellSide) (k j : Fin 4 → ℤ) :
    translate (TestFunctions.latticeTranslate (torusLength D) j) '' g.cell k = g.cell (shiftIndex n k j) := by
  let e := Homeomorph.addRight (TestFunctions.latticeTranslate (torusLength D) j)
  have hpre : e ⁻¹' g.cell (shiftIndex n k j) = g.cell k := by
    ext x; change x + TestFunctions.latticeTranslate (torusLength D) j ∈ g.cell (shiftIndex n k j) ↔ _
    rw [CellsBlocksAndSigns.mem_cell_iff, CellsBlocksAndSigns.mem_cell_iff]; refine forall_congr' fun μ => ?_
    simp only [Pi.add_apply, TestFunctions.latticeTranslate, shiftIndex, hn]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  change e '' g.cell k = g.cell (shiftIndex n k j); rw [← hpre, Set.image_preimage_eq _ e.surjective]
theorem image_proj_translate (j : Fin 4 → ℤ) (A : Set AmbientSpace) :
    D.proj '' (translate (TestFunctions.latticeTranslate (torusLength D) j) '' A) = D.proj '' A := by
  rw [← image_comp]; exact image_congr fun x _ => TestFunctions.torusProj_add_latticeTranslate _ _ _
theorem image_translate_interior (v : AmbientSpace) (A : Set AmbientSpace) :
    translate v '' interior A = interior (translate v '' A) := (Homeomorph.addRight v).image_interior A
/-- A projected interior point determines the full cell modulo periods. -/
theorem shift_of_mem_image (hn : torusLength D = n * g.cellSide) {k k' : Fin 4 → ℤ} {x : AmbientSpace}
    (hx : ∀ μ, g.origin μ + g.cellSide * k μ < x μ ∧ x μ < g.origin μ + g.cellSide * k μ + g.cellSide)
    (hu : D.proj x ∈ D.proj '' g.cell k') : ∃ j, k' = shiftIndex n k j := by
  obtain ⟨y, hy, hyu⟩ := hu
  obtain ⟨j, hj⟩ := TestFunctions.exists_latticeTranslate_of_torusProj_eq hyu; refine ⟨j, ?_⟩
  subst hj; rw [mem_cell_iff] at hy
  funext μ; obtain ⟨h1, h2⟩ := hy μ; obtain ⟨l, u⟩ := hx μ
  simp only [Pi.add_apply, TestFunctions.latticeTranslate, hn] at h1 h2
  refine (int_eq_of_scaled_bounds g.cellSide_pos ?_ ?_).symm <;>
    simp only [shiftIndex] <;> push_cast <;> linarith

theorem proj_image_cell_eq_iff (hn : torusLength D = n * g.cellSide) {k k' : Fin 4 → ℤ} :
    D.proj '' g.cell k = D.proj '' g.cell k' ↔ ∃ j, k' = shiftIndex n k j := by
  refine ⟨fun h => ?_, ?_⟩
  · have hmid (μ) : g.origin μ + g.cellSide * k μ < cellCentre g k μ ∧
        cellCentre g k μ < g.origin μ + g.cellSide * k μ + g.cellSide := by
      simp only [cellCentre]
      constructor <;> linarith [g.cellSide_pos]
    apply shift_of_mem_image hn hmid; rw [← h]
    exact mem_image_of_mem _ ((mem_cell_iff g).mpr fun μ => ⟨(hmid μ).1.le, (hmid μ).2.le⟩)
  · rintro ⟨j, rfl⟩; rw [← image_translate_cell hn, image_proj_translate]
theorem sameTorusImageCriterion (hn : torusLength D = n * g.cellSide) (hcp : g.cellsAcross = n) :
    g.SameTorusImageCriterion := fun k k' => by
  refine ⟨?_, fun h => ?_⟩
  · rw [proj_image_cell_eq_iff hn]; refine ⟨?_, fun ⟨j, hj⟩ => ?_⟩
    · rintro ⟨j, rfl⟩; refine ⟨j, fun μ => ?_⟩
      rw [hcp]; simp only [shiftIndex]
      push_cast; ring
    · refine ⟨j, funext fun μ => ?_⟩
      have h := hj μ; rw [hcp] at h; have h' : k' μ - k μ = n * j μ := by exact_mod_cast h
      simp only [shiftIndex]; linarith
  · obtain ⟨j, rfl⟩ := (proj_image_cell_eq_iff hn).mp h
    rw [← image_translate_cell hn, ← image_translate_interior, image_proj_translate]
theorem blockCellsRepresent (hn : torusLength D = g.cellsPerTorusSide * g.cellSide)
    (hpos : 0 < g.cellsPerTorusSide) (k0 : Fin 4 → ℤ)
    (hc : g.cellsWithin (g.block k0) = g.cell '' g.blockIndices k0) : g.BlockCellsRepresent (g.block k0) := by
  refine BijOn.mk (fun S hS => mem_image_of_mem _ hS.1) (@fun S hS S' hS' e => ?_) ?_
  · rw [hc] at hS hS'; obtain ⟨a, ha, rfl⟩ := hS
    obtain ⟨b, hb, rfl⟩ := hS'; obtain ⟨j, hj⟩ := (proj_image_cell_eq_iff hn).mp e
    refine congrArg g.cell (funext fun μ => Eq.symm (sub_eq_zero.mp ?_))
    have hd : g.cellsPerTorusSide ∣ b μ - a μ := ⟨j μ, by rw [hj, shiftIndex, add_sub_cancel_left]⟩
    have h₁ := ha μ; have h₂ := hb μ
    exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨i, hi, j, rfl⟩ : ∃ i ∈ g.blockIndices k0, ∃ j, k = shiftIndex g.cellsPerTorusSide i j := by
      choose i j h1 h2 h3 using fun μ => exists_mod_decomp hpos (k0 μ) (k μ)
      exact ⟨i, fun μ => ⟨h1 μ, h2 μ⟩, j, funext h3⟩
    refine ⟨g.cell i, by rw [hc]; exact mem_image_of_mem _ hi, ?_⟩
    exact (proj_image_cell_eq_iff hn).mpr ⟨j, rfl⟩
theorem exists_translate_mem (cf : g.ReflectionGroupCoordForm) (hn : torusLength D = n * g.cellSide)
    (hev : Even n) (j : Fin 4 → ℤ) : ∃ t ∈ g.reflectionGroup, (t : AmbientSpace → AmbientSpace) =
    translate (TestFunctions.latticeTranslate (torusLength D) j) ∧ orientationSign t = 1 := by
  obtain ⟨h, hh⟩ := hev
  obtain ⟨t, ht, e, s⟩ := cf.translate_mem fun μ => h * j μ; refine ⟨t, ht, ?_, s⟩
  rw [e]; congr 1
  funext μ; simp only [TestFunctions.latticeTranslate, hn, hh]
  push_cast; ring
end
theorem bijOn_torusCellImage {E : ChessboardTori.ChessboardSetup} (g : ChessboardTori.ReflectionGrid E)
    {C₀ : Set E.Torus} (hC₀ : C₀ ∈ g.torusCellSet) (hact : ∀ r' ∈ g.inducedTorusMaps, ∀ C ∈ g.torusCellSet,
    r' '' C ∈ g.torusCellSet) (hsimple : ∀ C ∈ g.torusCellSet, ∀ C' ∈ g.torusCellSet, ∃! r', r' ∈ g.inducedTorusMaps ∧
    r' '' C = C') : BijOn (fun r : E.Torus → E.Torus => r '' C₀) g.inducedTorusMaps g.torusCellSet := by
  refine ⟨fun ⦃r⦄ hr => hact r hr C₀ hC₀, fun ⦃r⦄ hr ⦃s⦄ hs he => ?_, fun ⦃C⦄ hC => ?_⟩
  · exact (hsimple C₀ hC₀ _ (hact r hr C₀ hC₀)).unique ⟨hr, rfl⟩ ⟨hs, he.symm⟩
  · exact (hsimple C₀ hC₀ C hC).exists
theorem statement_holds (hA : ReflectionGridArithmetic.Statement) :
    CellsBlocksAndSigns.Statement := fun D g h2 => by
  obtain ⟨hT, hBox⟩ := (hA D).2 g h2
  obtain ⟨hcp, -, h2n, -⟩ := hT
  have hpos : 0 < g.cellsPerTorusSide := by omega
  have hn := (cellsPerTorusSide_mul_cellSide g h2).symm; refine ⟨sameTorusImageCriterion hn hcp, ?_⟩
  rintro _ ⟨k0, rfl⟩; exact blockCellsRepresent hn hpos k0 (hBox k0)
end CellsBlocksAndSigns

namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem coarsen_cellSide (n : ℕ) (u : Fin 4 → ℤ) : (g.coarsen n u).cellSide = (D.L : ℝ) ^ n * g.cellSide := by
  change (D.L : ℝ) ^ (g.q + (n : ℤ)) = (D.L : ℝ) ^ n * (D.L : ℝ) ^ g.q
  rw [zpow_add₀ (zero_lt_one.trans D.one_lt_factor).ne', zpow_natCast, mul_comm]
theorem coarsen_isCoarsening (n : ℕ) (u : Fin 4 → ℤ) : (g.coarsen n u).IsCoarsening g := by
  refine ⟨⟨n, g.coarsen_cellSide n u⟩, ?_⟩; rintro _ ⟨⟨μ, k⟩, rfl⟩
  refine ⟨⟨μ, u μ + k * (D.L : ℤ) ^ n⟩, ?_⟩
  ext x; simp only [wall, mem_ofPred_eq, coarsen_cellSide]
  change _ ↔ x μ = g.origin μ + g.cellSide * u μ + k * ((D.L : ℝ) ^ n * g.cellSide); push_cast
  constructor <;> intro hx <;> rw [hx] <;> ring
def torusCellsWithin (Q : Set D.Torus) : Set (Set D.Torus) := {C | C ∈ g.torusCellSet ∧ C ⊆ Q}
/-- Only cells in the image of the injection carry an observable. -/
def DistinctCellBound : Prop := ∀ {ι : Type} [Finite ι] (e : ι → g.torusCellSet), Function.Injective e →
    ∀ F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ, (∀ i, F i ∈ g.torusCellObservables (e i).1) →
        ‖D.periodicExpectation fun U => ∏ᶠ i, F i U‖ ≤ ∏ᶠ i, g.torusChessboardNorm (F i)
end ReflectionGrid
def ChessboardBoundOnReflectionGrids.Statement : Prop :=
  ∀ (D : ChessboardSetup) (g : ReflectionGrid D), 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m →
    g.DistinctCellBound ∧
    ∀ g' : ReflectionGrid D, g'.IsCoarsening g → 2 * g'.cellSide ≤ PeriodicLattice.torusSide D.L D.m →
      ∀ Q ∈ g'.torusCellSet, ∀ {ι : Type} [Finite ι] (e : ι → g.torusCellsWithin Q), Function.Injective e →
      ∀ F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ, (∀ i, F i ∈ g.torusCellObservables (e i).1) →
          g'.cellChessboardSeminorm Q (fun U => ∏ᶠ i, F i U) ≤ ∏ᶠ i, g.cellChessboardSeminorm (e i).1 (F i)

def ReflectionGrid.CellSeminormRules {D : ChessboardSetup} (g : ReflectionGrid D) (C : Set D.Torus) : Prop :=
  (∀ F ∈ g.torusCellObservables C, (∀ c : ℝ, 0 ≤ c → (∀ U ∈ D.compactFields, ‖F U‖ ≤ c) → g.torusChessboardNorm F ≤ c) ∧
    MirrorGridsAllSides.conjFun F ∈ g.torusCellObservables C ∧
    g.torusChessboardNorm (MirrorGridsAllSides.conjFun F) = g.torusChessboardNorm F) ∧
  (fun _ => 1) ∈ g.torusCellObservables C ∧ g.torusChessboardNorm (fun _ => 1) = 1 ∧
  ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ),
    (∀ i, F i ∈ g.torusCellObservables C) → g.torusChessboardNorm (fun U => ∑ i, c i * F i U) ≤
      ∑ i, ‖c i‖ * g.torusChessboardNorm (F i)
def TorusChessboardSeminorms.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), 2 *
    g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → ∀ C ∈ g.torusCellSet, (∀ F ∈ g.torusCellObservables C, ∀ r ∈
    g.inducedTorusMaps, g.torusTransportTo C (r '' C) F ∈ g.torusCellObservables (r '' C)) ∧ g.CellSeminormRules C

def ChessboardSetup.AgreeOnCompactFields (D : ChessboardSetup) (F F' : (D.PeriodicLink → Matrices.ComplexMatrix2) →
    ℂ) : Prop := ∀ U ∈ PeriodicLattice.compactGaugeFields D.L D.m ((D.K : ℕ) : ℤ), F U = F' U
/-- A cell family may be indexed by the cells, by the reflections,
or by the pairs of a coarse reflection and a fine cell. -/
def ReflectionGrid.IndexedBound {D : ChessboardSetup} (g : ReflectionGrid D) : Prop :=
  ∀ {ι : Type} (e : ι ≃ g.torusCellSet) (F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ), (∀ i, F i ∈
    g.torusCellObservables (e i).1) → ‖D.periodicExpectation fun U => ∏ᶠ i, F i U‖ ≤ ∏ᶠ i, g.torusChessboardNorm (F i)
namespace TorusReduction
open MeasureTheory
theorem ae_mem_compactFields (D : ChessboardSetup) (hWilson : PeriodicLattice.WilsonWeightGaugeInvariance.statement) :
    ∀ᵐ U ∂(PeriodicLattice.wilsonGibbsMeasure D.L D.m D.K D.β),
      U ∈ PeriodicLattice.compactGaugeFields D.L D.m ((D.K : ℕ) : ℤ) := by
  have hL : 1 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  exact mem_ae_iff.mpr (hWilson D.L D.m D.K D.β hL D.m.pos D.K.pos).supported
theorem periodicExpectation_congr (D : ChessboardSetup) (hWilson : PeriodicLattice.WilsonWeightGaugeInvariance.statement)
    {F F' : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ} (h : D.AgreeOnCompactFields F F') :
    D.periodicExpectation F = D.periodicExpectation F' :=
  integral_congr_ae ((ae_mem_compactFields D hWilson).mono fun U hU => h U hU)
structure Facts {D : ChessboardSetup} (g : ReflectionGrid D) : Prop where
  lifted : ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S,
    D.liftedObservable F ∈ g.torusCellObservables (D.proj '' S)
  lifted_surj : ∀ S ∈ g.cellSet, ∀ F' ∈ g.torusCellObservables (D.proj '' S),
    ∃ F ∈ ReflectionGrid.cellObservables (D := D) S, D.AgreeOnCompactFields (D.liftedObservable F) F'
  transports : ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S,
    D.AgreeOnCompactFields (D.liftedObservable (g.transportTo S S' F))
      (g.torusTransportTo (D.proj '' S) (D.proj '' S') (D.liftedObservable F))
  normalizedCopies : ∀ v : EvenIndexVector, (∀ μ, (v.coord μ : ℝ) = g.cellsAcross) →
    ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S,
      D.periodicExpectation (g.torusProduct (D.liftedObservable F)) =
        (⟨D, g⟩ : CoupledGrid).chessboardPartitionOn v S F /
          (((⟨D, g⟩ : CoupledGrid).periodSubgroupOf v).partitionFunction : ℂ)
  products : ∀ B ∈ g.blocks, ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S,
    D.AgreeOnCompactFields (D.liftedObservable (g.productOfTransports S B F)) (g.torusProduct (D.liftedObservable F))
  positivity : ∀ C ∈ g.torusCellSet, ∀ F ∈ g.torusCellObservables C,
    (D.periodicExpectation (g.torusProduct F)).im = 0 ∧ 0 ≤ (D.periodicExpectation (g.torusProduct F)).re ∧
      (∀ C' ∈ g.torusCellSet, g.torusChessboardNorm (g.torusTransportTo C C' F) = g.torusChessboardNorm F) ∧
      g.torusChessboardNorm F = g.torusChessboardNorm (fun U => starRingEnd ℂ (F U))
  chessboard : g.IndexedBound
def Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → Facts g
end TorusReduction
end YangMills.Construction.ChessboardTori
end
