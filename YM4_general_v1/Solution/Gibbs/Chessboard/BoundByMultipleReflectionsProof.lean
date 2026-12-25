import Solution.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof  import Solution.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof  import Solution.Gibbs.Fields.HypercubicActions  import Solution.Gibbs.Fields.TransferOperatorWithAnInsertion  set_option autoImplicit false
section  variable [YangMills.GaugeGroups.GaugeGroup]  open Set MeasureTheory  namespace YangMills.Construction.ChessboardTori  open YangMills.Construction.InfiniteLattice (AmbientSpace)  namespace ChessboardEstimateAndSubadditivity  variable {D : ChessboardSetup}
theorem one_mem_cellObservables (S : Set AmbientSpace) : (fun _ => 1) ∈ ReflectionGrid.cellObservables (D := D) S := ⟨⟨measurable_const, 1, by simp⟩, measurable_const⟩
theorem isBoundedObservable_finset_prod {a : ℝ} {ι : Type*} (s : Finset ι) (A : ι → InfiniteLattice.GaugeField a → ℂ) (h : ∀ i ∈ s, InfiniteLattice.IsBoundedObservable (A i)) : InfiniteLattice.IsBoundedObservable fun U => ∏ i ∈ s, A i U := ⟨Finset.measurable_prod _ fun i hi => (h i hi).1, by
  choose! C hC using fun i hi => (h i hi).2
  exact ⟨∏ i ∈ s, C i, fun U => by rw [norm_prod]; exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => hC i hi U⟩⟩
end ChessboardEstimateAndSubadditivity  end YangMills.Construction.ChessboardTori  end  noncomputable section  open Set MeasureTheory  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace ReflectionGrid  variable {D : ChessboardSetup} (g : ReflectionGrid D)
def reflectElem (μ : Fin 4) (k : ℤ) : g.reflectionGroup := ⟨g.reflectPerm μ k, Subgroup.subset_closure ⟨(μ, k), rfl⟩⟩
end ReflectionGrid  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori  open YangMills.Construction.InfiniteLattice (AmbientSpace)  namespace ReflectionGroupCoordinatesProof  open scoped Classical  variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem orientationSign_eq_prod_of_diagonal {r : AmbientSpace → AmbientSpace} (e : Fin 4 → ℤˣ) (v : AmbientSpace) (h : ∀ x μ, r x μ = ((e μ : ℤ) : ℝ) * x μ + v μ) : orientationSign r = ∏ μ, e μ := by set R : AmbientSpace →ₗ[ℝ] AmbientSpace := Matrix.toLin' (Matrix.diagonal fun μ => ((e μ : ℤ) : ℝ)) with hRdef; have hRapply (x : AmbientSpace) (μ) : R x μ = ((e μ : ℤ) : ℝ) * x μ := (by simp [hRdef, Matrix.toLin'_apply, Matrix.mulVec_diagonal]); have hL := (show HasLinearComponent r R from ⟨v, fun x => funext fun μ => by rw [h x μ, Pi.add_apply, hRapply]⟩).linearComponent_eq; unfold orientationSign; rw [(show LinearMap.det (linearComponent r) = (((∏ μ, e μ : ℤˣ) : ℤ) : ℝ) by rw [hL, hRdef, LinearMap.det_toLin', Matrix.det_diagonal]; simp)]; rcases Int.units_eq_one_or (∏ μ, e μ) with h1 | h1 <;> rw [h1] <;> norm_num
noncomputable def diagEntry (r : AmbientSpace → AmbientSpace) (μ : Fin 4) : ℤˣ := if g.ReflectsCoord r μ then -1 else 1
theorem apply_eq_diagonal {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (x : AmbientSpace) (μ : Fin 4) : r x μ = ((diagEntry g r μ : ℤ) : ℝ) * x μ + r 0 μ := by
  have h₀ : (0 : AmbientSpace) μ = 0 := rfl; by_cases hf : g.ReflectsCoord r μ
  · rw [diagEntry, if_pos hf]; obtain ⟨k, hk⟩ := hf; simp only [ReflectionGrid.ActsOnCoord, ReflectionGrid.coordReflect] at hk
    push_cast; linarith [hk x, hk 0]
  · obtain ⟨t, ht⟩ := (hr μ).resolve_right hf; rw [diagEntry, if_neg hf]; simp only [ReflectionGrid.ActsOnCoord, ReflectionGrid.coordShift] at ht
    push_cast; linarith [ht x, ht 0]
end ReflectionGroupCoordinatesProof  namespace ReflectionGroupAndTransport  variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem reflect_apply_self (μ : Fin 4) (k : ℤ) (x : AmbientSpace) : g.reflect μ k x μ = 2 * (g.origin μ + k * g.cellSide) - x μ := by simp [ReflectionGrid.reflect, coordVec]; ring
theorem reflect_apply_of_ne {μ ν : Fin 4} (h : ν ≠ μ) (k : ℤ) (x : AmbientSpace) : g.reflect μ k x ν = x ν := by simp [ReflectionGrid.reflect, coordVec, Pi.single_eq_of_ne h]
variable {g}
theorem orientationSign_reflect (_hG : g.ReflectionGroupCoordForm) (μ : Fin 4) (k : ℤ) : orientationSign (g.reflect μ k) = -1 := by
  let e (ν : Fin 4) : ℤˣ := if ν = μ then -1 else 1; have hs : ∏ ν, e ν = -1 := (by simp [e, Finset.prod_ite_eq']); refine (ReflectionGroupCoordinatesProof.orientationSign_eq_prod_of_diagonal (r := g.reflect μ k) e (g.reflect μ k 0) (@fun x ν => ?_)).trans hs
  open Classical in refine if h : ν = μ then ?_ else (by simp [reflect_apply_of_ne g h, e, h])
  · subst ν; simp only [reflect_apply_self, Pi.zero_apply, e, if_pos rfl]
    push_cast; ring
theorem mover_eq (hG : g.ReflectionGroupCoordForm) {S S' : Set AmbientSpace} (hS : S ∈ g.cellSet) (hS' : S' ∈ g.cellSet) (r : g.reflectionGroup) (h : (r.1 : AmbientSpace → AmbientSpace) '' S = S') : g.mover S S' = r := by exact (hG.unique_map S hS S' hS').unique (show ((g.mover S S').1 : AmbientSpace → AmbientSpace) '' S = S' from Classical.epsilon_spec (p := fun r : g.reflectionGroup => (r.1 : AmbientSpace → AmbientSpace) '' S = S') ⟨r, h⟩) h
end ReflectionGroupAndTransport  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace PeriodSubgroup  variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def quotientMap (r : D.LatticeSym) : P.TorusSpace → P.TorusSpace := haveI : Nonempty (P.TorusSpace → P.TorusSpace) := ⟨id⟩
  Classical.epsilon (P.InducesMap r)
end PeriodSubgroup
def QuotientMapsStatement : Prop := ∀ (D : ChessboardSetup) (P : PeriodSubgroup D) (g : ReflectionGrid D) (μ : Fin 4) (k : ℤ), let r := g.toLatticeSym (g.reflectElem μ k)
    P.InducesMap r (P.quotientMap r)
namespace BoxTorusQuotient  variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def pointHom : InfiniteLattice.LatticePoint D.mesh →+ P.GridPoint where
  toFun := P.projPoint
  map_zero' := Subtype.ext P.proj.map_zero
  map_add' x y := Subtype.ext (P.proj.map_add x y)
theorem pointHom_axisStep (μ : Fin 4) : pointHom P (InfiniteLattice.axisStep D.mesh μ) = BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) P.sideLengths μ := by apply Subtype.ext; change BoxTorus.projection P.sideLengths (Pi.single μ D.mesh) = BoxTorus.projection P.sideLengths (D.mesh • BoxTorus.basisVector μ); rw [BoxTorus.basisVector, ← Pi.single_smul', smul_eq_mul, mul_one]
theorem pointHom_surjective : Function.Surjective (pointHom P) := by rintro ⟨x, n, rfl⟩; exact ⟨D.gridVector n, Subtype.ext rfl⟩
theorem pointHom_ker : (pointHom P).ker = D.periodSubgroupOfGrid P.mult := by ext x; rw [AddMonoidHom.mem_ker, Subtype.ext_iff]; exact show BoxTorus.projection P.sideLengths (x : AmbientSpace) = 0 ↔ (x : AmbientSpace) ∈ BoxTorus.periods P.sideLengths by rw [← BoxTorus.projection_ker, AddMonoidHom.mem_ker]
theorem not_isForward_flip {c : P.DirectedEdge} (h : c.IsForward) : ¬ c.flip.IsForward := by
  rintro ⟨ν', h'⟩; obtain ⟨ν, h⟩ := h; have he : P.proj ((-1 * D.mesh) • BoxTorus.basisVector ν) = P.proj ((1 * D.mesh) • BoxTorus.basisVector ν') := add_left_cancel (h.symm.2.symm.trans h'.2); let j : ℤ := if ν = ν' then 1 else 0; have ha : ((↑(-1 : ℤ) * D.mesh : ℝ) : AddCircle (P.sideLengths ν)) = ((↑j * D.mesh : ℝ) : AddCircle (P.sideLengths ν)) := by have hν := congrFun he ν; change (((-1 * D.mesh) * BoxTorus.basisVector ν ν : ℝ) : AddCircle (P.sideLengths ν)) = (((1 * D.mesh) * BoxTorus.basisVector ν' ν : ℝ) : AddCircle (P.sideLengths ν)) at hν; by_cases e : ν = ν' <;> simpa [j, BoxTorus.basisVector, Pi.single_apply, e] using hν
  have hd := Int.modEq_iff_dvd.mp ((TorusMetric.gridCast_eq_iff_modEq D.mesh_pos.ne' (N := P.mult ν) (S := P.sideLengths ν) rfl _ _).mp ha)
  have hb : 0 ≤ j ∧ j ≤ 1 := by unfold j; split <;> omega
  have := Int.le_of_dvd (by omega : 0 < j - -1) hd; have := P.four_le_mult ν; omega
end BoxTorusQuotient  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions  open InfiniteLattice (AmbientSpace)
theorem signedConj_signedConj (s t : ℤˣ) (z : ℂ) : Conventions.signedConj s (Conventions.signedConj t z) = Conventions.signedConj (s * t) z := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [Conventions.signedConj, show (-1 : ℤˣ) ≠ 1 by decide]
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem cell_eq_pi (k : Fin 4 → ℤ) : g.cell k = Set.pi univ fun μ => Icc (g.origin μ + g.cellSide * k μ) (g.origin μ + g.cellSide * k μ + g.cellSide) := by ext y; simp only [ReflectionGrid.cell, mem_ofPred_eq, mem_Icc, mem_pi, mem_univ, true_implies]; exact forall_congr' fun μ => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem mem_interior_cell_iff (k : Fin 4 → ℤ) (x : AmbientSpace) : x ∈ interior (g.cell k) ↔ ∀ μ, x μ - (g.origin μ + g.cellSide * k μ) ∈ Ioo 0 g.cellSide := by rw [cell_eq_pi, interior_pi_set finite_univ]; simp only [interior_Icc, mem_pi, mem_univ, true_implies, mem_Ioo]; exact forall_congr' fun μ => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem mem_interior_cell_floor {x : AmbientSpace} (hx : x ∉ g.walls) : x ∈ interior (g.cell fun i => ⌊(x i - g.origin i) / g.cellSide⌋) := by have hs := g.cellSide_pos; rw [mem_interior_cell_iff]; intro i; have hlo := Int.floor_le ((x i - g.origin i) / g.cellSide); have hhi := Int.lt_floor_add_one ((x i - g.origin i) / g.cellSide); rw [le_div_iff₀ hs] at hlo; rw [div_lt_iff₀ hs] at hhi; exact ⟨lt_of_le_of_ne (by linarith) fun h0 => hx (by exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⌊(x i - g.origin i) / g.cellSide⌋, by change x i = g.origin i + (⌊(x i - g.origin i) / g.cellSide⌋ : ℝ) * g.cellSide; linarith⟩⟩), (by linarith)⟩
end YangMills.Construction.ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions  end  section  open Set  noncomputable section  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace CellsBlocksAndSigns
abbrev torusLength (D : ChessboardSetup) : ℝ := PeriodicLattice.torusSide D.L D.m
theorem int_eq_of_scaled_bounds {s : ℝ} (hs : 0 < s) {a b : ℤ} (h1 : s * b < s * a + s) (h2 : s * a < s * b + s) : a = b := by rw [← mul_add_one, mul_lt_mul_iff_right₀ hs] at h1 h2; have hb : b < a + 1 := (by exact_mod_cast h1); have ha : a < b + 1 := (by exact_mod_cast h2); omega
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem q_le_m (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : g.q ≤ ((D.m : ℕ) : ℤ) := by exact (zpow_le_zpow_iff_right₀ D.one_lt_factor).mp (by rw [zpow_natCast]; exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2))
theorem cellsPerTorusSide_mul_cellSide (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : (g.cellsPerTorusSide : ℝ) * g.cellSide = PeriodicLattice.torusSide D.L D.m := by unfold ReflectionGrid.cellsPerTorusSide ReflectionGrid.cellSide PeriodicLattice.torusSide; push_cast; rw [mul_assoc, ← zpow_natCast (D.L : ℝ) (((D.m : ℕ) : ℤ) - g.q).toNat, Int.toNat_of_nonneg (sub_nonneg.mpr (q_le_m g h)), ← zpow_add₀ (zero_lt_one.trans D.one_lt_factor).ne', sub_add_cancel, zpow_natCast]
theorem mem_cell_iff {k : Fin 4 → ℤ} {x : AmbientSpace} : x ∈ g.cell k ↔ ∀ μ, g.origin μ + g.cellSide * k μ ≤ x μ ∧ x μ ≤ g.origin μ + g.cellSide * k μ + g.cellSide := by simp only [ReflectionGrid.cell, Set.mem_ofPred_eq, mem_Icc, sub_nonneg, sub_le_iff_le_add']
def cellCentre (k : Fin 4 → ℤ) : AmbientSpace := fun μ => g.origin μ + g.cellSide * k μ + g.cellSide / 2
def transportMap (k k' : Fin 4 → ℤ) (x : AmbientSpace) : AmbientSpace := fun μ => if Even (k' μ - k μ) then x μ + ((k' μ - k μ : ℤ) : ℝ) * g.cellSide
  else 2 * g.origin μ + ((k μ + k' μ + 1 : ℤ) : ℝ) * g.cellSide - x μ
theorem transportMap_apply (k k' : Fin 4 → ℤ) (x : AmbientSpace) (μ : Fin 4) : transportMap g k k' x μ = if Even (k' μ - k μ) then x μ + ((k' μ - k μ : ℤ) : ℝ) * g.cellSide
      else 2 * g.origin μ + ((k μ + k' μ + 1 : ℤ) : ℝ) * g.cellSide - x μ := rfl
theorem transportMap_isProductOfCoordMaps (k k' : Fin 4 → ℤ) : g.IsProductOfCoordMaps (transportMap g k k') := fun μ => by
  by_cases h : Even (k' μ - k μ)
  · obtain ⟨t, ht⟩ := h; refine Or.inl ⟨t, fun x => ?_⟩; rw [transportMap_apply, if_pos (show Even (k' μ - k μ) from ⟨t, ht⟩), ht, ReflectionGrid.coordShift]
    push_cast; ring
  · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp h; refine Or.inr ⟨k μ + t + 1, fun x => ?_⟩; rw [transportMap_apply, if_neg h, (show k μ + k' μ + 1 = 2 * (k μ + t + 1) by omega), ReflectionGrid.coordReflect]; push_cast; ring
theorem image_cell_eq {r : Equiv.Perm AmbientSpace} {k k' : Fin 4 → ℤ} (h : ∀ x, x ∈ g.cell k ↔ r x ∈ g.cell k') : r '' g.cell k = g.cell k' := by ext z; exact ⟨by rintro ⟨x, hx, rfl⟩; exact (h x).1 hx, fun hz => ⟨(r⁻¹ : Equiv.Perm AmbientSpace) z, (h _).2 (by simpa using hz), by simp⟩⟩
theorem image_transportMap {k k' : Fin 4 → ℤ} {s : Equiv.Perm AmbientSpace} (hf : (s : AmbientSpace → AmbientSpace) = transportMap g k k') : s '' g.cell k = g.cell k' := image_cell_eq g fun x => by rw [mem_cell_iff, mem_cell_iff, hf]; refine forall_congr' fun μ => ?_; rw [transportMap_apply]; split_ifs <;> push_cast <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
theorem exists_mem_reflectionGroup_transport (cf : g.ReflectionGroupCoordForm) (k k' : Fin 4 → ℤ) : ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = transportMap g k k' ∧ s '' g.cell k = g.cell k' := by obtain ⟨s, hs, hf⟩ := cf.realize _ (transportMap_isProductOfCoordMaps g k k'); exact ⟨s, hs, hf, image_transportMap g hf⟩
theorem coe_eq_transportMap (cf : g.ReflectionGroupCoordForm) {k k' : Fin 4 → ℤ} {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup) (h : r '' g.cell k = g.cell k') : (r : AmbientSpace → AmbientSpace) = transportMap g k k' := by obtain ⟨s, hs, hf, him⟩ := exists_mem_reflectionGroup_transport g cf k k'; have e := (cf.unique_map _ ⟨k, rfl⟩ _ ⟨k', rfl⟩).unique (y₁ := ⟨r, hr⟩) (y₂ := ⟨s, hs⟩) h him; have hrs : r = s := congrArg Subtype.val e; rwa [hrs]
def shiftIndex (n : ℤ) (k j : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => k μ + n * j μ
variable {g} {n : ℤ}
theorem image_translate_cell (hn : torusLength D = n * g.cellSide) (k j : Fin 4 → ℤ) : translate (TestFunctions.latticeTranslate (torusLength D) j) '' g.cell k = g.cell (shiftIndex n k j) := by
  let e := Homeomorph.addRight (TestFunctions.latticeTranslate (torusLength D) j)
  change e '' g.cell k = g.cell (shiftIndex n k j); rw [← (show e ⁻¹' g.cell (shiftIndex n k j) = g.cell k by
    ext x; change x + TestFunctions.latticeTranslate (torusLength D) j ∈ g.cell (shiftIndex n k j) ↔ _; rw [CellsBlocksAndSigns.mem_cell_iff, CellsBlocksAndSigns.mem_cell_iff]; refine forall_congr' fun μ => ?_; simp only [Pi.add_apply, TestFunctions.latticeTranslate, shiftIndex, hn]; push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith), Set.image_preimage_eq _ e.surjective]
theorem image_proj_translate (j : Fin 4 → ℤ) (A : Set AmbientSpace) : D.proj '' (translate (TestFunctions.latticeTranslate (torusLength D) j) '' A) = D.proj '' A := by rw [← image_comp]; exact image_congr fun x _ => TestFunctions.torusProj_add_latticeTranslate _ _ _
/-- A projected interior point determines the full cell modulo periods. -/ theorem shift_of_mem_image (hn : torusLength D = n * g.cellSide) {k k' : Fin 4 → ℤ} {x : AmbientSpace} (hx : ∀ μ, g.origin μ + g.cellSide * k μ < x μ ∧ x μ < g.origin μ + g.cellSide * k μ + g.cellSide) (hu : D.proj x ∈ D.proj '' g.cell k') : ∃ j, k' = shiftIndex n k j := by
  obtain ⟨y, hy, hyu⟩ := hu; obtain ⟨j, hj⟩ := TestFunctions.exists_latticeTranslate_of_torusProj_eq hyu; refine ⟨j, ?_⟩; subst hj; rw [mem_cell_iff] at hy; funext μ; obtain ⟨h1, h2⟩ := hy μ; obtain ⟨l, u⟩ := hx μ; simp only [Pi.add_apply, TestFunctions.latticeTranslate, hn] at h1 h2
  refine (int_eq_of_scaled_bounds g.cellSide_pos ?_ ?_).symm <;>
    simp only [shiftIndex] <;> push_cast <;> linarith
theorem proj_image_cell_eq_iff (hn : torusLength D = n * g.cellSide) {k k' : Fin 4 → ℤ} : D.proj '' g.cell k = D.proj '' g.cell k' ↔ ∃ j, k' = shiftIndex n k j := by
  refine ⟨fun h => ?_, ?_⟩
  · have hmid (μ) : g.origin μ + g.cellSide * k μ < cellCentre g k μ ∧ cellCentre g k μ < g.origin μ + g.cellSide * k μ + g.cellSide := by
      simp only [cellCentre]
      constructor <;> linarith [g.cellSide_pos]
    apply shift_of_mem_image hn hmid; rw [← h]; exact mem_image_of_mem _ ((mem_cell_iff g).mpr fun μ => ⟨(hmid μ).1.le, (hmid μ).2.le⟩)
  · rintro ⟨j, rfl⟩; rw [← image_translate_cell hn, image_proj_translate]
theorem exists_translate_mem (cf : g.ReflectionGroupCoordForm) (hn : torusLength D = n * g.cellSide) (hev : Even n) (j : Fin 4 → ℤ) : ∃ t ∈ g.reflectionGroup, (t : AmbientSpace → AmbientSpace) = translate (TestFunctions.latticeTranslate (torusLength D) j) ∧ orientationSign t = 1 := by obtain ⟨h, hh⟩ := hev; obtain ⟨t, ht, e, s⟩ := cf.translate_mem fun μ => h * j μ; refine ⟨t, ht, ?_, s⟩; rw [e]; congr 1; funext μ; simp only [TestFunctions.latticeTranslate, hn, hh]; push_cast; ring
end CellsBlocksAndSigns  namespace ReflectionGrid  variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem coarsen_cellSide (n : ℕ) (u : Fin 4 → ℤ) : (g.coarsen n u).cellSide = (D.L : ℝ) ^ n * g.cellSide := show (D.L : ℝ) ^ (g.q + (n : ℤ)) = (D.L : ℝ) ^ n * (D.L : ℝ) ^ g.q by rw [zpow_add₀ (zero_lt_one.trans D.one_lt_factor).ne', zpow_natCast, mul_comm]
theorem coarsen_isCoarsening (n : ℕ) (u : Fin 4 → ℤ) : (g.coarsen n u).IsCoarsening g := by refine ⟨⟨n, g.coarsen_cellSide n u⟩, ?_⟩; rintro _ ⟨⟨μ, k⟩, rfl⟩; refine ⟨⟨μ, u μ + k * (D.L : ℤ) ^ n⟩, ?_⟩; ext x; simp only [wall, mem_ofPred_eq, coarsen_cellSide]; change _ ↔ x μ = g.origin μ + g.cellSide * u μ + k * ((D.L : ℝ) ^ n * g.cellSide); push_cast; constructor <;> intro hx <;> rw [hx] <;> ring
end ReflectionGrid  namespace TorusReduction  open MeasureTheory  end TorusReduction  end YangMills.Construction.ChessboardTori  end  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace ReflectionGroupCoordinatesProof  variable {D : ChessboardSetup} (g : ReflectionGrid D)
alias reflect_apply_self := _root_.YangMills.Construction.ChessboardTori.ReflectionGroupAndTransport.reflect_apply_self
alias reflect_apply_of_ne := _root_.YangMills.Construction.ChessboardTori.ReflectionGroupAndTransport.reflect_apply_of_ne
private theorem reflectPerm_coord (μ : Fin 4) (k : ℤ) : g.ActsOnCoord (g.reflectPerm μ k) μ (g.coordReflect k) := fun x => by show g.reflect μ k x μ - _ = _; rw [reflect_apply_self, ReflectionGrid.coordReflect]; ring
theorem isProductOfCoordMaps_of_mem {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup) : g.IsProductOfCoordMaps r := by
  -- Each generator is an involution. Left multiplication therefore only
  -- changes the chosen coordinate, whether the generator is inverted or not.
  have step (μ : Fin 4) (k : ℤ) (s : Equiv.Perm AmbientSpace) (hs : g.IsProductOfCoordMaps s) : g.IsProductOfCoordMaps (g.reflectPerm μ k * s : Equiv.Perm AmbientSpace) := fun ν => by
    by_cases h : ν = μ
    · subst ν; rcases hs μ with ⟨t, ht⟩ | ⟨t, ht⟩ <;> [right; left] <;>
        refine ⟨k - t, fun x => (reflectPerm_coord g μ k (s x)).trans ?_⟩ <;>
        rw [ht x] <;> simp only [ReflectionGrid.coordReflect, Int.cast_sub, ReflectionGrid.coordShift] <;> ring
    · have hn (x) : (g.reflectPerm μ k * s) x ν = s x ν := reflect_apply_of_ne g h k (s x)
      simpa only [ReflectionGrid.ReflectsCoord, ReflectionGrid.ActsOnCoord, hn] using hs ν
  exact Subgroup.closure_induction_left (p := fun (r : Equiv.Perm AmbientSpace) _ => g.IsProductOfCoordMaps r) (fun _ => Or.inl ⟨0, fun x => by simp [ReflectionGrid.coordShift]⟩) (by rintro _ ⟨⟨μ, k⟩, rfl⟩ s _ hs; exact step μ k s hs) (by rintro _ ⟨⟨μ, k⟩, rfl⟩ s _ hs; exact step μ k s hs) hr
theorem reflectPerm_mem (μ : Fin 4) (k : ℤ) : g.reflectPerm μ k ∈ g.reflectionGroup := Subgroup.subset_closure ⟨(μ, k), rfl⟩
theorem exists_mem_actsOnCoord_single {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (μ : Fin 4) : ∃ a ∈ g.reflectionGroup, ∃ f : ℝ → ℝ, g.ActsOnCoord a μ f ∧ g.ActsOnCoord r μ f ∧ ∀ ν, ν ≠ μ → ∀ x, a x ν = x ν := by
  rcases hr μ with ⟨t, ht⟩ | ⟨k, hk⟩
  · refine ⟨g.reflectPerm μ t * g.reflectPerm μ 0, g.reflectionGroup.mul_mem (reflectPerm_mem g μ t) (reflectPerm_mem g μ 0), g.coordShift t, fun x => ?_, ht, fun ν h x => ?_⟩
    · exact (reflectPerm_coord g μ t (g.reflectPerm μ 0 x)).trans (by rw [reflectPerm_coord g μ 0 x]; simp only [ReflectionGrid.coordReflect, ReflectionGrid.coordShift, Int.cast_zero]; ring)
    · exact (reflect_apply_of_ne g h t _).trans (reflect_apply_of_ne g h 0 x)
  · exact ⟨g.reflectPerm μ k, reflectPerm_mem g μ k, g.coordReflect k, reflectPerm_coord g μ k, hk, fun ν h => reflect_apply_of_ne g h k⟩
theorem exists_mem_agree_on {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (A : Finset (Fin 4)) : ∃ s ∈ g.reflectionGroup, (∀ μ ∈ A, ∀ x, s x μ = r x μ) ∧ ∀ μ, μ ∉ A → ∀ x, s x μ = x μ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, g.reflectionGroup.one_mem, by simp, by simp⟩
  | insert μ A hμ ih =>
    obtain ⟨⟨s, hs, hA, hB⟩, ⟨a, ha, f, haf, hrf, hother⟩⟩ := ih, exists_mem_actsOnCoord_single g hr μ; refine ⟨a * s, g.reflectionGroup.mul_mem ha hs, fun ν hν x => ?_, fun ν hν x => ?_⟩
    · rw [Equiv.Perm.mul_apply]; by_cases h : ν = μ
      · subst ν; exact sub_left_inj.mp ((haf (s x)).trans (by rw [hB μ hμ x]; exact (hrf x).symm))
      · exact (hother ν h _).trans (hA ν (Finset.mem_of_mem_insert_of_ne hν h) x)
    · rw [Equiv.Perm.mul_apply, hother ν (fun h => hν (h ▸ Finset.mem_insert_self _ _))]; exact hB ν (fun h => hν (Finset.mem_insert_of_mem h)) x
theorem exists_mem_eq_of_isProductOfCoordMaps {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) : ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = r := by obtain ⟨s, hs, hA, -⟩ := exists_mem_agree_on g hr Finset.univ; exact ⟨s, hs, funext fun x => funext fun μ => hA μ (Finset.mem_univ μ) x⟩
theorem orientationSign_comp {r s : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (hs : g.IsProductOfCoordMaps s) : orientationSign (r ∘ s) = orientationSign r * orientationSign s := by have hv := apply_eq_diagonal g hr; have hw := apply_eq_diagonal g hs; rw [orientationSign_eq_prod_of_diagonal (diagEntry g r) (r 0) hv, orientationSign_eq_prod_of_diagonal (diagEntry g s) (s 0) hw, orientationSign_eq_prod_of_diagonal (fun μ => diagEntry g r μ * diagEntry g s μ) (fun μ => ((diagEntry g r μ : ℤ) : ℝ) * s 0 μ + r 0 μ) (fun x μ => ?_), Finset.prod_mul_distrib]; simp only [Function.comp, hv (s x) μ, hw x μ, Units.val_mul, Int.cast_mul]; ring
theorem exists_cell_image_index {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (k : Fin 4 → ℤ) : ∃ k' : Fin 4 → ℤ, (∀ x, x ∈ g.cell k ↔ r x ∈ g.cell k') ∧ ∀ μ, k' μ = k μ → ∀ x, r x μ = x μ := by
  have h (μ) : ∃ j : ℤ, (∀ x, (x μ - g.origin μ) - g.cellSide * k μ ∈ Icc 0 g.cellSide ↔ (r x μ - g.origin μ) - g.cellSide * j ∈ Icc 0 g.cellSide) ∧ (j = k μ → ∀ x, r x μ = x μ) := by
    rcases hr μ with ⟨t, ht⟩ | ⟨m, hm⟩
    · refine ⟨k μ + 2 * t, fun x => ?_, fun hj x => ?_⟩
      · rw [ht x]; simp only [ReflectionGrid.coordShift]
        push_cast; ring_nf
      · simpa [ReflectionGrid.coordShift, show t = 0 by omega] using ht x
    · refine ⟨2 * m - 1 - k μ, fun x => ?_, fun hj => by omega⟩; rw [hm x]; simp only [ReflectionGrid.coordReflect, mem_Icc]
      push_cast; ring_nf
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  choose k' hk' hid using h; exact ⟨k', fun x => (by simp only [ReflectionGrid.cell, mem_ofPred_eq, ← sub_sub]; exact forall_congr' fun μ => hk' μ x), hid⟩
theorem existsUnique_image_cell (k k' : Fin 4 → ℤ) : ∃! r : g.reflectionGroup, r.1 '' g.cell k = g.cell k' := by obtain ⟨s, hs, hf⟩ := exists_mem_eq_of_isProductOfCoordMaps g (CellsBlocksAndSigns.transportMap_isProductOfCoordMaps g k k'); let r : g.reflectionGroup := ⟨s, hs⟩; have hr : r.1 '' g.cell k = g.cell k' := CellsBlocksAndSigns.image_transportMap g hf; refine ⟨r, hr, fun s hs => ?_⟩; have h : (r.1⁻¹ * s.1) '' g.cell k = g.cell k := (by rw [Equiv.Perm.coe_mul, image_comp, hs, ← hr, ← image_comp]; simp); obtain ⟨j, hj, hid⟩ := exists_cell_image_index g (isProductOfCoordMaps_of_mem g (g.reflectionGroup.mul_mem (g.reflectionGroup.inv_mem r.2) s.2)) k; have hjk := g.cell_injective ((CellsBlocksAndSigns.image_cell_eq g (r := r.1⁻¹ * s.1) hj).symm.trans h); exact Subtype.ext (inv_mul_eq_one.mp (show r.1⁻¹ * s.1 = 1 from Equiv.ext fun x => funext fun μ => hid μ (congrFun hjk μ) x)).symm
theorem statement_holds : ReflectionGroupCoordinates.Statement := fun D g => by
  refine ⟨fun r hr => isProductOfCoordMaps_of_mem g hr, fun r hr => exists_mem_eq_of_isProductOfCoordMaps g hr, fun r hr s hs => (orientationSign_comp g (isProductOfCoordMaps_of_mem g hr) (isProductOfCoordMaps_of_mem g hs)), (by rintro r hr _ ⟨k, rfl⟩; obtain ⟨k', hk', -⟩ := exists_cell_image_index g (isProductOfCoordMaps_of_mem g hr) k; exact ⟨k', (CellsBlocksAndSigns.image_cell_eq g hk').symm⟩), (by rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact existsUnique_image_cell g k k'), fun t => ?_⟩
  · obtain ⟨s, hs, hst⟩ := exists_mem_eq_of_isProductOfCoordMaps g (show g.IsProductOfCoordMaps (translate fun μ => 2 * g.cellSide * t μ) from fun μ => Or.inl ⟨t μ, fun x => by
        simp only [translate, Pi.add_apply, ReflectionGrid.coordShift]
        ring⟩); refine ⟨s, hs, hst, ?_⟩
    rw [hst, orientationSign_eq_prod_of_diagonal (fun _ => 1) (fun μ => 2 * g.cellSide * t μ) (fun x μ => ?_)]
    · { simp }; · { simp [translate] }
end ReflectionGroupCoordinatesProof
open ReflectionGroupCoordinatesProof CellsBlocksAndSigns in
theorem CellsBlocksAndSigns.orientationSign_eq_negOnePow {D : ChessboardSetup} (g : ReflectionGrid D) (cf : g.ReflectionGroupCoordForm) {k k' : Fin 4 → ℤ} {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup) (h : r '' g.cell k = g.cell k') : orientationSign r = (∑ μ, (k' μ - k μ)).negOnePow := by
  rw [coe_eq_transportMap g cf hr h]; refine (orientationSign_eq_prod_of_diagonal (r := transportMap g k k') (fun μ => (k' μ - k μ).negOnePow) (transportMap g k k' 0) ?_).trans ?_
  · intro x μ; by_cases he : Even (k' μ - k μ)
    · { simp [transportMap, he, Int.negOnePow_even _ he] }; · { simp only [transportMap, if_neg he, Pi.zero_apply, Int.negOnePow_odd _ (Int.not_even_iff_odd.mp he)]; push_cast; ring }
  · simp only [Fin.prod_univ_four, Fin.sum_univ_four, Int.negOnePow_add]
end YangMills.Construction.ChessboardTori  end  namespace YangMills.Construction.MirrorGridsAllSides  open ChessboardTori (ReflectionGrid)
def AllGridsFiniteCellsInCoarserCell : Prop := ∀ (D : GridSetup) (g : ReflectionGrid D) {ι : Type} [Fintype ι] (idx : ι → Fin 4 → ℤ), ∃ g' : ReflectionGrid D, g'.IsCoarsening g ∧ ∃ S' ∈ g'.cellSet, ∀ i, g.cell (idx i) ⊆ S'
open Set  namespace ChessboardAllSides  end ChessboardAllSides  open MeasureTheory
open Filter in
theorem ChessboardDomination.sides_tendsto (D : GridSetup) : Tendsto (fun j : ℕ+ => PeriodicLattice.torusSide D.L j) atTop atTop := ((tendsto_pow_atTop_atTop_of_one_lt D.one_lt_factor).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_PNat_val_atTop_atTop
end YangMills.Construction.MirrorGridsAllSides  namespace YangMills.Construction.MirrorGridsAllSides  open ChessboardTori Set
theorem allGridsFiniteCellsInCoarserCell_holds : AllGridsFiniteCellsInCoarserCell := by
  intro D Γ ι _ idx; let M := Finset.univ.sup fun p : ι × Fin 4 => (idx p.1 p.2).natAbs; have hL1 : (1 : ℝ) < D.L := D.one_lt_factor; have hside := Γ.cellSide_pos; obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 * M + 1 : ℕ) : ℝ) hL1; let u : Fin 4 → ℤ := fun _ => -(M : ℤ); let Γ' := Γ.coarsen n u; have hside' : Γ'.cellSide = (D.L : ℝ) ^ n * Γ.cellSide := Γ.coarsen_cellSide n u; refine ⟨Γ', Γ.coarsen_isCoarsening n u, Γ'.cell 0, ⟨0, rfl⟩, ?_⟩
  · intro i x hx μ; have hk : (idx i μ).natAbs ≤ M := Finset.le_sup (f := fun p : ι × Fin 4 => (idx p.1 p.2).natAbs) (Finset.mem_univ (i, μ)); have hxμ := hx μ; have horigin : Γ'.origin μ = Γ.origin μ + Γ.cellSide * u μ := rfl; have hkμ : |idx i μ| ≤ (M : ℤ) := (by rw [Int.abs_eq_natAbs]; exact_mod_cast hk); obtain ⟨hlo, hhi⟩ := (show ((-(M : ℤ) : ℤ) : ℝ) ≤ idx i μ by exact_mod_cast (abs_le.mp hkμ).1), (show (idx i μ : ℝ) ≤ M by exact_mod_cast (abs_le.mp hkμ).2); obtain ⟨hu, ⟨hx0, hx1⟩⟩ := (show ((u μ : ℤ) : ℝ) = -(M : ℝ) by simp [u]), hxμ; rw [horigin, hside']; simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, hu, mem_Icc]; push_cast at hlo hn; constructor
    · { nlinarith }; · { nlinarith [(show (2 * (M : ℝ) + 1) * Γ.cellSide ≤ (D.L : ℝ) ^ n * Γ.cellSide from mul_le_mul_of_nonneg_right hn.le hside.le)] }
end YangMills.Construction.MirrorGridsAllSides  namespace YangMills.Construction  open Set  section  open ChessboardTori (ReflectionGrid)  namespace MirrorGridsAllSides.WallPreserving
-- Cells
variable {D : GridSetup} (g : ReflectionGrid D)
theorem interior_cell (k : Fin 4 → ℤ) : interior (g.cell k) = Set.pi univ fun μ => Ioo (g.origin μ + g.cellSide * k μ) (g.origin μ + g.cellSide * k μ + g.cellSide) := by rw [ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions.cell_eq_pi, interior_pi_set finite_univ]; simp only [interior_Icc]
end MirrorGridsAllSides.WallPreserving  end  namespace MirrorGridsAllSides.TransportLaws
theorem signedConj_starRingEnd (σ : ℤˣ) (z : ℂ) : Conventions.signedConj σ (starRingEnd ℂ z) = starRingEnd ℂ (Conventions.signedConj σ z) := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Conventions.signedConj]
end MirrorGridsAllSides.TransportLaws  end YangMills.Construction  section  open Filter Set MeasureTheory  open scoped Topology ComplexConjugate  namespace YangMills.Construction.MirrorGridsAllSides  open ChessboardTori (ReflectionGrid)  namespace ChessboardDomination  variable {D : GridSetup}
theorem two_mul_cellSide_le_of_coarsening {g g' : ReflectionGrid D} (hco : g'.IsCoarsening g) (h2 : 2 * g'.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m := by obtain ⟨⟨k₀, hk⟩, -⟩ := hco; nlinarith [(one_le_pow₀ D.one_lt_factor.le : (1 : ℝ) ≤ (D.L : ℝ) ^ k₀), g.cellSide_pos]
end ChessboardDomination  end YangMills.Construction.MirrorGridsAllSides  end  section  variable [YangMills.GaugeGroups.GaugeGroup]  noncomputable section  namespace YangMills.Construction  open MeasureTheory ChessboardTori  open InfiniteLattice (AmbientSpace IsBoundedlyLocalizedIn)  namespace ChessboardTori.ReflectionGrid  variable {D : ChessboardSetup} (G : ReflectionGrid D)
/-- A time column uses the same cells, transports and norms as the chessboard estimate. -/ abbrev tileObservables (k : Fin 4 → ℤ) := cellObservables (D := D) (G.cell k)
abbrev reflectedCopy (k k' : Fin 4 → ℤ) := G.transportTo (G.cell k) (G.cell k')
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem edge_multiple : ∃ n : ℕ, 0 < n ∧ G.cellSide = (n : ℝ) * D.mesh := by have h := G.two_le_cellRatio; refine ⟨G.cellRatio.toNat, by omega, ?_⟩; rw [G.cellSide_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ G.cellRatio)]
open Filter  open scoped ComplexConjugate  open InfiniteLattice (AmbientSpace timeAxis halfSpacingTimes timeReflect shift timeStep positiveMultiples)  variable (k : Fin 4 → ℤ)
def baseTime : ℝ := G.origin timeAxis + k timeAxis * G.cellSide
def wallTime (n : ℤ) : ℝ := G.baseTime k + n * G.cellSide
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem wallTime_mem (n : ℤ) : ∃ i : ℤ, G.wallTime k n = D.mesh * ((i : ℝ) + 1 / 2) := by obtain ⟨i, hi⟩ := G.origin_mem timeAxis; obtain ⟨N, -, hN⟩ := G.edge_multiple; change G.origin timeAxis = D.mesh * ((i : ℝ) + 1 / 2) at hi; refine ⟨i + (k timeAxis + n) * N, ?_⟩; rw [wallTime, baseTime, hi, hN]; push_cast; ring
def wallTimeHalf (n : ℤ) : halfSpacingTimes D.mesh := ⟨G.wallTime k n, by
    obtain ⟨i, hi⟩ := G.wallTime_mem k n; refine ⟨2 * i + 1, ?_⟩
    rw [hi]; push_cast
    ring⟩
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem wallTimeHalf_zero : (G.wallTimeHalf k 0 : ℝ) = G.baseTime k := by simp [wallTimeHalf, wallTime]
def stackReflect (n : ℤ) (B : D.GaugeField → ℂ) : D.GaugeField → ℂ := fun U => conj ((timeReflect (G.wallTimeHalf k n)).actOn B U)
def edgeMultiple : positiveMultiples D.mesh := ⟨G.cellSide, G.edge_multiple⟩
def stackShift (i : ℤ) : D.LatticeSym := shift (i • timeStep G.edgeMultiple)
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem stackShift_apply (i : ℤ) (x : AmbientSpace) : (G.stackShift i).toFun x = x + ((i : ℝ) * G.cellSide) • (Pi.single timeAxis 1 : AmbientSpace) := funext fun μ => by
  if h : μ = timeAxis then ?pos else simp [stackShift, shift, timeStep, edgeMultiple, Pi.single_eq_of_ne h]
  · subst h; simp [stackShift, shift, timeStep, edgeMultiple]
theorem stackShift_zero (A : D.GaugeField → ℂ) : (G.stackShift 0).actOn A = A := by simp only [stackShift, zero_smul, InfiniteLattice.shift_actOn_zero]
theorem stackShift_add (i i' : ℤ) (A : D.GaugeField → ℂ) : (G.stackShift (i + i')).actOn A = (G.stackShift i).actOn ((G.stackShift i').actOn A) := by simp only [stackShift, add_zsmul, InfiniteLattice.shift_actOn_add]
def stackIndex (i : ℤ) : Fin 4 → ℤ := k + (i - 1) • Pi.single timeAxis 1
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem stackIndex_one : stackIndex k 1 = k := by simp [stackIndex]
def stackCopy (F : D.GaugeField → ℂ) (i : ℤ) : D.GaugeField → ℂ := G.reflectedCopy k (stackIndex k i) F
def stackProd (F : D.GaugeField → ℂ) (i₁ i₂ : ℤ) : D.GaugeField → ℂ := fun U => ∏ i ∈ Finset.Icc i₁ i₂, G.stackCopy k F i U
theorem stackProd_empty (F : D.GaugeField → ℂ) (i₁ : ℤ) : G.stackProd k F i₁ (i₁ - 1) = 1 := funext fun U => by simp [stackProd]
def stackCorrelation (μ : MeasureTheory.Measure D.GaugeField) (F A : D.GaugeField → ℂ) (n : ℕ) : ℂ := ∫ U, G.stackReflect k 0 A U * G.stackProd k F 1 (2 * n) U * (G.stackShift (2 * n)).actOn A U ∂μ
def stackSlab (i₁ i₂ : ℤ) : Set AmbientSpace := {x | G.wallTime k (i₁ - 1) < x timeAxis ∧ x timeAxis < G.wallTime k i₂}
def StackCopiesMove (F : D.GaugeField → ℂ) : Prop := G.stackCopy k F 1 = F ∧ (∀ n i : ℤ, G.stackReflect k n (G.stackCopy k F i) = G.stackCopy k F (2 * n + 1 - i)) ∧ (∀ m i₁ i₂ : ℤ, i₁ ≤ i₂ + 1 → (G.stackShift (2 * m)).actOn (G.stackProd k F i₁ i₂) = G.stackProd k F (i₁ + 2 * m) (i₂ + 2 * m)) ∧ ∀ i₁ i₂ : ℤ, i₁ ≤ i₂ + 1 → IsBoundedlyLocalizedIn (G.stackSlab k i₁ i₂) (G.stackProd k F i₁ i₂)
end ChessboardTori.ReflectionGrid  end YangMills.Construction  end  end  namespace YangMills.Construction  open InfiniteLattice (timeAxis halfSpacingTimes)  namespace ChessboardTori  namespace GridCell  variable {D : ChessboardSetup} (c : GridCell D)
noncomputable def baseLevel : halfSpacingTimes D.mesh := c.grid.wallTimeHalf c.index 0
theorem baseLevel_coe : (c.baseLevel : ℝ) = c.bottomTime := (c.grid.wallTimeHalf_zero c.index).trans (by
  change c.origin timeAxis + c.index timeAxis * c.side = c.origin timeAxis + c.side * c.index timeAxis + c.side / 2 - c.side / 2
  ring)
