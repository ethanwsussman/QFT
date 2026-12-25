import Solution.Gibbs.Chessboard.BoundByMultipleReflectionsProof  import Solution.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof  set_option autoImplicit false
namespace YangMills.Construction.ChessboardTori  open Set MeasureTheory InfiniteLattice  namespace ChessboardBoundOnReflectionGrids  section
noncomputable abbrev periodOf (D : ChessboardSetup) : ℝ := PeriodicLattice.torusSide D.L D.m
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem mem_interior_cell_iff {k : Fin 4 → ℤ} {x : AmbientSpace} : x ∈ interior (g.cell k) ↔ ∀ μ, g.origin μ + g.cellSide * k μ < x μ ∧ x μ < g.origin μ + g.cellSide * k μ + g.cellSide := by rw [MirrorGridsAllSides.WallPreserving.interior_cell]; simp only [Set.mem_pi, mem_univ, true_imp_iff, mem_Ioo]
end  section  variable {D : ChessboardSetup} {g g' : ReflectionGrid D} (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k')  include hf
theorem wall_levels_of_coarse (μ : Fin 4) (k : ℤ) : ∃ k' : ℤ, g'.origin μ + k * g'.cellSide = g.origin μ + k' * g.cellSide := by
  obtain ⟨μ', k', h⟩ := hf μ k; let a := g'.origin μ + k * g'.cellSide
  have level (x : AmbientSpace) (hx : x μ = a) : x μ' = g.origin μ' + k' * g.cellSide := show x ∈ g.wall μ' k' from h ▸ (show x ∈ g'.wall μ k from hx)
  have haxis : μ' = μ := (by by_contra hne; have hu := level (Function.update (fun _ => a) μ' (a + 1)) (by rw [Function.update_of_ne (Ne.symm hne)]); rw [Function.update_self] at hu; exact (ne_of_gt (lt_add_one a)) (hu.trans (level (fun _ => a) rfl).symm)); subst μ'; exact ⟨k', level (fun _ => a) rfl⟩
theorem reflectPerm_mem_fine (μ : Fin 4) (k : ℤ) : g'.reflectPerm μ k ∈ g.reflectionGroup := by obtain ⟨k', h⟩ := wall_levels_of_coarse hf μ k; exact (show g'.reflectPerm μ k = g.reflectPerm μ k' by ext1 x; change g'.reflect μ k x = g.reflect μ k' x; simp only [ReflectionGrid.reflect]; rw [(show x μ - g'.origin μ - k * g'.cellSide = x μ - g.origin μ - k' * g.cellSide by linarith)]).symm ▸ Subgroup.subset_closure ⟨(μ, k'), rfl⟩
theorem reflectionGroup_le : g'.reflectionGroup ≤ g.reflectionGroup := (Subgroup.closure_le _).mpr (by rintro _ ⟨⟨μ, k⟩, rfl⟩; exact reflectPerm_mem_fine hf μ k)
theorem walls_subset : g'.walls ⊆ g.walls := fun ⦃x⦄ hx => by
  simp only [ReflectionGrid.walls, mem_iUnion] at hx ⊢; obtain ⟨μ, k, hx⟩ := hx
  exact match hf μ k with | ⟨μ', k', h⟩ => ⟨μ', k', h ▸ hx⟩
end  section  open scoped Classical  variable {D : ChessboardSetup} {g g' : ReflectionGrid D} {n n' : ℤ}
theorem coarse_torusCell_unique (hn' : periodOf D = n' * g'.cellSide) (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k') {C Q₁ Q₂ : Set D.Torus} (hC : C ∈ g.torusCellSet) (hQ₁ : Q₁ ∈ g'.torusCellSet) (hQ₂ : Q₂ ∈ g'.torusCellSet) (h₁ : C ⊆ Q₁) (h₂ : C ⊆ Q₂) : Q₁ = Q₂ := by
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hC; obtain ⟨_, ⟨K₁, rfl⟩, rfl⟩ := hQ₁; obtain ⟨_, ⟨K₂, rfl⟩, rfl⟩ := hQ₂
  -- A single point away from every coarse wall determines the coarse cell.
  let x : AmbientSpace := fun μ => g.origin μ + g.cellSide * (k μ + (1/2 : ℝ)); have hx : x ∈ g.cell k := by apply interior_subset; rw [mem_interior_cell_iff]; intro μ; dsimp [x]; constructor <;> linarith [g.cellSide_pos]
  have hwall : x ∉ g'.walls := fun h => by obtain ⟨μ, hμ⟩ := mem_iUnion.mp (walls_subset hf h); obtain ⟨j,hj⟩ := mem_iUnion.mp hμ; have h : (2 : ℝ) * k μ + 1 = 2 * j := (by apply mul_left_cancel₀ g.cellSide_pos.ne'; change x μ = g.origin μ + j * g.cellSide at hj; dsimp [x] at hj; linarith); have : (2 : ℤ) * k μ + 1 = 2 * j := (by exact_mod_cast h); omega
  have hI := (mem_interior_cell_iff g').1 (ReflectionPeriodicWeightsAsCellFunctions.mem_interior_cell_floor g' hwall); have hx' := mem_image_of_mem D.proj hx; have eq (K : Fin 4 → ℤ) (h : D.proj x ∈ D.proj '' g'.cell K) := (CellsBlocksAndSigns.proj_image_cell_eq_iff hn').2 (CellsBlocksAndSigns.shift_of_mem_image hn' hI h); exact (eq K₁ (h₁ hx')).symm.trans (eq K₂ (h₂ hx'))
end  variable {D : ChessboardSetup} {g : ReflectionGrid D}
theorem measurable_signedConj (s : ℤˣ) : Measurable (fun z => Conventions.signedConj s z) := by open Classical in exact if h : s = 1 then (by simpa [Conventions.signedConj, h] using! (measurable_id : Measurable (id : ℂ → ℂ))) else (by simpa [Conventions.signedConj, h] using Complex.continuous_conj.measurable)
theorem norm_signedConj (s : ℤˣ) (z : ℂ) : ‖Conventions.signedConj s z‖ = ‖z‖ := by by_cases h : s = 1 <;> simp [Conventions.signedConj, h]
end ChessboardBoundOnReflectionGrids  end YangMills.Construction.ChessboardTori  section  open Set  namespace YangMills.Construction.ChessboardTori  namespace TransferSetup  variable {D : ChessboardSetup} (T : TransferSetup D)
noncomputable def planeReflection (κ : ℤ) : D.LatticeSym := T.grid.toLatticeSym ⟨T.grid.reflectPerm T.axis κ, Subgroup.subset_closure ⟨(T.axis, κ), rfl⟩⟩
end TransferSetup  namespace InducedQuotientMaps  open Set MeasureTheory YangMills.Construction.InfiniteLattice  variable {D : ChessboardSetup}  namespace OnQuotient  variable {P : PeriodSubgroup D}
theorem inducesMap_apply {r : D.LatticeSym} {f : P.TorusSpace → P.TorusSpace} (hf : P.InducesMap r f) (x : AmbientSpace) : f (P.proj x) = P.proj (r.toFun x) := (congrFun hf x).symm
theorem mapEdge_eq_of {s : P.TorusSpace → P.TorusSpace} {b c : P.DirectedEdge} (ht : (c.source : P.TorusSpace) = s b.source) (hh : (c.target : P.TorusSpace) = s b.target) : P.mapEdge s b = c := by have h : ((P.mapEdge s b).source : P.TorusSpace) = s b.source ∧ ((P.mapEdge s b).target : P.TorusSpace) = s b.target := Classical.epsilon_spec (p := fun b' : P.DirectedEdge => (b'.source : P.TorusSpace) = s b.source ∧ (b'.target : P.TorusSpace) = s b.target) ⟨c, ht, hh⟩; exact BoxTorus.DirectedEdge.ext (Subtype.ext (h.1.trans ht.symm)) (Subtype.ext (h.2.trans hh.symm))
end OnQuotient  open OnQuotient
theorem quotientMaps : QuotientMapsStatement := fun D P g μ k => by
  let r := g.toLatticeSym (g.reflectElem μ k)
  exact (show P.InducesMap r (P.quotientMap r) by
    refine Classical.epsilon_spec (p := P.InducesMap r) ⟨fun u ν => if ν = μ then
      ((2 * (g.origin μ + k * g.cellSide) : ℝ) : AddCircle (P.sideLengths ν)) - u ν
      else u ν, ?_⟩
    funext x ν; change ((g.reflect μ k x ν : ℝ) : AddCircle (P.sideLengths ν)) = if ν = μ then _ else _; by_cases hν : ν = μ
    · subst ν; rw [if_pos rfl, ReflectionGroupAndTransport.reflect_apply_self]; rfl
    · rw [if_neg hν, ReflectionGroupAndTransport.reflect_apply_of_ne g hν]; rfl)
end InducedQuotientMaps  namespace ProjOnEdgesAndFaces  variable {D : ChessboardSetup} (P : PeriodSubgroup D)  open BoxTorusQuotient (pointHom pointHom_axisStep pointHom_surjective pointHom_ker)
theorem pointHom_apply (x : InfiniteLattice.LatticePoint D.mesh) : pointHom P x = P.projPoint x := rfl
theorem projPoint_add_axisStep (x : InfiniteLattice.LatticePoint D.mesh) (μ : Fin 4) : P.projPoint (x + InfiniteLattice.axisStep D.mesh μ) = P.projPoint x + BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) P.sideLengths μ := by rw [← pointHom_apply, map_add, pointHom_axisStep]; rfl
theorem projEdge_opposite (b : D.Link) : P.projEdge b.opposite = (P.projEdge b).flip := BoxTorus.DirectedEdge.ext rfl rfl
theorem projEdge_forwardFrom (x : InfiniteLattice.LatticePoint D.mesh) (μ : Fin 4) : P.projEdge (InfiniteLattice.Link.forwardFrom x μ) = BoxTorus.edgeFrom (P.projPoint x) μ := BoxTorus.DirectedEdge.ext rfl (projPoint_add_axisStep P x μ)
theorem projFace_surjective : Function.Surjective P.projFace := fun p =>
  match pointHom_surjective P p.corner with | ⟨x, hx⟩ => ⟨⟨x, p.dir₁, p.dir₂, p.dir₁_lt_dir₂⟩, BoxTorus.Face.ext hx rfl rfl⟩
theorem faceCenter_projFace (p : D.Plaquette) : P.faceCenter (P.projFace p) = P.proj p.center := show BoxTorus.projection P.sideLengths p.corner + BoxTorus.projection P.sideLengths ((D.mesh / 2) • (BoxTorus.basisVector p.lowAxis + BoxTorus.basisVector p.highAxis)) = BoxTorus.projection P.sideLengths p.center by rw [← map_add]; congr 1; funext ν; simp only [InfiniteLattice.ElementaryPlaquette.center, Pi.add_apply, Pi.smul_apply, BoxTorus.basisVector, smul_eq_mul, Pi.single_apply]; split_ifs <;> ring
theorem projPoint_eq_iff (x y : InfiniteLattice.LatticePoint D.mesh) : P.projPoint x = P.projPoint y ↔ ∃ v ∈ D.periodSubgroupOfGrid P.mult, y = x + v := by exact ⟨fun hxy => ⟨y - x, by rw [← pointHom_ker, AddMonoidHom.mem_ker, map_sub, pointHom_apply, pointHom_apply, hxy, sub_self], by abel⟩, (by rintro ⟨v, hv, rfl⟩; rw [← pointHom_ker, AddMonoidHom.mem_ker] at hv; rw [← pointHom_apply, ← pointHom_apply, map_add, hv, add_zero])⟩
theorem projFace_eq_iff (p p' : D.Plaquette) : P.projFace p = P.projFace p' ↔ ∃ v ∈ D.periodSubgroupOfGrid P.mult, p' = D.shiftPlaquette p v := by
  refine ⟨fun hpp => ?_, ?_⟩
  · obtain ⟨hc, h₁⟩ := (congrArg BoxTorus.Face.corner hpp : P.projPoint p.corner = P.projPoint p'.corner), (congrArg BoxTorus.Face.dir₁ hpp : p.lowAxis = p'.lowAxis); have h₂ : p.highAxis = p'.highAxis := congrArg BoxTorus.Face.dir₂ hpp
    exact match (projPoint_eq_iff P _ _).mp hc with | ⟨v, hv, hvc⟩ => ⟨v, hv, InfiniteLattice.ElementaryPlaquette.ext hvc h₁.symm h₂.symm⟩
  · rintro ⟨v, hv, rfl⟩; exact BoxTorus.Face.ext ((projPoint_eq_iff P _ _).mpr ⟨v, hv, rfl⟩) rfl rfl
end ProjOnEdgesAndFaces
open ProjOnEdgesAndFaces in
theorem ProjOnEdgesAndFaces.holds : ProjOnEdgesAndFaces.Statement := fun D P => ⟨⟨projFace_surjective P, faceCenter_projFace P⟩, projFace_eq_iff P⟩
end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori  namespace SlabSymmetryLemmas  variable {D : ChessboardSetup} (T : TransferSetup D) (m : SlabCount)
theorem cellSide_eq_ratio_mul_mesh : T.grid.cellSide = (T.ratioNat : ℝ) * D.mesh := by rw [T.grid.cellSide_eq, ← T.natCast_ratioNat]; norm_cast
theorem sliceTime_reflect (κ c : ℤ) : 2 * (T.grid.origin T.axis + κ * T.grid.cellSide) - T.sliceTime c = T.sliceTime (2 * κ * (T.ratioNat : ℤ) + 1 - c) := by simp only [TransferSetup.sliceTime]; rw [cellSide_eq_ratio_mul_mesh]; push_cast; ring
theorem sliceLabel_intCast_add_one (c : ℤ) : ((c + 1 : ℤ) : T.SliceLabel m) = (c : T.SliceLabel m) + 1 := by push_cast; rfl
variable {T m}
theorem coe_gridSite_intCast (c : ℤ) (y : T.TransverseSite) : ((T.gridSite m (c : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) : (T.torusPeriods m).TorusSpace) = T.torusPoint m (T.sliceTime c) (y : T.TransverseTorus) := T.torusPoint_congr m ((T.coe_sliceTime_eq_iff m ((c : T.SliceLabel m).cast : ℤ) c).mpr (by simp)) _
theorem induced_reflect_gridSite {κ : ℤ} {σ : (T.torusPeriods m).TorusSpace → (T.torusPeriods m).TorusSpace} (hf : (T.torusPeriods m).InducesMap (T.planeReflection κ) σ) (c : ℤ) (y : T.TransverseSite) : σ (T.gridSite m (c : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) = (T.gridSite m ((2 * κ * (T.ratioNat : ℤ) + 1 - c : ℤ) : T.SliceLabel m) y : (T.torusPeriods m).GridPoint) := by rw [coe_gridSite_intCast, coe_gridSite_intCast]; have hproj : Function.Surjective (T.torusPeriods m).proj := BoxTorus.projection_surjective _; obtain ⟨w, hw⟩ := hproj (T.torusPoint m (T.sliceTime c) (y : T.TransverseTorus)); rw [← hw, InducedQuotientMaps.OnQuotient.inducesMap_apply hf]; funext ν; have h := congrFun hw ν; change ((w ν : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) = _ at h; change ((T.grid.reflect T.axis κ w ν : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) = _; by_cases hν : ν = T.axis; · { subst ν; rw [T.torusPoint_axis] at h; rw [ReflectionGroupAndTransport.reflect_apply_self, T.torusPoint_axis, ← sliceTime_reflect, AddCircle.coe_sub, h, AddCircle.coe_sub] }; · { rw [ReflectionGroupAndTransport.reflect_apply_of_ne T.grid hν, h]; simp only [TransferSetup.torusPoint, dif_neg hν] }
