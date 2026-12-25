import Solution.Gibbs.Chessboard.PeriodGroupsAndTheirLattices  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof  set_option autoImplicit false
noncomputable section  open Set MeasureTheory  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)
def coordVec (μ : Fin 4) : AmbientSpace := Pi.single μ 1
def HasLinearComponent (r : AmbientSpace → AmbientSpace) (R : AmbientSpace →ₗ[ℝ] AmbientSpace) : Prop := ∃ v : AmbientSpace, ∀ x, r x = R x + v
def linearComponent (r : AmbientSpace → AmbientSpace) : AmbientSpace →ₗ[ℝ] AmbientSpace := Classical.epsilon (HasLinearComponent r)
theorem HasLinearComponent.linearComponent_eq {r : AmbientSpace → AmbientSpace} {R : AmbientSpace →ₗ[ℝ] AmbientSpace} (h : HasLinearComponent r R) : linearComponent r = R := by obtain ⟨v, hv⟩ : HasLinearComponent r (linearComponent r) := Classical.epsilon_spec ⟨R, h⟩; obtain ⟨w, hw⟩ := h; have e : v = w := (by simpa using (hv 0).symm.trans (hw 0)); subst w; exact LinearMap.ext fun x => add_right_cancel ((hv x).symm.trans (hw x))
def orientationSign (r : AmbientSpace → AmbientSpace) : ℤˣ := open Classical in if LinearMap.det (linearComponent r) = 1 then 1 else -1
def translate (v : AmbientSpace) (x : AmbientSpace) : AmbientSpace := x + v
def PreservesDist (r : AmbientSpace → AmbientSpace) : Prop := ∀ x y, TorusMetric.euclidNormVec (r x - r y) = TorusMetric.euclidNormVec (x - y)
namespace ChessboardSetup  variable (D : ChessboardSetup)
abbrev LatticeSym : Type := InfiniteLattice.LatticeSymmetry D.mesh
theorem one_lt_factor : (1 : ℝ) < D.L := by have h := D.isAdmissible.2; exact_mod_cast (by omega : 1 < D.L)
theorem mesh_pos : 0 < D.mesh := zpow_pos (by linarith [D.one_lt_factor]) _
end ChessboardSetup
structure ReflectionGrid (D : ChessboardSetup) where
  q : ℤ
  one_sub_K_le_q : 1 - ((D.K : ℕ) : ℤ) ≤ q
  origin : AmbientSpace
  origin_mem : ∀ μ, ∃ i : ℤ, origin μ = D.mesh * ((i : ℝ) + 1 / 2)
namespace ReflectionGrid  variable [YangMills.GaugeGroups.GaugeGroup]  variable {D : ChessboardSetup} (g : ReflectionGrid D)
def cellSide : ℝ := (D.L : ℝ) ^ g.q
@[reducible] def withExponent (m' : ℕ+) : ReflectionGrid (D.withExponent m') := ⟨g.q, g.one_sub_K_le_q, g.origin, g.origin_mem⟩
def cellRatio : ℤ := (D.L : ℤ) ^ (g.q + ((D.K : ℕ) : ℤ)).toNat
section
omit [YangMills.GaugeGroups.GaugeGroup]
theorem cellSide_eq : g.cellSide = (g.cellRatio : ℝ) * D.mesh := by have hL : (D.L : ℝ) ≠ 0 := (by linarith [D.one_lt_factor]); have hq : 0 ≤ g.q + ((D.K : ℕ) : ℤ) := (by linarith [g.one_sub_K_le_q]); simp only [cellSide, cellRatio, ChessboardSetup.mesh, PeriodicLattice.meshSize]; push_cast; rw [(show ((D.L : ℝ) ^ (g.q + ((D.K : ℕ) : ℤ)).toNat) = (D.L : ℝ) ^ (g.q + ((D.K : ℕ) : ℤ)) by rw [← zpow_natCast, Int.toNat_of_nonneg hq]), ← zpow_add₀ hL]; simp
theorem two_le_cellRatio : 2 ≤ g.cellRatio := by
  have hL : (2 : ℤ) ≤ D.L := by exact_mod_cast (le_trans (by norm_num) D.isAdmissible.2 : 2 ≤ D.L)
  suffices hn : (g.q + ((D.K : ℕ) : ℤ)).toNat ≠ 0 from hL.trans (le_self_pow₀ (by omega) hn : (D.L : ℤ) ≤ (D.L : ℤ) ^ (g.q + ((D.K : ℕ) : ℤ)).toNat)
  have := g.one_sub_K_le_q; omega
def wall (μ : Fin 4) (k : ℤ) : Set AmbientSpace := {x | x μ = g.origin μ + k * g.cellSide}
def walls : Set AmbientSpace := ⋃ (μ : Fin 4) (k : ℤ), g.wall μ k
def reflect (μ : Fin 4) (k : ℤ) (x : AmbientSpace) : AmbientSpace := x - (2 * (x μ - g.origin μ - k * g.cellSide)) • coordVec μ
theorem reflect_eq_hyperplane (μ : Fin 4) (k : ℤ) : g.reflect μ k = InfiniteLattice.hyperplaneReflect (coordVec μ) (g.origin μ + k * g.cellSide) := funext fun x => by simp [reflect, InfiniteLattice.hyperplaneReflect, coordVec, sub_sub]
theorem reflect_involutive (μ : Fin 4) (k : ℤ) : Function.Involutive (g.reflect μ k) := by rw [g.reflect_eq_hyperplane]; exact InfiniteLattice.hyperplaneReflect_hyperplaneReflect (n := coordVec μ) (by simp [coordVec]) _
def reflectPerm (μ : Fin 4) (k : ℤ) : Equiv.Perm AmbientSpace := Function.Involutive.toPerm (g.reflect μ k) (g.reflect_involutive μ k)
def reflectionGroup : Subgroup (Equiv.Perm AmbientSpace) := Subgroup.closure (range fun p : Fin 4 × ℤ => g.reflectPerm p.1 p.2)
def cell (k : Fin 4 → ℤ) : Set AmbientSpace := {x | ∀ μ, x μ - (g.origin μ + g.cellSide * k μ) ∈ Icc 0 g.cellSide}
def cellSet : Set (Set AmbientSpace) := range g.cell
theorem preservesDist_reflect (μ : Fin 4) (k : ℤ) : PreservesDist (g.reflect μ k) := by rw [g.reflect_eq_hyperplane]; exact InfiniteLattice.euclidNormVec_hyperplaneReflect_sub (n := coordVec μ) (by simp [coordVec]) _
theorem reflect_mem_gridPoints {x : AmbientSpace} (hx : x ∈ D.gridPoints) (μ : Fin 4) (k : ℤ) : g.reflect μ k x ∈ D.gridPoints := by obtain ⟨n, hn⟩ := hx; obtain ⟨i, hi⟩ := g.origin_mem μ; refine ⟨Function.update n μ (2 * i + 1 + 2 * k * g.cellRatio - n μ), fun ν => ?_⟩; rcases (open Classical in Decidable.em (ν = μ)) with rfl | h; · { simp only [reflect, Pi.sub_apply, Pi.smul_apply, coordVec, Pi.single_eq_same, smul_eq_mul, mul_one, Function.update_self, hn ν, hi, g.cellSide_eq]; push_cast; ring }; · { simp [reflect, coordVec, Pi.single_eq_of_ne h, Function.update_of_ne h, hn ν] }
def latticeSymGroup (D : ChessboardSetup) : Subgroup (Equiv.Perm AmbientSpace) where
  carrier := {r | PreservesDist r ∧ r '' (D.gridPoints : Set AmbientSpace) = D.gridPoints}
  mul_mem' := by rintro r s ⟨hr, hr'⟩ ⟨hs, hs'⟩; exact ⟨fun x y => (hr _ _).trans (hs _ _), by rw [Equiv.Perm.coe_mul, image_comp, hs', hr']⟩
  one_mem' := ⟨fun _ _ => rfl, by simp⟩
  inv_mem' := by
    rintro r ⟨hr, hr'⟩; exact ⟨fun x y => (by simpa using (hr (r⁻¹ x) (r⁻¹ y)).symm), (r.image_symm_eq_preimage _).trans ((r.preimage_eq_iff_eq_image _ _).mpr hr'.symm)⟩
theorem reflectionGroup_le_latticeSymGroup : g.reflectionGroup ≤ latticeSymGroup D := by refine (Subgroup.closure_le _).mpr ?_; rintro _ ⟨⟨μ, k⟩, rfl⟩; exact ⟨g.preservesDist_reflect μ k, Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact g.reflect_mem_gridPoints hx μ k) fun x hx => (⟨g.reflect μ k x, g.reflect_mem_gridPoints hx μ k, g.reflect_involutive μ k x⟩)⟩
def toLatticeSym (r : g.reflectionGroup) : D.LatticeSym := ⟨r.1, (g.reflectionGroup_le_latticeSymGroup r.2).1, (g.reflectionGroup_le_latticeSymGroup r.2).2⟩
end
def cellObservables (S : Set AmbientSpace) : Set (D.GaugeField → ℂ) := InfiniteLattice.regionObservables D.mesh (interior S)
theorem cellObservables_mem {S : Set AmbientSpace} {F : D.GaugeField → ℂ} (hF : F ∈ cellObservables (D := D) S) : InfiniteLattice.IsBoundedObservable F ∧ InfiniteLattice.IsRegionMeasurable (interior S) F := hF
def transport (r : g.reflectionGroup) (F : D.GaugeField → ℂ) : D.GaugeField → ℂ := Conventions.signedConjFun (orientationSign r.1) ((g.toLatticeSym r).actOn F)
def mover (S S' : Set AmbientSpace) : g.reflectionGroup := Classical.epsilon fun r : g.reflectionGroup => r.1 '' S = S'
def transportTo (S S' : Set AmbientSpace) (F : D.GaugeField → ℂ) : D.GaugeField → ℂ := g.transport (g.mover S S') F
def boxPeriods (n : Fin 4 → ℤ) (hn : ∀ μ, 2 ≤ n μ) : PeriodSubgroup D where
  mult μ := n μ * g.cellRatio
  four_le_mult μ := by nlinarith [hn μ, g.two_le_cellRatio]
def torusCellSet : Set (Set D.Torus) := (fun S => D.proj '' S) '' g.cellSet
end ReflectionGrid  namespace ReflectionGrid  variable {D : ChessboardSetup} (g : ReflectionGrid D)
def cellsPerTorusSide : ℤ := 2 * (D.L : ℤ) ^ (((D.m : ℕ) : ℤ) - g.q).toNat
def coarsen (b : ℕ) (k : Fin 4 → ℤ) : ReflectionGrid D := ⟨g.q + b, g.one_sub_K_le_q.trans (le_add_of_nonneg_right (Int.natCast_nonneg b)), (fun μ => g.origin μ + g.cellSide * k μ), fun μ => by obtain ⟨i, hi⟩ := g.origin_mem μ; refine ⟨i + g.cellRatio * k μ, ?_⟩; rw [hi, g.cellSide_eq]; push_cast; ring⟩
theorem cellSide_pos : 0 < g.cellSide := zpow_pos (by linarith [D.one_lt_factor]) _
theorem cell_injective : Function.Injective g.cell := by
  have hs := g.cellSide_pos; have key (k k' : Fin 4 → ℤ) (h : g.cell k = g.cell k') (μ) : k' μ ≤ k μ := by
    have hx : (fun ν => g.origin ν + g.cellSide * k ν) ∈ g.cell k := fun ν => by simp [hs.le]
    rw [h] at hx; have h0 := (hx μ).1; exact_mod_cast le_of_mul_le_mul_left (show g.cellSide * (k' μ : ℝ) ≤ g.cellSide * (k μ : ℝ) by linarith) hs
  exact @fun k k' h => funext fun μ => le_antisymm (key k' k h.symm μ) (key k k' h μ)
end ReflectionGrid  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori
structure CoupledGrid extends ChessboardSetup where
  grid : ReflectionGrid toChessboardSetup
end YangMills.Construction.ChessboardTori  end  section  open Set  namespace YangMills.Construction.ChessboardTori  namespace PeriodSubgroup  variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def ProjMapsFaces : Prop := Function.Surjective P.projFace ∧ ∀ p : D.Plaquette, P.faceCenter (P.projFace p) = P.proj p.center
def ProjFibresArePeriodOrbits : Prop := ∀ p p' : D.Plaquette, P.projFace p = P.projFace p' ↔ ∃ v ∈ D.periodSubgroupOfGrid P.mult, p' = D.shiftPlaquette p v
end PeriodSubgroup
def ProjOnEdgesAndFaces.Statement : Prop := ∀ (D : ChessboardSetup) (P : PeriodSubgroup D), P.ProjMapsFaces ∧ P.ProjFibresArePeriodOrbits
end YangMills.Construction.ChessboardTori  end  section  open MeasureTheory Set  open scoped ComplexConjugate  namespace YangMills.Construction.MirrorGridsAllSides
noncomputable abbrev GridSetup : Type := ChessboardTori.ChessboardSetup
