import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Fields.SixteenFamiliesHeightsPositionsAndSides
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
open scoped Matrix ComplexOrder
noncomputable section
namespace YangMills.Construction.NormalFamilies
open InfiniteLattice
section
open Set
open PeriodicLattice (coordVec)
section
variable {a : ℝ}
def OpenCylinder.plus (P : NormalLevelPair 1) (e : Link 1) := P.level ≤ P.normal ⬝ᵥ (e.initial : AmbientSpace) ∧
  P.level ≤ P.normal ⬝ᵥ (e.terminal : AmbientSpace)

def lowerCutLink (lam : Fin 4) (p : ElementaryPlaquette a) : Link a := Link.forwardFrom p.corner lam
def upperCutLink (μ lam : Fin 4) (p : ElementaryPlaquette a) : Link a := Link.forwardFrom (p.corner + axisStep a μ) lam
def crossingHolonomy (μ : Fin 4) (U : GaugeField a) (x : LatticePoint a) :
    Matrices.ComplexMatrix2.specialUnitary := U (Link.forwardFrom x μ)
def HeightIncrementAlongLinks (n : AmbientSpace) : Prop := ∀ (x : LatticePoint 1) (ρ : Fin 4),
    linearHeight n (x + axisStep 1 ρ : LatticePoint 1) - linearHeight n (x : LatticePoint 1) = n ρ
def DiagonalCutProperties (P : NormalLevelPair 1) (p : ElementaryPlaquette 1) : Prop :=
  ∃ e f : Link 1, OpenCylinder.plus P e ∧ OpenCylinder.plus P f ∧ ∀ U : GaugeField 1,
      (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re =
        (Matrices.ComplexMatrix2.fullTrace ((U e * U f *
          (U (P.reflectSymmetry.linkMap e) * U (P.reflectSymmetry.linkMap f))⁻¹ :
            Matrices.ComplexMatrix2.specialUnitary) : Matrices.ComplexMatrix2)).re
def AxisCutProperties (P : NormalLevelPair 1) (μ lam : Fin 4) (p : ElementaryPlaquette 1) : Prop := p.cornerSet =
      {p.corner, p.corner + axisStep 1 μ, p.corner + axisStep 1 μ + axisStep 1 lam, p.corner + axisStep 1 lam} ∧
    P.reflectSymmetry.linkMap (lowerCutLink lam p) = upperCutLink μ lam p ∧ ∀ U : GaugeField 1,
      (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re =
        (Matrices.ComplexMatrix2.fullTrace ((crossingHolonomy μ U p.corner * U (upperCutLink μ lam p) *
          (crossingHolonomy μ U (p.corner + axisStep 1 lam))⁻¹ *
            (U (lowerCutLink lam p))⁻¹ : Matrices.ComplexMatrix2.specialUnitary) :
              Matrices.ComplexMatrix2)).re
def HasBaseEdgeAtLevel (n : AmbientSpace) (c : ℝ) (lam : Fin 4) (p : ElementaryPlaquette 1) : Prop := linearHeight n
    (p.corner : LatticePoint 1) = c - 1 / 2 ∧ linearHeight n (p.corner + axisStep 1 lam : LatticePoint 1) = c - 1 / 2
def LinksAndCutPlaquettesAtLevel : Prop := ∀ P : NormalLevelPair 1, HeightIncrementAlongLinks P.normal ∧
    ∀ p : ElementaryPlaquette 1, IsCutBy p P.normal P.level → DiagonalCutProperties P p ∨
      ∃ μ ν, P.normal = coordVec μ ∧ HasBaseEdgeAtLevel P.normal P.level ν p ∧ AxisCutProperties P μ ν p
end

theorem dotProduct_dualVector {n : AmbientSpace} (h : n ∈ normalSet) : n ⬝ᵥ dualVector n = 1 := by
  rw [dualVector, dotProduct_smul, smul_eq_mul, normSq_eq_dotProduct]
  exact inv_mul_cancel₀ (Mirrors.dotProduct_self_ne_zero_of_mem h)
namespace ReflectionIdentities
theorem dotProduct_reflectAcross {n : AmbientSpace} (hnn : n ⬝ᵥ dualVector n = 1) (c : ℝ)
    (x : AmbientSpace) : n ⬝ᵥ reflectAcross n c x = 2 * c - n ⬝ᵥ x := by
  simp only [reflectAcross, dotProduct_sub, dotProduct_smul, smul_eq_mul, hnn]; ring
theorem reflectAcross_reflectAcross {n : AmbientSpace} (hnn : n ⬝ᵥ dualVector n = 1) (c c' : ℝ)
    (x : AmbientSpace) : reflectAcross n c' (reflectAcross n c x) = x + (2 * (c' - c)) • dualVector n := by
  rw [reflectAcross, dotProduct_reflectAcross hnn]; simp only [reflectAcross]; module
theorem reflectAcross_involutive {n : AmbientSpace} (hnn : n ⬝ᵥ dualVector n = 1) (c : ℝ) :
    Function.Involutive (reflectAcross n c) :=
  fun x => (reflectAcross_reflectAcross hnn c c x).trans (by simp)
end ReflectionIdentities
theorem OpenCylinder.turn_turn (P : NormalLevelPair 1) (e : Link 1) :
    P.reflectSymmetry.linkMap (P.reflectSymmetry.linkMap e) = e := by
  have he := ReflectionIdentities.reflectAcross_involutive (dotProduct_dualVector P.normal_mem) P.level
  exact Link.ext (Subtype.ext (he e.initial)) (Subtype.ext (he e.terminal))
theorem OpenCylinder.turn_pullback_involutive (P : NormalLevelPair 1) :
    Function.Involutive P.reflectSymmetry.pullbackField :=
  fun U => Subtype.ext (funext fun e => congrArg U (OpenCylinder.turn_turn P e))
theorem dotProduct_firstNonzeroBasisVec {n : AmbientSpace} (h : n ∈ normalSet) : n ⬝ᵥ firstNonzeroBasisVec n = 1 := by
  obtain ⟨μ, hμ, hlow⟩ : ∃ μ, n μ = 1 ∧ ∀ κ, κ < μ → n κ = 0 := by
    rcases h with ⟨μ, rfl⟩ | ⟨μ, ν, h, rfl | rfl⟩
    · exact ⟨μ, by simp [coordVec], fun κ hκ => by simp [coordVec, hκ.ne]⟩
    all_goals
      exact ⟨μ, by simp [coordVec, h.ne], fun κ hκ => by simp [coordVec, hκ.ne, (hκ.trans h).ne]⟩
  have hl : IsLeast {κ | n κ ≠ 0} μ :=
    ⟨show n μ ≠ 0 from hμ.symm ▸ one_ne_zero, fun κ hk => not_lt.mp fun hlt => hk (hlow κ hlt)⟩
  rw [firstNonzeroBasisVec, firstNonzeroIndex, hl.csInf_eq]; simpa [coordVec] using hμ
def linearReflect (n : AmbientSpace) : AmbientSpace → AmbientSpace := reflectAcross n 0
theorem linearReflect_apply (n x : AmbientSpace) : linearReflect n x = x - (2 * (n ⬝ᵥ x)) • dualVector n := by
  simp [linearReflect, reflectAcross]
theorem closedHalfSpace_one (n : AmbientSpace) (c : ℝ) : closedHalfSpace n c 1 = {x | c ≤ n ⬝ᵥ x} := by
  ext x; simp [closedHalfSpace]
theorem closedHalfSpace_neg_one (n : AmbientSpace) (c : ℝ) : closedHalfSpace n c (-1) = {x | n ⬝ᵥ x ≤ c} := by
  ext x; simp [closedHalfSpace]

theorem exists_int_dotProduct_latticePoint {n : AmbientSpace} (hn : n ∈ normalSet)
    (x : LatticePoint 1) : ∃ k : ℤ, n ⬝ᵥ (x : AmbientSpace) = k := by
  obtain ⟨F, rfl⟩ := exists_reflectionClass hn
  obtain ⟨m, hm⟩ := x.2; exact ⟨F.intNormal ⬝ᵥ m, by simp [dotProduct, ReflectionClass.realNormal, hm]⟩
namespace Properties
def Statement : Prop := ∀ n ∈ normalSet, n ⬝ᵥ dualVector n = 1 ∧ (∀ ρ, n ρ = 0 ∨ n ρ = 1 ∨ n ρ = -1) ∧
    ∀ x ∈ latticeSubgroup 1, ∃ k : ℤ, linearHeight n x = (k : ℝ)
theorem apply_cases {n : AmbientSpace} (hn : n ∈ normalSet) (ρ : Fin 4) : n ρ = 0 ∨ n ρ = 1 ∨ n ρ = -1 := by
  rcases hn with ⟨μ, rfl⟩ | ⟨μ, ν, h, rfl | rfl⟩
  · by_cases e : ρ = μ <;> simp [coordVec, e]
  all_goals
    by_cases e : ρ = μ
    · subst ρ; simp [coordVec, h.ne]
    · by_cases e' : ρ = ν <;> simp [coordVec, e, e', h.ne']
theorem statement_holds : Statement := fun _ hn =>
  ⟨NormalFamilies.dotProduct_dualVector hn, apply_cases hn, fun x hx => exists_int_dotProduct_latticePoint hn ⟨x, hx⟩⟩
end Properties
end

namespace ReflectionPairShift
open MeasureTheory
open PeriodicLattice (coordVec)
def ReflectionPairsGiveShift : Prop := ∀ i : Fin 4, ∃ A B C : NormalLevelPair 1,
    B.normal = coordVec i ∧ B.level = 1 / 2 ∧ C.normal = coordVec i ∧ C.level = 3 / 2 ∧
    B.reflectSymmetry.toFun ∘ A.reflectSymmetry.toFun = (shift (axisStep 1 i)).toFun ∧
    C.reflectSymmetry.toFun ∘ B.reflectSymmetry.toFun = (shift (axisStep 1 i + axisStep 1 i)).toFun
end ReflectionPairShift

structure MirrorLadder where
  normal : AmbientSpace
  normal_mem : normal ∈ normalSet
  offset : ℝ
  offset_allowed : IsAllowedLevel 1 normal offset
  spacing : ℤ
  even_spacing : Even spacing
  two_le_spacing : 2 ≤ spacing
def evenLattice : AddSubgroup AmbientSpace := latticeSubgroup 2
theorem evenLattice_le_latticeSubgroup : evenLattice ≤ latticeSubgroup 1 := by
  rintro x ⟨m, hm⟩; exact ⟨2 • m, fun ν => by simp [hm ν]; ring⟩
def orthogonalSubgroup (n : AmbientSpace) : AddSubgroup AmbientSpace := (dotProductBilin ℝ ℝ n).toAddMonoidHom.ker
def parallelPeriodLattice (n : AmbientSpace) : AddSubgroup AmbientSpace := evenLattice ⊓ orthogonalSubgroup n
def normalPeriodLattice (n : AmbientSpace) (h : ℤ) : AddSubgroup AmbientSpace :=
  parallelPeriodLattice n ⊔ AddSubgroup.zmultiples ((2 * (h : ℝ)) • dualVector n)
theorem mem_normalPeriodLattice_iff {n x : AmbientSpace} {h : ℤ} : x ∈ normalPeriodLattice n h ↔
      ∃ y ∈ parallelPeriodLattice n, ∃ k : ℤ, y + k • ((2 * (h : ℝ)) • dualVector n) = x := by
  simp only [normalPeriodLattice, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]; constructor
  · rintro ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩; exact ⟨y, hy, k, rfl⟩
  · rintro ⟨y, hy, k, rfl⟩; exact ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩
def PeriodLatticeProperties : Prop := ∀ L : MirrorLadder, normalPeriodLattice L.normal L.spacing ≤ evenLattice

theorem two_smul_dualVector_mem_latticeSubgroup {n : AmbientSpace} (hn : n ∈ normalSet) :
    (2 : ℝ) • dualVector n ∈ latticeSubgroup 1 := by
  obtain ⟨F, rfl⟩ := exists_reflectionClass hn
  have hm : F.realNormal ∈ latticeSubgroup 1 := ⟨F.intNormal, fun _ => (mul_one _).symm⟩
  rw [dualVector, normSq_eq_dotProduct]
  cases F with
  | axial μ => rw [ReflectionClass.realNormal_dot_axial, inv_one, one_smul, two_smul]; exact add_mem hm hm
  | diagonal μ ν lt s =>
    rwa [ReflectionClass.realNormal_dot_diagonal, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
theorem two_mul_smul_mem_evenLattice (t : ℤ) {w : AmbientSpace} (hw : w ∈ latticeSubgroup 1) :
    (2 * (t : ℝ)) • w ∈ evenLattice := by
  obtain ⟨m, hm⟩ := hw; refine ⟨t • m, fun μ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hm μ, Pi.smul_apply, Int.cast_mul]; ring
theorem finiteIndex_addSubgroupOf_latticeSubgroup {H : AddSubgroup AmbientSpace} {N : ℕ}
    (hN : N ≠ 0) (h : ∀ x : LatticePoint 1, (N : ℝ) • (x : AmbientSpace) ∈ H) :
    (H.addSubgroupOf (latticeSubgroup 1)).FiniteIndex := by
  have : AddGroup.FG (LatticePoint 1) := AddGroup.fg_of_surjective (latticePointHom_surjective 1)
  have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg (LatticePoint 1) hN
  refine AddSubgroup.finiteIndex_of_le (H := (nsmulAddMonoidHom (α := LatticePoint 1) N).range) ?_
  rintro _ ⟨x, rfl⟩
  change (↑(N • x) : AmbientSpace) ∈ H; simpa only [AddSubgroup.coe_nsmul, Nat.cast_smul_eq_nsmul] using h x
theorem continuous_reflectAcross (n : AmbientSpace) (c : ℝ) : Continuous (reflectAcross n c) := by
  unfold reflectAcross
  exact continuous_id.sub ((continuous_const.mul
    ((continuous_const.dotProduct continuous_id).sub continuous_const)).smul continuous_const)
namespace MirrorLadder
variable (L : MirrorLadder)
def slab (k : ℤ) : Set AmbientSpace :=
  {x | L.offset + (k : ℝ) * (L.spacing : ℝ) ≤ L.normal ⬝ᵥ x ∧
    L.normal ⬝ᵥ x ≤ L.offset + ((k : ℝ) + 1) * (L.spacing : ℝ)}
def normalSublattice : AddSubgroup (LatticePoint 1) :=
  (normalPeriodLattice L.normal L.spacing).addSubgroupOf (latticeSubgroup 1)
theorem exists_natCast_eq_two_mul_spacing : ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) = 2 * (L.spacing : ℝ) := by
  have h := L.two_le_spacing; refine ⟨(2 * L.spacing).toNat, by omega, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((2 * L.spacing).toNat : ℤ) = 2 * L.spacing)
theorem two_mul_spacing_smul_dualVector_mem : (2 * (L.spacing : ℝ)) • dualVector L.normal ∈ evenLattice := by
  obtain ⟨t, ht⟩ := L.even_spacing
  have := two_mul_smul_mem_evenLattice t (two_smul_dualVector_mem_latticeSubgroup L.normal_mem)
  rw [smul_smul] at this
  rw [ht]; push_cast; rwa [show 2 * ((t : ℝ) + (t : ℝ)) = 2 * (t : ℝ) * 2 by ring]
theorem finiteIndex_normalSublattice : L.normalSublattice.FiniteIndex := by
  obtain ⟨N, hN, hNh⟩ := L.exists_natCast_eq_two_mul_spacing
  refine finiteIndex_addSubgroupOf_latticeSubgroup hN fun x => ?_
  obtain ⟨k, hk⟩ := exists_int_dotProduct_latticePoint L.normal_mem x
  have hn := dotProduct_dualVector L.normal_mem
  have hm := L.two_mul_spacing_smul_dualVector_mem
  set g := (2 * (L.spacing : ℝ)) • dualVector L.normal with hg
  have hx := two_mul_smul_mem_evenLattice L.spacing x.2
  refine mem_normalPeriodLattice_iff.mpr ⟨(2 * (L.spacing : ℝ)) • (x : AmbientSpace) - k • g,
      AddSubgroup.mem_inf.mpr ⟨sub_mem hx (zsmul_mem hm k), ?_⟩, k, ?_⟩
  · change L.normal ⬝ᵥ ((2 * (L.spacing : ℝ)) • (x : AmbientSpace) - k • g) = 0
    rw [dotProduct_sub, ← Int.cast_smul_eq_zsmul ℝ, dotProduct_smul, dotProduct_smul, hg, dotProduct_smul, hk, hn]
    simp only [smul_eq_mul]; ring
  · exact hNh.symm ▸ (by abel)
def upperWallOfSlabZero : NormalLevelPair 1 where
  normal := L.normal
  normal_mem := L.normal_mem
  level := L.offset + (L.spacing : ℝ)
  allowed := by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨k, hk⟩ := L.offset_allowed.1 hq
      exact ⟨k + 2 * L.spacing, by rw [hk]; push_cast; ring⟩
    · obtain ⟨k, hk⟩ := L.offset_allowed.2 hq
      exact ⟨k + L.spacing, by rw [hk]; push_cast; ring⟩
structure SlabZeroGenerator where
  toFun : GaugeField 1 → ℂ
  mem_continuousLocal : toFun ∈ continuousLocalFunctions 1
  supportLiesIn : LinksLieIn (observableSupport toFun) (L.slab 0)
variable {L}
variable (A : L.SlabZeroGenerator)
def SlabZeroGenerator.reflected : GaugeField 1 → ℂ := L.upperWallOfSlabZero.reflectObservable A.toFun
theorem SlabZeroGenerator.reflected_mem : A.reflected ∈ continuousLocalFunctions 1 :=
  LatticeSymmetry.actOn_mem_continuousLocalFunctions _ (continuous_reflectAcross _ _) A.mem_continuousLocal
end MirrorLadder

open MeasureTheory
/-- Integrate continuous observables against a probability law on a compact field space. -/
def continuousExpectation {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] (ν : Measure X) [IsProbabilityMeasure ν] : C(X,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun F => ∫ U, F U ∂ν
    map_add' := fun F H => integral_add
      (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c F => integral_smul c _ } 1 (fun F => by
      change ‖∫ U, F U ∂ν‖ ≤ 1 * ‖F‖
      simpa only [one_mul,probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ F.norm_coe_le_norm)))

def MirrorLadder.firstRung (L : MirrorLadder) : NormalLevelPair 1 :=
  ⟨L.normal, L.normal_mem, L.offset, L.offset_allowed⟩
def SymmetricFoldedStateBound : Prop := ∀ β : ℝ, 0 < β → ∀ (L : MirrorLadder) (A : L.SlabZeroGenerator),
    (A.toFun + A.reflected) ∈ continuousLocalFunctions 1 →
    ∀ ν ∈ subgroupInvariantGibbsClass one_pos β L.normalSublattice,
      IsSymmetricUnder ν L.upperWallOfSlabZero.reflectSymmetry →
      ∃ ν₀ ∈ subgroupInvariantGibbsClass one_pos β L.normalSublattice,
        (∀ F ∈ halfSpaceContinuousLocal 1 L.firstRung.normal L.firstRung.level 1,
          0 ≤ stateEval ν₀ (L.firstRung.conjReflectObservable F * F)) ∧
        (stateEval ν A.toFun).re ≤ (stateEval ν₀ A.toFun).re
end YangMills.Construction.NormalFamilies
end
