import YangMills.Gibbs.Reflection.SixteenFamiliesOfMirrors
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
open Set
open scoped ComplexConjugate Matrix
noncomputable section
namespace YangMills.Construction.NormalFamilies
open InfiniteLattice
open PeriodicLattice (coordVec)
def normSq (n : AmbientSpace) : ℝ := TorusMetric.euclidNormVec n ^ 2
theorem normSq_eq_dotProduct (n : AmbientSpace) : normSq n = n ⬝ᵥ n := by
  rw [normSq, TorusMetric.euclidNormVec, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun μ _ => sq (n μ)
theorem normSq_coordVec_add_smul {μ ν : Fin 4} (h : μ ≠ ν) (s : ℝ) (hs : s * s = 1) :
    normSq (coordVec μ + s • coordVec ν) = 2 := by
  rw [normSq_eq_dotProduct]
  simp only [coordVec, dotProduct_add, dotProduct_smul, dotProduct_single_one, Pi.add_apply,
    Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm, smul_eq_mul]
  linear_combination hs
def dualVector (n : AmbientSpace) : AmbientSpace := (normSq n)⁻¹ • n
def firstNonzeroIndex (n : AmbientSpace) : Fin 4 := sInf {μ | n μ ≠ 0}
def firstNonzeroBasisVec (n : AmbientSpace) : AmbientSpace := coordVec (firstNonzeroIndex n)
def linearHeight (n x : AmbientSpace) : ℝ := n ⬝ᵥ x
def reflectAcross (n : AmbientSpace) (c : ℝ) (x : AmbientSpace) : AmbientSpace := x - (2 * (n ⬝ᵥ x - c)) • dualVector n
theorem reflectAcross_eq_hyperplaneReflect (n : AmbientSpace) (c : ℝ) :
    reflectAcross n c = hyperplaneReflect n c := funext fun x => by
  simp only [reflectAcross, hyperplaneReflect, dualVector, normSq_eq_dotProduct, smul_smul]; rfl
def IsAllowedLevel (a : ℝ) (n : AmbientSpace) (c : ℝ) : Prop :=
  (normSq n = 1 → ∃ k : ℤ, c = (k : ℝ) * (a / 2)) ∧ (normSq n = 2 → ∃ k : ℤ, c = (k : ℝ) * a)
theorem isAllowedLevel_one_iff (n : AmbientSpace) (c : ℝ) : IsAllowedLevel 1 n c ↔
      (normSq n = 1 → ∃ k : ℤ, c = (k : ℝ) / 2) ∧ (normSq n = 2 → ∃ k : ℤ, c = (k : ℝ)) := by
  simp only [IsAllowedLevel, mul_one, mul_one_div]
structure NormalLevelPair (a : ℝ) where
  normal : AmbientSpace
  normal_mem : normal ∈ normalSet
  level : ℝ
  allowed : IsAllowedLevel a normal level
theorem isAllowedLevel_realNormal_iff (a c : ℝ) (F : ReflectionClass) :
    IsAllowedLevel a F.realNormal c ↔ F.IsAdmissibleLevel a c := by
  cases F <;> norm_num [IsAllowedLevel, normSq_eq_dotProduct, ReflectionClass.IsAdmissibleLevel,
    ReflectionClass.realNormal_dot_axial, ReflectionClass.realNormal_dot_diagonal]
namespace NormalLevelPair
variable {a : ℝ} (P : NormalLevelPair a)
def ofLatticeMirror (R : LatticeMirror a) : NormalLevelPair a :=
  ⟨R.cls.realNormal, realNormal_mem_normalSet R.cls, R.level, (isAllowedLevel_realNormal_iff _ _ _).mpr R.level_mem⟩
def toLatticeMirror : LatticeMirror a where
  cls := (exists_reflectionClass P.normal_mem).choose
  level := P.level
  level_mem := (isAllowedLevel_realNormal_iff _ _ _).mp (by
    rw [(exists_reflectionClass P.normal_mem).choose_spec]
    exact P.allowed)
theorem toLatticeMirror_realNormal : P.toLatticeMirror.cls.realNormal = P.normal :=
  (exists_reflectionClass P.normal_mem).choose_spec
def reflectSymmetry : LatticeSymmetry a where
  toFun := reflectAcross P.normal P.level
  preservesDist := by
    rw [reflectAcross_eq_hyperplaneReflect]
    exact euclidNormVec_hyperplaneReflect_sub (Mirrors.dotProduct_self_ne_zero_of_mem P.normal_mem) P.level
  image_eq := by
    rw [reflectAcross_eq_hyperplaneReflect, ← P.toLatticeMirror_realNormal]
    exact P.toLatticeMirror.symmetry.image_eq
def reflectObservable (F : GaugeField a → ℂ) : GaugeField a → ℂ := P.reflectSymmetry.actOn F
def conjReflectObservable (F : GaugeField a → ℂ) : GaugeField a → ℂ := fun U => conj (P.reflectObservable F U)
end NormalLevelPair
def closedHalfSpace (n : AmbientSpace) (c : ℝ) (ε : ℤˣ) : Set AmbientSpace :=
  {x | 0 ≤ ((ε : ℤ) : ℝ) * (n ⬝ᵥ x - c)}
def halfSpaceLinks (a : ℝ) (n : AmbientSpace) (c : ℝ) (ε : ℤˣ) : Set (Link a) :=
  {b | b ∈ positiveLinks a ∧ LinksLieIn {b} (closedHalfSpace n c ε)}
def halfSpaceObservables (a : ℝ) (n : AmbientSpace) (c : ℝ) (ε : ℤˣ) : Set (GaugeField a → ℂ) :=
  regionObservables a (closedHalfSpace n c ε)
def halfSpaceContinuousLocal (a : ℝ) (n : AmbientSpace) (c : ℝ) (ε : ℤˣ) : Set (GaugeField a → ℂ) :=
  halfSpaceObservables a n c ε ∩ continuousLocalFunctions a
def IsCutBy {a : ℝ} (p : ElementaryPlaquette a) (n : AmbientSpace) (c : ℝ) : Prop :=
  ¬ p.linkSet ⊆ halfSpaceLinks a n c 1 ∧ ¬ p.linkSet ⊆ halfSpaceLinks a n c (-1)
end YangMills.Construction.NormalFamilies
