import YangMills.Gibbs.ContinuumLimitsOfLatticeApproximationsDefs
import YangMills.Continuum.Spectrum.NormsReflectionsCubesAndLatticesOfFourSpace
import YangMills.Gibbs.Reflection.CubeReflections
noncomputable section
open MeasureTheory Filter Topology
open Set

namespace YangMills.Construction.ReflectionPositivity
open PeriodicLattice (adicGridPoints)
def posAdicGridPoints (L : ℕ) : Set ℝ := adicGridPoints L ∩ Set.Ioi 0

open GibbsAtFixedSpacing (BorelProb)
/-- The plateaux use precisely the approximating lattice measures, with their
given cutoffs. No extra ordering of the approximation is required. -/
abbrev LatticeSequence := LimitConventions.ApproxTriple
namespace LatticeSequence
variable {L : ℕ} (A : LatticeSequence L)
abbrev mesh (j : ℕ+) : ℝ := PeriodicLattice.meshSize L ((A.cutoff j : ℕ) : ℤ)
abbrev Fields (j : ℕ+) : Type := GaugeFieldsAtLevel L (A.cutoff j : ℕ)
abbrev measure (j : ℕ+) : BorelProb (A.mesh j) := ⟨A.state j, A.isProbabilityMeasure_state j⟩
abbrev toApprox : LimitConventions.ApproxTriple L := A
def rep (j : ℕ+) (X : Tuple) : A.Fields j → ℝ := A.toApprox.tupleRep j X
def complexRep (j : ℕ+) (X : Tuple) : A.Fields j → ℂ := fun U => A.rep j X U
def mean (j : ℕ+) (X : Tuple) : ℝ := ∫ U, A.rep j X U ∂A.state j
theorem integral_rep (j : ℕ+) (X : Tuple) :
    (A.measure j).integral (fun U => ((A.rep j X U : ℝ) : ℂ)) = ((A.mean j X : ℝ) : ℂ) := integral_ofReal
def IsRP : Prop := ∀ j, A.measure j ∈
    LatticeAtSpacing.reflectionPositiveSet (PeriodicLattice.meshSize L ((A.cutoff j : ℕ) : ℤ))
def IsErgodicSeq : Prop := A.IsRP ∧ ∀ j, LatticeAtSpacing.IsErgodicState (A.measure j)
def HasLimit (σ : Tuple → ℝ) : Prop := IsNormalizedFunctional σ ∧ A.toApprox.ConvergesTo σ
end LatticeSequence
end YangMills.Construction.ReflectionPositivity

namespace YangMills.Construction.ReflectionPositivity
def latticeSymmetryToEuclid {a : ℝ} (s : InfiniteLattice.LatticeSymmetry a) : EuclidIsometry :=
  ⟨s.toFun, s.preservesDist⟩

open InfiniteLattice (scaledCube regionObservables)
open DirectionPictures (scaledCubeReflectionSize)
open SmearingFilter (spectralRateConst spectralRateFn)
open EuclidIsometry (translate)
open TorusMetric (euclidNormVec)
open Conventions (IsAdmissibleBlockingFactor)
def reflectionGroupIsometry (g : DirectionPictures.axisReflectionGroup) : EuclidIsometry where
  toFun := g.1
  preserves_dist := (DirectionPictures.axisReflectionGroup_isometry g.2).1
def axisReflectionElem (i : Fin 4) : DirectionPictures.axisReflectionGroup :=
  ⟨DirectionPictures.siteReflectPerm i, Subgroup.subset_closure (Set.mem_range_self i)⟩
def mirrorTuple (i : Fin 4) (g : DirectionPictures.axisReflectionGroup) (X : Tuple) : Tuple :=
  push (reflectionGroupIsometry (axisReflectionElem i)) (push (reflectionGroupIsometry g) X)
def translatedTuple (w : ℝ) (i : Fin 4) (g : DirectionPictures.axisReflectionGroup) (X : Tuple) : Tuple :=
  push (translate ((2 * w) • PeriodicLattice.coordVec i)) (push (reflectionGroupIsometry g) X)
def mirrorCorrelation (σ : Tuple → ℝ) (w : ℝ) (X : Tuple) (p : Fin 4 × DirectionPictures.axisReflectionGroup) : ℝ :=
  open Classical in
  if h : Concatenable (mirrorTuple p.1 p.2 X) (translatedTuple w p.1 p.2 X) then
    σ (concat _ _ h)
  else 0
def functionalSize (σ : Tuple → ℝ) (w : ℝ) (X : Tuple) : ℝ := sSup (Set.range (mirrorCorrelation σ w X))
theorem meshSize_pos {L : ℕ} (hL : IsAdmissibleBlockingFactor L) (j : ℤ) : 0 < PeriodicLattice.meshSize L j := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (by have := hL.2; omega : 0 < L)
  exact zpow_pos hpos _
namespace LatticeSequence
variable {L : ℕ} (A : LatticeSequence L)
def cubeIndex (w : ℝ) (j : ℕ+) : ℕ+ := Nat.toPNat' ⌊w / A.mesh j⌋₊
def InCubeAt (w : ℝ) (j : ℕ+) (X : Tuple) : Prop := ((A.cubeIndex w j : ℕ) : ℝ) * A.mesh j = w ∧
    A.complexRep j X ∈ regionObservables (A.mesh j) (scaledCube (A.mesh j) (A.cubeIndex w j))
def sizeAt (hL : IsAdmissibleBlockingFactor L) (w : ℝ) (j : ℕ+) (X : Tuple) : ℝ :=
  scaledCubeReflectionSize (meshSize_pos hL _) (A.measure j).1 (A.cubeIndex w j) (A.complexRep j X)
end LatticeSequence
namespace LimitPlateaux
def LimitPlateauxTheorem : Prop :=
  ∀ (L : ℕ) (hL : IsAdmissibleBlockingFactor L) (A : LatticeSequence L) (σ : Tuple → ℝ),
    IsAdmissiblyContinuous σ → A.IsRP → A.HasLimit σ → A.IsErgodicSeq →
      ∀ w ∈ posAdicGridPoints L, ∀ X ∈ tuplesSupportedIn (centredCube w), ∀ Y ∈ tuplesSupportedIn (centredCube w),
          (∀ (i : Fin 4) (g : DirectionPictures.axisReflectionGroup),
            Concatenable (mirrorTuple i g X) (translatedTuple w i g X)) ∧
          (∀ v : Space, 8 * w ≤ euclidNormVec v → ∃ h : Concatenable X (push (translate v) Y),
              |σ (concat X _ h) - σ X * σ Y| ≤
                16 * spectralRateConst * √(functionalSize σ w X) * √(functionalSize σ w Y) * (w / euclidNormVec v) ^ 2)
end LimitPlateaux
end YangMills.Construction.ReflectionPositivity
