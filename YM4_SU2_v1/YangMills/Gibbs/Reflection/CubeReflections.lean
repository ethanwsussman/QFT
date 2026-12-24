import YangMills.Gibbs.Fields.BoxRepresentsTheTorusAndItsThinBoundaryLayerProof
import YangMills.Gibbs.Tests.SchwingerFunctions
import YangMills.Gibbs.Fields.GeneratingFunctionsAndConnectedFunctionsOfAMeasureAndOfATorus
import YangMills.Gibbs.Fields.PeriodicFieldDescent
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
import YangMills.Gibbs.TheLeastTorusLawUnderLatticeIsometriesProof
import YangMills.Gibbs.Reflection.RateConstantAndRateFunction
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
open Filter Set
open scoped ComplexOrder Matrix Topology

namespace YangMills.Construction.ReflectionPositivity.MirrorHyperplanes
open YangMills.Construction.InfiniteLattice
  (GaugeField AmbientSpace UnitLatticeSymmetry)
def sitePlaneAt (a : ℝ) (μ : Fin 4) : MirrorPair a where
  normal := basisVec μ
  height := 0
  admissible := Or.inl ⟨⟨μ, rfl⟩, 0, by norm_num⟩
def sitePlane : Fin 4 → UnitMirrorPair := sitePlaneAt 1
def siteReflect (μ : Fin 4) : UnitLatticeSymmetry := (sitePlane μ).reflect
theorem basisVec_dotProduct (μ : Fin 4) (x : AmbientSpace) : basisVec μ ⬝ᵥ x = x μ :=
  InfiniteLattice.BoxQuotient.coordVec_dotProduct μ x
theorem siteReflect_apply (μ : Fin 4) (x : AmbientSpace) : (siteReflect μ).toFun x = x - (2 * x μ) • basisVec μ := by
  change InfiniteLattice.hyperplaneReflect (basisVec μ) 0 x = _
  have h : basisVec μ ⬝ᵥ basisVec μ = 1 := by rw [basisVec_dotProduct]; simp [basisVec]
  rw [InfiniteLattice.hyperplaneReflect, basisVec_dotProduct, h]; congr 2; ring
end YangMills.Construction.ReflectionPositivity.MirrorHyperplanes

namespace YangMills.Construction.ReflectionPositivity.DirectionPictures
open YangMills.Construction.InfiniteLattice (GaugeField AmbientSpace UnitLatticeSymmetry latticeSubgroup)
open YangMills.Construction.ReflectionPositivity.MirrorHyperplanes (siteReflect)
theorem siteReflect_coord (l i : Fin 4) (x : AmbientSpace) :
    (siteReflect l).toFun x i = (if i = l then -1 else 1) * x i := by
  rw [MirrorHyperplanes.siteReflect_apply]
  rcases (open Classical in Decidable.em (i = l)) with rfl | h
  · simp [MirrorHyperplanes.basisVec]; ring
  · simp [MirrorHyperplanes.basisVec, h]
theorem siteReflect_involutive (l : Fin 4) : Function.Involutive (siteReflect l).toFun := fun x => by
  funext i; rw [siteReflect_coord, siteReflect_coord]
  split_ifs <;> ring
def siteReflectPerm (l : Fin 4) : Equiv.Perm AmbientSpace := (siteReflect_involutive l).toPerm
def axisReflectionGroup : Subgroup (Equiv.Perm AmbientSpace) := Subgroup.closure (Set.range siteReflectPerm)
/-- Every generator is its own inverse, so one reflection step suffices. -/
theorem axisReflectionGroup.induction {P : ∀ g, g ∈ axisReflectionGroup → Prop} (one : P 1 (one_mem _))
    (step : ∀ i g hg, P g hg → P (siteReflectPerm i * g) (mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hg))
    {g} (hg : g ∈ axisReflectionGroup) : P g hg := by
  refine Subgroup.closure_induction_left one ?_ ?_ hg
  all_goals
    rintro _ ⟨i, rfl⟩ y hy ih; exact step i y hy ih

theorem axisReflectionGroup_isometry {g : Equiv.Perm AmbientSpace} (hg : g ∈ axisReflectionGroup) (a : ℝ := 1) :
    (∀ x y, TorusMetric.euclidNormVec (g x - g y) = TorusMetric.euclidNormVec (x - y)) ∧
      g '' (latticeSubgroup a : Set AmbientSpace) = latticeSubgroup a := by
  induction hg using axisReflectionGroup.induction with
  | one => simp
  | step i g _ ih =>
    refine ⟨fun x y => ((siteReflect i).preservesDist _ _).trans (ih.1 x y), ?_⟩
    rw [Equiv.Perm.coe_mul, Set.image_comp, ih.2]; exact (MirrorHyperplanes.sitePlaneAt a i).reflect.image_eq

theorem exists_signs_of_mem_axisReflectionGroup {g : Equiv.Perm AmbientSpace} (hg : g ∈ axisReflectionGroup) :
    ∃ ε : Fin 4 → ℤˣ, ∀ x i, g x i = ((ε i : ℤ) : ℝ) * x i := by
  induction hg using axisReflectionGroup.induction with
  | one => exact ⟨1, fun x i => by simp⟩
  | step l g _ ih =>
    obtain ⟨ε, hε⟩ := ih
    refine ⟨fun i => if i = l then -ε i else ε i, fun x i => ?_⟩
    change (siteReflect l).toFun (g x) i = _; rw [siteReflect_coord, hε]
    by_cases h : i = l <;> simp [h]
instance : Finite axisReflectionGroup := by
  choose ε hε using fun g : axisReflectionGroup => exists_signs_of_mem_axisReflectionGroup g.2
  refine Finite.of_injective ε fun g h e => ?_
  exact Subtype.ext (Equiv.ext fun x => funext fun i => by rw [hε, hε, e])
end YangMills.Construction.ReflectionPositivity.DirectionPictures

namespace YangMills.Construction.ReflectionPositivity.LatticeAtSpacing
open YangMills.Construction.InfiniteLattice (AmbientSpace GaugeField LatticeSymmetry regionObservables
  shiftInvariantSigma IsPeriodicMeasure IsShiftInvariant scaledCube)
open YangMills.Construction.GibbsAtFixedSpacing (BorelProb continuousFns)
open YangMills.Construction.ReflectionPositivity.MirrorHyperplanes (MirrorPair basisVec
  IsReflectionPositiveAcross)
open YangMills.Construction.ReflectionPositivity.DirectionPictures (axisReflectionGroup)
variable {a : ℝ}
def reflectionPositiveSet (a : ℝ) : Set (BorelProb a) :=
  {ν | IsShiftInvariant ν.1 ∧ ∀ P : MirrorPair a, IsReflectionPositiveAcross ν.1 P}
def IsErgodicState (ν : BorelProb a) : Prop :=
  IsPeriodicMeasure ν.1 ∧ ∀ I : Set (GaugeField a), MeasurableSet[shiftInvariantSigma a] I → ν.1 I = 0 ∨ ν.1 I = 1
def coordinateMirror := MirrorHyperplanes.sitePlaneAt
def coordinateReflect (a : ℝ) (μ : Fin 4) : LatticeSymmetry a := (coordinateMirror a μ).reflect
theorem coordinateReflect_apply (a : ℝ) (μ : Fin 4) (x : AmbientSpace) :
    (coordinateReflect a μ).toFun x = x - (2 * x μ) • basisVec μ := MirrorHyperplanes.siteReflect_apply μ x
def axisReflectionSymmetry (a : ℝ) (γ : axisReflectionGroup) : LatticeSymmetry a :=
  let h := DirectionPictures.axisReflectionGroup_isometry γ.2 a
  ⟨γ.1, h.1, h.2⟩
end YangMills.Construction.ReflectionPositivity.LatticeAtSpacing

namespace YangMills.Construction.ReflectionPositivity.DirectionPictures
open InfiniteLattice (GaugeField LatticeSymmetry axisStep shift)
open LatticeAtSpacing (coordinateReflect axisReflectionSymmetry)
variable {a : ℝ}

abbrev axisReflectionGroup.toLatticeSymmetry (a : ℝ) (γ : axisReflectionGroup) :
    LatticeSymmetry a := axisReflectionSymmetry a γ

def CoarseStepsInverseSquare.axisReflectObs (γ : axisReflectionGroup) (A : GaugeField a → ℂ) : GaugeField a → ℂ :=
  (axisReflectionSymmetry a γ).actOn A

open CoarseStepsInverseSquare (axisReflectObs)

def scaledCubeVectorNormsSq (_ha : 0 < a) (m : Measure (GaugeField a)) (r : ℕ+) (A : GaugeField a → ℂ) : Set ℝ :=
  Set.range fun p : Fin 4 × axisReflectionGroup =>
    (∫ U, conj ((coordinateReflect a p.1).actOn (axisReflectObs p.2 A) U) *
      (shift ((2 * (r : ℕ)) • axisStep a p.1)).actOn (axisReflectObs p.2 A) U ∂m).re

def scaledCubeReflectionSize (ha : 0 < a) (m : Measure (GaugeField a)) (r : ℕ+) (A : GaugeField a → ℂ) : ℝ :=
  sSup (scaledCubeVectorNormsSq ha m r A)

theorem isGreatest_scaledCubeReflectionSize (ha : 0 < a) (m : Measure (GaugeField a)) (r : ℕ+) (A : GaugeField a → ℂ) :
    IsGreatest (scaledCubeVectorNormsSq ha m r A) (scaledCubeReflectionSize ha m r A) := by
  have hf : (scaledCubeVectorNormsSq ha m r A).Finite := Set.finite_range _
  exact ⟨(Set.range_nonempty _).csSup_mem hf, fun _ hs => le_csSup hf.bddAbove hs⟩

open InfiniteLattice (GaugeField LatticePoint scaledCube regionObservables shift)
open GibbsAtFixedSpacing (BorelProb linfNorm)
open LatticeAtSpacing (IsErgodicState reflectionPositiveSet coordinateReflect)
open SmearingFilter (spectralRateFn)
variable {a : ℝ}
noncomputable def reflCorr (ν : BorelProb a) (μ : Fin 4) (F G : GaugeField a → ℂ) : ℂ :=
  ν.integral fun U => conj ((coordinateReflect a μ).actOn F U) * G U

noncomputable def scaledCubeSeparation (r : ℕ+) (y : LatticePoint a) : ℝ :=
  linfNorm (y : InfiniteLattice.AmbientSpace) / a - 2 * (r : ℝ)

def singleLatticeInputs : Prop := ∀ (a : ℝ) (ha : 0 < a) (ν : BorelProb a), ν ∈ reflectionPositiveSet a →
    IsErgodicState ν → ∀ r : ℕ+, ∀ A ∈ regionObservables a (scaledCube a r), ∀ B ∈ regionObservables a
    (scaledCube a r), ∀ y : LatticePoint a, 1 ≤ scaledCubeSeparation r y → ‖(ν.integral fun U => conj (A U) *
    (shift y).actOn B U) - conj (ν.integral A) * ν.integral B‖ ≤ spectralRateFn ((r : ℝ) / scaledCubeSeparation r y) *
    scaledCubeReflectionSize ha ν.1 r A ^ (1 / 2 : ℝ) * scaledCubeReflectionSize ha ν.1 r B ^ (1 / 2 : ℝ)
end YangMills.Construction.ReflectionPositivity.DirectionPictures
