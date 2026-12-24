import YangMills.Polymers.Contours.LocalSharesAndCosts
import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.WeightedResponses
def unitGenerator : BlockAverages.imaginaryQuaternions := ⟨(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), rfl⟩
section Kernels
variable (a ρA : ℝ) (L u : ℕ) {n : ℕ}
def responseKernel [NeZero L] (b : TorusFields.TorusBond (n * L)) (c : TorusFields.TorusBond n) : ℝ :=
  ColdStepAtMirrorFrames.minimizerResponse (F := TorusFields.torusFrame L u n) a ρA
    (StepCosts.torusSiteInFrame (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).top c.1, c.2) unitGenerator
    (StepCosts.torusSiteInFrame (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).depth b.1) b.2
variable [NeZero n] [NeZero L]
def responseMap (A : TorusFields.TorusBond n → ℝ) : TorusFields.TorusBond (n * L) → ℝ :=
  fun b => ∑ c : TorusFields.TorusBond n, responseKernel a ρA L u b c * A c
def responseMapLinear (n : ℕ) [NeZero n] :
    (TorusFields.TorusBond n → ℝ) →ₗ[ℝ] (TorusFields.TorusBond (n * L) → ℝ) where
  toFun := responseMap a ρA L u
  map_add' _ _ := funext fun _ => by simp only [responseMap, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [responseMap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
end Kernels
section QuadraticForms
variable {m : ℕ}
def curl (A : TorusFields.TorusBond m → ℝ) (p : TorusFields.TorusPlaquette m) : ℝ :=
  A (p.1, p.2.1) + A (p.1 + TorusFields.unitStep m p.2.1, p.2.2) - A (p.1 + TorusFields.unitStep m p.2.2, p.2.1) - A (p.1, p.2.2)
theorem curl_add (A B : TorusFields.TorusBond m → ℝ) (p : TorusFields.TorusPlaquette m) :
    WeightedResponses.curl (A + B) p = WeightedResponses.curl A p + WeightedResponses.curl B p := by
  simp only [WeightedResponses.curl, Pi.add_apply]; ring
theorem curl_smul (τ : ℝ) (A : TorusFields.TorusBond m → ℝ) (p : TorusFields.TorusPlaquette m) :
    curl (τ • A) p = τ * curl A p := by simp only [curl, Pi.smul_apply, smul_eq_mul]; ring
def curlAtLinear (p : TorusFields.TorusPlaquette m) : (TorusFields.TorusBond m → ℝ) →ₗ[ℝ] ℝ where
  toFun A := curl A p
  map_add' A B := curl_add A B p
  map_smul' c A := curl_smul c A p
theorem curl_sub (A B : TorusFields.TorusBond m → ℝ) (p : TorusFields.TorusPlaquette m) :
    curl (A - B) p = curl A p - curl B p := (curlAtLinear p).map_sub A B
variable [NeZero m]
def maxwellKernel (a : ℝ) (L u : ℕ) (b b' : TorusFields.TorusBond m) : ℝ :=
  TorusFields.mixedDeriv (TorusFields.actionAtLevel a L u Finset.univ) (TorusFields.trivialField m) ![b, b']
    ![unitGenerator, unitGenerator]
def maxwellForm (a : ℝ) (L u : ℕ) (A A' : TorusFields.TorusBond m → ℝ) : ℝ :=
  ∑ b : TorusFields.TorusBond m, ∑ b' : TorusFields.TorusBond m, A b * maxwellKernel a L u b b' * A' b'
end QuadraticForms
-- Step Hessian
variable (a ρA : ℝ) (L u n : ℕ)
open Classical in
def pairCoordinates
    (b b' : ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L u n)))) (s s' : ℝ) :
    (TorusFields.torusFrame L u n).Site (TorusFields.torusFrame L u n).depth → Fin 4 → BlockAverages.imaginaryQuaternions :=
  fun x i => (if (x, i) = b.1 then s else 0) • unitGenerator + (if (x, i) = b'.1 then s' else 0) • unitGenerator
def trivialHessian :
    Matrix ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L u n)))
      ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L u n))) ℝ :=
  fun b b' => deriv (fun s => deriv (fun s' => ColdStepAtMirrorFrames.chartedEnergy a (pairCoordinates L u n b b' s s')
    (ColdStepAtMirrorFrames.uniformField (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).top)) 0) 0
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.MomentMethod
def bareMaxwellFormStatement : Prop := ∀ (a : ℝ) (L m : ℕ) [NeZero m] (A A' : TorusFields.TorusBond m → ℝ),
    WeightedResponses.maxwellForm a L 0 A A' = ∑ p ∈ TorusFields.plaquettesIn
    (Finset.univ : Finset (TorusFields.TorusSite m)), WeightedResponses.curl A p * WeightedResponses.curl A' p
end YangMills.Construction.MomentMethod
end
