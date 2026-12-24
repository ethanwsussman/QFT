import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace YangMills.Construction
open Matrices
namespace PeriodicLattice
variable {L m : ℕ} {j : ℤ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
def smearedObservable (f : FourTorus L m → E) (U : Bond L m j → ComplexMatrix2) : E :=
  ∑ᶠ p : Plaquette L m j, plaquetteCost U p • f p.barycenter
end PeriodicLattice
namespace TestFunctions
open TorusMetric PeriodicLattice
section Norms
variable {X E : Type*}
def IsBoundedFun [Norm E] (f : X → E) : Prop := ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
def uniformNorm [Norm E] (f : X → E) : ℝ := ⨆ x, ‖f x‖
def euclidDistR4 (x y : Fin 4 → ℝ) : ℝ := euclidNormVec (x - y)
variable [NormedAddCommGroup E]
def IsLipschitzFor (d : X → X → ℝ) (f : X → E) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ C * d x y
def bestLipschitzConstant (d : X → X → ℝ) (f : X → E) : ℝ := sInf {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ C * d x y}
def lipConstR4 (f : (Fin 4 → ℝ) → E) : ℝ := bestLipschitzConstant euclidDistR4 f
def sharpNormR4 (M : ℝ) (f : (Fin 4 → ℝ) → E) : ℝ := max (uniformNorm f) (40 * M * lipConstR4 f)
/-- The feasible constants form a closed set, so the infimum works
even when the two arguments have zero distance. -/
theorem IsLipschitzFor.bound {d : X → X → ℝ} {f : X → E} (hf : IsLipschitzFor d f) :
    ∀ x y, ‖f x - f y‖ ≤ bestLipschitzConstant d f * d x y := by
  let C := {c : ℝ | 0 ≤ c ∧ ∀ x y, ‖f x - f y‖ ≤ c * d x y}
  intro x y
  have hc : IsClosed {c : ℝ | ‖f x - f y‖ ≤ c * d x y} :=
    isClosed_le continuous_const (continuous_id.mul continuous_const)
  exact closure_minimal (s := C) (fun _ h => h.2 x y) hc (csInf_mem_closure hf ⟨0, fun _ h => h.1⟩)
namespace Seminorm

theorem uniformNorm_nonneg {X E : Type*} [NormedAddCommGroup E] (f : X → E) : 0 ≤ uniformNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_le_uniformNorm {X E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : IsBoundedFun f) (x : X) : ‖f x‖ ≤ uniformNorm f := by
  obtain ⟨C, hC⟩ := hf
  exact le_ciSup (f := fun y => ‖f y‖) ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ x

variable {X E : Type*} [NormedAddCommGroup E] {d : X → X → ℝ}

theorem bestLip_nonneg (f : X → E) : 0 ≤ bestLipschitzConstant d f := Real.sInf_nonneg fun _ hC => hC.1

theorem bestLip_le {f : X → E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y, ‖f x - f y‖ ≤ C * d x y) :
    bestLipschitzConstant d f ≤ C := csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hC, h⟩

/-- Multiplying by a scalar cutoff bounded by one preserves the uniform bound and adds one Lipschitz term. -/
theorem cutoff_bounds {X F : Type*} [Nonempty X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : X → X → ℝ} {χ : X → ℝ} {K : ℝ} (hK : 0 ≤ K) (hχ : ∀ x, |χ x| ≤ 1) (hχK : ∀ x y, |χ x - χ y| ≤ K * d x y)
    {f : X → F} (hb : IsBoundedFun f) (hl : IsLipschitzFor d f) :
    IsLipschitzFor d (fun x => χ x • f x) ∧ uniformNorm (fun x => χ x • f x) ≤ uniformNorm f ∧
      bestLipschitzConstant d (fun x => χ x • f x) ≤ bestLipschitzConstant d f + K * uniformNorm f := by
  have hs := uniformNorm_nonneg f
  have hc := add_nonneg (bestLip_nonneg (d := d) f) (mul_nonneg hK hs)
  have hbound (x y : X) : ‖χ x • f x - χ y • f y‖ ≤ (bestLipschitzConstant d f + K * uniformNorm f) * d x y := by
    have he : χ x • f x - χ y • f y = χ x • (f x - f y) + (χ x - χ y) • f y := by rw [smul_sub, sub_smul]; abel
    rw [he, add_mul]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (hl.bound x y)
    · rw [norm_smul, Real.norm_eq_abs]
      calc |χ x - χ y| * ‖f y‖ ≤ (K * d x y) * uniformNorm f :=
            mul_le_mul (hχK x y) (norm_le_uniformNorm hb y) (norm_nonneg _) ((abs_nonneg _).trans (hχK x y))
        _ = _ := by ring
  refine ⟨⟨_, hc, hbound⟩, ciSup_le fun x => ?_, bestLip_le hc hbound⟩; rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (norm_le_uniformNorm hb x)

end Seminorm

variable [NormedSpace ℝ E]
def IsC1R4 (f : (Fin 4 → ℝ) → E) : Prop := ContDiff ℝ 1 f
def partialDerivR4 (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  deriv (fun t : ℝ => f (x + t • Pi.single μ (1 : ℝ))) 0
def c1NormR4 (f : (Fin 4 → ℝ) → E) : ℝ := max (uniformNorm f) (⨆ μ : Fin 4, uniformNorm (partialDerivR4 μ f))
end Norms
def closedBallR4 (x : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) := {y | euclidNormVec (y - x) ≤ r}
def setDistR4 (A B : Set (Fin 4 → ℝ)) : ℝ≥0∞ := ⨅ a ∈ A, ⨅ b ∈ B, ENNReal.ofReal (euclidNormVec (a - b))
section Separation
variable {E : Type*} [Zero E] {n : ℕ}
def HasSeparatedSupportsR4 (f : Fin n → (Fin 4 → ℝ) → E) (d : ℝ) : Prop :=
  0 < d ∧ ∀ i k, i ≠ k → ENNReal.ofReal d ≤ setDistR4 (tsupport (f i)) (tsupport (f k))
end Separation
def injectiveTuples (Y : Type*) (n : ℕ) : Set (Fin n → Y) := {y | Function.Injective y}
theorem torusProj_surjective (ℓ : ℝ) : Function.Surjective (torusProj ℓ) := fun x => by
  choose v hv using fun μ => QuotientAddGroup.mk_surjective (x μ)
  exact ⟨v, funext hv⟩
def liftPoint {ℓ : ℝ} (x : Torus4 ℓ) : Fin 4 → ℝ := Function.surjInv (torusProj_surjective ℓ) x
theorem torusProj_liftPoint {ℓ : ℝ} (x : Torus4 ℓ) : torusProj ℓ (liftPoint x) = x := Function.surjInv_eq _ x
def latticeTranslate (ℓ : ℝ) (k : Fin 4 → ℤ) : Fin 4 → ℝ := fun μ => ℓ * (k μ : ℝ)
theorem latticeTranslate_add (ℓ : ℝ) (k k' : Fin 4 → ℤ) :
    latticeTranslate ℓ (k + k') = latticeTranslate ℓ k + latticeTranslate ℓ k' := funext fun μ => by
  simp [latticeTranslate, mul_add]
theorem torusProj_add_latticeTranslate (ℓ : ℝ) (v : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    torusProj ℓ (v + latticeTranslate ℓ k) = torusProj ℓ v := funext fun μ => by
  suffices hz : ((ℓ * (k μ : ℝ) : ℝ) : AddCircle ℓ) = 0 by simp [torusProj, latticeTranslate, hz]
  · rw [AddCircle.coe_eq_zero_iff]; exact ⟨k μ, by simp [mul_comm]⟩
theorem torusProj_eq_iff_sub_eq_translate (ℓ : ℝ) (v w : Fin 4 → ℝ) :
    torusProj ℓ v = torusProj ℓ w ↔ ∃ k, v - w = latticeTranslate ℓ k := by
  rw [TorusMetric.torusProj_eq_iff_periods]
  refine exists_congr fun k => ?_; rw [funext_iff]
  exact forall_congr' fun μ => by
    change (v μ - w μ = (k μ : ℝ) * ℓ) ↔ (v μ - w μ = ℓ * (k μ : ℝ)); rw [mul_comm ℓ]
theorem exists_latticeTranslate_of_torusProj_eq {ℓ : ℝ} {v w : Fin 4 → ℝ}
    (h : torusProj ℓ v = torusProj ℓ w) : ∃ k, v = w + latticeTranslate ℓ k := by
  obtain ⟨k, hk⟩ := (torusProj_eq_iff_sub_eq_translate ℓ v w).1 h
  exact ⟨k, by rw [← hk]; abel⟩
section Periodization
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
def periodicSum (ℓ : ℝ) (f : (Fin 4 → ℝ) → E) (v : Fin 4 → ℝ) : E := ∑' k : Fin 4 → ℤ, f (v + latticeTranslate ℓ k)
theorem periodicSum_add_latticeTranslate (ℓ : ℝ) (f : (Fin 4 → ℝ) → E) (v : Fin 4 → ℝ)
    (k : Fin 4 → ℤ) : periodicSum ℓ f (v + latticeTranslate ℓ k) = periodicSum ℓ f v := by
  unfold periodicSum; rw [← (Equiv.addRight k).tsum_eq (fun c => f (v + latticeTranslate ℓ c))]
  refine tsum_congr fun c => ?_; simp only [Equiv.coe_addRight, latticeTranslate_add]
  congr 1; abel
def periodize (ℓ : ℝ) (f : (Fin 4 → ℝ) → E) : Torus4 ℓ → E := fun x => periodicSum ℓ f (liftPoint x)
theorem periodize_torusProj (ℓ : ℝ) (f : (Fin 4 → ℝ) → E) (v : Fin 4 → ℝ) :
    periodize ℓ f (torusProj ℓ v) = periodicSum ℓ f v := by
  obtain ⟨k, hk⟩ := exists_latticeTranslate_of_torusProj_eq (torusProj_liftPoint (torusProj ℓ v))
  rw [periodize, hk, periodicSum_add_latticeTranslate]
end Periodization

section Kernel
variable {𝕜 : Type*} [RCLike 𝕜]
def inverseEighthKernel (f h : (Fin 4 → ℝ) → 𝕜) : 𝕜 := ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ),
    f z.1 * h z.2 * ((euclidNormVec (z.1 - z.2) ^ (-8 : ℤ) : ℝ) : 𝕜)
end Kernel
end TestFunctions
end YangMills.Construction
