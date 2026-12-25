import Solution.BlockAverages.ContourMeans
import Solution.ConstantLinks.RankProfile
set_option autoImplicit false
noncomputable section
namespace YangMills.GaugeGroups
open Construction TorusFields TorusContours
namespace GaugeDatum
variable (D : GaugeDatum)

def projectedLink (X : D.TraceMatrix) : D.G := (nearestPoint_mem_groupSet (D := D) X).choose

theorem toSpace_projectedLink (X : D.TraceMatrix) :
    D.toSpace (D.projectedLink X) = D.nearestPoint X :=
  (nearestPoint_mem_groupSet (D := D) X).choose_spec

theorem toSpace_pow (u : D.G) (L : ℕ) : D.toSpace (u ^ L) = D.toSpace u ^ L :=
  map_pow (show D.G →* D.TraceMatrix from
    { toFun := D.toSpace, map_one' := rfl, map_mul' := fun _ _ => rfl }) u L

end GaugeDatum

namespace SimpleModel
variable (S : SimpleModel) {L : ℕ}

/-- Restrict the contour average to spatially constant fields. Projection
of each input extends the map to a neighbourhood of the identity. -/
def axisMean (L : ℕ) (X : Fin 4 → S.D.TraceMatrix) (i : Fin 4) : S.D.TraceMatrix :=
  S.plainMean (n := 1) L (fun _ j => S.D.projectedLink (X j)) (0,i)

def axisStep (L : ℕ) (X : Fin 4 → S.D.TraceMatrix) (i : Fin 4) : S.D.TraceMatrix :=
  S.D.nearestPoint (S.axisMean L X i)

theorem axisMean_single (hL : Odd L) (i : Fin 4) (X : Fin 4 → S.D.TraceMatrix)
    (h : ∀ j, j ≠ i → X j = 1) (j : Fin 4) : S.axisMean L X j = S.D.toSpace (S.D.projectedLink (X j) ^ L) := by
  let U := fun k => S.D.projectedLink (X k)
  have hone (k) (hk : k ≠ i) : U k = 1 := by
    apply GaugeDatum.ExponentialLocalCharts.toSpace_injective
    rw [show S.D.toSpace (U k) = S.D.nearestPoint (X k) from S.D.toSpace_projectedLink _,
      h k hk, S.D.nearestPoint_one]
    rfl
  have hc (k l) : Commute (U k) (U l) := by
    by_cases hk : k = i
    · by_cases hl : l = i
      · rw [hk, hl]
      · rw [hone l hl]; exact Commute.one_right _
    · rw [hone k hk]; exact Commute.one_left _
  have he (e) : S.D.orientedTransport (fun b : TorusBond (1*L) => U b.2)
      (contourWord L (0 : TorusSite 1) j e) = U j ^ L :=
    S.D.orientedTransport_homogeneous (n := 1) (L := L) (X := fun b => U b.2)
      (fun _ => rfl) hc (0,j) e
  change (∑ e ∈ contourIndex L, contourWeight L • S.D.toSpace
    (S.D.orientedTransport (fun b : TorusBond (1*L) => U b.2) (contourWord L 0 j e))) = S.D.toSpace (U j ^ L)
  simp only [he, ← Finset.sum_smul, ResponseInTheExpansion.SingleColourFields.sum_contourWeight hL, one_smul]

theorem axisMean_one (hL : Odd L) : S.axisMean L 1 = 1 := by
  funext i
  rw [S.axisMean_single hL i 1 (fun _ _ => rfl)]
  simp only [S.D.toSpace_pow, S.D.toSpace_projectedLink, Pi.one_apply, S.D.nearestPoint_one, one_pow]

theorem axisStep_single (hL : Odd L) (i : Fin 4) (X : Fin 4 → S.D.TraceMatrix)
    (h : ∀ j, j ≠ i → X j = 1) (j : Fin 4) : S.axisStep L X j = (S.D.nearestPoint (X j)) ^ L := by
  rw [axisStep, S.axisMean_single hL i X h]
  let u := S.D.projectedLink (X j) ^ L
  have hu : S.D.toSpace u ∈ S.D.groupSet := ⟨u, rfl⟩
  have hz : S.D.distToGroup (S.D.toSpace u) = 0 := Metric.infDist_zero_of_mem hu
  have he := (GaugeDatum.norm_sub_eq_distToGroup_iff (hz.trans_lt S.D.reach_pos) hu).mp
    (by rw [sub_self, norm_zero, hz])
  exact he.symm.trans ((S.D.toSpace_pow _ L).trans (congrArg (· ^ L) (S.D.toSpace_projectedLink _)))

end SimpleModel
end YangMills.GaugeGroups
end

noncomputable section
namespace YangMills.GaugeGroups.SimpleModel
open Filter GaugeDatum NormalizingIntegral Construction.Tower HelixRank
variable (S : SimpleModel) {L : ℕ}
local notation "AX" => Fin 4 → S.D.TraceMatrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def axisProfile (L : ℕ) (u : E → AX) : ℕ → E → AX
  | 0 => u
  | j+1 => fun p => S.axisStep L (axisProfile L u j ((L:ℝ)⁻¹ • p))

theorem axisProfile_zero (hL : Odd L) {u : E → AX} (h₀ : u 0 = 1) (m : ℕ) : S.axisProfile L u m 0 = 1 := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    change S.axisStep L (S.axisProfile L u m ((L:ℝ)⁻¹ • (0:E))) = 1; rw [smul_zero, ih]
    funext q; rw [axisStep, S.axisMean_one hL]
    exact S.D.nearestPoint_one

end YangMills.GaugeGroups.SimpleModel
end

namespace YangMills.GaugeGroups.SimpleModel
open Filter HelixRank
variable (S : SimpleModel) {L : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "AX" => Fin 4 → S.D.TraceMatrix

end YangMills.GaugeGroups.SimpleModel

noncomputable section
namespace YangMills.GaugeGroups.SimpleModel
open HelixRank
variable (S : SimpleModel) (x y : S.D.traceLieAlgebra)

/-- The constant field used to test two directions of the plaquette.
The scale is supplied by the argument of the profile. -/
def axisLinks (p : Plane) (i : Fin 4) : S.D.G :=
  if i = 0 then S.curve x p.1 else if i = 1 then S.curve y p.2 else 1

def axisInput (p : Plane) : Fin 4 → S.D.TraceMatrix := S.D.toSpace ∘ S.axisLinks x y p

theorem axisInput_zero : S.axisInput x y 0 = 1 := by
  funext i
  simp only [axisInput, Function.comp_apply, axisLinks, Prod.fst_zero, Prod.snd_zero, S.curve_zero, ite_self]
  rfl

end YangMills.GaugeGroups.SimpleModel
end
