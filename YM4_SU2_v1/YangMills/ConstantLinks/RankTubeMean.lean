import YangMills.Flow.Towers.SiteAverageOnASideProof
import YangMills.ConstantLinks.QuietOrbitBase
import YangMills.ConstantLinks.WilsonSignals

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped Matrix.Norms.L2Operator
open Tower Matrices Filter Topology HelixRank
variable {L n k j : ℕ}

section
open scoped Classical
section
open Finset TheStatementsProvedTogether PeriodicLattice SideVertexSmoothingBound
variable {D : ℝ} {c : Fin 3 → Fin 3 → ℝ}

/-! Weighted Euclidean site coordinates. The ratio of coarse to fine
normalization is L². Combining the two Schur bounds cancels this factor
exactly, including for the flat identity-colour matrix. -/
abbrev Idx (L n k j : ℕ) := Fin 3 × Vertex L n k j

def bound (c : Fin 3 → Fin 3 → ℝ) (u : Idx L n k (j+1)) (v : Idx L n k j) :=
  c u.1 v.1 * (L:ℝ)^2 * blockMajorant L n k j u.2 v.2

theorem weight_cost (hL : Conventions.IsAdmissibleBlockingFactor L) (D : ℝ) :
    D*(L:ℝ)^2 * (D*(L:ℝ)^2 * (L:ℝ)^(-4:ℤ)) ≤ D^2 := by
  calc
    _ = D^2 * ((L:ℝ)^4 * (L:ℝ)^(-4:ℤ)) := by ring
    _ ≤ D^2 := by rw [block_volume_cancel hL.pos,mul_one]

theorem row_cost [Fintype (Vertex L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (hd : ∀ a, ∑ b, c a b ≤ D) (u : Idx L n k (j+1)) : ∑ v : Idx L n k j, bound c u v ≤ D*(L:ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [bound, ← mul_sum, blockMajorant_row hL.pos (tower_block_structure L n k j hL hn hj), mul_one]
  rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)

theorem col_cost [Fintype (Vertex L n k (j+1))] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) (hd : ∀ b, ∑ a, c a b ≤ D) (v : Idx L n k j) :
    ∑ u : Idx L n k (j+1), bound c u v ≤ D*(L:ℝ)^2 * (L:ℝ)^(-4:ℤ) := by
  rw [Fintype.sum_prod_type]
  simp only [bound, ← mul_sum, blockMajorant_column (tower_block_structure L n k j hL hn hj)]
  rw [← sum_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)) (by positivity)

/-! The Pauli matrix of the adjoint cube in weighted orthonormal coordinates,
including its description on every basis vector. -/
def pauli (a : Fin 3) : ComplexMatrix2 →L[ℝ] ℂ := ((pauliCoeff a).restrictScalars ℝ).toContinuousLinearMap

def unitSite (v : Idx L n k j) (x : Vertex L n k j) : ComplexMatrix2 :=
  open Classical in if x = v.2 then ComplexMatrix2.pauliFamily v.1 else 0

def cubeOp (V : Tower.Edge L n k j → ComplexMatrix2) : Matrix (Idx L n k (j+1)) (Idx L n k j) ℂ :=
  open Classical in Matrix.of fun u v =>
    if v.2 ∈ sitesInBlock (levelDepth k j) u.2 then
      ((L:ℝ)^2 * (L:ℝ)^(-4:ℤ)) • pauli u.1 (ComplexMatrix2.conjugateBy (anchorMeanContourHolonomy V u.2 v.2)
          (ComplexMatrix2.pauliFamily v.1))
    else 0

theorem cubeOp_eq (V : Tower.Edge L n k j → ComplexMatrix2) (u : Idx L n k (j+1))
    (v : Idx L n k j) : cubeOp V u v = (L:ℝ)^2 • pauli u.1 (adjointCubeAverage V (unitSite v) u.2) := by
  rw [adjointCubeAverage, finsum_eq_single _ v.2]
  · by_cases hv : v.2 ∈ sitesInBlock (levelDepth k j) u.2
    · rw [inverseFourthPowerWeight,Complex.coe_smul,map_smul,smul_smul]; simp [cubeOp,hv,unitSite]
    · simp [cubeOp,hv]
  · intro x hx; simp [unitSite,hx,ComplexMatrix2.conjugateBy]

def δ (a b : Fin 3) : ℝ := if a = b then 1 else 0

theorem flat_cube_entry (u : Idx L n k (j+1)) (v : Idx L n k j) :
    cubeOp (trivialField L n k j) u v = ↑(bound δ u v) := by
  have he : pauli u.1 (ComplexMatrix2.pauliFamily v.1) = if u.1 = v.1 then 1 else 0 :=
    PauliCoefficients.of_family _ _
  by_cases hv : v.2 ∈ sitesInBlock (levelDepth k j) u.2
  · simp only [cubeOp,Matrix.of_apply,if_pos hv,trivialField,TrivialFieldProof.contour_one, ComplexMatrix2.conjugateBy,
      one_mul,inv_one,mul_one,he,bound,blockMajorant,δ]
    split <;> simp [Complex.real_smul]
  · simp [cubeOp,hv,bound,blockMajorant]

/-! The same Schur bounds control both one cube average and the
average of the translated cubes in a crossing. -/
theorem flat_cost [Fintype (Vertex L n k j)] [Fintype (Vertex L n k (j+1))]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) : ∃ R S : ℝ, 0 ≤ R ∧ R*S ≤ 1^2 ∧
    (∀ u, ∑ v, ‖cubeOp (trivialField L n k j) u v‖ ≤ R) ∧ (∀ v, ∑ u, ‖cubeOp (trivialField L n k j) u v‖ ≤ S) := by
  have he (u : Idx L n k (j+1)) (v : Idx L n k j) : ‖cubeOp (trivialField L n k j) u v‖ = bound δ u v := by
    rw [flat_cube_entry,Complex.norm_real,Real.norm_eq_abs]; unfold bound δ blockMajorant
    split_ifs <;> exact abs_of_nonneg (by positivity)
  refine ⟨_,_,by positivity,weight_cost hL 1,?_,?_⟩
  · simp only [he]; exact row_cost hL hn hj (by simp [δ])
  · simp only [he]; exact col_cost hL hn hj (by simp [δ])
end

section
open Matrix PeriodicLattice
variable [Fintype (Vertex L n k j)] {B : Vertex L n k j → ComplexMatrix2}

/-! Identification of the weighted matrix with the adjoint cube operation
on any traceless field. No positivity or small-field hypothesis is needed. -/
theorem cube_traceless (V : Tower.Edge L n k j → ComplexMatrix2) (hb : ∀ x, B x ∈ ComplexMatrix2.traceless)
    (y : Vertex L n k (j+1)) : adjointCubeAverage V B y ∈ ComplexMatrix2.traceless := by
  have hs : (sitesInBlock (levelDepth k j) y).Finite := Set.toFinite _
  rw [adjointCubeAverage,finsum_mem_eq_finite_toFinset_sum _ hs]
  exact ComplexMatrix2.traceless.smul_mem _ (Submodule.sum_mem _ fun x _ =>
    ComplexMatrix2.conjugateByLinear_mem_traceless _ _ (hb x))

theorem sum_pauli (hb : ∀ x, B x ∈ ComplexMatrix2.traceless) :
    B = ∑ v : Idx L n k j, toPauliCoeffs B v • unitSite v := funext fun x => by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply,Pi.smul_apply,unitSite,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,toPauliCoeffs]
  exact eq_sum_pauliCoeff_smul_of_traceless (hb x)

theorem cube_action (V : Tower.Edge L n k j → ComplexMatrix2) (hb : ∀ x, B x ∈ ComplexMatrix2.traceless) :
    cubeOp V *ᵥ toPauliCoeffs B = (L:ℝ)^2 • toPauliCoeffs (adjointCubeAverage V B) := funext fun u => by
  have he : adjointCubeAverage V B u.2 = ∑ v, toPauliCoeffs B v • adjointCubeAverage V (unitSite v) u.2 := by
    have hs : (sitesInBlock (levelDepth k j) u.2).Finite := Set.toFinite _
    conv_lhs => rw [sum_pauli hb]
    simp only [adjointCubeAverage,finsum_mem_eq_finite_toFinset_sum _ hs,Finset.sum_apply,
      Pi.smul_apply,ComplexMatrix2.conjugateBy,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
      Matrix.smul_mul,Finset.smul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  change _ = (L:ℝ)^2 • pauliCoeff u.1 (adjointCubeAverage V B u.2); rw [he,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_; change cubeOp V u v * toPauliCoeffs B v = _
  rw [cubeOp_eq,map_smul,smul_eq_mul,mul_comm,mul_smul_comm]; rfl
end

variable [∀ j, Fintype (Vertex L n k j)] [∀ j, DecidableEq (Idx L n k j)]

/-- The product of weighted adjoint averages sampled in mesh units. -/
def cubeProduct (V : ∀ j, Plane → Tower.Edge L n k j → ComplexMatrix2) :
    ∀ j, Plane → Matrix (Idx L n k j) (Idx L n k 0) ℂ
  | 0, _ => 1
  | j+1, p => cubeOp (V j (meshAt L k j • p)) * cubeProduct V j p
end

open TheStatementsProvedTogether

/-! The two actual link recursions have the regularity and normalization
required at the base point. Only the local derivative data remain. -/
abbrev LinksAt (L n k j : ℕ) := Tower.Edge L n k j → ComplexMatrix2

def physical (L n k j : ℕ) (p : Plane) : LinksAt L n k j :=
  meanIterate (Helix.links L n k ((meshAt L k j)⁻¹ * p.1) ((meshAt L k j)⁻¹ * p.2)) j

theorem physical_apply (hL : Conventions.IsAdmissibleBlockingFactor L) (j : ℕ) (p : Plane) :
    physical L n k j (meshAt L k j • p) = meanIterate (Helix.links L n k p.1 p.2) j := by
  simp [physical,smul_eq_mul,inv_mul_cancel_left₀ (meshAt_pos_of_pos hL.pos k j).ne']

theorem physical_lim (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (j : ℕ) (hj : j ≤ k) :
    Tendsto (physical L n k j) (𝓝 0) (𝓝[fieldSpace L n k j] (fun _ => 1)) := by
  let scale (p : Plane) := ((meshAt L k j)⁻¹ * p.1, (meshAt L k j)⁻¹ * p.2)
  have hs : Tendsto scale (𝓝 0) (𝓝 0) := by
    have hc : Continuous scale := by unfold scale; fun_prop
    simpa [scale] using! hc.tendsto 0
  have ht := (Quiet.tendsto_links (k := k) hL hn).comp hs; exact ((Quiet.regular (k := k) hL hn).1 j hj).comp ht

theorem physical_zero (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {j : ℕ} (hj : j ≤ k) : physical L n k j 0 = 1 := by
  simp only [physical,Prod.fst_zero,Prod.snd_zero,mul_zero,Quiet.links_zero]
  exact normalized_mean_deriv_at_one.level hL hn _ hj

theorem physical_forward (hL : Conventions.IsAdmissibleBlockingFactor L) {j : ℕ} (hj : j < k) (p : Plane)
    (x : Vertex L n k (j+1)) (μ : Fin 4) : physical L n k (j+1) p (PeriodicLattice.Bond.forwardFrom x μ) =
    normalizedMean (physical L n k j ((L:ℝ)⁻¹ • p)) (PeriodicLattice.Bond.forwardFrom x μ) := by
  have h : meshAt L k (j+1) = (L:ℝ) * meshAt L k j := by
    rw [meshAt_eq_pow_mul_of_le hL.pos (Nat.le_succ j), show j.succ - j = 1 by omega, pow_one]
  simp only [physical,h,mul_inv_rev,Prod.smul_fst,Prod.smul_snd, smul_eq_mul,mul_assoc]
  exact Helix.quiet_forward hj _ _ x μ

open PeriodicLattice Helix
local notation "M" => ComplexMatrix2

/-! Correct a smooth extension on the four constant directions by subtracting
its separate one-axis errors. These vanish on physical fields. The corrected
extension has derivative L times the identity on the full ambient space. -/
abbrev AxisInput := Fin 4 → M
def axisSet : Set AxisInput := {v | ∀ μ, v μ ∈ compactGaugeGroup}

def sampleLinks (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) (v : AxisInput) : Tower.Edge L n k j → M :=
  fieldOfPositiveValues fun c => v ((axisIndex hL hj).symm c).1

private def isolate (i : Fin 4) (v : AxisInput) := singleAxis i (v i)

@[simp] private theorem isolate_one (i : Fin 4) : isolate i 1 = 1 := by funext j; simp [isolate,singleAxis]

private theorem isolate_smooth (i : Fin 4) : ContDiffAt ℝ 5 (isolate i) 1 := by
  refine contDiffAt_pi.mpr fun j => ?_; by_cases h : j = i
  · simp only [isolate,singleAxis,if_pos h]; exact contDiffAt_apply ℝ (fun _ => M) i _
  · simp only [isolate,singleAxis,if_neg h]; exact contDiffAt_const

theorem correct_axes {f : AxisInput → AxisInput} (hg : ContDiffAt ℝ 5 f 1)
    (ha : ∀ i v, v ∈ axisSet → f (isolate i v) = (isolate i v)^L) :
    ∃ F : AxisInput → AxisInput, ContDiffAt ℝ 5 F 1 ∧ f =ᶠ[𝓝[axisSet] 1] F ∧ ∀ u, fderiv ℝ F 1 u = L • u := by
  let d (v : AxisInput) := f v - v^L
  let F (v : AxisInput) := f v - ∑ i, d (isolate i v)
  have h₀ : d 1 = 0 := by
    have hv : (1:AxisInput) ∈ axisSet := fun _ => one_mem _; simpa [d] using sub_eq_zero.mpr (ha 0 1 hv)
  have hs : ContDiffAt ℝ 5 F 1 := by
    have hd : ContDiffAt ℝ 5 d 1 := hg.sub (contDiffAt_id.pow L)
    exact hg.sub (ContDiffAt.sum (fun i _ => (show ContDiffAt ℝ 5 d (isolate i 1) by
      rw [isolate_one]; exact hd).comp 1 (isolate_smooth i)))
  refine ⟨F,hs,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have hd (i) : d (isolate i v) = 0 := sub_eq_zero.mpr (ha i v hv); simp [F,hd]
  intro u
  have h (i : Fin 4) : fderiv ℝ F 1 (Pi.single i (u i)) = L • Pi.single i (u i) := by
    let z : AxisInput := Pi.single i (u i)
    have hu := (hs.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt z; unfold HasLineDerivAt at hu
    have hpow : HasDerivAt (fun t : ℝ => ((1:AxisInput) + t • z)^L) (L • z) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add (1:AxisInput)).fun_pow' L
    refine hu.unique (hpow.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    let v : AxisInput := 1 + t • z
    have hi : isolate i v = v := by funext j; by_cases h : j = i <;> simp [isolate,singleAxis,v,z,h]
    have hj (j : Fin 4) (_ : j ∈ Finset.univ) (h : j ≠ i) : d (isolate j v) = 0 := by
      have : isolate j v = 1 := by funext a; simp [isolate,singleAxis,v,z,h]
      rw [this,h₀]
    change f v - ∑ j, d (isolate j v) = v^L
    rw [Finset.sum_eq_single i hj (by simp),hi]; exact sub_sub_cancel _ _
  rw [← Finset.univ_sum_single u,map_sum,Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => h i

noncomputable def actAt (U : LinksAt L n k 0) (j : ℕ) :
    (Vertex L n k 0 → ComplexMatrix2) → Vertex L n k j → ComplexMatrix2 := composedCubeAverage (quietPoint U) j

end YangMills.Construction.RunningCouplingSlope.RankTransport

namespace YangMills.Construction.RunningCouplingSlope.Helix.Tube
open Tower PeriodicLattice Matrices RankTransport TheStatementsProvedTogether BlockPaths
variable {L n k j : ℕ}
local notation "M" => ComplexMatrix2
local notation "D" => Fin 4 → ℤ
local notation "d" => levelDepth k j

/-! A local comparison principle for contour perturbations in two windows.
The bound is measured in units of a single fine link. -/
noncomputable def nearOrigin (r : ℤ) (z : D) := ∀ μ, |z μ| ≤ r

theorem near_finite (L r : ℕ) : Set.Finite {z | nearOrigin ((r:ℤ)*L) z} := by
  exact (Set.Finite.pi' fun _ : Fin 4 => Set.finite_Icc (-((r:ℤ)*L)) ((r:ℤ)*L)).subset fun _ hz μ => abs_le.mp (hz μ)

theorem nearOrigin.from_box {p : D} (hp : p ∈ blockIndexBox L) : nearOrigin L p := by
  intro μ; have := hp μ
  unfold centreToFaceSteps at this; rw [abs_eq_max_neg]; omega

theorem nearOrigin.add {p q : D} {r s : ℤ} (h : nearOrigin r p) (g : nearOrigin s q) :
    nearOrigin (r+s) (p+q) := fun μ => (abs_add_le _ _).trans (add_le_add (h μ) (g μ))

theorem nearOrigin.step (μ : Fin 4) {a : ℤ} (ha : |a| ≤ L) : nearOrigin L (Pi.single μ a) := by
  intro ν; by_cases h : ν = μ
  · subst ν; simpa
  simp [h]
variable {x : Vertex L n k j} {y : Vertex L n k j} {U : Edge L n k j → M} {V : Edge L n k j → M}

structure Paired (x : Vertex L n k j) (y : Vertex L n k j)
    (U : Edge L n k j → M) (V : Edge L n k j → M) : Prop where
  pos : ∀ z, nearOrigin (5*L) z → ∀ μ, U (Bond.forwardFrom (offsetSite x z) μ) = V (Bond.forwardFrom (offsetSite y z) μ)
  neg : ∀ z, nearOrigin (5*L) z → ∀ μ, U (Bond.backwardFrom (offsetSite x z) μ) =
    V (Bond.backwardFrom (offsetSite y z) μ)

theorem Paired.axis (h : Paired x y U V) {z : D} (hz : nearOrigin (4*L) z) (μ : Fin 4) {b : ℕ} (hb : b ≤ L) :
    pathHolonomy U (forwardAxisPath (offsetSite x z) μ b) = pathHolonomy V (forwardAxisPath (offsetSite y z) μ b) ∧
    pathHolonomy U (backwardAxisPath (offsetSite x z) μ b) =
      pathHolonomy V (backwardAxisPath (offsetSite y z) μ b) := by
  have shift {a : ℤ} (ha : |a| ≤ L) : nearOrigin (5*L) (z + Pi.single μ a) := by
    simpa only [show 4*(L:ℤ)+L=5*L by ring] using hz.add (nearOrigin.step μ ha)
  simp only [pathHolonomy,forwardAxisPath_eq_map_range,backwardAxisPath_eq_map_range,List.map_map]; constructor
  all_goals
    apply congrArg List.prod; refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
  · have e := h.pos _ (shift (a:=i) (by rw [abs_eq_max_neg]; omega)) μ
    rwa [← offsetSite_offsetSite,← offsetSite_offsetSite,offsetSite_single,offsetSite_single, natCast_zsmul] at e
  · have e := h.neg _ (shift (a:=-↑i) (by rw [abs_eq_max_neg]; omega)) μ
    rwa [← offsetSite_offsetSite,← offsetSite_offsetSite,offsetSite_single,offsetSite_single,
      neg_smul,natCast_zsmul,← sub_eq_add_neg,← sub_eq_add_neg] at e

theorem Paired.steps (h : Paired x y U V) {z p : D} (hp : p ∈ blockIndexBox L)
    (l : List (Fin 4)) (hz : nearOrigin ((5-l.length)*L) z) : pathHolonomy U (stepsThroughAxes p (offsetSite x z) l) =
    pathHolonomy V (stepsThroughAxes p (offsetSite y z) l) := by
  induction l generalizing z with
  | nil => rfl
  | cons μ l ih =>
    have g : nearOrigin (4*L) z := by
      intro ν
      exact (hz ν).trans (mul_le_mul_of_nonneg_right (by simp;omega) (by positivity))
    have hv := nearOrigin.from_box hp μ
    have hf : pathHolonomy U (flowAlong (offsetSite x z) μ (p μ)) =
        pathHolonomy V (flowAlong (offsetSite y z) μ (p μ)) := by
      unfold flowAlong; rw [abs_eq_max_neg] at hv
      split
      · exact (h.axis g μ (b:=(p μ).toNat) (by omega)).1
      · exact (h.axis g μ (b:=(-p μ).toNat) (by omega)).2
    have hh := hz.add (nearOrigin.step μ hv)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
       show (5-((l.length:ℤ)+1))*L+L=(5-l.length)*L by ring] at hh
    have ht := ih hh
    rw [← offsetSite_offsetSite,← offsetSite_offsetSite,offsetSite_single,offsetSite_single] at ht
    simp only [pathHolonomy] at hf ht
    simp only [stepsThroughAxes,pathHolonomy,List.map_append,List.prod_append,hf,ht]

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)

theorem Paired.leg (h : Paired x y U V) {z p : D} (hz : nearOrigin L z) (hp : p ∈ blockIndexBox L)
    (σ : Equiv.Perm (Fin 4)) : pathHolonomy U (stepsThroughAxes p (offsetSite x z) ((List.finRange 4).map σ)) =
    pathHolonomy V (stepsThroughAxes p (offsetSite y z) ((List.finRange 4).map σ)) := by
  apply h.steps hp; simpa [show (5:ℤ) - 4 = 1 by norm_num] using hz

theorem nearOrigin.zero (L : ℕ) : nearOrigin L 0 := by intro μ; simp

include hL hn hj in
theorem Paired.contour (a b : Vertex L n k (j+1)) (h : Paired (a.toSublattice d) (b.toSublattice d) U V)
    {p : D} (hp : p ∈ blockIndexBox L) : anchorMeanContourHolonomy U a (offsetSite (a.toSublattice d) p) =
    anchorMeanContourHolonomy V b (offsetSite (b.toSublattice d) p) := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  unfold anchorMeanContourHolonomy; refine congrArg anchorMean (funext fun σ => ?_)
  unfold contourHolonomies orderedContour; rw [P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hp]
  simpa only [offsetSite_zero] using h.leg (nearOrigin.zero L) hp σ

include hL hn hj in
theorem Paired.mean (a : Vertex L n k (j+1)) (b : Vertex L n k (j+1)) (μ : Fin 4) (h : Paired (a.toSublattice d)
    (b.toSublattice d) U V) : contourMean U (Bond.forwardFrom a μ) = contourMean V (Bond.forwardFrom b μ) := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj
  let e := Bond.forwardFrom a μ; let f := Bond.forwardFrom b μ
  have he : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ := by simp [e,Bond.forwardFrom]
  have hf : f.target - f.source = unitStep L n (levelDepth k (j+1)) μ := by simp [f,Bond.forwardFrom]
  change contourMean U e = contourMean V f
  unfold contourMean; rw [offset_sum hL hn hj,offset_sum hL hn hj]
  refine congrArg (fun X : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • X) ?_
  refine finsum_mem_congr rfl fun p hp => Finset.sum_congr rfl fun σ _ => ?_
  have hs := h.leg (nearOrigin.zero L) hp σ
  have ht := h.leg (nearOrigin.step μ (a:=L) (by simp)) hp σ
  rw [offsetSite_zero,offsetSite_zero] at hs
  rw [offsetSite_single,offsetSite_single] at ht
  have hq := (h.axis (z:=p) (fun ν => (nearOrigin.from_box hp ν).trans (by omega)) μ (le_refl L)).1
  unfold contourHolonomy contourLeg
  rw [P.crossingPath_eq he,P.crossingPath_eq hf,P.shiftAcross_eq he,P.shiftAcross_eq hf,
    ← P.offsetSite_target he,← P.offsetSite_target hf, P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hp,
    P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hp,
    P.toSublattice_target _ μ he,P.toSublattice_target _ μ hf]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hs hq) (congrArg Inv.inv ht)
end YangMills.Construction.RunningCouplingSlope.Helix.Tube

namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open Tower PeriodicLattice Matrices
open Filter Topology Quiet TheStatementsProvedTogether
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

theorem links_compact (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, IsCompactValued (quietPoint (links L n k x.1 x.2)) := by
  have h := Quiet.tendsto_links (k := k) hL hn
  exact (h.eventually (Quiet.regular hL hn).2).mono fun _ hp => hp.1

/-- The mean and shifted gauge identities hold on the same two-angle neighbourhood. -/
theorem maps_near (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, ChainLinearMapsAt (quietPoint (links L n k p.1 p.2)) := by
  filter_upwards [links_compact (k:=k) hL hn] with p hp
  exact chain_maps_at_compact_point L hL k n hk hn _ hp

section
variable {j : ℤ}

/-! A translated perturbation of a homogeneous link configuration gives
exactly the translated holonomy along every ordered axial contour. -/
def Slide (d : FourTorus L n) (X Y : Bond L n j → M) := ∀ x y : Site L n j, y.val - x.val = d →
    ∀ μ, X (Bond.forwardFrom x μ) = Y (Bond.forwardFrom y μ)

structure Moves (d : FourTorus L n) (U V : Bond L n j → M) : Prop where
  pos : Slide d U V
  neg : ∀ x y : Site L n j, y.val - x.val = d → ∀ μ, U (Bond.backwardFrom x μ) = V (Bond.backwardFrom y μ)
end

variable {j : ℕ} {d : FourTorus L n} {U V : Edge L n k j → M}
variable {a b : Vertex L n k (j+1)}

theorem common_displacement (hL : 0 < L) (hab : b.val-a.val=d) :
    (b.toSublattice (levelDepth k j)).val - (a.toSublattice (levelDepth k j)).val = d := by
  rw [YangMills.SharedProofs.coe_toSublattice hL (show levelDepth k (j+1) ≤ levelDepth k j by unfold levelDepth;omega),
    YangMills.SharedProofs.coe_toSublattice hL (show levelDepth k (j+1) ≤ levelDepth k j by unfold levelDepth;omega),hab]

theorem shift_offset (h : b.val-a.val=d) (hL : 0 < L) (z : Fin 4 → ℤ) : (offsetSite
    (b.toSublattice (levelDepth k j)) z).val - (offsetSite (a.toSublattice (levelDepth k j)) z).val = d := by
  simp only [offsetSite,AddSubgroup.coe_add,add_sub_add_right_eq_sub,common_displacement hL h]

theorem Moves.paired (h : Moves d U V) (hL : 0 < L) (hab : b.val-a.val=d) :
    Tube.Paired (a.toSublattice (levelDepth k j)) (b.toSublattice (levelDepth k j)) U V :=
  ⟨fun z _ => h.pos _ _ (shift_offset hab hL z),fun z _ => h.neg _ _ (shift_offset hab hL z)⟩

open BlockPaths in
theorem Moves.contour (h : Moves d U V) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) (hab : b.val-a.val=d) {p} (hp : p ∈ blockIndexBox L) :
    anchorMeanContourHolonomy U a (offsetSite (a.toSublattice (levelDepth k j)) p) = anchorMeanContourHolonomy V b
    (offsetSite (b.toSublattice (levelDepth k j)) p) := (h.paired hL.pos hab).contour hL hn hj a b hp

theorem Moves.average (h : Moves d U V) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) (hab : b.val-a.val=d) {v w : Vertex L n k j → M}
    (hv : ∀ i l : Vertex L n k j, l.val-i.val=d → v i = w l) : adjointCubeAverage U v a = adjointCubeAverage V w b := by
  rw [adjointCubeAverage,adjointCubeAverage,Tube.offset_sum hL hn hj,Tube.offset_sum hL hn hj]
  refine congrArg (fun X : M => inverseFourthPowerWeight L • X) (finsum_mem_congr rfl fun z hz => ?_)
  rw [h.contour hL hn hj hab hz,hv _ _ (shift_offset hab hL.pos z)]
open RankTransport

theorem quiet_motion (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (x y : ℝ) (hj : j ≤ k) (d : FourTorus L n) :
    let U := levelField (quietPoint (links L n k x y)) j
    Moves d U U := by
  have h := quiet_directional hL x y hj n hn
  exact ⟨fun u v _ μ => (h.front u μ).trans (h.front v μ).symm,
    fun u v _ μ => (h.back u μ).trans (h.back v μ).symm⟩

/-- Both tower averages intertwine translations, with the same induction over the levels. -/
theorem actAt_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : ℝ) (v w : Vertex L n k 0 → M)
    (d : FourTorus L n) (hv : ∀ i j : Vertex L n k 0, j.val - i.val = d → v i = w j) (hj : j ≤ k)
    (a b : Vertex L n k j) (hab : b.val-a.val=d) : actAt (links L n k x y) j v a = actAt (links L n k x y) j w b := by
  induction j with
  | zero => exact hv a b hab
  | succ j ih =>
    exact (quiet_motion hL hn x y (Nat.le_of_succ_le hj) d).average hL hn hj hab (ih (Nat.le_of_succ_le hj))
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform
end
