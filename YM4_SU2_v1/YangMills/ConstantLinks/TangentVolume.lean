import YangMills.ConstantLinks.ModePull
import YangMills.ConstantLinks.TangentForce

noncomputable section

open scoped Real Quaternion
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology HelixTangent
open TorusFields BlockAverages SlopeCoefficient HelicalTwist
variable {L k n N j : ℕ} {a : ℝ}

/-! Alignment determines the winding derivative up to a constant in the energy. -/
def angle (L n : ℕ) := 2*π/((2*L^n : ℕ) : ℝ)

def Aligned (a : ℝ) (L n k : ℕ) (d : ℝ) (u : ℝ → ℝ) : Prop := (fun t => chainLogarithm a 1 L k (2*L^n)
    (spinPath (2*L^n) d t)) =ᶠ[𝓝 (0 : ℝ)] fun t => ((2*L^n : ℕ) : ℝ)^4 * u t - chainFreeEnergy a (unitPoint L n k) 0

theorem Aligned.second {d : ℝ} {u : ℝ → ℝ} (h : Aligned a L n k d u) :
    windingDeriv (chainLogarithm a 1 L k) (2*L^n) d = ((2*L^n : ℕ) : ℝ)^4 * deriv (deriv u) 0 := by
  unfold Aligned at h; unfold windingDeriv
  rw [h.deriv.deriv_eq,deriv_sub_const_fun,deriv_const_mul_field',deriv_const_mul_field]
end YangMills.Construction.RunningCouplingSlope.Helix

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Filter Topology

theorem angle_converges {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) : Tendsto (angle L) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (grows hL.two_le))

theorem eventually_winding {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    {P : ℝ → Prop} (h : ∀ᶠ d in 𝓝[≥] 0, P d) : ∀ᶠ n in atTop, ∀ d, d = angle L n ∨ d = 0 → P d := by
  have ht : Tendsto (angle L) atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨angle_converges hL,Eventually.of_forall fun n => by
      change 0 ≤ angle L n; unfold angle; positivity⟩
  filter_upwards [ht.eventually h] with n hn d hd
  rcases hd with rfl|rfl
  · exact hn
  · exact h.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Tower Matrices TheStatementsProvedTogether
variable {L n k : ℕ}
section
variable {a : ℝ} {v : Vertex L n k 0 → ComplexMatrix2}
variable {W : Edge L n k k → ComplexMatrix2} {X : ChainPoint L n k}

/-! Rotation preserves the global minimizing property and both stationary
equations, even when the new endpoint is far from the identity. -/
theorem minimum_rotation (T : Tower.GaugeCovarianceProof.TowerData L n k) (hv : v ∈ gaugeGroupAt L n k 0)
    (hX : IsMinimizerOver a W X) : IsMinimizerOver a (PeriodicLattice.gaugeTransform (restrictVertexFunction k v) W)
      (gaugeTransformPoint v X) := by
  refine ⟨compact_rotation T hv hX.compact,?_,?_⟩
  · rw [levelField_gauge T (det_of_gauge hv) X k le_rfl,hX.top_eq]
  intro Y hy htop
  let u := fun x => (v x)⁻¹; have hu : u ∈ gaugeGroupAt L n k 0 := fun x => inv_mem_compact (hv x)
  have he : levelField (gaugeTransformPoint u Y) k = W := by
    rw [levelField_gauge T (det_of_gauge hu) Y k le_rfl,htop]
    have hs (x : Vertex L n k k) : IsUnit (restrictVertexFunction k v x).det := by
      rw [det_restrict (det_of_gauge hv)]; exact isUnit_one
    funext b; let g := restrictVertexFunction k v
    change (g b.source)⁻¹ * (g b.source * W b * (g b.target)⁻¹) * ((g b.target)⁻¹)⁻¹ = W b
    rw [Matrix.nonsing_inv_nonsing_inv _ (hs _),← mul_assoc,← mul_assoc,
      Matrix.nonsing_inv_mul _ (hs _),one_mul,mul_assoc,Matrix.nonsing_inv_mul _ (hs _),mul_one]
  rw [chainAction_gauge T hv a X (hX.compact.2 0 (Nat.zero_le _)),
      ← chainAction_gauge T hu a Y (hy.2 0 (Nat.zero_le _))]
  exact hX.le _ (compact_rotation T hu hy) he

theorem stationary_rotation [NeZero L] (T : Tower.GaugeCovarianceProof.TowerData L n k)
    (hv : v ∈ gaugeGroupAt L n k 0) (hX : IsCompactValued X) {μ μ' : edgeFormSpace L n k k}
    (hm : IsTopMultiplier a X μ) (hμ : (μ' : Edge L n k k → ComplexMatrix2) = adjointForm (restrictVertexFunction k v)
    (μ : Edge L n k k → ComplexMatrix2)) : IsTopMultiplier a (gaugeTransformPoint v X) μ' := by
  have hd := det_of_gauge hv
  obtain ⟨A,hA⟩ := level_rotation T hv
  intro η; obtain ⟨ξ,rfl⟩ := A.surjective η
  have he (t : ℝ) : chainAction a (expMove (t • A ξ) (gaugeTransformPoint v X)) =
      chainAction a (expMove (t • ξ) X) := by
    rw [← map_smul, expMove_gauge hd X (hA _),
      chainAction_gauge T hv a _ (expMove_fine_mem T (hX.2 0 (Nat.zero_le _)) _)]
  have heq : leftDeriv (chainAction a) (gaugeTransformPoint v X) (A ξ) =
      leftDeriv (chainAction a) X ξ := by simp only [leftDeriv,he]
  have hs := GaugeChangeHessian.topDeriv_spec T.orientation hX
  have hs' := GaugeChangeHessian.topDeriv_spec T.orientation (compact_rotation T hv hX)
  rw [heq,hm,hμ,hs,hs',tangentTransport_gauge T hd X (hA ξ) k le_rfl,
    Tower.LeftChartGauge.edgeFormPairing_adjointForm _ (det_restrict hd k)]
end

open Helix HelicalTwist
section
open scoped Matrix.Norms.L2Operator
open PeriodicLattice
open BlockAverages (UnitQuaternion expUnit imaginaryQuaternions)

/-- Exponentiation carries a quaternion axis to the corresponding Pauli generator. -/
theorem qaxis_of (c : ℝ) {A : imaginaryQuaternions} {i : Fin 3}
    (hA : SoftAverages.quaternionToMatrix (A : ℍ) = Complex.I • ComplexMatrix2.pauliFamily i) :
    qmat (expUnit (c • A)) = ComplexMatrix2.matExp (Complex.I • ((c : ℂ) • ComplexMatrix2.pauliFamily i)) := by
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (𝔸 := ℍ[ℝ]) (𝔹 := ComplexMatrix2)
    SoftAverages.quaternionToMatrixRingHom SoftAverages.continuous_quaternionToMatrix
    ((c • A : imaginaryQuaternions) : ℍ[ℝ]) (by rw [NormedSpace.expSeries_radius_eq_top]; simp)
  change qmat (expUnit (c • A)) =
    NormedSpace.exp (SoftAverages.quaternionToMatrix ((c • A : imaginaryQuaternions) : ℍ[ℝ])) at h
  have e : SoftAverages.quaternionToMatrix ((c • A : imaginaryQuaternions) : ℍ) =
      (c : ℂ) • SoftAverages.quaternionToMatrix (A : ℍ) :=
    MinimizersFormOneGaugeOrbit.qmat_smul c (A : ℍ)
  rw [h, ComplexMatrix2.matExp, e, hA, smul_comm]

theorem qaxis (c : ℝ) : qmat (expUnit (c • directionI)) =
      ComplexMatrix2.matExp (Complex.I • ((c : ℂ) • ComplexMatrix2.pauliFamily 2)) := by
  apply qaxis_of
  change SoftAverages.quaternionToMatrix (⟨0,1,0,0⟩ : ℍ) = _; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SoftAverages.quaternionToMatrix,ComplexMatrix2.pauliFamily, OneLoop.pauliZ]

/-- To identify a quiet chain after a gauge change it suffices to check its forward links. -/
theorem gauge_to_links (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {s t : ℝ}
    {v : Vertex L n k 0 → ComplexMatrix2} (hv : v ∈ gaugeGroupAt L n k 0) {U : Edge L n k 0 → ComplexMatrix2}
    (hU : U ∈ fieldSpace L n k 0) (hF : ∀ x i, gaugeTransform v U (Bond.forwardFrom x i) = linkAxis L k s t i) :
    gaugeTransformPoint v (quietPoint U) = quietPoint (links L n k s t) := by
  unfold gaugeTransformPoint quietPoint; congr 1
  · refine MinimizersFormOneGaugeOrbit.field_ext_of_forward
       (Tower.LiftGaugeCovariance.gaugeTransform_mem_fieldSpace hv hU) (links_mem hL hn (s,t)) (@fun z i => ?_)
    rw [links_forward hL]; exact hF _ _
  · funext i c; rw [mul_one, Matrix.mul_nonsing_inv _ (by simp [det_restrict (det_of_gauge hv)])]
end

section
open Filter TorusFields SlopeCoefficient
variable {a d : ℝ}

/-! Exact winding alignment at finite volume. Both helical probes can be
read at a global minimum with the constant two-colour top boundary.
The gauge can still be chosen at the interior sites. -/
def undo (L n : ℕ) (d : ℝ) (x : TorusSite (2 * L ^ n)) := (torusGauge d x)⁻¹

theorem unwind {m : ℕ} [NeZero m] (hd : d = 2*π/m ∨ d = 0) (t : ℝ) :
    TorusFields.gaugeTransform (fun x => (torusGauge d x)⁻¹) (spinPath m d t) = uniformField m d t := by
  rw [spinPath, ← gauge_uniform_eq_wave hd t]
  funext x i; simp [TorusFields.gaugeTransform,mul_assoc]

def UniformMinimum (a : ℝ) (L n k : ℕ) (d t : ℝ) (Y : ChainPoint L n k) (μ : edgeFormSpace L n k k) : Prop :=
  RepresentsTorusField (levelField Y k) (uniformField (2 * L ^ n) d t) ∧ IsMinimizerOver a (levelField Y k) Y ∧
    IsTopMultiplier a Y μ

/-! Exact winding alignment at finite volume. Both helical probes can be
read at a global minimum with the constant two-colour top boundary.
The gauge can still be chosen at the interior sites. -/
theorem rotate_reads (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    (hd : d = angle L n ∨ d = 0) {t : ℝ} {X : ChainPoint L n k}
    {μ ν : edgeFormSpace L n k k} (ht : Reads a (spinPath (2*L^n) d t) X μ)
    {v : Vertex L n k 0 → ComplexMatrix2} (hv : Lifts v (undo L n d))
    (hμ : ν.val = adjointForm (restrictVertexFunction k v) μ.val) :
    UniformMinimum a L n k d t (gaugeTransformPoint v X) ν ∧
      chainFreeEnergy a (gaugeTransformPoint v X) ν = chainFreeEnergy a X μ := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have T := tower_data hL hk hn
  obtain ⟨W,hw,hx⟩ := ht.minimum
  have hW := lifted_field hL hn hv hw
  have hu : TorusFields.gaugeTransform (undo L n d) (spinPath (2*L^n) d t) =
      uniformField (2*L^n) d t := unwind (m:=2*L^n) hd t
  rw [hu] at hW
  have hm := minimum_rotation T hv.1 hx
  refine ⟨⟨?_,?_,stationary_rotation T hv.1 hx.compact ht.stationary hμ⟩, energy_covariant hL hk hn hx.compact hv.1 hμ⟩
  · rwa [hm.top_eq]
  · rwa [hm.top_eq]
end

section
open PeriodicLattice
open BlockAverages (UnitQuaternion expUnit)
variable {d : ℝ}

/-! The same winding lift works along either spatial and colour axis.
The fine lattice spacing divides the top angle, including at the seam. -/
theorem phase_lift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) (k : ℕ)
    (j : Fin 4) (X : BlockAverages.imaginaryQuaternions) (hX : ‖X‖ = 1) (d₁ d₂ : ℝ)
    (haxis : ∀ i, qmat (if i = j then expUnit ((finestMesh L k * d) • X) else 1) =
      linkAxis L k d₁ d₂ i) :
    ∃ v ∈ gaugeGroupAt L n k 0,
      (∀ z : Fin 4 → ℤ, v (offsetSite 0 z) = qmat (expUnit ((finestMesh L k * d * z j) • X))⁻¹) ∧
      (∀ x, v (embed L n k x) = qmat (expUnit ((d * (x j).valMinAbs) • X))⁻¹) ∧
      gaugeTransformPoint v (unitPoint L n k) = quietPoint (links L n k d₁ d₂) := by
  have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k 0) (by unfold levelDepth; omega)
  have h := hL.pos
  let s := finestMesh L k * d
  have hs : s * (L:ℝ)^k = d := by simp [s,finestMesh,meshAt]; field_simp
  let m := 2 * halfPeriod L n (levelDepth k 0)
  have hp (u v : ℤ) (e : u ≡ v [ZMOD m]) : expUnit ((s * u) • X) = expUnit ((s * v) • X) := by
    rcases hd with rfl|rfl
    · have hsm : s * m = 2*π := by
        unfold m
        rw [Helix.fine_halfPeriod,← mul_assoc,mul_comm (2*L^n), Nat.cast_mul,Nat.cast_pow,← mul_assoc,hs]
        exact div_mul_cancel₀ _ (by positivity)
      obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp e
      rw [sub_eq_iff_eq_add.mp hr,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        mul_add,← mul_assoc,hsm,TorusFields.expUnit_add_smul, TorusFields.expUnit_two_pi_int_smul X hX,one_mul]
    · simp [s]
  choose u hu using hc.1 0
  let g (x : Vertex L n k 0) := expUnit ((s * u x j) • X)
  have hgo (z : Fin 4 → ℤ) : g (offsetSite 0 z) = expUnit ((s * z j) • X) := by
    exact hp _ _ ((hc.2 0 _ _).mp (hu (offsetSite 0 z)).symm j)
  let v (x : Vertex L n k 0) := qmat (g x)⁻¹
  have hv : v ∈ gaugeGroupAt L n k 0 := fun _ => ClusterExpansionOfAStep.quaternionToMatrix_mem_specialUnitary _
  refine ⟨v,hv,fun z => by unfold v; rw [hgo],?_,?_⟩
  · intro x
    have ex : topVertexOf (L := L) (n := n) (k := k) x = offsetSite 0 (fun i => (x i).valMinAbs) :=
      (offset_iff hL hn _ _).mpr (fun i => by simp)
    unfold v
    rw [embed,ex,FlatMode.level_offset h k,hgo, Int.cast_mul,Int.cast_natCast,Nat.cast_pow,← mul_assoc,hs]
  refine gauge_to_links hL hn hv (show (fun _ => 1) ∈ fieldSpace L n k 0 from
      ⟨fun _ _ => one_mem _,fun _ _ => by simp⟩) ?_
  intro x i; change qmat (g x)⁻¹ * 1 * (qmat (g (x + unitStep L n (levelDepth k 0) i))⁻¹)⁻¹ = _
  have he : g (x + unitStep L n (levelDepth k 0) i) = g x * (if i = j then expUnit (s • X) else 1) := by
    obtain ⟨z,rfl⟩ := hc.1 0 x
    have e := BlockPaths.offsetSite_single (offsetSite (0 : Vertex L n k 0) z) i 1; rw [one_smul] at e
    rw [← e,BlockPaths.offsetSite_offsetSite,hgo,hgo]; by_cases hi : i = j
    · subst i; simp only [Pi.add_apply,Pi.single_eq_same,Int.cast_add,Int.cast_one, mul_add,mul_one,if_true]
      exact TorusFields.expUnit_add_smul X _ _
    · simp [hi,Ne.symm hi]
  rw [mul_one,← qinv,inv_inv,← qmul,he,inv_mul_cancel_left]; exact haxis i


def WindingGauge (d : ℝ) (v : Vertex L n k 0 → ComplexMatrix2) : Prop := ∀ z : Fin 4 → ℤ, v (offsetSite 0 z) =
    qmat (expUnit ((finestMesh L k * d * z 0) • directionI))⁻¹

/-! The prescribed winding gauge may be extended to send the entire
flat tower to the exact quiet trial point, not just its top boundary. -/
theorem flat_lift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) (k : ℕ) :
    ∃ v : Vertex L n k 0 → ComplexMatrix2, Lifts v (undo L n d) ∧ WindingGauge d v ∧
      gaugeTransformPoint v (unitPoint L n k) = quietPoint (links L n k d 0) := by
  suffices h : ∀ i : Fin 4, qmat (if i = 0 then expUnit ((finestMesh L k * d) • directionI) else 1) =
      linkAxis L k d 0 i by
    obtain ⟨v,hv,hgo,hg,he⟩ := phase_lift hL hn hd k 0 directionI norm_directionI d 0 h; exact ⟨v,⟨hv,hg⟩,hgo,he⟩
  intro i; by_cases h : i = 0
  · rw [if_pos h,qaxis,linkAxis,if_pos h]; rfl
  · rw [if_neg h,linkAxis,if_neg h]
    simp [qmat,SoftAverages.quaternionToMatrix_one,Quiet.axis,ComplexMatrix2.matExp]
end

open scoped Matrix.Norms.L2Operator
open Filter

structure SmoothPoint (X : ℝ → ChainPoint L n k) : Prop where
  fine : ∀ b, ContDiffAt ℝ 2 (fun t => (X t).fine b) 0
  noise : ∀ i b, ContDiffAt ℝ 2 (fun t => (X t).noise i b) 0
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology
section
open Tower Matrices PeriodicLattice TheStatementsProvedTogether HelicalTwist Quiet.Orbit
open BlockAverages (UnitQuaternion expUnit imaginaryQuaternions)
local notation "M" => ComplexMatrix2
variable {L n k : ℕ} {a A d t : ℝ}

/-! The minimizing chain has the prescribed two-colour boundary on every top vertex. -/
theorem qaxisJ (c : ℝ) : qmat (expUnit (c • directionJ)) =
      ComplexMatrix2.matExp (Complex.I • ((c : ℂ) • ComplexMatrix2.pauliFamily 1)) := by
  apply qaxis_of
  change SoftAverages.quaternionToMatrix (⟨0,0,1,0⟩ : ℍ) = _; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SoftAverages.quaternionToMatrix,ComplexMatrix2.pauliFamily,OneLoop.pauliY,Complex.I_sq]

theorem all_top_vertices (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    Function.Surjective (topVertexOf (L:=L) (n:=n) (k:=k)) := by
  have hc : SublatticeCoordinates L n (levelDepth k k) :=
    (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 _ (by simp [levelDepth])
  intro x; obtain ⟨p,rfl⟩ := hc.1 0 x; refine ⟨fun i => (p i : ZMod (2 * L^n)),?_⟩
  apply (offset_iff hL hn _ _).mpr; exact fun i => ZMod.intCast_zmod_cast _

theorem prescribed_of_uniform (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {Y : ChainPoint L n k} {p : edgeFormSpace L n k k} (hm : UniformMinimum a L n k d t Y p)
    (x : Vertex L n k k) (μ : Fin 4) : levelField Y k (Bond.forwardFrom x μ) = linkAxis L 0 d t μ := by
  obtain ⟨y,rfl⟩ := all_top_vertices hL hn x; rw [hm.1.2]
  change qmat (uniformField (2 * L ^ n) d t y μ) = _; unfold uniformField linkAxis; split_ifs
  · rw [qaxis]; simp [Quiet.axis,finestMesh,meshAt]
  · rw [qaxisJ]; simp [Quiet.axis,finestMesh,meshAt]
  · exact SoftAverages.quaternionToMatrix_one
end

open Tower Matrices PeriodicLattice Quiet.Orbit HelixTangent
local notation "M" => ComplexMatrix2
variable {L n k : ℕ} {a A d B D : ℝ}

/-- The linearized discrepancy is characterized by its force and its boundary
response. Both are measured on the trial path alone. -/
structure TrialResponse (a d : ℝ) (u : LevelForms L n k) (p : edgeFormSpace L n k k) : Prop where
  force : ∀ ξ, linearForce a (quietPoint (links L n k d 0)) u p ξ = Wilson.transverseForce d ξ.1.val
  top : ∀ x : Vertex L n k k, ∀ μ,
    let c := Bond.forwardFrom x μ; let W := quietPoint (links L n k d 0)
    HasDerivAt (fun t => levelField (quietPoint (links L n k d t)) k c - linkAxis L 0 d t μ)
      ((Complex.I • tangentTransport W u k c) * levelField W k c) 0

theorem trialLoads_uniform (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n, 0 < n → ∀ a (u : LevelForms L n k) p, TrialResponse a d u p →
      (∀ ξ, |linearForce a (quietPoint (links L n k d 0)) u p ξ| ≤ C*d^2 * Wilson.weight ξ.1.val) ∧
        linkBound (tangentTransport (quietPoint (links L n k d 0)) u k) (C*d^2) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨c,hc,hforce⟩ := Wilson.transverse_bound L k
  obtain ⟨b,_,htop⟩ := quiet_level_bound hL (le_refl k); simp only [Nat.sub_self] at htop
  refine ⟨max c b,hc.trans (le_max_left _ _),?_⟩; filter_upwards [htop] with d ht n hn a u p h
  constructor
  · intro ξ; rw [h.force]
    exact (hforce n d ξ.1.val).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg d)) (finsum_nonneg fun _ => norm_nonneg _))
  intro x μ; obtain ⟨r,hr,hb⟩ := ht n hn x μ
  have hu := (quiet_flat hL hn k d).2 k le_rfl
  rw [← (h.top x μ).unique hr,CStarRing.norm_mul_mem_unitary _
    (Matrix.mem_specialUnitaryGroup_iff.mp (hu.1 _ trivial)).1,norm_smul,Complex.norm_I,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg d))
end YangMills.Construction.RunningCouplingSlope.Helix
end
