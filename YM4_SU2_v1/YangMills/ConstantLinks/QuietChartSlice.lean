import YangMills.ConstantLinks.TrialPolar

noncomputable section

open scoped Matrix.Norms.L2Operator Classical
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Tower Matrices TheStatementsProvedTogether Helix.Uniform
variable {L n k : ℕ}

section
open Matrix Finset RankTransport Choices CellMove

/-! At the unit field a gauge correction changes only fine links.
Each entry adds the difference of two top drift values, extended by zero.
The existing drift window controls both endpoints. -/
private def paddedDrift (L k : ℕ) : Choices ComplexMatrix2 :=
  let d := (driftSet L k k).map (fun f => f 0)
  ⟨{0} ∪ d.vals,(Set.finite_singleton _).union d.fin⟩

private def correctedValues (L k : ℕ) : Choices ComplexMatrix2 :=
  let s := allOf spikeValue; let d := paddedDrift L k
  let t := s.pair (d.pair d (· - ·)) (· + ·)
  ⟨s.vals ∪ t.vals,s.fin.union t.fin⟩

private theorem corrected_spike [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    (P : PauliCoordinates L n k) (i j : LevelFormIndex L n k) :
    let v := spike P j + correction (spike P j)
    pickForm (formValues v) i ∈ correctedValues L k ∧
      (Away (spread (totalReach L k 0)) (inputSite j) (inputSite i) → pickForm (formValues v) i = 0) := by
  intro v; let R := Tower.extendByZero (chainDrift (unitPoint L n k) (spike P j) k)
  have hr (x : Vertex L n k 0) : R x ∈ paddedDrift L k ∧ (Away (reach L k k) (inputSite j) x.val → R x = 0) := by
    unfold R Tower.extendByZero; split_ifs with h
    · refine ⟨Or.inr ?_,fun hx => drift_zero hL hn P j (unitPoint L n k) le_rfl h.choose
        (by rw [h.choose_spec];exact hx)⟩
      rw [← cellPoint_zero hL hn]; exact fromMap (fun f => f 0) (drift_mem hL hn P j le_rfl h.choose)
    · exact ⟨Or.inl rfl,fun _ => rfl⟩
  rcases i with b|b
  · have he : (correction (spike P j)).1.val = vertexCoboundary R := by
      rw [correction,orbit_fine hL hk hn,show ∀ g : vertexFunctionSpace L n k k,
        (extendFromTopLinear L n k g).val = Tower.extendByZero g.val from fun _ => rfl,
        (unit_maps hL hk hn).drift_spec]
    simp only [v,pickForm,formValues,Prod.fst_add,Submodule.coe_add,Pi.add_apply,he,vertexCoboundary]
    refine ⟨?_, fun h => ?_⟩
    · rw [spike_base]
      exact Or.inr (fromPair (· + ·) (fromAll spikeValue _) (fromPair (· - ·) (hr b.2.1.target).1 (hr b.2.1.source).1))
    · obtain ⟨hs,ht⟩ := away_endpoints (p:=inputSite j) hL b.2 (fun g hg => h g (Or.inr hg))
      rw [base_zero P j b.2 (reach_ne hs),(hr b.2.1.target).2 ht,(hr b.2.1.source).2 hs,sub_zero,add_zero]
  · simp only [v,pickForm,formValues,Prod.snd_add,Pi.add_apply,correction,orbit_noise hL hk hn,add_zero]
    constructor
    · rw [spike_part]; exact Or.inl (fromAll spikeValue _)
    · exact fun h => part_zero P j b.1 b.2.2 (fun e => h _ (Or.inl rfl) (sub_eq_zero.mpr e))

private theorem sparse_l2 {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {C : ℝ}
    (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) (hc : 0 ≤ C) (hm : ∀ i j, ‖f (Pi.single j 1) i‖ ≤ C)
    (hr : ∀ i, ∃ S : Finset ι, S.card ≤ N ∧ ∀ j ∉ S, f (Pi.single j 1) i = 0)
    (ht : ∀ j, ∃ S : Finset ι, S.card ≤ N ∧ ∀ i ∉ S, f (Pi.single j 1) i = 0) : f x ⬝ᵥ f x ≤ (N*C)^2 * (x ⬝ᵥ x) := by
  let A := LinearMap.toMatrix' f
  have hz : 0 ≤ (N:ℝ)*C := by positivity
  rw [← LinearMap.toMatrix'_mulVec f]
  have h := HelixRank.schur_mulVec_sq A x hz
    (fun i => HelixRank.sum_le_of_sparse (fun j => ‖A i j‖) hc (hm i) (hr i) fun _ h => norm_eq_zero.mpr h)
    (fun j => HelixRank.sum_le_of_sparse (fun i => ‖A i j‖) hc (fun i => hm i j) (ht j) fun _ h => norm_eq_zero.mpr h)
  simp only [Real.norm_eq_abs,sq_abs] at h; simpa only [A,dotProduct,sq] using h

theorem finite_distortion (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 0 < n → ∀ u : LevelForms L n k, levelPairing (formValues (u + correction u))
    (formValues (u + correction u)) ≤ C * levelPairing (formValues u) (formValues u) := by
  let T := (allOf (id : Fin 3 → Fin 3)).pair (correctedValues L k) (fun i v => ‖(pauliCoeff i v).re‖)
  obtain ⟨C,hC⟩ := T.fin.bddAbove
  let s := spread (totalReach L k 0); let N := s.vals.ncard * ((k+1)*12)
  refine ⟨(N * max C 0)^2,sq_nonneg _,fun n hn u => ?_⟩; let _ : NeZero L := ⟨hL.pos.ne'⟩
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, DecidableEq (PositiveEdge L n k j) := fun _ => Classical.typeDecidableEq _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k:=k) hL hn; let X := unitPoint L n k
  let B := LinearMap.id + (gaugeOrbitMap X).comp ((extendFromTopLinear L n k).comp (chainDriftMap X))
  let f := P.formCoords.toLinearMap.comp (B.comp P.formCoords.symm.toLinearMap)
  have he (i j) : f (Pi.single j 1) i =
      (pauliCoeff (pickAxis i) (pickForm (formValues (spike P j + correction (spike P j))) i)).re :=
    pick_coord P (spike P j + correction (spike P j)) i
  have hz (i j) (h : Away s (inputSite j) (inputSite i)) : f (Pi.single j 1) i = 0 := by
    rw [he,(corrected_spike hL hk hn P i j).2 h,map_zero,Complex.zero_re]
  have hb : f (P.formCoords u) ⬝ᵥ f (P.formCoords u) ≤ (N * max C 0)^2 * (P.formCoords u ⬝ᵥ P.formCoords u) := by
    apply sparse_l2 f _ (le_max_right ..)
    · intro i j; rw [he]
      exact (hC (fromPair (fun a v => ‖(pauliCoeff a v).re‖)
        (fromAll id (pickAxis i)) (corrected_spike hL hk hn P i j).1)).trans (le_max_left ..)
    · exact fun i => support_bound (level_sparse k s (inputSite i)) le_rfl (hz i)
    · exact fun j => support_bound (level_out_sparse k s (inputSite j)) le_rfl (fun i => hz i j)
  rw [show f (P.formCoords u) = P.formCoords (u + correction u) by
    simp only [f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply];rfl,
    dotProduct,dotProduct,← P.formCoords_pairing,← P.formCoords_pairing] at hb
  exact hb

end

open PeriodicLattice Quiet.Orbit
variable {a d : ℝ}
local notation "X" => unitPoint L n k
local notation "W" => quietPoint (links L n k d 0)

section
open Matrix Quiet GaugeChangeHessian FibreActionProof CompactPointChain
/-- Squared norm of both saddle variables in the real coordinates. -/
def saddleSize (u : LevelForms L n k) (p : edgeFormSpace L n k k) :=
  levelPairing (formValues u) (formValues u) + (edgeFormPairing p.val p.val).re

private theorem flat_solution (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → ∀ (v : LevelForms L n k) (p : edgeFormSpace L n k k) (r : ℝ),
    (∀ ξ, |linearForce a (unitPoint L n k) v p ξ| ≤ r * Wilson.weight ξ.1.val) →
    linkBound (tangentTransport (unitPoint L n k) v k) r → ∃ w : topVanishingGauges L n k,
      saddleSize (v + gaugeOrbitMap (unitPoint L n k) w.1) p ≤ K * (boundaryCount L n k * r^2) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨B,hB,hb⟩ := finite_distortion hL hk
  obtain ⟨C,_,hi⟩ := full_inverse ha hL hk
  have hF : 0 ≤ faceLoss L k := by unfold faceLoss; positivity
  refine ⟨(B+1) * (C^2 * (faceLoss L k * B + 1)),by positivity,fun n hn v p r hf ht => ?_⟩
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, DecidableEq (PositiveEdge L n k j) := fun _ => Classical.typeDecidableEq _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k:=k) hL hn
  obtain ⟨w,u,hu,hw⟩ := fix_flux hL hk hn v
  have hv : v = u + gaugeOrbitMap (unitPoint L n k)
      (extendFromTopLinear L n k (chainDriftMap (unitPoint L n k) u) - w.1) := by
    rw [map_sub,← add_sub_assoc,← correction,← hw,add_sub_cancel_right]
  have h₁ := flat_force_sq P hL hk hn hB (hb n hn) hu hv hf
  let U := links L n k 0 0; let T := mixedMap P U
  let A := fromBlocks (fineMatrix P U) 0 0 (diagonal (weight a U))
  have h₂ : T *ᵥ P.formCoords u ⬝ᵥ T *ᵥ P.formCoords u ≤ boundaryCount L n k * r^2 := by
    have he : T *ᵥ P.formCoords u = P.topFormCoords (shiftedGaugeMap (quietPoint U) u) :=
      (axis_apply P (quietPoint U) u).symm
    rw [he,dotProduct,← P.topFormCoords_pairing]; unfold U; rw [links_zero]
    apply boundary_mass_bound; change linkBound (shiftedGaugeMap (unitPoint L n k) u).val r
    have hm := unit_maps hL hk hn
    rw [← correct_top hL hk hn,← hw,← hm.topDeriv_spec,map_add,hm.topDeriv_orbit,
      show restrictToTopLinear L n k w.1 = 0 from w.property,map_zero,add_zero,hm.topDeriv_spec]
    exact ht
  have hi' := hi n hn P; have h := saddle_estimate A T hi'.1 hi'.2 (P.formCoords u) (P.topFormCoords p)
  have hc := h.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg C))
  rw [dotProduct,dotProduct,← P.formCoords_pairing,← P.topFormCoords_pairing, ← add_one_mul,← mul_assoc] at hc
  refine ⟨w,?_⟩; rw [hw,mul_assoc (B+1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity)); unfold saddleSize
  have hu₀ := (edge_mass_nonneg u.1).trans (sub_nonneg.mp (noise_mass_nonneg u))
  linarith only [hb n hn u,hu₀,mul_nonneg hB (edge_mass_nonneg p)]

/-- Undo the winding, solve once in zero flux, then put the winding back.
The constant is chosen before the volume and the force size. -/
theorem winding_solution (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → ∀ {d : ℝ} {g : Vertex L n k 0 → ComplexMatrix2}, g ∈ gaugeGroupAt L n k 0 →
    gaugeTransformPoint g (unitPoint L n k) = quietPoint (links L n k d 0) →
    ∀ (P : LevelForms L n k ≃ₗ[ℝ] LevelForms L n k), (∀ ξ, IsConjugatedCurrent g ξ (P ξ)) →
    ∀ (v : LevelForms L n k) (ρ : edgeFormSpace L n k k) (r : ℝ),
    (∀ ξ, |linearForce a (quietPoint (links L n k d 0)) v ρ ξ| ≤ r * Wilson.weight ξ.1.val) →
    linkBound (tangentTransport (quietPoint (links L n k d 0)) v k) r → ∃ w : topVanishingGauges L n k,
      saddleSize (v + P (gaugeOrbitMap (unitPoint L n k) w.1)) ρ ≤ boundaryCount L n k * (K*r)^2 := by
  obtain ⟨K,hK,h⟩ := flat_solution ha hL hk; refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  intro n hn d g hg hx P hP v ρ r hf ho; obtain ⟨u,rfl⟩ := P.surjective v
  let base := unitPoint L n k; let T := tower_data hL hk hn
  have hX : base.fine ∈ fieldSpace L n k 0 := (unit_compact hL hn k).2 0 (Nat.zero_le _)
  rw [← hx] at hf ho
  have hd := det_of_gauge hg; have ht := Tower.GaugeCovarianceProof.restrictVertexFunction_mem hg k
  obtain ⟨Q,hQ⟩ := (adjoint_equivs T le_rfl ht).1; obtain ⟨p,rfl⟩ := Q.surjective ρ
  have hp (ξ) : (P ξ).1.val = adjointForm g ξ.1 := congrArg Prod.fst (hP ξ)
  have hforce (ξ : LevelForms L n k) : |linearForce a base u p ξ| ≤ r * Wilson.weight ξ.1.val := by
    have hξ := hf (P ξ); have hh := leftSecondDeriv_gauge T hg a hX P.toLinearMap hP u ξ
    simp only [LinearEquiv.coe_toLinearMap] at hh
    rw [linearForce,hh,hQ,tangentTransport_gauge T hd base (hP ξ) k le_rfl,
      Tower.LeftChartGauge.edgeFormPairing_adjointForm _ (det_restrict hd k), hp] at hξ
    simpa only [linearForce,Wilson.weight,linkNorm_rotate hg] using hξ
  rw [tangentTransport_gauge T hd base (hP u) k le_rfl] at ho
  simp only [linkBound,linkNorm_rotate ht] at ho; obtain ⟨w,hw⟩ := h n hn u p r hforce ho
  have he (z) : formValues (P z) = rotateValues g (formValues z) := hP z; refine ⟨w,?_⟩
  rw [← map_add,saddleSize,he,levelPairing_rotateValues hd,hQ, Tower.LeftChartGauge.edgeFormPairing_adjointForm _
    (det_restrict hd k),mul_pow, Real.sq_sqrt hK,mul_left_comm (boundaryCount L n k) K]
  exact hw

end

/-- The zero load case gives uniqueness modulo top-fixed gauge motion. -/
theorem winding_null (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) {g : Vertex L n k 0 → ComplexMatrix2} (hg : g ∈ gaugeGroupAt L n k 0)
    (hg' : gaugeTransformPoint g X = W) (P : LevelForms L n k ≃ₗ[ℝ] LevelForms L n k)
    (hP : ∀ ξ, IsConjugatedCurrent g ξ (P ξ)) {v : LevelForms L n k} {p : edgeFormSpace L n k k}
    (hf : ∀ ξ, linearForce a W v p ξ = 0) (ht : linkBound (tangentTransport W v k) 0) :
    p = 0 ∧ ∃ w : topVanishingGauges L n k, v + P (gaugeOrbitMap X w.1) = 0 := by
  obtain ⟨_,_,h⟩ := winding_solution ha hL hk
  obtain ⟨w,hw⟩ := h n hn hg hg' P hP v p 0 (fun ξ => by simp [hf]) ht
  obtain ⟨C,hC⟩ := (PauliCoordinates.edgeFormsEuclidean_of hL hn : EdgeFormsEuclidean L n k k).2
  obtain ⟨D,hD⟩ := (PauliCoordinates.levelFormsEuclidean_of hL hn : LevelFormsEuclidean L n k).2
  let u := v + P (gaugeOrbitMap X w.1)
  rw [saddleSize,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,← hC,← hD] at hw
  have hc : 0 ≤ C.inner p p := by simpa using C.re_inner_nonneg p
  have hd : 0 ≤ D.inner u u := by simpa using D.re_inner_nonneg u
  obtain ⟨hu,hp⟩ := (add_eq_zero_iff_of_nonneg hd hc).mp (le_antisymm hw (add_nonneg hd hc))
  exact ⟨C.definite _ hp,w,D.definite _ hu⟩

namespace CellMove
local notation "T" => Vertex L n k k
local notation "M" => ComplexMatrix2
variable {j : ℕ} {r : Vertex L n k k} {u v ξ η : LevelForms L n k}
open Finset

open Filter Topology
section
open Pauli GaugeChangeHessian CompactPointChain FibreActionProof
variable {p p' : edgeFormSpace L n k k}

/-- At a quiet point the soft part is diagonal in the noise variables. -/
def noiseCost (d : ℝ) (u : LevelForms L n k) : ℝ := ∑ i : Fin k, ∑ᶠ c : PositiveEdge L n k (i + 1),
    (meanRadius (levelField (quietPoint (links L n k d 0)) i) c.1).re *
      (ComplexMatrix2.halfTrace ((u.2 i).1 c.1 * (u.2 i).1 c.1)).re

/-- The same Wilson polarization computes the source and shows that
translation commutes with the linearized field equations. -/
theorem quiet_pair [NeZero L] [Fintype (Vertex L n k 0)] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (a : ℝ) (u ξ : LevelForms L n k) : 2 * RunningCouplingSlope.leftSecondDeriv
    (chainAction a) W u ξ = 2 * (∑ x, sitePair (finestMesh L k*d) 0 (spinField ξ.1) (spinField u.1) x).re +
    a * (noiseCost d (ξ+u) - noiseCost d ξ - noiseCost d u) := by
  have hx := quiet_flat hL hn k d
  have hh := H_plus hL hn d 0 (spinField ξ.1) (spinField u.1); unfold H at hh
  rw [mul_zero,plus_spin,← spin_exact ξ.1,← spin_exact u.1] at hh
  let F := RunningCouplingSlope.leftSecondDeriv (chainAction a) W
  have he (w) : F w w = Tower.leftSecondDeriv (plaquetteAction L n k) (links L n k d 0) w.1 w.1 +
      a * noiseCost d w := (quiet_derivatives hx a w).2
  have h : F (u+ξ) (u+ξ) = F u u + F ξ ξ + 2 * F u ξ := chain_polarization hx a u ξ
  rw [add_comm u ξ,he,he,he,Prod.fst_add,hh] at h; change 2 * F u ξ = _; linarith only [h]

theorem noise_move (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {w z : LevelForms L n k}
    (hw : ∀ i : Fin k, Slide r.val (w.2 i).val (z.2 i).val) : noiseCost d w = noiseCost d z := by
  refine sum_congr rfl fun i _ => edge_sum hL i.isLt r _ _ (fun x y e μ => ?_)
  have hh := ((quiet_motion (k:=k) hL hn d 0 i.isLt.le r.val).paired hL.pos e).mean hL hn i.isLt x y μ
  exact congrArg₂ (· * ·) (congrArg (fun A : M => (A.det ^ (1/2:ℂ)).re) hh)
    (congrArg (fun A : M => (ComplexMatrix2.halfTrace (A*A)).re) (hw i x y e μ))

theorem site_move [Fintype (Vertex L n k 0)] (hL : 0 < L) (θ : ℝ)
    (h : MovesForms r.val u v) (h' : MovesForms r.val ξ η) :
    ∑ x, sitePair θ 0 (spinField ξ.1) (spinField u.1) x = ∑ x, sitePair θ 0 (spinField η.1) (spinField v.1) x := by
  let d := step r 0
  have moved {w z : LevelForms L n k} (hw : MovesForms r.val w z) (y μ) :
      spinField z.1 (Bond.forwardFrom (y+d) μ) = spinField w.1 (Bond.forwardFrom y μ) := funext fun i => by
    simp only [spinField,hw.1 y _ (along hL (Nat.zero_le k) r y) μ,d]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  refine sum_congr rfl fun x _ => ?_
  simp only [sitePair,facePair,Pauli.curl,bySite,Equiv.coe_fn_mk,Equiv.coe_addRight,
    add_right_comm x d,moved h,moved h']
  rfl

theorem moved_force (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (h : MovesForms r.val u v)
    (h' : MovesForms r.val ξ η) (hp : Slide r.val p.val p'.val) : linearForce a W u p ξ = linearForce a W v p' η := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  have hs : noiseCost d (ξ+u) = noiseCost d (η+v) :=
    noise_move (r:=r) hL hn fun i x y e μ => congrArg₂ (· + ·) (h'.2 i x y e μ) (h.2 i x y e μ)
  rw [linearForce,linearForce,(pairing hL (le_refl k) hp (h'.tangent hL hn d 0 le_rfl))]
  refine congrArg (· - _) (mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) ?_)
  rw [quiet_pair hL hn,quiet_pair hL hn,hs,
    noise_move (w:=u) (z:=v) hL hn h.2,noise_move (w:=ξ) (z:=η) hL hn h'.2,site_move hL.pos _ h h']

variable (hresp : TrialResponse a d v p)
include hresp

theorem force_same (hL : Conventions.IsAdmissibleBlockingFactor L) (h : MovesForms r.val ξ η) :
    linearForce a W v p ξ = linearForce a W v p η := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  rw [hresp.force,hresp.force]; simp only [Wilson.transverseForce,finsum_eq_sum_of_fintype]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (step r 0))]
  exact Finset.sum_congr rfl fun x _ => by rw [h.1 x _ (along hL.pos (Nat.zero_le k) r x) 1]; rfl

theorem output_same (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : T) (μ : Fin 4) :
    tangentTransport W v k (Bond.forwardFrom x μ) = tangentTransport W v k (Bond.forwardFrom y μ) := by
  let c := Bond.forwardFrom x μ
  have hu (z : T) (t : ℝ) : levelField (quietPoint (links L n k d t)) k (Bond.forwardFrom z μ) = levelField
    (quietPoint (links L n k d t)) k c := (quiet_motion (k:=k) hL hn d t le_rfl (x.val - z.val)).pos z x rfl μ
  have h (z : T) : HasDerivAt (fun t => levelField (quietPoint (links L n k d t)) k c - linkAxis L 0 d t μ)
    ((Complex.I • tangentTransport W v k (Bond.forwardFrom z μ)) * levelField W k c) 0 := by
    simpa only [hu z] using hresp.top z μ
  have hunit := ((quiet_flat hL hn k d).2 k le_rfl).1 c trivial
  exact GaugeChangeHessian.I_smul_mul_cancel (FibreActionProof.isUnit_det_of_compact hunit) ((h x).unique (h y))
end

variable {p : edgeFormSpace L n k k}

/-! Every top-cell translate of the difference between the measured
and trial velocities arises from another top-fixed gauge choice. -/
theorem changes (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    (hresp : TrialResponse a d v p) (r : T) : (∀ ξ, linearForce a W (transport r v - v) (pull r p - p) ξ = 0) ∧
      linkBound (tangentTransport W (transport r v - v) k) 0 := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  have hx := quiet_flat hL hn k d
  have ht := GaugeChangeHessian.topDeriv_spec (tower_data hL hk hn).orientation hx
  have hm := moves hL.pos r v
  constructor
  · intro ξ; have hξ := pushes hL.pos r ξ
    have hf : linearForce a W (transport r v) (pull r p) ξ = linearForce a W v p ξ :=
      (moved_force hL hn hm hξ (slide hL.pos le_rfl r p)).trans (force_same hresp hL hξ).symm
    simp only [linearForce,top_sum,GaugeChangeHessian.leftSecondDeriv_eq_hessian hx] at hf ⊢
    simp only [Submodule.coe_sub,Pi.sub_apply,sub_mul,map_sub,sub_apply,sum_sub_distrib]; linarith only [hf]
  intro x μ; have hh := hm.tangent hL hn d 0 le_rfl x _ (along hL.pos le_rfl r x) μ
  have he : tangentTransport W (transport r v) k (Bond.forwardFrom x μ) =
    tangentTransport W v k (Bond.forwardFrom x μ) := hh.trans (output_same hresp hL hn _ x μ)
  rw [← ht,map_sub,Submodule.coe_sub,Pi.sub_apply,ht,ht,he,sub_self,norm_zero]

theorem translated (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) {g : Vertex L n k 0 → M} (hg : g ∈ gaugeGroupAt L n k 0)
    (hg' : gaugeTransformPoint g X = W) (P : LevelForms L n k ≃ₗ[ℝ] LevelForms L n k)
    (hP : ∀ ξ, IsConjugatedCurrent g ξ (P ξ)) (hresp : TrialResponse a d v p) (r : T) : pull r p = p ∧
    ∃ w : topVanishingGauges L n k, transport r v = v - P (gaugeOrbitMap X w.1) := by
  obtain ⟨hf,ht⟩ := changes hL hk hn hresp r
  obtain ⟨hp,w,hw⟩ := winding_null ha hL hk hn hg hg' P hP hf ht; refine ⟨sub_eq_zero.mp hp,w,?_⟩
  rw [sub_add_eq_add_sub,sub_eq_zero] at hw; exact eq_sub_iff_add_eq.mpr hw
end CellMove
end YangMills.Construction.RunningCouplingSlope.Helix
end

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open scoped Topology
open Filter Tower Matrices TheStatementsProvedTogether FibreActionProof Helix
variable {L n k : ℕ} {a d : ℝ}
section
open scoped Quaternion Real
open HelicalTwist TorusFields SlopeCoefficient MinimizerHessian FirstVariationProof PeriodicLattice
open BlockAverages (UnitQuaternion expUnit)

section
open scoped Matrix.Norms.L2Operator

local notation "M" => ComplexMatrix2
variable {v : Vertex L n k 0 → M}

/-! A top-fixed gauge can vary along the minimizing curve without changing
either the top constraint or the exact value of the normalized free energy. -/
noncomputable def move (v : Vertex L n k 0 → ComplexMatrix2)
    (w : topVanishingGauges L n k) (t : ℝ) (x : Vertex L n k 0) := v x * gaugeExpCurve w.1.val t x

theorem move_base (w : topVanishingGauges L n k) : move v w 0 = v := funext fun x => by
  simp [move,gaugeExpCurve,ComplexMatrix2.matExp]

theorem move_zero (t : ℝ) : move v 0 t = v := funext fun x => by simp [move,gaugeExpCurve,ComplexMatrix2.matExp]

theorem move_restrict [NeZero L] (w : topVanishingGauges L n k) (t : ℝ) :
    restrictVertexFunction k (move v w t) = restrictVertexFunction k v := funext fun x => by
  change restrictVertexFunction k v x * gaugeExpCurve (restrictVertexFunction k w.1.val) t x = _
  simp [gaugeExpCurve,vanishing_at_top w x,ComplexMatrix2.matExp]

theorem move_lifts [NeZero L] (hv : Lifts v (undo L n d))
    (w : topVanishingGauges L n k) (t : ℝ) : Lifts (move v w t) (undo L n d) := by
  refine ⟨fun x => compact_mul_mem (hv.1 x)
    (gaugeExpCurve_mem_compact (MinimizerDrift.vertexFunction_apply_mem w.1) t x),?_⟩
  simpa only [move_restrict] using! hv.2

/-- The two winding curves only need nonvanishing on a smooth stationary branch.
The determinant estimate in the left chart works at order two on this branch. -/
theorem pinned_reads (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (d : ℝ) : ∃ (X : ℝ → ChainPoint L n k) (μ : ℝ → edgeFormSpace L n k k), X 0 =
    unitPoint L n k ∧ μ 0 = 0 ∧ SmoothPoint X ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Reads a (spinPath (2*L^n) d t) (X t) (μ t) := by
  classical
  have : NeZero L := ⟨hL.pos.ne'⟩
  let V := spinPath (2*L^n) d; have hV : SmoothPath V := smooth_expAlong _
  have ht : Tendsto V (𝓝 0) (𝓝 (TorusFields.trivialField _)) := by
    have hv : Continuous V := continuous_pi fun _ => continuous_pi fun _ =>
      TorusFields.continuous_expUnit.comp (by fun_prop)
    simpa only [hV.1] using hv.tendsto 0
  let P (t : ℝ) (X : ChainPoint L n k) (μ : edgeFormSpace L n k k) := (∃ W, RepresentsTorusField W (V t) ∧
    IsMinimizerOver a W X) ∧ RepresentsMinimizerChain a 1 (V t) X ∧ IsTopMultiplier a X μ
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ X μ, P t X μ ∧ (t = 0 → X = unitPoint L n k ∧ μ = 0) := by
    have hP := minimizerRepresentsChainNearTrivial_holds minimizer_near_trivial_field contourMean_eq_frame
    filter_upwards [ht.eventually (hP a ha L hL k n hk hn 1 one_pos le_rfl)] with t h
    by_cases hz : t = 0
    · subst t; obtain ⟨hr,hm,hp,hμ,_⟩ := flat_origin ha hL hn k
      refine ⟨unitPoint L n k,0,?_,fun _ => ⟨rfl,rfl⟩⟩; unfold P
      rw [hV.1]; exact ⟨⟨_,hr,hm⟩,hp,hμ⟩
    obtain ⟨W,hw⟩ := represent_top hL hk hn (V t)
    obtain ⟨X,hx,hr⟩ := h W hw; obtain ⟨μ,hμ⟩ := have_sources hL hk hn hx
    exact ⟨X,μ,⟨⟨W,hw,hx⟩,hr,hμ⟩,fun he => (hz he).elim⟩
  obtain ⟨X,hX⟩ := hp.choice; obtain ⟨μ,hμ⟩ := hX.choice
  obtain ⟨hx,hm⟩ := hμ.self_of_nhds.2 rfl
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), P t (X t) (μ t) := hμ.mono fun _ h => h.1
  have hs := smooth_chain normalized_mean_deriv_at_one hL hn (V := V) (X := X)
    (fun j _ => smooth_levels minimizer_is_block_map ha hL one_pos le_rfl
    (Nat.mul_le_mul_left 2 (Nat.le_self_pow hn.ne' L)) hV (k-j) k) (hr.mono fun _ h => h.2.1)
  have hx' : SmoothPoint X := ⟨fun b => (hs.1 b).1,fun i c => (hs.2 i c).1⟩
  have hJ : UnitJetAt 2 X := by
    refine ⟨hx,hr.mono fun t h => ?_,hx'.coords⟩
    obtain ⟨_,_,hX⟩ := h.1; exact hX.compact
  have hg := (hJ.ghost_det hL hk hn).continuousAt.eventually_ne
    (show LinearMap.det (ghostBlockOperator (X 0)) ≠ 0 by rw [hx]; exact flat_ghost hL hk hn)
  refine ⟨X,μ,hx,hm,hx',?_⟩
  filter_upwards [hr,hg,
    ht.eventually (calibrated ha hL hk hn (flat_ghost hL hk hn)).2] with t hr hg hcal
  obtain ⟨W,hw,hmin⟩ := hr.1; exact ⟨hr.1,hr.2.1,hr.2.2, (hcal W hw _ hmin hr.2.1 _ hr.2.2 hg).2⟩

theorem smooth_move [NeZero L] (hv : Lifts v (undo L n d)) {X : ℝ → ChainPoint L n k} (hx : SmoothPoint X)
    (w : topVanishingGauges L n k) : SmoothPoint (fun t => gaugeTransformPoint (move v w t) (X t)) := by
  have h (x) : ContDiffAt ℝ 2 (fun t => move v w t x) 0 := by
    simp only [move,gaugeExpCurve,Complex.coe_smul]
    exact contDiffAt_const.mul (SmoothChain.contDiffAt_matExp_I (contDiffAt_id.smul contDiffAt_const))
  have hi (x) := SmoothChain.contDiffAt_matInv (h x) (isUnit_det_of_compact ((move_lifts hv w 0).1 x))
  exact ⟨fun b => ((h _).mul (hx.fine b)).mul (hi _), fun i c => ((h _).mul (hx.noise i c)).mul (hi _)⟩

theorem rotated_derivative (P R u v : M) {F : ℝ → M} {q : M} (h₀ : F 0 = 1) (hF : HasDerivAt F q 0) :
    HasDerivAt (fun t => P * Wilson.turn (-u) t * F t * (R * Wilson.turn (-v) t)⁻¹)
      (P * (q + (Complex.I • v - Complex.I • u)) * R⁻¹) 0 := by
  simp only [Matrix.mul_inv_rev]
  have h := (((Wilson.turn_deriv (-u)).const_mul P).mul hF).mul ((Wilson.turn_deriv_inv (-v)).mul_const R⁻¹)
  refine h.congr_deriv ?_
  simp only [Wilson.turn_zero,h₀,Pi.mul_apply,smul_neg,neg_neg,
    show (1:M)⁻¹ = 1 by simp,one_mul,mul_one]
  noncomm_ring

/-! The relative tangent between two gauge choices is exactly the gauge
orbit. The derivative of the original minimizer cancels. -/
theorem move_edge {g : M} (hg : g ∈ PeriodicLattice.compactGaugeGroup)
    (h p q : M) {x : ℝ → M} (hx : DifferentiableAt ℝ x 0) (h0 : x 0 = 1) :
    HasDerivAt (fun t => g * Wilson.turn (-p) t * x t * (h * Wilson.turn (-q) t)⁻¹ - g * x t * h⁻¹)
      ((Complex.I • ComplexMatrix2.conjugateBy g (q - p)) * (g * 1 * h⁻¹)) 0 := by
  have hd := rotated_derivative g h p q h0 hx.hasDerivAt
  refine (hd.sub ((hx.hasDerivAt.const_mul g).mul_const h⁻¹)).congr_deriv ?_
  rw [mul_add,add_mul,add_sub_cancel_left,mul_one,← mul_assoc,Matrix.smul_mul,
    MinimizerHessian.conjugateBy_mul hg,← Matrix.mul_smul,smul_sub]

theorem move_tangent [NeZero L] (hv : v ∈ gaugeGroupAt L n k 0) {X : ℝ → ChainPoint L n k}
    (hx : SmoothPoint X) (h0 : X 0 = unitPoint L n k) (w : topVanishingGauges L n k) {ζ ζ' : LevelForms L n k}
    (hζ : formValues ζ = gaugeOrbitValues (unitPoint L n k) w.1) (h : IsConjugatedCurrent v ζ ζ') : HasDerivAt
    (fun t => toCoordinates (gaugeTransformPoint (move v w t) (X t)) - toCoordinates (gaugeTransformPoint v (X t)))
    (toAlgebraValues ζ' * toCoordinates (gaugeTransformPoint v (unitPoint L n k))) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have he : toAlgebraValues ζ' i = ComplexMatrix2.conjugateBy (v (gaugeSource i)) (toAlgebraValues ζ i) := by
    rcases i with b | ⟨j,c⟩
    · change Complex.I • (ζ'.1 : Edge L n k 0 → M) b.1 = _
      rw [show (ζ'.1 : Edge L n k 0 → M) = adjointForm v ζ.1 from congrArg Prod.fst h,
        Tower.LeftChartGauge.adjointForm_of_positive _ _ b.2]
      exact (Tower.GaugeCovarianceProof.conjugateBy_smul _ _ _).symm
    · change Complex.I • (ζ'.2 j : Edge L n k (j+1) → M) c.1 = _
      rw [conjugated_level h j c.2]; exact (Tower.GaugeCovarianceProof.conjugateBy_smul _ _ _).symm
  have hs := contDiffAt_pi.mp hx.coords i
  have hg (v : Vertex L n k 0 → M) (Y : ChainPoint L n k) : toCoordinates (gaugeTransformPoint v Y) i =
        v (gaugeSource i) * toCoordinates Y i * (v (gaugeTarget i))⁻¹ := by cases i <;> rfl
  have h1 : toCoordinates (unitPoint L n k) i = 1 := by cases i <;> rfl
  simp only [Pi.sub_apply,Pi.mul_apply,hg,he,gaugeOrbit_algebra hζ,h1,
    Tower.GaugeCovarianceProof.conjugateBy_smul,show ∀ x : M, ComplexMatrix2.conjugateBy 1 x = x
      from fun x => by simp [ComplexMatrix2.conjugateBy]]
  exact move_edge (hv (gaugeSource i)) (v (gaugeTarget i)) (w.1.val (gaugeSource i))
    (w.1.val (gaugeTarget i)) (hs.differentiableAt (by norm_num)) (by rw [h0,h1])

/-! A top-fixed gauge can vary along the minimizing curve without changing
either the top constraint or the exact value of the normalized free energy. -/
theorem shared_branch [NeZero L] (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) (hv : Lifts v (undo L n d))
    (hflat : gaugeTransformPoint v (unitPoint L n k) = quietPoint (links L n k d 0)) :
    ∃ X : ℝ → ChainPoint L n k, X 0 = unitPoint L n k ∧ SmoothPoint X ∧
      (∀ᶠ t in 𝓝 (0:ℝ), RepresentsMinimizerChain a 1 (spinPath (2*L^n) d t) (X t)) ∧
      ∃ μ, ∀ w : topVanishingGauges L n k, SmoothBranch a L n k d
        (fun t => gaugeTransformPoint (move v w t) (X t)) μ := by
  obtain ⟨X,μ,hx,hm,hsx,hr⟩ := pinned_reads ha hL hk hn d
  have T := tower_data hL hk hn
  obtain ⟨C,hC⟩ := (adjoint_equivs T le_rfl (GaugeCovarianceProof.restrictVertexFunction_mem hv.1 k)).1
  refine ⟨X,hx,hsx,hr.mono (fun _ h => h.levels),fun t => C (μ t),fun w => ?_⟩
  have hy := smooth_move hv hsx w
  have hh := hr.mono fun t ht => rotate_reads (ν := C (μ t)) hL hk hn hd ht
    (move_lifts hv w t) (by rw [move_restrict,hC])
  have hmin := hh.mono fun _ h => h.1
  refine ⟨by simp only [move_base,hx,hflat],by rw [hm,map_zero],hy, smooth_sources hL hk hn hy hmin,hmin,?_⟩
  unfold Aligned; filter_upwards [hr,hh] with t ht h
  have := hL.pos; rw [ht.energy,h.2,mul_div_cancel₀ _ (by positivity)]

end


/-! A second quantized winding makes the transverse endpoint flat.
The step identity uses centered representatives also at the seam. -/
theorem endpoint_lift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hd : d = angle L n ∨ d = 0)
    (k : ℕ) : ∃ v ∈ gaugeGroupAt L n k 0, gaugeTransformPoint v (unitPoint L n k) = quietPoint (links L n k 0 d) := by
  have hJ : ‖directionJ‖ = 1 := by
    change ‖(directionJ : ℍ)‖ = 1; rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
    simp [directionJ,HelicalTwist.axis]
  suffices h : ∀ i : Fin 4, qmat (if i = 1 then expUnit ((finestMesh L k * d) • directionJ) else 1) =
      linkAxis L k 0 d i by
    obtain ⟨v,hv,_,_,he⟩ := phase_lift hL hn hd k 1 directionJ hJ 0 d h; exact ⟨v,hv,he⟩
  intro i; by_cases hi : i = 1
  · subst i; rw [if_pos rfl,qaxisJ]; simp [linkAxis,Quiet.axis]
  simp [linkAxis,hi,Quiet.axis,ComplexMatrix2.matExp]; exact SoftAverages.quaternionToMatrix_one
end

open scoped Matrix.Norms.L2Operator
open Helix.CellMove

open PeriodicLattice in
private theorem probe_slots [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {μ : Fin 4} {i : Fin 3} {A : LevelForms L n k} (he : extendCell hL hn k (probe L k μ i) = (A,0)) :
    A.2 = 0 ∧ ∀ x ν, A.1.val (Bond.forwardFrom x ν) = if ν = μ then permanent L k i else 0 := by
  constructor
  · refine funext fun j => cell_ext hL hn j.isLt fun ν a r => ?_
    have h := extend_noise hL hn (probe L k μ i) j ν a r; rwa [he] at h
  intro x ν; obtain ⟨⟨a,r⟩,rfl⟩ := (cellSite (k:=k) hL hn (Nat.zero_le k)).surjective x
  have h := extend_fine hL hn (probe L k μ i) ν a r; rw [he] at h
  by_cases hv : ν = μ <;> simpa [probe,unitProbe,permanent,hv] using! h

open PeriodicLattice in
/-- Read the two affine generators directly off the positive edges of
one cell. Their noise and multiplier components vanish. -/
private theorem probe_coords [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (k : ℕ) (μ : Fin 4) (i : Fin 3) : ∃ A : LevelForms L n k, extendCell hL hn k (probe L k μ i) = (A,0) ∧
      toAlgebraValues A = Sum.elim (fun c => if c.property.choose = μ
        then Complex.I • permanent L k i else 0) (fun _ => 0) := by
  let z := probe L k μ i; let Y := extendCell hL hn k z
  have h : Y = (Y.1,0) := Prod.ext rfl (cell_ext hL hn le_rfl fun ν a r => extend_multiplier hL hn z ν a r)
  obtain ⟨hz,hf⟩ := probe_slots hL hn (μ:=μ) (i:=i) h
  refine ⟨Y.1,h,funext fun e => ?_⟩; rcases e with c | ⟨j,c⟩
  · have he : c.1 = Bond.forwardFrom c.1.source c.property.choose :=
      Bond.ext rfl (sub_eq_iff_eq_add'.mp c.property.choose_spec)
    change Complex.I • Y.1.1.val c.1 = _; rw [he,hf]; simp only [Sum.elim_inl]
    split <;> simp
  · change Complex.I • (Y.1.2 j).val c.1 = 0; rw [hz,Pi.zero_apply,Submodule.coe_zero,Pi.zero_apply,smul_zero]

open PeriodicLattice Pauli Helix.Uniform GaugeChangeHessian CompactPointChain in
/-- Polarization against the constant transverse ray kills the soft
noise and reads precisely the zero momentum Wilson column. -/
private theorem probe_force [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {B : LevelForms L n k} (he : extendCell hL hn k (probe L k 1 1) = (B,0))
    (a d : ℝ) (ξ : LevelForms L n k) : RunningCouplingSlope.leftSecondDeriv (chainAction a)
    (quietPoint (links L n k d 0)) B ξ = Wilson.transverseForce d ξ.1.val := by
  let : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  let z := finestMesh L k
  let p : Col := ![0,z,0]
  obtain ⟨hzero,hb⟩ := probe_slots hL hn he
  have hy (x μ) : spinField B.1 (Bond.forwardFrom x μ) = (1:ℂ) • (Pi.single 1 p : Ray) μ := funext fun i => by
    simp only [spinField,hb,one_smul,Pi.single_apply]; split
    · fin_cases i <;> simp [p,permanent,z,← Complex.coe_smul,PauliCoefficients.of_family,Fin.rev]
    · simp
  have hw : Wave (L:=L) (n:=n) (k:=k) 0 (fun _ => 1) := by intro x μ; simp [FlatMode.ph]
  have hh := quiet_pair (d:=d) hL hn a B ξ; rw [site_column _ _ _ _ _ _ _ hw hy] at hh
  have hf (x) : ((1:ℂ) * sixRows 0 (z*d) 0 (readAt (spinField ξ.1) x) (Pi.single 1 p)).re =
      4 * Real.sin (z*d)^2 * Wilson.tr (ξ.1.1 (Bond.forwardFrom x 1) * permanent L k 1) := by
    have hg : generator p = permanent L k 1 := by
      simpa only [hb,ite_true,readAt,hy,Pi.single_eq_same,one_smul] using (spinField_eq B.1 x 1).symm
    rw [one_mul,transverse_mode (z*d) z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,← generator_pair,hg,← spinField_eq]
    congr 1; change _ = (1/2:ℝ) * (Matrix.trace (ξ.1.1 (Bond.forwardFrom x 1) * permanent L k 1)).re
    simp [ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace,Complex.mul_re]
  rw [Complex.re_sum] at hh
  have hu : noiseCost d (ξ+B) = noiseCost d ξ := by simp [noiseCost,hzero]
  have hz : noiseCost d B = 0 := by simp [noiseCost,hzero,ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace]
  rw [hu,hz,sub_self,sub_zero,mul_zero,add_zero] at hh
  rw [Wilson.transverseForce,finsum_eq_sum_of_fintype]; apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  exact hh.trans (congrArg (fun v : ℝ => 2 * v) (Finset.sum_congr rfl fun x _ => hf x))

theorem plane (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : ∃ A B : LevelForms L n k,
    PlaneIdentity A B ∧ extendCell hL hn k (probe L k 0 2) = (A,0) ∧ extendCell hL hn k (probe L k 1 1) = (B,0) := by
  letI : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨A,hx,hA⟩ := probe_coords hL hn k 0 2
  obtain ⟨B,hy,hB⟩ := probe_coords hL hn k 1 1; refine ⟨A,B, @fun d s t => ?_,hx,hy⟩
  have e : expChart (toCoordinates (quietPoint (links L n k d 0)))
      (toAlgebraValues ((s-d) • A + t • B)) = toCoordinates (quietPoint (links L n k s t)) := funext fun i => by
    rw [expChart_apply,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hA,hB]
    rcases i with c | z
    · change _ * (fieldOfPositiveValues (linkValue L n k (d,0)) c.1) = fieldOfPositiveValues (linkValue L n k (s,t)) c.1
      rw [MeanStableFields.fieldOfPositiveValues_of_pos _ c.2,MeanStableFields.fieldOfPositiveValues_of_pos _ c.2]
      by_cases h : c.property.choose = 0
      · have h' : c.property.choose ≠ 1 := by rw [h]; decide
        simp only [Sum.elim_inl,if_pos h,if_neg h',smul_zero,add_zero,linkValue,linkAxis,axis_generator]
        exact translate_exp _ _ _
      by_cases h' : c.property.choose = 1
      · simp [h',linkValue,linkAxis,axis_generator,ComplexMatrix2.matExp]
      · simp [h,h',linkValue,linkAxis,ComplexMatrix2.matExp]
    · simp [toCoordinates,quietPoint,ComplexMatrix2.matExp]
  have hs (x y : ℝ) : (quietPoint (links L n k x y)).fine ∈ fieldSpace L n k 0 := links_mem hL hn (x,y)
  rw [← ofCoordinates_expChart,e,ofCoordinates_toCoordinates (hs s t)]

section
local notation "M" => ComplexMatrix2
local notation "X" => unitPoint L n k
local notation "V" => FullForms L n k
variable {v : Vertex L n k 0 → M}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Gauge transport identifies the full winding germ with the trivial
germ by an invertible linear change of fluctuation variables. -/
noncomputable def local_cost (a : ℝ) (Y : ChainPoint L n k) (x : V) := state_cost a (expMove x.1 Y) x.2

theorem rotate_germ [FiniteDimensional ℝ E] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) (hv : v ∈ gaugeGroupAt L n k 0) {P : V ≃ₗ[ℝ] V} (hP : ∀ x, IsConjugatedCurrent v x.1 (P x).1 ∧
    (P x).2.val = adjointForm (restrictVertexFunction k v) x.2.val) (B : E →ₗ[ℝ] V) :
    (fun x => local_cost a (gaugeTransformPoint v X) (P (B x))) =ᶠ[𝓝 0] (fun x => local_cost a X (B x)) := by
  letI : NeZero L := ⟨hL.pos.ne'⟩
  filter_upwards [(unit_jet hL hk hn ((LinearMap.fst ℝ _ _).comp B)).germ] with x hx
  rw [local_cost,expMove_gauge (det_of_gauge hv) X (hP (B x)).1]
  exact cost_rotation (a:=a) (p:=(B x).2) (p':=(P (B x)).2) hL hk hn hv hx (hP (B x)).2

/-- A constant gauge leaves the unit point fixed. Its linear action
therefore preserves the first variation of the chart cost. -/
theorem colour_derivative [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hs : DifferentiableAt ℝ (local_cost a X) 0) {R : M}
    (hr : R ∈ PeriodicLattice.compactGaugeGroup) : Colour.Invariant (fderiv ℝ (local_cost a X) 0).toLinearMap R := by
  let v : Vertex L n k 0 → M := fun _ => R
  have hv : v ∈ gaugeGroupAt L n k 0 := fun _ => hr
  obtain ⟨P,hP⟩ := full_rotation hL hk hn hv
  have h0 : gaugeTransformPoint v X = X := by
    simp [gaugeTransformPoint,v,unitPoint,restrictVertexFunction,PeriodicLattice.restrictGaugeMap,
      Matrix.mul_nonsing_inv _ (isUnit_det_of_compact hr)]
  refine ⟨P,hP,fun x => ?_⟩
  have h := rotate_germ (a:=a) hL hk hn hv hP (LinearMap.toSpanSingleton ℝ V x)
  simp only [h0,LinearMap.toSpanSingleton_apply,map_smul] at h
  change fderiv ℝ (local_cost a X) 0 (P x) = fderiv ℝ (local_cost a X) 0 x
  simpa only [← hs.lineDeriv_eq_fderiv, lineDeriv, zero_add] using h.deriv_eq

/-- Smoothness and zero first variation pass to every pure gauge by
the same linear change of coordinates. -/
theorem gauged_cost [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    (hs : ContDiffAt ℝ 2 (local_cost a X) 0) (hv : v ∈ gaugeGroupAt L n k 0) : ContDiffAt ℝ 2 (local_cost a
    (gaugeTransformPoint v X)) 0 ∧ HasFDerivAt (local_cost a (gaugeTransformPoint v X)) (0 : V →L[ℝ] ℝ) 0 := by
  have := finite_full hL hn k
  obtain ⟨P,hP⟩ := full_rotation hL hk hn hv
  let R := P.symm.toLinearMap.toContinuousLinearMap
  have he : local_cost a (gaugeTransformPoint v X) =ᶠ[𝓝 0] local_cost a X ∘ R := by
    filter_upwards [rotate_germ (a:=a) hL hk hn hv hP P.symm.toLinearMap] with x hx
    change local_cost a (gaugeTransformPoint v X) (P (P.symm x)) = _ at hx
    rwa [LinearEquiv.apply_symm_apply] at hx
  have hc : ContDiffAt ℝ 2 (local_cost a X) (R 0) := by rw [map_zero]; exact hs
  have hz : HasFDerivAt (local_cost a X) (0 : V →L[ℝ] ℝ) (R 0) := by
    rw [map_zero]
    have h := hs.differentiableAt (by norm_num); have hA := colour_derivative hL hk hn h Colour.axial_mem
    have hB := colour_derivative hL hk hn h flip_mem
    apply h.hasFDerivAt.congr_fderiv; apply ContinuousLinearMap.ext
    exact fun x => Colour.vanishing hA hB x
  exact ⟨(hc.comp 0 R.contDiff.contDiffAt).congr_of_eventuallyEq he,
    ((hz.comp 0 R.hasFDerivAt).congr_of_eventuallyEq he).congr_fderiv (ContinuousLinearMap.zero_comp R)⟩

end

/-- Retain the minimizing path through the interior gauge change. -/
def MovedMinima (a d : ℝ) (Y : ℝ → ChainPoint L n k) : Prop := ∃ (v : Vertex L n k 0 → ComplexMatrix2)
    (w : topVanishingGauges L n k), Lifts v (undo L n d) ∧ WindingGauge d v ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∃ X : ChainPoint L n k,
    Y t = gaugeTransformPoint (move v w t) X ∧ RepresentsMinimizerChain a 1 (spinPath (2*L^n) d t) X

/-! Every interior gauge produces a normalized chart. Its field error
changes by the transported gauge orbit and its dual error is unchanged. -/
theorem gauge_family [NeZero L] (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) :
    ∃ v : Vertex L n k 0 → ComplexMatrix2, Lifts v (undo L n d) ∧
      gaugeTransformPoint v (unitPoint L n k) = quietPoint (links L n k d 0) ∧
      ∃ (P : LevelForms L n k ≃ₗ[ℝ] LevelForms L n k)
        (D : topVanishingGauges L n k → LevelForms L n k) (p : edgeFormSpace L n k k),
        (∀ ξ, IsConjugatedCurrent v ξ (P ξ)) ∧
        (∀ w : topVanishingGauges L n k, D w = D 0 - P (gaugeOrbitMap (unitPoint L n k) w.1)) ∧
        ∀ w, TrialResponse a d (D w) p ∧ ∃ f : ℝ → FullForms L n k, ContDiffAt ℝ 2 f 0 ∧ f 0 = 0 ∧
          extendCell hL hn k (probe L k 1 1) - deriv f 0 = (D w,p) ∧
          Aligned a L n k d (local_cost a (quietPoint (links L n k d 0)) ∘ f) ∧ MovedMinima a d (localPoint d ∘ f) := by
  obtain ⟨v,hv,hwind,hflat⟩ := flat_lift hL hn hd k
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨X,h0,hx,hrep,p,hy⟩ := shared_branch ha hL hk hn hd hv hflat
  obtain ⟨A,B,hAB,_,hxB⟩ := plane hL hn k
  choose u hu₀ hu hpath using fun w => (hy w).chart hL hk hn
  let D w := B - deriv (u w) 0
  have hδ (w) := trial_response hL hk hn hAB (probe_force hL hn hxB a d) (hy w) (hu₀ w) (hu w) (hpath w)
  obtain ⟨P,hP⟩ := level_rotation (tower_data hL hk hn) hv.1
  have hD (w : topVanishingGauges L n k) : D w = D 0 - P (gaugeOrbitMap (unitPoint L n k) w.1) := by
    have hm := move_tangent hv.1 hx h0 w ((unit_maps hL hk hn).orbit_spec w.1) (hP _); rw [hflat] at hm
    have hp := (hδ 0).2; simp only [move_zero] at hp
    apply variation_injective (quiet_flat hL hn k d)
    conv_rhs => rw [variation,map_sub,sub_mul]
    apply (hδ w).2.unique; refine (hp.sub hm).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; abel
  refine ⟨v,hv,hflat,P,D,-deriv p 0,hP,hD,fun w =>
    ⟨(hδ w).1,fun t => (u w t,p t),(hu w).prodMk (hy w).multiplier,Prod.ext (hu₀ w) (hy w).dual,
      ?_,?_,v,w,hv,hwind,?_⟩⟩
  · have hf := ((hu w).differentiableAt (by norm_num)).hasDerivAt.prodMk
      ((hy w).multiplier.differentiableAt (by norm_num)).hasDerivAt
    rw [hxB,hf.deriv,Prod.mk_sub_mk,zero_sub]
  · have ha := (hy w).aligned; unfold Aligned at ha ⊢
    filter_upwards [hpath w,ha] with t ht h
    simpa only [Function.comp_apply,local_cost,state_cost,ht] using! h
  filter_upwards [hpath w,hrep] with t ht ht' using ⟨X t,ht,ht'⟩
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
