import YangMills.ConstantLinks.TangentFixed


namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open Tower Matrices TheStatementsProvedTogether FibreActionProof
variable {r L n k j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "M" => ComplexMatrix2

/-! Edge tests and the two Hessians preserve the order
of differentiability of the chain in the left chart. -/
def EdgeJetAt (r : ℕ) (f : E → Edge L n k j → M) : Prop :=
  ∀ b : PositiveEdge L n k j, ContDiffAt ℝ r (fun x => f x b.1) 0

theorem EdgeJetAt.linear [FiniteDimensional ℝ E] (p : E →ₗ[ℝ] edgeFormSpace L n k j) :
    EdgeJetAt r (fun x => (p x).val) :=
  fun b =>
    let ev := (LinearMap.proj b.1).comp ((edgeFormSpace L n k j).subtype.comp p)
    ev.toContinuousLinearMap.contDiff.contDiffAt

open GaussianConstraint

/-! The real saddle from its quadratic and mixed entries. The first
block is obtained by polarization, including the constraint term. -/
theorem saddle_jet {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (v : InnerProductSpace.Core ℝ V) (w : InnerProductSpace.Core ℝ W) (A : E → V →ₗ[ℝ] V)
    (B : E → V →ₗ[ℝ] W) (Q : E → V → ℝ) (he : ∀ᶠ x in 𝓝 (0:E), (∀ p q, v.inner p (A x q) = v.inner (A x p) q) ∧ ∀ p,
    v.inner p (A x p) = Q x p) (hq : ∀ p, ContDiffAt ℝ r (fun x => Q x p) 0) (hb : ∀ p q, ContDiffAt ℝ r
    (fun x => w.inner (B x p) q) 0) : ContDiffAt ℝ r (fun x => saddleDetOfCores v w (A x) (B x)) 0 := by
  let := v.toNormedAddCommGroup
  let := InnerProductSpace.ofCore v.toCore
  let := w.toNormedAddCommGroup
  let := InnerProductSpace.ofCore w.toCore
  refine jet_prod_det v w (A:=fun x => saddlePointOperator (A x) (B x)) ?_ (fun u y => hb u.1 y)
  intro u y; change ContDiffAt ℝ r (fun x => ⟪A x u.1 + LinearMap.adjoint (B x) u.2,y⟫_ℝ) 0
  apply ((((hq (u.1+y)).sub (hq (u.1-y))).div_const 4).add (hb y u.2)).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  have hs : (A x).IsSymmetric := fun p q => (hx.1 p q).symm
  have hz (p : V) : ⟪A x p,p⟫_ℝ = Q x p := (real_inner_comm _ _).trans (hx.2 p)
  rw [inner_add_left,LinearMap.adjoint_inner_left,real_inner_comm u.2,hs.inner_map_polarization]
  simp only [show (RCLike.I : ℝ) = 0 from rfl,zero_mul,sub_zero,add_zero,hz]

namespace UnitJetAt
variable [NeZero L]
variable {Y : E → ChainPoint L n k} (h : UnitJetAt r Y)
include h
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
include hL hk hn

theorem mixed (ξ : LevelForms L n k) (ζ : edgeFormSpace L n k k) :
    ContDiffAt ℝ r (fun x => (edgeFormPairing (shiftedGaugeMap (Y x) ξ).val ζ.val).re) 0 := by
  refine jet_pair_at r (A:=fun x => restrictToPositiveEdges (shiftedGaugeMap (Y x) ξ).val)
    (B:=fun _ => restrictToPositiveEdges ζ.val) ?_ (fun _ => contDiffAt_const)
  intro b; apply (h.shifted hL hk hn ξ b).congr_of_eventuallyEq
  filter_upwards [h.germ] with x hx
  exact congrFun ((chain_maps_at_compact_point L hL k n hk hn _ hx).shifted_spec ξ) b.1

open GaugeChangeHessian Helix

theorem ghost : ContDiffAt ℝ r (fun x => Real.log |LinearMap.det (ghostBlockOperator (Y x))|) 0 := by
  simp only [Real.log_abs]
  apply (h.ghost_det hL hk hn).log; simpa only [h.base] using! flat_ghost hL hk hn

omit hL hk hn in
theorem action_second (a : ℝ) (ξ : LevelForms L n k) :
    ContDiffAt ℝ r (fun x => RunningCouplingSlope.leftSecondDeriv (chainAction a) (Y x) ξ ξ) 0 := by
  apply (Ordered.action_second_at r h.compact a h.coords rfl (toAlgebraValues ξ)).congr_of_eventuallyEq
  filter_upwards [h.germ] with x hx using leftSecondDeriv_eq_hessian hx a ξ ξ
attribute [local instance] topVertexFintype

theorem top_moved (ξ : LevelForms L n k) (b : PositiveEdge L n k k) :
    ContDiffAt ℝ r (fun x => topSecondVariation (Y x) ξ ξ b) 0 := by
  have hu : ContDiffAt ℝ r (fun x => (toAlgebraValues ξ, chainDrift (Y x) ξ k)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_pi.mpr (h.drift hL hk hn ξ k le_rfl))
  apply (Ordered.top_second_at r h.compact b h.coords rfl hu).congr_of_eventuallyEq
  filter_upwards [h.germ] with x hx
  have h₀ : ofCoordinates (toCoordinates (Y x)) = Y x :=
    FibreActionProof.ofCoordinates_toCoordinates (hx.2 0 (Nat.zero_le _))
  have hD := (chain_maps_at_compact_point L hL k n hk hn _ hx).drift_spec
  rw [h₀, ← hD ξ]; exact top_second hx (D:=chainDriftMap (Y x)) hD ξ ξ b

theorem form (a : ℝ) {p : E → edgeFormSpace L n k k} (hp : EdgeJetAt r (fun x => (p x).val))
    (ξ : LevelForms L n k) : ContDiffAt ℝ r (fun x => gaugedFormValue a (Y x) (p x) ξ) 0 := by
  have hT := jet_pair_at r (A:=fun x => restrictToPositiveEdges (p x).val)
    (B:=fun x => topSecondVariation (Y x) ξ ξ) hp (h.top_moved hL hk hn ξ)
  exact (h.action_second a ξ).sub hT

/-! Smoothness of the physical saddle is inherited from the chain and
the top multiplier. At zero the calibrated determinant is nonzero. -/
theorem saddle (a : ℝ) (ha : 0 < a) [HasColdData a L] (hA : LevelFormsEuclidean L n k) (hC : EdgeFormsEuclidean L n k k)
    {p : E → edgeFormSpace L n k k} (hp : EdgeJetAt r (fun x => (p x).val)) (h0 : p 0 = 0) :
    ContDiffAt ℝ r (fun x => Real.log |levelSaddleDet (gaugedOperator a (Y x) (p x))
      (shiftedGaugeMap (Y x))|) 0 := by
  have hd : ContDiffAt ℝ r (fun x => levelSaddleDet (gaugedOperator a (Y x) (p x))
      (shiftedGaugeMap (Y x))) 0 := by
    have := hA.1
    have := hC.1
    simp only [levelSaddleDet,dif_pos (show LevelFormsEuclidean L n k ∧ EdgeFormsEuclidean L n k k from ⟨hA,hC⟩)]
    refine saddle_jet hA.2.choose hC.2.choose _ _ (fun x => gaugedRightValue a (Y x) (p x)) ?_ ?_ ?_
    · filter_upwards [h.germ] with x hx
      simp only [hA.2.choose_spec _ _]; exact full_operator hL hk hn hx a (p x)
    · exact fun ξ => (h.form hL hk hn a hp ξ).add (h.residual_sq hL hk hn ξ.1)
    · exact fun ξ ζ => (h.mixed hL hk hn ξ ζ).congr_of_eventuallyEq (Eventually.of_forall fun x => hC.2.choose_spec _ _)
  simp only [Real.log_abs]; apply hd.log
  simpa only [h0,h.base] using! (calibrated ha hL hk hn (flat_ghost hL hk hn)).1
end UnitJetAt
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
