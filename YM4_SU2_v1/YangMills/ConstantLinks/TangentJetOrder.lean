import YangMills.ConstantLinks.QuietPullback
import YangMills.ConstantLinks.TangentPure

noncomputable section

open scoped Topology Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Filter Tower Matrices TheStatementsProvedTogether FibreActionProof
variable {L n k : ℕ}

section
variable [NeZero L]
local notation "M" => ComplexMatrix2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NeZero L] in
theorem coords_retraction (w : Coordinate L n k → M) : toCoordinates (ofCoordinates w) = w := funext fun i => by
  rcases i with b | ⟨i,c⟩
  · exact MeanStableFields.fieldOfPositiveValues_of_pos (fun c => w (.inl c)) b.2
  · rfl

open Helix
variable {Y : E → ChainPoint L n k} {z : E} {P : E → LevelForms L n k}

/-! A multiplier vanishing at the base point contributes only its
first variation. The derivative of the top operator itself disappears. -/
theorem level_from_coords {r : WithTop ℕ∞} (hg : ∀ᶠ x in 𝓝 z, IsCompactValued (Y x))
    (hs : ContDiffAt ℝ r (toCoordinates ∘ Y) z) {j : ℕ} (hj : j ≤ k) (b : Edge L n k j) :
    ContDiffAt ℝ r (fun x => levelField (Y x) j b) z := by
  let f (w : Coordinate L n k → M) := levelField (ofCoordinates w) j b
  apply ((MinimizerDrift.contDiffAt_levelField_coords hg.self_of_nhds hj b r).comp z hs).congr_of_eventuallyEq
  filter_upwards [hg] with x hx
  simp only [Function.comp_apply,f,ofCoordinates_toCoordinates (hx.2 0 (Nat.zero_le _))]

theorem transport_from_coords {r : WithTop ℕ∞} (hg : ∀ᶠ x in 𝓝 z, IsCompactValued (Y x))
    (hs : ContDiffAt ℝ r (toCoordinates ∘ Y) z) (ξ : LevelForms L n k) {j : ℕ} (hj : j ≤ k)
    (b : Edge L n k j) (hb : b.IsPositivelyOriented) : ContDiffAt ℝ r (fun x => tangentTransport (Y x) ξ j b) z := by
  let f (w : Coordinate L n k → M) := levelField (ofCoordinates w) j b
  have hY := hg.self_of_nhds
  have hc := MinimizerDrift.contDiffAt_levelField_coords hY hj b (r+1)
  have hl := level_from_coords hg hs hj b
  have hi := SmoothChain.contDiffAt_matInv hl (isUnit_det_of_compact ((hY.2 j hj).1 b trivial))
  have hu := (hc.fderiv_right (m:=r) le_rfl).comp z hs
  have hv : ContDiffAt ℝ r (fun x => toAlgebraValues ξ * toCoordinates (Y x)) z := contDiffAt_const.mul hs
  apply (((hu.clm_apply hv).mul hi).const_smul Complex.I⁻¹).congr_of_eventuallyEq
  filter_upwards [hg] with x hx
  exact MinimizerDrift.tangentTransport_eq hx ξ hj hb

theorem differential_tr {U : E → M} (hu : DifferentiableAt ℝ U z) (S : E →L[ℝ] M) (h0 : S z = 0) :
    ∃ H : E →L[ℝ] ℝ, HasFDerivAt (fun x => Wilson.tr (S x * U x)) H z ∧ ∀ x, H x = Wilson.tr (S x * U z) := by
  have h := Wilson.tr.hasFDerivAt.comp z (S.hasFDerivAt.mul' hu.hasFDerivAt); refine ⟨_,h,fun x => ?_⟩
  rw [ContinuousLinearMap.comp_apply,add_apply,smul_apply,h0]
  change Wilson.tr ((0:M) * (fderiv ℝ U z x) + S x * U z) = _; rw [zero_mul,zero_add]

theorem top_sum (p : edgeFormSpace L n k k) (U : Edge L n k k → M) :
    (edgeFormPairing (p : Edge L n k k → M) U).re = ∑ b : PositiveEdge L n k k, Wilson.tr (p.1 b.1 * U b.1) := by
  rw [edgeFormPairing,traceFinsumPairing,finsum_eq_sum_of_fintype,Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (ComplexMatrix2.halfTrace (p.1 b.1 * U b.1)).re = (1/2:ℝ) * (Matrix.trace (p.1 b.1 * U b.1)).re
  simp [ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace,Complex.mul_re]

theorem ChartDifferential.dual [FiniteDimensional ℝ E] (h : ChartDifferential Y z P)
    (hx : OrientationDichotomyThroughTop L n k) (ξ : LevelForms L n k)
    (S : E →ₗ[ℝ] edgeFormSpace L n k k) (h0 : S z = 0) : ∃ H : E →L[ℝ] ℝ, HasFDerivAt
    (fun x => (edgeFormPairing (S x : Edge L n k k → M) (topDeriv (Y x) ξ : Edge L n k k → M)).re) H z ∧
    ∀ x, H x = (edgeFormPairing (S x : Edge L n k k → M) (tangentTransport (Y z) ξ k)).re := by
  let B := PositiveEdge L n k k
  let W (b : B) := ((LinearMap.proj b.1).comp ((edgeFormSpace L n k k).subtype.comp S)).toContinuousLinearMap
  have hz (b) : W b z = 0 := by
    change (S z).1 b.1 = 0; rw [h0]; rfl
  have hs := h.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  choose H hH hE using fun (b : B) => differential_tr
    ((transport_from_coords h.compact hs ξ le_rfl b.1 b.2).differentiableAt_one) (W b) (hz b)
  have hv := HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => hH b)
  refine ⟨_,hv.congr_of_eventuallyEq ?_,fun x => ?_⟩
  · filter_upwards [h.compact] with x hy
    rw [GaugeChangeHessian.topDeriv_spec hx hy ξ,top_sum]; rfl
  rw [top_sum,sum_apply]; exact Finset.sum_congr rfl fun b _ => hE b x

open PeriodicLattice
variable {a d : ℝ}

theorem local_differential (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) (d : ℝ) :
    ChartDifferential (localPoint (L:=L) (n:=n) (k:=k) d) 0 Prod.fst := by
  have := finite_full hL hn k
  let X := quietPoint (links L n k d 0)
  let T := (toAlgebraValues.comp (LinearMap.fst ℝ (LevelForms L n k) (edgeFormSpace L n k k))).toContinuousLinearMap
  let p := expChart (toCoordinates X) ∘ T
  have hp : ContDiffAt ℝ 2 p 0 := (contDiffAt_expChart _ _).comp 0 T.contDiff.contDiffAt
  have h0 : p 0 = toCoordinates X := by simp [p,expChart]
  have he (x : FullForms L n k) : ofCoordinates (p x) = localPoint d x := ofCoordinates_expChart x.1
  have hc : toCoordinates ∘ (localPoint (L:=L) (n:=n) (k:=k) d) = p := funext fun x => by
    rw [Function.comp_apply,← he,coords_retraction]
  have hx := quiet_flat hL hn k d; refine ⟨?_,by rwa [hc],fun x => ?_⟩
  · filter_upwards [MinimizerDrift.eventually_isCompactValued (tower_data hL hk hn).orientation hx
      hp.continuousAt h0 (Eventually.of_forall fun x => MinimizerDrift.chart_mem hx x.1)] with x h
    exact he x ▸ h
  · have hd : HasFDerivAt NormedSpace.exp (1 : _ →L[ℝ] _) (T 0) := by rw [map_zero]; exact hasFDerivAt_exp_zero
    have h : fderiv ℝ p 0 = _ := ((hd.comp 0 T.hasFDerivAt).mul_const' (toCoordinates X)).fderiv
    rw [hc,h,← he,coords_retraction,h0]; rfl

/-- At winding angle d use coordinates based at the winding itself. The
trial is a straight ray of velocity (B,0). Differentiate the difference
between this ray and the minimizing curve only once, then apply it to
the force, boundary and coordinate maps. -/
theorem trial_response (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) {A B : LevelForms L n k} (hplane : PlaneIdentity A B)
    (hB : ∀ ξ, RunningCouplingSlope.leftSecondDeriv (chainAction a) (quietPoint (links L n k d 0)) B ξ =
      Wilson.transverseForce d ξ.1.val)
    {Y : ℝ → ChainPoint L n k} {p : ℝ → edgeFormSpace L n k k} (hy : SmoothBranch a L n k d Y p)
    {u : ℝ → LevelForms L n k} (hu₀ : u 0 = 0) (hu : ContDiffAt ℝ 2 u 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), expMove (u t) (quietPoint (links L n k d 0)) = Y t) :
    TrialResponse a d (B - deriv u 0) (-deriv p 0) ∧
    HasDerivAt (fun t => toCoordinates (quietPoint (links L n k d t)) - toCoordinates (Y t))
      (variation (quietPoint (links L n k d 0)) (B - deriv u 0)) 0 := by
  have := finite_full hL hn k
  let X := localPoint (L:=L) (n:=n) (k:=k) d
  let e : FullForms L n k := (B - deriv u 0, -deriv p 0)
  have hb (t : ℝ) : X (t • (B,0)) = quietPoint (links L n k d t) := by
    simpa only [sub_self,zero_smul,zero_add] using! hplane d d t
  have h0 : X 0 = quietPoint (links L n k d 0) := by simpa only [zero_smul] using hb 0
  have hf := (hu.differentiableAt (by norm_num)).hasDerivAt.prodMk
    (hy.multiplier.differentiableAt (by norm_num)).hasDerivAt
  have along {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {F : FullForms L n k → Z} {H : FullForms L n k →L[ℝ] Z} (h : HasFDerivAt F H 0) :
      HasDerivAt (fun t => F (t • (B,0)) - F (u t,p t)) (H e) 0 := by
    have h₁ := h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℝ)).smul_const (B,0)) (by simp)
    have h₂ := h.comp_hasDerivAt_of_eq 0 hf (Prod.ext hu₀.symm hy.dual.symm)
    simpa only [one_smul,← map_sub,Prod.mk_sub_mk,zero_sub] using! h₁.sub h₂
  have hd := local_differential (k:=k) hL hk hn d
  have hx := (tower_data hL hk hn).orientation
  refine ⟨⟨fun ξ => ?_,fun x μ => ?_⟩,?_⟩
  · have hz (η) : RunningCouplingSlope.leftDeriv (chainAction a) (X 0) η = 0 := by
      have h := hy.minimum.self_of_nhds.2.2 η; rw [h0]
      simpa [hy.dual,hy.base,edgeFormPairing,traceFinsumPairing,restrictToPositiveEdges,
        ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace] using h
    obtain ⟨R,hR,hR'⟩ := hd.left hx hz ξ; obtain ⟨S,hS,hS'⟩ := hd.dual hx ξ (LinearMap.snd ℝ _ _) (map_zero _)
    have hvanish : (R-S) (deriv u 0,deriv p 0) = 0 := by
      apply ((hR.sub hS).comp_hasDerivAt_of_eq 0 hf (Prod.ext hu₀.symm hy.dual.symm)).unique
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [he,hy.minimum] with t ht' hm
      simp only [Function.comp_apply,Pi.sub_apply,LinearMap.snd_apply]
      rw [show localPoint d (u t,p t) = Y t from ht',hm.2.2 ξ,sub_self]
    have hs : (R-S) e = (R-S) (B,0) := by
      simpa only [hvanish,sub_zero,Prod.mk_sub_mk,zero_sub] using! (map_sub (R-S) (B,0) (deriv u 0,deriv p 0))
    rw [sub_apply,sub_apply,hR',hR',hS',hS',show localPoint d (0 : FullForms L n k) = _ from h0] at hs
    refine hs.trans ?_; change linearForce a (quietPoint (links L n k d 0)) B 0 ξ = _
    simp [linearForce,hB,edgeFormPairing,traceFinsumPairing,restrictToPositiveEdges,
      ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace]
  · obtain ⟨R,hR,hR'⟩ := hd.boundary k le_rfl (Bond.forwardFrom x μ) ⟨μ,by simp [Bond.forwardFrom]⟩
    refine ((along hR).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hR',show localPoint d (0 : FullForms L n k) = _ from h0]
    filter_upwards [he,hy.minimum] with t ht hm
    change localPoint d (u t,p t) = Y t at ht
    unfold X at hb; rw [hb,ht,prescribed_of_uniform hL hn hm]
  · refine ((along (hd.smooth.differentiableAt (by norm_num)).hasFDerivAt).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hd.derivative,show localPoint d (0 : FullForms L n k) = _ from h0]; rfl
    filter_upwards [he] with t ht
    change localPoint d (u t,p t) = Y t at ht
    unfold X at hb; simp only [Function.comp_apply,hb,ht]
end

open Helix
variable {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet_pair_at (r : ℕ) {ι : Type} [Finite ι] {A B : E → ι → ComplexMatrix2}
    (ha : ∀ i, ContDiffAt ℝ r (fun x => A x i) 0) (hb : ∀ i, ContDiffAt ℝ r (fun x => B x i) 0) :
    ContDiffAt ℝ r (fun x => (traceFinsumPairing (A x) (B x)).re) 0 := by
  let := Fintype.ofFinite ι
  let p := LinearMap.toContinuousLinearMap ((1/2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  have hp : ContDiff ℝ r ComplexMatrix2.halfTrace := (p.restrictScalars ℝ).contDiff
  apply Complex.reCLM.contDiff.contDiffAt.comp 0 (f := fun x => traceFinsumPairing (A x) (B x))
  simp only [traceFinsumPairing, finsum_eq_sum_of_fintype]
  exact ContDiffAt.sum fun i _ => hp.contDiffAt.comp 0 ((ha i).mul (hb i))

theorem jet_prod_det {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (v : InnerProductSpace.Core ℝ V) (w : InnerProductSpace.Core ℝ W)
    {A : E → V × W →ₗ[ℝ] V × W} (h : ∀ x y, ContDiffAt ℝ r (fun p => v.inner (A p x).1 y) 0) (g : ∀ x y,
    ContDiffAt ℝ r (fun p => w.inner (A p x).2 y) 0) : ContDiffAt ℝ r (fun p => LinearMap.det (A p)) 0 := by
  let := v.toNormedAddCommGroup
  let := InnerProductSpace.ofCore v.toCore
  let := w.toNormedAddCommGroup
  let := InnerProductSpace.ofCore w.toCore
  let b := Module.finBasis ℝ (V × W)
  have ht : ContDiffAt ℝ r (fun p => (LinearMap.toMatrix b b (A p)).det) 0 := by
    refine HelixRank.jet_det (M := fun p => LinearMap.toMatrix b b (A p)) fun i j => ?_
    have hv := tested (X:=fun p => (A p (b j)).1) (h (b j))
    have hw := tested (X:=fun p => (A p (b j)).2) (g (b j))
    simp only [LinearMap.toMatrix_apply]; exact linear_image (b.coord i) (hv.prodMk hw)
  simpa only [LinearMap.det_toMatrix] using ht

variable [NeZero L]
section
local notation "M" => ComplexMatrix2
local notation "W" => Coordinate L n k → M

namespace Ordered
variable (r : ℕ)
open GaugeChangeHessian CompactPointChain

/-! High-order dependence of the two Hessians entering the saddle, obtained
by differentiating the finite action and the gauged top field twice in the
direction variables. The differentiability here is on actual matrix variables. -/
theorem smooth_second {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → V → F} {x : E} (h : ContDiffAt ℝ (r+2:ℕ) (Function.uncurry f) (x,0)) :
    ContDiffAt ℝ r (fun y => fderiv ℝ (fderiv ℝ (f y)) 0) x := by
  have h₁ : ContDiffAt ℝ (r+1:ℕ) (fun p : E × V => fderiv ℝ (f p.1) p.2) (x,0) := by
    refine ContDiffAt.fderiv (n:=(r+2:ℕ)) (f := fun p : E × V => f p.1) ?_ contDiffAt_snd (by simp [Nat.cast_add,add_assoc]; try norm_num)
    have g : ContDiffAt ℝ (r+2:ℕ) (fun p : (E × V) × V => (p.1.1,p.2)) ((x,0),0) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact h.comp (f:=fun p : (E × V) × V => (p.1.1,p.2)) ((x,0),0) g
  exact ContDiffAt.fderiv (f := fun y => fderiv ℝ (f y)) h₁ contDiffAt_const (by simp [Nat.cast_add,add_assoc]; try norm_num)

theorem exp_coord {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (w : A) : ContDiffAt ℝ (r+2:ℕ) (Function.uncurry expChart) (w,0) := by
  exact (((NormedSpace.exp_analytic (𝕂 := ℝ) (0 : A)).contDiffAt).comp (w,0) contDiffAt_snd).mul contDiffAt_fst

theorem action_second_at {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ)
    {p : E → (Coordinate L n k → ComplexMatrix2)} (hp : ContDiffAt ℝ r p 0) (h0 : p 0 = toCoordinates X) (u : W) :
    ContDiffAt ℝ r (fun y => fderiv ℝ (fderiv ℝ (pullChart (chainActionCoords a) (p y))) 0 u u) 0 := by
  have ha : ContDiffAt ℝ (r+2:ℕ) (chainActionCoords a) (toCoordinates X) :=
    CompactPointChain.contDiffAt_chainAction_coords hX a (r+2:ℕ)
  have ha' : ContDiffAt ℝ (r+2:ℕ) (chainActionCoords a) (Function.uncurry expChart (toCoordinates X,0)) := by
    simpa [Function.uncurry,expChart_zero] using ha
  have hh : ContDiffAt ℝ (r+2:ℕ) (Function.uncurry (pullChart (chainActionCoords a))) (p 0,0) := by
    rw [h0]; exact ha'.comp (f:=Function.uncurry expChart) _ (exp_coord (A := W) r _)
  exact (((smooth_second r hh).comp 0 hp).clm_apply contDiffAt_const).clm_apply contDiffAt_const
attribute [local instance] topVertexFintype

theorem top_second_at {X : ChainPoint L n k} (hX : IsCompactValued X) (c : PositiveEdge L n k k)
    {p : E → (Coordinate L n k → ComplexMatrix2)} {v : E → TopDirections L n k}
    (hp : ContDiffAt ℝ r p 0) (h0 : p 0 = toCoordinates X) (hv : ContDiffAt ℝ r v 0) :
    ContDiffAt ℝ r (fun y => fderiv ℝ (fderiv ℝ (topChart (ofCoordinates (p y)) c)) 0 (v y) (v y)) 0 := by
  let U (w : W) := levelField (ofCoordinates w) k c.1
  let x := toCoordinates X
  have h₀ : ofCoordinates x = X := FibreActionProof.ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))
  have hu : ContDiffAt ℝ (r+2:ℕ) U x := MinimizerDrift.contDiffAt_levelField_coords hX le_rfl c.1 (r+2:ℕ)
  have hU : IsUnit (U x).det := by
    unfold U; exact h₀.symm ▸ FibreActionProof.isUnit_det_of_compact ((hX.2 k le_rfl).1 c.1 (Set.mem_univ _))
  have hh : ContDiffAt ℝ (r+2:ℕ) U (Function.uncurry expChart (x,0)) := by
    simpa [Function.uncurry,expChart_zero] using hu
  let Z := (W) × TopDirections L n k
  have he : ContDiffAt ℝ (r+2:ℕ) (fun q : Z => (q.1,q.2.1)) (x,0) :=
    contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)
  have hm : ContDiffAt ℝ (r+2:ℕ) (fun q : Z => U (expChart q.1 q.2.1)) (x,0) :=
    (hh.comp (x,0) (exp_coord r x)).comp (f:=fun q : Z => (q.1,q.2.1)) (x,0) he
  have hi := SmoothChain.contDiffAt_matInv (hu.comp (f:=Prod.fst) ((x,0):Z) contDiffAt_fst) hU
  have hd : ContDiffAt ℝ (r+2:ℕ) (fun q : Z => q.2.2) (x,0) := contDiffAt_snd.comp _ contDiffAt_snd
  have hj : ContDiffAt ℝ (r+2:ℕ)
      (Function.uncurry (fun w => topChart (ofCoordinates w) c)) (p 0,0) := by
    rw [h0]; unfold Function.uncurry topChart
    simp only [coords_retraction]
    exact top_chart_smooth c.1.source c.1.target hd rfl hm hi
  exact (((smooth_second r hj).comp 0 hp).clm_apply hv).clm_apply hv
end Ordered

/-! The regularity conditions for all gauge identities hold on an
ordinary neighbourhood of zero in a left chart. -/
structure UnitJetAt (r : ℕ) (Y : E → ChainPoint L n k) : Prop where
  base : Y 0 = unitPoint L n k
  germ : ∀ᶠ x in 𝓝 (0:E), IsCompactValued (Y x)
  coords : ContDiffAt ℝ r (fun x => toCoordinates (Y x)) 0

theorem chart_jet (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    {Y : E → ChainPoint L n k} {r : ℕ} {p : E → W} (h0 : Y 0 = unitPoint L n k) (hp : ContDiffAt ℝ r p 0) (hr : ∀ x,
    Y x = ofCoordinates (p x)) (hm : ∀ x i, p x i ∈ PeriodicLattice.compactGaugeGroup) : UnitJetAt r Y := by
  have ht : toCoordinates ∘ Y = p := funext fun x => by rw [Function.comp_apply,hr,coords_retraction]
  have hx : IsCompactValued (Y 0) := h0 ▸ unit_compact hL hn k
  have hc : ∀ᶠ x in 𝓝 (0:E), IsCompactValued (Y x) := by
    have he : p 0 = toCoordinates (Y 0) := by rw [hr,coords_retraction]
    filter_upwards [MinimizerDrift.eventually_isCompactValued (tower_data hL hk hn).orientation
      hx hp.continuousAt he (Eventually.of_forall hm)] with x h
    rwa [hr]
  exact ⟨h0,hc,by simpa only [← ht,Function.comp_def] using hp⟩

/-- The full linear chart shares the same matrix coordinates as the cell chart. -/
theorem unit_jet [FiniteDimensional ℝ E] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) (P : E →ₗ[ℝ] LevelForms L n k) : UnitJetAt 2 (fun x => expMove (P x) (unitPoint L n k)) := by
  have hX := unit_compact hL hn k
  let p (x : E) := expChart (toCoordinates (unitPoint L n k)) (toAlgebraValues (P x))
  refine chart_jet hL hk hn (p:=p) ?_ ?_ ?_ ?_
  · rw [← ofCoordinates_expChart,map_zero,map_zero]
    simp [expChart,ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))]
  · have hv : ContDiffAt ℝ 2 (fun x => toAlgebraValues (P x)) 0 :=
      (toAlgebraValues.comp P).toContinuousLinearMap.contDiff.contDiffAt
    exact ((NormedSpace.exp_analytic (𝕂:=ℝ) _).contDiffAt.comp 0 hv).mul contDiffAt_const
  · exact fun x => (ofCoordinates_expChart (P x)).symm
  · exact fun x => MinimizerDrift.chart_mem hX (P x)

namespace UnitJetAt
variable {r : ℕ} {Y : E → ChainPoint L n k} (h : UnitJetAt r Y)
include h

/-! Arbitrary orders of regular matrix coordinates and the radial contribution on the actual
exponential family. No estimates enter here. -/

theorem compact : IsCompactValued (Y 0) := h.germ.self_of_nhds

theorem unit_level (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) :
    levelField (Y 0) j = fun _ => 1 := by simpa only [h.base] using! normalized_mean_deriv_at_one.level hL hn j hj

theorem noise (i : Fin k) (c : PositiveEdge L n k (i+1)) : ContDiffAt ℝ r (fun x => (Y x).noise i c) 0 :=
  contDiffAt_pi.mp h.coords (Sum.inr ⟨i,c⟩)

theorem level (hj : j ≤ k) (b : Edge L n k j) : ContDiffAt ℝ r (fun x => levelField (Y x) j b) 0 :=
  level_from_coords (Y:=Y) h.germ h.coords hj b

theorem log_radius (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (i : Fin k) (c : PositiveEdge L n k
    (i+1)) : ContDiffAt ℝ r (fun x => Real.log (meanRadius (levelField (Y x) i) c.1).re) 0 := by
  have hs : SmoothChain.SmoothAt Y r 0 := ⟨h.level (Nat.zero_le _),h.noise,h.compact⟩
  have hm := hs.radius i c
  have hr : ContDiffAt ℝ r (fun x => (meanRadius (levelField (Y x) i) c.1).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 hm
  apply hr.log
  rw [h.unit_level hL hn i.isLt.le, (normalized_mean_deriv_at_one L hL n k i hn i.isLt c.1 c.2).2.1]; simp

theorem radial (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    ContDiffAt ℝ r (fun x => logRadiusSum (Y x)) 0 := by
  classical
  let _ : ∀ i : Fin k, Fintype (PositiveEdge L n k (i+1)) := fun _ => Fintype.ofFinite _
  simp only [logRadiusSum,finsum_eq_sum_of_fintype]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun c _ => h.log_radius hL hn i c
end UnitJetAt

open MeanIteratesHolomorphicOfNear

theorem jet_average_at (d : ℕ) {U : E → Edge L n k j → M} (hu : ∀ b, ContDiffAt ℝ d (fun x => U x b) 0)
    (h0 : U 0 = fun _ => 1) {l : E → Vertex L n k j → M} (hl : ∀ y, ContDiffAt ℝ d (fun x => l x y) 0)
    (y : Vertex L n k (j+1)) : ContDiffAt ℝ d (fun x => adjointCubeAverage (U x) (l x) y) 0 := by
  let _ : Fintype (Edge L n k j) := Fintype.ofFinite _
  let _ : Fintype (Vertex L n k j) := Fintype.ofFinite _
  have ha : AnalyticAt ℂ (fun p => adjointCubeAverage p.1 p.2 y) (U 0,l 0) := average_analytic
    (V := Prod.fst) (l := Prod.snd) analyticAt_fst h0 (fun b => analyticAt_pi_iff.1 analyticAt_snd b) y
  exact (ha.contDiffAt.restrict_scalars ℝ).comp (f := fun x => (U x, l x)) 0
    ((contDiffAt_pi.mpr hu).prodMk (contDiffAt_pi.mpr hl))

theorem jet_drift_at (d : ℕ) {U B : E → Edge L n k j → M} (hu : ∀ b, ContDiffAt ℝ d (fun x => U x b) 0)
    (h0 : U 0 = fun _ => 1) (hb : ∀ b, ContDiffAt ℝ d (fun x => B x b) 0) (y : Vertex L n k (j+1)) :
    ContDiffAt ℝ d (fun x => contourLogDrift (U x) (B x) y) 0 := by
  let _ : Fintype (Edge L n k j) := Fintype.ofFinite _
  have ha : AnalyticAt ℂ (fun p => contourLogDrift p.1 p.2 y) (U 0,B 0) :=
    drift_analytic (V := Prod.fst) (B := Prod.snd) analyticAt_fst h0 analyticAt_snd y
  exact (ha.contDiffAt.restrict_scalars ℝ).comp (f := fun x => (U x, B x)) 0
    ((contDiffAt_pi.mpr hu).prodMk (contDiffAt_pi.mpr hb))
end

namespace UnitJetAt
open GaugeChangeHessian CompactPointChain
variable {r : ℕ}
variable {Y : E → ChainPoint L n k} (h : UnitJetAt r Y)
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
include h hL hk hn

/-! All first transport and contour-drift entries are smooth to the same order as the point in the local chart. -/
theorem tangent (ξ : LevelForms L n k) (hj : j ≤ k) (b : Edge L n k j) :
    ContDiffAt ℝ r (fun x => tangentTransport (Y x) ξ j b) 0 := by
  have pos := transport_from_coords (Y:=Y) h.germ h.coords ξ hj
  by_cases hb : b.IsPositivelyOriented
  · exact pos b hb
  apply (pos b.opposite (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)).neg.congr_of_eventuallyEq
  filter_upwards [h.germ] with x hX
  have hx := MinimizerDrift.tangentTransport_mem_edgeFormSpace (tower_data hL hk hn).orientation hX ξ hj
  rw [hx.2 b,neg_neg]

theorem drift (ξ : LevelForms L n k) : ∀ j ≤ k, ∀ y, ContDiffAt ℝ r (fun x => chainDrift (Y x) ξ j y) 0 := by
  intro i
  induction i with
  | zero => intro _ _; exact contDiffAt_const
  | succ i ih =>
    intro hi y; have hi' : i ≤ k := Nat.le_of_succ_le hi
    have hu := h.level hi'; have h0 := h.unit_level hL hn hi'
    exact (jet_average_at r (U := fun x => levelField (Y x) i) (l := fun x => chainDrift (Y x) ξ i) hu h0
      (ih hi') y).add (jet_drift_at r (U := fun x => levelField (Y x) i)
      (B := fun x => tangentTransport (Y x) ξ i) hu h0 (h.tangent hL hk hn ξ hi') y)

theorem shifted (ξ : LevelForms L n k) (c : PositiveEdge L n k k) :
    ContDiffAt ℝ r (fun x => shiftedGaugeValues (Y x) ξ c.1) 0 := by
  have hd := h.drift hL hk hn ξ k le_rfl
  have hl := h.level (j:=k) le_rfl c.1
  have hi := SmoothChain.contDiffAt_matInv hl
    (FibreActionProof.isUnit_det_of_compact ((h.compact.2 k le_rfl).1 c.1 (Set.mem_univ _)))
  simp only [shiftedGaugeValues,Pi.add_apply,covDiff,extendOddly,if_pos c.2]
  exact (h.tangent hL hk hn ξ le_rfl c.1).add (((hl.mul (hd c.1.target)).mul hi).sub (hd c.1.source))

omit hk in
theorem jet_mean {l : E → Vertex L n k 0 → ComplexMatrix2} (hl : ∀ z, ContDiffAt ℝ r (fun x => l x z) 0)
    (hi : j ≤ k) (y : Vertex L n k j) : ContDiffAt ℝ r (fun x => composedCubeAverage (Y x) j (l x) y) 0 := by
  induction j with
  | zero => exact hl y
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    exact jet_average_at r (U := fun x => levelField (Y x) i)
      (l := fun x => composedCubeAverage (Y x) i (l x)) (h.level hi') (h.unit_level hL hn hi') (ih hi') y

theorem jet_soft {l : E → vertexFunctionSpace L n k 0} (hl : ∀ z, ContDiffAt ℝ r (fun x => (l x).1 z) 0)
    (b : Vertex L n k k) : ContDiffAt ℝ r (fun x => (composedCubeAverageLinear (Y x) (l x)).1 b) 0 := by
  apply (h.jet_mean hL hn (l:=fun x => (l x).1) hl le_rfl b).congr_of_eventuallyEq
  filter_upwards [h.germ] with x hx
  exact congrFun ((chain_maps_at_compact_point L hL k n hk hn _ hx).mean_apply (l x)) b

theorem jet_cov (l : vertexFunctionSpace L n k 0) (b : PositiveEdge L n k 0) :
    ContDiffAt ℝ r (fun x => (covDiffLinear L n k (Y x).fine l).1 b.val) 0 := by
  have hd : ContDiffAt ℝ r (fun x => (Y x).fine b.val) 0 := h.level (Nat.zero_le _) _
  have hi := SmoothChain.contDiffAt_matInv hd (by rw [h.base]; simp [unitPoint])
  have hs := ((hd.mul (contDiffAt_const (c := l.1 b.val.target))).mul hi).sub
    (contDiffAt_const (c:=l.1 b.val.source))
  apply hs.congr_of_eventuallyEq; filter_upwards [h.germ] with x hx
  rw [(chain_maps_at_compact_point L hL k n hk hn _ hx).fine_apply]
  simp only [covDiff,extendOddly,if_pos b.property,ComplexMatrix2.conjugateBy]
local notation "V" => vertexFunctionSpace L n k 0

/-! Recover both factors of the gauge projection by testing
the divergence in the vertex inner product. -/
theorem residual_sq (B : edgeFormSpace L n k 0) :
    ContDiffAt ℝ r (fun x => traceFinsumNorm (chainGaugeResidual (Y x) B).val ^ 2) 0 := by
  obtain ⟨h₀,v,hv⟩ := vertex_functions_euclidean L n k 0 hL hn (Nat.zero_le k)
  let := v.toNormedAddCommGroup
  let := InnerProductSpace.ofCore v.toCore
  let D (x : E) := covDiffLinear L n k (Y x).fine
  let R (x : E) := composedCubeAverageLinear (Y x)
  let l (x : E) := covDiffRealTranspose L n k (Y x).fine B
  have hl : ContDiffAt ℝ r l 0 := by
    apply tested; intro y
    change ContDiffAt ℝ r (fun x => v.inner (l x) y) 0; simp only [l,hv _ _,adjoint_pair_local hL hn]
    exact jet_pair_at r (A:=fun _ => restrictToPositiveEdges B.val) (fun _ => contDiffAt_const)
      (B:=fun x => restrictToPositiveEdges (D x y).val) (h.jet_cov hL hk hn y)
  have hl' (b : Vertex L n k 0) : ContDiffAt ℝ r (fun x => (l x).val b) 0 := by
    let e : V →ₗ[ℝ] ComplexMatrix2 := (LinearMap.proj b).comp (vertexFunctionSpace L n k 0).subtype
    exact linear_image e hl
  let g (x : E) := composedTranspose (Y x) (R x (l x))
  have hg : ContDiffAt ℝ r g 0 := by
    apply tested; intro y
    change ContDiffAt ℝ r (fun x => v.inner (g x) y) 0; simp only [g,hv _ _,average_pair]
    exact jet_pair_at r (h.jet_soft hL hk hn hl') (h.jet_soft hL hk hn (l:=fun _ => y) (fun _ => contDiffAt_const))
  let z (x : E) := chainGaugeResidual (Y x) B
  have hz : ContDiffAt ℝ r z 0 := hl.sub ((contDiffAt_const (c:= (L:ℝ)^(4*k))).smul hg)
  have heq (x : E) : traceFinsumNorm (z x).val ^ 2 = inner ℝ (z x) (z x) := by
    rw [traceFinsumNorm,← hv]; exact Real.sq_sqrt (real_inner_self_nonneg (x:=z x))
  exact (hz.inner ℝ hz).congr_of_eventuallyEq (Eventually.of_forall heq)

theorem ghost_det : ContDiffAt ℝ r (fun x => LinearMap.det (ghostBlockOperator (Y x))) 0 := by
  obtain ⟨h₀,v,hv⟩ := vertex_functions_euclidean L n k 0 hL hn (Nat.zero_le k)
  obtain ⟨h₁,w,hw⟩ := vertex_functions_euclidean L n k k hL hn le_rfl
  let D (Y : ChainPoint L n k) := covDiffLinear L n k Y.fine
  let Dp (Y : ChainPoint L n k) (l : vertexFunctionSpace L n k 0) :=
    restrictToPositiveEdges (D Y l : Edge L n k 0 → ComplexMatrix2)
  have hD (l : vertexFunctionSpace L n k 0) (b) : ContDiffAt ℝ r (fun p => Dp (Y p) l b) 0 := h.jet_cov hL hk hn l b
  apply jet_prod_det v w
  · rintro ⟨l,g⟩ y
    change ContDiffAt ℝ r (fun x => v.inner
      (covDiffRealTranspose L n k (Y x).fine (D (Y x) l) + composedTranspose (Y x) g) y) 0
    simp only [v.add_left,hv _ _,adjoint_pair_local hL hn,average_pair]
    exact (jet_pair_at r (hD l) (hD y)).add (jet_pair_at r (A:=fun _ => g.val)
      (fun _ => contDiffAt_const) (h.jet_soft hL hk hn (l:=fun _ => y) (fun _ => contDiffAt_const)))
  · rintro ⟨l,g⟩ y; simp only [hw _ _]
    exact jet_pair_at r (h.jet_soft hL hk hn (l:=fun _ => l) (fun _ => contDiffAt_const)) (B:=fun _ => y.val) (fun _ => contDiffAt_const)
end UnitJetAt
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
end
