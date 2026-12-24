import YangMills.ConstantLinks.QuietChartSlice
import YangMills.ConstantLinks.QuietJetForm

noncomputable section

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Filter Tower Matrices TheStatementsProvedTogether Helix
variable {L n k : ℕ} [NeZero L] {a : ℝ}

/-! Ambient second differentiability and stationarity at the winding
are consequences of positivity at the trivial chain. -/
theorem unit_smooth (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) : ContDiffAt ℝ 2 (local_cost a (unitPoint L n k)) 0 := by
  have hA := PauliCoordinates.levelFormsEuclidean_of (k := k) hL hn
  have hC := PauliCoordinates.edgeFormsEuclidean_of (k := k) hL hn
  have := hA.1
  have := hC.1
  let P : FullForms L n k →ₗ[ℝ] LevelForms L n k := LinearMap.fst ℝ _ _
  let p : FullForms L n k →ₗ[ℝ] edgeFormSpace L n k k := LinearMap.snd ℝ _ _
  have h := unit_jet hL hk hn P
  have hd := h.saddle hL hk hn a ha hA hC (p:=p) (EdgeJetAt.linear p) (map_zero p)
  have hr := h.radial hL hn; have hg := h.ghost hL hk hn
  exact ((((contDiffAt_const (c:=-(1/2:ℝ))).mul hd).add
    ((contDiffAt_const (c:=(3/2:ℝ))).mul hr)).add hg).div_const _

open FibreActionProof Helix.CellMove

/-- The two successive exponentials give smooth group coordinates on the
whole angle-by-cell space. We use them at the origin and at the flat probes. -/
theorem cell_coordinates (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    ∃ p : Input L k → Coordinate L n k → ComplexMatrix2, (∀ x, ContDiffAt ℝ 5 p x) ∧
    (∀ x, cellPoint hL hn x = ofCoordinates (p x)) ∧ ∀ x i, p x i ∈ PeriodicLattice.compactGaugeGroup := by
  let A := (extendCell hL hn k (probe L k 0 2)).1
  let D := (LinearMap.fst ℝ _ _).comp (extendCell hL hn k)
  let U (w : Input L k) := quietPoint (links L n k w.1 0)
  let P : Input L k →ₗ[ℝ] LevelForms L n k :=
    D.comp (LinearMap.snd ℝ _ _) - (LinearMap.toSpanSingleton ℝ _ A).comp (LinearMap.fst ℝ _ _)
  let p (w : Input L k) := expChart (toCoordinates (U w)) (toAlgebraValues (P w))
  have hc (w : Input L k) : IsCompactValued (U w) := quiet_flat hL hn k _
  refine ⟨p,fun x => ?_,?_,fun w => MinimizerDrift.chart_mem (hc w) (P w)⟩
  · have hv : ContDiffAt ℝ 5 (fun w => toAlgebraValues (P w)) x :=
      (toAlgebraValues.comp P).toContinuousLinearMap.contDiff.contDiffAt
    have hf : ContDiffAt ℝ 5 (fun w => toCoordinates (U w)) x := by
      refine contDiffAt_pi.mpr ?_; rintro (b | ⟨j,c⟩)
      · exact (Quiet.links_smooth (m:=5) (x.1,0) b.1).comp x
          (f:=fun w : Input L k => (w.1,(0:ℝ))) (contDiffAt_fst.prodMk contDiffAt_const)
      · exact contDiffAt_const
    exact ((NormedSpace.exp_analytic (𝕂:=ℝ) _).contDiffAt.comp x hv).mul hf
  · exact fun w => (ofCoordinates_expChart (X:=U w) (P w)).symm

theorem cell_jet (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) :
    UnitJetAt 5 (cellPoint hL hn : Input L k → ChainPoint L n k) := by
  obtain ⟨p,hp,he,hm⟩ := cell_coordinates hL hn k; exact chart_jet hL hk hn (cellPoint_zero hL hn) (hp 0) he hm
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Tower Matrices TheStatementsProvedTogether Quiet.Orbit
variable {L n k : ℕ} {a d : ℝ}
section
open Finset PeriodicLattice
variable {j : ℕ} {r : ℝ}
local notation "T" => Vertex L n k k

/-! For a periodic variation every translated copy of a bond makes the
same contribution to the mass. The number of copies cancels the
normalization by the number of top links. -/
theorem coordinate_mass (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k)
    (f : edgeFormSpace L n k j) (hf : ∀ r : T, CellMove.pull r f = f) (x : Vertex L n k j) (μ : Fin 4) :
    boundaryCount L n k * ‖f.val (Bond.forwardFrom x μ)‖^2 ≤ 4 * (edgeFormPairing f.val f.val).re := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype T := Fintype.ofFinite _
  let : Fintype (Vertex L n k j) := Fintype.ofFinite _
  classical
  let e := axisIndex (n:=n) hL hj; let : Fintype (PositiveEdge L n k j) := Fintype.ofEquiv _ e
  have hc : boundaryCount L n k = 4 * (Fintype.card T : ℝ) := by
    rw [boundaryCount,← Nat.card_congr (axisIndex (n:=n) hL (le_refl k)),Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  rw [hc,mul_assoc,edge_mass_eq,← nsmul_eq_mul,← card_univ,← sum_const]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine sum_le_sum_of_injOn (fun r : T => e (μ,x + step r j)) ?_ (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
  · intro y _ z _ h; have he := congrArg Subtype.val (add_left_cancel (congrArg Prod.snd (e.injective h)))
    rw [step_val hL.pos hj,step_val hL.pos hj] at he; exact Subtype.ext he
  · intro r _; have h := slide hL.pos hj r f x _ (along hL.pos hj r x) μ; rw [hf] at h
    exact le_of_eq (congrArg (fun A => ‖A‖^2) h)

theorem noise_component [NeZero L] (u : LevelForms L n k) (i : Fin k) :
    (edgeFormPairing (u.2 i).val (u.2 i).val).re ≤ noiseMass u := by
  simp only [noiseMass,levelPairing,formValues,fineMass,add_sub_cancel_left]
  refine single_le_sum (f := fun j : Fin k => (edgeFormPairing (u.2 j).val (u.2 j).val).re) (fun j _ => edge_mass_nonneg _) (mem_univ i)

/-- A periodic coordinate repeats once per top cell. The factor 2 is
the square root of the number of directions in each cell. -/
theorem sample_bound (hL : Conventions.IsAdmissibleBlockingFactor L) (x : periodic (L:=L) (n:=n) (k:=k))
    (hr : 0 ≤ r) (hm : saddleSize x.val.1 x.val.2 ≤ boundaryCount L n k * r^2) : ‖sample x‖ ≤ 2 * r := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  have bound {j : ℕ} (hj : j ≤ k) (f : edgeFormSpace L n k j) (hf : ∀ y : T, pull y f = f)
    (h : (edgeFormPairing f.val f.val).re ≤ boundaryCount L n k * r^2) : ‖edgeSample f‖ ≤ 2 * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * r)).mpr fun μ =>
      (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * r)).mpr fun b => ?_
    apply le_of_sq_le_sq _ (by positivity); apply le_of_mul_le_mul_left _ (boundaryCount_pos L n k)
    exact (coordinate_mass hL hj f hf (offsetSite 0 (FlatMode.digit b)) μ).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  have hp := edge_mass_nonneg x.val.2
  have hf : 0 ≤ fineMass x.val.1 := edge_mass_nonneg x.val.1.1
  have hn := noise_mass_nonneg x.val.1
  rw [saddleSize,← show fineMass x.val.1 + noiseMass x.val.1 =
    levelPairing (formValues x.val.1) (formValues x.val.1) by unfold noiseMass; ring] at hm
  change max (max ‖edgeSample x.val.1.1‖ ‖fun i => edgeSample (x.val.1.2 i)‖) ‖edgeSample x.val.2‖ ≤ 2 * r
  refine max_le (max_le (bound (Nat.zero_le k) _ (fun y => congrArg Prod.fst (x.property y).1) ?_)
    ?_) (bound le_rfl _ (fun y => (x.property y).2) ?_)
  · change fineMass x.val.1 ≤ _; linarith only [hm,hn,hp]
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * r)).mpr fun i =>
      bound i.isLt _ (fun y => congrFun (congrArg Prod.snd (x.property y).1) i) ?_
    exact (noise_component x.val.1 i).trans (by linarith only [hm,hp,hf])
  · linarith only [hm,hf,hn]
end

open SlopeCoefficient HelixTangent

def cellCost (a d : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (z : CellData L k) :=
  state_cost a (cellPoint hL hn (d,z)) (extendCell hL hn k z).2

theorem plane_point (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (d s t : ℝ) :
    let z := s • probe L k 0 2 + t • probe L k 1 1
    cellPoint hL hn (d,z) = quietPoint (links L n k s t) ∧ (extendCell hL hn k z).2 = 0 := by
  obtain ⟨A,B,h,hx,hy⟩ := plane hL hn k
  have he : s • A + t • B - d • A = (s-d) • A + t • B := by rw [sub_smul s d A,sub_add_eq_add_sub]
  simp only [cellPoint,map_add,map_smul,hx,hy,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,he,h d s t,eq_self,and_self]

open FibreActionProof Filter

/-! All three zero gradients in one-cell coordinates come from actual
gauge equivalences of the physical tower. -/
theorem cost_critical (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) :
    let G := cellCost a d hL hn k
    fderiv ℝ G 0 = 0 ∧ fderiv ℝ G (d • probe L k 1 1) = 0 ∧ fderiv ℝ G (d • probe L k 0 2) = 0 := by
  dsimp only
  let : NeZero L := ⟨hL.pos.ne'⟩; let Z := extendCell hL hn k
  obtain ⟨p,hp,hp',hm⟩ := cell_coordinates hL hn k
  have h (s t : ℝ) (hlift : ∃ v, v ∈ gaugeGroupAt L n k 0 ∧ gaugeTransformPoint v (unitPoint L n k) =
    quietPoint (links L n k s t)) : fderiv ℝ (cellCost a d hL hn k) (s • probe L k 0 2 + t • probe L k 1 1) = 0 := by
    let x := s • probe L k 0 2 + t • probe L k 1 1
    obtain ⟨v,hv,hflat⟩ := hlift
    obtain ⟨hx,hz⟩ := plane_point hL hn k d s t
    obtain ⟨_,hd⟩ := gauged_cost hL hk hn (unit_smooth ha hL hk hn) hv
    have hs : ContDiffAt ℝ 2 (fun z => p (d,z)) x := ((hp (d,x)).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 5)).comp x
        (f:=fun z => (d,z)) (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨u,hu,hu',he⟩ := smooth_log_coordinates (tower_data hL hk hn).orientation hs
      (Eventually.of_forall fun z => hm (d,z))
    let T := fun z => (u z,(Z z).2)
    have hT : ContDiffAt ℝ 2 T x := hu'.prodMk Z.toContinuousLinearMap.contDiff.contDiffAt.snd
    have htx : T x = 0 := Prod.ext hu hz; rw [← htx] at hd
    refine ((hd.comp x (hT.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq
      ?_).fderiv.trans (ContinuousLinearMap.zero_comp _)
    filter_upwards [he] with z he
    change state_cost a (cellPoint hL hn (d,z)) (Z z).2 =
      state_cost a (expMove (u z) (gaugeTransformPoint v (unitPoint L n k))) (Z z).2
    have hg : toCoordinates (gaugeTransformPoint v (unitPoint L n k)) = p (d,x) := by
      rw [hflat,← hx,hp',coords_retraction]
    rw [← ofCoordinates_expChart (u z),hg,he,hp']
  obtain ⟨v,hv,_,hv'⟩ := flat_lift hL hn hd k
  simpa only [zero_smul,zero_add,add_zero] using! And.intro (h 0 0 (endpoint_lift hL hn (Or.inr rfl) k))
      (And.intro (h 0 d (endpoint_lift hL hn hd k)) (h d 0 ⟨v,hv.1,hv'⟩))

def cellRay (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (d : ℝ) (δ : CellData L k)
    (t : ℝ) : ChainPoint L n k := cellPoint hL hn (d,line (d • probe L k 0 2) (probe L k 1 1 - δ) t)

def SampledLevels (a d : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (δ : CellData L k) : Prop :=
  ∃ Y : ℝ → ChainPoint L n k, MovedMinima a d Y ∧ ∀ j, j ≤ k → ∀ b : Edge L n k j,
    deriv (fun t => levelField (Y t) j b) 0 = deriv (fun t => levelField (cellRay hL hn d δ t) j b) 0

/-- At a critical point it suffices to sample the tangent error itself.
The Hessian and all its estimates can stay on one cell. -/
theorem sampled_response [NeZero L] (ha : 0 < a) [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hd : d = angle L n ∨ d = 0) {v : LevelForms L n k} {p : edgeFormSpace L n k k}
    {f : ℝ → FullForms L n k} (hf : ContDiffAt ℝ 2 f 0) (h₀ : f 0 = 0)
    (he : extendCell hL hn k (probe L k 1 1) - deriv f 0 = (v,p))
    (hw : Aligned a L n k d (local_cost a (quietPoint (links L n k d 0)) ∘ f))
    (hmoved : MovedMinima a d (localPoint d ∘ f)) (hm : (v,p) ∈ periodic)
    {r : ℝ} (hr₀ : 0 ≤ r) (hsize : saddleSize v p ≤ boundaryCount L n k * r^2) : ∃ δ : CellData L k,
      windingDeriv (chainLogarithm a 1 L k) (2*L^n) d = ((2*L^n : ℕ) : ℝ)^4 * deriv (deriv (cellCost a d hL hn k ∘
          line (d • probe L k 0 2) (probe L k 1 1 - δ))) 0 ∧
      SampledLevels a d hL hn δ ∧ ‖δ‖ ≤ 2 * r := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let w : periodic (L:=L) (n:=n) (k:=k) := ⟨(v,p),hm⟩
  let F := local_cost a (quietPoint (links L n k d 0))
  let γ := line (d • probe L k 0 2) (probe L k 1 1 - sample w)
  let ℓ := line 0 (deriv f 0)
  have hδ : extendCell hL hn k (sample w) = (v,p) := extend_sample hL hn w
  obtain ⟨A,_,_,hx,_⟩ := plane hL hn k
  have hγ (t : ℝ) : extendCell hL hn k (γ t) = d • (A,0) + ℓ t := by
    unfold γ ℓ line; rw [map_add,map_smul,map_smul,map_sub,hx,hδ,← he,sub_sub_cancel,zero_add]
  have hr (t : ℝ) : cellRay hL hn d (sample w) t = localPoint d (ℓ t) := by
    change cellPoint hL hn (d,γ t) = _
    simp only [cellPoint,hγ,hx,Prod.fst_add,Prod.smul_fst,add_sub_cancel_left]; rfl
  refine ⟨sample w,?_,?_,sample_bound hL w hr₀ hsize⟩
  · obtain ⟨g,hg,_,hg'⟩ := flat_lift hL hn hd k
    obtain ⟨hs,hz⟩ := gauged_cost hL hk hn (unit_smooth ha hL hk hn) hg.1; rw [hg'] at hs hz
    have hl : F ∘ ℓ = cellCost a d hL hn k ∘ γ := funext fun t => by
      change state_cost a (localPoint d (ℓ t)) (ℓ t).2 =
        state_cost a (cellRay hL hn d (sample w) t) (extendCell hL hn k (γ t)).2
      rw [hr,hγ,Prod.snd_add,Prod.smul_snd,smul_zero,zero_add]
    unfold F ℓ at hl; rw [hw.second,straighten hf h₀ hs hz.fderiv,hl]
  refine ⟨localPoint d ∘ f,hmoved,fun j hj b => ?_⟩
  have hc := local_differential (k:=k) hL hk hn d
  let G (z : FullForms L n k) := levelField (localPoint d z) j b
  have hG : DifferentiableAt ℝ G 0 := (level_from_coords hc.compact hc.smooth hj b).differentiableAt (by norm_num)
  simp only [hr,Function.comp_apply]
  exact (MinimizerHessian.deriv_comp_curve hG (hf.differentiableAt (by norm_num)).hasDerivAt h₀).trans
      (LineCalculus.deriv_along_line (d := deriv f 0) hG).symm

/-! Restriction of the periodic cost to the two constant-link probes. -/
theorem plane_energy (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (s t : ℝ) :
    cellCost a d hL hn k (s • probe L k 0 2 + t • probe L k 1 1) = energy a L k n s t := by
  obtain ⟨he,hz⟩ := plane_point hL hn k d s t; exact congrArg₂ (state_cost a) he hz

variable [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
local notation "W" => Input L k

/-! Fifth derivatives of the action and top terms in joint winding and periodic coordinates. -/
include hk

theorem action_regular (a : ℝ) : PolarRegular hL k (fun {_} X _ => actionPart a X) :=
  fun _ hn ξ => (cell_jet hL hk hn).action_second a ξ

theorem top_regular : PolarRegular hL k (fun {_} X p => topPart X p) := by
  intro n hn ξ
  let p : W →ₗ[ℝ] edgeFormSpace L n k k := (LinearMap.snd ℝ _ _).comp ((extendCell hL hn k).comp (LinearMap.snd ℝ _ _))
  exact jet_pair_at 5 (A:=fun w : W => restrictToPositiveEdges (p w).val) (B:=fun w : W =>
    topSecondVariation (cellPoint hL hn w) ξ ξ) (EdgeJetAt.linear (r:=5) p) ((cell_jet hL hk hn).top_moved hL hk hn ξ)
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
end
