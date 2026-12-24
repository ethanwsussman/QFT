import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import YangMills.ConstantLinks.QuietCellJet


namespace YangMills.Construction.RunningCouplingSlope.Helix
open Filter Topology Tower
variable {L n k : ℕ}

namespace CellMove
open Matrices TheStatementsProvedTogether
section
local notation "V" => LevelForms L n k
local notation "X" => unitPoint L n k

/-- The excess squared distance to the orbit is the squared displacement within it. -/
private theorem projection_error {E F : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (v : F) :
    ∃ w, ∀ z, ‖v - A z‖^2 = ‖v - A w‖^2 + ‖A (z-w)‖^2 := by
  have : CompleteSpace (LinearMap.range A) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨_,⟨w,rfl⟩,ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range A) v
  refine ⟨w,fun z => ?_⟩; have h := ((LinearMap.range A).mem_orthogonal' _).mp ho _ ⟨z-w,rfl⟩
  simp only [sq]; rw [← norm_sub_sq_eq_norm_sq_add_norm_sq_real h,map_sub A,sub_sub_sub_cancel_right]

/-- Orthogonal projection onto the interior gauge orbit gives a unique
minimum of the same norm controlled by the saddle inverse. -/
theorem nearest_error (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : V ≃ₗ[ℝ] V)
    {D : topVanishingGauges L n k → V} (hD : ∀ w, D w = D 0 - P (gaugeOrbitMap X w.1)) :
    ∃ w, ∀ z (p : edgeFormSpace L n k k), saddleSize (D w) p ≤ saddleSize (D z) p ∧
      (saddleSize (D z) p = saddleSize (D w) p → D z = D w) := by
  obtain ⟨hfin,C,hC⟩ := PauliCoordinates.levelFormsEuclidean_of (k := k) hL hn
  let := C.toNormedAddCommGroup
  let := InnerProductSpace.ofCore C.toCore
  let A := P.toLinearMap.comp ((gaugeOrbitMap X).comp (topVanishingGauges L n k).subtype)
  have hf (z) : D z = D 0 - A z := hD z
  obtain ⟨w,ho⟩ := projection_error (E := ↥(topVanishingGauges L n k)) (F := V) A (D 0)
  refine ⟨w,fun z p => ?_⟩
  have hnrm (x : V) : saddleSize x p = ‖x‖^2 + (edgeFormPairing p.val p.val).re := by
    rw [saddleSize,← hC x x,← real_inner_self_eq_norm_sq]
  rw [hnrm,hnrm,hf z,hf w,ho z,add_right_cancel_iff]
  refine ⟨add_le_add_left (le_add_of_nonneg_right (sq_nonneg _)) _,fun h => ?_⟩
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (add_eq_left.mp h))
  erw [map_sub A,sub_eq_zero] at hz; rw [hz]

theorem size_transport (hL : Conventions.IsAdmissibleBlockingFactor L)
    (r : Vertex L n k k) (u : V) (p : edgeFormSpace L n k k) : saddleSize (transport r u) p = saddleSize u p := by
  have he {j} (hj : j ≤ k) (f : edgeFormSpace L n k j) : edgeFormPairing (pull r f).val (pull r f).val =
    edgeFormPairing f.val f.val := pairing hL hj (slide hL.pos hj r f) (slide hL.pos hj r f)
  simp only [saddleSize,levelPairing,formValues,transport,he (Nat.zero_le k),
    show ∀ i : Fin k, edgeFormPairing (pull r (u.2 i)).val (pull r (u.2 i)).val =
      edgeFormPairing (u.2 i).val (u.2 i).val from fun i => he i.isLt _]
end

open HelixRank
open Set HelixTangent Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

/-! A uniform third derivative bound makes the entire Hessian Lipschitz
on the slice of the cost ball at fixed longitudinal angle. -/
theorem cost_at {F : E → ℝ} {x : E} (h : CostJet (fun z => F (x+z)) C) :
    ContDiffAt ℝ 3 F x ∧ ‖hess F x‖ ≤ C ∧ Jet (fun z => hess F (x+z)) 3 C := by
  have hs : ContDiffAt ℝ 3 (fun z => F (x+z)) (x-x) := by rw [sub_self];exact h.smooth.of_le (by norm_num)
  have hh := hs.comp (f:=fun y => y-x) x (contDiffAt_id.sub contDiffAt_const)
  simp only [Function.comp_def,add_sub_cancel] at hh
  have he : hess (fun z => F (x+z)) = fun z => hess F (x+z) := by
    unfold hess
    rw [show fderiv ℝ (fun z => F (x+z)) = fun z => fderiv ℝ F (x+z) from
      funext fun _ => fderiv_comp_add_left x]
    exact funext fun _ => fderiv_comp_add_left x
  have hj : Jet (hess (fun z => F (x+z))) 3 C := h.gradient.der
  rw [he] at hj; exact ⟨hh,by simpa using hj.base,hj⟩

theorem cost_axes (u p : E) (hC : 0 ≤ C) (S : Set (ℝ × E)) (hS : S ∈ 𝓝 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝 0, 0 ≤ d → ∀ g : E → ℝ, (∀ x, (d,x) ∈ S → CostJet (fun z => g (x+z)) C) →
      fderiv ℝ g 0 = 0 → fderiv ℝ g (d • p) = 0 → FlatAxes g (d • u) p d K := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨max C (C * (‖u‖+‖p‖) * ‖p‖),hC.trans (le_max_left ..),?_⟩
  have small (v : E) : ∀ᶠ d : ℝ in 𝓝 0, ‖d • v‖ < δ :=
    (show ContinuousAt (fun d : ℝ => ‖d • v‖) 0 by fun_prop).tendsto.eventually_lt_const (by simpa using hδ)
  filter_upwards [gt_mem_nhds hδ,small u,small p] with d hd hu hp hd0 g hg h₀ h₁
  have hj (x) (hx : x ∈ Metric.ball (0:E) δ) := cost_at (hg x (hb (by
    rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hd0]
    exact max_lt hd (mem_ball_zero_iff.mp hx))))
  have hp' (t) (ht : t ∈ Icc 0 d) : ‖t • p‖ ≤ d * ‖p‖ := by
    rw [norm_smul_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  rw [norm_smul_of_nonneg hd0] at hp
  have ht (t) (h : t ∈ Icc 0 d) := mem_ball_zero_iff.mpr ((hp' t h).trans_lt hp)
  have hdu := mem_ball_zero_iff.mpr hu
  refine ⟨(hj _ hdu).1.of_le (by norm_num),fun t h => (hj _ (ht t h)).1.of_le (by norm_num),
    h₀,h₁,(hj _ hdu).2.1.trans (le_max_left ..),?_⟩
  intro t h; have htd := Ioo_subset_Icc_self h
  have hl := jet_lipschitz (f:=hess g) (fun x hx => (hj x hx).2.2.restrict (by decide)) (ht t htd) hdu
  have hsub := (norm_sub_le (d • u) (t • p)).trans (add_le_add le_rfl (hp' t htd))
  rw [norm_smul_of_nonneg hd0,← mul_add] at hsub
  refine ((hess g (d • u) - hess g (t • p)).le_opNorm p).trans ?_
  refine (mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left hsub hC)) (norm_nonneg _)).trans ?_
  exact (show C * (d * (‖u‖ + ‖p‖)) * ‖p‖ = C * (‖u‖ + ‖p‖) * ‖p‖ * d by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_max_right ..) hd0)
end CellMove

open scoped Matrix.Norms.L2Operator
open Quiet.Orbit
variable {a d : ℝ}
section
open CellMove SlopeCoefficient HelixTangent

/-! For small winding the normalized physical energy has an actual minimizing
branch whose linearized discrepancy is periodic with the length of one
top cell. The quantitative bound from the flux slice holds for the nearest representative. -/
theorem periodic_chart (ha : 0 < a) [FlatMode.WideBlock a L] [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n, ∀ hn : 0 < n, d = angle L n ∨ d = 0 → ∃ δ : CellData L k,
      windingDeriv (chainLogarithm a 1 L k) (2*L^n) d = ((2*L^n : ℕ) : ℝ)^4 * deriv (deriv (cellCost a d hL hn k ∘
          line (d • probe L k 0 2) (probe L k 1 1 - δ))) 0 ∧
      SampledLevels a d hL hn δ ∧ ‖δ‖ ≤ K*d^2 := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  obtain ⟨B,hB,hload⟩ := trialLoads_uniform hL k
  obtain ⟨K,hK,hsolve⟩ := winding_solution ha hL hk; refine ⟨2*K*B,by positivity,?_⟩
  filter_upwards [hload] with d hload n hn hd
  obtain ⟨g,hg,hg',P,D,p,hP,hD,hq⟩ := gauge_family ha hL hk hn hd
  obtain ⟨hf,ht⟩ := hload n hn a _ _ (hq 0).1; obtain ⟨w,hw⟩ := hsolve n hn hg.1 hg' P hP _ _ _ hf ht
  obtain ⟨w',hnear⟩ := nearest_error hL hn P hD; obtain ⟨hresp,f,hf,hf₀,he,halign,hmoved⟩ := hq w'
  have hper : (D w',p) ∈ periodic := fun r => by
    obtain ⟨hs,z,hz⟩ := translated ha hL hk hn hg.1 hg' P hP hresp r
    refine ⟨?_,hs⟩; change transport r (D w') = D w'
    have heq : transport r (D w') = D (w'+z) := by rw [hz,hD (w'+z),hD w',Submodule.coe_add,map_add,map_add,sub_sub]
    rw [heq]; apply (hnear (w'+z) p).2; exact heq ▸ size_transport hL r _ _
  have herr : saddleSize (D w') p ≤ boundaryCount L n k * (K * (B*d^2))^2 := by
    refine (hnear (-w) p).1.trans ?_; rwa [hD,Submodule.coe_neg,map_neg,map_neg,sub_neg_eq_add]
  obtain ⟨δ,hδ,hlv,hb⟩ := sampled_response ha hL hk hn hd hf hf₀ he halign hmoved hper
    (mul_nonneg hK (mul_nonneg hB (sq_nonneg d))) herr
  exact ⟨δ,hδ,hlv,hb.trans_eq (by ring)⟩
end

namespace CellMove
open HelixRank TheStatementsProvedTogether
section
open PeriodicLattice RankTransport Choices FlatMode
variable {j : ℕ}

/-! The radius contribution per unit volume has five uniformly bounded
derivatives. Its summands are drawn from a fixed finite family. -/
theorem positive_count [Fintype (PositiveEdge L n k j)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    (Fintype.card (PositiveEdge L n k j) : ℝ) ≤ 4 * (((L:ℝ)^k)^4) * (((2 * L ^ n : ℕ) : ℝ)^4) := by
  have hv := (Counting.siteAndPlaquetteCounts_holds L n (levelDepth k j) hL.pos (by unfold levelDepth; omega)).1
  rw [show ((n : ℤ) + levelDepth k j).toNat = n + (k-j) by unfold levelDepth; omega] at hv
  have hb : L^(k-j) ≤ L^k := Nat.pow_le_pow_right hL.pos (Nat.sub_le _ _)
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (axisIndex (n:=n) hL hj),Nat.card_prod, Nat.card_fin,hv,pow_add]
  calc
    _ ≤ ((4 * (2 * (L ^ n * L ^ k)) ^ 4 : ℕ) : ℝ) := by gcongr
    _ = _ := by push_cast; ring

variable [NeZero L]

noncomputable def radialSet (L k : ℕ) : Choices (Input L k → ℝ) :=
  casesOf fun i : Fin k => (meanSet L (levelSet L k i)).map fun f w => Real.log ((f w).det ^ (1/2:ℂ)).re

theorem radius_bound (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n,
      Jet (fun y => logRadiusSum (cellPoint hL hn (w+y)) / (((2*L^n:ℕ):ℝ)^4)) 5 C := by
  classical
  obtain ⟨B,hB,h⟩ := finite_jet _ (radialSet L k).fin 5
  let D := 4 * (((L:ℝ)^k)^4); have hp := hL.pos
  refine ⟨(Finset.univ : Finset (Fin k)).card*(D*B),by unfold D; positivity,?_⟩
  filter_upwards [h] with w hw n hn
  let _ : ∀ i : Fin k, Fintype (PositiveEdge L n k (i+1)) := fun _ => Fintype.ofFinite _
  let V := (((2*L^n:ℕ):ℝ)^4)
  have hv : 0 < V := by unfold V; positivity
  let X := fun z : Input L k => cellPoint hL hn z
  let f (i : Fin k) (c : PositiveEdge L n k (i+1)) (z : Input L k) := Real.log (meanRadius (levelField (X z) i) c.1).re
  have hf (i : Fin k) (c : PositiveEdge L n k (i+1)) : Jet (fun y => f i c (w+y)) 5 B := by
    apply hw
    · apply fromCase _ i
      exact fromMap (fun g : Input L k → Matrices.ComplexMatrix2 => fun z =>
          Real.log ((g z).det ^ (1/2:ℂ)).re)
        (mean_mem (U:=fun z => levelField (X z) i) hL hn i.isLt (level_mem hL hn i.isLt.le) c)
    exact (cell_jet hL hk hn).log_radius hL hn i c
  simp only [logRadiusSum,finsum_eq_sum_of_fintype,Finset.sum_div]; refine Jet.sum _ fun i _ => ?_
  have hd := Jet.sum Finset.univ (f:=fun c y => f i c (w+y)) (fun c _ => hf i c)
  have he := Jet.scale (inv_nonneg.mpr hv.le) hd
  have hb : V⁻¹ * ((Finset.univ : Finset (PositiveEdge L n k (i+1))).card * B) ≤ D*B := by
    rw [Finset.card_univ,← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hB
    rw [inv_mul_le_iff₀ hv,mul_comm]; exact positive_count hL i.isLt
  change Jet (fun y => ∑ c, f i c (w+y) / V) 5 (D*B)
  simpa only [smul_eq_mul,Finset.mul_sum,div_eq_mul_inv,mul_comm _ V⁻¹] using he.mono hb
end

/-! A fixed-depth derivative bound on the cost per top site. -/
def CostBound (a : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) : Prop := ∃ C : ℝ, 0 ≤
    C ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, CostJet (fun y => cellCost a (w+y).1 hL hn k (w+y).2) C

/-! Both determinant terms and the geometric radius term are evaluated
in the very same coordinates as the actual cell energy. -/
open Matrix Quiet RankTransport in
theorem cell_energy [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]
    (a : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k) (w : Input L k) :
    let V := ((2*L^n:ℕ):ℝ)^4
    cellCost a w.1 hL hn k w.2 = -(1/2) * (logDet (cellSaddle hL hn P a w) / V) +
        (3/2) * (logRadiusSum (cellPoint hL hn w) / V) + logDet (ghostMatrix hL hn P w) / V := by
  intro V; let X := cellPoint hL hn w; let p := (extendCell hL hn k w.2).2
  change chainFreeEnergy a X p / V = _
  simp only [cellSaddle,saddle_log,ghostMatrix,realLift_log,Quiet.ghostReal_det, chainFreeEnergy,X,p]; ring

open Matrices HelixTangent Set SlopeCoefficient
open scoped Real

/-- The flat axes and the response on the shrinking interval use the
same neighbourhood and the same bound on the periodic cost. -/
theorem measured_of_cost [NeZero L] (ha : 0 < a) [FlatMode.WideBlock a L] [HasColdData a L]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hc : ∀ k : ℕ, 1 ≤ k → CostBound a hL k) :
    MeasuredCharts a L := fun k hk => by
  obtain ⟨R,hR,hj⟩ := hc k hk
  let u := probe L k 0 2; let p := probe L k 1 1
  let M := responsePrice u p R
  obtain ⟨S,hS,hmem⟩ := eventually_iff_exists_mem.mp hj
  obtain ⟨C,hC,hax⟩ := cost_axes u p hR S hS
  have hv : Tendsto (fun t : ℝ => ((0:ℝ),t • u)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul,show ((0:ℝ),(0:CellData L k)) = 0 from rfl] using
      (show ContinuousAt (fun t : ℝ => ((0:ℝ),t • u)) 0 by fun_prop).tendsto
  obtain ⟨D,hD,hb⟩ := periodic_chart ha hL hk
  have hang := angle_converges hL
  have hslice := (tendsto_const_nhds.Icc hang).eventually (hv.eventually hj).smallSets
  have ht := hang.const_mul (M/24 + (2*C*D+C*D^2)/4); rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hang.eventually hax, hslice, eventually_winding hL hb,
    eventually_gt_atTop 0, hang.eventually_lt_const zero_lt_one] with n hax hslice hb hn h₁
  have hs : 0 < angle L n := by have := hL.pos; unfold angle; positivity
  have hx : FlatAxes (cellCost a (angle L n) hL hn k) (angle L n • u) p (angle L n) C := by
    obtain ⟨h₀,h₁,-⟩ := cost_critical ha hL hk hn (Or.inl rfl); refine hax hs.le _ ?_ h₀ h₁
    exact @fun z hz => CostJet.slice (f:=fun w : Input L k => cellCost a w.1 hL hn k w.2)
      (d:=angle L n) (x:=z) (hmem (angle L n,z) hz n hn)
  let F := cellCost a 0 hL hn k
  have he : (fun x y : ℝ => F (x • u + y • p)) = energy a L k n :=
    funext fun x => funext fun y => plane_energy hL hn x y
  have both (s : ℝ) (hs : s ∈ Icc 0 (angle L n)) : ContDiffAt ℝ 3 (transverse (energy a L k n)) s ∧
      |deriv (deriv (deriv (transverse (energy a L k n)))) s| ≤ M := by
    have hh : CostJet (fun z => F (s • u + z)) R :=
      CostJet.slice (f:=fun w : Input L k => cellCost a w.1 hL hn k w.2) (d:=0) (x:=s • u) (hslice s hs n hn)
    have h' := cost_response (F:=F) (s:=s) u p hh.smooth hh.gradient
    dsimp only at h'; rwa [he] at h'
  have hm : EvenJet (transverse (energy a L k n)) (angle L n) M :=
    ⟨even_response hL hk hn a,fun x hx => (both x hx).1, fun x hx => (both x (Ioo_subset_Icc_self hx)).2⟩
  obtain ⟨δ,hw,_,hclose⟩ := hb _ (Or.inl rfl) n hn (Or.inl rfl)
  -- At zero winding the estimate forces the two tangents to coincide.
  obtain ⟨δ₀,hw₀,_,hz⟩ := hb _ (Or.inr rfl) n hn (Or.inr rfl); have hv : δ₀ = 0 := by simpa using hz
  have hp : cellCost a 0 hL hn k ∘ line ((0:ℝ) • probe L k 0 2) (probe L k 1 1) =
      energy a L k n 0 := funext fun t => plane_energy (d := 0) hL hn 0 t
  rw [hv,sub_zero,hp] at hw₀
  have h := chart_error hs h₁.le hC hD hx hm
    (funext fun t => plane_energy (d := angle L n) hL hn (angle L n) t) hclose
  unfold measured; unfold angle at hw; rw [Real.norm_eq_abs,hw,hw₀,← mul_sub,mul_comm _ (_-_)]
  have := hL.pos; rwa [mul_div_mul_right _ _ (by positivity)]
end CellMove

section
open Matrices
variable {j : ℕ}
local notation "M" => ComplexMatrix2
section
open PeriodicLattice HelixTangent CellMove

/-! Read all intermediate velocities from the periodic tangent already used
for the winding Hessian. The same sample controls every forward bond, since
each level is drawn from a finite set of functions of one cell. -/
private theorem unperturbed_ray (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (d t : ℝ) :
    cellRay hL hn d (0 : CellData L k) t = quietPoint (links L n k d t) := by
  simpa only [cellRay,line,sub_zero] using! (plane_point hL hn k d d t).1

private theorem ray_derivative (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (b : Edge L n k j) {C : ℝ}
    (h : HelixRank.Jet (fun y : Input L k => levelField (cellPoint hL hn ((d,d • probe L k 0 2) + y)) j b) 1 C) :
    ∃ H : Input L k →L[ℝ] M, ‖H‖ ≤ C ∧ ∀ δ : CellData L k, HasDerivAt
    (fun t => levelField (cellRay hL hn d δ t) j b) (H (0,probe L k 1 1 - δ)) 0 := by
  refine ⟨_,h.der.base,fun δ => ?_⟩; let p : Input L k := (0,probe L k 1 1 - δ)
  have hf := h.smooth.differentiableAt (by norm_num)
  simpa only [HasLineDerivAt, zero_add, cellRay, line, p, Prod.smul_mk, Prod.mk_add_mk,
    smul_zero, add_zero] using hf.hasFDerivAt.hasLineDerivAt p

/-- After moving by a top-fixed gauge, the discrepancy from the uniformly
twisted links at any fixed level is quadratic in the winding angle. -/
theorem level_response [NeZero L] (ha : 0 < a) [FlatMode.WideBlock a L] [HasColdData a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hj : j ≤ k) : ∃ C : ℝ, ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n, 0 < n → d = angle L n ∨ d = 0 →
      ∃ Y : ℝ → ChainPoint L n k, MovedMinima a d Y ∧ ∀ x : Vertex L n k j, ∀ μ,
        ‖deriv (fun t => levelField (Y t) j (Bond.forwardFrom x μ)) 0 -
          deriv (fun t => linkAxis L (k-j) d t μ) 0‖ ≤ C * d^2 := by
  obtain ⟨K,_,hchart⟩ := periodic_chart ha hL hk
  obtain ⟨D,_,href⟩ := quiet_level_bound hL hj
  obtain ⟨M₁,hM,hjet⟩ := HelixRank.finite_jet _ (levelSet L k j).fin 1
  have hbase : Tendsto (fun d : ℝ => (d,d • probe L k 0 2)) (𝓝[≥] 0) (𝓝 (0 : Input L k)) := by
    have h : Tendsto (fun d : ℝ => d) (𝓝[≥] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using! h.prodMk_nhds (h.smul_const (probe L k 0 2))
  refine ⟨M₁ * K + D,?_⟩
  filter_upwards [hchart,href,hbase.eventually hjet] with d hchart href hjets n hn hd
  obtain ⟨δ,_,⟨Y,hY,hδ⟩,hnorm⟩ := hchart n hn hd; refine ⟨Y,hY,fun x μ => ?_⟩
  let b := Bond.forwardFrom x μ
  have hg := hjets _ (level_mem hL hn hj b) (((cell_jet hL hk hn).level hj b).of_le (by norm_num))
  obtain ⟨H,hH,hder⟩ := ray_derivative hL hn b hg
  have hq := hder 0; simp only [unperturbed_ray hL hn,sub_zero] at hq
  obtain ⟨r,hr,hr'⟩ := href n hn x μ
  have hi : HasDerivAt (fun t => linkAxis L (k-j) d t μ) (H (0,probe L k 1 1) - r) 0 := by
    apply (hq.sub hr).congr_of_eventuallyEq; filter_upwards with t
    exact (sub_sub_cancel _ _).symm
  rw [hδ _ hj b,(hder δ).deriv,hi.deriv,sub_sub_eq_add_sub,add_sub_right_comm,← map_sub]
  have he : ‖((0,probe L k 1 1 - δ) : Input L k) - (0,probe L k 1 1)‖ = ‖δ‖ := by simp [Prod.norm_def]
  rw [add_mul, mul_assoc M₁]; refine (norm_add_le _ _).trans (add_le_add ((H.le_opNorm _).trans ?_) hr')
  rw [he]; exact mul_le_mul hH hnorm (norm_nonneg _) hM
end

namespace Winding
open scoped Real Quaternion
open TheStatementsProvedTogether HelicalTwist TorusFields SlopeCoefficient FirstVariationProof
open BlockAverages (UnitQuaternion expUnit imaginaryQuaternions)
open PeriodicLattice (Bond)
variable {m : ℕ}

/-! Undo the finite winding on each level. The first variation of the
interior gauge is a discrete gradient, exactly the ambiguity allowed in
the fixed-depth transfer. -/
private theorem lower_winding (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    [NeZero m] (hm : m = (2*L^n) * L^(k-j)) {v : Vertex L n k 0 → M} (hw : WindingGauge d v) (z : TorusSite m) :
    restrictVertexFunction j v (levelVertexOfTorusSite j z) = qmat (torusGauge (finestMesh L (k-j)*d) z)⁻¹ := by
  have he : levelVertexOfTorusSite (L:=L) (n:=n) (k:=k) j z = PeriodicLattice.offsetSite 0 (fun i => (z i).valMinAbs) :=
    (level_offset_iff hL hn hj hm _ _).mpr fun i => by simp
  rw [he]
  change v ((PeriodicLattice.offsetSite (0 : Vertex L n k j) _).toSublattice (PeriodicLattice.levelDepth k 0)) = _
  rw [FlatMode.level_offset hL.pos j,hw,torusGauge,Int.cast_mul,Int.cast_natCast,Nat.cast_pow]
  suffices hmesh : finestMesh L k * d * (L:ℝ)^j = finestMesh L (k-j) * d by rw [← mul_assoc,hmesh]
  have h := hL.pos
  have hp : (L:ℝ)^k = (L:ℝ)^(k-j) * (L:ℝ)^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  simp only [finestMesh,meshAt,Nat.cast_zero,zero_sub,zpow_neg,zpow_natCast,hp]; field_simp

private noncomputable def Q : ℍ →L[ℝ] M := SoftAverages.quaternionToMatrixRingHom.toAddMonoidHom.toRealLinearMap
    SoftAverages.continuous_quaternionToMatrix

private theorem axis_derivative [NeZero m] (hd : d = 2*π/m ∨ d = 0)
    (p : ℕ) (e : d = finestMesh L p * a) (z : TorusSite m) (i : Fin 4) :
    let g (x : TorusSite m) := qmat (torusGauge d x)⁻¹
    deriv (fun t => linkAxis L p a t i) 0 =
      g z * Q (((finestMesh L p) • wave d (z,i) : imaginaryQuaternions) : ℍ) * (g (z + unitStep m i))⁻¹ := by
  let r := finestMesh L p; let u := r • wave d (z,i)
  let g (x : TorusSite m) := qmat (torusGauge d x)⁻¹
  have h := Q.hasFDerivAt.comp_hasDerivAt 0 (GaugedCriticality.hasDerivAt_expUnit_smul u)
  refine (((h.const_mul (g z)).mul_const (g (z + unitStep m i))⁻¹).congr_of_eventuallyEq ?_).deriv
  filter_upwards with t
  have he := congrFun (congrFun (unwind hd (r*t)) z) i
  change linkAxis L p a t i = g z * qmat (expUnit (t • u)) * (g (z + unitStep m i))⁻¹
  unfold g u; rw [← mul_smul,mul_comm t r,← qinv,← qmul,← qmul]
  change _ = qmat (TorusFields.gaugeTransform (fun x => (torusGauge d x)⁻¹) (spinPath m d (r*t)) z i); rw [he,e]
  unfold uniformField linkAxis; split_ifs
  · exact (qaxis _).symm
  · exact (qaxisJ _).symm
  · exact SoftAverages.quaternionToMatrix_one.symm

private theorem cancel_gauges {P R : M} (hP : P ∈ PeriodicLattice.compactGaugeGroup)
    (hR : R ∈ PeriodicLattice.compactGaugeGroup) (U V : M) : ‖P * U * R⁻¹ - P * V * R⁻¹‖ = ‖U - V‖ := by
  have hi := PeriodicLattice.OrientedLinks.inv_mem_compact hR
  rw [← sub_mul,← mul_sub,CStarRing.norm_mul_mem_unitary _ (Matrix.mem_specialUnitaryGroup_iff.mp hi).1,
    CStarRing.norm_mem_unitary_mul _ (Matrix.mem_specialUnitaryGroup_iff.mp hP).1]

theorem velocities [NeZero L] (ha : 0 < a) [FlatMode.WideBlock a L] [HasColdData a L]
    (hL : Conventions.IsAdmissibleBlockingFactor L) : VelocityBounds a L := by
  obtain ⟨J,hJ⟩ := LinearMap.exists_leftInverse_of_injective Q.toLinearMap
    (LinearMap.ker_eq_bot.mpr ClusterExpansionOfAStep.quaternionToMatrix_injective)
  let P := Pullback.imPart.comp J.toContinuousLinearMap
  have hP (q : ℍ) : P (Q q) = Pullback.imPart q := congrArg Pullback.imPart (LinearMap.congr_fun hJ q)
  intro k hk j hj; let p := k-(j+1); let r := finestMesh L p
  let s := (L:ℝ)^p; have hLpos := hL.pos
  have hs : 0 < s := by unfold s; positivity
  have hr : r = s⁻¹ := by simp [r,s,finestMesh,meshAt]
  obtain ⟨C,hresp⟩ := level_response ha hL hk hj; let D := s * (‖P‖ * max C 0) * (s/2)^2
  refine ⟨D,?_⟩
  filter_upwards [CellMove.eventually_winding hL hresp,eventually_gt_atTop 0] with n hangle hn
  let N := 2 * L^n; let m := side L k N j
  have hm : (m:ℝ) = N * s := by rw [show m = N * L^p from side_eq L k N j,Nat.cast_mul,Nat.cast_pow]
  have hN : (N:ℝ) ≠ 0 := by unfold N; positivity
  have hscale : ((N:ℝ)/m)⁻¹ = s := by rw [hm]; field_simp
  have he : r * angle L n = 2*π/m := by
    change r * (2*π/N) = _; rw [hr,hm]; field_simp
  have hest (d : ℝ) (hd : d = angle L n ∨ d = 0) : ApproxVelocity D (rescaledVelocity a L k N j d) (wave (r*d)) := by
    obtain ⟨Y,⟨v,w,hv,hw,hy⟩,hb⟩ := hangle d hd n hn hd
    have hd' : r*d = 2*π/m ∨ r*d = 0 := by
      rcases hd with rfl|rfl <;> simp [he]
    let f := path a L k N j (spinPath N d)
    have hf : SmoothPath f := smooth_levels minimizer_is_block_map ha hL one_pos le_rfl
        (Nat.mul_le_mul_left 2 (Nat.le_self_pow hn.ne' L)) (smooth_expAlong (wave d)) p k
    let x := fun z : TorusSite m => levelVertexOfTorusSite (L:=L) (n:=n) (k:=k) (j+1) z
    let h := fun z => restrictVertexFunction (j+1) w.1.val (x z); let u := fun z => Complex.I • h z
    let g := fun z : TorusSite m => qmat (torusGauge (r*d) z)⁻¹
    have hg (z : TorusSite m) : g z ∈ PeriodicLattice.compactGaugeGroup :=
      ClusterExpansionOfAStep.quaternionToMatrix_mem_specialUnitary _
    refine ⟨fun z => -(s • P (u z)),?_⟩; rintro ⟨z,i⟩; let y := z + unitStep m i
    obtain ⟨q,hq,hq'⟩ := (velocity_of_smooth hf).2 (z,i); have ht := hb (x z) i
    -- Move the minimizer by the very same gauge that undoes the winding.
    -- The derivative of its residual interior motion is the discrete gradient.
    have hu : deriv (fun t => levelField (Y t) (j+1) (Bond.forwardFrom (x z) i)) 0 =
        g z * (Q q + (u y - u z)) * (g y)⁻¹ := by
      have h₀ : qmat (f 0 z i) = 1 := by simpa only [hf.1] using! SoftAverages.quaternionToMatrix_one
      have hr := rotated_derivative (g z) (g y) (h z) (h y) (F:=fun t => qmat (f t z i))
        h₀ (Q.hasFDerivAt.comp_hasDerivAt 0 hq)
      refine (hr.congr_of_eventuallyEq ?_).deriv; filter_upwards [hy] with t ht
      obtain ⟨X,hY,hX⟩ := ht
      rw [hY,levelField_gauge (tower_data hL hk hn) (det_of_gauge (move_lifts hv w t).1) X _ hj]
      have hs : (Bond.forwardFrom (x z) i).target = x y := (level_step hL hn hj (side_eq L k N j) z i).symm
      have hg (z : TorusSite m) : restrictVertexFunction (j+1) (move v w t) (x z) = g z * Wilson.turn (-h z) t :=
        congrArg (· * Wilson.turn (-h z) t) (lower_winding hL hn hj (side_eq L k N j) hw z)
      change restrictVertexFunction (j+1) (move v w t) (x z) * levelField X (j+1) (Bond.forwardFrom (x z) i) *
        (restrictVertexFunction (j+1) (move v w t) (Bond.forwardFrom (x z) i).target)⁻¹ = _
      rw [hs,hg,hg,show levelField X (j+1) (Bond.forwardFrom (x z) i) = _ from (hX _ hj).2 z i]; rfl
    have hi := axis_derivative (L:=L) (a:=d) hd' p rfl z i
    let W := wave (r*d) (z,i); let U := Q q + (u y - u z) - Q ((r • W : imaginaryQuaternions) : ℍ)
    have hU : ‖U‖ ≤ C*d^2 := by erw [hu,hi,cancel_gauges (hg z) (hg y)] at ht; exact ht
    have hd2 : d^2 ≤ (angle L n)^2 := by
      rcases hd with rfl|rfl <;> simp [sq_nonneg]
    have heq : (rescaledVelocity a L k N j d -
        Diagonal.gradient (fun z : TorusSite m => -(s • P (u z))) - @wave m (r*d)) (z,i) = s • P U := by
      change ((N:ℝ)/m)⁻¹ • velocity f (z,i) - (-(s • P (u y)) - -(s • P (u z))) - W = _
      rw [hscale,← hq']; unfold U
      rw [map_sub,map_add,map_sub,hP,hP,Pullback.imPart_coe,smul_sub,smul_add,smul_sub,
        smul_smul,hr,mul_inv_cancel₀ hs.ne',one_smul]
      abel
    have ht' : angle L n = s/2 * (4*π/m) := by
      change 2*π/N = _; rw [hm]
      field_simp
      <;> ring
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    calc
      _ ≤ s * (‖P‖ * (max C 0 * (angle L n)^2)) := by
        refine mul_le_mul_of_nonneg_left ((P.le_opNorm U).trans ?_) hs.le
        exact mul_le_mul_of_nonneg_left (hU.trans
          (mul_le_mul (le_max_left ..) hd2 (sq_nonneg d) (le_max_right ..))) P.opNorm_nonneg
      _ = D * (4*π/m)^2 := by
        rw [ht']; unfold D; ring
  exact ⟨by simpa only [he] using! hest (angle L n) (Or.inl rfl),
    by simpa only [mul_zero] using! hest 0 (Or.inr rfl)⟩

end Winding
end

open Matrix HelixRank FlatMode PeriodicLattice Pauli RankTransport Helix.Uniform
variable [NeZero L]

theorem edge_half (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ∃ M : ℝ, ∀ C : ℝ, M ≤ C → ∀ {n k : ℕ}, ∀ hn : 0 < n, 1 ≤ k → ∀ [∀ j, Fintype (PositiveEdge L n k j)] [∀ j,
    Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)] [∀ j, DecidableEq (Idx L n k j)] [∀ j, DecidableEq
    (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k), EdgeHalf P a C := by
  obtain ⟨W,hW⟩ := Uniform.stencil_uniform hL (id : Axes → Axes)
  obtain ⟨U,hU⟩ := coupling_uniform hL
  obtain ⟨V,hV⟩ := edgeCovariance_of_steps ha hL
  obtain ⟨M,hM⟩ := weightedEdge_parts hL; refine ⟨max 2 (max (edgePrice a) (max M (max W (max U V)))),?_⟩
  intro C hc n k hn hk _ _ _ _ _ _ P; simp only [max_le_iff] at hc
  obtain ⟨h2,hE,hM',hW',hU',hV'⟩ := hc
  let ψ := (top_system hL hn k).choose; let q (p : TopLabel L n) := gridBranch (L^k) (mom _ p)
  let K (p) := weightedStencil hL hn (ψ p) (q p)
  let B (p) := weightedCoupling hL hn P (ψ p) (q p); let N (p) := edgeCovariance hL P (ψ p) a
  have hN (p) := (hV hn hk P p).mono hV'
  choose X Y hX hY he using fun p => hM hn hk P p
  let g (p) := diagonalFine (m:=L^k) hL.1.pow (mom _ p) (mom_box p) h2 (K p) (fun x => (B p x)ᴴ)
    (B p) ((hW hn p).mono hW') ((hU hn hk P p).adjoint.mono hU') ((hU hn hk P p).mono hU') (stencil_zero hL hn p)
  have hb (p : TopLabel L n) :
      let Z := fromBlocks (K p 0 - X p 0 * Y p 0) (B p 0)ᴴ (B p 0) (-N p 0)
      IsUnit Z.det ∧ ‖Z⁻¹‖ ≤ edgePrice a := by
    have ht := weightedEdge_inverse hL hn hk P ha p; rwa [(he p).self_of_nhds a] at ht
  let s (p : TopLabel L n) : HelixRank.Edge C :=
    ⟨g p, X p, Y p, N p, (hX p).mono hM', (hY p).mono hM', hN p, (hb p).1, (hb p).2.trans hE⟩
  refine ⟨s,?_,?_⟩
  · refine (weightedEdge_rows hL hn hk P a).congr fun p => ?_
    filter_upwards [he p] with x hx
    rw [hx a]; rfl
  · intro p
    refine weighted_split (Nat.two_mul_div_two_add_one_of_odd hL.1.pow).symm (mom_box p) palette (K p)
      (fun μ q θ φ => spectators (Pauli.ghostAt q θ φ μ) (compactSymbol μ q θ φ)) both_mass ?_
    intro _ _ x a b t i; simpa only [mesh_inverse] using! weighted_entries hL hn p x a b t i
open InfiniteLattice TheStatementsProvedTogether

/-- Check the two physical sectors in a common Pauli basis. Only the threshold
for the uniform bounds is chosen before the fine and coarse side lengths. -/
theorem row_bound (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L) :
    UniformComparison a L := by
  classical
  obtain ⟨M,hM⟩ := ghost_half hL
  obtain ⟨N,hN⟩ := edge_half ha hL; let C := max M N
  obtain ⟨B,hB⟩ := uniform_fiber C; apply uniform_of_bordered hL.two_le
  refine ⟨B,fun k hk => ?_⟩; filter_upwards [eventually_gt_atTop 0] with n hn
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (Tower.Edge L n k j) := fun _ => Fintype.ofFinite _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k := k) hL hn
  obtain ⟨g,hrg,hbg⟩ := hM C (le_max_left _ _) hn hk P
  obtain ⟨e,hre,hbe⟩ := hN C (le_max_right _ _) hn hk P
  have hd : MatrixActions (2*L^n) (L^k/2) (realGhost P) (realEdge P a) g e
      (compactSymbol (centralMass (L^k))) := ⟨hrg,hre,fun p => ⟨_,hbg p,hbe p⟩⟩
  have hr : L^k = 2*(L^k/2)+1 := (Nat.two_mul_div_two_add_one_of_odd hL.1.pow).symm
  have := hL.pos; let μ := centralMass (L^k)
  have hm : BulkMass (((L:ℝ)^k)⁻¹^2) μ := by simpa only [Nat.cast_pow] using central_ok (L^k)
  have hz : 0 < ((L:ℝ)^k)⁻¹^2 := by positivity
  obtain ⟨c,hc⟩ := energy_of_actions hr ha hL hn P g e hd
  refine ⟨μ,fun p => mixed (fiberEnergy g e p) / 8,hm,fun p => (hB g e p).2,?_⟩
  exact response_of_splitting (μ := μ)
    (b := fun q => WilsonJacobi.physical ((L:ℝ)^k)⁻¹ (compactSymbol μ q)) (compact_smooth hz hm _)
    (fun q => compact_mixed hz hm _ (by positivity) q) (fun p => (hB g e p).1) hc
end YangMills.Construction.RunningCouplingSlope.Helix
