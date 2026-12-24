import YangMills.ConstantLinks.QuietOrbitBase
import YangMills.ConstantLinks.TangentLevels

noncomputable section

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology
open Tower Matrices PeriodicLattice TheStatementsProvedTogether
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

/-! Quadratic transverse residual on the actual links. -/
theorem deriv_transverse {F : ℝ × ℝ → M} (hf : ContDiffAt ℝ 3 F 0) :
    ContDiffAt ℝ 2 (fun s : ℝ => deriv (fun t : ℝ => F (s,t)) 0) 0 := by
  have hp : ContDiffAt ℝ 2 (fun s : ℝ => (s,(0:ℝ))) 0 := by fun_prop
  have he : (fun s : ℝ => deriv (fun t : ℝ => F (s,t)) 0) =ᶠ[𝓝 0] fun s : ℝ => fderiv ℝ F (s,0) (0,1) := by
    filter_upwards [hp.continuousAt.tendsto.eventually (hf.eventually (by simp))] with s h
    have ht : HasDerivAt (fun t : ℝ => (s,t)) (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ht).deriv
  exact (((hf.fderiv_right (m := 2) (by norm_num)).comp (f := fun s : ℝ => (s,(0:ℝ))) 0 hp).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq he

theorem local_estimate {R : ℝ → M} (hR : ContDiffAt ℝ 2 R 0) (hz : R 0 = 0)
    (hd : HasDerivAt R 0 0) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ), ‖R s‖ ≤ C*s^2 := by
  obtain ⟨C,hC,hb⟩ := (hR.derivWithin (m:=1) (by norm_num)).differentiableAt_one.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ((hR.eventually (by simp)).and hb.bound)
  refine ⟨C,hC,?_⟩; filter_upwards [Ico_mem_nhdsGE hδ] with s hs
  have hh (t : ℝ) (ht : t ∈ Icc 0 s) := h (y:=t) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hs.2)
  have hstep (t) (ht : t ∈ Icc 0 s) : ‖deriv R t‖ ≤ C*s := by
    have h₁ := (hh t ht).2; simp only [hd.deriv,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left ht.2 hC.le)
  have he := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hh t ht).1.differentiableAt (by norm_num)) hstep
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  simpa only [hz,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1,mul_assoc,sq] using he

private theorem flip_link (L k : ℕ) (s t : ℝ) (μ : Fin 4) : linkAxis L k (-s) (-t) μ = (linkAxis L k s t μ)⁻¹ := by
  unfold linkAxis
  split_ifs <;> simp [Quiet.axis,ComplexMatrix2.inv_matExp,mul_neg,smul_neg]

/-- Both residuals vanish on the axes and reverse with a smooth change
of frame. Hence their transverse derivative has zero derivative at zero. -/
private theorem reflected_bound {F : ℝ → ℝ → M} {P Q : ℝ × ℝ → M} (hf : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => F p.1 p.2) 0)
    (hp : ContDiffAt ℝ 3 P 0) (hq : ContDiffAt ℝ 3 Q 0) (hp0 : P 0 = 1) (hq0 : Q 0 = 1)
    (hz : ∀ s t, s = 0 ∨ t = 0 → F s t = 0) (he : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), P p * F (-p.1) (-p.2) = -F p.1 p.2 * Q p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ), DifferentiableAt ℝ (F s) 0 ∧ ‖deriv (F s) 0‖ ≤ C*s^2 := by
  let R (s : ℝ) := deriv (F s) 0
  have hs : ContDiffAt ℝ 3 (fun s : ℝ => (s,(0:ℝ))) 0 := by fun_prop
  have vert {G : ℝ × ℝ → M} (h : ContDiffAt ℝ 3 G 0) : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (fun t => G (s,t)) 0 := by
    filter_upwards [hs.continuousAt.tendsto.eventually (h.eventually (by simp))] with s h
    exact (h.comp (f := fun t : ℝ => (s,t)) 0 (by fun_prop)).differentiableAt (by norm_num)
  have neg {g : ℝ → M} {a : M} (h : HasDerivAt g a 0) : HasDerivAt (fun s => g (-s)) (-a) 0 := by
    simpa [Function.comp_def] using h.scomp_of_eq (0:ℝ) (hasDerivAt_neg 0) (by simp)
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (hasDerivAt_neg (0:ℝ)).continuousAt.tendsto
  have hF : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (F s) 0 := vert hf
  have hr : (fun s => P (s,0) * R (-s)) =ᶠ[𝓝 0] fun s => R s * Q (s,0) := by
    filter_upwards [he.curry_nhds,hF,hn.eventually hF,vert hp,vert hq] with s h h₁ h₂ h₃ h₄
    have e := (h₃.hasDerivAt.mul (neg h₂.hasDerivAt)).unique
      ((h₁.hasDerivAt.neg.mul h₄.hasDerivAt).congr_of_eventuallyEq h)
    simpa only [R,Pi.neg_apply,neg_zero,hz _ 0 (.inr rfl),mul_zero,zero_mul,zero_add,add_zero,
      mul_neg,neg_mul,neg_inj] using e
  have hR : ContDiffAt ℝ 2 R 0 := deriv_transverse hf
  have hz0 : F 0 = fun _ => (0:M) := funext fun t => hz 0 t (.inl rfl)
  have h0 : R 0 = 0 := by simp only [R,hz0,deriv_const]
  have H := (hR.differentiableAt (by norm_num)).hasDerivAt
  have A := ((hp.comp (f := fun s : ℝ => (s,(0:ℝ))) 0 hs).differentiableAt (by norm_num)).hasDerivAt
  have B := ((hq.comp (f := fun s : ℝ => (s,(0:ℝ))) 0 hs).differentiableAt (by norm_num)).hasDerivAt
  have e := (A.mul (neg H)).unique ((H.mul B).congr_of_eventuallyEq hr)
  change _ * R (-0) + P 0 * _ = _ * Q 0 + R 0 * _ at e
  simp only [hp0,hq0,neg_zero,h0,mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add] at e
  have hd : deriv R 0 = 0 := Matrix.ext fun i j =>
    (CharZero.neg_eq_self_iff (a := deriv R 0 i j)).mp (congrArg (fun A : M => A i j) e)
  obtain ⟨C,hC,hb⟩ := local_estimate hR h0 (H.congr_deriv hd); refine ⟨C,hC,?_⟩
  filter_upwards [hF.filter_mono nhdsWithin_le_nhds,hb] with s h h' using ⟨h,h'⟩
end YangMills.Construction.RunningCouplingSlope.Helix

namespace YangMills.Construction.RunningCouplingSlope.Helix.Wilson
open Set Filter Topology Tower Matrices PeriodicLattice TheStatementsProvedTogether
local notation "M" => ComplexMatrix2
variable {L n k : ℕ}

/-- Only the transverse component of a test field enters at a flat winding. -/
def weight (X : Edge L n k 0 → M) := ∑ᶠ x : Vertex L n k 0, ‖X (Bond.forwardFrom x 1)‖

def transverseForce (d : ℝ) (X : Edge L n k 0 → M) := ∑ᶠ x : Vertex L n k 0, (4 * Real.sin (finestMesh L k * d)^2) *
    tr (X (Bond.forwardFrom x 1) * (finestMesh L k • ComplexMatrix2.pauliFamily 1))

theorem transverse_bound (L k : ℕ) [NeZero L] : ∃ C : ℝ, 0 ≤ C ∧ ∀ n d (X : Edge L n k 0 → M),
      |transverseForce d X| ≤ C * d^2 * weight X := by
  let A := finestMesh L k • ComplexMatrix2.pauliFamily 1
  refine ⟨4 * (finestMesh L k)^2 * ‖tr‖ * ‖A‖,by positivity,fun n d X => ?_⟩
  let : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  simp only [transverseForce,weight,finsum_eq_sum_of_fintype,Finset.mul_sum,← Real.norm_eq_abs]
  refine norm_sum_le_of_le _ fun x _ => ?_; rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (tr.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le (X (Bond.forwardFrom x 1)) A) (norm_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (show Real.sin (finestMesh L k*d)^2 ≤ (finestMesh L k*d)^2 by
      exact sq_le_sq.mpr Real.abs_sin_le_abs)
    (by norm_num : (0:ℝ) ≤ 4)) h (norm_nonneg _) (by positivity)).trans_eq ?_
  ring
end YangMills.Construction.RunningCouplingSlope.Helix.Wilson

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology Tower Matrices PeriodicLattice TheStatementsProvedTogether
open Quiet.Orbit
local notation "M" => ComplexMatrix2

section
variable {L k j : ℕ}

theorem level_three (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) (b : Edge L 1 k j) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ => quietLevel L 1 k j p.1 p.2 b) 0 := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  exact SmoothChain.SmoothAt.level (X := fun p : ℝ × ℝ => quietPoint (links L 1 k p.1 p.2))
    ⟨Quiet.links_smooth 0,fun _ _ => contDiffAt_const,quiet_flat hL Nat.one_pos k 0⟩ j hj b

theorem reference_zero (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hj : j ≤ k) : quietLevel L 1 k j 0 0 = fun _ => (1:M) := by
  unfold quietLevel
  rw [Quiet.links_zero]; exact normalized_mean_deriv_at_one.level hL Nat.one_pos _ hj

private theorem flip_reference (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hj : j ≤ k) (s t : ℝ) (hc : IsCompactValued (quietPoint (links L 1 k s t))) (μ : Fin 4) :
    reference L k j (-s) (-t) μ = (reference L k j s t μ)⁻¹ := by
  induction j generalizing μ with
  | zero =>
    have h (u v) : reference L k 0 u v μ = linkAxis L k u v μ := links_forward hL u v 0 μ; rw [h,h,flip_link]
  | succ j ih =>
    have hi := Nat.le_of_succ_le hj; have hV := quiet_directional hL (-s) (-t) hi 1 Nat.one_pos
    rw [show reference L k j (-s) (-t) = fun i => (reference L k j s t i)⁻¹ from funext (ih hi)] at hV
    have hd : (reference L k (j+1) s t μ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp ((hc.2 _ hj).1 (Bond.forwardFrom 0 μ) trivial)).2
    rw [Matrix.inv_def,hd,Ring.inverse_one,one_smul]; unfold reference
    rw [quiet_forward (show j < k from hj),quiet_forward (show j < k from hj)]
    exact (quiet_directional hL s t hi 1 Nat.one_pos).flip hL Nat.one_pos hj hV (hc.2 j hi) 0 μ

private theorem reference_bound (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) (μ : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ), ∃ r : M,
      HasDerivAt (fun t => reference L k j s t μ - linkAxis L (k-j) s t μ) r 0 ∧ ‖r‖ ≤ C*s^2 := by
  let f := fun s t => reference L k j s t μ
  let g := fun s t => linkAxis L (k-j) s t μ
  have hf : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => f p.1 p.2) 0 := level_three hL hj _
  have hg : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => g p.1 p.2) 0 := Quiet.linkAxis_smooth L _ _ 0
  let P (p : ℝ × ℝ) := f p.1 p.2
  let Q (p : ℝ × ℝ) := g (-p.1) (-p.2)
  have hq : ContDiffAt ℝ 3 Q 0 := (show ContDiffAt ℝ 3 (fun p : ℝ × ℝ => g p.1 p.2) (-0) by simpa using hg).comp
      (f := Neg.neg) 0 (by fun_prop)
  have hp0 : P 0 = 1 := by change reference L k j 0 0 μ = 1; unfold reference; rw [reference_zero hL hj]
  have hq0 : Q 0 = 1 := by
    simp only [Q,g,Prod.fst_zero,Prod.snd_zero,neg_zero]
    rw [← links_forward (n:=1) hL 0 0 0 μ,Quiet.links_zero]
  obtain ⟨C,hC,hb⟩ := reflected_bound (F := fun s t => f s t - g s t)
    (P := P) (Q := Q) (hf.sub hg)
    hf hq hp0 hq0 (fun s t h => sub_eq_zero.mpr ((single_level hL Nat.one_pos k h j hj).2 0 μ)) (by
      filter_upwards [(Quiet.tendsto_links (k := k) hL Nat.one_pos).eventually
        (Quiet.regular hL Nat.one_pos).2] with p ⟨hp,_⟩
      have hd : (reference L k j p.1 p.2 μ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp
        ((hp.2 j hj).1 (Bond.forwardFrom 0 μ) trivial)).2
      simp only [P,Q,f,g]
      rw [flip_reference hL hj _ _ hp,flip_link,neg_sub,mul_sub,sub_mul,
        Matrix.mul_nonsing_inv (reference L k j p.1 p.2 μ) (by rw [hd]; exact isUnit_one),
        Matrix.mul_nonsing_inv (linkAxis L (k-j) p.1 p.2 μ) (by rw [Wilson.axis_det]; exact isUnit_one)])
  refine ⟨C,hC,?_⟩; filter_upwards [hb] with s hs using ⟨_,hs.1.hasDerivAt,hs.2⟩

variable {n : ℕ}

/-- At fixed depth a single constant controls the chosen level
at every site and finite volume. -/
theorem quiet_level_bound (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ), ∀ n, 0 < n → ∀ x : Vertex L n k j, ∀ μ, ∃ r : M, HasDerivAt
    (fun t => quietLevel L n k j s t (Bond.forwardFrom x μ) - linkAxis L (k-j) s t μ) r 0 ∧ ‖r‖ ≤ C*s^2 := by
  choose c hc hb using fun μ => reference_bound hL hj μ
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove; have hcC (μ) : c μ ≤ C := hC ⟨μ,rfl⟩
  refine ⟨C,(hc 0).trans_le (hcC _),?_⟩; filter_upwards [eventually_all.mpr hb] with s hs n hn x μ
  obtain ⟨r,hr,hb⟩ := hs μ; refine ⟨r,?_,hb.trans (mul_le_mul_of_nonneg_right (hcC μ) (sq_nonneg s))⟩
  simp_rw [show ∀ t, quietLevel L n k j s t (Bond.forwardFrom x μ) = reference L k j s t μ from
    fun t => (quiet_directional hL s t hj n hn).front x μ]
  exact hr
end

variable {L n k j : ℕ} {a A : ℝ}

/-! Gauge transport preserves the two norms used to bound the linearized force and the top links. -/
def linkBound (X : Edge L n k j → M) (r : ℝ) : Prop :=
  ∀ (x : Vertex L n k j) (μ : Fin 4), ‖X (Bond.forwardFrom x μ)‖ ≤ r

noncomputable def linearForce (a : ℝ) (X : ChainPoint L n k) (u : LevelForms L n k)
    (p : edgeFormSpace L n k k) (ξ : LevelForms L n k) : ℝ := RunningCouplingSlope.leftSecondDeriv
    (chainAction a) X u ξ - (edgeFormPairing (p : Edge L n k k → M) (tangentTransport X ξ k)).re

theorem linkNorm_rotate {v : Vertex L n k j → M} (hv : v ∈ gaugeGroupAt L n k j) (X : Edge L n k j → M)
    (x : Vertex L n k j) (μ : Fin 4) : ‖adjointForm v X (Bond.forwardFrom x μ)‖ = ‖X (Bond.forwardFrom x μ)‖ := by
  have hp : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  rw [Tower.LeftChartGauge.adjointForm_of_positive _ _ hp,ComplexMatrix2.conjugateBy]
  rw [CStarRing.norm_mul_mem_unitary _ (Matrix.mem_specialUnitaryGroup_iff.mp (inv_mem_compact (hv _))).1,
    CStarRing.norm_mem_unitary_mul _ (Matrix.mem_specialUnitaryGroup_iff.mp (hv _)).1]

end YangMills.Construction.RunningCouplingSlope.Helix
end
