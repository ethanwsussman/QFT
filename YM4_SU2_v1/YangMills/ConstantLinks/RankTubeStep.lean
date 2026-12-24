import YangMills.ConstantLinks.RankTubeMean
import YangMills.ConstantLinks.TangentJetOrder

noncomputable section

open scoped Real
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Filter Topology Tower Matrices TheStatementsProvedTogether
variable {L n k j : ℕ}
local notation "M" => ComplexMatrix2

namespace Tube
open PeriodicLattice BlockPaths

/-- A bond read backwards uses one extra site in the local window. -/
theorem Paired.of_forward (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) {x : Vertex L n k j} {U V : Edge L n k j → M}
    (hu : ∀ b : Edge L n k j, ¬ b.IsPositivelyOriented → U b = (U b.opposite)⁻¹)
    (hv : ∀ b : Edge L n k j, ¬ b.IsPositivelyOriented → V b = (V b.opposite)⁻¹) (he : ∀ z, nearOrigin (6*L) z → ∀ μ,
    U (Bond.forwardFrom (offsetSite x z) μ) = V (Bond.forwardFrom (offsetSite x z) μ)) : Paired x x U V := by
  refine ⟨fun z hz => he z (fun i => (hz i).trans (by omega)),fun z hz μ => ?_⟩
  have ht := hz.add (nearOrigin.step (L:=L) μ (a:=-1) (by simp; exact hL.pos))
  rw [show 5*(L:ℤ)+L=6*L by ring] at ht; have hg := he _ ht μ
  rw [← offsetSite_offsetSite,offsetSite_single,neg_one_smul,← sub_eq_add_neg] at hg
  have hb := backward_neg hL hn hj.le (offsetSite x z) μ
  rw [hu _ hb,hv _ hb,AxialReversal.opposite_backwardFrom,hg]
end Tube

namespace CellMove
open scoped Matrix.Norms.L2Operator
open Matrix PeriodicLattice RankTransport Tube BlockPaths
local notation "d" => levelDepth k j

/-! Zero tangent input throughout the local window kills both
linearized transport terms. This holds even off the compact group. -/
def QuietWindow (y : Vertex L n k (j+1)) (B : Edge L n k j → M) : Prop :=
  ∀ z, nearOrigin (6*L) z → ∀ μ, B (Bond.forwardFrom (offsetSite (y.toSublattice d) z) μ) = 0

variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k)
    {y : Vertex L n k (j+1)} {B : Edge L n k j → M} (U : Edge L n k j → M)

include hL hn hj in
theorem QuietWindow.paired (h : QuietWindow y B) (t : ℂ) : Paired (y.toSublattice d) (y.toSublattice d)
      (expTwist (t • B) U) (expTwist ((0:ℂ) • B) U) := by
  have rev (c : ℂ) (b : Edge L n k j) (hb : ¬ b.IsPositivelyOriented) :
      expTwist (c • B) U b = (expTwist (c • B) U b.opposite)⁻¹ := by
    simp only [expTwist,if_neg hb,if_pos (Bond.opposite_isPositivelyOriented hb)]
  refine Paired.of_forward hL hn hj (rev t) (rev 0) fun z hz μ => ?_
  simp only [expTwist, if_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _), Pi.smul_apply,h z hz μ,smul_zero]

include hL hn hj in
theorem QuietWindow.left (h : QuietWindow y B) (μ : Fin 4) :
    holLeftDifferential normalizedMean U B (Bond.forwardFrom y μ) = 0 := by
  have he (t : ℂ) := (h.paired hL hn hj U t).mean hL hn hj y y μ
  simp only [holLeftDifferential,extendOddly,if_pos (TrivialFieldSmoothingStep.forwardFrom_pos _ _),
    logDirectionalDeriv,normalizedMean,meanRadius,he,deriv_const,smul_zero]

include hL hn hj in
theorem QuietWindow.drift (h : QuietWindow y B) : contourLogDrift U B y = 0 := by
  rw [contourLogDrift,offset_sum hL hn hj]
  have hz : ∀ p ∈ blockIndexBox L, logDirectionalDeriv
      (fun X => anchorMeanContourHolonomy (expTwist X U) y (offsetSite (y.toSublattice d) p))
      (anchorMeanContourHolonomy U y (offsetSite (y.toSublattice d) p)) B = 0 := fun p hp => by
    have he (t : ℂ) := (h.paired hL hn hj U t).contour hL hn hj y y hp
    simp only [logDirectionalDeriv,he,deriv_const,smul_zero]
  rw [finsum_mem_congr rfl (g:=fun _ => (0 : M)) hz]; simp

/-- For a fixed displacement, each possible index is specified by a finite tag. -/
theorem index_sparse_of_map {I T Z : Type} [Fintype T] [Finite Z] (offset : Z → FourTorus L n)
    (site : I → FourTorus L n) (t : I → T) (hi : ∀ i j, site i = site j → t i = t j → i = j) :
    ∃ S : Finset I, S.card ≤ Nat.card Z * Fintype.card T ∧ ∀ i ∉ S, ∀ z, site i ≠ offset z := by
  classical
  let A := {i : I | ∃ z, site i = offset z}
  choose g hg using fun i : A => (show ∃ z, site i.val = offset z from i.property)
  let f (i : A) := (g i,t i.val)
  have hf : Function.Injective f := fun {i j} e => by
    apply Subtype.ext
    apply hi _ _ _ (congrArg Prod.snd e); rw [hg,hg,show g i = g j from congrArg Prod.fst e]
  have hA : A.Finite := Finite.of_injective f hf
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=T),Nat.card_coe_set_eq] at h
  exact ⟨hA.toFinset,by rwa [← Set.ncard_eq_toFinset_card A hA],fun i h z e => h (hA.mem_toFinset.mpr ⟨z,e⟩)⟩

theorem edge_tag {a b : PositiveEdge L n k j} (hp : a.1.source.val = b.1.source.val)
    (ht : a.property.choose = b.property.choose) : a = b := by
  have hs : a.1.source = b.1.source := Subtype.ext hp
  have ha := a.property.choose_spec
  have hb := b.property.choose_spec
  rw [ht,hs] at ha; exact Subtype.ext (Bond.ext hs (by simpa using congrArg (· + b.1.source) (ha.trans hb.symm)))
end CellMove

open Quiet.Orbit
open Pauli (A B rep C S)

/-! Evenness of the transverse response is a consequence of global
colour symmetry. The constant half-turn need not belong to a small
neighbourhood of the identity. -/
noncomputable def flipAxis := B (π/2)

theorem flip_mem : flipAxis ∈ PeriodicLattice.compactGaugeGroup := by
  have h := Quiet.axis_mem 1 0 (π/2) 1; rw [Pauli.axis_B] at h
  simpa [flipAxis,finestMesh,meshAt] using h

theorem flip_forward (L k : ℕ) (s t : ℝ) (μ : Fin 4) :
    flipAxis * linkAxis L k s t μ * flipAxis⁻¹ = linkAxis L k (-s) t μ := by
  unfold flipAxis linkAxis; rw [Pauli.B_inv]; split_ifs
  · rw [Pauli.axis_A,Pauli.axis_A]; simp [A,B,Pauli.rep_mul,C,S]
  · rw [Pauli.axis_B]; simp [B,Pauli.rep_mul,C,S]
  · rw [mul_one]; exact Pauli.B_mul_conj _

theorem even_energy (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    (a : ℝ) : ∀ᶠ x : ℝ × ℝ in 𝓝 0, energy a L k n (-x.1) x.2 = energy a L k n x.1 x.2 := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  let v : Vertex L n k 0 → ComplexMatrix2 := fun _ => flipAxis
  have hv : v ∈ gaugeGroupAt L n k 0 := fun _ => flip_mem
  have hμ : (0 : edgeFormSpace L n k k).val = adjointForm (restrictVertexFunction k v) 0 := funext fun b => by
    simp [adjointForm,extendOddly,ComplexMatrix2.conjugateBy]
  filter_upwards [Uniform.links_compact (k := k) hL hn] with x hP
  have e := energy_covariant (a:=a) hL hk hn hP hv (μ:=0) hμ
  have hf (y : Vertex L n k 0) (i : Fin 4) : PeriodicLattice.gaugeTransform v
    (links L n k x.1 x.2) (PeriodicLattice.Bond.forwardFrom y i) = linkAxis L k (-x.1) x.2 i := by
    rw [PeriodicLattice.gaugeTransform,links_forward hL]; exact flip_forward _ _ _ _ _
  rw [gauge_to_links hL hn hv (Quiet.links_mem hL hn x) hf] at e; exact congrArg (· / ((2*L^n:ℕ):ℝ)^4) e

theorem even_response (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) (a : ℝ) :
    (fun s => HelixTangent.transverse (energy a L k n) (-s)) =ᶠ[𝓝 0] HelixTangent.transverse (energy a L k n) := by
  filter_upwards [(even_energy hL hk hn a).curry_nhds] with s hs
  change energy a L k n (-s) =ᶠ[𝓝 0] energy a L k n s at hs
  exact hs.deriv.deriv_eq

namespace Colour
local notation "ad" => ComplexMatrix2.conjugateBy

/-! Invariance under two global half-turns kills a scalar first
variation on the whole field, including all noise and multiplier slots. -/
def axial := A (π/2)
theorem axial_mem : axial ∈ PeriodicLattice.compactGaugeGroup := by
  have h := Quiet.axis_mem 1 0 (π/2) 2; rw [Pauli.axis_A] at h
  simpa [axial,finestMesh,meshAt] using h

theorem cancel {X : M} (h : X ∈ ComplexMatrix2.traceless) :
    X + ad axial X + (ad flipAxis X + ad flipAxis (ad axial X)) = 0 := by
  have ht : X 0 0 + X 1 1 = 0 := by change Matrix.trace X = 0 at h; simpa [Matrix.trace,Fin.sum_univ_two] using h
  unfold ComplexMatrix2.conjugateBy axial flipAxis; rw [Pauli.A_inv,Pauli.B_inv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two,Matrix.zero_apply] <;>
    simp [A,B,C,S,rep] <;> ring_nf
  all_goals
    simp only [Complex.I_sq]
    first | ring1 | linear_combination 2 * ht

theorem zero_four (u v w z : edgeFormSpace L n k j) (hv : v.val = adjointForm (fun _ => axial) u.val)
    (hw : w.val = adjointForm (fun _ => flipAxis) u.val)
    (hz : z.val = adjointForm (fun _ => flipAxis) v.val) : u + v + (w + z) = 0 := by
  apply Subtype.ext
  refine YangMills.SharedProofs.eq_of_eq_on_positive (u+v+(w+z)).property.2
    (0 : edgeFormSpace L n k j).property.2 fun b hb => ?_
  simp only [Submodule.coe_add,Submodule.coe_zero,Pi.add_apply,Pi.zero_apply,
    hz,hw,hv,adjointForm,extendOddly,if_pos hb]
  exact cancel (u.property.1 b hb).2

def Invariant (D : FullForms L n k →ₗ[ℝ] ℝ) (R : M) : Prop := ∃ P : FullForms L n k ≃ₗ[ℝ] FullForms L n k,
    (∀ x, IsConjugatedCurrent (fun _ => R) x.1 (P x).1 ∧
      (P x).2.val = adjointForm (fun _ => R) x.2.val) ∧ ∀ x, D (P x) = D x

/-- The axial and transverse half-turns suffice to test the differential. -/
theorem vanishing {D : FullForms L n k →ₗ[ℝ] ℝ} (ha : Invariant D axial) (hb : Invariant D flipAxis)
    (V : FullForms L n k) : D V = 0 := by
  obtain ⟨A,hA,hD⟩ := ha
  obtain ⟨B,hB,hD'⟩ := hb
  suffices h : V + A V + (B V + B (A V)) = 0 by
    have he := congrArg D h; rw [map_add,map_add,map_add,map_zero,hD',hD',hD] at he; linarith
  obtain ⟨ha,ha'⟩ := hA V; obtain ⟨hb,hb'⟩ := hB V
  obtain ⟨hc,hc'⟩ := hB (A V)
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (zero_four _ _ _ _ ha' hb' hc')
  · exact zero_four _ _ _ _ (congrArg Prod.fst ha) (congrArg Prod.fst hb) (congrArg Prod.fst hc)
  · exact zero_four _ _ _ _ (congrFun (congrArg Prod.snd ha) i) (congrFun (congrArg Prod.snd hb) i)
      (congrFun (congrArg Prod.snd hc) i)
end Colour
end YangMills.Construction.RunningCouplingSlope.Helix

namespace HelixTangent
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! The measured path need not lie in the periodic subspace. At a critical
point its velocity suffices, so the comparison only uses a Hessian on that
subspace. There is no estimate on the ambient second derivative. -/
theorem straighten {F : E → ℝ} {u : E} {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) (he : f 0 = u) (hF : ContDiffAt ℝ 2 F u)
    (h₀ : fderiv ℝ F u = 0) : deriv (deriv (F ∘ f)) 0 = deriv (deriv (F ∘ line u (deriv f 0))) 0 := by
  rw [second_curve hf (he.symm ▸ hF) (by rw [he,h₀]), second_line hF,he]
end HelixTangent

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Filter Topology HelixRank HelixTangent
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {C : ℝ} {F : E → ℝ} {x : E}

/-! Two transverse derivatives and three longitudinal derivatives of
the same cost give a uniform Taylor remainder along the trial plane. -/
private def along (v : E) (f : E → ℝ) (y : E) := fderiv ℝ f y v

private theorem along_smooth (v : E) (h : ContDiffAt ℝ (r+1:ℕ) F x) : ContDiffAt ℝ r (along v F) x :=
  (h.fderiv_right (m:=↑r) (by simp)).clm_apply contDiffAt_const

private theorem along_step {g : ℝ → ℝ} {s : ℝ} {v : E} {γ : ℝ → E} (hv : ∀ t, HasDerivAt γ v t)
    (he : g =ᶠ[𝓝 s] F ∘ γ) (h : ContDiffAt ℝ (r+1:ℕ) F (γ s)) : deriv g =ᶠ[𝓝 s] along v F ∘ γ := by
  filter_upwards [he.deriv,(hv s).continuousAt.eventually (h.eventually (by simp))] with t ht hd
  exact ht.trans (((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hv t)).deriv)

private theorem along_bound (v : E) (h : Jet (fderiv ℝ (fun y => F (x+y))) r C) :
    Jet (fun y => along v F (x+y)) r (‖v‖*C) := by
  rw [show fderiv ℝ (fun y => F (x+y)) = fun y => fderiv ℝ F (x+y) from
    funext fun _ => fderiv_comp_add_left x] at h
  refine h.post (ContinuousLinearMap.apply ℝ ℝ v) ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact fun B => (B.le_opNorm v).trans_eq (mul_comm ..)

def responsePrice (u p : E) (C : ℝ) := ‖u‖ * (‖u‖ * (‖u‖ * (‖p‖ * (‖p‖ * C))))

theorem cost_response {s : ℝ} (u p : E) (hs : ContDiffAt ℝ 5 (fun z => F (s • u + z)) 0)
    (hb : Jet (fderiv ℝ (fun z => F (s • u + z))) 4 C) :
    let g := transverse (fun a b => F (a • u + b • p))
    ContDiffAt ℝ 3 g s ∧ |deriv (deriv (deriv g)) s| ≤ responsePrice u p C := by
  intro g
  have ht : ContDiffAt ℝ 5 F (s • u) := by
    have h : ContDiffAt ℝ 5 (fun z => F (s • u + z)) (s • u - s • u) := by rwa [sub_self]
    simpa only [Function.comp_def,add_sub_cancel] using
      h.comp (f:=fun y => y - s • u) _ (contDiffAt_id.sub contDiffAt_const)
  let γ := fun t : ℝ => t • u
  have hv (t : ℝ) : HasDerivAt γ u t := by simpa only [one_smul] using (hasDerivAt_id' t).smul_const u
  let H := along p (along p F)
  have he : g =ᶠ[𝓝 s] H ∘ γ := by
    filter_upwards [(hv s).continuousAt.eventually (ht.eventually (by norm_num))] with t h
    let β := fun b : ℝ => γ t + b • p
    have hw (b : ℝ) : HasDerivAt β p b := by
      simpa only [one_smul] using ((hasDerivAt_id' b).smul_const p).const_add (γ t)
    have h₀ : β 0 = γ t := by simp [β]
    have h₁ : ContDiffAt ℝ 5 F (β 0) := h₀.symm ▸ h; have h₂ := along_step (r:=4) hw EventuallyEq.rfl h₁
    have h₃ := (along_step (r:=3) hw h₂ (along_smooth (r:=4) p h₁)).eq_of_nhds; exact h₃.trans (congrArg H h₀)
  have h₀ : ContDiffAt ℝ 3 H (γ s) := along_smooth (r:=3) _ (along_smooth (r:=4) _ ht)
  refine ⟨(h₀.comp s (show ContDiffAt ℝ 3 γ s by unfold γ;fun_prop)).congr_of_eventuallyEq he,?_⟩
  have h₁ := along_step (r:=2) hv he h₀; have h₂ := along_step (r:=1) hv h₁ (along_smooth (r:=2) _ h₀)
  have h₃ := along_step (r:=0) hv h₂ (along_smooth (r:=1) _ (along_smooth (r:=2) _ h₀))
  have h₄ := (along_bound u (along_bound u (along_bound u
    (along_bound p (along_bound (F:=F) (x:=s • u) p hb).der).der).der).der).base
  rw [h₃.eq_of_nhds,← Real.norm_eq_abs]; rwa [add_zero] at h₄
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove

namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Tower Matrices TheStatementsProvedTogether FibreActionProof Helix
variable {L n k : ℕ} {a : ℝ}
local notation "M" => ComplexMatrix2
variable {v : Vertex L n k 0 → M}

/-! The actual chart energy is equivariant near the identity for
arbitrary multiplier and field. This includes directions normal to
the subspace of periodic variations. -/
theorem full_rotation (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k)
    (hn : 0 < n) (hv : v ∈ gaugeGroupAt L n k 0) : ∃ P : FullForms L n k ≃ₗ[ℝ] FullForms L n k,
    ∀ x, IsConjugatedCurrent v x.1 (P x).1 ∧ (P x).2.val = adjointForm (restrictVertexFunction k v) x.2.val := by
  let T := tower_data hL hk hn
  obtain ⟨A,hA⟩ := level_rotation T hv
  obtain ⟨C,hC⟩ := (adjoint_equivs T le_rfl (Tower.GaugeCovarianceProof.restrictVertexFunction_mem hv k)).1
  exact ⟨A.prodCongr C,fun ξ => ⟨hA ξ.1,hC ξ.2⟩⟩

noncomputable def state_cost (a : ℝ) (X : ChainPoint L n k) (p : edgeFormSpace L n k k) :=
  chainFreeEnergy a X p / ((2*L^n : ℕ) : ℝ)^4

theorem cost_rotation (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) (hn : 0 < n) (hv : v ∈ gaugeGroupAt L n k 0) {X : ChainPoint L n k} (hP : IsCompactValued X)
    {p p' : edgeFormSpace L n k k} (hp : p'.val = adjointForm (restrictVertexFunction k v) p.val) :
    state_cost a (gaugeTransformPoint v X) p' = state_cost a X p := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  exact congrArg (· / ((2*L^n : ℕ) : ℝ)^4) (energy_covariant (a:=a) hL hk hn hP hv hp)
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
end
