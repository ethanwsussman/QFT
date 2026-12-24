import YangMills.ConstantLinks.TangentVolume


namespace YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open Filter Tower Matrices GaugeChangeHessian CompactPointChain TheStatementsProvedTogether
open Helix

section
open FibreActionProof
variable {L n k : ℕ} {a d : ℝ}

theorem SmoothPoint.coords [NeZero L] {Y : ℝ → ChainPoint L n k} (h : SmoothPoint Y) :
    ContDiffAt ℝ 2 (fun z => toCoordinates (Y z)) 0 := by
  refine contDiffAt_pi.mpr ?_; rintro (b | ⟨i,c⟩)
  · exact h.fine b.1
  · exact h.noise i c

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}

/-! Finite-dimensional source regularity from the physical stationarity
equations. Evaluation against the last noise tangent reads out any
coordinate of the top multiplier. -/
/-- Recover a smooth vector from all its scalar products. -/
theorem tested {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    {X : E → D} (h : ∀ y, ContDiffAt ℝ r (fun x => inner ℝ (X x) y) 0) : ContDiffAt ℝ r X 0 := by
  let b := stdOrthonormalBasis ℝ D
  have he : X = fun x => ∑ i, inner ℝ (X x) (b i) • b i := funext fun x => by
    simp only [← real_inner_comm (X x),b.sum_repr']
  rw [he]; exact ContDiffAt.sum fun i _ => (h _).smul contDiffAt_const

theorem linear_image {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → D} (P : D →ₗ[ℝ] F) (h : ContDiffAt ℝ r u 0) :
    ContDiffAt ℝ r (fun x => P (u x)) 0 := P.toContinuousLinearMap.contDiff.contDiffAt.comp 0 h
end

theorem smooth_of_tests {A F : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : InnerProductSpace.Core ℝ A) {u : ℝ → A} (P : A →ₗ[ℝ] F)
    (h : ∀ ξ, ContDiffAt ℝ 2 (fun t => c.inner (u t) ξ) 0) : ContDiffAt ℝ 2 (P ∘ u) 0 := by
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  exact linear_image P (tested (X:=u) h)

theorem smooth_sources [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n)
    {Y : ℝ → ChainPoint L n k} {μ : ℝ → edgeFormSpace L n k k} (hy : SmoothPoint Y)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), UniformMinimum a L n k d t (Y t) (μ t)) : ContDiffAt ℝ 2 μ 0 := by
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  have hC := PauliCoordinates.edgeFormsEuclidean_of (k := k+1) hL hn
  have := hC.1
  have ha := contDiffAt_chainAction_coords hm.self_of_nhds.2.1.compact a 3
  refine smooth_of_tests hC.2.choose (u:=μ) LinearMap.id fun β => ?_
  let ξ := RunningCouplingSlope.lastNoiseTangent β
  have hv : ContDiffAt ℝ 2 (fun z => toAlgebraValues ξ * toCoordinates (Y z)) 0 := contDiffAt_const.mul hy.coords
  apply (((ha.fderiv_right (m := 2) (by norm_num)).comp 0 hy.coords).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [hm] with t ht
  have hT := GaugeChangeHessian.topDeriv_spec (tower_data hL hk hn).orientation ht.2.1.compact
  have he : topDeriv (Y t) ξ = β := Subtype.ext ((hT _).trans (tangentTransport_singleNoise_at (Y t) (Fin.last k) β))
  have hβ := ht.2.2 ξ; rw [he, leftDeriv_eq_fderiv ht.2.1.compact] at hβ
  exact (hC.2.choose_spec (μ t) β).trans hβ.symm

/-! A smooth minimizing curve with its physical second derivative. -/
structure SmoothBranch (a : ℝ) (L n k : ℕ) [NeZero L] (d : ℝ)
    (Y : ℝ → ChainPoint L n k) (μ : ℝ → edgeFormSpace L n k k) : Prop where
  base : Y 0 = quietPoint (links L n k d 0)
  dual : μ 0 = 0
  coordinates : SmoothPoint Y
  multiplier : ContDiffAt ℝ 2 μ 0
  minimum : ∀ᶠ t in 𝓝 (0 : ℝ), UniformMinimum a L n k d t (Y t) (μ t)
  aligned : Aligned a L n k d (fun t => chainFreeEnergy a (Y t) (μ t) / ((2*L^n : ℕ) : ℝ)^4)
end

section
open FibreActionProof
variable {L n k : ℕ}
local notation "M" => ComplexMatrix2

/-! At a stationary compact field, differentiating a left variation in
the left chart yields the symmetric Hessian. The discrepancy is a
Lie bracket and is killed by stationarity. -/
theorem lift_values (ξ : LevelForms L n k) (i : Coordinate L n k) :
    ∃ A ∈ ComplexMatrix2.hermitianTraceless, toAlgebraValues ξ i = Complex.I • A := by
  rcases i with b | ⟨j,c⟩
  · exact ⟨_,ξ.1.2.1 _ b.2,rfl⟩
  · exact ⟨_,(ξ.2 j).2.1 _ c.2,rfl⟩

theorem bracket_lift (hx : OrientationDichotomyThroughTop L n k) (ξ η : LevelForms L n k) : ∃ τ : LevelForms L n k,
    toAlgebraValues ξ * toAlgebraValues η - toAlgebraValues η * toAlgebraValues ξ = (2:ℝ) • toAlgebraValues τ := by
  choose A hA hxA using lift_values ξ
  choose B hB hxB using lift_values η
  obtain ⟨τ,hτ⟩ := algebra_coordinates hx _ (fun i =>
    Tower.RealQuadraticTransposes.halfI_smul_bracket_mem (hA i) (hB i))
  refine ⟨τ,funext fun i => ?_⟩
  rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.smul_apply,hxA,hxB,hτ,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← smul_sub,
    Ring.lie_def,← Complex.coe_smul,smul_smul,smul_smul,smul_smul]
  congr 1; push_cast; ring

section
variable [NeZero L]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E → ChainPoint L n k} {z : E} {P : E → LevelForms L n k}

structure ChartDifferential (Y : E → ChainPoint L n k) (z : E) (P : E → LevelForms L n k) : Prop where
  compact : ∀ᶠ x in 𝓝 z, IsCompactValued (Y x)
  smooth : ContDiffAt ℝ 2 (toCoordinates ∘ Y) z
  derivative : ∀ x, fderiv ℝ (toCoordinates ∘ Y) z x = toAlgebraValues (P x) * toCoordinates (Y z)

theorem ChartDifferential.left {a : ℝ} (h : ChartDifferential Y z P) (hx : OrientationDichotomyThroughTop L n k)
    (hs : ∀ ζ, leftDeriv (chainAction a) (Y z) ζ = 0) (ξ : LevelForms L n k) : ∃ H : E →L[ℝ] ℝ, HasFDerivAt
    (fun x => leftDeriv (chainAction a) (Y x) ξ) H z ∧ ∀ x, H x = leftSecondDeriv (chainAction a) (Y z) (P x) ξ := by
  have hY := h.compact.self_of_nhds
  have hw := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hΦ : ContDiffAt ℝ 2 (chainActionCoords a) ((toCoordinates ∘ Y) z) := contDiffAt_chainAction_coords hY a
  have hf := ((hΦ.fderiv_right (m:=1) (by norm_num)).differentiableAt_one.hasFDerivAt.comp z hw).clm_apply
    (hw.const_mul (toAlgebraValues ξ))
  refine ⟨_,hf.congr_of_eventuallyEq ?_,fun x => ?_⟩
  · filter_upwards [h.compact] with x hX
    exact leftDeriv_eq_fderiv hX a ξ
  simp only [add_apply,ContinuousLinearMap.comp_apply, smul_apply,ContinuousLinearMap.flip_apply,h.derivative]
  let w := toCoordinates (Y z)
  let u := toAlgebraValues (P x); let v := toAlgebraValues ξ
  change fderiv ℝ (chainActionCoords a) w (v * (u * w)) +
    fderiv ℝ (fderiv ℝ (chainActionCoords a)) w (u * w) (v * w) = _
  obtain ⟨τ,hτ⟩ := bracket_lift hx (P x) ξ; have h0 := hs τ; rw [leftDeriv_eq_fderiv hY] at h0
  have he := congrArg (fun t => fderiv ℝ (chainActionCoords a) w (t * w)) hτ
  simp only [sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul] at he
  conv_rhs => erw [leftSecondDeriv_eq_hessian hY, hessian_pullChart hΦ]
  simp only [w,u,v,Function.comp_apply,add_mul,map_add,← mul_assoc] at h0 he ⊢; linarith only [h0, he]

theorem ChartDifferential.boundary (h : ChartDifferential Y z P) (j : ℕ) (hj : j ≤ k) (b : Edge L n k j)
    (hb : b.IsPositivelyOriented) : ∃ H : E →L[ℝ] M, HasFDerivAt (fun x => levelField (Y x) j b) H z ∧
    ∀ x, H x = (Complex.I • tangentTransport (Y z) (P x) j b) * levelField (Y z) j b := by
  have hY := h.compact.self_of_nhds
  have hw := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hΦ := MinimizerDrift.contDiffAt_levelField_coords hY hj b
  have hf := (hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp z hw
  refine ⟨_,hf.congr_of_eventuallyEq ?_,fun x => ?_⟩
  · filter_upwards [h.compact] with x hX
    simp only [Function.comp_apply,ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))]
  rw [ContinuousLinearMap.comp_apply,h.derivative]
  exact MinimizerDrift.levelFieldDeriv_eq_tangentTransport hY (P x) j hj b hb
end

/-! The whole two-colour family is affine in the shifted left chart.
The two directions have disjoint edge supports. -/
noncomputable def permanent (L k : ℕ) (i : Fin 3) := finestMesh L k • ComplexMatrix2.pauliFamily i

theorem axis_generator (s : ℝ) (i : Fin 3) :
    axis L k s i = ComplexMatrix2.matExp (s • (Complex.I • permanent L k i)) := by
  rw [axis,permanent,Complex.coe_smul,smul_comm s,smul_smul,mul_comm s]

theorem translate_exp (s d : ℝ) (A : M) :
    ComplexMatrix2.matExp ((s-d) • A) * ComplexMatrix2.matExp (d • A) = ComplexMatrix2.matExp (s • A) := by
  have hc := ((Commute.refl A).smul_left (s-d)).smul_right d; unfold ComplexMatrix2.matExp
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    (by rw [NormedSpace.expSeries_radius_eq_top]; simp)
    (by rw [NormedSpace.expSeries_radius_eq_top]; simp), ← add_smul,sub_add_cancel]
end

variable {L n k : ℕ} {a d : ℝ}

/-! The field and the top multiplier share a single tangent space. -/
noncomputable abbrev FullForms (L n k : ℕ) := LevelForms L n k × edgeFormSpace L n k k

theorem finite_full (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) :
    FiniteDimensional ℝ (FullForms L n k) := by
  have := (PauliCoordinates.levelFormsEuclidean_of (k := k) hL hn).1
  have := (PauliCoordinates.edgeFormsEuclidean_of (k := k) hL hn).1; infer_instance

noncomputable def localPoint (d : ℝ) (x : FullForms L n k) := expMove x.1 (quietPoint (links L n k d 0))

def PlaneIdentity (A B : LevelForms L n k) : Prop :=
  ∀ d s t : ℝ, expMove ((s-d) • A + t • B) (quietPoint (links L n k d 0)) = quietPoint (links L n k s t)

open FibreActionProof in
theorem SmoothBranch.chart [NeZero L] {Y : ℝ → ChainPoint L n k} {p : ℝ → edgeFormSpace L n k k}
    (hy : SmoothBranch a L n k d Y p) (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) (hn : 0 < n) :
    ∃ u : ℝ → LevelForms L n k, u 0 = 0 ∧ ContDiffAt ℝ 2 u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), expMove (u t) (quietPoint (links L n k d 0)) = Y t := by
  have hc := hy.minimum.mono fun _ hm => hm.2.1.compact
  obtain ⟨u,h0,hu,hr⟩ := smooth_log_coordinates (tower_data hL hk hn).orientation hy.coordinates.coords
    (hc.mono fun _ ht => toCoordinates_mem_compact ht)
  refine ⟨u,h0,hu,?_⟩; filter_upwards [hr,hc] with t hrt ht
  have hY := congrArg ofCoordinates hrt
  rwa [ofCoordinates_expChart, ofCoordinates_toCoordinates (ht.2 0 (Nat.zero_le _)),hy.base] at hY
end YangMills.Construction.RunningCouplingSlope.Quiet.Orbit
