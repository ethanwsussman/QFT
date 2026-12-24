import YangMills.Polymers.Contours.FactorOfAClassIsOneRuleProof
import YangMills.Polymers.Contours.ChartMarkMeasurability
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
open ColdStepAtMirrorFrames
def restrictToSet {ι : Type} [DecidableEq ι] (X : Finset ι) (η : BondField ι) : BondField ι :=
  fun b => if b ∈ X then η b else 0
def restrictedPotential {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (X : Finset ι) (Ψ : BondField ι → ℝ)
    (η : BondField ι) : ℝ := Ψ (restrictToSet X η) + c / 2 * ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2
def restrictedGradBound {ι : Type} [Fintype ι] [DecidableEq ι] (ρ c C₁ : ℝ) (X : Finset ι) (K : ι → ι → ℝ)
    (b : ι) : ℝ :=
  if b ∈ X then ρ * ∑ b' ∈ Finset.univ \ X, K b b' else C₁ + c * ρ
namespace BallLaws
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ m κ : ℝ} {p : ℝ → ℝ}
def ballProduct (ι : Type) (ρ : ℝ) : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ}
theorem isOpen_ballProduct : IsOpen (ballProduct ι ρ) := YangMills.isOpen_coordinateNorm_lt ρ
theorem fderiv_linComb {Ψ₀ Ψ₁ : BondField ι → ℝ} (h₀ : ContDiff ℝ 3 Ψ₀) (h₁ : ContDiff ℝ 3 Ψ₁)
    (c₀ c₁ : ℝ) (η u : BondField ι) :
    fderiv ℝ (fun ζ => c₀ * Ψ₀ ζ + c₁ * Ψ₁ ζ) η u = c₀ * fderiv ℝ Ψ₀ η u + c₁ * fderiv ℝ Ψ₁ η u := by
  exact congrArg (fun D : BondField ι →L[ℝ] ℝ => D u)
    (((h₀.differentiable (by norm_num) η).hasFDerivAt.const_mul c₀).add
      ((h₁.differentiable (by norm_num) η).hasFDerivAt.const_mul c₁)).fderiv
theorem secondDerivAlong_linComb {Ψ₀ Ψ₁ : BondField ι → ℝ} (h₀ : ContDiff ℝ 3 Ψ₀) (h₁ : ContDiff ℝ 3 Ψ₁)
    (c₀ c₁ : ℝ) (η u w : BondField ι) : secondDerivAlong (fun ζ => c₀ * Ψ₀ ζ + c₁ * Ψ₁ ζ) η u w =
      c₀ * secondDerivAlong Ψ₀ η u w + c₁ * secondDerivAlong Ψ₁ η u w := by
  simp only [secondDerivAlong, fderiv_linComb h₀ h₁]
  exact congrArg (fun D : BondField ι →L[ℝ] ℝ => D w)
    (((differentiable_fderiv_apply h₀ u η).hasFDerivAt.const_mul c₀).add
      ((differentiable_fderiv_apply h₁ u η).hasFDerivAt.const_mul c₁)).fderiv
theorem isUniformlyConvexDecaying_convexComb {d : ι → ι → ℝ} {Ψ₀ Ψ₁ : BondField ι → ℝ} {K₀ K₁ : ι → ι → ℝ}
    {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (H₀ : IsUniformlyConvexDecaying ρ m κ d Ψ₀ K₀)
    (H₁ : IsUniformlyConvexDecaying ρ m κ d Ψ₁ K₁) : IsUniformlyConvexDecaying ρ m κ d
    (fun ζ => (1 - v) * Ψ₀ ζ + v * Ψ₁ ζ) fun b b' => (1 - v) * K₀ b b' + v * K₁ b b' := by
  have hv := sub_nonneg.mpr h1
  refine ⟨(contDiff_const.mul H₀.smooth).add (contDiff_const.mul H₁.smooth), ?_, ?_, ?_, fun b => ?_⟩
  · intro η hη u; rw [secondDerivAlong_linComb H₀.smooth H₁.smooth]
    exact convex_Ici (𝕜 := ℝ) (_ : ℝ) (Set.mem_Ici.mpr (H₀.floor η hη u))
      (Set.mem_Ici.mpr (H₁.floor η hη u)) hv h0 (sub_add_cancel _ _)
  · intro η hη b b' e e'; rw [secondDerivAlong_linComb H₀.smooth H₁.smooth]
    have a₀ := H₀.kernel η hη b b' e e'; have a₁ := H₁.kernel η hη b b' e e'
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg h0]
    exact (add_le_add (mul_le_mul_of_nonneg_left a₀ hv) (mul_le_mul_of_nonneg_left a₁ h0)).trans_eq (by ring)
  · intro b b'; simp only [H₀.symm b b', H₁.symm b b']
  · simp only [add_mul, mul_assoc (1 - v), mul_assoc v, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact convex_Iic (𝕜 := ℝ) m (Set.mem_Iic.mpr (H₀.standingConstraints b))
      (Set.mem_Iic.mpr (H₁.standingConstraints b)) hv h0 (sub_add_cancel _ _)
theorem kernel_nonneg {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ} (hρ : 0 < ρ)
    (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (b b' : ι) : 0 ≤ K b b' := by apply ConvexMeasures.LocalCovariance.kernel_nonneg <;> assumption
abbrev restrictCLM (X : Finset ι) := LocalCalculus.restrictToBondsCLM X
theorem restrictCLM_apply (X : Finset ι) (η : BondField ι) : restrictCLM X η = restrictToSet X η :=
  LocalCalculus.restrictToBondsCLM_apply X η
theorem restrictCLM_bondVariation (X : Finset ι) (b : ι) (e : BondVector) :
    restrictCLM X (bondVariation b e) = if b ∈ X then bondVariation b e else 0 := by
  rw [LocalCalculus.restrictToBondsCLM_apply]; split_ifs with h
  · exact LocalCalculus.restrictToBonds_bondVariation_of_mem X h e
  · exact LocalCalculus.restrictToBonds_bondVariation_of_not_mem X h e
def gaussianOn (c : ℝ) (S : Finset ι) (η : BondField ι) : ℝ := c / 2 * ∑ b ∈ S, ‖η b‖ ^ 2
theorem gaussianOn_contDiff (c : ℝ) (S : Finset ι) : ContDiff ℝ 3 (gaussianOn (ι := ι) c S) :=
  contDiff_const.mul (ContDiff.sum fun b _ => (contDiff_apply ℝ (fun _ => BondVector) b).norm_sq ℝ)
theorem gaussianOn_fderiv (c : ℝ) (S : Finset ι) (η u : BondField ι) :
    fderiv ℝ (gaussianOn c S) η u = c * ∑ b ∈ S, inner ℝ (η b) (u b) := by
  have e : gaussianOn c S = halfSqNormOn c S := funext fun _ => Finset.mul_sum _ _ _
  rw [e, LocalCalculus.fderiv_halfSqNormOn_apply, Finset.mul_sum]
theorem gaussianOn_secondDerivAlong (c : ℝ) (S : Finset ι) (η u w : BondField ι) :
    secondDerivAlong (gaussianOn c S) η u w = c * ∑ b ∈ S, inner ℝ (w b) (u b) := by
  unfold secondDerivAlong
  have e : (fun ζ => fderiv ℝ (gaussianOn c S) ζ u) = ((c • ∑ b ∈ S, ((innerSL ℝ (u b)).comp
        (ContinuousLinearMap.proj b : BondField ι →L[ℝ] BondVector)) :
        BondField ι →L[ℝ] ℝ) : BondField ι → ℝ) := funext fun ζ => by
    rw [gaussianOn_fderiv]
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun b _ => real_inner_comm _ _
  rw [e, ContinuousLinearMap.fderiv, ← congrFun e w, gaussianOn_fderiv]
theorem restrictCLM_mem {X : Finset ι} {η : BondField ι} (hρ : 0 < ρ) (hη : ∀ b, ‖η b‖ < ρ) :
    ∀ b, ‖restrictCLM X η b‖ < ρ := by
  rw [restrictCLM_apply]; exact LocalCalculus.restrictToBonds_mem_openPolyball hρ X hη
theorem sum_inner_bondVariation (S : Finset ι) (b : ι) (η : BondField ι) (e : BondVector) :
    ∑ x ∈ S, inner ℝ (η x) ((bondVariation b e : BondField ι) x) = if b ∈ S then inner ℝ (η b) e else 0 := by
  by_cases hb : b ∈ S <;> simp [bondVariation, Pi.single_apply, apply_ite, hb]
theorem abs_sum_inner_bondVariation_le (S : Finset ι) (b b' : ι) (e e' : BondVector) :
    |∑ x ∈ S, inner ℝ ((bondVariation b' e' : BondField ι) x) ((bondVariation b e : BondField ι) x)| ≤
      (if b = b' then 1 else 0) * ‖e‖ * ‖e'‖ := by
  rw [sum_inner_bondVariation]; by_cases h : b = b'
  · subst b'; by_cases hb : b ∈ S
    · simpa [hb, bondVariation, mul_comm] using abs_real_inner_le_norm e' e
    · simp [hb, mul_nonneg (norm_nonneg e) (norm_nonneg e')]
  · simp [h, bondVariation, Pi.single_eq_of_ne h]
end BallLaws
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.ConvexDecoupling
open ClusterExpansionOfAStep ColdStepAtMirrorFrames ClusterExpansionOfAStep.BallLaws
set_option linter.unusedSectionVars false
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] {ρ m κ : ℝ}
def splitPotential (c : ℝ) (I : Finset α) (Lam : α → Finset ι) (Ψ : BondField ι → ℝ) (η : BondField ι) : ℝ :=
  ∑ i ∈ I, Ψ (restrictCLM (Lam i) η) + gaussianOn c (Finset.univ \ I.biUnion Lam) η
theorem contDiff_splitPotential {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (c : ℝ) (I : Finset α) (Lam : α → Finset ι) :
    ContDiff ℝ 3 (splitPotential c I Lam Ψ) :=
  (ContDiff.sum fun i _ => h.comp (restrictCLM (Lam i)).contDiff).add (gaussianOn_contDiff c _)
private theorem fderiv_sum_add {I : Finset α} {F : α → BondField ι → ℝ} {G : BondField ι → ℝ}
    {η : BondField ι} (hF : ∀ i ∈ I, DifferentiableAt ℝ (F i) η) (hG : DifferentiableAt ℝ G η) (u : BondField ι) :
    fderiv ℝ (fun ζ => (∑ i ∈ I, F i ζ) + G ζ) η u = (∑ i ∈ I, fderiv ℝ (F i) η u) + fderiv ℝ G η u := by
  rw [fderiv_fun_add (DifferentiableAt.fun_sum hF) hG, fderiv_fun_sum hF, _root_.add_apply, _root_.sum_apply]
theorem fderiv_splitPotential {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (c : ℝ) (I : Finset α)
    (Lam : α → Finset ι) (η u : BondField ι) :
    fderiv ℝ (splitPotential c I Lam Ψ) η u = (∑ i ∈ I, fderiv ℝ (fun ζ => Ψ (restrictCLM (Lam i) ζ)) η u) +
        fderiv ℝ (gaussianOn c (Finset.univ \ I.biUnion Lam)) η u :=
  fderiv_sum_add (I := I) (F := fun i ζ => Ψ (restrictCLM (Lam i) ζ))
    (fun i _ => (h.comp (restrictCLM (Lam i)).contDiff).differentiable (by norm_num) η)
    ((gaussianOn_contDiff c _).differentiable (by norm_num) η) u
theorem secondDerivAlong_splitPotential {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (c : ℝ) (I : Finset α)
    (Lam : α → Finset ι) (η u w : BondField ι) : secondDerivAlong (splitPotential c I Lam Ψ) η u w =
      ∑ i ∈ I, secondDerivAlong Ψ (restrictCLM (Lam i) η) (restrictCLM (Lam i) u) (restrictCLM (Lam i) w) +
        c * ∑ x ∈ Finset.univ \ I.biUnion Lam, inner ℝ (w x) (u x) := by
  change fderiv ℝ (fun ζ => fderiv ℝ (splitPotential c I Lam Ψ) ζ u) η w = _; simp_rw [fderiv_splitPotential h]
  rw [fderiv_sum_add (I := I) (F := fun i ζ => fderiv ℝ (fun ξ => Ψ (restrictCLM (Lam i) ξ)) ζ u)
    (fun i _ => differentiable_fderiv_apply (h.comp (restrictCLM (Lam i)).contDiff) u η)
    (differentiable_fderiv_apply (gaussianOn_contDiff c (Finset.univ \ I.biUnion Lam)) u η)]
  change (∑ i ∈ I, secondDerivAlong (fun ζ => Ψ (restrictCLM (Lam i) ζ)) η u w) +
    secondDerivAlong (gaussianOn c (Finset.univ \ I.biUnion Lam)) η u w = _
  have hrestrict (i : α) := secondDerivAlong_comp_affine h (restrictCLM (Lam i)) 0 η u w
  simp only [zero_add] at hrestrict; simp_rw [hrestrict, gaussianOn_secondDerivAlong]
theorem sum_norm_sq_restrict (X : Finset ι) (u : BondField ι) : ∑ b, ‖restrictCLM X u b‖ ^ 2 = ∑ b ∈ X, ‖u b‖ ^ 2 := by
  simp only [restrictCLM_apply, restrictToSet, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_mem, Finset.univ_inter]
-- Disjointness lets us keep the original interaction kernel off the diagonal.
theorem isUniformlyConvexDecaying_splitPotential {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ} {c : ℝ}
    (hρ : 0 < ρ) (hd : IsPseudoMetricOnBonds d) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K)
    (hc : 2 * m ≤ c) (hm : 0 < m)
    {I : Finset α} {Lam : α → Finset ι} (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Lam i) (Lam j)) :
    IsUniformlyConvexDecaying ρ m κ d (splitPotential c I Lam Ψ) (fun b b' => K b b' + if b = b' then c else 0) := by
  have hc0 : 0 ≤ c := by linarith
  refine ⟨contDiff_splitPotential H.smooth c I Lam, @fun η hη u => ?_, ?_, @fun b b' => ?_, ?_⟩
  · simp only [secondDerivAlong_splitPotential H.smooth, real_inner_self_eq_norm_sq]
    rw [← Finset.sum_sdiff (Finset.subset_univ (I.biUnion Lam)), add_comm, mul_add,
      Finset.sum_biUnion (show (I : Set α).PairwiseDisjoint Lam from fun i hi j hj hij => hdis i hi j hj hij), Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_right hc (by positivity))
    have := H.floor (restrictCLM (Lam i) η) (restrictCLM_mem hρ hη) (restrictCLM (Lam i) u)
    rwa [sum_norm_sq_restrict] at this
  · intro η hη b b' e e'; rw [secondDerivAlong_splitPotential H.smooth]
    have hK := kernel_nonneg hρ H b b'; refine (abs_add_le _ _).trans ?_
    rw [add_mul, add_mul, abs_mul, abs_of_nonneg hc0]; refine add_le_add ?_ ?_
    · -- Only the block containing the first varied bond can contribute.
      by_cases hb : ∃ i ∈ I, b ∈ Lam i
      · obtain ⟨i, hi, hbi⟩ := hb; rw [Finset.sum_eq_single_of_mem i hi]
        · rw [restrictCLM_bondVariation, if_pos hbi, restrictCLM_bondVariation]
          split
          · exact H.kernel _ (restrictCLM_mem hρ hη) b b' e e'
          · simp only [secondDerivAlong, map_zero, abs_zero]; positivity
        · intro j hj hji; have hbj : b ∉ Lam j := fun h => Finset.disjoint_left.mp (hdis j hj i hi hji) h hbi
          simp [restrictCLM_bondVariation, hbj, secondDerivAlong]
      · rw [Finset.sum_eq_zero, abs_zero]
        · positivity
        · intro i hi
          have hbi : b ∉ Lam i := fun h => hb ⟨i, hi, h⟩; simp [restrictCLM_bondVariation, hbi, secondDerivAlong]
    · refine (mul_le_mul_of_nonneg_left (abs_sum_inner_bondVariation_le _ _ _ _ _) hc0).trans_eq ?_
      by_cases h : b = b' <;> simp [h, mul_assoc]
  · simp only [H.symm b b', eq_comm]
  · refine fun b => le_trans (le_of_eq (Finset.sum_congr rfl fun b' _ => ?_)) (H.standingConstraints b)
    by_cases h : b = b' <;> simp [h, hd.self]
end YangMills.Construction.ConvexDecoupling

namespace YangMills.Construction.ClusterExpansionOfAStep
open ColdStepAtMirrorFrames
namespace BallLaws
open ConvexDecoupling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ m κ : ℝ}
theorem restrictedPotential_eq_split (c : ℝ) (X : Finset ι) (Ψ : BondField ι → ℝ) :
    restrictedPotential c X Ψ = splitPotential c {()} (fun _ => X) Ψ := funext fun ζ => by
  simp only [splitPotential, Finset.sum_singleton, Finset.singleton_biUnion, restrictedPotential,
    gaussianOn, restrictCLM_apply]
theorem isUniformlyConvexDecaying_restrictedPotential {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    {c : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hd : IsPseudoMetricOnBonds d) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K)
    (hc : 2 * m ≤ c) (X : Finset ι) :
    IsUniformlyConvexDecaying ρ m κ d (restrictedPotential c X Ψ) fun b b' => K b b' + (if b = b' then c else 0) := by
  rw [restrictedPotential_eq_split]
  exact isUniformlyConvexDecaying_splitPotential (I := {()}) (Lam := fun _ => X) hρ hd H hc hm
    (fun i _ j _ h => False.elim (h (Subsingleton.elim i j)))
theorem fderiv_restrictedPotential {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (c : ℝ) (X : Finset ι)
    (η a : BondField ι) : fderiv ℝ (restrictedPotential c X Ψ) η a = fderiv ℝ Ψ (restrictCLM X η) (restrictCLM X a) +
      c * ∑ x ∈ Finset.univ \ X, inner ℝ (η x) (a x) := by
  rw [restrictedPotential_eq_split, fderiv_splitPotential h, Finset.sum_singleton, Finset.singleton_biUnion,
    fderiv_comp_clm h, gaussianOn_fderiv]
theorem abs_mix_le {v a b B : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - v) * a + v * b| ≤ B :=
  abs_le.mpr (convex_Icc (𝕜 := ℝ) (-B) B (show a ∈ Set.Icc (-B) B from abs_le.mp ha)
    (show b ∈ Set.Icc (-B) B from abs_le.mp hb) (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _))
theorem isAdmissiblePotential_convexComb {d : ι → ι → ℝ} {F G : BondField ι → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hf : IsAdmissiblePotential ρ m κ d F) (hg : IsAdmissiblePotential ρ m κ d G) :
    IsAdmissiblePotential ρ m κ d (fun y => (1 - t) * F y + t * G y) := by
  obtain ⟨KF, hF, sF⟩ := hf
  obtain ⟨KG, hG, sG⟩ := hg; refine ⟨_, isUniformlyConvexDecaying_convexComb ht0 ht1 hF hG, fun p e => ?_⟩
  rw [bondPartialDeriv, fderiv_linComb hF.smooth hG.smooth]; exact abs_mix_le ht0 ht1 (sF p e) (sG p e)
theorem isAdmissiblePotential_gaussianOn {d : ι → ι → ℝ} {c : ℝ} (hm : 0 < m)
    (hd : IsPseudoMetricOnBonds d) (hc : 2 * m ≤ c) : IsAdmissiblePotential ρ m κ d (gaussianOn c Finset.univ) := by
  have hc0 : 0 ≤ c := by linarith
  refine ⟨fun b b' => if b = b' then c else 0,
    ⟨gaussianOn_contDiff c _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro η _ u; simp only [gaussianOn_secondDerivAlong, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro η _ b b' e e'; rw [gaussianOn_secondDerivAlong, abs_mul, abs_of_nonneg hc0]
    simpa [← mul_assoc, mul_ite] using
      mul_le_mul_of_nonneg_left (abs_sum_inner_bondVariation_le Finset.univ b b' e e') hc0
  · intro b b'; simp [eq_comm]
  · refine fun b => (Finset.sum_eq_zero fun b' _ => ?_).le.trans hm.le
    by_cases hb : b = b'
    · simp [hb, hd.self]
    · simp [hb]
  · intro b e; rw [bondPartialDeriv, gaussianOn_fderiv]
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, mul_zero, abs_zero]; positivity
theorem isAdmissiblePotential_restrictedPotential {d : ι → ι → ℝ} {c : ℝ} {Ψ : BondField ι → ℝ}
    (hρ : 0 < ρ) (hm : 0 < m) (hd : IsPseudoMetricOnBonds d) (hc : 2 * m ≤ c) (X : Finset ι)
    (h : IsAdmissiblePotential ρ m κ d Ψ) : IsAdmissiblePotential ρ m κ d (restrictedPotential c X Ψ) := by
  obtain ⟨K, hK, sK⟩ := h
  refine ⟨_, isUniformlyConvexDecaying_restrictedPotential hρ hm hd hK hc X, fun p e => ?_⟩
  unfold bondPartialDeriv; rw [fderiv_restrictedPotential hK.smooth, map_zero, restrictCLM_bondVariation]
  simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, mul_zero, add_zero]
  split
  · exact sK p e
  · rw [map_zero, abs_zero]; positivity
end BallLaws
open BlockAverages TorusFields TorusLumps StepSettings
namespace LocalIntegralBound
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
theorem coordNorm_eq_norm (v : E3) : coordNorm v = ‖v‖ := by apply BlockTrees.norm_toImaginary
open Classical in
theorem integral_cutoff_le {ι : Type} [Fintype ι] {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (U : (ι → E3) → ℝ) (m : ℝ) (hU : ∀ ζ, (∀ b, ‖ζ b‖ < ρ) → -U ζ ≤ m) : ∫ ζ : ι → E3, (∏ b,
    cutoffFactor ρ p (coordNorm (ζ b))) * Real.exp (-U ζ) ≤ liePointBallVolume ρ ^ Fintype.card ι * Real.exp m := by
  have hfin : volume (Metric.ball (0 : E3) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  set g : (ι → E3) → ℝ :=
    fun ζ => (∏ b, (Metric.ball (0 : E3) ρ).indicator (fun _ => (1 : ℝ)) (ζ b)) * Real.exp m with hg
  have hint1 : Integrable ((Metric.ball (0 : E3) ρ).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrableOn_const (by exact hfin))
  have hgi : Integrable g := by
    refine Integrable.mul_const ?_ _
    exact Integrable.fintype_prod (f := fun _ => (Metric.ball (0 : E3) ρ).indicator (fun _ => (1 : ℝ))) fun _ => hint1
  have hle : ∫ ζ : ι → E3, (∏ b, cutoffFactor ρ p (coordNorm (ζ b))) * Real.exp (-U ζ) ≤ ∫ ζ, g ζ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => ?_) hgi
      (Filter.Eventually.of_forall fun ζ => ?_)
    · exact mul_nonneg (Finset.prod_nonneg fun b _ => CoarseFactorLocality.cutoffFactor_nonneg _) (Real.exp_pos _).le
    · show _ ≤ g ζ
      by_cases hz : ∀ b, ‖ζ b‖ < ρ
      · have h1 : ∏ b, cutoffFactor ρ p (coordNorm (ζ b)) ≤ 1 :=
          Finset.prod_le_one₀ (fun b _ => CoarseFactorLocality.cutoffFactor_nonneg _)
            fun b _ => CoarseFactorLocality.cutoffFactor_le_one hρ hp (by rw [coordNorm_eq_norm]; exact norm_nonneg _)
        have h2 : ∏ b, (Metric.ball (0 : E3) ρ).indicator (fun _ => (1 : ℝ)) (ζ b) = 1 :=
          Finset.prod_eq_one fun b _ => by simp [Set.indicator, hz b]
        simp only [hg, h2, one_mul]
        calc _ ≤ 1 * Real.exp (-U ζ) := by gcongr
          _ ≤ _ := by simpa using Real.exp_le_exp.mpr (hU ζ hz)
      · push Not at hz; obtain ⟨b, hb⟩ := hz
        have h0 : ∏ b, cutoffFactor ρ p (coordNorm (ζ b)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ b) (by
            simp [cutoffFactor, coordNorm_eq_norm, not_lt.mpr hb])
        show (∏ b, cutoffFactor ρ p (coordNorm (ζ b))) * Real.exp (-U ζ) ≤ g ζ; rw [h0, zero_mul]
        exact mul_nonneg (Finset.prod_nonneg fun b _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Real.exp_pos _).le
  refine hle.trans (le_of_eq ?_); simp only [hg]
  rw [integral_mul_const,
    integral_fintype_prod_volume_eq_pow ((Metric.ball (0 : E3) ρ).indicator (fun _ => (1 : ℝ)))]
  simp [liePointBallVolume, integral_indicator Metric.isOpen_ball.measurableSet, Measure.real]
end LocalIntegralBound
open LocalIntegralBound
theorem localIntegralLeBallVolume_holds : LocalIntegralLeBallVolume := by
  intro R n _ s N M hρ hp hU
  have := integral_cutoff_le hρ hp (s.localPotential N) M (fun ζ hζ => hU ζ fun b => by
    rw [coordNorm_eq_norm]
    exact hζ b)
  simpa [ChartSetting.localIntegral, Fintype.card_coe] using this

namespace GaussianBond
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)
noncomputable def cutGaussian (ρ : ℝ) (p : ℝ → ℝ) (c : ℝ) (z : Euclid3) : ℝ :=
  cutoffFactor ρ p (coordNorm z) * Real.exp (-(c * ‖z‖ ^ 2))
theorem cutGaussian_nonneg (ρ : ℝ) (p : ℝ → ℝ) (c : ℝ) (z : Euclid3) : 0 ≤ cutGaussian ρ p c z :=
  mul_nonneg (CoarseFactorLocality.cutoffFactor_nonneg _) (Real.exp_pos _).le
theorem volume_closedBall_eq (r : ℝ) (hr : 0 ≤ r) : (volume : Measure Euclid3).real
    (Metric.closedBall (0 : Euclid3) r) = r ^ 3 * (volume : Measure Euclid3).real (Metric.ball (0 : Euclid3) 1) := by
  unfold Measure.real
  rw [Measure.addHaar_closedBall volume (0 : Euclid3) hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp
theorem integral_cutGaussian_le {ρ c : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hc : 0 ≤ c) :
    ∫ z, cutGaussian ρ p c z ≤ ρ ^ 3 * (volume : Measure Euclid3).real (Metric.ball (0 : Euclid3) 1) := by
  have hsupport (z : Euclid3) (hz : z ∉ Metric.closedBall (0 : Euclid3) ρ) : cutGaussian ρ p c z = 0 := by
    have hn : ρ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simp [cutGaussian, cutoffFactor, coordNorm_eq_norm, if_neg (not_lt.mpr hn.le)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport, ← volume_closedBall_eq ρ hρ.le]
  refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs, ← one_mul ((volume : Measure Euclid3).real _)]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (cutGaussian_nonneg _ _ _ _)]
  exact mul_le_one₀ (CoarseFactorLocality.cutoffFactor_le_one hρ hp
    ((norm_nonneg z).trans_eq (coordNorm_eq_norm z).symm)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (sq_nonneg _))))

theorem le_integral_cutGaussian {ρ c ε : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hε : 0 ≤ ε)
    (hε' : ε ≤ 5 * ρ / 8) (hc : 0 ≤ c) (hint : Integrable (cutGaussian ρ p c)) : Real.exp (-(c * ε ^ 2)) *
    (ε ^ 3 * (volume : Measure Euclid3).real (Metric.ball (0 : Euclid3) 1)) ≤ ∫ z, cutGaussian ρ p c z := by
  rw [← volume_closedBall_eq ε hε]
  refine le_trans ?_ (setIntegral_le_integral (s := Metric.closedBall (0 : Euclid3) ε) hint
    (Filter.Eventually.of_forall (cutGaussian_nonneg ρ p c)))
  refine setIntegral_ge_of_const_le_real measurableSet_closedBall measure_closedBall_lt_top.ne
    (fun z hz => ?_) hint.integrableOn
  have hn : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  unfold cutGaussian cutoffFactor
  rw [coordNorm_eq_norm, if_pos (by linarith), hp.vanish_small _ (norm_nonneg z) (by linarith),
    neg_zero, Real.exp_zero, one_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hn 2) hc))
end GaussianBond
open GaussianBond in
theorem gaussianLogMassLeLog_holds (lam ρ : ℝ) (p : ℝ → ℝ) (hlam : 0 < lam) (hρ : 0 < ρ)
    (hp : IsCutoff ρ p) : ∃ C y₀ : ℝ, 0 < C ∧ ∀ R : StepSetup, R.ballRadius = ρ → R.barrierFn = p → y₀ ≤ R.coupling →
      |R.gaussianLogMass lam| ≤ C * Real.log R.coupling := by
  set v := (volume : Measure Euclid3).real (Metric.ball (0 : Euclid3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euclid3) one_pos).ne' measure_ball_lt_top.ne
  set A := |Real.log (ρ ^ 3 * v)| with hA
  set Bv := |Real.log v| with hBv
  refine ⟨A + Bv + lam / 2 + 2, max (Real.exp 1) ((8 / (5 * ρ)) ^ 2), by positivity, fun R hρR hpR hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := max_le_iff.mp hx; have hxpos : 0 < R.coupling := (Real.exp_pos 1).trans_le hx1
  have hlog1 : 1 ≤ Real.log R.coupling := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx1
  have hc0 : StepSetup.gaussianLogMass R lam = Real.log (∫ z, cutGaussian ρ p (R.coupling * lam / 2) z) := by
    unfold StepSetup.gaussianLogMass cutGaussian; rw [hρR, hpR]
  rw [hc0]; have hCpos : 0 ≤ A + Bv + lam / 2 + 2 := by positivity
  by_cases hint : Integrable (cutGaussian ρ p (R.coupling * lam / 2))
  · set ε := (Real.sqrt R.coupling)⁻¹ with hε; have hε0 : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hxpos)
    have hε2 : ε ^ 2 = R.coupling⁻¹ := by rw [hε, inv_pow, Real.sq_sqrt hxpos.le]
    have hεle : ε ≤ 5 * ρ / 8 := by
      have hsq : 8 / (5 * ρ) ≤ Real.sqrt R.coupling := by apply Real.le_sqrt_of_sq_le hx2
      rw [hε]; simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 8 / (5 * ρ)) hsq
    have hlow := le_integral_cutGaussian hρ hp hε0.le hεle (c := R.coupling * lam / 2) (by positivity) hint
    have hup := integral_cutGaussian_le hρ hp (c := R.coupling * lam / 2) (by positivity)
    have hcε : R.coupling * lam / 2 * ε ^ 2 = lam / 2 := hε2.symm ▸ (by field_simp); rw [hcε] at hlow
    have hIpos : 0 < Real.exp (-(lam / 2)) * (ε ^ 3 * v) := by positivity
    have hl1 := Real.log_le_log hIpos hlow; have hl2 := Real.log_le_log (hIpos.trans_le hlow) hup
    have hlogε : Real.log ε = -(Real.log R.coupling / 2) := by rw [hε, Real.log_inv, Real.log_sqrt hxpos.le]
    have hexp : Real.log (Real.exp (-(lam / 2)) * (ε ^ 3 * v)) = -(lam / 2) + (3 * Real.log ε + Real.log v) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (by positivity) hv0.ne', Real.log_pow]
      norm_num
    rw [hexp, hlogε] at hl1
    have a1 : Real.log (ρ ^ 3 * v) ≤ A := le_abs_self _; have a2 : -Bv ≤ Real.log v := neg_abs_le _
    have hA0 : 0 ≤ A := abs_nonneg _; have hB0 : 0 ≤ Bv := abs_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [integral_undef hint, Real.log_zero, abs_zero]; positivity
end YangMills.Construction.ClusterExpansionOfAStep
end
