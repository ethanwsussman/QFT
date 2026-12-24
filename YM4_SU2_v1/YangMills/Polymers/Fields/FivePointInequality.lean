import YangMills.Gibbs.Fields.ReflectionPicturesAndSpectralMeasures
import YangMills.Continuum.Spectrum.Coordinates
import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
import YangMills.Continuum.Spectrum.DiscTwoConstants

namespace YangMills.Construction.LatticeConventions.CoarseStepFivePoint
open MeasureTheory Set Filter Topology
open YangMills.Construction.OneLoopNotation YangMills.Construction.ComplexHilbert YangMills.Construction.ContractionUnitary
open YangMills.Construction.DiscTwoConstants
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder
section Abstract
variable {𝒦 𝒦' : Type} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
  [NormedAddCommGroup 𝒦'] [InnerProductSpace ℂ 𝒦'] [CompleteSpace 𝒦']
theorem nonneg_on_classes {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {v : X → H} (hd : DenseRange v) (P : H →L[ℂ] H) (h : ∀ x, 0 ≤ ⟪v x, P (v x)⟫_ℂ) : 0 ≤ P := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]; intro ψ
  have hψ : 0 ≤ ⟪ψ, P ψ⟫_ℂ := hd.induction_on (p := fun u => 0 ≤ ⟪u, P u⟫_ℂ) ψ
    (isClosed_le continuous_const (continuous_id.inner P.continuous)) h
  rw [← inner_conj_symm] at hψ; have hp : 0 ≤ ⟪P ψ, ψ⟫_ℂ := star_nonneg_iff.mp hψ
  exact ⟨(Complex.eq_re_of_ofReal_le (r := 0) hp).symm, (Complex.nonneg_iff.mp hp).1⟩


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (Φ : C(X, ℂ) →⋆ₐ[ℂ] 𝒦 →L[ℂ] 𝒦) (a u : C(X, ℂ))

private noncomputable def moment (D : ℕ) (p : Polynomial ℂ) : C(X,ℂ) :=
  ⟨fun x => (((a x).re ^ D * ‖p.eval (a x * u x)‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩

private def Estimates (ψ : 𝒦) : Prop := ∃ (D : ℕ) (C : ℝ), ∀ p A B, Bounds p A B →
    (⟪ψ, Φ (moment a u D p) ψ⟫_ℂ).re ≤ C * (A * B)

/-- A different damping power D is allowed on every vector. Testing p^n and
using Bernoulli's inequality removes that power in the limit. -/
private theorem pointwise {Y : Type} {v : Y → 𝒦} (hd : DenseRange v) (ha : ∀ x, (a x).re ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ g, ∀ x : X, g x ∈ spectrum ℂ (Φ g)) (h : ∀ i, Estimates Φ a u (v i))
    (x : X) (p : Polynomial ℂ) (A B : ℝ) (hp : Bounds p A B) : (a x).re * ‖p.eval (a x * u x)‖ ^ 2 ≤ A * B := by
  have hAB := mul_pos hp.1 hp.2.1
  let W := ((↑((A * B)⁻¹ : ℝ) : ℂ) • moment a u 1 p)
  have hW (y : X) : W y = ↑((a y).re * ‖p.eval (a y * u y)‖^2 / (A * B)) := by simp [W,moment,div_eq_inv_mul]
  have hpos : 0 ≤ Φ (1-W) := by
    apply nonneg_on_classes hd; intro i; obtain ⟨D,C,hC⟩ := h i
    have h0 : 0 ≤ Φ W := map_nonneg Φ fun y => by
      change 0 ≤ W y
      rw [hW]; exact Complex.nonneg_iff.mpr ⟨div_nonneg (mul_nonneg (ha y).1 (sq_nonneg _)) hAB.le, rfl⟩
    have him := (Complex.le_def.mp (((ContinuousLinearMap.nonneg_iff_isPositive).mp h0).inner_nonneg_right (v i))).2
    rw [map_sub,map_one, _root_.sub_apply, _root_.one_apply_eq_self,inner_sub_right]
    refine sub_nonneg.mpr (Complex.le_def.mpr ⟨?_,by
      simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using him.symm⟩)
    by_contra! hlt; let s := (⟪v i, Φ W (v i)⟫_ℂ).re - (⟪v i, v i⟫_ℂ).re
    have hsp : 0 < s := sub_pos.mpr hlt; obtain ⟨n,hn⟩ := exists_nat_gt (max (C/s) D)
    obtain ⟨hn,hD⟩ := max_lt_iff.mp hn; have hnD : D ≤ n := by exact_mod_cast hD.le
    have hn' : C < (n:ℝ) * s := (div_lt_iff₀ hsp).mp hn
    let L := (↑(((A * B)^n)⁻¹ : ℝ) : ℂ) • moment a u D (p^n)
    have hle : (n:ℂ) • (W-1) ≤ L := by
      intro y; have ht := ha y
      have hnn := div_nonneg (mul_nonneg ht.1 (sq_nonneg ‖p.eval (a y * u y)‖)) hAB.le
      have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ (a y).re * ‖p.eval (a y * u y)‖ ^ 2 / (A * B) - 1 by linarith) n
      rw [add_sub_cancel, div_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 n, pow_mul] at h1
      have h2 := h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht.1 ht.2 hnD) (by positivity)) (by positivity))
      change ((n:ℂ) • (W-1)) y ≤ L y
      simp only [L,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
        ContinuousMap.one_apply,hW,moment,ContinuousMap.coe_mk,Polynomial.eval_pow,norm_pow]
      norm_cast; rw [← div_eq_inv_mul]; linarith
    have hnn : 0 ≤ Φ (L - (n:ℂ) • (W-1)) := map_nonneg Φ (sub_nonneg.mpr hle)
    have hstep := (Complex.le_def.mp (((ContinuousLinearMap.nonneg_iff_isPositive).mp hnn).inner_nonneg_right (v i))).1
    have hp' := hC (p^n) (A^n) (B^n) ⟨pow_pos hp.1 _,pow_pos hp.2.1 _,
      fun t ht ht' => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hp.2.2.1 t ht ht') n,
      fun z hz => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hp.2.2.2 z hz) n⟩
    rw [← mul_pow] at hp'
    simp only [L,map_sub,map_smul,map_one,_root_.sub_apply,
      _root_.smul_apply,_root_.one_apply_eq_self,inner_sub_right,inner_smul_right,
      Complex.sub_re,Complex.mul_re,Complex.zero_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hstep
    exact hn'.not_ge (le_trans (by unfold s; linarith)
      ((inv_mul_le_iff₀ (pow_pos hAB n)).mpr (hp'.trans_eq (mul_comm _ _))))
  have hq := (Complex.le_def.mp (spectrum_nonneg_of_nonneg hpos (hs _ x))).1
  simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,hW,Complex.zero_re,
    Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hq
  exact (div_le_one hAB).mp (sub_nonneg.mp hq)

private theorem estimates (ψ : 𝒦) (D : ℕ) (β α : 𝒦') (T U : 𝒦' →L[ℂ] 𝒦')
    (hT : 0 ≤ T) (h1 : T ≤ 1) (hU : U ∈ unitary (𝒦' →L[ℂ] 𝒦')) (ha : ∀ x, ↑(a x).re = a x)
    (hread : ∀ k l : ℕ, ⟪ψ, Φ (a^(D+k+l) * (u^k * star (u^l))) ψ⟫_ℂ = ⟪β, (T^k * U^l) α⟫_ℂ) : Estimates Φ a u ψ := by
  refine ⟨D, ‖β‖ * ‖α‖, fun p A B hp => ?_⟩
  set I := Finset.range (p.natDegree + 1); let P := ∑ k ∈ I, p.coeff k • T^k
  let Q := ∑ l ∈ I, conj (p.coeff l) • U^l
  have hm : moment a u D p = ∑ k ∈ I, ∑ l ∈ I, (p.coeff k * conj (p.coeff l)) • (a^(D+k+l) * (u^k * star (u^l))) := by
    refine ContinuousMap.ext fun x => ?_; change (((a x).re ^ D * ‖p.eval (a x * u x)‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ha, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, Polynomial.eval_eq_sum_range, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [ContinuousMap.sum_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    have hreal : conj (a x) = a x := by rw [← ha x,Complex.conj_ofReal]
    simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.star_apply,smul_eq_mul,RCLike.star_def,map_mul,map_pow,hreal,mul_pow,pow_add]
    ring
  have he : ⟪ψ, Φ (moment a u D p) ψ⟫_ℂ = ⟪β, (P * Q) α⟫_ℂ := by
    rw [hm]
    simp only [P,Q,Finset.sum_mul_sum,smul_mul_smul_comm,map_sum,map_smul,
      _root_.sum_apply,_root_.smul_apply,inner_sum,inner_smul_right,hread]
  have hP : ‖P‖ ≤ A := by
    have hsa := IsSelfAdjoint.of_nonneg hT
    unfold P I; rw [← Polynomial.aeval_eq_sum_range, ← cfc_polynomial p T hsa.isStarNormal]
    refine norm_cfc_le hp.1.le ?_
    rw [← hsa.spectrumRestricts.algebraMap_image]; rintro _ ⟨t, ht, rfl⟩
    exact hp.2.2.1 t (spectrum_nonneg_of_nonneg hT ht) ((CFC.le_one_iff (R := ℝ) T).mp h1 t ht)
  have hQ : ‖Q‖ ≤ B := by
    let w := (⟨U,hU⟩ : unitary (𝒦' →L[ℂ] 𝒦'))⁻¹
    have heq : Q = star (Polynomial.aeval (w : 𝒦' →L[ℂ] 𝒦') p) := by
      rw [Polynomial.aeval_eq_sum_range, star_sum]
      simp only [Q,I,star_smul,star_pow,RCLike.star_def,
        show star (w : 𝒦' →L[ℂ] 𝒦') = U from star_star _]
    rw [heq,norm_star,← cfc_polynomial p (w : 𝒦' →L[ℂ] 𝒦')]
    exact norm_cfc_le hp.2.1.le fun z hz => hp.2.2.2 z (mem_sphere_zero_iff_norm.mp (Unitary.spectrum_subset_circle w hz))
  refine he.symm ▸ (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hPQ := (norm_mul_le P Q).trans (mul_le_mul hP hQ (norm_nonneg _) hp.1.le)
  exact (mul_le_mul_of_nonneg_left (((P * Q).le_opNorm α).trans
    (mul_le_mul_of_nonneg_right hPQ (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

private theorem cone (h_two : DiscTwoConstantsStatement) {Y : Type} {v : Y → 𝒦} (hd : DenseRange v)
    (hT : 0 ≤ Φ a) (h1 : Φ a ≤ 1) (hU : Φ u ∈ unitary (𝒦 →L[ℂ] 𝒦)) (hs : ∀ g, ∀ x : X, g x ∈ spectrum ℂ (Φ g))
    (h : (∀ x, ↑(a x).re = a x) → ∀ i, Estimates Φ a u (v i)) : Φ a * (2 - (Φ u + star (Φ u))) ≤ (1 - Φ a)^2 := by
  have hsa := IsSelfAdjoint.of_nonneg hT
  have hr (x) := hsa.mem_spectrum_eq_re (hs a x)
  have ha (x) : (a x).re ∈ Set.Icc (0:ℝ) 1 := ⟨(Complex.le_def.mp (spectrum_nonneg_of_nonneg hT (hs a x))).1,
      (Complex.le_def.mp ((CFC.le_one_iff (R := ℂ) (Φ a) hsa.isStarNormal).mp h1 _ (hs a x))).1⟩
  rw [← sub_nonneg]
  suffices 0 ≤ Φ ((1 - a)^2 - a * (2 - (u + star u))) by
    simpa only [map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,map_star] using this
  refine map_nonneg Φ fun x => ?_
  have hu : ‖u x‖ = 1 := mem_sphere_zero_iff_norm.mp (Unitary.spectrum_subset_circle ⟨Φ u,hU⟩ (hs u x))
  have hz : ‖a x * u x‖ = (a x).re := by
    rw [norm_mul,hu,mul_one,hr x,Complex.norm_real,Real.norm_of_nonneg (ha x).1,Complex.ofReal_re]
  have hineq := h_two _ (hz.trans_le (ha x).2)
    (by rw [hz];exact pointwise Φ a u hd ha hs (h fun x => (hr x).symm) x)
  rw [hz] at hineq
  have hval : (1 - a x)^2 - a x * (2 - (u x + conj (u x))) = Complex.ofReal (‖1 + a x * u x‖^2 - 4*(a x).re) := by
    have hre : conj (a x) = a x := by rw [hr x,Complex.conj_ofReal]
    have he : u x * conj (u x) = 1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    rw [Complex.ofReal_sub,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_add,map_one,
      map_mul,hre,Complex.ofReal_mul,←hr x]
    push_cast; linear_combination -(a x)^2 * he
  change 0 ≤ (1 - a x)^2 - a x * (2 - (u x + conj (u x)))
  exact hval.symm ▸ Complex.le_def.mpr ⟨sub_nonneg.mpr hineq,rfl⟩
end Abstract
section Lattice
open NormalHyperplane
open InfiniteLattice (GaugeField LatticeSymmetry LatticePoint localRegionObservables axisStep shift)
theorem exists_cube_radius (a : Spacing) (Q : Set Point) (hQ : Bornology.IsBounded Q) :
    ∃ R : ℕ, ∀ x ∈ Q, ∀ κ, |x κ| ≤ (R : ℝ) * (a : ℝ) := by
  obtain ⟨r, hr⟩ := hQ.subset_closedBall (0 : Point)
  obtain ⟨R, hR⟩ := exists_nat_ge (r / (a : ℝ)); refine ⟨R, fun x hx κ => ?_⟩
  have h₁ : ‖x‖ ≤ r := by simpa using hr hx
  exact ((show |x κ| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x κ).trans h₁).trans ((div_le_iff₀ a.2).mp hR)
theorem euclidDot_diagonal {μ lam : Direction} (x : Point) :
    euclidDot (basisVector μ + basisVector lam) x = x μ + x lam := by
  simp [euclidDot, basisVector, add_mul, Finset.sum_add_distrib, Pi.single_apply]
theorem euclidNorm_diagonal_sq {μ lam : Direction} (hne : μ ≠ lam) :
    euclidNorm (basisVector μ + basisVector lam) ^ 2 = 2 := by
  rw [euclidNorm_sq_eq_dotProduct]
  change euclidDot (basisVector μ + basisVector lam) (basisVector μ + basisVector lam) = 2
  rw [euclidDot_diagonal]; simp [basisVector, Pi.single_apply, hne, hne.symm]; norm_num
theorem reflect_diagonal_add {μ lam : Direction} (hne : μ ≠ lam) (c : ℝ) (x : Point) :
    (NormalHyperplane.diagonal μ lam hne c).reflect x μ + (NormalHyperplane.diagonal μ lam hne c).reflect x lam =
      2 * c - (x μ + x lam) := by
  have h₁ : (NormalHyperplane.diagonal μ lam hne c).normal = basisVector μ + basisVector lam := rfl
  have h₂ : (NormalHyperplane.diagonal μ lam hne c).level = c := rfl
  simp only [NormalHyperplane.reflect, h₁, h₂, euclidNorm_diagonal_sq hne, euclidDot_diagonal]
  simp [basisVector, Pi.single_apply, hne, hne.symm]; ring
theorem coe_zpow_eq_zpowOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : unitary (H →L[ℂ] H)) (hu : IsUnitaryMap ((u : H →L[ℂ] H) : H →ₗ[ℂ] H)) (y : ℤ) :
    ((u ^ y : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = zpowOp (u : H →L[ℂ] H) y := by
  cases y with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpowOp_natCast, zpow_natCast]; rfl
  | negSucc n =>
    have hinv := left_inv_eq_right_inv (isTwoSidedInverse_opInv hu).2 (Unitary.coe_mul_star_self u)
    rw [zpowOp_of_neg _ (Int.negSucc_lt_zero n), zpow_negSucc, ← inv_pow, hinv]; rfl
private theorem map_mixed_powers {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] [CompactSpace X] (Φ : C(X, ℂ) →⋆ₐ[ℂ] BddOp H) {t u : C(X, ℂ)} {T V : BddOp H} {n : ℕ}
    (ht : Φ t = T ^ n) (hu : Φ u = V ^ n) (hV : IsUnitaryMap (V : H →ₗ[ℂ] H)) (m k l : ℕ) :
    Φ (t^m * (u^k * star (u^l))) = T^(n*m) * zpowOp V ((n : ℤ) * (k - (l : ℤ))) := by
  let w : unitary (BddOp H) := ⟨V, mem_unitary_of_isUnitaryMap hV⟩
  have he : (n : ℤ) * (k - (l : ℤ)) = ((n * k : ℕ) : ℤ) - ((n * l : ℕ) : ℤ) := by simp [mul_sub]
  rw [map_mul, map_mul, map_pow, map_pow, map_star, map_pow, ht, hu, pow_mul T,
    ← coe_zpow_eq_zpowOp w hV, he, zpow_sub, zpow_natCast, zpow_natCast, pow_mul w n k, pow_mul w n l]
  rfl
theorem coe_nsmul_axisStep_apply (a : Spacing) (n : ℕ) (μ κ : Direction) :
    ((n • axisStep (a : ℝ) μ : LatticePoint (a : ℝ)) : Point) κ =
      (n : ℝ) * (Pi.single μ (a : ℝ) : Point) κ := by simp [axisStep]
theorem nsmul_steps_eq (a : Spacing) (μ lam : Direction) (D k l : ℕ) : (k • DiagonalMirror.normalStep a μ lam +
        (l : ℤ) • DiagonalMirror.tangentStep a μ lam) + D • axisStep (a : ℝ) μ =
      (D + k + l) • axisStep (a : ℝ) μ + ((k : ℤ) - (l : ℤ)) • axisStep (a : ℝ) lam := by
  apply Subtype.ext
  simp only [DiagonalMirror.normalStep, DiagonalMirror.tangentStep, AddSubgroup.coe_add, AddSubgroup.coe_sub,
    AddSubgroupClass.coe_nsmul, AddSubgroupClass.coe_zsmul, smul_add, smul_sub,
    SiteFrame.smul_basisVector_eq_axisStep, add_smul, sub_smul, natCast_zsmul]
  abel
private theorem cone_difference {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T V : H →L[ℂ] H) (hV : IsUnitaryMap (V : H →ₗ[ℂ] H)) (n : ℕ) : (1-T^n)^2 - T^n * (2-(V^n + star (V^n))) = T^0 *
    zpowOp V 0 - (4:ℂ) • (T^n * zpowOp V 0) + T^(2*n) * zpowOp V 0 + T^n * zpowOp V n + T^n * zpowOp V (-(n:ℤ)) := by
  let u : unitary (H →L[ℂ] H) := ⟨V, mem_unitary_of_isUnitaryMap hV⟩
  have he : zpowOp V (-(n:ℤ)) = star (V^n) := by rw [← coe_zpow_eq_zpowOp u hV, zpow_neg, zpow_natCast]; rfl
  rw [he, zpowOp_natCast, zpowOp_zero, pow_zero, Nat.mul_comm 2 n, pow_mul]
  rw [show (4 : ℂ) = 2+2 by norm_num, add_smul, two_smul]
  noncomm_ring


/-- For each local class choose a diagonal mirror far enough from its support.
The two operators in that picture give polynomial bounds for the same moments. -/
private theorem diagonal_estimates (h_rec : MirrorReconstruction) (h_diag : DiagonalPictureExpansion.Statement)
    (h_action : InfiniteLattice.SymmetryActionOnObservables) (a : Spacing) {μ lam : Direction} (hne : μ ≠ lam)
    (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν] (hcond : PairConditions hne ν)
    (hsite : SiteFrame.TransferMatrixElements a μ ν)
    (n : ℕ) (hn : 1 ≤ n) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (Φ : C(X, ℂ) →⋆ₐ[ℂ] BddOp (SiteFrame.SiteHilbertSpace a μ ν)) (t u : C(X,ℂ))
    (ht : Φ t = SiteFrame.transferOperator a μ ν ^ n) (hu : Φ u = SiteFrame.transverseShift a μ ν ⟨lam,hne.symm⟩ ^ n)
    (hr : ∀ x, ↑(t x).re = t x) (F : SiteFrame.upperSpace a μ) : Estimates Φ t u (SiteFrame.siteClass a μ ν F) := by
  have action := h_action a
  have hFmem : F.1 ∈ localRegionObservables (a : ℝ) (SiteFrame.vertexPlane μ).upperHalfSpace := F.2
  obtain ⟨Qb, hQb, hF⟩ := Set.mem_iUnion₂.mp hFmem
  have hQb' : Bornology.IsBounded Qb := hQb
  obtain ⟨R, hR⟩ := exists_cube_radius a Qb hQb'
  set QA : Set Point := (SiteFrame.vertexPlane μ).upperHalfSpace ∩ Qb with hQA
  have hFloc : F.1 ∈ localRegionObservables (a : ℝ) QA :=
    Set.mem_iUnion₂.mpr ⟨QA, hQb'.subset inter_subset_right, by rwa [inter_self]⟩
  have hxμ : ∀ x ∈ QA, 0 ≤ x μ := fun x hx => by
    have h₁ : 0 ≤ euclidDot (basisVector μ) x := hx.1; simpa [euclidDot, basisVector, Pi.single_apply] using h₁
  have hxl : ∀ x ∈ QA, |x lam| ≤ (R : ℝ) * (a : ℝ) := fun x hx => hR x hx.2 lam
  set c : ℝ := ((R : ℤ) : ℝ) * (a : ℝ) with hcdef
  have hcR : c = (R : ℝ) * (a : ℝ) := by rw [hcdef]; push_cast; rfl
  have hc : ∃ q : ℤ, c = (q : ℝ) * (a : ℝ) := ⟨R, rfl⟩
  have hS := DiagonalMirror.diagonal_isLatticeMirror a hne hc
  have hS' := DiagonalMirror.shifted_isLatticeMirror a hne hc
  have hrp : NormalHyperplane.IsReflectionPositiveAcrossMirror hS ν := hcond.2.2 (R : ℤ)
  have hrp' : NormalHyperplane.IsReflectionPositiveAcrossMirror hS' ν :=
    LinkFrame.isReflectionPositiveAcrossMirror_congr a ν
      (congrArg (NormalHyperplane.diagonal μ lam hne) (by rw [hcdef]; push_cast; ring)) _ _
      (hcond.2.2 ((R : ℤ) + 1))
  have hcond' := h_diag a μ lam hne c hc
  set hst : LatticePoint (a : ℝ) := DiagonalMirror.normalStep a μ lam with hhst
  set wst : LatticePoint (a : ℝ) := DiagonalMirror.tangentStep a μ lam with hwst
  obtain ⟨hsym, hge, hle, hunit, hcomm, hpair, -, hM⟩ := h_rec a _ _ hS hS' hst
    (fun _ : Unit => wst) ν hcond'.isMidPlane hcond'.euclidDot_step (hcond.1 hst) (fun _ => hcond.1 wst) hrp hrp'
  set D : ℕ := n * (2 * R + 1) with hD
  have hD' : 2 * (R : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (2 * R + 1) hn
  set r₀ : LatticeSymmetry (a : ℝ) := shift (D • axisStep (a : ℝ) μ) with hr₀
  set θl : LatticeSymmetry (a : ℝ) := SiteFrame.siteReflection a μ with hθl
  set θd : LatticeSymmetry (a : ℝ) := NormalHyperplane.reflectSymmetry hS with hθd
  set F₀ : GaugeField (a : ℝ) → ℂ := r₀.actOn F.1 with hF₀def
  set G : GaugeField (a : ℝ) → ℂ := θl.actOn F.1 with hGdef
  set B : GaugeField (a : ℝ) → ℂ := θd.actOn G with hBdef
  have hsideF₀ : r₀.setImage QA ⊆ (NormalHyperplane.diagonal μ lam hne c).upperHalfSpace := by
    rintro _ ⟨x, hx, rfl⟩; rw [DiagonalMirror.upperHalfSpace_diagonal]
    have h₁ := hxμ x hx
    change c ≤ (x + ((D • axisStep (a : ℝ) μ : LatticePoint (a : ℝ)) : Point)) μ +
      (x + ((D • axisStep (a : ℝ) μ : LatticePoint (a : ℝ)) : Point)) lam
    simp only [Pi.add_apply, coe_nsmul_axisStep_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, mul_zero, add_zero]
    rw [hcR]; linarith only [h₁, (abs_le.mp (hxl x hx)).1, a.2, mul_le_mul_of_nonneg_right hD' a.2.le]
  have hsideB : θd.setImage (θl.setImage QA) ⊆ (NormalHyperplane.diagonal μ lam hne c).upperHalfSpace := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [DiagonalMirror.upperHalfSpace_diagonal]
    have h₁ := hxμ x hx
    have hθ : θl.toFun x = SiteFrame.siteReflectionMap μ x := congrFun (SiteFrame.siteReflection_toFun a μ) x
    change c ≤ (NormalHyperplane.diagonal μ lam hne c).reflect (θl.toFun x) μ +
      (NormalHyperplane.diagonal μ lam hne c).reflect (θl.toFun x) lam
    rw [reflect_diagonal_add hne, hθ]
    simp only [SiteFrame.siteReflectionMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVector,
      Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
    rw [hcR]; linarith only [h₁, (abs_le.mp (hxl x hx)).2]
  have hF₀ := action.mono hsideF₀ (action.transport r₀ hFloc)
  have hB : B ∈ localRegionObservables (a : ℝ)
      (NormalHyperplane.diagonal μ lam hne c).upperHalfSpace := by
    exact action.mono hsideB (action.transport θd (action.transport θl hFloc))
  have hBB : θd.actOn B = G := by
    have hinvol := (MirrorReflections.mirrorReflections (NormalHyperplane.diagonal μ lam hne c)).involutive
    exact InfiniteLattice.SymmetryAction.actOn_actOn (r := θd) (t := θd) hinvol G

  let d : {l : Direction // l ≠ μ} := ⟨lam,hne.symm⟩

  let T := NormalHyperplane.stepOperator hS ν hst
  let U := NormalHyperplane.vectorUnitary hS ν wst
  have h0 := le_of_opLE hge
  refine estimates Φ t u _ (2 * R + 1) (NormalHyperplane.mirrorClass hS ν ⟨B,hB⟩)
    (NormalHyperplane.mirrorClass hS ν ⟨F₀,hF₀⟩) (T^n) (U^n) (CStarAlgebra.pow_nonneg T n h0)
    ((CStarAlgebra.pow_antitone (le_of_opLE hle) h0 (Nat.zero_le n)).trans_eq (pow_zero _))
    (pow_mem (mem_unitary_of_isUnitaryMap (hunit ())) _) hr (@fun k l => ?_)
  rw [map_mixed_powers Φ ht hu (hsite.2.2.2.1 d), hsite.2.2.2.2.2.2.2 F F d, ← pow_mul T n k, ← pow_mul U n l,
    ← zpowOp_natCast U (n*l), hM ⟨B,hB⟩ ⟨F₀,hF₀⟩ ()]
  have hsum := InfiniteLattice.shift_actOn_add ((n*k) • hst + ((n*l : ℕ) : ℤ) • wst) (D • axisStep (a : ℝ) μ) F.1
  rw [nsmul_steps_eq a μ lam] at hsum
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [hF₀def, hr₀, Nat.mul_add, mul_sub, Int.natCast_mul, hD] at hsum ⊢; rw [hBB]
  congr 1; exact congrFun hsum U

end Lattice
open SiteFrame in
theorem coarseStepFivePointBound_holds (hMat : CoordinatePictureOperators) (h_rec : MirrorReconstruction)
    (h_diag : DiagonalPictureExpansion.Statement) (h_action : InfiniteLattice.SymmetryActionOnObservables)
    (h_two : DiscTwoConstants.DiscTwoConstantsStatement) : CoarseStepFivePointBound := by
  intro a μ lam hne ν _ cond; have hM := hMat a μ ν ⟨cond.1, cond.2.1⟩

  let d : {l : Direction // l ≠ μ} := ⟨lam,hne.symm⟩
  let T := transferOperator a μ ν; let V := transverseShift a μ ν d
  have h0 : 0 ≤ T := le_of_opLE hM.2.1; have hV := hM.2.2.2.1 d
  have hcone (n : ℕ) (hn : 1 ≤ n) : ConeInequalityAtMultiple a μ d ν n := by
    let A : Bool → BddOp (SiteHilbertSpace a μ ν) := fun b => if b then V^n else T^n
    have ht : 0 ≤ T^n := CStarAlgebra.pow_nonneg T n h0
    have hu : V^n ∈ unitary (BddOp (SiteHilbertSpace a μ ν)) := pow_mem (mem_unitary_of_isUnitaryMap hV) _
    have hc := (hM.2.2.2.2.1 d).pow_pow n n
    obtain ⟨X,τ,κ,hX,Φ,f,hΦ,_,hs⟩ := DirectSpectrum.calculus A (by
      rintro (_|_)
      · exact (IsSelfAdjoint.of_nonneg ht).isStarNormal
      · exact isStarNormal_of_mem_unitary hu) (by
      rintro (_|_) (_|_)
      · exact Commute.refl _
      · exact hc
      · exact hc.symm
      · exact Commute.refl _)
    have ha : Φ (f false) = T^n := hΦ false; have hb : Φ (f true) = V^n := hΦ true
    have ht1 : T^n ≤ 1 := (CStarAlgebra.pow_antitone (le_of_opLE hM.2.2.1) h0 (Nat.zero_le n)).trans_eq (pow_zero _)
    have h := cone Φ (f false) (f true) h_two hM.2.2.2.2.2.2.1 (ha.symm ▸ ht) (ha.symm ▸ ht1) (hb.symm ▸ hu) hs
      (diagonal_estimates h_rec h_diag h_action a hne ν cond hM n hn Φ _ _ ha hb)
    rwa [ha,hb] at h
  refine ⟨hcone,fun F n hn => ?_⟩
  have h := hcone n hn; unfold ConeInequalityAtMultiple at h
  rw [← sub_nonneg, cone_difference T V hV n] at h
  have hf := ((ContinuousLinearMap.nonneg_iff_isPositive).mp h).inner_nonneg_right (siteClass a μ ν F)
  have hread (k : ℕ) (m : ℤ) : inner ℂ (siteClass a μ ν F)
    ((T ^ k * zpowOp V m) (siteClass a μ ν F)) = reflectedCorrelation a μ ν F.1
    (k • InfiniteLattice.axisStep (a : ℝ) μ + m • InfiniteLattice.axisStep (a : ℝ) lam) := hM.2.2.2.2.2.2.2 F F d k m
  simp only [add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right, inner_smul_right,
    hread, zero_smul, add_zero, neg_smul, natCast_zsmul, ← sub_eq_add_neg] at hf
  simpa only [FivePointBound,Nat.mul_comm 2 n] using hf
end YangMills.Construction.LatticeConventions.CoarseStepFivePoint

namespace YangMills.Construction.LatticeConventions.DiagonalPictureExpansion
open MirrorExpansions NormalHyperplane
theorem basisVector_apply_self (μ : Direction) : basisVector μ μ = 1 := by simp [basisVector]
theorem basisVector_apply_of_ne {μ ν : Direction} (h : μ ≠ ν) : basisVector ν μ = 0 := by simp [basisVector, h]
theorem euclidDot_smul_basis_sub {μ ν : Direction} (hne : μ ≠ ν) (t : ℝ) :
    euclidDot (basisVector μ + basisVector ν) (t • (basisVector μ - basisVector ν)) = 0 := by
  rw [CoarseStepFivePoint.euclidDot_diagonal]
  simp only [Pi.smul_apply, Pi.sub_apply, basisVector_apply_self, basisVector_apply_of_ne hne,
    basisVector_apply_of_ne hne.symm, smul_eq_mul]
  ring
theorem isOutwardNormalStep_smul_normal (Q : NormalHyperplane) {a : ℝ} (ha : 0 < a) :
    Q.IsOutwardNormalStep a (a • Q.normal) := by
  constructor
  · have hb (μ) : a • basisVector μ ∈ InfiniteLattice.latticeSubgroup a := by
      rw [SiteFrame.smul_basisVector_eq_axisStep]; exact (InfiniteLattice.axisStep a μ).2
    rcases Q.normal_valid with ⟨μ, h⟩ | ⟨μ, κ, -, h | h⟩
    · rw [h]; exact hb μ
    · rw [h, smul_add]; exact add_mem (hb μ) (hb κ)
    · rw [h, smul_sub]; exact sub_mem (hb μ) (hb κ)
  refine ⟨by rw [map_smul, (MirrorReflections.mirrorReflections Q).neg_normal, smul_neg], ?_⟩
  rw [TranslationReflectionProof.euclidDot_smul]
  exact mul_pos ha (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (Q.normal i))
    (ObservableRules.euclidDot_normal_self_ne_zero Q).symm)
theorem holds : DiagonalPictureExpansion.Statement := fun t μ ν hne c hc => by
  refine ⟨⟨DiagonalMirror.diagonal_isLatticeMirror t hne hc, isOutwardNormalStep_smul_normal (diagonal μ ν hne c) t.2,
    ?_⟩, DiagonalMirror.shifted_isLatticeMirror t hne hc, fun _ => euclidDot_smul_basis_sub hne _⟩
  have hd := CoarseStepFivePoint.euclidNorm_diagonal_sq hne; rw [euclidNorm_sq_eq_dotProduct] at hd
  change euclidDot _ _ = 2 at hd
  simp only [diagonalPicture, diagonal, midPlane, NormalHyperplane.mk.injEq, true_and]
  rw [TranslationReflectionProof.euclidDot_smul, hd]; ring
end YangMills.Construction.LatticeConventions.DiagonalPictureExpansion

namespace YangMills.Construction.LatticeConventions.MirrorExpansionsProof
open MirrorExpansions NormalHyperplane
open DiagonalPictureExpansion TranslationReflectionProof
theorem statement_holds : MirrorExpansions.Statement := fun a μ => by
  refine ⟨⟨SiteFrame.vertexPlane_isLatticeMirror a μ, isOutwardNormalStep_smul_normal (axial μ 0) a.2, ?_⟩, ?_, ?_⟩
  · simp only [sitePicture, axial, midPlane, NormalHyperplane.mk.injEq, true_and]
    rw [euclidDot_smul, euclidDot_basisVector_left, basisVector_apply_self]; ring
  · simpa [sitePicture] using NormalHyperplane.axial_isLatticeMirror (a := (a : ℝ)) μ 1
  · intro l
    simp only [sitePicture, axial, euclidDot_basisVector_left, Pi.smul_apply,
      basisVector_apply_of_ne l.2.symm, smul_zero]
end YangMills.Construction.LatticeConventions.MirrorExpansionsProof

namespace YangMills.Construction.LatticeConventions.ReflectionPositivityGivesReflectionInvariance
theorem holds (h : ReflectionPositivityWithTranslation) : Statement := fun a Q hQ => by
  obtain ⟨hmem, hs, hpos⟩ := DiagonalPictureExpansion.isOutwardNormalStep_smul_normal Q a.2
  have hne : (a : ℝ) • Q.normal ≠ 0 := fun hz => by rw [hz] at hpos; simp [euclidDot] at hpos
  exact @fun ν _ hinv hrp => (h a Q hQ ν hrp).2 ⟨(a : ℝ) • Q.normal, hmem⟩
    (fun e => hne (congrArg Subtype.val e)) hs (hinv _)
end YangMills.Construction.LatticeConventions.ReflectionPositivityGivesReflectionInvariance
