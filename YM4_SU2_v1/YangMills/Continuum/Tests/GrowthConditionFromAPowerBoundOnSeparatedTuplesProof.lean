import YangMills.Continuum.Tests.SeparatedGrowthConditions
import YangMills.Continuum.Tests.FirstFactsOnTheTestSpacesProof
open scoped ENNReal ContDiff
noncomputable section
namespace YangMills.Construction.SeparatedPowerBound
/-- The grid asks for an even decay power, so square the weight before
comparing with the Schwartz seminorm. -/
theorem decaySeminorm_le_weightedSeminorm {n q p : ℕ} (hp : max (4*n+2) q ≤ p) (φ : TestSpaces.PointTuple n → ℂ) :
    ConfigSpace.decaySeminorm (4*n+2) q φ ≤ ENNReal.ofReal (2 * 4 ^ n) * TestSpaces.weightedSeminorm p φ := by
  refine iSup_le fun α => iSup_le fun hα => iSup_le fun x => ?_
  have hq : TestSpaces.idxOrder α ≤ p := hα.trans (le_trans (le_max_right _ _) hp)
  refine le_trans ?_ (mul_le_mul' le_rfl (TestSpaces.Elementary.weightedTerm_le_seminorm p φ x α hq))
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  let r := ConfigSpace.euclidNorm x; rw [show 4*n+2 = 2*(2*n+1) by omega, pow_mul]
  calc
    _ ≤ (2 * (1 + r ^ 2)) ^ (2*n+1) :=
      pow_le_pow_left₀ (sq_nonneg _) (show (1 + r)^2 ≤ _ by nlinarith [sq_nonneg (1-r)]) _
    _ = (2 * 4 ^ n) * (1 + r ^ 2) ^ (2*n+1) := by rw [mul_pow, pow_succ' (2:ℝ), pow_mul]; norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast (1 + r ^ 2)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (sq_nonneg r)) ?_) (by positivity)
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]; exact_mod_cast (show (2*n+1)*2 ≤ p by omega)
theorem decaySeminorm_lt_top {n : ℕ} {φ : ConfigSpace.Config n → ℂ}
    (hφ : φ ∈ TestSpaces.schwartzSet n) (q : ℕ) : ConfigSpace.decaySeminorm (4*n+2) q φ < ⊤ :=
  (decaySeminorm_le_weightedSeminorm le_rfl φ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.2 _ (by omega)))

def liftForm {n : ℕ} (Φ : TestSpaces.SepTupleOfCard n → ℝ) (φ : SmoothSepR4.smoothSepR4 n) : ℝ := Φ ⟨φ.1, φ.2.1⟩
/-- Restrict the separated form along a family of linear maps whose
outputs have pairwise disjoint supports. -/
def pullbackForm {n : ℕ} {E : Fin n → Type} [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    {Φ : TestSpaces.SepTupleOfCard n → ℝ} (hm : TestSpaces.IsMultilinearOnSep Φ) (r : ∀ i, E i →ₗ[ℝ] ((Fin 4 → ℝ) → ℝ))
    (h : ∀ v : ∀ i, E i, (fun i => r i (v i)) ∈ TestSpaces.disjointSupportTuples Set.univ n) :
    MultilinearMap (RingHom.id ℝ) E ℂ where
  toFun v := (Φ ⟨_, h v⟩ : ℂ)
  map_update_add' := by
    intro inst m i x y; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have e := hm i 1 1 ⟨_, h (Function.update m i x)⟩ ⟨_, h (Function.update m i y)⟩
      ⟨_, h (Function.update m i (x + y))⟩ (fun j hj => by simp [hj])
      (by simp) (fun j hj => by simp [hj])
    rw [e]; simp
  map_update_smul' := by
    intro inst m i c x; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have e := hm i c 0 ⟨_, h (Function.update m i x)⟩ ⟨_, h (Function.update m i x)⟩
      ⟨_, h (Function.update m i (c • x))⟩ (fun _ _ => rfl) (by simp) (fun j hj => by simp [hj])
    rw [e]; simp [Complex.real_smul]

def LocalFormBound {n : ℕ} (c : ℝ) (a : ℕ) (G : ℝ) (Φ : TestSpaces.SepTupleOfCard n → ℝ) : Prop :=
  ∀ P : ConfigSpace.PointSystem n, P.IsSeparated →
    LocalKernel.LocalWitness (liftForm Φ) P (2^n * LocalKernel.cost c a G P)

open ExtensionConstants ConfigSpace in
def FlatExtensionClaim : Prop := ∀ (n : ℕ) (c : ℝ) (a : ℕ) (G : ℝ) (Φ : TestSpaces.SepTupleOfCard n → ℝ),
    2 ≤ n → 0 ≤ G → TestSpaces.IsMultilinearOnSep Φ → LocalFormBound c a G Φ → ∃ S : TestSpaces.flatSchwartzSet n → ℂ,
        (TestSpaces.IsCLinearOnFlat S ∧ ∀ φ : SmoothSepR4.smoothSepR4 n,
          S ⟨_, (TestSpaces.Elementary.subtupleTensorFacts n Set.univ isOpen_univ _ φ.2.1 φ.2.2).1⟩ = (liftForm Φ φ : ℂ)) ∧
        ∀ ψ : TestSpaces.flatSchwartzSet n, ENNReal.ofReal ‖S ψ‖ ≤
          ENNReal.ofReal (extConst n a * max 1 c ^ n * G) * decaySeminorm (4 * n + 2) (max (12*n) (5*n+a+1)) ψ.1

theorem sharpNormR4_nonneg (M : ℝ) (f : (Fin 4 → ℝ) → ℝ) : 0 ≤ TestFunctions.sharpNormR4 M f :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _)
section
open LocalKernel ConfigSpace C1Banach TestFunctions
section
variable {n : ℕ} (P : PointSystem n)
def realize (i : Fin n) (u : Test) (x : V) : ℝ := (sectionOf u).1 (P.scale⁻¹ • (x-P.base i))

lemma realize_support (i : Fin n) (u : Test) : tsupport (realize P i u) ⊆ P.outerBox i := fun {x} hx => by
  have hu := (sectionOf u).2.2 (tsupport_comp_subset_preimage _ (show Continuous fun z : V => P.scale⁻¹ • (z-P.base i)
      by fun_prop) hx)
  refine (ShellPieces.mem_closedBox_iff _ _ _).mpr fun j => ?_
  have hs := P.scale_pos; have h := abs_le.mpr (hu j (Set.mem_univ _))
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)] at h
  rw [inv_mul_eq_div,div_le_iff₀ hs] at h; linarith

lemma realize_separated (w : Fin n → Test) : P.boxGap ≤ SmoothSepR4.sepDist (fun i => realize P i (w i)) := by
  refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
  exact (show P.boxGap ≤ setDistR4 (P.outerBox i) (P.outerBox j) from
    iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij))).trans
    (BoxGeometry.setDistR4_anti (realize_support P i _) (realize_support P j _))

def realized (hP : P.IsSeparated) (w : Fin n → Test) : TestSpaces.SepTupleOfCard n := by
  refine ⟨fun i => realize P i (w i),fun i => ?_,fun i j hij => ?_⟩
  · refine ⟨(contDiff_of_mem (sectionOf (w i))).comp
      (show ContDiff ℝ 1 (fun z : V => P.scale⁻¹ • (z-P.base i)) by fun_prop), ?_,Set.subset_univ _⟩
    exact (BoxGeometry.isCompact_closedBox _ _).of_isClosed_subset (isClosed_tsupport _) (realize_support P i _)
  · refine Set.disjoint_left.mpr fun x hi hj => ?_
    have hz := (realize_separated P w).trans ((iInf_le _ i).trans ((iInf_le _ j).trans
      ((iInf_le _ hij).trans ((iInf₂_le _ hi).trans (iInf₂_le _ hj)))))
    exact (not_le_of_gt hP) (by simpa [TorusMetric.euclidNormVec] using hz)

lemma realize_norm {M : ℝ} (hM : 1 ≤ M) (i : Fin n) (u : Test) :
    sharpNormR4 M (realize P i u) ≤ 80 * M * P.scale⁻¹ * ‖u‖ := by
  have hs := P.scale_pos
  have hinv : 1 ≤ P.scale⁻¹ := (one_le_inv₀ hs).mpr (by linarith [P.scale_le_half])
  have hu : 0 ≤ ‖u‖ := c1_norm_nonneg (sectionOf u); apply max_le
  · refine (C1Banach.uniformNorm_le (g := realize P i u) (fun x => abs_apply_le_norm (sectionOf u) _)).trans ?_
    exact le_mul_of_one_le_left hu (one_le_mul_of_one_le_of_one_le (by linarith) hinv)
  have hl : lipConstR4 (realize P i u) ≤ 2 * ‖u‖ * P.scale⁻¹ := by
    apply TestFunctions.Seminorm.bestLip_le (by positivity); intro x y
    refine (norm_sub_le_two_mul_dist (sectionOf u) (P.scale⁻¹ • (x-P.base i)) (P.scale⁻¹ • (y-P.base i))).trans_eq ?_
    rw [euclidDistR4,← smul_sub,sub_sub_sub_cancel_right, mul_assoc (2*‖u‖) P.scale⁻¹]; congr 1
    simp only [euclidDistR4, TorusMetric.euclidNormVec, Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hs).le]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 40*M)).trans_eq (by ring)

def realizedForm (hP : P.IsSeparated) {Φ : TestSpaces.SepTupleOfCard n → ℝ}
    (hm : TestSpaces.IsMultilinearOnSep Φ) : Form n := pullbackForm (E := fun _ => Test) hm (fun i =>
    { toFun := realize P i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun w => (realized P hP w).2)
end
theorem liftForm_bounded {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 2 ≤ n) {a : ℕ} {G : ℝ} (hG : 0 ≤ G)
    {Φ : TestSpaces.SepTupleOfCard n → ℝ} (hm : TestSpaces.IsMultilinearOnSep Φ)
    (hb : ∀ d : ℝ, 0 < d → ∀ X : TestSpaces.SepTupleOfCard n, SeparatedBound.SupportedSeparated 1 d X →
      |Φ X| ≤ G * max 1 (d ^ (-(a : ℤ))) * SeparatedBound.sharpNormProd M X) :
    LocalFormBound (40 * M) a G Φ := by
  refine @fun P hP => ⟨realizedForm P hP hm, fun w => ?_, @fun g w he => ?_⟩
  · have hd := BoxGeometry.boxGap_ne_top P hn; have ht := ENNReal.toReal_pos (ne_of_gt hP) hd
    have hsup : SeparatedBound.SupportedSeparated 1 P.boxGap.toReal (realized P hP w) := by
      refine ⟨fun i => ⟨P.base i,(realize_support P i _).trans (BoxGeometry.outerBox_subset_closedBallR4 P i)⟩, ?_⟩
      simpa only [ENNReal.ofReal_toReal hd] using! realize_separated P w
    change ‖(Φ (realized P hP w) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]; refine (hb _ ht _ hsup).trans ?_
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => sharpNormR4_nonneg M (realize P i (w i)))
      (fun i _ => realize_norm P hM i (w i))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hprod
    refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ G * max 1 (P.boxGap.toReal ^ (-(a:ℤ))))).trans_eq ?_
    rw [cost,max_eq_right (show 1 ≤ 40*M from by linarith),zpow_neg P.scale,zpow_natCast,
      ← inv_pow,show (80:ℝ) = 2*40 by norm_num]
    simp only [mul_pow]; ring
  · change (Φ (realized P hP w) : ℂ) = _; unfold liftForm; apply congrArg Complex.ofReal
    apply congrArg Φ; refine Subtype.ext (funext fun i => funext fun x => ?_)
    have hh := he i (P.scale⁻¹ • (x-P.base i))
    rwa [smul_inv_smul₀ P.scale_pos.ne', show P.base i + (x-P.base i) = x by abel] at hh
end

open MeasureTheory in
theorem growthFromPowerSepBound (hE : FlatExtensionClaim) (hI : TestSpaces.TestSpaceFacts.SingleIntegralBound) :
    GrowthFromPowerSepBound := fun M a C k cBar c σ hM hC hk hcb hfun hsingle hmom => by
  have hI' := hI (max 12 (6 + a)) (by omega)
  have hbar := (abs_nonneg _).trans hcb
  have hB := ExtensionConstants.extBase_pos
  have hL : 0 ≤ powerBase M a C := by unfold powerBase; positivity
  have hG (n : ℕ) : 0 ≤ C ^ n * (n.factorial : ℝ) ^ k := by positivity
  have hBm (n : ℕ) (hn : 2 ≤ n) : LocalFormBound (40 * M) (a * n) (C ^ n * (n.factorial : ℝ) ^ k)
    (fun X : TestSpaces.SepTupleOfCard n => σ ⟨n, X⟩) := by
    refine liftForm_bounded hM hn (hG n) (hfun.2 n (by omega)) fun d hd X hX => ?_
    refine (hmom n hn d hd X hX).trans (le_of_eq ?_)
    rw [mul_pow C, max_pow_of_nonneg zero_le_one (by positivity : 0 ≤ d ^ (-(a : ℤ))), one_pow]
    simp only [zpow_neg, zpow_natCast, pow_mul, ← inv_pow]; ring
  have hextm := fun (n : ℕ) (hn : 2 ≤ n) => hE n (40 * M) (a * n) _ _ hn (hG n) (hfun.2 n (by omega)) (hBm n hn)
  let T : (n : ℕ) → TestSpaces.flatSchwartzSet n → ℂ := fun n φ =>
    if h : 2 ≤ n then (hextm n h).choose φ
    else if n = 0 then φ.1 (fun _ => 0)
    else (c : ℂ) * ∫ u : Fin 4 → ℝ, φ.1 (fun _ => u)
  let D := TestSpaces.onePointConst (max 12 (6 + a)) (powerBase M a C) cBar
  have hLD : powerBase M a C ≤ D := le_add_of_nonneg_right (mul_nonneg hbar ENNReal.toReal_nonneg)
  have hD := hL.trans hLD
  have hbd (n) (hn : 1 ≤ n) (φ : TestSpaces.flatSchwartzSet n) : ENNReal.ofReal ‖T n φ‖ ≤ ENNReal.ofReal (8 * D ^ n *
          (n.factorial : ℝ) ^ k) * TestSpaces.weightedSeminorm ((max 12 (6 + a)) * n) φ.1 := by
    by_cases h2 : 2 ≤ n
    · simp only [T, dite_eq_left h2]
      trans ENNReal.ofReal (8 * powerBase M a C ^ n *
        (n.factorial : ℝ) ^ k) * TestSpaces.weightedSeminorm ((max 12 (6 + a)) * n) φ.1
      · have hw : max 1 (40 * M) = 40 * M := max_eq_right (by linarith)
        have hkq : max (4 * n + 2) (max (12*n) (5*n+a*n+1)) ≤ (max 12 (6 + a)) * n := by
          have h₁ := Nat.mul_le_mul_right n (le_max_left 12 (6+a))
          have h₂ := Nat.mul_le_mul_right n (le_max_right 12 (6+a)); rw [add_mul] at h₂; omega
        have h := (hextm n h2).choose_spec.2 φ
        refine h.trans ((mul_le_mul' le_rfl (decaySeminorm_le_weightedSeminorm hkq φ.1)).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hw, ExtensionConstants.extConst, powerBase, pow_mul (2:ℝ) a,
          show (160:ℝ) * M = 40 * M * 4 by ring]
        simp only [mul_pow]; exact le_of_eq (by ring)
      · gcongr
    · obtain rfl : n = 1 := by omega
      simp only [T, show ¬2 ≤ 1 by decide, ↓reduceDIte, Nat.one_ne_zero,
        ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one]
      rw [← ENNReal.ofReal_toReal (φ.2.1.2 (max 12 (6 + a)) (by omega)).ne,
        ← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul hcb (hI' φ).2 (norm_nonneg _) hbar).trans ?_; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hL).trans (le_mul_of_one_le_left hD (by linarith)))
        ENNReal.toReal_nonneg
  refine ⟨by omega, by positivity, hD, hk, T, ⟨fun n hn => ⟨?_, ⟨(max 12 (6 + a)) * n, _, by
    exact Nat.mul_pos (by omega) hn, by positivity, hbd n hn⟩, ?_⟩,
      fun φ => by simp [T, Subsingleton.elim (fun _ : Fin 0 => (0 : Fin 4 → ℝ)) (fun i => i.elim0)]⟩,
    hbd⟩
  · intro a b φ ψ χ e; by_cases h2 : 2 ≤ n
    · simp only [T, dite_eq_left h2]; exact (hextm n h2).choose_spec.1.1 a b φ ψ χ e
    · obtain rfl : n = 1 := by omega
      simp only [T, show ¬2 ≤ 1 by decide, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte, e,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hI' φ).1.const_mul a) ((hI' ψ).1.const_mul b), integral_const_mul, integral_const_mul]
      ring
  · intro X hX h; by_cases h2 : 2 ≤ n
    · simp only [T, dite_eq_left h2]; exact (hextm n h2).choose_spec.1.2 ⟨X.1, X.2, hX⟩
    · obtain rfl : n = 1 := by omega
      simp [T, hsingle, TestSpaces.tensorProdComplex, TestSpaces.tensorProd, integral_complex_ofReal]
end YangMills.Construction.SeparatedPowerBound
end
