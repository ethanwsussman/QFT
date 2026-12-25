import Solution.Continuum.Tests.SeparatedGrowthConditions  import Solution.Continuum.Schwinger.SharpNormOnFunctionsOfClassC1  set_option autoImplicit false
section  open scoped ENNReal ContDiff  noncomputable section  namespace YangMills.Construction.SeparatedPowerBound
/-- The grid asks for an even decay power, so square the weight before comparing with the Schwartz seminorm. -/ theorem decaySeminorm_le_weightedSeminorm {n q p : ℕ} (hp : max (4*n+2) q ≤ p) (φ : TestSpaces.PointTuple n → ℂ) : ConfigSpace.decaySeminorm (4*n+2) q φ ≤ ENNReal.ofReal (2 * 4 ^ n) * TestSpaces.weightedSeminorm p φ := iSup_le fun α => iSup_le fun hα => iSup_le fun x => by
  have hq : TestSpaces.idxOrder α ≤ p := hα.trans (le_trans (le_max_right _ _) hp); refine le_trans ?_ (mul_le_mul' le_rfl (TestSpaces.Elementary.weightedTerm_le_seminorm p φ x α hq)); rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]; refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)); let r := ConfigSpace.euclidNorm x; rw [show 4*n+2 = 2*(2*n+1) by omega, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg (1+r)) (show (1+r)^2 ≤ 2*(1+r^2) by nlinarith [sq_nonneg (1-r)]) (2*n+1)).trans ?_
  rw [mul_pow,pow_succ' (2:ℝ),pow_mul,show (2:ℝ)^2 = 4 by norm_num,← Real.rpow_natCast (1+r^2)]; refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg r)) ?_) (by positivity); rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]; exact_mod_cast (show (2*n+1)*2 ≤ p by omega)
theorem decaySeminorm_lt_top {n : ℕ} {φ : ConfigSpace.Config n → ℂ} (hφ : φ ∈ TestSpaces.schwartzSet n) (q : ℕ) : ConfigSpace.decaySeminorm (4*n+2) q φ < ⊤ := (decaySeminorm_le_weightedSeminorm le_rfl φ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.2 _ (by omega)))
def liftForm {n : ℕ} (Φ : TestSpaces.SepTupleOfCard n → ℝ) (φ : SmoothSepR4.smoothSepR4 n) : ℝ := Φ ⟨φ.1, φ.2.1⟩
/-- Restrict the separated form along a family of linear maps whose outputs have pairwise disjoint supports. -/ def pullbackForm {n : ℕ} {E : Fin n → Type} [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)] {Φ : TestSpaces.SepTupleOfCard n → ℝ} (hm : TestSpaces.IsMultilinearOnSep Φ) (r : ∀ i, E i →ₗ[ℝ] ((Fin 4 → ℝ) → ℝ))
    (h : ∀ v : ∀ i, E i, (fun i => r i (v i)) ∈ TestSpaces.disjointSupportTuples Set.univ n) : MultilinearMap (RingHom.id ℝ) E ℂ where
  toFun v := (Φ ⟨_, h v⟩ : ℂ)
  map_update_add' := by
    intro inst m i x y; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    rw [(hm i 1 1 ⟨_, h (Function.update m i x)⟩ ⟨_, h (Function.update m i y)⟩ ⟨_, h (Function.update m i (x + y))⟩ (fun j hj => by simp [hj])
      (by simp) (fun j hj => by simp [hj]))]; simp
  map_update_smul' := by intro inst m i c x; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _; rw [(hm i c 0 ⟨_, h (Function.update m i x)⟩ ⟨_, h (Function.update m i x)⟩ ⟨_, h (Function.update m i (c • x))⟩ (fun _ _ => rfl) (by simp) (fun j hj => by simp [hj]))]; simp [Complex.real_smul]
def LocalFormBound {n : ℕ} (c : ℝ) (a : ℕ) (G : ℝ) (Φ : TestSpaces.SepTupleOfCard n → ℝ) : Prop := ∀ P : ConfigSpace.PointSystem n, P.IsSeparated → LocalKernel.LocalWitness (liftForm Φ) P (2^n * LocalKernel.cost c a G P)
open ExtensionConstants ConfigSpace in
def FlatExtensionClaim : Prop := ∀ (n : ℕ) (c : ℝ) (a : ℕ) (G : ℝ) (Φ : TestSpaces.SepTupleOfCard n → ℝ), 2 ≤ n → 0 ≤ G → TestSpaces.IsMultilinearOnSep Φ → LocalFormBound c a G Φ → ∃ S : TestSpaces.flatSchwartzSet n → ℂ, (TestSpaces.IsCLinearOnFlat S ∧ ∀ φ : SmoothSepR4.smoothSepR4 n, S ⟨_, (TestSpaces.Elementary.subtupleTensorFacts n Set.univ isOpen_univ _ φ.2.1 φ.2.2).1⟩ = (liftForm Φ φ : ℂ)) ∧ ∀ ψ : TestSpaces.flatSchwartzSet n, ENNReal.ofReal ‖S ψ‖ ≤ ENNReal.ofReal (extConst n a * max 1 c ^ n * G) * decaySeminorm (4 * n + 2) (max (12*n) (5*n+a+1)) ψ.1
theorem sharpNormR4_nonneg (M : ℝ) (f : (Fin 4 → ℝ) → ℝ) : 0 ≤ TestFunctions.sharpNormR4 M f := le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _)
section  open LocalKernel ConfigSpace C1Banach TestFunctions  section  variable {n : ℕ} (P : PointSystem n)
def realize (i : Fin n) (u : Test) (x : V) : ℝ := (sectionOf u).1 (P.scale⁻¹ • (x-P.base i))
lemma realize_support (i : Fin n) (u : Test) : tsupport (realize P i u) ⊆ P.outerBox i := fun {x} hx => by
  have hu := (sectionOf u).2.2 (tsupport_comp_subset_preimage _ (show Continuous fun z : V => P.scale⁻¹ • (z-P.base i)
      by fun_prop) hx)
  refine (ShellPieces.mem_closedBox_iff _ _ _).mpr fun j => ?_; have hs := P.scale_pos; have h := abs_le.mpr (hu j (Set.mem_univ _)); simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)] at h; rw [inv_mul_eq_div,div_le_iff₀ hs] at h; linarith
lemma realize_separated (w : Fin n → Test) : P.boxGap ≤ SmoothSepR4.sepDist (fun i => realize P i (w i)) := by
  exact le_iInf fun i => le_iInf fun j => le_iInf fun hij => (show P.boxGap ≤ setDistR4 (P.outerBox i) (P.outerBox j) from iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij))).trans
    (BoxGeometry.setDistR4_anti (realize_support P i _) (realize_support P j _))
def realized (hP : P.IsSeparated) (w : Fin n → Test) : TestSpaces.SepTupleOfCard n := by refine ⟨fun i => realize P i (w i),fun i => ?_,fun i j hij => ?_⟩; · { refine ⟨(contDiff_of_mem (sectionOf (w i))).comp (show ContDiff ℝ 1 (fun z : V => P.scale⁻¹ • (z-P.base i)) by fun_prop), ?_,Set.subset_univ _⟩; exact (BoxGeometry.isCompact_closedBox _ _).of_isClosed_subset (isClosed_tsupport _) (realize_support P i _) }; · { refine Set.disjoint_left.mpr fun x hi hj => ?_; have hz := (realize_separated P w).trans ((iInf_le _ i).trans ((iInf_le _ j).trans ((iInf_le _ hij).trans ((iInf₂_le _ hi).trans (iInf₂_le _ hj))))); exact (not_le_of_gt hP) (by simpa [TorusMetric.euclidNormVec] using hz) }
lemma realize_norm {M : ℝ} (hM : 1 ≤ M) (i : Fin n) (u : Test) : sharpNormR4 M (realize P i u) ≤ 80 * M * P.scale⁻¹ * ‖u‖ := by
  have hs := P.scale_pos; have hinv : 1 ≤ P.scale⁻¹ := (one_le_inv₀ hs).mpr (by linarith [P.scale_le_half]); have hu : 0 ≤ ‖u‖ := c1_norm_nonneg (sectionOf u); apply max_le
  · refine (C1Banach.uniformNorm_le (g := realize P i u) (fun x => abs_apply_le_norm (sectionOf u) _)).trans ?_; exact le_mul_of_one_le_left hu (one_le_mul_of_one_le_of_one_le (by linarith) hinv)
  suffices hl : lipConstR4 (realize P i u) ≤ 2 * ‖u‖ * P.scale⁻¹ from (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 40*M)).trans_eq (by ring)
  apply TestFunctions.Seminorm.bestLip_le (by positivity); intro x y; refine (norm_sub_le_two_mul_dist (sectionOf u) (P.scale⁻¹ • (x-P.base i)) (P.scale⁻¹ • (y-P.base i))).trans_eq ?_; rw [euclidDistR4,← smul_sub,sub_sub_sub_cancel_right, mul_assoc (2*‖u‖) P.scale⁻¹]; congr 1; simp only [euclidDistR4, TorusMetric.euclidNormVec, Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hs).le]
def realizedForm (hP : P.IsSeparated) {Φ : TestSpaces.SepTupleOfCard n → ℝ} (hm : TestSpaces.IsMultilinearOnSep Φ) : Form n := pullbackForm (E := fun _ => Test) hm (fun i => { toFun := realize P i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun w => (realized P hP w).2)
end
theorem liftForm_bounded {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 2 ≤ n) {a : ℕ} {G : ℝ} (hG : 0 ≤ G) {Φ : TestSpaces.SepTupleOfCard n → ℝ} (hm : TestSpaces.IsMultilinearOnSep Φ) (hb : ∀ d : ℝ, 0 < d → ∀ X : TestSpaces.SepTupleOfCard n, SeparatedBound.SupportedSeparated 1 d X → |Φ X| ≤ G * max 1 (d ^ (-(a : ℤ))) * SeparatedBound.sharpNormProd M X) : LocalFormBound (40 * M) a G Φ := by
  refine @fun P hP => ⟨realizedForm P hP hm, fun w => ?_, @fun g w he => ?_⟩
  · have hd := BoxGeometry.boxGap_ne_top P hn; have ht := ENNReal.toReal_pos (ne_of_gt hP) hd; have hsup : SeparatedBound.SupportedSeparated 1 P.boxGap.toReal (realized P hP w) := (by refine ⟨fun i => ⟨P.base i,(realize_support P i _).trans (BoxGeometry.outerBox_subset_closedBallR4 P i)⟩, ?_⟩; simpa only [ENNReal.ofReal_toReal hd] using! realize_separated P w); change ‖(Φ (realized P hP w) : ℂ)‖ ≤ _; rw [Complex.norm_real,Real.norm_eq_abs]; refine (hb _ ht _ hsup).trans ?_; have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => sharpNormR4_nonneg M (realize P i (w i))) (fun i _ => realize_norm P hM i (w i)); rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hprod; refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ G * max 1 (P.boxGap.toReal ^ (-(a:ℤ))))).trans_eq ?_
    rw [cost,max_eq_right (show 1 ≤ 40*M from by linarith),zpow_neg P.scale,zpow_natCast, ← inv_pow,show (80:ℝ) = 2*40 by norm_num]; simp only [mul_pow]; ring
  · change (Φ (realized P hP w) : ℂ) = _; unfold liftForm; apply congrArg Complex.ofReal; apply congrArg Φ; refine Subtype.ext (funext fun i => funext fun x => ?_); have hh := he i (P.scale⁻¹ • (x-P.base i)); rwa [smul_inv_smul₀ P.scale_pos.ne', show P.base i + (x-P.base i) = x by abel] at hh
end
open MeasureTheory in
theorem growthFromPowerSepBound (hE : FlatExtensionClaim) (hI : TestSpaces.TestSpaceFacts.SingleIntegralBound) : GrowthFromPowerSepBound := fun M a C k cBar c σ hM hC hk hcb hfun hsingle hmom => by
  have hI' := hI (max 12 (6 + a)) (by omega); have hbar := (abs_nonneg _).trans hcb; have hB := ExtensionConstants.extBase_pos; have hL : 0 ≤ powerBase M a C := (by unfold powerBase; positivity); have hG (n : ℕ) : 0 ≤ C ^ n * (n.factorial : ℝ) ^ k := by positivity
  have hBm (n : ℕ) (hn : 2 ≤ n) : LocalFormBound (40 * M) (a * n) (C ^ n * (n.factorial : ℝ) ^ k)
    (fun X : TestSpaces.SepTupleOfCard n => σ ⟨n, X⟩) := liftForm_bounded hM hn (hG n) (hfun.2 n (by omega)) fun d hd X hX => (hmom n hn d hd X hX).trans (le_of_eq (by
    rw [mul_pow C, max_pow_of_nonneg zero_le_one (by positivity : 0 ≤ d ^ (-(a : ℤ))), one_pow]; simp only [zpow_neg, zpow_natCast, pow_mul, ← inv_pow]; ring))
  have hextm := fun (n : ℕ) (hn : 2 ≤ n) => hE n (40 * M) (a * n) _ _ hn (hG n) (hfun.2 n (by omega)) (hBm n hn)
  let T : (n : ℕ) → TestSpaces.flatSchwartzSet n → ℂ := fun n φ => if h : 2 ≤ n then (hextm n h).choose φ
    else if n = 0 then φ.1 (fun _ => 0)
    else (c : ℂ) * ∫ u : Fin 4 → ℝ, φ.1 (fun _ => u)
  let D := TestSpaces.onePointConst (max 12 (6 + a)) (powerBase M a C) cBar; have hLD : powerBase M a C ≤ D := le_add_of_nonneg_right (mul_nonneg hbar ENNReal.toReal_nonneg); have hD := hL.trans hLD; have hbd (n) (hn : 1 ≤ n) (φ : TestSpaces.flatSchwartzSet n) : ENNReal.ofReal ‖T n φ‖ ≤ ENNReal.ofReal (8 * D ^ n * (n.factorial : ℝ) ^ k) * TestSpaces.weightedSeminorm ((max 12 (6 + a)) * n) φ.1 := by
    by_cases h2 : 2 ≤ n
    · simp only [T, dite_eq_left h2]; trans ENNReal.ofReal (8 * powerBase M a C ^ n * (n.factorial : ℝ) ^ k) * TestSpaces.weightedSeminorm ((max 12 (6 + a)) * n) φ.1
      · have hw : max 1 (40 * M) = 40 * M := max_eq_right (by linarith); have hkq : max (4 * n + 2) (max (12*n) (5*n+a*n+1)) ≤ (max 12 (6 + a)) * n := (by have h₁ := Nat.mul_le_mul_right n (le_max_left 12 (6+a)); have h₂ := Nat.mul_le_mul_right n (le_max_right 12 (6+a)); rw [add_mul] at h₂; omega); have h := (hextm n h2).choose_spec.2 φ; refine h.trans ((mul_le_mul' le_rfl (decaySeminorm_le_weightedSeminorm hkq φ.1)).trans ?_); rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity)]; refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hw, ExtensionConstants.extConst, powerBase, pow_mul (2:ℝ) a,
          show (160:ℝ) * M = 40 * M * 4 by ring]
        simp only [mul_pow]; exact le_of_eq (by ring)
      · gcongr
    · obtain rfl : n = 1 := (by omega); simp only [T, show ¬2 ≤ 1 by decide, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one]; rw [← ENNReal.ofReal_toReal (φ.2.1.2 (max 12 (6 + a)) (by omega)).ne, ← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]; apply ENNReal.ofReal_le_ofReal; refine (mul_le_mul hcb (hI' φ).2 (norm_nonneg _) hbar).trans ?_; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hL).trans (le_mul_of_one_le_left hD (by linarith))) ENNReal.toReal_nonneg
  refine ⟨by omega, by positivity, hD, hk, T, ⟨fun n hn => ⟨?_, ⟨(max 12 (6 + a)) * n, _, by
    exact Nat.mul_pos (by omega) hn, by positivity, hbd n hn⟩, ?_⟩, fun φ => by simp [T, Subsingleton.elim (fun _ : Fin 0 => (0 : Fin 4 → ℝ)) (fun i => i.elim0)]⟩, hbd⟩
  · intro a b φ ψ χ e; by_cases h2 : 2 ≤ n
    · { simp only [T, dite_eq_left h2]; exact (hextm n h2).choose_spec.1.1 a b φ ψ χ e }; · { obtain rfl : n = 1 := (by omega); simp only [T, show ¬2 ≤ 1 by decide, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [integral_add ((hI' φ).1.const_mul a) ((hI' ψ).1.const_mul b), integral_const_mul, integral_const_mul]; ring }
  · intro X hX h; by_cases h2 : 2 ≤ n
    · { simp only [T, dite_eq_left h2]; exact (hextm n h2).choose_spec.1.2 ⟨X.1, X.2, hX⟩ }; · { obtain rfl : n = 1 := (by omega); simp [T, hsingle, TestSpaces.tensorProdComplex, TestSpaces.tensorProd, integral_complex_ofReal] }
end YangMills.Construction.SeparatedPowerBound  end  end  section  open scoped ENNReal ContDiff Topology Classical  open YangMills.Construction.LocalKernel (localConst)  open Set  noncomputable section  namespace YangMills.Construction.Grid  section GridGeometry  open Bumps ConfigSpace TorusMetric SeparatedTuplesR4  variable {n j : ℕ} {p : Pair n}
theorem overlap_of_near {x : Config n} (hf : Near j p.1 x) (hc : Near (j-1) p.2 x) : Overlap j p := by
  have hs : mesh (j-1) = mesh j * factor j := by cases j with
    | zero => simp [factor]
    | succ j => simpa [factor, mul_comm] using mesh_succ j
  have ht : mesh (j-1) ≤ 2 * mesh j := by rw [hs, mul_comm]; exact mul_le_mul_of_nonneg_right (by unfold factor; split <;> norm_num) (mesh_pos j).le
  intro i c; have hf' := abs_le.mp (hf i c); have hc' := abs_le.mp (hc i c)
  suffices h : |(p.1 i c : ℝ) - factor j * p.2 i c| ≤ 3 by exact_mod_cast h
  rw [← mul_le_mul_iff_right₀ (mesh_pos j), ← abs_of_pos (mesh_pos j), ← abs_mul, abs_of_pos (mesh_pos j), mul_sub, ← mul_assoc, ← hs, abs_le]
  constructor <;> linarith
theorem good_fine (h : Overlap j p) (hj : j ≠ 0) (hg : Good p.2) : Good p.1 := by intro i k hik; obtain ⟨c, hc⟩ := hg i k hik; have hi := abs_le.mp (h i c); have hk := abs_le.mp (h k c); rw [factor, if_neg hj] at hi hk; refine ⟨c, ?_⟩; rw [le_abs] at hc ⊢; omega
theorem dist_near {z : Idx n} {x : Config n} (hx : Near j z x) {i k : Fin n} (h : ∀ c, |z i c - z k c| ≤ 38) : euclidNormVec (x i - x k) ≤ 80 * mesh j := by refine (Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm _).trans ?_; rw [show 80 * mesh j = 2 * (40 * mesh j) by ring]; refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity [mesh_pos j])).2 fun c => ?_) (by norm_num); have h' : |(z i c : ℝ) - z k c| ≤ 38 := (by exact_mod_cast h c); have h'' := mul_le_mul_of_nonneg_left h' (mesh_pos j).le; rw [← abs_of_pos (mesh_pos j), ← abs_mul, mul_sub, abs_le, abs_of_pos (mesh_pos j)] at h''; rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]; constructor <;> linarith [abs_le.mp (hx i c), abs_le.mp (hx k c)]
theorem near_diagonal (hp : Active j p) (hj : 1 ≤ j) {x : Config n} (hx : Near j p.1 x) : ∃ y ∈ diagonalSet n, euclidNorm (x - y) ≤ 8 * PieceScales.dyadicScale j ∧ ∀ w ∈ segmentSet y x, ‖x‖ ≤ ‖w‖ := by
  have h := hp.2.1 (by omega); unfold Good at h; push Not at h
  -- Move the smaller point to the larger one. The untouched coordinates
  -- keep the supremum norm from dropping anywhere along the segment.
  obtain ⟨i, k, hik, hik', hle⟩ : ∃ i k : Fin n, i ≠ k ∧ (∀ c, |p.2 i c - p.2 k c| < 16) ∧ ‖x i‖ ≤ ‖x k‖ := by obtain ⟨i, k, hik, hc⟩ := h; rcases le_total ‖x i‖ ‖x k‖ with hi | hk; · { exact ⟨i, k, hik, hc, hi⟩ }; · { exact ⟨k, i, hik.symm, fun c => by rw [abs_sub_comm]; exact hc c, hk⟩ }
  have hdist := dist_near hx (i := i) (k := k) fun c => by have hi := abs_le.mp (hp.2.2 i c); have hk := abs_le.mp (hp.2.2 k c); have hc := abs_lt.mp (hik' c); rw [factor, if_neg (by omega)] at hi hk; rw [abs_le]; omega
  let y := Function.update x i (x k); refine ⟨y, (by have h : y i = y k := (by simp [y, hik.symm]); rw [← compl_distinctArgs]; exact fun hinj => hik (hinj h)), ?_, ?_⟩
  · have he : euclidNorm (x - y) = euclidNormVec (x i - x k) := by
      unfold euclidNorm euclidNormVec; rw [Finset.sum_eq_single i]
      · { simp [y] }; · { intro l _ hl; simp [y, Function.update_of_ne hl] }
      simp
    rw [he]; have := mesh_pos j; unfold mesh at this hdist; linarith
  · rintro w ⟨s, _, _, hw⟩; have hfix (l) (hl : l ≠ i) : ‖x l‖ ≤ ‖w‖ := (by exact (congrArg norm (show w l = x l by simp [hw, y, hl]).symm).le.trans (norm_le_pi_norm w l)); refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun l => ?_
    open Classical in exact if hl : l = i then (by simpa only [hl] using! hle.trans (hfix k hik.symm)) else hfix l hl
theorem block_near {z : Fin 4 → ℤ} {y : Fin 4 → ℝ} (hy : block j z y ≠ 0) (c : Fin 4) : |y c - mesh j * z c| ≤ mesh j := by have h := mollifiedIndicator_support (subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hy) c (Finset.mem_univ c))); have h' := abs_le.mpr h; have hm := mesh_pos j; rw [show y c - mesh j * z c = mesh j * (y c / mesh j - z c) by field_simp, abs_mul, abs_of_pos hm]; exact mul_le_of_le_one_right hm.le h'
theorem block_smooth (j : ℕ) (z : Fin 4 → ℤ) : ContDiff ℝ ∞ (block j z) := contDiff_prod fun c _ => LimitSpaces.FinePartitionOfUnity.bump_smooth.comp (((contDiff_apply ℝ (fun _ => ℝ) c).div_const _).sub contDiff_const)
theorem piece_near {x : Config n} (hx : x ∈ tsupport (piece j p)) : Near j p.1 x := by intro i c; refine closure_minimal (fun y hy => ?_) (isClosed_le (by fun_prop) continuous_const : IsClosed {y : Config n | |y i c - mesh j * p.1 i c| ≤ mesh j}) hx; refine block_near (j := j) (z := p.1 i) (y := y i) ?_ c; change piece j p y ≠ 0 at hy; unfold piece at hy; exact (Finset.prod_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hy))) i (Finset.mem_univ i)
theorem radius_le {x : Config n} {z : Idx n} (hx : Near j z x) : radius j z ≤ ‖x‖ := by have h : ‖x - centre j z‖ ≤ mesh j := (pi_norm_le_iff_of_nonneg (mesh_pos j).le).mpr fun i => (pi_norm_le_iff_of_nonneg (mesh_pos j).le).mpr fun c => hx i c; exact max_le (norm_nonneg _) (by linarith [norm_sub_norm_le (centre j z) x, norm_sub_rev x (centre j z)])
end GridGeometry  section Counting  open ConfigSpace  variable {n : ℕ}
def idxBox (n L : ℕ) : Finset (Idx n) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L
theorem idxBox_mem {L : ℕ} {z : Idx n} (h : ∀ i c, |z i c| ≤ L) : z ∈ idxBox n L := Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun c => Finset.mem_Icc.mpr (abs_le.mp (h i c))
theorem idxBox_card (n L : ℕ) : (idxBox n L).card = (2 * L + 1) ^ (4 * n) := by simp only [idxBox, Fintype.card_piFinset, Int.card_Icc, (show ((L : ℤ) + 1 - -L).toNat = 2*L + 1 by omega), pow_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
def pairBox (n j t : ℕ) := idxBox n (32 * (1+t) * 2^j) ×ˢ idxBox n 3
/-- Record the fine index and the bounded displacement of the coarse centre. -/ def code (j : ℕ) (p : Pair n) : Pair n := (p.1, fun i c => p.1 i c - factor j * p.2 i c)
theorem code_mem {j t : ℕ} {p : Pair n} (hp : Active j p) (ht : radius j p.1 < t + 1) : code j p ∈ pairBox n j t := by refine Finset.mem_product.mpr ⟨idxBox_mem (fun i c => ?_), idxBox_mem hp.2.2⟩; have ha := (norm_le_pi_norm (centre j p.1 i) c).trans (norm_le_pi_norm (centre j p.1) i); rw [Real.norm_eq_abs, centre, abs_mul, abs_of_pos (mesh_pos j)] at ha; have hu : mesh j * |(p.1 i c : ℝ)| ≤ 2 * (1 + t) := (by have := le_max_right (0 : ℝ) (‖centre j p.1‖ - mesh j); unfold radius at ht; linarith [mesh_le j, Nat.cast_nonneg (α := ℝ) t]); have hb := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 16 * 2^j by positivity); rw [← mul_assoc, mul_comm _ (mesh j), mesh_scale, one_mul] at hb; have : |(p.1 i c : ℝ)| ≤ 32 * (1 + (t : ℝ)) * 2 ^ j := hb.trans_eq (by ring); exact_mod_cast this
theorem code_injective (j : ℕ) : Function.Injective (code (n := n) j) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h; obtain rfl : x = x' := congrArg Prod.fst h
  have hf : factor j ≠ 0 := by unfold factor; split <;> norm_num
  exact Prod.ext rfl (funext fun i => funext fun c => mul_left_cancel₀ hf (sub_right_inj.mp (congrFun (congrFun (congrArg Prod.snd h) i) c)))
theorem pairBox_card (n j t : ℕ) : ((pairBox n j t).card : ℝ) ≤ countConst n * (1 + (t : ℝ)) ^ (4*n) * 2 ^ (j*(4*n)) := by rw [pairBox, Finset.card_product, idxBox_card, idxBox_card, countConst]; push_cast; have h : 1 ≤ (1 + (t : ℝ)) * 2^j := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num)); exact le_trans (by gcongr <;> linarith) (le_of_eq (show (65 * (1 + (t : ℝ)) * 2^j) ^ (4*n) * (2 * (3:ℝ) + 1) ^ (4*n) = _ by rw [pow_mul (2:ℝ) j, ← pow_mul, mul_pow, mul_pow, mul_pow (7:ℝ) 65]; ring))
theorem tsum_activeIndices_le (F : activeIndices n → ℝ≥0∞) (g : ℕ → ℕ → ℝ≥0∞) (hF : ∀ p : activeIndices n, F p ≤ g p.1.1 ⌊radius p.1.1 p.1.2.1⌋₊) : ∑' p, F p ≤ ∑' (j : ℕ) (t : ℕ), ((pairBox n j t).card : ℝ≥0∞) * g j t := by
  let E : Type := Σ (j : ℕ) (t : ℕ), ↥(pairBox n j t); let e : activeIndices n → E := fun p => ⟨p.1.1, ⌊radius p.1.1 p.1.2.1⌋₊, code p.1.1 p.1.2, code_mem p.2 (Nat.lt_floor_add_one _)⟩; let f : E → ℝ≥0∞ := fun s => g s.1 s.2.1
  refine (ENNReal.tsum_le_tsum (g := f ∘ e) hF).trans ((ENNReal.tsum_comp_le_tsum_of_injective (show Function.Injective e by
    rintro ⟨⟨j,p⟩, hp⟩ ⟨⟨k,q⟩, hq⟩ h; obtain rfl : j = k := congrArg Sigma.fst h
    exact Subtype.ext (Prod.ext rfl (code_injective j (congrArg (fun a : E => a.2.2.1) h)))) f).trans_eq ?_)
  rw [ENNReal.tsum_sigma']; exact tsum_congr fun j => by rw [ENNReal.tsum_sigma']; simp [f, tsum_fintype, nsmul_eq_mul]
end Counting  section CoordinateProducts  open Bumps ConfigSpace ConfigSpace.PartialCalculus  variable {n : ℕ}
abbrev Axis (n : ℕ) := Fin n × Fin 4
def coordProd (g : Axis n → ℝ → ℂ) (x : Config n) := ∏ a, g a (x a.1 a.2)
theorem partial_coordProd (g : Axis n → ℝ → ℂ) (a : Axis n) : partialIn a (coordProd g) = coordProd (Function.update g a (deriv (g a))) := funext fun x => by
  have hline : (fun t : ℝ => coordProd g (x + t • coordDir a)) = fun t => (∏ b ∈ Finset.univ.erase a, g b (x b.1 b.2)) * g a (x a.1 a.2 + t) := by
    funext t; rw [coordProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]; congr 1
    · refine Finset.prod_congr rfl fun b hb => ?_; by_cases h : b.1 = a.1
      · have h' : b.2 ≠ a.2 := fun e => (Finset.ne_of_mem_erase hb) (Prod.ext h e); simp [coordDir,h,h']
      simp [coordDir,h]
    simp [coordDir]
  change lineDeriv ℝ (coordProd g) x (coordDir a) = _; unfold lineDeriv; rw [hline, deriv_const_mul_field, deriv_comp_const_add, add_zero, coordProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), Function.update_self]; congr 1; exact Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
theorem derivative_coordProd (g : Axis n → ℝ → ℂ) (l : List (Axis n)) : derivAlong l (coordProd g) = coordProd (fun a => iteratedDeriv (l.count a) (g a)) := by
  induction l with
  | nil => simp [derivAlong]
  | cons a l ih =>
    rw [derivAlong_cons, ih, partial_coordProd]; congr 1; funext b; by_cases h : b = a
    · subst b; simp [iteratedDeriv_succ]
    simp [List.count_cons, h, Ne.symm h]
theorem iteratedDeriv_ofReal_comp_affine (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (a w : ℝ) (m : ℕ) : iteratedDeriv m (fun t : ℝ => ((b (a * t - w) : ℝ) : ℂ)) = fun t => ((a ^ m * iteratedDeriv m b (a * t - w) : ℝ) : ℂ) := by have hw : ContDiff ℝ m (fun t : ℝ => b (t - w)) := (hb.comp (contDiff_id.sub (contDiff_const (c := w)))).of_le (mod_cast le_top); have hg : ContDiff ℝ m (fun t : ℝ => b (a * t - w)) := hw.comp (contDiff_const.mul contDiff_id); funext t; have h := Complex.ofRealCLM.iteratedFDeriv_comp_left (x := t) hg.contDiffAt (i := m) le_rfl; refine (congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℂ => L 1) h).trans (show (↑(iteratedDeriv m (fun t : ℝ => b (a * t - w)) t) : ℂ) = _ from ?_); rw [iteratedDeriv_comp_const_mul hw, iteratedDeriv_comp_sub_const]
def cut (j : ℕ) (z : Idx n) (x : Config n) : ℂ := ((∏ i, block j (z i) (x i) : ℝ) : ℂ)
theorem smooth_cut (j : ℕ) (z : Idx n) : ContDiff ℝ ∞ (cut j z) := by have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), ContDiff ℝ ∞ fun x : Config n => block j (z i) (x i) := fun i _ => (block_smooth j _).comp (contDiff_apply ℝ _ i); exact Complex.ofRealCLM.contDiff.comp (contDiff_prod hi)
theorem cut_bound (j : ℕ) (z : Idx n) (x : Config n) {s : ℝ} (hs : 0 ≤ s) (hsj : s ≤ mesh j) (l : List (Axis n)) (hl : ∀ a, l.count a ≤ 3) : s ^ l.length * ‖derivAlong l (cut j z) x‖ ≤ derivativeBound ^ (4*n) := by
  let g : Axis n → ℝ → ℂ := fun a t => (mollifiedIndicator ((mesh j)⁻¹ * t - z a.1 a.2) : ℂ); have heq : cut j z = coordProd g := funext fun v => by simp only [cut, coordProd, Fintype.prod_prod_type, g, block, Complex.ofReal_prod, div_eq_inv_mul]
  have hlen : (∑ a : Axis n, l.count a) = l.length := (by simpa only [Fintype.sum_prod_type] using! order_countIndex l); have hm := mesh_pos j; rw [heq, derivative_coordProd, coordProd, norm_prod, ← hlen, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _ : Axis n, derivativeBound := by refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_; dsimp only [g]; rw [iteratedDeriv_ofReal_comp_affine _ LimitSpaces.FinePartitionOfUnity.bump_smooth, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), ← mul_assoc, ← mul_pow, ← div_eq_mul_inv]; exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) ((div_le_one hm).mpr hsj))).trans (mollifiedIndicator_bound _ (hl a) _)
    _ = _ := by simp [Axis, mul_comm]
/-- In the mixed derivative each axis occurs exactly three times. Every factor in either product rule sees only a sublist of those axes. -/ theorem piece_bound {j : ℕ} {p : Pair n} {φ : Config n → ℂ} (hφ : ContDiff ℝ ∞ φ) {B : ℝ} (hB0 : 0 ≤ B) (hb : ∀ x, Near j p.1 x → ∀ β : MultiIndex n, β.order ≤ 12*n → PieceScales.dyadicScale j ^ β.order * ‖iteratedPartial β φ x‖ ≤ B) : ∀ x, (2 * mesh j) ^ (12*n) * ‖iteratedPartial (fun _ _ => 3) (piece j p * φ) x‖ ≤ leibnizConst n * B := by
  intro x; have hm := mesh_pos j; have hcoarse : mesh j ≤ mesh (j-1) := by
    cases j with
    | zero => exact le_rfl
    | succ j => simp only [Nat.add_sub_cancel]; linarith [mesh_succ j]
  have hA : 0 ≤ derivativeBound := zero_le_one.trans (le_max_left _ _); by_cases hx : x ∈ tsupport (piece j p)
  · let L := coordList (n := n) (fun _ _ => 3); have hL : L.length = 12*n := (by unfold L; rw [length_coordList]; simp [MultiIndex.order, mul_comm]); have hcount {l : List (Axis n)} (hl : l.Sublist L) (a : Axis n) : l.count a ≤ 3 := (hl.count_le a).trans (SchwartzOps.count_indexList (fun _ _ => 3) a).le; have h1 (l : List (Axis n)) (hl : l.Sublist L) : mesh j ^ (l.length + 0) * ‖derivAlong l (cut (j-1) p.2 * φ) x‖ ≤ 2^(12*n) * derivativeBound^(4*n) * B := by
      refine (norm_derivAlong_mul_weighted_le hm.le (pow_nonneg hA _) x l 0 0 (smooth_cut (j-1) p.2) hφ (fun a ha => cut_bound (j-1) p.2 x hm.le hcoarse a (hcount (ha.trans hl))) (b := B) (by intro a ha; rw [derivAlong_eq_iteratedPartial hφ]; have hδ : mesh j ≤ PieceScales.dyadicScale j := (by unfold mesh at hm ⊢; linarith); have h := hb x (piece_near hx) (countIndex a) ((order_countIndex a).le.trans ((ha.trans hl).length_le.trans hL.le)); rw [order_countIndex] at h; exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hδ _) (norm_nonneg _)).trans h)).trans ?_
      · have := hl.length_le.trans hL.le
        gcongr <;> norm_num
    have h := norm_derivAlong_mul_weighted_le hm.le (pow_nonneg hA _) x L 0 0 (smooth_cut j p.1) ((smooth_cut (j-1) p.2).mul hφ) (fun a ha => cut_bound j p.1 x hm.le le_rfl a (hcount ha)) h1; rw [hL] at h; rw [iteratedPartial_eq_derivAlong, show piece j p * φ = fun x => cut j p.1 x * (cut (j-1) p.2 x * φ x) by funext y; exact mul_assoc _ _ _, mul_pow, mul_assoc]; refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ) ^ (12*n))).trans_eq ?_; rw [leibnizConst, leibnizBase, mul_pow, pow_right_comm _ 3 n, pow_right_comm _ 2 n, ← pow_mul _ 12 n, ← pow_mul _ 4 n]; ring
  · have hz : iteratedPartial (fun _ _ => 3) (piece j p * φ) x = 0 := TestSpaces.Elementary.multiDeriv_eq_zero_of_not_mem (g := piece j p * φ) (isClosed_tsupport (piece j p)) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) (fun _ _ => 3) x hx; rw [hz, norm_zero, mul_zero]; unfold leibnizConst leibnizBase; positivity
end CoordinateProducts  section Separation  open Bumps ConfigSpace TorusMetric SeparatedTuplesR4  variable {n : ℕ}
def system (j : ℕ) (z : Idx n) : PointSystem n where
  base := centre j z
  scale := 2 * mesh j
  scale_pos := by positivity [mesh_pos j]
  scale_le_half := by linarith [mesh_le j]
theorem gap (j : ℕ) {z : Idx n} (hg : Good z) : ENNReal.ofReal (1 / 2 * (2 : ℝ)^(-(j:ℤ))) ≤ (system j z).boxGap := by refine le_iInf fun i => le_iInf fun i' => le_iInf fun hne => le_iInf₂ fun y hy => le_iInf₂ fun y' hy' => ENNReal.ofReal_le_ofReal ?_; obtain ⟨c, hc⟩ := hg i i' hne; have hi := abs_le.mp (((ShellPieces.mem_closedBox_iff _ _ _).mp hy) c); have hi' := abs_le.mp (((ShellPieces.mem_closedBox_iff _ _ _).mp hy') c); simp only [system, centre] at hi hi'; refine le_trans ?_ ((norm_le_pi_norm (y-y') c).trans (norm_le_euclidNormVec _)); have h : (16:ℝ) ≤ |(z i c : ℝ) - z i' c| := (by exact_mod_cast hc); have h' := mul_le_mul_of_nonneg_left h (mesh_pos j).le; rw [← abs_of_pos (mesh_pos j), ← abs_mul, mul_sub, le_abs, abs_of_pos (mesh_pos j)] at h'; rw [Real.norm_eq_abs, Pi.sub_apply, le_abs]; unfold mesh PieceScales.dyadicScale at *; rcases h' with h' | h'; · { left; linarith }; · { right; linarith }
theorem separated (j : ℕ) {z : Idx n} (hg : Good z) : (system j z).IsSeparated := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (gap j hg)
theorem in_midBox (j : ℕ) (z : Idx n) (i : Fin n) (y : Fin 4 → ℝ) (hy : ∀ c, |y c - mesh j * z i c| ≤ mesh j) : y ∈ (system j z).midBox i := (ShellPieces.mem_closedBox_iff _ _ _).mpr fun c => (hy c).trans (by simp only [system]; linarith [mesh_pos j])
theorem supported {j : ℕ} {p : Pair n} {f : Config n → ℂ} (hf : ContDiff ℝ ∞ f) : piece j p * f ∈ (system j p.1).supportedClass := ⟨((smooth_cut j p.1).mul (smooth_cut (j-1) p.2)).mul hf, fun x hx i => in_midBox _ _ _ _ (piece_near (tsupport_mul_subset_left hx) i)⟩
def value (F : PointSystem n → (Config n → ℂ) → ℂ) (φ : Config n → ℂ) (q : ℕ × Pair n) : ℂ := F (system q.1 q.2.1) (piece q.1 q.2 * φ)
end Separation  open Filter Topology  section TensorProducts  open Bumps ConfigSpace TorusMetric  variable {n : ℕ}
/-- Work on the real test spaces throughout the partition of unity. -/
def supportedReal (S : Set (Fin 4 → ℝ)) : Submodule ℝ ((Fin 4 → ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ tsupport f ⊆ S}
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  smul_mem' := fun t {f} hf => ⟨hf.1.const_smul t, (closure_mono (Function.support_const_smul_subset t f)).trans hf.2⟩
abbrev Family (φ : SmoothSepR4.smoothSepR4 n) := ∀ i, supportedReal (tsupport (φ.1 i))
def supportedTuple (φ : SmoothSepR4.smoothSepR4 n) (f : Family φ) : SmoothSepR4.smoothSepR4 n := by have hc (i) : HasCompactSupport (f i).1 := IsCompact.of_isClosed_subset (φ.2.2 i).2.1 (isClosed_tsupport _) (f i).2.2; exact ⟨fun i => (f i).1, ⟨fun i => ⟨(f i).2.1.of_le (by norm_num), hc i, subset_univ _⟩, fun {i k} h => (φ.2.1.2 h).mono (f i).2.2 (f k).2.2⟩, fun i => ⟨(f i).2.1, hc i, subset_univ _⟩⟩
def original (φ : SmoothSepR4.smoothSepR4 n) : Family φ := fun i => ⟨φ.1 i, (φ.2.2 i).1, subset_rfl⟩
def splitEntry (j : ℕ) (w : Fin 4 → ℤ) {S : Set (Fin 4 → ℝ)} (f : supportedReal S) : supportedReal S := ⟨fun y => block j w y * f.1 y, (block_smooth j w).mul f.2.1, fun _ hx => f.2.2 (tsupport_mul_subset_right hx)⟩
theorem nonzero_near {φ : SmoothSepR4.smoothSepR4 n} (B : MultilinearMap (RingHom.id ℝ) (fun i => supportedReal (tsupport (φ.1 i))) ℂ) (v : Family φ) (h : B v ≠ 0) : ∃ x : Config n, ∀ i, (v i).1 (x i) ≠ 0 := by exact Classical.axiomOfChoice (fun i => show ∃ y, (v i).1 y ≠ 0 by by_contra! h0; exact h (B.map_coord_zero i (Subtype.ext (funext h0))))
section Splitting  variable {φ : SmoothSepR4.smoothSepR4 n}
def splitTuple (j : ℕ) (z : Idx n) (v : Family φ) : Family φ := fun i => splitEntry j (z i) (v i)
theorem split_near (j : ℕ) (z : Idx n) (v : Family φ) (i : Fin n) (y : Fin 4 → ℝ) (hy : y ∈ tsupport (splitTuple j z v i).1) : ∀ c, |y c - mesh j * z i c| ≤ mesh j := fun c => by have hcl : IsClosed {a : Fin 4 → ℝ | |a c - mesh j * z i c| ≤ mesh j} := isClosed_le (by fun_prop) continuous_const; exact closure_minimal (fun a ha => (by change block j (z i) a * (v i).1 a ≠ 0 at ha; exact block_near (left_ne_zero_of_mul ha) c)) hcl hy
theorem split_comm (j k : ℕ) (z w : Idx n) (v : Family φ) : splitTuple j z (splitTuple k w v) = splitTuple k w (splitTuple j z v) := funext fun i => Subtype.ext (funext fun _ => mul_left_comm _ _ _)
theorem split_sum (j : ℕ) (φ : SmoothSepR4.smoothSepR4 n) (B : MultilinearMap (RingHom.id ℝ) (fun i => supportedReal (tsupport (φ.1 i))) ℂ) : ∃ F : Finset (Idx n), ∀ v : Family φ, (∑ z ∈ F, B (splitTuple j z v)) = B v ∧ ∀ z ∉ F, B (splitTuple j z v) = 0 := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun i => (φ.2.2 i).2.1).isBounded.exists_norm_le; let L := ⌈R / mesh j⌉₊ + 1; let F := Finset.Icc (-(L : ℤ)) L; let W := Fintype.piFinset fun _ : Fin 4 => F; have hm := mesh_pos j
  have hm' (i) (y) (hy : y ∈ tsupport (φ.1 i)) (c : Fin 4) (l : ℤ)
      (hl : mollifiedIndicator (y c / mesh j - l) ≠ 0) : l ∈ F := by
    have h : y c / mesh j - l ∈ Icc (-1 : ℝ) 1 := mollifiedIndicator_support (subset_tsupport _ hl); have h' : |y c| ≤ R := (norm_le_pi_norm y c).trans (hR y (mem_iUnion.mpr ⟨i,hy⟩)); have h'' := div_le_div_of_nonneg_right h' hm.le; rw [← abs_of_pos hm, ← abs_div, abs_of_pos hm, abs_le] at h''; have hu : R / mesh j + 1 ≤ L := (by simp only [L, Nat.cast_add, Nat.cast_one]; exact add_le_add_left (Nat.le_ceil _) _); refine Finset.mem_Icc.mpr ⟨by exact_mod_cast (show -(L:ℝ) ≤ l by linarith [h.1,h.2]), ?_⟩
    · exact_mod_cast (show (l:ℝ) ≤ L by linarith [h.1,h.2])
  refine ⟨Fintype.piFinset (fun _ => W), fun v => ⟨?_, @fun z hz => ?_⟩⟩
  · refine (B.map_sum_finset (fun i w => splitEntry j w (v i)) (fun _ => W)).symm.trans ?_; congr 1; funext i; apply Subtype.ext; funext y; rw [Submodule.coe_sum, Finset.sum_apply]; simp only [splitEntry, ← Finset.sum_mul]
    open Classical in refine if hy : (v i).1 y = 0 then (by simp [hy]) else ?_
    have hsum (c) : ∑ l ∈ F, mollifiedIndicator (y c / mesh j - l) = 1 := (hasSum_sum_of_ne_finset_zero fun l hl => Classical.byContradiction fun hne => hl (hm' i y ((v i).2.2 (subset_tsupport _ hy)) c l hne)).unique (hasSum_mollifiedIndicator _)
    suffices hcut : ∑ w ∈ W, block j w y = 1 by simp [hcut]
    simpa only [hsum, Finset.prod_const_one] using! (Finset.prod_univ_sum (fun _ : Fin 4 => F) (fun c (l : ℤ) => mollifiedIndicator (y c / mesh j - l))).symm
  · by_contra h; apply hz; refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun c => ?_; obtain ⟨x,hx⟩ := nonzero_near (φ := φ) B (splitTuple j z v) h; let y := x i; have hy := hx i; change block j (z i) y * (v i).1 y ≠ 0 at hy; exact hm' i y ((v i).2.2 (subset_tsupport _ (right_ne_zero_of_mul hy))) c _ ((Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hy)) c (Finset.mem_univ c))
end Splitting
/-- Each level contributes the difference between two successive sums over good boxes.
    Expand each sum in the other grid by multilinearity. On the overlap every good
    coarse box meets only good fine boxes, so the common terms cancel. At sufficiently
    fine scales every box meeting the support is good. -/
theorem telescoping (hn : 2 ≤ n) (φ : SmoothSepR4.smoothSepR4 n) (B : MultilinearMap (RingHom.id ℝ) (fun i => supportedReal (tsupport (φ.1 i))) ℂ) (A : ℕ × Pair n → ℂ) (hsum : Summable (A ∘ (Subtype.val : activeIndices n → ℕ × Pair n))) (hvalue : ∀ j p, Active j p → A (j,p) = B (splitTuple j p.1 (splitTuple (j-1) p.2 (original φ)))) : ∑' q : activeIndices n, A q.1 = B (original φ) := by
  choose F hF using fun j => split_sum j φ B; let d := (activeIndices n).indicator A; have hs : Summable d := summable_subtype_iff_indicator.mp hsum; let u := original φ; let f (j : ℕ) (z : Idx n) := splitTuple j z u; let g (j : ℕ) (z w : Idx n) := B (splitTuple j z (f (j-1) w)); let I (j : ℕ) := ∑ z ∈ F j, if Good z then B (f j z) else 0; have layer (j : ℕ) : ∑' p, d (j,p) = I j - if j = 0 then 0 else I (j-1) := by
    have hterm (z w) : d (j,z,w) = (if Good z then g j z w else 0) - (if j ≠ 0 ∧ Good w then g j z w else 0) := by
      by_cases hp : Active j (z,w)
      · { rw [show d (j,z,w) = _ from indicator_of_mem (show (j,z,w) ∈ activeIndices n from hp) A, hvalue _ _ hp, if_pos (show Good z from hp.1), if_neg (show ¬(j ≠ 0 ∧ Good w) from fun h => hp.2.1 h.1 h.2), sub_zero] }; rw [show d (j,z,w) = 0 from indicator_of_notMem (show (j,z,w) ∉ activeIndices n from hp) A]
      open Classical in refine if hg : g j z w = 0 then (by simp [hg]) else ?_
      obtain ⟨x,hx⟩ := nonzero_near (φ := φ) B (splitTuple j z (f (j-1) w)) hg; have hO : Overlap j (z,w) := by apply overlap_of_near (x := x); · { exact fun i => split_near j z _ i _ (subset_tsupport _ (hx i)) }; · { intro i; have hxi : (f (j-1) w i).1 (x i) ≠ 0 := right_ne_zero_of_mul (hx i); exact split_near (j-1) w _ i _ (subset_tsupport _ hxi) }
      simp [(show Good z ↔ j ≠ 0 ∧ Good w from ⟨fun hz => Classical.byContradiction fun h => hp ⟨hz, fun hj hw => h ⟨hj,hw⟩,hO⟩, fun h => good_fine hO h.1 h.2⟩)]
    have hswap (z w) : g j z w = B (splitTuple (j-1) w (f j z)) := (by unfold g f; rw [split_comm]); rw [tsum_eq_sum (s := F j ×ˢ F (j-1)) ?_, Finset.sum_product]
    · simp_rw [hterm, Finset.sum_sub_distrib]; rw [Finset.sum_comm (s := F j) (t := F (j-1)) (f := fun z w => if j ≠ 0 ∧ Good w then g j z w else 0)]; have hrow (z) : ∑ w ∈ F (j-1), g j z w = B (f j z) := (by simp_rw [hswap]; exact (hF _ _).1); have hcol (w) : ∑ z ∈ F j, g j z w = B (f (j-1) w) := (hF _ _).1
      by_cases hj : j = 0 <;> simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, hrow, hcol] <;> simp [hj,I]
    · rintro ⟨z,w⟩ hz
      suffices h : g j z w = 0 by simp [hterm,h]
      open Classical in exact if h : z ∈ F j then (by rw [hswap]; exact (hF _ _).2 w (fun hw => hz (Finset.mem_product.mpr ⟨h,hw⟩))) else (hF _ _).2 z h
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (SeparatedTuplesR4.iInf_setDistR4_pos (A := fun i => tsupport (φ.1 i)) (fun i => (φ.2.2 i).2.1) (fun i j hij => φ.2.1.2 hij)); have hr0 : (0:ℝ) < r := (by exact_mod_cast hr); have ht : Tendsto (fun j => mesh j) atTop (𝓝 0) := by simpa [mesh, PieceScales.dyadicScale, zpow_neg, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)).div_const 16
  have he : ∀ᶠ j in atTop, I j = B u := by
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (r:ℝ)/80 by positivity))] with j hj; refine (Finset.sum_congr rfl fun z _ => ?_).trans ((hF j u).1)
    open Classical in refine if hz : Good z then if_pos hz else ?_
    rw [if_neg hz]; by_contra h; obtain ⟨x,hx⟩ := nonzero_near (φ := φ) B (f j z) (Ne.symm h); have hn' : Near j z x := fun i => split_near j z _ i _ (subset_tsupport _ (hx i)); unfold Good at hz; push Not at hz; obtain ⟨i,k,hik,hc⟩ := hz; have hd := dist_near hn' (i := i) (k := k) (fun c => (hc c).le.trans (by norm_num)); have hsupp (l) : x l ∈ tsupport (φ.1 l) := (f j z l).2.2 (subset_tsupport _ (hx l)); have hr1 : ENNReal.ofReal r ≤ ENNReal.ofReal (euclidNormVec (x i - x k)) := (by rw [ENNReal.ofReal_coe_nnreal]; exact hr'.le.trans ((iInf_le _ i).trans ((iInf_le _ k).trans ((iInf_le _ hik).trans ((iInf₂_le _ (hsupp i)).trans (iInf₂_le _ (hsupp k))))))); linarith [(show (r:ℝ) ≤ euclidNormVec (x i - x k) from (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hr1)]
  rw [tsum_subtype, hs.tsum_prod]; refine (hs.prod.hasSum_iff_tendsto_nat.mpr ?_).tsum_eq; rw [← tendsto_add_atTop_iff_nat 1]; refine tendsto_const_nhds.congr' ?_; filter_upwards [he] with k hk; rw [← hk, Finset.sum_range_succ']; simp [layer]; rw [← Finset.sum_sub_distrib, Finset.sum_range_sub, sub_add_cancel]
end TensorProducts  open Bumps ConfigSpace PieceScales  variable {n : ℕ}
open ConfigSpace.TaylorNearDiagonal in
/-- A derivative of order b already carries b powers of the scale in the local norm.
    The product rule needs order 12n. Taylor expansion supplies only the deficit
    up to 5n+a+1, the order that makes the sum over grids converge. -/
theorem taylor_bound (a j t : ℕ) {p : Pair n} (hp : Active j p) (ht : (t:ℝ) ≤ radius j p.1) {φ : Config n → ℂ} (hφ : φ ∈ TestSpaces.flatSchwartzSet n) (x : Config n) (hx : Near j p.1 x) (β : MultiIndex n) (hβ : β.order ≤ 12*n) : dyadicScale j ^ β.order * ‖iteratedPartial β φ x‖ ≤ taylorConst n * dyadicScale j ^ (5*n+a+1) * ((1 + (t:ℝ)) ^ (4*n+2))⁻¹ * (decaySeminorm (4*n+2) (max (12*n) (5*n+a+1)) φ).toReal := by
  let k := 4*n+2; let r := 5*n+a+1-β.order; let N := decaySeminorm k (max (12*n) (5*n+a+1)) φ; obtain ⟨hN, hN0⟩ := (show N < ⊤ from SeparatedPowerBound.decaySeminorm_lt_top hφ.1 _), (show 0 ≤ N.toReal from ENNReal.toReal_nonneg); have hδ : 0 < dyadicScale j := (by unfold dyadicScale; positivity); have hδ1 : dyadicScale j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by simp); let D := ((1 + (t:ℝ)) ^ k)⁻¹ * N.toReal; have hD : 0 ≤ D := (by unfold D; positivity); have hexp : Real.exp (32 * n) ≤ taylorConst n := by rw [taylorConst, mul_pow, ← Real.exp_nat_mul, mul_comm (n:ℝ) 32]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hc : 0 ≤ taylorConst n := (Real.exp_pos _).le.trans hexp; have bound (w : Config n) (hw : ‖x‖ ≤ ‖w‖) (γ : MultiIndex n) (hγ : γ.order ≤ max (12*n) (5*n+a+1)) : ‖iteratedPartial γ φ w‖ ≤ D := (by have htw : (t:ℝ) ≤ euclidNorm w := (ht.trans (radius_le hx)).trans (hw.trans (TestSpaces.BumpApprox.SharedEstimates.norm_le_tupleNorm w)); unfold D; rw [le_inv_mul_iff₀ (by positivity)]; refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_right htw 1) k) (norm_nonneg _)).trans ?_; exact (ENNReal.ofReal_le_iff_le_toReal hN.ne).1 (le_iSup_of_le γ (le_iSup_of_le hγ (le_iSup_of_le w le_rfl)))); have hbase : ‖iteratedPartial β φ x‖ ≤ taylorConst n * dyadicScale j ^ r * D := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simpa [dyadicScale] using (bound x le_rfl β (by omega)).trans (le_mul_of_one_le_left hD ((Real.one_le_exp (by positivity)).trans hexp))
    obtain ⟨y,hy,hxy,hseg⟩ := near_diagonal hp hj hx; have hd : y ∈ TestSpaces.diagonalLocus n := (by change y ∈ (distinctArgs n)ᶜ; rwa [compl_distinctArgs]); refine (norm_iteratedPartial_le hφ.1.1 (y := y) (fun α => hφ.2 α y hd) β x r (C := D) (fun w hw γ hγ => bound w (hseg w hw) (β + γ) (by rw [order_add_eq, hγ]; unfold r; omega))).trans ?_; have hh := (Real.pow_div_factorial_le_exp (32*n) (by positivity) r).trans hexp; have hy₀ := zero_le_euclidNorm (x-y)
    calc
      _ ≤ (4 * (n:ℝ))^r / r.factorial * (8 * dyadicScale j)^r * D := by gcongr
      _ = ((32 * (n:ℝ))^r / r.factorial) * dyadicScale j ^ r * D := by rw [show 32 * (n:ℝ) = 4 * n * 8 by ring, mul_pow (4 * (n:ℝ)), mul_pow 8]; ring
      _ ≤ _ := by gcongr
  have hδ' : dyadicScale j ^ (β.order+r) ≤ dyadicScale j ^ (5*n+a+1) := pow_le_pow_of_le_one hδ.le hδ1 (by unfold r; omega)
  refine (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ dyadicScale j ^ β.order)).trans ?_
  rw [show dyadicScale j ^ β.order * (taylorConst n * dyadicScale j ^ r * D) = taylorConst n * dyadicScale j ^ (β.order+r) * D by rw [pow_add]; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ' hc) hD).trans_eq (mul_assoc _ _ _).symm
end YangMills.Construction.Grid  open Filter Topology  namespace YangMills.Construction.Grid  section Majorants  open Bumps ConfigSpace PieceScales ExtensionConstants  variable {n : ℕ}
theorem max_one_zpow_neg_le {d : ℝ≥0∞} (a j : ℕ) (hd : ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (-(j : ℤ))) ≤ d) : max 1 (d.toReal ^ (-(a : ℤ))) ≤ 2 ^ a * 2 ^ (j * a) := by
  -- Bound the inverse gap once and then raise it to the a-th power.
  have hi : d.toReal⁻¹ ≤ 2 * 2 ^ j := by
    open Classical in refine if htop : d = ⊤ then (by simp [htop]) else ?_
    simpa [zpow_neg, one_div, mul_inv, mul_comm] using inv_anti₀ (show 0 < 1 / 2 * (2 : ℝ) ^ (-(j : ℤ)) by positivity) ((ENNReal.ofReal_le_iff_le_toReal htop).1 hd)
  rw [zpow_neg, zpow_natCast, ← inv_pow, pow_mul (2 : ℝ) j, ← mul_pow]; exact max_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))) (pow_le_pow_left₀ (by positivity) hi _)
theorem tsum_tsum_half_pow_mul_inv_sq_le {K : ℝ} (hK : 0 ≤ K) : ∑' j : ℕ, ∑' t : ℕ, ENNReal.ofReal (K * (1 / 2 : ℝ) ^ j * ((1 + (t : ℝ)) ^ 2)⁻¹) ≤ ENNReal.ofReal (4 * K) := by have liftSum {f : ℕ → ℝ} {x : ℝ} (h : HasSum f x) (hf : ∀ i, 0 ≤ f i) : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal x := (by rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]); have h : HasSum (fun t : ℕ => ((1 + (t : ℝ)) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := (by simpa [one_div, add_comm] using (hasSum_nat_add_iff' (f := fun m : ℕ => 1 / (m : ℝ) ^ 2) 1).2 hasSum_zeta_two); have row (j : ℕ) := liftSum (h.mul_left (K * (1 / 2 : ℝ) ^ j)) (fun t => by positivity); simp_rw [row]; rw [liftSum ((hasSum_geometric_two.mul_left K).mul_right (Real.pi ^ 2 / 6)) (fun j => by positivity)]; apply ENNReal.ofReal_le_ofReal; have hπ : Real.pi ^ 2 / 6 ≤ 2 := (by nlinarith [Real.pi_lt_d2, Real.pi_pos]); nlinarith [mul_le_mul_of_nonneg_left hπ hK]
def K (n a : ℕ) (c G M : ℝ) := (8 * localConst)^n * max 1 c ^ n * G * 2^a * leibnizConst n * taylorConst n * M
def majorant (n : ℕ) (D : ℝ) (j t : ℕ) := D * (dyadicScale j) ^ (4*n+1) * ((1+(t:ℝ))^(4*n+2))⁻¹
theorem card_majorant (n j t : ℕ) {D : ℝ} (hD : 0 ≤ D) : ((pairBox n j t).card : ℝ≥0∞) * ENNReal.ofReal (majorant n D j t) ≤ ENNReal.ofReal (countConst n * D * (1/2:ℝ)^j * ((1+(t:ℝ))^2)⁻¹) := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; have hδ : 0 < dyadicScale j := (by unfold dyadicScale; positivity); apply ENNReal.ofReal_le_ofReal; refine (mul_le_mul_of_nonneg_right (pairBox_card n j t) (by unfold majorant; positivity)).trans_eq ?_; rw [majorant, pow_succ, pow_add (1+(t:ℝ)) (4*n), pow_mul (2:ℝ) j, dyadicScale, zpow_neg, zpow_natCast, inv_pow, one_div, inv_pow (2:ℝ)]; field_simp
theorem total_bound {c G : ℝ} {a : ℕ} {T : SmoothSepR4.smoothSepR4 n → ℝ} (hG : 0 ≤ G) {F : PointSystem n → (Config n → ℂ) → ℂ} (hL : ∀ P : PointSystem n, P.IsSeparated → LocalKernel.Admissible T (LocalKernel.cost c a G P) P (F P)) {φ : Config n → ℂ} (hφ : φ ∈ TestSpaces.flatSchwartzSet n) : ∑' q : activeIndices n, ENNReal.ofReal ‖value F φ q.1‖ ≤ ENNReal.ofReal (extConst n a * max 1 c ^ n * G) * decaySeminorm (4*n+2) (max (12*n) (5*n+a+1)) φ := by
  set N := decaySeminorm (4*n+2) (max (12*n) (5*n+a+1)) φ; set D := K n a c G N.toReal; have hl := LocalKernel.localConst_nonneg; have ht : 0 ≤ taylorConst n := (by unfold taylorConst; positivity); have hc : 0 ≤ countConst n := (by unfold countConst; positivity); have hw : 0 ≤ leibnizConst n := (by unfold leibnizConst leibnizBase; positivity); have hD : 0 ≤ D := (by unfold D K; positivity); have he : 0 ≤ extConst n a * max 1 c ^ n * G := (by unfold extConst; positivity [extBase_pos]); have hvalue (j t : ℕ) {p : Pair n} (hp : Active j p) (hr : (t:ℝ) ≤ radius j p.1) : ‖value F φ (j,p)‖ ≤ majorant n D j t := by
    have hlocal := hL _ (separated j hp.1); have hδ : 0 < dyadicScale j := (by unfold dyadicScale; positivity); have hb := piece_bound hφ.1.1 (by positivity) (taylor_bound a j t hp hr hφ); have hbd := hlocal.2.1 (piece j p * φ) _ hb; unfold LocalKernel.cost at hbd; have hg := max_one_zpow_neg_le a j (gap j hp.1); have hm : (system j p.1).scale = 2 * mesh j := rfl; rw [hm] at hbd; have hm' := mesh_pos j; refine hbd.trans ?_
    exact le_of_le_of_eq (b := localConst ^ n * (max 1 c ^ n * G * (2 ^ a * 2 ^ (j*a)) * (2 * mesh j)^(-(n:ℤ))) * (leibnizConst n * (taylorConst n * dyadicScale j ^ (5*n+a+1) * ((1+(t:ℝ))^(4*n+2))⁻¹ * N.toReal))) (by gcongr) (by rw [zpow_neg, zpow_natCast, pow_mul (2:ℝ) j, show 5*n+a+1 = n+a+(4*n+1) by omega, pow_add, pow_add (dyadicScale j) n]; simp only [majorant, D, K, mesh, show (16 : ℝ) = 2 * 8 by norm_num, dyadicScale, zpow_neg, zpow_natCast, mul_pow, div_pow, inv_pow]; field_simp)
  refine (tsum_activeIndices_le _ (fun j t => ENNReal.ofReal (majorant n D j t)) fun q => ENNReal.ofReal_le_ofReal (hvalue q.1.1 _ q.2 (Nat.floor_le (le_max_left _ _)))).trans ?_; refine (ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun t => card_majorant n j t hD).trans ((tsum_tsum_half_pow_mul_inv_sq_le (mul_nonneg hc hD)).trans_eq ?_)
  have hN : N < ⊤ := SeparatedPowerBound.decaySeminorm_lt_top hφ.1 _
  conv_rhs => rw [← ENNReal.ofReal_toReal hN.ne, ← ENNReal.ofReal_mul he]
  congr 1; simp only [extConst, extBase, D, K, leibnizConst, taylorConst, countConst, mul_pow]; ring
end Majorants  open Bumps ConfigSpace ExtensionConstants
theorem flatExtensionClaim_holds : SeparatedPowerBound.FlatExtensionClaim := fun n c a G Φ hn hG hm h => by
  let T := SeparatedPowerBound.liftForm Φ; have localExists (P : PointSystem n) (hP : P.IsSeparated) : ∃ L, LocalKernel.Admissible T (LocalKernel.cost c a G P) P L := LocalKernel.extend (P := P) (L := LocalKernel.cost c a G P) (by unfold LocalKernel.cost; positivity [P.scale_pos]) (h P hP); choose! F hL using localExists; let S (φ : TestSpaces.flatSchwartzSet n) := ∑' q : activeIndices n, value F φ.1 q.1; have hsumm (φ : TestSpaces.flatSchwartzSet n) : Summable fun q : activeIndices n => ‖value F φ.1 q.1‖ := (by simpa [ENNReal.toReal_ofReal, norm_nonneg] using ENNReal.summable_toReal (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (SeparatedPowerBound.decaySeminorm_lt_top φ.2.1 _).ne) (total_bound hG hL φ.2) : ∑' q : activeIndices n, ENNReal.ofReal ‖value F φ.1 q.1‖ ≠ ⊤)); have hlin (q : activeIndices n) := (hL _ (separated q.1.1 q.2.1)).1; refine ⟨S, ⟨@fun u v φ ψ χ e => ?_, fun φ => ?_⟩, fun φ => ?_⟩
  · unfold S; rw [← tsum_mul_left, ← tsum_mul_left, ← ((hsumm φ).of_norm.mul_left u).tsum_add ((hsumm ψ).of_norm.mul_left v)]; refine tsum_congr fun q => ?_; have hf := (supported (j := q.1.1) (p := q.1.2) φ.2.1.1).1; have hg := (supported (j := q.1.1) (p := q.1.2) ψ.2.1.1).1; simp only [value, e, mul_add, mul_smul_comm]
    exact ((hlin q).1 _ _ (hf.const_smul u) (hg.const_smul v)).trans (congrArg₂ (· + ·) ((hlin q).2 u _ hf) ((hlin q).2 v _ hg))
  · have htensor := (TestSpaces.Elementary.subtupleTensorFacts n univ isOpen_univ _ φ.2.1 φ.2.2).1
    let B := SeparatedPowerBound.pullbackForm (E := fun i => supportedReal (tsupport (φ.1 i)))
      hm (fun i => (supportedReal (tsupport (φ.1 i))).subtype) (fun v => (supportedTuple φ v).2.1)
    refine telescoping hn φ B (value F (TestSpaces.tensorProdComplex φ.1)) (hsumm ⟨_,htensor⟩).of_norm (@fun j p hp => ?_); let v := splitTuple j p.1 (splitTuple (j-1) p.2 (original φ)); unfold value; dsimp only; rw [(show piece j p * TestSpaces.tensorProdComplex φ.1 = TestSpaces.tensorProdComplex (supportedTuple φ v).1 from funext fun x => by simp only [piece, Pi.mul_apply, TestSpaces.tensorProdComplex, TestSpaces.tensorProd, supportedTuple, v, splitTuple, splitEntry, original, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib, mul_assoc])]; exact (hL _ (separated j hp.1)).2.2 (supportedTuple φ v) (fun i y hy => in_midBox j p.1 i y (split_near j p.1 _ i y hy))
  · refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hsumm φ))).trans ?_; rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsumm φ)]; exact total_bound hG hL φ.2
