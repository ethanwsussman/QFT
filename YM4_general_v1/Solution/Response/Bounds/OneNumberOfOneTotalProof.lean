import Solution.Polymers.Frames.FirstVariationAtAFlatField  import Solution.Polymers.Chains.SecondVariationOfTheWilsonActionProof  set_option autoImplicit false
namespace YangMills.Construction.TorusFields  open BlockAverages (expUnit imaginaryQuaternions)  variable {n : ℕ}
alias expUnit_add_smul := BlockAverages.expUnit_line_add
theorem expUnit_two_pi_int_smul (X : imaginaryQuaternions) (hX : ‖X‖ = 1) (m : ℤ) : expUnit ((2 * Real.pi * m) • X) = 1 := by apply Subtype.ext; rw [ColdStepAtMirrorFrames.coe_expUnit_smul hX, mul_comm (2 * Real.pi) (m : ℝ)]; simp [Real.cos_int_mul_two_pi, (show Real.sin (m * (2 * Real.pi)) = 0 by simpa using Real.sin_int_mul_two_pi_sub 0 m)]
noncomputable def angleCurl (θ : TorusSite n → Fin 4 → ℝ) (x : TorusSite n) (i j : Fin 4) : ℝ := θ x i + θ (x + unitStep n i) j - θ (x + unitStep n j) i - θ x j
end YangMills.Construction.TorusFields  noncomputable section  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.TorusFields  section  open YangMills.Construction.BlockAverages (expUnit)  variable {n : ℕ}
def signedPreimage (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (y : TorusSite n) : TorusSite n := fun k => ((s (p.symm k) : ℤ) : ZMod n) * y (p.symm k)
theorem signedPreimage_add (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (y : TorusSite n) (a : Fin 4) : signedPreimage p s (y + unitStep n a) = if s a = 1 then
      signedPreimage p s y + unitStep n (p a) else signedPreimage p s y - unitStep n (p a) := by
  funext k; obtain ⟨j,rfl⟩ := p.surjective k
  rcases hs a with ha | ha <;> by_cases h : j = a <;> simp [signedPreimage,unitStep,Pi.single_apply,ha,h,mul_add,sub_eq_add_neg]
theorem signedPreimage_mapSite (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (x : TorusSite n) : signedPreimage p s ((⟨p, s, 0, hs⟩ : TorusIsometry).mapSite x) = x := funext fun k => by simp only [signedPreimage, TorusIsometry.mapSite, Pi.zero_apply, Int.cast_zero, add_zero, Equiv.apply_symm_apply]; rcases hs (p.symm k) with h | h <;> simp [h]
def imageAngles (θ : TorusSite n → Fin 4 → ℝ) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (y : TorusSite n) (a : Fin 4) : ℝ := if s a = 1 then θ (signedPreimage p s y) (p a) else - θ (signedPreimage p s (y + unitStep n a)) (p a)
theorem angleCurl_swap (θ : TorusSite n → Fin 4 → ℝ) (x : TorusSite n) (i j : Fin 4) : angleCurl θ x j i = - angleCurl θ x i j := by simp only [angleCurl]; ring
end  variable {n : ℕ}
private theorem val_add_one_eq [NeZero n] (a : ZMod n) : (a + 1).val = if a.val + 1 = n then 0 else a.val + 1 := by have hlt := ZMod.val_lt a; rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]; split_ifs with h; · { rw [h, Nat.mod_self] }; · { exact Nat.mod_eq_of_lt (by omega) }
private theorem coord_add_unitStep_of_ne (x : TorusSite n) {i k : Fin 4} (h : k ≠ i) : (x + unitStep n i) k = x k := by simp [unitStep, h]
private theorem angleCurl_planeAngle_same [NeZero n] (g : ℝ) {i j : Fin 4} (hij : i < j) (x : TorusSite n) : angleCurl (planeAngle g i j) x i j = g - (if (x i).val + 1 = n ∧ (x j).val + 1 = n then g * (n : ℝ) ^ 2 else 0) := by
  have hne : i ≠ j := ne_of_lt hij; simp only [angleCurl, planeAngle, Pi.add_apply, unitStep, Pi.single_apply, if_true, if_neg hne, if_neg hne.symm, add_zero, true_and, val_add_one_eq]; have last (k : Fin 4) (hk : (x k).val + 1 = n) : ((x k).val : ℝ) = (n : ℝ) - 1 := eq_sub_of_add_eq (by exact_mod_cast hk); by_cases h1 : (x i).val + 1 = n
  · by_cases h2 : (x j).val + 1 = n <;> simp [h1,h2,last i h1,last] <;> ring
  · simp [h1] <;> ring
private theorem angleCurl_planeAngle_other (g : ℝ) {p q i j : Fin 4} (hpq : p < q) (hij : i < j) (hne : ¬(p = i ∧ q = j)) (x : TorusSite n) : angleCurl (planeAngle g p q) x i j = 0 := by
  -- A transverse step leaves the link unchanged. If it is in the plane,
  -- the link itself must be transverse since the two ordered planes differ.
  have fixed (a b : Fin 4) (hab : a = i ∧ b = j ∨ a = j ∧ b = i) : planeAngle g p q (x + unitStep n a) b = planeAngle g p q x b := by
    by_cases ha : a = p ∨ a = q
    · have hbp : b ≠ p := (by omega); simp [planeAngle, hbp, (show b ≠ q by omega)]
    · push Not at ha; simp only [planeAngle, coord_add_unitStep_of_ne x (Ne.symm ha.1), coord_add_unitStep_of_ne x (Ne.symm ha.2)]
  rw [angleCurl, fixed i j (Or.inl ⟨rfl, rfl⟩), fixed j i (Or.inr ⟨rfl, rfl⟩)]; ring
theorem angleCurl_totalAngle [NeZero n] (γ : ℝ) (ω : Fin 4 → Fin 4 → ℝ) {i j : Fin 4} (hij : i < j) (x : TorusSite n) : angleCurl (totalAngle γ ω) x i j = γ * ω i j - (if (x i).val + 1 = n ∧ (x j).val + 1 = n then γ * ω i j * (n : ℝ) ^ 2 else 0) := by
  rw [(show angleCurl (totalAngle γ ω) x i j = ∑ p, ∑ q, if p < q then angleCurl (planeAngle (γ * ω p q) p q) x i j else 0 by
    simp only [angleCurl, totalAngle, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp), Fintype.sum_eq_single i, Fintype.sum_eq_single j, if_pos hij, angleCurl_planeAngle_same _ hij]
  · intro q hq; split_ifs with h
    · { exact angleCurl_planeAngle_other _ h hij (fun e => hq e.2) x }; · { rfl }
  · refine fun p hp => Finset.sum_eq_zero fun q _ => ?_; split_ifs with h
    · { exact angleCurl_planeAngle_other _ h hij (fun e => hp e.1) x }; · { rfl }
end YangMills.Construction.TorusLumps  end  section  open scoped Quaternion  namespace YangMills.Construction.FamilyNorms  open TorusLumps BlockAverages
theorem norm_quaternionI : ‖quaternionI‖ = 1 := BondMoves.norm_imaginaryBasis 0
