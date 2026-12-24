import YangMills.Polymers.Frames.LevelOfTheCurvedChainOnATorusProof
namespace YangMills.Construction.TorusFields
open BlockAverages (UnitQuaternion expUnit imaginaryQuaternions)
variable {n : ℕ}
alias expUnit_add_smul := BlockAverages.expUnit_line_add
theorem expUnit_neg_smul (X : imaginaryQuaternions) (a : ℝ) : expUnit ((-a) • X) = (expUnit (a • X))⁻¹ := by
  rw [show (-a) • X = -(a • X) from neg_smul a X]
  exact YangMills.Construction.BlockAverages.expUnit_line_neg (a • X)
theorem expUnit_two_pi_int_smul (X : imaginaryQuaternions) (hX : ‖X‖ = 1) (m : ℤ) :
    expUnit ((2 * Real.pi * m) • X) = 1 := by
  apply Subtype.ext; rw [ColdStepAtMirrorFrames.coe_expUnit_smul hX, mul_comm (2 * Real.pi) (m : ℝ)]
  have hs : Real.sin (m * (2 * Real.pi)) = 0 := by simpa using Real.sin_int_mul_two_pi_sub 0 m
  simp [Real.cos_int_mul_two_pi, hs]
noncomputable def angleCurl (θ : TorusSite n → Fin 4 → ℝ) (x : TorusSite n) (i j : Fin 4) : ℝ :=
  θ x i + θ (x + unitStep n i) j - θ (x + unitStep n j) i - θ x j
theorem holonomy_eq_expUnit_angleCurl (X : imaginaryQuaternions) (θ : TorusSite n → Fin 4 → ℝ) (V : TorusField n)
    (hV : ∀ x i, V x i = expUnit (θ x i • X)) (x : TorusSite n) (i j : Fin 4) :
    holonomy V x i j = expUnit (angleCurl θ x i j • X) := by
  simp only [holonomy, angleCurl, hV, sub_eq_add_neg, expUnit_add_smul, expUnit_neg_smul]
end YangMills.Construction.TorusFields
noncomputable section
namespace YangMills.Construction.TorusLumps
open YangMills.Construction.TorusFields
section
open YangMills.Construction.BlockAverages (expUnit)
variable {n : ℕ}
private def signedPreimage (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (y : TorusSite n) : TorusSite n :=
  fun k => ((s (p.symm k) : ℤ) : ZMod n) * y (p.symm k)
private theorem signedPreimage_add (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (y : TorusSite n) (a : Fin 4) :
    signedPreimage p s (y + unitStep n a) = if s a = 1 then
      signedPreimage p s y + unitStep n (p a) else signedPreimage p s y - unitStep n (p a) := by
  funext k; by_cases hk : k = p a
  · subst k
    rcases hs a with ha | ha <;> simp [signedPreimage, unitStep, ha, mul_add, sub_eq_add_neg]
  · have hk' : p.symm k ≠ a := fun e => hk (by rw [← e]; simp)
    split <;> simp [signedPreimage, unitStep, Pi.single_apply, hk, hk']
private theorem signedPreimage_mapSite (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (x : TorusSite n) :
    signedPreimage p s ((⟨p, s, 0, hs⟩ : TorusIsometry).mapSite x) = x := funext fun k => by
  simp only [signedPreimage, TorusIsometry.mapSite, Pi.zero_apply, Int.cast_zero, add_zero, Equiv.apply_symm_apply]
  rcases hs (p.symm k) with h | h <;> simp [h]
private def imageAngles (θ : TorusSite n → Fin 4 → ℝ) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (y : TorusSite n)
    (a : Fin 4) : ℝ :=
  if s a = 1 then θ (signedPreimage p s y) (p a) else - θ (signedPreimage p s (y + unitStep n a)) (p a)
private theorem angleCurl_swap (θ : TorusSite n → Fin 4 → ℝ) (x : TorusSite n) (i j : Fin 4) :
    angleCurl θ x j i = - angleCurl θ x i j := by simp only [angleCurl]; ring
theorem isometryRotatesCurvature_holds (n : ℕ) [NeZero n] (X : BlockAverages.imaginaryQuaternions)
    (ω : Fin 4 → Fin 4 → ℝ) (γ : ℝ) (V : TorusField n) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hω : ∀ i j, ω i j = - ω j i) (hv : IsAbelianWithCurvature X ω γ V) :
    ∃ V' : TorusField n, (⟨p, s, 0, hs⟩ : TorusIsometry).Transports V V' ∧
      IsAbelianWithCurvature X (fun a b => (s a : ℝ) * (s b : ℝ) * ω (p a) (p b)) γ V' := by
  obtain ⟨⟨θ, hθ⟩, hcurv⟩ := hv
  refine ⟨fun y a => expUnit (imageAngles θ p s y a • X), ?_, ⟨imageAngles θ p s, fun _ _ => rfl⟩, ?_⟩
  · intro x k; have hpk : p (p.symm k) = k := by simp
    simp only
    by_cases ha : s (p.symm k) = 1
    · simp only [if_pos ha, imageAngles, signedPreimage_mapSite p s hs, hpk, hθ]
    · rw [if_neg ha]
      simp only [imageAngles, if_neg ha, sub_add_cancel, signedPreimage_mapSite, hpk, expUnit_neg_smul, inv_inv, hθ]
  · intro y a b hab; have hne : p a ≠ p b := fun e => (ne_of_lt hab) (p.injective e)
    have hall (x) : expUnit (angleCurl θ x (p a) (p b) • X) = expUnit ((γ * ω (p a) (p b)) • X) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [← holonomy_eq_expUnit_angleCurl X θ V hθ, hcurv x _ _ hlt]
      · have hrev := hcurv x _ _ hgt; rw [holonomy_eq_expUnit_angleCurl X θ V hθ] at hrev
        rw [angleCurl_swap, expUnit_neg_smul, hrev, ← expUnit_neg_smul, hω (p b) (p a)]
        congr 2; ring
    rw [holonomy_eq_expUnit_angleCurl X _ (fun y a => expUnit (imageAngles θ p s y a • X)) (fun _ _ => rfl)]
    -- In every orientation the corner is shifted by precisely the negative axes.
    let z := signedPreimage p s y
    let A := unitStep n (p a); let B := unitStep n (p b)
    let corner := z - (if s a = 1 then 0 else A) - (if s b = 1 then 0 else B)
    have curl : angleCurl (imageAngles θ p s) y a b = (s a : ℝ) * (s b : ℝ) * angleCurl θ corner (p a) (p b) := by
      have e₁ : z + A - B = z - B + A := by abel
      have e₂ : z + B - A = z - A + B := by abel
      have e₃ : z - B - A = z - A - B := by abel
      have e₄ : z - A - B + A = z - B := by abel
      have hneg : (-1 : ℤ) ≠ 1 := by norm_num
      dsimp only [z, A, B] at e₁ e₂ e₃ e₄; dsimp only [corner, z, A, B]
      rcases hs a with ha | ha <;> rcases hs b with hb | hb <;>
        simp only [angleCurl, imageAngles, signedPreimage_add p s hs, ha, hb,
          hneg, if_true, if_false, Int.cast_neg, Int.cast_one, sub_zero, sub_add_cancel,
          e₁, e₂, e₃, e₄] <;> ring
    rw [curl]
    rcases hs a with ha | ha <;> rcases hs b with hb | hb <;>
      simp only [ha, hb, Int.cast_neg, Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul, expUnit_neg_smul, hall]
end

variable {n : ℕ}
private theorem val_add_one_eq [NeZero n] (a : ZMod n) : (a + 1).val = if a.val + 1 = n then 0 else a.val + 1 := by
  have hlt := ZMod.val_lt a
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
private theorem coord_add_unitStep_of_ne (x : TorusSite n) {i k : Fin 4} (h : k ≠ i) :
    (x + unitStep n i) k = x k := by simp [unitStep, h]
private theorem angleCurl_planeAngle_same [NeZero n] (g : ℝ) {i j : Fin 4} (hij : i < j) (x : TorusSite n) :
    angleCurl (planeAngle g i j) x i j =
      g - (if (x i).val + 1 = n ∧ (x j).val + 1 = n then g * (n : ℝ) ^ 2 else 0) := by
  have hne : i ≠ j := ne_of_lt hij
  simp only [angleCurl, planeAngle, Pi.add_apply, unitStep, Pi.single_apply, if_true, if_neg hne,
    if_neg hne.symm, add_zero, true_and, val_add_one_eq]
  have last (k : Fin 4) (hk : (x k).val + 1 = n) : ((x k).val : ℝ) = (n : ℝ) - 1 :=
    eq_sub_of_add_eq (by exact_mod_cast hk)
  by_cases h1 : (x i).val + 1 = n
  · by_cases h2 : (x j).val + 1 = n
    · simp [h1, h2, last i h1, last j h2] <;> ring
    · simp [h1, h2, last i h1] <;> ring
  · simp [h1] <;> ring
private theorem angleCurl_planeAngle_other (g : ℝ) {p q i j : Fin 4} (hpq : p < q) (hij : i < j)
    (hne : ¬(p = i ∧ q = j)) (x : TorusSite n) : angleCurl (planeAngle g p q) x i j = 0 := by
  -- A transverse step leaves the link unchanged. If it is in the plane,
  -- the link itself must be transverse since the two ordered planes differ.
  have fixed (a b : Fin 4) (hab : a = i ∧ b = j ∨ a = j ∧ b = i) :
      planeAngle g p q (x + unitStep n a) b = planeAngle g p q x b := by
    by_cases ha : a = p ∨ a = q
    · have hbp : b ≠ p := by omega
      have hbq : b ≠ q := by omega
      simp [planeAngle, hbp, hbq]
    · push Not at ha
      simp only [planeAngle, coord_add_unitStep_of_ne x (Ne.symm ha.1), coord_add_unitStep_of_ne x (Ne.symm ha.2)]
  rw [angleCurl, fixed i j (Or.inl ⟨rfl, rfl⟩), fixed j i (Or.inr ⟨rfl, rfl⟩)]; ring
private theorem angleCurl_totalAngle [NeZero n] (γ : ℝ) (ω : Fin 4 → Fin 4 → ℝ) {i j : Fin 4} (hij : i < j)
    (x : TorusSite n) : angleCurl (totalAngle γ ω) x i j = γ * ω i j -
      (if (x i).val + 1 = n ∧ (x j).val + 1 = n then γ * ω i j * (n : ℝ) ^ 2 else 0) := by
  have hsum : angleCurl (totalAngle γ ω) x i j =
      ∑ p, ∑ q, if p < q then angleCurl (planeAngle (γ * ω p q) p q) x i j else 0 := by
    simp only [angleCurl, totalAngle, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsum, Finset.sum_eq_single i, Finset.sum_eq_single j, if_pos hij, angleCurl_planeAngle_same _ hij]
  · intro q _ hq; split_ifs with h
    · exact angleCurl_planeAngle_other _ h hij (fun e => hq e.2) x
    · rfl
  · simp
  · refine @fun p _ hp => Finset.sum_eq_zero fun q _ => ?_; split_ifs with h
    · exact angleCurl_planeAngle_other _ h hij (fun e => hp e.1) x
    · rfl
  · simp
theorem abelianFieldOfAngles_hasCurvature : AbelianFieldOfAnglesHasCurvature := by
  refine @fun n _ X ω l hX _ hint => ⟨⟨totalAngle _ ω, fun x i => rfl⟩, fun x i j hij => ?_⟩
  rw [holonomy_eq_expUnit_angleCurl X (totalAngle (2 * Real.pi * l / (n : ℝ) ^ 2) ω)
    (abelianFieldOfAngles n X (2 * Real.pi * l / (n : ℝ) ^ 2) ω) (fun _ _ => rfl), angleCurl_totalAngle _ _ hij]
  split_ifs with hc
  · obtain ⟨z, hz⟩ := hint i j; have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have e : 2 * Real.pi * l / (n : ℝ) ^ 2 * ω i j * (n : ℝ) ^ 2 = 2 * Real.pi * z := hz ▸ (by field_simp)
    rw [e, sub_eq_add_neg, expUnit_add_smul, expUnit_neg_smul, expUnit_two_pi_int_smul X hX]; simp
  · simp
end YangMills.Construction.TorusLumps
end
