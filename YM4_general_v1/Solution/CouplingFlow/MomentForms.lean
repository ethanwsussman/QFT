import Solution.CouplingFlow.StepTorus
/-! Translate the kernel moment to the origin and add both zero sums from the Ward identity before estimating the tail. This leaves precisely the linear potential product on interior bond pairs. -/  noncomputable section  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.SlopeCoefficient Classical  namespace YangMills.Construction  namespace RunningCouplingSlope  variable {n : ℕ}
def linearPotential (c : TorusFields.TorusBond n) : ℝ := if c.2 = SlopeCoefficient.secondAxis then (((c.1 0).valMinAbs : ℤ) : ℝ) else 0
def IsNearOriginBond (h : ℕ) (c : TorusFields.TorusBond n) : Prop := TorusFields.supDist 0 c.1 ≤ h ∧ TorusFields.supDist 0 (c.1 + TorusFields.unitStep n c.2) ≤ h
def siteGradient (φ : TorusFields.TorusSite n → ℝ) (c : TorusFields.TorusBond n) : ℝ := φ (c.1 + TorusFields.unitStep n c.2) - φ c.1
structure IsDecayingFormFamily [NeZero n] (M₀ v : ℝ) (H : TorusFields.TorusSite n → TorusFields.TorusBond n → TorusFields.TorusBond n → ℝ) : Prop where
  symm : ∀ Y c c', H Y c c' = H Y c' c
  translation_invariant : ∀ (Y u : TorusFields.TorusSite n) (c c' : TorusFields.TorusBond n), H (Y + u) (c.1 + u, c.2) (c'.1 + u, c'.2) = H Y c c'
  vanish_on_gradient : ∀ (Y : TorusFields.TorusSite n) (φ : TorusFields.TorusSite n → ℝ) (c : TorusFields.TorusBond n), ∑ b, H Y b c * siteGradient φ b = 0
  exp_decay : ∀ Y c c', |H Y c c'| ≤ M₀ * Real.exp (-(v * TorusFields.supportDiam Y ![c, c']))
variable [NeZero n] {r : ℕ}
lemma valMinAbs_eq_of_cast {x : ZMod n} {k : ℤ} (hx : x = (k : ZMod n)) (h1 : -(n : ℤ) < k * 2) (h2 : k * 2 ≤ n) : x.valMinAbs = k := (ZMod.valMinAbs_spec x k).2 ⟨hx, h1, h2⟩
omit [NeZero n] in
lemma natAbs_coord_le_supDist (a : TorusSite n) (i : Fin 4) : ((a i).valMinAbs).natAbs ≤ supDist 0 a := by simpa [supDist, ZMod.natAbs_valMinAbs_neg] using (Finset.le_sup (f := fun i => (((0 : TorusSite n) i - a i).valMinAbs).natAbs) (Finset.mem_univ i))
omit [NeZero n] in
private lemma supDist_zero_le_of_coord {a : TorusSite n} {s : ℕ} (h : ∀ i, ((a i).valMinAbs).natAbs ≤ s) : supDist 0 a ≤ s := by unfold supDist; exact Finset.sup_le fun i _ => by simpa [ZMod.natAbs_valMinAbs_neg] using h i
private lemma supDist_add_unitStep_le (hn : 64 ≤ n) (x : TorusSite n) (μ : Fin 4) : supDist 0 (x + TorusFields.unitStep n μ) ≤ supDist 0 x + 1 := by refine supDist_zero_le_of_coord fun i => ?_; have hx := natAbs_coord_le_supDist x i; by_cases hi : i = μ; · { subst hi; obtain ⟨h1, h2⟩ := (valMinAbs_eq_of_cast (by simp) (by omega) (by omega) : ((1 : ZMod n)).valMinAbs = 1), ZMod.natAbs_valMinAbs_add_le (x i) 1; rw [h1] at h2; simp only [Pi.add_apply, TorusFields.unitStep, Pi.single_eq_same]; omega }; · { have h3 : (x + TorusFields.unitStep n μ) i = x i := (by simp [TorusFields.unitStep, hi]); rw [h3]; omega }
lemma le_supDist_of_not_nearOrigin (hn : 64 ≤ n) {b : TorusBond n} (hb : ¬ IsNearOriginBond r b) : r ≤ supDist 0 b.1 := by by_contra hlt; rw [not_le] at hlt; exact hb ⟨hlt.le, (supDist_add_unitStep_le hn b.1 b.2).trans (by omega)⟩
lemma abs_intCast_le_of_natAbs_le {k : ℤ} {s : ℕ} (h : k.natAbs ≤ s) : |(k : ℝ)| ≤ (s : ℝ) := by rw [(show |(k : ℝ)| = ((k.natAbs : ℕ) : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs])]; exact_mod_cast h
lemma abs_coord (x : TorusSite n) (i : Fin 4) : |((x i).valMinAbs : ℝ)| ≤ n := abs_intCast_le_of_natAbs_le ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _))
private def secondCoord (x : TorusSite n) : ℝ := ((x secondAxis).valMinAbs : ℝ)
private lemma grad_axis (hn : 64 ≤ n) (hr : 16 * r ≤ n) {b : TorusBond n} (hb : IsNearOriginBond r b) : siteGradient secondCoord b = if b.2 = secondAxis then 1 else 0 := by
  obtain ⟨⟨x, μ⟩, ⟨h1, h2⟩⟩ := b, hb; simp only at h1 h2; change (((x + TorusFields.unitStep n μ) secondAxis).valMinAbs : ℝ) - ((x secondAxis).valMinAbs : ℝ) = if μ = secondAxis then 1 else 0; have hx := natAbs_coord_le_supDist x secondAxis; by_cases hμ : μ = secondAxis
  · { subst hμ; rw [(show ((x + TorusFields.unitStep n secondAxis) secondAxis).valMinAbs = (x secondAxis).valMinAbs + 1 from valMinAbs_eq_of_cast (by simp [TorusFields.unitStep]) (by omega) (by omega))]; push_cast; simp }; · { rw [(show (x + TorusFields.unitStep n μ) secondAxis = x secondAxis by simp [TorusFields.unitStep, Ne.symm hμ])]; simp [hμ] }
private lemma sum_bonds_eq_sum_secondAxis (f : TorusBond n → ℝ) (hf : ∀ x μ, μ ≠ secondAxis → f (x, μ) = 0) : ∑ c, f c = ∑ x, f (x, secondAxis) := by rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun x _ => Finset.sum_eq_single secondAxis (fun μ _ hμ => hf x μ hμ) (by simp)
private def firstCoord (a : TorusSite n) : ℝ := (((a 0).valMinAbs : ℤ) : ℝ)
private def momentWeight (r : ℕ) (w : TorusSite n) : ℝ := if supDist 0 w ≤ 2 * r then (((w 0).valMinAbs : ℤ) : ℝ) ^ 2 else 0
private lemma kernelSecondMoment_eq_sum (H : TorusSite n → TorusBond n → TorusBond n → ℝ) (hc : ∀ (Y u : TorusSite n) (c c' : TorusBond n), H (Y + u) (c.1 + u, c.2) (c'.1 + u, c'.2) = H Y c c') : kernelSecondMoment (fun c c' => ∑ Y, H Y c c') = -(1 / 2) * ∑ a : TorusSite n, ∑ b : TorusSite n, momentWeight (momentCutoff n) (b - a) * H 0 (a, secondAxis) (b, secondAxis) := by
  unfold kernelSecondMoment; congr 1
  have h1 : ∀ y : TorusSite n, (if supDist 0 y ≤ 2 * momentCutoff n then
      ((firstCoordDiff 0 y : ℤ) : ℝ) ^ 2 * ∑ Y, H Y (0, secondAxis) (y, secondAxis) else 0) =
      ∑ Y, momentWeight (momentCutoff n) y * H Y (0, secondAxis) (y, secondAxis) := by
    intro y; rw [← Finset.mul_sum]; unfold momentWeight firstCoordDiff
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comm]; refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => Fintype.sum_equiv (Equiv.subRight Y) _ _ fun y => ?_; have h2 := hc 0 Y (-Y, secondAxis) (y - Y, secondAxis); simp only [zero_add, neg_add_cancel, sub_add_cancel] at h2; simp only [Equiv.neg_apply, Equiv.subRight_apply, sub_neg_eq_add, sub_add_cancel, h2]
private lemma momentWeight_of_near (hn : 64 ≤ n) (hr : 16 * r ≤ n) {a b : TorusSite n} (ha : supDist 0 a ≤ r) (hb : supDist 0 b ≤ r) : momentWeight r (b - a) = (firstCoord b - firstCoord a) ^ 2 := by
  have hsub : ∀ i, ((b - a) i).valMinAbs = (b i).valMinAbs - (a i).valMinAbs := fun i => by obtain ⟨h1, h2⟩ := (natAbs_coord_le_supDist a i).trans ha, (natAbs_coord_le_supDist b i).trans hb; exact valMinAbs_eq_of_cast (by simp) (by omega) (by omega)
  unfold momentWeight firstCoord; rw [ite_eq_left (show supDist 0 (b - a) ≤ 2 * r by
    refine supDist_zero_le_of_coord fun i => ?_; obtain ⟨h1, h2⟩ := (natAbs_coord_le_supDist a i).trans ha, (natAbs_coord_le_supDist b i).trans hb
    rw [hsub i]; omega), hsub 0]
  push_cast; ring
omit [NeZero n] in
lemma supDist_le_supportDiam_left (c c' : TorusBond n) : supDist 0 c.1 ≤ supportDiam 0 ![c, c'] := by unfold supportDiam; exact le_max_of_le_left (Finset.le_sup (f := fun l : Fin 2 => supDist 0 ((![c, c'] : Fin 2 → TorusBond n) l).1) (Finset.mem_univ (0 : Fin 2)))
omit [NeZero n] in
lemma supDist_le_supportDiam_right (c c' : TorusBond n) : supDist 0 c'.1 ≤ supportDiam 0 ![c, c'] := by unfold supportDiam; exact le_max_of_le_left (Finset.le_sup (f := fun l : Fin 2 => supDist 0 ((![c, c'] : Fin 2 → TorusBond n) l).1) (Finset.mem_univ (1 : Fin 2)))
private def pairWeight (r : ℕ) (b c : TorusBond n) : ℝ := if b.2 = secondAxis ∧ c.2 = secondAxis then momentWeight r (c.1 - b.1) else 0
def adjustedWeight (r : ℕ) (b c : TorusBond n) : ℝ := (siteGradient secondCoord b * linearPotential c ^ 2 + siteGradient secondCoord c * linearPotential b ^ 2 - pairWeight r b c) / 2
theorem kernel_adjusted {E v : ℝ} {H : TorusSite n → TorusBond n → TorusBond n → ℝ} (hH : IsDecayingFormFamily E v H) : kernelSecondMoment (fun b c => ∑ Y, H Y b c) = ∑ b, ∑ c, H 0 b c * adjustedWeight (momentCutoff n) b c := by
  have hW : ∑ b, ∑ c, H 0 b c * pairWeight (momentCutoff n) b c = ∑ a : TorusSite n, ∑ d : TorusSite n, momentWeight (momentCutoff n) (d-a) * H 0 (a,secondAxis) (d,secondAxis) := by
    rw [sum_bonds_eq_sum_secondAxis]
    · refine Finset.sum_congr rfl fun a _ => ?_; rw [sum_bonds_eq_sum_secondAxis]
      · { simp [pairWeight,mul_comm] }; · { intro x μ hμ; simp [pairWeight,hμ] }
    · intro x μ hμ; simp [pairWeight,hμ]
  let L := fun b c => H 0 b c * siteGradient secondCoord b * linearPotential c ^ 2; have hg : ∑ b, ∑ c, L b c = 0 := (by rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun c _ => by unfold L; rw [← Finset.sum_mul,hH.vanish_on_gradient,zero_mul]); have hg' : ∑ b, ∑ c, L c b = 0 := (by rw [Finset.sum_comm,hg]); have e (b c) : H 0 b c * adjustedWeight (momentCutoff n) b c = (L b c + L c b - H 0 b c * pairWeight (momentCutoff n) b c) / 2 := (by unfold adjustedWeight L; rw [hH.symm 0 c b]; ring); rw [kernelSecondMoment_eq_sum H hH.translation_invariant]; simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hW, hg, hg']; ring
theorem adjusted_near (hn : 64 ≤ n) (hr : 16*r ≤ n) {b c : TorusBond n} (hb : IsNearOriginBond r b) (hc : IsNearOriginBond r c) : adjustedWeight r b c = linearPotential b * linearPotential c := by
  rw [adjustedWeight,grad_axis hn hr hb,grad_axis hn hr hc,pairWeight, momentWeight_of_near hn hr hb.1 hc.1]
  by_cases h₁ : b.2 = secondAxis <;> by_cases h₂ : c.2 = secondAxis <;>
    simp [linearPotential, firstCoord, h₁, h₂] <;> ring
theorem adjusted_abs (r : ℕ) (b c : TorusBond n) : |adjustedWeight r b c| ≤ 3 * (n:ℝ)^4 := by
  have h1 : (1:ℝ) ≤ n := (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))); have hW : |pairWeight r b c| ≤ (n:ℝ)^2 := by
    unfold pairWeight momentWeight; split_ifs
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord (c.1 - b.1) 0) 2
    all_goals rw [abs_zero]; positivity
  have h (a d : TorusBond n) : |siteGradient secondCoord a * linearPotential d ^ 2| ≤ 2 * (n:ℝ)^3 := by
    have hg : |siteGradient secondCoord a| ≤ (n:ℝ) + n := (abs_sub _ _).trans (add_le_add (abs_coord (a.1 + TorusFields.unitStep n a.2) secondAxis) (abs_coord a.1 secondAxis)); have hd : |linearPotential d| ≤ n := by unfold linearPotential; split_ifs; · { exact abs_coord d.1 0 }; · { simp }
    rw [abs_mul,abs_pow]; exact (mul_le_mul hg (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity) (by positivity)).trans_eq (by ring)
  rw [adjustedWeight,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_; exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (h b c) (h c b))) hW).trans (by linarith only [pow_le_pow_right₀ h1 (by decide : 2 ≤ 4), pow_le_pow_right₀ h1 (by decide : 3 ≤ 4), pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]))
