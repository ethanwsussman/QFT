import Solution.Minimizers.Chains.BoundedDifferences  import Solution.Response.Observables.TowerAtTheParameters  import Solution.Moments.Correlations.FactsOfAReflectionProof  set_option autoImplicit false
section  open scoped Classical  noncomputable section  open MeasureTheory  namespace YangMills.Construction.SmallTorusCopies
def levelSpacing (L K t : ℕ) : ℝ := (L : ℝ) ^ ((t : ℤ) - (K : ℤ))
def cellLength (L K κ : ℕ) : ℝ := (L : ℝ) ^ κ * levelSpacing L K 0
def sourceNorm (ρ H Λ : ℝ) : ℝ := max H (min 1 ρ * Λ)
structure IsLocalizedSource (l ρ H : ℝ) (Λ : NNReal) (h : TestFunctions.EuclideanFourSpace → ℝ) : Prop where
  lipschitz : LipschitzWith Λ h
  abs_le : ∀ x, |h x| ≤ H
  exists_ball : ∃ p : TestFunctions.EuclideanFourSpace, ∀ x, h x ≠ 0 → dist x p ≤ ρ
  away_from_faces : ∀ x, h x ≠ 0 → ∀ μ, |x μ| + ρ ≤ l / 2
variable {m : ℕ}
def reflectedPoint (a₀ : ℝ) (M : ℕ) (k : Fin 4 → ℕ) (p : TorusFields.TorusPlaquette m) : TestFunctions.EuclideanFourSpace := WithLp.toLp 2 fun μ => a₀ / 2 * ((((-1 : ZMod (2 * m)) ^ k μ * (WeightedResponses.doubledBarycentre p μ - 2 * (M : ZMod (2 * m)) * (k μ : ZMod (2 * m)))).valMinAbs : ℤ) : ℝ)
def reflectedWeight (a₀ : ℝ) (M : ℕ) (k : Fin 4 → ℕ) (h : TestFunctions.EuclideanFourSpace → ℝ) : WeightedResponses.PlaquetteWeight m := fun p => h (reflectedPoint a₀ M k p)
def reflectedWeightAbout (a₀ : ℝ) (M : ℕ) (z : TorusFields.TorusSite m) (k : Fin 4 → ℕ) (h : TestFunctions.EuclideanFourSpace → ℝ) : WeightedResponses.PlaquetteWeight m := WeightedResponses.translateWeight (-z) (reflectedWeight a₀ M k h)
def twoCellSide (L κ t : ℕ) : ℕ := 2 * L ^ (κ - t)
instance (L κ t : ℕ) [NeZero L] : NeZero (twoCellSide L κ t) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))⟩
end YangMills.Construction.SmallTorusCopies  end  end  namespace YangMills.Construction.SmallTorusCopies  open MeasureTheory
theorem levelSpacing_eq_pow_mul {L : ℕ} [NeZero L] (K t : ℕ) : levelSpacing L K t = (L : ℝ) ^ t * levelSpacing L K 0 := by rw [levelSpacing, levelSpacing, ← zpow_natCast, ← zpow_add₀ (show (L : ℝ) ≠ 0 by exact_mod_cast NeZero.ne L)]; congr 1; push_cast; ring
theorem levelSpacing_pos_aux {L : ℕ} [NeZero L] (K t : ℕ) : 0 < levelSpacing L K t := zpow_pos (show (0 : ℝ) < L by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) _
noncomputable section  open TorusFields WeightedResponses TestFunctions
private def gridPoint (a₀ : ℝ) (w : Fin 4 → ℤ) : EuclideanFourSpace := WithLp.toLp 2 fun μ => a₀ / 2 * (w μ : ℝ)
private def symCoords {n : ℕ} (u : TorusSite n) : Fin 4 → ℤ := fun μ => (u μ).valMinAbs
private def reflectSite {n : ℕ} (M : ℕ) (k : Fin 4 → ℕ) (d : TorusSite n) : TorusSite n := fun μ => (-1 : ZMod n) ^ k μ * (d μ - 2 * (M : ZMod n) * (k μ : ZMod n))
private theorem reflectedPoint_eq_gridPoint {m : ℕ} (a₀ : ℝ) (M : ℕ) (k : Fin 4 → ℕ) (p : TorusPlaquette m) : reflectedPoint a₀ M k p = gridPoint a₀ (symCoords (reflectSite M k (doubledBarycentre p))) := rfl
private theorem supDist_reflectSite {n : ℕ} (M : ℕ) (k : Fin 4 → ℕ) (d d' : TorusSite n) : supDist (reflectSite M k d) (reflectSite M k d') = supDist d d' := by unfold supDist; refine Finset.sup_congr rfl fun μ _ => ?_; rw [(show reflectSite M k d μ - reflectSite M k d' μ = (-1 : ZMod n) ^ k μ * (d μ - d' μ) by simp only [reflectSite]; ring)]; rcases neg_one_pow_eq_or (ZMod n) (k μ) with s | s; · { rw [s, one_mul] }; · { rw [s, neg_one_mul, ZMod.natAbs_valMinAbs_neg] }
private theorem shortest_step_lands {M : ℕ} (u u' : ZMod (2 * (2 * M))) (hM : 0 < M) (hu : |u.valMinAbs| < (M : ℤ)) : u.valMinAbs + (u' - u).valMinAbs = u'.valMinAbs ∨ ((M : ℤ) ≤ |u'.valMinAbs| ∧ (M : ℤ) ≤ |u.valMinAbs + (u' - u).valMinAbs|) := by
  have : NeZero (2 * (2 * M)) := ⟨by omega⟩; have hdvd : ((2 * (2 * M) : ℕ) : ℤ) ∣ (u.valMinAbs + (u' - u).valMinAbs - u'.valMinAbs) := (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; ring); refine or_iff_not_imp_left.mpr fun h => ?_; have hfar := le_of_not_gt fun hlt => h (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt)); obtain ⟨h1, h2⟩ := (show (u' - u).valMinAbs.natAbs ≤ 2 * (2 * M) / 2 from ZMod.natAbs_valMinAbs_le _), (show u'.valMinAbs.natAbs ≤ 2 * (2 * M) / 2 from ZMod.natAbs_valMinAbs_le _); simp only [Int.abs_eq_natAbs] at hu hfar ⊢; omega
private theorem source_eq_zero_of_far {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ} (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ) (ha : 0 < a₀) (hl : l = M * a₀) {w : Fin 4 → ℤ} {μ : Fin 4} (hw : (M : ℤ) ≤ |w μ|) : f (gridPoint a₀ w) = 0 := by by_contra hne; have hface := hf.away_from_faces _ hne μ; have e : |(gridPoint a₀ w) μ| = a₀ / 2 * |(w μ : ℝ)| := (by simp only [gridPoint, PiLp.toLp_apply, abs_mul]; rw [abs_of_pos (by positivity : 0 < a₀ / 2)]); have hw' : (M : ℝ) ≤ |(w μ : ℝ)| := (by exact_mod_cast hw); rw [e, hl] at hface; nlinarith
private theorem dist_gridPoint_add_le {a₀ : ℝ} (ha : 0 < a₀) (w δ : Fin 4 → ℤ) (T : ℕ) (hδ : ∀ μ, (δ μ).natAbs ≤ T) : dist (gridPoint a₀ w) (gridPoint a₀ (w + δ)) ≤ a₀ * T := by
  rw [EuclideanSpace.dist_eq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; have hcoord (μ : Fin 4) : dist ((gridPoint a₀ w) μ) ((gridPoint a₀ (w + δ)) μ) ^ 2 ≤ (a₀ / 2 * T) ^ 2 := by simp only [gridPoint, PiLp.toLp_apply, Pi.add_apply, Real.dist_eq, Int.cast_add, ← mul_sub, sub_add_cancel_left, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < a₀ / 2)]; have hT : |(δ μ : ℝ)| ≤ T := (by simpa only [Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le.mpr (hδ μ) : ((δ μ).natAbs : ℝ) ≤ T)); gcongr
  exact (Finset.sum_le_card_nsmul _ _ ((a₀ / 2 * T) ^ 2) (fun μ _ => hcoord μ)).trans_eq (by simp [nsmul_eq_mul]; ring)
private theorem abs_sub_le_of_ne_zero {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ} (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ) (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (u u' : TorusSite (2 * (2 * M))) (hne : f (gridPoint a₀ (symCoords u)) ≠ 0) : |f (gridPoint a₀ (symCoords u)) - f (gridPoint a₀ (symCoords u'))| ≤ Λ * (a₀ * supDist u' u) := by
  have hu (μ) : |symCoords u μ| < (M : ℤ) := Decidable.byContradiction fun hc => hne (source_eq_zero_of_far hf hρ ha hl (not_lt.mp hc)); set δ : Fin 4 → ℤ := fun μ => (u' μ - u μ).valMinAbs with hδdef; have hy : f (gridPoint a₀ (symCoords u + δ)) = f (gridPoint a₀ (symCoords u')) := by
    open Classical in refine if hall : ∀ μ, symCoords u μ + δ μ = symCoords u' μ then (by rw [(funext hall : symCoords u + δ = symCoords u')]) else ?_
    · obtain ⟨μ, hμ⟩ := not_forall.mp hall; rcases shortest_step_lands (u μ) (u' μ) hM (hu μ) with e | ⟨e1, e2⟩
      · { exact absurd e hμ }; · { rw [source_eq_zero_of_far hf hρ ha hl (w := symCoords u + δ) (μ := μ) e2, source_eq_zero_of_far hf hρ ha hl (w := symCoords u') (μ := μ) e1] }
  rw [← hy, ← Real.dist_eq]; refine (hf.lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_gridPoint_add_le ha _ _ _ fun μ => ?_) Λ.2); exact Finset.le_sup (f := fun i => ((u' i - u i).valMinAbs).natAbs) (Finset.mem_univ μ)
private theorem abs_sub_le_supDist {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ} (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ) (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (u u' : TorusSite (2 * (2 * M))) : |f (gridPoint a₀ (symCoords u)) - f (gridPoint a₀ (symCoords u'))| ≤ Λ * (a₀ * supDist u u') := by
  by_cases h1 : f (gridPoint a₀ (symCoords u)) = 0
  · open Classical in refine if h2 : f (gridPoint a₀ (symCoords u')) = 0 then (by rw [h1, h2, sub_zero, abs_zero]; positivity) else ?_
    · rw [abs_sub_comm]; exact abs_sub_le_of_ne_zero hf hρ ha hM hl u' u h2
  · have : NeZero (2 * (2 * M)) := ⟨by omega⟩; rw [TorusFields.supDist_comm]; exact abs_sub_le_of_ne_zero hf hρ ha hM hl u u' h1
private theorem weightNorm_reflectedWeight_le {m M : ℕ} (hm : m = 2 * M) (L t : ℕ) (hL : 0 < L) {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ) (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (hsp : (L : ℝ) ^ t * a₀ ≤ min 1 ρ) (k : Fin 4 → ℕ) : weightNorm L t (m := m) (reflectedWeight a₀ M k f) ≤ 2 * sourceNorm ρ H Λ := by
  subst hm; have hH : 0 ≤ H := (abs_nonneg _).trans (hf.abs_le 0); obtain ⟨hN, hN'⟩ := (show H ≤ sourceNorm ρ H Λ from le_max_left _ _), (show min 1 ρ * (Λ : ℝ) ≤ sourceNorm ρ H Λ from le_max_right _ _); have hN0 : 0 ≤ sourceNorm ρ H Λ := hH.trans hN; have hLt : (0 : ℝ) < (L : ℝ) ^ t := (by positivity); refine max_le ?_ ?_
  · refine Real.iSup_le (fun p => ?_) (by positivity); have := hf.abs_le (reflectedPoint a₀ M k p.1); simp only [reflectedWeight]; linarith
  · refine Real.iSup_le (fun pp => ?_) (by positivity); obtain ⟨⟨p, _⟩, ⟨p', _⟩⟩ := pp; simp only [reflectedWeight, barycentreDist]; rw [reflectedPoint_eq_gridPoint, reflectedPoint_eq_gridPoint]; have key := abs_sub_le_supDist hf hρ ha hM hl (reflectSite M k (doubledBarycentre p)) (reflectSite M k (doubledBarycentre p')); rw [supDist_reflectSite] at key; set T : ℕ := supDist (doubledBarycentre p) (doubledBarycentre p') with hT
    have hΛ := (mul_le_mul_of_nonneg_right hsp (show (0 : ℝ) ≤ Λ from Λ.2)).trans hN'
    refine div_le_of_le_mul₀ (by positivity) (by positivity) (key.trans ?_)
    rw [show 2 * sourceNorm ρ H Λ * ((T : ℝ) / (2 * (L : ℝ) ^ t)) = sourceNorm ρ H Λ * T / (L : ℝ) ^ t by field_simp, le_div_iff₀ hLt]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hΛ (Nat.cast_nonneg T))
theorem fineSide_twoCellSide (L κ t : ℕ) (ht : t ≤ κ) : fineSide L t (twoCellSide L κ t) = 2 * L ^ κ := by rw [fineSide_eq, twoCellSide, mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
theorem reflectedWeightNormBound (L : ℕ) [NeZero L] (K κ t : ℕ) (ρ H : ℝ) (Λ : NNReal) (f : EuclideanFourSpace → ℝ) (htκ : t ≤ κ) (hρ : 0 < ρ) (hf : IsLocalizedSource (cellLength L K κ) ρ H Λ f) (hsp : levelSpacing L K t ≤ min 1 ρ) (k : Fin 4 → Fin 2) : weightNorm L t (m := fineSide L t (twoCellSide L κ t)) (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (k μ : ℕ)) f) ≤ 2 * sourceNorm ρ H Λ := by obtain ⟨hL, ha, hm⟩ := (Nat.pos_of_ne_zero (NeZero.ne L) : 0 < L), (levelSpacing_pos_aux K 0 : 0 < levelSpacing L K 0), fineSide_twoCellSide L κ t htκ; exact weightNorm_reflectedWeight_le hm L t hL hf hρ ha (pow_pos hL κ) (by simp [cellLength]) (by rwa [levelSpacing_eq_pow_mul K t] at hsp) _
end  end YangMills.Construction.SmallTorusCopies  namespace YangMills.Construction.CellWindows  open TorusFields TorusLumps
theorem thickening_subset {n : ℕ} [NeZero n] (m : ℕ) {X X' : Finset (TorusSite n)} (h : X ⊆ X') : thickening m X ⊆ thickening m X' := Finset.monotone_filter_right _ fun _ _ ⟨x, hx, hd⟩ => ⟨x, h hx, hd⟩
theorem coreBlocks_mono {n L : ℕ} [NeZero n] [NeZero L] (r : ℕ) {θ θ' : Finset (TorusSite (n * L))} (h : θ ⊆ θ') : coreBlocks L r θ ⊆ coreBlocks L r θ' := Finset.monotone_filter_right _ fun _ _ => Finset.Nonempty.mono (Finset.inter_subset_inter_left (thickening_subset _ h))
