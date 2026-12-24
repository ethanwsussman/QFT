import YangMills.Expansion.Correlations.SixteenPointsDefs
import YangMills.Response.Observables.TorusBoundOfTheFlow
import YangMills.Polymers.CouplingAtTheLastCoveredScale
namespace YangMills.Construction.SmallTorusCopies
open MeasureTheory
def couplingAtRadiusLevelStatement : Prop := ResponseInTheExpansion.HoldsOnParameterFamilies fun Tb y =>
    ∀ Ξ : ℝ, y + 2 * Tb.B ≤ Ξ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (K : ℕ) (ρ : ℝ), IsAdmissibleFlow
    (Tb.stepParameters y) Ξ β K → 0 < ρ → ∀ t ≤ K, ¬ FitsAtLevel (Tb.stepParameters y) β K ρ t →
    rangeAtLevel (Tb.stepParameters y) β t ^ 4 ≤ C * Real.exp (TorusBound.logPos (1 / ρ) ^ ((1 : ℝ) / 20))

def reflectedMeanWithoutLevelStatement : Prop :=
  ∀ (β a₀ : ℝ) (M : ℕ) [NeZero M] (l ρ H : ℝ) (Λ : NNReal) (h : TestFunctions.EuclideanFourSpace → ℝ),
    0 < a₀ → 0 < ρ → IsLocalizedSource l ρ H Λ h → ∀ z : TorusFields.TorusSite (2 * M),
      |reflectedProductMean β a₀ M 2 z h 0| ≤ (2 * 5 ^ 4 * (1 + (ρ / a₀) ^ 4) * sourceNorm ρ H Λ) ^ 16

theorem levelSpacing_eq_pow_mul {L : ℕ} [NeZero L] (K t : ℕ) : levelSpacing L K t = (L : ℝ) ^ t * levelSpacing L K 0 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [levelSpacing, levelSpacing, ← zpow_natCast, ← zpow_add₀ hL]; congr 1
  push_cast; ring
theorem levelSpacing_pos_aux {L : ℕ} [NeZero L] (K t : ℕ) : 0 < levelSpacing L K t :=
  zpow_pos (show (0 : ℝ) < L by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) _

noncomputable section
open TorusFields WeightedResponses TestFunctions
private def gridPoint (a₀ : ℝ) (w : Fin 4 → ℤ) : EuclideanFourSpace := WithLp.toLp 2 fun μ => a₀ / 2 * (w μ : ℝ)
private def symCoords {n : ℕ} (u : TorusSite n) : Fin 4 → ℤ := fun μ => (u μ).valMinAbs
private def reflectSite {n : ℕ} (M : ℕ) (k : Fin 4 → ℕ) (d : TorusSite n) : TorusSite n := fun μ =>
  (-1 : ZMod n) ^ k μ * (d μ - 2 * (M : ZMod n) * (k μ : ZMod n))
private theorem reflectedPoint_eq_gridPoint {m : ℕ} (a₀ : ℝ) (M : ℕ) (k : Fin 4 → ℕ) (p : TorusPlaquette m) :
    reflectedPoint a₀ M k p = gridPoint a₀ (symCoords (reflectSite M k (doubledBarycentre p))) := rfl
private theorem supDist_reflectSite {n : ℕ} (M : ℕ) (k : Fin 4 → ℕ) (d d' : TorusSite n) :
    supDist (reflectSite M k d) (reflectSite M k d') = supDist d d' := by
  unfold supDist; refine Finset.sup_congr rfl fun μ _ => ?_
  have e : reflectSite M k d μ - reflectSite M k d' μ = (-1 : ZMod n) ^ k μ * (d μ - d' μ) := by
    simp only [reflectSite]; ring
  rw [e]; rcases neg_one_pow_eq_or (ZMod n) (k μ) with s | s
  · rw [s, one_mul]
  · rw [s, neg_one_mul, ZMod.natAbs_valMinAbs_neg]
private theorem shortest_step_lands {M : ℕ} (u u' : ZMod (2 * (2 * M))) (hM : 0 < M) (hu : |u.valMinAbs| < (M : ℤ)) :
    u.valMinAbs + (u' - u).valMinAbs = u'.valMinAbs ∨
      ((M : ℤ) ≤ |u'.valMinAbs| ∧ (M : ℤ) ≤ |u.valMinAbs + (u' - u).valMinAbs|) := by
  have : NeZero (2 * (2 * M)) := ⟨by omega⟩
  have hdvd : ((2 * (2 * M) : ℕ) : ℤ) ∣ (u.valMinAbs + (u' - u).valMinAbs - u'.valMinAbs) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; ring
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hfar := le_of_not_gt fun hlt => h (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt))
  have h1 : (u' - u).valMinAbs.natAbs ≤ 2 * (2 * M) / 2 := ZMod.natAbs_valMinAbs_le _
  have h2 : u'.valMinAbs.natAbs ≤ 2 * (2 * M) / 2 := ZMod.natAbs_valMinAbs_le _
  simp only [Int.abs_eq_natAbs] at hu hfar ⊢; omega
private theorem source_eq_zero_of_far {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ}
    (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ)
    (ha : 0 < a₀) (hl : l = M * a₀) {w : Fin 4 → ℤ} {μ : Fin 4} (hw : (M : ℤ) ≤ |w μ|) : f (gridPoint a₀ w) = 0 := by
  by_contra hne; have hface := hf.away_from_faces _ hne μ
  have e : |(gridPoint a₀ w) μ| = a₀ / 2 * |(w μ : ℝ)| := by
    simp only [gridPoint, PiLp.toLp_apply, abs_mul]; rw [abs_of_pos (by positivity : 0 < a₀ / 2)]
  have hw' : (M : ℝ) ≤ |(w μ : ℝ)| := by exact_mod_cast hw
  rw [e, hl] at hface; nlinarith
private theorem dist_gridPoint_add_le {a₀ : ℝ} (ha : 0 < a₀) (w δ : Fin 4 → ℤ) (T : ℕ) (hδ : ∀ μ, (δ μ).natAbs ≤ T) :
    dist (gridPoint a₀ w) (gridPoint a₀ (w + δ)) ≤ a₀ * T := by
  rw [EuclideanSpace.dist_eq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcoord (μ : Fin 4) : dist ((gridPoint a₀ w) μ) ((gridPoint a₀ (w + δ)) μ) ^ 2 ≤ (a₀ / 2 * T) ^ 2 := by
    simp only [gridPoint, PiLp.toLp_apply, Pi.add_apply, Real.dist_eq, Int.cast_add, ← mul_sub,
      sub_add_cancel_left, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < a₀ / 2)]
    have hT : |(δ μ : ℝ)| ≤ T := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le.mpr (hδ μ) : ((δ μ).natAbs : ℝ) ≤ T)
    gcongr
  calc ∑ μ : Fin 4, dist ((gridPoint a₀ w) μ) ((gridPoint a₀ (w + δ)) μ) ^ 2
      ≤ ∑ _μ : Fin 4, (a₀ / 2 * T) ^ 2 := Finset.sum_le_sum fun μ _ => hcoord μ
    _ = (a₀ * T) ^ 2 := by simp; ring
private theorem abs_sub_le_of_ne_zero {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ}
    (hf : IsLocalizedSource l ρ H Λ f)
    (hρ : 0 < ρ) (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (u u' : TorusSite (2 * (2 * M)))
    (hne : f (gridPoint a₀ (symCoords u)) ≠ 0) :
    |f (gridPoint a₀ (symCoords u)) - f (gridPoint a₀ (symCoords u'))| ≤ Λ * (a₀ * supDist u' u) := by
  have hu (μ) : |symCoords u μ| < (M : ℤ) := Decidable.byContradiction fun hc => hne (source_eq_zero_of_far hf hρ ha hl (not_lt.mp hc))
  set δ : Fin 4 → ℤ := fun μ => (u' μ - u μ).valMinAbs with hδdef
  have hy : f (gridPoint a₀ (symCoords u + δ)) = f (gridPoint a₀ (symCoords u')) := by
    by_cases hall : ∀ μ, symCoords u μ + δ μ = symCoords u' μ
    · rw [(funext hall : symCoords u + δ = symCoords u')]
    · obtain ⟨μ, hμ⟩ := not_forall.mp hall; rcases shortest_step_lands (u μ) (u' μ) hM (hu μ) with e | ⟨e1, e2⟩
      · exact absurd e hμ
      · rw [source_eq_zero_of_far hf hρ ha hl (w := symCoords u + δ) (μ := μ) e2,
          source_eq_zero_of_far hf hρ ha hl (w := symCoords u') (μ := μ) e1]
  rw [← hy, ← Real.dist_eq]; refine (hf.lipschitz.dist_le_mul _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (dist_gridPoint_add_le ha _ _ _ fun μ => ?_) Λ.2
  exact Finset.le_sup (f := fun i => ((u' i - u i).valMinAbs).natAbs) (Finset.mem_univ μ)
private theorem abs_sub_le_supDist {l ρ H a₀ : ℝ} {Λ : NNReal} {f : EuclideanFourSpace → ℝ} {M : ℕ}
    (hf : IsLocalizedSource l ρ H Λ f)
    (hρ : 0 < ρ) (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (u u' : TorusSite (2 * (2 * M))) :
    |f (gridPoint a₀ (symCoords u)) - f (gridPoint a₀ (symCoords u'))| ≤ Λ * (a₀ * supDist u u') := by
  by_cases h1 : f (gridPoint a₀ (symCoords u)) = 0
  · by_cases h2 : f (gridPoint a₀ (symCoords u')) = 0
    · rw [h1, h2, sub_zero, abs_zero]; positivity
    · rw [abs_sub_comm]; exact abs_sub_le_of_ne_zero hf hρ ha hM hl u' u h2
  · have : NeZero (2 * (2 * M)) := ⟨by omega⟩
    rw [TorusFields.supDist_comm]; exact abs_sub_le_of_ne_zero hf hρ ha hM hl u u' h1
private theorem weightNorm_reflectedWeight_le {m M : ℕ} (hm : m = 2 * M) (L t : ℕ) (hL : 0 < L) {l ρ H a₀ : ℝ}
    {Λ : NNReal} {f : EuclideanFourSpace → ℝ} (hf : IsLocalizedSource l ρ H Λ f) (hρ : 0 < ρ)
    (ha : 0 < a₀) (hM : 0 < M) (hl : l = M * a₀) (hsp : (L : ℝ) ^ t * a₀ ≤ min 1 ρ) (k : Fin 4 → ℕ) :
    weightNorm L t (m := m) (reflectedWeight a₀ M k f) ≤ 2 * sourceNorm ρ H Λ := by
  subst hm; have hH : 0 ≤ H := (abs_nonneg _).trans (hf.abs_le 0)
  have hN : H ≤ sourceNorm ρ H Λ := le_max_left _ _
  have hN' : min 1 ρ * (Λ : ℝ) ≤ sourceNorm ρ H Λ := le_max_right _ _
  have hN0 : 0 ≤ sourceNorm ρ H Λ := hH.trans hN
  have hLt : (0 : ℝ) < (L : ℝ) ^ t := by positivity
  refine max_le ?_ ?_
  · refine Real.iSup_le (fun p => ?_) (by positivity)
    have := hf.abs_le (reflectedPoint a₀ M k p.1)
    simp only [reflectedWeight]; linarith
  · refine Real.iSup_le (fun pp => ?_) (by positivity); obtain ⟨⟨p, _⟩, ⟨p', _⟩⟩ := pp
    simp only [reflectedWeight, barycentreDist]; rw [reflectedPoint_eq_gridPoint, reflectedPoint_eq_gridPoint]
    have key := abs_sub_le_supDist hf hρ ha hM hl (reflectSite M k (doubledBarycentre p))
      (reflectSite M k (doubledBarycentre p'))
    rw [supDist_reflectSite] at key
    set T : ℕ := supDist (doubledBarycentre p) (doubledBarycentre p') with hT
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_div, div_zero]; positivity
    · have hTr : (0 : ℝ) < T := by exact_mod_cast h0
      refine (div_le_iff₀ (by positivity)).mpr (key.trans ?_); have hΛ : (0 : ℝ) ≤ Λ := Λ.2
      have : (Λ : ℝ) * ((L : ℝ) ^ t * a₀) ≤ sourceNorm ρ H Λ := by
        calc (Λ : ℝ) * ((L : ℝ) ^ t * a₀) ≤ Λ * min 1 ρ := mul_le_mul_of_nonneg_left hsp hΛ
          _ = min 1 ρ * Λ := mul_comm _ _
          _ ≤ _ := hN'
      have e : 2 * sourceNorm ρ H Λ * ((T : ℝ) / (2 * (L : ℝ) ^ t)) = sourceNorm ρ H Λ * T / (L : ℝ) ^ t := by
        field_simp
      rw [e, le_div_iff₀ hLt]
      exact le_of_eq_of_le (b := (Λ * ((L : ℝ) ^ t * a₀)) * T) (by ring) (mul_le_mul_of_nonneg_right this hTr.le)
theorem fineSide_twoCellSide (L κ t : ℕ) (ht : t ≤ κ) : fineSide L t (twoCellSide L κ t) = 2 * L ^ κ := by
  rw [fineSide_eq, twoCellSide, mul_assoc, ← pow_add, Nat.sub_add_cancel ht]

theorem reflectedWeightNormBound (L : ℕ) [NeZero L] (K κ t : ℕ) (ρ H : ℝ) (Λ : NNReal)
    (f : EuclideanFourSpace → ℝ) (htκ : t ≤ κ) (hρ : 0 < ρ) (hf : IsLocalizedSource (cellLength L K κ) ρ H Λ f)
    (hsp : levelSpacing L K t ≤ min 1 ρ) (k : Fin 4 → Fin 2) : weightNorm L t (m := fineSide L t (twoCellSide L κ t))
    (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (k μ : ℕ)) f) ≤ 2 * sourceNorm ρ H Λ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have ha : 0 < levelSpacing L K 0 := levelSpacing_pos_aux K 0
  have hm := fineSide_twoCellSide L κ t htκ
  refine weightNorm_reflectedWeight_le hm L t hL hf hρ ha (pow_pos hL κ) ?_ (by rwa [levelSpacing_eq_pow_mul K t] at hsp) _
  simp [cellLength]
end
end YangMills.Construction.SmallTorusCopies

namespace YangMills.Construction.SmallTorusCopies
open TorusLumps StepReturn ResponseInTheExpansion
theorem expansionCoupling_of_returns {p : StepParameters} (hret : ExpansionReturnsAt p) {t : ℕ} {x : ℝ}
    {D : TorusFunctional} (hx : p.y₁ ≤ x) (hD : HasExpansion p t x D) :
    HasExpansion p (t + 1) (expansionCoupling p t x D) (kernelImage p x D) ∧ |expansionCoupling p t x D - x| ≤ 2 * p.B ∧
      ∀ (x' : ℝ) (f : LocalDensity), ColdExpansion p (t + 1) x' (kernelImage p x D) f →
        x' = expansionCoupling p t x D := by
  obtain ⟨x', ⟨h1, h2⟩, h3⟩ := hret t x D hx hD
  have hex : ∃ x' : ℝ, HasExpansion p (t + 1) x' (kernelImage p x D) := ⟨x', h1⟩
  have hn : expansionCoupling p t x D = x' := by
    rw [expansionCoupling, dif_pos hex]
    obtain ⟨_, f, hf, _⟩ := hex.choose_spec; exact h3 _ f hf
  exact hn.symm ▸ ⟨h1, h2, h3⟩
theorem hasExpansion_couplingFlow {p : StepParameters} (hret : ExpansionReturnsAt p) {β : ℝ}
    (h0 : HasExpansion p 0 β (wilsonWeight β)) : ∀ t : ℕ, (∀ j < t, p.y₁ ≤ (couplingFlow p β j).1) →
      HasExpansion p t (couplingFlow p β t).1 (couplingFlow p β t).2 := fun t => by
  induction t with
  | zero => exact fun _ => h0
  | succ t ih =>
    exact fun hj => (expansionCoupling_of_returns hret (hj t (Nat.lt_succ_self t))
      (ih fun j hjt => hj j (Nat.lt_succ_of_lt hjt))).1
theorem couplingFlow_expansion_and_step_bound {p : StepParameters} (hret : ExpansionReturnsAt p) {β : ℝ}
    (h0 : HasExpansion p 0 β (wilsonWeight β)) (t : ℕ) (hfloor : ∀ j ≤ t, p.y₁ ≤ (couplingFlow p β j).1) :
    HasExpansion p t (couplingFlow p β t).1 (couplingFlow p β t).2 ∧
      |(couplingFlow p β (t + 1)).1 - (couplingFlow p β t).1| ≤ 2 * p.B := by
  have h := hasExpansion_couplingFlow hret h0 t fun j hj => hfloor j hj.le
  exact ⟨h, (expansionCoupling_of_returns hret (hfloor t le_rfl) h).2.1⟩
theorem couplingFlow_step_of_floor {p : StepParameters} (hret : ExpansionReturnsAt p)
    {β : ℝ} {K : ℕ} (hW : p.y₁ ≤ β → HasExpansion p 0 β (wilsonWeight β))
    (hf : ∀ j ≤ K, p.y₁ ≤ (couplingFlow p β j).1) :
    ∀ j < K, |(couplingFlow p β (j + 1)).1 - (couplingFlow p β j).1| ≤ 2 * p.B :=
  fun j hj => (couplingFlow_expansion_and_step_bound hret (hW (hf 0 (Nat.zero_le _))) j
    fun i hi => hf i (hi.trans hj.le)).2

private theorem one_add_rpow_le_exp {w : ℝ} (hw : 0 ≤ w) : (1 + w) ^ ((1 : ℝ) / 25) ≤ Real.exp (w ^ ((1 : ℝ) / 20)) := by
  have h1 : (1 + w) ^ ((1 : ℝ) / 25) ≤ (1 + w) ^ ((1 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : (1 + w) ^ ((1 : ℝ) / 20) ≤ (1 : ℝ) ^ ((1 : ℝ) / 20) + w ^ ((1 : ℝ) / 20) :=
    Real.rpow_add_le_add_rpow zero_le_one hw (by norm_num) (by norm_num)
  rw [Real.one_rpow] at h2; linarith [Real.add_one_le_exp (w ^ ((1 : ℝ) / 20))]
theorem couplingAtRadiusLevel : couplingAtRadiusLevelStatement := by
  unfold couplingAtRadiusLevelStatement HoldsOnParameterFamilies
  refine @fun a _ => ⟨3, fun _ => 1, 0, fun _ => one_pos, ?_⟩
  intro L _ _ T _ _ hT _ _ _ _; refine ⟨T.floorMin, fun y hy hret hw Ξ _ => ?_⟩
  obtain ⟨C, hC, bound⟩ := RadiusBound.coupling_bound (T.stepParameters y) Ξ (2 ^ 11) (hT.fits y hy) (by norm_num)
  refine ⟨16 * C ^ ((1 : ℝ) / 25), by positivity, fun β K ρ hd hρ t ht hn => ?_⟩
  have step := couplingFlow_step_of_floor hret (hw β) hd.coupling_ge
  have hx := (bound β K hd.coupling_ge hd.coupling_le step ρ hρ).2 t ht hn
  have hx1 := (hT.fits y hy).y₁_ge.trans (hd.coupling_ge t ht)
  have hw : 0 ≤ TorusBound.logPos (1 / ρ) := le_max_right _ _
  refine (clusterRange_fourth_power_le hx1).trans ?_; rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (zero_le_one.trans hx1) hx (by norm_num)).trans ?_) (by norm_num)
  rw [Real.mul_rpow hC (by positivity)]; exact mul_le_mul_of_nonneg_left (one_add_rpow_le_exp hw) (by positivity)
end YangMills.Construction.SmallTorusCopies
