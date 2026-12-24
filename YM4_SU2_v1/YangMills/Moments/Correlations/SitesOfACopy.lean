import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
import YangMills.Expansion.Observables.SupportsStayApart
import YangMills.Foundations.CountingLatticePoints
namespace YangMills.Construction.SmallTorusCopies
open TorusFields WeightedResponses
private theorem two_mul_le_abs_of_reflected_coords {N M : ℕ} (hN : (N : ℤ) = 4 * (M : ℤ)) (i i' : Fin 2)
    (hii : i ≠ i') (x x' : ZMod N) {δ : ℝ}
    (hx : |((((-1 : ZMod N) ^ (i : ℕ) * (x - 2 * (M : ZMod N) * ((i : ℕ) : ZMod N))).valMinAbs : ℤ) : ℝ)| ≤ (M : ℝ) - δ)
    (hx' : |((((-1 : ZMod N) ^ (i' : ℕ) * (x' - 2 * (M : ZMod N) * ((i' : ℕ) : ZMod N))).valMinAbs : ℤ) : ℝ)| ≤ (M : ℝ) - δ)
    {e : ℤ} (he : x' = x + ((e : ℤ) : ZMod N)) : 2 * δ ≤ |(e : ℝ)| := by
  generalize hvv : ((-1 : ZMod N) ^ (i : ℕ) * (x - 2 * (M : ZMod N) * ((i : ℕ) : ZMod N))).valMinAbs = v at hx
  generalize hvv' : ((-1 : ZMod N) ^ (i' : ℕ) * (x' - 2 * (M : ZMod N) * ((i' : ℕ) : ZMod N))).valMinAbs = v' at hx'
  -- The two representatives and the signed displacement add to an odd half-period.
  let w : ℤ := (-1) ^ (i : ℕ) * e + v + v'
  have hw : (w : ZMod N) = ((2 * (M : ℤ) : ℤ) : ZMod N) := by
    unfold w; rw [← hvv, ← hvv']
    push_cast; simp only [ZMod.coe_valMinAbs, he]
    fin_cases i <;> fin_cases i' <;> simp at hii ⊢ <;> ring
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hw; rw [hN] at hj
  have hlow : 2 * (M : ℤ) ≤ |w| := by
    rw [show w = 2 * (M : ℤ) * (1 - 2 * j) by linarith, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (M : ℤ))]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs (by omega))
  have hu : 2 * (M : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast hlow
  have htri := (abs_add_le ((-1 : ℝ) ^ (i : ℕ) * e + v) (v' : ℝ)).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at htri
  unfold w at hu; push_cast at hu; linarith
private theorem abs_coord_le_of_inside_cell {M : ℕ} {a₀ ρ : ℝ} {v : ℤ} (ha : 0 < a₀)
    (hin : |a₀ / 2 * (v : ℝ)| + ρ ≤ (M : ℝ) * a₀ / 2) : |(v : ℝ)| ≤ (M : ℝ) - 2 * ρ / a₀ := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < a₀ / 2)] at hin
  have h2 : 2 * ρ / a₀ * a₀ = 2 * ρ := by field_simp
  refine le_of_mul_le_mul_right ?_ ha; rw [sub_mul, h2]; linarith
theorem reflectedSupportsSeparated_holds (L : ℕ) [NeZero L] (hL : Odd L) (K κ t : ℕ)
    (ρ H : ℝ) (Λ : NNReal) (w : TestFunctions.EuclideanFourSpace → ℝ) (htκ : t ≤ κ)
    (hsrc : IsLocalizedSource (cellLength L K κ) ρ H Λ w) (r r' : Fin 4 → Fin 2) (hrr : r ≠ r') :
    ∀ Y ∈ TorusLumps.thickening 2 (ResponseInTheExpansion.weightSupportSites L t (twoCellSide L κ t)
        (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (r μ : ℕ)) w)),
    ∀ Y' ∈ TorusLumps.thickening 2 (ResponseInTheExpansion.weightSupportSites L t (twoCellSide L κ t)
        (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (r' μ : ℕ)) w)),
      2 * (ρ / levelSpacing L K t) - 6 ≤ (supDist Y Y' : ℝ) := fun Y hY Y' hY' => by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have ha₀ : 0 < levelSpacing L K 0 := zpow_pos hLpos _
  have hat := (levelSpacing_eq_pow_mul (L := L) K t).trans (mul_comm _ _)
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hrr
  have hN : ((2 * fineSide L t (twoCellSide L κ t) : ℕ) : ℤ) = 4 * ((L ^ κ : ℕ) : ℤ) := by
    rw [fineSide_twoCellSide L κ t htκ]; push_cast; ring
  have hcell (c : Fin 4 → ℕ) (p : TorusPlaquette (fineSide L t (twoCellSide L κ t)))
      (hp : reflectedWeight (levelSpacing L K 0) (L ^ κ) c w p ≠ 0) :
      |((((-1 : ZMod (2 * fineSide L t (twoCellSide L κ t))) ^ c μ * (doubledBarycentre p μ -
        2 * ((L ^ κ : ℕ) : ZMod (2 * fineSide L t (twoCellSide L κ t))) *
          (c μ : ZMod (2 * fineSide L t (twoCellSide L κ t))))).valMinAbs : ℤ) : ℝ)| ≤
        ((L ^ κ : ℕ) : ℝ) - 2 * ρ / levelSpacing L K 0 := by
    refine abs_coord_le_of_inside_cell ha₀ ?_
    conv_rhs => rw [Nat.cast_pow]
    simpa only [reflectedPoint, PiLp.toLp_apply, cellLength] using
      hsrc.away_from_faces (reflectedPoint (levelSpacing L K 0) (L ^ κ) c p) hp μ
  have hap : SupportsSeparated L t (2 * (ρ / levelSpacing L K t))
      (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (r μ : ℕ)) w :
        PlaquetteWeight (fineSide L t (twoCellSide L κ t)))
      (reflectedWeight (levelSpacing L K 0) (L ^ κ) (fun μ => (r' μ : ℕ)) w) := fun p p' hp hp' => by
    obtain ⟨e, he, hb⟩ := exists_offset_of_supDist (doubledBarycentre p.1) (doubledBarycentre p'.1)
    have hd : doubledBarycentre p'.1 μ = doubledBarycentre p.1 μ + ((e μ : ℤ) : ZMod _) := by
      simpa [siteOfInt] using congrFun he μ
    have hgap := two_mul_le_abs_of_reflected_coords hN (r μ) (r' μ) hμ (doubledBarycentre p.1 μ)
      (doubledBarycentre p'.1 μ) (hcell (fun i => (r i : ℕ)) p.1 hp) (hcell (fun i => (r' i : ℕ)) p'.1 hp') hd
    have hbR : |(e μ : ℝ)| ≤ (supDist (doubledBarycentre p.1) (doubledBarycentre p'.1) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hb μ
    rw [barycentreDist, le_div_iff₀ (by positivity), hat]
    suffices hval : 2 * (ρ / (levelSpacing L K 0 * (L : ℝ) ^ t)) * (2 * (L : ℝ) ^ t) =
        2 * (2 * ρ / levelSpacing L K 0) from le_of_eq_of_le hval (hgap.trans hbR)
    field_simp
  have hfin := ResponseInTheExpansion.supportsSeparatedAtLowerLevels_holds L hL t t
    (twoCellSide L κ t) le_rfl _ _ _ hap Y hY Y' hY'
  simp only [Nat.sub_self, pow_zero, mul_one] at hfin
  exact (sub_le_sub_left (by norm_num : (5 : ℝ) ≤ 6) _).trans hfin
open TorusLumps ResponseInTheExpansion TestFunctions

/-- Lift each supported site into the reflected box in the integer lattice.
The period in the barycentre equation is exactly twice the fine side, so
changing the lift by a whole coarse period absorbs it. -/
theorem reflectedWeightSupport_holds (L : ℕ) [NeZero L] (hL : Odd L) (K t n : ℕ) [NeZero n] (M : ℕ) (ρ : ℝ)
    (h : EuclideanFourSpace → ℝ) (hc : ∃ c, ∀ x, h x ≠ 0 → dist x c ≤ ρ) (h3 : 3 * levelSpacing L K t ≤ ρ)
    (k : Fin 4 → ℕ) : ((weightSupportSites L t n (reflectedWeight (levelSpacing L K 0) M k h)).card : ℝ) ≤
    81 * (ρ / levelSpacing L K t) ^ 4 := by
  classical
  obtain ⟨c, hc⟩ := hc
  let a := levelSpacing L K t; let a₀ := levelSpacing L K 0
  change 3 * a ≤ ρ at h3
  have ha : 0 < a := levelSpacing_pos_aux K t; have hρ : 0 < ρ := by linarith
  have ha₀ : 0 < a₀ := levelSpacing_pos_aux K 0
  let S := weightSupportSites L t n (reflectedWeight a₀ M k h)
  let centre (i : Fin 4) := (-1 : ℝ) ^ k i * c i + a₀ * M * k i
  have lift_site (y : TorusSite n) (hy : y ∈ S) (i : Fin 4) :
      ∃ w : ℤ, (w : ZMod n) = y i ∧ |a * (w : ℝ) - centre i| ≤ ρ + a / 2 := by
    obtain ⟨p, hp, hne⟩ := (Finset.mem_filter.mp hy).2
    let Y := (y i).valMinAbs
    obtain ⟨δ, hδ, hd⟩ := SupportsSeparated.doubledBarycentre_offset hL hp i Y (ZMod.coe_valMinAbs _)
    let sg := (-1 : ℤ) ^ k i
    let E := ((-1 : ZMod (2 * fineSide L t n)) ^ k i *
      (doubledBarycentre p i - 2 * (M : ZMod (2 * fineSide L t n)) * k i)).valMinAbs
    have hdvd : ((2 * fineSide L t n : ℕ) : ℤ) ∣ sg * E + 2 * (M : ℤ) * k i - (2 * (L : ℤ) ^ t * Y + δ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← hd]; unfold sg E
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        Int.cast_ofNat, ZMod.coe_valMinAbs]
      rw [← mul_assoc, ← mul_pow]; simp
    obtain ⟨u, hu⟩ := hdvd
    let w := Y + (n : ℤ) * u
    have he : sg * E + 2 * (M : ℤ) * k i = 2 * (L : ℤ) ^ t * w + δ := by
      rw [fineSide_eq] at hu; push_cast at hu
      unfold w; linear_combination hu
    refine ⟨w, by simp [w, Y], ?_⟩
    have hc' : |a₀ / 2 * (E : ℝ) - c i| ≤ ρ :=
      by
        rw [← Real.dist_eq]; exact (PiLp.dist_apply_le (reflectedPoint a₀ M k p) c i).trans (hc _ hne)
    have ht : a = (L : ℝ) ^ t * a₀ := levelSpacing_eq_pow_mul K t
    have eq : a * (w : ℝ) - centre i = (sg : ℝ) * (a₀ / 2 * E - c i) - a₀ / 2 * δ := by
      have he' := congrArg (Int.cast : ℤ → ℝ) he
      unfold centre sg; unfold sg at he'; push_cast at he' ⊢
      rw [ht]; linear_combination -(a₀ / 2) * he'
    rw [eq]; refine (abs_sub _ _).trans (add_le_add (by simpa [abs_mul, sg] using hc') ?_)
    rw [abs_mul, abs_of_pos (by positivity : 0 < a₀ / 2), ht]
    linarith [mul_le_mul_of_nonneg_left (show |(δ : ℝ)| ≤ (L : ℝ) ^ t by exact_mod_cast hδ) ha₀.le]
  choose! word hword hbox using lift_site
  have hinj : Set.InjOn word (S : Set (TorusSite n)) := fun y hy z hz e => funext fun i => by
    rw [← hword y hy i, ← hword z hz i, e]
  have hcard := (finite_ncard_le_of_lattice_box word hinj ha (show 0 ≤ ρ + a / 2 by linarith) centre hbox).2
  rw [Set.ncard_coe_finset] at hcard
  have hwidth : 2 * (ρ + a / 2) / a + 1 ≤ 3 * (ρ / a) := by
    rw [← mul_div_assoc, ← le_sub_iff_add_le, div_sub_one ha.ne', div_le_div_iff_of_pos_right ha]; linarith
  exact hcard.trans ((pow_le_pow_left₀ (by positivity) hwidth 4).trans_eq (by ring))
end YangMills.Construction.SmallTorusCopies
