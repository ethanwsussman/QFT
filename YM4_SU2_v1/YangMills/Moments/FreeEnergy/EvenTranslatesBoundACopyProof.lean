import YangMills.Moments.Correlations.CopiesAboutASiteProof
import YangMills.Polymers.Contours.HaarOfFieldsIsKept
import YangMills.Expansion.FreeEnergy.ChessboardOnABareGrid
import YangMills.Flow.QuaternionWilsonMeasure
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ChessboardGrids
open TorusFields WeightedResponses
variable {N : ℕ}
private def reflectionIsometry (g : MirrorGrid) (k : ℕ) (τ : Fin 4 → Bool) : TorusIsometry where
  axisPerm := 1
  axisSign := fun i => if τ i then -1 else 1
  offset := fun i => if τ i then 2 * g.offset i + 2 * (g.side : ℤ) * k + 1 else 0
  axisSign_unit := fun i => by by_cases h : τ i <;> simp [h]
theorem measurable_fieldTranslate (u : TorusSite N) :
    Measurable (TorusFields.translate u : TorusField N → TorusField N) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (measurable_pi_apply (x + u))
private theorem integral_reflectField (hH : FieldHaar.HaarInvariantUnderSymmetries) [NeZero N] (β : ℝ)
    (g : MirrorGrid) (k : ℕ) (τ : Fin 4 → Bool) (G : TorusField N → ℝ) :
    ∫ U, G ((reflectionIsometry g k τ).pullField U) ∂(wilsonLaw β N) = ∫ U, G U ∂(wilsonLaw β N) := by
  obtain ⟨Ψ, hΨ, hc⟩ := (hH N).2 (reflectionIsometry g k τ)
  have he := TorusIsometry.measurableEmbedding_of_transports hΨ.measurable hc
  have hw := SmallTorusCopies.measurePreserving_wilsonLaw β hΨ he (fun U => wilsonAction_of_transports (hc U))
  rw [← hw.integral_comp he]
  exact integral_congr_ae (ae_of_all _ fun U => congrArg G (TorusIsometry.pullField_of_transports (hc U)))

private def cellOf (τ : Fin 4 → Bool) (e : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => 2 * e i + (τ i).toNat
private theorem cellParity_cellOf (τ : Fin 4 → Bool) (e : Fin 4 → ℕ) :
    MirrorGrid.cellParity (cellOf τ e) = τ := funext fun i => by
  cases h : τ i <;> simp [MirrorGrid.cellParity, cellOf, h]
private theorem prod_cellIndices (g : MirrorGrid) {k : ℕ} (h1 : N / g.side = 2 * k)
    (h2 : N / (2 * g.side) = k) (f : (Fin 4 → ℕ) → ℝ) :
    ∏ c ∈ g.cellIndices N, f c = ∏ τ : Fin 4 → Bool, ∏ e ∈ g.evenTranslations N, f (cellOf τ e) := by
  rw [← Finset.prod_product' Finset.univ (g.evenTranslations N) (fun τ e => f (cellOf τ e))]
  have hinv (c : Fin 4 → ℕ) : cellOf (MirrorGrid.cellParity c) (fun i => c i / 2) = c := funext fun i => by
    rcases Nat.mod_two_eq_zero_or_one (c i) with h | h <;> simp [cellOf, MirrorGrid.cellParity, h] <;> omega
  let splitCell : (Fin 4 → ℕ) ≃ (Fin 4 → Bool) × (Fin 4 → ℕ) :=
    { toFun := fun c => (MirrorGrid.cellParity c, fun i => c i / 2)
      invFun := fun x => cellOf x.1 x.2
      left_inv := hinv
      right_inv := by
        rintro ⟨τ, e⟩; refine Prod.ext (cellParity_cellOf τ e) (funext fun i => ?_)
        cases h : τ i <;> simp [cellOf, h]
        omega }
  refine Finset.prod_equiv splitCell (fun c => ?_) (fun c _ => congrArg f (hinv c).symm)
  simp only [splitCell, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_univ, true_and,
    MirrorGrid.cellIndices, MirrorGrid.evenTranslations, Fintype.mem_piFinset, Finset.mem_range, h1, h2]
  exact forall_congr' fun i => by omega
-- Read the odd cells in reverse order. Every copy of a fixed parity
-- becomes an even translate of one reflection, without boundary cases.
private theorem copies_of_cellParity (g : MirrorGrid) {k : ℕ} (h2 : N / (2 * g.side) = k)
    (F : TorusField N → ℝ) (τ : Fin 4 → Bool) (U : TorusField N) :
    ∏ e ∈ g.evenTranslations N, g.cellCopy F (cellOf τ e) U = ∏ e ∈ g.evenTranslations N,
        F (TorusFields.translate (siteOfInt fun i => 2 * (g.side : ℤ) * (e i : ℤ)) ((reflectionIsometry g k τ).pullField U)) := by
  let rev (e : Fin 4 → ℕ) (i : Fin 4) := if τ i then k - 1 - e i else e i
  have hmem (e : Fin 4 → ℕ) : e ∈ g.evenTranslations N ↔ ∀ i, e i < k := by
    simp only [MirrorGrid.evenTranslations, Fintype.mem_piFinset, Finset.mem_range, h2]
  have hm (e) (he : e ∈ g.evenTranslations N) : rev e ∈ g.evenTranslations N := (hmem _).mpr fun i => by
    have := (hmem _).mp he i; unfold rev
    split <;> omega
  have hi (e) (he : e ∈ g.evenTranslations N) : rev (rev e) = e := funext fun i => by
    have := (hmem _).mp he i; unfold rev
    split <;> omega
  refine Finset.prod_nbij' rev rev hm hm hi hi fun e he => ?_
  have hmap (x : TorusSite N) : (g.copyIsometry (cellOf τ e)).mapSite x = (reflectionIsometry g k τ).mapSite
        (x + siteOfInt fun i => 2 * (g.side : ℤ) * (rev e i : ℤ)) := funext fun i => by
    have hi := (hmem _).mp he i
    simp only [TorusIsometry.mapSite, MirrorGrid.copyIsometry, reflectionIsometry, cellParity_cellOf,
      Equiv.Perm.coe_one, id_eq, Pi.add_apply, siteOfInt]
    cases hτ : τ i <;> simp [cellOf, rev, hτ, Nat.cast_sub (show e i ≤ k - 1 by omega),
      Nat.cast_sub (show 1 ≤ k by omega)] <;> ring
  have hsign (i) : (g.copyIsometry (cellOf τ e)).axisSign i = (reflectionIsometry g k τ).axisSign i := by
    simp only [MirrorGrid.copyIsometry, reflectionIsometry, cellParity_cellOf]
  refine congrArg F (funext fun x => funext fun i => ?_)
  simp only [TorusFields.translate, TorusIsometry.pullField, hmap, hsign]; rfl
theorem evenTranslatesBound_holds (hH : FieldHaar.HaarInvariantUnderSymmetries) : evenTranslatesBoundStatement := by
  rintro N _ β g hl ⟨k, hN⟩ F hF hBound hNonneg
  have := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := N) β; obtain ⟨C, hC⟩ := hBound
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => NeZero.ne N (by simp [hN, hk])
  have hNk : 2 * g.side * k = N := hN.symm
  have h1 : N / g.side = 2 * k := by rw [← hNk, mul_comm 2 g.side, mul_assoc]; exact Nat.mul_div_cancel_left _ hl
  have h2 : N / (2 * g.side) = k := hNk ▸ Nat.mul_div_cancel_left _ (by omega)
  have hcard : (g.cellIndices N).card ≠ 0 := by
    refine Finset.card_ne_zero_of_mem (a := fun _ => 0) ?_
    simp only [MirrorGrid.cellIndices, Fintype.mem_piFinset, Finset.mem_range, h1]
    intro _; omega
  set a : (Fin 4 → ℕ) → TorusSite N := fun e => siteOfInt fun i => 2 * (g.side : ℤ) * (e i : ℤ) with ha
  set Y : TorusField N → ℝ := fun U => ∏ e ∈ g.evenTranslations N, F (TorusFields.translate (a e) U) ^ 16 with hY
  have hFs (u : TorusSite N) : Measurable fun U => F (TorusFields.translate u U) :=
    hF.comp (measurable_fieldTranslate u)
  have hYm : Measurable Y := Finset.measurable_fun_prod _ fun e _ => (hFs (a e)).pow_const 16
  have hYi (τ : Fin 4 → Bool) : Integrable (fun U => Y ((reflectionIsometry g k τ).pullField U)) (wilsonLaw β N) := by
    refine Integrable.of_bound (hYm.comp ((reflectionIsometry g k τ).measurable_pullField)).aestronglyMeasurable
      (∏ _e ∈ g.evenTranslations N, C ^ 16) (ae_of_all _ fun U => ?_)
    rw [hY, Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 16
  have hI1 (U) : 0 ≤ ∏ c ∈ g.cellIndices N, g.cellCopy F c U := Finset.prod_nonneg fun _ _ => hNonneg _
  have hnorm : g.chessboardNorm β N F ^ (g.cellIndices N).card =
      ∫ U, ∏ c ∈ g.cellIndices N, g.cellCopy F c U ∂(wilsonLaw β N) := by
    rw [MirrorGrid.chessboardNorm, one_div]; exact Real.rpow_inv_natCast_pow (integral_nonneg hI1) hcard
  have hcard16 : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
  have hpt (U) : ∏ c ∈ g.cellIndices N, g.cellCopy F c U ≤
      ∑ τ : Fin 4 → Bool, ((16 : ℕ) : ℝ)⁻¹ * Y ((reflectionIsometry g k τ).pullField U) := by
    rw [prod_cellIndices g h1 h2]; simp only [copies_of_cellParity g h2 F]
    refine (FiniteProductMoments.prod_le_mean_pow_card (ι := Fin 4 → Bool) Finset.univ
      Finset.univ_nonempty _ (fun _ _ => Finset.prod_nonneg fun _ _ => hNonneg _)).trans_eq ?_
    rw [hcard16]; exact Finset.sum_congr rfl fun τ _ => by simp only [hY, Finset.prod_pow, ha]
  rw [hnorm]
  calc ∫ U, ∏ c ∈ g.cellIndices N, g.cellCopy F c U ∂(wilsonLaw β N)
      ≤ ∫ U, ∑ τ : Fin 4 → Bool, ((16 : ℕ) : ℝ)⁻¹ * Y ((reflectionIsometry g k τ).pullField U) ∂(wilsonLaw β N) :=
        integral_mono_of_nonneg (ae_of_all _ hI1) (integrable_finsetSum _ fun τ _ => (hYi τ).const_mul _)
          (ae_of_all _ hpt)
    _ = ∑ _τ : Fin 4 → Bool, ((16 : ℕ) : ℝ)⁻¹ * ∫ U, Y U ∂(wilsonLaw β N) := by
        rw [integral_finsetSum _ fun τ _ => (hYi τ).const_mul _]; refine Finset.sum_congr rfl fun τ _ => ?_
        rw [integral_const_mul, integral_reflectField hH β g k τ Y]
    _ = ∫ U, Y U ∂(wilsonLaw β N) := by rw [Finset.sum_const, hcard16, nsmul_eq_mul, ← mul_assoc]; norm_num
private theorem two_mul_le_natAbs_valMinAbs {N l D : ℕ} [NeZero N] (hN : N = 2 * l * D)
    {d : ℤ} (hd0 : d ≠ 0) (hd : |d| < D) : 2 * l ≤ (((2 * (l : ℤ) * d : ℤ) : ZMod N).valMinAbs).natAbs := by
  set t : ℤ := ((2 * (l : ℤ) * d : ℤ) : ZMod N).valMinAbs with ht
  have hcast : ((t : ℤ) : ZMod N) = ((2 * (l : ℤ) * d : ℤ) : ZMod N) := ht.symm ▸ ZMod.coe_valMinAbs _
  have hdvd : (N : ℤ) ∣ t - 2 * (l : ℤ) * d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm |> fun h => by
    simpa using h
  obtain ⟨k, hk⟩ := hdvd; rw [hN] at hk; push_cast at hk
  have hne : d + (D : ℤ) * k ≠ 0 := fun he => by
    have hdiv : (D : ℤ) ∣ d := ⟨-k, by linarith⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.abs_eq_natAbs] at hd; omega
  rw [show t = 2 * (l : ℤ) * (d + (D : ℤ) * k) by linarith, Int.natAbs_mul]
  simpa [Int.natAbs_mul] using Nat.le_mul_of_pos_right (2 * l) (Int.natAbs_pos.mpr hne)
theorem evenTranslations_separated {n l D : ℕ} [NeZero n] (hnD : n = 2 * l * D) (hl : 0 < l)
    (G : ChessboardGrids.MirrorGrid) (hG : G.side = l) (site : (Fin 4 → ℕ) → TorusFields.TorusSite n)
    (hsite : ∀ e e' i, site e i - site e' i = ((2 * (l : ℤ) * ((e i : ℤ) - (e' i : ℤ)) : ℤ) : ZMod n))
    (e e' : Fin 4 → ℕ) (he : e ∈ G.evenTranslations n) (he' : e' ∈ G.evenTranslations n) (hne : e ≠ e') :
    2 * l ≤ TorusFields.supDist (site e) (site e') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hD : n / (2 * G.side) = D := by rw [hG, hnD]; exact Nat.mul_div_cancel_left _ (by omega)
  have h1 : e i < D := by
    have := Fintype.mem_piFinset.mp he i; rwa [Finset.mem_range, hD] at this
  have h2 : e' i < D := by
    have := Fintype.mem_piFinset.mp he' i; rwa [Finset.mem_range, hD] at this
  have hd0 : (e i : ℤ) - (e' i : ℤ) ≠ 0 := fun h => by apply hi; omega
  have hd : |(e i : ℤ) - (e' i : ℤ)| < D := abs_lt.mpr (by omega)
  have hfar := two_mul_le_natAbs_valMinAbs hnD hd0 hd; rw [← hsite] at hfar
  exact le_trans hfar (Finset.le_sup (f := fun i => ((site e i - site e' i).valMinAbs).natAbs) (Finset.mem_univ i))

theorem injOn_evenTranslations_of_sep {n : ℕ} [NeZero n] {g : MirrorGrid} (hs : 0 < g.side)
    {site : (Fin 4 → ℕ) → TorusSite n} (hsep : ∀ e ∈ g.evenTranslations n, ∀ e' ∈ g.evenTranslations n,
    e ≠ e' → 2 * g.side ≤ supDist (site e) (site e')) : Set.InjOn site (g.evenTranslations n : Set (Fin 4 → ℕ)) := by
  intro e he e' he' heq
  by_contra hneq; have h := hsep e he e' he' hneq
  rw [heq, show supDist (site e') (site e') = 0 by simp [supDist]] at h; omega

theorem cellSites_supDist_lt_side {n : ℕ} [NeZero n] {g : MirrorGrid} (hs : 0 < g.side) {c : Fin 4 → ℕ}
    {x y : TorusSite n} (hx : x ∈ g.cellSites n c) (hy : y ∈ g.cellSites n c) : supDist x y < g.side := by
  rw [supDist, Finset.sup_lt_iff hs]
  intro i _; let δ : ZMod n := ((g.offset i + 1 : ℤ) : ZMod n)
  let U : ℕ := (x i - δ).val; let V : ℕ := (y i - δ).val
  have hxDiv : U / g.side = c i := congrFun (Finset.mem_filter.mp hx).2 i
  have hyDiv : V / g.side = c i := congrFun (Finset.mem_filter.mp hy).2 i
  exact (distance_le_shifted_difference _ _ δ).trans_lt (natAbs_sub_lt_of_div_eq hs (hxDiv.trans hyDiv.symm))
end YangMills.Construction.ChessboardGrids
end
