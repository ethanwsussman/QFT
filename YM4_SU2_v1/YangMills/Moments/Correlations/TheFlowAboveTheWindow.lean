import YangMills.Expansion.Observables.WilsonWeightHasTheExpansionOfTheResponseProof
namespace YangMills.Construction.LevelTestFunctions
private theorem circleRep_add_mul_int (c : ℝ) (hc : 0 < c) (v : ℝ) (e : ℤ) :
    circleRep c (v + c * e) = circleRep c v := by
  unfold circleRep; rw [add_div, mul_div_cancel_left₀ _ hc.ne', round_add_intCast]
  push_cast; ring
theorem abs_circleRep (c v : ℝ) : |circleRep c v| = ‖(v : AddCircle c)‖ := by
  rw [circleRep, AddCircle.norm_eq, inv_mul_eq_div, mul_comm c]
private theorem abs_circleRep_eq_of_le (c : ℝ) (hc : 0 < c) (v : ℝ) (hv : |v| ≤ c / 2) :
    |circleRep c v| = |v| := by rwa [abs_circleRep, AddCircle.norm_coe_eq_abs_iff c hc.ne', abs_of_pos hc]
theorem circleRep_mul (c M : ℝ) (hc : 0 < c) (hM : 0 < M) (v : ℝ) : circleRep (c * M) (v * M) = circleRep c v * M := by
  have h : v * M / (c * M) = v / c := by field_simp
  unfold circleRep; rw [h]; ring
private theorem abs_circleRep_val_sub (N : ℕ) [NeZero N] (y y' : ZMod N) :
    |circleRep N ((y.val : ℝ) - (y'.val : ℝ))| = (((y - y').valMinAbs).natAbs : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set e : ℤ := (y - y').valMinAbs with he
  have hc : ((((y.val : ℤ) - (y'.val : ℤ)) : ℤ) : ZMod N) = ((e : ℤ) : ZMod N) := by
    rw [he, ZMod.coe_valMinAbs]; simp
  obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  have h1 : ((y.val : ℝ) - (y'.val : ℝ)) = (e : ℝ) + N * (-w : ℤ) := by
    have : (e : ℤ) - ((y.val : ℤ) - (y'.val : ℤ)) = (N : ℤ) * w := hw
    have h2 : ((e : ℝ)) - ((y.val : ℝ) - (y'.val : ℝ)) = (N : ℝ) * (w : ℝ) := by exact_mod_cast this
    push_cast; linarith
  rw [h1, circleRep_add_mul_int _ hN]
  suffices hb : |(e : ℝ)| ≤ (N : ℝ) / 2 by rw [abs_circleRep_eq_of_le _ hN _ hb, Nat.cast_natAbs, Int.cast_abs]
  · have h3 : e.natAbs ≤ N / 2 := ZMod.natAbs_valMinAbs_le _
    suffices h4 : ((e.natAbs : ℕ) : ℝ) ≤ (N : ℝ) / 2 by rwa [Nat.cast_natAbs, Int.cast_abs] at h4
    · have : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
      exact (by exact_mod_cast h3 : ((e.natAbs : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ)).trans this

theorem coe_circleRep (c v : ℝ) : (circleRep c v : AddCircle c) = (v : AddCircle c) := by
  rw [circleRep, mul_comm c, ← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, sub_zero]
private theorem abs_circleRep_le_abs (c v : ℝ) : |circleRep c v| ≤ |v| := by
  rw [abs_circleRep]; exact TorusMetric.addCircle_norm_coe_le_abs v

theorem abs_circleRep_le_half {c : ℝ} (hc : 0 < c) (v : ℝ) : |circleRep c v| ≤ c / 2 := by
  rw [abs_circleRep]; exact (AddCircle.norm_le_half_period c hc.ne').trans_eq (by rw [abs_of_pos hc])

/-- Two distinct lifts of a point are at least one period apart. -/
theorem period_le_abs_add {c u v : ℝ} (he : (u : AddCircle c) = (v : AddCircle c)) (hne : u ≠ v) : c ≤ |u| + |v| := by
  have hz : ((u - v : ℝ) : AddCircle c) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff c).mp hz; rw [zsmul_eq_mul] at hk
  have hk0 : k ≠ 0 := fun h => hne (sub_eq_zero.mp (by simpa [h] using hk.symm))
  exact ((TorusMetric.le_abs_intCast_mul_of_ne_zero c hk0).trans_eq (congrArg abs hk)).trans (abs_sub _ _)

/-- Lift the doubled barycentre to an integer before reducing modulo the torus. -/
def doubledCoordinate {m : ℕ} (p : TorusFields.TorusPlaquette m) (a : Fin 4) : ℤ :=
  ((2 * (p.1 a).val + (if a = p.2.1 then 1 else 0) + (if a = p.2.2 then 1 else 0) : ℕ) : ℤ)

theorem doubledCoordinate_cast {m : ℕ} (p : TorusFields.TorusPlaquette m) (a : Fin 4) :
    (doubledCoordinate p a : ZMod (2 * m)) = WeightedResponses.doubledBarycentre p a := by
  rw [doubledCoordinate, Int.cast_natCast]; rfl

theorem doubledCoordinate_real {m : ℕ} (p : TorusFields.TorusPlaquette m) (a : Fin 4) :
    (doubledCoordinate p a : ℝ) = 2 * barycenterCoord p a := by
  unfold doubledCoordinate barycenterCoord
  split_ifs <;> push_cast <;> ring

/-- An integer displacement on the doubled torus bounds the circle distance
to the barycentre, with the original scale restored. -/
theorem abs_sub_barycenter_le {m : ℕ} [NeZero m] (p : TorusFields.TorusPlaquette m) (a : Fin 4) {X δ : ℤ}
    (hcast : WeightedResponses.doubledBarycentre p a = ((X + δ : ℤ) : ZMod (2 * m))) :
    |circleRep m ((X : ℝ) / 2 - barycenterCoord p a)| ≤ |(δ : ℝ)| / 2 := by
  obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ((doubledCoordinate_cast p a).trans hcast)
  have hreal : (X : ℝ) + δ - doubledCoordinate p a = 2 * (m : ℝ) * w := by exact_mod_cast hw
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hsplit : (X : ℝ) / 2 - barycenterCoord p a = -(δ : ℝ) / 2 + m * (w : ℝ) := by
    linarith [doubledCoordinate_real p a]
  rw [hsplit, circleRep_add_mul_int _ hm]; refine (abs_circleRep_le_abs _ _).trans_eq ?_
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

open TorusFields TorusLumps
section
open WeightedResponses ResponseInTheExpansion TestFunctions
private theorem abs_circleRep_site_sub_barycenter_le {L t n : ℕ} [NeZero L] [NeZero n]
    (hL : Odd L) {y : TorusSite n} {p : TorusPlaquette (fineSide L t n)} (hp : IsPlaquetteAt L t y p) (a : Fin 4) :
    |circleRep (fineSide L t n) (((y a).val : ℝ) * (L : ℝ) ^ t - barycenterCoord p a)| ≤ (L : ℝ) ^ t / 2 := by
  obtain ⟨δ, hδ, hcast⟩ := SupportsSeparated.doubledBarycentre_offset hL hp a ((y a).val : ℤ) (by simp)
  have hx : ((y a).val : ℝ) * (L : ℝ) ^ t = ((2 * (L : ℤ) ^ t * (y a).val : ℤ) : ℝ) / 2 := by push_cast; ring
  rw [hx]
  exact (abs_sub_barycenter_le p a hcast).trans (div_le_div_of_nonneg_right (by exact_mod_cast hδ) (by norm_num))
private theorem supportSites_location {k L : ℕ} [NeZero L] {P : LevelData k}
    (hL : Odd L) {t : ℕ} (ht : t ≤ P.windowLevel) (i : Fin k) (y) (hy : y ∈ P.supportSites L t i) :
    ∃ z : TestFunctions.EuclideanFourSpace, P.fn i z ≠ 0 ∧ ∀ a : Fin 4,
      |circleRep (P.sideAt L t) (((y a).val : ℝ) - P.center a * (L : ℝ) ^ P.windowLevel / (L : ℝ) ^ t -
        (L : ℝ) ^ P.scaleLevel / (L : ℝ) ^ t * z a)| ≤ 1 / 2 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  simp only [LevelData.supportSites, weightSupportSites, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨p, hp, hne⟩ := hy
  refine ⟨WithLp.toLp 2 fun a => (L : ℝ) ^ P.windowLevel / (L : ℝ) ^ P.scaleLevel *
    circleRep (P.period L) (barycenterCoord p a / (L : ℝ) ^ P.windowLevel - P.center a), hne, fun a => ?_⟩
  let U := (L : ℝ) ^ t; let M := (L : ℝ) ^ P.windowLevel
  have hU : 0 < U := by unfold U; positivity
  have hN : 0 < (P.sideAt L t : ℝ) := by exact_mod_cast NeZero.pos _
  have hsize : (P.sideAt L t : ℝ) * U = (P.period L : ℝ) * M := by
    unfold LevelData.sideAt U M; push_cast; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
  let v := barycenterCoord p a / M - P.center a
  let c := (P.period L : ℝ); let k := round (v / c)
  have harg : ((y a).val : ℝ) - P.center a * M / U - (L : ℝ) ^ P.scaleLevel / U * (M / (L : ℝ) ^ P.scaleLevel *
    circleRep c v) = (((y a).val : ℝ) * U - barycenterCoord p a) / U + (P.sideAt L t : ℝ) * k := by
    have hM : 0 < M := by unfold M; positivity
    have hc : (P.sideAt L t : ℝ) = c * M / U := (eq_div_iff hU.ne').mpr hsize
    rw [show circleRep c v = v - c * k from rfl, hc]; unfold v
    field_simp
    <;> ring
  change |circleRep (P.sideAt L t) (((y a).val : ℝ) - P.center a * M / U -
    (L : ℝ) ^ P.scaleLevel / U * (M / (L : ℝ) ^ P.scaleLevel * circleRep c v))| ≤ 1 / 2
  rw [harg, circleRep_add_mul_int _ hN]
  have hscale := circleRep_mul _ _ hN hU ((((y a).val : ℝ) * U - barycenterCoord p a) / U)
  have hnear := abs_circleRep_site_sub_barycenter_le hL hp a
  have he : (fineSide L t (P.sideAt L t) : ℝ) = (P.sideAt L t : ℝ) * U := by
    rw [fineSide_eq]; push_cast; rfl
  rw [div_mul_cancel₀ _ hU.ne', ← he] at hscale
  rw [hscale, abs_mul, abs_of_pos hU] at hnear
  exact (mul_le_mul_iff_left₀ hU).mp (hnear.trans_eq (by unfold U; ring))
end

theorem supportSites_radius {k n : ℕ} [NeZero n] {R d : ℝ} {P : LevelData k} (hodd : Odd n) (hF : P.SupAdmissible n R d)
    {t : ℕ} (hts : t ≤ P.scaleLevel) (i : Fin k) (y) (hy : y ∈ P.supportSites n t i) :
    supDist y 0 ≤ ⌈1 + |R| * (n : ℝ) ^ (P.scaleLevel - t)⌉₊ := by
  let Z := (n : ℝ) ^ (P.scaleLevel - t)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hZ : 0 ≤ Z := by unfold Z; positivity
  obtain ⟨z, hz, hloc⟩ := supportSites_location (P := P) hodd (hts.trans hF.scaleLevel_le) i y hy
  refine (TorusFields.supDist_le_iff _ _ _).mpr fun a => ?_; have hε := hloc a
  have ratio : (n : ℝ) ^ P.scaleLevel / (n : ℝ) ^ t = Z := by
    unfold Z; rw [div_eq_iff (pow_ne_zero _ hn.ne'), ← pow_add, Nat.sub_add_cancel hts]
  simp only [hF.centered, Pi.zero_apply, zero_mul, zero_div, sub_zero, ratio] at hε
  have hz' : |Z * z a| ≤ |R| * Z := by
    rw [abs_mul, abs_of_nonneg hZ, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hF.isSupTestFamily.abs_coord_le i z
      (subset_tsupport _ hz) a).trans (le_abs_self _)) hZ
  have he : |circleRep (P.sideAt n t) ((y a).val : ℝ)| ≤ 1 / 2 + |R| * Z := by
    rw [abs_circleRep, ← sub_le_iff_le_add]; rw [abs_circleRep, AddCircle.coe_sub] at hε
    have hz'' := (abs_circleRep_le_abs (P.sideAt n t) (Z * z a)).trans hz'
    rw [abs_circleRep] at hz''; exact (sub_le_sub_left hz'' _).trans ((norm_sub_norm_le _ _).trans hε)
  refine (Nat.cast_le (α := ℝ)).mp ?_
  rw [Pi.zero_apply, ← abs_circleRep_val_sub, ZMod.val_zero, Nat.cast_zero, sub_zero]
  exact he.trans ((add_le_add (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl).trans (Nat.le_ceil _))

private theorem circle_distance_error {T x y u v c ε : ℝ} (hT : 0 < T)
    (hx : |circleRep T (x - c - u)| ≤ ε) (hy : |circleRep T (y - c - v)| ≤ ε) (huv : |u - v| ≤ T / 2) :
    |u - v| ≤ |circleRep T (x - y)| + (ε + ε) := by
  rw [← abs_circleRep_eq_of_le T hT _ huv, abs_circleRep, abs_circleRep, ← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, show u - v - (x - y) = (y - c - v) - (x - c - u) by ring, AddCircle.coe_sub]
  rw [abs_circleRep] at hx hy; exact (norm_sub_le _ _).trans (add_le_add hy hx)
theorem supportSites_dist {k L : ℕ} [NeZero L] {R d : ℝ} {P : LevelData k} (hL : Odd L) (hF : P.SupAdmissible L R d)
    {t : ℕ} (hts : t ≤ P.scaleLevel) (i j : Fin k) (hij : i ≠ j) (w) (hw : w ∈ P.supportSites L t i) (w') (hw' : w' ∈
    P.supportSites L t j) : d / 2 * (L : ℝ) ^ (P.scaleLevel - t) - 1 ≤ (TorusFields.supDist w w' : ℝ) := by
  have ht := hts.trans hF.scaleLevel_le
  obtain ⟨z, hz, hzc⟩ := supportSites_location (P := P) hL ht i w hw
  obtain ⟨z', hz', hzc'⟩ := supportSites_location (P := P) hL ht j w' hw'
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hT : (0 : ℝ) < P.sideAt L t := by exact_mod_cast NeZero.pos _
  have hzt : z ∈ tsupport (P.fn i) := subset_tsupport _ hz
  have hzt' : z' ∈ tsupport (P.fn j) := subset_tsupport _ hz'
  have hzb := hF.isSupTestFamily.abs_coord_le i z hzt
  have hzb' := hF.isSupTestFamily.abs_coord_le j z' hzt'
  let S := (L : ℝ) ^ P.scaleLevel
  let U := (L : ℝ) ^ t
  have hU : 0 < U := by unfold U; positivity
  have hρ : 0 < S / U := by unfold S; positivity
  rw [sub_le_iff_le_add, pow_sub₀ _ hLpos.ne' hts, ← div_eq_mul_inv]
  have hsmall : S / U * (2 * R) ≤ (P.sideAt L t : ℝ) / 2 := by
    have hsize : (P.sideAt L t : ℝ) * U = (P.period L : ℝ) * (L : ℝ) ^ P.windowLevel := by
      unfold LevelData.sideAt U; push_cast; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
    rw [div_mul_eq_mul_div, div_le_iff₀ hU, div_mul_eq_mul_div, hsize]; unfold S
    linarith [hF.support_small, show 0 ≤ (P.period L : ℝ) * (L : ℝ) ^ P.windowLevel by positivity]
  have hdiff (a) : |z a - z' a| ≤ 2 * R := by linarith [abs_sub (z a) (z' a), hzb a, hzb' a]
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin 4 => |z a - z' a|)
  have hgap : d / 2 ≤ |z a - z' a| := by
    rw [ha]; have h := hF.isSupTestFamily.le_supDist i j hij z hzt z' hzt'
    have hnon := abs_nonneg (z a - z' a); rw [ha] at hnon
    exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans (half_le_self hnon)
  have hsmall' : |S / U * z a - S / U * z' a| ≤ (P.sideAt L t : ℝ) / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hρ]; exact (mul_le_mul_of_nonneg_left (hdiff a) hρ.le).trans hsmall
  have h := circle_distance_error hT (hzc a) (hzc' a) hsmall'
  rw [abs_circleRep_val_sub _ (w a) (w' a), ← mul_sub, abs_mul, abs_of_pos hρ, mul_comm (S / U)] at h
  have htd : (((w a - w' a).valMinAbs).natAbs : ℝ) ≤ (supDist w w' : ℝ) := by
    exact_mod_cast ((supDist_le_iff _ _ _).mp le_rfl a : ((w a - w' a).valMinAbs).natAbs ≤ supDist w w')
  exact (mul_le_mul_of_nonneg_right hgap hρ.le).trans (h.trans (add_le_add htd (by norm_num)))
end YangMills.Construction.LevelTestFunctions
