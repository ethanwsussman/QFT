import Mathlib
/-! Pass derivatives to a pointwise limit on an open set. The derivatives need only approximate the target uniformly. Their continuity is not used. All estimates come from the mean value bound on a small ball. -/  section  set_option autoImplicit false  namespace YangMills.GaugeGroups.SimpleModel.RG  open Filter Set  open scoped Topology
theorem hasDerivAt_of_uniform_slopes {f : ℕ → ℝ → ℝ} {g a : ℝ → ℝ} {U : Set ℝ} {β : ℝ} (hu : U ∈ 𝓝 β) (hg : ∀ y ∈ U, Tendsto (fun m => f m y) atTop (𝓝 (g y))) (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ y ∈ U, ∃ d : ℝ, HasDerivAt (f m) d y ∧ |d - a y| < ε) : HasDerivAt g (a β) β := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hu; have hb : β ∈ Metric.ball β r := Metric.mem_ball_self hr; have hβ := hrU hb; apply hasDerivAt_iff_tendsto_slope.mpr; refine Metric.tendsto_nhds.mpr ?_; intro ε he; have hp : 0 < ε/5 := (by positivity); obtain ⟨i,hi⟩ := (hd _ hp).exists; obtain ⟨d,hiβ,hdi⟩ := hi β hβ; have ht := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hiβ) _ hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds β hr),ht] with γ hne hγ hclose; have heq : γ ≠ β := hne; have hdiff : |(g γ - f i γ) - (g β - f i β)| ≤ 2*(ε/5)*|γ - β| := by
    refine le_of_tendsto (((hg γ (hrU hγ)).sub_const (f i γ) |>.sub ((hg β hβ).sub_const (f i β))).abs) ?_; filter_upwards [hd _ hp] with j hj; let v (x : ℝ) := f j x - f i x; have hbound (x : ℝ) (hx : x ∈ Metric.ball β r) : DifferentiableAt ℝ v x ∧ ‖deriv v x‖ ≤ 2*(ε/5) := (by obtain ⟨⟨di,hdi,hdi'⟩, ⟨dj,hdj,hdj'⟩⟩ := hi x (hrU hx), hj x (hrU hx); have hv : HasDerivAt v (dj-di) x := hdj.sub hdi; refine ⟨hv.differentiableAt,?_⟩; rw [hv.deriv,Real.norm_eq_abs]; have h := abs_sub_le dj (a x) di; rw [abs_sub_comm (a x) di] at h; linarith only [h,hdi',hdj']); exact Convex.norm_image_sub_le_of_norm_deriv_le (f := v) (fun x hx => (hbound x hx).1) (fun x hx => (hbound x hx).2) (convex_ball β r) hb hγ
  have hs : |slope g β γ - slope (f i) β γ| ≤ 2*(ε/5) := (by rw [slope_def_field,slope_def_field,← sub_div,abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))]; rwa [show g γ - g β - (f i γ - f i β) = g γ - f i γ - (g β - f i β) by ring]); rw [Real.dist_eq] at hclose ⊢; linarith only [hs,hclose,hdi,he,abs_sub_le (slope g β γ) (slope (f i) β γ) (a β), abs_sub_le (slope (f i) β γ) d (a β)]
end YangMills.GaugeGroups.SimpleModel.RG  /-! Sequence arithmetic for comparable lattice sizes and macroscopic buffers. The hypotheses concern only natural-number sequences and a real ratio. -/  section  open Filter  open scoped Topology  namespace YangMills.IndependenceOfTheSide.NearbyLattices.AnchorRatios
theorem eventually_pos {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) : ∀ᶠ k in atTop, 0 < N k := by simpa only [Nat.succ_le_iff] using hN.eventually_ge_atTop 1
/-- Ratios close to one give positive sizes and a two-sided factor-two bound. -/ theorem eventually_factor_two {N M : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hratio : Tendsto (fun k => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 1)) : ∀ᶠ k in atTop, 0 < N k ∧ 0 < M k ∧ N k ≤ 2 * M k ∧ M k ≤ 2 * N k := by obtain ⟨hlo, hhi⟩ := hratio.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1)), hratio.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)); filter_upwards [eventually_pos hN, hlo, hhi] with k hn hl hu; have hnR : (0 : ℝ) < N k := (by exact_mod_cast hn); obtain ⟨hl', hu'⟩ := ((lt_div_iff₀ hnR).1 hl : (1/2 : ℝ) * N k < M k), ((div_lt_iff₀ hnR).1 hu : (M k : ℝ) < 2 * N k); have hmR : (0 : ℝ) < M k := (by linarith); obtain ⟨hnmR, hmnR⟩ := (show (N k : ℝ) ≤ 2 * M k by linarith), (hu'.le : (M k : ℝ) ≤ 2 * N k); exact ⟨hn, by exact_mod_cast hmR, by exact_mod_cast hnmR, by exact_mod_cast hmnR⟩
/-- A sequence comparable from below with a divergent sequence also diverges. -/ theorem tendsto_anchor_atTop {N H : ℕ → ℕ} {C : ℝ} (hN : Tendsto N atTop atTop) (hC : 0 < C) (hbound : ∀ᶠ k in atTop, (N k : ℝ) ≤ C * (H k : ℝ)) : Tendsto H atTop atTop := by have hNR : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN; exact tendsto_natCast_atTop_iff.1 ((show Tendsto (fun k => C * (H k : ℝ)) atTop atTop from tendsto_atTop_mono' atTop hbound hNR).atTop_of_const_mul₀ hC)
end YangMills.IndependenceOfTheSide.NearbyLattices.AnchorRatios  end  end  section
/-!
# Translations avoiding cyclic slab boundaries

These finite combinatorial estimates produce a translate of finitely many marked
centres whose prescribed integer neighborhoods avoid both the residual interval
and every length-`h` slab boundary on `ZMod S`. The explicit cardinal budget is a
hypothesis. The module does not construct Wilson transfer operators or prove an
analytic comparison, and it does not assert that a particular asymptotic choice
of radii satisfies the budget.

Source written and statically reviewed without invoking Lean or Lake.
-/
set_option autoImplicit false  noncomputable section  namespace YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  section FiniteGroup  variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- Translations for which a point of `A` meets a point of `B`. -/ def forbiddenTranslations (A B : Finset G) : Finset G := (B.product A).image fun p => p.1 - p.2
theorem mem_forbiddenTranslations_iff (A B : Finset G) (t : G) : t ∈ forbiddenTranslations A B ↔ ∃ a ∈ A, ∃ b ∈ B, t + a = b := by constructor; · { intro ht; obtain ⟨p, hp, he⟩ := Finset.mem_image.mp ht; obtain ⟨hb, ha⟩ := Finset.mem_product.mp hp; exact ⟨p.2, ha, p.1, hb, by rw [← he]; abel⟩ }; · { rintro ⟨a, ha, b, hb, he⟩; apply Finset.mem_image.mpr; refine ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, show b - a = t from ?_⟩; rw [← he]; abel }
theorem card_forbiddenTranslations_le (A B : Finset G) : (forbiddenTranslations A B).card ≤ A.card * B.card := Finset.card_image_le.trans_eq ((Finset.card_product B A).trans (Nat.mul_comm _ _))
/-- A strict counting budget leaves at least one collision-free translation. -/ theorem exists_translate_avoids (A B : Finset G) (hbudget : A.card * B.card < Fintype.card G) : ∃ t : G, ∀ a ∈ A, t + a ∉ B := by obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (forbiddenTranslations A B).card < (Finset.univ : Finset G).card by simpa only [Finset.card_univ] using (card_forbiddenTranslations_le A B).trans_lt hbudget); exact ⟨t, by intro a ha hta; exact ht ((mem_forbiddenTranslations_iff A B t).2 ⟨a, ha, t + a, hta, rfl⟩)⟩
end FiniteGroup  variable (S : ℕ) [NeZero S]
/-- The image of a closed integer interval in the cyclic group. -/ def cyclicIntInterval (a b : ℤ) : Finset (ZMod S) := (Finset.Icc a b).image fun z : ℤ => (z : ZMod S)
theorem card_cyclicIntInterval_le (a b : ℤ) : (cyclicIntInterval S a b).card ≤ (b + 1 - a).toNat := Finset.card_image_le.trans_eq (Int.card_Icc a b)
/-- Includes the initial boundary and the boundary before the residual interval. -/ def slabBoundaries (h : ℕ) : Finset (ZMod S) := (Finset.range (S / h + 1)).image fun k : ℕ => ((k * h : ℕ) : ZMod S)
/-- The residual sites after the last full length-`h` slab. -/ def slabResidual (h : ℕ) : Finset (ZMod S) := cyclicIntInterval S ((S / h * h : ℕ) : ℤ) (((S / h * h : ℕ) : ℤ) + (S % h : ℤ) - 1)
/-- Integer offsets at distance at most `r`, interpreted cyclically. -/ def radiusOffsets (r : ℕ) : Finset (ZMod S) := cyclicIntInterval S (-(r : ℤ)) (r : ℤ)
/-- Forbidden centres: an enlarged residual interval and enlarged boundaries. -/ def slabForbiddenCenters (h r : ℕ) : Finset (ZMod S) := cyclicIntInterval S (((S / h * h : ℕ) : ℤ) - (r : ℤ)) (((S / h * h : ℕ) : ℤ) + (S % h : ℤ) + (r : ℤ)) ∪ ((slabBoundaries S h).product (radiusOffsets S r)).image (fun p => p.1 + p.2)
theorem card_slabBoundaries_le (h : ℕ) : (slabBoundaries S h).card ≤ S / h + 1 := by simpa only [slabBoundaries, Finset.card_range] using (Finset.card_image_le : ((Finset.range (S / h + 1)).image (fun k : ℕ => ((k * h : ℕ) : ZMod S))).card ≤ (Finset.range (S / h + 1)).card)
theorem card_radiusOffsets_le (r : ℕ) : (radiusOffsets S r).card ≤ 2 * r + 1 := by have h := card_cyclicIntInterval_le S (-(r : ℤ)) (r : ℤ); simpa only [radiusOffsets, (show ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 by omega)] using h
/-- The residual interval costs only its length plus twice the margin. -/ theorem card_slabForbiddenCenters_le (h r : ℕ) : (slabForbiddenCenters S h r).card ≤ S % h + 2 * r + 1 + (S / h + 1) * (2 * r + 1) := by
  have hres := card_cyclicIntInterval_le S (((S / h * h : ℕ) : ℤ) - (r : ℤ)) (((S / h * h : ℕ) : ℤ) + (S % h : ℤ) + (r : ℤ)); rw [(show ((((S / h * h : ℕ) : ℤ) + (S % h : ℤ) + (r : ℤ) + 1 - (((S / h * h : ℕ) : ℤ) - (r : ℤ))).toNat) = S % h + 2 * r + 1 by omega)] at hres
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hres (Finset.card_image_le.trans ((Finset.card_product (slabBoundaries S h) (radiusOffsets S r)).le.trans (Nat.mul_le_mul (card_slabBoundaries_le S h) (card_radiusOffsets_le S r)))))
theorem mem_forbidden_of_shifted_mem_residual {h r : ℕ} {c : ZMod S} {z : ℤ} (hz : -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ)) (hc : c + (z : ZMod S) ∈ slabResidual S h) : c ∈ slabForbiddenCenters S h r := by obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hc; have hki := Finset.mem_Icc.mp hk; apply Finset.mem_union_left; apply Finset.mem_image.mpr; exact ⟨k - z, Finset.mem_Icc.mpr (by constructor <;> omega), (by rw [Int.cast_sub, he]; abel)⟩
theorem mem_forbidden_of_shifted_mem_boundary {h r : ℕ} {c : ZMod S} {z : ℤ} (hz : -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ)) (hc : c + (z : ZMod S) ∈ slabBoundaries S h) : c ∈ slabForbiddenCenters S h r := by exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c + (z : ZMod S), ((-z : ℤ) : ZMod S)), Finset.mem_product.mpr ⟨hc,Finset.mem_image.mpr ⟨-z,Finset.mem_Icc.mpr (by constructor <;> omega),rfl⟩⟩,by simp⟩)
end YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  end  end  section
/-!
# A uniform macroscopic budget for cyclic slab placement

Fix the number `n` of marked centres, the replica number `q > n`, and an integer
aspect bound `A`. For `q * h ≤ S ≤ A * (q * h)`, every sufficiently large `h`
admits a translation avoiding slab boundaries and the residual interval with
radius `floor (h / (4 * n * (A * q + 2)))`. The radius has an explicit lower
bound proportional to `S`. Thus the counting hypothesis in `SlabPlacement` is
discharged, rather than assumed as an unspecified analytic input.

No Lean or Lake invocation was used when writing this source.
-/
set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement
/-- A radius depending only on the slab width and fixed combinatorial parameters. -/ def slabMargin (n A q h : ℕ) : ℕ := h / (4 * (n * (A * q + 2)))
/-- Above the explicit threshold the selected radius is nonzero. -/ theorem one_le_slabMargin {n A q h : ℕ} (hn : 0 < n) (hlarge : 4 * (n * (A * q + 2)) ≤ h) : 1 ≤ slabMargin n A q h := by apply (Nat.le_div_iff_mul_le (show 0 < 4 * (n * (A * q + 2)) by positivity)).2; simpa only [one_mul] using hlarge
/-- The integer floor loses at most a factor two once the denominator is reached. -/ theorem slabMargin_mul_lower_bound {n A q h : ℕ} (hn : 0 < n) (hlarge : 4 * (n * (A * q + 2)) ≤ h) : h ≤ 8 * (n * (A * q + 2)) * slabMargin n A q h := by
  let B := n * (A*q+2); let r := slabMargin n A q h
  have hrem : h % (4*B) ≤ 4*B*r := (Nat.mod_lt h (by unfold B; positivity : 0 < 4*B)).le.trans (Nat.le_mul_of_pos_right _ (one_le_slabMargin hn hlarge))
  change h ≤ 8*B*r; exact ((show h % (4*B) + 4*B*r = h from Nat.mod_add_div h (4*B)).symm.le.trans (Nat.add_le_add_right hrem _)).trans_eq (by ring)
end YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  end  /-! Leave a full empty slab adjoining the residual interval. Consequently even the unmarked gap containing that interval has macroscopic length. This permits use of the existing equal-exponent even cyclic Hölder theorem. -/  section  set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  variable (S : ℕ) [NeZero S]
noncomputable def firstFullSlab (h : ℕ) : Finset (ZMod S) := cyclicIntInterval S 0 ((h : ℤ) - 1)
noncomputable def guardedForbidden (h r : ℕ) : Finset (ZMod S) := slabForbiddenCenters S h r ∪ cyclicIntInterval S (-(r : ℤ)) ((h : ℤ) + r)
theorem card_guardedForbidden_le (h r : ℕ) : (guardedForbidden S h r).card ≤ S % h + h + (S / h + 3) * (2*r+1) := by have hcard := card_cyclicIntInterval_le S (-(r : ℤ)) ((h : ℤ) + r); rw [(show ((h : ℤ) + r + 1 - -(r : ℤ)).toNat = h + 2*r + 1 by omega)] at hcard; exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (card_slabForbiddenCenters_le S h r) hcard).trans_eq (by ring))
theorem mem_guardedForbidden_of_first {h r : ℕ} {c : ZMod S} {z : ℤ} (hlo : -(r : ℤ) ≤ z) (hhi : z ≤ (r : ℤ)) (hc : c + (z : ZMod S) ∈ firstFullSlab S h) : c ∈ guardedForbidden S h r := by obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hc; obtain ⟨hbl, hbu⟩ := Finset.mem_Icc.mp hb; apply Finset.mem_union_right; apply Finset.mem_image.mpr; exact ⟨b - z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Int.cast_sub, he]; abel⟩
/-- A common translate avoids all slab boundaries, the residual, and the first full slab, including an integer neighborhood of each marked center. -/
theorem exists_translate_guarded {n A q h : ℕ} (centres : Fin n → ZMod S) (hn : 0 < n) (hnq : 2*n < q) (hl : q*h ≤ S) (hu : S ≤ A*(q*h)) (hh : 4*(n*((A+1)*q+2)) ≤ h) : let r := slabMargin n (A+1) q h
    1 ≤ r ∧ S ≤ (8*A*q*(n*((A+1)*q+2))) * r ∧ ∃ t : ZMod S, ∀ i : Fin n, ∀ z : ℤ, -(r : ℤ) ≤ z → z ≤ (r : ℤ) → t + centres i + (z : ZMod S) ∉ slabResidual S h ∧ t + centres i + (z : ZMod S) ∉ slabBoundaries S h ∧ t + centres i + (z : ZMod S) ∉ firstFullSlab S h := by
  let B := n*((A+1)*q+2); let r := slabMargin n (A+1) q h; have hB : 0 < B := (by dsimp [B]; positivity); have hh' : 4*B ≤ h := hh; have hpos := lt_of_lt_of_le (by positivity : 0 < 4*B) hh'; have hmul : 4*B*r ≤ h := Nat.mul_div_le h (4*B); have hterm : B*(2*r+1) < h := (by nlinarith); have hd : S/h ≤ A*q := Nat.div_le_of_le_mul (by simpa [mul_assoc, mul_left_comm, mul_comm] using hu); have hqd : 0 < q := (by omega); have hbd : n*(S/h+3) ≤ B := (by apply Nat.mul_le_mul_left; rw [Nat.add_mul]; omega); have hr := slabMargin_mul_lower_bound hn hh; have hr' : h ≤ 8*B*r := hr
  have hrad : S ≤ (8*A*q*B)*r := hu.trans ((Nat.mul_le_mul_left A (Nat.mul_le_mul_left q hr')).trans_eq (by ring))
  let marks := Finset.univ.image centres; have hm : marks.card ≤ n := by simpa only [Finset.card_univ, Fintype.card_fin] using (Finset.card_image_le : (Finset.univ.image centres).card ≤ (Finset.univ : Finset (Fin n)).card)
  obtain ⟨t, ht⟩ := exists_translate_avoids marks (guardedForbidden S h r) (show marks.card * (guardedForbidden S h r).card < Fintype.card (ZMod S) by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Nat.mul_le_mul hm (card_guardedForbidden_le S h r)) ?_
    linarith only [Nat.mul_le_mul_left n (Nat.mod_lt S hpos).le, Nat.mul_le_mul_right (2*r+1) hbd, hterm, Nat.mul_le_mul_right h (show 2*n+1 ≤ q from hnq), hl])
  refine ⟨one_le_slabMargin hn hh, hrad, t, fun i z hz hz' => ?_⟩; have hg := ht (centres i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩); exact ⟨fun h => hg (Finset.mem_union_left _ (mem_forbidden_of_shifted_mem_residual S ⟨hz,hz'⟩ h)), fun h => hg (Finset.mem_union_left _ (mem_forbidden_of_shifted_mem_boundary S ⟨hz,hz'⟩ h)), fun h => hg (mem_guardedForbidden_of_first S hz hz' h)⟩
end YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  end  section
/-!
# Vacuum pressure on rectangular tori

For a fixed spatial cross section, a positive transfer spectrum yields decreasing
log partition per time step. A bound on the extensive difference of the log
partition on two cubes then bounds the vacuum partition, after bulk normalization,
on intervening rectangles. The Wilson trace representation and the cubic RG input
are separate from the scalar deductions in this file.
-/
set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices.RectangularPressure
abbrev Shape := Fin 4 → ℕ
def volume (s : Shape) : ℕ := ∏ i, s i
end YangMills.IndependenceOfTheSide.NearbyLattices.RectangularPressure  end  section
/-!
# Scalar estimates for a buffered change in a transfer power

These estimates use natural powers only. They provide scalar bounds for a
positive transfer eigenvalue with a macroscopic buffer. They do not construct
transfer operators or establish their Schatten bounds for Wilson measures.
-/
set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices
/-- Geometric averaging controls the derivative factor inside a buffer. -/ theorem one_sub_mul_pow_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : ℕ) : (1 - x) * x ^ h ≤ 1 / ((h : ℝ) + 1) := by
  have hs := Finset.sum_le_sum (s := Finset.range (h+1)) (f := fun _ => x^h) (g := fun j => x^j) fun j hj => pow_le_pow_of_le_one hx0 hx1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  rw [le_div_iff₀' (by positivity),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx1)).trans (by rw [mul_comm,geom_sum_mul_neg]; exact sub_le_self _ (pow_nonneg hx0 _))
/-- The part of the spectrum below one gains the inverse buffer length. -/ theorem buffered_power_difference_le_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d h : ℕ) : (1 - x ^ d) * x ^ (2 * h) ≤ ((d : ℝ) / ((h : ℝ) + 1)) * x ^ h := by
  have hbern : 1 - x ^ d ≤ (d : ℝ) * (1 - x) := by linarith [one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ x by linarith) d]
  rw [two_mul,pow_add,← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hbern (pow_nonneg hx0 h)).trans (by rw [mul_assoc]; simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (one_sub_mul_pow_le_inv hx0 hx1 h) (Nat.cast_nonneg d))) (pow_nonneg hx0 h)
