import YangMills.Polymers.Contours.ZonesOfAFamily
import YangMills.Polymers.Contours.ClassBesideAFamilyProof
import YangMills.Response.Contours.ClassesOfAStepAreCountedProof
import YangMills.Polymers.Contours.DeepDensitiesAgainstTheCutProof
open scoped Classical
namespace YangMills.Construction.GasStep
open MeasureTheory
open TorusFields TorusLumps StepSettings StepGas RenormalizationStepParameters StepCosts StepMarks BlockOffsets BlockPlaces TorusBalls
  ColdStepAtMirrorFrames BlockAverages ClusterExpansionOfAStep
theorem card_freeNear_le {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n) (N : Finset (TorusSite n)) :
    (s.freeNear N).card ≤ 4 * R.params.side ^ 4 * N.card := by
  simpa only [BlockPlaces.card_sitesInBlocks_eq N, Nat.mul_comm N.card, Nat.mul_assoc] using
    s.card_freeNear_le_four_mul_card_sitesInBlocks N
theorem div_side_le_supDist_of_not_mem_blocksNear {R : StepSetup} {n : ℕ} [NeZero n]
    {θ : GasSupport R n} {y Y : TorusSite n} (hy : y ∈ θ.core)
    (hY : Y ∉ blocksNear R.params.side R.range θ.sites) : R.range / R.params.side ≤ _root_.YangMills.Construction.TorusFields.supDist y Y := by
  obtain ⟨p, hp, z, hz, hpz⟩ := GasSupport.mem_core.mp hy
  obtain ⟨q, hq⟩ := exists_parentBlock_eq R.params.side Y
  have hfar : 5 * R.range < _root_.YangMills.Construction.TorusFields.supDist q z :=
    lt_of_not_ge fun hle => hY (StepSettings.mem_blocksNear.mpr ⟨q, hq, z, hz, hle⟩)
  have h1 : R.range < _root_.YangMills.Construction.TorusFields.supDist p q := by
    have := TorusFields.supDist_triangle_left q p z; omega
  have h2 := CongruentBoxes.supDist_le_mul_parentBlock_add p q; rw [hp, hq] at h2
  have h3 : R.range < R.params.side * (_root_.YangMills.Construction.TorusFields.supDist y Y + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h4 : R.range / R.params.side < _root_.YangMills.Construction.TorusFields.supDist y Y + 1 := Nat.div_lt_of_lt_mul h3
  omega
theorem mem_coreBonds_of_mem {R : StepSetup} {n : ℕ} [NeZero n] {θ : GasSupport R n}
    {b : TorusBond (n * R.params.side)} (hb : b ∈ θ.1) (hr : 1 ≤ R.range) : b ∈ θ.coreBonds := by
  have hs : b.1 ∈ θ.sites := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, GasSupport.parentBlock_mem_core hs,
    GasSupport.mem_core.mpr ⟨_, rfl, b.1, hs, ?_⟩⟩
  rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
  have := _root_.YangMills.Construction.TorusFields.supDist_add_unitStep_le b.1 b.2; omega
theorem error_total_le {C5 CN C7 K₀ rr lx Nc nn X9 Cb x10 chx kfl : ℝ} (hC5 : 0 ≤ C5) (hCN : 0 ≤ CN)
    (hC7 : 0 ≤ C7) (hK₀ : 0 ≤ K₀) (hr : 1 ≤ rr) (hl : 1 ≤ lx) (hNc : 0 ≤ Nc) (hnn : 0 ≤ nn)
    (hX9 : X9 ≤ 1) (hkf : kfl ≤ K₀ * Nc) (hNcn : Nc ≤ (29 * rr) ^ 4 * nn)
    (hCb : (C5 + CN + C7 + K₀ + 2) * 29 ^ 4 ≤ Cb) (h8 : Cb * rr ^ 8 * lx ≤ x10) (h10 : x10 ≤ chx) :
    C5 * rr ^ 4 * lx * Nc + kfl + Nc + CN * rr ^ 4 * lx * Nc + C7 * lx * Nc + X9 * Nc ≤ 48 * chx * nn := by
  have hr4 : 1 ≤ rr ^ 4 := one_le_pow₀ hr
  have hP := one_le_mul_of_one_le_of_one_le hr4 hl
  have hl0 := zero_le_one.trans hl
  have hq0 : 0 ≤ (C5 + CN + C7 + K₀ + 2) * (rr ^ 4 * lx) := by positivity
  have hCb0 : 0 ≤ Cb := le_trans (by positivity) hCb
  have hchx : 0 ≤ chx := (show 0 ≤ Cb * rr ^ 8 * lx by positivity).trans (h8.trans h10)
  -- Pay each of the six costs with the same factor rr⁴ lx per nearby block.
  have h1 : C5 * rr ^ 4 * lx * Nc + kfl + Nc + CN * rr ^ 4 * lx * Nc + C7 * lx * Nc + X9 * Nc ≤
      (C5 + CN + C7 + K₀ + 2) * (rr ^ 4 * lx) * Nc := by
    linarith only [hkf, mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₀ hP) hNc,
      le_mul_of_one_le_left hNc hP, mul_le_mul_of_nonneg_right hX9 hNc,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl0 hr4) hC7) hNc]
  refine (h1.trans (mul_le_mul_of_nonneg_left hNcn hq0)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hCb (show 0 ≤ rr ^ 8 * lx * nn by positivity),
    mul_le_mul_of_nonneg_right (h8.trans h10) hnn, mul_nonneg hchx hnn]
theorem sum_activity_le_of_near_far {ι : Type} [Fintype ι] [DecidableEq ι] {N : Finset ι} {ζ' ζ₀ aY : ι → ℝ}
    {x a a₁ cE ch h ν b k c n LNI K φB b₅ b₆ b₇ e₈ b₉ : ℝ}
    (hx : 0 ≤ x) (ha : 256 * ch ≤ a) (ha₁ : 256 * ch ≤ a₁) (hcE : 256 * ch ≤ cE) (hch : 0 ≤ ch)
    (hh : 0 ≤ h) (hν : 0 ≤ ν) (hb : 0 ≤ b) (hkb : k ≤ b) (hc : c ≤ h + ν) (hn : n = k + c)
    (h5 : ∑ Y ∈ N, ζ' Y ≤ LNI + b₅)
    (hLNI : LNI ≤ K + (-(x * ∑ Y ∈ N, aY Y) - x * (a / 4 * h) - x * (cE * b) + x * (a * h) + b₆ + φB + b₇))
    (h72 : ∀ Y ∈ N, |ζ₀ Y + x * aY Y| ≤ e₈) (hfar : ∑ Y ∈ Finset.univ \ N, |ζ' Y - ζ₀ Y| ≤ b₉)
    (hclasscost : b₅ + K + b₆ + b₇ + e₈ * N.card + b₉ ≤ 48 * ch * x * n) :
    ∑ Y, ζ' Y ≤ φB + x * a * h + a₁ * x * ν - 16 * ch * x * n + ∑ Y, ζ₀ Y := by
  have split (ζ : ι → ℝ) : ∑ Y, ζ Y = ∑ Y ∈ N, ζ Y + ∑ Y ∈ Finset.univ \ N, ζ Y := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ N)]
  have h72' : -(x * ∑ Y ∈ N, aY Y) - e₈ * N.card ≤ ∑ Y ∈ N, ζ₀ Y := by
    have : ∑ Y ∈ N, (-(x * aY Y) - e₈) ≤ ∑ Y ∈ N, ζ₀ Y := Finset.sum_le_sum fun Y hY => by
      linarith [(abs_le.mp (h72 Y hY)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hfar' : ∑ Y ∈ Finset.univ \ N, ζ' Y - ∑ Y ∈ Finset.univ \ N, ζ₀ Y ≤ b₉ := by
    rw [← Finset.sum_sub_distrib]; exact (Finset.sum_le_sum fun Y _ => le_abs_self _).trans hfar
  -- The three penalties together pay 64 ch per site, leaving 16 after the class cost.
  have hcount : n ≤ b + h + ν := by linarith only [hkb, hc, hn]
  have loss : 64 * ch * n ≤ a / 4 * h + cE * b + a₁ * ν := by
    refine (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 64 * ch)).trans ?_
    rw [mul_add, mul_add, add_comm (64 * ch * b)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hh)
      (mul_le_mul_of_nonneg_right (by linarith) hb)) (mul_le_mul_of_nonneg_right (by linarith) hν)
  rw [split ζ', split ζ₀]; linarith only [h5, hLNI, h72', hfar', hclasscost, mul_le_mul_of_nonneg_left loss hx]
section Generic
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem log_localIntegral_le (hIB : LocalIntegralLeBallVolume) (hρ : 0 < R.ballRadius)
    (hp : IsCutoff R.ballRadius R.barrierFn) (s : ChartSetting R n) (N : Finset (TorusSite n))
    (hNIpos : 0 < s.localIntegral N) (M : ℝ)
    (hM : ∀ η : FreeCoords s.free, s.InBalls η → -(s.localPotential N fun b => η b.1) ≤ M) :
    Real.log (s.localIntegral N) ≤ ((s.freeNear N).card : ℝ) * Real.log (liePointBallVolume R.ballRadius) + M := by
  have hU (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3)) (hζ : ∀ b, coordNorm (ζ b) < R.ballRadius) :
      -(s.localPotential N ζ) ≤ M := by
    have h1 := hM _ (extendByZero_inBalls s N ζ hρ.le fun b => (hζ b).le)
    suffices hfn : (fun b : s.freeNear N => s.extendByZero N ζ b.1) = ζ by rwa [hfn] at h1
    · funext b; simp only [ChartSetting.extendByZero, dif_pos b.2]
  have hIBs := hIB R n s N M hρ hp hU
  have hpos2 := lt_of_lt_of_le hNIpos hIBs
  have hVk : liePointBallVolume R.ballRadius ^ (s.freeNear N).card ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hpos2; exact lt_irrefl _ hpos2
  simpa only [Real.log_mul hVk (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] using Real.log_le_log hNIpos hIBs
theorem neg_potential_le_arith {x cost U Sa t A B o φ b₇ Ah : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (h1 : -U ≤ -(x * cost) + φ + b₇) (h2 : x * (Sa + t + A + B) - o ≤ x * (cost + Ah)) :
    -U ≤ -(x * Sa) - x * A - x * B + x * Ah + o + φ + b₇ := by linarith only [mul_nonneg hx ht, h1, h2]
theorem sum_abs_off_blocksNear_le {rt cs : ℝ} (hrt : 0 < rt) (hcs : 0 < cs) (hcsL : cs ≤ rt / (256 * R.params.side))
    (θ : GasSupport R n) (hcore : θ.core.Nonempty) (f : TorusSite n → ℝ) (hL8 : 2 ^ 8 * R.params.side ≤ R.range)
    (hf : ∀ (Y : TorusSite n) (m : ℕ), Y ∉ blocksNear R.params.side R.range θ.sites →
      (∀ y ∈ θ.core, m + 2 ≤ _root_.YangMills.Construction.TorusFields.supDist y Y) →
      2 * m + 2 < n → (R.range : ℝ) / (4 * R.params.side) ≤ m → |f Y| ≤ Real.exp (-(rt * m / 2 ^ 5))) :
    ∑ Y ∈ Finset.univ \ blocksNear R.params.side R.range θ.sites, |f Y| ≤
      Real.exp (-(cs * R.range)) * ExponentialSums.expLatticeSum (rt / 128) *
        ((blocksNear R.params.side R.range θ.sites).card : ℝ) := by
  have hLpos : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne R.params.side)
  have hD256 : 2 ^ 8 ≤ R.range / R.params.side := (Nat.le_div_iff_mul_le hLpos).mpr hL8
  have hLR : (0 : ℝ) < (R.params.side : ℝ) := by exact_mod_cast hLpos
  have hDlt : (R.range : ℝ) < (R.params.side : ℝ) * (((R.range / R.params.side : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ R.range hLpos
  have hcN : θ.core ⊆ blocksNear R.params.side R.range θ.sites := fun y' hy' => by
    obtain ⟨p, hp', z, hz, hpz⟩ := GasSupport.mem_core.mp hy'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p,
      Finset.mem_inter.mpr ⟨?_, (mem_thickening _ _ _).mpr ⟨z, hz, by omega⟩⟩⟩
    simp [sitesInBlocks, hp']
  rw [mul_comm _ ((blocksNear R.params.side R.range θ.sites).card : ℝ)]
  refine le_trans ?_ (ExponentialSums.sum_blockError_le
    (Finset.univ \ blocksNear R.params.side R.range θ.sites) (Nb := blocksNear R.params.side R.range θ.sites)
    (Real.exp_pos (-(cs * R.range))).le (by positivity : 0 < rt / 128))
  refine Finset.sum_le_sum fun Y hY => ?_
  have hYN : Y ∉ blocksNear R.params.side R.range θ.sites := (Finset.mem_sdiff.mp hY).2
  obtain ⟨y₁, hy₁, hmin⟩ := Finset.exists_min_image θ.core (fun y' => _root_.YangMills.Construction.TorusFields.supDist y' Y) hcore
  have hfar1 := div_side_le_supDist_of_not_mem_blocksNear hy₁ hYN
  have hhalf := TorusFields.two_mul_supDist_le y₁ Y
  obtain ⟨m, hm⟩ : ∃ m, _root_.YangMills.Construction.TorusFields.supDist y₁ Y = m + 2 := ⟨_root_.YangMills.Construction.TorusFields.supDist y₁ Y - 2, by omega⟩
  have hreal : (R.range : ℝ) / (4 * R.params.side) ≤ m := by
    rw [div_le_iff₀ (by positivity)]
    have hmD : (((R.range / R.params.side : ℕ) : ℝ)) ≤ (m : ℝ) + 2 := by
      exact_mod_cast (by omega : R.range / R.params.side ≤ m + 2)
    nlinarith [(show (2 ^ 8 : ℝ) ≤ ((R.range / R.params.side : ℕ) : ℝ) by exact_mod_cast hD256)]
  have hL := hf Y m hYN (fun y' hy' => by
    have : _root_.YangMills.Construction.TorusFields.supDist y₁ Y ≤ _root_.YangMills.Construction.TorusFields.supDist y' Y := hmin y' hy'
    omega) (by omega) hreal
  refine hL.trans (le_trans ?_ (ExponentialSums.single_le_blockError (Real.exp_pos _).le Y (hcN hy₁)))
  rw [TorusFields.supDist_comm Y y₁, hm, ← Real.exp_add, Real.exp_le_exp,
    show (2 : ℝ) ^ 5 = 32 by norm_num]
  push_cast; have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * R.params.side)).mp hreal
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * R.params.side)).mp hcsL
  linarith only [mul_le_mul_of_nonneg_left h1 hcs.le,
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m), mul_le_mul_of_nonneg_left hm2 hrt.le]
end Generic
theorem insertClassMassBound_proof (hD : LogIntegralEqSumActivity) (hL4 : StepLocality.DensityLocality)
    (hL5 : DensitySumNearComponentsBound) (h72 : ActivityNearLevelShare)
    (hL6 : EnergyAndFrameBounds) (hNP : NearPotentialLeEnergy)
    (hIB : LocalIntegralLeBallVolume) (hMass : SettingMassEqIntegral) : InsertClassMassBound := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hD (AtSmallStepRate.and hL4
    (AtSmallStepRate.and hL5 (AtSmallStepRate.and h72 hMass)))) ?_
  rintro T hT ⟨⟨yD, hD⟩, ⟨y4, hL4⟩, ⟨C5, y5, hC5, hL5⟩, ⟨C7, y7, hC7, h72⟩, yM, hMass⟩
  obtain ⟨y6, hL6⟩ := hL6 T hT; obtain ⟨CN, yN, hCN, hNP⟩ := hNP T hT
  have hrtpos : 0 < T.rt := hT.rt_pos
  have hLT : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  let cs := T.rt / (256 * T.side); have hcspos : 0 < cs := by positivity
  obtain ⟨K₀, hK₀⟩ := @_root_.exists_eq ℝ (4 * (T.side : ℝ) ^ 4 * |Real.log (liePointBallVolume T.ballRadius)|)
  let A₁ := ExponentialSums.expLatticeSum (T.rt / 128)
  obtain ⟨Cb, hCb1, hCb2, hCb4, hCb5⟩ : ∃ Cb : ℝ, (C5 + CN + C7 + K₀ + 2) * 29 ^ 4 ≤ Cb ∧
      2 ^ 8 * (T.side : ℝ) + 1 ≤ Cb ∧ 1 ≤ Cb ∧ A₁ + 1 ≤ Cb := by
    refine ⟨max ((C5 + CN + C7 + K₀ + 2) * 29 ^ 4) (max (2 ^ 8 * (T.side : ℝ) + 1) (max 1 (A₁ + 1))), ?_⟩
    simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove T hT Cb cs (by linarith) hcspos
  refine ⟨max (max (max (max yD y4) (max y5 y7)) (max (max yM y6) yN)) (max yF T.floorMin),
    fun y hy R hR n _ G σ i s hG hadm hset hfam' hap hset' hbad => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨⟨hyD, hy4⟩, hy5, hy7⟩, ⟨hyM, hy6⟩, hyN⟩, hyFl, hyT⟩ := hy
  have hfl := hyF R.coupling (hyFl.trans hR.le_coupling)
  have hfit : R.params.Admissible := hR.params_admissible hT hyT
  have hκ : R.params.κ = T.κ := by rw [hR.params_eq]; rfl
  have hκ₁ : R.params.κ₁ = T.κ₁ := by rw [hR.params_eq]; rfl
  have hρeq := hR.step_ballRadius_eq
  have hp : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold hfit.σ_pos
  have hr6 : Cb ≤ (R.range : ℝ) := hfl.range_ge
  have hr8 : 2 ^ 8 * R.params.side ≤ R.range := by
    rw [hR.side_eq]; exact_mod_cast (show 2 ^ 8 * (T.side : ℝ) ≤ R.range by linarith)
  have hLpos : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne R.params.side)
  have hodd : Odd R.params.side := hfit.L_odd
  have hn' := GasGround.canonical_side_le hG; have hn : T.n₀ ≤ n := hR.n₀_eq ▸ hn'
  obtain ⟨hx3, hlx1⟩ := StepFloors.floor_lower_bounds hT hfl
  have hfam := SharedGasSettings.isGasFamily_familyOf (H := G) hadm
  have hL : 2 * R.params.side + 1 ≤ 2 * R.range := by omega
  have hst₀ := isCoreOf_familyCore hG hfam (fun _ _ => hL)
  have hst' := isCoreOf_familyCore hG hfam' (fun _ _ => hL)
  obtain ⟨hoff, hagree⟩ := away_of_farApart hr8 hodd s i.2 hap
  have hchart (b) (hb : b ∈ i.1.coreBonds) := chartCoord_insertClass_eq_single (G := G) hodd s (G.coresDisjoint_familyOf hadm (by omega))
    (fun θ h _ h1 h2 => (hap θ h).false_of_mem_cores (by omega) h1 h2) hb
  obtain ⟨hpiece, hbeside, hbadin, hbadimg, hlump⟩ := piece_of_occupied hr8 hρ hfam' hset'
    (θ := i.1) (GasFamily.occupies_insertClass.mpr (Or.inl rfl))
  obtain ⟨𝒦, h𝒦, hK⟩ := hpiece.1; have hr1 : 1 ≤ R.range := by omega
  have hlog' := hD y hyD R hR n hn _ hset'; have hlog₀ := hD y hyD R hR n hn _ hset
  obtain ⟨-, hI'pos, hm'⟩ := hMass y hyM R hR n hn _ hset'
  obtain ⟨-, hIpos, hm₀⟩ := hMass y hyM R hR n hn _ hset
  obtain ⟨hNIpos, hNIabs⟩ := hL5 y hy5 R hR n hn _ _ hset' hst' 𝒦 h𝒦
  have hNPs := hNP y hyN R hR n hn _ _ hset' hst' 𝒦 h𝒦 i.1.2
    (fun z hz => show z ∈ G.recordedSites ∪ ((G.familyOf σ).insertClass i.1 s).sites by
      rw [GasFamily.sites_insertClass]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ hz))
    (fun z hz => by
      exact hK.symm ▸ Finset.mem_union_right _ hz)
    (by rw [hK]; exact hbeside)
  rw [hK] at hNIpos hNIabs hNPs
  have hzero := ChartSetting.inBalls_zero (G.settingOf ((G.familyOf σ).insertClass i.1 s)) hρ.le
  obtain ⟨C, hC, hcover⟩ := ClusterExpansionOfAStep.exists_cover_of_lumps R.params R.range i.1.2
    ((G.settingOf ((G.familyOf σ).insertClass i.1 s)).field 0)
  have hcovA := (ClusterExpansionOfAStep.ballCoverNumber_le _ _ _ hcover).trans hC
  have hlumps : hotLumpsWithin R.params ((G.settingOf ((G.familyOf σ).insertClass i.1 s)).field 0) i.1.2 =
      (G.settingOf ((G.familyOf σ).insertClass i.1 s)).lumpsInPiece i.1.sites := by
    unfold hotLumpsWithin ChartSetting.lumpsInPiece; rw [← hset'.hotLumps_eq 0 hzero]
    ext l; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.trans Finset.subset_union_right⟩, fun ⟨h1, h2⟩ => ⟨h1, hlump l h1 h2⟩⟩
  have hbk := Finset.card_le_card hbadimg
  have hcore := core_nonempty_of_gasSpin G i; have hxpos : 0 ≤ R.coupling := by linarith
  have hx1 : (1 : ℝ) ≤ R.coupling := by linarith
  have hrpos : (1 : ℝ) ≤ (R.range : ℝ) := by exact_mod_cast hr1
  have hX9 : Real.exp (-(cs * R.range)) * A₁ ≤ 1 := by
    rw [mul_comm]
    simpa only [Real.rpow_zero, mul_one] using! StepFloors.floor_tail_le_one
      hfl hx1 (zero_le_one.trans hCb4) (by linarith : A₁ ≤ Cb) (zero_le_one.trans hCb4) le_rfl
  have hfarsum := sum_abs_off_blocksNear_le hrtpos hcspos (by rw [hR.side_eq]) i.1 hcore
    (fun Y => (G.settingOf ((G.familyOf σ).insertClass i.1 s)).blockActivity T.lam Y -
      (G.settingOf (G.familyOf σ)).blockActivity T.lam Y) hr8
    (fun Y m _ h1 h2 h3 => (hL4 y hy4 R hR n n hn hn _ _ Y Y m hset' hset).1 h3 (hagree Y m h1 h2))
  have hNcn : (((blocksNear R.params.side R.range i.1.sites).card : ℕ) : ℝ) ≤
      (29 * (R.range : ℝ)) ^ 4 * (supportUnitCount R.params.side R.range i.1 : ℝ) := by
    exact_mod_cast ClusterCounting.nearBlocks_card_le_units hodd
      (show R.params.side ≤ R.range by omega) (n := n) i.1
  have hkf : (((G.settingOf ((G.familyOf σ).insertClass i.1 s)).freeNear
      (blocksNear R.params.side R.range i.1.sites)).card : ℝ) * Real.log (liePointBallVolume R.ballRadius) ≤
      K₀ * ((blocksNear R.params.side R.range i.1.sites).card : ℝ) := by
    have h1 := card_freeNear_le (G.settingOf ((G.familyOf σ).insertClass i.1 s))
      (blocksNear R.params.side R.range i.1.sites)
    rw [hK₀, hρeq, mul_right_comm]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [← hR.side_eq]; exact_mod_cast h1
  have hK₀0 : 0 ≤ K₀ := hK₀.symm ▸ (by positivity)
  have h10 : R.coupling ^ (1 / 10 : ℝ) ≤ T.gasRate * R.coupling :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hfl.log_powers.2.2
  have hclasscost := error_total_le hC5.le hCN.le hC7.le hK₀0 hrpos hlx1 (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hX9 hkf hNcn hCb1 hfl.log_powers.1 h10
  have hsub256 : 256 * T.gasRate = min T.cE (min (T.κ * T.threshold ^ 2) (T.κ₁ * T.threshold ^ 2)) := by
    unfold ParameterAssignment.gasRate; ring
  have ha : 256 * T.gasRate ≤ R.params.κ * R.params.threshold ^ 2 := by
    rw [hsub256, hκ, hR.threshold_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ha₁ : 256 * T.gasRate ≤ R.params.κ₁ * R.params.threshold ^ 2 := by
    rw [hsub256, hκ₁, hR.threshold_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcE : 256 * T.gasRate ≤ T.cE := hsub256.symm ▸ min_le_left _ _; have hch := hT.gasRate_pos.le
  have h6 := fun η hη => (hL6 y hy6 R hR).1 n _ (G.familyCore ((G.familyOf σ).insertClass i.1 s)) i.1.sites η
    hn' hset' hst' hpiece hη fun b hb hb1 =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (i.2.bad_subset_free (hbadin b hb hb1))).1).1,
        deviation_ge_of_mark_ne G.coarse hρ hp (hbad b (hbadin b hb hb1))
          (hchart b (mem_coreBonds_of_mem (hbadin b hb hb1) hr1))⟩
  rw [show R.params.κ / 4 * R.params.threshold ^ 2 = R.params.κ * R.params.threshold ^ 2 / 4 by ring] at h6
  have hLNI := log_localIntegral_le hIB hρ hp _ _ hNIpos _ fun η hη =>
    neg_potential_le_arith hxpos
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hfit.κ_pos.le) (sq_nonneg _)) (Nat.cast_nonneg _))
      (hNPs η hη) (h6 η hη)
  have hsum := sum_activity_le_of_near_far
    (ζ' := fun Y => (G.settingOf ((G.familyOf σ).insertClass i.1 s)).blockActivity T.lam Y)
    (ζ₀ := fun Y => (G.settingOf (G.familyOf σ)).blockActivity T.lam Y)
    (aY := fun Y => levelShare R.params.coupling R.params.side (R.depth + 1) (G.settingOf (G.familyOf σ)).region Y G.coarse)
    (N := blocksNear R.params.side R.range i.1.sites)
    (k := badBlockCount R.params.side i.1) (c := ballCoverNumber (4 * R.range) i.1.2)
    (n := supportUnitCount R.params.side R.range i.1)
    (ν := excessLength R.params R.range i.1.2 ((G.settingOf ((G.familyOf σ).insertClass i.1 s)).field 0))
    (e₈ := C7 * Real.log R.coupling)
    hxpos ha ha₁ hcE hch (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hbk)
    (by rw [← hlumps]; exact_mod_cast hcovA)
    (by
      unfold supportUnitCount; push_cast
      ring)
    (sub_le_iff_le_add'.mp (abs_le.mp hNIabs).2) hLNI
    (fun Y hY => ((h72 y hy7 R hR n hn _ hset).1 (G.familyCore (G.familyOf σ)) Y hst₀ (hoff Y hY)).1)
    hfarsum
    (by simpa only [mul_assoc] using hclasscost)
  rw [hm', hm₀, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_log hI'pos, hlog', ← Real.exp_log hIpos, hlog₀, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  unfold ChartSetting.classExponent StepSetup.supportPrice ChartSetting.densityNear
  rw [hlumps]; linarith only [hsum]
end YangMills.Construction.GasStep

noncomputable section
namespace YangMills.Construction.StepGas
open scoped Quaternion ENNReal
open MeasureTheory
open BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusLumps TorusFields RenormalizationStepParameters StepCosts
/-- For an upper bound we only need the one-sided Tonelli inequality.
Sum over the offsets first, then use the price bound on the label integral.
The majorant need not be jointly measurable. -/
theorem lintegral_prod_three_le {A N B : Type} [MeasurableSpace A] [MeasurableSpace N] [MeasurableSpace B] [Fintype B]
    [MeasurableSingletonClass B] (μA : Measure A) [IsProbabilityMeasure μA] (μN : Measure N) (w : A → B → ℝ≥0∞)
    (J : A → N → ℝ≥0∞) (Q : A → ℝ≥0∞) (hQ : ∀ a, Q a ≠ ⊤) (hsum : ∀ a, ∑ b, w a b ≤ 1) (hint : ∀ a, Q a * ∫⁻ ν,
    J a ν ∂μN ≤ 1) : ∫⁻ p : A × N × B, w p.1 p.2.2 * J p.1 p.2.1 * Q p.1 ∂(μA.prod (μN.prod Measure.count)) ≤ 1 := by
  refine (lintegral_prod_le _).trans ((lintegral_mono ?_).trans_eq (show (∫⁻ _a, (1 : ℝ≥0∞) ∂μA) = 1 by simp))
  refine fun a => (lintegral_prod_le _).trans ((lintegral_mono (fun ν => ?_)).trans
    ((lintegral_const_mul' _ _ (hQ a)).trans_le (hint a)))
  dsimp only
  rw [lintegral_count, tsum_fintype, ← Finset.sum_mul, ← Finset.sum_mul, mul_comm (Q a)]
  exact (mul_le_mul_left (mul_le_mul_left (hsum a) (J a ν)) (Q a)).trans_eq (by rw [one_mul])
theorem sum_uniform_on_injections {I O X : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq X]
    (A : I → Finset X) (e : I → O → X) (he : ∀ i, Function.Injective (e i)) (p : (I → O) → I → ℝ)
    (hp : ∀ o i, p o i = if e i (o i) ∈ A i then 1 / ((A i).card : ℝ) else 0) :
    (∑ o : I → O, ENNReal.ofReal (∏ i, p o i)) ≤ 1 := by
  let w (i : I) (x : X) := if x ∈ A i then 1 / ((A i).card : ℝ) else 0
  have hw (i x) : 0 ≤ w i x := by unfold w; split_ifs <;> positivity
  have h : (∏ i, ∑ a, w i (e i a)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun a _ => hw i _) fun i _ => ?_
    rw [← Finset.sum_image (he i).injOn]; unfold w
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, one_div]
    exact mul_inv_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (Nat.cast_nonneg _)
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ] at h
  simp_rw [hp]; rw [← ENNReal.ofReal_sum_of_nonneg, ENNReal.ofReal_le_one]
  · exact h
  · exact fun o _ => Finset.prod_nonneg fun i _ => hw i (e i (o i))
section LabelIntegral
variable {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n) (γ : GasFamily R n) (θ : GasSupport R n)
def GasGround.LabelsAdmissible (a : θ.coreBonds → UnitQuaternion) (ν : θ.2 → R.labels.Ω) : Prop :=
  IsHullState R.params R.range (G.frameWithClass γ θ a) (G.sitesInsert γ θ) ∧
    ∀ X ∈ chainComponents R.range (G.sitesInsert γ θ),
      R.clusterFactor (n * R.params.side) (G.frameWithClass γ θ a) (G.sitesInsert γ θ) (G.labelsInsert γ θ ν) X ≠ 0
def GasGround.labelValue (a : θ.coreBonds → UnitQuaternion) (ν : θ.2 → R.labels.Ω) : ℝ :=
  (∏ X ∈ chainComponents R.range θ.2, R.clusterFactor (n * R.params.side) (G.frameWithClass γ θ a)
    (G.sitesInsert γ θ) (G.labelsInsert γ θ ν) X) * Real.exp (∑ y ∈ nearSites R.range θ.2,
    R.siteDensity (n * R.params.side) y (G.frameWithClass γ θ a) (G.sitesInsert γ θ) (G.labelsInsert γ θ ν))
def GasGround.labelIntegrand (a : θ.coreBonds → UnitQuaternion) (ν : θ.2 → R.labels.Ω) : ℝ≥0∞ :=
  if G.LabelsAdmissible γ θ a ν then ENNReal.ofReal (G.labelValue γ θ a ν) else 0
def GasGround.clusterPrice (a : θ.coreBonds → UnitQuaternion) : ℝ := R.supportPrice θ (G.frameWithClass γ θ a)
def GasGround.scoredLabelIntegrand (s : R.labels.Ω → ℝ) (a : θ.coreBonds → UnitQuaternion) (ν : θ.2 → R.labels.Ω) :
    ℝ≥0∞ := G.labelIntegrand γ θ a ν * ENNReal.ofReal (Real.exp (∑ z : θ.2, s (ν z)))
variable {γ θ}
theorem GasGround.ofReal_exp_supportPrice_mul_scored_le_one {s : R.labels.Ω → ℝ}
    (hsc : WeightedResponses.PriceBoundsScore R.params R.coupling R.labels R.clusterFactor R.siteDensity s)
    (hside : IsBlockTorusSide R.params (n * R.params.side)) (hfar : ∀ a ∈ θ.2, ∀ b ∈ G.recordedSites ∪ γ.sites,
    R.range < supDist a b) (a : θ.coreBonds → UnitQuaternion) : ENNReal.ofReal (Real.exp (G.clusterPrice γ θ a)) *
    ∫⁻ ν, G.scoredLabelIntegrand γ θ s a ν ∂(Measure.pi fun _ : θ.2 => R.labels.μ) ≤ 1 := by
  by_cases hex : ∃ ν₀, G.LabelsAdmissible γ θ a ν₀
  · obtain ⟨ν₀, hhull, hΦ⟩ := hex
    set P := chainComponents R.range θ.2 with hPdef; have hP : P.biUnion id = θ.2 := biUnion_chainComponents
    have hY : G.sitesInsert γ θ = θ.2 ∪ (G.recordedSites ∪ γ.sites) := by
      rw [GasGround.sitesInsert, ← Finset.union_assoc, Finset.union_comm]
    have hPsub : P ⊆ chainComponents R.range (G.sitesInsert γ θ) :=
      fun X hX => hY.symm ▸ mem_chainComponents_union_of_separated hfar hX
    have key := hsc.price (n * R.params.side) hside (G.frameWithClass γ θ a) (G.sitesInsert γ θ)
      (G.labelsInsert γ θ ν₀) P hhull hPsub (fun X hX => hΦ X (Finset.mem_sdiff.mp hX).1)
    rw [hP] at key
    have hle : ∫⁻ ν, G.scoredLabelIntegrand γ θ s a ν ∂(Measure.pi fun _ : θ.2 => R.labels.μ) ≤
        ENNReal.ofReal (Real.exp (-G.clusterPrice γ θ a)) := by
      refine le_trans (lintegral_mono fun ν => ?_) (le_trans key (le_of_eq ?_))
      · have hg : glueLabel (G.sitesInsert γ θ) θ.2 (G.labelsInsert γ θ ν₀) ν = G.labelsInsert γ θ ν := by
          funext z
          by_cases hz : z.1 ∈ θ.2 <;> simp [glueLabel, GasGround.labelsInsert, hz]
        show G.scoredLabelIntegrand γ θ s a ν ≤ _; rw [hg]
        unfold GasGround.scoredLabelIntegrand GasGround.labelIntegrand; split_ifs with h1 h2
        · obtain ⟨X, hX, h0⟩ := h2; exact absurd h0 (h1.2 X (hPsub hX))
        · rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]; rfl
        · simp
        · simp
      · congr 2
        unfold GasGround.clusterPrice StepSetup.supportPrice hotLumpsWithin StepSetup.range; ring
    calc ENNReal.ofReal (Real.exp (G.clusterPrice γ θ a)) *
          ∫⁻ ν, G.scoredLabelIntegrand γ θ s a ν ∂(Measure.pi fun _ : θ.2 => R.labels.μ)
        ≤ ENNReal.ofReal (Real.exp (G.clusterPrice γ θ a)) * ENNReal.ofReal (Real.exp (-G.clusterPrice γ θ a)) := by
          gcongr
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  · have h0 : ∀ ν, G.scoredLabelIntegrand γ θ s a ν = 0 := fun ν => by
      unfold GasGround.scoredLabelIntegrand GasGround.labelIntegrand; rw [if_neg fun h => hex ⟨ν, h⟩, zero_mul]
    simp [h0]
end LabelIntegral
section BaseWeights
variable {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n) {θ : GasSupport R n}
theorem GasGround.basesSingle_torusSiteInFrame (o : θ.core → BlockOffset R.params.side) {y : TorusSite n}
    (hy : y ∈ θ.core) : G.basesSingle θ o (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) =
      frameBlockSite R.params.side n y (o ⟨y, hy⟩) := by
  have hc : toTorusSite (F := stepBlockFrame R.params.side n) (j := 1) n
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) = y :=
    TopLevelSites.toTorusSite_torusSiteInFrame (fun k => BlockOffsets.period_one k) y
  unfold GasGround.basesSingle; rw [hc, dif_pos hy]
theorem GasGround.sum_baseUniformWeight_le_one (W : TorusField (n * R.params.side)) : ∑ o : θ.core →
    BlockOffset R.params.side, ENNReal.ofReal (∏ y ∈ θ.core, baseUniformWeight W (G.basesSingle θ o) y) ≤ 1 := by
  simp_rw [← Finset.prod_coe_sort θ.core]
  refine sum_uniform_on_injections (X := (stepBlockFrame R.params.side n).Site 0)
    (fun y : θ.core => baseSitesAt R.params.baseDepth (stepHotLumps R.params W)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y.1))
    (fun y => frameBlockSite R.params.side n y.1) (fun y _ _ => FamilyZones.frameBlockSite_injective y.1)
    (fun o y => baseUniformWeight W (G.basesSingle θ o) y.1) fun o y => ?_
  obtain ⟨y, hy⟩ := y
  simp only [baseUniformWeight, StepSettings.blockBaseWeight, G.basesSingle_torusSiteInFrame o hy]
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact (h₂ h₁).elim
  · exact (h₁ h₃).elim
  · rfl
end BaseWeights
section MainBound
variable {R : StepSetup} {n : ℕ} [NeZero n]
section Pointwise
variable (G : GasGround R n) {γ : GasFamily R n} {θ : GasSupport R n} (s : SupportState θ)
theorem GasGround.activity_eq (hrow : R.HasExpansions) (hside : IsBlockTorusSide R.params (n * R.params.side)) :
    G.activity θ s = G.supportMarks θ (G.fieldSingle θ s.1) * (∏ X ∈ chainComponents R.range θ.2,
    R.clusterFactor (n * R.params.side) (G.frameWithClass γ θ s.1) (G.sitesInsert γ θ) (G.labelsInsert γ θ s.2.1) X) *
    ∏ y ∈ θ.core, baseUniformWeight (G.fieldSingle θ s.1) (G.basesSingle θ s.2.2) y := by
  unfold GasGround.activity
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl (fun X hX => ?_))) ?_
  · rw [ActivityMeasurable.frameField_single G s]
  · refine (ActivityMeasurable.clusterFactor_insertClass G s ActivityMeasurable.coresDisjoint_empty
      (ActivityMeasurable.empty_no_overlap θ) X).trans ?_
    have hsub : X ⊆ θ.2 := subset_of_mem_chainComponents hX
    have hin (γ' : GasFamily R n) (z) (hz : z ∈ X) : z ∈ G.sitesInsert γ' θ :=
      Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (hsub hz))))
    refine hrow.2.reads_class (n * R.params.side) hside _ _ _ _ _ _ X
      (hin _) (hin _) (fun b h1 h2 => ?_) (fun z _ _ hzX => ?_)
    · have hbs : b ∈ θ.coreBonds := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        GasSupport.parentBlock_mem_core_of_mem_sites (hsub h1),
        GasSupport.parentBlock_mem_core_of_mem_sites (hsub h2)⟩
      rw [G.frameWithClass_of_mem hbs, G.frameWithClass_of_mem hbs]
    · simp only [GasGround.labelsInsert, dif_pos (hsub hzX)]
  · rw [ActivityMeasurable.frameField_single G s, ActivityMeasurable.bases_single G s]
theorem state_bound_arith {M F Bp z Es Ep w : ℝ} {mass m₀ J : ℝ≥0∞} (hM : M ≤ 1)
    (hF : 0 ≤ F) (hB : 0 ≤ Bp) (hEs : 0 < Es) (hEp : 0 < Ep) (hw : ENNReal.ofReal w ≤ mass)
    (hm : mass ≤ ENNReal.ofReal (Es * Ep * z) * m₀) (hJ : J = ENNReal.ofReal (F * Es)) : ENNReal.ofReal
    (M * F * Bp) * ENNReal.ofReal w ≤ (ENNReal.ofReal z * m₀) * (ENNReal.ofReal Bp * J * ENNReal.ofReal Ep) := by
  have hmain : M * F * Bp ≤ F * Bp := by
    linarith [mul_le_mul_of_nonneg_right hM (mul_nonneg hF hB), mul_assoc M F Bp]
  calc ENNReal.ofReal (M * F * Bp) * ENNReal.ofReal w
      ≤ ENNReal.ofReal (F * Bp) * mass := mul_le_mul' (ENNReal.ofReal_le_ofReal hmain) hw
    _ ≤ ENNReal.ofReal (F * Bp) * (ENNReal.ofReal (Es * Ep * z) * m₀) := by gcongr
    _ = _ := by
        rw [hJ, ENNReal.ofReal_mul hF, ENNReal.ofReal_mul hF,
          ENNReal.ofReal_mul (mul_nonneg hEs.le hEp.le), ENNReal.ofReal_mul hEs.le]
        ring
theorem GasGround.activity_mul_mass_le (hodd : Odd R.params.side) (hn : 2 ≤ n)
    (hrow : R.HasExpansions) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (hρ : 0 < R.ballRadius) (hp : IsCutoff R.ballRadius R.barrierFn) (hr : 1 ≤ R.range) (hs : γ.CoresDisjoint)
    (hc : ∀ θ', γ.Occupies θ' → ∀ y, y ∈ θ.core → y ∈ θ'.core → False)
    (hmk : θ.1 ⊆ markedBonds R G.cut) (ch w : ℝ) (m₀ : ℝ≥0∞) (hset : (G.settingOf (γ.insertClass θ s)).IsAdmissible)
    (hw : ENNReal.ofReal w ≤ settingMass (G.settingOf (γ.insertClass θ s)))
    (hstar : (∀ b ∈ θ.1, 1 - bondMark R G.coarse (G.frameField (GasFamily.single θ s)) b ≠ 0) →
      settingMass (G.settingOf (γ.insertClass θ s)) ≤
        ENNReal.ofReal (Real.exp ((G.settingOf (γ.insertClass θ s)).classExponent ch θ)) * m₀) :
    ENNReal.ofReal (G.activity θ s) * ENNReal.ofReal w ≤
      (ENNReal.ofReal (clusterWeight R.params.side ch R.coupling R.range θ) * m₀) *
        (ENNReal.ofReal (∏ y ∈ θ.core, baseUniformWeight (G.fieldSingle θ s.1) (G.basesSingle θ s.2.2) y) *
          G.labelIntegrand γ θ s.1 s.2.1 * ENNReal.ofReal (Real.exp (G.clusterPrice γ θ s.1))) := by
  by_cases hd : G.activity θ s = 0
  · simp [hd]
  have hz := InBoxTransfer.field_zero_eq_frameField (G := G) (γ := γ.insertClass θ s) hodd hn
  have hok : G.LabelsAdmissible γ θ s.1 s.2.1 := by
    have hzero := (G.settingOf (γ.insertClass θ s)).inBalls_zero hρ.le
    refine ⟨?_, fun X hX => ?_⟩
    · simpa only [hz, G.frameField_insertClass s hs hc, G.support_settingOf_insertClass s] using hset.isHull 0 hzero
    · rw [← ActivityMeasurable.clusterFactor_insertClass G s hs hc, ← hz]
      exact hset.factor_ne_zero 0 hzero X (by rw [G.support_settingOf_insertClass s]; exact hX)
  have hfac := G.activity_eq (γ := γ) s hrow hside
  have hmarks : G.supportMarks θ (G.fieldSingle θ s.1) ≤ 1 := (ClusterExpansionOfAStep.prod_marks_bounds R hp G.coarse
    (G.fieldSingle θ s.1) (θ.coreBonds ∩ markedBonds R G.cut) θ.1).2
  have hbad (b) (hb : b ∈ θ.1) : 1 - bondMark R G.coarse (G.frameField (GasFamily.single θ s)) b ≠ 0 := by
    have hm0 : G.supportMarks θ (G.fieldSingle θ s.1) ≠ 0 := fun h0 => hd (by rw [hfac, h0]; ring)
    have := (Finset.prod_ne_zero_iff.mp hm0) b (Finset.mem_inter.mpr ⟨GasStep.mem_coreBonds_of_mem hb hr, hmk hb⟩)
    rw [if_pos hb] at this; rwa [ActivityMeasurable.frameField_single G s]
  have hF0 : 0 ≤ ∏ X ∈ chainComponents R.range θ.2,
      R.clusterFactor (n * R.params.side) (G.frameWithClass γ θ s.1) (G.sitesInsert γ θ) (G.labelsInsert γ θ s.2.1) X :=
    Finset.prod_nonneg fun X hX => hrow.2.factor_nonneg (n * R.params.side) hside _ _ _ X
  have hBp0 : 0 ≤ ∏ y ∈ θ.core, baseUniformWeight (G.fieldSingle θ s.1) (G.basesSingle θ s.2.2) y :=
    Finset.prod_nonneg fun y _ => by
      simp only [baseUniformWeight, blockBaseWeight]
      split_ifs <;> positivity
  have hm := hstar hbad
  have h1 : (G.settingOf (γ.insertClass θ s)).densityNear θ.2 = ∑ y ∈ nearSites R.range θ.2, R.siteDensity
    (n * R.params.side) y (G.frameWithClass γ θ s.1) (G.sitesInsert γ θ) (G.labelsInsert γ θ s.2.1) := by
    rw [ChartSetting.densityNear, hz, G.frameField_insertClass s hs hc]
    exact Finset.sum_congr rfl fun y _ => ActivityMeasurable.dependent_congr
      (fun Y ω => R.siteDensity (n * R.params.side) y (G.frameWithClass γ θ s.1) Y ω)
      (G.support_settingOf_insertClass s) _ _ (G.labelling_settingOf_insertClass s hs hc)
  rw [ChartSetting.classExponent, h1, hz, G.frameField_insertClass s hs hc,
    sub_eq_add_neg, Real.exp_add, Real.exp_add] at hm
  rw [hfac]; refine state_bound_arith hmarks hF0 hBp0 (Real.exp_pos _) (Real.exp_pos _) hw hm ?_
  unfold GasGround.labelIntegrand; rw [if_pos hok]; rfl
end Pointwise
end MainBound
/-- An inserted class may carry any label weight whose integral is paid for by its price. -/
theorem clusterIntegralWithLabelWeight_holds (hS : ClusterExpansionOfAStep.InsertClassMassBound) (hMass : SettingMassEqIntegral)
    (hFac : ActivityIsMeasurable)
    (hAllow : ClusterExpansionOfAStep.AllowedStatesMeasurable) (hCfg : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting) :
  AtSmallStepRate fun T =>
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.nextCoupling ≤ 1.01 * R.coupling →
      ∀ (n : ℕ) [NeZero n] (G : GasGround R n) (σ : G.Config) (i : G.GasSpin), G.IsCanonicalGround →
      G.pairConstraint.IsAdmissible σ → σ i = Sum.inl () → (∀ j, σ j = Sum.inl () ∨ i.1.FarApart j.1) →
      ∀ D : (i.1.2 → R.labels.Ω) → ℝ≥0∞, (R.HasExpansions → IsBlockTorusSide R.params (n * R.params.side) →
        (∀ a ∈ i.1.2, ∀ b ∈ G.recordedSites ∪ (G.familyOf σ).sites, R.range < supDist a b) →
        ∀ a, ENNReal.ofReal (Real.exp (G.clusterPrice (G.familyOf σ) i.1 a)) *
          ∫⁻ ν, G.labelIntegrand (G.familyOf σ) i.1 a ν * D ν ∂(Measure.pi fun _ : i.1.2 => R.labels.μ) ≤ 1) →
      ∫⁻ v, D v.1.2.1 * ENNReal.ofReal (G.weight (Function.update σ i (Sum.inr v))) ∂(G.spinStateMeasure i) ≤
        ENNReal.ofReal (clusterWeight R.params.side T.gasRate R.coupling R.range i.1) *
          ENNReal.ofReal (G.weight σ) := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hS hMass) ?_; rintro T hT ⟨⟨yS, hyS⟩, ⟨yM, hyM⟩⟩
  obtain ⟨yC, hyC⟩ := hCfg T hT; let yF := ((T.side + 1 : ℕ) : ℝ) ^ 100
  refine ⟨max (max (max yS yC) yM) (max yF T.floorMin), fun y hy R hR hxx n _ G σ i hG hadm _ hap D hbudget => ?_⟩
  obtain ⟨⟨hy0, hy2⟩, ⟨hy3, hy4⟩⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨hy1, hy5⟩ := max_le_iff.mp hy0
  have hfit : R.params.Admissible := hR.params_admissible hT hy4
  have hrow : R.HasExpansions := hR.isStep.1; have hneq := hR.n₀_eq
  have hLr : R.params.side + 1 ≤ R.range := by
    rw [hR.side_eq]; exact TorusLumps.le_clusterRange_of_nat_pow_le (hy3.trans hR.le_coupling)
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold hfit.σ_pos
  have hp : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hLpos : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne R.params.side)
  have hn : R.params.n₀ ≤ n := _root_.YangMills.Construction.StepGas.GasGround.canonical_side_le hG
  have hside := IsBlockTorusSide.of_coarse_floor hn
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ 4096).trans (hfit.n₀_ge.trans hn)
  have hset := hyC y hy5 R hR hxx n G hG σ hadm
  have hsep := G.coresDisjoint_familyOf hadm (by omega)
  have hapθ (θ') (h : (G.familyOf σ).Occupies θ') : i.1.FarApart θ' := by
    obtain ⟨j, rfl, hj⟩ := G.exists_spin_of_occupies h; exact Or.elim (hap j) (fun e => absurd e hj) (fun e => e)
  have hc (θ') (h : (G.familyOf σ).Occupies θ') (y) (h1 : y ∈ i.1.core) (h2 : y ∈ θ'.core) : False :=
    (hapθ θ' h).false_of_mem_cores (by omega) h1 h2
  have hfar (a) (ha : a ∈ i.1.2) (b) (hb : b ∈ G.recordedSites ∪ (G.familyOf σ).sites) : R.range < supDist a b := by
    have has : a ∈ i.1.sites := Finset.mem_union_right _ ha
    rcases Finset.mem_union.mp hb with hb | hb
    · have := i.2.far_from_anchor a has b (Finset.mem_union_right _ hb); omega
    · obtain ⟨θ', h, hz⟩ := GasFamily.exists_of_mem_sites hb
      have := hapθ θ' h a has b (Finset.mem_union_right _ hz); omega
  obtain ⟨-, -, hmeq⟩ := hyM y hy2 R hR n (by omega) _ hset
  have hne : settingMass (G.settingOf (G.familyOf σ)) ≠ ⊤ := by rw [hmeq]; exact ENNReal.ofReal_ne_top
  have hweight : ENNReal.ofReal (G.weight σ) = settingMass (G.settingOf (G.familyOf σ)) := by
    rw [GasGround.weight, if_pos hadm, ENNReal.ofReal_toReal hne]
  rw [hweight]
  set E := ENNReal.ofReal (clusterWeight R.params.side T.gasRate R.coupling R.range i.1) *
    settingMass (G.settingOf (G.familyOf σ)) with hE
  set Bs : (i.1.coreBonds → UnitQuaternion) → (i.1.core → BlockOffset R.params.side) → ℝ≥0∞ := fun a o =>
    ENNReal.ofReal (∏ y ∈ i.1.core, baseUniformWeight (G.fieldSingle i.1 a) (G.basesSingle i.1 o) y) with hBs
  set Q : (i.1.coreBonds → UnitQuaternion) → ℝ≥0∞ :=
    fun a => ENNReal.ofReal (Real.exp (G.clusterPrice (G.familyOf σ) i.1 a)) with hQ
  let J (a : i.1.coreBonds → UnitQuaternion) (ν : i.1.2 → R.labels.Ω) := G.labelIntegrand (G.familyOf σ) i.1 a ν * D ν
  have hH1 := lintegral_prod_three_le (Measure.pi fun _ : i.1.coreBonds => haarUnit)
    (Measure.pi fun _ : i.1.2 => R.labels.μ) Bs J Q (fun _ => ENNReal.ofReal_ne_top)
    (fun a => G.sum_baseUniformWeight_le_one (θ := i.1) _) (hbudget hrow hside hfar)
  have hdm : Measurable fun v : G.SpinState i => ENNReal.ofReal (G.activity i.1 v.1) :=
    ENNReal.measurable_ofReal.comp (hFac R hfit hrow hp n G i hG)
  unfold GasGround.spinStateMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hdm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrest := (lintegral_subtype_comap (μ := supportStateMeasure i.1) (hAllow R hfit hrow hp n G i hG)
    (fun p => E * (Bs p.1 p.2.2 * J p.1 p.2.1 * Q p.1))).trans_le (setLIntegral_le_lintegral _ _)
  refine le_trans (le_trans ?_ hrest) ?_
  · refine lintegral_mono fun v => ?_
    change ENNReal.ofReal (G.activity i.1 v.1) *
        (D v.1.2.1 * ENNReal.ofReal (G.weight (Function.update σ i (Sum.inr v)))) ≤
      E * (Bs v.1.1 v.1.2.2 * (G.labelIntegrand (G.familyOf σ) i.1 v.1.1 v.1.2.1 * D v.1.2.1) * Q v.1.1)
    by_cases hadm' : G.pairConstraint.IsAdmissible (Function.update σ i (Sum.inr v))
    swap
    · simp [GasGround.weight, hadm']
    have hs := hyC y hy5 R hR hxx n G hG _ hadm'
    have hfam := ClusterExpansionOfAStep.SharedGasSettings.isGasFamily_familyOf (H := G) hadm'
    rw [G.familyOf_update σ i v] at hs hfam
    have hw : ENNReal.ofReal (G.weight (Function.update σ i (Sum.inr v))) ≤
        settingMass (G.settingOf ((G.familyOf σ).insertClass i.1 v.1)) := by
      rw [GasGround.weight, if_pos hadm', G.familyOf_update σ i v]; exact ENNReal.ofReal_toReal_le
    have hmk : i.1.1 ⊆ markedBonds R G.cut := fun b hb => (Finset.mem_filter.mp (i.2.bad_subset_free hb)).1
    have hb := G.activity_mul_mass_le v.1 hfit.L_odd hn2 hrow hside hρ hp (by omega) hsep hc hmk T.gasRate _ _ hs hw
      (hyS y hy1 R hR n G σ i v.1 hG hadm hset hfam hapθ hs)
    rw [mul_comm (D v.1.2.1), ← mul_assoc]; refine (mul_le_mul_left hb (D v.1.2.1)).trans_eq ?_
    simp only [hE, hBs, hQ]; ring
  have hEfin : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne
  rw [lintegral_const_mul' _ _ hEfin]; exact (mul_le_mul_right hH1 E).trans_eq (mul_one _)
end YangMills.Construction.StepGas
end
