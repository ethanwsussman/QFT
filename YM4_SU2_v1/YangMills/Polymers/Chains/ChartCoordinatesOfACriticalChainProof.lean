import YangMills.Polymers.Chains.ChartsAtTheSameOffsets
open scoped Quaternion Topology Classical
namespace YangMills.Construction.BlockAverages
open AnalyticCellShares PatchLocality AnalyticChart LocalPartition in
theorem coldChainAtSmallCoordinates (hCrit : criticalChainsStatement)
    (hReadC : minimizerEqCriticalChainChartStatement) (hLocC : chartLocalityStatement)
    (hHess : hessianLowerBoundStatement) (hMix : localMixedDerivStatement) (hGauge : gaugeInvarianceOfShareStatement)
    (hLoc : cellShareIsLocalStatement) : ColdStepAtMirrorFrames.ColdChainAtSmallCoordinates := by
  intro a ha; obtain ⟨θ, del, Ca, hθ, hθ8, hd, hd8, hCa, L₁, hC⟩ := hCrit a ha
  obtain ⟨L₄, hL⟩ := hLoc a ha; obtain ⟨L₃, hRC⟩ := hReadC a θ del Ca ha hθ hθ8 hd hd8 hCa
  obtain ⟨L₆, hLC⟩ := hLocC; obtain ⟨L₉, hhes⟩ := hHess a ha
  set δ := del / 8 with hδdef
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, max L₁ (max L₃ (max L₄ (max L₆ L₉))), fun L hLo hge floor => ?_⟩
  simp only [max_le_iff] at hge; obtain ⟨g1,g3,g4,g6,g9⟩ := hge
  obtain ⟨lam, ρ₂, σ₂, hlam, hρ₂, hσ₂, hhes⟩ := hhes L hLo g9
  let ρ := min ρ₂ 1; have hρ : 0 < ρ := lt_min hρ₂ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  obtain ⟨sL, CL, Ck, hsL, hCL, hCk, hcrit, Ccmp, hCcmp, hcomp⟩ := hC L hLo g1
  obtain ⟨c₁, Cs, hc₁, hCs, hloc⟩ := hL L hLo g4
  obtain ⟨σR, N0, hσR, hN0, hr⟩ := hRC L hLo g3 CL ρ hCL hρ hρ1
  obtain ⟨c₃, Ck₁, hc₃, hCk₁, hlocC⟩ := hLC L hLo g6
  have hCm := hCs 1; have hCc := hCk₁ 1
  have hCk0 (m) : 0 ≤ Ck m := (hCk m).le
  set M : ℝ := Real.exp (del * ((1 : ℕ) : ℝ)) with hM; have hM0 : 0 ≤ M := (Real.exp_pos _).le
  let Cn := 2 * Ca
  have hCn : 0 < Cn := by unfold Cn; positivity
  let cN := min c₁ c₃ / 4; let σ := min (min sL (σR / 2)) (min 1 (min cN (cN / Cn)))
  have hσ0 : 0 < σ := by unfold σ cN; positivity
  have hcN : cN ≤ min c₁ c₃ := div_le_self (le_min hc₁.le hc₃.le) (by norm_num)
  have hc1 := hcN.trans (min_le_left _ _); have hc3 := hcN.trans (min_le_right _ _)
  have small {t : ℝ} (ht : t ≤ σ) : t ≤ cN :=
    ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  let R := mixedDerivConstant Cs Ck M
  let N₁ (k : ℕ) := max 1 (max (CellDistanceSums.expCellCount (del / 4) * R k)
    (max (R k) (max (Cs 0 * (1 + Cn) ^ 2) ((1 + Cn) * R 1))))
  have hN₁pos (k) : 0 < N₁ k := one_pos.trans_le (le_max_left _ _)
  have hN₁fit : ConstantsDominate del Cn Ck Cs N₁ := by
    have tailBound (k) : max (R k) (max (Cs 0 * (1 + Cn) ^ 2) ((1 + Cn) * R 1)) ≤ N₁ k :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨fun m => (le_max_left _ _).trans (le_max_right _ _), fun m => (le_max_left _ _).trans (tailBound m),
      (le_max_left _ _).trans ((le_max_right _ _).trans (tailBound 0)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (tailBound 1)), hN₁pos⟩
  let r₁ : ℕ := 1000
  let E := Real.exp (δ * r₁) ^ 2; let W := 1 + 4 * Cn
  have hW0 : 0 ≤ W := by unfold W; positivity

  -- One critical family controls both the shares and the minimizing coordinates.
  have pair : OnColdTopFields L σ fun F _ S s V =>
      ∃ U : ChainChart F, IsSliceCriticalPoint a θ del Ca s S V U ∧ PairData a θ del Ca CL σR s Ck Cs S V U ∧
        (∀ z ∈ S, localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ Cn * s) ∧
        (∀ z ∈ S, localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ cN) ∧
        HasColdMinimizer a ρ N0 s S V ∧ (∀ b ∈ chordBonds S, minimizingBondCoordinate a ρ S b V =
            bondChartCoord (referenceFieldChain S V) V b U (fun _ _ => 0) ∧
          ‖minimizingBondCoordinate a ρ S b V‖ ≤ N0 * s) := by
    intro F m S hFL hamb hm hreg s V hs hsσ hcold
    simp only [σ, le_min_iff] at hsσ; obtain ⟨⟨s1,s2⟩,s3,s4,s5⟩ := hsσ
    obtain ⟨U, hU, hB, hfam⟩ := hcrit F m S hFL hamb hm hreg s V hs s1 hcold
    have hn (z) (hz : z ∈ S) : localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ Cn * s :=
      WeightedChartBound.local_le hU.weighted hd.le hd8 hz
    have hn2 (z) (hz : z ∈ S) : localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ cN :=
      (hn z hz).trans ((le_div_iff₀' hCn).mp s5)
    have hl (Y) := hloc F m S hFL hamb hm hreg s V hs (s4.trans hc1) hcold U Y (fun hY => (hn2 Y hY).trans hc1)
    have hsR : s < σR := by linarith only [s2,hσR]
    have h0 := hr F m S hFL hamb hm hreg s V (fun _ _ => 0) hs hsR.le hcold (fun _ _ => by simpa using hs.le) U
    -- Near
    rw [AnalyticCellShares.rotatedField_zero] at h0
    have hreads : ReadsRotatedTops a θ del Ca CL σR S V := fun s' v U' h1 h2 h3 h4 h5 =>
      (hr F m S hFL hamb hm hreg s' V v h1 h2 h3 h4 U' h5).2.1
    have hmin (V' : F.GaugeField F.top) : ∃ X, IsMinimalChain a S V' X := by
      obtain ⟨X, hX, -⟩ := (minimalChainExistence F a S ha.le).2.2.2 V'; exact ⟨X, hX⟩
    exact ⟨U, hU, ⟨hs, hsR, hd.le, hcold, hCk0, hCs, hreads, hmin, hU.overTop hB, hl, hfam⟩,
      hn, hn2, (h0 (hU.overTop hB)).2.2⟩
  have hδ1 : δ ≤ del / 4 := by linarith only [hδdef, hd]
  have regular {N : ℕ → ℝ} (hfit : ConstantsDominate del Cn Ck Cs N) :
      OnColdTopFields L σ fun F _ S s V => HasRegularCellShares a δ s N S V := by
    intro F m S hFL hamb hm hreg s V hs hsσ hcold
    obtain ⟨U, _, P, hn, _⟩ := pair F m S hFL hamb hm hreg s V hs hsσ hcold
    exact hasRegularCellShares_of_pair P hMix hGauge symmetryInvarianceOfShare ha hamb (hFL ▸ hLo) hd hδ1 hCn hfit hn
  have readoutRadius {t : ℝ} (ht : t ≤ σ) : 4 * (Cn * t) ≤ min c₁ c₃ := by
    have := (le_div_iff₀ hCn).mp (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    unfold cN at this; linarith only [this]
  have off {A : BlockFrame} {T : Finset A.Cell} {b : A.Site A.depth × Fin 4} (hb : b ∉ chordBonds T) :
      minimizingBondCoordinate a ρ T b = fun _ => 0 := funext fun W => by
    unfold minimizingBondCoordinate minimizingCoordinates; split
    · rename_i h
      exact h.choose_spec.1 b hb
    · rfl
  let C := max (2 * N0 * E) (Ck₁ 1 * Ccmp)
  have hC0 : 0 < C := lt_max_of_lt_left (by unfold E; positivity)
  let B := max (2 * N₁ 0 * E) (Cs 1 * W * Ccmp)
  have hB : 0 < B := lt_max_of_lt_left (by have := hN₁pos 0; positivity)
  -- Compare shares and all bond coordinates with the same two critical families.
  have value : OnColdTopFields L σ fun F m S s V =>
      ∀ (F' : BlockFrame) (S' : Finset F'.Cell) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell)
        (r : ℕ), F'.blockSide = L → F'.depth = F.depth → IsAdmissibleAmbient F' → IsOrthantRegular S' m →
        IsCold S' F'.top s V' → AgreeOnBall S V S' V' Y Y' r →
        |minimalCellShare a S Y V - minimalCellShare a S' Y' V'| ≤ B * s ^ 2 * Real.exp (-δ * r) ^ 2 ∧
        ∀ b ∈ chordBonds S, enclosingCell b.1 = Y → ‖minimizingBondCoordinate a ρ S b V -
            minimizingBondCoordinate a ρ S' (depthSiteAtSameOffset Y Y' b.1, b.2) V'‖ ≤
            C * s * Real.exp (-δ * r) ^ 2 := by
    intro F m S hFL hamb hm hreg s V hs hsσ hcold F' S' V' Y Y' r hF'L ht hamb' hreg' hcold' hag
    obtain ⟨U, hU, P, hn, -, -, ord⟩ := pair F m S hFL hamb hm hreg s V hs hsσ hcold
    obtain ⟨U', hU', P', hn', -, -, ord'⟩ := pair F' m S' hF'L hamb' hm hreg' s V' hs hsσ hcold'
    by_cases hr : r < r₁
    · have small : 1 ≤ E * Real.exp (-δ * r) ^ 2 := by
        unfold E; rw [← mul_pow, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
        exact one_le_pow₀ (Real.one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) hδ.le)))
      have near {v d n K : ℝ} (hv : v ≤ n * d + n * d) (hn : 0 ≤ n) (hd : 0 ≤ d)
          (hb : 2 * n * E ≤ K) : v ≤ K * d * Real.exp (-δ * r) ^ 2 := by
        refine hv.trans ((le_mul_of_one_le_right (by positivity) small).trans ?_)
        rw [← mul_assoc, ← two_mul, ← mul_assoc, mul_right_comm _ d]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hd) (sq_nonneg _)
      constructor
      · obtain ⟨h1,h2⟩ := (regular hN₁fit F m S hFL hamb hm hreg s V hs hsσ hcold).2.2.2.2.2.2.2.1 Y
        obtain ⟨h3,h4⟩ := (regular hN₁fit F' m S' hF'L hamb' hm hreg' s V' hs hsσ hcold').2.2.2.2.2.2.2.1 Y'
        exact near ((abs_sub _ _).trans (add_le_add ((abs_of_nonneg h1).le.trans h2)
          ((abs_of_nonneg h3).le.trans h4))) (hN₁pos 0).le (sq_nonneg s) (le_max_left _ _)
      intro b hb _
      have hright (b') : ‖minimizingBondCoordinate a ρ S' b' V'‖ ≤ N0 * s := by
        by_cases hm' : b' ∈ chordBonds S'
        · exact (ord' b' hm').2
        · rw [off hm', norm_zero]; positivity
      exact near ((norm_sub_le _ _).trans (add_le_add (ord b hb).2 (hright _))) hN0.le hs.le (le_max_left _ _)
    have hfar := le_of_not_gt hr
    have hgap : offsetChartGapNorm S (referenceFieldChain S V) Y Y Y' U U' ≤ Ccmp * s * Real.exp (-δ * r) ^ 2 := by
      refine (hcomp F F' m S S' hFL hF'L ht hamb hamb' hm hreg hreg' s V V' Y Y' r hs
        (hsσ.trans ((min_le_left _ _).trans (min_le_left _ _))) hcold hcold'
        hfar hag U U' hU hU' Y (by rw [BlockLines.cellSupDist_self]; omega)).trans ?_
      rw [sq (Real.exp _), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold δ; exact le_of_eq (by ring)))
        (mul_nonneg hCcmp.le hs.le)
    obtain ⟨hval, hcoord⟩ := translatedReadouts (hF'L.trans hFL.symm) ht (hFL ▸ hLo) hamb hamb' hfar hag hs
      (mul_nonneg hCn.le hs.le) U U' hn hn' (readoutRadius hsσ) (hloc F m S hFL hamb hm hreg s V hs
      ((small hsσ).trans hc1) hcold) (hlocC F m S hFL hamb hm hreg s V hs ((small hsσ).trans hc3) hcold)
    constructor
    · rw [show s + 4 * (Cn * s) = W * s by unfold W; ring] at hval
      rw [(cellShare_base P Y).2, (cellShare_base P' Y').2]
      refine hval.trans ((mul_le_mul_of_nonneg_left hgap (mul_nonneg hCm (mul_nonneg hW0 hs.le))).trans ?_)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s)) (sq_nonneg _))
    intro b hb hcell; obtain ⟨hmem, hv⟩ := hcoord b hb hcell
    rw [(ord b hb).1, (ord' _ hmem).1]
    refine hv.trans ((mul_le_mul_of_nonneg_left hgap hCc).trans ?_); rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (sq_nonneg _)
  have hσ1 : σ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨D, gap⟩ := ColdStepAtMirrorFrames.TwoFieldComparison.cold_gap (E := ℝ)
    (σ / 8) (B * (3 / 2) ^ 2) N₁ (by positivity) (by positivity) (fun k => (hN₁pos k).le)
  let K := fun k => max (N₁ k) (max B (D k))

  -- The chart readout uses the same interval of rotations and the same comparison radius.
  set Rc : ℕ → ℝ := mixedDerivConstant Ck₁ Ck M with hRc
  have hRc0 (k) : 0 ≤ Rc k := AnalyticCellShares.mixedDerivConstant_nonneg hCk₁ hCk0 hM0 k
  obtain ⟨Dc, gapC⟩ := ColdStepAtMirrorFrames.TwoFieldComparison.cold_gap
    (E := imaginaryQuaternions) (σ / 8) C Rc (by positivity) hC0 hRc0
  have hδd : δ ≤ del := by linarith only [hδdef,hd]
  have coords : OnColdTopFields L σ fun F _ S _ V => HasRegularCoordinates a del ρ Rc S V := by
    intro F m S hFL hamb hm hreg s V hs hsσ hcold b hb
    obtain ⟨U, -, P, -, near, -⟩ := pair F m S hFL hamb hm hreg s V hs hsσ hcold
    have hl := hlocC F m S hFL hamb hm hreg s V hs ((small hsσ).trans hc3) hcold U b hb
      (fun hz => (near _ hz).trans hc3)
    -- Box
    refine P.localJet hMix (minimizingBondCoordinate a ρ S b) hCk₁ hl ?_ ?_
    · unfold topBondsAt
      split_ifs <;> simp [BlockLines.cellSupDist_self]
    intro s' v U' hp hhi hc hn hcr
    exact (hr F m S hFL hamb hm hreg s' V v hp hhi hc hn U' hcr).2.2.2 b hb |>.1
  have bound {A : BlockFrame} {T : Finset A.Cell} {W : A.GaugeField A.top}
      (hjet : HasRegularCoordinates a del ρ Rc T W) (b : A.Site A.depth × Fin 4) {k : ℕ} (hk : 1 ≤ k) :
      ColdStepAtMirrorFrames.TwoFieldComparison.BoundedJet k (Rc k) (minimizingBondCoordinate a ρ T b) W := by
    by_cases hb : b ∈ chordBonds T
    · refine ⟨(hjet b hb).1, fun c X hX => ((hjet b hb).2 k c X hk hX).trans ?_⟩
      exact mul_le_of_le_one_right (hRc0 k) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _)))
    · rw [off hb]; refine ⟨fun _ _ _ => analyticAt_const, fun c X hX => ?_⟩
      change ‖mixedBondDerivative (fun _ : A.GaugeField A.top => (0 : imaginaryQuaternions)) W c X‖ ≤ Rc k
      unfold mixedBondDerivative
      rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using hRc0 k

  -- Select a single sequence of constants for the two estimates and the requested floor.
  let N k := max (max (floor k) N0) (max (K k) (max C (max (Rc k) (Dc k))))
  have hN (k) : K k ≤ N k := (le_max_left _ _).trans (le_max_right _ _)
  have bounds (k) : C ≤ N k ∧ Rc k ≤ N k ∧ Dc k ≤ N k := by
    have h : max C (max (Rc k) (Dc k)) ≤ N k := (le_max_right _ _).trans (le_max_right _ _)
    exact (max_le_iff.mp h).imp id max_le_iff.mp
  have hfit := hN₁fit.mono (show ∀ k, N₁ k ≤ N k from fun k => (le_max_left _ _).trans (hN k))
  let σA := min (σ / 8) σ₂; have hmN : N0 ≤ N 0 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨lam, ρ, σA, 1, N, fun k => (le_max_left _ _).trans (le_max_left _ _),
    hδ, hδd.trans hd8, hlam, hρ, hρ1, by unfold σA; positivity, one_pos, hfit.pos, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsA hcold
  have hsσ₀ : s ≤ σ / 8 := hsA.trans (min_le_left _ _)
  have hsσ : s ≤ σ := hsσ₀.trans (div_le_self hσ0.le (by norm_num))
  have hσ₂' : σA ≤ σ₂ := min_le_right _ _
  obtain ⟨_, -, -, -, -, ⟨w, ⟨hw, hb, hm'⟩, hc, hu⟩, -⟩ := pair F m S hFL hamb hm hreg s V hs hsσ hcold
  have hh' := hhes F m S hFL hamb hm hreg s V hs (hsA.trans hσ₂') hcold
  have hodd : Odd F.blockSide := hFL ▸ hLo
  refine ⟨⟨w, ⟨hw, fun b h => (hb b h).trans (min_le_min le_rfl (mul_le_mul_of_nonneg_right hmN hs.le)), hm'⟩,
    hc, hu⟩, fun u du h1 h2 h3 h4 => hh' u du h1 h2 (fun b h => (h3 b h).trans (min_le_left _ _))
    (fun p h => (h4 p h).trans_le hσ₂'), regular hfit F m S hFL hamb hm hreg s V hs hsσ hcold, ?_, ?_⟩
  · intro b hb; obtain ⟨an, bd⟩ := (coords F m S hFL hamb hm hreg s V hs hsσ hcold) b hb
    refine ⟨an, fun k c X hk hX => (bd k c X hk hX).trans ?_⟩
    exact mul_le_mul (bounds k).2.1
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδd) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (hC0.le.trans (bounds k).1)
  intro F' S' V' Y Y' r hF'L ht hamb' hreg' hcold' hag; constructor
  · intro k h X hh hX
    have he1 : Real.exp (-δ * r) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mixedBondDerivative_zero, mixedBondDerivative_zero, derivativeScale, if_pos rfl]
      refine (value F m S hFL hamb hm hreg s V hs hsσ hcold F' S' V' Y Y' r hF'L ht hamb' hreg' hcold' hag).1.trans ?_
      rw [mul_comm B]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_right _ _).trans (hN 0))) (sq_nonneg s))
        (pow_le_of_le_one (Real.exp_pos _).le he1 (by norm_num)) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hfit.pos 0).le)
    let q := derivativeScale s k
    have hqk : k = 1 ∨ q = 1 := by by_cases h : k = 1; exact .inl h; exact .inr (by simp [q, derivativeScale, hk.ne', h])
    have hq : 0 < q := by unfold q derivativeScale; split_ifs <;> positivity
    -- Use exactly the coldness lost under translation at every order.
    have hsq : s ≤ q ∧ q ≤ 1 := by
      by_cases h : k = 1 <;> simp [q, derivativeScale, hk.ne', h, hsσ.trans hσ1]
    let t := s + 4 * (q * (σ / 8))
    have ht0 : 0 < t := by unfold t; positivity
    have htσ : t ≤ σ := by unfold t; linarith only [hsσ₀, mul_le_of_le_one_left hσ0.le hsq.2, hσ0]
    have htt : t ≤ 3 / 2 * q := by unfold t; linarith only [hsq.1, mul_le_of_le_one_right hq.le hσ1]
    have jet {A : BlockFrame} {T : Finset A.Cell} {Z : A.GaugeField A.top} {y : A.Cell}
        (H : HasRegularCellShares a δ t N₁ T Z) :
        ColdStepAtMirrorFrames.TwoFieldComparison.BoundedJet (2*k) (N₁ (2*k)) (minimalCellShare a T y) Z := by
      refine ⟨H.2.1 y, fun c X hX => ?_⟩; refine (H.2.2.2.2.2.2.1 y (2*k) c X (by omega) hX).trans ?_
      exact mul_le_of_le_one_right (hN₁pos _).le (Real.exp_le_one_iff.mpr (by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _)))
    have g := gap k hk (G := minimalCellShare a S Y) (G' := minimalCellShare a S' Y') hq hqk (Real.exp_pos _) he1 (le_refl t)
      (fun Z hz => jet (regular hN₁fit F m S hFL hamb hm hreg t Z ht0 htσ hz))
      (fun Z hz => jet (regular hN₁fit F' m S' hF'L hamb' hm hreg' t Z ht0 htσ hz))
      (fun Z Z' hz hz' ha => by
        refine (value F m S hFL hamb hm hreg t Z ht0 htσ hz F' S' Z' Y Y' r hF'L ht hamb' hreg' hz' ha).1.trans ?_
        calc
          _ ≤ B * (3 / 2 * q) ^ 2 * Real.exp (-δ * r) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htt 2) hB.le) (sq_nonneg _)
          _ = _ := by ring)
      hcold hcold' hag h X hh hX
    exact g.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_right _ _).trans (hN k))) hq.le) (Real.exp_pos _).le)
  intro h o i ho hb hbox hend; set z : F.Cell := Y + siteOfCoords F.top h with hz
  set z' : F'.Cell := Y' + siteOfCoords F'.top h with hz'; set d : ℕ := cellSupDist Y z with hdd
  have hdr : d ≤ r := (BlockLines.cellSupDist_comm Y z).trans_le (BlockWeights.cellSupDist_add_siteOfCoords_le Y h hbox)
  set r' : ℕ := r - d with hr'
  have hhd (l) : |h l| + r' ≤ (r : ℤ) := by
    have hl : |h l| ≤ (d : ℤ) := by
      rw [← displacement_of_withinRadius hag.1 Y hbox, hdd, BlockLines.cellSupDist_comm]
      exact PatchLocality.abs_cellDisplacement_le l
    omega
  have hcell : enclosingCell (fineBondAt Y h o i).1 = z := ChartOverTop.enclosingCell_blockPoint hodd z ho
  rw [hcell, ← Nat.cast_sub hdr]; have hr'0 : (0 : ℝ) ≤ r' := by positivity
  set b := fineBondAt Y h o i with hbdef; set b' := fineBondAt Y' h o i with hb'def
  have hbeq : (depthSiteAtSameOffset z z' b.1, b.2) = b' := by
    have e : cellOffset b.1 = o := ChartOverTop.cellOffset_blockPoint hodd z ho
    unfold cellOffset at e; rw [hcell] at e
    rw [depthSiteAtSameOffset, e]; rfl
  let G := minimizingBondCoordinate a ρ S b; let G' := minimizingBondCoordinate a ρ S' b'
  let x := Real.exp (-δ * r'); have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hr'0)
  -- Bound values at every radius before interpolating the derivatives.
  have comparison (t : ℝ) (W : F.GaugeField F.top) (W' : F'.GaugeField F'.top)
      (ht0 : 0 < t) (htσ : t ≤ σ) (hw : IsCold S F.top t W) (hw' : IsCold S' F'.top t W')
      (ha : AgreeOnBall S W S' W' Y Y' r) : ‖G W - G' W'‖ ≤ C * t * x ^ 2 := by
    have hv := (value F m S hFL hamb hm hreg t W ht0 htσ hw F' S' W' z z' r' hF'L ht hamb' hreg' hw'
      (agreeOnBall_shift ha hhd)).2 b hb hcell
    rwa [hbeq] at hv
  refine ⟨?_, fun k h' X hk hbx hX => ?_⟩
  · exact (comparison s V V' hs hsσ hcold hcold' hag).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (bounds 0).1 hs.le) (pow_le_of_le_one hx.le hx1 (by norm_num))
      (sq_nonneg _) (mul_nonneg (hC0.le.trans (bounds 0).1) hs.le))
  · have g := gapC k hk (G := G) (G' := G') (q := 1) one_pos (.inr rfl) hx hx1
      (show s + 4 * (1 * (σ / 8)) ≤ σ by linarith only [hsσ₀, hσ0])
      (fun W hw => bound (coords F m S hFL hamb hm hreg σ W hσ0 le_rfl hw) b (by omega))
      (fun W hw => bound (coords F' m S' hF'L hamb' hm hreg' σ W hσ0 le_rfl hw) b' (by omega))
      (fun W W' hw hw' ha => by
        rw [one_mul]
        exact (comparison σ W W' hσ0 le_rfl hw hw' ha).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0.le hσ1) (sq_nonneg _)))
      hcold hcold' hag h' X hbx hX
    rw [one_mul] at g; exact g.trans (mul_le_mul_of_nonneg_right (bounds k).2.2 hx.le)

open ChartCoordinates (ChartValues chartValues chartOfValues)
namespace EvaluationMixedDeriv
variable {F : BlockFrame}
theorem chartValues_shift (S : Finset F.Cell) (U : ChainChart F) {n : ℕ} (A : Fin n → ChainChart F) (t : Fin n → ℝ) :
    chartValues S (chartShiftAlong U A t) = chartValues S U + ∑ i, t i • chartValues S (A i) := by
  refine Prod.ext ?_ ?_
  · funext b; simp [chartValues, chartShiftAlong, Prod.fst_sum, Finset.sum_apply]
  · funext j b; simp [chartValues, chartShiftAlong, Prod.snd_sum, Finset.sum_apply]
theorem topVariationNorm_part_le {k p : ℕ} (B : Finset (F.Site F.top × Fin 4)) (z : F.Cell)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (δ : ℝ)
    (hδ : 0 ≤ δ) (r₀ : ℕ) (hB : ∀ b ∈ B, cellSupDist z b.1 ≤ r₀) (hp : 1 ≤ p) (f : Fin p → Fin k) :
    topVariationNorm B (bondSpread c X (iteratedFDeriv ℝ p (fun ζ : Fin k → ℝ => ζ) 0 fun l => Pi.single (f l) 1)) ≤
      Real.exp (δ * r₀) * Real.exp (-δ * bondListDistance z (c ∘ f)) := by
  have hpos : 0 ≤ Real.exp (δ * r₀) * Real.exp (-δ * bondListDistance z (c ∘ f)) := by positivity
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rcases eq_or_ne q 0 with rfl | hq
  · rw [iteratedFDeriv_one_apply, fderiv_fun_id]
    have he (b : F.Site F.top × Fin 4) : ‖bondSpread c X (Pi.single (f 0) 1) b.1 b.2‖ =
        if c (f 0) = b then 1 else 0 := by
      rw [AnalyticCellShares.bondSpread_single c X (f 0) b, apply_ite norm, hX (f 0), norm_zero]
    simp only [ContinuousLinearMap.id_apply, topVariationNorm, he, Finset.sum_ite_eq]
    split_ifs with hm
    · have h2 : bondListDistance z (c ∘ f) ≤ r₀ := Finset.sup_le fun l _ => by
        have : l = 0 := by omega
        subst this; exact hB _ hm
      have h3 : (bondListDistance z (c ∘ f) : ℝ) ≤ r₀ := by exact_mod_cast h2
      rw [← Real.exp_add]; exact Real.one_le_exp (show 0 ≤ δ * r₀ + -δ * bondListDistance z (c ∘ f) by nlinarith)
    · exact hpos
  · have hid : iteratedFDeriv ℝ (q + 1) (fun ζ : Fin k → ℝ => ζ) 0 = 0 := by
      rw [iteratedFDeriv_succ_eq_comp_right, show fderiv ℝ (fun ζ : Fin k → ℝ => ζ) =
        fun _ => ContinuousLinearMap.id ℝ (Fin k → ℝ) from funext fun _ => fderiv_fun_id]
      simp [iteratedFDeriv_const_of_ne hq]
    simp only [hid, zero_apply]; simpa [AnalyticCellShares.bondSpread_zero, topVariationNorm] using hpos
end EvaluationMixedDeriv
theorem localMixedDeriv_holds : localMixedDerivStatement := by
  open EvaluationMixedDeriv in
  intro F E _ _ _ S R z B Ck Dk U Φ δ r₀ k c X T hδ hCk hDk hΦ hX hB h0 hfine hcoarse hdec
  -- Differentiate in the finite space of bond readings. Its product structure
  -- keeps the chart and the top rotation separate at every order.
  let D := ChartValues S × (Fin k → ℝ); let x₀ := chartValues S U
  let Ψ (x : D) := Φ (chartOfValues S U (x₀ + x.1)) (bondSpread c X x.2)
  let τ (ζ : Fin k → ℝ) : D := (chartValues S (T ζ) + -x₀, ζ)
  have hline {n : ℕ} (y : Fin n → D) (A : Fin n → ChainChart F) (hy : ∀ i, chartValues S (A i) = (y i).1) :
      Ψ ∘ (Fintype.linearCombination ℝ y).toContinuousLinearMap =
        fun t => Φ (chartShiftAlong U A t) (topVariationAlong (fun i => bondSpread c X (y i).2) t) := by
    funext t
    change Φ (chartOfValues S U (chartValues S U + (∑ i, t i • y i).1)) (bondSpread c X (∑ i, t i • y i).2) = _
    rw [AnalyticCellShares.topVariationAlong_bondSpread]
    have hfst : (∑ i, t i • y i).1 = ∑ i, t i • chartValues S (A i) := by
      rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun i _ => congrArg (fun x => t i • x) (hy i).symm
    rw [hfst, Prod.snd_sum, ← chartValues_shift S U A t]
    exact hΦ.congr_of_agree _ _ _ (ChartCoordinates.chartOfValues_agreeOn _ _)
  have hΨ : AnalyticAt ℝ Ψ 0 := by
    let bs := Module.finBasis ℝ D; let A := fun i => chartOfValues S U (bs i).1
    let L := (Fintype.linearCombination ℝ (fun i => bs i)).toContinuousLinearMap
    have ha : AnalyticAt ℝ (Ψ ∘ L) 0 := by
      rw [hline (fun i => bs i) A (fun i => ChartCoordinates.chartValues_chartOfValues _ _ _)]
      exact hΦ.analyticAt A _
    let K := bs.equivFunL.toContinuousLinearMap
    have e : (Ψ ∘ L) ∘ K = Ψ := funext fun x => congrArg Ψ (bs.sum_equivFun x)
    rw [← e]
    exact ha.comp_of_eq (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := D)
      (F := Fin (Module.finrank ℝ D) → ℝ) K 0) (map_zero K)
  have hloc : AnalyticAt ℝ (fun ζ => chartValues S (T ζ)) 0 := by
    refine AnalyticAt.prod ?_ ?_
    · exact analyticAt_pi_iff.mpr fun b => hfine b.1 b.2
    · rw [analyticAt_pi_iff]; intro j; rw [analyticAt_pi_iff]
      exact fun b => hcoarse j.1 (by simp only [BlockFrame.top]; omega) b.1 b.2
  have hτ : AnalyticAt ℝ τ 0 := (hloc.add analyticAt_const).prod analyticAt_id
  have hτ0 : τ 0 = 0 := by simp [τ, x₀, ChartCoordinates.chartValues_congr h0]; rfl
  have hH : (fun ζ : Fin k → ℝ => Φ (T ζ) (bondSpread c X ζ)) = Ψ ∘ τ := funext fun ζ => by
    change _ = Φ (chartOfValues S U (x₀ + (chartValues S (T ζ) + -x₀))) (bondSpread c X ζ)
    rw [add_left_comm, add_neg_cancel, add_zero]
    exact (hΦ.congr_of_agree _ _ _ (ChartCoordinates.chartOfValues_agreeOn U (T ζ))).symm
  have hΨτ : AnalyticAt ℝ Ψ (τ 0) := by rwa [hτ0]
  set M : ℝ := Real.exp (δ * r₀) with hMdef; have hM0 : 0 ≤ M := (Real.exp_pos _).le
  refine ⟨by rw [hH]; exact hΨτ.comp hτ, ?_⟩
  intro m e' _; rw [hH, Calculus.iteratedFDeriv_comp_eq_sum (n := m) hΨτ.contDiffAt hτ.contDiffAt]
  unfold mixedDerivConstant; rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun cP _ => ?_)
  set v : Fin m → (Fin k → ℝ) := fun l => Pi.single (e' l) 1 with hv
  let y (i : Fin cP.length) := iteratedFDeriv ℝ (cP.partSize i) τ 0 (v ∘ cP.emb i)
  let A' (i : Fin cP.length) := TwistedTops.chartMixedDeriv T (partEmbedding e' cP i)
  have parts (i) : chartValues S (A' i) = (y i).1 ∧
      bondSpread c X (y i).2 = partSpread c X (partEmbedding e' cP i) := by
    have ha : ContDiffAt ℝ (cP.partSize i : WithTop ℕ∞) (fun ζ => chartValues S (T ζ) + -x₀) 0 :=
      (hloc.add analyticAt_const).contDiffAt
    have hb : ContDiffAt ℝ (cP.partSize i : WithTop ℕ∞) (fun ζ : Fin k → ℝ => ζ) 0 := contDiffAt_id
    unfold y τ
    rw [iteratedFDeriv_prodMk ha hb (i := cP.partSize i) le_rfl,
      iteratedFDeriv_add_const_apply (𝕜 := ℝ) (f := fun ζ => chartValues S (T ζ)) (cP.partSize_pos i) (-x₀)]
    exact ⟨AgreeingPairs.chartValues_chartMixedDeriv T hloc (partEmbedding e' cP i), rfl⟩
  let L := (Fintype.linearCombination ℝ y).toContinuousLinearMap
  have eL (i) : L (Pi.single i 1) = y i := (Fintype.linearCombination_apply_single ℝ y i 1).trans (one_smul ℝ _)
  have hterm : iteratedFDeriv ℝ cP.length Ψ (τ 0) y =
      localIteratedDeriv Φ U A' (fun i => partSpread c X (partEmbedding e' cP i)) := by
    have e := hline y A' fun i => (parts i).1; rw [funext (fun i => (parts i).2)] at e
    unfold localIteratedDeriv
    rw [← e, ColdStepAtMirrorFrames.FlowDerivative.iteratedFDeriv_comp_clm_zero Ψ L cP.length hΨ.contDiffAt, hτ0]
    simp only [eL]
  change ‖iteratedFDeriv ℝ cP.length Ψ (τ 0) y‖ ≤ _
  rw [hterm]; refine (hΦ.iteratedDeriv_le _ A' _).trans ?_
  have slot (i) : localDirectionSize S R B z (A' i) (partSpread c X (partEmbedding e' cP i)) ≤
      (Dk (cP.partSize i) + M) * Real.exp (-δ * bondListDistance z (c ∘ partEmbedding e' cP i)) := by
    have hp : 1 ≤ cP.partSize i := cP.partSize_pos i; rw [localDirectionSize, add_mul]
    exact add_le_add (hdec _ (partEmbedding e' cP i) hp)
      (topVariationNorm_part_le B z c X hX δ hδ r₀ hB hp (partEmbedding e' cP i))
  have hsum : (bondListDistance z (c ∘ e') : ℝ) ≤ ∑ i, (bondListDistance z (c ∘ partEmbedding e' cP i) : ℝ) := by
    have h1 : bondListDistance z (c ∘ e') ≤ ∑ i, bondListDistance z (c ∘ partEmbedding e' cP i) := by
      refine Finset.sup_le fun l _ => ?_; obtain ⟨i, j, rfl⟩ := cP.cover l
      have h2 : cellSupDist z (c (partEmbedding e' cP i j)).1 ≤ bondListDistance z (c ∘ partEmbedding e' cP i) :=
        Finset.le_sup (f := fun l' : Fin (cP.partSize i) => cellSupDist z ((c ∘ partEmbedding e' cP i) l').1)
          (Finset.mem_univ j)
      exact h2.trans (Finset.single_le_sum (f := fun i => bondListDistance z (c ∘ partEmbedding e' cP i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact_mod_cast h1
  have hprod : ∏ i, localDirectionSize S R B z (A' i) (partSpread c X (partEmbedding e' cP i)) ≤
      (∏ i, (Dk (cP.partSize i) + M)) * Real.exp (-δ * bondListDistance z (c ∘ e')) := by
    refine (Finset.prod_le_prod₀ (fun i _ => BlockAverages.localDirectionSize_nonneg S R B z _ _) (fun i _ => slot i)).trans ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
    · simpa only [← Finset.mul_sum] using mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hδ)
    · exact Finset.prod_nonneg fun i _ => add_nonneg (hDk _) hM0
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (hCk _)
end YangMills.Construction.BlockAverages
