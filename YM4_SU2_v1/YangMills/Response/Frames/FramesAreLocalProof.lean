import YangMills.Polymers.Defects.ReferenceReadsItsDataNearbyProof
import YangMills.Response.Frames.GaugeOfTheLeastChartProof
import YangMills.Response.Frames.CurvesOfTheFrames
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.Interpolation
variable {F : BlockFrame}
theorem frameBoundsStatement_holds (hMF : ReflectedFrameChainBounds) (hSm : framesSmallStatement)
    (hLoc : framesLocalStatement) (hSl : interpolatedSlopeBounds) : frameBoundsStatement := by
  intro a L c ha hL hL40 hc; obtain ⟨⟨-, -, hs₀, -, -, hK, -, hKk⟩, -⟩ := hc.classical
  obtain ⟨Csm, σs, hCsm, hσs0, hsmall⟩ := hSm a L c ha hL hc; obtain ⟨Cl, hCl, hlocal⟩ := hLoc a L c ha hL hc
  obtain ⟨Csl, σl, hCsl, hσl0, hslope⟩ := hSl a L c ha hL hL40 hc; set C := Csm + Cl + Csl + 1 with hCdef
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCf0 := SmallFrames.frameBoundConstant_pos hc
  refine ⟨frameBoundConstant c, C, min (min σs σl) (4 / 5 * c.s₀), hCf0, hC1,
    lt_min (lt_min hσs0 hσl0) (by positivity), ?_⟩
  intro σ x m t n₀ hσ hσ₀ hm hn₀ hgap hy1 F V hT hV
  obtain ⟨⟨hσsm, hσsl⟩, hσmax⟩ := (le_min_iff.mp hσ₀).imp le_min_iff.mp id
  have hσs : 5 / 4 * σ ≤ c.s₀ := by linarith only [hσmax]
  have hchain : ∀ F' : BlockFrame, IsCubicTopTorus L t n₀ F' → IsBlockTorus L F' := by
    rintro F' ⟨h1, _, n, h3, h4⟩; exact ⟨h1, n, by omega, h3⟩
  refine ⟨fun hbig => (hMF a L c ha hL hc F m σ V (hchain F hT) hm hσ hσs hbig hV).near_minimizer,
    hsmall σ m F V hσ hσsm hm hgap (hchain F hT) hV C (by rw [hCdef]; linarith),
    ?_, fun F' V' Y Y' r hT' hV' hag =>
      hlocal σ m F F' V V' Y Y' r hσ hσs hm (hchain F hT) (hchain F' hT')
        (hT'.2.1.trans hT.2.1.symm) hV hV' hag C (by rw [hCdef]; linarith)⟩
  intro s hs
  have hω : 0 ≤ frameDecayBound (frameBoundConstant c) c.δ₂ m := by unfold frameDecayBound; positivity
  have hsl := hslope σ m F V hσ hσsl hm hgap (hchain F hT) hV s hs
  have hle : Csl ≤ C := by rw [hCdef]; linarith
  refine ⟨fun b hb e he => ?_, fun b hb e he k u X hk hX => ?_⟩
  · have h := hsl b hb e he 0 (fun l => l.elim0) (fun l => l.elim0) (by omega) (fun l => l.elim0)
    simp only [bondDeriv_eq_of_order_zero, bondListDistance, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero', Nat.cast_zero,
      mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans (le_trans ?_ hy1)
    rw [← mul_assoc, mul_comm (x ^ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg x)) hω
  · exact (hsl b hb e he k u X hk hX).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hω) (Real.exp_pos _).le)

namespace LocalFrames
theorem bondFrameCoord_near_whole {a : ℝ} {L : ℕ} {c : ColdChainParameters} (ha : 1 ≤ a) (hL : Odd L) (hc : c.Admissible a L)
    (hMF : ReflectedFrameChainBounds) {m : ℕ} (hm : 16 ≤ m) {σ : ℝ} (hσ : 0 < σ) (hσs : 5 / 4 * σ ≤ c.s₀)
    (hF : IsBlockTorus L F) {V : F.GaugeField F.top} (hV : IsSmallCurvature (5 / 4 * σ) V)
    (b : F.Site F.depth × Fin 4) (hb : b ∈ chordBonds (finiteCells F)) :
    ‖bondFrameCoord a c.ρA m b V - torusCoordinate a c.ρA b V‖ ≤ 2 * c.K * σ * Real.exp (-(c.δ₂ * m)) ∧
    ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      ‖bondDeriv (bondFrameCoord a c.ρA m b) V e X - bondDeriv (torusCoordinate a c.ρA b) V e X‖ ≤
        frameBoundConstant c * Real.exp (-(c.δ₂ / 2 * m)) := by
  obtain ⟨⟨hρ0, hρ1, hs₀, hδ, hκ, hK, hC, hKk⟩, hcl⟩ := hc.classical
  have hCf0 := SmallFrames.frameBoundConstant_pos hc
  by_cases hbig : ∀ i, 4 * m + 5 < F.extent i
  · have hfacts := hMF a L c ha hL hc F m σ V hF hm hσ hσs hbig hV
    refine ⟨?_, fun k e X hk hk3 hX => ?_⟩
    · rw [Submodule.coe_norm, Submodule.coe_sub]; exact hfacts.deviation_le b hb
    · have h1 := (hfacts.near_minimizer b hb).2 k e X hk hk3 hX
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCf0.le); rw [Nat.cast_max]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (m : ℝ) (bondListDistance (enclosingCell b.1) e : ℝ)) hδ.le]
  · have hfun : bondFrameCoord a c.ρA m b = torusCoordinate a c.ρA b :=
      funext fun V' => if_neg hbig
    rw [hfun]; simp only [sub_self, norm_zero]
    refine ⟨by positivity, fun _ _ _ _ _ _ => by positivity⟩
end LocalFrames

namespace ReflectedImages
/-- A reflected edge is represented by its lower endpoint in the original box.
    In each coordinate there are only two lifts modulo the period. -/
theorem sourceOffset_spec {m : ℕ} (hm : 0 < m) (z : (reflectedFrame F m).Cell) (i l : Fin 4) :
    let a := (z l).valMinAbs
    let d := (Pi.single i 1 : Fin 4 → ℤ) l
    let u := sourceOffset m z i l
    |u| ≤ (m : ℤ) ∧ |u + d| ≤ (m : ℤ) ∧
      (a = u ∨ (((m : ℤ) ≤ a ∨ a ≤ -(m : ℤ)) ∧ (a = 2 * (m : ℤ) - u - d ∨ a = -(2 * (m : ℤ)) - u - d))) := by
  obtain ⟨lo, hi⟩ := (Reflection.reflectedCoord_facts hm (ReflectionOnBox.period_reflectedFrame (F := F) m l) (z l)).1
  dsimp only
  by_cases hl : l = i
  · subst l; by_cases hf : IsForwardOriented m z i
    all_goals
      simp only [sourceOffset, hf, if_true, if_false, Pi.single_eq_same, abs_le]
      unfold IsForwardOriented at hf; simp only [reflectCoord, abs_le] at hf ⊢
      split_ifs at * <;> omega
  · have e : sourceOffset m z i l = reflectCoord m (z l).valMinAbs := by
      unfold sourceOffset
      split <;> simp [Pi.single_eq_of_ne hl]
    rw [e, Pi.single_eq_of_ne hl, reflectCoord]; simp only [add_zero, sub_zero, abs_le]
    split_ifs <;> omega

theorem sourceOffset_within {m : ℕ} (hm : 0 < m) (z : (reflectedFrame F m).Cell) (i : Fin 4) : BondWithinRadius m
    (sourceOffset m z i, i) := ⟨fun l => (sourceOffset_spec hm z i l).1, fun l => (sourceOffset_spec hm z i l).2.1⟩
end ReflectedImages

private theorem reflectedCoordinateReadsBox :
  ∀ (F F' : BlockFrame) (m : ℕ) (a ρ : ℝ) (y : F.Cell) (y' : F'.Cell) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (o : Fin 4 → ℤ) (i : Fin 4), F.blockSide = F'.blockSide → F.depth = F'.depth →
    0 < m → (∀ u : (Fin 4 → ℤ) × Fin 4, BondWithinRadius m u →
      V (y + siteOfCoords F.top u.1) u.2 = V' (y' + siteOfCoords F'.top u.1) u.2) →
    minimizingBondCoordinate a ρ (finiteCells (reflectedFrame F m))
        (siteOfCoords (reflectedFrame F m).depth o, i) (reflectedField m y V) =
      minimizingBondCoordinate a ρ (finiteCells (reflectedFrame F' m))
        (siteOfCoords (reflectedFrame F' m).depth o, i) (reflectedField m y' V') := by
  rintro ⟨L, t, side⟩ ⟨L', t', side'⟩ m a ρ y y' V V' o i hL ht hm hag; simp only at hL ht
  subst hL; subst ht
  have hfield : @reflectedField ⟨L, t, side⟩ m y V = @reflectedField ⟨L, t, side'⟩ m y' V' := funext fun z => funext fun j => by
    erw [reflectedField_apply, reflectedField_apply]
    have e := hag _ (ReflectedImages.sourceOffset_within (F := ⟨L, t, side⟩) hm z j)
    by_cases hf : IsForwardOriented (F := ⟨L, t, side⟩) m z j
    · have hf' : IsForwardOriented (F := ⟨L, t, side'⟩) m z j := hf; rwa [if_pos hf, if_pos hf']
    · have hf' : ¬ IsForwardOriented (F := ⟨L, t, side'⟩) m z j := hf
      rw [if_neg hf, if_neg hf']; exact congrArg (fun g => g⁻¹) e
  exact congrArg (fun X => minimizingBondCoordinate a ρ (finiteCells (reflectedFrame ⟨L, t, side⟩ m))
    (siteOfCoords (reflectedFrame ⟨L, t, side⟩ m).depth o, i) X) hfield

open LocalFrames in
theorem framesLocalStatement_holds (hMF : ReflectedFrameChainBounds) : framesLocalStatement := by
  intro a L c ha hL hc; obtain ⟨⟨hρ0, hρ1, hs₀, hδ, hκ, hK, hC, hKk⟩, hcl⟩ := hc.classical
  have hCf0 := SmallFrames.frameBoundConstant_pos hc
  have hδ1 : c.δ₂ ≤ 1 := by linarith [hc.inequalities.1, hc.inequalities.2.1]
  have he3 : Real.exp (c.δ₂ / 4) ≤ 3 := by
    linarith [(Real.exp_le_exp.mpr (by linarith) : Real.exp (c.δ₂ / 4) ≤ Real.exp 1), Real.exp_one_lt_d9]
  set C := 14 * c.K + 6 * frameBoundConstant c + c.Kk 3 + 1 with hCdef; have hk3 := hKk 3
  refine ⟨C, by rw [hCdef]; linarith, ?_⟩
  intro σ m F F' V V' Y Y' r hσ hσs hm hF hF' ht hV hV' hag C' hCC star
  have cmp := (hcl F (5 / 4 * σ) V hF (by positivity) hσs hV).2.2.2 F' V' Y Y' r hF' ht hV' hag
  obtain ⟨hOdd, hs2⟩ := SmallFrames.blockSide_odd_and_extent_ge hL hF
  obtain ⟨hOdd', hs2'⟩ := SmallFrames.blockSide_odd_and_extent_ge hL hF'
  have hs0 := F.extent_ge_of_lower hs2 (by decide : 0 < 2)
  have hs0' := F'.extent_ge_of_lower hs2' (by decide : 0 < 2)
  have hr : ∀ i, 2 * r + 2 < F.extent i := fun i => (hag.1 i).resolve_left (Nat.ne_of_gt (hs0 i))
  have hr' : ∀ i, 2 * r + 2 < F'.extent i := fun i => (hag.2.1 i).resolve_left (Nat.ne_of_gt (hs0' i))
  have hbond := hag.2.2.2; have hLL := hF'.1.trans hF.1.symm
  have hchord (h o : Fin 4 → ℤ) (i : Fin 4) (hb : IsFineBondWithinRadius Y r h o i) :=
    (TwoTopLabels.fineBond_chord_iff hOdd hs2 hOdd' hs2' hLL Y Y' h o hb.1 i).mp hb.2.1
  have hsame : (∀ i, 4 * m + 5 < F.extent i) → (∀ i, 4 * m + 5 < F'.extent i) → ∀ (h o : Fin 4 → ℤ) (i : Fin 4),
      IsFineBondWithinRadius Y r h o i → (m : ℝ) < (r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) →
      stepFrame false a c.ρA m (fineBondAt Y h o i) V = stepFrame false a c.ρA m (fineBondAt Y' h o i) V' ∧
      ∀ (k : ℕ) (e : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ l, BondWithinRadius r (e l)) →
        bondDeriv (stepFrame false a c.ρA m (fineBondAt Y h o i)) V (bondsAt Y e) X =
          bondDeriv (stepFrame false a c.ρA m (fineBondAt Y' h o i)) V' (bondsAt Y' e) X := fun hbig hbig' h o i hbox hmb => by
    have off := torusOffsetsAboutCell_holds F r Y hOdd hr
    obtain ⟨c1, o1⟩ := off.1 h o i hbox.1
    obtain ⟨c2, o2⟩ := (torusOffsetsAboutCell_holds F' r Y' hOdd' hr').1 h o i (by rw [hLL]; exact hbox.1)
    have hD := (off.2.2.1 h hbox.2.2.1).2; rw [c1] at hmb
    have hmb' : m + cellSupDist Y (Y + siteOfCoords F.top h) < r := by exact_mod_cast lt_sub_iff_add_lt.mp hmb
    have hbound (l) : |h l| + m ≤ r := by
      have h1 : (h l).natAbs ≤ cellSupDist Y (Y + siteOfCoords F.top h) :=
        hD.symm ▸ Finset.le_sup (f := fun l => (h l).natAbs) (Finset.mem_univ l)
      rw [Int.abs_eq_natAbs]; omega
    have hagree {V₁ : F.GaugeField F.top} {V₂ : F'.GaugeField F'.top}
        (h12 : AgreeOnBall (finiteCells F) V₁ (finiteCells F') V₂ Y Y' r) :
        bondFrameCoord a c.ρA m (fineBondAt Y h o i) V₁ = bondFrameCoord a c.ρA m (fineBondAt Y' h o i) V₂ := by
      simp only [bondFrameCoord, if_pos hbig, if_pos hbig', reflectedBondCoord, reflectedBond, o1, o2, c1, c2]
      exact reflectedCoordinateReadsBox F F' m a c.ρA _ _ V₁ V₂ o i hLL.symm ht.symm
        (by omega) (AnalyticChart.agreeOnBall_shift h12 hbound).2.2.2
    refine ⟨hagree hag, fun k e X he => ?_⟩; unfold bondDeriv
    refine congrArg (fun G : (Fin k → ℝ) → imaginaryQuaternions =>
      iteratedFDeriv ℝ k G 0 (fun l => Pi.single l 1)) (funext fun τ => ?_)
    exact hagree ⟨hag.1, hag.2.1, hag.2.2.1, TwoTopLabels.leftTranslate_agree
      (F := F) (F' := F') (j := F.top) (j' := F'.top) (r := r) (by simpa only [BlockOffsets.period_top] using hr)
      (by simpa only [BlockOffsets.period_top] using hr') hbond e he X τ⟩
  have transfer {x p q B : ℝ} {u u' w w' : imaginaryQuaternions} (hx : 0 ≤ x) (hxr : x ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hB : 6 * p + q ≤ B) (hwhole : ‖w - w'‖ ≤ q * Real.exp (-(c.δ₂ / 2 * x))) (htrue : star = true → u = w ∧ u' = w')
    (hnear : star = false → ‖u - w‖ ≤ p * Real.exp (-(c.δ₂ / 2 * m)) ∧ ‖u' - w'‖ ≤ p * Real.exp (-(c.δ₂ / 2 * m)))
    (hfar : star = false → (∀ i, 4 * m + 5 < F.extent i) → (∀ i, 4 * m + 5 < F'.extent i) → (m : ℝ) < x → u = u') :
    ‖u - u'‖ ≤ B * Real.exp (-(c.δ₂ / 4 * x)) := by
    have hw : ‖w - w'‖ ≤ q * Real.exp (-(c.δ₂ / 4 * x)) :=
      hwhole.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hq)
    have hB' := mul_le_mul_of_nonneg_right hB (Real.exp_pos (-(c.δ₂ / 4 * x))).le
    cases star with
    | true =>
      obtain ⟨rfl, rfl⟩ := htrue rfl
      exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    | false =>
      by_cases hxm : x ≤ 2 * m + 1
      · obtain ⟨h1, h2⟩ := hnear rfl
        have he : Real.exp (-(c.δ₂ / 2 * m)) ≤ 3 * Real.exp (-(c.δ₂ / 4 * x)) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right he3 (Real.exp_pos _).le)
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_left hxm hδ.le]
        have htriangle := dist_triangle4_right u u' w w'; simp only [dist_eq_norm_sub] at htriangle
        refine htriangle.trans ?_; linarith [mul_le_mul_of_nonneg_left he hp]
      · have hrm : 2 * m + 1 < r := by exact_mod_cast (show 2 * (m : ℝ) + 1 < r by linarith)
        rw [hfar rfl (fun i => by have := hr i; omega) (fun i => by have := hr' i; omega)
          (by linarith [(show (0 : ℝ) ≤ m by positivity)]), sub_self, norm_zero]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
  refine ⟨fun h o i hbox => ?_, ?_, ?_⟩
  · have hch' := hchord h o i hbox
    have hW := cmp.coordinates h o i hbox; rw [← Submodule.coe_sub, ← Submodule.coe_norm] at hW ⊢
    have hx : (cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) : ℝ) ≤ r := by exact_mod_cast hbox.2.2.2.1
    refine transfer (sub_nonneg.mpr hx) (sub_le_self _ (by positivity))
      (p := 2 * c.K * σ) (q := 2 * c.K * σ) (by positivity) (by positivity) ?_
      (w := torusCoordinate a c.ρA (fineBondAt Y h o i) V) (w' := torusCoordinate a c.ρA (fineBondAt Y' h o i) V')
      (hW.trans ?_) (by rintro rfl; exact ⟨rfl, rfl⟩) ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hCC hσ.le)
      rw [hCdef]; nlinarith [mul_pos hCf0 hσ, mul_pos hk3 hσ]
    · exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hx)]))
        (Real.exp_pos _).le (by positivity)
    · rintro rfl
      have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (show -(c.δ₂ * m) ≤ -(c.δ₂ / 2 * m) by nlinarith [(show 0 ≤ c.δ₂ * m by positivity)]))
        (show 0 ≤ 2 * c.K * σ by positivity)
      exact ⟨(bondFrameCoord_near_whole ha hL hc hMF hm hσ hσs hF hV _ hbox.2.1).1.trans he,
        (bondFrameCoord_near_whole ha hL hc hMF hm hσ hσs hF' hV' _ hch').1.trans he⟩
    · rintro rfl h1 h2 hm'; exact (hsame h1 h2 h o i hbox hm').1
  · intro h o i k e X hbox hk1 hk3' he hX; have hch' := hchord h o i hbox
    have hx : (cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) : ℝ) ≤ r := by exact_mod_cast hbox.2.2.2.1
    refine transfer (sub_nonneg.mpr hx) (sub_le_self _ (by positivity)) hCf0.le hk3.le
      (by rw [hCdef] at hCC; linarith) (cmp.coordinateDerivatives h o i k e X hbox hk1 hk3' he hX)
      (by rintro rfl; exact ⟨rfl, rfl⟩) ?_ ?_
    · rintro rfl
      exact ⟨(bondFrameCoord_near_whole ha hL hc hMF hm hσ hσs hF hV _ hbox.2.1).2 k (bondsAt Y e) X hk1 hk3' hX,
        (bondFrameCoord_near_whole ha hL hc hMF hm hσ hσs hF' hV' _ hch').2 k (bondsAt Y' e) X hk1 hk3' hX⟩
    · rintro rfl h1 h2 hm'; exact (hsame h1 h2 h o i hbox hm').2 k e X he
  · intro hst hbig hbig' h o i hbox hmb; subst hst; exact hsame hbig hbig' h o i hbox hmb

open ReflectedImages in
theorem reflectedImagesOfBond :
  ∀ (F : BlockFrame) (m : ℕ) (y : F.Cell) (c : F.Cell × Fin 4), 2 ≤ m → (∀ i, 2 * m + 2 < F.extent i) →
    ∃ J : Finset ((reflectedFrame F m).Cell × Fin 4), J.card ≤ 16 ∧
      (∀ (V : F.GaugeField F.top) (X : imaginaryQuaternions) (z : (reflectedFrame F m).Cell) (i : Fin 4), (z, i) ∉ J →
        reflectedDirection m y V c X z i = 0) ∧
      (∀ (V : F.GaugeField F.top) (X : imaginaryQuaternions), ∀ p ∈ J, ‖reflectedDirection m y V c X p.1 p.2‖ = ‖X‖) ∧
      (∀ u : (Fin 4 → ℤ) × Fin 4, BondWithinRadius m u → c = (y + siteOfCoords F.top u.1, u.2) →
        (siteOfCoords (reflectedFrame F m).top u.1, u.2) ∈ J ∧ (∀ (V : F.GaugeField F.top) (X : imaginaryQuaternions),
          reflectedDirection m y V c X (siteOfCoords (reflectedFrame F m).top u.1) u.2 = X) ∧
        ∀ p ∈ J, p ≠ (siteOfCoords (reflectedFrame F m).top u.1, u.2) → m ≤ cellSupDist 0 p.1) ∧
      ((∀ u : (Fin 4 → ℤ) × Fin 4, BondWithinRadius m u → c ≠ (y + siteOfCoords F.top u.1, u.2)) →
        J = ∅ ∧ m ≤ cellSupDist y c.1) := fun F m y c hm hs => by
  have hm0 : 0 < m := by omega
  have hne (l) : NeZero ((reflectedFrame F m).period (reflectedFrame F m).top l) :=
    ⟨by rw [ReflectionOnBox.period_reflectedFrame]; omega⟩
  have hfin := (reflectedFrame F m).finite_site_of_neZero_period hne
  let J : Finset ((reflectedFrame F m).Cell × Fin 4) :=
    (Set.toFinite {p : (reflectedFrame F m).Cell × Fin 4 | sourceBond m y p.1 p.2 = c}).toFinset
  have hJ (p) : p ∈ J ↔ sourceBond m y p.1 p.2 = c := by simp [J]
  have hcoord (u : (Fin 4 → ℤ) × Fin 4) (hu : BondWithinRadius m u) (hc : c = (y + siteOfCoords F.top u.1, u.2))
      (p) (hp : p ∈ J) : p.2 = u.2 ∧ ∀ l, (p.1 l).valMinAbs = u.1 l ∨
        (((m : ℤ) ≤ (p.1 l).valMinAbs ∨ (p.1 l).valMinAbs ≤ -(m : ℤ)) ∧
          p.1 l = ((2 * (m : ℤ) - u.1 l - (Pi.single u.2 1 : Fin 4 → ℤ) l : ℤ) :
            ZMod ((reflectedFrame F m).period (reflectedFrame F m).top l))) := by
    have h1 := (hJ p).mp hp; rw [sourceBond, hc] at h1
    have hp2 : p.2 = u.2 := (Prod.ext_iff.mp h1).2
    have h4 : sourceOffset m p.1 p.2 = u.1 := TwoTopLabels.siteOfCoords_injOn (F := F) (j := F.top) (r := m)
        (by simpa only [BlockOffsets.period_top] using hs) (sourceOffset_within hm0 p.1 p.2).1 hu.1
        (add_left_cancel (Prod.ext_iff.mp h1).1)
    refine ⟨hp2, fun l => ?_⟩
    have lift := (sourceOffset_spec hm0 p.1 p.2 l).2.2; rw [h4, hp2] at lift
    rcases lift with e | ⟨far, e⟩
    · exact Or.inl e
    refine Or.inr ⟨far, ?_⟩; rw [← ZMod.coe_valMinAbs (p.1 l)]
    rcases e with e | e
    · rw [e]
    rw [e, ZMod.intCast_eq_intCast_iff_dvd_sub, ReflectionOnBox.period_reflectedFrame]
    exact ⟨1, by push_cast; ring⟩
  refine ⟨J, ?_, @fun V X z i hz => ?_, @fun V X p hp => ?_, @fun u hu hc => ?_, fun hno => ?_⟩
  · rcases J.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    · let u := (sourceOffset m p.1 p.2, p.2); have hu : BondWithinRadius m u := sourceOffset_within hm0 p.1 p.2
      have hc : c = (y + siteOfCoords F.top u.1, u.2) := ((hJ p).mp hp).symm
      -- The signs of the four folds distinguish all lifts of the same bond.
      let code (p : (reflectedFrame F m).Cell × Fin 4) (l : Fin 4) :=
        decide ((p.1 l).valMinAbs = u.1 l)
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.univ) code
        (fun _ _ => Finset.mem_univ _) (fun p hp q hq he => ?_)) (by simp)
      obtain ⟨hp2, ep⟩ := hcoord u hu hc p hp; obtain ⟨hq2, eq⟩ := hcoord u hu hc q hq
      refine Prod.ext (funext fun l => ?_) (hp2.trans hq2.symm)
      have same : (p.1 l).valMinAbs = u.1 l ↔ (q.1 l).valMinAbs = u.1 l := by
        simpa only [code, decide_eq_decide] using congrFun he l
      by_cases h : (p.1 l).valMinAbs = u.1 l
      · rw [← ZMod.coe_valMinAbs (p.1 l), ← ZMod.coe_valMinAbs (q.1 l), h, same.mp h]
      · exact ((ep l).resolve_left h).2.trans ((eq l).resolve_left (mt same.mpr h)).2.symm
  · have : sourceBond m y z i ≠ c := fun h => hz ((hJ (z, i)).mpr h)
    simp only [reflectedDirection, if_neg this]
  · simp only [reflectedDirection, if_pos ((hJ p).mp hp)]; split_ifs
    · rfl
    · rw [norm_neg, MinimalChart.norm_adjointMap]
  · obtain ⟨hfw, hoff⟩ := ReflectionOnBox.sourceOffset_of_within (F := F) hm0 hu
    have hread : sourceBond m y (siteOfCoords (reflectedFrame F m).top u.1) u.2 = c := by rw [sourceBond, hoff, hc]
    refine ⟨(hJ _).mpr hread, fun V X => ?_, fun p hp hne => ?_⟩
    · simp only [reflectedDirection, if_pos hread, if_pos hfw]
    · obtain ⟨h2, h3⟩ := hcoord u hu hc p hp
      obtain ⟨l, hl⟩ : ∃ l, (p.1 l).valMinAbs ≠ u.1 l := Decidable.byContradiction fun hcon => by
        push Not at hcon; refine hne (Prod.ext (funext fun l => ?_) h2)
        have := ZMod.coe_valMinAbs (p.1 l); rw [hcon l] at this; exact this.symm
      have lim := PatchLocality.abs_cellDisplacement_le (z := (0 : (reflectedFrame F m).Cell)) (y := p.1) l
      rw [cellDisplacement, sub_zero, PatchLocality.cellSupDist_comm] at lim
      suffices habs : (m : ℤ) ≤ |(p.1 l).valMinAbs| by exact_mod_cast habs.trans lim
      rcases ((h3 l).resolve_left hl).1 with h | h
      · exact h.trans (le_abs_self _)
      · exact (show (m : ℤ) ≤ -(p.1 l).valMinAbs by omega).trans (neg_le_abs _)
  · refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      hno _ (sourceOffset_within hm0 p.1 p.2) ((hJ p).mp hp).symm, ?_⟩
    by_contra hcon; have hlt : cellSupDist y c.1 < m := by omega
    rw [PatchLocality.cellSupDist_comm] at hlt
    have hel (l) : |cellDisplacement y c.1 l| < (m : ℤ) :=
      (PatchLocality.abs_cellDisplacement_le l).trans_lt (by exact_mod_cast hlt)
    refine hno (cellDisplacement y c.1, c.2) ⟨fun l => (hel l).le, fun l => ?_⟩ ?_
    · simp only [Pi.add_apply]
      have hstep := PeriodicLattice.IsometryInvariance.abs_single_one_le c.2 l; have := hel l
      exact (abs_add_le _ _).trans (by omega)
    · exact Prod.ext (PatchLocality.add_siteOfCoords_cellDisplacement y c.1).symm rfl

theorem derivThroughReflection :
  ∀ (F : BlockFrame) (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G : (reflectedFrame F m).GaugeField (reflectedFrame F m).top → E),
    2 ≤ m → (∀ i, 2 * m + 2 < F.extent i) → IsBondAnalyticAt G (reflectedField m y V) →
    IsBondAnalyticAt (fun V' => G (reflectedField m y V')) V ∧
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (J : Fin k → Finset ((reflectedFrame F m).Cell × Fin 4)),
      (∀ l z i, (z, i) ∉ J l → reflectedDirection m y V (c l) (X l) z i = 0) →
      bondDeriv (fun V' => G (reflectedField m y V')) V c X =
        ∑ r ∈ Fintype.piFinset J, bondDeriv G (reflectedField m y V) r
          (fun l => reflectedDirection m y V (c l) (X l) (r l).1 (r l).2) := by
  intro F m y V E _ _ _ G hm hs hG
  letI : ∀ i, NeZero ((reflectedFrame F m).period (reflectedFrame F m).top i) :=
    fun i => ⟨by rw [BlockFrame.top_period_eq_extent]; change 4 * m ≠ 0; omega⟩
  have jets (k : ℕ) (c : Fin k → F.Cell × Fin 4) (X : Fin k → imaginaryQuaternions)
    (J : Fin k → Finset ((reflectedFrame F m).Cell × Fin 4)) (hz : ∀ l z i, (z, i) ∉ J l → reflectedDirection m y V
    (c l) (X l) z i = 0) := directionFieldJets hG J (fun l => reflectedDirection m y V (c l) (X l)) hz
  have eq (k : ℕ) (c : Fin k → F.Cell × Fin 4) (X : Fin k → imaginaryQuaternions) :
      (fun τ => G (reflectedField m y (leftTranslate (bondSpread c X τ) V))) =
        fun τ => G (leftTranslate (fun z i => ∑ l, τ l • reflectedDirection m y V (c l) (X l) z i)
          (reflectedField m y V)) :=
    funext fun τ => congrArg G (reflectedField_leftTranslate m y V c X τ)
  refine ⟨@fun k c X => ?_, @fun k c X J hz => ?_⟩
  · choose J _ hzero _ _ _ using fun l => reflectedImagesOfBond F m y (c l) hm hs
    change AnalyticAt ℝ (fun τ => G (reflectedField m y (leftTranslate (bondSpread c X τ) V))) 0
    rw [eq]; exact (jets k c X J (fun l => hzero l V (X l))).1
  · unfold bondDeriv; rw [eq]; exact (jets k c X J hz).2

namespace ReflectedFrame
alias fineBondAt_self := TopLevelSites.fineBondAt_enclosingCell_cellOffset
theorem fineBondAt_reflected (m : ℕ) (x : F.Site F.depth) (i : Fin 4) :
    fineBondAt (0 : (reflectedFrame F m).Cell) 0 (cellOffset x) i = reflectedBond m (x, i) := by
  unfold fineBondAt reflectedBond
  rw [BlockAverages.siteOfCoords_zero, add_zero, SmallFrames.cellCentre_zero, zero_add]
theorem norm_sum_le_card_mul {ι E : Type} [NormedAddCommGroup E] (A : Finset ι) (f : ι → E) (B : ℝ)
    (h : ∀ r ∈ A, ‖f r‖ ≤ B) : ‖∑ r ∈ A, f r‖ ≤ A.card * B := by
  simpa only [nsmul_eq_mul] using (norm_sum_le A f).trans (Finset.sum_le_card_nsmul A _ B h)
theorem card_piFinset_le {α : Type} {k : ℕ} (J : Fin k → Finset α) (h : ∀ l, (J l).card ≤ 16) :
    ((Fintype.piFinset J).card : ℝ) ≤ 16 ^ k := by
  rw [Fintype.card_piFinset]
  have : ∏ l, (J l).card ≤ ∏ _l : Fin k, 16 := Finset.prod_le_prod fun l _ => h l
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
end ReflectedFrame

open ReflectedFrame in
theorem reflectedFrameChainBounds_holds : ReflectedFrameChainBounds := by
  intro a L c ha hL hc F m σ V hF hm hσ hσs hbig hV
  obtain ⟨⟨hρ0, hρ1, hs₀, hδ, hκ, hK, hC, hKk⟩, hcl⟩ := hc.classical
  have hκ0 : 0 < c.κ₂ := lt_of_lt_of_le (by positivity) hκ
  have hδκ : c.δ₂ / 2 ≤ c.κ₂ := by linarith
  obtain ⟨hOddF, hs2⟩ := SmallFrames.blockSide_odd_and_extent_ge hL hF
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs2 i; omega
  have hbig2 : ∀ i, 2 * m + 2 < F.extent i := fun i => by have := hbig i; omega
  have hspos : 0 < 5 / 4 * σ := by positivity
  have hM : IsBlockTorus L (reflectedFrame F m) := ⟨hF.1, 4 * m, by omega, fun _ => rfl⟩
  obtain ⟨hOddM, hMs2⟩ := SmallFrames.blockSide_odd_and_extent_ge hL hM
  have hσA : 5 / 4 * σ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  have hcold (y : F.Cell) : IsSmallCurvature (5 / 4 * σ) (reflectedField m y V) :=
    reflectedField_smallCurvature F m y V _ (by omega) hV
  have hmir := fun y : F.Cell => hcl (reflectedFrame F m) (5 / 4 * σ) (reflectedField m y V) hM hspos hσs (hcold y)
  have hcmp := fun y : F.Cell => (hcl F (5 / 4 * σ) V hF hspos hσs hV).2.2.2 (reflectedFrame F m)
    (reflectedField m y V) y 0 m hM rfl (hcold y) (reflectedFieldAgreesOnBox m y V (by omega) hbig2)
  have hchain := fun y : F.Cell =>
    hc.estimates (reflectedFrame F m) (5 / 4 * σ) (reflectedField m y V) hM hspos hσA (hcold y)
  have hchart (b) (hb : b ∈ chordBonds (finiteCells F)) :
      reflectedBond m b ∈ chordBonds (finiteCells (reflectedFrame F m)) := by
    have ho := (GaugeFixing.cellOffset_mem_and_eq hs0 hOddF b.1).1
    have he := TwoTopLabels.fineBond_chord_iff hOddF hs2 hOddM hMs2 rfl (enclosingCell b.1) 0 0 _ ho b.2
    rw [fineBondAt_self hOddF hs2, fineBondAt_reflected] at he; exact he.mp hb
  have hfc (b : F.Site F.depth × Fin 4) : bondFrameCoord a c.ρA m b = fun V' =>
      minimizingBondCoordinate a c.ρA (finiteCells (reflectedFrame F m)) (reflectedBond m b)
        (reflectedField m (enclosingCell b.1) V') := funext fun V' => by
    simp only [bondFrameCoord, if_pos hbig, reflectedBondCoord]
  have hanM (b) (hb : b ∈ chordBonds (finiteCells F)) : IsBondAnalyticAt
      (minimizingBondCoordinate a c.ρA (finiteCells (reflectedFrame F m)) (reflectedBond m b))
      (reflectedField m (enclosingCell b.1) V) := ((hchain (enclosingCell b.1)).coordinates _ (hchart b hb)).1
  have hanF (b) (hb : b ∈ chordBonds (finiteCells F)) : IsBondAnalyticAt (bondFrameCoord a c.ρA m b) V := by
    rw [hfc b]; exact (derivThroughReflection F m _ V imaginaryQuaternions _ (by omega) hbig2 (hanM b hb)).1
  have hzero_cell := SmallFrames.enclosingCell_reflectedBond hOddF hs2 hm
  have hsetup (b) (hb : b ∈ chordBonds (finiteCells F)) :
      IsFineBondWithinRadius (enclosingCell b.1) m 0 (cellOffset b.1) b.2 := by
    have ho := (GaugeFixing.cellOffset_mem_and_eq hs0 hOddF b.1).1
    exact TorusOffsets.fineBondWithinRadius hOddF hbig2
      (r := 0) (by omega) le_rfl (fun _ => by simp) ho (by rw [fineBondAt_self hOddF hs2]; exact hb)
  have hsharp (b) (hb : b ∈ chordBonds (finiteCells F)) :
      ‖frameDeviation a c.ρA m b V‖ ≤ 2 * c.K * σ * Real.exp (-(c.δ₂ * m)) := by
    have h1 := (hcmp (enclosingCell b.1)).coordinates 0 _ b.2 (hsetup b hb)
    rw [fineBondAt_self hOddF hs2, BlockLines.cellSupDist_self, fineBondAt_reflected] at h1
    unfold frameDeviation; rw [congrFun (hfc b) V, norm_sub_rev]
    refine h1.trans ?_; simp only [Nat.cast_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hKs0 : 0 < c.Kk 1 + c.Kk 2 + c.Kk 3 := by positivity [hKk 1, hKk 2, hKk 3]
  have hCf1 : 2 * c.K + c.Kk 3 + (16 ^ 3 + 1) * (c.Kk 1 + c.Kk 2 + c.Kk 3) = frameBoundConstant c := rfl
  have hk3 := hKk 3
  -- Split the reflected derivative once. The principal tuple preserves the
  -- original distance, and all other tuples are at distance at least m.
  have estimates (b) (hb : b ∈ chordBonds (finiteCells F)) (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k →
    imaginaryQuaternions) (hk1 : 1 ≤ k) (hX : AreUnitVectors X) : ‖bondDeriv (bondFrameCoord a c.ρA m b) V e X‖ ≤
    16 ^ k * c.Kk k * Real.exp (-(c.κ₂ * bondListDistance (enclosingCell b.1) e)) ∧
    (k ≤ 3 → ‖bondDeriv (bondFrameCoord a c.ρA m b) V e X - bondDeriv (torusCoordinate a c.ρA b) V e X‖ ≤
    frameBoundConstant c * Real.exp (-(c.δ₂ / 4 * ((m : ℝ) + max m (bondListDistance (enclosingCell b.1) e))))) := by
    have hbox := hsetup b hb
    have hKs := SmallFrames.lowOrder_le_sum hKk hk1
    have hE (d : ℝ) (hd : (m : ℝ) ≤ d) : Real.exp (-(c.κ₂ * d)) ≤ Real.exp (-(c.δ₂ / 4 * (m + d))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      nlinarith [mul_le_mul_of_nonneg_left hd hδ.le, mul_le_mul_of_nonneg_right hδκ (hmR.trans hd)]
    have hdec := (hcl F (5 / 4 * σ) V hF hspos hσs hV).2.2.1 b hb k e X hk1 hX
    choose J hcard hzero hnorm hown hno using fun l => reflectedImagesOfBond F m (enclosingCell b.1) (e l) (by omega) hbig2
    have hsum := (derivThroughReflection F m (enclosingCell b.1) V imaginaryQuaternions _ (by omega) hbig2 (hanM b hb)).2 k e X J
      (fun l z i hz => hzero l V (X l) z i hz)
    rw [← hfc b] at hsum
    have hCfK : c.Kk 1 + c.Kk 2 + c.Kk 3 ≤ frameBoundConstant c := by
      rw [← hCf1]; linarith [(hKs0.le : 0 ≤ c.Kk 1 + c.Kk 2 + c.Kk 3)]
    have bound (r) (hr : r ∈ Fintype.piFinset J) (d : ℕ)
      (hd : d ≤ bondListDistance (0 : (reflectedFrame F m).Cell) r) : ‖bondDeriv (minimizingBondCoordinate a c.ρA
      (finiteCells (reflectedFrame F m)) (reflectedBond m b)) (reflectedField m (enclosingCell b.1) V) r (fun l =>
      reflectedDirection m (enclosingCell b.1) V (e l) (X l) (r l).1 (r l).2)‖ ≤ c.Kk k * Real.exp (-(c.κ₂ * d)) := by
      have hu : AreUnitVectors fun l =>
          reflectedDirection m (enclosingCell b.1) V (e l) (X l) (r l).1 (r l).2 := fun l => by
        rw [hnorm l V (X l) (r l) (Fintype.mem_piFinset.mp hr l)]; exact hX l
      refine ((hmir (enclosingCell b.1)).2.2.1 (reflectedBond m b) (hchart b hb) k r _ hk1 hu).trans ?_
      rw [hzero_cell b]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hκ0.le))) (hKk k).le
    by_cases hall : ∀ l, IsCoarseBondInBox (enclosingCell b.1) m (e l)
    · choose u hu he using hall
      have hown' := fun l => hown l (u l) (hu l) (he l)
      let own : Fin k → (reflectedFrame F m).Cell × Fin 4 :=
        fun l => (siteOfCoords (reflectedFrame F m).top (u l).1, (u l).2)
      have hownmem : own ∈ Fintype.piFinset J := Fintype.mem_piFinset.mpr fun l => (hown' l).1
      have hD : bondListDistance (enclosingCell b.1) e ≤ m := Finset.sup_le fun l _ => by
        rw [he l]; exact CellTerms.ReferenceLocality.cellSupDist_add_siteOfCoords_le _ _ m (hu l).1
      have far (r) (hr : r ∈ Fintype.piFinset J) (hne : r ≠ own) :
          m ≤ bondListDistance (0 : (reflectedFrame F m).Cell) r := by
        obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
        exact ((hown' l).2.2 (r l) (Fintype.mem_piFinset.mp hr l) hl).trans
          (Finset.le_sup (f := fun l => cellSupDist (0 : (reflectedFrame F m).Cell) (r l).1) (Finset.mem_univ l))
      rw [hsum]; constructor
      · rw [mul_assoc]
        refine (norm_sum_le_card_mul (Fintype.piFinset J) _ _ fun r hr =>
          bound r hr (bondListDistance (enclosingCell b.1) e) ?_).trans
          (mul_le_mul_of_nonneg_right (card_piFinset_le J hcard) (by positivity [hKk k]))
        by_cases hro : r = own
        · subst r
          refine Finset.sup_le fun l _ => ?_; rw [he l]
          refine le_trans ?_ (Finset.le_sup
            (f := fun l => cellSupDist (0 : (reflectedFrame F m).Cell) (own l).1) (Finset.mem_univ l))
          have hdist := (TorusOffsets.cellSupDist_add_siteOfCoords (v := (u l).1) (r := m)
            (0 : (reflectedFrame F m).Cell) (hu l).1 (fun _ => by change 2 * m < 4 * m; omega)).2
          rw [zero_add] at hdist
          exact le_of_eq ((TorusOffsets.cellSupDist_add_siteOfCoords (r := m) (v := (u l).1)
            (enclosingCell b.1) (hu l).1 (fun i => by have := hbig i; omega)).2.trans hdist.symm)
        · exact hD.trans (far r hr hro)
      intro hk3'; rw [← Finset.add_sum_erase _ _ hownmem]
      have hT : (fun l => reflectedDirection m (enclosingCell b.1) V (e l) (X l) (own l).1 (own l).2) = X :=
        funext fun l => (hown' l).2.1 V (X l)
      rw [hT]; have hbonds : bondsAt (enclosingCell b.1) u = e := funext fun l => (he l).symm
      have hbondsM : bondsAt (0 : (reflectedFrame F m).Cell) u = own := funext fun l => by simp [bondsAt, own]
      have h2 := (hcmp (enclosingCell b.1)).coordinateDerivatives 0 _ b.2 k u X hbox hk1 hk3' (fun l => hu l) hX
      rw [fineBondAt_self hOddF hs2, BlockLines.cellSupDist_self, fineBondAt_reflected, hbonds, hbondsM] at h2
      have hS2 := norm_sum_le_card_mul ((Fintype.piFinset J).erase own) _ _ fun r hr =>
        bound r (Finset.mem_erase.mp hr).2 m
          (far r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1)
      have hcardE : (((Fintype.piFinset J).erase own).card : ℝ) ≤ 16 ^ 3 := by
        have h1 : (((Fintype.piFinset J).erase own).card : ℝ) ≤ ((Fintype.piFinset J).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
        exact h1.trans ((card_piFinset_le J hcard).trans (pow_le_pow_right₀ (by norm_num) hk3'))
      rw [max_eq_left hD, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_; rw [norm_sub_rev]
      refine (add_le_add h2 hS2).trans ?_
      have h9 : c.Kk 3 + 16 ^ 3 * (c.Kk 1 + c.Kk 2 + c.Kk 3) ≤ frameBoundConstant c := by rw [← hCf1]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
      rw [add_mul, mul_assoc (16 ^ 3 : ℝ)]
      refine add_le_add (le_of_eq ?_) (mul_le_mul hcardE
        (mul_le_mul (hKs hk3') (hE m le_rfl) (Real.exp_pos _).le hKs0.le) (by positivity [hKk k]) (by norm_num))
      simp only [Nat.cast_zero, sub_zero]; ring_nf
    · push Not at hall; obtain ⟨l₀, hl₀⟩ := hall
      have hnb := hno l₀ fun u hu h => hl₀ ⟨u, hu, h⟩
      have hpi : Fintype.piFinset J = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
        have := Fintype.mem_piFinset.mp hr l₀; rw [hnb.1] at this; simp at this
      rw [hsum, hpi, Finset.sum_empty, zero_sub, norm_neg, norm_zero]
      refine ⟨by positivity [hKk k], fun hk3' => ?_⟩
      have hD : m ≤ bondListDistance (enclosingCell b.1) e := hnb.2.trans
        (Finset.le_sup (f := fun l => cellSupDist (enclosingCell b.1) (e l).1) (Finset.mem_univ l₀))
      rw [max_eq_right hD]
      exact hdec.trans (mul_le_mul ((hKs hk3').trans hCfK) (hE _ (by exact_mod_cast hD))
        (Real.exp_pos _).le (hKs0.le.trans hCfK))
  refine ⟨fun b hb => ?_, hsharp, hanF, fun b hb k e X hk hX => (estimates b hb k e X hk hX).1⟩
  refine ⟨?_, fun k e X hk hk3' hX => (estimates b hb k e X hk hX).2 hk3'⟩
  · refine (hsharp b hb).trans ?_
    have h5 : 2 * c.K ≤ frameBoundConstant c := by rw [← hCf1]; linarith
    unfold frameDecayBound; rw [mul_right_comm (2 * c.K) σ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h5
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by linarith)) hσ.le
end YangMills.Construction.ColdStepAtMirrorFrames
