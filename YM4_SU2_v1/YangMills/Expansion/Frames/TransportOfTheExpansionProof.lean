import YangMills.Expansion.Bounds.BlockExpansionIsAdmittedProof
import YangMills.Expansion.Frames.ExpansionAtANearFlatTopProof
import YangMills.Expansion.Frames.SecondOrderOfTheExpansionAtAFlatTopProof
import YangMills.Expansion.Frames.DensityOfTheFramesProof
open scoped Classical

namespace YangMills.Construction.NearFlatRestriction

open BlockAverages ColdStepAtMirrorFrames LinearResponse ResponseInTheExpansion

theorem regularFamily_on_torus {L t n₀ : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily}
    (hf : IsRegularFamily L t n₀ σ δ E E₃ f) (F : BlockFrame) :
    IsRegularOnTorus L t n₀ σ δ E E₃ f F where
  smooth := hf.smooth F
  gauge_invariant := hf.gauge_invariant F
  decay := hf.decay F
  locality := fun hF y W W' r k h X => hf.locality F F hF hF y y W W' r k h X
end YangMills.Construction.NearFlatRestriction

namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
open YangMills.Construction Interpolation BlockMeans.CentredExpansionContDiff
theorem centredExpansionsBounded_holds (hTr : transportBoundsStatement) : CentredExpansionsBounded := by
  obtain ⟨_, _, _, _, ht⟩ := hTr; apply EventuallyInParameters.mono_ordered ht
  intro T hd h t x f F V star hx hf hF hV; have he := zero_le_one.trans hd.one_le_E
  have hder := SharedProofs.hasBoundedDerivatives_of (FamilyNorms.IsNormBoundedLocalFamily.of_regular hf)
  exact ⟨fun y η k c X hη => contDiffAt_centredExpansion h hx he
    (div_nonneg he hd.η₃_pos.le : 0 ≤ T.energyRatio) hder hF hV c X y η hη⟩
end YangMills.Construction.ColdStepAtMirrorFrames

noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.Interpolation
namespace ExpansionTransport
variable {F : BlockFrame}
theorem rpow_neg_quarter_le {L : ℕ} (h : 2 ^ 40 ≤ L) : (L : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2⁻¹ ^ 10 := by
  have h1 : ((2 : ℝ) ^ 40) ≤ L := by exact_mod_cast h
  have h2 : (((2 : ℝ) ^ 40) ^ (1 / 4 : ℝ)) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : (((2 : ℝ) ^ 40) ^ (1 / 4 : ℝ)) = 2 ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3] at h2
  rw [Real.rpow_neg (Nat.cast_nonneg L), inv_pow]; exact inv_anti₀ (by positivity) h2
theorem axialGaugeRotated_eq_of_agree {F' : BlockFrame} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {Y : F.Cell} {Y' : F'.Cell} {r k : ℕ}
    (hag : ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2)
    (hs : ∀ i, 2 * r + 2 < F.extent i) (hs' : ∀ i, 2 * r + 2 < F'.extent i)
    (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions) (hb : ∀ l, BondWithinRadius r (h l)) :
    axialGaugeRotated V Y (bondsAt Y h) X = axialGaugeRotated V' Y' (bondsAt Y' h) X := funext fun l => by
  show adjointAction (axialGaugeHolonomy V Y (Y + siteOfCoords F.top (h l).1)) (X l) =
    adjointAction (axialGaugeHolonomy V' Y' (Y' + siteOfCoords F'.top (h l).1)) (X l)
  unfold axialGaugeHolonomy
  rw [NearUniformTop.minimalOffset_add_siteOfCoords Y _ (hb l).1 hs,
    NearUniformTop.minimalOffset_add_siteOfCoords Y' _ (hb l).1 hs']
  have along : LatticePaths.AllAlong (WithinRadius r) 0 (axisPath (h l).1 1) := by
    refine LatticePaths.allAlong_mono (@fun v hv i => ?_) (LatticePaths.axisPath_spec (h l).1 1).1
    have := hv i; have := abs_le.mp ((hb l).1 i)
    rw [abs_le]; omega
  have hol := ChartCoordinates.pathHolonomy_congr_of_offset_edges V V' Y Y' (P := WithinRadius r)
    (fun v i hv hw => hag (v, i) ⟨hv, hw⟩) _ _ along
  rw [GaugeFixing.siteOfCoords_zero, GaugeFixing.siteOfCoords_zero, add_zero, add_zero] at hol; rw [hol]
theorem bondListDistance_bondsAt_le {r k : ℕ} (Y : F.Cell) (h : Fin k → (Fin 4 → ℤ) × Fin 4)
    (hb : ∀ l, BondWithinRadius r (h l)) : bondListDistance Y (bondsAt Y h) ≤ r := Finset.sup_le fun l _ =>
    (BlockLines.cellSupDist_comm _ _).trans_le (BlockWeights.cellSupDist_add_siteOfCoords_le Y _ (hb l).1)
theorem mem_finiteCells {G : BlockFrame} (hs : ∀ i, 0 < G.extent i) (z : G.Cell) : z ∈ finiteCells G := by apply FrameTorusAction.mem_finiteCells <;> assumption
theorem interpolatedBlockExpansion_segmentEnd (star : Bool) (a ρA : ℝ) (m : ℕ)
    (f : LocalFamily) (Y : F.Cell) (η : StepVariable (finiteCells F)) :
    interpolatedBlockExpansion (segmentEnd star) a ρA m f Y η = cellCentredExpansion star a ρA m f Y η := funext fun V => by
  unfold interpolatedBlockExpansion cellCentredExpansion
  exact Finset.sum_congr rfl fun y _ => interpolatedExpansion_segmentEnd star a ρA m f y η V
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
/-- The same block estimate controls both the regular family and the rescaled remainder. -/
theorem endpoint_derivatives {T : StepParameters} {C : ℝ} {Ck : ℕ → ℝ}
    (hL : TransportConditionsAt T (Ck 3)) (hTr : TransportBoundsAt T C Ck)
    {t : ℕ} {x : ℝ} {f : LocalFamily} {V : F.GaugeField F.top} (hx : T.coupling ≤ x)
    (hf : HasBoundedDerivatives T.L t T.n₀ T.σ T.decayRate 3 (fun j => if j = 3 then T.energyRatio else T.E) f)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) (star : Bool)
    {M : ℝ} (hM : T.E ≤ M) (hnear : AxialCellExpansionBounds T x f F V star)
    (hflat : ∀ (Y : F.Cell) (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y 0) (uniformField F F.top) c X| ≤
        2⁻¹ ^ 8 * M / torusDecayFactor T.L T.decayRate (bondSpan Y c))
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
    (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 2 → AreUnitVectors X →
      |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y η) V c X| ≤
        2⁻¹ ^ 7 * M / torusDecayFactor T.L T.decayRate (bondSpan Y c)) ∧
    (∀ (c : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions), AreUnitVectors X →
      |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y η) V c X| ≤
        2⁻¹ ^ 6 * T.energyRatio / torusDecayFactor T.L T.decayRate (bondSpan Y c)) := by
  obtain ⟨hd, _, _, hq⟩ := hL
  have hE : 0 ≤ T.E := zero_le_one.trans hd.one_le_E
  have hE3 : 0 ≤ T.energyRatio := div_nonneg hE hd.η₃_pos.le
  have H := hTr x t 3 (fun j => if j = 3 then T.energyRatio else T.E) f F V (segmentEnd star) η
    hx le_rfl (by norm_num)
    (fun j => show 0 ≤ if j = 3 then T.energyRatio else T.E by split_ifs <;> assumption) hf hF hV
    (by cases star <;> simp [segmentEnd]) (by cases star <;> simp [segmentEnd]) hη
  refine ⟨@fun k c X h1 h2 hX => ?_, @fun c X hX => ?_⟩
  · have hG := torusDecayFactor_positive T.L T.decayRate (bondSpan Y c)
    have small : 2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (bondSpan Y c) ≤
        2⁻¹ ^ 7 * M / torusDecayFactor T.L T.decayRate (bondSpan Y c) :=
      div_le_div_of_nonneg_right (by linarith) hG.le
    by_cases hn : T.blockIndex ≤ bondSpan Y c
    · have hmax : runningMax (fun j => if j = 3 then T.energyRatio else T.E) k = T.E := by
        interval_cases k <;> simp [runningMax, hE]
      refine le_trans ?_ small; rw [← interpolatedBlockExpansion_segmentEnd]
      simpa only [hmax] using H.farDecay Y k c X h1 (by omega) hX hn
    have hld : bondListDistance Y c ≤ T.blockIndex := (max_le_iff.mp (not_le.mp hn).le).1
    have hδ : 0 ≤ T.decayRate := div_nonneg hd.κ_pos.le (by norm_num)
    have changeRadius : 2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex) ≤
        2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (bondSpan Y c) :=
      div_le_div_of_nonneg_left (by positivity) hG (torusDecayFactor_mono_of_nonneg T.L hδ (by positivity)
        (by exact_mod_cast (show bondSpan Y c ≤ 2 * T.blockIndex by omega)))
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact ((hnear Y).2.1 η c X hη hX hld).trans (changeRadius.trans small)
    · have base := hflat Y c (axialGaugeRotated V Y c X) (axialGaugeRotated_areUnitVectors V Y c X hX)
      have h := (abs_sub_abs_le_abs_sub _ _).trans (((hnear Y).2.2 η c X hη hX hld).trans changeRadius)
      refine (sub_le_iff_le_add.mp h).trans ((add_le_add le_rfl base).trans ?_)
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hG.le
  · rw [← interpolatedBlockExpansion_segmentEnd]; have a := H.blockDeriv_le Y c X hX
    have hmax : runningMax (fun j => if j = 3 then T.energyRatio else T.E) (3 - 1) = T.E := by
      simp [runningMax, hE]
    rw [hmax, if_pos rfl] at a
    refine a.trans (div_le_div_of_nonneg_right ?_ (torusDecayFactor_positive _ _ _).le)
    have eq : T.E = T.η₃ * T.energyRatio := by
      have := hd.η₃_pos
      unfold StepParameters.energyRatio; field_simp
    rw [eq]; linarith [mul_le_mul_of_nonneg_right hq hE3]

attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
/-- At short distances the only term that survives the axial comparison is
the Hessian at the flat field. It cancels on one torus and obeys locality
at the block radius on two distinct tori. -/
theorem axial_short_range {T : StepParameters} {q x : ℝ} {t : ℕ} {f : LocalFamily}
    {F' : BlockFrame} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {Y : F.Cell} {Y' : F'.Cell} {star : Bool} {r k : ℕ} (hc : TransportConditionsAt T q)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hF' : IsCubicTopTorus T.L t T.n₀ F')
    (hn : AxialCellExpansionBounds T x f F V star) (hn' : AxialCellExpansionBounds T x f F' V' star)
    (hA : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r) (hr : r < T.blockIndex)
    (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hk : k ≤ 2) (hb : ∀ l, BondWithinRadius r (h l)) (hX : AreUnitVectors X)
    (hflat : ∀ (l : Fin 2 → (Fin 4 → ℤ) × Fin 4) (Z : Fin 2 → imaginaryQuaternions),
      (∀ i, BondWithinRadius T.blockIndex (l i)) → AreUnitVectors Z →
      |bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y 0)
          (uniformField F F.top) (bondsAt Y l) Z -
        bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y' 0)
          (uniformField F' F'.top) (bondsAt Y' l) Z| ≤ 2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate T.blockIndex) :
    |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0) V (bondsAt Y h) X -
      bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y' 0) V' (bondsAt Y' h) X| ≤
      2⁻¹ ^ 6 * T.E / torusDecayFactor T.L T.decayRate r := by
  obtain ⟨hd, _, hn₀, _⟩ := hc
  have hs := hF.extent_ge (m := 2 * r + 3) (by omega)
  have hs' := hF'.extent_ge (m := 2 * r + 3) (by omega)
  have hld := (bondListDistance_bondsAt_le Y h hb).trans hr.le
  have hld' := (bondListDistance_bondsAt_le Y' h hb).trans hr.le
  have hρ := StepParameters.ballRadius_pos_of hd.σ_pos
  have b0 (G : BlockFrame) (b) : ‖(0 : StepVariable (finiteCells G)) b‖ ≤ T.ballRadius := by simpa using hρ.le
  have hE := zero_le_one.trans hd.one_le_E
  have hδ : 0 ≤ T.decayRate := div_nonneg hd.κ_pos.le (by norm_num)
  have hG := torusDecayFactor_positive T.L T.decayRate r
  let S := 2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate r
  have q0 : 2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate T.blockIndex ≤ S :=
    div_le_div_of_nonneg_left (by positivity) hG (torusDecayFactor_mono_of_nonneg _ hδ (by positivity)
      (by exact_mod_cast hr.le))
  have q1 : 2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex) ≤ S :=
    div_le_div₀ (by positivity) (by linarith) hG (torusDecayFactor_mono_of_nonneg _ hδ (by positivity)
      (by exact_mod_cast (show r ≤ 2 * T.blockIndex by omega)))
  have hS : 0 ≤ S := by unfold S; positivity
  have four : 2⁻¹ ^ 6 * T.E / torusDecayFactor T.L T.decayRate r = 4 * S := by unfold S; ring
  rw [four]; obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero]
    exact (abs_sub _ _).trans ((add_le_add ((hn Y).1 0 (b0 F)) ((hn' Y').1 0 (b0 F'))).trans
      ((add_le_add q0 q0).trans (by linarith)))
  · exact (abs_sub _ _).trans ((add_le_add ((hn Y).2.1 0 _ X (b0 F) hX hld)
      ((hn' Y').2.1 0 _ X (b0 F') hX hld')).trans ((add_le_add q1 q1).trans (by linarith)))
  · have hU := axialGaugeRotated_eq_of_agree hA.2.2.2 hs hs' h X hb
    have a := abs_le.mp (((hn Y).2.2 0 _ X (b0 F) hX hld).trans q1)
    have a' := abs_le.mp (((hn' Y').2.2 0 _ X (b0 F') hX hld').trans q1); rw [← hU] at a'
    have b := abs_le.mp ((hflat h (axialGaugeRotated V Y (bondsAt Y h) X) (fun i =>
      ⟨fun j => ((hb i).1 j).trans (by exact_mod_cast hr.le),
       fun j => ((hb i).2 j).trans (by exact_mod_cast hr.le)⟩)
      (axialGaugeRotated_areUnitVectors V Y _ X hX)).trans q0)
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [hS, a.1, a.2, a'.1, a'.2, b.1, b.2]

attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem expansionTransportAt_of_estimates (T : StepParameters) {Ck : ℕ → ℝ} {C : ℝ}
    (hL : TransportConditionsAt T (Ck 3)) (hTr : TransportBoundsAt T C Ck)
    (h1 : ResponseInTheExpansion.NearUniformTopResponse T) (h3 : ExpansionAtFrameLocalityAt T)
    (h4 : ExpansionSecondDerivFlatAt T) :
    expansionTransportAt T := fun t x f F V hx hf hF hV star => by
  obtain ⟨hd, hL40, hn0, _⟩ := id hL
  have hσ := hd.σ_pos; have hE1 := hd.one_le_E
  have hE0 : 0 < T.E := by linarith
  have hρ : 0 < T.ballRadius := by unfold StepParameters.ballRadius; positivity
  have hroot := rpow_neg_quarter_le hL40
  have G0 : ∀ y : ℝ, 0 < torusDecayFactor T.L T.decayRate y := torusDecayFactor_positive _ _
  have b0 (G : BlockFrame) (b) : ‖(0 : StepVariable (finiteCells G)) b‖ ≤ T.ballRadius := by simpa using hρ.le
  have localBounds := h1 t x f F V hx (NearFlatRestriction.regularFamily_on_torus hf F) hF hV star
  have hDer := SharedProofs.hasBoundedDerivatives_of (FamilyNorms.IsNormBoundedLocalFamily.of_regular hf)
  have H6 := endpoint_derivatives hL hTr hx hDer hF hV star le_rfl localBounds fun Y c X hX =>
    (h4 t (frameRadius x) f F hf hF Y c X hX).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hroot.trans (by norm_num)) hE0.le) (G0 _).le)
  have scale : ∀ {A B u : ℝ}, A ≤ B → 0 ≤ u → 0 < torusDecayFactor T.L T.decayRate u →
      A * T.E / torusDecayFactor T.L T.decayRate u ≤ B * T.E / torusDecayFactor T.L T.decayRate u :=
    fun hAB _ hg => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hE0.le) hg.le
  refine ⟨⟨@fun Y k c X => ?_, ?_, @fun Y η c X hb hX => ?_⟩, ?_⟩
  · unfold cellCentredExpansion; refine ContDiffAt.sum fun y _ => ?_
    have hs := BlockMeans.CentredExpansionContDiff.contDiffAt_centredExpansion (star := star)
      hTr hx hE0.le (div_nonneg hE0.le hd.η₃_pos.le : 0 ≤ T.energyRatio) hDer hF hV c X y 0 (b0 F)
    exact hs.comp (f := fun τ => (τ, (0 : StepVariable (finiteCells F)))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  · exact @fun Y k c X hk1 hk2 hX => ((H6 Y 0 (b0 F)).1 k c X hk1 hk2 hX).trans
      (scale (by norm_num) (by positivity) (G0 _))
  · exact (H6 Y η (fun b => (hb b).le)).2 c X hX
  · intro F' V' Y Y' r hF' hV' hA k h X hk hb hX; have hGr := G0 r
    by_cases hr : T.blockIndex ≤ r
    · have a := h3 t x f F V hx hf hF hV star F' V' Y Y' r k h X hF' hV' hA hr hk hb hX
      exact a.trans (scale (by norm_num) (by positivity) hGr)
    · have localBounds' := h1 t x f F' V' hx (NearFlatRestriction.regularFamily_on_torus hf F') hF' hV' star
      refine (axial_short_range hL hF hF' localBounds localBounds' hA (not_le.mp hr) h X hk hb hX ?_).trans
        (scale (by norm_num) (by positivity) hGr)
      intro l Z hl hZ
      have hAg : AgreeOnBall (finiteCells F) (uniformField F F.top) (finiteCells F')
          (uniformField F' F'.top) Y Y' T.blockIndex :=
        ⟨fun i => Or.inr (hF.extent_ge (m := 2 * T.blockIndex + 3) (by omega) i),
         fun i => Or.inr (hF'.extent_ge (m := 2 * T.blockIndex + 3) (by omega) i),
         fun _ _ => iff_of_true (mem_finiteCells (hF.extent_ge (m := 1) (by omega)) _)
           (mem_finiteCells (hF'.extent_ge (m := 1) (by omega)) _),
         fun _ _ => rfl⟩
      exact h3 t x f F (uniformField F F.top) hx hf hF (uniformField_small (by positivity)) true
        F' (uniformField F' F'.top) Y Y' T.blockIndex
        2 l Z hF' (uniformField_small (by positivity)) hAg le_rfl le_rfl hl hZ
end ExpansionTransport
open ExpansionTransport
theorem expansionTransportStatement_holds (hL : transportConditionsEventually)
    (h1 : ResponseInTheExpansion.nearUniformTopResponseStatement) (hTr : transportBoundsStatement)
    (h3 : ExpansionAtFrameLocality) (h4 : ExpansionSecondDerivFlat) : expansionTransportStatement := by
  obtain ⟨C, Ck, _, _, hT⟩ := hTr; apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp (hL (fun U => Ck U 3)), eventuallyInParameters_iff.mp hT,
    eventuallyInParameters_iff.mp h1, eventuallyInParameters_iff.mp h3, eventuallyInParameters_iff.mp h4]
    with T ht hb hnear hlocal hflat using expansionTransportAt_of_estimates T ht hb hnear hlocal hflat
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.FrameLocality
def frameFamilyLocalAt (T : ColdStepAtMirrorFrames.StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : ColdStepAtMirrorFrames.LocalFamily) (F : BlockAverages.BlockFrame) (V : F.GaugeField F.top),
    T.coupling ≤ x → LinearResponse.IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F →
    ColdStepAtMirrorFrames.IsCubicTopTorus T.L t T.n₀ F →
    ColdStepAtMirrorFrames.IsSmallCurvature (5 / 4 * T.σ) V → ∀ star : Bool,
      ∀ (V' : F.GaugeField F.top) (Y : F.Cell) (r k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4)
        (X : Fin k → BlockAverages.imaginaryQuaternions),
        ColdStepAtMirrorFrames.IsSmallCurvature (5 / 4 * T.σ) V' →
        BlockAverages.AgreeOnBall (ColdStepAtMirrorFrames.finiteCells F) V
          (ColdStepAtMirrorFrames.finiteCells F) V' Y Y r →
        T.blockIndex ≤ r → k ≤ 2 → (∀ l, BlockAverages.BondWithinRadius r (h l)) → BlockAverages.AreUnitVectors X →
        |ColdStepAtMirrorFrames.bondDeriv
            (ColdStepAtMirrorFrames.cellCentredExpansion star T.a T.chainParams.ρA
              (ColdStepAtMirrorFrames.frameRadius x) f Y 0) V (ColdStepAtMirrorFrames.bondsAt Y h) X -
          ColdStepAtMirrorFrames.bondDeriv (ColdStepAtMirrorFrames.cellCentredExpansion star T.a T.chainParams.ρA
              (ColdStepAtMirrorFrames.frameRadius x) f Y 0) V' (ColdStepAtMirrorFrames.bondsAt Y h) X| ≤
          2⁻¹ ^ 8 * T.E / BlockAverages.torusDecayFactor T.L T.decayRate r
def frameFamilyLocalStatement : Prop := ColdStepAtMirrorFrames.EventuallyInParameters frameFamilyLocalAt
end YangMills.Construction.FrameLocality
open scoped Quaternion Topology

namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages FiniteDifferences LatticeFractionalIntegration Interpolation Estimates ChartLipschitz
open BlockOffsets TwoTopLabels
namespace ExpansionAtFrameLocalityAux
variable {F F' : BlockFrame}
theorem site_add_eq_cellCentre_add (Y : F.Cell) (o₀ g : Fin 4 → ℤ) :
    ((cellCentre F.depth Y + siteOfCoords F.depth o₀) + siteOfCoords F.depth g : F.Site F.depth) =
      cellCentre F.depth (Y + siteOfCoords F.top (cellIndex F.blockSide (o₀ + g))) +
        siteOfCoords F.depth (cellRemainder F.blockSide (o₀ + g)) := by
  rw [add_assoc, ← siteOfCoords_add, cellCentre_add_siteOfCoords_eq]
theorem cellIndex_withinRadius {L q : ℕ} (hL : Odd L) (hL2 : 2 ≤ L) {o₀ g : Fin 4 → ℤ} (ho : o₀ ∈ centredCube L)
    (hg : WithinRadius (L * q + 1) g) :
    WithinRadius (q + 3) (cellIndex L (o₀ + g)) := fun l => by
  have h1 := mul_abs_cellIndex_le hL (o₀ + g) l
  have h2 := (_root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.mem_centredCube_iff _).1 ho l
  have hh : halfSide L ≤ L := by unfold halfSide; omega
  have h3 : |(o₀ + g) l| ≤ (L : ℤ) + ((L * q + 1 : ℕ) : ℤ) := by
    exact (abs_add_le _ _).trans (add_le_add (abs_le.2 ⟨by linarith [h2.1], h2.2.trans hh⟩ : |o₀ l| ≤ L) (hg l))
  have h4 : (L : ℤ) * |cellIndex L (o₀ + g) l| ≤ (L : ℤ) * ((q + 3 : ℕ) : ℤ) := by push_cast at h3 ⊢; nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)
structure ComparableTops (star : Bool) (a ρ δ₂ κ₂ C σ : ℝ) (Kk : ℕ → ℝ) (m r : ℕ) (F F' : BlockFrame)
    (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) : Prop where
  odd_blockSide : Odd F.blockSide
  odd_blockSide' : Odd F'.blockSide
  blockSide_eq : F'.blockSide = F.blockSide
  two_le_blockSide : 2 ≤ F.blockSide
  extent_gt : ∀ i, 2 * r + 2 < F.extent i
  extent_gt' : ∀ i, 2 * r + 2 < F'.extent i
  sixteen_le_radius : 16 ≤ r
  δ₂_pos : 0 < δ₂
  σ_nonneg : 0 ≤ σ
  σ_le_one : σ ≤ 1
  ρ_le_one : ρ ≤ 1
  C_nonneg : 0 ≤ C
  small : FrameSmallness star a ρ δ₂ κ₂ C σ Kk m V
  small' : FrameSmallness star a ρ δ₂ κ₂ C σ Kk m V'
  frames_near : FrameLocality star a ρ δ₂ C σ m V V' Y Y' r
  agree : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r
  mem_chordBonds : ∀ d : F.Site F.depth × Fin 4, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F)
  mem_chordBonds' : ∀ d : F'.Site F'.depth × Fin 4, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F')
section pair
variable {star : Bool} {a ρ δ₂ κ₂ C σ : ℝ} {Kk : ℕ → ℝ} {m r : ℕ} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
theorem ComparableTops.two_le_extent (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') :
    ∀ i, 2 ≤ F.extent i := fun i => by
  have := P.extent_gt i; omega
theorem ComparableTops.two_le_extent' (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') :
    ∀ i, 2 ≤ F'.extent i := fun i => by
  have := P.extent_gt' i; omega
theorem fineBond_withinRadius (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') (h o : Fin 4 → ℤ)
    (i : Fin 4) (ho : o ∈ centredCube F.blockSide) (hh : WithinRadius (r / 4 + 3) h)
    (ht : ¬ IsAxialTreeBond (fineBondAt Y h o i)) : IsFineBondWithinRadius Y r h o i ∧
      (r : ℝ) / 2 ≤ (r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) := by
  have h16 := P.sixteen_le_radius
  obtain ⟨hd, he⟩ := FrameDensity.cellSupDist_fineBondAt_le P.odd_blockSide P.two_le_extent Y h o i hh ho
  refine ⟨⟨ho, P.mem_chordBonds _ ht, fun l => (hh l).trans ?_, by omega, by omega⟩, ?_⟩
  · exact_mod_cast (by omega : r / 4 + 3 ≤ r)
  · have : 2 * cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) ≤ r := by omega
    linarith [(show (2 : ℝ) * cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) ≤ r from
      by exact_mod_cast this)]
theorem exp_decay_le (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') {d : ℝ}
    (hd : (r : ℝ) / 2 ≤ (r : ℝ) - d) : Real.exp (-(δ₂ / 4 * ((r : ℝ) - d))) ≤ Real.exp (-(δ₂ / 8 * r)) := by
  exact Real.exp_le_exp.2 (by nlinarith [P.δ₂_pos])
theorem distFromOne_near (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y')
    (hshort : ∀ u v : imaginaryQuaternions,
      ‖((expUnit u : UnitQuaternion) : ℍ[ℝ]) - ((expUnit v : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖u - v‖)
    (h o : Fin 4 → ℤ) (i : Fin 4) (ho : o ∈ centredCube F.blockSide) (hh : WithinRadius (r / 4 + 3) h) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne (chartedField (frameCoordField star a ρ m V') V'
          (cellCentre F'.depth (Y' + siteOfCoords F'.top h) + siteOfCoords F'.depth o) i *
        (chartedField (frameCoordField star a ρ m V) V
          (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o) i)⁻¹) ≤
      C * σ * Real.exp (-(δ₂ / 8 * r)) := by
  have hnn : 0 ≤ C * σ * Real.exp (-(δ₂ / 8 * r)) := mul_nonneg (mul_nonneg P.C_nonneg P.σ_nonneg) (Real.exp_pos _).le
  obtain ⟨hc, ht⟩ := bondKind_iff P.odd_blockSide P.two_le_extent P.odd_blockSide' P.two_le_extent' P.blockSide_eq
    Y Y' h h o ho i
  by_cases h1 : IsAxialTreeBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o : F.Site F.depth), i)
  · have h2 := ht.mp h1
    unfold chartedField; rw [if_neg h1.1, if_neg h2.1, if_pos h1, if_pos h2]
    simpa [_root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne] using hnn
  have hb := fineBond_withinRadius P h o i ho hh h1
  have hu := (P.frames_near.value h o i hb.1).trans
    (mul_le_mul_of_nonneg_left (exp_decay_le P hb.2) (mul_nonneg P.C_nonneg P.σ_nonneg))
  rw [norm_sub_rev] at hu
  have hw := (hshort (stepFrame star a ρ m (fineBondAt Y' h o i) V')
    (stepFrame star a ρ m (fineBondAt Y h o i) V)).trans hu
  unfold chartedField
  by_cases hx : IsCrossingBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o :
      F.Site F.depth), i)
  · have hr : BondWithinRadius r (h, i) :=
      ⟨hb.1.2.2.1, NearUniformTop.withinRadius_mono (by have := P.sixteen_le_radius; omega) (NearUniformTop.withinRadius_add_single h i hh)⟩
    have hV : V (Y + siteOfCoords F.top h) i = V' (Y' + siteOfCoords F'.top h) i := P.agree.2.2.2 (h, i) hr
    have ho' : o ∈ centredCube F'.blockSide := by rw [P.blockSide_eq]; exact ho
    rw [if_pos hx, if_pos (hc.mp hx), enclosingCell_offset P.odd_blockSide P.two_le_extent _ o ho,
      enclosingCell_offset P.odd_blockSide' P.two_le_extent' _ o ho', hV, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
      _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne, GaugeFixing.norm_mul_inv_sub_one]
    exact hw
  · rw [if_neg hx, if_neg (mt hc.mpr hx), if_neg h1, if_neg (mt ht.mpr h1),
      _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne, GaugeFixing.norm_mul_inv_sub_one]
    exact hw
end pair
structure IsFrameMotion (star : Bool) (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) (c : Fin 2 → F.Site F.top × Fin 4)
    (X : Fin 2 → imaginaryQuaternions) (α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions) : Prop where
  zero : ∀ x i, α 0 x i = 0
  smooth : ∀ x i, ContDiffAt ℝ 3 (fun τ => α τ x i) 0
  vanishes_on_tree : ∀ x i, IsAxialTreeBond (x, i) → ∀ τ, α τ x i = 0
  eventually_moved : ∀ᶠ τ in 𝓝 (0 : Fin 2 → ℝ),
    chartedField (frameCoordField star a ρ m (leftTranslate (bondSpread c X τ) V)) (leftTranslate (bondSpread c X τ) V) =
      leftTranslate (α τ) (chartedField (frameCoordField star a ρ m V) V)
def MotionComponentsBound (K C : ℝ) : Prop := MotionComponentsBoundAt K C
theorem motionComponent_eq_zero_of_rest {r' : ℕ} (α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (x : F.Site F.depth) (i : Fin 4) (h : ∀ τ, α τ x i = 0) (e : Fin r' → Fin 2) : motionComponent α e x i = 0 := by
  simp [motionComponent, h, iteratedFDeriv_fun_zero]
section parts
variable {star : Bool} {a ρ δ₂ κ₂ C σ : ℝ} {Kk : ℕ → ℝ} {m r : ℕ} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
theorem bondsAt_single (Y : F.Cell) (e : Fin 2 → (Fin 4 → ℤ) × Fin 4) (l : Fin 2) :
    bondsAt Y ![e l] = ![bondsAt Y e l] := funext fun m => by
  fin_cases m
  rfl
theorem motionComponents_near (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') {K₀ Cp : ℝ}
    (hCp : 0 ≤ Cp) (hCK : C ≤ K₀) (hNP : MotionComponentsBound K₀ Cp) (e : Fin 2 → (Fin 4 → ℤ) × Fin 4)
    (he : ∀ l, BondWithinRadius r (e l)) (X : Fin 2 → imaginaryQuaternions) (hX : AreUnitVectors X)
    {α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {α' : (Fin 2 → ℝ) → F'.Site F'.depth → Fin 4 → imaginaryQuaternions}
    (hα : IsFrameMotion star a ρ m V (bondsAt Y e) X α) (hα' : IsFrameMotion star a ρ m V' (bondsAt Y' e) X α')
    (h o : Fin 4 → ℤ) (i : Fin 4) (ho : o ∈ centredCube F.blockSide) (hh : WithinRadius (r / 4 + 3) h) :
    (∀ l, ‖motionComponent α ![l] (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o) i -
        motionComponent α' ![l] (cellCentre F'.depth (Y' + siteOfCoords F'.top h) + siteOfCoords F'.depth o) i‖ ≤
          Cp * (C * Real.exp (-(δ₂ / 8 * r)))) ∧
      ‖motionComponent α ![0, 1] (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o) i -
        motionComponent α' ![0, 1] (cellCentre F'.depth (Y' + siteOfCoords F'.top h) + siteOfCoords F'.depth o) i‖ ≤
          Cp * (C * Real.exp (-(δ₂ / 8 * r))) := by
  have hnn : 0 ≤ Cp * (C * Real.exp (-(δ₂ / 8 * r))) := mul_nonneg hCp (mul_nonneg P.C_nonneg (Real.exp_pos _).le)
  obtain ⟨-, ht⟩ := bondKind_iff P.odd_blockSide P.two_le_extent P.odd_blockSide' P.two_le_extent' P.blockSide_eq
    Y Y' h h o ho i
  set x : F.Site F.depth := cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o with hx
  set x' : F'.Site F'.depth := cellCentre F'.depth (Y' + siteOfCoords F'.top h) + siteOfCoords F'.depth o with hx'
  by_cases h1 : IsAxialTreeBond (x, i)
  · have h2 := ht.1 h1; refine ⟨fun l => ?_, ?_⟩
    · rw [motionComponent_eq_zero_of_rest α x i (hα.vanishes_on_tree x i h1),
        motionComponent_eq_zero_of_rest α' x' i (hα'.vanishes_on_tree x' i h2)]
      simpa using hnn
    · rw [motionComponent_eq_zero_of_rest α x i (hα.vanishes_on_tree x i h1),
        motionComponent_eq_zero_of_rest α' x' i (hα'.vanishes_on_tree x' i h2)]
      simpa using hnn
  · have h2 : ¬ IsAxialTreeBond (x', i) := fun q => h1 (ht.2 q)
    obtain ⟨hb, hd⟩ := fineBond_withinRadius P h o i ho hh h1; have hch := P.mem_chordBonds _ h1
    have hch' := P.mem_chordBonds' _ h2; have hexp := exp_decay_le P hd
    set e₁ := Real.exp (-(δ₂ / 8 * r)) with he₁
    have hCe : 0 ≤ C * e₁ := mul_nonneg P.C_nonneg (Real.exp_pos _).le
    have hunit : ∀ l, AreUnitVectors ![X l] := fun l q => by
      fin_cases q
      exact hX l
    have hdec : ∀ {G : BlockFrame} {U : G.GaugeField G.top} (_ : FrameSmallness star a ρ δ₂ κ₂ C σ Kk m U)
        (b : G.Site G.depth × Fin 4) (_ : b ∈ chordBonds (finiteCells G)) (k : ℕ) (c' : Fin k → G.Site G.top × Fin 4)
        (Z : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 →
        AreUnitVectors Z → ‖bondDeriv (stepFrame star a ρ m b) U c' Z‖ ≤ C := fun {G} {U} hs b hb k c' Z h1 h2 h3 => by
      refine (hs.deriv_decay b hb k c' Z h1 h2 h3).trans ?_
      exact mul_le_of_le_one_right P.C_nonneg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [P.δ₂_pos])))
    have hval2 : ‖frameCoordField star a ρ m V x i - frameCoordField star a ρ m V' x' i‖ ≤ C * e₁ := by
      refine le_trans (P.frames_near.value h o i hb) ?_
      refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg P.C_nonneg P.σ_nonneg)).trans ?_
      exact mul_le_mul_of_nonneg_right (show C * σ ≤ C by nlinarith [P.C_nonneg, P.σ_le_one]) (Real.exp_pos _).le
    have hder₁ (l) : ‖bondDeriv (fun U => frameCoordField star a ρ m U x i) V ![bondsAt Y e l] ![X l] -
        bondDeriv (fun U => frameCoordField star a ρ m U x' i) V' ![bondsAt Y' e l] ![X l]‖ ≤ C * e₁ := by
      have d1 := P.frames_near.deriv h o i 1 ![e l] ![X l] hb le_rfl (by norm_num)
        (by intro q; fin_cases q; exact he l) (hunit l)
      rw [bondsAt_single, bondsAt_single] at d1; exact d1.trans (mul_le_mul_of_nonneg_left hexp P.C_nonneg)
    have hder₂ : ‖bondDeriv (fun U => frameCoordField star a ρ m U x i) V (bondsAt Y e) X -
        bondDeriv (fun U => frameCoordField star a ρ m U x' i) V' (bondsAt Y' e) X‖ ≤ C * e₁ :=
      (P.frames_near.deriv h o i 2 e X hb (by norm_num) (by norm_num) he hX).trans
        (mul_le_mul_of_nonneg_left hexp P.C_nonneg)
    have hmv : crossingMove (bondsAt Y e) X x i = crossingMove (bondsAt Y' e) X x' i :=
      crossingMove_eq (r := r) P.odd_blockSide P.two_le_extent P.odd_blockSide' P.two_le_extent' P.blockSide_eq
        (fun l => by rw [period_top]; exact P.extent_gt l)
        (fun l => by rw [period_top]; exact P.extent_gt' l) Y Y' h o ho hb.2.2.1 i e (fun l => (he l).1) X
    have hsz : ∀ {G : BlockFrame} {U : G.GaugeField G.top} (_ : FrameSmallness star a ρ δ₂ κ₂ C σ Kk m U)
        (b : G.Site G.depth × Fin 4) (_ : b ∈ chordBonds (finiteCells G)), ‖stepFrame star a ρ m b U‖ ≤ 1 := fun {G} {U} hs b hb => by
      linarith [hs.norm_add_le b hb, P.ρ_le_one, P.σ_nonneg]
    have motion := hNP F F' (fun U => frameCoordField star a ρ m U) (fun U => frameCoordField star a ρ m U) V V'
      (bondsAt Y e) (bondsAt Y' e) X α α' x x' i (C * e₁) hCe hX h1 h2 hα.zero hα'.zero (hα.smooth x i)
      (hα'.smooth x' i)
      ((P.small.analytic _ hch 2 (bondsAt Y e) X).contDiffAt) ((P.small'.analytic _ hch' 2 (bondsAt Y' e) X).contDiffAt)
      (hsz P.small _ hch) (hsz P.small' _ hch') hα.eventually_moved hα'.eventually_moved hmv
      (fun l => (hdec P.small _ hch 1 _ _ le_rfl (by norm_num) (hunit l)).trans hCK)
      (fun l => (hdec P.small' _ hch' 1 _ _ le_rfl (by norm_num) (hunit l)).trans hCK)
      hval2 hder₁
    exact ⟨motion.1, motion.2 ((hdec P.small _ hch 2 _ _ (by norm_num) (by norm_num) hX).trans hCK)
      ((hdec P.small' _ hch' 2 _ _ (by norm_num) (by norm_num) hX).trans hCK)
      hder₂⟩
end parts
/-- The derivative estimate along a flow joining fields at the specified pair of sites. -/
def FlowComparisonAt (C₀ : ℝ) (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily)
    {F F' : BlockFrame} (y : F.Site F.depth) (y' : F'.Site F'.depth) : Prop :=
  ∀ (T : Finset (F.Site F.depth × Fin 4)) (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth)
    (B : F.Site F.depth → Fin 4 → imaginaryQuaternions) (r k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4)
    (X : Fin k → imaginaryQuaternions),
    IsCubicTorusAbove L t n₀ F → IsCubicTorusAbove L t n₀ F' → 0 ≤ δ → 0 ≤ E → E ≤ E₃ →
    (∀ b, b ∈ T) → (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature σ (expFlow B W u)) →
    IsSmallCurvature σ W' → AgreeOnBox (expFlow B W 1) W' y y' r → k ≤ 2 →
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    |bondDeriv (subtractTrivial f F y) W (bondsAt y h) X - bondDeriv (subtractTrivial f F' y') W' (bondsAt y' h) X| ≤
      E / torusDecayFactor L δ r + C₀ * E₃ * ∑ b ∈ T, ‖B b.1 b.2‖

/-- The flow estimate needs regularity only on its starting torus. The second
field enters through locality at the endpoint and may live on either torus. -/
theorem exists_flow_comparison (hflow : DerivBoundAlongFlow) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {L t n₀ : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily}
      {F F' : BlockFrame} (y : F.Site F.depth) (y' : F'.Site F'.depth),
      LinearResponse.IsRegularOnTorus L t n₀ σ δ E E₃ f F → (IsCubicTorusAbove L t n₀ F → IsCubicTorusAbove L t n₀ F' →
        ∀ (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth) (r k : ℕ)
          (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
        IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y' r → k ≤ 2 →
        (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X → |bondDeriv (subtractTrivial f F y) W (bondsAt y h) X -
          bondDeriv (subtractTrivial f F' y') W' (bondsAt y' h) X| ≤ E / torusDecayFactor L δ r) →
      FlowComparisonAt C₀ L t n₀ σ δ E E₃ f y y' := by
  obtain ⟨C₀, hC₀, hseg⟩ := RegularFamilyDerivs.exists_regular_flow_bound hflow; refine ⟨C₀, hC₀, ?_⟩
  intro L t n₀ σ δ E E₃ f F F' y y' hf hloc T W W' B r k h X
    hF hF' hδ hE hEE hT hflc hW' hag hk hb hX
  have hs := hseg L σ δ E E₃ f F y T W B k (bondsAt y h) X hδ hE hEE hT (hf.smooth hF y) (hf.decay hF y) hflc hk hX
  rw [abs_sub_comm] at hs
  have he := hloc hF hF' (expFlow B W 1) W' r k h X (hflc 1 zero_le_one le_rfl) hW' hag hk hb hX
  exact (abs_sub_le _ (bondDeriv (subtractTrivial f F y) (expFlow B W 1) (bondsAt y h) X) _).trans
    ((add_le_add hs he).trans_eq (add_comm _ _))

theorem bondWithinRadius_of_mem {R : ℕ} {p : (Fin 4 → ℤ) × Fin 4} (h : p ∈ bondLabels R) : BondWithinRadius (R + 1) p :=
  ⟨NearUniformTop.withinRadius_mono (Nat.le_succ R) (mem_bondLabels.1 h),
    NearUniformTop.withinRadius_add_single p.1 p.2 (mem_bondLabels.1 h)⟩
theorem siteSupDist_le_bondSpan {G : BlockFrame} {j k : ℕ} (y : G.Site j) (c : Fin k → G.Site j × Fin 4) (l : Fin k) :
    siteSupDist y (c l).1 ≤ bondSpan y c :=
  le_max_of_le_left (Finset.le_sup (f := fun l : Fin k => siteSupDist y (c l).1) (Finset.mem_univ l))
theorem radius_le_siteSupDist_of_not_mem {G : BlockFrame} {R : ℕ} (y : G.Site G.depth) (b : G.Site G.depth × Fin 4)
    (hb : b ∉ (fun p : (Fin 4 → ℤ) × Fin 4 => ((y + siteOfCoords G.depth p.1 : G.Site G.depth), p.2)) ''
      (bondLabels R : Set _)) :
    R ≤ siteSupDist y b.1 := Decidable.byContradiction fun hlt => by
  exact hb ⟨(siteOffset y b.1, b.2), mem_bondLabels.2
    (NearUniformTop.withinRadius_mono (le_of_not_ge hlt) (withinRadius_siteOffset y b.1)),
    Prod.ext (FlatResponseSums.add_siteOfCoords_siteOffset y b.1) rfl⟩
theorem bondLabels_injOn {G : BlockFrame} {R : ℕ} (hper : ∀ i, 2 * (R + 1) + 2 < G.period G.depth i)
    (y : G.Site G.depth) :
    Set.InjOn (fun p : (Fin 4 → ℤ) × Fin 4 => ((y + siteOfCoords G.depth p.1 : G.Site G.depth), p.2))
      (bondLabels R : Set _) := fun ⦃p⦄ hp ⦃q⦄ hq e => by
  exact Prod.ext (siteOfCoords_injOn hper (bondWithinRadius_of_mem hp).1
    (bondWithinRadius_of_mem hq).1 (add_left_cancel (Prod.ext_iff.mp e).1)) (Prod.ext_iff.mp e).2
section site
variable {star : Bool} {a ρ δ₂ κ₂ C σ : ℝ} {Kk : ℕ → ℝ} {m r : ℕ} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {L t n₀ : ℕ} {δ E E₃ : ℝ} {f : LocalFamily}
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
/-- Uncentred derivative bounds apply verbatim to the positive-order
variations of the centred family. A lower bound on the span gives the tail. -/
theorem lowOrderBounds (hreg : LinearResponse.IsRegularOnTorus L t n₀ σ δ E E₃ f F)
    (hG : IsCubicTorusAbove L t n₀ F) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (z : F.Site F.depth) {U : F.GaugeField F.depth} (hU : IsSmallCurvature σ U)
    {k : ℕ} (c : Fin k → F.Site F.depth × Fin 4) (Z : Fin k → imaginaryQuaternions)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hZ : AreUnitVectors Z) : |bondDeriv (subtractTrivial f F z) U c Z| ≤ E ∧
    ∀ R : ℕ, R ≤ bondSpan z c → |bondDeriv (subtractTrivial f F z) U c Z| ≤ E / torusDecayFactor L δ R := by
  unfold subtractTrivial; rw [bondDeriv_sub_const_of_ne_zero (k := k) (by omega)]
  have hdec := hreg.decay hG z U k c Z hU hk1 (by omega) hZ; rw [if_neg (by omega)] at hdec
  refine ⟨hdec.trans (div_le_self hE (FlatResponseSums.one_le_decayWeight L hδ (Nat.cast_nonneg _))), fun R hs => ?_⟩
  exact hdec.trans (div_le_div_of_nonneg_left hE (AdmissibleParameters.torusDecayFactor_pos L δ R)
    (BlockAverages.torusDecayFactor_mono_of_nonneg L hδ (Nat.cast_nonneg R) (Nat.cast_le.mpr hs)))
theorem smooth_subtractTrivial (h : LinearResponse.IsRegularOnTorus L t n₀ σ δ E E₃ f F)
    (hF : IsCubicTorusAbove L t n₀ F) {W : F.GaugeField F.depth} (hW : IsSmallCurvature σ W) (y : F.Site F.depth) :
    ContDiffThreeAlongBonds (subtractTrivial f F y) W := fun k c X => (h.smooth hF y W hW k c X).sub contDiffAt_const
private theorem lower_orders_le {ε A E μ K : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hE : 0 ≤ E) (hμ : 0 ≤ μ) (hK : 1 ≤ K) :
    ε ≤ ε * (K ^ 2 + K) + A * (K ^ 2 + K) + E * (2 * K + 1) * μ ∧
    ε * K + A * K + E * μ ≤ ε * (K ^ 2 + K) + A * (K ^ 2 + K) + E * (2 * K + 1) * μ := by
  have h : K ≤ K ^ 2 + K := le_add_of_nonneg_left (sq_nonneg _)
  have he : E ≤ E * (2 * K + 1) := le_mul_of_one_le_right hE (by linarith)
  refine ⟨?_, add_le_add (add_le_add (mul_le_mul_of_nonneg_left h hε)
    (mul_le_mul_of_nonneg_left h hA)) (mul_le_mul_of_nonneg_right he hμ)⟩
  exact ((le_mul_of_one_le_right hε (hK.trans h)).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem site_derivs_of_flow_comparison (P : ComparableTops star a ρ δ₂ κ₂ C σ Kk m r F F' V V' Y Y') (hTM : TwoMotionsCompare)
    (hFl : FlowBetweenFields) (hshort : ∀ u v : imaginaryQuaternions,
      ‖((expUnit u : UnitQuaternion) : ℍ[ℝ]) - ((expUnit v : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖u - v‖)
    {C₀ K₀ Cp K : ℝ} (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp) (hCK : C ≤ K₀) (hNP : MotionComponentsBound K₀ Cp)
    (hrow : LinearResponse.IsRegularOnTorus L t n₀ σ δ E E₃ f F)
    (hrow' : LinearResponse.IsRegularOnTorus L t n₀ σ δ E E₃ f F') (hlow : IsCubicTorusAbove L t n₀ F)
    (hlow' : IsCubicTorusAbove L t n₀ F') (hσ : 0 < σ) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hEE : E ≤ E₃) (hK : 1 ≤ K)
    (hT : ∀ b, b ∈ fineBonds F) (hT' : ∀ b, b ∈ fineBonds F')
    (hW : IsSmallCurvature (3 / 4 * σ) (chartedField (frameCoordField star a ρ m V) V))
    (hW' : IsSmallCurvature (3 / 4 * σ) (chartedField (frameCoordField star a ρ m V') V'))
    (hsmall : C * Real.exp (-(δ₂ / 8 * r)) ≤ 1 / 64)
    (e : Fin 2 → (Fin 4 → ℤ) × Fin 4) (he : ∀ l, BondWithinRadius r (e l)) (X : Fin 2 → imaginaryQuaternions)
    (hX : AreUnitVectors X) {α : (Fin 2 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions}
    {α' : (Fin 2 → ℝ) → F'.Site F'.depth → Fin 4 → imaginaryQuaternions}
    (hα : IsFrameMotion star a ρ m V (bondsAt Y e) X α) (hα' : IsFrameMotion star a ρ m V' (bondsAt Y' e) X α')
    (hK1 : ∀ l, ∑ b ∈ fineBonds F, ‖motionComponent α ![l] b.1 b.2‖ ≤ K)
    (hK1' : ∀ l, ∑ b ∈ fineBonds F', ‖motionComponent α' ![l] b.1 b.2‖ ≤ K)
    (hK2 : ∑ b ∈ fineBonds F, ‖motionComponent α ![0, 1] b.1 b.2‖ ≤ K)
    (hK2' : ∑ b ∈ fineBonds F', ‖motionComponent α' ![0, 1] b.1 b.2‖ ≤ K)
    (o₀ : Fin 4 → ℤ) (ho₀ : o₀ ∈ centredCube F.blockSide)
    (hcompare : FlowComparisonAt C₀ L t n₀ σ δ E E₃ f (cellCentre F.depth Y + siteOfCoords F.depth o₀)
      (cellCentre F'.depth Y' + siteOfCoords F'.depth o₀)) :
    ∀ (k : ℕ) (hk : k ≤ 2),
    |iteratedFDeriv ℝ k (fun τ => subtractTrivial f F (cellCentre F.depth Y + siteOfCoords F.depth o₀)
        (leftTranslate (α τ) (chartedField (frameCoordField star a ρ m V) V))) 0
        (fun i => Pi.single (Fin.castLE hk i) 1) -
      iteratedFDeriv ℝ k (fun τ => subtractTrivial f F' (cellCentre F'.depth Y' + siteOfCoords F'.depth o₀)
        (leftTranslate (α' τ) (chartedField (frameCoordField star a ρ m V') V'))) 0
        (fun i => Pi.single (Fin.castLE hk i) 1)| ≤
      (E / torusDecayFactor L δ ((L * (r / 4) + 1 : ℕ) : ℝ) + C₀ * E₃ * (4 * (2 * ((L * (r / 4) + 1 : ℕ) : ℝ) + 1) ^ 4 *
          (2 * (C * σ * Real.exp (-(δ₂ / 8 * r)))))) * (K ^ 2 + K) +
        2 * (E / torusDecayFactor L δ ((L * (r / 4) : ℕ) : ℝ)) * (K ^ 2 + K) +
        E * (2 * K + 1) * (4 * (2 * ((L * (r / 4) : ℕ) : ℝ) + 1) ^ 4 * (Cp * (C * Real.exp (-(δ₂ / 8 * r))))) := by
  have hFL : F.blockSide = L := hlow.1
  have hF'L : F'.blockSide = L := hlow'.1
  set q : ℕ := r / 4 with hq
  set R : ℕ := L * q with hR
  have hqr : 4 * q ≤ r := by omega
  have hperF (G : BlockFrame) (hG : G.blockSide = L) (hs : ∀ i, 2 * r + 2 < G.extent i) (i) :
      2 * (R + 1) + 2 < G.period G.depth i := by
    rw [period_depth, hG]
    have h2 : (2 * r + 3) * L ≤ G.extent i * L := Nat.mul_le_mul_right _ (hs i)
    have h3 : 4 * R ≤ r * L := by rw [hR, mul_comm L q, ← mul_assoc]; exact Nat.mul_le_mul_right _ hqr
    have hL : 2 ≤ L := hFL ▸ P.two_le_blockSide; nlinarith only [hL, h2, h3]
  have hper := hperF F hFL P.extent_gt
  have hper' := hperF F' hF'L P.extent_gt'
  set y : F.Site F.depth := cellCentre F.depth Y + siteOfCoords F.depth o₀ with hy
  set y' : F'.Site F'.depth := cellCentre F'.depth Y' + siteOfCoords F'.depth o₀ with hy'
  set W := chartedField (frameCoordField star a ρ m V) V with hWdef
  set W' := chartedField (frameCoordField star a ρ m V') V' with hWdef'
  set e₁ := Real.exp (-(δ₂ / 8 * r)) with he₁
  have he₁p : 0 < e₁ := Real.exp_pos _
  set ε := C * σ * e₁ with hεdef
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg P.C_nonneg P.σ_nonneg) he₁p.le
  have hε64 : ε ≤ σ / 64 := by
    change C * e₁ ≤ 1 / 64 at hsmall
    unfold ε; linarith only [mul_le_mul_of_nonneg_left hsmall hσ.le]
  have hε1 : ε ≤ 1 := by linarith [P.σ_le_one]
  have hlab (g : Fin 4 → ℤ) (hg : WithinRadius (R + 1) g) : WithinRadius (q + 3) (cellIndex F.blockSide (o₀ + g)) := by
    exact cellIndex_withinRadius P.odd_blockSide P.two_le_blockSide ho₀ (by simpa only [hFL] using hg)
  have hsite (g : Fin 4 → ℤ) : (y + siteOfCoords F.depth g : F.Site F.depth) =
      cellCentre F.depth (Y + siteOfCoords F.top (cellIndex F.blockSide (o₀ + g))) +
        siteOfCoords F.depth (cellRemainder F.blockSide (o₀ + g)) := site_add_eq_cellCentre_add Y o₀ g
  have hsite' : ∀ g : Fin 4 → ℤ, (y' + siteOfCoords F'.depth g : F'.Site F'.depth) =
      cellCentre F'.depth (Y' + siteOfCoords F'.top (cellIndex F.blockSide (o₀ + g))) +
        siteOfCoords F'.depth (cellRemainder F.blockSide (o₀ + g)) := fun g => by
    simpa only [P.blockSide_eq] using! site_add_eq_cellCentre_add (F := F') Y' o₀ g
  have hgap (g : Fin 4 → ℤ) (i : Fin 4) (hg : WithinRadius (R + 1) g) :
      _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne (W' (y' + siteOfCoords F'.depth g) i * (W (y + siteOfCoords F.depth g) i)⁻¹) ≤ ε := by
    rw [hsite g, hsite' g]
    exact distFromOne_near P hshort _ _ i (cellRemainder_mem_centredCube P.odd_blockSide _) (hlab g hg)
  obtain ⟨B, hBc, hBa, hBs⟩ := hFl F F' (fineBonds F) W W' y y' (R + 1) ε (3 / 4 * σ) σ hT hper hper' hε0 hε1 hW
    (by nlinarith) hgap
  have hW'σ : IsSmallCurvature σ W' := hW'.mono (by linarith)
  have hWσ : IsSmallCurvature σ W := hW.mono (by linarith)
  have hE₃ : 0 ≤ E₃ := hE.trans hEE
  have hnear (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (Z : Fin k → imaginaryQuaternions) (hk : k ≤ 2)
      (hb : ∀ l, BondWithinRadius (R + 1) (h l)) (hZ : AreUnitVectors Z) :
      |bondDeriv (subtractTrivial f F y) W (bondsAt y h) Z - bondDeriv (subtractTrivial f F' y') W' (bondsAt y' h) Z| ≤
        E / torusDecayFactor L δ ((R + 1 : ℕ) : ℝ) + C₀ * E₃ * (4 * (2 * ((R + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * ε)) := by
    refine (hcompare (fineBonds F) W W' B (R + 1) k h Z hlow hlow' hδ hE hEE hT hBc hW'σ hBa hk hb hZ).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBs (mul_nonneg hC₀ hE₃))
  set ι : (Fin 4 → ℤ) × Fin 4 → F.Site F.depth × Fin 4 :=
    fun p => ((y + siteOfCoords F.depth p.1 : F.Site F.depth), p.2) with hι
  set ι' : (Fin 4 → ℤ) × Fin 4 → F'.Site F'.depth × Fin 4 :=
    fun p => ((y' + siteOfCoords F'.depth p.1 : F'.Site F'.depth), p.2) with hι'
  have hinj : Set.InjOn ι (bondLabels R : Set _) := bondLabels_injOn hper y
  have hinj' : Set.InjOn ι' (bondLabels R : Set _) := bondLabels_injOn hper' y'
  have hleft := fun {k : ℕ} c Z => lowOrderBounds hrow hlow hδ hE y hWσ (k := k) c Z
  have hright := fun {k : ℕ} c Z => lowOrderBounds hrow' hlow' hδ hE y' hW'σ (k := k) c Z
  have hEC : DerivativesCompare (subtractTrivial f F y) (subtractTrivial f F' y') W W' (bondLabels R) ι ι'
      (E / torusDecayFactor L δ ((R + 1 : ℕ) : ℝ) + C₀ * E₃ * (4 * (2 * ((R + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * ε)))
      (E / torusDecayFactor L δ (R : ℝ)) E := by
    exact ⟨fun k c Z _ hk hZ => hnear k (fun i => (c i).1) Z hk (fun i => bondWithinRadius_of_mem (c i).2) hZ,
      fun _ c Z h₁ h₂ hZ ⟨l, hl⟩ => (hleft c Z h₁ h₂ hZ).2 R
        ((radius_le_siteSupDist_of_not_mem y (c l) hl).trans (siteSupDist_le_bondSpan y c l)),
      fun _ c Z h₁ h₂ hZ ⟨l, hl⟩ => (hright c Z h₁ h₂ hZ).2 R
        ((radius_le_siteSupDist_of_not_mem y' (c l) hl).trans (siteSupDist_le_bondSpan y' c l)),
      fun _ c Z h₁ h₂ hZ => (hright c Z h₁ h₂ hZ).1⟩
  have hpn (p : (Fin 4 → ℤ) × Fin 4) (hp : p ∈ bondLabels R) := by
    have h := motionComponents_near P hCp hCK hNP e he X hX hα hα' (cellIndex F.blockSide (o₀ + p.1))
      (cellRemainder F.blockSide (o₀ + p.1)) p.2 (cellRemainder_mem_centredCube P.odd_blockSide _)
      (hlab p.1 (fun l => ((mem_bondLabels.1 hp) l).trans (by push_cast; linarith)))
    rwa [← hsite p.1, ← hsite' p.1] at h
  have hμ {k : ℕ} (v : Fin k → Fin 2) (hv : ∀ p ∈ bondLabels R, ‖motionComponent α v (ι p).1 (ι p).2 -
    motionComponent α' v (ι' p).1 (ι' p).2‖ ≤ Cp * (C * e₁)) : ∑ p ∈ bondLabels R, ‖motionComponent α v
    (ι p).1 (ι p).2 - motionComponent α' v (ι' p).1 (ι' p).2‖ ≤ 4 * (2 * (R : ℝ) + 1) ^ 4 * (Cp * (C * e₁)) := by
    simpa only [nsmul_eq_mul, card_bondLabels] using Finset.sum_le_card_nsmul _ _ _ hv
  have hμ1 (l : Fin 2) := hμ ![l] fun p hp => (hpn p hp).1 l
  have hμ2 := hμ ![0, 1] fun p hp => (hpn p hp).2
  have hCe0 : 0 ≤ C * e₁ := mul_nonneg P.C_nonneg he₁p.le
  have hμ0 : 0 ≤ 4 * (2 * (R : ℝ) + 1) ^ 4 * (Cp * (C * e₁)) := by positivity
  have hε₁0 : 0 ≤ E / torusDecayFactor L δ ((R + 1 : ℕ) : ℝ) +
      C₀ * E₃ * (4 * (2 * ((R + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * ε)) :=
    add_nonneg (div_nonneg hE (AdmissibleParameters.torusDecayFactor_pos _ _ _).le) (by positivity)
  have hε₂0 : 0 ≤ E / torusDecayFactor L δ (R : ℝ) := div_nonneg hE (AdmissibleParameters.torusDecayFactor_pos _ _ _).le
  obtain ⟨d1, d2⟩ := hTM F F' F.depth F'.depth ((Fin 4 → ℤ) × Fin 4) (fineBonds F) (fineBonds F') (subtractTrivial f F y)
    (subtractTrivial f F' y') W W' (bondLabels R) ι ι' _ _ E K _ α α' hT hT' hinj hinj'
    (smooth_subtractTrivial hrow hlow hWσ y) (smooth_subtractTrivial hrow' hlow' hW'σ y') hε₁0 hε₂0 hE (zero_le_one.trans hK) hμ0 hEC hα.zero hα'.zero hα.smooth
    hα'.smooth hK1 hK1' hK2 hK2' hμ1 hμ2
  obtain ⟨b0, b1⟩ := lower_orders_le hε₁0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₂0) hE hμ0 hK
  intro k hk; have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl
  · have d0 := hnear 0 Fin.elim0 Fin.elim0 (by decide) (fun i => i.elim0) (fun i => i.elim0)
    rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero] at d0
    have hw : leftTranslate (α 0) W = W := funext fun x => funext fun i => by
      simp only [leftTranslate, hα.zero, expUnit_at_zero, one_mul]
    have hw' : leftTranslate (α' 0) W' = W' := funext fun x => funext fun i => by
      simp only [leftTranslate, hα'.zero, expUnit_at_zero, one_mul]
    simpa only [iteratedFDeriv_zero_apply, hw, hw'] using d0.trans b0
  · simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using! (d1 0).trans b1
  · simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using! d2
end site
theorem final_bound {E η K Cp C Ct C₀ σ D₀ D₁ Rr e₁ : ℝ} (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hCt : C ≤ Ct) (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp) (hK : 1 ≤ K) (hD₀ : 0 < D₀)
    (hD : D₀ ≤ D₁) (hR : 0 ≤ Rr) (he : 0 < e₁) :
    (E / D₁ + C₀ * (E / η) * (4 * (2 * (Rr + 1) + 1) ^ 4 * (2 * (C * σ * e₁)))) * (K ^ 2 + K) +
        2 * (E / D₀) * (K ^ 2 + K) + E * (2 * K + 1) * (4 * (2 * Rr + 1) ^ 4 * (Cp * (C * e₁))) ≤
      E * ((3 * (K ^ 2 + K) + 8 * (K ^ 2 + K) * C₀ * Ct + 4 * (2 * K + 1) * Cp * Ct) *
        (1 / D₀ + (1 / η) * (2 * Rr + 5) ^ 4 * e₁)) := by
  -- Compare both error terms with the same sum of reciprocal distance and
  -- exponential tail, so only the coefficients need to be collected.
  let u := 1 / D₀; let v := (1 / η) * (2 * Rr + 5) ^ 4 * e₁
  have hCt0 : 0 ≤ Ct := hC.trans hCt
  have hu : u ≤ u + v := le_add_of_nonneg_right (by unfold v; positivity)
  have hv : v ≤ u + v := le_add_of_nonneg_left (by unfold u; positivity)
  have dist : E / D₀ ≤ E * (u + v) := by
    refine le_trans (b := E * u) ?_ (mul_le_mul_of_nonneg_left hu hE)
    unfold u; rw [mul_one_div]
  have dist' := (div_le_div_of_nonneg_left hE hD₀ hD).trans dist
  have tail : C₀ * (E / η) * (4 * (2 * (Rr + 1) + 1) ^ 4 * (2 * (C * σ * e₁))) ≤ E * (8 * C₀ * Ct * (u + v)) := by
    calc
      _ ≤ C₀ * (E / η) * (4 * (2 * Rr + 5) ^ 4 * (2 * (Ct * e₁))) := by
        have : C * σ ≤ Ct := (mul_le_of_le_one_right hC hσ1).trans hCt
        gcongr _ * (_ * ?_ ^ 4 * (2 * (?_ * _))) <;> linarith
      _ = E * (8 * C₀ * Ct * v) := by unfold v; ring
      _ ≤ _ := by gcongr
  have localTail : 4 * (2 * Rr + 1) ^ 4 * (Cp * (C * e₁)) ≤ 4 * Cp * Ct * (u + v) := by
    calc
      _ ≤ 4 * (2 * Rr + 5) ^ 4 * (Cp * (Ct * e₁)) := by gcongr <;> linarith
      _ = 4 * Cp * Ct * (1 * (2 * Rr + 5) ^ 4 * e₁) := by ring
      _ ≤ 4 * Cp * Ct * v := by
        have : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by linarith)
        unfold v; gcongr
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add dist' tail) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dist (by positivity)) (by positivity)))
    (mul_le_mul_of_nonneg_left localTail (by positivity))).trans_eq ?_
  ring
def componentSumBound (Mc : ℕ → ℝ) (Cg : ℝ) (L : ℕ) : ℝ := max 1 ((|Mc 1| + |Mc 2|) * (|Cg| * (L : ℝ) ^ 4))
def comparisonConstant (C₀ Cp Ct K : ℝ) : ℝ := 3 * (K ^ 2 + K) + 8 * (K ^ 2 + K) * C₀ * Ct + 4 * (2 * K + 1) * Cp * Ct
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
set_option maxRecDepth 100000 in
theorem cellExpansion_locality_of_flow (hTM : TwoMotionsCompare) (hFl : FlowBetweenFields)
    (hshort : ∀ u v : imaginaryQuaternions,
      ‖((expUnit u : UnitQuaternion) : ℍ[ℝ]) - ((expUnit v : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖u - v‖)
    (hSm : SmoothAlongMotion) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (Mf : ColdChainParameters → ℕ → ℝ)
    (hMf : ∀ c : ColdChainParameters, FrameMotionControl 3 (fun k => |16 ^ k * c.Kk k|) (Mf c))
    (Cgf : ColdChainParameters → ℝ)
    (hCg : ∀ c : ColdChainParameters, 0 < c.κ₂ → ∀ G : BlockFrame, Odd G.blockSide → IsLargeCubicTorus G → ∀ z : G.Cell,
      ∑ b ∈ fineBonds G, Real.exp (-(c.κ₂ * cellSupDist (enclosingCell b.1) z)) ≤ Cgf c * (G.blockSide : ℝ) ^ 4)
    (Cpf : ℝ → ℝ) (hCp : ∀ Ct : ℝ, 0 ≤ Ct → 0 ≤ Cpf Ct ∧ MotionComponentsBound (Ct + 1) (Cpf Ct))
    (T : StepParameters) (hd : T.IsOrdered) (hP : FrameBoundsForParameters T ∧
      LocalExpansionParametersAt (fun _ L c Ct => comparisonConstant C₀ (Cpf Ct) Ct (componentSumBound (Mf c) (Cgf c) L)) T)
    (t : ℕ) (x : ℝ) (f : LocalFamily) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (hx : T.coupling ≤ x) (hrow : LinearResponse.IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F)
    (hrow' : LinearResponse.IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F')
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hF' : IsCubicTopTorus T.L t T.n₀ F')
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') (star : Bool)
    (Y : F.Cell) (Y' : F'.Cell) (r k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hag : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r) (hr : T.blockIndex ≤ r) (hk : k ≤ 2)
    (hb : ∀ l, BondWithinRadius r (h l)) (hX : AreUnitVectors X)
    (hcompare : ∀ o, FlowComparisonAt C₀ T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f
      (cellCentre F.depth Y + siteOfCoords F.depth o) (cellCentre F'.depth Y' + siteOfCoords F'.depth o)) :
    |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0) V (bondsAt Y h) X -
      bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y' 0) V' (bondsAt Y' h) X| ≤
      2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate r := by
  obtain ⟨⟨Cf, C, -, hC1, -, hCtC, hL40, h64, -, hσ1, -, -, -, -, -, hFH⟩, hl⟩ := hP
  obtain ⟨h16, hCt1, htail⟩ := hl r hr
  have geometry {G : BlockFrame} (ht : IsCubicTopTorus T.L t T.n₀ G) (hlarge : ∀ i, G.extent i = 0 ∨ 2 * r +
    2 < G.extent i) : G.blockSide = T.L ∧ Odd G.blockSide ∧ IsLargeCubicTorus G ∧ IsCubicTorusAbove T.L t T.n₀ G ∧
    (∀ i, 2 * r + 2 < G.extent i) ∧ (∀ i, 2 ≤ G.extent i) ∧ (∀ i, G.period G.depth i ≠ 0) ∧
    (∀ b, b ∈ fineBonds G) ∧ ∀ d : G.Site G.depth × Fin 4, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells G) := by
    obtain ⟨hGL, hGt, n, hside, hn⟩ := ht
    have hodd : Odd G.blockSide := hGL ▸ hd.odd_L
    have hs : ∀ i, 0 < G.extent i := G.extent_ge_of_constant hside (by omega)
    exact ⟨hGL, hodd, ⟨n, h64.trans hn, hside⟩,
      ⟨hGL, hGt, n, hside, hn.trans (Nat.le_mul_of_pos_right n hd.odd_L.pos)⟩,
      fun i => (hlarge i).resolve_left (hs i).ne', G.extent_ge_of_constant hside (by omega),
      fun i => (G.period_pos_of_pos (i := i) hodd.pos (hs i) G.depth).ne',
      fun b => Finset.mem_product.2 ⟨blocksCoverLowerLevel G hodd hs _, Finset.mem_univ _⟩,
      fun d => (blocksCoverLowerLevel.mem_chordBonds_iff hodd hs d).mpr⟩
  obtain ⟨hFL, hoddF, hcub, hlow, hsd, hs2, hper, hT, hch⟩ := geometry hF hag.1
  obtain ⟨hF'L, hoddF', hcub', hlow', hsd', hs2', hper', hT', hch'⟩ := geometry hF' hag.2.1
  have hLL := hF'L.trans hFL.symm
  have hL2 : 2 ≤ F.blockSide := by omega
  obtain ⟨-, hρ1, -, hδ₂, hκ₂, -, -, -⟩ := hd.chain_admissible.classical.1
  have hκ₂p : 0 < T.chainParams.κ₂ := by linarith [(show 0 < (2 : ℝ) ^ 6 * T.chainParams.δ₂ by positivity)]
  have hσ : 0 < T.σ := hd.σ_pos
  have hE : 0 ≤ T.E := by linarith [hd.one_le_E]
  have hδ : 0 ≤ T.decayRate := (div_pos hd.κ_pos (by norm_num)).le
  have hEE : T.E ≤ T.energyRatio := le_div_self hE hd.η₃_pos hd.η₃_le_one
  have fh := hFH t x F V hx hF hV; have fh' := hFH t x F' V' hx hF' hV'
  have hsm := fh.2.1 star; have hsm' := fh'.2.1 star
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  obtain ⟨hCp0, hNP⟩ := hCp T.Ct (hC0.trans hCtC : 0 ≤ T.Ct)
  set Cp := Cpf T.Ct with hCpdef
  set K := componentSumBound (Mf T.chainParams) (Cgf T.chainParams) T.L with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKb : (|Mf T.chainParams 1| + |Mf T.chainParams 2|) * (|Cgf T.chainParams| * (T.L : ℝ) ^ 4) ≤ K :=
    le_max_right _ _
  have P : ComparableTops star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk
    (frameRadius x) r F F' V V' Y Y' := ⟨hoddF, hoddF', hLL, hL2, hsd, hsd', h16,
    hδ₂, hσ.le, hσ1, hρ1, hC0, hsm, hsm', fh.2.2.2 F' V' Y Y' r hF' hV' hag star, hag, hch, hch'⟩
  have hcold : ∀ {G : BlockFrame} {U : G.GaugeField G.top}
      (_ : FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk
        (frameRadius x) U),
      IsSmallCurvature (3 / 4 * T.σ) (chartedField (frameCoordField star T.a T.chainParams.ρA (frameRadius x) U) U) := by
    refine @fun G U hs => hs.small_curvature.mono ?_
    split_ifs <;> nlinarith
  have hW := hcold hsm; have hW' := hcold hsm'
  set e₁ := Real.exp (-(T.chainParams.δ₂ / 8 * r)) with he₁
  have he₁p : 0 < e₁ := Real.exp_pos _
  have hsmall : C * e₁ ≤ 1 / 64 := (mul_le_mul_of_nonneg_right hCtC he₁p.le).trans hCt1
  have motion {G : BlockFrame} {U : G.GaugeField G.top} (Z : G.Cell) (hGL : G.blockSide = T.L)
      (hGo : Odd G.blockSide) (hGc : IsLargeCubicTorus G) (hp : ∀ i, G.period G.depth i ≠ 0)
      (hc : ∀ d : G.Site G.depth × Fin 4, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells G))
      (hs : FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk
        (frameRadius x) U)
      (e : Fin 2 → (Fin 4 → ℤ) × Fin 4) (Xe : Fin 2 → imaginaryQuaternions) (hXe : AreUnitVectors Xe) :
      ∃ α, IsFrameMotion star T.a T.chainParams.ρA (frameRadius x) U (bondsAt Z e) Xe α ∧
        (∀ l, ∑ b ∈ fineBonds G, ‖motionComponent α ![l] b.1 b.2‖ ≤ K) ∧
        ∑ b ∈ fineBonds G, ‖motionComponent α ![0, 1] b.1 b.2‖ ≤ K := by
    obtain ⟨α, h0, hdiff, htree, hid, hαb⟩ :=
      frameMotion_at_endpoint (hMf T.chainParams) star T.a T.chainParams.ρA T.chainParams.κ₂
        (frameRadius x) 2 U 0 (bondsAt Z e) Xe hXe hp hκ₂p.le hc
        (fun y i ht => by
          simp only [coordsAboveFrame, SharedProofs.stepCoordinates_zero, add_zero, zero_add]
          linarith only [hs.norm_add_le _ (hc _ ht), hρ1, hσ])
        hs.analytic (fun d hd k c' X' hk hX' =>
          (hs.deriv_bound d hd k c' X' hk hX').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
    let M := Mf T.chainParams
    have sum {q : ℕ} (v : Fin q → Fin 2) (i : Fin q) (hq : q ≤ 3) (hm : M q ≤ |M 1| + |M 2|) :
        ∑ b ∈ fineBonds G, ‖motionComponent α v b.1 b.2‖ ≤ K := by
      refine le_trans (b := (|M 1| + |M 2|) * (|Cgf T.chainParams| * (G.blockSide : ℝ) ^ 4)) ?_ (by rw [hGL]; exact hKb)
      refine CentredExpansionNearUniformTopProof.sum_fineBonds_le (q := |M 1| + |M 2|) (by positivity)
        ((hCg T.chainParams hκ₂p G hGo hGc (bondsAt Z e (v i)).1).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) _ fun b => ?_
      exact (hαb q v b.1 b.2 i hq).trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    refine ⟨α, ⟨h0, hdiff, htree, hid.mono fun τ h => ?_⟩,
      fun l => sum ![l] 0 (by decide) ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
      sum ![0, 1] 0 (by decide) ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    rwa [LocalDensityAtFrame.fieldAboveFrame_zero, LocalDensityAtFrame.fieldAboveFrame_zero] at h
  clear hL40 hFH fh fh'
  have hWσ := hW.mono (by linarith : 3 / 4 * T.σ ≤ T.σ)
  have hWσ' := hW'.mono (by linarith : 3 / 4 * T.σ ≤ T.σ)
  set Rr : ℝ := ((T.L * (r / 4) : ℕ) : ℝ) with hRr; have hRr0 : 0 ≤ Rr := Nat.cast_nonneg _
  set D₀ := torusDecayFactor T.L T.decayRate Rr with hD₀
  set D₁ := torusDecayFactor T.L T.decayRate (Rr + 1) with hD₁
  have hD₀p : 0 < D₀ := AdmissibleParameters.torusDecayFactor_pos _ _ _
  have hDD : D₀ ≤ D₁ := BlockAverages.torusDecayFactor_mono_of_nonneg _ hδ hRr0 (by linarith)
  have hnum := final_bound hE hd.η₃_pos hd.η₃_le_one hσ.le hσ1 hC0 hCtC hC₀ hCp0 hK1 hD₀p hDD hRr0 he₁p
  set Q₂ := (T.E / D₁ + C₀ * (T.E / T.η₃) * (4 * (2 * (Rr + 1) + 1) ^ 4 * (2 * (C * T.σ * e₁)))) * (K ^ 2 + K) +
        2 * (T.E / D₀) * (K ^ 2 + K) + T.E * (2 * K + 1) * (4 * (2 * Rr + 1) ^ 4 * (Cp * (C * e₁))) with hQ₂
  have hend : (F.blockSide : ℝ) ^ 4 * Q₂ ≤ 2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate r := by
    rw [hFL]
    have h1 : (T.L : ℝ) ^ 4 * Q₂ ≤ T.E * localExpansionTail T (comparisonConstant C₀ Cp T.Ct K) r := by
      refine (mul_le_mul_of_nonneg_left hnum (by positivity)).trans (le_of_eq ?_)
      unfold localExpansionTail comparisonConstant; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left htail hE).trans (le_of_eq (by ring)))
  have hsite := site_derivs_of_flow_comparison P hTM hFl hshort hC₀ hCp0 (by linarith : C ≤ T.Ct + 1)
    hNP hrow hrow' hlow hlow' hσ hδ hE hEE hK1 hT hT' hW hW' hsmall
  -- Pad to the same two-slot motion for all orders. The subfamily formula
  -- then sums the matching site derivatives without separate cell arguments.
  obtain ⟨U, hU⟩ := ChartSecondDeriv.exists_norm_eq_one
  let e (i : Fin 2) := if hi : i.val < k then h ⟨i.val, hi⟩ else (0, 0)
  let Xe (i : Fin 2) := if hi : i.val < k then X ⟨i.val, hi⟩ else U
  have he (i) : BondWithinRadius r (e i) := by
    unfold e; split_ifs with hi
    · exact hb _
    refine ⟨fun l => by simp, fun l => ?_⟩
    rw [zero_add]; exact (PeriodicLattice.IsometryInvariance.abs_single_one_le 0 l).trans (by omega)
  have hXe : AreUnitVectors Xe := fun i => by
    unfold Xe; split_ifs
    · exact hX _
    · exact hU
  obtain ⟨α, hα, a1, a3⟩ := motion Y hFL hoddF hcub hper hch hsm e Xe hXe
  obtain ⟨α', hα', a2, a4⟩ := motion Y' hF'L hoddF' hcub' hper' hch' hsm' e Xe hXe
  have eb {G : BlockFrame} (Z : G.Cell) : bondsAt Z h = bondsAt Z e ∘ Fin.castLE hk := funext fun i => by
    simp [bondsAt, e]
  have eX : X = Xe ∘ Fin.castLE hk := funext fun i => by simp [Xe]
  have hk3 : k ≤ 3 := by omega
  rw [eb Y, eb Y', eX,
    blockVariationAlongMotion (star := star) (a := T.a) (ρ := T.chainParams.ρA) (m := frameRadius x)
      (η := 0) (V := V) (c := bondsAt Y e) (X := Xe) hSm hk3 (Fin.castLE hk) f Y hper hα.zero hα.smooth
      (by simpa only [LocalDensityAtFrame.fieldAboveFrame_zero] using hα.eventually_moved)
      (smooth_subtractTrivial hrow hlow hWσ),
    blockVariationAlongMotion (star := star) (a := T.a) (ρ := T.chainParams.ρA) (m := frameRadius x)
      (η := 0) (V := V') (c := bondsAt Y' e) (X := Xe) hSm hk3 (Fin.castLE hk) f Y' hper' hα'.zero hα'.smooth
      (by simpa only [LocalDensityAtFrame.fieldAboveFrame_zero] using hα'.eventually_moved)
      (smooth_subtractTrivial hrow' hlow' hWσ')]
  unfold blockFineSites
  rw [sum_block_eq hoddF hs2 Y, sum_block_eq hoddF' hs2' Y', hLL, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ Q₂ (fun o ho => ?_)).trans ?_)
  · simpa only [Nat.cast_add_one (T.L * (r / 4))] using! hsite e he Xe hXe hα hα' a1 a2 a3 a4 o ho (hcompare o) k hk
  · simpa only [nsmul_eq_mul, GeneratorMeans.card_centredCube_real hoddF] using! hend

end ExpansionAtFrameLocalityAux
open ExpansionAtFrameLocalityAux in
theorem expansionLocality (hTM : TwoMotionsCompare) (hFl : FlowBetweenFields)
    (hflow : DerivBoundAlongFlow) (hNP : NearMotionComponentsOfTwoTops) (hSh : ChartedFieldLipschitz)
    (hSm : SmoothAlongMotion) (hM : motionAboveFrameStatement) (hgeo : CubicTorusCellGeometry)
    (hFr : FrameBoundsEventually) (hLet : LocalExpansionParametersEventually) :
    ExpansionAtFrameLocality ∧ FrameLocality.frameFamilyLocalStatement := by
  -- The same constants work across two tori and within one fixed torus.
  suffices both : EventuallyInParameters (fun T =>
      ExpansionAtFrameLocalityAt T ∧ FrameLocality.frameFamilyLocalAt T) from
    ⟨EventuallyInParameters.mono_ordered both fun _ _ h => h.1,
      EventuallyInParameters.mono_ordered both fun _ _ h => h.2⟩
  obtain ⟨C₀, hC₀, hcmp⟩ := exists_flow_comparison hflow
  choose Mf _ hMf using fun c : ColdChainParameters => hM 3 (fun k => |16 ^ k * c.Kk k|) (fun k => abs_nonneg _)
  choose! Cgf _ hCg using fun (c : ColdChainParameters) h => hgeo.2 c.κ₂ h
  choose! Cpf hCp using fun (Ct : ℝ) (h : 0 ≤ Ct) => hNP (Ct + 1) (by linarith)
  have hjoin := EventuallyInParameters.and hFr
    (hLet fun _ L c Ct => comparisonConstant C₀ (Cpf Ct) Ct (componentSumBound (Mf c) (Cgf c) L))
  refine EventuallyInParameters.mono_ordered hjoin fun T hd hP => ?_
  have compareCells := cellExpansion_locality_of_flow hTM hFl hSh.1 hSm hC₀ Mf hMf Cgf hCg Cpf hCp T hd hP
  constructor
  · intro t x f F V hx hrow hF hV star F' V' Y Y' r k h X hF' hV' hag hr hk hb hX
    exact compareCells t x f F F' V V' hx (NearFlatRestriction.regularFamily_on_torus hrow F)
      (NearFlatRestriction.regularFamily_on_torus hrow F') hF hF' hV hV' star Y Y' r k h X hag hr hk hb hX
      (fun _ => hcmp (F' := F') _ _ (NearFlatRestriction.regularFamily_on_torus hrow F)
      (fun h₁ h₂ => hrow.locality F F' h₁ h₂ _ _))
  · intro t x f F V hx hrow hF hV star V' Y r k h X hV' hag hr hk hb hX
    exact compareCells t x f F F V V' hx hrow hrow hF hF hV hV' star Y Y r k h X hag hr hk hb hX
      (fun _ => hcmp (F' := F) _ _ hrow (fun h₁ _ => hrow.locality h₁ _))
end YangMills.Construction.ColdStepAtMirrorFrames
end
