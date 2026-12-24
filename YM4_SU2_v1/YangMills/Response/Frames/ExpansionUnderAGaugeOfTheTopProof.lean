import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
import YangMills.Polymers.Frames.FirstVariationAtAFlatField
import YangMills.Polymers.Contours.AllowedStatesReadTheirBoxProof
import YangMills.Minimizers.Chains.HomotopyFormulaProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open scoped Quaternion
open YangMills.Construction.BlockAverages
namespace NearUniformTop
open BlockOffsets
variable {F : BlockFrame}
def offsetSupNorm (o : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun l => (o l).natAbs
theorem withinRadius_offsetSupNorm (o : Fin 4 → ℤ) : WithinRadius (offsetSupNorm o) o := by apply LatticeFractionalIntegration.PowerWeightKernel.abs_apply_le_supNorm
theorem offsetSupNorm_le_of_withinRadius {r : ℕ} {o : Fin 4 → ℤ} (h : WithinRadius r o) :
    offsetSupNorm o ≤ r := h.sup_natAbs_le
theorem withinRadius_mono {r r' : ℕ} {o : Fin 4 → ℤ} (h : r ≤ r') (ho : WithinRadius r o) : WithinRadius r' o := by apply InBoxTransfer.offsetInBox_mono <;> assumption
theorem minimalOffset_add_siteOfCoords {r : ℕ} (z : F.Cell) (h : Fin 4 → ℤ) (hb : WithinRadius r h)
    (hs : ∀ i, 2 * r + 2 < F.extent i) : minimalOffset z (z + siteOfCoords F.top h) = h :=
  FlatResponseSums.siteOffset_add_siteOfCoords z h fun i => by
    rw [period_top]; have := hb i
    have hi := hs i; omega
end NearUniformTop
open NearUniformTop BlockOffsets
theorem derivsNearUniformTop (hflow : DerivBoundAlongFlow)
    :
    DerivsNearUniformTop := fun a L c ha hLo hc ε hε => by
  obtain ⟨C₀, hC₀, hfl⟩ := hflow
  obtain ⟨⟨hρ0, hρ1, hs₀, hδ₂, hκ₂, hK, hC1, hKk⟩, hall⟩ := hc.classical
  have hten : Filter.Tendsto (fun R : ℕ => c.Kk 3 * Real.exp (-(c.δ₂ / 16 * (R : ℝ)))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(c.δ₂ / 16 * x))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop (by positivity)))
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (c.Kk 3)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hten.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max R₁ 16, fun R hR => ?_⟩; obtain ⟨hRR₁, hR16⟩ := max_le_iff.mp hR
  have hMs : 0 ≤ c.Kk 1 + c.Kk 2 + c.Kk 3 := by positivity [hKk 1, hKk 2, hKk 3]
  set N₀ : ℝ := C₀ * (c.Kk 1 + c.Kk 2 + c.Kk 3) * (4 * (2 * (R : ℝ) + 1) ^ 4 * (6 * R)) with hN₀
  have hRr : (16 : ℝ) ≤ R := by exact_mod_cast hR16
  set sb : ℝ := min (c.s₀ / (26 * (R : ℝ))) (ε / (2 * (N₀ + 1))) with hsb
  refine ⟨4 / 5 * sb, by positivity, fun σ F V Y hσ hσ0 hF hs hV hn b e X hb hbd hed hX => ?_⟩
  set s := 5 / 4 * σ with hsdef; have hs0 : 0 < s := by positivity
  have hsl : s ≤ sb := by rw [hsdef]; linarith
  have c1 : s + 8 * (3 * (R : ℝ) * s) < c.s₀ := by
    have h := hsl.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hs0, mul_le_mul_of_nonneg_right hRr hs0.le]
  have c3 : N₀ * s ≤ ε / 2 := by
    have h := hsl.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith only [h, hs0]
  set r := (R - 2) / 2 with hr
  have hper (i) : 2 * r + 2 < F.period F.top i := by
    rw [period_top]
    have := hs i; omega
  -- R is fixed before σ is chosen. A sharp box cut therefore stays in the
  -- curvature domain once σ is small enough, exactly as for a pair of fine fields.
  obtain ⟨Bf, hflowc, heq, hsum⟩ := flowBetweenLevels F F F.top F.top
    (finiteCells F ×ˢ Finset.univ) (uniformField F F.top) V Y Y r (3 * (R : ℝ) * s) s c.s₀
    hper (by positivity) (uniformField_small hs0) c1 (fun g i hg => by
      simp only [uniformField, inv_one, mul_one]
      exact hn R (g, i) le_rfl ⟨withinRadius_mono (by omega) hg,
        withinRadius_mono (by omega) (withinRadius_add_single g i hg)⟩)
  have hV1 : IsSmallCurvature c.s₀ (expFlow Bf (uniformField F F.top) 1) := hflowc 1 zero_le_one le_rfl
  have hV0 : IsSmallCurvature c.s₀ V := fun p hp =>
    (hV p hp).trans (show s < c.s₀ by linarith only [c1, show (0 : ℝ) ≤ 3 * (R : ℝ) * s by positivity])
  have hside2 : ∀ i, 2 ≤ F.extent i := fun i => by have := hs i; omega
  have hLF : Odd F.blockSide := by rw [hF.1]; exact hLo
  have hag : AgreeOnBall (finiteCells F) V (finiteCells F) (expFlow Bf (uniformField F F.top) 1) Y Y r :=
    ⟨fun i => Or.inr (by have := hs i; omega), fun i => Or.inr (by have := hs i; omega),
      fun _ _ => Iff.rfl, fun b hb => (heq b hb).symm⟩
  have hcmp := (hall F c.s₀ V hF hs₀ le_rfl hV0).2.2.2 F _ Y Y r hF rfl hV1 hag
  obtain ⟨x, i⟩ := b; obtain ⟨ez, ei⟩ := e
  have hxs : x ∈ sitesOfCells (finiteCells F) F.depth :=
    (Finset.mem_product.mp (chordBonds_subset_fineBonds (F := F) hb)).1
  simp only [sitesOfCells, Finset.mem_biUnion, Finset.mem_image, top_sub_depth, pow_one] at hxs
  obtain ⟨z, -, h₀, hh₀, rfl⟩ := hxs
  have hcell : enclosingCell (cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth) = z := enclosingCell_offset hLF hside2 z h₀ hh₀
  rw [hcell] at hbd
  set hY := minimalOffset Y z with hhY
  have hd : offsetSupNorm hY = cellSupDist Y z := (BlockLines.cellSupDist_comm Y z).symm
  have hlb : fineBondAt Y hY h₀ i = ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i) := by
    have hYz : Y + siteOfCoords F.top hY = z := @PatchLocality.add_siteOfCoords_cellDisplacement F Y z
    simp only [fineBondAt, hYz]
  have hbox : IsFineBondWithinRadius Y r hY h₀ i := by
    have h₁ : cellSupDist Y (enclosingCell (fineBondAt Y hY h₀ i).1) < r := by
      rw [hlb]; simp only [hcell]; omega
    refine ⟨hh₀, by rw [hlb]; exact hb, withinRadius_mono (by omega) (withinRadius_offsetSupNorm hY), h₁.le, ?_⟩
    exact (PatchLocality.cellSupDist_triangle Y (enclosingCell (fineBondAt Y hY h₀ i).1) _).trans ((Nat.add_le_add_left
        (LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le (Nat.le_succ _) hLF (fineBondAt Y hY h₀ i).1 i) _).trans h₁)
  set he := minimalOffset Y ez with hhe
  have hed' : offsetSupNorm he = cellSupDist Y ez := (BlockLines.cellSupDist_comm Y ez).symm
  have hezY : Y + siteOfCoords F.top he = ez := @PatchLocality.add_siteOfCoords_cellDisplacement F Y ez
  have hed2 : 4 * cellSupDist Y ez ≤ R := hed
  have hbe : BondWithinRadius r (he, ei) := ⟨withinRadius_mono (by omega) (withinRadius_offsetSupNorm he),
      withinRadius_mono (by omega) (withinRadius_add_single he ei (withinRadius_offsetSupNorm he))⟩
  have hbf : bondsAt Y ![(he, ei)] = ![(ez, ei)] := funext fun l => by
    fin_cases l
    simp [bondsAt, hezY]
  have hX1 : AreUnitVectors ![X] := fun l => by
    fin_cases l
    exact hX
  have h1 := hcmp.coordinateDerivatives hY h₀ i 1 ![(he, ei)] ![X] hbox le_rfl (by norm_num)
    (fun l => by fin_cases l; exact hbe) hX1
  rw [hbf, hlb] at h1
  have h1' : ‖bondDeriv (torusCoordinate a c.ρA ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i)) V ![(ez, ei)] ![X] -
      bondDeriv (torusCoordinate a c.ρA ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i))
        (expFlow Bf (uniformField F F.top) 1) ![(ez, ei)] ![X]‖ ≤ ε / 2 := by
    simp only [hcell] at h1
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hKk 3).le) (hR₁ R hRR₁).le)
    have hr2 : (R : ℝ) ≤ 2 * r + 3 := by exact_mod_cast (show R ≤ 2 * r + 3 by omega)
    have hd4 : 4 * (cellSupDist Y z : ℝ) ≤ R := by exact_mod_cast hbd
    linarith only [mul_le_mul_of_nonneg_left
      (show (R : ℝ) / 8 ≤ (r : ℝ) - cellSupDist Y z by linarith only [hRr, hr2, hd4]) hδ₂.le]
  have hmem (b) : b ∈ finiteCells F ×ˢ (Finset.univ : Finset (Fin 4)) :=
    Finset.mem_product.mpr ⟨CellShares.mem_finiteCells hside2 _, Finset.mem_univ _⟩
  have hsA : c.s₀ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  have hsm : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ContDiffThreeAlongBonds
      (torusCoordinate a c.ρA ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i))
      (expFlow Bf (uniformField F F.top) u) := fun u h0 h1u k' c' X' => by
    exact (((hc.estimates F c.s₀ _ hF hs₀ hsA (hflowc u h0 h1u)).coordinates _ hb).1 k' c' X').contDiffAt
  have hbd' : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ (l : ℕ) (c' : Fin l → F.Site F.top × Fin 4) (X' : Fin l → imaginaryQuaternions),
      1 ≤ l → l ≤ 3 → AreUnitVectors X' →
      ‖bondDeriv (torusCoordinate a c.ρA ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i))
        (expFlow Bf (uniformField F F.top) u) c' X'‖ ≤ c.Kk l := by
    intro u h0 h1u l c' X' hl1 _ hX'
    refine ((hall F c.s₀ _ hF hs₀ le_rfl (hflowc u h0 h1u)).2.2.1 _ hb l c' X' hl1 hX').trans ?_
    have hκ0 : 0 ≤ c.κ₂ := by linarith
    exact mul_le_of_le_one_right (hKk l).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h3 := hfl imaginaryQuaternions F F.top (finiteCells F ×ˢ Finset.univ)
    (torusCoordinate a c.ρA ((cellCentre F.depth z + siteOfCoords F.depth h₀ : F.Site F.depth), i)) (uniformField F F.top) Bf c.Kk hmem
    (fun l => (hKk l).le) hsm hbd' 1 ![(ez, ei)] ![X] (by norm_num) hX1
  have h4 := hsum.trans (show 4 * (2 * (r : ℝ) + 1) ^ 4 * (2 * (3 * (R : ℝ) * s)) ≤
      4 * (2 * (R : ℝ) + 1) ^ 4 * (6 * R * s) by
    rw [show 2 * (3 * (R : ℝ) * s) = 6 * R * s by ring]; have : r ≤ R := by omega
    gcongr)
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC₀ hMs))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1' (h5.trans ?_)).trans_eq (add_halves ε))
  exact le_of_eq_of_le (by rw [hN₀]; ring) c3
end
open scoped Quaternion Topology
open YangMills.Construction.BlockAverages
namespace GaugeCovariance
theorem adjointAction_add (g : UnitQuaternion) (X Y : imaginaryQuaternions) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (X + Y) = _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g X + _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g Y :=
  map_add (adjointMap g) X Y
theorem adjointAction_smul (g : UnitQuaternion) (r : ℝ) (X : imaginaryQuaternions) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (r • X) = r • _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g X :=
  map_smul (adjointMap g) r X
theorem adjointAction_sum {ι : Type} (g : UnitQuaternion) (s : Finset ι) (f : ι → imaginaryQuaternions) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (∑ l ∈ s, f l) = ∑ l ∈ s, _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (f l) :=
  map_sum (adjointMap g) f s
theorem norm_adjointAction (g : UnitQuaternion) (X : imaginaryQuaternions) :
    ‖_root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g X‖ = ‖X‖ :=
  BlockLines.norm_adjointAction g (X : ℍ[ℝ])
theorem expUnit_adjointAction (g : UnitQuaternion) (w : imaginaryQuaternions) :
    expUnit (_root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g w) = g * expUnit w * g⁻¹ :=
  YangMills.Construction.BlockAverages.expUnit_conjugation rfl
theorem toImaginary_imaginaryCoords (X : imaginaryQuaternions) : toImaginary (imaginaryCoords X) = X :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.apply_symm_apply X
theorem norm_imaginaryCoords (X : imaginaryQuaternions) : ‖imaginaryCoords X‖ = ‖X‖ :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.symm.norm_map X
end GaugeCovariance
open YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets GaugeCovariance
theorem gaugeCovarianceOfFrame_holds (hChart : chartEquivarianceStatement) : GaugeCovarianceOfFrame := by
  refine ⟨?_, ?_, @fun F γ η b => ?_⟩
  · intro F w V γ η hL hs hcov
    -- The chart transformation on chords is independent of the energy coupling.
    refine (hChart F 1 hL hs).gauge_on_chords γ (fun x i => w (x, i) V + stepCoordinates η x i)
      (fun x i => w (x, i) (gaugeTransform γ V) + stepCoordinates (adjointStepVariable γ η) x i) V ?_
    rintro ⟨x, i⟩ hb; simp only [stepCoordinates, dif_pos hb, adjointStepVariable]
    rw [hcov _ hb, GaugeCovariance.adjointAction_add, toImaginary_imaginaryCoords]
  · intro F j k G G' V γ c X hev
    have hg (τ) : gaugeTransform γ (leftTranslate (bondSpread c X τ) V) =
        leftTranslate (bondSpread c (fun l => ColdStepAtMirrorFrames.adjointAction (γ (c l).1) (X l)) τ) (gaugeTransform γ V) := by
      funext z i
      have hS : bondSpread c (fun l => ColdStepAtMirrorFrames.adjointAction (γ (c l).1) (X l)) τ z i =
          ColdStepAtMirrorFrames.adjointAction (γ z) (bondSpread c X τ z i) := by
        unfold bondSpread
        rw [_root_.YangMills.Construction.ColdStepAtMirrorFrames.GaugeCovariance.adjointAction_sum]
        refine Finset.sum_congr rfl fun l _ => ?_; by_cases e : c l = (z, i)
        · have : (c l).1 = z := by rw [e]
          simp only [e, if_true, _root_.YangMills.Construction.ColdStepAtMirrorFrames.GaugeCovariance.adjointAction_smul, this]
        · simp only [e, if_false]; exact (map_zero (adjointMap (γ z))).symm
      simp only [gaugeTransform, leftTranslate]; rw [hS, expUnit_adjointAction]; group
    unfold bondDeriv
    have e : (fun τ => G' (leftTranslate (bondSpread c (fun l => ColdStepAtMirrorFrames.adjointAction (γ (c l).1) (X l)) τ)
        (gaugeTransform γ V))) =ᶠ[𝓝 0] fun τ => G (leftTranslate (bondSpread c X τ) V) :=
      hev.mono fun τ h => by show G' _ = _; rwa [← hg]
    rw [((Filter.EventuallyEq.iteratedFDeriv ℝ e k).self_of_nhds)]
  · have h1 : ‖toImaginary (η b)‖ = ‖η b‖ :=
      _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map (η b)
    simp only [adjointStepVariable]
    rw [norm_imaginaryCoords, _root_.YangMills.Construction.ColdStepAtMirrorFrames.GaugeCovariance.norm_adjointAction, h1]
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.AdjointInvariantForms
open scoped Quaternion
open BlockAverages
theorem inner_eq_sum_imaginaryComponent (X Y : imaginaryQuaternions) :
    inner ℝ (X : ℍ[ℝ]) (Y : ℍ[ℝ]) = ∑ e : Fin 3, imaginaryComponent e X * imaginaryComponent e Y := by
  simp [Fin.sum_univ_three, imaginaryComponent, Quaternion.inner_def]; exact Or.inl X.2
end YangMills.Construction.AdjointInvariantForms
noncomputable section
namespace YangMills.Construction.GaugeAlongMotion
open scoped Quaternion Topology
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Estimates
section calculus
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
theorem norm_iteratedFDeriv_comp_single_le {p n : ℕ} {g : E₁ → E₂} {β : (Fin p → ℝ) → E₁}
    {x : Fin p → ℝ} (hg : ContDiffAt ℝ n g (β x)) (hβ : ContDiffAt ℝ n β x) (ω : Fin p → ℝ)
    (h0 : ∀ i, 0 ≤ ω i) (h1 : ∀ i, ω i ≤ 1) (A : ℕ → ℝ) (hA : ∀ r, 0 ≤ A r)
    (hpart : ∀ (r : ℕ) (J : Fin r → Fin p) (l : Fin r), r ≤ n →
      ‖iteratedFDeriv ℝ r β x fun q => Pi.single (J q) 1‖ ≤ A r * ω (J l))
    {r : ℕ} (J : Fin r → Fin p) (l : Fin r) (hr : r ≤ n) : ‖iteratedFDeriv ℝ r (g ∘ β) x fun q => Pi.single (J q) 1‖ ≤
      (∑ c : OrderedFinpartition r, ‖iteratedFDeriv ℝ c.length g (β x)‖ * ∏ m, A (c.partSize m)) * ω (J l) := by
  have hr' : ((r : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hr
  rw [Calculus.iteratedFDeriv_comp_eq_sum (hg.of_le hr') (hβ.of_le hr'), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun c _ => (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  -- The part containing l supplies its weight. All other weights cost at most one.
  have hpart' (m) (i : Fin (c.partSize m)) := hpart _ (J ∘ c.emb m) i ((c.partSize_le m).trans hr)
  have hw := hpart' (c.index l) (c.invEmbedding l); simp only [Function.comp_apply, c.emb_invEmbedding] at hw
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (c.index l)),
    ← Finset.prod_erase_mul Finset.univ (fun m => A (c.partSize m)) (Finset.mem_univ (c.index l)), mul_assoc]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_) hw
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ => hA _)
  exact (hpart' m ⟨0, c.partSize_pos m⟩).trans (mul_le_of_le_one_right (hA _) (h1 _))
end calculus
-- bond
theorem iteratedFDeriv_const_add_clm_of_two_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) (v₀ : E₂)
    {r : ℕ} (hr : 2 ≤ r) (x : E₁) : iteratedFDeriv ℝ r (fun τ => v₀ + L τ) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hfd : fderiv ℝ (fun τ => v₀ + L τ) = fun _ => L := funext fun y => (L.hasFDerivAt.const_add v₀).fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, hfd]; simp [iteratedFDeriv_const_of_ne (show m ≠ 0 by omega)]
  exact (continuousMultilinearCurryRightEquiv' ℝ m E₁ E₂).symm.map_zero
theorem iteratedFDeriv_one_const_add_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) (v₀ : E₂)
    (x : E₁) (v : Fin 1 → E₁) : iteratedFDeriv ℝ 1 (fun τ => v₀ + L τ) x v = L (v 0) := by
  rw [iteratedFDeriv_one_apply, ((L.hasFDerivAt).const_add v₀).fderiv]
theorem iteratedFDeriv_prodMk_apply {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {f : E₁ → E₂}
    {g : E₁ → E₃} {x : E₁} {q : ℕ} (hf : ContDiffAt ℝ q f x) (hg : ContDiffAt ℝ q g x) (v : Fin q → E₁) :
    iteratedFDeriv ℝ q (fun τ => (f τ, g τ)) x v = (iteratedFDeriv ℝ q f x v, iteratedFDeriv ℝ q g x v) := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl]; rfl
theorem norm_iteratedFDeriv_affine_single_le {p q : ℕ} (z : imaginaryQuaternions)
    (Lm : (Fin p → ℝ) →L[ℝ] imaginaryQuaternions) (J : Fin q → Fin p) (l : Fin q) {R : ℝ} (h0 : 0 ≤ R) (hL : ‖Lm
    (Pi.single (J l) 1)‖ ≤ R) : ‖iteratedFDeriv ℝ q (fun τ => z + Lm τ) 0 fun e => Pi.single (J e) 1‖ ≤ R := by
  by_cases h2 : 2 ≤ q
  · rw [iteratedFDeriv_const_add_clm_of_two_le _ _ h2]; simpa using h0
  · have hq : q = 1 := le_antisymm (by omega) (Nat.zero_lt_of_lt l.isLt)
    subst hq; rwa [iteratedFDeriv_one_const_add_clm, ← Subsingleton.elim l 0]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def coordinateCombination {p : ℕ} (g : Fin p → E) : (Fin p → ℝ) →L[ℝ] E :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin p → ℝ) →L[ℝ] ℝ).smulRight (g l)
theorem coordinateCombination_apply {p : ℕ} (g : Fin p → E) (τ : Fin p → ℝ) :
    coordinateCombination g τ = ∑ l, τ l • g l := by simp [coordinateCombination]
theorem coordinateCombination_single {p : ℕ} (g : Fin p → E) (l : Fin p) :
    coordinateCombination g (Pi.single l 1) = g l :=
  Eq.trans (coordinateCombination_apply _ _) (by simp [Pi.single_apply])
end
theorem gaugeAlongMotionStatement_holds : gaugeAlongMotionStatement := fun n A B hA hB => by
  obtain ⟨Lg, U, _, hU, -, hdiag, -, hexp, hzero, -, hfd, han, -⟩ := conjugatedExpLogSmooth_holds
  have hLg : ContDiffAt ℝ n Lg 0 := (han 0).contDiffAt; have hL0 : Lg 0 = 0 := hzero 0
  have hU0 : (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) ∈ U := hdiag 0
  let A₀ : ℕ → ℝ := fun q => A q + B; have hA₀ (q) : 0 ≤ A₀ q := add_nonneg (hA q) hB
  let M : ℕ → ℝ := fun q => ∑ c : OrderedFinpartition q, ‖iteratedFDeriv ℝ c.length Lg 0‖ * ∏ m, A₀ (c.partSize m)
  have hM (q) : 0 ≤ M q := Finset.sum_nonneg fun c _ =>
    mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _) (Finset.prod_nonneg fun m _ => hA₀ _)
  refine ⟨M, hM, fun F j p W α ψ ω hper hα0 hαs hω0 hω1 hαp hψ => ?_⟩
  classical
  have hne (i) : NeZero (F.period j i) := ⟨hper i⟩
  let a₁ : F.Site j → (Fin p → ℝ) →L[ℝ] imaginaryQuaternions := fun x => coordinateCombination fun l => ψ l x
  let a₃ : F.Site j → Fin 4 → (Fin p → ℝ) →L[ℝ] imaginaryQuaternions := fun x i =>
    coordinateCombination fun l => ColdStepAtMirrorFrames.adjointAction (W x i) (ψ l (x + unitStep j i))
  let β : F.Site j → Fin 4 → (Fin p → ℝ) → imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions :=
    fun x i τ => (0 + a₁ x τ, α τ x i, 0 + a₃ x i τ)
  have hβ0 (x i) : β x i 0 = 0 := by simp only [β, map_zero, add_zero, hα0]; rfl
  have hβs : ∀ (N : ℕ), (N : WithTop ℕ∞) ≤ n → ∀ x i, ContDiffAt ℝ N (β x i) 0 := fun N hN x i =>
    (contDiffAt_const.add (a₁ x).contDiff.contDiffAt).prodMk
      (((hαs x i).of_le hN).prodMk (contDiffAt_const.add (a₃ x i).contDiff.contDiffAt))
  have hpart (x) (i) (q : ℕ) (J : Fin q → Fin p) (l : Fin q) (hq : q ≤ n) :
      ‖iteratedFDeriv ℝ q (β x i) 0 fun e => Pi.single (J e) 1‖ ≤ A₀ q * ω x i (J l) := by
    have hq' : (q : WithTop ℕ∞) ≤ n := by exact_mod_cast hq
    set v : Fin q → Fin p → ℝ := fun e => Pi.single (J e) 1 with hv
    have hBω := mul_nonneg hB (hω0 x i (J l))
    have h1 := norm_iteratedFDeriv_affine_single_le 0 (a₁ x) J l hBω
      (by simpa only [a₁, coordinateCombination_single] using (hψ x i (J l)).1)
    have h3 := norm_iteratedFDeriv_affine_single_le 0 (a₃ x i) J l hBω (by
      simpa only [a₃, coordinateCombination_single, GaugeCovariance.norm_adjointAction] using (hψ x i (J l)).2)
    have h2 := hαp q J x i l hq
    have c1 : ContDiffAt ℝ q (fun τ => (0 : imaginaryQuaternions) + a₁ x τ) (0 : Fin p → ℝ) :=
      contDiffAt_const.add (a₁ x).contDiff.contDiffAt
    have c3 : ContDiffAt ℝ q (fun τ => (0 : imaginaryQuaternions) + a₃ x i τ) (0 : Fin p → ℝ) :=
      contDiffAt_const.add (a₃ x i).contDiff.contDiffAt
    have c2 : ContDiffAt ℝ q (fun τ => α τ x i) (0 : Fin p → ℝ) := (hαs x i).of_le hq'
    unfold β; rw [ iteratedFDeriv_prodMk_apply c1 (c2.prodMk c3) v, iteratedFDeriv_prodMk_apply c2 c3 v]
    have hω := hω0 x i (J l)
    have hA' : A q * ω x i (J l) ≤ A₀ q * ω x i (J l) := mul_le_mul_of_nonneg_right (by simp only [A₀]; linarith) hω
    have hB' : B * ω x i (J l) ≤ A₀ q * ω x i (J l) :=
      mul_le_mul_of_nonneg_right (by simp only [A₀]; linarith [hA q]) hω
    simpa only [Prod.norm_def] using! max_le (h1.trans hB') (max_le (h2.trans hA') (h3.trans hB'))
  let α' : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions := fun τ x i => Lg (β x i τ)
  have hfun (x i) : (fun τ => α' τ x i) = Lg ∘ β x i := rfl
  have hL (x i) : ContDiffAt ℝ n Lg (β x i 0) := by rw [hβ0]; exact hLg
  have hev : ∀ᶠ τ in 𝓝 (0 : Fin p → ℝ), ∀ x i, β x i τ ∈ U := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun i => ?_
    exact (hβs n le_rfl x i).continuousAt.eventually (hU.mem_nhds (by rw [hβ0]; exact hU0))
  have hgroup (τ) (x) (i) (hτ : β x i τ ∈ U) :
      expUnit (α' τ x i) = expUnit (a₁ x τ) * expUnit (α τ x i) * expUnit (-(a₃ x i τ)) := by
    simpa only [α', β, zero_add, BlockAverages.expUnit_line_neg] using hexp _ hτ
  refine ⟨α', fun x i => by simp [α', hβ0, hL0], fun x i => ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact (hL x i).comp 0 (hβs n le_rfl x i)
  · filter_upwards [hev] with τ hτ
    funext x i
    show gaugeExponential ψ τ x * (expUnit (α τ x i) * W x i) *
        (gaugeExponential ψ τ (x + unitStep j i))⁻¹ = expUnit (α' τ x i) * W x i
    rw [hgroup τ x i (hτ x i)]
    have h1 : gaugeExponential ψ τ x = expUnit (a₁ x τ) := by
      simp only [gaugeExponential, a₁, coordinateCombination_apply]
    have h2 : expUnit (-(a₃ x i τ)) = (W x i * gaugeExponential ψ τ (x + unitStep j i) * (W x i)⁻¹)⁻¹ := by
      rw [BlockAverages.expUnit_line_neg, gaugeExponential, ← GaugeCovariance.expUnit_adjointAction]
      simp only [a₃, coordinateCombination_apply, GaugeCovariance.adjointAction_sum, GaugeCovariance.adjointAction_smul]
    rw [h1, h2]; group
  · intro hn1 l x i; have hn0 : ((n : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hB : HasFDerivAt (β x i) ((a₁ x).prod ((fderiv ℝ (fun τ => α τ x i) 0).prod (a₃ x i))) 0 :=
      ((a₁ x).hasFDerivAt.const_add 0).prodMk
      (((hαs x i).differentiableAt hn0).hasFDerivAt.prodMk ((a₃ x i).hasFDerivAt.const_add 0))
    have hD := (((hL x i).differentiableAt hn0).hasFDerivAt.comp 0 hB).fderiv
    simp only [motionComponent, iteratedFDeriv_one_apply]
    rw [hfun, hD, ContinuousLinearMap.comp_apply, hβ0, hfd]
    simp only [ContinuousLinearMap.prod_apply, a₁, a₃, coordinateCombination_single]; abel
  · intro q e x i l hq; simp only [motionComponent]; rw [hfun]
    have h1 := norm_iteratedFDeriv_comp_single_le (g := Lg) (β := β x i) (x := 0) (n := n)
      (hL x i) (hβs n le_rfl x i) (ω x i) (hω0 x i) (hω1 x i) A₀ hA₀ (hpart x i) e l hq
    rwa [hβ0] at h1
end YangMills.Construction.GaugeAlongMotion

namespace YangMills.Construction.Estimates
open scoped Quaternion
open BlockAverages ColdStepAtMirrorFrames
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] in
theorem iteratedFDeriv_comp_continuousLinearMap {E₃ : Type*} [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] (Λ : E₁ →L[ℝ] E₂) {f : E₂ → E₃} {x : E₁} {n : ℕ} (hf : ContDiffAt ℝ n f (Λ x)) (v : Fin n → E₁) :
    iteratedFDeriv ℝ n (f ∘ Λ) x v = iteratedFDeriv ℝ n f (Λ x) fun l => Λ (v l) :=
  congrArg (fun T => T v) (IteratedDerivative.iteratedFDeriv_comp_linearAt Λ hf)
theorem iteratedFDeriv_proj_apply {ι E G : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ι → G} {k : ℕ} (hf : ContDiffAt ℝ k f 0) (v : Fin k → E)
    (i : ι) : iteratedFDeriv ℝ k f 0 v i = iteratedFDeriv ℝ k (fun x => f x i) 0 v := congrArg (fun T => T v)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => G) i).iteratedFDeriv_comp_left hf (i := k) le_rfl).symm
section
variable {F : BlockFrame} {j : ℕ} [∀ i, NeZero (F.period j i)]
def bondCurry (A : F.Site j × Fin 4 → imaginaryQuaternions) :
    F.Site j → Fin 4 → imaginaryQuaternions := fun x b => A (x, b)
def chartPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField j → E) (W : F.GaugeField j)
    (A : F.Site j × Fin 4 → imaginaryQuaternions) : E := G (leftTranslate (bondCurry A) W)
open scoped Topology in
theorem contDiffAt_chartPullback {p : WithTop ℕ∞} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : F.GaugeField j → E} {W : F.GaugeField j}
    (hG : ∀ (q : ℕ) (c : Fin q → F.Site j × Fin 4) (X : Fin q → imaginaryQuaternions), ContDiffAt ℝ p
    (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0) : ContDiffAt ℝ p (chartPullback G W) 0 := by
  obtain ⟨q, c, X, s, hs⟩ := BondMoves.LocalReparametrization.exists_coordinateSection
    (F.Site j × Fin 4) (ContinuousLinearMap.id ℝ imaginaryQuaternions)
  have he : chartPullback G W = (fun τ => G (leftTranslate (bondSpread c X τ) W)) ∘ s := funext fun A => by
    have h : bondSpread c X (s A) = bondCurry A := funext fun x => funext fun i => hs A (x, i)
    simp only [Function.comp, chartPullback, h]
  rw [he]
  exact ContDiffAt.comp 0 (by rw [map_zero]; exact hG q c X) (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := p)
    (E := F.Site j × Fin 4 → imaginaryQuaternions) (F := Fin q → ℝ) s).contDiffAt
open GaugeAlongMotion (coordinateCombination coordinateCombination_apply coordinateCombination_single) in
theorem mixedDerivAlong_eq_iteratedFDeriv {i : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : F.GaugeField j → E} {W : F.GaugeField j} (hG : ContDiffAt ℝ i (chartPullback G W) 0)
    (A : Fin i → F.Site j → Fin 4 → imaginaryQuaternions) :
    mixedDerivAlong G W A = iteratedFDeriv ℝ i (chartPullback G W) 0 fun l d => A l d.1 d.2 := by
  let A' : Fin i → F.Site j × Fin 4 → imaginaryQuaternions := fun l d => A l d.1 d.2
  have hfun : (fun τ : Fin i → ℝ => G (leftTranslate (fun x b => ∑ l, τ l • A l x b) W)) =
      chartPullback G W ∘ coordinateCombination A' := funext fun τ => by
    have hcur : bondCurry (coordinateCombination A' τ) = fun x b => ∑ l, τ l • A l x b := funext fun x => funext fun b => by
      simp [bondCurry, coordinateCombination_apply, A', Finset.sum_apply]
    simp only [chartPullback, Function.comp, hcur]
  rw [mixedDerivAlong, hfun, FlowDerivative.iteratedFDeriv_comp_clm_zero _ _ i hG]
  simp only [coordinateCombination_single, A']
theorem bondDeriv_eq_iteratedFDeriv {i : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : F.GaugeField j → E} {W : F.GaugeField j} (hG : ContDiffAt ℝ i (chartPullback G W) 0)
    (b : Fin i → F.Site j × Fin 4) (u : Fin i → imaginaryQuaternions) :
    bondDeriv G W b u = iteratedFDeriv ℝ i (chartPullback G W) 0 fun l => Pi.single (b l) (u l) := by
  let D (l : Fin i) (x : F.Site j) (y : Fin 4) :=
    (Pi.single (b l) (u l) : F.Site j × Fin 4 → imaginaryQuaternions) (x, y)
  have hspread (τ : Fin i → ℝ) : bondSpread b u τ = fun x y => ∑ l, τ l • D l x y := by
    funext x y; simp only [ColdStepAtMirrorFrames.bondSpread, D, Pi.single_apply, smul_ite, smul_zero, eq_comm]
  have hs : bondDeriv G W b u = mixedDerivAlong G W D := by simp only [bondDeriv, mixedDerivAlong, hspread]
  exact hs.trans (mixedDerivAlong_eq_iteratedFDeriv hG D)
end
theorem faaDiBrunoAlongMotion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
  ∀ (F : BlockFrame) (j p : ℕ) (G : F.GaugeField j → E) (W : F.GaugeField j)
    (α : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions), (∀ i, F.period j i ≠ 0) →
    (∀ (q : ℕ) (c : Fin q → F.Site j × Fin 4) (X : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ p (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0) →
    (∀ x b, ContDiffAt ℝ p (fun τ => α τ x b) 0) → (∀ x b, α 0 x b = 0) →
    ContDiffAt ℝ p (fun τ => G (leftTranslate (α τ) W)) 0 ∧
      iteratedFDeriv ℝ p (fun τ => G (leftTranslate (α τ) W)) 0 (fun l => Pi.single l 1) =
        ∑ c : OrderedFinpartition p, mixedDerivAlong G W fun m => motionComponent α (c.emb m) := by
  intro F j p G W α hper hG hα h0; have : ∀ i, NeZero (F.period j i) := fun i => ⟨hper i⟩
  have hc := contDiffAt_chartPullback hG
  let β : (Fin p → ℝ) → F.Site j × Fin 4 → imaginaryQuaternions := fun τ d => α τ d.1 d.2
  have hβ : ContDiffAt ℝ p β 0 := contDiffAt_pi.2 fun d => hα d.1 d.2
  have hβ0 : β 0 = 0 := funext fun d => h0 d.1 d.2
  have hfun : (fun τ => G (leftTranslate (α τ) W)) = chartPullback G W ∘ β := rfl
  refine ⟨hfun.symm ▸ ContDiffAt.comp (0 : Fin p → ℝ) (hβ0 ▸ hc) hβ, ?_⟩
  · rw [hfun, Calculus.iteratedFDeriv_comp_eq_sum (hβ0 ▸ hc) hβ, hβ0]; refine Finset.sum_congr rfl fun c _ => ?_
    have hl : ContDiffAt ℝ c.length (chartPullback G W) 0 := hc.of_le (by exact_mod_cast c.length_le)
    rw [mixedDerivAlong_eq_iteratedFDeriv hl]; congr 1; funext m d
    have hm : ContDiffAt ℝ (c.partSize m) β 0 := hβ.of_le (by exact_mod_cast c.partSize_le m)
    exact iteratedFDeriv_proj_apply hm (fun l => Pi.single (c.emb m l) 1) d
theorem mixedDerivBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
  ∀ (F : BlockFrame) (j i : ℕ) (G : F.GaugeField j → E) (W : F.GaugeField j)
    (A : Fin i → F.Site j → Fin 4 → imaginaryQuaternions)
    (T : Finset (F.Site j × Fin 4)) (B : (Fin i → F.Site j × Fin 4) → ℝ), (∀ l, F.period j l ≠ 0) → (∀ b, b ∈ T) →
    (∀ (q : ℕ) (c : Fin q → F.Site j × Fin 4) (X : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ i (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0) →
    (∀ (b : Fin i → F.Site j × Fin 4) (X : Fin i → imaginaryQuaternions), AreUnitVectors X →
      ‖bondDeriv G W b X‖ ≤ B b) →
    ‖mixedDerivAlong G W A‖ ≤ ∑ b ∈ Fintype.piFinset fun _ : Fin i => T, B b * ∏ l, ‖A l (b l).1 (b l).2‖ := by
  intro F j i G W A T B hper hT hG hB; have : ∀ l, NeZero (F.period j l) := fun l => ⟨hper l⟩
  have hc := contDiffAt_chartPullback hG
  rw [mixedDerivAlong_eq_iteratedFDeriv hc, Finset.eq_univ_iff_forall.2 hT, Fintype.piFinset_univ]
  refine norm_le_sum_of_unit_singles _ B (fun b u hu => ?_) (fun l d => A l d.1 d.2)
  rw [← bondDeriv_eq_iteratedFDeriv hc]; exact hB b u hu
theorem smoothAlongMotion_holds : SmoothAlongMotion := fun F j N P _ _ G W α hper hG hα h0 => by
  have : ∀ i, NeZero (F.period j i) := fun i => ⟨hper i⟩
  let β : P → F.Site j × Fin 4 → imaginaryQuaternions := fun τ d => α τ d.1 d.2
  have hβ : ContDiffAt ℝ N β 0 := contDiffAt_pi.2 fun d => hα d.1 d.2
  have hβ0 : β 0 = 0 := funext fun d => h0 d.1 d.2
  exact ContDiffAt.comp (0 : P) (g := chartPullback G W) (f := β) (hβ0 ▸ (contDiffAt_chartPullback (p := N) hG)) hβ
end YangMills.Construction.Estimates
end
namespace YangMills.Construction.Calculus
def IteratedFDerivParamDiff : Prop := ∀ (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (j : ℕ) (G : P × Q → ℝ) (η : Q) (v : Fin j → P), ContDiffAt ℝ
    ((j + 1 : ℕ) : WithTop ℕ∞) G (0, η) → ContDiffAt ℝ 1 (fun ζ => iteratedFDeriv ℝ j (fun s => G (s, ζ)) 0 v) η ∧
    ∀ e : Q, fderiv ℝ (fun ζ => iteratedFDeriv ℝ j (fun s => G (s, ζ)) 0 v) η e =
    iteratedFDeriv ℝ j (fun s => fderiv ℝ (fun ζ => G (s, ζ)) η e) 0 v

open scoped Classical
noncomputable def compositeCoordBound (k n : ℕ) (D : ℝ) : ℝ :=
  (Fintype.card (OrderedFinpartition k) : ℝ) * ((n : ℝ) + 1) ^ k * (D + 1) ^ k
theorem pow_le_enlarged {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) {p k : ℕ} (hp : p ≤ k) : x ^ p ≤ (y + 1) ^ k :=
  (pow_le_pow_left₀ hx (h.trans (le_add_of_nonneg_right zero_le_one)) p).trans (pow_le_pow_right₀ (by linarith) hp)
theorem norm_iteratedFDeriv_comp_apply_le (j : ℕ) {A B W : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (G : B → W) (T : A → B) (x : A) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hT : AnalyticAt ℝ T x) (hG : AnalyticAt ℝ G (T x))
    (bG : ∀ p, p ≤ j → ‖iteratedFDeriv ℝ p G (T x)‖ ≤ C)
    (bT : ∀ s, 1 ≤ s → s ≤ j → ‖iteratedFDeriv ℝ s T x‖ ≤ D) (v : Fin j → A) (hv : ∀ l, ‖v l‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (G ∘ T) x v‖ ≤ (Fintype.card (OrderedFinpartition j) : ℝ) * C * (D + 1) ^ j := by
  rw [iteratedFDeriv_comp_eq_sum (n := j) hG.contDiffAt hT.contDiffAt v]; refine (norm_sum_le _ _).trans ?_
  have term (c : OrderedFinpartition j) : ‖iteratedFDeriv ℝ c.length G (T x) fun i =>
    iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i)‖ ≤ C * (D + 1) ^ j := by
    have h1 (i : Fin c.length) : ‖iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i)‖ ≤ D := by
      simpa only [Finset.prod_const_one, mul_one] using ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
          (m := v ∘ c.emb i) (b := fun _ => 1) (bT _ (c.partSize_pos i) (c.partSize_le i)) (fun s => hv _)
    refine (ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (b := fun _ => D) (bG _ c.length_le) h1).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_enlarged hD le_rfl c.length_le) hC
  simpa [mul_assoc, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ _ (fun c _ => term c)

open IteratedDerivative

theorem iteratedFDerivParamDiff_holds : IteratedFDerivParamDiff := by
  intro P Q _ _ _ _ j G η v hG; let f : Q × P → ℝ := fun z => G (z.2, z.1)
  have hf : ContDiffAt ℝ (j + 1 : ℕ) f (η, 0) := hG.comp (η, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  refine ⟨contDiffAt_iteratedFDeriv_snd_slice derivAlongRulesHold_proof f η 0 v (by simpa [Nat.add_comm] using hf),
    fun e => fderiv_iteratedFDeriv_snd_slice_comm derivAlongRulesHold_proof f η 0 e v hf⟩
end YangMills.Construction.Calculus

namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames
open scoped Classical
variable {F : BlockFrame} {j k : ℕ} [∀ i, NeZero (F.period j i)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : F.GaugeField j → E} {W : F.GaugeField j}

/-- Expand the multilinear derivative on the support of each direction separately. -/
theorem mixedDerivAlong_sum (hc : ContDiffAt ℝ k (chartPullback G W) 0) (J : Fin k → Finset (F.Site j × Fin 4))
    (A : Fin k → F.Site j → Fin 4 → imaginaryQuaternions) (hz : ∀ l b, b ∉ J l → A l b.1 b.2 = 0) :
    mixedDerivAlong G W A = ∑ b ∈ Fintype.piFinset J, bondDeriv G W b (fun l => A l (b l).1 (b l).2) := by
  have h (l : Fin k) : (fun b : F.Site j × Fin 4 => A l b.1 b.2) =
      ∑ d ∈ J l, Pi.single d (A l d.1 d.2) := funext fun b => by
    by_cases hb : b ∈ J l
    · simp [Finset.sum_apply, Pi.single_apply, hb]
    · simp [Finset.sum_apply, Pi.single_apply, hb, hz l b hb]
  rw [mixedDerivAlong_eq_iteratedFDeriv hc, funext h, ContinuousMultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun b _ => (bondDeriv_eq_iteratedFDeriv hc b _).symm

/-- In one Faà di Bruno term the bond chosen for a part must support every slot in that part. -/
theorem norm_mixedDerivAlong_le (o : OrderedFinpartition k) (hc : ContDiffAt ℝ o.length (chartPullback G W) 0)
    (J : Fin k → Finset (F.Site j × Fin 4)) (A : Fin o.length → F.Site j → Fin 4 → imaginaryQuaternions)
    {M : ℕ} {D N : ℝ} (hD : 0 ≤ D) (hN : 0 ≤ N) (hM : ∀ l, (J l).card ≤ M)
    (hA : ∀ i (b : F.Site j × Fin 4), ‖A i b.1 b.2‖ ≤ D) (hz : ∀ i b l, b ∉ J (o.emb i l) → A i b.1 b.2 = 0)
    (hb : ∀ (b : Fin o.length → F.Site j × Fin 4) (u : Fin o.length → imaginaryQuaternions),
      AreUnitVectors u → (∀ l, ∃ i, b i ∈ J l) → ‖bondDeriv G W b u‖ ≤ N) :
    ‖mixedDerivAlong G W A‖ ≤ (M : ℝ) ^ o.length * (D ^ o.length * N) := by
  let S (i : Fin o.length) := (J (o.emb i ⟨0, o.partSize_pos i⟩)).filter fun b => ∀ l, b ∈ J (o.emb i l)
  have hS (i b) (h : b ∉ S i) : A i b.1 b.2 = 0 := by
    by_contra hn; have he (l) : b ∈ J (o.emb i l) := Classical.byContradiction fun h' => hn (hz i b l h')
    exact h (Finset.mem_filter.mpr ⟨he _, he⟩)
  rw [mixedDerivAlong_sum hc S A hS]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (D ^ o.length * N) ?_).trans ?_)
  · intro b h
    have cover (l) : ∃ i, b i ∈ J l := by
      obtain ⟨i, a, rfl⟩ := o.cover l; exact ⟨i, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h i)).2 a⟩
    have hu := hb b; simp only [bondDeriv_eq_iteratedFDeriv hc] at hu ⊢
    refine (UnitSphereBounds.norm_le_prod_of_unit_slots
      (g := fun u : Fin o.length → imaginaryQuaternions =>
        iteratedFDeriv ℝ o.length (chartPullback G W) 0 fun i => Pi.single (b i) (u i))
      (UnitSphereBounds.exists_unit_smul_of_unit _ (BondMoves.norm_imaginaryBasis 0))
      (fun r u => by simp only [Pi.single_smul, ContinuousMultilinearMap.map_smul_univ])
      (fun u hu' => hu u hu' cover) (fun i => A i (b i).1 (b i).2)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hN
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hA i (b i))
  · rw [nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard (i) : ((S i).card : ℝ) ≤ M := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (hM (o.emb i ⟨0, o.partSize_pos i⟩))
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard i)
end YangMills.Construction.Estimates
