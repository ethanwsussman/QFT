import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelow
import YangMills.Polymers.Bounds.TwoLevelsOnOneTorus
import YangMills.Polymers.Contours.TopFieldOffTheHull
section
namespace YangMills.Construction.RunningCouplingSlope.TorusComparison
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps FrameTorusAction
variable {F : BlockFrame} {m j : ℕ}
theorem toTorusSite_injective (hp : ∀ i, F.period j i = m) : Function.Injective
    (toTorusSite m : F.Site j → TorusSite m) := Function.LeftInverse.injective (siteOfTorusSite_toTorusSite hp)
theorem bondDeriv_eq_mixedDeriv (hp : ∀ i, F.period j i = m) {G : F.GaugeField j → ℝ}
    {G' : TorusField m → ℝ} (hG : ∀ W, G W = G' (restrictToTorus m W)) {k : ℕ} (W : F.GaugeField j)
    (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) :
    bondDeriv G W c X = mixedDeriv G' (restrictToTorus m W) (fun l => torusBondOfBond m (c l)) X := by
  simp only [bondDeriv, mixedDeriv, hG, restrictToTorus_leftTranslate hp]
theorem toTorusSite_zero (hp : ∀ i, F.period j i = m) : toTorusSite m (0 : F.Site j) = 0 :=
  map_zero (AddMonoidHom.mk' (toTorusSite m) (toTorusSite_add hp))
theorem torusBondOfBond_bondsAt (hp : ∀ i, F.period j i = m) {k : ℕ} (z : F.Site j) (h : Fin k → (Fin 4 → ℤ) × Fin 4) :
    (fun l => torusBondOfBond m (bondsAt z h l)) = fun l => bondFrom (toTorusSite m z) (h l) := by
  simp only [torusBondOfBond, bondsAt, bondFrom, toTorusSite_add hp, toTorusSite_siteOfCoords hp]
theorem restrictToTorus_gaugeTransform (hp : ∀ i, F.period j i = m) (γ : F.Site j → UnitQuaternion)
    (W : F.GaugeField j) : restrictToTorus m (BlockAverages.gaugeTransform γ W) =
      TorusFields.gaugeTransform (fun x => γ (siteOfTorusSite j x)) (restrictToTorus m W) :=
  funext fun x => funext fun i => by
    show γ (siteOfTorusSite j x) * W (siteOfTorusSite j x) i *
        (γ (siteOfTorusSite j x + BlockAverages.unitStep j i))⁻¹ =
      γ (siteOfTorusSite j x) * W (siteOfTorusSite j x) i * (γ (siteOfTorusSite j (x + TorusFields.unitStep m i)))⁻¹
    rw [siteOfTorusSite_add hp, siteOfTorusSite_unitStep hp]
theorem restrictToTorus_translateField (hp : ∀ i, F.period j i = m) (h : F.Site j) (W : F.GaugeField j) :
    restrictToTorus m (translateField h W) =
      TorusFields.translate (-toTorusSite m h) (restrictToTorus m W) := funext fun x => funext fun i => by
  show W (siteOfTorusSite j x - h) i = W (siteOfTorusSite j (x + -toTorusSite m h)) i
  rw [← sub_eq_add_neg, siteOfTorusSite_sub hp, siteOfTorusSite_toTorusSite hp]
theorem siteSupDist_eq_supDist (hp : ∀ i, F.period j i = m) (y z : F.Site j) :
    siteSupDist y z = supDist (toTorusSite m y) (toTorusSite m z) := by
  refine congrArg (fun g : Fin 4 → ℕ => Finset.univ.sup g) (funext fun i => ?_)
  have hs : toTorusSite m (y - z) = toTorusSite m y - toTorusSite m z :=
    map_sub (AddMonoidHom.mk' (toTorusSite m) (toTorusSite_add hp)) y z
  have h := congrFun hs i; simp only [Pi.sub_apply] at h
  rw [← h]; exact (congrArg Int.natAbs (TopLevelSites.valMinAbs_intCast_cast (hp i) ((y - z) i))).symm
theorem bondSpan_eq (hp : ∀ i, F.period j i = m) {k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4) :
    bondSpan y c = supportDiam (toTorusSite m y) fun l => torusBondOfBond m (c l) := by
  simp only [bondSpan, supportDiam, siteSupDist_eq_supDist hp, torusBondOfBond]
end YangMills.Construction.RunningCouplingSlope.TorusComparison

namespace YangMills.Construction.FrameTorus
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps FamilyNorms Filter
theorem period_eq_of_isCubicTorusAbove {L t n₀ : ℕ} {F : BlockFrame} (h : IsCubicTorusAbove L t n₀ F) :
    (∀ i, F.period F.depth i = F.period F.depth 0) ∧ n₀ ≤ F.period F.depth 0 := by
  obtain ⟨hL, _, n, hs, hn⟩ := h
  have hper (i) : F.period F.depth i = n * L := by simp [BlockFrame.period, BlockFrame.top, hs, hL]
  exact ⟨fun i => by rw [hper, hper], by rw [hper]; exact hn⟩
end YangMills.Construction.FrameTorus
end
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps Filter
open FrameTorusAction RunningCouplingSlope.TorusComparison
theorem normBoundedLocalFamily_of_density (ℓ : TorusLumps.StepParameters) (t : ℕ) (ε ε₃ : ℝ) (f : LocalDensity)
    (hF : ℓ.Admissible) (hn₁ : ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ)) (hR : FamilyNorms.IsNormBoundedFamily ℓ ε ε₃ f) :
    FamilyNorms.IsNormBoundedLocalFamily ℓ.side t ℓ.n₀ ℓ.threshold ℓ.weightRate ε ε₃ (localFamilyOfDensity f) := by
  have hw (s : ℕ) : torusDecayFactor ℓ.side ℓ.weightRate s = ℓ.weight s := by
    unfold torusDecayFactor StepParameters.weight; rw [hn₁]
  have hpos {F : BlockFrame} (h : IsCubicTorusAbove ℓ.side t ℓ.n₀ F) : NeZero (F.period F.depth 0) := by
    have := (FrameTorus.period_eq_of_isCubicTorusAbove h).2
    have := hF.n₀_ge; exact ⟨by omega⟩
  refine ⟨?_, @fun F hFr y W γ hW => ?_, @fun F hFr y h W hW => ?_, ?_, ?_⟩
  · intro F hFr y W hW k c X; obtain ⟨hp, hm⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    haveI := hpos hFr
    have h := hR.admissible.smooth _ hm (toTorusSite _ y) _ (isCold_restrictToTorus hp hW) k
      (fun l => torusBondOfBond _ (c l)) X
    simpa only [localFamilyOfDensity, restrictToTorus_leftTranslate hp] using h
  · obtain ⟨hp, hm⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    haveI := hpos hFr
    show f _ (toTorusSite _ y) (restrictToTorus _ (BlockAverages.gaugeTransform γ W)) =
      f _ (toTorusSite _ y) (restrictToTorus _ W)
    rw [restrictToTorus_gaugeTransform hp]; exact hR.admissible.gauge _ hm _ _ _ (isCold_restrictToTorus hp hW)
  · obtain ⟨hp, hm⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    haveI := hpos hFr
    show f _ (toTorusSite _ (y + h)) (restrictToTorus _ (translateField h W)) =
      f _ (toTorusSite _ y) (restrictToTorus _ W)
    rw [restrictToTorus_translateField hp, hR.admissible.translation _ hm _ _ _ (isCold_restrictToTorus hp hW),
      toTorusSite_add hp, add_neg_cancel_right]
  · intro F hFr y W k c X hW h1 h3 hX; obtain ⟨hp, hm⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    haveI := hpos hFr
    rw [bondDeriv_eq_mixedDeriv hp (G := localFamilyOfDensity f F y) (G' := f _ (toTorusSite _ y))
      (fun _ => rfl), bondSpan_eq hp, hw]
    exact hR.decay _ hm _ _ (isCold_restrictToTorus hp hW) k _ X h1 h3 hX
  · intro F F' hFr hFr' y y' W W' r k h X hW hW' hA hk hbox hX
    obtain ⟨hp, hm⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    obtain ⟨hp', hm'⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr'
    haveI := hpos hFr; haveI := hpos hFr'
    rw [bondDeriv_eq_mixedDeriv hp (G := subtractTrivial (localFamilyOfDensity f) F y)
      (G' := centeredFamily f _ (toTorusSite _ y)) (fun _ => rfl),
      bondDeriv_eq_mixedDeriv hp' (G := subtractTrivial (localFamilyOfDensity f) F' y')
        (G' := centeredFamily f _ (toTorusSite _ y')) (fun _ => rfl), hw]
    rw [torusBondOfBond_bondsAt hp, torusBondOfBond_bondsAt hp']
    have hagree : FieldsAgreeNear (restrictToTorus (F.period F.depth 0) W)
        (restrictToTorus (F'.period F'.depth 0) W') (toTorusSite _ y) (toTorusSite _ y') r := fun b hbb => by
      have offset {E : BlockFrame} (hq : ∀ i, E.period E.depth i = E.period E.depth 0) (z : E.Site E.depth) :
          (bondFrom (toTorusSite (E.period E.depth 0) z) b).1 =
            toTorusSite (E.period E.depth 0) (z + siteOfCoords E.depth b.1) := by
        simp only [bondFrom, toTorusSite_add hq, toTorusSite_siteOfCoords hq]
      rw [offset hp, offset hp', restrictToTorus_toTorusSite hp, restrictToTorus_toTorusSite hp']
      exact hA.2.2 b hbb
    exact hR.comparison _ _ hm hm' _ _ _ _ r (hA.1 0) (hA.2.1 0) (isCold_restrictToTorus hp hW)
      (isCold_restrictToTorus hp' hW') hagree k h X hk hbox hX
theorem regularFamily_of_limitForm (hL : LimitFormVanishesOnLinearPotentials) {ℓ : TorusLumps.StepParameters}
    (t : ℕ) {ε ε₃ : ℝ} {f : LocalDensity} (hF : ℓ.Admissible) (hn₁ : ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ))
    (hR : FamilyNorms.IsNormBoundedFamily ℓ ε ε₃ f) (hzero : VanishingCurvature f) :
    IsRegularFamily ℓ.side t ℓ.n₀ ℓ.threshold ℓ.weightRate ε ε₃ (localFamilyOfDensity f) := by
  have hf := normBoundedLocalFamily_of_density ℓ t ε ε₃ f hF hn₁ hR
  refine ⟨hf.smooth, hf.gauge_invariant, hf.translation_invariant, hf.decay, hf.locality, ?_⟩
  · obtain ⟨q, hq, hq2⟩ := hL ℓ ε ε₃ f hF hR hzero; refine ⟨q, fun b b' X X' => ?_, hq2⟩
    have hL1 : 0 < ℓ.side := lt_of_lt_of_le (by positivity) hF.L_ge
    have hm : Tendsto (fun n => (cubicTorusFrame ℓ.side t n).period
        (cubicTorusFrame ℓ.side t n).depth 0) atTop atTop := by
      have hc (n) : (cubicTorusFrame ℓ.side t n).period (cubicTorusFrame ℓ.side t n).depth 0 = n * ℓ.side := by
        simp [BlockFrame.period, BlockFrame.top, cubicTorusFrame]
      simp only [hc]; exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL1) tendsto_id
    refine ((hq b b' X X').comp hm).congr' ?_; filter_upwards [eventually_ge_atTop ℓ.n₀] with n hn
    have hFr : IsCubicTorusAbove ℓ.side t ℓ.n₀ (cubicTorusFrame ℓ.side t n) :=
      ⟨rfl, rfl, n, fun _ => rfl, hn.trans (Nat.le_mul_of_pos_right n hL1)⟩
    obtain ⟨hp, hm'⟩ := FrameTorus.period_eq_of_isCubicTorusAbove hFr
    haveI : NeZero ((cubicTorusFrame ℓ.side t n).period (cubicTorusFrame ℓ.side t n).depth 0) :=
      ⟨by have := hF.n₀_ge; omega⟩
    unfold hessianAtTrivial
    rw [bondDeriv_eq_mixedDeriv hp (G := localFamilyOfDensity f (cubicTorusFrame ℓ.side t n) 0)
      (G' := f _ (toTorusSite _ 0)) (fun _ => rfl), toTorusSite_zero hp]
    rw [torusBondOfBond_bondsAt hp, toTorusSite_zero hp]
    have hb {m : ℕ} : (fun l => bondFrom (0 : TorusSite m) (![b, b'] l)) =
        ![bondFrom 0 b, bondFrom 0 b'] := funext fun l => by fin_cases l <;> rfl
    rw [hb]; rfl
theorem coldExpansionRegular_of_limitForm (hL : LimitFormVanishesOnLinearPotentials) :
    ColdExpansionRegular := fun ℓ t _ _ _ hF hn₁ hR =>
  regularFamily_of_limitForm hL t hF hn₁ (FamilyNorms.IsNormBoundedFamily.ofColdExpansion hR)
    (fun A A' hA hA' => (hR.no_curvature_term A A' hA hA').tsum_eq)
end YangMills.Construction.ColdStepAtMirrorFrames
