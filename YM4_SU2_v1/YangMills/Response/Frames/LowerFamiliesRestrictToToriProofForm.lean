import YangMills.Response.Coupling.DensityOfTheStepOnTwoToriAtParametersProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages TorusFields TorusLumps Filter
open YangMills.Construction.FrameTorusAction YangMills.Construction.RunningCouplingSlope.TorusComparison
attribute [local irreducible] torusDecayFactor StepParameters.weight in
theorem localFamilyOnTori_holds : LocalFamilyOnTori := fun ℓ t δ E E₃ f hfits hn₁ hδ hE hE₃ hrow => by
  have hLpos : 0 < ℓ.side := hfits.L_odd.pos
  have hper : ∀ n : ℕ, ℓ.side ∣ n → ∀ i,
      (torusFrame ℓ.side t (n / ℓ.side)).period (torusFrame ℓ.side t (n / ℓ.side)).depth i = n := fun n hn i => by
    rw [BlockFrame.depth_period_eq_extent_mul_side]; exact Nat.div_mul_cancel hn
  have hlow : ∀ n : ℕ, ℓ.n₀ ≤ n → ℓ.side ∣ n →
      IsCubicTorusAbove ℓ.side t ℓ.n₀ (torusFrame ℓ.side t (n / ℓ.side)) := fun n hn hd => by
    exact ⟨rfl, rfl, n / ℓ.side, fun _ => rfl, by rw [Nat.div_mul_cancel hd]; exact hn⟩
  have hG : ∀ (n : ℕ) (y : TorusSite n) (V : TorusField n), readOnMultiples ℓ.side t f n y V =
    f (torusFrame ℓ.side t (n / ℓ.side)) (siteOfTorusSite _ y)
    (readAtLevel (torusFrame ℓ.side t (n / ℓ.side)) (torusFrame ℓ.side t (n / ℓ.side)).depth V) := fun _ _ _ => rfl
  have hweight (v : ℕ) : torusDecayFactor ℓ.side δ (v : ℝ) = ℓ.weight v := by
    unfold torusDecayFactor StepParameters.weight; rw [hn₁, hδ]
  have hhat : ∀ (n : ℕ) (y : TorusSite n) (V : TorusField n), centered (readOnMultiples ℓ.side t f) n y V =
    subtractTrivial f (torusFrame ℓ.side t (n / ℓ.side)) (siteOfTorusSite _ y)
    (readAtLevel (torusFrame ℓ.side t (n / ℓ.side)) (torusFrame ℓ.side t (n / ℓ.side)).depth V) := fun _ _ _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, @fun m b b' X X' hm => ?_, @fun n y W hn => ?_⟩
  · intro n _ hn hd y V hV k c X
    have h := hrow.smooth _ (hlow n hn hd) (siteOfTorusSite _ y) _ (isSmallCurvature_readAtLevel (hper n hd) hV) k
      (fun l => bondOfTorusBond _ (c l)) X
    simpa only [hG, readAtLevel_perturb (hper n hd)] using h
  · intro n _ hn hd y γ V hV; rw [hG, hG, SettingFits.readAtLevel_gaugeTransform (hper n hd)]
    exact hrow.gauge_invariant _ (hlow n hn hd) _ _ _ (isSmallCurvature_readAtLevel (hper n hd) hV)
  · intro n _ hn hd y V hV k c X h1 h3 hX; rw [mixedDeriv_eq_bondDeriv (hper n hd) (hG n y)]
    have h := hrow.decay _ (hlow n hn hd) (siteOfTorusSite _ y)
      (readAtLevel (torusFrame ℓ.side t (n / ℓ.side)) (torusFrame ℓ.side t (n / ℓ.side)).depth V) k
      (fun l => bondOfTorusBond _ (c l)) X (isSmallCurvature_readAtLevel (hper n hd) hV) h1 h3 hX
    rw [bondSpan_eq (hper n hd), hweight] at h
    simp only [toTorusSite_siteOfTorusSite (hper n hd), torusBondOfBond_bondOfTorusBond (hper n hd)] at h
    refine h.trans ?_
    have hw : 0 < ℓ.weight (supportDiam y c) := by unfold StepParameters.weight; positivity
    apply div_le_div_of_nonneg_right _ hw.le; split_ifs
    · exact le_rfl
    · exact hE₃
  · intro n n' _ _ hn hn' hd hd' y y' V V' m h1 h2 hV hV' hA k h X hk hbox hX
    rw [mixedDeriv_eq_bondDeriv (hper n hd) (hhat n y), mixedDeriv_eq_bondDeriv (hper n' hd') (hhat n' y')]
    rw [bondOfTorusBond_bondFrom (hper n hd), bondOfTorusBond_bondFrom (hper n' hd')]
    have hagree : AgreeOnBox (readAtLevel (torusFrame ℓ.side t (n / ℓ.side))
      (torusFrame ℓ.side t (n / ℓ.side)).depth V) (readAtLevel (torusFrame ℓ.side t (n' / ℓ.side))
      (torusFrame ℓ.side t (n' / ℓ.side)).depth V') (siteOfTorusSite _ y) (siteOfTorusSite _ y') m := by
      refine ⟨fun i => by rw [hper n hd]; exact h1, fun i => by rw [hper n' hd']; exact h2, fun b hbb => ?_⟩
      show V (toTorusSite n _) b.2 = V' (toTorusSite n' _) b.2
      rw [toTorusSite_offset (hper n hd) y b, toTorusSite_offset (hper n' hd') y' b]; exact hA b hbb
    have hl := hrow.locality _ _ (hlow n hn hd) (hlow n' hn' hd') _ _ _ _ m k h X
      (isSmallCurvature_readAtLevel (hper n hd) hV) (isSmallCurvature_readAtLevel (hper n' hd') hV') hagree hk hbox hX
    rw [hweight] at hl; refine hl.trans ?_
    suffices hw : 0 < ℓ.weight m from div_le_div_of_nonneg_right hE₃ hw.le
    · unfold StepParameters.weight; positivity
  · have hd : ℓ.side ∣ ℓ.side * m := Dvd.intro m rfl; unfold flatSecondDeriv
    rw [mixedDeriv_eq_bondDeriv (hper _ hd) (hG _ 0), bondPair_zero (hper _ hd), siteOfTorusSite_zero (hper _ hd)]
    rw [Nat.mul_div_cancel_left m hLpos] <;> rfl
  · have hM := (torusFrame ℓ.side t n).depth_period_eq_extent_mul_side
    rw [hhat, Nat.mul_div_cancel n hLpos, siteOfTorusSite_toTorusSite hM, readAtLevel_restrictToTorus hM]

theorem topFamilyOnTori_holds : TopFamilyOnTori := fun L t n₀ s g hn₀ => by
  have hT : ∀ n : ℕ, n₀ ≤ n → IsCubicTopTorus L t n₀ (torusFrame L t n) := fun n hn => ⟨rfl, rfl, n, fun _ => rfl, hn⟩
  have hp : ∀ n, ∀ i, (torusFrame L t n).period (torusFrame L t n).top i = n := SecondOrderAtConstantCurvature.torusFrame_period_top L t
  have hG : ∀ (n : ℕ) (y : TorusSite n) (V : TorusField n), densityOfTopFamily L t g n y V = g (torusFrame L t n)
    (siteOfTorusSite _ y) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) := fun _ _ _ => rfl
  refine ⟨fun hD => ?_, ?_, ?_, @fun n _ b b' X X' => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n _ hn y V hV k c X
      have h := hD.smooth _ (hT n hn) (siteOfTorusSite _ y) _ (isSmallCurvature_readAtLevel (hp n) hV) k
        (fun l => bondOfTorusBond _ (c l)) X
      simpa only [hG, readAtLevel_perturb (hp n)] using h
    · intro n _ hn y γ V hV; rw [hG, hG, SettingFits.readAtLevel_gaugeTransform (hp n)]
      exact hD.gauge_invariant _ (hT n hn) _ _ _ (isSmallCurvature_readAtLevel (hp n) hV)
    · intro n _ hn y u V hV; rw [hG, hG, readAtLevel_translate (hp n)]
      have h := hD.translation_invariant _ (hT n hn) (siteOfTorusSite _ (y + u)) (-siteOfTorusSite _ u)
        (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) (isSmallCurvature_readAtLevel (hp n) hV)
      simpa only [siteOfTorusSite_add (hp n), add_neg_cancel_right] using h
  · intro e hD n _ hn y V hV k c X h1 h3 hX; rw [mixedDeriv_eq_bondDeriv (hp n) (hG n y)]
    have h := hD _ (hT n hn) (siteOfTorusSite _ y) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) k
      (fun l => bondOfTorusBond _ (c l)) X (isSmallCurvature_readAtLevel (hp n) hV) h1 h3 hX
    rw [bondSpan_eq (hp n)] at h
    simpa only [toTorusSite_siteOfTorusSite (hp n), torusBondOfBond_bondOfTorusBond (hp n)] using h
  · intro e hC n n' _ _ hn hn' y y' V V' m h1 h2 hV hV' hA k h X hk hbox hX
    rw [mixedDeriv_eq_bondDeriv (hp n) (hG n y), mixedDeriv_eq_bondDeriv (hp n') (hG n' y')]
    have hnpos : 0 < n := by omega
    have hnpos' : 0 < n' := by omega
    rw [bondOfTorusBond_bondFrom (hp n), bondOfTorusBond_bondFrom (hp n')]
    have hagree : AgreeOnBall (finiteCells (torusFrame L t n))
      (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) (finiteCells (torusFrame L t n')) (readAtLevel
      (torusFrame L t n') (torusFrame L t n').top V') (siteOfTorusSite _ y) (siteOfTorusSite _ y') m := by
      refine ⟨fun _ => Or.inr h1, fun _ => Or.inr h2, fun z _ => ?_, fun b hbb => ?_⟩
      · exact iff_of_true (mem_finiteCells _ (fun _ => hnpos) _) (mem_finiteCells _ (fun _ => hnpos') _)
      · show V (toTorusSite n _) b.2 = V' (toTorusSite n' _) b.2
        rw [toTorusSite_offset (hp n) y b, toTorusSite_offset (hp n') y' b]; exact hA b hbb
    exact hC _ _ (hT n hn) (hT n' hn') _ _ _ _ m k h X (isSmallCurvature_readAtLevel (hp n) hV)
      (isSmallCurvature_readAtLevel (hp n') hV') hagree hk hbox hX
  · rw [mixedDeriv_eq_bondDeriv (hp n) (G := g (torusFrame L t n) (siteOfTorusSite _ 0)) (hG n 0)]
    rw [bondPair_zero (hp n), siteOfTorusSite_zero (hp n)]; rfl
end YangMills.Construction.ColdStepAtMirrorFrames
