import YangMills.Flow.FreeEnergy.ProductsUpOneStepProof
import YangMills.Expansion.Observables.SupportsStayApart
open MeasureTheory Filter YangMills.Construction.RenormalizationStepParameters
namespace YangMills.Construction.TransfersOffTheWalk
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters YangMills.Construction.StepSettings YangMills.Construction.WeightedResponses YangMills.Construction.ResponseInTheExpansion YangMills.Construction.FreeEnergies YangMills.Construction.ClusterExpansionOfAStep
namespace SeparatedProducts
section
variable {p : ℕ} {C C₀ : ℝ}

-- Multiply each error by the allowances of its omitted factors. The product
-- rule now completes each summand to the same full set of factors.
private theorem propagate {u M g E x X B : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g) (hm : g ≤ M)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hx : 0 ≤ x) (hcost : u * (C * x) ≤ B * X)
    (r : Finset (Fin p) → ℝ) (a b : Fin p → ℝ) (hr : ∀ J, 0 ≤ r J)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ 2 * (C₀ * a i))
    (h : ∀ J, u * M * 2 ^ p * (r J * ∏ i ∈ Jᶜ, 2 * (C₀ * a i)) ≤ E) (I : Finset (Fin p)) :
    let e := C * (∑ i ∈ I, a i) ^ 2 * x * ∏ i ∈ I, (4 * (C₀ * a i))
    let z := e + g * ∑ J ∈ I.powerset, r J * ∏ i ∈ I \ J, 2 * (C₀ * a i)
    0 ≤ z ∧ u * (z * ∏ i ∈ Iᶜ, b i) ≤ E + B * (∑ i, a i) ^ 2 * X * ∏ i, 4 * C₀ * a i := by
  intro e z; let d (i) := 2 * (C₀ * a i); have hd (i) : 0 ≤ d i := (hb i).trans (hab i)
  have hh (J) (hJ : J ∈ I.powerset) : u * (g * (r J * ∏ i ∈ I \ J, d i) * ∏ i ∈ Iᶜ, b i) ≤ E / 2 ^ p := by
    rw [le_div_iff₀ (by positivity)]; have h' : u * M * 2 ^ p * (r J * ∏ i ∈ Jᶜ, d i) ≤ E := h J
    rw [← Finset.prod_sdiff (compl_le_compl (Finset.mem_powerset.mp hJ)), compl_sdiff_compl] at h'
    refine le_trans (b := u * (M * (r J * ∏ i ∈ I \ J, d i) * ∏ i ∈ Iᶜ, d i) * 2 ^ p) ?_ ?_
    · have hj := mul_nonneg (hr J) (Finset.prod_nonneg (s := I \ J) fun i _ => hd i)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hm hj)
          (Finset.prod_le_prod₀ (fun i _ => hb i) fun i _ => hab i)
          (Finset.prod_nonneg fun i _ => hb i) (mul_nonneg (hg.trans hm) hj)) hu) (by positivity)
    · convert h' using 1
      ring
  have hE : 0 ≤ E := (mul_nonneg (by positivity [hg.trans hm])
    (mul_nonneg (hr I) (Finset.prod_nonneg fun i _ => hd i))).trans (h I)
  have hprod (i) : 0 ≤ 4 * (C₀ * a i) := by positivity [ha i]
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hprod i))
      (mul_nonneg hg (Finset.sum_nonneg fun J _ => mul_nonneg (hr J) (Finset.prod_nonneg fun i _ => hd i)))
  dsimp only [z]; rw [add_mul, mul_add, add_comm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine add_le_add ((Finset.sum_le_sum hh).trans ?_) ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm E]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ I)) hE
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := a) (Finset.subset_univ I) fun i _ _ => ha i
  have hp : (∏ i ∈ I, (4 * (C₀ * a i))) * ∏ i ∈ Iᶜ, b i ≤ ∏ i, 4 * C₀ * a i := by
    simp only [mul_assoc (4 : ℝ)]; rw [← Finset.prod_mul_prod_compl I]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hb i) fun i _ =>
      (hab i).trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hC₀ (ha i))))
      (Finset.prod_nonneg fun i _ => hprod i)
  have hh' := mul_le_mul (mul_le_mul hcost (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hs 2)
    (sq_nonneg _) ((by positivity : 0 ≤ u * (C * x)).trans hcost)) hp
    (mul_nonneg (Finset.prod_nonneg fun i _ => hprod i) (Finset.prod_nonneg fun i _ => hb i))
    (mul_nonneg ((by positivity : 0 ≤ u * (C * x)).trans hcost) (sq_nonneg _))
  unfold e
  convert hh' using 1 <;> ring

private theorem absorb_growth (p : ℕ) {r d D z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hD : D ≤ d) (h8 : 8 * z ≤ d) :
    z ^ p * Real.exp (-(r * d / 2 ^ 7)) ≤ ((p.factorial : ℝ) / (r / 2 ^ 5) ^ p) * Real.exp (-(r * D / 2 ^ 8)) := by
  refine (ExponentialPowerBounds.pow_mul_exp_le p (c := r / 2 ^ 5) (by positivity) hz _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  nlinarith
end
section
open scoped Classical
set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L]
private theorem image_functionSites {t n : ℕ} [NeZero n] (f : FinePlaquetteFunction) :
    (functionSites L f t (n * L)).image (parentBlock L) = functionSites L f (t + 1) n :=
  _root_.YangMills.Construction.ResponseInTheExpansion.image_weightSupportSites (fineWeight f (fineSide L (t + 1) n))
private theorem parentBlock_mem_functionSites {t n : ℕ} [NeZero n] {f : FinePlaquetteFunction} {y : TorusSite (n * L)}
    (h : y ∈ functionSites L f t (n * L)) : parentBlock L y ∈ functionSites L f (t + 1) n := by
  rw [← image_functionSites]; exact Finset.mem_image_of_mem _ h
private theorem card_functionSites_succ_le {t n : ℕ} [NeZero n] (f : FinePlaquetteFunction) :
    ((functionSites L f (t + 1) n).card : ℝ) ≤ ((functionSites L f t (n * L)).card : ℝ) := by
  rw [← image_functionSites]
  exact_mod_cast (Finset.card_image_le (f := parentBlock L) (s := functionSites L f t (n * L)))
end
variable {p : ℕ}

-- At each finer scale the available separation at least doubles. Truncate
-- the bound at 12 so its initial value (z = 1) needs no separation premise.
private def spread {n : ℕ} (S : Fin p → Finset (TorusSite n)) (z : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, 8 * z + 4 ≤ max 12 (supDist a b)

private theorem widen {n : ℕ} {S : Fin p → Finset (TorusSite n)} {z : ℕ} {D : ℝ}
    (h : 8 < D) (hs : SitesSeparated S D) (hz : spread S z)
    (i j) (hij : i ≠ j) (a) (ha : a ∈ S i) (b) (hb : b ∈ S j) : max ⌈D⌉₊ (8 * z) + 4 ≤ supDist a b := by
  have hd := hs i j hij a ha b hb
  have h12 : 12 ≤ supDist a b := by exact_mod_cast (show (12 : ℝ) ≤ (supDist a b : ℝ) by linarith)
  have hc : ⌈D⌉₊ ≤ supDist a b - 4 := Nat.ceil_le.2 (by
    rw [Nat.cast_sub (show 4 ≤ supDist a b by omega)]; push_cast
    linarith)
  have := hz i j hij a ha b hb; omega

private theorem double_spread {L z d e : ℕ} (hL : 2 ≤ L)
    (h : 8 * z + 4 ≤ d) (he : L * d ≤ e + L) : 8 * (2 * z) + 4 ≤ max 12 e := by
  have h1 := Nat.mul_le_mul_left L h; rw [mul_add, mul_comm L (8 * z)] at h1
  have h2 := Nat.mul_le_mul_left (8 * z) hL; omega

private noncomputable def siteCounts (L : ℕ) [NeZero L] (f : Fin p → FinePlaquetteFunction) : (t n : ℕ) → [NeZero n] → Fin p → ℝ :=
  fun t n _ i => ((functionSites L (f i) t n).card : ℝ)
end SeparatedProducts
open SeparatedProducts StepGas in
theorem separatedProductsStatement_holds (hSt : StageStatesMeasurableStatement) (hB : completedObservablesBounded)
    (hT : MarkedChainFacts) (hPast : FreeEnergiesOfTheFlow.MarkovPropertyOfStageStates)
    (hU : fittedResponseIsConditionalMeanStatement) (hO : severalSupportsStepDecorrelation)
    (hM : meanSiteScoresStepBound) (hS : levelSumBoundStatement) : separatedProductsStatement := by
  change ∀ᶠ T in assignmentFilter, _ at hU hS ⊢
  refine assignmentFilterWith.mono_admissible
    (assignmentFilterWith.and_radius (assignmentFilterWith.and_radius (hU.and hS) hO) hM) ?_
  rintro Tb hD ⟨⟨⟨H₁, H₂⟩, H₃⟩, H₄⟩ Kr
  obtain ⟨y₁, Y₁⟩ := H₁ Kr; obtain ⟨y₂, Y₂⟩ := H₂ Kr
  obtain ⟨y₃, Y₃⟩ := H₃ Kr; obtain ⟨y₄, Y₄⟩ := H₄ Kr
  refine ⟨max y₁ (max y₂ (max y₃ y₄)), fun y hy hRS p => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy₁, hy₂, hy₃, hy₄⟩ := hy
  obtain ⟨C, hC, hCq⟩ := Y₃ p; have hrt : 0 < (Tb.stepParameters y).rt := hD.rt_pos
  have hL2n : 2 ≤ (Tb.stepParameters y).side := le_trans (by norm_num) hD.L_ge
  have hL1 : 1 ≤ (Tb.stepParameters y).side := by omega
  refine ⟨Real.exp ((p : ℝ)) * (C * ((p.factorial : ℝ) / ((Tb.stepParameters y).rt / 2 ^ 5) ^ p)), by positivity, ?_⟩
  intro T S β s n _ D f hK hrun hreach hblock hsize hap
  obtain ⟨hF, hprev⟩ := Y₁ y hy₁ hRS β T S s hK hrun hreach; have h₂ := Y₂ y hy₂ hRS
  have hA := (hrun.isAdmissible 0 (Nat.zero_le s)).params_admissible; rw [(hrun.params_eq 0).trans hK] at hA
  have hC₀ : 0 ≤ Kr.C₀ := zero_le_one.trans (one_le_responseConstant (ℓ := Tb.stepParameters y) hD.a_ge hA)
  let g : ℕ → Finset (Fin p) → ℝ := fun t I =>
    Real.exp ((I.card : ℝ) * Real.exp (-(7 * Tb.gasRate * flowCoupling (Tb.stepParameters y) β t)))
  let ε : ℕ → ℝ := fun t => (p : ℝ) * Real.exp (-(7 * Tb.gasRate * flowCoupling (Tb.stepParameters y) β t))
  have hε (t) : 0 ≤ ε t := by positivity
  have hsum : ∑ v ∈ Finset.range s, ε v ≤ (p : ℝ) := by
    unfold ε
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) (h₂ β s hreach)
  let L := (Tb.stepParameters y).side; let counts := siteCounts L f
  let A := (p.factorial : ℝ) / ((Tb.stepParameters y).rt / 2 ^ 5) ^ p; let Cp := Real.exp (p : ℝ) * (C * A)
  let weights := fun (t m : ℕ) => fun i => fineWeight (f i) (fineSide L t m)
  have main (t) : t ≤ s → ∀ (m : ℕ) [NeZero m], IsBlockTorusSide (Tb.stepParameters y) m →
      (∀ i, weightNorm L t (weights t m i) ≤ 1) →
      SeparatedAlongTower (Tb.stepParameters y) (flowCoupling (Tb.stepParameters y) β) D t m (weights t m) →
      ∀ z : ℕ, spread (fun i => functionSites L (f i) t m) z → ∀ q, q + ∑ u ∈ Finset.range t, ε u ≤ (p : ℝ) →
      ∃ r : Finset (Fin p) → ℝ, ∀ I, 0 ≤ r I ∧ Real.exp q * (z : ℝ) ^ p * (r I * ∏ i ∈ Iᶜ, 2 * (Kr.C₀ * counts t m i)) ≤
          separationError (Tb.stepParameters y) Cp Kr.C₀ D t m (weights t m) ∧
        ∀ᵐ u ∂(markedSampleLaw T β t m),
          |conditionalProduct S β f I t m u - ∏ i ∈ I, fittedResponse S (f i) t m (stageState T t m u)| ≤
            r I * ∏ i ∈ I, scoreMeanOver S (f i) t m (stageState T t m u) := by
    induction t with
    | zero =>
      intro _ m _ hm _ _ _ _ _ _; refine ⟨fun _ => 0, fun I => ⟨le_rfl, by simp [separationError], ?_⟩⟩
      filter_upwards with u
      rw [conditionalProduct_zero hT hF.fit hrun f I m u]; simp
    | succ t ih =>
      rintro ht m _ hm hsz ⟨⟨h2, h8, hsep⟩, hrest⟩ z hz q hq
      have hm' : IsBlockTorusSide (Tb.stepParameters y) (m * (Tb.stepParameters y).side) := IsBlockTorusSide.mul_side hm
      have hsz' (i) : weightNorm (Tb.stepParameters y).side t
          (fineWeight (f i) (fineSide (Tb.stepParameters y).side t (m * (Tb.stepParameters y).side))) ≤ 1 :=
        (max_le_max le_rfl (_root_.YangMills.Construction.ResponseInTheExpansion.MultiScaleMoments.weightLipschitz_mono hL1 t (fineWeight (f i) (fineSide (Tb.stepParameters y).side t (m * (Tb.stepParameters y).side))))).trans (hsz i)
      let d₀ := max ⌈D t⌉₊ (8 * z)
      have hD₀ : D t ≤ (d₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
      have hw := widen h8 hsep hz; have ht' : t ≤ s := Nat.le_of_succ_le ht
      have hst := hrun.isFlowStep t ht'
      have hKt : (S.setup t).responseParams = Kr := (hrun.params_eq t).trans hK
      have hAT : ControlledStep Tb y (S.setup t) := (hrun.stageOnFlow t ht').onFamily
      have hstored := (hrun.isAdmissible (t + 1) ht).price.nonneg; rw [hrun.score_succ t ht] at hstored
      have hlt : (T.stage t).depth = t := hst.depth_eq
      have hs1 (i) := weightSupportSites_fineWeight (Tb.stepParameters y).side (f i) hlt (m * (Tb.stepParameters y).side)
      have hs2 (i) := weightSupportSites_fineWeight (Tb.stepParameters y).side (f i) (congrArg (· + 1) hlt) m
      have hx : (T.stage t).coupling = flowCoupling (Tb.stepParameters y) β t := hst.coupling_eq
      let cap (i) := 2 * (Kr.C₀ * ((functionSites (Tb.stepParameters y).side (f i) t
        (m * (Tb.stepParameters y).side)).card : ℝ))
      obtain ⟨err, herr⟩ := ih ht' _ hm' hsz' hrest (2 * z) (by
        intro i j hij a ha b hb
        have hd := hw i j hij _ (parentBlock_mem_functionSites ha) _ (parentBlock_mem_functionSites hb)
        exact double_spread hL2n ((Nat.add_le_add_right (le_max_right _ _) 4).trans hd)
          (ExponentialSums.supDist_parentBlock_le L a b))
        (q + ε t) (by rw [Finset.sum_range_succ] at hq; linarith)
      let inc (I : Finset (Fin p)) := C * (∑ i ∈ I, counts t (m * L) i) ^ 2 *
        Real.exp (-((Tb.stepParameters y).rt * d₀ / 2 ^ 7)) * ∏ i ∈ I, 4 * (Kr.C₀ * counts t (m * L) i)
      refine ⟨fun I => inc I + g t I * ∑ J ∈ I.powerset, err J * ∏ i ∈ I \ J, cap i, fun I => ?_⟩
      have hcard : I.card ≤ p := by simpa using Finset.card_le_univ I
      have hrate := absorb_growth p hrt (Nat.cast_nonneg z) hD₀ (by exact_mod_cast le_max_right ⌈D t⌉₊ (8 * z))
      have he := Real.exp_le_exp.mpr ((le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => hε u)).trans hq)
      have hcost : Real.exp q * (z : ℝ) ^ p * (C * Real.exp (-((Tb.stepParameters y).rt * d₀ / 2 ^ 7))) ≤
          Cp * Real.exp (-((Tb.stepParameters y).rt * D t / 2 ^ 8)) := by
        unfold Cp A
        convert mul_le_mul_of_nonneg_left (mul_le_mul he hrate (by positivity) (Real.exp_pos _).le) hC using 1 <;> ring
      have hb := propagate (g := g t I) (M := Real.exp (ε t)) (by positivity) (Real.exp_pos _).le
        (scoreProductMajorant_mono hcard _) hC hC₀ (Real.exp_pos _).le hcost err
        (counts t (m * L)) (fun i => 2 * (Kr.C₀ * counts (t+1) m i)) (fun J => (herr J).1)
        (fun _ => Nat.cast_nonneg _) (fun _ => mul_nonneg (by norm_num) (mul_nonneg hC₀ (Nat.cast_nonneg _)))
        (fun i => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (card_functionSites_succ_le (f i)) hC₀)
          (by norm_num)) (E := separationError (Tb.stepParameters y) Cp Kr.C₀ D t (m * L) (weights t (m * L)))
        (fun J => by
          have h := (herr J).2.1; rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, Real.exp_add] at h
          convert h using 1
          ring) I
      refine ⟨hb.1, by rw [separationError]; exact hb.2,
        conditionalProduct_step (t := t) (f := f) (cap := cap) hSt hB hT hPast hF ht hm
          (fun i => hprev (f i) t ht' _ hm') (fun i => by unfold cap; positivity)
          ?_ I (inc I) (g t I) err ?_ (Or.inr ?_) (fun J _ => ⟨(herr J).1, (herr J).2.2⟩)⟩
      · intro i W d
        have h := (hF.variable_mean t ht m (fineWeight (f i) _)).2 hm.coarse_floor
          ((weightNorm_depth_congr _ (f i) hlt m id).le.trans (hsz' i)) W d.2.1 d.1
        have hs := stepSourceTerm_eq S (f i) hlt m d.2.1 W d.2.2 d.1; unfold stepIncrement
        rw [show stepSourceTerm (Tb.stepParameters y) (T.stage t).coupling (S.coeffs t) t
          (fineWeight (f i) _) W d = _ from hs]
        refine h.trans (le_of_eq ?_); rw [hKt]
        exact congrArg (fun A : Finset (TorusSite (m * (Tb.stepParameters y).side)) => 2 * (Kr.C₀ * (A.card : ℝ))) (hs1 i)
      · intro G hG
        let F (i : Fin p) := fineWeight (f i) (fineSide (Tb.stepParameters y).side ((T.stage t).depth + 1) m)
        have h₁ (i) : lowerSites (R := (T.stage t).toStepSetup) (n := m) (F i) =
            functionSites (Tb.stepParameters y).side (f i) t (m * (Tb.stepParameters y).side) := hs1 i
        have h₂ (i) : upperSites (R := (T.stage t).toStepSetup) (n := m) (F i) =
            functionSites (Tb.stepParameters y).side (f i) (t + 1) m := hs2 i
        have hOS := hCq y hy₃ (T.stage t).toStepSetup (S.setup t) hKt hAT m G hG (Fin p) I F d₀ hcard
          (fun i _ => (weightNorm_depth_congr _ (f i) hlt m id).le.trans (hsz' i))
          (by
            show 2 ^ 10 * clusterRange (T.stage t).coupling ≤ d₀; rw [hx]
            exact_mod_cast h2.trans hD₀)
          (by exact_mod_cast h8.trans_le hD₀)
          (fun i _ j _ hij Y hY Y' hY' => by
            rw [h₂ i] at hY
            rw [h₂ j] at hY'; obtain ⟨x₁, hx₁, hd₁⟩ := (Finset.mem_filter.1 hY).2
            obtain ⟨x₂, hx₂, hd₂⟩ := (Finset.mem_filter.1 hY').2
            have h3 : d₀ + 4 ≤ supDist x₁ x₂ := hw i j hij x₁ hx₁ x₂ hx₂
            have t1 := supDist_triangle x₁ Y x₂; have t2 := supDist_triangle Y Y' x₂
            have c1 := supDist_comm x₁ Y
            omega)
        simpa only [inc, counts, L, siteCounts, totalLowerSites, h₁, h₂, hK] using hOS
      · intro J hJ G hG
        have hcoarse : ∀ w, 0 ≤ coarseLabelScore (L := (Tb.stepParameters y).side)
            (S.setup t).responseParams.s₁ (S.setup t).score w := by
          simpa only [hrun.params_eq t] using! hstored
        have hMJ := scoreProductEstimate_of_subsets (ch := Tb.gasRate) (A := S.setup t) (G := G)
          (B := fun i => functionSites (Tb.stepParameters y).side (f i) t (m * (Tb.stepParameters y).side))
          hJ
          (fun J' hJ' => Y₄ y hy₄ _ _ hKt hAT m G hG (Fin p) J' _ hJ' (fun i _ j _ hij => by
            refine Finset.disjoint_left.mpr fun x hi hj => ?_
            have hd := hw i j hij _ (parentBlock_mem_functionSites hi) _ (parentBlock_mem_functionSites hj)
            rw [supDist_self] at hd
            omega)) hcoarse
        unfold ScoreProductEstimate at hMJ; refine ⟨hMJ.1, hMJ.2.trans (le_of_eq ?_)⟩
        simp only [hx, hrun.params_eq t, image_functionSites, g]
  obtain ⟨r, hr⟩ := main s le_rfl n hblock hsize hap 1
    (fun _ _ _ _ _ _ _ => le_max_left _ _) 0 ((zero_add _).le.trans hsum)
  obtain ⟨-, hErr, hfull⟩ := hr Finset.univ
  simp only [Real.exp_zero, Nat.cast_one, one_pow, one_mul, Finset.compl_univ, Finset.prod_empty, mul_one] at hErr
  have hscore := (hrun.isAdmissible s le_rfl).price.nonneg
  filter_upwards [hfull] with u hu
  have hMaj : 0 ≤ ∏ i, scoreMeanOver S (f i) s n (stageState T s n u) := Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (SharedProofs.one_le_meanSiteScore hscore _ _ _)
  exact hu.trans (mul_le_mul_of_nonneg_right hErr hMaj)
end YangMills.Construction.TransfersOffTheWalk
