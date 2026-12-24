import YangMills.Expansion.Observables.FarSpinsMoveAVariableProof

namespace YangMills.Construction
open MeasureTheory ProbabilityTheory
namespace Dobrushin
variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
  {A : PairConstraint S} {μ : Measure (∀ i, S i)} [IsProbabilityMeasure μ] {K : ∀ i, Kernel (∀ j, S j) (S i)}
private theorem abs_avg {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {F : Ω → ℝ} {C : ℝ} (h : ∀ᵐ σ ∂ν, |F σ| ≤ C) :
    |∫ σ, F σ ∂ν| ≤ C := by simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := F) (C := C) h

private theorem prod_bound {X : Type} {F G : X → ℝ} {C M : ℝ} (hF : ∀ x, |F x| ≤ C)
    (hG : ∀ x, |G x| ≤ M) (x : X) : |F x * G x| ≤ C * M := by
  rw [abs_mul]; exact mul_le_mul (hF x) (hG x) (abs_nonneg _) ((abs_nonneg _).trans (hF x))

/-- In the covariance functional, the error of a conditional update is
supported on the occupied event after subtracting the vacant value. -/
theorem covariance_control (h : A.IsSpecification μ K) {m : ∀ i, Measure (S i)} [∀ i, SFinite (m i)]
    {W : (∀ i, S i) → ℝ} {hW : Measurable (A.weightDensity W)} (he : K = A.singleSiteKernel m hW)
    {c : I → I → ℝ} {w z : I → ℝ} (hc : A.HasDobrushinColumns m hW c w)
    (hz : ∀ i, μ.real {σ | σ i ≠ A.vacant i} ≤ z i)
    {G : (∀ i, S i) → ℝ} {M : ℝ} (hm : Measurable G) (hb : ∀ σ, |G σ| ≤ M) {p : I → ℝ} (hp : A.OscillationBound G p) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, w i * a i ≤ 2 * ∑ i, w i * (z i * p i) ∧
      Controls A (fun F => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * ∫ σ, G σ ∂μ) a := by
  subst K; have hM := (abs_nonneg _).trans (hb A.vacant)
  refine control_of_updates (b := fun i => z i * p i) h hc.coeff_nonneg
    (fun i => mul_nonneg (measureReal_nonneg.trans (hz i)) (hp.1 i))
    hc.weight_pos hc.kernel_le hc.column_sum_le (by positivity : 0 ≤ 2 * M) ?_ ?_
  · intro F o hF ⟨C, hC⟩ ho
    have est (H : (∀ i, S i) → ℝ) {B : ℝ} (hm' : Measurable H) (hb' : ∀ σ, |H σ| ≤ B) :
        |(∫ σ, F σ * H σ ∂μ) - F A.vacant * ∫ σ, H σ ∂μ| ≤ (∑ i, o i) * B := by
      rw [← integral_const_mul, ← integral_sub
        (integrable_of_abs_le μ (f := fun σ => F σ * H σ) (hF.mul hm') (prod_bound hC hb'))
        ((integrable_of_abs_le μ hm' hb').const_mul _)]
      apply abs_avg; filter_upwards [h.ae_admissible] with σ hσ
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (abs_sub_vacant_le_sum ho hσ) (hb' σ) (abs_nonneg _) (Finset.sum_nonneg fun i _ => ho.1 i)
    have h₁ : |(∫ σ, F σ ∂μ) - F A.vacant| ≤ ∑ i, o i := by
      simpa using est (fun _ => 1) measurable_const (fun _ => abs_one.le)
    rw [← Finset.mul_sum]; refine (abs_sub_le _ (F A.vacant * ∫ σ, G σ ∂μ) _).trans ?_
    rw [← sub_mul, abs_mul, abs_sub_comm (F A.vacant)]
    exact (add_le_add (est _ hm hb) (mul_le_mul h₁ (abs_avg (ae_of_all _ hb)) (abs_nonneg _)
      (Finset.sum_nonneg fun i _ => ho.1 i))).trans_eq (by ring)
  · intro i F hF C hC o ho; let P := condMean (A.singleSiteKernel m hW) i F
    let V := fun σ => G (Function.update σ i (A.vacant i))
    have hP : Measurable P := measurable_condMean h.isMarkovKernel i hF
    have hV : Measurable V := hm.comp measurable_update_left
    have bP : ∀ σ, |P σ| ≤ C := abs_condMean_le h.isMarkovKernel i hC
    have bV : ∀ σ, |V σ| ≤ M := fun σ => hb _
    have e : (∫ σ, F σ * V σ ∂μ) = ∫ σ, P σ * V σ ∂μ := by
      rw [h.integral_eq i (fun σ => F σ * V σ) (hF.mul hV) ⟨_, prod_bound hC bV⟩]
      simp only [V, Function.update_idem, integral_mul_const, P, condMean]
    have e₁ : ∫ σ, F σ ∂μ = ∫ σ, P σ ∂μ := h.integral_eq i F hF ⟨C, hC⟩
    have e₂ : (∫ σ, F σ * G σ ∂μ) - (∫ σ, P σ * G σ ∂μ) = ∫ σ, (F σ - P σ) * (G σ - V σ) ∂μ := by
      have fg := integrable_of_abs_le μ (f := fun σ => F σ * G σ) (hF.mul hm) (prod_bound hC hb)
      have fv := integrable_of_abs_le μ (f := fun σ => F σ * V σ) (hF.mul hV) (prod_bound hC bV)
      have pg := integrable_of_abs_le μ (f := fun σ => P σ * G σ) (hP.mul hm) (prod_bound bP hb)
      have pv := integrable_of_abs_le μ (f := fun σ => P σ * V σ) (hP.mul hV) (prod_bound bP bV)
      simp only [sub_mul]; simp only [mul_sub]
      rw [integral_sub (fg.sub' fv) (pg.sub' pv), integral_sub fg fv, integral_sub pg pv, e, sub_sub_sub_cancel_right]
    rw [e₁, sub_sub_sub_cancel_right, e₂, ← Real.norm_eq_abs]
    let U := {σ : ∀ i, S i | σ i ≠ A.vacant i}
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    · refine (norm_setIntegral_le_of_norm_le_const_ae' (C := o i * p i) (measure_lt_top _ _) ?_).trans
        ((mul_le_mul_of_nonneg_left (hz i) (mul_nonneg (ho.1 i) (hp.1 i))).trans_eq (by ring))
      filter_upwards [h.ae_admissible] with σ hσ _
      have := h.isMarkovKernel i
      have hdiff : |F σ - P σ| ≤ o i := by
        have hI := integrable_of_abs_le (A.singleSiteKernel m hW i σ) (f := fun s => F (Function.update σ i s))
          (hF.comp (measurable_update σ)) (fun s => hC _)
        simpa [P, condMean, integral_sub (integrable_const (F σ)) hI] using
          abs_avg (F := fun s => F σ - F (Function.update σ i s)) ((h.ae_admissible_update i σ hσ).mono fun s hs =>
            ho.2 i σ _ hσ hs fun k hk => by simp [hk])
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hdiff (hp.2 i _ _ hσ (VacantSpin.isAdmissible_update_vacant A hσ i) fun k hk => by simp [hk])
        (abs_nonneg _) (ho.1 i)
    · intro σ hσ; have hσ' : σ i = A.vacant i := not_not.mp hσ; simp [V, ← hσ']
end Dobrushin
open WeightedResponses StepSettings StepGas TorusFields TorusLumps RenormalizationStepParameters CoreColumns BlockOffsets FreeEnergies
  Dobrushin BlockAverages StepCosts
namespace ResponseInTheExpansion.SeparatedGas
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
theorem setGap_le_setGap_singleton {Q : Finset (TorusSite n)} {Y : TorusSite n} (hY : Y ∈ Q) (i : G.GasSpin) :
    setGap Q i.1.core ≤ setGap {Y} i.1.core := by
  obtain ⟨y, hy, a, ha, e⟩ := CoreColumns.setGap_attained (X := {Y}) (Finset.singleton_nonempty Y) (core_nonempty_of_gasSpin G i)
  simpa only [← e, Finset.mem_singleton.mp hy] using! CoreColumns.setGap_le hY ha
theorem oscillationBound_near (hrt : 0 < R.params.rt) {Q : Finset (TorusSite n)} {H : G.Config → ℝ} {Mb Mf B : ℝ}
    (hB : 0 ≤ B) (hMb : 2 * Mb ≤ B) (hMf : Mf ≤ B) (hb : ∀ σ, |H σ| ≤ Mb)
    (hfar : ∀ (j : G.GasSpin) (σ σ' : G.Config), G.pairConstraint.IsAdmissible σ → G.pairConstraint.IsAdmissible σ' →
      (∀ k, k ≠ j → σ k = σ' k) → ∀ m : ℕ, (R.range : ℝ) / (4 * R.params.side) ≤ m → m + 2 ≤ setGap Q j.1.core →
      |H σ - H σ'| ≤ Mf * Real.exp (-(R.params.rt * m / 2 ^ 5))) :
    G.pairConstraint.OscillationBound H fun j => B * nearBlockCost R * decayFromSet G Q j := by
  let r := R.params.rt / 2 ^ 6
  let L := (R.range : ℝ) / (4 * R.params.side)
  have hr : 0 < r := by unfold r; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hc : 0 < nearBlockCost R := Real.exp_pos _
  refine ⟨fun j => mul_nonneg (mul_nonneg hB hc.le) (by unfold decayFromSet; positivity),
    fun j σ σ' hσ hσ' hd => ?_⟩
  let g := setGap Q j.1.core
  have hcost : Real.exp (r * (L + 2 - g)) ≤ nearBlockCost R * decayFromSet G Q j := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add]; refine mul_le_mul ?_ ?_ (Real.exp_pos _).le hc.le
    · have h : L ≤ 10 * (R.range : ℝ) / R.params.side := by
        have hside : (0 : ℝ) < R.params.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.params.side)
        unfold L; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hr.le)
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast (core_nonempty_of_gasSpin G j).card_pos)
  change _ ≤ B * nearBlockCost R * decayFromSet G Q j
  rw [mul_assoc B]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hB)
  by_cases hg : L + 2 ≤ (g : ℝ)
  · have hg2 : 2 ≤ g := by exact_mod_cast (show (2 : ℝ) ≤ g by linarith)
    have hL' : L ≤ ((g-2 : ℕ) : ℝ) := by rw [Nat.cast_sub hg2]; push_cast; linarith
    refine (hfar j σ σ' hσ hσ' hd (g-2) hL' (Nat.sub_add_cancel hg2).le).trans
      (mul_le_mul hMf (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hB)
    rw [Nat.cast_sub hg2]; push_cast
    unfold r; nlinarith [mul_nonneg hrt.le hL, mul_le_mul_of_nonneg_left hg hrt.le]
  · exact (abs_sub _ _).trans ((show |H σ| + |H σ'| ≤ B by linarith [hb σ, hb σ']).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_ge hg))))))
/-- A set weight is the sum of the one-point weights. Its column estimate
follows by summing the same column inequality at each point. -/
theorem covariance_on_sets (hgas : GasSumNearBlockBound) {c : ℝ} (hfit : R.params.Admissible)
    (hc : 0 < c) (hcf : R.params.RangeFloor c) (hy : R.params.y₁ ≤ R.coupling)
    (hw : G.pairConstraint.IsActivityBounded (G.referenceMeasure ∅) G.weight (G.spinActivity c))
    (cols : G.HasSmallColumns (fun j => j.1.Touches ∅) c hw)
    {S Q : Finset (TorusSite n)} {D : ℕ} (hS : S.Nonempty) (hQ : Q.Nonempty)
    (hDr : 2 ^ 10 * R.range ≤ D) (hD : ∀ Y ∈ S, ∀ y ∈ Q, D ≤ supDist Y y)
    {F H : G.Config → ℝ} (hF : Measurable F) (hH : Measurable H)
    (hb : ∃ M, ∀ σ, |F σ| ≤ M) (hb' : ∃ M, ∀ σ, |H σ| ≤ M) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ho : G.pairConstraint.OscillationBound F fun i => u * nearBlockCost R * decayFromSet G S i)
    (ho' : G.pairConstraint.OscillationBound H fun i => v * nearBlockCost R * decayFromSet G Q i) :
    |G.expectation ∅ (fun σ => F σ * H σ) - G.expectation ∅ F * G.expectation ∅ H| ≤
      2 * u * v * S.card * (Real.exp (-(3 * (R.params.rt * D / 2 ^ 8))) *
        (2 / (1 - Real.exp (-(R.params.rt / 2 ^ 9 / 4)))) ^ 4) := by
  let w (i : G.GasSpin) := ∑ Y ∈ S, G.coreWeightFrom Y i
  have hcol : G.pairConstraint.HasDobrushinColumns (G.referenceMeasure ∅) hw.measurable_weightDensity
      (G.influenceMatrix c) w := by
    have h := cols.columns hS.choose
    refine ⟨h.coeff_nonneg, fun i => Finset.sum_pos
      (fun Y _ => (cols.columns Y).weight_pos i) hS, h.kernel_le, fun j => ?_⟩
    simp only [w, Finset.sum_mul, Finset.sum_div]; rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun Y _ => (cols.columns Y).column_sum_le j
  obtain ⟨p, spec, -, hz⟩ := activityConditionalLawsStatement_proof _ _ _ _ _ _ hw
  obtain ⟨M, hM⟩ := hb'
  obtain ⟨a, ha, hsum, hcmp⟩ := covariance_control spec rfl hcol hz hH hM ho'
  have hb0 : 0 ≤ nearBlockCost R := (Real.exp_pos _).le
  have hle (i) : decayFromSet G S i ≤ w i := by
    obtain ⟨y, hy, z, hz, he⟩ := setGap_attained hS (core_nonempty_of_gasSpin G i)
    refine le_trans ?_ (Finset.single_le_sum (fun Y _ => ((cols.columns Y).weight_pos i).le) hy)
    unfold decayFromSet GasGround.coreWeightFrom coreWeight; have := hfit.rt_pos
    have hdist := (CoreColumns.setGap_le (Finset.mem_singleton_self y) hz).trans_eq he; gcongr
  have hest : nearBlockCost R ^ 2 * (∑ i, w i * (G.spinActivity c i * decayFromSet G Q i)) ≤ S.card *
    (Real.exp (-(3 * (R.params.rt * D / 2 ^ 8))) * (2 / (1 - Real.exp (-(R.params.rt / 2 ^ 9 / 4)))) ^ 4) := by
    simp only [w, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun Y hY => GasInfluence.sum_le_source
      (G := G) hgas hfit hc hcf hy hQ hDr (hD Y hY)).trans_eq (by simp)
  refine (hcmp F _ hF hb ho).trans ?_
  calc _ ≤ u * nearBlockCost R * ∑ i, w i * a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ =>
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle i) (by positivity)) (ha i)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_trans (le_of_eq (by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring))
      ((mul_le_mul_of_nonneg_left hest (show 0 ≤ 2 * u * v by positivity)).trans_eq (by ring)))
end ResponseInTheExpansion.SeparatedGas
end YangMills.Construction

open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
theorem abs_integral_prod_sub_prod_le {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) (u : ι → Ω → ℝ) (I : Finset ι)
    (Mp : ι → ℝ) {a ex : ℝ} (ha : 0 ≤ a) (hex : 0 ≤ ex) (hM : ∀ i ∈ I, 0 ≤ Mp i)
    (hmean : ∀ i ∈ I, |∫ σ, u i σ ∂μ| ≤ Real.exp ex * Mp i) (hcov : ∀ i ∈ I, ∀ J, J ⊆ I → i ∉ J → J.Nonempty →
      |∫ σ, ∏ j ∈ insert i J, u j σ ∂μ - (∫ σ, u i σ ∂μ) * ∫ σ, ∏ j ∈ J, u j σ ∂μ| ≤
        a * J.card * Real.exp (J.card * ex) * ∏ j ∈ insert i J, Mp j) :
    ∀ J, J ⊆ I → J.Nonempty → |∫ σ, ∏ j ∈ J, u j σ ∂μ - ∏ j ∈ J, ∫ σ, u j σ ∂μ| ≤
        a * (J.card : ℝ) ^ 2 * Real.exp (J.card * ex) * ∏ j ∈ J, Mp j := fun J => by
  induction J using Finset.induction_on with
  | empty => exact fun _ hne => absurd hne (by simp)
  | insert i J hi ih =>
    intro hsub _; have hiI : i ∈ I := hsub (Finset.mem_insert_self i J)
    have hJI : J ⊆ I := fun j hj => hsub (Finset.mem_insert_of_mem hj)
    have hP0 : 0 ≤ ∏ j ∈ J, Mp j := Finset.prod_nonneg fun j hj => hM j (hJI hj); have hMi := hM i hiI
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ
      simp only [insert_empty_eq, Finset.prod_singleton, sub_self, abs_zero]; positivity
    · have h1 := hcov i hiI J hJI hi hJ; have h3 := hmean i hiI
      rw [Finset.prod_insert hi] at h1
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      push_cast; rw [add_mul, one_mul, Real.exp_add]
      refine (abs_sub_le _ ((∫ σ, u i σ ∂μ) * ∫ σ, ∏ j ∈ J, u j σ ∂μ) _).trans ?_; rw [← mul_sub, abs_mul]
      refine (add_le_add h1 (mul_le_mul h3 (ih hJI hJ) (abs_nonneg _) (by positivity))).trans ?_
      have hbudget : (J.card : ℝ) + Real.exp ex * J.card ^ 2 ≤ (J.card + 1 : ℝ) ^ 2 * Real.exp ex := by
        nlinarith [Real.one_le_exp hex]
      convert mul_le_mul_of_nonneg_right hbudget
        (mul_nonneg (mul_nonneg (mul_nonneg ha (Real.exp_pos (J.card * ex)).le) hMi) hP0) using 1 <;> ring
end YangMills.Construction.ResponseInTheExpansion
