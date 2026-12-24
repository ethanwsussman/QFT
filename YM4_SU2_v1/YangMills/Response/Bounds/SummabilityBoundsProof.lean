import YangMills.Response.Bounds.TheFinerExpansionReturns
namespace YangMills.Construction.CouplingFlow
noncomputable def slopeConst (L : ℕ) : ℝ := 11 / (3 * Real.pi ^ 2) * Real.log L
def HasAverageSlope (b : ℕ → ℝ) (s c : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → |∑ k ∈ Finset.Ico i j, b k - ((j : ℝ) - i) * s| ≤ 2 * c
def StaysAbove (X : ℝ) (x : ℕ → ℝ) (t : ℕ) : Prop := ∀ k ≤ t, X ≤ x k
def FollowsFlowAbove (b : ℕ → ℝ) (X Z ε : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k, StaysAbove X x k → Z ≤ x k → |x (k + 1) - (x k - b k)| ≤ ε
noncomputable section
def couplingAt (P : TorusLumps.StepParameters) (β : ℝ) (t : ℕ) : ℝ := (TorusLumps.couplingFlow P β t).1
structure FlowEstimateAt (T : RenormalizationStepParameters.ParameterAssignment) (y c X : ℝ) : Prop where
  admissible : (T.stepParameters y).Admissible
  returns : StepReturn.ExpansionReturnsAt (T.stepParameters y)
  slope_gt : 10 < slopeConst T.side
  slope : HasAverageSlope (FamilyNorms.ParameterAssignment.oneLoop T) (slopeConst T.side) c
  floor_le : y ≤ X
  floor_ge : 8 ≤ X
  floor_eq : X = y
  margin_le : 16 * c ≤ y
  side_lt : (T.side : ℝ) < y
  refinement : FamilyNorms.RefinedExpansionHolds T y 1
  drop : ∀ (β : ℝ) (i j : ℕ), i ≤ j → (∀ l < j, X ≤ couplingAt (T.stepParameters y) β l) →
    3 / 4 * slopeConst T.side * ((j : ℝ) - i) - 2 * c ≤
      couplingAt (T.stepParameters y) β i - couplingAt (T.stepParameters y) β j
  expansion : ∀ (β : ℝ) (t : ℕ), X ≤ β → (∀ l < t, X ≤ couplingAt (T.stepParameters y) β l) →
    TorusLumps.HasExpansion (T.stepParameters y) t (couplingAt (T.stepParameters y) β t)
      (TorusLumps.couplingFlow (T.stepParameters y) β t).2
def FlowEstimateExists : Prop :=
  ∃ Q : ColdStepAtMirrorFrames.StepParameters → Prop, ColdStepAtMirrorFrames.EventuallyInParameters Q ∧
    ∃ (sideMin : ℝ → ℕ) (rtMax : RenormalizationStepParameters.ChainParameters → ℝ) (thresholdMax : RenormalizationStepParameters.ChainParameters → ℝ → ℝ)
      (nMin : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℕ) (CsMin : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℝ) (C₀ : ℝ),
      (∀ D, 0 < rtMax D) ∧ (∀ D r, 0 < thresholdMax D r) ∧
      ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → sideMin T.coupling ≤ T.side → T.rt ≤ rtMax T.toChainParameters →
        T.threshold ≤ thresholdMax T.toChainParameters T.rt → nMin T.toChainParameters T.rt T.threshold ≤ T.n₀ →
        CsMin T.toChainParameters T.rt T.threshold ≤ T.Cs → C₀ ≤ T.derivBound → T.HoldsFrom Q →
        ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ c X : ℝ, FlowEstimateAt T y c X

open TorusLumps StepReturn FamilyNorms
theorem slopeConst_gt_ten {L : ℕ} (hL : 2 ^ 40 ≤ L) : 10 < slopeConst L := by
  have hcast : ((2 : ℝ) ^ 40) ≤ L := by exact_mod_cast hL
  have hlog : Real.log ((2 : ℝ) ^ 40) ≤ Real.log L := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow] at hlog
  have htwo := Real.log_two_gt_d9
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  unfold slopeConst; rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  norm_num at hlog htwo hpi_sq ⊢; nlinarith
variable {T : RenormalizationStepParameters.ParameterAssignment} {y C : ℝ}
theorem expansion_along_flow (hF : RefinedExpansionHolds T y C) {β : ℝ} (hβ : y ≤ β) :
    ∀ t : ℕ, (∀ l < t, y ≤ couplingAt (T.stepParameters y) β l) →
    HasExpansion (T.stepParameters y) t (couplingAt (T.stepParameters y) β t)
      (couplingFlow (T.stepParameters y) β t).2 := fun t => by
  induction t with
  | zero => exact fun _ => hF.wilson β hβ
  | succ t ih =>
    intro hl; have hD := ih fun l hlt => hl l (Nat.lt_succ_of_lt hlt)
    obtain ⟨x', ⟨hx', _⟩, _⟩ := hF.returns _ _ _ (hl t (Nat.lt_succ_self t)) hD
    have he : ∃ z, HasExpansion (T.stepParameters y) (t + 1) z (couplingFlow (T.stepParameters y) β (t + 1)).2 :=
      ⟨x', hx'⟩
    have hz : couplingAt (T.stepParameters y) β (t + 1) = he.choose := dif_pos he
    simpa only [hz] using he.choose_spec

theorem followsFlowAbove_couplingAt (hF : RefinedExpansionHolds T y C) {X Z ε : ℝ}
    (hX : y ≤ X) (hZ : StepEstimate T y Z ε) (β : ℝ) :
    FollowsFlowAbove (FamilyNorms.ParameterAssignment.oneLoop T) X Z ε (couplingAt (T.stepParameters y) β) := by
  intro l hst hl; have hβ : y ≤ β := hX.trans (hst 0 (Nat.zero_le _))
  exact hZ l _ _ hl (expansion_along_flow hF hβ l fun j hj => hX.trans (hst j hj.le)) _
    (expansion_along_flow hF hβ (l+1) fun j hj => hX.trans (hst j (Nat.le_of_lt_succ hj)))

open Finset in
theorem drop_of_slope {b x : ℕ → ℝ} {s c X : ℝ} (hC : C ≤ s / 4)
    (ha : HasAverageSlope b s c) (h : FollowsFlowAbove b X y C x) (hy : y ≤ X)
    (i j : ℕ) (hij : i ≤ j) (hl : ∀ l < j, X ≤ x l) : 3 / 4 * s * ((j : ℝ) - i) - 2 * c ≤ x i - x j := by
  have hsum : ∑ k ∈ Ico i j, (x (k+1) - x k + b k) ≤ ∑ _k ∈ Ico i j, s / 4 := sum_le_sum fun k hk => by
    have hk' := (mem_Ico.mp hk).2; have hstep := h k (fun l hlk => hl l (hlk.trans_lt hk')) (hy.trans (hl k hk'))
    linarith [(abs_le.mp hstep).2]
  rw [sum_add_distrib, sum_Ico_sub _ hij, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hij] at hsum
  linarith [(abs_le.mp (ha i j hij)).1]
theorem flowBoundExists_of_large_sides (h₁ : RefinedExpansionReturns)
    (h₂ : ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → T.coupling = a → L₀ ≤ T.side →
      ∃ c : ℝ, HasAverageSlope (FamilyNorms.ParameterAssignment.oneLoop T) (slopeConst T.side) c)
    : FlowEstimateExists := by
  classical
  let L₀ (a : ℝ) := if ha : 1 ≤ a then (h₂ a ha).choose else 0
  obtain ⟨Q, hQ, fL, cR, cS, fN, fC, C₀, hR0, hS0, hAll⟩ := h₁
  refine ⟨Q, hQ, (fun a => max (fL a) (L₀ a)), cR, cS, fN, fC, C₀, hR0, hS0, ?_⟩
  intro T hD a1 a2 a3 a4 a5 a6 hOn
  obtain ⟨y₀, hFy⟩ := hAll T hD ((le_max_left _ _).trans a1) a2 a3 a4 a5 a6 hOn 1 one_pos
  have hL : (h₂ T.coupling hD.a_ge).choose ≤ T.side := by
    simpa only [L₀, dif_pos hD.a_ge] using (le_max_right _ _).trans a1
  obtain ⟨c, hs⟩ := (h₂ T.coupling hD.a_ge).choose_spec T hD rfl hL
  have hbig : 10 < slopeConst T.side := slopeConst_gt_ten hD.L_ge
  -- Choose a common floor for the expansion and the linear descent estimate.
  refine ⟨max (max y₀ 8) (max (16 * c) ((T.side : ℝ) + 1)), fun y hy => ?_⟩
  obtain ⟨hbase, hroom⟩ := max_le_iff.mp hy; obtain ⟨hy, h8⟩ := max_le_iff.mp hbase
  obtain ⟨hc, hside⟩ := max_le_iff.mp hroom; have hF := hFy y hy
  refine ⟨c, y, hF.admissible, hF.returns, hbig, hs, le_rfl, h8, rfl, hc,
    by linarith only [hside], hF, ?_, ?_⟩
  · exact fun β => drop_of_slope (by linarith : (1 : ℝ) ≤ slopeConst T.side / 4) hs
      (followsFlowAbove_couplingAt hF le_rfl hF.small β) le_rfl
  · exact fun _ t hβ => expansion_along_flow hF hβ t
end
end YangMills.Construction.CouplingFlow
