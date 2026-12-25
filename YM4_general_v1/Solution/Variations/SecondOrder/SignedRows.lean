import Solution.Variations.HigherOrder.GasNearPoint
/-! From Lie derivatives to the density term in the weighted Hessian. For two vectors at the same link, polarize before using the estimate along commuting pairs. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.SignedCase  open Construction LocalRecords TorusFields ExponentialSums StepSetup Variation UnitSphereBounds  open TorusLumps (StepParameters IsBlockTorusSide parentBlock)  open scoped Classical ContDiff
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {y : Output R n} {d : R.Defects n} {b : StepCosts.BaseChoice R.params.side n} {m : Mark y d} {hp : R.params.Admissible} {hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn} {z₀ : Coordinates y d} {W : Fine R n}
local notation "L" => R.params.side
local notation "Z" => free y d
local notation "σ" => R.params.threshold
theorem diagonal_mixed {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : (ι → E) → ℝ} (h : ContDiffAt ℝ 2 F 0) {C : ℝ} (i : ι) (hd : ∀ u, |fderiv ℝ (fderiv ℝ F) 0 (Pi.single i u) (Pi.single i u)| ≤ C*‖u‖*‖u‖) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |fderiv ℝ (fderiv ℝ F) 0 (Pi.single i u) (Pi.single i v)| ≤ C := by rw [polarized h]; simp only [← Pi.single_add,← Pi.single_sub,← Pi.single_smul']; refine (abs_sub _ _).trans ((add_le_add (hd _) (hd _)).trans_eq ?_); simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2:ℝ))]; have hpar := parallelogram_law_with_norm ℝ u v; rw [hu,hv] at hpar; linarith only [congrArg (C * ·) hpar]
section  variable {cut₀ : DensityCut d} {N : ℝ} (hl : CutLive cut₀ hp) (hR : Fits R) (hn : R.params.n₀ ≤ n) (hfloor : 4*R.params.n₀+2^16 ≤ R.range) (hx : 0 ≤ R.coupling) (hnn : 0 ≤ N) (ha : ∀ Q, InCut cut₀ hp (R.params.threshold/2) Q → ∀ k (c : Fin k → TorusBond (n*R.params.side)) (Y : Fin k → S.D.traceLieAlgebra), (∀ i, c i ∈ cut₀.bonds) → ContDiffAt ℝ 3 (fun t => cutCost cut₀ (perturb S c Y t Q)) 0 ∧ (2 ≤ k → k ≤ 3 → AreUnitVectors S Y → |mixedDeriv S (cutCost cut₀) Q c Y| ≤ N))  include hl hR hn hfloor hx hnn ha
theorem InCut.shift_density (g : InCut cut₀ hp (σ/4) W) : let J := cutDensity cut₀ ∘ shift S cut₀.bonds W
    ContDiffAt ℝ 3 J 0 ∧ (∀ i u, |fderiv ℝ J 0 (Pi.single i u)| ≤ slopeSize R N*‖u‖) ∧ ∀ i j u v, |fderiv ℝ (fderiv ℝ J) 0 (Pi.single i u) (Pi.single j v)| ≤ densitySize R N * Real.exp (-(R.params.decayRate/32)*supDist i.val.1 j.val.1) * ‖u‖ * ‖v‖ := by
  intro J; have hn₀ : R.params.n₀ ≤ 4*R.range := (by omega); have hs : ContDiffAt ℝ 3 J 0 := smooth_shift fun k c Y => by have g' : InCut cut₀ hp (σ/2) W := ⟨g.heat,g.fixed,fun e he a i j hij h => (g.cold _ he _ _ _ hij h).trans (by linarith only [hp.σ_pos])⟩; exact (g.density_jets hl hR hn (by linarith only [hp.σ_pos]) (fun i => (c i).property) Y (ha W g' _ _ Y (fun i => (c i).property)).1).1
  let unit := S.basis ⟨0,S.dim_pos⟩; have hu : ‖unit‖ = 1 := S.basis.norm_eq_one _; let V := normalizeWith unit; have hV (u) : ‖V u‖ = 1 := norm_normalizeWith unit hu _; have he (u) : u = ‖u‖ • V u := (norm_smul_normalizeWith unit _).symm; let H := fderiv ℝ (fderiv ℝ J) 0; let B (i j : cut₀.bonds) := densitySize R N * Real.exp (-(R.params.decayRate/32)*supDist i.val.1 j.val.1)
  have H₁ (i j : cut₀.bonds) (u v : S.D.traceLieAlgebra) (hc : i ≠ j ∨ u = v)
      (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |H (Pi.single i u) (Pi.single j v)| ≤ B i j := by
    let c := ![i,j]; let Y := ![u,v]
    have hY : AreUnitVectors S Y := fun l => by fin_cases l <;> simp [Y,hu,hv]
    have h := g.hessian_entry hl hR hn hn₀ hx (fun l => (c l).property) hY (hc.imp (fun h e => h (Subtype.ext e)) id) hnn (fun Q hQ k ι => by
        have a := ha Q hQ k _ (Y ∘ ι) (fun l => (c (ι l)).property)
        exact ⟨a.1,fun hk => a.2 (by omega) (by omega) (fun l => hY (ι l))⟩)
    rw [mixed_shift hs (by decide : 2 ≤ 3) c Y,iteratedFDeriv_two_apply] at h; exact h
  have hp (i : cut₀.bonds) (u : S.D.traceLieAlgebra) : Pi.single i u = ‖u‖ • (Pi.single i (V u) : ↥cut₀.bonds → S.D.traceLieAlgebra) := by rw [← Pi.single_smul',← he]
  have hs₂ (i j : cut₀.bonds) (u v : S.D.traceLieAlgebra) : |H (Pi.single i u) (Pi.single j v)| = |H (Pi.single i (V u)) (Pi.single j (V v))| * ‖u‖ * ‖v‖ := (by rw [hp i u,hp j v,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul, abs_mul,abs_mul,abs_norm,abs_norm]; ring); refine ⟨hs,fun i u => ?_,fun i j u v => ?_⟩
  · have h := g.slope_entry hl hR hn hn₀ i.property (hV u) hnn fun Q hQ k => by have a := ha Q hQ k (fun _ => i.val) (fun _ => V u) (fun _ => i.property); exact ⟨a.1,fun hk => a.2 (by omega) (by omega) (fun _ => hV u)⟩
    rw [mixed_shift hs (by decide : 1 ≤ 3) (fun _ => i) (fun _ => V u),iteratedFDeriv_one_apply] at h; rw [hp i u,map_smul,smul_eq_mul,abs_mul,abs_norm,mul_comm ‖u‖]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [hs₂]; refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  open Classical in refine if h : i = j then ?_ else H₁ i j _ _ (.inl h) (hV u) (hV v)
  · subst j; refine diagonal_mixed (hs.of_le (by norm_num)) i (fun w => ?_) (hV u) (hV v); rw [hs₂]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H₁ i i _ _ (.inr rfl) (hV w) (hV w)) (norm_nonneg _)) (norm_nonneg _)
noncomputable def densityBudget (R : StepSetup S) (N : ℝ) := let K := (pullback_jets S).choose
  densitySize R N * K^2 * (Real.exp (2*R.params.rt) * (4*expLatticeSum ((R.params.decayRate/32)/2))) + slopeSize R N * K
theorem CutLive.density_bound (V : S.Links n) (W₀ : Fine R n) (X : cut₀.bonds → S.D.traceLieAlgebra) (hlog : ∀ i, R.ballRadius + ‖X i‖ ≤ S.D.logRadius) (hpatch : ∀ z : ColdStepAtMirrorFrames.GridBochner.Colours.Field S.D.dim ↥cut₀.bonds, (∀ i, ‖z i‖ ≤ R.ballRadius) → InCut cut₀ hp (σ/4) (variationField S V W₀ cut₀.bonds X z)) (hscale : 4*R.params.rt ≤ (R.params.decayRate/32)*L) :
    let F := cutDensity cut₀ ∘ variationField S V W₀ cut₀.bonds X; ∃ M : cut₀.bonds → cut₀.bonds → ℝ, HessianBound (D:=S.D.dim) (ι:=↥cut₀.bonds) R.ballRadius F M ∧
      (∀ z : ColdStepAtMirrorFrames.GridBochner.Colours.Field S.D.dim ↥cut₀.bonds, (∀ i, ‖z i‖ ≤ R.ballRadius) → ∀ i u, |fderiv ℝ F z (Pi.single i u)| ≤ slopeSize R N*(pullback_jets S).choose*‖u‖) ∧ ∀ i, ∑ j, M i j * Real.exp (2*R.params.rt * supDist (parentBlock L i.val.1) (parentBlock L j.val.1)) ≤ densityBudget R N := by
  intro F; let K := (pullback_jets S).choose; let a := R.params.decayRate/32; let H (i j : cut₀.bonds) := densitySize R N * Real.exp (-a*supDist i.val.1 j.val.1); have hδ : 0 < R.params.decayRate := (by unfold StepParameters.decayRate; positivity [hp.rt_pos]); have hr : 0 < R.params.weightRate := (by unfold StepParameters.weightRate; positivity [hp.rt_pos]); have hD : 0 ≤ differenceConstant R.params.decayRate := (by unfold differenceConstant; positivity [expLatticeSum_pos (half_pos hδ)]); have hB : 0 ≤ slopeSize R N := (by unfold slopeSize; positivity [hp.σ_pos,hp.E_pos,expLatticeSum_pos hr]); have hH : 0 ≤ densitySize R N := (by unfold densitySize mainTerm tailTerm; positivity [hp.E_pos,hp.E₃_pos,hp.σ_pos,zero_le_one.trans hp.Cder_ge, expLatticeSum_pos hr,expLatticeSum_pos (half_pos hr)]); have hk : 0 ≤ K := (pullback_jets S).choose_spec.1; have he (i j : cut₀.bonds) : 0 ≤ H i j := mul_nonneg hH (Real.exp_pos _).le
  have hj (z : ColdStepAtMirrorFrames.GridBochner.Colours.Field S.D.dim ↥cut₀.bonds) (hz : ∀ i, ‖z i‖ ≤ R.ballRadius) :=
    let hd := (hpatch z hz).shift_density hl hR hn hfloor hx hnn ha
    (pullback_jets S).choose_spec.2 V W₀ cut₀.bonds X z (cutDensity cut₀) hB he (fun i => (add_le_add_left (hz i) _).trans (hlog i)) (hd.1.of_le (by norm_num)) hd.2.1 hd.2.2
  exact ⟨fun i j => H i j*K^2 + if i=j then slopeSize R N*K else 0,
    ⟨fun z hz => (hj z hz).1,fun i j => add_nonneg (mul_nonneg (he i j) (sq_nonneg _)) (by split <;> positivity), fun z hz => (hj z (fun i => (hz i).le)).2.2⟩,
    fun z hz => (hj z hz).2.1,density_rows hp cut₀.bonds hH hscale (by positivity)⟩
end
