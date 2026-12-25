import Solution.Renormalization.Conditioning.GasPinnedClosure
/-! For the actual mirror law it suffices to compare the logarithmic shares of live fibres. The torus normalization is left outside the product, so it cancels also in comparisons of different periods. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  open MeasureTheory Construction TorusFields TorusLumps ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal  section
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] [MeasurableSpace S.D.traceLieAlgebra] [BorelSpace S.D.traceLieAlgebra] {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {u v : Record R n} {Y : TorusSite n} {k : ℕ} (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) {vol : ℝ} (hvol : 0 < vol) (hchart : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp))
def Admitted (u : Record R n) := IsCold S (9/8*R.params.threshold) u.1 ∧ u.2.1 ∈ R.allowed ∅ ∧ labels u.2.1 u.2.2 ≠ 0
def Positive (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (u : Record R n) := Admitted u ∧ coefficient hp hc u.1 u.2.2 ≠ 0
def factor (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (vol a : ℝ) (U : S.Links n) (q : R.Draw n) (Y : TorusSite n) := marksAt hp hc (U,q) Y * ENNReal.ofReal (Real.exp (piece hp U q.2 vol a Y))
include hL hn hR hvol hchart in
theorem factor_product (hc : IsCutoff R.ballRadius R.barrierFn) (a : ℝ) (hu : Positive hp hc u) (hV : R.validCentre (mirrorFrames hp) u.1) : thermal (mirrorMarks hp hc) u.1 u.2.1 u.2.2 = ENNReal.ofReal (R.functional (n*R.params.side) 1) * ∏ Y, factor hp hc vol a u.1 u.2 Y := by
  rw [product hL hn hR hu.1.2.2 hV hvol hchart hc a]
  simp only [factor,Finset.prod_mul_distrib,prod_marksAt,coefficient,ite_eq_left (show IsHullState S R.params R.range (point hp u.1 u.2.2 1 0) u.2.1.2 by
    by_contra he
    exact hu.2 (ite_eq_right he)),mul_assoc]
def factors (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (a : ℝ) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) (hvol : 0 < vol) (hchart : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp)) (hv : ∀ U : S.Links n, IsCold S (9/8*R.params.threshold) U → R.validCentre (mirrorFrames hp) U) (h : ∀ Y k, R.range ≤ k → k < n/2 → ∀ p q : Record R n, Positive hp hc p → Positive hp hc q → Near Y k p q → factor hp hc vol a p.1 p.2 Y ≤ ENNReal.ofReal (Real.exp (Real.exp (-(7*R.params.rt/64)*k))) * factor hp hc vol a q.1 q.2 Y) :
    FibreFactors (mirrorMarks hp hc) n where
  factor := factor hp hc vol a
  support := fun U q => Positive hp hc (U,q)
  weight := fun U q hu => factor_product (u:=(U,q)) hL hn hR hvol hchart hc a hu (hv U hu.1.1)
  near := fun U V q v hu hw Y k hk hs he => h Y k hk hs (U,q) (V,v) hu hw he
end  /-! Positivity and finiteness in the original marked coordinates. -/  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {U : S.Links n} {q : R.Draw n} (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) (hv : R.validCentre (mirrorFrames hp) U)
local notation "κ" => mirrorMarks hp hc
local notation "C" => coefficient hp hc U (Sigma.snd q)
include hL hn hR hv
theorem fibre_positive_iff : 0 < fibre (κ) U q.1 q.2 ↔ labels q.1 q.2 ≠ 0 ∧ C ≠ 0 := by
  let : MeasurableSpace S.D.traceLieAlgebra := borel _; let : BorelSpace S.D.traceLieAlgebra := ⟨rfl⟩; obtain ⟨vol,ht,hvol⟩ := S.D.chartMeasure_map; rw [fibre_eq hp hL.le hn hR]
  open Classical in refine if h : labels q.1 q.2 = 0 then (by simp [fixed,h]) else ?_
  rw [← thermal_pos_iff hL hn hR h hv ht hvol hc]; exact ⟨fun he => ⟨h,pos_iff_ne_zero.mpr (right_ne_zero_of_mul he.ne')⟩, fun he => pos_iff_ne_zero.mpr (mul_ne_zero (fixed_positive hp hn hR U h).ne' he.2.ne')⟩
