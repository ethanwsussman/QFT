import Solution.BlockAverages.AxisProfile
noncomputable section  namespace YangMills.GaugeGroups  open Construction TorusFields TorusContours GaugeDatum Filter Topology  namespace GaugeDatum
theorem projectedLink_toSpace (D : GaugeDatum) (g : D.G) : D.projectedLink (D.toSpace g) = g := by have hu : D.toSpace g ∈ D.groupSet := ⟨g,rfl⟩; apply ExponentialLocalCharts.toSpace_injective; rw [toSpace_projectedLink]; apply Eq.symm; apply (norm_sub_eq_distToGroup_iff (show D.distToGroup (D.toSpace g) < D.reach by rw [distToGroup, Metric.infDist_zero_of_mem hu]; exact D.reach_pos) hu).mp; rw [sub_self, norm_zero, distToGroup, Metric.infDist_zero_of_mem hu]
theorem projectedLink_one (D : GaugeDatum) : D.projectedLink 1 = 1 := D.projectedLink_toSpace 1
end GaugeDatum  namespace SimpleModel  variable (S : SimpleModel) {n L : ℕ}
abbrev BondField (m : ℕ) := TorusBond m → S.D.G
def fieldMean (L : ℕ) (X : S.BondField (n*L)) (c : TorusBond n) := S.plainMean L (fun z i => X (z,i)) c
/-- The discrepancy between the prescribed next reference and the projected contour mean of the current reference. -/ def referenceDefect (L : ℕ) (R : S.BondField (n*L)) (T : S.BondField n) (c : TorusBond n) := T c * (S.D.projectedLink (S.fieldMean L R c))⁻¹
variable (R : S.BondField (n*L)) (T : S.BondField n) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {r : WithTop ℕ∞} {z : A} {X : A → S.BondField (n*L)}
theorem fieldMean_smooth (hX : ∀ b, ContDiffAt ℝ r (fun t => S.D.toSpace (X t b)) z) (c : TorusBond n) : ContDiffAt ℝ r (fun t => S.fieldMean L (X t) c) z := ContDiffAt.sum fun e _ => (S.D.orientedTransport_smooth X hX (contourWord L c.1 c.2 e)).const_smul (contourWeight L)
