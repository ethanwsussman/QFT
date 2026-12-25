import Solution.Ultraviolet.RectangularTori.WilsonPressure  import Solution.Continuum.ReflectionPositivity.PhysicalCut
set_option autoImplicit false  noncomputable section  open MeasureTheory  namespace YangMills.GaugeGroups.SimpleModel  open GaugeGroup (G Mat re toDatumGroup haar measurable_toDatumGroup_symm map_toDatumGroup_symm_haar)  open IndependenceOfTheSide.NearbyLattices  variable (S : SimpleModel)
/-- Normalizing the datum preserves its subgroup and the topology on that subgroup. -/ private def linkEquiv : letI := S.gaugeGroup; S.D.G ≃ₜ* G := by letI := S.gaugeGroup; exact toDatumGroup.symm
/-- Apply the subgroup embedding separately at every directed link. -/
def rectEquiv (s : WilsonRectangle.Shape) : letI := S.gaugeGroup
    WilsonRectangle.Field S s ≃ᵐ RectangularWilson.Field s := by
  letI := S.gaugeGroup; exact MeasurableEquiv.piCongrRight fun _ : WilsonRectangle.Site s => MeasurableEquiv.piCongrRight fun _ : Fin 4 => S.linkEquiv.toHomeomorph.toMeasurableEquiv
/-- The normalized trace and the orientation of all four links agree. -/
theorem rectEnergy_eq (s : WilsonRectangle.Shape) (W : WilsonRectangle.Field S s) (p : WilsonRectangle.Plaquette s) : letI := S.gaugeGroup
    WilsonRectangle.energy S s W p = RectangularWilson.energy s (S.rectEquiv s W) p := by
  letI := S.gaugeGroup; have htr (u : S.D.G) : S.model.normalizedRealTrace u = re (S.linkEquiv u : Mat) := by rw [RectangularWilson.re_matrix_trace]; exact show (S.D.toMatrix (S.D.toSpace u)).trace.re / (S.D.d : ℝ) = (S.D.d : ℝ)⁻¹ * (S.D.toMatrix (S.D.toSpace u)).trace.re by rw [div_eq_inv_mul]
  unfold WilsonRectangle.energy RectangularWilson.energy; rw [(show RectangularWilson.hol s (S.rectEquiv s W) p = S.linkEquiv (WilsonRectangle.hol S s W p) by
    unfold WilsonRectangle.hol
    simp only [map_mul, map_inv] <;> rfl), htr]
theorem rectHaar_eq (s : WilsonRectangle.Shape) [∀ i, NeZero (s i)] : letI := S.gaugeGroup; (WilsonRectangle.fieldHaar S s).map (S.rectEquiv s) = RectangularWilson.fieldHaar s := by
  letI := S.gaugeGroup; exact (show (WilsonRectangle.fieldHaar S s).map (S.rectEquiv s) = RectangularWilson.fieldHaar s by have he : MeasurePreserving S.linkEquiv S.D.haar haar := ⟨measurable_toDatumGroup_symm, map_toDatumGroup_symm_haar⟩; have h₁ := measurePreserving_pi (fun _ : Fin 4 => S.D.haar) (fun _ => haar) (fun _ => he); exact (measurePreserving_pi (fun _ : WilsonRectangle.Site s => Measure.pi fun _ : Fin 4 => S.D.haar) (fun _ => Measure.pi fun _ : Fin 4 => haar) (fun _ => h₁)).map_eq)
theorem rectAction_eq (s : WilsonRectangle.Shape) [∀ i, NeZero (s i)] : letI := S.gaugeGroup; ∀ W : WilsonRectangle.Field S s, RectangularWilson.action s (S.rectEquiv s W) = WilsonRectangle.action S s W := by
  letI := S.gaugeGroup; exact (fun (W : WilsonRectangle.Field S s) => show RectangularWilson.action s (S.rectEquiv s W) = WilsonRectangle.action S s W by unfold RectangularWilson.action WilsonRectangle.action; exact Finset.sum_congr rfl fun p _ => (S.rectEnergy_eq s W p).symm)
theorem rectPartition_eq (s : WilsonRectangle.Shape) [∀ i, NeZero (s i)] (β : ℝ) : letI := S.gaugeGroup
    RectangularWilson.partition s β = WilsonRectangle.partition S s β := by
  letI := S.gaugeGroup; change RectangularWilson.partition s β = WilsonRectangle.partition S s β; unfold RectangularWilson.partition WilsonRectangle.partition; rw [← S.rectHaar_eq s, (S.rectEquiv s).measurableEmbedding.integral_map]; refine integral_congr_ae (.of_forall fun W => ?_); unfold RectangularWilson.weight WilsonRectangle.weight; exact congrArg (fun a => Real.exp (-β * a)) (S.rectAction_eq s W)
end YangMills.GaugeGroups.SimpleModel  namespace YangMills.GaugeGroups.WilsonRectangle  variable (M : SimpleModel)
/-- At fixed positive transverse periods, log partition per time step decreases under any increase of the positive integer time period. -/ theorem coordinate_log_partition (s t : Shape) [∀ j, NeZero (s j)] [∀ j, NeZero (t j)] (μ : Fin 4) (hrest : ∀ j, j ≠ μ → s j = t j) (hnm : s μ ≤ t μ) {β : ℝ} (hβ : 0 ≤ β) : Real.log (partition M t β) / (t μ : ℝ) ≤ Real.log (partition M s β) / (s μ : ℝ) := by letI := M.gaugeGroup; rw [← M.rectPartition_eq t, ← M.rectPartition_eq s]; exact IndependenceOfTheSide.NearbyLattices.WilsonPressure.log_comparison s t μ hrest hnm hβ
def volume (s : Shape) : ℕ := ∏ i, s i
def cube (N : ℕ) : Shape := fun _ => N
instance {N : ℕ} [NeZero N] (j : Fin 4) : NeZero (cube N j) := by unfold cube; infer_instance
def pressure (β : ℝ) (s : Shape) [∀ j, NeZero (s j)] : ℝ := Real.log (partition M s β) / (volume s : ℝ)
theorem coordinate_pressure (s t : Shape) [∀ j, NeZero (s j)] [∀ j, NeZero (t j)] (μ : Fin 4) (hrest : ∀ j, j ≠ μ → s j = t j) (hnm : s μ ≤ t μ) {β : ℝ} (hβ : 0 ≤ β) : pressure M β t ≤ pressure M β s := by
  let A : ℕ := ∏ j : TransverseAxis μ, s j; obtain ⟨hA, hs⟩ := (Nat.cast_nonneg _ : 0 ≤ (A : ℝ)), (show volume s = s μ * A from Fintype.prod_eq_mul_prod_subtype_ne s μ)
  simpa only [pressure, hs, (show volume t = t μ * A by
    rw [volume, Fintype.prod_eq_mul_prod_subtype_ne t μ]; congr 1
    exact Finset.prod_congr rfl fun j _ => (hrest j j.property).symm), Nat.cast_mul, div_div] using (div_le_div_of_nonneg_right (coordinate_log_partition M s t μ hrest hnm hβ) hA)
/-- Coordinatewise comparison without any parity or divisibility restriction. -/ theorem pressure_antitone {s t : Shape} [∀ j, NeZero (s j)] [∀ j, NeZero (t j)] {β : ℝ} (hβ : 0 ≤ β) (hst : s ≤ t) : pressure M β t ≤ pressure M β s := by
  let path (k : ℕ) : Shape := fun j => if j.val < k then t j else s j
  let _ (k : ℕ) : ∀ j, NeZero (path k j) := fun j => by unfold path; split <;> infer_instance
  have step (k : ℕ) (hk : k < 4) : pressure M β (path (k+1)) ≤ pressure M β (path k) := by
    let j : Fin 4 := ⟨k, hk⟩; apply coordinate_pressure M (path k) (path (k+1)) j _ _ hβ
    · intro a ha; have hne : a.val ≠ k := fun h => ha (Fin.ext h)
      simp only [path,show a.val < k+1 ↔ a.val < k by omega]
    · simpa [path, j] using hst (⟨k,hk⟩ : Fin 4)
  have hh := (step 3 (by decide)).trans ((step 2 (by decide)).trans ((step 1 (by decide)).trans (step 0 (by decide))))
  simpa only [(show path 0 = s by funext j; simp [path]), (show path (3+1) = t by funext j; simp [path, j.isLt])] using hh
/-- After normalization by the smallest cube's pressure, the partition of any intermediate rectangle lies between the two normalized cube values. -/ theorem normalized_partition_sandwich {u v : ℕ} [NeZero u] [NeZero v] {s : Shape} [∀ j, NeZero (s j)] {β : ℝ} (hβ : 0 ≤ β) (hus : cube u ≤ s) (hsv : s ≤ cube v) : let p := pressure M β (cube u); let Z := fun (t : Shape) [∀ j, NeZero (t j)] => Real.exp (Real.log (partition M t β) - p * (volume t : ℝ)); Z (cube v) ≤ Z s ∧ Z s ≤ 1 := by
  obtain ⟨hsup, hinf, hs⟩ := pressure_antitone M hβ hus, pressure_antitone M hβ hsv, (show (0 : ℝ) < volume s from Nat.cast_pos.mpr (Finset.prod_pos fun j _ => NeZero.pos (s j))); have hsv' : (volume s : ℝ) ≤ (volume (cube v) : ℝ) := Nat.cast_le.mpr (Finset.prod_le_prod fun i _ => hsv i); obtain ⟨hv, hsa⟩ := hs.trans_le hsv', (show pressure M β s * (volume s : ℝ) = Real.log (partition M s β) from div_mul_cancel₀ _ hs.ne'); have hva : pressure M β (cube v) * (volume (cube v) : ℝ) = Real.log (partition M (cube v) β) := div_mul_cancel₀ _ hv.ne'; obtain ⟨hprod, hp⟩ := mul_le_mul (sub_le_sub_left hinf (pressure M β (cube u))) hsv' hs.le (sub_nonneg.mpr (hinf.trans hsup)), mul_le_mul_of_nonneg_right hsup hs.le; rw [sub_mul, hsa, sub_mul, hva] at hprod; rw [hsa] at hp; dsimp only; exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_one_iff.mpr (sub_nonpos.mpr hp)⟩
