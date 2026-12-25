import Solution.Ultraviolet.MarkedExpansions.UVCompactWalks  import Solution.Continuum.ReflectionPositivity.BoundaryWords
namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction Blocking  open Construction.TorusFields (TorusSite TorusPlaquette TorusIsometry faceValue_of_transports sum_plaquettes_mapPlaquette plaquettesIn)  variable {S : SimpleModel} {n : ℕ} {g : TorusIsometry}
theorem plaquetteEnergy_of_transports {U U' : S.Links n} (h : Transports S g U U') (x : TorusSite n) (μ ν : Fin 4) : plaquetteEnergy S U x μ ν = plaquetteEnergy S U' (g.imageCorner x μ ν) (g.imageAxis μ) (g.imageAxis ν) := faceValue_of_transports (H := S.D.G) S.model.normalizedRealTrace S.trace_inv S.trace_cyclic (g := g) (U := U) (U' := U') h x μ ν
theorem plaquetteEnergy_symm (U : S.Links n) (y : TorusSite n) (a b : Fin 4) : plaquetteEnergy S U y a b = plaquetteEnergy S U y b a := by unfold plaquetteEnergy; rw [(show holonomy S U y b a = (holonomy S U y a b)⁻¹ by simp only [holonomy, mul_inv_rev, inv_inv, mul_assoc])]; exact congrArg (fun r : ℝ => 1 - r) (S.trace_inv (holonomy S U y a b)).symm
theorem plaquetteEnergy_mapPlaquette {U U' : S.Links n} (h : Transports S g U U') (p : TorusPlaquette n) : plaquetteEnergy S U' (g.mapPlaquette p).1 (g.mapPlaquette p).2.1 (g.mapPlaquette p).2.2 = plaquetteEnergy S U p.1 p.2.1 p.2.2 := by obtain ⟨x, μ, ν⟩ := p; rw [plaquetteEnergy_of_transports h x μ ν]; unfold TorusFields.TorusIsometry.mapPlaquette; simp only; split_ifs; · { rfl }; · { exact plaquetteEnergy_symm (S := S) _ _ _ _ }
theorem wilsonAction_of_transports [NeZero n] {U U' : S.Links n} (h : Transports S g U U') : wilsonAction S Finset.univ U' = wilsonAction S Finset.univ U := sum_plaquettes_mapPlaquette g _ _ fun p _ => plaquetteEnergy_mapPlaquette h p
theorem wilsonAction_eq (S : SimpleModel) [NeZero n] (W : S.Links n) : wilsonAction S Finset.univ W = Wilson.action S.model W := by unfold wilsonAction; rw [Finset.sum_subtype _ (p := fun P => P.2.1 < P.2.2) (fun p => by simp [plaquettesIn])]; rfl
theorem bare_eq (S : SimpleModel) [NeZero n] (β : ℝ) (W : S.Links n) : extend (bare S β) n W = Real.exp (-β * wilsonAction S Finset.univ W) := by rw [wilsonAction_eq]; exact extend_apply (bare S β) n W
theorem minimalAction_nonneg {a : ℝ} (ha : 0 ≤ a) {F : BlockAverages.BlockFrame} (A : Finset F.Cell) (j : ℕ) (W : gaugeFieldOn S F j) : 0 ≤ minimalAction S a A j W := by
  induction j with
  | zero => exact Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (S.trace_le_one _)
  | succ j ih => rw [minimalAction]; exact le_ciInf fun U => add_nonneg (ih U) (mul_nonneg ha (Finset.sum_nonneg fun c _ => GaugeDatum.supportGap_nonneg _ ⟨W c.1 c.2, rfl⟩))
theorem actionAtLevel_nonneg [NeZero n] {a : ℝ} (ha : 0 ≤ a) (L t : ℕ) (A : Finset (TorusSite n)) (W : S.Links n) : 0 ≤ actionAtLevel S a L t A W := by
  cases t with
  | zero => rw [actionAtLevel]; exact Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (S.trace_le_one _)
  | succ j => rw [actionAtLevel]; exact minimalAction_nonneg ha _ _ _
