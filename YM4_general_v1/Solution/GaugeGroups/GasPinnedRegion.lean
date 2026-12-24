import Solution.GaugeGroups.PinnedTransfer  import Solution.GaugeGroups.DeepVariation
/-! For the pinned comparison the coarse field is cold on the full torus. Apply the regional Hessian bound there with the enlarged cutoff. No divisibility of the coarse period is needed. -/  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages  open GaugeGroup Construction SimpleModel TorusFields TopLevelSites RG.StepSetup  open LastChart (field)  open scoped Classical  variable [GaugeGroup] {T : RenormalizationStepParameters.ParameterAssignment}  set_option linter.concreteInstances false
theorem RegionEstimates.whole_hessian (H : RegionEstimates T) (h : normalizedDatum.IsSimple) (hT : T.Admissible) {R : RG.StepSetup (toSimpleModel h)} {l : ℝ} (he : R.params = T.stepParameters l) (hp : R.params.Admissible) {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n) {V : (toSimpleModel h).Links n} (hv : RG.IsCold (toSimpleModel h) (9/8*R.params.threshold) V) : let F := torusFrame R.params.side R.depth n; HasCoerciveHessian R.params.coupling T.lam T.ρA T.σA (cellsOfSites F (Finset.univ : Finset (TorusSite n))) (field h F F.top V) := by
  intro F; have ext : ∀ i, F.extent i = n := fun _ => rfl; have hu : Construction.BlockAverages.IsOrthantRegular (cellsOfSites F (Finset.univ : Finset (TorusSite n))) 1024 := by rw [cellsOfSites_univ ext]; exact isOrthantRegular_finiteCells (fun _ => NeZero.pos n) _
  have hc : IsCold (cellsOfSites F (Finset.univ : Finset (TorusSite n))) F.top
      (9/8*R.params.threshold) (field h F F.top V) := by
    let (i : Fin 4) : NeZero (F.period F.top i) := ⟨by rw [period_top_of_extent ext]; exact NeZero.ne n⟩; exact LastChart.cold_on h ext (fun q hq => hv _ _ _ (Finset.mem_filter.mp hq).2.1)
  have ha : Construction.BlockAverages.IsAdmissibleAmbient F := .inr fun _ => (by decide : 64 ≤ 4096).trans (hp.n₀_ge.trans hn); rw [show R.params.coupling = T.coupling by rw [he]; rfl]
  exact (H F 1024 _ (show F.blockSide = T.side by change R.params.side = _; rw [he]; rfl) ha le_rfl hu _ _ (mul_pos (by norm_num) hp.σ_pos) (show 9/8*R.params.threshold ≤ T.σA by
    rw [he]
    exact (show 9/8*T.threshold ≤ 2*T.threshold by linarith only [hT.σ_pos]).trans hT.σ_le) hc).1
