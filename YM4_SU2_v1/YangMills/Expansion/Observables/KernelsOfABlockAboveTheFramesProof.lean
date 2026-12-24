import YangMills.Expansion.Coupling.HaarDensityAtTheLeastFieldHasKernelsProof
import YangMills.Expansion.Bounds.KernelsAtTheFramesBetweenProof
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation
open HaarDensityKernels in
theorem blockKernelBounds (hD : SummableBounds.interpolatedFrameDecayStatement)
    (hK : ChartEnergyKernelBound) (hB : CellEnergyKernelBound)
    (hgeo : CubicTorusCellGeometry) (hcov : BlocksCoverLowerLevel) : blockKernelBoundsStatement := by
  obtain ⟨Cz, hCz, hD⟩ := hD
  choose H hH₀ hH using exists_uniform_iteratedFDeriv_bound
  choose! C hCk hker using hK
  choose! C₁ hCk₁ hker₁ using hB
  choose! Cg hCg hsum using hgeo.exists_chordBondDecayBound
  let K (c : ColdChainParameters) (k : ℕ) := 16 ^ k * c.Kk k
  let Cb (c : ColdChainParameters) (L : ℕ) := Cg (c.κ₂ / 2) * (L : ℝ) ^ 4
  let B (A : ℝ → ℕ → ColdChainParameters → ℕ → ℝ) (T : StepParameters) :=
    FrameObservable.mixedKernelEnvelope (A T.a T.L T.chainParams) (K T.chainParams) (Cb T.chainParams T.L)
  let BH (T : StepParameters) := FrameObservable.mixedKernelEnvelope H (K T.chainParams) (Cb T.chainParams T.L)
  refine ⟨fun T l j => max (max 1 (BH T l j)) (max (B C T l j) (B C₁ T l j)),
    fun _ _ _ => lt_max_of_lt_left (lt_max_of_lt_left one_pos), ?_⟩
  apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp hD, stepParameters_eventually_kernel_bounds
    (fun a L c _ => displacedFrameThreshold (Cz a L c) L c.σA)] with T gD hp
  obtain ⟨ho, hL40, _, hn, _, hκδ₁, hκκ₂, _, hw⟩ := hp
  have hL := ho.odd_L; have hc := ho.chain_admissible
  have hσ := hw (displacedFrameThreshold_pos (hCz _ _ _) hL hc.positivity.2.2.2.1)
  rintro x t F V s η hx ⟨hFL, hFt, n, hside, hn₀⟩ hV hs hs' hη l j b u c X hl hu hX
  have hF' : IsCubicTopTorus T.L t T.n₀ F := ⟨hFL, hFt, n, hside, hn₀⟩
  have hchain : IsBlockTorus T.L F := ⟨hFL, n, hn.trans hn₀, hside⟩
  set fr : F.Site F.depth × Fin 4 → F.GaugeField F.top → imaginaryQuaternions :=
    fun d => interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) d with hfr
  have hframe := fun d hd => gD x t F V s hx hF' hV hs hs' d hd
  have hsmall := admissibleChartPoint_add_stepCoordinates T V (fun d => fr d V) η
    (hCz T.a T.L T.chainParams) hL hc ho.σ_pos hσ hcov hchain hV hη (fun d hd => (hframe d hd).1)
  have hana := fun d hd => (hframe d hd).2.1; have hdec := fun d hd => (hframe d hd).2.2
  obtain ⟨-, -, -, hδ₂, hκδ, -, -, hKk⟩ := hc.classical.1
  have hκ₂ : 0 < T.chainParams.κ₂ := by nlinarith
  have hhalf := half_pos hκ₂; have hCb : 0 ≤ Cb T.chainParams T.L := mul_nonneg (hCg _ hhalf).le (by positivity)
  have hK0 (k) : 0 ≤ K T.chainParams k := mul_nonneg (by positivity) (hKk k).le
  have hodd : Odd F.blockSide := hFL ▸ hL
  have hpos : ∀ i, 0 < F.extent i := fun i => by rw [hside i]; omega
  have hchart (d : F.Site F.depth × Fin 4) := (hcov.mem_chordBonds_iff hodd hpos d).2
  have hsum' (z : F.Cell) : ∑ β : FrameChordBond F,
      Real.exp (-(T.chainParams.κ₂ / 2 * cellSupDist (enclosingCell β.1.1) z)) ≤ Cb T.chainParams T.L := by
    simpa only [hFL, Cb] using hsum _ hhalf F hodd hchain.2 z
  -- The total energy needs two bottom derivatives. The local terms need only one derivative in all.
  refine ⟨fun hl₂ => ?_, ?_, fun b₀ => ?_⟩
  · let diameter {k : ℕ} (z : Fin k → F.Cell) : ℕ :=
      Finset.univ.sup fun i => Finset.univ.sup fun j => cellSupDist (z i) (z j)
    have hp {k : ℕ} (z : Fin k → F.Cell) (x : F.Cell) (hx : x ∈ (∅ : Finset F.Cell) ∨ ∃ i, z i = x) (y : F.Cell)
        (hy : y ∈ (∅ : Finset F.Cell) ∨ ∃ i, z i = y) : cellSupDist x y ≤ 1 * diameter z := by
      obtain ⟨i, rfl⟩ := hx.resolve_left (Finset.notMem_empty _)
      obtain ⟨j, rfl⟩ := hy.resolve_left (Finset.notMem_empty _); rw [one_mul]
      exact (Finset.le_sup (f := fun j' => cellSupDist (z i) (z j')) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i' => Finset.univ.sup fun j' => cellSupDist (z i') (z j')) (Finset.mem_univ i))
    have hcore := FrameObservable.jointMixedDeriv_le (chartedEnergy T.a)
      (fun _ _ W h => by unfold chartedEnergy; rw [_root_.YangMills.Construction.SummableBoundsOfTheFlow.chartedField_congr W h])
      fr V η b u c X hchart hana (K := K T.chainParams) (Ck := C T.a T.L T.chainParams)
      (κ₂ := T.chainParams.κ₂) (δ₁ := T.chainParams.δ₁) (r₀ := T.chainParams.δ₂) (Cb := Cb T.chainParams T.L)
      ∅ 1 2 (@diameter) hK0
      hκ₂.le hdec hu hX (fun k => (hCk _ _ _ ho.one_le_a hL hL40 hc k).le)
      (fun k q => by
        have := hker _ _ _ ho.one_le_a hL hL40 hc F _ V hchain hsmall k q
        exact ⟨this.1, fun h2 hq => this.2 h2 hq⟩)
      hCb hsum' hp (Or.inl hl₂) hδ₂.le
      (by rw [Nat.cast_one, one_mul]; nlinarith [hc.inequalities.2.1]) (by nlinarith)
    simp only [Finset.empty_union] at hcore; refine ⟨hcore.1, hcore.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hκ0 := ho.κ_pos; have hr₀ : (0 : ℝ) ≤ 2 ^ 7 * T.κ := by positivity
  have hr₁ : 2 * (2 ^ 7 * T.κ) ≤ T.chainParams.δ₁ := by nlinarith
  have hr₂ : 4 * (2 ^ 7 * T.κ) ≤ T.chainParams.κ₂ := by nlinarith
  let reach (Y : F.Cell) {k : ℕ} (z : Fin k → F.Cell) : ℕ := Finset.univ.sup fun i => cellSupDist Y (z i)
  have hpair (Y : F.Cell) {k : ℕ} (z : Fin k → F.Cell) (a : F.Cell) (ha : a ∈ ({Y} : Finset F.Cell) ∨ ∃ i, z i = a)
    (b : F.Cell) (hb : b ∈ ({Y} : Finset F.Cell) ∨ ∃ i, z i = b) : cellSupDist a b ≤ 2 * reach Y z := by
    have hd (v : F.Cell) (hv : v ∈ ({Y} : Finset F.Cell) ∨ ∃ i, z i = v) : cellSupDist Y v ≤ reach Y z := by
      rcases hv with hv | ⟨i, rfl⟩
      · rw [Finset.mem_singleton.mp hv, BlockLines.cellSupDist_self]; exact Nat.zero_le _
      · exact Finset.le_sup (f := fun i => cellSupDist Y (z i)) (Finset.mem_univ i)
    have h := BlockLines.cellSupDist_le_add a Y b; rw [BlockLines.cellSupDist_comm a Y] at h
    exact h.trans ((Nat.add_le_add (hd a ha) (hd b hb)).trans_eq (two_mul _).symm)
  · intro Y
    have hcore := FrameObservable.jointMixedDeriv_le (fun w V' => cellEnergyShare T.a Y w V')
      (fun w w' V' h => show cellEnergyShare T.a Y w V' = cellEnergyShare T.a Y w' V' by
        unfold cellEnergyShare
        rw [_root_.YangMills.Construction.SummableBoundsOfTheFlow.chartedField_congr V' h]) fr V η b u c X hchart hana (K := K T.chainParams) (Ck := C₁ T.a T.L T.chainParams)
      (κ₂ := T.chainParams.κ₂) (δ₁ := T.chainParams.δ₁) (r₀ := 2 ^ 7 * T.κ) (Cb := Cb T.chainParams T.L)
      {Y} 2 1 (@reach Y) hK0 hκ₂.le hdec hu hX (fun k => (hCk₁ _ _ _ ho.one_le_a hL hL40 hc k).le)
      (fun k q => by
        have := hker₁ _ _ _ ho.one_le_a hL hL40 hc F _ V hchain hsmall Y k q
        exact ⟨this.1, fun h2 hq => this.2 h2 hq⟩)
      hCb hsum' (@hpair Y)
      (Or.inr ⟨le_rfl, hl⟩) hr₀ (by simpa using hr₁) hr₂
    refine ⟨hcore.1, hcore.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  · let y := enclosingCell b₀.1.1
    have hw : ‖fr b₀.1 V + stepCoordinates η b₀.1.1 b₀.1.2‖ ≤ 1 := by
      have hLr : (1 : ℝ) ≤ T.L := by exact_mod_cast hL.pos
      exact (hsmall.coord_small b₀.1 b₀.2).trans (div_le_self zero_le_one (by linarith))
    have hpair {k : ℕ} (z : Fin k → F.Cell) (p : F.Cell) (hp : p ∈ ({y} : Finset F.Cell) ∨ ∃ i, z i = p) (q : F.Cell)
        (hq : q ∈ ({y} : Finset F.Cell) ∨ ∃ i, z i = q) : cellSupDist p q ≤ 1 * spanRadius y z := by
      rw [one_mul, spanRadius]; apply cellSupDist_le_cellSetDiameter
      · simpa using hp
      · simpa using hq
    let r := 2 ^ 8 * T.κ
    have hcore := FrameObservable.jointMixedDeriv_le (fun w _ => haarLogRatio (w b₀.1.1 b₀.1.2))
      (fun w w' W he => congrArg haarLogRatio (he _ _ ((hcov.mem_chordBonds_iff hodd hpos b₀.1).1 b₀.2)))
      fr V η b u c X hchart hana (K := K T.chainParams) (Ck := H)
      (κ₂ := T.chainParams.κ₂) (δ₁ := r) (r₀ := r) (Cb := Cb T.chainParams T.L)
      {y} 1 1 (fun {_} z => spanRadius y z) hK0 hκ₂.le hdec hu hX hH₀
      (fun k q => by
        have hz' := local_kernel b₀ (fun z i => fr (z, i) V + stepCoordinates η z i) V hw q
          r (H k) (hH₀ k) (hH k k le_rfl _ hw)
        exact ⟨hz'.1, fun _ => hz'.2⟩)
      hCb hsum' hpair
      (Or.inr ⟨le_rfl, hl⟩) (by unfold r; positivity [ho.κ_pos]) (by simp) (by unfold r; linarith)
    exact ⟨hcore.1, hcore.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)⟩
end YangMills.Construction.ResponseInTheExpansion
