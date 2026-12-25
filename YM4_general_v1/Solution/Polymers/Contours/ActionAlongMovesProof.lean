import Solution.Minimizers.Chains.NearlyFlatPairingProof  import Solution.Polymers.Contours.ImageStateKeepsTranslationsProof  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.LevelAction  open BlockAverages hiding unitStep gaugeTransform  open TorusFields TorusChain ColdChain  variable {n k : ℕ} [NeZero n]
theorem contDiff_weighted_sum (P : Finset (TorusPlaquette n)) (w : TorusPlaquette n → ℝ) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) : ContDiff ℝ ⊤ fun σ : Fin k → ℝ => ∑ p ∈ P, w p * plaquetteEnergy (perturb c Xs σ W) p.1 p.2.1 p.2.2 := ContDiff.sum fun p _ => contDiff_const.mul (contDiff_perturbedPlaquetteEnergy c Xs W p)
theorem torusFrame_period_top (L t n : ℕ) (i : Fin 4) : (torusFrame L t n).period (torusFrame L t n).top i = n := by simp [torusFrame, BlockFrame.period]
local instance torusFrame_period_neZero (L t n : ℕ) [NeZero L] [NeZero n] (j : ℕ) (i : Fin 4) : NeZero ((torusFrame L t n).period j i) := ⟨by
    show n * L ^ _ ≠ 0
    exact mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne L))⟩
/-- For the Maxwell step, only regularity of the total action is needed. At positive depth it follows from analyticity of the minimizing action. -/ theorem levelEstimates {a δ lam ρ σA cg : ℝ} {L : ℕ} {N : ℕ → ℝ} (hL : Odd L) (hc : ColdChainConstants a δ L lam ρ σA cg N) (t : ℕ) (hn : 64 ≤ n) {X : Finset (TorusSite n)} {W : TorusField n} (hreg : IsRegularRegion X 1024) (hcold : IsColdOn σA X W) (hfull : ∀ z, z ∈ X) : ContDiffThreeAt (actionAtLevel a L t X) W := by
  obtain ⟨_, _, _, _, _, hσ, _, _, hch⟩ := hc
  cases t with
  | zero =>
    have hw : actionAtLevel a L 0 X = fun W' => ∑ p ∈ plaquettesIn X, (fun _ => (1 : ℝ)) p * plaquetteEnergy W' p.1 p.2.1 p.2.2 := funext fun W' => by simp only [one_mul]; rfl
    intro k c Xs; exact hw.symm ▸ ((contDiff_weighted_sum (plaquettesIn X) (fun _ => (1 : ℝ)) c Xs W).of_le le_top).contDiffAt
  | succ t =>
    haveI : NeZero L := ⟨hL.pos.ne'⟩; have hp := torusFrame_period_top L t n; have hamb : IsAdmissibleAmbient (torusFrame L t n) := Or.inr fun _ => hn
    obtain ⟨-, -, H3, -⟩ := hch (torusFrame L t n) 1024 (cellsOfSites (torusFrame L t n) X) rfl hamb le_rfl (isOrthantRegular_of_isRegularRegion hp hreg) ⟨⟨n,hn,fun _ => rfl⟩,fun z => (TopLevelSites.mem_cellsOfSites_iff (F:=torusFrame L t n) (n:=n) (fun _ => rfl)).mpr (hfull _)⟩ σA _
      hσ le_rfl (isCold_of_isColdOn (F := torusFrame L t n) hp hcold)
    exact contDiffThreeAt_of_isBondAnalyticAt hp H3.1
