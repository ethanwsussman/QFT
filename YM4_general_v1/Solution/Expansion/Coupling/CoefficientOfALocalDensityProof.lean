import Solution.Minimizers.AxialLadder  import Solution.Polymers.Contours.TheFlowIsTheLawOfTheChain  import Solution.Response.Coupling.LogarithmOfTheChain  import Solution.Response.Bounds.OneNumberOfOneTotalProof  set_option autoImplicit false
set_option linter.unusedSectionVars false  set_option linter.unusedSimpArgs false  set_option linter.deprecated false  set_option linter.style.haveILetI false  set_option linter.unusedVariables false  set_option linter.unnecessarySeqFocus false  noncomputable section  open scoped Topology Quaternion Classical  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.SlopeCoefficient YangMills.Construction.RunningCouplingSlope Filter  namespace YangMills.Construction.RunningCouplingSlope.LocalDensityCoefficient
section Calculus  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem secondDeriv_comp_clm {Ψ : F → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ 0) (L : E →L[ℝ] F) (u v : E) : fderiv ℝ (fderiv ℝ (Ψ ∘ L)) 0 u v = fderiv ℝ (fderiv ℝ Ψ) 0 (L u) (L v) := by simpa using (LineCalculus.second_fderiv_comp_clm (g := Ψ) L (x := 0) (by simpa using hΨ) u v)
theorem secondDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) 0) (u v : E) : fderiv ℝ (fderiv ℝ fun θ => ∑ i ∈ s, f i θ) 0 u v = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) 0 u v := by have h := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => T ![u, v]) (iteratedFDeriv_fun_sum_apply (n := 2) hf); simp only [ContinuousMultilinearMap.sum_apply, iteratedFDeriv_two_apply] at h; exact h
end Calculus
-- Group
def imaginaryJ : imaginaryQuaternions := ⟨⟨0, 0, 1, 0⟩, rfl⟩
def imaginaryK : imaginaryQuaternions := ⟨⟨0, 0, 0, 1⟩, rfl⟩
theorem imaginary_decomp (X : imaginaryQuaternions) : X = ((X : ℍ[ℝ]).imI) • quaternionI + ((X : ℍ[ℝ]).imJ) • imaginaryJ + ((X : ℍ[ℝ]).imK) • imaginaryK := by have h := BondMoves.LocalReparametrization.sum_imaginaryCoord_smul_basis X; rw [Fin.sum_univ_three] at h; exact h.symm
def conjAction (g : UnitQuaternion) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions := ColdStepAtMirrorFrames.adjointMap g
def unitOfNormSqOne (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) : UnitQuaternion := ⟨q, UnitQuaternions.mem_unitary_of_normSq_eq_one q hq⟩
def rotI : UnitQuaternion := unitOfNormSqOne ⟨0, 1, 0, 0⟩ (by norm_num [Quaternion.normSq_def'])
def rotDiag : UnitQuaternion := unitOfNormSqOne ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ (by norm_num [Quaternion.normSq_def'])
/-- Averaging over the half turn projects onto the first color. -/ theorem projI (X : imaginaryQuaternions) : X + conjAction rotI X = (2 * (X : ℍ[ℝ]).imI) • quaternionI := by
  have hx : (X : ℍ[ℝ]).re = 0 := X.2; apply Subtype.ext; change (X : ℍ[ℝ]) + (rotI : ℍ[ℝ]) * (X : ℍ[ℝ]) * star (rotI : ℍ[ℝ]) = (2 * (X : ℍ[ℝ]).imI) • (quaternionI : ℍ[ℝ])
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx] <;>
    simp [rotI, unitOfNormSqOne, quaternionI, hx] <;> ring
theorem cycle_colors (X : imaginaryQuaternions) : (conjAction rotDiag X : ℍ[ℝ]) = ⟨0, (X : ℍ[ℝ]).imK, (X : ℍ[ℝ]).imI, (X : ℍ[ℝ]).imJ⟩ := by
  have hx : (X : ℍ[ℝ]).re = 0 := X.2; change (rotDiag : ℍ[ℝ]) * (X : ℍ[ℝ]) * star (rotDiag : ℍ[ℝ]) = _
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx] <;>
    simp [rotDiag, unitOfNormSqOne, hx] <;> ring
theorem bilin_eq_inner_mul_of_conj_invariant (B : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions →ₗ[ℝ] ℝ) (hB : ∀ (g : UnitQuaternion) (X X' : imaginaryQuaternions), B (conjAction g X) (conjAction g X') = B X X') (X X' : imaginaryQuaternions) : B X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * B quaternionI quaternionI := by
  have hi (Y : imaginaryQuaternions) : B quaternionI Y = (Y : ℍ[ℝ]).imI * B quaternionI quaternionI := (by have he : conjAction rotI quaternionI = quaternionI := (by have h := projI quaternionI; change quaternionI + _ = ((2:ℝ) * 1) • quaternionI at h; rw [mul_one, two_smul] at h; exact add_left_cancel h); have h := congrArg (B quaternionI) (projI Y); rw [map_add, map_smul, smul_eq_mul, ← he, hB rotI quaternionI Y, he] at h; linarith); have hk (Y : imaginaryQuaternions) : B imaginaryK Y = (Y : ℍ[ℝ]).imK * B quaternionI quaternionI := (by rw [← hB rotDiag imaginaryK Y, (show conjAction rotDiag imaginaryK = quaternionI from Subtype.ext (cycle_colors imaginaryK)), hi, cycle_colors]); have hj : B imaginaryJ X' = (X' : ℍ[ℝ]).imJ * B quaternionI quaternionI := (by rw [← hB rotDiag imaginaryJ X', (show conjAction rotDiag imaginaryJ = imaginaryK from Subtype.ext (cycle_colors imaginaryJ)), hk, cycle_colors]); have hx : (X : ℍ[ℝ]).re = 0 := X.2
  conv_lhs => rw [imaginary_decomp X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hi X', hj, hk X', Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx]; ring
section Fields  variable {n : ℕ} [NeZero n]
def expOfCoords (θ : TorusBond n → imaginaryQuaternions) : TorusField n := fun x i => expUnit (θ (x, i))
def coordTotal (H : GaugeTotal) (n : ℕ) [NeZero n] (θ : TorusBond n → imaginaryQuaternions) : ℝ := H n (expOfCoords θ)
theorem perturb_trivialField_eq {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ) : perturb c X σ (trivialField n) = expOfCoords (BondMoves.directions c X σ) := funext fun x => funext fun i => by simp only [perturb, trivialField, expOfCoords, mul_one, BondMoves.directions_apply]
abbrev IsTwiceDiffAlongBonds (H : GaugeTotal) (n : ℕ) : Prop := ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 2 (fun σ : Fin k → ℝ => H n (perturb c X σ (trivialField n))) 0
theorem contDiffAt_expOfCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : TorusField n → E} {r : ℕ} (hs : ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ r (fun σ : Fin k → ℝ => g (perturb c X σ (trivialField n))) 0) : ContDiffAt ℝ r (g ∘ expOfCoords) 0 := BondMoves.contDiffAt_of_directions (order := r) fun k c X => by simpa only [Function.comp_def, perturb_trivialField_eq] using hs k c X
theorem contDiffAt_coordTotal {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n) : ContDiffAt ℝ 2 (coordTotal H n) 0 := contDiffAt_expOfCoords (g := H n) (r := 2) hs
def hessianCoords (H : GaugeTotal) (n : ℕ) [NeZero n] : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (coordTotal H n)) 0
theorem mixedDeriv_eq_hessianCoords {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n) (c c' : TorusBond n) (X X' : imaginaryQuaternions) : mixedDeriv (H n) (trivialField n) ![c, c'] ![X, X'] = hessianCoords H n (Pi.single c X) (Pi.single c' X') := by rw [mixedDeriv, iteratedFDeriv_two_apply]; simp only [perturb_trivialField_eq]; change fderiv ℝ (fderiv ℝ (coordTotal H n ∘ BondMoves.directions ![c, c'] ![X, X'])) 0 _ _ = _; rw [secondDeriv_comp_clm (contDiffAt_coordTotal hs), BondMoves.directions_single, BondMoves.directions_single]; rfl
theorem continuous_expOfCoords : Continuous (expOfCoords (n := n)) := continuous_pi fun x => continuous_pi fun i => TorusFields.continuous_expUnit.comp (continuous_apply (x, i))
theorem tendsto_expOfCoords : Tendsto (expOfCoords (n := n)) (𝓝 0) (𝓝 (trivialField n)) := by rw [show trivialField n = expOfCoords 0 from funext fun _ => funext fun _ => TorusFields.expUnit_zero.symm]; exact continuous_expOfCoords.tendsto 0
def coordConj (g : UnitQuaternion) : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) := ContinuousLinearMap.pi fun b => (LinearMap.toContinuousLinearMap (conjAction g)).comp (ContinuousLinearMap.proj b)
theorem coordConj_single (g : UnitQuaternion) (c : TorusBond n) (X : imaginaryQuaternions) : coordConj g (Pi.single c X) = Pi.single c (conjAction g X) := funext fun b => by rcases (open Classical in Decidable.em (b = c)) with rfl | h; · { simp [coordConj] }; · { simp [coordConj, Pi.single_apply, h] }
theorem gaugeTransform_expOfCoords (g : UnitQuaternion) (θ : TorusBond n → imaginaryQuaternions) : TorusFields.gaugeTransform (fun _ => g) (expOfCoords θ) = expOfCoords (coordConj g θ) := funext fun x => funext fun i => by simp only [TorusFields.gaugeTransform, expOfCoords, coordConj, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap']; exact (BlockAverages.expUnit_conjugation (g := g) (w := θ (x, i)) (w' := conjAction g (θ (x, i))) rfl).symm
theorem coordTotal_conj {H : GaugeTotal} (hg : ∀ g : UnitQuaternion, ∀ᶠ V in nhds (trivialField n),
      H n (gaugeTransform (fun _ => g) V) = H n V) (g : UnitQuaternion) : coordTotal H n ∘ coordConj g =ᶠ[𝓝 0] coordTotal H n := by
  filter_upwards [tendsto_expOfCoords.eventually (hg g)] with θ hθ; simp only [Function.comp, coordTotal]; rwa [← gaugeTransform_expOfCoords]
def bondPairForm (Q : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) →L[ℝ] ℝ) (c c' : TorusBond n) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X X' => Q (Pi.single c X) (Pi.single c' X')) (fun a b X' => by simp [Pi.single_add])
    (fun r a X' => by simp [Pi.single_smul])
    (fun X a b => by simp [Pi.single_add])
    (fun r X a => by simp [Pi.single_smul])
theorem hessianAtTrivial_eq_inner_mul_of_constantGauge {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n) (hg : ∀ g : UnitQuaternion, ∀ᶠ V in nhds (trivialField n), H n (gaugeTransform (fun _ => g) V) = H n V)
    (c c' : TorusBond n) (X X' : imaginaryQuaternions) : hessianAtTrivial H n c c' X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * hessianAtTrivial H n c c' quaternionI quaternionI := by
  have h := bilin_eq_inner_mul_of_conj_invariant (bondPairForm (hessianCoords H n) c c') (fun g X X' => by
    have e := secondDeriv_comp_clm (E := TorusBond n → imaginaryQuaternions) (contDiffAt_coordTotal hs) (coordConj g) (Pi.single (M := fun _ => imaginaryQuaternions) c X) (Pi.single (M := fun _ => imaginaryQuaternions) c' X'); rw [(coordTotal_conj hg g).fderiv.fderiv_eq, coordConj_single, coordConj_single] at e
    exact e.symm) X X'
  simp only [hessianAtTrivial]; rwa [mixedDeriv_eq_hessianCoords hs, mixedDeriv_eq_hessianCoords hs]
theorem hessianAtTrivial_eq_inner_mul {H : GaugeTotal} (ht : IsGaugeTotalAt H n) (c c' : TorusBond n) (X X' : imaginaryQuaternions) : hessianAtTrivial H n c c' X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * hessianAtTrivial H n c c' quaternionI quaternionI := hessianAtTrivial_eq_inner_mul_of_constantGauge ht.contDiffAt_perturb ht.constant_gauge_invariant c c' X X'
end Fields
-- Sums
section Distances
def siteCoords {n : ℕ} (u : TorusSite n) : Fin 4 → ℤ := fun i => (u i).valMinAbs
variable {n : ℕ} [NeZero n]
theorem _root_.YangMills.Construction.AbelianSecondOrder.finset_sup_fin_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by simpa only [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton] using (rfl : f 0 ⊔ f 1 = max (f 0) (f 1))
end Distances  variable {n : ℕ} [NeZero n]
