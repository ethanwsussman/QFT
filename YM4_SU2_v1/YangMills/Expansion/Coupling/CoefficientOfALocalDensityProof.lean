import YangMills.Expansion.Coupling.SumOfADecayOnATorus
import YangMills.Expansion.TheFlowRepresentsTheMixedMomentProof
import YangMills.Response.Coupling.LogarithmOfTheChain
import YangMills.Response.Bounds.OneNumberOfOneTotalProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
open scoped Topology Quaternion Classical
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.SlopeCoefficient YangMills.Construction.RunningCouplingSlope Filter
namespace YangMills.Construction.RunningCouplingSlope.LocalDensityCoefficient
section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem secondDeriv_comp_clm {Ψ : F → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ 0) (L : E →L[ℝ] F) (u v : E) :
    fderiv ℝ (fderiv ℝ (Ψ ∘ L)) 0 u v = fderiv ℝ (fderiv ℝ Ψ) 0 (L u) (L v) := by
  simpa using (LineCalculus.second_fderiv_comp_clm (g := Ψ) L (x := 0) (by simpa using hΨ) u v)
theorem secondDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) 0) (u v : E) :
    fderiv ℝ (fderiv ℝ fun θ => ∑ i ∈ s, f i θ) 0 u v = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) 0 u v := by
  have h := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => T ![u, v])
    (iteratedFDeriv_fun_sum_apply (n := 2) hf)
  simp only [ContinuousMultilinearMap.sum_apply, iteratedFDeriv_two_apply] at h; exact h
private theorem secondDeriv_sum_reindexed {ι : Type*} [Fintype ι] (g : E → ℝ)
    (hg : ContDiffAt ℝ 2 g 0) (L : ι → E →L[ℝ] E) (c : ι → ℝ) (u v : E) :
    fderiv ℝ (fderiv ℝ fun x => ∑ i, ((g ∘ L i) x - c i)) 0 u v = ∑ i, fderiv ℝ (fderiv ℝ g) 0 (L i u) (L i v) := by
  have hd (i : ι) : ContDiffAt ℝ 2 (g ∘ L i) 0 := ContDiffAt.comp 0 (by simpa using hg) (L i).contDiff.contDiffAt
  rw [secondDeriv_sum Finset.univ (fun i x => (g ∘ L i) x - c i) (fun i _ => (hd i).sub contDiffAt_const)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show fderiv ℝ (fun x => (g ∘ L i) x - c i) = fderiv ℝ (g ∘ L i) from funext fun x => fderiv_sub_const _]
  exact secondDeriv_comp_clm hg (L i) u v
end Calculus
-- Group
def imaginaryJ : imaginaryQuaternions := ⟨⟨0, 0, 1, 0⟩, rfl⟩
def imaginaryK : imaginaryQuaternions := ⟨⟨0, 0, 0, 1⟩, rfl⟩
theorem imaginary_decomp (X : imaginaryQuaternions) :
    X = ((X : ℍ[ℝ]).imI) • quaternionI + ((X : ℍ[ℝ]).imJ) • imaginaryJ + ((X : ℍ[ℝ]).imK) • imaginaryK := by
  have h := BondMoves.LocalReparametrization.sum_imaginaryCoord_smul_basis X
  rw [Fin.sum_univ_three] at h; exact h.symm
def conjAction (g : UnitQuaternion) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions :=
  ColdStepAtMirrorFrames.adjointMap g
def unitOfNormSqOne (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) : UnitQuaternion :=
  ⟨q, UnitQuaternions.mem_unitary_of_normSq_eq_one q hq⟩
def rotI : UnitQuaternion := unitOfNormSqOne ⟨0, 1, 0, 0⟩ (by norm_num [Quaternion.normSq_def'])
def rotDiag : UnitQuaternion := unitOfNormSqOne ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ (by norm_num [Quaternion.normSq_def'])
/-- Averaging over the half turn projects onto the first color. -/
theorem projI (X : imaginaryQuaternions) : X + conjAction rotI X = (2 * (X : ℍ[ℝ]).imI) • quaternionI := by
  have hx : (X : ℍ[ℝ]).re = 0 := X.2; apply Subtype.ext
  change (X : ℍ[ℝ]) + (rotI : ℍ[ℝ]) * (X : ℍ[ℝ]) * star (rotI : ℍ[ℝ]) = (2 * (X : ℍ[ℝ]).imI) • (quaternionI : ℍ[ℝ])
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx] <;>
    simp [rotI, unitOfNormSqOne, quaternionI, hx] <;> ring

theorem cycle_colors (X : imaginaryQuaternions) :
    (conjAction rotDiag X : ℍ[ℝ]) = ⟨0, (X : ℍ[ℝ]).imK, (X : ℍ[ℝ]).imI, (X : ℍ[ℝ]).imJ⟩ := by
  have hx : (X : ℍ[ℝ]).re = 0 := X.2
  change (rotDiag : ℍ[ℝ]) * (X : ℍ[ℝ]) * star (rotDiag : ℍ[ℝ]) = _
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx] <;>
    simp [rotDiag, unitOfNormSqOne, hx] <;> ring

theorem bilin_eq_inner_mul_of_conj_invariant (B : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions →ₗ[ℝ] ℝ)
    (hB : ∀ (g : UnitQuaternion) (X X' : imaginaryQuaternions), B (conjAction g X) (conjAction g X') = B X X')
    (X X' : imaginaryQuaternions) : B X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * B quaternionI quaternionI := by
  have hi (Y : imaginaryQuaternions) : B quaternionI Y = (Y : ℍ[ℝ]).imI * B quaternionI quaternionI := by
    have he : conjAction rotI quaternionI = quaternionI := by
      have h := projI quaternionI; change quaternionI + _ = ((2:ℝ) * 1) • quaternionI at h
      rw [mul_one, two_smul] at h; exact add_left_cancel h
    have h := congrArg (B quaternionI) (projI Y)
    rw [map_add, map_smul, smul_eq_mul, ← he, hB rotI quaternionI Y, he] at h; linarith
  have hk (Y : imaginaryQuaternions) : B imaginaryK Y = (Y : ℍ[ℝ]).imK * B quaternionI quaternionI := by
    have he : conjAction rotDiag imaginaryK = quaternionI := Subtype.ext (cycle_colors imaginaryK)
    rw [← hB rotDiag imaginaryK Y, he, hi, cycle_colors]
  have hj : B imaginaryJ X' = (X' : ℍ[ℝ]).imJ * B quaternionI quaternionI := by
    have he : conjAction rotDiag imaginaryJ = imaginaryK := Subtype.ext (cycle_colors imaginaryJ)
    rw [← hB rotDiag imaginaryJ X', he, hk, cycle_colors]
  have hx : (X : ℍ[ℝ]).re = 0 := X.2
  conv_lhs => rw [imaginary_decomp X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hi X', hj, hk X', Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx]
  ring
section Fields
variable {n : ℕ} [NeZero n]
def expOfCoords (θ : TorusBond n → imaginaryQuaternions) : TorusField n := fun x i => expUnit (θ (x, i))
def coordTotal (H : GaugeTotal) (n : ℕ) [NeZero n] (θ : TorusBond n → imaginaryQuaternions) : ℝ := H n (expOfCoords θ)
theorem perturb_trivialField_eq {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ) :
    perturb c X σ (trivialField n) = expOfCoords (BondMoves.directions c X σ) := funext fun x => funext fun i => by
  simp only [perturb, trivialField, expOfCoords, mul_one, BondMoves.directions_apply]
abbrev IsTwiceDiffAlongBonds (H : GaugeTotal) (n : ℕ) : Prop := ∀ (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 2 (fun σ : Fin k → ℝ => H n (perturb c X σ (trivialField n))) 0
theorem contDiffAt_expOfCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : TorusField n → E} {r : ℕ}
    (hs : ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
      ContDiffAt ℝ r (fun σ : Fin k → ℝ => g (perturb c X σ (trivialField n))) 0) :
    ContDiffAt ℝ r (g ∘ expOfCoords) 0 := BondMoves.contDiffAt_of_directions (order := r) fun k c X => by
  simpa only [Function.comp_def, perturb_trivialField_eq] using hs k c X

theorem contDiffAt_coordTotal {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n) :
    ContDiffAt ℝ 2 (coordTotal H n) 0 := contDiffAt_expOfCoords (g := H n) (r := 2) hs
def hessianCoords (H : GaugeTotal) (n : ℕ) [NeZero n] : (TorusBond n → imaginaryQuaternions) →L[ℝ]
    (TorusBond n → imaginaryQuaternions) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (coordTotal H n)) 0
theorem mixedDeriv_eq_hessianCoords {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n) (c c' : TorusBond n)
    (X X' : imaginaryQuaternions) :
    mixedDeriv (H n) (trivialField n) ![c, c'] ![X, X'] = hessianCoords H n (Pi.single c X) (Pi.single c' X') := by
  rw [mixedDeriv, iteratedFDeriv_two_apply]; simp only [perturb_trivialField_eq]
  change fderiv ℝ (fderiv ℝ (coordTotal H n ∘ BondMoves.directions ![c, c'] ![X, X'])) 0 _ _ = _
  rw [secondDeriv_comp_clm (contDiffAt_coordTotal hs), BondMoves.directions_single, BondMoves.directions_single]
  rfl
theorem continuous_expOfCoords : Continuous (expOfCoords (n := n)) :=
  continuous_pi fun x => continuous_pi fun i => TorusFields.continuous_expUnit.comp (continuous_apply (x, i))
theorem tendsto_expOfCoords : Tendsto (expOfCoords (n := n)) (𝓝 0) (𝓝 (trivialField n)) := by
  rw [show trivialField n = expOfCoords 0 from funext fun _ => funext fun _ => TorusFields.expUnit_zero.symm]
  exact continuous_expOfCoords.tendsto 0
def coordShift (u : TorusSite n) : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (b.1 + u, b.2)
theorem coordShift_single (u : TorusSite n) (c : TorusBond n) (X : imaginaryQuaternions) :
    coordShift u (Pi.single c X) = Pi.single (c.1 - u, c.2) X := by
  funext ⟨x, i⟩
  simp only [coordShift, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, Pi.single_apply]
  suffices ((x + u, i) = c) ↔ ((x, i) = (c.1 - u, c.2)) by simp [this]
  · obtain ⟨y, j⟩ := c; simp [eq_sub_iff_add_eq]
theorem translate_expOfCoords (u : TorusSite n) (θ : TorusBond n → imaginaryQuaternions) :
    TorusFields.translate u (expOfCoords θ) = expOfCoords (coordShift u θ) := funext fun x => funext fun i => by
  simp [TorusFields.translate, expOfCoords, coordShift]
def coordConj (g : UnitQuaternion) : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) :=
  ContinuousLinearMap.pi fun b => (LinearMap.toContinuousLinearMap (conjAction g)).comp (ContinuousLinearMap.proj b)
theorem coordConj_single (g : UnitQuaternion) (c : TorusBond n) (X : imaginaryQuaternions) :
    coordConj g (Pi.single c X) = Pi.single c (conjAction g X) := funext fun b => by
  rcases (open Classical in Decidable.em (b = c)) with rfl | h
  · simp [coordConj]
  · simp [coordConj, Pi.single_apply, h]
theorem gaugeTransform_expOfCoords (g : UnitQuaternion) (θ : TorusBond n → imaginaryQuaternions) :
    TorusFields.gaugeTransform (fun _ => g) (expOfCoords θ) = expOfCoords (coordConj g θ) := funext fun x => funext fun i => by
  simp only [TorusFields.gaugeTransform, expOfCoords, coordConj, ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap']
  exact (BlockAverages.expUnit_conjugation (g := g) (w := θ (x, i)) (w' := conjAction g (θ (x, i))) rfl).symm
theorem coordTotal_conj {H : GaugeTotal} (hg : ∀ g : UnitQuaternion, ∀ᶠ V in nhds (trivialField n),
      H n (gaugeTransform (fun _ => g) V) = H n V) (g : UnitQuaternion) :
    coordTotal H n ∘ coordConj g =ᶠ[𝓝 0] coordTotal H n := by
  filter_upwards [tendsto_expOfCoords.eventually (hg g)] with θ hθ
  simp only [Function.comp, coordTotal]; rwa [← gaugeTransform_expOfCoords]

def bondPairForm (Q : (TorusBond n → imaginaryQuaternions) →L[ℝ] (TorusBond n → imaginaryQuaternions) →L[ℝ] ℝ)
    (c c' : TorusBond n) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X X' => Q (Pi.single c X) (Pi.single c' X'))
    (fun a b X' => by simp [Pi.single_add])
    (fun r a X' => by simp [Pi.single_smul])
    (fun X a b => by simp [Pi.single_add])
    (fun r X a => by simp [Pi.single_smul])
theorem hessianAtTrivial_eq_inner_mul_of_constantGauge {H : GaugeTotal} (hs : IsTwiceDiffAlongBonds H n)
    (hg : ∀ g : UnitQuaternion, ∀ᶠ V in nhds (trivialField n), H n (gaugeTransform (fun _ => g) V) = H n V)
    (c c' : TorusBond n) (X X' : imaginaryQuaternions) : hessianAtTrivial H n c c' X X' =
      inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * hessianAtTrivial H n c c' quaternionI quaternionI := by
  have h := bilin_eq_inner_mul_of_conj_invariant (bondPairForm (hessianCoords H n) c c') (fun g X X' => by
    have e := secondDeriv_comp_clm (E := TorusBond n → imaginaryQuaternions) (contDiffAt_coordTotal hs) (coordConj g)
      (Pi.single (M := fun _ => imaginaryQuaternions) c X) (Pi.single (M := fun _ => imaginaryQuaternions) c' X')
    rw [(coordTotal_conj hg g).fderiv.fderiv_eq, coordConj_single, coordConj_single] at e
    exact e.symm) X X'
  simp only [hessianAtTrivial]; rwa [mixedDeriv_eq_hessianCoords hs, mixedDeriv_eq_hessianCoords hs]

theorem hessianAtTrivial_eq_inner_mul {H : GaugeTotal} (ht : IsGaugeTotalAt H n) (c c' : TorusBond n)
    (X X' : imaginaryQuaternions) : hessianAtTrivial H n c c' X X' =
      inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * hessianAtTrivial H n c c' quaternionI quaternionI :=
  hessianAtTrivial_eq_inner_mul_of_constantGauge ht.contDiffAt_perturb ht.constant_gauge_invariant c c' X X'
end Fields
-- Sums
def expPolyWeight (c : ℝ) (h : Fin 4 → ℤ) : ℝ := Real.exp (-(c * offsetNorm h)) * (1 + (offsetNorm h : ℝ)) ^ 4
theorem expPolyWeight_nonneg (c : ℝ) (h : Fin 4 → ℤ) : 0 ≤ expPolyWeight c h := by unfold expPolyWeight; positivity
theorem natAbs_le_offsetNorm (h : Fin 4 → ℤ) (i : Fin 4) : (h i).natAbs ≤ offsetNorm h := by apply LatticePaths.natAbs_le_supNorm
theorem summable_expPolyWeight {c : ℝ} (hc : 0 < c) : Summable (expPolyWeight c) :=
  LatticeProductSums.summable_exp_sup_pow hc 4
theorem abs_coord_le_offsetNorm (z : Fin 4 → ℤ) (i : Fin 4) : |((z i : ℤ) : ℝ)| ≤ (offsetNorm z : ℝ) := by apply BlockAverages.abs_coord_le_supNorm
section Distances
def siteCoords {n : ℕ} (u : TorusSite n) : Fin 4 → ℤ := fun i => (u i).valMinAbs
variable {n : ℕ} [NeZero n]
theorem siteCoords_injective : Function.Injective (siteCoords (n := n)) := fun ⦃u⦄ ⦃u'⦄ h => by
  funext i; have := congrFun h i
  simp only [siteCoords] at this; rw [← ZMod.coe_valMinAbs (u i), this, ZMod.coe_valMinAbs]
theorem supDist_eq (y x : TorusSite n) : supDist y x = offsetNorm (siteCoords (y - x)) := rfl
theorem supDist_zero_left (w : TorusSite n) : supDist (0 : TorusSite n) w = offsetNorm (siteCoords w) := by
  rw [TorusFields.supDist_comm, supDist_eq, sub_zero]
theorem siteCoords_siteOfInt {z : Fin 4 → ℤ} (h : 2 * offsetNorm z + 1 < n) :
    siteCoords (siteOfInt z : TorusSite n) = z := funext fun i => by
  simp only [siteCoords, siteOfInt]; have h1 := natAbs_le_offsetNorm z i
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩ <;> omega
theorem bondFrom_zero (c : LatticeBond) : bondFrom (0 : TorusSite n) c = (siteOfInt c.1, c.2) := by simp [bondFrom]
theorem _root_.YangMills.Construction.AbelianSecondOrder.finset_sup_fin_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  simpa only [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton] using (rfl : f 0 ⊔ f 1 = max (f 0) (f 1))
theorem supportDiam_pair_bounds (c c' : TorusBond n) : max (supDist (0 : TorusSite n) c.1)
    (supDist (0 : TorusSite n) c'.1) ≤ supportDiam 0 ![c, c'] ∧ supDist c.1 c'.1 ≤ supportDiam 0 ![c, c'] := by
  simp only [supportDiam, AbelianSecondOrder.finset_sup_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨le_max_left .., le_max_of_le_right (le_max_of_le_left (le_max_right ..))⟩
end Distances
section Torus
def densityAtOrigin (h : LocalDensity) : GaugeTotal := fun n V => h n 0 V
def originKernel (h : LocalDensity) (n : ℕ) (c c' : TorusBond n) (X X' : imaginaryQuaternions) : ℝ :=
  mixedDeriv (h n 0) (trivialField n) ![c, c'] ![X, X']
variable {n : ℕ} [NeZero n]
theorem hessianAtTrivial_eq_sum_kernel {h : LocalDensity} {H : GaugeTotal}
    (hs : IsTwiceDiffAlongBonds (densityAtOrigin h) n) (htr : ∀ y u : TorusSite n, ∀ᶠ V in 𝓝 (trivialField n),
    h n y (TorusFields.translate u V) = h n (y + u) V) (hH : IsTwiceDiffAlongBonds H n) (hden : ∀ᶠ V in 𝓝
    (trivialField n), centeredDensityTotal h n V = H n V) (c c' : TorusBond n) (X X' : imaginaryQuaternions) :
    hessianAtTrivial H n c c' X X' = ∑ y : TorusSite n, originKernel h n (c.1 - y, c.2) (c'.1 - y, c'.2) X X' := by
  have hF : ContDiffAt ℝ 2 (coordTotal (densityAtOrigin h) n) 0 := contDiffAt_coordTotal hs
  have hev : coordTotal H n =ᶠ[𝓝 0] fun θ => ∑ y : TorusSite n,
      ((coordTotal (densityAtOrigin h) n ∘ coordShift y) θ - h n y (trivialField n)) := by
    have h1 := (tendsto_expOfCoords (n := n)).eventually hden
    have h2 := (tendsto_expOfCoords (n := n)).eventually (Filter.eventually_all.mpr fun y => htr 0 y)
    filter_upwards [h1, h2] with θ a1 a2
    simp only [coordTotal]; rw [← a1]
    simp only [centeredDensityTotal, dif_neg (NeZero.ne n)]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [centered, Function.comp, coordTotal, densityAtOrigin, ← translate_expOfCoords, a2 y, zero_add]
  have hq (u v : TorusBond n → imaginaryQuaternions) : hessianCoords H n u v =
      ∑ y : TorusSite n, hessianCoords (densityAtOrigin h) n (coordShift y u) (coordShift y v) := by
    simp only [hessianCoords]; rw [hev.fderiv.fderiv_eq]
    exact secondDeriv_sum_reindexed (E := TorusBond n → imaginaryQuaternions) (ι := TorusSite n)
      (coordTotal (densityAtOrigin h) n) hF coordShift (fun y => h n y (trivialField n)) u v
  simp only [hessianAtTrivial]; rw [mixedDeriv_eq_hessianCoords hH, hq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coordShift_single, coordShift_single]; exact (mixedDeriv_eq_hessianCoords hs _ _ _ _).symm

/-- Split the available exponential decay between separation of the bonds
and summability over the centre. -/
theorem abs_sum_of_local_decay {M θ S : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (x x' : TorusSite n) (D : TorusSite n → ℕ) (k : TorusSite n → ℝ)
    (hk : ∀ y, |k y| ≤ M * Real.exp (-(θ * D y))) (hp : ∀ y, supDist x x' ≤ D y) (hc : ∀ y, supDist x y ≤ D y)
    (hs : ∑ y : TorusSite n, Real.exp (-(θ / 2 * supDist x y)) ≤ S) :
    |∑ y : TorusSite n, k y| ≤ M * S * Real.exp (-(θ / 2 * supDist x x')) := by
  rw [mul_right_comm M]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hM (Real.exp_pos _).le)))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => (hk y).trans ?_
  rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
  have h₁ : (supDist x x' : ℝ) ≤ D y := by exact_mod_cast hp y
  have h₂ : (supDist x y : ℝ) ≤ D y := by exact_mod_cast hc y
  linarith [mul_le_mul_of_nonneg_left h₁ hθ, mul_le_mul_of_nonneg_left h₂ hθ]

end Torus
/-- Recenter the summation at the first bond. The dominating function no longer depends
on the offset of either bond. -/
def densitySlopeKernel (h : LocalDensity) (c c' : LatticeBond) : ℝ :=
  ∑' w : Fin 4 → ℤ, secondDerivLimit h (w, c.2) (c'.1 - c.1 + w, c'.2) quaternionI quaternionI
/-- Use the same extension by zero for both limits over widening tori. -/
theorem tendsto_site_sum {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (G : (i : ℕ) → TorusSite (s i) → ℝ) {g B : (Fin 4 → ℤ) → ℝ} (hB : Summable B) (hB0 : ∀ w, 0 ≤ B w)
    (hlim : ∀ w, Tendsto (fun i => G i (siteOfInt w)) atTop (𝓝 (g w)))
    (hdom : ∀ᶠ i in atTop, ∀ x, ‖G i x‖ ≤ B (siteCoords x)) : Tendsto (fun i => ∑ᶠ x, G i x) atTop (𝓝 (∑' w, g w)) := by
  let F (i : ℕ) : (Fin 4 → ℤ) → ℝ := Function.extend siteCoords (G i) 0
  suffices h : Tendsto (fun i => ∑' w, F i w) atTop (𝓝 (∑' w, g w)) by
    refine h.congr' ?_; filter_upwards [hs.eventually_gt_atTop 0] with i hi
    haveI : NeZero (s i) := ⟨hi.ne'⟩; rw [finsum_eq_sum_of_fintype]
    exact ((hasSum_extend_zero siteCoords_injective).2 (hasSum_fintype (G i))).tsum_eq
  refine tendsto_tsum_of_dominated_convergence (bound := B) hB (fun w => ?_) ?_
  · refine (hlim w).congr' ?_
    filter_upwards [hs.eventually_gt_atTop (2 * offsetNorm w + 1)] with i hi
    haveI : NeZero (s i) := ⟨by omega⟩
    have he : siteCoords (siteOfInt w : TorusSite (s i)) = w := siteCoords_siteOfInt hi
    change G i (siteOfInt w) = Function.extend siteCoords (G i) 0 w
    conv_rhs => rw [← he]
    exact (siteCoords_injective.extend_apply _ _ _).symm
  · filter_upwards [hs.eventually_gt_atTop 0, hdom] with i hi hb w
    haveI : NeZero (s i) := ⟨hi.ne'⟩
    by_cases hw : ∃ x : TorusSite (s i), siteCoords x = w
    · obtain ⟨x, rfl⟩ := hw; simpa only [F, siteCoords_injective.extend_apply] using hb x
    · simpa only [F, Function.extend_apply' _ _ _ hw, Pi.zero_apply, norm_zero] using! hB0 w

theorem tendsto_sum_originKernel {h : LocalDensity} (hl : IsLocalGaugeDensity h)
    (c c' : LatticeBond) : Tendsto (fun m => ∑ᶠ w : TorusSite m, originKernel h m (w, c.2)
    (siteOfInt (c'.1 - c.1) + w, c'.2) quaternionI quaternionI) atTop (𝓝 (densitySlopeKernel h c c')) := by
  obtain ⟨M, θ, hθ, hd⟩ := hl.kernel_decay; unfold densitySlopeKernel
  refine tendsto_site_sum (s := fun m => m) tendsto_id
    (fun m w => originKernel h m (w, c.2) (siteOfInt (c'.1 - c.1) + w, c'.2) quaternionI quaternionI)
    (B := fun w => |M| * expPolyWeight θ w) ((summable_expPolyWeight hθ).mul_left _)
    (fun w => mul_nonneg (abs_nonneg _) (expPolyWeight_nonneg θ w)) ?_ ?_
  · intro w
    refine (hl.tendsto.tendsto_secondDerivLimit (w, c.2) (c'.1 - c.1 + w, c'.2) quaternionI quaternionI).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    haveI : NeZero m := ⟨hm.ne'⟩
    rw [bondFrom_zero, bondFrom_zero, TorusFields.siteOfInt_add] <;> rfl
  · filter_upwards [eventually_gt_atTop 0, hd] with m hm hdec w
    haveI : NeZero m := ⟨hm.ne'⟩; rw [Real.norm_eq_abs]
    let b : TorusBond m := (siteOfInt (c'.1 - c.1) + w, c'.2)
    refine (hdec (w, c.2) b _ _ FamilyNorms.norm_quaternionI FamilyNorms.norm_quaternionI).trans ?_
    refine mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _); unfold expPolyWeight
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
      (one_le_pow₀ (by simp : (1:ℝ) ≤ 1 + (offsetNorm (siteCoords w) : ℝ))))
    apply Real.exp_le_exp.mpr
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hθ.le); rw [← supDist_zero_left]
    exact_mod_cast (max_le_iff.mp (supportDiam_pair_bounds (n := m) (w, c.2) b).1).1

theorem densitySlopeKernel_spec (hsd : ExpDecayTorusSumBounded) (h : LocalDensity) (H : GaugeTotal)
    (hl : IsLocalGaugeDensity h) (ht : ∀ᶠ n in atTop, IsGaugeTotalAt H n) (hden : ∀ᶠ n in atTop, ∀ᶠ V in 𝓝
    (trivialField n), centeredDensityTotal h n V = H n V) : IsLocalGaugeTotal atTop H (densitySlopeKernel h) := by
  obtain ⟨M₀, θ, hθ, hdec⟩ := hl.kernel_decay
  set M : ℝ := |M₀| with hMdef
  have hM : 0 ≤ M := abs_nonneg _
  obtain ⟨S, hS0, hS⟩ := hsd (θ / 2) (half_pos hθ)
  have hgood := (eventually_gt_atTop 0).and (hl.contDiffAt.and (hl.translation_invariant.and (ht.and (hden.and hdec))))
  have tendE (c c' : LatticeBond) : Tendsto (fun m => hessianAtTrivial H m (bondFrom 0 c)
    (bondFrom 0 c') quaternionI quaternionI) atTop (𝓝 (densitySlopeKernel h c c')) := by
    refine (tendsto_sum_originKernel hl c c').congr' ?_
    filter_upwards [hgood] with m ⟨h0, a1, a2, a3, a4, _⟩
    haveI : NeZero m := ⟨h0.ne'⟩
    have hd : (siteOfInt (c'.1 - c.1) : TorusSite m) = siteOfInt c'.1 - siteOfInt c.1 := by ext i; simp [siteOfInt]
    rw [finsum_eq_sum_of_fintype, hessianAtTrivial_eq_sum_kernel (h := h) (H := H)
      (a1 0) a2 a3.contDiffAt_perturb a4, bondFrom_zero, bondFrom_zero, hd]
    refine Fintype.sum_equiv (Equiv.subLeft (siteOfInt c.1)) _ _ fun w => ?_
    have he : siteOfInt c'.1 - (siteOfInt c.1 - w) = siteOfInt c'.1 - siteOfInt c.1 + w := by abel
    simp only [Equiv.subLeft_apply, sub_sub_cancel, he]
  have hdecay : ∀ᶠ m : ℕ in atTop, ∀ (c c' : TorusBond m) (X X' : imaginaryQuaternions), ‖X‖ = 1 → ‖X'‖ = 1 →
      |hessianAtTrivial H m c c' X X'| ≤ M * S * Real.exp (-(θ / 2 * supDist c.1 c'.1)) := by
    filter_upwards [hgood] with m ⟨h0, a1, a2, a3, a4, a5⟩ c c' X X' hX hX'
    haveI : NeZero m := ⟨h0.ne'⟩
    rw [hessianAtTrivial_eq_sum_kernel (h := h) (H := H) (a1 0) a2 a3.contDiffAt_perturb a4]
    refine abs_sum_of_local_decay hM hθ.le c.1 c'.1
      (fun y => supportDiam (0 : TorusSite m) ![(c.1 - y, c.2), (c'.1 - y, c'.2)])
      (fun y => originKernel h m (c.1 - y, c.2) (c'.1 - y, c'.2) X X') (fun _ => (a5 _ _ X X' hX hX').trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) (fun y => ?_) (fun y => ?_) (hS m c.1)
    · simpa [supDist_eq] using (supportDiam_pair_bounds (n := m) (c.1 - y, c.2) (c'.1 - y, c'.2)).2
    · rw [supDist_eq c.1 y]
      simpa only [supDist_zero_left] using
        (max_le_iff.mp (supportDiam_pair_bounds (n := m) (c.1 - y, c.2) (c'.1 - y, c'.2)).1).1
  exact ⟨ht, ⟨M * S, θ / 2, half_pos hθ, hdecay⟩, fun c c' X X' => by
    refine ((tendE c c').const_mul _).congr' ?_
    filter_upwards [eventually_gt_atTop 0,ht] with m h0 a3
    haveI : NeZero m := ⟨h0.ne'⟩
    exact (hessianAtTrivial_eq_inner_mul a3 _ _ X X').symm⟩
end YangMills.Construction.RunningCouplingSlope.LocalDensityCoefficient
end
