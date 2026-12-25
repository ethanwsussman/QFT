import Solution.CouplingFlow.MomentForms  import Solution.Response.ResponseStop  import Solution.Ultraviolet.Response.UVSignedProjection
/-! Changing the linear gauge on a finite torus. On the central box the two potentials differ by a gradient. Away from that box the density Hessian is exponentially small. -/  noncomputable section  namespace YangMills.Construction.RunningCouplingSlope  open TorusFields (TorusBond TorusSite supportDiam unitStep BondOffsetInBox)  open AbelianSecondOrder YangMills.GaugeGroups.SimpleModel Classical  variable {n r : ℕ} [NeZero n]
private def halfProduct (z : TorusSite n) : ℝ := ((z 0).valMinAbs : ℝ) * ((z 1).valMinAbs : ℝ) / 2
private theorem plane_gauge {b : TorusBond n} (hb : IsNearOriginBond r b) (hr : 2*r+2 < n) : cutAngles 0 r (symmetricAngle Flux.form) b + siteGradient halfProduct b = linearPotential b := by
  obtain ⟨z,i⟩ := b; have h₁ (j) : ((z j).valMinAbs).natAbs ≤ r := (natAbs_coord_le_supDist _ j).trans hb.1; have h₂ (j) : (((z + unitStep n i) j).valMinAbs).natAbs ≤ r := (natAbs_coord_le_supDist _ j).trans hb.2; have h (j) : ((z + unitStep n i) j).valMinAbs = (z j).valMinAbs + (Pi.single i 1 : Fin 4 → ℤ) j := by have hj := h₁ j; exact if he : j = i then (by subst j; rw [Pi.single_eq_same]; exact valMinAbs_eq_of_cast (by simp [unitStep]) (by omega) (by omega)) else (by simp [unitStep,he])
  rw [cutAngles,ite_eq_left (show BondOffsetInBox r (offsetBond 0 (z,i)) by
    constructor
    · intro j; simp only [offsetBond,TorusLumps.offsetFrom,Pi.zero_apply,sub_zero]; have := h₁ j; rw [abs_le]; omega
    · intro j; simp only [offsetBond,TorusLumps.offsetFrom,Pi.zero_apply,sub_zero,Pi.add_apply,← h]; have := h₂ j; simp only [Pi.add_apply] at this; rw [abs_le]
      omega)]; simp only [siteGradient,halfProduct,h]
  fin_cases i <;>
    simp [offsetBond,TorusLumps.offsetFrom,symmetricAngle,Flux.form,linearPotential,SlopeCoefficient.secondAxis] <;> ring
def planeForm (H : TorusBond n → TorusBond n → ℝ) (u v : TorusBond n → ℝ) : ℝ := ∑ b, ∑ c, u b * (v c * H b c)
private theorem planeForm_add_gradient {E v : ℝ} {H : TorusSite n → TorusBond n → TorusBond n → ℝ} (hH : IsDecayingFormFamily E v H) (a : TorusBond n → ℝ) (φ : TorusSite n → ℝ) : planeForm (H 0) (a + siteGradient φ) (a + siteGradient φ) = planeForm (H 0) a a := by
  have hx (u w) : planeForm (H 0) u w = planeForm (H 0) w u := by unfold planeForm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hH.symm 0 c b,mul_left_comm]
  have hg (u) : planeForm (H 0) u (a + siteGradient φ) = planeForm (H 0) u a := Finset.sum_congr rfl fun b _ => by simp only [Pi.add_apply,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]; rw [(show ∑ c, siteGradient φ c * H 0 b c = 0 by rw [← hH.vanish_on_gradient 0 φ b]; exact Finset.sum_congr rfl fun c _ => by rw [mul_comm,hH.symm]),add_zero]
  rw [hg,hx,hg]
def windowCost : ℝ := 16 * (3 + (1 + 4*‖Flux.form‖)^2)
theorem planeForm_close {E v : ℝ} {H : TorusSite n → TorusBond n → TorusBond n → ℝ} (hH : IsDecayingFormFamily E v H) (hE : 0 ≤ E) (hv : 0 ≤ v) (hn : 64 ≤ n) : let r := momentCutoff n
    let a := cutAngles (0 : TorusSite n) r (symmetricAngle Flux.form)
    |kernelSecondMoment (fun b c => ∑ Y, H Y b c) - planeForm (H 0) a a| ≤ windowCost * (n:ℝ)^12 * E * Real.exp (-(v*r)) := by
  intro r; have hr : 2*r + 2 < n := (by unfold r momentCutoff; omega); intro a; let u := a + siteGradient halfProduct; let B := (1 + 4*‖Flux.form‖) * (n:ℝ)^2; have h1 : (1:ℝ) ≤ n := (by exact_mod_cast (by omega : 1 ≤ n)); have hB : 0 ≤ B := (by unfold B; positivity); have hu (b : TorusBond n) : |u b| ≤ B := by
    have hh (z : TorusSite n) : |halfProduct z| ≤ (n:ℝ)^2/2 := by rw [halfProduct,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),sq]; exact div_le_div_of_nonneg_right (mul_le_mul (abs_coord z 0) (abs_coord z 1) (abs_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    suffices hu' : 1 + (r:ℝ) ≤ 2 * (n:ℝ)^2 by exact (abs_add_le _ _).trans (le_trans (add_le_add ((abs_cutAngles_le (by positivity) (abs_symmetricAngle_le Flux.form) b).trans (mul_le_mul_of_nonneg_left hu' (by positivity))) ((abs_sub _ _).trans (add_le_add (hh _) (hh _)))) (by unfold B; exact le_of_eq (by ring)))
    nlinarith [(show (r:ℝ) ≤ n by exact_mod_cast (by omega : r ≤ n))]
  let D := (3 * (n:ℝ)^4 + B * B) * (E * Real.exp (-(v*r))); have he (b c : TorusBond n) : |H 0 b c * adjustedWeight r b c - u b * (u c * H 0 b c)| ≤ D := by
    rw [show H 0 b c * adjustedWeight r b c - u b * (u c * H 0 b c) = (adjustedWeight r b c - u b * u c) * H 0 b c by ring]; by_cases h : IsNearOriginBond r b ∧ IsNearOriginBond r c
    · rw [adjusted_near hn (by unfold r momentCutoff; omega) h.1 h.2, show u b = _ from plane_gauge h.1 hr, show u c = _ from plane_gauge h.2 hr, sub_self,zero_mul,abs_zero]; unfold D; positivity
    · have hfar : r ≤ supportDiam 0 ![b,c] := if hb : IsNearOriginBond r b then (le_supDist_of_not_nearOrigin hn (fun hc => h ⟨hb,hc⟩)).trans (supDist_le_supportDiam_right b c) else ((le_supDist_of_not_nearOrigin hn hb).trans (supDist_le_supportDiam_left b c))
      have hh := (hH.exp_decay 0 b c).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfar) hv))) hE); rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (add_le_add (adjusted_abs r b c) ((abs_mul _ _).trans_le (mul_le_mul (hu b) (hu c) (abs_nonneg _) hB)))) hh (abs_nonneg _) (by positivity)
  rw [← planeForm_add_gradient hH a halfProduct,kernel_adjusted hH,planeForm, ← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun b _ => show |_ - _| ≤ ∑ _ : TorusBond n, D from (by rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => he b c)))).trans (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; rw [(show Fintype.card (TorusBond n) = n^4*4 by simp [TorusBond,TorusSite,ZMod.card]),windowCost]; push_cast; unfold D B; exact le_of_eq (by ring)))
end YangMills.Construction.RunningCouplingSlope  end  /-! The Hessians of the individual densities satisfy a Ward identity at the trivial field. Their sum is the Hessian of the centered total. -/  namespace YangMills.GaugeGroups.SimpleModel.RG  section  open Construction Filter  open Construction.TorusFields (TorusBond TorusSite)  open Construction.ColdStepAtMirrorFrames (iteratedFDeriv_sub_const_eq_of_ne_zero)  open Construction.RunningCouplingSlope  open Plane (Angles)  open scoped Topology
variable {S : SimpleModel} {p : Construction.TorusLumps.StepParameters} {n : ℕ} [NeZero n] {f : LocalDensity S} {E E₃ : ℝ}
theorem LocalControl.kernel_sum (hc : LocalControl S p f E E₃) (hp : p.Admissible) (hn : p.n₀ ≤ n) (X : S.D.traceLieAlgebra) : totalKernel X (densityTotal f n) = fun c c' => ∑ y, totalKernel X (f n y) c c' := funext fun c => funext fun c' => by let W := fun σ => perturb S ![c,c'] (fun _ => X) σ 1; have he (y : TorusSite n) (_ : y ∈ Finset.univ) : ContDiffAt ℝ (2:ℕ) (fun σ => centered S f n y (W σ)) 0 := ((hc.smooth n hn y 1 (cold_one hp.σ_pos) 2 ![c,c'] (fun _ => X)).of_le (by norm_num)).sub contDiffAt_const; unfold totalKernel mixedDeriv densityTotal; rw [iteratedFDeriv_fun_sum_apply he,_root_.sum_apply]; exact Finset.sum_congr rfl fun y _ => by unfold centered; rw [iteratedFDeriv_sub_const_eq_of_ne_zero (by decide : (2:ℕ) ≠ 0)]
private theorem kernel_eq {g : S.Links n → ℝ} (hg : ContDiffThreeAt S g 1) (X : S.D.traceLieAlgebra) (c c' : TorusBond n) : totalKernel X g c c' = fderiv ℝ (fderiv ℝ (g ∘ along X)) 0 (Pi.single c 1) (Pi.single c' 1) := by
  have h := mixed_along X (g:=g) (a:=0) (by rw [along_zero]; exact hg) (by decide : 2 ≤ 3)
    ![c,c']
  rw [along_zero,iteratedFDeriv_two_apply] at h; exact h
private theorem ward (hc : LocalControl S p f E E₃) (hp : p.Admissible) (hn : p.n₀ ≤ n) (X : S.D.traceLieAlgebra) (y : TorusSite n) (φ : TorusSite n → ℝ) (u : Angles n) : fderiv ℝ (fderiv ℝ (f n y ∘ along X)) 0 (siteGradient φ) u = 0 := by
  let P := ContinuousLinearMap.fst ℝ (Angles n) ℝ; let L := P - (ContinuousLinearMap.snd ℝ (Angles n) ℝ).smulRight (siteGradient φ); let F := f n y ∘ along X; have hF : ContDiffAt ℝ (2:ℕ) F 0 := by apply ContDiffAt.of_le (smooth_along X ?_) (by norm_num : (2:WithTop ℕ∞) ≤ 3); rw [along_zero]; exact hc.smooth n hn y 1 (cold_one hp.σ_pos)
  have hd := ((show F ∘ L =ᶠ[𝓝 0] F ∘ P by
    obtain ⟨σ,hσ,hs⟩ := cold_radius X hp.σ_pos; filter_upwards [(show ∀ᶠ a in 𝓝 (0 : Angles n × ℝ), ∀ b, |P a b| < σ/4 by exact eventually_all.mpr fun b => ((continuous_apply b).comp P.continuous).abs.continuousAt.eventually (gt_mem_nhds (by simp; positivity)))] with a ha; let g := fun z => S.curve X (a.2 * φ z)
    exact (congrArg (f n y) (show along X (L a) = gaugeTransform S g (along X (P a)) by
      funext z i; change S.curve X (P a (z,i) - a.2 * siteGradient φ (z,i)) = _; simp only [gaugeTransform,g,along,← S.curve_add,← S.curve_sub,siteGradient]; congr 1
      ring)).trans (hc.gauge n hn y g _ (hs _ (Plane.cold_of_small X ha)))).iteratedFDeriv ℝ 2).eq_of_nhds
  rw [IteratedDerivative.iteratedFDeriv_comp_linearAt L (by rw [map_zero]; exact hF), IteratedDerivative.iteratedFDeriv_comp_linearAt P (by rw [map_zero]; exact hF), map_zero,map_zero] at hd; simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,L,P,F] using (congrArg (fun T => T ![((0:Angles n),(-1:ℝ)),(u,0)]) hd)
theorem LocalControl.form_family (hc : LocalControl S p f E E₃) (hp : p.Admissible)
    (hn : p.n₀ ≤ n) {X : S.D.traceLieAlgebra} (hX : ‖X‖ = 1) {v : ℝ} (hv : v ≤ p.weightRate) : IsDecayingFormFamily E v (fun y => totalKernel X (f n y)) where
  symm := by intro y c c'; have hg := hc.smooth n hn y 1 (cold_one hp.σ_pos); rw [kernel_eq hg,kernel_eq hg]; exact (smooth_along X (g:=f n y) (a:=0) (by rw [along_zero]; exact hg)).isSymmSndFDerivAt (by norm_num) _ _
  translation_invariant := by
    intro y u c c'; let b : Fin 2 → TorusBond n := ![c,c']; let b' : Fin 2 → TorusBond n := ![(c.1+u,c.2),(c'.1+u,c'.2)]; have h (σ) : translate S u (perturb S b' (fun _ => X) σ 1) = perturb S b (fun _ => X) σ 1 := by exact funext fun z => funext fun i => by simp [translate,perturb,b,b',Fin.sum_univ_two,Prod.ext_iff]; rfl
    unfold totalKernel mixedDeriv; rw [((show (fun σ => f n (y+u) (perturb S b' (fun _ => X) σ 1)) =ᶠ[𝓝 0]
        (fun σ => f n y (perturb S b (fun _ => X) σ 1)) by
      filter_upwards [eventually_perturb_cold (S:=S) (cold_one hp.σ_pos) b' (fun _ => X)]
        with σ hσ
      rw [← h, hc.translation n hn y u _ hσ]).iteratedFDeriv ℝ 2).eq_of_nhds]
  vanish_on_gradient := by intro y φ c; have h := ward hc hp hn X y φ (Pi.single c 1); rw [(show siteGradient φ = ∑ b, siteGradient φ b • (Pi.single b 1 : Angles n) by funext a; simp [Finset.sum_apply,Pi.single_apply]),map_sum,_root_.sum_apply] at h; rw [← h]; exact Finset.sum_congr rfl fun b _ => by rw [kernel_eq (hc.smooth n hn y 1 (cold_one hp.σ_pos)),map_smul, _root_.smul_apply,smul_eq_mul,mul_comm]
  exp_decay := by
    intro y c c'; have h := hc.decay n hn y 1 (cold_one hp.σ_pos) 2 ![c,c'] (fun _ => X) (by decide) (by decide) (fun _ => hX); rw [ite_eq_right (by decide : 2 ≠ (3:ℕ))] at h; have hE := hc.E_nonneg hp
    exact (h.trans (AbelianSecondOrder.div_weight_le_exp hE _)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)))) hE)
end  /-! A uniform estimate for recovering the plane curvature coefficient from a finite torus. The rate depends only on the common spatial weight. -/  open Construction  open Construction.AbelianSecondOrder (weightRate_pos boxCloseConstant cutAngles symmetricAngle)  open Construction.RunningCouplingSlope  variable {S : SimpleModel} {p : Construction.TorusLumps.StepParameters} {X : S.D.traceLieAlgebra}
noncomputable def momentRate (p : Construction.TorusLumps.StepParameters) := min 1 p.weightRate / 64
theorem momentRate_pos (hp : p.Admissible) : 0 < momentRate p := div_pos (lt_min one_pos (weightRate_pos hp)) (by norm_num)
theorem density_moment_rate (hp : p.Admissible) (hX : ‖X‖ = 1) (E E₃ : ℝ) : ∃ M ≥ (0:ℝ), ∀ f, LocalControl S p f E E₃ → ∀ n [NeZero n], p.n₀ ≤ n → |totalMoment X (densityTotal f n) - Plane.moment Flux.form (coefficients X f)| ≤ M * Real.exp (-(momentRate p*n)) := by
  let v := min 1 p.weightRate; let d := momentRate p; obtain ⟨hv, hd⟩ := (show 0 < v from lt_min one_pos (weightRate_pos hp)), (show 0 < d from momentRate_pos hp); have hrate : d = v / 64 := rfl; have hvp : v ≤ p.weightRate := min_le_right _ _; let W := boxCloseConstant p (sliceBound X E E₃) (2*‖Flux.form‖); let P := (Nat.factorial 12:ℝ) / d^12; refine ⟨|windowCost*E*P| + |W|,by positivity,?_⟩; intro f hc n inst hn; let r := momentCutoff n; let H := fun y => totalKernel X (f n y)
  have hE := hc.E_nonneg hp; have hn' : 64 ≤ n := (by decide : 64 ≤ 4096).trans (hp.n₀_ge.trans hn); have hr : 2*r + 2 < n := (by unfold r momentCutoff; omega); have hnr : (n:ℝ) ≤ 32*(r:ℝ) := (by exact_mod_cast (by unfold r momentCutoff; omega : n ≤ 32*r)); have he : 2*(d*n) ≤ v*r := (by rw [hrate]; linarith only [mul_le_mul_of_nonneg_left hnr hv.le]); have hH : IsDecayingFormFamily E v H := hc.form_family hp hn hX hvp; let a := cutAngles (0 : TorusFields.TorusSite n) r (symmetricAngle Flux.form); have h₂ : |totalMoment X (densityTotal f n) - planeForm (H 0) a a| ≤ |windowCost*E*P| * Real.exp (-(d*n)) := by
    have hW : 0 ≤ windowCost := (by unfold windowCost; positivity); have hl : (n:ℝ)^12 * Real.exp (-(v*r)) ≤ P * Real.exp (-(d*n)) := (by exact (ExponentialPowerBounds.pow_mul_exp_le 12 hd (Nat.cast_nonneg _) _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity))); rw [totalMoment,hc.kernel_sum hp hn X]; refine (planeForm_close hH hE hv.le hn').trans ?_
    calc
      _ = windowCost*E*((n:ℝ)^12 * Real.exp (-(v*r))) := by ring
      _ ≤ windowCost*E*(P * Real.exp (-(d*n))) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  suffices h₃ : |planeForm (H 0) a a - Plane.moment Flux.form (coefficients X f)| ≤ |W| * Real.exp (-(d*n)) by rw [add_mul]; exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₃)
  refine (hc.plane_tail hp hn hr hX Flux.form).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)); linarith only [he,mul_le_mul_of_nonneg_right hvp (Nat.cast_nonneg (α:=ℝ) r)]
