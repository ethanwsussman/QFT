import YangMills.Polymers.Chains.GaugeMotionsOfAChain
open scoped Quaternion
namespace YangMills.Construction.BlockAverages.VariationRates

theorem expUnit_zero_smul (w : imaginaryQuaternions) : expUnit ((0 : ℝ) • w) = 1 := by
  rw [zero_smul, BlockAverages.expUnit_at_zero]
theorem quaternion_abs_re_le_norm (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  simpa [Quaternion.inner_def] using abs_real_inner_le_norm q (1 : ℍ[ℝ])
theorem abs_fit_difference_le (m m' : ℍ[ℝ]) (g : UnitQuaternion) :
    |(‖m‖ - (m * (g : ℍ[ℝ])).re) - (‖m'‖ - (m' * (g : ℍ[ℝ])).re)| ≤ 2 * ‖m - m'‖ := by
  have h₂ : |((m - m') * (g : ℍ[ℝ])).re| ≤ ‖m - m'‖ := by
    simpa only [norm_mul, norm_coe_unitQuaternion, mul_one] using quaternion_abs_re_le_norm ((m - m') * (g : ℍ[ℝ]))
  rw [sub_sub_sub_comm, ← Quaternion.re_sub, ← sub_mul, two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_norm_sub_norm_le _ _) h₂)
end YangMills.Construction.BlockAverages.VariationRates

namespace YangMills.Construction.BlockAverages.ContourMean
open LatticePaths FlatPairing LatticeFractionalIntegration
variable {F : BlockFrame}
theorem add_stepDisplacement_add_siteOfCoords {j : ℕ} (x : F.Site j) (st : PathStep) (l : List PathStep) :
    x + BlockAverages.stepDisplacement j st + siteOfCoords j (endpoint 0 l) =
      x + siteOfCoords j (endpoint 0 (st :: l)) := by
  simp only [ChartOverTop.siteOfCoords_endpoint, ChartOverTop.pathDisplacement_cons,
    siteOfCoords_zero, zero_add, add_assoc]
end YangMills.Construction.BlockAverages.ContourMean

namespace YangMills.Construction.SecondDifferences
private theorem add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)
private theorem mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  simpa only [abs_mul] using mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
theorem abs_defect_secondDifference_sub_inner_le (A₁ A₂ A₃ P : BlockAverages.UnitQuaternion) (v w : ℍ[ℝ]) :
    |(1 - ((A₃ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re) -
        (1 - ((A₁ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re) -
        (1 - ((A₂ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re) + (1 - (P : ℍ[ℝ]).re) - inner ℝ v w| ≤
      ‖(A₃ : ℍ[ℝ]) - A₁ - A₂ + 1‖ * ‖(P : ℍ[ℝ]) - 1‖ +
      (‖(A₁ : ℍ[ℝ]) - 1‖ + ‖(A₂ : ℍ[ℝ]) - 1‖) * ‖(A₃ : ℍ[ℝ]) - A₁ - A₂ + 1‖ +
      ‖(A₃ : ℍ[ℝ]) - A₁ - A₂ + 1‖ ^ 2 / 2 + ‖(A₁ : ℍ[ℝ]) - 1 - v‖ * ‖(A₂ : ℍ[ℝ]) - 1‖ +
      ‖v‖ * ‖(A₂ : ℍ[ℝ]) - 1 - w‖ := by
  have h : -((A₃ : ℍ[ℝ]) - A₁ - A₂ + 1).re = inner ℝ ((A₁ : ℍ[ℝ]) - 1) ((A₂ : ℍ[ℝ]) - 1) + inner ℝ
    ((A₁ : ℍ[ℝ]) - 1 + ((A₂ : ℍ[ℝ]) - 1)) ((A₃ : ℍ[ℝ]) - A₁ - A₂ + 1) + ‖(A₃ : ℍ[ℝ]) - A₁ - A₂ + 1‖ ^ 2 / 2 := by
    have split : (A₃ : ℍ[ℝ]) - 1 = ((A₁ : ℍ[ℝ]) - 1) + ((A₂ : ℍ[ℝ]) - 1) + ((A₃ : ℍ[ℝ]) - A₁ - A₂ + 1) := by abel
    have h := BlockAverages.norm_coe_sub_one_sq A₃
    rw [split, norm_add_sq_real, norm_add_sq_real, BlockAverages.norm_coe_sub_one_sq A₁,
      BlockAverages.norm_coe_sub_one_sq A₂] at h
    simp only [Quaternion.re_add, Quaternion.re_sub, Quaternion.re_one]; linarith
  set u₁ := (A₁ : ℍ[ℝ]) - 1 with hu₁
  set u₂ := (A₂ : ℍ[ℝ]) - 1 with hu₂
  set δ := (A₃ : ℍ[ℝ]) - A₁ - A₂ + 1 with hδ
  have s1 : (δ * ((P : ℍ[ℝ]) - 1)).re = ((A₃ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re -
      ((A₁ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re -
      ((A₂ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re + (P : ℍ[ℝ]).re - δ.re := by
    rw [mul_sub, mul_one, Quaternion.re_sub]
    simp only [hδ, Submonoid.coe_mul, add_mul, sub_mul, one_mul, Quaternion.re_add, Quaternion.re_sub]
  have s2 : inner ℝ u₁ u₂ - inner ℝ v w = inner ℝ (u₁ - v) u₂ + inner ℝ v (u₂ - w) := by
    rw [inner_sub_left u₁ v u₂, inner_sub_right v u₂ w]; ring
  have a1 : |-(δ * ((P : ℍ[ℝ]) - 1)).re| ≤ ‖δ‖ * ‖(P : ℍ[ℝ]) - 1‖ := by
    rw [abs_neg, ← norm_mul]; exact BlockAverages.VariationRates.quaternion_abs_re_le_norm _
  have a2 : |inner ℝ (u₁ + u₂) δ| ≤ (‖u₁‖ + ‖u₂‖) * ‖δ‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  have a3 : |‖δ‖ ^ 2 / 2| = ‖δ‖ ^ 2 / 2 := abs_of_nonneg (by positivity)
  have main := add_bound (add_bound a1 a2) a3.le
  have bound := add_bound (add_bound main (abs_real_inner_le_norm (u₁ - v) u₂)) (abs_real_inner_le_norm v (u₂ - w))
  convert bound using 2
  linarith only [s1, s2, h]
open BlockAverages in
theorem abs_fit_secondDifference_of_displacement_bounds {r₀ ρ₁ ρ₂ ρ₃ : ℝ} {A₁ A₂ A₃ P : UnitQuaternion} {v w : ℍ[ℝ]}
    {κ Z L₁ L₂ n₁ n₂ d : ℝ} (hhalf : κ ≤ 1 / 2) (hr : |r₀ - 1| ≤ κ) (hp : ‖(P : ℍ[ℝ]) - 1‖ ≤ κ)
    (r1 : |ρ₁| ≤ L₁) (r2 : |ρ₂| ≤ L₂) (r : L₁ + L₂ ≤ κ) (r12 : |ρ₃ - ρ₁ - ρ₂| ≤ Z)
    (he₁ : ‖(A₁ : ℍ[ℝ]) - 1‖ ≤ n₁) (he₂ : ‖(A₂ : ℍ[ℝ]) - 1‖ ≤ n₂)
    (h₁ : n₁ ≤ κ / 4) (h₂ : n₂ ≤ κ / 4) (h₃ : ‖(A₃ : ℍ[ℝ]) - 1‖ ≤ κ / 2) (hd : ‖(A₃ : ℍ[ℝ]) - A₁ - A₂ + 1‖ ≤ d) :
    |(r₀ + ρ₃) * (1 - ((A₃ * P : UnitQuaternion) : ℍ[ℝ]).re) - (r₀ + ρ₁) * (1 - ((A₁ * P : UnitQuaternion) : ℍ[ℝ]).re) -
        (r₀ + ρ₂) * (1 - ((A₂ * P : UnitQuaternion) : ℍ[ℝ]).re) + r₀ * (1 - (P : ℍ[ℝ]).re) - inner ℝ v w| ≤
      2 * κ * (‖v‖ * ‖w‖) + 2 * (2 * κ * d + ‖(A₁ : ℍ[ℝ]) - 1 - v‖ * n₂ + ‖v‖ * ‖(A₂ : ℍ[ℝ]) - 1 - w‖) +
        κ * Z + L₂ * (2 * κ * n₁) + L₁ * (2 * κ * n₂) := by
  have hκ0 := (norm_nonneg _).trans hp
  have n₂0 := (norm_nonneg _).trans he₂
  set δ := (A₃ : ℍ[ℝ]) - A₁ - A₂ + 1
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hδ : ‖δ‖ ≤ κ := by
    rw [show δ = ((A₃ : ℍ[ℝ]) - 1) - ((A₁ : ℍ[ℝ]) - 1) - ((A₂ : ℍ[ℝ]) - 1) by unfold δ; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) he₂).trans (by linarith))
  let E := 2 * κ * d + ‖(A₁ : ℍ[ℝ]) - 1 - v‖ * n₂ + ‖v‖ * ‖(A₂ : ℍ[ℝ]) - 1 - w‖
  set f₀ := 1 - (P : ℍ[ℝ]).re with hf₀
  set f₁ := 1 - ((A₁ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re with hf₁
  set f₂ := 1 - ((A₂ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re with hf₂
  set f₃ := 1 - ((A₃ * P : BlockAverages.UnitQuaternion) : ℍ[ℝ]).re with hf₃
  have key := abs_defect_secondDifference_sub_inner_le A₁ A₂ A₃ P v w
  set Δ := f₃ - f₁ - f₂ + f₀ with hΔd
  have hκ : |Δ - inner ℝ v w| ≤ E := by
    refine key.trans (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left he₂ (norm_nonneg _))) le_rfl)
    change ‖δ‖ * ‖(P : ℍ[ℝ]) - 1‖ + (‖(A₁ : ℍ[ℝ]) - 1‖ + ‖(A₂ : ℍ[ℝ]) - 1‖) * ‖δ‖ + ‖δ‖ ^ 2 / 2 ≤ 2 * κ * d
    calc
      _ = (‖(P : ℍ[ℝ]) - 1‖ + ‖(A₁ : ℍ[ℝ]) - 1‖ + ‖(A₂ : ℍ[ℝ]) - 1‖ + ‖δ‖ / 2) * ‖δ‖ := by ring
      _ ≤ 2 * κ * d := mul_le_mul (by linarith only [hp, he₁, he₂, h₁, h₂, hδ]) hd
        (norm_nonneg _) (by positivity)
  have hΔn : |Δ| ≤ ‖v‖ * ‖w‖ + E := by simpa only [add_sub_cancel] using add_bound (abs_real_inner_le_norm v w) hκ
  have shift (A : BlockAverages.UnitQuaternion) : 1 - (A : ℍ[ℝ]).re = ‖(A : ℍ[ℝ]) - 1‖ ^ 2 / 2 := by
    linarith [BlockAverages.norm_coe_sub_one_sq A]
  have hf3 : |f₃| ≤ κ := by
    rw [hf₃, shift, abs_of_nonneg (by positivity)]
    have h3 := (BlockAverages.norm_coe_mul_sub_one_le A₃ P).trans (add_le_add h₃ hp)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h3 2, mul_le_mul_of_nonneg_right hhalf hκ0, hκ0]
  have hfk {A : UnitQuaternion} {n : ℝ} (hn : ‖(A : ℍ[ℝ]) - 1‖ ≤ n) (hn' : n ≤ κ / 4) :
      |(1 - ((A * P : UnitQuaternion) : ℍ[ℝ]).re) - f₀| ≤ 2 * κ * n := by
    have h := abs_defect_secondDifference_sub_inner_le 1 1 A P 0 0
    simp only [one_mul, OneMemClass.coe_one, sub_self, norm_zero, add_zero,
      sub_add_cancel, mul_zero, zero_mul, inner_zero_left, sub_zero] at h
    refine h.trans ?_
    calc
      _ = (‖(A : ℍ[ℝ]) - 1‖ / 2 + ‖(P : ℍ[ℝ]) - 1‖) * ‖(A : ℍ[ℝ]) - 1‖ := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hn, hn', hp, hκ0]) hn (norm_nonneg _) (by positivity)
  have e : (r₀ + ρ₃) * f₃ - (r₀ + ρ₁) * f₁ - (r₀ + ρ₂) * f₂ + r₀ * f₀ - inner ℝ v w =
      ((r₀ - 1) + (ρ₁ + ρ₂)) * Δ + (Δ - inner ℝ v w) + f₃ * (ρ₃ - ρ₁ - ρ₂) + ρ₂ * (f₁ - f₀) + ρ₁ * (f₂ - f₀) := by
    rw [hΔd]; ring
  rw [e]
  have coeff := (abs_add_le (r₀ - 1) (ρ₁ + ρ₂)).trans
    (add_le_add hr ((abs_add_le _ _).trans ((add_le_add r1 r2).trans r)))
  have main := add_bound (mul_bound coeff hΔn) hκ
  have cost : (κ + κ) * (‖v‖ * ‖w‖ + E) + E ≤ 2 * κ * (‖v‖ * ‖w‖) + 2 * E := by
    have e0 : 0 ≤ E := by unfold E; positivity
    linarith only [mul_le_of_le_one_left e0 (show κ + κ ≤ 1 by linarith)]
  have weighted := add_bound (main.trans cost) (mul_bound hf3 r12)
  exact add_bound (add_bound weighted (mul_bound r2 (hfk he₁ h₁))) (mul_bound r1 (hfk he₂ h₂))
end YangMills.Construction.SecondDifferences

namespace YangMills.Construction.BlockAverages.ChartFit
open scoped Topology
open NormedSpace
section Jets
noncomputable def TwoJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b c : E) : Prop :=
  AnalyticAt ℝ f 0 ∧ f 0 = a ∧ deriv f 0 = b ∧ deriv (deriv f) 0 = c
variable {E G A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem TwoJet.of_analyticAt {f : ℝ → E} (hf : AnalyticAt ℝ f 0) :
    TwoJet f (f 0) (deriv f 0) (deriv (deriv f) 0) := ⟨hf, rfl, rfl, rfl⟩
theorem TwoJet.const (a : E) : TwoJet (fun _ : ℝ => a) a 0 0 := by
  refine ⟨analyticAt_const, rfl, by simp, by simp⟩
theorem TwoJet.map_clm {f : ℝ → E} {a b c : E} (hf : TwoJet f a b c) (L : E →L[ℝ] G) :
    TwoJet (fun τ => L (f τ)) (L a) (L b) (L c) := by
  obtain ⟨fa, rfl, rfl, rfl⟩ := hf
  have h1 : deriv (fun τ => L (f τ)) =ᶠ[𝓝 0] fun τ => L (deriv f τ) := by
    filter_upwards [fa.eventually_analyticAt] with τ hτ
    exact (L.hasFDerivAt.comp_hasDerivAt τ hτ.differentiableAt.hasDerivAt).deriv
  refine ⟨L.analyticAt _ |>.comp fa, rfl, h1.self_of_nhds, ?_⟩
  rw [h1.deriv_eq]; exact (L.hasFDerivAt.comp_hasDerivAt 0 fa.deriv.differentiableAt.hasDerivAt).deriv
theorem TwoJet.add {f g : ℝ → E} {a b c a' b' c' : E} (hf : TwoJet f a b c) (hg : TwoJet g a' b' c') :
    TwoJet (fun τ => f τ + g τ) (a + a') (b + b') (c + c') := by
  obtain ⟨fa, rfl, rfl, rfl⟩ := hf
  obtain ⟨ga, rfl, rfl, rfl⟩ := hg
  refine ⟨fa.add ga, rfl, deriv_fun_add fa.differentiableAt ga.differentiableAt, ?_⟩
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_add (n := 2) fa.contDiffAt ga.contDiffAt
theorem TwoJet.smul {f : ℝ → E} {a b c : E} (hf : TwoJet f a b c) (r : ℝ) :
    TwoJet (fun τ => r • f τ) (r • a) (r • b) (r • c) := hf.map_clm (r • ContinuousLinearMap.id ℝ E)
theorem TwoJet.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → E} {a b c : ι → E} (h : ∀ i ∈ s, TwoJet
    (f i) (a i) (b i) (c i)) : TwoJet (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TwoJet.const (0 : E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem TwoJet.mul {f g : ℝ → A} {a b c a' b' c' : A} (hf : TwoJet f a b c) (hg : TwoJet g a' b' c') :
    TwoJet (fun τ => f τ * g τ) (a * a') (b * a' + a * b') (c * a' + b * b' + (b * b' + a * c')) := by
  obtain ⟨fa, rfl, rfl, rfl⟩ := hf
  obtain ⟨ga, rfl, rfl, rfl⟩ := hg
  have h1 : deriv (fun τ => f τ * g τ) =ᶠ[𝓝 0] fun τ => deriv f τ * g τ + f τ * deriv g τ := by
    filter_upwards [fa.eventually_analyticAt, ga.eventually_analyticAt] with τ h h'
    exact (h.differentiableAt.hasDerivAt.mul h'.differentiableAt.hasDerivAt).deriv
  refine ⟨fa.mul ga, rfl, h1.self_of_nhds, ?_⟩; rw [h1.deriv_eq]
  have d1 := fa.deriv.differentiableAt.hasDerivAt
  have d2 := ga.deriv.differentiableAt.hasDerivAt
  exact ((d1.mul ga.differentiableAt.hasDerivAt).add ((fa.differentiableAt.hasDerivAt).mul d2)).deriv
theorem TwoJet.sub {f g : ℝ → E} {a b c a' b' c' : E} (hf : TwoJet f a b c) (hg : TwoJet g a' b' c') :
    TwoJet (fun τ => f τ - g τ) (a - a') (b - b') (c - c') := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))
end Jets
theorem expJet (b : ℍ[ℝ]) : TwoJet (fun t : ℝ => exp (t • b)) 1 b (b * b) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => exp (s • b)) (b * exp (t • b)) t := hasDerivAt_exp_smul_const' (𝕂 := ℝ) b t
  have e : deriv (fun t : ℝ => exp (t • b)) = fun t => b * exp (t • b) := funext fun t => (hd t).deriv
  refine ⟨(exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const), by simp, ?_, ?_⟩
  · simp [e]
  · rw [e, ((hd 0).const_mul b).deriv]; simp
end YangMills.Construction.BlockAverages.ChartFit

namespace YangMills.Construction.BlockAverages.HessianLowerBound
theorem deriv_deriv_add_const_mul_sum {ι : Type} (s : Finset ι) (A : ℝ → ℝ) (f : ι → ℝ → ℝ) (a : ℝ)
    (hA : AnalyticAt ℝ A 0) (hf : ∀ c ∈ s, AnalyticAt ℝ (f c) 0) : deriv (deriv fun τ => A τ + a * ∑ c ∈ s, f c τ) 0 =
    deriv (deriv A) 0 + a * ∑ c ∈ s, deriv (deriv (f c)) 0 := ((ChartFit.TwoJet.of_analyticAt hA).add
    ((ChartFit.TwoJet.sum s fun i hi => ChartFit.TwoJet.of_analyticAt (hf i hi)).smul a)).2.2.2
end YangMills.Construction.BlockAverages.HessianLowerBound
