import YangMills.Minimizers.Chains.FactsOfTheLogarithm
import YangMills.Minimizers.Chains.EvaluationsOfAChain
open scoped Quaternion
namespace YangMills.Construction.TorusFields
open YangMills.Construction.BlockAverages
variable {n : ℕ}
alias coe_inv_unitQuaternion := _root_.YangMills.Construction.BlockAverages.coe_unitQuaternion_inv
theorem norm_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := by apply BlockAverages.norm_coe_unitQuaternion
theorem re_star_mul_inv_inv (q : ℍ[ℝ]) (v : UnitQuaternion) :
    (star q * (((v⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = (q * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by
  rw [inv_inv, coe_inv_unitQuaternion, GaugedChains.quaternion_re_mul_comm, ← Quaternion.re_star, star_mul, star_star]

theorem curvature_le_add_bondDifferences {N : ℕ} (A B : TorusField N) (x : TorusSite N) (μ ν : Fin 4) :
    curvature A x μ ν ≤ curvature B x μ ν + (‖(A x μ : ℍ[ℝ]) - B x μ‖ + ‖(A (x + TorusFields.unitStep N μ) ν : ℍ[ℝ]) -
    B (x + TorusFields.unitStep N μ) ν‖ + ‖(A (x + TorusFields.unitStep N ν) μ : ℍ[ℝ]) -
    B (x + TorusFields.unitStep N ν) μ‖ + ‖(A x ν : ℍ[ℝ]) - B x ν‖) := by
  have norm_inv_sub_inv (g h : UnitQuaternion) :
      ‖((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ((h⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ = ‖(g : ℍ[ℝ]) - h‖ := by
    rw [coe_inv_unitQuaternion, coe_inv_unitQuaternion, ← star_sub, norm_star]
  rw [add_comm (curvature B x μ ν)]; unfold curvature holonomy

  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((B x μ * B (x + TorusFields.unitStep N μ) ν * (B (x + TorusFields.unitStep N ν) μ)⁻¹ *
      (B x ν)⁻¹ : UnitQuaternion) : ℍ[ℝ]) _).trans (add_le_add ?_ le_rfl)
  refine (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add ?_ (norm_inv_sub_inv _ _).le)  -- inverse edge at x
  refine (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add ?_ (norm_inv_sub_inv _ _).le)  -- inverse edge at x + ν
  exact ChartOverTop.coe_mul_sub_mul_le _ _ _ _
theorem sq_norm_unitQuaternion_sub_one (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 * (1 - (g : ℍ[ℝ]).re) := by
  rw [BlockAverages.norm_unitQuaternion_sub_one_sq]; ring
theorem plaquetteEnergy_eq_curvature_sq (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) :
    plaquetteEnergy U x μ ν = curvature U x μ ν ^ 2 / 2 := by
  unfold plaquetteEnergy curvature; rw [sq_norm_unitQuaternion_sub_one]; ring
theorem plaquetteEnergy_nonneg (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : 0 ≤ plaquetteEnergy U x μ ν :=
  le_of_le_of_eq (by positivity) (plaquetteEnergy_eq_curvature_sq _ _ _ _).symm
theorem actionAtLevel_nonneg [NeZero n] {a : ℝ} (ha : 0 ≤ a) (L : ℕ) :
    ∀ (t : ℕ) (S : Finset (TorusSite n)) (W : TorusField n), 0 ≤ actionAtLevel a L t S W
  | 0, _, W => Finset.sum_nonneg fun _ _ => plaquetteEnergy_nonneg W _ _ _
  | _ + 1, _, _ => MinimalChain.minimalAction_nonneg a ha _ _ _
theorem re_unitQuaternion_conj (g h : UnitQuaternion) : ((g * h * g⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = (h : ℍ[ℝ]).re := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, GaugedChains.quaternion_re_mul_comm, ← mul_assoc,
    GaugeFixing.coe_inv_mul_coe, one_mul]
/-- Uniform control of the curvature bounds the action of an entire torus. -/
theorem wilsonAction_le_of_curvature [NeZero n] (U : TorusField n) (r : ℝ)
    (hr : ∀ x μ ν, μ < ν → curvature U x μ ν ≤ r) : wilsonAction Finset.univ U ≤ 8 * r ^ 2 * (n : ℝ) ^ 4 := by
  let P := plaquettesIn (Finset.univ : Finset (TorusSite n))
  have hsize : (P.card : ℝ) ≤ (n : ℝ) ^ 4 * 16 := by
    have h : (P.card : ℝ) ≤ Fintype.card (TorusPlaquette n) := by exact_mod_cast Finset.card_le_univ P
    simpa [TorusPlaquette, TorusSite, ZMod.card] using h
  calc
    wilsonAction Finset.univ U ≤ ∑ _p ∈ P, r ^ 2 / 2 := by
      refine Finset.sum_le_sum fun p hp => ?_; rw [plaquetteEnergy_eq_curvature_sq]
      have h := hr p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2.1
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)
    _ = (P.card : ℝ) * (r ^ 2 / 2) := by simp
    _ ≤ (n : ℝ) ^ 4 * 16 * (r ^ 2 / 2) := by gcongr
    _ = _ := by ring

theorem holonomy_gaugeTransform (g : TorusSite n → UnitQuaternion) (U : TorusField n)
    (x : TorusSite n) (μ ν : Fin 4) : holonomy (gaugeTransform g U) x μ ν = g x * holonomy U x μ ν * (g x)⁻¹ := by
  unfold holonomy gaugeTransform
  have e1 : x + unitStep n μ + unitStep n ν = x + unitStep n ν + unitStep n μ := by abel
  simp only [mul_inv_rev, inv_inv, e1]; group
theorem plaquetteEnergy_gaugeTransform (g : TorusSite n → UnitQuaternion) (U : TorusField n)
    (x : TorusSite n) (μ ν : Fin 4) : plaquetteEnergy (gaugeTransform g U) x μ ν = plaquetteEnergy U x μ ν := by
  unfold plaquetteEnergy; rw [holonomy_gaugeTransform, re_unitQuaternion_conj]
theorem curvature_gaugeTransform (g : TorusSite n → UnitQuaternion) (U : TorusField n)
    (x : TorusSite n) (μ ν : Fin 4) : curvature (gaugeTransform g U) x μ ν = curvature U x μ ν := by
  have h1 := plaquetteEnergy_gaugeTransform g U x μ ν
  rw [plaquetteEnergy_eq_curvature_sq, plaquetteEnergy_eq_curvature_sq] at h1
  have h2 : curvature (gaugeTransform g U) x μ ν ^ 2 = curvature U x μ ν ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
theorem holonomy_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) :
    holonomy (translate u U) x μ ν = holonomy U (x + u) μ ν := by
  unfold holonomy translate; have e1 : x + unitStep n μ + u = x + u + unitStep n μ := by abel
  rw [e1, (show x + unitStep n ν + u = x + u + unitStep n ν by abel)]
theorem curvature_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) :
    curvature (translate u U) x μ ν = curvature U (x + u) μ ν := by unfold curvature; rw [holonomy_translate]
theorem plaquetteEnergy_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) :
    plaquetteEnergy (translate u U) x μ ν = plaquetteEnergy U (x + u) μ ν := by
  unfold plaquetteEnergy; rw [holonomy_translate]
theorem continuous_curvature (x : TorusSite n) (μ ν : Fin 4) : Continuous fun U : TorusField n => curvature U x μ ν :=
  ((show Continuous fun U : TorusField n => ((holonomy U x μ ν : UnitQuaternion) : ℍ[ℝ]) from
    continuous_subtype_val.comp (show Continuous fun U : TorusField n => holonomy U x μ ν by
      unfold holonomy
      fun_prop)).sub continuous_const).norm
theorem continuous_plaquetteEnergy (x : TorusSite n) (μ ν : Fin 4) :
    Continuous fun U : TorusField n => plaquetteEnergy U x μ ν := by
  simp only [plaquetteEnergy_eq_curvature_sq]; exact ((continuous_curvature x μ ν).pow 2).div_const 2
theorem continuous_wilsonAction [NeZero n] (S : Finset (TorusSite n)) : Continuous (wilsonAction S) :=
  continuous_finsetSum _ fun p _ => continuous_plaquetteEnergy p.1 p.2.1 p.2.2
theorem holonomy_trivialField (x : TorusSite n) (μ ν : Fin 4) :
    holonomy (trivialField n) x μ ν = 1 := by simp [holonomy, trivialField]
theorem wilsonAction_trivialField [NeZero n] (S : Finset (TorusSite n)) : wilsonAction S (trivialField n) = 0 := by
  simp [wilsonAction, plaquetteEnergy, holonomy_trivialField]
theorem wilsonAction_gaugeTransform [NeZero n] (S : Finset (TorusSite n))
    (g : TorusSite n → UnitQuaternion) (U : TorusField n) : wilsonAction S (gaugeTransform g U) = wilsonAction S U := by
  simp [wilsonAction, plaquetteEnergy_gaugeTransform]
theorem expUnit_zero : expUnit 0 = 1 := YangMills.Construction.BlockAverages.expUnit_at_zero
theorem perturb_apply_of_ne {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (t : Fin k → ℝ) (U : TorusField n) (b : TorusBond n) (hb : ∀ l, c l ≠ b) : perturb c X t U b.1 b.2 = U b.1 b.2 := by
  unfold perturb
  rw [(show (∑ l, if c l = (b.1, b.2) then t l • X l else 0) = (0 : imaginaryQuaternions) from
    Finset.sum_eq_zero fun l _ => if_neg (hb l)), expUnit_zero, one_mul]
theorem continuous_perturb {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (U : TorusField n) : Continuous fun t : Fin k → ℝ => perturb c X t U := by
  refine continuous_pi fun x => continuous_pi fun i => Continuous.mul (continuous_expUnit.comp ?_) continuous_const
  refine continuous_finsetSum _ fun l _ => ?_; split_ifs
  · exact (continuous_apply l).smul continuous_const
  · exact continuous_const
theorem perturb_zero {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (U : TorusField n) : perturb c X (0 : Fin k → ℝ) U = U := by
  unfold perturb; funext x i; simp [expUnit_zero]
theorem curvature_le_add_of_close_on_vertices {m : ℕ} {W W' : TorusField m} {ε : ℝ} {P : TorusSite m → Prop}
    {x : TorusSite m} {μ ν : Fin 4} (hW : ∀ y i, P y → P (y + unitStep m i) → ‖(W y i : ℍ[ℝ]) - W' y i‖ ≤ ε)
    (h : ∀ z ∈ plaquetteVertices x μ ν, P z) : curvature W x μ ν ≤ curvature W' x μ ν + 4 * ε := by
  have h₁ := h x (by simp [plaquetteVertices])
  have h₂ := h (x + unitStep m μ) (by simp [plaquetteVertices])
  have h₃ := h (x + unitStep m ν) (by simp [plaquetteVertices])
  have h₄ := h (x + unitStep m μ + unitStep m ν) (by simp [plaquetteVertices])
  have h₅ : P (x + unitStep m ν + unitStep m μ) := by rwa [add_right_comm]
  refine (curvature_le_add_bondDifferences W W' x μ ν).trans ?_
  linarith [hW x μ h₁ h₂, hW _ ν h₂ h₄, hW _ μ h₃ h₅, hW x ν h₁ h₃]
end YangMills.Construction.TorusFields
