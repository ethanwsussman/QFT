import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import YangMills.Polymers.Chains.CriticalForAllVariationsProof
open scoped Quaternion Topology Classical
namespace YangMills.Construction.BlockAverages.ColdInduction

variable {F : BlockFrame}
section
variable {u ρ t : ℝ}

theorem norm_line_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖(1-u) • x + u • y‖ ≤ ρ := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using convex_closedBall (0 : E) ρ
    (x := x) (y := y) (by simpa [Metric.mem_closedBall] using hx) (by simpa [Metric.mem_closedBall] using hy)
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private structure Along (u ρ n e : ℝ) (x y z : UnitQuaternion) : Prop where
  full : ‖(x : ℍ[ℝ]) - y‖ ≤ n * ρ
  first : ‖(z : ℍ[ℝ]) - x‖ ≤ u * (n * ρ)
  last : ‖(z : ℍ[ℝ]) - y‖ ≤ n * ρ
  err : ‖(z : ℍ[ℝ]) - x - u • ((y : ℍ[ℝ]) - x)‖ ≤ e * (u * ρ ^ 2)

private theorem Along.inv {n e : ℝ} {x y z : UnitQuaternion} (h : Along u ρ n e x y z) : Along u ρ n e x⁻¹ y⁻¹ z⁻¹ := by
  constructor <;> simp only [coe_unitQuaternion_inv, ← star_sub, ← quaternion_star_real_smul, Quaternion.norm_star]
  · exact h.full
  · exact h.first
  · exact h.last
  · exact h.err

private theorem Along.mul {n m e f : ℝ} {x y z a b c : UnitQuaternion}
    (hu : 0 ≤ u) (h : Along u ρ n e x y z) (k : Along u ρ m f a b c) : Along u ρ (n+m) (e+f+n*m) (x*a) (y*b) (z*c) := by
  constructor
  · rw [add_mul]; exact (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add h.full k.full)
  · rw [add_mul, mul_add]
    exact (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add h.first k.first)
  · rw [add_mul]; exact (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans (add_le_add h.last k.last)
  · simp only [Submonoid.coe_mul]
    have eq : (z : ℍ[ℝ])*c - (x : ℍ[ℝ])*a - u • ((y : ℍ[ℝ])*b - (x : ℍ[ℝ])*a) = ((z : ℍ[ℝ])-x-u • ((y : ℍ[ℝ])-x))*c +
      (x : ℍ[ℝ])*((c : ℍ[ℝ])-a-u • ((b : ℍ[ℝ])-a)) + u • (((y : ℍ[ℝ])-x)*((c : ℍ[ℝ])-b)) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [eq, show (e + f + n * m) * (u * ρ ^ 2) = e * (u * ρ ^ 2) + f * (u * ρ ^ 2) + u * (n * ρ * (m * ρ)) by ring]
    refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_
    · simpa only [norm_mul, norm_coe_unitQuaternion, mul_one] using h.err
    · simpa only [norm_mul, norm_coe_unitQuaternion, one_mul] using k.err
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, norm_mul, norm_sub_rev (y : ℍ[ℝ])]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h.full k.last (norm_nonneg _) ((norm_nonneg _).trans h.full)) hu

open ExponentialPowerBounds

private theorem Along.exp {x y : imaginaryQuaternions} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ≤ 1/4)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : Along u ρ 6 12 (expUnit x) (expUnit y) (expUnit ((1-u) • x + u • y)) := by
  let a := (x : ℍ[ℝ])
  let b := (y : ℍ[ℝ])
  let c := (1-u) • a + u • b
  have ha : ‖a‖ ≤ ρ := hx
  have hb : ‖b‖ ≤ ρ := hy
  have hc : ‖c‖ ≤ ρ := norm_line_le hu ha hb
  have hρ₀ := (norm_nonneg _).trans ha; have h₀ := hu.1
  have he : Real.exp ρ ≤ 3 := (Real.exp_le_exp.mpr (show ρ ≤ 1 by linarith)).trans (by linarith [Real.exp_one_lt_d9])
  have he' : Real.exp ρ - 1 ≤ 3 * ρ := (exp_sub_one_le_mul_exp ρ).trans (by nlinarith)
  have hdist : ‖b-a‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith)
  have hca : c-a = u • (b-a) := by unfold c; module
  have hdist' : ‖c-a‖ ≤ u * (2 * ρ) := by
    simpa only [hca, norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀] using mul_le_mul_of_nonneg_left hdist h₀
  have close {d : ℍ[ℝ]} (hd : ‖d‖ ≤ ρ) : ‖NormedSpace.exp d - NormedSpace.exp b‖ ≤ 6 * ρ :=
    (norm_exp_sub_exp_le (𝕂 := ℝ) hd hb).trans
      ((mul_le_mul he ((norm_sub_le _ _).trans (show ‖d‖ + ‖b‖ ≤ 2 * ρ by linarith))
        (norm_nonneg _) (by norm_num)).trans (by linarith))
  refine ⟨close ha, ?_, close hc, ?_⟩
  · exact (norm_exp_sub_exp_le (𝕂 := ℝ) hc ha).trans
      ((mul_le_mul he hdist' (norm_nonneg _) (by norm_num)).trans (by linarith))
  · change ‖NormedSpace.exp c - NormedSpace.exp a - u • (NormedSpace.exp b - NormedSpace.exp a)‖ ≤ _
    have eq : ∀ v w : ℍ[ℝ], v - u • w = (v - (c-a)) - u • (w - (b-a)) := by
      intros; rw [hca]; module
    rw [eq]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
    have i1 := (norm_exp_sub_exp_sub_le (𝕂 := ℝ) hc ha).trans (mul_le_mul he' hdist' (norm_nonneg _) (by positivity))
    have i2 := (norm_exp_sub_exp_sub_le (𝕂 := ℝ) hb ha).trans (mul_le_mul he' hdist (norm_nonneg _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left i2 h₀]

private theorem Along.bond {V : F.GaugeField F.top} {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ≤ 1/4) {x : F.Site F.depth} {i : Fin 4} (hx : ‖w x i‖ ≤ ρ) (hy : ‖w' x i‖ ≤
    ρ) : Along u ρ 6 12 (chartedField w V x i) (chartedField w' V x i) (chartedField ((1-u) • w + u • w') V x i) := by
  have h₀ := hu.1; have hρ₀ := (norm_nonneg _).trans hx
  have same (v : UnitQuaternion) : Along u ρ 0 0 v v v := by constructor <;> simp
  have h := Along.exp hu hρ hx hy
  simp only [chartedField, Pi.add_apply, Pi.smul_apply]; split_ifs
  · simpa only [add_zero, mul_zero] using Along.mul h₀ h (same (V (enclosingCell x) i))
  · constructor <;> simp <;> positivity
  · exact h

variable {S : Finset F.Cell} {V : F.GaugeField F.top} {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
private theorem along_plaquette (hu : u ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ≤ 1/4) (hw : ∀ b ∈ innerBonds S F.depth,
    ‖w b.1 b.2‖ ≤ ρ) (hw' : ∀ b ∈ innerBonds S F.depth, ‖w' b.1 b.2‖ ≤ ρ) {p : F.Site F.depth × Fin 4 × Fin 4}
    (hp : p ∈ innerPlaquettes S F.depth) : Along u ρ 24 264 (plaquetteHolonomy (chartedField w V) p)
    (plaquetteHolonomy (chartedField w' V) p) (plaquetteHolonomy (chartedField ((1-u) • w + u • w') V) p) := by
  obtain ⟨x, μ, ν⟩ := p; simp only [plaquetteHolonomy_eq_four_edges]
  have h (b) (hb : b ∈ innerBonds S F.depth) :=
    Along.bond (V := V) (w := w) (w' := w') (x := b.1) (i := b.2) hu hρ (hw b hb) (hw' b hb)
  obtain ⟨h1,h2,h3,h4⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hp
  have he := Along.mul hu.1 (Along.mul hu.1 (Along.mul hu.1 (h _ h1) (h _ h2)) (h _ h3).inv) (h _ h4).inv
  norm_num only at he; exact he

theorem cold_line (hρ : ρ ≤ 1 / 4) (ht : 1000 * ρ^2 ≤ t)
    (hw : ∀ b ∈ innerBonds S F.depth, ‖w b.1 b.2‖ ≤ ρ) (hw' : ∀ b ∈ innerBonds S F.depth, ‖w' b.1 b.2‖ ≤ ρ)
    (hc : IsCold S F.depth t (chartedField w V)) (hc' : IsCold S F.depth (t/8) (chartedField w' V))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsCold S F.depth t (chartedField ((1-u) • w + u • w') V) := fun p hp => by
  have hr := (along_plaquette (V := V) hu hρ hw hw' hp).err
  have i := hc p hp; have j := hc' p hp
  unfold plaquetteDefect at *
  generalize (plaquetteHolonomy (chartedField w V) p : ℍ[ℝ]) = x at *
  generalize (plaquetteHolonomy (chartedField w' V) p : ℍ[ℝ]) = y at *
  generalize (plaquetteHolonomy (chartedField ((1-u) • w + u • w') V) p : ℍ[ℝ]) = z at *
  have e : z - 1 = ((1-u) • (x-1) + u • (y-1)) + (z-x-u • (y-x)) := by module
  refine e.symm ▸ (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add (norm_add_le _ _) hr) ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
  rcases hu.1.eq_or_lt with he | he
  · simpa [← he] using i
  have h0 := mul_le_mul_of_nonneg_left i.le (sub_nonneg.mpr hu.2)
  linarith [mul_lt_mul_of_pos_left j he, mul_le_mul_of_nonneg_left ht he.le, mul_nonneg he.le (sq_nonneg ρ)]

theorem cold_near_line (hρ : ρ ≤ 1 / 4)
    (hw : ∀ b ∈ innerBonds S F.depth, ‖w b.1 b.2‖ ≤ ρ) (hw' : ∀ b ∈ innerBonds S F.depth, ‖w' b.1 b.2‖ ≤ ρ)
    (hc : IsCold S F.depth t (chartedField w V)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsCold S F.depth (t + u * (24 * ρ)) (chartedField ((1-u) • w + u • w') V) := fun p hp => by
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ((along_plaquette (V := V) hu hρ hw hw' hp).first) (hc p hp)).trans_eq (add_comm _ _))

end
section
open YangMills.Construction.GaugedCriticality
theorem Stationary.prefix {a : ℝ} {S : Finset F.Cell} {X : F.FieldChain} {j : ℕ}
    (h : Stationary a S (j+1) X) : Stationary a S j X := by
  intro Y h0 hf hd; have H := h Y h0 (fun u i hi => hf u i (Nat.le_of_succ_le hi)) hd
  simp only [cost_succ, hf _ j le_rfl, hf _ (j+1) (Nat.le_succ j)] at H
  simpa only [add_sub_cancel_right] using H.sub_const (a * ∑ b ∈ innerBonds S (j+1), blockFit (X j) (X (j+1)) b)
theorem undo_gauge {j : ℕ} (γ : F.Site j → UnitQuaternion) (W : F.GaugeField j) :
    gaugeTransform (fun x => (γ x)⁻¹) (gaugeTransform γ W) = W := by
  funext x i; simp [gaugeTransform, mul_assoc]
theorem lift_gauge {j : ℕ} (γ : F.Site j → UnitQuaternion) (W : F.GaugeField j) :
    gaugeTransform γ (gaugeTransform (fun x => (γ x)⁻¹) W) = W := by
  funext x i; simp [gaugeTransform, mul_assoc]
theorem stationary_of_critical {a : ℝ} {S : Finset F.Cell} {R : F.FieldChain} {U : ChainChart F}
    {V : F.GaugeField F.top} (st : CriticalSetting a S R U V) (Γ : F.SiteGauge)
    (hΓ : ∀ j, j < F.top → ∀ z, Γ j (refineSite z) = Γ (j+1) z * chartGauge R U (j+1) z) :
    Stationary a S F.top (gaugedChainFields (chartChain R U V) Γ) := fun Y h0 hf hd => by
  let W := chartChain R U V; let k := chartGauge R U
  let Z : ℝ → F.FieldChain := fun u j => gaugeTransform (fun x => (Γ j x)⁻¹) (Y u j)
  have hz : Z 0 = W := funext fun j => by
    dsimp [Z]; rw [h0]; exact undo_gauge _ _
  have hf' (u) : Z u F.top = W F.top := by
    dsimp [Z]; rw [hf u F.top le_rfl]; exact undo_gauge _ _
  have hd' (j x i) : AnalyticAt ℝ (fun u => (Z u j x i : ℍ[ℝ])) 0 := by
    simp only [Z, gaugeTransform, Submonoid.coe_mul]
    exact (analyticAt_const.mul (hd j x i)).mul analyticAt_const
  have he (u) : gaugedChainAction a S (Z u) k = cost a S F.top (Y u) := by
    have hy : gaugedChainFields (Z u) Γ = Y u := funext fun j => lift_gauge _ _
    rw [← cost_lift a S (Z u) k Γ hΓ, hy]
  exact (hasDerivAt_zero_of_critical st Z hz hf' hd').congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (he u).symm)

theorem strict_segment {f : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ (fun u => f (x+u)) 0 ∧
    0 < deriv (deriv fun u => f (x+u)) 0) : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    refine strictConvexOn_of_deriv2_pos' (convex_Icc _ _) (@fun x hx => ?_) (@fun x hx => ?_)
    · have hc := (h x hx).1.continuousAt.comp_of_eq (f := fun u => u - x) (continuousAt_id.sub_const x) (sub_self x)
      simpa only [Function.comp_def, add_sub_cancel] using hc.continuousWithinAt (s := Set.Icc 0 1)
    · have hh := (h x hx).2
      rw [show deriv (fun u => f (x+u)) = (fun u => deriv f (x+u)) from
        funext (deriv_comp_const_add f x), deriv_comp_const_add, add_zero] at hh
      exact hh
variable {a t r ρ κ : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
    {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions} (hf : Floor a t r ρ κ S V)
    (hκ : 0 < κ) (hw : SupportedOnChords S w) (hw' : SupportedOnChords S w')
    (hb : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) (hb' : ∀ b ∈ chordBonds S, ‖w' b.1 b.2‖ ≤ ρ)
    (hline : ∀ x ∈ Set.Icc (0 : ℝ) 1, IsCold S F.depth t (chartedField ((1-x) • w + x • w') V))
include hf hκ hw hw' hb hb' hline
theorem strict_energy_segment (hne : w ≠ w') : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x => energy a t r S V (chartLineShift w (w'-w) x)) := by
  let d := w'-w
  have hd : SupportedOnChords S d := fun b hb => by simp [d, hw b hb, hw' b hb]
  have hq : 0 < chordSqNorm S d := by
    by_contra! hn; have eq : chordSqNorm S d = 0 := le_antisymm hn (Finset.sum_nonneg fun b _ => sq_nonneg _)
    apply hne; refine funext fun x => funext fun i => Eq.symm (sub_eq_zero.mp ?_)
    change d x i = 0; by_cases hi : (x,i) ∈ chordBonds S
    · have h := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 eq (x,i) hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    · exact hd (x,i) hi
  let f := fun x => energy a t r S V (chartLineShift w d x); refine strict_segment (f := f) (fun x hx => ?_)
  let z := (1-x) • w + x • w'; have hz : SupportedOnChords S z := fun b hb => by simp [z, hw b hb, hw' b hb]
  have hzb (b) (h : b ∈ chordBonds S) : ‖z b.1 b.2‖ ≤ ρ := norm_line_le hx (hb b h) (hb' b h)
  have h := hf z d hz hd hzb (hline x hx)
  have he : (fun u => f (x+u)) = (fun u => energy a t r S V (chartLineShift z d u)) := funext fun u => by
    change energy _ _ _ _ _ _ = _; congr 1
    change w + (x+u) • d = z + u • d; simp only [z,d]; module
  rw [he]; exact ⟨h.1, (mul_pos hκ hq).trans_le h.2⟩
theorem strict_energy (h0 : HasDerivAt (fun x => energy a t r S V (chartLineShift w (w'-w) x)) 0 0)
    (hne : w ≠ w') : energy a t r S V w < energy a t r S V w' := by
  have := (strict_energy_segment hf hκ hw hw' hb hb' hline hne).lt_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one h0
  rw [slope_def_field, sub_zero, div_one, sub_pos] at this
  change energy a t r S V (w + (0:ℝ) • (w'-w)) < energy a t r S V (w + (1:ℝ) • (w'-w)) at this; simpa using this
end

section
variable {S : Finset F.Cell} {a t r ρ κ : ℝ} {X Y : F.FieldChain} {j : ℕ}
theorem Safe.weaken {t' : ℝ} {j' : ℕ} (h : Safe t r S j X) (ht : t ≤ t') (hj : j' ≤ j) :
    Safe t' r S j' X := fun i hi => ⟨fun p hp => ((h i (hi.trans_le hj)).1 p hp).trans_le ht, (h i (hi.trans_le hj)).2⟩
theorem value_le_cost (hX : Safe t r S j X) : value a t r S j (X j) ≤ cost a S j X := by
  refine ciInf_le (f := fun Y : {Y : F.FieldChain // Y j = X j ∧ Safe t r S j Y} => cost a S j Y.1) ?_ ⟨X, rfl, hX⟩
  refine ⟨minimalAction a S j (X j), ?_⟩; rintro _ ⟨⟨Y,hy,-⟩, rfl⟩
  have h := MinimalChain.minimalAction_le_partialChainAction a S Y j
  rw [hy] at h
  exact h
theorem value_eq_cost (hX : Safe t r S j X) (hle : ∀ Y : F.FieldChain,
    Y j = X j → Safe t r S j Y → cost a S j X ≤ cost a S j Y) : value a t r S j (X j) = cost a S j X := by
  let _ : Nonempty {Y : F.FieldChain // Y j = X j ∧ Safe t r S j Y} := ⟨X, rfl, hX⟩
  exact le_antisymm (value_le_cost (a := a) hX) (le_ciInf fun Y => hle _ Y.2.1 Y.2.2)
theorem IsLeast_zero (t r : ℝ) (S : Finset F.Cell) (X : F.FieldChain) : IsLeast a t r S 0 X := by
  refine ⟨?_, @fun Y hY _ _ => ?_⟩
  · refine value_eq_cost (a := a) (fun i hi => by omega) (fun Y hY _ => ?_); simp [cost, hY]
  · exact ⟨⟨fun _ _ => by rw [hY], fun i hi => by omega⟩, fun i hi => by omega⟩

theorem safe_eventually {Z : ℝ → F.FieldChain} (hd : ∀ i x l, AnalyticAt ℝ (fun u => (Z u i x l : ℍ[ℝ])) 0)
    (h0 : Safe t r S j (Z 0)) : ∀ᶠ u in 𝓝 (0 : ℝ), Safe t r S j (Z u) := by
  have hc (i) : ContinuousAt (fun u => Z u i) 0 := continuousAt_pi.mpr fun x =>
    continuousAt_pi.mpr fun l => tendsto_subtype_rng.mpr (hd i x l).continuousAt
  have hu (i) (hi : i ∈ Finset.range j) :
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ b ∈ innerBonds S (i+1), blockFit (Z u i) (Z u (i+1)) b < r ^ 2 := by
    refine (Finset.eventually_all _).mpr fun b hb => ?_
    have hd' : ContinuousAt (fun u => blockFit (Z u i) (Z u (i+1)) b) 0 :=
      (MinimalChain.continuous_blockFit (T := F.GaugeField i × F.GaugeField (i+1))
        _ _ continuous_fst continuous_snd b).continuousAt.comp (f := fun u => (Z u i, Z u (i+1)))
          ((hc _).prodMk_nhds (hc _))
    exact hd'.eventually (gt_mem_nhds ((h0 i (Finset.mem_range.mp hi)).2 b hb))
  have hv (i) (hi : i ∈ Finset.range j) : ∀ᶠ u in 𝓝 (0 : ℝ), IsCold S i t (Z u i) := by
    refine (Finset.eventually_all _).mpr fun p hp => ?_
    have h : Continuous (fun W : F.GaugeField i => plaquetteDefect W p) :=
      ((continuous_subtype_val.comp (MinimalChain.continuous_pathHolonomy _ _)).sub continuous_const).norm
    exact (h.continuousAt.comp (hc i)).eventually (gt_mem_nhds ((h0 i (Finset.mem_range.mp hi)).1 p hp))
  filter_upwards [(Finset.eventually_all _).mpr hu, (Finset.eventually_all _).mpr hv] with u hu hv
  exact fun i hi => ⟨hv i (Finset.mem_range.mpr hi), hu i (Finset.mem_range.mpr hi)⟩

-- Gauge
variable {V : F.GaugeField F.top} {W W' : F.GaugeField F.depth} {γ : F.Site F.depth → UnitQuaternion}
theorem pinnedCold (he : AgreeOnBonds S F.depth W (gaugeTransform γ W')) (hc : IsCold S F.depth t W') :
    IsCold S F.depth t W := by
  intro p hp
  have eq : plaquetteDefect W p = plaquetteDefect (gaugeTransform γ W') p := by
    simp only [plaquetteDefect, ChartOverTop.plaquetteHolonomy_congr S _ _ he p hp]
  simpa only [eq, GaugeFixing.plaquetteDefect_gaugeTransform] using hc p hp
theorem pinnedFit (hodd : Odd F.blockSide) (hγ : ∀ z ∈ S, γ (cellCentre F.depth z) = 1)
    (he : AgreeOnBonds S F.depth W (gaugeTransform γ W')) (V : F.GaugeField F.top) :
    ∀ b ∈ innerBonds S F.top, blockFit W V b = blockFit W' V b := fun b hb => by
  have hg : ChartCoordinates.GaugeAgreeOnBonds S F.depth W (gaugeTransform γ W') :=
    fun x i hx hx' => he _ (ChartCoordinates.mem_innerBonds hx hx')
  have ht (z) (hz : z ∈ sitesOfCells S F.top) : γ (refineSite z) = 1 := by
    rw [GaugeFixing.refineSite_eq_cellCentre, hγ z (mem_sitesOfCells_top.mp hz)]
  obtain ⟨h,h'⟩ := ChartCoordinates.innerBonds_ends hb
  have e := (gaugeCovarianceStatement_holds F F.depth (Nat.lt_succ_self _) hodd.pos).2.2.2 γ
    (fun _ => 1) W' V b (ht _ h) (ht _ h')
  rw [GaugedCriticality.gaugeTransform_one] at e; refine Eq.trans ?_ e
  simp only [blockFit, ChartCoordinates.contourAverage_congr hodd le_rfl hg hb]
theorem energy_eq (hodd : Odd F.blockSide) (a t r : ℝ) {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} (hγ : ∀ z ∈
    S, γ (cellCentre F.depth z) = 1) (he : AgreeOnBonds S F.depth (chartedField w V) (gaugeTransform γ W')) :
    energy a t r S V w = value a t r S F.depth W' + a * ∑ b ∈ innerBonds S F.top, blockFit W' V b := by
  unfold energy
  rw [value_of_agree_gauge hodd a t r S F.depth (Nat.le_succ _) γ he, Finset.sum_congr rfl (pinnedFit hodd hγ he V)]
theorem energy_le (hodd : Odd F.blockSide) (hX : Safe t r S F.depth X) {w : F.Site F.depth → Fin 4 →
    imaginaryQuaternions} (hγ : ∀ z ∈ S, γ (cellCentre F.depth z) = 1) (he : AgreeOnBonds S F.depth
    (chartedField w (X F.top)) (gaugeTransform γ (X F.depth))) : energy a t r S (X F.top) w ≤ cost a S F.top X := by
  rw [energy_eq hodd _ _ _ hγ he, cost_succ]; exact add_le_add_left (value_le_cost (a := a) hX) _
theorem analyticAt_chartLine (V : F.GaugeField F.top)
    (w d : F.Site F.depth → Fin 4 → imaginaryQuaternions) (x : F.Site F.depth) (i : Fin 4) :
    AnalyticAt ℝ (fun u => (chartedField (chartLineShift w d u) V x i : ℍ[ℝ])) 0 := by
  apply analyticAt_chartedField_of_not_tree (V := fun _ => V) (w := chartLineShift w d)
  · intro y l _; simp only [chartLineShift, Submodule.coe_add, Submodule.coe_smul_of_tower]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  · exact fun _ _ => analyticAt_const

theorem stationary_energy (hodd : Odd F.blockSide)
    (hX : Safe t r S F.depth X) (hst : Stationary a S F.top X) {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hγ : ∀ z ∈ S, γ (cellCentre F.depth z) = 1)
    (he : AgreeOnBonds S F.depth (chartedField w (X F.top)) (gaugeTransform γ (X F.depth)))
    (heq : energy a t r S (X F.top) w = cost a S F.top X) (d : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (hd : AnalyticAt ℝ (fun u => energy a t r S (X F.top) (chartLineShift w d u)) 0) :
    HasDerivAt (fun u => energy a t r S (X F.top) (chartLineShift w d u)) 0 0 := by
  let A := fun u => chartedField (chartLineShift w d u) (X F.top)
  let W : ℝ → F.GaugeField F.depth := fun u x i =>
    if (x,i) ∈ innerBonds S F.depth then gaugeTransform (fun y => (γ y)⁻¹) (A u) x i else X F.depth x i
  let Z := fun u => Function.update X F.depth (W u)
  have e0 : chartLineShift w d 0 = w := by funext x i; simp [chartLineShift]
  have hz : Z 0 = X := by
    have hw : W 0 = X F.depth := by
      funext x i; dsimp [W, A]; split_ifs with hb
      · rw [e0]; change (γ x)⁻¹ * chartedField w (X F.top) x i * _ = _
        simpa only [he (x,i) hb] using! congrFun (congrFun (undo_gauge γ (X F.depth)) x) i
      · rfl
    rw [show Z 0 = Function.update X F.depth (W 0) from rfl, hw, Function.update_eq_self]
  have hz' (u i) (hi : F.top ≤ i) : Z u i = X i := Function.update_of_ne (Nat.ne_of_gt hi) _ _
  have hzd (j x i) : AnalyticAt ℝ (fun u => (Z u j x i : ℍ[ℝ])) 0 := by
    by_cases hj : j = F.depth
    · subst j; simp only [Z, Function.update_self, W]; split_ifs
      · have hA := analyticAt_chartLine (X F.top) w d x i
        simp only [gaugeTransform, Submonoid.coe_mul]; exact (analyticAt_const.mul hA).mul analyticAt_const
      · exact analyticAt_const
    · simp only [Z, Function.update_of_ne hj]; exact analyticAt_const
  let f := fun u => energy a t r S (X F.top) (chartLineShift w d u)
  have hm : IsLocalMin (fun u => cost a S F.top (Z u) - f u) 0 := by
    filter_upwards [safe_eventually (Z := Z) hzd (show Safe t r S F.depth (Z 0) by rwa [hz])] with u hu
    change cost a S F.top (Z 0) - energy a t r S (X F.top) (chartLineShift w d 0) ≤ _
    rw [hz, e0, heq, sub_self, sub_nonneg]
    have hh : AgreeOnBonds S F.depth (A u) (gaugeTransform γ (Z u F.depth)) := by
      intro b hb
      simp only [Z,Function.update_self,gaugeTransform,W,if_pos hb,inv_inv,mul_assoc]; simp
    have hL := energy_le (a := a) hodd hu (w := chartLineShift w d u) hγ (by rw [hz' u _ le_rfl]; exact hh)
    rwa [hz' u _ le_rfl] at hL
  have he' := hm.hasDerivAt_eq_zero ((hst Z hz hz' hzd).sub hd.differentiableAt.hasDerivAt)
  have hg := hd.differentiableAt.hasDerivAt; rwa [← sub_eq_zero.mp he'] at hg
end
theorem commonChart {S : Finset F.Cell} {W X Y : F.GaugeField F.depth} {γ δ : F.Site F.depth → UnitQuaternion}
    (hγ : ∀ z ∈ S, γ (cellCentre F.depth z) = 1) (hδ : ∀ z ∈ S, δ (cellCentre F.depth z) = 1)
    (hx : AgreeOnBonds S F.depth W (gaugeTransform γ X)) (hy : AgreeOnBonds S F.depth W (gaugeTransform δ Y)) :
    ∃ g : F.Site F.depth → UnitQuaternion, (∀ z ∈ sitesOfCells S F.top, g (refineSite z) = 1) ∧
      AgreeOnBonds S F.depth Y (gaugeTransform g X) := by
  refine ⟨fun x => (δ x)⁻¹ * γ x, fun z hz => ?_, fun b hb => ?_⟩
  · have hs := mem_sitesOfCells_top.mp hz
    simp only [GaugeFixing.refineSite_eq_cellCentre, hγ z hs, hδ z hs, inv_one, mul_one]
  · have h := (hy b hb).symm.trans (hx b hb); unfold gaugeTransform at h ⊢
    calc
      _ = (δ b.1)⁻¹ * (δ b.1 * Y b.1 b.2 * (δ (b.1 + unitStep F.depth b.2))⁻¹) *
          δ (b.1 + unitStep F.depth b.2) := by group
      _ = _ := by rw [h]; group
theorem bound_total {S : Finset F.Cell} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {ρ : ℝ}
    (hw : SupportedOnChords S w) (hρ : 0 ≤ ρ) (hb : ∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) :
    ∀ b : F.Site F.depth × Fin 4, ‖w b.1 b.2‖ ≤ ρ := fun b => by
  by_cases h : b ∈ chordBonds S
  · exact hb b h
  · simpa [hw b h] using hρ

theorem leastStep (hodd : Odd F.blockSide) {a t r ρ κ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 4) (ht' : 1000 * ρ ^ 2 ≤ t) (hκ : 0 < κ) (S : Finset F.Cell) (X : F.FieldChain)
    (hX : Safe (t/8) r S F.top X) (hst : Stationary a S F.top X) (hc : Coordinates t r ρ S (X F.top))
    (hf : Floor a t r ρ κ S (X F.top)) (ih : IsLeast a t r S F.depth X) : IsLeast a t r S F.top X := by
  have hx := hX.weaken (show t/8 ≤ t by linarith) le_rfl
  have hj : F.depth < F.top := Nat.lt_succ_self _
  obtain ⟨w,γ,hw,hb,hγ,he⟩ := hc _ (hx _ hj).1 (hx _ hj).2
  have hc' := pinnedCold he (hx _ hj).1
  have heq : energy a t r S (X F.top) w = cost a S F.top X := by rw [energy_eq hodd _ _ _ hγ he, ih.1, cost_succ]
  have key (Y : F.FieldChain) (hy : Y F.top = X F.top) (hY : Safe t r S F.top Y) (hle : cost a S F.top Y ≤
    cost a S F.top X) : EqualTerms S F.top X Y ∧ ∀ i, F.top = i + 1 → ∃ γ : F.Site i → UnitQuaternion,
    (∀ z ∈ sitesOfCells S (i+1), γ (refineSite z) = 1) ∧ AgreeOnBonds S i (Y i) (gaugeTransform γ (X i)) := by
    obtain ⟨u,δ,hu,hb',hδ,he'⟩ := hc _ (hY _ hj).1 (by rw [← hy]; exact (hY _ hj).2)
    have hy' := hY.weaken le_rfl hj.le
    have hue : u = w := by
      by_contra hn; have hd : SupportedOnChords S (u-w) := fun b h => by simp [hu b h, hw b h]
      have hs := stationary_energy hodd (hx.weaken le_rfl hj.le) hst hγ he heq (u-w) (hf _ _ hw hd hb hc').1
      have hl (x) (h : x ∈ Set.Icc (0:ℝ) 1) : IsCold S F.depth t (chartedField ((1-x) • w + x • u) (X F.top)) := by
        have h' : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
        have hl' := cold_line hρ' ht' (fun b _ => bound_total hu hρ.le hb' b)
          (fun b _ => bound_total hw hρ.le hb b) (pinnedCold he' (hY _ hj).1) (pinnedCold he (hX _ hj).1) h'
        rwa [sub_sub_cancel, add_comm] at hl'
      have hlt := strict_energy hf hκ hw hu hb hb' hl hs (Ne.symm hn)
      have hul := energy_le (a := a) hodd hy' (w := u) hδ (by rw [hy]; exact he')
      rw [hy] at hul; exact (not_lt.mpr (hul.trans (hle.trans_eq heq.symm))) hlt
    subst u
    have hefit (b) (hb : b ∈ innerBonds S F.top) :
        blockFit (X F.depth) (X F.top) b = blockFit (Y F.depth) (Y F.top) b := by
      rw [hy, ← pinnedFit hodd hγ he _ _ hb, pinnedFit hodd hδ he' _ _ hb]
    have hcost : cost a S F.depth Y ≤ cost a S F.depth X := by
      rw [cost_succ, cost_succ, Finset.sum_congr rfl hefit] at hle; exact le_of_add_le_add_right hle
    obtain ⟨g,-,hg⟩ := commonChart hδ hγ he' he
    obtain ⟨Z,hz,hZ,hZc,hZt⟩ := liftChain hodd a t r S _ hj.le Y hy' (X F.depth) g hg
    obtain ⟨⟨hp,hf'⟩,-⟩ := ih.2 Z hz hZ (hZc.trans_le hcost)
    refine ⟨⟨fun p h => (hp p h).trans (hZt.1 p h), @fun i hi => ?_⟩, @fun i hi => ?_⟩
    · rcases (Nat.le_of_lt_succ hi).eq_or_lt with h | h
      · subst i; exact hefit
      · exact fun b hb => (hf' _ h b hb).trans (hZt.2 _ h b hb)
    · obtain rfl : F.depth = i := Nat.succ.inj hi; exact commonChart hγ hδ he he'
  refine ⟨value_eq_cost (a := a) hx ?_, key⟩
  exact @fun Y hy hY => le_of_not_gt fun h => h.ne ((key Y hy hY h.le).1.cost_eq a).symm
end YangMills.Construction.BlockAverages.ColdInduction
