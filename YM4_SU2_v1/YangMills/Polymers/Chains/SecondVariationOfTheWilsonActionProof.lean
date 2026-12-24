import YangMills.Polymers.Chains.LeastQuarticGaugeProof
import YangMills.Polymers.Chains.CurlOfTheTopAverageProof
noncomputable section
open scoped Quaternion
open NormedSpace
namespace YangMills.Construction.BlockAverages.WilsonSecondVariation
variable {F : BlockFrame}
theorem exp_adjointAction_mul (h : UnitQuaternion) (b : ℍ[ℝ]) :
    exp (_root_.YangMills.Construction.BlockAverages.adjointAction h b) * (h : ℍ[ℝ]) = (h : ℍ[ℝ]) * exp b := by
  have e : BlockAverages.adjointAction h b = QuaternionLog.unitConj (h : ℍ[ℝ]) b := rfl
  rw [e, QuaternionLog.exp_unitConj (BlockAverages.norm_coe_unitQuaternion h)]
  simp only [QuaternionLog.unitConj, mul_assoc]
  rw [QuaternionLog.star_mul_self_of_norm_eq_one (BlockAverages.norm_coe_unitQuaternion h), mul_one]
variable {j : ℕ}
theorem linkValue_expRotatedField (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (τ : ℝ)
    (x : F.Site j) (st : PathStep) :
    ((linkValue (expRotatedField (fun x i => τ • v x i) X) x st : UnitQuaternion) : ℍ[ℝ]) =
      exp (τ • linkValueVariation X v x st) * ((linkValue X x st : UnitQuaternion) : ℍ[ℝ]) := by
  unfold linkValue linkValueVariation; by_cases h : st.2
  · simp only [h, if_true, expRotatedField]; rfl
  · simp only [h, Bool.false_eq_true, if_false, expRotatedField, mul_inv_rev, LeastQuarticGauge.expUnit_inv]
    set g := X (x - unitStep j st.1) st.1; set u := v (x - unitStep j st.1) st.1
    have e : τ • -BlockAverages.adjointAction g⁻¹ (u : ℍ[ℝ]) =
        BlockAverages.adjointAction g⁻¹ (((-(τ • u) : imaginaryQuaternions)) : ℍ[ℝ]) := by
      rw [Submodule.coe_neg, Submodule.coe_smul, PatchForms.adjointAction_apply_neg,
        BlockAverages.adjointAction_smul, smul_neg]
    rw [e, exp_adjointAction_mul]; rfl
def bondsAlongPath : F.Site j → List PathStep → List (F.Site j × Fin 4)
  | _, [] => []
  | x, st :: r => (if st.2 then (x, st.1) else (x - unitStep j st.1, st.1)) ::
      bondsAlongPath (x + stepDisplacement j st) r
open ChartFit

/-- Propagate both derivatives along the path, factoring out the original holonomy on the right. -/
theorem pathJet (X : F.GaugeField j) (v : F.Site j → Fin 4 → imaginaryQuaternions) (l : List PathStep) (x : F.Site j) :
    let P := ((pathHolonomy X x l : UnitQuaternion) : ℍ[ℝ])
    let u := pathHolonomyVariation X v x l
    let M := ((bondsAlongPath x l).map fun b => ‖v b.1 b.2‖).sum
    ∃ d : ℍ[ℝ], TwoJet (fun t : ℝ =>
      ((pathHolonomy (expRotatedField (fun y i => t • v y i) X) x l : UnitQuaternion) : ℍ[ℝ]))
      P (u * P) (d * P) ∧ d.re = -‖u‖ ^ 2 ∧ ‖d‖ ≤ M ^ 2 ∧ ‖u‖ ≤ M ∧ u.re = 0 := by
  induction l generalizing x with
  | nil =>
    refine ⟨0, ?_, by simp [pathHolonomyVariation], by simp [bondsAlongPath],
      by simp [pathHolonomyVariation, bondsAlongPath], rfl⟩
    simpa only [pathHolonomy, pathHolonomyVariation, Submonoid.coe_one, zero_mul] using TwoJet.const (1 : ℍ[ℝ])
  | cons st l ih =>
    let y := x + stepDisplacement j st; obtain ⟨d, hjet, hd, hnd, hnu, hu⟩ := ih y
    let h := linkValue X x st; let b := linkValueVariation X v x st
    let c := adjointAction h (pathHolonomyVariation X v y l); let D := adjointAction h d
    let M := ((bondsAlongPath y l).map fun z => ‖v z.1 z.2‖).sum
    have hb : b.re = 0 := ChartFit.re_linkValueVariation X v x st
    have hc : c.re = 0 := re_adjointAction h hu
    have hD : D.re = -‖c‖ ^ 2 := by
      simp only [D, c, PlaquetteLinearization.adjointAction_re, norm_adjointAction, hd]
    have hnD : ‖D‖ ≤ M ^ 2 := (norm_adjointAction h d).le.trans hnd
    have hnc : ‖c‖ ≤ M := (norm_adjointAction h _).le.trans hnu
    have he : ((bondsAlongPath x (st :: l)).map fun z => ‖v z.1 z.2‖).sum = ‖b‖ + M :=
      congrArg (fun t => t + M) (ChartFit.norm_linkValueVariation X v x st).symm
    refine ⟨b*b + b*c + (b*c + D), ?_, ?_, ?_, ?_, ?_⟩
    · have push (h : UnitQuaternion) (q r : ℍ[ℝ]) : adjointAction h q * ((h : ℍ[ℝ]) * r) = (h : ℍ[ℝ]) * (q * r) := by
        rw [adjointAction, mul_assoc, ← mul_assoc ((h⁻¹ : UnitQuaternion) : ℍ[ℝ]),
          GaugeFixing.coe_inv_mul_coe, one_mul, mul_assoc]
      have a := ((expJet b).mul (TwoJet.const (h : ℍ[ℝ]))).mul hjet
      simp only [pathHolonomy, pathHolonomyVariation, BlockLines.coe_unitQuaternion_mul, linkValue_expRotatedField,
        b, c, D, y, h, add_mul, mul_assoc, push, zero_mul, mul_zero, add_zero, one_mul] at a ⊢
      exact a
    · change (b*b + b*c + (b*c + D)).re = -‖b+c‖ ^ 2
      simp only [Quaternion.re_add, hD, LeastQuarticGauge.re_mul_self_of_re_eq_zero b hb,
        norm_add_sq_real, Quaternion.inner_def, Quaternion.star_eq_neg.mpr hc, mul_neg, Quaternion.re_neg]
      ring
    · rw [he]; have h₁ := norm_add_le_of_le (norm_add_le (b*b) (b*c)) (norm_add_le (b*c) D)
      simp only [norm_mul] at h₁; exact h₁.trans (by nlinarith [mul_le_mul_of_nonneg_left hnc (norm_nonneg b)])
    · simpa only [he] using! (norm_add_le b c).trans (add_le_add le_rfl hnc)
    · change (b+c).re = 0; rw [Quaternion.re_add, hb, hc, add_zero]

def edge₁ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1, p.2.1)
def edge₂ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1 + unitStep j p.2.1, p.2.2)
def edge₃ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1 + unitStep j p.2.2, p.2.1)
def edge₄ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1, p.2.2)
theorem bondsAlongPath_boundary (p : F.Site j × Fin 4 × Fin 4) : bondsAlongPath p.1
    [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] = [edge₁ p, edge₂ p, edge₃ p, edge₄ p] := by
  have e3 : p.1 + unitStep j p.2.1 + unitStep j p.2.2 - unitStep j p.2.1 = p.1 + unitStep j p.2.2 := by abel
  have e4 : p.1 + unitStep j p.2.1 + unitStep j p.2.2 + -unitStep j p.2.1 - unitStep j p.2.2 = p.1 := by abel
  simp [bondsAlongPath, stepDisplacement, edge₁, edge₂, edge₃, edge₄, e3, e4]
abbrev boundarySteps (p : F.Site j × Fin 4 × Fin 4) : List PathStep :=
  [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
theorem analyticOnBondSets_wilsonAction (S : Finset F.Cell) (U : F.GaugeField 0) :
    AnalyticOnBondSets (wilsonAction S) U := fun c => Finset.analyticAt_fun_sum _ fun p _ => by
  exact analyticAt_const.sub ((ChartCoordinates.reCLM.analyticAt _).comp
    ((ColdStepAtMirrorFrames.leftTranslate_analytic c U).analyticAt_path (boundarySteps p) p.1))

/-- The first derivative is already part of the path jet for the second variation. -/
theorem hasDerivAt_wilsonAction (S : Finset F.Cell) (U : F.GaugeField 0) (v : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    HasDerivAt (fun t : ℝ => wilsonAction S (expRotatedField (fun x i => t • v x i) U))
      (∑ p ∈ innerPlaquettes S 0, - (linearizedCurl U v p * (plaquetteHolonomy U p : ℍ[ℝ])).re) 0 := by
  refine HasDerivAt.fun_sum fun p _ => ?_
  obtain ⟨_, h, -⟩ := pathJet U v (boundarySteps p) p.1
  have hd := h.1.differentiableAt.hasDerivAt; rw [h.2.2.1] at hd
  have hc : pathHolonomyVariation U v p.1 (boundarySteps p) = linearizedCurl U v p :=
    TopAverageCurl.variationCurl_eq_covariantCurlAt U v p
  rw [hc] at hd; exact (ChartCoordinates.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).const_sub 1

theorem wilsonActionSecondVariation : wilsonActionSecondVariationStatement := fun F S σ U hσ hcold => by
  refine ⟨analyticOnBondSets_wilsonAction S U, fun v => ?_⟩
  classical
  choose d jets hd hnd hnu hu using fun p : F.Site 0 × Fin 4 × Fin 4 => pathJet U v (boundarySteps p) p.1
  let g := fun p : F.Site 0 × Fin 4 × Fin 4 => ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ])
  have jet (p : F.Site 0 × Fin 4 × Fin 4) : TwoJet (fun t : ℝ => 1 - ((plaquetteHolonomy
        (expRotatedField (fun x i => t • v x i) U) p : UnitQuaternion) : ℍ[ℝ]).re)
      (1 - (g p).re) (-(variationCurl U v p * g p).re) (-(d p * g p).re) := by
    simpa only [zero_sub] using! (TwoJet.const (1 : ℝ)).sub ((jets p).map_clm ChartCoordinates.reCLM)
  have total := TwoJet.sum (innerPlaquettes S 0) (fun p _ => jet p)
  unfold wilsonAction; rw [total.2.2.1, total.2.2.2]
  have hper (p) (hp : p ∈ innerPlaquettes S 0) :
      ‖variationCurl U v p‖ ^ 2 - σ * (4 * (‖v (edge₁ p).1 (edge₁ p).2‖ ^ 2 + ‖v (edge₂ p).1 (edge₂ p).2‖ ^ 2 +
          ‖v (edge₃ p).1 (edge₃ p).2‖ ^ 2 + ‖v (edge₄ p).1 (edge₄ p).2‖ ^ 2)) ≤
        -(d p * g p).re ∧
      |(variationCurl U v p * g p).re| ≤ σ * (‖v (edge₁ p).1 (edge₁ p).2‖ + ‖v (edge₂ p).1 (edge₂ p).2‖ +
          ‖v (edge₃ p).1 (edge₃ p).2‖ + ‖v (edge₄ p).1 (edge₄ p).2‖) := by
    have e3 := hnd p; have en := hnu p
    simp only [boundarySteps, bondsAlongPath_boundary, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ← add_assoc] at e3 en
    have hsplit (q : ℍ[ℝ]) : (q * g p).re = q.re + (q * (g p - 1)).re := by
      rw [mul_sub, mul_one, ← Quaternion.re_add, add_comm, sub_add_cancel]
    have hb (q : ℍ[ℝ]) : |(q * (g p - 1)).re| ≤ ‖q‖ * σ := by
      refine (VariationRates.quaternion_abs_re_le_norm _).trans ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hcold p hp).le) (norm_nonneg _)
    constructor
    · have e2 : (d p).re = -‖variationCurl U v p‖ ^ 2 := hd p; rw [hsplit, e2]
      linarith only [(abs_le.1 (hb (d p))).2, mul_le_mul_of_nonneg_right (TopAverageCurl.le_four_squares e3) hσ.le]
    · have e4 : (variationCurl U v p).re = 0 := hu p; rw [hsplit, e4, zero_add]
      exact (hb _).trans ((mul_le_mul_of_nonneg_right en hσ.le).trans_eq (mul_comm _ _))
  have T2 := TopAverageCurl.sum_plaquette_edges_le_six S (fun b => ‖v b.1 b.2‖ ^ 2) fun b => by positivity
  have T1 := TopAverageCurl.sum_plaquette_edges_le_six S (fun b => ‖v b.1 b.2‖) fun b => norm_nonneg _
  constructor
  · have hs := Finset.sum_le_sum fun p hp => (hper p hp).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have := mul_le_mul_of_nonneg_left T2 hσ.le
    simp only [edge₁, edge₂, edge₃, edge₄] at hs; exact le_trans (by linarith) hs
  · have hs := Finset.sum_le_sum fun p hp => (hper p hp).2
    rw [← Finset.mul_sum] at hs; simp only [edge₁, edge₂, edge₃, edge₄] at hs
    have := mul_le_mul_of_nonneg_left T1 hσ.le
    show |∑ p ∈ innerPlaquettes S 0, -(variationCurl U v p * g p).re| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_neg]; exact le_trans hs (by linarith)
end YangMills.Construction.BlockAverages.WilsonSecondVariation
end
