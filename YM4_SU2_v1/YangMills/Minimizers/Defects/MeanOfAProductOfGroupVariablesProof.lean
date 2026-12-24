import YangMills.Minimizers.Chains.EvaluationsOfAChain
import YangMills.Minimizers.Defects.MeanOfAProductOfGroupVariables
import YangMills.Minimizers.Chains.FactsOfTheLogarithm
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.LumpContours
open YangMills.Construction.BlockAverages YangMills.Construction.GroupMeans
variable {F : BlockFrame}
def bottomModifiedField {t : ℕ} (G : Finset (F.Site t)) (U : F.FieldChain) (U₀ : F.GaugeField 0) :
    (i : ℕ) → F.GaugeField i
  | 0 => U₀
  | i + 1 => by
    classical exact fun y d =>
      if (y, d) ∈ cutBonds (cutBelow (i + 1) G) then U (i + 1) y d
      else polarUnit (contourAverage (bottomModifiedField G U U₀ i) (y, d))
end YangMills.Construction.LumpContours

namespace YangMills.Construction.GroupMeans
open YangMills.Construction.BlockAverages
alias unitQuat_coe_mul := _root_.YangMills.Construction.GaugeFixing.coe_mul_unitQuaternion
variable {E : Type} (I : Finset E)
theorem finset_card_pos_real (hI : I.Nonempty) : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
theorem average_const (hI : I.Nonempty) (c : ℝ) : average I (fun _ => c) = c := by
  rw [average, Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ (finset_card_pos_real I hI).ne']
theorem average_add (f g : E → ℝ) : average I (fun e => f e + g e) = average I f + average I g := by
  simp only [average, Finset.sum_add_distrib, mul_add]
theorem average_const_mul (c : ℝ) (f : E → ℝ) : average I (fun e => c * f e) = c * average I f := by
  simp only [average, ← Finset.mul_sum]; ring
theorem average_mono {f g : E → ℝ} (h : ∀ e ∈ I, f e ≤ g e) : average I f ≤ average I g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
theorem quatAverage_add (f g : E → ℍ[ℝ]) : quatAverage I (fun e => f e + g e) = quatAverage I f + quatAverage I g := by
  simp only [quatAverage, Finset.sum_add_distrib, smul_add]
theorem quatAverage_mul_left (a : ℍ[ℝ]) (f : E → ℍ[ℝ]) : quatAverage I (fun e => a * f e) = a * quatAverage I f := by
  simp only [quatAverage, ← Finset.mul_sum, mul_smul_comm]
theorem quatAverage_mul_right (a : ℍ[ℝ]) (f : E → ℍ[ℝ]) : quatAverage I (fun e => f e * a) = quatAverage I f * a := by
  simp only [quatAverage, ← Finset.sum_mul, smul_mul_assoc]
theorem quatAverage_const (hI : I.Nonempty) (c : ℍ[ℝ]) : quatAverage I (fun _ => c) = c := by
  rw [quatAverage, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, one_div,
    inv_smul_smul₀ (finset_card_pos_real I hI).ne']
theorem quatAverage_sub_const (hI : I.Nonempty) (f : E → ℍ[ℝ]) (c : ℍ[ℝ]) :
    quatAverage I (fun e => f e - c) = quatAverage I f - c := by
  simp only [sub_eq_add_neg, quatAverage_add, quatAverage_const I hI]
theorem norm_quatAverage_le (_hI : I.Nonempty) (f : E → ℍ[ℝ]) : ‖quatAverage I f‖ ≤ average I fun e => ‖f e‖ := by
  rw [quatAverage, average, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
theorem re_quatAverage (f : E → ℍ[ℝ]) : (quatAverage I f).re = average I fun e => (f e).re := by
  simp only [quatAverage, average, Quaternion.re_smul, smul_eq_mul, BlockAverages.CoordinateStep.re_finset_sum]
theorem average_sq_dist (hI : I.Nonempty) (g : E → UnitQuaternion) (T : UnitQuaternion) :
    average I (fun e => ‖(g e : ℍ[ℝ]) - T‖ ^ 2) =
      2 - 2 * ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by
  have h (e) : ‖(g e : ℍ[ℝ]) - T‖ ^ 2 = 2 + (-2) * ((g e : ℍ[ℝ]) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by
    rw [← GaugeFixing.norm_mul_inv_sub_one, GaugeFixing.norm_coe_sub_one_sq, unitQuat_coe_mul]; ring
  simp only [h]
  rw [average_add, average_const I hI, average_const_mul, ← re_quatAverage, quatAverage_mul_right]; ring
theorem variance_eq (hI : I.Nonempty) (g : E → UnitQuaternion) :
    variance I g = 2 - 2 * ‖quatAverage I fun e => (g e : ℍ[ℝ])‖ := by
  rw [variance, average_sq_dist I hI, meanDirection, ChartFits.re_mul_unit_inv, mul_inv_cancel]; simp
theorem norm_quatAverage_unit_le_one (hI : I.Nonempty) (g : E → UnitQuaternion) :
    ‖quatAverage I fun e => (g e : ℍ[ℝ])‖ ≤ 1 := by
  refine (norm_quatAverage_le I hI _).trans ?_
  simp only [BlockAverages.norm_coe_unitQuaternion, average_const I hI, le_refl]
theorem norm_quatAverage_sub_meanDirection (hI : I.Nonempty) (g : E → UnitQuaternion) :
    ‖(quatAverage I fun e => (g e : ℍ[ℝ])) - meanDirection I g‖ = variance I g / 2 := by
  rw [norm_sub_rev, meanDirection, ChartFits.norm_polarUnit_sub,
    abs_of_nonneg (sub_nonneg.mpr (norm_quatAverage_unit_le_one I hI g)), variance_eq I hI]
  ring
def deviation (g : E → UnitQuaternion) (e : E) : ℝ := ‖(g e : ℍ[ℝ]) - meanDirection I g‖
theorem norm_pointwiseProd_sub_le (l : List (E → UnitQuaternion)) (e : E) :
    ‖((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ]) - (prodMeanDirections I l : UnitQuaternion)‖ ≤
      (l.map fun g => deviation I g e).sum := by
  induction l with
  | nil => simp [pointwiseProd, prodMeanDirections]
  | cons g r ih =>
    simpa only [pointwiseProd, prodMeanDirections, List.map_cons, List.prod_cons, List.sum_cons, deviation] using
      (ChartOverTop.coe_mul_sub_mul_le (g e) (meanDirection I g)
        (pointwiseProd r e) (prodMeanDirections I r)).trans (add_le_add le_rfl ih)
theorem average_deviation_cross_le (g : E → UnitQuaternion) (l : List (E → UnitQuaternion)) :
    average I (fun e => deviation I g e * (l.map fun g' => deviation I g' e).sum) ≤
      ((l.length : ℝ) * variance I g + (l.map (variance I)).sum) / 2 := by
  induction l with
  | nil => simp [average]
  | cons g' r ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; simp only [mul_add, average_add]
    have cross : average I (fun e => deviation I g e * deviation I g' e) ≤
        average I (fun e => (1 / 2 : ℝ) * (deviation I g e ^ 2 + deviation I g' e ^ 2)) :=
      average_mono I fun e _ => by nlinarith [sq_nonneg (deviation I g e - deviation I g' e)]
    rw [average_const_mul, average_add] at cross
    change _ ≤ (1 / 2 : ℝ) * (variance I g + variance I g') at cross; push_cast; linarith
theorem norm_quatAverage_pointwiseProd_sub_le (hI : I.Nonempty) (l : List (E → UnitQuaternion)) :
    ‖quatAverage I (fun e => ((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ])) -
    (prodMeanDirections I l : UnitQuaternion)‖ ≤ (l.length / 2 : ℝ) * (l.map (variance I)).sum := by
  induction l with
  | nil => simp [pointwiseProd, prodMeanDirections, quatAverage_const I hI]
  | cons g r ih =>
    set u := meanDirection I g with hu
    set B := prodMeanDirections I r with hBdef; set m := variance I g with hm
    set Ms := (r.map (variance I)).sum with hMs
    have hA (e) : ((pointwiseProd (g :: r) e : UnitQuaternion) : ℍ[ℝ]) =
        ((g e : ℍ[ℝ]) - u) * (((pointwiseProd r e : UnitQuaternion) : ℍ[ℝ]) - B) +
        (((g e : ℍ[ℝ]) - u) * B + (u : ℍ[ℝ]) * (pointwiseProd r e : ℍ[ℝ])) := by
      rw [show pointwiseProd (g :: r) e = g e * pointwiseProd r e by simp [pointwiseProd], unitQuat_coe_mul]
      noncomm_ring
    have hB : prodMeanDirections I (g :: r) = u * B := by simp [prodMeanDirections, hu, hBdef]
    simp only [hA]
    rw [hB, unitQuat_coe_mul, quatAverage_add, quatAverage_add, quatAverage_mul_right,
      quatAverage_mul_left, quatAverage_sub_const I hI, ← add_assoc, add_sub_assoc, ← mul_sub]
    refine (norm_add_le _ _).trans ?_; rw [GaugeFixing.norm_coe_mul]
    refine (add_le_add (norm_add_le _ _) ih).trans ?_
    have hn : ‖((quatAverage I fun e => (g e : ℍ[ℝ])) - u) * (B : ℍ[ℝ])‖ = m / 2 := by
      rw [GaugeFixing.norm_mul_coe, hu, norm_quatAverage_sub_meanDirection I hI, hm]
    have hc : ‖quatAverage I (fun e => ((g e : ℍ[ℝ]) - u) *
        (((pointwiseProd r e : UnitQuaternion) : ℍ[ℝ]) - B))‖ ≤ ((r.length : ℝ) * m + Ms) / 2 := by
      refine (norm_quatAverage_le I hI _).trans ?_
      refine le_trans (average_mono I fun e _ => ?_) (average_deviation_cross_le I g r)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_pointwiseProd_sub_le I r e) (norm_nonneg _)
    rw [hn]; simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.cast_add, Nat.cast_one, ← hm, ← hMs]; linarith only [hc]
theorem norm_prodMeanDirections_sub_one_le (hI : I.Nonempty) (l : List (E → UnitQuaternion)) :
    ‖((prodMeanDirections I l : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ average I (fun e =>
    ‖((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ]) - 1‖) + (l.length / 2 : ℝ) * (l.map (variance I)).sum := by
  let f := fun e => ((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quatAverage I f) _).trans ?_
  rw [norm_sub_rev ((prodMeanDirections I l : UnitQuaternion) : ℍ[ℝ]), add_comm]
  refine add_le_add ?_ (norm_quatAverage_pointwiseProd_sub_le I hI l)
  rw [← quatAverage_sub_const I hI]; exact norm_quatAverage_le I hI _
theorem variance_le_average_sq_dist (hI : I.Nonempty) (g : E → UnitQuaternion) (T : UnitQuaternion) :
    variance I g ≤ average I fun e => ‖(g e : ℍ[ℝ]) - T‖ ^ 2 := by
  rw [variance_eq I hI, average_sq_dist I hI]
  have h := quaternion_re_le_norm ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ]))
  rw [GaugeFixing.norm_mul_coe] at h; linarith
theorem quatAverage_inv_eq_star (g : E → UnitQuaternion) :
    quatAverage I (fun e => (((g e)⁻¹ : UnitQuaternion) : ℍ[ℝ])) = star (quatAverage I fun e => (g e : ℍ[ℝ])) := by
  simp only [Quaternion.star_smul, star_sum, quatAverage, BlockAverages.coe_unitQuaternion_inv]
theorem meanDirection_variance_inv (hI : I.Nonempty) (g : E → UnitQuaternion) :
    meanDirection I (fun e => (g e)⁻¹) = (meanDirection I g)⁻¹ ∧ variance I (fun e => (g e)⁻¹) = variance I g := by
  constructor
  · simp only [quatAverage_inv_eq_star I, polarUnit_star, meanDirection]
  · rw [variance_eq I hI, variance_eq I hI, quatAverage_inv_eq_star I, norm_star]
theorem norm_sub_meanDirection_le (hI : I.Nonempty) (g : E → UnitQuaternion) (V : UnitQuaternion) :
    ‖(V : ℍ[ℝ]) - meanDirection I g‖ ≤ 2 * Real.sqrt (‖quatAverage I fun e => (g e : ℍ[ℝ])‖ -
        ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) + 2 * variance I g := by
  set M := quatAverage I fun e => (g e : ℍ[ℝ]) with hM
  set u := meanDirection I g with hu; set r := ‖M‖ with hr
  have hr1 : r ≤ 1 := norm_quatAverage_unit_le_one I hI g
  have hfit : r - (M * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = r * (‖(V : ℍ[ℝ]) - u‖ ^ 2 / 2) := by
    rw [norm_sub_rev, ← GaugeFixing.norm_mul_inv_sub_one, GaugeFixing.norm_coe_sub_one_sq, ChartFits.re_mul_unit_inv]
    change r - r * ((u * V⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = _; ring
  rw [hfit]; have hs : variance I g = 2 - 2 * r := variance_eq I hI g
  have hd : ‖(V : ℍ[ℝ]) - u‖ ≤ 2 := by
    simpa only [norm_coe_unitQuaternion, one_add_one_eq_two] using norm_sub_le (V : ℍ[ℝ]) (u : ℍ[ℝ])
  set d := ‖(V : ℍ[ℝ]) - u‖
  rw [hs]; by_cases hh : 1 / 2 ≤ r
  · suffices d ≤ 2 * Real.sqrt (r * (d ^ 2 / 2)) by linarith
    · have h4 : (d / 2) ^ 2 ≤ r * (d ^ 2 / 2) := by nlinarith [sq_nonneg d]
      linarith [Real.le_sqrt_of_sq_le h4]
  · rw [not_le] at hh; nlinarith [Real.sqrt_nonneg (r * (d ^ 2 / 2))]
end YangMills.Construction.GroupMeans
end

namespace YangMills.Construction.TurnedMeans
open YangMills.Construction.BlockAverages (UnitQuaternion)
open YangMills.Construction.GroupMeans (meanDirection quatAverage average variance)
variable {E : Type} (I : Finset E)
variable {G : Finset E}
open GroupMeans
-- Center at the retained mean, so the retained terms cancel from the full sum.
open Classical in
theorem subset_quatAverage_close (hIG : G ⊆ I) (hG : G.Nonempty) (D : E → ℍ[ℝ]) (m τ : ℝ) (hm : 0 ≤ m)
    (hD : ∀ e ∈ I, ∀ g ∈ G, ‖D e - D g‖ ≤ m) (hτ : ((I \ G).card : ℝ) ≤ τ * I.card) :
    ‖quatAverage G D - quatAverage I D‖ ≤ τ * m := by
  have hI : I.Nonempty := hG.mono hIG
  have cI := finset_card_pos_real I hI
  have hzero : ∑ e ∈ G, (D e - quatAverage G D) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [quatAverage, one_div, smul_inv_smul₀ (finset_card_pos_real G hG).ne', sub_self]
  have hbound (e) (he : e ∈ I \ G) : ‖D e - quatAverage G D‖ ≤ m := by
    rw [norm_sub_rev, ← quatAverage_sub_const G hG]; refine (norm_quatAverage_le G hG _).trans ?_
    conv_rhs => rw [← average_const G hG m]
    exact average_mono G fun g hg => (norm_sub_rev (D g) (D e)).le.trans (hD e (Finset.sdiff_subset he) g hg)
  rw [norm_sub_rev, ← quatAverage_sub_const I hI]
  change ‖(1 / (I.card : ℝ)) • ∑ e ∈ I, (D e - quatAverage G D)‖ ≤ _
  rw [← Finset.sum_sdiff hIG, hzero, add_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum := (norm_sum_le (I \ G) (fun e => D e - quatAverage G D)).trans (Finset.sum_le_sum hbound)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [one_div, inv_mul_le_iff₀ cI]; exact hsum.trans ((mul_le_mul_of_nonneg_right hτ hm).trans_eq (by ring))

open Classical in
theorem turnedMeanEstimate_holds : ∀ (E : Type) (I G : Finset E) (A B P : E → UnitQuaternion) (η τ : ℝ),
    G ⊆ I → G.Nonempty → OscillationAtMost I A η → OscillationAtMost I B η → OscillationAtMost I P η →
    ((I \ G).card : ℝ) ≤ τ * I.card → ‖((meanDirection I A)⁻¹ : UnitQuaternion).1 * quatAverage G (fun e =>
    ((A e * P e * (B e)⁻¹ : UnitQuaternion) : ℍ[ℝ])) * (meanDirection I B : UnitQuaternion).1 - quatAverage I
    (fun e => (P e : ℍ[ℝ]))‖ ≤ 12 * η ^ 2 + 14 * η * τ ∧ 1 - ‖quatAverage I (fun e => (P e : ℍ[ℝ]))‖ ≤ η ^ 2 := by
  intro E I G A B P η τ hIG hG hA hB hP hτ
  obtain ⟨i, hi⟩ := (hG.mono hIG : I.Nonempty); have hη0 := (norm_nonneg _).trans (hP i hi i hi)
  have hv (f : E → UnitQuaternion) (hf : OscillationAtMost I f η) : variance I f ≤ η ^ 2 := by
    refine (variance_le_average_sq_dist I ⟨i, hi⟩ f (f i)).trans ?_
    conv_rhs => rw [← average_const I ⟨i, hi⟩ (η ^ 2)]
    exact average_mono I fun e he => pow_le_pow_left₀ (norm_nonneg _) (hf e he i hi) 2
  have vp := hv P hP; refine ⟨?_, by linarith only [vp, variance_eq I ⟨i, hi⟩ P, sq_nonneg η]⟩
  let X (e : E) := ((A e * P e * (B e)⁻¹ : UnitQuaternion) : ℍ[ℝ])
  have hgood : ‖quatAverage G X - quatAverage I X‖ ≤ τ * (14 * η) := by
    refine subset_quatAverage_close I hIG hG X _ τ (by positivity) (@fun e he j hj => ?_) hτ
    have hj' := hIG hj
    have hinv : ‖(((B e)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ((B j)⁻¹ : UnitQuaternion)‖ ≤ η := by
      change ‖star (B e : ℍ[ℝ]) - star (B j : ℍ[ℝ])‖ ≤ η; simpa only [← star_sub, norm_star] using hB e he j hj'
    refine (BlockAverages.ChartOverTop.coe_mul_sub_mul_le (A e * P e) (A j * P j) (B e)⁻¹ (B j)⁻¹).trans ?_
    exact (add_le_add ((BlockAverages.ChartOverTop.coe_mul_sub_mul_le (A e) (A j) (P e) (P j)).trans
      (add_le_add (hA e he j hj') (hP e he j hj'))) hinv).trans (by linarith)
  obtain ⟨hdir, hvB⟩ := meanDirection_variance_inv I ⟨i, hi⟩ B
  have hp := norm_quatAverage_pointwiseProd_sub_le I ⟨i, hi⟩ [A, P, fun e => (B e)⁻¹]
  simp only [pointwiseProd, prodMeanDirections, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero, hdir, hvB] at hp
  have hq := norm_quatAverage_sub_meanDirection I ⟨i, hi⟩ P
  let T := ((meanDirection I A * meanDirection I P * (meanDirection I B)⁻¹ : UnitQuaternion) : ℍ[ℝ])
  have hsum : ‖quatAverage G X - T‖ ≤ 14 * η * τ + 5 * η ^ 2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (quatAverage I X) _).trans ?_
    unfold X T at *
    linarith only [hgood, hp, hv A hA, vp, hv B hB, sq_nonneg η]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((meanDirection I P : UnitQuaternion) : ℍ[ℝ]) _).trans ?_
  have hrot : (((meanDirection I A)⁻¹ : UnitQuaternion) : ℍ[ℝ]) * T * (meanDirection I B : ℍ[ℝ]) =
      (meanDirection I P : ℍ[ℝ]) := by
    unfold T; rw [← unitQuat_coe_mul, ← unitQuat_coe_mul]; group
  conv_lhs =>
    lhs
    rw [← hrot, ← sub_mul, ← mul_sub, GaugeFixing.norm_mul_coe, GaugeFixing.norm_coe_mul]
  rw [norm_sub_rev (meanDirection I P : ℍ[ℝ])]
  unfold X at hsum; linarith only [hsum, hq, vp, sq_nonneg η]
end YangMills.Construction.TurnedMeans
