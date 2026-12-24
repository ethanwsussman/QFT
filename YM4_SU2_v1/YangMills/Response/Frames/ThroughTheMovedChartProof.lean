import YangMills.Polymers.Contours.ContoursOnTheTorus
import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
import YangMills.Response.Bounds.MoveOfTheTopAlongItsFieldProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion
open BlockAverages
theorem adjointActionLinearIsometry_holds : AdjointActionLinearIsometry := fun g => by
  -- Conjugate the isometry on imaginary quaternions by the bond coordinate map.
  let e := bondImaginaryIsometry
  let A : imaginaryQuaternions →ₗᵢ[ℝ] imaginaryQuaternions := ⟨adjointMap g, GaugeCovariance.norm_adjointAction g⟩
  exact ⟨(e.trans (A.toLinearIsometryEquiv rfl)).trans e.symm, fun v => e.apply_symm_apply (A (e v))⟩
end YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open scoped Quaternion ContDiff Topology
open YangMills.Construction.BlockAverages YangMills.Construction.Calculus NormedSpace
namespace YangMills.Construction.ColdStepAtMirrorFrames
namespace TranslatedChart
variable {F : BlockFrame} {k : ℕ}
def bondQuat (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) (b : F.Site F.depth × Fin 4) (σ : Fin k → ℝ) : ℍ[ℝ] :=
  ((translatedChart w V ξ μ σ b.1 b.2 : UnitQuaternion) : ℍ[ℝ])
end TranslatedChart
open TranslatedChart Estimates in
theorem TranslatedChart.compositeBound_holds
    : TranslatedChartCompositeBound := by
  classical
  obtain ⟨D, hD0, hD⟩ := translatedChartAnalytic_holds
  -- The quaternion logarithm is analytic at one. On nearby unit quaternions
  -- it already has zero real part, so projection leaves its exponential unchanged.
  let Ψ := QuaternionLog.logNearOne
  have hΨa : AnalyticAt ℝ Ψ 1 := (QuaternionLog.imPartL.analyticAt _).comp analyticAt_qlog_one
  have hΨ0 : Ψ 1 = 0 := QuaternionLog.logNearOne_one
  let P (j : ℕ) := ∑ p ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ p Ψ 1‖
  have hP0 (j) : 0 ≤ P j := Finset.sum_nonneg fun i _ => norm_nonneg (iteratedFDeriv ℝ i Ψ 1)
  set Dφ : ℕ → ℝ := fun k => ∑ s ∈ Finset.range (k + 1), D k s with hDφ
  have hDφ0 (k) : 0 ≤ Dφ k := Finset.sum_nonneg fun s _ => hD0 k s
  set DT : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1),
    (Fintype.card (OrderedFinpartition j) : ℝ) * P j * (Dφ k + 1) ^ j with hDT
  have hDT0 (k) : 0 ≤ DT k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP0 j)) (pow_nonneg (by linarith [hDφ0 k]) _)
  refine ⟨fun k M => compositeCoordBound k M (DT k), fun k M => ?_, ?_⟩
  · unfold compositeCoordBound; positivity [hDT0 k]
  intro F f w V k ξ μ J M N hper hJ hAna; letI : ∀ i, NeZero (F.period F.depth i) := fun i => ⟨hper i⟩
  set W₀ := chartedField w V with hW₀
  have hDb := (hD F w V k ξ μ).2; have hU (b) : ContDiff ℝ ω (bondQuat w V ξ μ b) := (hDb b.1 b.2).1
  -- The relative link is one at the origin. Right multiplication by
  -- the inverse base link is linear and preserves the quaternion norm.
  let relative (b : F.Site F.depth × Fin 4) (σ : Fin k → ℝ) := translatedChart w V ξ μ σ b.1 b.2 * (W₀ b.1 b.2)⁻¹
  have hrel (b) : relative b 0 = 1 := by simp only [relative, translatedChart_at_zero, hW₀, mul_inv_cancel]
  let R (b : F.Site F.depth × Fin 4) := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (((W₀ b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])
  let φ (b) := R b ∘ bondQuat w V ξ μ b
  have hφ0 (b) : φ b 0 = 1 := by change (relative b 0 : ℍ[ℝ]) = 1; rw [hrel, Submonoid.coe_one]
  let α (σ : Fin k → ℝ) (x : F.Site F.depth) (i : Fin 4) := Ψ (φ (x, i) σ)
  have hφA (b) : AnalyticAt ℝ (φ b) 0 := ((R b).contDiff.comp (hU b)).contDiffAt.analyticAt
  have hTa (x i) : AnalyticAt ℝ (fun σ => α σ x i) 0 := (show AnalyticAt ℝ Ψ (φ (x, i) 0) by rwa [hφ0]).comp (hφA _)
  have hT0 (x i) : α 0 x i = 0 := by simp [α, hφ0, hΨ0]
  have hGa : AnalyticAt ℝ (chartPullback f W₀) 0 :=
    (contDiffAt_chartPullback (p := ω) (G := f) (W := W₀) (fun n b X => (hAna n b X).contDiffAt)).analyticAt
  have hev : (fun σ => f (leftTranslate (α σ) W₀)) =ᶠ[𝓝 0] fun σ => f (translatedChart w V ξ μ σ) := by
    have hall : ∀ᶠ σ in 𝓝 (0 : Fin k → ℝ), ∀ b : F.Site F.depth × Fin 4,
        expUnit (Ψ (φ b σ)) * W₀ b.1 b.2 = translatedChart w V ξ μ σ b.1 b.2 :=
      Filter.eventually_all.2 fun b => by
        have ht := (hφA b).continuousAt.tendsto; rw [hφ0] at ht
        filter_upwards [ht.eventually QuaternionLog.exp_logNearOne] with σ hσ
        have he : expUnit (Ψ (φ b σ)) = relative b σ := Subtype.ext (hσ (norm_coe_unitQuaternion (relative b σ)))
        exact he.symm ▸ inv_mul_cancel_right _ _
    filter_upwards [hall] with σ hσ
    exact congrArg f (funext fun y => funext fun i => hσ (y, i))
  constructor
  · let T (σ : Fin k → ℝ) (b : F.Site F.depth × Fin 4) := α σ b.1 b.2
    have ht : AnalyticAt ℝ T 0 := AnalyticAt.pi fun b => hTa b.1 b.2
    have h0 : T 0 = 0 := funext fun b => hT0 b.1 b.2
    have hg : AnalyticAt ℝ (chartPullback f W₀) (T 0) := h0.symm ▸ hGa; exact (hg.comp ht).congr hev
  intro hw hξ hμ hM hN hk hbound
  have hbu (b : F.Site F.depth × Fin 4) (j : ℕ) : ‖iteratedFDeriv ℝ j (bondQuat w V ξ μ b) 0‖ ≤ D k j :=
    (hDb b.1 b.2).2.1 (hw b) (fun l => hξ l b) (fun l => hμ l _ _) j
  have bT (j : ℕ) (v : Fin j → Fin k) (r : F.Site F.depth × Fin 4) (hjk : j ≤ k) :
      ‖motionComponent α v r.1 r.2‖ ≤ DT k := by
    have h1 := norm_iteratedFDeriv_comp_apply_le j Ψ (φ r) 0 (P j) (Dφ k)
      (hP0 j) (hDφ0 k) (hφA r) (by rwa [hφ0]) (fun p hp => by
        rw [hφ0]
        exact Finset.single_le_sum (f := fun p => ‖iteratedFDeriv ℝ p Ψ 1‖)
          (fun i _ => norm_nonneg (iteratedFDeriv ℝ i Ψ 1)) (Finset.mem_range.mpr (by omega)))
      (fun s _ hs => by
        have hR : ‖R r‖ ≤ 1 := TorusPaths.norm_orientedFactor_le true (W₀ r.1 r.2)⁻¹
        refine ((R r).norm_iteratedFDeriv_comp_left (hU _).contDiffAt le_top).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) hR).trans ((hbu r s).trans ?_)
        exact Finset.single_le_sum (f := fun s => D k s) (fun s _ => hD0 k s) (Finset.mem_range.mpr (by omega)))
      (fun m => Pi.single (v m) 1) (fun m => PlainAlignment.norm_single_le_one (v m))
    have h2 : (Fintype.card (OrderedFinpartition j) : ℝ) * P j * (Dφ k + 1) ^ j ≤ DT k :=
      Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ) * P j * (Dφ k + 1) ^ j)
        (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP0 j)) (pow_nonneg (by linarith [hDφ0 k]) _))
        (Finset.mem_range.mpr (by omega))
    exact h1.trans h2
  have zT (j : ℕ) (v : Fin j → Fin k) (r : F.Site F.depth × Fin 4) (m : Fin j) (hnr : r ∉ J (v m)) :
      motionComponent α v r.1 r.2 = 0 := by
    refine CoordinateJetScaling.jet_eq_zero_of_update (f := fun σ => α σ r.1 r.2) v m fun σ => ?_
    have e : translatedChart w V ξ μ (Function.update σ (v m) 0) r.1 r.2 = translatedChart w V ξ μ σ r.1 r.2 := by
      refine (hDb r.1 r.2).2.2 _ _ fun l hl => ?_
      simp [Function.update_of_ne (show l ≠ v m from fun e => hnr (e ▸ hJ l r hl))]
    simp only [α, φ, Function.comp_apply, bondQuat, e]
  have hchain := faaDiBrunoAlongMotion F F.depth k f W₀ α hper
    (fun n b X => (hAna n b X).contDiffAt) (fun x i => (hTa x i).contDiffAt) hT0
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, hchain.2, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have term (o : OrderedFinpartition k) : ‖mixedDerivAlong f W₀ (fun i => motionComponent α (o.emb i))‖ ≤
        ((M : ℝ) + 1) ^ k * ((DT k + 1) ^ k * N) := by
    refine (norm_mixedDerivAlong_le o hGa.contDiffAt J (fun i => motionComponent α (o.emb i)) (hDT0 k) hN hM
      (fun i r => bT _ (o.emb i) r (o.partSize_le i)) (fun i r => zT _ (o.emb i) r) ?_).trans ?_
    · intro b X hX cover
      rw [Real.norm_eq_abs]; exact hbound _ b X (o.length_pos hk) o.length_le hX cover
    · exact mul_le_mul (pow_le_enlarged (Nat.cast_nonneg M) le_rfl o.length_le)
        (mul_le_mul_of_nonneg_right (pow_le_enlarged (hDT0 k) le_rfl o.length_le) hN)
        (by positivity [hDT0 k]) (by positivity)
  simpa [compositeCoordBound, mul_assoc, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun o _ => term o)
end YangMills.Construction.ColdStepAtMirrorFrames
end
