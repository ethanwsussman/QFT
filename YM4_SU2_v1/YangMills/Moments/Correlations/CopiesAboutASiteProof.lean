import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
import YangMills.Polymers.Fields.QuaternionWilsonPushforward
namespace YangMills.Construction.SmallTorusCopies
open MeasureTheory
theorem curvatureObservable_translateWeight_neg {m : ℕ} [NeZero m] (u : TorusFields.TorusSite m)
    (w : WeightedResponses.PlaquetteWeight m) (U : TorusFields.TorusField m) :
    WeightedResponses.curvatureObservable (WeightedResponses.translateWeight (-u) w) U =
      WeightedResponses.curvatureObservable w (TorusFields.translate u U) := by
  refine Finset.sum_equiv (Equiv.prodCongr (Equiv.addRight (-u)) (Equiv.refl (Fin 4 × Fin 4))) ?_ ?_
  · rintro ⟨x, μ, ν⟩; simp [Equiv.prodCongr_apply, Prod.map_apply, TorusFields.plaquettesIn]
  · rintro ⟨x, μ, ν⟩ _
    simp [Equiv.prodCongr_apply, Prod.map_apply, WeightedResponses.translateWeight,
      WeightedResponses.plaquetteEnergyOf, TorusFields.plaquetteEnergy_translate]
theorem abs_reflectedProductMean_zero_le {β a₀ Q : ℝ} {M : ℕ} [NeZero M]
    {f : TestFunctions.EuclideanFourSpace → ℝ} (z : TorusFields.TorusSite (2 * M))
    (h : ∀ (k : Fin 4 → Fin 2) (U : TorusFields.TorusField (2 * M)),
      |WeightedResponses.curvatureObservable (reflectedWeight a₀ M (fun μ => (k μ : ℕ)) f) U| ≤ Q) :
    |reflectedProductMean β a₀ M 2 z f 0| ≤ Q ^ 16 := by
  have := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := 2 * M) β
  have hb (U : TorusFields.TorusField (2 * M)) : ‖∏ k : Fin 4 → Fin 2, (WeightedResponses.curvatureObservable
        (reflectedWeightAbout a₀ M z (fun μ => (k μ : ℕ)) f) U - 0)‖ ≤ Q ^ 16 := by
    rw [norm_prod, show Q ^ 16 = ∏ _k : Fin 4 → Fin 2, Q by simp]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [sub_zero, Real.norm_eq_abs, reflectedWeightAbout, curvatureObservable_translateWeight_neg]; exact h k _
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using!
    norm_integral_le_of_norm_le_const (μ := WeightedResponses.wilsonLaw β (2 * M)) (Filter.Eventually.of_forall hb)

open TorusFields WeightedResponses BlockAverages TestFunctions
variable {m : ℕ} [NeZero m]
private theorem wilsonAction_translate (z : TorusSite m) (U : TorusField m) : TorusFields.wilsonAction
    (Finset.univ : Finset (TorusSite m)) (TorusFields.translate z U) = TorusFields.wilsonAction Finset.univ U := by
  simpa only [curvatureObservable, translateWeight, one_mul, plaquetteEnergyOf, TorusFields.wilsonAction]
    using (curvatureObservable_translateWeight_neg z (fun _ => 1) U).symm
private noncomputable def translateEquiv (z : TorusSite m) : TorusField m ≃ᵐ TorusField m :=
  MeasurableEquiv.piCongrLeft (fun _ : TorusSite m => Fin 4 → UnitQuaternion) (Equiv.addRight (-z))
omit [NeZero m] in
private theorem translateEquiv_apply (z : TorusSite m) (U : TorusField m) : translateEquiv z U = TorusFields.translate z U := funext fun y => by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : TorusSite m => Fin 4 → UnitQuaternion) (Equiv.addRight (-z)) U (y + z)
  show translateEquiv z U y = U (y + z); simpa [translateEquiv] using h
theorem measurePreserving_wilsonLaw (β : ℝ) {Ψ : TorusField m → TorusField m}
    (hp : MeasurePreserving Ψ (fieldHaar m) (fieldHaar m)) (he : MeasurableEmbedding Ψ)
    (hw : ∀ U : TorusField m, TorusFields.wilsonAction Finset.univ (Ψ U) = TorusFields.wilsonAction Finset.univ U) :
    MeasurePreserving Ψ (wilsonLaw β m) (wilsonLaw β m) := ⟨hp.measurable, by
  refine Measure.ext fun s hs => ?_; rw [Measure.map_apply hp.measurable hs]; unfold wilsonLaw
  rw [withDensity_apply _ hs, withDensity_apply _ (hp.measurable hs)]
  have key := hp.setLIntegral_comp_preimage_emb he
    (fun U => ENNReal.ofReal (Real.exp (-β * TorusFields.wilsonAction Finset.univ U) /
      ∫ U', Real.exp (-β * TorusFields.wilsonAction Finset.univ U') ∂(fieldHaar m))) s
  rw [← key]
  simp only [hw]⟩
private theorem measurePreserving_translateEquiv_wilsonLaw (β : ℝ) (z : TorusSite m) :
    MeasurePreserving (translateEquiv z) (wilsonLaw β m) (wilsonLaw β m) :=
  measurePreserving_wilsonLaw β
    (measurePreserving_piCongrLeft (fun _ : TorusSite m => Measure.pi fun _ : Fin 4 => haarUnit) (Equiv.addRight (-z)))
    (translateEquiv z).measurableEmbedding (fun U => by rw [translateEquiv_apply, wilsonAction_translate])
theorem reflectedMeanTranslation (β a₀ : ℝ) (M c : ℕ) [NeZero M] [NeZero c] (z : TorusSite (c * M))
    (h : EuclideanFourSpace → ℝ) (e : ℝ) :
    reflectedProductMean β a₀ M c z h e = reflectedProductMean β a₀ M c 0 h e := by
  unfold reflectedProductMean
  have hw : ∀ U : TorusField (c * M), (∏ k : Fin 4 → Fin c, (curvatureObservable (reflectedWeightAbout a₀ M z (fun μ => (k μ : ℕ)) h) U - e)) =
      ∏ k : Fin 4 → Fin c, (curvatureObservable (reflectedWeightAbout a₀ M 0 (fun μ => (k μ : ℕ)) h) (translateEquiv z U) - e) := fun U => by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [translateEquiv_apply]; unfold reflectedWeightAbout
    rw [SmallTorusCopies.curvatureObservable_translateWeight_neg]; congr 2
    funext p; simp [translateWeight]
  simp_rw [hw]
  exact (measurePreserving_translateEquiv_wilsonLaw β z).integral_comp' (g := fun U => ∏ k : Fin 4 → Fin c, (curvatureObservable (reflectedWeightAbout a₀ M 0 (fun μ => (k μ : ℕ)) h) U - e))
end YangMills.Construction.SmallTorusCopies
