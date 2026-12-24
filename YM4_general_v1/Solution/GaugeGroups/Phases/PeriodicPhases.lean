import Solution.GaugeGroups.Phases.PhaseSelection  import Solution.WilsonSubsequence
noncomputable section  open Filter MeasureTheory Set  open scoped Topology  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction  section
abbrev Sites := Fin 4 → ℤ
variable {G : GaugeModel} [SecondCountableTopology G.Carrier]
def shift (z : Sites) : C(LatticeField G, LatticeField G) := ⟨fun U x => U (x+z), by fun_prop⟩
def Stationary (ν : ProbabilityMeasure (LatticeField G)) : Prop := ∀ (z : Sites) (F : C(LatticeField G,ℝ)), expectation ν (F.comp (shift z)) = expectation ν F
/-- A class of positive-side functions can accommodate any finite box by a suitable translation. -/ def Room (P : Set C(LatticeField G,ℝ)) : Prop := ∀ S : Set Sites, S.Finite → ∃ z : Sites, ∀ F : C(LatticeField G,ℝ), (∀ U V, EqOn U V S → F U = F V) → F.comp (shift z) ∈ P
variable {ν : ProbabilityMeasure (LatticeField G)} {B : Set (LatticeField G)}
def Invariant (B : Set (LatticeField G)) : Prop := MeasurableSet B ∧ ∀ z : Sites, shift z ⁻¹' B = B
theorem Stationary.integral (hs : Stationary ν) (z : Sites) {f : LatticeField G → ℝ} (hf : StronglyMeasurable f) : (∫ U, f (shift z U) ∂(ν : Measure _)) = ∫ U, f U ∂(ν : Measure _) := by
  let := TopologicalSpace.metrizableSpaceMetric (LatticeField G)
  have he : (ν : Measure _).map (shift (G := G) z) = (ν : Measure _) := Measure.ext_of_integral_eq_on_compactlySupported fun g => (integral_map (shift (G := G) z).continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable).trans (hs z g.toContinuousMap)
  exact (integral_map (shift (G := G) z).continuous.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans (congrArg (fun μ => ∫ U, f U ∂μ) he)
/-- Translate a local approximation into the region where it is needed. Its mean error is unchanged by stationarity and invariance of the event. -/ theorem Stationary.approximate (hs : Stationary ν) (hB : Invariant B) {P : Set C(LatticeField G,ℝ)} (hP : Room P) : Approximated (ν : Measure _) P B := fun ε hε => by
  classical
  let I := B.indicator (fun _ => (1:ℝ)); obtain ⟨hi, hi'⟩ := (show Integrable I (ν : Measure _) from (integrable_const _).indicator hB.1), (show StronglyMeasurable I from stronglyMeasurable_const.indicator hB.1); have he := half_pos hε; have hreg : Measure.WeaklyRegular (ν : Measure (LatticeField G)) := by
    let := TopologicalSpace.metrizableSpaceMetric (LatticeField G)
    infer_instance
  obtain ⟨g,hg,hgi⟩ := hi.exists_boundedContinuous_integral_sub_le he; obtain ⟨S,hS,hclose⟩ : ∃ S : Set Sites, S.Finite ∧ ∀ U V : LatticeField G, EqOn U V S → |g U - g V| < ε / 2 := by let _ : UniformSpace (Fin 4 → G.Carrier) := uniformSpaceOfCompactR1; have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous; have hmem : {p : LatticeField G × LatticeField G | dist (g p.1) (g p.2) < ε/2} ∈ uniformity (LatticeField G) := hunif (Metric.dist_mem_uniformity he); rw [Pi.uniformity,Filter.mem_iInf] at hmem; obtain ⟨S,hS,W,hW,heq⟩ := hmem; refine ⟨S,hS,fun U V hUV => ?_⟩; rw [← Real.dist_eq]; change (U,V) ∈ {p : LatticeField G × LatticeField G | dist (g p.1) (g p.2) < ε/2}; rw [heq]; refine mem_iInter.2 fun i => ?_; obtain ⟨T,hT,ht⟩ := mem_comap.1 (hW i); apply ht; change (U i.1,V i.1) ∈ T; rw [hUV i.2]; exact refl_mem_uniformity hT
  let cut (U : LatticeField G) (x : Sites) := if x ∈ S then U x else 1
  have hcut : Continuous cut := continuous_pi fun x => by by_cases hx : x ∈ S <;> simp only [cut,hx,↓reduceIte] <;> fun_prop
  let H : C(LatticeField G,ℝ) := ⟨fun U => min 1 |g (cut U)|, continuous_const.min (g.continuous.comp hcut).abs⟩; obtain ⟨z,hz⟩ := hP S hS; refine ⟨H.comp (shift z),hz H ?_,fun U => ?_,?_⟩
  · intro U V h; have e : cut U = cut V := by funext x; unfold cut; split; · { exact h (by assumption) }; · { rfl }
    exact congrArg (fun W => min 1 |g W|) e
  · exact ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩
  · have eq : ∀ U, I (shift z U) = I U := fun U => by exact show ((B.indicator (fun _ => (1:ℝ))) ∘ shift z) U = _ by rw [Function.comp_apply,← Set.indicator_comp_right,hB.2]; rfl
    have h := hs.integral z (hi'.sub H.continuous.stronglyMeasurable).norm; simp only [Real.norm_eq_abs,Pi.sub_apply,eq] at h; change (∫ U, |I U - H (shift z U)| ∂(ν : Measure _)) ≤ _; rw [h]; have hH := H.continuous.integrable_of_hasCompactSupport (μ := (ν : Measure _)) (HasCompactSupport.of_compactSpace _); refine (integral_mono (hi.sub hH).abs ((hi.sub hgi).norm.add (integrable_const (ε/2))) ?_).trans ?_
    · intro U; have hI : 0 ≤ I U := Set.indicator_nonneg (fun _ _ => zero_le_one) _; have hu : EqOn U (cut U) S := fun _ hx => (ite_eq_left hx).symm; change abs (I U - min 1 (abs (g (cut U)))) ≤ ‖I U - g U‖ + ε / 2; rw [Real.norm_eq_abs]; have ht := abs_abs_sub_abs_le_abs_sub (I U) (g (cut U)); rw [abs_of_nonneg hI] at ht; refine le_trans ?_ (ht.trans ((abs_sub_le _ (g U) _).trans (add_le_add le_rfl (hclose U _ hu).le)))
      simpa only [min_eq_right (show I U ≤ 1 from Set.indicator_le_self' (fun _ _ => zero_le_one) _),sub_self,abs_zero,max_eq_right (abs_nonneg (I U - |g (cut U)|))] using abs_min_sub_min_le_max (1:ℝ) (I U) 1 |g (cut U)|
    · rw [integral_add' (hi.sub hgi).norm (integrable_const _),integral_const,probReal_univ,one_smul]; exact (add_le_add_left hg _).trans_eq (add_halves ε)
/-- A reflection of the configuration space with an algebra of observables on its positive side. The reflection acts on translations by conjugation. -/
structure Mirror (G : GaugeModel) where
  act : LatticeField G ≃ₜ LatticeField G
  twice : Function.Involutive act
  normalize : ∀ z : Sites, ∃ w : Sites, ∀ U, act (shift z U) = shift w (act U)
  upper : Set C(LatticeField G,ℝ)
  room : Room upper
  mul : ∀ F ∈ upper, ∀ H ∈ upper, F*H ∈ upper
  sub : ∀ F ∈ upper, ∀ r : ℝ, F - ContinuousMap.const _ r ∈ upper
namespace Mirror  variable (M : Mirror G)
def reflect (F : C(LatticeField G,ℝ)) := F.comp M.act.toContinuousMap
def Holds (ν : ProbabilityMeasure (LatticeField G)) : Prop := (∀ F, expectation ν (M.reflect F) = expectation ν F) ∧ ∀ F ∈ M.upper, 0 ≤ expectation ν (F * M.reflect F)
end Mirror  end  variable {G : GaugeModel} [SecondCountableTopology G.Carrier] (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L] (β : ℝ) {N : ℕ} [NeZero N]
def move (z : Site N) : Equiv.Perm (Face N) where
  toFun p := ⟨(p.val.1 + z,p.val.2),p.property⟩
  invFun p := ⟨(p.val.1 - z,p.val.2),p.property⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp
variable [IsProbabilityMeasure (haar G)]
theorem translated_law (z : Site N) (F : Field G N → ℝ) : (∫ U, F (fun x => U (x+z)) ∂law G N β) = ∫ U, F U ∂law G N β := by let e := MeasurableEquiv.piCongrLeft (fun _ : Site N => Fin 4 → G.Carrier) (Equiv.addRight (-z)); let μ := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => haar G; have hp : MeasurePreserving e μ μ := measurePreserving_piCongrLeft (fun _ : Site N => Measure.pi fun _ : Fin 4 => haar G) (Equiv.addRight (-z)); have he (U : Field G N) (x : Site N) : e U x = U (x+z) := (by simpa [e] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site N => Fin 4 → G.Carrier) (Equiv.addRight (-z)) U (x+z)); have hE (U : Field G N) (p : Face N) : energy G (e U) p = energy G U (move z p) := (by simp [energy, he, move, add_right_comm]); have h := hp.integral_comp' (fun U => F U * Real.exp (-β * action G U)); simp only [(fun (U : Field G N) => show action G (e U) = action G U by simp only [action, hE]; exact Equiv.sum_comp (move z) (energy G U))] at h; simp only [fun U => funext (he U)] at h; rw [expectation_formula,expectation_formula,h]
theorem stationary_periodic (m : ℕ+) : Stationary (periodicLaw G hc L K β m) := by let N := siteCount L m K; have h (f : C(LatticeField G,ℝ)) : expectation (periodicLaw G hc L K β m) f = ∫ U, f (liftPeriodic U) ∂law G N β := (by have hs : Measurable (liftPeriodic (G := G) (N := N)) := (show Continuous (liftPeriodic (G := G) (N := N)) by unfold liftPeriodic; fun_prop).measurable; exact integral_map hs.aemeasurable f.continuous.aestronglyMeasurable); intro z F; rw [h,h]; let r : Site N := fun i => (z i : ZMod N); simp only [ContinuousMap.comp_apply,(fun (U : Field G N) => show shift z (liftPeriodic U) = liftPeriodic (fun x => U (x+r)) by funext x; simp [shift,liftPeriodic,r,Pi.add_def])]; exact translated_law β r (fun U => F (liftPeriodic U))
