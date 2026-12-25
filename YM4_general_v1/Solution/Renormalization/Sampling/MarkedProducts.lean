import Solution.Renormalization.Conditioning.EventTests
/-! StatesAlongTheChain and LawOfTheDrawsBelowProof. At each level the link draw includes the choice of bases. Only after this draw do we record the random set of marked bonds. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG  open MeasureTheory ProbabilityTheory Construction Blocking TorusLumps TorusFields WeightedResponses ResponseInTheExpansion TransfersOffTheWalk FreeEnergies Wilson
def MarkedSample (S : SimpleModel) (p : StepParameters) : ℕ → ℕ → Type
  | 0, n => S.Links n
  | t+1, n => (MarkedSample S p t (n*p.side) × Tagged S p n) × Finset (TorusBond (n*p.side))
namespace MarkedSample  variable {S : SimpleModel} {p : StepParameters}
instance space : (t n : ℕ) → MeasurableSpace (MarkedSample S p t n)
  | 0, n => inferInstanceAs (MeasurableSpace (S.Links n))
  | t+1, n =>
    letI := space t (n*p.side)
    inferInstanceAs (MeasurableSpace ((MarkedSample S p t (n*p.side) × Tagged S p n) × Finset (TorusBond (n*p.side))))
def top : (t n : ℕ) → MarkedSample S p t n → S.Links n
  | 0, _ => id
  | _+1, _ => fun w => Function.curry w.1.2.2
theorem measurable_top (t n : ℕ) : Measurable (top (S:=S) (p:=p) t n) := by
  cases t with
  | zero => exact measurable_id
  | succ t => exact Measurable.of_eval fun u => Measurable.of_eval fun i => (measurable_pi_apply (u,i)).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
abbrev Coins (S : SimpleModel) (p : StepParameters) := (j n : ℕ) → [NeZero n] → Kernel (S.Links (n*p.side) × S.Links n) (Finset (TorusBond (n*p.side)))
def fields (t n : ℕ) (z : MarkedSample S p t (n*p.side) × Tagged S p n) := (top t (n*p.side) z.1, (Function.curry z.2.2 : S.Links n))
theorem fields_borel (t n : ℕ) : Measurable (fields (S:=S) (p:=p) t n) := ((measurable_top _ _).comp measurable_fst).prodMk (Measurable.of_eval fun u => Measurable.of_eval fun i => (measurable_pi_apply (u,i)).comp (measurable_snd.comp measurable_snd))
variable (hp : p.Admissible) (x : ℕ → ℝ) (β : ℝ) (a : Coins S p)
def law : (t n : ℕ) → [NeZero n] → Measure (MarkedSample S p t n)
  | 0, n, _ => Wilson.law S.model n β
  | t+1, n, _ => beforeMarks S p (x t) hp (law t (n*p.side)) (measurable_top _ _) ⊗ₘ (a t n).comap (fields t n) (fields_borel t n)
variable [ha : ∀ j n [NeZero n], IsMarkovKernel (a j n)]
instance probability (t n : ℕ) [NeZero n] : IsProbabilityMeasure (MarkedSample.law hp x β a t n) := by
  induction t generalizing n with
  | zero => let : SecondCountableTopology S.model.Carrier := S.secondCountable; exact Wilson.law_isProbability S.model S.trace_continuous _ β
  | succ t ih =>
    have hi : IsProbabilityMeasure (MarkedSample.law hp x β a t (n*p.side)) := ih (n*p.side); have hm : IsMarkovKernel (a t n) := ha t n; have hm₀ : IsProbabilityMeasure (beforeMarks S p (x t) hp (MarkedSample.law hp x β a t (n*p.side)) (n:=n) (measurable_top _ _)) := by infer_instance
    have hm₁ : IsMarkovKernel ((a t n).comap (fields t n) (fields_borel t n)) := inferInstance; let μ := beforeMarks S p (x t) hp (MarkedSample.law hp x β a t (n*p.side)) (n:=n) (measurable_top _ _); let K := (a t n).comap (fields t n) (fields_borel t n); exact (inferInstance : IsProbabilityMeasure (μ ⊗ₘ K))
variable {m : ℕ} (g : Fin m → FinePlaquetteFunction) (c : Fin m → ℝ)
def bottom (S : SimpleModel) (N : ℕ) [NeZero N] (i : Fin m) (U : S.Links N) := (∑ b : Face N, energy S.model U b * fineWeight (g i) N b.1) - c i
def completed (α : ℕ → ℝ) : (t n : ℕ) → [NeZero n] → Fin m → MarkedSample S p t n → ℝ
  | 0, n, _ => bottom g c S n
  | t+1, n, _ => fun i w => completed α t (n*p.side) i w.1.1 + stepSource S p (x t) (top t _ w.1.1) (bondSourceCoeff p (α t) t (fineWeight (g i) _)) w.1.2.1 w.1.2.2
variable (α : ℕ → ℝ)
private theorem pull {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (π : X → Y) (hπ : MeasurePreserving π μ ν) {f : Y → ℝ} (hf : Integrable f ν) : Integrable (f ∘ π) μ ∧ ∫ w, (f ∘ π) w ∂μ = ∫ u, f u ∂ν := by refine ⟨hπ.integrable_comp_of_integrable hf,?_⟩; exact (integral_map hπ.measurable.aemeasurable (show AEStronglyMeasurable f (μ.map π) by rw [hπ.map_eq]; exact hf.1)).symm.trans (by rw [hπ.map_eq])
/-- Marking can depend on both fields. Conditional on these fields the source is already determined. The correction has zero mean on every output bond, and separation excludes a second insertion at that bond. -/
theorem separated_moments (t n : ℕ) [NeZero n] {D : ℕ → ℝ} (hsep : SeparatedAlongTower p x D t n (fun i => fineWeight (g i) _)) (I : Finset (Fin m)) : let u := completed (S:=S) (p:=p) x g c α t n; let N := fineSide p.side t n
    Integrable (fun w => ∏ i ∈ I, u i w) (law hp x β a t n) ∧ ∫ w, ∏ i ∈ I, u i w ∂law hp x β a t n = ∫ U, ∏ i ∈ I, bottom g c S N i U ∂Wilson.law S.model N β := by
  induction t generalizing n I with
  | zero => let : SecondCountableTopology S.model.Carrier := S.secondCountable; let : IsProbabilityMeasure (Wilson.law S.model n β) := Wilson.law_isProbability S.model S.trace_continuous _ β; have ht := S.trace_continuous; have hc : Continuous fun U : Wilson.Field S.model n => ∏ i ∈ I, bottom g c S n i U := (by unfold bottom energy; fun_prop); exact ⟨hc.integrable_of_hasCompactSupport (μ:=Wilson.law S.model n β) (HasCompactSupport.of_compactSpace _),rfl⟩
  | succ t ih =>
    let b := fun i => bondSourceCoeff p (α t) t (n:=n) (fineWeight (g i) _); have hd (i j : Fin m) (hij : i ≠ j) (d : TorusBond n) : b i d * b j d = 0 := by have dis := bondMeans_disjoint t n _ hsep d i j hij; simp only [bondBlockMean,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at dis; rcases dis with h | h <;> simp [b,bondSourceCoeff,h]
    rw [SeparatedAlongTower] at hsep; have hi := ih (n*p.side) hsep.2; let M := law hp x β a t (n*p.side); let r := completed (S:=S) (p:=p) x g c α t (n*p.side); have hm := measurable_top (S:=S) (p:=p) t (n*p.side); obtain ⟨h₁,h₂⟩ := corrected_integral S p (x t) hm hp M r (fun J => (hi J).1) b hd I; let π : MarkedSample S p (t+1) n → MarkedSample S p t (n*p.side) × Tagged S p n := Prod.fst; have h := pull π (show MeasurePreserving π (law hp x β a (t+1) n) (beforeMarks S p (x t) hp M hm) by rw [law]; exact ⟨measurable_fst,Measure.fst_compProd _ _⟩) h₁; exact ⟨h.1,h.2.trans (h₂.trans (hi I).2)⟩
end MarkedSample  end YangMills.GaugeGroups.SimpleModel.RG  end  namespace YangMills.GaugeGroups.SimpleModel.RG  open MeasureTheory Construction Blocking WeightedResponses FreeEnergies ResponseInTheExpansion TorusLumps Wilson
/-- Integrate the two conditional means and send the conditional product to the same state space. This is the pair case of LevelsBelowATupleProof. -/ private theorem terminal_pair {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Y} {q : Ω → Y} (hq : MeasurePreserving q μ ν) (r : Fin 2 → Ω → ℝ) {f : Fin 2 → Y → ℝ} (hf : ∀ i, Measurable (f i)) {e : Y → ℝ} (he : Measurable e) (hs : ∀ i, f i ∘ q =ᵐ[μ] μ[r i | MeasurableSpace.comap q inferInstance])
    (h : ∀ᵐ u ∂μ, |(μ[fun z => r 0 z * r 1 z | MeasurableSpace.comap q inferInstance]) u - f 0 (q u) * f 1 (q u)| ≤ e (q u)) : ∃ P : Y → ℝ, Integrable P ν ∧ (∀ i, ∫ v, f i v ∂ν = ∫ u, r i u ∂μ) ∧ (∫ v, P v ∂ν) = (∫ u, r 0 u * r 1 u ∂μ) ∧ ∀ᵐ v ∂ν, |P v - f 0 v * f 1 v| ≤ e v := by
  have hm := hq.measurable.comap_le
  obtain ⟨P,hP,hE⟩ := (show Measurable[MeasurableSpace.comap q inferInstance] (μ[fun z => r 0 z * r 1 z | MeasurableSpace.comap q inferInstance]) from stronglyMeasurable_condExp.measurable).exists_eq_measurable_comp
  rw [← hq.map_eq]; exact ⟨P,(integrable_map_measure hP.aestronglyMeasurable hq.measurable.aemeasurable).2 (by rw [← hE]; exact integrable_condExp), fun i => (by rw [integral_map hq.measurable.aemeasurable (hf i).aestronglyMeasurable]; exact (integral_congr_ae (hs i)).trans (integral_condExp hm)),(by rw [integral_map hq.measurable.aemeasurable hP.aestronglyMeasurable]; exact (integral_congr_ae (.of_forall (congrFun hE.symm))).trans (integral_condExp hm)),(ae_map_iff hq.measurable.aemeasurable (measurableSet_le (hP.sub ((hf 0).mul (hf 1))).abs he)).2 (by rw [hE] at h; exact h)⟩
end YangMills.GaugeGroups.SimpleModel.RG  namespace YangMills.GaugeGroups.SimpleModel.RG  open MeasureTheory Construction Blocking WeightedResponses FreeEnergies TorusFields ResponseInTheExpansion TorusLumps Wilson TransfersOffTheWalk
variable {S : SimpleModel} {p : StepParameters} {y : ℝ} {D : TorusFunctional S} {M k u q : ℕ} {H : ScoredExpansion S p k y D} {B ρ C δ : ℝ} (R : Reading H (siteCount p.side M u) q B ρ C δ) (hp : p.Admissible) (x : ℕ → ℝ) (β : ℝ) (a : MarkedSample.Coins S p) [ha : ∀ j n [NeZero n], ProbabilityTheory.IsMarkovKernel (a j n)] (g : Fin 2 → FinePlaquetteFunction) (c : Fin 2 → ℝ) (α : ℕ → ℝ)
private theorem mean_measurable (H : ScoredExpansion S p k y D) {n : ℕ} [NeZero n] (T : Finset (TorusSite n)) : Measurable fun z : H.Point n => meanSiteScore H.s T z.2.1 z.2.2 := measurable_const.add (measurable_const.mul (Finset.measurable_sum T fun z _ => H.measurable_site z))
/-- The marked Wilson draw may be forgotten after conditioning. The centering constants here are the sums of the flat baselines over the levels, one sum for each observable. -/
theorem PairProducts.of_marked {E : ℝ} {d : ℕ → ℝ} (hs : SeparatedAlongTower p x d k (siteCount p.side M u) (fun i => fineWeight (g i) _)) : let n := siteCount p.side M u; let μ := MarkedSample.law hp x β a k n
    let r := MarkedSample.completed (S:=S) (p:=p) x g c α k n; let Q (i : Fin 2) := fun w : H.Point n => meanSiteScore H.s (functionSites p.side (g i) k n) w.2.1 w.2.2; ∀ state : MarkedSample S p k n → H.Point n, MeasurePreserving state μ (H.law n) → (∀ i, R.value i ∘ state =ᵐ[μ] μ[r i | MeasurableSpace.comap state inferInstance]) → (∀ᵐ w ∂μ, |(μ[fun z => r 0 z * r 1 z | MeasurableSpace.comap state inferInstance]) w - R.value 0 (state w) * R.value 1 (state w)| ≤ E * (Q 0 (state w) * Q 1 (state w))) → PairProducts M k u β g R E := by
  intro n μ r Q state hπ hsing hpair; have hR (i : Fin 2) : Measurable (R.value i) := Finset.measurable_sum _ fun z _ => R.borel i z; have hQ (i : Fin 2) : Measurable (Q i) := mean_measurable H _; obtain ⟨P,hP,h₁,h₂,h₃⟩ := terminal_pair (f:=R.value) (e:=fun w => E * (Q 0 w * Q 1 w)) hπ r hR (measurable_const.mul ((hQ 0).mul (hQ 1))) hsing hpair
  have hm (I : Finset (Fin 2)) : (∫ w, ∏ i ∈ I, r i w ∂μ) = ∫ U, ∏ i ∈ I, MarkedSample.bottom g c S (siteCount p.side M (k+u)) i U
          ∂Wilson.law S.model (siteCount p.side M (k+u)) β := (MarkedSample.separated_moments hp x β a g c α k n hs I).2.trans (by
    have hN : fineSide p.side k n = siteCount p.side M (k+u) := (by rw [fineSide_eq]; simp only [n,siteCount,pow_add]; ring); have cast {j l : ℕ} [NeZero j] [NeZero l] (eq : j = l) : (∫ U, ∏ i ∈ I, MarkedSample.bottom g c S j i U ∂Wilson.law S.model j β) = ∫ U, ∏ i ∈ I, MarkedSample.bottom g c S l i U ∂Wilson.law S.model l β := (by subst l; rfl); exact cast hN)
  exact ⟨c,P,hP,fun i => (h₁ i).trans (by simpa only [Finset.prod_singleton,MarkedSample.bottom] using hm {i}),h₂.trans (by simpa only [Fin.prod_univ_two,MarkedSample.bottom] using hm Finset.univ),h₃⟩
