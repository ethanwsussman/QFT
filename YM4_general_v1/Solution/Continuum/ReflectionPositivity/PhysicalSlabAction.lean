import Solution.Continuum.ReflectionPositivity.BoundaryWords
/-! An axial interface has one link for each transverse site. Integrating them out yields the kernel whose two arguments are transverse fields on consecutive slices. Its expansion uses the matrix entries of the chosen representation and their conjugates. -/  noncomputable section  open MeasureTheory  namespace YangMills.GaugeGroups.Slice  section  section  open Construction Construction.ChessboardTori Construction.ReflectionPositivity.CrossingWeight  open KernelExpansion (wordSeriesTerm wordSeriesTerm_hasSum)  variable (S : SimpleModel) {D : ChessboardSetup} (T : TransferSetup D)
local notation "Edge" => T.PositiveTransverseEdge → S.D.G
local notation "Site" => T.TransverseSite → S.D.G
local notation "Ix" => T.PositiveTransverseEdge → Word S.D.d
local instance : SecondCountableTopology S.D.G := S.secondCountable
def boltzmannFactor (D : ChessboardSetup) (g : S.D.G) : ℂ := (Real.exp (-D.β * (1 - S.model.normalizedRealTrace g)) : ℂ)
theorem boltzmannFactor_mul_comm (x y : S.D.G) : boltzmannFactor S D (x*y) = boltzmannFactor S D (y*x) := by rw [boltzmannFactor,boltzmannFactor,S.trace_cyclic]
def axialHolonomy (ξ ξ' : Edge) (V : Site) (b : T.PositiveTransverseEdge) := V b.1.source * ξ' b * (V b.1.target)⁻¹ * (ξ b)⁻¹
def edgeWeight (ξ ξ' : Edge) (V : Site) := ∏ b : T.PositiveTransverseEdge, boltzmannFactor S D (axialHolonomy S T ξ ξ' V b)
def indexMonomial (α : Ix) (ξ : Edge) := ∏ e, wordMonomial (α e) (ξ e)
def indexWeight (α : Ix) := ∏ e, poissonWeight D.β (α e)
theorem indexWeight_nonneg (α : Ix) : 0 ≤ indexWeight S T α := Finset.prod_nonneg fun e _ => mul_nonneg (Real.exp_pos (-D.β)).le (wordCoeff_nonneg D.beta_pos.le (α e))
theorem summable_indexWeight : Summable (indexWeight S T) := LatticeProductSums.summable_coordinate_product (fun _ : T.PositiveTransverseEdge => poissonWeight (n := S.D.d) D.β) fun _ => (hasSum_wordCoeff D.beta_pos.le S.D.d).summable.mul_left (Real.exp (-D.β))
def gaugeAct (V : Site) (ξ : Edge) : Edge := fun b => V b.1.source * ξ b * (V b.1.target)⁻¹
def averagedMonomial (μ : Measure Site) (α : Ix) (ξ : Edge) : ℂ := ∫ V, indexMonomial S T α (gaugeAct S T V ξ) ∂μ
def normalizedMonomial (μ : Measure Site) (α : Ix) (ξ : Edge) := (Real.sqrt (indexWeight S T α) : ℂ) * averagedMonomial S T μ α ξ
def indexSeriesTerm (x y : Edge) (α : Ix) : ℂ := (indexWeight S T α : ℂ) * starRingEnd ℂ (indexMonomial S T α x) * indexMonomial S T α y
theorem indexSeriesTerm_hasSum (ξ ξ' : Edge) : HasSum (indexSeriesTerm S T ξ ξ') (∏ b, boltzmannFactor S D ((ξ b)⁻¹ * ξ' b)) := by
  have hw (b) : HasSum (wordSeriesTerm D.β (ξ b) (ξ' b)) (boltzmannFactor S D ((ξ b)⁻¹ * ξ' b)) := by
    rw [boltzmannFactor_mul_comm, boltzmannFactor]; convert (wordSeriesTerm_hasSum D.beta_pos.le (ξ b) (ξ' b)) using 1
    change (Real.exp (-D.β * (1 - (Matrix.trace ((ξ' b).val.val * star (ξ b).val.val)).re / S.D.d)) : ℂ) = (Real.exp (-D.β) : ℂ) * (Real.exp (D.β / S.D.d * (Matrix.trace ((ξ' b).val.val * star (ξ b).val.val)).re) : ℂ); rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have h := (LatticeProductSums.hasSum_pi_prod_fintype (fun b => wordSeriesTerm D.β (ξ b) (ξ' b)) (fun b => (hw b).summable.norm)).2; simp only [(hw _).tsum_eq] at h; refine h.congr_fun fun α => ?_; simp only [indexSeriesTerm, wordSeriesTerm, indexWeight, indexMonomial, Finset.prod_mul_distrib, map_prod, Complex.ofReal_prod]
theorem norm_indexMonomial_le_one (α : Ix) (ξ : Edge) : ‖indexMonomial S T α ξ‖ ≤ 1 := by rw [indexMonomial, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ReflectionPositivity.CrossingWeight.norm_wordMonomial_le _ _
-- Expansion
theorem continuous_indexMonomial_comp {X : Type*} [TopologicalSpace X] (α : Ix) {Ψ : X → Edge} (hΨ : Continuous Ψ) : Continuous fun x => indexMonomial S T α (Ψ x) := by unfold indexMonomial; exact continuous_finsetProd _ fun b _ => (ReflectionPositivity.CrossingWeight.continuous_wordMonomial (α b)).comp ((continuous_apply b).comp hΨ)
theorem continuous_gaugeAct {X : Type*} [TopologicalSpace X] {Φ : X → Site} {Ψ : X → Edge} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) : Continuous fun x => gaugeAct S T (Φ x) (Ψ x) := by unfold gaugeAct; fun_prop
variable (μ : Measure (T.TransverseSite → S.D.G)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
theorem continuous_normalizedMonomial (α : Ix) : Continuous (normalizedMonomial S T μ α) := by have h : Continuous (Function.uncurry fun (ξ : Edge) (V : Site) => indexMonomial S T α (gaugeAct S T V ξ)) := continuous_indexMonomial_comp S T α (continuous_gaugeAct S T continuous_snd continuous_fst); unfold normalizedMonomial averagedMonomial; refine continuous_const.mul ?_; simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
-- Kernel
theorem boltzmannFactor_gaugeAct_eq (ξ ξ' : Edge) (V₁ V₂ : Site) (b : T.PositiveTransverseEdge) : boltzmannFactor S D ((gaugeAct S T V₁ ξ b)⁻¹ * gaugeAct S T V₂ ξ' b) = boltzmannFactor S D (axialHolonomy S T ξ ξ' (fun y => (V₁ y)⁻¹ * V₂ y) b) := by unfold gaugeAct axialHolonomy; symm; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ (V₁ b.1.target) (ξ b)⁻¹, boltzmannFactor_mul_comm]; apply congrArg (boltzmannFactor S D); group
theorem integral_indexSeriesTerm (ξ ξ' : Edge) (α : Ix) : ∫ p : Site × Site, indexSeriesTerm S T (gaugeAct S T p.1 ξ) (gaugeAct S T p.2 ξ') α ∂μ.prod μ = starRingEnd ℂ (normalizedMonomial S T μ α ξ) * normalizedMonomial S T μ α ξ' := by have hs : ((Real.sqrt (indexWeight S T α) : ℝ) : ℂ) * (Real.sqrt (indexWeight S T α) : ℝ) = (indexWeight S T α : ℂ) := (by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (indexWeight_nonneg S T α)]); have h := integral_prod_mul (μ := μ) (ν := μ) (fun V : Site => (indexWeight S T α : ℂ) * starRingEnd ℂ (indexMonomial S T α (gaugeAct S T V ξ))) (fun V : Site => indexMonomial S T α (gaugeAct S T V ξ')); simp only [integral_const_mul, integral_conj] at h; unfold indexSeriesTerm; rw [h]; unfold normalizedMonomial averagedMonomial; rw [map_mul, Complex.conj_ofReal, ← hs]; ring
theorem expansion (ξ ξ' : Edge) : HasSum (fun α => starRingEnd ℂ (normalizedMonomial S T μ α ξ) * normalizedMonomial S T μ α ξ') (∫ V, edgeWeight S T ξ ξ' V ∂μ) ∧ ∀ α, ‖starRingEnd ℂ (normalizedMonomial S T μ α ξ) * normalizedMonomial S T μ α ξ'‖ ≤ indexWeight S T α := by
  have hA : Continuous fun p : Site × Site => gaugeAct S T p.1 ξ := continuous_gaugeAct S T continuous_fst continuous_const; have hB : Continuous fun p : Site × Site => gaugeAct S T p.2 ξ' := continuous_gaugeAct S T continuous_snd continuous_const; let F (α : Ix) (p : Site × Site) := indexSeriesTerm S T (gaugeAct S T p.1 ξ) (gaugeAct S T p.2 ξ') α; have hm (α) : Measurable (F α) := ((continuous_const.mul (Complex.continuous_conj.comp (continuous_indexMonomial_comp S T α hA))).mul (continuous_indexMonomial_comp S T α hB)).measurable
  have h := CyclicTraceFormula.integrate_series (μ := μ.prod μ)
    hm (summable_indexWeight S T) (fun α p => by
      dsimp only [F, indexSeriesTerm]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (indexWeight_nonneg S T α), RCLike.norm_conj]
      exact (mul_le_of_le_one_right (mul_nonneg (indexWeight_nonneg S T α) (norm_nonneg _)) (norm_indexMonomial_le_one S T α _)).trans (mul_le_of_le_one_right (indexWeight_nonneg S T α) (norm_indexMonomial_le_one S T α _)))
  -- The crossing weight depends only on the relative gauge V₁⁻¹ V₂.
  have he (p : Site × Site) : ∑' α, F α p = edgeWeight S T ξ ξ' (p.1⁻¹ * p.2) := (indexSeriesTerm_hasSum S T _ _).tsum_eq.trans (Finset.prod_congr rfl fun b _ => boltzmannFactor_gaugeAct_eq S T ξ ξ' p.1 p.2 b); have hK := (measurePreserving_prod_inv_mul μ μ).integral_comp (MeasurableEquiv.shearMulRight Site).symm.measurableEmbedding (fun p => edgeWeight S T ξ ξ' p.2); rw [integral_fun_snd, probReal_univ, one_smul] at hK; simp only [he, hK] at h; simpa only [F, integral_indexSeriesTerm] using! h
end  /-! Cut a periodic box into slabs. Each slab contains its transverse links and all axial links except those at the interface with its predecessor. The omitted links form an independent set of coordinates. -/  open Construction Construction.ChessboardTori  variable (S : SimpleModel) {D : ChessboardSetup} (T : TransferSetup D)
local instance : SecondCountableTopology S.D.G := S.secondCountable
def law (A : Type) : Measure (A → S.D.G) := Measure.infinitePi fun _ => S.D.haar
instance (A : Type) : IsProbabilityMeasure (law S A) := by unfold law; infer_instance
instance (A : Type) [Countable A] : (law S A).IsHaarMeasure := by
  let : S.D.haar.IsHaarMeasure := by unfold GaugeDatum.haar; infer_instance
  suffices (law S A).IsMulLeftInvariant from Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp) (by simp) (by simp)
  refine ⟨fun g => ?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : A => S.D.haar) (f := fun i => (g i * ·)) (fun i => measurable_const_mul _)
  simp only [map_mul_left_eq_self] at h; exact h
abbrev Edge := T.PositiveTransverseEdge → S.D.G
abbrev Site := T.TransverseSite → S.D.G
abbrev Slab := (Fin T.ratioNat → Edge S T) × (Fin (T.ratioNat - 1) → Site S T)
def slabLaw : Measure (Slab S T) := (Measure.pi fun _ : Fin T.ratioNat => law S T.PositiveTransverseEdge).prod (Measure.pi fun _ : Fin (T.ratioNat - 1) => law S T.TransverseSite)
instance : IsProbabilityMeasure (slabLaw S T) := by unfold slabLaw; infer_instance
def slabReverse (η : Slab S T) : Slab S T := (fun j => η.1 j.rev, fun j => (η.2 j.rev)⁻¹)
def reflectConj (Φ : Slab S T → ℂ) (η : Slab S T) := starRingEnd ℂ (Φ (slabReverse S T η))
def BoundedTest (Φ : Slab S T → ℂ) := Measurable Φ ∧ ∃ C : ℝ, ∀ η, ‖Φ η‖ ≤ C
theorem reverse_twice : Function.Involutive (slabReverse S T) := fun η => by simp [slabReverse]
theorem reverse_preserves : MeasurePreserving (slabReverse S T) (slabLaw S T) (slabLaw S T) := by let ν := law S T.TransverseSite; let : ν.IsInvInvariant := isInvInvariant_of_isProbabilityMeasure _; have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin T.ratioNat => law S T.PositiveTransverseEdge) Fin.revPerm).symm; have h₂ := (measurePreserving_piCongrLeft (fun _ : Fin (T.ratioNat - 1) => ν) Fin.revPerm).symm; exact h₁.prod ((measurePreserving_pi (fun _ : Fin (T.ratioNat - 1) => ν) (fun _ => ν) (fun _ => Measure.measurePreserving_inv ν) :).comp h₂)
theorem bounded_reflect {Φ : Slab S T → ℂ} (hΦ : BoundedTest S T Φ) : BoundedTest S T (reflectConj S T Φ) := by obtain ⟨hm,C,hC⟩ := hΦ; exact ⟨Complex.continuous_conj.measurable.comp (hm.comp (reverse_preserves S T).measurable), C, fun η => by simpa [reflectConj] using hC (slabReverse S T η)⟩
def first (η : Slab S T) := η.1 ⟨0, by have := T.two_le_ratioNat; omega⟩
def last (η : Slab S T) := η.1 ⟨T.ratioNat-1, by have := T.two_le_ratioNat; omega⟩
theorem first_reverse (η : Slab S T) : first S T (slabReverse S T η) = last S T η := by
  simp only [first,last,slabReverse]; exact congrArg η.1 (Fin.ext (by simp only [Fin.val_rev]))
theorem last_reverse (η : Slab S T) : last S T (slabReverse S T η) = first S T η := by rw [← first_reverse,reverse_twice S T η]
variable (m : SlabCount)
abbrev Config := (T.torusPeriods m).ForwardEdge → S.D.G
local notation "Z" => ZMod (m : ℕ)
def transverse (U : Config S T m) (i : T.SliceLabel m) : Edge S T := fun b => U (T.forwardEdgeEquiv m (.inl (i,b)))
def axial (U : Config S T m) (i : T.SliceLabel m) : Site S T := fun y => U (T.forwardEdgeEquiv m (.inr (i,y)))
def restrict (k : Z) (U : Config S T m) : Slab S T := (fun j => transverse S T m U (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1)), fun j => axial S T m U (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1)))
def decompose : Config S T m →* (Z → Slab S T) × (Z → Site S T) where
  toFun U := (fun k => restrict S T m k U, fun k => axial S T m U (T.slabSliceIndex m k 0))
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem relabel {A B : Type} (e : A ≃ B) : MeasurePreserving (fun (U : B → S.D.G) a => U (e a)) (law S B) (law S A) := ⟨Measurable.of_eval fun _ => measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : B => S.D.haar) e.injective⟩
private theorem split_law {A B : Type} : MeasurePreserving (fun f : A ⊕ B → S.D.G => (f ∘ Sum.inl, f ∘ Sum.inr)) (law S (A ⊕ B)) ((law S A).prod (law S B)) := MeasurePreserving.symm (MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => S.D.G)).symm (ProductCoordinates.infinitePi_sumElim_preserving (A := A) (B := B) S.D.haar)
private theorem curry_law {I κ : Type} [Fintype I] : MeasurePreserving (fun (f : I × κ → S.D.G) i b => f (i,b)) (law S (I × κ)) (Measure.pi fun _ : I => law S κ) := by refine ⟨Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩; rw [← Measure.infinitePi_eq_pi]; exact Measure.infinitePi_map_curry (fun (_ : I) (_ : κ) => S.D.haar)
theorem decompose_preserves : MeasurePreserving (decompose S T m) (law S (T.torusPeriods m).ForwardEdge) ((Measure.pi fun _ : Z => slabLaw S T).prod (Measure.pi fun _ : Z => law S T.TransverseSite)) := by letI sfPi (I : Type) : SFinite (law S I) := inferInstance; have h₃ := curry_law S (I := Z) (κ := T.SlabCoord); have h₅ := ((measurePreserving_pi (fun _ : Z => law S T.SlabCoord) (fun _ => slabLaw S T) (fun _ => (((curry_law S (I := Fin T.ratioNat) (κ := T.PositiveTransverseEdge)).prod (curry_law S (I := Fin (T.ratioNat - 1)) (κ := T.TransverseSite))).comp (split_law S))) :).comp h₃).prod (curry_law S (I := Z) (κ := T.TransverseSite)); exact h₅.comp ((split_law S (A := Z × T.SlabCoord) (B := Z × T.TransverseSite)).comp (relabel S (T.slabCoordEquiv m)))
end  /-! The slab integral on a torus of even length is a trace of alternating copies of a matrix and its adjoint. Lengthening the torus by a factor j bounds this trace by its original value to the power j. This is the estimate for the unnormalized integral. -/  section  section  open Construction Construction.ChessboardTori Construction.SquareSummable  open CyclicTraceFormula (integrable_of_norm_le integrate_series hasSum_cyclicTraceTerm)  open Construction.ReflectionPositivity.CrossingWeight (Word)  variable (S : SimpleModel) {D : ChessboardSetup} (T : TransferSetup D)
local instance : SecondCountableTopology S.D.G := S.secondCountable
local instance (n : ℕ) : Nonempty (Word n) := ⟨⟨0, Fin.elim0⟩⟩
local notation "Ix" => T.PositiveTransverseEdge → Word S.D.d
local notation "M" => normalizedMonomial S T (law S T.TransverseSite)
theorem measurable_first : Measurable (first S T) := (measurable_pi_apply _).comp measurable_fst
theorem measurable_last : Measurable (last S T) := (measurable_pi_apply _).comp measurable_fst
theorem measurable_monomial (α : Ix) : Measurable (M α) := (continuous_normalizedMonomial S T _ α).measurable
def matrix (Φ : Slab S T → ℂ) (α α' : Ix) := ∫ η, M α (first S T η) * Φ η * starRingEnd ℂ (M α' (last S T η)) ∂slabLaw S T
theorem adjoint_matrix (Φ : Slab S T → ℂ) : adjointKernel (matrix S T Φ) = matrix S T (reflectConj S T Φ) := by
  obtain ⟨hinv, hmp⟩ := reverse_twice S T, reverse_preserves S T; have he : MeasurableEmbedding (slabReverse S T) := (MeasurableEquiv.ofInvolutive _ hinv hmp.measurable).measurableEmbedding; funext α α'; simp only [adjointKernel,matrix]; rw [← integral_conj, ← hmp.integral_comp he (fun η => M α (first S T η) * reflectConj S T Φ η * starRingEnd ℂ (M α' (last S T η)))]; exact integral_congr_ae (ae_of_all _ fun η => by simp only [first_reverse,last_reverse,reflectConj,hinv η,map_mul,Complex.conj_conj]; ring)
def transfer (x y : Edge S T) := ∫ V, edgeWeight S T x y V ∂law S T.TransverseSite
theorem boltzmann_cont : Continuous (boltzmannFactor S D) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub S.trace_continuous)).rexp
theorem edge_cont : Continuous fun p : Edge S T × Edge S T × Site S T => edgeWeight S T p.1 p.2.1 p.2.2 := by exact continuous_finsetProd _ fun b _ => (boltzmann_cont S (D := D)).comp (by unfold axialHolonomy; fun_prop)
variable (m : SlabCount)
local notation "Z" => ZMod (m : ℕ)
def slabProduct (Φ : Z → Slab S T → ℂ) := ∫ U, ∏ k : Z, (Φ k (restrict S T m k U) * edgeWeight S T (transverse S T m U (T.slabSliceIndex m k 0)) (transverse S T m U (T.slabSliceIndex m k 1)) (axial S T m U (T.slabSliceIndex m k 0))) ∂law S (T.torusPeriods m).ForwardEdge
def alternating (Φ : Slab S T → ℂ) := slabProduct S T m fun k => if Even k.val then Φ else reflectConj S T Φ
private theorem sf_of_prob {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] : SigmaFinite μ := inferInstance
private theorem sf_pi_of_prob {A I : Type} [MeasurableSpace A] [Fintype I] (μ : Measure A) [IsProbabilityMeasure μ] : SFinite (Measure.pi fun _ : I => μ) := inferInstance
def periodIntegrand (Φ : Z → Slab S T → ℂ) (p : (Z → Slab S T) × (Z → Site S T)) : ℂ := ∏ k, (Φ k (p.1 k) * edgeWeight S T (last S T (p.1 (k - 1))) (first S T (p.1 k)) (p.2 k))
theorem measurable_periodIntegrand {Φ : Z → Slab S T → ℂ} (hΦ : ∀ k, Measurable (Φ k)) : Measurable (periodIntegrand S T m Φ) := by
  unfold periodIntegrand; refine Finset.measurable_fun_prod _ fun k _ => ((hΦ k).comp ((measurable_pi_apply k).comp measurable_fst)).mul ?_; unfold edgeWeight; refine Finset.measurable_fun_prod _ fun b _ => (boltzmann_cont S (D := D)).measurable.comp ?_
  unfold axialHolonomy last first; fun_prop
theorem product_transfer {Φ : Z → Slab S T → ℂ} (hΦ : ∀ k, Measurable (Φ k)) {C : Z → ℝ} (hC : ∀ k η, ‖Φ k η‖ ≤ C k) : slabProduct S T m Φ = ∫ ζ, ∏ k, (Φ k (ζ k) * transfer S T (last S T (ζ (k - 1))) (first S T (ζ k))) ∂(Measure.pi fun _ : Z => slabLaw S T) := by
  let : SigmaFinite (law S T.TransverseSite) := sf_of_prob _; let : SFinite (Measure.pi fun _ : Z => slabLaw S T) := sf_pi_of_prob _; let : SFinite (Measure.pi fun _ : Z => law S T.TransverseSite) := sf_pi_of_prob _; obtain ⟨hdec, hmeas⟩ := decompose_preserves S T m, measurable_periodIntegrand S T m hΦ
  have h1 : slabProduct S T m Φ = ∫ p, periodIntegrand S T m Φ p
      ∂(Measure.map (decompose S T m) (law S (T.torusPeriods m).ForwardEdge)) := by
    rw [integral_map hdec.measurable.aemeasurable hmeas.aestronglyMeasurable]; unfold slabProduct periodIntegrand; have hlast : (((T.ratioNat - 1 : ℕ) : ℤ) + 1) = (T.ratioNat : ℤ) := (by have := T.two_le_ratioNat; omega); refine integral_congr_ae (ae_of_all _ fun U => Finset.prod_congr rfl fun k _ => ?_); have hd : decompose S T m U = (fun k => restrict S T m k U,fun k => axial S T m U (T.slabSliceIndex m k 0)) := rfl; rw [hd]; simp only [edgeWeight, last, first, restrict, hlast, Nat.cast_zero, zero_add, ← T.slabSliceIndex_succ_zero, sub_add_cancel]
  rw [h1, hdec.map_eq, integral_prod]
  swap
  · obtain ⟨A,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (edge_cont S T).continuousOn; refine integrable_of_norm_le hmeas (∏ k, C k * A) fun p => ?_; rw [periodIntegrand, norm_prod]; refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_; rw [norm_mul]; exact mul_le_mul (hC k (p.1 k)) (hM (last S T (p.1 (k - 1)), first S T (p.1 k), p.2 k) (Set.mem_univ _)) (norm_nonneg _) ((norm_nonneg _).trans (hC k (p.1 k)))
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [periodIntegrand]; refine (integral_fintype_prod_eq_prod (E := fun _ : Z => Site S T) (μ := fun _ => law S T.TransverseSite) (fun
    (k : Z) (w : Site S T) => Φ k (ζ k) * edgeWeight S T (last S T (ζ (k - 1))) (first S T (ζ k)) w)).symm ▸ Finset.prod_congr rfl fun k _ => ?_
  rw [integral_const_mul]; rfl
def expansionSummand (Φ : Z → Slab S T → ℂ) (α : Z → Ix) (ζ : Z → Slab S T) : ℂ := ∏ k, (Φ k (ζ k) * (starRingEnd ℂ (M (α k) (last S T (ζ (k - 1)))) * M (α k) (first S T (ζ k))))
theorem hasSum_expansionSummand (Φ : Z → Slab S T → ℂ) (ζ : Z → Slab S T) : HasSum (fun α => expansionSummand S T m Φ α ζ) (∏ k, Φ k (ζ k) * transfer S T (last S T (ζ (k - 1))) (first S T (ζ k))) := by
  set g : Z → Ix → ℂ := fun k a => Φ k (ζ k) * (starRingEnd ℂ (M a (last S T (ζ (k - 1)))) * M a (first S T (ζ k))) with hg; have hs (k) : HasSum (g k) (Φ k (ζ k) * transfer S T (last S T (ζ (k - 1))) (first S T (ζ k))) := ((expansion S T (law S T.TransverseSite) _ _).1).mul_left _; simpa only [fun k => (hs k).tsum_eq] using! (LatticeProductSums.hasSum_pi_prod_fintype g (fun k => (hs k).summable.norm)).2
theorem measurable_expansionSummand {Φ : Z → Slab S T → ℂ} (hΦ : ∀ k, Measurable (Φ k)) (α : Z → Ix) : Measurable (expansionSummand S T m Φ α) := by unfold expansionSummand; refine Finset.measurable_fun_prod _ fun k _ => ?_; have hpi (i : Z) : Measurable fun ζ : Z → Slab S T => ζ i := measurable_pi_apply i; have hlast := (measurable_monomial S T (α k)).comp ((measurable_last S T).comp (hpi (k - 1))); exact ((hΦ k).comp (hpi k)).mul ((Complex.continuous_conj.measurable.comp hlast).mul ((measurable_monomial S T (α k)).comp ((measurable_first S T).comp (hpi k))))
theorem integral_expansionSummand (Φ : Z → Slab S T → ℂ) (α : Z → Ix) : ∫ ζ, expansionSummand S T m Φ α ζ ∂(Measure.pi fun _ : Z => slabLaw S T) = ∏ k, matrix S T (Φ k) (α k) (α (k + 1)) := by
  let : SigmaFinite (slabLaw S T) := sf_of_prob _; have h1 (ζ) : expansionSummand S T m Φ α ζ = ∏ k, (M (α k) (first S T (ζ k)) * Φ k (ζ k) * starRingEnd ℂ (M (α (k + 1)) (last S T (ζ k)))) := by
    simp only [expansionSummand, Finset.prod_mul_distrib]; rw [(show ∏ k, starRingEnd ℂ (M (α k) (last S T (ζ (k - 1)))) = ∏ k, starRingEnd ℂ (M (α (k + 1)) (last S T (ζ k))) by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : Z)) (fun k => starRingEnd ℂ (M (α k) (last S T (ζ (k - 1)))))]
      simp)]; ring
  simp only [h1]; exact integral_fintype_prod_eq_prod (E := fun _ : Z => Slab S T) (μ := fun _ => slabLaw S T) (fun (k : Z) (η : Slab S T) => M (α k) (first S T η) * Φ k η * starRingEnd ℂ (M (α (k + 1)) (last S T η)))
theorem hasSum_slabProduct {Φ : Z → Slab S T → ℂ} (hΦ : ∀ k, BoundedTest S T (Φ k)) : HasSum (fun α : Z → Ix => ∏ k, matrix S T (Φ k) (α k) (α (k + 1))) (slabProduct S T m Φ) := by
  have hm (k) : Measurable (Φ k) := (hΦ k).1; choose C hC using fun k => (hΦ k).2; have hW := LatticeProductSums.summable_coordinate_product (fun k α => C k * indexWeight S T α) (fun _ => (summable_indexWeight S T).mul_left _)
  obtain ⟨h, -⟩ := integrate_series (μ := Measure.pi fun _ : Z => slabLaw S T) (measurable_expansionSummand S T m hm) hW (fun α ζ => by
      rw [expansionSummand, norm_prod]; refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_; rw [norm_mul]
      exact mul_le_mul (hC k _) ((expansion S T (law S T.TransverseSite) _ _).2 (α k)) (norm_nonneg _) ((norm_nonneg _).trans (hC k (ζ k))))
  simp only [integral_expansionSummand] at h; rw [product_transfer S T m hm hC]
  simpa only [(show (fun ζ : Z → Slab S T => ∏ k, (Φ k (ζ k) * transfer S T (last S T (ζ (k - 1))) (first S T (ζ k)))) = fun ζ => ∑' α, expansionSummand S T m Φ α ζ from
    funext fun ζ => (hasSum_expansionSummand S T m Φ ζ).tsum_eq.symm)] using h
theorem alternating_trace (Φ : Slab S T → ℂ) (hΦ : BoundedTest S T Φ) : HasSum (cyclicTraceTerm (alternatingKernels (matrix S T Φ) (m : ℕ))) (alternating S T m Φ) := by
  let F (k : Z) := if Even k.val then Φ else reflectConj S T Φ
  have h := hasSum_cyclicTraceTerm m (fun k => matrix S T (F k)) (hasSum_slabProduct S T m (fun (k : Z) => show BoundedTest S T (F k) by simp [F,apply_ite (BoundedTest S T),hΦ,bounded_reflect S T hΦ]))
  suffices he : (fun k : Fin (m : ℕ) => matrix S T (F (k.val : Z))) = alternatingKernels (matrix S T Φ) (m : ℕ) by rw [he] at h; exact h
  funext k; simp only [F,alternatingKernels,ZMod.val_natCast_of_lt k.2,apply_ite (matrix S T),adjoint_matrix]
theorem stretch (hm : Even (m : ℕ)) (Φ : Slab S T → ℂ) (hΦ : BoundedTest S T Φ) (j : ℕ) (hj : 1 ≤ j) : (alternating S T (SlabCount.scale j hj m) Φ).im = 0 ∧ 0 ≤ (alternating S T (SlabCount.scale j hj m) Φ).re ∧ (alternating S T (SlabCount.scale j hj m) Φ).re ≤ (alternating S T m Φ).re ^ j := by have ht := CyclicTraceProducts.cyclicTraceProductBounds_holds Ix (m : ℕ) m.2 hm; exact (ht.1 _ _ (alternating_trace S T m Φ hΦ)).2.2 j hj _ (alternating_trace S T (SlabCount.scale j hj m) Φ hΦ)
end  /-! Separate the plaquettes lying in one slab from those which join two successive slabs. The crossing plaquettes give the kernel used in the stretch estimate. The weight of the remaining plaquettes is invariant under reversal of the slab. -/  open Construction Construction.ChessboardTori  variable (S : SimpleModel) {D : ChessboardSetup} (T : TransferSetup D)
local instance : SecondCountableTopology S.D.G := S.secondCountable
section  open BoxTorus  variable {L : ℕ} {κ : ℤ} {ℓ : Fin 4 → ℝ} (U : ForwardEdge L κ ℓ → S.D.G)
def read (b : DirectedEdge L κ ℓ) : S.D.G := open Classical in
  if h : b.IsForward then U ⟨b,h⟩ else (U ⟨b.flip,DirectedEdge.flip_isForward h⟩)⁻¹
def loop (p : Face L κ ℓ) : S.D.G := read S U (edgeFrom p.corner p.dir₁) * read S U (edgeFrom (p.corner + gridStep L κ ℓ p.dir₁) p.dir₂) * (read S U (edgeFrom (p.corner + gridStep L κ ℓ p.dir₂) p.dir₁))⁻¹ * (read S U (edgeFrom p.corner p.dir₂))⁻¹
def energy (p : Face L κ ℓ) := 1 - S.model.normalizedRealTrace (loop S U p)
def action := ∑ᶠ p : Face L κ ℓ, energy S U p
end
def planar (ξ : Edge S T) (q : T.TransverseFace) := ξ (T.forwardEdge q.corner q.axis₁) * ξ (T.forwardEdge (q.corner + T.transverseStep q.axis₁) q.axis₂) * (ξ (T.forwardEdge (q.corner + T.transverseStep q.axis₂) q.axis₁))⁻¹ * (ξ (T.forwardEdge q.corner q.axis₂))⁻¹
section  open TransferSetup  variable (m : SlabCount) (U : Config S T m) (i : T.SliceLabel m)
theorem slice_read (b : T.PositiveTransverseEdge) : read S U (T.sliceEdge m i b) = transverse S T m U i b := dite_eq_left (T.sliceEdge_isForward m i b)
theorem axial_read (y : T.TransverseSite) : read S U (T.axialEdge m i y) = axial S T m U i y := dite_eq_left (T.axialEdge_isForward m i y)
theorem energy_axial (b : T.PositiveTransverseEdge) : energy S U (T.axialFace m i b) = 1 - S.model.normalizedRealTrace (axialHolonomy S T (transverse S T m U i) (transverse S T m U (i+1)) (axial S T m U i) b) := by unfold energy; apply congrArg (1 - ·); obtain ⟨h₁, h₂⟩ := T.gridSite_add_transverseStep m i b.1.source (T.edgeAxis b), T.gridSite_add_one m i b.1.source; rw [← T.target_sub_source,add_sub_cancel] at h₁; have e₁ (j) : BoxTorus.edgeFrom (T.gridSite m j b.1.source) (T.edgeAxis b).1 = T.sliceEdge m j b := (by rw [edgeFrom_transverse,forwardEdge_source_edgeAxis]); rcases lt_or_gt_of_ne (T.edgeAxis b).2 with h|h; · { refine Eq.trans ?_ (S.trace_inv _); apply congrArg S.model.normalizedRealTrace; simp only [loop,axialFace,Slice.axialHolonomy]; rw [min_eq_right h.le,max_eq_left h.le,← h₁,← h₂,edgeFrom_axis,edgeFrom_axis,e₁,e₁]; simp only [axial_read,slice_read]; change transverse S T m U i b * axial S T m U i b.1.target * (transverse S T m U (i+1) b)⁻¹ * (axial S T m U i b.1.source)⁻¹ = (axial S T m U i b.1.source * transverse S T m U (i+1) b * (axial S T m U i b.1.target)⁻¹ * (transverse S T m U i b)⁻¹)⁻¹; group }; · { simp only [loop,axialFace,Slice.axialHolonomy]; rw [min_eq_left h.le,max_eq_right h.le,← h₁,← h₂,edgeFrom_axis,edgeFrom_axis,e₁,e₁]; simp only [axial_read,slice_read] }
theorem energy_planar (q : T.TransverseFace) : energy S U (T.sliceFace m i q) = 1 - S.model.normalizedRealTrace (planar S T (transverse S T m U i) q) := by simp only [energy,loop,sliceFace,planar]; erw [← T.gridSite_add_transverseStep m i q.corner q.axis₁,← T.gridSite_add_transverseStep m i q.corner q.axis₂]; rw [edgeFrom_transverse T m i _ q.axis₁,edgeFrom_transverse T m i _ q.axis₂, edgeFrom_transverse T m i _ q.axis₂,edgeFrom_transverse T m i _ q.axis₁]; simp only [slice_read]
end
def density (η : Slab S T) : ℂ := (∏ j : Fin T.ratioNat, ∏ q : T.TransverseFace, boltzmannFactor S D (planar S T (η.1 j) q)) *
  ∏ j : Fin (T.ratioNat - 1), ∏ b : T.PositiveTransverseEdge, boltzmannFactor S D (axialHolonomy S T (η.1 ⟨j,by have := j.2; omega⟩)
      (η.1 ⟨j+1,by have := j.2; omega⟩) (η.2 j) b)
theorem density_cont : Continuous (density S T) := by unfold density; exact Continuous.mul (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun q _ => (by apply (boltzmann_cont S (D := D)).comp; unfold planar; fun_prop)) (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun b _ => (by apply (boltzmann_cont S (D := D)).comp; unfold axialHolonomy; fun_prop))
theorem density_bounded : BoundedTest S T (density S T) := by have hc := density_cont S T; obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn; exact ⟨hc.measurable,C,fun η => hC η (Set.mem_univ _)⟩
theorem weight_reverse (ξ ξ' : Edge S T) (V : Site S T) (b : T.PositiveTransverseEdge) : starRingEnd ℂ (boltzmannFactor S D (axialHolonomy S T ξ' ξ V⁻¹ b)) = boltzmannFactor S D (axialHolonomy S T ξ ξ' V b) := by
  simp only [boltzmannFactor,Complex.conj_ofReal]; let tr : S.D.G → ℝ := S.model.normalizedRealTrace
  suffices ht : tr (axialHolonomy S T ξ' ξ V⁻¹ b) = tr (axialHolonomy S T ξ ξ' V b) by exact congrArg (fun r : ℝ => (Real.exp (-D.β * (1 - r)) : ℂ)) ht
  have inv (u : S.D.G) : tr u⁻¹ = tr u := S.trace_inv u; have cyc (u v : S.D.G) : tr (u*v) = tr (v*u) := S.trace_cyclic u v; rw [← inv (axialHolonomy S T ξ' ξ V⁻¹ b)]; rw [(show (axialHolonomy S T ξ' ξ V⁻¹ b)⁻¹ = ξ' b * (V b.1.target)⁻¹ * (ξ b)⁻¹ * V b.1.source by simp only [axialHolonomy,Pi.inv_apply,mul_inv_rev,inv_inv,mul_assoc]),cyc _ (V b.1.source)]; simp only [axialHolonomy,mul_assoc]
theorem density_reverse : reflectConj S T (density S T) = density S T := by
  funext η; simp only [reflectConj,density,slabReverse,map_mul,map_prod]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv Fin.revPerm _ _ fun j => by simp only [boltzmannFactor,Complex.conj_ofReal]; rfl) ?_
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun j => Finset.prod_congr rfl fun b _ => ?_; have h₁ : (⟨j.val,by omega⟩ : Fin T.ratioNat).rev = ⟨j.rev.val+1,by have := j.rev.isLt; omega⟩ := by ext; simp only [Fin.val_rev]; omega
    have h₂ : (⟨j.val+1,by omega⟩ : Fin T.ratioNat).rev = ⟨j.rev.val,by have := j.rev.isLt; omega⟩ := by ext; simp only [Fin.val_rev]; omega
    rw [h₁,h₂]; exact weight_reverse S T _ _ (η.2 j.rev) b
theorem split_action (m : SlabCount) (U : Config S T m) : (Real.exp (-D.β * action S U) : ℂ) = ∏ k : ZMod (m : ℕ), (density S T (restrict S T m k U) * edgeWeight S T (transverse S T m U (T.slabSliceIndex m k 0)) (transverse S T m U (T.slabSliceIndex m k 1)) (axial S T m U (T.slabSliceIndex m k 0))) := by
  let faces := T.faceOfSlices m ∘ T.slabCoordIndex m T.TransverseFace T.PositiveTransverseEdge; let e := Equiv.ofBijective faces ((T.faceOfSlices_bijective m).comp (T.slabCoordIndex_bijective m _ _)); have hsum : action S U = ∑ x, energy S U (faces x) := (finsum_comp_equiv e (f := energy S U)).symm.trans (finsum_eq_sum_of_fintype _); rw [hsum,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type, mul_add,Real.exp_add,Complex.ofReal_mul,Finset.prod_mul_distrib]
  simp only [Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]; refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type,density]; refine congrArg₂ (· * ·) ?_ ?_
    · { refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun q _ => ?_; simp only [faces,Function.comp_apply,TransferSetup.slabCoordIndex,TransferSetup.faceOfSlices, energy_planar,restrict,boltzmannFactor] }; · { refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => ?_; have he : T.slabSliceIndex m k (((j : ℕ) : ℤ)+1) + 1 = T.slabSliceIndex m k ((((j : ℕ)+1 : ℕ) : ℤ)+1) := (by rw [← TransferSetup.slabSliceIndex_add_one]; push_cast; rfl); simp only [faces,Function.comp_apply,TransferSetup.slabCoordIndex,TransferSetup.faceOfSlices, energy_axial,he,restrict,boltzmannFactor] }
  · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun b _ => ?_; have hs := T.slabSliceIndex_add_one m k 0; rw [zero_add] at hs; simp only [faces,Function.comp_apply,TransferSetup.slabCoordIndex,TransferSetup.faceOfSlices, energy_axial,hs,boltzmannFactor]
