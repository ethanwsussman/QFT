import Solution.Polymers.Chains.WeightChains  import Solution.Polymers.Contours.AZeroFactorKillsTheState  set_option autoImplicit false
section  open scoped Quaternion  open MeasureTheory  namespace YangMills.Construction.WeightedResponses  open TorusLumps TorusFields BlockAverages
theorem eq_haarUnit_of_isMulLeftInvariant (μ : Measure UnitQuaternion) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = haarUnit := ((Measure.haarMeasure_eq_iff ⊤ μ).mpr (by simp)).symm
noncomputable instance : haarUnit.IsMulRightInvariant := ⟨fun g => eq_haarUnit_of_isMulLeftInvariant (haarUnit.map (· * g))⟩
variable {n : ℕ}
theorem stepBlockFrame_period_one {L : ℕ} (i : Fin 4) : (stepBlockFrame L n).period 1 i = n := by simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
end YangMills.Construction.WeightedResponses  end  section  open scoped Classical  set_option linter.unusedSectionVars false  set_option linter.unusedVariables false  open MeasureTheory Set  namespace YangMills.Construction.ClusterExpansionOfAStep  open TorusFields TorusLumps StepSettings  open BlockAverages hiding unitStep  variable {R : StepSetup} {n : ℕ} [NeZero n]  section Shapes
theorem measurePreserving_comp_equiv {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (e : ι ≃ κ) : MeasurePreserving (fun (a : κ → X) i => a (e i)) (Measure.pi fun _ : κ => μ) (Measure.pi fun _ : ι => μ) := (measurePreserving_piCongrLeft (α := fun _ : κ => X) (fun _ => μ) e).symm
theorem TranslationInvariance.lintegral_pi_comp_equiv {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (e : ι ≃ κ) (f : (ι → X) → ENNReal) : ∫⁻ a, f (fun i => a (e i)) ∂(Measure.pi fun _ : κ => μ) = ∫⁻ b, f b ∂(Measure.pi fun _ : ι => μ) := by exact (measurePreserving_comp_equiv μ e).lintegral_comp_emb ((MeasurableEquiv.piCongrLeft (fun _ : κ => X) e).symm).measurableEmbedding f
variable (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side))  end Shapes
-- Merge
theorem measurePreserving_readPair {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {read : ι → κ ⊕ ι} (hread : Function.Injective read) : MeasurePreserving (fun (p : (κ → X) × (ι → X)) i => Sum.elim p.1 p.2 (read i)) ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := (show MeasurePreserving (fun (w : κ ⊕ ι → X) i => w (read i)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) from ⟨Measurable.of_eval fun i => measurable_pi_apply _, (by simpa only [Measure.infinitePi_eq_pi] using (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ ⊕ ι => μ) hread))⟩).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ ι => μ))
theorem measurePreserving_overwrite {ι X : Type} [Fintype ι] [MeasurableSpace X] (S : Finset ι) [DecidablePred (· ∈ S)] (μ : Measure X) [IsProbabilityMeasure μ] : MeasurePreserving (fun (p : (S → X) × (ι → X)) i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 i)
      ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  let read : ι → S ⊕ ι := fun i => if h : i ∈ S then .inl ⟨i, h⟩ else .inr i
  have hread : Function.Injective read := Function.LeftInverse.injective (g := Sum.elim Subtype.val id) fun i => by by_cases hi : i ∈ S <;> simp [read, hi]
  convert measurePreserving_readPair μ hread using 1; funext p i; change (if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 i) = Sum.elim p.1 p.2 (read i)
  by_cases hi : i ∈ S <;> simp [read, hi]
noncomputable def joinOnSubset {ι X : Type} [DecidableEq ι] (U A : Finset ι) (p : (A → X) × ((U \ A : Finset ι) → X)) : U → X := fun z => if h : (z : ι) ∈ A then p.1 ⟨z, h⟩ else p.2 ⟨z, Finset.mem_sdiff.mpr ⟨z.2, h⟩⟩
theorem measurePreserving_joinOnSubset {ι X : Type} [DecidableEq ι] [MeasurableSpace X] (U A : Finset ι) (hA : A ⊆ U) (μ : Measure X) [SigmaFinite μ] : MeasurePreserving (joinOnSubset U A) ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : (U \ A : Finset ι) => μ)) (Measure.pi fun _ : U => μ) := by
  let e : A ⊕ ↥(U \ A) ≃ U := (Equiv.Finset.union A (U \ A) (show Disjoint A (U \ A) from Finset.disjoint_left.mpr fun _ ha h => (Finset.mem_sdiff.mp h).2 ha)).trans
    (Set.equivOfEq (congrArg (fun s : Finset ι => (s : Set ι)) (Finset.union_sdiff_of_subset hA)))
  convert (measurePreserving_comp_equiv μ e.symm).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ ↥(U \ A) => μ)) using 1
  funext p z; change joinOnSubset U A p z = Sum.elim p.1 p.2 (e.symm z)
  unfold joinOnSubset; by_cases hz : (z : ι) ∈ A
  · { rw [dif_pos hz, (show e.symm z = Sum.inl ⟨z, hz⟩ from (Equiv.symm_apply_eq _).mpr rfl)]; rfl }; · { rw [dif_neg hz, (show e.symm z = Sum.inr ⟨z, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩ from (Equiv.symm_apply_eq _).mpr rfl)]; rfl }
theorem lintegral_joint {X₁ X₂ Wd Bd Ud : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Wd] [MeasurableSpace Bd] [MeasurableSpace Ud] {m₁ : Measure X₁} {m₂ : Measure X₂} {mW : Measure Wd} {mB : Measure Bd} {mU : Measure Ud} [SFinite m₁] [SFinite m₂] [SFinite mW] [SFinite mB] [SFinite mU] {fm : X₂ × Wd → Wd} {um : X₁ × Bd → Ud} (hf : MeasurePreserving fm (m₂.prod mW) mW) (hu : MeasurePreserving um (m₁.prod mB) mU) {G : Wd → Ud → ENNReal} (hG : Measurable fun p : Wd × Ud => G p.1 p.2) : ∫⁻ r : X₁ × X₂, ∫⁻ W, ∫⁻ ν, G (fm (r.2, W)) (um (r.1, ν)) ∂mB ∂mW ∂(m₁.prod m₂) = ∫⁻ W, ∫⁻ u, G W u ∂mU ∂mW := by
  -- Regroup the independent inputs as (link, field) and (shape, label).
  have tr := (hf.prod hu).comp ((measurePreserving_prodAssoc (m₂.prod mW) m₁ mB).comp ((Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc m₁ m₂ mW)).prod (MeasurePreserving.id mB))); obtain ⟨h, hm⟩ := tr.lintegral_comp hG, hG.comp tr.measurable; erw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hG.aemeasurable, lintegral_prod _ (hm.lintegral_prod_right' (ν := mB)).aemeasurable] at h; exact h
-- Fields
variable (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side))
theorem lintegral_pi_congr_finset {ι α : Type} [MeasurableSpace α] (μ : Measure α) {S S' : Finset ι} (h : S = S') (f : (S → α) → ENNReal) (f' : (S' → α) → ENNReal) (hf : ∀ ν ν', (∀ z hz hz', ν ⟨z, hz⟩ = ν' ⟨z, hz'⟩) → f ν = f' ν') : ∫⁻ ν, f ν ∂(Measure.pi fun _ : S => μ) = ∫⁻ ν, f' ν ∂(Measure.pi fun _ : S' => μ) := by subst h; exact lintegral_congr fun ν => hf ν ν fun _ _ _ => rfl
