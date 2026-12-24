import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
namespace ColdInduction
def cost (a : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) : ℝ :=
  wilsonAction S (X 0) + a * ∑ i ∈ Finset.range j, ∑ b ∈ innerBonds S (i + 1), blockFit (X i) (X (i + 1)) b
theorem cost_succ (a : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) :
    cost a S (j+1) X = cost a S j X + a * ∑ b ∈ innerBonds S (j+1), blockFit (X j) (X (j+1)) b := by
  simp only [cost, Finset.sum_range_succ, mul_add, add_assoc]
theorem cost_congr (a : ℝ) (S : Finset F.Cell) (j : ℕ) (X Y : F.FieldChain)
    (h : ∀ i, i ≤ j → X i = Y i) : cost a S j X = cost a S j Y := by
  induction j with
  | zero => simp [cost, h 0 le_rfl]
  | succ j ih =>
    rw [cost_succ, cost_succ a S j Y, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h j (Nat.le_succ _), h _ le_rfl]

theorem cost_extend (a : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) (V : F.GaugeField (j+1)) :
    cost a S (j+1) (Function.update X (j+1) V) = cost a S j X + a * ∑ b ∈ innerBonds S (j+1), blockFit (X j) V b := by
  have h (i) (hi : i ≤ j) : Function.update X (j+1) V i = X i := Function.update_of_ne (by omega) _ _
  rw [cost_succ, cost_congr a S j _ X h, h _ le_rfl, Function.update_self]
end ColdInduction
open ColdInduction (cost cost_succ cost_extend)
namespace MinimalChain
theorem continuous_pathHolonomy {j : ℕ} (l : List PathStep) :
    ∀ x : F.Site j, Continuous fun X : F.GaugeField j => pathHolonomy X x l :=
  BlockAverages.pathHolonomy_continuous_of_links (id : F.GaugeField j → F.GaugeField j) (fun _ _ => continuous_apply_apply _ _) l
theorem continuous_contourAverage {j : ℕ} (c : F.Site (j + 1) × Fin 4) :
    Continuous fun X : F.GaugeField j => contourAverage X c := by
  unfold contourAverage; apply Continuous.fun_const_smul
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun σ _ =>
    continuous_subtype_val.comp (continuous_pathHolonomy _ _)
theorem continuous_blockFit {T : Type} [TopologicalSpace T] {j : ℕ} (f : T → F.GaugeField j)
    (g : T → F.GaugeField (j + 1)) (hf : Continuous f) (hg : Continuous g)
    (c : F.Site (j + 1) × Fin 4) : Continuous fun u => blockFit (f u) (g u) c := by
  unfold blockFit
  have h1 : Continuous fun u => contourAverage (f u) c := (continuous_contourAverage c).comp hf
  have h0 : Continuous fun u => g u c.1 c.2 := (continuous_apply_apply c.1 c.2).comp hg
  exact Continuous.sub h1.norm (Quaternion.continuous_re.comp (h1.mul (continuous_subtype_val.comp h0.inv)))
theorem continuous_wilsonAction (S : Finset F.Cell) : Continuous (wilsonAction S) := by
  refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
  exact Quaternion.continuous_re.comp (continuous_subtype_val.comp
    (continuous_pathHolonomy (F := F) (j := 0) [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] p.1))
theorem continuous_sum_blockFit {T : Type} [TopologicalSpace T] (S : Finset F.Cell) (j : ℕ) (f : T → F.GaugeField j)
    (g : T → F.GaugeField (j + 1)) (hf : Continuous f) (hg : Continuous g) : Continuous fun u => ∑ c ∈
    innerBonds S (j + 1), blockFit (f u) (g u) c := continuous_finsetSum _ fun c _ => continuous_blockFit f g hf hg c
instance nonemptyGaugeField (j : ℕ) : Nonempty (F.GaugeField j) := ⟨fun _ _ => 1⟩
theorem continuous_minimalAction (a : ℝ) (S : Finset F.Cell) :
    ∀ j : ℕ, Continuous (minimalAction (F := F) a S j) := fun j => by
  induction j with
  | zero => exact continuous_wilsonAction S
  | succ j ih =>
    have h : Continuous fun P : F.GaugeField (j+1) × F.GaugeField j => blockEnergy a S j P.2 P.1 :=
      (ih.comp continuous_snd).add (continuous_const.mul
        (continuous_sum_blockFit S j _ _ continuous_snd continuous_fst))
    change Continuous fun V => ⨅ W, blockEnergy a S j W V
    simpa only [iInf, Set.image_univ] using
      IsCompact.continuous_sInf (f := fun V W => blockEnergy a S j W V) isCompact_univ h
theorem exists_blockEnergy_eq_minimalAction (a : ℝ) (S : Finset F.Cell) (j : ℕ) (V : F.GaugeField (j + 1)) :
    ∃ W : F.GaugeField j, blockEnergy a S j W V = minimalAction a S (j + 1) V ∧
      ∀ W', blockEnergy a S j W V ≤ blockEnergy a S j W' V := by
  have h : Continuous fun W => blockEnergy a S j W V := (continuous_minimalAction a S j).add
    (continuous_const.mul (continuous_sum_blockFit S j _ _ continuous_id continuous_const))
  obtain ⟨W, -, he, hmin⟩ := isCompact_univ.exists_sInf_image_eq_and_le Set.univ_nonempty h.continuousOn
  rw [Set.image_univ] at he; exact ⟨W, he.symm, fun W' => hmin W' (Set.mem_univ _)⟩
theorem minimalAction_le_partialChainAction (a : ℝ) (S : Finset F.Cell)
    (X : F.FieldChain) : ∀ j, minimalAction a S j (X j) ≤ cost a S j X := fun j => by
  induction j with
  | zero => simp [cost, minimalAction]
  | succ j ih =>
    obtain ⟨W, hW, hmin⟩ := exists_blockEnergy_eq_minimalAction a S j (X (j + 1))
    rw [← hW, cost_succ]; exact (hmin (X j)).trans (add_le_add_left ih _)
theorem exists_chain_partialChainAction_eq (a : ℝ) (S : Finset F.Cell) :
    ∀ (j : ℕ) (V : F.GaugeField j), ∃ X : F.FieldChain,
      X j = V ∧ cost a S j X = minimalAction a S j V := fun j => by
  induction j with
  | zero =>
    intro V
    exact ⟨fun i => if h : i = 0 then h ▸ V else fun _ _ => 1, rfl, by simp [cost, minimalAction]⟩
  | succ j ih =>
    intro V; obtain ⟨W, hW, -⟩ := exists_blockEnergy_eq_minimalAction a S j V
    obtain ⟨X, hX, hT⟩ := ih W
    refine ⟨Function.update X (j + 1) V, Function.update_self .., ?_⟩; rwa [cost_extend, hX, hT]

theorem cost_eq_of_minimizing {a : ℝ} {S : Finset F.Cell} {j : ℕ} {V : F.GaugeField j} {X : F.FieldChain} (hx : X j =
    V) (hmin : ∀ Y : F.FieldChain, Y j = V → cost a S j X ≤ cost a S j Y) : cost a S j X = minimalAction a S j V := by
  obtain ⟨Y, hy, he⟩ := exists_chain_partialChainAction_eq a S j V
  refine le_antisymm ((hmin Y hy).trans he.le) ?_
  simpa only [← hx] using! minimalAction_le_partialChainAction a S X j

/-- Append a minimizing bond to a chain attaining the lower action. -/
theorem extend_minimizer (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (W : F.GaugeField F.depth)
    (hw : ∀ W', blockEnergy a S F.depth W V ≤ blockEnergy a S F.depth W' V) (Z : F.FieldChain) (hz : Z F.depth = W)
    (hlow : cost a S F.depth Z ≤ minimalAction a S F.depth W) : IsMinimalChain a S V (Function.update Z F.top V) := by
  refine ⟨Function.update_self .., fun Y hy => ?_⟩
  change cost a S (F.depth + 1) (Function.update Z (F.depth + 1) V) ≤ cost a S (F.depth + 1) Y
  rw [cost_extend, cost_succ, hz, show Y (F.depth + 1) = V from hy]
  refine le_trans ?_ ((hw (Y F.depth)).trans (add_le_add_left (minimalAction_le_partialChainAction a S Y F.depth) _))
  exact add_le_add_left hlow _
end MinimalChain
theorem minimalChainExistence : minimalChainExistenceStatement := fun F a S ha => by
  refine ⟨fun j X X' c => MinimalChain.blockFit_nonneg X X' c, MinimalChain.minimalAction_nonneg a ha S,
    MinimalChain.exists_blockEnergy_eq_minimalAction a S, fun V => ?_⟩
  obtain ⟨X, hX, hT⟩ := MinimalChain.exists_chain_partialChainAction_eq a S F.top V
  refine ⟨X, ⟨hX, fun X' hX' => ?_⟩, hT⟩; refine hT.le.trans ?_
  have := MinimalChain.minimalAction_le_partialChainAction a S X' F.top; rwa [hX'] at this
end YangMills.Construction.BlockAverages
end
