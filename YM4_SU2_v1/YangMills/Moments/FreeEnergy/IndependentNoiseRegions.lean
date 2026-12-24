import YangMills.Expansion.FreeEnergy.NoisesOfTheChain
open scoped unitInterval Classical
namespace YangMills.Construction.ChainNoise
open TorusFields TorusLumps WeightedResponses
section
open MeasureTheory
-- Independence
-- Paste two independent samples so that the first supplies one region
-- and the second supplies the other. The pasted sample has the same law.
private def SplitsUnder {X : Type} [MeasurableSpace X] (μ : Measure X) (R R' : X → X → Prop) : Prop :=
  ∃ m : X × X → X, MeasurePreserving m (μ.prod μ) μ ∧ ∀ p, R (m p) p.1 ∧ R' (m p) p.2

private theorem SplitsUnder.integral_mul {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {R R' : X → X → Prop} (h : SplitsUnder μ R R') {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hr : ∀ x y,
    R x y → f x = f y) (hr' : ∀ x y, R' x y → g x = g y) : ∫ x, f x * g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  obtain ⟨m, hm, hm'⟩ := h; rw [← integral_prod_mul]
  have he := integral_map (μ := μ.prod μ) hm.measurable.aemeasurable (hf.mul hg).aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.trans (integral_congr_ae (ae_of_all _ fun p =>
    congrArg₂ (· * ·) (hr _ _ (hm' p).1) (hr' _ _ (hm' p).2)))

private theorem SplitsUnder.prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {R R' : X → X → Prop} {S S' : Y → Y → Prop}
    (h₁ : SplitsUnder μ R R') (h₂ : SplitsUnder ν S S') :
    SplitsUnder (μ.prod ν) (fun p q => R p.1 q.1 ∧ S p.2 q.2) (fun p q => R' p.1 q.1 ∧ S' p.2 q.2) := by
  obtain ⟨m, hm, hr⟩ := h₁
  obtain ⟨n, hn, hs⟩ := h₂
  have flip : MeasurePreserving (fun p : Y × X × Y => (p.2.1, p.1, p.2.2)) (ν.prod (μ.prod ν)) (μ.prod (ν.prod ν)) :=
    (measurePreserving_prodAssoc μ ν ν).comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc ν μ ν)))
  have pair := (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ (ν.prod ν))).comp
    (((MeasurePreserving.id μ).prod flip).comp (measurePreserving_prodAssoc μ ν (μ.prod ν)))
  refine ⟨_, (hm.prod hn).comp pair, fun p => ?_⟩
  exact ⟨⟨(hr (p.1.1, p.2.1)).1, (hs (p.1.2, p.2.2)).1⟩, (hr (p.1.1, p.2.1)).2, (hs (p.1.2, p.2.2)).2⟩

private theorem splitsUnder_pi {J : Type} [Fintype J] {n : ℕ} {c c' : Finset (TorusSite n)}
    (h : Disjoint c c') (f : J → TorusSite n) : SplitsUnder (Measure.pi fun _ : J => (volume : Measure I))
      (fun x x' => ∀ j, f j ∈ c → x j = x' j) (fun x x' => ∀ j, f j ∈ c' → x j = x' j) := by
  let pick (j : J) : I × I → I := if f j ∈ c then Prod.fst else Prod.snd
  have hp (j) : MeasurePreserving (pick j) (volume.prod volume) volume := by
    unfold pick; split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have pair := MeasurePreserving.symm _ (volume_measurePreserving_arrowProdEquivProdArrow I I J)
  refine ⟨_, (measurePreserving_pi _ _ hp).comp pair, fun p => ?_⟩
  exact ⟨fun j hj => by change pick j (p.1 j, p.2 j) = _; simp [pick, hj],
    fun j hj => by change pick j (p.1 j, p.2 j) = _; simp [pick, Finset.disjoint_right.mp h hj]⟩
-- Noise
variable (ℓ : StepParameters)
theorem noiseAgreeAbove_refl : ∀ (s n : ℕ) [NeZero n] (c : Finset (TorusSite n)) (ξ : ChainNoise ℓ s n),
    NoiseAgreeAbove ℓ s n c ξ ξ
  | 0, _, _, _, _ => trivial
  | s + 1, n, _, _, ξ => ⟨noiseAgreeAbove_refl s (n * ℓ.side) _ ξ.1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem sitesInBlocks_mono {L n : ℕ} [NeZero L] [NeZero n] {c c' : Finset (TorusSite n)} (h : c ⊆ c') :
    sitesInBlocks L c ⊆ sitesInBlocks L c' := Finset.monotone_filter_right _ fun _ _ hx => h hx
theorem noiseAgreeAbove_anti : ∀ (s n : ℕ) [NeZero n] {c c' : Finset (TorusSite n)} (_ : c ⊆ c')
    (ξ ξ' : ChainNoise ℓ s n), NoiseAgreeAbove ℓ s n c' ξ ξ' → NoiseAgreeAbove ℓ s n c ξ ξ'
  | 0, _, _, _, _, _, _, _, _ => trivial
  | s + 1, n, _, _, _, h, _, _, e =>
    ⟨noiseAgreeAbove_anti s (n * ℓ.side) (sitesInBlocks_mono h) _ _ e.1, fun y hy => e.2.1 y (h hy),
      fun b h₁ => e.2.2.1 b (h h₁), fun b h₁ => e.2.2.2 b (h h₁)⟩
attribute [local instance] chainNoiseLaw_isProbability
private theorem chainNoiseLaw_splits : ∀ (s n : ℕ) [NeZero n] {c c' : Finset (TorusSite n)} (_ : Disjoint c c'),
    SplitsUnder (chainNoiseLaw ℓ s n) (NoiseAgreeAbove ℓ s n c) (NoiseAgreeAbove ℓ s n c')
  | 0, _, _, _, _, _ => ⟨Prod.fst, measurePreserving_fst, fun _ => ⟨trivial, trivial⟩⟩
  | s + 1, n, _, c, c', h => by
    have hd : Disjoint (sitesInBlocks ℓ.side c) (sitesInBlocks ℓ.side c') := Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    exact (chainNoiseLaw_splits s (n * ℓ.side) hd).prod
      ((splitsUnder_pi h id).prod ((splitsUnder_pi (J := TorusBond n) h Prod.fst).prod
        (splitsUnder_pi (J := TorusBond (n * ℓ.side)) h fun b => parentBlock ℓ.side b.1)))
theorem integral_prod_of_disjoint_noise_regions {ι : Type*} {n s : ℕ} [NeZero n] (A : Finset ι)
    (c : ι → Finset (TorusSite n)) (hc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (c i) (c j)) (f : ι → ChainNoise ℓ s n → ℝ)
    (hf : ∀ i ∈ A, Measurable (f i)) (hr : ∀ i ∈ A, ∀ ξ ξ', NoiseAgreeAbove ℓ s n (c i) ξ ξ' → f i ξ = f i ξ') :
    ∫ ξ, ∏ i ∈ A, f i ξ ∂(chainNoiseLaw ℓ s n) = ∏ i ∈ A, ∫ ξ, f i ξ ∂(chainNoiseLaw ℓ s n) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have ih' := ih (fun i hi j hj => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    have hdis : Disjoint (c a) (A.biUnion c) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i hi => hc a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (fun e => ha (e ▸ hi))
    have hprod := Finset.measurable_prod A fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hind := (chainNoiseLaw_splits ℓ s n hdis).integral_mul (hf a (Finset.mem_insert_self _ _)) hprod
      (hr a (Finset.mem_insert_self _ _)) fun x y e => Finset.prod_congr rfl fun i hi =>
      hr i (Finset.mem_insert_of_mem hi) x y (noiseAgreeAbove_anti ℓ s n (Finset.subset_biUnion_of_mem c hi) x y e)
    simp_rw [Finset.prod_insert ha]; rw [hind, ih']
end

variable {n : ℕ} [NeZero n] in
theorem thickening_sitesInBlocks_subset {L : ℕ} [NeZero L] (hL : 8 ≤ L) {S Q : Finset (TorusSite n)}
    (h : ∀ a ∈ S, ∀ c, _root_.YangMills.Construction.TorusFields.supDist c a ≤ 1 → c ∈ Q) : thickening 5 (sitesInBlocks L S) ⊆ sitesInBlocks L Q := by
  intro x hx; obtain ⟨x', hx', hd⟩ := (mem_thickening _ _ _).1 hx
  refine CongruentBoxes.mem_sitesInBlocks.2 (h _ (CongruentBoxes.mem_sitesInBlocks.1 hx') _ ?_)
  have h1 := TorusBalls.supDist_parentBlock_le_div_add_one L x x'
  have h2 : _root_.YangMills.Construction.TorusFields.supDist x x' / L = 0 := Nat.div_eq_of_lt (by omega); omega

theorem topField_depends {ℓ : StepParameters} (rule : NoiseRule ℓ) (T : StageTower ℓ) (hr : rule.IsAdmissible T)
    (hL : 8 ≤ ℓ.side) : ∀ (s n : ℕ) [NeZero n] (P Q : Finset (TorusSite n)) (W W' : TorusField (fineSide ℓ.side s n))
      (U U' : ChainNoise ℓ s n),
      thickening 5 P ⊆ Q → (∀ b : TorusBond (fineSide ℓ.side s n), b.1 ∈ sitesUnder ℓ.side s n Q →
        b.1 + unitStep (fineSide ℓ.side s n) b.2 ∈ sitesUnder ℓ.side s n Q → W b.1 b.2 = W' b.1 b.2) →
      NoiseAgreeAbove ℓ s n Q U U' → ∀ c : TorusBond n, c.1 ∈ P → c.1 + unitStep n c.2 ∈ P →
        topField ℓ s n (rule.chain T s n W U) c.1 c.2 =
          topField ℓ s n (rule.chain T s n W' U') c.1 c.2 := fun s => by
  induction s with
  | zero =>
    intro n _ P Q W W' U U' hPQ hW _ c h1 h2
    have sub : P ⊆ Q := (subset_thickening_self P 5).trans hPQ; exact hW c (sub h1) (sub h2)
  | succ s ih =>
    rintro n _ P Q W W' U U' hPQ hW ⟨hU0, hUb, hUc, -⟩ c h1 h2
    have hsub : P ⊆ Q := (subset_thickening_self P 5).trans hPQ
    have hnear : thickening 5 (sitesInBlocks ℓ.side (thickening 4 P)) ⊆ sitesInBlocks ℓ.side Q := by
      refine thickening_sitesInBlocks_subset hL fun a ha c hc => hPQ ?_
      obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).1 ha
      have := _root_.YangMills.Construction.TorusFields.supDist_triangle c a x
      exact (mem_thickening _ _ _).2 ⟨x, hx, by omega⟩
    have hlow := ih (n * ℓ.side) (sitesInBlocks ℓ.side (thickening 4 P)) (sitesInBlocks ℓ.side Q) W W' U.1 U'.1
      hnear hW hU0
    set W₁ := topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W U.1) with hW₁
    set W₁' := topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) W' U'.1) with hW₁'
    have hagree : ∀ y ∈ P, ∀ k ≤ 4, AgreeAbove ℓ.side (HullTrees.box y k) W₁ W₁' := fun y hy k hk b b1 b2 => by
      have into : ∀ v, v ∈ HullTrees.box y k → v ∈ thickening 4 P := fun v hv =>
        (mem_thickening _ _ _).2 ⟨y, hy, (HullTrees.mem_box_iff.1 hv).trans hk⟩
      exact hlow b (CongruentBoxes.mem_sitesInBlocks.2 (into _ b1)) (CongruentBoxes.mem_sitesInBlocks.2 (into _ b2))
    have hbase (y) (hy : y ∈ P) : rule.base s n W₁ y (U.2.1 y) = rule.base s n W₁' y (U'.2.1 y) := by
      rw [hUb y (hsub hy)]; exact hr.base_depends s n W₁ W₁' y _ (hagree y hy 3 (by norm_num))
    show rule.value s n W₁ (baseChoiceOfOffsets fun y => rule.base s n W₁ y (U.2.1 y)) (c.1, c.2) (U.2.2.1 (c.1, c.2)) =
      rule.value s n W₁' (baseChoiceOfOffsets fun y => rule.base s n W₁' y (U'.2.1 y)) (c.1, c.2) (U'.2.2.1 (c.1, c.2))
    rw [hUc (c.1, c.2) (hsub h1)]
    exact hr.value_depends s n W₁ W₁' _ _ (c.1, c.2) _ (hagree c.1 h1 4 le_rfl) (hbase _ h1) (hbase _ h2)
end YangMills.Construction.ChainNoise
