import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
import YangMills.Moments.FreeEnergy.ResponseParameterFilter
import YangMills.Response.Observables.WhatTheChainReadsIsBorel
open scoped Classical

open MeasureTheory Filter
namespace YangMills.Construction.HullTrees
open TorusFields TorusLumps WeightedResponses RenormalizationStepParameters

/-- The number of candidate child sites and the number of choices for a path step
are both of order at most the fourth power of the cluster range, hence sublinear. -/
private theorem range_cost (L : ℕ) {c : ℝ} (hc : 0 < c) : ∃ Y : ℝ, ∀ x : ℝ, Y ≤ x → (1 +
    (2 * (2 * (clusterRange x : ℝ)) + 1) ^ 4 * L ^ 4 ≤ c * x / 4) ∧ (83 * (clusterRange x : ℝ)) ^ 4 ≤ c * x / 8 := by
  obtain ⟨Y, hY⟩ := couplingFloorExists_holds c 1 (5 ^ 4 * (L : ℝ) ^ 4 + 83 ^ 4) hc; refine ⟨Y, fun x hx => ?_⟩
  obtain ⟨hr, h⟩ := hY x hx; have hr₁ : 1 ≤ (clusterRange x : ℝ) := by exact_mod_cast hr
  have hr₄ : 1 ≤ (clusterRange x : ℝ) ^ 4 := one_le_pow₀ hr₁
  have hL : 0 ≤ (clusterRange x : ℝ) ^ 4 * L ^ 4 := by positivity
  have hsmall : 2 * (2 * (clusterRange x : ℝ)) + 1 ≤ 5 * clusterRange x := by linarith
  constructor
  · refine le_trans (b := 1 + (5 * (clusterRange x : ℝ)) ^ 4 * L ^ 4) (by gcongr) ?_
    rw [mul_pow]; linarith only [h, hr₄, hL]
  · rw [mul_pow]; linarith only [h, hr₄, hL]

/-- Distinct non-unit parents supply disjoint, jointly separated sets of children. -/
private theorem many_children {L n r r' : ℕ} [NeZero L] [NeZero n] (hL : 800 ≤ L) (hr' : 1 ≤ r') (hrr : r' ≤ 2 * r)
    {S : Finset (TorusSite n)} (hS : Separated (40 * r) S)
    (C : Finset (TorusSite n)) (hCS : C ⊆ S) (X : Finset (TorusSite (n * L)))
    (hC : ∀ z ∈ C, ∃ U : Finset (TorusSite (n * L)), U.card = treeBranching L ∧ U ⊆ X ∧
      (∀ a ∈ U, parentBlock L a ∈ box z (2 * r)) ∧ Separated (40 * r') U) :
    ∃ U : Finset (TorusSite (n * L)), U ⊆ sitesInBlocks L (thickening (2 * r) S) ∧
      U ⊆ X ∧ Separated (40 * r') U ∧ 8 * C.card ≤ U.card := by
  choose! D hd using hC
  have hnear (z) (hz : z ∈ C) (a) (ha : a ∈ D z) : supDist (parentBlock L a) z ≤ 2 * r := by
    exact mem_box_iff.mp ((hd z hz).2.2.1 a ha)
  have hcross (z) (hz : z ∈ C) (w) (hw : w ∈ C) (hne : z ≠ w)
      (a) (ha : a ∈ D z) (b) (hb : b ∈ D w) : 40 * r' ≤ supDist a b := by
    have h1 := hS z (hCS hz) w (hCS hw) hne
    have h2 := TorusFields.supDist_via_pair z (parentBlock L a) (parentBlock L b) w
    have h4 := TorusBalls.supDist_parentBlock_le_div_add_one L a b
    have h5 := hnear z hz a ha; have h6 := hnear w hw b hb
    have h7 : 20 * r ≤ supDist a b / L := by omega
    refine le_trans ?_ ((Nat.le_div_iff_mul_le (by omega : 0 < L)).mp h7)
    exact le_trans (by omega) (Nat.mul_le_mul_left (20 * r) (show 4 ≤ L by omega))
  refine ⟨C.biUnion D, ?_, ?_, @fun a ha b hb hab => ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun z hz a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_thickening _ _ _).mpr ⟨z, hCS hz, hnear z hz a ha⟩⟩
  · exact Finset.biUnion_subset.mpr fun z hz => (hd z hz).2.1
  · obtain ⟨z,hz,haz⟩ := Finset.mem_biUnion.mp ha; obtain ⟨w,hw,hbw⟩ := Finset.mem_biUnion.mp hb
    by_cases h : z = w
    · subst w; exact (hd z hz).2.2.2 a haz b hbw hab
    exact hcross z hz w hw h a haz b hbw
  · have hdis : ∀ z ∈ C, ∀ w ∈ C, z ≠ w → Disjoint (D z) (D w) := by
      refine @fun z hz w hw hne => Finset.disjoint_left.mpr fun a ha hb => ?_
      have := hcross z hz w hw hne a ha a hb; rw [supDist_self] at this; omega
    rw [Finset.card_biUnion hdis, Finset.sum_const_nat (fun z hz => (hd z hz).1), mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold treeBranching; omega)

private theorem event_bound {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset I) (E : I → Set Ω) (W : Set Ω) (h : ∀ w ∈ W, ∃ i ∈ s, w ∈ E i) {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp a) (he : ∀ i ∈ s, μ.real (E i) ≤ Real.exp (-b)) : μ.real W ≤ Real.exp (a - b) := by
  have hsub : W ⊆ ⋃ i ∈ s, E i := fun w hw => by
    obtain ⟨i,hi,hw⟩ := h w hw; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hw⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum he).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private theorem descend {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {L n r r' : ℕ} [NeZero L] [NeZero n] (hL : 800 ≤ L) (hr' : 1 ≤ r') (hrr : r' ≤ 2 * r)
    (H : Ω → Finset (TorusSite n)) (X : Ω → Finset (TorusSite (n * L))) (P : Ω → TorusSite n → Prop)
    (hD : ∀ w, ∀ z ∈ H w, P w z ∨ ∃ U : Finset (TorusSite (n * L)),
      U.card = treeBranching L ∧ U ⊆ X w ∧ (∀ a ∈ U, parentBlock L a ∈ box z (2 * r)) ∧ Separated (40 * r') U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ 2 * b) (hcost : 1 + (2 * (2 * (r : ℝ)) + 1) ^ 4 * L ^ 4 ≤ a / 4)
    (hP : ∀ A : Finset (TorusSite n), Separated (30 * r) A →
      μ.real {w | ∀ z ∈ A, P w z} ≤ Real.exp (-(a * A.card)))
    (hX : ∀ U : Finset (TorusSite (n * L)), Separated (40 * r') U →
      μ.real {w | U ⊆ X w} ≤ Real.exp (-(b * U.card / 4)))
    (S : Finset (TorusSite n)) (hS : Separated (40 * r) S) :
    μ.real {w | S ⊆ H w} ≤ Real.exp (-(a * S.card / 4)) := by
  let B := sitesInBlocks L (thickening (2 * r) S)
  let F := (S.powerset ×ˢ B.powerset).filter fun p =>
    Separated (40 * r') p.2 ∧ (S.card ≤ 2 * p.1.card ∨ 4 * S.card ≤ p.2.card)
  let E := fun p : Finset (TorusSite n) × Finset (TorusSite (n * L)) => {w | (∀ z ∈ p.1, P w z) ∧ p.2 ⊆ X w}
  have hcov : ∀ w ∈ {w | S ⊆ H w}, ∃ p ∈ F, w ∈ E p := fun w hw => by
    let A := S.filter (P w); have hA : A ⊆ S := Finset.filter_subset _ _
    obtain ⟨U,hU,hXU,hsep,hcard⟩ := many_children hL hr' hrr hS (S \ A)
      Finset.sdiff_subset (X w) fun z hz => by
        obtain ⟨hz,hnot⟩ := Finset.mem_sdiff.mp hz
        exact (hD w z (hw hz)).resolve_left fun h => hnot (Finset.mem_filter.mpr ⟨hz,h⟩)
    refine ⟨(A,U), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hA, Finset.mem_powerset.mpr hU⟩, hsep, ?_⟩,
      fun z hz => (Finset.mem_filter.mp hz).2, hXU⟩
    rw [Finset.card_sdiff_of_subset hA] at hcard; dsimp; omega
  have hcount : (F.card : ℝ) ≤ Real.exp (a * S.card / 4) := by
    have hB : B.card ≤ S.card * (2 * (2 * r) + 1) ^ 4 * L ^ 4 := by
      unfold B; rw [BlockPlaces.card_sitesInBlocks_eq]
      exact Nat.mul_le_mul_right _ (TorusBalls.card_thickening_finset_le _ _)
    have hc : F.card ≤ 2 ^ (S.card + B.card) := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, pow_add]
    calc
      _ ≤ (2 : ℝ) ^ (S.card + B.card) := by exact_mod_cast hc
      _ ≤ Real.exp 1 ^ (S.card + B.card) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ Real.exp (a * S.card / 4) := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have hB' : (B.card : ℝ) ≤ S.card * (2 * (2 * (r : ℝ)) + 1) ^ 4 * L ^ 4 := by exact_mod_cast hB
        push_cast; linarith [mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  refine (event_bound μ F E _ hcov hcount (b := a * S.card / 2) ?_).trans_eq (by congr 1; ring)
  rintro ⟨A,U⟩ hp; obtain ⟨hm, hsep, hcases⟩ := Finset.mem_filter.mp hp
  have hA := Finset.mem_powerset.mp (Finset.mem_product.mp hm).1
  rcases hcases with h | h
  · have hsepA : Separated (30 * r) A := fun z hz w hw hne =>
      le_trans (by omega : 30 * r ≤ 40 * r) (hS z (hA hz) w (hA hw) hne)
    refine (measureReal_mono (μ := μ) (s₁ := E (A,U)) (s₂ := {w | ∀ z ∈ A, P w z}) (fun _ hw => hw.1) (measure_ne_top _ _)).trans
      ((hP A hsepA).trans (Real.exp_le_exp.mpr ?_))
    have h' : (S.card : ℝ) ≤ 2 * A.card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h' ha]
  · refine (measureReal_mono (μ := μ) (s₁ := E (A,U)) (s₂ := {w | U ⊆ X w}) (fun _ hw => hw.2) (measure_ne_top _ _)).trans
      ((hX U hsep).trans (Real.exp_le_exp.mpr ?_))
    have h' : 4 * (S.card : ℝ) ≤ U.card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ b by linarith),
      mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]

section LongWalks
variable {n : ℕ} [NeZero n]
private def StepWithin (r : ℕ) (A : TorusSite n → Prop) (u v : TorusSite n) : Prop := A u ∧ A v ∧ supDist u v ≤ r
private def FarPart (r : ℕ) (A : TorusSite n → Prop) (a x : TorusSite n) : Prop := A x ∧ 40 * r ≤ supDist x a
private theorem walk_far_or_last_exit (r : ℕ) (A : TorusSite n → Prop) (a w : TorusSite n)
    (hw : 40 * r ≤ supDist w a) {p : TorusSite n} (h : Relation.ReflTransGen (StepWithin r A) p w) :
    (40 * r ≤ supDist p a ∧ Relation.ReflTransGen (StepWithin r (FarPart r A a)) p w) ∨
      ∃ b, FarPart r A a b ∧ supDist b a < 41 * r ∧ Relation.ReflTransGen (StepWithin r (FarPart r A a)) b w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨hw, Relation.ReflTransGen.refl⟩
  | @head p q hpq _ ih =>
    obtain ⟨hAp, hAq, hd⟩ := hpq
    rcases ih with ⟨hq, hc⟩ | hb
    · by_cases hp : 40 * r ≤ supDist p a
      · exact Or.inl ⟨hp, Relation.ReflTransGen.head ⟨⟨hAp, hp⟩, ⟨hAq, hq⟩, hd⟩ hc⟩
      · refine Or.inr ⟨q, ⟨hAq, hq⟩, ?_, hc⟩
        have h1 := supDist_triangle q p a; rw [supDist_comm q p] at h1; omega
    · exact Or.inr hb

-- Count choices only for the next exit. The region allowed for the remaining
-- walk avoids every previously charged ball.
private def longWalk {Ω : Type} (r k : ℕ) (H : Ω → Finset (TorusSite n)) (A : Ω → TorusSite n → Prop)
    (S : Finset (TorusSite n)) (z : TorusSite n) : Set Ω :=
  {w | S ⊆ H w ∧ ∃ v, Relation.ReflTransGen (StepWithin r (A w)) z v ∧ 41 * r * k ≤ supDist z v}
private theorem longWalk_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → Finset (TorusSite n)) {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (hcost : (83 * (r : ℝ)) ^ 4 ≤ a / 8)
    (hsep : ∀ S : Finset (TorusSite n), Separated (40 * r) S → μ.real {w | S ⊆ H w} ≤ Real.exp (-(a * S.card / 4)))
    (k : ℕ) (A : Ω → TorusSite n → Prop) (S : Finset (TorusSite n)) (z : TorusSite n)
    (hS : Separated (40 * r) (insert z S)) (hA : ∀ w u, A w u → u ∈ H w ∧ ∀ x ∈ S, 40 * r ≤ supDist u x) :
    μ.real (longWalk r k H A (insert z S) z) ≤ Real.exp (-(a * (insert z S).card / 4 + a * k / 8)) := by
  induction k generalizing A S z with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hsep _ hS); exact fun _ hw => hw.1
  | succ k ih =>
    let T := insert z S
    let B := Finset.univ.filter fun u => supDist u z < 41 * r ∧ ∀ x ∈ T, 40 * r ≤ supDist u x
    let A' := fun w => FarPart r (A w) z; let E := fun u => longWalk r k H A' (insert u T) u
    have hA' (w u) (h : A' w u) : u ∈ H w ∧ ∀ x ∈ T, 40 * r ≤ supDist u x :=
      ⟨(hA w u h.1).1, (Finset.forall_mem_insert z S _).mpr ⟨h.2, (hA w u h.1).2⟩⟩
    have hc : (B.card : ℝ) ≤ Real.exp (a / 8) := by
      have h : B.card ≤ (83 * r) ^ 4 := by
        refine (Finset.card_le_card ?_).trans ((TorusFields.card_supDist_ball_le z (41 * r)).trans
          (Nat.pow_le_pow_left (by omega) 4))
        exact fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1.le⟩
      exact (show (B.card : ℝ) ≤ (83 * (r : ℝ)) ^ 4 by exact_mod_cast h).trans
        (by linarith [Real.add_one_le_exp (a / 8)])
    have cover : ∀ w ∈ longWalk r (k+1) H A T z, ∃ u ∈ B, w ∈ E u := by
      rintro w ⟨hw, v, path, hdist⟩; rw [Nat.mul_succ] at hdist
      have hv : 40 * r ≤ supDist v z := by rw [supDist_comm]; omega
      rcases walk_far_or_last_exit r (A w) z v hv path with ⟨h, -⟩ | ⟨u, hu, hd, hp⟩
      · rw [supDist_self] at h; omega
      obtain ⟨huH, hfar⟩ := hA' w u hu
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hfar⟩, Finset.insert_subset huH hw, v, hp, ?_⟩
      have := supDist_triangle z u v; rw [supDist_comm z u] at this; omega
    refine (event_bound μ B E _ cover hc (b := a * (T.card + 1) / 4 + a * k / 8) ?_).trans_eq ?_
    · intro u hu; have hf := (Finset.mem_filter.mp hu).2.2
      have hn : u ∉ T := fun h => by
        have := hf u h; rw [supDist_self] at this; omega
      have hs : Separated (40*r) (insert u T) := by
        change (↑(insert u T) : Set (TorusSite n)).Pairwise (fun x y => 40 * r ≤ supDist x y)
        rw [Finset.coe_insert]
        exact Set.pairwise_insert.mpr ⟨hS, fun x hx _ => ⟨hf x hx, by rw [supDist_comm]; exact hf x hx⟩⟩
      simpa only [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] using ih A' T u hs hA'
    · push_cast; congr 1; ring
end LongWalks

private theorem radius_bound {n r : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : Ω → Finset (TorusSite n)) (hr : 1 ≤ r) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ a / 10 ^ 4) (hcost : (83 * (r : ℝ)) ^ 4 ≤ a / 8)
    (hsep : ∀ S : Finset (TorusSite n), Separated (40 * r) S → μ.real {w | S ⊆ H w} ≤ Real.exp (-(a * S.card / 4)))
    (z : TorusSite n) (D : ℕ) :
    μ.real {w | z ∈ H w ∧ D ≤ hullRadius r (H w) z} ≤ Real.exp (-(b * (1 + (D : ℝ) / r))) := by
  let k := D / (41 * r)
  have walk := longWalk_bound μ H hr hcost hsep k (fun w => (· ∈ H w)) ∅ z
    (by simp [Separated]) (fun _ _ h => ⟨h, by simp⟩)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (walk.trans (Real.exp_le_exp.mpr ?_))
  · rintro w ⟨hz, hrad⟩
    have hz' : z ∈ hullClass r (H w) z := Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩
    obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup (hullClass r (H w) z) ⟨z, hz'⟩ (supDist z)
    exact ⟨Finset.singleton_subset_iff.mpr hz, v, (Finset.mem_filter.mp hv).2,
      (Nat.mul_div_le D (41 * r)).trans (hrad.trans_eq he)⟩
  · rw [Finset.insert_empty, Finset.card_singleton, Nat.cast_one]
    have hd : (D : ℝ) < 41 * (r : ℝ) * (k + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ D (by positivity : 0 < 41 * r)
    have hd' : (D : ℝ) / r ≤ 41 * (k + 1) := (div_le_iff₀ (by positivity : (0 : ℝ) < r)).mpr (by linarith)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + (D : ℝ) / r by positivity),
      mul_le_mul_of_nonneg_left hd' ha.le, mul_nonneg ha.le hk0]

/-- At each step either at least half of the separated occupied sites are units
or their children give at least four times as many separated occupied sites at
the preceding level. The choice of the sets costs less than the gain in either case. -/
theorem hullClassRadiusTail (hD : UnitOrSeparatedChildren) (hP : separatedUnitsBoundStatement)
    (hDraw : ResponseInTheExpansion.chainMeasurabilityStatement) : hullClassRadiusTailStatement := by
  change EventuallyInParameters _ at hD hP ⊢; refine (hD.inter hP).mono_above fun Tb hTb => ?_
  have hc := separatedUnitRate_pos hTb; obtain ⟨Y,hY⟩ := range_cost Tb.side hc
  refine ⟨max Y (2 * Tb.B), ?_⟩
  rintro y hy Kr hfit _ _ ⟨hchild, hunit⟩ g β K m T u n _ hAt; obtain ⟨hyY, hyB⟩ := max_le_iff.mp hy
  have hL : 800 ≤ (Tb.stepParameters y).side := le_trans (by norm_num) hTb.L_ge
  have h := hAt.chain; have hμ := hDraw.2.2 _ hfit hTb.L_gt T h.cutoff_bottom h.marks β
  have hx (i) (hi : i ≤ K) : y ≤ stageCoupling T i := (h.reads_flow.onFamily i hi).le_coupling
  have hp (i) (hi : i ≤ K) : 0 < stageCoupling T i := zero_lt_one.trans_le (le_trans hfit.y₁_ge (hx i hi))
  have hr (i) (hi : i ≤ K) : 1 ≤ stageRange T i := clusterRange_pos_of_pos (hp i hi)
  have hocc (v : ℕ) : ∀ (s : ℕ) [NeZero s], HullChainAtLevel Tb y g β K m T v s →
      ∀ S : Finset (TorusSite s), Separated (40 * stageRange T v) S →
        (markedSampleLaw T β v s).real {w | S ⊆ hullSet T v s w} ≤
          Real.exp (-(separatedUnitRate Tb * stageCoupling T v * S.card / 4)) := by
    induction v with
    | zero =>
      intro s _ hs S hS; have := (hμ 0 s).1
      have hh : Separated (30 * stageRange T 0) S := fun z hz w hw hne =>
        le_trans (by omega : 30 * stageRange T 0 ≤ 40 * stageRange T 0) (hS z hz w hw hne)
      have hsub : {w | S ⊆ hullSet T 0 s w} ⊆ {w | ∀ z ∈ S, IsUnit T 0 s w z} := by
        exact fun w hw z hz => (hchild g β K m T 0 s hs w z (hw hz)).resolve_right id
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((hunit g β K m T 0 s hs S hh).trans (Real.exp_le_exp.mpr ?_))
      linarith [show 0 ≤ separatedUnitRate Tb * stageCoupling T 0 * S.card by
        have := hp 0 hs.le; positivity]
    | succ v ih =>
      intro s _ hs S hS; have hv : v < K := hs.le
      have hadj : |stageCoupling T (v + 1) - stageCoupling T v| ≤ 2 * Tb.B :=
        (h.reads_flow.step_data v hv.le).2.2
      have hrr : stageRange T v ≤ 2 * stageRange T (v + 1) :=
        clusterRange_le_two_mul_of_le_two_mul (x := stageCoupling T v)
          (y := stageCoupling T (v+1)) (hp v hv.le).le (hp _ hs.le).le (by linarith [(abs_le.mp hadj).1, hx _ hs.le])
      have hab : separatedUnitRate Tb * stageCoupling T (v + 1) ≤ 2 * (separatedUnitRate Tb * stageCoupling T v) := by
        rw [mul_left_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hadj).2, hx _ hv.le]) hc.le
      have := (hμ (v + 1) s).1
      refine descend (markedSampleLaw T β (v + 1) s) hL (hr _ hv.le) hrr (hullSet T (v + 1) s)
        (fun w => hullSet T v _ w.1) (IsUnit T (v + 1) s) (hchild g β K m T (v + 1) s hs)
        (mul_pos hc (hp _ hs.le)).le hab (hY _ (hyY.trans (hx _ hs.le))).1 (hunit g β K m T (v + 1) s hs) ?_ S hS
      intro U hU; have := (hμ v (s * (Tb.stepParameters y).side)).1
      have hf := (hμ v s).2; refine le_trans ?_ (ih _ (HullChainAtLevel.down v s hs) U hU)
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_; rw [← hf.map_eq]
      exact Measure.le_map_apply (μ := markedSampleLaw T β (v+1) s) hf.measurable.aemeasurable
        {w | U ⊆ hullSet T v (s * (Tb.stepParameters y).side) w}
  have := (hμ u n).1
  have hd : hullDecayRate Tb * stageCoupling T u ≤ separatedUnitRate Tb * stageCoupling T u / 10 ^ 4 := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hp u hAt.le).le
  exact radius_bound _ _ (hr u hAt.le) (mul_pos hc (hp u hAt.le)) hd (hY _ (hyY.trans (hx u hAt.le))).2 (hocc u n hAt)
end YangMills.Construction.HullTrees
