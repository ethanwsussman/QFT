import YangMills.Flow.Towers.TheLowerWindowLiesInTheHullProof
import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof
open scoped Classical
namespace YangMills.Construction.HullTrees
open TorusLumps TorusFields StepSettings StepGas StepReturn BlockPlaces TorusBalls ClusterExpansionOfAStep WeightedResponses
section Sets
variable {n L : ℕ} [NeZero n] [NeZero L]
-- A path inside the component survives any change that keeps its sites
-- and leaves a core site in the component.
private theorem component_subset_attachedSites {r : ℕ} {G X : Finset (TorusSite (n * L))}
    {bad : Finset (TorusBond (n * L))} {Y : Finset (TorusSite (n * L))} {C : Finset (TorusSite n)}
    (hX : X ∈ chainComponents (10 * r) G) (hsub : X ⊆ clusterSites bad Y C)
    (hne : (X ∩ sitesInBlocks L C).Nonempty) : X ⊆ attachedSites L r bad Y C := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hcX, hcC⟩ := Finset.mem_inter.mp hc
  intro z hz
  have hp := ClusterSupports.chainConnected_within_component hX hcX (chainConnected_of_mem_chainComponents hX hcX hz)
  clear hz
  induction hp with
  | refl => exact sitesInBlocks_subset_attachedSites r bad Y C hcC
  | tail _ h ih => exact mem_attachedSites_of_supDist_le r bad Y C ih (hsub h.2.1) h.2.2

private theorem attachedSites_mono (r : ℕ) {bad bad' : Finset (TorusBond (n * L))} {Yt Yt' : Finset (TorusSite (n * L))}
    {C C' : Finset (TorusSite n)} (hb : bad' ⊆ bad) (hY : Yt' ⊆ Yt) (hC : C' ⊆ C) :
    attachedSites L r bad' Yt' C' ⊆ attachedSites L r bad Yt C := by
  have hsites : sitesInBlocks L C' ⊆ sitesInBlocks L C :=
    fun _ hc => mem_sitesInBlocks.mpr (hC (mem_sitesInBlocks.mp hc))
  have hA : clusterSites bad' Yt' C' ⊆ clusterSites bad Yt C :=
    Finset.union_subset_union (Finset.union_subset_union (Finset.image_subset_image hb) hY) hsites
  intro z hz; obtain ⟨X, hX, hzX, c, hc⟩ := (mem_attachedSites_iff r bad' Yt' C').mp hz
  obtain ⟨hcX, hcC⟩ := Finset.mem_inter.mp hc
  exact component_subset_attachedSites hX ((subset_of_mem_chainComponents hX).trans hA)
    ⟨c, Finset.mem_inter.mpr ⟨hcX, hsites hcC⟩⟩ hzX
omit [NeZero n] in
private theorem mem_hullClass_of_supDist_le {r : ℕ} {Y : Finset (TorusSite n)} {z a b : TorusSite n}
    (ha : a ∈ hullClass r Y z) (hb : b ∈ Y) (hd : supDist a b ≤ r) : b ∈ hullClass r Y z := by
  exact Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, hb, hd⟩⟩
private theorem hullClass_subset_component {r : ℕ} {bad : Finset (TorusBond (n * L))} {Yt : Finset
    (TorusSite (n * L))} {C : Finset (TorusSite n)} {θ : Finset (TorusSite (n * L))} (hθ : θ ∈ chainComponents
    (10 * r) (clusterSites bad Yt C)) {t : TorusSite (n * L)} (ht : t ∈ θ) : hullClass r Yt t ⊆ θ := by
  have hY : Yt ⊆ clusterSites bad Yt C := Finset.subset_union_right.trans Finset.subset_union_left
  intro u hu; obtain ⟨huY, hj⟩ := Finset.mem_filter.mp hu
  refine mem_of_chainConnected_of_mem_chainComponents hθ ht (hY huY) ?_
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hY h.1, hY h.2.1, h.2.2.trans (by omega)⟩) t u hj

-- A stored block and all the fine labels it reads are retained whenever
-- its whole coarse class lies in the window.
private theorem storedBlock_locality {r r' : ℕ} {bad : Finset (TorusBond (n * L))}
    {Yt lo : Finset (TorusSite (n * L))} {C Q : Finset (TorusSite n)} {z₀ c : TorusSite n}
    (hL : 2 ^ 16 ≤ L) (hside : L ≤ 6 * r) (hrr : r ≤ r' + 1) (hr' : 2 ^ 16 ≤ r')
    (hIH : ∀ t ∈ Yt, hullClass r Yt t ⊆ sitesInBlocks L Q → t ∈ lo)
    (hXQ : hullClass r' (coarseHull L r r' bad Yt C) z₀ ⊆ Q) (hc : c ∈ storedBlocks L r bad Yt C)
    (hcX : c ∈ hullClass r' (coarseHull L r r' bad Yt C) z₀) :
    c ∈ coreBlocks L r (attachedSites L r (bad.filter fun b => b.1 ∈ sitesInBlocks L Q) lo (C ∩ Q)) ∩ Q ∧
      ∀ t ∈ sitesInBlocks L {c}, t ∈ Yt → hullClass r Yt t ⊆ sitesInBlocks L Q := by
  have inside {X} (hX : X ∈ chainComponents (10 * r) (clusterSites bad Yt C))
      {w} (hwX : w ∈ X) (hw : w ∈ attachedSites L r bad Yt C)
      (hp : parentBlock L w ∈ hullClass r' (coarseHull L r r' bad Yt C) z₀) : X ⊆ sitesInBlocks L Q := by
    intro u hu
    obtain ⟨huA, huP⟩ := attached_chain_parents r bad Yt C hL hrr hr' w hw u
      (chainConnected_of_mem_chainComponents hX hwX hu)
    exact mem_sitesInBlocks.mpr (hXQ (Finset.mem_filter.mpr
      ⟨subset_thickening_self _ _ (parentBlock_mem_storedBlocks r bad Yt C huA),
        (Finset.mem_filter.mp hp).2.trans huP⟩))
  refine ⟨?_, @fun t ht htY => ?_⟩
  · obtain ⟨v, hv, w, hw, hd⟩ := (mem_storedBlocks_iff r bad Yt C).mp hc
    obtain ⟨X, hX, hwX, u, hu⟩ := (mem_attachedSites_iff r bad Yt C).mp hw
    have hp : parentBlock L w ∈ hullClass r' (coarseHull L r r' bad Yt C) z₀ := by
      refine mem_hullClass_of_supDist_le hcX
        (subset_thickening_self _ _ (parentBlock_mem_storedBlocks r bad Yt C hw)) ?_
      rw [← hv]; refine (supDist_parentBlock_le_div_add_one L v w).trans ?_
      have := (Nat.div_le_div_right (c := L) hd).trans (Nat.div_le_div_left hL (by norm_num)); omega
    have hQ := inside hX hwX hw hp
    have retain {t} (ht : t ∈ X) (htC : t ∈ sitesInBlocks L C) : t ∈ sitesInBlocks L (C ∩ Q) :=
      mem_sitesInBlocks.mpr (Finset.mem_inter.mpr ⟨mem_sitesInBlocks.mp htC, mem_sitesInBlocks.mp (hQ ht)⟩)
    obtain ⟨huX, huC⟩ := Finset.mem_inter.mp hu
    refine Finset.mem_inter.mpr ⟨mem_coreBlocks_iff_exists.mpr ⟨v, hv, w, ?_, hd⟩, hXQ hcX⟩
    refine component_subset_attachedSites hX ?_ ⟨u, Finset.mem_inter.mpr ⟨huX, retain huX huC⟩⟩ hwX
    intro t ht; have h := subset_of_mem_chainComponents hX ht
    simp only [clusterSites, Finset.mem_union, Finset.mem_image] at h ⊢; rcases h with (⟨b, hb, rfl⟩ | htY) | htC
    · exact Or.inl (Or.inl ⟨b, Finset.mem_filter.mpr ⟨hb, hQ ht⟩, rfl⟩)
    · exact Or.inl (Or.inr (hIH t htY ((hullClass_subset_component hX ht).trans hQ)))
    · exact Or.inr (retain ht htC)
  · have hb : parentBlock L t = c := Finset.mem_singleton.mp (mem_sitesInBlocks.mp ht)
    have htA := mem_attachedSites_of_parentBlock_mem r bad Yt C hside (u := t)
      (Finset.mem_union_left _ (Finset.mem_union_right _ htY)) (hb ▸ hc)
    obtain ⟨X, hX, htX, -⟩ := (mem_attachedSites_iff r bad Yt C).mp htA
    exact (hullClass_subset_component hX htX).trans (inside hX htX htA (hb ▸ hcX))
end Sets
section Draws
variable {ℓ : StepParameters} (T : StageTower ℓ) {s₁ : ℝ}
private theorem siteSize_succ (j n : ℕ) [NeZero n] (w : MarkedSample ℓ (j + 1) n) {y : TorusSite n}
    (hy : y ∈ hullSet T (j + 1) n w) :
    siteSize T s₁ (j + 1) n w y = open Classical in if y ∈ coreZone T j n w then
      s₁ + ∑ z ∈ sitesInBlocks ℓ.side {y}, siteSize T s₁ j (n * ℓ.side) w.1 z else s₁ := by
  rw [siteSize_step, if_pos hy, sum_blockOffset_eq_sum_sitesInBlocks y (siteSize T s₁ j (n * ℓ.side) w.1)]
private theorem localHullData_snd_succ (s₁ : ℝ) (j n : ℕ) [NeZero n] (w : MarkedSample ℓ (j + 1) n)
    (Q : Finset (TorusSite n)) (y : TorusSite n) :
    (localHullData T s₁ (j + 1) n w Q).2 y = if y ∈ localCoreZone T s₁ j n w Q then
      s₁ + ∑ z ∈ sitesInBlocks ℓ.side {y} ∩ (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)).1,
        (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)).2 z
    else if y ∈ (localHullData T s₁ (j + 1) n w Q).1 then s₁ else 0 := rfl
private theorem localCoreZone_subset_coreZone (j n : ℕ) [NeZero n] (w : MarkedSample ℓ (j + 1) n)
    (Q : Finset (TorusSite n)) (hlo : (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)).1 ⊆
    hullSet T j (n * ℓ.side) w.1) : localCoreZone T s₁ j n w Q ⊆ coreZone T j n w := by
  exact @fun y hy => Finset.mem_union_right _ (CellWindows.coreBlocks_mono _
    (attachedSites_mono _ (Finset.filter_subset _ _) hlo Finset.inter_subset_left) (Finset.mem_inter.mp hy).1)
private theorem localHullData_le (h₁ : 0 ≤ s₁) : ∀ (j n : ℕ) [NeZero n] (w : MarkedSample ℓ j n)
    (Q : Finset (TorusSite n)), (localHullData T s₁ j n w Q).1 ⊆ hullSet T j n w ∧
    ∀ z ∈ (localHullData T s₁ j n w Q).1, (localHullData T s₁ j n w Q).2 z ≤ siteSize T s₁ j n w z := by
  intro j
  induction j with
  | zero =>
    exact fun n _ w Q => ⟨Finset.inter_subset_left, fun z _ => MomentLaw.siteSize_nonneg T h₁ 0 n w z⟩
  | succ j ih =>
    intro n _ w Q; obtain ⟨hlo, hsz⟩ := ih (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)
    have hzone := localCoreZone_subset_coreZone T j n w Q hlo
    have hfst : (localHullData T s₁ (j + 1) n w Q).1 ⊆ hullSet T (j + 1) n w :=
      Finset.inter_subset_left.trans (CellWindows.thickening_subset _ hzone)
    refine ⟨hfst, fun z hz => ?_⟩; rw [localHullData_snd_succ, siteSize_succ T j n w (hfst hz)]
    by_cases hzz : z ∈ localCoreZone T s₁ j n w Q
    · rw [if_pos hzz, if_pos (hzone hzz)]
      exact add_le_add le_rfl ((Finset.sum_le_sum fun t ht => hsz t (Finset.mem_inter.mp ht).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          fun t _ _ => MomentLaw.siteSize_nonneg T h₁ j _ _ t))
    · rw [if_neg hzz, if_pos hz]; split
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => MomentLaw.siteSize_nonneg T h₁ j _ _ t)
      · exact le_rfl
private theorem localHullData_eq_on_hullClass (h₁ : 0 ≤ s₁) (hL : 2 ^ 16 ≤ ℓ.side) : ∀ (j : ℕ),
    (∀ i ≤ j, ℓ.side ≤ stageRange T i) → (∀ i < j, stageRange T i ≤ stageRange T (i + 1) + 1) →
    ∀ (n : ℕ) [NeZero n] (w : MarkedSample ℓ j n) (z : TorusSite n) (Q : Finset (TorusSite n)), z ∈ hullSet T j n w →
      hullClass (stageRange T j) (hullSet T j n w) z ⊆ Q →
      z ∈ (localHullData T s₁ j n w Q).1 ∧ (localHullData T s₁ j n w Q).2 z = siteSize T s₁ j n w z := by
  intro j
  induction j with
  | zero =>
    intro _ _ n _ w z Q hz hQ
    have hzX : z ∈ hullClass (stageRange T 0) (hullSet T 0 n w) z :=
      Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩
    refine ⟨Finset.mem_inter.mpr ⟨hz, hQ hzX⟩, ?_⟩
    have h0 : siteSize T s₁ 0 n w z = labelSize T s₁ 0 _ := dif_pos hz; rw [h0]; rfl
  | succ j ih =>
    intro hbig hnear n _ w z Q hz hQ
    have hside : ℓ.side ≤ 6 * stageRange T j := by
      have := hbig j (Nat.le_succ j); omega
    have hIH := ih (fun i hi => hbig i (hi.trans (Nat.le_succ _)))
      (fun i hi => hnear i (Nat.lt_succ_of_lt hi)) (n * ℓ.side) w.1
    obtain ⟨hlo, -⟩ := localHullData_le T h₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)
    have hzone := localCoreZone_subset_coreZone T j n w Q hlo
    have hzX : z ∈ hullClass (stageRange T (j + 1)) (hullSet T (j + 1) n w) z :=
      Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩
    have hloc (c) (hc : c ∈ coreZone T j n w) (hcX : c ∈ hullClass (stageRange T (j + 1)) (hullSet T (j + 1) n w) z) :=
      storedBlock_locality (n := n) (L := ℓ.side) (Q := Q) (z₀ := z)
        (bad := (show Finset (TorusBond (n * ℓ.side)) from w.2.2.2))
        (Yt := hullSet T j (n * ℓ.side) w.1) (C := hotCoreSites (T.stage j).toStepSetup w.2.2.1)
        (lo := (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)).1)
        hL hside (hnear j (Nat.lt_succ_self _)) (hL.trans (hbig _ le_rfl))
        (fun t ht h => (hIH t _ ht h).1) hQ hc hcX
    have hzmem : z ∈ (localHullData T s₁ (j + 1) n w Q).1 := by
      obtain ⟨c, hc, hd⟩ := (mem_thickening _ _ _).mp hz
      have hcX : c ∈ hullClass (stageRange T (j + 1)) (hullSet T (j + 1) n w) z :=
        mem_hullClass_of_supDist_le hzX (subset_thickening_self _ _ hc) (hd.trans (Nat.div_le_self _ _))
      exact Finset.mem_inter.mpr ⟨(mem_thickening _ _ _).mpr ⟨c, (hloc c hc hcX).1, hd⟩, hQ hzX⟩
    refine ⟨hzmem, ?_⟩; rw [localHullData_snd_succ, siteSize_succ T j n w hz]
    by_cases hzz : z ∈ localCoreZone T s₁ j n w Q
    · have hzs := hzone hzz; rw [if_pos hzz, if_pos hzs, ← Finset.sum_ite_mem]; congr 1
      refine Finset.sum_congr rfl fun t ht => ?_; by_cases hty : t ∈ hullSet T j (n * ℓ.side) w.1
      · obtain ⟨hm, he⟩ := hIH t _ hty ((hloc z hzs hzX).2 t ht hty); rw [if_pos hm, he]
      · rw [if_neg (fun ht => hty (hlo ht)), show siteSize T s₁ j _ _ t = 0 from dif_neg hty]
    · have hzs : z ∉ coreZone T j n w := fun h => hzz (hloc z h hzX).1; rw [if_neg hzz, if_pos hzmem, if_neg hzs]
end Draws
theorem localHullSubset : localHullSubsetStatement := by
  refine HullTrees.EventuallyInParameters.of_floor fun Tb hdrawn => ?_
  let L := (Tb.side : ℕ); have hL : 2 ^ 16 ≤ L := le_trans (by norm_num) hdrawn.L_ge
  refine ⟨(L : ℝ) ^ 100, fun y hy Kr _ hfits => ?_⟩
  have h₁ := (hfits.s₁_pos hdrawn.a_ge).le
  intro g β K m T u n _ hat w
  have hbig : ∀ i ≤ u, L ≤ stageRange T i := fun i hi =>
    TorusLumps.le_clusterRange_of_nat_pow_le (hy.trans (hat.chain.reads_flow.onFamily i (hi.trans hat.le)).le_coupling)
  have hnear : ∀ i < u, stageRange T i ≤ stageRange T (i + 1) + 1 := fun i hi =>
    (hat.chain.reads_flow.onFamily i (hi.le.trans hat.le)).isStep.2.2
  refine ⟨fun Q => localHullData_le T h₁ u n w Q, fun z hz => ?_⟩
  let d := hullRadius (stageRange T u) (hullSet T u n w) z
  have hsub : hullClass (stageRange T u) (hullSet T u n w) z ⊆ localHullBox T u z ((d : ℝ) + 1) := by
    intro v hv; have h1 : supDist v z ≤ d := (supDist_comm v z).trans_le (Finset.le_sup (f := supDist z) hv)
    have h2 : d ≤ ⌊2 * ((d : ℝ) + 1)⌋₊ := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact mem_box_iff.mpr (h1.trans (h2.trans (Nat.le_add_right _ _)))
  obtain ⟨hmem, he⟩ := localHullData_eq_on_hullClass T h₁ hL u hbig hnear n w z _ hz hsub
  unfold localWeight; rw [if_pos hmem, he]
end YangMills.Construction.HullTrees
