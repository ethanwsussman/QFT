import Solution.Renormalization.Moments.OccupiedCells  import Solution.Renormalization.Moments.SampledCurl
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.Sampling  section  open Construction TorusFields TorusLumps WeightedResponses CellWindows MarkedSample Classical  section Attachment  variable {n : ℕ} [NeZero n] (L : ℕ) [NeZero L]
def windowSeeds (bad : Finset (TorusBond (n * L))) (Yw : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) (Rw : Finset (TorusSite (n * L))) : Finset (TorusSite (n * L)) := (bad.image Prod.fst ∪ Yw ∪ sitesInBlocks L C) ∩ Rw
open Classical in
def lowerAttached (r : ℕ) (X LC : Finset (TorusSite (n * L))) : Finset (TorusSite (n * L)) := ((chainComponents (10 * r) X).filter fun K => (K ∩ LC).Nonempty).biUnion id
open Classical in
def upperAttached (r : ℕ) (X LC Rw : Finset (TorusSite (n * L))) : Finset (TorusSite (n * L)) := ((chainComponents (10 * r) X).filter fun K => (K ∩ LC).Nonempty ∨ ∃ u ∈ K, ∃ v, v ∉ Rw ∧ supDist u v ≤ 10 * r).biUnion id
open Classical in
def windowZone (r : ℕ) (θ : Finset (TorusSite (n * L))) (C deep : Finset (TorusSite n)) : Finset (TorusSite n) := (C ∪ coreBlocks L r θ) ∩ deep
end Attachment  variable {S : SimpleModel} {p : StepParameters} (x : ℕ → ℝ)
def stageRange (j : ℕ) : ℕ := clusterRange (x j)
def ceilDiv (a L : ℕ) : ℕ := (a + L - 1) / L
def windowLength (k j : ℕ) : ℕ := 2 ^ 12 * stageRange x j * (k - j)
def windowDepth (p : StepParameters) (x : ℕ → ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => 4 * stageRange x 0
  | j+1 => max (4 * stageRange x (j+1)) (ceilDiv (windowDepth p x k j) p.side + 1) +
      ceilDiv (windowLength x k j) p.side + stageRange x (j+1)
def blockDepth (p : StepParameters) (x : ℕ → ℝ) (k j : ℕ) : ℕ := max (4 * stageRange x (j+1)) (ceilDiv (windowDepth p x k j) p.side + 1)
section Windows  variable (k : ℕ)
def upperZone (p : StepParameters) (x : ℕ → ℝ) (k s : ℕ) {n : ℕ} [NeZero n] (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * p.side))) (Yw : Finset (TorusSite (n * p.side))) (c : Finset (TorusSite n)) : Finset (TorusSite n) := windowZone p.side (stageRange x s) (upperAttached p.side (stageRange x s) (windowSeeds p.side bad Yw C (sitesInBlocks p.side (interiorAtDepth (blockDepth p x k s) c))) (sitesInBlocks p.side C) (sitesInBlocks p.side (interiorAtDepth (blockDepth p x k s) c))) C (interiorAtDepth (blockDepth p x k s) c)
def lowerZone (p : StepParameters) (x : ℕ → ℝ) (k s : ℕ) {n : ℕ} [NeZero n] (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * p.side))) (Yw : Finset (TorusSite (n * p.side))) (c : Finset (TorusSite n)) : Finset (TorusSite n) := windowZone p.side (stageRange x s) (lowerAttached p.side (stageRange x s) (windowSeeds p.side bad Yw C (sitesInBlocks p.side (interiorAtDepth (blockDepth p x k s) c))) (sitesInBlocks p.side C)) C (interiorAtDepth (blockDepth p x k s) c)
def upperHull : (s n : ℕ) → [NeZero n] → MarkedSample S p s n → Finset (TorusSite n) → Finset (TorusSite n)
  | 0, n, _, W, c => markedHull x 0 n W ∩ interiorAtDepth (windowDepth p x k 0) c
  | s + 1, n, _, u, c => interiorAtDepth (windowDepth p x k (s + 1)) c ∩ thickening (stageRange x (s + 1) / 2) (upperZone p x k s (minimalHull p (stageRange x (s+1)) (top (s+1) n u)) u.2 (upperHull s (n * p.side) u.1.1 (sitesInBlocks p.side c)) c)
def lowerHull : (s n : ℕ) → [NeZero n] → MarkedSample S p s n → Finset (TorusSite n) → Finset (TorusSite n)
  | 0, n, _, W, c => markedHull x 0 n W ∩ interiorAtDepth (windowDepth p x k 0) c
  | s + 1, n, _, u, c => thickening (stageRange x (s + 1) / 2) (lowerZone p x k s (minimalHull p (stageRange x (s+1)) (top (s+1) n u)) u.2 (lowerHull s (n * p.side) u.1.1 (sitesInBlocks p.side c)) c)
open Classical in
def lowerScore (r : ℕ → ℝ) : (s n : ℕ) → [NeZero n] → MarkedSample S p s n → Finset (TorusSite n) → TorusSite n → ℝ
  | 0, _, _, _, _, _ => 0
  | s + 1, n, _, u, c, y =>
      if y ∈ lowerHull x k (s + 1) n u c then r s + (if y ∈ lowerZone p x k s (minimalHull p (stageRange x (s+1)) (top (s+1) n u)) u.2 (lowerHull x k s (n * p.side) u.1.1 (sitesInBlocks p.side c)) c then ∑ z ∈ sitesInBlocks p.side {y}, lowerScore r s (n * p.side) u.1.1 (sitesInBlocks p.side c) z else 0)
      else 0
def lowerScoreSum (r : ℕ → ℝ) (s n : ℕ) [NeZero n] (u : MarkedSample S p s n) (c : Finset (TorusSite n)) : ℝ := ∑ y ∈ lowerHull x k s n u c, lowerScore x k r s n u c y
end Windows
def CellEvent (k n : ℕ) [NeZero n] (u : MarkedSample S p k n) (c : Finset (TorusSite n)) : Prop := (upperHull x k k n u c ∩ interiorAtDepth (8 * stageRange x k) c).Nonempty
end  /-! AFalseSiteHoldsALongClassProof. A site in the upper window but outside the actual hull is witnessed by a long, unattached component. -/  section  open Construction TorusFields TorusLumps TorusBalls CellWindows MarkedSample  variable {S : SimpleModel} {p : StepParameters}  section Supports  variable {n : ℕ} [NeZero n]
def IsLongWithin (L : ℕ) [NeZero L] (r g : ℕ) (θ : ClusterSupport L n) (Rw : Finset (TorusSite (n * L))) : Prop := open Classical in
  ∃ K : Finset (TorusSite (n * L)), K ⊆ clusterSupportSites L θ ∩ Rw ∧ K.Nonempty ∧ (∀ y ∈ K, ∀ z ∈ K, ChainConnected (10 * r) K y z) ∧ g ≤ 2 * siteDiameter K
open Classical in
def freeSupports (L r : ℕ) [NeZero L] (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n*L))) (Y : Finset (TorusSite (n*L))) : Finset (ClusterSupport L n) := ((clusterComponents L r bad Y C).filter fun X => ¬ (X ∩ sitesInBlocks L C).Nonempty).image (supportOfComponent L bad Y)
end Supports
def freeSupportsAt (x : ℕ → ℝ) (s n : ℕ) [NeZero n] (v : MarkedSample S p (s+1) n) : Finset (ClusterSupport p.side n) := freeSupports p.side (stageRange x s) (minimalHull p (stageRange x (s+1)) (top (s+1) n v)) v.2 (markedHull x s (n * p.side) v.1.1)
def HasLongSupport (x : ℕ → ℝ) (k j : ℕ) : (s n : ℕ) → [NeZero n] → MarkedSample S p s n → Finset (TorusSite n) → Prop
  | 0, _, _, _, _ => False
  | s + 1, n, _, u, c => (s = j ∧ ∃ θ ∈ freeSupportsAt x s n u, IsLongWithin p.side (stageRange x s) (windowLength x k s) θ (sitesInBlocks p.side (interiorAtDepth (blockDepth p x k s) c))) ∨ HasLongSupport x k j s (n * p.side) u.1.1 (sitesInBlocks p.side c)
section Helpers  variable {n : ℕ} [NeZero n] {r : ℕ}
omit [NeZero n] in
open Classical in
private theorem chainConnected_filter {Y : Finset (TorusSite n)} {a z : TorusSite n} (h : ChainConnected r Y a z) : ChainConnected r (Y.filter (ChainConnected r Y a)) a z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih => exact ih.tail ⟨Finset.mem_filter.mpr ⟨hbc.1, hab⟩, Finset.mem_filter.mpr ⟨hbc.2.1, hab.tail hbc⟩, hbc.2.2⟩
open Classical in
private theorem chainConnected_within_component {X K : Finset (TorusSite n)} (hK : K ∈ chainComponents r X) {y z : TorusSite n} (hy : y ∈ K) (hz : z ∈ K) : ChainConnected r K y z := by have h := chainConnected_filter (chainConnected_of_mem_chainComponents hK hy hz); rwa [← eq_filter_of_mem_chainComponents hK hy] at h
omit [NeZero n] in
private theorem chainConnected_mono {A B : Finset (TorusSite n)} (hAB : A ⊆ B) {a b : TorusSite n} (h : ChainConnected r A a b) : ChainConnected r B a b := Relation.ReflTransGen.mono (fun _ _ hs => ⟨hAB hs.1,hAB hs.2.1,hs.2.2⟩) a b h
omit [NeZero n] in
private theorem supDist_le_siteDiameter {S : Finset (TorusSite n)} {y z : TorusSite n} (hy : y ∈ S) (hz : z ∈ S) : supDist y z ≤ siteDiameter S := le_trans (Finset.le_sup (f := fun z => supDist y z) hz) (Finset.le_sup (f := fun y => S.sup fun z => supDist y z) hy)
private theorem le_mul_ceilDiv (a L : ℕ) (hL : 0 < L) : a ≤ L * ceilDiv a L := by obtain ⟨h1, h2⟩ := Nat.div_add_mod (a + L - 1) L, Nat.mod_lt (a + L - 1) hL; unfold ceilDiv; omega
private theorem mul_sub_le_supDist_of_deep (L : ℕ) [NeZero L] {ρ D : ℕ} (hρ : 0 < ρ) {c : Finset (TorusSite n)} {z : TorusSite n} (hdeep : ∀ w, w ∉ c → D ≤ supDist z w) {x w : TorusSite (n * L)} (hx : parentBlock L x = z) (hw : w ∉ sitesInBlocks L (interiorAtDepth ρ c)) : L * (D - ρ) ≤ supDist x w := by
  classical
  have hb : parentBlock L w ∉ interiorAtDepth ρ c := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); have hex : ∃ w', w' ∉ c ∧ supDist (parentBlock L w) w' < ρ := by
    open Classical in refine if hc : parentBlock L w ∈ c then ?_ else ⟨_, hc, by rw [supDist_self]; exact hρ⟩
    · by_contra hno; refine hb (Finset.mem_filter.mpr ⟨hc, fun w' hw' => ?_⟩); by_contra hlt; exact hno ⟨w', hw', not_le.mp hlt⟩
  obtain ⟨w', hw', hd⟩ := hex; obtain ⟨h1, h2, h3⟩ := hdeep w' hw', supDist_triangle z (parentBlock L w) w', supDist_parentBlock_le_div_add_one L x w; rw [hx] at h3; obtain ⟨q, hq⟩ : ∃ q, q = supDist x w / L := ⟨_, rfl⟩; rw [← hq] at h3; have h4 : D - ρ ≤ q := (by omega); rw [hq] at h4; exact le_trans (Nat.mul_le_mul_left L h4) (Nat.mul_div_le _ _)
end Helpers  section Step  variable {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]
private theorem extraSite_descent_step {r g : ℕ} {bad : Finset (TorusBond (n * L))} {Yp Y Rw : Finset (TorusSite (n * L))} {C : Finset (TorusSite n)} {z : TorusSite n} (hz : z ∈ C ∪ coreBlocks L r (upperAttached L r (windowSeeds L bad Yp C Rw) (sitesInBlocks L C) Rw)) (hz' : z ∉ storedBlocks L r bad Y C) (hfar : ∀ x w : TorusSite (n * L), parentBlock L x = z → w ∉ Rw → g ≤ supDist x w) (hg : 28 * r ≤ g) : (∃ y ∈ Yp, y ∉ Y) ∨ ∃ X ∈ clusterComponents L r bad Y C, ¬ (X ∩ sitesInBlocks L C).Nonempty ∧ IsLongWithin L r g (supportOfComponent L bad Y X) Rw := by
  classical
  have hzC : z ∉ C := fun h => hz' (Finset.mem_union_left _ h); have hzcore : z ∉ coreBlocks L r (attachedSites L r bad Y C) := fun h => hz' (Finset.mem_union_right _ h); have hz1 := (Finset.mem_union.mp hz).resolve_left hzC; obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hz1).2; obtain ⟨hxb, hxw⟩ := Finset.mem_inter.mp hx; have hxz : parentBlock L x = z := (by simpa using ((Finset.mem_filter.mp hxb).2)); obtain ⟨t, ht, htx⟩ := (mem_thickening _ _ _).mp hxw; obtain ⟨κ, hκ, htκ⟩ := Finset.mem_biUnion.mp ht; obtain ⟨hκc, hκt⟩ := Finset.mem_filter.mp hκ; have htκ' : t ∈ κ := htκ; by_cases hextra : ∃ y ∈ κ, y ∈ Yp ∧ y ∉ Y
  · obtain ⟨y, _, hy, hy'⟩ := hextra; exact Or.inl ⟨y, hy, hy'⟩
  right; have hextra : ∀ y ∈ κ, y ∈ Yp → y ∈ Y := fun y hy hy' => by by_contra hno; exact hextra ⟨y, hy, hy', hno⟩
  have hκX : ∀ p ∈ κ, p ∈ (bad.image Prod.fst ∪ Yp ∪ sitesInBlocks L C) ∩ Rw := fun p hp => subset_of_mem_chainComponents hκc hp
  have hκS : κ ⊆ bad.image Prod.fst ∪ Y ∪ sitesInBlocks L C := @fun p hp => by
    rcases Finset.mem_union.mp ((Finset.mem_inter.mp (hκX p hp)).1) with h2 | h2
    · rcases Finset.mem_union.mp h2 with h3 | h3
      · { exact Finset.mem_union_left _ (Finset.mem_union_left _ h3) }; · { exact Finset.mem_union_left _ (Finset.mem_union_right _ (hextra p hp h3)) }
    · exact Finset.mem_union_right _ h2
  obtain ⟨X, hX, htX⟩ : ∃ X ∈ clusterComponents L r bad Y C, t ∈ X := exists_mem_chainComponents (hκS htκ'); have hX' : X ∈ chainComponents (10 * r) (bad.image Prod.fst ∪ Y ∪ sitesInBlocks L C) := hX
  have hκinX : κ ⊆ X := fun p hp => mem_of_chainConnected_of_mem_chainComponents hX' htX (hκS hp)
      (chainConnected_mono hκS (chainConnected_within_component hκc htκ' hp))
  have hfree : ¬ (X ∩ sitesInBlocks L C).Nonempty := (by intro hne; apply hzcore; have hatt : t ∈ attachedSites L r bad Y C := Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hne⟩, htX⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.mpr ⟨hxb, (mem_thickening _ _ _).mpr ⟨t, hatt, htx⟩⟩⟩⟩); refine ⟨X, hX, hfree, ?_⟩; have hnoLC : ¬ (κ ∩ sitesInBlocks L C).Nonempty := (by rintro ⟨p, hp⟩; obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp; exact hfree ⟨p, Finset.mem_inter.mpr ⟨hκinX hp1, hp2⟩⟩); obtain ⟨u', hu', w, hw, huw⟩ := hκt.resolve_left hnoLC; refine ⟨κ, ?_, ⟨t, htκ'⟩, fun y hy z' hz'' => chainConnected_within_component hκc hy hz'', ?_⟩
  · intro p hp; refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp (hκX p hp)).2⟩; have hpX := hκinX hp; rcases Finset.mem_union.mp (hκS hp) with h2 | h2
    · rcases Finset.mem_union.mp h2 with h3 | h3
      · { obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h3; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hpX⟩, rfl⟩) }; · { exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h3, hpX⟩) }
    · exact absurd ⟨p, Finset.mem_inter.mpr ⟨hpX, h2⟩⟩ hfree
  · obtain ⟨h1, h2, h3⟩ := hfar x w hxz hw, supDist_triangle x t w, supDist_triangle t u' w; have h4 := supDist_le_siteDiameter htκ' hu'; omega
end Step
theorem extraSite_descent (x : ℕ → ℝ) (k : ℕ) : ∀ (s : ℕ), s ≤ k → ∀ (n : ℕ) [NeZero n] (u : MarkedSample S p s n) (c : Finset (TorusSite n)) (v : TorusSite n), v ∈ upperHull x k s n u c → v ∉ markedHull x s n u → ∃ j < s, HasLongSupport x k j s n u c := fun s => by
  induction s with
  | zero => intro _ n _ u c v hv hv'; exact absurd (Finset.mem_inter.mp (show v ∈ markedHull x 0 n u ∩ interiorAtDepth (windowDepth p x k 0) c from hv)).1 hv'
  | succ s ih =>
    intro hs n _ u c v hv hv'; have hv2 : v ∈ interiorAtDepth (windowDepth p x k (s + 1)) c ∩ thickening (stageRange x (s + 1) / 2) (upperZone p x k s (minimalHull p (stageRange x (s+1)) (top (s+1) n u)) u.2 (upperHull x k s (n * p.side) u.1.1 (sitesInBlocks p.side c)) c) := hv; obtain ⟨hvdeep, hvw⟩ := Finset.mem_inter.mp hv2; obtain ⟨z, hzZ, hvz⟩ := (mem_thickening _ _ _).mp hvw; have hvd : ∀ w, w ∉ c → windowDepth p x k (s + 1) ≤ supDist v w := by classical exact (Finset.mem_filter.mp hvdeep).2
    have hz' : z ∉ storedBlocks p.side (stageRange x s) u.2 (markedHull x s (n * p.side) u.1.1)
        (minimalHull p (stageRange x (s+1)) (top (s+1) n u)) := by
      intro h; apply hv'; exact (show v ∈ thickening (stageRange x (s + 1) / 2) (storedBlocks p.side (stageRange x s) u.2 (markedHull x s (n * p.side) u.1.1) (minimalHull p (stageRange x (s+1)) (top (s+1) n u))) from (mem_thickening _ _ _).mpr ⟨z, h, hvz⟩)
    obtain ⟨hρ, hLpos⟩ := (show 0 < blockDepth p x k s from lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)), (show 0 < p.side from Nat.pos_of_ne_zero (NeZero.ne _)); have hzdeep : ∀ w, w ∉ c → blockDepth p x k s + ceilDiv (windowLength x k s) p.side ≤ supDist z w := fun w hw => by have hdepth : windowDepth p x k (s + 1) = blockDepth p x k s + ceilDiv (windowLength x k s) p.side + stageRange x (s + 1) := rfl; obtain ⟨h1, h2⟩ := hvd w hw, supDist_triangle v z w; omega
    have hfar : ∀ a w : TorusSite (n * p.side), parentBlock p.side a = z → w ∉ sitesInBlocks p.side (interiorAtDepth (blockDepth p x k s) c) → windowLength x k s ≤ supDist a w := fun a w hx hw => by have h1 := mul_sub_le_supDist_of_deep p.side hρ hzdeep hx hw; have h2 : blockDepth p x k s + ceilDiv (windowLength x k s) p.side - blockDepth p x k s = ceilDiv (windowLength x k s) p.side := (by omega); rw [h2] at h1; exact le_trans (le_mul_ceilDiv _ _ hLpos) h1
    have hg : 28 * stageRange x s ≤ windowLength x k s := (by have h1 : 1 ≤ k - s := (by omega); have h2 : 2 ^ 12 * stageRange x s * 1 ≤ 2 ^ 12 * stageRange x s * (k - s) := Nat.mul_le_mul_left _ h1; unfold windowLength; omega); rcases extraSite_descent_step (Finset.mem_inter.mp hzZ).1 hz' hfar hg with h | h
    · { obtain ⟨y, hy, hy'⟩ := h; obtain ⟨j, hj, hl⟩ := ih (by omega) (n * p.side) u.1.1 (sitesInBlocks p.side c) y hy hy'; exact ⟨j, by omega, Or.inr hl⟩ }; · { obtain ⟨X, hX, hfree, hlong⟩ := h; exact ⟨s, Nat.lt_succ_self s, Or.inl ⟨rfl, _, (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hfree⟩, rfl⟩), hlong⟩⟩ }
theorem cell_event_cases {x : ℕ → ℝ} {k n : ℕ} [NeZero n] (u : MarkedSample S p k n) (c : Finset (TorusSite n)) (h : CellEvent x k n u c) : (markedHull x k n u ∩ interiorAtDepth (8 * stageRange x k) c).Nonempty ∨ ∃ j < k, HasLongSupport x k j k n u c := by obtain ⟨v,hv⟩ := h; obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv; open Classical in exact if hY : v ∈ markedHull x k n u then .inl ⟨v,Finset.mem_inter.mpr ⟨hY,h₂⟩⟩ else .inr (extraSite_descent x k k le_rfl n u c v h₁ hY)
end  end YangMills.GaugeGroups.SimpleModel.RG.Sampling  end  namespace YangMills.GaugeGroups.SimpleModel.RG.Sampling  open Construction TorusFields TorusLumps BlockPlaces WeightedResponses MarkedSample Classical  variable {S : SimpleModel} {p : StepParameters} (x r : ℕ → ℝ)
noncomputable def score : (t n : ℕ) → [NeZero n] → MarkedSample S p t n → TorusSite n → ℝ
  | 0, _, _, _, _ => 0
  | t+1, n, _, u, y =>
      if y ∈ markedHull x (t+1) n u then r t + (if y ∈ storedBlocks p.side (stageRange x t) u.2 (markedHull x t _ u.1.1) (minimalHull p (stageRange x (t+1)) (top (t+1) n u)) then ∑ z ∈ sitesInBlocks p.side {y}, score t (n*p.side) u.1.1 z else 0)
      else 0
theorem coarse_score {R : StepSetup S} {n : ℕ} [NeZero n] (s : R.labels.Ω → ℝ) (a : ℝ) (C : Finset (TorusSite n)) (W : S.Links (n*R.params.side)) (Y : Finset (TorusSite (n*R.params.side))) (ω : Y → R.labels.Ω) (bad : Finset (TorusBond (n*R.params.side))) (b : StepCosts.BaseChoice R.params.side n) (y : TorusSite n) : let q := coarseStateOf R C W Y ω bad b
    siteScore (SiteCost.coarse a s) q.1 q.2 y = if y ∈ coarseHull R.params.side R.range R.nextRange bad Y C then a + (if y ∈ storedBlocks R.params.side R.range bad Y C then ∑ z ∈ sitesInBlocks R.params.side {y}, siteScore s Y ω z else 0)
      else 0 := by
  rw [← sum_blockOffset_eq_sum_sitesInBlocks y (siteScore s Y ω)]; dsimp only [siteScore, coarseStateOf]
  split
  · split
    · rw [SiteCost.coarse]; congr 1; refine Finset.sum_congr rfl fun o _ => ?_; dsimp only [blockConfigAt]
      split <;> rfl
    · simp [SiteCost.coarse]
  · rfl
end YangMills.GaugeGroups.SimpleModel.RG.Sampling  /-! At a fixed coarse output, remove a prescribed family of free components one at a time. The map retaining all other defects is injective. -/  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction TorusFields TorusLumps Blocking Sampling ClusterExpansionOfAStep  open ColdStepAtMirrorFrames (IsCutoff)  open scoped Classical ENNReal  namespace Sampling  variable {L n r : ℕ} [NeZero L] [NeZero n] {d : ClusterSupport L n} {C : Finset (TorusSite n)} {X : Finset (TorusSite (n*L))}
private noncomputable def without (d : ClusterSupport L n) (X : Finset (TorusSite (n*L))) : ClusterSupport L n := (d.1.filter fun b => b.1 ∉ X, d.2 \ X)
omit [NeZero L] [NeZero n] in
private theorem join_without (d : ClusterSupport L n) (X : Finset (TorusSite (n*L))) : supportOfComponent L d.1 d.2 X ⊔ without d X = d := by
  apply Prod.ext
  · ext b; change b ∈ d.1.filter (fun v => v.1 ∈ X) ∪ d.1.filter (fun v => v.1 ∉ X) ↔ _; simp only [Finset.mem_union,Finset.mem_filter]; tauto
  · ext z
    change z ∈ d.2 ∩ X ∪ (d.2 \ X) ↔ _
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
private theorem without_sites (hX : Disjoint X (sitesInBlocks L C)) (u : TorusSite (n*L)) : u ∈ clusterSites (without d X).1 (without d X).2 C ↔ u ∈ clusterSites d.1 d.2 C ∧ u ∉ X := by
  simp only [clusterSites,without,Finset.mem_union,Finset.mem_image,Finset.mem_sdiff,Finset.mem_filter]; constructor
  · rintro ((⟨b,⟨hb,h⟩,rfl⟩|⟨hy,h⟩)|h)
    · { exact ⟨.inl (.inl ⟨b,hb,rfl⟩),h⟩ }; · { exact ⟨.inl (.inr hy),h⟩ }; · { exact ⟨.inr h,fun hu => Finset.disjoint_left.mp hX hu h⟩ }
  rintro ⟨((⟨b,hb,rfl⟩|hy)|h),hu⟩; · { exact .inl (.inl ⟨b,⟨hb,hu⟩,rfl⟩) }; · { exact .inl (.inr ⟨hy,hu⟩) }; · { exact .inr h }
private theorem other_free (hx : X ∈ clusterComponents L r d.1 d.2 C) (hX : Disjoint X (sitesInBlocks L C)) {ψ : ClusterSupport L n} (hψ : ψ ∈ freeSupports L r C d.1 d.2) (hne : ψ ≠ supportOfComponent L d.1 d.2 X) : ψ ∈ freeSupports L r C (without d X).1 (without d X).2 := by
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hψ; obtain ⟨hu,hU⟩ := Finset.mem_filter.mp hU; have hdis (z) (hz : z ∈ U) : z ∉ X := fun hzX => hne (congrArg (supportOfComponent L d.1 d.2) (eq_of_chainConnected_of_mem_chainComponents hu hx hz hzX .refl)); refine Finset.mem_image.mpr ⟨U,Finset.mem_filter.mpr ⟨?_,hU⟩,?_⟩
  · obtain ⟨⟨z,hz⟩, hm⟩ := nonempty_of_mem_chainComponents hu, without_sites (d:=d) hX; refine restrict_chainComponents_of_closed (fun {v} hv => ((hm v).mp hv).1) ?_ hu hz ((hm z).mpr ⟨subset_of_mem_chainComponents hu hz,hdis z hz⟩); intro v hv w hw hvw; exact (hm w).mpr ⟨hw,fun hwX => ((hm v).mp hv).2 (mem_of_mem_chainComponents_of_supDist_le hx hwX ((hm v).mp hv).1 (by rwa [supDist_comm]))⟩
  · apply Prod.ext
    · { ext b; simp only [supportOfComponent,without,Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hdis _ h.2⟩,h.2⟩⟩ }; · { ext z; simp only [supportOfComponent,without,Finset.mem_inter,Finset.mem_sdiff]; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hdis _ h.2⟩,h.2⟩⟩ }
end Sampling  namespace LocalRecords  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n} {c : ℝ}
local notation "C" => hotCoreSites R V
local notation "L" => R.params.side
local notation "r" => R.range
local notation "free" d => freeSupports L r C (Prod.fst d) (Prod.snd d)
private theorem Insertion.erase_one (hi : Insertion hp hc V q c) (hL : L ≤ r) {d θ : R.Defects n} (hd : d ∈ SiteCost.pieces R C) (hθ : θ ∈ free d) : ∃ e ∈ SiteCost.pieces R C, θ ⊔ e = d ∧ (∀ ψ ∈ free d, ψ ≠ θ → ψ ∈ free e) ∧ massAt hp hc V q d ≤ ENNReal.ofReal (clusterWeight L c R.coupling r θ) * massAt hp hc V q e := by
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hθ; obtain ⟨hx,hfree⟩ := Finset.mem_filter.mp hX; have hX : Disjoint X (sitesInBlocks L C) := Finset.disjoint_left.mpr fun _ hu hv => hfree ⟨_,Finset.mem_inter.mpr ⟨hu,hv⟩⟩; let θ := supportOfComponent L d.1 d.2 X; let e := without d X; obtain ⟨⟨hs,ht⟩, hb⟩ := FreeComponentsAreClusterSupports.holds n L r d.1 d.2 C X hx hX, Finset.mem_powerset.mp (Finset.mem_product.mp hd).1; have he : e ∈ SiteCost.pieces R C := Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _) hb),Finset.mem_univ _⟩; have ha : θ ∈ R.allowed ∅ := StepSetup.allowed_iff.mpr ⟨fun _ hu => (Finset.mem_filter.mp (hb (Finset.mem_filter.mp hu).1)).1, fun _ _ => Finset.notMem_empty _⟩; have hsep : R.separated θ e := by intro u hu v hv; have h := (without_sites (d:=d) hX v).mp (Finset.mem_union_left _ hv); exact lt_of_not_ge fun hd' => h.2 (mem_of_mem_chainComponents_of_supDist_le hx (hs ▸ hu) h.1 hd')
  refine ⟨e,he,join_without d X,fun ψ hψ hne => other_free hx hX hψ hne,?_⟩; have hcost := hi θ ha ht e he hsep; rw [show θ ⊔ e = d from join_without d X] at hcost; apply hcost; obtain ⟨z,hz⟩ := ht.1; refine ⟨z,hz,fun hm => ?_⟩; have hzX : z ∈ X := hs ▸ hz; obtain ⟨U,hu,hzU,hne⟩ := (mem_attachedSites_iff ..).mp (mem_attachedSites_of_parentBlock_mem r d.1 d.2 C (by omega) (subset_of_mem_chainComponents hx hzX) hm); exact hfree ((eq_of_chainConnected_of_mem_chainComponents hu hx hzU hzX .refl) ▸ hne)
/-- Joint occupancy of any prescribed set of supports, conditional on the entire marked output, charged against its unconditioned mass at that output. -/ theorem Insertion.support_bound (hi : Insertion hp hc V q c) (hL : L ≤ r) (Θ : Finset (ClusterSupport L n)) : ∑ d ∈ (SiteCost.pieces R C).filter (fun d => Θ ⊆ free d), massAt hp hc V q d ≤ (∏ θ ∈ Θ, ENNReal.ofReal (clusterWeight L c R.coupling r θ)) * heldMass hp hc V ∅ q := by
  induction Θ using Finset.induction_on with
  | empty => simp [held_sum,kept]
  | @insert θ Θ hne ih =>
    rw [Finset.prod_insert hne,mul_assoc]; refine le_trans ?_ (mul_le_mul_of_nonneg_left ih bot_le); rw [Finset.mul_sum]; have h (d) (hd : d ∈ (SiteCost.pieces R C).filter (fun d => insert θ Θ ⊆ free d)) : ∃ e ∈ (SiteCost.pieces R C).filter (fun e => Θ ⊆ free e), θ ⊔ e = d ∧ massAt hp hc V q d ≤ ENNReal.ofReal (clusterWeight L c R.coupling r θ) * massAt hp hc V q e := (by obtain ⟨hd,hθ⟩ := Finset.mem_filter.mp hd; obtain ⟨e,he,eq,hs,hb⟩ := hi.erase_one hL hd (hθ (Finset.mem_insert_self _ _)); exact ⟨e,Finset.mem_filter.mpr ⟨he,fun {ψ} hψ => hs ψ (hθ (Finset.mem_insert_of_mem hψ)) (by rintro rfl; contradiction)⟩,eq,hb⟩); choose! f hf hg hb using h
    exact Finset.sum_le_sum_of_injOn f (fun i hi j hj h => (hg i hi).symm.trans ((congrArg (θ ⊔ ·) h).trans (hg j hj))) (by intro i hi; obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi; exact hf d hd) hb (fun _ _ _ => bot_le)
end LocalRecords  end YangMills.GaugeGroups.SimpleModel.RG  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open Construction TorusFields GaugeDatum.ExponentialLocalCharts  open ResponseInTheExpansion (supBall)  open scoped Classical  variable {S : SimpleModel} {n : ℕ} [NeZero n] {R : ℕ} {v : ℝ}
private theorem axial_step_le {w : Fin 4 → ℤ} (hw : ∀ j, (w j).natAbs ≤ R) (i j : Fin 4) : ((w + Pi.single i 1 : Fin 4 → ℤ) j).natAbs ≤ R + 1 := (Int.natAbs_add_le (w j) ((Pi.single i 1 : Fin 4 → ℤ) j)).trans (Nat.add_le_add (hw j) (by by_cases h : j = i <;> simp [h]))
/-- In the axial frame all bonds parallel to the last nonzero coordinate are trivial. -/ private theorem axial_tree (hn : 2*(R+2) < n) (W : S.Links n) (o : TorusSite n) (w : Fin 4 → ℤ) (i : Fin 4) (hw : ∀ j, (w j).natAbs ≤ R+1) (hz : ∀ j, i < j → w j = 0) : gaugeTransform S (axialGaugeAt W o) W (o + siteOfInt w) i = 1 := by
  have he (u : Fin 4 → ℤ) (hu : ∀ j, (u j).natAbs ≤ R+2) : axialGaugeAt W o (o + siteOfInt u) = S.transport W o (BlockAverages.axisPath u 1) := by rw [axialGaugeAt,(show (fun j => ((o + siteOfInt u - o : TorusSite n) j).valMinAbs) = u by funext j; rw [add_sub_cancel_left]; have := hu j; exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl,by omega,by omega⟩)]
  suffices hp : ∀ j, ((w + Pi.single i 1 : Fin 4 → ℤ) j).natAbs ≤ R+2 by rw [gaugeTransform,he w (fun j => (hw j).trans (Nat.le_succ _)),add_assoc, ← FrameTorusAction.siteOfInt_single,← siteOfInt_add,he _ hp,lastAxis W o w i hz,mul_inv_cancel]
  exact axial_step_le hw i
private theorem axial_edge (hn : 2*(R+2) < n) (W : S.Links n) (o : TorusSite n) (hc : ∀ z ∈ supBall o (R:ℝ), ∀ i j, i < j → curvature S W z i j ≤ v) (w : Fin 4 → ℤ) (i j : Fin 4) (hij : i < j) (hw : ∀ l, (w l).natAbs ≤ R) (hz : ∀ l, j < l → w l = 0) : let U := gaugeTransform S (axialGaugeAt W o) W; S.linkDistance (U (o + siteOfInt w) i) (U (o + siteOfInt (w + Pi.single j 1)) i) ≤ v := by
  intro U
  have hm : o + siteOfInt w ∈ supBall o (R:ℝ) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.cast_le.mpr (Finset.sup_le fun l _ => by
    rw [← Pi.sub_apply,add_sub_cancel_left]; have := hw l
    rwa [show ((siteOfInt w : TorusSite n) l).valMinAbs = w l from (ZMod.valMinAbs_spec _ _).2 ⟨rfl,by omega,by omega⟩])⟩
  have h₁ : U (o + siteOfInt w) j = 1 := axial_tree hn W o w j (fun l => (hw l).trans (Nat.le_succ _)) hz; have h₂ : U (o + siteOfInt w + unitStep n i) j = 1 := by
    rw [add_assoc, ← FrameTorusAction.siteOfInt_single,← siteOfInt_add]; apply axial_tree hn W o
    · exact axial_step_le hw i
    · intro l hl; simp only [Pi.add_apply,Pi.single_eq_of_ne (hij.trans hl).ne',hz l hl,zero_add]
  have hx : curvature S U (o + siteOfInt w) i j ≤ v := (curvature_gaugeTransform _ _ _ _ _).trans_le (hc _ hm i j hij); rw [curvature,holonomy,h₁,h₂,inv_one,mul_one,mul_one] at hx; rw [siteOfInt_add,FrameTorusAction.siteOfInt_single,← add_assoc, ← S.d_right (U (o + siteOfInt w + unitStep n j) i)⁻¹,mul_inv_cancel,linkDistance,toSpace_one]; exact hx
theorem axial_bound (hn : 2*(R+2) < n) (W : S.Links n) (o : TorusSite n) (hv : 0 ≤ v) (hc : ∀ z ∈ supBall o (R:ℝ), ∀ i j, i < j → curvature S W z i j ≤ v) (w : Fin 4 → ℤ) (hw : ∀ l, (w l).natAbs ≤ R) (i : Fin 4) : S.linkDistance (gaugeTransform S (axialGaugeAt W o) W (o + siteOfInt w) i) 1 ≤ (∑ l, ((w l).natAbs:ℝ)) * v := by
  let U := gaugeTransform S (axialGaugeAt W o) W; by_cases h : ∀ j, i < j → w j = 0
  · rw [axial_tree hn W o w i (fun l => (hw l).trans (Nat.le_succ _)) h, linkDistance,sub_self,norm_zero]; positivity
  push Not at h; let A := Finset.univ.filter (fun j => i < j ∧ w j ≠ 0); have ha : A.Nonempty := (by obtain ⟨j,hj,h⟩ := h; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,h⟩⟩); let j := A.max' ha; obtain ⟨hij,hj⟩ := (Finset.mem_filter.mp (A.max'_mem ha)).2; have hz (l) (hl : j < l) : w l = 0 := (by by_contra h; exact hl.not_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij.trans hl,h⟩ : l ∈ A))); have step : ∃ u : Fin 4 → ℤ, (∀ l, (u l).natAbs ≤ R) ∧ (∑ l, (u l).natAbs)+1 = (∑ l, (w l).natAbs) ∧ S.linkDistance (U (o + siteOfInt w) i) (U (o + siteOfInt u) i) ≤ v := by
    have move (u : Fin 4 → ℤ) (hu : (u j).natAbs + 1 = (w j).natAbs) (hrest : ∀ l, l ≠ j → u l = w l) :
        (∀ l, (u l).natAbs ≤ R) ∧ (∑ l, (u l).natAbs)+1 = (∑ l, (w l).natAbs) := by
      refine ⟨fun l => ?_, ?_⟩
      · by_cases h : l = j; · { subst l; exact (Nat.le_succ _).trans (hu.le.trans (hw j)) }; · { rw [hrest _ h]; exact hw l }
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ (fun l => (w l).natAbs) (Finset.mem_univ j),add_assoc,hu]
      exact congrArg (· + (w j).natAbs) (Finset.sum_congr rfl fun l hl => by rw [hrest l (Finset.mem_erase.mp hl).1])
    change w j ≠ 0 at hj; rcases lt_or_gt_of_ne hj with hm|hp
    · obtain ⟨hu,he⟩ := move (w + Pi.single j 1) (by simp only [Pi.add_apply,Pi.single_eq_same]; omega) (by intro l hl; simp [hl])
      exact ⟨_,hu,he,axial_edge hn W o hc w i j hij hw hz⟩
    · let u : Fin 4 → ℤ := w - Pi.single j 1; obtain ⟨hu,he⟩ := move u (by simp only [u,Pi.sub_apply,Pi.single_eq_same]; omega) (by intro l hl; simp [u,hl])
      refine ⟨u,hu,he,?_⟩; rw [S.d_symm]; simpa only [u,sub_add_cancel] using (axial_edge hn W o hc u i j hij hu (by intro l hl; simp [u,hz l hl,hl.ne']))
  obtain ⟨u,hu,he,hd⟩ := step; apply (S.d_triangle _ (U (o + siteOfInt u) i) _).trans; refine (add_le_add hd (axial_bound hn W o hv hc u hu i)).trans_eq ?_; rw [← (show (∑ l, ((u l).natAbs:ℝ))+1 = (∑ l, ((w l).natAbs:ℝ)) by exact_mod_cast he),add_mul,one_mul,add_comm]
termination_by ∑ l, (w l).natAbs
decreasing_by omega
theorem curvature_le_box (W : S.Links n) (o : TorusSite n) {r : ℝ} (z : TorusSite n) (hz : (supDist z o:ℝ) + 2 ≤ r) (i j : Fin 4) (hij : i < j) : curvature S W z i j ≤ boxCurvature o r W := by
  suffices hb : MomentLaw.PlaquetteInBox o r (z,i,j) from le_ciSup (f:=fun p : {p : TorusPlaquette n // MomentLaw.PlaquetteInBox o r p} => curvature S W p.1.1 p.1.2.1 p.1.2.2) (Finite.bddAbove_range _) ⟨(z,i,j),hb⟩
  refine ⟨hij,fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  suffices h : supDist y o ≤ supDist z o + 2 from (by exact_mod_cast h : (supDist y o:ℝ) ≤ (supDist z o:ℝ) + 2).trans hz
  rw [supDist_comm]; exact (supDist_triangle _ z _).trans (Nat.add_le_add (le_of_eq (supDist_comm o z)) (TorusLumps.supDist_plaquette_origin hy))
theorem axial_distance_box (W : S.Links n) (o z : TorusSite n) (r a : ℝ) (hN : 2*(r+2) < n) (ha : r+2 ≤ a) (hz : (supDist z o:ℝ) ≤ r) (i : Fin 4) : S.linkDistance (gaugeTransform S (axialGaugeAt W o) W z i) 1 ≤ 4*r*boxCurvature o a W := by
  let v := boxCurvature o a W; let R := ⌊r⌋₊; have hR : (R:ℝ) ≤ r := Nat.floor_le ((Nat.cast_nonneg _).trans hz); have hn' : 2*(R+2) < n := (by exact_mod_cast (by linarith : 2*((R:ℝ)+2) < (n:ℝ))); have hv : 0 ≤ v := (norm_nonneg _).trans (curvature_le_box W o z ((add_le_add_left hz 2).trans ha) 0 1 (by decide)); have hc : ∀ y ∈ supBall o (R:ℝ), ∀ i j, i < j → curvature S W y i j ≤ v := fun y hy => curvature_le_box W o y ((add_le_add_left ((Finset.mem_filter.mp hy).2.trans hR) 2).trans ha); let w := fun l => ((z-o) l).valMinAbs; have hzw : o + siteOfInt w = z := (by rw [(show (siteOfInt w : TorusSite n) = z-o by funext j; exact ZMod.coe_valMinAbs _),add_sub_cancel]); have hw (l) : (w l).natAbs ≤ R := (Finset.le_sup (f:=fun j => (w j).natAbs) (Finset.mem_univ l)).trans (Nat.le_floor hz); have h := axial_bound hn' W o hv hc w hw i; rw [hzw] at h; exact h.trans (mul_le_mul_of_nonneg_right (le_trans (b := ∑ _l : Fin 4, r) (Finset.sum_le_sum fun l _ => (Nat.cast_le.mpr (hw l)).trans hR) (by simp)) hv)
/-- A single chart radius works for every torus and every local axial box. -/
theorem small_axial_link (S : SimpleModel) : ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] (W : S.Links n) (o z : TorusSite n) (r a : ℝ), 2*(r+2) < n → r+2 ≤ a → (supDist z o:ℝ) ≤ r → let v := boxCurvature o a W
      4*r*v < ε → ∀ i, smallLink (S:=S) (8*r*v) (gaugeTransform S (axialGaugeAt W o) W z i) := by
  obtain ⟨ε,hε,he⟩ := S.small_log; refine ⟨min ε (S.D.logRadius/2), lt_min hε (half_pos S.D.logRadius_pos),?_⟩; intro n hn W o z r a hN ha hz v hsmall i; let g := gaugeTransform S (axialGaugeAt W o) W z i; have hg : ‖S.D.toSpace g - 1‖ ≤ 4*r*v := axial_distance_box W o z r a hN ha hz i; obtain ⟨u,hu,hu'⟩ := he g (hg.trans_lt (lt_min_iff.mp hsmall).1); have hul := hu'.trans (mul_le_mul_of_nonneg_left hg (by norm_num)); let b : S.D.ChartBall := ⟨u,mem_closedBall_zero_iff.mpr (hul.trans (by linarith only [(lt_min_iff.mp hsmall).2]))⟩; change expToGroup (S.D.logInChart g) = g ∧ ‖S.D.logInChart g‖ ≤ _; rw [(show S.D.logInChart g = u by rw [← hu]; exact S.D.logInChart_exp b)]; exact ⟨hu,hul.trans_eq (by ring)⟩
end YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction TorusFields TorusLumps WeightedResponses LevelTestFunctions MomentLaw ResponseInTheExpansion LocalChainFloorsAux Filter  open scoped Classical  variable {S : SimpleModel} {k : ℕ}  namespace MarkedSample
noncomputable def axialColours {n : ℕ} [NeZero n] (o : TorusSite n) (m : ℕ) (W : S.Links n) := S.components (fun b => ((cutoffProfile o m b.1 • S.D.logInChart (gaugeTransform S (axialGaugeAt W o) W b.1 b.2) : S.D.traceLieAlgebra) : S.D.TraceMatrix))
theorem measurable_axialColours {n : ℕ} [NeZero n] (o : TorusSite n) (m : ℕ) : Measurable (axialColours (S:=S) o m) := by let : MeasurableSpace S.D.TraceMatrix := borel _; let : BorelSpace S.D.TraceMatrix := ⟨rfl⟩; let : SecondCountableTopology S.D.G := S.secondCountable; have hlog : Measurable S.D.logInChart := S.D.ballExp_embedding.measurable_extend measurable_subtypeVal measurable_const; have eval (z : TorusSite n) (i : Fin 4) : Continuous fun W : S.Links n => W z i := (by fun_prop); have h (z : TorusSite n) : Continuous fun W : S.Links n => axialGaugeAt W o z := S.path_continuous (TorusContours.pathToWord o (BlockAverages.axisPath (fun i => ((z-o) i).valMinAbs) 1)); refine Measurable.of_eval fun i => Measurable.of_eval fun b => ?_; exact (S.colour i).continuous.measurable.comp (g := S.colour i) (f := fun W : S.Links n => ((cutoffProfile o m b.1 • S.D.logInChart (gaugeTransform S (axialGaugeAt W o) W b.1 b.2) : S.D.traceLieAlgebra) : S.D.TraceMatrix)) (((measurable_const_smul (cutoffProfile o m b.1)).comp (hlog.comp (((h b.1).mul (eval b.1 b.2)).mul (h _).inv).measurable : Measurable fun W : S.Links n => S.D.logInChart (gaugeTransform S (axialGaugeAt W o) W b.1 b.2))).subtypeVal)
end MarkedSample  end YangMills.GaugeGroups.SimpleModel.RG  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  section  open Construction TorusFields TorusLumps WeightedResponses MeasureTheory ProbabilityTheory  open scoped Classical ENNReal  variable {S : SimpleModel} {p : StepParameters}
theorem curvature_pow_le {m : ℕ} (W : S.Links m) (z : TorusSite m) (μ ν : Fin 4) (q : ℕ) : RG.curvature S W z μ ν ^ (2*q) ≤ 4^q := by have unit_norm := S.link_norm_one; refine (pow_le_pow_left₀ (norm_nonneg _) (show RG.curvature S W z μ ν ≤ 2 by exact (norm_sub_le _ _).trans (by rw [unit_norm,show ‖(1 : S.D.TraceMatrix)‖ = 1 from unit_norm 1]; norm_num)) (2*q)).trans_eq ?_; rw [pow_mul]; norm_num
variable (k M N : ℕ) [NeZero N] 
local notation "n₁" => fineSide p.side M N
local notation "n₂" => fineSide p.side M (n₁)
variable (hp : p.Admissible) (y : ℕ → ℝ) (β : ℝ) (a : Coins S p) [ha : ∀ j n [NeZero n], IsMarkovKernel (a j n)]
local notation "μ₀" => law hp y β a (k+M+M) N
theorem moment_bound_fixed (q : ℕ) (o : TorusSite n₂) (μ ν : Fin 4) (hμν : μ < ν) (hx : 1 ≤ y k) : let v := y k; let cutoff := (p.threshold+10) * v^(-(1/2)+1/2000000:ℝ)
    let r := -(q:ℝ)+(q:ℝ)/1000000
    μ₀ ((localEvent k M N y o)ᶜ ∪ {u | u ∈ localEvent k M N y o ∧ ¬ boxCurvature o (24+4*logCubeScale v) (lowerField k M N u) ≤ cutoff}) ≤ ENNReal.ofReal ((1+1)*v^(-(q:ℝ))) → (∫⁻ z, ENNReal.ofReal (RG.curvature S (top k n₂ z) o μ ν ^ (2*q)) ∂law hp y β a k n₂) ≤ ENNReal.ofReal ((((p.threshold+10)^(2*q)) + 4^q * (1+1)) * v^r) := by
  intro v cutoff r hbad; have hx0 : 0 < v := zero_lt_one.trans_le hx; have hX0 : 0 ≤ y k ^ (-(q:ℝ)) := Real.rpow_nonneg hx0.le _; let : SecondCountableTopology S.D.G := S.secondCountable; have hFm : Measurable fun v : MarkedSample S p k n₂ => ENNReal.ofReal (RG.curvature S (top k n₂ v) o μ ν ^ (2*q)) := ENNReal.measurable_ofReal.comp (((continuous_curvature o μ ν).measurable.comp (measurable_top k n₂)).pow_const _); have l1 := sampleBelow_map hp y β a k M n₁; have l2 := sampleBelow_map hp y β a (k+M) M N; have step : ∫⁻ v, ENNReal.ofReal (RG.curvature S (top k n₂ v) o μ ν ^ (2*q)) ∂law hp y β a k n₂ = ∫⁻ u, ENNReal.ofReal (RG.curvature S (lowerField k M N u) o μ ν ^ (2*q)) ∂μ₀ := by rw [← l1.map_eq, lintegral_map hFm l1.measurable, ← l2.map_eq]; exact lintegral_map (hFm.comp l1.measurable) l2.measurable
  rw [step]; set μP := law hp y β a (k+M+M) N with hμP; let E := localEvent (S:=S) (p:=p) k M N y o; let Bad := Eᶜ ∪ {u | u ∈ E ∧ ¬ boxCurvature o (24+4*logCubeScale v) (lowerField k M N u) ≤ cutoff}; let T := toMeasurable μP Bad; have hT : MeasurableSet T := measurableSet_toMeasurable _ _; have he : cutoff^(2*q) = (p.threshold+10)^(2*q)*v^r := by
    unfold cutoff
    rw [mul_pow,← Real.rpow_mul_natCast hx0.le,
      show (-(1/2)+1/2000000:ℝ) * (↑(2*q) : ℝ) = r by unfold r; push_cast; ring]
  have hb : μP T ≤ ENNReal.ofReal ((1+1) * v^r) := (by rw [show μP T = μP Bad from measure_toMeasurable Bad]; exact hbad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by unfold r; exact le_add_of_nonneg_right (by positivity))) (by norm_num)))); have hσ := hp.σ_pos
  have hh : ∀ u, ENNReal.ofReal (RG.curvature S (lowerField k M N u) o μ ν ^ (2*q)) ≤ ENNReal.ofReal (cutoff^(2*q)) + T.indicator (fun _ => ENNReal.ofReal (4^q)) u := fun u => by
    by_cases hu : u ∈ Bad
    · rw [Set.indicator_of_mem (show u ∈ T from subset_toMeasurable _ _ hu)]; exact (ENNReal.ofReal_le_ofReal (curvature_pow_le _ _ _ _ _)).trans le_add_self
    have he : u ∈ E := (by by_contra hu'; exact hu (Or.inl hu')); have hgood : boxCurvature o (24+4*logCubeScale v) (lowerField k M N u) ≤ cutoff := of_not_not fun h => hu (Or.inr ⟨he,h⟩)
    exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((curvature_le_box (lowerField k M N u) o o
      (r:=24+4*logCubeScale v) (by rw [supDist_self,Nat.cast_zero]; have : 0 ≤ logCubeScale v := Nat.cast_nonneg _; linarith) μ ν hμν).trans hgood) _)).trans le_self_add
  refine (lintegral_mono hh).trans ?_; rw [lintegral_add_right _ (measurable_const.indicator hT),lintegral_const, measure_univ,mul_one,lintegral_indicator_const hT,he]; refine (add_le_add le_rfl (mul_le_mul_right hb _)).trans_eq ?_; rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
end  /-! The logarithmic cutoff costs at most a constant times the local curvature. On each face subtract a common cutoff from the four links. The remaining coefficients are controlled by the slope of the cutoff. -/  open Construction TorusFields WeightedResponses MomentLaw  variable {S : SimpleModel} {n : ℕ} [NeZero n]
private theorem tapered_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m r t u w : ℝ} (hm : 2 ≤ m) (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hw : 0 ≤ w) (htu : |t-u| ≤ 1/(m-1)) (htw : |t-w| ≤ 1/(m-1)) (a b c d : E) (ha : t ≠ 0 → ‖a‖ ≤ 16*m*r) (hb : u ≠ 0 → ‖b‖ ≤ 16*m*r) (hc : w ≠ 0 → ‖c‖ ≤ 16*m*r) (hd : t ≠ 0 → ‖d‖ ≤ 16*m*r) (h : t ≠ 0 → u ≠ 0 → w ≠ 0 → ‖a + b - c - d‖ ≤ 2*r) : ‖t • a + u • b - w • c - t • d‖ ≤ 200*r := by
  let δ := 1/(m-1); let s := max 0 (t-δ); have hm' : 0 < m-1 := (by linarith); have hδ : 0 ≤ δ := (by unfold δ; positivity); obtain ⟨hs, st⟩ := (show 0 ≤ s from le_max_left _ _), (show s ≤ t from max_le ht (sub_le_self _ hδ)); have su : s ≤ u := max_le hu (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (abs_le.mp htu).2)); obtain ⟨sw, ts⟩ := (show s ≤ w from max_le hw (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (abs_le.mp htw).2))), (show t - s ≤ δ from sub_le_comm.mp (le_max_right _ _)); obtain ⟨us, ws⟩ := (show u - s ≤ 2*δ by linarith only [ts,show -δ ≤ t-u from (abs_le.mp htu).1]), (show w - s ≤ 2*δ by linarith only [ts,show -δ ≤ t-w from (abs_le.mp htw).1]); have md : δ * (16*m*r) ≤ 32*r := by rw [show δ = 1/(m-1) from rfl,div_mul_eq_mul_div,one_mul,div_le_iff₀ hm']; linarith only [mul_le_mul_of_nonneg_right hm hr]
  have small {q K : ℝ} (x : E) (hK : 0 ≤ K) (h₁ : s ≤ q) (h₂ : q-s ≤ K*δ)
      (hx : q ≠ 0 → ‖x‖ ≤ 16*m*r) : ‖(q-s) • x‖ ≤ K*(32*r) := by
    by_cases hq : q = 0
    · rw [hq,show s = 0 by linarith,sub_zero,zero_smul,norm_zero]; positivity
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]; exact (mul_le_mul h₂ (hx hq) (norm_nonneg _) (by positivity)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left md hK)
  have main : ‖s • (a+b-c-d)‖ ≤ 2*r := by
    rcases hs.eq_or_lt with h₀|h₀
    · rw [← h₀,zero_smul,norm_zero]; positivity
    rw [norm_smul,Real.norm_of_nonneg hs]; exact (mul_le_of_le_one_left (norm_nonneg _) (st.trans ht')).trans (h (h₀.trans_le st).ne' (h₀.trans_le su).ne' (h₀.trans_le sw).ne')
  have ts' : t-s ≤ 1*δ := (by simpa using ts); rw [show t • a + u • b - w • c - t • d = s • (a+b-c-d) + ((t-s) • a + (u-s) • b - (w-s) • c - (t-s) • d) by simp only [smul_add,smul_sub,sub_smul]; abel]; have e₁ := (norm_add_le _ _).trans (add_le_add (small a zero_le_one st ts' ha) (small b (by norm_num) su us hb)); have e₂ := (norm_sub_le _ _).trans (add_le_add e₁ (small c (by norm_num) sw ws hc)); exact (norm_add_le _ _).trans ((add_le_add main ((norm_sub_le _ _).trans (add_le_add e₂ (small d zero_le_one st ts' hd)))).trans (by linarith only [hr]))
private theorem slope (o z : TorusSite n) {m : ℕ} (hm : 2 ≤ m) (i : Fin 4) : |cutoffProfile o m z - cutoffProfile o m (z+unitStep n i)| ≤ 1/((m:ℝ)-1) := by apply CutoffProfile.abs_sub_le_of_adjacent _ _ _ hm; · { rw [supDist_comm z o,supDist_comm _ o]; exact (supDist_triangle_right _ _ _).trans (Nat.add_le_add le_rfl (supDist_add_unitStep_le z i)) }; · { exact (supDist_triangle_left _ _ _).trans (by rw [Nat.add_comm]; exact Nat.add_le_add le_rfl (supDist_add_unitStep_le z i)) }
omit [NeZero n] in
private theorem plain {m v : ℝ} (hv : 0 ≤ v) (he : 24*S.D.mulCost*8^3*(m^3*v) ≤ 1) (W : S.Links n) (z : TorusSite n) (i j : Fin 4) (hc : curvature S W z i j ≤ v) (a b c d : S.D.traceLieAlgebra) (ha : S.curve a 1 = W z i ∧ ‖a‖ ≤ 8*m*v) (hb : S.curve b 1 = W (z+unitStep n i) j ∧ ‖b‖ ≤ 8*m*v) (hc' : S.curve c 1 = W (z+unitStep n j) i ∧ ‖c‖ ≤ 8*m*v) (hd : S.curve d 1 = W z j ∧ ‖d‖ ≤ 8*m*v) : ‖(a : S.D.TraceMatrix) + b - c - d‖ ≤ 2*v := by have h := S.plaquette_cubic a b c d ha.2 hb.2 hc'.2 hd.2; rw [ha.1,hb.1,hc'.1,hd.1] at h; change |RG.plaquetteEnergy S W z i j - _| ≤ _ at h; rw [RG.plaquetteEnergy_eq_curvature_sq] at h; apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*v)).mp; linarith only [(abs_le.mp h).1,(pow_le_pow_left₀ (show 0 ≤ curvature S W z i j from norm_nonneg _) hc 2),mul_le_mul_of_nonneg_right he (sq_nonneg v),sq_nonneg v]
private theorem curl_bound {m : ℕ} {v : ℝ} (o : TorusSite n) (W : S.Links n) (hm : 2 ≤ m) (hv : 0 ≤ v) (he : 24*S.D.mulCost*8^3*((2*(m:ℝ))^3*v) ≤ 1) (hc : ∀ z, cutoffProfile o m z ≠ 0 → ∀ i j, i < j → curvature S W z i j ≤ v) (hl : ∀ z, cutoffProfile o m z ≠ 0 → ∀ i, smallLink (S:=S) (8*(2*(m:ℝ))*v) (gaugeTransform S (axialGaugeAt W o) W z i)) (q : OrientedPlaquette n) : curlNorm (axialColours o m W) q.1 ≤ 200*v := by let U := gaugeTransform S (axialGaugeAt W o) W; let X (z : TorusSite n) (i) := S.D.logInChart (U z i); let T (b : TorusBond n) := cutoffProfile o m b.1 • X b.1 b.2; rw [(show curlNorm (axialColours o m W) q.1 = ‖S.curl (fun z i => T (z,i)) q‖ by apply (sq_eq_sq₀ (CurvatureMoments.curlNorm_nonneg ..) (norm_nonneg _)).mp; rw [curlNorm_sq]; exact (S.curl_sq_colours (fun b => (T b : S.D.TraceMatrix)) (fun b => (T b).property) q).symm)]; obtain ⟨⟨z,i,j⟩,hij⟩ := q; have h (b : TorusSite n) (hb : cutoffProfile o m b ≠ 0) (k : Fin 4) : S.curve (X b k) 1 = U b k ∧ ‖X b k‖ ≤ 8*(2*(m:ℝ))*v := (by simp only [curve,one_smul]; exact (hl b hb k)); have hh (b : TorusSite n) (k : Fin 4) (hb : cutoffProfile o m b ≠ 0) : ‖(X b k : S.D.TraceMatrix)‖ ≤ 16*m*v := (h b hb k).2.trans_eq (by ring); refine tapered_sum (by exact_mod_cast hm : (2:ℝ) ≤ m) hv (CutoffProfile.nonneg o z m) (CutoffProfile.le_one o z m) (CutoffProfile.nonneg o (z+unitStep n i) m) (CutoffProfile.nonneg o (z+unitStep n j) m) (slope o z hm i) (slope o z hm j) (X z i : S.D.TraceMatrix) (X (z+unitStep n i) j) (X (z+unitStep n j) i) (X z j) (hh _ _) (hh _ _) (hh _ _) (hh _ _) ?_; intro ht hu hw; exact plain hv he U z i j ((curvature_gaugeTransform _ _ _ _ _).trans_le (hc z ht i j hij)) _ _ _ _ (h z ht i) (h _ hu j) (h _ hw i) (h z ht j)
/-- The bound on the curl does not grow with the radius of the box. -/
theorem axial_taper (S : SimpleModel) : ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] {m : ℕ}, 2 ≤ m → 2*(2*m+2) < n → ∀ (W : S.Links n) (o : TorusSite n), let v := boxCurvature o (2*(m:ℝ)) W
      (2*(m:ℝ))^3*v ≤ ε → (∀ b : TorusBond n, ‖cutoffProfile o m b.1 • S.D.logInChart (gaugeTransform S (axialGaugeAt W o) W b.1 b.2)‖ ≤ 8*(supDist b.1 o:ℝ)*v) ∧ ∀ q : OrientedPlaquette n, curlNorm (axialColours o m W) q.1 ≤ 200*v := by
  obtain ⟨ε,hε,h⟩ := small_axial_link S; let M := 24*S.D.mulCost*8^3; have hM : 0 ≤ M := (by have := S.D.mulCost_nonneg; unfold M; positivity); refine ⟨min (ε/8) (1/(M+1)), by positivity,?_⟩; intro n _ m hm hn W o v hx; obtain ⟨⟨hv₁,hv₂⟩, hm'⟩ := le_min_iff.mp hx, (show (2:ℝ) ≤ m by exact_mod_cast hm); have hv : 0 ≤ v := (norm_nonneg _).trans (curvature_le_box W o o (by rw [supDist_self,Nat.cast_zero]; linarith) 0 1 (by decide)); have hsmall : 4*(2*(m:ℝ))*v < ε := by have h₃ := pow_le_pow_right₀ (show 1 ≤ 2*(m:ℝ) by linarith) (by decide : 1 ≤ 3); rw [pow_one] at h₃; linarith only [mul_le_mul_of_nonneg_right h₃ hv,hv₁,hε]
  have he : 24*S.D.mulCost*8^3*((2*(m:ℝ))^3*v) ≤ 1 := (by rw [le_div_iff₀ (by positivity),mul_comm] at hv₂; exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hv₂); have hdist (z) (hz : cutoffProfile o m z ≠ 0) : (supDist z o:ℝ) + 2 ≤ 2*m := (by exact_mod_cast CutoffProfile.dist_le_of_ne_zero o z hm hz); have hlog (z) (hz : cutoffProfile o m z ≠ 0) (i) : smallLink (S:=S) (8*(supDist z o:ℝ)*v) (gaugeTransform S (axialGaugeAt W o) W z i) := (by have h₁ := hdist z hz; have h₂ : 2*(2*(m:ℝ)+2) < (n:ℝ) := (by exact_mod_cast hn); exact h W o z _ _ (by linarith) h₁ le_rfl ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by norm_num)) hv).trans_lt hsmall) i); constructor
  · intro b
    open Classical in refine if hb : cutoffProfile o m b.1 = 0 then (by rw [hb,zero_smul,norm_zero]; positivity) else ?_
    rw [norm_smul,Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg _) (CutoffProfile.abs_le_one ..)).trans (hlog b.1 hb b.2).2
  · refine curl_bound o W hm hv he (fun z hz => curvature_le_box W o z (hdist z hz)) ?_; intro z hz i; obtain ⟨ha,hb⟩ := hlog z hz i; exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hdist z hz]) (by norm_num)) hv)⟩
end YangMills.GaugeGroups.SimpleModel.RG.MarkedSample
/- FormsReadCurvatureProof. A gauge based at the site of a response removes
the factor of the support radius from the Hessian error. At a periodic seam
we use the size of the original field instead of the curl. -/
namespace YangMills.Construction.MomentLaw  open TorusFields TorusLumps WeightedResponses AxialIntegration  variable {n : ℕ} [NeZero n]
private theorem path_gauge (X : TorusBond n → ℝ) (y : TorusSite n) {v : ℝ} (hv : 0 ≤ v) (hc : ∀ p : OrientedPlaquette n, |curl X p.1| ≤ 200*v) (hX : ∀ b, |X b| ≤ 16*n*v) : ∃ φ : TorusSite n → ℝ, ∀ b : TorusBond n, |X b - latticeGradient φ b| ≤ 800*v*((TorusFields.supDist b.1 y:ℝ)+1)^2 := by
  let off := fun z : TorusSite n => fun i => (z i - y i).valMinAbs; let A := fun (w : Fin 4 → ℤ) (i : Fin 4) => X (y + siteOfInt w,i); let φ z := latticePathSum A (off z); have hdist (z : TorusSite n) (i) : (off z i).natAbs ≤ TorusFields.supDist z y := Finset.le_sup (f:=fun j => (off z j).natAbs) (Finset.mem_univ i); have hp (z : TorusSite n) : |φ z| ≤ 4*(TorusFields.supDist z y:ℝ)*(16*n*v) := abs_latticePathSum_le A _ (by positivity) (hdist z) fun _ _ _ => hX _; refine ⟨φ,?_⟩; rintro ⟨z,i⟩; let d := TorusFields.supDist z y; have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _; by_cases hn : n ≤ 2*(d+1)
  · have hn' : (n:ℝ) ≤ 2*((d:ℝ)+1) := (by exact_mod_cast hn); have hd' : (TorusFields.supDist (z+unitStep n i) y:ℝ) ≤ (d:ℝ)+1 := (by have h := supDist_triangle (z+unitStep n i) z y; rw [supDist_comm _ z] at h; have := supDist_add_unitStep_le z i; exact_mod_cast (show TorusFields.supDist (z+unitStep n i) y ≤ d+1 by unfold d; omega)); refine (abs_sub _ _).trans (le_trans (add_le_add (hX _) ((abs_sub _ _).trans (add_le_add (hp (z+unitStep n i)) (hp z)))) ?_); change 16*(n:ℝ)*v + (4*_*(16*(n:ℝ)*v) + 4*(d:ℝ)*(16*(n:ℝ)*v)) ≤ 800*v*((d:ℝ)+1)^2; refine le_trans (b:=16*(2*((d:ℝ)+1))*v + (4*((d:ℝ)+1)*(16*(2*((d:ℝ)+1))*v) + 4*(d:ℝ)*(16*(2*((d:ℝ)+1))*v))) (by gcongr) ?_
    rw [show 16*(2*((d:ℝ)+1))*v + (4*((d:ℝ)+1)*(16*(2*((d:ℝ)+1))*v) + 4*(d:ℝ)*(16*(2*((d:ℝ)+1))*v)) = (256*(d:ℝ)^2+416*d+160)*v by ring, mul_right_comm (800:ℝ)]; exact mul_le_mul_of_nonneg_right (by nlinarith) hv
  have he : off (z+unitStep n i) = off z + axisVec i 1 := funext fun j => by open Classical in exact if h : j = i then (by subst j; have hi := hdist z i; simp only [Pi.add_apply,axisVec,Pi.single_eq_same]; exact (ZMod.valMinAbs_spec _ _).mpr ⟨by simp [unitStep,off]; ring,by omega,by omega⟩) else (by simp [off,unitStep,axisVec,h])
  have haz : A (off z) i = X (z,i) := (by simp only [A,(show y + siteOfInt (off z) = z by funext j; simp [siteOfInt,off,ZMod.coe_valMinAbs])]); change |X (z,i) - (latticePathSum A (off (z+unitStep n i)) - latticePathSum A (off z))| ≤ 800*v*((d:ℝ)+1)^2; rw [he,← haz,sub_sub_eq_add_sub,bond_add_latticePathSum_sub]; refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _k : Fin 4, (d:ℝ)*(200*v)) ?_ ?_)
  · refine Finset.sum_le_sum fun k _ => ?_
    split
    · rename_i hik; refine (abs_segmentSum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (200*v) fun s _ => ?_).trans ?_)
      · { let u := stripSite (off z) k s; change |latticeCurl A u k i| ≤ _; rw [(show latticeCurl A u k i = -curl X (y+siteOfInt u,i,k) by simp only [latticeCurl,A,curl,axisVec,siteOfInt_add,FrameTorusAction.siteOfInt_single,← add_assoc]; ring),abs_neg]; exact hc ⟨(y+siteOfInt u,i,k),hik⟩ }; · { simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdist z k) : ((off z k).natAbs:ℝ) ≤ d) (by positivity : 0 ≤ 200*v) }
    · rw [abs_zero]; positivity
  · simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]; rw [show 4*((d:ℝ)*(200*v)) = 800*v*d by ring]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
noncomputable def readCost (p : StepParameters) (d : ℕ) : ℝ := d * 800^2 * doubleSumConst p.weightRate
theorem readCost_nonneg (p : StepParameters) (d : ℕ) : 0 ≤ readCost p d := by unfold readCost doubleSumConst; positivity
theorem read_at_site {p : StepParameters} {d : ℕ} {y : TorusSite n} {q : BondBilinear n} {v K : ℝ} (hr : 0 < p.weightRate) (hK : 0 ≤ K) (hv : 0 ≤ v) (hq : IsDecayingAbout p K y q) (hg : AnnihilatesGradients q) {X : ColourFormFor d n} (hc : ∀ b : OrientedPlaquette n, curlNorm X b.1 ≤ 200*v) (hX : ∀ e b, |X e b| ≤ 16*n*v) : |colourEval q X X| ≤ readCost p d*K*v^2 := by have h (e : Fin d) : |bilinearEval q (X e) (X e)| ≤ (800*v)^2*doubleSumConst p.weightRate*K := (by have he (b : OrientedPlaquette n) : |curl (X e) b.1| ≤ 200*v := (by apply le_trans _ (hc b); unfold curlNorm; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => curl (X i) b.val ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e))); obtain ⟨φ,hφ⟩ := path_gauge (X e) y hv he (hX e); let Z (b) := X e b - latticeGradient φ b; have hh := bilinearEval_add_gradients hg Z Z φ φ; simp only [Z,sub_add_cancel] at hh; rw [hh]; refine le_trans ?_ (doubleSum_le p hr y hK hq (fun b => |Z b|) (by positivity : 0 ≤ 800*v) (fun b => abs_nonneg _) fun b => (hφ b).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))); exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => by simp only [Z,abs_mul]; exact le_rfl))); refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => h e).trans_eq ?_); rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, readCost]; ring
end YangMills.Construction.MomentLaw
/- FormsOfTheResponsesAtOneProof. Constant rotations enforce the colour
identity. Site-dependent rotations yield the gradient identity. -/
namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  open Construction MomentLaw Filter  open Construction.TorusFields (TorusBond TorusSite)  open Plane (Angles)  open scoped Topology RealInnerProductSpace  variable {S : SimpleModel} {n : ℕ} [NeZero n] {F : S.Links n → ℝ} {s : ℝ}
private theorem turns (hs : 0 < s) (hF : ∀ W, IsCold S s W → ∀ g, F (gaugeTransform S g W) = F W) {k : ℕ} (c : Fin k → TorusBond n) (g : S.D.G) (Y : Fin k → S.D.traceLieAlgebra) : mixedDeriv S F 1 c (fun i => S.turnLie g (Y i)) = mixedDeriv S F 1 c Y := by unfold mixedDeriv; rw [((show (fun σ => F (perturb S c (fun i => S.turnLie g (Y i)) σ 1)) =ᶠ[𝓝 0] (fun σ => F (perturb S c Y σ 1)) by filter_upwards [eventually_perturb_cold (S:=S) (cold_one hs) c Y] with σ hσ using (congrArg F (perturb_turn c g Y σ)).trans (hF _ hσ _)).iteratedFDeriv ℝ k).eq_of_nhds]
theorem first_zero (hs : 0 < s) (hf : ContDiffThreeAt S F 1) (hF : ∀ W, IsCold S s W → ∀ g, F (gaugeTransform S g W) = F W) (c : Fin 1 → TorusBond n) (X : Fin 1 → S.D.traceLieAlgebra) : mixedDeriv S F 1 c X = 0 := by
  have hc : c = fun _ => c 0 := funext fun i => by fin_cases i; rfl
  have hx : X = fun _ => X 0 := funext fun i => by fin_cases i; rfl
  obtain ⟨L,hL⟩ := differential hf (c 0); rw [hc,hx,hL]; refine Plane.Invariant.zero (L:=L) (S:=S) ?_ (X 0); intro U Y r; rw [curve_turn]; change L (S.turnLie (S.curve U r) Y) = L Y; rw [← hL,← hL]; exact turns hs hF (fun _ : Fin 1 => c 0) _ (fun _ => Y)
theorem response_colours (hs : 0 < s) (hf : ContDiffThreeAt S F 1) (hF : ∀ W, IsCold S s W → ∀ g, F (gaugeTransform S g W) = F W) {X : S.D.traceLieAlgebra} (hX : ‖X‖ = 1) (b b' : TorusBond n) (Y Z : S.D.traceLieAlgebra) : mixedDeriv S F 1 ![b,b'] ![Y,Z] = (∑ e, S.colour e Y * S.colour e Z) * totalKernel X F b b' := by
  obtain ⟨B,hB⟩ := mixed_pair_bilinear hf b b'
  obtain ⟨a,ha⟩ := S.conjugation_invariant_pair B (fun g u v => show B (S.turnLie g u) (S.turnLie g v) = B u v by
    rw [← hB,← hB]
    suffices h : ![S.turnLie g u,S.turnLie g v] = fun i => S.turnLie g (![u,v] i) by rw [h,turns hs hF]
    funext i; fin_cases i <;> rfl)
  rw [hB,ha,(show totalKernel X F b b' = a by
    rw [totalKernel,show (fun _ : Fin 2 => X) = ![X,X] by funext i; fin_cases i <;> rfl,
      hB,ha,real_inner_self_eq_norm_sq,hX,one_pow,mul_one]),mul_comm]; refine congrArg (· * a) ?_
  change ⟪Y,Z⟫ = ∑ e, ⟪S.basis e,Y⟫ * ⟪S.basis e,Z⟫; rw [← S.basis.sum_inner_mul_inner Y Z]
  exact Finset.sum_congr rfl fun e _ => congrArg (· * ⟪S.basis e,Z⟫) (real_inner_comm (S.basis e) Y)
theorem totalKernel_eq_second_derivative {g : S.Links n → ℝ} (hg : ContDiffThreeAt S g 1) (X : S.D.traceLieAlgebra) (c c' : TorusBond n) : totalKernel X g c c' = fderiv ℝ (fderiv ℝ (g ∘ along X)) 0 (Pi.single c 1) (Pi.single c' 1) := by
  have h := mixed_along X (g:=g) (a:=0) (by rw [along_zero]; exact hg) (by decide : 2 ≤ 3)
    ![c,c']
  rw [along_zero,iteratedFDeriv_two_apply] at h; exact h
private theorem ward (hs₀ : 0 < s) (hf : ContDiffThreeAt S F 1) (hF₀ : ∀ W, IsCold S s W → ∀ g, F (gaugeTransform S g W) = F W) (X : S.D.traceLieAlgebra) (φ : TorusSite n → ℝ) (u : Angles n) : fderiv ℝ (fderiv ℝ (F ∘ along X)) 0 (latticeGradient φ) u = 0 := by
  let P := ContinuousLinearMap.fst ℝ (Angles n) ℝ; let L := P - (ContinuousLinearMap.snd ℝ (Angles n) ℝ).smulRight (latticeGradient φ); let G := F ∘ along X; have hF : ContDiffAt ℝ (2:ℕ) G 0 := by apply ContDiffAt.of_le (smooth_along X ?_) (by norm_num : (2:WithTop ℕ∞) ≤ 3); rw [along_zero]; exact hf
  have hd := ((show G ∘ L =ᶠ[𝓝 0] G ∘ P by
    obtain ⟨σ,hσ,hs⟩ := cold_radius X hs₀; filter_upwards [(show ∀ᶠ a in 𝓝 (0 : Angles n × ℝ), ∀ b, |P a b| < σ/4 by exact eventually_all.mpr fun b => ((continuous_apply b).comp P.continuous).abs.continuousAt.eventually (gt_mem_nhds (by simp; positivity)))] with a ha; let g := fun z => S.curve X (a.2 * φ z)
    suffices hg : along X (L a) = gaugeTransform S g (along X (P a)) from (congrArg (F) hg).trans (hF₀ _ (hs _ (Plane.cold_of_small X ha)) g)
    funext z i; change S.curve X (P a (z,i) - a.2 * latticeGradient φ (z,i)) = _; simp only [gaugeTransform,g,along,← S.curve_add,← S.curve_sub,latticeGradient]; congr 1
    ring).iteratedFDeriv ℝ 2).eq_of_nhds
  rw [IteratedDerivative.iteratedFDeriv_comp_linearAt L (by rw [map_zero]; exact hF), IteratedDerivative.iteratedFDeriv_comp_linearAt P (by rw [map_zero]; exact hF), map_zero,map_zero] at hd; simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,L,P,G] using (congrArg (fun T => T ![((0:Angles n),(-1:ℝ)),(u,0)]) hd)
theorem kernel_eval (hf : ContDiffThreeAt S F 1) (X : S.D.traceLieAlgebra) (a b : Angles n) : bilinearEval (totalKernel X F) a b = fderiv ℝ (fderiv ℝ (F ∘ along X)) 0 a b := by
  let K := fderiv ℝ (fderiv ℝ (F ∘ along X)) 0; change bilinearEval (totalKernel X F) a b = K a b; have h (z : Angles n) : z = ∑ e, z e • (Pi.single e 1 : Angles n) := by funext e; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [h a,h b]
  simp only [bilinearEval,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply, smul_eq_mul,totalKernel_eq_second_derivative hf,K,Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
theorem response_gradients (hs : 0 < s) (hf : ContDiffThreeAt S F 1) (hF : ∀ W, IsCold S s W → ∀ g, F (gaugeTransform S g W) = F W) (X : S.D.traceLieAlgebra) : AnnihilatesGradients (totalKernel X F) := by let K := fderiv ℝ (fderiv ℝ (F ∘ along X)) 0; intro φ a; rw [kernel_eval hf,kernel_eval hf]; have h : K (latticeGradient φ) a = 0 := ward hs hf hF X φ a; exact ⟨h,((smooth_along X (g:=F) (a:=0) (by rw [along_zero]; exact hf)).isSymmSndFDerivAt (by norm_num) _ _).trans h⟩
end YangMills.GaugeGroups.SimpleModel.RG.ResponseStage
/- TaylorAlongAFormProof. A separate Lie algebra vector on every bond,
including when a bond occurs repeatedly in a mixed derivative. -/
namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  open Construction BondMoves MomentLaw UnitSphereBounds  open Construction.TorusFields (TorusBond)  open Construction.AbelianSecondOrder (iteratedDeriv_along_line multilinear_apply_const_eq_sum taylor_second_order_bound)  open Plane (Angles)  variable {S : SimpleModel} {n : ℕ} [NeZero n] {G : S.Links n → ℝ} {B : TorusBond n → S.D.traceLieAlgebra} {s : ℝ}
private theorem mixed_byBond {a : Angles n} (hg : ContDiffThreeAt S G (byBond B a)) {k : ℕ} (hk : k ≤ 3) (c : Fin k → TorusBond n) : mixedDeriv S G (byBond B a) c (B ∘ c) = iteratedFDeriv ℝ k (G ∘ byBond B) a (fun j => Pi.single (c j) 1) := by simpa only [Function.comp_def, one_smul, Finset.prod_const_one, one_mul] using mixed_byBond_scaled_of_order B (m:=3) (g:=G) (a:=a) hg hk c (fun _ => 1)
private noncomputable def path (v : ℝ) (B : TorusBond n → S.D.traceLieAlgebra) : S.Links n := S.boxField (v • B)
omit [NeZero n] in
private theorem path_zero : path 0 B = 1 := by exact funext fun x => funext fun i => by change S.curve (B (x,i)) 0 = 1; exact S.curve_zero _
private theorem alongForm_iteratedDeriv (hC : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ContDiffThreeAt S G (path v B)) : (∀ v ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 (fun t => G (path t B)) v) ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ 3 → iteratedDeriv j (fun t => G (path t B)) v = ∑ c : Fin j → TorusBond n, mixedDeriv S G (path v B) c (B ∘ c) := by
  let a : TorusBond n → ℝ := fun _ => 1; have hfield (v : ℝ) : path v B = byBond B (v • a) := (by funext z i; simp [path,boxField,byBond,curve,a]); have hc (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : ContDiffThreeAt S G (byBond B (v • a)) := hfield v ▸ hC v hv.1 hv.2; have hs (v) (hv) := smooth_byBond_of_order B (m:=3) (g:=G) (a:=v • a) (hc v hv)
  rw [show (fun t => G (path t B)) = fun t => (G ∘ byBond B) (t • a) from funext fun t => congrArg G (hfield t)]
  refine ⟨fun v hv => (hs v hv).comp (f := fun t : ℝ => t • a) v (contDiffAt_id.smul contDiffAt_const), fun v hv j hj => ?_⟩; rw [iteratedDeriv_along_line _ a v hj (hs v hv), multilinear_apply_const_eq_sum, hfield v]; exact Finset.sum_congr rfl fun c _ => by rw [mixed_byBond (hc v hv) hj c]; simp [a]
private theorem sum_mixedDeriv_le {U : S.D.traceLieAlgebra} (hU : ‖U‖ = 1) {j : ℕ} {V : S.Links n} (B : TorusBond n → S.D.traceLieAlgebra) {D : (Fin j → TorusBond n) → ℝ} (hD : ∀ c X, AreUnitVectors S X → |mixedDeriv S G V c X| ≤ D c) : |∑ c : Fin j → TorusBond n, mixedDeriv S G V c (B ∘ c)| ≤ ∑ c : Fin j → TorusBond n, (∏ i, ‖B (c i)‖) * D c := by refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_); let X (i : Fin j) := normalizeWith U (B (c i)); have he : B ∘ c = fun i => ‖B (c i)‖ • X i := funext fun _ => (norm_smul_normalizeWith U _).symm; have hn : 0 ≤ ∏ i, ‖B (c i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _; rw [he, mixedDeriv_scale_directions, abs_mul, abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_left (hD c X (show AreUnitVectors S X from fun _ => norm_normalizeWith U hU _)) hn
theorem response_taylor {U : S.D.traceLieAlgebra} (hU : ‖U‖ = 1) (hs : 0 < s) (hG : ∀ W, IsCold S s W → ∀ g, G (gaugeTransform S g W) = G W) (D : (Fin 3 → TorusBond n) → ℝ) (hC : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ContDiffThreeAt S G (S.boxField (v • B))) (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ c X, AreUnitVectors S X → |mixedDeriv S G (S.boxField (v • B)) c X| ≤ D c) : |G (S.boxField B) - G 1 - 1 / 2 * colourEval (totalKernel U G) (S.components (fun b => B b)) (S.components (fun b => B b))| ≤ ∑ c : Fin 3 → TorusBond n, (∏ l, ‖B (c l)‖) * D c := by
  obtain ⟨hφ, he⟩ := alongForm_iteratedDeriv (B:=B) hC; let φ : ℝ → ℝ := fun v => G (path v B); have h3 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |iteratedDeriv 3 φ v| ≤ ∑ c : Fin 3 → TorusBond n, (∏ l, ‖B (c l)‖) * D c := (by rw [he v hv 3 le_rfl]; exact sum_mixedDeriv_le hU B (hD v hv.1 hv.2)); have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩; have hf : ContDiffThreeAt S G (path 0 B) := hC 0 h0.1 h0.2; rw [path_zero] at hf; have d1 : iteratedDeriv 1 φ 0 = 0 := (by rw [he 0 h0 1 (by decide), path_zero]; exact Finset.sum_eq_zero fun c _ => first_zero hs hf hG c (B ∘ c)); let q := totalKernel U G; have d2 : iteratedDeriv 2 φ 0 = colourEval q (S.components (fun b => B b)) (S.components (fun b => B b)) := by
    rw [he 0 h0 2 (by decide), path_zero]; have hterm (l : Fin 2 → TorusBond n) : mixedDeriv S G 1 l (B ∘ l) = ∑ c : Fin S.D.dim, S.colour c (B (l 0)) * q (l 0) (l 1) * S.colour c (B (l 1)) := by rw [(show B ∘ l = ![B (l 0), B (l 1)] by funext m; fin_cases m <;> rfl), (show l = ![l 0, l 1] by funext m; fin_cases m <;> rfl), response_colours hs hf hG hU, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _
    simp only [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; let f (b b' : TorusBond n) := S.colour c (B b) * q b b' * S.colour c (B b'); change ∑ l : Fin 2 → TorusBond n, f (l 0) (l 1) = ∑ b, ∑ b', f b b'; rw [← Fintype.sum_prod_type' (f := f)]; exact Equiv.sum_comp (finTwoArrowEquiv (TorusBond n)) (fun p => f p.1 p.2)
  have t := taylor_second_order_bound φ zero_lt_one hφ h3; rw [d1, d2] at t; have hn := (abs_nonneg _).trans (h3 0 h0); have ep : path 1 B = S.boxField B := (by rw [path,one_smul]); simpa only [φ, path_zero, ep, mul_zero, sub_zero, one_pow, mul_one] using t.trans (div_le_self (mul_nonneg hn (by positivity)) (by norm_num))
end YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open Construction TorusLumps WeightedResponses MeasureTheory ProbabilityTheory Filter Asymptotics  open scoped Classical ENNReal  variable {S : SimpleModel} {p : StepParameters}
theorem eventually_exp_bounds (cd cl : ℝ) (q : ℕ) (hcd : 0 < cd) (hcl : 0 < cl) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ x ∧ Real.exp (-(cd * logCubeScale x)) ≤ x ^ (-(1 / 2 : ℝ)) ∧ Real.exp (-(cl * x)) ≤ x ^ (-(q : ℝ)) := by
  obtain ⟨e1, e2⟩ := (eventually_ge_atTop 1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x), (Real.tendsto_log_atTop.eventually_ge_atTop 2 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x)
  have e3 : ∀ᶠ x : ℝ in atTop, 1 / cd ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have e4 := (isLittleO_exp_neg_mul_rpow_atTop hcl (-(q : ℝ))).bound (c := 1) one_pos; obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and e4))); refine ⟨X, fun x hx => ?_⟩; obtain ⟨h1, h2, h3, h4⟩ := hX x hx; have hx0 : 0 < x := (by linarith); refine ⟨h1, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hx0]; apply Real.exp_le_exp.mpr; set l := Real.log x with hl; have hfl : l ^ 3 - 1 ≤ logCubeScale x := (by have := Nat.lt_floor_add_one (l ^ 3); simp only [logCubeScale]; linarith); have hcl' : 1 ≤ cd * l := (by rw [div_le_iff₀ hcd] at h3; linarith); have hl3 : l ^ 3 / 2 ≤ l ^ 3 - 1 := (by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h2), sq_nonneg l]); have hs : cd * (l ^ 3 / 2) ≤ cd * logCubeScale x := mul_le_mul_of_nonneg_left (hl3.trans hfl) hcd.le
    suffices hll : l / 2 ≤ cd * (l ^ 3 / 2) by linarith
    have : cd * (l ^ 3 / 2) = (cd * l) * (l ^ 2 / 2) := (by ring); rw [this]; nlinarith [sq_nonneg l]
  · have h5 : ‖Real.exp (-cl * x)‖ ≤ 1 * ‖x ^ (-(q : ℝ))‖ := h4; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h5; simpa [neg_mul] using h5
