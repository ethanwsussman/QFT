import YangMills.Polymers.Contours.GroundsAndGas
/-! A chain linking distant supports contains a separated walk. Keep the first point, skip past its last return within distance b and repeat. Each retained step has length at most 2b. -/  section  set_option autoImplicit false  namespace YangMills.GaugeGroups.SimpleModel.RG.HullExchange  open Construction TorusFields TorusLumps  namespace SeparatedSublists
theorem exists_eq_append_cons_of_not_getLast {α : Type*} (P : α → Prop) : ∀ (x : α) (t : List α), ¬ P ((x :: t).getLast (List.cons_ne_nil x t)) → ∃ t₁ v t₂, x :: t = t₁ ++ v :: t₂ ∧ ¬ P v ∧ (∀ y ∈ t₂, ¬ P y) ∧ ∀ h : t₁ ≠ [], P (t₁.getLast h)
  | x, [], h => ⟨[], x, [], rfl, h, fun _ hy => by simp at hy, fun h => absurd rfl h⟩
  | x, y :: t, h => by
    obtain ⟨t₁, v, t₂, he, hv, ht₂, ht₁⟩ := exists_eq_append_cons_of_not_getLast P y t h
    rcases t₁ with _ | ⟨a, t₁⟩
    · simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      by_cases hx : P x
      · exact ⟨[x], y, t, rfl, hv, ht₂, fun _ => hx⟩
      · refine ⟨[], x, y :: t, rfl, hx, fun z hz => ?_, fun h => absurd rfl h⟩
        rcases List.mem_cons.1 hz with rfl | hz; · { exact hv }; · { exact ht₂ z hz }
    · refine ⟨x :: a :: t₁, v, t₂, by rw [he]; rfl, hv, ht₂, fun _ => ?_⟩
      exact ht₁ (List.cons_ne_nil a t₁)
end SeparatedSublists
theorem exists_separated_sublist {α : Type*} (d : α → α → ℕ) (htri : ∀ x y z, d x z ≤ d x y + d y z) (hself : ∀ x, d x x = 0) (b : ℕ) (l : List α) (hl : l ≠ []) (hc : l.IsChain fun u v => d u v ≤ b) : ∃ zs : List α, ∃ hzs : zs ≠ [], zs.head hzs = l.head hl ∧ (∀ z ∈ zs, z ∈ l) ∧ zs.Pairwise (fun u v => b < d u v) ∧ zs.IsChain (fun u v => d u v ≤ 2 * b) ∧ d (l.head hl) (l.getLast hl) ≤ 2 * b * (zs.length - 1) + b := by
  induction l using (measure (fun t : List α => t.length)).wf.induction with
  | h l ih =>
    rcases l with _ | ⟨c,t⟩
    · exact absurd rfl hl
    by_cases hlast : d c ((c :: t).getLast (List.cons_ne_nil c t)) ≤ b
    · refine ⟨[c], List.cons_ne_nil c [], rfl, ?_, List.pairwise_singleton _ _, List.isChain_singleton c, ?_⟩
      · { intro z hz; rw [List.mem_singleton.1 hz]; simp }; · { rw [(show [c].length - 1 = 0 from rfl), Nat.mul_zero, Nat.zero_add]; exact hlast }
    obtain ⟨t₁, v, t₂, he, hv, ht₂, ht₁⟩ := SeparatedSublists.exists_eq_append_cons_of_not_getLast (fun z => d c z ≤ b) c t hlast; rcases t₁ with _ | ⟨a, s⟩
    · simp only [List.nil_append, List.cons.injEq] at he; obtain ⟨hcv, -⟩ := he; subst hcv; exact absurd (by simp [hself]) hv
    simp only [List.cons_append, List.cons.injEq] at he; obtain ⟨hca, rfl⟩ := he; subst a; have hv' : ¬ d c v ≤ b := hv; have hp : d c ((c :: s).getLast (List.cons_ne_nil c s)) ≤ b := ht₁ _; have hc' : ((c :: s) ++ v :: t₂).IsChain fun u v => d u v ≤ b := hc; have hrel : d ((c :: s).getLast (List.cons_ne_nil c s)) v ≤ b := hc'.rel_getLast_head_of_append (List.cons_ne_nil c s) (List.cons_ne_nil v t₂); have hcv : d c v ≤ 2 * b := (by have := htri c ((c :: s).getLast (List.cons_ne_nil c s)) v; omega); have hlen : (v :: t₂).length < (c :: (s ++ v :: t₂)).length := by simp only [List.length_cons,List.length_append]; omega
    obtain ⟨zs,hzs,hhead,hmem,hpair,hchain,hdist⟩ := ih (v :: t₂) hlen (List.cons_ne_nil v t₂) hc'.right_of_append; refine ⟨c :: zs, List.cons_ne_nil c zs, rfl, (fun z hz => List.mem_cons.mpr ((List.mem_cons.mp hz).imp id fun h => List.mem_append.mpr (Or.inr (hmem z h)))), ?_, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, hpair⟩; exact not_le.mp ((List.mem_cons.mp (hmem z hz)).elim (fun e => e.symm ▸ hv') (ht₂ z))
    · exact List.IsChain.cons_of_ne_nil hzs hchain (by rw [hhead]; exact hcv)
    · obtain ⟨k, hk⟩ : ∃ k, zs.length = k + 1 := ⟨zs.length - 1, by have := List.length_pos_of_ne_nil hzs; omega⟩; have hL : (c :: (s ++ v :: t₂)).getLast hl = (v :: t₂).getLast (List.cons_ne_nil v t₂) := List.getLast_append_of_ne_nil (l := c :: s) _ _; rw [hk, Nat.add_sub_cancel] at hdist; have hdist' : d v ((v :: t₂).getLast (List.cons_ne_nil v t₂)) ≤ 2 * b * k + b := hdist; have htr := htri c v ((v :: t₂).getLast (List.cons_ne_nil v t₂)); rw [List.length_cons, hk, Nat.add_sub_cancel, hL]
      show d c ((v :: t₂).getLast (List.cons_ne_nil v t₂)) ≤ 2 * b * (k + 1) + b
      have hkb : 2 * b * (k + 1) = 2 * b * k + 2 * b := (by ring); omega
section Walks  variable {n : ℕ} [NeZero n]  namespace SeparatedSublists
noncomputable def walksFrom (A : Finset (TorusSite n)) (m w : ℕ) : Finset (Fin (w + 1) → TorusSite n) := Finset.univ.filter fun v => v 0 ∈ A ∧ ∀ i : Fin w, supDist (v i.castSucc) (v i.succ) ≤ m
theorem mem_walksFrom {A : Finset (TorusSite n)} {m w : ℕ} {v : Fin (w + 1) → TorusSite n} : v ∈ walksFrom A m w ↔ v 0 ∈ A ∧ ∀ i : Fin w, supDist (v i.castSucc) (v i.succ) ≤ m := by simp only [walksFrom, Finset.mem_filter, Finset.mem_univ, true_and]
theorem card_walksFrom_le (A : Finset (TorusSite n)) (m : ℕ) : ∀ w : ℕ, (walksFrom A m w).card ≤ A.card * (2 * m + 1) ^ (4 * w) := by
  intro w; let D := thickening m ({0} : Finset (TorusSite n))
  let enc (v : Fin (w + 1) → TorusSite n) := (v 0, fun i : Fin w => v i.castSucc - v i.succ)
  have he : Function.Injective enc := by
    intro v v' h; obtain ⟨h₀,hd⟩ := Prod.mk.inj h; funext i; induction i using Fin.induction with
    | zero => exact h₀
    | succ i ih => simpa only [ih,sub_left_inj,sub_right_inj] using congrFun hd i
  refine le_trans (b := (A ×ˢ Fintype.piFinset fun _ : Fin w => D).card) (Finset.card_le_card_of_injOn enc ?_ he.injOn) ?_
  · intro v hv; obtain ⟨h₀,hs⟩ := mem_walksFrom.mp (Finset.mem_coe.mp hv)
    exact Finset.mem_product.mpr ⟨h₀,Fintype.mem_piFinset.mpr fun i => (mem_thickening m _ _).mpr ⟨0,Finset.mem_singleton_self _,by simpa [enc,TorusFields.supDist] using hs i⟩⟩
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (TorusBalls.card_thickening_singleton_le m (0 : TorusSite n)) _)
end SeparatedSublists
theorem card_walks_le (A : Finset (TorusSite n)) (b w : ℕ) : (Finset.univ.filter fun v : Fin (w + 1) → TorusSite n => v 0 ∈ A ∧ ∀ i : Fin w, supDist (v i.castSucc) (v i.succ) ≤ 2 * b).card ≤ A.card * (4 * b + 1) ^ (4 * w) := by have h := SeparatedSublists.card_walksFrom_le A (2 * b) w; rw [show 2 * (2 * b) + 1 = 4 * b + 1 by ring] at h; exact h
end Walks  variable {n : ℕ} [NeZero n]
/-- The first w+1 vertices of a separated subwalk still start at a. -/ theorem walk_of_chain {a z : TorusSite n} {Y : Finset (TorusSite n)} {b w : ℕ} (haZ : a ∈ Y) (hc : ChainConnected b Y a z) (hfar : 2*b*w < supDist a z + b) : ∃ v : Fin (w+1) → TorusSite n, v 0 = a ∧ (∀ i : Fin w, supDist (v i.castSucc) (v i.succ) ≤ 2*b) ∧ (∀ i j, i ≠ j → b < supDist (v i) (v j)) ∧ ∀ i, v i ∈ Y := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hc; have hmemZ : ∀ u ∈ a :: l, u ∈ Y := hl.induction _ _ (by intro _ _ h _; exact h.2.1) (fun _ => haZ); have hl' : (a :: l).IsChain fun u v => supDist u v ≤ b := hl.imp (by intro _ _ h; exact h.2.2); obtain ⟨zs, hzs, hhead, hmem, hpair, hchain, hdist⟩ := exists_separated_sublist supDist supDist_triangle supDist_self b (a :: l) (List.cons_ne_nil a l) hl'; have hdist' : supDist a z ≤ 2 * b * (zs.length - 1) + b := (by rw [← hlast]; exact hdist); have hlen : w + 1 ≤ zs.length := (by by_contra hlt; have h1 : 1 ≤ zs.length := List.length_pos_of_ne_nil hzs; have h2 : 2 * b * (zs.length - 1 + 1) ≤ 2 * b * w := Nat.mul_le_mul_left _ (by omega); rw [mul_add, mul_one] at h2; omega); refine ⟨fun i => zs[(i : ℕ)]'(lt_of_lt_of_le i.2 hlen), ?_, ?_, ?_, ?_⟩
  · suffices h0 : ∀ h : ((0 : Fin (w + 1)) : ℕ) < zs.length, zs[((0 : Fin (w + 1)) : ℕ)] = a from h0 (lt_of_lt_of_le (0 : Fin (w + 1)).2 hlen)
    intro h; simp only [Fin.val_zero]; rw [List.getElem_zero]; exact hhead
  · intro i; simp only [Fin.val_castSucc, Fin.val_succ]; exact (List.isChain_iff_getElem.mp hchain i (by omega))
  · intro i j hij; rcases lt_or_gt_of_ne (show (i : ℕ) ≠ j from fun h => hij (Fin.ext h)) with h | h
    · { exact List.pairwise_iff_getElem.mp hpair i j _ _ h }; · { rw [supDist_comm]; exact List.pairwise_iff_getElem.mp hpair j i _ _ h }
  · intro i; exact hmemZ _ (hmem _ (List.getElem_mem _))
end YangMills.GaugeGroups.SimpleModel.RG.HullExchange  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.HullExchange  open YangMills.Construction YangMills.Construction.TorusFields YangMills.Construction.TorusLumps Classical  variable {n : ℕ} [NeZero n]
private theorem chainConnected_mem {r : ℕ} {Y : Finset (TorusSite n)} {y z : TorusSite n} (hy : y ∈ Y) (h : ChainConnected r Y y z) : z ∈ Y := (chainConnected_of_closed (fun _ _ _ hv _ => hv) hy h).1
def linkedPart (b : ℕ) (Z A : Finset (TorusSite n)) : Finset (TorusSite n) := Z.filter fun z => ∃ a ∈ Z, (∃ w ∈ A, supDist a w ≤ b) ∧ ChainConnected b Z a z
def swapSet (C Y Y' : Finset (TorusSite n)) : Finset (TorusSite n) := (Y \ C) ∪ (Y' ∩ C)
def outsideClasses (C : Finset (TorusSite n)) (r : ℕ) (Y : Finset (TorusSite n)) : Finset (Finset (TorusSite n)) := (chainComponents r Y).filter (Disjoint C)
def insideClasses (C : Finset (TorusSite n)) (r : ℕ) (Y : Finset (TorusSite n)) : Finset (Finset (TorusSite n)) := (chainComponents r Y).filter fun X => X ⊆ C
section LinkedPart  variable {b : ℕ} {Z A : Finset (TorusSite n)}
theorem mem_linkedPart {z : TorusSite n} : z ∈ linkedPart b Z A ↔ z ∈ Z ∧ ∃ a ∈ Z, (∃ w ∈ A, supDist a w ≤ b) ∧ ChainConnected b Z a z := by unfold linkedPart; exact Finset.mem_filter
theorem mem_linkedPart_of_near {z w : TorusSite n} (hz : z ∈ Z) (hw : w ∈ A) (h : supDist z w ≤ b) : z ∈ linkedPart b Z A := mem_linkedPart.mpr ⟨hz, z, hz, ⟨w, hw, h⟩, Relation.ReflTransGen.refl⟩
theorem mem_linkedPart_of_step {u v : TorusSite n} (hu : u ∈ linkedPart b Z A) (hv : v ∈ Z) (h : supDist u v ≤ b) : v ∈ linkedPart b Z A := by obtain ⟨huZ, a, ha, hA, hc⟩ := mem_linkedPart.mp hu; exact mem_linkedPart.mpr ⟨hv, a, ha, hA, Relation.ReflTransGen.tail hc ⟨huZ, hv, h⟩⟩
end LinkedPart  section Swap  variable {C Y Y' : Finset (TorusSite n)}
theorem mem_swapSet {z : TorusSite n} : z ∈ swapSet C Y Y' ↔ (z ∈ Y ∧ z ∉ C) ∨ (z ∈ Y' ∧ z ∈ C) := by unfold swapSet; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
theorem mem_swapSet_of_notMem {z : TorusSite n} (hz : z ∉ C) : z ∈ swapSet C Y Y' ↔ z ∈ Y := by rw [mem_swapSet]; tauto
theorem mem_swapSet_of_mem {z : TorusSite n} (hz : z ∈ C) : z ∈ swapSet C Y Y' ↔ z ∈ Y' := by rw [mem_swapSet]; tauto
theorem swapSet_subset_union : swapSet C Y Y' ⊆ Y ∪ Y' := by intro z hz; rw [mem_swapSet] at hz; rw [Finset.mem_union]; tauto
theorem swapSet_union : swapSet C Y Y' ∪ swapSet C Y' Y = Y ∪ Y' := by ext z; simp only [Finset.mem_union, mem_swapSet]; tauto
theorem swapSet_swapSet : swapSet C (swapSet C Y Y') (swapSet C Y' Y) = Y := by ext z; simp only [mem_swapSet]; tauto
end Swap  variable {b r : ℕ} {Z C Y Y' : Finset (TorusSite n)}
private theorem notMem_of_chainConnected (hr : r ≤ b) {W : Finset (TorusSite n)} (hW : ∀ u ∈ W, u ∉ C → u ∈ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) {y v : TorusSite n} (hyC : y ∉ C) (h : ChainConnected r W y v) : v ∉ C := by
  induction h with
  | refl => exact hyC
  | @tail u w _ hs ih => exact fun hwC => ih (hC w hwC u (hW u hs.1 ih) ((supDist_comm w u).le.trans (hs.2.2.trans hr)))
private theorem mem_of_chainConnected (hr : r ≤ b) {W : Finset (TorusSite n)} (hW : W ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) {y v : TorusSite n} (hyC : y ∈ C) (h : ChainConnected r W y v) : v ∈ C := (chainConnected_of_closed (fun u hu v hv hd => hC u hu v (hW hv) (hd.trans hr)) hyC h).1
private theorem chainConnected_of_reach {W W' : Finset (TorusSite n)} {y v : TorusSite n} (h : ChainConnected r W y v) (hW : ∀ u, ChainConnected r W y u → u ∈ W → u ∈ W') : ChainConnected r W' y v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u w hyu hs ih => exact Relation.ReflTransGen.tail ih ⟨hW u hyu hs.1, hW w (Relation.ReflTransGen.tail hyu hs) hs.2.1, hs.2.2⟩
theorem chainConnected_swapSet_outside (hr : r ≤ b) (hY : Y ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) {y : TorusSite n} (hy : y ∈ Y \ C) (v : TorusSite n) : ChainConnected r (swapSet C Y Y') y v ↔ ChainConnected r Y y v := by
  have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2; have hS : ∀ u ∈ swapSet C Y Y', u ∉ C → u ∈ Z := fun u hu huC => hY ((mem_swapSet_of_notMem huC).mp hu); have hYZ : ∀ u ∈ Y, u ∉ C → u ∈ Z := fun u hu _ => hY hu
  constructor <;> intro h
  · { exact chainConnected_of_reach h fun u hu huS => (mem_swapSet_of_notMem (notMem_of_chainConnected hr hS hC hyC hu)).mp huS }; · { exact chainConnected_of_reach h fun u hu huY => (mem_swapSet_of_notMem (notMem_of_chainConnected hr hYZ hC hyC hu)).mpr huY }
theorem chainConnected_swapSet_inside (hr : r ≤ b) (hY : Y ⊆ Z) (hY' : Y' ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) {y : TorusSite n} (hy : y ∈ Y' ∩ C) (v : TorusSite n) : ChainConnected r (swapSet C Y Y') y v ↔ ChainConnected r Y' y v := by obtain ⟨hyC, hS⟩ := ((Finset.mem_inter.mp hy).2 : y ∈ C), (swapSet_subset_union.trans (Finset.union_subset hY hY') : swapSet C Y Y' ⊆ Z); constructor <;> intro h; · { exact chainConnected_of_reach h fun u hu huS => (mem_swapSet_of_mem (mem_of_chainConnected hr hS hC hyC hu)).mp huS }; · { exact chainConnected_of_reach h fun u hu huY => (mem_swapSet_of_mem (mem_of_chainConnected hr hY' hC hyC hu)).mpr huY }
theorem subset_or_disjoint_linkedPart (hr : r ≤ b) (hY : Y ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r Y) : X ⊆ C ∨ Disjoint C X := by refine or_iff_not_imp_right.mpr fun h => ?_; obtain ⟨y,hyC,hy⟩ := Finset.not_disjoint_iff.mp h; exact fun _ hv => mem_of_chainConnected hr hY hC hyC (chainConnected_of_mem_chainComponents hX hy hv)
theorem mem_outsideClasses {X : Finset (TorusSite n)} : X ∈ outsideClasses C r Y ↔ X ∈ chainComponents r Y ∧ Disjoint C X := by unfold outsideClasses; exact Finset.mem_filter
theorem mem_insideClasses {X : Finset (TorusSite n)} : X ∈ insideClasses C r Y ↔ X ∈ chainComponents r Y ∧ X ⊆ C := by unfold insideClasses; exact Finset.mem_filter
theorem disjoint_outsideClasses_insideClasses (C : Finset (TorusSite n)) (r : ℕ) (Y Y' : Finset (TorusSite n)) : Disjoint (outsideClasses C r Y) (insideClasses C r Y') := by rw [Finset.disjoint_left]; intro X hX hX'; obtain ⟨⟨hX1, hXC⟩, ⟨_, hXC'⟩⟩ := mem_outsideClasses.mp hX, mem_insideClasses.mp hX'; obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hX1; have hyy : y ∈ Y.filter (ChainConnected r Y y) := Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl⟩; exact Finset.disjoint_left.mp hXC (hXC' hyy) hyy
theorem outsideClasses_union_insideClasses (hr : r ≤ b) (hY : Y ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) : outsideClasses C r Y ∪ insideClasses C r Y = chainComponents r Y := by ext X; rw [Finset.mem_union, mem_outsideClasses, mem_insideClasses, ← and_or_left]; exact ⟨And.left, fun hx => ⟨hx, (subset_or_disjoint_linkedPart hr hY hC hx).symm⟩⟩
private theorem filter_congr_reach {U V : Finset (TorusSite n)} {y : TorusSite n} (hu : y ∈ U) (hv : y ∈ V) (h : ∀ v, ChainConnected r U y v ↔ ChainConnected r V y v) : U.filter (ChainConnected r U y) = V.filter (ChainConnected r V y) := by ext v; rw [Finset.mem_filter, Finset.mem_filter]; exact ⟨fun t => ⟨chainConnected_mem hv ((h v).mp t.2), (h v).mp t.2⟩, fun t => ⟨chainConnected_mem hu ((h v).mpr t.2), (h v).mpr t.2⟩⟩
theorem chainComponents_swapSet (hr : r ≤ b) (hY : Y ⊆ Z) (hY' : Y' ⊆ Z) (hC : ∀ u ∈ C, ∀ v ∈ Z, supDist u v ≤ b → v ∈ C) : chainComponents r (swapSet C Y Y') = outsideClasses C r Y ∪ insideClasses C r Y' := by
  have filter_swapSet_outside {y : TorusSite n} (hy : y ∈ Y \ C) := filter_congr_reach ((mem_swapSet_of_notMem (Finset.mem_sdiff.mp hy).2).mpr (Finset.mem_sdiff.mp hy).1) (Finset.mem_sdiff.mp hy).1 (chainConnected_swapSet_outside (Y':=Y') hr hY hC hy)
  have filter_swapSet_inside {y : TorusSite n} (hy : y ∈ Y' ∩ C) := filter_congr_reach ((mem_swapSet_of_mem (Finset.mem_inter.mp hy).2).mpr (Finset.mem_inter.mp hy).1) (Finset.mem_inter.mp hy).1 (chainConnected_swapSet_inside hr hY hY' hC hy)
  have hYZ : ∀ u ∈ Y, u ∉ C → u ∈ Z := fun u hu _ => hY hu; ext X; rw [Finset.mem_union, mem_outsideClasses, mem_insideClasses]; constructor
  · intro hX; obtain ⟨y, hyS, rfl⟩ := mem_chainComponents.mp hX; rcases mem_swapSet.mp hyS with ⟨hyY, hyC⟩ | ⟨hyY', hyC⟩
    · left; rw [filter_swapSet_outside (Finset.mem_sdiff.mpr ⟨hyY, hyC⟩)]
      exact ⟨mem_chainComponents.mpr ⟨y, hyY, rfl⟩, Finset.disjoint_right.mpr fun v hv => notMem_of_chainConnected hr hYZ hC hyC (Finset.mem_filter.mp hv).2⟩
    · right; rw [filter_swapSet_inside (Finset.mem_inter.mpr ⟨hyY', hyC⟩)]
      exact ⟨mem_chainComponents.mpr ⟨y, hyY', rfl⟩, fun v hv => mem_of_chainConnected hr hY' hC hyC (Finset.mem_filter.mp hv).2⟩
  · rintro (⟨hX, hXC⟩ | ⟨hX, hXC⟩)
    · { obtain ⟨y, hyY, rfl⟩ := mem_chainComponents.mp hX; have hyC : y ∉ C := fun hyC => Finset.disjoint_left.mp hXC hyC (show y ∈ Y.filter (ChainConnected r Y y) from Finset.mem_filter.mpr ⟨hyY, Relation.ReflTransGen.refl⟩); rw [← (filter_swapSet_outside (Finset.mem_sdiff.mpr ⟨hyY, hyC⟩))]; exact mem_chainComponents.mpr ⟨y, (mem_swapSet_of_notMem hyC).mpr hyY, rfl⟩ }; · { obtain ⟨y, hyY', rfl⟩ := mem_chainComponents.mp hX; have hyC : y ∈ C := hXC (Finset.mem_filter.mpr ⟨hyY', Relation.ReflTransGen.refl⟩); rw [← (filter_swapSet_inside (Finset.mem_inter.mpr ⟨hyY', hyC⟩))]; exact mem_chainComponents.mpr ⟨y, (mem_swapSet_of_mem hyC).mpr hyY', rfl⟩ }
