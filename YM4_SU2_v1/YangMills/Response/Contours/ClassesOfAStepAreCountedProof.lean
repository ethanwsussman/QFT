import YangMills.Response.Contours.EnergyNearAClassProof
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Classical
open BlockAverages LumpContours TorusFields TorusLumps
variable {n : ℕ} [NeZero n]
theorem exists_cover_card_eq_ballCoverNumber (m : ℕ) (X : Finset (TorusSite n)) :
    ∃ C : Finset (TorusSite n), C.card = ballCoverNumber m X ∧ X ⊆ thickening m C := by
  suffices hne : {k | ∃ C : Finset (TorusSite n), C.card = k ∧ X ⊆ thickening m C}.Nonempty from Nat.sInf_mem hne
  · exact ⟨X.card, X, rfl, fun z hz => (mem_thickening _ _ _).mpr ⟨z, hz, by simp [supDist_self]⟩⟩
theorem ballCoverNumber_le (m : ℕ) (X C : Finset (TorusSite n)) (h : X ⊆ thickening m C) :
    ballCoverNumber m X ≤ C.card := Nat.sInf_le ⟨C, rfl, h⟩
theorem exists_cover_of_lumps (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters)
    (r : ℕ) (X : Finset (TorusSite n)) (W : TorusField n) : ∃ C : Finset (TorusSite n), C.card ≤
    ((torusHotLumps ℓ W).filter (· ⊆ X)).card + excessLength ℓ r X W ∧ X ⊆ thickening (4 * r) C := by
  obtain ⟨C, hC, hcov⟩ := exists_cover_card_eq_ballCoverNumber (4 * r)
    (X \ thickening (4 * r) (((torusHotLumps ℓ W).filter (· ⊆ X)).image lumpCenter))
  refine ⟨((torusHotLumps ℓ W).filter (· ⊆ X)).image lumpCenter ∪ C, ?_, fun z hz => ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
    exact hC.symm ▸ le_of_eq rfl
  · by_cases hw : z ∈ thickening (4 * r) (((torusHotLumps ℓ W).filter (· ⊆ X)).image lumpCenter)
    · obtain ⟨u, hu, hzu⟩ := (mem_thickening _ _ _).mp hw
      exact (mem_thickening _ _ _).mpr ⟨u, Finset.mem_union_left _ hu, hzu⟩
    · obtain ⟨u, hu, hzu⟩ := (mem_thickening _ _ _).mp (hcov (Finset.mem_sdiff.mpr ⟨hz, hw⟩))
      exact (mem_thickening _ _ _).mpr ⟨u, Finset.mem_union_right _ hu, hzu⟩
theorem nearSites_le (ℓ : StepParameters) (r : ℕ) (X : Finset (TorusSite n)) (W : TorusField n) (hr : 1 ≤ r) :
    (nearSites r X).card ≤ (10 * r) ^ 4 * (((torusHotLumps ℓ W).filter (· ⊆ X)).card + excessLength ℓ r X W) := by
  obtain ⟨C, hC, hcov⟩ := exists_cover_of_lumps ℓ r X W
  have hsub : nearSites r X ⊆ thickening (4 * r + r / 4) C := fun {y} hy => by
    obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy).2
    have h4 : supDist y z * 4 < r := by exact_mod_cast (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hyz
    exact ClassNeighbourhood.mem_thickening_add (hcov hz) (by omega)
  rw [Nat.mul_comm ((10 * r) ^ 4)]
  exact (Finset.card_le_card hsub).trans ((TorusBalls.card_thickening_finset_le _ _).trans
    (Nat.mul_le_mul hC (Nat.pow_le_pow_left (by omega) 4)))
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.TorusLumps
open TorusFields
namespace ImageUnionLength
variable {n : ℕ}
theorem exists_chainConnected_supDist_mem_Ico {m : ℕ} [NeZero m] {s : ℕ} (hs : 0 < s)
    {Y : Finset (TorusSite m)} {u v : TorusSite m}
    (h : ChainConnected s Y u v) (a : ℕ) (ha : a ≤ _root_.YangMills.Construction.TorusFields.supDist u v) :
    ∃ p, ChainConnected s Y u p ∧ a ≤ _root_.YangMills.Construction.TorusFields.supDist u p ∧ _root_.YangMills.Construction.TorusFields.supDist u p < a + s := by
  induction h with
  | refl =>
    refine ⟨u, Relation.ReflTransGen.refl, ha, ?_⟩
    rw [_root_.YangMills.Construction.TorusFields.supDist_self]; omega
  | @tail b c hb hst ih =>
    if h1 : a ≤ _root_.YangMills.Construction.TorusFields.supDist u b then exact ih h1 else ?neg
    · refine ⟨c, hb.tail hst, ha, ?_⟩
      have h2 := _root_.YangMills.Construction.TorusFields.supDist_triangle u b c; omega
theorem exists_separated_net [NeZero n] (d : ℕ) (A : Finset (TorusSite n)) :
    ∃ B ⊆ A, (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → d < _root_.YangMills.Construction.TorusFields.supDist b b') ∧ ∀ a ∈ A, ∃ b ∈ B, _root_.YangMills.Construction.TorusFields.supDist a b ≤ d := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a A _ ih =>
    obtain ⟨B, hBA, hsep, hcov⟩ := ih
    by_cases h : ∃ b ∈ B, _root_.YangMills.Construction.TorusFields.supDist a b ≤ d
    · refine ⟨B, hBA.trans (Finset.subset_insert _ _), hsep, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with hx | hx
      · rwa [hx]
      · exact hcov x hx
    · push Not at h
      refine ⟨insert a B, Finset.insert_subset_insert _ hBA, @fun b hb b' hb' hne => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hb with hb | hb <;> rcases Finset.mem_insert.mp hb' with hb' | hb'
        · exact absurd (hb.trans hb'.symm) hne
        · rw [hb]; exact h _ hb'
        · rw [hb', _root_.YangMills.Construction.TorusFields.supDist_comm]; exact h _ hb
        · exact hsep _ hb _ hb' hne
      · intro x hx; rcases Finset.mem_insert.mp hx with hx | hx
        · exact ⟨x, Finset.mem_insert.mpr (Or.inl hx), by rw [_root_.YangMills.Construction.TorusFields.supDist_self]; omega⟩
        · exact Exists.elim (hcov x hx) fun b ⟨hb, hxb⟩ => ⟨b, Finset.mem_insert_of_mem hb, hxb⟩
theorem excessLength_le_card [NeZero n] (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters) (r : ℕ) (X : Finset (TorusSite n))
    (V : TorusField n) (D : Finset (TorusSite n))
    (h : ∀ y ∈ X, (∃ l ∈ torusHotLumps ℓ V, l ⊆ X ∧ _root_.YangMills.Construction.TorusFields.supDist y (lumpCenter l) ≤ 4 * r) ∨
      y ∈ thickening (4 * r) D) :
    excessLength ℓ r X V ≤ D.card := by
  unfold excessLength; refine ClusterExpansionOfAStep.ballCoverNumber_le _ _ _ fun y hy => ?_
  obtain ⟨hyX, hyn⟩ := Finset.mem_sdiff.mp hy; rcases h y hyX with ⟨l, hl, hlX, hd⟩ | h'
  · exact absurd ((mem_thickening _ _ _).mpr ⟨lumpCenter l,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, hlX⟩), hd⟩) hyn
  · exact h'
theorem supDist_lumpCenter_le [NeZero n] {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    {V : TorusField n} {l : Finset (TorusSite n)} (hl : l ∈ torusHotLumps ℓ V) {y : TorusSite n} (hy : y ∈ l) :
    _root_.YangMills.Construction.TorusFields.supDist y (lumpCenter l) ≤ 2 ^ 14 := by
  obtain ⟨_, _, _, _, _, u, _, hlu⟩ := (mem_torusHotLumps_iff ℓ hfit hLn V l).mp hl
  have hm : ∃ m : TorusSite n, ∀ y ∈ l, _root_.YangMills.Construction.TorusFields.supDist y m ≤ 2 ^ 14 :=
    hlu.symm ▸ exists_centre_of_torusLumpOf hfit hLn u
  unfold lumpCenter; simpa only [dif_pos hm] using hm.choose_spec y hy
end ImageUnionLength
open ClusterExpansionOfAStep
theorem coarseHullIsHullState_holds : CoarseHullIsHullState := by
  intro ℓ hfit r r' hrr hr' n _ _ V bad Yt; let C := thickening (2 * r') (torusHotSites ℓ V)
  let Z := storedBlocks ℓ.side r bad Yt C; let Y := coarseHull ℓ.side r r' bad Yt C
  have hZY : Z ⊆ Y := subset_thickening_self _ _
  have hsub : C ⊆ Y := fun _ h => hZY (Finset.mem_union_left _ h); refine ⟨hsub, fun X hX => ?_⟩
  obtain ⟨y, hy⟩ := nonempty_of_mem_chainComponents hX
  obtain ⟨z, hz, hyz⟩ := (mem_thickening _ _ _).mp (subset_of_mem_chainComponents hX hy)
  obtain ⟨a, ha, hza⟩ := attached_near_stored r bad Yt C hfit.L_ge hz
  obtain ⟨c, hc, hac⟩ := attached_path_to_core r bad Yt C ha
  have hya := (supDist_triangle y z (parentBlock ℓ.side a)).trans (Nat.add_le_add hyz hza)
  have hchain := (chainConnected_of_supDist_le (r := r') (subset_of_mem_chainComponents hX hy)
    (hZY (parentBlock_mem_storedBlocks r bad Yt C ha)) (by omega)).trans
      (attached_chain_parents r bad Yt C hfit.L_ge hrr hr' a ha c hac).2
  obtain ⟨s, hs, hcs⟩ := (mem_thickening _ _ _).mp (mem_sitesInBlocks.mp hc)
  obtain ⟨l, hl, hsl⟩ := mem_torusHotSites_iff.mp hs
  have hsc := chainConnected_of_supDist_le_two_mul (P := ℓ) (U := V) hsub hs hcs
  exact ⟨l, hl, s, Finset.mem_inter.mpr ⟨hsl, mem_of_chainConnected_of_mem_chainComponents hX hy
    (hsub (subset_thickening_self _ _ hs)) (hchain.trans (chainConnected_symm hsc))⟩⟩
open ImageUnionLength in
theorem imageUnionLengthBound_holds :
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (r r' : ℕ), 1 ≤ r → r ≤ r' + 1 → 2 ^ 16 ≤ r' →
    ∀ (n : ℕ) [NeZero n], ℓ.side ∣ n →
    ∀ (V : TorusField n) (W : TorusField (n * ℓ.side)) (bad : Finset (TorusBond (n * ℓ.side)))
      (Yt : Finset (TorusSite (n * ℓ.side))) (P : Finset (Finset (TorusSite n))),
      P ⊆ chainComponents r' (coarseHull ℓ.side r r' bad Yt (thickening (2 * r') (torusHotSites ℓ V))) →
      (excessLength ℓ r' (P.biUnion id) V : ℝ) ≤
        (badBlocksInAttached ℓ r bad Yt (thickening (2 * r') (torusHotSites ℓ V)) (P.biUnion id) : ℝ) +
        1 / 2 * ((hotLumpsInAttached ℓ r W bad Yt (thickening (2 * r') (torusHotSites ℓ V)) (P.biUnion id) : ℝ) +
          (lengthInAttached ℓ r W bad Yt (thickening (2 * r') (torusHotSites ℓ V)) (P.biUnion id) : ℝ)) := by
  intro ℓ hfit r r' hr1 hrr hr' n _ hLn V W bad Yt P hP
  set C := thickening (2 * r') (torusHotSites ℓ V) with hC; set Y' := coarseHull ℓ.side r r' bad Yt C with hY'
  set X := P.biUnion id with hX; set Z := storedBlocks ℓ.side r bad Yt C with hZ
  set A := attachedSites ℓ.side r bad Yt C with hA
  set K := attachedInBlocks ℓ.side r bad Yt C X with hK
  set G := bad.image Prod.fst ∪ Yt ∪ sitesInBlocks ℓ.side C with hG
  set Bd := badBlocksOff ℓ.side bad C K with hBd
  set U := componentsWithin ℓ.side r Yt K with hU; have hLbig : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  have hdiv (d) : d / ℓ.side ≤ d / 65536 := Nat.div_le_div_left (by omega) (by norm_num)
  have hZY : Z ⊆ Y' := subset_thickening_self _ _
  have hsub : thickening (2 * r') (torusHotSites ℓ V) ⊆ Y' := Finset.subset_union_left.trans hZY
  have hclosed {a b : TorusSite n} (ha : a ∈ X) (hb : b ∈ Y') (hj : ChainConnected r' Y' a b) : b ∈ X := by
    obtain ⟨Xc, hXc, haXc⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨Xc, hXc, mem_of_chainConnected_of_mem_chainComponents (hP hXc) haXc hb hj⟩
  have hAZ (v) (hv : v ∈ A) := parentBlock_mem_storedBlocks r bad Yt C hv
  have hAG : A ⊆ G := attachedSites_subset r bad Yt C
  have hchain := attached_chain_parents r bad Yt C hLbig hrr hr'
  have hlump (c) (hcC : c ∈ C) (hcX : c ∈ X) :
      ∃ l ∈ torusHotLumps ℓ V, l ⊆ X ∧ _root_.YangMills.Construction.TorusFields.supDist c (lumpCenter l) ≤ 2 * r' + 2 ^ 14 := by
    obtain ⟨s, hs, hcs⟩ := (mem_thickening _ _ _).mp hcC
    obtain ⟨l, hl, hsl⟩ := mem_torusHotSites_iff.mp hs
    have hj : ChainConnected r' Y' s c := chainConnected_of_supDist_le_two_mul (P := ℓ) (U := V) hsub hs hcs
    have hsX : s ∈ X := hclosed hcX (hsub (subset_thickening_self _ _ hs)) (chainConnected_symm hj)
    obtain ⟨Xc, hXc, hsXc⟩ := Finset.mem_biUnion.mp hsX
    have hlXc : l ⊆ Xc := subset_of_mem_torusHotLumps_of_mem hfit hLn hr' hsub (hP hXc) hl hsl hsXc
    refine ⟨l, hl, fun w hw => Finset.mem_biUnion.mpr ⟨Xc, hXc, hlXc hw⟩, ?_⟩
    have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle c s (lumpCenter l)
    have h2 := _root_.YangMills.Construction.TorusLumps.ImageUnionLength.supDist_lumpCenter_le hfit hLn hl hsl
    omega
  let Near : TorusSite n → Prop := fun z =>
    (∃ l ∈ torusHotLumps ℓ V, l ⊆ X ∧ _root_.YangMills.Construction.TorusFields.supDist z (lumpCenter l) ≤ 4 * r' - r' / 2) ∨
      ∃ b ∈ Bd, _root_.YangMills.Construction.TorusFields.supDist z b ≤ 4 * r' - r' / 2
  have hfar : ∀ z u, ¬ Near z → u ∈ A → parentBlock ℓ.side u ∈ X →
      _root_.YangMills.Construction.TorusFields.supDist z (parentBlock ℓ.side u) ≤ 4 * r / 65536 + 1 → ∀ p, ChainConnected (10 * r) G u p →
      _root_.YangMills.Construction.TorusFields.supDist u p < 20 * r →
      p ∉ sitesInBlocks ℓ.side C ∧ p ∉ bad.image Prod.fst ∧ p ∈ A ∧ parentBlock ℓ.side p ∈ X := fun z u hz hu hbX hzb p hj hd => by
    obtain ⟨hpA, hpJ⟩ := hchain u hu p hj
    have hpX : parentBlock ℓ.side p ∈ X := hclosed hbX (hZY (hAZ p hpA)) hpJ
    have hbp : _root_.YangMills.Construction.TorusFields.supDist (parentBlock ℓ.side u) (parentBlock ℓ.side p) ≤ 20 * r / 65536 + 1 :=
      (TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side u p).trans
        (Nat.add_le_add_right ((Nat.div_le_div_right hd.le).trans (hdiv _)) 1)
    have hzp := _root_.YangMills.Construction.TorusFields.supDist_triangle z (parentBlock ℓ.side u) (parentBlock ℓ.side p)
    have hpC : p ∉ sitesInBlocks ℓ.side C := fun hpc => by
      have hbc : parentBlock ℓ.side p ∈ C := by simpa [sitesInBlocks] using hpc
      obtain ⟨l, hl, hlX, hd2⟩ := hlump _ hbc hpX; refine hz (Or.inl ⟨l, hl, hlX, ?_⟩)
      have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle z (parentBlock ℓ.side p) (lumpCenter l)
      omega
    refine ⟨hpC, fun hpb => hz (Or.inr ⟨parentBlock ℓ.side p, ?_, by omega⟩), hpA, hpX⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨p, Finset.mem_inter.mpr ⟨hpb, Finset.mem_inter.mpr ⟨hpA, ?_⟩⟩, rfl⟩, ?_⟩
    · simpa [sitesInBlocks] using hpX
    · exact fun hc => hpC (by simpa [sitesInBlocks] using hc)
  classical
  let A₀ : Finset (TorusSite n) := Finset.univ.filter fun b =>
    ∃ z u, ¬ Near z ∧ u ∈ A ∧ parentBlock ℓ.side u = b ∧ b ∈ X ∧ _root_.YangMills.Construction.TorusFields.supDist z b ≤ 4 * r / 65536 + 1
  obtain ⟨B, hBA, hsep, hBcov⟩ := exists_separated_net (3 * r') A₀
  have hlen : excessLength ℓ r' X V ≤ (Bd ∪ B).card := by
    refine excessLength_le_card ℓ r' X V _ fun y hy => ?_
    have hyY : y ∈ Y' :=
      match Finset.mem_biUnion.mp hy with | ⟨Xc, hXc, hyXc⟩ => subset_of_mem_chainComponents (hP hXc) hyXc
    obtain ⟨z, hzZ, hyz⟩ := (mem_thickening _ _ _).mp hyY
    have hzX : z ∈ X := hclosed hy (hZY hzZ) (chainConnected_of_supDist_le hyY (hZY hzZ) (by omega))
    by_cases hn : Near z
    · rcases hn with ⟨l, hl, hlX, hd⟩ | ⟨b, hb, hd⟩
      · refine Or.inl ⟨l, hl, hlX, ?_⟩
        have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle y z (lumpCenter l); omega
      · refine Or.inr ((mem_thickening _ _ _).mpr ⟨b, Finset.mem_union_left _ hb, ?_⟩)
        have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle y z b; omega
    · obtain ⟨u, hu, hzb⟩ := attached_near_stored r bad Yt C hLbig hzZ
      have hbX := hclosed hzX (hZY (hAZ u hu)) (chainConnected_of_supDist_le (hZY hzZ) (hZY (hAZ u hu)) (by omega))
      have hmem : parentBlock ℓ.side u ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, u, hn, hu, rfl, hbX, hzb⟩
      obtain ⟨b, hb, hbd⟩ := hBcov _ hmem
      refine Or.inr ((mem_thickening _ _ _).mpr ⟨b, Finset.mem_union_right _ hb, ?_⟩)
      have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle y z b
      have h2 := _root_.YangMills.Construction.TorusFields.supDist_triangle z (parentBlock ℓ.side u) b; omega
  have hpick (b) (hb : b ∈ B) : ∃ u z, ¬ Near z ∧ u ∈ A ∧ parentBlock ℓ.side u = b ∧ b ∈ X ∧
      _root_.YangMills.Construction.TorusFields.supDist z b ≤ 4 * r / 65536 + 1 :=
    match (Finset.mem_filter.mp (hBA hb)).2 with | ⟨z, u, h⟩ => ⟨u, z, h⟩
  choose! u zz hn huA hub hbX hzb using hpick
  have hUK : U ⊆ K := KeptRegion.componentsWithin_subset
  let H := (torusHotLumps ℓ W).filter (· ⊆ K)
  obtain ⟨M, hMc, hMcov⟩ := ClusterExpansionOfAStep.exists_cover_of_lumps ℓ r U W
  have hMcard : M.card ≤ H.card + excessLength ℓ r U W := by
    refine hMc.trans (Nat.add_le_add_right (Finset.card_le_card (fun l hl => ?_)) _)
    obtain ⟨hl, hsub⟩ := Finset.mem_filter.mp hl; exact Finset.mem_filter.mpr ⟨hl, hsub.trans hUK⟩
  have hfar' (b) (hb : b ∈ B) := hfar _ _ (hn b hb) (huA b hb)
    (by rw [hub b hb]; exact hbX b hb) (by rw [hub b hb]; exact hzb b hb)
  have hcover (b) (hb : b ∈ B) (p) (hj : ChainConnected (10 * r) G (u b) p)
      (hd : TorusFields.supDist (u b) p < 20 * r) : p ∈ thickening (4 * r) M := by
    obtain ⟨hpC, hpb, hpA, hpX⟩ := hfar' b hb p hj hd
    have hpYt : p ∈ Yt := by
      rcases Finset.mem_union.mp (hAG hpA) with h1 | h1
      · exact (Finset.mem_union.mp h1).elim (fun h2 => absurd h2 hpb) id
      · exact absurd h1 hpC
    refine hMcov (KeptRegion.mem_componentsWithin_of_closed (L := ℓ.side) hpYt
      (show p ∈ K from Finset.mem_inter.mpr ⟨hpA, mem_sitesInBlocks.mpr hpX⟩) ?_)
    intro a ha w hw haw; obtain ⟨haA, haX⟩ := Finset.mem_inter.mp ha
    have hwG : w ∈ G := Finset.mem_union_left _ (Finset.mem_union_right _ hw)
    obtain ⟨hwA, hwJ⟩ := hchain a haA w (chainConnected_of_supDist_le (hAG haA) hwG (by omega))
    exact Finset.mem_inter.mpr ⟨hwA, mem_sitesInBlocks.mpr (hclosed (mem_sitesInBlocks.mp haX) (hZY (hAZ w hwA)) hwJ)⟩
  -- Each separated block pays for two distinct centres of the fine cover.
  let near (b) := M.filter fun a => TorusFields.supDist (u b) a ≤ 24 * r
  have htwo (b) (hb : b ∈ B) : 2 ≤ (near b).card := by
    obtain ⟨v, hv, hj⟩ := attached_path_to_core r bad Yt C (huA b hb)
    have hlong : 20 * r ≤ TorusFields.supDist (u b) v := le_of_not_gt fun hd => (hfar' b hb v hj hd).1 hv
    obtain ⟨p, hp, hlo, hhi⟩ := exists_chainConnected_supDist_mem_Ico (by omega) hj (9 * r) (by omega)
    obtain ⟨a, ha, hua⟩ := (mem_thickening _ _ _).mp
      (hcover b hb (u b) Relation.ReflTransGen.refl (by rw [TorusFields.supDist_self]; omega))
    obtain ⟨d, hd, hpd⟩ := (mem_thickening _ _ _).mp (hcover b hb p hp (by omega))
    have hud := TorusFields.supDist_triangle (u b) p d
    refine Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩,
      d, Finset.mem_filter.mpr ⟨hd, by omega⟩, fun he => ?_⟩
    rw [← he] at hpd
    have ht := TorusFields.supDist_triangle_right (u b) a p; omega
  have hdis : (B : Set _).PairwiseDisjoint near := by
    intro b hb d hd hne; refine Finset.disjoint_left.mpr fun a ha ha' => ?_
    have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp ha').2
    have ht := TorusFields.supDist_triangle_right (u b) a (u d)
    have hdv := hdiv (TorusFields.supDist (u b) (u d))
    have hbl := TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side (u b) (u d); rw [hub b hb, hub d hd] at hbl
    have := hsep b hb d hd hne; omega
  have hcount : B.card * 2 ≤ M.card := calc
    _ = ∑ _b ∈ B, 2 := by simp
    _ ≤ ∑ b ∈ B, (near b).card := Finset.sum_le_sum htwo
    _ = (B.biUnion near).card := (Finset.card_biUnion hdis).symm
    _ ≤ M.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have h1 : (excessLength ℓ r' X V : ℝ) ≤ (Bd.card : ℝ) + B.card := by
    exact_mod_cast hlen.trans (Finset.card_union_le _ _)
  have h2 : (B.card : ℝ) * 2 ≤ (H.card : ℝ) + excessLength ℓ r U W := by exact_mod_cast hcount.trans hMcard
  change (excessLength ℓ r' X V : ℝ) ≤ (Bd.card : ℝ) + 1 / 2 * ((H.card : ℝ) + excessLength ℓ r U W)
  linarith only [h1, h2]
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusLumps TorusFields BlockAverages
theorem classExponentLePrice_holds : ClassExponentLePrice := by
  intro ℓ cE CE hfit hask x x' hx hxx n _ hLn V W bad Yt P hP
  obtain ⟨hx1, hx2, hr1, hr2⟩ := hask.coupling_shift x x' hx hxx
  have hy1 : (1 : ℝ) ≤ ℓ.y₁ := hfit.y₁_ge; have hx0 : 0 < x := by linarith
  have hxge1 : 1 ≤ x := by linarith
  have hmono : clusterRange ℓ.y₁ ≤ clusterRange x := by
    exact Nat.ceil_mono (Real.rpow_le_rpow (by linarith) hx (by norm_num))
  have hr0 : 2 ^ 16 + 1 ≤ clusterRange x := le_trans hask.range_ge hmono
  have hr' : 2 ^ 16 ≤ clusterRange x' := by omega
  have hrone : 1 ≤ clusterRange x := le_trans (by norm_num) hr0
  have hL := imageUnionLengthBound_holds ℓ hfit (clusterRange x) (clusterRange x') hrone hr1 hr' n hLn V W bad Yt P hP
  have hN := nearSites_le ℓ (clusterRange x') (P.biUnion id) V (by omega)
  have hσ : 0 < ℓ.threshold ^ 2 := by have := hfit.σ_pos; positivity
  have hκ := hfit.κ_pos; have hκ₁ := hfit.κ₁_pos
  have hcE := hask.cE_pos; obtain ⟨hch0, hchκ, hch1⟩ := classSumRate_bounds hcE hκ hκ₁ hσ
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hxge1
  have hrr : (clusterRange x' : ℝ) ≤ 2 * (clusterRange x : ℝ) := by
    exact_mod_cast (show clusterRange x' ≤ 2 * clusterRange x by omega)
  have hNreal : ((nearSites (clusterRange x') (P.biUnion id)).card : ℝ) ≤
      (10 * (clusterRange x' : ℝ)) ^ 4 * ((((torusHotLumps ℓ V).filter (· ⊆ P.biUnion id)).card : ℝ) +
        (excessLength ℓ (clusterRange x') (P.biUnion id) V : ℝ)) := by
    exact_mod_cast hN
  have hA0 : (0 : ℝ) ≤ (((torusHotLumps ℓ V).filter (· ⊆ P.biUnion id)).card : ℝ) := Nat.cast_nonneg _
  have hν0 : (0 : ℝ) ≤ (excessLength ℓ (clusterRange x') (P.biUnion id) V : ℝ) := Nat.cast_nonneg _
  have hQ := nearSitesCost_arith hask.CE_nonneg (Nat.cast_nonneg (clusterRange x)) (Nat.cast_nonneg
    (clusterRange x')) hrr hlog hNreal (add_nonneg hA0 hν0) (hask.log_bound x hx) (hask.root_le_rate x hx)
  exact classExponent_arith hκ hκ₁ hσ hcE hask.κ₁_le hask.κ₁_le_cE hchκ hch1 hch0 hx0 hx1 hA0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hν0 hL hQ
end YangMills.Construction.ClusterExpansionOfAStep
noncomputable section
namespace YangMills.Construction.ClusterCounting
open TorusFields TorusLumps
section Walks
variable {V : Type} [DecidableEq V] (nb : V → Finset V)
/-- Sets visited by a walk starting at x. Counting only its range suffices
both for covering a cluster and for bounding its diameter. -/
def walks : ℕ → V → Finset (Finset V)
  | 0, x => {{x}}
  | k + 1, x => (nb x).biUnion fun v => (walks k v).image (insert x)
theorem card_walks_le (Δ : ℕ) (h : ∀ v, (nb v).card ≤ Δ) (k : ℕ) (x : V) : (walks nb k x).card ≤ Δ ^ k := by
  induction k generalizing x with
  | zero => simp [walks]
  | succ k ih =>
    rw [walks, pow_succ']
    exact (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => Finset.card_image_le.trans (ih v)).trans
      (Nat.mul_le_mul_right _ (h x))
variable {nb} {k : ℕ} {x : V} {A : Finset V}
theorem walk_step {v : V} (h : v ∈ nb x) (hw : A ∈ walks nb k v) : insert x A ∈ walks nb (k + 1) x := by
  rw [walks]; exact Finset.mem_biUnion.mpr ⟨v, h, Finset.mem_image_of_mem _ hw⟩
theorem walk_range (hw : A ∈ walks nb k x) : x ∈ A ∧ A.card ≤ k + 1 := by
  induction k generalizing x A with
  | zero => simp [walks] at hw; simp [hw]
  | succ k ih =>
    rw [walks] at hw; obtain ⟨v, _, h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_insert_self _ _, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih hb).2)⟩
theorem walk_detour (hsym : ∀ a b, b ∈ nb a → a ∈ nb b) {u v : V} (hv : v ∈ nb u)
    (hw : A ∈ walks nb k x) (hu : u ∈ A) : insert v A ∈ walks nb (k + 2) x := by
  induction k generalizing x A with
  | zero =>
    simp [walks] at hw; subst A; obtain rfl : u = x := by simpa using hu
    simpa using walk_step hv (walk_step (hsym _ _ hv) (show {u} ∈ walks nb 0 u by simp [walks]))
  | succ k ih =>
    by_cases he : u = x
    · subst x
      simpa only [Finset.insert_comm u v, Finset.insert_eq_of_mem hu] using walk_step hv (walk_step (hsym _ _ hv) hw)
    rw [walks] at hw; obtain ⟨w, hstep, h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.insert_comm]; exact walk_step hstep (ih hb ((Finset.mem_insert.mp hu).resolve_left he))
def StepWithin (nb : V → Finset V) (S : Finset V) (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ b ∈ nb a
theorem exists_step_out_of {S A : Finset V} {a y : V} (ha : a ∈ A) (hy : y ∉ A)
    (h : Relation.ReflTransGen (StepWithin nb S) a y) : ∃ u ∈ A, ∃ v, v ∉ A ∧ StepWithin nb S u v := by
  induction h with
  | refl => exact absurd ha hy
  | @tail b c _ hbc ih =>
    if hb : b ∈ A then exact ⟨b, hb, c, hy, hbc⟩ else exact ih hb
theorem exists_walk_covering (hrefl : ∀ a, a ∈ nb a) (hsym : ∀ a b, b ∈ nb a → a ∈ nb b) {x : V} {S : Finset V}
    (hx : x ∈ S) (hc : ∀ y ∈ S, Relation.ReflTransGen (StepWithin nb S) x y) {m : ℕ} (hm : S.card ≤ m + 1) :
    S ∈ walks nb (2 * m) x := by
  have key (k : ℕ) : ∃ A ∈ walks nb (2 * k) x, A ⊆ S ∧ (k + 1 ≤ A.card ∨ A = S) := by
    induction k with
    | zero => exact ⟨{x}, by simp [walks], by simpa using hx, Or.inl (by simp)⟩
    | succ k ih =>
      obtain ⟨A, hw, hAS, hAc⟩ := ih; have hxA := (walk_range hw).1
      rw [Nat.mul_succ]; by_cases he : A = S
      · refine ⟨A, ?_, hAS, Or.inr he⟩
        simpa only [Finset.insert_eq_of_mem hxA] using walk_detour hsym (hrefl x) hw hxA
      obtain ⟨y, hyS, hyA⟩ := Finset.exists_of_ssubset (show A ⊂ S from ⟨hAS, fun h => he (Finset.Subset.antisymm hAS h)⟩)
      obtain ⟨u, huA, v, hvA, _, hvS, hv⟩ := exists_step_out_of hxA hyA (hc y hyS)
      refine ⟨insert v A, walk_detour hsym hv hw huA, Finset.insert_subset hvS hAS, Or.inl ?_⟩
      rw [Finset.card_insert_of_notMem hvA]; exact Nat.succ_le_succ (hAc.resolve_right he)
  obtain ⟨A, hw, hAS, hAc⟩ := key m
  exact (hAc.elim (fun h => Finset.eq_of_subset_of_card_le hAS (hm.trans h)) id) ▸ hw
end Walks
variable {N : ℕ} [NeZero N] in
theorem supDist_le_of_mem_walk {D k : ℕ} {x : TorusSite N} {A : Finset (TorusSite N)} (hw : A ∈
    walks (fun v => thickening D {v}) k x) {z : TorusSite N} (hz : z ∈ A) : TorusFields.supDist x z ≤ k * D := by
  induction k generalizing x A with
  | zero => simp [walks] at hw; simp [hw] at hz; simp [hz, TorusFields.supDist_self]
  | succ k ih =>
    rw [walks] at hw; obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp hz with rfl | hzB
    · simp [TorusFields.supDist_self]
    obtain ⟨c, hc, hd⟩ := (mem_thickening D {x} v).1 hv; obtain rfl : c = x := by simpa using hc
    rw [Nat.succ_mul, add_comm]
    exact (TorusFields.supDist_triangle_left c v z).trans (Nat.add_le_add hd (ih hb hzB))
section Clusters
open scoped Classical
variable {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]
theorem exists_cover_centres (hodd : Odd L) (r : ℕ) (hL : L ≤ 4 * r) (θ : ClusterSupport L n) :
    ∃ C : Finset (TorusSite (n * L)), C.card ≤ supportUnitCount L r θ ∧ clusterSupportSites L θ ⊆ thickening (4 * r) C ∧
      ∀ c ∈ C, ∃ s ∈ clusterSupportSites L θ, _root_.YangMills.Construction.TorusFields.supDist c s ≤ 4 * r := by
  obtain ⟨C₁, hC₁, hcov⟩ := ClusterExpansionOfAStep.exists_cover_card_eq_ballCoverNumber (4 * r) θ.2
  let C₂ := (θ.1.image fun b => parentBlock L b.1).image (TorusBlocks.blockCentreSite L)
  refine ⟨(C₁ ∪ C₂).filter fun c => ∃ s ∈ clusterSupportSites L θ, _root_.YangMills.Construction.TorusFields.supDist c s ≤ 4 * r, ?_, ?_, ?_⟩
  · calc _ ≤ (C₁ ∪ C₂).card := Finset.card_filter_le _ _
      _ ≤ C₁.card + C₂.card := Finset.card_union_le _ _
      _ ≤ ballCoverNumber (4 * r) θ.2 + badBlockCount L θ := by
          refine Nat.add_le_add (le_of_eq hC₁) Finset.card_image_le
      _ = supportUnitCount L r θ := by simp [supportUnitCount, add_comm]
  · intro z hz
    obtain ⟨c, hc, hd⟩ : ∃ c ∈ C₁ ∪ C₂, _root_.YangMills.Construction.TorusFields.supDist z c ≤ 4 * r := by
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        refine ⟨TorusBlocks.blockCentreSite L (parentBlock L b.1), Finset.mem_union_right _ ?_, ?_⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)
        · exact (BlockPlaces.sameParent_supDist_le (TorusBlocks.parentBlock_blockCentreSite hodd (parentBlock L b.1)).symm).trans hL
      · obtain ⟨c, hc, hd⟩ := (mem_thickening _ _ _).1 (hcov h); exact ⟨c, Finset.mem_union_left _ hc, hd⟩
    refine (mem_thickening _ _ _).2 ⟨c, Finset.mem_filter.mpr ⟨hc, z, hz, ?_⟩, hd⟩
    rwa [_root_.YangMills.Construction.TorusFields.supDist_comm]
  · exact fun c hc => (Finset.mem_filter.mp hc).2
def supBall {N : ℕ} [NeZero N] (D : ℕ) (v : TorusSite N) : Finset (TorusSite N) := thickening D {v}
theorem mem_supBall {N : ℕ} [NeZero N] {D : ℕ} {v z : TorusSite N} : z ∈ supBall D v ↔ _root_.YangMills.Construction.TorusFields.supDist z v ≤ D := by
  simp [supBall, mem_thickening]
/-- A fine cover controls both the core and the larger five-range neighbourhood. -/
theorem blocks_of_cover {C X : Finset (TorusSite (n * L))} {d r : ℕ} (hcov : X ⊆ thickening r C) :
    (Finset.univ.filter fun Y : TorusSite n => (sitesInBlocks L {Y} ∩ thickening d X).Nonempty) ⊆
      (thickening (d + r) C).image (parentBlock L) := fun {Y} hY => by
  obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hY).2
  obtain ⟨hY', hq'⟩ := Finset.mem_inter.mp hq
  obtain ⟨z, hz, hqz⟩ := (mem_thickening _ _ _).mp hq'
  obtain ⟨c, hc, hzc⟩ := (mem_thickening _ _ _).mp (hcov hz)
  exact Finset.mem_image.mpr ⟨q, (mem_thickening _ _ _).mpr
    ⟨c, hc, (supDist_triangle q z c).trans (Nat.add_le_add hqz hzc)⟩, by simpa [sitesInBlocks] using hY'⟩
theorem nearBlocks_card_le_units {r : ℕ} (hodd : Odd L) (hL : L ≤ r) (θ : ClusterSupport L n) :
    (StepSettings.blocksNear L r (clusterSupportSites L θ)).card ≤ (29 * r) ^ 4 * supportUnitCount L r θ := by
  obtain ⟨C, hcard, hcov, -⟩ := exists_cover_centres hodd r (by omega) θ
  rw [Nat.mul_comm ((29 * r) ^ 4)]; have := hodd.pos
  exact (Finset.card_le_card (blocks_of_cover (d := 5 * r) hcov)).trans (Finset.card_image_le.trans
    ((TorusBalls.card_thickening_finset_le _ _).trans (Nat.mul_le_mul hcard (Nat.pow_le_pow_left (by omega) 4))))
def supportPairs (Nn : Finset (TorusSite (n * L))) : Finset (ClusterSupport L n) :=
  (Nn ×ˢ (Finset.univ : Finset (Fin 4))).powerset ×ˢ Nn.powerset
omit [NeZero n] [NeZero L] in
theorem card_supportPairs (Nn : Finset (TorusSite (n * L))) :
    (supportPairs (n := n) (L := L) Nn).card = 2 ^ (5 * Nn.card) := by
  simp only [supportPairs, Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add]; congr 1; ring
def walkFamily (x₀ : TorusSite (n * L)) (r u : ℕ) : Finset (ClusterSupport L n) :=
  (walks (supBall (18 * r)) (2 * u) x₀).biUnion fun l => supportPairs (thickening (4 * r) l)
theorem card_walkFamily_le (x₀ : TorusSite (n * L)) (r u : ℕ) : (walkFamily x₀ r u).card ≤
    ((2 * (18 * r) + 1) ^ 4) ^ (2 * u) * 2 ^ (5 * ((2 * u + 1) * (2 * (4 * r) + 1) ^ 4)) := by
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (card_walks_le _ _ (fun v => TorusBalls.card_thickening_singleton_le _ v) _ _))
  rw [card_supportPairs]; refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_)
  exact (TorusBalls.card_thickening_finset_le _ _).trans (Nat.mul_le_mul_right _ ((walk_range hl).2))
theorem cluster_walk_data {r : ℕ} (hodd : Odd L) (hL : L ≤ r) (hL' : 88 ≤ L) {θ : ClusterSupport L n} {Y : TorusSite n}
    {x₀ : TorusSite (n * L)} (hx₀ : parentBlock L x₀ = Y) (hθ : IsClusterSupport L r θ)
    (hY : Y ∈ supportCore L r θ) : 1 ≤ supportUnitCount L r θ ∧ θ ∈ walkFamily x₀ r (supportUnitCount L r θ) ∧
    (supportCore L r θ).card ≤ supportUnitCount L r θ * (16 * r + 1) ^ 4 ∧
    siteDiameter (supportCore L r θ) ≤ r * supportUnitCount L r θ + 1 := by
  obtain ⟨C, hCc, hcov, hC⟩ := exists_cover_centres hodd r (by omega) θ
  set u := supportUnitCount L r θ with hu
  have hu1 : 1 ≤ u := by
    obtain ⟨s, hs⟩ := hθ.1; obtain ⟨c, hc, _⟩ := (mem_thickening _ _ _).1 (hcov hs)
    exact (Finset.card_pos.mpr ⟨c, hc⟩).trans_le hCc
  obtain ⟨x, hxY, s₀, hs₀, hxs⟩ := ClusterExpansionOfAStep.mem_coreBlocks_iff_exists.mp hY
  have hx₀x : _root_.YangMills.Construction.TorusFields.supDist x₀ x ≤ r := (BlockPlaces.sameParent_supDist_le (hx₀.trans hxY.symm)).trans hL
  set S := insert x₀ C with hS
  have hxS : x₀ ∈ S := Finset.mem_insert_self _ _
  have hCS : ∀ c ∈ C, c ∈ S := fun c hc => Finset.mem_insert_of_mem hc
  have hstep (s) (hs : s ∈ clusterSupportSites L θ) (hj : ChainConnected (10 * r) (clusterSupportSites L θ) s₀ s) :
      ∀ c ∈ C, _root_.YangMills.Construction.TorusFields.supDist s c ≤ 4 * r → Relation.ReflTransGen (StepWithin (supBall (18 * r)) S) x₀ c := by
    induction hj with
    | refl =>
      refine @fun c hc hd => Relation.ReflTransGen.single ⟨hxS, hCS c hc, mem_supBall.2 ?_⟩
      have h1 := TorusFields.supDist_triangle_left c s₀ x₀
      have h2 := _root_.YangMills.Construction.TorusFields.supDist_triangle s₀ x x₀
      rw [_root_.YangMills.Construction.TorusFields.supDist_comm s₀ x, _root_.YangMills.Construction.TorusFields.supDist_comm x x₀] at h2
      omega
    | @tail b z hb hbz ih =>
      intro c hc hd; obtain ⟨hbs, hzs, hbzd⟩ := hbz
      obtain ⟨c', hc', hd'⟩ := (mem_thickening _ _ _).1 (hcov hbs)
      refine (ih hbs c' hc' hd').tail ⟨hCS c' hc', hCS c hc, mem_supBall.2 ?_⟩
      have h1 := TorusFields.supDist_triangle_left c z c'
      have h2 := TorusFields.supDist_triangle_left z b c'; omega
  have hconn (y) (hy : y ∈ S) : Relation.ReflTransGen (StepWithin (supBall (18 * r)) S) x₀ y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · obtain ⟨s, hs, hd⟩ := hC y hy
      exact hstep s hs (hθ.2 _ hs₀ _ hs) y hy (by rwa [_root_.YangMills.Construction.TorusFields.supDist_comm])
  have hSc : S.card ≤ u + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hw := exists_walk_covering (nb := supBall (18 * r))
    (fun a => mem_supBall.2 (by simp [_root_.YangMills.Construction.TorusFields.supDist_self]))
    (fun a b h => mem_supBall.2 (by rw [_root_.YangMills.Construction.TorusFields.supDist_comm]; exact mem_supBall.1 h)) hxS hconn hSc
  have hdist (c) (hc : c ∈ C) : _root_.YangMills.Construction.TorusFields.supDist x₀ c ≤ 2 * u * (18 * r) := by
    exact ClusterCounting.supDist_le_of_mem_walk (D := 18 * r) (x := x₀) hw (hCS c hc)
  have hsub : supportCore L r θ ⊆ (thickening (4 * r + 4 * r) C).image (parentBlock L) := blocks_of_cover hcov
  refine ⟨hu1, ?_, ?_, ?_⟩
  · have hcover : clusterSupportSites L θ ⊆ thickening (4 * r) S := fun {z} hz' => by
      obtain ⟨c, hc, hd⟩ := (mem_thickening _ _ _).1 (hcov hz'); exact (mem_thickening _ _ _).2 ⟨c, hCS c hc, hd⟩
    refine Finset.mem_biUnion.mpr ⟨S, hw, ?_⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩ <;> intro b hb
    · exact Finset.mem_product.mpr ⟨hcover (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)), Finset.mem_univ _⟩
    · exact hcover (Finset.mem_union_right _ hb)
  · exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((TorusBalls.card_thickening_finset_le _ _).trans (Nat.mul_le_mul hCc (Nat.pow_le_pow_left (by omega) 4))))
  · have hfar (y) (hy : y ∈ supportCore L r θ) : ∃ x', parentBlock L x' = y ∧
        _root_.YangMills.Construction.TorusFields.supDist x₀ x' ≤ 2 * u * (18 * r) + 8 * r := by
      obtain ⟨x', hx', he⟩ := Finset.mem_image.mp (hsub hy)
      obtain ⟨c, hc, hd⟩ := (mem_thickening _ _ _).1 hx'
      refine ⟨x', he, ?_⟩; have h1 := TorusFields.supDist_triangle_right x₀ c x'
      have h3 := hdist c hc; omega
    refine Finset.sup_le fun y hy => Finset.sup_le fun y' hy' => ?_
    obtain ⟨x₁, rfl, h₁⟩ := hfar y hy; obtain ⟨x₂, rfl, h₂⟩ := hfar y' hy'
    refine (TorusBalls.supDist_parentBlock_le_div_add_one L x₁ x₂).trans ?_
    have h3 : _root_.YangMills.Construction.TorusFields.supDist x₁ x₂ ≤ 88 * (r * u) := by
      nlinarith [TorusFields.supDist_triangle_left x₁ x₀ x₂, (Nat.le_mul_of_pos_right _ hu1 : r ≤ r * u)]
    suffices h6 : _root_.YangMills.Construction.TorusFields.supDist x₁ x₂ / L ≤ r * u by omega
    · apply Nat.div_le_of_le_mul; exact h3.trans (Nat.mul_le_mul_right _ hL')
end Clusters
-- Numbers
theorem walk_count_mul_weight_le (c x rt : ℝ) (r u : ℕ) (hr : 1 ≤ r) (hrt : 0 < rt) (hu : 1 ≤ u)
    (hfl : (2 ^ 16 + 2 ^ 7 * rt) * (r : ℝ) ^ 4 ≤ c * x) :
    ((((2 * (18 * r) + 1) ^ 4) ^ (2 * u) * 2 ^ (5 * ((2 * u + 1) * (2 * (4 * r) + 1) ^ 4)) : ℕ) : ℝ) *
        (Real.exp (-(16 * c * x * (u : ℝ))) * ((u * (16 * r + 1) ^ 4 : ℕ) : ℝ) ^ 4 *
          Real.exp (2 * rt * ((r * u + 1 : ℕ) : ℝ))) ≤ Real.exp (-(14 * c * x * (u : ℝ))) := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : (1 : ℝ) ≤ u := by exact_mod_cast hu
  set R : ℝ := (r : ℝ) with hRdef
  set T : ℝ := (u : ℝ) with hTdef
  -- Bound the walk count, choice of supports and volume factor at once.
  have hwalk := Real.add_one_le_exp (2 * (18 * R))
  have hsupp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hvol := Real.add_one_le_exp (16 * R)
  have hsize : T ≤ Real.exp T := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp T)
  push_cast
  refine le_trans (b :=
    (Real.exp (2 * (18 * R)) ^ 4) ^ (2 * u) * Real.exp 1 ^ (5 * ((2 * u + 1) * (2 * (4 * r) + 1) ^ 4)) *
      (Real.exp (-(16 * c * x * T)) * (Real.exp T * Real.exp (16 * R) ^ 4) ^ 4 * Real.exp (2 * rt * (R * T + 1)))) ?_ ?_
  · gcongr
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; push_cast
  have hR4 : R ≤ R ^ 4 := le_of_eq_of_le (b := R ^ 1) ((pow_one R).symm) (pow_le_pow_right₀ hR (by norm_num))
  have hB : (2 * (4 * R) + 1) ^ 4 ≤ 6561 * R ^ 4 := by
    exact le_of_le_of_eq (b := (9 * R) ^ 4) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by ring)
  have hTR : T * R ≤ T * R ^ 4 := mul_le_mul_of_nonneg_left hR4 (by linarith)
  have hT4 : T ≤ T * R ^ 4 := by nlinarith
  have hR4T : R ≤ T * R ^ 4 := by nlinarith
  have e1 : 5 * ((2 * T + 1) * (2 * (4 * R) + 1) ^ 4) ≤ 15 * T * (6561 * R ^ 4) := by
    have h1 : 5 * (2 * T + 1) ≤ 15 * T := by linarith
    calc 5 * ((2 * T + 1) * (2 * (4 * R) + 1) ^ 4) = 5 * (2 * T + 1) * (2 * (4 * R) + 1) ^ 4 := by ring
      _ ≤ 15 * T * (6561 * R ^ 4) := mul_le_mul h1 hB (by positivity) (by positivity)
  have e2 : 2 * rt * (R * T + 1) ≤ 4 * rt * (T * R ^ 4) := by
    nlinarith [(show R * T + 1 ≤ 2 * (T * R ^ 4) by nlinarith)]
  have e3 : T * ((2 ^ 16 + 2 ^ 7 * rt) * R ^ 4) ≤ T * (c * x) := mul_le_mul_of_nonneg_left hfl (by linarith)
  nlinarith [(show 0 ≤ rt * (T * R ^ 4) by positivity)]
theorem sum_geometric_succ_le (q : ℝ) (h0 : 0 ≤ q) (h1 : 2 * q ≤ 1) (U : ℕ) :
    ∑ v ∈ Finset.range U, q ^ (v + 1) ≤ 2 * q := by
  simp only [pow_succ, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (sum_geometric_two_le U)) h0
  exact Finset.sum_le_sum fun v _ => pow_le_pow_left₀ h0 (by linarith) v
theorem clusterSumBound_holds : ClusterSumBound := by
  intro ℓ c hfit hc hfl x hx n _ Y
  classical
  obtain ⟨hLr, hnum⟩ := hfl x hx
  set r := clusterRange x with hrdef; have hL16 : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  have hL' : 88 ≤ ℓ.side := by norm_num at hL16; omega
  have hr1 : 1 ≤ r := by omega
  have hrt := hfit.rt_pos
  have hcx : 1 ≤ c * x := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hr1)
    nlinarith [(show 0 ≤ 2 ^ 7 * ℓ.rt by positivity)]
  let x₀ := TorusBlocks.blockCentreSite ℓ.side Y
  have hx₀ : parentBlock ℓ.side x₀ = Y := TorusBlocks.parentBlock_blockCentreSite hfit.L_odd Y
  have hmem : ∀ θ ∈ supportsAtBlock ℓ.side r Y, IsClusterSupport ℓ.side r θ ∧ Y ∈ supportCore ℓ.side r θ :=
    fun θ hθ => (Finset.mem_filter.mp hθ).2
  set q := Real.exp (-(14 * c * x)) with hq; have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hbig (a : ℝ) (ha : 1 ≤ a) : 2 * Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact (by linarith : 2 ≤ a + 1).trans (Real.add_one_le_exp a)
  have hq1 : 2 * q ≤ 1 := hbig (14 * c * x) (by linarith)
  let U := (supportsAtBlock ℓ.side r Y).sup (fun θ => supportUnitCount ℓ.side r θ - 1) + 1
  have hmaps (θ) (hθ : θ ∈ supportsAtBlock ℓ.side r Y) : supportUnitCount ℓ.side r θ - 1 ∈ Finset.range U :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun θ => supportUnitCount ℓ.side r θ - 1) hθ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine le_trans ?_ ((sum_geometric_succ_le q hq0 hq1 U).trans ?_)
  · refine Finset.sum_le_sum fun v _ => ?_
    set b : ℝ := Real.exp (-(16 * c * x * ((v + 1 : ℕ) : ℝ))) * (((v + 1) * (16 * r + 1) ^ 4 : ℕ) : ℝ) ^ 4 *
      Real.exp (2 * ℓ.rt * ((r * (v + 1) + 1 : ℕ) : ℝ)) with hb
    have hb0 : 0 ≤ b := by positivity
    have hone (θ) (hθ : θ ∈ (supportsAtBlock ℓ.side r Y).filter (fun θ => supportUnitCount ℓ.side r θ - 1 = v)) :
        θ ∈ walkFamily x₀ r (v + 1) ∧ clusterWeight ℓ.side c x r θ * ((supportCore ℓ.side r θ).card : ℝ) ^ 4 *
          Real.exp (2 * ℓ.rt * (siteDiameter (supportCore ℓ.side r θ) : ℝ)) ≤ b := by
      obtain ⟨hθX, hv⟩ := Finset.mem_filter.mp hθ
      obtain ⟨hcl, hY⟩ := hmem θ hθX
      obtain ⟨h1, hfam, hcard, hdiam⟩ := cluster_walk_data hfit.L_odd hLr hL' hx₀ hcl hY
      have hu : supportUnitCount ℓ.side r θ = v + 1 := by omega
      rw [hu] at hcard hdiam hfam; refine ⟨hfam, ?_⟩; simp only [clusterWeight, hu, hb]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) 4)
          (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdiam) (by linarith)))
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) 4))
    have hsub : (supportsAtBlock ℓ.side r Y).filter (fun θ => supportUnitCount ℓ.side r θ - 1 = v) ⊆
        walkFamily x₀ r (v + 1) := fun θ hθ => (hone θ hθ).1
    have hcard := (Finset.card_le_card hsub).trans (card_walkFamily_le x₀ r (v + 1))
    refine (Finset.sum_le_card_nsmul _ _ b fun θ hθ => (hone θ hθ).2).trans ?_
    rw [nsmul_eq_mul]; refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb0).trans ?_
    refine (walk_count_mul_weight_le c x ℓ.rt r (v + 1) hr1 hrt (by omega) hnum).trans_eq ?_
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  rw [hq, show -(14 * c * x) = -(8 * c * x) + -(6 * (c * x)) by ring, Real.exp_add, mul_left_comm (2 : ℝ)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hbig _ (by linarith))
end YangMills.Construction.ClusterCounting
end
