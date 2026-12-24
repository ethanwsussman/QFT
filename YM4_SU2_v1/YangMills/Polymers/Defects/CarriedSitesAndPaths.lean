import YangMills.Polymers.Defects.LegsAndMeansProof
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.HoleFilling
open BlockAverages LumpContours Holes HoleSavings
namespace AwayFromBadCells
theorem mem_cutBelow {i j : ℕ} {X : Finset (F.Site j)} {z : F.Site i} :
    z ∈ cutBelow i X ↔ ∃ x ∈ X, z ∈ sitesBelow i x := Finset.mem_biUnion
theorem sum_biUnion_le_sum_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  have e : s.biUnion t = (s.sigma t).image (fun p => p.2) := by ext x; simp [Sigma.exists]
  rw [e, Finset.sum_sigma' s t (fun _ x => f x)]; exact Finset.sum_image_le_of_nonneg fun x _ => hf x
-- Below the truncation threshold even the entire sum is too small
-- for a single term to have been truncated.
theorem sum_sq_of_small_truncation {α : Type*} (P : Finset α) (f : α → ℝ) {c Λ E : ℝ} (hc : 0 < c)
    (hΛ : 0 ≤ Λ) (hle : c * ∑ p ∈ P, min (f p ^ 2) Λ ≤ E) (hsmall : E < c * Λ) : ∑ p ∈ P, f p ^ 2 ≤ 1 / c * E := by
  have hs : ∑ p ∈ P, min (f p ^ 2) Λ < Λ := lt_of_mul_lt_mul_left (hle.trans_lt hsmall) hc.le
  have hmin (p) (hp : p ∈ P) : min (f p ^ 2) Λ = f p ^ 2 := by
    have hpt : min (f p ^ 2) Λ < Λ := lt_of_le_of_lt (Finset.single_le_sum (f := fun q => min (f q ^ 2) Λ)
      (fun _ _ => le_min (sq_nonneg _) hΛ) hp) hs
    exact min_eq_left ((min_lt_iff.mp hpt).resolve_right (lt_irrefl Λ)).le
  rw [Finset.sum_congr rfl hmin] at hle; rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
-- Data
variable {a s θ : ℝ} {J₀ : ℕ} {g : LumpGrid F.blockSide} {D : HoleData F g a s θ J₀} {C CS : ℝ}
  {idx : Finset (Finset (F.Site F.depth)) → ℕ} {o : Finset (Finset (F.Site F.depth)) → F.Site F.depth}
  {U' : F.GaugeField 0} {P : Hole F → Finset (F.Site 0 × Fin 4 × Fin 4)}
theorem sum_plaquetteEnergy_filled_le (hL : Odd F.blockSide) (S : D.IsHoleFamily C idx o) (hCS : 0 ≤ CS)
    (X : FillingData (D.holesAt C idx o) CS (D.chain 0) U' P)
    (hpos : 0 < (topScaleIndex J₀ F.blockSide : ℝ) - J₀) {Y : Finset (F.Site F.depth)}
    (hY : Y ⊆ cutBelow F.depth (D.coreCells C 4)) : ∑ p ∈ cutPlaquettes (cutBelow 0 Y), plaquetteEnergy U' p ≤
      ∑ p ∈ cutPlaquettes (cutBelow 0 (Y \ lumpsNeighbourhood D.hotFineLumps)), plaquetteEnergy (D.chain 0) p +
        CS * (C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) * (D.componentsMeeting C idx o Y).card) := by
  have hn := CutAction.plaquetteEnergy_nonneg (F := F)
  rw [← Finset.sum_filter_add_sum_filter_not (cutPlaquettes (cutBelow 0 Y))
    (fun p => ∃ H ∈ D.holesAt C idx o, p ∈ P H), add_comm]
  refine add_le_add ?_ ?_
  · calc _ = ∑ p ∈ (cutPlaquettes (cutBelow 0 Y)).filter (fun p => ¬ ∃ H ∈ D.holesAt C idx o, p ∈ P H),
          plaquetteEnergy (D.chain 0) p := Finset.sum_congr rfl fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
          exact X.energy_eq_off_holes p (mem_cutPlaquettes.1 h1).2.1 fun H hH hpH => h2 ⟨H, hH, hpH⟩
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hn _ p
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp; obtain ⟨a1, a2, a3⟩ := mem_cutPlaquettes.1 h1
          have key (x) (hx : x ∈ plaquetteCorners p) : x ∈ cutBelow 0 (Y \ lumpsNeighbourhood D.hotFineLumps) := by
            obtain ⟨f, hf, hxf⟩ := mem_cutBelow.1 (a3 hx)
            refine mem_cutBelow.2 ⟨f, Finset.mem_sdiff.2 ⟨hf, fun hnf => ?_⟩, hxf⟩
            obtain ⟨H, hH, hin⟩ := S.covers _ (hY hf) hnf
            exact h2 ⟨H, hH, X.mem_of_meets_inner H hH p a2 ⟨x, hx, mem_cutBelow.2 ⟨f, hin, hxf⟩⟩⟩
          exact mem_cutPlaquettes.2 ⟨key _ (show p.1 ∈ plaquetteCorners p by simp [plaquetteCorners]), a2, key⟩
  · -- Charge all modified plaquettes in one component to its annulus budget.
    let Q (k : Finset (Finset (F.Site F.depth))) := (componentHoles J₀ D.hotFineLumps k (idx k) o).biUnion P
    have cost (k) (hk : k ∈ D.componentsAtCore C) :
        ∑ p ∈ Q k, plaquetteEnergy U' p ≤ CS * (C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀)) := by
      refine (sum_biUnion_le_sum_sum (componentHoles J₀ D.hotFineLumps k (idx k) o)
        P (plaquetteEnergy U') (hn U')).trans ?_
      calc _ ≤ ∑ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, CS * H.annulusEnergy (D.chain 0) :=
            Finset.sum_le_sum fun H hH => X.energy_le_annulus H (Finset.mem_biUnion.2 ⟨k, hk, hH⟩)
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).2 (S.annulus_energy_le k hk)) hCS
    calc _ ≤ ∑ p ∈ (D.componentsMeeting C idx o Y).biUnion Q, plaquetteEnergy U' p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hn _ p
          obtain ⟨h1, H, hH, hpH⟩ := Finset.mem_filter.1 hp; obtain ⟨k, hk, hHk⟩ := Finset.mem_biUnion.1 hH
          refine Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hk, H, hHk, ?_⟩, Finset.mem_biUnion.2 ⟨H, hHk, hpH⟩⟩
          obtain ⟨a1, a2, a3⟩ := mem_cutPlaquettes.1 h1; obtain ⟨f, hf, hxf⟩ := mem_cutBelow.1 a1
          obtain ⟨f', hf', hxf'⟩ := mem_cutBelow.1
            (X.corners_subset_outer H hH p hpH (show p.1 ∈ plaquetteCorners p by simp [plaquetteCorners]))
          have e := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow (Nat.zero_le _) (Nat.le_succ _) hL hxf hxf'
          subst e; exact ⟨f, Finset.mem_inter.2 ⟨hf', hf⟩⟩
      _ ≤ ∑ k ∈ D.componentsMeeting C idx o Y, ∑ p ∈ Q k, plaquetteEnergy U' p :=
          sum_biUnion_le_sum_sum _ Q _ (hn U')
      _ ≤ ∑ _k ∈ D.componentsMeeting C idx o Y, CS * (C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀)) :=
          Finset.sum_le_sum fun k hk => cost k (Finset.mem_filter.1 hk).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
theorem sum_blockFit_kept_le (hL : Odd F.blockSide) (S : D.IsHoleFamily C idx o) {Y : Finset (F.Site F.depth)}
    (hY : Y ⊆ cutBelow F.depth (D.coreCells C 4)) {G : Finset (F.Site F.depth)}
    (hG : G = cutBelow F.depth (D.coreCells C 4) \ holeSupport (D.holesAt C idx o))
    {i : ℕ} (hi : i + 1 ≤ F.depth) (f : F.Site (i + 1) × Fin 4 → ℝ) (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ cutBonds (cutBelow (i + 1) Y), (if c ∈ cutBonds (cutBelow (i + 1) G) then f c else 0) ≤
      ∑ c ∈ cutBonds (cutBelow (i + 1) (Y \ lumpsNeighbourhood D.hotFineLumps)), f c := by
  rw [Finset.sum_ite_mem]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hf c
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hc
  have key (z : F.Site (i + 1)) (hz : z ∈ cutBelow (i + 1) Y) (hz' : z ∈ cutBelow (i + 1) G) :
      z ∈ cutBelow (i + 1) (Y \ lumpsNeighbourhood D.hotFineLumps) := by
    obtain ⟨x, hx, hzx⟩ := mem_cutBelow.1 hz
    obtain ⟨x', hx', hzx'⟩ := mem_cutBelow.1 hz'
    have e := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow hi (Nat.le_succ _) hL hzx hzx'; subst e
    refine mem_cutBelow.2 ⟨x, Finset.mem_sdiff.2 ⟨hx, fun hn => ?_⟩, hzx⟩
    obtain ⟨H, hH, hin⟩ := S.covers _ (hY hx) hn
    rw [hG] at hx'; refine (Finset.mem_sdiff.1 hx').2 (Finset.mem_biUnion.2 ⟨H, hH, ?_⟩)
    obtain ⟨v, hv, dv⟩ := (HoleSites.mem_thicken_iff _ _ _).1 hin
    exact (HoleSites.mem_thicken_iff _ _ _).2 ⟨v, hv, by omega⟩
  exact mem_cutBonds.2 ⟨key _ (mem_cutBonds.1 h1).1 (mem_cutBonds.1 h2).1,
    key _ (mem_cutBonds.1 h1).2 (mem_cutBonds.1 h2).2⟩
theorem cutChainEnergy_modified_le (hL : Odd F.blockSide) (S : D.IsHoleFamily C idx o) (hCS : 0 ≤ CS)
    (X : FillingData (D.holesAt C idx o) CS (D.chain 0) U' P)
    (hpos : 0 < (topScaleIndex J₀ F.blockSide : ℝ) - J₀) (ha : 0 ≤ a) {G : Finset (F.Site F.depth)}
    (hG : G = cutBelow F.depth (D.coreCells C 4) \ holeSupport (D.holesAt C idx o))
    (hfit : ∀ i < F.depth, ∀ c : F.Site (i + 1) × Fin 4,
      blockFit (bottomModifiedField G D.chain U' i) (bottomModifiedField G D.chain U' (i + 1)) c =
        if c ∈ cutBonds (cutBelow (i + 1) G) then blockFit (D.chain i) (D.chain (i + 1)) c else 0)
    {Y : Finset (F.Site F.depth)} (hY : Y ⊆ cutBelow F.depth (D.coreCells C 4)) :
    cutChainEnergy a F.depth Y (bottomModifiedField G D.chain U') ≤
      cutChainEnergy a F.depth (Y \ lumpsNeighbourhood D.hotFineLumps) D.chain +
      CS * (C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) * (D.componentsMeeting C idx o Y).card) := by
  have h1 := sum_plaquetteEnergy_filled_le hL S hCS X hpos hY
  have h4 : a * ∑ i ∈ Finset.range F.depth, ∑ c ∈ cutBonds (cutBelow (i + 1) Y),
      blockFit (bottomModifiedField G D.chain U' i) (bottomModifiedField G D.chain U' (i + 1)) c ≤
      a * ∑ i ∈ Finset.range F.depth, ∑ c ∈ cutBonds (cutBelow (i + 1) (Y \ lumpsNeighbourhood D.hotFineLumps)),
          blockFit (D.chain i) (D.chain (i + 1)) c := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) ha
    have hi' := Finset.mem_range.1 hi
    calc _ = ∑ c ∈ cutBonds (cutBelow (i + 1) Y), (if c ∈ cutBonds (cutBelow (i + 1) G)
          then blockFit (D.chain i) (D.chain (i + 1)) c else 0) :=
          Finset.sum_congr rfl fun c _ => hfit i hi' c
      _ ≤ _ := sum_blockFit_kept_le hL S hY hG hi' _ fun c => BlockLevels.blockFit_nonneg _ _ c
  unfold cutChainEnergy
  have e0 : bottomModifiedField G D.chain U' 0 = U' := rfl; exact e0.symm ▸ (by linarith)
theorem cutChainEnergy_off_neighbourhood_le (ha : 0 ≤ a) (hL : Odd F.blockSide)
    {B B₃ : Finset F.Cell} (hBS : B ⊆ D.cells) (hB : B ⊆ B₃) :
    cutChainEnergy a F.depth (cutBelow F.depth B \ lumpsNeighbourhood D.hotFineLumps) D.chain ≤ D.energyOver B₃ := by
  have hsub : cutBelow F.depth B \ lumpsNeighbourhood D.hotFineLumps ⊆ D.chainSites :=
    Finset.sdiff_subset_sdiff (BlockLevels.cutBelow_mono F.depth hBS) (Finset.Subset.refl _)
  simpa [cutBonds] using cutChainEnergy_add_top_le_energyOver (D := D) (X := ∅) (B := B₃)
    ha hL hsub (Finset.sdiff_subset.trans (BlockLevels.cutBelow_mono F.depth hB)) (by simp) (by simp)
end AwayFromBadCells
theorem holesAwayFromBadCells (hS : holeFamilyExistsStatement) (hEach : eachHoleFilledStatement)
    (hCoer : ChainCoercivity) : holesAwayFromBadCellsStatement := by
  open AwayFromBadCells in
  obtain ⟨⟨cS, CS, hcS, hCS, hfill⟩, ⟨cK, hcK, _, LK, hK⟩⟩ := hEach, hCoer
  refine ⟨max CS (1 / cK * (1 + CS)), hCS.trans_le (le_max_left _ _), fun J₀ hJ => ?_⟩
  refine ⟨?_, ?_⟩
  · refine fun m => ⟨holeScale J₀ m ^ 2, fun L hL => ?_⟩
    have h1 : m < (40 * J₀) ^ m := Nat.lt_pow_self (by omega : 1 < 40 * J₀)
    have h2 : (40 * J₀) ^ m ≤ holeScale J₀ m := by unfold holeScale lumpRange; nlinarith
    suffices h3 : holeScale J₀ m ≤ holeScale J₀ m ^ 2 from Nat.le_findGreatest (by omega) hL
    · nlinarith [(show 1 ≤ holeScale J₀ m by omega)]
  obtain ⟨LS, hLS⟩ := hS J₀ hJ; refine ⟨max LS LK, fun L hLo hLL => ?_⟩
  obtain ⟨t1, ht⟩ := hLS L hLo ((le_max_left _ _).trans hLL); refine ⟨t1, fun g a C ha hC => ?_⟩
  have hLp : (0 : ℝ) < L := by exact_mod_cast hLo.pos
  have hΛ : (0 : ℝ) < (L : ℝ) ^ (-4 : ℤ) := zpow_pos hLp _
  have hτ : 0 < min (cS / (4 * C)) (cK * (L : ℝ) ^ (-4 : ℤ) / (2 * (1 + CS) * C)) := by
    refine lt_min (by positivity) (by positivity)
  refine ⟨Real.sqrt (min (cS / (4 * C)) (cK * (L : ℝ) ^ (-4 : ℤ) / (2 * (1 + CS) * C))), Real.sqrt_pos.2 hτ,
    fun s hs hss θ F D hFL hcub => ?_⟩
  have hs2 : s ^ 2 ≤ min (cS / (4 * C)) (cK * (L : ℝ) ^ (-4 : ℤ) / (2 * (1 + CS) * C)) := by
    have := pow_le_pow_left₀ hs.le hss 2; rwa [Real.sq_sqrt hτ.le] at this
  have hs2a : 4 * C * s ^ 2 ≤ cS := by
    have h := (hs2.trans (min_le_left _ _)); rw [le_div_iff₀ (by positivity)] at h; linarith
  have hs2b : (1 + CS) * (C * s ^ 2) < cK * (L : ℝ) ^ (-4 : ℤ) := by
    have h := (hs2.trans (min_le_right _ _)); rw [le_div_iff₀ (by positivity)] at h
    nlinarith [(show 0 < cK * (L : ℝ) ^ (-4 : ℤ) by positivity)]
  subst hFL
  have hs64 (i) : 64 ≤ F.extent i := by rw [hcub.1 i]; exact le_trans (by decide) hcub.2
  obtain ⟨idx, o, S⟩ := ht g a C s θ F D (by linarith) rfl hs64
  have hJ2 : (2 * J₀ : ℝ) ≤ topScaleIndex J₀ F.blockSide := by exact_mod_cast t1
  have hJ1 : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ
  have hpos : 0 < (topScaleIndex J₀ F.blockSide : ℝ) - J₀ := by linarith
  have hE0 (H : Hole F) : 0 ≤ H.annulusEnergy (D.chain 0) := Finset.sum_nonneg fun p _ => CutAction.plaquetteEnergy_nonneg _ p
  have hCs : 0 ≤ C * s ^ 2 := by positivity
  have h4E (H) (hH : H ∈ D.holesAt C idx o) : 4 * H.annulusEnergy (D.chain 0) ≤ cS := by
    unfold HoleData.holesAt allHoles at hH
    obtain ⟨k, hk, hHk⟩ := Finset.mem_biUnion.1 hH; have h1 := S.annulus_energy_le k hk
    have h2 : H.annulusEnergy (D.chain 0) ≤ ∑ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, H.annulusEnergy
      (D.chain 0) := Finset.single_le_sum (f := fun H : Hole F => H.annulusEnergy (D.chain 0)) (fun H _ => hE0 H) hHk
    suffices h3 : 0 ≤ ∑ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, H.annulusEnergy (D.chain 0) by nlinarith
    · exact Finset.sum_nonneg fun H _ => hE0 H
  obtain ⟨U', P, X⟩ := hfill F hLo hs64 (D.holesAt C idx o) (D.chain 0)
    (fun H hH => ⟨(S.radius_bounds H hH).1, (S.radius_bounds H hH).2, h4E H hH⟩) S.pairwise_apart
  obtain ⟨G, hG⟩ : ∃ G, G = cutBelow F.depth (D.coreCells C 4) \ holeSupport (D.holesAt C idx o) := ⟨_, rfl⟩
  have hyp (b) (hb : b ∈ cutBonds (cutBelow 0 G)) : U' b.1 b.2 = D.chain 0 b.1 b.2 := by
    refine congrFun (X.eq_off_outer b.1 (@fun H hH hin => ?_)) b.2
    obtain ⟨f, hf, hzf⟩ := mem_cutBelow.1 (mem_cutBonds.1 hb).1; obtain ⟨f', hf', hzf'⟩ := mem_cutBelow.1 hin
    have e := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow (Nat.zero_le _) (Nat.le_succ _) hLo hzf hzf'
    subst e
    rw [hG] at hf; exact (Finset.mem_sdiff.1 hf).2 (Finset.mem_biUnion.2 ⟨H, hH, hf'⟩)
  have k2 (i : ℕ) (hi : i < F.depth) :=
    BottomModified.blockFit_bottomModifiedField G D.chain U' (by simp [BlockFrame.top]) hLo hyp hi
  refine ⟨idx, o, bottomModifiedField G D.chain U', S, @fun b hb h1 h2 => ?_, @fun Y hY => ?_, ?_⟩
  · suffices hbG : b ∈ cutBonds (cutBelow F.depth G) by rw [BottomModified.bottomModifiedField_cut G D.chain U' hyp F.depth b hbG, D.chain_top]
    · obtain ⟨a1, a2⟩ := mem_cutBonds.1 hb; rw [CutActionLevels.cutBelow_self]
      exact mem_cutBonds.2 ⟨hG.symm ▸ Finset.mem_sdiff.2 ⟨a1, h1⟩, hG.symm ▸ Finset.mem_sdiff.2 ⟨a2, h2⟩⟩
  · refine (cutChainEnergy_modified_le hLo S hCS.le X hpos (by linarith) hG k2 hY).trans (add_le_add le_rfl ?_)
    calc _ ≤ max CS (1 / cK * (1 + CS)) * (C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) *
            (D.componentsMeeting C idx o Y).card) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  · intro y hy; have hnc := D.not_isCrowded_of_mem_coreCells (by norm_num) hy
    have hexc := D.energyOver_lt_of_core (by norm_num) hy
    have h4S : D.coreCells C 4 ⊆ D.cells := Finset.filter_subset _ _
    have hb13 : cellBall y 1 ⊆ cellBall y 3 := fun {z} hz => by
      have := (mem_cellBall_dist y 1 z).1 hz
      exact (mem_cellBall_dist y 3 z).2 (by omega)
    let B := cellBall y 1 ∩ D.coreCells C 4; let Y := cutBelow F.depth B
    let U := bottomModifiedField G D.chain U'
    have hcount := (countsNearCut_holds F g a s θ C J₀ D idx o hLo hcub S).2.1 y hnc B Finset.inter_subset_left
    have hcard : ((D.componentsMeeting C idx o Y).card : ℝ) ≤ (topScaleIndex J₀ F.blockSide : ℝ) - J₀ := by
      have hbound : ((D.componentsMeeting C idx o Y).card : ℝ) ≤ J₀ := Nat.cast_le.mpr hcount
      exact hbound.trans (by linarith)
    have hpay : C * s ^ 2 / ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) *
        ((D.componentsMeeting C idx o Y).card : ℝ) ≤ C * s ^ 2 := by
      simpa only [div_mul_eq_mul_div, div_le_iff₀ hpos] using mul_le_mul_of_nonneg_left hcard hCs
    have hbase := cutChainEnergy_off_neighbourhood_le (D := D) (by linarith) hLo
      (B := B) (B₃ := cellBall y 3) (Finset.inter_subset_right.trans h4S) (Finset.inter_subset_left.trans hb13)
    have hE : cutChainEnergy a F.depth Y U ≤ (1 + CS) * (C * s ^ 2) := by
      refine (cutChainEnergy_modified_le hLo S hCS.le X hpos (by linarith) hG k2 (Y := Y)
        (BlockLevels.cutBelow_mono F.depth (show B ⊆ D.coreCells C 4 from Finset.inter_subset_right))).trans ?_
      calc _ ≤ C * s ^ 2 + CS * (C * s ^ 2) :=
            add_le_add (hbase.trans hexc.le) (mul_le_mul_of_nonneg_left hpay hCS.le)
        _ = _ := by ring
    have hco := (hK a F.blockSide ha hLo ((le_max_right _ _).trans hLL) F rfl (Or.inr hs64) F.depth
      (by simp [BlockFrame.top])).2 Y (U F.depth)
    have hcost := ChainEnergies.cutEffectiveAction_le (a := a) (by linarith) F.depth Y U
    have hfin := sum_sq_of_small_truncation (cutPlaquettes Y) (plaquetteDefect (U F.depth)) hcK hΛ.le
      (hco.trans (hcost.trans hE)) hs2b
    calc _ ≤ _ := hfin
      _ = (1 / cK * (1 + CS)) * (C * s ^ 2) := by ring
      _ ≤ max CS (1 / cK * (1 + CS)) * (C * s ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hCs
      _ = _ := by ring
end YangMills.Construction.HoleFilling

namespace YangMills.Construction.FrameTransfer
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
open FrameTorusAction (siteCoords_transferSite transferSite_transferSite transferSite_transferSite'
  transferSite_siteOfCoords transferSite_add transferSite_sub transferSite_unitStep)
section OneLevel
variable {F' : BlockFrame} {j j' : ℕ}
private noncomputable def siteEquiv (h : ∀ i, F.period j i = F'.period j' i) : F.Site j ≃ F'.Site j' :=
  ⟨transferSite F' j', transferSite F j, transferSite_transferSite h, transferSite_transferSite' h⟩
variable (h : ∀ i, F.period j i = F'.period j' i)
include h
theorem transferSite_injective : Function.Injective (transferSite F' j' : F.Site j → F'.Site j') :=
  (siteEquiv h).injective
theorem valMinAbs_transferSite (x : F.Site j) (i : Fin 4) : (transferSite F' j' x i).valMinAbs = (x i).valMinAbs :=
  TopLevelSites.valMinAbs_intCast_cast (h i) (x i)
theorem transferSite_mem_transferSet (X : Finset (F.Site j)) (x : F.Site j) :
    transferSite F' j' x ∈ transferSet F' j' X ↔ x ∈ X := (transferSite_injective h).mem_finset_image
theorem transferSet_sitesOfTorus {m : ℕ} (X : Finset (TorusFields.TorusSite m)) :
    transferSet F' j' (sitesOfTorus F j X) = sitesOfTorus F' j' X := by
  unfold transferSet sitesOfTorus; rw [Finset.image_image]
  exact Finset.image_congr fun x _ => transferSite_siteOfCoords h _
theorem transferSet_transferSet (X : Finset (F.Site j)) : transferSet F j (transferSet F' j' X) = X := by
  simp only [transferSet, Finset.image_image, Function.comp_def, transferSite_transferSite h, Finset.image_id']
theorem transferLumps_transferLumps
    (H : Finset (Finset (F.Site j))) : transferLumps F j (transferLumps F' j' H) = H := by
  simp only [transferLumps, Finset.image_image, Function.comp_def, transferSet_transferSet h, Finset.image_id']
theorem card_transferLumps (H : Finset (Finset (F.Site j))) : (transferLumps F' j' H).card = H.card :=
  Finset.card_image_of_injective _ (Function.LeftInverse.injective (transferSet_transferSet h))
theorem transferField_apply (X : F.GaugeField j) (x : F.Site j)
    (i : Fin 4) : transferField F' j' X (transferSite F' j' x) i = X x i := by
  simp only [transferField, transferSite_transferSite h]
theorem transferField_transferField (X : F.GaugeField j) :
    transferField F j (transferField F' j' X) = X := funext fun x => funext fun i => by
  simp only [transferField, transferSite_transferSite h]
theorem transferField_readAtLevel {m : ℕ} (W : TorusFields.TorusField m) :
    transferField F' j' (TorusFields.readAtLevel F j W) = TorusFields.readAtLevel F' j' W := funext fun x => funext fun i => by
  unfold transferField TorusFields.readAtLevel; rw [siteCoords_transferSite fun i => (h i).symm]
theorem pathHolonomy_transfer (X : F.GaugeField j) (x : F.Site j) (l : List PathStep) :
    pathHolonomy (transferField F' j' X) (transferSite F' j' x) l = pathHolonomy X x l := by
  rw [FrameTorusAction.pathHolonomy_transferField (fun k => (h k).symm), transferSite_transferSite h]
theorem plaquetteHolonomy_transfer (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : plaquetteHolonomy
    (transferField F' j' X) (transferSite F' j' p.1, p.2) = plaquetteHolonomy X p := pathHolonomy_transfer h X p.1 _
theorem plaquetteCorners_transfer (p : F.Site j × Fin 4 × Fin 4) : plaquetteCorners
    ((transferSite F' j' p.1, p.2) : F'.Site j' × Fin 4 × Fin 4) = transferSet F' j' (plaquetteCorners p) := by
  simp only [plaquetteCorners, transferSet, Finset.image_insert, Finset.image_singleton, transferSite_add h,
    transferSite_unitStep h]
theorem cutPlaquettes_transferSet (X : Finset (F.Site j)) : cutPlaquettes (transferSet F' j' X) =
      (cutPlaquettes X).image fun p => (transferSite F' j' p.1, p.2) := by
  let e := (siteEquiv h).prodCongr (Equiv.refl (Fin 4 × Fin 4))
  ext q; obtain ⟨p, rfl⟩ := e.surjective q
  refine Iff.trans ?_ (e.injective.mem_finset_image (s := cutPlaquettes X) (a := p)).symm
  change (transferSite F' j' p.1, p.2) ∈ cutPlaquettes (transferSet F' j' X) ↔ p ∈ cutPlaquettes X
  rw [LumpContours.mem_cutPlaquettes, LumpContours.mem_cutPlaquettes, plaquetteCorners_transfer h,
    transferSite_mem_transferSet h]
  simp only [transferSet, Finset.image_subset_image_iff (transferSite_injective h)]
theorem transferBond_injective : Function.Injective (transferBond F' j' : F.Site j × Fin 4 → F'.Site j' × Fin 4) :=
  ((siteEquiv h).prodCongr (Equiv.refl (Fin 4))).injective
theorem cutBonds_transferSet (X : Finset (F.Site j)) :
    cutBonds (transferSet F' j' X) = (cutBonds X).image (transferBond F' j') := by
  let e := (siteEquiv h).prodCongr (Equiv.refl (Fin 4))
  ext q; obtain ⟨p, rfl⟩ := e.surjective q
  refine Iff.trans ?_ (e.injective.mem_finset_image (s := cutBonds X) (a := p)).symm
  change transferBond F' j' p ∈ cutBonds (transferSet F' j' X) ↔ p ∈ cutBonds X
  simp only [LumpContours.mem_cutBonds, transferBond, ← transferSite_unitStep h,
    ← transferSite_add h, transferSite_mem_transferSet h]
theorem lumpOf_transferSite {L : ℕ} (g : LumpGrid L)
    (x : F.Site j) : lumpOf g (transferSite F' j' x) = transferSet F' j' (lumpOf g x) := by
  unfold lumpOf boxSites transferSet; rw [siteCoords_transferSite h, Finset.image_image]
  exact Finset.image_congr fun z _ => (transferSite_siteOfCoords h z).symm
theorem hotLumps_transfer {L : ℕ} (g : LumpGrid L) (s : ℝ) (X : Finset (F.Site j)) (W : F.GaugeField j) :
    hotLumps g s (transferSet F' j' X) (transferField F' j' W) = transferLumps F' j' (hotLumps g s X W) := by
  unfold hotLumps transferLumps
  rw [cutPlaquettes_transferSet h, Finset.filter_image, Finset.image_biUnion, Finset.biUnion_image]
  refine Finset.biUnion_congr (Finset.filter_congr fun p _ => ?_) fun p _ => ?_
  · simp only [plaquetteDefect, plaquetteHolonomy_transfer h]
  · rw [plaquetteCorners_transfer h, transferSet, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun z _ => lumpOf_transferSite h g z
end OneLevel
section TwoLevels
variable {F' : BlockFrame} {i j i' j' : ℕ}
theorem cutBelow_transferSet (hL : F.blockSide = F'.blockSide) (hi : ∀ k, F.period i k = F'.period i' k)
    (hj : ∀ k, F.period j k = F'.period j' k) (hd : j - i = j' - i') (X : Finset (F.Site j)) :
    cutBelow i' (transferSet F' j' X) = transferSet F' i' (cutBelow i X) := by
  unfold cutBelow transferSet; rw [Finset.image_biUnion, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun x _ => ?_
  unfold sitesBelow; rw [Finset.image_image, siteCoords_transferSite hj, ← hL, ← hd]
  exact Finset.image_congr fun z _ => (transferSite_siteOfCoords hi _).symm
end TwoLevels
-- Torus
variable {j m : ℕ}
open TorusLumps (toTorusSite)
open FrameTorusAction (siteOfTorusSite siteOfTorusSite_toTorusSite toTorusSite_siteOfTorusSite
  siteOfTorusSite_add siteOfTorusSite_unitStep)
noncomputable def torusSiteEquiv (hm : ∀ k, F.period j k = m) : TorusFields.TorusSite m ≃ F.Site j :=
  ⟨siteOfTorusSite j, toTorusSite m, toTorusSite_siteOfTorusSite hm, siteOfTorusSite_toTorusSite hm⟩
theorem siteOfTorusSite_injective (hm : ∀ k, F.period j k = m) : Function.Injective
    (siteOfTorusSite (F := F) j : TorusFields.TorusSite m → F.Site j) := (torusSiteEquiv hm).injective
theorem sitesOfTorus_eq_image (X : Finset (TorusFields.TorusSite m)) :
    sitesOfTorus F j X = X.image (siteOfTorusSite (F := F) j) := rfl
theorem siteOfTorusSite_mem_sitesOfTorus (hm : ∀ k, F.period j k = m) (X : Finset (TorusFields.TorusSite m))
    (x : TorusFields.TorusSite m) : siteOfTorusSite (F := F) j x ∈ sitesOfTorus F j X ↔ x ∈ X :=
  (siteOfTorusSite_injective hm).mem_finset_image
theorem mem_sitesOfTorus (hm : ∀ k, F.period j k = m) (X : Finset (TorusFields.TorusSite m)) (y : F.Site j) :
    y ∈ sitesOfTorus F j X ↔ toTorusSite m y ∈ X := by
  rw [← siteOfTorusSite_mem_sitesOfTorus hm, siteOfTorusSite_toTorusSite hm]
theorem plaquetteHolonomy_readAtLevel (hm : ∀ k, F.period j k = m) (W : TorusFields.TorusField m)
    (x : TorusFields.TorusSite m) (μ ν : Fin 4) :
    plaquetteHolonomy (TorusFields.readAtLevel F j W) (siteOfTorusSite (F := F) j x, μ, ν) = TorusFields.holonomy W x μ ν := by
  rw [FrameTorusAction.plaquetteHolonomy_readAtLevel_eq hm, toTorusSite_siteOfTorusSite hm]
theorem siteOfTorusSite_mem_cutPlaquettes [NeZero m] (hm : ∀ k, F.period j k = m)
    (X : Finset (TorusFields.TorusSite m)) (x : TorusFields.TorusSite m) (μ ν : Fin 4) :
    ((siteOfTorusSite (F := F) j x, μ, ν) : F.Site j × Fin 4 × Fin 4) ∈ cutPlaquettes (sitesOfTorus F j X) ↔
      ((x, μ, ν) : TorusFields.TorusPlaquette m) ∈ TorusFields.plaquettesIn X := by
  rw [LumpContours.mem_cutPlaquettes]
  simp only [plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff, TorusFields.plaquettesIn,
    TorusFields.plaquetteVertices, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp only [← siteOfTorusSite_unitStep hm, ← siteOfTorusSite_add hm, siteOfTorusSite_mem_sitesOfTorus hm]; tauto
open TorusFields (TorusSite TorusField plaquettesIn holonomy curvature)
theorem sum_cutPlaquettes_holonomy [NeZero m] (hm : ∀ k, F.period j k = m) (X : Finset (TorusSite m))
    (W : TorusField m) (f : UnitQuaternion → ℝ) : ∑ p ∈ cutPlaquettes (sitesOfTorus F j X), f
    (plaquetteHolonomy (TorusFields.readAtLevel F j W) p) = ∑ p ∈ plaquettesIn X, f (holonomy W p.1 p.2.1 p.2.2) := by
  symm
  exact Finset.sum_equiv ((torusSiteEquiv hm).prodCongr (Equiv.refl (Fin 4 × Fin 4)))
    (fun p => (siteOfTorusSite_mem_cutPlaquettes hm X p.1 p.2.1 p.2.2).symm)
    (fun p _ => congrArg f (plaquetteHolonomy_readAtLevel hm W p.1 p.2.1 p.2.2).symm)

theorem sum_cutPlaquettes_truncated [NeZero m] (hm : ∀ k, F.period j k = m)
    (X : Finset (TorusSite m)) (W : TorusField m) (M : ℝ) : ∑ p ∈ cutPlaquettes (sitesOfTorus F j X),
    min (plaquetteDefect (TorusFields.readAtLevel F j W) p ^ 2) M = ∑ p ∈ plaquettesIn X, min
    (curvature W p.1 p.2.1 p.2.2 ^ 2) M := sum_cutPlaquettes_holonomy hm X W (fun q => min (‖(q : ℍ[ℝ]) - 1‖ ^ 2) M)
end YangMills.Construction.FrameTransfer

namespace YangMills.Construction.TorusFrames
open BlockAverages FrameTransfer LumpContours TorusLumps TorusFields
open FrameTorusAction (siteOfTorusSite siteOfTorusSite_toTorusSite)
namespace HotStepLumps
variable {F' : BlockFrame} {j j' m : ℕ}
theorem levelSites_eq_image (hm : ∀ k, F.period j k = m) [NeZero m] :
    levelSites F j = (Finset.univ : Finset (TorusSite m)).image (siteOfTorusSite (F := F) j) := by
  have : ∀ k, NeZero (F.period j k) := fun k => by rw [hm]; infer_instance
  ext y; refine ⟨fun _ => ?_, fun _ => mem_levelSites_of_period y⟩
  exact Finset.mem_image.2 ⟨toTorusSite m y, Finset.mem_univ _, siteOfTorusSite_toTorusSite hm y⟩
theorem toTorusSite_transferSite (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) :
    toTorusSite m (transferSite F' j' x) = toTorusSite m x := funext fun k => by
  simp only [toTorusSite, FrameTorusAction.siteCoords_transferSite h]
end HotStepLumps
end YangMills.Construction.TorusFrames
