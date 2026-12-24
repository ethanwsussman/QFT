import YangMills.Polymers.Contours.TheKernelOfABond
import YangMills.Polymers.Contours.DobrushinComparisonProof
import YangMills.Polymers.Contours.BallsAndBlocksOfATorusForm
open scoped Classical
noncomputable section
namespace YangMills.Construction
open TorusFields
namespace TorusLumps
open BlockAverages LumpContours
section Offsets
variable {n : ℕ}
def offsetFrom (Y z : TorusSite n) : Fin 4 → ℤ := fun i => (z i - Y i).valMinAbs
variable [NeZero n]
theorem add_siteOfInt_offsetFrom (Y z : TorusSite n) : Y + siteOfInt (offsetFrom Y z) = z := funext fun i => by
  simp [siteOfInt, offsetFrom]
theorem offsetFrom_add_siteOfInt (Y : TorusSite n) (u : Fin 4 → ℤ) (hu : ∀ i, 2 * |u i| < n) :
    offsetFrom Y (Y + siteOfInt u) = u := funext fun i => by
  simp only [offsetFrom, siteOfInt, Pi.add_apply, add_sub_cancel_left]
  exact BlockAverages.valMinAbs_intCast_of_small (Or.inr (hu i))
theorem int_eq_of_zmod_cast_eq {a b : ℤ} (h : (a : ZMod n) = b) (hab : |a - b| < n) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  suffices hdvd : ((n : ℕ) : ℤ) ∣ a - b by linarith [Int.eq_zero_of_abs_lt_dvd hdvd hab]
  · simpa using dvd_neg.mpr h
theorem eq_of_siteOfInt_eq {a b : Fin 4 → ℤ} (h : (siteOfInt a : TorusSite n) = siteOfInt b)
    (hab : ∀ i, |a i - b i| < n) : a = b := funext fun i => int_eq_of_zmod_cast_eq (congrFun h i) (hab i)
omit [NeZero n] in
theorem unitStep_eq_siteOfInt (i : Fin 4) : TorusFields.unitStep n i = siteOfInt (Pi.single i 1) := funext fun k => by
  by_cases hk : k = i <;> simp [siteOfInt, TorusFields.unitStep, hk]
theorem add_siteOfInt_add (y : TorusSite n) (a b : Fin 4 → ℤ) :
    y + siteOfInt (a + b) = y + siteOfInt a + siteOfInt b := by rw [siteOfInt_add, add_assoc]
def plaquetteOffsets (μ ν : Fin 4) : List (Fin 4 → ℤ) :=
  [0, Pi.single μ 1, Pi.single ν 1, Pi.single μ 1 + Pi.single ν 1]
theorem siteOfInt_zero_offset : (siteOfInt (0 : Fin 4 → ℤ) : TorusSite n) = 0 := funext fun i => by simp [siteOfInt]
theorem siteOfInt_neg_offset (d : Fin 4 → ℤ) : (siteOfInt (-d) : TorusSite n) = -siteOfInt d :=
  funext fun i => by simp [siteOfInt]
theorem mem_plaquetteVertices_iff_offset (x z : TorusSite n) (μ ν : Fin 4) :
    z ∈ plaquetteVertices x μ ν ↔ ∃ d ∈ plaquetteOffsets μ ν, z = x + siteOfInt d := by
  simp only [plaquetteVertices, plaquetteOffsets, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, siteOfInt_zero_offset, add_zero, siteOfInt_add, unitStep_eq_siteOfInt, add_assoc]
theorem abs_le_two_of_mem_plaquetteOffsets {μ ν : Fin 4} {d : Fin 4 → ℤ} (hd : d ∈ plaquetteOffsets μ ν)
    (i : Fin 4) : |d i| ≤ 2 := by
  have h1 (k : Fin 4) : |(Pi.single k 1 : Fin 4 → ℤ) i| ≤ 1 := by
    if hk : i = k then ?pos else simp [hk]
    · subst hk; simp
  simp only [plaquetteOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simp
  · exact (h1 μ).trans (by norm_num)
  · exact (h1 ν).trans (by norm_num)
  · simp only [Pi.add_apply]; exact (abs_add_le _ _).trans (by linarith [h1 μ, h1 ν])
theorem offset_eq_of_nearby_lifts {m δ : ℕ} {y : TorusSite n} {a b p : Fin 4 → ℤ}
    (hn : 2 * m + δ < n) (ha : OffsetInBox m a) (hp : OffsetInBox m p)
    (hbp : ∀ i, |b i - p i| ≤ (δ : ℤ)) (he : y + siteOfInt a = y + siteOfInt b) : a = b := by
  refine eq_of_siteOfInt_eq (add_left_cancel he) fun i => ?_
  have h₁ := abs_le.mp (ha i); have h₂ := abs_le.mp (hp i)
  have h₃ := abs_le.mp (hbp i); rw [abs_lt]
  constructor <;> omega

theorem offset_eq_of_box_lifts {m : ℕ} {y : TorusSite n} {a b : Fin 4 → ℤ}
    (hn : 2 * m + 2 < n) (ha : OffsetInBox m a) (hb : OffsetInBox m b)
    (he : y + siteOfInt a = y + siteOfInt b) : a = b :=
  offset_eq_of_nearby_lifts hn ha hb (fun i => by simp) he

theorem offset_sign_step_between (v : ℤ) (hv : v ≠ 0) : min 0 v ≤ v - Int.sign v ∧ v - Int.sign v ≤ max 0 v := by
  rcases lt_or_gt_of_ne hv with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, min_eq_right h.le, max_eq_left h.le]; omega
  · rw [Int.sign_eq_one_of_pos h, min_eq_left h.le, max_eq_right h.le]; omega

theorem offsetInBox_of_steps {y z : TorusSite n} {a : Fin 4 → ℤ} {m : ℕ} {S : Finset (TorusSite n)}
    (hn : 2 * m + 2 < n) (hS : ∀ s ∈ S, ∃ h, OffsetInBox m h ∧ s = y + siteOfInt h) (ha : OffsetInBox m a)
    (hz : z = y + siteOfInt a) (P : (Fin 4 → ℤ) → Prop)
    (hstep : ∀ e, P e → ∀ i, e i ≠ 0 → P (Function.update e i (e i - Int.sign (e i))))
    (hin : ∀ e, P e → z + siteOfInt e ∈ S) : ∀ e, P e → OffsetInBox m (a + e) := fun e he i => by
  induction hlen : (e i).natAbs generalizing e with
  | zero => simpa only [Pi.add_apply, show e i = 0 by omega, add_zero] using ha i
  | succ N ih =>
    have hi : e i ≠ 0 := by omega
    have hsign : (e i - Int.sign (e i)).natAbs = N ∧ -1 ≤ Int.sign (e i) ∧ Int.sign (e i) ≤ 1 := by
      rcases lt_or_gt_of_ne hi with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; omega
      · rw [Int.sign_eq_one_of_pos h]; omega
    have near := ih _ (hstep e he i hi) (by rw [Function.update_self, hsign.1])
    obtain ⟨h, hh, hs⟩ := hS _ (hin e he)
    have eq : siteOfInt h = (siteOfInt (a + e) : TorusSite n) :=
      add_left_cancel (a := y) (by rw [add_siteOfInt_add, ← hz, hs])
    have hbound := hh i
    suffices lift : h i = (a + e) i from lift ▸ hbound
    apply int_eq_of_zmod_cast_eq (n := n) (congrFun eq i)
    simp only [Pi.add_apply, Function.update_self, abs_le, abs_lt] at hbound near ⊢; omega
theorem offsetInBox_add_of_ball_subset {y z : TorusSite n} {a : Fin 4 → ℤ} {m R : ℕ}
    {S : Finset (TorusSite n)} (hn : 2 * m + 2 < n)
    (hS : ∀ s ∈ S, ∃ h, OffsetInBox m h ∧ s = y + siteOfInt h) (ha : OffsetInBox m a)
    (hz : z = y + siteOfInt a) (hball : ∀ e : Fin 4 → ℤ, (∀ i, |e i| ≤ R) → z + siteOfInt e ∈ S) :
    ∀ e : Fin 4 → ℤ, (∀ i, |e i| ≤ R) → OffsetInBox m (a + e) := by
  apply offsetInBox_of_steps hn hS ha hz (fun e => ∀ i, |e i| ≤ (R : ℤ)) ?_ hball
  intro e he i hi j; by_cases hj : j = i
  · subst j; have hb := abs_le.mp (he i); have hs := offset_sign_step_between (e i) hi
    simpa only [Function.update_self, abs_le] using (show -(R : ℤ) ≤ e i - Int.sign (e i) ∧
      e i - Int.sign (e i) ≤ R by omega)
  · simpa [Function.update_of_ne hj] using he j
theorem bondFrom_fst_add_unitStep (y : TorusSite n) (b : (Fin 4 → ℤ) × Fin 4) :
    (bondFrom y b).1 + TorusFields.unitStep n b.2 = y + siteOfInt (b.1 + Pi.single b.2 1) := by
  rw [add_siteOfInt_add, unitStep_eq_siteOfInt]; rfl
end Offsets
variable {ℓ : StepParameters}
theorem stripStart_near (hfit : ℓ.Admissible) (u : ℤ) :
    0 ≤ u - stripStart ℓ.grid u ∧ u - stripStart ℓ.grid u < 2 ^ 15 := by
  obtain ⟨_, ho⟩ := offsetFromCentre_spec hfit.L_odd.pos hfit.L_odd u
  obtain ⟨b1, b2, b3, b4⟩ := ℓ.grid.mem_interval _ ho
  have hs := ℓ.grid.interval_length _ ho; unfold stripStart
  constructor <;> linarith [hs.2]
theorem stripStart_eq_of_close_casts {n : ℕ} [NeZero n] (hfit : ℓ.Admissible) (hn : 2 ^ 17 < n)
    {u v : ℤ} (huv : |u - v| ≤ (2 ^ 15 : ℤ))
    (h : (stripStart ℓ.grid u : ZMod n) = stripStart ℓ.grid v) : stripStart ℓ.grid u = stripStart ℓ.grid v := by
  apply int_eq_of_zmod_cast_eq h; have h₁ := stripStart_near hfit u
  have h₂ := stripStart_near hfit v; have hab := abs_le.mp huv
  rw [abs_lt]
  constructor <;> omega
theorem lumpCorner_eq_of_sameBlockPosition (hfit : ℓ.Admissible) {n n' : ℕ} [NeZero n] [NeZero n']
    (hLn : ℓ.side ∣ n) (hLn' : ℓ.side ∣ n') (hbig : 2 ^ 17 < n) {y : TorusSite n} {y' : TorusSite n'}
    (hb : SameBlockPosition ℓ y y') (a e : Fin 4 → ℤ) (he : ∀ i, |e i| ≤ 2 ^ 15)
    (hk : lumpCorner ℓ (y + siteOfInt a) = lumpCorner ℓ (y + siteOfInt (a + e))) :
    lumpCorner ℓ (y' + siteOfInt a) = lumpCorner ℓ (y' + siteOfInt (a + e)) := by
  have hY (b : Fin 4 → ℤ) : y + siteOfInt b = siteOfInt ((fun i => ((y i).cast : ℤ)) + b) := by
    rw [siteOfInt_add, ← eq_siteOfInt_cast y]
  have hY' (b : Fin 4 → ℤ) : y' + siteOfInt b = siteOfInt ((fun i => ((y' i).cast : ℤ)) + b) := by
    rw [siteOfInt_add, ← eq_siteOfInt_cast y']
  rw [hY, hY, lumpCorner_siteOfInt hfit hLn, lumpCorner_siteOfInt hfit hLn] at hk
  rw [hY', hY', lumpCorner_siteOfInt hfit hLn', lumpCorner_siteOfInt hfit hLn']; funext i
  have h1 := congrFun hk i; simp only [Pi.add_apply] at h1 ⊢
  set c : ℤ := ((y i).cast : ℤ) with hc; set c' : ℤ := ((y' i).cast : ℤ) with hc'
  have hD : stripStart ℓ.grid (c + a i) = stripStart ℓ.grid (c + (a i + e i)) := by
    apply stripStart_eq_of_close_casts hfit hbig ?_ h1
    rw [show c + a i - (c + (a i + e i)) = -e i by ring, abs_neg]; exact he i
  have hdv : (ℓ.side : ℤ) ∣ c' - c := by
    simpa using dvd_neg.mpr (Int.dvd_of_emod_eq_zero (hb i) : (ℓ.side : ℤ) ∣ c - c')
  have e1 : c' + a i = (c + a i) + (c' - c) := by ring
  have e2 : c' + (a i + e i) = (c + (a i + e i)) + (c' - c) := by ring
  rw [e1, e2, stripStart_add_dvd _ _ _ hdv, stripStart_add_dvd _ _ _ hdv, hD]
def ClusterSumBound : Prop := ∀ (ℓ : StepParameters) (c : ℝ), ℓ.Admissible → 0 < c → ℓ.RangeFloor c → ∀ x : ℝ, ℓ.y₁ ≤
    x → ∀ (n : ℕ) [NeZero n] (Y : TorusFields.TorusSite n), ∑ θ ∈ supportsAtBlock ℓ.side (clusterRange x) Y,
    clusterWeight ℓ.side c x (clusterRange x) θ * ((supportCore ℓ.side (clusterRange x) θ).card : ℝ) ^ 4 *
    Real.exp (2 * ℓ.rt * (siteDiameter (supportCore ℓ.side (clusterRange x) θ) : ℝ)) ≤ Real.exp (-(8 * c * x))

def FreeComponentsAreClusterSupports : Prop := ∀ (n L r : ℕ) [NeZero n] [NeZero L]
    (bad : Finset (TorusBond (n * L))) (Y : Finset (TorusSite (n * L))) (C : Finset (TorusSite n))
    (X : Finset (TorusSite (n * L))), X ∈ clusterComponents L r bad Y C → Disjoint X (sitesInBlocks L C) →
    clusterSupportSites L (supportOfComponent L bad Y X) = X ∧ IsClusterSupport L r (supportOfComponent L bad Y X)

variable {n : ℕ} [NeZero n] {r : ℕ} {A B : Finset (TorusSite n)}
theorem nonempty_of_mem_chainComponents {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r A) : X.Nonempty := by
  obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hX
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl⟩⟩
theorem mem_of_mem_chainComponents_of_supDist_le {X : Finset (TorusSite n)}
    (hX : X ∈ chainComponents r A) {y y' : TorusSite n} (hy : y ∈ X) (hy' : y' ∈ A) (h : supDist y y' ≤ r) : y' ∈ X :=
  mem_of_chainConnected_of_mem_chainComponents hX hy hy'
    (chainConnected_of_supDist_le (subset_of_mem_chainComponents hX hy) hy' h)
theorem mem_chainComponents_union_of_separated (hsep : ∀ a ∈ A, ∀ b ∈ B, r < supDist a b)
    {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r A) : X ∈ chainComponents r (A ∪ B) := by
  refine mem_chainComponents_of_closed Finset.subset_union_left ?_ hX
  exact @fun u hu v hv hd => (Finset.mem_union.mp hv).resolve_right fun h => (hsep u hu v h).not_ge hd
theorem self_mem_chainComponents_union_of_separated (hsep : ∀ a ∈ A, ∀ b ∈ B, r < supDist a b)
    (hne : A.Nonempty) (hconn : ∀ y ∈ A, ∀ z ∈ A, ChainConnected r A y z) : A ∈ chainComponents r (A ∪ B) := by
  obtain ⟨y, hy⟩ := hne
  exact mem_chainComponents_union_of_separated hsep
    (mem_chainComponents.mpr ⟨y, hy, (Finset.filter_true_of_mem (hconn y hy)).symm⟩)

namespace ClusterSupports
theorem chainConnected_within_component {N : ℕ} [NeZero N] {r : ℕ} {Z X : Finset (TorusSite N)} (hX : X ∈
    chainComponents r Z) {y z : TorusSite N} (hy : y ∈ X) (h : ChainConnected r Z y z) : ChainConnected r X y z :=
  (chainConnected_of_closed (fun _ hu _ hv => mem_of_mem_chainComponents_of_supDist_le hX hu hv) hy h).2
end ClusterSupports
open ClusterSupports in
theorem FreeComponentsAreClusterSupports.holds : FreeComponentsAreClusterSupports := by
  intro n L r _ _ bad Yt C X hX hdis
  have hsub : X ⊆ bad.image Prod.fst ∪ Yt ∪ sitesInBlocks L C := subset_of_mem_chainComponents hX
  have hsites : clusterSupportSites L (supportOfComponent L bad Yt X) = X := by
    change (bad.filter fun b => b.1 ∈ X).image Prod.fst ∪ (Yt ∩ X) = X
    rw [← Finset.filter_image (p := fun z => z ∈ X), Finset.filter_mem_eq_inter, ← Finset.union_inter_distrib_right]
    exact Finset.inter_eq_right.mpr fun z hz =>
      (Finset.mem_union.mp (hsub hz)).resolve_right (Finset.disjoint_left.mp hdis hz)
  refine ⟨hsites, ?_, ?_⟩
  · exact hsites.symm ▸ nonempty_of_mem_chainComponents hX
  · rw [hsites]
    exact fun y hy z hz => chainConnected_within_component hX hy (chainConnected_of_mem_chainComponents hX hy hz)
end TorusLumps
open TorusLumps
namespace ClusterExpansionOfAStep
open BlockAverages
namespace BlockDensities
variable {n : ℕ}

theorem bondFrom_eq_iff [NeZero n] (y : TorusSite n) (m : ℕ) (hn : 2 * m + 2 < n) (a b : (Fin 4 → ℤ) × Fin 4)
    (ha : BondOffsetInBox m a) (hb : BondOffsetInBox m b) : bondFrom y a = bondFrom y b ↔ a = b := by
  refine ⟨fun he => ?_, congrArg (bondFrom y)⟩
  have hsite : y + siteOfInt a.1 = y + siteOfInt b.1 := congrArg Prod.fst he
  have hdir : a.2 = b.2 := (congrArg Prod.snd he : (bondFrom y a).2 = (bondFrom y b).2)
  exact Prod.ext (offset_eq_of_box_lifts hn ha.1 hb.1 hsite) hdir

theorem fieldsAgreeNear_perturb {n' : ℕ} [NeZero n] [NeZero n'] {k : ℕ} (h : Fin k → (Fin 4 → ℤ) × Fin 4)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (V : TorusField n) (V' : TorusField n')
    (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (hh : ∀ l, BondOffsetInBox m (h l)) (hag : FieldsAgreeNear V V' y y' m) :
    FieldsAgreeNear (perturb (fun l => bondFrom y (h l)) X τ V)
      (perturb (fun l => bondFrom y' (h l)) X τ V') y y' m := fun b hb => by
  have e1 (l) : (bondFrom y (h l) = ((bondFrom y b).1, (bondFrom y b).2)) ↔ h l = b :=
    bondFrom_eq_iff y m hn _ _ (hh l) hb
  have e2 (l) : (bondFrom y' (h l) = ((bondFrom y' b).1, (bondFrom y' b).2)) ↔ h l = b :=
    bondFrom_eq_iff y' m hn' _ _ (hh l) hb
  simp only [perturb, e1, e2, hag b hb]
end BlockDensities
theorem attachedSites_add_far (n L : ℕ) [NeZero n] [NeZero L] (r : ℕ)
    (bad Δb : Finset (TorusBond (n * L))) (Yt ΔY : Finset (TorusSite (n * L))) (C : Finset (TorusSite n))
    (hfar : open Classical in ∀ z ∈ Δb.image Prod.fst ∪ ΔY, ∀ u ∈ sitesInBlocks L C ∪ bad.image Prod.fst ∪ Yt,
    10 * r < supDist z u) : attachedSites L r (bad ∪ Δb) (Yt ∪ ΔY) C = attachedSites L r bad Yt C := by
  let A := bad.image Prod.fst ∪ Yt ∪ sitesInBlocks L C
  let B := Δb.image Prod.fst ∪ ΔY
  have hclosed : ∀ u ∈ A, ∀ v ∈ A ∪ B, supDist u v ≤ 10 * r → v ∈ A := by
    refine @fun u hu v hv hd => (Finset.mem_union.mp hv).resolve_right fun hb => (hfar v hb u ?_).not_ge ?_
    · rwa [Finset.union_assoc (sitesInBlocks L C), Finset.union_comm (sitesInBlocks L C)]
    · rwa [supDist_comm]
  have split : (bad ∪ Δb).image Prod.fst ∪ (Yt ∪ ΔY) ∪ sitesInBlocks L C = A ∪ B := by
    rw [Finset.image_union]; ext
    simp only [A, B, Finset.mem_union]; tauto
  unfold attachedSites clusterComponents; rw [split]
  apply congrArg (fun S : Finset (Finset (TorusSite (n * L))) => S.biUnion id)
  ext X; simp only [Finset.mem_filter]; refine and_congr_left fun ⟨w, hw⟩ => ?_
  obtain ⟨hwX, hwC⟩ := Finset.mem_inter.mp hw
  exact ⟨fun hX => restrict_chainComponents_of_closed Finset.subset_union_left hclosed hX hwX
    (Finset.mem_union_right _ hwC), mem_chainComponents_of_closed Finset.subset_union_left hclosed⟩
end ClusterExpansionOfAStep

namespace StepFrames
open scoped Quaternion
def coldPlaquette_of_small_frameDeviation : Prop :=
  ∀ (p : TorusLumps.StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ), p.Admissible →
    ColdChain.ColdChainConstants p.coupling δ p.side lam ρA σA cg N → 2 * p.threshold ≤ σA →
    ∀ (t r r' n : ℕ) [NeZero n] (V : TorusFields.TorusField n) (S C : Finset (TorusFields.TorusSite n)) (s : ℝ),
      StepMarks.RangesAdmissible r r' → StepMarks.IsStepSituation p r' V S C s →
      N 0 * s * Real.exp (-(δ * ((r / 2 ^ 11 : ℕ) : ℝ))) ≤ p.threshold / 128 →
      ∀ (W : TorusFields.TorusField (n * p.side)) (x : TorusFields.TorusSite (n * p.side)) (μ ν : Fin 4), μ < ν →
        (∀ z ∈ TorusFields.plaquetteVertices x μ ν, TorusLumps.parentBlock p.side z ∉ C) →
        (∀ e ∈ StepCosts.chartBonds p.side n,
          (∃ z ∈ TorusFields.plaquetteVertices x μ ν, TorusLumps.parentBlock p.side e.1 = TorusLumps.parentBlock p.side z) →
          ‖(StepMarks.frameDeviation p ρA t (r / 2 ^ 11) V W e : ℍ[ℝ])‖ ≤ p.threshold / 64) →
        TorusFields.curvature W x μ ν < p.threshold / 4

open BlockAverages ColdStepAtMirrorFrames StepMarks StepCosts ColdChain
def FrameNearMinimizer : Prop := ∀ (ℓ : StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ), ℓ.Admissible →
    ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N → 2 * ℓ.threshold ≤ σA →
    ∀ (t r r' n : ℕ) [NeZero n] (V : TorusField n) (S C : Finset (TorusSite n)) (s : ℝ), RangesAdmissible r r' →
      IsStepSituation ℓ r' V S C s → ∀ b ∈ chartBonds ℓ.side n, parentBlock ℓ.side b.1 ∉ C →
        ‖(frameCoord ℓ ρA t (r / 2 ^ 11) V b : ℍ[ℝ])‖ ≤ N 0 * s ∧
        ‖(frameCoord ℓ ρA t (r / 2 ^ 11) V b : ℍ[ℝ]) - (minimizerCoord ℓ.coupling ρA ℓ.side t S V b : ℍ[ℝ])‖ ≤
          N 0 * s * Real.exp (-(δ * ((r / 2 ^ 11 : ℕ) : ℝ)))

def FrameCovariance : Prop := ∀ (ℓ : StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ), ℓ.Admissible →
    ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N → 2 * ℓ.threshold ≤ σA →
    ∀ (t r r' n : ℕ) [NeZero n] (V : TorusField n) (S C : Finset (TorusSite n)) (s : ℝ), RangesAdmissible r r' →
      IsStepSituation ℓ r' V S C s → ∀ b ∈ chartBonds ℓ.side n, parentBlock ℓ.side b.1 ∉ C →
        (∀ g : TorusSite n → UnitQuaternion, (frameCoord ℓ ρA t (r / 2 ^ 11) (gaugeTransform g V) b : ℍ[ℝ]) =
          (g (parentBlock ℓ.side b.1) : ℍ[ℝ]) * (frameCoord ℓ ρA t (r / 2 ^ 11) V b : ℍ[ℝ]) *
            (((g (parentBlock ℓ.side b.1))⁻¹ : UnitQuaternion) : ℍ[ℝ])) ∧
        ∀ u : Fin 4 → ℤ, frameCoord ℓ ρA t (r / 2 ^ 11) (TorusFields.translate (siteOfInt u) V)
            (b.1 - siteOfInt (fun i => (ℓ.side : ℤ) * u i), b.2) = frameCoord ℓ ρA t (r / 2 ^ 11) V b

variable {n : ℕ}
def ColdNearSite [NeZero n] (s : ℝ) (r : ℕ) (y : TorusFields.TorusSite n) (V : TorusFields.TorusField n) : Prop :=
  ∀ x μ ν, μ < ν → (∀ z ∈ TorusFields.plaquetteVertices x μ ν, TorusFields.supDist y z ≤ r) →
    TorusFields.curvature V x μ ν < s
def continuousOn_frameCoord_of_cold : Prop :=
  ∀ (p : TorusLumps.StepParameters) (δ lam ρA σA cg : ℝ) (N : ℕ → ℝ), p.Admissible →
    ColdChain.ColdChainConstants p.coupling δ p.side lam ρA σA cg N →
    p.threshold ≤ σA → ∀ (t m n : ℕ) [NeZero n], 16 ≤ m → 64 ≤ n → ∀ e ∈ StepCosts.chartBonds p.side n,
      ∀ r : ℕ, m ≤ r → (¬ 4 * m + 5 < n → n / 2 ≤ r) →
        ContinuousOn (fun V : TorusFields.TorusField n =>
          ((StepCosts.frameCoord p ρA t m V e : BlockAverages.imaginaryQuaternions) : ℍ[ℝ]))
          {V | ColdNearSite p.threshold r (TorusLumps.parentBlock p.side e.1) V}
end StepFrames

namespace StepCosts
def SharesSumToAction : Prop := ∀ (a : ℝ) (L t n : ℕ) [NeZero n] (S : Finset (TorusSite n)) (V : TorusField n),
    0 ≤ a → 0 < L → 2 ≤ n → ∑ y : TorusSite n, levelShare a L (t + 1) S y V = actionAtLevel a L (t + 1) S V
theorem sum_list_counts {α : Type} [Fintype α] [DecidableEq α] (l : List α) : ∑ y : α, l.count y = l.length := by
  rw [← List.sum_toFinset_count_eq_length]
  exact (Finset.sum_subset (f := fun y => l.count y) (Finset.subset_univ l.toFinset)
    fun _ _ hy => List.count_eq_zero_of_not_mem fun h => hy (List.mem_toFinset.mpr h)).symm
theorem sum_levelShare_level_zero {m : ℕ} [NeZero m] (a : ℝ) (L : ℕ) (X : Finset (TorusSite m)) (W : TorusField m) :
    ∑ y, levelShare a L 0 X y W = actionAtLevel a L 0 X W := by
  show ∑ y : TorusSite m, ∑ p ∈ plaquettesIn X, (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) / 4 *
    plaquetteEnergy W p.1 p.2.1 p.2.2 = wilsonAction X W
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, sum_list_counts]; simp [plaquetteVertices]
theorem sum_levelShare_all_levels (hS : SharesSumToAction) {m : ℕ} [NeZero m] {a : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : 0 < L)
    (hm : 2 ≤ m) (t : ℕ) (X : Finset (TorusSite m)) (W : TorusField m) :
    ∑ y, levelShare a L t X y W = actionAtLevel a L t X W := by
  cases t with
  | zero => exact sum_levelShare_level_zero a L X W
  | succ t => exact hS a L t m X W ha hL hm
/-- To compare the share at a vertex, it suffices to match the region and its bonds at the
vertices of every plaquette containing that vertex. -/
theorem levelShare_zero_congr_on {n : ℕ} [NeZero n] (a : ℝ) (L : ℕ) (y : TorusSite n)
    {X X' : Finset (TorusSite n)} {W W' : TorusField n} {P : TorusSite n → Prop} (hclose : ∀ p : TorusPlaquette n,
    y ∈ plaquetteVertices p.1 p.2.1 p.2.2 → ∀ c ∈ plaquetteVertices p.1 p.2.1 p.2.2, P c)
    (hX : ∀ c, P c → (c ∈ X ↔ c ∈ X')) (hW : ∀ x i, P x → P (x + unitStep n i) → W x i = W' x i) :
    levelShare a L 0 X y W = levelShare a L 0 X' y W' := by
  simp only [levelShare, plaquettesIn, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hy : y ∈ plaquetteVertices p.1 p.2.1 p.2.2
  · have hs : (∀ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ X) ↔ ∀ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ X' :=
      forall_congr' fun z => imp_congr_right fun hz => hX z (hclose p hy z hz)
    simp only [plaquetteEnergy, hs, holonomy_eq_on_vertices hW (hclose p hy)]
  · simp [List.count_eq_zero_of_not_mem hy]

open scoped Quaternion
open BlockAverages
def ChartCoordMeasurable : Prop := ∀ (ℓ : StepParameters) (n : ℕ) [NeZero n] (b : TorusBond (n * ℓ.side)),
    MeasurableQuaternion fun p : TorusField n × TorusField (n * ℓ.side) =>
      ((chartCoord ℓ p.1 p.2 b : imaginaryQuaternions) : ℍ[ℝ])
end StepCosts

namespace CoreColumns
variable {n : ℕ} [NeZero n]
def setGap (X X' : Finset (TorusSite n)) : ℕ := sInf {d | ∃ y ∈ X, ∃ y' ∈ X', supDist y y' = d}
def coreWeight (κ : ℝ) (Y : TorusSite n) (X : Finset (TorusSite n)) : ℝ :=
  (X.card : ℝ) * Real.exp (-(κ * (setGap {Y} X : ℝ)))
def columnConstant (rt : ℝ) (Dn : ℕ) : ℝ := Real.exp (rt / 32 * Dn) * (2 / (1 - Real.exp (-(rt / 2 ^ 8)))) ^ 4

-- Shift the exponential by the full interaction range. For nearby cores
-- the exponential is at least one, so this also covers the vacancy bound.
def spinInfluenceBound {I : Type} (Dn : ℕ) (rt : ℝ) (core : I → Finset (TorusSite n)) (z : I → ℝ) (i j : I) : ℝ :=
  8 * z i * ((core i).card * Real.exp (rt / 32 * Dn - rt * setGap (core i) (core j) / 32))

-- A gap beyond this threshold separates the fine supports and gives
-- every observation block room for a locality estimate of radius r.
def nearGap (r : ℕ) : ℕ := 10 * r + 4

theorem setGap_attained {X X' : Finset (TorusSite n)} (hX : X.Nonempty) (hX' : X'.Nonempty) :
    ∃ y ∈ X, ∃ y' ∈ X', supDist y y' = setGap X X' := by
  suffices hne : {d | ∃ y ∈ X, ∃ y' ∈ X', supDist y y' = d}.Nonempty from Nat.sInf_mem hne
  · obtain ⟨y, hy⟩ := hX
    exact match hX' with | ⟨y', hy'⟩ => ⟨_, y, hy, y', hy', rfl⟩
theorem setGap_le {X X' : Finset (TorusSite n)} {y y' : TorusSite n} (hy : y ∈ X) (hy' : y' ∈ X') :
    setGap X X' ≤ supDist y y' := Nat.sInf_le ⟨y, hy, y', hy', rfl⟩
theorem supDist_le_siteDiameter {S : Finset (TorusSite n)} {y z : TorusSite n} (hy : y ∈ S) (hz : z ∈ S) :
    supDist y z ≤ siteDiameter S := (Finset.le_sup (f := fun z => supDist y z) hz).trans
    (Finset.le_sup (f := fun y => S.sup fun z => supDist y z) hy)
theorem setGap_singleton_le (Y : TorusSite n) {X X' : Finset (TorusSite n)} (hX : X.Nonempty) (hX' : X'.Nonempty) :
    setGap {Y} X' ≤ setGap {Y} X + siteDiameter X + setGap X X' := by
  obtain ⟨y₀, hy₀, y, hy, e⟩ := setGap_attained (Finset.singleton_nonempty Y) hX
  obtain ⟨u, hu, v, hv, e'⟩ := setGap_attained hX hX'; rw [← e, ← e', ← Finset.mem_singleton.mp hy₀]
  exact (setGap_le (Finset.mem_singleton_self _) hv).trans ((supDist_triangle y₀ u v).trans (Nat.add_le_add_right
      ((supDist_triangle y₀ y u).trans (Nat.add_le_add le_rfl (supDist_le_siteDiameter hy hu))) _))
theorem sum_gap_le {I : Type} (S : Finset I) (core : I → Finset (TorusSite n)) (X : Finset (TorusSite n))
    (g : I → ℝ) (h : ℕ → ℝ) (gap : I → ℕ) {e K : ℝ} (he : 0 ≤ e) (hg : ∀ i, 0 ≤ g i) (hh : ∀ d, 0 ≤ h d) (hsum : ∀ y,
    ∑ i ∈ S.filter (fun i => y ∈ core i), g i ≤ e) (hsite : ∀ v : TorusSite n, ∑ u : TorusSite n, h (supDist u v) ≤ K)
    (hgap : ∀ i, ∃ u ∈ core i, ∃ v ∈ X, supDist u v = gap i) : ∑ i ∈ S, g i * h (gap i) ≤ X.card * (e * K) := by
  let f := fun (i : I) (u v : TorusSite n) => (if u ∈ core i then g i else 0) * h (supDist u v)
  have hf (i u v) : 0 ≤ f i u v := mul_nonneg (ite_nonneg (hg i) le_rfl) (hh _)
  have hpoint (i) : g i * h (gap i) ≤ ∑ v ∈ X, ∑ u, f i u v := by
    obtain ⟨u, hu, v, hv, huv⟩ := hgap i
    calc
      _ = f i u v := by simp only [f, if_pos hu, huv]
      _ ≤ ∑ y, f i y v := Finset.single_le_sum (f := fun y => f i y v)
        (fun y _ => hf i y v) (Finset.mem_univ u)
      _ ≤ _ := Finset.single_le_sum (f := fun v => ∑ y, f i y v)
        (fun v _ => Finset.sum_nonneg fun y _ => hf i y v) hv
  refine (Finset.sum_le_sum fun i (_ : i ∈ S) => hpoint i).trans ?_; rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v ∈ X, e * K := by
      refine Finset.sum_le_sum fun v _ => ?_; rw [Finset.sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsite v) he); rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_; unfold f
      rw [← Finset.sum_mul, ← Finset.sum_filter]; exact mul_le_mul_of_nonneg_right (hsum u) (hh _)
    _ = _ := by simp

theorem columnSumBound_holds : ∀ (n : ℕ) [NeZero n] (I : Type) [Fintype I] (core : I → Finset (TorusSite n)) (z : I → ℝ)
    (Y : TorusSite n) (rt e : ℝ) (Dn : ℕ),
    0 < rt → (∀ i, (core i).Nonempty) → (∀ i, 0 ≤ z i) →
    (∀ y, ∑ i with y ∈ core i,
      z i * ((core i).card : ℝ) ^ 4 * Real.exp (2 * rt * (siteDiameter (core i) : ℝ)) ≤ e) →
    ∀ j, ∑ i, coreWeight (rt / 2 ^ 6) Y (core i) * spinInfluenceBound Dn rt core z i j ≤
      coreWeight (rt / 2 ^ 6) Y (core j) * (8 * e * columnConstant rt Dn) := by
  intro n _ I _ core z Y rt e Dn hrt hne hz hsum j; let κ := rt / 2 ^ 6
  have hκ : 0 < κ := by unfold κ; positivity
  let T (i : I) := ((core i).card : ℝ)
  let g (i : I) := z i * T i ^ 4 * Real.exp (2 * rt * (siteDiameter (core i) : ℝ))
  have hg0 (i) : 0 ≤ g i := by
    have := hz i
    unfold g; positivity
  let W := Real.exp (-(κ * (setGap {Y} (core j) : ℝ)))
  let h (D : ℕ) := Real.exp (rt / 32 * Dn) * Real.exp (-(κ * D))
  have hh0 (D) : 0 ≤ h D := by unfold h; positivity
  have he0 : 0 ≤ e := by
    obtain ⟨y, _⟩ := hne j; exact le_trans (Finset.sum_nonneg fun i _ => hg0 i) (hsum y)
  have hterm (i) : coreWeight κ Y (core i) * spinInfluenceBound Dn rt core z i j ≤
      W * (8 * g i * h (setGap (core i) (core j))) := by
    let D := setGap (core i) (core j); let dm := siteDiameter (core i)
    have hzi := hz i
    have hTi : 1 ≤ T i := by unfold T; exact_mod_cast Finset.card_pos.mpr (hne i)
    have htri : (setGap {Y} (core j) : ℝ) ≤ setGap {Y} (core i) + dm + D := by
      exact_mod_cast setGap_singleton_le Y (hne i) (hne j)
    have hdecay : Real.exp (-(κ * (setGap {Y} (core i) : ℝ))) *
          Real.exp (rt / 32 * Dn - rt * D / 32) ≤ W * Real.exp (2 * rt * dm) * h D := by
      simp only [W, h, κ, ← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left htri hrt.le, show 0 ≤ rt * (dm : ℝ) by positivity]
    calc
      _ = 8 * z i * T i ^ 2 * (Real.exp (-(κ * (setGap {Y} (core i) : ℝ))) *
          Real.exp (rt / 32 * Dn - rt * D / 32)) := by
            unfold coreWeight spinInfluenceBound T D; ring
      _ ≤ 8 * z i * T i ^ 4 * (W * Real.exp (2 * rt * dm) * h D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hTi (by norm_num)) (by positivity))
          hdecay (by positivity) (by positivity)
      _ = _ := by unfold g D dm; ring
  have hsite (y' : TorusSite n) : ∑ y : TorusSite n, h (supDist y y') ≤ columnConstant rt Dn := by
    unfold h columnConstant; rw [← Finset.mul_sum]
    have hbound := TorusSums.sum_exp_neg_supDist_le y' hκ
    rw [show κ / 4 = rt / 2 ^ 8 by unfold κ; ring] at hbound
    exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  calc ∑ i, coreWeight κ Y (core i) * spinInfluenceBound Dn rt core z i j
      ≤ ∑ i, W * (8 * g i * h (setGap (core i) (core j))) := Finset.sum_le_sum fun i _ => hterm i
    _ = W * 8 * ∑ i, g i * h (setGap (core i) (core j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ W * 8 * ((core j).card * (e * columnConstant rt Dn)) :=
        mul_le_mul_of_nonneg_left
          (sum_gap_le Finset.univ core (core j) g h (fun i => setGap (core i) (core j))
            he0 hg0 hh0 hsum hsite (fun i => setGap_attained (hne i) (hne j))) (by positivity)
    _ = coreWeight κ Y (core j) * (8 * e * columnConstant rt Dn) := by simp only [coreWeight, W]; ring
end CoreColumns
end YangMills.Construction
end
