import YangMills.Polymers.Contours.SitesOfTheTopOfAStep
import YangMills.Polymers.Contours.AZeroFactorKillsTheState
import YangMills.Polymers.Contours.MatchingClasses
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction.StepSettings
open BlockAverages LumpContours TorusFields TorusLumps TopLevelSites StepCosts
variable {m : ℕ} [NeZero m]
theorem mem_hotLumpsOn_iff (p : StepParameters) (hp : p.Admissible) (hdvd : p.side ∣ m)
    (S : Finset (TorusSite m)) (W : TorusField m) (l : Finset (TorusSite m)) :
    l ∈ hotLumpsOn p S W ↔ ∃ x μ ν, μ < ν ∧ p.threshold ≤ curvature W x μ ν ∧
      (∀ z ∈ plaquetteVertices x μ ν, z ∈ S) ∧ ∃ z ∈ plaquetteVertices x μ ν, l = torusLumpOf p z := by
  have hper := period_stepBlockFrame hdvd; refine mem_image_hotLumps_iff hp hdvd hper S (fun x => ?_) W l
  simpa only [Finset.map_eq_image] using! (Finset.mem_map_equiv (s := S) (f := torusSiteEquiv hper) (b := x))
variable {p : StepParameters}
theorem hotLumpsOn_congr (hp : p.Admissible) (hdvd : p.side ∣ m) {W W' : TorusField m} {X : Finset (TorusSite m)}
    (h : ∀ x μ ν, μ < ν → (∀ z ∈ plaquetteVertices x μ ν, z ∈ X) →
      (p.threshold ≤ TorusFields.curvature W x μ ν ↔ p.threshold ≤ TorusFields.curvature W' x μ ν)) :
    hotLumpsOn p X W = hotLumpsOn p X W' := by
  ext l; rw [mem_hotLumpsOn_iff p hp hdvd, mem_hotLumpsOn_iff p hp hdvd]
  constructor <;> rintro ⟨x, μ, ν, hlt, hc, ha, hz⟩
  · exact ⟨x, μ, ν, hlt, (h x μ ν hlt ha).mp hc, ha, hz⟩
  · exact ⟨x, μ, ν, hlt, (h x μ ν hlt ha).mpr hc, ha, hz⟩
theorem hotLumpsOn_subset_torusHotLumps (hp : p.Admissible) (hdvd : p.side ∣ m)
    (S : Finset (TorusSite m)) (W : TorusField m) :
    hotLumpsOn p S W ⊆ torusHotLumps p W := fun {l} hl => by
  obtain ⟨x, μ, ν, h1, h2, -, z, hz, rfl⟩ := (mem_hotLumpsOn_iff p hp hdvd S W l).mp hl
  exact (mem_torusHotLumps_iff p hp hdvd W _).mpr ⟨x, μ, ν, h1, h2, z, hz, rfl⟩
theorem mem_hotLumpsOn_of_mem_chainComponents (hp : p.Admissible) (hdvd : p.side ∣ m) {r : ℕ} (hr : 2 ^ 16 ≤ r)
    {Y X : Finset (TorusSite m)} {W : TorusField m} (hsub : thickening (2 * r) (torusHotSites p W) ⊆ Y)
    (hX : X ∈ chainComponents r Y) {l : Finset (TorusSite m)} (hl : l ∈ torusHotLumps p W)
    {x : TorusSite m} (hxl : x ∈ l) (hxX : x ∈ X) : l ∈ hotLumpsOn p X W := by
  obtain ⟨x₀, μ, ν, h1, h2, z, hz, rfl⟩ := (mem_torusHotLumps_iff p hp hdvd W _).mp hl
  have hzl : z ∈ torusLumpOf p z := mem_torusLumpOf_self z
  refine (mem_hotLumpsOn_iff p hp hdvd X W _).mpr ⟨x₀, μ, ν, h1, h2, fun w hw => ?_, z, hz, rfl⟩
  have hin := thickening_subset_of_mem_chainComponents hp hdvd hr hsub hX hl hxl hxX
  refine hin ((mem_thickening _ _ _).mpr ⟨z, hzl, ?_⟩)
  have := supDist_le_four_of_mem_plaquetteVertices (x₀, μ, ν) hw hz; omega
theorem hotLumpsOn_biUnion_eq_lumpCore (hp : p.Admissible) (hdvd : p.side ∣ m) {r : ℕ} (hr : 2 ^ 16 ≤ r)
    {Y X : Finset (TorusSite m)} {W : TorusField m} (hsub : thickening (2 * r) (torusHotSites p W) ⊆ Y)
    (hX : X ∈ chainComponents r Y) : (hotLumpsOn p X W).biUnion id = lumpCore p W X := by
  ext x; rw [Finset.mem_biUnion, mem_lumpCore]
  refine ⟨fun ⟨l, hl, hxl⟩ => ?_, fun ⟨l, hl, hlX, hxl⟩ =>
    ⟨l, mem_hotLumpsOn_of_mem_chainComponents hp hdvd hr hsub hX hl hxl (hlX hxl), hxl⟩⟩
  have hhot := hotLumpsOn_subset_torusHotLumps hp hdvd X W hl
  obtain ⟨_, _, _, _, _, hall, z, hz, rfl⟩ := (mem_hotLumpsOn_iff p hp hdvd X W l).mp hl
  exact ⟨_, hhot, subset_of_mem_torusHotLumps_of_mem hp hdvd hr hsub hX hhot (mem_torusLumpOf_self z) (hall z hz), hxl⟩
theorem hotNeighbourhoodOn_eq_inter (R : StepSetup) {n : ℕ} [NeZero n] (hp : R.params.Admissible)
    (hdvd : R.params.side ∣ n) (hr : 2 ^ 16 ≤ R.nextRange) {Y X : Finset (TorusSite n)} {V : TorusField n}
    (hsub : thickening (2 * R.nextRange) (torusHotSites R.params V) ⊆ Y)
    (hX : X ∈ chainComponents R.nextRange Y) : hotNeighbourhoodOn R X V = hotCoreSites R V ∩ X := by
  rw [hotNeighbourhoodOn, hotLumpsOn_biUnion_eq_lumpCore hp hdvd hr hsub hX]
  exact thickening_lumpCore_eq_inter hp hdvd hr hsub hX
theorem mem_hotNeighbourhoodOn_iff (R : StepSetup) {n : ℕ} [NeZero n] (hp : R.params.Admissible)
    (hdvd : R.params.side ∣ n) (hr : 2 ^ 16 ≤ R.nextRange) {Y X : Finset (TorusSite n)} {V : TorusField n}
    (hsub : thickening (2 * R.nextRange) (torusHotSites R.params V) ⊆ Y) (hX : X ∈ chainComponents R.nextRange Y)
    {z : TorusSite n} (hz : z ∈ X) : z ∈ hotNeighbourhoodOn R X V ↔ z ∈ hotCoreSites R V := by
  rw [hotNeighbourhoodOn_eq_inter R hp hdvd hr hsub hX, Finset.mem_inter, and_iff_left hz]
theorem hotNeighbourhoodOn_subset (R : StepSetup) {n : ℕ} [NeZero n] (hp : R.params.Admissible)
    (hdvd : R.params.side ∣ n) (hr : 2 ^ 16 ≤ R.nextRange) {Y X : Finset (TorusSite n)} {V : TorusField n}
    (hsub : thickening (2 * R.nextRange) (torusHotSites R.params V) ⊆ Y)
    (hX : X ∈ chainComponents R.nextRange Y) : hotNeighbourhoodOn R X V ⊆ X := by
  rw [hotNeighbourhoodOn_eq_inter R hp hdvd hr hsub hX]; exact Finset.inter_subset_right
end YangMills.Construction.StepSettings

namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages LumpContours TorusFields TorusLumps StepCosts TopLevelSites in
theorem prod_bondKernel_eq (ℓ : StepParameters) (x : ℝ) {n : ℕ} [NeZero n]
    (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n) :
    ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4, bondKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
    (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b c = Real.exp (∑ e : TorusBond n,
    (-(ℓ.coupling * x) * bondFit ℓ W V b e + logPartitionGap (ℓ.coupling * x * meanNorm ℓ W b e))) := by
  have hper (i) : (stepBlockFrame ℓ.side n).period 1 i = n := by
    simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
  rw [Real.exp_sum]; symm
  refine Fintype.prod_equiv ((torusSiteEquiv hper).prodCongr (Equiv.refl (Fin 4))) _ _ fun e => ?_
  have hk := bondKernel_pos_log ℓ x n (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
    (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 e.1, e.2)
  exact (congrArg Real.exp hk.2.symm).trans (Real.exp_log hk.1)
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.CongruentBoxes
open TorusFields TorusLumps StepSettings
variable {n n' : ℕ} [NeZero n] [NeZero n'] {y : TorusSite n} {y' : TorusSite n'} {m : ℕ}
section Sets
variable {A B : Finset (TorusSite n)} {A' B' : Finset (TorusSite n')}
theorem congruentInBoxes_symm (h : CongruentInBoxes A A' y y' m) : CongruentInBoxes A' A y' y m :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩
/-- Membership transfers at nearby offsets as long as neither torus can wrap the two lifts together. -/
theorem mem_iff_of_nearby_offsets (hA : CongruentInBoxes A A' y y' m)
    {δ : ℕ} {p b : Fin 4 → ℤ} (hn : 2 * m + δ < n) (hn' : 2 * m + δ < n')
    (hp : OffsetInBox m p) (hbp : ∀ i, |b i - p i| ≤ (δ : ℤ)) : y + siteOfInt b ∈ A ↔ y' + siteOfInt b ∈ A' := by
  constructor <;> intro hb
  · obtain ⟨a, ha, e⟩ := hA.1 _ hb
    have ea : a = b := offset_eq_of_nearby_lifts hn ha hp hbp e.symm; exact (hA.2.2 b (ea ▸ ha)).mp hb
  · obtain ⟨a, ha, e⟩ := hA.2.1 _ hb
    have ea : a = b := offset_eq_of_nearby_lifts hn' ha hp hbp e.symm; exact (hA.2.2 b (ea ▸ ha)).mpr hb
theorem subset_of_congruentInBoxes (hA : CongruentInBoxes A A' y y' m) (hB : CongruentInBoxes B B' y y' m)
    (h : A ⊆ B) : A' ⊆ B' := fun {z} hz => by
  obtain ⟨a, ha, rfl⟩ := hA.2.1 z hz; exact (hB.2.2 a ha).mp (h ((hA.2.2 a ha).mpr hz))
theorem eq_of_congruentInBoxes_of_congruentInBoxes {C : Finset (TorusSite n')} (h1 : CongruentInBoxes A B' y y' m)
    (h2 : CongruentInBoxes A C y y' m) : B' = C := Finset.Subset.antisymm (subset_of_congruentInBoxes h1 h2
    (Finset.Subset.refl _)) (subset_of_congruentInBoxes h2 h1 (Finset.Subset.refl _))
theorem eq_of_congruentInBoxes_of_eq (hA : CongruentInBoxes A A' y y' m) (hB : CongruentInBoxes B B' y y' m)
    (h : A = B) : A' = B' := eq_of_congruentInBoxes_of_congruentInBoxes hA (h ▸ hB)
theorem congruentInBoxes_union [DecidableEq (TorusSite n)] [DecidableEq (TorusSite n')]
    (hA : CongruentInBoxes A A' y y' m) (hB : CongruentInBoxes B B' y y' m) :
    CongruentInBoxes (A ∪ B) (A' ∪ B') y y' m := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun a ha => ?_⟩
  · exact (Finset.mem_union.mp hz).elim (fun h => hA.1 z h) (fun h => hB.1 z h)
  · exact (Finset.mem_union.mp hz).elim (fun h => hA.2.1 z h) (fun h => hB.2.1 z h)
  · rw [Finset.mem_union, Finset.mem_union, hA.2.2 a ha, hB.2.2 a ha]
end Sets
theorem sameBlockPosition_symm {ℓ : StepParameters} (h : SameBlockPosition ℓ y y') :
    SameBlockPosition ℓ y' y := fun i => by
  have h3 := dvd_neg.mpr (Int.dvd_of_emod_eq_zero (h i) : (ℓ.side : ℤ) ∣ ((y i).cast : ℤ) - ((y' i).cast : ℤ))
  rw [neg_sub] at h3; exact Int.emod_eq_zero_of_dvd h3
theorem fieldsAgreeOnSet_symm {W : TorusField n} {W' : TorusField n'} {X : Finset (TorusSite n)}
    {X' : Finset (TorusSite n')} (hb : CongruentInBoxes X X' y y' m) (hf : FieldsAgreeOnSet W W' y y' m X) :
    FieldsAgreeOnSet W' W y' y m X' := fun b hbb h1 h2 => by
  have e1 : (bondFrom y b).1 ∈ X := (hb.2.2 b.1 hbb.1).mpr h1
  suffices e2 : (bondFrom y b).1 + unitStep n b.2 ∈ X from (hf b hbb e1 e2).symm
  · rw [bondFrom_fst_add_unitStep] at h2 ⊢; exact (hb.2.2 _ hbb.2).mpr h2
-- Distance
theorem eq_of_add_siteOfInt_eq (hn : 2 * m + 2 < n) {a b : Fin 4 → ℤ} (ha : OffsetInBox m a)
    (hb : OffsetInBox m b) (h : y + siteOfInt a = y + siteOfInt b) : a = b := offset_eq_of_box_lifts hn ha hb h
def BallInBox (m ρ : ℕ) (a : Fin 4 → ℤ) : Prop := ∀ e : Fin 4 → ℤ, (∀ i, |e i| ≤ (ρ : ℤ)) → OffsetInBox m (a + e)
def BallsInBox (y : TorusSite n) (m : ℕ) (S : Finset (TorusSite n)) (ρ : ℕ) : Prop :=
  ∀ a, OffsetInBox m a → y + siteOfInt a ∈ S → BallInBox m ρ a
theorem BallsInBox.mono {S S₁ : Finset (TorusSite n)} {ρ ρ₁ : ℕ} (h : BallsInBox y m S ρ) (hs : S₁ ⊆ S)
    (hρ : ρ₁ ≤ ρ) : BallsInBox y m S₁ ρ₁ := fun a ha hx e he =>
  h a ha (hs hx) e fun i => (he i).trans (by exact_mod_cast hρ)
theorem BallsInBox.of_congruent {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} {ρ : ℕ}
    (h : BallsInBox y m S ρ) (hS : CongruentInBoxes S S' y y' m) : BallsInBox y' m S' ρ := fun a ha hx =>
  h a ha ((hS.2.2 a ha).mpr hx)
theorem abs_sub_le_of_supDist_le (hn : 2 * m + 2 < n) {a b : Fin 4 → ℤ} {ρ : ℕ} (ha : BallInBox m ρ a)
    (hb : OffsetInBox m b) (h : supDist (y + siteOfInt a) (y + siteOfInt b) ≤ ρ) : ∀ i, |b i - a i| ≤ (ρ : ℤ) := by
  obtain ⟨e, hρ, he⟩ := exists_offset_of_supDist_le (y + siteOfInt b) (y + siteOfInt a) ρ (by rwa [supDist_comm])
  have : b = a + e := eq_of_add_siteOfInt_eq hn hb (ha e hρ) (by rw [he, add_siteOfInt_add])
  intro i; rw [this]; simpa using hρ i
theorem supDist_le_of_abs_sub_le {a b : Fin 4 → ℤ} {ρ : ℕ} (h : ∀ i, |b i - a i| ≤ (ρ : ℤ)) :
    supDist (y + siteOfInt a) (y + siteOfInt b) ≤ ρ := by
  have e : y + siteOfInt b = y + siteOfInt a + siteOfInt (b - a) := Eq.trans (by simp) (add_siteOfInt_add _ _ _)
  exact e.symm ▸ supDist_add_le_of_offsetInBox _ (h := b - a) h
theorem supDist_le_transfer (hn : 2 * m + 2 < n) {a b : Fin 4 → ℤ} {ρ : ℕ} (ha : BallInBox m ρ a)
    (hb : OffsetInBox m b) (h : supDist (y + siteOfInt a) (y + siteOfInt b) ≤ ρ) : supDist
    (y' + siteOfInt a) (y' + siteOfInt b) ≤ ρ := supDist_le_of_abs_sub_le (abs_sub_le_of_supDist_le hn ha hb h)
/-- A common lift of each point supplies both containment and membership transfer. -/
theorem congruentInBoxes_of_lifts {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} (hn : 2 * m + 2 < n)
    (hn' : 2 * m + 2 < n') (h : ∀ z ∈ S, ∃ a, OffsetInBox m a ∧ z = y + siteOfInt a ∧ y' + siteOfInt a ∈ S')
    (h' : ∀ z ∈ S', ∃ a, OffsetInBox m a ∧ z = y' + siteOfInt a ∧ y + siteOfInt a ∈ S) :
    CongruentInBoxes S S' y y' m := by
  refine ⟨fun z hz => (h z hz).imp fun _ u => ⟨u.1, u.2.1⟩,
    fun z hz => (h' z hz).imp fun _ u => ⟨u.1, u.2.1⟩, fun a ha => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e, hmem⟩ := h _ hz; rwa [eq_of_add_siteOfInt_eq hn ha hb e]
  · obtain ⟨b, hb, e, hmem⟩ := h' _ hz; rwa [eq_of_add_siteOfInt_eq hn' ha hb e]
private theorem mem_thickening_lift {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} {ρ : ℕ}
    (hS : CongruentInBoxes S S' y y' m) (hd : BallsInBox y m S ρ) :
    ∀ z ∈ thickening ρ S, ∃ b, OffsetInBox m b ∧ z = y + siteOfInt b ∧ y' + siteOfInt b ∈ thickening ρ S' := by
  intro z hz; obtain ⟨x, hx, hzx⟩ := (mem_thickening _ _ _).mp hz
  obtain ⟨a, ha, rfl⟩ := hS.1 x hx; obtain ⟨e, hρ, he⟩ := exists_offset_of_supDist_le _ _ _ hzx
  refine ⟨a + e, hd a ha hx e hρ, by rw [he, add_siteOfInt_add], ?_⟩
  refine (mem_thickening _ _ _).mpr ⟨_, (hS.2.2 a ha).mp hx, ?_⟩
  rw [add_siteOfInt_add, supDist_comm]; exact supDist_add_le_of_offsetInBox _ hρ
theorem congruentInBoxes_thickening {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} {ρ : ℕ}
    (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n') (hS : CongruentInBoxes S S' y y' m) (hd : BallsInBox y m S ρ) :
    CongruentInBoxes (thickening ρ S) (thickening ρ S') y y' m := congruentInBoxes_of_lifts hn hn'
    (mem_thickening_lift hS hd) (mem_thickening_lift (congruentInBoxes_symm hS) (hd.of_congruent hS))
section Components
variable {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} {ρ : ℕ}
def boxTranslate (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (z : TorusSite n) : TorusSite n' :=
  if h : ∃ a, OffsetInBox m a ∧ z = y + siteOfInt a then y' + siteOfInt h.choose else 0
theorem boxTranslate_apply (hp : 2 * m + 2 < n) {a : Fin 4 → ℤ} (ha : OffsetInBox m a) :
    boxTranslate y y' m (y + siteOfInt a) = y' + siteOfInt a := by
  have hex : ∃ b, OffsetInBox m b ∧ y + siteOfInt a = y + siteOfInt b := ⟨a, ha, rfl⟩
  rw [boxTranslate, dif_pos hex, ← (eq_of_add_siteOfInt_eq hp ha hex.choose_spec.1 hex.choose_spec.2)]
theorem chainConnected_transfer (hn : 2 * m + 2 < n) (hS : CongruentInBoxes S S' y y' m)
    (hd : BallsInBox y m S ρ) {a b : Fin 4 → ℤ} (ha : OffsetInBox m a) (hb : OffsetInBox m b) (hj : ChainConnected ρ S
    (y + siteOfInt a) (y + siteOfInt b)) : ChainConnected ρ S' (y' + siteOfInt a) (y' + siteOfInt b) := by
  rw [← boxTranslate_apply (y := y) hn ha, ← boxTranslate_apply (y := y) hn hb]
  unfold ChainConnected at hj ⊢; refine Relation.ReflTransGen.lift (boxTranslate y y' m) ?_ _ _ hj
  rintro u v ⟨hu, hv, huv⟩; obtain ⟨c, hc, rfl⟩ := hS.1 u hu
  obtain ⟨e, he, rfl⟩ := hS.1 v hv; rw [Function.onFun, boxTranslate_apply hn hc, boxTranslate_apply hn he]
  exact ⟨(hS.2.2 c hc).mp hu, (hS.2.2 e he).mp hv, supDist_le_transfer hn (hd c hc hu) he huv⟩
theorem exists_congruent_component (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (hS : CongruentInBoxes S S' y y' m) (hd : BallsInBox y m S ρ) {K : Finset (TorusSite n)}
    (hK : K ∈ chainComponents ρ S) : ∃ K' ∈ chainComponents ρ S', CongruentInBoxes K K' y y' m := by
  obtain ⟨x, hx, rfl⟩ := mem_chainComponents.mp hK
  obtain ⟨a, ha, rfl⟩ := hS.1 x hx
  refine ⟨S'.filter (ChainConnected ρ S' (y' + siteOfInt a)), mem_chainComponents.mpr ⟨_, ((hS.2.2 a ha).mp hx), rfl⟩,
    fun z hz => hS.1 z (Finset.mem_filter.mp hz).1, fun z hz => hS.2.1 z (Finset.mem_filter.mp hz).1,
    fun b hb => ?_⟩
  rw [Finset.mem_filter, Finset.mem_filter, hS.2.2 b hb]
  refine and_congr_right fun _ => ⟨chainConnected_transfer hn hS hd ha hb, ?_⟩
  exact chainConnected_transfer hn' (congruentInBoxes_symm hS) (hd.of_congruent hS) ha hb
theorem exists_congruent_component_symm (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (hS : CongruentInBoxes S S' y y' m) (hd : BallsInBox y m S ρ) {K' : Finset (TorusSite n')}
    (hK : K' ∈ chainComponents ρ S') : ∃ K ∈ chainComponents ρ S, CongruentInBoxes K K' y y' m := by
  obtain ⟨K, h1, h2⟩ := exists_congruent_component hn' hn (congruentInBoxes_symm hS) (hd.of_congruent hS) hK
  exact ⟨K, h1, congruentInBoxes_symm h2⟩
theorem prod_eq_prod_of_rel {α β : Type} {A : Finset α} {B : Finset β} (r : α → β → Prop) (f : α → ℝ)
    (g : β → ℝ) (h1 : ∀ a ∈ A, ∃ b ∈ B, r a b) (h2 : ∀ b ∈ B, ∃ a ∈ A, r a b)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, r a b → r a b' → b = b') (hu' : ∀ a ∈ A, ∀ a' ∈ A,
    ∀ b ∈ B, r a b → r a' b → a = a') (hf : ∀ a ∈ A, ∀ b ∈ B, r a b → f a = g b) : ∏ a ∈ A, f a = ∏ b ∈ B, g b := by
  choose φ hφ hφr using h1
  refine Finset.prod_bij (fun a ha => φ a ha) (fun a ha => hφ a ha) (fun a ha a' ha' he => ?_)
    (fun b hb => ?_) (fun a ha => hf a ha _ (hφ a ha) (hφr a ha))
  · exact hu' a ha a' ha' _ (hφ a ha) (hφr a ha) (he ▸ hφr a' ha')
  · exact Exists.elim (h2 b hb) fun a ⟨ha, hr⟩ => ⟨a, ha, hu a ha _ (hφ a ha) b hb (hφr a ha) hr⟩
theorem prod_congruent_components (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (h : CongruentInBoxes S S' y y' m) (hd : BallsInBox y m S ρ)
    (f : Finset (TorusSite n) → ℝ) (g : Finset (TorusSite n') → ℝ)
    (hf : ∀ a ⊆ S, ∀ b ⊆ S', CongruentInBoxes a b y y' m → f a = g b) :
    ∏ a ∈ chainComponents ρ S, f a = ∏ b ∈ chainComponents ρ S', g b :=
  prod_eq_prod_of_rel (fun a b => CongruentInBoxes a b y y' m) f g
    (fun _ => exists_congruent_component hn hn' h hd) (fun _ => exists_congruent_component_symm hn hn' h hd)
    (fun _ _ _ _ _ _ r r' => eq_of_congruentInBoxes_of_congruentInBoxes r r')
    (fun _ _ _ _ _ _ r r' => eq_of_congruentInBoxes_of_congruentInBoxes (congruentInBoxes_symm r) (congruentInBoxes_symm r'))
    (fun a ha b hb => hf a (subset_of_mem_chainComponents ha) b (subset_of_mem_chainComponents hb))
/-- Reindex both products by their common coordinates. -/
theorem prod_common_indices {ι α β : Type} {s : Finset α} {t : Finset β} (P : ι → Prop) (u : ι → α) (v : ι → β)
    {f : α → ℝ} {g : β → ℝ} (hu : ∀ a b, P a → P b → u a = u b → a = b) (hv : ∀ a b, P a → P b → v a = v b → a = b)
    (hs : ∀ x ∈ s, ∃ i, P i ∧ x = u i) (ht : ∀ z ∈ t, ∃ i, P i ∧ z = v i) (hm : ∀ i, P i → (u i ∈ s ↔ v i ∈ t))
    (he : ∀ i, P i → u i ∈ s → f (u i) = g (v i)) : ∏ x ∈ s, f x = ∏ z ∈ t, g z := by
  refine prod_eq_prod_of_rel (fun x z => ∃ i, P i ∧ x = u i ∧ z = v i) f g ?_ ?_ ?_ ?_ ?_
  · intro x hx; obtain ⟨i, hi, rfl⟩ := hs x hx; exact ⟨_, (hm i hi).mp hx, i, hi, rfl, rfl⟩
  · intro z hz; obtain ⟨i, hi, rfl⟩ := ht z hz; exact ⟨_, (hm i hi).mpr hz, i, hi, rfl, rfl⟩
  · rintro _ _ _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, e, rfl⟩; exact congrArg v (hu a b ha hb e)
  · rintro _ _ _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, e⟩; exact congrArg u (hv a b ha hb e)
  · rintro _ hx _ _ ⟨i, hi, rfl, rfl⟩; exact he i hi hx
theorem prod_congruent_sites (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n') (h : CongruentInBoxes S S' y y' m)
    (f : TorusSite n → ℝ) (g : TorusSite n' → ℝ) (hf : ∀ a, OffsetInBox m a → y + siteOfInt a ∈ S → f
    (y + siteOfInt a) = g (y' + siteOfInt a)) : ∏ z ∈ S, f z = ∏ z ∈ S', g z := prod_common_indices (OffsetInBox m)
    (fun a => y + siteOfInt a) (fun a => y' + siteOfInt a) (fun _ _ ha hb e => eq_of_add_siteOfInt_eq hn ha hb e)
    (fun _ _ ha hb e => eq_of_add_siteOfInt_eq hn' ha hb e) h.1 h.2.1 h.2.2 hf
end Components
-- Lumps
variable {ℓ : StepParameters} {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')}
  {W : TorusField n} {W' : TorusField n'}
theorem holonomy_eq_of_fieldsAgreeOnSet (hf : FieldsAgreeOnSet W W' y y' m S) (a : Fin 4 → ℤ) (μ ν : Fin 4)
    (h : ∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m (a + d) ∧ y + siteOfInt (a + d) ∈ S) :
    holonomy W (y + siteOfInt a) μ ν = holonomy W' (y' + siteOfInt a) μ ν := by
  have d0 := h 0 (by simp [plaquetteOffsets])
  have d1 := h (Pi.single μ 1) (by simp [plaquetteOffsets])
  have d2 := h (Pi.single ν 1) (by simp [plaquetteOffsets])
  have d3 := h (Pi.single μ 1 + Pi.single ν 1) (by simp [plaquetteOffsets])
  rw [add_zero] at d0
  have edge (c : Fin 4 → ℤ) (i : Fin 4) (hc : OffsetInBox m c ∧ y + siteOfInt c ∈ S)
      (he : OffsetInBox m (c + Pi.single i 1) ∧ y + siteOfInt (c + Pi.single i 1) ∈ S) :
      W (y + siteOfInt c) i = W' (y' + siteOfInt c) i :=
    hf (c, i) ⟨hc.1, he.1⟩ hc.2 (by rw [bondFrom_fst_add_unitStep]; exact he.2)
  have e2 := edge _ ν d1 (by rw [add_assoc]; exact d3)
  have e3 := edge _ μ d2 (by rw [add_assoc, add_comm (Pi.single ν 1)]; exact d3)
  simp only [holonomy, unitStep_eq_siteOfInt]
  rw [add_siteOfInt_add, add_siteOfInt_add] at e2 e3; rw [edge a μ d0 d1, e2, e3, edge a ν d0 d2]
theorem curvature_eq_of_fieldsAgreeOnSet (hf : FieldsAgreeOnSet W W' y y' m S) (a : Fin 4 → ℤ) (μ ν : Fin 4)
    (h : ∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m (a + d) ∧ y + siteOfInt (a + d) ∈ S) :
    curvature W (y + siteOfInt a) μ ν = curvature W' (y' + siteOfInt a) μ ν := by
  unfold curvature; rw [holonomy_eq_of_fieldsAgreeOnSet hf a μ ν h]
theorem plaquette_offsets_mem (hn : 2 * m + 2 < n) (hS : ∀ z ∈ S, ∃ a, OffsetInBox m a ∧ z = y + siteOfInt a)
    {a : Fin 4 → ℤ} {μ ν : Fin 4} (ha : OffsetInBox m a) (hc : ∀ z ∈ plaquetteVertices (y + siteOfInt a) μ ν, z ∈ S) :
    ∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m (a + d) ∧ y + siteOfInt (a + d) ∈ S := fun d hd => by
  have hin : y + siteOfInt (a + d) ∈ S := by
    rw [add_siteOfInt_add]; exact hc _ ((mem_plaquetteVertices_iff_offset _ _ _ _).mpr ⟨d, hd, rfl⟩)
  obtain ⟨b, hb, he⟩ := hS _ hin
  have hab : a + d = b := by
    apply (offset_eq_of_nearby_lifts hn hb ha ?_ he.symm).symm; intro i
    simpa only [Pi.add_apply, add_sub_cancel_left, Nat.cast_ofNat] using abs_le_two_of_mem_plaquetteOffsets hd i
  rw [hab] at hin ⊢; exact ⟨hb, hin⟩
theorem exists_hot_lump_transfer (hfit : ℓ.Admissible) (hL : ℓ.side ∣ n) (hL' : ℓ.side ∣ n') (hn : 2 * m + 2 < n)
    (hn' : 2 * m + 2 < n') (hS : CongruentInBoxes S S' y y' m) (hf : FieldsAgreeOnSet W W' y y' m S)
    {l : Finset (TorusSite n)} (hl : l ∈ hotLumpsOn ℓ S W) : ∃ a, OffsetInBox m a ∧ y + siteOfInt a ∈
    S ∧ l = torusLumpOf ℓ (y + siteOfInt a) ∧ torusLumpOf ℓ (y' + siteOfInt a) ∈ hotLumpsOn ℓ S' W' := by
  obtain ⟨x, μ, ν, hlt, hcur, hall, z, hz, rfl⟩ := (mem_hotLumpsOn_iff ℓ hfit hL S W l).mp hl
  obtain ⟨a, ha, rfl⟩ := hS.1 x (hall x (by simp [plaquetteVertices]))
  have hco := plaquette_offsets_mem hn hS.1 ha hall
  obtain ⟨d, hd, rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp hz
  rw [← add_siteOfInt_add]; obtain ⟨h1, h2⟩ := hco d hd
  refine ⟨a + d, h1, h2, rfl, (mem_hotLumpsOn_iff ℓ hfit hL' S' W' _).mpr
    ⟨y' + siteOfInt a, μ, ν, hlt, ?_, ?_, y' + siteOfInt (a + d), ?_, rfl⟩⟩
  · rwa [← curvature_eq_of_fieldsAgreeOnSet hf a μ ν hco]
  · intro w hw; obtain ⟨d', hd', rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp hw
    rw [← add_siteOfInt_add]; exact (hS.2.2 _ (hco d' hd').1).mp (hco d' hd').2
  · rw [add_siteOfInt_add]; exact (mem_plaquetteVertices_iff_offset _ _ _ _).mpr ⟨d, hd, rfl⟩
theorem mem_torusLumpOf_transfer (hfit : ℓ.Admissible) (hL : ℓ.side ∣ n) (hL' : ℓ.side ∣ n')
    (hbig : 2 ^ 17 < n) (hb : SameBlockPosition ℓ y y') {a e : Fin 4 → ℤ} (he : ∀ i, |e i| ≤ 2 ^ 15)
    (h : y + siteOfInt (a + e) ∈ torusLumpOf ℓ (y + siteOfInt a)) :
    y' + siteOfInt (a + e) ∈ torusLumpOf ℓ (y' + siteOfInt a) := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (lumpCorner_eq_of_sameBlockPosition hfit hL hL' hbig hb a e he (Finset.mem_filter.mp h).2.symm).symm⟩
theorem exists_offset_of_mem_torusLumpOf (hfit : ℓ.Admissible) (hL : ℓ.side ∣ n) {x z : TorusSite n}
    (h : z ∈ torusLumpOf ℓ x) : ∃ e : Fin 4 → ℤ, (∀ i, |e i| ≤ (2 ^ 15 : ℕ)) ∧ z = x + siteOfInt e := by
  exact exists_offset_of_supDist_le z x _ (supDist_lt_of_lumpCorner_eq hfit hL (Finset.mem_filter.mp h).2.symm).le
theorem congruentInBoxes_hotLumps (hfit : ℓ.Admissible) (hL : ℓ.side ∣ n) (hL' : ℓ.side ∣ n')
    (hbig : 2 ^ 17 < n) (hbig' : 2 ^ 17 < n') (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (hb : SameBlockPosition ℓ y y') (hS : CongruentInBoxes S S' y y' m) (hf : FieldsAgreeOnSet W W' y y' m S)
    (hd : BallsInBox y m ((hotLumpsOn ℓ S W).biUnion id) (2 ^ 15)) :
    CongruentInBoxes ((hotLumpsOn ℓ S W).biUnion id) ((hotLumpsOn ℓ S' W').biUnion id) y y' m := by
  refine congruentInBoxes_of_lifts hn hn' (@fun z hz => ?_) (@fun z hz => ?_)
  · obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, ha, -, rfl, hl'⟩ := exists_hot_lump_transfer hfit hL hL' hn hn' hS hf hl
    obtain ⟨e, he, rfl⟩ := exists_offset_of_mem_torusLumpOf hfit hL hzl
    refine ⟨a + e, hd a ha (Finset.mem_biUnion.mpr ⟨_, hl, mem_torusLumpOf_self _⟩) e he, by rw [add_siteOfInt_add],
      Finset.mem_biUnion.mpr ⟨_, hl', ?_⟩⟩
    rw [← add_siteOfInt_add] at hzl
    exact mem_torusLumpOf_transfer hfit hL hL' hbig hb (fun i => by simpa using he i) hzl
  · obtain ⟨l', hl', hzl⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, ha, -, rfl, hl⟩ := exists_hot_lump_transfer hfit hL' hL hn' hn
      (congruentInBoxes_symm hS) (fieldsAgreeOnSet_symm hS hf) hl'
    obtain ⟨e, he, rfl⟩ := exists_offset_of_mem_torusLumpOf hfit hL' hzl
    refine ⟨a + e, hd a ha (Finset.mem_biUnion.mpr ⟨_, hl, mem_torusLumpOf_self _⟩) e he, by rw [add_siteOfInt_add],
      Finset.mem_biUnion.mpr ⟨_, hl, ?_⟩⟩
    rw [← add_siteOfInt_add] at hzl
    exact mem_torusLumpOf_transfer hfit hL' hL hbig' (sameBlockPosition_symm hb) (fun i => by simpa using he i) hzl
end YangMills.Construction.CongruentBoxes

namespace YangMills.Construction.CongruentBoxes
open TorusFields TorusLumps StepSettings BlockPlaces
variable {n n' : ℕ} [NeZero n] [NeZero n'] {L : ℕ} [NeZero L]
def blockCentre (L : ℕ) (y : TorusSite n) : TorusSite (n * L) := siteOfInt fun i => (L : ℤ) * ((y i).cast : ℤ)
def coarseOffset (L : ℕ) (h : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => (h i + ((L : ℤ) - 1) / 2) / (L : ℤ)
def offsetInBlock (L : ℕ) [NeZero L] (h : Fin 4 → ℤ) : BlockOffset L :=
  fun i => Fin.ofNat L (((h i + ((L : ℤ) - 1) / 2) % (L : ℤ)).toNat)
def refinedOffset (L : ℕ) (a : Fin 4 → ℤ) (o : BlockOffset L) : Fin 4 → ℤ :=
  fun i => (L : ℤ) * a i + (((o i : ℕ) : ℤ) - ((L : ℤ) - 1) / 2)
def refinedRadius (L m : ℕ) : ℕ := L * m + (L - 1) / 2
theorem side_pos_int : (0 : ℤ) < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
theorem siteOffset_siteOfInt (c : Fin 4 → ℤ) :
    siteOffset (siteOfInt c : TorusSite (n * L)) = offsetInBlock L c := funext fun i => by
  simp only [siteOffset, offsetInBlock, siteOfInt]; rw [shiftedResidue]
theorem blockCentre_add_siteOfInt (y : TorusSite n) (h : Fin 4 → ℤ) :
    blockCentre L y + siteOfInt h = siteOfInt (fun i => (L : ℤ) * ((y i).cast : ℤ) + h i) := funext fun i => by
  simp [blockCentre, siteOfInt]
theorem parentBlock_blockCentre_add (y : TorusSite n) (h : Fin 4 → ℤ) :
    parentBlock L (blockCentre L y + siteOfInt h : TorusSite (n * L)) = y + siteOfInt (coarseOffset L h) := by
  rw [blockCentre_add_siteOfInt]; funext i
  simp only [parentBlock, siteOfInt, coarseOffset, Pi.add_apply, parentBlock_intCast]
  have hL : (0 : ℤ) < L := side_pos_int
  rw [add_assoc, add_comm ((L : ℤ) * _), Int.add_mul_ediv_left _ _ hL.ne']
  push_cast; exact add_comm _ _
theorem siteOffset_blockCentre_add (y : TorusSite n) (h : Fin 4 → ℤ) :
    siteOffset (blockCentre L y + siteOfInt h : TorusSite (n * L)) = offsetInBlock L h := by
  rw [blockCentre_add_siteOfInt, siteOffset_siteOfInt]; funext i
  simp only [offsetInBlock]; rw [add_assoc, add_comm ((L : ℤ) * _), Int.add_mul_emod_self_left]
theorem intCast_mul_congr {c c' : ℤ} (h : (c : ZMod n) = c') :
    (((L : ℤ) * c : ℤ) : ZMod (n * L)) = (((L : ℤ) * c' : ℤ) : ZMod (n * L)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢; obtain ⟨k, hk⟩ := h; refine ⟨k, ?_⟩
  push_cast; linear_combination (L : ℤ) * hk
theorem blockCentre_add (y : TorusSite n) (a : Fin 4 → ℤ) :
    blockCentre L (y + siteOfInt a) = blockCentre L y + siteOfInt (fun i => (L : ℤ) * a i) := by
  rw [blockCentre_add_siteOfInt]; funext i; simp only [blockCentre, siteOfInt]
  rw [← mul_add]; exact intCast_mul_congr (by simp [siteOfInt])
theorem blockSite_eq_blockCentre_add (y : TorusSite n) (o : BlockOffset L) :
    (blockSite y o : TorusSite (n * L)) = blockCentre L y + siteOfInt (refinedOffset L 0 o) := by
  rw [blockCentre_add_siteOfInt]; funext i; simp [blockSite, refinedOffset, siteOfInt]
theorem blockSite_add_eq (y : TorusSite n) (a : Fin 4 → ℤ) (o : BlockOffset L) :
    (blockSite (y + siteOfInt a) o : TorusSite (n * L)) = blockCentre L y + siteOfInt (refinedOffset L a o) := by
  rw [blockSite_eq_blockCentre_add, blockCentre_add, add_assoc, ← siteOfInt_add]; congr 2
  funext i; simp [refinedOffset]
theorem coarseOffset_refinedOffset (a : Fin 4 → ℤ) (o : BlockOffset L) :
    coarseOffset L (refinedOffset L a o) = a := funext fun i => by
  simp only [coarseOffset, refinedOffset]
  have hL : (0 : ℤ) < L := side_pos_int
  rw [add_assoc, sub_add_cancel, add_comm, Int.add_mul_ediv_left _ _ hL.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (o i).2), zero_add]
section OddSide
variable (hL : Odd L)
include hL
theorem natCast_half : (((L - 1) / 2 : ℕ) : ℤ) = ((L : ℤ) - 1) / 2 := by
  simp only [Int.natCast_ediv, Nat.cast_sub (show 1 ≤ L from hL.pos), Nat.cast_ofNat, Nat.cast_one]
theorem offsetInBox_refinedRadius_iff {m : ℕ} {h : Fin 4 → ℤ} :
    OffsetInBox (refinedRadius L m) h ↔ OffsetInBox m (coarseOffset L h) := by
  have hpos : (0 : ℤ) < L := side_pos_int
  have div_le (u v : ℤ) : u / (L : ℤ) ≤ v ↔ u < (v + 1) * (L : ℤ) :=
    Int.lt_add_one_iff.symm.trans (Int.ediv_lt_iff_lt_mul hpos)
  unfold OffsetInBox coarseOffset refinedRadius; refine forall_congr' fun i => ?_
  rw [Nat.cast_add, Nat.cast_mul, natCast_half hL, abs_le, abs_le, Int.le_ediv_iff_mul_le hpos, div_le,
    add_mul, one_mul, neg_mul, mul_comm (m : ℤ)]
  obtain ⟨s, hs⟩ := hL; omega
theorem offsetInBox_refinedOffset {m : ℕ} {a : Fin 4 → ℤ} (ha : OffsetInBox m a) (o : BlockOffset L) :
    OffsetInBox (refinedRadius L m) (refinedOffset L a o) :=
  (offsetInBox_refinedRadius_iff hL).mpr (by rwa [coarseOffset_refinedOffset])
end OddSide
theorem abs_coarseOffset_add_sub_le {h e : Fin 4 → ℤ} {ρ : ℕ} {i : Fin 4} (he : |e i| + L ≤ (L : ℤ) * ρ) :
    |coarseOffset L (h + e) i - coarseOffset L h i| ≤ (ρ : ℤ) := by
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  simp only [coarseOffset, Pi.add_apply]; rw [add_right_comm, abs_sub_comm, Int.abs_eq_natAbs]
  have hb : (e i).natAbs + L ≤ L * ρ := by rw [Int.abs_eq_natAbs] at he; exact_mod_cast he
  exact_mod_cast (TorusBalls.natAbs_ediv_sub_ediv_add_le L hL (h i + ((L : ℤ) - 1) / 2) (e i)).trans
    (by rw [← Nat.add_div_right _ hL]; exact Nat.div_le_of_le_mul hb)
theorem refinedRadius_lt_side (hL : Odd L) {m : ℕ} (hn : 2 * m + 2 < n) : 2 * refinedRadius L m + 2 < n * L := by
  have bound : (2 * m + 3) * L ≤ n * L := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, mul_assoc, mul_comm m] at bound; unfold refinedRadius
  have := hL.pos; omega
section SitesOfBlocks
variable {y : TorusSite n} {y' : TorusSite n'} {m : ℕ} {Z : Finset (TorusSite n)} {Z' : Finset (TorusSite n')}
theorem mem_sitesInBlocks {x : TorusSite (n * L)} : x ∈ sitesInBlocks L Z ↔ parentBlock L x ∈ Z := by
  simp [sitesInBlocks]
theorem exists_refinedOffset_of_parentBlock (hL : Odd L) {x : TorusSite (n * L)}
    (h : ∃ a, OffsetInBox m a ∧ parentBlock L x = y + siteOfInt a) :
    ∃ b, OffsetInBox (refinedRadius L m) b ∧ x = blockCentre L y + siteOfInt b := by
  obtain ⟨a, ha, he⟩ := h; refine ⟨_, offsetInBox_refinedOffset hL ha (siteOffset x), ?_⟩
  rw [← blockSite_add_eq, ← he, blockSite_parentBlock_siteOffset]
theorem congruentInBoxes_sitesInBlocks (hL : Odd L) (hZ : CongruentInBoxes Z Z' y y' m) : CongruentInBoxes
    (sitesInBlocks L Z) (sitesInBlocks L Z') (blockCentre L y) (blockCentre L y') (refinedRadius L m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun h hh => ?_⟩
  · exact exists_refinedOffset_of_parentBlock hL (hZ.1 _ (mem_sitesInBlocks.mp hx))
  · exact exists_refinedOffset_of_parentBlock hL (hZ.2.1 _ (mem_sitesInBlocks.mp hx))
  · rw [mem_sitesInBlocks, mem_sitesInBlocks, parentBlock_blockCentre_add, parentBlock_blockCentre_add]
    exact hZ.2.2 _ ((offsetInBox_refinedRadius_iff hL).mp hh)
theorem ballsInBox_sitesInBlocks (hL : Odd L) {ρ ρ' : ℕ} (hρ : ρ' + L ≤ L * ρ) (hZ : BallsInBox y m Z ρ) :
    BallsInBox (blockCentre L y) (refinedRadius L m) (sitesInBlocks L Z) ρ' := fun h hh hx e he => by
  have hb := (offsetInBox_refinedRadius_iff hL).mp hh
  have hin : y + siteOfInt (coarseOffset L h) ∈ Z := by
    rw [← parentBlock_blockCentre_add]; exact mem_sitesInBlocks.mp hx
  refine (offsetInBox_refinedRadius_iff hL).mpr ?_
  have key (i) : |coarseOffset L (h + e) i - coarseOffset L h i| ≤ (ρ : ℤ) :=
    abs_coarseOffset_add_sub_le ((add_le_add (he i) (le_refl (L : ℤ))).trans (by exact_mod_cast hρ))
  simpa using hZ _ hb hin (coarseOffset L (h + e) - coarseOffset L h) key
end SitesOfBlocks
theorem supDist_le_mul_parentBlock_add (u v : TorusSite (n * L)) :
    _root_.YangMills.Construction.TorusFields.supDist u v ≤ L * _root_.YangMills.Construction.TorusFields.supDist (parentBlock L u) (parentBlock L v) + L := by
  obtain ⟨a, ha, hb⟩ := exists_offset_of_supDist (parentBlock L u) (parentBlock L v)
  let w := blockSite (parentBlock L v) (siteOffset u)
  have hsame : parentBlock L w = parentBlock L v := parentBlock_blockSite _ _
  refine (TorusFields.supDist_triangle u w v).trans (Nat.add_le_add ?_ (sameParent_supDist_le hsame))
  have hw : w = u + siteOfInt (fun i => (L : ℤ) * a i) := by
    unfold w
    rw [ha, blockSite_eq_blockCentre_add, blockCentre_add, add_right_comm, ← blockSite_eq_blockCentre_add,
      blockSite_parentBlock_siteOffset]
  rw [hw]; refine TorusFields.supDist_add_siteOfInt_le _ _ _ fun i => ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hb i)
end YangMills.Construction.CongruentBoxes

namespace YangMills.Construction.CongruentAdmission
open BlockAverages LumpContours StepSettings CongruentBoxes TopLevelSites
open TorusLumps (BlockOffset)
variable {L : ℕ} [NeZero L]
theorem refinedOffset_mem_centredCube (hL : Odd L) (o : BlockOffset L) : refinedOffset L 0 o ∈ centredCube L := by
  have h := offsetInBox_refinedOffset hL (m := 0) (a := 0) (by intro i; simp) o
  rw [mem_centredCube_iff]
  simpa only [TorusFields.OffsetInBox, refinedRadius, mul_zero, zero_add, natCast_half hL, abs_le, halfWidth] using h

end YangMills.Construction.CongruentAdmission

namespace YangMills.Construction.InBoxTransfer
open BlockAverages LumpContours TorusFields CongruentBoxes
theorem exists_split_of_offsetInBox {L : ℕ} [NeZero L] (hodd : Odd L) {M : ℕ} {a : Fin 4 → ℤ}
    (ha : OffsetInBox (refinedRadius L M) a) :
    ∃ h o, OffsetInBox M h ∧ o ∈ centredCube L ∧ a = (fun i => (L : ℤ) * h i + o i) ∧ coarseOffset L a = h := by
  refine ⟨coarseOffset L a, fun i => offsetFromCentre L (a i), (offsetInBox_refinedRadius_iff hodd).mp ha,
    (TopLevelSites.mem_centredCube_iff _).2 (fun i =>
      abs_le.mp (TorusLumps.offsetFromCentre_spec hodd.pos hodd (a i)).2), funext fun i => ?_, rfl⟩
  unfold coarseOffset offsetFromCentre; linarith only [Int.mul_ediv_add_emod (a i + ((L : ℤ) - 1) / 2) (L : ℤ)]
end YangMills.Construction.InBoxTransfer

namespace YangMills.Construction.TorusBlocks
open TorusFields TorusLumps
variable {n : ℕ} [NeZero n]
def blockCentreSite (L : ℕ) (Y : TorusSite n) : TorusSite (n * L) := siteOfInt fun k => (L : ℤ) * ((Y k).cast : ℤ)
-- Arithmetic
variable {L : ℕ} [NeZero L]
theorem parentBlock_blockCentreSite (hL : Odd L) (Y : TorusSite n) : parentBlock L (blockCentreSite L Y) = Y := by
  funext i; have hL : 0 < (L : ℤ) := by exact_mod_cast hL.pos
  have h := parentBlock_intCast_of_offset (n := n) (L := L) ((Y i).cast : ℤ) 0 (by rw [abs_zero]; omega)
  rwa [add_zero, ZMod.intCast_zmod_cast] at h
theorem supDist_parentBlock_le (hL : Odd L) (x x' : TorusSite (n * L)) :
    supDist (parentBlock L x) (parentBlock L x') ≤ supDist x x' + 1 := by
  exact (TorusBalls.supDist_parentBlock_le_div_add_one L x x').trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
theorem mul_supDist_parentBlock_le (hL : Odd L) (x x' : TorusSite (n * L)) :
    L * supDist (parentBlock L x) (parentBlock L x') ≤ supDist x x' + L := by
  apply ExponentialSums.supDist_parentBlock_le
theorem supDist_le_mul_supDist_parentBlock_add_one (hL : Odd L) (x x' : TorusSite (n * L)) :
    supDist x x' ≤ L * (supDist (parentBlock L x) (parentBlock L x') + 1) := by
  simpa only [Nat.mul_add, Nat.mul_one] using CongruentBoxes.supDist_le_mul_parentBlock_add x x'
end YangMills.Construction.TorusBlocks

namespace YangMills.Construction
open BlockAverages LumpContours TorusFields TorusLumps StepCosts
namespace HoledShares
variable {ℓ : StepParameters} {n n' : ℕ} [NeZero n] [NeZero n']
theorem holonomy_eq_of_fieldsAgreeNear {U : TorusField n} {U' : TorusField n'} {x : TorusSite n} {x' : TorusSite n'}
    {m : ℕ} (hagree : FieldsAgreeNear U U' x x' m) (b : Fin 4 → ℤ) (μ ν : Fin 4) (h : ∀ d ∈ plaquetteOffsets μ ν,
    OffsetInBox m (b + d)) : holonomy U (x + siteOfInt b) μ ν = holonomy U' (x' + siteOfInt b) μ ν := by
  refine CongruentBoxes.holonomy_eq_of_fieldsAgreeOnSet (S := Finset.univ) ?_ b μ ν
    (fun d hd => ⟨h d hd, Finset.mem_univ _⟩)
  exact fun c hc _ _ => hagree c hc
private theorem mem_thickening_of_fieldsAgreeNear (hadm : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hLn' : ℓ.side ∣ n')
    {U : TorusField n} {U' : TorusField n'} {x : TorusSite n} {x' : TorusSite n'} {m : ℕ} (hm : 2 ^ 16 ≤ m)
    (hn : 2 * m + 2 < n) (hagree : FieldsAgreeNear U U' x x' m) (hblock : SameBlockPosition ℓ x x') (h : Fin 4 → ℤ)
    (hbox : OffsetInBox (m - 2 ^ 16) h) (hz : x + siteOfInt h ∈ thickening lumpRange (torusHotSites ℓ U)) :
    x' + siteOfInt h ∈ thickening lumpRange (torusHotSites ℓ U') := by
  obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨e, hew, he⟩ := exists_offset_of_supDist_le u (x + siteOfInt h) lumpRange (by rwa [supDist_comm])
  obtain ⟨l, hl, hul⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨w, μ, ν, hlt, hhot, z, hzc, rfl⟩ := (mem_torusHotLumps_iff ℓ hadm hLn U l).mp hl
  have hcorner : lumpCorner ℓ u = lumpCorner ℓ z := (Finset.mem_filter.mp hul).2
  obtain ⟨e₁, he₁w, he₁⟩ := CongruentBoxes.exists_offset_of_mem_torusLumpOf hadm hLn
    (x := u) (z := z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcorner.symm⟩)
  obtain ⟨d, hdm, hzd⟩ := (mem_plaquetteVertices_iff_offset w z μ ν).mp hzc
  set a : Fin 4 → ℤ := h + e with ha
  have hua : u = x + siteOfInt a := by rw [he, add_assoc, ← siteOfInt_add]
  have hza : z = x + siteOfInt (a + e₁) := by rwa [add_siteOfInt_add, ← hua]
  set b : Fin 4 → ℤ := a + e₁ - d with hbd
  have hwb : w = x + siteOfInt b := by
    suffices h1 : x + siteOfInt b + siteOfInt d = w + siteOfInt d from (add_right_cancel h1).symm
    · rw [← add_siteOfInt_add, hbd, sub_add_cancel, ← hza, hzd]
  have hin : ∀ d' ∈ plaquetteOffsets μ ν, OffsetInBox m (b + d') := fun d' hd' i => by
    have h1 := hbox i; have h2 := hew i
    have h3 := he₁w i; have h4 := abs_le_two_of_mem_plaquetteOffsets hdm i
    have h5 := abs_le_two_of_mem_plaquetteOffsets hd' i
    simp only [hbd, ha, Pi.add_apply, Pi.sub_apply]; rw [abs_le] at h1 h2 h3 h4 h5 ⊢
    norm_num [lumpRange] at h2 h3; omega
  have hhot' : ℓ.threshold ≤ curvature U' (x' + siteOfInt b) μ ν := by
    unfold curvature at hhot ⊢; rwa [hwb, holonomy_eq_of_fieldsAgreeNear hagree b μ ν hin] at hhot
  have hzc' : x' + siteOfInt (a + e₁) ∈ plaquetteVertices (x' + siteOfInt b) μ ν := by
    refine (mem_plaquetteVertices_iff_offset _ _ μ ν).mpr ⟨d, hdm, ?_⟩
    rw [← add_siteOfInt_add, hbd, sub_add_cancel]
  have hl' : torusLumpOf ℓ (x' + siteOfInt (a + e₁)) ∈ torusHotLumps ℓ U' :=
    (mem_torusHotLumps_iff ℓ hadm hLn' U' _).mpr ⟨_, μ, ν, hlt, hhot', _, hzc', rfl⟩
  have hbig : 2 ^ 17 < n := by omega
  have hk : lumpCorner ℓ (x + siteOfInt a) = lumpCorner ℓ (x + siteOfInt (a + e₁)) := by rwa [← hua, ← hza]
  have hk' := lumpCorner_eq_of_sameBlockPosition hadm hLn hLn' hbig hblock a e₁ he₁w hk
  have hu' : x' + siteOfInt a ∈ torusHotSites ℓ U' :=
    Finset.mem_biUnion.mpr ⟨_, hl', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hu', ?_⟩
  have : x' + siteOfInt a = x' + siteOfInt h + siteOfInt e := by rw [ha, add_siteOfInt_add]
  exact this.symm ▸ supDist_add_le_of_offsetInBox _ hew
theorem mem_thickening_iff_of_fieldsAgreeNear (hadm : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    (hLn' : ℓ.side ∣ n') {U : TorusField n} {U' : TorusField n'}
    {x : TorusSite n} {x' : TorusSite n'} {m : ℕ} (hm : 2 ^ 16 ≤ m) (hn : 2 * m + 2 < n)
    (hn' : 2 * m + 2 < n') (hagree : FieldsAgreeNear U U' x x' m) (hblock : SameBlockPosition ℓ x x')
    (h : Fin 4 → ℤ) (hbox : OffsetInBox (m - 2 ^ 16) h) : x + siteOfInt h ∈ thickening lumpRange (torusHotSites ℓ U) ↔
      x' + siteOfInt h ∈ thickening lumpRange (torusHotSites ℓ U') :=
  ⟨mem_thickening_of_fieldsAgreeNear hadm hLn hLn' hm hn hagree hblock h hbox,
   mem_thickening_of_fieldsAgreeNear hadm hLn' hLn hm hn'
     (fun b hb => (hagree b hb).symm) (CongruentBoxes.sameBlockPosition_symm hblock) h hbox⟩
theorem plaquetteVertices_eq_map (w : TorusSite n) (μ ν : Fin 4) :
    plaquetteVertices w μ ν = (plaquetteOffsets μ ν).map fun d => w + siteOfInt d := by
  simp [plaquetteVertices, plaquetteOffsets, siteOfInt_zero_offset, siteOfInt_add,
    unitStep_eq_siteOfInt, add_assoc]
/-- Index the incident plaquettes by their direction pair and the corner at x.
Repeated corners on a small torus count with multiplicity. -/
theorem levelShare_zero_eq_sum (a : ℝ) (L : ℕ) (S : Finset (TorusSite n)) (x : TorusSite n) (W : TorusField n) :
    levelShare a L 0 S x W = ∑ q : Fin 4 × Fin 4, ((plaquetteOffsets q.1 q.2).map fun d =>
      if (x + siteOfInt (-d), q) ∈ plaquettesIn S then
        plaquetteEnergy W (x + siteOfInt (-d)) q.1 q.2 / 4 else 0).sum := by
  have corners (f : TorusSite n → ℝ) (D : List (Fin 4 → ℤ)) : ∑ y : TorusSite n,
    (((D.map fun d => y + siteOfInt d).count x : ℕ) : ℝ) * f y = (D.map fun d => f (x + siteOfInt (-d))).sum := by
    induction D with
    | nil => simp
    | cons d D ih =>
      have he (y : TorusSite n) : (y + siteOfInt d == x) = true ↔ y = x + siteOfInt (-d) := by
        rw [beq_iff_eq, siteOfInt_neg_offset, ← sub_eq_add_neg, eq_sub_iff_add_eq]
      simp only [List.map_cons, List.sum_cons, List.count_cons, he, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, ih]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]; exact add_comm _ _
  let f (p : TorusPlaquette n) :=
    if p ∈ plaquettesIn S then plaquetteEnergy W p.1 p.2.1 p.2.2 / 4 else 0
  trans ∑ p : TorusPlaquette n, (((plaquetteVertices p.1 p.2.1 p.2.2).count x : ℕ) : ℝ) * f p
  · simp only [levelShare, f, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun p _ => by ring
  · rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    simp only [plaquetteVertices_eq_map]; exact corners (fun y => f (y, q)) _
/-- Membership and bond agreement on the four-step box determine every incident plaquette. -/
theorem levelShare_zero_eq_of_agreement (a : ℝ) (L : ℕ) {x : TorusSite n} {x' : TorusSite n'}
    {S : Finset (TorusSite n)} {S' : Finset (TorusSite n')} {U : TorusField n} {U' : TorusField n'}
    {m r : ℕ} (hm : 4 ≤ m) (hr : 4 ≤ r) (hreg : ∀ d, OffsetInBox r d → (x + siteOfInt d ∈ S ↔ x' + siteOfInt d ∈ S'))
    (hagree : FieldsAgreeNear U U' x x' m) : levelShare a L 0 S x U = levelShare a L 0 S' x' U' := by
  have hsmall (e d : Fin 4 → ℤ) (μ ν : Fin 4) : (∀ i, |e i| ≤ 2) → d ∈ plaquetteOffsets μ ν →
      ∀ r : ℕ, 4 ≤ r → OffsetInBox r (e + d) := fun he hd r hr i => by
    exact (abs_add_le (e i) (d i)).trans
      ((add_le_add (he i) (abs_le_two_of_mem_plaquetteOffsets hd i)).trans (by omega))
  rw [levelShare_zero_eq_sum, levelShare_zero_eq_sum]
  refine Finset.sum_congr rfl fun ⟨μ, ν⟩ _ => congrArg (fun l : List ℝ => l.sum) (List.map_congr_left fun d hd => ?_)
  set e := -d; have he (i) : |e i| ≤ 2 := by simpa [e] using abs_le_two_of_mem_plaquetteOffsets hd i
  have hregion : (x + siteOfInt e, μ, ν) ∈ plaquettesIn S ↔ (x' + siteOfInt e, μ, ν) ∈ plaquettesIn S' := by
    simp only [mem_plaquettesIn_iff_forall_vertex, plaquetteVertices_eq_map, List.forall_mem_map, ← add_siteOfInt_add]
    exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht => hreg _ (hsmall e t μ ν he ht r hr)
  simp only [hregion, TorusFields.plaquetteEnergy,
    holonomy_eq_of_fieldsAgreeNear hagree e μ ν fun t ht => hsmall e t μ ν he ht m hm]

theorem levelZeroShareIsLocal (hadm : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hLn' : ℓ.side ∣ n') {U : TorusField n}
    {U' : TorusField n'} {x : TorusSite n} {x' : TorusSite n'} {m : ℕ} (hm : 2 ^ 16 + 4 ≤ m) (hn : 2 * m + 2 < n)
    (hn' : 2 * m + 2 < n') (hagree : FieldsAgreeNear U U' x x' m) (hblock : SameBlockPosition ℓ x x') :
    levelShare ℓ.coupling ℓ.side 0 (Finset.univ \ thickening lumpRange (torusHotSites ℓ U)) x U =
    levelShare ℓ.coupling ℓ.side 0 (Finset.univ \ thickening lumpRange (torusHotSites ℓ U')) x' U' := by
  have hm16 : 2 ^ 16 ≤ m := by omega
  refine levelShare_zero_eq_of_agreement ℓ.coupling ℓ.side (by omega) (r := m - 2 ^ 16) (by omega) ?_ hagree
  intro h hh; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not]
  exact mem_thickening_iff_of_fieldsAgreeNear hadm hLn hLn' hm16 hn hn' hagree hblock h hh
end HoledShares
end YangMills.Construction
end
