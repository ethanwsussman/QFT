import Solution.Geometry.Minimizers.LocalCoercivity  import Solution.Geometry.Minimizers.FrameZero  import Solution.PolymerEstimates.PatchCollar  import Solution.GaugeFixing.PatchShell
/-! Removing the interior and exterior of an annulus in the prior action. Only values of the shares on a single torus enter the estimate. -/  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction TorusFields Blocking  open TorusLumps (StepParameters thickening clusterSupportSites supportUnitCount)  open ClusterExpansionOfAStep.ClassNeighbourhood (thickening_mono mem_thickening_add)  open scoped Classical  variable {S : SimpleModel} {p : StepParameters} {n : ℕ} [NeZero n]
noncomputable def mass (M δ : ℝ) := 2*M * (2 / (1 - Real.exp (-(δ/16) / 4))) ^ 4
/-- The two differences agree up to an exponentially small error if the first changes are confined to K and the second ones avoid its b-neighbourhood. -/ theorem separated_sums {b : ℕ} (hb : 4*2^16 ≤ b) {α β : Type} (tag : α → TorusSite n → β) (hinj : Function.Injective tag) (K : Finset (TorusSite n)) (A B U W : α) (hi : ∀ x ∉ K, tag A x = tag W x ∧ tag B x = tag U x) (ho : ∀ x ∈ thickening b K, tag A x = tag U x ∧ tag B x = tag W x) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (g : α → ℝ) (f : α → TorusSite n → ℝ) (hs : ∀ X, ∑ y, f X y = g X) (hl : ∀ X Y y m, 2^16 ≤ m → 2*m+2 < n → (∀ x, supDist y x ≤ m → tag X x = tag Y x) →
      |f X y - f Y y| ≤ M * Real.exp (-δ*m)) :
    g A + g B - (g W + g U) ≤ K.card * (mass M δ * Real.exp (-(δ/16)*b)) := by
  have hp : 0 ≤ mass M δ := (by unfold mass; positivity); rcases K.eq_empty_or_nonempty with hk|hk
  · have he := fun x => hi x (by simp [hk])
    rw [show A = W by exact hinj (funext fun x => (he x).1),
      show B = U by exact hinj (funext fun x => (he x).2), sub_self]
    positivity
  by_cases hn : n / 2 ≤ b
  · obtain ⟨z,hz⟩ := hk; have he := fun x => ho x ((mem_thickening ..).mpr ⟨z,hz,(ClusterExpansionOfAStep.supDist_le_half_card _ _).trans hn⟩)
    rw [show A = U by exact hinj (funext fun x => (he x).1),
      show B = W by exact hinj (funext fun x => (he x).2),add_comm,sub_self]
    positivity
  simp only [← hs,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]; let L := 2*M*Real.exp (-(δ/16)*b); have hL : 0 ≤ L := (by unfold L; positivity); refine (Finset.sum_le_sum (g := fun y => ∑ z ∈ K, L * Real.exp (-(δ/16)*supDist y z)) ?_).trans ?_
  · intro y _; obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image K (supDist y) hk; let m := max b (supDist y z) / 4; have hd := ClusterExpansionOfAStep.supDist_le_half_card y z; have hm : 2^16 ≤ m := (by unfold m; omega); have hn' : 2*m+2 < n := (by unfold m; omega); have hxy (X Y : α) := hl X Y y m hm hn'; have he : f A y + f B y - (f W y + f U y) ≤ 2*M * Real.exp (-δ*m) := by
      by_cases hc : m < supDist y z
      · have ht (x) (hx : supDist y x ≤ m) := hi x (fun h => hc.not_ge ((hmin x h).trans hx)); linarith only [(abs_le.mp (hxy A W fun x hx => (ht x hx).1)).2, (abs_le.mp (hxy B U fun x hx => (ht x hx).2)).2]
      have ht (x) (hx : supDist y x ≤ m) := ho x ((mem_thickening ..).mpr ⟨z,hz, (supDist_triangle x y z).trans (by rw [supDist_comm x y]; unfold m at *; omega)⟩); linarith only [(abs_le.mp (hxy A U fun x hx => (ht x hx).1)).2, (abs_le.mp (hxy B W fun x hx => (ht x hx).2)).2]
    refine he.trans (le_trans ?_ (Finset.single_le_sum (f:=fun z => L * Real.exp (-(δ/16)*supDist y z)) (fun _ _ => by positivity) hz)); unfold L; rw [mul_assoc (2*M) _ (Real.exp (-(δ/16)*supDist y z)),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (show (b:ℝ) + supDist y z ≤ 16*m by exact_mod_cast
        (show b + supDist y z ≤ 16*m by unfold m; omega)) hδ.le])) (by positivity)
  · rw [Finset.sum_comm]
    conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_; rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_supDist_le (by positivity : 0 < δ/16) z) hL).trans_eq (by unfold mass L; ring)
private theorem separated_cost {b j : ℕ} (hb : 4*2^16 ≤ b) (K : Finset (TorusSite n)) (A B U W : S.Links n) (hi : ∀ x ∉ K, A x = W x ∧ B x = U x) (ho : ∀ x ∈ thickening b K, A x = U x ∧ B x = W x) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : S.Links n → TorusSite n → ℝ) (hs : ∀ X, ∑ y, f X y = cutAction S p j X) (hl : ∀ X Y y m, 2^16 ≤ m → 2*m+2 < n → FieldsAgreeNear S X Y y y m → |f X y - f Y y| ≤ M * Real.exp (-δ*m)) : cutAction S p j A + cutAction S p j B - (cutAction S p j W + cutAction S p j U) ≤ K.card * (mass M δ * Real.exp (-(δ/16)*b)) := by
  exact separated_sums hb (fun X : S.Links n => X) (fun _ _ h => h)
    K A B U W hi ho hM hδ (cutAction S p j) f hs fun X Y y m hm hn he => hl X Y y m hm hn fun u hu => congrFun (he _ (supDist_add_le_of_offsetInBox y hu.1)) _
/-- Removing the deep interior costs an interaction between I and Hᶜ. Removing the far exterior costs one between H ∖ I and Eᶜ. -/ private theorem localize {b j : ℕ} (hb : 4*2^16 ≤ b) {I H E : Finset (TorusSite n)} (hi : thickening b I ⊆ H) (he : thickening b H ⊆ E) (U W : S.Links n) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : S.Links n → TorusSite n → ℝ) (hs : ∀ X, ∑ y, f X y = cutAction S p j X) (hl : ∀ X Y y m, 2^16 ≤ m → 2*m+2 < n → FieldsAgreeNear S X Y y y m → |f X y - f Y y| ≤ M * Real.exp (-δ*m)) :
    let C := spliceSites (E \ I) W U
    let g := cutAction S p j (n:=n); g (spliceSites H U W) + g (spliceSites H W U) - g W ≤ g (spliceSites H U C) + g (spliceSites H C U) - g C + H.card * (mass M δ * Real.exp (-(δ/16)*b)) := by
  intro C g; let Z := spliceSites I U W; have hi' : I ⊆ H := fun x hx => hi ((mem_thickening ..).mpr ⟨x,hx,by simp [supDist_self]⟩); have he' : H ⊆ E := fun x hx => he ((mem_thickening ..).mpr ⟨x,hx,by simp [supDist_self]⟩)
  have h₁ := separated_cost hb I Z (spliceSites H W U) (spliceSites H C U) W (by
      intro x hx; refine if h : x ∈ H then (by simp [Z,C,spliceSites,h,hx,he' h]) else ?_
      simp [Z,spliceSites,h,hx])
    (by
      intro x hx; have h := hi hx
      by_cases k : x ∈ I <;> simp [Z,C,spliceSites,h,he' h,k]) hM hδ f hs hl
  have h₂ := separated_cost hb (H \ I) (spliceSites H U W) C (spliceSites H U C) Z
    (by
      intro x hx; refine if h : x ∈ H then (by simp [Z,C,spliceSites,h,(show x ∈ I by simpa [h] using hx)]) else ?_
      simp [Z,spliceSites,h,(show x ∉ I from fun e => h (hi' e))])
    (by
      intro x hx; obtain ⟨y,hy,hd⟩ := (mem_thickening ..).mp hx; have e := he ((mem_thickening ..).mpr ⟨y,(Finset.mem_sdiff.mp hy).1,hd⟩); by_cases h : x ∈ H
      · by_cases k : x ∈ I <;> simp [Z,C,spliceSites,h,e,k]
      simp [Z,C,spliceSites,h,(show x ∉ I from fun i => h (hi' i)),e]) hM hδ f hs hl
  unfold g; rw [← (show (I.card:ℝ) + (H \ I).card = H.card by
    rw [add_comm,← Nat.cast_add,Finset.card_sdiff_add_card_eq_card hi']),add_mul]
  linarith only [h₁,h₂]
namespace StepSetup  open scoped ENNReal  variable {R : StepSetup S} {X Y : R.Frames} {θ : R.Defects n} {W : S.Links (n*R.params.side)}
theorem tail_floor {M δ c : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hc : 0 < c) : ∃ r₀ : ℕ, ∀ r ≥ r₀, 4*2^16 ≤ Nat.sqrt r ∧ (4*43^4*(r:ℝ)^8)*(mass M δ * Real.exp (-(δ/16)*Nat.sqrt r)) ≤ c/2 := by
  have hmass : 0 ≤ mass M δ := (by unfold mass; positivity); have ha : 0 < c/2 := half_pos hc; have hd : 0 < δ/16 := (by positivity); let C := (4*43^4*mass M δ+1)/(c/2); obtain ⟨r₀,h⟩ := room_for_shells (Real.one_lt_exp_iff.mpr hd) (show 0 < C by unfold C; positivity) (4*2^16); refine ⟨r₀,fun r hr => ?_⟩; obtain ⟨hb,k,_,hk,hk'⟩ := h r hr; refine ⟨hb,?_⟩; have hk₁ : k ≤ Nat.sqrt r := by have hv : r < (Nat.sqrt r + 1)*(Nat.sqrt r + 1) := lt_of_not_ge fun h => (Nat.lt_irrefl _) (Nat.le_sqrt.mpr h); by_contra! hh; exact hv.not_ge ((Nat.mul_le_mul hh (show Nat.sqrt r+1 ≤ 2*Nat.sqrt r by omega)).trans hk)
  have hq : Real.exp (δ/16) ^ k ≤ Real.exp (δ/16*Nat.sqrt r) := (by rw [mul_comm,Real.exp_natCast_mul]; exact pow_le_pow_right₀ (Real.one_le_exp hd.le) hk₁); unfold C at hk'; rw [div_mul_eq_mul_div,div_lt_iff₀' ha] at hk'; rw [neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]; linarith only [hk',mul_le_mul_of_nonneg_left hq ha.le,pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 8]
theorem tail_cost {M δ c : ℝ} (hM : 0 ≤ M) (hp : R.params.Admissible) (hL : R.params.side ≤ R.range) (θ : R.Defects n) {m : ℕ} (hm : m ≤ 5*R.range) (ht : (4*43^4*(R.range:ℝ)^8)*(mass M δ * Real.exp (-(δ/16)*Nat.sqrt R.range)) ≤ c/2) : ((thickening m (clusterSupportSites R.params.side θ)).card:ℝ) * (mass M δ * Real.exp (-(δ/16)*Nat.sqrt R.range)) ≤ c/2 * (supportUnitCount R.params.side R.range θ:ℝ) := by
  have hsub : thickening m (clusterSupportSites R.params.side θ) ⊆ thickening 2 (R.patchSites θ) := (by intro z hz; exact (mem_thickening ..).mpr ⟨z,thickening_mono (by omega) hz,by simp [supDist_self]⟩); have h := (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card hsub)).trans (patch_volume hp hL θ).2.2; exact (mul_le_mul_of_nonneg_right h (by unfold mass; positivity)).trans (by rw [mul_assoc,mul_comm (c/2)]; exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
/-- Only differences across the two sides of the annulus survive. No cold assumption is needed away from the switching collar. -/
theorem annulus_localize {M δ c : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hc : 0 < c) : ∃ r₀ : ℕ, ∀ {S : SimpleModel} (R : StepSetup S), R.params.Admissible → R.params.side ≤ R.range → r₀ ≤ R.range → ∀ {n : ℕ} [NeZero n], 2 ≤ n → let f := cutShare S R.params R.depth (n:=n*R.params.side)
    (∀ X Y y m, 2^16 ≤ m → 2*m+2 < n*R.params.side → FieldsAgreeNear S X Y y y m →
      |f X y - f Y y| ≤ M * Real.exp (-δ*((m-2^16 : ℕ) : ℝ))) →
    ∀ (θ : R.Defects n) (U W : S.Links (n*R.params.side)),
    let T := clusterSupportSites R.params.side θ; let b := Nat.sqrt R.range; ∀ m, 2*R.range ≤ m → m+2*b ≤ 3*R.range →
    let H := thickening (m+b) T
    let C := spliceSites (thickening (m+2*b) T \ thickening m T) W U
    let g := cutAction S R.params R.depth (n:=n*R.params.side); g (spliceSites H U W) + g (spliceSites H W U) - g W ≤ g (spliceSites H U C) + g (spliceSites H C U) - g C + c/2 * (supportUnitCount R.params.side R.range θ:ℝ) := by
  have hM' := mul_nonneg hM (Real.exp_pos (δ*2^16)).le; obtain ⟨r₀,ht⟩ := tail_floor hM' hδ hc; refine ⟨r₀,?_⟩; intro S R hp hL hr₀ n _ hn f hdec θ U W T b m hlo hhi H C g; let I := thickening m T; let E := thickening (m+2*b) T; obtain ⟨hb,hb'⟩ := ht R.range hr₀; change 4*2^16 ≤ b at hb; have hi : thickening b I ⊆ H := @fun x hx => by obtain ⟨y,hy,hxy⟩ := (mem_thickening ..).mp hx; exact mem_thickening_add hy hxy
  have he : thickening b H ⊆ E := @fun x hx => by obtain ⟨y,hy,hxy⟩ := (mem_thickening ..).mp hx; exact thickening_mono (by omega : m+b+b ≤ m+2*b) (mem_thickening_add hy hxy)
  have hdec' (A B : S.Links (n*R.params.side)) y t (hm : 2^16 ≤ t) (hn' : 2*t+2 < n*R.params.side) (hag : FieldsAgreeNear S A B y y t) :
      |f A y - f B y| ≤ M * Real.exp (δ*2^16) * Real.exp (-δ*t) := (hdec A B y t hm hn' hag).trans_eq (by
    rw [Nat.cast_sub hm,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← Real.exp_add]; congr 2
    ring)
  have hsum := sum_cutShare S hp R.depth (hn.trans (Nat.le_mul_of_pos_right n hp.L_odd.pos)); have ha := localize hb hi he U W hM' hδ f hsum hdec' ; exact ha.trans (add_le_add_right (tail_cost hM' hp hL θ (m:=m+b) (by omega) hb') _)
end StepSetup  end YangMills.GaugeGroups.SimpleModel.RG  /-! Critical input for the extremizing predecessor on a full torus. -/  noncomputable section  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.Pinned  open GaugeGroup SimpleModel Construction RG.StepSetup  open Construction.BlockAverages (BlockFrame enclosingCell actionTerms actionTermSite)  open Construction.TorusLumps (StepParameters)  open scoped Classical  variable [GaugeGroup]
def CriticalInput (h : normalizedDatum.IsSimple) (p : StepParameters) (j : ℕ) {n : ℕ} [NeZero n] (V : (toSimpleModel h).Links n) (s B ε C c : ℝ) : Prop := let S := toSimpleModel h; let a := p.coupling
      let F := Construction.TorusFields.torusFrame p.side j n; let A := Construction.ColdStepAtMirrorFrames.finiteCells F; let U := expandField (Blocking.readAtLevel S F (j+1) V); ∃ (Z : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F), Z F.top = U ∧ IsCold A F.depth (s/8) (Z F.depth) ∧ (∀ y : F.Cell, ∑ t ∈ (actionTerms A).filter (fun t => enclosingCell (actionTermSite t) = y), actionTermValue a Z r t ≤ (B*s)^2) ∧ ∀ X : BlockFrame.FieldChain F, X F.top = U → ∃ Γ : F.Cell → BlockFrame.SiteGauge F, (∀ z ∈ cellsFarFromHighEnergy a ε A X 1, IsPinnedGauge a C A z Z r X 1 (Γ z)) ∧ c * ((highEnergyCells a ε A X 1).card + ∑ z ∈ cellsFarFromHighEnergy a ε A X 1, relativeEnergy a A z Z r X 1 (Γ z)) ≤ gaugedChainAction a A X 1 - gaugedChainAction a A Z r
