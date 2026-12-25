import Solution.ThermalEstimates.QuietAverage  import Solution.Renormalization.Sampling.WickBound
/-! A fixed record separates the anchored defects from the free spins. The locations of occupied spins recover both the bad bonds and the unlabelled sites of every marked chart of positive mass. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.SignedCase  open MeasureTheory Construction TorusFields TorusLumps Blocking LocalRecords StepCosts  open ClusterExpansionOfAStep (clusterSites mem_attachedSites_iff parentBlock_mem_storedBlocks mem_attachedSites_of_parentBlock_mem mem_attachedSites_of_supDist_le sitesInBlocks_subset_attachedSites)  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {a : S.Links n → BondMark R n} {y : Output R n} {d θ ψ : R.Defects n}
local notation "L" => R.params.side
local notation "C" => hotCoreSites R (Prod.fst y)
local notation "Z" => storedBlocks L R.range (Prod.fst d) (Prod.snd d) C
local notation "A" => attachedSites L R.range (Prod.fst d) (Prod.snd d) C
def Recorded (y : Output R n) (d : R.Defects n) : Prop := ∃ (W : S.Links (n*L)) (ω : d.2 → R.labels.Ω) (b : BaseChoice L n), coarseStateOf R (hotCoreSites R y.1) W d.2 ω d.1 b = y.2
abbrev Based (y : Output R n) (d : R.Defects n) (b : BaseChoice R.params.side n) : Prop := ∃ (W : S.Links (n*R.params.side)) (ω : d.2 → R.labels.Ω), IsHullState S R.params R.range W d.2 ∧ b ∈ bases R.params (hot S R.params W) ∧ coarseStateOf R (hotCoreSites R y.1) W d.2 ω d.1 b = y.2
theorem base_witness {b : BaseChoice R.params.side n} {m : Mark y d} (h : 0 < mass a y d b m) : Based y d b := by
  unfold mass innerSum at h; obtain ⟨W,hw⟩ := exists_ne_zero_of_integral_ne_zero h.ne'
  simp only [innerTerm,term] at hw; split at hw
  · rename_i he; refine ⟨_,_,he.1,?_,he.2⟩; by_contra hn; simp [configurationWeight,baseTerm,baseTermAt,hn] at hw
  exact (hw rfl).elim
theorem recorded_of_mass {b : BaseChoice L n} {m : Mark y d} (h : 0 < mass a y d b m) : Recorded y d := by obtain ⟨W,ω,_,_,he⟩ := base_witness h; exact ⟨W,ω,b,he⟩
theorem Recorded.bad (hd : Recorded y d) {e} : e ∈ y.2.storedBadBonds ↔ e ∈ d.1 ∧ parentBlock L e.1 ∈ Z := by obtain ⟨W,ω,b,he⟩ := hd; have eq := piece_bad (R:=R) C W d.2 ω d.1 b (coarseHull L R.range R.nextRange d.1 d.2 C) (c:=e); rw [← he]; exact eq.trans (and_congr_right fun _ => (piece_zone ..).trans (and_iff_left_of_imp (fun h => storedBlocks_subset_coarseHull C d.2 d.1 h)))
theorem Recorded.label (hd : Recorded y d) {z} : z ∈ y.2.labelSet ↔ z ∈ d.2 ∧ parentBlock L z ∈ Z := by obtain ⟨W,ω,b,he⟩ := hd; have eq := piece_label (R:=R) C W d.2 ω d.1 b (coarseHull L R.range R.nextRange d.1 d.2 C) (z:=z); rw [← he]; exact eq.trans (and_congr_right fun _ => (piece_zone ..).trans (and_iff_left_of_imp (fun h => storedBlocks_subset_coarseHull C d.2 d.1 h)))
theorem occupied_eq_free (y : Output R n) (d : R.Defects n) : occupied y d = Sampling.freeSupports L R.range (hotCoreSites R y.1) d.1 d.2 := by simp only [occupied,Sampling.freeSupports,Finset.not_nonempty_iff_eq_empty,Finset.disjoint_iff_inter_eq_empty]
theorem occupied_support (hθ : θ ∈ occupied y d) : IsClusterSupport L R.range θ ∧ θ ≤ d ∧ clusterSupportSites L θ ∈ clusterComponents L R.range d.1 d.2 C ∧ Disjoint (clusterSupportSites L θ) (sitesInBlocks L C) ∧ supportOfComponent L d.1 d.2 (clusterSupportSites L θ) = θ := by obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hθ; obtain ⟨hx,hX⟩ := Finset.mem_filter.mp hX; obtain ⟨hs,ht⟩ := FreeComponentsAreClusterSupports.holds n L R.range d.1 d.2 C X hx hX; exact ⟨ht,⟨Finset.filter_subset _ _,Finset.inter_subset_left⟩,hs.symm ▸ hx,hs.symm ▸ hX,congrArg _ hs⟩
theorem occupied_separated (hθ : θ ∈ occupied y d) (hψ : ψ ∈ occupied y d) (hne : θ ≠ ψ) : R.separated θ ψ := by obtain ⟨⟨_,_,hX,_,he⟩, ⟨_,_,hY,_,hf⟩⟩ := occupied_support hθ, occupied_support hψ; intro u hu v hv; exact lt_of_not_ge fun h => hne (he.symm.trans ((congrArg _ (eq_of_chainConnected_of_mem_chainComponents hX hY hu hv (chainConnected_of_supDist_le (subset_of_mem_chainComponents hX hu) (subset_of_mem_chainComponents hY hv) h))).trans hf))
theorem not_attached (hθ : θ ∈ occupied y d) {u} (hu : u ∈ clusterSupportSites L θ) : u ∉ A := by obtain ⟨_,_,hX,hdis,_⟩ := occupied_support hθ; intro h; obtain ⟨U,hU,huU,hne⟩ := (mem_attachedSites_iff ..).mp h; rw [(eq_of_chainConnected_of_mem_chainComponents hU hX huU hu .refl),Finset.disjoint_iff_inter_eq_empty.mp hdis] at hne; exact Finset.not_nonempty_empty hne
theorem occupied_unstored (hL : L ≤ 6*R.range) (hθ : θ ∈ occupied y d) {u} (hu : u ∈ clusterSupportSites L θ) : parentBlock L u ∉ Z := fun h => not_attached hθ hu (mem_attachedSites_of_parentBlock_mem _ _ _ _ hL (subset_of_mem_chainComponents (occupied_support hθ).2.2.1 hu) h)
def anchor (y : Output R n) := clusterSites y.2.storedBadBonds y.2.labelSet (hotCoreSites R y.1)
theorem Recorded.mem_anchor (hd : Recorded y d) {z} : z ∈ anchor y ↔ z ∈ clusterSites d.1 d.2 C ∧ parentBlock L z ∈ Z := ClusterExpansionOfAStep.clusterSites_cut («C»:=C) (C':=C) (fun X => X ∈ Z) (fun _ => hd.bad) (fun _ => hd.label) (fun _ => ⟨fun h => ⟨h,Finset.mem_union_left _ h⟩,And.left⟩) z
structure Free (y : Output R n) (θ : R.Defects n) : Prop where
  cluster : IsClusterSupport L R.range θ
  marked : θ.1 ⊆ markedBonds R (hotCoreSites R y.1)
  far : ∀ u ∈ clusterSupportSites L θ, ∀ v ∈ anchor y, 10*R.range < supDist u v
theorem Recorded.free (hd : Recorded y d) (hL : L ≤ 6*R.range) (hp : d ∈ SiteCost.pieces R C) (hθ : θ ∈ occupied y d) : Free y θ := by
  obtain ⟨⟨ht,hsub,hX,_,_⟩, hb⟩ := occupied_support hθ, Finset.mem_powerset.mp (Finset.mem_product.mp hp).1; refine ⟨ht,Finset.Subset.trans hsub.1 hb,?_⟩; intro u hu v hv
  suffices ha : v ∈ A from lt_of_not_ge fun h => not_attached hθ hu (mem_attachedSites_of_supDist_le _ _ _ _ ha (subset_of_mem_chainComponents hX hu) (by rwa [supDist_comm]))
  exact mem_attachedSites_of_parentBlock_mem R.range d.1 d.2 C hL (hd.mem_anchor.mp hv).1 (hd.mem_anchor.mp hv).2
theorem free_piece {u} (hu : u ∈ clusterSites d.1 d.2 C) (hz : parentBlock L u ∉ Z) : ∃ X ∈ clusterComponents L R.range d.1 d.2 C, u ∈ X ∧ Disjoint X (sitesInBlocks L C) := by obtain ⟨X,hX,h⟩ := exists_mem_chainComponents (r:=10*R.range) hu; exact ⟨X,hX,h,Finset.disjoint_left.mpr fun v hv hv' => hz (parentBlock_mem_storedBlocks _ _ _ _ ((mem_attachedSites_iff ..).mpr ⟨X,hX,h,v,Finset.mem_inter.mpr ⟨hv,hv'⟩⟩))⟩
theorem Recorded.unlabelled (hd : Recorded y d) (hL : L ≤ 6*R.range) : y.2.unlabelled d.2 = (occupied y d).biUnion Prod.snd := by
  rw [unlabelled_eq_sdiff]; ext z; rw [Finset.mem_sdiff,hd.label,Finset.mem_biUnion]; constructor
  · rintro ⟨hz,h⟩; obtain ⟨X,hX,hu,hdis⟩ := free_piece (d:=d) (y:=y) (Finset.mem_union_left _ (Finset.mem_union_right _ hz)) (fun e => h ⟨hz,e⟩); exact ⟨_,Finset.mem_image.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,hdis⟩,rfl⟩,Finset.mem_inter.mpr ⟨hz,hu⟩⟩
  rintro ⟨θ,hθ,hz⟩; have hu : z ∈ clusterSupportSites L θ := Finset.mem_union_right _ hz; exact ⟨(occupied_support hθ).2.1.2 hz,fun h => occupied_unstored hL hθ hu h.2⟩
theorem Recorded.reconstruct (hd : Recorded y d) (hL : L ≤ 6*R.range) : (y.2.storedBadBonds,y.2.labelSet) ⊔ ((occupied y d).biUnion Prod.fst,(occupied y d).biUnion Prod.snd) = d := by
  apply Prod.ext
  · ext b; change b ∈ y.2.storedBadBonds ∪ (occupied y d).biUnion Prod.fst ↔ _; rw [Finset.mem_union,hd.bad,Finset.mem_biUnion]
    refine ⟨fun h => h.elim And.left (fun ⟨θ,hθ,hb⟩ => (occupied_support hθ).2.1.1 hb),fun hb => ?_⟩
    open Classical in refine if he : parentBlock L b.1 ∈ Z then .inl ⟨hb,he⟩ else ?_
    obtain ⟨X,hX,hu,hdis⟩ := free_piece (d:=d) (y:=y) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))) he; exact .inr ⟨_,Finset.mem_image.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,hdis⟩,rfl⟩,Finset.mem_filter.mpr ⟨hb,hu⟩⟩
  change y.2.labelSet ∪ (occupied y d).biUnion Prod.snd = _; rw [← hd.unlabelled hL,unlabelled_eq_sdiff]; exact Finset.union_sdiff_of_subset (fun _ h => (hd.label.mp h).1)
end YangMills.GaugeGroups.SimpleModel.RG.SignedCase  /-! The one-step gas only needs the cutoff and the insertion estimate. In particular the comparison of vacancy probabilities is available before the image expansion and its score have been constructed. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup  open Construction TorusFields Blocking LocalRecords  open TorusLumps (IsBlockTorusSide chainComponents attachedSites)  open scoped Classical ENNReal  variable {S : SimpleModel}
structure GasInput (R : StepSetup S) (hp : R.params.Admissible) : Prop where
  cutoff : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn
  insertion : ∀ n [NeZero n], IsBlockTorusSide R.params n → ∀ (V : S.Links n) (q : CoarseState R n), LocalRecords.Insertion hp cutoff V q (R.params.κ₁ * R.params.threshold^2 / 256)
variable {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {s : R.labels.Ω → ℝ}
abbrev Return.gas (A : R.Return hp s) : R.GasInput hp := ⟨A.cutoff,A.insertion⟩
namespace GasInput  variable (A : R.GasInput hp)
abbrev marks := mirrorMarks hp A.cutoff
theorem borel (n : ℕ) [NeZero n] : JointMark R (A.marks n) := mirrorMarks_joint hp A.cutoff
structure AdmissibleGround (y : Output R n) : Prop where
  side : IsBlockTorusSide R.params n
  hull : IsHullState S R.params R.nextRange y.1 y.2.1
  mass : 0 < (posteriorMass (A.marks n) y).toReal
  attached : let q := y.2; let C := hotCoreSites R y.1
    let Y := q.labelSet; let B := q.storedBadBonds; let b := recordBase q; ∃ W : S.Links (n*R.params.side), coarseStateOf R C W Y q.labeling B b = q ∧ IsHullState S R.params R.range W Y ∧ B ⊆ markedBonds R C ∧ B.image Prod.fst ∪ Y ⊆ attachedSites R.params.side R.range B Y C ∧ (∀ X ∈ chainComponents R.range Y, R.clusterFactor _ W Y q.labeling X ≠ 0) ∧ (∀ c ∈ markedBonds R C, bondPrice hp A.cutoff y.1 W B c ≠ 0) ∧ b ∈ bases R.params (hot S R.params W)
namespace AdmissibleGround  variable {T : StepSetup S} {hp : T.params.Admissible} {R : T.GasInput hp} {w : Output T n}
theorem mem_core (hw : R.AdmissibleGround w) (z : TorusSite n) : z ∈ hotCoreSites T w.1 ↔ ∃ b, w.2.markAt z = some b ∧ b.isCore = true := by obtain ⟨W,he,_⟩ := hw.attached; have eq := congrArg (fun q : CoarseState T n => q.markAt z) he; change CoarseState.markAt _ z = w.2.markAt z at eq; rw [← eq,markAt_coarseStateOf]; split_ifs with h; · { simp [blockConfigAt] }; · { exact iff_of_false (fun hz => h (Finset.mem_union_left _ hz)) (by simp) }
end AdmissibleGround  end GasInput  variable {A : R.Return hp s} {y : Output R n}
theorem Return.AdmissibleGround.gas (h : A.AdmissibleGround y) : A.gas.AdmissibleGround y := ⟨h.side,h.hull,h.mass,h.attached⟩
theorem GasInput.AdmissibleGround.of_return (h : A.gas.AdmissibleGround y) : A.AdmissibleGround y := ⟨h.side,h.hull,h.mass,h.attached⟩
