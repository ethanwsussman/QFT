import YangMills.Minimizers.FieldsOnATorus
import YangMills.Minimizers.Defects.HoleContours
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
abbrev WithNone (α : Type) : Type := Unit ⊕ α
def withNoneMeasure {α : Type} [MeasurableSpace α] (μ : Measure α) : Measure (WithNone α) :=
  Measure.map Sum.inl (Measure.dirac ()) + Measure.map Sum.inr μ
instance withNoneMeasure_sigmaFinite {α : Type} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] : SigmaFinite (withNoneMeasure μ) := by
  unfold withNoneMeasure
  have : IsFiniteMeasure (Measure.map (Sum.inl : Unit → WithNone α) (Measure.dirac ())) :=
    Measure.isFiniteMeasure_map _ _
  have hInr : MeasurableEmbedding (Sum.inr : α → WithNone α) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
  let _ := hInr.sigmaFinite_map (μ := μ); infer_instance
abbrev BlockOffset (L : ℕ) : Type := Fin 4 → Fin L
abbrev BlockBond (L : ℕ) : Type := BlockOffset L × Fin 4
structure BlockLabels (Ω : Type) (L : ℕ) where
  isCore : Bool
  badBond : BlockBond L → Bool
  siteLabel : BlockOffset L → WithNone Ω
  basePoint : BlockOffset L
  linkValue : BlockBond L → WithNone UnitQuaternion
abbrev CoarseLabel (Ω : Type) (L : ℕ) : Type := WithNone (BlockLabels Ω L)
def BlockLabels.toProd {Ω : Type} {L : ℕ} (s : BlockLabels Ω L) :
    Bool × (BlockBond L → Bool) × (BlockOffset L → WithNone Ω) × BlockOffset L ×
      (BlockBond L → WithNone UnitQuaternion) := (s.isCore, s.badBond, s.siteLabel, s.basePoint, s.linkValue)
def BlockLabels.ofProd {Ω : Type} {L : ℕ} (p : Bool × (BlockBond L → Bool) ×
    (BlockOffset L → WithNone Ω) × BlockOffset L × (BlockBond L → WithNone UnitQuaternion)) :
    BlockLabels Ω L := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
instance instMeasurableSpaceBlockData {Ω : Type} [MeasurableSpace Ω] {L : ℕ} : MeasurableSpace (BlockLabels Ω L) :=
  MeasurableSpace.comap BlockLabels.toProd inferInstance
open scoped Classical
abbrev BlockShape (L : ℕ) : Type :=
  Bool × (BlockBond L → Bool) × Finset (BlockOffset L) × BlockOffset L × Finset (BlockBond L)
variable {Ω : Type} {L : ℕ}
def BlockLabels.shape (s : BlockLabels Ω L) : BlockShape L := (s.isCore, s.badBond, Finset.univ.filter
    (fun o => s.siteLabel o ≠ Sum.inl ()), s.basePoint, Finset.univ.filter fun c => s.linkValue c ≠ Sum.inl ())
def labelShape (l : CoarseLabel Ω L) : Option (BlockShape L) :=
  match l with
  | Sum.inl _ => none
  | Sum.inr s => some s.shape
def storedOffsets : Option (BlockShape L) → Finset (BlockOffset L)
  | none => ∅
  | some sh => sh.2.2.1
def storedBonds : Option (BlockShape L) → Finset (BlockBond L)
  | none => ∅
  | some sh => sh.2.2.2.2
def markOfShape (sh : BlockShape L) (a : sh.2.2.1 → Ω) (g : sh.2.2.2.2 → UnitQuaternion) : BlockLabels Ω L where
  isCore := sh.1
  badBond := sh.2.1
  siteLabel := fun o => if h : o ∈ sh.2.2.1 then Sum.inr (a ⟨o, h⟩) else Sum.inl ()
  basePoint := sh.2.2.2.1
  linkValue := fun c => if h : c ∈ sh.2.2.2.2 then Sum.inr (g ⟨c, h⟩) else Sum.inl ()
def labelOfShape : (sh : Option (BlockShape L)) →
    (storedOffsets sh → Ω) × (storedBonds sh → UnitQuaternion) → CoarseLabel Ω L
  | none, _ => Sum.inl ()
  | some sh, q => Sum.inr (markOfShape sh q.1 q.2)
def shapeMeasure [MeasurableSpace Ω] (μ : Measure Ω) (sh : Option (BlockShape L)) :=
  (Measure.pi fun _ : storedOffsets sh => μ).prod (Measure.pi fun _ : storedBonds sh => haarUnit)
/-- Partition the coarse label law by the discrete shape. Only the occupied
sites and stored links carry continuous variables. -/
def coarseLabelMeasure [MeasurableSpace Ω] (μ : Measure Ω) (L : ℕ) : Measure (CoarseLabel Ω L) :=
  Measure.sum fun sh : Option (BlockShape L) => (shapeMeasure μ sh).map (labelOfShape sh)
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusFields
structure StepParameters where
  coupling : ℝ
  side : ℕ
  [side_ne : NeZero side]
  grid : LumpGrid side
  baseDepth : ℕ
  threshold : ℝ
  κ : ℝ
  κ₁ : ℝ
  rt : ℝ
  n₁ : ℝ
  E : ℝ
  E₃ : ℝ
  derivBound : ℝ
  n₀ : ℕ
  y₁ : ℝ
  B : ℝ
attribute [instance] StepParameters.side_ne
def stepBlockFrame (L m : ℕ) : BlockFrame := ⟨L, 0, fun _ => m⟩
instance (L m j : ℕ) (i : Fin 4) [NeZero L] [NeZero m] : NeZero ((stepBlockFrame L m).period j i) :=
  ⟨by
    simp only [stepBlockFrame, BlockFrame.period]
    exact mul_ne_zero (NeZero.ne m) (pow_ne_zero _ (NeZero.ne L))⟩
variable {m : ℕ}
def parentBlock (L : ℕ) (x : TorusSite (m * L)) : TorusSite m :=
  fun i => ((((x i).cast : ℤ) + ((L : ℤ) - 1) / 2) / (L : ℤ) : ℤ)
theorem parentBlock_intCast {n L : ℕ} [NeZero L] (k : ℤ) :
    (((((k : ZMod (n * L)).cast : ℤ) + ((L : ℤ) - 1) / 2) / (L : ℤ) : ℤ) : ZMod n) =
      (((k + ((L : ℤ) - 1) / 2) / (L : ℤ) : ℤ) : ZMod n) := by
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have e : (((k : ZMod (n * L)).cast : ℤ)) + ((L : ℤ) - 1) / 2 =
      (k + ((L : ℤ) - 1) / 2) + (L : ℤ) * (-((n : ℤ) * (k / ((n * L : ℕ) : ℤ)))) := by
    rw [ZMod.coe_intCast, Int.emod_def]; push_cast; ring
  rw [e, Int.add_mul_ediv_left _ _ hL]; push_cast; simp
theorem parentBlock_apply_intCast {n L : ℕ} [NeZero L] (x : TorusSite (n * L)) (i : Fin 4) (N : ℤ)
    (hx : x i = (N : ZMod (n * L))) : parentBlock L x i = (((N + ((L : ℤ) - 1) / 2) / (L : ℤ) : ℤ) : ZMod n) := by
  rw [parentBlock, hx, parentBlock_intCast]
theorem parentBlock_intCast_of_offset {n L : ℕ} [NeZero L] (c h : ℤ) (hh : |h| ≤ ((L : ℤ) - 1) / 2) :
    (((((((L : ℤ) * c + h : ℤ) : ZMod (n * L)).cast : ℤ) + ((L : ℤ) - 1) / 2) / (L : ℤ) : ℤ) : ZMod n) =
      (c : ZMod n) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  rw [abs_le] at hh
  rw [parentBlock_intCast, add_comm ((L : ℤ) * c), add_right_comm h ((L : ℤ) * c),
    Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
open Classical in
def sitesInBlocks [NeZero m] (L : ℕ) [NeZero L] (S : Finset (TorusSite m)) : Finset (TorusSite (m * L)) :=
  Finset.univ.filter fun x => parentBlock L x ∈ S
theorem sum_sitesInBlocks_equiv [NeZero m] {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (e : TorusSite (m * L) ≃ TorusSite (m * L)) (E : TorusSite m ≃ TorusSite m)
    (h : ∀ z, parentBlock L (e z) = E (parentBlock L z)) (Y : TorusSite m) (f : TorusSite (m * L) → M) :
    ∑ z ∈ sitesInBlocks L {E Y}, f z = ∑ z ∈ sitesInBlocks L {Y}, f (e z) := by
  classical
  exact (Finset.sum_equiv e (fun z => by simp [sitesInBlocks, h]) (fun _ _ => rfl)).symm
theorem sum_sitesInBlocks_fibres [NeZero m] {L : ℕ} [NeZero L]
    {M : Type*} [AddCommMonoid M] (S : Finset (TorusSite m)) (f : TorusSite (m * L) → M) :
    ∑ Y ∈ S, ∑ y ∈ sitesInBlocks L {Y}, f y = ∑ y ∈ sitesInBlocks L S, f y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := sitesInBlocks L S) (t := S) (g := parentBlock L)
    (fun x hx => by simpa [sitesInBlocks] using hx)]
  refine Finset.sum_congr rfl fun Y hY => Finset.sum_congr ?_ fun _ _ => rfl; ext x
  simp only [sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => ⟨h ▸ hY, h⟩, fun h => h.2⟩
theorem sum_sitesInBlocks_univ [NeZero m] {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M] (f : TorusSite (m * L) → M) :
    ∑ Y : TorusSite m, ∑ y ∈ sitesInBlocks L {Y}, f y = ∑ y, f y := by
  classical
  simpa [sitesInBlocks] using sum_sitesInBlocks_fibres Finset.univ f
def levelSites (F : BlockFrame) (j : ℕ) : Finset (F.Site j) := boxSites j 0 fun i => (F.period j i : ℤ) - 1
theorem mem_levelSites_of_period {F : BlockFrame} {j : ℕ} [∀ k, NeZero (F.period j k)]
    (x : F.Site j) : x ∈ levelSites F j := by
  refine Finset.mem_image.mpr ⟨siteCoords x, Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_, ?_⟩
  · have h : siteCoords x k = ((x k).val : ℤ) := ZMod.cast_eq_val _; have := ZMod.val_lt (x k)
    simp only [h, Pi.zero_apply]; omega
  · funext k; simp [siteOfCoords, siteCoords]
def toTorusSite {F : BlockFrame} {j : ℕ} (m : ℕ) (x : F.Site j) : TorusSite m :=
  fun k => ((siteCoords x k : ℤ) : ZMod m)
open Classical in
def torusHotLumps (p : StepParameters) (W : TorusField m) : Finset (Finset (TorusSite m)) :=
  (hotLumps p.grid p.threshold (levelSites (stepBlockFrame p.side (m / p.side)) 0)
    (readAtLevel (stepBlockFrame p.side (m / p.side)) 0 W)).image fun l => l.image (toTorusSite m)
def torusHotSites (p : StepParameters) (W : TorusField m) : Finset (TorusSite m) := (torusHotLumps p W).biUnion id
open Classical in
def lumpCenter [NeZero m] (l : Finset (TorusSite m)) : TorusSite m :=
  if h : ∃ z, ∀ x ∈ l, supDist x z ≤ 2 ^ 14 then h.choose else 0
def partitionFn (s : ℝ) : ℝ := ∫ g : UnitQuaternion, Real.exp (s * ((g : UnitQuaternion) : ℍ[ℝ]).re) ∂haarUnit
def logPartitionGap (s : ℝ) : ℝ := s - Real.log (partitionFn s)
def baseChoices (p : StepParameters) [NeZero m] (W : (stepBlockFrame p.side m).GaugeField 0) :
    Finset ((stepBlockFrame p.side m).Cell → (stepBlockFrame p.side m).Site 0) :=
  open Classical in Finset.univ.filter fun b => IsBaseChoice p.baseDepth
    (hotLumps p.grid p.threshold (levelSites (stepBlockFrame p.side m) 0) W) b
def bondKernel (p : StepParameters) (x : ℝ) {m : ℕ} (W : (stepBlockFrame p.side m).GaugeField 0)
    (V : (stepBlockFrame p.side m).GaugeField 1) (b : (stepBlockFrame p.side m).Cell → (stepBlockFrame p.side m).Site 0)
    (c : (stepBlockFrame p.side m).Cell × Fin 4) : ℝ :=
  let Wbar := contourMean p.baseDepth (hotLumps p.grid p.threshold (levelSites (stepBlockFrame p.side m) 0) W) b W c
  Real.exp (p.coupling * x * (Wbar * ((V c.1 c.2)⁻¹ : UnitQuaternion)).re) / partitionFn (p.coupling * x * ‖Wbar‖)
def averagedKernel (p : StepParameters) (x : ℝ) [NeZero m] (W : (stepBlockFrame p.side m).GaugeField 0)
    (V : (stepBlockFrame p.side m).GaugeField 1) : ℝ := (1 / ((baseChoices p W).card : ℝ)) *
    ∑ b ∈ baseChoices p W, ∏ c : (stepBlockFrame p.side m).Cell × Fin 4, bondKernel p x W V b c
abbrev TorusFunctional : Type := (m : ℕ) → TorusField m → ℝ
def kernelImage (p : StepParameters) (x : ℝ) (D : TorusFunctional) : TorusFunctional := fun m V =>
  if h : m = 0 then 0 else
    haveI : NeZero m := ⟨h⟩
    ∫ W : TorusField (m * p.side), D (m * p.side) W * averagedKernel p x (readAtLevel (stepBlockFrame p.side m) 0 W)
        (readAtLevel (stepBlockFrame p.side m) 1 V) ∂(fieldHaar (m * p.side))
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields
abbrev OffsetBox : Type := (Fin 4 → ℤ) × (Fin 4 → ℤ)
variable {F F' : BlockFrame}
def siteAtOffset (y : F.Cell) (z : Fin 4 → ℤ) : F.Site F.depth := cellCentre F.depth y + siteOfCoords F.depth z
def boxAtOffset (y : F.Cell) (q : OffsetBox) : Finset (F.Site F.depth) :=
  (boxSites F.depth q.1 q.2).image fun x => cellCentre F.depth y + x
open Classical in
def baseSitesAt (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) : Finset (F.Site F.depth) :=
  if nearbyLumps h y = ∅ ∨ IsCrowded J₀ h y then {cellCentre F.depth y}
  else (sitesBelow F.depth y).filter fun b => ∀ B ∈ excludedBoxes J₀ h y, ∀ x ∈ B, ∀ i, x i ≠ b i
theorem isBaseChoice_iff_membership {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))}
    {b : F.Cell → F.Site F.depth} : IsBaseChoice J₀ h b ↔ ∀ y, b y ∈ baseSitesAt J₀ h y := by
  classical
  unfold IsBaseChoice baseSitesAt
  refine forall_congr' fun y => ?_; by_cases c : nearbyLumps h y = ∅ ∨ IsCrowded J₀ h y
  · rw [if_pos c]; simp [c]
  · rw [if_neg c]; simp only [c, false_imp_iff, true_and, not_false_eq_true, true_imp_iff, Finset.mem_filter]
theorem nearbyLumps_eq_of_mem_iff {h h' : Finset (Finset (F.Site F.depth))} {y : F.Cell}
    (H : ∀ l, l ⊆ cutBelow F.depth (cellBall y 2) → (l ∈ h ↔ l ∈ h')) : nearbyLumps h y = nearbyLumps h' y := by
  classical
  ext l; simp only [nearbyLumps, Finset.mem_filter]
  exact ⟨fun ⟨a, c⟩ => ⟨(H l c).mp a, c⟩, fun ⟨a, c⟩ => ⟨(H l c).mpr a, c⟩⟩
def SameNearbyLumps (h : Finset (Finset (F.Site F.depth))) (h' : Finset (Finset (F'.Site F'.depth)))
    (y : F.Cell) (y' : F'.Cell) : Prop := ∃ Q : Finset OffsetBox, (∀ q ∈ Q, ∀ i, -(3 * (F.blockSide : ℤ)) ≤
    q.1 i ∧ q.1 i ≤ q.2 i ∧ q.2 i ≤ 3 * (F.blockSide : ℤ) ∧ q.2 i - q.1 i + 1 < 2 ^ 15) ∧
    nearbyLumps h y = Q.image (boxAtOffset y) ∧ nearbyLumps h' y' = Q.image (boxAtOffset y')
variable {n : ℕ}
abbrev fineLevelField (ℓ : StepParameters) (n : ℕ) (W : TorusField (n * ℓ.side)) :
    (stepBlockFrame ℓ.side n).GaugeField 0 := readAtLevel (stepBlockFrame ℓ.side n) 0 W
abbrev coarseLevelField (ℓ : StepParameters) (n : ℕ) (V : TorusField n) : (stepBlockFrame ℓ.side n).GaugeField 1 :=
  readAtLevel (stepBlockFrame ℓ.side n) 1 V
abbrev fineHotLumps (ℓ : StepParameters) (W : (stepBlockFrame ℓ.side n).GaugeField 0) : Finset (Finset
    ((stepBlockFrame ℓ.side n).Site 0)) := hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W
def cellCentreOnTorus (L : ℕ) (y : (stepBlockFrame L n).Cell) : TorusSite (n * L) :=
  toTorusSite (n * L) (cellCentre 0 y)
def blockConstantGauge (L : ℕ) (g : TorusSite n → UnitQuaternion) : TorusSite (n * L) → UnitQuaternion :=
  fun x => g (parentBlock L x)
end YangMills.Construction.TorusLumps
