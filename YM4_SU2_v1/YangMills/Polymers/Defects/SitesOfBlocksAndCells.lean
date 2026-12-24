import YangMills.Polymers.Defects.TopHotPlaquettesPayProof
import YangMills.Polymers.Chains.CriticalForAllVariationsProof
noncomputable section
namespace YangMills.Construction.Holes
open BlockAverages LumpContours
open scoped Classical
variable {F : BlockFrame}
def holeScale (J₀ i : ℕ) : ℕ := 16 * lumpRange * (40 * J₀) ^ i
def topScaleIndex (J₀ L : ℕ) : ℕ := Nat.findGreatest (fun i => holeScale J₀ i ^ 2 ≤ L) L
def holeRadius (J₀ i : ℕ) : ℕ := 4 * J₀ * holeScale J₀ i
def LumpsLinked (r : ℕ) (h : Finset (Finset (F.Site F.depth))) (l l' : Finset (F.Site F.depth)) : Prop :=
  l ∈ h ∧ l' ∈ h ∧ AreWithin r (lumpNeighbourhood l) (lumpNeighbourhood l')
def linkComponent (r : ℕ) (h : Finset (Finset (F.Site F.depth))) (l : Finset (F.Site F.depth)) :
    Finset (Finset (F.Site F.depth)) := h.filter fun l' => Relation.ReflTransGen (LumpsLinked r h) l l'
def linkComponents (r : ℕ) (h : Finset (Finset (F.Site F.depth))) : Finset (Finset (Finset (F.Site F.depth))) :=
  h.image (linkComponent r h)
def componentsWithin (r : ℕ) (h k : Finset (Finset (F.Site F.depth))) : Finset (Finset (Finset (F.Site F.depth))) :=
  (linkComponents r h).filter fun k' => k' ⊆ k
def IsStableIndex (J₀ : ℕ) (h k : Finset (Finset (F.Site F.depth))) (i : ℕ) : Prop :=
  componentsWithin (holeScale J₀ i) h k = componentsWithin (holeScale J₀ (i + 1)) h k
def componentsNearCells (J₀ L : ℕ) (h : Finset (Finset (F.Site F.depth))) (Y : Finset F.Cell) :
    Finset (Finset (Finset (F.Site F.depth))) :=
  (linkComponents (holeScale J₀ (topScaleIndex J₀ L)) h).filter fun k => ∃ l ∈ k, ∃ y ∈ Y, l ⊆ sitesBelow F.depth y
@[ext] structure Hole (F : BlockFrame) where
  lumps : Finset (Finset (F.Site F.depth))
  centre : F.Site F.depth
  radius : ℕ
def Hole.innerBox (H : Hole F) : Finset (F.Site F.depth) := thicken H.radius {H.centre}
def Hole.outerBox (H : Hole F) : Finset (F.Site F.depth) := thicken (2 * H.radius) {H.centre}
def Hole.annulus (H : Hole F) : Finset (F.Site F.depth) := H.outerBox \ H.innerBox
def Hole.annulusEnergy (H : Hole F) (U₀ : F.GaugeField 0) : ℝ :=
  ∑ p ∈ cutPlaquettes (cutBelow 0 H.annulus), plaquetteEnergy U₀ p
def componentHoles (J₀ : ℕ) (h k : Finset (Finset (F.Site F.depth))) (i : ℕ)
    (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) : Finset (Hole F) :=
  (componentsWithin (holeScale J₀ i) h k).image fun k' => ⟨k', o k', holeRadius J₀ i⟩
def allHoles (J₀ L : ℕ) (h : Finset (Finset (F.Site F.depth))) (Y : Finset F.Cell)
    (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) :
    Finset (Hole F) := (componentsNearCells J₀ L h Y).biUnion fun k => componentHoles J₀ h k (idx k) o
def holeSupport (𝓗 : Finset (Hole F)) : Finset (F.Site F.depth) := 𝓗.biUnion Hole.outerBox
namespace LinkComponentFacts
variable {h : Finset (Finset (F.Site F.depth))}
theorem areWithin_symm {j r : ℕ} {X Y : Finset (F.Site j)} (w : AreWithin r X Y) : AreWithin r Y X := by
  obtain ⟨x, hx, y, hy, d⟩ := w; exact ⟨y, hy, x, hx, by rwa [LumpContours.FrameDistance.supDist_comm]⟩
theorem areWithin_mono {j r r' : ℕ} {X Y : Finset (F.Site j)} (hr : r ≤ r') (w : AreWithin r X Y) :
    AreWithin r' X Y := by
  obtain ⟨x, hx, y, hy, d⟩ := w; exact ⟨x, hx, y, hy, d.trans hr⟩
theorem mem_linkComponent {r : ℕ} {l l' : Finset (F.Site F.depth)} :
    l' ∈ linkComponent r h l ↔ l' ∈ h ∧ Relation.ReflTransGen (LumpsLinked r h) l l' := by simp [linkComponent]
theorem self_mem_linkComponent (r : ℕ) {l : Finset (F.Site F.depth)} (hl : l ∈ h) : l ∈ linkComponent r h l :=
  mem_linkComponent.2 ⟨hl, Relation.ReflTransGen.refl⟩
theorem linkComponent_eq_of_mem {r : ℕ} {l l' : Finset (F.Site F.depth)}
    (hm : l' ∈ linkComponent r h l) : linkComponent r h l' = linkComponent r h l := by
  obtain ⟨_, hr⟩ := mem_linkComponent.1 hm
  ext x; simp only [mem_linkComponent]
  constructor <;> rintro ⟨a, b⟩
  · exact ⟨a, hr.trans b⟩
  · have rev : Relation.ReflTransGen (LumpsLinked r h) l' l :=
      Relation.ReflTransGen.mono (r := Function.swap (LumpsLinked r h)) (p := LumpsLinked r h)
        (fun _ _ e => ⟨e.2.1, e.1, areWithin_symm e.2.2⟩) _ _ (Relation.reflTransGen_swap.mpr hr)
    exact ⟨a, rev.trans b⟩
theorem linkComponent_mono {r r' : ℕ} (hr : r ≤ r') (l : Finset (F.Site F.depth)) :
    linkComponent r h l ⊆ linkComponent r' h l := fun {x} hx => by
  obtain ⟨a, b⟩ := mem_linkComponent.1 hx
  exact mem_linkComponent.2 ⟨a, Relation.ReflTransGen.mono (r := LumpsLinked r h) (p := LumpsLinked r' h)
    (fun _ _ e => ⟨e.1, e.2.1, areWithin_mono hr e.2.2⟩) _ _ b⟩
theorem linkComponent_subset (r : ℕ) (l : Finset (F.Site F.depth)) : linkComponent r h l ⊆ h :=
  fun _ hx => (mem_linkComponent.1 hx).1
theorem exists_eq_linkComponent_of_mem {r : ℕ} {k : Finset (Finset (F.Site F.depth))}
    (hk : k ∈ linkComponents r h) : ∃ l ∈ h, k = linkComponent r h l := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk; exact ⟨l, hl, rfl⟩
theorem componentsWithin_eq_image {r r' : ℕ} {k : Finset (Finset (F.Site F.depth))} (hr : r ≤ r')
    (hk : k ∈ linkComponents r' h) : componentsWithin r h k = k.image (linkComponent r h) := by
  obtain ⟨l₀, hl₀, rfl⟩ := exists_eq_linkComponent_of_mem hk; ext x
  simp only [componentsWithin, Finset.mem_filter, Finset.mem_image]; refine ⟨fun ⟨hx, hs⟩ => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := exists_eq_linkComponent_of_mem hx; exact ⟨l, hs (self_mem_linkComponent r hl), rfl⟩
  · rintro ⟨l, hl, rfl⟩; refine ⟨Finset.mem_image_of_mem _ (linkComponent_subset r' l₀ hl :), ?_⟩
    exact le_of_le_of_eq (linkComponent_mono hr l) (linkComponent_eq_of_mem hl)
theorem holeScale_mono (J₀ : ℕ) (hJ : 1 ≤ J₀) {i j : ℕ} (hij : i ≤ j) :
    holeScale J₀ i ≤ holeScale J₀ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
/-- Follow the partitions of one top-scale cluster. Each unstable step identifies
two old components, so the number of components pays for all unstable steps. -/
theorem succ_le_card_stable_add_card (J₀ I : ℕ) (hJ : 1 ≤ J₀) (k : Finset (Finset (F.Site F.depth))) (hk : k ∈
    linkComponents (holeScale J₀ I) h) : I + 1 ≤ ((Finset.range I).filter (IsStableIndex J₀ h k)).card + k.card := by
  let C := fun i => linkComponent (holeScale J₀ i) h
  let P := fun i => k.image (C i)
  have parts {i} (hi : i ≤ I) : componentsWithin (holeScale J₀ i) h k = P i :=
    componentsWithin_eq_image (holeScale_mono J₀ hJ hi) hk
  obtain ⟨z, hz, hkz⟩ := exists_eq_linkComponent_of_mem hk
  have sub : k ⊆ h := hkz.symm ▸ linkComponent_subset _ z
  have mono {i j} (hij : i ≤ j) (x) : C i x ⊆ C j x := linkComponent_mono (holeScale_mono J₀ hJ hij) x
  have step (i) (hi : i + 1 ≤ I) : (P (i + 1)).card ≤ (P i).card ∧
      ((P (i + 1)).card = (P i).card → IsStableIndex J₀ h k i) := by
    let merge := fun A : Finset (Finset (F.Site F.depth)) => A.biUnion (C (i + 1))
    have hm (x) (hx : x ∈ h) : merge (C i x) = C (i + 1) x := by
      ext y; unfold merge; rw [Finset.mem_biUnion]
      refine ⟨?_, fun hy => ⟨x, self_mem_linkComponent _ hx, hy⟩⟩; rintro ⟨w, hw, hy⟩
      have he : C (i + 1) w = C (i + 1) x := linkComponent_eq_of_mem (mono (Nat.le_succ i) x hw); exact he ▸ hy
    have hp : P (i + 1) = (P i).image merge := by
      rw [show (P i).image merge = _ from Finset.image_image]
      exact Finset.image_congr fun x hx => (hm x (sub hx)).symm
    rw [hp, Finset.card_image_iff]; refine ⟨Finset.card_image_le, fun hinj => ?_⟩
    rw [IsStableIndex, parts (Nat.le_of_succ_le hi), parts hi]
    refine Finset.image_congr fun x hx => Finset.Subset.antisymm (mono (Nat.le_succ i) x) fun y hy => ?_
    have hyk : y ∈ k := by rw [hkz] at hx ⊢; exact (linkComponent_eq_of_mem hx) ▸ mono hi x hy
    have he : merge (C i y) = merge (C i x) := by
      rw [hm y (sub hyk), hm x (sub hx)]; exact linkComponent_eq_of_mem hy
    have eq := hinj (Finset.mem_image_of_mem (C i) hyk) (Finset.mem_image_of_mem (C i) hx) he
    exact eq ▸ self_mem_linkComponent _ (sub hyk)
  have count (n) (hn : n ≤ I) : n + (P n).card ≤ ((Finset.range n).filter (IsStableIndex J₀ h k)).card + k.card := by
    induction n with
    | zero => simpa using (Finset.card_image_le (s := k) (f := C 0))
    | succ n ih =>
      obtain ⟨le, stable⟩ := step n hn; have prev := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]; split
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · rename_i hnot
        have := mt stable hnot; omega
  have hne : k.Nonempty := hkz.symm ▸ ⟨z, self_mem_linkComponent _ hz⟩
  exact (Nat.add_le_add_left (Finset.card_pos.mpr (hne.image (C I))) I).trans (count I le_rfl)
end LinkComponentFacts
end YangMills.Construction.Holes
end

open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction
open BlockAverages LumpContours Holes HoleBounds
namespace HoleSavings.HoleData
variable {F : BlockFrame} {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
def componentsAtCore (C : ℝ) : Finset (Finset (Finset (F.Site F.depth))) :=
  componentsNearCells J₀ L D.hotFineLumps (D.coreCells C 3)
def holesAt (C : ℝ) (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) →
    F.Site F.depth) : Finset (Hole F) := allHoles J₀ L D.hotFineLumps (D.coreCells C 3) idx o
structure IsHoleFamily (C : ℝ) (idx : Finset (Finset (F.Site F.depth)) → ℕ)
    (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) : Prop where
  radius_bounds : ∀ H ∈ D.holesAt C idx o, 99 ≤ H.radius ∧ 100 * H.radius ^ 2 ≤ L
  outer_witness : ∀ k ∈ D.componentsAtCore C, ∀ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o,
    ∃ l ∈ D.hotFineLumps, linkComponent (holeScale J₀ (topScaleIndex J₀ L)) D.hotFineLumps l = k ∧
      H.outerBox ⊆ thicken (2 * H.radius) l
  pairwise_apart : ∀ H ∈ D.holesAt C idx o, ∀ H' ∈ D.holesAt C idx o, H ≠ H' → ¬ AreWithin 3 H.outerBox H'.outerBox
  covers : ∀ x ∈ cutBelow F.depth (D.coreCells C 4), x ∈ lumpsNeighbourhood D.hotFineLumps →
    ∃ H ∈ D.holesAt C idx o, x ∈ H.innerBox
  annulus_energy_le : ∀ k ∈ D.componentsAtCore C,
    (∑ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, H.annulusEnergy (D.chain 0)) *
      ((topScaleIndex J₀ L : ℝ) - J₀) ≤ C * s ^ 2
def componentsMeeting
    (C : ℝ) (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth)
    (Y : Finset (F.Site F.depth)) : Finset (Finset (Finset (F.Site F.depth))) :=
  (D.componentsAtCore C).filter fun k => ∃ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, (H.outerBox ∩ Y).Nonempty
structure IsHoleFillingChain (C C₀ : ℝ) (idx : Finset (Finset (F.Site F.depth)) → ℕ)
    (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) (U₂ : F.FieldChain) : Prop where
  top_eq_off_holes : ∀ b ∈ cutBonds (cutBelow F.depth (D.coreCells C 4)), b.1 ∉ holeSupport (D.holesAt C idx o) →
    b.1 + unitStep F.depth b.2 ∉ holeSupport (D.holesAt C idx o) → U₂ F.depth b.1 b.2 = D.fineField b.1 b.2
  energy_le : ∀ Y ⊆ cutBelow F.depth (D.coreCells C 4),
    cutChainEnergy a F.depth Y U₂ ≤ cutChainEnergy a F.depth (Y \ lumpsNeighbourhood D.hotFineLumps) D.chain +
      C₀ * C * s ^ 2 / ((topScaleIndex J₀ L : ℝ) - J₀) * (D.componentsMeeting C idx o Y).card
  curvature_le : ∀ y ∈ D.coreCells C 5, ∑ p ∈ cutPlaquettes (cutBelow F.depth (cellBall y 1 ∩ D.coreCells C 4)),
      plaquetteDefect (U₂ F.depth) p ^ 2 ≤ C₀ * C * s ^ 2
end HoleSavings.HoleData
namespace HoleFilling
open HoleSavings
structure FillingData {F : BlockFrame} (holes : Finset (Hole F)) (CS : ℝ) (U U' : F.GaugeField 0)
    (P : Hole F → Finset (F.Site 0 × Fin 4 × Fin 4)) : Prop where
  corners_subset_outer : ∀ H ∈ holes, ∀ p ∈ P H, plaquetteCorners p ⊆ cutBelow 0 H.outerBox
  mem_of_meets_inner : ∀ H ∈ holes, ∀ p : F.Site 0 × Fin 4 × Fin 4, p.2.1 < p.2.2 →
    (∃ x ∈ plaquetteCorners p, x ∈ cutBelow 0 H.innerBox) → p ∈ P H
  energy_eq_off_holes : ∀ p : F.Site 0 × Fin 4 × Fin 4, p.2.1 < p.2.2 → (∀ H ∈ holes, p ∉ P H) →
    plaquetteEnergy U' p = plaquetteEnergy U p
  energy_le_annulus : ∀ H ∈ holes, ∑ p ∈ P H, plaquetteEnergy U' p ≤ CS * H.annulusEnergy U
  eq_off_outer : ∀ z : F.Site 0, (∀ H ∈ holes, z ∉ cutBelow 0 H.outerBox) → U' z = U z
def eachHoleFilledStatement : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : BlockFrame), Odd F.blockSide →
    (∀ i, 64 ≤ F.extent i) → ∀ (holes : Finset (Hole F)) (fine₀ : F.GaugeField 0),
    (∀ H ∈ holes, 99 ≤ H.radius ∧ 100 * H.radius ^ 2 ≤ F.blockSide ∧ 4 * H.annulusEnergy fine₀ ≤ c) →
    (∀ H ∈ holes, ∀ H' ∈ holes, H ≠ H' → ¬ AreWithin 3 H.outerBox H'.outerBox) →
    ∃ (fine' : F.GaugeField 0) (P : Hole F → Finset (F.Site 0 × Fin 4 × Fin 4)), FillingData holes C fine₀ fine' P
def holesAwayFromBadCellsStatement : Prop := ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ J₀ : ℕ, 1 ≤ J₀ →
    (∀ m : ℕ, ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → m ≤ topScaleIndex J₀ L) ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → 2 * J₀ ≤ topScaleIndex J₀ L ∧
      ∀ (g : LumpGrid L) (a C : ℝ), 1 ≤ a → 0 < C → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        ∀ (θ : ℝ) (F : BlockFrame) (D : HoleData F g a s θ J₀), F.blockSide = L → IsCubicTorus F 4096 →
          ∃ (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth)
            (U₂ : F.FieldChain), D.IsHoleFamily C idx o ∧ D.IsHoleFillingChain C C₀ idx o U₂
def holeFamilyExistsStatement : Prop := ∀ J₀ : ℕ, 1 ≤ J₀ → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → 2 * J₀ ≤
    Holes.topScaleIndex J₀ L ∧ ∀ (g : LumpContours.LumpGrid L) (a C s θ : ℝ) (F : BlockAverages.BlockFrame)
    (D : HoleSavings.HoleData F g a s θ J₀), 1 ≤ a → F.blockSide = L → (∀ i, 64 ≤ F.extent i) → ∃ (idx : Finset
    (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth), D.IsHoleFamily C idx o
end HoleFilling
end YangMills.Construction
end

variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours
open BlockAverages
theorem mem_sitesBelow_iff (hL : Odd F.blockSide) (x : F.Site F.depth) (y : F.Cell) :
    x ∈ sitesBelow F.depth y ↔ enclosingCell x = y := GaugeFixing.mem_sitesBelow_depth hL y x
end YangMills.Construction.LumpContours
namespace YangMills.Construction.BlockSites
open BlockAverages LumpContours CornerBoxes
theorem supDist_comm {j : ℕ} [∀ i, NeZero (F.period j i)] (x y : F.Site j) :
    supDist x y = supDist y x := LumpContours.FrameDistance.supDist_comm x y
end YangMills.Construction.BlockSites

namespace YangMills.Construction
open BlockAverages LumpContours Holes HoleSavings CornerBoxes BlockSites
namespace HoleSites
theorem cellSupDist_self (y : F.Cell) : cellSupDist y y = 0 := by simp [cellSupDist]
theorem boxSites_diameter {j : ℕ} (lo hi : Fin 4 → ℤ) (hlen : ∀ i, hi i - lo i + 1 < 2 ^ 15)
    (u : F.Site j) (hu : u ∈ boxSites j lo hi) (v : F.Site j) (hv : v ∈ boxSites j lo hi) : supDist u v < 2 ^ 15 := by
  simp only [boxSites, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc] at hu hv
  obtain ⟨z, hz, rfl⟩ := hu; obtain ⟨z', hz', rfl⟩ := hv
  suffices supDist (siteOfCoords j z : F.Site j) (siteOfCoords j z') ≤ 2 ^ 15 - 1 by omega
  rw [FrameDistance.supDist_le_iff]; intro i; simp only [siteOfCoords]
  rw [← Int.cast_sub]; refine (BlockWeights.natAbs_valMinAbs_intCast_le _).trans ?_
  have a := hz i; have b := hz' i
  have c := hlen i; omega
theorem exists_offset_of_mem_plaquetteCorners {j : ℕ} {p : F.Site j × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {x : F.Site j} (hx : x ∈ plaquetteCorners p) :
    ∃ c : Fin 4 → ℤ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ x = p.1 + siteOfCoords j c := by
  obtain ⟨a, he, hb⟩ := BlockLines.corner_offset hp hx
  exact ⟨a, fun i => by have := hb i; omega, he⟩
end HoleSites
namespace LumpContours
theorem cellSupDist_enclosingCell_le (hL : Odd F.blockSide) (m : ℕ) (x x' : F.Site F.depth)
    (hd : supDist x x' ≤ m * F.blockSide) : cellSupDist (enclosingCell x) (enclosingCell x') ≤ m := by
  have h := ColdStepAtMirrorFrames.blockSide_mul_cellSupDist_enclosingCell_le_pred hL x x'
  change supDist x x' + _ ≥ _ at h
  have hsides : F.blockSide * cellSupDist (enclosingCell x) (enclosingCell x') < F.blockSide * (m + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm F.blockSide m]
    have hLp := hL.pos; omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hsides)
theorem lumpOf_facts (hL : Odd F.blockSide) (g : LumpGrid F.blockSide) (x : F.Site F.depth) : x ∈ lumpOf g x ∧
    lumpOf g x ⊆ sitesBelow F.depth (enclosingCell x) ∧ ∀ u ∈ lumpOf g x, ∀ v ∈ lumpOf g x, supDist u v < 2 ^ 15 := by
  have hLp : 0 < F.blockSide := hL.pos
  have hb := fun i => (TorusLumps.offsetFromCentre_spec hLp hL (siteCoords x i)).2
  have hg := fun i => g.mem_interval _ (hb i)
  have hside := fun i => g.interval_length _ (hb i)
  have hx := HoleSites.mem_lumpOf hLp hL g x; refine ⟨hx, ?_, ?_⟩
  · -- Every point of the lump has the same coarse representative.
    have hd (i : Fin 4) : ∃ a : ℤ, siteCoords x i - offsetFromCentre F.blockSide (siteCoords x i) =
        (F.blockSide : ℤ) * a := (TorusLumps.offsetFromCentre_spec hLp hL (siteCoords x i)).1
    choose c hc using hd
    have hcell : lumpOf g x ⊆ sitesBelow F.depth (siteOfCoords F.top c : F.Cell) := fun u hu => by
      unfold lumpOf boxSites at hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hz
      let o := fun i => z i - (F.blockSide : ℤ) * c i
      have ho : o ∈ centredCube F.blockSide := BlockLevels.mem_centredCube_iff.mpr fun i => by
        rw [abs_le]; unfold o
        constructor <;> linarith only [hc i, (hz i).1, (hz i).2, (hg i).1, (hg i).2.2.2]
      have h := BlockLevels.siteOfCoords_mem_sitesBelow (F := F) (i := F.depth) (j := F.top) (Nat.le_succ _) le_rfl c o
      simp only [GaugeFixing.top_sub_depth, pow_one] at h
      have e (i) : (F.blockSide : ℤ) * c i + o i = z i := by unfold o; abel
      simpa only [e] using h ho
    rwa [(mem_sitesBelow_iff hL _ _).mp (hcell hx)]
  · apply HoleSites.boxSites_diameter; intro i
    have := (hside i).2; omega
end LumpContours
namespace HoleSavings.HoleData
open HoleSites
variable {g : LumpGrid F.blockSide} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
theorem mem_coreCells {C : ℝ} {k : ℕ} {y : F.Cell} :
    y ∈ D.coreCells C k ↔ y ∈ D.cells ∧ ∀ z ∈ D.badCells C, k ≤ cellSupDist y z := by simp [coreCells]
theorem not_mem_badCells_of_mem_coreCells {C : ℝ} {k : ℕ} (hk : 1 ≤ k) {y : F.Cell}
    (hy : y ∈ D.coreCells C k) : y ∉ D.badCells C := fun hs => by
  have hle := ((D.mem_coreCells).mp hy).2 y hs; rw [cellSupDist_self] at hle; omega
theorem not_isCrowded_of_mem_coreCells {C : ℝ} {k : ℕ} (hk : 1 ≤ k) {y : F.Cell}
    (hy : y ∈ D.coreCells C k) : ¬ IsCrowded J₀ D.hotFineLumps y := by
  exact fun hc =>
    D.not_mem_badCells_of_mem_coreCells hk hy
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨((D.mem_coreCells).mp hy).1, hc⟩))
theorem energyOver_lt_of_core {C : ℝ} {m : ℕ} (hm : 1 ≤ m) {y : F.Cell} (hy : y ∈ D.coreCells C m) :
    D.energyOver (cellBall y 3) < C * s ^ 2 := by
  exact lt_of_not_ge fun h => D.not_mem_badCells_of_mem_coreCells hm hy
    (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨((D.mem_coreCells).mp hy).1, h⟩))
theorem coreCells_anti {C : ℝ} {m n : ℕ} (hmn : m ≤ n) : D.coreCells C n ⊆ D.coreCells C m := fun {y} hy => by
  obtain ⟨h, hfar⟩ := D.mem_coreCells.mp hy; exact D.mem_coreCells.mpr ⟨h, fun z hz => hmn.trans (hfar z hz)⟩
end HoleSavings.HoleData
end YangMills.Construction

noncomputable section
namespace YangMills.Construction.HoleSavings.HoleData
open BlockAverages LumpContours HoleBounds
variable {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
def lumpsAtBadCells (C : ℝ) (lumpMap : F.Cell → Finset F.Cell) : Finset (Finset F.Cell) :=
  (thicken 10 (D.badCells C)).image lumpMap
def keptOffBadLumps (C : ℝ) (lumpMap : F.Cell → Finset F.Cell) : Finset F.Cell :=
  D.keptCells \ lumpsNeighbourhood (D.lumpsAtBadCells C lumpMap)
end YangMills.Construction.HoleSavings.HoleData

namespace YangMills.Construction.HoleSavings
open BlockAverages LumpContours HoleBounds
def IsLumpCover (assign : F.Cell → Finset F.Cell) : Prop := ∀ x, x ∈ assign x ∧ ∀ v ∈ assign x, supDist x v < 2 ^ 15
theorem gridBox_isLumpCover (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) :
    IsLumpCover (F := F) fun x => gridBox G (siteCoords x) := fun x => by
  have hx : x ∈ gridBox G (siteCoords x) := by
    simp only [gridBox, boxSites, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨siteCoords x, fun i => ⟨(G i).left_le _, (G i).le_right _⟩, siteOfCoords_siteCoords x⟩
  exact ⟨hx, HoleSites.boxSites_diameter (fun i => (G i).left (siteCoords x i))
    (fun i => (G i).right (siteCoords x i)) (fun i => ((G i).interval_length _).2) x hx⟩
def blockLeftEnd (p r : ℤ) : ℤ := min (r / 16384) (p / 16384 - 1) * 16384
def blockRightEnd (p r : ℤ) : ℤ := if r / 16384 < p / 16384 - 1 then (r / 16384 + 1) * 16384 - 1 else p - 1
theorem blockEnds_bounds {p r : ℤ} (hp : 16384 ≤ p) (h0 : 0 ≤ r) (h1 : r < p) :
    0 ≤ blockLeftEnd p r ∧ blockLeftEnd p r ≤ r ∧ r ≤ blockRightEnd p r ∧ blockRightEnd p r < p ∧
      16384 ≤ blockRightEnd p r - blockLeftEnd p r + 1 ∧ blockRightEnd p r - blockLeftEnd p r + 1 < 32768 := by
  unfold blockLeftEnd blockRightEnd
  split_ifs <;> omega
theorem blockEnds_eq_of_mem {p r r' : ℤ} (h2 : blockLeftEnd p r ≤ r')
    (h3 : r' ≤ blockRightEnd p r) : blockLeftEnd p r' = blockLeftEnd p r ∧ blockRightEnd p r' = blockRightEnd p r := by
  unfold blockLeftEnd blockRightEnd at *
  split_ifs at * <;> omega
def blockLineGrid (p : ℕ) (hp : 2 ^ 14 ≤ p) : PeriodicLineGrid p := by
  have hp' : (16384 : ℤ) ≤ p := by exact_mod_cast hp
  have bounds (c : ℤ) := blockEnds_bounds hp' (Int.emod_nonneg c (by omega)) (Int.emod_lt_of_pos c (by omega))
  refine ⟨fun c => c - c % p + blockLeftEnd p (c % p),
    fun c => c - c % p + blockRightEnd p (c % p), ?_, ?_, ?_, ?_, ?_⟩
  · intro c; linarith [(bounds c).2.1]
  · intro c; linarith [(bounds c).2.2.1]
  · intro c c' h1 h2; obtain ⟨f1, _, _, f4, _, _⟩ := bounds c
    set b := c - c % p
    have rem : c' % p = c' - b := by
      have he : c' = c' - b + (p : ℤ) * (c / p) := by unfold b; linarith only [Int.emod_add_mul_ediv c (p : ℤ)]
      refine (congrArg (· % (p : ℤ)) he).trans ?_
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hs := blockEnds_eq_of_mem (p := p) (r := c % p) (r' := c' - b) (by omega) (by omega)
    rw [rem, sub_sub_cancel, hs.1, hs.2]; exact ⟨rfl, rfl⟩
  · intro c; obtain ⟨_, _, _, _, h5, h6⟩ := bounds c
    constructor <;> norm_num <;> omega
  · intro c; rw [Int.add_emod_right]
    constructor <;> ring
section WithHoleData
variable {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀) (C : ℝ)
theorem le_cellSupDist_of_mem_keptOffBadLumps {assign : F.Cell → Finset F.Cell} (hl : IsLumpCover assign)
    {y z : F.Cell} (hy : y ∈ D.keptOffBadLumps C assign) (hz : z ∈ D.badCells C) : 11 ≤ cellSupDist y z := by
  by_contra hcon; apply (Finset.mem_sdiff.1 hy).2
  have hye : y ∈ thicken 10 (D.badCells C) := by
    rw [HoleSites.mem_thicken_iff]
    exact ⟨z, hz, by rw [FrameDistance.supDist_comm]; exact show cellSupDist y z ≤ 10 by omega⟩
  exact TopHotPlaquetteCost.mem_lumpsNeighbourhood (Finset.mem_image_of_mem assign hye) (hl y).1
theorem card_thickening_le {assign : F.Cell → Finset F.Cell} (hl : IsLumpCover assign) (m : ℕ) :
    (cellsNear D.keptCells (D.keptCells \ D.keptOffBadLumps C assign) m).card ≤
      (2 ^ 17 + 2 * m) ^ 4 * (D.badCells C).card := by
  have hsub : cellsNear D.keptCells (D.keptCells \ D.keptOffBadLumps C assign) m ⊆
      thicken (m + 36874) (D.badCells C) := fun {z} hz => by
    unfold cellsNear at hz; obtain ⟨-, d, hd, hzd⟩ := Finset.mem_filter.1 hz
    change supDist z d ≤ m at hzd; rw [FrameDistance.supDist_comm] at hzd
    have hdN : d ∈ lumpsNeighbourhood (D.lumpsAtBadCells C assign) := Decidable.byContradiction fun hno => by
      have hd' := Finset.mem_sdiff.1 hd; exact hd'.2 (Finset.mem_sdiff.2 ⟨hd'.1, hno⟩)
    simp only [lumpsNeighbourhood, Finset.mem_biUnion] at hdN
    obtain ⟨l, hl1, hl2⟩ := hdN; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hl1
    change d ∈ thicken lumpRange (assign u) at hl2
    rw [HoleSites.mem_thicken_iff] at hu hl2 ⊢; obtain ⟨y0, hy0, h0⟩ := hu
    obtain ⟨v, hv, h1⟩ := hl2; refine ⟨y0, hy0, ?_⟩
    have hδ := (hl u).2 v hv; have h2 := FrameDistance.supDist_triangle y0 u v
    have h3 := FrameDistance.supDist_triangle y0 v d
    have h4 := FrameDistance.supDist_triangle y0 d z
    change supDist v d ≤ 4096 at h1; omega
  calc _ ≤ (thicken (m + 36874) (D.badCells C)).card := Finset.card_le_card hsub
    _ ≤ (D.badCells C).card * (2 * (m + 36874) + 1) ^ 4 :=
      Finset.card_biUnion_le_card_mul (D.badCells C) _ ((2 * (m + 36874) + 1) ^ 4) fun _ _ =>
        Finset.card_image_le.trans (BlockAverages.centredCube_card_of_odd (L := 2 * (m + 36874) + 1) ⟨m + 36874, rfl⟩).le
    _ ≤ (D.badCells C).card * (2 ^ 17 + 2 * m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    _ = _ := Nat.mul_comm _ _
theorem card_badCells_le : (D.badCells C).card ≤ (D.excitedCells C).card + (D.crowdedCells).card :=
  Finset.card_union_le _ _
theorem isOrthantRegular_mono {S : Finset F.Cell} {m m' : ℕ} (h : m' ≤ m) (hr : IsOrthantRegular S m) :
    IsOrthantRegular S m' := fun z => by
  obtain ⟨e, he, hk⟩ := hr z
  exact ⟨e, he, fun q hq hd k hs hb => hk q hq (hd.trans h) k hs fun i => (hb i).trans (by exact_mod_cast h)⟩
theorem keptCells_isCold (hL : Odd L) : IsCold D.keptCells F.top θ D.topField := fun p hp => by
  by_contra hcon; have hp' := mem_innerPlaquettes_top_iff.1 hp
  have hx : p.1 ∈ plaquetteCorners p := by simp [plaquetteCorners]
  exact TopHotPlaquetteCost.corner_not_mem_keptCells D hL
    (BlockLevels.cutPlaquettes_mono (show D.keptCells ⊆ D.cells from Finset.sdiff_subset) hp')
    (not_lt.1 hcon) hx ((LumpContours.mem_cutPlaquettes.mp hp').2.2 hx)
end WithHoleData
theorem card_torusCells_le (F : BlockFrame) (m : ℕ) (hm : ∀ i, F.extent i ≤ m) : (torusCells F).card ≤ m ^ 4 := by
  refine Finset.card_image_le.trans ?_; simp only [Fintype.card_piFinset, Int.card_Icc, Pi.zero_apply]
  calc ∏ i : Fin 4, ((F.extent i : ℤ) - 1 + 1 - 0).toNat ≤ ∏ _i : Fin 4, m :=
        Finset.prod_le_prod fun i _ => by have := hm i; omega
    _ = m ^ 4 := by simp
theorem torusCells_isOrthantRegular (hs : ∀ i, 0 < F.extent i) : IsOrthantRegular (torusCells F) 1024 := fun z =>
  ⟨fun _ => 1, fun _ => Or.inl rfl, fun q _ _ h _ _ => TopHotPlaquetteCost.mem_torusCells hs _⟩
theorem keptCellsAwayFromBad (h0 : ComplementOfThickenedLumpsRegular) : KeptCellsAwayFromBad := by
  intro F L g a s θ C J₀ D hFL hL hc hth
  have hs (i) : 0 < F.extent i := by rw [hc.1 i]; exact lt_of_lt_of_le (by decide : 0 < (4096 : ℕ)) hc.2
  have hcold := keptCells_isCold D hL
  -- The two large-domain cases differ only in the grid and initial set of deleted boxes.
  have trim (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (H : Finset (Finset F.Cell)) (hH : ∀ l ∈ H,
    ∃ c, l = gridBox G c) (hS : D.keptCells = cellsOffLumps F H) : ∃ S₁ : Finset F.Cell, D.IsTrimmed C S₁ := by
    let box := fun x : F.Cell => gridBox G (siteCoords x)
    have cover : IsLumpCover box := gridBox_isLumpCover G
    have regular (J : Finset (Finset F.Cell)) (hJ : ∀ l ∈ J, ∃ c, l = gridBox G c) :
        IsOrthantRegular (cellsOffLumps F J) 1024 :=
      isOrthantRegular_mono (by norm_num) (h0.1 F G J hs hJ)
    refine ⟨D.keptOffBadLumps C box, hS.symm ▸ regular H hH, hcold, Finset.sdiff_subset, ?_,
      fun _ hy _ hz => le_cellSupDist_of_mem_keptOffBadLumps D C cover hy hz, fun m => ?_⟩
    · have e : D.keptOffBadLumps C box = cellsOffLumps F (H ∪ D.lumpsAtBadCells C box) := by
        ext x
        simp only [HoleData.keptOffBadLumps, hS, cellsOffLumps, lumpsNeighbourhood,
          Finset.union_biUnion, Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [e]; apply regular
      intro l hl; rcases Finset.mem_union.1 hl with h | h
      · exact hH l h
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨siteCoords u, rfl⟩
    · exact (card_thickening_le D C cover m).trans (Nat.mul_le_mul (le_max_left _ _) (card_badCells_le D C))
  rcases hth with ⟨H, hH, hdv, hS⟩ | ⟨hS, hcd⟩
  · let G := fun i => ThickenedComplement.lineGridOfLumpGrid g hL (F.extent i) (by rw [hc.1 i]; exact hdv)
    refine trim G (H ∪ D.hotTopLumps) (@fun l hl => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Finset.mem_union.1 hl).elim (fun h => hH l h)
        (fun h => by
          obtain ⟨_, _, _, x, _, rfl⟩ := TopHotPlaquetteCost.exists_hot_plaquette_of_mem_hotLumps g h
          exact ⟨x, rfl⟩)
      exact ⟨siteCoords x, rfl⟩
    · ext x
      simp only [HoleData.keptCells, hS, cellsOffLumps, lumpsNeighbourhood, Finset.union_biUnion,
        Finset.mem_sdiff, Finset.mem_union]
      tauto
  have full : D.keptCells = torusCells F := by
    simp [HoleData.keptCells, hotTopLumps_eq_empty D hcd, lumpsNeighbourhood, hS]
  by_cases hbig : 2 ^ 18 ≤ F.extent 0
  · refine trim (fun i => blockLineGrid (F.extent i) ?_) ∅ (by simp) ?_
    · rw [hc.1 i]; omega
    · simp [cellsOffLumps, lumpsNeighbourhood, full]
  have hreg : IsOrthantRegular D.keptCells 1024 := full.symm ▸ torusCells_isOrthantRegular hs
  by_cases hne : (D.badCells C).Nonempty
  · refine ⟨∅, hreg, hcold, Finset.empty_subset _, ?_, by simp, fun m => ?_⟩
    · exact fun z => ⟨fun _ => 1, fun _ => Or.inl rfl, fun q hq => absurd hq (Finset.notMem_empty q)⟩
    · have h2 := Nat.le_trans (Finset.card_pos.2 hne) (card_badCells_le D C)
      calc
        _ ≤ (torusCells F).card := Finset.card_le_card fun z _ => TopHotPlaquetteCost.mem_torusCells hs z
        _ ≤ (2 ^ 18) ^ 4 := card_torusCells_le F _ fun i => by rw [hc.1 i]; omega
        _ = 2 ^ 72 * 1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (le_max_right _ _) h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨D.keptCells, hreg, hcold, subset_rfl, hreg, by simp [hne], fun m => by simp [cellsNear]⟩
end YangMills.Construction.HoleSavings

namespace YangMills.Construction.CoreBondMeans
open BlockAverages LumpContours HoleSavings BondMeans
def excludedBoxSide (J₀ : ℕ) : ℕ := 32770 * J₀
def excludedWidth (J₀ L : ℕ) : ℕ := excludedBoxSide J₀ * Nat.sqrt L
def coreCurvatureBound (C C₀ s : ℝ) : ℝ := Real.sqrt (C₀ * C) * s
end YangMills.Construction.CoreBondMeans
end

namespace YangMills.Construction.HoleSavings
open BlockAverages LumpContours Holes PathHolonomy BlockSites
theorem countsNearCut_holds
    (F : BlockAverages.BlockFrame) (g : LumpContours.LumpGrid F.blockSide) (a s θ C : ℝ) (J₀ : ℕ)
    (D : HoleData F g a s θ J₀)
    (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth)
    (hL : Odd F.blockSide) (hT : HoleBounds.IsCubicTorus F 4096) (hS : D.IsHoleFamily C idx o) : (∀ X : Finset F.Cell,
      (D.componentsMeeting C idx o (LumpContours.cutBelow F.depth X)).card ≤ (D.nearbyFineLumps X).card) ∧
    (∀ y, ¬ LumpContours.IsCrowded J₀ D.hotFineLumps y → ∀ X ⊆ LumpContours.cellBall y 1,
      (D.componentsMeeting C idx o (LumpContours.cutBelow F.depth X)).card ≤ J₀) ∧
    ∀ X : Finset F.Cell, ((LumpContours.cutBonds X).filter fun c =>
      ¬ (LumpContours.nearbyLumps D.hotFineLumps c.1 = ∅ ∧
        LumpContours.nearbyLumps D.hotFineLumps (c.1 + BlockAverages.unitStep F.top c.2) = ∅)).card ≤
        9604 * (D.nearbyFineLumps X).card := by
  have hext (k) : 0 < F.extent k := by
    have h1 := hT.1 k
    have h2 := hT.2; omega
  -- Every component meeting the cut contains a hot lump within one cell of it.
  have count (X : Finset F.Cell) (A : Finset (Finset (F.Site F.depth)))
      (hA : ∀ l ∈ D.hotFineLumps, ∀ v ∈ X, ∀ z : F.Cell, cellSupDist v z ≤ 1 → l ⊆ sitesBelow F.depth z → l ∈ A) :
      (D.componentsMeeting C idx o (cutBelow F.depth X)).card ≤ A.card := by
    refine Finset.card_le_card_of_surjOn
      (linkComponent (holeScale J₀ (topScaleIndex J₀ F.blockSide)) D.hotFineLumps) (fun ⦃k⦄ hk => ?_)
    obtain ⟨hk1, H, hH, x, hx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
    have hHh : H ∈ D.holesAt C idx o := Finset.mem_biUnion.2 ⟨k, hk1, hH⟩
    obtain ⟨l, hl, hcl, houter⟩ := hS.outer_witness k hk1 H hH
    obtain ⟨hxo, hxX⟩ := Finset.mem_inter.1 hx; obtain ⟨r1, r2⟩ := hS.radius_bounds H hHh
    obtain ⟨u, hu, hdist⟩ := (HoleSites.mem_thicken_iff _ _ _).1 (houter hxo)
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hl; obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hp
    have hz : l ⊆ sitesBelow F.depth (enclosingCell t) := by rw [← ht]; exact (lumpOf_facts hL g t).2.1
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.1 hxX
    have h3 : supDist u x ≤ 1 * F.blockSide := by
      have : 2 * H.radius ≤ 1 * F.blockSide := by nlinarith
      omega
    have h4 := cellSupDist_enclosingCell_le hL 1 u x h3
    rw [(LumpContours.mem_sitesBelow_iff hL _ _).1 (hz hu), (LumpContours.mem_sitesBelow_iff hL x v).1 hxv, PatchLocality.cellSupDist_comm] at h4
    exact ⟨l, Finset.mem_coe.2 (hA l hl v hv _ h4 hz), hcl⟩
  have lift {l : Finset (F.Site F.depth)} {z : F.Cell} {B : Finset F.Cell} (hz : l ⊆ sitesBelow F.depth z)
    (hmem : z ∈ B) : l ⊆ cutBelow F.depth B := fun _ hu => Finset.mem_biUnion.2 ⟨z, hmem, hz hu⟩
  refine ⟨fun X => ?_, fun y hy X hX => ?_, fun X => ?_⟩
  · refine count X (D.nearbyFineLumps X) fun l hl v hv z hvz hz => ?_
    exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨hl, lift hz ((mem_cellBall_dist v 2 z).2 (by omega))⟩⟩
  · have hfew : (nearbyLumps D.hotFineLumps y).card < J₀ := Nat.lt_of_not_ge hy
    refine (count X (nearbyLumps D.hotFineLumps y) (@fun l hl v hv z hvz hz => ?_)).trans hfew.le
    have hyv := (mem_cellBall_dist y 1 v).1 (hX hv)
    have hball := (mem_cellBall_dist y 2 z).2 ((PatchLocality.cellSupDist_triangle y v z).trans (Nat.add_le_add hyv hvz))
    exact Finset.mem_filter.2 ⟨hl, lift hz hball⟩
  · let B := (cutBonds X).filter fun c =>
      ¬ (nearbyLumps D.hotFineLumps c.1 = ∅ ∧ nearbyLumps D.hotFineLumps (c.1 + unitStep F.top c.2) = ∅)
    have hcount := TopHotPlaquetteCost.card_near_hotLumps_le D hL hext (B.image Prod.fst) (D.nearbyFineLumps X) (by
      intro y hy; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hcX, ha⟩ := Finset.mem_filter.1 hc; obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hcX
      have hex : ∃ z ∈ X, cellSupDist c.1 z ≤ 1 ∧ nearbyLumps D.hotFineLumps z ≠ ∅ := by
        by_cases h : nearbyLumps D.hotFineLumps c.1 = ∅
        · exact ⟨_, hb2, BlockWeights.cellSupDist_add_unitStep_le _ _, fun h' => ha ⟨h, h'⟩⟩
        · exact ⟨_, (Finset.mem_product.1 hb1).1, by simp [cellSupDist], h⟩
      obtain ⟨z, hz, hd, hn⟩ := hex; obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hn
      exact ⟨z, hd, l, Finset.mem_biUnion.2 ⟨z, hz, hl⟩, hl⟩)
    have hsub : B ⊆ B.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 4)) :=
      fun b hb => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, Finset.mem_univ _⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; omega
end YangMills.Construction.HoleSavings

namespace YangMills.Construction.ChainGauges
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
theorem gaugeChainPreservesEnergy (F : BlockFrame) (γ : F.Site F.depth → UnitQuaternion) (U : F.FieldChain)
    (T : F.GaugeField F.top) (hL : 0 < F.blockSide) :
    ∃ V : F.FieldChain, V F.depth = gaugeTransform γ (U F.depth) ∧ V F.top = T ∧
      ∀ (a : ℝ) (Y : Finset (F.Site F.depth)), cutChainEnergy a F.depth Y V = cutChainEnergy a F.depth Y U := by
  -- Extend the gauge one level at a time, using the injectivity already
  -- supplied by gauge covariance. Above the depth the energy is unrestricted.
  let lift (i : ℕ) (hi : i ≤ F.depth) : F.Site i → UnitQuaternion := Nat.decreasingInduction (motive := fun j _ =>
    F.Site j → UnitQuaternion) (fun j _ g => Function.extend (refineSite (F := F) (j := j)) g (fun _ => 1)) γ hi
  have compatible (i : ℕ) (hi : i < F.depth) (x : F.Site (i + 1)) :
      lift i hi.le (refineSite x) = lift (i + 1) hi x := by
    unfold lift; rw [Nat.decreasingInduction_succ_left _ _ hi]
    exact (gaugeCovarianceStatement_holds F i (by simp only [BlockFrame.top]; omega) hL).1.extend_apply _ _ _
  let V : F.FieldChain := fun i =>
    if hi : i ≤ F.depth then gaugeTransform (lift i hi) (U i) else Function.update U F.top T i
  have atLevel (i : ℕ) (hi : i ≤ F.depth) : V i = gaugeTransform (lift i hi) (U i) := dif_pos hi
  refine ⟨V, ?_, ?_, fun a Y => ?_⟩
  · simp only [atLevel _ le_rfl, lift, Nat.decreasingInduction_self]
  · simp [V, BlockFrame.top]
  · refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg (a * ·) (Finset.sum_congr rfl ?_))
    · intro p _
      rw [atLevel _ (Nat.zero_le _), plaquetteEnergy, plaquetteEnergy,
        (gaugeCovarianceStatement_holds F 0 (by simp [BlockFrame.top]) hL).2.2.1]
      exact congrArg (1 - ·) (GaugedCriticality.re_conj_unit (lift 0 (Nat.zero_le _) p.1) (plaquetteHolonomy (U 0) p))
    · intro i hi; have h : i < F.depth := Finset.mem_range.mp hi
      rw [atLevel _ h.le, atLevel _ h]
      exact Finset.sum_congr rfl fun c _ =>
        (gaugeCovarianceStatement_holds F i (by simp only [BlockFrame.top]; omega) hL).2.2.2 _ _ _ _ c (compatible i h _) (compatible i h _)
end YangMills.Construction.ChainGauges
