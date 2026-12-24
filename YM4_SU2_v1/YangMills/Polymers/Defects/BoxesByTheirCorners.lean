import YangMills.Polymers.Contours.LumpsAreFibres
open scoped Classical
noncomputable section
namespace YangMills.Construction.CornerBoxes
open BlockAverages LumpContours
variable {F : BlockFrame} {j : ℕ}
abbrev CornerPair : Type := (Fin 4 → ℤ) × (Fin 4 → ℤ)
def boxOfCorners (F : BlockFrame) (j : ℕ) (q : CornerPair) : Finset (F.Site j) := boxSites j q.1 q.2
def sideWidth (q : CornerPair) (i : Fin 4) : ℤ := q.2 i - q.1 i + 1
def largestSide {j : ℕ} (Z : Finset (F.Site j)) : ℕ := Finset.univ.sup fun i : Fin 4 => (Z.image fun x => x i).card
def maxSideWidth (q : CornerPair) : ℕ := Finset.univ.sup fun i : Fin 4 => (sideWidth q i).toNat
theorem mem_boxOfCorners {q : CornerPair} {x : F.Site j} :
    x ∈ boxOfCorners F j q ↔ ∃ a : Fin 4 → ℤ, (∀ i, q.1 i ≤ a i ∧ a i ≤ q.2 i) ∧ siteOfCoords j a = x := by
  simp only [boxOfCorners, boxSites, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
theorem thicken_boxSites (m : ℕ) (lo hi : Fin 4 → ℤ) (hlo : ∀ i, lo i ≤ hi i) :
    thicken m (boxSites j lo hi : Finset (F.Site j)) = boxOfCorners F j (fun i => lo i - m, fun i => hi i + m) := by
  ext z
  simp only [thicken, Finset.mem_biUnion, mem_boxOfCorners, boxSites, Finset.mem_image,
    centredCube, Fintype.mem_piFinset, Finset.mem_Icc, BlockAverages.centredCube_halfWidth m rfl]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, h, hh, rfl⟩; refine ⟨a + h, fun i => ?_, ?_⟩
    · have h1 := ha i; have h2 := hh i
      simp only [Pi.add_apply]; omega
    · funext i; simp [siteOfCoords]
  · rintro ⟨b, hb, rfl⟩; let a : Fin 4 → ℤ := fun i => max (lo i) (min (hi i) (b i))
    refine ⟨siteOfCoords j a, ⟨a, fun i => ?_, rfl⟩, b - a, fun i => ?_, ?_⟩
    · exact ⟨le_max_left _ _, max_le (hlo i) (min_le_left _ _)⟩
    · have := hb i
      simp only [Pi.sub_apply, a]; omega
    · funext i; simp [siteOfCoords]
def lumpCornerPair {L : ℕ} (g : LumpGrid L) {j : ℕ} (x : F.Site j) : CornerPair :=
  (fun i => siteCoords x i - offsetFromCentre L (siteCoords x i) + g.lower (offsetFromCentre L (siteCoords x i)),
    fun i => siteCoords x i - offsetFromCentre L (siteCoords x i) + g.upper (offsetFromCentre L (siteCoords x i)))
theorem lumpCornerPair_side {L : ℕ} (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (x : F.Site j) (i : Fin 4) :
    (lumpCornerPair g x).1 i ≤ (lumpCornerPair g x).2 i ∧ sideWidth (lumpCornerPair g x) i < 2 ^ 15 := by
  obtain ⟨_, ho⟩ := TorusLumps.offsetFromCentre_spec hL hodd (siteCoords x i)
  have hs := g.interval_length _ ho; simp only [lumpCornerPair, sideWidth]
  constructor <;> linarith [hs.1, hs.2]
theorem largestSide_boxOfCorners_le (q : CornerPair) (hq : ∀ i, q.1 i ≤ q.2 i) :
    largestSide (boxOfCorners F j q) ≤ maxSideWidth q := Finset.sup_le fun i _ => by
  have h1 : (boxOfCorners F j q).image (fun x => x i) ⊆
      (Finset.Icc (q.1 i) (q.2 i)).image fun c : ℤ => (c : ZMod (F.period j i)) := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_boxOfCorners.mp hx
    exact Finset.mem_image.mpr ⟨a i, Finset.mem_Icc.mpr (ha i), rfl⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le; rw [Int.card_Icc] at h2
  have h3 : (sideWidth q i).toNat ≤ maxSideWidth q :=
    Finset.le_sup (f := fun i : Fin 4 => (sideWidth q i).toNat) (Finset.mem_univ i)
  simp only [sideWidth] at h3; omega
theorem width_excluded (g : LumpGrid F.blockSide) (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (u : F.Cell)
    (hodd : Odd F.blockSide) (hlump : ∀ l ∈ h, IsLump g l) :
    ∑ Z ∈ excludedBoxes J₀ h u, largestSide Z ≤ (2 ^ 15 + 2 * exclusionRadius F.blockSide J₀) * J₀ := by
  unfold excludedBoxes; split
  · simp
  rename_i hnc
  let m := exclusionRadius F.blockSide J₀
  refine (Finset.sum_le_sum (g := fun _ => 2 ^ 15 + 2 * m) (fun Z hZ => ?_)).trans ?_
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hZ; obtain ⟨x, rfl⟩ := hlump l (Finset.mem_filter.mp hl).1
    have hb := lumpCornerPair_side (by obtain ⟨k, hk⟩ := hodd; omega : 0 < F.blockSide) hodd g x
    let q := lumpCornerPair g x; change largestSide (thicken m (boxSites F.depth q.1 q.2)) ≤ _
    rw [thicken_boxSites m _ _ fun i => (hb i).1]
    refine (largestSide_boxOfCorners_le (fun i => q.1 i - m, fun i => q.2 i + m)
      (fun i => by have hq : q.1 i ≤ q.2 i := (hb i).1; simp only; omega)).trans ?_
    refine Finset.sup_le fun i _ => ?_
    have hq : sideWidth q i < 2 ^ 15 := (hb i).2; simp only [sideWidth] at hq ⊢; omega
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    apply Nat.mul_le_mul_left; exact Finset.card_image_le.trans (le_of_not_ge hnc)
end YangMills.Construction.CornerBoxes
end
