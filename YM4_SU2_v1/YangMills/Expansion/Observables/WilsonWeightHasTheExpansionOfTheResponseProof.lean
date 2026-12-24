import YangMills.Expansion.WilsonSharesAreACurvatureFamilyProof
namespace YangMills.Construction.WeightedResponses.WeightExtension
open TorusFields TorusLumps BlockAverages
noncomputable def blockOffsets (L : ℕ) : ℕ → Finset (Fin 4 → ℤ)
  | 0 => {0}
  | t + 1 => (centredCube L ×ˢ blockOffsets L t).image fun p => (fun i => (L : ℤ) ^ t * p.1 i) + p.2

theorem blockOffsets_subset_centredCube {L : ℕ} (hL : Odd L) : ∀ t, blockOffsets L t ⊆ centredCube (L ^ t)
  | 0 => by simpa [blockOffsets] using centredCube_origin (by decide : 0 < 1)
  | t + 1 => by
    intro v hv; obtain ⟨⟨q, r⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hp
    rw [pow_succ]; change (fun i => (L : ℤ) ^ t * q i + r i) ∈ _
    simpa only [Nat.cast_pow] using
      centredCube_join_digits (pow_pos hL.pos t) hq (blockOffsets_subset_centredCube hL t hr)

theorem two_mul_abs_le_of_mem_blockOffsets {L : ℕ} (hL : Odd L)
    (t : ℕ) {v : Fin 4 → ℤ} (hv : v ∈ blockOffsets L t) (i : Fin 4) : 2 * |v i| ≤ (L : ℤ) ^ t - 1 := by
  have h := centredCube_mem_abs.mp (blockOffsets_subset_centredCube hL t hv) i
  rw [Nat.cast_pow] at h; omega

theorem fineCentre_apply_of_cast (L t : ℕ) {n : ℕ} [NeZero n] (y : TorusSite n)
    (i : Fin 4) (u : ℤ) (hu : (u : ZMod n) = y i) :
    fineCentre L t y i = (((L : ℤ) ^ t * u : ℤ) : ZMod (fineSide L t n)) :=
  intCast_mul_eq_of_eq (p := n) (q := fineSide L t n) (c := (L : ℤ) ^ t)
    (by rw [fineSide_eq]; push_cast; rfl) ((ZMod.intCast_zmod_cast _).trans hu.symm)

open StepSettings BlockOffsets
variable {L : ℕ} [NeZero L]
theorem fineCentre_fineSite (t n : ℕ) [NeZero n] (Y : TorusSite n) (a : Fin 4 → ℤ) :
    fineCentre L t (fineSite L Y 0 a : TorusSite (n * L)) =
      ((fineCentre L (t + 1) Y : TorusSite (fineSide L (t + 1) n)) : TorusSite (fineSide L t (n * L))) +
        siteOfInt (fun i => (L : ℤ) ^ t * a i) := funext fun i => by
  rw [fineCentre_apply_of_cast L t (fineSite L Y 0 a) i ((L : ℤ) * (((Y i).cast : ℤ) + 0) + a i) rfl]
  change _ = (((L : ℤ) ^ (t + 1) * ((Y i).cast : ℤ) : ℤ) : ZMod (fineSide L t (n * L))) +
    (((L : ℤ) ^ t * a i : ℤ) : ZMod (fineSide L t (n * L)))
  rw [← Int.cast_add]; congr 1; ring
theorem fineBlock_eq_image (hL : Odd L) : ∀ (t n : ℕ) [NeZero n] (y : TorusSite n),
    fineBlock L t n y = (blockOffsets L t).image fun v => fineCentre L t y + siteOfInt v
  | 0, n, _, y => by
    have h0 : fineCentre L 0 y = y := funext fun i => by
      change (((L : ℤ) ^ 0 * ((y i).cast : ℤ) : ℤ) : ZMod n) = y i; simp
    change ({y} : Finset (TorusSite n)) = _; simp only [blockOffsets, Finset.image_singleton]
    rw [(siteOfInt_zero_offset : (siteOfInt (0 : Fin 4 → ℤ) : TorusSite (fineSide L 0 n)) = 0), add_zero, h0]
    rfl
  | t + 1, n, _, Y => by
    have sites : sitesInBlocks L {Y} = (centredCube L).image (fineSite L Y 0) := by
      ext x
      simp only [sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_image]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨o, ho, e⟩ := exists_fineSite_of_parentBlock hL Y x h; exact ⟨o, ho, e.symm⟩
      · rintro ⟨o, ho, rfl⟩; exact parentBlock_fineSite_zero hL Y ho
    erw [fineBlock, sites, Finset.image_biUnion, blockOffsets, Finset.product_eq_biUnion]
    simp only [fineBlock_eq_image hL t (n * L), Finset.biUnion_image, Finset.image_image,
      Function.comp_def, fineCentre_fineSite, BlockOffsets.siteOfInt_add, ← add_assoc]
    rfl
end YangMills.Construction.WeightedResponses.WeightExtension

namespace YangMills.Construction.ResponseInTheExpansion.SupportsSeparated
open TorusFields TorusLumps WeightedResponses
theorem two_mul_supDist_fineCentre_add_one_le (L : ℕ) [NeZero L] (hL : Odd L)
    (t n : ℕ) [NeZero n] (y : TorusSite n) (c : TorusSite (fineSide L t n)) (hc : c ∈ fineBlock L t n y) :
    2 * TorusFields.supDist c (fineCentre L t y) + 1 ≤ L ^ t := by
  rw [WeightExtension.fineBlock_eq_image hL t n y] at hc; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
  have hb (i) : (v i).natAbs ≤ (L ^ t - 1) / 2 := by
    have h := WeightExtension.two_mul_abs_le_of_mem_blockOffsets hL t hv i
    rw [← Nat.cast_pow, ← Int.natCast_natAbs] at h; omega
  rw [TorusFields.supDist_comm]
  have h := TorusFields.supDist_add_siteOfInt_le (fineCentre L t y) v _ hb
  have hpos := pow_pos hL.pos t; omega
open WeightedResponses.DoubledSites
theorem supDist_fineCentre_le (L t n : ℕ) [NeZero L] [NeZero n] (y y' : TorusSite n) :
    _root_.YangMills.Construction.TorusFields.supDist (fineCentre L t y) (fineCentre L t y') ≤ L ^ t * _root_.YangMills.Construction.TorusFields.supDist y y' := by
  obtain ⟨e, he, hb⟩ := exists_offset_of_supDist y y'
  have hd : fineCentre L t y' = fineCentre L t y + siteOfInt (fun i => (L : ℤ) ^ t * e i) := funext fun i => by
    have hcast : ((((y i).cast : ℤ) + e i : ℤ) : ZMod n) = y' i := by rw [he]; simp [siteOfInt]
    rw [WeightExtension.fineCentre_apply_of_cast L t _ _ _ hcast, mul_add, Int.cast_add]; rfl
  rw [hd]; refine TorusFields.supDist_add_siteOfInt_le _ _ _ fun i => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hb i)
/-- The doubled barycentre of a plaquette meeting a block is within one block side
of the doubled centre, in the doubled torus. -/
theorem supDist_doubleCentre_le {L t n : ℕ} [NeZero L] [NeZero n] (hL : Odd L)
    {y : TorusSite n} {p : TorusPlaquette (fineSide L t n)} (hp : IsPlaquetteAt L t y p) :
    TorusFields.supDist (doubleSite (fineCentre L t y)) (doubledBarycentre p) ≤ L ^ t := by
  obtain ⟨ho, c, hc, hcb⟩ := hp; refine (TorusFields.supDist_triangle _ (doubleSite c) _).trans ?_
  refine (Nat.add_le_add (supDist_doubleSite_le _ _) (supDist_doubleSite_doubledBarycentre_le p ho hc)).trans ?_
  rw [TorusFields.supDist_comm]; exact two_mul_supDist_fineCentre_add_one_le L hL t n y c hcb

/-- The same bound as an integer displacement from any lift of the coarse site. -/
theorem doubledBarycentre_offset {L t n : ℕ} [NeZero L] [NeZero n] (hL : Odd L)
    {y : TorusSite n} {p : TorusPlaquette (fineSide L t n)} (hp : IsPlaquetteAt L t y p)
    (i : Fin 4) (Y : ℤ) (hY : (Y : ZMod n) = y i) : ∃ δ : ℤ, |δ| ≤ (L : ℤ) ^ t ∧
      doubledBarycentre p i = ((2 * (L : ℤ) ^ t * Y + δ : ℤ) : ZMod (2 * fineSide L t n)) := by
  obtain ⟨e, he, hb⟩ := exists_offset_of_supDist (doubleSite (fineCentre L t y)) (doubledBarycentre p)
  refine ⟨e i, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      (Nat.cast_le.mpr ((hb i).trans (supDist_doubleCentre_le hL hp)) : ((e i).natAbs : ℤ) ≤ ((L ^ t : ℕ) : ℤ))
  · have hcast := (WeightExtension.fineCentre_apply_of_cast L t y i Y hY).symm
    have hdouble := two_mul_val_add_cast (0 : ZMod (fineSide L t n)) ((L : ℤ) ^ t * Y)
    rw [hcast, zero_add, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_add, ← mul_assoc] at hdouble
    rw [he, Pi.add_apply, Int.cast_add, ← hdouble]; rfl

theorem supDist_doubledBarycentre_le (L : ℕ) [NeZero L] (hL : Odd L) (t n : ℕ) [NeZero n]
    (y y' : TorusSite n) (p p' : TorusPlaquette (fineSide L t n)) (hp : IsPlaquetteAt L t y p)
    (hp' : IsPlaquetteAt L t y' p') :
    _root_.YangMills.Construction.TorusFields.supDist (doubledBarycentre p) (doubledBarycentre p') ≤ 2 * L ^ t * (1 + _root_.YangMills.Construction.TorusFields.supDist y y') := by
  have h1 := supDist_doubleCentre_le hL hp
  have h2 := supDist_doubleCentre_le hL hp'
  have h3 := (supDist_doubleSite_le (fineCentre L t y) (fineCentre L t y')).trans
    (Nat.mul_le_mul_left _ (supDist_fineCentre_le L t n y y'))
  have t1 := TorusFields.supDist_triangle (doubledBarycentre p) (doubleSite (fineCentre L t y)) (doubledBarycentre p')
  have t2 := TorusFields.supDist_triangle (doubleSite (fineCentre L t y)) (doubleSite (fineCentre L t y')) (doubledBarycentre p')
  rw [TorusFields.supDist_comm] at h1; rw [mul_add, mul_one, mul_assoc]; omega
end YangMills.Construction.ResponseInTheExpansion.SupportsSeparated
section
namespace YangMills.Construction.WeightedResponses
open TorusFields StepSettings BlockAverages
def agreeingWeightExtensionStatement : Prop := ∀ (L t : ℕ) [NeZero L] (n n' : ℕ) [NeZero n] [NeZero n']
    (y : TorusSite n) (y' : TorusSite n') (h : PlaquetteWeight (fineSide L t n)) (h' : PlaquetteWeight
    (fineSide L t n')), Odd L → 8 ≤ n → 8 ≤ n' → WeightsAgreeAt L t y y' h h' → ∃ h'' : PlaquetteWeight
    (fineSide L t n'), (∀ p, IsPlaquetteAt L t y' p → h'' p = h' p) ∧ weightNorm L t h'' ≤ weightNorm L t h
end YangMills.Construction.WeightedResponses
set_option linter.unusedVariables false
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps BlockOffsets
theorem weightSup_nonneg {m : ℕ} (h : PlaquetteWeight m) : 0 ≤ weightSup h := Real.iSup_nonneg fun _ => abs_nonneg _
theorem abs_le_weightSup {m : ℕ} [NeZero m] (h : PlaquetteWeight m) (p : OrientedPlaquette m) : |h p.1| ≤ weightSup h :=
  le_ciSup (f := fun p : OrientedPlaquette m => |h p.1|) (Set.finite_range _).bddAbove p
theorem blockMeanIsLinearAndLocal_holds : BlockMeanIsLinearAndLocal := by
  intro L _ hodd t
  induction t with
  | zero =>
    refine @fun n _ y => ⟨?_, fun a b f g => ?_, blockMean_congr_on_support L 0 n y⟩
    · change 1 / 24 * ∑ p ∈ plaquettesIn Finset.univ, vertexMultiplicity y p * constOneWeight n p = 1
      rw [PlaquetteVertices.sum_vertexMultiplicity_mul]
      norm_num [constOneWeight, Finset.sum_const, nsmul_eq_mul, PlaquetteVertices.card_vertexSlots]
    · simp only [blockMean, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
  | succ t ih =>
    refine @fun n _ Y => ⟨?_, fun a b f g => ?_, blockMean_congr_on_support L (t + 1) n Y⟩
    · have hone (z) := (ih (n * L) z).1; simp only [blockMean, fineSide, hone]
      rw [sum_sitesInBlocks hodd Y fun _ => (1 : ℝ)]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [card_centredCube hodd]; push_cast
      have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
      field_simp
    · have hlin (z) := (ih (n * L) z).2.1 a b f g
      simp only [blockMean, fineSide, hlin, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.WeightedResponses.NearMeans
open TorusFields TorusLumps BlockOffsets BlockAverages
variable {L : ℕ} [NeZero L]
theorem barycentreDist_le_one_of_same_site (hodd : Odd L) (t n : ℕ) [NeZero n] (y : TorusSite n)
    (p p' : TorusPlaquette (fineSide L t n))
    (hp : IsPlaquetteAt L t y p) (hp' : IsPlaquetteAt L t y p') : barycentreDist L t p p' ≤ 1 := by
  have h : TorusFields.supDist (doubledBarycentre p) (doubledBarycentre p') ≤ 2 * L ^ t := by
    have hbound := ResponseInTheExpansion.SupportsSeparated.supDist_doubledBarycentre_le L hodd t n y y p p' hp hp'
    simpa only [TorusFields.supDist_self, add_zero, mul_one] using hbound
  unfold barycentreDist; have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [div_le_one (mul_pos (by norm_num) (pow_pos hL t))]; exact_mod_cast h
theorem blockMean_nonneg (hodd : Odd L) : (t n : ℕ) → [NeZero n] → (y : TorusSite n) →
    (h : PlaquetteWeight (fineSide L t n)) → (∀ p, IsPlaquetteAt L t y p → 0 ≤ h p) → 0 ≤ blockMean L t n y h
  | 0, n, _, y, h, hh => by
    show 0 ≤ (1 / 24 : ℝ) * ∑ p ∈ plaquettesIn (n := n) Finset.univ, vertexMultiplicity y p * h p
    rw [PlaquetteVertices.sum_vertexMultiplicity_mul y h]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi =>
      hh _ ⟨(Finset.mem_filter.mp hi).2, y,
        PlaquetteVertices.mem_plaquetteVertices_plaquetteAtVertex y i, Finset.mem_singleton_self y⟩)
  | t + 1, n, _, Y, h, hh => show 0 ≤ ((L : ℝ) ^ 4)⁻¹ * ∑ z ∈ sitesInBlocks L {Y}, blockMean L t (n * L) z h by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => ?_)
    exact blockMean_nonneg hodd t (n * L) z h fun p hp => hh p (isPlaquetteAt_succ_of_mem_sitesInBlocks hz hp)
theorem blockMean_close (hW : BlockMeanIsLinearAndLocal) (hodd : Odd L) (t n : ℕ) [NeZero n]
    (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (c d : ℝ)
    (hh : ∀ p, IsPlaquetteAt L t y p → |h p - c| ≤ d) : |blockMean L t n y h - c| ≤ d := by
  obtain ⟨hone, hlin, -⟩ := hW L hodd t n y
  have pos (a b : ℝ) (hp : ∀ p, IsPlaquetteAt L t y p → 0 ≤ a * h p + b) : 0 ≤ a * blockMean L t n y h + b := by
    have h1 := blockMean_nonneg hodd t n y (fun p => a * h p + b * constOneWeight _ p)
      (fun p hq => by simpa [constOneWeight] using hp p hq)
    rwa [hlin, hone, mul_one] at h1
  have lo := pos 1 (d - c) (fun p hp => by linarith [(abs_le.mp (hh p hp)).1])
  have hi := pos (-1) (d + c) (fun p hp => by linarith [(abs_le.mp (hh p hp)).2])
  rw [abs_le]
  constructor <;> linarith
theorem abs_sub_blockMean_le_sharp (hW : BlockMeanIsLinearAndLocal) (hodd : Odd L) (t n : ℕ) [NeZero n]
    (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (p : TorusPlaquette (fineSide L t n))
    (hp : IsPlaquetteAt L t y p) : |h p - blockMean L t n y h| ≤ weightLipschitz L t h := by
  rw [abs_sub_comm]; have hL : (0 : ℝ) < L := by exact_mod_cast hodd.pos
  refine blockMean_close hW hodd t n y h _ _ fun q hq => ?_
  exact (DoubledSites.abs_sub_le_weightLipschitz_mul L t (pow_pos hL t) h q p hq.1 hp.1).trans (mul_le_of_le_one_right
    (DoubledSites.weightLipschitz_nonneg L t h) (barycentreDist_le_one_of_same_site hodd t n y q p hq hp))
theorem abs_sub_blockMean_le (hW : BlockMeanIsLinearAndLocal) (hodd : Odd L) (t n : ℕ) [NeZero n]
    (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (p : TorusPlaquette (fineSide L t n))
    (hp : IsPlaquetteAt L t y p) : |h p - blockMean L t n y h| ≤ 3 * weightLipschitz L t h :=
  (abs_sub_blockMean_le_sharp hW hodd t n y h p hp).trans
    (le_mul_of_one_le_left (DoubledSites.weightLipschitz_nonneg L t h) (by norm_num))

theorem weightsCloseToBlockMeans (hW : BlockMeanIsLinearAndLocal) : WeightsCloseToBlockMeans := by
  intro L _ hodd t n _ y
  refine ⟨fun h => ?_, fun h p hp => abs_sub_blockMean_le hW hodd t n y h p hp, fun h z hz => ?_⟩
  · simpa only [sub_zero] using blockMean_close hW hodd t n y h 0 (weightSup h)
      (fun p hp => by simpa only [sub_zero] using abs_le_weightSup h ⟨p, hp.1⟩)
  · exact blockMean_close hW hodd t (n * L) z h _ _ fun p hp =>
      abs_sub_blockMean_le hW hodd (t + 1) n y h p (isPlaquetteAt_succ_of_mem_sitesInBlocks hz hp)
end YangMills.Construction.WeightedResponses.NearMeans

noncomputable section
namespace YangMills.Construction.AgreeingWeightsProof
open BlockAverages hiding unitStep
open WeightedResponses TorusLumps TorusFields StepSettings BlockOffsets
section Weights
open WeightedResponses.DoubledSites (doubledOffset doubledBarycentre_add_siteOfInt)
open scoped Classical
variable {L : ℕ} [NeZero L]
private theorem fineCentre_depth_zero {n : ℕ} [NeZero n] (y : TorusSite n) :
    (fineCentre L 0 y : TorusSite (fineSide L 0 n)) = y := by
  simpa [fineCentre, fineSide] using siteOfInt_cast_self y
private def offsetSite (L r : ℕ) {n : ℕ} (y : TorusSite n) (z : Fin 4 → ℤ) : TorusSite (fineSide L r n) :=
  fineCentre L r y + siteOfInt z
private def scaledOffset (L t : ℕ) (o : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => (L : ℤ) ^ t * o i
private theorem offsetSite_fineSite (t : ℕ) {n : ℕ} [NeZero n] (Y : TorusSite n) (o z : Fin 4 → ℤ) :
    offsetSite L t (fineSite L Y 0 o) z = offsetSite L (t + 1) Y (scaledOffset L t o + z) := by
  unfold offsetSite scaledOffset
  rw [WeightExtension.fineCentre_fineSite, BlockOffsets.siteOfInt_add]; exact add_assoc _ _ _
theorem weightsAgreeAt_fineSite (hodd : Odd L) (t : ℕ) {n n' : ℕ} [NeZero n] [NeZero n']
    (Y : TorusSite n) (Y' : TorusSite n') (h : PlaquetteWeight (fineSide L (t + 1) n))
    (h' : PlaquetteWeight (fineSide L (t + 1) n')) (hag : WeightsAgreeAt L (t + 1) Y Y' h h')
    {o : Fin 4 → ℤ} (ho : o ∈ centredCube L) : WeightsAgreeAt L t (fineSite L Y 0 o) (fineSite L Y' 0 o) h h' := by
  intro z μ ν hzb hz
  have e1 : offsetSite L t (fineSite L Y 0 o) z = offsetSite L (t + 1) Y (scaledOffset L t o + z) :=
    offsetSite_fineSite t Y o z
  have e2 : offsetSite L t (fineSite L Y' 0 o) z = offsetSite L (t + 1) Y' (scaledOffset L t o + z) :=
    offsetSite_fineSite t Y' o z
  have hz' : IsPlaquetteAt L (t + 1) Y (offsetSite L (t + 1) Y (scaledOffset L t o + z), μ, ν) := by
    have := (isPlaquetteAt_succ Y _).2 ⟨_, BlockOffsets.parentBlock_fineSite_zero hodd Y ho, hz⟩
    have e3 : (fineCentre L t (fineSite L Y 0 o) + siteOfInt z : TorusSite (fineSide L t (n * L))) =
      offsetSite L t (fineSite L Y 0 o) z := rfl
    rwa [e3, e1] at this
  have hb (i) : |(scaledOffset L t o + z) i| ≤ (L : ℤ) ^ (t + 1) := by
    have ho' := centredCube_mem_abs.mp ho i; have hscale : (0 : ℤ) ≤ (L : ℤ) ^ t := by positivity
    refine (abs_add_le ((L : ℤ) ^ t * o i) (z i)).trans ?_; rw [abs_mul, abs_of_nonneg hscale, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (by omega : |o i| + 1 ≤ (L : ℤ)) hscale, hzb i]
  have h3 := hag _ μ ν hb hz'
  show h (offsetSite L t (fineSite L Y 0 o) z, μ, ν) = h' (offsetSite L t (fineSite L Y' 0 o) z, μ, ν)
  rwa [e1, e2]
open PlaquetteVertices in
theorem weightsAgreeAt_vertex {n n' : ℕ} [NeZero n] [NeZero n'] {y : TorusSite n} {y' : TorusSite n'}
    {h : PlaquetteWeight n} {h' : PlaquetteWeight n'} (hag : WeightsAgreeAt L 0 y y' h h')
    {i : VertexSlot} (hi : i ∈ vertexSlots) : h (plaquetteAtVertex y i) = h' (plaquetteAtVertex y' i) := by
  have hz (j) : |slotOffset i j| ≤ (L : ℤ) ^ 0 := by simpa only [pow_zero] using! abs_slotOffset_le_one hi j
  have h₀ := hag (slotOffset i) i.1 i.2.1 hz (by
    rw [fineCentre_depth_zero]
    exact ⟨(Finset.mem_filter.mp hi).2, y, mem_plaquetteVertices_plaquetteAtVertex y i,
      Finset.mem_singleton_self y⟩)
  rwa [fineCentre_depth_zero, fineCentre_depth_zero] at h₀
open PlaquetteVertices in
theorem blockMean_eq_of_weightsAgreeAt (hodd : Odd L) (t : ℕ) : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (y : TorusSite n)
    (y' : TorusSite n') (h : PlaquetteWeight (fineSide L t n)) (h' : PlaquetteWeight (fineSide L t n')),
    WeightsAgreeAt L t y y' h h' → blockMean L t n y h = blockMean L t n' y' h' := by
  induction t with
  | zero =>
    intro n n' _ _ y y' h h' hag
    show (1 / 24 : ℝ) * ∑ p ∈ plaquettesIn (n := n) Finset.univ, vertexMultiplicity y p * h p =
      (1 / 24 : ℝ) * ∑ p ∈ plaquettesIn (n := n') Finset.univ, vertexMultiplicity y' p * h' p
    rw [sum_vertexMultiplicity_mul y h, sum_vertexMultiplicity_mul y' h']; congr 1
    exact Finset.sum_congr rfl fun i hi => weightsAgreeAt_vertex hag hi
  | succ t ih =>
    intro n n' _ _ Y Y' h h' hag
    show ((L : ℝ) ^ 4)⁻¹ * ∑ y ∈ sitesInBlocks L {Y}, blockMean L t (n * L) y h =
      ((L : ℝ) ^ 4)⁻¹ * ∑ y ∈ sitesInBlocks L {Y'}, blockMean L t (n' * L) y h'
    rw [BlockOffsets.sum_sitesInBlocks hodd Y, BlockOffsets.sum_sitesInBlocks hodd Y']
    congr 1; exact Finset.sum_congr rfl fun o ho => ih _ _ _ _ (weightsAgreeAt_fineSite hodd t Y Y' h h' hag ho)
/-- At period at least eight, even the full box of offsets in the agreement test
has the same doubled barycentre distances on every torus. -/
private theorem barycentreDist_offsetSite (r : ℕ) {n : ℕ} [NeZero n] (hn : 8 ≤ n) (y : TorusSite n)
    (μ ν μ' ν' : Fin 4) {z z' : Fin 4 → ℤ} (hz : OffsetInBox (L ^ r) z) (hz' : OffsetInBox (L ^ r) z') :
    barycentreDist L r (offsetSite L r y z, μ, ν) (offsetSite L r y z', μ', ν') =
    (offsetSupNorm (doubledOffset z μ ν - doubledOffset z' μ' ν') : ℝ) / (2 * (L : ℝ) ^ r) := by
  unfold barycentreDist offsetSite; rw [doubledBarycentre_add_siteOfInt, doubledBarycentre_add_siteOfInt]
  congr 2; apply BlockOffsets.supDist_translated_offsets; intro i
  have error (v : Fin 4 → ℤ) (a b : Fin 4) :
      0 ≤ doubledOffset v a b i - 2 * v i ∧ doubledOffset v a b i - 2 * v i ≤ 2 := by
    unfold doubledOffset
    split_ifs <;> omega
  have e := error z μ ν; have e' := error z' μ' ν'
  have h := abs_le.mp (hz i); have h' := abs_le.mp (hz' i)
  have hs := Nat.mul_le_mul_right (L ^ r) hn; have hL := pow_pos (NeZero.pos L) r
  rw [Pi.sub_apply, fineSide_eq, Nat.cast_mul, Nat.cast_ofNat,
    mul_lt_mul_iff_right₀ (by decide : (0 : ℤ) < 2), abs_lt]
  omega
theorem _root_.YangMills.Construction.WeightedResponses.exists_weight_extension :
  ∀ (L : ℕ) [NeZero L], Odd L → ∀ (t n n' : ℕ) [NeZero n] [NeZero n'], 8 ≤ n → 8 ≤ n' →
    ∀ (y : TorusSite n) (y' : TorusSite n') (h : PlaquetteWeight (fineSide L t n)),
      ∃ h' : PlaquetteWeight (fineSide L t n'), WeightsAgreeAt L t y y' h h' ∧ weightNorm L t h' ≤ weightNorm L t h := by
  intro L _ hodd r n n' _ _ hn₈ hn₈' Y Y' h
  -- Use the common offsets themselves as interpolation data on the target torus.
  let Q : Finset ((Fin 4 → ℤ) × Fin 4 × Fin 4) :=
    (centredCube (2 * L ^ r + 1) ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).filter fun q => q.2.1 < q.2.2
  have mem_Q (p) : p ∈ Q ↔ OffsetInBox (L ^ r) p.1 ∧ p.2.1 < p.2.2 := by
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      TopLevelSites.mem_centredCube_iff_offset]
  let atSite {m : ℕ} (y : TorusSite m) (q : (Fin 4 → ℤ) × Fin 4 × Fin 4) :
      TorusPlaquette (fineSide L r m) := (offsetSite L r y q.1, q.2)
  have hΛ := DoubledSites.weightLipschitz_nonneg L r h; have hM := weightSup_nonneg h
  have hLip (p) (hp : p ∈ Q) (q) (hq : q ∈ Q) :
      h (atSite Y p) ≤ h (atSite Y q) + weightLipschitz L r h * barycentreDist L r (atSite Y' p) (atSite Y' q) := by
    obtain ⟨hz, hμ⟩ := (mem_Q p).mp hp
    obtain ⟨hz', hμ'⟩ := (mem_Q q).mp hq
    have hd : barycentreDist L r (atSite Y' p) (atSite Y' q) = barycentreDist L r (atSite Y p) (atSite Y q) :=
      (barycentreDist_offsetSite r hn₈' Y' p.2.1 p.2.2 q.2.1 q.2.2 hz hz').trans
        (barycentreDist_offsetSite r hn₈ Y p.2.1 p.2.2 q.2.1 q.2.2 hz hz').symm
    rw [hd]; have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (DoubledSites.abs_sub_le_weightLipschitz_mul L r (pow_pos hL r) h (atSite Y p) (atSite Y q) hμ hμ'))
  obtain ⟨g, hag, hsup, hlip⟩ := exists_bounded_lipschitz_extension
    (P := TorusPlaquette (fineSide L r n')) (barycentreDist L r) (fun p => by rw [barycentreDist, supDist_self]; simp)
    (fun p q => by unfold barycentreDist; rw [supDist_comm])
    (fun p q z => by
      unfold barycentreDist; rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast supDist_triangle (doubledBarycentre p) (doubledBarycentre q) (doubledBarycentre z))
    Q (atSite Y') (fun p => h (atSite Y p)) hM hΛ
    (fun p hp => abs_le_weightSup h ⟨atSite Y p, ((mem_Q p).mp hp).2⟩) hLip
  refine ⟨g, ?_, max_le_max (Real.iSup_le (fun p => hsup p.1) hM) (Real.iSup_le
    (fun pp => div_le_of_le_mul₀ (barycentreDist_nonneg L r _ _) hΛ (hlip _ _)) hΛ)⟩
  refine @fun z μ ν hz hp => (hag (z, μ, ν) ((mem_Q _).mpr ⟨?_, hp.1⟩)).symm
  simpa only [OffsetInBox, Nat.cast_pow] using hz
end Weights
theorem _root_.YangMills.Construction.WeightedResponses.agreeingWeightExtension : agreeingWeightExtensionStatement := by
  intro L r _ n n' _ _ Y Y' h h' hodd hn hn' hag
  obtain ⟨g, hg, hnorm⟩ := exists_weight_extension L hodd r n n' hn hn' Y Y' h
  refine ⟨g, ?_, hnorm⟩; rintro ⟨x, μ, ν⟩ ⟨hμ, c, hc, hblock⟩
  change μ < ν at hμ; rw [WeightExtension.fineBlock_eq_image hodd r n' Y'] at hblock
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hblock
  obtain ⟨a, b, ha, hb, hx⟩ := (DoubledSites.mem_plaquetteVertices_iff x _ μ ν).mp hc
  let z := v - DoubledSites.cornerOffset a b μ ν
  have shift {m : ℕ} (y : TorusSite m) : fineCentre L r y + siteOfInt z +
    siteOfInt (DoubledSites.cornerOffset a b μ ν) = fineCentre L r y + siteOfInt v := by
    rw [add_assoc, ← BlockOffsets.siteOfInt_add, show z + DoubledSites.cornerOffset a b μ ν = v from sub_add_cancel _ _]
  have hx' : x = fineCentre L r Y' + siteOfInt z := add_right_cancel (hx.symm.trans (shift Y').symm)
  have hz (i) : |z i| ≤ (L : ℤ) ^ r := by
    have h := WeightExtension.two_mul_abs_le_of_mem_blockOffsets hodd r hv i
    have hv' := abs_le.mp (le_refl |v i|); have hne := hμ.ne
    rw [abs_le]; simp only [z, Pi.sub_apply, DoubledSites.cornerOffset]
    split_ifs <;> omega
  have hat : IsPlaquetteAt L r Y (fineCentre L r Y + siteOfInt z, μ, ν) := by
    refine ⟨hμ, fineCentre L r Y + siteOfInt v, ?_, ?_⟩
    · exact (DoubledSites.mem_plaquetteVertices_iff _ _ _ _).mpr ⟨a, b, ha, hb, (shift Y).symm⟩
    · rw [WeightExtension.fineBlock_eq_image hodd r n Y]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  simpa only [hx'] using! (hg z μ ν hz hat).symm.trans (hag z μ ν hz hat)
end YangMills.Construction.AgreeingWeightsProof
end
end
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps WeightedResponses StepCosts
section
variable {n : ℕ}

-- Energies
theorem plaquetteEnergyOf_nonneg (W : TorusField n) (p : TorusPlaquette n) : 0 ≤ plaquetteEnergyOf W p :=
  plaquetteEnergy_nonneg _ _ _ _
theorem plaquetteEnergyOf_trivialField (p : TorusPlaquette n) : plaquetteEnergyOf (trivialField n) p = 0 := by
  simp [plaquetteEnergyOf, plaquetteEnergy, holonomy_trivialField]
theorem siteResponse_eq_sum [NeZero n] (y : TorusSite n) (W : TorusField n) (h : PlaquetteWeight n) :
    siteResponse y W h =
      (1 / 4) * ∑ i ∈ cornerChoices, h (plaquetteAt y i) * plaquetteEnergyOf W (plaquetteAt y i) := by
  refine Eq.trans ?_ (congrArg ((1 / 4 : ℝ) * ·)
    (PlaquetteVertices.sum_vertexMultiplicity_mul y fun p => h p * plaquetteEnergyOf W p))
  rw [siteResponse, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem siteResponse_trivialField [NeZero n] (y : TorusSite n) (h : PlaquetteWeight n) :
    siteResponse y (trivialField n) h = 0 := by simp [siteResponse, plaquetteEnergyOf_trivialField]
-- Doubled
theorem abs_sub_blockMean_le (L : ℕ) [NeZero L] [NeZero n] (y : TorusSite n)
    (h : PlaquetteWeight n) {i : CornerChoice} (hi : i ∈ cornerChoices) :
    |h (plaquetteAt y i) - blockMean L 0 n y h| ≤ weightLipschitz L 0 h := by
  have hb := NearMeans.abs_sub_blockMean_le_sharp blockMeanIsLinearAndLocal_holds
    (L := 1) (by decide) 0 n y h (plaquetteAt y i)
    ⟨(Finset.mem_filter.mp hi).2, y, PlaquetteVertices.mem_plaquetteVertices_plaquetteAtVertex y i, Finset.mem_singleton_self y⟩
  simpa only [fineSide, blockMean, weightLipschitz, barycentreDist, pow_zero] using! hb
noncomputable def remainderCoeff (L : ℕ) [NeZero L] [NeZero n] (y : TorusSite n) (h : PlaquetteWeight n)
    (i : CornerChoice) : ℝ := (1 / 4) * (h (plaquetteAt y i) - blockMean L 0 n y h)
theorem responseRemainder_eq (L : ℕ) [NeZero L] [NeZero n] (y : TorusSite n) (h : PlaquetteWeight n) :
    responseRemainder (wilsonColdResponse L) n y h =
      fun W => ∑ i ∈ cornerChoices, remainderCoeff L y h i * plaquetteEnergyOf W (plaquetteAt y i) := funext fun W => by
  show siteResponse y W h - blockMean L 0 n y h * siteResponse y W (constOneWeight _) = _
  simp only [siteResponse_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [remainderCoeff, constOneWeight]; ring
theorem weightLipschitz_nonneg (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : 0 ≤ weightLipschitz L t h :=
  DoubledSites.weightLipschitz_nonneg L t h
theorem abs_remainderCoeff_le (L : ℕ) [NeZero L] [NeZero n] (y : TorusSite n)
    (h : PlaquetteWeight n) {i : CornerChoice} (hi : i ∈ cornerChoices) :
    |remainderCoeff L y h i| ≤ weightLipschitz L 0 h / 4 := by
  rw [remainderCoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [abs_sub_blockMean_le L y h hi]

theorem centeredRemainder_eq (L : ℕ) [NeZero L] [NeZero n] (y : TorusSite n) (h : PlaquetteWeight n) :
    centeredRemainder (wilsonColdResponse L) n y h = responseRemainder (wilsonColdResponse L) n y h := funext fun W => by
  simp [centeredRemainder, responseRemainder_eq, plaquetteEnergyOf_trivialField]
theorem one_le_weight (ℓ : StepParameters) (hfit : ℓ.Admissible) (m : ℕ) : 1 ≤ ℓ.weight m := by
  simpa [StepParameters.weight] using SharedProofs.weight_mono hfit (Nat.zero_le m)
-- Sizes
theorem abs_siteResponse_le [NeZero n] (y : TorusSite n) (W : TorusField n) (h : PlaquetteWeight n) :
    |siteResponse y W h| ≤ 12 * weightSup h := by
  rw [siteResponse_eq_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : |∑ i ∈ cornerChoices, h (plaquetteAt y i) * plaquetteEnergyOf W (plaquetteAt y i)| ≤
      ∑ _i ∈ cornerChoices, weightSup h * 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (plaquetteEnergyOf_nonneg W _)]; let p := plaquetteAt y i
    exact mul_le_mul (abs_le_weightSup h ⟨p, (Finset.mem_filter.mp hi).2⟩)
      (TorusFrame.plaquetteEnergy_le_two W p.1 p.2.1 p.2.2) (plaquetteEnergyOf_nonneg W p) (weightSup_nonneg h)
  rw [Finset.sum_const, card_cornerChoices] at h1; simp only [nsmul_eq_mul] at h1
  push_cast at h1; linarith
theorem siteResponse_eq_of_agree (L : ℕ) [NeZero L] {n' : ℕ} [NeZero n] [NeZero n'] {W : TorusField n}
    {W' : TorusField n'} {y : TorusSite n} {y' : TorusSite n'} {m : ℕ} (hm : 1 ≤ m)
    (hA : FieldsAgreeNear W W' y y' m) {h : PlaquetteWeight n} {h' : PlaquetteWeight n'}
    (hh : WeightsAgreeAt L 0 y y' h h') : siteResponse y W h = siteResponse y' W' h' := by
  rw [siteResponse_eq_sum, siteResponse_eq_sum]
  refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [plaquetteEnergyOf_eq_of_fieldsAgree hm hA hi]
  exact congrArg (· * plaquetteEnergyOf W' (plaquetteAt y' i)) (AgreeingWeightsProof.weightsAgreeAt_vertex hh hi)
-- Carried
theorem siteResponse_constOne_of_transports {g : TorusIsometry} [NeZero n] {W W' : TorusField n}
    (hc : g.Transports W W') (y : TorusSite n) :
    siteResponse (g.mapSite y) W' (constOneWeight n) = siteResponse y W (constOneWeight n) := by
  unfold siteResponse; refine sum_plaquettes_mapPlaquette g _ _ fun p _ => ?_
  unfold vertexMultiplicity
  rw [← (plaquetteVertices_mapPlaquette g p).count_eq, List.count_map_of_injective _ _ (mapSite_injective g),
    show plaquetteEnergyOf W' (g.mapPlaquette p) = plaquetteEnergyOf W p from
    plaquetteEnergy_mapPlaquette hc p]
  rfl
end
open scoped Classical
section Assembly
variable {ℓ : StepParameters} {β : ℝ} {Λ : LabelSpace} {f : LocalDensity}
  {Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
  {Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ}
  {φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ} {n : ℕ} [NeZero n]
theorem sum_integral_hullDensity (hull : HullExpansion ℓ 0 β (wilsonWeight β) f Λ Dq Φ φ)
    (hb : IsBlockTorusSide ℓ n) (W : TorusField n) : (open Classical in ∑ Y ∈ Finset.univ.filter
    (IsHullState ℓ (clusterRange β) W), ∫ ω, Dq n W Y ω ∂(Measure.pi fun _ : Y => Λ.μ)) = wilsonWeight β n W := by
  have hD : 0 ≤ wilsonWeight β n W := le_of_le_of_eq (Real.exp_pos _).le (WilsonExpansion.wilsonWeight_eq _).symm
  refine Eq.trans ?_ ((congrArg ENNReal.toReal (hull.sum n hb W)).trans (ENNReal.toReal_ofReal hD))
  rw [ENNReal.toReal_sum fun Y hY => ne_top_of_le_ne_top ((hull.sum n hb W).trans_ne ENNReal.ofReal_ne_top)
    (Finset.single_le_sum_of_canonicallyOrdered hY)]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hY' := (Finset.mem_filter.mp hY).2
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hull.nonneg n hb W Y ω hY')
    (by
      have hm := ((hull.borel n hb Y).1 :).comp (measurable_prodMk_left (x := W))
      apply Measurable.aestronglyMeasurable
      simpa [Function.comp_def, hY'] using hm)
theorem responseMass_eq (hull : HullExpansion ℓ 0 β (wilsonWeight β) f Λ Dq Φ φ)
    (hb : IsBlockTorusSide ℓ n) (y : TorusSite n) (W : TorusField n) : responseMass ℓ 0 β Λ Dq
    (wilsonHullResponse ℓ.side Λ.Ω) n y W = siteResponse y W (constOneWeight n) * wilsonWeight β n W := by
  rw [responseMass, ← sum_integral_hullDensity hull hb W, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => integral_const_mul _ _
theorem measurable_siteResponse (y : TorusSite n) (h : PlaquetteWeight n) :
    Measurable fun W : TorusField n => siteResponse y W h := by
  unfold siteResponse
  exact (continuous_finsetSum _ fun p _ => continuous_const.mul
    (continuous_const.mul (continuous_plaquetteEnergy p.1 p.2.1 p.2.2))).measurable
theorem siteResponse_gaugeTransform (y : TorusSite n) (g : TorusSite n → BlockAverages.UnitQuaternion)
    (W : TorusField n) (h : PlaquetteWeight n) :
    siteResponse y (_root_.YangMills.Construction.TorusFields.gaugeTransform g W) h = siteResponse y W h := by
  simp [siteResponse, plaquetteEnergyOf, _root_.YangMills.Construction.TorusFields.plaquetteEnergy_gaugeTransform]
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem coldDensityBounds_zero (hfit : ℓ.Admissible) {E E₃ : ℝ} (hE : 0 ≤ E) (hE₃ : 0 ≤ E₃) :
    ColdDensityBounds ℓ E E₃ (fun _ _ _ => 0) where
  smooth := fun n _ _ y W _ k c X => contDiffAt_const
  gauge := fun _ _ _ _ _ _ _ => rfl
  translation := fun _ _ _ _ _ _ _ => rfl
  decay := fun n _ _ y W _ k c X _ _ _ => by
    rw [WilsonExpansion.mixedDeriv_zero, abs_zero]
    exact div_nonneg (by split_ifs <;> assumption) (WilsonExpansion.weight_pos ℓ _).le
  local_density := fun n n' _ _ _ _ y y' W W' m _ _ _ _ _ k h X _ _ _ => by
    simp only [WilsonExpansion.centered_zero, WilsonExpansion.mixedDeriv_zero, sub_zero, abs_zero]
    exact div_nonneg hE (WilsonExpansion.weight_pos ℓ m).le
  no_curvature_term := fun A A' h h' =>
    ((WilsonExpansion.wilsonWeight_coldExpansion (β := 0) hfit).no_curvature_term A A' h h').tsum_eq
omit [NeZero n] in
theorem siteScore_zero {Ω : Type} (Y : Finset (TorusSite n)) (ω : Y → Ω) (y : TorusSite n) :
    siteScore (fun _ : Ω => (0 : ℝ)) Y ω y = 0 := by
  unfold siteScore
  split_ifs <;> rfl
theorem abs_centered_siteResponse_sub_le (L : ℕ) [NeZero L] {n' : ℕ} [NeZero n'] {W : TorusField n}
    {W' : TorusField n'} {y : TorusSite n} {y' : TorusSite n'} {m : ℕ} (hm : 1 ≤ m)
    (hA : FieldsAgreeNear W W' y y' m) {h : PlaquetteWeight n} {h' : PlaquetteWeight n'}
    (hh : WeightsAgreeAt L 0 y y' h h') (R : ℝ) (hR : 0 ≤ R) :
    |(siteResponse y W h - siteResponse y (trivialField n) h) -
      (siteResponse y' W' h' - siteResponse y' (trivialField n') h')| ≤ R := by
  rw [siteResponse_trivialField, siteResponse_trivialField, siteResponse_eq_of_agree L hm hA hh, sub_self, abs_zero]
  exact hR
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem wilsonWeight_responseBounds {M : ℝ} (hM0 : 0 ≤ M) (hE : PlaquetteEnergyBound M)
    {K : ResponseParameters} (hfit : ℓ.Admissible) (hK : K.Admissible ℓ) (hKc : 2 * (6 * M) * ℓ.weight 2 ≤ K.Kc)
    (hβ : ℓ.y₁ ≤ β) (hull : HullExpansion ℓ 0 β (wilsonWeight β) f Λ Dq Φ φ) : ResponseControl ℓ K 0 β 1 Λ Dq
    (fun _ => 0) (wilsonColdResponse ℓ.side) (wilsonHullResponse ℓ.side Λ.Ω) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have hy := hfit.y₁_ge
  have hβ0 : 0 < β := by linarith
  have hr : 2 ^ 16 ≤ clusterRange β :=
    hfit.range_ge.trans (Nat.ceil_mono (Real.rpow_le_rpow (by linarith) hβ (by norm_num)))
  rw [mul_assoc] at hKc
  have hKc6 : 6 * M * ℓ.weight 2 ≤ K.Kc := by linarith [hK.Kc_ge]
  have hKη : K.Kc ≤ K.Kc / K.η₃ :=
    (le_div_iff₀ hK.η₃_pos).mpr (mul_le_of_le_one_right (by linarith only [hK.Kc_ge]) hK.η₃_le)
  have hC0 : 12 ≤ K.C₀ := by rw [hK.C₀_eq]; linarith [hfit.a_ge, hK.N₀_nonneg, hK.Kc_ge]
  have hm1 : ∀ m : ℕ, (clusterRange β : ℝ) / 64 ≤ m → 1 ≤ m := fun m hm => by
    have h1 : ((2 ^ 16 : ℕ) : ℝ) ≤ clusterRange β := by exact_mod_cast hr
    suffices h2 : (1 : ℝ) ≤ m by exact_mod_cast h2
    · push_cast at h1; linarith
  have hsz : ∀ {m : ℕ} [NeZero m] (y : TorusSite m) (W : TorusField m) (h : PlaquetteWeight m),
      |siteResponse y W h - siteResponse y (trivialField m) h| ≤ K.C₀ * weightNorm ℓ.side 0 h := by
    intro m _ y W h; rw [siteResponse_trivialField, sub_zero]
    refine (abs_siteResponse_le y W h).trans ?_
    calc 12 * weightSup h ≤ 12 * weightNorm ℓ.side 0 h := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ ≤ K.C₀ * weightNorm ℓ.side 0 h := mul_le_mul_of_nonneg_right hC0 (weightNorm_nonneg ℓ.side 0 h)
  have hrpow : 0 ≤ K.Ka * β ^ (-(1 / 2) : ℝ) := mul_nonneg hK.Ka_nonneg (Real.rpow_nonneg hβ0.le _)
  have hinv : 0 ≤ K.Kb * β⁻¹ := mul_nonneg hK.Kb_nonneg (inv_nonneg.mpr hβ0.le)
  exact
    { hull_linear := fun n _ _ y W Y ω _ c h h' => by
        change PlaquetteWeight n at h h'
        change siteResponse y W (fun p => c * h p + h' p) = c * siteResponse y W h + siteResponse y W h'
        simp only [siteResponse, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      hull_reads := fun n _ _ y W Y ω _ h h' hh => siteResponse_congr_on_support ℓ.side y W h h' hh
      hull_borel := fun n _ hb y Y h => by
        have hset := measurableSet_isLiveState Y (hull.borel n hb Y).1
        exact Measurable.ite hset ((measurable_siteResponse y h).comp measurable_fst) measurable_const
      cold_gauge := fun n _ _ y g W _ h => ResponseInTheExpansion.siteResponse_gaugeTransform y g W h
      hull_gauge := fun n _ _ y g W Y ω _ h => ResponseInTheExpansion.siteResponse_gaugeTransform y g W h
      empty := fun n _ _ y W ω _ h => rfl
      mass_carried := fun n _ hb g y W W' hc => by
        rw [responseMass_eq hull hb, responseMass_eq hull hb, siteResponse_constOne_of_transports hc,
          WilsonExpansion.wilsonWeight_eq, WilsonExpansion.wilsonWeight_eq, wilsonAction_of_transports hc]
      cold_carried := fun n _ _ g y W W' _ hc => siteResponse_constOne_of_transports hc y
      share_site := fun n _ _ y W _ => by
        show siteResponse y W (constOneWeight n) - siteResponse y (trivialField n) (constOneWeight n) =
          1 * levelShare ℓ.coupling ℓ.side 0 Finset.univ y W + centered (fun _ _ _ => 0) n y W
        simp only [siteResponse_trivialField, WilsonExpansion.centered_zero, sub_zero, add_zero, one_mul]
        simp [siteResponse, levelShare, constOneWeight, vertexMultiplicity, plaquetteEnergyOf]
      share_total := fun n _ _ W _ => by
        show ∑ y : TorusSite n,
            (siteResponse y W (constOneWeight n) - siteResponse y (trivialField n) (constOneWeight n)) =
          1 * actionAtLevel ℓ.coupling ℓ.side 0 Finset.univ W + ∑ y : TorusSite n, centered (fun _ _ _ => 0) n y W
        simp only [siteResponse_trivialField, WilsonExpansion.centered_zero, sub_zero,
          Finset.sum_const_zero, add_zero, one_mul, sum_siteResponse_eq_curvatureObservable]
        simp [actionAtLevel, curvatureObservable, constOneWeight, plaquetteEnergyOf, wilsonAction]
      site_family := coldDensityBounds_zero hfit hrpow (div_nonneg hrpow hK.η₃_pos.le)
      total_family := coldDensityBounds_zero hfit hinv (div_nonneg hinv hK.η₃_pos.le)
      remainder := {
        smooth := fun n _ _ y W _ h k c X => by
          erw [responseRemainder_eq ℓ.side y h]
          exact (ContDiff.sum fun i _ => contDiff_const.mul
            (((hE n k W (plaquetteAt y i).1 i.1 i.2.1 c X).1).of_le le_top)).contDiffAt
        decay := fun n _ _ y W _ h k c X _ hk hX => by
          erw [responseRemainder_eq ℓ.side y h]
          refine (abs_mixedDeriv_corners_le hM0 hE hfit y (remainderCoeff ℓ.side y h)
            (weightLipschitz_nonneg ℓ.side 0 h) (fun _ hi => abs_remainderCoeff_le ℓ.side y h hi) W c X hk hX le_rfl).trans ?_
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (weightLipschitz_nonneg _ _ h))
            (zero_le_one.trans (one_le_weight ℓ hfit _))
          split_ifs
          · exact hKc6.trans hKη
          · exact hKc6
        compare := fun n _ _ y W W' m hn _ _ hA h k b X hk hb hX => by
          erw [centeredRemainder_eq ℓ.side y h, responseRemainder_eq ℓ.side y h]
          have hlip := weightLipschitz_nonneg ℓ.side 0 h
          refine (abs_mixedDeriv_corners_sub_le hM0 hE hfit y y (remainderCoeff ℓ.side y h)
            hlip (fun _ hi => abs_remainderCoeff_le ℓ.side y h hi) W W' (m := m)
            (fun l => bondFrom y (b l)) (fun l => bondFrom y (b l)) X (by omega) hX
            (fun _ σ => ClusterExpansionOfAStep.BlockDensities.fieldsAgreeNear_perturb b X σ W W' y y m hn hn hb hA)).trans ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKc hlip)
            (zero_le_one.trans (one_le_weight ℓ hfit _)) }
      forget := fun n n' _ _ _ _ W W' Y Y' ω ω' y y' m h h' _ _ hm hS hh =>
        abs_centered_siteResponse_sub_le ℓ.side (hm1 m hm) hS.2.2.1 hh _ (by
          rw [siteScore_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (weightNorm_nonneg _ _ _))
      forget_cold := fun n n' _ _ _ _ W W' Y ω ω' y y' m h h' _ _ hm hS hh =>
        abs_centered_siteResponse_sub_le ℓ.side (hm1 m hm) hS.2.2.1 hh _ (by
          rw [siteScore_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (weightNorm_nonneg _ _ _))
      forget_both_cold := fun n n' _ _ _ _ W W' y y' m h h' _ _ hm _ _ hA hh =>
        abs_centered_siteResponse_sub_le ℓ.side (hm1 m hm) hA hh _
          (mul_nonneg (Real.exp_pos _).le (weightNorm_nonneg _ _ _))
      size_cold := fun n _ _ y W _ h => hsz y W h
      size_hull := fun n _ _ y W Y ω _ h => by
        rw [siteScore_zero, add_zero]
        exact hsz y W h }
end Assembly
end YangMills.Construction.ResponseInTheExpansion
