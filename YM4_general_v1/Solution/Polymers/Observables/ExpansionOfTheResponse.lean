import Solution.Polymers.Contours.GroundsAndGas  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.WeightedResponses
def fineSide (L : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => fineSide L t (n * L)
theorem fineSide_eq (L t n : ℕ) : fineSide L t n = n * L ^ t := by induction t generalizing n <;> simp [fineSide, pow_succ', mul_assoc, *]
theorem le_fineSide_of_pos {L N n : ℕ} (hL : 0 < L) (hn : N ≤ n) (d : ℕ) : N ≤ fineSide L d n := (hn.trans (Nat.le_mul_of_pos_right n (pow_pos hL d))).trans_eq (fineSide_eq _ _ _).symm
instance instNeZeroFineSide (L t n : ℕ) [NeZero L] [NeZero n] : NeZero (fineSide L t n) := ⟨by
    rw [fineSide_eq]
    exact mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne L))⟩
abbrev PlaquetteWeight (m : ℕ) : Type := TorusFields.TorusPlaquette m → ℝ
abbrev OrientedPlaquette (m : ℕ) : Type := {p : TorusFields.TorusPlaquette m // p.2.1 < p.2.2}
def constOneWeight (m : ℕ) : PlaquetteWeight m := fun _ => 1
def translateWeight {m : ℕ} (u : TorusFields.TorusSite m) (h : PlaquetteWeight m) : PlaquetteWeight m := fun p => h (p.1 + u, p.2)
def doubledBarycentre {m : ℕ} (p : TorusFields.TorusPlaquette m) : TorusFields.TorusSite (2 * m) := fun i => ((2 * (p.1 i).val + (if i = p.2.1 then 1 else 0) + (if i = p.2.2 then 1 else 0) : ℕ) : ZMod (2 * m))
def barycentreDist (L t : ℕ) {m : ℕ} (p p' : TorusFields.TorusPlaquette m) : ℝ := (TorusFields.supDist (doubledBarycentre p) (doubledBarycentre p') : ℝ) / (2 * (L : ℝ) ^ t)
theorem barycentreDist_nonneg (L t : ℕ) {m : ℕ} (p p' : TorusFields.TorusPlaquette m) : 0 ≤ barycentreDist L t p p' := by unfold barycentreDist; positivity
def weightSup {m : ℕ} (h : PlaquetteWeight m) : ℝ := ⨆ p : OrientedPlaquette m, |h p.1|
def weightLipschitz (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : ℝ := ⨆ pp : OrientedPlaquette m × OrientedPlaquette m, |h pp.1.1 - h pp.2.1| / barycentreDist L t pp.1.1 pp.2.1
open TorusFields in
theorem weightLipschitz_le_succ {L : ℕ} (hL : 1 ≤ L) (t : ℕ) {m : ℕ} [NeZero m] (h : PlaquetteWeight m) : weightLipschitz L t h ≤ weightLipschitz L (t + 1) h := by refine Finite.ciSup_mono fun pp => ?_; rw [barycentreDist, barycentreDist, div_div_eq_mul_div, div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hL) (Nat.le_succ t)) (by norm_num)) (abs_nonneg _)) (Nat.cast_nonneg _)
def weightNorm (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : ℝ := max (weightSup h) (weightLipschitz L t h)
def fineBlock (L : ℕ) [NeZero L] : (t n : ℕ) → [NeZero n] → TorusFields.TorusSite n → Finset (TorusFields.TorusSite (fineSide L t n))
  | 0, _, _, y => {y}
  | t + 1, n, _, Y => (TorusLumps.sitesInBlocks L {Y}).biUnion fun y => fineBlock L t (n * L) y
def fineCentre (L t : ℕ) {n : ℕ} (y : TorusFields.TorusSite n) : TorusFields.TorusSite (fineSide L t n) := TorusFields.siteOfInt fun i => (L : ℤ) ^ t * ((y i).cast : ℤ)
def IsPlaquetteAt (L : ℕ) [NeZero L] (t : ℕ) {n : ℕ} [NeZero n] (y : TorusFields.TorusSite n) (p : TorusFields.TorusPlaquette (fineSide L t n)) : Prop := p.2.1 < p.2.2 ∧ ∃ c ∈ TorusFields.plaquetteVertices p.1 p.2.1 p.2.2, c ∈ fineBlock L t n y
open TorusFields TorusLumps in
theorem isPlaquetteAt_succ {L t n : ℕ} [NeZero L] [NeZero n] (Y : TorusSite n) (p : TorusPlaquette (fineSide L (t + 1) n)) : IsPlaquetteAt L (t + 1) Y p ↔ ∃ y : TorusSite (n * L), parentBlock L y = Y ∧ IsPlaquetteAt L t y p := by
  classical
  have key (c : TorusSite (fineSide L t (n * L))) : c ∈ fineBlock L (t + 1) n Y ↔ ∃ y : TorusSite (n * L), parentBlock L y = Y ∧ c ∈ fineBlock L t (n * L) y := by show c ∈ (sitesInBlocks L {Y}).biUnion (fun y => fineBlock L t (n * L) y) ↔ _; simp only [sitesInBlocks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold IsPlaquetteAt; refine ⟨fun ⟨h, c, hc, hcb⟩ => ?_, ?_⟩
  · exact match (key c).mp hcb with | ⟨y, hy, hcy⟩ => ⟨y, hy, h, c, hc, hcy⟩
  · exact fun ⟨y, hy, h, c, hc, hcy⟩ => ⟨h, c, hc, (key c).mpr ⟨y, hy, hcy⟩⟩
open TorusFields TorusLumps in
theorem isPlaquetteAt_succ_of_mem_sitesInBlocks {L t n : ℕ} [NeZero L] [NeZero n] {Y : TorusSite n} {z : TorusSite (n * L)} {p : TorusPlaquette (fineSide L (t + 1) n)} (hz : z ∈ sitesInBlocks L {Y}) (hp : IsPlaquetteAt L t z p) : IsPlaquetteAt L (t + 1) Y p := (isPlaquetteAt_succ Y p).mpr ⟨z, by simpa [sitesInBlocks] using hz, hp⟩
def vertexMultiplicity {n : ℕ} (y : TorusFields.TorusSite n) (p : TorusFields.TorusPlaquette n) : ℝ := (((TorusFields.plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ)
open TorusFields in
theorem sum_vertexMultiplicity_sites {n : ℕ} [NeZero n] (p : TorusPlaquette n) : ∑ y : TorusSite n, vertexMultiplicity y p = 4 := by classical simp only [vertexMultiplicity, plaquetteVertices, List.count_cons, List.count_nil, beq_iff_eq]; push_cast; simp only [zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; norm_num
def blockMean (L : ℕ) [NeZero L] : (t n : ℕ) → [NeZero n] → TorusFields.TorusSite n → PlaquetteWeight (fineSide L t n) → ℝ
  | 0, _, _, y, h => (1 / 24) * ∑ p ∈ TorusFields.plaquettesIn Finset.univ, vertexMultiplicity y p * h p
  | t + 1, n, _, Y, h => ((L : ℝ) ^ 4)⁻¹ * ∑ y ∈ TorusLumps.sitesInBlocks L {Y}, blockMean L t (n * L) y h
section BlockMeanLaws  open TorusFields TorusLumps
theorem isPlaquetteAt_of_ne_zero_vertexMultiplicity {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] (y : TorusSite n) (p : TorusPlaquette n) (hp : p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n))) (hc : vertexMultiplicity y p ≠ 0) : IsPlaquetteAt L 0 y p := by have hy : y ∈ plaquetteVertices p.1 p.2.1 p.2.2 := List.count_pos_iff.mp (Nat.pos_of_ne_zero fun h => hc (Nat.cast_eq_zero.mpr h)); exact ⟨(Finset.mem_filter.1 hp).2.1, y, hy, Finset.mem_singleton_self y⟩
theorem blockMean_congr_on_support (L : ℕ) [NeZero L] : ∀ (t n : ℕ) [NeZero n] (y : TorusSite n) (h h' : PlaquetteWeight (fineSide L t n)), (∀ p, IsPlaquetteAt L t y p → h p = h' p) → blockMean L t n y h = blockMean L t n y h' := by
  intro t; induction t <;> intro n hn y h h' hh <;> simp only [blockMean] <;> congr 1 <;> refine Finset.sum_congr rfl fun p hp => ?_
  · by_cases hc : vertexMultiplicity y p = 0 <;> [simp [hc]; rw [hh p (isPlaquetteAt_of_ne_zero_vertexMultiplicity y p hp hc)]]
  · rename_i t ih; exact ih (n * L) p h h' fun q hq => hh q (isPlaquetteAt_succ_of_mem_sitesInBlocks hp hq)
theorem blockMean_zero_weight (L : ℕ) [NeZero L] : ∀ (t n : ℕ) [NeZero n] (y : TorusSite n), blockMean L t n y 0 = 0 := by
  intro t; induction t <;> intro n hn y <;> rw [blockMean]; · { exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => mul_zero _) }; · { rename_i t ih; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ih (n * L) z) }
theorem blockMean_eq_zero_of_zero_on_support (L : ℕ) [NeZero L] (t n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (hh : ∀ p, IsPlaquetteAt L t y p → h p = 0) : blockMean L t n y h = 0 := (blockMean_congr_on_support L t n y h 0 hh).trans (blockMean_zero_weight L t n y)
theorem exists_plaquette_of_blockMean_ne_zero {L : ℕ} [NeZero L] (t n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (hne : blockMean L t n y h ≠ 0) : ∃ p, IsPlaquetteAt L t y p ∧ h p ≠ 0 := by by_contra! hzero; exact hne (blockMean_eq_zero_of_zero_on_support L t n y h hzero)
end BlockMeanLaws
def WeightsAgreeAt (L : ℕ) [NeZero L] (t : ℕ) {n n' : ℕ} [NeZero n] (y : TorusFields.TorusSite n) (y' : TorusFields.TorusSite n') (h : PlaquetteWeight (fineSide L t n)) (h' : PlaquetteWeight (fineSide L t n')) : Prop := ∀ (z : Fin 4 → ℤ) (μ ν : Fin 4), (∀ i, |z i| ≤ (L : ℤ) ^ t) → IsPlaquetteAt L t y (fineCentre L t y + TorusFields.siteOfInt z, μ, ν) → h (fineCentre L t y + TorusFields.siteOfInt z, μ, ν) = h' (fineCentre L t y' + TorusFields.siteOfInt z, μ, ν)
def plaquetteEnergyOf {n : ℕ} (W : TorusFields.TorusField n) (p : TorusFields.TorusPlaquette n) : ℝ := TorusFields.plaquetteEnergy W p.1 p.2.1 p.2.2
def siteResponse {n : ℕ} [NeZero n] (y : TorusFields.TorusSite n) (W : TorusFields.TorusField n) (h : PlaquetteWeight n) : ℝ := ∑ p ∈ TorusFields.plaquettesIn Finset.univ, vertexMultiplicity y p / 4 * (h p * plaquetteEnergyOf W p)
namespace PlaquetteVertices  open TorusFields
abbrev VertexSlot : Type := Fin 4 × Fin 4 × Bool × Bool
def vertexSlots : Finset VertexSlot := Finset.univ.filter fun i => i.1 < i.2.1
theorem card_vertexSlots : vertexSlots.card = 24 := by decide
def slotOffset (i : VertexSlot) : Fin 4 → ℤ := fun j => -(if i.2.2.1 = true ∧ j = i.1 then 1 else 0) - (if i.2.2.2 = true ∧ j = i.2.1 then 1 else 0)
variable {n : ℕ}
private theorem siteOfInt_slotOffset (μ ν : Fin 4) (a b : Bool) : (siteOfInt (slotOffset (μ, ν, a, b)) : TorusSite n) = -(if a = true then TorusFields.unitStep n μ else 0) -
        (if b = true then TorusFields.unitStep n ν else 0) := funext fun j => by
  cases a <;> cases b <;> by_cases h1 : j = μ <;> by_cases h2 : j = ν <;>
    simp [siteOfInt, slotOffset, TorusFields.unitStep, Pi.single_apply, h1, h2]
def plaquetteAtVertex (y : TorusSite n) (i : VertexSlot) : TorusPlaquette n := (y + siteOfInt (slotOffset i), i.1, i.2.1)
private theorem vertexMultiplicity_eq_sum (y x : TorusSite n) (μ ν : Fin 4) : vertexMultiplicity y (x, μ, ν) = ∑ ab : Bool × Bool, if x = y + siteOfInt (slotOffset (μ, ν, ab.1, ab.2)) then (1 : ℝ) else 0 := by have slot (a b : Bool) : x = y + siteOfInt (slotOffset (μ, ν, a, b)) ↔ x + (if a = true then TorusFields.unitStep n μ else 0) + (if b = true then TorusFields.unitStep n ν else 0) = y := (by rw [siteOfInt_slotOffset]; exact ⟨fun h => by rw [h]; abel, fun h => by rw [← h]; abel⟩); simp only [Fintype.sum_prod_type, Fintype.sum_bool, slot, Bool.false_eq_true, ↓reduceIte, add_zero, vertexMultiplicity, plaquetteVertices, List.count_cons, List.count_nil]; simp only [beq_iff_eq]; push_cast; ring
theorem sum_vertexMultiplicity_mul [NeZero n] (y : TorusSite n) (F : TorusPlaquette n → ℝ) : ∑ p ∈ plaquettesIn Finset.univ, vertexMultiplicity y p * F p = ∑ i ∈ vertexSlots, F (plaquetteAtVertex y i) := by
  classical
  rw [(show plaquettesIn (Finset.univ : Finset (TorusSite n)) = Finset.univ.filter fun p : TorusPlaquette n => p.2.1 < p.2.2 by ext p; simp [plaquettesIn]), Finset.sum_filter, vertexSlots, Finset.sum_filter]; simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
  if hμν : μ < ν then ?pos else simp [hμν]
  · simp only [hμν, if_true, vertexMultiplicity_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, plaquetteAtVertex]
theorem mem_plaquetteVertices_plaquetteAtVertex (y : TorusSite n) (i : VertexSlot) : y ∈ plaquetteVertices (plaquetteAtVertex y i).1 (plaquetteAtVertex y i).2.1 (plaquetteAtVertex y i).2.2 := by
  rcases i with ⟨μ, ν, a, b⟩; show y ∈ plaquetteVertices (y + siteOfInt (slotOffset (μ, ν, a, b))) μ ν
  rw [siteOfInt_slotOffset]; unfold plaquetteVertices
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
  · { left; abel }; · { right; right; left; abel }; · { right; left; abel }; · { right; right; right; left; abel }
theorem abs_slotOffset_le_one {i : VertexSlot} (hi : i ∈ vertexSlots) (j : Fin 4) : |slotOffset i j| ≤ 1 := by have hne : i.1 < i.2.1 := (Finset.mem_filter.mp hi).2; simp only [slotOffset, abs_le]; split_ifs <;> omega
end PlaquetteVertices  namespace DoubledSites  open TorusFields
def doubleSite {m : ℕ} (c : TorusSite m) : TorusSite (2 * m) := fun i => ((2 * (c i).val : ℕ) : ZMod (2 * m))
variable {n : ℕ}
theorem two_mul_val_add_cast [NeZero n] (u : ZMod n) (e : ℤ) : ((2 * (u + (e : ZMod n)).val : ℕ) : ZMod (2 * n)) = ((2 * u.val : ℕ) : ZMod (2 * n)) + ((2 * e : ℤ) : ZMod (2 * n)) := by
  have h1 : (((u + (e : ZMod n)).val : ℤ) : ZMod n) = (((u.val : ℤ) + e : ℤ) : ZMod n) := (by simp); obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1; have h2 : ((2 * (u + (e : ZMod n)).val : ℕ) : ℤ) = ((2 * u.val : ℕ) : ℤ) + 2 * e - ((2 * n : ℕ) : ℤ) * k := by push_cast; linarith
  rw [(show ((2 * (u + (e : ZMod n)).val : ℕ) : ZMod (2 * n)) = (((2 * (u + (e : ZMod n)).val : ℕ) : ℤ) : ZMod (2 * n)) by simp), h2]; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
theorem doubleSite_add_siteOfInt {m : ℕ} [NeZero m] (c : TorusSite m) (e : Fin 4 → ℤ) : doubleSite (c + siteOfInt e) = doubleSite c + siteOfInt (fun i => 2 * e i) := funext fun i => by exact two_mul_val_add_cast (c i) (e i)
theorem supDist_doubleSite_le {m : ℕ} [NeZero m] (c c' : TorusSite m) : _root_.YangMills.Construction.TorusFields.supDist (doubleSite c) (doubleSite c') ≤ 2 * _root_.YangMills.Construction.TorusFields.supDist c c' := by
  obtain ⟨e, he, hb⟩ := exists_offset_of_supDist c c'
  have h := _root_.YangMills.Construction.TorusFields.supDist_add_siteOfInt_le (doubleSite c) (fun i => 2 * e i) (2 * _root_.YangMills.Construction.TorusFields.supDist c c') fun i => by have := hb i; show (2 * e i).natAbs ≤ 2 * _root_.YangMills.Construction.TorusFields.supDist c c'; omega
  rwa [← doubleSite_add_siteOfInt, ← he] at h
private def axisVector (j : Fin 4) : Fin 4 → ℤ := fun i => if i = j then 1 else 0
def cornerOffset (a b : ℤ) (μ ν : Fin 4) : Fin 4 → ℤ := fun i => (if i = μ then a else 0) + (if i = ν then b else 0)
private theorem siteOfInt_cornerOffset {m : ℕ} (a b : ℤ) (μ ν : Fin 4) : (siteOfInt (cornerOffset a b μ ν) : TorusSite m) = a • unitStep m μ + b • unitStep m ν := funext fun i => by
    have he (j : Fin 4) : unitStep m j i = if i = j then 1 else 0 := by by_cases h : i = j <;> simp [unitStep, h]
    change ((cornerOffset a b μ ν i : ℤ) : ZMod m) = a • (unitStep m μ i) + b • (unitStep m ν i); rw [he μ, he ν]; unfold cornerOffset
    split_ifs <;> simp [zsmul_eq_mul]
theorem mem_plaquetteVertices_iff {m : ℕ} (x c : TorusSite m) (μ ν : Fin 4) : c ∈ plaquetteVertices x μ ν ↔ ∃ a b : ℤ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = x + siteOfInt (cornerOffset a b μ ν) := by have binary (P : ℤ → Prop) : (∃ i, (i = 0 ∨ i = 1) ∧ P i) ↔ P 0 ∨ P 1 := (by simp only [or_and_right, exists_or, exists_eq_left]); simp only [exists_and_left, binary, siteOfInt_cornerOffset, zero_smul, one_smul, zero_add, add_zero, ← add_assoc, plaquetteVertices, List.mem_cons, List.not_mem_nil, or_false, or_assoc]; exact or_congr Iff.rfl or_left_comm
def doubledOffset (z : Fin 4 → ℤ) (μ ν : Fin 4) : Fin 4 → ℤ := fun i => 2 * z i + (if i = μ then 1 else 0) + (if i = ν then 1 else 0)
private theorem doubledBarycentre_eq {m : ℕ} (p : TorusPlaquette m) : doubledBarycentre p = doubleSite p.1 + siteOfInt (fun i => axisVector p.2.1 i + axisVector p.2.2 i) := funext fun i => by simp only [doubledBarycentre, doubleSite, siteOfInt, axisVector, Pi.add_apply]; split_ifs <;> push_cast <;> ring
theorem doubledBarycentre_add_siteOfInt {m : ℕ} [NeZero m] (c : TorusSite m) (a : Fin 4 → ℤ) (μ ν : Fin 4) : doubledBarycentre ((c + siteOfInt a : TorusSite m), μ, ν) = doubleSite c + siteOfInt (doubledOffset a μ ν) := by rw [doubledBarycentre_eq, doubleSite_add_siteOfInt, add_assoc]; congr 1; funext i; simp only [siteOfInt, Pi.add_apply, axisVector, doubledOffset, Int.cast_add]; ring
theorem supDist_doubleSite_doubledBarycentre_le {m : ℕ} [NeZero m] (p : TorusPlaquette m) (hp : p.2.1 < p.2.2) {c : TorusSite m} (hc : c ∈ plaquetteVertices p.1 p.2.1 p.2.2) : _root_.YangMills.Construction.TorusFields.supDist (doubleSite c) (doubledBarycentre p) ≤ 1 := by obtain ⟨a, b, ha, hb, h⟩ := (mem_plaquetteVertices_iff p.1 c p.2.1 p.2.2).mp hc; have he : c + siteOfInt (-cornerOffset a b p.2.1 p.2.2) = p.1 := (by rw [h, add_assoc, ← TorusFields.siteOfInt_add, add_neg_cancel]; exact add_eq_left.mpr (funext fun i => by simp [siteOfInt])); have key := he ▸ doubledBarycentre_add_siteOfInt c (-cornerOffset a b p.2.1 p.2.2) p.2.1 p.2.2; change TorusFields.supDist (doubleSite c) (doubledBarycentre (p.1, p.2.1, p.2.2)) ≤ 1; rw [key]; refine TorusFields.supDist_add_siteOfInt_le _ _ _ fun i => ?_; simp only [doubledOffset, Pi.neg_apply, cornerOffset]; have hne := hp.ne; split_ifs <;> omega
variable {m : ℕ}
private def directionIndicator (a b i : Fin 4) : ℕ := (if i = a then 1 else 0) + (if i = b then 1 else 0)
private theorem directionIndicator_le : ∀ a b : Fin 4, a < b → ∀ i, directionIndicator a b i ≤ 1 := by decide +kernel
private theorem directionIndicator_inj : ∀ a b a' b' : Fin 4, a < b → a' < b' → (∀ i, directionIndicator a b i = directionIndicator a' b' i) → a = a' ∧ b = b' := by decide +kernel
private theorem doubledBarycentre_val [NeZero m] (p : TorusFields.TorusPlaquette m) (hp : p.2.1 < p.2.2) (i : Fin 4) : (WeightedResponses.doubledBarycentre p i).val = 2 * (p.1 i).val + directionIndicator p.2.1 p.2.2 i := by obtain ⟨hv, ha⟩ := ZMod.val_lt (p.1 i), directionIndicator_le _ _ hp i; have e : WeightedResponses.doubledBarycentre p i = ((2 * (p.1 i).val + directionIndicator p.2.1 p.2.2 i : ℕ) : ZMod (2 * m)) := (by simp only [WeightedResponses.doubledBarycentre, directionIndicator, add_assoc]); rw [e, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
theorem doubledBarycentre_injective [NeZero m] {p q : TorusFields.TorusPlaquette m} (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (h : WeightedResponses.doubledBarycentre p = WeightedResponses.doubledBarycentre q) : p = q := by have parts (i) : (p.1 i).val = (q.1 i).val ∧ directionIndicator p.2.1 p.2.2 i = directionIndicator q.2.1 q.2.2 i := (by obtain ⟨hv, h1⟩ := (doubledBarycentre_val p hp i).symm.trans ((congrArg ZMod.val (congrFun h i)).trans (doubledBarycentre_val q hq i)), directionIndicator_le _ _ hp i; have h2 := directionIndicator_le _ _ hq i; omega); obtain ⟨h1, h2⟩ := directionIndicator_inj _ _ _ _ hp hq fun i => (parts i).2; exact Prod.ext (funext fun i => ZMod.val_injective m (parts i).1 : p.1 = q.1) (Prod.ext h1 h2)
theorem weightLipschitz_nonneg (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : 0 ≤ weightLipschitz L t h := Real.iSup_nonneg fun _ => div_nonneg (abs_nonneg _) (barycentreDist_nonneg L t _ _)
theorem abs_sub_le_weightLipschitz_mul {m : ℕ} [NeZero m] (L t : ℕ) (hL : 0 < (L : ℝ) ^ t) (h : PlaquetteWeight m) (p p' : TorusPlaquette m) (hp : p.2.1 < p.2.2) (hp' : p'.2.1 < p'.2.2)    : |h p - h p'| ≤ weightLipschitz L t h * barycentreDist L t p p' := by
  open Classical in refine if heq : p = p' then (by rw [heq, sub_self, abs_zero]; exact mul_nonneg (weightLipschitz_nonneg L t h) (barycentreDist_nonneg L t _ _)) else ?_
  haveI : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
  have hT : supDist (doubledBarycentre p) (doubledBarycentre p') ≠ 0 := fun h0 => heq (doubledBarycentre_injective hp hp' (funext fun i => by
    have h2 := ((supDist_le_iff (doubledBarycentre p) (doubledBarycentre p') 0).1 h0.le) i
    exact sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp (by omega))))
  apply (div_le_iff₀ (show 0 < barycentreDist L t p p' by exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hT) (mul_pos (by norm_num) hL))).mp; unfold weightLipschitz; exact Finite.le_ciSup_of_le (⟨p, hp⟩, ⟨p', hp'⟩) le_rfl
end DoubledSites  open TorusFields
def BlockMeanIsLinearAndLocal : Prop := ∀ (L : ℕ) [NeZero L], Odd L → ∀ (t n : ℕ) [NeZero n] (y : TorusSite n), blockMean L t n y (constOneWeight _) = 1 ∧ (∀ (r r' : ℝ) (h h' : PlaquetteWeight (fineSide L t n)), blockMean L t n y (fun p => r * h p + r' * h' p) = r * blockMean L t n y h + r' * blockMean L t n y h') ∧ ∀ h h' : PlaquetteWeight (fineSide L t n), (∀ p, IsPlaquetteAt L t y p → h p = h' p) → blockMean L t n y h = blockMean L t n y h'
open TorusFields TorusLumps
def WeightsCloseToBlockMeans : Prop := ∀ (L : ℕ) [NeZero L], Odd L → ∀ (t n : ℕ) [NeZero n] (y : TorusSite n), (∀ h : PlaquetteWeight (fineSide L t n), |blockMean L t n y h| ≤ weightSup h) ∧ (∀ (h : PlaquetteWeight (fineSide L t n)) (p : TorusPlaquette (fineSide L t n)), IsPlaquetteAt L t y p → |h p - blockMean L t n y h| ≤ 3 * weightLipschitz L t h) ∧ ∀ (h : PlaquetteWeight (fineSide L (t + 1) n)) (z : TorusSite (n * L)), z ∈ sitesInBlocks L {y} → |blockMean L t (n * L) z h - blockMean L (t + 1) n y h| ≤ 3 * weightLipschitz L (t + 1) h
end YangMills.Construction.WeightedResponses  section  open MeasureTheory  namespace YangMills.Construction.WeightedResponses  open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps  variable {n : ℕ}
def siteScore {Ω : Type} (s : Ω → ℝ) (Y : Finset (TorusSite n)) (ω : Y → Ω) (y : TorusSite n) : ℝ := open Classical in if hy : y ∈ Y then s (ω ⟨y, hy⟩) else 0
theorem siteScore_nonneg_of_nonneg {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) (Y : Finset (TorusSite n)) (ω : Y → Ω) (y : TorusSite n) : 0 ≤ siteScore s Y ω y := by unfold siteScore; split_ifs; · { exact hs _ }; · { exact le_rfl }
structure ResponseParameters where
  η₃ : ℝ
  N₀ : ℝ
  nr : ℕ
  Kc : ℝ
  C₀ : ℝ
  s₁ : ℝ
  Ka : ℝ
  Kb : ℝ
  Cstar : ℝ
structure ResponseParameters.Admissible (K : ResponseParameters) (ℓ : StepParameters) : Prop where
  η₃_pos : 0 < K.η₃
  η₃_le : K.η₃ ≤ 1
  E₃_eq : ℓ.E₃ = ℓ.E / K.η₃
  N₀_nonneg : 0 ≤ K.N₀
  Kc_ge : 1 ≤ K.Kc
  C₀_eq : K.C₀ = 12 + 40 * ℓ.coupling + 8 * K.N₀ + 2 * K.Kc
  s₁_eq : K.s₁ = 2 * (ℓ.side : ℝ) ^ 4 * (K.C₀ + 2) + 40 * ℓ.coupling
  Ka_nonneg : 0 ≤ K.Ka
  Kb_nonneg : 0 ≤ K.Kb
  Cstar_nonneg : 0 ≤ K.Cstar
abbrev ColdResponse (L t : ℕ) : Type := (n : ℕ) → [NeZero n] → TorusSite n → TorusField n → PlaquetteWeight (fineSide L t n) → ℝ
def responseRemainder {L t : ℕ} [NeZero L] (P : ColdResponse L t) (n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide L t n)) (W : TorusField n) : ℝ := P n y W h - blockMean L t n y h * P n y W (constOneWeight _)
