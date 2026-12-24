import Mathlib
noncomputable section
open Set

namespace YangMills.Construction.PeriodicLattice
def meshSize (L : ℕ) (j : ℤ) : ℝ := (L : ℝ) ^ (-j)
def torusSide (L m : ℕ) : ℝ := 2 * (L : ℝ) ^ m
section
variable {L : ℕ}
theorem meshSize_pos (hL : 0 < L) (j : ℤ) : 0 < meshSize L j := zpow_pos (show (0 : ℝ) < L by exact_mod_cast hL) _
end
abbrev FourTorus (L m : ℕ) : Type := Fin 4 → AddCircle (torusSide L m)
def pointOnAxis (L m : ℕ) (μ : Fin 4) (t : ℝ) : FourTorus L m := Pi.single μ (t : AddCircle (torusSide L m))
def sublattice (L m : ℕ) (j : ℤ) : AddSubgroup (FourTorus L m) where
  carrier := {x | ∃ n : Fin 4 → ℤ, ∀ μ, x μ = (((n μ : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m))}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨n', hn'⟩
    exact ⟨n + n', fun μ => by simp only [Pi.add_apply, hn, hn', Int.cast_add, add_mul, AddCircle.coe_add]⟩
  zero_mem' := ⟨0, fun μ => by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨-n, fun μ => by simp only [Pi.neg_apply, hn, Int.cast_neg, neg_mul, AddCircle.coe_neg]⟩
abbrev Site (L m : ℕ) (j : ℤ) : Type := ↥(sublattice L m j)
theorem RefinedBlockCoordinatesProof.meshSize_eq_pow_mul {L : ℕ} (hL : 0 < L) (t : ℤ) (n : ℕ) : meshSize L t = (L : ℝ) ^ n * meshSize L (t + n) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold meshSize; rw [← zpow_natCast, ← zpow_add₀ hL']
  congr 1; ring
theorem sublattice_mono {L : ℕ} (hL : 0 < L) (m : ℕ) {j j' : ℤ} (hjj' : j ≤ j') :
    sublattice L m j ≤ sublattice L m j' := by
  rintro x ⟨n, hn⟩
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hjj'); obtain rfl : j' = j + d := by omega
  refine ⟨fun μ => n μ * (L : ℤ) ^ d, fun μ => ?_⟩
  rw [hn μ, RefinedBlockCoordinatesProof.meshSize_eq_pow_mul hL j d, ← mul_assoc]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
def unitStep (L m : ℕ) (j : ℤ) (μ : Fin 4) : Site L m j :=
  ⟨pointOnAxis L m μ (meshSize L j), ⟨Pi.single μ 1, fun ν => by
    by_cases hνμ : ν = μ
    · subst hνμ; simp [pointOnAxis]
    · simp [pointOnAxis, Pi.single_eq_of_ne hνμ]⟩⟩
@[ext]
structure Bond (L m : ℕ) (j : ℤ) where
  source : Site L m j
  target : Site L m j
  isNeighbour : ∃ μ : Fin 4, target - source = unitStep L m j μ ∨ target - source = -unitStep L m j μ
variable {L m : ℕ} {j : ℤ}
namespace Bond
def IsPositivelyOriented (b : Bond L m j) : Prop := ∃ μ : Fin 4, b.target - b.source = unitStep L m j μ
def opposite (b : Bond L m j) : Bond L m j where
  source := b.target
  target := b.source
  isNeighbour := by
    obtain ⟨μ, h | h⟩ := b.isNeighbour
    · exact ⟨μ, Or.inr (by rw [← h]; abel)⟩
    · exact ⟨μ, Or.inl (by rw [← neg_eq_iff_eq_neg.mpr h]; abel)⟩
def forwardFrom (x : Site L m j) (μ : Fin 4) : Bond L m j := ⟨x, x + unitStep L m j μ, μ, Or.inl (by abel)⟩
def backwardFrom (x : Site L m j) (μ : Fin 4) : Bond L m j := ⟨x, x - unitStep L m j μ, μ, Or.inr (by abel)⟩
def axis (b : Bond L m j) : Fin 4 := b.isNeighbour.choose
end Bond
theorem Bond.opposite_isPositivelyOriented {j : ℤ} {b : Bond L m j}
    (hb : ¬ b.IsPositivelyOriented) : b.opposite.IsPositivelyOriented := by
  obtain ⟨μ, hμ | hμ⟩ := b.isNeighbour
  · exact absurd ⟨μ, hμ⟩ hb
  · exact ⟨μ, (neg_sub b.target b.source).symm.trans (neg_eq_iff_eq_neg.mpr hμ)⟩
theorem Bond.opposite_positive_iff_of_exclusive (h : ∀ e : Bond L m j, e.IsPositivelyOriented →
    ¬ e.opposite.IsPositivelyOriented) (b : Bond L m j) : b.opposite.IsPositivelyOriented ↔
    ¬ b.IsPositivelyOriented := ⟨fun hrev hp => h b hp hrev, Bond.opposite_isPositivelyOriented⟩
@[ext]
structure Plaquette (L m : ℕ) (j : ℤ) where
  origin : Site L m j
  firstAxis : Fin 4
  secondAxis : Fin 4
  firstAxis_lt_secondAxis : firstAxis < secondAxis
namespace Plaquette
def barycenter (p : Plaquette L m j) : FourTorus L m :=
  p.origin + pointOnAxis L m p.firstAxis (meshSize L j / 2) + pointOnAxis L m p.secondAxis (meshSize L j / 2)
def boundaryBonds (p : Plaquette L m j) : List (Bond L m j) := [Bond.forwardFrom p.origin p.firstAxis,
    Bond.forwardFrom (p.origin + unitStep L m j p.firstAxis) p.secondAxis,
    (Bond.forwardFrom (p.origin + unitStep L m j p.secondAxis) p.firstAxis).opposite,
    (Bond.forwardFrom p.origin p.secondAxis).opposite]
end Plaquette

namespace ConjugationReality
instance finite_plaquette (L m : ℕ) (j : ℤ) [Finite (Site L m j)] : Finite (Plaquette L m j) :=
  Finite.of_injective (fun p : Plaquette L m j => (p.origin, p.firstAxis, p.secondAxis)) fun _ _ h =>
    Plaquette.ext (congrArg Prod.fst h) (congrArg (fun y => y.2.1) h) (congrArg (fun y => y.2.2) h)
end ConjugationReality

def IsBondPathFromTo : List (Bond L m j) → Site L m j → Site L m j → Prop
  | [], x, y => x = y
  | b :: Γ, x, y => b.source = x ∧ IsBondPathFromTo Γ b.target y
def forwardAxisPath (x : Site L m j) (μ : Fin 4) : ℕ → List (Bond L m j)
  | 0 => []
  | n + 1 => Bond.forwardFrom x μ :: forwardAxisPath (x + unitStep L m j μ) μ n
def backwardAxisPath (x : Site L m j) (μ : Fin 4) : ℕ → List (Bond L m j)
  | 0 => []
  | n + 1 => Bond.backwardFrom x μ :: backwardAxisPath (x - unitStep L m j μ) μ n
theorem walk_eq_range {V E : Type*} (walk : V → ℕ → List E) (edge : V → E) (next : V → V) (atStep : V → ℕ → V)
    (hnil : ∀ x, walk x 0 = []) (hcons : ∀ x n, walk x (n + 1) = edge x :: walk (next x) n)
    (hzero : ∀ x, atStep x 0 = x) (hsucc : ∀ x n, atStep x (n + 1) = atStep (next x) n)
    (x : V) (n : ℕ) : walk x n = (List.range n).map (fun i => edge (atStep x i)) := by
  induction n generalizing x with
  | zero => simpa using hnil x
  | succ n ih =>
    simp only [hcons, ih, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, hzero, hsucc]
theorem forwardAxisPath_eq_map_range (x : Site L m j) (μ : Fin 4) (n : ℕ) :
    forwardAxisPath x μ n = (List.range n).map fun i => Bond.forwardFrom (x + i • (unitStep L m j) μ) μ :=
  walk_eq_range (fun y => forwardAxisPath y μ) (fun y => Bond.forwardFrom y μ)
    (fun y => y + unitStep L m j μ) (fun y i => y + i • unitStep L m j μ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => by simp) (fun _ _ => by rw [succ_nsmul]; abel) x n
theorem backwardAxisPath_eq_map_range (x : Site L m j) (μ : Fin 4) (n : ℕ) :
    backwardAxisPath x μ n = (List.range n).map fun i => Bond.backwardFrom (x - i • (unitStep L m j) μ) μ :=
  walk_eq_range (fun y => backwardAxisPath y μ) (fun y => Bond.backwardFrom y μ)
    (fun y => y - unitStep L m j μ) (fun y i => y - i • unitStep L m j μ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => by simp) (fun _ _ => by rw [succ_nsmul]; abel) x n
def flowAlong (x : Site L m j) (μ : Fin 4) (n : ℤ) : List (Bond L m j) :=
  if 0 ≤ n then forwardAxisPath x μ n.toNat else backwardAxisPath x μ (-n).toNat
namespace AxialReversal
theorem torusSide_eq_mul_meshSize (hL : 0 < L) (j : ℤ) :
    torusSide L m = 2 * (L : ℝ) ^ ((m : ℤ) + j) * meshSize L j := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [torusSide, meshSize, zpow_neg, zpow_add₀ hL0, zpow_natCast]
  have : (L : ℝ) ^ j ≠ 0 := zpow_ne_zero _ hL0; field_simp
theorem real_eq_zero_of_smul_meshSize_coe_eq_zero (hL : 0 < L) {c : ℝ} (hc : |c| < 2 * (L : ℝ) ^ ((m : ℤ) + j))
    (h : ((c * meshSize L j : ℝ) : AddCircle (torusSide L m)) = 0) : c = 0 := by
  obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [torusSide_eq_mul_meshSize hL j, zsmul_eq_mul, ← mul_assoc] at ht
  have ha : meshSize L j ≠ 0 := zpow_ne_zero _ (by positivity : (L : ℝ) ≠ 0); have e := mul_right_cancel₀ ha ht
  by_cases hz : t = 0
  · simpa [hz] using e.symm
  have h1 : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← e, abs_mul] at hc
  exact (not_lt_of_ge ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) h1)) hc).elim
theorem int_eq_zero_of_smul_meshSize_coe_eq_zero (hL : 0 < L) {c : ℤ} (hc : |(c : ℝ)| < 2 * (L : ℝ) ^ ((m : ℤ) + j))
    (h : (((c : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)) = 0) : c = 0 := by
  exact_mod_cast real_eq_zero_of_smul_meshSize_coe_eq_zero hL hc h
theorem unitStep_coord_self (a : ℤ) (μ : Fin 4) : ((a • unitStep L m j μ : Site L m j) : FourTorus L m) μ =
      (((a : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)) := by
  suffices hcoord : ((a • unitStep L m j μ : Site L m j) : FourTorus L m) μ =
      a • ((meshSize L j : ℝ) : AddCircle (torusSide L m)) by rw [hcoord, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  · simp [unitStep, pointOnAxis]
theorem zsmul_unitStep_apply_of_ne (n : ℤ) {μ ν : Fin 4} (h : ν ≠ μ) :
    ((n • unitStep L m j μ : Site L m j) : FourTorus L m) ν = 0 := by
  simp [unitStep, pointOnAxis, Pi.single_eq_of_ne h]
end AxialReversal
theorem meshSize_coe_ne_zero_of_level (hL : 0 < L) (hj : -(m : ℤ) ≤ j) :
    (meshSize L j : AddCircle (torusSide L m)) ≠ 0 := fun h => by
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ (L : ℝ) ^ ((m : ℤ) + j) := one_le_zpow₀ hbase (by omega)
  have hz := AxialReversal.int_eq_zero_of_smul_meshSize_coe_eq_zero hL (c := 1)
    (by simpa only [Int.cast_one, abs_one] using (show 1 < 2 * (L : ℝ) ^ ((m : ℤ) + j) by linarith))
    (by simpa using h)
  norm_num at hz
theorem eq_axis_of_unitStep_eq_zsmul (hL : 0 < L) (hj : -(m : ℤ) ≤ j) {μ ν : Fin 4} {t : ℤ}
    (h : unitStep L m j μ = t • unitStep L m j ν) : μ = ν := by
  by_contra hne; have e := congrArg (fun s : Site L m j => (s : FourTorus L m) μ) h
  rw [AxialReversal.zsmul_unitStep_apply_of_ne t hne] at e
  exact meshSize_coe_ne_zero_of_level hL hj (by simpa [unitStep, pointOnAxis] using e)
theorem unitStep_injective_of_level (hL : 0 < L) (hj : -(m : ℤ) ≤ j) :
    Function.Injective (unitStep L m j) := fun _ _ h =>
  eq_axis_of_unitStep_eq_zsmul hL hj (t := 1) (by simpa using h)
theorem one_lt_halfPeriod (hL : 1 < L) (hj : -(m : ℤ) < j) : 1 < (L : ℝ) ^ ((m : ℤ) + j) := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  simpa using zpow_lt_zpow_right₀ hLr (by omega : (0 : ℤ) < (m : ℤ) + j)
theorem unitStep_ne_neg_unitStep (hL : 1 < L) (hj : -(m : ℤ) < j) (μ ν : Fin 4) :
    unitStep L m j μ ≠ -unitStep L m j ν := fun h => by
  have hbound := one_lt_halfPeriod hL hj
  have haxis := eq_axis_of_unitStep_eq_zsmul (by omega : 0 < L) hj.le
    (μ := μ) (ν := ν) (t := -1) (by simpa using h)
  subst ν
  have h2 : (2 : ℤ) • unitStep L m j μ = 0 := by simpa only [two_smul] using! eq_neg_iff_add_eq_zero.mp h
  have hz := AxialReversal.int_eq_zero_of_smul_meshSize_coe_eq_zero
    (m := m) (j := j) (c := 2) (by omega : 0 < L) (by push_cast; rw [abs_of_pos (by norm_num)]; linarith)
    (by rw [← AxialReversal.unitStep_coord_self _ μ, h2]; rfl)
  exact (by decide : (2 : ℤ) ≠ 0) hz
theorem Bond.opposite_not_isPositivelyOriented {L m : ℕ} {j : ℤ} (hL : 1 < L) (hj : -(m : ℤ) < j)
    {b : Bond L m j} (h : b.IsPositivelyOriented) : ¬ b.opposite.IsPositivelyOriented := by
  obtain ⟨μ, hμ⟩ := h
  rintro ⟨ν, hν⟩; apply unitStep_ne_neg_unitStep hL hj μ ν
  have hν' : b.source - b.target = unitStep L m j ν := hν; rw [← hμ, ← hν', neg_sub]
theorem Bond.xor_positive_opposite (hL : 1 < L) (hj : -(m : ℤ) < j) (b : Bond L m j) :
    Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented := by
  by_cases hp : b.IsPositivelyOriented
  · exact Or.inl ⟨hp, Bond.opposite_not_isPositivelyOriented hL hj hp⟩
  · exact Or.inr ⟨Bond.opposite_isPositivelyOriented hp, hp⟩
namespace AxialReversal
theorem opposite_forwardFrom (x : Site L m j) (μ : Fin 4) :
    (Bond.forwardFrom x μ).opposite = Bond.backwardFrom (x + unitStep L m j μ) μ := by
  apply Bond.ext
  · rfl
  · simp [Bond.opposite, Bond.forwardFrom, Bond.backwardFrom]
theorem opposite_backwardFrom (x : Site L m j) (μ : Fin 4) :
    (Bond.backwardFrom x μ).opposite = Bond.forwardFrom (x - unitStep L m j μ) μ := by
  apply Bond.ext
  · rfl
  · simp [Bond.opposite, Bond.forwardFrom, Bond.backwardFrom]
end AxialReversal
namespace BlockPaths
variable {j' : ℤ}
theorem joins_forwardFlow (x : Site L m j') (μ : Fin 4) (k : ℕ) :
    IsBondPathFromTo (forwardAxisPath x μ k) x (x + (k : ℤ) • unitStep L m j' μ) := by
  induction k generalizing x with
  | zero => simp [IsBondPathFromTo, forwardAxisPath]
  | succ k ih =>
    rw [forwardAxisPath]; refine ⟨rfl, ?_⟩
    have := ih (x + unitStep L m j' μ)
    have e : x + ((k + 1 : ℕ) : ℤ) • unitStep L m j' μ = x + unitStep L m j' μ + (k : ℤ) • unitStep L m j' μ := by
      push_cast; rw [add_smul, one_smul]; abel
    exact e.symm ▸ this
end BlockPaths
abbrev levelDepth (K k : ℕ) : ℤ := (K : ℤ) - (k : ℤ)
theorem levelDepth_antitone (K : ℕ) : Antitone (levelDepth K) := fun {i j} hij => by unfold levelDepth; omega

theorem levelDepth_succ_add_one (K k : ℕ) : levelDepth K (k + 1) + 1 = levelDepth K k := by unfold levelDepth; omega

theorem le_levelDepth_of_add_le {K k : ℕ} {z : ℤ} (h : z + k ≤ K) : z ≤ levelDepth K k := by
  unfold levelDepth; omega

abbrev SiteAtLevel (L m K k : ℕ) : Type := Site L m (levelDepth K k)
abbrev BondAtLevel (L m K k : ℕ) : Type := Bond L m (levelDepth K k)
abbrev PlaquetteAtLevel (L m K k : ℕ) : Type := Plaquette L m (levelDepth K k)
def sitesIn (X : Set (FourTorus L m)) : Set (Site L m j) := {x | (x : FourTorus L m) ∈ X}
end YangMills.Construction.PeriodicLattice

namespace YangMills.Construction.PeriodicLattice
def adicGridPoints (L : ℕ) : Set ℝ := ⋃ k : ℕ, {x | ∃ n : ℤ, x = (n : ℝ) * meshSize L (k : ℤ)}
theorem mem_adicGridPoints_iff (L : ℕ) (x : ℝ) :
    x ∈ adicGridPoints L ↔ ∃ k : ℕ, ∃ n : ℤ, x = (n : ℝ) * meshSize L (k : ℤ) := by simp [adicGridPoints]

def coordVec (μ : Fin 4) : Fin 4 → ℝ := Pi.single μ 1
end YangMills.Construction.PeriodicLattice
