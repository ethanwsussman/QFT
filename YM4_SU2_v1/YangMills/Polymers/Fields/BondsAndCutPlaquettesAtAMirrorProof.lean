import YangMills.Gibbs.Fields.BoxRepresentsTheTorusAndItsThinBoundaryLayerProof
import YangMills.Polymers.Fields.FivePointInequality
import YangMills.Gibbs.Reflection.PeriodicGibbsStatesAreInvariantUnderLinkMirrors
open Set
open scoped Matrix
namespace YangMills.Construction.NormalFamilies.LevelCuts
open Matrices InfiniteLattice
open PeriodicLattice (coordVec)
theorem coe_axisStep (ρ : Fin 4) : ((axisStep 1 ρ : LatticePoint 1) : AmbientSpace) = coordVec ρ := rfl
theorem coordVec_self (μ : Fin 4) : coordVec μ μ = 1 := by apply LatticeConventions.DiagonalPictureExpansion.basisVector_apply_self
theorem coordVec_of_ne {μ ρ : Fin 4} (h : ρ ≠ μ) : coordVec μ ρ = 0 := by simp [coordVec, Pi.single_eq_of_ne h]
theorem linearHeight_add_axisStep (v : AmbientSpace) (x : LatticePoint 1) (ρ : Fin 4) :
    linearHeight v (x + axisStep 1 ρ : LatticePoint 1) = linearHeight v (x : LatticePoint 1) + v ρ := by
  simp [linearHeight, AddSubgroup.coe_add, dotProduct_add, coe_axisStep, coordVec]
def Straddles (t c a b : ℝ) : Prop := ¬ (c ≤ t ∧ c ≤ t + a ∧ c ≤ t + a + b ∧ c ≤ t + b) ∧
  ¬ (t ≤ c ∧ t + a ≤ c ∧ t + a + b ≤ c ∧ t + b ≤ c)

theorem heights_of_isCutBy (hF : PlaquetteProperties 1) (p : ElementaryPlaquette 1) (v : AmbientSpace) (c : ℝ) :
    IsCutBy p v c → Straddles (linearHeight v p.corner) c (v p.lowAxis) (v p.highAxis) := by
  rintro ⟨hpos, hneg⟩
  have subset (ε : ℤˣ) (h : ∀ x ∈ p.cornerSet, (x : AmbientSpace) ∈ closedHalfSpace v c ε) :
      p.linkSet ⊆ halfSpaceLinks 1 v c ε := fun b hb => by
    obtain ⟨hp, hi, ht⟩ := (hF.2.2.1 p b).mp hb
    exact ⟨hp, fun _ he => (Set.mem_singleton_iff.mp he).symm ▸ And.intro (h _ hi) (h _ ht)⟩
  simpa only [Straddles, ElementaryPlaquette.cornerSet, Set.forall_mem_insert, mem_singleton_iff,
    forall_eq, closedHalfSpace_one, closedHalfSpace_neg_one, mem_setOf_eq,
    show ∀ x, v ⬝ᵥ x = linearHeight v x from fun _ => rfl, linearHeight_add_axisStep] using
    And.intro (mt (subset 1) hpos) (mt (subset (-1)) hneg)

theorem intCast_trichotomy (i k : ℤ) : (i : ℝ) + 1 ≤ k ∨ (i : ℝ) = k ∨ (k : ℝ) + 1 ≤ i := by
  exact_mod_cast (show i + 1 ≤ k ∨ i = k ∨ k + 1 ≤ i from by omega)
theorem diagonal_straddle {t c a b : ℝ} (ht : ∃ i : ℤ, t = i) (hc : ∃ k : ℤ, c = k)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) (hs : Straddles t c a b) :
    a ≠ 0 ∧ b ≠ 0 ∧ (a = 1 → b = -1 → t = c) ∧ (a = 1 → b = 1 → t = c - 1) := by
  obtain ⟨i, rfl⟩ := ht; obtain ⟨k, rfl⟩ := hc
  have := intCast_trichotomy i k
  have hi := intCast_trichotomy (i + 1) k; push_cast at hi
  unfold Straddles at hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem height_of_straddle_axis {t c a₁ a₂ : ℝ} (ht : ∃ i : ℤ, t = i) (hc : ∃ k : ℤ, c = (k : ℝ) / 2)
    (ha : (a₁ = 1 ∧ a₂ = 0) ∨ (a₁ = 0 ∧ a₂ = 1)) : Straddles t c a₁ a₂ → t = c - 1 / 2 := by
  unfold Straddles
  obtain ⟨i, rfl⟩ := ht; obtain ⟨k, rfl⟩ := hc
  have : (k : ℝ) ≤ 2 * i ∨ (k : ℝ) = 2 * i + 1 ∨ 2 * (i : ℝ) + 2 ≤ k := by
    exact_mod_cast (show k ≤ 2 * i ∨ k = 2 * i + 1 ∨ 2 * i + 2 ≤ k by omega)
  grind
theorem reflectAcross_of_linearHeight_eq {v : AmbientSpace} {c : ℝ} {x : AmbientSpace}
    (h : linearHeight v x = c) : reflectAcross v c x = x := by
  simp [reflectAcross, (sub_eq_zero.mpr h : v ⬝ᵥ x - c = 0)]
theorem reflectAcross_of_half_below {v : AmbientSpace} {c : ℝ} {μ : Fin 4} (hμ : v = coordVec μ)
    {x : AmbientSpace} (h : linearHeight v x = c - 1 / 2) : reflectAcross v c x = x + coordVec μ := by
  change v ⬝ᵥ x = c - 1 / 2 at h
  rw [reflectAcross, h, dualVector, hμ, TransferOperators.normSq_coordVec,
    show 2 * (c - 1 / 2 - c) = -1 by ring, inv_one, one_smul, neg_smul, one_smul, sub_neg_eq_add]
theorem reflectAcross_of_one_above {v : AmbientSpace} {c : ℝ} (hq : normSq v = 2) {x : AmbientSpace}
    (h : linearHeight v x = c + 1) : reflectAcross v c x = x - v := by
  change v ⬝ᵥ x = c + 1 at h
  rw [reflectAcross, h, dualVector, hq, smul_smul, add_sub_cancel_left]; norm_num
-- Only the two links above the diagonal cut enter the reflection kernel.
private theorem diagonal_cut (hF : PlaquetteProperties 1) (P : NormalLevelPair 1)
    (p : ElementaryPlaquette 1) (hq : normSq P.normal = 2) (e f : Link 1) (z : LatticePoint 1)
    (hef : e.terminal = f.initial) (h₁ : linearHeight P.normal e.initial = P.level)
    (h₂ : linearHeight P.normal f.terminal = P.level) (hr : linearHeight P.normal e.terminal = P.level + 1)
    (hz : (e.terminal : AmbientSpace) - P.normal = (z : AmbientSpace))
    (hc : ({e.initial, e.terminal, f.terminal, z} : Set (LatticePoint 1)) = p.cornerSet) :
    DiagonalCutProperties P p := by
  have ht : P.level ≤ linearHeight P.normal e.terminal := by linarith
  refine ⟨e, f, ⟨h₁.ge, ht⟩, ⟨hef ▸ ht, h₂.ge⟩, fun U => ?_⟩
  let e' := P.reflectSymmetry.linkMap e; let f' := P.reflectSymmetry.linkMap f
  have hl : e'.initial = e.initial := Subtype.ext (reflectAcross_of_linearHeight_eq h₁)
  have hr' : f'.terminal = f.terminal := Subtype.ext (reflectAcross_of_linearHeight_eq h₂)
  have hb : e'.terminal = z := Subtype.ext ((reflectAcross_of_one_above hq hr).trans hz)
  have h := hF.2.1 p U e f f'.opposite e'.opposite (by
    change ({e.initial, f.initial, f'.terminal, e'.terminal} : Set (LatticePoint 1)) = _
    rwa [← hef, hr', hb]) hef hr'.symm (congrArg P.reflectSymmetry.pointMap hef.symm) hl
  rw [U.2, U.2] at h; rw [mul_inv_rev, ← mul_assoc]
  unfold e' f' at h; linarith

private theorem diagonal_of_cut (hF : PlaquetteProperties 1) (P : NormalLevelPair 1) (p : ElementaryPlaquette 1)
    (hcut : IsCutBy p P.normal P.level) (hh : ∃ i : ℤ, linearHeight P.normal p.corner = i) {μ ν : Fin 4} (hlt : μ < ν)
    (hn : P.normal = coordVec μ - coordVec ν ∨ P.normal = coordVec μ + coordVec ν) : DiagonalCutProperties P p := by
  have hq : normSq P.normal = 2 := by
    rcases hn with h | h <;> rw [h]
    · simpa [sub_eq_add_neg] using normSq_coordVec_add_smul hlt.ne (-1) (by norm_num)
    · simpa using normSq_coordVec_add_smul hlt.ne 1 (by norm_num)
  have hc := ((isAllowedLevel_one_iff _ _).mp P.allowed).2 hq
  have hz (ρ) (h₁ : ρ ≠ μ) (h₂ : ρ ≠ ν) : P.normal ρ = 0 := by
    rcases hn with h | h <;> simp [h, coordVec_of_ne h₁, coordVec_of_ne h₂]
  have hv := Properties.apply_cases P.normal_mem
  obtain ⟨hl, hr, hsub, hadd⟩ := diagonal_straddle hh hc (hv p.lowAxis) (hv p.highAxis) (heights_of_isCutBy hF p _ _ hcut)
  have hpl : p.lowAxis = μ ∧ p.highAxis = ν := by
    have := p.lowAxis_lt_highAxis
    have haxes (ρ) (h : P.normal ρ ≠ 0) : ρ = μ ∨ ρ = ν := by
      by_contra! hne; exact h (hz _ hne.1 hne.2)
    have hlow := haxes _ hl
    have hhigh := haxes _ hr; omega
  obtain ⟨rfl, rfl⟩ := hpl
  have ha : P.normal p.lowAxis = 1 := by
    rcases hn with h | h <;> simp [h, coordVec_self, coordVec_of_ne hlt.ne]
  rcases hn with hn | hn
  · have hb : P.normal p.highAxis = -1 := by simp [hn, coordVec_self, coordVec_of_ne hlt.ne']
    have hbase := hsub ha hb
    refine diagonal_cut hF P p hq (Link.forwardFrom p.corner p.lowAxis) (Link.forwardFrom
      (p.corner + axisStep 1 p.lowAxis) p.highAxis) (p.corner + axisStep 1 p.highAxis) rfl hbase ?_ ?_ ?_ rfl
    · simp only [Link.forwardFrom, linearHeight_add_axisStep, hbase, ha, hb] <;> ring
    · simp only [Link.forwardFrom, linearHeight_add_axisStep, hbase, ha]
    · simp only [Link.forwardFrom, hn, AddSubgroup.coe_add, coe_axisStep]; abel
  · have hb : P.normal p.highAxis = 1 := by simp [hn, coordVec_self, coordVec_of_ne hlt.ne']
    have hbase := hadd ha hb
    refine diagonal_cut hF P p hq (Link.forwardFrom (p.corner + axisStep 1 p.lowAxis) p.highAxis) (Link.forwardFrom
      (p.corner + axisStep 1 p.highAxis) p.lowAxis).opposite p.corner (add_right_comm _ _ _) ?_ ?_ ?_ ?_ ?_
    · simp only [Link.forwardFrom, linearHeight_add_axisStep, hbase, ha] <;> ring
    · simp only [Link.opposite, Link.forwardFrom, linearHeight_add_axisStep, hbase, hb] <;> ring
    · simp only [Link.forwardFrom, linearHeight_add_axisStep, hbase, ha, hb] <;> ring
    · simp only [Link.forwardFrom, hn, AddSubgroup.coe_add, coe_axisStep]; abel
    · ext z
      simp only [Link.forwardFrom, Link.opposite, ElementaryPlaquette.cornerSet, mem_insert_iff, mem_singleton_iff]
      tauto
theorem axisCutProperties_of (hF : PlaquetteProperties 1) (P : NormalLevelPair 1) {μ ν : Fin 4}
    (hμ : P.normal = coordVec μ) {p : ElementaryPlaquette 1}
    (hpl : p.LiesInPlane μ ν) (hlow : HasBaseEdgeAtLevel P.normal P.level ν p) : AxisCutProperties P μ ν p := by
  obtain ⟨-, hloop, -⟩ := hF
  obtain ⟨h₀, h₁⟩ := hlow
  have hcomm : p.corner + axisStep 1 ν + axisStep 1 μ = p.corner + axisStep 1 μ + axisStep 1 ν := add_right_comm _ _ _
  have hcorn : p.cornerSet = {p.corner, p.corner + axisStep 1 μ,
      p.corner + axisStep 1 μ + axisStep 1 ν, p.corner + axisStep 1 ν} := by
    rcases hpl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [← hcomm]; ext z
      simp only [ElementaryPlaquette.cornerSet, mem_insert_iff, mem_singleton_iff]; tauto
  refine ⟨hcorn, ?_, fun U => ?_⟩
  · refine InfiniteLattice.Link.ext (Subtype.ext (reflectAcross_of_half_below hμ h₀)) (Subtype.ext ?_)
    refine (reflectAcross_of_half_below hμ h₁).trans ?_
    change _ = ((p.corner + axisStep 1 μ + axisStep 1 ν : LatticePoint 1) : AmbientSpace)
    rw [← hcomm]; rfl
  · have h := hloop p U (Link.forwardFrom p.corner μ) (Link.forwardFrom (p.corner + axisStep 1 μ) ν)
      (Link.forwardFrom (p.corner + axisStep 1 ν) μ).opposite (Link.forwardFrom p.corner ν).opposite ?_
      rfl hcomm.symm rfl rfl
    · rw [U.2, U.2] at h; simp only [crossingHolonomy, upperCutLink, lowerCutLink]; linarith
    · rw [hcorn]
      change ({p.corner, p.corner + axisStep 1 μ, p.corner + axisStep 1 ν + axisStep 1 μ,
        p.corner + axisStep 1 ν} : Set (LatticePoint 1)) = _
      rw [hcomm]
private theorem axis_of_cut (hF : PlaquetteProperties 1) (P : NormalLevelPair 1) (p : ElementaryPlaquette 1)
    (hcut : IsCutBy p P.normal P.level) (hh : ∃ i : ℤ, linearHeight P.normal p.corner = i) {μ : Fin 4}
    (hμ : P.normal = coordVec μ) : ∃ ν, HasBaseEdgeAtLevel P.normal P.level ν p ∧ AxisCutProperties P μ ν p := by
  have hpos := ((isAllowedLevel_one_iff _ _).mp P.allowed).1 (by rw [hμ, TransferOperators.normSq_coordVec])
  have hμ₁ : P.normal μ = 1 := by rw [hμ, coordVec_self]
  have hval : ∀ ρ, ρ ≠ μ → P.normal ρ = 0 := fun ρ h => by rw [hμ, coordVec_of_ne h]
  have hs := heights_of_isCutBy hF p _ _ hcut
  suffices h : ∃ ν : Fin 4, p.LiesInPlane μ ν ∧ HasBaseEdgeAtLevel P.normal P.level ν p by
    obtain ⟨ν, hpl, hlow⟩ := h; exact ⟨ν, hlow, axisCutProperties_of hF P hμ hpl hlow⟩
  by_cases a : p.lowAxis = μ
  · have b : p.highAxis ≠ μ := fun b => p.lowAxis_lt_highAxis.ne (a.trans b.symm)
    have hn₂ := hval _ b; have e := height_of_straddle_axis hh hpos (Or.inl ⟨a.symm ▸ hμ₁, hn₂⟩) hs
    exact ⟨p.highAxis, Or.inl ⟨a, rfl⟩, e, by rw [linearHeight_add_axisStep, hn₂, add_zero]; exact e⟩
  · have hn₁ := hval _ a
    by_cases b : p.highAxis = μ
    · have e := height_of_straddle_axis hh hpos (Or.inr ⟨hn₁, b.symm ▸ hμ₁⟩) hs
      exact ⟨p.lowAxis, Or.inr ⟨rfl, b⟩, e, by rw [linearHeight_add_axisStep, hn₁, add_zero]; exact e⟩
    · simp only [Straddles, hn₁, hval _ b, add_zero] at hs; grind
theorem linksAndCutPlaquettesAtLevel (hPos : NormalFamilies.Properties.Statement)
    (hEl : InfiniteLattice.ElementaryLatticeFacts) : NormalFamilies.LinksAndCutPlaquettesAtLevel := by
  obtain ⟨-, hF, -⟩ := hEl 1 1 one_pos one_pos
  refine fun P => ⟨fun x ρ => ?_, fun p hcut => ?_⟩
  · rw [linearHeight_add_axisStep]; ring
  · have hh := (hPos P.normal P.normal_mem).2.2 _ p.corner.2
    rcases P.normal_mem with ⟨μ,hμ⟩ | ⟨μ,ν,hlt,hn⟩
    · obtain ⟨ν,hb,ha⟩ := axis_of_cut hF P p hcut hh hμ; exact Or.inr ⟨μ,ν,hμ,hb,ha⟩
    · exact Or.inl (diagonal_of_cut hF P p hcut hh hlt hn.symm)
end YangMills.Construction.NormalFamilies.LevelCuts
