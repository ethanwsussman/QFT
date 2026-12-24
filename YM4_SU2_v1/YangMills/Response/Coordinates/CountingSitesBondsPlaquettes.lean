import YangMills.Lattice.Coordinates.SiteAndPlaquetteCounts
import YangMills.Lattice.Coordinates.SiteAndBlockCoordinates
import YangMills.Response.Bounds.CumulantConditionsFromTheInequalityProof
open Set
noncomputable section
namespace YangMills.Construction.PeriodicLattice.Counting
open Matrices
variable {L m : ℕ} {j : ℤ}
abbrev sitesPerAxis (L m : ℕ) (j : ℤ) : ℕ := 2 * L ^ ((m : ℤ) + j).toNat
theorem sitesPerAxis_pos (hL : 0 < L) : 0 < sitesPerAxis L m j := Nat.mul_pos two_pos (pow_pos hL _)
def siteEquiv (hL : 0 < L) {N : ℕ} (hN : torusSide L m = (N : ℝ) * meshSize L j) : (Fin 4 → ZMod N) ≃ Site L m j := by
  have ha : meshSize L j ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hL.ne')
  refine ⟨fun x => offsetSite 0 fun μ => ((x μ).cast : ℤ),
    fun s μ => (s.2.choose μ : ZMod N), ?_, ?_⟩
  · intro x; funext μ
    have h := (offsetSite (0 : Site L m j) fun ν => ((x ν).cast : ℤ)).2.choose_spec μ
    rw [offsetSite_coordinate, ZeroMemClass.coe_zero, Pi.zero_apply, zero_add,
      TorusMetric.gridCast_eq_iff_zmod ha hN, ZMod.intCast_zmod_cast] at h
    exact h.symm
  · refine fun s => Subtype.ext (funext fun μ => ?_)
    rw [offsetSite_coordinate, ZeroMemClass.coe_zero, Pi.zero_apply, zero_add, s.2.choose_spec μ,
      TorusMetric.gridCast_eq_iff_zmod ha hN, ZMod.intCast_zmod_cast]
theorem card_site_eq (hL : 0 < L) (hj : -(m : ℤ) ≤ j) : Nat.card (Site L m j) = sitesPerAxis L m j ^ 4 := by
  let : NeZero (sitesPerAxis L m j) := ⟨(sitesPerAxis_pos hL).ne'⟩
  have hN : torusSide L m = (sitesPerAxis L m j : ℝ) * meshSize L j := by
    rw [AxialReversal.torusSide_eq_mul_meshSize hL j, sitesPerAxis]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ (m : ℤ) + j)]
  rw [← Nat.card_congr (siteEquiv hL hN), Nat.card_fun]; simp [Nat.card_eq_fintype_card, ZMod.card]
theorem site_finite (hL : 0 < L) (hj : -(m : ℤ) ≤ j) : Finite (Site L m j) :=
  Nat.finite_of_card_ne_zero (by rw [card_site_eq hL hj]; exact (pow_pos (sitesPerAxis_pos hL) _).ne')
def plaquetteEquivOriginAxes (L m : ℕ) (j : ℤ) :
    Plaquette L m j ≃ Site L m j × {q : Fin 4 × Fin 4 // q.1 < q.2} where
  toFun p := (p.origin, ⟨(p.firstAxis, p.secondAxis), p.firstAxis_lt_secondAxis⟩)
  invFun x := ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem card_plaquette_eq (hL : 0 < L) (hj : -(m : ℤ) ≤ j) :
    Nat.card (Plaquette L m j) = 6 * sitesPerAxis L m j ^ 4 := by
  have hpairs : Nat.card {q : Fin 4 × Fin 4 // q.1 < q.2} = 6 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_congr (plaquetteEquivOriginAxes L m j), Nat.card_prod, card_site_eq hL hj, hpairs, mul_comm]
theorem not_isPositivelyOriented_opposite (h1 : 1 < L) (hk : 0 < (m : ℤ) + j) {b : Bond L m j}
    (hb : b.IsPositivelyOriented) : ¬ b.opposite.IsPositivelyOriented := PeriodicLattice.Bond.opposite_not_isPositivelyOriented h1 (by omega) hb
theorem gaugeFieldOfPositive_of_pos (v : PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary)
    {b : Bond L m j} (h : b.IsPositivelyOriented) : gaugeFieldOfPositive v b = (v ⟨b, h⟩ : ComplexMatrix2) := by
  simp only [gaugeFieldOfPositive, dif_pos h]
theorem gaugeFieldOfPositive_of_opposite (h1 : 1 < L) (hk : 0 < (m : ℤ) + j)
    (v : PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) {b : Bond L m j}
    (h : b.opposite.IsPositivelyOriented) : gaugeFieldOfPositive v b = (v ⟨b.opposite, h⟩ : ComplexMatrix2)⁻¹ := by
  have hn : ¬ b.IsPositivelyOriented := fun hb => not_isPositivelyOriented_opposite h1 hk hb h
  simp only [gaugeFieldOfPositive, dif_neg hn, dif_pos h]
theorem range_gaugeFieldOfPositive (h1 : 1 < L) (hk : 0 < (m : ℤ) + j) : range (gaugeFieldOfPositive :
      (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) → Bond L m j → ComplexMatrix2) =
      compactGaugeFields L m j := by
  ext U; refine ⟨?_, fun ⟨hG, hR⟩ => ?_⟩
  · rintro ⟨v, rfl⟩
    exact HaarWilsonInvarianceProof.gaugeFieldOfPositive_mem (fun _ => not_isPositivelyOriented_opposite h1 hk) v
  · refine ⟨fun b => ⟨U b.1, hG b.1 (mem_univ _)⟩, funext fun b => ?_⟩
    rcases em b.IsPositivelyOriented with h | h
    · rw [gaugeFieldOfPositive_of_pos _ h]
    · rw [gaugeFieldOfPositive_of_opposite h1 hk _ (Bond.opposite_isPositivelyOriented h)]
      exact (hR b.opposite trivial).symm
theorem bond_finite (hL : 0 < L) (hj : -(m : ℤ) ≤ j) : Finite (Bond L m j) := by
  have := site_finite hL hj
  exact Finite.of_injective (fun b : Bond L m j => (b.source, b.target)) fun b b' h =>
    Bond.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem siteAndPlaquetteCounts_holds : SiteAndPlaquetteCounts := fun L m j hL hj => by
  refine ⟨card_site_eq hL hj, card_plaquette_eq hL hj, fun h1 hk => ?_⟩
  have := bond_finite hL hj; rw [← range_gaugeFieldOfPositive h1 hk]
  exact isCompact_range HaarWilsonInvarianceProof.continuous_gaugeFieldOfPositive
end YangMills.Construction.PeriodicLattice.Counting
