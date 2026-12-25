import Solution.Lattice.GaugeGroup.LogarithmicChartsOfASpaceOfConfigurationsProof  import Solution.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof  import Solution.Gibbs.Fields.HypercubicActions  import Solution.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof  import Solution.Lattice.Coordinates.RectangularGrids  import Solution.Gibbs.Fields.IsometriesAndPlaquetteMeans  import Solution.Gibbs.Fields.TransferOperatorWithAnInsertion  import Solution.Response.Bounds.SeparatedMomentBounds  import Solution.Lattice.GaugeGroup.LocalExpLogBounds
import Solution.Lattice.Coordinates.OneStepObjectsReadInTheChartProof  set_option autoImplicit false
section  open Set  open scoped Topology Matrix.Norms.L2Operator  namespace YangMills.Construction.PeriodicLattice.BlockAverageContinuity
theorem inv_mem_compactGaugeGroup {X : Matrices.ComplexMatrix2} (hX : X ∈ compactGaugeGroup) : X⁻¹ ∈ compactGaugeGroup := by apply _root_.YangMills.Construction.Matrices.ConfigurationLogCharts.inv_mem_specialUnitary <;> assumption
end YangMills.Construction.PeriodicLattice.BlockAverageContinuity  end  namespace YangMills.Construction.PeriodicLattice  open YangMills.Construction.Matrices  variable {L m : ℕ} {j : ℤ}
theorem _root_.YangMills.SharedProofs.inv_mul_of_mem_complexGaugeGroup {M : ComplexMatrix2} (hM : M ∈ complexGaugeGroup) : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((show M.det = 1 from hM).symm ▸ isUnit_one)
theorem pathHolonomy_gaugeTransform_of_isGaugeMap (U : Bond L m j → ComplexMatrix2) (u : Site L m j → ComplexMatrix2) (hu : IsGaugeMap complexGaugeGroup u) (Γ : List (Bond L m j)) : ∀ x x' : Site L m j, IsBondPathFromTo Γ x x' → pathHolonomy (gaugeTransform u U) Γ = u x * pathHolonomy U Γ * (u x')⁻¹ := fun x x' hpath => by have hunit (z : Site L m j) : IsUnit (u z).det := (show (u z).det = 1 from hu z).symm ▸ isUnit_one; exact pathHolonomy_gaugeTransform_of_isUnit U u Γ x x' hpath (hunit x) (fun b _ => hunit b.target)
private theorem boundaryBonds_isBondPathFromTo (p : Plaquette L m j) : IsBondPathFromTo p.boundaryBonds p.origin p.origin := by simp [IsBondPathFromTo, Plaquette.boundaryBonds, Bond.forwardFrom, Bond.opposite, add_right_comm]
theorem plaquetteHolonomy_gaugeTransform (U : Bond L m j → ComplexMatrix2) (u : Site L m j → ComplexMatrix2) (hu : IsGaugeMap complexGaugeGroup u) (p : Plaquette L m j) : plaquetteHolonomy (gaugeTransform u U) p = u p.origin * plaquetteHolonomy U p * (u p.origin)⁻¹ := pathHolonomy_gaugeTransform_of_isGaugeMap U u hu p.boundaryBonds p.origin p.origin (boundaryBonds_isBondPathFromTo p)
end YangMills.Construction.PeriodicLattice  section  namespace YangMills.Construction.PeriodicLattice  open YangMills.Construction.Matrices
theorem inv_mul_self_of_mem_compact {V : ComplexMatrix2} (hV : V ∈ compactGaugeGroup) : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (by rw [(Matrix.mem_specialUnitaryGroup_iff.1 hV).2]; exact isUnit_one)
theorem mul_inv_self_of_mem_compact {V : ComplexMatrix2} (hV : V ∈ compactGaugeGroup) : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (by rw [(Matrix.mem_specialUnitaryGroup_iff.1 hV).2]; exact isUnit_one)
end YangMills.Construction.PeriodicLattice  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.PeriodicLattice.SingleStepEstimate  open YangMills.Construction.Matrices
theorem det_isUnit_of_mem {A : ComplexMatrix2} (hA : A ∈ compactGaugeGroup) : IsUnit A.det := by rw [(Matrix.mem_specialUnitaryGroup_iff.1 hA).2]; exact isUnit_one
theorem mul_mem_of_mem {A B : ComplexMatrix2} (hA : A ∈ compactGaugeGroup) (hB : B ∈ compactGaugeGroup) : A * B ∈ compactGaugeGroup := show A * B ∈ ComplexMatrix2.specialUnitary from mul_mem hA hB
end YangMills.Construction.PeriodicLattice.SingleStepEstimate  end  namespace YangMills.Construction.PeriodicLattice  open Set  variable {L m : ℕ} {j : ℤ}
theorem Bond.opposite_opposite (b : Bond L m j) : b.opposite.opposite = b := by apply _root_.YangMills.Construction.PeriodicLattice.TransposeFormulas.opposite_opposite
end YangMills.Construction.PeriodicLattice  namespace YangMills.Construction.PeriodicLattice.BlockPaths  open Set  variable {L m : ℕ} {j j' : ℤ}
theorem offsetSite_zero (w : Site L m j') : offsetSite w 0 = w := by simp [offsetSite]
theorem offsetSite_offsetSite (w : Site L m j') (p q : Fin 4 → ℤ) : offsetSite (offsetSite w p) q = offsetSite w (p + q) := by simp only [offsetSite, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
theorem offsetSite_single (z : Site L m j') (ν : Fin 4) (a : ℤ) : offsetSite z (Pi.single ν a) = z + a • unitStep L m j' ν := by simp [offsetSite, Pi.single_apply, ite_smul]
theorem offsetSite_add_base (w a : Site L m j') (p : Fin 4 → ℤ) : offsetSite (w + a) p = offsetSite w p + a := by simp only [offsetSite]; abel
private theorem joins_append {u v : List (Bond L m j')} {x y z : Site L m j'} (hu : IsBondPathFromTo u x y) (hv : IsBondPathFromTo v y z) : IsBondPathFromTo (u ++ v) x z := by
  induction u generalizing x with
  | nil => exact (show x = y from hu).symm ▸ hv
  | cons b l ih => exact ⟨hu.1, ih hu.2⟩
private theorem flow_data (z : Site L m j') (μ : Fin 4) (a : ℤ) : IsBondPathFromTo (flowAlong z μ a) z (z + a • unitStep L m j' μ) ∧ (flowAlong z μ a).length = a.natAbs := by
  unfold flowAlong; split
  · rename_i ha
    refine ⟨by simpa only [Int.toNat_of_nonneg ha] using joins_forwardFlow z μ a.toNat,
      by rw [forwardAxisPath_eq_map_range, List.length_map, List.length_range]; omega⟩
  · have back (k : ℕ) (x : Site L m j') : IsBondPathFromTo (backwardAxisPath x μ k) x (x - k • unitStep L m j' μ) := by
      induction k generalizing x with
      | zero => simp [IsBondPathFromTo, backwardAxisPath]
      | succ k ih => rw [backwardAxisPath, succ_nsmul, add_comm (k • _), ← sub_sub]; exact ⟨rfl, ih _⟩
    exact ⟨by simpa only [← natCast_zsmul, Int.toNat_of_nonneg (show 0 ≤ -a by omega), neg_smul, sub_neg_eq_add] using back (-a).toNat z, by rw [backwardAxisPath_eq_map_range, List.length_map, List.length_range]; omega⟩
/-- A traversal of the axes has additive length and displacement. -/ private theorem axes_data (p : Fin 4 → ℤ) (l : List (Fin 4)) (z : Site L m j') : IsBondPathFromTo (stepsThroughAxes p z l) z (z + (l.map fun μ => p μ • unitStep L m j' μ).sum) ∧ (stepsThroughAxes p z l).length = (l.map fun μ => (p μ).natAbs).sum := by
  induction l generalizing z with
  | nil => simp [IsBondPathFromTo, stepsThroughAxes]
  | cons μ l ih => have h := flow_data z μ (p μ); have t := ih (z + p μ • unitStep L m j' μ); simp only [stepsThroughAxes, List.map_cons, List.sum_cons, List.length_append, h.2, t.2, ← add_assoc]; exact ⟨joins_append h.1 t.1, trivial⟩
structure LevelPair (L m : ℕ) (j j' : ℤ) : Prop where
  chart : ChartInvariance.RefinementData L m j j'
  injOn_offsetSite : ∀ y : Site L m j, InjOn (offsetSite (y.toSublattice j')) (blockIndexBox L)
  unitBlock_eq : ∀ y : Site L m j, unitBlock y = (fun p => (offsetSite (y.toSublattice j') p : FourTorus L m)) '' blockIndexBox L
  ncard_unitBlock : ∀ y : Site L m j, (unitBlock y).ncard = L ^ 4
namespace LevelPair  variable (S : LevelPair L m j j')  include S
theorem toSublattice_target (c : Bond L m j) (μ : Fin 4) (hcμ : c.target - c.source = unitStep L m j μ) : c.target.toSublattice j' = c.source.toSublattice j' + blockTranslation L m j' μ := by simpa only [blockTranslation, natCast_zsmul] using S.chart.target_toSublattice c μ hcμ
theorem mem_sitesInBlock (y : Site L m j) {x : Site L m j'} : x ∈ sitesInBlock j' y ↔ ∃ p ∈ blockIndexBox L, x = offsetSite (y.toSublattice j') p := by change (x : FourTorus L m) ∈ unitBlock y ↔ _; rw [S.unitBlock_eq y]; exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, Subtype.ext h.symm⟩, (by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)⟩
theorem blockOffset_offsetSite (y : Site L m j) {p : Fin 4 → ℤ} (hp : p ∈ blockIndexBox L) : blockOffset y (offsetSite (y.toSublattice j') p) = p := (S.injOn_offsetSite y).leftInvOn_invFunOn hp
theorem contour_data (y : Site L m j) {p : Fin 4 → ℤ} (hp : p ∈ blockIndexBox L) : let x := offsetSite (y.toSublattice j') p
    (∀ σ, (orderedContour y x σ).length ≤ 2 * (L - 1)) ∧ ContourCoordinates y x := by
  let x := offsetSite (y.toSublattice j') p; have both (σ : Equiv.Perm (Fin 4)) : (orderedContour y x σ).length ≤ 2 * (L - 1) ∧ IsBondPathFromTo (orderedContour y x σ) (y.toSublattice j') x := (by have hs {A : Type} [AddCommMonoid A] (f : Fin 4 → A) : (((List.finRange 4).map σ).map f).sum = ∑ i, f i := (by rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; exact Equiv.sum_comp σ f); have ht := axes_data p ((List.finRange 4).map σ) (y.toSublattice j'); rw [hs, hs] at ht; simp only [x, orderedContour, S.blockOffset_offsetSite _ hp]; refine ⟨ht.2.trans_le ?_, ht.1⟩; have hh (μ) : 2 * (p μ).natAbs ≤ L - 1 := (by have bound := abs_le.2 (hp μ); have := S.chart.two_mul_centreToFaceSteps; rw [← Int.natCast_natAbs] at bound; omega); have hb := Finset.sum_le_card_nsmul Finset.univ (fun μ => 2 * (p μ).natAbs) (L - 1) (fun μ _ => hh μ); simp only [← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb; omega); exact ⟨fun σ => (both σ).1, fun σ => (both σ).2⟩
variable {c : Bond L m j} {μ : Fin 4} (hcμ : c.target - c.source = unitStep L m j μ)  include hcμ
theorem offsetSite_target (p : Fin 4 → ℤ) : offsetSite (c.target.toSublattice j') p = offsetSite (c.source.toSublattice j') p + blockTranslation L m j' μ := by rw [S.toSublattice_target c μ hcμ, offsetSite_add_base]
theorem shiftAcross_eq (x : Site L m j') : shiftAcross c x = x + blockTranslation L m j' μ := by simpa only [blockTranslation, natCast_zsmul] using S.chart.shiftAcross_eq c μ hcμ x
theorem crossingPath_eq (x : Site L m j') : crossingPath c x = forwardAxisPath x μ L := by have hp : c.IsPositivelyOriented := ⟨μ, hcμ⟩; rw [crossingPath, dif_pos hp, unitStep_injective_of_level S.chart.L_pos S.chart.level_bound (hp.choose_spec.symm.trans hcμ)]
end LevelPair
theorem levelPair (h₁ : CoordinateDescription) {L m K n : ℕ} (hodd : Odd L) (h13 : 13 ≤ L) (hm : 0 < m) (hn : n < K) : LevelPair L m (levelDepth K (n + 1)) (levelDepth K n) := by obtain ⟨-, a3⟩ := h₁ L m hodd h13 hm; have hlow : -(m : ℤ) ≤ levelDepth K (n + 1) := PeriodicLattice.le_levelDepth_of_add_le (by omega); rw [← PeriodicLattice.levelDepth_succ_add_one K n]; have D : ChartInvariance.RefinementData L m (levelDepth K (n + 1)) (levelDepth K (n + 1) + 1) := ⟨h13, hodd, hlow, rfl⟩; have hQ : blockOffsets L 1 = blockIndexBox L := (by ext p; simp only [blockOffsets, blockIndexBox, mem_setOf_eq, pow_one, ← abs_le]; have := D.two_mul_centreToFaceSteps; exact forall_congr' fun ν => by omega); have hbl := a3 (levelDepth K (n + 1)) 1 hlow; rw [RefinedBlockCoordinates, hQ] at hbl; exact ⟨D, fun y => (hbl y).2.1, fun y => (hbl y).1, fun y => (hbl y).2.2⟩
theorem statement_holds (h₁ : CoordinateDescription) : ForAverages := fun L m K hodd h13 hm n hn => by
  have S := levelPair h₁ (n := n) hodd h13 hm hn; refine ⟨fun y => ?_, ?_⟩
  · constructor
    · refine Eq.trans (ncard_vertices_in_subtype ?_) (S.ncard_unitBlock y); rw [S.unitBlock_eq]; rintro _ ⟨p, _, rfl⟩; exact (offsetSite (y.toSublattice (levelDepth K n)) p).2
    intro x hx; obtain ⟨p, hp, rfl⟩ := (S.mem_sitesInBlock _).1 hx; exact S.contour_data y hp
  · rintro c ⟨μ, hμ⟩ x hx; rw [S.crossingPath_eq hμ, S.shiftAcross_eq hμ]; refine ⟨?_, joins_forwardFlow x μ L, by simp [forwardAxisPath_eq_map_range]⟩; obtain ⟨p, hp, rfl⟩ := (S.mem_sitesInBlock _).1 hx; exact (S.mem_sitesInBlock _).2 ⟨p, hp, (S.offsetSite_target hμ p).symm⟩
