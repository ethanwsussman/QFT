import Solution.Lattice.Coordinates.CovariantAdjointsBySummationByParts  import Solution.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus  set_option autoImplicit false
noncomputable section  open Set  namespace YangMills.Construction.PeriodicLattice  variable {L m : ℕ} {j j' : ℤ}
def gridPoint (L m : ℕ) (j : ℤ) (n : Fin 4 → ℤ) : FourTorus L m := fun μ => (((n μ : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m))
def blockOffsets (L n : ℕ) : Set (Fin 4 → ℤ) := {p | ∀ μ, 2 * |p μ| ≤ (L : ℤ) ^ n - 1}
def cubeAround (n : ℕ) (y : Site L m j) : Set (FourTorus L m) := {x | ∃ p ∈ blockOffsets L n, x - (y : FourTorus L m) = gridPoint L m (j + n) p}
def refinedBlock (n : ℕ) (y : Site L m j) : Set (FourTorus L m) := cubeAround n y ∩ (sublattice L m (j + n) : Set (FourTorus L m))
abbrev unitBlock (y : Site L m j) : Set (FourTorus L m) := refinedBlock 1 y
instance : Nonempty (Bond L m j) := ⟨Bond.forwardFrom 0 0⟩
end YangMills.Construction.PeriodicLattice  namespace YangMills.Construction.PeriodicLattice
def halfPeriod (L m : ℕ) (j : ℤ) : ℕ := L ^ ((m : ℤ) + j).toNat
def offsetSite {L m : ℕ} {j : ℤ} (y : Site L m j) (n : Fin 4 → ℤ) : Site L m j := y + ∑ μ, n μ • unitStep L m j μ
theorem offsetSite_coordinate {L m : ℕ} {j : ℤ} (x : Site L m j) (w : Fin 4 → ℤ) (ν : Fin 4) : ((offsetSite x w : Site L m j) : FourTorus L m) ν = (x : FourTorus L m) ν + (((w ν : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)) := by simp only [offsetSite, AddSubgroup.coe_add, Pi.add_apply, AddSubgroup.val_finsetSum, Finset.sum_apply]; apply congrArg ((x : FourTorus L m) ν + ·); rw [Finset.sum_eq_single ν]; · { exact AxialReversal.unitStep_coord_self _ _ }; · { intro μ _ hμ; exact AxialReversal.zsmul_unitStep_apply_of_ne _ hμ.symm }; · { simp }
def refinedOffsetSite {L m : ℕ} {j : ℤ} (n : ℕ) (y : Site L m j) (p : Fin 4 → ℤ) : Site L m (j + n) := offsetSite (y.toSublattice (j + n)) p
def SublatticeCoordinates (L m : ℕ) (j : ℤ) : Prop := (∀ y x : Site L m j, ∃ n : Fin 4 → ℤ, x = offsetSite y n) ∧ (∀ (y : Site L m j) (n n' : Fin 4 → ℤ), offsetSite y n = offsetSite y n' ↔ ∀ μ, n μ ≡ n' μ [ZMOD (2 * halfPeriod L m j : ℕ)])
def RefinedBlockCoordinates (L m : ℕ) (j : ℤ) (n : ℕ) : Prop := ∀ y : Site L m j, refinedBlock n y = (fun p => (refinedOffsetSite n y p : FourTorus L m)) '' blockOffsets L n ∧ InjOn (refinedOffsetSite n y) (blockOffsets L n) ∧ (refinedBlock n y).ncard = L ^ (4 * n)
def CoordinateDescription : Prop := ∀ L m : ℕ, Odd L → 13 ≤ L → 0 < m → (∀ j : ℤ, -(m : ℤ) ≤ j → SublatticeCoordinates L m j) ∧ (∀ (j : ℤ) (n : ℕ), -(m : ℤ) ≤ j → RefinedBlockCoordinates L m j n)
variable {L m : ℕ} {j j' : ℤ}
def centreToFaceSteps (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
def blockIndexBox (L : ℕ) : Set (Fin 4 → ℤ) := {q | ∀ ν, -centreToFaceSteps L ≤ q ν ∧ q ν ≤ centreToFaceSteps L}
def blockOffset (y : Site L m j) (x : Site L m j') : Fin 4 → ℤ := Function.invFunOn (offsetSite (y.toSublattice j')) (blockIndexBox L) x
def stepsThroughAxes (n : Fin 4 → ℤ) (x : Site L m j') : List (Fin 4) → List (Bond L m j')
  | [] => []
  | μ :: l => flowAlong x μ (n μ) ++ stepsThroughAxes n (x + n μ • unitStep L m j' μ) l
/-- A zero offset gives an empty leg. Keeping all four axes lets the auxiliary gauge average and the plain contour average use the same permutations. -/ def orderedContour (y : Site L m j) (x : Site L m j') (σ : Equiv.Perm (Fin 4)) : List (Bond L m j') := stepsThroughAxes (blockOffset y x) (y.toSublattice j') ((List.finRange 4).map σ)
def shiftAcross (c : Bond L m j) (x : Site L m j') : Site L m j' := x + (c.target - c.source).toSublattice j'
def crossingPath (c : Bond L m j) (x : Site L m j') : List (Bond L m j') := open Classical in
  if h : c.IsPositivelyOriented then forwardAxisPath x h.choose L
  else backwardAxisPath x c.isNeighbour.choose L
end YangMills.Construction.PeriodicLattice  namespace YangMills.Construction.PeriodicLattice  open Matrices  variable {L m : ℕ} {j j' : ℤ}
def sitesInBlock (j' : ℤ) (y : Site L m j) : Set (Site L m j') := {x | (x : FourTorus L m) ∈ unitBlock y}
def contourHolonomies (U : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') : Equiv.Perm (Fin 4) → ComplexMatrix2 := fun σ => pathHolonomy U (orderedContour y x σ)
def inverseFourthPowerWeight (L : ℕ) : ℂ := (((L : ℝ) ^ (-4 : ℤ) : ℝ) : ℂ)
theorem ncard_vertices_in_subtype {α : Type*} {B S : Set α} (h : B ⊆ S) : ((Subtype.val : S → α) ⁻¹' B).ncard = B.ncard := Set.ncard_preimage_of_injective_subset_range Subtype.val_injective fun x hx => ⟨⟨x, h hx⟩, rfl⟩
theorem inverseFourthPowerWeight_mul_card {L : ℕ} (hL : L ≠ 0) : inverseFourthPowerWeight L * ((L ^ 4 : ℕ) : ℂ) = 1 := by unfold inverseFourthPowerWeight; push_cast; rw [zpow_neg]; simp only [zpow_ofNat]; exact inv_mul_cancel₀ (pow_ne_zero 4 (show (L : ℂ) ≠ 0 by exact_mod_cast hL))
theorem blockWeight_smul_finsum_const {α M : Type*} [AddCommMonoid M] [Module ℂ M] {L : ℕ} (hL : L ≠ 0) {S : Set α} (hS : S.ncard = L ^ 4) (v : M) : inverseFourthPowerWeight L • ∑ᶠ _x ∈ S, v = v := by have hf : S.Finite := Set.finite_of_ncard_ne_zero (hS.symm ▸ pow_ne_zero 4 hL); rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf, hS, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inverseFourthPowerWeight_mul_card hL, one_smul]
theorem inverseFourthPowerWeight_mul_iterate (L m : ℕ) : inverseFourthPowerWeight L * ((L : ℂ) ^ (4 * m))⁻¹ = ((L : ℂ) ^ (4 * (m + 1)))⁻¹ := by rw [(show inverseFourthPowerWeight L = ((L : ℂ) ^ 4)⁻¹ from by simp [inverseFourthPowerWeight, zpow_neg]), ← mul_inv, ← pow_add]; congr 2; ring
section Iterates  variable {K : ℕ}
def iterateFromBare (f : ∀ k, (BondAtLevel L m K k → ComplexMatrix2) → BondAtLevel L m K (k + 1) → ComplexMatrix2) : (k : ℕ) → (BondAtLevel L m K 0 → ComplexMatrix2) → BondAtLevel L m K k → ComplexMatrix2
  | 0, U => U
  | k + 1, U => f k (iterateFromBare f k U)
end Iterates
def contourFormAverage (A : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') : ComplexMatrix2 := (((Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ σ : Equiv.Perm (Fin 4), bondFormSumAlong A (orderedContour y x σ)
def linearBlockSum (A : Bond L m j' → ComplexMatrix2) (c : Bond L m j) : ComplexMatrix2 := ∑ᶠ x ∈ sitesInBlock j' c.source, (contourFormAverage A c.source x + bondFormSumAlong A (crossingPath c x) - contourFormAverage A c.target (shiftAcross c x))
def scaledLinearBlockAverage (A : Bond L m j' → ComplexMatrix2) : Bond L m j → ComplexMatrix2 := fun c => inverseFourthPowerWeight L • linearBlockSum A c
variable {K : ℕ}
def scaledLinearBlockStep (k : ℕ) (A : BondAtLevel L m K k → ComplexMatrix2) : BondAtLevel L m K (k + 1) → ComplexMatrix2 := scaledLinearBlockAverage A
end YangMills.Construction.PeriodicLattice  namespace YangMills.Construction.PeriodicLattice  variable {L m : ℕ} {j k : ℤ}
def blockTranslation (L m : ℕ) (k : ℤ) (ν : Fin 4) : Site L m k := (L : ℤ) • unitStep L m k ν
def ContourCoordinates (y : Site L m j) (x : Site L m k) : Prop := ∀ σ, IsBondPathFromTo (orderedContour y x σ) (y.toSublattice k) x
end YangMills.Construction.PeriodicLattice  end  section  open Set  namespace YangMills.Construction.PeriodicLattice
def RefinedBlockOfSumOrder (L m : ℕ) (j : ℤ) (n n' : ℕ) (y : Site L m j) : Prop := refinedBlock (n + n') y = ⋃ x : Site L m (j + n), ⋃ _ : (x : FourTorus L m) ∈ refinedBlock n y, refinedBlock n' x
def BlockPartition.Properties : Prop := ∀ L m : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → ∀ (j : ℤ) (n n' : ℕ), -(m : ℤ) ≤ j → RefinedBlockCoordinates L m j n ∧ (∀ x ∈ sublattice L m (j + n), ∃! y : Site L m j, x ∈ refinedBlock n y) ∧ ∀ y : Site L m j, RefinedBlockOfSumOrder L m j n n' y
end YangMills.Construction.PeriodicLattice  end  section  open scoped Matrix.Norms.L2Operator Classical  noncomputable section  namespace YangMills.Construction.PeriodicLattice  open Matrices  variable {ι : Type} [Fintype ι]
/-- For the auxiliary gauge, use a single anchor corrected by the mean skew difference of the paths. The adjugate in dimension two is linear, so this is entire even away from the group. -/ def anchorGenerator (V : ι → ComplexMatrix2) (a : ι) : ComplexMatrix2 := (2 * (Fintype.card ι : ℂ))⁻¹ • ∑ i, (V i * (V a).adjugate - V a * (V i).adjugate)
variable [One ι]
/-- The identity permutation is the anchor. -/ def anchorMean (V : ι → ComplexMatrix2) : ComplexMatrix2 := ComplexMatrix2.matExp (anchorGenerator V 1) * V 1
theorem anchorMean_const (W : ComplexMatrix2) : anchorMean (fun _ : ι => W) = W := by simp [anchorMean, anchorGenerator, ComplexMatrix2.matExp, NormedSpace.exp_zero]
theorem analyticAt_anchorMean (V : ι → ComplexMatrix2) : AnalyticAt ℂ anchorMean V := by let a : ι := 1; have hp (i : ι) : AnalyticAt ℂ (fun W : ι → ComplexMatrix2 => W i) V := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ComplexMatrix2) i).analyticAt V; have ha (i : ι) : AnalyticAt ℂ (fun W : ι → ComplexMatrix2 => (W i).adjugate) V := (ComplexMatrix2.adjugateContinuousLinear.analyticAt _).comp (hp i); exact (AnalyticAt.comp (g := ComplexMatrix2.matExp) (NormedSpace.exp_analytic _) (show AnalyticAt ℂ (fun W => anchorGenerator W a) V by unfold anchorGenerator; exact AnalyticAt.fun_smul analyticAt_const (Finset.analyticAt_fun_sum _ fun i _ => ((hp i).mul (ha a)).sub ((hp a).mul (ha i))))).mul (hp a)
private theorem anchor_trace (X Y : ComplexMatrix2) : (X * Y.adjugate - Y * X.adjugate).trace = 0 := by simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem anchorMean_mem_group (V : ι → ComplexMatrix2) (hV : ∀ i, V i ∈ complexGaugeGroup) : anchorMean V ∈ complexGaugeGroup := by change (anchorMean V).det = 1; rw [anchorMean, Matrix.det_mul, show (V 1).det = 1 from hV _, mul_one]; apply SpinHarmonics.det_matExp_of_trace_eq_zero; simp only [anchorGenerator, ComplexMatrix2.fullTrace, Matrix.trace_smul, Matrix.trace_sum, anchor_trace, Finset.sum_const_zero, smul_zero]
theorem anchorMean_mem_compact (V : ι → ComplexMatrix2) (hV : ∀ i, V i ∈ compactGaugeGroup) : anchorMean V ∈ compactGaugeGroup := by have hd (i) : (V i).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (hV i)).2; refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, anchorMean_mem_group V hd⟩; rw [anchorMean]; exact Submonoid.mul_mem _ (by have hstar (i) : (V i).adjugate = star (V i) := (by rw [← ComplexMatrix2.inv_eq_star_of_mem_specialUnitary (hV i), Matrix.inv_def, hd, Ring.inverse_one, one_smul]); let : NormedAlgebra ℚ ComplexMatrix2 := NormedAlgebra.restrictScalars ℚ ℝ ComplexMatrix2; apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint; simp only [skewAdjoint.mem_iff, anchorGenerator, hstar, star_smul, star_sum, star_sub, star_mul, star_star, star_inv₀, star_natCast, star_ofNat, mul_comm (Fintype.card ι : ℂ), ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]) ((Matrix.mem_specialUnitaryGroup_iff.mp (hV _)).1)
theorem anchorMean_covariant (V : ι → ComplexMatrix2) {g h : ComplexMatrix2} (hg : g ∈ complexGaugeGroup) (hh : h ∈ complexGaugeGroup) : anchorMean (fun i => g * V i * h) = g * anchorMean V * h := by change g.det = 1 at hg; change h.det = 1 at hh; have hu : IsUnit g.det := (by rw [hg]; exact isUnit_one); have cancel (X : ComplexMatrix2) : h * (h.adjugate * X) = X := (by rw [← mul_assoc, Matrix.mul_adjugate, hh, one_smul, one_mul]); have ht (A B : ComplexMatrix2) : g * A * h * (g * B * h).adjugate = g * (A * B.adjugate) * g⁻¹ := (by simp only [Matrix.adjugate_mul_distrib, mul_assoc, cancel, Matrix.inv_def, hg, Ring.inverse_one, one_smul]); have hgen (a) : anchorGenerator (fun i => g * V i * h) a = g * anchorGenerator V a * g⁻¹ := (by simp only [anchorGenerator, ht, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]); rw [anchorMean, anchorMean, hgen, ComplexMatrix2.matExp, Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).2 hu)]; simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
variable {L m : ℕ} {j j' : ℤ}
def anchorMeanContourHolonomy (U : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') : ComplexMatrix2 := anchorMean (contourHolonomies U y x)
theorem analyticAt_pathHolonomy [Fintype (Bond L m j')] (U : Bond L m j' → ComplexMatrix2) (p : List (Bond L m j')) : AnalyticAt ℂ (fun V => pathHolonomy V p) U := by
  induction p with
  | nil => simpa [pathHolonomy] using
      (show AnalyticAt ℂ (fun _ => (1 : ComplexMatrix2)) U from analyticAt_const)
  | cons b p ih => simpa only [pathHolonomy, List.map_cons, List.prod_cons] using! (show AnalyticAt ℂ (fun V : Bond L m j' → ComplexMatrix2 => V b) U from (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Bond L m j' => ComplexMatrix2) b).analyticAt U).mul ih
theorem analyticAt_anchorMeanContourHolonomy [Fintype (Bond L m j')] (U : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') : AnalyticAt ℂ (fun V => anchorMeanContourHolonomy V y x) U := by refine (analyticAt_anchorMean (contourHolonomies U y x)).comp (f := fun V => contourHolonomies V y x) (analyticAt_pi_iff.2 fun i => ?_); exact analyticAt_pathHolonomy U (orderedContour y x i)
theorem anchorMeanContourHolonomy_mem_compact {U : Bond L m j' → ComplexMatrix2} (hU : ∀ b, U b ∈ compactGaugeGroup) (y : Site L m j) (x : Site L m j') : anchorMeanContourHolonomy U y x ∈ compactGaugeGroup := anchorMean_mem_compact (contourHolonomies U y x) fun i => pathHolonomy_mem_submonoid ComplexMatrix2.specialUnitary (γ := orderedContour y x i) fun b _ => hU b
theorem anchorMeanContourHolonomy_gauge {U : Bond L m j' → ComplexMatrix2} {u : Site L m j' → ComplexMatrix2} (hu : ∀ z, u z ∈ compactGaugeGroup) {y : Site L m j} {x : Site L m j'} (hc : ContourCoordinates y x) : anchorMeanContourHolonomy (gaugeTransform u U) y x = u (y.toSublattice j') * anchorMeanContourHolonomy U y x * (u x)⁻¹ := by
  have hd (z) : (u z).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (hu z)).2; have hi (z) : IsUnit (u z).det := (by rw [hd]; exact isUnit_one); unfold anchorMeanContourHolonomy
  rw [(show contourHolonomies (gaugeTransform u U) y x = fun i => u (y.toSublattice j') * contourHolonomies U y x i * (u x)⁻¹ from
    funext fun i => pathHolonomy_gaugeTransform_of_isUnit U u _ _ _ (hc i) (hi _) (fun _ _ => hi _)), anchorMean_covariant _ (hd _) (show ((u x)⁻¹).det = 1 by
    rw [Matrix.det_nonsing_inv, hd, Ring.inverse_one])]
end YangMills.Construction.PeriodicLattice  end  end  namespace YangMills.Construction.PeriodicLattice.BlockPaths
def ForAverages : Prop := ∀ L m K : ℕ, Odd L → 13 ≤ L → 0 < m → ∀ n : ℕ, n < K → (∀ y : SiteAtLevel L m K (n + 1), (sitesInBlock (levelDepth K n) y).ncard = L ^ 4 ∧ ∀ x ∈ sitesInBlock (levelDepth K n) y, (∀ σ : Equiv.Perm (Fin 4), (orderedContour y x σ).length ≤ 2 * (L - 1)) ∧ ContourCoordinates y x) ∧ ∀ c : BondAtLevel L m K (n + 1), c.IsPositivelyOriented → ∀ x ∈ sitesInBlock (levelDepth K n) c.source, shiftAcross c x ∈ sitesInBlock (levelDepth K n) c.target ∧ IsBondPathFromTo (crossingPath c x) x (shiftAcross c x) ∧ (crossingPath c x).length = L
theorem block_count (hb : ForAverages) {L m K j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hm : 0 < m) (hj : j < K) (y : SiteAtLevel L m K (j + 1)) : (sitesInBlock (levelDepth K j) y).Finite ∧ (sitesInBlock (levelDepth K j) y).ncard = L ^ 4 := by have hc := ((hb L m K hL.1 hL.2 hm j hj).1 y).1; exact ⟨Set.finite_of_ncard_pos (hc.symm ▸ pow_pos hL.pos 4), hc⟩
end YangMills.Construction.PeriodicLattice.BlockPaths  namespace YangMills.Construction.PeriodicLattice  variable {L m : ℕ}
theorem _root_.YangMills.SharedProofs.coe_toSublattice (hL : 0 < L) {j j' : ℤ} (hj : j ≤ j') (y : Site L m j) : ((y.toSublattice j' : Site L m j') : FourTorus L m) = y := Classical.epsilon_spec (p := fun x : Site L m j' => (x : FourTorus L m) = y) ⟨⟨y, sublattice_mono hL m hj y.2⟩, rfl⟩
open scoped Matrix.Norms.L2Operator  variable {j' : ℤ}
theorem _root_.YangMills.SharedProofs.pathHolonomy_trivial (γ : List (Bond L m j')) : pathHolonomy trivialGaugeField γ = 1 := List.prod_map_one (l := γ)
