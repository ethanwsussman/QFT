import YangMills.Gibbs.Chessboard.CellsBoxesAndParitiesProof
import YangMills.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof
import YangMills.Gibbs.Fields.MovesOfBondsSupportsAndPlaquettes
import YangMills.Polymers.States.HatsSumToTheFreeKernelProof
import YangMills.Expansion.Correlations.TheInequalityAtEveryDatum
import YangMills.Expansion.Correlations.ConfigurationsOfACubicPeriodGroupProof
import YangMills.Response.Correlations.ResponsesAreCarriedByAnIsometry
open MeasureTheory
namespace YangMills.Construction.SmallTorusCopies
open TorusFields WeightedResponses TestFunctions
private theorem doubledBarycentre_translate {m : ℕ} [NeZero m] (p : TorusPlaquette m) (z : TorusSite m) (i : Fin 4 → ℤ)
    (hz : ∀ μ, z μ = (i μ : ZMod m)) (μ : Fin 4) :
    doubledBarycentre ((p.1 + -z, p.2) : TorusPlaquette m) μ = doubledBarycentre p μ - ((2 * i μ : ℤ) : ZMod (2 * m)) :=
  by
    rcases p with ⟨x, a, b⟩; let u : ℤ := (x μ).cast
    have hu : x μ = (u : ZMod m) := by simp [u]
    rw [doubledBarycentre_apply, doubledBarycentre_apply, Pi.add_apply, Pi.neg_apply, hz]
    dsimp only
    rw [hu, ← sub_eq_add_neg, ← Int.cast_sub, doubleCoord_intCast, doubleCoord_intCast]
    push_cast; ring
private theorem center_shiftPlaquette {D : ChessboardTori.ChessboardSetup} (q : D.Plaquette)
    (v : InfiniteLattice.LatticePoint D.mesh) (μ : Fin 4) :
    (D.shiftPlaquette q v).center μ = q.center μ + (v : InfiniteLattice.AmbientSpace) μ := by
  simp only [ChessboardTori.ChessboardSetup.shiftPlaquette, InfiniteLattice.ElementaryPlaquette.center, Pi.add_apply,
    AddSubgroup.coe_add]
  ring
private theorem mover_cell_apply {D : ChessboardTori.ChessboardSetup} (g : ChessboardTori.ReflectionGrid D)
    (hg : g.ReflectionGroupCoordForm) (i k : Fin 4 → ℤ) (x : InfiniteLattice.AmbientSpace) (μ : Fin 4) :
    (g.mover (g.cell i) (g.cell k)).1 x μ =
      (g.origin μ + g.cellSide * (i μ : ℝ) + g.cellSide / 2) + g.cellSide * ((k μ - i μ : ℤ) : ℝ) +
        ((if Even (k μ - i μ) then 1 else -1 : ℤ) : ℝ) *
          (x μ - (g.origin μ + g.cellSide * (i μ : ℝ) + g.cellSide / 2)) := by
  have hex := hg.unique_map (g.cell i) ⟨i, rfl⟩ (g.cell k) ⟨k, rfl⟩
  have hr : (g.mover (g.cell i) (g.cell k)).1 '' g.cell i = g.cell k :=
    Classical.epsilon_spec (p := fun r : g.reflectionGroup => r.1 '' g.cell i = g.cell k) hex.exists
  have he := ChessboardTori.CellsBlocksAndSigns.coe_eq_transportMap g hg (g.mover (g.cell i) (g.cell k)).2 hr
  rw [congrFun he x, ChessboardTori.CellsBlocksAndSigns.transportMap_apply]
  split_ifs <;> push_cast <;> ring
section CubicChartSection
set_option linter.unusedSectionVars false
variable {D : ChessboardTori.ChessboardSetup} {P : ChessboardTori.PeriodSubgroup D} {m M nn : ℕ} [NeZero m]
  {τ : OrientedPlaquette m ≃ P.Face} {z : TorusSite m} {i : Fin 4 → ℤ} {C : Fin 4 → ℝ}
  {k : Fin 4 → ℕ} {d eps : Fin 4 → ℤ}
private structure CubicChart (P : ChessboardTori.PeriodSubgroup D) (m M nn : ℕ) [NeZero m]
    (τ : OrientedPlaquette m ≃ P.Face) (z : TorusSite m) (i : Fin 4 → ℤ) (C : Fin 4 → ℝ) : Prop where
  mult_eq : ∀ μ, P.mult μ = (m : ℤ)
  m_eq : m = nn * M
  two_le : 2 ≤ nn
  M_pos : 0 < M
  site : ∀ μ, z μ = (i μ : ZMod m)
  centre : ∀ μ, D.mesh * (i μ : ℝ) = C μ
  faceCenter_eq : ∀ p, P.faceCenter (τ p) = P.proj fun μ => D.mesh / 2 * ((doubledBarycentre p.1 μ).val : ℝ)
  maps : P.ProjMapsFaces
  fibres : P.ProjFibresArePeriodOrbits
private structure CopyTwist (m nn : ℕ) (k : Fin 4 → ℕ) (d eps : Fin 4 → ℤ) : Prop where
  dvd : ∀ μ, (nn : ℤ) ∣ d μ - k μ
  sign : ∀ μ, eps μ = 1 ∨ eps μ = -1
  pow : ∀ μ, (-1 : ZMod (2 * m)) ^ k μ = (eps μ : ZMod (2 * m))
private theorem CopyTwist.sign_mul_self (W : CopyTwist m nn k d eps) (μ : Fin 4) : (eps μ : ℝ) * (eps μ : ℝ) = 1 := by
  rcases W.sign μ with h | h <;> simp [h]
private theorem CubicChart.sideLengths_eq (H : CubicChart P m M nn τ z i C) (μ : Fin 4) :
    P.sideLengths μ = (m : ℝ) * D.mesh := by
  show ((P.mult μ : ℤ) : ℝ) * D.mesh = _; exact (H.mult_eq μ).symm ▸ (by simp)
private theorem CubicChart.reflected_residue (H : CubicChart P m M nn τ z i C) (W : CopyTwist m nn k d eps)
    (pp : OrientedPlaquette m) (μ : Fin 4) (X : ℤ) (hX : (X : ZMod (2 * m)) = doubledBarycentre pp.1 μ) :
    (-1 : ZMod (2 * m)) ^ k μ * (doubledBarycentre ((pp.1.1 + -z, pp.1.2) : TorusPlaquette m) μ -
    2 * (M : ZMod (2 * m)) * (k μ : ZMod (2 * m))) = ((eps μ * (X - 2 * i μ - 2 * M * d μ) : ℤ) : ZMod (2 * m)) := by
  rw [doubledBarycentre_translate pp.1 z i H.site μ]; obtain ⟨t, ht⟩ := W.dvd μ
  have h0 : (2 : ZMod (2 * m)) * ((nn : ZMod (2 * m)) * (M : ZMod (2 * m))) = 0 := by
    rw [← Nat.cast_mul, ← H.m_eq]; exact_mod_cast ZMod.natCast_self (2 * m)
  rw [W.pow μ, ← hX, sub_eq_iff_eq_add.mp ht]; push_cast
  linear_combination ((eps μ : ZMod (2 * m)) * (t : ZMod (2 * m))) * h0
/-- The centre prescribed by the signed residue represents this face modulo
the physical period. Shift any one lift by that period difference. -/
private theorem CubicChart.exists_lift_of_reflected (H : CubicChart P m M nn τ z i C) (W : CopyTwist m nn k d eps)
    (pp : OrientedPlaquette m) : ∃ q : D.Plaquette, P.projFace q = τ pp ∧ ∀ μ, q.center μ =
        C μ + D.mesh * M * (d μ : ℝ) + (eps μ : ℝ) * (reflectedPoint D.mesh M k ((pp.1.1 + -z, pp.1.2) : TorusPlaquette m)) μ := by
  let y := reflectedPoint D.mesh M k ((pp.1.1 + -z, pp.1.2) : TorusPlaquette m)
  let B : InfiniteLattice.AmbientSpace := fun μ => C μ + D.mesh * M * (d μ : ℝ) + (eps μ : ℝ) * y μ
  obtain ⟨q, hq⟩ := H.maps.1 (τ pp)
  have hperiod : B - q.center ∈ D.periodGroup P.mult := by
    change _ ∈ BoxTorus.periods P.sideLengths
    rw [← BoxTorus.projection_ker, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Eq.trans ?_ ((H.faceCenter_eq pp).symm.trans ((congrArg P.faceCenter hq.symm).trans (H.maps.2 q)))
    unfold ChessboardTori.PeriodSubgroup.proj
    rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker, BoxTorus.projection_ker]
    refine (AddSubgroup.mem_pi _).mpr fun μ _ => ?_
    let X := (doubledBarycentre pp.1 μ).val; have he := H.reflected_residue W pp μ X (by simp [X])
    obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ((ZMod.coe_valMinAbs _).trans he)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-eps μ * u, ?_⟩
    rw [H.sideLengths_eq, zsmul_eq_mul, Pi.sub_apply]
    dsimp only [B,y]; simp only [reflectedPoint, PiLp.toLp_apply, ← H.centre μ]
    replace hu := congrArg (Int.cast : ℤ → ℝ) hu
    push_cast at hu ⊢; unfold X at hu
    linear_combination (D.mesh / 2) * (eps μ : ℝ) * hu -
      (D.mesh / 2) * ((doubledBarycentre pp.1 μ).val - 2 * (i μ : ℝ) - 2 * M * (d μ : ℝ)) * W.sign_mul_self μ
  let v : InfiniteLattice.LatticePoint D.mesh := ⟨_, D.periodGroup_le_gridPoints _ hperiod⟩
  refine ⟨D.shiftPlaquette q v, ((H.fibres q _).mpr ⟨v, hperiod, rfl⟩).symm.trans hq, fun μ => ?_⟩
  rw [center_shiftPlaquette]; change q.center μ + (B μ - q.center μ) = B μ; abel
private theorem CubicChart.finsum_eq_sum (H : CubicChart P m M nn τ z i C) (W : CopyTwist m nn k d eps)
    {σ : D.Plaquette → D.Plaquette} (hσ : Function.Bijective σ)
    (hb : ∀ p μ, (σ p).center μ = C μ + D.mesh * M * (d μ : ℝ) + (eps μ : ℝ) * (p.center μ - C μ))
    {h : InfiniteLattice.AmbientSpace → ℝ} {h' : EuclideanFourSpace → ℝ}
    (hsup : ∀ x, h x ≠ 0 → ∀ μ, |x μ - C μ| ≤ D.mesh * M / 2) (hh' : ∀ y, h' y = h fun μ => C μ + y μ)
    (A : D.Plaquette → ℝ) (E : TorusPlaquette m → ℝ)
    (hE : ∀ p (pp : OrientedPlaquette m), P.projFace (σ p) = τ pp → A p = E pp.1) :
    ∑ᶠ p : D.Plaquette, A p • h p.center =
      ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), reflectedWeightAbout D.mesh M z k h' p * E p := by
  classical
  -- Use one centred representative of every reflected face. On the support of
  -- the test the representative is unique, so the sum is over its image.
  let x (pp : OrientedPlaquette m) := reflectedPoint D.mesh M k ((pp.1.1 + -z, pp.1.2) : TorusPlaquette m)
  have hlift (pp : OrientedPlaquette m) : ∃ p : D.Plaquette, P.projFace (σ p) = τ pp ∧
      p.center = fun μ => C μ + x pp μ := by
    obtain ⟨q, hq, hqb⟩ := H.exists_lift_of_reflected W pp
    obtain ⟨p, rfl⟩ := hσ.2 q; refine ⟨p, hq, funext fun μ => ?_⟩
    have hval : (eps μ : ℝ) * (p.center μ - C μ) = (eps μ : ℝ) * x pp μ := add_left_cancel ((hb p μ).symm.trans (hqb μ))
    rcases W.sign μ with he | he <;> rw [he] at hval <;> push_cast at hval <;> linarith
  choose s hs hc using hlift
  have hinj : Function.Injective s := fun p q h =>
    τ.injective ((hs p).symm.trans ((congrArg (P.projFace ∘ σ) h).trans (hs q)))
  have hmem : Function.support (fun p : D.Plaquette => A p • h p.center) ⊆
      (Finset.univ.image s : Finset D.Plaquette) := fun p hp => by
    have hn : h p.center ≠ 0 := fun hz => hp (by simp [hz])
    obtain ⟨pp, hpp⟩ := τ.surjective (P.projFace (σ p))
    refine Finset.mem_image.mpr ⟨pp, Finset.mem_univ _, hσ.1 ?_⟩
    obtain ⟨v, hper, hv⟩ := (H.fibres _ _).mp ((hs pp).trans hpp)
    have hv0 : v = 0 := by
      apply Subtype.ext; funext μ; change (v : InfiniteLattice.AmbientSpace) μ = 0
      change (v : InfiniteLattice.AmbientSpace) ∈ BoxTorus.periods P.sideLengths at hper
      obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp ((AddSubgroup.mem_pi _).mp hper μ (Set.mem_univ μ))
      rw [H.sideLengths_eq, zsmul_eq_mul] at hr; by_cases hr₀ : r = 0
      · simpa [hr₀] using hr.symm
      have hbig := (TorusMetric.le_abs_intCast_mul_of_ne_zero _ hr₀).trans_eq (congrArg abs hr)
      have hvμ : (v : InfiniteLattice.AmbientSpace) μ = (eps μ : ℝ) * (p.center μ - C μ - x pp μ) := by
        have ht := center_shiftPlaquette (σ (s pp)) v μ
        simp only [← hv, hb, hc, add_sub_cancel_left] at ht; linarith
      rw [hvμ, abs_mul, show |(eps μ : ℝ)| = 1 by rcases W.sign μ with h|h <;> simp [h], one_mul] at hbig
      have hM : M < m := by
        have := (Nat.mul_le_mul_right M H.two_le).trans_eq H.m_eq.symm
        have := H.M_pos; omega
      have ha := D.mesh_pos
      have hsmall : |x pp μ| ≤ D.mesh / 2 * m := by
        simp only [x, reflectedPoint, PiLp.toLp_apply]; rw [abs_mul, abs_of_pos (by positivity : 0 < D.mesh / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h (u : ZMod (2 * m)) : |u.valMinAbs| ≤ (m : ℤ) := by
          rw [← Int.natCast_natAbs]
          have := ZMod.natAbs_valMinAbs_le u; omega
        exact_mod_cast h _
      linarith only [hbig.trans (abs_sub _ _), hsmall, hsup _ hn μ, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hM) ha]
    rw [hv, hv0]; simp [ChessboardTori.ChessboardSetup.shiftPlaquette]
  rw [finsum_eq_sum_of_support_subset _ hmem, Finset.sum_image hinj.injOn,
    Finset.sum_subtype (plaquettesIn (Finset.univ : Finset (TorusSite m)))
      (p := fun p => p.2.1 < p.2.2) (fun p => by simp [plaquettesIn])]
  refine Finset.sum_congr rfl fun pp _ => ?_
  rw [hc, ← hh', hE _ _ (hs pp), smul_eq_mul, mul_comm]; rfl
end CubicChartSection
private theorem neg_one_pow_eq_of_dvd {N nn : ℕ} (hnn : Even nn) {d : ℤ} {k : ℕ} (h : (nn : ℤ) ∣ d - k) :
    (-1 : ZMod N) ^ k = (((if Even d then 1 else -1 : ℤ)) : ZMod N) := by
  have hpar := Int.even_sub.mp (((Int.even_natCast nn).mpr hnn).trans_dvd h : Even (d - k))
  simp only [neg_one_pow_eq_ite, hpar, Int.even_natCast]
  split <;> simp
open ClusterExpansionOfAStep RenormalizationStepParameters WeightedResponses ResponseInTheExpansion TestFunctions TorusFields
open scoped Fin.CommRing in
private theorem prod_indexBox_eq_prod_residues {c : ℕ} [NeZero c] (origin : Fin 4 → ℤ) (n : ChessboardTori.EvenIndexVector)
    (hcoord : ∀ μ, n.coord μ = (c : ℤ)) (G : (Fin 4 → ℤ) → ℂ) (H : (Fin 4 → Fin c) → ℂ)
    (hGH : ∀ k ∈ n.indexBox, ∀ k' : Fin 4 → Fin c, (∀ μ, (c : ℤ) ∣ k μ - origin μ - ((k' μ : ℕ) : ℤ)) → G k = H k') :
    ∏ k ∈ n.indexBox, G k = ∏ k', H k' := by
  let φ (k : Fin 4 → ℤ) (μ : Fin 4) : Fin c := ((k μ - origin μ : ℤ) : Fin c)
  let ψ (j : Fin 4 → Fin c) (μ : Fin 4) : ℤ := (j μ + (origin μ : Fin c)).val
  have hmem (k) : k ∈ n.indexBox ↔ ∀ μ, 0 ≤ k μ ∧ k μ < c := by
    simp [ChessboardTori.EvenIndexVector.indexBox, Fintype.mem_piFinset, hcoord]
  refine Finset.prod_nbij' φ ψ (fun _ _ => Finset.mem_univ _) (fun j _ => ?_) ?_ ?_ (fun k hk => ?_)
  · exact (hmem _).mpr fun μ => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (j μ + (origin μ : Fin c)).isLt⟩
  · intro k hk; funext μ; obtain ⟨ha, hb⟩ := (hmem k).mp hk μ
    dsimp only [ψ, φ]
    rw [Int.cast_sub, sub_add_cancel, Fin.val_intCast, Int.emod_eq_of_lt ha hb, Int.toNat_of_nonneg ha]
  · intro j _; funext μ
    dsimp only [φ, ψ]; rw [Int.cast_sub, Int.cast_natCast, Fin.cast_val_eq_self, add_sub_cancel_right]
  · refine hGH k hk (φ k) fun μ => ?_; dsimp only [φ]
    rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne c))]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)
/-- Compute each centered tile directly in the common cubic chart. -/
theorem tiledMeanEqReflectedMean (hLP : GibbsAtFixedSpacing.SymmetriesTransportLinksSupportsAndPlaquettes)
    (hG : ChessboardTori.ReflectionGroupCoordinates.Statement)
    (hQ : ChessboardTori.ProjOnEdgesAndFaces.Statement) : tiledMeanEqReflectedMeanStatement := by
  intro L _ D c κ j h e z hDL hκ hsup hz; subst hDL
  obtain ⟨hcar, hsame, hext⟩ := hQ D (ReflectedCopies.gridPeriods c.grid (ReflectedCopies.cubicCounts D j))
  have hk : (c.grid.q + ((D.K : ℕ) : ℤ)).toNat = κ := by omega
  have hs (μ) : (ReflectedCopies.gridPeriods c.grid (ReflectedCopies.cubicCounts D j)).mult μ =
      ((twoCellSide D.L j 0 * D.L ^ κ : ℕ) : ℤ) := by
    show (2 * (D.L : ℤ) ^ j) * ((D.L : ℤ) ^ (c.grid.q + ((D.K : ℕ) : ℤ)).toNat) = _
    rw [hk]; simp [twoCellSide]
  obtain ⟨Ψ, τ, hmp, hact, hpl⟩ := cubicPeriodFieldsStatement_holds D _ (twoCellSide D.L j 0 * D.L ^ κ) hs
  choose i hi1 hi2 using hz
  have hMpos : 0 < D.L ^ κ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hside : c.grid.cellSide = D.mesh * ((D.L ^ κ : ℕ) : ℝ) := by
    rw [c.grid.cellSide_eq, ChessboardTori.ReflectionGrid.cellRatio, hk]; push_cast; ring
  have hsup' (x) (hx : h x ≠ 0) (μ) : |x μ - (c.grid.origin μ + c.grid.cellSide * (c.index μ : ℝ) + c.grid.cellSide / 2)| ≤
      D.mesh * ((D.L ^ κ : ℕ) : ℝ) / 2 := by
    have h2 := (interior_subset (hsup x hx)) μ; rw [← hside, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hcoord (μ) : (ReflectedCopies.cubicCounts D j).coord μ = ((twoCellSide D.L j 0 : ℕ) : ℤ) := by
    show 2 * (D.L : ℤ) ^ j = _; simp [twoCellSide]
  have hcurv (w : PlaquetteWeight (twoCellSide D.L j 0 * D.L ^ κ)) : Continuous (curvatureObservable w) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaquetteEnergy p.1 p.2.1 p.2.2)
  let G := fun W : TorusField (twoCellSide D.L j 0 * D.L ^ κ) =>
    ∏ k : Fin 4 → Fin (twoCellSide D.L j 0),
      (curvatureObservable (reflectedWeightAbout D.mesh (D.L ^ κ) z (fun μ => (k μ : ℕ)) (recentredAt c h)) W - e)
  let w := fun W : TorusField (twoCellSide D.L j 0 * D.L ^ κ) => Real.exp (-D.β * wilsonAction Finset.univ W)
  have hf : Continuous G := continuous_finsetProd _ fun k _ => (hcurv _).sub continuous_const
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonAction _))
  have hprod (U) : ∏ k ∈ (ReflectedCopies.cubicCounts D j).indexBox,
    c.grid.transportTo c.cell (c.grid.cell k) (ReflectedCopies.centredSmeared D h e)
    ((ReflectedCopies.gridPeriods c.grid (ReflectedCopies.cubicCounts D j)).liftGaugeField U) = (G (Ψ U) : ℂ) := by
    have H : CubicChart _ (twoCellSide D.L j 0 * D.L ^ κ) (D.L ^ κ) (twoCellSide D.L j 0) τ z i
        (fun μ => c.grid.origin μ + c.grid.cellSide * (c.index μ : ℝ) + c.grid.cellSide / 2) :=
      { mult_eq := hs
        m_eq := rfl
        two_le := by
          have hL : 0 < D.L ^ j := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne _))
          simp only [twoCellSide, Nat.sub_zero]; omega
        M_pos := hMpos
        site := hi1
        centre := hi2
        faceCenter_eq := fun p => (hpl U p).2
        maps := hcar
        fibres := hsame }
    unfold G; rw [Complex.ofReal_prod]
    refine prod_indexBox_eq_prod_residues c.index _ hcoord _ _ fun k _ k' hk => ?_
    have W : CopyTwist (twoCellSide D.L j 0 * D.L ^ κ) (twoCellSide D.L j 0) (fun μ => (k' μ : ℕ)) (fun μ => k μ - c.index μ)
        (fun μ => if Even (k μ - c.index μ) then 1 else -1) :=
      { dvd := hk
        sign := fun μ => by split <;> simp
        pow := fun μ => neg_one_pow_eq_of_dvd (even_two_mul _) (hk μ) }
    let r := c.grid.toLatticeSym (c.grid.mover c.cell (c.grid.cell k))
    obtain ⟨-, hbij, -, hactn, hbar⟩ := hLP D.mesh D.mesh_pos r
    have hb (p : D.Plaquette) (μ : Fin 4) :
        (r.plaquetteMap p).center μ = (c.grid.origin μ + c.grid.cellSide * (c.index μ : ℝ) + c.grid.cellSide / 2) +
            D.mesh * ((D.L ^ κ : ℕ) : ℝ) * ((k μ - c.index μ : ℤ) : ℝ) +
            ((if Even (k μ - c.index μ) then 1 else -1 : ℤ) : ℝ) *
              (p.center μ - (c.grid.origin μ + c.grid.cellSide * (c.index μ : ℝ) + c.grid.cellSide / 2)) := by
      rw [hbar p, ← hside]; exact mover_cell_apply c.grid (hG D c.grid) c.index k p.center μ
    have he := H.finsum_eq_sum W hbij hb (h := h) (h' := recentredAt c h) hsup' (fun _ => rfl)
      (fun p => InfiniteLattice.faceEnergy ((c.grid.toLatticeSym (c.grid.mover c.cell (c.grid.cell k))).pullbackField
          ((ReflectedCopies.gridPeriods c.grid (ReflectedCopies.cubicCounts D j)).liftGaugeField U)) p)
      (plaquetteEnergyOf (Ψ U))
      (fun p pp hpp => (congrFun (hactn p) _).trans ((hext.2 U _).trans ((congrArg ((ReflectedCopies.gridPeriods c.grid
          (ReflectedCopies.cubicCounts D j)).faceEnergy U) hpp).trans (hpl U pp).1)))
    show Conventions.signedConj _ (((InfiniteLattice.smearedEnergy h
      ((c.grid.toLatticeSym (c.grid.mover c.cell (c.grid.cell k))).pullbackField
        ((ReflectedCopies.gridPeriods c.grid (ReflectedCopies.cubicCounts D j)).liftGaugeField U)) : ℝ) : ℂ) -
        (e : ℂ)) = _
    rw [← Complex.ofReal_sub]; simp only [Conventions.signedConj, Complex.conj_ofReal, ite_self]
    exact congrArg (fun r : ℝ => ((r - e : ℝ) : ℂ)) he
  let μ := fieldHaar (twoCellSide D.L j 0 * D.L ^ κ)
  have hmean : reflectedProductMean D.β D.mesh (D.L ^ κ) (twoCellSide D.L j 0) z (recentredAt c h) e =
      (∫ W, G W * w W ∂μ) / ∫ W, w W ∂μ := by
    have hZ0 : 0 ≤ ∫ W, w W ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
    unfold reflectedProductMean wilsonLaw
    rw [integral_withDensity_eq_integral_toReal_smul (hw.measurable.div_const _).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (.of_forall fun W => ?_); show _ • _ = _
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ0), smul_eq_mul]; ring
  -- Pull the weighted product and its normalizing factor through the same map.
  unfold ReflectedCopies.tiledMean ReflectedCopies.tiledIntegral ReflectedCopies.torusPartition
  rw [hmean, Complex.ofReal_div]; unfold μ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (f := fun W => G W * w W)
    (hf.mul hw).aestronglyMeasurable, integral_map hmp.measurable.aemeasurable hw.aestronglyMeasurable]
  simp only [hprod, hact, w, ← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
end YangMills.Construction.SmallTorusCopies
