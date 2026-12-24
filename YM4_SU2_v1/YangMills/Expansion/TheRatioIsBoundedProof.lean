import YangMills.Polymers.Fields.QuaternionWilsonPushforward
import YangMills.Expansion.Correlations.ConfigurationsOfACubicPeriodGroupProof
import YangMills.Polymers.States.DominationOnTheLeastTorusProof
import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Polymers.Chessboard.BoundsOnWilsonsMass
import YangMills.Response.States.ProductsOfMarksAtOneLevelProof
import YangMills.Gibbs.Chessboard.MirrorGridEstimates
namespace YangMills.Construction.ReflectedCopies
open MeasureTheory ChessboardTori
theorem torusPartition_eq_wilsonPartition : ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    g.HasAdmissibleSide → ∀ (j m : ℕ) [NeZero m], (m : ℤ) = (cubicCounts D j).coord 0 * g.cellRatio →
    torusPartition g (cubicCounts D j) = ClusterExpansionOfAStep.wilsonPartition D.β m := by
  intro D g _ j m _ hm; let P := gridPeriods g (cubicCounts D j)
  have hmult (μ) : P.mult μ = (m : ℤ) := hm.symm ▸ (by rfl)
  obtain ⟨Ψ, _, hΨ, haction, -⟩ := SmallTorusCopies.cubicPeriodFieldsStatement_holds D P m hmult
  rw [ClusterExpansionOfAStep.wilsonPartition, ← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable
    (QuaternionWilson.continuous_wilsonWeight (n := m) D.β).aestronglyMeasurable]
  unfold torusPartition
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change Real.exp (-D.β * P.wilsonAction U) = TorusLumps.wilsonWeight D.β m (Ψ U)
    rw [haction, TorusLumps.wilsonWeight, dite_eq_right (NeZero.ne m)])
variable {D : ChessboardSetup}
private theorem torusPartition_pos (g : ReflectionGrid D) (hg : g.HasAdmissibleSide) (j : ℕ) :
    0 < torusPartition g (cubicCounts D j) := by
  let n := (cubicCounts D j).coord 0 * g.cellRatio
  have hn : 4 ≤ n := (gridPeriods g (cubicCounts D j)).four_le_mult 0
  have : NeZero n.toNat := ⟨by omega⟩
  rw [torusPartition_eq_wilsonPartition D g hg j n.toNat (Int.toNat_of_nonneg (by omega)), ClusterExpansionOfAStep.wilsonPartition]
  exact QuaternionWilson.integral_wilsonWeight_pos D.β
theorem chessboardNormBoundedByMinimalTorus_of_tiledIntegralFalls (h : TiledIntegralFallsWithPeriods) :
    ChessboardNormBoundedByMinimalTorus := fun D g hg j => by
  have hN : 0 < (cellCount (cubicCounts D j) : ℝ) := by
    rw [_root_.YangMills.Construction.LawInAState.LeastTorusDomination.cellCount_cubicCounts D j]
    positivity [(lt_of_lt_of_le (by norm_num) D.isAdmissible.2 : 0 < D.L)]
  have hscale : 1 / 16 * (cellCount (cubicCounts D j) : ℝ) = (((D.L ^ j) ^ 4 : ℕ) : ℝ) := by
    rw [_root_.YangMills.Construction.LawInAState.LeastTorusDomination.cellCount_cubicCounts D j]
    push_cast; ring
  have hz := torusPartition_pos g hg j
  have hw : 0 < torusPartition g (minimalCounts D) := torusPartition_pos g hg 0
  have hfall (S) (hS : S ∈ g.cellSet) (F) (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
      ‖tiledIntegral g (cubicCounts D j) S F‖ ^ (1 / (cellCount (cubicCounts D j) : ℝ)) ≤
        ‖tiledIntegral g (minimalCounts D) S F‖ ^ (1 / 16 : ℝ) := by
    obtain ⟨hi, h0, hle⟩ := h D g hg S hS F hF j
    obtain ⟨hi', h0', -⟩ := h D g hg S hS F hF 0
    rw [← FamilyChessboardBound.re_eq_norm_of_im_eq_zero _ hi h0,
      ← FamilyChessboardBound.re_eq_norm_of_im_eq_zero _ hi' h0']
    rw [one_div, Real.rpow_inv_le_iff_of_pos h0 (Real.rpow_nonneg h0' _) hN,
      ← Real.rpow_mul h0', hscale, Real.rpow_natCast]
    exact hle
  refine ⟨?_, @fun S hS F hF => ?_⟩
  · have hle := hfall (g.cell 0) ⟨0, rfl⟩ _ (ChessboardEstimateAndSubadditivity.one_mem_cellObservables _)
    rw [LawInAState.LeastTorusDomination.tiledIntegral_const_one,
      LawInAState.LeastTorusDomination.tiledIntegral_const_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hz.le, Real.norm_of_nonneg hw.le] at hle
    rwa [torusPartitionRatio, le_div_iff₀ (Real.rpow_pos_of_pos hz _), one_mul]
  · rw [tiledMean, tiledMean, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hz.le, Real.norm_of_nonneg hw.le, torusPartitionRatio, Real.div_rpow (norm_nonneg _) hz.le,
      Real.div_rpow (norm_nonneg _) hw.le, div_mul_div_cancel₀' (Real.rpow_pos_of_pos hw _).ne']
    exact div_le_div_of_nonneg_right (hfall S hS F hF) (Real.rpow_nonneg hz.le _)
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies
open ChessboardTori TorusLumps ClusterExpansionOfAStep WeightedResponses
noncomputable def levelMesh (D : ChessboardSetup) (t : ℕ) : ℝ := (D.L : ℝ) ^ ((t : ℤ) - ((D.K : ℕ) : ℤ))
def RadiusCoversScale (ℓ : TorusLumps.StepParameters) (D : ChessboardSetup) (c ϱ : ℝ) (t : ℕ) : Prop :=
  c * (TorusLumps.clusterRange (TorusLumps.couplingFlow ℓ D.β t).1 : ℝ) ≤ ϱ / levelMesh D t
private def wilsonPartitionBoundsAt (C : ℝ) : Prop := ∀ β : ℝ, 1 ≤ β → ∀ (n : ℕ) [NeZero n], 0 < wilsonPartition β n ∧
    wilsonPartition β n ≤ 1 ∧ -((C + 6 * Real.log β) * (n : ℝ) ^ 4) ≤ Real.log (wilsonPartition β n)
private theorem log_mul_pow_le_of_le_rpow {K A x m : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) (hm0 : 0 ≤ m)
    (hm : m ≤ A * x ^ ((1 : ℝ) / 100)) : K * (1 + Real.log x) * m ^ 4 ≤ K * 101 * A ^ 4 * x ^ ((1 : ℝ) / 20) := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ ((1 : ℝ) / 100) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have h1 : 1 + Real.log x ≤ 101 * u := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 100)
    rw [← hu] at h; linarith
  have hx20 : x ^ ((1 : ℝ) / 20) = u ^ 5 := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h2 : m ^ 4 ≤ (A * u) ^ 4 := pow_le_pow_left₀ hm0 hm 4
  calc K * (1 + Real.log x) * m ^ 4 ≤ K * (101 * u) * (A * u) ^ 4 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 (by positivity) (by positivity)
    _ = K * 101 * A ^ 4 * x ^ ((1 : ℝ) / 20) := by rw [hx20]; ring
private theorem rpow_twentieth_le_of_le {C x p : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) (hp : 0 ≤ p) (h : x ≤ C * (1 + p)) :
    x ^ ((1 : ℝ) / 20) ≤ C ^ ((1 : ℝ) / 20) * (1 + p ^ ((1 : ℝ) / 20)) := by
  refine (Real.rpow_le_rpow (zero_le_one.trans hx) h (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans ?_
  rw [Real.mul_rpow hC (by positivity)]; apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC _)
  simpa using Real.rpow_add_le_add_rpow (zero_le_one' ℝ) hp (by norm_num : (0 : ℝ) ≤ 1 / 20)
    (by norm_num : (1 : ℝ) / 20 ≤ 1)
private theorem one_le_side_pow_add_logPos {L : ℝ} (hL : 3 ≤ L) (q : ℤ) :
    1 ≤ (L ^ q) ^ 4 + TorusBound.logPos (1 / L ^ q) ^ ((1 : ℝ) / 20) := by
  have hL1 : 1 ≤ L := by linarith
  rcases le_or_gt 0 q with hq | hq
  · exact (one_le_pow₀ (one_le_zpow₀ hL1 hq)).trans (le_add_of_nonneg_right (Real.rpow_nonneg (le_max_right _ _) _))
  · have hside : L ≤ 1 / L ^ q := by
      rw [one_div, ← zpow_neg]; simpa using zpow_le_zpow_right₀ hL1 (show (1 : ℤ) ≤ -q by omega)
    have hlog : 1 ≤ Real.log (1 / L ^ q) := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
    have hp : 1 ≤ TorusBound.logPos (1 / L ^ q) := hlog.trans (le_max_left _ _)
    exact (Real.one_le_rpow hp (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans (le_add_of_nonneg_left (by positivity))
private theorem rpow_div_rpow_le_exp {Z₂ Zb N E : ℝ} (h₂ : 0 < Z₂) (hb : 0 < Zb) (hN : 0 < N)
    (h : Z₂ ^ (N / 16) ≤ Real.exp (E * N) * Zb) : Z₂ ^ (1 / 16 : ℝ) / Zb ^ (1 / N) ≤ Real.exp E := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h₂.le _) h (by positivity : 0 ≤ 1 / N)
  rw [← Real.rpow_mul h₂.le, Real.mul_rpow (Real.exp_pos _).le hb.le, ← Real.exp_mul] at h1
  have e1 : N / 16 * (1 / N) = 1 / 16 := by field_simp
  have e2 : E * N * (1 / N) = E := by field_simp
  rw [e1, e2] at h1; rwa [div_le_iff₀ (Real.rpow_pos_of_pos hb _)]
/-- Use the same side lengths for the direct Wilson estimate at level zero and
the partition-power estimate at a covered level.  In either case, the small
torus has two cells in each direction and the large torus has 2 L^j. -/
private theorem torusPartitionRatio_le_at_scale {ℓ : StepParameters} (hfit : ℓ.Admissible)
    {Cw C₁ c : ℝ} (hW : wilsonPartitionBoundsAt Cw) (hpow : FreeEnergies.partitionPowerBoundAt ℓ C₁)
    (hc1 : 1 ≤ c) (hcL : ((ℓ.side * ℓ.n₀ : ℕ) : ℝ) ≤ c)
    (D : ChessboardSetup) (hDL : D.L = ℓ.side) (hβ : 1 ≤ D.β) {s : ℕ}
    (hr : FreeEnergies.CouplingsAboveFloor ℓ D.β s) (g : ReflectionGrid D) (hg : g.HasAdmissibleSide) (j : ℕ)
    (hs : s ≠ 0 → RadiusCoversScale ℓ D c g.cellSide s) : torusPartitionRatio g j ≤ Real.exp (max C₁ (|Cw| + 6) *
      (1 + Real.log (flowCoupling ℓ D.β s)) * (g.cellSide / levelMesh D s) ^ 4) := by
  let e := g.q + ((D.K : ℕ) : ℤ) - (s : ℤ)
  have hL : (1 : ℝ) < ℓ.side := hDL ▸ D.one_lt_factor
  have heq : g.cellSide / levelMesh D s = (ℓ.side : ℝ) ^ e := by
    rw [ReflectionGrid.cellSide, levelMesh, hDL, ← zpow_sub₀ (by positivity)]; congr 1
    unfold e; ring
  let x := flowCoupling ℓ D.β s
  have hx : 1 ≤ x := hfit.y₁_ge.trans (hr s le_rfl)
  have hr1 : (1 : ℝ) ≤ clusterRange x := (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans (Nat.le_ceil _)
  have hc (h : s ≠ 0) : c * (clusterRange x : ℝ) ≤ (ℓ.side : ℝ) ^ e := (hs h).trans_eq heq
  have hcm (h : s ≠ 0) := (le_mul_of_one_le_right (zero_le_one.trans hc1) hr1).trans (hc h)
  have he : 1 ≤ e := by
    by_cases h : s = 0
    · unfold e
      have := g.one_sub_K_le_q; omega
    apply (zpow_le_zpow_iff_right₀ hL).mp
    rw [zpow_one]; refine le_trans ?_ (hcL.trans (hcm h))
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by have := hfit.n₀_ge; omega))
  obtain ⟨u, hu⟩ : ∃ u : ℕ, e = u := ⟨e.toNat, by omega⟩
  have ht : (g.q + ((D.K : ℕ) : ℤ)).toNat = u + s := by unfold e at hu; omega
  have hL0 := NeZero.pos ℓ.side
  let n := 2 * ℓ.side ^ u; let m := n * ℓ.side ^ j
  have side : (ℓ.side : ℝ) ^ e = (ℓ.side : ℝ) ^ u := by rw [hu, zpow_natCast]
  have h₂ : torusPartition g (minimalCounts D) = FreeEnergies.torusPartition ℓ D.β s n := by
    apply torusPartition_eq_wilsonPartition D g hg 0
    rw [fineSide_eq, ReflectionGrid.cellRatio, ht, hDL]; simp [cubicCounts, n, pow_add, mul_assoc]
  have hb : torusPartition g (cubicCounts D j) = FreeEnergies.torusPartition ℓ D.β s m := by
    apply torusPartition_eq_wilsonPartition D g hg j; rw [fineSide_eq, ReflectionGrid.cellRatio, ht, hDL]
    simp [cubicCounts, m, n, pow_add, hDL]; ring
  obtain ⟨p₂, hZ₂, -⟩ := hW D.β hβ (fineSide ℓ.side s n)
  obtain ⟨pb, -, hlow⟩ := hW D.β hβ (fineSide ℓ.side s m)
  rw [torusPartitionRatio, h₂, hb, LawInAState.LeastTorusDomination.cellCount_cubicCounts, heq, side, hDL]
  refine rpow_div_rpow_le_exp p₂ pb (by positivity) ?_
  have hratio : (m : ℝ) ^ 4 / (n : ℝ) ^ 4 = (2 * (ℓ.side : ℝ) ^ j) ^ 4 / 16 := by
    simp only [m, Nat.cast_mul, Nat.cast_pow]
    have hn : (n : ℝ) ≠ 0 := by unfold n; positivity
    field_simp; ring
  have hvol : ((ℓ.side : ℝ) ^ u) ^ 4 * (2 * (ℓ.side : ℝ) ^ j) ^ 4 = (m : ℝ) ^ 4 := by
    simp only [m, n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [← hratio, mul_assoc _ (_ ^ 4), hvol]; by_cases h : s = 0
  · refine (Real.rpow_le_one p₂.le hZ₂ (by positivity)).trans ?_; unfold FreeEnergies.torusPartition
    rw [← Real.log_le_log_iff one_pos (mul_pos (Real.exp_pos _) pb),
      Real.log_one, Real.log_mul (Real.exp_pos _).ne' pb.ne', Real.log_exp]
    have he₀ : flowCoupling ℓ D.β s = D.β := congrArg (flowCoupling ℓ D.β) h; rw [he₀]
    have hCK : Cw + 6 * Real.log D.β ≤ max C₁ (|Cw| + 6) * (1 + Real.log D.β) := by
      nlinarith [Real.log_nonneg hβ, le_abs_self Cw, abs_nonneg Cw, le_max_right C₁ (|Cw| + 6)]
    subst s; change -((Cw + 6 * Real.log D.β) * (m : ℝ) ^ 4) ≤ _ at hlow
    linarith only [hlow, mul_le_mul_of_nonneg_right hCK (show 0 ≤ (m : ℝ) ^ 4 by positivity)]
  · have hbig : ℓ.side * ℓ.n₀ ≤ ℓ.side ^ u := by exact_mod_cast (hcL.trans (hcm h)).trans_eq side
    have hgap : clusterRange x ≤ ℓ.side ^ u := by
      exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg _) hc1).trans (hc h)).trans_eq side
    have hp : 0 < ℓ.side ^ u := by positivity
    have hn : IsBlockTorusSide ℓ n := ⟨Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) 2, by unfold n; omega⟩
    have hnm : n ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    have hm : IsBlockTorusSide ℓ m := ⟨dvd_mul_of_dvd_left hn.1 _, hn.2.trans hnm⟩
    refine (hpow D.β s hr n m hn hm hnm (by change clusterRange x + 1 ≤ n; unfold n; omega)).trans ?_
    have hx0 := Real.log_nonneg hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg one_pos.le hx0)) (by positivity))) pb.le
private theorem levelMesh_pos' (D : ChessboardSetup) (t : ℕ) : 0 < levelMesh D t :=
  zpow_pos (by linarith [D.one_lt_factor]) _
private theorem levelMesh_succ' (D : ChessboardSetup) (t : ℕ) : levelMesh D (t + 1) = (D.L : ℝ) * levelMesh D t := by
  have hL0 : (D.L : ℝ) ≠ 0 := by linarith [D.one_lt_factor]
  unfold levelMesh
  rw [show ((t + 1 : ℕ) : ℤ) - ((D.K : ℕ) : ℤ) = ((t : ℤ) - ((D.K : ℕ) : ℤ)) + 1 by push_cast; ring,
    zpow_add_one₀ hL0]
  ring
private theorem exists_torusRatioBound_of_params {ℓ : StepParameters} (hS : FreeEnergies.ExpansionHolds ℓ)
    (hfit : ℓ.Admissible) {Cw C₁ : ℝ} (hW : wilsonPartitionBoundsAt Cw) (hC₁ : 0 ≤ C₁)
    (hpow : FreeEnergies.partitionPowerBoundAt ℓ C₁) (Ξ : ℝ) : ∃ b₁ : ℝ, 0 ≤ b₁ ∧
    ∀ D : ChessboardSetup, IsAdmissibleSetup ℓ Ξ D → TorusRatioBound D b₁ := by
  let c : ℝ := (ℓ.side * ℓ.n₀ : ℕ)
  have hc1 : 1 ≤ c := by
    have hp : 1 ≤ ℓ.side * ℓ.n₀ := Nat.mul_pos (NeZero.pos _) (by have := hfit.n₀_ge; omega)
    unfold c; exact_mod_cast hp
  obtain ⟨C₇, hC₇, hcoup⟩ := RadiusBound.coupling_bound ℓ Ξ c hfit hc1
  let A := (ℓ.side : ℝ) * c * 2
  let K₀ := max C₁ (|Cw| + 6)
  have hK₀ : 0 ≤ K₀ := hC₁.trans (le_max_left _ _)
  let Q := K₀ * 101 * A ^ 4 * C₇ ^ ((1 : ℝ) / 20)
  have hQ : 0 ≤ Q := mul_nonneg (by positivity : 0 ≤ K₀ * 101 * A ^ 4) (Real.rpow_nonneg hC₇ _)
  have hlogΞ : 0 ≤ Real.log (max Ξ 1) := Real.log_nonneg (le_max_right _ _)
  let W := K₀ * (1 + Real.log (max Ξ 1))
  have hW0 : 0 ≤ W := mul_nonneg hK₀ (add_nonneg one_pos.le hlogΞ)
  refine ⟨W + 2 * Q, by linarith, fun D hD g hg j => ?_⟩
  obtain ⟨hDL, hfloor, hceil⟩ := id hD
  have hL3 : (3 : ℝ) ≤ D.L := by exact_mod_cast (le_trans (by norm_num) D.isAdmissible.2 : 3 ≤ D.L)
  have hβ : 1 ≤ D.β := hfit.y₁_ge.trans (hfloor 0 (Nat.zero_le _))
  have hside : 0 < g.cellSide := zpow_pos (by linarith) _
  let p := TorusBound.logPos (1 / g.cellSide); have hp0 : 0 ≤ p := le_max_right _ _
  have hp20 : 0 ≤ p ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hp0 _
  have hl0 : 0 ≤ g.cellSide ^ 4 := by positivity
  have hone : 1 ≤ g.cellSide ^ 4 + p ^ ((1 : ℝ) / 20) := one_le_side_pow_add_logPos hL3 g.q
  have hstep := SmallTorusCopies.couplingFlow_step_of_floor (K := (D.K : ℕ)) hS.returns_at
    (hS.wilson_expansion D.β) (fun t ht => hfloor t ht)
  obtain ⟨hcl, hcu⟩ := hcoup D.β D.K hfloor hceil hstep g.cellSide hside
  classical
  -- If no scale is covered, findGreatest returns zero. Use the Wilson estimate
  -- there, then continue with the very same bound at the next scale.
  let P := RadiusCoversScale ℓ D c g.cellSide; let s := Nat.findGreatest P (D.K : ℕ)
  have hsK : s ≤ (D.K : ℕ) := Nat.findGreatest_le (P := P) _
  have hnext (hlt : s < (D.K : ℕ)) : ¬ P (s + 1) :=
    Nat.findGreatest_is_greatest (P := P) (n := (D.K : ℕ)) (Nat.lt_succ_self s) hlt
  let x := flowCoupling ℓ D.β s; let m := g.cellSide / levelMesh D s
  have hx1 : 1 ≤ x := hfit.y₁_ge.trans (hfloor s hsK)
  have hm0 : 0 ≤ m := (div_pos hside (levelMesh_pos' D s)).le
  have hunc (hlt : s < (D.K : ℕ)) : ¬ RadiusBound.Covers ℓ D.β D.K c g.cellSide (s + 1) :=
    fun hc => hnext hlt (by
      unfold P RadiusCoversScale; rw [le_div_iff₀ (levelMesh_pos' D _), levelMesh, hDL]
      exact hc)
  suffices h : torusPartitionRatio g j ≤ Real.exp (K₀ * (1 + Real.log x) * m ^ 4) by
    refine h.trans (Real.exp_le_exp.mpr ?_); rcases hsK.lt_or_eq with hlt | heq
    · -- The last covered coupling and its uncovered successor have a common bound.
      let X := C₇ * (1 + p)
      have hxX : x ≤ X := hcl s hsK hunc
      have hx' := hfit.y₁_ge.trans (hfloor (s + 1) hlt)
      have hrn : (clusterRange (couplingFlow ℓ D.β (s + 1)).1 : ℝ) ≤ 2 * X ^ ((1 : ℝ) / 100) :=
        (clusterRange_le_two_mul_rpow_hundredth hx').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans hx') (hcu _ hlt (hunc hlt)) (by norm_num)) (by norm_num))
      have hm : m ≤ A * X ^ ((1 : ℝ) / 100) := by
        have hm' := (not_le.mp (hnext hlt)).le.trans (mul_le_mul_of_nonneg_left hrn (zero_le_one.trans hc1))
        rw [levelMesh_succ', hDL, mul_comm (ℓ.side : ℝ), ← div_div] at hm'
        have hpos : (0 : ℝ) < ℓ.side := by rw [← hDL]; linarith only [hL3]
        exact ((div_le_iff₀ hpos).mp hm').trans_eq (by unfold A; ring)
      have hlog := Real.log_le_log (zero_lt_one.trans_le hx1) hxX
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hK₀)
        (pow_nonneg hm0 4)).trans ((log_mul_pow_le_of_le_rpow hK₀ (hx1.trans hxX) hm0 hm).trans ?_)
      have ht := mul_le_mul_of_nonneg_left (rpow_twentieth_le_of_le hC₇ (hx1.trans hxX) hp0 le_rfl)
        (by positivity : 0 ≤ K₀ * 101 * A ^ 4)
      rw [← mul_assoc _ (C₇ ^ ((1 : ℝ) / 20))] at ht
      change _ ≤ Q * (1 + p ^ ((1 : ℝ) / 20)) at ht; refine ht.trans ?_
      linarith only [mul_nonneg hQ hl0, mul_nonneg hQ hp20,
        mul_nonneg hW0 hl0, mul_nonneg hW0 hp20, mul_le_mul_of_nonneg_left hone hQ]
    · have hxΞ : x ≤ Ξ := by unfold x; rwa [heq]
      have hlogle := Real.log_le_log (zero_lt_one.trans_le hx1) (hxΞ.trans (le_max_left Ξ 1))
      have hmside : m = g.cellSide := by simp [m, heq, levelMesh]
      refine hmside.symm ▸ le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hl0) (by positivity)
      exact (mul_le_mul_of_nonneg_left (add_le_add_right hlogle 1) hK₀).trans (le_add_of_nonneg_right (by positivity))
  exact torusPartitionRatio_le_at_scale hfit hW hpow hc1 le_rfl D hDL hβ (fun t ht => hfloor t (ht.trans hsK)) g hg j
    (fun hs => Nat.findGreatest_of_ne_zero (P := P) (n := (D.K : ℕ)) rfl hs)
theorem torusRatioBoundedStatement_holds (hP : FreeEnergies.partitionPowerBound)
    (hW : WilsonPartitionBounds) : TorusRatioBoundedStatement := by
  obtain ⟨⟨rt₀, hrt, hP⟩, ⟨Cw, hW⟩⟩ := hP, hW; refine ⟨rt₀, hrt, fun T hT hcs hr => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hP T hT hcs hr; refine ⟨max y₀ T.floorMin, fun y hy hS Ξ => ?_⟩
  obtain ⟨C₁, hC₁, hpow⟩ := hy₀ y ((le_max_left _ _).trans hy) hS
  exact exists_torusRatioBound_of_params hS (hT.fits y ((le_max_right _ _).trans hy)) hW hC₁ hpow Ξ
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies
open MeasureTheory Set ChessboardTori
namespace TiledMeanProof
variable {D : ChessboardSetup}
theorem periodSubgroup_ext (P Q : PeriodSubgroup D) (h : P.mult = Q.mult) : P = Q := by
  obtain ⟨s, _⟩ := P; obtain ⟨s', _⟩ := Q
  obtain rfl : s = s' := h; rfl
end TiledMeanProof
theorem tiledMeanIsPeriodicExpectation_of (hG : MirrorGridsAllSides.MirrorGridFacts) :
    TiledMeanIsPeriodicExpectation := fun D g hg S hS F hF m' j hj => by
  have hs := g.cellSide_pos
  have hfit : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L m' := by
    rw [hj]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ D.one_lt_factor.le)) hs.le
  have hacross : (g.withExponent m').cellsAcross = 2 * (D.L : ℝ) ^ j := by
    show PeriodicLattice.torusSide D.L m' / g.cellSide = _; rw [hj, mul_div_cancel_right₀ _ hs.ne']
  have hc (μ : Fin 4) : ((cubicCounts D j).coord μ : ℝ) = (g.withExponent m').cellsAcross := by
    simp [hacross, cubicCounts]
  have hq := ((hG.basic (D.withExponent m') (g.withExponent m')).torus hfit).2.1
  have hC : (D.withExponent m').proj '' S ∈ (g.withExponent m').torusCellSet := ⟨S, hS, rfl⟩
  have hproduct := (g.withExponent m').cellProduct_eq_torusProduct
    (MirrorGridsAllSides.ChessboardAllSides.image_bijOn hq hC) ((D.withExponent m').liftedObservable F)
  have hmean := (hG.reduction (D.withExponent m') (g.withExponent m') hfit).normalizedCopies
    (cubicCounts D j) hc S hS F hF
  unfold ReflectionGrid.chessboardNormOfCell ReflectionGrid.cellChessboardSeminorm
  erw [hproduct, hmean, ReflectionGrid.cellNumber, hacross, _root_.YangMills.Construction.LawInAState.LeastTorusDomination.cellCount_cubicCounts D j]; rfl
end YangMills.Construction.ReflectedCopies
