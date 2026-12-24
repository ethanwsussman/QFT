import YangMills.Expansion.Coupling.SoftChainOnATower
import YangMills.Gibbs.Coordinates.AveragingMapIsABorelMapProof
import YangMills.Expansion.Towers.ComplexAveragesFormedLevelByLevelProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.NormalizedMeanAtOneProof
open Tower
theorem linearSmoothingContourFormula {L n k j : ℕ}
    (A : Edge L n k j → Matrices.ComplexMatrix2) (c : Edge L n k (j + 1))
    (hfin : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source : Set (Vertex L n k j)).Finite) :
    linearSmoothing L n k j A c = ((1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L) •
      ∑ x ∈ hfin.toFinset, ∑ π : Equiv.Perm (Fin 4), (PeriodicLattice.bondFormSumAlong A (contourLeg c.source x π) +
          PeriodicLattice.bondFormSumAlong A (PeriodicLattice.crossingPath c x) -
          PeriodicLattice.bondFormSumAlong A
            (contourLeg c.target (PeriodicLattice.shiftAcross c x) π)) := by
  have hQ (x) : ∑ π : Equiv.Perm (Fin 4), (PeriodicLattice.bondFormSumAlong A (contourLeg c.source x π) +
        PeriodicLattice.bondFormSumAlong A (PeriodicLattice.crossingPath c x) -
        PeriodicLattice.bondFormSumAlong A (contourLeg c.target (PeriodicLattice.shiftAcross c x) π)) =
      (24 : ℂ) • (PeriodicLattice.contourFormAverage A c.source x +
        PeriodicLattice.bondFormSumAlong A (PeriodicLattice.crossingPath c x) -
        PeriodicLattice.contourFormAverage A c.target (PeriodicLattice.shiftAcross c x)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_add]
    norm_num [PeriodicLattice.contourFormAverage, smul_smul, Fintype.card_perm, Nat.factorial,
      contourLeg, PeriodicLattice.orderedContour]
  change PeriodicLattice.inverseFourthPowerWeight L • PeriodicLattice.linearBlockSum A c = _
  rw [PeriodicLattice.linearBlockSum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [hQ, ← Finset.smul_sum, smul_smul]; congr 1; ring
end YangMills.Construction.RunningCouplingSlope.NormalizedMeanAtOneProof

namespace YangMills.Construction.RunningCouplingSlope.ContourMeanDerivative
open Tower Matrices NormalizedMeanAtOneProof
theorem leg_geometry (hb : PeriodicLattice.BlockPaths.ForAverages) {L n k j : ℕ}
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) (y : Vertex L n k (j + 1))
    (x : Vertex L n k j) (hx : (x : PeriodicLattice.FourTorus L n) ∈ PeriodicLattice.unitBlock y)
    (π : Equiv.Perm (Fin 4)) : (contourLeg y x π).length ≤ 2 * L ∧ PeriodicLattice.IsBondPathFromTo
    (contourLeg y x π) (y.toSublattice (PeriodicLattice.levelDepth k j)) x := by
  have h := ((hb L n k hL.1 hL.2 hn j hj).1 y).2 x hx; exact ⟨(h.1 π).trans (by omega), h.2 π⟩

end YangMills.Construction.RunningCouplingSlope.ContourMeanDerivative

namespace YangMills.Construction.RunningCouplingSlope.HolDifferentialAtOneProof
open Tower Matrices
section Analysis
theorem hasDerivAt_matExp_I_smul (X : ComplexMatrix2) :
    HasDerivAt (fun t : ℂ => ComplexMatrix2.matExp (Complex.I • (t • X))) (Complex.I • X) 0 := by
  have e : (fun t : ℂ => ComplexMatrix2.matExp (Complex.I • (t • X))) =
      fun t : ℂ => NormedSpace.exp (t • Complex.I • X) := funext fun t => by
    congr 1; rw [smul_comm]
  rw [e]; simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • X) (0 : ℂ)
theorem hasDerivAt_normalized {W : ℂ → ComplexMatrix2} {D : ComplexMatrix2} (h : HasDerivAt W D 0) (h1 : W 0 = 1)
    (ht : ComplexMatrix2.fullTrace D = 0) : HasDerivAt (fun t => ((Matrix.det (W t)) ^ (1 / 2 : ℂ))⁻¹ • W t) D 0 := by
  have htrace : HasDerivAt (fun t => Matrix.det (W t)) (ComplexMatrix2.fullTrace D) 0 :=
    ComplexMatrix2.hasFDerivAt_matrix_det_one.comp_hasDerivAt_of_eq 0 h h1.symm
  have hdet := htrace.congr_deriv ht
  have hd0 : Matrix.det (W 0) = 1 := by rw [h1]; simp
  have hr : HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((1 / 2 : ℂ) * (1 : ℂ) ^ ((1 / 2 : ℂ) - 1)) 1 := by
    have := (hasStrictDerivAt_id (1 : ℂ)).hasDerivAt.cpow_const (c := (1 / 2 : ℂ)) (by simp [Complex.slitPlane])
    simpa using this
  have hroot : HasDerivAt (fun t => (Matrix.det (W t)) ^ (1 / 2 : ℂ)) 0 0 := by
    have := HasDerivAt.scomp (0 : ℂ) (g₁ := fun z : ℂ => z ^ (1 / 2 : ℂ)) (by rw [hd0]; exact hr) hdet
    exact HasDerivAt.congr_deriv this (by simp)
  have hr0 : (Matrix.det (W 0)) ^ (1 / 2 : ℂ) = 1 := by rw [hd0]; simp
  have hinv := hroot.inv (by rw [hr0]; exact one_ne_zero)
  have := hinv.smul h; exact HasDerivAt.congr_deriv this (by simp [hr0, h1])
end Analysis
theorem normalizedMeanFirstVariation {L n k j : ℕ} {B : Edge L n k j → ComplexMatrix2}
    (hB : B ∈ complexEdgeForms L n k j) (c : Edge L n k (j + 1))
    (hfin : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source : Set (Vertex L n k j)).Finite)
    (hval : contourMean (trivialField L n k j) c = 1) : HasDerivAt (fun t : ℂ =>
    normalizedMean (PeriodicLattice.expTwist (t • B) fun _ => 1) c) (Complex.I • linearSmoothing L n k j B c) 0 := by
  let S := hfin.toFinset
  let w : ℂ := (1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L
  let V (t : ℂ) := PeriodicLattice.expTwist (t • B) (trivialField L n k j)
  have he := SmoothingDerivOnSides.expTwist_trivial hB
  have hpath := PeriodicLattice.ContourHolonomyDerivative.hasDerivAt_pathHolonomy (C := V) (A := B) he
  have hzero : V 0 = fun _ => 1 := funext fun b => by
    rw [show V 0 b = _ from he 0 b,zero_smul]; exact NormedSpace.exp_zero
  let leg : Tower.Vertex L n k j → Equiv.Perm (Fin 4) → List (Tower.Edge L n k j) := fun x π => contourLeg c.source x π
  let leg' : Tower.Vertex L n k j → Equiv.Perm (Fin 4) → List (Tower.Edge L n k j) :=
    fun x π => contourLeg c.target (PeriodicLattice.shiftAcross c x) π
  have hone (Γ : List (Tower.Edge L n k j)) : PeriodicLattice.pathHolonomy (V 0) Γ = 1 := by
    simp [hzero,PeriodicLattice.pathHolonomy]
  have hinv1 : (1 : ComplexMatrix2)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  have hcv (x) (π) : HasDerivAt (fun t => contourHolonomy (V t) c x π)
      (Complex.I • (PeriodicLattice.bondFormSumAlong B (leg x π) +
        PeriodicLattice.bondFormSumAlong B (PeriodicLattice.crossingPath c x) -
        PeriodicLattice.bondFormSumAlong B (leg' x π))) 0 := by
    have hY := hpath (PeriodicLattice.crossingPath c x)
    have hZ0 := hpath (leg' x π)
    have hZ := ComplexMatrix2.hasDerivAt_matrix_inv hZ0 (by simpa only [hone, Matrix.det_one] using (isUnit_one : IsUnit (1 : ℂ)))
    refine HasDerivAt.congr_deriv (((hpath (leg x π)).mul hY).mul hZ) ?_
    simp only [Pi.mul_apply,hone,hinv1,mul_one,one_mul,smul_add,smul_sub,smul_neg]; abel
  have hW : HasDerivAt (fun t => contourMean (V t) c)
      (Complex.I • Tower.linearSmoothing L n k j B c) 0 := by
    have h := (HasDerivAt.fun_sum (u := S) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun π _ => hcv x π).const_smul w
    simp only [← Finset.smul_sum] at h
    rw [NormalizedMeanAtOneProof.linearSmoothingContourFormula B c hfin,smul_comm Complex.I]
    simpa only [contourMean,finsum_mem_eq_finite_toFinset_sum _ hfin] using! h
  have hW1 : contourMean (V 0) c = 1 := by rw [hzero]; exact hval
  have htr : ComplexMatrix2.fullTrace (Complex.I • Tower.linearSmoothing L n k j B c) = 0 := by
    have h0 : ComplexMatrix2.fullTrace (Tower.linearSmoothing L n k j B c) = 0 :=
      Tower.ComplexCoarsening.linearSmoothing_apply_mem Tower.ComplexCoarsening.tracelessReal hB c
    simp only [ComplexMatrix2.fullTrace] at h0 ⊢; rw [Matrix.trace_smul, h0, smul_zero]
  exact hasDerivAt_normalized hW hW1 htr
end YangMills.Construction.RunningCouplingSlope.HolDifferentialAtOneProof
namespace YangMills.Construction.RunningCouplingSlope.NormalizedMeanAtOneProof
open Tower Matrices

theorem normalizedMeanAtOne (hb : PeriodicLattice.BlockPaths.ForAverages) :
    NormalizedMeanAtOne := fun L hL n k j hn hj c hc => by
  obtain ⟨hfin,hcard⟩ := PeriodicLattice.BlockPaths.block_count hb hL hn hj c.source
  let w : ℂ := (1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L
  have hwN : w * (hfin.toFinset.card * Fintype.card (Equiv.Perm (Fin 4)) : ℂ) = 1 := by
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.pos.ne'
    rw [← Set.ncard_eq_toFinset_card _ hfin,hcard,Fintype.card_perm,Fintype.card_fin]
    norm_num [w,Nat.factorial,PeriodicLattice.inverseFourthPowerWeight]; field_simp
  have hval : contourMean (fun _ : Tower.Edge L n k j => (1 : ComplexMatrix2)) c = 1 := by
    have e (x π) : contourHolonomy (fun _ : Tower.Edge L n k j => (1 : ComplexMatrix2)) c x π = 1 := by
      simp [contourHolonomy,PeriodicLattice.pathHolonomy]
    rw [contourMean,finsum_mem_eq_finite_toFinset_sum _ hfin]; simp only [e,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ, smul_smul,smul_smul,mul_assoc w,hwN,one_smul]
  have hr : meanRadius (trivialField L n k j) c = 1 := by simp [meanRadius,trivialField,hval]
  have hm : normalizedMean (trivialField L n k j) c = 1 := by rwa [normalizedMean,hr,inv_one,one_smul]
  refine ⟨hval,hr,hm,fun B hB => ?_⟩
  have hd := HolDifferentialAtOneProof.normalizedMeanFirstVariation hB c hfin hval
  simp only [holLeftDifferential,extendOddly,if_pos hc,logDirectionalDeriv,
    show normalizedMean (fun _ : Edge L n k j => 1) c = 1 from hm,inv_one,mul_one]
  change Complex.I⁻¹ • deriv (fun t : ℂ => normalizedMean (PeriodicLattice.expTwist (t • B) fun _ => 1) c) 0 = _
  rw [hd.deriv,smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul]
end YangMills.Construction.RunningCouplingSlope.NormalizedMeanAtOneProof
