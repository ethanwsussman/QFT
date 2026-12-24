import YangMills.Expansion.Bounds.BlockExpansionHasTheConditionsOfThirdOrderProof
open scoped Classical
namespace YangMills.Construction.TorusFreezing
open BlockAverages ColdStepAtMirrorFrames Interpolation IteratedDerivative TorusComparison FamilyNorms
namespace LocalDecomposition
section DerivativeBounds
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private structure DerivBoundsOn (U : Set (BondField ι)) (θ : BondField ι → ℝ)
    (A : BondField ι → ι → ℝ) (B : ι → ι → ℝ) : Prop where
  contDiff : ∀ η ∈ U, ContDiffAt ℝ 2 θ η
  firstDeriv_le : ∀ η ∈ U, ∀ (b : ι) (e : BondVector), ‖e‖ = 1 → |bondPartialDeriv θ b η e| ≤ A η b
  secondDeriv_le : ∀ η ∈ U, ∀ (b b' : ι) (e e' : BondVector), ‖e‖ = 1 → ‖e'‖ = 1 →
    |secondDerivAlong θ η (bondVariation b e) (bondVariation b' e')| ≤ B b b'
private alias secondDerivAlong_eq_iterated := ChartedEnergyLocal.secondDerivAlong_eq_iteratedFDeriv
private theorem DerivBoundsOn.add {U : Set (BondField ι)} {f g : BondField ι → ℝ}
    {A A' : BondField ι → ι → ℝ} {B B' : ι → ι → ℝ} (hf : DerivBoundsOn U f A B) (hg : DerivBoundsOn U g A' B') :
    DerivBoundsOn U (fun η => f η + g η) (fun η b => A η b + A' η b) (fun b b' => B b b' + B' b b') := by
  refine ⟨fun η hη => (hf.contDiff η hη).add (hg.contDiff η hη), fun η hη b e he => ?_,
    fun η hη b b' e e' he he' => ?_⟩
  · rw [bondPartialDeriv, fderiv_fun_add ((hf.contDiff η hη).differentiableAt (by norm_num))
      ((hg.contDiff η hη).differentiableAt (by norm_num)), add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hf.firstDeriv_le η hη b e he) (hg.firstDeriv_le η hη b e he))
  · have sf := hf.contDiff η hη; have sg := hg.contDiff η hη
    rw [secondDerivAlong_eq_iterated (sf.add sg), fun_iteratedFDeriv_add_apply (i := 2) sf sg,
      ContinuousMultilinearMap.add_apply, ← secondDerivAlong_eq_iterated sf, ← secondDerivAlong_eq_iterated sg]
    exact (abs_add_le _ _).trans
      (add_le_add (hf.secondDeriv_le η hη b b' e e' he he') (hg.secondDeriv_le η hη b b' e e' he he'))
private theorem DerivBoundsOn.const_mul {U : Set (BondField ι)} {f : BondField ι → ℝ}
    {A : BondField ι → ι → ℝ} {B : ι → ι → ℝ} (a : ℝ) (hf : DerivBoundsOn U f A B) :
    DerivBoundsOn U (fun η => a * f η) (fun η b => |a| * A η b) (fun b b' => |a| * B b b') := by
  refine ⟨fun η hη => contDiffAt_const.mul (hf.contDiff η hη), fun η hη b e he => ?_,
    fun η hη b b' e e' he he' => ?_⟩
  · rw [bondPartialDeriv, fderiv_const_mul ((hf.contDiff η hη).differentiableAt (by norm_num)),
      smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.firstDeriv_le η hη b e he) (abs_nonneg a)
  · have sf := hf.contDiff η hη; rw [secondDerivAlong_eq_iterated (contDiffAt_const.mul sf)]
    change |iteratedFDeriv ℝ 2 (a • f) η _| ≤ _
    rw [iteratedFDeriv_const_smul_apply (i := 2) sf, smul_apply, smul_eq_mul, abs_mul,
      ← secondDerivAlong_eq_iterated sf]
    exact mul_le_mul_of_nonneg_left (hf.secondDeriv_le η hη b b' e e' he he') (abs_nonneg a)
private theorem DerivBoundsOn.zero (U : Set (BondField ι)) :
    DerivBoundsOn U (fun _ => (0 : ℝ)) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun η _ => contDiffAt_const, fun η _ b e _ => ?_, fun η _ b b' e e' _ _ => ?_⟩
  · simp [bondPartialDeriv]
  · simp [secondDerivAlong]
private theorem DerivBoundsOn.sum {κ : Type} {U : Set (BondField ι)} (S : Finset κ) {f : κ → BondField ι → ℝ}
    {A : κ → BondField ι → ι → ℝ} {B : κ → ι → ι → ℝ} (h : ∀ y ∈ S, DerivBoundsOn U (f y) (A y) (B y)) :
    DerivBoundsOn U (fun η => ∑ y ∈ S, f y η) (fun η b => ∑ y ∈ S, A y η b) (fun b b' => ∑ y ∈ S, B y b b') := by
  induction S using Finset.induction_on with
  | empty => simpa using DerivBoundsOn.zero U
  | insert y S hy ih =>
    have h1 := (h y (Finset.mem_insert_self y S)).add (ih fun y' hy' => h y' (Finset.mem_insert_of_mem hy'))
    simpa only [Finset.sum_insert hy] using h1
private theorem isLocalTermAt_of_derivBounds {P : Type} {ρ r c x : ℝ} {pos : ι → P} {D : P → P → ℝ}
    {z : P} {θ : BondField ι → ℝ} {A : BondField ι → ι → ℝ} {B : ι → ι → ℝ}
    (h : DerivBoundsOn (openPolyball ι ρ) θ A B) (hc : 0 ≤ c) (hx : 0 ≤ x) (hA : ∀ η ∈ openPolyball ι ρ, ∀ b, A η b ≤
      c * (x * Real.sqrt (weightedSqNormNear r pos D z η) + 1) * Real.exp (-(2 ^ 5 * r * D (pos b) z)))
    (hB : ∀ b b', B b b' ≤ c * x * Real.exp (-(2 ^ 5 * r * max (D (pos b) z) (D (pos b') z)))) :
    IsLocalTermAt ρ r c x pos D z θ := by
  refine ⟨fun η hη => (h.contDiff η hη).contDiffWithinAt, fun η hη b => ?_, fun η hη b b' e e' => ?_⟩
  · unfold bondGradNorm; refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
    exact (h.firstDeriv_le η hη b e he).trans (hA η hη b)
  · have hd := secondDerivAlong_eq_iterated (h.contDiff η hη)
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd; simp only [hd]
    refine UnitSphereBounds.norm_le_two
      (g := fun u v => fderiv ℝ (fderiv ℝ θ) η (bondVariation b' v) (bondVariation b u))
      (fun a u v => by simp only [bondVariation, Pi.single_smul, map_smul])
      (fun a u v => by simp only [bondVariation, Pi.single_smul, map_smul, smul_apply]) ?_ e e'
    intro u v hu hv; rw [← hd]; exact (h.secondDeriv_le η hη b b' u v hu hv).trans (hB b b')
private theorem derivBoundsOn_weightedSq (U : Set (BondField ι)) (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) :
    DerivBoundsOn U (fun η => ∑ b, w b * ‖η b‖ ^ 2) (fun η b => 2 * w b * ‖η b‖)
      (fun b b' => if b = b' then 2 * w b else 0) := by
  have hval (η : BondField ι) (b : ι) (e : BondVector) :
      fderiv ℝ (fun η : BondField ι => ∑ b, w b * ‖η b‖ ^ 2) η (bondVariation b e) = 2 * w b * inner ℝ (η b) e := by
    simpa only [Finset.mem_univ, if_true] using BondSumCalculus.fderiv_weightedNormSq_bondVariation Finset.univ w η b e
  refine ⟨fun η _ => ?_, fun η _ b e he => ?_, fun η _ b b' e e' he he' => ?_⟩
  · refine ContDiff.contDiffAt ?_
    exact ContDiff.sum fun b _ => contDiff_const.mul ((contDiff_apply ℝ (fun _ => BondVector) b).norm_sq ℝ)
  · unfold bondPartialDeriv; rw [hval, abs_mul, abs_of_nonneg (by have := hw b; positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hw b; positivity)
    simpa [he] using abs_real_inner_le_norm (η b) e
  · have hf : (fun ζ : BondField ι =>
        fderiv ℝ (fun η : BondField ι => ∑ b, w b * ‖η b‖ ^ 2) ζ (bondVariation b e)) =
        fun ζ => ((2 * w b) • (innerSL ℝ e).comp
          (ContinuousLinearMap.proj b : BondField ι →L[ℝ] BondVector)) ζ := funext fun ζ => by
      rw [hval]; simp [real_inner_comm]
    unfold secondDerivAlong; rw [hf, ContinuousLinearMap.fderiv]
    rcases (open Classical in Decidable.em (b = b')) with rfl | hbb
    · simp only [if_true, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, bondVariation, Pi.single_eq_same, innerSL_apply_apply, smul_eq_mul]
      have h2 : 0 ≤ 2 * w b := by have := hw b; positivity
      rw [abs_mul, abs_of_nonneg h2]
      simpa [he, he'] using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm e e') h2
    · simp [bondVariation, Pi.single_eq_of_ne hbb, hbb]
end DerivativeBounds
section Frames
variable {F : BlockFrame}
private theorem exp_diameter_le {κ r D : ℝ} {S : ℕ} (hκ : 0 < κ) (hr : 2 ^ 5 ≤ r) (h : D ≤ S) :
    Real.exp (-(r * κ * S)) ≤ Real.exp (-(2 ^ 5 * κ * D)) := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 ^ 5 * κ)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hκ.le) (Nat.cast_nonneg _)))
private theorem derivBoundsOn_interpolatedExpansion
    {s a ρA κ δ C ρ D : ℝ} {Ck : ℕ → ℝ} {L m nss : ℕ} {e : ℕ → ℝ} {f : LocalFamily} {V : F.GaugeField F.top}
    (y : F.Site F.depth) {z : F.Cell} (hy : enclosingCell y = z) (hκ : 0 < κ) (hD : 0 ≤ D)
    (tr : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → IsTransportBounded s a ρA κ δ C Ck L m 3 nss e f V η)
    (h1 : C * runningMax e 1 ≤ D) (h2 : C * runningMax e 2 ≤ D) :
    DerivBoundsOn (openPolyball _ ρ) (fun ζ => interpolatedExpansion s a ρA m f y ζ V)
      (fun _ b => D * Real.exp (-(2 ^ 5 * κ * realCellDist (bondCell b) z)))
      (fun b b' => D * Real.exp (-(2 ^ 5 * κ * max (realCellDist (bondCell b) z) (realCellDist (bondCell b') z)))) := by
  subst z; have hX0 : AreUnitVectors (Fin.elim0 : Fin 0 → imaginaryQuaternions) := fun i => i.elim0
  let G := interpolatedExpansion s a ρA m f y
  have rot (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ ρ) :
      ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (rotatedEval G V Fin.elim0 Fin.elim0) (η, 0) :=
    ObservableSizes.rotatedExpansion (tr η hη) y Fin.elim0 Fin.elim0 hX0
  have hz : ParameterListDerivatives.sndJet (rotatedEval G V (k := 0) Fin.elim0 Fin.elim0) 0
      (fun j : Fin 0 => Pi.single j 1) = fun ζ => G ζ V := funext fun ζ => by
    simp [ParameterListDerivatives.sndJet, rotatedEval, Interpolation.leftTranslate_empty_bond_list]
  have sm (η) (hη : ∀ b, ‖η b‖ ≤ ρ) : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun ζ => G ζ V) η := by
    rw [← hz]; exact ParameterListDerivatives.contDiffAt_sndJet (rot η hη) le_rfl _
  have pt (η) (hη : η ∈ openPolyball (↥(chordBonds (finiteCells F))) ρ) (b) : ‖η b‖ ≤ ρ := (hη b).le
  refine ⟨fun η hη => (sm η (pt η hη)).of_le (by norm_num), fun η hη b u hu => ?_, fun η hη b b' u u' hu hu' => ?_⟩
  · simpa [SharedProofs.bondDeriv_fin_zero, bondSpan, bondCell, realCellDist, bondPartialDeriv, bondVariation] using
      ObservableSizes.expansion_gradient (r := 2 ^ 5 * κ) (tr η (pt η hη)) y Fin.elim0 Fin.elim0 hX0
        (by norm_num) hκ.le le_rfl hD h1 b u hu
  · have gr := (tr η (pt η hη)).jointDeriv_le y 2 0 ![b', b] ![u', u] Fin.elim0 Fin.elim0
      (by norm_num) (by norm_num) (fun i => by fin_cases i <;> simpa) hX0
    have s2 : ContDiffAt ℝ 2 (fun ζ => interpolatedExpansion s a ρA m f y ζ V) η := (sm η (pt η hη)).of_le (by norm_num)
    rw [ChartDisplacement.jointMixedDeriv_eq_sndJet G η V _ _ Fin.elim0 Fin.elim0
      ((rot η (pt η hη)).of_le (by norm_num)), hz, iteratedFDeriv_two_apply] at gr
    rw [secondDerivAlong_eq_iterated s2, iteratedFDeriv_two_apply]
    refine gr.trans (mul_le_mul h2 (exp_diameter_le hκ (by norm_num) ?_) (Real.exp_pos _).le hD)
    have hy := Finset.mem_insert_self (enclosingCell y) (chordBondCells ![b', b] ∪
      topBondCells (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4))
    have hd (i : Fin 2) := Interpolation.cellSupDist_le_cellSetDiameter (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hy
    refine max_le ?_ ?_ <;> unfold realCellDist bondCell
    · exact_mod_cast hd 1
    · exact_mod_cast hd 0
private theorem derivBoundsOn_interpolatedBlockExponent {s a ρA ρ x κ C : ℝ} {m : ℕ}
    {V : F.GaugeField F.top} (Z : F.Cell)
    (hκ : 0 < κ) (hx : 0 ≤ x) (hC : 0 ≤ C) (hB : InterpolatedExponentBounds s a ρA ρ x κ C m V)
    (hP : ∀ η ∈ openPolyball (↥(chordBonds (finiteCells F))) ρ,
      ContDiffAt ℝ 2 (interpolatedBlockExponent s a ρA x m Z V) η) :
    DerivBoundsOn (openPolyball _ ρ) (interpolatedBlockExponent s a ρA x m Z V)
      (fun η b => C * (x * Real.sqrt (weightedSqNormNear κ bondCell realCellDist Z η) + 1) *
        Real.exp (-(2 ^ 5 * κ * realCellDist (bondCell b) Z)))
      (fun b b' => C * x * Real.exp (-(2 ^ 5 * κ *
        max (realCellDist (bondCell b) Z) (realCellDist (bondCell b') Z)))) := by
  have hX0 : AreUnitVectors (Fin.elim0 : Fin 0 → imaginaryQuaternions) := fun i => i.elim0
  refine ⟨fun η hη => hP η hη, fun η hη b e he => ?_, fun η hη b b' e e' he he' => ?_⟩
  · have h1 := hB.deriv_top_partial Z η b e 0 Fin.elim0 Fin.elim0 hη (by norm_num) hX0 he
    simp only [bondDeriv, iteratedFDeriv_zero_apply, Interpolation.leftTranslate_empty_bond_list] at h1
    refine h1.trans ?_
    have hsq : localSqNorm κ Z η ≤ weightedSqNormNear κ bondCell realCellDist Z η := by
      unfold localSqNorm weightedSqNormNear
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact exp_diameter_le hκ (by norm_num) le_rfl
    have hexp : Real.exp (-(2 ^ 6 * κ * bondSpanWithCell Z (enclosingCell b.1.1) Fin.elim0)) ≤
        Real.exp (-(2 ^ 5 * κ * realCellDist (bondCell b) Z)) :=
      exp_diameter_le hκ (by norm_num) (Nat.cast_le.mpr
        ((BlockLines.cellSupDist_comm _ Z).trans_le (bondSpanWithCell_bounds Z (enclosingCell b.1.1) Fin.elim0).2.1))
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) hx) _) hC)
      hexp (Real.exp_pos _).le (mul_nonneg hC (by positivity))
  · refine (hB.second_deriv Z η b b' e e' hη he he').trans ?_
    refine mul_le_mul_of_nonneg_left (exp_diameter_le hκ (by norm_num) ?_) (by positivity)
    refine max_le ?_ ?_ <;> unfold realCellDist bondCell <;> rw [BlockLines.cellSupDist_comm]
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
end Frames
-- Parameters
private alias extendByZero_id := _root_.YangMills.Construction.InterpolatedBirths.extendByZero_id
private theorem family_term_arith {c w w' N D E A C e : ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hC : c + N * D ≤ C) (hN : 0 ≤ N) (he : 0 ≤ e)
    (hE : E ≤ A) (hA : 1 ≤ A) (hw' : 1 ≤ w') (hw : w ≤ A * w') : c * w * e + N * (D * E * e) ≤ C * A * w' * e := by
  have h1 := mul_le_mul_of_nonneg_left hw hc
  have h2 := mul_le_mul_of_nonneg_left (hE.trans (le_mul_of_one_le_right (by linarith : 0 ≤ A) hw')) (mul_nonneg hN hD)
  have h3 := mul_le_mul_of_nonneg_right hC (by nlinarith : 0 ≤ A * w')
  exact (le_of_eq (by ring : c * w * e + N * (D * E * e) = (c * w + N * D * E) * e)).trans
    (mul_le_mul_of_nonneg_right (by linarith) he)
private theorem weight_term_arith {τ c W e P lam Cs : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hW : 1 ≤ W)
    (he : 0 ≤ e) (hc0 : 0 ≤ c) (hP0 : 0 ≤ P) (hP : P ≤ lam * W * e) (hCs : c + lam ≤ Cs) :
    |τ| * (c * W * e) + |1 - τ| * P ≤ Cs * 1 * W * e := by
  rw [abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
  have a1 : τ * (c * W * e) ≤ 1 * (c * W * e) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have a2 : (1 - τ) * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by linarith) hP0
  suffices a3 : (c + lam) * W * e ≤ Cs * W * e by linarith
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs (by linarith)) he
end LocalDecomposition
open LocalDecomposition in
theorem stepLawLocalDecomposition_of_kernels (hLw : Interpolation.mixturesOfIntermediateLawsConvex)
    (hB : Interpolation.interpolatedExponentBoundsStatement) (hT : Interpolation.transportBoundsStatement)
    (hSites : CellCounting.SitesPerCellLePow) : stepLawLocalDecomposition := by
  obtain ⟨Cf, Ckf, hCf, -, hTr⟩ := hT
  have bounds := ((EventuallyInParameters.and hLw hTr).and (EventuallyInParameters.size_floor 2))
  refine SummableBounds.joinAtLoweredSmallnessConstant _ _ _ (fun U c => c + (U.L : ℝ) ^ 4 * Cf (rateParameters U) + U.chainParams.lam)
    hB bounds ?_
  rintro T c hc hodd hn hy hE hη₃ hη₁ hκ hσ hch hcut hGle hBd ⟨⟨hP2, hP4⟩, hn2⟩
  change TransportBoundsAt T (Cf (rateParameters T)) (Ckf (rateParameters T)) at hP4
  have hGle' : c + (T.L : ℝ) ^ 4 * Cf (rateParameters T) + T.chainParams.lam ≤ T.Cs := hGle
  intro t x s l F _ V hx hs hs1 hl hF hV
  have hx1 : 1 ≤ x := hy.trans hx; have hx0 : 0 ≤ x := by linarith
  have hlam : 0 < T.chainParams.lam := hch.positivity.2.2.1
  have hC0 : 0 < Cf (rateParameters T) := hCf _
  have hL0 : (0 : ℝ) ≤ (T.L : ℝ) ^ 4 := by positivity
  have hc0 : 0 ≤ c := by linarith
  have hCs0 : 0 ≤ T.Cs := by linarith [mul_nonneg hL0 hC0.le]
  have hE₃ : T.E ≤ T.energyRatio := le_div_self (by linarith) hη₃ hη₁
  have hE₃0 : 0 ≤ T.energyRatio := by linarith
  have hFL := hF.1; have hs2 := hF.extent_ge hn2
  have hoddF : Odd F.blockSide := hFL.symm ▸ hodd
  have hmem := mem_finiteCells_of_pos_extent (hF.extent_ge (m := 1) (by omega))
  obtain ⟨hbd, regular⟩ := hBd t x hx F V s hF hV hs hs1
  have hw : finiteCells F = Finset.univ := Finset.eq_univ_of_forall hmem
  have hsumE (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) :
      interpolatedExponent s T.a T.chainParams.ρA x (frameRadius x) V η =
        ∑ z, interpolatedBlockExponent s T.a T.chainParams.ρA x (frameRadius x) z V η :=
    (regular.sum_eq η hη).trans (Finset.sum_congr hw fun _ _ => rfl)
  have hpart (z : F.Cell) (η) (hη : η ∈ openPolyball (↥(chordBonds (finiteCells F))) T.ballRadius) :
      ContDiffAt ℝ 2 (interpolatedBlockExponent s T.a T.chainParams.ρA x (frameRadius x) z V) η := by
    have h := regular.smooth 2 z η 0 Fin.elim0 Fin.elim0 (fun b => (hη b).le)
    simpa [Function.comp_def, Interpolation.leftTranslate_empty_bond_list] using
      h.comp (f := fun ζ => ((0 : Fin 0 → ℝ), ζ)) η (contDiffAt_const.prodMk contDiffAt_id)
  have hψ := fun z : F.Cell => derivBoundsOn_interpolatedBlockExponent z hκ hx0 hc0 hbd (hpart z)
  have good : ∀ Φ : StepVariable (finiteCells F) → ℝ,
      IsIntermediateLaw T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x)
        (IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio) V Φ →
      ∃ Ψ : StepVariable (finiteCells F) → ℝ, (∀ η ∈ openPolyball _ T.ballRadius, Ψ η = Φ η) ∧
        IsAdmissiblePotential T.ballRadius (x * T.chainParams.lam / 4) T.κ
          (fun b b' => realCellDist (bondCell b) (bondCell b')) Ψ := fun Φ hΦ => by
    obtain ⟨Ψ, K, hΨ, hconv, hsl, -⟩ := hP2 t x hx ↥(chordBonds (finiteCells F))
      (fun b b' => realCellDist (bondCell b) (bondCell b')) 1 (fun _ => 1) (fun _ => ⟨F, V, id, Finset.univ, Φ⟩)
      ⟨fun _ => zero_le_one, by simp⟩ (fun _ => ⟨hF, hV, hΦ, Function.injective_id, fun _ _ => rfl⟩)
    refine ⟨Ψ, fun η hη => (hΨ η hη).trans ?_, ⟨K, hconv, hsl⟩⟩
    simp only [convexCombinationExponent, LawOnBondVariables.exponent, frozenExponent, extendByZero_id]; simp
  cases l with
  | ofFamily φ =>
    have hφ : IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio φ := hl
    obtain ⟨Ψ, hΨ, hgood⟩ := good _ (IsIntermediateLaw.ofFamily s φ hs hs1 hφ)
    refine ⟨Ψ, hΨ, hgood, fun η hη => ?_, fun u hu huE hux z => ?_⟩
    · rw [hΨ η hη]; show familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ V η = _
      simp only [familyLawExponent, stepLawCellPart, Finset.sum_sub_distrib]
      rw [hsumE η hη]; congr 1; unfold interpolatedBlockExpansion
      exact (ColdStepAtMirrorFrames.ExponentBoundsAux.sum_fiberwise_filter _ Finset.univ
        (fun y : F.Site F.depth => (enclosingCell y : F.Cell)) (fun _ _ => Finset.mem_univ _) _ _).symm
    · set S := (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = z) with hS'
      have hE0 : 0 < T.E := by linarith
      have he0 (j : ℕ) : 0 ≤ (fun j : ℕ => if j = 3 then T.energyRatio else T.E) j := by
        show 0 ≤ if j = 3 then T.energyRatio else T.E
        split_ifs <;> linarith
      have tr := fun (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) =>
        hP4 x t 3 _ φ F V s η hx le_rfl (by norm_num) he0 (SharedProofs.hasBoundedDerivatives_of hφ)
          hF hV hs hs1 hη
      have hrow (y) (hy : y ∈ S) := derivBoundsOn_interpolatedExpansion (D := Cf (rateParameters T) * T.E) y
          (show enclosingCell y = z from (Finset.mem_filter.mp hy).2) hκ (by positivity) tr
          (by simp [runningMax, hE0.le]) (by simp [runningMax, hE0.le])
      have hθ := (hψ z).add ((DerivBoundsOn.sum S hrow).const_mul (-1))
      have heq : stepLawCellPart (StepLaw.ofFamily φ) s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x)
          V z = fun η => interpolatedBlockExponent s T.a T.chainParams.ρA x (frameRadius x) z V η +
            -1 * ∑ y ∈ S, interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y η V := funext fun η => by
        rw [stepLawCellPart, neg_one_mul, ← sub_eq_add_neg]
        refine sub_right_inj.mpr ?_; unfold interpolatedBlockExpansion
        exact Finset.sum_congr (by ext y; simp [hS']) fun _ _ => rfl
      have hcard : (S.card : ℝ) ≤ (T.L : ℝ) ^ 4 := by
        simpa only [← hFL] using! WeightedResponses.card_sites_filter_le hSites hoddF hs2 z
      have hCost : c + (S.card : ℝ) * Cf (rateParameters T) ≤ T.Cs := by
        linarith [mul_le_mul_of_nonneg_right hcard hC0.le]
      have hu0 : 0 < u := by linarith
      have huA : u ≤ 1 + T.energyRatio := huE; have hA : 1 ≤ 1 + T.energyRatio := hu.trans huA
      have hEA : T.E ≤ 1 + T.energyRatio := by linarith
      have hr : 1 ≤ x / u := (one_le_div hu0).mpr hux
      have hscale : x ≤ (1 + T.energyRatio) * (x / u) := (le_of_eq (div_mul_cancel₀ x hu0.ne').symm).trans
          (by rw [mul_comm (1 + T.energyRatio)]; exact mul_le_mul_of_nonneg_left huA (by positivity))
      rw [heq]
      show IsLocalTermAt T.ballRadius T.κ (T.Cs * (1 + T.energyRatio)) (x / u) bondCell realCellDist z _
      refine isLocalTermAt_of_derivBounds hθ (by positivity) (by positivity) (fun η hη b => ?_) (fun b b' => ?_)
      · simp only [abs_neg, abs_one, one_mul, Finset.sum_const, nsmul_eq_mul]
        refine family_term_arith hc0 hC0.le hCost (by positivity) (Real.exp_pos _).le hEA hA
          (le_add_of_nonneg_left (by positivity)) ?_
        rw [mul_add, mul_one, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)) hA
      · simp only [abs_neg, abs_one, one_mul, Finset.sum_const, nsmul_eq_mul]
        exact family_term_arith hc0 hC0.le hCost (by positivity) (Real.exp_pos _).le hEA hA hr hscale
  | ofWeight τ =>
    obtain ⟨hτ0, hτ1⟩ : 0 ≤ τ ∧ τ ≤ 1 := hl
    obtain ⟨Ψ, hΨ, hgood⟩ := good _ (IsIntermediateLaw.ofWeight s τ hs hs1 hτ0 hτ1)
    refine ⟨Ψ, hΨ, hgood, fun η hη => ?_, fun u hu huE hux z => ?_⟩
    · rw [hΨ η hη]; show weightLawExponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) τ V η = _
      simp only [weightLawExponent, stepLawCellPart, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsumE η hη]; congr 2
      exact (sum_cellQuadratic_eq_total hmem T.chainParams.lam x η).symm.trans (Finset.sum_congr hw fun _ _ => rfl)
    · set w : ↥(chordBonds (finiteCells F)) → ℝ :=
        fun b => if enclosingCell b.1.1 = z then x * T.chainParams.lam / 2 else 0 with hwdef
      have hw0 (b) : 0 ≤ w b := by
        simp only [hwdef]; split_ifs
        · positivity
        · exact le_rfl
      have hq := derivBoundsOn_weightedSq (openPolyball _ T.ballRadius) w hw0
      have hθ := ((hψ z).const_mul τ).add (hq.const_mul (1 - τ))
      have heq : stepLawCellPart (StepLaw.ofWeight τ) s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x)
          V z = fun η => τ * interpolatedBlockExponent s T.a T.chainParams.ρA x (frameRadius x) z V η +
            (1 - τ) * ∑ b, w b * ‖η b‖ ^ 2 := funext fun η => by
        show _ + (1 - τ) * cellQuadratic T.chainParams.lam x z η = _
        congr 2; unfold cellQuadratic
        refine Finset.sum_congr rfl fun b _ => ?_; simp only [hwdef]
        split_ifs <;> simp
      have hd (b : ↥(chordBonds (finiteCells F))) (hb : enclosingCell b.1.1 = z) : realCellDist (bondCell b) z = 0 := by
        change realCellDist (enclosingCell b.1.1) z = 0; simp [hb, realCellDist, BlockLines.cellSupDist_self]
      rw [heq, show u = 1 from le_antisymm huE hu, div_one]
      show IsLocalTermAt T.ballRadius T.κ (T.Cs * 1) x bondCell realCellDist z _
      have hcl : c + T.chainParams.lam ≤ T.Cs := by linarith [mul_nonneg hL0 hC0.le]
      refine isLocalTermAt_of_derivBounds hθ (by positivity) hx0 (fun η hη b => ?_) (fun b b' => ?_)
      · have hW : 1 ≤ x * Real.sqrt (weightedSqNormNear T.κ bondCell realCellDist z η) + 1 := by
          linarith [mul_nonneg hx0 (Real.sqrt_nonneg (weightedSqNormNear T.κ bondCell realCellDist z η))]
        refine weight_term_arith hτ0 hτ1 hW (Real.exp_pos _).le hc0
          (by have := hw0 b; positivity) ?_ hcl
        by_cases hb : enclosingCell b.1.1 = z
        · have h1 : ‖η b‖ ≤ Real.sqrt (weightedSqNormNear T.κ bondCell realCellDist z η) := Real.le_sqrt_of_sq_le (by
            unfold weightedSqNormNear
            refine le_trans ?_ (Finset.single_le_sum
              (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ b))
            simp [hd b hb])
          simp only [hd b hb, hwdef, if_pos hb]; simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0 hlam.le)
          nlinarith [mul_nonneg hlam.le (zero_le_one : (0 : ℝ) ≤ 1)]
        · simp only [hwdef, if_neg hb, mul_zero, zero_mul]; positivity
      · refine weight_term_arith hτ0 hτ1 hx1 (Real.exp_pos _).le hc0 ?_ ?_ hcl
        · split_ifs
          · positivity [hw0 b]
          · exact le_rfl
        · split_ifs with hbb
          · subst hbb; by_cases hb : enclosingCell b.1.1 = z
            · simp only [hd b hb, hwdef, if_pos hb]
              simp only [max_self, mul_zero, neg_zero, Real.exp_zero, mul_one]; nlinarith
            · simp only [hwdef, if_neg hb, mul_zero]; positivity
          · positivity
end YangMills.Construction.TorusFreezing
