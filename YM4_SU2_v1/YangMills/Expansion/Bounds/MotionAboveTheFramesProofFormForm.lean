import YangMills.Expansion.Coupling.LeastActionIsWellAtTheTopProof
open scoped Classical
noncomputable section
open scoped Quaternion Topology
namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation
namespace Estimates
variable {F : BlockFrame} in
theorem norm_stepCoordinates_variableDirection_le (w : Perturbation F) (hw : w.IsUnit) (r : ℝ)
    (x : F.Site F.depth) (i : Fin 4) : ‖stepCoordinates w.variableDirection x i‖ ≤ w.decayWeight r x i := by
  cases w with
  | top c X =>
    rw [Perturbation.variableDirection, _root_.YangMills.SharedProofs.stepCoordinates_zero, norm_zero]
    exact (Real.exp_pos _).le
  | bulk b u =>
    have hu : ‖u‖ = 1 := hw
    simp only [Perturbation.variableDirection, Perturbation.decayWeight, stepCoordinates]
    split_ifs with h1 h2 h2
    · rw [(Subtype.ext h2.symm : (⟨(x, i), h1⟩ : ↥(chordBonds (finiteCells F))) = b)]
      simpa only [Pi.single_eq_same] using (ExponentBoundSteps.norm_toImaginary u).trans_le hu.le
    · have hb : (⟨(x, i), h1⟩ : ↥(chordBonds (finiteCells F))) ≠ b := fun e => h2 (by rw [← e])
      rw [Pi.single_eq_of_ne hb, BondCoordinates.toImaginary_zero]; simp
    · simp
    · simp
section
variable {F : BlockFrame} {p : ℕ}
theorem Perturbation.decayWeight_nonneg (w : Perturbation F) (r : ℝ) (x : F.Site F.depth)
    (i : Fin 4) : 0 ≤ w.decayWeight r x i := by
  cases w with
  | bulk b u =>
    simp only [Perturbation.decayWeight]
    split_ifs <;> norm_num
  | top c X => exact (Real.exp_pos _).le
theorem Perturbation.decayWeight_le_one (w : Perturbation F) {r : ℝ} (hr : 0 ≤ r)
    (x : F.Site F.depth) (i : Fin 4) : w.decayWeight r x i ≤ 1 :=
  (w.decayWeight_le_exp r x i).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (Nat.cast_nonneg _))))
theorem iteratedFDeriv_interpolatedFrame_single_eq {s a ρA : ℝ} {m : ℕ} {V : F.GaugeField F.top}
    {w : Fin p → Perturbation F} {d : F.Site F.depth × Fin 4} {q : ℕ} (J : Fin q → Fin p)
    (hc : ContDiffAt ℝ q (fun τ => interpolatedFrame s a ρA m d (perturbedTop V w τ)) 0) : iteratedFDeriv ℝ q
    (fun τ => interpolatedFrame s a ρA m d (perturbedTop V w τ)) 0 (fun e => Pi.single (J e) 1) = bondDeriv
    (interpolatedFrame s a ρA m d) V ((fun l => (w l).topBond) ∘ J) ((fun l => (w l).topDirection) ∘ J) := by
  exact Subfamily.iteratedFDeriv_bondSpread_subfamily (interpolatedFrame s a ρA m d)
    V (fun l => (w l).topBond) (fun l => (w l).topDirection) J hc
theorem norm_iteratedFDeriv_interpolatedFrame_le {K : ℕ → ℝ} {s a ρA r : ℝ} {m : ℕ}
    {V : F.GaugeField F.top} {w : Fin p → Perturbation F} (hK : ∀ k, 0 ≤ K k) (hr : 0 ≤ r) (hunit : ∀ l, (w l).IsUnit)
    {x : F.Site F.depth} {i : Fin 4} (hA : IsBondAnalyticAt (interpolatedFrame s a ρA m (x, i)) V)
    (hdec : ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4) (X' : Fin k → imaginaryQuaternions),
      1 ≤ k → AreUnitVectors X' → ‖bondDeriv (interpolatedFrame s a ρA m (x, i)) V c' X'‖ ≤
          K k * Real.exp (-(r * bondListDistance (enclosingCell x) c')))
    {q : ℕ} (J : Fin q → Fin p) (l : Fin q) :
    ‖iteratedFDeriv ℝ q (fun τ => interpolatedFrame s a ρA m (x, i) (perturbedTop V w τ)) 0
        (fun e => Pi.single (J e) 1)‖ ≤ K q * (w (J l)).decayWeight r x i := by
  rw [iteratedFDeriv_interpolatedFrame_single_eq (w := w) J
    (hA p (fun l => (w l).topBond) (fun l => (w l).topDirection)).contDiffAt]
  by_cases hall : ∀ e, (w (J e)).topDirection ≠ 0
  · have hu : AreUnitVectors ((fun l => (w l).topDirection) ∘ J) := fun e => by
      have h1 := hunit (J e); have h2 := hall e
      simp only [Function.comp]
      cases h3 : w (J e) with
      | bulk b u => rw [h3] at h2; exact (h2 rfl).elim
      | top c X => rw [h3] at h1; exact h1
    have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 fun e => by subst e; exact l.elim0
    refine (hdec q _ _ hq hu).trans (mul_le_mul_of_nonneg_left ?_ (hK q)); have hl := hall l
    cases h3 : w (J l) with
    | bulk b u => rw [h3] at hl; exact (hl rfl).elim
    | top c X =>
      simp only [Perturbation.decayWeight]; apply Real.exp_le_exp.2
      apply neg_le_neg; apply mul_le_mul_of_nonneg_left _ hr
      suffices h4 : cellSupDist (enclosingCell x) c.1 ≤
          bondListDistance (enclosingCell x) ((fun l => (w l).topBond) ∘ J) by exact_mod_cast h4
      · rw [(show c = ((fun l => (w l).topBond) ∘ J) l from by
          simp [Function.comp, h3, Perturbation.topBond])]
        exact Finset.le_sup
          (f := fun l' => cellSupDist (enclosingCell x) ((((fun l => (w l).topBond) ∘ J) l').1)) (Finset.mem_univ l)
  · push Not at hall; obtain ⟨e₀, he₀⟩ := hall
    let X := (fun l => (w l).topDirection) ∘ J
    let b : Fin q → ℝ := fun e => if e = e₀ then 0 else 1
    have hX : (fun e => b e • X e) = X := funext fun e => by
      by_cases h : e = e₀
      · subst e; simp [b, X, he₀]
      · simp [b, h]
    have h0 := bondDeriv_scale_directions (interpolatedFrame s a ρA m (x, i)) V ((fun l => (w l).topBond) ∘ J) X b
    rw [hX, Finset.prod_eq_zero (Finset.mem_univ e₀) (show b e₀ = 0 by simp [b]), zero_smul] at h0
    unfold X at h0
    simpa only [h0, norm_zero] using! mul_nonneg (hK q) ((w (J l)).decayWeight_nonneg r x i)
open GaugeAlongMotion (coordinateCombination coordinateCombination_apply coordinateCombination_single)

def bulkLinearPart (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) : (Fin p →
    ℝ) →L[ℝ] imaginaryQuaternions := coordinateCombination fun l => stepCoordinates (w l).variableDirection x i
theorem stepCoordinates_perturbedVariable (η : StepVariable (finiteCells F))
    (w : Fin p → Perturbation F) (τ : Fin p → ℝ) (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (perturbedVariable η w τ) x i = stepCoordinates η x i + bulkLinearPart w x i τ := by
  change stepCoordinateMap (finiteCells F) x i (perturbedVariable η w τ) = _
  simp only [perturbedVariable, map_add, map_sum, map_smul, bulkLinearPart,
    coordinateCombination_apply] <;> rfl
def crossingLinearPart (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) :
    (Fin p → ℝ) →L[ℝ] imaginaryQuaternions :=
  if IsCrossingBond (x, i) then
    coordinateCombination fun l =>
      if (w l).topBond = (enclosingCell x, i) then (w l).topDirection else 0
  else 0
theorem crossingLinearPart_apply (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) (τ : Fin p → ℝ) :
    crossingLinearPart w x i τ = if IsCrossingBond (x, i) then
      bondSpread (fun l => (w l).topBond) (fun l => (w l).topDirection) τ (enclosingCell x) i
    else 0 := by
  by_cases h : IsCrossingBond (x, i) <;> simp [crossingLinearPart, coordinateCombination_apply, h, bondSpread, smul_ite]
theorem crossingLinearPart_single (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) (l : Fin p) :
    crossingLinearPart w x i (Pi.single l 1) = if IsCrossingBond (x, i) then
      (if (w l).topBond = (enclosingCell x, i) then (w l).topDirection else 0) else 0 := by
  by_cases h : IsCrossingBond (x, i) <;> simp [crossingLinearPart, h, coordinateCombination_single]
def bondExponents (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F))
    (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) (τ : Fin p → ℝ) :
    imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions :=
  (interpolatedFrame s a ρA m (x, i) (perturbedTop V w τ) + (stepCoordinates η x i + bulkLinearPart w x i τ),
    0 + crossingLinearPart w x i τ, interpolatedCoords s a ρA m V η x i)
theorem norm_iteratedFDeriv_bondExponents_le {K : ℕ → ℝ} {s a ρA r : ℝ} {m n : ℕ}
    {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)} {w : Fin p → Perturbation F}
    (hK : ∀ k, 0 ≤ K k) (hr : 0 ≤ r) (hunit : ∀ l, (w l).IsUnit)
    {x : F.Site F.depth} {i : Fin 4} (hA : IsBondAnalyticAt (interpolatedFrame s a ρA m (x, i)) V)
    (hdec : ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4) (X' : Fin k → imaginaryQuaternions),
      1 ≤ k → AreUnitVectors X' → ‖bondDeriv (interpolatedFrame s a ρA m (x, i)) V c' X'‖ ≤
          K k * Real.exp (-(r * bondListDistance (enclosingCell x) c'))) :
    ContDiffAt ℝ n (bondExponents s a ρA m V η w x i) 0 ∧ ∀ (q : ℕ) (J : Fin q → Fin p) (l : Fin q), q ≤ n →
      ‖iteratedFDeriv ℝ q (bondExponents s a ρA m V η w x i) 0 (fun e => Pi.single (J e) 1)‖ ≤
        (K q + 1) * (w (J l)).decayWeight r x i := by
  have hh (N : ℕ) : ContDiffAt ℝ N (fun τ => interpolatedFrame s a ρA m (x, i) (perturbedTop V w τ))
    (0 : Fin p → ℝ) := (hA p (fun l => (w l).topBond) (fun l => (w l).topDirection)).contDiffAt
  have haff (N : ℕ) : ContDiffAt ℝ N (fun τ => stepCoordinates η x i + bulkLinearPart w x i τ)
    (0 : Fin p → ℝ) := contDiffAt_const.add (bulkLinearPart w x i).contDiff.contDiffAt
  have hcr (N : ℕ) : ContDiffAt ℝ N (fun τ => (0 : imaginaryQuaternions) + crossingLinearPart w x i τ)
    (0 : Fin p → ℝ) := contDiffAt_const.add (crossingLinearPart w x i).contDiff.contDiffAt
  have hβ (N : ℕ) : ContDiffAt ℝ N (bondExponents s a ρA m V η w x i) 0 :=
    ((hh N).add (haff N)).prodMk ((hcr N).prodMk contDiffAt_const)
  refine ⟨hβ n, fun q J l _ => ?_⟩
  set v : Fin q → Fin p → ℝ := fun e => Pi.single (J e) 1 with hv
  have hw0 := (w (J l)).decayWeight_nonneg r x i
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 fun e => by subst e; exact l.elim0
  have h1 : ‖iteratedFDeriv ℝ q (fun τ => stepCoordinates η x i + bulkLinearPart w x i τ) 0 v‖ ≤
      (w (J l)).decayWeight r x i := by
    refine GaugeAlongMotion.norm_iteratedFDeriv_affine_single_le (stepCoordinates η x i) (bulkLinearPart w x i) J l hw0 ?_
    · simp only [bulkLinearPart, coordinateCombination_single]
      exact norm_stepCoordinates_variableDirection_le (w (J l)) (hunit _) r x i
  have h2 : ‖iteratedFDeriv ℝ q (fun τ => (0 : imaginaryQuaternions) + crossingLinearPart w x i τ)
      0 v‖ ≤ (w (J l)).decayWeight r x i := by
    refine GaugeAlongMotion.norm_iteratedFDeriv_affine_single_le (0) (crossingLinearPart w x i) J l hw0 ?_
    · classical
      simp only [crossingLinearPart_single]; split_ifs with h3 h4
      · have hu := hunit (J l)
        cases h5 : w (J l) with
        | bulk b u => simpa [h5, Perturbation.topDirection] using (by simpa [h5] using hw0)
        | top c X =>
          rw [h5] at hu h4; have hc : c = (enclosingCell x, i) := h4
          have hu' : ‖X‖ = 1 := hu; subst hc
          simp [Perturbation.topDirection, Perturbation.decayWeight, BlockLines.cellSupDist_self, hu']
      · simpa using hw0
      · simpa using hw0
  have hfr := norm_iteratedFDeriv_interpolatedFrame_le (s := s) (a := a) (ρA := ρA) (m := m) hK hr hunit hA hdec J l
  have hc : ContDiffAt ℝ q (fun _ : Fin p → ℝ => interpolatedCoords s a ρA m V η x i) 0 := contDiffAt_const
  have hp := GaugeAlongMotion.iteratedFDeriv_prodMk_apply ((hh q).add (haff q)) ((hcr q).prodMk hc) v
  rw [GaugeAlongMotion.iteratedFDeriv_prodMk_apply (hcr q) hc v,
    iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp hq1), fun_iteratedFDeriv_add_apply (hh q) (haff q)] at hp
  unfold bondExponents; rw [hp]
  simp only [Prod.norm_def, ContinuousMultilinearMap.add_apply]; refine max_le ?_ (max_le ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    calc _ ≤ K q * (w (J l)).decayWeight r x i + (w (J l)).decayWeight r x i := add_le_add hfr h1
      _ = _ := by ring
  · exact h2.trans (by nlinarith [hK q])
  · simpa using mul_nonneg (add_nonneg (hK q) zero_le_one) hw0
theorem bondExponents_zero (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (w : Fin p → Perturbation F) (x : F.Site F.depth) (i : Fin 4) :
    bondExponents s a ρA m V η w x i 0 = diagonalTriple (interpolatedCoords s a ρA m V η x i) := by
  simp only [bondExponents, (show perturbedTop V w 0 = V from by
    simp only [perturbedTop]
    rw [leftTranslate_bondSpread_at_zero]), map_zero, add_zero]
  rfl
end
theorem motionAboveFrameStatement_proof : motionAboveFrameStatement := fun n K hK => by
  obtain ⟨Lg, U, Ce, hU, hCe, hdiag, -, hexp, hzero, -, hfd, han, hLip⟩ := conjugatedExpLogSmooth_holds
  let ι : imaginaryQuaternions →L[ℝ] imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions :=
    (ContinuousLinearMap.id ℝ imaginaryQuaternions).prod
      ((0 : imaginaryQuaternions →L[ℝ] imaginaryQuaternions).prod (ContinuousLinearMap.id ℝ imaginaryQuaternions))
  have hcompact : IsCompact (ι '' Metric.closedBall 0 1) := (isCompact_closedBall 0 1).image ι.continuous
  obtain ⟨B, hB0, hB⟩ :=
    ScaleDerivatives.exists_uniform_derivative_bound (n := n) (F := Lg) hcompact (by
      rintro _ ⟨v, _, rfl⟩
      exact (han v).contDiffAt)
  let A₀ : ℕ → ℝ := fun q => K q + 1; have hA₀ (q) : 0 ≤ A₀ q := add_nonneg (hK q) zero_le_one
  let M : ℕ → ℝ := fun r => ∑ c : OrderedFinpartition r, B * ∏ m, A₀ (c.partSize m)
  have hM (q) : 0 ≤ M q := Finset.sum_nonneg fun c _ => mul_nonneg hB0.le (Finset.prod_nonneg fun m _ => hA₀ _)
  let M' : ℕ → ℝ := fun q => M q + Ce * (K 1 + 1)
  have hM' (q) : 0 ≤ M' q := add_nonneg (hM q) (mul_nonneg hCe (add_nonneg (hK 1) zero_le_one))
  refine ⟨M', hM', ?_⟩; intro F s a ρA r m p V η w hper hr hchart hsmall hA hdec hunit
  have hne (i) : NeZero (F.period F.depth i) := ⟨hper i⟩; let Θ := bondExponents s a ρA m V η w
  have hΘ0 (x i) : Θ x i 0 = diagonalTriple (interpolatedCoords s a ρA m V η x i) :=
    bondExponents_zero s a ρA m V η w x i
  have hLg (x i) : ContDiffAt ℝ n Lg (Θ x i 0) := by rw [hΘ0]; exact (han _).contDiffAt
  have hΘ (x) (i) (ht : ¬ IsAxialTreeBond (x, i)) : ContDiffAt ℝ n (Θ x i) 0 ∧
      ∀ (q : ℕ) (J : Fin q → Fin p) (l : Fin q), q ≤ n →
        ‖iteratedFDeriv ℝ q (Θ x i) 0 fun e => Pi.single (J e) 1‖ ≤ A₀ q * (w (J l)).decayWeight r x i := by
    have hd := hchart (x, i) ht
    exact norm_iteratedFDeriv_bondExponents_le (η := η) hK hr hunit (hA _ hd) (hdec _ hd)
  let α : (Fin p → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions := fun τ x i =>
    if IsAxialTreeBond (x, i) then 0 else Lg (Θ x i τ)
  have hfun (x) (i) (ht : ¬ IsAxialTreeBond (x, i)) : (fun τ => α τ x i) = Lg ∘ Θ x i := funext fun τ => by
      simp [α, ht]
  have hfun0 : ∀ x i, IsAxialTreeBond (x, i) → (fun τ => α τ x i) = fun _ => 0 := fun x i ht => funext fun τ => by
    simp [α, ht]
  have hαs (x) (i) : ContDiffAt ℝ n (fun τ => α τ x i) 0 := by
    by_cases ht : IsAxialTreeBond (x, i)
    · rw [hfun0 x i ht]; exact contDiffAt_const
    · rw [hfun x i ht]; exact ContDiffAt.comp (0 : Fin p → ℝ) (hLg x i) (hΘ x i ht).1
  have hα0 (x) (i) : α 0 x i = 0 := by
    by_cases ht : IsAxialTreeBond (x, i)
    · simp [α, ht]
    · simp [α, ht, hΘ0, hzero]
  have hev : ∀ᶠ τ in 𝓝 (0 : Fin p → ℝ), ∀ x i, ¬ IsAxialTreeBond (x, i) → Θ x i τ ∈ U := by
    rw [Filter.eventually_all]; intro x; rw [Filter.eventually_all]
    intro i
    if ht : IsAxialTreeBond (x, i) then exact Filter.Eventually.of_forall fun τ h => (h ht).elim else ?neg
    · have hc : ContinuousAt (Θ x i) 0 := (hΘ x i ht).1.continuousAt
      have h1 : Θ x i ⁻¹' U ∈ 𝓝 (0 : Fin p → ℝ) := hc.preimage_mem_nhds (by rw [hΘ0]; exact hU.mem_nhds (hdiag _))
      exact Filter.mem_of_superset h1 fun τ h _ => h
  refine ⟨α, hα0, hαs, fun x i ht τ => by simp [α, ht], ?_, ?_, ?_⟩
  · filter_upwards [hev] with τ hτ
    funext x i
    show chartedField (interpolatedCoords s a ρA m (perturbedTop V w τ) (perturbedVariable η w τ))
      (perturbedTop V w τ) x i = expUnit (α τ x i) * chartedField (interpolatedCoords s a ρA m V η) V x i
    by_cases ht : IsAxialTreeBond (x, i)
    · simp [chartedField, (ht.1 : ¬ IsCrossingBond (x, i)), ht, α, TorusFields.expUnit_zero]
    · have hU' := hτ x i ht
      set a₁ : imaginaryQuaternions := (bondExponents s a ρA m V η w x i τ).1 with ha₁
      set a₂ : imaginaryQuaternions := (bondExponents s a ρA m V η w x i τ).2.1 with ha₂
      have hα : expUnit (α τ x i) = expUnit a₁ * expUnit a₂ * (expUnit (interpolatedCoords s a ρA m V η x i))⁻¹ := by
        simp only [α, if_neg ht]; exact hexp _ hU'
      have ha₁' : interpolatedCoords s a ρA m (perturbedTop V w τ) (perturbedVariable η w τ) x i = a₁ := by
        simp only [ha₁, bondExponents, interpolatedCoords]; rw [stepCoordinates_perturbedVariable]
      have ha₂' : a₂ = crossingLinearPart w x i τ := by simp only [ha₂, bondExponents, zero_add]
      rw [hα]; by_cases hcr : IsCrossingBond (x, i)
      · have h2 : a₂ = bondSpread (fun l => (w l).topBond) (fun l => (w l).topDirection) τ
            (enclosingCell x) i := by rw [ha₂', crossingLinearPart_apply, if_pos hcr]
        simp only [chartedField, if_pos hcr, ha₁']
        have h3 : perturbedTop V w τ (enclosingCell x) i = expUnit a₂ * V (enclosingCell x) i := by rw [h2]; rfl
        rw [h3]; group
      · have h2 : a₂ = 0 := by rw [ha₂', crossingLinearPart_apply, if_neg hcr]
        simp only [chartedField, if_neg hcr, if_neg ht, ha₁', h2, TorusFields.expUnit_zero]; group
  · intro q e x i l hq; by_cases ht : IsAxialTreeBond (x, i)
    · have hq1 : q ≠ 0 := fun h => by subst h; exact l.elim0
      simp only [motionComponent]; rw [hfun0 x i ht, iteratedFDeriv_const_of_ne hq1]
      simpa using mul_nonneg (hM' q) ((w (e l)).decayWeight_nonneg r x i)
    · simp only [motionComponent]; rw [hfun x i ht]
      have h1 := GaugeAlongMotion.norm_iteratedFDeriv_comp_single_le (g := Lg) (β := Θ x i) (x := 0) (n := n)
        (hLg x i) (hΘ x i ht).1 (fun l => (w l).decayWeight r x i) (fun l => (w l).decayWeight_nonneg r x i)
        (fun l => (w l).decayWeight_le_one hr x i) A₀ hA₀ (hΘ x i ht).2 e l hq
      rw [hΘ0] at h1; refine h1.trans (mul_le_mul_of_nonneg_right ?_ ((w (e l)).decayWeight_nonneg r x i))
      refine le_trans ?_ (show M q ≤ M' q from le_add_of_nonneg_right (mul_nonneg hCe (add_nonneg (hK 1) zero_le_one)))
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun m _ => hA₀ _)
      exact hB _ (c.length_le.trans hq) _ ⟨interpolatedCoords s a ρA m V η x i,
        by simpa using hsmall x i ht, rfl⟩
  · intro l c X x i hn1 hwl ht; have hd := hchart (x, i) ht
    have hn0 : ((n : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    let u : Fin p → ℝ := Pi.single l 1; let D := fderiv ℝ (Θ x i) 0 u
    have hD : ‖D‖ ≤ K 1 + 1 := by
      have h := (hΘ x i ht).2 1 (fun _ => l) 0 hn1; rw [iteratedFDeriv_one_apply] at h
      exact h.trans (mul_le_of_le_one_right (hA₀ 1) ((w l).decayWeight_le_one hr x i))
    -- At the origin the logarithm reads the sum of the frame and crossing responses.
    have hresp : fderiv ℝ Lg 0 D = bondResponse s a ρA m V c X x i := by
      have hh : ContDiffAt ℝ (1 : ℕ) (fun τ => interpolatedFrame s a ρA m (x, i) (perturbedTop V w τ))
        (0 : Fin p → ℝ) := (hA _ hd p (fun j => (w j).topBond) (fun j => (w j).topDirection)).contDiffAt
      have hb : HasFDerivAt (fun τ => stepCoordinates η x i + bulkLinearPart w x i τ)
          (bulkLinearPart w x i) (0 : Fin p → ℝ) := (bulkLinearPart w x i).hasFDerivAt.const_add _
      have hc : HasFDerivAt (fun τ => (0 : imaginaryQuaternions) + crossingLinearPart w x i τ)
          (crossingLinearPart w x i) (0 : Fin p → ℝ) := (crossingLinearPart w x i).hasFDerivAt.const_add _
      have hθ := ((hh.differentiableAt (by norm_num)).hasFDerivAt.add hb).prodMk
        (hc.prodMk (hasFDerivAt_const (interpolatedCoords s a ρA m V η x i) (0 : Fin p → ℝ)))
      have hθ' : fderiv ℝ (Θ x i) 0 = _ := hθ.fderiv
      have hf := iteratedFDeriv_interpolatedFrame_single_eq (s := s) (a := a) (ρA := ρA) (m := m)
        (V := V) (w := w) (d := (x, i)) (fun _ : Fin 1 => l) hh
      simp only [Function.comp_def, hwl, Perturbation.topBond, Perturbation.topDirection,
        iteratedFDeriv_one_apply] at hf
      have hz : bulkLinearPart w x i u = 0 := by
        rw [show u = Pi.single l 1 from rfl, bulkLinearPart, GaugeAlongMotion.coordinateCombination_single, hwl]
        exact _root_.YangMills.SharedProofs.stepCoordinates_zero x i
      rw [hfd]
      simp only [D, hθ', ContinuousLinearMap.prod_apply, _root_.zero_apply, _root_.add_apply, hz, add_zero, sub_zero]
      rw [show u = Pi.single l 1 from rfl, hf, crossingLinearPart_single, hwl]
      by_cases h₁ : IsCrossingBond (x, i) <;> simp [bondResponse, Perturbation.topBond,
        Perturbation.topDirection, h₁]
      split_ifs with heq
      · exact if_pos heq
      · exact if_neg heq
    have hv := hsmall x i ht; simp only [motionComponent, iteratedFDeriv_one_apply]
    rw [hfun x i ht, fderiv_comp 0 ((hLg x i).differentiableAt hn0) ((hΘ x i ht).1.differentiableAt hn0),
      ContinuousLinearMap.comp_apply, hΘ0, ← hresp]
    refine (hLip _ D hv).trans ((mul_le_mul_of_nonneg_left hD (mul_nonneg hCe (norm_nonneg _))).trans ?_)
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hM 0)) (norm_nonneg _)
end Estimates
end YangMills.Construction
end
