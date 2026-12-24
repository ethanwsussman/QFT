import YangMills.Polymers.Frames.KernelsOfTheChartEnergy
import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
namespace YangMills.Construction.ChartResponse
open BlockAverages ColdStepAtMirrorFrames
def CellAndContourComparison (a : ℝ) (L : ℕ) (c : ColdChainParameters) (C : ℝ) : Prop :=
  ∀ (F F' : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ), 1 ≤ r → IsBlockTorus L F → IsBlockTorus L F' →
    F'.depth = F.depth → IsAdmissibleChartPoint L c.σA w V → IsAdmissibleChartPoint L c.σA w' V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r →
    (∀ (h o : Fin 4 → ℤ) (i : Fin 4), WithinRadius r h → o ∈ centredCube L →
      fineBondAt Y h o i ∈ chordBonds (finiteCells F) → w (fineBondAt Y h o i).1 i = w' (fineBondAt Y' h o i).1 i) →
    |cellEnergyShare a Y w V - cellEnergyShare a Y' w' V'| ≤ C * Real.exp (-(c.δ₁ * r)) ∧
    ∀ (g : Fin 4 → ℤ) (d : Fin 4), WithinRadius r g → WithinRadius r (g + Pi.single d 1) →
      contourAverage (chartedField w V) ((Y + siteOfCoords F.top g, d) : F.Site (F.depth + 1) × Fin 4) =
        contourAverage (chartedField w' V') ((Y' + siteOfCoords F'.top g, d) : F'.Site (F'.depth + 1) × Fin 4)

def SharesAndContoursAgreeOnTwoTori : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤
    a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℝ, 0 < C ∧ CellAndContourComparison a L c C

def HessianEntryLipschitz : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℝ, 0 < C ∧
      ∀ (F : BlockFrame) (w u : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
        (v : F.Site F.top → Fin 4 → imaginaryQuaternions)
        (Bt : Finset (F.Site F.depth × Fin 4)) (Bn : Finset (F.Site F.top × Fin 4))
        (p q : F.Site F.depth × Fin 4 × imaginaryQuaternions),
        IsBlockTorus L F → ‖p.2.2‖ = 1 → ‖q.2.2‖ = 1 → (∀ b, b ∉ Bt → u b.1 b.2 = 0) → (∀ b, b ∉ Bn → v b.1 b.2 = 0) →
        (∀ (θ : F.Site F.depth → Fin 4 → ℝ) (ϑ : F.Site F.top → Fin 4 → ℝ), (∀ z i, 0 ≤ θ z i ∧ θ z i ≤ 1) →
          (∀ y i, 0 ≤ ϑ y i ∧ ϑ y i ≤ 1) → IsAdmissibleChartPoint L c.σA (fun z i => w z i + θ z i • u z i)
            (leftTranslate (fun y i => ϑ y i • v y i) V)) →
        |chartMixedDeriv a (fun z i => w z i + u z i) (leftTranslate v V) ![Sum.inl p, Sum.inl q] -
            chartMixedDeriv a w V ![Sum.inl p, Sum.inl q]| ≤
          ∑ b ∈ Bt, C * Real.exp (-(c.δ₁ * (max (cellSupDist (enclosingCell p.1) (enclosingCell q.1))
              (cellSupDist (enclosingCell p.1) (enclosingCell b.1)) : ℕ))) * ‖u b.1 b.2‖ +
            ∑ b ∈ Bn, C * Real.exp (-(c.δ₁ * (max (cellSupDist (enclosingCell p.1) (enclosingCell q.1))
              (cellSupDist (enclosingCell p.1) b.1) : ℕ))) * ‖v b.1 b.2‖
end YangMills.Construction.ChartResponse

noncomputable section
namespace YangMills.Construction.DirectionalDerivatives
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
def evalAlong (Φ : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → F.GaugeField F.top → ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {k : ℕ}
    (q : Fin k → ChartDirection F) (σ : Fin k → ℝ) : ℝ := Φ (fun x i => w x i + ∑ l,
    σ l • directionCoordinate (q l) x i) (leftTranslate (fun y i => ∑ l, σ l • directionMove (q l) y i) V)
def mixedDerivAlong (Φ : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → F.GaugeField F.top → ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {k : ℕ}
    (q : Fin k → ChartDirection F) : ℝ := iteratedFDeriv ℝ k (evalAlong Φ w V q) 0 fun l => Pi.single l 1
def shiftCoordinates (r : ChartDirection F) (θ : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + θ • directionCoordinate r x i
def shiftField (r : ChartDirection F) (θ : ℝ) (V : F.GaugeField F.top) : F.GaugeField F.top :=
  leftTranslate (fun y i => θ • directionMove r y i) V
private def embedTail : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun l : Fin 3 =>
    (![0, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] : Fin 3 → ((Fin 2 → ℝ) →L[ℝ] ℝ)) l
private theorem embedTail_apply (σ : Fin 2 → ℝ) : embedTail σ = ![0, σ 0, σ 1] := by
  ext l
  fin_cases l <;> simp [embedTail]
theorem mixedDerivLipschitz :
  ∀ (F : BlockFrame) (Φ : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → F.GaugeField F.top → ℝ)
      (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
      (p q : F.Site F.depth × Fin 4 × imaginaryQuaternions) (r : ChartDirection F) (B t : ℝ), 0 ≤ t →
      (∀ θ, 0 ≤ θ → θ ≤ t →
        AnalyticAt ℝ (evalAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q]) 0 ∧
        |mixedDerivAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q]| ≤ B) →
      |mixedDerivAlong Φ (shiftCoordinates r t w) (shiftField r t V) ![Sum.inl p, Sum.inl q] -
        mixedDerivAlong Φ w V ![Sum.inl p, Sum.inl q]| ≤ B * t := by
  intro F Φ w V p q r B t ht hk; set g := evalAlong Φ w V ![r, Sum.inl p, Sum.inl q] with hg
  have hshift (θ) : evalAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q] =
      fun σ => g (σ + ![θ, 0, 0]) := funext fun σ => by
    unfold g evalAlong shiftCoordinates shiftField; congr 1
    · funext x i
      simp only [Fin.sum_univ_three, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [add_zero]; module
    · funext y i
      simp only [leftTranslate, Fin.sum_univ_three, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [add_zero, directionMove, smul_zero, ← mul_assoc, ← expUnit_line_add]
  have hanalytic (θ) (h0 : 0 ≤ θ) (h1 : θ ≤ t) : AnalyticAt ℝ g ![θ, 0, 0] := by
    have h := (hk θ h0 h1).1; rw [hshift] at h
    have hs : AnalyticAt ℝ (fun σ : Fin 3 → ℝ => σ - ![θ, 0, 0]) ![θ, 0, 0] := analyticAt_id.sub analyticAt_const
    simpa only [Function.comp_def, sub_add_cancel] using h.comp_of_eq hs (by simp)
  set m2 : Fin 2 → (Fin 3 → ℝ) := fun l => Pi.single l.succ 1 with hm2
  have hthird (θ) : mixedDerivAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q] =
      fderiv ℝ (iteratedFDeriv ℝ 2 g) ![θ, 0, 0] (Pi.single 0 1) m2 := by
    rw [mixedDerivAlong, hshift, iteratedFDeriv_comp_add_right, iteratedFDeriv_succ_apply_left]
    simp only [zero_add]; rfl
  have hsecond : ∀ θ, 0 ≤ θ → θ ≤ t → mixedDerivAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![Sum.inl p, Sum.inl q] =
      iteratedFDeriv ℝ 2 g ![θ, 0, 0] m2 := fun θ h0 h1 => by
    unfold mixedDerivAlong
    have e1 : evalAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![Sum.inl p, Sum.inl q] =
        evalAlong Φ (shiftCoordinates r θ w) (shiftField r θ V)
          ![r, Sum.inl p, Sum.inl q] ∘ embedTail := funext fun σ => by
      simp [Function.comp_apply, embedTail_apply, evalAlong, Fin.sum_univ_two, Fin.sum_univ_three, directionMove]
    rw [hshift] at e1
    have ha : AnalyticAt ℝ (fun y => g (y + ![θ, 0, 0])) (embedTail 0) := by
      simpa only [hshift, map_zero] using (hk θ h0 h1).1
    rw [e1, iteratedFDeriv_two_apply, LineCalculus.second_fderiv_comp_clm embedTail (x := 0) ha.contDiffAt]
    have e3 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) 2 ![θ, 0, 0] 0; rw [zero_add] at e3
    rw [← e3, iteratedFDeriv_two_apply, map_zero]
    have e4 (l : Fin 2) : embedTail (Pi.single l 1) = m2 l := by
      rw [embedTail_apply, hm2]
      fin_cases l <;> ext j <;> fin_cases j <;> simp
    rw [e4 0, e4 1]
  have hline (θ : ℝ) : HasDerivAt (fun u : ℝ => (![u, 0, 0] : Fin 3 → ℝ)) (Pi.single 0 1) θ := hasDerivAt_pi.2 fun i => by
    fin_cases i
    · simpa using! hasDerivAt_id θ
    all_goals simpa using hasDerivAt_const θ (0 : ℝ)
  set D : ℝ → ℝ := fun θ => iteratedFDeriv ℝ 2 g ![θ, 0, 0] m2 with hD
  have hder (θ) (hθ : θ ∈ Set.Icc (0 : ℝ) t) : HasDerivAt D
      (mixedDerivAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q]) θ := by
    rw [hthird]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) ![θ, 0, 0] :=
      (hanalytic θ hθ.1 hθ.2).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (WithTop.coe_lt_top _))
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ m2).hasFDerivAt.comp_hasDerivAt θ
      (hd.hasFDerivAt.comp_hasDerivAt θ (hline θ))
  have h0 : mixedDerivAlong Φ w V ![Sum.inl p, Sum.inl q] = D 0 := by
    have hw : shiftCoordinates r 0 w = w := funext fun x => funext fun i => by simp [shiftCoordinates]
    have hV : shiftField r 0 V = V := funext fun y => funext fun i => by simp [shiftField, leftTranslate, expUnit_at_zero]
    simpa only [hw, hV] using hsecond 0 le_rfl ht
  rw [h0, hsecond t ht le_rfl]; change |D t - D 0| ≤ B * t
  simpa only [Real.norm_eq_abs, sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := 0) (b := t)
    (C := B) (f' := fun θ => mixedDerivAlong Φ (shiftCoordinates r θ w) (shiftField r θ V) ![r, Sum.inl p, Sum.inl q])
    (fun θ hθ => (hder θ hθ).hasDerivWithinAt) (fun θ hθ => (hk θ hθ.1 hθ.2.le).2) t (Set.right_mem_Icc.2 ht)
end YangMills.Construction.DirectionalDerivatives
end
namespace YangMills.Construction.ChartResponse
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.DirectionalDerivatives
variable {F : BlockFrame}
private theorem max_cellSupDist_le_directionDiameter_aux (p q : F.Site F.depth × Fin 4 × imaginaryQuaternions)
    (r : ChartDirection F) :
    max (cellSupDist (enclosingCell p.1) (enclosingCell q.1)) (cellSupDist (enclosingCell p.1) (directionCell r)) ≤
      directionDiameter (![r, Sum.inl p, Sum.inl q] : Fin 3 → ChartDirection F) := by
  set l : Fin 3 → ChartDirection F := ![r, Sum.inl p, Sum.inl q] with hl
  have key (i j : Fin 3) : cellSupDist (directionCell (l i)) (directionCell (l j)) ≤ directionDiameter l := by
    have h5 := Finset.le_sup (f := fun l' : Fin 3 => cellSupDist (directionCell (l i)) (directionCell (l l')))
      (Finset.mem_univ j)
    exact h5.trans (Finset.le_sup (f := fun k : Fin 3 => Finset.univ.sup fun l' : Fin 3 =>
      cellSupDist (directionCell (l k)) (directionCell (l l'))) (Finset.mem_univ i) :)
  exact max_le (key 1 2) (key 1 0)
theorem hessianEntryLipschitz_of_kernelBound (hK : ChartEnergyKernelBound)
    : HessianEntryLipschitz := fun a L c ha hL hL0 hc => by
  obtain ⟨Ck, hCk, hker⟩ := hK a L c ha hL hL0 hc
  have hδ : 0 < c.δ₁ := hc.positivity.1
  refine ⟨Ck 3, hCk 3, fun F w u V v Bt Bn p q hF hp hq hu hv hpts => ?_⟩
  classical
  have one (w₁ : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V₁ : F.GaugeField F.top) (r : ChartDirection F)
      (t : ℝ) (ht : 0 ≤ t) (hr : ‖directionVector r‖ = 1)
      (hs : ∀ θ, 0 ≤ θ → θ ≤ t → IsAdmissibleChartPoint L c.σA (shiftCoordinates r θ w₁) (shiftField r θ V₁)) :
      |chartMixedDeriv a (shiftCoordinates r t w₁) (shiftField r t V₁) ![Sum.inl p, Sum.inl q] -
        chartMixedDeriv a w₁ V₁ ![Sum.inl p, Sum.inl q]| ≤
        Ck 3 * Real.exp (-(c.δ₁ * (max (cellSupDist (enclosingCell p.1) (enclosingCell q.1))
          (cellSupDist (enclosingCell p.1) (directionCell r)) : ℕ))) * t := by
    refine mixedDerivLipschitz F (chartedEnergy a) w₁ V₁ p q r _ t ht fun θ h0 h1 => ?_
    obtain ⟨h2, h3⟩ := hker F _ _ hF (hs θ h0 h1) 3 ![r, Sum.inl p, Sum.inl q]; refine ⟨h2, ?_⟩
    have hu' (l) : ‖directionVector ((![r, Sum.inl p, Sum.inl q] : Fin 3 → ChartDirection F) l)‖ = 1 := by
      fin_cases l
      · simpa using hr
      · simpa [directionVector] using hp
      · simpa [directionVector] using hq
    refine (h3 (by norm_num) hu').trans ?_
    have hd' : ((max (cellSupDist (enclosingCell p.1) (enclosingCell q.1))
        (cellSupDist (enclosingCell p.1) (directionCell r)) : ℕ) : ℝ) ≤
        (directionDiameter (![r, Sum.inl p, Sum.inl q] : Fin 3 → ChartDirection F) : ℝ) := by
      exact_mod_cast (max_cellSupDist_le_directionDiameter_aux p q r)
    have h4 := (hCk 3).le
    unfold chartMixedDeriv at *
    gcongr
  set P : (F.Site F.depth → Fin 4 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions :=
    fun θ z i => w z i + θ z i • u z i with hP
  set Q : (F.Site F.top → Fin 4 → ℝ) → F.GaugeField F.top :=
    fun ϑ => leftTranslate (fun y i => ϑ y i • v y i) V with hQ
  let mask {α : Type} [DecidableEq α] (A : Finset (α × Fin 4)) (x : α) (i : Fin 4) : ℝ :=
    if (x, i) ∈ A then 1 else 0
  let path {α : Type} [DecidableEq α] (A : Finset (α × Fin 4)) (b : α × Fin 4) (s : ℝ) (x : α) (i : Fin 4) :=
    if (x, i) = b then s else mask A x i
  have range {α : Type} [DecidableEq α] (A : Finset (α × Fin 4)) (x : α) (i : Fin 4) :
      0 ≤ mask A x i ∧ mask A x i ≤ 1 := by
    simp only [mask]
    split_ifs <;> norm_num
  have walk {α : Type} [DecidableEq α] (U : α → Fin 4 → imaginaryQuaternions)
      (R : (α → Fin 4 → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (S : (α → Fin 4 → ℝ) → F.GaugeField F.top) (Y : α → F.Cell)
      (hs : ∀ θ, (∀ x i, 0 ≤ θ x i ∧ θ x i ≤ 1) → IsAdmissibleChartPoint L c.σA (R θ) (S θ))
      (step : ∀ (A : Finset (α × Fin 4)) (b : α × Fin 4), b ∉ A →
        ∀ X : imaginaryQuaternions, ‖X‖ = 1 → ‖U b.1 b.2‖ • X = U b.1 b.2 →
        ∃ r : ChartDirection F, ‖directionVector r‖ = 1 ∧ directionCell r = Y b.1 ∧ ∀ s : ℝ,
          shiftCoordinates r (s * ‖U b.1 b.2‖) (R (mask A)) = R (path A b s) ∧
          shiftField r (s * ‖U b.1 b.2‖) (S (mask A)) = S (path A b s))
      (B : Finset (α × Fin 4)) : |chartMixedDeriv a (R (mask B)) (S (mask B)) ![Sum.inl p, Sum.inl q] -
       chartMixedDeriv a (R fun _ _ => 0) (S fun _ _ => 0) ![Sum.inl p, Sum.inl q]| ≤
      ∑ b ∈ B, Ck 3 * Real.exp (-(c.δ₁ * (max (cellSupDist (enclosingCell p.1) (enclosingCell q.1))
        (cellSupDist (enclosingCell p.1) (Y b.1)) : ℕ))) * ‖U b.1 b.2‖ := by
    induction B using Finset.induction_on with
    | empty => simp [mask]
    | insert b A hb ih =>
      obtain ⟨X, hX, hU⟩ := UnitSphereBounds.exists_unit_smul_of_unit p.2.2 hp (U b.1 b.2)
      obtain ⟨r, hr, hcell, hstep⟩ := step A b hb X hX hU.symm
      have h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ ‖U b.1 b.2‖ →
          IsAdmissibleChartPoint L c.σA (shiftCoordinates r θ (R (mask A))) (shiftField r θ (S (mask A))) := by
        intro θ h0 h1
        obtain ⟨s, hs0, hs1, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ θ = s * ‖U b.1 b.2‖ := by
          rcases (norm_nonneg (U b.1 b.2)).eq_or_lt with he | he
          · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm (h1.trans he.ge) h0⟩
          · exact ⟨_, div_nonneg h0 he.le, (div_le_one he).2 h1, (div_mul_cancel₀ θ he.ne').symm⟩
        rw [(hstep s).1, (hstep s).2]; refine hs _ fun x i => ?_
        by_cases hx : (x, i) = b
        · simpa [path, hx] using And.intro hs0 hs1
        · simpa [path, hx] using range A x i
      have h1 := one _ _ r _ (norm_nonneg _) hr h
      have he : path A b 1 = mask (insert b A) := by
        funext x i
        by_cases hx : (x, i) = b <;> simp [path, mask, hx]
      have ht := hstep 1; rw [one_mul, he] at ht
      rw [ht.1, ht.2, hcell] at h1
      rw [Finset.sum_insert hb]; exact (abs_sub_le _ _ _).trans (add_le_add h1 ih)
  have h1 := walk u P (fun _ => Q (fun _ _ => 0)) enclosingCell
    (fun θ hθ => hpts θ _ hθ (fun _ _ => ⟨le_rfl, zero_le_one⟩)) (by
      refine @fun A b hb X hX eX => ⟨Sum.inl (b.1, b.2, X), hX, rfl, fun s => ⟨?_, ?_⟩⟩
      · funext z i; by_cases hz : (z, i) = b
        · subst b; simp [shiftCoordinates, hP, path, mask, hb, directionCoordinate, mul_smul]
          exact congrArg (fun Z : imaginaryQuaternions => s • Z) eX
        · have hne : ¬ (b.1 = z ∧ b.2 = i) := fun h => hz (Prod.ext h.1 h.2).symm
          simp [shiftCoordinates, hP, path, hz, directionCoordinate, hne]
      · funext y i
        simp [shiftField, leftTranslate, directionMove, TorusFields.expUnit_zero]) Bt
  have h2 := walk v (fun _ => P (mask Bt)) Q id (fun ϑ => hpts _ ϑ (range Bt)) (by
      refine @fun A b hb X hX eX => ⟨Sum.inr (b.1, b.2, X), hX, rfl, fun s => ⟨?_, ?_⟩⟩
      · funext z i; simp [shiftCoordinates, directionCoordinate]
      · funext y i; by_cases hy : (y, i) = b
        · subst b
          simp [shiftField, hQ, path, mask, hb, leftTranslate, directionMove, mul_smul, TorusFields.expUnit_zero]
          exact congrArg (fun Z : imaginaryQuaternions => expUnit (s • Z)) eX
        · have hne : ¬ (b.1 = y ∧ b.2 = i) := fun h => hy (Prod.ext h.1 h.2).symm
          simp [shiftField, hQ, path, hy, leftTranslate, directionMove, hne, TorusFields.expUnit_zero]) Bn
  have e1 : P (fun z i => if (z, i) ∈ Bt then 1 else 0) = fun z i => w z i + u z i := funext fun z => funext fun i => by
    by_cases hz : (z, i) ∈ Bt
    · simp [hP, hz]
    · simp [hP, hz, hu (z, i) hz]
  have e2 : Q (fun y i => if (y, i) ∈ Bn then 1 else 0) = leftTranslate v V := by
    simp only [hQ]; congr 1; funext y i
    by_cases hz : (y, i) ∈ Bn
    · simp [hz]
    · simpa [hz] using (hv (y, i) hz).symm
  have e3 : P (fun _ _ => 0) = w := funext fun z => funext fun i => by simp [hP]
  have e4 : Q (fun _ _ => 0) = V := funext fun y => funext fun i => by
    simp [hQ, leftTranslate, TorusFields.expUnit_zero]
  simp only [mask, id_eq] at h1 h2; rw [e1, e3, e4] at h1
  rw [e1, e2, e4] at h2
  refine (abs_sub_le _ (chartMixedDeriv a (fun z i => w z i + u z i) V ![Sum.inl p, Sum.inl q]) _).trans ?_
  exact (add_le_add h2 h1).trans_eq (add_comm _ _)
end YangMills.Construction.ChartResponse
