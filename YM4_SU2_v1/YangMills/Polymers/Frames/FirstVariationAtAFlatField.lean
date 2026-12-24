import YangMills.Polymers.Contours.FieldNeighbourhoods
import YangMills.Foundations.Analysis.RealClamping
import YangMills.Polymers.Bounds.KernelsAtTheFramesBetween
namespace YangMills.Construction.ChartLipschitz
open scoped Quaternion
open YangMills.Construction.BlockAverages
theorem chartedFieldLipschitz_holds : ChartedFieldLipschitz := by
  refine ⟨QuaternionExp.expUnitLipschitzInjective_holds.1, fun F w w' V ε h h0 => ?_⟩
  have hb := ChartOverTop.chartedField_dist_le w w' V ε h h0
  exact ⟨fun x l => ChartOverTop.norm_sub_pathHolonomy_le hb l x, ChartOverTop.plaquetteDefect_le_add hb h0⟩
end YangMills.Construction.ChartLipschitz
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
section
open BlockOffsets
variable {F : BlockFrame}
def IsNearUniformAbout (s : ℝ) (R : ℕ) (V : F.GaugeField F.top) (Y : F.Cell) : Prop :=
  ∀ (r : ℕ) (b : (Fin 4 → ℤ) × Fin 4), r ≤ R → BondWithinRadius r b →
    distFromOne (V (Y + siteOfCoords F.top b.1) b.2) ≤ 3 * r * s
def nearUniformResponseAt (a ρA ε σ : ℝ) (R L : ℕ) (V : F.GaugeField F.top) (Y : F.Cell) : Prop := IsBlockTorus L F →
    (∀ i, 2 * R + 2 < F.extent i) → IsSmallCurvature (5 / 4 * σ) V → IsNearUniformAbout (5 / 4 * σ) R V Y →
    ∀ (b : F.Site F.depth × Fin 4) (e : F.Site F.top × Fin 4) (X : imaginaryQuaternions), b ∈ chordBonds
    (finiteCells F) → 4 * cellSupDist Y (enclosingCell b.1) ≤ R → 4 * cellSupDist Y e.1 ≤ R → ‖X‖ = 1 → ‖bondDeriv
    (torusCoordinate a ρA b) V ![e] ![X] - bondDeriv (torusCoordinate a ρA b) (uniformField F F.top) ![e] ![X]‖ ≤ ε
def DerivsNearUniformTop : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a →
    Odd L → c.Admissible a L → ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ (σ : ℝ)
    (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell), 0 < σ → σ ≤ σ₀ → nearUniformResponseAt a c.ρA ε σ R L V Y

def FlowBetweenFields : Prop := ∀ (F F' : BlockFrame) (T : Finset (F.Site F.depth × Fin 4)) (W : F.GaugeField F.depth)
    (W' : F'.GaugeField F'.depth) (y : F.Site F.depth) (y' : F'.Site F'.depth) (R : ℕ) (ε s σ : ℝ),
    (∀ b, b ∈ T) → (∀ i, 2 * R + 2 < F.period F.depth i) →
    (∀ i, 2 * R + 2 < F'.period F'.depth i) → 0 ≤ ε → ε ≤ 1 → IsSmallCurvature s W → s + 8 * ε < σ →
    (∀ (g : Fin 4 → ℤ) (i : Fin 4), WithinRadius R g →
      distFromOne (W' (y' + siteOfCoords F'.depth g) i * (W (y + siteOfCoords F.depth g) i)⁻¹) ≤ ε) →
    ∃ B : F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature σ (expFlow B W u)) ∧
      AgreeOnBox (expFlow B W 1) W' y y' R ∧ ∑ b ∈ T, ‖B b.1 b.2‖ ≤ 4 * (2 * (R : ℝ) + 1) ^ 4 * (2 * ε)
def CutoffNearFlatField : Prop :=
  ∀ (C₉ : ℝ) (R₁ : ℕ), 1 ≤ C₉ → 4 ≤ R₁ → ∃ (R₂ : ℕ) (σ₀ A : ℝ), R₁ ≤ R₂ ∧ 0 < σ₀ ∧ 0 ≤ A ∧
    ∀ (σ : ℝ) (F : BlockFrame) (W : F.GaugeField F.depth) (Y : F.Cell), 0 < σ → σ ≤ σ₀ →
      Odd F.blockSide → 3 ≤ F.blockSide → IsLargeCubicTorus F → IsSmallCurvature (3 / 4 * σ) W →
      (∀ b : F.Site F.depth × Fin 4, cellSupDist (enclosingCell b.1) Y ≤ R₂ + 2 →
        distFromOne (W b.1 b.2) ≤ C₉ * (1 + cellSupDist (enclosingCell b.1) Y) * σ) →
      ∃ B : F.Site F.depth → Fin 4 → imaginaryQuaternions,
        (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature σ (expFlow B (uniformField F F.depth) u)) ∧
        (∀ b : F.Site F.depth × Fin 4, cellSupDist (enclosingCell b.1) Y ≤ R₁ →
          expFlow B (uniformField F F.depth) 1 b.1 b.2 = W b.1 b.2) ∧
        ∑ b ∈ fineBonds F, ‖B b.1 b.2‖ ≤ A * (F.blockSide : ℝ) ^ 4 * σ
end

namespace NearFlatCutoff
variable {F : BlockFrame}
noncomputable def logCutoff (r : ℕ) (ε : ℝ) (d : ℕ) : ℝ :=
  min 1 (max 0 (1 - ε * (Real.log (1 + (d : ℝ)) - Real.log (1 + (r : ℝ)))))
theorem logCutoff_nonneg (r : ℕ) (ε : ℝ) (d : ℕ) : 0 ≤ logCutoff r ε d := le_min zero_le_one (le_max_left _ _)
theorem logCutoff_le_one (r : ℕ) (ε : ℝ) (d : ℕ) : logCutoff r ε d ≤ 1 := min_le_left _ _
theorem logCutoff_eq_one {r d : ℕ} {ε : ℝ} (hε : 0 < ε) (h : d ≤ r) : logCutoff r ε d = 1 := by
  refine min_eq_left (le_max_of_le_right ((le_sub_self_iff _).mpr ?_))
  exact mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr
    (Real.log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h))))
theorem logCutoff_eq_zero {r s d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hs : Real.exp (Real.log (1 + (r : ℝ)) + 1 / ε) ≤ s) (h : s ≤ d) : logCutoff r ε d = 0 := by
  have hl := (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < 1 + d)).mpr
    (hs.trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_left zero_le_one)))
  have hzero : 1 - ε * (Real.log (1 + (d : ℝ)) - Real.log (1 + (r : ℝ))) ≤ 0 := by
    rw [sub_nonpos, mul_comm, ← div_le_iff₀ hε]; linarith
  rw [logCutoff, max_eq_left hzero, min_eq_right zero_le_one]
theorem abs_logCutoff_sub_mul_le {r d e : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h1 : d ≤ e + 1) (h2 : e ≤ d + 1) :
    |logCutoff r ε d - logCutoff r ε e| * (1 + (d : ℝ)) ≤ 2 * ε := by
  let a := 1 + (d : ℝ)
  let b := 1 + (e : ℝ)
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hab : a ≤ b + 1 := by unfold a b; linarith [show (d : ℝ) ≤ e + 1 by exact_mod_cast h1]
  have hba : b ≤ a + 1 := by unfold a b; linarith [show (e : ℝ) ≤ d + 1 by exact_mod_cast h2]
  have hlog : |Real.log a - Real.log b| * a ≤ 2 := by
    have h := ExponentialPowerBounds.abs_log_sub_log_le
      (by linarith : 0 < a / 2) (by linarith : a / 2 ≤ a) (by linarith : a / 2 ≤ b)
    rw [le_div_iff₀ (by linarith)] at h; linarith [show |a - b| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩]
  have hc : |logCutoff r ε d - logCutoff r ε e| ≤ ε * |Real.log a - Real.log b| := by
    unfold logCutoff; refine (abs_min_max_sub_le _ _ _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hε, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_assoc, mul_comm 2]; exact mul_le_mul_of_nonneg_left hlog hε
theorem siteSupDist_add_unitStep_le (hc : IsLargeCubicTorus F) (hL : 3 ≤ F.blockSide) (x : F.Site F.depth) (i : Fin 4) :
    siteSupDist (x + unitStep F.depth i) x ≤ 1 := by
  change siteSupDist (x + siteOfCoords F.depth (Pi.single i 1)) x ≤ 1
  refine siteSupDist_add_coords_le x _ ?_
  simpa using NearUniformTop.withinRadius_add_single (0 : Fin 4 → ℤ) i (by intro l; simp : WithinRadius 0 0)
theorem cellSupDist_add_unitStep (hodd : Odd F.blockSide) (x : F.Site F.depth) (i : Fin 4) (Y : F.Cell) :
    cellSupDist (enclosingCell (x + unitStep F.depth i)) Y ≤ cellSupDist (enclosingCell x) Y + 1 ∧
      cellSupDist (enclosingCell x) Y ≤ cellSupDist (enclosingCell (x + unitStep F.depth i)) Y + 1 := by
  have hd := LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le (Nat.le_succ _) hodd x i
  exact ⟨(PatchLocality.cellSupDist_triangle _ (enclosingCell x) Y).trans
      (by rw [add_comm]; exact Nat.add_le_add_left (by rwa [BlockLines.cellSupDist_comm]) _),
    (PatchLocality.cellSupDist_triangle _ _ Y).trans (by rw [add_comm]; exact Nat.add_le_add_left hd _)⟩
theorem constants_fit {C Q σ : ℝ} (hC : 1 ≤ C) (hQ : 4 ≤ Q) (hσ : 0 < σ) (h : 2 ^ 14 * C ^ 2 * Q ^ 2 * σ ≤ 1) :
    8 * C * Q * σ ≤ 1 ∧ 4 * (8 * C * Q * σ) ^ 2 ≤ σ / 64 := by
  have h1 : 1 ≤ C * Q := by nlinarith
  have h2 : C * Q ≤ (C * Q) ^ 2 := by nlinarith
  have h3 : 2 ^ 14 * ((C * Q) ^ 2 * σ) ≤ 1 := by
    have : 2 ^ 14 * ((C * Q) ^ 2 * σ) = 2 ^ 14 * C ^ 2 * Q ^ 2 * σ := by ring
    linarith
  have h4 : C * Q * σ ≤ (C * Q) ^ 2 * σ := mul_le_mul_of_nonneg_right h2 hσ.le
  refine ⟨by nlinarith, ?_⟩
  have hsq : 4 * (8 * C * Q * σ) ^ 2 = 256 * ((C * Q) ^ 2 * σ) * σ := by ring
  exact hsq.symm ▸ (by nlinarith [mul_le_mul_of_nonneg_right h3 hσ.le])
end NearFlatCutoff

section
open NearFlatCutoff
theorem cutoffNearFlatField_holds (hgeo : CubicTorusCellGeometry) (hcut : ScaledPlaquetteBound)
    : CutoffNearFlatField := fun C r hC hr => by
  obtain ⟨K, hK, hsum⟩ := hgeo.2 1 one_pos
  set ε : ℝ := 1 / (2 ^ 10 * C) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨s, hsa, hsb⟩ : ∃ s : ℕ, Real.exp (Real.log (1 + (r : ℝ)) + 1 / ε) ≤ s ∧ r ≤ s :=
    ⟨max ⌈Real.exp (Real.log (1 + (r : ℝ)) + 1 / ε)⌉₊ r,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _), le_max_right _ _⟩
  set Q : ℝ := (s : ℝ) + 4 with hQ
  have hQ4 : 4 ≤ Q := by linarith [(show (0 : ℝ) ≤ s by positivity)]
  refine ⟨s, 1 / (2 ^ 14 * C ^ 2 * Q ^ 2), 2 * C * Q * Real.exp s * K, hsb, by positivity, by positivity, ?_⟩
  intro σ F W Y hσ hσ0 hodd hL3 hcub hW hnear; rw [le_div_iff₀ (by positivity)] at hσ0
  obtain ⟨n1, n3⟩ := constants_fit hC hQ4 hσ (by linarith)
  let A (x : F.Site F.depth) i := LumpContours.minimalLog (W x i)
  let d (x : F.Site F.depth) := cellSupDist (enclosingCell x) Y
  let ch (x : F.Site F.depth) (_ : Fin 4) := logCutoff r ε (d x)
  have hA (x i) (hx : d x ≤ s + 2) : ‖A x i‖ ≤ 2 * C * σ * (1 + (d x : ℝ)) ∧ ‖A x i‖ ≤ 2 * C * Q * σ := by
    have h : ‖A x i‖ ≤ 2 * C * σ * (1 + (d x : ℝ)) := (GaugeFixing.norm_minimalLog_le (W x i)).trans
        ((mul_le_mul_of_nonneg_left (hnear (x, i) hx) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by dsimp [d]; ring))
    have hd : 1 + (d x : ℝ) ≤ Q := by
      rw [hQ]; linarith [show (d x : ℝ) ≤ s + 2 by exact_mod_cast hx]
    exact ⟨h, h.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))⟩
  refine ⟨fun y i => ch y i • A y i, ?_, @fun b hb => ?_, ?_⟩
  · rintro u hu0 hu1 ⟨x, μ, ν⟩ hp
    let P : Fin 4 → F.Site F.depth × Fin 4 :=
      ![(x, μ), (x + unitStep F.depth μ, ν), (x + unitStep F.depth ν, μ), (x, ν)]
    let a (l) := A (P l).1 (P l).2; let c (l) := u * ch (P l).1 (P l).2
    have hd (l) : d (P l).1 ≤ d x + 1 ∧ d x ≤ d (P l).1 + 1 := by
      fin_cases l
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · exact cellSupDist_add_unitStep hodd x μ Y
      · exact cellSupDist_add_unitStep hodd x ν Y
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    simp only [plaquetteDefect, plaquetteHolonomy_eq_four_edges, expFlow, leftTranslate, uniformField,
      mul_one, smul_smul]
    change BlockOffsets.distFromOne (fourPlaquette (fun l => c l • a l)) < σ
    by_cases hfar : s + 1 ≤ d x
    · have hzero (l) : c l = 0 := by
        have h0 : ch (P l).1 (P l).2 = 0 := logCutoff_eq_zero hε hsa (by have := (hd l).2; omega)
        simp only [c, h0, mul_zero]
      simp [hzero, fourPlaquette, expUnit_at_zero, BlockOffsets.distFromOne_one, hσ]
    have hc (l) : 0 ≤ c l ∧ c l ≤ 1 := ⟨mul_nonneg hu0 (logCutoff_nonneg _ _ _),
        (mul_le_of_le_one_left (logCutoff_nonneg _ _ _) hu1).trans (logCutoff_le_one _ _ _)⟩
    have hb (l) := hA (P l).1 (P l).2 (by have := (hd l).1; omega)
    have hnorm : ∑ l, ‖a l‖ ≤ 8 * C * Q * σ := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun l _ => (hb l).2
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        show 4 * (2 * C * Q * σ) = 8 * C * Q * σ by ring] using h
    refine (hcut a c hc (hnorm.trans n1)).trans_lt ?_
    have hcurv : BlockOffsets.distFromOne (fourPlaquette a) < 3 / 4 * σ := by
      simpa [BlockOffsets.distFromOne, fourPlaquette, a, A, P, GaugeFixing.expUnit_minimalLog,
        plaquetteDefect, plaquetteHolonomy_eq_four_edges] using hW (x, μ, ν) hp
    have hmain := (mul_le_of_le_one_left (BlockOffsets.distFromOne_nonneg (fourPlaquette a)) (hc 0).2).trans_lt hcurv
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    have each (l) : |c l - c 0| * ‖a l‖ ≤ σ / 256 := by
      have he : |c l - c 0| ≤ |logCutoff r ε (d (P l).1) - logCutoff r ε (d x)| := by
        unfold c
        rw [← mul_sub, abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_left (abs_nonneg _) hu1
      refine (mul_le_mul he (hb l).1 (norm_nonneg _) (abs_nonneg _)).trans ?_; rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (abs_logCutoff_sub_mul_le (r := r) hε.le (hd l).1 (hd l).2)
        (by positivity : 0 ≤ 2 * C * σ)).trans_eq ?_
      rw [hεdef]
      field_simp
      <;> ring
    have hlip := Finset.sum_le_sum (s := Finset.univ) fun l _ => each l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlip
    linarith only [hlip, hmain, hsq, n3, hσ]
  · have hc : ch b.1 b.2 = 1 := logCutoff_eq_one hε hb
    simp only [expFlow, leftTranslate, uniformField, hc, one_smul, mul_one, A, GaugeFixing.expUnit_minimalLog]
  · have hb : ∀ b ∈ fineBonds F, ‖ch b.1 b.2 • A b.1 b.2‖ ≤
        2 * C * Q * Real.exp s * σ * Real.exp (-(1 * cellSupDist (enclosingCell b.1) Y)) := fun b _ => by
      by_cases hd : s ≤ cellSupDist (enclosingCell b.1) Y
      · have : ch b.1 b.2 = 0 := logCutoff_eq_zero hε hsa hd
        rw [this, zero_smul, norm_zero]; positivity
      · have hd' := (not_le.mp hd).le; rw [norm_smul, Real.norm_of_nonneg (logCutoff_nonneg _ _ _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (logCutoff_le_one _ _ _)).trans
          ((hA b.1 b.2 (by unfold d; omega)).2.trans ?_)
        rw [mul_right_comm (2 * C * Q) (Real.exp s) σ, mul_assoc (2 * C * Q * σ) (Real.exp s), ← Real.exp_add]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by
          rw [one_mul, ← sub_eq_add_neg, sub_nonneg]; exact_mod_cast hd'))
    have h5 := Finset.sum_le_sum hb; rw [← Finset.mul_sum] at h5
    refine h5.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (hsum F hodd hcub Y) (by positivity : 0 ≤ 2 * C * Q * Real.exp s * σ)
    exact h7.trans (le_of_eq (by ring))
end

namespace ExpansionAtFrameLocalityAux
def bondLabels (R : ℕ) : Finset ((Fin 4 → ℤ) × Fin 4) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ
theorem mem_bondLabels {R : ℕ} {p : (Fin 4 → ℤ) × Fin 4} : p ∈ bondLabels R ↔ WithinRadius R p.1 := by
  simp only [bondLabels, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true,
    WithinRadius, abs_le]
theorem card_bondLabels (R : ℕ) : ((bondLabels R).card : ℝ) = 4 * (2 * (R : ℝ) + 1) ^ 4 := by
  have h1 : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  rw [bondLabels, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  push_cast; ring
theorem withinRadius_siteOffset {G : BlockFrame} {j : ℕ} (y x : G.Site j) :
    WithinRadius (siteSupDist y x) (siteOffset y x) := by
  rw [FlatResponseSums.siteSupDist_comm]; intro i; rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun l => ((x - y) l).valMinAbs.natAbs) (Finset.mem_univ i))
end ExpansionAtFrameLocalityAux

open BlockOffsets ExpansionAtFrameLocalityAux
theorem chartedField_near_one : ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (Y : F.Cell) (q s : ℝ) (R : ℕ) (b : F.Site F.depth × Fin 4),
    (∀ i, 2 * R + 2 < F.extent i) → 0 ≤ q → 0 ≤ s → IsNearUniformAbout s R V Y →
    (∀ b', ¬ IsAxialTreeBond b' → ‖w b'.1 b'.2‖ ≤ q) → cellSupDist Y (enclosingCell b.1) + 1 ≤ R →
    distFromOne (chartedField w V b.1 b.2) ≤ q + 3 * ((cellSupDist Y (enclosingCell b.1) : ℝ) + 1) * s := by
  rintro F w V Y q s R ⟨x, i⟩ hs hq hs0 hn hw hb; set d := cellSupDist Y (enclosingCell x)
  have hnear : distFromOne (V (enclosingCell x) i) ≤ 3 * ((d : ℝ) + 1) * s := by
    let o := siteOffset Y (enclosingCell x)
    have ho : WithinRadius d o := withinRadius_siteOffset Y (enclosingCell x)
    have hbox : BondWithinRadius (d + 1) (o, i) :=
      ⟨fun l => (ho l).trans (by omega), NearUniformTop.withinRadius_add_single o i ho⟩
    simpa only [o, FlatResponseSums.add_siteOfCoords_siteOffset, Nat.cast_add, Nat.cast_one] using
      hn (d + 1) (o, i) hb hbox
  exact distFromOne_chartedField_le w V x i hq (hw _) hnear
open scoped Quaternion
theorem plaquetteDefect_leftTranslate_le_add {F : BlockFrame} {j : ℕ} {q : ℝ}
    (Z : F.Site j → Fin 4 → imaginaryQuaternions) (W : F.GaugeField j) (hq : ∀ y i, ‖Z y i‖ ≤ q)
    (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (leftTranslate Z W) p ≤ plaquetteDefect W p + 4 * q := by
  refine ChartOverTop.plaquetteDefect_le_add (fun x i => ?_) ((norm_nonneg _).trans (hq p.1 p.2.1)) p
  simp only [leftTranslate, Submonoid.coe_mul]
  rw [← sub_one_mul, norm_mul, BlockAverages.norm_coe_unitQuaternion, mul_one]
  exact (BlockOffsets.distFromOne_expUnit_le _).trans (hq x i)

open _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets
theorem flowBetweenLevels (F F' : BlockFrame) (j j' : ℕ) (T : Finset (F.Site j × Fin 4)) (W : F.GaugeField j)
    (W' : F'.GaugeField j') (y : F.Site j) (y' : F'.Site j') (R : ℕ) (ε s σ : ℝ)
    (hper : ∀ i, 2 * R + 2 < F.period j i) (hε : 0 ≤ ε) (hW : IsSmallCurvature s W) (hsσ : s + 8 * ε < σ)
    (hgap : ∀ (g : Fin 4 → ℤ) (i : Fin 4), WithinRadius R g →
      BlockOffsets.distFromOne (W' (y' + siteOfCoords j' g) i * (W (y + siteOfCoords j g) i)⁻¹) ≤ ε) :
    ∃ B : F.Site j → Fin 4 → imaginaryQuaternions, (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature σ (expFlow B W u)) ∧
      (∀ b, BondWithinRadius R b → expFlow B W 1 (y + siteOfCoords j b.1) b.2 = W' (y' + siteOfCoords j' b.1) b.2) ∧
      ∑ b ∈ T, ‖B b.1 b.2‖ ≤ 4 * (2 * (R : ℝ) + 1) ^ 4 * (2 * ε) := by
  classical
  have hoff (g : Fin 4 → ℤ) (hg : WithinRadius R g) : siteOffset y (y + siteOfCoords j g) = g :=
    FlatResponseSums.siteOffset_add_siteOfCoords y g fun i => by
      have := hg i
      have hi := hper i; omega
  set B : F.Site j → Fin 4 → imaginaryQuaternions := fun x i =>
    if WithinRadius R (siteOffset y x) then LumpContours.minimalLog (W' (y' + siteOfCoords j' (siteOffset y x)) i * (W x i)⁻¹) else 0 with hBdef
  have hB (x) (i) : ‖B x i‖ ≤ 2 * ε := by
    simp only [hBdef]; split_ifs with hx
    · have h := hgap _ i hx; rw [FlatResponseSums.add_siteOfCoords_siteOffset] at h
      exact (GaugeFixing.norm_minimalLog_le _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    · rw [norm_zero]; positivity
  refine ⟨B, fun u hu0 hu1 => ?_, fun b hb => ?_, ?_⟩
  · intro p hp
    have hclose (x i) : ‖u • B x i‖ ≤ 2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans (hB x i)
    exact (plaquetteDefect_leftTranslate_le_add _ W hclose p).trans_lt (by linarith [hW p hp])
  · have h1 := hb.1; simp only [expFlow, leftTranslate, one_smul, hBdef]
    rw [hoff b.1 h1, if_pos h1, GaugeFixing.expUnit_minimalLog]; group
  · let ι : (Fin 4 → ℤ) × Fin 4 → F.Site j × Fin 4 := fun p => (y + siteOfCoords j p.1, p.2)
    have hsub : T.filter (fun b => WithinRadius R (siteOffset y b.1)) ⊆ (bondLabels R).image ι :=
      fun b hb => Finset.mem_image.2 ⟨(siteOffset y b.1, b.2), mem_bondLabels.2 (Finset.mem_filter.1 hb).2,
        Prod.ext (FlatResponseSums.add_siteOfCoords_siteOffset _ _) rfl⟩
    rw [← Finset.sum_filter_of_ne (s := T) (f := fun b => ‖B b.1 b.2‖)
      (p := fun b => WithinRadius R (siteOffset y b.1)) (by
        intro b _ hne; by_contra hn
        exact hne (by simp [hBdef, hn]))]
    refine (Finset.sum_le_card_nsmul _ (fun b : F.Site j × Fin 4 => ‖B b.1 b.2‖) (2 * ε) (fun b _ => hB _ _)).trans ?_
    rw [nsmul_eq_mul]
    have h3 : ((T.filter (fun b => WithinRadius R (siteOffset y b.1))).card : ℝ) ≤ (bondLabels R).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    exact mul_le_mul_of_nonneg_right (h3.trans_eq (card_bondLabels R)) (by linarith)

theorem flowBetweenFields_holds :
    FlowBetweenFields := fun F F' T W W' y y' R ε s σ _ hper hper' hε _ hW hsσ hgap => by
  obtain ⟨B, hp, he, hb⟩ := flowBetweenLevels F F' F.depth F'.depth T W W' y y' R ε s σ hper hε hW hsσ hgap
  exact ⟨B, hp, ⟨hper, hper', he⟩, hb⟩
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames.FlatBondVariation
open scoped Quaternion Topology
open BlockAverages
variable {F : BlockFrame}
theorem exists_conj_eq_neg (X : imaginaryQuaternions) :
    ∃ g : UnitQuaternion, (g : ℍ[ℝ]) * (X : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = - (X : ℍ[ℝ]) := by
  have hre : (X : ℍ[ℝ]).re = 0 := X.2
  -- A pure quaternion perpendicular to X anticommutes with it.
  obtain ⟨q, hq, hanti⟩ : ∃ q : ℍ[ℝ], q ≠ 0 ∧ q * (X : ℍ[ℝ]) = -(X : ℍ[ℝ]) * q := by
    by_cases hx : (X : ℍ[ℝ]).imI = 0
    · refine ⟨⟨0, 1, 0, 0⟩, fun e => (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun p : ℍ[ℝ] => p.imI) e), ?_⟩
      apply Quaternion.ext <;> simp [hre, hx] <;> ring
    · refine ⟨⟨0, -(X : ℍ[ℝ]).imJ, (X : ℍ[ℝ]).imI, 0⟩, fun e => hx (congrArg (fun p : ℍ[ℝ] => p.imJ) e), ?_⟩
      apply Quaternion.ext <;> simp [hre] <;> ring
  refine ⟨polarUnit q, ?_⟩
  have hg : (polarUnit q : ℍ[ℝ]) * (X : ℍ[ℝ]) = -(X : ℍ[ℝ]) * (polarUnit q : ℍ[ℝ]) := by
    rw [coe_polarUnit hq, smul_mul_assoc, mul_smul_comm, hanti]
  rw [hg, mul_assoc, coe_unitQuaternion_inv, (polarUnit q).property.2, mul_one]
theorem plaquetteDefect_leftTranslate_le {j : ℕ} (Z : F.Site j → Fin 4 → imaginaryQuaternions)
    (p : F.Site j × Fin 4 × Fin 4) (q : ℝ)
    (hq : ∀ y i, ‖Z y i‖ ≤ q) : plaquetteDefect (leftTranslate Z (uniformField F j)) p ≤ 4 * q := by
  simpa [plaquetteDefect, plaquetteHolonomy, pathHolonomy, linkValue, uniformField] using
    plaquetteDefect_leftTranslate_le_add Z (uniformField F j) hq p
theorem fderiv_apply_eq_zero_of_even_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hev : h =ᶠ[𝓝 0] fun t => h (-t)) (v : E) : fderiv ℝ h 0 v = 0 := by
  have e := fderiv_comp_smul (f := h) (x := 0) (-1 : ℝ); simp only [neg_smul, one_smul, neg_zero] at e
  have hv := congrArg (fun M : E →L[ℝ] ℝ => M v) ((hev.fderiv_eq (𝕜 := ℝ)).trans e)
  simp only [_root_.neg_apply] at hv; linarith
theorem conjugate_marked {u : UnitQuaternion} {X Y : imaginaryQuaternions}
    (hu : (u : ℍ[ℝ]) * (X : ℍ[ℝ]) * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) = (Y : ℍ[ℝ])) (P : Prop) [Decidable P] (r : ℝ) :
    u * expUnit (if P then r • X else 0) * u⁻¹ = expUnit (if P then r • Y else 0) := by
  symm; apply expUnit_conjugation
  split_ifs <;> simp [hu]
open Filter
/-- At a flat field a constant gauge reverses the only marked bond, on any set of sites. -/
private theorem single_variation_zero {Site : Type} [DecidableEq Site]
    (G : (Site → Fin 4 → UnitQuaternion) → ℝ) {s : ℝ} (hs : 0 < s)
    (c : Fin 1 → Site × Fin 4) (X : Fin 1 → imaginaryQuaternions)
    (hinv : ∀ (g : UnitQuaternion) (Z : Site → Fin 4 → imaginaryQuaternions) (q : ℝ), (∀ y i, ‖Z y i‖ ≤ q) → 4 * q < s →
      G (fun y i => g * (expUnit (Z y i) * 1) * g⁻¹) = G (fun y i => expUnit (Z y i) * 1)) :
    iteratedFDeriv ℝ 1 (fun τ : Fin 1 → ℝ =>
      G (fun y i => expUnit (∑ l, if c l = (y, i) then τ l • X l else 0) * 1))
      0 (fun l => Pi.single l 1) = 0 := by
  obtain ⟨g, hg⟩ := exists_conj_eq_neg (X 0)
  rw [iteratedFDeriv_one_apply]; refine fderiv_apply_eq_zero_of_even_germ ?_ _
  have hcont : Continuous fun τ : Fin 1 → ℝ => 4 * (|τ 0| * ‖X 0‖) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (show
    4 * (|(0 : Fin 1 → ℝ) 0| * ‖X 0‖) < s by simpa using hs))] with τ hτ
  refine (hinv g (fun y i => ∑ l, if c l = (y, i) then τ l • X l else 0)
    (|τ 0| * ‖X 0‖) ?_ hτ).symm.trans (congrArg G ?_)
  · intro x i; simp only [Fin.sum_univ_one]
    split <;> simp [norm_smul] <;> positivity
  · funext x i
    simpa only [mul_one, Fin.sum_univ_one, Pi.neg_apply, neg_smul, smul_neg] using
      conjugate_marked (Y := -(X 0)) hg (c 0 = (x, i)) (τ 0)
theorem bondDeriv_eq_zero {j : ℕ} (G : F.GaugeField j → ℝ) {s : ℝ} (hs : 0 < s) (hinv : ∀ (W : F.GaugeField j)
    (γ : F.Site j → UnitQuaternion), IsSmallCurvature s W → G (gaugeTransform γ W) = G W)
    (c : Fin 1 → F.Site j × Fin 4) (X : Fin 1 → imaginaryQuaternions) : bondDeriv G (uniformField F j) c X = 0 := by
  refine single_variation_zero (Site := F.Site j) G hs c X fun g Z q hZ hq => ?_
  exact hinv (leftTranslate Z (uniformField F j)) (fun _ => g)
    fun p _ => (plaquetteDefect_leftTranslate_le Z p q hZ).trans_lt hq
-- Torus
open TorusFields (TorusSite TorusBond TorusField IsCold trivialField mixedDeriv)
theorem mixedDeriv_one_zero_of_cold_gauge {n : ℕ} [NeZero n] {G : TorusField n → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hg : ∀ (g : TorusSite n → UnitQuaternion) (W : TorusField n), IsCold σ W → G (TorusFields.gaugeTransform g W) =
    G W) (c : Fin 1 → TorusBond n) (X : Fin 1 → imaginaryQuaternions) : mixedDeriv G (trivialField n) c X = 0 := by
  refine single_variation_zero (Site := TorusSite n) G hσ c X fun g Z q hZ hq => ?_
  refine hg (fun _ => g) (fun y i => expUnit (Z y i) * 1) (TorusFields.isCold_of_bond_norm_sub_one_lt ?_)
  intro y i; simp only [mul_one]
  exact ((BlockOffsets.distFromOne_expUnit_le (Z y i)).trans (hZ y i)).trans_lt (by linarith only [hq])
end YangMills.Construction.ColdStepAtMirrorFrames.FlatBondVariation

namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages Filter Topology
theorem _root_.YangMills.SharedProofs.norm_expUnit_sub_one_le (w : imaginaryQuaternions) :
    ‖((expUnit w : UnitQuaternion) : Quaternion ℝ) - 1‖ ≤ ‖w‖ := by apply BlockOffsets.distFromOne_expUnit_le
end YangMills.Construction.ColdStepAtMirrorFrames
