import YangMills.Response.Frames.AdmissibilityFromChordBounds
noncomputable section
open scoped Quaternion Nat Classical
namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames hiding contourAverage
open Estimates Interpolation IteratedDerivative
namespace ContourKernels
variable {F : BlockFrame}
open scoped ContDiff
open HolonomyDerivatives HolonomyCalculus

-- On this annulus the logarithm of the norm has uniformly bounded derivatives.
-- Compose with the same contour estimates as for the block fit.
private theorem logJets (L k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : BlockFrame), F.blockSide = L → Odd F.blockSide →
      ∀ (W : F.GaugeField F.depth) (c₀ : F.Site F.top × Fin 4)
        (b : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions),
      1 / 2 ≤ ‖contourAverage W c₀‖ → ‖contourAverage W c₀‖ ≤ 1 →
      ContDiffAt ℝ ω (fun τ => Real.log ‖contourAverage (leftTranslate (bondSpread b X τ) W) c₀‖) 0 ∧
      ((∀ l, ‖X l‖ ≤ 1) → |bondDeriv (fun V => Real.log ‖contourAverage V c₀‖) W b X| ≤ B) := by
  let K := Metric.closedBall (0 : ℍ[ℝ]) 1 ∩ {q | 1 / 2 ≤ ‖q‖}
  let G := fun q : ℍ[ℝ] => Real.log ‖q‖
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hs (q) (hq : q ∈ K) : ContDiffAt ℝ ω G q := by
    have hp : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hq.2
    exact (contDiffAt_norm ℝ (norm_pos_iff.mp hp)).log hp.ne'
  obtain ⟨C, hC0, hC⟩ := ScaleDerivatives.exists_uniform_derivative_bound
    (n := k) (F := G) hK (fun q hq => (hs q hq).of_le le_top)
  obtain ⟨A, hA₁, hA⟩ := FrameDensity.orderBound (holonomyBoundUpTo (linkBound k) (5 * L)) k
  refine ⟨(Fintype.card (OrderedFinpartition k) : ℝ) * C * (A + 1) ^ k, by positivity, ?_⟩
  intro F hL hodd W c₀ b X h1 h2; subst L
  let U := fun τ => leftTranslate (bondSpread b X τ) W; let M := fun τ => contourAverage (U τ) c₀
  have hu := fun x i => (bondSpread_link W b X x i).1
  have hm : ContDiff ℝ ω M := HolonomyCalculus.contDiff_contourAverage U hu c₀
  have h0 : M 0 ∈ K := by
    simp only [M, U, leftTranslate_bondSpread_at_zero]; exact ⟨by simpa [Metric.mem_closedBall] using h2, h1⟩
  refine ⟨(hs _ h0).comp 0 hm.contDiffAt, fun hX => ?_⟩; rw [← Real.norm_eq_abs]
  refine Calculus.norm_iteratedFDeriv_comp_apply_le k G M 0 C A hC0.le (zero_le_one.trans hA₁) hm.contDiffAt.analyticAt
    (hs _ h0).analyticAt (fun j hj => hC j hj _ h0) ?_ (fun i => Pi.single i 1) (fun i => by simp [Pi.norm_single])
  exact @fun j _ hj => (norm_iteratedFDeriv_contourAverage_le U hodd hu (linkBound_nonneg k) 0
    (fun x i => (bondSpread_link W b X x i).2 hX) c₀ j).trans (hA j hj)

-- A contour stays inside the two endpoint blocks. This also bounds the
-- support size and its distance from the initial cell, independently of paths.
private def contourBondSet (c₀ : F.Site F.top × Fin 4) : Finset (F.Site F.depth × Fin 4) :=
  innerBonds {c₀.1, c₀.1 + unitStep F.top c₀.2} F.depth

private theorem iteratedFDeriv_log_eq_zero_of_not_mem (hodd : Odd F.blockSide)
    {k : ℕ} (W : F.GaugeField F.depth) (c₀ : F.Site F.top × Fin 4) (b : Fin k → F.Site F.depth × Fin 4)
    (X : Fin k → imaginaryQuaternions) (l : Fin k) (hl : b l ∉ contourBondSet c₀) :
    iteratedFDeriv ℝ k (fun τ => Real.log ‖contourAverage (leftTranslate (bondSpread b X τ) W) c₀‖) 0
      (fun i => Pi.single i 1) = 0 := CoordinateJetScaling.fullJet_eq_zero_of_update l fun τ => by
  let S : Finset F.Cell := {c₀.1, c₀.1 + unitStep F.top c₀.2}
  have hc : c₀ ∈ innerBonds S F.top := by simp [innerBonds, S, BlockAverages.mem_sitesOfCells_top]
  refine congrArg (fun z : ℍ[ℝ] => Real.log ‖z‖) (ChartCoordinates.contourAverage_congr hodd le_rfl ?_ hc)
  intro x i hx hy
  have hne : b l ≠ (x, i) := fun h => hl (h.symm ▸
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, Finset.mem_univ i⟩, hy⟩)
  simp only [leftTranslate, bondSpread_update b X l τ 0 x i hne]

private theorem prod_le_exp_sup {p : ℕ} (c : OrderedFinpartition p) (hp : 1 ≤ p) {Mm : Fin c.length → ℝ}
    (hM : ∀ m, 0 ≤ Mm m) {r : ℝ} (hr : 0 ≤ r) (d : Fin p → ℕ) (a : Fin c.length → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha : ∀ (m : Fin c.length) (q : Fin (c.partSize m)), a m ≤ Mm m * Real.exp (-(r * d (c.emb m q)))) :
    ∏ m, a m ≤ (∏ m, Mm m) * Real.exp (-(r * ((Finset.univ.sup d : ℕ) : ℝ))) := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ hne d
  have h1 (m) : a m ≤ Mm m * (if m = c.index l then Real.exp (-(r * d l)) else 1) := by
    split_ifs with h
    · have h2 := ha (c.index l) (c.invEmbedding l); rw [c.emb_invEmbedding] at h2; rwa [h]
    · refine (ha m ⟨0, c.partSize_pos m⟩).trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) (hM m))
      linarith [(mul_nonneg hr (Nat.cast_nonneg _) : 0 ≤ r * (d (c.emb m ⟨0, c.partSize_pos m⟩) : ℝ))]
  calc ∏ m, a m ≤ ∏ m, (Mm m * (if m = c.index l then Real.exp (-(r * d l)) else 1)) :=
        Finset.prod_le_prod₀ (fun m _ => ha0 m) fun m _ => h1 m
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _), hl]
private theorem sum_slots_le {i : ℕ} {A : Fin i → F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (S T : Finset (F.Site F.depth × Fin 4)) {Bi Q : ℝ} (hBi : 0 ≤ Bi) (hQ : 0 ≤ Q)
    (hprod : ∀ b : Fin i → F.Site F.depth × Fin 4, (∀ m, b m ∈ S) → ∏ m, ‖A m (b m).1 (b m).2‖ ≤ Q) :
    ∑ b ∈ Fintype.piFinset (fun _ : Fin i => T), (open Classical in if ∀ m, b m ∈ S then Bi else 0) *
      ∏ m, ‖A m (b m).1 (b m).2‖ ≤ (S.card : ℝ) ^ i * (Bi * Q) := by
  have h1 (b : Fin i → F.Site F.depth × Fin 4) : (if ∀ m, b m ∈ S then Bi else 0) *
      ∏ m, ‖A m (b m).1 (b m).2‖ ≤ if b ∈ Fintype.piFinset (fun _ : Fin i => S) then Bi * Q else 0 := by
    if h : ∀ m, b m ∈ S then ?pos else rw [if_neg h, if_neg fun hm => h (Fintype.mem_piFinset.1 hm), zero_mul]
    · simpa only [if_pos h, if_pos (Fintype.mem_piFinset.2 h)] using! mul_le_mul_of_nonneg_left (hprod b h) hBi
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hBi hQ)
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Fintype.piFinset fun _ : Fin i => T)
    (s₂ := Fintype.piFinset fun _ : Fin i => S))
  have h3 : (Fintype.piFinset fun _ : Fin i => S).card = S.card ^ i := _root_.Fintype.card_piFinset_const S i
  rw [h3] at h2; exact_mod_cast h2
def contourCapacity (L : ℕ) : ℕ := 4 * (2 * L ^ 4)
private theorem card_contourBondSet_le (hodd : Odd F.blockSide) (c₀ : F.Site F.top × Fin 4) :
    (contourBondSet c₀).card ≤ contourCapacity F.blockSide := by
  let S : Finset F.Cell := {c₀.1, c₀.1 + unitStep F.top c₀.2}
  have hS : S.card ≤ 2 := (Finset.card_insert_le c₀.1 {c₀.1 + unitStep F.top c₀.2}).trans (by simp)
  refine (BlockLines.card_innerBonds_le hodd S F.depth).trans ?_
  simpa [BlockFrame.top, contourCapacity] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (F.blockSide ^ 4) hS)

private theorem cellSupDist_le_of_mem_contour (hodd : Odd F.blockSide) (c₀ : F.Site F.top × Fin 4)
    (b : F.Site F.depth × Fin 4) (hb : b ∈ contourBondSet c₀) : cellSupDist c₀.1 (enclosingCell b.1) ≤ 1 := by
  have h := BlockLines.enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1
  rcases Finset.mem_insert.1 h with he | he
  · rw [he]; simp [cellSupDist]
  · rw [Finset.mem_singleton.1 he]; exact BlockWeights.cellSupDist_add_unitStep_le _ _

def perturbationList {l j : ℕ} (b : Fin l → ↥(chordBonds (finiteCells F))) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) : Fin (l + j) → Perturbation F :=
  Fin.addCases (fun i => Perturbation.bulk (b i) (u i)) (fun i => Perturbation.top (c i) (X i))
theorem perturbationCells_perturbationList {l j : ℕ} (b : Fin l → ↥(chordBonds (finiteCells F)))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) :
    perturbationCells (perturbationList b u c X) = chordBondCells b ∪ topBondCells c := by
  ext z
  simp only [perturbationCells, chordBondCells, topBondCells, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_union]
  rw [← (finSumFinEquiv (m := l) (n := j)).exists_congr_right, Sum.exists]
  simp [perturbationList, Perturbation.cell]
theorem isUnit_perturbationList {l j : ℕ} {b : Fin l → ↥(chordBonds (finiteCells F))}
    {u : Fin l → EuclideanSpace ℝ (Fin 3)} {c : Fin j → F.Site F.top × Fin 4} {X : Fin j → imaginaryQuaternions}
    (hu : ∀ i, ‖u i‖ = 1) (hX : AreUnitVectors X) (i : Fin (l + j)) : (perturbationList b u c X i).IsUnit := by
  induction i using Fin.addCases with
  | left p => simpa [perturbationList, Perturbation.IsUnit] using hu p
  | right q => simpa [perturbationList, Perturbation.IsUnit] using hX q
theorem DerivativeBounds.jointDisplacement_eq {l j : ℕ} {E : Type}
    (G : StepVariable (finiteCells F) → F.GaugeField F.top → E) (η : StepVariable (finiteCells F))
    (V : F.GaugeField F.top) (b : Fin l → ↥(chordBonds (finiteCells F))) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) : jointDisplacement G η V b u c X = fun τ =>
    G (perturbedVariable η (perturbationList b u c X) τ) (perturbedTop V (perturbationList b u c X) τ) := by
  funext τ; simp only [jointDisplacement, perturbedTop]
  refine congrArg₂ G ?_ ?_
  · simp only [perturbedVariable, displacedPoint, Fin.sum_univ_add, perturbationList, Fin.addCases_left,
      Fin.addCases_right, Perturbation.variableDirection, smul_zero, Finset.sum_const_zero, add_zero, Pi.single_smul]
  · refine congrArg (leftTranslate · V) (funext fun y => funext fun i => ?_)
    simp [bondSpread, Fin.sum_univ_add, perturbationList, Perturbation.topBond, Perturbation.topDirection]
def partitionSum (L : ℕ) (M : ℕ → ℝ) (E : ℝ) (p : ℕ) : ℝ := ∑ c : OrderedFinpartition p,
    (contourCapacity L : ℝ) ^ c.length * ((logJets L c.length).choose * ∏ m, (M (c.partSize m) * E))

theorem DerivativeBounds.partitionSum_nonneg (L : ℕ) {M : ℕ → ℝ} (hM : ∀ q, 0 ≤ M q) {E : ℝ} (hE : 0 ≤ E) (p : ℕ) :
    0 ≤ partitionSum L M E p := Finset.sum_nonneg fun c _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (logJets L c.length).choose_spec.1 (Finset.prod_nonneg fun m _ => mul_nonneg (hM _) hE))
theorem DerivativeBounds.log_avg_along_motion (hodd : Odd F.blockSide) {r : ℝ} (hr : 0 ≤ r) {M : ℕ → ℝ} (hM : ∀ q, 0 ≤ M q)
    {p : ℕ} (hp : 1 ≤ p) {W₀ : F.GaugeField F.depth} (c₀ : F.Site F.top × Fin 4) (w : Fin p → Perturbation F)
    {α : (Fin p → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions} (hper : ∀ i, F.period F.depth i ≠ 0)
    (hT : ∀ b, b ∈ fineBonds F) (h1 : 1 / 2 ≤ ‖contourAverage W₀ c₀‖) (h2 : ‖contourAverage W₀ c₀‖ ≤ 1)
    (hα0 : ∀ x i, α 0 x i = 0) (hαs : ∀ x i, ContDiffAt ℝ p (fun τ => α τ x i) 0)
    (hαp : ∀ (q : ℕ) (e : Fin q → Fin p) (x : F.Site F.depth) (i : Fin 4) (l : Fin q), q ≤ p →
      ‖motionComponent α e x i‖ ≤ M q * (w (e l)).decayWeight r x i) :
    ContDiffAt ℝ p (fun τ => Real.log ‖contourAverage (leftTranslate (α τ) W₀) c₀‖) 0 ∧
    |iteratedFDeriv ℝ p (fun τ => Real.log ‖contourAverage (leftTranslate (α τ) W₀) c₀‖) 0
      (fun l => Pi.single l 1)| ≤ partitionSum F.blockSide M (Real.exp r) p *
        Real.exp (-(r * ((Finset.univ.sup fun l => cellSupDist c₀.1 (w l).cell : ℕ) : ℝ))) := by
  set G : F.GaugeField F.depth → ℝ := fun W => Real.log ‖contourAverage W c₀‖ with hG
  set d : Fin p → ℕ := fun l => cellSupDist c₀.1 (w l).cell with hd
  set E : ℝ := Real.exp r with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hGs (N q : ℕ) (c : Fin q → F.Site F.depth × Fin 4) (X : Fin q → imaginaryQuaternions) :
      ContDiffAt ℝ N (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c X τ) W₀)) 0 :=
    ((logJets _ q).choose_spec.2 F rfl hodd W₀ c₀ c X h1 h2).1.of_le le_top
  obtain ⟨hsm, hex⟩ := faaDiBrunoAlongMotion F F.depth p G W₀ α hper (hGs p) hαs hα0; refine ⟨hsm, ?_⟩
  rw [hex]
  have hterm (c : OrderedFinpartition p) : |mixedDerivAlong G W₀ fun m => motionComponent α (c.emb m)| ≤
        (contourCapacity F.blockSide : ℝ) ^ c.length *
          ((logJets F.blockSide c.length).choose * ∏ m, (M (c.partSize m) * E)) *
          Real.exp (-(r * ((Finset.univ.sup d : ℕ) : ℝ))) := by
    set i := c.length with hi
    set Bi := (logJets F.blockSide i).choose with hBi
    have hBi0 : 0 ≤ Bi := (logJets F.blockSide i).choose_spec.1
    have hs := mixedDerivBound F F.depth i G W₀ (fun m => motionComponent α (c.emb m)) (fineBonds F)
      (fun b => if ∀ m, b m ∈ contourBondSet c₀ then Bi else 0) hper hT (hGs i) (fun b X hX => by
        by_cases hb : ∀ m, b m ∈ contourBondSet c₀
        · rw [if_pos hb]; exact ((logJets _ i).choose_spec.2 F rfl hodd W₀ c₀ b X h1 h2).2 fun l => (hX l).le
        · rw [if_neg hb]; push_neg at hb
          obtain ⟨l, hl⟩ := hb; have := iteratedFDeriv_log_eq_zero_of_not_mem hodd W₀ c₀ b X l hl
          simp only [bondDeriv, hG, this, norm_zero, le_refl])
    have hQ0 : 0 ≤ (∏ m, (M (c.partSize m) * E)) * Real.exp (-(r * ((Finset.univ.sup d : ℕ) : ℝ))) :=
      mul_nonneg (Finset.prod_nonneg fun m _ => mul_nonneg (hM _) hE0) (Real.exp_pos _).le
    have hsum := sum_slots_le (A := fun m => motionComponent α (c.emb m)) (contourBondSet c₀) (fineBonds F)
      hBi0 hQ0
      (fun b hb => prod_le_exp_sup c hp (fun m => mul_nonneg (hM _) hE0) hr d _ (fun m => norm_nonneg _)
        (fun m q => by
          refine (hαp (c.partSize m) (c.emb m) (b m).1 (b m).2 q (c.partSize_le m)).trans ?_
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hM _)
          refine (Estimates.Perturbation.decayWeight_le_exp _ r _ _).trans ?_
          rw [hE, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have h3 := PatchLocality.cellSupDist_triangle c₀.1 (enclosingCell (b m).1) (w (c.emb m q)).cell
          have h4 := cellSupDist_le_of_mem_contour hodd c₀ (b m) (hb m)
          have h5 : (d (c.emb m q) : ℝ) ≤ 1 + cellSupDist (enclosingCell (b m).1) (w (c.emb m q)).cell := by
            rw [hd]; exact_mod_cast h3.trans (Nat.add_le_add_right h4 _)
          nlinarith [mul_le_mul_of_nonneg_left h5 hr]))
    refine hs.trans (hsum.trans ?_)
    have hcard : ((contourBondSet c₀).card : ℝ) ^ i ≤ (contourCapacity F.blockSide : ℝ) ^ i :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_contourBondSet_le hodd c₀) _
    calc ((contourBondSet c₀).card : ℝ) ^ i * (Bi * ((∏ m, (M (c.partSize m) * E)) *
            Real.exp (-(r * ((Finset.univ.sup d : ℕ) : ℝ))))) ≤
          (contourCapacity F.blockSide : ℝ) ^ i * (Bi * ((∏ m, (M (c.partSize m) * E)) *
            Real.exp (-(r * ((Finset.univ.sup d : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hBi0 hQ0)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [← Finset.sum_mul]; exact le_rfl
theorem UniformDerivativeBounds.half_le_norm_contourAverage (hcon : ChartedFieldContourBound) (hodd : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    {ε : ℝ} (hε : 0 ≤ ε) (hsm : 5 * (F.blockSide : ℝ) * ε ≤ 1 / 2) (hw : ∀ b ∈ chordBonds (finiteCells F),
    ‖w b.1 b.2‖ ≤ ε) (c : F.Site F.top × Fin 4) : 1 / 2 ≤ ‖contourAverage (chartedField w V) c‖ := by
  have h := NearBlockMean.norm_contour_bounds hodd (chartedField w V) c (V c.1 c.2)
    (r := 5 * (F.blockSide : ℝ) * ε) fun u hu π => hcon F w V ε hodd hs hε hw c u π hu
  linarith [h.1]
theorem SharedEstimates.interpolatedCoords_zero (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) :
    interpolatedCoords 0 a ρ m V ζ = coordsAboveFrame true a ρ 0 V ζ := funext fun z => funext fun i => by
  simp [interpolatedCoords, coordsAboveFrame, interpolatedFrame, ColdStepAtMirrorFrames.stepFrame]
private theorem iteratedFDeriv_cast_eq {m k : ℕ} (h : m = k) (M : (Fin m → ℝ) → ℝ) (f : (Fin k → ℝ) → ℝ)
    (hf : ∀ τ : Fin m → ℝ, M τ = f fun i => τ (Fin.cast h.symm i)) :
    iteratedFDeriv ℝ m M 0 (fun l => Pi.single l 1) = iteratedFDeriv ℝ k f 0 (fun l => Pi.single l 1) := by
  subst h; rw [show M = f from funext hf]
theorem jointMixedDeriv_of_no_bulk (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (b : Fin 0 → ↥(chordBonds (finiteCells F)))
    (u : Fin 0 → EuclideanSpace ℝ (Fin 3)) : jointMixedDeriv G η V b u c X = bondDeriv (G η) V c X := by
  refine iteratedFDeriv_cast_eq (zero_add k) (jointDisplacement G η V b u c X)
    (fun σ : Fin k → ℝ => G η (leftTranslate (bondSpread c X σ) V)) fun τ => ?_
  have e (i : Fin k) : Fin.natAdd 0 i = Fin.cast (zero_add k).symm i := Fin.ext (by simp)
  simp only [jointDisplacement, displacedPoint, Finset.univ_eq_empty, Finset.sum_empty, add_zero, e]
end ContourKernels
end YangMills.Construction
end
