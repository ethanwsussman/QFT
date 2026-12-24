import YangMills.Response.Bounds.BoxPairingEstimates
import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
theorem continuous_interpolatedField (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    Continuous (interpolatedField s a ρA m V) := by
  classical
  refine continuous_pi fun z => continuous_pi fun i => ?_
  have hstep : Continuous fun η : StepVariable (finiteCells F) => stepCoordinates η z i :=
    (stepCoordinateMap (finiteCells F) z i).continuous
  have h : Continuous fun η : StepVariable (finiteCells F) =>
      expUnit (interpolatedFrame s a ρA m (z, i) V + stepCoordinates η z i) :=
    TorusFields.continuous_expUnit.comp (continuous_const.add hstep)
  unfold interpolatedField chartedField interpolatedCoords; split_ifs
  · exact h.mul continuous_const
  · exact continuous_const
  · exact h

theorem interpolatedCoords_one (a A : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    interpolatedCoords 1 a A m V η = coordsAboveFrame false a A m V η := interpolatedCoords_segmentEnd false a A m V η

theorem interpolatedField_one (a A : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    interpolatedField 1 a A m V η = fieldAboveFrame false a A m V η := interpolatedField_segmentEnd false a A m V η


theorem familyLawExponent_one (a A x : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F))
    (f : LocalFamily) : familyLawExponent 1 a A x m f V η = stepExponent false a A x m f 1 V η :=
  familyLawExponent_segmentEnd false a A x m f V η

open scoped Topology in
def contourKernelDerivBound : Prop := ∃ D : StepParameters → ℕ → ℕ → ℝ, (∀ T l j, 0 < D T l j) ∧
    EventuallyInParameters fun T => ∀ (x : ℝ) (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ)
      (η : StepVariable (finiteCells F)), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → (∀ b, ‖η b‖ ≤ T.ballRadius) →
      ∀ (c₀ : F.Site F.top × Fin 4) (l j : ℕ) (b : Fin l → (FrameChordBond F))
        (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
        1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
        (∀ᶠ τ in 𝓝 0, 1 / 2 ≤ jointDisplacement (fun ζ V' => ‖contourAverage
          (interpolatedField s T.a T.chainParams.ρA (frameRadius x) V' ζ) c₀‖) η V b u c X τ) ∧
        ContDiffAt ℝ (l + j : ℕ) (jointDisplacement (fun ζ V' => Real.log ‖contourAverage
          (interpolatedField s T.a T.chainParams.ρA (frameRadius x) V' ζ) c₀‖) η V b u c X) 0 ∧
        |jointMixedDeriv (fun ζ V' => Real.log ‖contourAverage
          (interpolatedField s T.a T.chainParams.ρA (frameRadius x) V' ζ) c₀‖) η V b u c X| ≤
          D (rateParameters T) l j * Real.exp (-(2 ^ 8 * T.κ *
            cellSetDiameter ({c₀.1} ∪ chordBondCells b ∪ topBondCells c)))

def ContourScalarKernelBounds (K : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ D : StepParameters → ℕ → ℕ → ℝ, (∀ T l j, 0 < D T l j) ∧
      EventuallyInParameters fun T => ∀ (x : ℝ) (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ)
        (η : StepVariable (finiteCells F)), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
        IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → (∀ e, ‖η e‖ ≤ T.ballRadius) →
        ∀ (c₀ : F.Site F.top × Fin 4) (l j : ℕ) (b : Fin l → FrameChordBond F) (u : Fin l → EuclideanSpace ℝ (Fin 3))
          (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
          1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
          HasDecayingKernelAt (fun ζ W => K T.a x ‖BlockAverages.contourAverage
            (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W ζ) c₀‖) (D (rateParameters T) l j)
            (2 ^ 8 * T.κ) {c₀.1} η V b u c X
abbrev gapKernelBounds : Prop := ContourScalarKernelBounds fun a x r => haarGap (a * x * r)
end YangMills.Construction.Interpolation

namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
theorem IsSmallCurvature.mono {F : BlockFrame} {j : ℕ} {s s' : ℝ} {V : F.GaugeField j}
    (hV : IsSmallCurvature s V) (h : s ≤ s') : IsSmallCurvature s' V := fun p hp => (hV p hp).trans_le h
theorem IsLocalDensity.restrict {L t n₀ : ℕ} {g : TopLevelFamily} {a b : ℝ} (h : IsLocalDensity L t n₀ b g) (hσ : a ≤
    b) : IsLocalDensity L t n₀ a g := ⟨fun G hG Y V hV => h.smooth G hG Y V (hV.mono hσ), fun G hG Y V γ hV =>
    h.gauge_invariant G hG Y V γ (hV.mono hσ), fun G hG Y b V hV => h.translation_invariant G hG Y b V (hV.mono hσ)⟩
end YangMills.Construction.ColdStepAtMirrorFrames

open scoped Topology
namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames Interpolation
open scoped Classical
theorem le_runningMax (e : ℕ → ℝ) {i p : ℕ} (hi : 1 ≤ i) (hp : i ≤ p) : e i ≤ runningMax e p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [runningMax]; rcases Nat.lt_or_ge i (p + 1) with h | h
    · exact (ih (by omega)).trans (le_max_left _ _)
    · have : i = p + 1 := by omega
      subst this; exact le_max_right _ _
theorem runningMax_nonneg (e : ℕ → ℝ) (p : ℕ) : 0 ≤ runningMax e p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => exact ih.trans (le_max_left _ _)
variable {F : BlockFrame}
theorem frameMotion_at_endpoint {K M : ℕ → ℝ} (hm : FrameMotionControl 3 K M)
    (star : Bool) (a ρA κ₂ : ℝ) (m p : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F))
    (c : Fin p → F.Site F.top × Fin 4) (X : Fin p → imaginaryQuaternions) (hX : AreUnitVectors X)
    (hper : ∀ i, F.period F.depth i ≠ 0) (hκ : 0 ≤ κ₂) (hch : ∀ d, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F))
    (hab : ∀ x i, ¬ IsAxialTreeBond (x, i) → ‖coordsAboveFrame star a ρA m V η x i‖ ≤ 1)
    (han : ∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (stepFrame star a ρA m d) V)
    (hdec : ∀ d ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4)
      (X' : Fin k → imaginaryQuaternions),
      1 ≤ k → AreUnitVectors X' → ‖bondDeriv (stepFrame star a ρA m d) V c' X'‖ ≤
        K k * Real.exp (-(κ₂ * bondListDistance (enclosingCell d.1) c'))) :
    ∃ α : (Fin p → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions, (∀ x i, α 0 x i = 0) ∧
      (∀ x i, ContDiffAt ℝ 3 (fun τ => α τ x i) 0) ∧ (∀ x i, IsAxialTreeBond (x, i) → ∀ τ, α τ x i = 0) ∧
      (∀ᶠ τ in 𝓝 0, fieldAboveFrame star a ρA m (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V) η =
        leftTranslate (α τ) (fieldAboveFrame star a ρA m V η)) ∧
      ∀ (q : ℕ) (e : Fin q → Fin p) (x : F.Site F.depth) (i : Fin 4) (l : Fin q), q ≤ 3 →
        ‖motionComponent α e x i‖ ≤ M q * Real.exp (-(κ₂ * cellSupDist (enclosingCell x) (c (e l)).1)) := by
  have hframe (d : F.Site F.depth × Fin 4) : interpolatedFrame (segmentEnd star) a ρA m d = stepFrame star a ρA m d :=
    funext (interpolatedFrame_segmentEnd star a ρA m d)
  obtain ⟨α, h0, hc, htree, hid, hp, -⟩ := hm F (segmentEnd star) a ρA κ₂ m p V η
    (fun l => Perturbation.top (c l) (X l)) hper hκ hch
    (fun x i ht => by rw [interpolatedCoords_segmentEnd]; exact hab x i ht)
    (fun d hd => by rw [hframe]; exact han d hd)
    (fun d hd k c' X' hk hX' => by rw [hframe]; exact hdec d hd k c' X' hk hX')
    (fun l => hX l)
  refine ⟨α, h0, fun x i => by exact_mod_cast hc x i, htree, hid.mono fun τ h => ?_,
    fun q e x i l hq => hp q e x i l hq⟩
  have hη : perturbedVariable η (fun l => Perturbation.top (c l) (X l)) τ = η := by
    simp [perturbedVariable, Perturbation.variableDirection]
  rwa [hη, interpolatedField_segmentEnd, interpolatedField_segmentEnd] at h
theorem inv_decayWeight_le_exp (L : ℕ) {δ : ℝ} (u : ℝ) : (torusDecayFactor L δ u)⁻¹ ≤ Real.exp (-(δ * u)) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
theorem sum_partition_slots_le {L p : ℕ} {κ r Cg : ℝ} {M : ℕ → ℝ} {e : ℕ → ℝ} {F : BlockFrame}
    (hκ : 0 < κ) (hr : 2 ^ 9 * κ ≤ r) (hL : 2 ^ 40 ≤ L) (hFL : F.blockSide = L) (hM : ∀ q, 0 ≤ M q)
    (hls : ∀ x y : F.Site F.depth,
      F.blockSide * cellSupDist (enclosingCell x) (enclosingCell y) ≤ siteSupDist x y + F.blockSide)
    (hsite : ∀ x y : F.Site F.depth, siteSupDist x y = siteSupDist y x) (hsum : ∀ z : F.Cell, ∑ b ∈ fineBonds F,
      Real.exp (-(r / 2 * cellSupDist (enclosingCell b.1) z)) ≤ Cg * (L : ℝ) ^ 4)
    {w : Fin p → Perturbation F} {y : F.Site F.depth} (c : OrderedFinpartition p) (he : 0 ≤ e c.length)
    {A : ∀ m : Fin c.length, F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hA : ∀ (m : Fin c.length) (x : F.Site F.depth) (i : Fin 4) (q : Fin (c.partSize m)),
      ‖A m x i‖ ≤ M (c.partSize m) * Real.exp (-(r * cellSupDist (enclosingCell x) (w (c.emb m q)).cell))) :
    ∑ b ∈ Fintype.piFinset fun _ : Fin c.length => fineBonds F,
        (e c.length / torusDecayFactor L (κ / 2 ^ 10) (bondSpan y b)) * ∏ m, ‖A m (b m).1 (b m).2‖ ≤
      e c.length * (Real.exp (κ / 2 ^ 10 * L) * (∏ m, M (c.partSize m)) * (Cg * (L : ℝ) ^ 4) ^ c.length) *
        Real.exp (-(2 ^ 7 * κ * cellSetDiameter (insert (enclosingCell y) (perturbationCells w)))) := by
  have hL1 : (2 : ℝ) ^ 40 ≤ L := by exact_mod_cast hL
  let δ := κ / 2 ^ 10; let z₀ := enclosingCell y
  let cl (b : F.Site F.depth × Fin 4) := enclosingCell b.1
  let ρ (z : Fin c.length → F.Cell) := Finset.univ.sup fun m => cellSupDist (z m) z₀
  have hpair (z : Fin c.length → F.Cell) : ∀ x, x ∈ ({z₀} : Finset _) ∨ (∃ i, z i = x) → ∀ u,
        u ∈ ({z₀} : Finset _) ∨ (∃ i, z i = u) → cellSupDist x u ≤ 2 * ρ z := by
    have near (x) (hx : x ∈ ({z₀} : Finset _) ∨ ∃ i, z i = x) : cellSupDist x z₀ ≤ ρ z := by
      rcases hx with hx | ⟨i, rfl⟩
      · rw [Finset.mem_singleton.mp hx]; simp [cellSupDist]
      · exact Finset.le_sup (f := fun m => cellSupDist (z m) z₀) (Finset.mem_univ i)
    intro x hx u hu
    have ht := PatchLocality.cellSupDist_triangle x z₀ u; rw [PatchLocality.cellSupDist_comm z₀ u] at ht
    simpa only [two_mul] using! ht.trans (Nat.add_le_add (near x hx) (near u hu))
  have hP (u) (hu : u ∈ insert z₀ (perturbationCells w)) : u ∈ ({z₀} : Finset _) ∨ ∃ i, (w i).cell = u := by
    simpa [perturbationCells] using hu
  have hplaces := sum_basis_choices_le cellSupDist (fun x => by simp [cellSupDist])
    PatchLocality.cellSupDist_comm PatchLocality.cellSupDist_triangle
    (fineBonds F) cl (fun i => (w i).cell) {z₀} (insert z₀ (perturbationCells w)) hP c
    (fun m b => ‖A m b.1 b.2‖) M hM (R := r) (r₀ := 2 ^ 7 * κ) (r₁ := 2 ^ 8 * κ)
    2 ρ hpair (by positivity) (by norm_num; linarith) (by linarith)
    (fun m b q => by rw [abs_of_nonneg (norm_nonneg _)]; exact hA m b.1 b.2 q) hsum
  simp only [abs_of_nonneg (norm_nonneg _)] at hplaces
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hplaces (mul_nonneg he (Real.exp_pos (δ * L)).le)).trans_eq ?_)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
    have hu : L * ρ (cl ∘ b) ≤ bondSpan y b + L := by
      have hL0 : 0 < L := by omega
      rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hL0]
      refine Finset.sup_le fun m _ => ?_; rw [Nat.le_div_iff_mul_le hL0, Nat.mul_comm]
      have h := hls (b m).1 y; rw [hFL, hsite] at h
      exact h.trans (Nat.add_le_add_right (bondSpan_ge_siteSupDist y b m) _)
    have hρ : (2 : ℝ) ^ 18 * ρ (cl ∘ b) ≤ (bondSpan y b : ℝ) + L := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ^ 18 ≤ L) (Nat.cast_nonneg _)) ?_
      exact_mod_cast hu
    have hG : (torusDecayFactor L δ (bondSpan y b))⁻¹ ≤ Real.exp (δ * L) * Real.exp (-(2 ^ 8 * κ * ρ (cl ∘ b))) := by
      refine (inv_decayWeight_le_exp L _).trans ?_
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      dsimp [δ]; nlinarith [mul_le_mul_of_nonneg_left hρ hκ.le]
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG he)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (by ring)
  · unfold cellSetDiameter
    simp only [mul_assoc] <;> rfl
theorem boundAlongPerturbations_holds (hmot : motionAboveFrameStatement) (hsm : SmoothAlongMotion)
    (hgeo : CubicTorusCellGeometry) :
    boundAlongPerturbationsStatement := fun K r κ L hK hκ hr hLodd hL => by
  have hr0 : 0 < r := by linarith
  obtain ⟨M, hM, hmo⟩ := hmot 6 K hK
  obtain ⟨Cg, hCg, hsum⟩ := hgeo.2 (r / 2) (by linarith)
  let Cp : ℕ → ℝ := fun p => ∑ c : OrderedFinpartition p,
    Real.exp (κ / 2 ^ 10 * L) * (∏ m, M (c.partSize m)) * (Cg * (L : ℝ) ^ 4) ^ c.length
  have hCp (p) : 0 ≤ Cp p := Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hM _)) (pow_nonneg (by positivity) _)
  let C : ℝ := ∑ p ∈ Finset.range 7, Cp p + 1
  have hC : 0 < C := by linarith [(Finset.sum_nonneg fun p _ => hCp p : 0 ≤ ∑ p ∈ Finset.range 7, Cp p)]
  refine ⟨C, hC, ?_⟩
  intro F n₀ k p m σ s a ρA e f V η w y hFL hcub hlow hk6 he hf hcold hsmall hana hdec hunit
  have hodd : Odd F.blockSide := hFL ▸ hLodd; obtain ⟨n, hn64, hside⟩ := hcub
  have hpos : ∀ i, 0 < F.extent i := fun i => by rw [hside i]; omega
  have hper (i) : F.period F.depth i ≠ 0 := (F.period_pos_of_pos hodd.pos (hpos i) F.depth).ne'
  have hall := ColdStepAtMirrorFrames.blocksCoverLowerLevel F hodd hpos
  have hbond (b : F.Site F.depth × Fin 4) : b ∈ fineBonds F := by simp [fineBonds, hall]
  have hchord : ∀ d, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F) := fun d hd => by
    simp [chordBonds, innerBonds, hall, hd]
  obtain ⟨α, hα0, hαs, -, hαe, hαp, -⟩ := hmo F s a ρA r m p V η w hper hr0.le hchord hsmall hana hdec hunit
  set W₀ := interpolatedField s a ρA m V η with hW₀
  set G : F.GaugeField F.depth → ℝ := subtractTrivial f F y with hGdef
  have hG (q : ℕ) (c : Fin q → F.Site F.depth × Fin 4) (X : Fin q → imaginaryQuaternions) :
      ContDiffAt ℝ k (fun τ : Fin q → ℝ => G (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) W₀)) 0 :=
    (hf.smooth F hlow y W₀ hcold q c X).sub contDiffAt_const
  have hev : (fun τ => G (perturbedField s a ρA m V η w τ)) =ᶠ[𝓝 0] fun τ => G (leftTranslate (α τ) W₀) :=
    hαe.mono fun τ h => by simp only [perturbedField]; rw [h]
  have hk6' : ((k : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hk6
  refine ⟨?_, fun hp1 hpk => ?_⟩
  · have h1 := hsm F F.depth k (Fin p → ℝ) G W₀ α hper hG (fun x b => (hαs x b).of_le hk6') hα0
    exact h1.congr_of_eventuallyEq hev
  · have hp6 : p ≤ 6 := hpk.trans hk6; have hpk' : ((p : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast hpk
    have hp6' : ((p : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hp6
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev p).eq_of_nhds]
    obtain ⟨-, hex⟩ := faaDiBrunoAlongMotion F F.depth p G W₀ α hper (fun q c X => (hG q c X).of_le hpk')
      (fun x b => (hαs x b).of_le hp6') hα0
    rw [hex]; set D := cellSetDiameter (insert (enclosingCell y) (perturbationCells w)) with hD
    have hterm (c : OrderedFinpartition p) : |mixedDerivAlong G W₀ fun m => motionComponent α (c.emb m)| ≤
          runningMax e p * (Real.exp (κ / 2 ^ 10 * L) * (∏ m, M (c.partSize m)) *
            (Cg * (L : ℝ) ^ 4) ^ c.length) * Real.exp (-(2 ^ 7 * κ * D)) := by
      have hlen : c.length ≤ p := c.length_le
      have hlen0 := (c.length_pos hp1).ne'
      have hlenk : ((c.length : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast hlen.trans hpk
      have h1 := mixedDerivBound F F.depth c.length G W₀ (fun m => motionComponent α (c.emb m)) (fineBonds F)
        (fun b => e c.length / torusDecayFactor L (κ / 2 ^ 10) (bondSpan y b)) hper hbond
        (fun q c' X => (hG q c' X).of_le hlenk) (fun b X hX => by
          rw [hGdef, ColdStepAtMirrorFrames.bondDeriv_subtractTrivial_pos hlen0 b X]
          exact hf.decay F hlow y W₀ c.length b X hcold (c.length_pos hp1) (hlen.trans hpk) hX)
      refine h1.trans ?_; have hgeo1 := hgeo.1 F hodd ⟨n, hn64, hside⟩
      have h2 := sum_partition_slots_le (Cg := Cg) (e := e) (w := w) (y := y) hκ hr hL hFL hM hgeo1.2.2.2.2
        (hgeo1.1 F.depth) (fun z => by
          have := hsum F hodd ⟨n, hn64, hside⟩ z
          rwa [hFL] at this) c (he _)
        (A := fun m => motionComponent α (c.emb m)) (fun m x i q => by
          refine (hαp _ (c.emb m) x i q ((c.partSize_le m).trans hp6)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (hM _)
          exact Perturbation.decayWeight_le_exp _ r x i)
      refine h2.trans ?_
      have hP : 0 ≤ ∏ m, M (c.partSize m) := Finset.prod_nonneg fun _ _ => hM _
      have hQ : 0 ≤ (Cg * (L : ℝ) ^ 4) ^ c.length := pow_nonneg (by positivity) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_runningMax e (c.length_pos hp1) hlen)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hP) hQ)) (Real.exp_pos _).le
    have hlE := runningMax_nonneg e p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ hlE
    have h3 : Cp p ≤ ∑ q ∈ Finset.range 7, Cp q :=
      Finset.single_le_sum (f := Cp) (fun q _ => hCp q) (Finset.mem_range.2 (by omega))
    show Cp p ≤ _; simp only [C]; linarith
end YangMills.Construction.Estimates
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames TorusComparison
noncomputable def interpolatedBirth (s a ρA ρ lam x : ℝ) (m : ℕ) (p : ℝ → ℝ) : TopLevelFamily := fun _ Y V => -∫ τ in
    (0 : ℝ)..1, cutoffMean ρ p (weightLawExponent s a ρA lam x m τ V) (cellExponentRemainder s a ρA lam x m Y V)
noncomputable def interpolatedBirthAt (P : StepParameters) (x s : ℝ) : TopLevelFamily :=
  interpolatedBirth s P.a P.chainParams.ρA P.ballRadius P.chainParams.lam x (frameRadius x) P.p
structure InterpolatedBirthBounds (P : StepParameters) (t : ℕ) (x s : ℝ) : Prop where
  integrable : ∀ F, IsCubicTopTorus P.L t P.n₀ F → ∀ (Y : F.Cell) (V : F.GaugeField F.top),
    IsSmallCurvature (5 / 4 * P.σ) V → IntervalIntegrable (fun τ => cutoffMean P.ballRadius P.p
      (weightLawExponent s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) τ V)
      (cellExponentRemainder s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) Y V))
      MeasureTheory.volume 0 1
  isLocalDensity : IsLocalDensity P.L t P.n₀ (5 / 4 * P.σ) (interpolatedBirthAt P x s)
  decay : DerivDecay P.L t P.n₀ (5 / 4 * P.σ) (interpolatedBirthAt P x s)
    fun _ n => P.Cs * Real.exp (-(P.κ / 2 ^ 6 * n))
  isLocalOnTori : IsLocalOnTori P.L t P.n₀ (9 / 8 * P.σ) (interpolatedBirthAt P x s)
    fun r => P.Cs * Real.exp (-(P.κ / 2 ^ 9 * r))
def interpolatedBirthBoundsStatement : Prop :=
  EventuallyInParameters fun P => ∀ (t : ℕ) (x s : ℝ), P.coupling ≤ x → 0 ≤ s → s ≤ 1 → InterpolatedBirthBounds P t x s
end YangMills.Construction.Interpolation

namespace YangMills.Construction.InterpolatedBirths
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison
variable {F : BlockFrame}

theorem weight_at_endpoint (star : Bool) (a ρA lam x : ℝ) (m : ℕ) (f : LocalFamily) (v : ℝ) (V : F.GaugeField F.top) :
    weightLawExponent (segmentEnd star) a ρA lam x m v V =
      fun η => v * stepExponent star a ρA x m f 0 V η + (1 - v) * totalQuadratic lam x η := by
  funext η; simp only [weightLawExponent, interpolatedExponent_segmentEnd star a ρA x m f V η]

theorem remainder_at_endpoint (star : Bool) (a ρA lam x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top) :
    cellExponentRemainder (segmentEnd star) a ρA lam x m Y V =
      fun η => cellExponent star a ρA x m Y V η - cellQuadratic lam x Y η := by
  funext η
  unfold cellExponentRemainder; rw [interpolatedBlockExponent_segmentEnd star a ρA x m Y V η]

theorem birth_at_endpoint (star : Bool) (a ρA ρ lam x : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily) (Y : F.Cell) :
    interpolatedBirth (segmentEnd star) a ρA ρ lam x m p F Y = interactionDensity star a ρA ρ lam x m p f Y := by
  funext V
  simp only [interpolatedBirth, interactionDensity, weight_at_endpoint star a ρA lam x m f, remainder_at_endpoint star]

end YangMills.Construction.InterpolatedBirths
