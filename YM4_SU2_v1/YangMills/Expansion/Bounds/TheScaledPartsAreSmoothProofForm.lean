import YangMills.Expansion.Bounds.ExponentBetweenAtATopProof
import YangMills.Expansion.Bounds.LeastChartEnergyIsSmoothProof
noncomputable section
namespace YangMills.Construction.RescaledParts
open IteratedDerivative
open ChartedEnergyRegularity (logContourAverage
  chartedEnergyOf interpolatedEnergy_zero)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem iteratedDeriv_along_ray {n : ℕ} {R : Z → ℝ} (ξ : Z) (l : ℝ) {i : ℕ} (hf : ContDiffAt ℝ n R (l • ξ))
    (hi : i ≤ n) : iteratedDeriv i (fun l' : ℝ => R (l' • ξ)) l = iteratedFDeriv ℝ i R (l • ξ) fun _ => ξ := by
  have h := iteratedFDeriv_affine_apply derivAlongRulesHold_proof R
    (ContinuousLinearMap.toSpanSingleton ℝ ξ) 0 l (fun _ : Fin i => (1 : ℝ))
    (by simpa using hf.of_le (m := i) (by exact_mod_cast hi))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, zero_add, one_smul] at h
  rwa [iteratedDeriv_eq_iteratedFDeriv]
open Set Filter Topology
section
variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
def secondPartialLeft (f : E₁ × E₂ → ℝ) (a b : E₁) (p : E₁ × E₂) : ℝ :=
  fderiv ℝ (fun x' => fderiv ℝ (fun x'' => f (x'', p.2)) x' a) p.1 b
def pairList {E : Type} (a b : E) : Fin 2 → E := Fin.cons a (Fin.cons b Fin.elim0)
/-- The two directions can themselves vary smoothly with the parameters. -/
theorem smooth_secondPartialLeft {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (f : E₁ × E₂ → ℝ) {p : P}
    {g : P → E₁ × E₂} {a b : P → E₁} (hf : ContDiffAt ℝ 8 f (g p)) (hg : ContDiffAt ℝ 6 g p) (ha : ContDiffAt ℝ 6 a p)
    (hb : ContDiffAt ℝ 6 b p) : ContDiffAt ℝ 6 (fun q => secondPartialLeft f (a q) (b q) (g q)) p := by
  have h := (((hf.fderiv_right (m := 7) (by norm_num)).fderiv_right (m := 6) (by norm_num)).comp p hg)
  refine ((h.clm_apply (hb.prodMk (contDiffAt_const (c := (0 : E₂))))).clm_apply
    (ha.prodMk (contDiffAt_const (c := (0 : E₂))))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp))] with q hq
  have hs : ContDiffAt ℝ 2 f (g q) := hq.of_le (by norm_num)
  refine (derivAlong_fst_slice derivAlongRulesHold_proof f (g q).1 (g q).2 [b q, a q] hs).trans ?_
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact fderiv_apply_clm_const (a q, 0) hd
end
open YangMills.Construction.BlockAverages
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation YangMills.Construction.ScaledVariables
variable {F : BlockFrame}
abbrev ChordCoord (F : BlockFrame) : Type := (FrameChordBond F) × Fin 3
def chordBasis (α : ChordCoord F) : StepVariable (finiteCells F) := bondVariation α.1 (EuclideanSpace.single α.2 1)
def chordCoord (α : ChordCoord F) : StepVariable (finiteCells F) →L[ℝ] ℝ :=
  (EuclideanSpace.proj α.2).comp (ContinuousLinearMap.proj α.1)
theorem chordCoord_apply (α : ChordCoord F) (ζ : StepVariable (finiteCells F)) : chordCoord α ζ = ζ α.1 α.2 := rfl
section
variable {ρ : ℝ} {V : F.GaugeField F.top}
theorem mem_closedScaleBallSet {l : ℝ} {ζ : StepVariable (finiteCells F)} (hl : 0 < l)
    (h : MemScaledBalls ρ l ζ) : (l, ζ) ∈ closedScaleBallSet F ρ := fun b => by
  simpa only [abs_of_pos hl] using (h b).le
theorem IsDecayingPart.scale {Ob : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Bd : StepVariable (finiteCells F) → ℝ} (h : IsDecayingPart ρ V Ob Bd) {l : ℝ} {ζ : StepVariable (finiteCells F)}
    (hl : 0 < l) (hb : MemScaledBalls ρ l ζ) : ContDiffAt ℝ 6 (fun s : ℝ => Ob s ζ V) l := by
  have a := (h.smooth_closed 0 Fin.elim0 Fin.elim0 _ (mem_closedScaleBallSet hl hb)).comp l
    (f := fun s : ℝ => ((s,ζ), (0 : Fin 0 → ℝ))) (by fun_prop)
  simpa only [Function.comp_def, scaledObservable, leftTranslate_bondSpread_at_zero, Nat.cast_ofNat] using a
theorem IsDecayingPart.add {Ob₁ Ob₂ : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Bd₁ Bd₂ : StepVariable (finiteCells F) → ℝ} (h₁ : IsDecayingPart ρ V Ob₁ Bd₁) (h₂ : IsDecayingPart ρ V Ob₂ Bd₂) :
    IsDecayingPart ρ V (fun l ζ V' => Ob₁ l ζ V' + Ob₂ l ζ V') (fun ζ => Bd₁ ζ + Bd₂ ζ) := by
  refine ⟨fun k c X p hp => (h₁.smooth_closed k c X p hp).add (h₂.smooth_closed k c X p hp), ?_⟩
  intro i l ζ hi hl hl₁ hb; have h6 : (i : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (show i ≤ 6 by omega)
  rw [iteratedDeriv_fun_add ((h₁.scale hl hb).of_le h6) ((h₂.scale hl hb).of_le h6)]
  exact (abs_add_le _ _).trans (add_le_add (h₁.deriv_le i l ζ hi hl hl₁ hb) (h₂.deriv_le i l ζ hi hl hl₁ hb))
theorem IsDecayingPart.const_mul {Ob : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Bd : StepVariable (finiteCells F) → ℝ} (h : IsDecayingPart ρ V Ob Bd) (a : ℝ) :
    IsDecayingPart ρ V (fun l ζ V' => a * Ob l ζ V') (fun ζ => |a| * Bd ζ) := by
  refine ⟨fun k c X p hp => contDiffAt_const.mul (h.smooth_closed k c X p hp), ?_⟩
  intro i l ζ hi hl hl₁ hb; rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.deriv_le i l ζ hi hl hl₁ hb) (abs_nonneg _)
theorem IsDecayingPart.sum {ι : Type} (s : Finset ι) {Ob : ι → ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Bd : ι → StepVariable (finiteCells F) → ℝ} (h : ∀ i ∈ s, IsDecayingPart ρ V (Ob i) (Bd i)) :
    IsDecayingPart ρ V (fun l ζ V' => ∑ i ∈ s, Ob i l ζ V') (fun ζ => ∑ i ∈ s, Bd i ζ) := by
  refine ⟨fun k c X p hp => ContDiffAt.sum (s := s) (f := fun j => scaledObservable (Ob j) V c X)
    fun j hj => (h j hj).smooth_closed k c X p hp, @fun i l ζ hi hl hl₁ hb => ?_⟩
  have h6 : (i : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (show i ≤ 6 by omega)
  rw [iteratedDeriv_fun_sum (I := s) (n := i) (f := fun j t => Ob j t ζ V) (fun j hj => ((h j hj).scale hl hb).of_le h6)]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => (h j hj).deriv_le i l ζ hi hl hl₁ hb)
theorem IsDecayingPart.congr_mono {Ob Ob' : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Bd Bd' : StepVariable (finiteCells F) → ℝ}
    (h : IsDecayingPart ρ V Ob Bd) (he : Ob' = Ob) (hB : ∀ ζ, Bd ζ ≤ Bd' ζ) : IsDecayingPart ρ V Ob' Bd' := by
  subst Ob'; exact ⟨h.smooth_closed, fun i l ζ hi hl h₁ hb => (h.deriv_le i l ζ hi hl h₁ hb).trans (hB ζ)⟩
end
section
variable {ρ : ℝ} {Y : F.Cell} {V : F.GaugeField F.top}
def chordMass (ζ : StepVariable (finiteCells F)) : ℝ := ∑ α, |chordCoord α ζ|

theorem chordMass_nonneg (ζ : StepVariable (finiteCells F)) : 0 ≤ chordMass ζ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem chordMass_le (ζ : StepVariable (finiteCells F)) :
    chordMass ζ ≤ 3 * ((1 + (Fintype.card (FrameChordBond F) : ℝ)) * (1 + ‖ζ‖)) := by
  have h (α : ChordCoord F) : |chordCoord α ζ| ≤ ‖ζ‖ :=
    le_trans (PiLp.norm_apply_le (ζ α.1) α.2) (norm_le_pi_norm ζ α.1)
  refine (Finset.sum_le_sum (fun α _ => h α)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, ChordCoord, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [norm_nonneg ζ, Nat.cast_nonneg (α := ℝ) (Fintype.card (FrameChordBond F))]

/-- Sum over the coordinates of all arguments once, before taking any Taylor remainders. -/
theorem directional_bound {i : ℕ} (L : (StepVariable (finiteCells F)) [×i]→L[ℝ] ℝ) {B : ℝ}
    (h : ∀ u : Fin i → ChordCoord F, |L (chordBasis ∘ u)| ≤ B)
    (v : Fin i → StepVariable (finiteCells F)) : |L v| ≤ B * ∏ j, chordMass (v j) := by
  have hv : v = fun j => ∑ α, chordCoord α (v j) • chordBasis α := funext fun j => eq_sum_bondBasisVector (v j)
  conv_lhs => rw [hv, ContinuousMultilinearMap.map_sum]
  rw [show (∏ j, chordMass (v j)) = ∑ u : Fin i → ChordCoord F, ∏ j, |chordCoord (u j) (v j)| from
    Fintype.prod_sum (κ := fun _ : Fin i => ChordCoord F) (fun j α => |chordCoord α (v j)|), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (h u) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

structure HasJetBounds (V : F.GaugeField F.top) (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (B : ℝ) (S : Set (StepVariable (finiteCells F))) (n : ℕ) : Prop where
  smooth : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), ∀ η ∈ S,
    ContDiffAt ℝ (6 + n : ℕ) (rotatedEval G V c X) (η, 0)
  bound : ∀ η ∈ S, ∀ i, n ≤ i → i ≤ n + 1 → ∀ u : Fin i → StepVariable (finiteCells F),
    |iteratedFDeriv ℝ i (fun ζ => G ζ V) η u| ≤ B * ∏ j, chordMass (u j)

theorem HasJetBounds.at_fixed_field {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {B : ℝ} {S : Set (StepVariable (finiteCells F))} {n : ℕ} (h : HasJetBounds V G B S n)
    {η} (hη : η ∈ S) : ContDiffAt ℝ (6 + n : ℕ) (fun ζ => G ζ V) η := by
  have h' := (h.smooth 0 Fin.elim0 Fin.elim0 η hη).comp η (f := fun ζ => (ζ, (0 : Fin 0 → ℝ))) (by fun_prop)
  simpa only [Function.comp_def, rotatedEval, leftTranslate_bondSpread_at_zero] using h'

theorem decayingPart_of_kernel {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {B : ℝ} {S : Set
    (StepVariable (finiteCells F))} (h : HasJetBounds V G B S 0) (hB : 0 ≤ B) (hS : ∀ p ∈ closedScaleBallSet F ρ,
    p.1 • p.2 ∈ S) : IsDecayingPart ρ V (fun l ζ W => G (l • ζ) W) (fun ζ => B * (1 + chordMass ζ)) := by
  refine ⟨fun k c X p hp => ?_, fun i l ζ hi hl _ hb => ?_⟩
  · exact (h.smooth k c X _ (hS p hp)).comp (p, (0 : Fin k → ℝ)) (f := fun q => (q.1.1 • q.1.2, q.2)) (by fun_prop)
  have hη : l • ζ ∈ S := hS _ (mem_closedScaleBallSet hl hb)
  rw [iteratedDeriv_along_ray ζ l (h.at_fixed_field hη) (by omega)]
  refine (h.bound _ hη i (Nat.zero_le _) hi (fun _ => ζ)).trans (mul_le_mul_of_nonneg_left ?_ hB)
  interval_cases i <;> simp [chordMass_nonneg]
end
open MeasureTheory
open scoped Interval
section
def taylorRemainderMean (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) :
    StepVariable (finiteCells F) → F.GaugeField F.top → ℝ := fun η V' => ∫ v in (0 : ℝ)..1, (1 - v) * G (v • η) V'
variable {V : F.GaugeField F.top}
theorem HasJetBounds.taylor {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {B : ℝ}
    {S : Set (StepVariable (finiteCells F))} (hk : HasJetBounds V G B S 0)
    (hstar : ∀ η ∈ S, ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ S) : HasJetBounds V (taylorRemainderMean G) B S 0 := by
  have hM : Continuous fun v : ℝ => 1 - v := by fun_prop
  refine ⟨fun k c X η hη => ?_, fun η hη i _ hi u => ?_⟩
  · let Ψ (p : ℝ × (StepVariable (finiteCells F) × (Fin k → ℝ))) := rotatedEval G V c X (p.1 • p.2.1, p.2.2)
    exact ParametricIntegral.contDiffAt_weighted_parametric_integral 6 hM Ψ (η, 0)
      (fun v hv => (hk.smooth k c X _ (hstar η hη v hv)).comp (v, (η, 0))
        (f := fun p => (p.1 • p.2.1, p.2.2)) (by fun_prop))
  let Φ (p : ℝ × StepVariable (finiteCells F)) := G (p.1 • p.2) V
  have hΦ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (6 : ℕ) Φ (v, η) :=
    (hk.at_fixed_field (hstar η hη v hv)).comp (v, η) (f := fun p => p.1 • p.2) (by fun_prop)
  change |iteratedFDeriv ℝ i (fun x => ∫ v in (0 : ℝ)..1, (1 - v) • Φ (v,x)) η u| ≤ B * ∏ j, chordMass (u j)
  rw [(ParametricIntegral.interval_jets 6 hM Φ η hΦ).2 i (by omega) u, ← Real.norm_eq_abs]
  have hbound (v) (hv : v ∈ Ι (0 : ℝ) 1) :
      ‖(1 - v) • iteratedFDeriv ℝ i (fun y => G (v • y) V) η u‖ ≤ B * ∏ j, chordMass (u j) := by
    rw [uIoc_of_le zero_le_one] at hv; have hvS := hstar η hη v (Ioc_subset_Icc_self hv)
    let L := v • ContinuousLinearMap.id ℝ (StepVariable (finiteCells F))
    have e := iteratedFDeriv_affine_apply derivAlongRulesHold_proof (fun y => G y V) L 0 η u
      (by simpa [L] using (hk.at_fixed_field hvS).of_le (m := i) (by exact_mod_cast (show i ≤ 6 + 0 by omega)))
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, zero_add] at e
    rw [e, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h₁ : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1.le⟩
    have h₂ : v ^ i ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hv.1.le _, pow_le_one₀ hv.1.le hv.2⟩
    refine (RayGradient.norm_smul_le_of_mem_unitInterval h₁ _).trans
      ((RayGradient.norm_smul_le_of_mem_unitInterval h₂ _).trans ?_)
    rw [Real.norm_eq_abs]; exact hk.bound _ hvS i (Nat.zero_le _) hi u
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
def secondDerivKernel (E : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (a b : StepVariable (finiteCells F)) := fun η W => secondDerivAlong (fun ξ => E ξ W) η a b

theorem HasJetBounds.hessian {E : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {B : ℝ}
    {S : Set (StepVariable (finiteCells F))} (h : HasJetBounds V E B S 2) (a b : StepVariable (finiteCells F)) :
    HasJetBounds V (secondDerivKernel E a b) (B * chordMass a * chordMass b) S 0 := by
  refine ⟨fun k c X η hη => ?_, fun η hη i _ hi u => ?_⟩
  · exact smooth_secondPartialLeft (rotatedEval E V c X) (p := (η, 0)) (g := id)
      (a := fun _ => a) (b := fun _ => b) (h.smooth k c X η hη) contDiffAt_id contDiffAt_const contDiffAt_const
  · have hf := h.at_fixed_field hη
    let R := derivAlongRulesHold_proof.1 (StepVariable (finiteCells F)) ℝ; let f := fun z => E z V
    have hfi : ContDiffAt ℝ (i + 2 : ℕ) f η := hf.of_le (by exact_mod_cast (show i + 2 ≤ 6 + 2 by omega))
    have hs : ContDiffAt ℝ i (fun z => secondDerivKernel E a b z V) η := R.contDiffAt f η i [b,a] hfi
    have hpair : List.ofFn (pairList b a) = [b,a] := by simp [pairList, List.ofFn_succ]
    have he := R.iteratedFDeriv_eq f η _ (Fin.append u (pairList b a)) hfi
    rw [List.ofFn_fin_append, hpair, R.append] at he; rw [R.iteratedFDeriv_eq _ _ _ _ hs]
    change |derivAlong (derivAlong f [b,a]) (List.ofFn u) η| ≤ _
    rw [← he]; refine (h.bound _ hη _ (by omega) (by omega) _).trans_eq ?_
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right, Fin.prod_univ_two, pairList]; ring
variable {ρ : ℝ}

def quadraticPart (E : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (b : FrameChordBond F) := fun (l : ℝ)
    (ζ : StepVariable (finiteCells F)) => taylorRemainderMean (secondDerivKernel E (bondVariation b (ζ b)) ζ) (l • ζ)

theorem decayingPart_quadratic {E : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {B : ℝ}
    {S : Set (StepVariable (finiteCells F))} (h : HasJetBounds V E B S 2) (hB : 0 ≤ B) (hstar : ∀ η ∈ S,
    ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ S) (hS : ∀ p ∈ closedScaleBallSet F ρ, p.1 • p.2 ∈ S) (b : FrameChordBond F) :
    IsDecayingPart ρ V (quadraticPart E b) (fun ζ => B * chordMass ζ ^ 2 * (1 + chordMass ζ)) := by
  refine ⟨fun k c X p hp => ?_, fun i l ζ hi hl hl₁ hb => ?_⟩
  · let A := ContinuousLinearMap.single ℝ (fun _ : FrameChordBond F => BondVector) b
    let g (q : ℝ × ((ℝ × StepVariable (finiteCells F)) × (Fin k → ℝ))) := (q.1 • (q.2.1.1 • q.2.1.2), q.2.2)
    let d (q : ℝ × ((ℝ × StepVariable (finiteCells F)) × (Fin k → ℝ))) := q.2.1.2
    refine ParametricIntegral.contDiffAt_weighted_parametric_integral 6
      (M := fun v => 1 - v) (by fun_prop)
      (fun q => secondPartialLeft (rotatedEval E V c X) (A (d q b)) (d q) (g q)) (p, 0) (@fun v hv => ?_)
    refine smooth_secondPartialLeft _ (g := g) (a := fun q => A (d q b)) (b := d)
      (h.smooth k c X _ (hstar _ (hS p hp) v hv)) ?_ ?_ ?_ <;> simp only [g, d] <;> fun_prop
  · have m : chordMass (bondVariation b (ζ b)) ≤ chordMass ζ := Finset.sum_le_sum fun α _ => by
      by_cases h : α.1 = b
      · simp [chordCoord_apply, bondVariation, h]
      · simp [chordCoord_apply, bondVariation, Pi.single_eq_of_ne h]
    have m0 := chordMass_nonneg ζ; have m1 := chordMass_nonneg (bondVariation b (ζ b))
    have hK := (h.hessian (bondVariation b (ζ b)) ζ).taylor hstar
    refine ((decayingPart_of_kernel hK (by positivity) hS).deriv_le i l ζ hi hl hl₁ hb).trans ?_
    rw [sq, ← mul_assoc B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m hB) m0)
      (add_nonneg zero_le_one m0)
end
section
def gapProfile (h : ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  3 / 2 * p.2 - Real.log (h (p.1 ^ 2 * Real.exp (-p.2) / a)) + Real.log (h (p.1 ^ 2 / a))
theorem contDiff_gapProfile {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hp : ∀ u, 0 ≤ u → 0 < h u) {a : ℝ} (ha : 0 < a) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gapProfile h a) := by
  rw [contDiff_iff_contDiffAt]; intro p
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.log (h (p.1 ^ 2 * Real.exp (-p.2) / a))) p := by
    refine ContDiffAt.log (hs.contDiffAt.comp _ ?_) (hp _ (by positivity)).ne'
    exact ((contDiff_fst.pow 2).mul (Real.contDiff_exp.comp contDiff_snd.neg)).contDiffAt.div_const a
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.log (h (p.1 ^ 2 / a))) p := by
    refine ContDiffAt.log (hs.contDiffAt.comp _ ?_) (hp _ (by positivity)).ne'
    exact (contDiff_fst.pow 2).contDiffAt.div_const a
  suffices h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => 3 / 2 * p.2) p from (h3.sub h1).add h2
  · exact contDiffAt_const.mul contDiffAt_snd
theorem haarGapShift_eq_gapProfile {h : ℝ → ℝ} (hg : ∀ u, 0 ≤ u → haarGapTail u = -Real.log (h u)) {a l r : ℝ}
    (ha : 0 < a) : haarGapShift a l r = gapProfile h a (l, Real.log r) := by
  have he : l ^ 2 / (a * Real.exp (Real.log r)) = l ^ 2 * Real.exp (-Real.log r) / a := by
    rw [Real.exp_neg]; field_simp [ha.ne', (Real.exp_pos (Real.log r)).ne']
  rw [haarGapShift, gapProfile, hg _ (by positivity), hg _ (by positivity), he]; ring
variable {V : F.GaugeField F.top}
theorem mem_closedBondBalls_of_scale {ρ : ℝ} :
    ∀ p ∈ closedScaleBallSet F ρ, p.1 • p.2 ∈ ChartedEnergyRegularity.bondBall F ρ := fun p hp b => by
  have h1 : ‖(p.1 • p.2) b‖ = |p.1| * ‖p.2 b‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact h1.symm ▸ hp b
def minimizerHaarLogRatio (a ρ : ℝ) (b₀ : FrameChordBond F) : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ :=
  fun η V' => haarLogRatio (coordsAboveFrame true a ρ 0 V' η b₀.1.1 b₀.1.2)
theorem interpolatedHaarLogRatio_zero (a ρ : ℝ) (m : ℕ) (b₀ : FrameChordBond F) :
    (interpolatedHaarLogRatio 0 a ρ m b₀ : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) =
      minimizerHaarLogRatio a ρ b₀ := funext fun η => funext fun V' => by
  simp only [interpolatedHaarLogRatio, minimizerHaarLogRatio, ContourKernels.SharedEstimates.interpolatedCoords_zero]
theorem jetBounds_of_interpolation {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {S : Set (StepVariable (finiteCells F))} {D : ℕ → ℕ → ℝ} {n : ℕ} {B r : ℝ} {P : Finset F.Cell}
    (hn : n ≤ 2) (hne : Nonempty (FrameChordBond F)) (hr : 0 ≤ r) (hD : ∀ i j, 0 < D i j) (hB : ∀ i ≤ 8, D i 0 ≤ B)
    (hval : n = 0 → ∀ η ∈ S, |G η V| ≤ B)
    (hjet : ∀ η ∈ S, ∀ (l j : ℕ) (b : Fin l → FrameChordBond F)
      (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
      (X : Fin j → imaginaryQuaternions), n ≤ l → 1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
      HasDecayingKernelAt G (D l j) r P η V b u c X) :
    HasJetBounds V G B S n := by
  have hsm (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (η) (hη : η ∈ S) :
      ContDiffAt ℝ (6 + n : ℕ) (rotatedEval G V c X) (η, 0) := by
    refine ChartDisplacement.rotatedEval_contDiffAt
      (Estimates.joint_contDiffAt_of_long_rotations (G := G) (V := V) (η := η) (order := 6 + n) ?_ c X)
    exact fun j c' X' _ hX => MixedDerivAlong.contDiffAt_rotatedEval (6 + n) V G η c' X' hne
      fun l b u hl hu => (hjet η hη l j b u c' X' (hn.trans hl) (by omega) hu hX).1
  refine ⟨hsm, fun η hη i hi hi' => directional_bound _ (fun u => ?_)⟩
  by_cases hz : i = 0
  · subst i; rw [iteratedFDeriv_zero_apply]; exact hval (by omega) η hη
  let c : Fin 0 → F.Site F.top × Fin 4 := Fin.elim0
  let X : Fin 0 → imaginaryQuaternions := Fin.elim0
  have h := (hjet η hη i 0 (fun j => (u j).1) (fun j => EuclideanSpace.single (u j).2 1) c X
    hi (by omega) (fun _ => by simp) (fun j => j.elim0)).2
  rw [ChartDisplacement.jointMixedDeriv_eq_sndJet G η V _ _ c X
    ((hsm 0 c X η hη).of_le (by exact_mod_cast (show i + 0 ≤ 6 + n by omega)))] at h
  have e : ParameterListDerivatives.sndJet (rotatedEval G V c X) 0 (fun j : Fin 0 => Pi.single j 1) =
      fun ζ => G ζ V := by
    funext ζ
    simp only [ParameterListDerivatives.sndJet, iteratedFDeriv_zero_apply, rotatedEval,
      leftTranslate_bondSpread_at_zero]
  rw [e] at h; refine h.trans ((mul_le_of_le_one_right (hD i 0).le ?_).trans (hB i (by omega)))
  exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
end

variable {V : F.GaugeField F.top} {ρ : ℝ} {Y : F.Cell}
def gapTerm (a ρA : ℝ) (c₀ : F.Site F.top × Fin 4) : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ :=
  fun l ζ V' => haarGapShift a l ‖BlockAverages.contourAverage (fieldAboveFrame true a ρA 0 V' (l • ζ)) c₀‖
private theorem gapAlongRay {g : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {l A M : ℝ}
    (hg : ContDiff ℝ (6 : ℕ) g) (hc : ContDiffAt ℝ 6 f l) (hM0 : 0 ≤ M) (hA : 1 ≤ A)
    (hM : ∀ p, p ≤ 6 → ‖iteratedFDeriv ℝ p g (l, f l)‖ ≤ M) (hd : |deriv f l| ≤ A) {i : ℕ} (hi : i ≤ 1) :
    |iteratedDeriv i (fun s => g (s, f s)) l| ≤ M * A := by
  interval_cases i
  · rw [iteratedDeriv_zero]
    have h0 := hM 0 (by norm_num); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans (le_mul_of_one_le_right hM0 hA)
  · have hf := (hasDerivAt_id' l).prodMk ((hc.differentiableAt (by norm_num)).hasDerivAt)
    have he := ((hg.differentiable (by norm_num) (l, f l)).hasFDerivAt.comp_hasDerivAt l hf).deriv
    have hb := hM 1 (by norm_num); rw [norm_iteratedFDeriv_one] at hb
    rw [iteratedDeriv_one, show (fun s => g (s, f s)) = g ∘ (fun s => (s, f s)) from rfl, he, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hb _).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def, norm_one, Real.norm_eq_abs]; exact max_le hA hd) hM0
theorem decayingPart_gapTerm {a ρA B M : ℝ} {c₀ : F.Site F.top × Fin 4} {h : ℝ → ℝ}
    (hk : HasJetBounds V (logContourAverage a ρA c₀) B (ChartedEnergyRegularity.bondBall F ρ) 0) (hB : 1 ≤ B) (ha : 0 < a)
    (hg : ContDiff ℝ (6 : ℕ) (gapProfile h a)) (htail : ∀ u, 0 ≤ u → haarGapTail u = -Real.log (h u)) (hM0 : 0 ≤ M)
    (hM : ∀ η ∈ ChartedEnergyRegularity.bondBall F ρ, ∀ s : ℝ, |s| ≤ 1 → ∀ p, p ≤ 6 →
      ‖iteratedFDeriv ℝ p (gapProfile h a) (s, logContourAverage a ρA c₀ η V)‖ ≤ M)
    : IsDecayingPart ρ V (gapTerm a ρA c₀)
        (fun ζ => (M * B) * (1 + chordMass ζ)) := by
  have eq : gapTerm a ρA c₀ = fun s ζ W => gapProfile h a (s, logContourAverage a ρA c₀ (s • ζ) W) := by
    funext s ζ W; simp only [gapTerm, haarGapShift_eq_gapProfile htail ha, logContourAverage]
  rw [eq]
  have hP := decayingPart_of_kernel hk (zero_le_one.trans hB) mem_closedBondBalls_of_scale
  refine ⟨?_, ?_⟩
  · intro k c X p hp
    have hsm : ContDiffAt ℝ (6 : ℕ)
        (fun q : (ℝ × StepVariable (finiteCells F)) × (Fin k → ℝ) => q.1.1) (p, 0) := by fun_prop
    exact hg.contDiffAt.comp (p, (0 : Fin k → ℝ)) (hsm.prodMk (hP.smooth_closed k c X p hp))
  intro i l ζ hi hl hl' hb
  have hd := hP.deriv_le 1 l ζ le_rfl hl hl' hb; rw [iteratedDeriv_one] at hd
  have hv := mem_closedBondBalls_of_scale (F := F) (ρ := ρ) (l, ζ) (mem_closedScaleBallSet hl hb)
  rw [mul_assoc]
  exact gapAlongRay (f := fun s => logContourAverage a ρA c₀ (s • ζ) V) hg (hP.scale hl hb)
    hM0 (one_le_mul_of_one_le_of_one_le hB (le_add_of_nonneg_right (chordMass_nonneg ζ)))
    (hM _ hv l (by rwa [abs_of_pos hl])) hd hi
theorem final_power_bounds {A u : ℝ} (hA0 : 0 ≤ A) (hu : 1 ≤ u) (hA : A ≤ 3 * u) :
    A ^ 2 * (1 + A) ≤ 36 * u ^ 3 ∧ 1 + A ≤ 4 * u ^ 3 := by
  have p1 : 1 + A ≤ 4 * u := by linarith
  have pA : A ^ 2 ≤ (3 * u) ^ 2 := pow_le_pow_left₀ hA0 hA 2
  constructor
  · exact (mul_le_mul pA p1 (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · exact p1.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hu (by norm_num)) (by norm_num))
def cellTopBonds (F : BlockFrame) (Y : F.Cell) : Finset (F.Site F.top × Fin 4) :=
  (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y)
def cellChordBonds (F : BlockFrame) (Y : F.Cell) : Finset (FrameChordBond F) :=
  Finset.univ.filter (fun b => enclosingCell b.1.1 = Y)
theorem rescaledPartsSmooth_proof (hC : ChartedFieldContourBound) (hFB : Interpolation.interpolatedFramesStatement)
    (hKe : Interpolation.interpolationKernelBoundsStatement) (hTail : ScaledVariables.HaarGapTailSmooth)
    (hBonds : CellCounting.BondsPerCellBounded) : StepDensities.rescaledPartsSmoothStatement := by
  obtain ⟨Kfamily, Dfamily, -, hDp, h2⟩ := hKe
  obtain ⟨_, _, _, h1⟩ := hFB
  obtain ⟨h, hs, hp, htail⟩ := hTail
  have A := EventuallyInParameters.and (EventuallyInParameters.and h1 h2)
    ChartedEnergyRegularity.eventually_contour_floors
  have B : EventuallyOrdered _ := EventuallyInParameters.mono A fun T g _ _ => g
  refine EventuallyOrdered.mono B fun T hT _ g => ?_
  obtain ⟨⟨fr, kernels⟩, ⟨h64, -⟩, hw⟩ := g; obtain ⟨N, hN⟩ := hBonds T.L hT.odd_L
  let Kf := Kfamily (rateParameters T)
  let D := Dfamily (rateParameters T); have hD : ∀ i j, 0 < D i j := hDp _
  have ha : 0 < T.a := lt_of_lt_of_le one_pos hT.one_le_a; have hκ : 0 < T.κ := hT.κ_pos
  have hg6 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gapProfile h T.a) := contDiff_gapProfile hs hp ha
  have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM0, hM⟩ := ScaleDerivatives.exists_uniform_derivative_bound
    (n := 6) (F := gapProfile h T.a) hbox (fun _ _ => (contDiff_infty.1 hg6 6).contDiffAt)
  -- Only derivatives in the chord variables enter these jet bounds.
  obtain ⟨B₁, hB₁1, hB⟩ := FrameDensity.orderBound (fun i => D i 0) 8
  have hB₁0 : 0 ≤ B₁ := zero_le_one.trans hB₁1
  set Cg := M * B₁ with hCg; have hCg0 : 0 ≤ Cg := mul_nonneg hM0.le hB₁0
  set B₄ := |T.lam / 2| with hB₄; have hB₄0 : 0 ≤ B₄ := abs_nonneg _
  set K₁ := 36 * (N : ℝ) * B₁ + (N : ℝ) * B₄ + 16 * Cg + 4 * (N : ℝ) * B₁ with hK₁
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _; have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁, hK₁0, fun t F V Y hF hV => ?_⟩
  have hs1 := hF.extent_ge ((by decide : 2 ≤ 64).trans h64)
  have hodd : Odd F.blockSide := hF.1 ▸ hT.odd_L
  have hbonds := ExponentBoundSteps.nonempty_chordBonds blocksCoverLowerLevel hodd hs1
  have frame := ((fr t T.coupling le_rfl).one_torus F V 0 hF hV le_rfl zero_le_one).small
  have hKst : ∀ η ∈ ChartedEnergyRegularity.bondBall F T.ballRadius, HasInterpolationKernels 0 T.a T.ρA T.κ T.chainParams.κ₂
      T.chainParams.δ₂ T.coupling (frameRadius T.coupling) Kf D V η :=
    fun η hη => kernels T.coupling t F V 0 η le_rfl hF hV le_rfl zero_le_one hη
  have hr0 : 0 ≤ T.chainParams.δ₂ := hT.chain_admissible.classical.1.2.2.2.1.le
  have hlog (c) (η) (hη : η ∈ ChartedEnergyRegularity.bondBall F T.ballRadius) :
      |logContourAverage T.a T.ρA c η V| ≤ 1 :=
    RunningCouplingSlope.StepDensityLocality.abs_log_le_one
      (ChartedEnergyRegularity.half_le_contourAverage hC T hT hF.1 hs1 hw frame hη c)
      (ColdStepAtMirrorFrames.norm_contourAverage_le_one hodd _ c)
  have hhaar (b : FrameChordBond F) (η) (hη : η ∈ ChartedEnergyRegularity.bondBall F T.ballRadius) :
      |minimizerHaarLogRatio T.a T.ρA b η V| ≤ 1 :=
    Estimates.haarLogRatio_bound _ ((ChartedEnergyRegularity.coordsAboveFrame_norm_le T hT.σ_pos frame hη b).1.trans
        hT.chain_admissible.classical.1.2.1)
  have hSq (b : FrameChordBond F) (_ : b ∈ cellChordBonds F Y) :
      IsDecayingPart T.ballRadius V (fun _ ζ _ => ‖ζ b‖ ^ 2) (fun ζ => ‖ζ‖ ^ 2) := by
    refine ⟨fun k c X p hp' => ?_, fun i l ζ hi _ _ _ => ?_⟩
    · have hf : ContDiff ℝ (6 : ℕ) (fun ζ : StepVariable (finiteCells F) => ‖ζ b‖ ^ 2) :=
        (contDiff_apply ℝ (fun _ => BondVector) b).norm_sq ℝ
      have hg : ContDiff ℝ (6 : ℕ) (fun q : (ℝ × StepVariable (finiteCells F)) × (Fin k → ℝ) => q.1.2) := by fun_prop
      exact (hf.comp hg).contDiffAt
    · interval_cases i
      · rw [iteratedDeriv_zero, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ζ b) _
      · simp [iteratedDeriv_one, sq_nonneg]
  have hGp : ∀ c ∈ cellTopBonds F Y, IsDecayingPart T.ballRadius V (gapTerm T.a T.ρA c)
      (fun ζ => Cg * (1 + chordMass ζ)) := fun c hc => by
    have hk : HasJetBounds V (logContourAverage T.a T.ρA c) B₁ (ChartedEnergyRegularity.bondBall F T.ballRadius) 0 := by
      refine jetBounds_of_interpolation (P := {c.1}) (r := 2 ^ 8 * T.κ) (by norm_num)
        hbonds (by positivity) hD hB (fun _ η hη => (hlog c η hη).trans hB₁1)
        fun η hη l j b u c' X _ h1 hu hX => ?_
      simpa only [ChartedEnergyRegularity.logContourNorm_zero] using (hKst η hη).logContour c l j b u c' X h1 hu hX
    exact decayingPart_gapTerm hk hB₁1 ha (contDiff_infty.1 hg6 6) htail hM0.le
      (fun η hη s hs' p hp' => hM p hp' _ ⟨abs_le.1 hs', abs_le.1 (hlog c η hη)⟩)
  have hHr : ∀ b ∈ cellChordBonds F Y, IsDecayingPart T.ballRadius V
      (fun l ζ W => minimizerHaarLogRatio T.a T.ρA b (l • ζ) W)
      (fun ζ => B₁ * (1 + chordMass ζ)) := fun b _ => by
    refine decayingPart_of_kernel (G := minimizerHaarLogRatio T.a T.ρA b) ?_ hB₁0 mem_closedBondBalls_of_scale
    refine jetBounds_of_interpolation (P := {enclosingCell b.1.1}) (r := 2 ^ 8 * T.κ) (by norm_num)
      hbonds (by positivity) hD hB (fun _ η hη => (hhaar b η hη).trans hB₁1)
      fun η hη l j b' u c X _ h1 hu hX => ?_
    simpa only [interpolatedHaarLogRatio_zero] using (hKst η hη).haar b l j b' u c X h1 hu hX
  have hQ (b : FrameChordBond F) (_ : b ∈ cellChordBonds F Y) : IsDecayingPart T.ballRadius V
      (quadraticPart (chartedEnergyOf T.a T.ρA) b) (fun ζ => B₁ * chordMass ζ ^ 2 * (1 + chordMass ζ)) := by
    have hE : HasJetBounds V (chartedEnergyOf T.a T.ρA) B₁ (ChartedEnergyRegularity.bondBall F T.ballRadius) 2 := by
      refine jetBounds_of_interpolation (P := ∅) (by norm_num) hbonds hr0 hD hB
        (by norm_num) fun η hη l j b u c X hl _ hu hX => ?_
      simpa only [interpolatedEnergy_zero] using (hKst η hη).energy l j b u c X hl hu hX
    exact decayingPart_quadratic hE hB₁0 (fun η hη v hv i =>
      (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hv (η i)).trans (hη i))
      mem_closedBondBalls_of_scale b
  have hcardB : ((cellChordBonds F Y).card : ℝ) ≤ N := by
    exact_mod_cast hN F hF.1 (FrameChordBond F) (fun b => b.1) Subtype.val_injective Y
  have hcardG : ((cellTopBonds F Y).card : ℝ) ≤ 4 := by
    exact_mod_cast Interpolation.AtTop.card_innerBonds_at_cell_le Y
  have hgood := (((IsDecayingPart.sum (cellChordBonds F Y) hQ).add
    ((IsDecayingPart.sum (cellTopBonds F Y) hGp).const_mul (-1))).add
    ((IsDecayingPart.sum (cellChordBonds F Y) hHr).const_mul (-1))).add
    ((IsDecayingPart.sum (cellChordBonds F Y) hSq).const_mul (-(T.lam / 2)))
  refine hgood.congr_mono ?_ ?_
  · funext l ζ V'
    simp only [rescaledCellRemainder, rescaledCellTerm, quadraticPart, taylorRemainderMean, secondDerivKernel,
      chartedEnergyOf, cellTopBonds, gapTerm, minimizerHaarLogRatio, cellChordBonds, Finset.sum_filter, mul_smul]
    ring
  · intro ζ; rw [mul_assoc K₁, ← mul_pow]
    obtain ⟨p2, p3⟩ := final_power_bounds (chordMass_nonneg ζ) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_right (norm_nonneg ζ))) (chordMass_le ζ)
    set w := ((1 + (Fintype.card (FrameChordBond F) : ℝ)) * (1 + ‖ζ‖)) ^ 3
    have h0 := chordMass_nonneg ζ
    have t1 : ((cellChordBonds F Y).card : ℝ) * (B₁ * chordMass ζ ^ 2 * (1 + chordMass ζ)) ≤ N * (B₁ * (36 * w)) := by
      rw [mul_assoc B₁]; exact mul_le_mul hcardB (mul_le_mul_of_nonneg_left p2 hB₁0) (by positivity) hNn
    have hw : ‖ζ‖ ^ 2 ≤ w := by
      let v := (1 + (Fintype.card (FrameChordBond F) : ℝ)) * (1 + ‖ζ‖)
      have he : 1 + ‖ζ‖ ≤ v := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg ζ) ((le_add_of_nonneg_left zero_le_one).trans he) 2).trans
        (pow_le_pow_right₀ ((le_add_of_nonneg_right (norm_nonneg ζ)).trans he) (by norm_num : 2 ≤ 3))
    have t4 := mul_le_mul_of_nonneg_left (mul_le_mul hcardB hw (sq_nonneg _) hNn) hB₄0
    simp only [Finset.sum_const, nsmul_eq_mul, abs_neg, abs_one, one_mul]
    have a1 : ((cellTopBonds F Y).card : ℝ) * (Cg * (1 + chordMass ζ)) ≤ 4 * (Cg * (4 * w)) :=
      mul_le_mul hcardG (mul_le_mul_of_nonneg_left p3 hCg0)
        (mul_nonneg hCg0 (add_nonneg zero_le_one (chordMass_nonneg ζ))) (by norm_num)
    have a2 : ((cellChordBonds F Y).card : ℝ) * (B₁ * (1 + chordMass ζ)) ≤ (N : ℝ) * (B₁ * (4 * w)) :=
      mul_le_mul hcardB (mul_le_mul_of_nonneg_left p3 hB₁0)
        (mul_nonneg hB₁0 (add_nonneg zero_le_one (chordMass_nonneg ζ))) hNn
    rw [hK₁]; rw [hB₄] at t4 ⊢; linarith only [t1, t4, a1, a2]
end YangMills.Construction.RescaledParts
end
