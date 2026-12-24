import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Frames.FirstVariationAtAFlatField
import YangMills.Polymers.Bounds.JointDisplacementSmoothness
import YangMills.Minimizers.Chains.MeansOfAPotential
import YangMills.Polymers.Frames.ClassicalChainAtGivenNumbersProof
open scoped Quaternion Topology Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages Calculus
variable {F : BlockFrame}
namespace TwoFieldComparison
theorem agreeOnBall_leftTranslate {F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell} {V : F.GaugeField F.top}
    {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ} (hA : AgreeOnBall S V S' V' Y Y' r) {k : ℕ}
    (h : Fin k → (Fin 4 → ℤ) × Fin 4) (hb : ∀ l, BondWithinRadius r (h l)) (X : Fin k → imaginaryQuaternions)
    (τ : Fin k → ℝ) : AgreeOnBall S (leftTranslate (bondSpread (bondsAt Y h) X τ) V) S'
    (leftTranslate (bondSpread (bondsAt Y' h) X τ) V') Y Y' r := by
  obtain ⟨h1, h2, h3, h4⟩ := hA; refine ⟨h1, h2, h3, fun b hbb => ?_⟩
  simp only [leftTranslate]; rw [h4 b hbb]; congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  have key : ∀ {G : BlockFrame} (Z : G.Cell), (∀ i, G.extent i = 0 ∨ 2 * r + 2 < G.extent i) →
      (bondsAt Z h l = (Z + _root_.YangMills.Construction.BlockAverages.siteOfCoords G.top b.1, b.2) ↔ h l = b) := fun {G} Z hG => by
    constructor <;> intro e
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e; simp only [bondsAt] at e1 e2
      exact Prod.ext (siteOfCoords_top_injective_on_ball hG (hb l).1 hbb.1 (add_left_cancel e1)) e2
    · simp only [bondsAt, e]
  by_cases hl : h l = b
  · rw [if_pos ((key Y h1).mpr hl), if_pos ((key Y' h2).mpr hl)]
  · rw [if_neg (fun e => hl ((key Y h1).mp e)), if_neg (fun e => hl ((key Y' h2).mp e))]
def BoundedJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) (B : ℝ) (G : F.GaugeField F.top → E)
    (W : F.GaugeField F.top) : Prop := IsBondAnalyticAt G W ∧ ∀ (c : Fin p → F.Site F.top × Fin 4)
    (X : Fin p → imaginaryQuaternions), AreUnitVectors X → ‖bondDeriv G W c X‖ ≤ B

theorem BoundedJet.onList {k p : ℕ} {B : ℝ} {G : F.GaugeField F.top → ℝ} {W : F.GaugeField F.top}
    (H : BoundedJet p B G W) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) : JetOnList p B G c X W := ⟨(H.1 k c X).contDiffAt, fun e => H.2 _ _ fun i => hX _⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem bondDeriv_comp_dual {G : F.GaugeField F.top → E} {W : F.GaugeField F.top}
    (hG : IsBondAnalyticAt G W) (ℓ : E →L[ℝ] ℝ) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) : bondDeriv (ℓ ∘ G) W c X = ℓ (bondDeriv G W c X) := by
  let g := fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) W)
  have hg : ContDiffAt ℝ k g 0 := (hG k c X).contDiffAt
  change iteratedFDeriv ℝ k (ℓ ∘ g) 0 _ = _; rw [ℓ.iteratedFDeriv_comp_left hg le_rfl]; rfl

theorem BoundedJet.comp_dual {G : F.GaugeField F.top → E} {W : F.GaugeField F.top} {k : ℕ} {B : ℝ}
    (h : BoundedJet k B G W) (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) : BoundedJet k B (ℓ ∘ G) W := by
  refine ⟨fun n c X => (ℓ.analyticAt _).comp (h.1 n c X), fun c X hX => ?_⟩
  rw [bondDeriv_comp_dual h.1]; exact (ℓ.le_of_opNorm_le hℓ _).trans (by simpa only [one_mul] using h.2 c X hX)

theorem polarize {k : ℕ} {f g : (Fin k → ℝ) → ℝ} {D : ℝ} (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0)
    (h : ∀ v : Fin k → ℝ, (∀ l, |v l| ≤ 1) →
      |iteratedFDeriv ℝ k f 0 (fun _ => v) - iteratedFDeriv ℝ k g 0 (fun _ => v)| ≤ D) :
    |iteratedFDeriv ℝ k f 0 (fun l => Pi.single l 1) - iteratedFDeriv ℝ k g 0 (fun l => Pi.single l 1)| ≤
      (2 : ℝ) ^ k / k.factorial * D := by
  let A := iteratedFDeriv ℝ k f 0 - iteratedFDeriv ℝ k g 0
  have hsym : ∀ (σ : Equiv.Perm (Fin k)) v, A (v ∘ σ) = A v := fun σ v => by
    simp only [A, sub_apply, IteratedDerivative.iteratedFDeriv_perm hf v σ,
      IteratedDerivative.iteratedFDeriv_perm hg v σ]
  exact MultilinearLine.abs_of_diagonal A hsym h

private theorem cold_translate {k : ℕ} {W : F.GaugeField F.top} {S : Finset F.Cell}
    {s t τ₀ : ℝ} (ht : s + 4 * (k * τ₀) ≤ t) (hW : IsCold S F.top s W) (c : Fin k → F.Site F.top × Fin 4)
    {X : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X)
    {v : Fin k → ℝ} (hv : ∀ l, |v l| ≤ 1) {z : ℝ} (hz : |z| ≤ τ₀) :
    IsCold S F.top t (leftTranslate (bondSpread c X (z • v)) W) := by
  have hmove (y) (i) : ‖bondSpread c X (z • v) y i‖ ≤ k * τ₀ := by
    refine norm_sum_matching_smul_le_card c hX (z • v) (y, i) fun l => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv l)).trans hz
  exact fun p hp => (plaquetteDefect_leftTranslate_le_add _ W hmove p).trans_lt
    ((add_lt_add_left (hW p hp) _).trans_le ht)

/-- Interpolation costs half the exponent. A variable radius is needed only at first order. -/
theorem cold_gap (σ Q : ℝ) (N : ℕ → ℝ) (hσ : 0 < σ) (hQ : 0 < Q) (hN : ∀ n, 0 ≤ N n) : ∃ D : ℕ → ℝ,
    ∀ (k : ℕ), 1 ≤ k → ∀ {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell}
      {G : F.GaugeField F.top → E} {G' : F'.GaugeField F'.top → E}
      {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
      {s t q x : ℝ}, 0 < q → (k = 1 ∨ q = 1) → 0 < x → x ≤ 1 → s + 4 * (q * σ) ≤ t →
      (∀ W, IsCold S F.top t W → BoundedJet (2 * k) (N (2 * k)) G W) →
      (∀ W', IsCold S' F'.top t W' → BoundedJet (2 * k) (N (2 * k)) G' W') →
      (∀ W W', IsCold S F.top t W → IsCold S' F'.top t W' → AgreeOnBall S W S' W' Y Y' r →
        ‖G W - G' W'‖ ≤ Q * (q * x) ^ 2) →
      IsCold S F.top s V → IsCold S' F'.top s V' → AgreeOnBall S V S' V' Y Y' r →
      ∀ (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
        (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
        ‖mixedBondDerivative G V (offsetBonds Y h) X - mixedBondDerivative G' V' (offsetBonds Y' h) X‖ ≤
          q * D k * x := by
  choose A hA hland using fun k (hk : 1 ≤ k) => landauKolmogorovAtZero_holds (2 * k) k (by omega)
  let D (k : ℕ) := if hk : 1 ≤ k then
    (2 : ℝ) ^ k / k.factorial * (A k hk * (Q / (σ / k) ^ k +
      Real.sqrt Q * Real.sqrt (2 * ((k : ℝ) ^ (2 * k) * N (2 * k))))) else 1
  refine ⟨D, ?_⟩
  intro k hk F F' S S' G G' V V' Y Y' r s t q x hq hqk hx hx1 htt hG hG' hcomp hV hV' hag h X hb hX
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [D, dif_pos hk]; let τ := q * (σ / k)
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : s + 4 * (k * τ) ≤ t := by
    rw [show k * τ = q * σ by unfold τ; field_simp]
    exact htt
  have hst : s ≤ t := by linarith [show 0 < q * σ by positivity]
  have a := (hG V (fun p hp => (hV p hp).trans_le hst)).1
  have a' := (hG' V' (fun p hp => (hV' p hp).trans_le hst)).1
  let c := bondsAt Y h; let c' := bondsAt Y' h
  obtain ⟨ℓ, hℓ, heq⟩ := exists_dual_vector'' ℝ (bondDeriv G V c X - bondDeriv G' V' c' X)
  have he : |ℓ (bondDeriv G V c X - bondDeriv G' V' c' X)| = ‖bondDeriv G V c X - bondDeriv G' V' c' X‖ := by
    simpa using congrArg abs heq
  change ‖bondDeriv G V c X - bondDeriv G' V' c' X‖ ≤ _
  rw [← he, map_sub, ← bondDeriv_comp_dual a, ← bondDeriv_comp_dual a']
  have diag (v : Fin k → ℝ) (hv : ∀ l, |v l| ≤ 1) :=
    diagonal_gap (G := ℓ ∘ G) (G' := ℓ ∘ G') (V := V) (V' := V') c c' X v le_rfl (show k ≤ 2 * k by omega) hv
      hτ (by positivity : 0 < Q * (q * x) ^ 2) (hN (2 * k)) (hland k hk)
      (fun z hz => ((hG _ (cold_translate ht hV c hX hv hz)).comp_dual ℓ hℓ).onList c X hX)
      (fun z hz => ((hG' _ (cold_translate ht hV' c' hX hv hz)).comp_dual ℓ hℓ).onList c' X hX)
      (fun z hz => by
        simp only [Function.comp_apply, ← map_sub]
        refine (ℓ.le_of_opNorm_le hℓ _).trans ?_; rw [one_mul]
        exact hcomp _ _ (cold_translate ht hV c hX hv hz) (cold_translate ht hV' c' hX hv hz)
          (agreeOnBall_leftTranslate hag h hb X (z • v)))
  refine (polarize ((ℓ.analyticAt _).comp (a k c X)).contDiffAt
    ((ℓ.analyticAt _).comp (a' k c' X)).contDiffAt diag).trans ?_
  have hratio : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
  rw [hratio, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hQ.le, Real.sqrt_sq (show 0 ≤ q * x by positivity)]
  have hqpow : q ^ k = q := by rcases hqk with rfl | rfl <;> simp
  have hd : Q * (q * x) ^ 2 / τ ^ k ≤ q * x * (Q / (σ / k) ^ k) := by
    unfold τ; rw [mul_pow q (σ / k), hqpow]
    field_simp; exact hx1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hd _) (hA k hk).le) (by positivity : 0 ≤ (2 : ℝ) ^ k / k.factorial)).trans_eq ?_
  ring
end TwoFieldComparison
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.BlockAverages
namespace AnalyticCellShares
variable {F : BlockFrame} {S : Finset F.Cell}
-- Small
theorem rotatedField_zero (V : F.GaugeField F.top) :
    rotatedField (fun _ _ => (0 : imaginaryQuaternions)) V = V := funext fun y => funext fun i => by
  simp [rotatedField, BlockAverages.expUnit_at_zero]
theorem bondSpread_zero {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    bondSpread c X (0 : Fin k → ℝ) = fun _ _ => 0 := funext fun y => funext fun i => by
  simp [bondSpread]
open YangMills.Construction.Estimates.DisplacementCoordinates in
theorem isBondAnalyticAt_of_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : F.GaugeField F.top → E}
    {V : F.GaugeField F.top}
    (h : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k →
      AreUnitVectors X → AnalyticAt ℝ (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c X σ) V)) 0) :
    IsBondAnalyticAt G V := fun k c X => by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (fun σ : Fin 0 → ℝ => G (rotatedField (bondSpread c X σ) V)) =
        fun _ => G (rotatedField (bondSpread c X 0) V) := funext fun σ => by
      rw [Subsingleton.elim σ 0]
    exact this.symm ▸ analyticAt_const
  · let Xh := fun l => normalize (X l); have h1 := h k c Xh hk (fun l => norm_normalize _)
    have h2 : AnalyticAt ℝ (fun σ : Fin k → ℝ => G (rotatedField (bondSpread c Xh σ) V))
        (normScaling X 0) := by rwa [map_zero]
    refine (h2.comp ((normScaling X).analyticAt 0)).congr (Filter.Eventually.of_forall fun σ => ?_)
    exact congrArg (fun D => G (rotatedField D V)) (bondSpread_normScaling c X σ).symm
theorem topVariationAlong_bondSpread {k : ℕ} {ι : Type} [Fintype ι] (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (η : ι → Fin k → ℝ) (t : ι → ℝ) :
    topVariationAlong (fun β => bondSpread c X (η β)) t = bondSpread c X (∑ β, t β • η β) := funext fun y => funext fun i => by
  simp only [topVariationAlong, bondSpread, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_; split_ifs
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  · simp
section Tops
open ChartCoordinates PatchLocality
theorem cellSupDist_le_one_of_mem_topBonds {Y : F.Cell} {b : F.Site F.top × Fin 4}
    (hb : b ∈ topBondsMeetingCell S Y) : cellSupDist Y b.1 ≤ 1 := by
  rcases (Finset.mem_filter.1 hb).2 with h | h
  · rw [h, cellSupDist_self]; exact Nat.zero_le _
  · rw [← h, cellSupDist_comm]; exact BlockWeights.cellSupDist_add_unitStep_le _ _
theorem cellShare_nonneg {a : ℝ} (ha : 0 ≤ a) (Y : F.Cell) (X : F.FieldChain) : 0 ≤ cellShare a S Y X := by
  refine add_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg ?_ ?_) (mul_nonneg ha ?_)
  · exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  · linarith [BlockAverages.re_coe_le_one (plaquetteHolonomy (X 0) p)]
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ => mul_nonneg ?_ (MinimalChain.blockFit_nonneg _ _ c)
    split_ifs <;> norm_num
theorem minimalCellShare_of_not_mem (hodd : Odd F.blockSide) {a : ℝ} {Y : F.Cell} (hY : Y ∉ S)
    (V : F.GaugeField F.top) : minimalCellShare a S Y V = 0 := by
  unfold minimalCellShare; split_ifs
  · rw [← MinimalCellShareSum.gaugedCellShare_one]
    exact MinimalCellShareSum.gaugedCellShare_of_not_mem hodd hY _ _
  · rfl
def ReadsRotatedTops (a θ del Ca CL σ₀ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∀ (s' : ℝ) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (U' : ChainChart F), 0 < s' → s' ≤ σ₀ →
    IsCold S F.top s' V → (∀ y i, ‖v y i‖ ≤ s') → IsCriticalChainOverTop a θ del Ca CL s' S V (rotatedField v V) U' →
    ∀ X, IsMinimalChain a S (rotatedField v V) X → ∀ Y, cellShare a S Y X =
      localCellShare a S (referenceFieldChain S V) V Y U' v
end Tops
section Bounds
open ChartCoordinates PatchLocality
theorem mixedDerivConstant_nonneg {Cs Dk : ℕ → ℝ} {M : ℝ} (hC : ∀ m, 0 ≤ Cs m) (hD : ∀ m, 0 ≤ Dk m)
    (hM : 0 ≤ M) (m : ℕ) : 0 ≤ mixedDerivConstant Cs Dk M m :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hC _) (Finset.prod_nonneg fun i _ => add_nonneg (hD _) hM)
theorem bondSpread_single {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (l : Fin k) (b : F.Site F.top × Fin 4) :
    bondSpread c X (Pi.single l 1) b.1 b.2 = if c l = b then X l else 0 := by
  simp only [bondSpread]; rw [Fintype.sum_eq_single l]
  · simp
  · intro l' hl'; simp [Pi.single_eq_of_ne hl']
structure PairData (a θ del Ca CL σ₀ s : ℝ) (Dk Cs : ℕ → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (U : ChainChart F) : Prop where
  s_pos : 0 < s
  s_lt : s < σ₀
  decay_nonneg : 0 ≤ del
  cold : IsCold S F.top s V
  chainBound_nonneg : ∀ m, 0 ≤ Dk m
  evaluationBound_nonneg : ∀ m, 0 ≤ Cs m
  reads : ReadsRotatedTops a θ del Ca CL σ₀ S V
  exists_minimal : ∀ V' : F.GaugeField F.top, ∃ X, IsMinimalChain a S V' X
  base : IsCriticalChainOverTop a θ del Ca CL s S V V U
  atCell : ∀ Y, BlockAverages.LocalShareEstimates a s S V U Y Cs
  twists : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X →
    ∃ T : (Fin k → ℝ) → ChainChart F, TwistedTops.IsTwistedCriticalChain a θ del Ca CL s Dk S V c X U T
variable {a θ del Ca CL σ₀ s : ℝ} {Dk Cs : ℕ → ℝ} {V : F.GaugeField F.top} {U : ChainChart F} {k : ℕ}
  {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
/-- Any local function evaluated on the critical family inherits the decay of
its chart derivatives. This covers both scalar shares and bond coordinates. -/
theorem PairData.localJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : PairData a θ del Ca CL σ₀ s Dk Cs S V U) (hMix : localMixedDerivStatement)
    (G : F.GaugeField F.top → E) {Y : F.Cell} {B : Finset (F.Site F.top × Fin 4)} {Cq : ℕ → ℝ}
    {Φ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E}
    (hCq : ∀ m, 0 ≤ Cq m) (hloc : IsLocalRepresentation S (referenceFieldChain S V) Y B Cq U Φ)
    (hB : ∀ b ∈ B, cellSupDist Y b.1 ≤ 1)
    (hread : ∀ (s' : ℝ) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (U' : ChainChart F), 0 < s' → s' ≤ σ₀ → IsCold S F.top s' V → (∀ y i, ‖v y i‖ ≤ s') →
      IsCriticalChainOverTop a θ del Ca CL s' S V (rotatedField v V) U' → G (rotatedField v V) = Φ U' v) :
    IsBondAnalyticAt G V ∧ ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
        1 ≤ k → AreUnitVectors X → ‖mixedBondDerivative G V c X‖ ≤
          mixedDerivConstant Cq Dk (Real.exp (del * ((1 : ℕ) : ℝ))) k * Real.exp (-del * bondListDistance Y c) := by
  have jet (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (hk : 1 ≤ k) (hX : AreUnitVectors X) :
      AnalyticAt ℝ (fun ζ => G (rotatedField (bondSpread c X ζ) V)) 0 ∧ ‖mixedBondDerivative G V c X‖ ≤
        mixedDerivConstant Cq Dk (Real.exp (del * ((1 : ℕ) : ℝ))) k * Real.exp (-del * bondListDistance Y c) := by
    obtain ⟨T, hT⟩ := P.twists k c X hk hX
    have he : (fun ζ => G (rotatedField (bondSpread c X ζ) V)) =ᶠ[𝓝 0] fun ζ => Φ (T ζ) (bondSpread c X ζ) := by
      filter_upwards [hT.isCritical σ₀ P.s_lt] with ζ hz
      obtain ⟨s', hp, hhi, hc, hn, hcr⟩ := hz; exact hread s' _ _ hp hhi hc hn hcr
    obtain ⟨an, bd⟩ := hMix F E S (referenceFieldChain S V) Y B Cq Dk U Φ del 1 k c X T P.decay_nonneg
      hCq P.chainBound_nonneg hloc hX hB hT.eq_zero hT.analytic_fine hT.analytic_coarse
      (fun m e hm => hT.mixedDeriv_decay m e Y hm)
    refine ⟨an.congr he.symm, ?_⟩; unfold mixedBondDerivative
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he k).self_of_nhds]; exact bd k (Function.Embedding.refl _) hk
  exact ⟨isBondAnalyticAt_of_unit fun k c X hk hX => (jet k c X hk hX).1, fun k c X hk hX => (jet k c X hk hX).2⟩

theorem minimalCellShare_family (P : PairData a θ del Ca CL σ₀ s Dk Cs S V U)
    (hMix : localMixedDerivStatement) (Y : F.Cell) {Cq : ℕ → ℝ} (hCq : ∀ m, 0 ≤ Cq m)
    (hloc : IsLocalRepresentation S (referenceFieldChain S V) Y (topBondsMeetingCell S Y) Cq U
      (localCellShare a S (referenceFieldChain S V) V Y)) :
    IsBondAnalyticAt (minimalCellShare a S Y) V ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
        1 ≤ k → AreUnitVectors X → ‖mixedBondDerivative (minimalCellShare a S Y) V c X‖ ≤
          mixedDerivConstant Cq Dk (Real.exp (del * ((1 : ℕ) : ℝ))) k * Real.exp (-del * bondListDistance Y c) := by
  refine P.localJet hMix (minimalCellShare a S Y) hCq hloc (fun _ hb => cellSupDist_le_one_of_mem_topBonds hb) ?_
  intro s' v U' hp hhi hc hn hcr; have hex := P.exists_minimal (rotatedField v V)
  unfold minimalCellShare
  rw [dif_pos hex]; exact P.reads s' v U' hp hhi hc hn hcr _ hex.choose_spec Y
private theorem sum_exp_bondListDistance_le {δ : ℝ} (hdel : 0 < del) (hδ : δ ≤ del / 4) (hk : 1 ≤ k) :
    ∑ Y ∈ S, Real.exp (-del * bondListDistance Y c) ≤
      CellDistanceSums.expCellCount (del / 4) * Real.exp (-δ * bondListDiameter c) := by
  let i : Fin k := ⟨0, by omega⟩
  have hd (Y : F.Cell) (l : Fin k) : cellSupDist Y (c l).1 ≤ bondListDistance Y c :=
    Finset.le_sup (f := fun l => cellSupDist Y (c l).1) (Finset.mem_univ l)
  have hdiam (Y : F.Cell) : bondListDiameter c ≤ 2 * bondListDistance Y c := by
    refine Finset.sup_le fun l _ => Finset.sup_le fun m _ => ?_
    have h := PatchLocality.cellSupDist_triangle (c l).1 Y (c m).1
    rw [PatchLocality.cellSupDist_comm (c l).1 Y] at h
    simpa only [two_mul] using h.trans (Nat.add_le_add (hd Y l) (hd Y m))
  calc
    _ ≤ ∑ Y ∈ S, Real.exp (-(2 * (del / 4)) * cellSupDist Y (c i).1) * Real.exp (-δ * bondListDiameter c) := by
      refine Finset.sum_le_sum fun Y _ => ?_; rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have hD : (bondListDiameter c : ℝ) ≤ 2 * bondListDistance Y c := by exact_mod_cast hdiam Y
      have hdY : (cellSupDist Y (c i).1 : ℝ) ≤ bondListDistance Y c := by exact_mod_cast hd Y i
      nlinarith [mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ (bondListDiameter c : ℝ)),
        mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ del / 4),
        mul_le_mul_of_nonneg_left hdY (by positivity : 0 ≤ del / 2)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (CellDistanceSums.sum_exp_cellSupDist_le (by positivity : 0 < del / 4) S (c i).1)
        (Real.exp_pos _).le
private theorem minimalAction_family {δ : ℝ} (P : PairData a θ del Ca CL σ₀ s Dk Cs S V U)
    (hMix : localMixedDerivStatement) (ha : 0 < a)
    (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hdel : 0 < del) (hδ : δ ≤ del / 4)
    (hk : 1 ≤ k) (hX : AreUnitVectors X) :
    AnalyticAt ℝ (fun ζ => minimalAction a S F.top (rotatedField (bondSpread c X ζ) V)) 0 ∧
      |mixedBondDerivative (minimalAction a S F.top) V c X| ≤ (CellDistanceSums.expCellCount (del / 4) *
          mixedDerivConstant Cs Dk (Real.exp (del * ((1 : ℕ) : ℝ))) k) * Real.exp (-δ * bondListDiameter c) := by
  have hsum := MinimalCellShareSum.minimalAction_eq_sum (S := S) minimalChainExistence ha.le
    (MinimalCellShareSum.period_zero_ne_one hamb hodd) hodd
  have localShare (Y : F.Cell) := minimalCellShare_family P hMix Y P.evaluationBound_nonneg ((P.atCell Y).1)
  refine ⟨?_, ?_⟩
  · simp only [hsum]; exact Finset.analyticAt_fun_sum S fun Y _ => (localShare Y).1 k c X
  rw [ColdStepAtMirrorFrames.AdmissibleParameters.mixedBondDerivative_minimalAction
    (fun W => (hsum W).symm) (fun Y => (localShare Y).1)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let C := mixedDerivConstant Cs Dk (Real.exp (del * ((1 : ℕ) : ℝ))) k
  have hC : 0 ≤ C := mixedDerivConstant_nonneg P.evaluationBound_nonneg P.chainBound_nonneg (Real.exp_pos _).le k
  calc
    _ ≤ ∑ Y ∈ S, C * Real.exp (-del * bondListDistance Y c) := by
      refine Finset.sum_le_sum fun Y _ => ?_; simpa only [Real.norm_eq_abs] using (localShare Y).2 k c X hk hX
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (CellDistanceSums.expCellCount (del / 4)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_exp_bondListDistance_le (S := S) (c := c) hdel hδ hk) hC
theorem cellShare_base (P : PairData a θ del Ca CL σ₀ s Dk Cs S V U) (Y : F.Cell) : (∀ X,
    IsMinimalChain a S V X → cellShare a S Y X = localCellShare a S (referenceFieldChain S V) V Y U fun _ _ => 0) ∧
    minimalCellShare a S Y V = localCellShare a S (referenceFieldChain S V) V Y U fun _ _ => 0 := by
  have hz : ∀ (y : F.Site F.top) (i : Fin 4),
      ‖(fun _ _ => (0 : imaginaryQuaternions) : F.Site F.top → Fin 4 → imaginaryQuaternions) y i‖ ≤ s :=
    fun _ _ => by simpa using P.s_pos.le
  have hb : IsCriticalChainOverTop a θ del Ca CL s S V (rotatedField (fun _ _ => 0) V) U := by
    simpa only [rotatedField_zero] using P.base
  have h := P.reads s _ U P.s_pos P.s_lt.le P.cold hz hb; rw [rotatedField_zero] at h
  refine ⟨fun X hX => h X hX Y, ?_⟩; have hex := P.exists_minimal V
  unfold minimalCellShare; rw [dif_pos hex]; exact h _ hex.choose_spec Y
structure ConstantsDominate (del Cn : ℝ) (Dk Cs N : ℕ → ℝ) : Prop where
  action_le : ∀ m,
    CellDistanceSums.expCellCount (del / 4) * mixedDerivConstant Cs Dk (Real.exp (del * ((1 : ℕ) : ℝ))) m ≤ N m
  share_le : ∀ m, mixedDerivConstant Cs Dk (Real.exp (del * ((1 : ℕ) : ℝ))) m ≤ N m
  value_le : Cs 0 * (1 + Cn) ^ 2 ≤ N 0
  first_le : (1 + Cn) * mixedDerivConstant Cs Dk (Real.exp (del * ((1 : ℕ) : ℝ))) 1 ≤ N 1
  pos : ∀ k, 0 < N k
theorem mixedDerivConstant_scale_first {Cs Dk : ℕ → ℝ} {M w : ℝ} :
    mixedDerivConstant (fun n => if n = 1 then w * Cs 1 else Cs n) Dk M 1 = w * mixedDerivConstant Cs Dk M 1 := by
  unfold mixedDerivConstant; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cP _ => ?_
  have hl : cP.length = 1 := le_antisymm cP.length_le (cP.length_pos one_pos)
  have e : Cs cP.length = Cs 1 := by rw [hl]
  show (if cP.length = 1 then w * Cs 1 else Cs cP.length) * _ = _
  rw [if_pos hl, e, mul_assoc]
theorem exp_neg_mul_le_of_le {δ del : ℝ} (hδ : δ ≤ del) (n : ℕ) : Real.exp (-del * n) ≤ Real.exp (-δ * n) :=
  Real.exp_le_exp.2 (by nlinarith [(show (0 : ℝ) ≤ n by positivity)])
theorem hasRegularCellShares_of_pair {N : ℕ → ℝ} {Cn δ : ℝ} (P : PairData a θ del Ca CL σ₀ s Dk Cs S V U)
    (hMix : localMixedDerivStatement) (hGauge : gaugeInvarianceOfShareStatement)
    (hIso : symmetryInvarianceOfShareStatement) (ha : 0 < a) (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hdel : 0 < del) (hδ : δ ≤ del / 4) (hCn : 0 < Cn) (hN : ConstantsDominate del Cn Dk Cs N) (hnear : ∀ z ∈ S,
    localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ Cn * s) : HasRegularCellShares a δ s N S V := by
  have hs := P.s_pos
  have hδdel : δ ≤ del := by linarith
  have hone (X) (hX : IsMinimalChain a S V X) (Y) : cellShare a S Y X = minimalCellShare a S Y V := by
    rw [(cellShare_base P Y).1 X hX, (cellShare_base P Y).2]
  let w := (1 + Cn) * s
  have hw : 0 ≤ w := by unfold w; positivity
  have atScale (Y) := (P.atCell Y).2 w hw (fun hY => by unfold w; linarith [hnear Y hY])
  refine ⟨?_, ?_, hone, fun Y γ => hGauge F a S V γ ha.le hodd hone Y, ?_, ?_, ?_, ?_, ?_⟩
  · refine isBondAnalyticAt_of_unit fun k c X hk hX => ?_
    exact (minimalAction_family (c := c) P hMix ha hamb hodd hdel hδ hk hX).1
  · exact fun Y => (minimalCellShare_family P hMix Y P.evaluationBound_nonneg ((P.atCell Y).1)).1
  · exact @fun g S' V' hg hS hC Y => hIso F a S S' V V' g ha.le hodd hg hS hC hone Y
  · intro k c X hk hX
    exact (minimalAction_family (c := c) P hMix ha hamb hodd hdel hδ (by omega) hX).2.trans
      (mul_le_mul_of_nonneg_right (hN.action_le k) (Real.exp_pos _).le)
  · intro Y k c X hk hX
    have h1 := (minimalCellShare_family P hMix Y P.evaluationBound_nonneg ((P.atCell Y).1)).2 k c X hk hX
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul (hN.share_le k) (exp_neg_mul_le_of_le hδdel _) (Real.exp_pos _).le (hN.pos _).le)
  · intro Y; constructor
    · have hex := P.exists_minimal V; unfold minimalCellShare
      rw [dif_pos hex]; exact cellShare_nonneg ha.le Y _
    · rw [(cellShare_base P Y).2]
      refine (le_abs_self _).trans ((atScale Y).1.trans ?_); unfold w
      rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hN.value_le (sq_nonneg s)
  · intro Y c X hX
    have hCq (n) : 0 ≤ if n = 1 then w * Cs 1 else Cs n := by
      split_ifs
      · exact mul_nonneg hw (P.evaluationBound_nonneg 1)
      · exact P.evaluationBound_nonneg n
    have h1 := (minimalCellShare_family P hMix Y hCq (atScale Y).2).2 1 c X le_rfl hX
    rw [mixedDerivConstant_scale_first, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul ?_ (exp_neg_mul_le_of_le hδdel _) (Real.exp_pos _).le (mul_nonneg (hN.pos 1).le hs.le))
    unfold w; rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hN.first_le hs.le
end Bounds
theorem ConstantsDominate.mono {del Cn : ℝ} {Dk Cs N N' : ℕ → ℝ} (h : ConstantsDominate del Cn Dk Cs N)
    (hle : ∀ k, N k ≤ N' k) : ConstantsDominate del Cn Dk Cs N' :=
  ⟨fun m => (h.action_le m).trans (hle _), fun m => (h.share_le m).trans (hle _), h.value_le.trans (hle _),
    h.first_le.trans (hle _), fun k => (h.pos k).trans_le (hle k)⟩
theorem mixedBondDerivative_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.top → E)
    (V : F.GaugeField F.top) (c : Fin 0 → F.Site F.top × Fin 4) (X : Fin 0 → imaginaryQuaternions) :
    mixedBondDerivative G V c X = G V := by
  rw [mixedBondDerivative, iteratedFDeriv_zero_apply, bondSpread_zero, rotatedField_zero]
end AnalyticCellShares
namespace AgreeingPairs
open GaugeMap LatticeFractionalIntegration
variable {F : BlockFrame} {Y : F.Cell} {r : ℕ}
theorem cellDisplacement_eq_of_withinRadius (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i)
    {d d' : Lattice4} (h : ∀ i, |d' i - d i| ≤ (r : ℤ) + 1) :
    cellDisplacement (Y + siteOfCoords F.top d) (Y + siteOfCoords F.top d') = d' - d := funext fun i => by
  have e1 : ((Y + siteOfCoords F.top d') - (Y + siteOfCoords F.top d) : F.Cell) i =
      ((d' i - d i : ℤ) : ZMod (F.period F.top i)) := by simp [siteOfCoords]
  simp only [cellDisplacement, e1, Pi.sub_apply]; exact BlockAverages.valMinAbs_of_small_top_offset hs i (h i)
end AgreeingPairs

theorem minimalChartSizes (hC : criticalChainsStatement)
    (hV : minimizerEqCriticalChainChartStatement) : minimalChartSizesStatement := by
  intro a ha; obtain ⟨θ, del, Ca, hθ, hθ8, hd, hd8, hCa, L₁, h1⟩ := hC a ha
  obtain ⟨L₂, h2⟩ := hV a θ del Ca ha hθ hθ8 hd hd8 hCa
  refine ⟨2 * Ca, by positivity, max L₁ L₂, fun L hL hge => ?_⟩
  obtain ⟨sL, CL, _, hs, hCL, _, h, _⟩ := h1 L hL (le_of_max_le_left hge)
  obtain ⟨σ, _, hσ, _, h3⟩ := h2 L hL (le_of_max_le_right hge) CL 1 hCL one_pos le_rfl
  refine ⟨min sL σ, lt_min hs hσ, ?_⟩; intro F m S hFL hamb hm hreg r V hr0 hrle hcold
  obtain ⟨hrs, hrσ⟩ := le_min_iff.mp hrle; obtain ⟨U, hU, hB, _⟩ := h F m S hFL hamb hm hreg r V hr0 hrs hcold
  subst hFL
  have hIs : IsCriticalChainOverTop a θ del Ca CL r S V
      (rotatedField (fun _ _ => (0 : imaginaryQuaternions)) V) U := by
    simpa only [AnalyticCellShares.rotatedField_zero] using hU.overTop hB
  have hval := (h3 F m S rfl hamb hm hreg r V (fun _ _ => (0 : imaginaryQuaternions)) hr0 hrσ hcold
    (fun _ _ => by simpa using hr0.le) U hIs).1
  rw [AnalyticCellShares.rotatedField_zero] at hval
  exact ⟨U, hval.symm, fun z hz => WeightedChartBound.local_le hU.weighted hd.le hd8 hz⟩

open GaugeMap LatticeFractionalIntegration
namespace AgreeingPairs
open LocalPartition
section Box
variable {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
open LatticePaths
/-- A coordinate path stays inside any offset box containing both ends. -/
theorem axisPath_withinRadius {p h : Lattice4} (hp : WithinRadius r p) (hq : WithinRadius r (p + h)) :
    AllAlong (WithinRadius r) p (axisPath h 1) := by
  have steps := allAlong_add (w := p) (axisPath_spec h 1).1; rw [zero_add] at steps
  refine allAlong_mono (fun v hv i => ?_) steps
  have a := abs_le.mp (hp i); have b := abs_le.mp (hq i)
  have c := hv i; simp only [Pi.add_apply, Pi.sub_apply] at b c
  have lo : -(r : ℤ) - p i ≤ v i - p i := (le_min (by omega) (by omega)).trans c.1
  have hi : v i - p i ≤ (r : ℤ) - p i := c.2.trans (max_le (by omega) (by omega))
  rw [abs_le]; omega
theorem cellParallelTransport_eq_of_agree (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i)
    (hs' : ∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i)
    (hS : ∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S'))
    (hV : ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2)
    {d d' : Lattice4} (hd : ∀ i, |d i| + 90 ≤ (r : ℤ)) (hdd : ∀ i, |d' i - d i| ≤ 3) :
    cellParallelTransport S V (Y + siteOfCoords F.top d) (Y + siteOfCoords F.top d') =
      cellParallelTransport S' V' (Y' + siteOfCoords F'.top d) (Y' + siteOfCoords F'.top d') := by
  have hr1 (i) : |d' i - d i| ≤ (r : ℤ) + 1 := by linarith [hdd i, hd i, abs_nonneg (d i)]
  unfold cellParallelTransport
  rw [PatchLocality.closedOrthant_eq_of_agree hS (fun i => by linarith [hd i]),
    cellDisplacement_eq_of_withinRadius hs hr1, cellDisplacement_eq_of_withinRadius hs' hr1]
  set e := closedOrthant S' (Y' + siteOfCoords F'.top d)
  apply ChartCoordinates.pathHolonomy_congr_of_offset_edges V V' Y Y' (P := WithinRadius r)
    (fun v i hv hw => hV (v, i) ⟨hv, hw⟩)
  have he : ∀ i, e i = 1 ∨ e i = -1 := closedOrthant_signs _ _
  have path := allAlong_add (w := d) (orthantPath_spec (o := d' - d) he (L := 3) hdd).1; rw [zero_add] at path
  refine allAlong_mono (fun u hu i => ?_) path
  have h := hu.1 i; simp only [Pi.sub_apply] at h
  have h1 := abs_le.mp (le_sub_iff_add_le.mpr (hd i)); have h2 := abs_le.mp (hdd i)
  rw [abs_le]; omega
end Box
variable {F F' : BlockFrame} {S : Finset F.Cell} {S' : Finset F'.Cell} {V : F.GaugeField F.top}
  {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
theorem cellSideLength_eq (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) :
    cellSideLength F' = cellSideLength F := by simp only [cellSideLength, BlockFrame.top, hL, ht]
structure AgreeOnBox (S : Finset F.Cell) (S' : Finset F'.Cell) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop
    extends CellTransport.FramePairing S S' Y Y' r where
  links_eq : ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2
theorem AgreeOnBox.odd' (P : AgreeOnBox S S' V V' Y Y' r) : Odd F'.blockSide := P.blockSide_eq ▸ P.blockSide_odd
open Offsets
theorem siteAtOffset_sub_cellCentre {G : BlockFrame} (Y : G.Cell) (p g : Fin 4 → ℤ) (i : Fin 4) :
    (siteAtOffset 0 Y p - cellCentre 0 (Y + siteOfCoords G.top g) : G.Site 0) i =
      ((p i - (G.blockSide : ℤ) ^ G.top * g i : ℤ) : ZMod (G.period 0 i)) := by
  rw [siteAtOffset, cellCentre_add 0 (Nat.zero_le _)]; simp [siteOfCoords]
theorem valMinAbs_siteAtOffset_eq (P : AgreeOnBox S S' V V' Y Y' r) {p g : Lattice4} (i : Fin 4)
    (hb : |p i - (F.blockSide : ℤ) ^ F.top * g i| ≤ (r : ℤ) * (F.blockSide : ℤ) ^ F.top) :
    ((siteAtOffset 0 Y p - cellCentre 0 (Y + siteOfCoords F.top g) : F.Site 0) i).valMinAbs =
      ((siteAtOffset 0 Y' p - cellCentre 0 (Y' + siteOfCoords F'.top g) : F'.Site 0) i).valMinAbs := by
  have e : (F'.blockSide : ℤ) ^ F'.top = (F.blockSide : ℤ) ^ F.top := cellSideLength_eq P.blockSide_eq P.depth_eq
  rw [siteAtOffset_sub_cellCentre Y p g i, siteAtOffset_sub_cellCentre Y' p g i,
    valMinAbs_of_bounded_offset P.blockSide_odd.pos P.extent_cond 0 i (a := p i - (F.blockSide : ℤ) ^ F.top * g i)
      (by simpa using hb), e,
    valMinAbs_of_bounded_offset P.odd'.pos P.extent_cond' 0 i (by rw [Nat.sub_zero, e]; exact hb)]
theorem exists_cell_offset_decomposition (hodd : Odd F.blockSide) (b : Lattice4) :
    ∃ d o : Lattice4, o ∈ centredCube (F.blockSide ^ (F.top - 0)) ∧ (∀ i, b i = cellSideLength F * d i + o i) := by
  simpa [cellSideLength] using _root_.YangMills.Construction.BlockAverages.centredCube_exists_remainder (hodd.pow (n := F.top - 0)) b
theorem cellCentre_add_eq (d o b : Lattice4) (h : ∀ i, b i = cellSideLength F * d i + o i) :
    cellCentre 0 (Y + siteOfCoords F.top d) + siteOfCoords 0 o = cellCentre 0 Y + siteOfCoords 0 b := by
  rw [cellCentre_add 0 (Nat.zero_le _), add_assoc, ← siteOfCoords_add]; congr 2
  funext i; simp [h i, cellSideLength]
theorem abs_cell_add_le (hodd : Odd F.blockSide) {b d o : Lattice4}
    (hb : IsInnerOffset F.blockSide F.top r 0 b) (ho : o ∈ centredCube (F.blockSide ^ (F.top - 0)))
    (h : ∀ i, b i = cellSideLength F * d i + o i) : ∀ i, |d i| + 100 ≤ (r : ℤ) := fun i => by
  have hd := PatchPoints.abs_cell_quotient_le (q := d) (b := b) (M := (r : ℤ) - 100) ho
    (by simpa [cellSideLength] using h) (fun j => by simpa using hb j) i
  omega
private theorem cutoff_zero_of_innerOffset (hodd : Odd F.blockSide)
    {b : Lattice4} (hb : IsInnerOffset F.blockSide F.top r 0 b) {y : F.Cell}
    (hy : ¬ cellSupDist y Y ≤ r) : cellCutoff (cellCentre 0 Y + siteOfCoords 0 b) y = 0 := by
  obtain ⟨d, o, ho, he⟩ := exists_cell_offset_decomposition (F := F) hodd b
  have hd := abs_cell_add_le hodd hb ho he; have h0 := hd 0
  have hr : 1 ≤ r := by have := abs_nonneg (d 0); omega
  have hnear := BlockWeights.cellSupDist_add_siteOfCoords_le Y d (D := r - 1) fun i => by
    have := hd i; omega
  rw [← cellCentre_add_eq d o b he]
  by_contra h; have h1 := PatchPoints.cellSupDist_le_one_of_cellCutoff hodd h
  rw [enclosingCell_cellCentre_add hodd _ o ho, PatchLocality.cellSupDist_comm] at h1
  exact hy ((PatchLocality.cellSupDist_triangle y _ Y).trans ((Nat.add_le_add h1 hnear).trans (by omega)))
/-- The frame iteration reads only cells within one step of the enclosing cell.
We can compare its sums directly in offsets, including all zero summands. -/
theorem partition_at_innerOffset (P : AgreeOnBox S S' V V' Y Y' r) {b : Lattice4}
    (hb : IsInnerOffset F.blockSide F.top r 0 b) : ∃ d : Lattice4, (∀ i, |d i| + 100 ≤ (r : ℤ)) ∧
      enclosingCell (siteAtOffset 0 Y b) = Y + siteOfCoords F.top d ∧
      enclosingCell (siteAtOffset 0 Y' b) = Y' + siteOfCoords F'.top d ∧ ∀ v : Lattice4, WithinRadius r v →
        cellPartition S (siteAtOffset 0 Y b) (Y + siteOfCoords F.top v) =
          cellPartition S' (siteAtOffset 0 Y' b) (Y' + siteOfCoords F'.top v) ∧
        (cellPartition S (siteAtOffset 0 Y b) (Y + siteOfCoords F.top v) ≠ 0 → WithinRadius 1 (v - d)) := by
  obtain ⟨d, o, ho, hbo⟩ := exists_cell_offset_decomposition (F := F) P.blockSide_odd b
  have hd := abs_cell_add_le P.blockSide_odd hb ho hbo
  have ho' : o ∈ centredCube (F'.blockSide ^ (F'.top - 0)) := by
    simpa only [BlockFrame.top, P.blockSide_eq, P.depth_eq] using ho
  have hbo' : ∀ i, b i = cellSideLength F' * d i + o i := by rwa [cellSideLength_eq P.blockSide_eq P.depth_eq]
  have center {G : BlockFrame} (odd : Odd G.blockSide) (Z : G.Cell) (ho : o ∈ centredCube (G.blockSide ^ (G.top - 0)))
      (he : ∀ i, b i = cellSideLength G * d i + o i) :
      enclosingCell (siteAtOffset 0 Z b) = Z + siteOfCoords G.top d := by
    unfold siteAtOffset; rw [← cellCentre_add_eq d o b he, enclosingCell_cellCentre_add odd _ o ho]
  have h1 := center P.blockSide_odd Y ho hbo
  have h2 := center P.odd' Y' ho' hbo'
  have support {G : BlockFrame} (odd : Odd G.blockSide) (Z : G.Cell) (large : ∀ i, G.extent i = 0 ∨ 2 * r +
    2 < G.extent i) (hc : enclosingCell (siteAtOffset 0 Z b) = Z + siteOfCoords G.top d) {v} (hv : WithinRadius r v)
    (hne : cellCutoff (siteAtOffset 0 Z b) (Z + siteOfCoords G.top v) ≠ 0) : WithinRadius 1 (v - d) := by
    have H := PatchPoints.cellSupDist_le_one_of_cellCutoff odd hne; rw [hc] at H
    exact PatchLocality.abs_offset_sub_le_of_near large (fun i => by have := hd i; omega) hv H
  have cut (v) (hv : WithinRadius r v) : cellCutoff (siteAtOffset 0 Y b) (Y + siteOfCoords F.top v) =
        cellCutoff (siteAtOffset 0 Y' b) (Y' + siteOfCoords F'.top v) := by
    by_cases hn : WithinRadius 1 (v - d)
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hN : 0 < cellSideLength F := cellSideLength_pos P.blockSide_odd.pos
      have hsmall : |b i - cellSideLength F * v i| ≤ (r : ℤ) * cellSideLength F := by
        have hvd : |v i - d i| ≤ 1 := hn i
        have hr : (2 : ℤ) ≤ r := by have := hd i; have := abs_nonneg (d i); omega
        have ho1 : |o i| ≤ cellSideLength F := by
          have := centredCube_mem_abs.1 ho i; rw [Nat.sub_zero, Nat.cast_pow] at this
          unfold cellSideLength at hN ⊢; omega
        rw [hbo, show cellSideLength F * d i + o i - cellSideLength F * v i =
          o i - cellSideLength F * (v i - d i) by ring]
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hN]
        linarith [mul_le_mul_of_nonneg_left hvd hN.le, mul_le_mul_of_nonneg_right hr hN.le]
      rw [valMinAbs_siteAtOffset_eq P (p := b) (g := v) i hsmall]
      simp only [BlockFrame.top, P.blockSide_eq, P.depth_eq]
    · rw [not_ne_iff.mp (mt (support P.blockSide_odd Y P.extent_cond h1 hv) hn),
        not_ne_iff.mp (mt (support P.odd' Y' P.extent_cond' h2 hv) hn)]
  have hb' : IsInnerOffset F'.blockSide F'.top r 0 b := by
    simpa only [BlockFrame.top, P.blockSide_eq, P.depth_eq] using hb
  have total : ∑ y ∈ S, cellCutoff (siteAtOffset 0 Y b) y ^ 2 = ∑ y ∈ S', cellCutoff (siteAtOffset 0 Y' b) y ^ 2 := by
    refine AnalyticChart.sum_eq_by_offsets (d := r) le_rfl P.extent_cond P.extent_cond' P.mem_iff _ _
      (fun y _ hy => by unfold siteAtOffset; rw [cutoff_zero_of_innerOffset P.blockSide_odd hb hy]; simp)
      (fun y _ hy => by unfold siteAtOffset; rw [cutoff_zero_of_innerOffset P.odd' hb' hy]; simp)
      (fun v hv _ => by rw [cut v hv])
  refine ⟨d, hd, h1, h2, fun v hv => ⟨?_, fun h => support P.blockSide_odd Y P.extent_cond h1 hv ?_⟩⟩
  · rw [cellPartition, cellPartition, cut v hv, total]
  · exact fun h0 => h (cellPartition_eq_zero_of_cellCutoff_eq_zero h0)

theorem leadingFrame_eq_of_innerOffset (P : AgreeOnBox S S' V V' Y Y' r)
    {b h : Lattice4} (hb : IsInnerOffset F.blockSide F.top r 0 b) (hh : WithinRadius r h) :
    leadingFrame S V (cellCentre 0 Y + siteOfCoords 0 b) (Y + siteOfCoords F.top h) =
      leadingFrame S' V' (cellCentre 0 Y' + siteOfCoords 0 b) (Y' + siteOfCoords F'.top h) := by
  obtain ⟨d, hd, hc, hc', weights⟩ := partition_at_innerOffset P hb
  let x := siteAtOffset 0 Y b; let x' := siteAtOffset 0 Y' b
  have near (v : Lattice4) (hv : WithinRadius 1 (v - d)) (i) : |v i| + 90 ≤ (r : ℤ) := by
    have step := abs_le.mp (hv i); simp only [Pi.sub_apply, Nat.cast_one] at step
    have := abs_le.mp (le_sub_iff_add_le.mpr (hd i))
    rw [le_sub_iff_add_le.symm, abs_le]; omega
  have center : WithinRadius 1 (d - d) := by intro i; simp
  have transport (v w : Lattice4) (hv : WithinRadius 1 (v - d)) (hw : WithinRadius 1 (w - d)) :=
    cellParallelTransport_eq_of_agree P.extent_cond P.extent_cond' P.mem_iff P.links_eq
      (d := v) (d' := w) (near v hv) (fun i => by
        have hv' := abs_le.mp (hv i)
        have hw' := abs_le.mp (hw i); simp only [Pi.sub_apply, Nat.cast_one] at hv' hw'
        rw [abs_le]
        omega)
  have hb' : IsInnerOffset F'.blockSide F'.top r 0 b := by
    simpa only [BlockFrame.top, P.blockSide_eq, P.depth_eq] using hb
  have iter (n) : ∀ v : Lattice4, WithinRadius 1 (v - d) → frameIterate S V x n (Y + siteOfCoords F.top v) =
        frameIterate S' V' x' n (Y' + siteOfCoords F'.top v) := by
    induction n with
    | zero => intro v hv; simp only [frameIterate, x, x', hc, hc', transport v d hv center]
    | succ n ih =>
      have avg (v) (hv : WithinRadius 1 (v - d)) : frameAverage S V x (frameIterate S V x n) (Y +
        siteOfCoords F.top v) = frameAverage S' V' x' (frameIterate S' V' x' n) (Y' + siteOfCoords F'.top v) := by
        refine AnalyticChart.sum_eq_by_offsets (d := r) le_rfl P.extent_cond P.extent_cond' P.mem_iff
          _ _ (fun y _ hy => ?_) (fun y _ hy => ?_) (fun w hw _ => ?_)
        · have h0 : cellCutoff x y = 0 := cutoff_zero_of_innerOffset P.blockSide_odd hb hy
          simp [cellPartition_eq_zero_of_cellCutoff_eq_zero (S := S) h0]
        · have h0 : cellCutoff x' y = 0 := cutoff_zero_of_innerOffset P.odd' hb' hy
          simp [cellPartition_eq_zero_of_cellCutoff_eq_zero (S := S') h0]
        · rw [← (weights w hw).1]; by_cases hz : cellPartition S x (Y + siteOfCoords F.top w) = 0
          · rw [hz]; simp
          have hn := (weights w hw).2 hz; rw [transport v w hv hn, ih w hn]
      intro v hv; have c : enclosingCell x = _ := hc; have c' : enclosingCell x' = _ := hc'
      simp only [frameIterate, c, c', avg d center, avg v hv, ih v hv]
  change leadingFrame S V x (Y + siteOfCoords F.top h) = leadingFrame S' V' x' (Y' + siteOfCoords F'.top h)
  rw [leadingFrame, leadingFrame, ← (weights h hh).1]
  by_cases hz : cellPartition S x (Y + siteOfCoords F.top h) = 0
  · rw [hz]; simp
  exact congrArg (fun f : ℕ → ℍ[ℝ] => (Real.sqrt (cellPartition S x (Y + siteOfCoords F.top h)) : ℍ[ℝ]) *
    Filter.limUnder Filter.atTop f) (funext fun n => iter n h ((weights h hh).2 hz))
theorem quaternionPairing_eq (P : AgreeOnBox S S' V V' Y Y' r) {b1 b2 : Lattice4}
    (hb1 : IsInnerOffset F.blockSide F.top r 0 b1) (hb2 : IsInnerOffset F.blockSide F.top r 0 b2) :
    quaternionPairing S (leadingFrame S V (cellCentre 0 Y + siteOfCoords 0 b1))
    (leadingFrame S V (cellCentre 0 Y + siteOfCoords 0 b2)) = quaternionPairing S' (leadingFrame S' V'
    (cellCentre 0 Y' + siteOfCoords 0 b1)) (leadingFrame S' V' (cellCentre 0 Y' + siteOfCoords 0 b2)) := by
  have hb' : IsInnerOffset F'.blockSide F'.top r 0 b1 := by
    simpa only [BlockFrame.top, P.blockSide_eq, P.depth_eq] using hb1
  refine AnalyticChart.sum_eq_by_offsets (d := r) le_rfl P.extent_cond P.extent_cond' P.mem_iff
    _ _ (fun y _ hy => ?_) (fun y _ hy => ?_) (fun o ho hz => ?_)
  · rw [LocalPartition.leadingFrame_zero (cutoff_zero_of_innerOffset P.blockSide_odd hb1 hy), star_zero, zero_mul]
  · rw [LocalPartition.leadingFrame_zero (cutoff_zero_of_innerOffset P.odd' hb' hy), star_zero, zero_mul]
  · rw [leadingFrame_eq_of_innerOffset P hb1 ho, leadingFrame_eq_of_innerOffset P hb2 ho]
theorem agreeOnBox_of_ball (hL : F'.blockSide = F.blockSide) (ht : F'.depth = F.depth) (hodd : Odd F.blockSide)
    (h : AgreeOnBall S V S' V' Y Y' r) : AgreeOnBox S S' V V' Y Y' r := ⟨⟨hodd, hL, ht, h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
theorem AgreeOnBox.reference (P : AgreeOnBox S S' V V' Y Y' r) {j : ℕ} {p : Lattice4}
    {i : Fin 4} (hj : j < F.top) (hp : IsInnerOffset F.blockSide F.top r j p)
    (hp1 : IsInnerOffset F.blockSide F.top r j (p + Pi.single i 1)) : referenceFieldChain S V j
    (cellCentre j Y + siteOfCoords j p) i = referenceFieldChain S' V' j (cellCentre j Y' + siteOfCoords j p) i := by
  have hnn : F'.top = F.top := by simp [BlockFrame.top, P.depth_eq]
  have hj2 : j < F'.top := hnn ▸ hj
  have hbase {a : Lattice4} (ha : IsInnerOffset F.blockSide F.top r j a) :
      IsInnerOffset F.blockSide F.top r 0 (fun l => (F.blockSide : ℤ) ^ j * a l) := fun l => by
    rw [pow_zero, one_mul, abs_mul, abs_of_nonneg (by positivity)]; exact ha l
  rw [ReferenceBounds.referenceFieldChain_of_lt hj, ReferenceBounds.referenceFieldChain_of_lt hj2]
  unfold referenceGaugeField
  simp only [unitStep_eq, add_assoc, ← siteOfCoords_add, baseSite_add j hj.le, baseSite_add j hj2.le,
    baseSite_cellCentre j hj.le, baseSite_cellCentre j hj2.le, P.blockSide_eq]
  exact congrArg polarUnit (quaternionPairing_eq P (hbase hp) (hbase hp1))
end AgreeingPairs
end YangMills.Construction.BlockAverages
end
