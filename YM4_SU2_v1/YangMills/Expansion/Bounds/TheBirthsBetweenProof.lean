import YangMills.Response.Frames.CurvesOfTheFrames
import YangMills.Expansion.Coupling.HaarDensityAtTheLeastFieldHasKernelsProof
import YangMills.Expansion.Bounds.KernelsOfTheGapAboveTheFrames
import YangMills.Response.Observables.LocalCalculusOfTheColdHalf
import YangMills.Response.Correlations.MultilinearityShiftsAndMomentsOfJointCumulantsProof
import YangMills.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof
noncomputable section
open scoped Classical
namespace YangMills.Construction
namespace DensityMeans
open MeasureTheory Filter Topology ColdStepAtMirrorFrames Cumulants
open SetPartition.BlockFamilies (partsFamily partsFamily_empty sum_finpartition_eq sum_partition_split)
variable {β : Type} [DecidableEq β] in
open OrderedPartitionRecursion in
private theorem eq_sum_cumulants_of_product_rule (μ : Finset β → Finset (Option (Finset β)) → ℝ)
    (R : Finset (Finset β) → ℝ) (h0 : ∀ I, μ I ∅ = 1) (hR : ∀ I P, μ I (P.image some) = R P) (r n : Finset β → ℝ)
    (hn : ∀ S, n S = ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), μ I (insert none (P.image some)))
    (hr : ∀ S, n S = ∑ T ∈ S.powerset, r T * ∑ P ∈ partsFamily (S \ T), R P) (S : Finset β) :
    r S = ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), partitionCumulant (μ I) (insert none (P.image some)) := by
  let C : Finset β → Finset β → ℝ := fun I W => ∑ A ∈ partsFamily W, partitionCumulant (μ I) (insert none (A.image some))
  let d : Finset β → ℝ := fun U => ∑ P ∈ partsFamily U, R P
  refine convolution_unique (fun _ => True) r (fun T => ∑ I ∈ T.powerset, C I (T \ I)) d ?_ ?_ (S := S) trivial
  · simp only [d, partsFamily_empty, Finset.sum_singleton]; rw [← hR ∅ ∅, Finset.image_empty, h0]
  · intro U _; simp only [Finset.filter_true]
    refine (hr U).symm.trans ((hn U).trans ?_); rw [sum_convolution U C d]
    refine Finset.sum_congr rfl fun I _ => ?_
    let term (A Q : Finset (Finset β)) := partitionCumulant (μ I) (insert none (A.image some)) * R Q
    refine Eq.trans ?_ ((sum_partition_split (U \ I) term).trans ?_)
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [moment_eq_sum_partitionCumulant_insert (μ I) (h0 I) (z := none) (X := P.image some) (by simp),
        Finset.powerset_image, Finset.sum_image (Finset.image_injective (Option.some_injective _)).injOn]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [term, ← Finset.image_sdiff P A (Option.some_injective _), hR]
    · simp only [C, d, term, Finset.sum_mul_sum]

variable {n k : ℕ} (d : Fin n → Fin k → ℝ) in
open OrderedPartitionRecursion in
private theorem mixedPartial_exp_neg {f : (Fin k → ℝ) → ℝ} {τ : Fin k → ℝ} {N : ℕ}
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f τ) (U : Finset (Fin n)) (hU : U.card ≤ N) : mixedPartial d
    (fun y => Real.exp (-f y)) U τ = Real.exp (-f τ) * ∑ P ∈ partsFamily U, ∏ J ∈ P, -mixedPartial d f J τ := by
  let C (B : Finset (Fin n)) := -mixedPartial d f B τ
  let M (I : Finset (Fin n)) := ∑ π : Finpartition I, ∏ B ∈ π.parts, C B
  have hm (I) : M I = ∑ P ∈ partsFamily I, ∏ J ∈ P, -mixedPartial d f J τ :=
    sum_finpartition_eq I (fun P => ∏ J ∈ P, C J)
  have h0 : M ∅ = 1 := by rw [hm, partsFamily_empty, Finset.sum_singleton, Finset.prod_empty]
  rw [← hm]
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · rw [mixedPartial_empty, h0, mul_one]
    let a := U.max' hn; let V := U.erase a
    have ha : a ∈ U := U.max'_mem hn
    have hV : ∀ b ∈ V, b < a := fun b hb =>
      lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.1 hb).2) (Finset.mem_erase.1 hb).1
    have hav : a ∉ V := Finset.notMem_erase _ _
    have he : insert a V = U := Finset.insert_erase ha
    have hc : V.card + 1 = U.card := (Finset.card_insert_of_notMem hav).symm.trans (congrArg Finset.card he)
    have hg : ContDiffAt ℝ ((V.card + 1 : ℕ) : WithTop ℕ∞) (-f) τ := (hf.of_le (by exact_mod_cast hc.trans_le hU)).neg
    have hr := mixedPartial_log_rule d hV hg.exp hg (by
      filter_upwards [eventually_differentiableAt hg] with x hx
      rw [fderiv_exp hx, _root_.smul_apply, smul_eq_mul, mul_comm])
    change mixedPartial d (fun y => Real.exp ((-f) y)) U τ = _
    rw [← he, hr, moment_eq_sum_partitionCumulant_insert M h0 hav, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hlt : V \ B ⊂ U :=
      ⟨fun _ h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2, fun h => hav (Finset.mem_sdiff.mp (h ha)).1⟩
    have hp : partitionCumulant M (insert a B) = C (insert a B) :=
      partitionCumulant_sum_partitionProducts C (Finset.insert_nonempty a B)
    have hneg : mixedPartial d (-f) (insert a B) τ = C (insert a B) := by
      simp only [C, mixedPartial, iteratedFDeriv_neg_apply, _root_.neg_apply]
    simp only [Pi.neg_apply]
    rw [ih _ hlt ((Finset.card_lt_card hlt).le.trans hU), hp, hneg]; ring

variable {Ω : Type} [MeasurableSpace Ω] {n k : ℕ} in
def paramDerivAlongSubset (G : (Fin k → ℝ) → Ω → ℝ) (x : Fin k → ℝ) (d : Fin n → Fin k → ℝ)
    (I : Finset (Fin n)) : Ω → ℝ := paramIteratedDeriv G (fun i => d (I.orderEmbOfFin rfl i)) x
/-- The tilted mean with numerator measure ν and denominator measure μ. -/
def mixedDensityMean {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) (Z H : Ω → ℝ) : ℝ :=
  (∫ ω, H ω * Z ω ∂ν) / ∫ ω, Z ω ∂μ

/-- Each block containing the marked observable uses the numerator measure. -/
def mixedDensityMoment {Ω α : Type} [MeasurableSpace Ω] [DecidableEq α]
    (μ ν : Measure Ω) (Z : Ω → ℝ) (F : Option α → Ω → ℝ) (S : Finset (Option α)) : ℝ :=
  mixedDensityMean μ (if none ∈ S then ν else μ) Z (blockProd F S)
end DensityMeans

namespace TiltedMeans.GibbsCalculus
open MeasureTheory Filter Topology ColdStepAtMirrorFrames Cumulants ColdStepAtMirrorFrames
open GibbsMeanDerivatives DensityMeans Cumulants.OrderedPartitionRecursion
open SetPartition.BlockFamilies (partsFamily sum_finpartition_eq)
private theorem dominated_ac {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} (hν : ν ≪ μ)
    {k n : ℕ} {B : Set (Fin k → ℝ)} {K : ℝ} {G : (Fin k → ℝ) → Ω → ℝ}
    (h : IsDominatedSmoothFamily μ n B K G) : IsDominatedSmoothFamily ν n B K G :=
  ⟨fun x hx => (h.aestronglyMeasurable x hx).mono_ac hν, hν.ae_le h.contDiffOn, hν.ae_le h.norm_iteratedFDeriv_le⟩

def rootedTiltEntries {Ω : Type} {n k : ℕ} (A H : (Fin k → ℝ) → Ω → ℝ)
    (x : Fin k → ℝ) (d : Fin n → Fin k → ℝ) (I : Finset (Fin n)) : Option (Finset (Fin n)) → Ω → ℝ
  | none => paramDerivAlongSubset H x d I
  | some J => fun ω => -paramDerivAlongSubset A x d J ω

/-- Derivatives of a quotient with a marked observable integrated against a possibly different measure. -/
theorem tiltedMeanDerivative_rooted {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≪ μ)
    {n k : ℕ} {B : Set (Fin k → ℝ)} (hB : IsOpen B) {x : Fin k → ℝ} (hx : x ∈ B)
    (d : Fin n → Fin k → ℝ) {KA KH : ℝ} {A H : (Fin k → ℝ) → Ω → ℝ}
    (hA : IsDominatedSmoothFamily μ n B KA A) (hH : IsDominatedSmoothFamily μ n B KH H) :
    ContDiffAt ℝ n (fun y => tiltedMean ν μ (A y) (H y)) x ∧
    iteratedFDeriv ℝ n (fun y => tiltedMean ν μ (A y) (H y)) x d =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, ∑ π : Finpartition (Finset.univ \ I),
        partitionCumulant (mixedDensityMoment μ ν (fun ω => Real.exp (-A x ω)) (rootedTiltEntries A H x d I))
          (insert none (π.parts.image some)) := by
  obtain ⟨K', hZ⟩ := dominated_exp_neg hB hA
  let Z := fun τ ω => Real.exp (-A τ ω)
  have hZBound {ξ : Measure Ω} (hac : ξ ≪ μ) : MemLp (Z x) ⊤ ξ := by
    refine memLp_top_of_bound ((hZ.aestronglyMeasurable x hx).mono_ac hac) K' ?_
    filter_upwards [hac.ae_le hZ.norm_iteratedFDeriv_le] with ω hω
    simpa [Z, norm_iteratedFDeriv_zero] using hω 0 (Nat.zero_le n) x hx
  have hZpos : 0 < ∫ ω, Real.exp (-A x ω) ∂μ := by
    have : NeZero μ := ⟨hμ⟩
    exact integral_exp_pos ((hZBound Measure.AbsolutelyContinuous.rfl).integrable le_top)
  have hG := dominated_ac hν hH
  obtain ⟨K'', hGZ⟩ := dominated_mul hB hG (dominated_ac hν hZ)
  obtain ⟨hNs, hNd⟩ := contDiffOn_integral_of_integrable_bound ν hB (fun _ => K'') (integrable_const K'') n ℝ
    (fun τ ω => H τ ω * Z τ ω) hGZ.aestronglyMeasurable hGZ.contDiffOn hGZ.norm_iteratedFDeriv_le
  obtain ⟨hDs, hDd⟩ := contDiffOn_integral_of_integrable_bound μ hB (fun _ => K') (integrable_const K') n ℝ
    Z hZ.aestronglyMeasurable hZ.contDiffOn hZ.norm_iteratedFDeriv_le
  let D : (Fin k → ℝ) → ℝ := fun τ => ∫ ω, Z τ ω ∂μ
  let N : (Fin k → ℝ) → ℝ := fun τ => ∫ ω, H τ ω * Z τ ω ∂ν
  let r : (Fin k → ℝ) → ℝ := fun τ => mixedDensityMean μ ν (Z τ) (H τ)
  have hD0 : 0 < D x := hZpos
  have hNa : ContDiffAt ℝ (n : WithTop ℕ∞) N x := hNs.contDiffAt (hB.mem_nhds hx)
  have hDa : ContDiffAt ℝ (n : WithTop ℕ∞) D x := hDs.contDiffAt (hB.mem_nhds hx)
  have hra : ContDiffAt ℝ (n : WithTop ℕ∞) r x := hNa.div hDa hD0.ne'; refine ⟨hra, ?_⟩
  have hcast (S : Finset (Fin n)) : (S.card : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast card_finset_fin_le S
  let g : Finset (Fin n) → Ω → ℝ := fun I => paramDerivAlongSubset H x d I
  let L : Finset (Fin n) → Ω → ℝ := fun J ω => -paramDerivAlongSubset A x d J ω
  have hN (S : Finset (Fin n)) : mixedPartial d N S x = ∫ ω, mixedPartial d (fun τ => H τ ω * Z τ ω) S x ∂ν :=
    (hNd x hx S.card (card_finset_fin_le S) fun j => d (S.orderEmbOfFin rfl j)).2
  have hD (S : Finset (Fin n)) : mixedPartial d D S x = ∫ ω, mixedPartial d (fun τ => Z τ ω) S x ∂μ :=
    (hDd x hx S.card (card_finset_fin_le S) fun j => d (S.orderEmbOfFin rfl j)).2
  have hGa : ∀ᵐ ω ∂ν, ContDiffAt ℝ (n : WithTop ℕ∞) (fun τ => H τ ω) x :=
    Filter.Eventually.mono hG.contDiffOn fun ω hω => hω.contDiffAt (hB.mem_nhds hx)
  have hZa : ∀ᵐ ω ∂μ, ContDiffAt ℝ (n : WithTop ℕ∞) (fun τ => Z τ ω) x :=
    Filter.Eventually.mono hZ.contDiffOn fun ω hω => hω.contDiffAt (hB.mem_nhds hx)
  have hZf : ∀ᵐ ω ∂μ, ∀ U : Finset (Fin n),
      mixedPartial d (fun τ => Z τ ω) U x = Z x ω * ∑ P ∈ partsFamily U, ∏ J ∈ P, L J ω := by
    filter_upwards [hA.contDiffOn] with ω ha U
    exact mixedPartial_exp_neg d (ha.contDiffAt (hB.mem_nhds hx)) U (card_finset_fin_le U)
  have hLint {ξ : Measure Ω} [IsFiniteMeasure ξ] (hac : ξ ≪ μ) (P : Finset (Finset (Fin n))) :
      MemLp (fun ω => (∏ J ∈ P, L J ω) * Z x ω) ⊤ ξ := by
    have hL : ∀ J ∈ P, MemLp (L J) ⊤ ξ := fun J _ =>
      (memLp_top_paramIteratedDeriv hB (dominated_ac hac hA) hx (card_finset_fin_le J)
        (fun j => d (J.orderEmbOfFin rfl j))).neg
    have hprod : MemLp (fun ω => ∏ J ∈ P, L J ω) ⊤ ξ := by simpa using MemLp.fun_prod (p := fun _ => ⊤) hL
    exact hprod.fun_mul (hZBound hac)
  have hQint (I : Finset (Fin n)) (P : Finset (Finset (Fin n))) :
      Integrable (fun ω => g I ω * ((∏ J ∈ P, L J ω) * Z x ω)) ν := by
    have hg : MemLp (g I) ⊤ ν := memLp_top_paramIteratedDeriv hB hG hx (card_finset_fin_le I) _
    exact (hg.fun_mul (r := ⊤) (hLint hν P)).integrable le_top
  have hN2 (S : Finset (Fin n)) : mixedPartial d N S x =
      ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), ∫ ω, g I ω * ((∏ J ∈ P, L J ω) * Z x ω) ∂ν := by
    rw [hN S]
    refine Eq.trans ?_ ((integral_finsetSum S.powerset fun I _ =>
      integrable_finsetSum (partsFamily (S \ I)) fun P _ => hQint I P).trans
      (Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun P _ => hQint I P))
    refine integral_congr_ae ?_; filter_upwards [hGa, hν.ae_le hZa, hν.ae_le hZf] with ω hg hz hf
    rw [mixedPartial_mul d S _ _ x (hg.of_le (hcast S)) (hz.of_le (hcast S))]
    refine Finset.sum_congr rfl fun I _ => ?_; rw [hf (S \ I), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => congrArg (g I ω * ·) (mul_comm _ _)
  have hD2 (U : Finset (Fin n)) : mixedPartial d D U x = ∑ P ∈ partsFamily U, ∫ ω, (∏ J ∈ P, L J ω) * Z x ω ∂μ := by
    rw [hD U, ← integral_finsetSum (partsFamily U) fun P _ =>
      (hLint Measure.AbsolutelyContinuous.rfl P).integrable le_top]
    refine integral_congr_ae ?_; filter_upwards [hZf] with ω hf
    rw [hf U, mul_comm, Finset.sum_mul]
  let μI : Finset (Fin n) → Finset (Option (Finset (Fin n))) → ℝ :=
    fun I => mixedDensityMoment μ ν (Z x) (rootedTiltEntries A H x d I)
  let R : Finset (Finset (Fin n)) → ℝ := fun P => mixedDensityMean μ μ (Z x) (fun ω => ∏ J ∈ P, L J ω)
  have hm1 (I) : μI I ∅ = 1 := by simp [μI, mixedDensityMoment, mixedDensityMean, blockProd]; exact hZpos.ne'
  have hR (I) (P) : μI I (P.image some) = R P := by
    simp [μI, R, mixedDensityMoment, mixedDensityMean, blockProd, Finset.prod_image (Option.some_injective _).injOn]
    rfl
  have hq (I) (P) : μI I (insert none (P.image some)) = (∫ ω, g I ω * ((∏ J ∈ P, L J ω) * Z x ω) ∂ν) / D x := by
    simp [μI, mixedDensityMoment, mixedDensityMean, blockProd,
      Finset.prod_image (Option.some_injective _).injOn, mul_assoc]
    rfl
  have hev : N =ᶠ[𝓝 x] fun x => r x * D x := by
    filter_upwards [hDa.continuousAt.eventually_ne hD0.ne'] with x hx
    exact (div_mul_cancel₀ (N x) hx).symm
  have hfin := eq_sum_cumulants_of_product_rule μI R hm1 hR (fun T => mixedPartial d r T x)
    (fun S => mixedPartial d N S x / D x) (fun S => by simp only [hN2 S, Finset.sum_div, hq])
    (by
      intro S
      rw [mixedPartial_congr d hev, mixedPartial_mul d S _ _ x (hra.of_le (hcast S)) (hDa.of_le (hcast S)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [mul_div_assoc, hD2 (S \ T), Finset.sum_div] <;> rfl)
    Finset.univ
  rw [iteratedFDeriv_eq_mixedPartial_univ (d := d)]
  refine hfin.trans (Finset.sum_congr rfl fun I _ => ?_)
  exact (sum_finpartition_eq (Finset.univ \ I) (fun P => partitionCumulant (μI I) (insert none (P.image some)))).symm
end TiltedMeans.GibbsCalculus
end YangMills.Construction

namespace YangMills.Construction.TiltedMeans.GibbsCalculus
open MeasureTheory Finset
open Cumulants ColdStepAtMirrorFrames DensityMeans Cumulants.OrderedPartitionRecursion
open SetPartition.BlockFamilies (partsFamily_empty sum_finpartition_eq)
variable {Ω α : Type} [MeasurableSpace Ω] [DecidableEq α] {μ ν : Measure Ω}
-- Move the change of measure to the marked entry. Only the block
-- containing that entry uses the numerator measure.
def mark (R : Ω → ℝ) (G : Option α → Ω → ℝ) (i : Option α) : Ω → ℝ :=
  if i = none then R * G i else G i

private theorem cumulant_mark {R A : Ω → ℝ} (hR : ∀ g, tiltedMean ν μ A g = gibbsMean μ A (R * g))
    (G : Option α → Ω → ℝ) (S : Finset (Option α)) : partitionCumulant
    (mixedDensityMoment μ ν (fun ω => Real.exp (-A ω)) G) S = jointCumulant (gibbsMean μ A) S (mark R G) := by
  refine Eq.trans (b := partitionCumulant (fun J => gibbsMean μ A (blockProd (mark R G) J)) S)
    ?_ (sum_finpartition_eq S (fun P => cumulantWeight P.card * ∏ J ∈ P, gibbsMean μ A (blockProd (mark R G) J))).symm
  apply congrArg (fun m => partitionCumulant m S); funext J
  have e : blockProd (mark R G) J = (if none ∈ J then R else 1) * blockProd G J := funext fun ω => by
    have t (i) : mark R G i ω = (if i = none then R ω else 1) * G i ω := by cases i <;> simp [mark]
    simp only [blockProd, Pi.mul_apply, t, prod_mul_distrib]; rw [Finset.prod_ite_eq' J none (fun _ => R ω)]
    split <;> rfl
  rw [mixedDensityMoment, e]; by_cases h : none ∈ J
  · rw [if_pos h, if_pos h]; exact hR _
  · rw [if_neg h, if_neg h, one_mul]; rfl

variable {k : ℕ}
abbrev slotBasis (i : Fin k) : Fin k → ℝ := Pi.single i 1

omit [MeasurableSpace Ω] in
theorem paramDeriv_univ (G : (Fin k → ℝ) → Ω → ℝ) :
    paramDerivAlongSubset G 0 slotBasis univ = paramIteratedDeriv G slotBasis 0 := by
  have eq {j : ℕ} (hj : (univ : Finset (Fin k)).card = j) : paramDerivAlongSubset G 0 slotBasis univ =
        paramIteratedDeriv G (fun i => slotBasis (univ.orderEmbOfFin hj i)) 0 := by
    subst j; rfl
  rw [eq (card_fin k), ← orderEmbOfFin_unique (card_fin k) (f := id) (by simp) strictMono_id] <;> rfl

def rootedCost (k : ℕ) : ℝ := ∑ I ∈ (univ : Finset (Fin k)).powerset.erase univ,
    ∑ _π : Finpartition (univ \ I), (1 : ℝ)

def slotCount : ℝ := ∑ k ∈ range 4, rootedCost k

-- The term with all indices at the root is exactly the mean of the
-- observable derivative. Every remaining term has a nonempty partition.
theorem abs_tiltedMean_error [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hac : ν ≪ μ)
    {B : Set (Fin k → ℝ)} (hB : IsOpen B) (h0 : (0 : Fin k → ℝ) ∈ B) {A H : (Fin k → ℝ) → Ω → ℝ} {K : ℝ}
    (hA : IsDominatedSmoothFamily μ k B K A) (hH : IsDominatedSmoothFamily μ k B K H)
    {R : Ω → ℝ} (hR : ∀ g, tiltedMean ν μ (A 0) g = gibbsMean μ (A 0) (R * g)) (hk : k ≤ 3) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ I : Finset (Fin k), I ≠ univ → ∀ π : Finpartition (univ \ I),
      |jointCumulant (gibbsMean μ (A 0)) (insert none (π.parts.image some))
        (mark R (rootedTiltEntries A H 0 slotBasis I))| ≤ b) :
    |iteratedFDeriv ℝ k (fun t => tiltedMean ν μ (A t) (H t)) 0 slotBasis -
      tiltedMean ν μ (A 0) (paramIteratedDeriv H slotBasis 0)| ≤ slotCount * b := by
  let S := (univ : Finset (Fin k)).powerset
  have hu : (univ : Finset (Fin k)) ∈ S := mem_powerset.mpr (Subset.refl _)
  let term (I : Finset (Fin k)) (P : Finset (Finset (Fin k))) :=
    jointCumulant (gibbsMean μ (A 0)) (insert none (P.image some)) (mark R (rootedTiltEntries A H 0 slotBasis I))
  have top : (∑ π : Finpartition ((univ : Finset (Fin k)) \ univ), term univ π.parts) =
      tiltedMean ν μ (A 0) (paramIteratedDeriv H slotBasis 0) := by
    rw [sum_finpartition_eq _ (term univ), show (univ : Finset (Fin k)) \ univ = ∅ by simp,
      partsFamily_empty, sum_singleton]
    unfold term; rw [image_empty]
    change jointCumulant _ {none} _ = _; rw [ScaledMeanBounds.jointCumulant_singleton, hR]
    change gibbsMean μ (A 0) (R * paramDerivAlongSubset H 0 slotBasis univ) = _; rw [paramDeriv_univ]
  have ec := (tiltedMeanDerivative_rooted μ ν hμ hac hB h0 slotBasis hA hH).2; simp_rw [cumulant_mark hR] at ec
  rw [ec]; change |(∑ I ∈ S, ∑ π : Finpartition (univ \ I), term I π.parts) - _| ≤ _
  rw [← sum_erase_add _ _ hu, top, add_sub_cancel_right]
  have hc : rootedCost k ≤ slotCount :=
    single_le_sum (f := rootedCost) (fun i _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one)
      (mem_range.mpr (by omega : k < 4))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hb))
  unfold rootedCost; rw [sum_mul]
  refine sum_le_sum fun I hI => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]; exact sum_le_sum fun π _ => (h I (mem_erase.mp hI).1 π).trans_eq (one_mul _).symm
end YangMills.Construction.TiltedMeans.GibbsCalculus

namespace YangMills.Construction.TiltedMeans.GibbsCalculus
open MeasureTheory Filter Topology Set ColdStepAtMirrorFrames GibbsMeanDerivatives
variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ} {μ : Measure Ω} {B : Set (Fin k → ℝ)}
theorem dominated_mono {j m : ℕ} {K : ℝ} {G : (Fin k → ℝ) → Ω → ℝ}
    (h : IsDominatedSmoothFamily μ j B K G) (hjm : m ≤ j) : IsDominatedSmoothFamily μ m B K G where
  aestronglyMeasurable := h.aestronglyMeasurable
  contDiffOn := h.contDiffOn.mono fun _ hω => hω.of_le (by exact_mod_cast hjm)
  norm_iteratedFDeriv_le := h.norm_iteratedFDeriv_le.mono fun _ hω l hl => hω l (hl.trans hjm)
end YangMills.Construction.TiltedMeans.GibbsCalculus
end

noncomputable section
open MeasureTheory
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
structure PartFamily (ψ : ExponentParts F) (ρ lam x v : ℝ) (Ψ : StepVariable (finiteCells F) → ℝ) (Y : F.Cell)
    (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (A H : (Fin k → ℝ) → StepVariable (finiteCells F) → ℝ) : Prop where
  eq_potential : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → A 0 η = Ψ η
  deriv_exponent : ∀ (j : ℕ) (l : Fin (j + 1) → Fin k), j + 1 ≤ 3 → ∀ η : StepVariable (finiteCells F),
    (∀ b, ‖η b‖ < ρ) → paramIteratedDeriv A (fun i => Pi.single (l i) 1) 0 η =
      v * exponentDerivSum ψ V (c ∘ l) (X ∘ l) η
  deriv_observable : ∀ (j : ℕ) (l : Fin j → Fin k), j ≤ 3 → ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
    paramIteratedDeriv H (fun i => Pi.single (l i) 1) 0 η = partCentredDeriv ψ lam x Y V (c ∘ l) (X ∘ l) η
def PartMeanDerivBound (N : ℕ) (κ lam : ℝ) (Cq : ℕ → ℝ) (Kc : ℝ) : Prop :=
      ∀ (F : BlockFrame) (ρ x v : ℝ) (p : ℝ → ℝ) (ψ : ExponentParts F) (V : F.GaugeField F.top)
        (Ψ : BondField (FrameChordBond F) → ℝ) (K : (FrameChordBond F) →
          (FrameChordBond F) → ℝ) (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
        (X : Fin k → imaginaryQuaternions) (A H : (Fin k → ℝ) → StepVariable (finiteCells F) → ℝ)
        (B : Set (Fin k → ℝ)) (M : ℝ),
        0 < ρ → 0 < x → IsCutoff ρ p → 0 ≤ v → v ≤ 1 → k ≤ 3 → (∀ z : F.Cell,
          (Finset.univ.filter fun b : (FrameChordBond F) => enclosingCell b.1.1 = z).card ≤ N) →
        IsUniformlyConvexDecaying ρ (x * lam / 4) κ (chordBondDist F) Ψ K → (∀ (b : FrameChordBond F) (e : BondVector),
          |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt (x * lam / 4) * ‖e‖) →
        IsOpen B → (0 : Fin k → ℝ) ∈ B →
        IsDominatedSmoothFamily (cutoffLaw F ρ p) 3 B M A → IsDominatedSmoothFamily (cutoffLaw F ρ p) 3 B M H →
        PartFamily ψ ρ lam x v Ψ Y V c X A H → (∀ (j : ℕ) (l : Fin j → Fin k), j ≤ 3 →
          ExponentPartsSizes ρ lam x κ p Cq ψ Ψ Y V (c ∘ l) (X ∘ l)) →
        |iteratedFDeriv ℝ k (fun s => gibbsMean (cutoffLaw F ρ p) (A s) (H s)) 0 (fun l => Pi.single l 1)| ≤
          Kc * Real.exp (-(κ / 2 ^ 6 * bondSpan Y c))
def partMeanDerivBoundStatement : Prop := ∀ (N : ℕ) (κ lam : ℝ) (Cq : ℕ → ℝ), 0 < κ → 0 < lam → (∀ q, 0 ≤ Cq q) →
    ∃ Kc : ℝ, 0 ≤ Kc ∧ PartMeanDerivBound N κ lam Cq Kc

open Cumulants ConvexObservables
namespace PartMeanDeriv
open ResponseInTheExpansion.SecondOrderSlotMean (SizedObservable CumulantBoundsHold)
theorem cutoffMean_eq_ballExpectation {ρ : ℝ} {p : ℝ → ℝ} {A₀ Ψ : StepVariable (finiteCells F) → ℝ}
    (hA : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → A₀ η = Ψ η)
    (g : StepVariable (finiteCells F) → ℝ) : cutoffMean ρ p A₀ g = ballExpectation (cutoffFactor ρ p) Ψ g := by
  change ballExpectation (cutoffFactor ρ p) A₀ g = _
  unfold ballExpectation; rw [CutoffExpectation.density_congr (p := p) hA]
theorem cellSupDist_le_bondSpan (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (l : Fin k) :
    cellSupDist Y (c l).1 ≤ bondSpan Y c :=
  le_max_of_le_left (Finset.le_sup (f := fun l : Fin k => siteSupDist Y (c l).1) (Finset.mem_univ l))
theorem cellSupDist_le_cellsDiameter {M : ℕ} (Z : Fin M → F.Cell) (i j : Fin M) :
    cellSupDist (Z i) (Z j) ≤ cellsDiameter Z :=
  Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun j => cellSupDist (Z i) (Z j)) (Finset.mem_univ j))
theorem exp_decay_of_bond_cover {k M : ℕ} {c : Fin k → F.Site F.top × Fin 4} (Z : Fin M → F.Cell) (i₀ : Fin M)
    (radius : Fin M → ℕ) (rate : Fin M → ℝ) {δ κ : ℝ} (hκ : 0 ≤ κ) (hδ : 2 * κ ≤ δ) (hrate : ∀ i, 2 * κ ≤ rate i)
    (hcov : ∀ l, ∃ i, cellSupDist (Z i) (c l).1 ≤ radius i) : (∏ i, Real.exp (-(rate i * radius i))) *
    Real.exp (-(δ * cellsDiameter Z)) ≤ Real.exp (-(κ * bondSpan (Z i₀) c)) := by
  have hspan : bondSpan (Z i₀) c ≤ 2 * (cellsDiameter Z + ∑ i, radius i) := by
    refine bondSpan_le_twice_of_radius BlockLines.cellSupDist_comm PatchLocality.cellSupDist_triangle fun l => ?_
    obtain ⟨i, hi⟩ := hcov l
    exact (PatchLocality.cellSupDist_triangle (Z i₀) (Z i) (c l).1).trans (add_le_add (cellSupDist_le_cellsDiameter Z i₀ i)
      (hi.trans (Finset.single_le_sum (f := radius) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))
  have hn : (bondSpan (Z i₀) c : ℝ) ≤ 2 * ((cellsDiameter Z : ℝ) + ∑ i, (radius i : ℝ)) := by exact_mod_cast hspan
  have hs : ∑ i, (2 * κ) * (radius i : ℝ) ≤ ∑ i, rate i * (radius i : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrate i) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at hs; rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hn hκ,
    mul_le_mul_of_nonneg_right hδ (show 0 ≤ (cellsDiameter Z : ℝ) by positivity)]

end PartMeanDeriv
end YangMills.Construction.Interpolation

namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean
open BlockAverages ColdStepAtMirrorFrames Interpolation Cumulants ConvexObservables
variable {F : BlockFrame}
theorem cellSupDist_le_bondListDiameter {j : ℕ} (c' : Fin j → F.Site F.top × Fin 4) (u v : Fin j) :
    cellSupDist (c' u).1 (c' v).1 ≤ _root_.YangMills.Construction.BlockAverages.bondListDiameter c' :=
  (Finset.le_sup (f := fun l => cellSupDist (c' u).1 (c' l).1) (Finset.mem_univ v)).trans
    (Finset.le_sup (f := fun l => Finset.univ.sup fun l' => cellSupDist (c' l).1 (c' l').1) (Finset.mem_univ u))
def slotParamDeriv {Ω : Type} {k j : ℕ} (G : (Fin k → ℝ) → Ω → ℝ) (ι : Fin j → Fin k) : Ω → ℝ :=
  paramIteratedDeriv G (fun l => Pi.single (ι l) 1) 0

open TiltedMeans.GibbsCalculus (slotBasis mark rootedTiltEntries slotCount abs_tiltedMean_error paramDeriv_univ) in
theorem mixedSlotBound {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ x κ A T₀ h B₃ : ℝ} {Cq Cp : ℕ → ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} {y : ι → F.Cell}
    {Y : F.Cell} {c : Fin k → F.Site F.top × Fin 4} (hκ : 0 < κ) (hT₀ : 0 ≤ T₀) (hh : 0 ≤ h) (hA : 0 ≤ A) (hB₃ : 0 ≤ B₃)
    (hCq : ∀ q, 0 ≤ Cq q) (hCp : ∀ q, 0 ≤ Cp q) (cb : CumulantBoundsHold ρ x κ T₀ r Ψ y)
    {cap : ℕ} (hcap : 2 ≤ cap) {δ : ℝ} (hδ : 2 * (κ / 2 ^ 5) ≤ δ) {rad : ∀ {j : ℕ}, (Fin j → Fin k) → Fin j → ℕ}
    (hr : ∀ {j : ℕ} (l : Fin j → Fin k) (a b : Fin j), cellSupDist (c (l a)).1 (c (l b)).1 ≤ rad l a)
    {μ ν : Measure (BondField ι)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hac : ν ≪ μ)
    {B : Set (Fin k → ℝ)} (hB : IsOpen B) (h0 : (0 : Fin k → ℝ) ∈ B) {Af Hf : (Fin k → ℝ) → BondField ι → ℝ} {K : ℝ}
    (dA : IsDominatedSmoothFamily μ k B K Af) (dH : IsDominatedSmoothFamily μ k B K Hf)
    {R : BondField ι → ℝ} (hR : ∀ g, TiltedMeans.tiltedMean ν μ (Af 0) g = gibbsMean μ (Af 0) (R * g))
    (hm : ∀ g, gibbsMean μ (Af 0) g = ballExpectation r Ψ g) (hk : k ≤ 3) (obsH : ∀ {j : ℕ} (l : Fin j → Fin k), j < k →
      SizedObservable ρ x κ r Ψ y Cq (h * Real.exp (-(2 ^ 5 * κ * bondSpan Y (c ∘ l)))) Y (R * slotParamDeriv Hf l))
    (obsA : ∀ {j : ℕ} (l : Fin j → Fin k) (a : Fin j), j ≤ cap → SizedObservable ρ x κ r Ψ y Cp
        (A * Real.exp (-(δ * rad l a))) (c (l a)).1
        (slotParamDeriv Af l))
    (hthird : k = 3 → cap = 2 → |ballCovariance r Ψ (R * Hf 0) (slotParamDeriv Af (id : Fin k → Fin k))| ≤
      B₃ * h * Real.exp (-(κ / 2 ^ 5 * bondSpan Y c))) :
    |iteratedFDeriv ℝ k (fun τ => TiltedMeans.tiltedMean ν μ (Af τ) (Hf τ)) 0 slotBasis -
      TiltedMeans.tiltedMean ν μ (Af 0) (paramIteratedDeriv Hf slotBasis 0)| ≤
        slotCount * (T₀ * (sizeConstantSum Cq 4 * (sizeConstantSum Cp 4 * (1 + A)) ^ 3) + B₃) * h *
          Real.exp (-(κ / 2 ^ 5 * bondSpan Y c)) := by
  classical
  let E := Real.exp (-(κ / 2 ^ 5 * bondSpan Y c))
  let D := T₀ * (sizeConstantSum Cq 4 * (sizeConstantSum Cp 4 * (1 + A)) ^ 3)
  have hq (m) := zero_le_one.trans (one_le_sizeConstantSum hCq m)
  have hp (m) := zero_le_one.trans (one_le_sizeConstantSum hCp m)
  have hD : 0 ≤ D := by unfold D; positivity [hq 4, hp 4]
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change _ ≤ slotCount * (D + B₃) * h * E; rw [mul_assoc slotCount, mul_assoc slotCount]
  refine abs_tiltedMean_error hμ hac hB h0 dA dH hR hk (by positivity) (fun I hI π => ?_)
  let args := mark R (rootedTiltEntries Af Hf 0 slotBasis I); let m := π.parts.card
  change |jointCumulant (gibbsMean μ (Af 0)) (insert none (π.parts.image some)) args| ≤ (D + B₃) * h * E
  have he {n : ℕ} (G : Fin n → BondField ι → ℝ) :
      jointCumulant (gibbsMean μ (Af 0)) Finset.univ G = cumulantFromMoments r Ψ G := by
    simp only [jointCumulant, cumulantFromMoments, cumulantWeight, hm] <;> rfl
  -- Only the block containing all three exponent derivatives requires
  -- the separate covariance estimate.
  by_cases hlarge : k = 3 ∧ cap = 2 ∧ Finset.univ ∈ π.parts
  · have hparts : π.parts = {Finset.univ} := by
      ext J; rw [Finset.mem_singleton]
      refine ⟨fun hJ => ?_, fun e => by rw [e]; exact hlarge.2.2⟩
      obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hJ; exact π.eq_of_mem_parts hJ hlarge.2.2 hi (Finset.mem_univ _)
    have hi : I = ∅ := by
      have sub : (Finset.univ : Finset (Fin k)) ⊆ Finset.univ \ I := π.le hlarge.2.2
      exact Finset.eq_empty_of_forall_notMem fun i => (Finset.mem_sdiff.mp (sub (Finset.mem_univ i))).2
    let u : Fin 2 ↪ Option (Finset (Fin k)) := ⟨![none, some Finset.univ], by
      intro i j
      fin_cases i <;> fin_cases j <;> simp⟩
    have hu : Finset.univ.map u = insert none (π.parts.image some) := by
      rw [hparts, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
      simp only [Finset.map_insert, Finset.map_singleton, Finset.image_singleton] <;> rfl
    rw [← hu, SetIndexedCumulants.jointCumulant_map, he, (lowOrderCumulantFormulas_holds _ r Ψ).1]
    have h0' : args (u 0) = R * Hf 0 := by
      change R * DensityMeans.paramDerivAlongSubset Hf 0 slotBasis I = _; rw [hi]
      apply congrArg (R * ·); exact funext fun ω => iteratedFDeriv_zero_apply _
    have h1' : args (u 1) = -slotParamDeriv Af (id : Fin k → Fin k) := by
      change -DensityMeans.paramDerivAlongSubset Af 0 slotBasis Finset.univ = _
      rw [paramDeriv_univ] <;> rfl
    have neg (f g : BondField ι → ℝ) : ballCovariance r Ψ f (-g) = -ballCovariance r Ψ f g := by
      simp only [ballCovariance, ballExpectation, Pi.neg_apply, mul_neg, neg_mul, integral_neg, neg_div]; ring
    rw [h0', h1', neg, abs_neg]
    exact (hthird hlarge.1 hlarge.2.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hh) hE)
  have hlt := I.card_lt_iff_ne_univ.mpr hI; have hcard : I.card < k := hlt.trans_eq (Fintype.card_fin _)
  have hm0 : 0 < m := Finset.card_pos.mpr (π.parts_nonempty
    (Finset.sdiff_nonempty_of_card_lt_card (hlt.trans_eq Finset.card_univ.symm)).ne_empty)
  have hm3 : m ≤ 3 := π.card_parts_le_card.trans ((card_finset_fin_le _).trans hk)
  let e := π.parts.equivFin.symm
  let Q : Fin m ↪ Finset (Fin k) := e.toEmbedding.trans (Function.Embedding.subtype _)
  let t := (finSuccEquiv m).toEmbedding.trans Q.optionMap
  have ht : (Finset.univ : Finset (Fin (m + 1))).map t = insert none (π.parts.image some) := by
    refine Finset.eq_of_subset_of_card_le (@fun J hJ => ?_) ?_
    · obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hJ; refine Fin.cases ?_ (fun u => ?_) q
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (e u).property)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _)]
  rw [← ht, SetIndexedCumulants.jointCumulant_map, he]
  let l := I.orderEmbOfFin rfl; let L (q : Fin m) := (Q q).orderEmbOfFin rfl
  let a (q : Fin m) : Fin (Q q).card := ⟨0, Finset.card_pos.mpr (π.nonempty_of_mem_parts (e q).property)⟩
  have hL (q : Fin m) : (Q q).card ≤ cap := by
    have hq' := card_finset_fin_le (Q q)
    by_contra! h
    have hfull : Q q = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_fin]; omega)
    exact hlarge ⟨by omega, by omega, (congrArg (fun A => A ∈ π.parts) hfull).mp (e q).property⟩
  let z q := (c (L q (a q))).1; let Z : Fin (m + 1) → F.Cell := Fin.cons Y z
  let radius : Fin (m + 1) → ℕ := Fin.cons (bondSpan Y (c ∘ l)) (fun q => rad (L q) (a q))
  let rate : Fin (m + 1) → ℝ := Fin.cons (2 ^ 5 * κ) fun _ => δ
  let coeff : Fin (m + 1) → ℝ := Fin.cons h fun _ => A
  let constants : Fin (m + 1) → ℕ → ℝ := Fin.cons Cq fun _ => Cp
  let w := fun i => Real.exp (-(rate i * radius i))
  refine (cb _ (fun i => args (t i)) Z (fun i => coeff i * w i) constants (by omega) (by omega) ?_).trans ?_
  · refine fun i => Fin.cases (obsH l hcard) (fun q => ?_) i; have ob := obsA (L q) (a q) (hL q)
    exact ⟨ob.smooth.neg, hasLocalSize_neg ob.hasLocalSize, ob.amplitude_nonneg, ob.constants_nonneg⟩
  have hrate (i) : 2 * (κ / 2 ^ 5) ≤ rate i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp only [rate, Fin.cons_zero, Fin.cons_succ] <;>
      linarith only [hκ, hδ]
  have hdec : (∏ i, w i) * Real.exp (-(κ / 8 * cellsDiameter Z)) ≤ E := by
    refine PartMeanDeriv.exp_decay_of_bond_cover (c := c) Z 0 radius rate
      (δ := κ / 8) (κ := κ / 2 ^ 5) (by positivity) (by linarith only [hκ]) hrate (fun i => ?_)
    by_cases hi : i ∈ I
    · have hmem : i ∈ Set.range l := by rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨u, rfl⟩ := hmem; exact ⟨0, PartMeanDeriv.cellSupDist_le_bondSpan Y (c ∘ l) u⟩
    · obtain ⟨J, hJ, hiJ⟩ := π.exists_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩); let q := e.symm ⟨J, hJ⟩
      have hmem : i ∈ Set.range (L q) := by rw [Finset.range_orderEmbOfFin]; simpa [Q, q] using hiJ
      obtain ⟨u, rfl⟩ := hmem; exact ⟨q.succ, hr (L q) (a q) u⟩
  have hK := one_le_sizeConstantSum hCp 4
  have hc := sizeConstantSum_mono hCq (show m + 1 ≤ 4 by omega)
  have hp' := sizeConstantSum_mono hCp (show m + 1 ≤ 4 by omega)
  have hpow : (sizeConstantSum Cp (m + 1) * A) ^ m ≤ (sizeConstantSum Cp 4 * (1 + A)) ^ 3 :=
    (pow_le_pow_left₀ (mul_nonneg (hp _) hA) (mul_le_mul hp' (le_add_of_nonneg_left zero_le_one) hA (hp _)) m).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right hA)) hm3)
  simp_rw [← mul_assoc (sizeConstantSum _ _)]
  rw [Finset.prod_mul_distrib, Fin.prod_univ_succ (fun i => sizeConstantSum (constants i) (m + 1) * coeff i)]
  simp only [constants, coeff, Fin.cons_succ, Fin.cons_zero, Finset.prod_const, Finset.card_fin]
  have hw : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hcoeff : T₀ * (sizeConstantSum Cq (m + 1) * (sizeConstantSum Cp (m + 1) * A) ^ m) ≤ D :=
    mul_le_mul_of_nonneg_left (mul_le_mul hc hpow (pow_nonneg (mul_nonneg (hp _) hA) _) (hq _)) hT₀
  calc
    _ = T₀ * (sizeConstantSum Cq (m + 1) * (sizeConstantSum Cp (m + 1) * A) ^ m) * h *
        ((∏ i, w i) * Real.exp (-(κ / 8 * cellsDiameter Z))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff.trans (le_add_of_nonneg_right hB₃)) hh)
      hdec (mul_nonneg hw (Real.exp_pos _).le) (mul_nonneg (add_nonneg hD hB₃) hh)

end YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean

namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames Cumulants ConvexObservables PartMeanDeriv
open ResponseInTheExpansion.SecondOrderSlotMean TiltedMeans.GibbsCalculus
theorem partMeanDerivBound (hCum : cumulantDecayBound)
    (hRim : CutoffMeanIsGibbsMean) (hLaw : normalizedBallLawIsProbabilityStatement) :
    partMeanDerivBoundStatement := fun N κ lam Cq hκ hlam hCq => by
  obtain ⟨T, hT, hTb⟩ := hCum N κ lam hκ hlam
  let C := slotCount * (T * (sizeConstantSum Cq 4 * (sizeConstantSum Cq 4 * (1 + 1)) ^ 3) + 0)
  refine ⟨|C| + Cq 1, add_nonneg (abs_nonneg _) (hCq _), ?_⟩
  intro F ρ x v p ψ V Ψ K Y k c X A H B Mb hρ hx hcut hv0 hv1 hk hfew hconv hslope hBo hB0 hdA hdH hfam hsz
  obtain ⟨hfin, hμ0, hμb, hμm⟩ := hRim F ρ p hρ hcut; have := hfin
  have hm (g) : gibbsMean (cutoffLaw F ρ p) (A 0) g = ballExpectation (cutoffFactor ρ p) Ψ g :=
    (hμm _ _).symm.trans (cutoffMean_eq_ballExpectation hfam.eq_potential g)
  have hcum := hTb F (FrameChordBond F) (fun b => enclosingCell b.1.1) ρ x p Ψ K hρ hx hcut hfew hconv
  obtain ⟨hprob, hmeanI, -, -, -, -, -, -, -, -, -⟩ := hLaw _ ρ p Ψ hρ hcut hconv.smooth.continuous
  let R := fun G => ballExpectation (cutoffFactor ρ p) Ψ G
  have localSize {Z : F.Cell} {w : ℝ} {G G' : StepVariable (finiteCells F) → ℝ}
      (hc : ContDiffOn ℝ 1 G {η | ∀ b, ‖η b‖ < ρ})
      (hs : HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ w (fun b => (cellSupDist (enclosingCell b.1.1) Z : ℝ)) G)
      (he : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → G' η = G η) (hw : 0 ≤ w) :
      SizedObservable ρ x κ (cutoffFactor ρ p) Ψ (fun b : FrameChordBond F => enclosingCell b.1.1) Cq w Z G' :=
    ⟨hc.congr he,
      ResponseInTheExpansion.hasLocalSize_congr_of_eqOn_balls (YangMills.isOpen_coordinateNorm_lt ρ)
        (fun _ hη => CutoffExpectation.density_eq_zero_off hη) (fun η hη => (he η hη).symm) hs, hw, hCq⟩
  have hdiff := mixedSlotBound (c := c) (Y := Y) (Af := A) (Hf := H) (R := 1)
    (A := 1) (h := 1) (B₃ := 0) hκ hT zero_le_one zero_le_one le_rfl hCq hCq hcum
    (cap := 3) (by decide)
    (δ := 2 ^ 4 * κ) (by linarith only [hκ])
    (rad := fun {_} l a => bondSpan (c (l a)).1 (c ∘ l))
    (fun l a => cellSupDist_le_bondSpan (c (l a)).1 (c ∘ l)) hμ0 Measure.AbsolutelyContinuous.rfl hBo hB0
    (TiltedMeans.GibbsCalculus.dominated_mono hdA hk) (TiltedMeans.GibbsCalculus.dominated_mono hdH hk) (fun g => by rw [one_mul] <;> rfl) hm hk
    (fun {j} l hj => by
      have hj' : j ≤ 3 := by omega
      rw [one_mul, one_mul]
      exact localSize (hsz j l hj').smooth_centred (hsz j l hj').size_centred
        (hfam.deriv_observable j l hj') (Real.exp_pos _).le)
    (fun {j} l a hj => by
      cases j with
      | zero => exact Fin.elim0 a
      | succ j =>
        rw [one_mul]
        exact localSize (contDiffOn_const.mul (hsz (j + 1) l hj).smooth_sum)
          ((hsz (j + 1) l hj).size_sum v a hv0 hv1) (hfam.deriv_exponent j l hj) (Real.exp_pos _).le)
    (fun _ e => by cases e)
  let X₀ := paramIteratedDeriv H (fun i => Pi.single i 1) 0; let M := gibbsMean (cutoffLaw F ρ p) (A 0) X₀
  have hmain : |M| ≤ Cq 1 * Real.exp (-(2 ^ 5 * κ * bondSpan Y c)) := by
    have he : M = R (partCentredDeriv ψ lam x Y V c X) := by
      unfold M R
      rw [hm]; exact CutoffExpectation.ballExpectation_congr_on_ball (hfam.deriv_observable k id hk)
    have hb := (hsz k id hk).moment_centred.2; simp only [Function.comp_id, pow_one] at hb
    rw [← hmeanI] at hb; rw [he]
    unfold R; simpa only [← hmeanI] using! abs_integral_le_integral_abs.trans hb
  rw [mul_one] at hdiff
  have decay (a : ℝ) (ha : κ / 2 ^ 6 ≤ a) : Real.exp (-(a * bondSpan Y c)) ≤ Real.exp (-(κ / 2 ^ 6 * bondSpan Y c)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))
  rw [add_mul]
  have triangle (u : ℝ) : |u| ≤ |u - M| + |M| := by simpa only [sub_add_cancel] using abs_add_le (u - M) M
  refine (triangle _).trans (add_le_add ?_ ?_)
  · refine hdiff.trans (mul_le_mul (le_abs_self C) (decay _ ?_) (Real.exp_pos _).le (abs_nonneg _))
    linarith only [hκ]
  · exact hmain.trans (mul_le_mul_of_nonneg_left (decay _ (by linarith only [hκ])) (hCq 1))
end YangMills.Construction.Interpolation
end
open YangMills.Construction.BlockAverages hiding bondSpread
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation YangMills.Construction.TorusComparison YangMills.Construction.TorusFreezing YangMills.Construction.DerivativeInterpolation YangMills.Construction.SummableBounds YangMills.Construction.Estimates MeasureTheory Topology
namespace YangMills.Construction.InterpolatedBirths
variable {F : BlockFrame}
theorem contDiff_totalQuadratic (lam x : ℝ) : ContDiff ℝ 3 (totalQuadratic (F := F) lam x) := by
  unfold totalQuadratic; exact ContDiff.sum fun b _ => contDiff_const.mul ((contDiff_apply ℝ _ b).norm_sq ℝ)
theorem gibbsMean_congr_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A A' H H' : Ω → ℝ}
    (hA : A =ᵐ[μ] A') (hH : H =ᵐ[μ] H') : gibbsMean μ A H = gibbsMean μ A' H' := by
  unfold gibbsMean; congr 1
  · apply integral_congr_ae; filter_upwards [hA, hH] with ω h1 h2
    rw [h1, h2]
  · apply integral_congr_ae; filter_upwards [hA] with ω h1
    rw [h1]
theorem interpolatedBirth_translate_bounds {s a ρA ρ lam x κ Kc u C Ct : ℝ} {m L : ℕ} {p : ℝ → ℝ} {Cq : ℕ → ℝ}
    {V : F.GaugeField F.top} (hρ : 0 < ρ) (hcut : IsCutoff ρ p) (hfin : Finite F.Cell) (hRim : CutoffMeanIsGibbsMean)
    (hMean : GibbsInterpolation.InterpolatedGibbsMeanSmooth)
    (hps : ∀ V' : F.GaugeField F.top, IsSmallCurvature u V' → InterpolatedPartsSmooth s a ρA ρ x m V')
    (hV : IsSmallCurvature u V) (hconv : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      HasUniformlyConvexLaw ρ lam x κ Ct (chordBondDist F) (weightLawExponent s a ρA lam x m v V))
    (hObs : ExponentPartsConstants L κ lam C Cq) (hKc : PartMeanDerivBound (4 * L ^ 4) κ lam Cq Kc)
    (hFL : F.blockSide = L) (hFside : ∀ i, 2 ≤ F.extent i) (hx1 : 1 ≤ x) (hfew : ∀ z : F.Cell,
      (Finset.univ.filter fun b : FrameChordBond F => enclosingCell b.1.1 = z).card ≤ 4 * L ^ 4)
    (hParts : ExponentPartsBounds ρ x κ C (interpolatedBlockExponent s a ρA x m) V)
    (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    ContDiffAt ℝ 3 (fun τ : Fin k → ℝ =>
      interpolatedBirth s a ρA ρ lam x m p F Y (leftTranslate (bondSpread c X τ) V)) 0 ∧
    IntervalIntegrable (fun v => cutoffMean ρ p (weightLawExponent s a ρA lam x m v V)
      (cellExponentRemainder s a ρA lam x m Y V)) volume 0 1 ∧
    (k ≤ 3 → AreUnitVectors X →
      |bondDeriv (interpolatedBirth s a ρA ρ lam x m p F Y) V c X| ≤ Kc * Real.exp (-(κ / 2 ^ 6 * bondSpan Y c))) := by
  classical
  have hSm := (hps V hV).smooth 3
  set Sv := StepVariable (finiteCells F) with hSv
  obtain ⟨hfinμ, hμ0, hμb, hμm⟩ := hRim F ρ p hρ hcut
  set μ := cutoffLaw F ρ p with hμ
  have hμc : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ ρ := by
    filter_upwards [hμb] with η hη b using (hη b).le
  let G (Z : F.Cell) (q : (Fin k → ℝ) × Sv) :=
    interpolatedBlockExponent s a ρA x m Z (leftTranslate (bondSpread c X q.1) V) q.2
  let A (v : ℝ) (τ : Fin k → ℝ) (η : Sv) := v * ∑ Z ∈ finiteCells F, G Z (τ, η) + (1 - v) * totalQuadratic lam x η
  let H (τ : Fin k → ℝ) (η : Sv) := G Y (τ, η) - cellQuadratic lam x Y η
  let π : (Fin k → ℝ) × (ℝ × Sv) → (Fin k → ℝ) × Sv := fun z => (z.1, z.2.2)
  have hπ : ContDiff ℝ 3 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hv : ContDiff ℝ 3 fun z : (Fin k → ℝ) × (ℝ × Sv) => z.2.1 := contDiff_fst.comp contDiff_snd
  have hsum (η : Sv) (hη : ∀ b, ‖η b‖ ≤ ρ) : ContDiffAt ℝ 3 (fun q => ∑ Z ∈ finiteCells F, G Z q) (0, η) :=
    ContDiffAt.sum fun Z _ => hSm Z η k c X hη
  have hobs (η : Sv) (hη : ∀ b, ‖η b‖ ≤ ρ) : ContDiffAt ℝ 3 (fun z : (Fin k → ℝ) × Sv => H z.1 z.2) (0, η) :=
    (hSm Y η k c X hη).sub ((contDiff_cellQuadratic_order (n := 3) lam x Y).comp contDiff_snd).contDiffAt
  obtain ⟨r₁, M₁, hr₁, hD₁⟩ := dominatedFamilyOnClosedBalls (ord := 3) _ k ρ μ
    (fun z => A z.2.1 z.1 z.2.2) hμc (fun v η _ hη => by
      exact (hv.contDiffAt.mul ((hsum η hη).comp (f := π) (0, v, η) hπ.contDiffAt)).add
        ((contDiff_const.sub hv).contDiffAt.mul
          ((contDiff_totalQuadratic lam x).comp (contDiff_snd.comp contDiff_snd)).contDiffAt))
  obtain ⟨r₂, M₂, hr₂, hD₂⟩ := dominatedSmoothFamilyOnClosedBondBall (ord := 3) (k := k)
    (fun z => H z.1 z.2) hμc hobs
  let B := Metric.ball (0 : Fin k → ℝ) (min r₁ r₂); have hBo : IsOpen B := Metric.isOpen_ball
  have hB0 : B ∈ 𝓝 (0 : Fin k → ℝ) := Metric.ball_mem_nhds _ (lt_min hr₁ hr₂)
  have h0B : (0 : Fin k → ℝ) ∈ B := mem_of_mem_nhds hB0
  have hA (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) := IsDominatedSmoothFamily.mono
    (Metric.ball_subset_ball (min_le_left r₁ r₂)) (le_max_left M₁ M₂) (hD₁ v hv)
  have hH := IsDominatedSmoothFamily.mono (Metric.ball_subset_ball (min_le_right r₁ r₂)) (le_max_right M₁ M₂) hD₂
  -- This is the same affine interpolation as for a tilt, with the quadratic at v = 0.
  let Q (z : (Fin k → ℝ) × Sv) := totalQuadratic lam x z.2
  let R (z : (Fin k → ℝ) × Sv) := Q z - ∑ Z ∈ finiteCells F, G Z z
  let O (z : (Fin k → ℝ) × Sv) := H z.1 z.2
  have hM := hMean (FrameChordBond F) k ρ μ Q R O hμ0 hμc (fun η hη => by
    have hQ : ContDiffAt ℝ 3 Q (0, η) := ((contDiff_totalQuadratic lam x).comp contDiff_snd).contDiffAt
    exact ⟨hQ, hQ.sub (hsum η hη), hobs η hη⟩)
  have hinterp : GibbsInterpolation.interpolatedGibbsMean μ Q R O = fun v τ => gibbsMean μ (A v τ) (H τ) := by
    funext v τ
    have hpot : (fun η => Q (τ, η) - v * R (τ, η)) = A v τ := funext fun η => by simp only [Q, R, A]; ring
    unfold GibbsInterpolation.interpolatedGibbsMean; rw [hpot]
  rw [hinterp] at hM
  have hmean {τ} (hτ : IsSmallCurvature u (leftTranslate (bondSpread c X τ) V)) (v : ℝ) :
      cutoffMean ρ p (weightLawExponent s a ρA lam x m v (leftTranslate (bondSpread c X τ) V))
        (cellExponentRemainder s a ρA lam x m Y (leftTranslate (bondSpread c X τ) V)) = gibbsMean μ (A v τ) (H τ) := by
    rw [hμm]; refine gibbsMean_congr_ae ?_ Filter.EventuallyEq.rfl
    filter_upwards [hμb] with η hη
    simp only [weightLawExponent, A, G, (hps _ hτ).sum_eq η hη]
  have hev : (fun τ => interpolatedBirth s a ρA ρ lam x m p F Y (leftTranslate (bondSpread c X τ) V)) =ᶠ[𝓝 0]
      -(fun τ => ∫ v in (0 : ℝ)..1, gibbsMean μ (A v τ) (H τ)) := by
    filter_upwards [eventually_isSmallCurvature_of_bondSpread hV c X] with τ hτ
    exact congrArg Neg.neg (intervalIntegral.integral_congr fun v _ => hmean hτ v)
  have e0 := ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero c X V
  have hsum0 (η : Sv) (hη : ∀ b, ‖η b‖ < ρ) (v : ℝ) : A v 0 η = weightLawExponent s a ρA lam x m v V η := by
    have := (hps V hV).sum_eq η hη; simp only [A, G, weightLawExponent, e0, this]
  refine ⟨hM.1.neg.congr_of_eventuallyEq hev, ?_, fun hk hX => ?_⟩
  · have hc := (hM.2 0 (Nat.zero_le _) Fin.elim0).1; simp only [iteratedFDeriv_zero_apply] at hc
    suffices hc' : ContinuousOn (fun v => cutoffMean ρ p (weightLawExponent s a ρA lam x m v V)
        (cellExponentRemainder s a ρA lam x m Y V)) (Set.Icc (0 : ℝ) 1) from hc'.intervalIntegrable_of_Icc zero_le_one
    · refine hc.congr fun v _ => ?_; simpa only [e0] using hmean (τ := 0) (by rwa [e0]) v
  have hder : bondDeriv (interpolatedBirth s a ρA ρ lam x m p F Y) V c X =
    -∫ v in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun τ => gibbsMean μ (A v τ) (H τ)) 0 (fun l => Pi.single l 1) := by
    rw [bondDeriv, (hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_neg_apply,
      neg_apply, (hM.2 k hk (fun l => Pi.single l 1)).2]
  rw [hder, abs_neg]
  have hs (Z : F.Cell) (η : Sv) (hη : ∀ b, ‖η b‖ < ρ) : ContDiffAt ℝ 3 (fun τ => G Z (τ, η)) 0 :=
    (hSm Z η k c X fun b => (hη b).le).comp (0 : Fin k → ℝ)
      (f := fun τ => (τ, η)) (contDiffAt_id.prodMk contDiffAt_const)
  have hpoint (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedFDeriv ℝ k (fun τ => gibbsMean μ (A v τ) (H τ)) 0 (fun l => Pi.single l 1)| ≤
        Kc * Real.exp (-(κ / 2 ^ 6 * bondSpan Y c)) := by
    obtain ⟨Ψ, K, hagree, hcv, hslope, -⟩ := hconv v hv
    have hfam : PartFamily (interpolatedBlockExponent s a ρA x m) ρ lam x v Ψ Y V c X (A v) H := by
      refine ⟨fun η hη => ?_, fun j l hj η hη => ?_, fun j l hj η hη => ?_⟩
      · exact (hsum0 η hη v).trans (hagree η hη).symm
      · have hφ : ∀ Z ∈ finiteCells F, ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞)
            (fun τ => G Z (τ, η)) 0 := fun Z _ => (hs Z η hη).of_le (by norm_cast)
        unfold paramIteratedDeriv A exponentDerivSum
        rw [iteratedFDeriv_add_const_apply (Nat.succ_pos j), iteratedFDeriv_const_mul_eval,
          iteratedFDeriv_fun_sum_apply hφ, ContinuousMultilinearMap.sum_apply]
        congr 1; refine Finset.sum_congr rfl fun Y' hY' => ?_
        exact ColdStepAtMirrorFrames.Subfamily.iteratedFDeriv_bondSpread_subfamily (F := F)
          (fun V' => interpolatedBlockExponent s a ρA x m Y' V' η) V c X l (hφ Y' hY')
      · exact ColdStepAtMirrorFrames.Subfamily.iteratedFDeriv_bondSpread_subfamily (F := F)
          (fun V' => interpolatedBlockExponent s a ρA x m Y V' η - cellQuadratic lam x Y η) V c X l
          (((hs Y η hη).of_le (by norm_cast)).sub contDiffAt_const)
    refine hKc F ρ x v p _ V Ψ K Y k c X (A v) H B (max M₁ M₂) hρ (by linarith) hcut hv.1 hv.2 hk
      hfew hcv hslope hBo h0B (hA v hv) hH hfam fun j l hj => ?_
    refine hObs F ρ x p _ V Ψ K Y hFL hFside hρ hx1 hcut hParts ?_ hcv hslope j (c ∘ l) (X ∘ l) hj (fun i => hX (l i))
    exact fun Z n b W η _ hη => (hps V hV).smooth (n + 1) Z η n b W hη
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun v => iteratedFDeriv ℝ k (fun τ => gibbsMean μ (A v τ) (H τ)) 0 (fun l => Pi.single l 1))
    (C := Kc * Real.exp (-(κ / 2 ^ 6 * bondSpan Y c))) (fun v hv => by
      rw [Set.uIoc_of_le zero_le_one] at hv
      exact hpoint v ⟨hv.1.le, hv.2⟩)
  simpa using hb
alias extendByZero_id := Interpolation.extendByZero_id_univ
theorem interpolatedBirth_congr {s a ρA ρ lam x : ℝ} {m : ℕ} {p : ℝ → ℝ} {Y Y' : F.Cell} {V V' : F.GaugeField F.top}
    (h : ∀ τ : ℝ, cutoffMean ρ p (weightLawExponent s a ρA lam x m τ V') (cellExponentRemainder s a ρA lam x m Y' V') =
      cutoffMean ρ p (weightLawExponent s a ρA lam x m τ V) (cellExponentRemainder s a ρA lam x m Y V)) :
    interpolatedBirth s a ρA ρ lam x m p F Y' V' = interpolatedBirth s a ρA ρ lam x m p F Y V := by
  unfold interpolatedBirth; exact congrArg Neg.neg (intervalIntegral.integral_congr fun τ _ => h τ)
theorem interpolatedBirthBoundsStatement_holds (hFr : interpolatedFramesStatement)
    (hParts : interpolatedPartsSmoothStatement) (hFz : remainderExpectationDecouples)
    (hInv : remainderMeansInvariant) (hObs : exponentPartsSizes) (hBlk : partMeanDerivBoundStatement)
    (hRim : CutoffMeanIsGibbsMean) (hMean : GibbsInterpolation.InterpolatedGibbsMeanSmooth)
    (hFew : cellBondsCardStatement) (hTwo : DerivDiffLeOfCloseAlongLines) : interpolatedBirthBoundsStatement := by
  obtain ⟨⟨Cq₀, Cz₀, Cr₀, hFr⟩, ⟨Ct, hCt, hTw⟩⟩ := hFr, hTwo
  choose! obs hObs' using hObs
  choose! bound hbound using hBlk
  let Gk := fun T : StepParameters => fun c : ℝ =>
    bound (4 * T.L ^ 4) T.κ T.chainParams.lam (obs T.L T.κ T.chainParams.lam c)
  refine SummableBounds.joinAtLoweredSmallnessConstant _ _ _
    (fun T c =>
      let C := max c (Gk T c)
      max C (Ct * (C * (1 + 64 / T.σ + (64 / T.σ) ^ 2) + C)))
    (EventuallyInParameters.and (.size_floor 2) hFr) (EventuallyInParameters.and hFz (EventuallyInParameters.and hParts hInv))
    fun T c hc hL hn₁ hy hE hη hη' hκ hσ hchain hcut hG hP hR => ?_
  obtain ⟨⟨hn₂, hfr⟩, ⟨hfz, hps, hinv⟩⟩ := hP, hR
  have hlam : 0 < T.chainParams.lam := hchain.positivity.2.2.1
  let Cq := obs T.L T.κ T.chainParams.lam c
  obtain ⟨hCq, hO⟩ := hObs' T.L T.κ T.chainParams.lam c hL hκ hlam (zero_le_one.trans hc)
  let Kc := Gk T c
  obtain ⟨hK0, hK⟩ := hbound (4 * T.L ^ 4) T.κ T.chainParams.lam Cq hκ hlam hCq
  let C := max c Kc; have hcc : c ≤ C := le_max_left _ _
  have hKc₂ : Kc ≤ C := le_max_right _ _; have hc0 : 0 < C := zero_lt_one.trans_le (hc.trans hcc)
  obtain ⟨hcC, hCe⟩ := max_le_iff.mp (hG : max C (Ct * (C * (1 + 64 / T.σ + (64 / T.σ) ^ 2) + C)) ≤ T.Cs)
  have hρ : 0 < T.ballRadius := div_pos hσ (by norm_num)
  intro t x s hx hs hs1; have hx1 : 1 ≤ x := hy.trans hx; have fr := hfr t x hx
  have hone (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) {k : ℕ} (c' : Fin k → F.Site F.top × Fin 4)
      (X : Fin k → imaginaryQuaternions) :=
    have hFside := hF.extent_ge hn₂
    have hfew (z : F.Cell) : (Finset.univ.filter fun b : ↥(chordBonds (finiteCells F)) =>
      enclosingCell b.1.1 = z).card ≤ 4 * T.L ^ 4 := hF.1 ▸ (hFew F (hF.1 ▸ hL) hFside z)
    interpolatedBirth_translate_bounds (Ct := T.Ct) (s := s) (a := T.a) (ρA := T.chainParams.ρA)
      (lam := T.chainParams.lam) (x := x) (κ := T.κ) (u := 5 / 4 * T.σ) (m := frameRadius x)
      (Cq := Cq) (V := V) hρ hcut (hF.finite_cells (by omega)) hRim hMean
      (fun V' hV' => hps t x F V' s hx hF hV' hs hs1) hV
      (fun v hv => (fr.single hF hV (.ofWeight s v hs hs1 hv.1 hv.2)).1)
      hO hK hF.1 hFside hx1 hfew (fr.one_torus F V s hF hV hs hs1).exponent Y c' X
  have hint (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) := (hone F hF Y V hV (k := 0) Fin.elim0 Fin.elim0).2.1
  refine ⟨hint, ⟨fun F hF Y V hV _ c' X => (hone F hF Y V hV c' X).1,
    fun F hF Y V γ hV => interpolatedBirth_congr fun τ => (hinv t x s τ F V hx hs hs1 hF hV).1 Y γ,
    fun F hF Y h V hV => interpolatedBirth_congr fun τ => (hinv t x s τ F V hx hs hs1 hF hV).2 Y h⟩, ?_, ?_⟩
  · intro F hF Y V k c' X hV h1 h3 hX
    exact ((hone F hF Y V hV c' X).2.2 h3 hX).trans (mul_le_mul_of_nonneg_right (hKc₂.trans hcC) (Real.exp_pos _).le)
  · have control (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) :
        ThirdDerivativeControl (interpolatedBirthAt T x s F Y) (5 / 4 * T.σ) C := by
      refine @fun W hW => ⟨fun _ b X => (hone F hF Y W hW b X).1, fun b X hX => ?_⟩
      exact ((hone F hF Y W hW b X).2.2 le_rfl hX).trans
        ((mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hKc₂)
    intro F F' hF hF' Y Y' V V' r k h X hV hV' hag hk hbox hX
    let E := Real.exp (-(T.κ * r / 2 ^ 7)); have hE : 0 < E := Real.exp_pos _
    have hv (W : F.GaugeField F.top) (W' : F'.GaugeField F'.top)
        (hW : IsSmallCurvature (5 / 4 * T.σ) W) (hW' : IsSmallCurvature (5 / 4 * T.σ) W')
        (ha : AgreeOnBall (finiteCells F) W (finiteCells F') W' Y Y' r) :
        |interpolatedBirthAt T x s F Y W - interpolatedBirthAt T x s F' Y' W'| ≤ C * E := by
      simp only [interpolatedBirthAt, interpolatedBirth, neg_sub_neg]
      refine ColdStepAtMirrorFrames.abs_intervalIntegral_sub_le _ _ _ (hint F' hF' Y' W' hW')
        (hint F hF Y W hW) fun τ h0 h1 => ?_
      have h3 := hfz t x s τ F F' W W' Y Y' r hx hs hs1 h0 h1 hF hF' hW hW' ha
      rw [abs_sub_comm, Interpolation.PartMeanDeriv.cutoffMean_eq_ballExpectation (fun _ _ => rfl),
        Interpolation.PartMeanDeriv.cutoffMean_eq_ballExpectation (fun _ _ => rfl)]
      exact h3.trans (mul_le_mul_of_nonneg_right hcc hE.le)
    have hr : 0 ≤ T.κ * r := by positivity
    have hCs := hc0.trans_le hcC
    refine (bondDeriv_difference_of_agreement (G := interpolatedBirthAt T x s F Y)
      (G' := interpolatedBirthAt T x s F' Y') hTw hCt hσ hκ hc0 hk hV hV' hag hbox hX
      (control F hF Y) (control F' hF' Y') hv).trans ?_
    refine mul_le_mul hCe ?_ (Real.exp_pos _).le hCs.le; exact Real.exp_le_exp.mpr (by linarith)
end YangMills.Construction.InterpolatedBirths
