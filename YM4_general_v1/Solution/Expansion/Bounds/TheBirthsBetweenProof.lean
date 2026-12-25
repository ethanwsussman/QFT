import Solution.Response.Frames.PlainChainAtLevelZeroProof  import Solution.Response.Frames.AdmissibilityFromChordBounds  import Solution.Gibbs.LinearMapsCompositesAndCoordinatesOfRealAnalyticMapsProof  set_option autoImplicit false
noncomputable section  open scoped Classical  namespace YangMills.Construction  namespace DensityMeans  open MeasureTheory Filter Topology ColdStepAtMirrorFrames Cumulants SetPartition.BlockFamilies
variable {β : Type} [DecidableEq β] in
open OrderedPartitionRecursion in
private theorem eq_sum_cumulants_of_product_rule (μ : Finset β → Finset (Option (Finset β)) → ℝ) (R : Finset (Finset β) → ℝ) (h0 : ∀ I, μ I ∅ = 1) (hR : ∀ I P, μ I (P.image some) = R P) (r n : Finset β → ℝ) (hn : ∀ S, n S = ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), μ I (insert none (P.image some))) (hr : ∀ S, n S = ∑ T ∈ S.powerset, r T * ∑ P ∈ partsFamily (S \ T), R P) (S : Finset β) : r S = ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), partitionCumulant (μ I) (insert none (P.image some)) := by
  let C : Finset β → Finset β → ℝ := fun I W => ∑ A ∈ partsFamily W, partitionCumulant (μ I) (insert none (A.image some)); let d : Finset β → ℝ := fun U => ∑ P ∈ partsFamily U, R P
  refine convolution_unique (fun _ => True) r (fun T => ∑ I ∈ T.powerset, C I (T \ I)) d (by simp only [d, partsFamily_empty, Finset.sum_singleton]; rw [← hR ∅ ∅, Finset.image_empty, h0]) ?_ (S := S) trivial
  · intro U _; simp only [Finset.filter_true]
    refine (hr U).symm.trans ((hn U).trans ?_); rw [sum_convolution U C d]
    refine Finset.sum_congr rfl fun I _ => ?_
    let term (A Q : Finset (Finset β)) := partitionCumulant (μ I) (insert none (A.image some)) * R Q
    refine Eq.trans ?_ ((sum_partition_split (U \ I) term).trans ?_)
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [moment_eq_sum_partitionCumulant_insert (μ I) (h0 I) (z := none) (X := P.image some) (by simp), Finset.powerset_image, Finset.sum_image (Finset.image_injective (Option.some_injective _)).injOn]
      exact Finset.sum_congr rfl fun A _ => by simp only [term, ← Finset.image_sdiff P A (Option.some_injective _), hR]
    · simp only [C, d, term, Finset.sum_mul_sum]
variable {n k : ℕ} (d : Fin n → Fin k → ℝ) in
open OrderedPartitionRecursion in
private theorem mixedPartial_exp_neg {f : (Fin k → ℝ) → ℝ} {τ : Fin k → ℝ} {N : ℕ} (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f τ) (U : Finset (Fin n)) (hU : U.card ≤ N) : mixedPartial d (fun y => Real.exp (-f y)) U τ = Real.exp (-f τ) * ∑ P ∈ partsFamily U, ∏ J ∈ P, -mixedPartial d f J τ := by
  let C (B : Finset (Fin n)) := -mixedPartial d f B τ; let M (I : Finset (Fin n)) := ∑ π : Finpartition I, ∏ B ∈ π.parts, C B; have hm (I) : M I = ∑ P ∈ partsFamily I, ∏ J ∈ P, -mixedPartial d f J τ := sum_finpartition_eq I (fun P => ∏ J ∈ P, C J); have h0 : M ∅ = 1 := (by rw [hm, partsFamily_empty, Finset.sum_singleton, Finset.prod_empty]); rw [← hm]
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · rw [mixedPartial_empty, h0, mul_one]
    let a := U.max' hn; let V := U.erase a; obtain ⟨ha, hav⟩ := (U.max'_mem hn : a ∈ U), (Finset.notMem_erase _ _ : a ∉ V); have he : insert a V = U := Finset.insert_erase ha; have hc : V.card + 1 = U.card := Finset.card_erase_add_one ha; have hg : ContDiffAt ℝ ((V.card + 1 : ℕ) : WithTop ℕ∞) (-f) τ := (hf.of_le (by exact_mod_cast hc.trans_le hU)).neg; change mixedPartial d (fun y => Real.exp ((-f) y)) U τ = _
    rw [← he, (mixedPartial_log_rule d (show ∀ b ∈ V, b < a from fun b hb => U.lt_max'_of_mem_erase_max' hn hb) hg.exp hg (by
      filter_upwards [eventually_differentiableAt hg] with x hx
      rw [fderiv_exp hx, _root_.smul_apply, smul_eq_mul, mul_comm])), moment_eq_sum_partitionCumulant_insert M h0 hav, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hlt := Finset.ssubset_of_subset_of_ssubset (show V \ B ⊆ V from Finset.sdiff_subset) (Finset.erase_ssubset ha)
    have hp : partitionCumulant M (insert a B) = C (insert a B) := partitionCumulant_sum_partitionProducts C (Finset.insert_nonempty a B); have hneg : mixedPartial d (-f) (insert a B) τ = C (insert a B) := (by simp only [C, mixedPartial, iteratedFDeriv_neg_apply, _root_.neg_apply]); simp only [Pi.neg_apply]; rw [ih _ hlt ((Finset.card_lt_card hlt).le.trans hU), hp, hneg]; ring
variable {Ω : Type} [MeasurableSpace Ω] {n k : ℕ} in
def paramDerivAlongSubset (G : (Fin k → ℝ) → Ω → ℝ) (x : Fin k → ℝ) (d : Fin n → Fin k → ℝ) (I : Finset (Fin n)) : Ω → ℝ := paramIteratedDeriv G (fun i => d (I.orderEmbOfFin rfl i)) x
/-- The tilted mean with numerator measure ν and denominator measure μ. -/ def mixedDensityMean {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) (Z H : Ω → ℝ) : ℝ := (∫ ω, H ω * Z ω ∂ν) / ∫ ω, Z ω ∂μ
/-- Each block containing the marked observable uses the numerator measure. -/ def mixedDensityMoment {Ω α : Type} [MeasurableSpace Ω] [DecidableEq α] (μ ν : Measure Ω) (Z : Ω → ℝ) (F : Option α → Ω → ℝ) (S : Finset (Option α)) : ℝ := mixedDensityMean μ (if none ∈ S then ν else μ) Z (blockProd F S)
end DensityMeans  namespace TiltedMeans.GibbsCalculus  open MeasureTheory Filter Topology ColdStepAtMirrorFrames Cumulants ColdStepAtMirrorFrames GibbsMeanDerivatives DensityMeans Cumulants.OrderedPartitionRecursion  open SetPartition.BlockFamilies (partsFamily sum_finpartition_eq)
private theorem dominated_ac {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} (hν : ν ≪ μ) {k n : ℕ} {B : Set (Fin k → ℝ)} {K : ℝ} {G : (Fin k → ℝ) → Ω → ℝ} (h : IsDominatedSmoothFamily μ n B K G) : IsDominatedSmoothFamily ν n B K G := ⟨fun x hx => (h.aestronglyMeasurable x hx).mono_ac hν, hν.ae_le h.contDiffOn, hν.ae_le h.norm_iteratedFDeriv_le⟩
def rootedTiltEntries {Ω : Type} {n k : ℕ} (A H : (Fin k → ℝ) → Ω → ℝ) (x : Fin k → ℝ) (d : Fin n → Fin k → ℝ) (I : Finset (Fin n)) : Option (Finset (Fin n)) → Ω → ℝ
  | none => paramDerivAlongSubset H x d I
  | some J => fun ω => -paramDerivAlongSubset A x d J ω
/-- Derivatives of a quotient with a marked observable integrated against a possibly different measure. -/ theorem tiltedMeanDerivative_rooted {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≪ μ) {n k : ℕ} {B : Set (Fin k → ℝ)} (hB : IsOpen B) {x : Fin k → ℝ} (hx : x ∈ B) (d : Fin n → Fin k → ℝ) {KA KH : ℝ} {A H : (Fin k → ℝ) → Ω → ℝ} (hA : IsDominatedSmoothFamily μ n B KA A) (hH : IsDominatedSmoothFamily μ n B KH H) : ContDiffAt ℝ n (fun y => tiltedMean ν μ (A y) (H y)) x ∧ iteratedFDeriv ℝ n (fun y => tiltedMean ν μ (A y) (H y)) x d = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, ∑ π : Finpartition (Finset.univ \ I), partitionCumulant (mixedDensityMoment μ ν (fun ω => Real.exp (-A x ω)) (rootedTiltEntries A H x d I)) (insert none (π.parts.image some)) := by
  obtain ⟨K', hZ⟩ := dominated_exp_neg hB hA; let Z := fun τ ω => Real.exp (-A τ ω); have hZBound {ξ : Measure Ω} (hac : ξ ≪ μ) : MemLp (Z x) ⊤ ξ := memLp_top_of_bound ((hZ.aestronglyMeasurable x hx).mono_ac hac) K' (by filter_upwards [hac.ae_le hZ.norm_iteratedFDeriv_le] with ω hω; simpa [Z, norm_iteratedFDeriv_zero] using hω 0 (Nat.zero_le n) x hx); have hZpos : 0 < ∫ ω, Real.exp (-A x ω) ∂μ := (by have : NeZero μ := ⟨hμ⟩; exact integral_exp_pos ((hZBound Measure.AbsolutelyContinuous.rfl).integrable le_top)); have hG := dominated_ac hν hH; obtain ⟨K'', hGZ⟩ := dominated_mul hB hG (dominated_ac hν hZ); obtain ⟨hNs, hNd⟩ := contDiffOn_integral_of_integrable_bound ν hB (fun _ => K'') (integrable_const K'') n ℝ (fun τ ω => H τ ω * Z τ ω) hGZ.aestronglyMeasurable hGZ.contDiffOn hGZ.norm_iteratedFDeriv_le
  obtain ⟨hDs, hDd⟩ := contDiffOn_integral_of_integrable_bound μ hB (fun _ => K') (integrable_const K') n ℝ
    Z hZ.aestronglyMeasurable hZ.contDiffOn hZ.norm_iteratedFDeriv_le
  let D : (Fin k → ℝ) → ℝ := fun τ => ∫ ω, Z τ ω ∂μ; let N : (Fin k → ℝ) → ℝ := fun τ => ∫ ω, H τ ω * Z τ ω ∂ν; let r : (Fin k → ℝ) → ℝ := fun τ => mixedDensityMean μ ν (Z τ) (H τ); have hD0 : 0 < D x := hZpos; have hDa : ContDiffAt ℝ (n : WithTop ℕ∞) D x := hDs.contDiffAt (hB.mem_nhds hx); have hra : ContDiffAt ℝ (n : WithTop ℕ∞) r x := (hNs.contDiffAt (hB.mem_nhds hx) : ContDiffAt ℝ (n : WithTop ℕ∞) N x).div hDa hD0.ne'; refine ⟨hra, ?_⟩; have hcast (S : Finset (Fin n)) : (S.card : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := (by exact_mod_cast card_finset_fin_le S); let g : Finset (Fin n) → Ω → ℝ := fun I => paramDerivAlongSubset H x d I; let L : Finset (Fin n) → Ω → ℝ := fun J ω => -paramDerivAlongSubset A x d J ω; have hN (S : Finset (Fin n)) : mixedPartial d N S x = ∫ ω, mixedPartial d (fun τ => H τ ω * Z τ ω) S x ∂ν := (hNd x hx S.card (card_finset_fin_le S) fun j => d (S.orderEmbOfFin rfl j)).2; have hD (S : Finset (Fin n)) : mixedPartial d D S x = ∫ ω, mixedPartial d (fun τ => Z τ ω) S x ∂μ := (hDd x hx S.card (card_finset_fin_le S) fun j => d (S.orderEmbOfFin rfl j)).2; have hGa : ∀ᵐ ω ∂ν, ContDiffAt ℝ (n : WithTop ℕ∞) (fun τ => H τ ω) x := Filter.Eventually.mono hG.contDiffOn fun ω hω => hω.contDiffAt (hB.mem_nhds hx); have hZa : ∀ᵐ ω ∂μ, ContDiffAt ℝ (n : WithTop ℕ∞) (fun τ => Z τ ω) x := Filter.Eventually.mono hZ.contDiffOn fun ω hω => hω.contDiffAt (hB.mem_nhds hx); have hZf : ∀ᵐ ω ∂μ, ∀ U : Finset (Fin n), mixedPartial d (fun τ => Z τ ω) U x = Z x ω * ∑ P ∈ partsFamily U, ∏ J ∈ P, L J ω := (by filter_upwards [hA.contDiffOn] with ω ha U using mixedPartial_exp_neg d (ha.contDiffAt (hB.mem_nhds hx)) U (card_finset_fin_le U)); have hLint {ξ : Measure Ω} [IsFiniteMeasure ξ] (hac : ξ ≪ μ) (P : Finset (Finset (Fin n))) : MemLp (fun ω => (∏ J ∈ P, L J ω) * Z x ω) ⊤ ξ := by have hL : ∀ J ∈ P, MemLp (L J) ⊤ ξ := fun J _ => (memLp_top_paramIteratedDeriv hB (dominated_ac hac hA) hx (card_finset_fin_le J) (fun j => d (J.orderEmbOfFin rfl j))).neg; exact (show MemLp (fun ω => ∏ J ∈ P, L J ω) ⊤ ξ by simpa using MemLp.fun_prod (p := fun _ => ⊤) hL).fun_mul (hZBound hac)
  have hQint (I : Finset (Fin n)) (P : Finset (Finset (Fin n))) : Integrable (fun ω => g I ω * ((∏ J ∈ P, L J ω) * Z x ω)) ν := by exact ((show MemLp (g I) ⊤ ν from memLp_top_paramIteratedDeriv hB hG hx (card_finset_fin_le I) _).fun_mul (r := ⊤) (hLint hν P)).integrable le_top
  have hN2 (S : Finset (Fin n)) : mixedPartial d N S x =
      ∑ I ∈ S.powerset, ∑ P ∈ partsFamily (S \ I), ∫ ω, g I ω * ((∏ J ∈ P, L J ω) * Z x ω) ∂ν := by
    rw [hN S]
    refine Eq.trans ?_ ((integral_finsetSum S.powerset fun I _ =>
      integrable_finsetSum (partsFamily (S \ I)) fun P _ => hQint I P).trans
      (Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun P _ => hQint I P))
    refine integral_congr_ae ?_; filter_upwards [hGa, hν.ae_le hZa, hν.ae_le hZf] with ω hg hz hf; rw [mixedPartial_mul d S _ _ x (hg.of_le (hcast S)) (hz.of_le (hcast S))]
    refine Finset.sum_congr rfl fun I _ => ?_; rw [hf (S \ I), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => congrArg (g I ω * ·) (mul_comm _ _)
  have hD2 (U : Finset (Fin n)) : mixedPartial d D U x = ∑ P ∈ partsFamily U, ∫ ω, (∏ J ∈ P, L J ω) * Z x ω ∂μ := (by rw [hD U, ← integral_finsetSum (partsFamily U) fun P _ => (hLint Measure.AbsolutelyContinuous.rfl P).integrable le_top]; refine integral_congr_ae ?_; filter_upwards [hZf] with ω hf; rw [hf U, mul_comm, Finset.sum_mul]); let μI : Finset (Fin n) → Finset (Option (Finset (Fin n))) → ℝ := fun I => mixedDensityMoment μ ν (Z x) (rootedTiltEntries A H x d I); let R : Finset (Finset (Fin n)) → ℝ := fun P => mixedDensityMean μ μ (Z x) (fun ω => ∏ J ∈ P, L J ω); have hm1 (I) : μI I ∅ = 1 := (by simp [μI, mixedDensityMoment, mixedDensityMean, blockProd]; exact hZpos.ne'); have hR (I) (P) : μI I (P.image some) = R P := (by simp [μI, R, mixedDensityMoment, mixedDensityMean, blockProd, Finset.prod_image (Option.some_injective _).injOn]; rfl); have hq (I) (P) : μI I (insert none (P.image some)) = (∫ ω, g I ω * ((∏ J ∈ P, L J ω) * Z x ω) ∂ν) / D x := (by simp [μI, mixedDensityMoment, mixedDensityMean, blockProd, Finset.prod_image (Option.some_injective _).injOn, mul_assoc]; rfl); have hev : N =ᶠ[𝓝 x] fun x => r x * D x := by filter_upwards [hDa.continuousAt.eventually_ne hD0.ne'] with x hx using (div_mul_cancel₀ (N x) hx).symm
  have hfin := eq_sum_cumulants_of_product_rule μI R hm1 hR (fun T => mixedPartial d r T x) (fun S => mixedPartial d N S x / D x) (fun S => by simp only [hN2 S, Finset.sum_div, hq])
    (by
      intro S; rw [mixedPartial_congr d hev, mixedPartial_mul d S _ _ x (hra.of_le (hcast S)) (hDa.of_le (hcast S)), Finset.sum_div]; refine Finset.sum_congr rfl fun T _ => ?_
      rw [mul_div_assoc, hD2 (S \ T), Finset.sum_div] <;> rfl)
    Finset.univ
  rw [iteratedFDeriv_eq_mixedPartial_univ (d := d)]
  exact hfin.trans (Finset.sum_congr rfl fun I _ => (sum_finpartition_eq (Finset.univ \ I) (fun P => partitionCumulant (μI I) (insert none (P.image some)))).symm)
end TiltedMeans.GibbsCalculus  end YangMills.Construction  namespace YangMills.Construction.TiltedMeans.GibbsCalculus  open MeasureTheory Finset Cumulants ColdStepAtMirrorFrames DensityMeans Cumulants.OrderedPartitionRecursion  open SetPartition.BlockFamilies (partsFamily_empty sum_finpartition_eq)  variable {Ω α : Type} [MeasurableSpace Ω] [DecidableEq α] {μ ν : Measure Ω}
-- Move the change of measure to the marked entry. Only the block
-- containing that entry uses the numerator measure.
def mark (R : Ω → ℝ) (G : Option α → Ω → ℝ) (i : Option α) : Ω → ℝ := if i = none then R * G i else G i
private theorem cumulant_mark {R A : Ω → ℝ} (hR : ∀ g, tiltedMean ν μ A g = gibbsMean μ A (R * g)) (G : Option α → Ω → ℝ) (S : Finset (Option α)) : partitionCumulant (mixedDensityMoment μ ν (fun ω => Real.exp (-A ω)) G) S = jointCumulant (gibbsMean μ A) S (mark R G) := by
  refine Eq.trans (b := partitionCumulant (fun J => gibbsMean μ A (blockProd (mark R G) J)) S)
    ?_ (sum_finpartition_eq S (fun P => cumulantWeight P.card * ∏ J ∈ P, gibbsMean μ A (blockProd (mark R G) J))).symm
  apply congrArg (fun m => partitionCumulant m S); funext J
  have e : blockProd (mark R G) J = (if none ∈ J then R else 1) * blockProd G J := funext fun ω => by
    have t (i) : mark R G i ω = (if i = none then R ω else 1) * G i ω := by cases i <;> simp [mark]
    simp only [blockProd, Pi.mul_apply, t, prod_mul_distrib]; rw [Finset.prod_ite_eq' J none (fun _ => R ω)]
    split <;> rfl
  rw [mixedDensityMoment, e]; by_cases h : none ∈ J
  · { rw [if_pos h, if_pos h]; exact hR _ }; · { rw [if_neg h, if_neg h, one_mul]; rfl }
variable {k : ℕ}
abbrev slotBasis (i : Fin k) : Fin k → ℝ := Pi.single i 1
omit [MeasurableSpace Ω] in
theorem paramDeriv_univ (G : (Fin k → ℝ) → Ω → ℝ) : paramDerivAlongSubset G 0 slotBasis univ = paramIteratedDeriv G slotBasis 0 := by
  have eq {j : ℕ} (hj : (univ : Finset (Fin k)).card = j) : paramDerivAlongSubset G 0 slotBasis univ = paramIteratedDeriv G (fun i => slotBasis (univ.orderEmbOfFin hj i)) 0 := by subst j; rfl
  rw [eq (card_fin k), ← orderEmbOfFin_unique (card_fin k) (f := id) (by simp) strictMono_id] <;> rfl
def rootedCost (k : ℕ) : ℝ := ∑ I ∈ (univ : Finset (Fin k)).powerset.erase univ, ∑ _π : Finpartition (univ \ I), (1 : ℝ)
def slotCount : ℝ := ∑ k ∈ range 4, rootedCost k
-- The term with all indices at the root is exactly the mean of the
-- observable derivative. Every remaining term has a nonempty partition.
theorem abs_tiltedMean_error [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hac : ν ≪ μ) {B : Set (Fin k → ℝ)} (hB : IsOpen B) (h0 : (0 : Fin k → ℝ) ∈ B) {A H : (Fin k → ℝ) → Ω → ℝ} {K : ℝ} (hA : IsDominatedSmoothFamily μ k B K A) (hH : IsDominatedSmoothFamily μ k B K H) {R : Ω → ℝ} (hR : ∀ g, tiltedMean ν μ (A 0) g = gibbsMean μ (A 0) (R * g)) (hk : k ≤ 3) {b : ℝ} (hb : 0 ≤ b) (h : ∀ I : Finset (Fin k), I ≠ univ → ∀ π : Finpartition (univ \ I), |jointCumulant (gibbsMean μ (A 0)) (insert none (π.parts.image some)) (mark R (rootedTiltEntries A H 0 slotBasis I))| ≤ b) : |iteratedFDeriv ℝ k (fun t => tiltedMean ν μ (A t) (H t)) 0 slotBasis - tiltedMean ν μ (A 0) (paramIteratedDeriv H slotBasis 0)| ≤ slotCount * b := by
  let S := (univ : Finset (Fin k)).powerset; have hu : (univ : Finset (Fin k)) ∈ S := mem_powerset.mpr (Subset.refl _); let term (I : Finset (Fin k)) (P : Finset (Finset (Fin k))) := jointCumulant (gibbsMean μ (A 0)) (insert none (P.image some)) (mark R (rootedTiltEntries A H 0 slotBasis I))
  have top : (∑ π : Finpartition ((univ : Finset (Fin k)) \ univ), term univ π.parts) =
      tiltedMean ν μ (A 0) (paramIteratedDeriv H slotBasis 0) := by
    rw [sum_finpartition_eq _ (term univ), show (univ : Finset (Fin k)) \ univ = ∅ by simp, partsFamily_empty, sum_singleton]
    unfold term; rw [image_empty]; change jointCumulant _ {none} _ = _; rw [ScaledMeanBounds.jointCumulant_singleton, hR]; change gibbsMean μ (A 0) (R * paramDerivAlongSubset H 0 slotBasis univ) = _; rw [paramDeriv_univ]
  have ec := (tiltedMeanDerivative_rooted μ ν hμ hac hB h0 slotBasis hA hH).2; simp_rw [cumulant_mark hR] at ec
  rw [ec]; change |(∑ I ∈ S, ∑ π : Finpartition (univ \ I), term I π.parts) - _| ≤ _
  rw [← sum_erase_add _ _ hu, top, add_sub_cancel_right]; have hc : rootedCost k ≤ slotCount := single_le_sum (f := rootedCost) (fun i _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one) (mem_range.mpr (by omega : k < 4)); refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hb)); unfold rootedCost; rw [sum_mul]; exact sum_le_sum fun I hI => (Finset.abs_sum_le_sum_abs _ _).trans (by rw [sum_mul]; exact sum_le_sum fun π _ => (h I (mem_erase.mp hI).1 π).trans_eq (one_mul _).symm)
end YangMills.Construction.TiltedMeans.GibbsCalculus  namespace YangMills.Construction.TiltedMeans.GibbsCalculus  open MeasureTheory Filter Topology Set ColdStepAtMirrorFrames GibbsMeanDerivatives  variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ} {μ : Measure Ω} {B : Set (Fin k → ℝ)}
theorem dominated_mono {j m : ℕ} {K : ℝ} {G : (Fin k → ℝ) → Ω → ℝ} (h : IsDominatedSmoothFamily μ j B K G) (hjm : m ≤ j) : IsDominatedSmoothFamily μ m B K G where
  aestronglyMeasurable := h.aestronglyMeasurable
  contDiffOn := h.contDiffOn.mono fun _ hω => hω.of_le (by exact_mod_cast hjm)
  norm_iteratedFDeriv_le := h.norm_iteratedFDeriv_le.mono fun _ hω l hl => hω l (hl.trans hjm)
end YangMills.Construction.TiltedMeans.GibbsCalculus  end  section  open MeasureTheory  namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean  open BlockAverages ColdStepAtMirrorFrames Cumulants  variable {F : BlockFrame}
noncomputable def slotParamDeriv {Ω : Type} {k j : ℕ} (G : (Fin k → ℝ) → Ω → ℝ) (ι : Fin j → Fin k) : Ω → ℝ := paramIteratedDeriv G (fun l => Pi.single (ι l) 1) 0
end YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean  end  open YangMills.Construction.BlockAverages hiding bondSpread  open YangMills.Construction.ColdStepAtMirrorFrames MeasureTheory Topology
