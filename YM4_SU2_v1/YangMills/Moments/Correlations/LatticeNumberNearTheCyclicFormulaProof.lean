import YangMills.Flow.TorusHodgeIdentityProof
import YangMills.Foundations.Analysis.FiniteCellQuadrature
import YangMills.Moments.Correlations.MeansOfFormsAtAWeight
namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses PeriodicLattice.ShortDistanceTwoPoint PeriodicLattice.VectorClasses
open scoped Classical
section
variable {A : Type} [CommRing A]
private noncomputable def plaquetteCurlAt (B : (Fin 4 → A) → Fin 4 → ℝ) (x : Fin 4 → A) (a b : Fin 4) : ℝ :=
  B x a + B (x + unitVector a) b - B (x + unitVector b) a - B x b
private noncomputable def greenPlaquettePotential (g : (Fin 4 → A) → ℝ) (y : Fin 4 → A) (c d : Fin 4) : (Fin 4 → A) → Fin 4 → ℝ :=
  fun x μ => (if μ = d then g (x - y - unitVector c) - g (x - y) else 0) -
    (if μ = c then g (x - y - unitVector d) - g (x - y) else 0)

private theorem plaquetteCurlAt_greenPlaquettePotential (g : (Fin 4 → A) → ℝ)
    (y x : Fin 4 → A) (q r : CyclicFormula.OrderedDirectionPair) : plaquetteCurlAt
    (greenPlaquettePotential g y q.1.1 q.1.2) x r.1.1 r.1.2 = planePairEntry (secondDiffMatrix g (x - y)) r q := by
  obtain ⟨⟨a, b⟩, -⟩ := r
  obtain ⟨⟨c, d⟩, -⟩ := q
  simp only [plaquetteCurlAt, greenPlaquettePotential, planePairEntry, secondDiffMatrix,
    FourDimKernel.mixedSecondDiff, forwardDiff, backwardDiff, add_sub_right_comm x]
  generalize x - y = w
  split_ifs <;> ring
private theorem discreteLaplacian_eq_sum {E : Type} [CommRing E] (f : (Fin 4 → A) → E) (z : Fin 4 → A) :
    discreteLaplacian f z = ∑ ν, (2 * f z - f (z + unitVector ν) - f (z - unitVector ν)) := by
  simp only [discreteLaplacian, backwardDiff, forwardDiff, Pi.neg_apply, Finset.sum_apply,
    sub_add_cancel, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ => by ring
private theorem codiff_plaquetteCurlAt (B : (Fin 4 → A) → Fin 4 → ℝ) (x : Fin 4 → A) (μ : Fin 4) :
    ∑ ν, (plaquetteCurlAt B x μ ν - plaquetteCurlAt B (x - unitVector ν) μ ν) =
    ∑ ν, (2 * B x μ - B (x + unitVector ν) μ - B (x - unitVector ν) μ) + (∑ ν,
    (B (x + unitVector μ) ν - B (x + unitVector μ - unitVector ν) ν) - ∑ ν, (B x ν - B (x - unitVector ν) ν)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [plaquetteCurlAt, sub_add_eq_add_sub x, add_sub_cancel_right]; ring
private theorem divergence_greenPlaquettePotential (g : (Fin 4 → A) → ℝ) (y : Fin 4 → A) (c d : Fin 4) (x : Fin 4 → A) :
    ∑ ν, (greenPlaquettePotential g y c d x ν - greenPlaquettePotential g y c d (x - unitVector ν) ν) = 0 := by
  simp only [greenPlaquettePotential, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : x - unitVector d - y - unitVector c = x - unitVector c - y - unitVector d := by abel
  have e2 : x - unitVector d - y = x - y - unitVector d := by abel
  rw [e1, e2, (show x - unitVector c - y = x - y - unitVector c from by abel)]; ring
/-- The Green potential is divergence free and built out of translations,
so applying the curl Laplacian amounts to applying the scalar Laplacian to g. -/
private theorem codiff_curl_greenPlaquettePotential (g : (Fin 4 → A) → ℝ) (y : Fin 4 → A) (c d : Fin 4)
    (x : Fin 4 → A) (μ : Fin 4) : ∑ ν, (plaquetteCurlAt (greenPlaquettePotential g y c d) x μ ν -
    plaquetteCurlAt (greenPlaquettePotential g y c d) (x - unitVector ν) μ ν) =
    greenPlaquettePotential (discreteLaplacian g) y c d x μ := by
  rw [codiff_plaquetteCurlAt, divergence_greenPlaquettePotential, divergence_greenPlaquettePotential,
    sub_zero, add_zero]
  have hp (u v : Fin 4 → A) : x + u - y - v = x - y - v + u := by abel
  have hm (u v : Fin 4 → A) : x - u - y - v = x - y - v - u := by abel
  have hp₀ := fun u => hp u 0; have hm₀ := fun u => hm u 0
  simp only [sub_zero] at hp₀ hm₀; simp only [greenPlaquettePotential, hp, hm]
  split_ifs <;>
    simp only [discreteLaplacian_eq_sum, mul_sub, hp₀, hm₀, Finset.sum_sub_distrib] <;> ring1

/-- On the torus the adjoint of a forward difference is a reindexing of a finite sum. -/
private theorem curl_pairing [Fintype A] (F B : (Fin 4 → A) → Fin 4 → ℝ) :
    ∑ x, ∑ r : CyclicFormula.OrderedDirectionPair, plaquetteCurlAt F x r.1.1 r.1.2 * plaquetteCurlAt B x r.1.1 r.1.2 =
    ∑ x, ∑ μ, B x μ * ∑ ν, (plaquetteCurlAt F x μ ν - plaquetteCurlAt F (x - unitVector ν) μ ν) := by
  let D (a b : Fin 4) := ∑ x, B x a * (plaquetteCurlAt F x a b - plaquetteCurlAt F (x - unitVector b) a b)
  have hD (a b) : D a b = ∑ x, plaquetteCurlAt F x a b * (B x a - B (x + unitVector b) a) := by
    simp only [D, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) ?_
    refine Fintype.sum_equiv (Equiv.subRight (unitVector b : Fin 4 → A)) _ _ fun x => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, mul_comm]
  have hP (a b) : ∑ x, plaquetteCurlAt F x a b * plaquetteCurlAt B x a b = D a b + D b a := by
    rw [hD, hD, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    unfold plaquetteCurlAt; ring
  have hd (a) : D a a = 0 := by simp [D, plaquetteCurlAt]
  have rhs : ∑ x, ∑ μ, B x μ * ∑ ν,
      (plaquetteCurlAt F x μ ν - plaquetteCurlAt F (x - unitVector ν) μ ν) = ∑ μ, ∑ ν, D μ ν := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [rhs, Finset.sum_comm]; simp only [hP]
  rw [RegionSequence.TorusHodge.sum_ordered_pairs]; simp only [Fin.sum_univ_four, hd]; ring

private theorem curl_pairing_green [Fintype A] [DecidableEq A] (g : (Fin 4 → A) → ℝ) (y : Fin 4 → A)
    (c d : Fin 4) (κ : ℝ) (hL : ∀ z, discreteLaplacian g z = (if z = 0 then 1 else 0) - κ)
    (B : (Fin 4 → A) → Fin 4 → ℝ) : ∑ x, ∑ r : CyclicFormula.OrderedDirectionPair,
      plaquetteCurlAt (greenPlaquettePotential g y c d) x r.1.1 r.1.2 * plaquetteCurlAt B x r.1.1 r.1.2 =
    plaquetteCurlAt B y c d := by
  have hsub (x v : Fin 4 → A) : x - y - v = 0 ↔ x = y + v := by rw [sub_sub, sub_eq_zero]
  have hzero (x : Fin 4 → A) : x - y = 0 ↔ x = y := sub_eq_zero
  rw [curl_pairing]; simp_rw [codiff_curl_greenPlaquettePotential]
  simp only [greenPlaquettePotential, hL, sub_sub_sub_cancel_right, hsub, hzero, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold plaquetteCurlAt; ring
end

variable {n : ℕ}
private noncomputable def realGreen (n : ℕ) (x : Fin 4 → ZMod n) : ℝ := (latticeGreenFunction n x).re
private theorem greenOnVectors_re (N : Fin 4 → ℤ) : (greenOnVectors n N).re = realGreen n (zmodClass n N) := rfl
private theorem zmodClass_add_int (N M : Fin 4 → ℤ) :
    zmodClass n (N + M) = zmodClass n N + zmodClass n M := siteOfInt_add (n := n) N M
private theorem zmodClass_sub_int (N M : Fin 4 → ℤ) :
    zmodClass n (N - M) = zmodClass n N - zmodClass n M := by apply SlopeCoefficient.Pullback.siteOfInt_sub
private theorem zmodClass_unitVector (μ : Fin 4) : zmodClass n (unitVector μ) = unitVector μ :=
  FrameTorusAction.siteOfInt_single (m := n) μ
private theorem discreteLaplacian_realGreen [NeZero n] (hL : DiscreteLaplacianOfGreen n) (z : Fin 4 → ZMod n) :
    discreteLaplacian (realGreen n) z = (if z = 0 then 1 else 0) - ((n : ℝ) ^ 4)⁻¹ := by
  obtain ⟨N, rfl⟩ : ∃ N, zmodClass n N = z := ⟨residueLift z, zmodClass_residueLift z⟩
  have h := congrArg Complex.re (congrFun hL N); rw [discreteLaplacian_eq_sum, Complex.re_sum] at h
  rw [discreteLaplacian_eq_sum]
  have h0 : zmodClass n (0 : Fin 4 → ℤ) = 0 := funext fun μ => by simp [zmodClass]
  have hc : (((n : ℂ) ^ 4)⁻¹).re = ((n : ℝ) ^ 4)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
  simpa only [two_mul, Complex.add_re, Complex.sub_re, greenOnVectors_re, zmodClass_add_int, zmodClass_sub_int,
    zmodClass_unitVector, deltaAtZeroClass, h0, Complex.ofReal_re, hc, FourVector.propIndicator] using h
private theorem sum_orientedPlaquette [NeZero n] (f : OrientedPlaquette n → ℝ) :
    ∑ q, f q = ∑ x : Fin 4 → ZMod n, ∑ r : CyclicFormula.OrderedDirectionPair, f ⟨(x, r.1), r.2⟩ := by
  let e := Equiv.subtypeProdEquivSigmaSubtype (fun (_ : Fin 4 → ZMod n) (r : Fin 4 × Fin 4) => r.1 < r.2)
  exact (e.symm.sum_comp f).symm.trans (Fintype.sum_sigma (fun a => f (e.symm a)))
private def projectPlaquette {m : ℕ} (P : IntPlaquette) : OrientedPlaquette m :=
  ⟨(fun a => (P.1 a : ZMod m), P.2.1), P.2.2⟩

theorem torusCurvatureProjection_eq_curl_green : torusCurvatureProjectionGreenStatement := by
  intro n _ hn p p' P P' hP hP'; obtain ⟨-, -, hL⟩ := FourierFactsAndGreenIdentities.holds n hn
  -- Use projected lifts from the outset, so both curls have the same direction indices.
  have proj (Q : IntPlaquette) (q : OrientedPlaquette n) (h : IsLift Q q) : projectPlaquette Q = q :=
    Subtype.ext (Prod.ext (funext h.1) h.2)
  rw [← proj P p hP, ← proj P' p' hP']
  let y := zmodClass n P'.1; let B := greenPlaquettePotential (realGreen n) y P'.2.1.1 P'.2.1.2
  let Bf : TorusBond n → ℝ := fun b => B b.1 b.2
  have hproj : (curvatureSubspace n).starProjection
      (EuclideanSpace.single (projectPlaquette P') (1 : ℝ)) = curlVec Bf := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (curlVec_mem Bf) fun w hw => ?_
    change ∃ A, curlVec A = w at hw; obtain ⟨A, rfl⟩ := hw
    have hpair : inner ℝ (curlVec Bf) (curlVec A) = ∑ q : OrientedPlaquette n, curl Bf q.1 * curl A q.1 := by
      simp [PiLp.inner_apply, curlVec, mul_comm]
    rw [inner_sub_left, EuclideanSpace.inner_single_left, hpair, sum_orientedPlaquette]
    simp only [map_one, one_mul, sub_eq_zero]
    exact (curl_pairing_green (realGreen n) y P'.2.1.1 P'.2.1.2 _ (discreteLaplacian_realGreen hL)
      (fun x μ => A (x, μ))).symm
  rw [torusCurvatureProjection, hproj, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]; change plaquetteCurlAt B (zmodClass n P.1) P.2.1.1 P.2.1.2 = _
  rw [plaquetteCurlAt_greenPlaquettePotential (realGreen n) y (zmodClass n P.1) P'.2 P.2]
  refine congrArg (fun M => planePairEntry M P.2 P'.2) ?_; funext ν ν'
  simp only [secondDiffMatrix, FourDimKernel.mixedSecondDiff, forwardDiff,
    backwardDiff, greenOnVectors_re, zmodClass_add_int, zmodClass_sub_int, zmodClass_unitVector, y]
end YangMills.Construction.MomentLaw
noncomputable section
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses LevelTestFunctions
open YangMills.Construction.CyclicFormula YangMills.Construction.TestFunctions
private theorem exteriorSquareMap_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    exteriorSquareMap (A * B) = exteriorSquareMap A * exteriorSquareMap B := by
  ext p q; rw [Matrix.mul_apply, RegionSequence.TorusHodge.sum_ordered_pairs]
  simp only [exteriorSquareMap, Matrix.mul_apply, Fin.sum_univ_four]; ring
private theorem exteriorSquareMap_listProd : ∀ (m : ℕ) (f : Fin (m + 1) → Matrix (Fin 4) (Fin 4) ℝ),
    exteriorSquareMap (List.ofFn f).prod = (List.ofFn fun c => exteriorSquareMap (f c)).prod := fun m => by
  induction m with
  | zero => intro f; simp [List.ofFn_succ]
  | succ m ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, exteriorSquareMap_mul, ih,
      List.ofFn_succ (f := fun c => exteriorSquareMap (f c)), List.prod_cons]
private theorem cycleKernel_eq_sum {k : ℕ} [NeZero k] (σ : Equiv.Perm (Fin k)) (x : Fin k → EuclideanFourSpace) :
    cycleKernel σ x = ∑ α : Fin k → OrderedDirectionPair,
      ∏ c : Fin k, linkKernel (α (σ c)) (α (σ (c + 1))) (x (σ c) - x (σ (c + 1))) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [cycleKernel, exteriorSquareTrace, exteriorSquareMap_listProd, MomentLaw.trace_list_ofFn_prod,
      Finset.mul_sum, ← (σ.symm.arrowCongr (Equiv.refl OrderedDirectionPair)).sum_comp]
    refine Fintype.sum_congr _ _ fun α => ?_; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => by simp [linkKernel, radialWeight, Equiv.arrowCongr]
private def roundingCell {k : ℕ} (e : ℝ) (x : Fin k → EuclideanFourSpace) : Fin k → Fin 4 → ℤ :=
  fun i a => ⌊x i a / e + 1 / 2⌋
private theorem measurable_roundingCell {k : ℕ} (e : ℝ) : Measurable (roundingCell (k := k) e) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => ?_
  have hx : Measurable fun x : Fin k → EuclideanFourSpace => x i a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp (measurable_pi_apply i)
  exact Int.measurable_floor.comp ((hx.div_const e).add_const _)
private def roundingCube (e : ℝ) (w : Fin 4 → ℤ) : Set EuclideanFourSpace := {y | ∀ a, ⌊y a / e + 1 / 2⌋ = w a}
private theorem volume_roundingCube {e : ℝ} (he : 0 < e) (w : Fin 4 → ℤ) :
    volume (roundingCube e w) = ENNReal.ofReal e ^ 4 := by
  have h : roundingCube e w = (WithLp.ofLp : EuclideanFourSpace → (Fin 4 → ℝ)) ⁻¹'
      Set.pi Set.univ (fun a => Set.Ico ((w a : ℝ) * e - e / 2) ((w a : ℝ) * e + e / 2)) := by
    ext y
    simp only [roundingCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_imp_iff, FiniteCellQuadrature.round_eq_iff he]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun a => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ a, (w a : ℝ) * e + e / 2 - ((w a : ℝ) * e - e / 2) = e := fun a => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private theorem volume_roundingCell_preimage {k : ℕ} {e : ℝ} (he : 0 < e) (z : Fin k → Fin 4 → ℤ) :
    (volume : Measure (Fin k → EuclideanFourSpace)) (roundingCell e ⁻¹' {z}) = ENNReal.ofReal e ^ (4 * k) := by
  have h : roundingCell (k := k) e ⁻¹' {z} = Set.pi Set.univ fun i => roundingCube e (z i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_imp_iff, roundingCube,
      Set.mem_ofPred_eq, roundingCell, funext_iff]
  rw [h, volume_pi, Measure.pi_pi]
  simp only [volume_roundingCube he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [← pow_mul]
private theorem abs_riemannSum_sub_integral_le {k : ℕ} {e : ℝ} (he : 0 < e)
    (F : (Fin k → EuclideanFourSpace) → ℝ) (hF : Integrable F)
    (Box : Finset (Fin k → Fin 4 → ℤ)) (g : (Fin k → Fin 4 → ℤ) → ℝ) {δ : ℝ}
    (hs : ∀ x, F x ≠ 0 → roundingCell e x ∈ Box) (hg : ∀ z ∈ Box, ∀ x, roundingCell e x = z → |g z - F x| ≤ δ) :
    |e ^ (4 * k) * ∑ z ∈ Box, g z - ∫ x, F x| ≤ δ * e ^ (4 * k) * Box.card := by
  refine FiniteCellQuadrature.abs_sum_sub_integral_le hF Box (fun z => roundingCell e ⁻¹' {z}) g
    (by positivity) (fun z => measurable_roundingCell e (measurableSet_singleton z)) ?_ ?_
    (fun x hx => Set.mem_biUnion (hs x hx) rfl) hg
  · intro z; rw [volume_roundingCell_preimage he, ENNReal.ofReal_pow he.le]
  · exact fun _ _ _ _ h => Set.disjoint_left.mpr fun _ hx hx' =>
      h ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx'))
section LinkBounds
variable {k : ℕ} [NeZero k]
private def testProduct (φ : Fin k → EuclideanFourSpace → ℝ) (x : Fin k → EuclideanFourSpace) : ℝ := ∏ i, φ i (x i)
private def cycleKernelProduct (σ : Equiv.Perm (Fin k)) (α : Fin k → OrderedDirectionPair) (x : Fin k →
    EuclideanFourSpace) : ℝ := ∏ c : Fin k, linkKernel (α (σ c)) (α (σ (c + 1))) (x (σ c) - x (σ (c + 1)))
omit [NeZero k] in
private theorem apply_ne_zero_of_testProduct_ne_zero {φ : Fin k → EuclideanFourSpace → ℝ}
    {x : Fin k → EuclideanFourSpace} (h : testProduct φ x ≠ 0) (i : Fin k) : φ i (x i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
private theorem le_norm_link_of_testProduct_ne_zero {R d : ℝ} {φ : Fin k → EuclideanFourSpace → ℝ}
    (hφ : IsSupTestFamily R d φ) (hk : 2 ≤ k) {x : Fin k → EuclideanFourSpace} (h : testProduct φ x ≠ 0)
    (σ : Equiv.Perm (Fin k)) (c : Fin k) : d ≤ ‖x (σ c) - x (σ (c + 1))‖ := by
  have hne : σ c ≠ σ (c + 1) := fun e => MomentLaw.SharedEstimates.fin_ne_add_one hk c (σ.injective e)
  exact (hφ.le_supDist _ _ hne _ (subset_tsupport _ (apply_ne_zero_of_testProduct_ne_zero h _)) _
    (subset_tsupport _ (apply_ne_zero_of_testProduct_ne_zero h _))).trans (supDist_le_norm_sub _ _)
private def siteCube (k b : ℕ) : Finset (Fin k → Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin k => Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(b : ℤ)) (b : ℤ)
private theorem card_siteCube (k b : ℕ) : (siteCube k b).card = (2 * b + 1) ^ (4 * k) := by
  have h : (Finset.Icc (-(b : ℤ)) (b : ℤ)).card = 2 * b + 1 := by simp only [Int.card_Icc]; omega
  simp only [siteCube, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
private theorem mem_siteCube {k b : ℕ} {z : Fin k → Fin 4 → ℤ} :
    z ∈ siteCube k b ↔ ∀ i a, -(b : ℤ) ≤ z i a ∧ z i a ≤ b := by simp [siteCube, Fintype.mem_piFinset]
omit [NeZero k] in
private theorem sum_piFinset_plaquetteBox (b : ℕ) (h : (Fin k → IntPlaquette) → ℝ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin k => plaquetteBox b), h p =
      ∑ z ∈ siteCube k b, ∑ α : Fin k → OrderedDirectionPair, h fun i => (z i, α i) := by
  rw [← Finset.sum_product']
  refine Finset.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin k)
    (fun _ => Fin 4 → ℤ) (fun _ => OrderedDirectionPair)) ?_ (fun _ _ => rfl)
  intro p
  simp only [siteCube, plaquetteBox, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_univ,
    and_true, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
omit [NeZero k] in
private theorem roundingCell_mem_siteCube {e R : ℝ} (he : 0 < e) {b : ℕ} (hb : R / e + 1 ≤ b)
    {x : Fin k → EuclideanFourSpace} (hx : ∀ i a, |x i a| ≤ R) : roundingCell e x ∈ siteCube k b := by
  refine mem_siteCube.mpr fun i a => ?_
  have h1 : |x i a / e| ≤ R / e := by rw [abs_div, abs_of_pos he]; exact div_le_div_of_nonneg_right (hx i a) he.le
  obtain ⟨l, u⟩ := abs_le.mp h1
  simp only [roundingCell, Int.le_floor, Int.floor_le_iff, Int.cast_neg, Int.cast_natCast]
  constructor <;> linarith
end LinkBounds
section LatticeTerms
variable {k : ℕ} [NeZero k]
private def scaledBarycenters (e : ℝ) (p : Fin k → IntPlaquette) : Fin k → EuclideanFourSpace :=
  fun i => e • intBarycenter (p i)

private abbrev Kernel := IntPlaquette → IntPlaquette → ℝ
private def rescaledLink (K : Kernel) (e : ℝ) (P P' : IntPlaquette) : ℝ := (e⁻¹)^4 * K P P'

/-- Only compare the kernels on tuples that contribute to the sample. -/
private def KernelError (K : Kernel) (e δ C : ℝ) (φ : Fin k → EuclideanFourSpace → ℝ) : Prop :=
  ∀ p : Fin k → IntPlaquette, testProduct φ (scaledBarycenters e p) ≠ 0 → ∀ i j,
    let P := p i; let Q := p j
    let v := intBarycenter P - intBarycenter Q
    |K P Q| ≤ 1 ∧ (2 ≤ ‖v‖ → |K P Q - linkKernel P.2 Q.2 v| ≤ C * ((‖v‖^5)⁻¹ + e^4 * δ))

private theorem rescale_error {C d e δ A B w : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (he : 0 < e) (hδ : e ≤ δ) (hw : d ≤ e * w) (h : |A-B| ≤ C * ((w^5)⁻¹ + e^4 * δ)) :
    |(e⁻¹)^4 * A - (e⁻¹)^4 * B| ≤ C * ((d⁻¹)^5 + 1) * δ := by
  have hw0 : 0 < w := pos_of_mul_pos_right (hd.trans_le hw) he.le
  have hinv : w⁻¹ ≤ e * d⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hd, inv_mul_le_iff₀ hw0, mul_comm w]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have hp := pow_le_pow_left₀ (by positivity) hinv 5; rw [inv_pow] at hp
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add hp le_rfl) hC)) (by positivity : (0:ℝ) ≤ (e⁻¹)^4)).trans ?_
  calc
    _ = C * ((d⁻¹)^5 * e + δ) := by field_simp
    _ ≤ C * ((d⁻¹)^5 * δ + δ) := by gcongr
    _ = _ := by ring

private theorem prod_rescaled (K : Kernel) {e : ℝ} (he : 0 < e) (σ : Equiv.Perm (Fin k)) (p : Fin k → IntPlaquette) :
    ∏ c : Fin k, K (p (σ c)) (p (σ (c + 1))) =
      e ^ (4 * k) * ∏ c : Fin k, rescaledLink K e (p (σ c)) (p (σ (c + 1))) := by
  simp only [rescaledLink, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, inv_pow]
  rw [mul_inv_cancel_left₀ (by positivity)]
omit [NeZero k] in
private theorem norm_sub_scaledBarycenter_roundingCell_le {e : ℝ} (he : 0 < e) {x : Fin k → EuclideanFourSpace}
    (i : Fin k) (β : OrderedDirectionPair) : ‖x i - e • intBarycenter (roundingCell e x i, β)‖ ≤ 3 * e := by
  suffices h : ‖x i - e • intBarycenter (roundingCell e x i, β)‖ ≤ 2 * (3 / 2 * e) by linarith
  · refine _root_.YangMills.Construction.TestFunctions.norm_le_two_mul_of_abs_le _ _ fun a => ?_
    have hc := (FiniteCellQuadrature.round_eq_iff he (x i a) (roundingCell e x i a)).mp rfl
    obtain ⟨s, hs, hs', h⟩ := intBarycenter_eq_add (roundingCell e x i, β) a
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h, abs_le]
    constructor <;> linarith [hc.1, hc.2, mul_nonneg he.le hs, mul_le_mul_of_nonneg_left hs' he.le]
omit [NeZero k] in
private theorem weighted_product (a b : Fin k → ℝ) {x y M D e : ℝ}
    (hm : 1 ≤ M) (hd : 0 ≤ D) (he : 0 ≤ e) (hx : |x| ≤ 1) (hxy : |x-y| ≤ k * (3 * e))
    (ha : x ≠ 0 → ∀ i, |a i| ≤ M) (hb : y ≠ 0 → ∀ i, |b i| ≤ M) (hab : x ≠ 0 → y ≠ 0 → ∀ i, |a i - b i| ≤ D * e) :
    |x * ∏ i, a i - y * ∏ i, b i| ≤ (k * M ^ k * (D + 3)) * e := by
  have p {f : Fin k → ℝ} (hf : ∀ i, |f i| ≤ M) : |∏ i, f i| ≤ M ^ k := by
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (f i)) (fun i _ => hf i)
  rw [show (k * M ^ k * (D + 3)) * e = k * M ^ k * (D * e) + k * (3 * e) * M ^ k by ring]
  have small : k * (3 * e) * M ^ k ≤ k * M ^ k * (D * e) + k * (3 * e) * M ^ k := le_add_of_nonneg_left (by positivity)
  by_cases h : x = 0
  · subst x; by_cases h' : y = 0
    · simp [h']; positivity
    simpa [abs_mul] using (mul_le_mul hxy (p (hb h')) (abs_nonneg _) (by positivity)).trans small
  by_cases h' : y = 0
  · subst y; simpa [abs_mul] using (mul_le_mul hxy (p (ha h)) (abs_nonneg _) (by positivity)).trans small
  have hdiff : |(∏ i, a i) - ∏ i, b i| ≤ k * M ^ k * (D * e) := by
    simpa using MomentLaw.SharedEstimates.abs_prod_sub_prod_le Finset.univ a b hm (mul_nonneg hd he)
      (fun i _ => ha h i) (fun i _ => hb h' i) (fun i _ => hab h h' i)
  rw [show x * ∏ i, a i - y * ∏ i, b i = x * ((∏ i, a i) - ∏ i, b i) + (x-y) * ∏ i, b i by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hdiff
  · exact mul_le_mul hxy (p (hb h')) (abs_nonneg _) (by positivity)

private def sampleTerm (K : Kernel) (e : ℝ) (φ : Fin k → EuclideanFourSpace → ℝ) (σ : Equiv.Perm (Fin k)) (p : Fin k →
    IntPlaquette) : ℝ := testProduct φ (scaledBarycenters e p) * ∏ i, rescaledLink K e (p (σ i)) (p (σ (i+1)))

private theorem uniform_cell_bound (hk : 2 ≤ k) {C d : ℝ} (hc : 0 ≤ C) (R : ℝ) (hd : 0 < d) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (K : Kernel) (e δ : ℝ), 0 < e → e ≤ δ → δ ≤ 2 → ∀ φ, IsSupTestFamily (k := k) R d φ →
      KernelError K e δ C φ → ∀ (σ : Equiv.Perm (Fin k)) (p : Fin k → IntPlaquette) (x : Fin k → EuclideanFourSpace),
      (∀ i, ‖scaledBarycenters e p i - x i‖ ≤ 3 * e) →
      |sampleTerm K e φ σ p - testProduct φ x * cycleKernelProduct σ (fun i => (p i).2) x| ≤ E * δ := by
  obtain ⟨M, hm, hl⟩ := link_bounds R hd
  have hm₀ := zero_le_one.trans hm
  let D := C * ((d⁻¹)^5 + 1) + (((d/2)⁻¹)^4 + M) / (d/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨k * (M+2*D)^k * (D + M*6 + 3), by positivity, ?_⟩; intro K e δ he hδ hδ₂ φ hφ hK σ p x hnear
  have hδ₀ := he.trans_le hδ; let y := scaledBarycenters e p
  let v (z : Fin k → EuclideanFourSpace) (i : Fin k) := z (σ i) - z (σ (i+1))
  let a i := rescaledLink K e (p (σ i)) (p (σ (i+1)))
  let b z i := linkKernel (p (σ i)).2 (p (σ (i+1))).2 (v z i)
  have mem (z) (hz : testProduct φ z ≠ 0) (i) : v z i ∈ annulus R d := by
    have hn (j) : ‖z j‖ ≤ 2 * R := _root_.YangMills.Construction.TestFunctions.norm_le_two_mul_of_abs_le _ _
      (hφ.abs_coord_le j _ (subset_tsupport _ (apply_ne_zero_of_testProduct_ne_zero hz j)))
    exact ⟨le_norm_link_of_testProduct_ne_zero hφ hk hz σ i,
      (norm_sub_le ..).trans (by linarith [hn (σ i), hn (σ (i+1))])⟩
  have bound (z) (hz : testProduct φ z ≠ 0) (i) : |b z i| ≤ M := (hl _ _ _ (mem z hz i)).1
  have step (hy : testProduct φ y ≠ 0) (i) : |a i - b y i| ≤ D * δ := by

    obtain ⟨hb,hf⟩ := hK p hy (σ i) (σ (i+1))
    by_cases h : 2 * e ≤ d
    · have hsep := (mem y hy i).1; dsimp only [v, y, scaledBarycenters] at hsep
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos he] at hsep
      have hf' := hf (le_of_mul_le_mul_left (by rw [mul_comm e]; exact h.trans hsep) he)
      dsimp only [a, b, v, y, scaledBarycenters, rescaledLink]; rw [← smul_sub, linkKernel_smul he]
      exact (rescale_error hc hd he hδ hsep hf').trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hδ₀.le)
    have hde : d/2 ≤ e := by linarith
    have ha : |a i| ≤ ((d/2)⁻¹)^4 := by
      rw [show a i = (e⁻¹)^4 * K (p (σ i)) (p (σ (i+1))) from rfl,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (e⁻¹)^4)]
      exact (mul_le_of_le_one_right (by positivity) hb).trans
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hde) 4)
    refine (abs_sub _ _).trans ((add_le_add ha (bound y hy i)).trans ?_)
    refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left (by positivity)) hδ he.le hD)
    exact (div_le_iff₀ he).mp (div_le_div_of_nonneg_left (by positivity) (by positivity) hde)
  have ht : |testProduct φ y - testProduct φ x| ≤ k * (3 * e) := by
    simpa [testProduct] using MomentLaw.SharedEstimates.abs_prod_sub_prod_le
      Finset.univ (fun i => φ i (y i)) (fun i => φ i (x i))
      (M := 1) (δ := 3 * e) le_rfl (by positivity) (fun i _ => hφ.abs_le_one i _) (fun i _ => hφ.abs_le_one i _)
      (fun i _ => (hφ.lipschitz i _ _).trans ((supDist_le_norm_sub _ _).trans (hnear i)))
  have h2 : M ≤ M+2*D := by linarith
  refine weighted_product a (b x) (hm.trans h2) (show 0 ≤ D + M*6 by positivity) hδ₀.le ?_ (ht.trans (by gcongr))
    (fun hy i => ?_) (fun hx i => (bound x hx i).trans h2) (fun hy hx i => ?_)
  · rw [testProduct, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hφ.abs_le_one j _)
  · have h := (step hy i).trans (mul_le_mul_of_nonneg_left hδ₂ hD); rw [mul_comm D] at h
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans (add_le_add (bound y hy i) le_rfl)
  · have hdist : ‖v y i - v x i‖ ≤ 6 * δ := by
      dsimp [v]; rw [sub_sub_sub_comm]
      exact (norm_sub_le ..).trans ((add_le_add (hnear _) (hnear _)).trans (by linarith))
    rw [add_mul, mul_assoc M]
    exact (abs_sub_le _ (b y i) _).trans (add_le_add (step hy i)
      (((hl _ _ _ (mem y hy i)).2 _ (mem x hx i)).trans (mul_le_mul_of_nonneg_left hdist hm₀)))
omit [NeZero k] in
private theorem scaled_card_siteCube_le {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (hT : 1 ≤ T) :
    (T⁻¹) ^ (4 * k) * ((siteCube k (⌈R * T⌉₊ + 2)).card : ℝ) ≤ (2 * R + 7) ^ (4 * k) := by
  rw [card_siteCube, Nat.cast_pow, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 : ((⌈R * T⌉₊ : ℕ) : ℝ) < R * T + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [inv_mul_le_iff₀ (by positivity)]; push_cast; nlinarith
end LatticeTerms
section Approximation
variable {k : ℕ} [NeZero k]
private def orderLatticeSum (K : Kernel) (L s b : ℕ) (φ : Fin k → EuclideanFourSpace → ℝ) (σ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ p ∈ Fintype.piFinset (fun _ : Fin k => plaquetteBox b),
    (∏ i, scaledWeight L s (φ i) (p i)) * ∏ c : Fin k, K (p (σ c)) (p (σ (c + 1)))
private def orderIntegral (φ : Fin k → EuclideanFourSpace → ℝ) (σ : Equiv.Perm (Fin k)) : ℝ :=
  ∫ x : Fin k → EuclideanFourSpace, (∏ i, φ i (x i)) * cycleKernel σ x


omit [NeZero k] in
private theorem abs_sum_bound {ι : Type} (S : Finset ι) (f : ι → ℝ) {B : ℝ}
    (h : ∀ i, |f i| ≤ B) : |∑ i ∈ S, f i| ≤ S.card * B :=
  (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i (_ : i ∈ S) => h i)).trans_eq (by simp))

private theorem order_bounds (hk : 2 ≤ k) {C R d : ℝ} (hc : 0 ≤ C) (hR : 0 ≤ R) (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsSupTestFamily (k := k) R d φ → ∀ (σ : Equiv.Perm (Fin k)) (L s : ℕ), 1 ≤ L →
      ∀ (K : Kernel) (δ : ℝ), ((L : ℝ)^s)⁻¹ ≤ δ → δ ≤ 2 → KernelError K ((L : ℝ)^s)⁻¹ δ C φ →
      |orderLatticeSum K L s (⌈R * (L : ℝ)^s⌉₊ + 2) φ σ - orderIntegral φ σ| ≤ B * δ := by
  obtain ⟨E,hE,hcell⟩ := uniform_cell_bound hk hc R hd
  let P := (Fintype.card (Fin k → OrderedDirectionPair) : ℝ)
  refine ⟨(2*R+7)^(4*k) * (P * E), by dsimp [P]; positivity, ?_⟩
  intro φ hφ σ L s hL K δ hδ hδ₂ hK; let b := ⌈R * (L : ℝ)^s⌉₊ + 2; let e := ((L:ℝ)^s)⁻¹
  have hT : (1 : ℝ) ≤ (L : ℝ)^s := one_le_pow₀ (by exact_mod_cast hL)
  have he : 0 < e := inv_pos.mpr (zero_lt_one.trans_le hT)
  let p (z : Fin k → Fin 4 → ℤ) (α : Fin k → OrderedDirectionPair) (i : Fin k) : IntPlaquette := (z i, α i)
  let g z := ∑ α, sampleTerm K e φ σ (p z α); have hvol := scaled_card_siteCube_le (k := k) hR hT
  have hbound := mul_le_mul_of_nonneg_right hvol (mul_nonneg (Nat.cast_nonneg _ : 0 ≤ P) hE)
  have hs : orderLatticeSum K L s b φ σ = e^(4*k) * ∑ z ∈ siteCube k b, g z := by
    rw [orderLatticeSum, sum_piFinset_plaquetteBox, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    unfold g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
    change testProduct φ (scaledBarycenters e (p z α)) * (∏ i, K (p z α (σ i)) (p z α (σ (i+1)))) =
      e^(4*k) * sampleTerm K e φ σ (p z α)
    rw [prod_rescaled K he, sampleTerm, mul_left_comm]
  rw [hs]
  have herr (z) (_ : z ∈ siteCube k b) (x : Fin k → EuclideanFourSpace) (hz : roundingCell e x = z) :
      |g z - (∏ i, φ i (x i)) * cycleKernel σ x| ≤ P * (E*δ) := by
    subst z; unfold g; rw [cycleKernel_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (abs_sum_bound _ _ (B := E*δ) fun α => ?_).trans_eq (by simp [P])
    have hnear (i) : ‖scaledBarycenters e (p (roundingCell e x) α) i - x i‖ ≤ 3*e := by
      rw [norm_sub_rev]; exact norm_sub_scaledBarycenter_roundingCell_le he i (α i)
    exact (hcell K e δ he hδ hδ₂ φ hφ hK σ) _ x hnear
  refine (abs_riemannSum_sub_integral_le he _ (cycleIntegrand_integrable hk hd (supTestFamilyIsTestFamily _ _ _ _ hφ) σ)
    (siteCube k b) g ?_ herr).trans ?_
  · intro x hx
    refine roundingCell_mem_siteCube he ?_ fun i =>
      hφ.abs_coord_le i _ (subset_tsupport _ (apply_ne_zero_of_testProduct_ne_zero (left_ne_zero_of_mul hx) i))
    dsimp [e,b]; rw [div_inv_eq_mul]
    push_cast; linarith [Nat.le_ceil (R * (L:ℝ)^s)]
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hbound (he.le.trans hδ))
end Approximation
section Lifting
variable {m : ℕ} [NeZero m]
private def liftCoord (q : TorusPlaquette m) (a : Fin 4) : ℤ :=
  ((q.1 a).val : ℤ) - (m : ℤ) * round (barycenterCoord q a / (m : ℝ))
private def liftPlaquette (p : OrientedPlaquette m) : IntPlaquette := (liftCoord p.1, ⟨p.1.2, p.2⟩)
omit [NeZero m] in
private theorem intBarycenter_liftPlaquette (p : OrientedPlaquette m) (a : Fin 4) :
    intBarycenter (liftPlaquette p) a = circleRep m (barycenterCoord p.1 a) := by
  simp only [intBarycenter, barycenterCoord, liftPlaquette, liftCoord, circleRep]
  push_cast; ring!
private theorem projectPlaquette_liftPlaquette (p : OrientedPlaquette m) : projectPlaquette (liftPlaquette p) = p := by
  refine Subtype.ext (Prod.ext (funext fun a => ?_) rfl)
  simp [projectPlaquette, liftPlaquette, liftCoord]
private theorem liftPlaquette_projectPlaquette (P : IntPlaquette) (h : ∀ a, |intBarycenter P a| < (m : ℝ) / 2) :
    liftPlaquette (projectPlaquette P : OrientedPlaquette m) = P := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  refine Prod.ext (funext fun a => ?_) (Subtype.ext rfl); let j := P.1 a / m
  have hv : (((P.1 a : ZMod m)).val : ℤ) = P.1 a - m * j := by rw [ZMod.val_intCast, Int.emod_def]
  have hb : barycenterCoord (projectPlaquette P : OrientedPlaquette m).1 a = intBarycenter P a - m * j := by
    have hval : (((P.1 a : ZMod m)).val : ℝ) = (P.1 a : ℝ) - m * j := by exact_mod_cast hv
    simp only [barycenterCoord, intBarycenter, projectPlaquette, hval]; ring!
  have h0 : round (intBarycenter P a / (m : ℝ)) = 0 := by
    obtain ⟨l, u⟩ := abs_lt.mp (h a); refine round_eq_zero_iff.mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ hm]; linarith
    · rw [div_lt_iff₀ hm]; linarith
  change (((P.1 a : ZMod m)).val : ℤ) -
    (m : ℤ) * round (barycenterCoord (projectPlaquette P : OrientedPlaquette m).1 a / m) = P.1 a
  rw [hv, hb, sub_div, mul_div_cancel_left₀ _ hm.ne', round_sub_intCast, h0]; ring
end Lifting
private theorem testWeight_eq_scaledWeight_lift {k : ℕ} {L : ℕ} [NeZero L] (P : LevelData k)
    (hz : P.center = 0) (i : Fin k) (p : OrientedPlaquette (fineSide L P.windowLevel (P.period L))) :
    P.testWeight L i _ p.1 = scaledWeight L P.scaleLevel (P.fn i) (liftPlaquette p) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hm : ((fineSide L P.windowLevel (P.period L) : ℕ) : ℝ) = (P.period L : ℝ) * (L : ℝ) ^ P.windowLevel := by
    rw [fineSide_eq]; push_cast; ring
  have hLK := pow_ne_zero P.windowLevel hL
  have hLs := pow_ne_zero P.scaleLevel hL
  simp only [LevelData.testWeight, scaledWeight]; congr 1; ext a
  simp only [PiLp.smul_apply, smul_eq_mul, intBarycenter_liftPlaquette, hz, Pi.zero_apply, sub_zero,
    circleRep, hm, div_div]
  rw [mul_comm ((L : ℝ) ^ P.windowLevel) (P.period L : ℝ)]; field_simp

private def projected (m : ℕ) [NeZero m] (P Q : IntPlaquette) :=
  torusCurvatureProjection (projectPlaquette P : OrientedPlaquette m) (projectPlaquette Q)

/-- Each nonzero tuple on the torus lifts to exactly one tuple in the support box. -/
private theorem lift_sum {k m : ℕ} [NeZero k] [NeZero m]
    (f : Fin k → TorusPlaquette m → ℝ) (w : Fin k → IntPlaquette → ℝ) (B : Finset IntPlaquette)
    (hfw : ∀ i (p : OrientedPlaquette m), f i p.1 = w i (liftPlaquette p)) (hbox : ∀ i Q, w i Q ≠ 0 → Q ∈ B)
    (hlift : ∀ i Q, w i Q ≠ 0 → liftPlaquette (projectPlaquette Q : OrientedPlaquette m) = Q)
    (σ : Equiv.Perm (Fin k)) : ∑ p : Fin k → OrientedPlaquette m, (∏ i, f i (p i).1) *
        ∏ c : Fin k, torusCurvatureProjection (p (σ c)) (p (σ (c + 1))) =
      ∑ Q ∈ Fintype.piFinset (fun _ : Fin k => B),
        (∏ i, w i (Q i)) * ∏ c : Fin k, projected m (Q (σ c)) (Q (σ (c + 1))) := by
  classical
  refine Finset.sum_bij_ne_zero (fun p _ _ i => liftPlaquette (p i)) (fun p _ hp => ?_) ?_ ?_ ?_
  · refine Fintype.mem_piFinset.mpr fun i => hbox i _ ?_
    rw [← hfw]; exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hp) i (Finset.mem_univ _)
  · have hinv : Function.LeftInverse projectPlaquette (liftPlaquette (m := m)) := projectPlaquette_liftPlaquette
    exact fun _ _ _ _ _ _ he => funext fun i => hinv.injective (congrFun he i)
  · intro Q _ hQ
    have H (i) := hlift i (Q i) (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hQ) i (Finset.mem_univ _))
    refine ⟨fun i => projectPlaquette (Q i), Finset.mem_univ _, ?_, funext H⟩
    simpa only [hfw, H, projected] using hQ
  · intro p _ _; simp only [hfw, projected, projectPlaquette_liftPlaquette]

/-- Lift the Gaussian curvature cumulant to its lattice sum and apply the
quadrature estimate to each cyclic ordering. The scale window controls the
finite-volume error. -/
theorem freeCumulantValue_of_components (hK : curvatureKernelBoundsStatement)
    (hW : scaleWindowStatement) : freeCumulantValueStatement := by
  unfold freeCumulantValueStatement ForAllPoints
  unfold scaleWindowStatement ForAllPoints at hW
  obtain ⟨C,hC,hK⟩ := hK; refine ForAllParameters.mono_on hW ?_
  rintro Λ cond ⟨_, cb, Xb, hcb, hyb, Qb⟩; by_cases hR : 0 ≤ Λ.R
  case neg => exact ⟨fun _ => 0, cb, Xb, hcb, hyb, fun S => absurd S.supAdmissible.radius_nonneg hR⟩
  obtain ⟨B, hB, H⟩ := order_bounds cond.min_order hC hR cond.d_pos
  let a := 3 * (if Λ.k = 2 then (1 : ℝ) / 2 else 1)
  let orders := unorientedCyclicOrders Λ.k
  refine ⟨fun _ => |a| * (orders.card * B), cb, Xb, hcb, hyb, fun S hX hx j hj μ hμ => ?_⟩
  subst j; let L := Λ.stepParams.side
  let R := Λ.R; let P := S.data
  have hP : P.SupAdmissible L R Λ.d := S.supAdmissible
  let m := fineSide L P.windowLevel (P.period L); let T := (L:ℝ)^P.scaleLevel
  let W := (L:ℝ)^P.windowLevel; let δ := T⁻¹ + T/W
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hT1 : 1 ≤ T := one_le_pow₀ hL1; have hT0 : (0:ℝ) < (L:ℝ)^P.scaleLevel := zero_lt_one.trans_le hT1
  have hW : T ≤ W := pow_le_pow_right₀ hL1 hP.scaleLevel_le; have hW0 := hT0.trans_le hW
  have hmcast : (m:ℝ) = (P.period L : ℝ) * W := by
    dsimp [m,W]
    rw [fineSide_eq]; push_cast; ring
  have hm : W ≤ (m:ℝ) := hmcast.symm ▸ le_mul_of_one_le_left hW0.le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (P.period L)))
  have hsmall : 2 * (R * (L : ℝ) ^ P.scaleLevel) ≤ (m:ℝ) / 4 := by
    rw [hmcast]; dsimp only [W]; linarith [hP.support_small]
  have hwb (i) (Q) (hQ : scaledWeight L P.scaleLevel (P.fn i) Q ≠ 0) (a) :
      |intBarycenter Q a| ≤ R * (L : ℝ) ^ P.scaleLevel := by
    have h1 := hP.isSupTestFamily.abs_coord_le i _ (subset_tsupport _ (Function.mem_support.mpr hQ)) a
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hT0] at h1
    rw [inv_mul_le_iff₀ hT0] at h1; linarith [mul_comm R ((L : ℝ) ^ P.scaleLevel)]
  have hbox (i) (Q) (hQ : scaledWeight L P.scaleLevel (P.fn i) Q ≠ 0) :
      Q ∈ plaquetteBox (⌈R * (L : ℝ) ^ P.scaleLevel⌉₊ + 2) := by
    simp only [plaquetteBox, Finset.mem_product, Finset.mem_univ, and_true, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a; obtain ⟨s, hs, hs', e⟩ := intBarycenter_eq_add Q a
    have h := abs_le.mp (hwb i Q hQ a); have hb := Nat.le_ceil (R * (L : ℝ) ^ P.scaleLevel)
    let b := ⌈R * (L : ℝ) ^ P.scaleLevel⌉₊ + 2; change -(b : ℤ) ≤ Q.1 a ∧ Q.1 a ≤ b
    suffices -(b : ℝ) ≤ (Q.1 a : ℝ) ∧ (Q.1 a : ℝ) ≤ b by exact_mod_cast this
    unfold b; push_cast
    constructor <;> linarith
  have hlift (i) (Q) (hQ : scaledWeight L P.scaleLevel (P.fn i) Q ≠ 0) :
      liftPlaquette (projectPlaquette Q : OrientedPlaquette m) = Q :=
    liftPlaquette_projectPlaquette Q fun a => by linarith [hwb i Q hQ a]
  have hl := lift_sum (fun i => P.testWeight L i m) (fun i => scaledWeight L P.scaleLevel (P.fn i)) _
    (fun i p => testWeight_eq_scaledWeight_lift P hP.centered i p) hbox hlift
  have hr : (L : ℝ) ^ (-(P.scaleLevel : ℝ)) + (L : ℝ) ^ (-((P.windowLevel : ℝ) - (P.scaleLevel : ℝ))) = δ := by
    rw [neg_sub, Real.rpow_sub (zero_lt_one.trans_le hL1), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
  have hr1 : T/W ≤ 1 := (div_le_one hW0).mpr hW
  have hδ : T⁻¹ ≤ δ := le_add_of_nonneg_right (by positivity)
  have hδ₂ : δ ≤ 2 := by unfold δ; linarith [inv_le_one_of_one_le₀ hT1]
  have hsize : ((m:ℝ)^4)⁻¹ ≤ (T⁻¹)^4 * δ := by
    calc
      _ ≤ (W^4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hW0.le hm 4)
      _ = (T⁻¹)^4 * (T/W)^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_of_le_one (by positivity) hr1 (show (4:ℕ) ≠ 0 by decide)).trans
          (le_add_of_nonneg_left (by positivity))) (by positivity)
  have herr : KernelError (projected m) T⁻¹ δ C P.fn := by
    intro p hp i j; let Q := p i; let Q' := p j
    have hs (a : Fin 4) : |intBarycenter Q a - intBarycenter Q' a| ≤ (m:ℝ)/4 := by
      have bound (i) := hwb i (p i) (apply_ne_zero_of_testProduct_ne_zero hp i) a
      exact (abs_sub _ _).trans ((add_le_add (bound i) (bound j)).trans (by linarith))
    refine ⟨(hK m).1 _ _, fun hfar => ?_⟩
    have est := (hK m).2 (projectPlaquette Q) (projectPlaquette Q') Q Q' ⟨fun _ => rfl,rfl⟩ ⟨fun _ => rfl,rfl⟩ hs
    exact (est hfar).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsize) hC)
  have hδ' : δ ≤ (L : ℝ) ^ (-(P.scaleLevel : ℝ)) + S.scaleCoupling ^ (-(1 / 100 : ℝ)) := by
    obtain ⟨hw₁, hw₄, -⟩ := Qb S hX; rw [← hr]
    refine add_le_add le_rfl ((Real.rpow_le_rpow_of_exponent_le hL1 ?_).trans (hw₁.trans ?_))
    · change 4 * (S.logIndex : ℝ) ≤ (P.windowLevel : ℝ) - (P.scaleLevel : ℝ) at hw₄
      linarith [show 0 ≤ (S.logIndex : ℝ) by positivity]
    · rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have := hμ.isProbabilityMeasure
  have hcoord := GaussianChainCoordinates.canonical_bottom
    (a := Λ.stepParams.coupling) (zero_le_one.trans cond.table.a_ge) _ _ hμ
  have hκ := baseCurvatureCumulant_of_gaussianQuadratic (μ := μ) (a := Λ.stepParams.coupling)
    cond.min_order (fun i => P.testWeight L i m) hcoord
  let f := orderLatticeSum (projected m) L P.scaleLevel (⌈R * (L:ℝ)^P.scaleLevel⌉₊ + 2) P.fn
  change |jointCumulant μ (fun i X => baseObservable (P.testWeight L i _) X) - S.cyclicLimit| ≤
    abs (|a| * (orders.card * B)) * _
  rw [hκ, Finset.sum_congr rfl (fun σ _ => hl σ), abs_of_nonneg (by positivity : 0 ≤ |a| * (orders.card * B))]
  change |a * ∑ σ ∈ orders, f σ - a * ∑ σ ∈ orders, orderIntegral P.fn σ| ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ' (by positivity : 0 ≤ |a| * (orders.card * B)))
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, mul_assoc |a| _ _, mul_assoc (orders.card:ℝ) _ _]
  exact mul_le_mul_of_nonneg_left (abs_sum_bound orders _ fun σ =>
    H P.fn hP.isSupTestFamily σ L P.scaleLevel (by exact_mod_cast hL1) (projected m) δ hδ hδ₂ herr) (abs_nonneg _)
end YangMills.Construction.MomentLaw
end
