import YangMills.Expansion.Towers.ComplexAveragesFormedLevelByLevelProof

open scoped Matrix.Norms.L2Operator
open Set YangMills.Construction.Matrices
namespace YangMills.Construction.Tower.LeftChartGauge
theorem matExp_conjugateBy_mul (V W X M : ComplexMatrix2) (hV : V.det = 1) : ComplexMatrix2.matExp (Complex.I •
    ComplexMatrix2.conjugateBy V X) * (V * M * W) = V * (ComplexMatrix2.matExp (Complex.I • X) * M) * W := by
  have hu : IsUnit V.det := hV.symm ▸ isUnit_one
  have hconj := (ComplexMatrix2.conjugateByLinear V).map_smul Complex.I X
  change V * (Complex.I • X) * V⁻¹ = Complex.I • ComplexMatrix2.conjugateBy V X at hconj
  rw [← hconj,ComplexMatrix2.matExp,Matrix.exp_conj V _ ((Matrix.isUnit_iff_isUnit_det V).2 hu)]
  rw [mul_assoc V M W,mul_assoc _ V⁻¹,← mul_assoc V⁻¹ V,Matrix.nonsing_inv_mul _ hu,one_mul]
  simp only [ComplexMatrix2.matExp,mul_assoc]
theorem inv_matExp_conjugateBy_mul (V W X M : ComplexMatrix2) (hV : V.det = 1) (hW : W.det = 1) :
    (ComplexMatrix2.matExp (Complex.I • ComplexMatrix2.conjugateBy V X) * (V * M * W⁻¹))⁻¹ =
      W * (ComplexMatrix2.matExp (Complex.I • X) * M)⁻¹ * V⁻¹ := by
  rw [matExp_conjugateBy_mul V W⁻¹ X M hV, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv W (PeriodicLattice.CovariantAdjoints.isUnit_det_of_det_eq_one hW), mul_assoc]
theorem conjugateBy_add (V X Y : ComplexMatrix2) :
    ComplexMatrix2.conjugateBy V (X + Y) = ComplexMatrix2.conjugateBy V X + ComplexMatrix2.conjugateBy V Y := by
  simp only [ComplexMatrix2.conjugateBy, mul_add, add_mul]
theorem conjugateBy_smul (V X : ComplexMatrix2) (c : ℝ) :
    ComplexMatrix2.conjugateBy V (c • X) = c • ComplexMatrix2.conjugateBy V X := by
  simp only [ComplexMatrix2.conjugateBy, Matrix.mul_smul, Matrix.smul_mul]
theorem traceFinsumPairing_conjugateBy {ι : Type*} {f f' g g' v : ι → ComplexMatrix2}
    (hv : ∀ i, (v i).det = 1) (hg : ∀ i, g i = ComplexMatrix2.conjugateBy (v i) (f i)) (hg' : ∀ i,
    g' i = ComplexMatrix2.conjugateBy (v i) (f' i)) : traceFinsumPairing g g' = traceFinsumPairing f f' := by
  refine finsum_congr fun i => ?_
  rw [hg, hg']; exact ComplexMatrix2.halfTrace_conjugateBy_mul ((hv i).symm ▸ isUnit_one) _ _
section Periodic
variable {L m k j : ℕ} (u : Vertex L m k j → ComplexMatrix2)
theorem adjointForm_of_positive (B : Edge L m k j → ComplexMatrix2) {b : Edge L m k j}
    (hb : b.IsPositivelyOriented) : adjointForm u B b = ComplexMatrix2.conjugateBy (u b.source) (B b) := if_pos hb
theorem expTwist_adjointForm_gaugeTransform (hu : ∀ x, (u x).det = 1) (U B : Edge L m k j → ComplexMatrix2) :
    PeriodicLattice.expTwist (adjointForm u B) (PeriodicLattice.gaugeTransform u U) =
      PeriodicLattice.gaugeTransform u (PeriodicLattice.expTwist B U) := funext fun b => by
  change _ = u b.source * PeriodicLattice.expTwist B U b * (u b.target)⁻¹
  by_cases hb : b.IsPositivelyOriented
  · simp only [PeriodicLattice.expTwist, if_pos hb, adjointForm_of_positive _ _ hb]
    exact matExp_conjugateBy_mul (u b.source) (u b.target)⁻¹ (B b) (U b) (hu _)
  · have hopp := PeriodicLattice.Bond.opposite_isPositivelyOriented hb
    simp only [PeriodicLattice.expTwist, if_neg hb, adjointForm_of_positive _ _ hopp]
    exact inv_matExp_conjugateBy_mul (u b.opposite.source) (u b.opposite.target) (B b.opposite)
      (U b.opposite) (hu _) (hu _)
theorem edgeFormPairing_adjointForm (hu : ∀ x, (u x).det = 1) (B B' : Edge L m k j → ComplexMatrix2) :
    edgeFormPairing (adjointForm u B) (adjointForm u B') = edgeFormPairing B B' :=
  traceFinsumPairing_conjugateBy (v := fun b : PositiveEdge L m k j => u b.1.source)
    (fun _ => hu _) (fun b => adjointForm_of_positive u B b.2) (fun b => adjointForm_of_positive u B' b.2)
theorem adjointForm_add (B B' : Edge L m k j → ComplexMatrix2) :
    adjointForm u (B + B') = adjointForm u B + adjointForm u B' := funext fun b => by
  by_cases hb : b.IsPositivelyOriented <;>
    simp [adjointForm, extendOddly, hb, conjugateBy_add, add_comm]
theorem adjointVertexFn_add (l l' : Vertex L m k j → ComplexMatrix2) :
    adjointVertexFn u (l + l') = adjointVertexFn u l + adjointVertexFn u l' :=
  funext fun _ => conjugateBy_add _ _ _
end Periodic
end YangMills.Construction.Tower.LeftChartGauge
namespace YangMills.Construction.Tower.GaugeCovarianceProof
open Filter Topology
-- Matrices
theorem inv_mul_cancel_of_det_one {V : ComplexMatrix2} (h : V.det = 1) (X : ComplexMatrix2) :
    V⁻¹ * (V * X) = X := Matrix.nonsing_inv_mul_cancel_left V X (h.symm ▸ isUnit_one)
theorem det_eq_one_of_mem_compact : type_of% @_root_.YangMills.Construction.PeriodicLattice.TransposeFormulas.det_eq_one_of_compact := @_root_.YangMills.Construction.PeriodicLattice.TransposeFormulas.det_eq_one_of_compact
theorem conjugateBy_sub (g X Y : ComplexMatrix2) :
    ComplexMatrix2.conjugateBy g (X - Y) = ComplexMatrix2.conjugateBy g X - ComplexMatrix2.conjugateBy g Y :=
  (ComplexMatrix2.conjugateByLinear g).map_sub X Y
theorem conjugateBy_smul (g : ComplexMatrix2) (c : ℂ) (X : ComplexMatrix2) : ComplexMatrix2.conjugateBy g
    (c • X) = c • ComplexMatrix2.conjugateBy g X := (ComplexMatrix2.conjugateByLinear g).map_smul c X
theorem conjugateBy_zero (g : ComplexMatrix2) : ComplexMatrix2.conjugateBy g 0 = 0 :=
  (ComplexMatrix2.conjugateByLinear g).map_zero
theorem conjugateBy_conjugateBy_gauge {g h : ComplexMatrix2} (X A : ComplexMatrix2) (hh : h.det = 1) :
    ComplexMatrix2.conjugateBy (g * X * h⁻¹) (ComplexMatrix2.conjugateBy h A) =
      ComplexMatrix2.conjugateBy g (ComplexMatrix2.conjugateBy X A) := by
  simp only [ComplexMatrix2.conjugateBy, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv h (hh.symm ▸ isUnit_one), mul_assoc, inv_mul_cancel_of_det_one hh]
noncomputable def conjEquiv {g : ComplexMatrix2} (hg : g.det = 1) : ComplexMatrix2 ≃L[ℂ] ComplexMatrix2 :=
  (ComplexMatrix2.conjugationEquivOfIsUnitDet g (hg.symm ▸ isUnit_one)).toContinuousLinearEquiv
theorem conjEquiv_apply {g : ComplexMatrix2} (hg : g.det = 1) (Y : ComplexMatrix2) :
    conjEquiv hg Y = ComplexMatrix2.conjugateBy g Y := rfl
theorem mul_inv_gauge_conj {g h W W₀ : ComplexMatrix2} (hh : h.det = 1) :
    (g * W * h⁻¹) * (g * W₀ * h⁻¹)⁻¹ = g * (W * W₀⁻¹) * g⁻¹ := by
  simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv h (hh.symm ▸ isUnit_one),
    mul_assoc, inv_mul_cancel_of_det_one hh]
theorem deriv_continuousLinearEquiv {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 ComplexMatrix2] (E : ComplexMatrix2 ≃L[𝕜] ComplexMatrix2) (f : 𝕜 → ComplexMatrix2) :
    deriv (fun t => E (f t)) 0 = E (deriv f 0) := by
  change fderiv 𝕜 (⇑E ∘ f) 0 1 = E (fderiv 𝕜 f 0 1)
  rw [E.comp_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_apply]
theorem logDirectionalDeriv_conj {α β : Type*} {g : ComplexMatrix2} (hg : g.det = 1) {φ : (α → ComplexMatrix2) →
    ComplexMatrix2} {ψ : (β → ComplexMatrix2) → ComplexMatrix2} {W W' : ComplexMatrix2} {A : α → ComplexMatrix2}
    {A' : β → ComplexMatrix2} (h : ∀ t : ℂ, ψ (t • A') * W'⁻¹ = g * (φ (t • A) * W⁻¹) * g⁻¹) :
    logDirectionalDeriv ψ W' A' = ComplexMatrix2.conjugateBy g (logDirectionalDeriv φ W A) := by
  let f := fun t : ℂ => φ (t • A) * W⁻¹
  have he : (fun t : ℂ => ψ (t • A') * W'⁻¹) = fun t => conjEquiv hg (f t) := funext h
  unfold logDirectionalDeriv
  rw [he,deriv_continuousLinearEquiv]; exact (conjugateBy_smul g _ (deriv f 0)).symm
section Data
variable {L n k i : ℕ}
structure TowerData (L n k : ℕ) : Prop where
  admissible : Conventions.IsAdmissibleBlockingFactor L
  side_pos : 0 < n
  coords : ∀ i < k, ∀ y : Vertex L n k (i + 1),
    ∀ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y, PeriodicLattice.ContourCoordinates y x
theorem TowerData.orientation (T : TowerData L n k) : OrientationDichotomyThroughTop L n k :=
  RealLinearMaps.orientationThroughTop T.admissible T.side_pos
theorem TowerData.opposite_not_pos (T : TowerData L n k) (hi : i ≤ k) {b : Edge L n k i}
    (hb : b.IsPositivelyOriented) : ¬b.opposite.IsPositivelyOriented :=
  Or.elim (T.orientation i hi b) (fun h => h.2) (fun h => absurd hb h.2)
theorem smul_adjointForm (u : Vertex L n k i → ComplexMatrix2) (t : ℂ)
    (B : Edge L n k i → ComplexMatrix2) : t • adjointForm u B = adjointForm u (t • B) := funext fun b => by
  by_cases hb : b.IsPositivelyOriented <;>
    simp [adjointForm, extendOddly, hb, conjugateBy_smul, smul_neg]
theorem covDiff_gauge {u : Vertex L n k i → ComplexMatrix2}
    (hu : ∀ x, (u x).det = 1) (U : Edge L n k i → ComplexMatrix2) (l : Vertex L n k i → ComplexMatrix2) :
    covDiff (PeriodicLattice.gaugeTransform u U) (adjointVertexFn u l) = adjointForm u (covDiff U l) := by
  unfold covDiff adjointForm; refine CurveDifferentialsProof.extendOddly_congr fun b hb => ?_
  simp only [PeriodicLattice.gaugeTransform, adjointVertexFn, extendOddly, if_pos hb,
    conjugateBy_conjugateBy_gauge _ _ (hu b.target), conjugateBy_sub]
end Data
section StepMaps
variable {L n k i : ℕ} {V : Edge L n k i → ComplexMatrix2} {u : Vertex L n k i → ComplexMatrix2}
theorem det_of_mem_gaugeGroupAt (hu : u ∈ gaugeGroupAt L n k i) (x : Vertex L n k i) : (u x).det = 1 :=
  det_eq_one_of_mem_compact (hu x)
variable (T : TowerData L n k) (hi : i < k) (hu : u ∈ gaugeGroupAt L n k i)
include T hi hu
theorem contour_gauge {V : Edge L n k i → ComplexMatrix2} (y : Vertex L n k (i + 1)) {x : Vertex L n k i}
    (hx : x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y) :
    PeriodicLattice.anchorMeanContourHolonomy (PeriodicLattice.gaugeTransform u V) y x = u (y.toSublattice
    (PeriodicLattice.levelDepth k i)) * PeriodicLattice.anchorMeanContourHolonomy V y x * (u x)⁻¹ := by
  exact PeriodicLattice.anchorMeanContourHolonomy_gauge hu (T.coords i hi y x hx)
theorem adjointCubeAverage_gauge (l : Vertex L n k i → ComplexMatrix2) :
    adjointCubeAverage (PeriodicLattice.gaugeTransform u V) (adjointVertexFn u l) =
      adjointVertexFn (restrictVertexFunction (i + 1) u) (adjointCubeAverage V l) := funext fun y => by
  simp only [adjointCubeAverage, adjointVertexFn, restrictVertexFunction, PeriodicLattice.restrictGaugeMap]
  rw [conjugateBy_smul, ComplexMatrix2.conjugateBy_finsum_mem]
  refine congrArg (fun X : ComplexMatrix2 => PeriodicLattice.inverseFourthPowerWeight L • X) ?_
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [contour_gauge T hi hu y hx, conjugateBy_conjugateBy_gauge _ _ (det_of_mem_gaugeGroupAt hu x)]
theorem contourLogDrift_gauge {B : Edge L n k i → ComplexMatrix2} :
    contourLogDrift (PeriodicLattice.gaugeTransform u V) (adjointForm u B) =
      adjointVertexFn (restrictVertexFunction (i + 1) u) (contourLogDrift V B) := funext fun y => by
  simp only [contourLogDrift, adjointVertexFn, restrictVertexFunction, PeriodicLattice.restrictGaugeMap]
  rw [conjugateBy_smul, ComplexMatrix2.conjugateBy_finsum_mem]
  refine congrArg (fun X : ComplexMatrix2 => PeriodicLattice.inverseFourthPowerWeight L • X) ?_
  refine finsum_mem_congr rfl fun x hx => logDirectionalDeriv_conj (det_of_mem_gaugeGroupAt hu _) ?_
  intro t
  rw [smul_adjointForm, LeftChartGauge.expTwist_adjointForm_gaugeTransform u
    (det_of_mem_gaugeGroupAt hu) V (t • B), contour_gauge T hi hu y hx, contour_gauge T hi hu y hx]
  exact mul_inv_gauge_conj (det_of_mem_gaugeGroupAt hu x)
end StepMaps
-- Levels
variable {L n k : ℕ} {U : Edge L n k 0 → ComplexMatrix2} {u : Vertex L n k 0 → ComplexMatrix2}
theorem restrictVertexFunction_self (hL : 0 < L) {j : ℕ} (v : Vertex L n k j → ComplexMatrix2) :
    restrictVertexFunction j v = v :=
  funext fun y => congrArg v (Subtype.ext (SharedProofs.coe_toSublattice hL le_rfl y))
theorem restrictVertexFunction_trans (hL : 0 < L) {i m j : ℕ} (hmi : m ≤ i) (hjm : j ≤ m)
    (v : Vertex L n k j → ComplexMatrix2) :
    restrictVertexFunction i (restrictVertexFunction m v) = restrictVertexFunction i v := funext fun y => by
  simp only [restrictVertexFunction, PeriodicLattice.restrictGaugeMap]; refine congrArg v (Subtype.ext ?_)
  have h1 := PeriodicLattice.levelDepth_antitone k hmi
  have h2 := PeriodicLattice.levelDepth_antitone k hjm
  rw [SharedProofs.coe_toSublattice hL h2, SharedProofs.coe_toSublattice hL h1,
    SharedProofs.coe_toSublattice hL (h1.trans h2)]
theorem restrictVertexFunction_zero (hL : 0 < L) (l : Vertex L n k 0 → ComplexMatrix2) :
    restrictVertexFunction 0 l = l := restrictVertexFunction_self hL l
theorem restrictVertexFunction_succ (hL : 0 < L) (i : ℕ) (l : Vertex L n k 0 → ComplexMatrix2) :
    restrictVertexFunction (i + 1) (restrictVertexFunction i l) = restrictVertexFunction (i + 1) l :=
  restrictVertexFunction_trans hL (Nat.le_succ i) (Nat.zero_le i) l
theorem restrictVertexFunction_mem (hu : u ∈ gaugeGroupAt L n k 0) (i : ℕ) :
    restrictVertexFunction i u ∈ gaugeGroupAt L n k i := fun _ => hu _
end YangMills.Construction.Tower.GaugeCovarianceProof

namespace YangMills.Construction.Tower.IterRelationsProof
theorem iterate_average_transpose {k : ℕ} (X : ℕ → Type) (A : ∀ i, (X i → ComplexMatrix2) → X (i + 1) → ComplexMatrix2)
    (B : ∀ i, (X 0 → ComplexMatrix2) → X i → ComplexMatrix2) (w : ℂ)
    (h0 : ∀ u, B 0 u = u) (hs : ∀ i u, B (i + 1) u = A i (B i u))
    (hA : ∀ i < k, BlockTranspose (A i) w) (m : ℕ) (hm : m ≤ k) : BlockTranspose (B m) (w ^ m) := by
  induction m with
  | zero =>
    refine ⟨fun c f => by rw [h0, h0], fun g => ⟨g, fun l => by erw [h0 l], ?_⟩⟩
    erw [h0 g.1, pow_zero, one_smul]
  | succ j ih =>
    obtain ⟨hB, hb⟩ := ih (Nat.le_of_succ_le hm); obtain ⟨hS, ht⟩ := hA j hm
    refine ⟨fun c f => by rw [hs, hB, hS, hs], fun g => ?_⟩
    obtain ⟨p, hp, hp'⟩ := ht g; obtain ⟨r, hr, hr'⟩ := hb p
    refine ⟨r, fun l => by erw [hs j l, hr l, hp (B j l)], ?_⟩
    erw [hs j r.1, hr', hS, hp', smul_smul, pow_succ]; rfl

variable {L n k : ℕ}
theorem covDiff_add {i : ℕ} (V : Edge L n k i → ComplexMatrix2) (a b : Vertex L n k i → ComplexMatrix2) :
    covDiff V (a + b) = covDiff V a + covDiff V b := funext fun c => by
  simp only [covDiff, extendOddly, Pi.add_apply, ComplexMatrix2.conjugateBy, mul_add, add_mul]
  split_ifs <;> abel
theorem covDiff_zero {i : ℕ} (V : Edge L n k i → ComplexMatrix2) :
    covDiff V (0 : Vertex L n k i → ComplexMatrix2) = 0 := funext fun c => by
  simp only [covDiff, extendOddly, Pi.zero_apply, ComplexMatrix2.conjugateBy, mul_zero,
    zero_mul, sub_zero, neg_zero, ite_self]
end YangMills.Construction.Tower.IterRelationsProof
