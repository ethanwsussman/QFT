import YangMills.Lattice.Coordinates.AmbientSpaceOfTheRealPairsOnADomain
import YangMills.Expansion.Coupling.SoftChainOnATower

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope
open Tower Matrices
section
variable {L n k : ℕ}
theorem TransportLocality.levelField_positive (X : ChainPoint L n k) {j : ℕ} (h : j < k)
    {b : Edge L n k (j + 1)} (hb : b.IsPositivelyOriented) :
    levelField X (j + 1) b = X.noise ⟨j, h⟩ ⟨b, hb⟩ * normalizedMean (levelField X j) b := by
  simp [levelField, h, fieldOfPositiveValues, hb]
theorem ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos {j : ℕ} (w : PositiveEdge L n k j → ComplexMatrix2)
    {b : Edge L n k j} (h : ¬b.IsPositivelyOriented) :
    fieldOfPositiveValues w b = (w ⟨b.opposite, PeriodicLattice.Bond.opposite_isPositivelyOriented h⟩)⁻¹ := by
  simp [fieldOfPositiveValues, h, PeriodicLattice.Bond.opposite_isPositivelyOriented h]
namespace ChainActionFibreSmooth
theorem levelField_succ (X : ChainPoint L n k) {j : ℕ} (h : j < k) : levelField X (j + 1) =
      fieldOfPositiveValues fun c => X.noise ⟨j, h⟩ c * normalizedMean (levelField X j) c.1 := by
  simp [levelField, h]
theorem levelField_succ_of_not_pos (X : ChainPoint L n k) {j : ℕ} (h : j < k) {b : Edge L n k (j + 1)}
    (hb : ¬b.IsPositivelyOriented) : levelField X (j + 1) b = (levelField X (j + 1) b.opposite)⁻¹ := by
  rw [TransportLocality.levelField_positive X h (PeriodicLattice.Bond.opposite_isPositivelyOriented hb),
    levelField_succ X h, fieldOfPositiveValues_of_not_pos _ hb]
end ChainActionFibreSmooth
theorem _root_.YangMills.SharedProofs.meanRadius_ne_zero {X : ChainPoint L n k} (hX : IsCompactValued X) (i : Fin k)
    (c : PositiveEdge L n k (i + 1)) : meanRadius (levelField X i) c.1 ≠ 0 := fun h0 => by
  have hm := (hX.2 (i + 1) i.2).1 c.1 (Set.mem_univ _)
  rw [TransportLocality.levelField_positive X i.2 c.2] at hm
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.1 hm).2; simp [normalizedMean, h0] at hdet
theorem _root_.YangMills.SharedProofs.det_contourMean_ne_zero {j : ℕ} {V : Edge L n k j → ComplexMatrix2}
    {c : Edge L n k (j + 1)} (h : meanRadius V c ≠ 0) :
    (contourMean V c).det ≠ 0 := fun h0 => by
  apply h; rw [meanRadius, h0]; simp
theorem FibreActionProof.isUnit_det_of_mem_fieldSpace {j : ℕ} {V : Edge L n k j → ComplexMatrix2}
    (hV : V ∈ fieldSpace L n k j) (b : Edge L n k j) : IsUnit (V b).det := by
  rw [(Matrix.mem_specialUnitaryGroup_iff.1 (hV.1 b (Set.mem_univ b))).2]; exact isUnit_one
end

namespace SmoothChain
variable {L n k j : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P} {m : WithTop ℕ∞}


theorem contDiffAt_matInv {f : P → ComplexMatrix2} (hf : ContDiffAt ℝ m f p₀)
    (hu : IsUnit (f p₀).det) : ContDiffAt ℝ m (fun p => (f p)⁻¹) p₀ := by
  have h : AnalyticAt ℂ (fun A : ComplexMatrix2 => A⁻¹) (f p₀) :=
    ComplexMatrix2.analyticAt_inv (f := id) analyticAt_id hu
  exact (h.contDiffAt.restrict_scalars ℝ).comp p₀ hf

theorem contDiffAt_pathHolonomy {V : P → Edge L n k j → ComplexMatrix2} (hV : ∀ b, ContDiffAt ℝ m (fun p => V p b) p₀)
    (γ : List (Edge L n k j)) : ContDiffAt ℝ m (fun p => PeriodicLattice.pathHolonomy (V p) γ) p₀ := by
  induction γ with
  | nil => exact contDiffAt_const
  | cons b γ ih => exact (hV b).mul ih

private theorem isUnit_det_pathHolonomy {V : Edge L n k j → ComplexMatrix2}
    (hu : ∀ b, IsUnit (V b).det) (γ : List (Edge L n k j)) : IsUnit (PeriodicLattice.pathHolonomy V γ).det := by
  induction γ with
  | nil => simp [PeriodicLattice.pathHolonomy]
  | cons b γ ih =>
    simp only [PeriodicLattice.pathHolonomy, List.map_cons, List.prod_cons, Matrix.det_mul] at ih ⊢
    exact (hu b).mul ih

/-- A single complex-analytic normalization supplies both the physical and the
flat-field derivatives. Invertibility suffices along the reversed leg. -/
theorem analyticAt_contour_normalization [Fintype (Edge L n k j)] [Finite (Vertex L n k j)]
    (U : Edge L n k j → ComplexMatrix2) (hu : ∀ b, IsUnit (U b).det)
    (c : Edge L n k (j+1)) (hs : (contourMean U c).det ∈ Complex.slitPlane) (hr : meanRadius U c ≠ 0) :
    AnalyticAt ℂ (fun W => meanRadius W c) U ∧ AnalyticAt ℂ (fun W => normalizedMean W c) U := by
  have hfin : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source :
      Set (Vertex L n k j)).Finite := Set.toFinite _
  have hmean : AnalyticAt ℂ (fun W : Edge L n k j → ComplexMatrix2 => contourMean W c) U := by
    simp only [contourMean, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine (analyticAt_const (v := (1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L)).smul
      (Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun σ _ => ?_)
    have h := PeriodicLattice.analyticAt_pathHolonomy U
    exact ((h (contourLeg c.source x σ)).mul (h (PeriodicLattice.crossingPath c x))).mul
      (ComplexMatrix2.analyticAt_inv (h (contourLeg c.target (PeriodicLattice.shiftAcross c x) σ))
        (isUnit_det_pathHolonomy hu _))
  have hradius : AnalyticAt ℂ (fun W => meanRadius W c) U :=
    (ComplexMatrix2.analyticAt_matrix_det hmean).cpow analyticAt_const hs
  exact ⟨hradius, (hradius.inv hr).smul hmean⟩

theorem contDiffAt_matExp_I {f : P → ComplexMatrix2} (hf : ContDiffAt ℝ m f p₀) :
    ContDiffAt ℝ m (fun p => ComplexMatrix2.matExp (Complex.I • f p)) p₀ :=
  ((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt).comp p₀ (hf.const_smul Complex.I)

theorem contDiffAt_contourNormalization [Finite (Vertex L n k j)] {V : P → Edge L n k j → ComplexMatrix2}
    (hV : ∀ b, ContDiffAt ℝ m (fun p => V p b) p₀) (hu : ∀ b, IsUnit (V p₀ b).det)
    (c : Edge L n k (j + 1)) (hs : (contourMean (V p₀) c).det ∈ Complex.slitPlane) (hr : meanRadius (V p₀) c ≠ 0) :
    ContDiffAt ℝ m (fun p => meanRadius (V p) c) p₀ ∧ ContDiffAt ℝ m (fun p => normalizedMean (V p) c) p₀ := by
  let : Finite (Edge L n k j) := Finite.of_injective (fun b : Edge L n k j => (b.source,b.target)) fun _ _ h =>
    PeriodicLattice.Bond.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let : Fintype (Edge L n k j) := Fintype.ofFinite _
  have hv : ContDiffAt ℝ m V p₀ := contDiffAt_pi.mpr hV
  obtain ⟨hr',hm⟩ := analyticAt_contour_normalization (V p₀) hu c hs hr
  exact ⟨(hr'.contDiffAt.restrict_scalars ℝ).comp p₀ hv, (hm.contDiffAt.restrict_scalars ℝ).comp p₀ hv⟩

-- Levels
variable {X : P → ChainPoint L n k}
private theorem smoothLevelMean (hX : IsCompactValued (X p₀)) {i : ℕ} (hi : i < k)
    [Finite (Vertex L n k i)] (hV : ∀ b, ContDiffAt ℝ m (fun p => levelField (X p) i b) p₀)
    (c : PositiveEdge L n k (i + 1)) : ContDiffAt ℝ m (fun p => meanRadius (levelField (X p) i) c.1) p₀ ∧
      ContDiffAt ℝ m (fun p => normalizedMean (levelField (X p) i) c.1) p₀ := by
  have hfield := hX.2 i hi.le
  have hr := SharedProofs.meanRadius_ne_zero hX ⟨i,hi⟩ c
  have hd := SharedProofs.det_contourMean_ne_zero hr
  have hq := QuaternionicContourMeans.contourMean_mem_quaternionMatrices (fun b => hfield.1 b (Set.mem_univ _)) c.1
  exact contDiffAt_contourNormalization hV (FibreActionProof.isUnit_det_of_mem_fieldSpace hfield) c.1
    (ComplexMatrix2.det_quaternionMatrix_mem_slitPlane hq hd) hr

/-- The data needed to propagate smoothness through all levels of a chain. -/
structure SmoothAt (X : P → ChainPoint L n k) (m : WithTop ℕ∞) (p₀ : P) : Prop where
  fine : ∀ b, ContDiffAt ℝ m (fun p => (X p).fine b) p₀
  noise : ∀ i c, ContDiffAt ℝ m (fun p => (X p).noise i c) p₀
  compact : IsCompactValued (X p₀)

/-- A compact-valued reference chain has smooth level fields whenever the fine field and noises are smooth. -/
theorem SmoothAt.level [NeZero L] (h : SmoothAt X m p₀) :
    ∀ i, i ≤ k → ∀ b, ContDiffAt ℝ m (fun p => levelField (X p) i b) p₀ := fun i => by
  induction i with
  | zero => exact fun _ => h.fine
  | succ i ih =>
    intro hi b; have hi' : i < k := hi
    have hpos (c : PositiveEdge L n k (i + 1)) : ContDiffAt ℝ m (fun p => levelField (X p) (i + 1) c.1) p₀ := by
      simp only [TransportLocality.levelField_positive _ hi' c.2]
      exact (h.noise _ _).mul (smoothLevelMean h.compact hi' (ih hi'.le) c).2
    by_cases hb : b.IsPositivelyOriented
    · exact hpos ⟨b, hb⟩
    · have hp := PeriodicLattice.Bond.opposite_isPositivelyOriented hb
      simpa only [ChainActionFibreSmooth.levelField_succ_of_not_pos _ hi' hb] using (contDiffAt_matInv (hpos ⟨b.opposite, hp⟩)
        (FibreActionProof.isUnit_det_of_mem_fieldSpace (h.compact.2 (i + 1) hi) b.opposite))

theorem SmoothAt.radius [NeZero L] (h : SmoothAt X m p₀) (i : Fin k) (c : PositiveEdge L n k (i + 1)) : ContDiffAt ℝ m
    (fun p => meanRadius (levelField (X p) i) c.1) p₀ := (smoothLevelMean h.compact i.2 (h.level i i.2.le) c).1
private theorem contDiffAt_fullTrace {f : P → ComplexMatrix2} (hf : ContDiffAt ℝ m f p₀) :
    ContDiffAt ℝ m (fun p => ComplexMatrix2.fullTrace (f p)) p₀ :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).contDiff.contDiffAt.comp p₀ hf
private theorem contDiffAt_re {f : P → ℂ} (hf : ContDiffAt ℝ m f p₀) : ContDiffAt ℝ m (fun p => (f p).re) p₀ :=
  Complex.reCLM.contDiff.contDiffAt.comp p₀ hf

variable [NeZero L]
open PeriodicLattice (plaquetteCost wilsonAction)

abbrev Piece (L k n : ℕ) := Tower.Face L n k 0 ⊕ Σ i : Fin k, PositiveEdge L n k (i+1)

noncomputable def value (a : ℝ) (X : ChainPoint L n k) : Piece L k n → ℝ
  | .inl c => plaquetteCost X.fine c
  | .inr z => a * ((meanRadius (levelField X z.1) z.2.1).re * traceDefect (X.noise z.1 z.2))

theorem split_action (a : ℝ) (X : ChainPoint L n k) : chainAction a X = ∑ᶠ c, value a X c := by
  let _ : Fintype (Tower.Face L n k 0) := Fintype.ofFinite _
  let _ : ∀ i : Fin k, Fintype (PositiveEdge L n k (i+1)) := fun i => Fintype.ofFinite _
  simp only [chainAction,plaquetteAction,wilsonAction,finsum_eq_sum_of_fintype,Fintype.sum_sum_type,
    Fintype.sum_sigma,value,Finset.mul_sum]

theorem SmoothAt.piece (h : SmoothAt X m p₀) (a : ℝ) (c : Piece L k n) :
    ContDiffAt ℝ m (fun p => value a (X p) c) p₀ := by
  rcases c with c | ⟨i,c⟩
  · simp only [value, plaquetteCost]
    exact contDiffAt_const.sub (contDiffAt_const.mul
      (contDiffAt_re (contDiffAt_fullTrace (contDiffAt_pathHolonomy h.fine c.boundaryBonds))))
  · simp only [value, traceDefect, ComplexMatrix2.halfTrace]
    exact contDiffAt_const.mul ((contDiffAt_re (h.radius i c)).mul (contDiffAt_const.sub
      (contDiffAt_re (contDiffAt_const.mul (contDiffAt_fullTrace (h.noise i c))))))

/-- Smooth fine fields and noises give a smooth chain action near a compact-valued reference chain. -/
theorem SmoothAt.action (h : SmoothAt X m p₀) (a : ℝ) : ContDiffAt ℝ m (fun p => chainAction a (X p)) p₀ := by
  let _ : Fintype (Piece L k n) := Fintype.ofFinite _
  simp only [split_action, finsum_eq_sum_of_fintype]; exact ContDiffAt.sum fun c _ => h.piece a c
end SmoothChain
end YangMills.Construction.RunningCouplingSlope
