import YangMills.Gibbs.Reflection.CubeReflections
import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
import YangMills.Gibbs.Fields.ReflectionPicturesAndSpectralMeasures
import YangMills.Gibbs.Fields.MeansOfCorrelationsOverCubesProof
open scoped Topology ComplexConjugate InnerProductSpace ComplexOrder

open Filter MeasureTheory YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.LatticePhases.CubeErgodic

variable {a : ℝ} {ν : Measure (GaugeField a)} [IsProbabilityMeasure ν]

/-- An invariant L² vector is constant. Intersecting all translates of each
preimage turns almost sure invariance into exact invariance of the event. -/
private theorem fixed_ae_constant (hν : IsShiftErgodic ν) (X : Lp ℂ 2 ν) (hX : ∀ k, l2Shift hν.2.1 k X = X) :
    ∃ c : ℂ, X =ᵐ[ν] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating (l := ae ν)
    (f := (X : GaugeField a → ℂ)) (MeasurableSet (α := ℂ)) fun C hC => ?_
  let E := {U : GaugeField a | ∀ k, X ((shift (latticePointOf a k)).pullbackField U) ∈ C}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ k, {U | X ((shift (latticePointOf a k)).pullbackField U) ∈ C} from
      by ext U; simp [E]]
    exact MeasurableSet.iInter fun k =>
      ((Lp.stronglyMeasurable X).measurable.comp (shift _).continuous_pullbackField.measurable) hC
  have hs : MeasurableSet[shiftInvariantSigma a] E := by
    refine ⟨hE, fun v => ((shift v).actOn_indicator_eq_iff E).mpr ?_⟩
    obtain ⟨j, rfl⟩ := exists_latticePointOf v
    ext U; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, ← shift_pullbackField_add, ← latticePointOf_add]
    exact ((Equiv.addLeft j).surjective.forall
      (p := fun k => X ((shift (latticePointOf a k)).pullbackField U) ∈ C)).symm
  have hmem : ∀ᵐ U ∂ν, U ∈ E ↔ X U ∈ C := by
    filter_upwards [ae_all_iff.mpr fun k => coeFn_l2Shift hν.2.1 k X] with U h
    simp only [hX] at h; simp [E, ← h]
  rcases hν.2.2 E hs with h | h
  · right
    have hz : ∀ᵐ U ∂ν, U ∉ E := ae_iff.mpr (by simp only [not_not]; exact h)
    exact (hz.and hmem).mono fun U H => fun hu => H.1 (H.2.mpr hu)
  · left
    have he : ∀ᵐ U ∂ν, U ∈ E := (mem_ae_iff_prob_eq_one hE).mpr h
    exact (he.and hmem).mono fun U H => H.2.mp H.1

/-- A common correlation limit for every translated test observable is the product of means. -/
theorem correlation_limit_of_ergodic (hν : IsShiftErgodic ν) {A B : GaugeField a → ℂ} (hA : IsBoundedObservable A)
    (hB : IsBoundedObservable B) (v : ℕ → LatticePoint a) {L : ℂ} (hL : ∀ z : LatticePoint a, Tendsto (fun n => ∫ U,
    conj (A U) * (shift (v n + z)).actOn B U ∂ν) atTop (𝓝 L)) : L = conj (∫ U, A U ∂ν) * (∫ U, B U ∂ν) := by
  have ha := hA.memLp 2 ν; have hb := hB.memLp 2 ν
  let X := ha.toLp A; let Y := hb.toLp B
  let T := l2Shift hν.2.1
  choose w hw using fun n => exists_latticePointOf (v n)
  have h (k) : Tendsto (fun n => ⟪X, T (w n) (T k Y)⟫_ℂ) atTop (𝓝 L) := by
    refine (hL (latticePointOf a k)).congr fun n => ?_
    change _ = ⟪ha.toLp A, l2Shift hν.2.1 (w n) (l2Shift hν.2.1 k (hb.toLp B))⟫_ℂ
    rw [← l2Shift_add, inner_eq_integral_conj_mul ha.coeFn_toLp
      (l2Shift_toLp_ae hν.2.1 _ hb), latticePointOf_add, hw]
  have h₁ : MemLp (fun _ : GaugeField a => (1 : ℂ)) 2 ν := memLp_const 1
  have hfix (k) : T k (h₁.toLp _) = h₁.toLp _ := Lp.ext ((l2Shift_toLp_ae hν.2.1 k h₁).trans h₁.coeFn_toLp.symm)
  obtain ⟨Q, hQ, hm, hl⟩ := fixed_representative T (l2Shift_add hν.2.1) X Y _ hfix w h
  obtain ⟨c, hc⟩ := fixed_ae_constant hν Q hQ
  rw [inner_eq_integral_conj_mul h₁.coeFn_toLp hc, inner_eq_integral_conj_mul h₁.coeFn_toLp hb.coeFn_toLp] at hm
  have he : c = ∫ U, B U ∂ν := by simpa using hm
  rw [← hl, inner_eq_integral_conj_mul ha.coeFn_toLp hc, integral_mul_const, integral_conj, he]

end YangMills.Construction.LatticePhases.CubeErgodic


namespace YangMills.Construction.LatticeCorrelations
open LatticeConventions InfiniteLattice
open ReflectionPositivity.LatticeAtSpacing (reflectionPositiveSet coordinateReflect coordinateReflect_apply)
open GibbsAtFixedSpacing (BorelProb)

variable {a : Spacing} {ν : BorelProb (a : ℝ)}
local instance probFrame (ν : BorelProb (a : ℝ)) : IsProbabilityMeasure ν.1 := ν.2

theorem eq_siteReflection (a : Spacing) (i : Fin 4) : coordinateReflect (a : ℝ) i = SiteFrame.siteReflection a i := by
  apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
  rw [SiteFrame.siteReflection_toFun]; exact funext (coordinateReflect_apply _ _)

theorem reflectionPositive (hν : ν ∈ reflectionPositiveSet (a : ℝ)) {Q : NormalHyperplane}
    (hQ : Q.IsLatticeMirror (a : ℝ)) : NormalHyperplane.IsReflectionPositiveAcrossMirror hQ ν.1 := by
  rintro ⟨F, hF⟩; obtain ⟨B, hB, hO, hM⟩ := Set.mem_iUnion₂.1 hF
  have hp := (hν.2 (NormalHyperplane.toMirrorPair hQ)).2 Q.upperHalfSpace (Or.inl rfl) F hO
    ⟨Q.upperHalfSpace ∩ B, Bornology.IsBounded.subset (Set.mem_ofPred.1 hB) Set.inter_subset_right, hM⟩
    (hM.mono (regionSigma_mono Set.inter_subset_left) le_rfl)
  have he : NormalHyperplane.reflectSymmetry hQ = (NormalHyperplane.toMirrorPair hQ).reflect :=
    ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext Q.reflect_eq_hyperplaneReflect
  rw [← he] at hp; change 0 ≤ NormalHyperplane.reflectionForm hQ ν.1 ⟨F, hF⟩ ⟨F, hF⟩ at hp
  have hle := Complex.le_def.mp hp; exact ⟨by simpa using hle.2.symm, by simpa using hle.1⟩


theorem isSymmetric (hRefl : ReflectionPositivityGivesReflectionInvariance.Statement)
    (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (i : Fin 4) : IsSymmetricUnder ν.1 (coordinateReflect (a : ℝ) i) := by
  rw [eq_siteReflection]
  exact hRefl a _ (SiteFrame.vertexPlane_isLatticeMirror a i) ν.1 hν.1 (reflectionPositive hν _)

open ReflectionPositivity LatticeAtSpacing DirectionPictures

variable {r : ℕ+} {A : GaugeField (a : ℝ) → ℂ}

theorem shift_upper (hA : A ∈ regionObservables (a : ℝ) (scaledCube (a : ℝ) r)) (i : Fin 4) (z : LatticePoint (a : ℝ))
    (hz : z.1 i = 0) : (shift ((r : ℕ) • axisStep (a : ℝ) i + z)).actOn A ∈ SiteFrame.upperSpace a i := by
  let Q := scaledCube (a : ℝ) r
  let g := shift ((r : ℕ) • axisStep (a : ℝ) i + z)
  have hQ : Bornology.IsBounded Q := (IsCompact.smul (a : ℝ) (isCompact_univ_pi fun _ => isCompact_Icc)).isBounded
  have hg : g.setImage Q ⊆ {x : Point | 0 ≤ x i} := by
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ (x + (((r : ℕ) • axisStep (a : ℝ) i + z : LatticePoint (a : ℝ)) : AmbientSpace)) i
    simpa [axisStep, hz] using neg_le_iff_add_nonneg.mp (((mem_centeredCube a.2 _ x).mp hx i).1)
  change g.actOn A ∈ (SiteFrame.upperSpace a i : Set _); rw [SiteFrame.coe_upperSpace]
  exact SymmetryAction.mem_localRegionObservables.mpr ⟨g.setImage Q, SymmetryAction.isBounded_imageSet g hQ,
    SymmetryAction.boundedRegionObservables_mono (Set.subset_inter hg Set.Subset.rfl)
    (SymmetryAction.actOn_mem_regionObservables g Q A hA)⟩

theorem flip_cube (hA : A ∈ regionObservables (a : ℝ) (scaledCube (a : ℝ) r)) (g : axisReflectionGroup) :
    (axisReflectionSymmetry (a : ℝ) g).actOn A ∈ regionObservables (a : ℝ) (scaledCube (a : ℝ) r) := by
  obtain ⟨ε, hε⟩ := exists_signs_of_mem_axisReflectionGroup g.2
  refine SymmetryAction.boundedRegionObservables_mono ?_
    (SymmetryAction.actOn_mem_regionObservables (axisReflectionSymmetry (a : ℝ) g) (scaledCube (a : ℝ) r) A hA)
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_centeredCube a.2 _ _).mpr fun i => ?_; apply abs_le.mp
  change |g.1 x i| ≤ _; rw [hε]
  rcases Int.units_eq_one_or (ε i) with e | e <;> simpa [e] using abs_le.mpr ((mem_centeredCube a.2 _ x).mp hx i)

theorem sub_constant (hA : A ∈ regionObservables (a : ℝ) (scaledCube (a : ℝ) r))
    (c : ℂ) : (fun U => A U - c) ∈ regionObservables (a : ℝ) (scaledCube (a : ℝ) r) := by
  obtain ⟨⟨ha, M, hM⟩, hr⟩ := hA
  exact ⟨⟨ha.sub measurable_const, M + ‖c‖, fun U =>
    (norm_sub_le _ _).trans (add_le_add (hM U) le_rfl)⟩, hr.sub measurable_const⟩

variable (ν)

noncomputable def corr (A B : GaugeField (a : ℝ) → ℂ) (d : LatticePoint (a : ℝ)) : ℂ :=
  ∫ U, conj (A U) * (shift d).actOn B U ∂ν.1

noncomputable def ctr (A : GaugeField (a : ℝ) → ℂ) : GaugeField (a : ℝ) → ℂ := fun U => A U - ∫ V, A V ∂ν.1

variable {B : GaugeField (a : ℝ) → ℂ}

theorem integral_ctr (hA : IsBoundedObservable A) : (∫ U, ctr ν A U ∂ν.1) = 0 := by
  simp [ctr, integral_sub (hA.integrable ν.1) (integrable_const _)]

variable {ν}

theorem corr_bounded (hA : IsBoundedObservable A) (hB : IsBoundedObservable B) (d : LatticePoint (a : ℝ)) :
    IsBoundedObservable (fun U => conj (A U) * (shift d).actOn B U) := hA.conj.mul (hB.actOn (shift d))

theorem corr_ctr (hν : ν ∈ reflectionPositiveSet (a : ℝ))
    (hA : IsBoundedObservable A) (hB : IsBoundedObservable B) (d : LatticePoint (a : ℝ)) :
    corr ν (ctr ν A) (ctr ν B) d = corr ν A B d - conj (∫ U, A U ∂ν.1) * (∫ U, B U ∂ν.1) := by
  have ha := hA.conj.integrable ν.1
  have hb := (hB.actOn (shift d)).integrable ν.1
  have hab := (corr_bounded hA hB d).integrable ν.1
  change (∫ U, conj (A U - ∫ V, A V ∂ν.1) * ((shift d).actOn B U - ∫ V, B V ∂ν.1) ∂ν.1) = _
  simp_rw [map_sub, sub_mul, mul_sub]
  rw [integral_sub (hab.sub' (ha.mul_const (∫ U, B U ∂ν.1))) ((hb.const_mul (conj (∫ U, A U ∂ν.1))).sub' (integrable_const _)),
    integral_sub hab (ha.mul_const _), integral_sub (hb.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_conj, hν.1 d B hB]
  simp [corr]

theorem integral_symm (hRefl : ReflectionPositivityGivesReflectionInvariance.Statement)
    (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (hA : IsBoundedObservable A) (g : axisReflectionGroup) :
    (∫ U, (axisReflectionSymmetry (a : ℝ) g).actOn A U ∂ν.1) = (∫ U, A U ∂ν.1) := by
  have hs (γ : Equiv.Perm AmbientSpace) (hγ : γ ∈ axisReflectionGroup) :
      IsSymmetricUnder ν.1 (axisReflectionSymmetry (a : ℝ) ⟨γ, hγ⟩) := by
    induction hγ using axisReflectionGroup.induction with
    | one => exact fun _ _ => rfl
    | step i γ hγ ih =>
      convert SymmetryAction.isSymmetricUnder_comp (isSymmetric hRefl hν i) ih using 1
      exact ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext rfl
  exact hs g.1 g.2 A hA

theorem act_ctr (hRefl : ReflectionPositivityGivesReflectionInvariance.Statement)
    (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (hA : IsBoundedObservable A) (g : axisReflectionGroup) :
    (axisReflectionSymmetry (a : ℝ) g).actOn (ctr ν A) = ctr ν ((axisReflectionSymmetry (a : ℝ) g).actOn A) := by
  unfold ctr; rw [integral_symm hRefl hν hA]; rfl

theorem coordinateReflect_shift {a : ℝ} (i : Fin 4) {d d' : LatticePoint a}
    (hd : ∀ j, d'.1 j = if j = i then -d.1 j else d.1 j) :
    (coordinateReflect a i).comp (shift d) = (shift d').comp (coordinateReflect a i) := by
  apply MirrorHyperplanes.latticeSymmetry_ext; funext x j
  change (MirrorHyperplanes.siteReflect i).toFun (x + d.1) j = (MirrorHyperplanes.siteReflect i).toFun x j + d'.1 j
  rw [siteReflect_coord, siteReflect_coord, Pi.add_apply, hd]
  split <;> ring

theorem corr_refl (hRefl : ReflectionPositivityGivesReflectionInvariance.Statement)
    (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (hA : IsBoundedObservable A) (hB : IsBoundedObservable B)
    (i : Fin 4) (d d' : LatticePoint (a : ℝ)) (hd : ∀ j, d'.1 j = if j = i then -d.1 j else d.1 j) :
    corr ν ((coordinateReflect (a : ℝ) i).actOn A) ((coordinateReflect (a : ℝ) i).actOn B) d' = corr ν A B d := by
  let g := coordinateReflect (a : ℝ) i
  have hB' : (shift d').actOn (g.actOn B) = g.actOn ((shift d).actOn B) :=
    congrArg (fun r : LatticeSymmetry (a : ℝ) => r.actOn B) (coordinateReflect_shift i hd).symm
  unfold corr; exact hB'.symm ▸ isSymmetric hRefl hν i _ (corr_bounded hA hB d)

theorem corr_swap (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (hA : IsBoundedObservable A)
    (hB : IsBoundedObservable B) (d : LatticePoint (a : ℝ)) : corr ν A B d = conj (corr ν B A (-d)) := by
  unfold corr; rw [← integral_conj, ← hν.1 (-d) _ (corr_bounded hA hB d)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp [LatticeSymmetry.actOn, ← shift_pullbackField_add, shift_zero_pullbackField, mul_comm]

theorem corr_shift (hν : ν ∈ reflectionPositiveSet (a : ℝ)) (hA : IsBoundedObservable A) (hB : IsBoundedObservable B)
    (x y d : LatticePoint (a : ℝ)) : corr ν ((shift x).actOn A) ((shift y).actOn B) d = corr ν A B (d + y - x) := by
  unfold corr; rw [← hν.1 x _ (corr_bounded hA hB (d + y - x))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change conj ((shift x).actOn A U) * (shift d).actOn ((shift y).actOn B) U =
    conj ((shift x).actOn A U) * (shift x).actOn ((shift (d + y - x)).actOn B) U
  rw [← shift_actOn_add, ← shift_actOn_add, add_sub_cancel]

end YangMills.Construction.LatticeCorrelations
