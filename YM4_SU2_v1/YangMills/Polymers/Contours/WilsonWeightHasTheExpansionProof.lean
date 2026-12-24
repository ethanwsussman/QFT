import YangMills.Polymers.Contours.TheFlowIsTheLawOfTheChain
import YangMills.Polymers.Contours.WilsonsMeasureOnTheFieldsOfATorus
import YangMills.Polymers.Contours.AMoveReadAtZero
import YangMills.Polymers.Contours.ImageStateKeepsTranslationsProof
open scoped Classical
noncomputable section
open MeasureTheory
namespace YangMills.Construction
namespace ClusterExpansionOfAStep
theorem SharedEstimates.measurable_wilsonWeight (β : ℝ) (N : ℕ) [NeZero N] :
    Measurable (TorusLumps.wilsonWeight β N) := by
  have hcont := TorusFields.continuous_wilsonAction (n := N) Finset.univ
  have hform : TorusLumps.wilsonWeight β N = fun U => Real.exp (-β * TorusFields.wilsonAction Finset.univ U) := funext fun U => by
    rw [TorusLumps.wilsonWeight, dif_neg (NeZero.ne N)]
  exact hform.symm ▸ (Real.continuous_exp.comp (continuous_const.mul hcont)).measurable
end ClusterExpansionOfAStep

open TorusFields TorusLumps
open LumpContours hiding plaquetteEnergy
open BlockAverages hiding unitStep wilsonAction
namespace WilsonExpansion
open StepSettings CongruentBoxes
def pointLabelSpace : LabelSpace where
  Ω := Unit
  μ := Measure.dirac ()
  act := fun _ _ ω => ω
  act_borel := fun _ => measurable_snd
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_keeps := fun _ _ => MeasurePreserving.id _
  act_local := fun _ _ _ _ _ _ y hy hy' _ _ h => h y hy hy' (by rw [supDist_self]; omega)
  act_free := fun _ _ _ _ _ => rfl
variable (ℓ : StepParameters) (β : ℝ)
def localLumpCore {n : ℕ} [NeZero n] (ℓ : StepParameters) (W : TorusField n) (X : Finset (TorusSite n)) :
    Finset (TorusSite n) := (StepSettings.hotLumpsOn ℓ X W).biUnion id
def localNearPlaquettes {n : ℕ} [NeZero n] (ℓ : StepParameters) (W : TorusField n)
    (X : Finset (TorusSite n)) : Finset (TorusPlaquette n) := (plaquettesIn X).filter fun p =>
    ∃ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ thickening lumpRange (localLumpCore ℓ W X)
def localEnergy {n : ℕ} [NeZero n] (ℓ : StepParameters) (W : TorusField n) (X : Finset (TorusSite n)) : ℝ :=
  ∑ p ∈ localNearPlaquettes ℓ W X, plaquetteEnergy W p.1 p.2.1 p.2.2
def wilsonComponentFactor (n : ℕ) (W : TorusField n) (Y : Finset (TorusSite n)) (_ω : Y → pointLabelSpace.Ω)
    (X : Finset (TorusSite n)) : ℝ :=
  open Classical in
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X) else 0
def wilsonHullWeight (n : ℕ) (W : TorusField n) (Y : Finset (TorusSite n)) (_ω : Y → pointLabelSpace.Ω) : ℝ :=
  open Classical in
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    if Y = minimalHull ℓ (clusterRange β) W then wilsonWeight β n W else 0
variable {ℓ β}
section
variable {n : ℕ} [NeZero n]
theorem wilsonWeight_eq (W : TorusField n) : wilsonWeight β n W = Real.exp (-β * wilsonAction Finset.univ W) := by
  simp [wilsonWeight, NeZero.ne n]
theorem wilsonComponentFactor_eq (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → pointLabelSpace.Ω)
    (X : Finset (TorusSite n)) : wilsonComponentFactor ℓ β n W Y ω X =
      if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X)
      else 0 := by simp [wilsonComponentFactor, NeZero.ne n]
theorem wilsonHullWeight_eq (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → pointLabelSpace.Ω) :
    wilsonHullWeight ℓ β n W Y ω =
      if Y = minimalHull ℓ (clusterRange β) W then wilsonWeight β n W else 0 := by
  simp [wilsonHullWeight, NeZero.ne n]
theorem wilsonWeight_trivialField : wilsonWeight β n (trivialField n) = 1 := by
  simp [wilsonWeight_eq, wilsonAction_trivialField]
end
section
theorem weight_pos (ℓ : StepParameters) (m : ℕ) : 0 < ℓ.weight m := by
  unfold StepParameters.weight
  generalize (16000 : ℕ) = n; exact mul_pos (lt_max_of_lt_left one_pos) (Real.exp_pos _)
theorem centered_zero : centered (fun _ _ _ => 0) = fun _ _ _ => 0 := funext fun n => funext fun y => funext fun W => by
  simp [centered]
theorem mixedDeriv_zero {n k : ℕ} (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) :
    mixedDeriv (fun _ : TorusField n => (0 : ℝ)) W c X = 0 := by
  unfold mixedDeriv; have : (fun σ : Fin k → ℝ => (0 : ℝ)) = 0 := rfl
  exact this.symm ▸ (by simp [iteratedFDeriv_fun_zero])
attribute [local irreducible] StepParameters.weight in
theorem wilsonWeight_coldExpansion (hfit : ℓ.Admissible) :
    ColdExpansion ℓ 0 β (wilsonWeight β) (fun _ _ _ => 0) where
  positive := fun n _ _ W _ => by rw [wilsonWeight_eq]; exact Real.exp_pos _
  smooth := fun n _ _ y W _ k c X => contDiffAt_const
  gauge := fun _ _ _ _ _ _ _ => rfl
  translation := fun _ _ _ _ _ _ _ => rfl
  form := fun n _ _ W _ => by
    rw [wilsonWeight_eq, wilsonWeight_eq, Real.log_exp, Real.log_exp, wilsonAction_trivialField, centered_zero]
    simp [actionAtLevel]
  decay := fun n _ _ y W _ k c X _ _ _ => by
    rw [mixedDeriv_zero, abs_zero]
    exact div_nonneg (ite_nonneg hfit.E₃_pos.le hfit.E_pos.le) (weight_pos ℓ (supportDiam y c)).le
  local_density := fun n n' _ _ _ _ y y' W W' m _ _ _ _ _ k h X _ _ _ => by
    simp only [centered_zero, mixedDeriv_zero, sub_zero, abs_zero]
    exact div_nonneg hfit.E_pos.le (weight_pos ℓ m).le
  no_curvature_term := fun A A' _ _ => by
    have h0 (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) :
        secondDerivLimit (fun _ _ _ => 0) c c' X X' = 0 := by
      simp only [secondDerivLimit, mixedDeriv_zero]; exact (tendsto_const_nhds).limUnder_eq
    simpa only [h0] using hasSum_zero
variable {ℓ : StepParameters} {n : ℕ} [NeZero n] {r : ℕ}
theorem localLumpCore_congr (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {W W' : TorusField n} {X : Finset (TorusSite n)}
    (h : ∀ x μ ν, μ < ν → (∀ z ∈ plaquetteVertices x μ ν, z ∈ X) →
      (ℓ.threshold ≤ curvature W x μ ν ↔ ℓ.threshold ≤ curvature W' x μ ν)) :
    localLumpCore ℓ W X = localLumpCore ℓ W' X := by unfold localLumpCore; rw [hotLumpsOn_congr hfit hLn h]
theorem localEnergy_eq_of_agree {W W' : TorusField n} {X : Finset (TorusSite n)}
    (hb : ∀ b : TorusBond n, b.1 ∈ X → b.1 + unitStep n b.2 ∈ X → W b.1 b.2 = W' b.1 b.2)
    (he : localLumpCore ℓ W X = localLumpCore ℓ W' X) : localEnergy ℓ W X = localEnergy ℓ W' X := by
  unfold localEnergy localNearPlaquettes; rw [← he]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hc := (mem_plaquettesIn_iff_forall_vertex.mp (Finset.mem_filter.mp hp).1).2
  unfold plaquetteEnergy
  rw [TorusFields.holonomy_eq_on_vertices (P := fun x => x ∈ X) (W := W) (W' := W') (fun x i => hb (x, i)) hc]
variable {W : TorusField n} {Y X : Finset (TorusSite n)}
theorem localEnergy_eq_componentEnergy (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hr : 2 ^ 16 ≤ r)
    (hY : IsHullState ℓ r W Y) (hX : X ∈ chainComponents r Y) : localEnergy ℓ W X = componentEnergy ℓ W X := by
  have hc : localLumpCore ℓ W X = lumpCore ℓ W X := hotLumpsOn_biUnion_eq_lumpCore hfit hLn hr hY.1 hX
  have hnear : localNearPlaquettes ℓ W X = nearPlaquettes ℓ W X := by
    ext p; simp only [localNearPlaquettes, nearPlaquettes, Finset.mem_filter, hc]
    refine ⟨?_, fun ⟨h1, z, hzc, hz⟩ => ?_⟩
    · exact fun ⟨h1, h2⟩ => ⟨mem_plaquettesIn_iff_forall_vertex.mpr ⟨(mem_plaquettesIn_iff_forall_vertex.mp h1).1, fun _ _ => Finset.mem_univ _⟩, h2⟩
    · refine ⟨mem_plaquettesIn_iff_forall_vertex.mpr ⟨(mem_plaquettesIn_iff_forall_vertex.mp h1).1, fun c hcc => ?_⟩, z, hzc, hz⟩
      obtain ⟨x₀, hx₀, hzx⟩ := (mem_thickening _ _ _).mp hz; obtain ⟨l, hl, hlX, hxl⟩ := mem_lumpCore.mp hx₀
      have hd := supDist_le_four_of_mem_plaquetteVertices p hcc hzc
      have ht := supDist_triangle c z x₀; unfold lumpRange at hzx
      exact thickening_subset_of_mem_chainComponents hfit hLn hr hY.1 hX hl hxl (hlX hxl)
        ((mem_thickening _ _ _).mpr ⟨x₀, hxl, by omega⟩)
  unfold localEnergy componentEnergy; rw [hnear]
theorem wilsonComponentFactor_of_hull {β : ℝ} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    (hr : 2 ^ 16 ≤ clusterRange β) (hY : IsHullState ℓ (clusterRange β) W Y)
    (hX : X ∈ chainComponents (clusterRange β) Y) (ω : Y → pointLabelSpace.Ω) : wilsonComponentFactor ℓ β n W Y ω X =
      if X = thickening (2 * clusterRange β) (lumpCore ℓ W X) then Real.exp (-β * componentEnergy ℓ W X)
      else 0 := by
  rw [wilsonComponentFactor_eq, localLumpCore, hotLumpsOn_biUnion_eq_lumpCore hfit hLn hr hY.1 hX,
    localEnergy_eq_componentEnergy hfit hLn hr hY hX]
end
section
variable {ℓ : StepParameters} {n n' : ℕ} [NeZero n] [NeZero n'] {r : ℕ}
structure LocalMatch (ℓ : StepParameters) (W : TorusField n) (W' : TorusField n') (X : Finset (TorusSite n))
    (X' : Finset (TorusSite n')) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) : Prop where
  admissible : ℓ.Admissible
  side_dvd : ℓ.side ∣ n
  side_dvd' : ℓ.side ∣ n'
  big : 2 ^ 17 < n
  big' : 2 ^ 17 < n'
  box_lt : 2 * m + 2 < n
  box_lt' : 2 * m + 2 < n'
  sameBlock : SameBlockPosition ℓ y y'
  congruent : CongruentInBoxes X X' y y' m
  agree : FieldsAgreeOnSet W W' y y' m X
variable {W : TorusField n} {W' : TorusField n'} {X : Finset (TorusSite n)} {X' : Finset (TorusSite n')}
  {y : TorusSite n} {y' : TorusSite n'} {m : ℕ}
theorem LocalMatch.symm (M : LocalMatch ℓ W W' X X' y y' m) : LocalMatch ℓ W' W X' X y' y m where
  admissible := M.admissible
  side_dvd := M.side_dvd'
  side_dvd' := M.side_dvd
  big := M.big'
  big' := M.big
  box_lt := M.box_lt'
  box_lt' := M.box_lt
  sameBlock := sameBlockPosition_symm M.sameBlock
  congruent := congruentInBoxes_symm M.congruent
  agree := fieldsAgreeOnSet_symm M.congruent M.agree
theorem LocalMatch.thickening_congr (M : LocalMatch ℓ W W' X X' y y' m) (hr : 2 ^ 16 ≤ r)
    (hX : X = thickening (2 * r) (localLumpCore ℓ W X)) {ρ : ℕ} (hρ : ρ ≤ 2 * r) :
    CongruentInBoxes (thickening ρ (localLumpCore ℓ W X)) (thickening ρ (localLumpCore ℓ W' X')) y y' m := by
  have hb : BallsInBox y m (localLumpCore ℓ W X) (2 * r) :=
    CongruentAdmission.ballsInBox_of_thickening_subset M.box_lt M.congruent.1 (le_of_eq hX.symm)
  refine congruentInBoxes_thickening M.box_lt M.box_lt' ?_ (hb.mono (Finset.Subset.refl _) hρ)
  refine congruentInBoxes_hotLumps M.admissible M.side_dvd M.side_dvd' M.big M.big'
    M.box_lt M.box_lt' M.sameBlock M.congruent M.agree ?_
  exact hb.mono (Finset.Subset.refl _) (by omega : 2 ^ 15 ≤ 2 * r)
theorem LocalMatch.eq_thickening_localLumpCore (M : LocalMatch ℓ W W' X X' y y' m) (hr : 2 ^ 16 ≤ r)
    (hX : X = thickening (2 * r) (localLumpCore ℓ W X)) : X' = thickening (2 * r) (localLumpCore ℓ W' X') :=
  eq_of_congruentInBoxes_of_eq M.congruent (M.thickening_congr hr hX le_rfl) hX
theorem LocalMatch.exists_mem_localNearPlaquettes (M : LocalMatch ℓ W W' X X' y y' m) (hr : 2 ^ 16 ≤ r)
    (hX : X = thickening (2 * r) (localLumpCore ℓ W X)) {p : TorusPlaquette n} (hp : p ∈ localNearPlaquettes ℓ W X) :
    ∃ a, OffsetInBox m a ∧ p.1 = y + siteOfInt a ∧ (y' + siteOfInt a, p.2.1, p.2.2) ∈ localNearPlaquettes ℓ W' X' ∧
      holonomy W p.1 p.2.1 p.2.2 = holonomy W' (y' + siteOfInt a) p.2.1 p.2.2 := by
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨hpl, c, hc, hcw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlt, hcorn⟩ := mem_plaquettesIn_iff_forall_vertex.mp hpl; simp only at hc hcw hlt hcorn ⊢
  obtain ⟨a, ha, rfl⟩ := M.congruent.1 x (hcorn x (by simp [plaquetteVertices]))
  have hall := plaquette_offsets_mem M.box_lt M.congruent.1 ha hcorn
  refine ⟨a, ha, rfl, Finset.mem_filter.mpr ⟨mem_plaquettesIn_iff_forall_vertex.mpr ⟨hlt, ?_⟩, ?_⟩,
    holonomy_eq_of_fieldsAgreeOnSet M.agree a μ ν hall⟩
  · intro z hz; obtain ⟨d, hd, rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp hz
    rw [← add_siteOfInt_add]; exact (M.congruent.2.2 _ (hall d hd).1).mp (hall d hd).2
  · obtain ⟨d, hd, rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp hc
    refine ⟨y' + siteOfInt a + siteOfInt d, (mem_plaquetteVertices_iff_offset _ _ _ _).mpr ⟨d, hd, rfl⟩, ?_⟩
    have hnear := M.thickening_congr hr hX (show lumpRange ≤ 2 * r by
      have h : lumpRange = 2 ^ 12 := rfl
      omega)
    rw [← add_siteOfInt_add] at hcw ⊢; exact (hnear.2.2 _ (hall d hd).1).mp hcw
theorem LocalMatch.localEnergy_eq (M : LocalMatch ℓ W W' X X' y y' m) (hr : 2 ^ 16 ≤ r)
    (hX : X = thickening (2 * r) (localLumpCore ℓ W X)) (hX' : X' = thickening (2 * r) (localLumpCore ℓ W' X')) :
    localEnergy ℓ W X = localEnergy ℓ W' X' := by
  choose a ha hp hm hh using fun p h => M.exists_mem_localNearPlaquettes hr hX (p := p) h
  refine Finset.sum_bij (fun p h => (y' + siteOfInt (a p h), p.2)) hm (fun p h q k he => ?_) ?_ ?_
  · have heq := eq_of_add_siteOfInt_eq M.box_lt' (ha p h) (ha q k) (congrArg Prod.fst he)
    exact Prod.ext (by rw [hp p h, hp q k, heq]) (congrArg (@Prod.snd (TorusSite n') (Fin 4 × Fin 4)) he)
  · intro q k; obtain ⟨b, hb, hq, hk, -⟩ := M.symm.exists_mem_localNearPlaquettes hr hX' k
    let p : TorusPlaquette n := (y + siteOfInt b, q.2)
    have heq : a p hk = b := eq_of_add_siteOfInt_eq M.box_lt (ha p hk) hb (hp p hk).symm
    refine ⟨p, hk, Prod.ext ?_ rfl⟩
    show y' + siteOfInt (a p hk) = q.1; rw [heq, hq]
  · intro p h; unfold plaquetteEnergy; rw [hh p h]
end
section
variable {n : ℕ} [NeZero n]
theorem minimalHull_congr {r : ℕ} {W W' : TorusField n} (h : torusHotLumps ℓ W = torusHotLumps ℓ W') :
    minimalHull ℓ r W = minimalHull ℓ r W' := by unfold minimalHull torusHotSites; rw [h]
theorem torusHotLumps_gaugeTransform (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (g : TorusSite n → UnitQuaternion)
    (W : TorusField n) : torusHotLumps ℓ (gaugeTransform g W) = torusHotLumps ℓ W := by
  refine torusHotLumps_eq_of_hotPlaquettes_eq hfit hLn ?_
  ext p; simp [hotPlaquettes, curvature_gaugeTransform]
theorem wilsonAction_translate (W : TorusField n) (v : Fin 4 → ℤ) :
    wilsonAction Finset.univ (TorusFields.translate (siteOfInt v) W) = wilsonAction Finset.univ W := by
  let g : TorusIsometry := ⟨1, fun _ => 1, -v, fun _ => Or.inl rfl⟩
  refine wilsonAction_of_transports (g := g) (@fun x k => ?_)
  have hk : g.axisPerm.symm k = k := rfl; rw [if_pos (rfl : g.axisSign (g.axisPerm.symm k) = 1), hk]
  suffices hx : g.mapSite x + siteOfInt v = x by simp [TorusFields.translate, hx]
  · funext i; simp [g, TorusIsometry.mapSite, siteOfInt]
end
theorem clusterRange_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : clusterRange x ≤ clusterRange y :=
  Nat.ceil_mono (Real.rpow_le_rpow hx hxy (by norm_num))
theorem measurable_wilsonWeight {n : ℕ} [NeZero n] : Measurable (wilsonWeight β n) := by apply ClusterExpansionOfAStep.SharedEstimates.measurable_wilsonWeight
instance isProbabilityMeasure_pointLabelSpace : IsProbabilityMeasure pointLabelSpace.μ := by
  show IsProbabilityMeasure (Measure.dirac ()); infer_instance
theorem wilsonWeight_hullExpansion (hfit : ℓ.Admissible) (hr : 2 ^ 16 ≤ clusterRange β) (hβ : 1 ≤ β) (C : ℝ)
    (hCd : C ≤ ℓ.derivBound) (hone : 1 ≤ ℓ.derivBound)
    (hD : ∀ (n : ℕ) [NeZero n] (W : TorusField n), ContDiffThreeAt (wilsonAction Finset.univ) W ∧
      ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
        |mixedDeriv (wilsonAction Finset.univ) W c X| ≤ C) :
    HullExpansion ℓ 0 β (wilsonWeight β) (fun _ _ _ => 0) pointLabelSpace (wilsonHullWeight ℓ β)
      (wilsonComponentFactor ℓ β) (fun _ _ _ _ _ => 0) where
  nonneg := fun n _ _ W Y ω _ => by
    rw [wilsonHullWeight_eq, wilsonWeight_eq]; exact ite_nonneg (Real.exp_pos _).le le_rfl
  borel := fun n _ hs Y => by
    refine ⟨?_, fun X => ?_, fun y => ?_⟩
    · have hF : Measurable fun W : TorusField n =>
          if Y = minimalHull ℓ (clusterRange β) W then wilsonWeight β n W else 0 :=
        Measurable.ite (measurableSet_hotLumpPredicate ℓ n fun H =>
          Y = thickening (2 * clusterRange β) (H.biUnion id)) measurable_wilsonWeight measurable_const
      convert hF.comp measurable_fst using 2 with p
      simp only [wilsonHullWeight_eq, Function.comp]
      by_cases h : Y = minimalHull ℓ (clusterRange β) p.1
      · simp [h, minimalHull_isHullState]
      · simp [h]
    · have hF : Measurable fun W : TorusField n =>
          if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X)
          else 0 := by
        refine MeasurableFibres.measurable_of_eqOn_fibres (hotPlaquettes ℓ)
          (fun A => measurableSet_hotPlaquettes_eq A) fun W₀ => ⟨fun W =>
          if X = thickening (2 * clusterRange β) (localLumpCore ℓ W₀ X) then
            Real.exp (-β * ∑ p ∈ localNearPlaquettes ℓ W₀ X, plaquetteEnergy W p.1 p.2.1 p.2.2) else 0,
          ?_, fun W hW => ?_⟩
        · have hc : Continuous fun W : TorusField n =>
              Real.exp (-β * ∑ p ∈ localNearPlaquettes ℓ W₀ X, plaquetteEnergy W p.1 p.2.1 p.2.2) :=
            Real.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum _ fun p _ => continuous_plaquetteEnergy p.1 p.2.1 p.2.2))
          split_ifs
          · exact hc.measurable
          · exact measurable_const
        · have he : localLumpCore ℓ W X = localLumpCore ℓ W₀ X := by
            refine localLumpCore_congr hfit hs.1 fun x μ ν hlt _ => ?_
            have h1 : (x, μ, ν) ∈ hotPlaquettes ℓ W ↔ (x, μ, ν) ∈ hotPlaquettes ℓ W₀ := by rw [hW]
            simpa [hotPlaquettes, hlt] using h1
          simp only [localEnergy, localNearPlaquettes, he]
      convert hF.comp measurable_fst using 2 with p
      simp only [wilsonComponentFactor_eq, Function.comp]
    · simp only [ite_self]; exact measurable_const
  sum := fun n _ hs W => by
    simp only [wilsonHullWeight_eq, lintegral_const, measure_univ, mul_one, apply_ite ENNReal.ofReal,
      ENNReal.ofReal_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, minimalHull_isHullState,
      and_self, if_true]
  gauge := fun n _ hs W Y ω g hY => by
    have hg := torusHotLumps_gaugeTransform hfit hs.1 g W
    simp only [wilsonHullWeight_eq, minimalHull_congr hg, wilsonWeight_eq, wilsonAction_gaugeTransform]
  translation := fun n _ hs W Y ω u hu hY => by
    obtain ⟨v, rfl⟩ := hu; simp only [wilsonHullWeight_eq]
    have hset : translateSet (siteOfInt fun i => (ℓ.side : ℤ) * v i) Y = minimalHull ℓ (clusterRange β)
      (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W) ↔ Y = minimalHull ℓ (clusterRange β) W := by
      have he := ClusterExpansionOfAStep.TranslationInvariance.torusHotSites_translate hfit hs.1 v W
      unfold minimalHull; rw [he, ClusterExpansionOfAStep.TranslationInvariance.thickening_translateSet]
      exact (ClusterExpansionOfAStep.TranslationInvariance.translateSetEquiv
        (siteOfInt (fun i => (ℓ.side : ℤ) * v i) : TorusSite n)).injective.eq_iff
    simp only [hset, wilsonWeight_eq, wilsonAction_translate]
  form := fun n _ hs W Y ω hY => by
    simp only [wilsonWeight_trivialField, Finset.sum_const_zero, add_zero, one_mul, wilsonHullWeight_eq, actionAtLevel]
    by_cases hYe : Y = minimalHull ℓ (clusterRange β) W
    · rw [if_pos hYe, wilsonWeight_eq, wilsonAction_univ_eq_add_sum_componentEnergy hfit hs.1 hr hY.1,
        mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
      congr 1; refine Finset.prod_congr rfl fun X hX => ?_
      rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY hX]
      rw [hYe] at hX; rw [if_pos (eq_thickening_lumpCore_of_mem_chainComponents hfit hs.1 hr hX)]
    · rw [if_neg hYe]; by_contra h
      refine hYe (eq_minimalHull_of_forall_eq_thickening hY fun X hX => ?_); by_contra hne
      have hz : wilsonComponentFactor ℓ β n W Y ω X = 0 := by
        rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY hX, if_neg hne]
      exact h (by rw [Finset.prod_eq_zero hX hz, mul_zero])
  factor_nonneg := fun n _ _ W Y ω X => by
    rw [wilsonComponentFactor_eq]; exact ite_nonneg (Real.exp_pos _).le le_rfl
  one_rule := fun n n' _ _ hs hs' W W' Y Y' ω ω' X X' y y' m h1 h2 _ _ hb hbox hf _ => by
    have M : LocalMatch ℓ W W' X X' y y' m :=
      { admissible := hfit, side_dvd := hs.1, side_dvd' := hs'.1,
        big := CongruentAdmission.lt_of_isBlockTorusSide hfit hs,
        big' := CongruentAdmission.lt_of_isBlockTorusSide hfit hs',
        box_lt := h1, box_lt' := h2, sameBlock := hb, congruent := hbox, agree := hf }
    rw [wilsonComponentFactor_eq, wilsonComponentFactor_eq]
    by_cases hc : X = thickening (2 * clusterRange β) (localLumpCore ℓ W X)
    · have hc' := M.eq_thickening_localLumpCore hr hc; rw [if_pos hc, if_pos hc', M.localEnergy_eq hr hc hc']
    · rw [if_neg hc, if_neg fun h => hc (M.symm.eq_thickening_localLumpCore hr h)]
  reads_class := fun n _ hs W W' Y Y' ω ω' X _ _ hb _ => by
    have he : localLumpCore ℓ W X = localLumpCore ℓ W' X := by
      refine localLumpCore_congr hfit hs.1 fun x μ ν _ hc => ?_
      rw [TorusFields.curvature_eq_on_vertices (P := fun z => z ∈ X) (W := W) (W' := W') (fun z i => hb (z, i)) hc]
    rw [wilsonComponentFactor_eq, wilsonComponentFactor_eq, he, localEnergy_eq_of_agree hb he]
  empty := fun n _ _ W ω y _ => by simp [centered]
  forget := fun n n' _ _ _ _ W W' Y Y' ω ω' y y' m _ _ _ _ _ _ => by
    simp only [sub_self, abs_zero]; exact (Real.exp_pos _).le
  forget_cold := fun n n' _ _ _ _ W W' Y ω ω' y y' m _ _ _ _ _ => by
    simp only [centered_zero, sub_self, abs_zero]; exact (Real.exp_pos _).le
  smooth := fun n _ hs W Y ω hY hpos k c X hfar => by
    have hYe : Y = minimalHull ℓ (clusterRange β) W := Decidable.byContradiction fun hne => by
      rw [wilsonHullWeight_eq, if_neg hne] at hpos; exact lt_irrefl _ hpos
    have hfar' : ∀ l, ∀ z ∈ torusHotSites ℓ W, clusterRange β ≤ supDist (c l).1 z := fun l z hz =>
      hfar l z (hY.1 (subset_thickening_self _ _ hz))
    have hE : (fun σ : Fin k → ℝ => wilsonHullWeight ℓ β n (perturb c X σ W) Y ω) =ᶠ[nhds 0]
        fun σ => Real.exp (-β * wilsonAction Finset.univ (perturb c X σ W)) := by
      filter_upwards [eventually_torusHotLumps_perturb_eq hfit hs.1 (by omega) c X hfar'] with σ hσ
      rw [wilsonHullWeight_eq, if_pos (hYe.trans (minimalHull_congr hσ.symm)), wilsonWeight_eq]
    have hc3 := (hD n W).1 k c X
    refine ⟨((contDiffAt_const.mul hc3).exp).congr_of_eventuallyEq hE, fun hk1 hk3 hX => ?_⟩
    · have hE' : (fun σ : Fin k → ℝ => Real.log (wilsonHullWeight ℓ β n (perturb c X σ W) Y ω)) =ᶠ[nhds 0]
          (-β) • fun σ : Fin k → ℝ => wilsonAction Finset.univ (perturb c X σ W) := by
        filter_upwards [hE] with σ hσ
        rw [hσ, Real.log_exp]; simp
      unfold mixedDeriv
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hE' k).eq_of_nhds,
        iteratedFDeriv_const_smul_apply (hc3.of_le (by exact_mod_cast hk3))]
      have hb := (hD n W).2 k c X hk1 hk3 hX; unfold mixedDeriv at hb
      simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, abs_mul, abs_neg]
      rw [abs_of_pos (by linarith : (0 : ℝ) < β)]
      have h1 : (1 : ℝ) ≤ ℓ.derivBound * β := by nlinarith
      calc β * _ ≤ β * C := by gcongr
        _ ≤ β * ℓ.derivBound := by gcongr
        _ = ℓ.derivBound * β := by ring
        _ ≤ (ℓ.derivBound * β) ^ k := le_self_pow₀ h1 (by omega)
  price := fun n _ hs W Y ω P hY hP hother => by
    refine lintegral_le_const (Filter.Eventually.of_forall fun ν => ?_)
    split_ifs with hz
    · exact zero_le
    · push_neg at hz
      have hcond (X) (hX : X ∈ P) : X = thickening (2 * clusterRange β) (lumpCore ℓ W X) := by
        by_contra hne; exact hz X hX (by rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY (hP hX), if_neg hne])
      apply ENNReal.ofReal_le_ofReal
      have hprod : ∏ X ∈ P, wilsonComponentFactor ℓ β n W Y (glueLabel Y (P.biUnion id) ω ν) X =
          Real.exp (-β * ∑ X ∈ P, componentEnergy ℓ W X) := by
        rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun X hX => ?_
        rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY (hP hX), if_pos (hcond X hX)]
      rw [hprod, Finset.sum_const_zero, Real.exp_zero, mul_one, excessLength_eq_zero hfit hs.1 hr hcond]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_zero, mul_zero, sub_zero, neg_mul, neg_le_neg_iff, mul_assoc β, mul_assoc β]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (card_hot_le_sum_componentEnergy hfit hs.1 hr hY.1 hP))
        (by linarith)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hfit.κ_le (sq_nonneg ℓ.threshold)]
theorem wilsonWeightHasExpansion (hD : WilsonDerivatives.BoundedDerivativesOfWilsonAction) :
    WilsonWeightHasExpansion := by
  obtain ⟨C, hC0, hC⟩ := hD; refine ⟨C, fun ℓ hfit hCd β hβ => ?_⟩
  have hβ1 : 1 ≤ β := hfit.y₁_ge.trans hβ
  have hr : 2 ^ 16 ≤ clusterRange β := hfit.range_ge.trans (clusterRange_mono (by linarith [hfit.y₁_ge]) hβ)
  refine ⟨fun n _ _ => ⟨measurable_wilsonWeight, fun W => ?_, fun g W => ?_, fun g W W' h => ?_⟩,
    fun _ _ _ => 0, wilsonWeight_coldExpansion hfit, pointLabelSpace, wilsonHullWeight ℓ β,
    wilsonComponentFactor ℓ β, fun _ _ _ _ _ => 0, wilsonWeight_hullExpansion hfit hr hβ1 C hCd hfit.Cder_ge hC⟩
  · exact le_of_le_of_eq (Real.exp_pos _).le (wilsonWeight_eq _).symm
  · simp only [wilsonWeight_eq, wilsonAction_gaugeTransform]
  · simp only [wilsonWeight_eq, wilsonAction_of_transports h]
end WilsonExpansion
end YangMills.Construction
end
