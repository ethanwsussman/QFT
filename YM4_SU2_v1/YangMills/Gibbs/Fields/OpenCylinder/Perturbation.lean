import YangMills.Gibbs.Fields.OpenCylinder.Reflection
open scoped Classical ComplexOrder

/-! Comparison with the Wilson specification and estimates on the partition function. -/
noncomputable section
namespace YangMills.Construction.NormalFamilies.OpenCylinder
section
open InfiniteLattice

theorem shift_cancel (g : Site) (U : GaugeField 1) : (shift g).pullbackField ((shift (-g)).pullbackField U) = U := by
  rw [← shift_pullbackField_add,neg_add_cancel,shift_zero_pullbackField]

theorem action_at (h : PlaquetteProperties 1)
    (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (W : LinkWindow 1) (g : Site) (U : GaugeField 1) :
    action (window {g} W) ((shift (-g)).pullbackField U) = action W U := by
  have ha W U : action W U = ∑ p ∈ faces h W, faceEnergy U p := finsum_mem_eq_finite_toFinset_sum _ _
  have hs : tiles {g} (faces h W) = (faces h W).image (move g) := by ext p; simp [tiles]
  have hi : Function.Injective (move g) := fun {p q} he => by
    simpa only [← move_add,add_neg_cancel,move_zero] using congrArg (move (-g)) he
  rw [ha,ha,faces_window,hs,Finset.sum_image hi.injOn]
  exact Finset.sum_congr rfl fun p _ => by rw [move_energy ht,shift_cancel]

theorem local_density (h : PlaquetteProperties 1) (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1)
    {G : AddSubgroup Site} {P P' : Finset Face} (hr : Reps G P) (hr' : Reps G P')
    {F : GaugeField 1 → ℂ} {R : LinkWindow 1} {M : ℝ} (hM : 0 ≤ M)
    (hF : DependsOnlyOn (↑R.links) F) (hf : ∀ U, ‖F U‖ ≤ M) (W : LinkWindow 1) :
    ∃ K : Finset Site, (∀ k ∈ K, k ∈ G) ∧ ∀ B : Finset Site, (∀ v ∈ B,v ∈ G) → ∀ g ∈ B, g ∉ bad B K → ∀ β t : ℝ,
      let logR := fun U : GaugeField 1 => stack β t B P P' (source B F) ((shift (-g)).pullbackField U) + β*action W U
      ∀ U V, outside W U V → |logR U - logR V| ≤ |t| * ((W.links.card:ℝ) * R.links.card * (2*M)) := by
  obtain ⟨K,hK,hs⟩ := local_control h hr hr' W; refine ⟨K,hK,fun B hB g hg hn β t U V ho => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs B g hg hn
  have hout : outside (window {g} W) ((shift (-g)).pullbackField U) ((shift (-g)).pullbackField V) := by
    intro e he hn; apply ho _ (Link.translate_positive he (-g))
    exact fun hh => hn (mem_window.mpr ⟨g, Finset.mem_singleton_self _, _, hh,
      Link.ext (by simp [Link.translate]) (by simp [Link.translate])⟩)
  have he := stack_change h hr hr' hB h₁ h₂ hM hF hf β t hout; rw [action_at h ht,action_at h ht] at he
  refine he.trans ?_
  have hc : (window {g} W).links.card ≤ W.links.card := Finset.card_image_le.trans (by simp); gcongr


open Matrices.ComplexMatrix2 MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def tilt (μ : Measure X) (H S : X → ℝ) := (∫ x, S x * Real.exp (H x) ∂μ) / (∫ x, Real.exp (H x) ∂μ)

theorem perturb {μ : Measure X} [IsProbabilityMeasure μ] {W H S : X → ℝ}
    (hW : Continuous W) (hH : Continuous H) (hS : Continuous S) {t b : ℝ}
    (h : ∀ x, H x - W x ∈ Set.Icc (t*S x) (t*S x + b)) : t * tilt μ W S ≤ t * tilt μ H S + b := by
  let M := t * tilt μ W S
  have obs (x : X) : (M-b)*Real.exp (H x) - t*(S x*Real.exp (H x)) ≤
      Real.exp M * (M*Real.exp (W x) - t*(S x*Real.exp (W x))) := calc
    _ ≤ (M-(H x-W x))*Real.exp (H x) := by linarith [mul_le_mul_of_nonneg_right (h x).2 (Real.exp_pos (H x)).le]
    _ ≤ (M-(H x-W x))*Real.exp (M+W x) := by
      rcases le_total (H x) (M+W x) with h₁ | h₁
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (by linarith)
      · exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr h₁) (by linarith)
    _ ≤ _ := by
      rw [Real.exp_add]
      linarith [mul_le_mul_of_nonneg_right (h x).1 (mul_nonneg (Real.exp_pos M).le (Real.exp_pos (W x)).le)]
  have ie {f : X → ℝ} (hf : Continuous f) : Integrable f μ := integrable_compact hf
  have hi := integral_mono (((ie hH.rexp).const_mul (M-b)).sub ((ie (hS.mul hH.rexp)).const_mul t))
    ((((ie hW.rexp).const_mul M).sub ((ie (hS.mul hW.rexp)).const_mul t)).const_mul (Real.exp M)) obs
  rw [integral_sub' ((ie hH.rexp).const_mul _) ((ie (hS.mul hH.rexp)).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul, integral_sub' ((ie hW.rexp).const_mul _)
    ((ie (hS.mul hW.rexp)).const_mul _), integral_const_mul,integral_const_mul] at hi
  have he : M * (∫ x, Real.exp (W x) ∂μ) - t * (∫ x, S x*Real.exp (W x) ∂μ) = 0 := by
    rw [show M = t * tilt μ W S from rfl,tilt,mul_assoc, div_mul_cancel₀ _ (integral_exp_pos (ie hW.rexp)).ne',sub_self]
  simp only [Pi.mul_apply] at hi; rw [he,mul_zero] at hi; change M ≤ t * tilt μ H S + b
  rw [tilt,← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (integral_exp_pos (ie hH.rexp))]
  exact sub_nonpos.mp hi


def internal (W : LinkWindow 1) (f : Field → ℝ) := ∀ U V : Field, (∀ b ∈ W.links,U b = V b) → f U = f V

theorem window_integral (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    {W : LinkWindow 1} {f : Field → ℝ} (hc : Continuous f) (hs : internal W f) (U : Field) :
    (∫ g, f (W.glue one_pos g U) ∂W.haarProd) = ∫ V, f V ∂gaugeFieldHaarMeasure one_pos := by
  rw [← patch_map hf W, integral_map (patch_cont hf W).measurable.aemeasurable hc.aestronglyMeasurable]
  have he (q : W.Assignments × Raw) : f (patch W q) = f (W.glue one_pos q.1 U) :=
    hs _ _ (fun b hb => (show patch W q b = q.1 ⟨b,hb⟩ from dif_pos hb).trans
      (show W.glue one_pos q.1 U b = q.1 ⟨b,hb⟩ from dif_pos hb).symm)
  simp only [he]; rw [integral_fun_fst (fun g => f (W.glue one_pos g U)), probReal_univ, one_smul]

theorem cont_action (h : PlaquetteProperties 1) (W : LinkWindow 1) : Continuous (action W) :=
  W.continuous_windowAction (h.2.2.2.2.2 W)

theorem dlr_compare (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos) (h : PlaquetteProperties 1)
    {W : LinkWindow 1} {H S : Field → ℝ} (hH : Continuous H) (hS : (fun U => (S U:ℂ)) ∈ continuousLocalFunctions 1)
    (hs : internal W S) (hh : internal W H) {β t b : ℝ} (he : ∀ U, H U + β * action W U ∈ Set.Icc (t*S U) (t*S U+b))
    {ν : Measure Field} (hν : ν ∈ gibbsClass one_pos β) (hw : SpecificationProperties one_pos β) :
    t * (∫ U, S U ∂ν) ≤ t * tilt (gaugeFieldHaarMeasure one_pos) H S + b := by
  have : CompactSpace Field := (hf.1.homeomorph _).symm.compactSpace
  have : IsProbabilityMeasure ν := hν.1
  let m (U : Field) := tilt W.haarProd (fun g => -β * action W (W.glue one_pos g U)) (fun g => S (W.glue one_pos g U))
  have hm : W.conditionalExpectation one_pos β (fun V => (S V:ℂ)) = (fun U => (m U : ℂ)) := funext fun U => by
    simp only [LinkWindow.conditionalExpectation,LinkWindow.localWeight,m,tilt,action,
      ← Complex.ofReal_mul, integral_complex_ofReal,Complex.ofReal_div]
  have hi : (∫ U, m U ∂ν) = ∫ U, S U ∂ν := by
    have hi := hν.2 W _ hS; rw [hm,integral_complex_ofReal,integral_complex_ofReal] at hi
    exact Complex.ofReal_inj.mp hi
  obtain ⟨-, -, hc, -⟩ := hw W
  have hmc := (hc _ hS).2.2; rw [hm] at hmc
  have hm' : Continuous m := Complex.continuous_re.comp hmc
  have hs' : Continuous S := Complex.continuous_re.comp hS.2.2
  rw [← hi,← integral_const_mul]
  have hm'' := integrable_compact (μ:=ν) ((continuous_const (y:=t)).mul hm')
  refine (integral_mono hm'' (integrable_const (t * tilt (gaugeFieldHaarMeasure one_pos) H S + b)) ?_).trans_eq
    (by simp)
  intro U; change t * m U ≤ _; unfold m
  have hg : Continuous (fun g => W.glue one_pos g U) := (hf.2.2 W).comp (continuous_id.prodMk continuous_const)
  have he' : tilt W.haarProd (fun g => H (W.glue one_pos g U)) (fun g => S (W.glue one_pos g U)) =
      tilt (gaugeFieldHaarMeasure one_pos) H S := by
    unfold tilt
    dsimp only
    rw [window_integral hf (W:=W) (f:=fun X => S X * Real.exp (H X)) (hs'.mul hH.rexp) (fun X Y hy => by simp only [hs X Y hy,hh X Y hy]) U,
      window_integral hf (W:=W) hH.rexp (fun X Y hy => by simp only [hh X Y hy]) U]
  rw [← he']
  refine perturb (continuous_const.mul ((cont_action h W).comp hg)) (hH.comp hg) (hs'.comp hg) (fun g => ?_)
  simpa only [Pi.mul_apply,Function.comp_apply,neg_mul,sub_neg_eq_add] using he (W.glue one_pos g U)

variable {P P' : Finset Face} {B : Finset Site} {R : LinkWindow 1}

def covers (R : LinkWindow 1) (P : Finset Face) := ∀ p ∈ P, p.linkSet ⊆ (↑R.links : Set (Link 1))

theorem covers.sub (hR : covers R P) (h : PlaquetteProperties 1) : P ⊆ faces h R := fun {p} hp => by
  obtain ⟨e,he,-⟩ := h.2.2.2.1 p p.corner (Set.mem_insert _ _); exact mem_faces.mpr ⟨e,he,hR p hp he⟩

theorem covers.terms (hR : covers R P) (h : PlaquetteProperties 1) : internal (window B R) (terms B P) := by
  refine @fun U V hv => Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun p hp => ?_
  refine Complex.ofReal_inj.mp ((h.2.2.2.2.1 (move g p)).2 U V (fun e he => hv e ?_))
  rw [move_edges] at he; obtain ⟨b,hb,rfl⟩ := he; exact mem_window.mpr ⟨g,hg,b,hR p hp hb,rfl⟩

theorem internal_source {F : Field → ℂ} (hF : DependsOnlyOn (↑R.links) F) : internal (window B R) (source B F) := by
  exact @fun U V hv => Finset.sum_congr rfl fun g hg => congrArg Complex.re (hF _ _
    (fun e he => hv _ (mem_window.mpr ⟨g,hg,e,he,rfl⟩)))

theorem covers_exists (h : PlaquetteProperties 1) (R : LinkWindow 1) (P P' : Finset Face) :
    ∃ W : LinkWindow 1, R.links ⊆ W.links ∧ covers W P ∧ covers W P' := by
  let M := R.links ∪ (P ∪ P').biUnion fun p => p.edges.toFinset
  have hm : ∀ b ∈ M, b.IsPositivelyOriented := fun b hb => by
    rcases Finset.mem_union.mp hb with hx|hx
    · exact R.isPositive _ hx
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hx; exact ((h.2.2.1 p b).mp (List.mem_toFinset.mp hp)).1
  let W : LinkWindow 1 := ⟨M,hm⟩
  have sub {Q : Finset Face} (hq : Q ⊆ P ∪ P') : covers W Q := by
    exact @fun p hp b hb => Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p,hq hp,List.mem_toFinset.mpr hb⟩))
  exact ⟨W,Finset.subset_union_left,sub Finset.subset_union_left,sub Finset.subset_union_right⟩

theorem finite_bound (hE : ElementaryLatticeFacts) {β : ℝ} (hβ : 0 < β)
    {L : MirrorLadder} (A : L.SlabZeroGenerator) (ha : (A.toFun + A.reflected) ∈ continuousLocalFunctions 1)
    {ν : Measure Field} (hν : ν ∈ subgroupInvariantGibbsClass one_pos β L.normalSublattice)
    (hθ : IsSymmetricUnder ν L.upperWallOfSlabZero.reflectSymmetry)
    (hr : Reps L.normalSublattice P) (hr' : Reps L.normalSublattice P') :
    ∃ K : Finset Site, (∀ k ∈ K,k ∈ L.normalSublattice) ∧ ∃ C : ℝ, ∀ B : Finset Site,
      (∀ g ∈ B, g ∈ L.normalSublattice) → ∀ t : ℝ, t * ((B.card:ℝ) * (2*(stateEval ν A.toFun).re)) ≤
        t * tilt (gaugeFieldHaarMeasure one_pos)
          (stack β t B P P' (source B (A.toFun + A.reflected))) (source B (A.toFun + A.reflected)) +
          C * (bad B K).card := by
  obtain ⟨hf,h,hw,-,-,-,hmeas,-⟩ := hE 1 β one_pos hβ
  have : IsProbabilityMeasure ν := hν.1.1
  let F := A.toFun + A.reflected
  obtain ⟨R,hR,hfin,hdep⟩ := (hmeas.2.2.2 _ ha.1).mp ha.2.1
  let R' : LinkWindow 1 := ⟨hfin.toFinset,fun _ he => hR (hfin.mem_toFinset.mp he)⟩
  obtain ⟨W,hW,hp,hp'⟩ := covers_exists h R' P P'
  have hdep' : DependsOnlyOn (↑W.links) F := fun U V he => hdep U V fun b hb => he b (hW (hfin.mem_toFinset.mpr hb))
  obtain ⟨K,hK,hs⟩ := surface_pair h hr hr' (hp.sub h) (hp'.sub h) hβ.le
  refine ⟨K,hK,β * 2 * (faces h W).card, fun B hB t => ?_⟩; let S := source B F
  have hsc : Continuous S := continuous_finsetSum _ fun g _ => Complex.continuous_re.comp
      (ha.2.2.comp (LatticeSymmetry.continuous_pullbackField _))
  have hsi : internal (window B W) S := internal_source hdep'
  have hsl : (fun U => (S U:ℂ)) ∈ continuousLocalFunctions 1 := by
    have hc := Complex.continuous_ofReal.comp hsc; have hb := IsBoundedObservable.of_continuous hc
    exact ⟨hb, (hmeas.2.2.2 _ hb).mpr ⟨↑(window B W).links, fun b hb =>
      (window B W).isPositive b hb, Finset.finite_toSet _,fun U V he => congrArg
        Complex.ofReal (hsi U V he)⟩,hc⟩
  have hterm (T : Finset Face) : Continuous (terms B T) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_faceEnergy _
  have hm : (∫ U, S U ∂ν) = (B.card:ℝ) * (2*(stateEval ν A.toFun).re) := by
    have hu (g : Site) := (ha.1.actOn (shift g)).integrable ν; unfold S source
    rw [integral_finsetSum B (f:=fun g U => (F ((shift g).pullbackField U)).re) (fun g _ => (hu g).re)]
    rw [show (B.card:ℝ) * (2*(stateEval ν A.toFun).re) = ∑ _g ∈ B, 2*(stateEval ν A.toFun).re by simp]
    apply Finset.sum_congr rfl
    refine @fun g hg => (integral_re (hu g)).trans ?_; rw [hν.2 g (hB g hg) F ha.1]
    have ea : (∫ U, A.reflected U ∂ν) = ∫ U, A.toFun U ∂ν := hθ _ A.mem_continuousLocal.1
    rw [show F = A.toFun + A.reflected from rfl,integral_add'
      (A.mem_continuousLocal.1.integrable ν) (A.reflected_mem.1.integrable ν),ea]
    exact (Complex.add_re _ _).trans (two_mul _).symm
  have hchi : internal (window B W) (stack β t B P P' S) := by
    intro U V he; rw [stack,stack,hsi U V he,hp.terms h U V he,hp'.terms h U V he]
  have hcc : Continuous (stack β t B P P' S) :=
    (continuous_const.mul hsc).sub (continuous_const.mul ((hterm P).add (hterm P')))
  linarith only [(hm ▸ dlr_compare hf h hcc hsl hsi hchi (hs B hB t S) hν.1 hw)]

end

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem exp_integrable (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → ℝ} (hf : Continuous f) :
    Integrable (fun x => Real.exp (f x)) ρ := integrable_compact hf.rexp

theorem density_ratio {w h : X → ℝ} (hw : Continuous w) (hh : Continuous h) {d : ℝ}
    (he : ∀ x y, |(h x - w x) - (h y - w y)| ≤ d) (y : X) :
    |Real.exp (w y) * (∫ x, Real.exp (h x) ∂μ) / (∫ x, Real.exp (w x) ∂μ) - Real.exp (h y)| ≤
      (Real.exp d - 1) * Real.exp (h y) := by
  have hw' := exp_integrable μ hw; have hh' := exp_integrable μ hh
  have bound (x : X) : Real.exp (w y) * Real.exp (h x) ∈ Set.Icc (Real.exp (-d) * Real.exp (h y) * Real.exp (w x))
        (Real.exp d * Real.exp (h y) * Real.exp (w x)) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (he x y)
    simp only [Set.mem_Icc, ← Real.exp_add, Real.exp_le_exp]
    constructor <;> linarith
  have h₁ := integral_mono (hh'.const_mul _) (hw'.const_mul _) fun x => (bound x).2
  have h₂ := integral_mono (hw'.const_mul _) (hh'.const_mul _) fun x => (bound x).1
  rw [integral_const_mul,integral_const_mul] at h₁ h₂
  have h₃ : 2 - Real.exp d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp d,Real.add_one_le_exp (-d)]
  apply abs_le.mpr
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (h y)).le,
      (le_div_iff₀ (integral_exp_pos hw')).mpr h₂],
    by linarith [(div_le_iff₀ (integral_exp_pos hw')).mpr h₁]⟩

theorem integrable_weight {F : X → ℂ} {w : X → ℝ} (hF : Continuous F) (hw : Continuous w) : Integrable
    (fun x => F x * (Real.exp (w x):ℂ)) μ := integrable_compact (hF.mul (Complex.continuous_ofReal.comp hw.rexp))

theorem conditional_ratio {w h : X → ℝ} (hw : Continuous w) (hh : Continuous h) {d : ℝ}
    (he : ∀ x y, |(h x - w x) - (h y - w y)| ≤ d) {F : X → ℂ} (hf : Continuous F)
    {M : ℝ} (hF : ∀ x, ‖F x‖ ≤ M) : ‖((∫ x, F x * (Real.exp (w x):ℂ) ∂μ) / ((∫ x, Real.exp (w x) ∂μ : ℝ) : ℂ)) *
        ((∫ x, Real.exp (h x) ∂μ : ℝ) : ℂ) - (∫ x, F x * (Real.exp (h x):ℂ) ∂μ)‖ ≤
      M * (Real.exp d - 1) * (∫ x, Real.exp (h x) ∂μ) := by
  let Z (f : X → ℝ) := ∫ x, Real.exp (f x) ∂μ
  let D (x : X) := Real.exp (w x) * Z h / Z w - Real.exp (h x)
  have e : (∫ x, F x * (Real.exp (w x):ℂ) ∂μ) / (Z w:ℂ) * (Z h:ℂ) -
      (∫ x, F x * (Real.exp (h x):ℂ) ∂μ) = ∫ x, F x * (D x:ℂ) ∂μ := by
    rw [← integral_div,← integral_mul_const,← integral_sub
      (((integrable_weight hf hw).div_const _).mul_const _) (integrable_weight hf hh)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      unfold D; push_cast
      ring)
  rw [e,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((exp_integrable μ hh).const_mul _) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (hF x) (density_ratio (μ:=μ) hw hh he x) (abs_nonneg _) ((norm_nonneg (F x)).trans (hF x))

variable {T : ℤ → X → ℝ} {θ : X → X} {τ : ℤ → X → X}

def strip (T : ℤ → X → ℝ) (a b : ℤ) (x : X) := ∑ i ∈ Finset.Ico a b, T i x

def right (T : ℤ → X → ℝ) (m : ℕ) := strip T 0 (m+1)
def jointLog (T : ℤ → X → ℝ) (θ : X → X) (a b : ℕ) (x : X) := right T a (θ x) + right T b x

def Z (μ : Measure X) (T : ℤ → X → ℝ) (m : ℕ) := ∫ x, Real.exp (right T (2*m+1) x) ∂μ

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
theorem cont_strip (hc : ∀ i, Continuous (T i)) (a b : ℤ) :
    Continuous (strip T a b) := continuous_finsetSum _ fun i _ => hc i

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem strip_shift (h : ∀ i k x, T i (τ k x) = T (i+k) x) (a b k : ℤ) (x : X) :
    strip T a b (τ k x) = strip T (a+k) (b+k) x := by
  simp only [strip, h]; exact Finset.sum_Ico_add' (fun i => T i x) a b k

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem joint_eq (h : ∀ i x, T i (θ x) = T (-i-1) x) (a b : ℕ) (x : X) :
    jointLog T θ a b x = strip T (-(a:ℤ)-1) (b+1) x := by
  have he : right T a (θ x) = strip T (-(a:ℤ)-1) 0 x := by
    unfold right strip
    refine Finset.sum_equiv ((Equiv.neg ℤ).trans (Equiv.subRight 1)) (fun i => ?_) (fun i _ => h i x)
    simp only [Finset.mem_Ico, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]; omega
  rw [jointLog,he,right,strip,strip,strip,← Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive _ _ _),Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

omit [CompactSpace X] [IsProbabilityMeasure μ] in
theorem joint_integral (hc : ∀ i, Continuous (T i)) (ht : ∀ k, MeasurePreserving (τ k) μ μ)
    (hshift : ∀ i k x, T i (τ k x) = T (i+k) x) (hturn : ∀ i x, T i (θ x) = T (-i-1) x)
    {a b m : ℕ} (hab : a+b = 2*m) : (∫ x, Real.exp (jointLog T θ a b x) ∂μ) = Z μ T m := by
  let k := -(a:ℤ)-1
  have he (x : X) : jointLog T θ a b x = right T (2*m+1) (τ k x) := by
    rw [joint_eq hturn,right,strip_shift hshift,zero_add,
      show (↑(2*m+1:ℕ):ℤ)+1+k = ↑b + 1 by unfold k; omega]
  have hr : Continuous (right T (2*m+1)) := cont_strip hc _ _; unfold Z
  conv_rhs => rw [← (ht k).map_eq,integral_map (ht k).measurable.aemeasurable
    hr.rexp.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg Real.exp (he x))

theorem Z_pos (hc : ∀ i, Continuous (T i)) (n : ℕ) : 0 < Z μ T n :=
  integral_exp_pos (exp_integrable μ (cont_strip hc _ _))

theorem doubling (hc : ∀ i, Continuous (T i)) (hθ : Continuous θ) (ht : ∀ k, MeasurePreserving (τ k) μ μ)
    (hshift : ∀ i k x, T i (τ k x) = T (i+k) x) (hturn : ∀ i x, T i (θ x) = T (-i-1) x)
    (hsep : ∀ n : ℕ, let tail := fun x => right T n x - T 0 x
      (∫ x, Real.exp (tail (θ x) + tail x) ∂μ) = (∫ x, Real.exp (tail x) ∂μ)^2) :
    ∃ K : ℝ, ∀ n : ℕ, Z μ T (2*n+1) ≤ Real.exp K * Z μ T n ^ 2 := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hc 0).continuousOn
  have hm (x) : -M ≤ T 0 x ∧ T 0 x ≤ M := abs_le.mp (by simpa only [Real.norm_eq_abs] using hM x (Set.mem_univ x))
  refine ⟨4*M,fun n => ?_⟩
  let m := 2*n+1; let tail := fun x => right T m x - T 0 x
  have hr : Continuous (right T m) := cont_strip hc _ _; have hd : Continuous tail := hr.sub (hc 0)
  have hu : (∫ x, Real.exp (tail x) ∂μ) ≤ Real.exp M * Z μ T n := by
    rw [Z,← integral_const_mul]
    refine integral_mono (exp_integrable μ hd) ((exp_integrable μ hr).const_mul _) (fun x => ?_)
    change Real.exp (right T m x - T 0 x) ≤ Real.exp M * Real.exp (right T m x)
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hm x).1])
  rw [← joint_integral hc ht hshift hturn (a:=m) (b:=m) (by unfold m; omega)]
  calc
    _ ≤ Real.exp (2*M) * (∫ x, Real.exp (tail (θ x) + tail x) ∂μ) := by
      rw [← integral_const_mul]
      refine integral_mono (exp_integrable μ ((hr.comp hθ).add hr))
        ((exp_integrable μ ((hd.comp hθ).add hd)).const_mul _) (fun x => ?_)
      change Real.exp (right T m (θ x) + right T m x) ≤ Real.exp _ *
        Real.exp ((right T m (θ x) - T 0 (θ x)) + (right T m x - T 0 x))
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hm x).2,(hm (θ x)).2])
    _ ≤ Real.exp (2*M) * (Real.exp M * Z μ T n)^2 := by
      rw [hsep m]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_exp_pos (exp_integrable μ hd)).le hu 2) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, ← mul_assoc, sq (Real.exp M),← Real.exp_add,← Real.exp_add]; ring_nf
end YangMills.Construction.NormalFamilies.OpenCylinder
end
