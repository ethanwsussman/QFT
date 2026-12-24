import YangMills.Gibbs.Fields.OpenCylinder.Geometry
import YangMills.Lattice.GaugeGroup.FiniteProductOfSpecialUnitary
open scoped Classical Matrix ComplexConjugate ComplexOrder

/-! A common wall and two independent half fields realize the cut on link Haar measure. -/
noncomputable section
namespace YangMills.Construction.NormalFamilies.OpenCylinder
open InfiniteLattice Matrices.ComplexMatrix2 MeasureTheory
abbrev Bond := ↥(positiveLinks 1)
abbrev Raw := Bond → specialUnitary
abbrev Field := GaugeField 1


theorem invariant {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → Raw) (hf : Measurable f)
    (h : ∀ a : Raw, ∃ T : X → X, MeasurePreserving T μ μ ∧ ∀ x, f (T x) = a * f x) : μ.map f = haarPi Bond := by
  have : (μ.map f).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩; obtain ⟨T,hT,he⟩ := h g
    rw [Measure.map_map (measurable_const_mul _) hf,
      show (g * ·) ∘ f = f ∘ T from funext fun x => (he x).symm,
      ← Measure.map_map hf hT.measurable, hT.map_eq]
  exact eq_haarPi_of_probability _

theorem raw_eval (x : Raw) (b : Bond) : gaugeFieldOfPositive one_pos x b.1 = x b := dif_pos b.2

theorem ext_cont (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) :
    Continuous (gaugeFieldOfPositive (a:=1) one_pos) := by
  apply h.1.homeomorph.isInducing.continuous_iff.mpr
  exact continuous_id.congr fun x => (funext (raw_eval x)).symm

theorem field_map (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (f : X → Field) (hf : Measurable f)
    (ht : ∀ a : Raw, ∃ T : X → X, MeasurePreserving T μ μ ∧ ∀ x, ∀ b : Bond,
      f (T x) b.1 = a b * f x b.1) : μ.map f = gaugeFieldHaarMeasure one_pos := by
  have he : μ.map (restrictToPositive ∘ f) = haarPi Bond := by
    apply invariant _ (h.1.continuous.measurable.comp hf)
    intro a; obtain ⟨T,hT,he⟩ := ht a; exact ⟨T,hT,fun x => funext (he x)⟩
  rw [gaugeFieldHaarMeasure, ← he, Measure.map_map (ext_cont h).measurable (h.1.continuous.measurable.comp hf)]
  exact congrArg (Measure.map · μ) (funext fun x => h.1.injective (funext (raw_eval _)).symm)

def patch (W : LinkWindow 1) (q : W.Assignments × Raw) := W.glue one_pos q.1 (gaugeFieldOfPositive one_pos q.2)

theorem patch_cont (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) (W : LinkWindow 1) :
    Continuous (patch W) := (h.2.2 W).comp (continuous_fst.prodMk ((ext_cont h).comp continuous_snd))

theorem patch_map (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) (W : LinkWindow 1) :
    (W.haarProd.prod (haarPi Bond)).map (patch W) = gaugeFieldHaarMeasure one_pos := by
  have := pi_haar Bond
  have := pi_haar W.links; apply field_map h _ (patch_cont h W).measurable
  intro a; let r : W.Assignments := fun e => a ⟨e,W.isPositive _ e.2⟩
  refine ⟨_,(measurePreserving_mul_left (haarPi W.links) r).prod
    (measurePreserving_mul_left (haarPi Bond) a),fun q b => ?_⟩
  have hm (q : W.Assignments × Raw) (hb : b.1 ∈ W.links) : patch W q b.1 = q.1 ⟨b,hb⟩ := dif_pos hb
  have hn (q : W.Assignments × Raw) (hb : b.1 ∉ W.links) : patch W q b.1 = q.2 b := by
    exact (gluedField_apply_of_notMem one_pos (S:= ↑W.links)
      (fun _ he => mem_positiveLinks_iff.mpr (W.isPositive _ he)) q.1 _
      ⟨mem_positiveLinks_iff.mpr b.2,hb⟩).trans (raw_eval q.2 b)
  by_cases hb : b.1 ∈ W.links
  · rw [hm _ hb, hm _ hb]; rfl
  · rw [hn _ hb, hn _ hb]; rfl

variable (P : NormalLevelPair 1)
local notation "θ" => P.reflectSymmetry

theorem plus_op (e : Link 1) : plus P e.opposite ↔ plus P e := and_comm

theorem turn_height (x : Site) :
    P.normal ⬝ᵥ (P.reflectSymmetry.pointMap x : AmbientSpace) = 2 * P.level - P.normal ⬝ᵥ (x:AmbientSpace) := by
  exact ReflectionIdentities.dotProduct_reflectAcross (dotProduct_dualVector P.normal_mem) P.level x

theorem plus_turn (e : Link 1) : plus P (P.reflectSymmetry.linkMap e) ↔
    P.normal ⬝ᵥ (e.initial : AmbientSpace) ≤ P.level ∧ P.normal ⬝ᵥ (e.terminal : AmbientSpace) ≤ P.level := by
  change (P.level ≤ P.normal ⬝ᵥ (P.reflectSymmetry.pointMap e.initial : AmbientSpace) ∧
    P.level ≤ P.normal ⬝ᵥ (P.reflectSymmetry.pointMap e.terminal : AmbientSpace)) ↔ _
  rw [turn_height,turn_height]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem wall_link {e : Link 1} (h : plus P e) (h' : plus P (P.reflectSymmetry.linkMap e)) :
    P.reflectSymmetry.linkMap e = e := by
  have he (x : Site) (hx : P.normal ⬝ᵥ (x:AmbientSpace) = P.level) : P.reflectSymmetry.pointMap x = x := by
    apply Subtype.ext
    change reflectAcross P.normal P.level (x:AmbientSpace) = x; simp [reflectAcross,hx]
  obtain ⟨ha,hb⟩ := (plus_turn P e).mp h'
  exact Link.ext (he e.initial (ha.antisymm h.1)) (he e.terminal (hb.antisymm h.2))

def turnAct (r : LatticeSymmetry 1) (S : Link 1 → Prop) (a y : Raw) : Raw := fun b => if S b.1 then
    if he : (r.linkMap b.1).IsPositivelyOriented then a ⟨_,he⟩ * y b
    else y b * (a ⟨_,Link.opposite_positive_of_not he⟩)⁻¹
  else y b * (a b)⁻¹

theorem turnAct_map (r : LatticeSymmetry 1) (S : Link 1 → Prop) (a : Raw) :
    MeasurePreserving (turnAct r S a) (haarPi Bond) (haarPi Bond) := by
  have := pi_haar Bond
  let L : Raw := fun b => if S b.1 then
    if he : (r.linkMap b.1).IsPositivelyOriented then a ⟨_,he⟩ else 1 else 1
  let R : Raw := fun b => if S b.1 then
    if he : (r.linkMap b.1).IsPositivelyOriented then 1
    else (a ⟨_,Link.opposite_positive_of_not he⟩)⁻¹ else (a b)⁻¹
  have h : turnAct r S a = (· * R) ∘ (L * ·) := by
    funext y b; simp only [turnAct,L,R,Function.comp_apply, Pi.mul_apply]
    split_ifs <;> simp
  rw [h]; have := haarPi_isMulRightInvariant Bond
  exact (measurePreserving_mul_right (haarPi Bond) R).comp (measurePreserving_mul_left _ L)

theorem turnAct_eval (r : LatticeSymmetry 1) (S : Link 1 → Prop) (a y : Raw)
    (e : Link 1) (b : Bond) (he : r.linkMap e = b.1) (hs : S e) (hs' : S e.opposite) :
    gaugeFieldOfPositive one_pos (turnAct r S a y) e = a b * gaugeFieldOfPositive one_pos y e := by
  by_cases h : e.IsPositivelyOriented
  · rw [raw_eval _ ⟨e,h⟩, raw_eval y ⟨e,h⟩]; simp only [turnAct,if_pos hs]
    have hb : (r.linkMap e).IsPositivelyOriented := by rw [he]; exact b.2
    rw [dif_pos hb,show (⟨_,hb⟩ : Bond) = b from Subtype.ext he]
  · have hp := Link.opposite_positive_of_not h
    have hf : r.linkMap e.opposite = b.1.opposite := congrArg Link.opposite he
    have hn : ¬(r.linkMap e.opposite).IsPositivelyOriented :=
      by rw [hf]; exact Link.opposite_not_positive_of_ne_zero one_ne_zero b.2
    apply inv_injective
    rw [← (gaugeFieldOfPositive one_pos _).2 e,mul_inv_rev,
      ← (gaugeFieldOfPositive one_pos y).2 e, raw_eval _ ⟨e.opposite,hp⟩, raw_eval y ⟨e.opposite,hp⟩]
    simp only [turnAct,if_pos hs',dif_neg hn]
    rw [show (⟨_,Link.opposite_positive_of_not hn⟩ : Bond) = b from Subtype.ext (congrArg Link.opposite hf)]

theorem pullback_pres (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    (r s : LatticeSymmetry 1) (hinv : Function.LeftInverse s.linkMap r.linkMap) :
    MeasurePreserving r.pullbackField (gaugeFieldHaarMeasure one_pos) (gaugeFieldHaarMeasure one_pos) := by
  refine ⟨(LatticeSymmetry.continuous_pullbackField _).measurable, ?_⟩
  rw [gaugeFieldHaarMeasure,Measure.map_map (LatticeSymmetry.continuous_pullbackField _).measurable (ext_cont h).measurable]
  apply field_map h _ ((LatticeSymmetry.continuous_pullbackField _).measurable.comp (ext_cont h).measurable)
  exact fun a => ⟨_,turnAct_map s (fun _ => True) a,fun y b =>
    turnAct_eval s _ a y _ b (hinv b.1) trivial trivial⟩

theorem turn_map (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) : MeasurePreserving P.reflectSymmetry.pullbackField
    (gaugeFieldHaarMeasure one_pos) (gaugeFieldHaarMeasure one_pos) := pullback_pres h θ θ (turn_turn P)

abbrev Half := Raw × Raw × Raw

/-- On each side read a whole field. On crossing links take the product on
positive orientations first, so reversing a link inverts the whole product. -/
def joint (u : Half) (e : Link 1) : specialUnitary :=
  if plus P e then
    if plus P (P.reflectSymmetry.linkMap e) then gaugeFieldOfPositive one_pos u.1 e
    else gaugeFieldOfPositive one_pos u.2.1 e
  else if plus P (P.reflectSymmetry.linkMap e) then gaugeFieldOfPositive one_pos u.2.2 (P.reflectSymmetry.linkMap e)
  else gaugeFieldOfPositive one_pos (u.2.2⁻¹ * u.2.1) e

def join (u : Half) : Field :=
  ⟨joint P u, by
    intro e
    simp only [joint,
      show P.reflectSymmetry.linkMap e.opposite = (P.reflectSymmetry.linkMap e).opposite from rfl, plus_op]
    split_ifs <;> exact (gaugeFieldOfPositive one_pos _).2 _⟩

private theorem join_apply (u : Half) (e : Link 1) : join P u e = joint P u e := rfl

theorem join_cont (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) : Continuous (join P) := by
  have he (e : Link 1) : Continuous fun u : Raw => gaugeFieldOfPositive one_pos u e :=
    ((continuous_apply e).comp continuous_subtype_val).comp (ext_cont h)
  suffices hc : Continuous (joint P) from continuous_induced_rng.2 hc
  refine continuous_pi fun e => ?_; simp only [joint]; split_ifs
  · exact (he e).comp continuous_fst
  · exact (he e).comp (continuous_fst.comp continuous_snd)
  · exact (he _).comp (continuous_snd.comp continuous_snd)
  · exact (he e).comp ((continuous_snd.comp continuous_snd).inv.mul (continuous_fst.comp continuous_snd))

def cubeLaw := (haarPi Bond).prod ((haarPi Bond).prod (haarPi Bond))
instance : IsProbabilityMeasure cubeLaw := by unfold cubeLaw; infer_instance

theorem join_map (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) :
    cubeLaw.map (join P) = gaugeFieldHaarMeasure one_pos := by
  have := pi_haar Bond
  apply field_map h _ (join_cont P h).measurable; intro a
  let C : Raw := fun b => if plus P b.1 then a b else 1
  refine ⟨_,(measurePreserving_mul_left (haarPi Bond) a).prod
    ((measurePreserving_mul_left (haarPi Bond) C).prod (turnAct_map θ (plus P) a)),fun u b => ?_⟩
  simp only [join_apply,joint,raw_eval,Prod.map_fst,Prod.map_snd,Pi.mul_apply,Pi.inv_apply,C]
  by_cases hb : plus P b.1
  · simp only [if_pos hb]; split <;> rfl
  simp only [if_neg hb]; by_cases hm : plus P (P.reflectSymmetry.linkMap b.1)
  · simp only [if_pos hm]; exact turnAct_eval θ _ a u.2.2 _ b (turn_turn P b.1) hm ((plus_op P _).mpr hm)
  · simp [hm,turnAct,hb,mul_assoc]

open Matrices
open PeriodicLattice (coordVec)
def swap : C(Half,Half) := ⟨fun u => (u.1,u.2.2,u.2.1),
    continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))⟩

def side {α : Type} (f : Half → α) := ∀ z x y y', f (z,x,y) = f (z,x,y')

theorem join_plus {e : Link 1} (he : plus P e) (u : Half) :
    join P u e = (if plus P (P.reflectSymmetry.linkMap e) then gaugeFieldOfPositive one_pos u.1 e
      else gaugeFieldOfPositive one_pos u.2.1 e) := by simp only [join_apply, joint, if_pos he]

theorem join_mirror {e : Link 1} (he : plus P e) (u : Half) :
    join P u (P.reflectSymmetry.linkMap e) = join P (swap u) e := by
  by_cases hw : plus P (P.reflectSymmetry.linkMap e)
  · rw [wall_link P he hw,join_plus _ he,join_plus _ he,if_pos hw,if_pos hw]; rfl
  rw [join_plus _ he,if_neg hw]; change _ = gaugeFieldOfPositive one_pos u.2.2 e
  simp only [join_apply, joint, if_neg hw, turn_turn, if_pos he]

theorem join_side {e : Link 1} (he : plus P e) : side (fun u => join P u e) := by
  intro z x y y'; simp only [join_plus _ he]

theorem join_eval_cont (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) (e : Link 1) :
    Continuous fun u => join P u e := ((continuous_apply e).comp continuous_subtype_val).comp (join_cont P h)

def tr (g : specialUnitary) := (fullTrace (g:ComplexMatrix2)).re

theorem tr_inv (g : specialUnitary) : tr g⁻¹ = tr g := by
  simpa only using! congrArg Complex.re (Matrix.trace_conjTranspose (g : ComplexMatrix2))

theorem tr_rotate (g k : specialUnitary) : tr (g*k) = tr (k*g) :=
  congrArg Complex.re (Matrix.trace_mul_comm (g:ComplexMatrix2) (k:ComplexMatrix2))

def Kernel (p : Face) := (∀ U : Field, faceEnergy (P.reflectSymmetry.pullbackField U) p = faceEnergy U p) ∧
    ∃ g : C(Half,specialUnitary), side g ∧ ∀ u, tr (faceHolonomy (join P u) p) = tr (g u * (g (swap u))⁻¹)

theorem diagonal_kernel (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    {p : Face} (hd : DiagonalCutProperties P p) : Kernel P p := by
  obtain ⟨e,f,he,hh,ht⟩ := hd; refine ⟨fun U => ?_, ?_⟩
  · rw [faceEnergy, faceEnergy, ht _, ht U]; let a := U e * U f
    let b := U (P.reflectSymmetry.linkMap e) * U (P.reflectSymmetry.linkMap f)
    have heq (x) : P.reflectSymmetry.pullbackField U (P.reflectSymmetry.linkMap x) = U x := congrArg U (turn_turn P x)
    rw [heq, heq]
    have htr : tr (b * a⁻¹) = tr (a * b⁻¹) := by rw [show b*a⁻¹ = (a*b⁻¹)⁻¹ by group,tr_inv]
    exact congrArg (fun r : ℝ => 1 - 1/2*r) htr
  · refine ⟨⟨fun u => join P u e * join P u f, (join_eval_cont P hf e).mul (join_eval_cont P hf f)⟩,
      fun z x y y' => congrArg₂ (· * ·) (join_side P he z x y y') (join_side P hh z x y y'), fun u => ?_⟩
    have htr := ht (join P u); rw [join_mirror P he,join_mirror P hh] at htr; exact htr

def rising (x : Site) (i : Fin 4) : Bond := ⟨Link.forwardFrom x i, i, add_sub_cancel_left _ _⟩

theorem rising_cross (h : HeightIncrementAlongLinks P.normal) {i : Fin 4}
    (hn : P.normal = coordVec i) {x : Site} (hx : linearHeight P.normal x = P.level - 1/2)
    (u : Half) : crossingHolonomy i (join P u) x = (u.2.2 (rising x i))⁻¹ * u.2.1 (rising x i) := by
  let e := rising x i
  have hn' : P.normal i = 1 := by simp [hn,coordVec]
  have ht := h x i; rw [hx,hn',linearHeight] at ht
  have h₁ : ¬ plus P e.1 := fun he => absurd he.1 (by
    change ¬ P.level ≤ linearHeight P.normal x; linarith)
  have h₂ : ¬ plus P (P.reflectSymmetry.linkMap e.1) := fun he => absurd ((plus_turn P _).mp he).2 (by
    change ¬ P.normal ⬝ᵥ (↑(x + axisStep 1 i) : AmbientSpace) ≤ P.level; linarith)
  change join P u e.1 = _; simp only [join_apply, joint, if_neg h₁, if_neg h₂, raw_eval]; rfl

theorem axis_kernel (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    (htp : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (h : HeightIncrementAlongLinks P.normal)
    {i j : Fin 4} {p : Face} (hn : P.normal = coordVec i) (hb : HasBaseEdgeAtLevel P.normal P.level j p)
    (ha : AxisCutProperties P i j p) : Kernel P p := by
  obtain ⟨hs,heq,ht⟩ := ha
  let b := lowerCutLink j p; let c := upperCutLink i j p
  have hc : P.reflectSymmetry.linkMap b = c := heq
  have hd : P.reflectSymmetry.linkMap c = b := by rw [← hc,turn_turn]
  have hm : plus P c := by
    rw [← hc,plus_turn]; have h₁ : P.normal ⬝ᵥ (b.initial:AmbientSpace) = P.level-1/2 := hb.1
    have h₂ : P.normal ⬝ᵥ (b.terminal:AmbientSpace) = P.level-1/2 := hb.2
    constructor <;> linarith
  refine ⟨fun U => ?_, ?_⟩
  · have hp : P.reflectSymmetry.plaquetteMap p = p := by
      apply ((htp θ).1 p).1.unique ((htp θ).1 p).2
      have hset : p.cornerSet = {b.initial,c.initial,c.terminal,b.terminal} := hs
      have h₁ : P.reflectSymmetry.pointMap b.initial = c.initial := congrArg Link.initial hc
      have h₂ : P.reflectSymmetry.pointMap b.terminal = c.terminal := congrArg Link.terminal hc
      have h₃ : P.reflectSymmetry.pointMap c.initial = b.initial := congrArg Link.initial hd
      have h₄ : P.reflectSymmetry.pointMap c.terminal = b.terminal := congrArg Link.terminal hd
      rw [hset]; simp only [Set.image_insert_eq,Set.image_singleton,h₁,h₂,h₃,h₄]
      ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    simpa only [hp] using! congrFun ((htp θ).2.2.2.1 p) U
  · let s := rising p.corner i; let t := rising (p.corner + axisStep 1 j) i
    let g : C(Half,specialUnitary) := ⟨fun u => u.2.1 s * join P u c * (u.2.1 t)⁻¹,
       (((continuous_apply _).comp (continuous_fst.comp continuous_snd)).mul
        (join_eval_cont P hf c)).mul ((continuous_apply _).comp (continuous_fst.comp continuous_snd)).inv⟩
    refine ⟨g, fun z x y y' => ?_,fun u => ?_⟩
    · exact congrArg (fun v => x s * v * (x t)⁻¹) (join_side P hm z x y y')
    · have he : join P u b = join P (swap u) c := by simpa only [hd] using join_mirror P hm u
      have hh := ht (join P u)
      rw [rising_cross P h hn hb.1,rising_cross P h hn hb.2,
        show join P u (lowerCutLink j p) = join P (swap u) c from he] at hh
      refine Eq.trans hh ?_
      change tr ((u.2.2 s)⁻¹ * u.2.1 s * join P u c * ((u.2.2 t)⁻¹ * u.2.1 t)⁻¹ *
        (join P (swap u) c)⁻¹) = tr (u.2.1 s * join P u c * (u.2.1 t)⁻¹ * (u.2.2 s * join P (swap u) c * (u.2.2 t)⁻¹)⁻¹)
      rw [mul_inv_rev,inv_inv]; simp only [mul_assoc]
      rw [tr_rotate]; simp only [mul_inv_rev,inv_inv,mul_assoc]

theorem has_kernel (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    (htp : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1)
    (h : LinksAndCutPlaquettesAtLevel) (p : Face) (hp : IsCutBy p P.normal P.level) : Kernel P p := by
  rcases (h P).2 p hp with hd | ⟨i,j,hn,hbase,haxis⟩
  · exact diagonal_kernel P hf hd
  · exact axis_kernel P hf htp (h P).1 hn hbase haxis

theorem integrable_compact {X E : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem base_positive : PositiveAt swap (fun F => side F) (continuousExpectation cubeLaw) 1 := by
  apply product_positive (haarPi Bond) (haarPi Bond) (fun z x y => (z,x,y))
  · intro F; change (∫ u, F u ∂(haarPi Bond).prod ((haarPi Bond).prod (haarPi Bond))) = _
    rw [integral_prod _ (integrable_compact (μ := cubeLaw) F.continuous)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact integral_prod _ (integrable_compact (F.continuous.comp (continuous_const.prodMk continuous_id)))
  · exact @fun F hF => ⟨fun z x => F (z,x,x),fun z x y => ⟨hF z x y x,hF z y x y⟩⟩

def reads (F : Field → ℂ) := ∀ U V : Field, (∀ e, plus P e → U e = V e) → F U = F V

theorem single_wall (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos)
    (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (h : LinksAndCutPlaquettesAtLevel) {Q : Finset Face}
    (hQ : ∀ p ∈ Q, IsCutBy p P.normal P.level) {β : ℝ} (hb : 0 ≤ β)
    {F : Field → ℂ} (hF : Continuous F) (hs : reads P F) : 0 ≤ ∫ U, (Real.exp (-β * ∑ p ∈ Q, faceEnergy U p) : ℂ) *
      (F U * conj (F (P.reflectSymmetry.pullbackField U))) ∂gaugeFieldHaarMeasure one_pos := by
  choose! g hg he using fun p hp => (has_kernel P hf ht h p (hQ p hp)).2
  have hw := base_positive.faces g hb Q (by
    intro p hp G hG w z x y y'
    change G (z,x,y) * ReflectionPositivity.CrossingWeight.wordMonomial w (g p (z,x,y)) =
      G (z,x,y') * ReflectionPositivity.CrossingWeight.wordMonomial w (g p (z,x,y'))
    rw [hG z x y y',hg p hp z x y y'])
  let G : C(Half,ℂ) := ⟨fun u => F (join P u),hF.comp (join_cont P hf)⟩
  have hd : side G := fun z x y y' => hs _ _ (fun e h => join_side P h z x y y')
  have hopen := hw G hd; rw [one_mul] at hopen
  have heq (u : Half) : (Real.exp (-β * ∑ p ∈ Q, faceEnergy (join P u) p) : ℂ) =
        (Real.exp (-β * (Q.card:ℝ)) : ℂ) * (∏ p ∈ Q, W swap (g p) β) u := by
    let v (p : Face) := β / 2 * tr (g p u * (g p (swap u))⁻¹)
    have hv : -β * ∑ p ∈ Q, faceEnergy (join P u) p = -β * (Q.card:ℝ) + ∑ p ∈ Q, v p := by
      rw [show -β * (Q.card:ℝ) = ∑ _p ∈ Q, -β by simp [mul_comm], ← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      change -β * (1-1/2 * tr (faceHolonomy (join P u) p)) = -β+v p; rw [he p hp]
      unfold v; ring
    rw [hv,Real.exp_add,Complex.ofReal_mul,Real.exp_sum,Complex.ofReal_prod,ContinuousMap.prod_apply]; rfl
  have hc : Continuous (fun U : Field => (Real.exp (-β * ∑ p ∈ Q, faceEnergy U p) : ℂ) *
      (F U * conj (F (P.reflectSymmetry.pullbackField U)))) := by
    refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)))).mul
        (hF.mul (Complex.continuous_conj.comp (hF.comp (LatticeSymmetry.continuous_pullbackField _))))
    exact continuous_faceEnergy p
  rw [← join_map P hf,integral_map (join_cont P hf).measurable.aemeasurable hc.aestronglyMeasurable]
  have hx u : F (P.reflectSymmetry.pullbackField (join P u)) = F (join P (swap u)) :=
    hs _ _ (fun e he => join_mirror P he u)
  simp_rw [heq,hx,mul_assoc]
  rw [integral_const_mul]; exact mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le) hopen
end YangMills.Construction.NormalFamilies.OpenCylinder
end
