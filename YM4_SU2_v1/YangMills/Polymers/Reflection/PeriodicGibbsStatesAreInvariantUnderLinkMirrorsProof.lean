import YangMills.Gibbs.Reflection.CrossingWeightExpansionHolds
import YangMills.Gibbs.Fields.PeriodGroupsAndCompactness
import YangMills.Gibbs.Fields.EquilibriumEquationsGaugeInvarianceAndCompactnessProof
import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
import YangMills.Gibbs.Fields.PositivityAtAMirrorExtendsFromContinuousLocalObservablesProof
import YangMills.Gibbs.Reflection.PeriodicGibbsStatesAreInvariantUnderLinkMirrors
open scoped ComplexConjugate Classical NNReal Matrix ComplexOrder


/-! The Wilson kernel detects every entry word. A single-link change of variables
then recovers the fluxes across a time slice from the law above it. Gauge invariance
supplies the temporal links, so repeating the argument determines the full Gibbs law. -/
namespace PeriodicWilson.WordBoundary
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A functional annihilating a continuous Gram kernel with positive weights
annihilates each of its feature functions. This works for complex signed functionals. -/
theorem all_features_zero (a : I → ℝ) (ha : ∀ i, 0 < a i) (hs : Summable a) (f : I → C(X,ℂ))
    (hf : ∀ i, ‖f i‖ ≤ 1) (K : X → C(X,ℂ)) (hk : ∀ x, HasSum (fun i => ((a i : ℂ) * f i x) • star (f i)) (K x))
    (D : C(X,ℂ) →L[ℂ] ℂ) (hD : ∀ x, D (K x) = 0) : ∀ i, D (star (f i)) = 0 := by
  let t : I → C(X,ℂ) := fun i => ((a i : ℂ) * D (star (f i))) • f i
  have hbound (i : I) : ‖D (star (f i))‖ ≤ ‖D‖ :=
    (D.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (hf i) (norm_nonneg D))
  have htt : Summable t := Summable.of_norm_bounded (hs.mul_right ‖D‖) fun i => by
    simp only [t,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha i)]
    exact (mul_le_of_le_one_right (by positivity [ha i]) (hf i)).trans (mul_le_mul_of_nonneg_left (hbound i) (ha i).le)
  have hz : ∑' i, t i = 0 := by
    ext x; change (∑' i, t i) x = 0
    have he := (ContinuousMap.evalCLM ℂ x).hasSum htt.hasSum
    change HasSum (fun i => t i x) ((∑' i, t i) x) at he
    apply he.unique; simpa [t,hD,mul_assoc,mul_left_comm,mul_comm] using D.hasSum (hk x)
  have hstar := htt.hasSum.star; rw [hz,star_zero] at hstar
  have hr : HasSum (fun i => a i * ‖D (star (f i))‖ ^ 2) 0 := by
    convert (Complex.hasSum_re (D.hasSum hstar)) using 1
    · funext i; simp [t,star_smul,smul_eq_mul,mul_assoc,Complex.conj_mul',Complex.sq_norm]
      left; rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  rw [hasSum_zero_iff_of_nonneg (fun i => mul_nonneg (ha i).le (sq_nonneg _))] at hr
  exact fun i => by simpa [(ha i).ne'] using congrFun hr i

end PeriodicWilson.WordBoundary

namespace YangMills.Construction.TransferOperators
open InfiniteLattice
noncomputable def level (μ : Fin 4) (x : LatticePoint 1) : ℤ := ⌊(x : AmbientSpace) μ⌋
theorem level_cast (μ : Fin 4) (x : LatticePoint 1) : ((level μ x : ℤ) : ℝ) = (x : AmbientSpace) μ := by
  obtain ⟨n, hn⟩ := x.2; rw [level, hn μ, mul_one, Int.floor_intCast]
end YangMills.Construction.TransferOperators

noncomputable section
open MeasureTheory Set
namespace YangMills.Construction.TransferOperators.PeriodicGibbsLinkSymmetry
open InfiniteLattice Matrices.ComplexMatrix2 NormalFamilies
open PeriodicLattice (coordVec)
local notation "X" => GaugeField 1
local notation "G" => specialUnitary
local notation "Test" => C(X, ℂ)
local notation "Bond" => C(X,G)
open scoped Pointwise in
/-- Annihilating a multiplicative family and its conjugates suffices to annihilate every
continuous function constant on the fibers of that family. -/
theorem determines {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (D : C(Y, ℂ) →L[ℂ] ℂ)
    (P : C(Y, ℂ) → Prop) (h1 : P 1) (hm : ∀ {F H}, P F → P H → P (F * H)) (hs : ∀ {F}, P F → P (star F))
    (hz : ∀ F, P F → D F = 0) (F : C(Y, ℂ)) (he : ∀ x y, (∀ H, P H → H x = H y) → F x = F y) : D F = 0 := by
  let M : Submonoid C(Y, ℂ) := { carrier := {F | P F}, mul_mem' := hm, one_mem' := h1 }
  let A := StarAlgebra.adjoin ℂ (M : Set C(Y,ℂ))
  let e : C(Y, M → ℂ) := ⟨fun y i => i.1 y, continuous_pi fun i => i.1.continuous⟩
  let Z := Set.range e
  have : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_range e.continuous)
  let q : C(Y,Z) := ⟨Set.rangeFactorization e,e.continuous.rangeFactorization⟩
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous Set.rangeFactorization_surjective q.continuous
  let B := A.comap (ContinuousMap.compStarAlgHom' ℂ ℂ q)
  have hsep : B.SeparatesPoints := by
    intro x y h; obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext h)
    let f : C(Z,ℂ) := ⟨fun z => z.val i, (continuous_apply _).comp continuous_subtypeVal⟩
    have hf : f.comp q ∈ A := StarAlgebra.subset_adjoin ℂ _ i.2; exact ⟨f,⟨f,hf,rfl⟩,hi⟩
  have hle : A.toSubalgebra.toSubmodule ≤ LinearMap.ker D.toLinearMap := by
    have hstar : star (M : Set C(Y,ℂ)) ⊆ M := fun f hf => by change P f; simpa using hs (show P (star f) from hf)
    unfold A
    rw [StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hstar, Submonoid.closure_eq, Submodule.span_le]
    exact fun f hf => hz f hf
  have hf : Function.FactorsThrough F q := fun {_ _} h => he _ _ fun H hH => congrFun (congrArg Subtype.val h) ⟨H,hH⟩
  have hmem : hq.lift F hf ∈ closure (B : Set C(Z,ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]
    trivial
  have hz' : D ((hq.lift F hf).comp q) = 0 := closure_minimal (fun f hh => show D (f.comp q) = 0 from hle hh)
      (D.comp (ContinuousMap.compCLM ℂ ℂ q)).isClosed_ker hmem
  rwa [hq.lift_comp] at hz'
section
open ReflectionPositivity.CrossingWeight
def appendWord (s t : EntryLabelSequence) : EntryLabelSequence := ⟨s.1+t.1,Fin.append s.2 t.2⟩
def flipWord (s : EntryLabelSequence) : EntryLabelSequence := ⟨s.1,fun i => ((s.2 i).1,(s.2 i).2.1,!(s.2 i).2.2)⟩

theorem apply_appendWord (s t : EntryLabelSequence) (v : specialUnitary) :
    wordMonomial (appendWord s t) v = wordMonomial s v * wordMonomial t v := by
  change (∏ i : Fin (s.1+t.1),entryValue (Fin.append s.2 t.2 i) v) = _
  rw [Fin.prod_univ_add]; simp only [Fin.append_left,Fin.append_right,wordMonomial]
theorem apply_flipWord (s : EntryLabelSequence) (v : specialUnitary) :
    wordMonomial (flipWord s) v = conj (wordMonomial s v) := by
  simp only [flipWord,wordMonomial,map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
  rcases e : s.2 i with ⟨a,b,d⟩
  cases d <;> simp [entryValue]


def sectionWeight (β : ℝ) (g : G) : C(G,ℂ) := pairedWeight ⟨fun _ => g, continuous_const⟩ ⟨id, continuous_id⟩ β

def kernel (β : ℝ) (g : G) : C(G,ℂ) := (↑(Real.exp (-β)) : ℂ) • sectionWeight β g

theorem kernel_eq (β : ℝ) (g h : G) : kernel β g h =
    ↑(Real.exp (-β + β / 2 * (fullTrace ((g * h⁻¹ : G) : Matrices.ComplexMatrix2)).re)) := by
  rw [Real.exp_add,Complex.ofReal_mul]; rfl

theorem kernel_total {β : ℝ} (hβ : 0 < β) (d : C(G,ℂ) →L[ℂ] ℂ) (hd : ∀ g, d (kernel β g) = 0) : d = 0 := by
  let f (w) : C(G,ℂ) := ⟨wordMonomial w,continuous_wordMonomial w⟩
  have hp (w : EntryLabelSequence) : 0 < wordCoeff β w := by unfold wordCoeff; positivity
  have hs := (hasSum_wordCoeff hβ.le).summable
  have hf (w) : ‖f w‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (norm_wordMonomial_le w)
  have hk (g : G) : HasSum (fun w => ((wordCoeff β w : ℂ) * f w g) • star (f w)) (sectionWeight β g) := by
    refine hasSum_pairedWeight hβ.le (⟨fun _ => g, continuous_const⟩ : C(G,G)) ⟨id, continuous_id⟩ ?_
    exact fun _ _ => rfl
  have hz := _root_.PeriodicWilson.WordBoundary.all_features_zero _ hp hs f hf _ hk d (fun g => by
    have h := hd g; rw [kernel,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  have flip (w) : f (flipWord w) = star (f w) := ContinuousMap.ext (apply_flipWord w)
  refine ContinuousLinearMap.ext fun F => ?_
  refine determines d (fun H => ∃ w, f w = H)
    ⟨⟨0,Fin.elim0⟩, ContinuousMap.ext fun _ => by simp [f, wordMonomial]⟩ ?_ ?_ ?_ F ?_
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨appendWord v w,ContinuousMap.ext (apply_appendWord v w)⟩
  · rintro _ ⟨w,rfl⟩; exact ⟨_,flip w⟩
  · rintro _ ⟨w,rfl⟩; simpa only [flip,star_star] using hz (flipWord w)
  · refine @fun x y eq => congrArg F (Subtype.ext (Matrix.ext fun i j => ?_))
    let w : EntryLabelSequence := ⟨1,fun _ => (i,j,true)⟩; simpa [f,w,wordMonomial,entryValue] using eq _ ⟨w,rfl⟩
end
def Reads (R : X → X → Prop) (F : Test) : Prop := ∀ U V, R U V → F U = F V

theorem bond_ext {x y : G} (h : ∀ f : C(G,ℂ), f x = f y) : x = y := Subtype.ext (Matrix.ext fun i j =>
    h ⟨fun g => (g : Matrices.ComplexMatrix2) i j, Continuous.matrix_elem continuous_subtypeVal i j⟩)

variable [CompactSpace X]
structure Known (D : Test →L[ℂ] ℂ) (R : X → X → Prop) : Prop where
  test : ∀ F, Reads R F → D F = 0
  sep : ∀ U V, (∀ F, Reads R F → F U = F V) → R U V

variable {D : Test →L[ℂ] ℂ} {R : X → X → Prop}
theorem Known.enlarge {I : Type} (h : Known D R) (K : I → Bond) (step : ∀ (i : I) (s : Finset I),
    i ∉ s → ∀ S : X → X → Prop, (∀ U V, S U V ↔ R U V ∧ ∀ j ∈ s, K j U = K j V) → Known D S → ∀ F,
    Reads S F → ∀ g : C(G,ℂ), D (F * g.comp (K i)) = 0) : Known D (fun U V => R U V ∧ ∀ i, K i U = K i V) := by
  let S (s : Finset I) (U V : X) := R U V ∧ ∀ j ∈ s, K j U = K j V
  have finite (s : Finset I) : Known D (S s) := by
    induction s using Finset.induction_on with
    | empty => simpa [S] using h
    | insert i s hi ih =>
      have split (U V) : S (insert i s) U V ↔ S s U V ∧ K i U = K i V := by simp [S,and_left_comm,and_comm]
      let P (H : Test) := ∃ F, Reads (S s) F ∧ ∃ g : C(G,ℂ), H = F * g.comp (K i)
      have base {F} (hf : Reads (S s) F) : P F := ⟨F,hf,1,(mul_one _).symm⟩
      have sep (U V) (eq : ∀ F, P F → F U = F V) : S (insert i s) U V := by
        refine (split _ _).mpr ⟨ih.sep _ _ (fun F hf => eq F (base hf)), bond_ext fun g => ?_⟩
        exact eq (g.comp (K i)) ⟨1,fun _ _ _ => rfl,g,(one_mul _).symm⟩
      refine ⟨@fun F hf => ?_, @fun U V eq => ?_⟩
      · refine determines D P (base (fun _ _ _ => rfl)) ?_ ?_ ?_ F fun U V eq => hf _ _ (sep U V eq)
        · rintro _ _ ⟨a,ha,b,rfl⟩ ⟨c,hc,d,rfl⟩
          exact ⟨a*c, fun U V h => congrArg₂ (· * ·) (ha U V h) (hc U V h), b*d, (mul_mul_mul_comm _ _ _ _)⟩
        · rintro _ ⟨a,ha,b,rfl⟩; exact ⟨star a, fun U V h => congrArg star (ha U V h), star b, star_mul' _ _⟩
        · rintro _ ⟨a,ha,b,rfl⟩; exact step i s hi _ (fun _ _ => Iff.rfl) ih a ha b
      · refine sep _ _ fun F hf => eq _ ?_; obtain ⟨a,ha,b,rfl⟩ := hf
        intro u v huv; obtain ⟨hs,hk⟩ := (split _ _).mp huv
        exact congrArg₂ (· * ·) (ha _ _ hs) (congrArg b hk)
  let P (H : Test) := ∃ s, Reads (S s) H
  have sep (U V) (eq : ∀ F, P F → F U = F V) : R U V ∧ ∀ i, K i U = K i V := by
    have sub (s) := (finite s).sep U V (fun F hf => eq _ ⟨s,hf⟩)
    exact ⟨(sub ∅).1,fun i => (sub {i}).2 i (Finset.mem_singleton_self _)⟩
  refine ⟨@fun F hf => ?_, @fun U V eq => ?_⟩
  · refine determines D P ⟨∅,fun _ _ _ => rfl⟩ ?_ ?_ ?_ F fun U V eq => hf _ _ (sep U V eq)
    · rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      refine ⟨s ∪ t,fun U V h => congrArg₂ (· * ·) (hs U V ⟨h.1,fun i hi =>
        h.2 _ (Finset.mem_union_left _ hi)⟩) (ht U V ⟨h.1,fun i hi =>
        h.2 _ (Finset.mem_union_right _ hi)⟩)⟩
    · rintro a ⟨s,hs⟩; exact ⟨s,fun U V h => congrArg star (hs _ _ h)⟩
    · rintro a ⟨s,hs⟩; exact (finite s).test _ hs
  · exact sep U V fun F ⟨_,hs⟩ => eq F fun u v h => hs u v ⟨h.1,fun i _ => h.2 i⟩
section
omit [CompactSpace X]
local notation "Site" => LatticePoint 1
open Link (forwardFrom)
variable {μ : Fin 4} {j : ℤ}

theorem level_next (μ : Fin 4) (x : Site) (r : Fin 4) :
    level μ (x + axisStep 1 r) = level μ x + if μ = r then 1 else 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [level_cast,Int.cast_add,level_cast]; simp [axisStep,Pi.single_apply]

def upper (μ : Fin 4) (j : ℤ) (U V : X) : Prop := ∀ x r, j ≤ level μ x → U (forwardFrom x r) = V (forwardFrom x r)

def bond (x : Site) (r : Fin 4) : Bond :=
  ⟨fun U => U (forwardFrom x r), (continuous_apply _).comp continuous_subtypeVal⟩

theorem forward_pos (x : Site) (r : Fin 4) : (forwardFrom x r).IsPositivelyOriented := ⟨r,add_sub_cancel_left _ _⟩

theorem forward_inj {x y : Site} {r s : Fin 4} (h : forwardFrom x r = forwardFrom y s) : x = y ∧ r = s := by
  have ht : x + axisStep 1 r = y + axisStep 1 s := congrArg Link.terminal h
  have e : x = y := congrArg Link.initial h
  subst y; exact ⟨rfl,axisStep_injective_of_ne_zero one_ne_zero (add_left_cancel ht)⟩

@[ext] structure Edge (μ : Fin 4) (j : ℤ) where
  x : Site
  r : Fin 4
  base : level μ x = j
  tangent : μ ≠ r

namespace Edge
variable (e : Edge μ j)
def slot := forwardFrom (e.x + axisStep 1 μ) e.r
def window : LinkWindow 1 := open Classical in
  ⟨{e.slot},by simpa [slot] using forward_pos (e.x + axisStep 1 μ) e.r⟩
def face := CutoffLattice.faceOfPair e.x μ e.r e.tangent
def flux : Bond := (bond e.x μ)⁻¹ * bond e.x e.r * bond (e.x + axisStep 1 e.r) μ * (bond (e.x + axisStep 1 μ) e.r)⁻¹

theorem face_mem : e.face ∈ facesMeeting (e.window.links : Set (Link 1)) := by
  refine ⟨e.slot,?_,Finset.mem_singleton_self _⟩
  change e.slot ∈ e.face.edges; unfold face CutoffLattice.faceOfPair
  split <;> simp [ElementaryPlaquette.edges,CutoffLattice.face,slot]

theorem corner_known (p : ElementaryPlaquette 1) (hp : p ∈ facesMeeting (e.window.links : Set (Link 1)))
    (hne : p ≠ e.face) : j+1 ≤ level μ p.corner := by
  obtain ⟨b,hb,hw⟩ := hp
  obtain rfl : b = e.slot := Finset.mem_singleton.mp hw
  obtain ⟨y,r,s,hlt⟩ := p
  have he : level μ (e.x + axisStep 1 μ) = j+1 := by simp [level_next,e.base]
  simp only [slot,ElementaryPlaquette.linkSet,Set.mem_ofPred_eq,ElementaryPlaquette.edges,
    List.mem_cons,List.not_mem_nil,or_false] at hb
  change j+1 ≤ level μ y; by_contra hlow
  have across {a : Fin 4} (h : e.x + axisStep 1 μ = y + axisStep 1 a) : μ = a ∧ e.x = y := by
    have hm : μ = a := by
      by_contra hn; rw [h, level_next, ite_eq_right hn] at he; omega
    subst a; exact ⟨rfl, add_right_cancel h⟩
  rcases hb with h|h|h|h
  · exact hlow (by rw [← (forward_inj h).1, he])
  · obtain ⟨h₁,rfl⟩ := forward_inj h; obtain ⟨rfl,rfl⟩ := across h₁
    exact hne (by simp [face,CutoffLattice.faceOfPair,CutoffLattice.face,hlt])
  · obtain ⟨h₁,rfl⟩ := forward_inj h; obtain ⟨rfl,rfl⟩ := across h₁
    exact hne (by simp [face,CutoffLattice.faceOfPair,CutoffLattice.face,not_lt.mpr hlt.le])
  · exact hlow (by rw [← (forward_inj h).1, he])

theorem face_flux (U : X) : faceEnergy U e.face =
    1 - 1/2 * (fullTrace ((e.flux U : G) : Matrices.ComplexMatrix2)).re := by
  let a := U (forwardFrom e.x μ); let b := U (forwardFrom e.x e.r)
  let c := U (forwardFrom (e.x + axisStep 1 e.r) μ)
  let d := U e.slot; let v := b*c*d⁻¹
  have h1 : (fullTrace ((v * a⁻¹ : G) : Matrices.ComplexMatrix2)).re =
      (fullTrace ((e.flux U : G) : Matrices.ComplexMatrix2)).re := by
    have eq : e.flux U = a⁻¹ * v := by change a⁻¹ * b * c * d⁻¹ = a⁻¹ * (b * c * d⁻¹); simp only [mul_assoc]
    rw [eq]
    exact congrArg Complex.re (Matrix.trace_mul_comm (v : Matrices.ComplexMatrix2)
      ((a⁻¹ : G) : Matrices.ComplexMatrix2))
  unfold faceEnergy; rw [← h1]
  unfold face CutoffLattice.faceOfPair; split
  · have eq : a*d*c⁻¹*b⁻¹ = (v*a⁻¹)⁻¹ := by simp [v,mul_assoc]
    change 1-1/2 * (fullTrace ((a*d*c⁻¹*b⁻¹ : G) : Matrices.ComplexMatrix2)).re = _; rw [eq]
    change 1-1/2 * (Matrix.trace ((↑(v*a⁻¹) : Matrices.ComplexMatrix2).conjTranspose)).re = _
    rw [Matrix.trace_conjTranspose]; rfl
  · rfl

end Edge
open GibbsClassProof
variable {β : ℝ}
def turn (W : LinkWindow 1) (a : G) (U : X) := W.glue one_pos (fun b => a * U b) U
theorem turn_glue (W : LinkWindow 1) (a : G) (V : W.Assignments) (U : X) :
    turn W a (W.glue one_pos V U) = W.glue one_pos ((fun _ => a) * V) U := by
  refine eq_gluedField one_pos _ _ _ _ (fun b => ?_) (@fun b hb => ?_)
  · unfold turn; rw [glue_apply_of_mem _ _ _ _ b.2,glue_apply_of_mem _ _ _ _ b.2]; rfl
  · have hp := mem_positiveLinks_iff.mp hb.1
    unfold turn; rw [glue_apply_of_not_mem _ _ _ _ hp hb.2,glue_apply_of_not_mem _ _ _ _ hp hb.2]

theorem integrate_turn (hEq : GibbsClassStructure) (hβ : 0 < β) (W : LinkWindow 1)
    {ν : Measure X} (hν : ν ∈ gibbsClass one_pos β) (a : G) (F H : Test) (he : ∀ U, F U *
    (W.localWeight β U : ℂ) = H (turn W a U) * (W.localWeight β (turn W a U) : ℂ)) : (∫ U, F U ∂ν) = ∫ U, H U ∂ν := by
  have eq (L : Test) := (hEq 1 one_pos β hβ).1 W L (IsBoundedObservable.of_continuous L.continuous) ν hν
  rw [← eq F, ← eq H]; refine integral_congr_ae (ae_of_all _ fun U => ?_)
  unfold LinkWindow.conditionalExpectation; apply congrArg (· / _)
  have : W.haarProd.IsMulLeftInvariant := (pi_haar W.links).toIsMulLeftInvariant
  simp_rw [he,turn_glue]
  exact integral_mul_left_eq_self (μ := W.haarProd)
    (fun v => H (W.glue one_pos v U) * (W.localWeight β (W.glue one_pos v U) : ℂ)) (fun _ => a)

namespace Edge
variable (e : Edge μ j)

theorem turn_other (a : G) (U : X) {y r} (h : forwardFrom y r ≠ e.slot) : turn e.window a U (forwardFrom y r) =
    U (forwardFrom y r) := glue_apply_of_not_mem _ _ _ _ (forward_pos _ _) fun h' => h (Finset.mem_singleton.mp h')

theorem turn_upper (a : G) {U V : X} (h : upper μ (j+1) U V) :
    upper μ (j+1) (turn e.window a U) (turn e.window a V) := by
  intro y r hy; by_cases hm : forwardFrom y r ∈ e.window.links
  · unfold turn; rw [glue_apply_of_mem _ _ _ _ hm,glue_apply_of_mem _ _ _ _ hm]
    exact congrArg (a * ·) (h y r hy)
  have hn : forwardFrom y r ≠ e.slot := fun he => hm (Finset.mem_singleton.mpr he)
  rw [turn_other _ _ _ hn,turn_other _ _ _ hn,h y r hy]

theorem turn_flux (a : G) (U : X) (d : Edge μ j) : d.flux (turn e.window a U) =
      if d = e then d.flux U * a⁻¹ else d.flux U := by
  have hn {y r} (h : level μ y = j) : forwardFrom y r ≠ e.slot := fun he => by
    rw [(forward_inj he).1,level_next,e.base,ite_eq_left rfl] at h; omega
  have hnext : level μ (d.x + axisStep 1 d.r) = j := by simp [level_next,d.base,d.tangent]
  simp only [flux,ContinuousMap.mul_apply,ContinuousMap.inv_apply,bond,ContinuousMap.coe_mk,
    turn_other e a U (hn d.base), turn_other e a U (hn hnext)]
  split
  · rename_i he
    subst d; have h : forwardFrom (e.x + axisStep 1 μ) e.r ∈ e.window.links := Finset.mem_singleton_self _
    unfold turn; rw [glue_apply_of_mem _ _ _ _ h]; simp only [mul_inv_rev,mul_assoc]
  · rename_i hd
    suffices h : forwardFrom (d.x + axisStep 1 μ) d.r ≠ e.slot by rw [turn_other e _ _ h]
    intro he; obtain ⟨hx,hr⟩ := forward_inj he; exact hd (Edge.ext (add_right_cancel hx) hr)

theorem split_weight (hp : PlaquetteProperties 1) (β : ℝ) : ∃ A : Test, Reads (upper μ (j+1)) A ∧ (∀ U, A U ≠ 0) ∧
      ∀ U, (e.window.localWeight β U : ℂ) = A U * kernel β 1 (e.flux U) := by
  have hf := hp.2.2.2.2.2 e.window
  let s := hf.toFinset.erase e.face
  let A : Test := ⟨fun U => ↑(Real.exp (-β * ∑ p ∈ s, faceEnergy U p)),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ => continuous_faceEnergy_of_links
        (U := fun U : X => U.val) (fun b => (continuous_apply b).comp continuous_subtypeVal) p)))⟩
  refine ⟨A,?_,fun _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne',?_⟩
  · intro U V h
    have hs (p) (hp : p ∈ s) : faceEnergy U p = faceEnergy V p := by
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp; have hk := e.corner_known p (hf.mem_toFinset.mp hm) hne
      have hh (r) : j+1 ≤ level μ (p.corner + axisStep 1 r) := by rw [level_next]; split <;> omega
      unfold faceEnergy faceHolonomy; rw [h _ _ hk,h _ _ (hh _),h _ _ (hh _),h _ _ hk]
    simp only [A,ContinuousMap.coe_mk,Finset.sum_congr rfl hs]
  · intro U; have hin := hf.mem_toFinset.mpr e.face_mem
    rw [LinkWindow.localWeight,finsum_mem_eq_finite_toFinset_sum _ hf,
      ← Finset.sum_erase_add _ _ hin,mul_add,Real.exp_add,Complex.ofReal_mul,kernel_eq,one_mul,e.face_flux]
    congr 3
    change -β * _ = -β + β/2 * (Matrix.trace ((e.flux U : Matrices.ComplexMatrix2).conjTranspose)).re
    rw [Matrix.trace_conjTranspose]
    simp only [Complex.star_def,Complex.conj_re,fullTrace]; ring
end Edge
end
variable {μ : Fin 4} {j : ℤ} {β : ℝ} {ν ρ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
local notation "Δ" => continuousExpectation ν - continuousExpectation ρ

theorem learn_flux (hEq : GibbsClassStructure) (h₀ : GaugeFieldsAreLinkFamilies one_pos) (hp : PlaquetteProperties 1)
    (hβ : 0 < β) (hν : ν ∈ gibbsClass one_pos β) (hρ : ρ ∈ gibbsClass one_pos β) (h : Known (Δ) (upper μ (j+1))) :
    Known (Δ) (fun U V => upper μ (j+1) U V ∧ ∀ e : Edge μ j, e.flux U = e.flux V) := by
  apply h.enlarge Edge.flux; intro e s he S hS hs F hf g
  obtain ⟨A,ha,hn,hw⟩ := e.split_weight hp β; let K := (kernel β 1).comp e.flux
  have hk (U) : K U ≠ 0 := by
    unfold K
    rw [ContinuousMap.comp_apply,kernel_eq]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let G₀ : Test := ⟨fun U => F U / K U,F.continuous.div K.continuous hk⟩
  let d := (Δ).comp (((ContinuousLinearMap.mul ℂ Test) G₀).comp (ContinuousMap.compCLM ℂ ℂ e.flux))
  suffices hz : d = 0 by
    have eq : F * g.comp e.flux = G₀ * (kernel β 1 * g).comp e.flux := by
      ext U; change F U * _ = F U / K U * (K U * g (e.flux U))
      rw [← mul_assoc,div_mul_cancel₀ _ (hk U)]; rfl
    exact eq.symm ▸ DFunLike.congr_fun hz (kernel β 1 * g)
  apply kernel_total hβ; intro a; let t := turn e.window a⁻¹
  have ht : Continuous t := by
    exact ((h₀.2.2 e.window).comp ((continuous_pi fun b =>
      continuous_const.mul ((continuous_apply b.1).comp continuous_subtypeVal)).prodMk continuous_id))
  let B : Test := ⟨fun U => (F * A) (t U) / A U, ((F * A).continuous.comp ht).div A.continuous hn⟩
  have hb : Reads S B := by
    intro U V h; have hu := ((hS _ _).mp h).1
    have ht' : S (t U) (t V) := by
      refine (hS _ _).mpr ⟨e.turn_upper _ hu,fun d hd => ?_⟩
      have hne : d ≠ e := fun h => he (h ▸ hd); simp only [t,e.turn_flux,ite_eq_right hne,((hS _ _).mp h).2 d hd]
    simp only [B,ContinuousMap.coe_mk,ContinuousMap.mul_apply,hf _ _ ht',ha _ _ hu,
      ha (t U) (t V) (e.turn_upper a⁻¹ hu)]
  let L := G₀ * (kernel β a).comp e.flux
  have hi (U) : L U * (e.window.localWeight β U : ℂ) =
      B (turn e.window a U) * (e.window.localWeight β (turn e.window a U) : ℂ) := by
    have inv : t (turn e.window a U) = U := by
      change turn e.window a⁻¹ (e.window.glue one_pos (fun b => a * U b) U) = U
      rw [turn_glue]; symm
      exact eq_gluedField one_pos _ _ _ _ (fun b => (inv_mul_cancel_left a _).symm) (fun _ _ => rfl)
    have hK : kernel β 1 (e.flux (turn e.window a U)) = kernel β a (e.flux U) := by
      rw [e.turn_flux,ite_eq_left rfl,kernel_eq,kernel_eq,mul_inv_rev,inv_inv,one_mul]
    rw [hw,hw,hK]
    change F U / K U * kernel β a (e.flux U) * (A U * K U) =
      (F * A) (t (turn e.window a U)) / A (turn e.window a U) * (A (turn e.window a U) * kernel β a (e.flux U))
    rw [inv,ContinuousMap.mul_apply,← mul_assoc (_ / A _),div_mul_cancel₀ _ (hn _)]; field_simp [hk U]
  have eq {m : Measure X} [IsProbabilityMeasure m] (hm : m ∈ gibbsClass one_pos β) :
      continuousExpectation m L = continuousExpectation m B := integrate_turn hEq hβ _ hm a L B hi
  change continuousExpectation ν L - continuousExpectation ρ L = 0
  rw [eq hν, eq hρ]; exact hs.test B hb
omit [CompactSpace X] in
theorem haar_cancellation (d : C(G,ℂ) →L[ℂ] ℂ) (hd : d 1 = 0)
    (f : C(G,ℂ)) (h : ∀ a : G, d (f.comp ⟨fun b => b * a,continuous_id.mul continuous_const⟩) = d f) : d f = 0 := by
  have : haarProb.IsMulLeftInvariant := by unfold haarProb; infer_instance
  let L := (⟨fun p => f (p.2 * p.1),f.continuous.comp (continuous_snd.mul continuous_fst)⟩ : C(G × G, ℂ)).curry
  have hi := L.continuous.integrable_of_hasCompactSupport (μ := haarProb) (HasCompactSupport.of_compactSpace _)
  have he : (∫ a, L a ∂haarProb) = (∫ a, f a ∂haarProb) • (1 : C(G,ℂ)) := by
    ext b; refine ((ContinuousMap.evalCLM ℂ b).integral_comp_comm hi).symm.trans ?_
    change (∫ a, f (b*a) ∂haarProb) = _ * 1; rw [integral_mul_left_eq_self,mul_one]
  have hx (a) : d (L a) = d f := h a
  have e := d.integral_comp_comm hi; rw [he,map_smul,hd,smul_zero] at e
  simpa only [hx,integral_const,probReal_univ,one_smul] using e

local notation "Site" => LatticePoint 1
open Link (forwardFrom)
theorem learn_temporal (hEq : GibbsClassStructure) (hβ : 0 < β)
    (hν : ν ∈ gibbsClass one_pos β) (hρ : ρ ∈ gibbsClass one_pos β)
    (h : Known (Δ) (fun U V => upper μ (j+1) U V ∧ ∀ e : Edge μ j, e.flux U = e.flux V)) : Known (Δ) (upper μ j) := by
  let I := {x : Site // level μ x = j}
  let K (x : I) := (bond x.1 μ)⁻¹
  have heq : (fun U V => (upper μ (j+1) U V ∧ ∀ e : Edge μ j, e.flux U = e.flux V) ∧
      ∀ i : I, K i U = K i V) = upper μ j := by
    funext U V; apply propext
    have hn (x) (r) : level μ x ≤ level μ (x + axisStep 1 r) := by rw [level_next]; split <;> omega
    have hk (x) (hx : level μ x = j) : j+1 ≤ level μ (x + axisStep 1 μ) := by simp [level_next,hx]
    refine ⟨?_, fun hu => ?_⟩
    · rintro ⟨⟨hu,hf⟩,ht⟩ x r hx
      have hb (y) (hy : level μ y = j) : U (forwardFrom y μ) = V (forwardFrom y μ) := inv_injective (ht ⟨y,hy⟩)
      rcases hx.eq_or_lt with eq|lt
      · by_cases h : μ = r
        · exact h ▸ hb x eq.symm
        have hv := hf ⟨x,r,eq.symm,h⟩
        simp only [Edge.flux,ContinuousMap.mul_apply,ContinuousMap.inv_apply,bond,ContinuousMap.coe_mk,
          hb x eq.symm,hb (x+axisStep 1 r) (by simp [level_next,h,eq.symm]),
          hu _ r (hk x eq.symm),mul_left_inj,mul_right_inj] at hv
        exact hv
      · exact hu x r lt
    · refine ⟨⟨fun x r hx => hu x r (by omega),fun e => ?_⟩,fun i => congrArg Inv.inv (hu _ μ i.2.ge)⟩
      simp only [Edge.flux,ContinuousMap.mul_apply,ContinuousMap.inv_apply,bond,ContinuousMap.coe_mk,
        hu _ _ e.base.ge,hu _ _ (e.base.ge.trans (hn _ _))]
  rw [← heq]; apply h.enlarge K; intro i s hi S hS hs F hf f
  let d := (Δ).comp (((ContinuousLinearMap.mul ℂ Test) F).comp (ContinuousMap.compCLM ℂ ℂ (K i)))
  have hd : d 1 = 0 := by
    change (Δ) (F * 1) = 0; rw [mul_one]; exact hs.test _ hf
  refine haar_cancellation d hd f fun a => ?_
  let g : GaugeTransform 1 := ⟨fun x => if x = i.1 then a⁻¹ else 1,
    (Set.finite_singleton i.1).subset fun x hx => by
      by_contra hne
      exact hx (ite_eq_right hne)⟩
  have hg (x) (hx : j+1 ≤ level μ x) : g.toFun x = 1 := ite_eq_right fun he => by rw [he,i.2] at hx; omega
  have ht (U) (x : I) : K x (g.act U) = K x U * (g.toFun x)⁻¹ := by
    change (g.toFun x * U (forwardFrom x μ) * (g.toFun (x.1 + axisStep 1 μ))⁻¹)⁻¹ = _
    rw [hg (x.1 + axisStep 1 μ) (by simp [level_next,x.2]),inv_one,mul_one,mul_inv_rev]; rfl
  have hgu (U) : upper μ (j+1) (g.act U) U := by
    intro x r hx; change g.toFun x * U _ * (g.toFun (x + axisStep 1 r))⁻¹ = _
    rw [hg _ hx,hg _ (by rw [level_next];split <;> omega),inv_one,mul_one,one_mul]
  have hgf (U) (e : Edge μ j) : e.flux (g.act U) = e.flux U := by
    simp only [Edge.flux, ContinuousMap.mul_apply, ContinuousMap.inv_apply]
    simp only [bond, ContinuousMap.coe_mk, GaugeTransform.act, forwardFrom]
    rw [congrArg g.toFun (add_right_comm e.x (axisStep 1 e.r) (axisStep 1 μ)),
      hg (e.x + axisStep 1 μ) (by simp [level_next,e.base])]
    group
  have hF (U) : F (g.act U) = F U := by
    refine hf _ _ ((hS _ _).mpr ⟨⟨hgu U,hgf U⟩,fun x hx => ?_⟩)
    have hne : x.1 ≠ i.1 := fun he => hi (Subtype.ext he ▸ hx)
    rw [ht,show g.toFun x = 1 from ite_eq_right hne,inv_one,mul_one]
  have hv (U) : K i (g.act U) = K i U * a := by rw [ht,show g.toFun i = a⁻¹ from ite_eq_left rfl,inv_inv]
  let H := F * f.comp (K i)
  have e (m) (hm : m ∈ gibbsClass one_pos β) : (∫ U, F U * f (K i U * a) ∂m) = ∫ U, H U ∂m := by
    have he := (hEq 1 one_pos β hβ).2.1 m hm H (IsBoundedObservable.of_continuous H.continuous) g
    simpa only [GaugeTransform.pullback,H,ContinuousMap.mul_apply,ContinuousMap.comp_apply,hF,hv] using he
  exact congrArg₂ (· - ·) (e ν hν) (e ρ hρ)
theorem known_half (hl : LocalFunctionProperties 1) (hm : MeasurableIffDependsOnly 1)
    (h : ∀ F ∈ halfSpaceContinuousLocal 1 (coordVec μ) (j+1/2) 1, stateEval ν F = stateEval ρ F) :
    Known (Δ) (upper μ (j+1)) := by
  let H := NormalFamilies.closedHalfSpace (coordVec μ) (j+1/2) 1
  let P (F : Test) := (⇑F ∈ continuousLocalFunctions 1) ∧ DependsOnlyOn (linksInside 1 H) F
  have hmem (x : Site) (hx : j+1 ≤ level μ x) : (x : AmbientSpace) ∈ H := by
    have hy : (j : ℝ)+1 ≤ level μ x := by exact_mod_cast hx
    rw [level_cast] at hy; simp only [H,closedHalfSpace_one,Set.mem_ofPred_eq]
    simpa [coordVec] using (by linarith : (j:ℝ)+1/2 ≤ (x : AmbientSpace) μ)
  have test (x : Site) (r) (hx : j+1 ≤ level μ x) (g : C(G,ℂ)) : P (g.comp (bond x r)) := by
    let b := forwardFrom x r
    have hb : b ∈ linksInside 1 H := by
      refine ⟨forward_pos _ _,?_⟩; rintro _ (rfl : _ = b)
      exact ⟨hmem _ hx,hmem (x + axisStep 1 r) (by rw [level_next];split <;> omega)⟩
    have hobs := IsBoundedObservable.of_continuous (g.comp (bond x r)).continuous
    refine ⟨⟨hobs,(hm.2.2.2 _ hobs).mpr ⟨{b},?_,finite_singleton _,?_⟩,
      (g.comp (bond x r)).continuous⟩,fun U V he => congrArg g (he _ hb)⟩
    · exact Set.singleton_subset_iff.mpr hb.1
    · exact fun U V he => congrArg g (he _ (Set.mem_singleton b))
  refine ⟨@fun F hf => ?_, @fun U V eq x r hx => ?_⟩
  · refine determines (Δ) P ⟨hl.2.2.1 1,fun _ _ _ => rfl⟩ (@fun a b ha hb => ?_) ?_ ?_ F ?_
    · exact ⟨(hl.1 _ ha.1 _ hb.1).2,fun U V hu => congrArg₂ (· * ·) (ha.2 U V hu) (hb.2 U V hu)⟩
    · exact @fun a ha => ⟨hl.2.2.2.1 _ ha.1,fun U V hu => congrArg star (ha.2 U V hu)⟩
    · refine @fun f hp => sub_eq_zero.mpr (h f ⟨?_,hp.1⟩); change ⇑f ∈ regionObservables 1 H
      rw [hm.2.2.1]; exact ⟨hp.1.1,hp.2⟩
    · exact @fun U V eq => hf U V fun x r hx => bond_ext fun g => eq _ (test x r hx g)
  · exact bond_ext fun g => eq (g.comp (bond x r)) fun u v hu => congrArg g (hu _ _ hx)
omit [CompactSpace X] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem gibbs_ext_halfSpace (hElem : ElementaryLatticeFacts) (hEq : GibbsClassStructure)
    (hβ : 0 < β) (hν : ν ∈ gibbsClass one_pos β) (hρ : ρ ∈ gibbsClass one_pos β)
    (h : ∀ F ∈ halfSpaceContinuousLocal 1 (coordVec μ) (j+1/2) 1, stateEval ν F = stateEval ρ F) : ν = ρ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isClosed_gaugeFieldValues 1).isCompact
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure ρ := hρ.1
  obtain ⟨hg,hp,_,hl,_,_,hm,_⟩ := hElem 1 β one_pos hβ
  have down (k : ℤ) (hk : k ≤ j+1) : Known (continuousExpectation ν - continuousExpectation ρ) (upper μ k) := by
    induction k, hk using Int.leInductionDown with
    | base => exact known_half hl hm h
    | pred k _ ih => exact learn_temporal hEq hβ hν hρ (learn_flux hEq hg hp hβ hν hρ (by simpa using ih))
  refine hl.2.2.2.2.2.1 _ _ hν.1 hρ.1 fun F hF => ?_
  obtain ⟨dep,pos,fin,_⟩ := hl.2.2.2.2.2.2.2 F hF.1 hF.2.1
  obtain ⟨k,hk⟩ := (fin.image (fun b => level μ b.initial)).bddBelow
  refine sub_eq_zero.mp ((down (min k (j+1)) (min_le_right _ _)).test ⟨F,hF.2.2⟩ ?_)
  refine @fun U V hu => dep U V fun b hb => ?_
  have hm : min k (j+1) ≤ level μ b.initial := (min_le_left _ _).trans (hk ⟨b,hb,rfl⟩)
  obtain ⟨x,r,rfl⟩ := mem_positiveLinks_iff.mpr (pos hb); exact hu x r hm
end YangMills.Construction.TransferOperators.PeriodicGibbsLinkSymmetry
end

open MeasureTheory
namespace YangMills.Construction.InfiniteLattice.PeriodicReflection
open NormalFamilies PeriodicGibbsFoldAndCompactness
section
variable {β : ℝ} {ν : Measure (GaugeField 1)}

/-- A reflection conjugates translations by its linear part. -/
theorem reflect_shift (P : NormalLevelPair 1) (v : LatticePoint 1) :
    ∃ w : LatticePoint 1, (w : AmbientSpace) = linearReflect P.normal (v : AmbientSpace) ∧
      ∀ F : GaugeField 1 → ℂ, P.reflectObservable ((shift v).actOn F) = (shift w).actOn (P.reflectObservable F) := by
  let R : NormalLevelPair 1 := ⟨P.normal, P.normal_mem, 0, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  refine ⟨R.reflectSymmetry.pointMap v, rfl, fun F => ?_⟩
  have h : P.reflectSymmetry.comp (shift v) = (shift (R.reflectSymmetry.pointMap v)).comp P.reflectSymmetry := by
    apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext; funext x
    change reflectAcross P.normal P.level (x + (v : AmbientSpace)) =
      reflectAcross P.normal P.level x + linearReflect P.normal (v : AmbientSpace)
    simp only [linearReflect_apply, reflectAcross, dotProduct_add]; module
  exact congrArg (fun r : LatticeSymmetry 1 => r.actOn F) h

theorem symmetrize (hFacts : BasicStructure.Statement) (hEq : GibbsClassStructure) (hβ : 0 < β)
    (hν : ν ∈ gibbsClass one_pos β) (hper : IsPeriodicMeasure ν) (P : NormalLevelPair 1) :
    ∃ μ ∈ gibbsClass one_pos β, IsShiftInvariant μ ∧ IsSymmetricUnder μ P.reflectSymmetry ∧ ∃ c : ℝ≥0, ν ≤ c • μ := by
  have hK := (hFacts.1 1 one_pos β hβ).specification
  have hconv : Convex ℝ≥0 (gibbsClass one_pos β) := convex_gibbsClass fun W F hF => (hK W).1 F hF
  have hmap := (hEq 1 one_pos β hβ).2.2
  obtain ⟨Q,hQ,hshift⟩ := hper
  let X := LatticePoint 1 ⧸ Q
  let : Fintype X := Fintype.ofFinite _
  let r (x : X) : LatticePoint 1 := x.out - (0 : X).out
  have hr (x : X) : (QuotientAddGroup.mk (r x) : X) = x := by
    unfold r; rw [QuotientAddGroup.mk_sub,QuotientAddGroup.out_eq',QuotientAddGroup.out_eq',sub_zero]
  let ρ (x : X) := ν.map (shift (r x)).pullbackField
  have hm (x) : ρ x ∈ gibbsClass one_pos β := hmap _ _ hν
  let C : ℝ≥0 := Fintype.card X
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m := C⁻¹ • ∑ x, ρ x
  have hint (F) (hF : IsBoundedObservable F) : (∫ U, F U ∂m) = (C⁻¹ : ℝ≥0) • ∑ x, ∫ U, F U ∂ρ x := by
    unfold m
    rw [integral_smul_nnreal_measure, integral_finsetSum_measure (fun x _ => by
      have : IsProbabilityMeasure (ρ x) := (hm x).1
      exact hF.integrable (ρ x))]
  have hg : m ∈ gibbsClass one_pos β := by
    refine ⟨?_, @fun W F hF => ?_⟩
    · constructor
      have hprob (x) : (ρ x) Set.univ = 1 := (hm x).1.measure_univ
      simp only [m,Measure.smul_apply,Measure.finsetSum_apply,hprob,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one,ENNReal.smul_def]
      rw [← ENNReal.coe_natCast, smul_eq_mul, ← ENNReal.coe_mul, show C⁻¹ * Fintype.card X = 1 from inv_mul_cancel₀ hC,
        ENNReal.coe_one]
    · rw [hint _ ((hK W).1 _ hF.1), hint _ hF.1]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => (hm x).2 W _ hF)
  have he (F) (hF : IsBoundedObservable F) : (∫ U, F U ∂m) = (C⁻¹ : ℝ≥0) • ∑ x, ∫ U, (shift (r x)).actOn F U ∂ν := by
    rw [hint _ hF]
    exact congrArg _ (Finset.sum_congr rfl fun x _ =>
      integral_map (shift (r x)).continuous_pullbackField.measurable.aemeasurable hF.1.aestronglyMeasurable)
  have hs : IsShiftInvariant m := by
    intro v F hF; rw [he _ (hF.actOn _), he _ hF]; apply congrArg
    refine Fintype.sum_equiv (Equiv.addRight (QuotientAddGroup.mk v : X)) _ _ fun x => ?_
    let y : X := x + QuotientAddGroup.mk v
    have q : -(r y) + (r x + v) ∈ Q := QuotientAddGroup.eq.mp (by rw [hr,QuotientAddGroup.mk_add,hr])
    have eq := hshift _ q _ (hF.actOn (shift (r y)))
    rwa [← shift_actOn_add, show -r y + (r x+v) + r y = r x + v by abel,shift_actOn_add] at eq
  have h0 : ρ 0 = ν := by
    have hz : (shift (0 : LatticePoint 1)).pullbackField = id := funext shift_zero_pullbackField
    simp only [ρ, r, sub_self, hz, Measure.map_id]
  have hle : ν ≤ C • m := by
    unfold m; rw [smul_inv_smul₀ hC, ← h0]
    exact Finset.single_le_sum (f := ρ) (fun _ _ => bot_le) (Finset.mem_univ _)
  let m' := m.map P.reflectSymmetry.pullbackField
  have hg' : m' ∈ gibbsClass one_pos β := hmap _ _ hg
  have : IsProbabilityMeasure m := hg.1
  have : IsProbabilityMeasure m' := hg'.1
  let d : ℝ≥0 := 2⁻¹
  let μ := d • m + d • m'
  have hav (F) (hF : IsBoundedObservable F) : (∫ U, F U ∂μ) =
      d • (∫ U, F U ∂m) + d • (∫ U, P.reflectObservable F U ∂m) := by
    unfold μ
    rw [integral_add_measure (IsBoundedObservable.integrable hF _) (IsBoundedObservable.integrable hF _),
      integral_smul_nnreal_measure _ d, integral_smul_nnreal_measure _ d]
    exact congrArg (fun z : ℂ => d • (∫ U, F U ∂m) + d • z)
      (integral_map P.reflectSymmetry.continuous_pullbackField.measurable.aemeasurable hF.1.aestronglyMeasurable)
  refine ⟨μ,hconv hg hg' (show 0 ≤ d from bot_le) (show 0 ≤ d from bot_le) (by unfold d; norm_num), ?_, ?_, C * 2, ?_⟩
  · intro v F hF; obtain ⟨w, -, hw⟩ := reflect_shift P v
    rw [hav _ (hF.actOn _), hav _ hF, hs _ _ hF]
    rw [hw F, hs w (P.reflectObservable F) (hF.actOn P.reflectSymmetry)]
  · intro F hF; change (∫ U, P.reflectObservable F U ∂μ) = _
    rw [hav (P.reflectObservable F) (hF.actOn _), hav _ hF,
      ReflectionIdentities.reflectObservable_reflectObservable Properties.statement_holds, add_comm]
  · unfold μ d
    rw [mul_smul, smul_add, smul_inv_smul₀ (by norm_num : (2 : ℝ≥0) ≠ 0),
      smul_inv_smul₀ (by norm_num : (2 : ℝ≥0) ≠ 0),smul_add]
    exact hle.trans (le_add_of_nonneg_right bot_le)

end

/-- A bounded collection with nonpositive off-diagonal correlations
cannot sustain a common nonzero mean under a dominated probability law. -/
theorem mean_zero {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0} (hdom : ν ≤ c • μ)
    {f : ℕ → X → ℂ} (hc : ∀ i, Continuous (f i)) {z : ℂ} (hz : ∀ i, (∫ x, f i x ∂ν) = z)
    {M : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ M) (hp : ∀ i j, i < j → (∫ x, conj (f i x) * f j x ∂μ).re ≤ 0) : z = 0 := by
  have int {E : Type} [NormedAddCommGroup E] {g : X → E} (hg : Continuous g) (ρ : Measure X)
    [IsFiniteMeasure ρ] : Integrable g ρ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g (i) : C(X,ℂ) := ⟨f i,hc i⟩
  let S (k : ℕ) := ∑ i ∈ Finset.range k, g i
  let T := ContinuousMap.toLp 2 μ ℂ (E := ℂ)
  have sq (F : C(X,ℂ)) : ‖T F‖^2 = ∫ x, ‖F x‖^2 ∂μ := by
    unfold T; rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ContinuousMap.inner_toLp]
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq, integral_complex_ofReal]; rfl
  -- In L² each new summand increases the squared norm by at most its own energy.
  have energy (k : ℕ) : ‖T (S k)‖^2 ≤ k * M^2 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hoff : (inner ℂ (T (S k)) (T (g k))).re ≤ 0 := by
        simp only [S, T, map_sum, sum_inner, Complex.re_sum, ContinuousMap.inner_toLp]
        refine Finset.sum_nonpos fun i hi => ?_
        simpa only [g,ContinuousMap.coe_mk,mul_comm] using hp i k (Finset.mem_range.mp hi)
      have hd : ‖T (g k)‖^2 ≤ M^2 := by
        rw [sq]
        exact (integral_mono (int ((hc k).norm.pow 2) μ) (integrable_const _)
          (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb k x) 2)).trans_eq (by simp)
      rw [show S (k+1) = S k + g k from Finset.sum_range_succ _ _, map_add,
        norm_add_sq (𝕜 := ℂ), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hoff)).trans ih) hd
  by_contra h; have hz' : 0 < ‖z‖^2 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (c * M^2 / ‖z‖^2); have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hmean : (∫ x, S n x ∂ν) = n • z := by
    change continuousExpectation ν (∑ i ∈ Finset.range n, g i) = _
    rw [map_sum, Finset.sum_congr rfl (fun i _ => show continuousExpectation ν (g i) = z from hz i),
      Finset.sum_const, Finset.card_range]
  have hineq : ‖n • z‖^2 ≤ (c:ℝ) * (n * M^2) := by
    rw [← hmean]
    calc
      _ ≤ (∫ x, ‖S n x‖ ∂ν)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _
      _ ≤ ∫ x, ‖S n x‖^2 ∂ν := (convexOn_pow 2).map_integral_le (continuous_id.pow 2).continuousOn
        isClosed_Ici (ae_of_all ν fun _ => norm_nonneg _) (int (S n).continuous.norm ν) (int ((S n).continuous.norm.pow 2) ν)
      _ ≤ ∫ x, ‖S n x‖^2 ∂(c • μ) := integral_mono_measure hdom (ae_of_all _ fun _ => sq_nonneg _)
        (int ((S n).continuous.norm.pow 2) _)
      _ ≤ _ := by rw [integral_smul_nnreal_measure, ← sq]; exact mul_le_mul_of_nonneg_left (energy n) c.2
  rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hineq
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hz').mp hn) hn']

/-- Shift a pair to the most convenient origin before estimating its correlation.
For a reflection one centers it on the wall. For a Gibbs equation one centers
the second observable on its resampling window. -/
theorem mean_zero_of_translates {a : ℝ} {μ ν : Measure (GaugeField a)}
    [CompactSpace (GaugeField a)] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : IsShiftInvariant μ) {c : ℝ≥0} (hdom : ν ≤ c • μ) {v : LatticePoint a} (hv : v ∈ periodSubgroup ν)
    {B} (hB : B ∈ continuousLocalFunctions a) (hp : ∀ i j : ℕ, i < j → ∃ t : LatticePoint a,
    (∫ U, conj ((shift (t + i • v)).actOn B U) * (shift (t + j • v)).actOn B U ∂μ).re ≤ 0) : (∫ U, B U ∂ν) = 0 := by
  let f (i : ℕ) := (shift (i • v)).actOn B
  have hc (i) : Continuous (f i) := hB.2.2.comp (shift _).continuous_pullbackField
  obtain ⟨M,hM⟩ := hB.1.2
  refine mean_zero hdom hc (fun i => (show IsSymmetricUnder ν (shift (i • v)) from
      (periodSubgroup ν).nsmul_mem hv i) _ hB.1) (M := M) (fun _ _ => hM _) ?_
  intro i j hij; obtain ⟨t,ht⟩ := hp i j hij
  change (∫ U, (star (f i) * f j) U ∂μ).re ≤ 0
  rw [← hs t _ (IsBoundedObservable.of_continuous ((hc i).star.mul (hc j)))]
  rw [shift_actOn_add, shift_actOn_add] at ht
  exact ht

variable {P : NormalLevelPair 1} {μ ν : Measure (GaugeField 1)}

theorem normal_period (hact : BasicStructure.SymmetryActionFacts 1) (hper : IsPeriodicMeasure ν)
    {B} (hB : B ∈ continuousLocalFunctions 1) (ho : P.reflectObservable B = -B) :
    ∃ v ∈ periodSubgroup ν, ∀ k : ℕ, 0 < k → (shift (k • v)).actOn B ∈ halfSpaceContinuousLocal 1 P.normal P.level 1 ∧
        P.reflectObservable ((shift (k • v)).actOn B) = -((shift (-(k • v))).actOn B) := by
  obtain ⟨Q,hQ,hq⟩ := hper
  obtain ⟨S,hS,hs⟩ := hB.2.1
  have hdot : Continuous (fun x : AmbientSpace => P.normal ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  obtain ⟨M,hM⟩ := (hS.isCompact_closure.image hdot).bddBelow
  obtain ⟨l,hl⟩ := exists_nat_gt (P.level - M)
  let u : LatticePoint 1 := ⟨_,two_smul_dualVector_mem_latticeSubgroup P.normal_mem⟩
  let v := l • Q.index • u; refine ⟨v,hq v (Q.nsmul_mem (Q.nsmul_index_mem u) l),fun k hk => ?_⟩
  let w := k • v; let a : ℝ := k * (l * (Q.index * 2 : ℝ))
  have hw : (w : AmbientSpace) = a • dualVector P.normal := by
    simp only [w, v, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      show (u : AmbientSpace) = (2:ℝ) • dualVector P.normal from rfl, smul_smul, a,
      Nat.cast_mul, mul_assoc]
  have hheight : P.normal ⬝ᵥ (w : AmbientSpace) = a := by
    rw [hw,dotProduct_smul,dotProduct_dualVector P.normal_mem,smul_eq_mul,mul_one]
  constructor
  · have hsub : (shift w).imageSet S ⊆ NormalFamilies.closedHalfSpace P.normal P.level 1 := by
      rintro _ ⟨x,hx,rfl⟩; have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hq' : (1:ℝ) ≤ Q.index := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ.index_ne_zero
      have ha : (l:ℝ) ≤ a := (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ Q.index*2 by linarith)).trans
          (le_mul_of_one_le_left (by positivity) hk')
      have hmx : M ≤ P.normal ⬝ᵥ x := hM ⟨x,subset_closure hx,rfl⟩
      rw [closedHalfSpace_one]; change P.level ≤ P.normal ⬝ᵥ (x + (w : AmbientSpace))
      rw [dotProduct_add,hheight]; linarith
    exact ⟨SymmetryAction.boundedRegionObservables_mono hsub
      ((hact (shift w)).1 S _ ⟨hB.1,hs⟩), (hact (shift w)).2 _ hB⟩
  · obtain ⟨w', hw', he⟩ := reflect_shift P w
    have e : w' = -w := by
      apply Subtype.ext; rw [hw',linearReflect_apply,hheight,AddSubgroup.coe_neg,hw]; module
    have h := he B; rwa [e,ho] at h

theorem odd_zero (hact : BasicStructure.SymmetryActionFacts 1) (hper : IsPeriodicMeasure ν) [CompactSpace
    (GaugeField 1)] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hs : IsShiftInvariant μ) {c : ℝ≥0} (hdom : ν ≤
    c • μ) (hp : ∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1, 0 ≤ stateEval μ (P.conjReflectObservable F * F))
    {B} (hB : B ∈ continuousLocalFunctions 1) (ho : P.reflectObservable B = -B) : (∫ U, B U ∂ν) = 0 := by
  obtain ⟨v,hv,hpos⟩ := normal_period hact hper hB ho
  refine mean_zero_of_translates hs hdom ((periodSubgroup ν).add_mem hv hv) hB fun i j hij => ⟨-(i • v + j • v), ?_⟩
  obtain ⟨hF,hr⟩ := hpos (j-i) (Nat.sub_pos_of_lt hij)
  have hw : (j-i) • v = j • v - i • v := eq_sub_iff_add_eq.mpr (by rw [← add_smul, Nat.sub_add_cancel hij.le])
  have h := hp _ hF; unfold stateEval NormalLevelPair.conjReflectObservable at h
  rw [hr] at h; simp only [Pi.mul_apply, Pi.neg_apply, map_neg, neg_mul, integral_neg] at h
  rw [show -(i • v + j • v) + i • (v + v) = -((j-i) • v) by rw [hw, smul_add]; abel,
      show -(i • v + j • v) + j • (v + v) = (j-i) • v by rw [hw, smul_add]; abel]
  exact (Complex.le_def.mp (neg_nonneg.mp h)).1

/-- Reflection positivity of symmetric translates forces reflection invariance
of every periodic Gibbs state. -/
theorem symmetry_of_comparison (hFacts : BasicStructure.Statement) (hEq : GibbsClassStructure) {β : ℝ} (hβ : 0 < β)
    (hν : ν ∈ gibbsClass one_pos β) (hper : IsPeriodicMeasure ν) (hp : ∀ μ ∈ gibbsClass one_pos β,
    IsShiftInvariant μ → IsSymmetricUnder μ P.reflectSymmetry → ∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1,
    0 ≤ stateEval μ (P.conjReflectObservable F * F)) : IsSymmetricUnder ν P.reflectSymmetry := by
  have facts := hFacts.1 1 one_pos β hβ
  obtain ⟨μ,hμ,hs,hr,c,hle⟩ := symmetrize hFacts hEq hβ hν hper P
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure μ := hμ.1
  let ρ := ν.map P.reflectSymmetry.pullbackField
  have he (F) (hF : IsBoundedObservable F) : (∫ U, F U ∂ρ) = ∫ U, P.reflectObservable F U ∂ν :=
    integral_map P.reflectSymmetry.continuous_pullbackField.measurable.aemeasurable hF.1.aestronglyMeasurable
  suffices eq : ρ = ν by
    intro F hF; have h := he _ hF
    rw [eq] at h; exact h.symm
  refine facts.states.1 ρ ν ((hEq 1 one_pos β hβ).2.2 P.reflectSymmetry ν hν).1 hν.1 fun F hF => ?_
  let B := P.reflectObservable F - F
  have ht : P.reflectObservable F ∈ continuousLocalFunctions 1 := (facts.action P.reflectSymmetry).2 F hF
  have hB : B ∈ continuousLocalFunctions 1 := by
    obtain ⟨hadd, hsmul, -⟩ := facts.localFunctions
    simpa only [neg_one_smul, sub_eq_add_neg, B] using (hadd _ ht _ (hsmul (-1) F hF)).1
  have ho : P.reflectObservable B = -B := by
    change P.reflectObservable (P.reflectObservable F) - P.reflectObservable F = -(_ - _)
    rw [ReflectionIdentities.reflectObservable_reflectObservable Properties.statement_holds, neg_sub]
  have h := odd_zero facts.action hper hs hle (hp μ hμ hs hr) hB ho; simp only [B,Pi.sub_apply] at h
  rw [integral_sub (IsBoundedObservable.integrable ht.1 ν)
    (IsBoundedObservable.integrable hF.1 ν)] at h
  exact (he F hF.1).trans (sub_eq_zero.mp h)
end YangMills.Construction.InfiniteLattice.PeriodicReflection

namespace YangMills.Construction.TransferOperators.PeriodicGibbsLinkSymmetry
open InfiniteLattice NormalFamilies
open PeriodicLattice (coordVec)
theorem unitMesh (hFacts : BasicStructure.Statement) (hElem : ElementaryLatticeFacts) (hEq : GibbsClassStructure)
    (hExtend : ReflectionPositivityExtendsFromLocal) (hFold : FoldedComparison ∧ FoldedComparisonFull) :
    UnitMeshReflectionPositivity.Statement := by
  intro β hβ
  have hg (ν) (hν : ν ∈ periodicGibbsClass one_pos β) : ν ∈ gibbsClass one_pos β ∧ IsPeriodicMeasure ν := by
    obtain ⟨Q,hQ,h⟩ := Set.mem_iUnion₂.mp hν; exact ⟨h.1,Q,hQ,h.2⟩
  have hmul := (hFacts.1 1 one_pos β hβ).states.2.2.2
  have hone : PeriodicGibbsFoldAndCompactness.SinglePeriodGroup β := by
    intro ν hν; obtain ⟨hG,hper⟩ := hg ν hν; have : IsProbabilityMeasure ν := hG.1
    have hinv (μ : Fin 4) (P : NormalLevelPair 1) (i : ℤ)
        (hv : P.normal = coordVec μ) (hp : P.level = (i : ℝ) + 1 / 2) : IsSymmetricUnder ν P.reflectSymmetry := by
      refine PeriodicReflection.symmetry_of_comparison hFacts hEq hβ hG hper fun m hm hs hr => ?_
      obtain ⟨ρ,hρ,hpos,he⟩ := hFold.1 β hβ P m ⟨hm,fun v _ => hs v⟩ hr
      rw [hv,hp] at he; simpa only [gibbs_ext_halfSpace hElem hEq hβ hm hρ he] using hpos
    refine ⟨hG, fun x hx => UnitMeshReflectionPositivity.mem_of_coordinate_steps
      (R := periodSubgroup ν) (c := 2) ?_ x (AddSubgroup.mem_addSubgroupOf.mp hx)⟩
    intro μ; obtain ⟨-, B, C, hB, hB', hC, hC', -, hcomp⟩ := ReflectionPairShift.reflectionPairsGiveShift μ
    have heq : C.reflectSymmetry.comp B.reflectSymmetry = shift (axisStep 1 μ + axisStep 1 μ) :=
      UnitMeshReflectionPositivity.latticeSymmetry_ext_toFun hcomp
    refine ⟨axisStep 1 μ + axisStep 1 μ, by rw [two_smul]; rfl, ?_⟩
    change IsSymmetricUnder ν (shift (axisStep 1 μ + axisStep 1 μ)); rw [← heq]
    exact hmul ν hG.1 _ _ (hinv μ C 1 hC (by rw [hC']; norm_num)) (hinv μ B 0 hB (by rw [hB']; norm_num))
  intro ν hν; obtain ⟨hG,hper⟩ := hg ν hν
  have hinv (P : NormalLevelPair 1) : IsSymmetricUnder ν P.reflectSymmetry :=
    PeriodicReflection.symmetry_of_comparison hFacts hEq hβ hG hper
      fun m hm hs hr => hFold.2 β hβ hone P m ⟨hm,fun v _ => hs v⟩ hr
  refine ⟨fun P => ⟨hinv P, ?_⟩,UnitMeshReflectionPositivity.shift_invariant_of_reflections
    NormalFamilies.ReflectionPairShift.reflectionPairsGiveShift (hmul ν hG.1) hinv⟩
  exact hExtend P ν hG.1 (hinv P) (hFold.2 β hβ hone P ν (hone hν) (hinv P))

end YangMills.Construction.TransferOperators.PeriodicGibbsLinkSymmetry
