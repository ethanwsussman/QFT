import Solution.Gibbs.Reflection.SixteenFamiliesOfMirrors  set_option autoImplicit false
noncomputable section  open Filter MeasureTheory Topology  open scoped ComplexConjugate ComplexOrder Matrix  open Function  namespace YangMills.Construction.SeparatedTuples  open YangMills.Construction.InfiniteLattice (AmbientSpace)  open YangMills.Construction.Mirrors (ReflectingHyperplane)  open YangMills.Construction.TorusMetric (euclidNormVec)
abbrev RealValued : Type := AmbientSpace → ℝ
def IsC1c (f : RealValued) : Prop := TestFunctions.IsC1R4 f ∧ HasCompactSupport f
def IsDisjointlySupported (X : List RealValued) : Prop := (∀ f ∈ X, IsC1c f) ∧ X.Pairwise fun f h => Disjoint (tsupport f) (tsupport h)
abbrev SepTuple : Type := {X : List RealValued // IsDisjointlySupported X}
namespace SepTuple
def size (X : SepTuple) : ℕ := X.1.length
def componentAt (X : SepTuple) (i : ℕ) : RealValued := X.1.getD i 0
def nil : SepTuple := ⟨[], by simp [IsDisjointlySupported]⟩
def Composable (X Y : SepTuple) : Prop := ∀ f ∈ X.1, ∀ h ∈ Y.1, Disjoint (tsupport f) (tsupport h)
def glue (X Y : SepTuple) (hXY : Composable X Y) : SepTuple := ⟨X.1 ++ Y.1, by
    refine ⟨fun f hf => ?_, List.pairwise_append.2 ⟨X.2.2, Y.2.2, hXY⟩⟩
    rcases List.mem_append.1 hf with hf | hf
    · exact X.2.1 f hf
    · exact Y.2.1 f hf⟩
open Classical in
def juxt (X Y : SepTuple) : SepTuple := if h : Composable X Y then glue X Y h else nil
theorem juxt_val {X Y : SepTuple} (h : Composable X Y) : (juxt X Y).1 = X.1 ++ Y.1 := by simp [juxt, h, glue]
def reorder (X : SepTuple) (ς : Equiv.Perm (Fin X.1.length)) : SepTuple := ⟨List.ofFn (X.1.get ∘ ς), by
    have hp : (List.ofFn (X.1.get ∘ ς)).Perm X.1 := by simpa using Equiv.Perm.ofFn_comp_perm ς X.1.get
    refine ⟨fun f hf => X.2.1 f (hp.mem_iff.1 hf), (hp.pairwise_iff ?_).2 X.2.2⟩
    exact fun h => h.symm⟩
end SepTuple
def supportedIn (O : Set AmbientSpace) : Set SepTuple := {X | ∀ f ∈ X.1, tsupport f ⊆ O}
theorem nil_mem_supportedIn (O : Set AmbientSpace) : SepTuple.nil ∈ supportedIn O := fun f hf => by simp [SepTuple.nil] at hf
theorem composable_of_mem_supportedIn {O O' : Set AmbientSpace} (hO : Disjoint O O') {X Y : SepTuple} (hX : X ∈ supportedIn O) (hY : Y ∈ supportedIn O') : SepTuple.Composable X Y := fun f hf h hh => hO.mono (hX f hf) (hY h hh)
abbrev FormalSpan : Type := SepTuple →₀ ℂ
def basisVec (X : SepTuple) : FormalSpan := Finsupp.single X 1
theorem linearIndependent_basisVec (O : Set AmbientSpace) : LinearIndependent ℂ fun X : supportedIn O => basisVec X.1 := by have h : LinearIndependent ℂ (Finsupp.basisSingleOne (R := ℂ) (ι := SepTuple)) := Finsupp.basisSingleOne.linearIndependent; rw [Finsupp.coe_basisSingleOne] at h; exact h.comp (Subtype.val : supportedIn O → SepTuple) Subtype.val_injective
def spanIn (O : Set AmbientSpace) : Submodule ℂ FormalSpan := Submodule.span ℂ (Set.range fun X : supportedIn O => basisVec X.1)
theorem mem_spanIn_iff_supported (O : Set AmbientSpace) (F : FormalSpan) : F ∈ spanIn O ↔ ∀ X ∈ F.support, X ∈ supportedIn O := by rw [(show spanIn O = Finsupp.supported ℂ ℂ (supportedIn O) by rw [Finsupp.supported_eq_span_single, Set.image_eq_range]; rfl), Finsupp.mem_supported]; exact Iff.rfl
def spanBasisIn (O : Set AmbientSpace) : Module.Basis (supportedIn O) ℂ (spanIn O) := Module.Basis.span (linearIndependent_basisVec O)
def conjugation : FormalSpan →ₛₗ[starRingEnd ℂ] FormalSpan where
  toFun F := F.mapRange (starRingEnd ℂ) (map_zero _)
  map_add' F G := by ext X; simp
  map_smul' z F := by ext X; simp
theorem conjugation_basisVec (X : SepTuple) : conjugation (basisVec X) = basisVec X := by ext Y; by_cases h : X = Y <;> simp [conjugation, basisVec, h]
theorem conjugation_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → SepTuple) : conjugation (∑ b ∈ s, c b • basisVec (X b)) = ∑ b ∈ s, conj (c b) • basisVec (X b) := by simp [map_sum, conjugation_basisVec]
section Extension  variable {V : Type*} [AddCommMonoid V] [Module ℂ V]
def linearExtend (φ : SepTuple → V) : FormalSpan →ₗ[ℂ] V := Finsupp.linearCombination ℂ φ
theorem linearExtend_basisVec (φ : SepTuple → V) (X : SepTuple) : linearExtend φ (basisVec X) = φ X := by simp [linearExtend, basisVec]
end Extension
def formalMul : FormalSpan →ₗ[ℂ] FormalSpan →ₗ[ℂ] FormalSpan := linearExtend fun X => linearExtend fun Y => basisVec (SepTuple.juxt X Y)
theorem formalMul_basisVec (X Y : SepTuple) : formalMul (basisVec X) (basisVec Y) = basisVec (SepTuple.juxt X Y) := by simp [formalMul, linearExtend_basisVec]
theorem formalMul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → ℂ) (c' : κ → ℂ) (X : ι → SepTuple) (Y : κ → SepTuple) : formalMul (∑ b ∈ s, c b • basisVec (X b)) (∑ b' ∈ t, c' b' • basisVec (Y b')) = ∑ b ∈ s, ∑ b' ∈ t, (c b * c' b') • basisVec (SepTuple.juxt (X b) (Y b')) := by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, formalMul_basisVec, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by rw [mul_comm]
theorem formalSpan_eq_sum (F : FormalSpan) : F = ∑ X ∈ F.support, F X • basisVec X := by
  conv_lhs => rw [← Finsupp.sum_single F]
  simp [Finsupp.sum, basisVec]
theorem formalMul_eq_sum (F G : FormalSpan) : formalMul F G = ∑ X ∈ F.support, ∑ Y ∈ G.support, (F X * G Y) • basisVec (SepTuple.juxt X Y) := by simpa only [← formalSpan_eq_sum] using formalMul_sum F.support G.support (fun X => F X) (fun Y => G Y) (fun X => X) (fun Y => Y)
def IsEuclidIsometry (r : AmbientSpace → AmbientSpace) : Prop := ∀ x y, euclidNormVec (r x - r y) = euclidNormVec (x - y)
def invMap (r : AmbientSpace → AmbientSpace) : AmbientSpace → AmbientSpace := Function.invFun r
def pushList (r : AmbientSpace → AmbientSpace) (X : List RealValued) : List RealValued := X.map fun f => f ∘ invMap r
open Classical in
def push (r : AmbientSpace → AmbientSpace) (X : SepTuple) : SepTuple := if h : IsDisjointlySupported (pushList r X.1) then ⟨pushList r X.1, h⟩ else SepTuple.nil
theorem push_nil (r : AmbientSpace → AmbientSpace) : push r SepTuple.nil = SepTuple.nil := by have h : IsDisjointlySupported (pushList r SepTuple.nil.1) := SepTuple.nil.2; classical rw [push]; exact dif_pos h
def pushSpan (r : AmbientSpace → AmbientSpace) : FormalSpan →ₗ[ℂ] FormalSpan := linearExtend fun X => basisVec (push r X)
def translate (v : AmbientSpace) : AmbientSpace → AmbientSpace := fun x => x + v
theorem isEuclidIsometry_translate (v : AmbientSpace) : IsEuclidIsometry (translate v) := fun x y => by simp [translate]
theorem pushList_translate (v : AmbientSpace) (X : List RealValued) : pushList (translate v) X = X.map fun f x => f (x - v) := by simp only [pushList, (show invMap (translate v) = fun x => x - v from Function.invFun_eq_of_injective_of_rightInverse (f := translate v) (fun _ _ h => add_right_cancel h) (fun x => sub_add_cancel x v)), Function.comp_def]
def TendstoAdmissibly (r₀ : ℕ) (s : ℕ → SepTuple) (X : SepTuple) : Prop := 1 ≤ r₀ ∧ (∀ r, r₀ ≤ r → (s r).size = X.size) ∧ ∃ A : Fin X.size → Set AmbientSpace, (∀ i, IsCompact (A i)) ∧ Pairwise (Disjoint on A) ∧ (∀ r, r₀ ≤ r → ∀ i : Fin X.size, tsupport ((s r).componentAt i) ∪ tsupport (X.componentAt i) ⊆ A i) ∧ ∀ i : Fin X.size, Tendsto (fun r => TestFunctions.c1NormR4 ((s r).componentAt i - X.componentAt i)) atTop (𝓝 0)
structure TupleFunctional where
  toFun : SepTuple → ℝ
  map_nil : toFun SepTuple.nil = 1
namespace TupleFunctional  variable (σ : TupleFunctional)
instance : CoeFun TupleFunctional fun _ => SepTuple → ℝ := ⟨TupleFunctional.toFun⟩
def spanExtension : FormalSpan →ₗ[ℂ] ℂ := linearExtend fun X => (σ X : ℂ)
def IsAdmissiblyContinuous : Prop := ∀ (r₀ : ℕ) (s : ℕ → SepTuple) (X : SepTuple), TendstoAdmissibly r₀ s X → Tendsto (fun r => σ (s r)) atTop (𝓝 (σ X))
def IsPermInvariant : Prop := ∀ (X : SepTuple) (ς : Equiv.Perm (Fin X.1.length)), σ (X.reorder ς) = σ X
/-- Use the same slot-wise linearity as on finite test families. -/ def IsEntrywiseLinear : Prop := ∀ (k : ℕ) (i : Fin k) (a b : ℝ) (f g h : Fin k → RealValued) (hf : IsDisjointlySupported (List.ofFn f)) (hg : IsDisjointlySupported (List.ofFn g)) (hh : IsDisjointlySupported (List.ofFn h)), (∀ j, j ≠ i → f j = g j) → h i = a • f i + b • g i → (∀ j, j ≠ i → h j = f j) → σ ⟨_,hh⟩ = a * σ ⟨_,hf⟩ + b * σ ⟨_,hg⟩
def IsInvariant (r : AmbientSpace → AmbientSpace) : Prop := ∀ X : SepTuple, σ (push r X) = σ X
def IsTranslateInvariant : Prop := ∀ v : AmbientSpace, σ.IsInvariant (translate v)
def IsReflectionPositive (M : ReflectingHyperplane) : Prop := ∀ J : ℕ, 1 ≤ J → ∀ X : Fin J → SepTuple, (∀ b, X b ∈ supportedIn M.positiveSide) → ∀ c : Fin J → ℂ, 0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (σ (SepTuple.juxt (push M.reflect (X b)) (X b')) : ℂ)
end TupleFunctional  end YangMills.Construction.SeparatedTuples  namespace YangMills.Construction.ReflectionPositivity.MovingTests  open InfiniteLattice SeparatedTuples
def TranslatesTendsto : Prop := ∀ (X : SepTuple) (w : ℕ → AmbientSpace) (v : AmbientSpace), Tendsto w atTop (𝓝 v) → ∀ Y : SepTuple, SepTuple.Composable Y (push (translate v) X) → ∃ r₀, TendstoAdmissibly r₀ (fun r => SepTuple.juxt Y (push (translate (w r)) X)) (SepTuple.juxt Y (push (translate v) X))
end YangMills.Construction.ReflectionPositivity.MovingTests  end  section  open Filter Topology  namespace YangMills.Construction.SeparatedTuples  open YangMills.Construction.TorusMetric (euclidNormVec)
theorem continuous_euclidNormVec : Continuous euclidNormVec := by unfold euclidNormVec; fun_prop
end YangMills.Construction.SeparatedTuples  end  section  open scoped ContDiff Topology  namespace YangMills.Construction.Parametrix  namespace UnitKernelSupport  open TorusMetric TestFunctions Filter
noncomputable def sumSq (x : Fin 4 → ℝ) : ℝ := ∑ μ, x μ ^ 2
theorem euclidNormVec_sq (x : Fin 4 → ℝ) : euclidNormVec x ^ 2 = sumSq x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem abs_apply_le_euclidNormVec (x : Fin 4 → ℝ) (μ : Fin 4) : |x μ| ≤ euclidNormVec x := Real.abs_le_sqrt (Finset.single_le_sum (f := fun ν => x ν ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ))
theorem euclidNormVec_le_two_mul_norm (x : Fin 4 → ℝ) : euclidNormVec x ≤ 2 * ‖x‖ := by refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_card_nsmul Finset.univ (fun μ => x μ ^ 2) (‖x‖ ^ 2) ?_).trans_eq (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)⟩; intro μ _; simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x μ) 2
theorem continuous_of_isLipschitzFor_r4 {f : (Fin 4 → ℝ) → ℝ} (hf : IsLipschitzFor euclidDistR4 f) : Continuous f := by obtain ⟨C, hC, H⟩ := hf; refine (show LipschitzWith (Real.toNNReal (C * 2)) f from LipschitzWith.of_dist_le_mul fun x y => ?_).continuous; rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), mul_assoc]; exact (H x y).trans (mul_le_mul_of_nonneg_left (euclidNormVec_le_two_mul_norm _) hC)
theorem isBounded_closedBallR4 (x : Fin 4 → ℝ) {r : ℝ} (hr : 0 ≤ r) : Bornology.IsBounded (closedBallR4 x r) := by refine (Metric.isBounded_closedBall (x := x) (r := r)).subset fun y hy => Metric.mem_closedBall.2 ((dist_pi_le_iff hr).2 fun i => ?_); simpa only [Real.dist_eq] using! (abs_apply_le_euclidNormVec (y - x) i).trans hy
