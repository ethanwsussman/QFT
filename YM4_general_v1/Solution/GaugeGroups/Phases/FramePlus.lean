import YangMills.Assembly.GreenFunctions
noncomputable section  open Set  open scoped ComplexOrder ComplexConjugate Matrix  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.SeparatedTuples Construction.Mirrors Construction.TheStatementsProvedTogether Construction.InfiniteLattice
/-- Positivity on arbitrary finite families of separated tuples. -/ def PositiveAt (σ : TupleFunctional) (H : ReflectingHyperplane) : Prop := ∀ {ι : Type} [Fintype ι] (X : ι → SepTuple), (∀ b, X b ∈ supportedIn H.positiveSide) → ∀ c : ι → ℂ, 0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (σ (SepTuple.juxt (push H.reflect (X b)) (X b')) : ℂ)
def swapPlane (i j : Fin 4) (h : i < j) : ReflectingHyperplane := ⟨PeriodicLattice.coordVec i - PeriodicLattice.coordVec j, .inr ⟨i,j,h,.inr rfl⟩,0⟩
namespace PositiveAt  variable {σ : TupleFunctional} {H : ReflectingHyperplane}
/-- Pairing the empty tuple with a test family in the positive half-space recovers the reflected expectation from the imaginary part. -/ theorem upper_eq (h : PositiveAt σ H) (X : SepTuple) (hX : X ∈ supportedIn H.positiveSide) : σ (push H.reflect X) = σ X := by
  have hi := (Complex.le_def.mp (h _ (show ∀ b : Fin 2, ![SepTuple.nil,X] b ∈ supportedIn H.positiveSide from fun b => by
    fin_cases b
    · exact nil_mem_supportedIn _
    · exact hX) ![1,Complex.I])).2
  simp [Fin.sum_univ_two,push_nil,ReflectionPositivity.FormProperties.nil_juxt, ReflectionPositivity.FormProperties.juxt_nil,Complex.mul_im] at hi; linarith
theorem iso (H : ReflectingHyperplane) : IsEuclidIsometry H.reflect := euclidNormVec_hyperplaneReflect_sub (dotProduct_self_ne_zero_of_mem H.normalVec_mem) H.offset
theorem push_comp {r s : AmbientSpace → AmbientSpace} (hr : IsEuclidIsometry r) (hs : IsEuclidIsometry s) (X : SepTuple) : push (r ∘ s) X = push r (push s X) := by have he := (separatedTuples_basic.2 _ _ hr hs 0 0 (basisVec X)).1; simp only [ReflectionPositivity.FormProperties.pushSpan_basisVec] at he; exact Finsupp.single_left_injective (one_ne_zero (α := ℂ)) he
theorem axis_apply (i : Fin 4) (x : AmbientSpace) (j : Fin 4) : axialReflection i x j = if j = i then -x j else x j := by
  by_cases hj : j = i <;>
    simp [axialReflection,ReflectingHyperplane.reflect,axialHyperplane, PeriodicLattice.coordVec,single_dotProduct,hj]; ring
theorem swap_apply (i j : Fin 4) (h : i < j) : (swapPlane i j h).reflect = fun x k => x (Equiv.swap i j k) := by
  funext x k; by_cases ha : k = i ∨ k = j
  · rcases ha with rfl|rfl <;> simp [swapPlane,ReflectingHyperplane.reflect,PeriodicLattice.coordVec,sub_dotProduct,single_dotProduct,h.ne,h.ne'] <;> ring
  simp [swapPlane,ReflectingHyperplane.reflect,PeriodicLattice.coordVec,(not_or.mp ha).1,(not_or.mp ha).2,Equiv.swap_apply_of_ne_of_ne]
private theorem bounded (X : SepTuple) : ∃ R : ℝ, X ∈ supportedIn {x | ‖x‖ ≤ R} := by obtain ⟨R,hR⟩ := (show IsCompact (⋃ i : Fin X.1.length, tsupport (X.1.get i)) from isCompact_iUnion fun i => (X.2.1 _ (X.1.get_mem i)).2).isBounded.exists_norm_le; refine ⟨R,fun f hf x hx => ?_⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf; exact hR _ (mem_iUnion.mpr ⟨i,hx⟩)
variable {a : ℝ}
/-- Translation through an integer number of layers extends the positive-side identity to every tuple. -/ theorem swap_invariant (ha : 0 < a) (ht : ∀ v : AmbientSpace, (∀ i, ∃ q : ℤ, v i = (q : ℝ) * a) → σ.IsInvariant (SeparatedTuples.translate v)) (i j : Fin 4) (hij : i < j) (h : PositiveAt σ (swapPlane i j hij)) : σ.IsInvariant (swapPlane i j hij).reflect := fun X => by
  obtain ⟨R,hX⟩ := bounded X; obtain ⟨m,hm⟩ := exists_int_gt ((R+R)/a); have hm' := (div_lt_iff₀ ha).mp hm; let v (i : Fin 4) : AmbientSpace := Pi.single i ((m : ℝ) * a); have hv (i : Fin 4) : σ.IsInvariant (SeparatedTuples.translate (v i)) := by exact ht _ fun j => ⟨if j=i then m else 0,by by_cases e : j=i <;> simp [v,e]⟩
  obtain ⟨hi, hj⟩ := isEuclidIsometry_translate (v i), isEuclidIsometry_translate (v j)
  have hY : push (SeparatedTuples.translate (v i)) X ∈ supportedIn (swapPlane i j hij).positiveSide := (separatedTuples_basic.2 _ _ hi hi 0 0 0).2.2.2.2.1 _ _ (by
    rintro _ ⟨x,hx,rfl⟩; change ‖x‖ ≤ R at hx; have hb (k) := (norm_le_pi_norm x k).trans hx; simp only [Real.norm_eq_abs,abs_le] at hb; simp [ReflectingHyperplane.positiveSide,swapPlane,PeriodicLattice.coordVec, sub_dotProduct,single_dotProduct,SeparatedTuples.translate,v,hij.ne']
    linarith [(hb i).1,(hb j).2]) hX
  have e : (swapPlane i j hij).reflect ∘ SeparatedTuples.translate (v i) = SeparatedTuples.translate (v j) ∘ (swapPlane i j hij).reflect := by rw [swap_apply]; funext x k; simp only [Function.comp_apply,SeparatedTuples.translate,Pi.add_apply,v,Pi.single_apply,(show Equiv.swap i j k = i ↔ k = j by simpa only [Equiv.swap_apply_right] using (show Equiv.swap i j k = Equiv.swap i j j ↔ k = j from (Equiv.swap i j).injective.eq_iff))]
  rw [← hv j,← push_comp hj (iso _),← e,push_comp (iso _) hi,h.upper_eq _ hY,hv i]
private def Symmetry (σ : TupleFunctional) (r : AmbientSpace → AmbientSpace) : Prop := IsEuclidIsometry r ∧ σ.IsInvariant r
private theorem Symmetry.comp {r s : AmbientSpace → AmbientSpace} (hr : Symmetry σ r) (hs : Symmetry σ s) : Symmetry σ (r ∘ s) := ⟨fun x y => (hr.1 _ _).trans (hs.1 x y),fun X => by rw [push_comp hr.1 hs.1,hr.2,hs.2]⟩
private theorem Symmetry.identity : Symmetry σ id := by rw [(show id = SeparatedTuples.translate (0 : AmbientSpace) by funext x; simp [SeparatedTuples.translate])]; exact ⟨isEuclidIsometry_translate _,fun X => congrArg σ (ReflectionPositivity.LatticeScalarProduct.push_translate_zero X)⟩
private def pull (e : Equiv.Perm (Fin 4)) (x : AmbientSpace) : AmbientSpace := fun k => x (e k)
private theorem pull_mul (e f : Equiv.Perm (Fin 4)) : pull (e*f) = pull f ∘ pull e := by funext x k; simp only [pull,Function.comp_apply,Equiv.Perm.mul_apply]
private theorem permutation (hs : ∀ i j : Fin 4, i < j → Symmetry σ (pull (Equiv.swap i j))) (e : Equiv.Perm (Fin 4)) : Symmetry σ (pull e) := by
  induction e using Equiv.Perm.swap_induction_on with
  | one => exact Symmetry.identity
  | swap_mul e i j hij ih =>
    rw [pull_mul]; exact Symmetry.comp ih (hij.lt_or_gt.elim (hs i j) (fun h => by rw [Equiv.swap_comm]; exact hs j i h))
private theorem signs (hx : ∀ i, σ.IsInvariant (axialReflection i)) (f : PeriodicLattice.SignedFrame) : Symmetry σ (fun x i => ((f.2 i : ℤ) : ℝ)*x i) := by
  let S (I : Finset (Fin 4)) := fun (x : AmbientSpace) i => if i ∈ I then -x i else x i
  have hsign (I : Finset (Fin 4)) : Symmetry σ (S I) := by
    induction I using Finset.induction_on with
    | empty => rw [show S ∅ = id by funext x i; simp [S]]; exact Symmetry.identity
    | @insert i I hi ih =>
      rw [show S (insert i I) = axialReflection i ∘ S I by funext x j; rw [Function.comp_apply,axis_apply]; by_cases hj : j = i <;> simp [S,hj,hi]]
      exact Symmetry.comp (r := axialReflection i) ⟨iso (axialHyperplane i 0),hx i⟩ ih
  rw [← (show S (Finset.univ.filter fun i => (f.2 i : ℤ) = -1) = (fun (x : AmbientSpace) i => ((f.2 i : ℤ) : ℝ)*x i) by funext x i; rcases Int.units_eq_one_or (f.2 i) with h|h <;> norm_num [S,h])]; exact hsign _
theorem frame (ha : 0 < a) (ht : ∀ v : AmbientSpace, (∀ i, ∃ q : ℤ, v i = (q : ℝ) * a) → σ.IsInvariant (SeparatedTuples.translate v)) (hx : ∀ i, σ.IsInvariant (axialReflection i)) (hs : ∀ i j hij, PositiveAt σ (swapPlane i j hij)) (f : PeriodicLattice.SignedFrame) : σ.IsInvariant f.actOnVector := by have hswap (i j : Fin 4) (hij : i < j) : Symmetry σ (pull (Equiv.swap i j)) := (by rw [(show pull (Equiv.swap i j) = (swapPlane i j hij).reflect from (swap_apply i j hij).symm)]; exact ⟨iso _,swap_invariant ha ht i j hij (hs i j hij)⟩); exact ((signs hx f).comp (permutation hswap f.1)).2
end PositiveAt  namespace PositiveAt  variable {σ : TupleFunctional} {H : ReflectingHyperplane}
theorem push_juxt {r : AmbientSpace → AmbientSpace} (hr : IsEuclidIsometry r) {X Y : SepTuple} (h : SepTuple.Composable X Y) (h' : SepTuple.Composable (push r X) (push r Y)) : push r (SepTuple.juxt X Y) = SepTuple.juxt (push r X) (push r Y) := by
  let R : ReflectionPositivity.EuclidIsometry := ⟨r,hr⟩; apply Subtype.ext; rw [SepTuple.juxt_val h']; have he (X : SepTuple) : (push r X).1 = X.1.map (ReflectionPositivity.pushFn R) := (by rw [show push r X = _ from ReflectionPositivity.push_eq R X];rfl); rw [he,he,he,SepTuple.juxt_val h,List.map_append]
theorem transport {H' : ReflectingHyperplane} {r : AmbientSpace → AmbientSpace} (h : PositiveAt σ H') (hr : IsEuclidIsometry r) (hi : σ.IsInvariant r) (hu : r '' H.positiveSide ⊆ H'.positiveSide) (he : H'.reflect ∘ r = r ∘ H.reflect) : PositiveAt σ H := by intro ι _ X hX c; let Y (b) := push r (X b); have hY (b) : Y b ∈ supportedIn H'.positiveSide := (separatedTuples_basic.2 _ _ hr hr 0 0 0).2.2.2.2.1 _ _ hu (hX b); refine (h Y hY c).trans_eq (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_); have e : push H'.reflect (Y b) = push r (push H.reflect (X b)) := (by rw [show Y b = push r (X b) from rfl,← push_comp (iso _) hr,he,push_comp hr (iso _)]); have hh := (separatedTuples_basic.1 H' _ _ (hY b) (hY b')).2; rw [e] at hh; rw [e,← push_juxt hr (separatedTuples_basic.1 H _ _ (hX b) (hX b')).2 hh,hi]
private def plusPlane (i j : Fin 4) (h : i < j) : ReflectingHyperplane := ⟨PeriodicLattice.coordVec i + PeriodicLattice.coordVec j, .inr ⟨i,j,h,.inl rfl⟩,0⟩
/-- The second diagonal in each coordinate plane is the image of the first under one axial reflection. -/ private theorem plus (i j : Fin 4) (hij : i < j) (hx : σ.IsInvariant (axialReflection j)) (h : PositiveAt σ (swapPlane i j hij)) : PositiveAt σ (plusPlane i j hij) := by
  refine transport h (iso (axialHyperplane j 0)) hx (by rintro _ ⟨x,hx',rfl⟩; change axialReflection j x ∈ (swapPlane i j hij).positiveSide; simp [ReflectingHyperplane.positiveSide,swapPlane,plusPlane,sub_dotProduct, add_dotProduct,PeriodicLattice.coordVec,single_dotProduct,axis_apply,hij.ne] at hx' ⊢; linarith) ?_
  · change (swapPlane i j hij).reflect ∘ axialReflection j = axialReflection j ∘ (plusPlane i j hij).reflect; rw [swap_apply]; funext x k; simp only [Function.comp_apply,axis_apply]; by_cases hi : k = i ∨ k = j
    · rcases hi with rfl|rfl <;> simp [plusPlane,ReflectingHyperplane.reflect,PeriodicLattice.coordVec,add_dotProduct,single_dotProduct,hij.ne,hij.ne'] <;> ring
    simp [plusPlane,ReflectingHyperplane.reflect,PeriodicLattice.coordVec,(not_or.mp hi).1,(not_or.mp hi).2,Equiv.swap_apply_of_ne_of_ne]
theorem all (hx : ∀ i, σ.IsInvariant (axialReflection i)) (ha : ∀ i, PositiveAt σ (axialHyperplane i 0)) (hd : ∀ i j hij, PositiveAt σ (swapPlane i j hij)) (H : ReflectingHyperplane) (h : H.offset = 0) : PositiveAt σ H := by obtain ⟨n,hn,c⟩ := H; change c = 0 at h; subst c; rcases hn with ⟨i,rfl⟩|⟨i,j,hij,rfl|rfl⟩; · { exact ha i }; · { exact plus i j hij (hx j) (hd i j hij) }; · { exact hd i j hij }
