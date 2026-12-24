import YangMills.Lattice.Analysis.HolomorphicAndRealAnalyticFacts
import YangMills.Continuum.Symmetry.LawOfTheTopFrequencies
import YangMills.Response.Symmetry.MotionsOfPlatesAndQuarterRotationsProof
namespace YangMills.Construction.EuclideanFunctionals
open YangMills.Construction.ReflectionPositivity.AxisMirror YangMills.Construction.RealPlane
def RotationFromProducts.InvariantOnComplexTuples : Prop := ∀ (M : SharpScale)
    (S : ConnFamily) (d : PlaneDataWithAperture M S), (∀ k : ℕ, 2 ≤ k → maxFrequency S d.angle k = 0) →
    ∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, ∀ g ∈ disjointComplexTuples k, centeredFnFree S
    (complexTuple fun i => (rotateMotion t).actFn (g i)) = centeredFnFree S (complexTuple g)
def FullOrthogonalInvariance.Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily)
    (d : PlaneDataWithAperture m S), (∀ n : ℕ, 2 ≤ n → maxFrequency S d.angle n = 0) →
    ∀ (n : ℕ) (hn : 2 ≤ n) (R : Matrix.orthogonalGroup (Fin 4) ℝ), ∀ X ∈ sepN n,
    Ambient.evalOrZero (S.fn n hn) ((EuclidMotion.ofOrthogonalMatrix R).actList X) = Ambient.evalOrZero (S.fn n hn) X
end YangMills.Construction.EuclideanFunctionals

noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.TangentialAnalyticity
def shiftedComponents {p q : ℕ} (a : Fin p → R4 → ℂ) (b : Fin q → R4 → ℂ) (u : R4) (r : ℝ) : Fin (p + q) → R4 → ℂ :=
  Fin.append a fun k => (EuclidMotion.transl (r • u)).actFn (b k)
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (σ : EuclidFunctionalWithRecon m S),
    σ.ConeCondition → ∀ (μ : Fin 4) (c δ : ℝ), 0 < δ → ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
    ∀ a ∈ disjointComplexTuples p, ∀ b ∈ disjointComplexTuples q,
      (∀ l, supp (a l) ⊆ {x | x μ < c - δ}) → (∀ k, supp (b k) ⊆ {x | c + δ < x μ}) →
    ∀ u : R4, u μ = 0 → (∀ r : ℝ, shiftedComponents a b u r ∈ disjointComplexTuples (p + q)) ∧
      AnalyticOnNhd ℝ (fun r => centeredFnFree S (complexTuple (shiftedComponents a b u r))) Set.univ
end YangMills.Construction.EuclideanFunctionals.TangentialAnalyticity

namespace YangMills.Construction.EuclideanFunctionals.HarmonicDensity
open YangMills.Construction.RealPlane YangMills.Construction.ForwardTube MeasureTheory
open Filter Topology
section
variable {q : ℕ}
/-- The radius depends only on the centres. The transverse labels may be chosen afterwards. -/
def ProductValuesNear {n : ℕ} (S : ConnFamily) (F : (Fin n → realLabels) → (Fin n → RealPlane) → ℂ)
    (y : Fin n → RealPlane) : Prop := ∃ ρ > 0, ∀ (φ : Fin n → realLabels) (α : Fin n → RealPlane → ℂ),
    (∀ i, α i ∈ complexProfiles) → (∀ i, α i ≠ 0) → (∀ i, tsupport (α i) ⊆ openDiscAt (y i) ρ) → (Pairwise fun i j =>
    Disjoint (tsupport (α i)) (tsupport (α j))) ∧ centeredFnAtProducts S α φ = profileIntegral α (F φ)
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    maxFrequency S d.angle (q + 1) = 0 → (∀ y ∈ orderedRealTuples q, ProductValuesNear S
    (pointHarmonic S d.angle 0 (q + 1)) y) ∧ ∀ (φ : Fin (q + 1) → realLabels), ∀ y ∈ injectivePointTuples (q + 1),
    ∀ t : ℝ, pointHarmonic S d.angle 0 (q + 1) φ (mapPoints (rotate t) y) = pointHarmonic S d.angle 0 (q + 1) φ y
end
section
variable {n : ℕ} {α : Fin n → RealPlane → ℂ}
theorem profileIntegrand_eq (α : Fin n → RealPlane → ℂ) (f : (Fin n → RealPlane) → ℂ) :
    profileIntegrand α f = fun y => (∏ i, α i (y i)) * f y := funext fun y => by
  if hy : y ∈ Set.univ.pi fun i => tsupport (α i) then exact Set.indicator_of_mem hy _ else ?neg
  · rw [profileIntegrand, Set.indicator_of_notMem hy]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy; obtain ⟨i, hi⟩ := hy
    have hz : α i (y i) = 0 := image_eq_zero_of_notMem_tsupport hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
theorem profileIntegral_congr {F G : (Fin n → RealPlane) → ℂ}
    (h : ∀ y ∈ Set.univ.pi (fun i => tsupport (α i)), F y = G y) : profileIntegral α F = profileIntegral α G := by
  unfold profileIntegral; congr 1; funext y
  by_cases hy : y ∈ Set.univ.pi fun i => tsupport (α i)
  · simp [profileIntegrand, Set.indicator_of_mem hy, h y hy]
  · simp [profileIntegrand, Set.indicator_of_notMem hy]
theorem profileIntegral_rotate (t : ℝ) (α : Fin n → RealPlane → ℂ) (K : (Fin n → RealPlane) → ℂ) : profileIntegral
    (fun i => α i ∘ RealPlane.rotate (-t)) K = profileIntegral α (fun y => K (mapPoints (RealPlane.rotate t) y)) := by
  let Φ : (Fin n → RealPlane) → Fin n → RealPlane := fun y i => rotateIsometry t (y i)
  have hΦ : MeasurePreserving Φ volume volume := volume_preserving_pi fun _ => (rotateIsometry t).measurePreserving
  have hemb : MeasurableEmbedding Φ :=
    (Homeomorph.piCongrRight fun _ => (rotateIsometry t).toHomeomorph).measurableEmbedding
  unfold profileIntegral
  rw [← hΦ.integral_comp hemb, profileIntegrand_eq, profileIntegrand_eq]; congr 1
  refine funext fun y => congrArg (· * K (Φ y)) ?_
  exact Finset.prod_congr rfl fun i _ => congrArg (α i) ((rotateIsometry t).symm_apply_apply (y i))
theorem pi_tsupport_subset_injective (hd : Pairwise fun i j => Disjoint (tsupport (α i)) (tsupport (α j))) :
    (Set.univ.pi fun i => tsupport (α i)) ⊆ injectivePointTuples n := fun ⦃y⦄ hy ⦃i⦄ ⦃j⦄ e => by
  by_contra hij; exact Set.disjoint_left.1 (hd hij) (hy i (Set.mem_univ i)) (e ▸ hy j (Set.mem_univ j))
end
section
open YangMills.Construction.EuclideanFunctionals.TangentialAnalyticity
open YangMills.Construction.EuclideanFunctionals.MomentSymmetry
open scoped Classical
variable {n : ℕ}
def blockVec {n : ℕ} {E : Type} [Zero E] (J : Finset (Fin n)) (v : E) : Fin n → E :=
  fun l => if l ∈ J then v else 0

/-- Separate a projected coincidence by moving all entries above a cut. Avoid the
finitely many shifts that would introduce a coincidence across that cut. -/
theorem separateByCuts {n : ℕ} (a : Fin 4) (B : Fin 4 → Prop) (V : (Fin n → R4) → Prop)
    (base : ∀ x : Fin n → R4, Function.Injective (fun i => x i a) → V x) (step : ∀ x : Fin n → R4, ∀ μ,
    B μ → ∀ (J : Finset (Fin n)) i j, i ∉ J → j ∈ J → ∀ lo hi : ℝ, lo < hi → (∀ l, l ∉ J → x l μ ≤ lo) →
    (∀ l, l ∈ J → hi ≤ x l μ) → ∀ r : ℝ, V (x + r • blockVec J (PeriodicLattice.coordVec a)) → V x) :
    ∀ x : Fin n → R4, (∀ i j, x i a = x j a → (∀ μ, B μ → x i μ = x j μ) → i = j) → V x := by
  let pairs (x : Fin n → R4) := Finset.univ.filter fun q : Fin n × Fin n => x q.1 a = x q.2 a
  intro x hx
  induction x using (measure (fun z => (pairs z).card)).wf.induction with
  | h x ih =>
    by_cases h : ∃ i j μ, B μ ∧ x i a = x j a ∧ x i μ < x j μ
    case neg =>
      push Not at h
      exact base x fun i j e => hx i j e fun μ hμ => le_antisymm (h j i μ hμ e.symm) (h i j μ hμ e)
    obtain ⟨i, j, μ, hB, he, hij⟩ := h
    let f := fun l => x l μ
    let J := Finset.univ.filter fun l => f j ≤ f l
    have hi : i ∉ J := by simp [J, f, not_le.mpr hij]
    have hj : j ∈ J := by simp [J]
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun l => l ∉ J) f ⟨i, by simp [hi]⟩
    have hgap : f k < f j := lt_of_not_ge fun h =>
      (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨r,hr⟩ := (Set.finite_range fun q : Fin n × Fin n =>
      x q.1 a - x q.2 a).infinite_compl.nonempty
    refine step x μ hB J i j hi hj (f k) (f j) hgap
      (fun l hl => hmax l (by simp [hl])) (fun l hl => (Finset.mem_filter.mp hl).2) r ?_
    let y := x + r • blockVec J (PeriodicLattice.coordVec a)
    -- A surviving pair is on the same side of the cut. Its two
    -- displacements cancel in every coordinate.
    have together {l k} (e : y l a = y k a) (hl : l ∈ J) : k ∈ J := by
      by_contra hk; simp [y, blockVec, hl, hk, PeriodicLattice.coordVec] at e
      exact hr ⟨(k,l), by simp [← e]⟩
    have cancel {l k} (e : y l a = y k a) (ν) (eq : y l ν = y k ν) : x l ν = x k ν := by
      have hm : l ∈ J ↔ k ∈ J := ⟨together e, together e.symm⟩; simpa [y, blockVec, hm] using eq
    refine ih y (Finset.card_lt_card ?_) fun l k e h => hx l k (cancel e a e) fun ν hν => cancel e ν (h ν hν)
    refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,?_⟩
    · intro q hq; obtain ⟨hq, e⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq, cancel e a e⟩
    · exact fun h => hi (together (Finset.mem_filter.mp h).2.symm hj)

theorem disjoint_supp_productFunction {α β : RealPlane → ℂ} {φ ψ : realLabels}
    (h : Disjoint (tsupport α) (tsupport β)) : Disjoint (supp (productFunction α φ)) (supp (productFunction β ψ)) :=
  Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h
    (MotionMulRules.supp_productFunction_subset α φ hx).1 (MotionMulRules.supp_productFunction_subset β ψ hx').1
theorem centeredFnFree_comp_equiv {S : ConnFamily} (hsym : PermInvariant S) {N : ℕ} (hN : N = n)
    (hn : 2 ≤ n) (ς : Fin N ≃ Fin n) (h : Fin n → R4 → ℂ) (hh : ComplexComponents h) :
    centeredFnFree S (complexTuple (h ∘ ς)) = centeredFnFree S (complexTuple h) := by
  subst hN; exact hsym N hn ς h hh
def shiftedPart (J : Finset (Fin n)) (f : Fin n → R4 → ℂ) (u : R4) (r : ℝ) : Fin n → R4 → ℂ :=
  fun l => (EuclidMotion.transl (r • blockVec J u l)).actFn (f l)
/-- Apply tangential analyticity in the original labelling by sorting the two
sides of a cut once and then pulling back by the inverse permutation. -/
theorem shiftedPart_extension {m : SharpScale} {S : ConnFamily}
    (σ : EuclidFunctionalWithRecon m S) (hcone : σ.ConeCondition)
    (hsym : PermInvariant S) (hslide : TangentialAnalyticity.Holds)
    (μ : Fin 4) {c δ : ℝ} (hδ : 0 < δ) (J : Finset (Fin n))
    {i j : Fin n} (hi : i ∉ J) (hj : j ∈ J) {f : Fin n → R4 → ℂ} (hf : f ∈ disjointComplexTuples n)
    (hlow : ∀ l, l ∉ J → ∀ z ∈ supp (f l), z μ < c - δ)
    (hhigh : ∀ l, l ∈ J → ∀ z ∈ supp (f l), c + δ < z μ) (u : R4) (hu : u μ = 0) :
    (∀ s : ℝ, shiftedPart J f u s ∈ disjointComplexTuples n) ∧
    AnalyticOnNhd ℝ (fun s => centeredFnFree S (complexTuple (shiftedPart J f u s))) Set.univ := by
  let L := {l // l ∉ J}; let H := {l // l ∈ J}
  let p := Fintype.card L; let q := Fintype.card H
  let e : Fin p ≃ L := (Fintype.equivFin L).symm
  let d : Fin q ≃ H := (Fintype.equivFin H).symm
  let ε : Fin (p + q) ≃ Fin n := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e d).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ J))))
  have hp : 1 ≤ p := Fintype.card_pos_iff.2 ⟨⟨i,hi⟩⟩
  have hq : 1 ≤ q := Fintype.card_pos_iff.2 ⟨⟨j,hj⟩⟩
  let a : Fin p → R4 → ℂ := fun l => f (e l).1
  let b : Fin q → R4 → ℂ := fun l => f (d l).1
  have ha : a ∈ disjointComplexTuples p := ⟨fun _ => hf.1 _, fun _ _ h => hf.2 fun w => h (e.injective (Subtype.ext w))⟩
  have hb : b ∈ disjointComplexTuples q := ⟨fun _ => hf.1 _, fun _ _ h => hf.2 fun w => h (d.injective (Subtype.ext w))⟩
  obtain ⟨hm,hG⟩ := hslide m S σ hcone μ c δ hδ p q hp hq a ha b hb
    (fun l _ hz => hlow _ (e l).2 _ hz) (fun l _ hz => hhigh _ (d l).2 _ hz) u hu
  have eq (s : ℝ) : shiftedPart J f u s = shiftedComponents a b u s ∘ ε.symm := funext fun l => by
    obtain ⟨k,rfl⟩ := ε.surjective l
    rw [Function.comp_apply, Equiv.symm_apply_apply]; refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have hk : ε (Fin.castAdd q k) = (e k).1 := by simp [ε, Equiv.sumCompl]
      rw [hk, shiftedPart, blockVec, if_neg (e k).2, shiftedComponents, Fin.append_left]
      funext z; simp [EuclidMotion.actFn_transl, a]
    · have hk : ε (Fin.natAdd p k) = (d k).1 := by simp [ε, Equiv.sumCompl]
      rw [hk, shiftedPart, blockVec, if_pos (d k).2, shiftedComponents, Fin.append_right]
  refine ⟨fun s => ?_, hG.congr isOpen_univ fun s _ => ?_⟩
  · rw [eq]; exact ⟨fun _ => (hm s).1 _, fun _ _ h => (hm s).2 (ε.symm.injective.ne h)⟩
  · rw [eq]
    exact (centeredFnFree_comp_equiv hsym (by simpa using Fintype.card_congr ε.symm)
      (by omega) ε.symm _ ((mem_disjointComplexTuples_iff (by omega) _).1 (hm s))).symm
end
theorem continuous_embedPlaneTuple (p : ℕ) : Continuous (embedPlaneTuple : (Fin p → RealPlane) → Fin p → ℂ × ℂ) :=
  (embedPlaneTupleCLM p).continuous
theorem holds (hone : UnionKernel.Holds) (hharm : DistinctHarmonics.Holds) :
    Holds := fun m S e q hq htop => by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hh := fun h φ => hharm m S e (q' + 1) hq h φ
  have ht := fun φ υ ς => hone m S e (q' + 1) hq φ υ ς
  refine ⟨@fun y hy => ?_, @fun φ y hy t => ?_⟩
  · let φ₀ : Fin (q' + 1 + 1) → realLabels := fun _ => ⟨0, contDiff_const, HasCompactSupport.zero⟩
    obtain ⟨υ, ς, hz⟩ : ∃ (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q' + 1 + 1))),
        embedPlaneTuple y ∈ orderedTube υ ς := by
      simpa [orderedRealTuples, orderedTubeUnion, Set.mem_iUnion] using hy
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ((ht φ₀ υ ς).1.1.preimage (continuous_embedPlaneTuple _)) y hz
    refine ⟨ρ, hρ, fun φ α hα hne hs => ?_⟩
    have hin (y' : Fin (q' + 1 + 1) → RealPlane) (hy' : ∀ i, y' i ∈ tsupport (α i)) :
        embedPlaneTuple y' ∈ orderedTube υ ς := hball ((dist_pi_lt_iff hρ).2 fun i => by
      simpa [dist_eq_norm, openDiscAt] using hs i (hy' i))
    obtain ⟨hd, eq⟩ := (ht φ υ ς).2.1 α hα hin hne
    refine ⟨hd, eq.trans (profileIntegral_congr fun y' hy' => ?_)⟩
    have hz' := hin y' fun i => hy' i (Set.mem_univ i)
    have hm : y' ∈ orderedRealTuples (q' + 1) := show embedPlaneTuple y' ∈ orderedTubeUnion (q' + 1) by
      exact Set.mem_iUnion.2 ⟨υ, Set.mem_iUnion.2 ⟨ς, hz'⟩⟩
    refine ((ht φ rightAngleZero 1).2.2.1.1 υ ς _ hz').symm.trans ?_
    have h0 : imagBoostTuple 0 (embedPlaneTuple y') = embedPlaneTuple y' := funext fun i => by
      simp [imagBoostTuple, imagBoost, TubeSemigroup.complexBoost_zero]
    simpa [h0, htop, pointHarmonic, MaxFrequencyFacts.symmIcc] using (hh 0 φ).1 y' hm 0
  · simpa [pointHarmonic] using (hh 0 φ).2.2.2.2.1 y hy t
end YangMills.Construction.EuclideanFunctionals.HarmonicDensity
end
