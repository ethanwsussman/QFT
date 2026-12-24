import YangMills.Flow.Coupling.SliceOfTheTreesOfAChainProof
import YangMills.Flow.Coupling.DriftOfALeastPointIsLinearProof
import YangMills.Flow.Coupling.ColourCoordinatesOfATowerProof
import YangMills.Expansion.Coupling.CompositionKeepsTheCoefficientProof
open Filter
open scoped Topology Quaternion Matrix.Norms.L2Operator

namespace YangMills.Construction.RunningCouplingSlope
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace TransportTriangular
open Filter Tower Matrices Conventions Matrix
open scoped Classical
section LevelCoordinates
open BlockAverages ColdStepAtMirrorFrames Conventions
variable {L n K : ℕ}
noncomputable def levelCoordsLinear (j : Fin K) :
    (Edge L n K j → ComplexMatrix2) →ₗ[ℝ] (LevelCoord (frameAtStep L n K j) → ℝ) where
  toFun := levelCoords j
  map_add' A B := funext fun e => by
    rcases e with i | i <;> simp [levelCoords, RunningCouplingSlope.suTwoComponents_add]
  map_smul' r A := funext fun e => by
    rcases e with i | i <;> simp [levelCoords, RunningCouplingSlope.suTwoComponents_smul]
end LevelCoordinates
variable {L n K : ℕ} [NeZero L]
private theorem transport_succ_of_zero_coords (hxor : Tower.OrientationDichotomyThroughTop L n K)
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {X : ChainPoint L n K} (hX : IsCompactValued X)
    (ξ : LevelForms L n K) (j : Fin K) (h : levelCoords j (tangentTransport X ξ j) = 0) :
    tangentTransport X ξ ((j : ℕ) + 1) = (ξ.2 j : Edge L n K ((j : ℕ) + 1) → ComplexMatrix2) := by
  have hm := MinimizerDrift.tangentTransport_mem_edgeFormSpace hxor hX ξ j.2.le
  have hz : (⟨_, hm⟩ : edgeFormSpace L n K j) = 0 := by
    refine FibreActionProof.edgeForm_ext fun c hc => TreeSlice.eq_zero_of_suTwoComponents (hm.1 _ hc) (funext fun i => ?_)
    obtain ⟨e, he⟩ := FibreHessianSteps.exists_levelCoord hL hn j ⟨c, hc⟩ i
    exact (he (tangentTransport X ξ j)).symm.trans (congrFun h e)
  exact tangentTransport_succ_of_zero X ξ j.2 (congrArg Subtype.val hz)

/-- Before the first nonzero slot, no field has moved. Hence transport
on the slot basis is lower triangular with identity blocks. -/
theorem transport_matrix {k : ℕ} (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {X : ChainPoint L n (k+1)} (hX : IsCompactValued X)
    (p : LevelForms L n (k+1) →ₗ[ℝ] EuclideanSpace ℝ (ChainCoord L n (k+1)))
    (s : EuclideanSpace ℝ (ChainCoord L n (k+1)) →ₗ[ℝ] LevelForms L n (k+1))
    (hp : ∀ ξ, WithLp.ofLp (p ξ) = slotCoords ξ) (hps : p ∘ₗ s = LinearMap.id) :
    ∃ N : Matrix (ChainCoord L n (k+1)) (ChainCoord L n (k+1)) ℝ, N.det = 1 ∧
      (∀ ξ, N *ᵥ WithLp.ofLp (p ξ) = transportCoords X ξ) ∧ ∀ ξ, slotCoords ξ = 0 → topDeriv X ξ = finalNoise ξ := by
  have hx : OrientationDichotomyThroughTop L n (k+1) := RealLinearMaps.orientationThroughTop hL hn
  have early (ξ : LevelForms L n (k+1)) (j : ℕ) (hj : j < k+1) (h : ∀ e, coordLevel e < j → slotCoords ξ e = 0) (b) :
      transportCoords X ξ ⟨⟨j,hj⟩,b⟩ = slotCoords ξ ⟨⟨j,hj⟩,b⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h' : j < k+1 := by omega
      have hz : levelCoords (⟨j,h'⟩ : Fin (k+1)) (tangentTransport X ξ j) = 0 :=
        funext fun i => (ih h' (fun e he => h e (by omega)) i).trans
          (h ⟨⟨j,h'⟩,i⟩ (Nat.lt_succ_self j))
      exact congrArg (fun B => levelCoords (⟨j+1,hj⟩ : Fin (k+1)) B b)
        (transport_succ_of_zero_coords hx hL hn hX ξ ⟨j,h'⟩ hz)
  have vanishes (ξ : LevelForms L n (k+1)) (h : slotCoords ξ = 0) : transportCoords X ξ = 0 :=
    funext fun e => (early ξ e.1 e.1.2 (fun i _ => congrFun h i) e.2).trans (congrFun h e)
  choose t ht using fun j : Fin (k+1) => MinimizerDrift.exists_tangentTransport_linear hx hX j.2.le
  let T := LinearMap.pi fun e : ChainCoord L n (k+1) => (LinearMap.proj e.2) ∘ₗ
    levelCoordsLinear e.1 ∘ₗ (edgeFormSpace L n (k+1) e.1).subtype ∘ₗ t e.1
  have hT (ξ) : T ξ = transportCoords X ξ := funext fun e => congrArg (fun B => levelCoords e.1 B e.2) (ht e.1 ξ)
  let S := s ∘ₗ (WithLp.linearEquiv 2 ℝ (ChainCoord L n (k+1) → ℝ)).symm.toLinearMap
  have hS (x) : slotCoords (S x) = x :=
    (hp _).symm.trans (congrArg WithLp.ofLp (LinearMap.congr_fun hps (WithLp.toLp 2 x)))
  refine ⟨LinearMap.toMatrix' (T ∘ₗ S),?_,?_,?_⟩
  · apply LinearConstraint.LevelwiseDeterminant.det_unitriangular coordLevel
    intro e f hef; rw [LinearMap.toMatrix'_apply,LinearMap.comp_apply,hT]
    refine (early _ e.1 e.1.2 (fun i hi => ?_) e.2).trans ?_
    · rw [hS,Pi.single_eq_of_ne (fun h => ?_)]; subst i; exact (not_lt_of_ge hef) hi
    · simp [hS,Pi.single_apply,Matrix.one_apply]
  · intro ξ; rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← hT ξ, ← sub_eq_zero, ← map_sub, hT]
    apply vanishes; rw [← hp,map_sub]; change WithLp.ofLp (p (s (p ξ)) - p ξ) = 0
    rw [show p (s (p ξ)) = p ξ from LinearMap.congr_fun hps _,sub_self] <;> rfl
  · intro ξ hξ
    have hspec : IsTopDeriv X (topDeriv X) := Classical.epsilon_spec (p := IsTopDeriv X)
      (MinimizerDrift.exists_tangentTransport_linear hx hX le_rfl)
    exact Subtype.ext ((hspec ξ).trans (transport_succ_of_zero_coords hx hL hn hX ξ
      (Fin.last k) (funext fun i => congrFun (vanishes ξ hξ) ⟨Fin.last k, i⟩)))
end TransportTriangular
end YangMills.Construction.RunningCouplingSlope
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace YangMills.Construction.RunningCouplingSlope
open Tower BlockAverages ColdStepAtMirrorFrames TorusFields Matrices Conventions
namespace SlotCoordinates
open TreeSlice (ofComponents ofComponents_suTwoComponents suTwoComponents_ofComponents)
open FibreHessianSteps (levelEquiv)
open TransportTriangular (levelCoordsLinear)
private theorem halfTrace_mul_re {A B : ComplexMatrix2} (hA : A ∈ ComplexMatrix2.hermitianTraceless)
    (hB : B ∈ ComplexMatrix2.hermitianTraceless) :
    (ComplexMatrix2.halfTrace (A * B)).re = ∑ c : Fin 3, suTwoComponents A c * suTwoComponents B c := by
  rw [← ofComponents_suTwoComponents hA, ← ofComponents_suTwoComponents hB,
    suTwoComponents_ofComponents, suTwoComponents_ofComponents]
  simp [ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, ofComponents, Complex.mul_re]
  ring
variable {L n K : ℕ}
private theorem edgeFormPairing_re_eq (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) (j : Fin K)
    {B B' : Edge L n K j → ComplexMatrix2} (hB : B ∈ edgeFormSpace L n K j) (hB' : B' ∈ edgeFormSpace L n K j) :
    (edgeFormPairing B B').re = dotProduct (levelCoords j B) (levelCoords j B') := by
  classical
  letI : NeZero L := ⟨hL.pos.ne'⟩
  letI := Fintype.ofFinite (PositiveEdge L n K j)
  let g (p : PositiveEdge L n K j × Fin 3) := suTwoComponents (B p.1.1) p.2 * suTwoComponents (B' p.1.1) p.2
  unfold edgeFormPairing traceFinsumPairing restrictToPositiveEdges
  rw [finsum_eq_sum_of_fintype, Complex.re_sum]; refine Eq.trans (show _ = ∑ b, g b from ?_) ?_
  · rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun b _ => halfTrace_mul_re (hB.1 _ b.2) (hB'.1 _ b.2)
  · rw [← (levelEquiv hL hn j).sum_comp g]
    exact Finset.sum_congr rfl fun e _ => by cases e <;> rfl
variable {k : ℕ}
private noncomputable def slotLinearMap (L n k : ℕ) : LevelForms L n (k + 1) →ₗ[ℝ] EuclideanSpace ℝ
    (ChainCoord L n (k + 1)) := (WithLp.linearEquiv 2 ℝ (ChainCoord L n (k + 1) → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun e : ChainCoord L n (k + 1) => (LinearMap.proj e.2) ∘ₗ levelCoordsLinear e.1 ∘ₗ
    (edgeFormSpace L n (k + 1) e.1).subtype ∘ₗ slotOfLevel e.1
private theorem levelPairing_eq (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) (ξ ξ' : LevelForms L n (k + 1)) :
    levelPairing (formValues ξ) (formValues ξ') = dotProduct (slotCoords ξ) (slotCoords ξ') +
        (edgeFormPairing ((finalNoise ξ : edgeFormSpace L n (k + 1) (k + 1)) : Edge L n (k + 1) (k + 1) → ComplexMatrix2)
          ((finalNoise ξ' : edgeFormSpace L n (k + 1) (k + 1)) : Edge L n (k + 1) (k + 1) → ComplexMatrix2)).re := by
  have hd : dotProduct (slotCoords ξ) (slotCoords ξ') =
      ∑ j : Fin (k + 1), (edgeFormPairing (slotOfLevel j ξ).val (slotOfLevel j ξ').val).re := by
    simp only [dotProduct, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (edgeFormPairing_re_eq hL hn j (slotOfLevel j ξ).2 (slotOfLevel j ξ').2).symm
  rw [hd, Fin.sum_univ_succ]; simp only [levelPairing, formValues]
  rw [Fin.sum_univ_castSucc, add_assoc]; rfl
open Module in
private theorem slotDimension (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) : finrank ℝ (LevelForms L n (k + 1)) =
      finrank ℝ (EuclideanSpace ℝ (ChainCoord L n (k + 1)) × edgeFormSpace L n (k + 1) (k + 1)) := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let _ : ∀ j, Fintype (PositiveEdge L n (k+1) j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (Vertex L n (k+1) j) := fun _ => Fintype.ofFinite _
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k := k+1) hL hn
  have := Module.Finite.equiv P.topFormCoords.symm
  let d (j : ℕ) := Fintype.card (Fin 3 × PositiveEdge L n (k+1) j)
  have hdim (j : Fin (k + 1)) : Fintype.card (LevelCoord (frameAtStep L n (k + 1) j)) = d j :=
    Fintype.card_congr ((levelEquiv hL hn j).trans (Equiv.prodComm _ _))
  rw [P.formCoords.finrank_eq, finrank_pi, finrank_prod, finrank_euclideanSpace,
    P.topFormCoords.finrank_eq, finrank_pi, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [hdim]; change d 0 + (∑ j : Fin (k+1), d (j.val+1)) = (∑ j : Fin (k+1), d j) + d (k+1)
  rw [Fin.sum_univ_castSucc (fun j : Fin (k + 1) => d ((j : ℕ) + 1)),
    Fin.sum_univ_succ (fun j : Fin (k + 1) => d j), add_assoc] <;> rfl
end SlotCoordinates
open SlotCoordinates in
theorem slotCoordsIsometry_holds : SlotCoordsIsometry := fun L hL k n hn => by
  have hA : LevelFormsEuclidean L n (k + 1) := PauliCoordinates.levelFormsEuclidean_of hL hn
  have hB : EdgeFormsEuclidean L n (k + 1) (k + 1) := PauliCoordinates.edgeFormsEuclidean_of hL hn
  haveI := hA.1; haveI := hB.1
  let p := slotLinearMap L n k
  let q : LevelForms L n (k + 1) →ₗ[ℝ] edgeFormSpace L n (k + 1) (k + 1) := finalNoise
  have hi : Function.Injective (p.prod q) := (injective_iff_map_eq_zero (p.prod q)).mpr fun ξ hξ => by
    apply hA.2.choose.definite ξ
    have hs : slotCoords ξ = 0 := congrArg WithLp.ofLp (congrArg Prod.fst hξ : p ξ = 0)
    have hq : finalNoise ξ = 0 := congrArg Prod.snd hξ
    rw [hA.2.choose_spec ξ ξ, levelPairing_eq hL hn, hs, hq, zero_dotProduct, zero_add, ← hB.2.choose_spec 0 0]
    letI := hB.2.choose
    exact InnerProductSpace.Core.inner_zero_left (𝕜 := ℝ) (0 : edgeFormSpace L n (k + 1) (k + 1))
  let e := LinearMap.linearEquivOfInjective (p.prod q) hi (slotDimension hL hn)
  let s := e.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  let i := e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  exact ⟨hA, hB, p, s, i, fun _ => rfl, levelPairing_eq hL hn, LinearMap.ext fun x => congrArg Prod.fst
    (e.apply_symm_apply (x, 0)), LinearMap.ext fun x => congrArg Prod.snd (e.apply_symm_apply (x, 0)),
    LinearMap.ext fun y => congrArg Prod.fst (e.apply_symm_apply (0, y)),
    LinearMap.ext fun y => congrArg Prod.snd (e.apply_symm_apply (0, y))⟩
end YangMills.Construction.RunningCouplingSlope

namespace YangMills.Construction.RunningCouplingSlope.FirstVariationProof
open BlockAverages TorusFields SlopeCoefficient SlopeCoefficient.Pullback
open Tower hiding trivialField

-- Smooth Levels
variable {L n k m : ℕ} {a ρ : ℝ}

def SmoothPath {m : ℕ} (V : ℝ → TorusField m) : Prop :=
  V 0 = trivialField m ∧ ∀ b : TorusBond m, ContDiffAt ℝ 2 (fun s => ((V s b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) 0

theorem smooth_expAlong (B : TorusBond m → imaginaryQuaternions) : SmoothPath (expAlong m B) := by
  exact ⟨(Diagonal.along_exp B).1, fun b => Diagonal.smooth_exp (B b)⟩

theorem SmoothPath.observe [NeZero m] {V : ℝ → TorusField m} (hV : SmoothPath V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : TorusField m → E)
    (h : ∀ (k : ℕ) (c : Fin k → TorusBond m) (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 2
    (fun σ : Fin k → ℝ => g (perturb c X σ (trivialField m))) 0) : ContDiffAt ℝ 2 (fun s => g (V s)) 0 := by
  obtain ⟨hw0,hw,hex⟩ := smooth_logPath (V:=V) hV.1 hV.2
  have hc := LocalDensityCoefficient.contDiffAt_expOfCoords (g := g) (r := 2) h; rw [← hw0] at hc
  refine (hc.comp 0 hw).congr_of_eventuallyEq ?_; filter_upwards [hex] with s hs
  simp [Function.comp, hs]

theorem SmoothPath.through [NeZero m] {V : ℝ → TorusField m} (hV : SmoothPath V)
    {p : TorusField m → TorusField n} (h0 : p (trivialField m) = trivialField n)
    (hsm : ∀ (k : ℕ) (c : Fin k → TorusBond m) (X : Fin k → imaginaryQuaternions) (b : TorusBond n),
      ContDiffAt ℝ 2 (fun σ : Fin k → ℝ => ((p (perturb c X σ (trivialField m)) b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) 0) :
    SmoothPath (p ∘ V) := by
  refine ⟨by rw [Function.comp_apply, hV.1, h0], fun b => ?_⟩
  exact hV.observe (fun U => (p U b.1 b.2 : ℍ[ℝ])) fun k c X => hsm k c X b

theorem smooth_levels (hB : MinimizerIsBlockMap) (ha : 0 < a) [HasColdData a L]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hm : 2 * L ≤ m)
    {V : ℝ → TorusField m} (hV : SmoothPath V) (s k : ℕ) : SmoothPath (minimizerBelow a ρ L k s m ∘ V) := by
  induction s generalizing m k with
  | zero => exact hV
  | succ s ih =>
    have : NeZero m := ⟨by have := hL.pos; omega⟩
    have h := hB a ha L hL (k - 1) ρ h0 h1
    exact ih (hm.trans (Nat.le_mul_of_pos_right m hL.pos))
      (hV.through (h.map_trivial m hm) (h.contDiffAt_perturb m hm)) (k-1)

theorem smooth_chain (hD : NormalizedMeanAtOne) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {V : ℝ → TorusField (2 * L ^ n)} {X : ℝ → ChainPoint L n k}
    (hV : ∀ j ≤ k, SmoothPath (minimizerBelow a ρ L k (k - j) (2 * L ^ n) ∘ V)) (hX : ∀ᶠ s in 𝓝 (0 : ℝ),
    RepresentsMinimizerChain a ρ (V s) (X s)) : (∀ b, ContDiffAt ℝ 2 (fun s => (X s).fine b) 0 ∧ (X 0).fine b = 1) ∧
    (∀ i b, ContDiffAt ℝ 2 (fun s => (X s).noise i b) 0 ∧ (X 0).noise i b = 1) := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hpos (j) (hj : j ≤ k) (b : PositiveEdge L n k j) :
      ContDiffAt ℝ 2 (fun s => levelField (X s) j b.1) 0 ∧ levelField (X 0) j b.1 = 1 := by
    obtain ⟨z, μ, hb⟩ := positiveEdge_representation hL hj b; rw [hb]
    let Q := SoftAverages.quaternionToMatrixRingHom.toAddMonoidHom.toRealLinearMap
      SoftAverages.continuous_quaternionToMatrix
    refine ⟨(Q.contDiff.contDiffAt.comp 0 ((hV j hj).2 (z, μ))).congr_of_eventuallyEq ?_, ?_⟩
    · exact hX.mono fun s hs => (hs j hj).2 z μ
    · have h0 := (hV j hj).1; rw [Function.comp_apply] at h0
      rw [(hX.self_of_nhds j hj).2, h0]; exact SoftAverages.quaternionToMatrix_one
  have hlev (j) (hj : j ≤ k) (b : Edge L n k j) :
      ContDiffAt ℝ 2 (fun s => levelField (X s) j b) 0 ∧ levelField (X 0) j b = 1 := by
    by_cases hb : b.IsPositivelyOriented
    · exact hpos j hj ⟨b, hb⟩
    obtain ⟨hd, h0⟩ := hpos j hj ⟨b.opposite, PeriodicLattice.Bond.opposite_isPositivelyOriented hb⟩
    have he : ∀ᶠ s in 𝓝 (0 : ℝ), levelField (X s) j b = (levelField (X s) j b.opposite)⁻¹ := by
      filter_upwards [hX] with s hs
      simpa only [PeriodicLattice.Bond.opposite_opposite] using (hs j hj).1.2 b.opposite (Set.mem_univ _)
    refine ⟨(SmoothChain.contDiffAt_matInv hd (by rw [h0]; simp)).congr_of_eventuallyEq he, ?_⟩
    rw [he.self_of_nhds, h0, inv_one]
  refine ⟨hlev 0 (Nat.zero_le _), fun i b => ?_⟩
  have hz : levelField (X 0) i = fun _ => 1 := funext fun c => (hlev i i.2.le c).2
  obtain ⟨hc, hr, hm, -⟩ := hD L hL n k i hn i.2 b.1 b.2
  let M (s : ℝ) := normalizedMean (levelField (X s) i) b.1; have h0 : M 0 = 1 := by simp [M, hz, hm]
  have hM : ContDiffAt ℝ 2 M 0 := (SmoothChain.contDiffAt_contourNormalization (m := 2)
    (V := fun s => levelField (X s) i) (fun c => (hlev i i.2.le c).1)
    (by simp [hz]) b.1 (by rw [hz, hc]; simp) (by rw [hz, hr]; simp)).2
  have hu : IsUnit (M 0).det := by simp [h0]
  have hmul (s : ℝ) : levelField (X s) (i + 1) b.1 = (X s).noise i b * M s :=
    TransportLocality.levelField_positive (X s) i.2 b.2
  refine ⟨((hlev _ i.2 b.1).1.mul (SmoothChain.contDiffAt_matInv hM hu)).congr_of_eventuallyEq ?_, ?_⟩
  · have hd : Continuous (fun A : Matrices.ComplexMatrix2 => A.det) := continuous_id.matrix_det
    filter_upwards [(hd.continuousAt.comp' hM.continuousAt).eventually_ne hu.ne_zero] with s hs
    rw [hmul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs), mul_one]
  · simpa only [hmul, h0, mul_one] using (hlev _ i.2 b.1).2
end YangMills.Construction.RunningCouplingSlope.FirstVariationProof
