import YangMills.Continuum.Tests.TranslationsAsMotionsAndSmoothSeparatedTuples
import YangMills.Response.RulesOfTheOrthogonalActionProof
import YangMills.Moments.Model.WhatALimitAlongStatesHasProof
import YangMills.Moments.Model.NonGaussianComponents
import YangMills.Response.AxialGrowthFromDyadicPairsProof
import YangMills.Continuum.Tests.TheRecursionOfTheConnectedFunctionsIsTriangularProof
import YangMills.Continuum.Limits.RotationInvarianceOfACentredLimit
import YangMills.Moments.Model.OneCellAtNumbersProof
namespace YangMills.Construction
open MeasureTheory Filter InfiniteLattice Set
namespace SystemsWithFiveBounds
open TestSpaces (SepTupleOfCard)
open TupleLists (ofList toList)
open WindowLimits
open GibbsLimitInheritance (cumulantFamilyOf)
open LimitTheorem
open SeparatedTuples hiding conjugation
structure WindowLimitInputs : Prop extends WindowEstimates where
  inherit : GibbsLimitInheritance.InheritanceTheorem
  identifications : LimitTheorem.CutoffRepresentatives.IdentificationsHold
  laws : TestSpaces.ConnectedTupleLaws
  centredRotation : LimitSequences.CenteredLimitRotation.Claim
  calculus : InfiniteLattice.CutoffRepresentative.CentredProductCalculus
  inversion : TestSpaces.CumulantMultilinearInversion
  os : ComponentConditions.OSFromConditionsStatement
section WindowLimit
variable {F : StatedSideFamily} {N : BoundConstants} (P : WindowLimitInputs)
  (B : BoundsHoldAt F N) (Q : WindowStates F) {σ : TupleFunctional}
private noncomputable def WindowStates.selfCentred : WindowStates F := { Q with ν := Q.ρ, ν_mem := Q.ρ_mem }
include P
private theorem connFamily_orthogonalInvariant (B : BoundsHoldAt F N) (hσ : Q.HasLimit σ) (hU : PairFunctions.HasVanishingAxialCumulant σ)
    {S : EuclideanFunctionals.ConnFamily} (hS : ∀ (n : ℕ) (hn : 2 ≤ n) (X : SepTupleOfCard n),
      S.fn n hn (TestSpaces.sepTupleListEquiv n X) = connectedFn σ X) :
    EuclideanFunctionals.TwoPointRotationCriterion.OrthogonalInvariantConnected S := by
  have hL := F.admissible
  have hA := P.inherit F.L F.admissible Q.K Q.ρ Q.ν σ (fun j => (Q.ρ_mem j).1.1) hσ
  have hσc : Q.selfCentred.HasLimit (centredOf (cumulantFamilyOf σ)) :=
    P.identifications F.L hL Q.K Q.ρ (fun j => (Q.ρ_mem j).1.1) _ hA
  have A₀ := P.approximation Q.selfCentred
  have hcond := P.limit_conditions B Q.selfCentred hσc
  have hl := WindowLimits.convergesTo_latticeApprox A₀ hσc
  have hτ : (centredOf (cumulantFamilyOf σ)).toFun = EuclideanFunctionals.centeredFn S := funext fun X => by
    have e₁ := P.laws.centred S (ofList X)
    have e₂ : TestSpaces.connFamilyOnTuples S = cumulantFamilyOf σ := funext fun m => funext fun hm => funext fun Y => hS m hm Y
    rw [e₂] at e₁
    exact e₁.symm.trans (congrArg (EuclideanFunctionals.centeredFn S) (Subtype.ext (List.ofFn_get X.1)))
  let c : EuclideanFunctionals.SharpScale := ⟨F.M, F.one_le_M⟩
  have hloc : EuclideanFunctionals.HasClusterBounds S c (fun n d R => (n.factorial : ℝ) * N.momentBound n d R) := fun n hn Rr d hR hd f hf hball hsep => by
    obtain ⟨Y, hY⟩ := (TestSpaces.sepTupleListEquiv n).surjective ⟨List.ofFn f, hf⟩
    have eY : Y.1 = f := List.ofFn_injective (congrArg Subtype.val hY)
    subst f; rw [← hY, hS n hn Y]
    have ht := (hA n hn Y).norm; rw [Complex.norm_real, Real.norm_eq_abs] at ht
    exact le_of_tendsto' ht fun j =>
      (B.ball_le (Q.K j) (Q.β j) (Q.isBoundedFlow j) (Q.ρ j) (Q.ρ_mem j)
        n (by omega) Rr d hR hd Y.1 (fun i => isLipschitzFor_of_c1 (Y.2.1 i)) hball ⟨hd, hsep⟩).1 hn
  refine P.centredRotation (unitAxisMirrorData hL) _ S _ hτ hcond.continuous A₀.isReflPos hl c _ hloc
    (hU.toPair (hS 2 le_rfl)) ?_
  exact fun e hcone => Q.selfCentred.insertionBound P.calculus P.periodicGibbs B hσc hcond.symmetries.translate
    (congrFun hτ) e hcone
private theorem isO4InvariantFunctional_of_limit (B : BoundsHoldAt F N) (hσ : Q.HasLimit σ)
    (hU : PairFunctions.HasVanishingAxialCumulant σ) : IsO4InvariantFunctional σ := by
  have h := P.limit_conditions B Q hσ
  let S : EuclideanFunctionals.ConnFamily :=
    ⟨fun n _ => TestSpaces.onAmbientLists (fun X => connectedFn σ X), fun n _ => by
      simp only [TestSpaces.TupleIdentities.evalOrZero_onAmbientLists]
      exact P.inversion.1 _ h.isSepFunctional n⟩
  have hS (n : ℕ) (hn : 2 ≤ n) (X : SepTupleOfCard n) :
      S.fn n hn (TestSpaces.sepTupleListEquiv n X) = connectedFn σ X :=
    congrArg (fun Y : SepTupleOfCard n => connectedFn σ Y) ((TestSpaces.sepTupleListEquiv n).symm_apply_apply X)
  have hV := connFamily_orthogonalInvariant P Q B hσ hU hS
  obtain ⟨c, hc⟩ := h.onePoint_eq
  intro Qm
  rw [show orthogonalMap Qm = OrthogonalAction.matMap Qm by
    funext x
    simp [orthogonalMap, ofOrthogonal, Motions.RigidMotion.toFun, OrthogonalAction.matMap]]
  -- Rotate each block in the partition inversion formula. The one-point block
  -- is an integral and the remaining blocks are covered by the rotation criterion.
  have block {n : ℕ} (hn : 1 ≤ n) (Y X : SepTupleOfCard n)
      (hYX : Y.1 = Orthogonal.orthogonalAct Qm ∘ X.1) : connectedFn σ Y = connectedFn σ X := by
    rcases hn.eq_or_lt with rfl | hn
    · rw [connectedFn, connectedFn, TestSpaces.cumulant_single, TestSpaces.cumulant_single,
        hc, hc, hYX, Function.comp_apply, OrthogonalAction.Laws.integral_orthogonalAct]
    · have hact : (EuclideanFunctionals.EuclidMotion.ofOrthogonalMatrix Qm).actList (List.ofFn X.1) =
          List.ofFn Y.1 := by
        rw [EuclideanFunctionals.EuclidMotion.actList, List.map_ofFn, hYX]
        exact congrArg List.ofFn (funext fun i =>
          LimitSequences.CenteredLimitRotation.actFn_ofOrthogonalMatrix Qm (X.1 i))
      have h := hV n hn Qm _ (TestSpaces.ofFn_mem_ambientSeparatedN X)
      rw [hact, ReflectionPositivity.AxisMirror.Ambient.evalOrZero, dite_eq_left
        (TestSpaces.ofFn_mem_ambientSeparatedN Y), ReflectionPositivity.AxisMirror.Ambient.evalOrZero,
        dite_eq_left (TestSpaces.ofFn_mem_ambientSeparatedN X)] at h
      exact (hS n hn Y).symm.trans (h.trans (hS n hn X))
  have step {m n : ℕ} (Y : SepTupleOfCard m) (X : SepTupleOfCard n) (he : toList ⟨m,Y⟩ =
    push (OrthogonalAction.matMap Qm) (toList ⟨n,X⟩)) : evalOnMap σ ⟨m,Y⟩ = evalOnMap σ ⟨n,X⟩ := by
    have hl : List.ofFn Y.1 = (List.ofFn X.1).map (Orthogonal.orthogonalAct Qm) :=
      (congrArg Subtype.val he).trans (OrthogonalAction.Laws.push_matMap_coe Qm _)
    have hmn : m = n := by simpa using congrArg List.length hl
    subst m; rw [List.map_ofFn] at hl; have hYX := List.ofFn_injective hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact congrArg (evalOnMap σ) (TestSpaces.sepTuple_ext Y X rfl fun i => i.elim0)
    rw [P.inversion.2 (evalOnMap σ) n hn Y, P.inversion.2 (evalOnMap σ) n hn X]
    refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun J hJ =>
      block (Finset.card_pos.2 (π.nonempty_of_mem_parts hJ)) _ _ ?_
    simp only [TestSpaces.sepRestrict, hYX]; rfl
  intro T
  have h := step (ofList (push (OrthogonalAction.matMap Qm) T)).2 (ofList T).2 (by
    change toList (ofList _) = push _ (toList (ofList _))
    rw [TupleLists.toList_ofList, TupleLists.toList_ofList])
  change σ (toList (ofList (push (OrthogonalAction.matMap Qm) T))) = σ (toList (ofList T)) at h
  simpa only [TupleLists.toList_ofList] using h
end WindowLimit

/-- Extract the phases once. Axial decay on almost every phase gives
rotation invariance on the whole support of the decomposition. -/
theorem WindowLimitInputs.decompose (P : WindowLimitInputs) {F : StatedSideFamily}
    {N : BoundConstants} (B : BoundsHoldAt F N) (Q : PairSequence F.L F.IsBoundedFlow)
    (S : CumulantFamily) (hQ : Q.Defines S) (hU : TotalDensitySystem.ShortDistanceMixture S) :
    ErgodicDecompositionConclusion (windowLimitConstants F.M N) S := by
  let W := Q.toLimitWindow
  have hm (j) := (W.ρ_mem j).1.1
  have hσ : W.HasLimit (centredOf S) := P.identifications F.L F.admissible Q.cutoff Q.state hm S hQ
  have h := P.limit_conditions B W hσ; have hs := h.symmetries
  obtain ⟨A, hA, hex⟩ := exists_decomposition (Q := W) B P.approximation P.basic P.symmetries rfl hσ
  have hp (ξ) : TupleSymmetries (A.comp ξ) := by
    obtain ⟨W', hl, -⟩ := hex ξ; exact (P.limit_conditions B W' hl).symmetries
  obtain ⟨f, _, hg⟩ := EuclideanFunctionals.exists_dyadic_axial_test
  obtain ⟨hax, haxes⟩ := AxialTransfer.axial_decay hU hs hA hp f hg
  refine ⟨⟨hs, h.isSepFunctional, ⟨P.growth_bound B W hσ, ?_⟩,
    isO4InvariantFunctional_of_limit P W B hσ hax⟩, A, hA, hp, fun ξ => ?_⟩
  · have hlim := P.inherit F.L F.admissible Q.cutoff Q.state Q.state (centredOf S) hm hσ
    exact fun n hn X => Complex.ofReal_injective (tendsto_nhds_unique (hlim n hn X) (hQ n hn X))
  · have hrot : ∀ᵐ η ∂A.law, IsO4InvariantFunctional (A.comp η) := by
      filter_upwards [haxes] with η hη
      obtain ⟨W', hl, -⟩ := hex η; exact isO4InvariantFunctional_of_limit P W' B hl hη
    obtain ⟨W', hl, hpure⟩ := hex ξ
    have hc := pureLimitProperties W' P.periodicGibbs (P.approximation W')
      (P.limit_conditions B W' hl).continuous P.plateaux hl hpure
    exact P.os (windowLimitConstants F.M N) _ (hp ξ).positive (P.limit_conditions B W' hl).isSepFunctional
      (hp ξ).translate (AxialTransfer.rotations hA hrot ξ) (hp ξ).perm (P.growth_bound B W' hl) hc
end SystemsWithFiveBounds
end YangMills.Construction
