import YangMills.Flow.Coupling.FibreDirectionsAtALeastPointProof
import YangMills.Flow.Towers.StepOfTheCovariantAveragesAtOneAtTheSideInfinityProof
namespace YangMills.Construction.RunningCouplingSlope.Quiet
open Matrices Tower
variable {L n k j : ℕ} {U : Edge L n k 0 → ComplexMatrix2}

theorem covDiff_next (hj : j < k) (l : Vertex L n k (j+1) → ComplexMatrix2) :
    covDiff (meanIterate U (j+1)) l = covDiff (normalizedMean (meanIterate U j)) l := by
  apply CurveDifferentialsProof.extendOddly_congr; intro b hb
  rw [show meanIterate U (j+1) b = normalizedMean (meanIterate U j) b by
    rw [meanIterate,TransportLocality.levelField_positive _ hj hb]
    exact one_mul _]

/-- A quiet transport step inserts no conjugation on the next edge space. -/
theorem quiet_step [NeZero L] (hx : OrientationDichotomyThroughTop L n k) (hc : IsCompactValued (quietPoint U))
    (hj : j < k) (ξ : LevelForms L n k) : meanCovariantStep (meanIterate U j)
    (tangentTransport (quietPoint U) ξ j) = tangentTransport (quietPoint U) ξ (j+1) - (ξ.2 ⟨j,hj⟩).val +
    covDiff (meanIterate U (j+1)) (contourLogDrift (meanIterate U j) (tangentTransport (quietPoint U) ξ j)) := by
  rw [meanCovariantStep,covDiff_next hj,add_left_inj,eq_sub_iff_add_eq]
  have hm := MinimizerDrift.tangentTransport_mem_edgeFormSpace hx hc ξ hj
  refine SharedProofs.eq_of_eq_on_positive (fun b => ?_) hm.2 fun b hb => ?_
  · simp only [Pi.add_apply,holLeftDifferential,extendOddly_rev (hx _ hj),(ξ.2 ⟨j,hj⟩).2.2,neg_add]
  · rw [Pi.add_apply,MinimizerDrift.tangentTransport_succ_pos _ _ hj hb,
      show (quietPoint U).noise ⟨j,hj⟩ ⟨b,hb⟩ = 1 from rfl,FullSpace.StepAtTrivial.conjugateBy_one]
    <;> rfl

/-- Inject a test form at level j, then read it one level later. This
inherits linearity and reality from the chain differential itself. -/
theorem quiet_linear (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hc : IsCompactValued (quietPoint U)) (hj : j < k) : ∃ T : edgeFormSpace L n k j →ₗ[ℝ] edgeFormSpace L n k (j+1),
      ∀ B, (T B).val = meanCovariantStep (meanIterate U j) B.val := by
  have : NeZero L := ⟨hL.pos.ne'⟩
  have hx : OrientationDichotomyThroughTop L n k := RealLinearMaps.orientationThroughTop hL hn
  have lift : ∃ s : edgeFormSpace L n k j →ₗ[ℝ] LevelForms L n k,
      ∀ B, tangentTransport (quietPoint U) (s B) j = B.val := by
    cases j with
    | zero => exact ⟨LinearMap.inl ℝ _ _,fun _ => rfl⟩
    | succ j =>
      let i : Fin k := ⟨j,by omega⟩
      exact ⟨LinearMap.inr ℝ _ _ ∘ₗ LinearMap.single ℝ
        (fun i : Fin k => edgeFormSpace L n k (i+1)) i, tangentTransport_singleNoise_at _ i⟩
  obtain ⟨s,hs⟩ := lift
  obtain ⟨A,hA⟩ := MinimizerDrift.exists_tangentTransport_linear hx hc (show j+1 ≤ k from hj)
  obtain ⟨D,hD⟩ := RealLinearMaps.drift_linear hL hn hj (hc.2 j hj.le)
  let C := RealLinearMaps.covDiffOnRealForms (meanIterate U (j+1)) (fun b _ => (hc.2 _ hj).1 b trivial) (hx _ hj)
  let N : LevelForms L n k →ₗ[ℝ] edgeFormSpace L n k (j+1) := LinearMap.proj (⟨j,hj⟩ : Fin k) ∘ₗ LinearMap.snd ℝ _ _
  refine ⟨(A-N) ∘ₗ s + C ∘ₗ D,fun B => ?_⟩
  change (A (s B)).val - ((s B).2 ⟨j,hj⟩).val + covDiff (meanIterate U (j+1)) (D B).val = _
  have he := quiet_step hx hc hj (s B); rw [hs] at he
  rw [hA,hD]; exact he.symm
end YangMills.Construction.RunningCouplingSlope.Quiet
