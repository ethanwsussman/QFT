import YangMills.Response.Bounds.SizeOfAnObservableOnABall
import YangMills.Response.Bounds.TentsOfASmallSideProof
import YangMills.Polymers.States.HatsSumToTheFreeKernelProof
import YangMills.Response.Model.LimitsFromTheTop
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
open MeasureTheory
namespace YangMills.Construction.AdmissibleConstants
open TestFunctions Matrices
open InfiniteLattice (GaugeField AmbientSpace smearedEnergy)
private theorem abs_finsum_smul_le_of_planes {ι : Type*} (plane : ι → Fin 4 × Fin 4)
    (hplane : ∀ i, (plane i).1 < (plane i).2) (w g : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2) (C N : ℝ)
    (hC0 : 0 ≤ C) (hC : ∀ i, |g i| ≤ C)
    (hfiber : ∀ q, {i | g i ≠ 0 ∧ plane i = q}.Finite ∧ (({i | g i ≠ 0 ∧ plane i = q} : Set ι).ncard : ℝ) ≤ N) :
    |∑ᶠ i, w i • g i| ≤ 12 * N * C := by
  classical
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q => q.1 < q.2
  have hpairs : pairs.card = 6 := by decide
  let T : Finset ι := pairs.biUnion fun q => (hfiber q).1.toFinset
  have hsupp : Function.support (fun i => w i • g i) ⊆ (T : Set ι) := fun ⦃i⦄ hi => by
    have hg : g i ≠ 0 := fun h => by apply hi; simp [h]
    simp only [T, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨plane i, by simp [pairs, hplane i], ⟨hg, rfl⟩⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcardT : (T.card : ℝ) ≤ 6 * N := by
    have k1 : T.card ≤ ∑ q ∈ pairs, ((hfiber q).1.toFinset).card := Finset.card_biUnion_le
    refine (Nat.cast_le.mpr k1).trans ?_; rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ N ?_).trans_eq ?_
    · intro q _; rw [← Set.ncard_eq_toFinset_card _ (hfiber q).1]; exact (hfiber q).2
    simp [hpairs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * C) ?_).trans ?_)
  · intro i _; rw [smul_eq_mul, abs_mul, abs_of_nonneg (hw i).1]
    exact mul_le_mul (hw i).2 (hC i) (abs_nonneg _) (by norm_num)
  rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcardT (by positivity)).trans_eq (by ring)
private alias abs_apply_le_euclidNormVec := _root_.YangMills.Construction.Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec
private theorem abs_smearedEnergy_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {f : AmbientSpace → ℝ}
    (hf : IsBoundedFun f) {x : AmbientSpace} (hx : tsupport f ⊆ closedBallR4 x R) (U : GaugeField a) :
    |smearedEnergy f U| ≤ 12 * (2 * R / a + 1) ^ 4 * uniformNorm f := by
  refine abs_finsum_smul_le_of_planes (fun p : InfiniteLattice.ElementaryPlaquette a => (p.lowAxis, p.highAxis))
    (fun p => p.lowAxis_lt_highAxis) (fun p => InfiniteLattice.faceEnergy U p)
    (fun p => f p.center) (fun p => ComplexMatrix2.traceEnergy_mem_Icc (InfiniteLattice.faceHolonomy U p).2) _ _
    (TestFunctions.Seminorm.uniformNorm_nonneg f) (fun p => by simpa only [Real.norm_eq_abs] using TestFunctions.Seminorm.norm_le_uniformNorm hf p.center) ?_
  rintro ⟨μ, ν⟩
  choose coord hcoord using (fun p : InfiniteLattice.ElementaryPlaquette a =>
    show ∃ n : Fin 4 → ℤ, ∀ κ, (p.corner : AmbientSpace) κ = (n κ : ℝ) * a from p.corner.2)
  refine finite_ncard_le_of_lattice_box coord ?_ ha hR.le (x - Pi.single μ (a / 2) - Pi.single ν (a / 2)) ?_
  · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ h; obtain ⟨hp1, hp2⟩ := Prod.mk.inj (hp.trans hq.symm)
    refine InfiniteLattice.ElementaryPlaquette.ext (Subtype.ext (funext fun κ => ?_)) hp1 hp2
    rw [hcoord p, hcoord q, h]
  · rintro p ⟨hne, hp⟩ κ; obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    refine le_trans (le_of_eq ?_) ((abs_apply_le_euclidNormVec (p.center - x) κ).trans (hx (subset_tsupport _ hne)))
    simp only [InfiniteLattice.ElementaryPlaquette.center, Pi.sub_apply, Pi.add_apply, hcoord p, hp1, hp2]
    congr 1; ring
theorem smearedObservableBound_holds : SmearedObservableBound := by
  rintro a R ha hR f hf ⟨x, hx⟩ U; exact abs_smearedEnergy_le ha hR hf hx U
end YangMills.Construction.AdmissibleConstants
