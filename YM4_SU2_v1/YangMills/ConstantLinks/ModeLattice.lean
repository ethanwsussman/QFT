import YangMills.StepBounds.GaugeCovariance
import YangMills.Flow.Towers.IteratesOfTheLinearMapsAsMeansOverBlocksProof
import YangMills.ConstantLinks.ModeSymbol


namespace FlatMode
section
open Finset YangMills.Construction YangMills.Construction.PeriodicLattice
variable {m L n k : ℕ} {j : ℤ}
theorem digit_bij (ho : Odd L) : Set.BijOn (digit (m := L^k)) Set.univ (blockOffsets L k) := by
  obtain ⟨t,ht⟩ := ho.pow (n := k); refine ⟨?_,?_,?_⟩
  · intro a _ μ; have ha := (a μ).isLt
    unfold digit; rw [← Int.natCast_pow,abs_eq_max_neg]; omega
  · intro a _ b _ he; funext μ; apply Fin.ext
    have := congrFun he μ; unfold digit at this; omega
  · intro z hz
    have hh (μ : Fin 4) : 0 ≤ z μ + ↑(L^k / 2 : ℕ) ∧ z μ + ↑(L^k / 2 : ℕ) < (↑(L^k) : ℤ) := by
      have h := hz μ; rw [← Int.natCast_pow,abs_eq_max_neg] at h; omega
    refine ⟨fun μ => ⟨(z μ + ↑(L^k / 2 : ℕ)).toNat, by have := hh μ; omega⟩,Set.mem_univ _,?_⟩
    funext μ; change ((z μ + ↑(L^k / 2 : ℕ)).toNat : ℤ) - ↑(L^k / 2 : ℕ) = _
    have := hh μ; omega

theorem block_bij (ho : Odd L) (hC : RefinedBlockCoordinates L n j k) (y : Site L n j) :
    Set.BijOn (refinedOffsetSite k y ∘ digit (m := L^k)) Set.univ (sitesIn (refinedBlock k y)) := by
  have he : (sitesIn (refinedBlock k y) : Set (Site L n (j+k))) = refinedOffsetSite k y '' blockOffsets L k := by
    ext x; change (x : FourTorus L n) ∈ refinedBlock k y ↔ _; rw [(hC y).1]
    exact ⟨fun ⟨p,hp,hx⟩ => ⟨p,hp,Subtype.ext hx⟩, fun ⟨p,hp,hx⟩ => ⟨p,hp,congrArg Subtype.val hx⟩⟩
  simpa only [he] using! (hC y).2.1.bijOn_image.comp (digit_bij ho)

/-! Periodic plane waves in v186's torus coordinates. -/
def IsWave (q : Fin 4 → Fin m → ℝ) (i : Alias m) (φ : Site L n j → ℂ) : Prop :=
  ∀ (x : Site L n j) (z : Fin 4 → ℤ), φ (offsetSite x z) = phaseProd q i z * φ x

theorem wave_exists (hc : SublatticeCoordinates L n j) (q : Fin 4 → Fin m → ℝ) (i : Alias m)
    (hp : ∀ μ, ph (q μ (i μ)) ^ (2 * halfPeriod L n j) = 1) : ∃ φ : Site L n j → ℂ, φ 0 = 1 ∧ IsWave q i φ := by
  choose u hu using hc.1 0
  let φ (x : Site L n j) := phaseProd q i (u x)
  have he (x : Site L n j) (v : Fin 4 → ℤ) (hv : x = offsetSite 0 v) : φ x = phaseProd q i v := by
    refine prod_congr rfl fun μ _ => ?_
    obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp ((hc.2 0 (u x) v).mp ((hu x).symm.trans hv) μ)
    rw [sub_eq_iff_eq_add.mp hs, zpow_add₀ (show ph (q μ (i μ)) ≠ 0 from Complex.exp_ne_zero _),
      zpow_mul,zpow_natCast,hp,one_zpow,one_mul]
  refine ⟨φ,?_,?_⟩
  · rw [he 0 0 (BlockPaths.offsetSite_zero _).symm]; simp [phaseProd]
  · intro x z
    have hz : offsetSite x z = offsetSite (0 : Site L n j) (z + u x) := by
      rw [add_comm z,← BlockPaths.offsetSite_offsetSite,← hu x]
    rw [he _ _ hz]; unfold φ phaseProd
    rw [← Finset.prod_mul_distrib]; exact prod_congr rfl fun μ _ => zpow_add₀ (Complex.exp_ne_zero _) _ _

theorem IsWave.step {q : Fin 4 → Fin m → ℝ} {i : Alias m} {φ : Site L n j → ℂ}
    (h : IsWave q i φ) (x : Site L n j) (μ : Fin 4) : φ (x + unitStep L n j μ) = ph (q μ (i μ)) * φ x := by
  have ht := h x (Pi.single μ 1)
  rw [BlockPaths.offsetSite_single,one_smul,phaseProd,Fintype.prod_eq_single μ] at ht
  · simpa using ht
  · intro ν hn; simp [Pi.single_apply,hn]
end

open Filter Topology YangMills.Construction YangMills.Construction.PeriodicLattice
open YangMills.Construction.Matrices YangMills.Construction.Tower
open YangMills.Construction.TheStatementsProvedTogether
open YangMills.Construction.RunningCouplingSlope
variable {L n k : ℕ}
theorem plain_average {j : ℕ} (f : Vertex L n k j → ComplexMatrix2) :
    adjointCubeAverage (trivialField L n k j) f = vertexSmoothing L n k j f := funext fun y => by
  unfold adjointCubeAverage vertexSmoothing; congr 1
  refine finsum_mem_congr rfl fun x _ => ?_
  simp [trivialField,TrivialFieldProof.contour_one,ComplexMatrix2.conjugateBy]

theorem flatAverage (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (f : Vertex L n k 0 → ComplexMatrix2)
    (j : ℕ) (hj : j ≤ k) : composedCubeAverage (unitPoint L n k) j f = vertexSmoothingIter L n k j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [composedCubeAverage,normalized_mean_deriv_at_one.level (k:=k) hL hn j (by omega),ih (by omega)]
    exact plain_average _
end FlatMode
