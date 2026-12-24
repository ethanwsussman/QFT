import Solution.ContinuumLimit
import YangMills.Calibration.FixedReferenceLevelBound

set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace YangMills
open Construction ContinuumLimit Solution
open Construction.LimitTheorem
open Construction.TheStatementsProvedTogether Construction.PeriodicLattice

open BranchHot in
/-- The least positive bare coupling admits a continuum limit along a subsequence. -/
theorem su2_fixed_observable_continuum_limit :
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ (M : ℕ+) (δ : ℝ),
      8 ≤ torusSide L M ∧ 0 < δ ∧
        (∀ᶠ k : ℕ in atTop, ∀ g₀ ∈ Ioo (0:ℝ) δ,
          IsLeast {t : ℝ | 0<t ∧ referenceResponse L M k (t^2)⁻¹ = fixedPhysicalLevel g₀}
            (renormalizedBareCoupling L M k g₀)) ∧
        ∀ g₀ ∈ Ioo (0:ℝ) δ,
          ∃ (K m : ℕ → ℕ+) (ν : ∀ j, Measure (InfiniteLattice.GaugeField (meshSize L (K j : ℤ)))),
            let g := fun j => renormalizedBareCoupling L M (K j) g₀
            let β := fun j => (g j ^ 2)⁻¹
            StrictMono K ∧
            (∀ j, IsLeast {t : ℝ | 0<t ∧ referenceResponse L M (K j) (t^2)⁻¹ = fixedPhysicalLevel g₀} (g j)) ∧
            Tendsto (fun j => (g j)^2 * (K j : ℝ) * Real.log L) atTop (𝓝 (3*Real.pi^2/11)) ∧
            (∀ j, InfiniteLattice.IsInfiniteVolumeLimit L (K j) (β j) (ν j)) ∧
            Tendsto (fun j => torusSide L (m j)) atTop atTop ∧
            SeparatedLimitData L K m β ν := by
  obtain ⟨L₀, head⟩ := calibrated_roots_above_floor
    (uniform_cap Solution.stopped_covariance_vanishes)
  refine ⟨L₀, fun L ho hL₀ => ?_⟩
  obtain ⟨T,y,cr,γ,hL,hRun,hq,hγ,conditions,M,δ,hM,hδ,hroots⟩ := head L ho hL₀
  subst L
  let p := T.stepParameters y
  let L := p.side
  have hadm : Conventions.IsAdmissibleBlockingFactor L :=
    ⟨hRun.adm.L_odd, (by have := hRun.adm.L_ge; change 13 ≤ T.side; omega)⟩
  refine ⟨M,δ,hM,hδ,hroots.mono (fun _ hj g₀ hg₀ => (hj g₀ hg₀).1),fun g₀ hg₀ => ?_⟩
  -- The prescribed positive value caps the endpoint for all sufficiently fine cutoffs.
  obtain ⟨n, hcap⟩ := hq cr hRun M _ (fixedPhysicalLevel_pos hg₀.1)
  obtain ⟨a, ha, hbig⟩ := TopAux.TopWithFlowBound.intervalAboveFloor (n : ℝ)
  let G := min a γ
  have hG : G ∈ Ioc (0:ℝ) γ := ⟨lt_min ha.1 hγ, min_le_right ..⟩
  have hW : (n : ℝ) ≤ WeightedResponses.terminalCap (2*T.B) G :=
    (hbig G ⟨hG.1, min_le_left ..⟩).trans (le_add_of_nonneg_right (by linarith [hRun.adm.B_ge]))
  -- Discard only a finite initial segment before taking infinite volume.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hroots.and (eventually_ge_atTop n))
  let K (j : ℕ) : ℕ+ := ⟨N+j+1, Nat.succ_pos _⟩
  have hKs : StrictMono K := fun i j hij => show N+i+1 < N+j+1 by omega
  let g (j : ℕ) := renormalizedBareCoupling L M (K j) g₀
  let b (j : ℕ) := (g j ^ 2)⁻¹
  have hdata j := hN (K j) (show N ≤ N+j+1 by omega)
  have hroot j := ((hdata j).1 g₀ hg₀).1
  have hβ j : 0 < b j := inv_pos.mpr (sq_pos_of_pos (hroot j).1.1)
  have hp (j : ℕ) : TotalDensitySystem.BoundedPair p (2*T.B) G (K j) (b j) := by
    have hf := ((hdata j).1 g₀ hg₀).2
    exact ⟨hf, (hcap (K j) (hdata j).2 _ hf (hroot j).1.2).trans hW⟩
  obtain ⟨hslope,φ,m,ν,hφ,hν,hm,htail⟩ :=
    su2_continuum_limit_of_bounded_runs hadm (conditions G hG) K b
      (show StrictMono (fun j => (K j : ℕ)) from fun _ _ hij => hKs hij).tendsto_atTop hβ hp
  refine ⟨K ∘ φ,m,ν,hKs.comp hφ,fun j => hroot (φ j),?_,hν,hm,htail⟩
  have h := (hslope.comp hφ.tendsto_atTop).inv₀ (by positivity)
  rw [show (11 / (3 * Real.pi^2) : ℝ)⁻¹ = 3*Real.pi^2/11 by rw [inv_div]] at h
  apply h.congr'
  filter_upwards with j
  change (((g (φ j) ^ 2)⁻¹ / ((K (φ j):ℝ) * Real.log L))⁻¹) = (g (φ j) ^ 2) * (K (φ j):ℝ) * Real.log L
  rw [inv_div,div_eq_mul_inv,inv_inv]
  ring

end YangMills
end
