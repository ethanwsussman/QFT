import YangMills.Lattice.StandingParameters
import YangMills.Response.Coupling.LogarithmOfTheChain
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
namespace YangMills.Construction.SlopeCoefficient
open scoped Topology
open Conventions TorusFields
def StepGaugeTotalIndependentOfCutoff : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ, IsAdmissibleBlockingFactor L →
    ∀ [RunningCouplingSlope.HasColdData a L] (t : ℕ) (ρ ρ' : ℝ), 0 < ρ → ρ ≤ 1 → 0 < ρ' → ρ' ≤ 1 →
    ∀ᶠ n in Filter.atTop, ∀ᶠ V in 𝓝 (trivialField n), stepGaugeTotal a ρ L t n V = stepGaugeTotal a ρ' L t n V
end YangMills.Construction.SlopeCoefficient
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace YangMills.Construction.RunningCouplingSlope.StepGaugeTotals
open scoped Topology Quaternion
open Filter BlockAverages TorusFields TorusLumps RenormalizationStepParameters SlopeCoefficient
open RunningCouplingSlope
theorem eventually_isGaugeTotalAt_of_density {h : TorusLumps.LocalDensity} {H : GaugeTotal}
    (hd : IsLocalGaugeDensity h) (he : ∀ᶠ n in atTop, ∀ᶠ V in 𝓝 (trivialField n),
      centeredDensityTotal h n V = H n V) : ∀ᶠ n in atTop, IsGaugeTotalAt H n := by
  filter_upwards [hd.contDiffAt, hd.gauge_invariant, hd.translation_invariant, he,
    eventually_gt_atTop 0] with n hs hg ht hn hn0
  have : NeZero n := ⟨hn0.ne'⟩
  have e : ∀ᶠ V in 𝓝 (trivialField n), H n V = ∑ y, centered h n y V := by
    filter_upwards [hn] with V hV
    simpa only [centeredDensityTotal, dif_neg hn0.ne'] using hV.symm
  have hG (g : UnitQuaternion) : ∀ᶠ p : (TorusSite n → UnitQuaternion) × TorusField n in 𝓝
    ((fun _ => g), trivialField n), H n (TorusFields.gaugeTransform p.1 p.2) = H n p.2 := by
    have hc : Continuous fun p : (TorusSite n → UnitQuaternion) × TorusField n =>
        TorusFields.gaugeTransform p.1 p.2 := continuous_pi fun x => continuous_pi fun i => by
      unfold TorusFields.gaugeTransform; fun_prop
    have h0 : TorusFields.gaugeTransform (fun _ : TorusSite n => g) (trivialField n) = trivialField n := by
      funext x i; simp [TorusFields.gaugeTransform, trivialField]
    have hc' := hc.tendsto ((fun _ : TorusSite n => g), trivialField n); simp only [h0] at hc'
    filter_upwards [hc'.eventually e, (continuous_snd.tendsto _).eventually e,
      Filter.eventually_all.mpr (fun y => hg y g)] with p ep eq hgp
    rw [ep, eq]; exact Finset.sum_congr rfl fun y _ => congrArg (fun x => x - h n y (trivialField n)) (hgp y)
  refine ⟨@fun k c X => ?_, hG 1, fun g => ?_, @fun g hperm hsign => ?_⟩
  · have hc := (TorusFields.continuous_perturb c X (trivialField n)).tendsto 0
    rw [TorusFields.perturb_zero] at hc
    have hsum : ContDiffAt ℝ 2 (fun t : Fin k → ℝ =>
        ∑ y, centered h n y (perturb c X t (trivialField n))) 0 :=
      ContDiffAt.sum fun y _ => (hs y k c X).sub contDiffAt_const
    exact hsum.congr_of_eventuallyEq (hc.eventually e)
  · exact ((tendsto_const_nhds (x := (fun _ : TorusSite n => g))).prodMk_nhds tendsto_id).eventually (hG g)
  · let u : TorusSite n := fun i => -(g.offset i : ZMod n)
    have hc : Continuous (TorusFields.translate u) :=
      continuous_pi fun x => continuous_pi fun i => continuous_apply_apply _ _
    have hlim : Tendsto (TorusFields.translate u) (𝓝 (trivialField n)) (𝓝 (trivialField n)) :=
      hc.tendsto (trivialField n)
    have hmap (x : TorusSite n) : g.mapSite (x + u) = x := funext fun i => by
      simp [TorusIsometry.mapSite, hperm, hsign, u]
    filter_upwards [hlim.eventually e, e, Filter.eventually_all.mpr (fun y => ht y u)] with V eV eW hV V' hV'
    have htr : V' = TorusFields.translate u V := funext fun x => funext fun i => by
      simpa only [hsign, if_true, TorusFields.translate, hperm, ← Equiv.Perm.inv_def, inv_one, Equiv.Perm.coe_one, id_eq, hmap]
        using hV' (x + u) i
    rw [htr, eV, eW]; simp only [centered, Finset.sum_sub_distrib, hV]
    exact congrArg (fun x => x - ∑ y, h n y (trivialField n)) (Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl)
end YangMills.Construction.RunningCouplingSlope.StepGaugeTotals
