import YangMills.Flow.FreeEnergy.SitesAlongAClassProof
import YangMills.Flow.FreeEnergy.FreeEnergyBeforeTheFloor
import YangMills.Polymers.Defects.CarriedSitesAndPaths
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps RenormalizationStepParameters WeightedResponses BlockAverages
def simultaneousHotPlaquettesRareStatement : Prop := HoldsAtAdmissibleParameters fun Tb y => ∃ c t₀ yP : ℝ, 0 < t₀ ∧
    ∀ (T : StageTower (Tb.stepParameters y)) (β : ℝ) (j n : ℕ) [NeZero n], IsTowerAtParameters Tb y T β j →
      T.MarksMeasurable → yP ≤ (couplingFlow (Tb.stepParameters y) β j).1 → IsBlockTorusSide (Tb.stepParameters y) n →
      ∀ (A : Finset (TorusSite n)), HullTrees.Separated (2 ^ 16) A → ∀ i j' : Fin 4, i < j' → ∀ t : ℝ, 0 < t → t ≤ t₀ →
          (markedSampleLaw T β j n).real
              {u | ∀ z ∈ A, t < curvature (topField (Tb.stepParameters y) j n u) z i j' ^ 2} ≤
            Real.exp (c * (Real.log (couplingFlow (Tb.stepParameters y) β j).1 + 1) * (n : ℝ) ^ 4 -
              Tb.coercivity * (couplingFlow (Tb.stepParameters y) β j).1 * t * (A.card : ℝ))
open TorusFields TorusLumps RenormalizationStepParameters BlockAverages LumpContours FrameTransfer
  WeightedResponses StageDensity FreeEnergies
-- Cut Action
private noncomputable abbrev levelFrame (L t m : ℕ) : BlockFrame := ⟨L, t, fun _ => m⟩
open scoped Classical
private theorem coercive_sum_le_actionAtLevel {Tb : ParameterAssignment} (hD : Tb.Admissible)
    (hAC : ActionAtLevelIsCutAction) (t m : ℕ) [NeZero m] [NeZero (m * Tb.side)]
    (hm : 64 ≤ m) (S : Finset (TorusSite (m * Tb.side))) (W : TorusField (m * Tb.side))
    (A : Finset (TorusPlaquette (m * Tb.side))) (hA : A ⊆ plaquettesIn S) : Tb.coercivity * ∑ p ∈ A,
    min (curvature W p.1 p.2.1 p.2.2 ^ 2) ((Tb.side : ℝ) ^ (-4 : ℤ)) ≤ actionAtLevel Tb.coupling Tb.side t S W := by
  have hper (k) : (levelFrame Tb.side t m).period t k = m * Tb.side := by simp [BlockFrame.period, levelFrame]
  have hact : cutEffectiveAction Tb.coupling t (sitesOfTorus (levelFrame Tb.side t m) t S)
      (readAtLevel (levelFrame Tb.side t m) t W) = actionAtLevel Tb.coupling Tb.side t S W :=
    (hAC Tb.coupling (by linarith [hD.a_ge]) Tb.side hD.L_odd m (levelFrame Tb.side t m) rfl (fun _ => rfl)).2 S W
  have hco := (hD.coercive (levelFrame Tb.side t m) rfl (Or.inr fun _ => hm) t (Nat.le_succ t)).2
    (sitesOfTorus (levelFrame Tb.side t m) t S) (readAtLevel (levelFrame Tb.side t m) t W)
  refine hact ▸ le_trans (mul_le_mul_of_nonneg_left ?_ hD.cK_pos.le) hco
  rw [sum_cutPlaquettes_truncated hper S W]
  exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => le_min (sq_nonneg _) (by positivity)

/-- Use the lump bound for the numerator and the flow free energy for the partition function. -/
theorem simultaneousHotPlaquettesRare (hDen : stageStateDensityStatement)
    (hM : flowFunctionalIntegral) (hMass : HullTrees.freeEnergyLowerBoundStatement)
    (hPay : HullsInEveryVolume.functionalBoundByLumpPrice)
    (hAC : ActionAtLevelIsCutAction) : simultaneousHotPlaquettesRareStatement := fun a ha => by
  obtain ⟨L₁, r₁, hr₁, H₁⟩ := hDen a ha; refine ⟨L₁, r₁, hr₁, fun L hodd hLe Tb hTa hTL hD hrt => ?_⟩
  obtain ⟨y₁, Y₁⟩ := H₁ L hodd hLe Tb hTa hTL hD hrt; obtain ⟨Cm, y₂, HM⟩ := hMass Tb hD
  refine ⟨max y₁ (max y₂ Tb.floorMin), fun y hy hR hW => ?_⟩
  obtain ⟨hy₁, hy₂, hyF⟩ := by simpa only [max_le_iff] using hy
  have hfit := hD.fits y hyF; have hσ : 0 < Tb.threshold := hD.σ_pos
  have hκ : 0 < Tb.κ := hD.κ_pos; have hcK := hD.cK_pos
  have hLpos : (0 : ℝ) < (Tb.side : ℝ) ^ (-4 : ℤ) := by
    positivity [(show (0 : ℝ) < Tb.side by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Tb.side))]
  let c := max 6 (Real.log 2 + 2 * Tb.E + Cm)
  set t₀ : ℝ := min ((Tb.side : ℝ) ^ (-4 : ℤ)) (Tb.κ * Tb.threshold ^ 2 / Tb.coercivity) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  refine ⟨c, t₀, max 1 (((4 * Tb.n₀ + 2 ^ 16 : ℕ) : ℝ) ^ 100), ht₀pos, ?_⟩
  intro T β j n _ hS hCo hy hs A hsep i b hib t ht htt
  obtain ⟨m, hm⟩ := hs.1; have hn : n = m * Tb.side := hm.trans (Nat.mul_comm _ _); subst hn
  have hm64 : 64 ≤ m := by
    have hside : Tb.side * Tb.n₀ ≤ m * Tb.side := hs.2; rw [mul_comm m] at hside
    exact (by decide : 64 ≤ 4096).trans
      (hD.n₀_ge.trans (Nat.le_of_mul_le_mul_left hside (Nat.pos_of_ne_zero (NeZero.ne _))))
  have : NeZero m := ⟨(lt_of_lt_of_le (by decide : 0 < 64) hm64).ne'⟩
  have hxr : (T.stage j).coupling = (couplingFlow (Tb.stepParameters y) β j).1 := hS.coupling_eq j (Nat.le_succ j)
  rw [← hxr] at hy ⊢
  set x := (T.stage j).coupling with hxdef; have hx1 : 1 ≤ x := (le_max_left _ _).trans hy
  have hrange : 4 * (Tb.stepParameters y).n₀ + 2 ^ 16 ≤ clusterRange x :=
    le_clusterRange_of_nat_pow_le ((le_max_right _ _).trans hy)
  let N := m * Tb.side
  have facts := HullsInEveryVolume.stageFacts_of (C := Cm) hfit hM hS hs hx1 hrange
    (fun hf => HM y hy₂ ⟨hR, hW⟩ β j hf N hs) (HullTrees.topFieldDensity_of_state (Y₁ y hy₁ hR hW) hS hCo hs)
  set H : Set (TorusField (m * Tb.side)) := {W | ∀ z ∈ A, t < curvature W z i b ^ 2}
    with hHdef
  have hHm : MeasurableSet H := by
    simp only [hHdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((continuous_curvature _ _ _).measurable.pow_const 2)
  refine (facts.event_le hPay hHm (cost := Tb.coercivity * t * (A.card : ℝ)) ?_).trans ?_
  · intro W hW; have hτ : t ≤ (Tb.side : ℝ) ^ (-4 : ℤ) := htt.trans (min_le_left _ _)
    let hot := torusHotLumps (Tb.stepParameters y) W
    let U := Finset.univ \ thickening lumpRange (torusHotSites (Tb.stepParameters y) W)
    let p : TorusSite (m * Tb.side) → TorusPlaquette (m * Tb.side) := fun z => (z, i, b)
    let C := A.filter fun z => p z ∈ plaquettesIn U
    have hcut := coercive_sum_le_actionAtLevel hD hAC (T.stage j).depth m hm64 U W (C.image p)
      (by
        intro q hq; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp hz).2)
    have hcost : Tb.coercivity * (C.card * t) ≤ actionAtLevel Tb.coupling Tb.side (T.stage j).depth U W := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hcK.le) hcut
      rw [Finset.sum_image (show Set.InjOn p ↑C from fun _ _ _ _ h => congrArg Prod.fst h)]
      simpa using Finset.card_nsmul_le_sum C (fun q => min (curvature W (p q).1 (p q).2.1 (p q).2.2 ^ 2)
        ((Tb.side : ℝ) ^ (-4 : ℤ))) t (fun z hz => le_min (hW z (Finset.mem_filter.mp hz).1).le hτ)
    have hnear (z) (hz : z ∈ A \ C) : ∃ l ∈ hot, ∃ x ∈ l, supDist z x ≤ 4100 := by
      obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hz
      have hn : ¬ ∀ x ∈ plaquetteVertices z i b, x ∈ U :=
        fun h => hc (Finset.mem_filter.mpr ⟨ha, mem_plaquettesIn_iff_forall_vertex.mpr ⟨hib, h⟩⟩)
      push Not at hn; obtain ⟨v, hv, hv'⟩ := hn
      have hvh : v ∈ thickening lumpRange (torusHotSites (Tb.stepParameters y) W) :=
        Classical.byContradiction fun he => hv' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩)
      obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp hvh; obtain ⟨l, hl, hxl⟩ := mem_torusHotSites_iff.mp hx
      exact ⟨l, hl, x, hxl, (supDist_triangle z v x).trans (Nat.add_le_add
        (supDist_le_four_of_mem_plaquetteVertices (p z) (by simp [p, plaquetteVertices]) hv) hd)⟩
    have hcard : (A \ C).card ≤ hot.card := by
      choose! l hl x hxl hx using hnear
      refine Finset.card_le_card_of_injOn l hl fun z hz z' hz' he => ?_
      by_contra hne; have hs' := hsep z (Finset.mem_sdiff.mp hz).1 z' (Finset.mem_sdiff.mp hz').1 hne
      have hlt := supDist_lt_of_mem_torusHotLumps hfit hs.1 (hl z hz) (hxl z hz)
        (show x z' ∈ l z by rw [he]; exact hxl z' hz')
      have hdist := supDist_via_pair z (x z) (x z') z'
      rw [supDist_comm (x z) z, supDist_comm (x z') z'] at hdist
      have := hx z hz
      have := hx z' hz'; omega
    have hdecomp : (A.card : ℝ) ≤ (hot.card : ℝ) + C.card := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := A) (t := C)).trans (Nat.add_le_add_right hcard _)
    have hκt : Tb.coercivity * t ≤ Tb.κ * Tb.threshold ^ 2 := by
      rw [mul_comm]; exact (le_div_iff₀ hcK).mp (htt.trans (min_le_right _ _))
    change Tb.coercivity * t * (A.card : ℝ) ≤ actionAtLevel Tb.coupling Tb.side (T.stage j).depth U W +
      Tb.κ * Tb.threshold ^ 2 * (hot.card : ℝ)
    linarith only [hcost, mul_le_mul_of_nonneg_right hκt (Nat.cast_nonneg (α := ℝ) hot.card),
      mul_le_mul_of_nonneg_left hdecomp (mul_pos hcK ht).le]
  apply Real.exp_le_exp.mpr
  have hcoeff : Real.log 2 + 2 * Tb.E + Cm + 6 * Real.log x ≤ c * (Real.log x + 1) := by
    rw [mul_add, mul_one, add_comm (c * Real.log x)]
    exact add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hx1))
  change (Real.log 2 + 2 * Tb.E + (Cm + 6 * Real.log x)) * (N : ℝ)^4 - x * (Tb.coercivity * t * (A.card : ℝ)) ≤
    c * (Real.log x + 1) * (N : ℝ)^4 - Tb.coercivity * x * t * (A.card : ℝ)
  linarith only [mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ (N : ℝ)^4 by positivity)]
end YangMills.Construction.ResponseInTheExpansion
