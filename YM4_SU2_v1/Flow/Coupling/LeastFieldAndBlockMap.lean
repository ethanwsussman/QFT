import YangMills.Polymers.Chains.ComparisonOfAgreeingPairsProof
import YangMills.Polymers.CurvesOfFieldsAtOne
import YangMills.Expansion.Coupling.LeastActionIsWellAtTheTopProof
import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBoundProof
import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
open Filter
open scoped Topology Quaternion

namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages ReferenceDensity TorusFields BondCoordinates
open ColdStepAtMirrorFrames hiding bondSpread
open GaugeFixing hiding siteOfCoords_zero
section
variable {F : BlockFrame} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isAnalyticFieldFamily_rotatedField {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (A : Fin k → imaginaryQuaternions) (W : F.GaugeField F.top) :
    IsAnalyticFieldFamily (fun s : Fin k → ℝ => rotatedField (bondSpread c A s) W) 0 := fun y i => by
  have hsp := FrameCurves.analyticAt_bondSpread c A y i
  have hconst : AnalyticAt ℝ (fun _ : Fin k → ℝ => ((W y i : UnitQuaternion) : ℍ[ℝ])) 0 := analyticAt_const
  exact (analyticAt_coe_expUnit ((imaginaryQuaternions.subtypeL.analyticAt _).comp hsp)).mul hconst
private theorem continuous_quaternionsOfField (k : ℕ) : Continuous (quaternionsOfField (F := F) (k := k)) :=
  continuous_pi fun x => continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply x))

/-- A single finite family of left perturbations gives analytic coordinates
for every field near the identity. -/
private theorem analytic_of_bonds {j : ℕ} [Fintype (F.Site j)] {A : F.GaugeField j → E}
    (hA : ∀ (k : ℕ) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions),
      AnalyticAt ℝ (fun t => A (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X t) (uniformField F j))) 0)
    {φ : X → F.GaugeField j} {e : X} (h : IsAnalyticFieldFamily φ e)
    (h0 : φ e = trivialBlockField F j) : AnalyticAt ℝ (fun y => A (φ y)) e := by
  classical
  let β := F.Site j × Fin 4
  obtain ⟨k,c,X',Λ,hΛ⟩ := BondMoves.LocalReparametrization.exists_coordinateSection β
    (ContinuousLinearMap.id ℝ imaginaryQuaternions)
  let w (y : X) (b : β) := QuaternionLog.logNearOne (φ y b.1 b.2 : ℍ[ℝ])
  have hbase (b : β) : (φ e b.1 b.2 : ℍ[ℝ]) = 1 := by rw [h0]; rfl
  have hw : AnalyticAt ℝ w e := AnalyticAt.pi fun b => by
    change AnalyticAt ℝ (fun y => QuaternionLog.imPartL (QuaternionLog.qlog (φ y b.1 b.2 : ℍ[ℝ]))) e
    refine (QuaternionLog.imPartL.analyticAt _).comp ?_
    exact AnalyticAt.comp (g := QuaternionLog.qlog) (f := fun y => (φ y b.1 b.2 : ℍ[ℝ]))
      (by rw [hbase]; exact analyticAt_qlog_one) (h b.1 b.2)
  have hw0 : Λ (w e) = 0 := by
    rw [show w e = 0 from funext fun b => by simp [w,hbase,QuaternionLog.logNearOne_one],map_zero]
  have hΛw := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := β → imaginaryQuaternions)
    (F := Fin k → ℝ) Λ (w e)).comp hw
  refine ((hA k c X').comp_of_eq hΛw hw0).congr ?_
  have hall : ∀ᶠ y in 𝓝 e, ∀ b : β, expUnit (w y b) = φ y b.1 b.2 := by
    rw [Filter.eventually_all]; intro b
    have ht := (h b.1 b.2).continuousAt.tendsto; rw [hbase] at ht
    exact (ht.eventually QuaternionLog.exp_logNearOne).mono fun y hy =>
      Subtype.ext (hy (BlockAverages.norm_coe_unitQuaternion _))
  filter_upwards [hall] with y hy
  refine congrArg A ?_; funext x i
  change expUnit (∑ l, if c l = (x,i) then Λ (w y) l • X' l else 0) * 1 = φ y x i
  rw [hΛ,mul_one]; exact hy (x,i)

private theorem excess_smooth [Fintype (F.Site F.depth)] [Fintype (F.Site F.top)]
    {a : ℝ} {L : ℕ} {c : ColdChainParameters} (hc : c.Admissible a L) (hL : Odd F.blockSide) (hF : IsBlockTorus L F)
    {N : ℕ → ℝ} (hb : ColdEstimatesBelow a c.δ₁ N (uniformField F F.depth)) :
    AnalyticAt ℝ (fun Y : (F.Site F.depth → Fin 4 → ℍ[ℝ]) × (F.Site F.top → Fin 4 → ℍ[ℝ]) =>
      excessEnergy a (fieldOfQuaternions Y.1) (fieldOfQuaternions Y.2))
        (quaternionsOfField (trivialBlockField F F.depth), quaternionsOfField (trivialBlockField F F.top)) := by
  let P := (F.Site F.depth → Fin 4 → ℍ[ℝ]) × (F.Site F.top → Fin 4 → ℍ[ℝ])
  let p₀ : P := (quaternionsOfField (trivialBlockField F F.depth), quaternionsOfField (trivialBlockField F F.top))
  have h₁ : IsAnalyticFieldFamily (fun p : P => fieldOfQuaternions (F := F) (k := F.depth) p.1) p₀ := fun x i =>
    analyticAt_normalize (analyticAt_component analyticAt_fst x i) (coe_unitQuaternion_ne_zero _)
  have h₂ : IsAnalyticFieldFamily (fun p : P => fieldOfQuaternions (F := F) (k := F.top) p.2) p₀ := fun x i =>
    analyticAt_normalize (analyticAt_component analyticAt_snd x i) (coe_unitQuaternion_ne_zero _)
  have hs := hc.positivity.2.2.2.1
  have ht := (hc.estimates F _ _ hF hs le_rfl (uniformField_small hs)).cellShares.1
  refine ((analytic_of_bonds hb.minimalAction_analytic h₁ (fieldOfQuaternions_quaternionsOfField _)).add
    (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun b _ => h₁.analyticAt_blockFit h₂ b ?_))).sub
      (analytic_of_bonds (A := minimalAction a (finiteCells F) F.top) ht h₂ (fieldOfQuaternions_quaternionsOfField _))
  dsimp only [p₀]; rw [fieldOfQuaternions_quaternionsOfField]
  exact (LowCostPatch.contourAverage_trivialField hL b).trans_ne one_ne_zero

/-- Work in normalized quaternion coordinates for both smoothness and the
second variation. At a minimum the acceleration of a curve drops out. -/
private theorem smooth_excess_hessian [Fintype (F.Site F.depth)] [Fintype (F.Site F.top)]
    {a ρ : ℝ} {V : F.GaugeField F.top} (ha : 0 < a) (hm : ∃ w, IsMinimizingChart a (finiteCells F) V ρ w)
    (hf : ContDiffAt ℝ 2 (fun y : (F.Site F.depth → Fin 4 → ℍ[ℝ]) × (F.Site F.top → Fin 4 → ℍ[ℝ]) =>
      excessEnergy a (fieldOfQuaternions y.1) (fieldOfQuaternions y.2))
      (quaternionsOfField (stepMinimizer a ρ V),quaternionsOfField V)) :
    SmoothExcessAt a ρ V ∧ SecondDerivExcessEnergyEqExcessHessianAt a ρ F V := by
  let Y := (F.Site F.depth → Fin 4 → ℍ[ℝ]) × (F.Site F.top → Fin 4 → ℍ[ℝ])
  let f (y : Y) := excessEnergy a (fieldOfQuaternions y.1) (fieldOfQuaternions y.2)
  have hs : SmoothExcessAt a ρ V := by
    intro Z _ _ _ z U W hU hW h₁ h₂
    have hg : ContDiffAt ℝ 2 (fun y => (quaternionsOfField (U y),quaternionsOfField (W y))) z := ContDiffAt.prodMk
      (contDiffAt_pi.2 fun x => contDiffAt_pi.2 (h₁ x)) (contDiffAt_pi.2 fun x => contDiffAt_pi.2 (h₂ x))
    have he : ContDiffAt ℝ 2 f (quaternionsOfField (U z),quaternionsOfField (W z)) := by rw [hU,hW]; exact hf
    simpa only [Function.comp_def,f,fieldOfQuaternions_quaternionsOfField] using he.comp z hg
  refine ⟨hs,?_⟩; intro Φ Ψ A B hΦ₀ hΨ₀ hΦ hΨ hΦ' hΨ'
  let γ : ℝ → Y := fun s => (quaternionsOfField (Φ s), quaternionsOfField (Ψ s))
  let w : Y := (fun x i => (A x i : ℍ[ℝ]) * (Φ 0 x i : ℍ[ℝ]), fun x i => (B x i : ℍ[ℝ]) * (Ψ 0 x i : ℍ[ℝ]))
  have he : ContDiffAt ℝ 2 f (γ 0) := by unfold γ; rw [hΦ₀,hΨ₀]; exact hf
  have hmin : IsLocalMin f (γ 0) := Eventually.of_forall fun y => by
    change f (γ 0) ≤ f y; simp only [f,γ,hΦ₀,hΨ₀,fieldOfQuaternions_quaternionsOfField]
    exact (MinimizersFormOneGaugeOrbit.step_excess_zero hm).trans_le (MinimizersFormOneGaugeOrbit.excess_nonneg ha _ _)
  have hγ : ContDiffAt ℝ 2 γ 0 := ContDiffAt.prodMk (contDiffAt_pi.2 fun x => contDiffAt_pi.2 (hΦ x))
      (contDiffAt_pi.2 fun x => contDiffAt_pi.2 (hΨ x))
  have hw : HasDerivAt γ w 0 := HasDerivAt.prodMk (hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 (hΦ' x))
      (hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 (hΨ' x))
  refine ⟨hs ℝ 0 Φ Ψ hΦ₀ hΨ₀ hΦ hΨ, ?_⟩
  have h := LineCalculus.second_deriv_comp_curve he hγ rfl
  rw [hmin.fderiv_eq_zero,_root_.zero_apply,add_zero,hw.deriv,
    ← LineCalculus.second_deriv_along_line (x := γ 0) (d := w) he] at h
  simpa only [Function.comp_def,f,γ,fieldOfQuaternions_quaternionsOfField] using! h

/-- The cold coercivity estimate applies directly at the minimizing point.
The chart has zero displacement on all tree bonds. -/
private theorem chartedHessian_posDef {a ρ κ r σ : ℝ} {V : F.GaugeField F.top} (hs : SmoothExcessAt a ρ V)
    (hκ : 0 < κ) (hh : HasCoerciveHessian a κ r σ (finiteCells F) V) (hw : IsMinimizingChart a
    (finiteCells F) V r (minimizingCoordinates a (finiteCells F) V ρ)) (hc : IsCold (finiteCells F) F.depth σ
    (chartedField (minimizingCoordinates a (finiteCells F) V ρ) V)) : (chartedHessian a ρ V 0).PosDef := by
  let Ψ := ReferenceDensity.chartedEnergyAtMinimizer a ρ V
  have hd : ContDiffAt ℝ 2 Ψ 0 := by
    have hg : IsAnalyticFieldFamily (fieldAboveFrame true a ρ 0 V) 0 :=
      analyticAt_chartedField_of_not_tree (w := coordsAboveFrame true a ρ 0 V) (V := fun _ => V)
        (fun x i _ => by
          change AnalyticAt ℝ (fun η : StepVariable (finiteCells F) =>
            (stepFrame true a ρ 0 (x,i) V : ℍ[ℝ]) + (stepCoordinates η x i : ℍ[ℝ])) 0
          exact analyticAt_const.add ((imaginaryQuaternions.subtypeL.comp
            (stepCoordinateMap (finiteCells F) x i)).analyticAt 0))
        (fun _ _ => analyticAt_const)
    have h := hs _ 0 (fieldAboveFrame true a ρ 0 V) (fun _ => V) rfl rfl
      (fun x i => (hg x i).contDiffAt) (fun _ _ => contDiffAt_const)
    change ContDiffAt ℝ 2 (fun η => Ψ η - minimalAction a (finiteCells F) F.top V) 0 at h
    simpa only [Pi.add_apply,sub_add_cancel] using (h.add (contDiffAt_const (c := minimalAction a (finiteCells F) F.top V)))
  refine posDef_of_bondVariation (H := fderiv ℝ (fderiv ℝ Ψ) 0)
    (fun u v => hd.isSymmSndFDerivAt (by norm_num) u v) (@fun v hv => ?_)
    (fun i j => LineCalculus.second_fderiv_apply_const hd _ _)
  have h := hh _ (stepCoordinates v) hw.1 (fun b hb => by simp [stepCoordinates,hb]) hw.2.1 hc
  have he : deriv (deriv fun t : ℝ => Ψ (t • v)) 0 = fderiv ℝ (fderiv ℝ Ψ) 0 v v := by
    simpa only [zero_add] using LineCalculus.second_deriv_along_line (d := v) hd
  rw [← he]
  have hline (t : ℝ) : Ψ (t • v) = blockEnergy a (finiteCells F) F.depth
      (chartedField (fun x i => minimizingCoordinates a (finiteCells F) V ρ x i + t • stepCoordinates v x i) V) V := by
    change chartedEnergy a (fun x i => minimizingCoordinates a (finiteCells F) V ρ x i +
      stepCoordinates (t • v) x i) V = _
    simp only [SharedProofs.stepCoordinates_smul]; rfl
  simp only [hline]; refine lt_of_lt_of_le (mul_pos hκ ?_) h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv; refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨b.val,b.property,?_⟩
  rw [stepCoordinates,dif_pos b.property,Interpolation.ExponentBoundSteps.norm_toImaginary]
  exact pow_pos (norm_pos_iff.mpr hb) _

private theorem radius_agreement {a ρ : ℝ} {c : ColdChainParameters} {s : ℝ} {V : F.GaugeField F.top}
    (hL : Odd F.blockSide) (hρ : ρ ≤ 1) (hr : c.ρA ≤ 1) (hb : c.N 0 * s ≤ ρ) (h : c.EstimatesAt a s V) :
    minimizingCoordinates a (finiteCells F) V ρ = minimizingCoordinates a (finiteCells F) V 1 ∧
    minimizingCoordinates a (finiteCells F) V ρ = minimizingCoordinates a (finiteCells F) V c.ρA ∧
    IsMinimizingChart a (finiteCells F) V ρ (minimizingCoordinates a (finiteCells F) V ρ) := by
  obtain ⟨hm,_,hu⟩ := TopLevelSites.minimizingCoordinates_cold hL
    (show (1:ℝ) < Real.pi by linarith [Real.pi_gt_three]) hr h.minimizer
  have eq (r : ℝ) (hr : r ≤ 1) (hb : min c.ρA (c.N 0 * s) ≤ r) :
      minimizingCoordinates a (finiteCells F) V r = minimizingCoordinates a (finiteCells F) V 1 := by
    have hex : ∃ w, IsMinimizingChart a (finiteCells F) V r w := ⟨_,hm.1,fun b h => (hm.2.1 b h).trans hb,hm.2.2⟩
    rw [minimizingCoordinates,dif_pos hex]
    exact hu _ ⟨hex.choose_spec.1,fun b h => (hex.choose_spec.2.1 b h).trans hr,hex.choose_spec.2.2⟩
  have hb' := (min_le_right c.ρA _).trans hb
  have e := eq ρ hρ hb'; refine ⟨e,e.trans (eq _ hr (min_le_left _ _)).symm,?_⟩
  rw [e]; exact ⟨hm.1,fun b h => (hm.2.1 b h).trans hb',hm.2.2⟩

private theorem step_limit [Fintype (F.Site F.top)] {a : ℝ} {c : ColdChainParameters} {L : ℕ} (hc : c.Admissible a L)
    (hF : IsBlockTorus L F) : Tendsto (fun W : F.GaugeField F.top => fieldAboveFrame true a c.ρA 0 W 0)
    (𝓝 (trivialBlockField F F.top)) (𝓝 (trivialBlockField F F.depth)) := by
  let U := uniformField F F.top
  let Φ := torusMinimizingField (F := F) a c.ρA
  have hs := hc.positivity.2.2.2.1
  have he := hc.estimates F _ U hF hs le_rfl (uniformField_small hs)
  have hcoord (b) : ContinuousAt (torusCoordinate a c.ρA b) U := by
    by_cases hb : b ∈ chordBonds (finiteCells F)
    · exact FiniteBondPerturbations.continuousAt_of_perturbations (ι := F.Cell)
        fun k q X => ((he.coordinates b hb).1 k q X).continuousAt
    · rw [show torusCoordinate a c.ρA b = (fun _ : F.GaugeField F.top => 0) from
        funext (torusCoordinate_eq_zero_of_not_mem b hb)]
      exact continuousAt_const
  have hΦ : ContinuousAt Φ U := continuousAt_pi.2 fun x => continuousAt_pi.2 fun i => by
    have hw := TorusFields.continuous_expUnit.continuousAt.comp (hcoord (x,i))
    simp only [Φ,torusMinimizingField,chartedField]; split_ifs
    · exact hw.mul (((continuous_apply i).comp (continuous_apply _)).continuousAt)
    · exact continuousAt_const
    · exact hw
  have h₀ : Φ U = trivialBlockField F F.depth := by
    have hz : minimizingCoordinates a (finiteCells F) U c.ρA = fun _ _ => 0 :=
      funext fun x => funext fun i => torusCoordinate_uniformField_zero hc hF.1 hF.2 (x,i)
    rw [show Φ U = chartedField (minimizingCoordinates a (finiteCells F) U c.ρA) U from rfl,hz]
    exact chartedField_zero_trivial
  simp only [SharedProofs.fieldAboveFrame_zero]; exact h₀ ▸ hΦ.tendsto

end

theorem minimizerNearTrivialField_and_excess (hCold : AdmissibleParametersExist)
    (hBelow : ColdEstimatesAtEveryDepth) : MinimizerNearTrivialField := by
  intro a ha L hLs inst t n ρ hn hρpos hρle; obtain ⟨T,hT,hta,htL⟩ := inst.witness
  obtain ⟨c,_,_,_,hr,_,_,_,hc⟩ := hCold T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N hT.a_ge hT.L_odd hT.chain
  rw [hta,htL] at hc
  have hlarge : 2^40 ≤ L := htL ▸ hT.L_ge; have h1 : 1 ≤ a := hta ▸ hT.a_ge
  have hr1 : c.ρA ≤ 1 := hr.symm ▸ hT.chain.2.2.2.2.1
  let F := torusFrame L t n; have hF : IsBlockTorus L F := ⟨rfl,n,by omega,fun _ => rfl⟩
  have hext : ∀ i, 0 < F.extent i := fun _ => show 0 < n by omega
  letI instDepth := BlockFrame.siteFintypeOfPos F hLs.pos hext F.depth
  letI instTop := BlockFrame.siteFintypeOfPos F hLs.pos hext F.top
  have hσ := hc.positivity.2.2.2.1; have hN := hc.positivity.2.2.2.2.2.1 0
  let s := min c.σA (ρ / c.N 0); have hs : 0 < s := lt_min hσ (div_pos hρpos hN)
  have hσs : s ≤ c.σA := min_le_left _ _
  have hb : c.N 0 * s ≤ ρ := (le_div_iff₀' hN).mp (min_le_right _ _); have hsV := hc.estimates F s
  have hnear : ∀ᶠ W in 𝓝 (trivialBlockField F F.top), IsSmallCurvature s W :=
    eventually_isSmallCurvature_of_continuous_links id
      (fun x i => (continuous_apply i).comp (continuous_apply x)) (uniformField_small hs)
  have hag (V : F.GaugeField F.top) (hV : IsSmallCurvature s V) :=
    radius_agreement (F := F) hLs.1 hρle hr1 hb (hsV V hF hs hσs hV)
  have htend : Tendsto (stepMinimizer (F := F) a ρ)
      (𝓝 (trivialBlockField F F.top)) (𝓝 (trivialBlockField F F.depth)) := by
    refine (step_limit hc hF).congr' ?_; filter_upwards [hnear] with V hV
    simp only [stepMinimizer,SharedProofs.fieldAboveFrame_zero,(hag V hV).2.1]
  have hread : Tendsto (fun V : TorusField n => readAtLevel F F.top V)
      (𝓝 (trivialField n)) (𝓝 (trivialBlockField F F.top)) :=
    (show Continuous (fun V : TorusField n => readAtLevel F F.top V) from
      continuous_pi fun _ => continuous_pi fun i => (continuous_apply i).comp (continuous_apply _)).tendsto _
  have hlim := htend.comp hread; obtain ⟨_,_,hdepth,_⟩ := hBelow a L c h1 hLs.1 hlarge hc
  have he := excess_smooth (F := F) hc hLs.1 hF (hdepth F _ _ hF hσ le_rfl (uniformField_small hσ))
  have ht := ((continuous_quaternionsOfField (F := F) F.depth).continuousAt.tendsto.comp hlim).prodMk_nhds
    ((continuous_quaternionsOfField (F := F) F.top).continuousAt.tendsto.comp hread)
  constructor
  · refine tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 fun i => ?_
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim (siteOfCoords F.depth fun k => ((z k).cast : ℤ))) i
  filter_upwards [hread.eventually hnear.eventually_nhds,ht.eventually he.eventually_analyticAt] with V hnV hv
  have hV := hnV.self_of_nhds
  let W := readAtLevel F F.top V; have h := hsV W hF hs hσs hV
  obtain ⟨e₁,e₂,hw⟩ := hag W hV
  have hess := smooth_excess_hessian (F := F) (V := W) (ρ := ρ) ha ⟨_,hw⟩ hv.contDiffAt
  refine ⟨hnV.mono (fun Y hY => ⟨_,(hag Y hY).2.2⟩),e₁,?_,?_,hess⟩
  · obtain ⟨hm,hc',_⟩ := TopLevelSites.minimizingCoordinates_cold hLs.1
      (show c.ρA < Real.pi by linarith [Real.pi_gt_three]) le_rfl h.minimizer
    apply chartedHessian_posDef hess.1 hc.positivity.2.2.1 h.hessian
    · rw [e₂]; exact ⟨hm.1,fun b h => (hm.2.1 b h).trans (min_le_left _ _),hm.2.2⟩
    · rw [e₂]; exact fun p hp => (hc' p hp).trans_le (by linarith)
  · refine @fun b hb k q X => ((h.coordinates b hb).1 k q X).congr ?_
    filter_upwards [eventually_isSmallCurvature_of_bondSpread (W := W) hV q X] with τ hτ
    exact congrArg (fun w : F.Site F.depth → Fin 4 → imaginaryQuaternions => w b.1 b.2) (hag _ hτ).2.1.symm
end YangMills.Construction.RunningCouplingSlope

namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages ColdStepAtMirrorFrames TorusFields SlopeCoefficient ReferenceDensity
variable {F : BlockFrame} in
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem isAnalytic_fieldAboveFrame (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) {a ρ : ℝ}
    {V : X → F.GaugeField F.top} {e : X} (hw : ∀ b ∈ chordBonds (finiteCells F),
      AnalyticAt ℝ (fun y => minimizingBondCoordinate a ρ (finiteCells F) b (V y)) e)
    (hV : IsAnalyticFieldFamily V e) : IsAnalyticFieldFamily (fun y => fieldAboveFrame true a ρ 0 (V y) 0) e := by
  simp only [SharedProofs.fieldAboveFrame_zero]; refine analyticAt_chartedField_of_not_tree (fun x i hx => ?_) hV
  exact (imaginaryQuaternions.subtypeL.analyticAt _).comp
    (hw (x, i) ((SharedProofs.mem_chordBonds_iff hs hL (x, i)).2 hx))
theorem minimizerIsBlockMap_of_near (hN : MinimizerNearTrivialField) : MinimizerIsBlockMap := by
  intro a ha L hLs inst t ρ h0 h1; constructor
  · intro n hn; have hlim := (hN a ha L hLs t n ρ hn h0 h1).1
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) (hlim.mono_left (pure_le_nhds _))
  intro n hn k c X b
  have hs : ∀ i, 2 ≤ (torusFrame L t n).extent i := fun _ => show 2 ≤ n by
    have := hLs.2; omega
  have hco := (hN a ha L hLs t n ρ hn h0 h1).2.self_of_nhds.2.2.2.1
  set V₀ := readAtLevel (torusFrame L t n) (torusFrame L t n).top (trivialField n) with hV₀
  set c' : Fin k → (torusFrame L t n).Site (torusFrame L t n).top × Fin 4 :=
    fun l => TorusComparison.bondOfTorusBond (F := torusFrame L t n) (torusFrame L t n).top (c l) with hc'
  have hV (σ : Fin k → ℝ) :
      readAtLevel (torusFrame L t n) (torusFrame L t n).top (TorusFields.perturb c X σ (trivialField n)) =
        rotatedField (BlockAverages.bondSpread c' X σ) V₀ :=
    TorusComparison.readAtLevel_perturb (ColdStepAtMirrorFrames.SecondOrderAtConstantCurvature.torusFrame_period_top L t n) c X σ (trivialField n)
  have key := isAnalytic_fieldAboveFrame (F := torusFrame L t n) (a := a) (ρ := ρ) hs hLs.1
    (V := fun σ : Fin k → ℝ => rotatedField (BlockAverages.bondSpread c' X σ) V₀) (e := 0)
    (fun b hb => hco b hb k c' X) (RunningCouplingSlope.isAnalyticFieldFamily_rotatedField c' X V₀)
  simp only [minimizerOnFinerTorus, hV]
  exact (key (StepCosts.torusSiteInFrame (torusFrame L t n) (torusFrame L t n).depth b.1) b.2).contDiffAt
end YangMills.Construction.RunningCouplingSlope
