import Solution.Continuum.ReflectionPositivity.Pairing  import Solution.Continuum.ReflectionPositivity.BoundaryWords
noncomputable section  section  open MeasureTheory Filter Set  open scoped Classical Topology  namespace YangMills.Wilson.MomentLimits.PhaseWindow.Boundary  open GaugeGroups.Cube Construction.NormalFamilies.OpenCylinder  variable (N : ℕ) [NeZero N]
def root (x : Site N) : Sites := fun i => (((x i + ↑(N / 2 : ℕ)).val : ℤ) - ↑(N / 2 : ℕ))
theorem residue_root (x : Site N) : residue N (root N x) = x := by funext i; simp only [root,residue,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,add_sub_cancel_right]
theorem root_residue (x : Sites) (h : ∀ i, |x i| < (N / 2 : ℕ)) : root N (residue N x) = x := funext fun i => by have hi := abs_lt.mp (h i); have he : ((x i : ZMod N) + ↑(N / 2 : ℕ)) = ((x i + ↑(N/2 : ℕ) : ℤ) : ZMod N) := (by rw [Int.cast_add,Int.cast_natCast]); simp only [root,residue,he,ZMod.val_intCast,Int.emod_eq_of_lt (by omega : 0 ≤ x i + ↑(N/2 : ℕ)) (by omega : x i + ↑(N/2 : ℕ) < (N:ℤ)),add_sub_cancel_right]
omit [NeZero N] in
theorem eventually_root {L K : ℕ} [NeZero L] {v : ℕ → ℕ+} (hv : Tendsto (fun n => physicalSide L (v n)) atTop atTop) (A : Set Sites) (hA : A.Finite) : ∀ᶠ n in atTop, ∀ x ∈ A, root (siteCount L (v n) K) (residue (siteCount L (v n) K) x) = x := by
  filter_upwards [eventually_all.mpr (fun (i : Fin 4) => show ∀ᶠ n in atTop, ∀ x ∈ A, |x i| < (siteCount L (v n) K / 2 : ℕ) by
    obtain ⟨R,hR⟩ := layers_fit L K (fun x => |x i|) A hA; filter_upwards [hv.eventually (eventually_ge_atTop R)] with n hn x hx; have := hR (v n) hn x hx
    omega)] with n hn x hx using root_residue _ _ (fun i => hn i x hx)
variable {G : GaugeModel}
local notation "X" => LatticeField G
def pack : X →* Config G N where
  toFun U b := U (root N b.1) b.2
  map_one' := rfl
  map_mul' _ _ := rfl
omit [NeZero N] in
theorem pack_cont : Continuous (pack (G := G) N) := continuous_pi fun b => (continuous_apply b.2).comp (continuous_apply (root N b.1))
theorem pack_surj : Function.Surjective (pack (G := G) N) := @fun U => ⟨extendField U,funext fun b => by change U (residue N (root N b.1),b.2) = _; rw [residue_root]⟩
def wrap (U : X) : X := extendField (pack N U)
theorem wrap_cont : Continuous (wrap (G := G) N) := continuous_extendField.comp (pack_cont _)
omit [NeZero N] in
theorem wrap_uniform {L K : ℕ} [NeZero L] {v : ℕ → ℕ+} (hv : Tendsto (fun n => physicalSide L (v n)) atTop atTop) (g : C(X,ℝ)) {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ U : X, |g (wrap (siteCount L (v n) K) U) - g U| < ε := by let _ : UniformSpace (Fin 4 → G.Carrier) := uniformSpaceOfCompactR1; have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous; have hmem : {p : X × X | dist (g p.1) (g p.2) < ε} ∈ uniformity X := hunif (Metric.dist_mem_uniformity he); rw [Pi.uniformity,Filter.mem_iInf] at hmem; obtain ⟨S,hS,W,hW,heq⟩ := hmem; filter_upwards [eventually_root (K := K) hv S hS] with n hn U; let m := siteCount L (v n) K; rw [← Real.dist_eq]; change (wrap m U,U) ∈ {p : X × X | dist (g p.1) (g p.2) < ε}; rw [heq]; refine mem_iInter.2 fun i => ?_; obtain ⟨T,hT,ht⟩ := mem_comap.1 (hW i); apply ht; change (U (root m (residue m i.1)),U i.1) ∈ T; rw [(show root m (residue m i.1) = i.1 from hn i.1 i.2)]; exact refl_mem_uniformity hT
def logWrap (G : GaugeModel) (hc : Continuous G.normalizedRealTrace) (β : ℝ) : C(LatticeField G,ℝ) := ⟨fun U => -β * action G (Function.curry (pack N U)),by
    unfold action energy; simp only [Function.curry_apply]
    have hp := pack_cont (G:=G) N
    fun_prop⟩
variable [SecondCountableTopology G.Carrier] [IsProbabilityMeasure (Wilson.haar G)] (μ : Measure (LatticeField G)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
theorem pack_preserves : MeasurePreserving (pack N) μ (GaugeGroups.Cube.product G N) := by
  let : (Wilson.haar G).IsHaarMeasure := by unfold Wilson.haar; infer_instance
  let : (GaugeGroups.Cube.product G N).IsHaarMeasure := by unfold GaugeGroups.Cube.product; infer_instance
  exact MonoidHom.measurePreserving (pack_cont N) (pack_surj N) (by simp)
omit [NeZero N] in
theorem periodic_tilt (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L] (β : ℝ) (m : ℕ+) (F : C(X,ℝ)) : expectation (periodicLaw G hc L K β m) F = tilt μ (logWrap (siteCount L m K) G hc β) (fun U => F (wrap (siteCount L m K) U)) := by let n := siteCount L m K; obtain ⟨hp, hF⟩ := pack_preserves n μ, (show Continuous (fun U : Config G n => F (extendField U)) from F.continuous.comp continuous_extendField); have hd : Continuous (density (N := n) G β) := density_continuous hc β; have ht : Continuous fun U : Config G n => F (extendField U) * density G β U := hF.mul hd; rw [periodic_integral,law_integral hc β hF,← hp.map_eq, integral_map hp.measurable.aemeasurable ht.aestronglyMeasurable, integral_map hp.measurable.aemeasurable hd.aestronglyMeasurable]; rfl
end YangMills.Wilson.MomentLimits.PhaseWindow.Boundary  end  section  open MeasureTheory Set  namespace YangMills.Wilson.MomentLimits.PhaseWindow  variable {G : GaugeModel} (i : Fin 4)
def negateCoord (x : Sites) : Sites := fun j => if j = i then -x j else x j
def axisEdge (x : Sites) (j : Fin 4) := if j = i then negateCoord i x - Pi.single i 1 else negateCoord i x
theorem axisEdge_twice (x : Sites) (j : Fin 4) : axisEdge i (axisEdge i x j) j = x := funext fun k => by by_cases h : j = i <;> by_cases hk : k = i <;> simp [axisEdge,negateCoord,h,hk]
def axisField (U : LatticeField G) : LatticeField G := fun x j => if j = i then (U (axisEdge i x j) j)⁻¹ else U (axisEdge i x j) j
theorem axisField_twice (U : LatticeField G) : axisField i (axisField i U) = U := by funext x j; by_cases h : j = i <;> simp [axisField,h,axisEdge_twice]
theorem continuous_axisField : Continuous (axisField (G := G) i) := by exact continuous_pi fun x => continuous_pi fun j => (by by_cases h : j = i <;> simp only [axisField,h,ite_true,ite_false] <;> fun_prop)
def siteMirror (G : GaugeModel) : Mirror G where
  act := ⟨⟨axisField i,axisField i,axisField_twice i,axisField_twice i⟩, continuous_axisField i,continuous_axisField i⟩
  twice := axisField_twice i
  normalize := by
    intro z; refine ⟨negateCoord i z,fun U => ?_⟩
    have he (x j) : axisEdge i (x + negateCoord i z) j = axisEdge i x j + z := funext fun k => by
      by_cases h : j = i <;> by_cases hk : k = i <;>
        simp [axisEdge,negateCoord,h,hk] <;> abel
    change axisField i (shift z U) = shift (negateCoord i z) (axisField i U); funext x j; simp only [shift,ContinuousMap.coe_mk,axisField,he]
  upper := Localized G (fun x _ => 0 ≤ x i)
  mul := Localized.mul
  sub := Localized.sub
  room := by apply Localized.room; intro S hS; obtain ⟨a,ha⟩ := (hS.image (fun x => -x i)).bddAbove; exact ⟨fun _ => a,fun x hx _ => (neg_le_iff_add_nonneg'.mp (ha ⟨x,hx,rfl⟩))⟩
