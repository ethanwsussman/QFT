import Solution.GaugeGroups.SU2.QuaternionSupport  import Solution.Geometry.Minimizers.TorusMinimum
open scoped RealInnerProductSpace Quaternion  noncomputable section  namespace YangMills.GaugeGroups.SpecialUnitaryTwo  open GaugeGroup Construction BlockAverages ColourTowerOfAFrame  section  variable {F : BlockFrame} {j : ℕ}
def embed : UnitQuaternion ≃ₜ* normalizedDatum.G := toUnitQuaternion.symm.trans toDatumGroup
theorem toSpace_embed (u : UnitQuaternion) : normalizedDatum.toSpace (embed u) = quaternionMatrix (u : ℍ[ℝ]) := toSpace_toDatumGroup (toUnitQuaternion.symm u)
def liftField (U : F.GaugeField j) : F.LinkField j normalizedDatum.G := fun x i => embed (U x i)
theorem lift_surjective : Function.Surjective (liftField (F:=F) (j:=j)) := @fun V => ⟨fun x i => embed.symm (V x i),funext fun x => funext fun i => embed.apply_symm_apply _⟩
theorem path_lift (U : F.GaugeField j) (x : F.Site j) (l : List PathStep) : pathHolonomy (liftField U) x l = embed (pathHolonomy U x l) := by
  induction l generalizing x with
  | nil => rw [pathHolonomy,pathHolonomy,map_one]
  | cons st l ih =>
    rw [pathHolonomy,pathHolonomy,ih,map_mul]; unfold linkValue
    split; · { rfl }; · { rw [map_inv]; rfl }
theorem contour_lift (U : F.GaugeField j) (c : F.Site (j+1) × Fin 4) : SimpleModel.RG.contourAverage reference (liftField U) c = quaternionMatrix (contourAverage U c) := by unfold SimpleModel.RG.contourAverage contourAverage; rw [map_smul,map_sum]; refine congrArg (fun z : Mat => (1 / (24 * (F.blockSide : ℝ)^4)) • z) (Finset.sum_congr rfl fun o _ => ?_); rw [map_sum]; exact Finset.sum_congr rfl fun π _ => by rw [path_lift]; exact toSpace_embed _
theorem fit_lift (U : F.GaugeField j) (V : F.GaugeField (j+1)) (c : F.Site (j+1) × Fin 4) : SimpleModel.RG.blockFit reference (liftField U) (liftField V) c = blockFit U V c := by rw [SimpleModel.RG.blockFit,contour_lift]; let q := contourAverage U c; change normalizedDatum.supportFunction (quaternionMatrix q) - ⟪quaternionMatrix q,normalizedDatum.toSpace (embed (V c.1 c.2))⟫ = _; rw [support,toSpace_embed,inner_quaternionMatrix,Quaternion.inner_def]; rfl
theorem action_lift (a : ℝ) (A : Finset F.Cell) (j : ℕ) (U : F.GaugeField j) : SimpleModel.RG.minimalAction reference a A j (liftField U) = minimalAction a A j U := by
  induction j with
  | zero =>
    have hzero (p : F.Site 0 × Fin 4 × Fin 4) : reference.model.normalizedRealTrace (plaquetteHolonomy (liftField U) p) = ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]).re := (by unfold plaquetteHolonomy; rw [path_lift,trace_re simple,toSpace_embed,re_quaternionMatrix]); rw [SimpleModel.RG.minimalAction,minimalAction]
    exact Finset.sum_congr rfl fun p _ => congrArg ((1:ℝ) - ·) (hzero p)
  | succ j ih =>
    rw [SimpleModel.RG.minimalAction,minimalAction]
    conv_lhs => rw [← (lift_surjective (F:=F) (j:=j)).iInf_comp]
    refine iInf_congr fun X => ?_; change SimpleModel.RG.minimalAction reference a A j (liftField X) + a * ∑ c ∈ innerBonds A (j+1), SimpleModel.RG.blockFit reference (liftField X) (liftField U) c = _; simp only [ih,fit_lift]
end  open ColourOfALeastValue ColdStepAtMirrorFrames LengthJet  variable {F : BlockFrame} {j : ℕ}
def liftBonds (U : F.GaugeField j) : (frameTower F).Bond j → Mat := bondsOfField (liftField U)
theorem liftBonds_apply (U : F.GaugeField j) (b : (frameTower F).Bond j) : liftBonds U b = quaternionMatrix (U b.1.1 b.1.2 : ℍ[ℝ]) := toSpace_embed _
theorem liftBonds_group (U : F.GaugeField j) : ∀ b, liftBonds U b ∈ G := bondsOfField_mem _
theorem step_lift (a : ℝ) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (U : F.GaugeField j) (V : F.GaugeField (j+1)) : stepEnergy (frameTower F) a j (towerAction simple a F j) (liftBonds U) (liftBonds V) = blockEnergy a (finiteCells F) j U V := by rw [← stepEnergy_eq simple a hL hs (liftBonds_group U) (liftBonds_group V)]; unfold liftBonds; rw [fieldOfBonds_bondsOfField hL hs, fieldOfBonds_bondsOfField hL hs]; simp only [action_lift,fit_lift,blockEnergy]
/-- The reference normalization agrees with the logarithm of the length, up to the value at the unit link. -/ theorem amplitude_lift (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (U : F.GaugeField j) (hU : ∀ c, BlockAverages.contourAverage U c ≠ 0) (H : Matrix (↥((frameTower F).chart j) × Fin dim) (↥((frameTower F).chart j) × Fin dim) ℝ) : leftLogAmplitude simple (frameTower F) j (liftBonds U) H = -(1/2) * Real.log H.det + 3 / 2 * (∑ c ∈ innerBonds (finiteCells F) (j+1), Real.log ‖BlockAverages.contourAverage U c‖) + ∑ _c : ↥(innerBonds (finiteCells F) (j+1)), reference.linkCorrection 1 := by
  rw [leftLogAmplitude,← Finset.sum_coe_sort (innerBonds (finiteCells F) (j+1)),Finset.mul_sum, add_assoc,← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => (by have hm := (contourAverage_eq_meanValue simple hL hs (liftField U) c).symm.trans (contour_lift U c.val); exact (congrArg reference.linkCorrection hm).trans ((link_value (hU c.val)).trans (add_comm _ _))))
