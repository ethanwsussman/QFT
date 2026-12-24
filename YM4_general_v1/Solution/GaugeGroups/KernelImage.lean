import Solution.GaugeGroups.FluxResponse.Anchor
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.Blocking  open Construction.TorusLumps
abbrev TorusFunctional (S : SimpleModel) := (m : ℕ) → Wilson.Field S.model m → ℝ
variable {S : SimpleModel}
def restrict (D : TorusFunctional S) : Density S := @fun n _ => D n
def extend (D : Density S) : TorusFunctional S := fun n V => if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    D n V
@[simp] theorem extend_apply (D : Density S) (n : ℕ) [NeZero n] (V : Wilson.Field S.model n) : extend D n V = D n V := dite_eq_right (NeZero.ne n)
@[simp] theorem restrict_extend (D : Density S) : restrict (extend D) = D := by funext n h V; exact extend_apply D n V
open Construction BlockAverages LumpContours
abbrev gaugeFieldOn (S : SimpleModel) (F : BlockFrame) (j : ℕ) := F.LinkField j S.D.G
def readAtLevel (S : SimpleModel) (F : BlockFrame) (j : ℕ) {m : ℕ} (W : Wilson.Field S.model m) : gaugeFieldOn S F j := fun x i => W (toTorusSite m x) i
def frameDefect (S : SimpleModel) {F : BlockFrame} {j : ℕ} (W : gaugeFieldOn S F j) (q : F.Site j × Fin 4 × Fin 4) : ℝ := ‖S.D.toSpace (plaquetteHolonomy W q) - 1‖
open Classical in
def frameHotLumps (S : SimpleModel) {L : ℕ} (g : LumpGrid L) (s : ℝ) {F : BlockFrame} {j : ℕ} (X : Finset (F.Site j)) (W : gaugeFieldOn S F j) : Finset (Finset (F.Site j)) := ((cutPlaquettes X).filter fun q => s ≤ frameDefect S W q).biUnion fun q => (plaquetteCorners q).image (lumpOf g)
open Classical in
def torusHotLumps (S : SimpleModel) (p : StepParameters) {m : ℕ} (W : Wilson.Field S.model m) : Finset (Finset (Wilson.Site m)) := (frameHotLumps S p.grid p.threshold (levelSites (stepBlockFrame p.side (m / p.side)) 0) (readAtLevel S (stepBlockFrame p.side (m / p.side)) 0 W)).image fun l => l.image (toTorusSite m)
def torusHotSites (S : SimpleModel) (p : StepParameters) {m : ℕ} (W : Wilson.Field S.model m) : Finset (Wilson.Site m) := (torusHotLumps S p W).biUnion id
open MeasureTheory StepCosts TorusFields  open scoped RealInnerProductSpace  section Frame  variable (S : SimpleModel) (p : StepParameters) {n : ℕ}
def frameMean {F : BlockFrame} (d : ℕ) (H : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) (W : gaugeFieldOn S F F.depth) (c : F.Cell × Fin 4) : S.D.TraceMatrix := let paths := usedContours d H b c
  (1 / (paths.card:ℝ)) • ∑ e ∈ paths, S.D.toSpace (pathHolonomy W (b c.1) (contourPath b c e.1 e.2))
def stepHot (W : gaugeFieldOn S (stepBlockFrame p.side n) 0) : Lumps p.side n := frameHotLumps S p.grid p.threshold (levelSites (stepBlockFrame p.side n) 0) W
/-- The conditional density on the step frame, with the base averaged only after taking the product over all coarse bonds. -/
def averagedKernel (x : ℝ) [NeZero n] (W : gaugeFieldOn S (stepBlockFrame p.side n) 0) (V : gaugeFieldOn S (stepBlockFrame p.side n) 1) : ℝ := let H := stepHot S p W
  (1 / ((bases p H).card:ℝ)) * ∑ b ∈ bases p H, ∏ c : (stepBlockFrame p.side n).Cell × Fin 4, S.D.linkDensity (p.coupling*x) (frameMean S p.baseDepth H b W c) (V c.1 c.2)
theorem path_readAtLevel {F : BlockFrame} {j : ℕ} (hp : ∀ i, F.period j i = n) (W : S.Links n) (x : F.Site j) (l : List PathStep) : pathHolonomy (readAtLevel S F j W) x l = S.transport W (toTorusSite n x) l := by
  have hn (z : F.Site j) : toTorusSite n (-z) = -toTorusSite n z := funext fun k => FrameTorusAction.intCast_cast_neg (hp k) (z k)
  induction l generalizing x with
  | nil => rfl
  | cons st r ih =>
    rw [pathHolonomy, ih]; obtain ⟨i,s⟩ := st
    cases s <;> simp [linkValue,readAtLevel,stepDisplacement,
      FrameTorusAction.toTorusSite_add hp,hn,FrameTorusAction.toTorusSite_unitStep hp,sub_eq_add_neg]
    · { simpa only [sub_eq_add_neg] using (S.backward W (toTorusSite n x) i r).symm }; · { exact (S.forward W (toTorusSite n x) i r).symm }
theorem frameDefect_readAtLevel {F : BlockFrame} {j : ℕ} (hp : ∀ i, F.period j i = n) (W : S.Links n) (z : F.Site j) (i k : Fin 4) : frameDefect S (readAtLevel S F j W) (z,i,k) = let y := toTorusSite n z; S.linkDistance (W y i * W (y + TorusFields.unitStep n i) k) (W y k * W (y + TorusFields.unitStep n k) i) := by
  rw [frameDefect,plaquetteHolonomy_eq_four_edges]; simp only [readAtLevel,FrameTorusAction.toTorusSite_add hp,FrameTorusAction.toTorusSite_unitStep hp]; rw [mul_assoc, ← mul_inv_rev, (fun (a b : S.D.G) => show ‖S.D.toSpace (a*b⁻¹) - 1‖ = S.linkDistance a b by have h := S.d_right b⁻¹ a b; rw [mul_inv_cancel] at h; exact h)]
theorem stepHot_eq (W : S.Links (n*p.side)) : stepHot S p (readAtLevel S (stepBlockFrame p.side n) 0 W) = hot S p W := by unfold stepHot frameHotLumps hot; rw [(show frameDefect S (readAtLevel S (stepBlockFrame p.side n) 0 W) = defect S p W by funext q; exact frameDefect_readAtLevel S (BlockOffsets.period_zero) W q.1 q.2.1 q.2.2)]
theorem frameMean_eq (H : Lumps p.side n) (b : BaseChoice p.side n) (c : TorusBond n) (W : S.Links (n*p.side)) : frameMean S p.baseDepth H b (readAtLevel S (stepBlockFrame p.side n) 0 W) (torusSiteInFrame (stepBlockFrame p.side n) 1 c.1,c.2) = mean S p H b c W := by unfold frameMean mean; dsimp only; exact congrArg _ (Finset.sum_congr rfl fun e _ => congrArg S.D.toSpace (path_readAtLevel S (BlockOffsets.period_zero) W _ _))
theorem averagedKernel_eq [NeZero n] (x : ℝ) (W : S.Links (n*p.side)) (V : S.Links n) : averagedKernel S p x (readAtLevel S (stepBlockFrame p.side n) 0 W) (readAtLevel S (stepBlockFrame p.side n) 1 V) = kernel S p x W V := by let F := stepBlockFrame p.side n; have hp : ∀ i, F.period 1 i = n := BlockOffsets.period_one; let e : TorusSite n ≃ F.Cell := ⟨torusSiteInFrame F 1, toTorusSite n, FrameTorusAction.toTorusSite_siteOfTorusSite hp, FrameTorusAction.siteOfTorusSite_toTorusSite hp⟩; simp only [averagedKernel,stepHot_eq,kernel,kernelAt]; refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_); symm; exact Fintype.prod_equiv (e.prodCongr (Equiv.refl (Fin 4))) _ _ fun c => (by have hv (i : Fin 4) : readAtLevel S F 1 V (torusSiteInFrame F 1 c.1) i = V c.1 i := congrArg (fun z => V z i) (FrameTorusAction.toTorusSite_siteOfTorusSite hp c.1); exact congrArg₂ (S.D.linkDensity (p.coupling*x)) (frameMean_eq S p _ b c W).symm (hv c.2).symm)
end Frame  variable (p : StepParameters) (x : ℝ)
def kernelImage (D : TorusFunctional S) : TorusFunctional S := fun n V => if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    ∫ W, D (n*p.side) W * averagedKernel S p x (readAtLevel S (stepBlockFrame p.side n) 0 W) (readAtLevel S (stepBlockFrame p.side n) 1 V) ∂haarField S (n*p.side)
theorem kernelImage_eq (D : TorusFunctional S) : kernelImage p x D = extend (image p x (restrict D)) := by
  funext n V
  open Classical in refine if hn : n = 0 then (by simp [kernelImage,extend,hn]) else ?_
  have : NeZero n := ⟨hn⟩; simp only [kernelImage,dite_eq_right hn,extend_apply,image,restrict]
  exact integral_congr_ae (.of_forall fun W => congrArg (D (n*p.side) W * ·) (averagedKernel_eq S p x W V))
@[simp] theorem restrict_kernelImage (D : TorusFunctional S) : restrict (kernelImage p x D) = image p x (restrict D) := by rw [kernelImage_eq,restrict_extend]
