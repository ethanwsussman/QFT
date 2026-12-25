import Solution.BlockAverages.RootFans
/-! Contour remainder in terms of the squared displacements of the links. -/  noncomputable section  open scoped Classical  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.FitVariation  open GaugeGroup Construction OneColour Axis  open Construction.BlockAverages (BlockFrame pathHolonomy PathStep linkValue unitStep stepDisplacement refineSite bondContour patchFitBonds baseSite)  open LocalVariation (Ray K bond)  variable [GaugeGroup] {F : BlockFrame} {j : ℕ}
private theorem mean_error {ι : Type} (I : Finset ι) (w d : ι → ℝ) (u : ℝ → ι → G) (g x : ι → G) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Ray (fun t => u t i) (g i) (x i) (d i)) : ‖mean I w x - mean I w g - deriv (fun t => mean I w (u t)) 0‖ ≤ K * ∑ i ∈ I, w i * d i := by choose b c hb hc using fun i => (h i).2; unfold mean; rw [((HasJet.sum I fun i _ => (hb i).smul (w i)).deriv_zero),←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_); rw [← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (hw i)]; exact (mul_le_mul_of_nonneg_left (hc i) (hw i)).trans_eq (by ring)
def walk (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F) (b : F.Site (j+1) × Fin 4) (i : Index) := r (j+1) b.1 * pathHolonomy (W j) (refineSite b.1) (bondContour F.blockSide i.1 i.2 b.2) * (r (j+1) (b.1 + unitStep (j+1) b.2))⁻¹ * (W (j+1) b.1 b.2)⁻¹
theorem avg (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F) (b : F.Site (j+1) × Fin 4) : mean (cube F.blockSide) (weight F.blockSide) (walk W r b) = based W r b := by unfold mean cube walk based gaugedContourAverage contourAverage; rw [Finset.sum_product]; simp only [weight,Submonoid.coe_mul,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul, mul_smul_comm,smul_mul_assoc]
def reframe (k Γ : BlockFrame.SiteGauge F) : BlockFrame.SiteGauge F
  | 0 => k 0
  | j+1 => gaugedLink k Γ j
theorem based_shift (X : BlockFrame.FieldChain F) (k Γ : BlockFrame.SiteGauge F) (hL : 0 < F.blockSide) (hj : j < F.top) (b : F.Site (j+1) × Fin 4) : based (gaugedChainFields X Γ) (reframe k Γ) b = shifted X k Γ b := by
  obtain ⟨_,hcov,_,_⟩ := gaugeCovarianceStatement_holds F j hj hL
  rw [shifted,based,based,reframe,(show gaugedContourAverage (gaugedChainFields X Γ j) (gaugedLink k Γ j) b = (Γ (j+1) b.1:Mat) * gaugedContourAverage (X j) (k (j+1)) b * ((Γ (j+1) (b.1 + unitStep (j+1) b.2))⁻¹:G) by
    unfold gaugedContourAverage gaugedChainFields; rw [hcov]
    exact GaugedMisfit.coe_conj_gaugeTransform ..),gaugedChainFields,gaugeTransform,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [Submonoid.coe_mul,mul_assoc]; rw [← mul_assoc (↑((Γ (j+1) (b.1 + unitStep (j+1) b.2))⁻¹:G):Mat),coe_inv,star_coe_mul_coe,one_mul]
def linkSquare (X W : G) := ‖(X:Mat)-W‖^2
def pathCost (W X : BlockFrame.GaugeField F j) : F.Site j → List PathStep → ℝ
  | _, [] => 0
  | x, s::l => 2 * (linkSquare (linkValue X x s) (linkValue W x s) +
      pathCost W X (x + stepDisplacement j s) l)
variable (W X : BlockFrame.FieldChain F) (r k Γ : BlockFrame.SiteGauge F)
private theorem move_path (hj : j < F.top) (x : F.Site j) (p : List PathStep) : Ray (fun t => pathHolonomy (variedFieldChain W (gaugeVariation W r X k Γ) t j) x p) (pathHolonomy (W j) x p) (pathHolonomy (gaugedChainFields X Γ j) x p) (pathCost (W j) (gaugedChainFields X Γ j) x p) := by
  induction p generalizing x with
  | nil => simp only [pathHolonomy,pathCost]; refine ⟨by simp,0,0,HasJet.const (1:Mat),by simp⟩
  | cons s p ih =>
    simp only [pathHolonomy,pathCost]; refine Ray.mul ?_ (ih _); exact if hs : s.2 = true then (by simp only [linkValue,ite_eq_left hs,variedFieldChain,ite_eq_left hj]; exact bond _ _) else (by simp only [linkValue,ite_eq_right hs,variedFieldChain,ite_eq_left hj,linkSquare,Pinned.inv_sub_inv]; exact (bond _ _).inv)
def price (b : F.Site (j+1) × Fin 4) (i : Index) := let h := gaugedLink k Γ j; let Y := gaugedChainFields X Γ
  let y := b.1 + unitStep (j+1) b.2; let d := pathCost (W j) (Y j) (refineSite b.1) (bondContour F.blockSide i.1 i.2 b.2)
  2*(2*(2*(linkSquare (h b.1) (r (j+1) b.1) + d) + linkSquare (h y) (r (j+1) y)) + linkSquare (Y (j+1) b.1 b.2) (W (j+1) b.1 b.2))
private theorem move_walk (hj : j < F.top) (htop : Γ F.top = 1) (hs : X F.top = W F.top) (b : F.Site (j+1) × Fin 4) (i : Index) : Ray (fun t => walk (variedFieldChain W (gaugeVariation W r X k Γ) t) (variedGauge r (gaugeVariation W r X k Γ) t) b i) (walk W r b i) (walk (gaugedChainFields X Γ) (reframe k Γ) b i) (price W X r k Γ b i) := by
  have hr (y : F.Site (j+1)) : Ray (fun t => variedGauge r (gaugeVariation W r X k Γ) t (j+1) y)
        (r (j+1) y) (reframe k Γ (j+1) y) (linkSquare (gaugedLink k Γ j y) (r (j+1) y)) := by rw [reframe]; exact bond _ _
  exact (((hr _).mul (move_path W X r k Γ hj _ _)).mul (hr _).inv).mul (show Ray (fun t => variedFieldChain W (gaugeVariation W r X k Γ) t (j+1) b.1 b.2) (W (j+1) b.1 b.2) (gaugedChainFields X Γ (j+1) b.1 b.2) (linkSquare (gaugedChainFields X Γ (j+1) b.1 b.2) (W (j+1) b.1 b.2)) by
    refine if h : j+1 < F.top then (by simp only [variedFieldChain,ite_eq_left h]; exact bond _ _) else ?_
    · have hj' : j = F.depth := (by have : F.top = F.depth+1 := rfl; omega); subst j; have he : gaugedChainFields X Γ F.top = W F.top := (by funext y l; simp [gaugedChainFields,gaugeTransform,htop,hs]); change gaugedChainFields X Γ (F.depth+1) = W (F.depth+1) at he; simp only [variedFieldChain,ite_eq_right h,he]
      exact ⟨le_rfl,0,0,HasJet.const _,by simp [linkSquare]⟩).inv
theorem error_le (hL : 0 < F.blockSide) (hj : j < F.top) (htop : ∀ y, Γ F.top y = 1) (hs : X F.top = W F.top) (b : F.Site (j+1) × Fin 4) : error W X r k Γ b ≤ (K * ∑ i ∈ cube F.blockSide, weight F.blockSide i * price W X r k Γ b i) * ‖(polarUnit (based W r b):Mat)-1‖ := by let U t := walk (variedFieldChain W (gaugeVariation W r X k Γ) t) (variedGauge r (gaugeVariation W r X k Γ) t) b; have h := mean_error (cube F.blockSide) (weight F.blockSide) _ U _ _ (fun _ => by unfold weight; positivity) (move_walk W X r k Γ hj (funext htop) hs b); simp only [U,avg,based_shift X k Γ hL hj] at h; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
def contourCost (b : F.Site (j+1) × Fin 4) := ∑ i ∈ cube F.blockSide, weight F.blockSide i * price W X r k Γ b i
theorem sum_error_le {a : ℝ} (ha : 0 ≤ a) {S : Finset F.Cell} {z : F.Cell} (hL : 0 < F.blockSide) (htop : ∀ y, Γ F.top y = 1) (hs : X F.top = W F.top) (hw : ∀ j < F.top, ∀ b ∈ patchFitBonds S z j, distToGroup (gaugedContourAverage (W j) (r (j+1)) b) ≤ GaugeGroup.reach/2) : a * (∑ j ∈ Finset.range F.top, ∑ b ∈ patchFitBonds S z j, error W X r k Γ b) ≤ a * K * ∑ j ∈ Finset.range F.top, Real.sqrt (∑ b ∈ patchFitBonds S z j, (contourCost W X r k Γ b)^2) * Real.sqrt (∑ b ∈ patchFitBonds S z j, ‖(bondMisfit (W j) (r (j+1)) (W (j+1)) b:Mat)-1‖^2) := by rw [mul_assoc a]; apply mul_le_mul_of_nonneg_left _ ha; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_; have h := Real.sum_mul_le_sqrt_mul_sqrt (patchFitBonds S z j) (fun b => contourCost W X r k Γ b) (fun b => ‖(bondMisfit (W j) (r (j+1)) (W (j+1)) b:Mat)-1‖); refine le_trans ?_ (mul_le_mul_of_nonneg_left h LocalVariation.K_nn); rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b hb => (error_le W X r k Γ hL (Finset.mem_range.mp hj) htop hs b).trans_eq (by have inv (q : G) : ‖((q⁻¹:G):Mat)-1‖ = ‖(q:Mat)-1‖ := (by simpa only [inv_one,Submonoid.coe_one] using Pinned.inv_sub_inv q 1); unfold contourCost; rw [based_pole W r b (hw j (Finset.mem_range.mp hj) b hb),inv,mul_assoc])
open Construction.BlockAverages (bondsOver enclosingCell IsOrthantRegular)  open Construction.BlockAverages.PatchLocality (near_patch_term)
omit [GaugeGroup] in
private theorem row {S : Finset F.Cell} {z : F.Cell} {m : ℕ} (ho : Odd F.blockSide) (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {j : ℕ} (hj : j < F.top) (f : F.Site (j+1) × Fin 4 → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ y, ∑ b ∈ bondsOver S {y} (j+1), (f b)^2 ≤ B^2) : Real.sqrt (∑ b ∈ patchFitBonds S z j, (f b)^2) ≤ 41^2*B := by
  let T := patchFitBonds S z j; let c := fun b : F.Site (j+1) × Fin 4 => enclosingCell b.1; have hcard : (T.image c).card ≤ 41^4 := BlockLines.card_le_of_cellSupDist_le z 20 _ fun _ hu => by obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu; have he := near_patch_term ho hreg hm (z:=z) (t:=.inr ⟨j,b⟩) (Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj,hb⟩)); change Construction.BlockAverages.cellSupDist (enclosingCell (baseSite b.1)) z ≤ 20 at he; rwa [Construction.BlockAverages.GaugeChangeDensity.enclosingCell_baseSite ho hj] at he
  have hf (y) (_ : y ∈ T.image c) : ∑ b ∈ T.filter (fun b => c b = y), (f b)^2 ≤ B^2 := (by refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (h y); intro b hb; obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1, Finset.mem_singleton.mpr h₂⟩); have hs := Finset.sum_le_sum hf; rw [Finset.sum_fiberwise_of_maps_to (show ∀ b ∈ T, c b ∈ T.image c from fun _ h => Finset.mem_image_of_mem _ h),Finset.sum_const,nsmul_eq_mul] at hs; refine Real.sqrt_le_iff.mpr ⟨by positivity,hs.trans ?_⟩; rw [mul_pow,← pow_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
/-- The cell estimate on the reference misfits is enough for the sum over all levels. A single fourth-power estimate on each row of bonds remains. -/ theorem sum_error_of_rows {a R A ρ : ℝ} {S : Finset F.Cell} {z : F.Cell} {m : ℕ} (ho : Odd F.blockSide) (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) (ha : 0 ≤ a) (hR : 0 ≤ R) (hA : 0 ≤ A) (hr : 0 ≤ ρ) (hr' : ρ < 1) (htop : ∀ y, Γ F.top y = 1) (hs : X F.top = W F.top) (hw : ∀ j < F.top, ∀ b ∈ patchFitBonds S z j, distToGroup (gaugedContourAverage (W j) (r (j+1)) b) ≤ GaugeGroup.reach/2) (hmis : ∀ j < F.top, ∀ y, ∑ b ∈ bondsOver S {y} (j+1), ‖(bondMisfit (W j) (r (j+1)) (W (j+1)) b:Mat)-1‖^2 ≤ (R*ρ^(F.top-1-j))^2) (hc : ∀ j < F.top, ∑ b ∈ patchFitBonds S z j, (contourCost W X r k Γ b)^2 ≤ A^2) : a * (∑ j ∈ Finset.range F.top, ∑ b ∈ patchFitBonds S z j, error W X r k Γ b) ≤ a*K*((41^2*A*R)*(1-ρ)⁻¹) := by
  refine (sum_error_le W X r k Γ ha ho.pos htop hs hw).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha LocalVariation.K_nn)); have hh := hasSum_geometric_of_lt_one hr hr'; have hu := (hh.summable.sum_le_tsum (Finset.range F.top) (fun i _ => pow_nonneg hr i)).trans_eq hh.tsum_eq; rw [← Finset.sum_range_reflect (fun i => ρ^i) F.top] at hu; refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity)); rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => (by have hi := Finset.mem_range.mp hj; have hv := row (z:=z) ho hreg hm hi (fun b => ‖(bondMisfit (W j) (r (j+1)) (W (j+1)) b:Mat)-1‖) (show 0 ≤ R*ρ^(F.top-1-j) by positivity) (hmis j hi); exact (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hA,hc j hi⟩) hv (Real.sqrt_nonneg _) hA).trans_eq (by ring))
open Construction.BlockAverages.LowCostPatch (patchCells patchFitBonds_eq patchInnerBonds_eq)  open Construction.LevelRecursion (finsetLpNorm finsetLpNorm_add_le finsetLpNorm_four_eq_sqrt_sqrt weightedScaleNorm scaleWeight)  open Construction.ComplexRemainders (bondHullSum)  open Construction.HullBounds (hullFactor weightedScaleNorm_bondHullSum_le)
def width (Q : ℝ) (b : F.Site (j+1) × Fin 4) := bondHullSum b (fun x i => FrameChange.edge W X Γ j (x,i)) + FrameChange.edge W X Γ (j+1) b + (if j+1 = F.top then Q else 0)
omit [GaugeGroup] in
private theorem charge_top {S : Finset F.Cell} {z : F.Cell} {m : ℕ} (ho : Odd F.blockSide) (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) (hj : j < F.top) {Q : ℝ} (hQ : 0 ≤ Q) : finsetLpNorm 4 (patchFitBonds S z j) (fun _ => if j+1 = F.top then Q else 0) ≤ 82*Q := by
  rw [finsetLpNorm_four_eq_sqrt_sqrt]; refine if h : j+1 = F.top then ?_ else (by simp only [ite_eq_right h,zero_pow (by decide : 4 ≠ 0),Finset.sum_const_zero,Real.sqrt_zero]; positivity)
  · have hr := row (z:=z) ho hreg hm hj (fun _ => Q^2) (by positivity : 0 ≤ 2*Q^2) (fun (y : F.Cell) => show ∑ _b ∈ bondsOver S {y} (j+1), (Q^2)^2 ≤ (2*Q^2)^2 by
      have hc : ((bondsOver S {y} (j+1)).card : ℝ) ≤ 4 := by rw [h]; simpa using BlockLines.card_bondsOver_le ho S {y} F.top
      rw [Finset.sum_const,nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring))
    simp only [← pow_mul,show (2:ℕ)*2=4 by decide] at hr; simp only [ite_eq_left h]; exact Real.sqrt_le_iff.mpr ⟨by positivity,hr.trans (by linarith only [sq_nonneg Q])⟩
theorem width_bound {a C : ℝ} {S : Finset F.Cell} {z : F.Cell} {m : ℕ} (ho : Odd F.blockSide) (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) (hC : 0 ≤ C) (hp : IsPinnedGauge a C S z W r X k Γ) (hs : X F.top = W F.top) (hj : j < F.top) : let Q := C * Real.sqrt (relativeEnergy a S z W r X k Γ); finsetLpNorm 4 (patchFitBonds S z j) (width W X Γ Q) ≤ (hullFactor F.blockSide + 83)*Q := by
  intro Q; have hQ : 0 ≤ Q := (by unfold Q; positivity); have he (l : ℕ) (hl : l ≤ F.top) : finsetLpNorm 4 (Construction.BlockAverages.innerBonds (patchCells S z) l) (FrameChange.edge W X Γ l) ≤ Q := by
    rw [finsetLpNorm_four_eq_sqrt_sqrt,Real.sqrt_le_iff,and_iff_right hQ,Real.sqrt_le_iff, and_iff_right (sq_nonneg Q),← pow_mul,show (2:ℕ)*2=4 by decide]; rcases hl.eq_or_lt with he|he
    · subst l
      suffices hz : gaugedChainFields X Γ F.top = W F.top by simpa [FrameChange.edge,hz] using (show 0 ≤ Q^4 by positivity)
      funext y i; simp [gaugedChainFields,gaugeTransform,hs,hp.1]
    · rw [← patchInnerBonds_eq ho he.le,Construction.BlockAverages.patchInnerBonds,Finset.sum_filter]; simpa only [FrameChange.edge,Pinned.relative] using! hp.2.2.1 l he
  let f := fun x i => FrameChange.edge W X Γ j (x,i); let T := patchFitBonds S z j; have ha : finsetLpNorm 4 T (fun b => bondHullSum b f) ≤ hullFactor F.blockSide * Q := (by have hx := weightedScaleNorm_bondHullSum_le (D:=patchCells S z) ho (θ:=0) (by norm_num) hj 0 4 (by decide) (g:=f) (fun _ _ => norm_nonneg _); simp only [weightedScaleNorm,scaleWeight,neg_zero,Real.rpow_zero,one_mul] at hx; unfold T; rw [patchFitBonds_eq ho hj]; exact hx.trans (mul_le_mul_of_nonneg_left (he j hj.le) (ComplexCells.hullFactor_nonneg _))); have hl : finsetLpNorm 4 T (FrameChange.edge W X Γ (j+1)) ≤ Q := (by unfold T; rw [patchFitBonds_eq ho hj]; exact he (j+1) hj); refine le_trans (finsetLpNorm_add_le (by decide : 1 ≤ 4) T (fun b => bondHullSum b f + FrameChange.edge W X Γ (j+1) b) (fun _ => if j+1 = F.top then Q else 0)) ?_; have hv := (finsetLpNorm_add_le (by decide : 1 ≤ 4) T (fun b => bondHullSum b f) (FrameChange.edge W X Γ (j+1))).trans (add_le_add ha hl); exact (add_le_add hv (charge_top ho hreg hm hj hQ)).trans_eq (by ring)
end YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.FitVariation  end  /-! First derivatives in the lower bonds and in the changes of frame between levels. A slot is one of those bonds or one of those changes of frame. -/  noncomputable section  open scoped Classical  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.Rate  open GaugeGroup Construction OneColour  open Construction.BlockAverages (BlockFrame unitStep refineSite linkValue pathHolonomy PathStep stepDisplacement)  open Construction.ComplexContours (crossedBond)
abbrev Slot (F : BlockFrame) := (Σ j, F.Site j × Fin 4) ⊕ (Σ j, F.Site (j+1))
variable [GaugeGroup] {F : BlockFrame} {j : ℕ}
def atSlot (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F) : Slot F → G
  | .inl ⟨j,x,i⟩ => W j x i
  | .inr ⟨j,y⟩ => r (j+1) y
def variation (v : Slot F → lieAlgebra) : GaugedVariation F := ⟨fun j x i => v (.inl ⟨j,x,i⟩), fun j y => v (.inr ⟨j,y⟩)⟩
def values (V : GaugedVariation F) : Slot F → lieAlgebra
  | .inl ⟨j,x,i⟩ => V.bondVariation j x i
  | .inr ⟨j,y⟩ => V.linkVariation j y
omit [GaugeGroup] in
def active : Slot F → Prop
  | .inl ⟨j,_⟩ => j < F.top
  | .inr _ => True
variable (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F)
def Motion (v : Slot F → lieAlgebra) (U : ℝ → BlockFrame.FieldChain F) (h : ℝ → BlockFrame.SiteGauge F) := ∀ e : Slot F, ∃ c : Mat, HasJet (fun t => (atSlot (U t) (h t) e:Mat)) (atSlot W r e) (if active e then (v e:Mat) * atSlot W r e else 0) c
private theorem moving (X : lieAlgebra) (g : G) : ∃ c : Mat, HasJet (fun t => ((groupExp (t • X)*g:G):Mat)) g ((X:Mat)*g) c := by have h := (hasJet_exp_smul (X:Mat)).matMul (HasJet.const (g:Mat)); simp only [one_mul,mul_zero,add_zero] at h; exact ⟨_,h⟩
theorem direct (V : GaugedVariation F) : Motion W r (values V) (variedFieldChain W V) (variedGauge r V) := by
  rintro (⟨j,x,i⟩|⟨j,y⟩)
  · by_cases hj : j < F.top
    · { rw [if_pos (show active (F:=F) (.inl ⟨j,x,i⟩) from hj)]; simp only [atSlot,values,variedFieldChain,ite_eq_left hj]; exact moving _ _ }; · { rw [if_neg (show ¬ active (F:=F) (.inl ⟨j,x,i⟩) from hj)]; simp only [atSlot,variedFieldChain,ite_eq_right hj]; exact ⟨_,HasJet.const _⟩ }
  · rw [if_pos (show active (F:=F) (.inr ⟨j,y⟩) from trivial)]; simp only [atSlot,values,variedGauge]; exact moving _ _
abbrev Observable (F : BlockFrame) := BlockFrame.FieldChain F → BlockFrame.SiteGauge F → G
def Reads (φ : Observable F) (N : (Slot F → ℝ) → ℝ) := ∃ d : (Slot F → lieAlgebra) →ₗ[ℝ] Mat, (∀ (v : Slot F → lieAlgebra) (g : Slot F → ℝ), (∀ e, ‖v e‖ ≤ g e) → ‖d v‖ ≤ N g) ∧ ∀ v U h, Motion W r v U h → ∃ c : Mat, HasJet (fun t => (φ (U t) (h t) : Mat)) (φ W r) (d v) c
theorem slot (e : Slot F) : Reads W r (fun X k => atSlot X k e) (fun g => g e) := by
  let d : (Slot F → lieAlgebra) →ₗ[ℝ] Mat := {
      toFun := fun v => if active e then (v e:Mat)*atSlot W r e else 0
      map_add' := by intro u v; split <;> simp [add_mul]
      map_smul' := by intro t u; split <;> simp }
  refine ⟨d,fun v g h => ?_,fun v U h hm => hm e⟩; exact if he : active e then (by simpa only [d,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left he,norm_mul_coe] using! h e) else (by simpa [d,he] using (norm_nonneg _).trans (h e))
variable {W r} {φ ψ : Observable F} {N M : (Slot F → ℝ) → ℝ}
theorem Reads.inv (h : Reads W r φ N) : Reads W r (fun X k => (φ X k)⁻¹) N := by obtain ⟨d,h,h'⟩ := h; exact ⟨starCLM.toLinearMap.comp d,fun v g hv => (by exact show ‖star (d v)‖ ≤ _ by rw [norm_star_mat]; exact h v g hv),fun v U p hm => (by obtain ⟨c,hc⟩ := h' v U p hm; simp only [coe_inv]; exact ⟨_,hc.star⟩)⟩
theorem Reads.mul (h : Reads W r φ N) (h' : Reads W r ψ M) : Reads W r (fun X k => φ X k * ψ X k) (fun g => N g + M g) := by
  obtain ⟨⟨d,hd,he⟩, ⟨f,hf,hi⟩⟩ := h, h'
  refine ⟨(show (Slot F → lieAlgebra) →ₗ[ℝ] Mat from {
      toFun := fun v => d v * ψ W r + (φ W r : Mat) * f v
      map_add' := by intro v w; simp only [map_add,add_mul,mul_add]; abel
      map_smul' := by intro t v; simp [smul_add] }),fun v g hv => ?_,fun v U p hm => ?_⟩
  · { change ‖d v * ψ W r + (φ W r : Mat) * f v‖ ≤ _; exact (norm_add_le _ _).trans (by rw [norm_mul_coe,norm_coe_mul]; exact add_le_add (hd v g hv) (hf v g hv)) }; · { obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := he v U p hm, hi v U p hm; exact ⟨_,ha.matMul hb⟩ }
variable (W r)
omit [GaugeGroup] in
def along (g : Slot F → ℝ) : F.Site j → List PathStep → ℝ
  | _, [] => 0
  | x, s::l => g (.inl ⟨j,crossedBond x s,s.1⟩) + along g (x + stepDisplacement j s) l
theorem path (x : F.Site j) (l : List PathStep) : Reads W r (fun X _ => pathHolonomy (X j) x l) (fun g => along g x l) := by
  induction l generalizing x with
  | nil => exact ⟨0,by simp [along],fun _ _ _ _ => ⟨_,HasJet.const (1:Mat)⟩⟩
  | cons s l ih =>
    have h := slot W r (.inl ⟨j,crossedBond x s,s.1⟩)
    suffices hi : Reads W r (fun X _ => linkValue (X j) x s) (fun g => g (.inl ⟨j,crossedBond x s,s.1⟩)) from hi.mul (ih _)
    exact if hs : s.2 = true then (by simpa only [linkValue,atSlot,crossedBond,ite_eq_left hs] using h) else (by simpa only [linkValue,atSlot,crossedBond,ite_eq_right hs] using h.inv)
end YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.Rate  end  /-! The same linear functional computes each term's rate for every motion having the prescribed initial velocities. -/  noncomputable section  open scoped Classical RealInnerProductSpace  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.Rate  open GaugeGroup Construction OneColour  open Axis (cube weight Index)  open FitVariation (walk based)  open Construction.BlockAverages (BlockFrame unitStep refineSite plaquetteHolonomy plaquetteHolonomy_eq_four_edges bondContour actionTerms innerBonds)
variable [GaugeGroup] {F : BlockFrame} {j : ℕ} (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F)
def loop (g : Slot F → ℝ) (p : F.Site 0 × Fin 4 × Fin 4) := g (.inl ⟨0,p.1,p.2.1⟩) + g (.inl ⟨0,p.1 + unitStep 0 p.2.1,p.2.2⟩) + (g (.inl ⟨0,p.1 + unitStep 0 p.2.2,p.2.1⟩) + g (.inl ⟨0,p.1,p.2.2⟩))
def crossing (g : Slot F → ℝ) (b : F.Site (j+1) × Fin 4) (i : Index) := g (.inr ⟨j,b.1⟩) + along g (refineSite b.1) (bondContour F.blockSide i.1 i.2 b.2) + g (.inr ⟨j,b.1 + unitStep (j+1) b.2⟩) + g (.inl ⟨j+1,b⟩)
theorem plaq (p : F.Site 0 × Fin 4 × Fin 4) : Reads W r (fun X _ => plaquetteHolonomy (X 0) p) (fun g => loop g p) := by rcases p with ⟨y,i,k⟩; simp only [plaquetteHolonomy_eq_four_edges,mul_assoc (_*_)]; exact ((slot W r (.inl ⟨0,y,i⟩)).mul (slot W r (.inl ⟨0,y + unitStep 0 i,k⟩))).mul ((slot W r (.inl ⟨0,y + unitStep 0 k,i⟩)).inv.mul (slot W r (.inl ⟨0,y,k⟩)).inv)
theorem leg (b : F.Site (j+1) × Fin 4) (i : Index) : Reads W r (fun X k => walk X k b i) (fun g => crossing g b i) := (((slot W r (.inr ⟨j,b.1⟩)).mul (path W r (refineSite b.1) (bondContour F.blockSide i.1 i.2 b.2))).mul (slot W r (.inr ⟨j,b.1 + unitStep (j+1) b.2⟩)).inv).mul (slot W r (.inl ⟨j+1,b⟩)).inv
def flow (g : Slot F → ℝ) (b : F.Site (j+1) × Fin 4) := ∑ i ∈ cube F.blockSide, weight F.blockSide i * crossing g b i
theorem contour (b : F.Site (j+1) × Fin 4) : ∃ d : (Slot F → lieAlgebra) →ₗ[ℝ] Mat, (∀ (v : Slot F → lieAlgebra) (g : Slot F → ℝ), (∀ e, ‖v e‖ ≤ g e) → ‖d v‖ ≤ flow g b) ∧ ∀ v U h, Motion W r v U h → ∃ c : Mat, HasJet (fun t => based (U t) (h t) b) (based W r b) (d v) c := by
  choose d hd he using leg W r b; refine ⟨∑ i ∈ cube F.blockSide, weight F.blockSide i • d i,fun v g hv => ?_,fun v U h hm => ?_⟩
  · rw [LinearMap.sum_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_); have hw : 0 ≤ weight F.blockSide i := (by unfold weight; positivity); rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hd i v g hv) hw
  · choose c hc using fun i => he i v U h hm; have hjet := HasJet.sum (cube F.blockSide) fun i _ => (hc i).smul (weight F.blockSide i); change HasJet (fun t => Axis.mean (cube F.blockSide) (weight F.blockSide) (walk (U t) (h t) b)) (Axis.mean (cube F.blockSide) (weight F.blockSide) (walk W r b)) _ _ at hjet; simp only [FitVariation.avg] at hjet; simp only [LinearMap.sum_apply,LinearMap.smul_apply]; exact ⟨_,hjet⟩
def demand (a : ℝ) (g : Slot F → ℝ) : F.ActionTerm → ℝ
  | .inl p => loop g p * ‖(plaquetteHolonomy (W 0) p:Mat)-1‖
  | .inr ⟨j,b⟩ => |a| * (flow g b * ‖(polarUnit (based W r b):Mat)-1‖)
def Form (a : ℝ) (t : F.ActionTerm) (d : (Slot F → lieAlgebra) →ₗ[ℝ] ℝ) := (∀ (v : Slot F → lieAlgebra) (g : Slot F → ℝ), (∀ e, ‖v e‖ ≤ g e) → |d v| ≤ demand W r a g t) ∧ ∀ v U h, Motion W r v U h → HasDerivAt (fun s => actionTermValue a (U s) (h s) t) (d v) 0
private theorem tangent {u : ℝ → G} {g : G} {b c : Mat} (hd : HasJet (fun t => (u t:Mat)) g b c) : HasDerivAt (fun t => 1 - GaugeGroup.re (u t:Mat)) ⟪(g:Mat)-1,b⟫ 0 := by
  suffices hz : ⟪(g:Mat),b⟫ = 0 by rw [inner_sub_left,hz,zero_sub]; exact (hd.clm reCLM).hasDerivAt.const_sub 1
  simpa only [inner_zero_left,add_zero] using (show IsLocalMax (fun t => ⟪(g:Mat),(u t:Mat)⟫) 0 by
    refine Filter.Eventually.of_forall fun t => show ⟪(g:Mat),(u t:Mat)⟫ ≤ ⟪(g:Mat),(u 0:Mat)⟫ from ?_; rw [hd.apply_zero,real_inner_self_eq_norm_sq,norm_coe]
    simpa only [norm_coe,one_mul,one_pow] using real_inner_le_norm (g:Mat) (u t:Mat)).hasDerivAt_eq_zero ((hasDerivAt_const (0 : ℝ) (g:Mat)).inner ℝ hd.hasDerivAt)
theorem forms {S : Finset F.Cell} (a : ℝ) (hw : ∀ j < F.top, ∀ b ∈ innerBonds S (j+1), distToGroup (gaugedContourAverage (W j) (r (j+1)) b) ≤ GaugeGroup.reach/2) : ∃ d : F.ActionTerm → (Slot F → lieAlgebra) →ₗ[ℝ] ℝ, ∀ t ∈ actionTerms S, Form W r a t (d t) := by
  suffices H : ∀ t ∈ actionTerms S, ∃ d, Form W r a t d by choose! d hd using H; exact ⟨d,hd⟩
  rintro (p|⟨j,b⟩) ht
  · obtain ⟨d,h,h'⟩ := plaq W r p; let m := (plaquetteHolonomy (W 0) p:Mat)-1; refine ⟨(innerSL ℝ m).toLinearMap.comp d,fun v g hv => ?_,fun v U k hm => ?_⟩
    · { change |⟪m,d v⟫| ≤ _; rw [real_inner_comm]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h v g hv) (norm_nonneg _)) }; · { obtain ⟨c,hc⟩ := h' v U k hm; exact tangent hc }
  · obtain ⟨d,h,h'⟩ := contour W r b; let m := (polarUnit (based W r b):Mat)-1; refine ⟨a • (innerSL ℝ m).toLinearMap.comp d,fun v g hv => ?_,fun v U k hm => ?_⟩
    · change |a * ⟪m,d v⟫| ≤ _; rw [abs_mul,real_inner_comm]; exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h v g hv) (norm_nonneg _))) (abs_nonneg _)
    · obtain ⟨⟨hj,hb⟩, ⟨c,hc⟩⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ht), h' v U k hm
      have hd' := FitVariation.tangent hc.hasDerivAt.differentiableAt hc.apply_zero (show distToGroup (based W r b) < GaugeGroup.reach by
        rw [FitVariation.based_distance]
        exact (hw j (Finset.mem_range.mp hj) b hb).trans_lt (half_lt_self normalizedDatum.reach_pos))
      rw [hc.deriv_zero,real_inner_comm] at hd'; simpa only [FitVariation.unshifted,actionTermValue] using! hd'.const_mul a
variable {W r} {S : Finset F.Cell} {a : ℝ} {t : F.ActionTerm} {d : (Slot F → lieAlgebra) →ₗ[ℝ] ℝ}
theorem Form.direct (hd : Form W r a t d) (V : GaugedVariation F) : firstVariation a W r V t = d (values V) := (hd.2 _ _ _ (Rate.direct W r V)).deriv
abbrev Vertex (F : BlockFrame) := Σ j, F.Site j
def src : Slot F → Vertex F
  | .inl ⟨j,x,_⟩ => ⟨j,x⟩
  | .inr ⟨j,y⟩ => ⟨j+1,y⟩
def dst : Slot F → Vertex F
  | .inl ⟨j,x,i⟩ => ⟨j,x + unitStep j i⟩
  | .inr ⟨j,y⟩ => ⟨j,refineSite y⟩
def transport (g : G) : lieAlgebra →ₗ[ℝ] lieAlgebra where
  toFun v := ⟨adjointAction g (v:Mat),adjointAction_mem_lieAlgebra g v.property⟩
  map_add' := by intro v w; ext1; simp
  map_smul' := by intro a v; ext1; simp
theorem norm_transport (g : G) (v : lieAlgebra) : ‖transport g v‖ = ‖v‖ := by change ‖adjointAction g (v:Mat)‖ = ‖(v:Mat)‖; rw [adjointAction_apply,← coe_inv,norm_mul_coe,norm_coe_mul]
def vertical (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F) (ξ : Vertex F → lieAlgebra) (e : Slot F) := ξ (src e) - transport (atSlot W r e) (ξ (dst e))
private theorem turn (g : G) (u v : lieAlgebra) : ∃ c : Mat, HasJet (fun t : ℝ => ((groupExp (t • u)*g*(groupExp (t • v))⁻¹:G):Mat)) g (((u - transport g v:lieAlgebra):Mat)*g) c := by have h := ((hasJet_exp_smul (u:Mat)).matMul (HasJet.const (g:Mat))).matMul (hasJet_exp_smul (v:Mat)).star; simp only [mul_zero,add_zero,one_mul,star_one,mul_one,star_eq_neg_of_mem_lieAlgebra v.property, mul_neg,← sub_eq_add_neg] at h; change ∃ c : Mat, HasJet _ _ (((u:Mat) - adjointAction g (v:Mat))*g) c; rw [adjointAction_apply,sub_mul,mul_assoc ((g:Mat)*_),star_coe_mul_coe,mul_one]; simp only [Submonoid.coe_mul,coe_inv]; exact ⟨_,h⟩
private def twist (ξ : Vertex F → lieAlgebra) (s : ℝ) : BlockFrame.SiteGauge F := fun j x => groupExp (s • ξ ⟨j,x⟩)
private def turned (W : BlockFrame.FieldChain F) (Γ : BlockFrame.SiteGauge F) : BlockFrame.FieldChain F := fun j => if j < F.top then gaugedChainFields W Γ j else W j
private theorem orbit (W : BlockFrame.FieldChain F) (r : BlockFrame.SiteGauge F) (ξ : Vertex F → lieAlgebra) : Motion W r (vertical W r ξ) (fun s => turned W (twist ξ s)) (fun s => FitVariation.reframe r (twist ξ s)) := by
  rintro (⟨j,x,i⟩|⟨j,y⟩)
  · by_cases hj : j < F.top
    · { rw [if_pos (show active (F:=F) (.inl ⟨j,x,i⟩) from hj)]; simp only [atSlot,turned,ite_eq_left hj]; exact turn (W j x i) (ξ ⟨j,x⟩) (ξ ⟨j,x + unitStep j i⟩) }; · { rw [if_neg (show ¬ active (F:=F) (.inl ⟨j,x,i⟩) from hj)]; simp only [atSlot,turned,ite_eq_right hj]; exact ⟨_,HasJet.const _⟩ }
  · rw [if_pos (show active (F:=F) (.inr ⟨j,y⟩) from trivial)]; exact turn (r (j+1) y) (ξ ⟨j+1,y⟩) (ξ ⟨j,refineSite y⟩)
theorem invariance (hL : 0 < F.blockSide) (ht : t ∈ actionTerms S) (W : BlockFrame.FieldChain F) (r Γ : BlockFrame.SiteGauge F) : actionTermValue a (gaugedChainFields W Γ) (FitVariation.reframe r Γ) t = actionTermValue a W r t := by
  rcases t with p|⟨j,b⟩
  · simp only [actionTermValue,gaugedChainFields,GaugeCovariance.plaquetteHolonomy_gaugeTransform, Submonoid.coe_mul,mul_assoc]; rw [re_mul_comm,mul_assoc,coe_inv,star_coe_mul_coe,mul_one]
  · have hj : j < F.top := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ht)).1; simp only [actionTermValue]; rw [← FitVariation.unshifted,FitVariation.based_shift W r Γ hL hj]
    exact congrArg (a * ·) (FitVariation.based_price W r b (Γ (j+1) b.1))
theorem Form.annihilates (hd : Form W r a t d) (hL : 0 < F.blockSide) (ht : t ∈ actionTerms S) (ξ : Vertex F → lieAlgebra) (hξ : ∀ x, ξ ⟨F.top,x⟩ = 0) : d (vertical W r ξ) = 0 := by
  have hv (s : ℝ) : actionTermValue a (turned W (twist ξ s)) (FitVariation.reframe r (twist ξ s)) t = actionTermValue a W r t := by
    refine Eq.trans ?_ (invariance hL ht W r (twist ξ s)); have he (i : ℕ) (hi : i ≤ F.top) : turned W (twist ξ s) i = gaugedChainFields W (twist ξ s) i := by rcases hi.eq_or_lt with h|h; · { subst i; have h0 : groupExp 0 = 1 := Subtype.ext (by simp [groupExp]); funext x k; simp [turned,gaugedChainFields,gaugeTransform,twist,hξ,h0] }; · { exact if_pos h }
    rcases t with p|⟨j,b⟩; · { simp only [actionTermValue,he 0 (Nat.zero_le _)] }; · { have hj : j < F.top := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ht)).1; simp only [actionTermValue,he j hj.le,he (j+1) hj] }
  have hh := hd.2 _ _ _ (orbit W r ξ); simp only [hv] at hh; exact hh.unique (hasDerivAt_const _ _)
end YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.Rate  end  /-! Every factor of a closed contour is paid for by the two-block hull of its bond. -/  section  open scoped Classical  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.FitVariation  open GaugeGroup Construction Axis  open LatticeFractionalIntegration (basisVector Lattice4)  open LatticePaths  open Construction.BlockAverages (BlockFrame siteOfCoords refineSite bondContour linkValue PathStep centredCube patchFitBonds IsOrthantRegular bondsOver baseSite patchBaseSites centredCube_origin siteOfCoords_zero)
open Construction.ComplexRemainders (bondHullSum PathBondsSatisfy le_bondHullSum_of_block bondHullSum_nonneg le_bondHullSum_of_line)  open Construction.BlockAverages.LocalQuarticNorms (twoBlockHull_split)  open Construction.ComplexContours (crossedBond)  open LocalVariation (K)  variable [GaugeGroup] {F : BlockFrame} {j : ℕ}
omit [GaugeGroup] in
private theorem hull_edge (ho : Odd F.blockSide) (hj : j < F.top) (b : F.Site (j+1) × Fin 4) (f : F.Site j → Fin 4 → ℝ) (hf : ∀ x i, 0 ≤ f x i) (v : Lattice4) (i : Fin 4) (hv : v ∈ FlatPairing.twoBlockHull F.blockSide b.2) (hu : v + basisVector i ∈ FlatPairing.twoBlockHull F.blockSide b.2) : f (refineSite b.1 + siteOfCoords j v) i ≤ bondHullSum b f := by
  rcases twoBlockHull_split ho hv with hv|hv <;> rcases twoBlockHull_split ho hu with hu|hu
  · { exact (le_bondHullSum_of_block b hf hv i hu).1 }; · { have hi : i = b.2 := (by by_contra hn; obtain ⟨ha, hb⟩ := (mem_centredCube_iff _ _).mp hv b.2, (mem_centredCube_iff _ _).mp hu b.2; simp [basisVector,Ne.symm hn] at hb; omega); subst i; simpa [BlockLines.lineBond] using le_bondHullSum_of_line b hf hv (Finset.mem_range.mpr ho.pos) }
  · obtain ⟨ha, hb⟩ := (mem_centredCube_iff _ _).mp hv b.2, (mem_centredCube_iff _ _).mp hu b.2
    by_cases h : b.2 = i <;> simp [basisVector,h] at ha hb <;> omega
  · rw [add_sub_right_comm] at hu; have h := (le_bondHullSum_of_block b hf hv i hu).2; rwa [BlockLines.refineSite_add_unitStep hj,add_assoc,← BlockAverages.siteOfCoords_add, add_sub_cancel] at h
private theorem path_cost (V U : BlockFrame.GaugeField F j) (x : F.Site j) {l : List PathStep} {t : ℝ} (h : PathBondsSatisfy (fun x i => ‖(U x i:Mat) - V x i‖ ≤ t) x l) : pathCost V U x l ≤ (4:ℝ)^l.length * t^2 := by
  induction l generalizing x with
  | nil => simp [pathCost,sq_nonneg]
  | cons st l ih =>
    have hz : 1 ≤ (4:ℝ)^l.length := one_le_pow₀ (by norm_num)
    rw [pathCost,List.length_cons,pow_succ]; linarith only [(show linkSquare (linkValue U x st) (linkValue V x st) ≤ t^2 by
      have hb := h.1; unfold linkSquare; apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      by_cases hs : st.2 = true <;> simpa [linkValue,crossedBond,hs,←star_sub,norm_star_mat] using hb),ih _ h.2,mul_le_mul_of_nonneg_right hz (sq_nonneg t)]
variable (W X : BlockFrame.FieldChain F) (r k Γ : BlockFrame.SiteGauge F)
private theorem parts (b : F.Site (j+1) × Fin 4) {Q : ℝ} (hQ : 0 ≤ Q) : let w := width W X Γ Q b
    0 ≤ w ∧ bondHullSum b (fun x i => FrameChange.edge W X Γ j (x,i)) ≤ w ∧ FrameChange.edge W X Γ (j+1) b ≤ w ∧ (if j+1 = F.top then Q else 0) ≤ w := by
  obtain ⟨h₁, h₂⟩ := bondHullSum_nonneg b (f:=fun x i => FrameChange.edge W X Γ j (x,i)) (fun _ _ => norm_nonneg _), (norm_nonneg _ : 0 ≤ FrameChange.edge W X Γ (j+1) b)
  have h₃ : 0 ≤ (if j+1 = F.top then Q else 0) := by split; exact hQ; exact le_rfl
  unfold width; exact ⟨add_nonneg (add_nonneg h₁ h₂) h₃,(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃), (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃),le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩
private theorem contour_path (ho : Odd F.blockSide) (hj : j < F.top) (b : F.Site (j+1) × Fin 4) (i : Index) (hi : i ∈ cube F.blockSide) {Q : ℝ} (hQ : 0 ≤ Q) : pathCost (W j) (gaugedChainFields X Γ j) (refineSite b.1) (bondContour F.blockSide i.1 i.2 b.2) ≤ (4:ℝ)^(5*F.blockSide) * (width W X Γ Q b)^2 := by have hm := (Finset.mem_product.mp hi).1; have h := Construction.BlockAverages.ChartCoordinates.pathBondsSatisfy_of_allAlong (Q:=fun x l => ‖(gaugedChainFields X Γ j x l:Mat) - W j x l‖ ≤ width W X Γ Q b) (refineSite b.1) (P:=fun v => v ∈ FlatPairing.twoBlockHull F.blockSide b.2) (fun v l hv hl => (hull_edge ho hj b (fun x d => FrameChange.edge W X Γ j (x,d)) (fun _ _ => norm_nonneg _) v l hv hl).trans (parts W X Γ b hQ).2.1) (bondContour_spec i.2 b.2 ho.pos hm).1; rw [siteOfCoords_zero,add_zero] at h; exact (path_cost (W j) (gaugedChainFields X Γ j) _ (t:=width W X Γ Q b) h).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (length_bondContour_le_all i.2 b.2 hm)) (sq_nonneg _))
variable {W X r k Γ} {a C : ℝ} {S : Finset F.Cell} {z : F.Cell}
private theorem leg (ho : Odd F.blockSide) (hp : IsPinnedGauge a C S z W r X k Γ) (hj : j < F.top) {x : F.Site (j+1)} (hx : baseSite x ∈ patchBaseSites S z) {w : ℝ} (hw : 0 ≤ w) (h : ∀ v i, v ∈ centredCube F.blockSide → v + basisVector i ∈ centredCube F.blockSide → FrameChange.edge W X Γ j (refineSite x + siteOfCoords j v,i) ≤ w) (hq : (if j+1 = F.top then C*Real.sqrt (relativeEnergy a S z W r X k Γ) else 0) ≤ w) : linkSquare (gaugedLink k Γ j x) (r (j+1) x) ≤ ((4*F.blockSide + 1)*w)^2 := by
  let B := balancedLinkAgainst W r (gaugedChainFields X Γ) j x; have h₀ : ‖(gaugedLink k Γ j x:Mat)-B‖ ≤ w := by rcases (show j+1 ≤ F.top from hj).eq_or_lt with he|he; · { have hd : j = F.depth := Nat.add_right_cancel he; subst j; rw [norm_sub_rev,← Pinned.relative]; exact (hp.2.2.2 x hx).trans (by simpa [he] using hq) }; · { rw [hp.2.1 j he x hx]; simpa [B] using hw }
  unfold linkSquare
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub _ (B:Mat) _).trans ((add_le_add h₀ (show ‖(B:Mat)-r (j+1) x‖ ≤ 4*F.blockSide*w by
    unfold B balancedLinkAgainst; rw [Submonoid.coe_mul,← mul_sub_one,norm_coe_mul]
    exact FrameChange.rotation_cost W X Γ ho x hw h)).trans_eq (by ring))) 2
noncomputable def lengthCost (L : ℕ) : ℝ := 12*(4*(L:ℝ)+1)^2 + 8*4^(5*L) + 2
theorem contour_bound (ho : Odd F.blockSide) (hC : 0 ≤ C) (hp : IsPinnedGauge a C S z W r X k Γ) (hj : j < F.top) (b : F.Site (j+1) × Fin 4) (hb : b ∈ patchFitBonds S z j) : contourCost W X r k Γ b ≤ lengthCost F.blockSide * (width W X Γ (C*Real.sqrt (relativeEnergy a S z W r X k Γ)) b)^2 := by
  let Q := C*Real.sqrt (relativeEnergy a S z W r X k Γ); let w := width W X Γ Q b; have hQ : 0 ≤ Q := (by unfold Q; positivity); have h := parts W X Γ b hQ; have ends := (Finset.mem_filter.mp hb).2 0 (centredCube_origin (pow_pos ho.pos _)); simp only [siteOfCoords_zero,add_zero] at ends; have hl (v) (i) (hv : v ∈ centredCube F.blockSide) (hi : v + basisVector i ∈ centredCube F.blockSide) := le_bondHullSum_of_block b (f:=fun x d => FrameChange.edge W X Γ j (x,d)) (fun _ _ => norm_nonneg _) hv i hi; have h₁ := leg ho hp hj ends.1 h.1 (fun v i hv hi => (hl v i hv hi).1.trans h.2.1) h.2.2.2; have h₂ := leg ho hp hj ends.2 h.1 (fun v i hv hi => (hl v i hv hi).2.trans h.2.1) h.2.2.2; have h₃ : linkSquare (gaugedChainFields X Γ (j+1) b.1 b.2) (W (j+1) b.1 b.2) ≤ w^2 := pow_le_pow_left₀ (norm_nonneg _) h.2.2.1 2; have hc (i : Index) (hi : i ∈ cube F.blockSide) : price W X r k Γ b i ≤ lengthCost F.blockSide*w^2 := (by unfold price lengthCost; dsimp only; linarith only [h₁,h₂,h₃,(contour_path W X Γ ho hj b i hi hQ)]); refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (show 0 ≤ weight F.blockSide i by unfold weight; positivity)).trans_eq ?_; rw [← Finset.sum_mul, Axis.total ho,one_mul]
variable (W X r k Γ)
private theorem cost_nn (b : F.Site (j+1) × Fin 4) : 0 ≤ contourCost W X r k Γ b := by
  have h (U V : BlockFrame.GaugeField F j) (x : F.Site j)
      (l : List Construction.BlockAverages.PathStep) : 0 ≤ pathCost U V x l := by
    induction l generalizing x with
    | nil => simp [pathCost]
    | cons s p ih => rw [pathCost]; exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (ih _))
  refine Finset.sum_nonneg fun i _ => mul_nonneg (by unfold weight; positivity) ?_; dsimp [price,linkSquare]; exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (h _ _ _ _))) (sq_nonneg _))) (sq_nonneg _))
noncomputable def errorConstant (a C R ρ : ℝ) (L : ℕ) := a*K*41^2*lengthCost L*(Construction.HullBounds.hullFactor L+83)^2*C^2*R*(1-ρ)⁻¹
theorem residual {a R C s ρ : ℝ} {S : Finset F.Cell} {z : F.Cell} {m : ℕ} (ho : Odd F.blockSide) (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) (ha : 0 ≤ a) (hR : 0 ≤ R) (hC : 0 ≤ C) (hs₀ : 0 ≤ s) (hr : 0 ≤ ρ) (hr' : ρ < 1) (hp : IsPinnedGauge a C S z W r X k Γ) (hs : X F.top = W F.top) (hw : ∀ j < F.top, ∀ b ∈ patchFitBonds S z j, distToGroup (gaugedContourAverage (W j) (r (j+1)) b) ≤ GaugeGroup.reach/2) (hmis : ∀ j < F.top, ∀ y, ∑ b ∈ bondsOver S {y} (j+1), ‖(bondMisfit (W j) (r (j+1)) (W (j+1)) b:Mat)-1‖^2 ≤ (R*s*ρ^(F.top-1-j))^2) : a * (∑ j ∈ Finset.range F.top, ∑ b ∈ patchFitBonds S z j, error W X r k Γ b) ≤ errorConstant a C R ρ F.blockSide*s*relativeEnergy a S z W r X k Γ := by
  let D := relativeEnergy a S z W r X k Γ; have hd : 0 ≤ D := Pinned.relative_nonnegative ha z k _; let Q := C * Real.sqrt D; let T := (Construction.HullBounds.hullFactor F.blockSide + 83) * Q; have hB : 0 ≤ lengthCost F.blockSide := (by unfold lengthCost; positivity); refine le_trans (sum_error_of_rows W X r k Γ ho hreg hm ha (mul_nonneg hR hs₀) (mul_nonneg hB (sq_nonneg T)) hr hr' hp.1 hs hw hmis ?_) ?_
  · { intro j hj; have hl := width_bound W X r k Γ ho hreg hm hC hp hs hj; change _ ≤ T at hl; rw [Construction.LevelRecursion.finsetLpNorm_four_eq_sqrt_sqrt,Real.sqrt_le_iff,Real.sqrt_le_iff] at hl; refine le_trans (Finset.sum_le_sum fun b hb => pow_le_pow_left₀ (cost_nn W X r k Γ b) (contour_bound ho hC hp hj b hb) 2) ?_; simp only [mul_pow,←Finset.mul_sum,←pow_mul,show (2:ℕ)*2=4 by decide]; exact mul_le_mul_of_nonneg_left (show ∑ b ∈ patchFitBonds S z j, (width W X Γ Q b)^4 ≤ T^4 by simpa only [←pow_mul,show (2:ℕ)*2=4 by decide] using hl.2.2) (sq_nonneg _) }; · { dsimp [T,Q,errorConstant]; rw [mul_pow (_ + 83),mul_pow C,Real.sq_sqrt hd]; unfold D; exact le_of_eq (by ring) }
end YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.FitVariation  /-! Comparing framings on intersecting patches. In the interior, each marked action term can be moved to every framing charged by its partition of unity. -/  namespace YangMills.GaugeGroups.ColdChainAtEveryLevel.BlockAverages.PatchLocality  open Construction  open Construction.BlockAverages (BlockFrame actionTerms patchActionTerms actionTermSite cellPartition enclosingCell cellSupDist IsOrthantRegular IsAdmissibleAmbient patchBaseSites baseSite)  open Construction.BlockAverages.PatchLocality
variable {F : BlockFrame} {S : Finset F.Cell} {K : ℝ}
private theorem density_remainder (hamb : IsAdmissibleAmbient F) (ho : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {z y : F.Cell} (hy : y ∈ S) (f g : F.ActionTerm → ℝ) (hK : 0 ≤ K) (he : ∀ c ∈ S, baseSite c ∈ patchBaseSites S z → baseSite c ∈ patchBaseSites S y → ∃ e : F.ActionTerm → ℝ, (∀ t ∈ patchActionTerms S z ∩ patchActionTerms S y, enclosingCell (actionTermSite t) = c → f t ≤ 3 * g t + e t) ∧ (∀ t, 0 ≤ e t) ∧ ∑ t ∈ (patchActionTerms S z ∩ patchActionTerms S y).filter (fun t => enclosingCell (actionTermSite t) = c), e t ≤ K) : ∑ t ∈ patchActionTerms S z, cellPartition S (actionTermSite t) y * (f t - 3 * g t) ≤ 41^4 * K := by
  let T := patchActionTerms S z ∩ patchActionTerms S y; let c : F.ActionTerm → F.Cell := fun t => enclosingCell (actionTermSite t)
  have hmaps : ∀ t ∈ T, c t ∈ S := fun t ht => BlockLines.enclosingCell_mem ho
    (actionTermSite_mem_sitesOfCells ho (patchActionTerms_subset (Finset.mem_inter.mp ht).1))
  have hcard : (T.image c).card ≤ 41^4 := BlockLines.card_le_of_cellSupDist_le z 20 _ fun _ hu => by obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu; exact near_patch_term ho hreg hm (Finset.mem_inter.mp ht).1
  let w := fun t => cellPartition S (actionTermSite t) y * (f t - 3 * g t)
  have hsame : ∑ t ∈ T, w t = ∑ t ∈ patchActionTerms S z, w t := Finset.sum_subset Finset.inter_subset_left (by
    intro t ht hnt
    suffices hz : cellPartition S (actionTermSite t) y = 0 from (congrArg (fun x => x * (f t - 3 * g t)) hz).trans (zero_mul _)
    by_contra hn
    exact hnt (Finset.mem_inter.mpr ⟨ht,mem_patch_of_partition hamb ho (patchActionTerms_subset ht) hn⟩))
  change ∑ t ∈ patchActionTerms S z, w t ≤ _; rw [← hsame,← Finset.sum_fiberwise_of_maps_to (show ∀ t ∈ T, c t ∈ T.image c from fun t ht => Finset.mem_image_of_mem _ ht)]; refine le_trans (b := ∑ _u ∈ T.image c, K) (Finset.sum_le_sum fun u hu => ?_) ?_
  · { obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu; obtain ⟨hz,hy'⟩ := Finset.mem_inter.mp hv; obtain ⟨e,hfg,he0,hs⟩ := he _ (hmaps v hv) (cell_of_patch_site ho (actionTermSite_mem_patchBaseSites ho hz)) (cell_of_patch_site ho (actionTermSite_mem_patchBaseSites ho hy')); refine le_trans (Finset.sum_le_sum fun t ht => ?_) hs; obtain ⟨ht',hc⟩ := Finset.mem_filter.mp ht; exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hfg t ht' hc)) (cellPartition_nonneg _ _)).trans (mul_le_of_le_one_left (he0 t) (cellPartition_le_one _ hy)) }; · { rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK }
private theorem local_density (hamb : IsAdmissibleAmbient F) (ho : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {A : Finset F.Cell} (hA : A ⊆ S) {z : F.Cell} (hnear : ∀ y ∈ S, cellSupDist z y ≤ 21 → y ∈ A) (d : F.Cell → F.ActionTerm → ℝ) (D : F.Cell → ℝ) (hpair : ∀ y ∈ A, cellSupDist z y ≤ 21 → ∑ t ∈ patchActionTerms S z, cellPartition S (actionTermSite t) y * (d z t - 3 * d y t) ≤ 41^4 * (K * (D z + D y))) : ∑ t ∈ patchActionTerms S z, d z t ≤ 3 * ∑ t ∈ patchActionTerms S z, ∑ y ∈ A, cellPartition S (actionTermSite t) y * d y t + 41^4 * K * ∑ y ∈ A.filter (fun y => cellSupDist z y ≤ 21), (D z + D y) := by
  let N := A.filter (fun y => cellSupDist z y ≤ 21); let w := fun t => cellPartition S (actionTermSite t); have hN : N ⊆ A := Finset.filter_subset _ _
  rw [Finset.sum_congr rfl (show ∀ t ∈ patchActionTerms S z, d z t = 3 * ∑ y ∈ A, w t y * d y t + ∑ y ∈ N, w t y * (d z t - 3 * d y t) by
    intro t ht; have hzero : ∀ y ∈ S, y ∉ N → w t y = 0 := fun y hy hny => by by_contra hn; have h₁ := GaugeRemainderBounds.cellSupDist_le_one_of_cellPartition_ne_zero ho hn; have hd : cellSupDist z y ≤ 21 := (cellSupDist_triangle _ _ _).trans (Nat.add_le_add ((cellSupDist_comm _ _).trans_le (near_patch_term ho hreg hm ht)) h₁); exact hny (Finset.mem_filter.mpr ⟨hnear y hy hd,hd⟩)
    have hsum : ∑ y ∈ N, w t y = 1 := (Finset.sum_subset (hN.trans hA) hzero).trans (sum_cellPartition hamb ho (actionTermSite_mem_sitesOfCells ho (patchActionTerms_subset ht))); have htrim : ∑ y ∈ N, w t y * d y t = ∑ y ∈ A, w t y * d y t := Finset.sum_subset hN fun y hy hny => by rw [hzero y (hA hy) hny,zero_mul]
    rw [← htrim,Finset.mul_sum,← Finset.sum_add_distrib]
    calc d z t = ∑ y ∈ N, w t y * d z t := by rw [← Finset.sum_mul,hsum,one_mul]
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring),Finset.sum_add_distrib,← Finset.mul_sum]; refine add_le_add le_rfl ?_
  rw [Finset.sum_comm,Finset.mul_sum]; exact Finset.sum_le_sum fun y hy => by rw [mul_assoc]; exact hpair y (hN hy) (Finset.mem_filter.mp hy).2
variable [GaugeGroup]
private theorem boundary_count {a ε : ℝ} (X : BlockFrame.FieldChain F) (k : BlockFrame.SiteGauge F) : let A := cellsClearOfHighEnergy a ε S X k; let I := A.filter fun z => ∀ y ∈ S, cellSupDist z y ≤ 21 → y ∈ A
    (A \ I).card ≤ (highEnergyCells a ε S X k).card * 123^4 := by
  intro A I
  refine (Finset.card_le_card (show A \ I ⊆ (highEnergyCells a ε S X k).biUnion (fun b => S.filter (fun z => cellSupDist z b ≤ 61)) by
    intro z hz
    obtain ⟨hzA,hzI⟩ := Finset.mem_sdiff.mp hz
    have h : ¬ ∀ y ∈ S, cellSupDist z y ≤ 21 → y ∈ A := fun h => hzI (Finset.mem_filter.mpr ⟨hzA,h⟩)
    push Not at h
    obtain ⟨y,hyS,hd,hyA⟩ := h
    have hb : ¬ ∀ b ∈ S, ε^2 < patchAction a S b X k → 40 < cellSupDist y b := fun h => hyA (Finset.mem_filter.mpr ⟨hyS,h⟩)
    push Not at hb
    obtain ⟨b,hbS,hbb,hdb⟩ := hb
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS,hbb⟩,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzA).1, (cellSupDist_triangle z y b).trans (Nat.add_le_add hd hdb)⟩⟩)).trans (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_)
  exact BlockLines.card_le_of_cellSupDist_le b 61 _ (fun _ hc => (Finset.mem_filter.mp hc).2)
omit [GaugeGroup] in
private theorem sum_near_pairs {A I : Finset F.Cell} (hI : I ⊆ A) (D : F.Cell → ℝ) (hD : ∀ z, 0 ≤ D z) : ∑ z ∈ I, ∑ y ∈ A.filter (fun y => cellSupDist z y ≤ 21), (D z + D y) ≤ 2 * (43^4 * ∑ z ∈ A, D z) := by let N (z) := A.filter (fun y => cellSupDist z y ≤ 21); have h₁ (z) (_ : z ∈ I) : ∑ _y ∈ N z, D z ≤ 43^4 * D z := (by have h : (N z).card ≤ 43^4 := BlockLines.card_le_of_cellSupDist_le z 21 _ fun _ hy => (cellSupDist_comm _ _).trans_le (Finset.mem_filter.mp hy).2; rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hD _)); have h₂ := LumpContours.BlockLevels.sum_sum_le_mul_sum_of_card_le I N A D hD (43^4) (fun _ _ => Finset.filter_subset _ _) (fun y _ => BlockLines.card_le_of_cellSupDist_le y 21 _ fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2); simp only [Finset.sum_add_distrib]; rw [two_mul]; refine add_le_add ((Finset.sum_le_sum h₁).trans ?_) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h₂); rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => hD _)) (by positivity)
/-- Summing the two-framing comparison removes the partition weights. The only uncompared cells are within 61 of a high-energy cell. -/
theorem density_sum (hamb : IsAdmissibleAmbient F) (ho : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hK : 0 ≤ K) (hsmall : 41^4 * K * 43^4 ≤ 1/4) (X W : BlockFrame.FieldChain F) (k r : BlockFrame.SiteGauge F) (Γ : F.Cell → BlockFrame.SiteGauge F) (ε : ℝ) : let A := cellsClearOfHighEnergy a ε S X k; let D (z) := relativeEnergy a S z W r X k (Γ z); let d (z) := relativeEnergyDensity a W r X k (Γ z)
    (∀ z ∈ A, D z ≤ M) → (∀ z ∈ A, ∀ y ∈ A, cellSupDist z y ≤ 40 → ∀ c ∈ S, baseSite c ∈ patchBaseSites S z → baseSite c ∈ patchBaseSites S y → ∃ e : F.ActionTerm → ℝ, (∀ t ∈ patchActionTerms S z ∩ patchActionTerms S y, enclosingCell (actionTermSite t) = c → d z t ≤ 3 * d y t + e t) ∧ (∀ t, 0 ≤ e t) ∧ ∑ t ∈ (patchActionTerms S z ∩ patchActionTerms S y).filter (fun t => enclosingCell (actionTermSite t) = c), e t ≤ K * (D z + D y)) → ∑ z ∈ A, D z ≤ 3 * (41^4 * ∑ z ∈ A, ∑ t ∈ actionTerms S, cellPartition S (actionTermSite t) z * d z t) + (∑ z ∈ A, D z)/2 + 123^4 * M * (highEnergyCells a ε S X k).card := by
  intro A D d hcap hpair; let I := A.filter fun z => ∀ y ∈ S, cellSupDist z y ≤ 21 → y ∈ A; let g := fun t => ∑ z ∈ A, cellPartition S (actionTermSite t) z * d z t; obtain ⟨hA, hI⟩ := (Finset.filter_subset _ _ : A ⊆ S), (Finset.filter_subset _ _ : I ⊆ A); have hd (z t) : 0 ≤ d z t := relativeEnergyDensity_nonneg ha _ _ _ _ _ _; have hD (z) : 0 ≤ D z := (by unfold D; rw [relativeEnergy_eq_sum]; exact Finset.sum_nonneg fun t _ => hd z t); have hz (z) (hz : z ∈ I) : D z ≤ 3 * ∑ t ∈ patchActionTerms S z, g t + 41^4 * K * ∑ y ∈ A.filter (fun y => cellSupDist z y ≤ 21), (D z + D y) := by
    change relativeEnergy a S z W r X k (Γ z) ≤ _; rw [relativeEnergy_eq_sum]
    exact local_density hamb ho hreg hm hA (Finset.mem_filter.mp hz).2 d D fun y hy hzy =>
      density_remainder hamb ho hreg hm (hA hy) _ _ (mul_nonneg hK (add_nonneg (hD _) (hD _))) (hpair z (hI hz) y hy (hzy.trans (by decide)))
  have hG := LumpContours.BlockLevels.sum_sum_le_mul_sum_of_card_le I (patchActionTerms S) (actionTerms S) g (fun t => Finset.sum_nonneg fun z _ => mul_nonneg (cellPartition_nonneg _ _) (hd z t)) (41^4) (fun _ _ => patchActionTerms_subset) (fun t _ => patch_term_count ho hreg hm I t); simp only [Nat.cast_pow,Nat.cast_ofNat] at hG; have hN := mul_le_mul_of_nonneg_left (sum_near_pairs hI D hD) (show 0 ≤ 41^4*K by positivity); have hS := mul_le_mul_of_nonneg_right hsmall (Finset.sum_nonneg (s := A) (f := D) fun _ _ => hD _)
  have hb : ((A \ I).card : ℝ) ≤ (highEnergyCells a ε S X k).card * (123:ℝ)^4 := by exact_mod_cast boundary_count (a := a) (ε := ε) (S := S) X k
  have hb' := Finset.sum_le_sum (s := A \ I) (fun z hz => hcap z (Finset.mem_sdiff.mp hz).1)
  rw [Finset.sum_const,nsmul_eq_mul] at hb'; have hout := hb'.trans (mul_le_mul_of_nonneg_right hb hM); have hi := Finset.sum_le_sum hz; rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hi; rw [Finset.sum_comm (s := A) (t := actionTerms S)]; change ∑ z ∈ A, D z ≤ 3 * (41^4 * ∑ t ∈ actionTerms S, g t) + _ + _
  linarith only [hi,hG,hN,hS,hout,(show (∑ z ∈ A \ I, D z) + (∑ z ∈ I, D z) = ∑ z ∈ A, D z from Finset.sum_sdiff hI)]
