import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
import YangMills.Polymers.Chains.DeletingCells
import YangMills.Polymers.Defects.CellsPutBackProof
import YangMills.Polymers.Defects.CurvatureBelowTheElementsAtItsCornersProof
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages.ColdInduction
open ColdFieldSecondVariation
variable {L : ℕ} {a t r ρ κ : ℝ}
lemma vertex_of_regular {F : BlockFrame} {S : Finset F.Cell} (h : IsOrthantRegular S 1024) : Vertex S :=
  Trimming.vertex_step S S h (Finset.Subset.refl _) (fun _ _ _ hy _ => hy)

def Restricted (a t r : ℝ) (S : Finset F.Cell) : Prop := ∀ X : F.FieldChain, Safe (t/8) r S F.top X →
    IsCold S F.top (16*t) (X F.top) → Stationary a S F.top X → IsLeast a t r S F.top X
def Prior (L n : ℕ) (a t r : ℝ) : Prop := ∀ (G : BlockFrame) (T : Finset G.Cell), G.blockSide =
    L → IsAdmissibleAmbient G → IsOrthantRegular T 1024 → G.depth < n → Restricted a t r T
def FloorWhen (L : ℕ) (a t r ρ κ : ℝ) : Prop :=
  ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → Vertex S →
    Prior L F.depth a t r → ∀ V : F.GaugeField F.top, IsCold S F.top (16*t) V → Floor a t r ρ κ S V
theorem leastDepth (hodd : Odd L) (hL : 8192 ≤ L) (ht : 0 < t) (S : Finset F.Cell)
    (hFL : F.blockSide = L) (hamb : IsAdmissibleAmbient F) (hv : Vertex S) (ih : Prior L F.depth a t r)
    (X : F.FieldChain) (hX : Safe (t/8) r S F.top X) (hs : Stationary a S F.top X) : IsLeast a t r S F.depth X := by
    obtain ⟨l,n,side⟩ := F; change l = L at hFL; subst l
    cases n with
    | zero => exact IsLeast_zero (a := a) t r S X
    | succ n =>
      apply least_of_below hodd; have hj : n+1 < (frameAbove L n side).top := Nat.lt_succ_self _
      refine ih (frameBelow L n side) (cellsBelow S) rfl (isAdmissibleAmbient_below hodd.pos hamb)
        (regularBelow hodd hL S hv) (Nat.lt_succ_self n) (chainBelow X)
        ((safe_below hodd le_rfl).mp (hX.weaken le_rfl hj.le)) ?_ (stationary_below hodd hs.prefix)
      rw [chainBelow_apply _ le_rfl]
      exact isCold_below hodd S (fun p hp => ((hX _ hj).1 p hp).trans_le (by linarith))
theorem restricted (hodd : Odd L) (hL : 8192 ≤ L) (ht : 0 < t) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4) (ht' : 1000 * ρ ^ 2 ≤ t)
    (hκ : 0 < κ) (hcoord : ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    ∀ V : F.GaugeField F.top, Coordinates t r ρ S V) (hf : FloorWhen L a t r ρ κ) : ∀ (F : BlockFrame)
    (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → Vertex S → Restricted a t r S := by
  have step (G : BlockFrame) (T : Finset G.Cell) (he : G.blockSide = L) (hamb : IsAdmissibleAmbient G)
      (hv : Vertex T) (ih : Prior L G.depth a t r) : Restricted a t r T := by
    exact @fun X hX hc hs => leastStep (he.symm ▸ hodd) ht hρ hρ' ht' hκ T X hX hs
      (hcoord G T he hamb _) (hf G T he hamb hv ih _ hc) (leastDepth hodd hL ht T he hamb hv ih X hX hs)
  have prior (n : ℕ) : Prior L n a t r := by
    induction n with
    | zero => exact fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro G T he hamb hr h; apply step G T he hamb (vertex_of_regular hr)
      exact fun H U hH ha hu hlt => ih H U hH ha hu (hlt.trans_le (Nat.le_of_lt_succ h))
  exact fun G T he hamb hv => step G T he hamb hv (prior G.depth)
end YangMills.Construction.BlockAverages.ColdInduction

namespace YangMills.Construction.BlockAverages.ColdTopSecondVariation
open ColdInduction
def VariationBounds (a t r ca C : ℝ) (S : Finset F.Cell) {j : ℕ} (V : F.GaugeField j) : Prop :=
  ∀ v : F.Site j → Fin 4 → imaginaryQuaternions, (∀ b, b ∉ innerBonds S j → v b.1 b.2 = 0) →
    ca * ∑ p ∈ innerPlaquettes S j, ‖variationCurl V v p‖ ^ 2 - C * t * ∑ b ∈ innerBonds S j, ‖v b.1 b.2‖ ^ 2 ≤
      deriv (deriv fun τ : ℝ => value a t r S j (expRotatedField (fun x i => τ • v x i) V)) 0 ∧
    |deriv (fun τ : ℝ => value a t r S j (expRotatedField (fun x i => τ • v x i) V)) 0| ≤
      C * t * ∑ b ∈ innerBonds S j, ‖v b.1 b.2‖

def Apex (a t r ca C : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  IsBondAnalyticAt (value a t r S F.top) V ∧ VariationBounds a t r ca C S V

def ApexValue (a t r θ del Ca CL : ℝ) (S : Finset F.Cell) : Prop := ∀ (s : ℝ) (V : F.GaugeField F.top)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions), 0 < s → s ≤ 2*t → IsCold S F.top s V →
    (∀ y i, ‖v y i‖ ≤ s) → ∀ U : ChainChart F, IsCriticalChainOverTop a θ del Ca CL s S V (rotatedField v V) U →
    value a t r S F.top (rotatedField v V) = chartAction a S (referenceFieldChain S V) U (rotatedField v V)

def ApexStatement : Prop := ∀ a : ℝ, 0 < a → ∃ ca θ del Ca : ℝ, 0 < ca ∧ 0 < θ ∧ θ ≤ 1/8 ∧ 0 < del ∧ del ≤ 1/8 ∧ 0 <
    Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ CL C σ₀ : ℝ, 0 < CL ∧ 0 < C ∧ 0 < σ₀ ∧ ∀ (t r : ℝ), 0 < t → t ≤ σ₀ →
    OnRegularBlockFrames L fun F _ S => ApexValue a t r θ del Ca CL S → ∀ V, IsCold S F.top t V → Apex a t r ca C S V

end YangMills.Construction.BlockAverages.ColdTopSecondVariation
namespace YangMills.Construction.BlockAverages.ColdFieldSecondVariation
open ColdInduction ColdTopSecondVariation
def PreviousValues (L n : ℕ) (a t r θ del Ca CL : ℝ) : Prop := ∀ (F : BlockFrame) (S : Finset F.Cell),
    F.blockSide = L → IsAdmissibleAmbient F → IsOrthantRegular S 1024 → F.depth < n → ApexValue a t r θ del Ca CL S

def FieldStatement : Prop := ∀ a : ℝ, 0 < a → ∃ ca θ del Ca : ℝ, 0 < ca ∧ 0 < θ ∧ θ ≤ 1/8 ∧ 0 < del ∧ del ≤
    1/8 ∧ 0 < Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ CL C σ₀ : ℝ, 0 < CL ∧ 0 < C ∧ 0 < σ₀ ∧ ∀ (σ r : ℝ),
    0 < σ → σ ≤ σ₀ → ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    Vertex S → PreviousValues L F.depth a σ r θ del Ca CL → ∀ W : F.GaugeField F.depth,
    IsCold S F.depth σ W → AnalyticOnBondSets (value a σ r S F.depth) W ∧ VariationBounds a σ r ca C S W

def PriorFloor : Prop := ∀ a : ℝ, 0 < a → ∃ θ del Ca : ℝ, 0 < θ ∧ θ ≤ 1/8 ∧ 0 < del ∧ del ≤ 1/8 ∧ 0 < Ca ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ CL κ σ₀ : ℝ, 0 < CL ∧ 0 < κ ∧ 0 < σ₀ ∧ ∀ (t r ρ : ℝ), 0 < t →
    16 * t ≤ σ₀ → ρ ≤ σ₀ → ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    Vertex S → PreviousValues L F.depth a t r θ del Ca CL → ∀ V, IsCold S F.top (16*t) V → Floor a t r ρ κ S V

end YangMills.Construction.BlockAverages.ColdFieldSecondVariation
namespace YangMills.Construction.BlockAverages.ColdInduction
open SmallChartBounds BlockLines BlockWeights PlaquetteExpansion SplitCriticalPointBounds
theorem criticalFit {a θ δ Ca CL s : ℝ} {S : Finset F.Cell} {V V' : F.GaugeField F.top} {U : ChainChart F}
    (hodd : Odd F.blockSide) (hC : 0 < CL) (hs : 0 < s) (hU : IsCriticalChainOverTop a θ δ Ca CL s S V V' U)
    (j : ℕ) (hj : j < F.top) (b : F.Site (j+1) × Fin 4) (hb : b ∈ innerBonds S (j+1)) :
    gaugedBlockFit (chartChain (referenceFieldChain S V) U V' j) (chartGauge (referenceFieldChain S V) U (j+1))
    (chartChain (referenceFieldChain S V) U V' (j+1)) b < (CL*s)^2 := by
  let R := referenceFieldChain S V
  have he : gaugedBlockFit (chartChain R U V' j) (chartGauge R U (j+1)) (chartChain R U V' (j+1)) b ≤
    normSubOne (chartBondMisfit R U V' j b) ^ 2 / 2 := CriticalShare.norm_sub_re_mul_inv_le _
    (CriticalShare.norm_gaugedContourAverage_le hodd (chartChain R U V' j) (chartGauge R U (j+1)) b) _
  exact he.trans_lt ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hU.bounds.misfit_le j hj b hb) 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_lt (half_lt_self (by positivity)))
open GaugedCriticality in
theorem criticalSafe (hWG : weightedLevelGapsStatement) (hB : referenceBoundsStatement) :
    ∀ a θ δ Ca : ℝ, 0 < a → 0 < θ → θ ≤ 1/8 → 0 < δ → δ ≤ 1/8 → 0 < Ca →
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ CL : ℝ, 0 < CL → ∃ σ : ℝ, 0 < σ ∧
      OnColdTopFields L σ fun F _ S s V => ∀ (W : F.GaugeField F.top) (U : ChainChart F),
        IsCriticalChainOverTop a θ δ Ca CL s S V W U → ∃ Γ : F.SiteGauge, Γ F.top = (fun _ => 1) ∧
          (∀ j, j < F.top → ∀ z, Γ j (refineSite z) = Γ (j+1) z * chartGauge (referenceFieldChain S V) U (j+1) z) ∧
          Safe (s/32) (CL*s) S F.top (gaugedChainFields (chartChain (referenceFieldChain S V) U W) Γ) ∧
          Stationary a S F.top (gaugedChainFields (chartChain (referenceFieldChain S V) U W) Γ) := by
  intro a θ δ Ca ha hθ hθ8 hδ hδ8 hCa
  obtain ⟨Lr, hR⟩ := smallChartIsRegular hB (LevelGaps.levelGapNearCell_holds hB)
  obtain ⟨D, c, L₁, hD, hc, hBd⟩ := hB
  obtain ⟨C, hC, L₂, hWG⟩ := hWG θ δ hθ hθ8 hδ hδ8
  obtain ⟨L₃,hA⟩ := exists_blockSide_large (show 0 < 4*D by positivity) (show 0 < 8*C*Ca by positivity) hθ
  refine ⟨L₁+L₂+L₃+Lr, fun L hodd hge CL hCL => ?_⟩
  obtain ⟨g,hg,hreg⟩ := hR L hodd (by omega) δ hδ hδ8
  obtain ⟨d,hd,hW⟩ := hWG L hodd (by omega); obtain ⟨hL1,hD',hC'⟩ := hA L (by omega)
  have he := logRadius_pos
  let σ := min (min c (min d g)) (min (min d g / Ca) (logRadius / (2 * Ca)))
  refine ⟨σ,by unfold σ; positivity,?_⟩
  intro F m S hFL hamb hm hregS s V hs hsσ hcold W U hU
  subst L; simp only [σ, le_min_iff] at hsσ
  obtain ⟨⟨hsc,hsd,hsg⟩,hCa',he'⟩ := hsσ; obtain ⟨hCaD,hCaG⟩ := le_min_iff.mp ((le_div_iff₀' hCa).mp hCa')
  have hsmall : Ca * s < logRadius := by rw [le_div_iff₀ (by positivity)] at he'; linarith
  let R := referenceFieldChain S V
  obtain ⟨-,hpl,-⟩ := hBd F m S hodd (by omega) hamb hm hregS s V hs hsc hcold
  obtain ⟨hreg, hleg⟩ := hreg F m S rfl hamb hm hregS s V hs hsg hcold U
    ((WeightedChartBound.sup_le hU.weighted).trans hCaG)
  have hA : CriticalSetting a S R U W := by
    refine ⟨hodd, hreg, hU.critical, @fun b hb => ?_, @fun j hj b hb => ?_, hleg⟩
    · exact ((GaugedCriticality.norm_fine_le (R := R) hodd U δ 0 hb).trans
        (hU.weighted 0 (enclosingCell b.1) 0 (Or.inr rfl))).trans_lt hsmall
    · exact ((GaugedCriticality.norm_coarse_le (R := R) hodd U δ 0 hj hb).trans
        (hU.weighted 0 (enclosingCell b.1) 0 (Or.inr rfl))).trans_lt hsmall
  obtain ⟨Γ,hΓ,hg⟩ := liftGauge hodd.pos (chartGauge (referenceFieldChain S V) U) F.top le_rfl (fun _ => 1)
  refine ⟨Γ,hΓ,hg,?_,stationary_of_critical hA Γ hg⟩
  refine @fun j hj => ⟨@fun p hp => ?_, @fun b hb => ?_⟩
  · rw [gaugedChainFields, GaugeFixing.plaquetteDefect_gaugeTransform, ChartCoordinates.chartChain_of_lt _ _ _ hj]
    refine (defect_below_top hodd R U hj (mul_nonneg hD.le hs.le)
      (hW F m S rfl hamb hm hregS s V hs hsd hcold U (Ca*s) (by positivity) hCaD hU.weighted j hj)
      hp (hpl j hj p hp)).trans_lt ?_
    rw [div_eq_mul_inv] at hD'; rw [div_eq_mul_inv (D * s)]
    linarith only [hs, mul_le_mul_of_nonneg_right hD' hs.le, mul_le_mul_of_nonneg_right hC' hs.le]
  · unfold gaugedChainFields; simpa only [liftFit hj (hg j hj)] using criticalFit hodd hCL hs hU j hj b hb

open ColdFieldSecondVariation ColdTopSecondVariation
theorem Safe.enlarge {t r t' r' : ℝ} {S : Finset F.Cell} {j : ℕ} {X : F.FieldChain}
    (h : Safe t r S j X) (ht : t ≤ t') (hr0 : 0 ≤ r) (hr : r ≤ r') : Safe t' r' S j X :=
  fun i hi => ⟨(h.weaken ht le_rfl i hi).1, fun b hb => ((h i hi).2 b hb).trans_le (pow_le_pow_left₀ hr0 hr 2)⟩
theorem lifted_top {R : F.FieldChain} {U : ChainChart F} {V : F.GaugeField F.top}
    {Γ : F.SiteGauge} (hΓ : Γ F.top = (fun _ => 1)) : gaugedChainFields (chartChain R U V) Γ F.top = V := by
  rw [gaugedChainFields, hΓ, GaugedCriticality.gaugeTransform_one, ChartCoordinates.chartChain_top]
def CompleteFloor : Prop := ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ M κ σ₀ : ℝ, 0 < M ∧ 0 < κ ∧ 0 < σ₀ ∧
      ∀ t r ρ : ℝ, 0 < t → 16*t ≤ σ₀ → 2*M*t ≤ r → ρ ≤ σ₀ → FloorWhen L a t r ρ κ
theorem completeFloor (hf : PriorFloor) (hWG : weightedLevelGapsStatement) (hB : referenceBoundsStatement) : CompleteFloor := by
  intro a ha; obtain ⟨θ,δ,Ca,hθ,hθ8,hδ,hδ8,hCa,L₁,h₁⟩ := hf a ha
  obtain ⟨L₂,h₂⟩ := criticalSafe hWG hB a θ δ Ca ha hθ hθ8 hδ hδ8 hCa; refine ⟨max L₁ L₂, fun L hodd hge => ?_⟩
  obtain ⟨CL,κ,σ,hCL,hκ,hσ,hfloor⟩ := h₁ L hodd (le_of_max_le_left hge)
  obtain ⟨η,hη,hsafe⟩ := h₂ L hodd (le_of_max_le_right hge) CL hCL; refine ⟨CL,κ,min σ η,hCL,hκ,lt_min hσ hη,?_⟩
  intro t r ρ ht hσ' hr hρ G T he hamb hv ih
  refine hfloor t r ρ ht (le_of_le_min_left hσ') (le_of_le_min_left hρ) G T he hamb hv ?_
  intro F S hF hA hR hlt s V v hs hs' hc hb U hu
  obtain ⟨Γ,hΓ,hγ,hX,hst⟩ := hsafe F 1024 S hF hA le_rfl hR s V hs (by linarith [le_of_le_min_right hσ']) hc _ U hu
  let X := gaugedChainFields (chartChain (referenceFieldChain S V) U (rotatedField v V)) Γ
  have htop : X F.top = rotatedField v V := lifted_top hΓ
  have hX' : Safe (t/8) r S F.top X := hX.enlarge (by linarith) (by positivity)
    (by linarith only [hr, mul_le_mul_of_nonneg_left hs' hCL.le])
  have hV : IsCold S F.top (16*t) (X F.top) :=
    htop.symm ▸ fun p hp => (rotationCold hs hc hb p hp).trans_le (by linarith)
  have hl := htop ▸ (ih F S hF hA hR hlt X hX' hV hst).1; exact hl.trans (cost_lift a S _ _ Γ hγ)
end YangMills.Construction.BlockAverages.ColdInduction

namespace YangMills.Construction.BlockAverages.ColdFieldSecondVariation
open ColdInduction ColdTopSecondVariation
variable {L t : ℕ} {side : Fin 4 → ℕ}
noncomputable def variationBelow {j : ℕ} (hj : j ≤ t + 1) (v : (frameAbove L t side).Site j → Fin 4 → imaginaryQuaternions) :
    (frameBelow L t side).Site j → Fin 4 → imaginaryQuaternions :=
  fun x i => v ((siteEquivBelow hj).symm x) i
theorem variationBelow_apply {j : ℕ} (hj : j ≤ t + 1) (v : (frameAbove L t side).Site j → Fin 4 → imaginaryQuaternions)
    (x : (frameAbove L t side).Site j) (i : Fin 4) : variationBelow hj v (siteEquivBelow hj x) i = v x i := by
  simp [variationBelow]
theorem expRotatedField_below {j : ℕ} (hj : j ≤ t + 1) (W : (frameAbove L t side).GaugeField j)
    (v : (frameAbove L t side).Site j → Fin 4 → imaginaryQuaternions) :
    fieldBelow hj (expRotatedField v W) = expRotatedField (variationBelow hj v) (fieldBelow hj W) := rfl
theorem sum_variationCurl_below (hodd : Odd L) {j : ℕ} (hj : j ≤ t + 1) (S : Finset (frameAbove L t side).Cell)
    (W : (frameAbove L t side).GaugeField j) (v : (frameAbove L t side).Site j → Fin 4 → imaginaryQuaternions) :
    ∑ p ∈ innerPlaquettes (cellsBelow S) j, ‖variationCurl (fieldBelow hj W) (variationBelow hj v) p‖ ^ 2 =
      ∑ p ∈ innerPlaquettes S j, ‖variationCurl W v p‖ ^ 2 := by
  symm
  refine Finset.sum_equiv (plaquetteEquivBelow hj) (fun p => mem_innerPlaquettes_below_iff hodd hj S p) fun p _ => ?_
  show _ = ‖variationCurl (fieldBelow hj W) (variationBelow hj v) (siteEquivBelow hj p.1, p.2)‖ ^ 2
  obtain ⟨x, μ, ν⟩ := p
  simp only [ChartFloor.variationCurl_eq, ← siteEquivBelow_unitStep hj, ← map_add,
    variationBelow_apply, fieldBelow_apply]
theorem sum_innerBonds_below {E : Type} [AddCommMonoid E] (hodd : Odd L) {j : ℕ} (hj : j ≤ t + 1)
    (S : Finset (frameAbove L t side).Cell) (v : (frameAbove L t side).Site j → Fin 4 → imaginaryQuaternions)
    (f : imaginaryQuaternions → E) :
    ∑ b ∈ innerBonds (cellsBelow S) j, f (variationBelow hj v b.1 b.2) = ∑ b ∈ innerBonds S j, f (v b.1 b.2) := by
  symm
  refine Finset.sum_equiv (bondEquivBelow hj) (fun b => mem_innerBonds_below_iff hodd hj S b) fun b _ => ?_
  show _ = f (variationBelow hj v (siteEquivBelow hj b.1) b.2); rw [variationBelow_apply]
/-- Resolve a finite variation into the three quaternion components of each bond. -/
theorem analyticAt_below (W : (frameAbove L t side).GaugeField (t+1)) (G : (frameBelow L t side).GaugeField (t+1) → ℝ)
    (h : IsBondAnalyticAt G (fieldBelow le_rfl W)) : AnalyticOnBondSets (fun X => G (fieldBelow le_rfl X)) W := by
  intro B
  obtain ⟨n,c,X,Λ,hΛ⟩ := BondMoves.LocalReparametrization.exists_coordinateSection ↥B
    (ContinuousLinearMap.id ℝ imaginaryQuaternions)
  let f := bondEquivBelow (L := L) (side := side) (le_refl (t+1)); let c' := fun l => f (c l)
  have hs (ζ) : bondSpread c' X (Λ ζ) = variationBelow le_rfl (supportedVariation B ζ) := by
    funext y i; obtain ⟨x, rfl⟩ := (siteEquivBelow (L := L) (side := side) (le_refl (t+1))).surjective y
    rw [variationBelow_apply]
    change (∑ l, if f ↑(c l) = f (x, i) then Λ ζ l • X l else 0) = _
    simp only [f.injective.eq_iff, supportedVariation]; split
    · rename_i hb
      simpa only [Subtype.ext_iff, ContinuousLinearMap.id_apply] using! hΛ ζ ⟨(x,i),hb⟩
    · rename_i hb
      refine Finset.sum_eq_zero fun l _ => ite_eq_right ?_; exact fun e => hb (e ▸ (c l).2)
  have ha := h _ c' X; rw [← map_zero Λ] at ha
  have hΛa := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ↥B → imaginaryQuaternions) (F := Fin n → ℝ) Λ 0
  have hc := ha.comp hΛa; simp only [Function.comp_def, hs] at hc
  simpa only [expRotatedField_below] using! hc

theorem sub_le_of_weaker_constants {ca ca' C C' σ A B D : ℝ} (h1 : ca' ≤ ca) (h2 : C ≤ C') (hσ : 0 ≤ σ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ca * A - C * σ * B ≤ D) : ca' * A - C' * σ * B ≤ D := by
  exact (sub_le_sub (mul_le_mul_of_nonneg_right h1 hA)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hσ) hB)).trans h

theorem coldFieldSecondVariation (hW : wilsonActionSecondVariationStatement) (hB : ApexStatement) : FieldStatement := by
  intro a ha; obtain ⟨ca, θ, del, Ca, hca, hθ, hθ8, hd, hd8, hCa, L₁, hB'⟩ := hB a ha
  refine ⟨min ca 1, θ, del, Ca, lt_min hca one_pos, hθ, hθ8, hd, hd8, hCa, max L₁ 8192, fun L hodd hL => ?_⟩
  obtain ⟨CL, C₁, σ₁, hCL, hC₁, hσ₁, hBL⟩ := hB' L hodd (le_of_max_le_left hL)
  refine ⟨CL, max C₁ 24, σ₁, hCL, lt_max_of_lt_left hC₁, hσ₁, ?_⟩
  intro σ r hσ hs1 F S hFL hamb hreg hPrev W hcold; have hL0 := le_of_max_le_right hL
  obtain ⟨L', t, side⟩ := F; change L' = L at hFL; subst L
  cases t with
  | zero =>
    simp only [VariationBounds, show value a σ r S 0 = wilsonAction S from funext (value_zero a σ r S)]
    obtain ⟨h1, h2⟩ := hW _ S σ W hσ hcold; refine ⟨h1, fun v _ => ?_⟩
    obtain ⟨e1, e2⟩ := h2 v
    exact ⟨sub_le_of_weaker_constants (ca := 1) (C := 24) (min_le_right _ _) (le_max_right _ _) hσ.le
        (Finset.sum_nonneg fun p _ => by positivity) (Finset.sum_nonneg fun b _ => by positivity)
        (by rw [one_mul]; exact e1),
      e2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (by norm_num : (6 : ℝ) ≤ 24)) hσ.le)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))⟩

  | succ t =>
    have hamb' := isAdmissibleAmbient_below hodd.pos hamb; have hreg' := regularBelow hodd hL0 S hreg
    obtain ⟨hAn, hFl⟩ := hBL σ r hσ hs1 (frameBelow L' t side) 1024 (cellsBelow S) rfl hamb' le_rfl hreg'
      (hPrev _ _ rfl hamb' hreg' (Nat.lt_succ_self t)) (fieldBelow le_rfl W) (isCold_below hodd S hcold)
    simp only [VariationBounds, funext (value_fieldBelow hodd a σ r S (t + 1) le_rfl), expRotatedField_below]
    refine ⟨analyticAt_below W _ hAn, fun v hv => ?_⟩
    · have hvd (b) (hb : b ∉ innerBonds (cellsBelow S) (frameBelow L' t side).top) :
          variationBelow (le_refl (t + 1)) v b.1 b.2 = 0 := hv ((siteEquivBelow le_rfl).symm b.1, b.2) fun h => hb (by
        have := (mem_innerBonds_below_iff hodd le_rfl S _).1 h
        simpa using this)
      obtain ⟨b1, b2⟩ := hFl (variationBelow le_rfl v) hvd
      have e2 := sum_variationCurl_below hodd (le_refl (t + 1)) S W v
      rw [← e2, ← sum_innerBonds_below hodd (le_refl (t + 1)) S v (fun w => ‖w‖ ^ 2),
        ← sum_innerBonds_below hodd (le_refl (t + 1)) S v (fun w => ‖w‖)]
      refine ⟨sub_le_of_weaker_constants (min_le_left _ _) (le_max_left _ _) hσ.le
        (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity) b1,
        b2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
end YangMills.Construction.BlockAverages.ColdFieldSecondVariation

namespace YangMills.Construction
open BlockAverages LumpContours CellTerms Reinsertion BlockAverages.ColdInduction

private theorem card_near {F : BlockFrame} (S D : Finset F.Cell) (m : ℕ) :
    ((cellsNear S D m).card : ℝ) ≤ (2 * (m : ℝ) + 1)^4 * (D.card : ℝ) := by
  have hs : cellsNear S D m ⊆ D.biUnion (fun y => BlockAverages.cellBall S y m) := fun {z} hz => by
    obtain ⟨h, y, hy, hd⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨h, by rwa [BlockLines.cellSupDist_comm]⟩⟩
  rw [mul_comm]
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ fun y _ =>
    BlockLines.card_cellBall_le S y m)

end YangMills.Construction

namespace YangMills.Construction.BlockAverages.ColdInduction
variable {S D : Finset F.Cell} {j : ℕ}

theorem value_mono {a t r : ℝ} (ha : 0 ≤ a) (hd : D ⊆ S) {V : F.GaugeField j}
    (h : ∃ X : F.FieldChain, X j = V ∧ Safe t r S j X) : value a t r D j V ≤ value a t r S j V := by
  let _ : Nonempty {Y : F.FieldChain // Y j = V ∧ Safe t r S j Y} := nonempty_subtype.mpr h
  refine le_ciInf fun Y => ?_
  obtain ⟨Y, rfl, hY⟩ := Y; exact (value_le_cost (a := a) (hY.mono hd)).trans (cost_mono_cells ha hd j Y)

def ChildValueEstimate : Prop := ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ t r : ℝ, 0 < t → t ≤ r → t ≤ (L : ℝ) ^ (-2 : ℤ) →
      (∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
        Vertex S → Restricted a t r S) →
      ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ (F : BlockFrame) (S S' : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
          IsOrthantRegular S 1024 → Vertex S' → S' ⊆ S →
          ∀ (z : ℝ) (W : F.GaugeField F.depth), 0 < z → z ≤ σ → IsCold S F.depth z W →
            |value a t r S F.depth W - value a t r S' F.depth W| ≤ C * z ^ 2 * ((S \ S').card : ℝ)

section
open ColdFieldSecondVariation
theorem sites_lost {x : F.Site j} (hL : Odd F.blockSide)
    (hx : x ∈ sitesOfCells S j) (hn : x ∉ sitesOfCells D j) : x ∈ sitesOfCells (S \ D) j := by
  simpa only [BlockLines.sitesOfCells_iff_enclosingCell_mem hL, Finset.mem_sdiff] using And.intro hx hn

theorem card_sites_depth (hL : Odd F.blockSide) (D : Finset F.Cell) :
    (sitesOfCells D F.depth).card ≤ D.card * F.blockSide ^ 4 := by
  simpa only [BlockFrame.top, Nat.add_sub_cancel_left, pow_one] using BlockLines.card_sitesOfCells_le hL D F.depth

theorem card_lost_plaquettes (hL : Odd F.blockSide) (hF : F.depth = 0) (S D : Finset F.Cell) :
    ((innerPlaquettes S 0 \ innerPlaquettes D 0).card : ℝ) ≤ 24 * F.blockSide ^ 4 * ((S \ D).card : ℝ) := by
  let P := innerPlaquettes S 0 \ innerPlaquettes D 0
  let T := sitesOfCells (S \ D) 0
  have hs : P ⊆ T.biUnion (fun y => P.filter fun p => y ∈ plaquetteCorners p) := fun {p} hp => by
    obtain ⟨hp', hn⟩ := Finset.mem_sdiff.mp hp; obtain ⟨_, ht, hc⟩ := Finset.mem_filter.mp hp'
    have h : ¬ plaquetteCorners p ⊆ sitesOfCells D 0 := fun h =>
      hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h (by simp [plaquetteCorners]), by simp⟩,ht,h⟩)
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h
    exact Finset.mem_biUnion.mpr ⟨x,sites_lost hL (hc hx) hx',Finset.mem_filter.mpr ⟨hp,hx⟩⟩
  have ht (p) (hp : p ∈ P) : p.2.1 < p.2.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  have h := (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ 24 fun y _ =>
    CornerCounting.card_oriented_corners_le P ht y)
  have hT : T.card ≤ (S \ D).card * F.blockSide ^ 4 := by
    simpa only [T, BlockFrame.top, hF, Nat.sub_zero, Nat.zero_add, pow_one] using
      BlockLines.card_sitesOfCells_le hL (S \ D) 0
  have h' : P.card ≤ 24 * F.blockSide ^ 4 * (S \ D).card :=
    h.trans ((Nat.mul_le_mul_right 24 hT).trans (le_of_eq (by ring)))
  exact_mod_cast h'

theorem wilson_difference (hL : Odd F.blockSide) (hF : F.depth = 0) (hd : D ⊆ S)
    {z : ℝ} {W : F.GaugeField 0} (hc : IsCold S 0 z W) :
    |wilsonAction S W - wilsonAction D W| ≤ 24 * F.blockSide ^ 4 * z ^ 2 * ((S \ D).card : ℝ) := by
  let P := innerPlaquettes S 0 \ innerPlaquettes D 0
  let f := fun p => 1 - ((plaquetteHolonomy W p : UnitQuaternion) : ℍ[ℝ]).re
  have hp : innerPlaquettes D 0 ⊆ innerPlaquettes S 0 :=
    LumpContours.BlockLevels.cutPlaquettes_mono (BlockLines.sitesOfCells_mono hd _)
  have he : wilsonAction S W - wilsonAction D W = ∑ p ∈ P, f p :=
    (sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hp (f := f)).symm)
  have h0 : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg fun p _ => MinimalChain.one_sub_re_nonneg _
  have hb (p) (h : p ∈ P) : f p ≤ z ^ 2 := by
    have h1 := hc p (Finset.mem_sdiff.mp h).1; unfold plaquetteDefect at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2; rw [norm_unitQuaternion_sub_one_sq] at h2
    unfold f; linarith [sq_nonneg z]
  rw [he, abs_of_nonneg h0]; refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_lost_plaquettes hL hF S D) (sq_nonneg z)).trans (le_of_eq (by ring))

variable {L n : ℕ} {side : Fin 4 → ℕ}

theorem card_below_lost (hL : Odd L) (S D : Finset (frameAbove L n side).Cell) :
    ((cellsBelow S \ cellsBelow D).card : ℝ) ≤ (L : ℝ)^4 * ((S \ D).card : ℝ) := by
  have hs : cellsBelow S \ cellsBelow D ⊆ cellsBelow (S \ D) := fun {x} hx => by
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y,sites_lost (F := frameAbove L n side) hL hy
      (fun h => hn (Finset.mem_image.mpr ⟨y,h,rfl⟩)),rfl⟩
  have h := (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (card_sites_depth (F := frameAbove L n side) hL (S \ D)))
  rw [mul_comm]; exact_mod_cast h
end

open ColdFieldSecondVariation
open CellTerms in
theorem childValueEstimate (hM2 : smallCellTermsStatement) (hco : LumpContours.ChainCoercivity)
    (h : criticalChainsStatement) (hWG : weightedLevelGapsStatement) (hB : referenceBoundsStatement) : ChildValueEstimate := by
  intro a ha; obtain ⟨L₀,hchart⟩ := Reinsertion.chartEstimate hM2 a ha
  obtain ⟨L₃,hsafeChart⟩ := smallTermsValue hco a ha
  obtain ⟨θ,δ,Ca,hθ,hθ8,hδ,hδ8,hCa,L₁,h₁⟩ := h a ha
  obtain ⟨L₂,h₂⟩ := criticalSafe hWG hB a θ δ Ca ha hθ hθ8 hδ hδ8 hCa
  refine ⟨L₀+L₁+L₂+L₃+8192, ?_⟩; intro L hodd hL t r ht htr htL hmin
  have hL' : 8192 ≤ L := by omega
  obtain ⟨sL,CL,_,hsL,hCL,_,hcrit,_⟩ := h₁ L hodd (by omega)
  obtain ⟨η,hη,hsafe⟩ := h₂ L hodd (by omega) CL hCL
  obtain ⟨B,hB,hcut⟩ := hchart (2 * Ca) (by positivity); obtain ⟨τ,hτ,hinsert⟩ := hcut L hodd (by omega)
  obtain ⟨ε,hε,hsmall⟩ := hsafeChart L hodd (by omega) t r ht htr htL
  let C := B * (2 * 330 + 1)^4; let σ := min τ (Real.sqrt (ε/B))
  have hσ : 0 < σ := by unfold σ; positivity
  let σ' := min sL (min η (min t (t / CL)))
  have hσ' : 0 < σ' := by unfold σ'; positivity
  have hIH (F : BlockFrame) (S : Finset F.Cell) (V : F.GaugeField F.top) (z : ℝ) (hF : F.blockSide = L)
    (hamb : IsAdmissibleAmbient F) (hreg : IsOrthantRegular S 1024) (hz : 0 < z) (hz' : z ≤ σ')
    (hc : IsCold S F.top z V) : ∃ U : ChainChart F, chartAction a S (referenceFieldChain S V) U V =
    value a t r S F.top V ∧ ∀ y ∈ S, unweightedLocalNorm S (referenceFieldChain S V) U y ≤ 2 * Ca * z := by
    simp only [σ', le_min_iff] at hz'; obtain ⟨hzs,hzη,hzt,hzM⟩ := hz'
    obtain ⟨U,hU,hbd,_⟩ := hcrit F 1024 S hF hamb le_rfl hreg z V hz hzs hc
    obtain ⟨Γ,hΓ,hγ,hX,hst⟩ := hsafe F 1024 S hF hamb le_rfl hreg z V hz hzη hc V U (hU.overTop hbd)
    let X := gaugedChainFields (chartChain (referenceFieldChain S V) U V) Γ
    have htop : X F.top = V := lifted_top hΓ
    have hX' : Safe (t/8) r S F.top X := hX.enlarge (by linarith) (by positivity)
      (((le_div_iff₀' hCL).mp hzM).trans htr)
    have hV : IsCold S F.top (16*t) (X F.top) := htop.symm ▸ fun p hp => (hc p hp).trans_le (by linarith)
    have hl := htop ▸ (hmin F S hF hamb (vertex_of_regular hreg) X hX' hV hst).1
    refine ⟨U,(hl.trans (cost_lift a S _ _ Γ hγ)).symm,?_⟩
    exact @fun y hy => WeightedChartBound.local_le hU.weighted hδ.le hδ8 hy
  refine ⟨(24+C) * L^4, min σ σ', by positivity, lt_min hσ hσ', ?_⟩
  rintro ⟨N,m,side⟩ S D hF hamb hS hD hd z W hz hs hc; change N = L at hF; subst N
  cases m with
  | zero =>
    change |value a t r S 0 W - value a t r D 0 W| ≤ _
    rw [value_zero, value_zero]; refine (wilson_difference hodd rfl hd hc).trans ?_
    have h1 : 24 * (L : ℝ)^4 ≤ (24+C) * L^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
  | succ n =>
    have hrS := regularBelow hodd hL' (t := n) (side := side) S (vertex_of_regular hS)
    have hrD := regularBelow hodd hL' (t := n) (side := side) D hD
    have hd' : cellsBelow D ⊆ cellsBelow S := Finset.image_subset_image (BlockLines.sitesOfCells_mono hd _)
    have hamb' := isAdmissibleAmbient_below (t := n) (side := side) hodd.pos hamb
    have hc' := isCold_below (t := n) (side := side) hodd S hc
    obtain ⟨U,hJ,hN⟩ := hIH _ _ _ z rfl hamb' hrD hz (le_of_le_min_right hs) (Reinsertion.isCold_of_subset hd' hc')
    obtain ⟨hzτ,hzB⟩ := le_min_iff.mp (le_of_le_min_left hs)
    obtain ⟨U',hnear,hact⟩ := hinsert _ _ _ _ z rfl hamb' hrS hrD hd' hz hzτ hc' U hN
    have hBz : B * z^2 ≤ ε := (le_div_iff₀' hB).mp ((Real.le_sqrt hz.le (by positivity)).mp hzB)
    obtain ⟨hsmall',hSafe⟩ := hsmall _ (cellsBelow S) (fieldBelow (le_refl (n+1)) W) U' rfl hamb'
      (fun y hy => (hnear y hy).trans hBz)
    have h := hsmall'.trans hact; rw [hJ] at h
    change |value a t r S (n+1) W - value a t r D (n+1) W| ≤ _
    rw [value_fieldBelow hodd _ _ _ _ _ le_rfl, value_fieldBelow hodd _ _ _ _ _ le_rfl,
      abs_of_nonneg (sub_nonneg.mpr (value_mono ha.le hd' hSafe))]
    refine (sub_le_iff_le_add'.mpr h).trans ?_
    have hcard := mul_le_mul_of_nonneg_left
      (card_near (cellsBelow S) (cellsBelow S \ cellsBelow D) 330) (show 0 ≤ B * z^2 by positivity)
    push_cast at hcard; refine hcard.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (card_below_lost hodd S D) (show 0 ≤ C * z ^ 2 by positivity)
    refine (le_of_eq ?_).trans (h1.trans ?_)
    · unfold C; ring
    calc C * z ^ 2 * ((L : ℝ) ^ 4 * ((S \ D).card : ℝ)) = C * L^4 * z^2 * ((S \ D).card : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith
end YangMills.Construction.BlockAverages.ColdInduction
