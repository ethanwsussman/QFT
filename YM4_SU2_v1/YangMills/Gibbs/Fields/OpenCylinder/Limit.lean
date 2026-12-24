import YangMills.Gibbs.Fields.OpenCylinder.WeightedPairing
open scoped Classical ComplexConjugate ComplexOrder ENNReal Topology

/-! Comparison at an interior cut, and a lower bound for the tilted mean. -/
noncomputable section
open MeasureTheory
namespace YangMills.Construction.NormalFamilies.OpenCylinder
open InfiniteLattice

structure Cylinder (L : MirrorLadder) (P : Finset Face) (β : ℝ) : Prop where
  facts : ElementaryLatticeFacts
  transport : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1
  cuts : LinksAndCutPlaquettesAtLevel
  pos : 0 < β
  reps : Reps L.normalSublattice P
  layers : ∀ p ∈ P, Layer L p

theorem shift_embedding (v : Site) : MeasurableEmbedding (shift v).pullbackField := by
  have hinv : Function.LeftInverse (shift (-v)).pullbackField (shift v).pullbackField :=
    fun U => by rw [← shift_pullbackField_add,add_neg_cancel,shift_zero_pullbackField]
  exact ((shift v).continuous_pullbackField.isClosedEmbedding hinv.injective).measurableEmbedding

namespace Cylinder
variable {L : MirrorLadder} {P : Finset Face} {β : ℝ}
variable (c : Cylinder L P β) (A : L.SlabZeroGenerator) (n : ℕ) (t : ℝ)

local notation "μ" => gaugeFieldHaarMeasure (a:=1) one_pos
local notation "θ" => L.firstRung.reflectSymmetry.pullbackField
local notation "T" => profile L P A n β t

theorem continuous_joint (a b : ℕ) : Continuous (jointLog T θ a b) :=
  ((cont_strip (profile_cont L A n β t) _ _).comp L.firstRung.reflectSymmetry.continuous_pullbackField).add
    (cont_strip (profile_cont L A n β t) _ _)

include c
theorem reflected : Reps L.normalSublattice (reflection L P) :=
  reflected_section L c.transport L.upperWallOfSlabZero.reflectSymmetry _ rfl c.reps

theorem partition {a b m : ℕ} (hab : a + b = 2*m) : (∫ x, Real.exp (jointLog T θ a b x) ∂μ) = Z μ T m :=
  joint_integral (profile_cont L A n β t) (τ:=travel L)
    (fun _ => shift_pres (c.facts 1 β one_pos c.pos).1 _) (profile_shift L P A n β t) (profile_turn L P A n β t) hab

theorem center_positive (m : ℕ) {F : Field → ℂ} (hF : Continuous F) (hs : reads L.firstRung F) :
    0 ≤ ∫ x, conj (F (θ x)) * F x * (Real.exp (jointLog T θ m m x) : ℂ) ∂μ := by
  obtain ⟨hf,h,-,hl,-⟩ := c.facts 1 β one_pos c.pos
  let Q := cutFaces L P n
  let K := gate Q β; let R := right T m
  let G := fun x => (Real.exp (R x - K x/2) : ℂ) * F x
  have hR : Continuous R := cont_strip (profile_cont L A n β t) _ _
  have hG : Continuous G := (Complex.continuous_ofReal.comp (hR.sub ((gate_cont Q β).div_const 2)).rexp).mul hF
  have hr := right_plus L A n β t hl h c.cuts c.reps c.layers m
  have hs' : reads L.firstRung G := by
    exact @fun U V he => congrArg₂ (· * ·) (congrArg (fun r => (Real.exp r:ℂ)) (hr U V he)) (hs U V he)
  have hp := single_wall L.firstRung hf c.transport c.cuts (cutFaces_cut L (P:=P) n) c.pos.le hG hs'
  refine hp.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have he : K (θ x) = K x := congrArg (-β * ·) (Finset.sum_congr rfl fun p hp =>
    (has_kernel L.firstRung hf c.transport c.cuts p (cutFaces_cut L (P:=P) n p hp)).1 x)
  change (Real.exp (K x):ℂ) * (G x * conj (G (θ x))) = conj (F (θ x)) * F x * (Real.exp (R (θ x) + R x):ℂ)
  unfold G
  rw [he, show R (θ x) + R x = K x + ((R (θ x) - K x/2) + (R x - K x/2)) by ring,
    Real.exp_add,Real.exp_add,map_mul,Complex.conj_ofReal]
  push_cast; ring

theorem cut {a b m : ℕ} (hab : a + b = 2*m) {F : Field → ℝ} (hF : Continuous F) (hs : oneSided L.firstRung F)
    {M : ℝ} (hm : ∀ x, |F x| ≤ M) : Cut (Z μ T) a b m M
      (tilt μ (jointLog T θ a b) F) (tilt μ (jointLog T θ b b) F) := by
  obtain ⟨hf,h,-,hl,-⟩ := c.facts 1 β one_pos c.pos
  have : IsProbabilityMeasure μ := hf.2.1
  have hθ : Continuous θ := LatticeSymmetry.continuous_pullbackField _
  have hi : Function.Involutive θ := turn_pullback_involutive L.firstRung
  have hT : ∀ i, Continuous (T i) := profile_cont L A n β t
  refine cut_of_centered hθ hi (turn_map L.firstRung hf) hT (fun _ _ _ => c.partition A n t) hab hF hm ?_
  intro u v
  have hr (i) : Continuous (right T i) := cont_strip hT _ _
  have hv : Continuous v := (continuous_const.mul
    ((continuous_const.mul ((hr a).sub (hr b)).rexp).sub continuous_const)).add hF
  have hp := right_plus L A n β t hl h c.cuts c.reps c.layers
  have hv' : oneSided L.firstRung v := by
    intro U V he
    have eq : right T a U - right T b U = right T a V - right T b V := by linarith only [hp a U V he,hp b U V he]
    simp only [v,eq,hs U V he]
  have hn := c.center_positive A n t b (F:=fun U => (v U : ℂ))
    (Complex.continuous_ofReal.comp hv) (fun U V he => congrArg Complex.ofReal (hv' U V he))
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at hn
  exact Complex.zero_le_real.mp hn

theorem growth : Growth (fun m => Real.log (Z μ T m)) := by
  obtain ⟨hf,h,-,hl,-⟩ := c.facts 1 β one_pos c.pos; have : IsProbabilityMeasure μ := hf.2.1
  have hT : ∀ i, Continuous (T i) := profile_cont L A n β t; apply growth_of_partition _ (Z_pos hT)
  · intro j
    have bound := c.cut A n t (a:=j) (b:=j+2) (m:=j+1) (by omega)
      (F:=fun _ => 0) continuous_const (fun _ _ _ => rfl) (M:=1) (fun _ => by simp)
    exact sub_nonneg.mp (by simpa only [one_pow,mul_one] using (sq_nonneg _).trans bound.2)
  · refine doubling hT L.firstRung.reflectSymmetry.continuous_pullbackField
      (τ:=travel L) (fun _ => shift_pres hf _) (profile_shift L P A n β t) (profile_turn L P A n β t) (fun m => ?_)
    exact separated L.firstRung hf ((cont_strip hT _ _).sub (hT 0))
      (tail_strict L A n β t hl h c.cuts c.reps c.layers m)

omit c in
theorem above (L : MirrorLadder) (hl : LocalFunctionProperties 1) {F : Field → ℂ} (h : F ∈ continuousLocalFunctions 1) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ v ∈ parallel L, reads L.firstRung ((shift (v+(j:ℤ) • d L)).actOn F) := by
  obtain ⟨hdep,-,hfin,-⟩ := hl.2.2.2.2.2.2.2 F h.1 h.2.1
  obtain ⟨B,hB⟩ := (hfin.image fun e => min (height L e.initial) (height L e.terminal)).bddBelow
  obtain ⟨k,hk⟩ := exists_nat_gt ((L.offset-B)/(2*(L.spacing:ℝ)))
  refine ⟨k,fun j hj v hv U V he => hdep _ _ (fun e he' => ?_)⟩
  have hb : B ≤ min (height L e.initial) (height L e.terminal) := hB ⟨e,he',rfl⟩
  have h₁ := (div_lt_iff₀ (hstep L)).mp (hk.trans_le (Nat.cast_le.mpr hj))
  have aux {x : Site} (hx : B ≤ height L x) : L.offset ≤ height L (x + (v+(j:ℤ) • d L)) := by
    rw [h_add,h_add,show height L v = 0 from hv.2,h_smul,Int.cast_natCast]; linarith
  exact he (e.translate _) ⟨aux (hb.trans (min_le_left _ _)),aux (hb.trans (min_le_right _ _))⟩

theorem shift_tilt {a b m : ℕ} {k : ℤ} (ha : (a:ℤ) = m+k) (hb : (b:ℤ) = m-k) (G : Field → ℝ) :
    tilt μ (jointLog T θ m m) (G ∘ travel L k) = tilt μ (jointLog T θ a b) G := by
  have he (x : Field) : jointLog T θ a b (travel L k x) = jointLog T θ m m x := by
    rw [joint_eq (profile_turn L P A n β t),joint_eq (profile_turn L P A n β t),
      strip_shift (profile_shift L P A n β t),
      show -(a:ℤ)-1 + k = -(m:ℤ)-1 by omega, show (b:ℤ)+1 + k = (m:ℤ)+1 by omega]
  have hp : MeasurePreserving (travel L k) μ μ := shift_pres (c.facts 1 β one_pos c.pos).1 _
  have hm : MeasurableEmbedding (travel L k) := shift_embedding _; unfold tilt
  conv_rhs => rw [← hp.map_eq,hm.integral_map,hm.integral_map]
  simp only [he,Function.comp_apply]

theorem recenter {a b m : ℕ} (v : Site) (i j : ℤ) (ha : (a:ℤ) = m + (i-j)) (hb : (b:ℤ) = m - (i-j))
    (F : Field → ℝ) : tilt μ (jointLog T θ m m) (F ∘ (shift (v+i • d L)).pullbackField) =
      tilt μ (jointLog T θ a b) (F ∘ (shift (v+j • d L)).pullbackField) := by
  rw [← c.shift_tilt A n t ha hb]; refine congrArg (tilt _ _) (funext fun x => congrArg F ?_)
  change (shift (v+i • d L)).pullbackField x = (shift (v+j • d L)).pullbackField ((shift ((i-j) • d L)).pullbackField x)
  rw [shift_sum,sub_smul,show v+j • d L + (i • d L - j • d L) = v+i • d L by abel]

/- A threshold uniform over tests of bounded norm whose support lies at most j
steps below the origin. The two intervals have a common upper endpoint. -/
theorem interior (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (m j : ℕ) (i : ℤ), (N:ℤ) + j ≤ (m:ℤ)+i → (N:ℤ) + j ≤ (m:ℤ)-i →
      ∀ v : Site, ∀ F : Field → ℝ, Continuous F → (∀ x, |F x| ≤ M) →
        oneSided L.firstRung (F ∘ (shift (v+(j:ℤ) • d L)).pullbackField) →
        |tilt μ (jointLog T θ m m) (F ∘ (shift (v+i • d L)).pullbackField) -
          tilt μ (jointLog T θ ((m:ℤ)-i).toNat ((m:ℤ)-i).toNat) (F ∘ (shift v).pullbackField)| ≤ ε := by
  have : IsProbabilityMeasure μ := (c.facts 1 β one_pos c.pos).1.2.1
  obtain ⟨N,hN⟩ := (c.growth A n t).compareCentered (Z_pos (profile_cont L A n β t)) M hε
  refine ⟨N,fun m j i hi hi' v F hF hf hs => ?_⟩
  let a := ((m:ℤ)+i-j).toNat; let b := ((m:ℤ)-i+j).toNat
  let u := ((m:ℤ)-i-j).toNat; let r := ((m:ℤ)-i).toNat
  have h₁ := c.recenter A n t (a:=a) (b:=b) (m:=m) v i j
    (by unfold a; omega) (by unfold b; omega) F
  have h₂ := c.recenter A n t (a:=u) (b:=b) (m:=r) v 0 j
    (by unfold u r; omega) (by unfold b r; omega) F
  rw [zero_smul,add_zero] at h₂; rw [h₁,h₂]
  have cut (k l : ℕ) (hkl : k+b = 2*l) :=
    c.cut A n t hkl (hF.comp (LatticeSymmetry.continuous_pullbackField _)) hs (fun x => hf _)
  exact hN a b u m r _ _ _ (by unfold a; omega) (by unfold b; omega) (by unfold u; omega)
    (cut a m (by unfold a b; omega)) (cut u r (by unfold u r b; omega))


omit c in
theorem turn_source (m : ℕ) (U : Field) : source (roots L n m) A.toFun (θ U) = source (roots L n m) A.reflected U := by
  rw [← source_travel,← source_travel]
  refine Finset.sum_equiv ((Equiv.neg ℤ).trans (Equiv.subRight 1)) (fun i => ?_) (fun i _ => ?_)
  · simp only [interval, Finset.mem_Ico, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]; omega
  · simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, step_turn]
    exact Finset.sum_congr rfl fun v hv => congrArg (fun V => (A.toFun V).re) (commute L ((mem_ball L).mp hv).1 _)

theorem joint_stack (m : ℕ) : jointLog T θ m m = stack β t (roots L n (m+1)) P (reflection L P)
        (source (roots L n (m+1)) (A.toFun + A.reflected)) := funext fun U => by
  rw [joint_eq (profile_turn L P A n β t),← profile_sum L P A n β t c.transport]
  simp only [strip,interval,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg]

theorem pair (m : ℕ) : tilt μ (jointLog T θ m m) (source (roots L n (m+1)) (A.toFun + A.reflected)) =
      2 * tilt μ (jointLog T θ m m) (source (roots L n (m+1)) A.toFun) := by
  have hf := (c.facts 1 β one_pos c.pos).1
  have : IsProbabilityMeasure μ := hf.2.1
  let B := roots L n (m+1)
  let f := fun x => source B A.toFun x * Real.exp (jointLog T θ m m x)
  have hθ : Continuous θ := LatticeSymmetry.continuous_pullbackField _
  have hc : Continuous f := (continuous_finsetSum _ fun g _ =>
    Complex.continuous_re.comp (A.mem_continuousLocal.2.2.comp (shift g).continuous_pullbackField)).mul
      (continuous_joint (P := P) (β := β) A n t m m).rexp
  have eq : (∫ x, f (θ x) ∂μ) = ∫ x, f x ∂μ := (turn_map L.firstRung hf).integral_comp
    (MeasurableEquiv.ofInvolutive _ (turn_pullback_involutive L.firstRung) hθ.measurable).measurableEmbedding f
  have e : (fun x => source B (A.toFun + A.reflected) x * Real.exp (jointLog T θ m m x)) = fun x => f x + f (θ x) := by
    funext x; unfold f B
    rw [turn_source, show jointLog T θ m m (θ x) = jointLog T θ m m x by
      rw [jointLog, jointLog, turn_pullback_involutive L.firstRung _, add_comm]]
    simp only [source,Pi.add_apply,Complex.add_re,Finset.sum_add_distrib,add_mul]
  unfold tilt
  have hc2 : Continuous (fun x => f (θ x)) := hc.comp hθ
  rw [e,integral_add (integrable_compact hc : Integrable f μ) (integrable_compact hc2), eq,← two_mul,mul_div_assoc]
end Cylinder

/-! Bounds on the local DLR residual away from the boundary. -/
section
open Matrices.ComplexMatrix2
local notation "baseHaar" => gaugeFieldHaarMeasure (a:=1) one_pos

variable (W : LinkWindow 1)

theorem patch_bound (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos) {D : Field → ℂ} {w : Field → ℝ}
    (hD : Continuous D) (hw : Continuous w) (h : ∀ U : Field, ‖∫ g, D (W.glue one_pos g U) ∂W.haarProd‖ ≤ ∫ g,
    w (W.glue one_pos g U) ∂W.haarProd) : ‖∫ U, D U ∂baseHaar‖ ≤ ∫ U, w U ∂baseHaar := by
  have hd : Integrable (fun q => D (patch W q)) (W.haarProd.prod (haarPi Bond)) :=
    integrable_compact (hD.comp (patch_cont hf W))
  have hi : Integrable (fun q => w (patch W q)) (W.haarProd.prod (haarPi Bond)) :=
    integrable_compact (hw.comp (patch_cont hf W))
  rw [← patch_map hf W,integral_map (patch_cont hf W).measurable.aemeasurable hD.aestronglyMeasurable,
    integral_map (patch_cont hf W).measurable.aemeasurable hw.aestronglyMeasurable,
    integral_prod_symm _ hd,integral_prod_symm _ hi]
  exact norm_integral_le_of_norm_le hi.integral_prod_right (ae_of_all _ fun x => h (gaugeFieldOfPositive one_pos x))

theorem glue_out (g : W.Assignments) (U : Field) : outside W (W.glue one_pos g U) U :=
  fun _e he hn => gluedField_apply_of_notMem one_pos (S:= ↑W.links)
    (fun _ he => mem_positiveLinks_iff.mpr (W.isPositive _ he)) g U ⟨mem_positiveLinks_iff.mpr he,hn⟩

theorem gibbs_error (hE : ElementaryLatticeFacts) {β : ℝ} (hβ : 0 < β) {H : Field → ℝ} (hH : Continuous H) {δ : ℝ}
    (he : ∀ U V, outside W U V → |H U + β*action W U - (H V + β*action W V)| ≤ δ)
    {F : Field → ℂ} (hF : F ∈ continuousLocalFunctions 1) {M : ℝ} (hM : ∀ U, ‖F U‖ ≤ M) :
    ‖∫ U, (W.conditionalExpectation one_pos β F U - F U) * (Real.exp (H U) : ℂ) ∂baseHaar‖ ≤
      M * (Real.exp δ - 1) * (∫ U, Real.exp (H U) ∂baseHaar) := by
  obtain ⟨hf,h,hs,_,_,_,_,_⟩ := hE 1 β one_pos hβ
  obtain ⟨-, -, hw, -⟩ := hs W; rw [← integral_const_mul]
  refine patch_bound W hf (((hw F hF).2.2.sub hF.2.2).mul (Complex.continuous_ofReal.comp hH.rexp))
    (continuous_const.mul hH.rexp) (fun U => ?_)
  let V := fun g => W.glue one_pos g U
  have hv : Continuous V := (hf.2.2 W).comp (continuous_id.prodMk continuous_const)
  have ha : Continuous (fun g => -β * action W (V g)) := continuous_const.mul ((cont_action h W).comp hv)
  have hp : Continuous (fun g => H (V g)) := hH.comp hv
  have hx (x y : W.Assignments) : outside W (V x) (V y) :=
    fun e hh hn => (glue_out W x U e hh hn).trans (glue_out W y U e hh hn).symm
  have hratio := conditional_ratio (μ:=W.haarProd) ha hp (d:=δ)
    (fun x y => by simpa only [neg_mul,sub_neg_eq_add] using he _ _ (hx x y))
    (hF.2.2.comp hv) (fun g => hM (V g))
  have hcond (g : W.Assignments) :
      W.conditionalExpectation one_pos β F (W.glue one_pos g U) = W.conditionalExpectation one_pos β F U := by
    have heq (v) : W.glue one_pos v (W.glue one_pos g U) = W.glue one_pos v U := by
      refine Subtype.ext (funext fun b => ?_); simp only [LinkWindow.glue, gluedField]
      split_ifs <;> rfl
    simp only [LinkWindow.conditionalExpectation, heq]
  simp only [hcond,sub_mul]
  rw [integral_sub (integrable_weight (continuous_const (y:=W.conditionalExpectation one_pos β F U)) hp)
      (integrable_weight (F:=fun g => F (V g)) (hF.2.2.comp hv) hp),
      integral_const_mul,integral_complex_ofReal, integral_const_mul]
  exact hratio

end

open Filter
section
variable {ι : Type} {s : Finset ι}

/-! Normalized laws, empirical averages and exact positivity at the center. -/
def average (hs : s.Nonempty) (law : ι → ProbabilityMeasure Field) : ProbabilityMeasure Field :=
  ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (law i : Measure Field), ⟨by
    rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
    simp only [measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Finset.card_pos.mpr hs).ne') (ENNReal.natCast_ne_top _)⟩⟩

theorem average_eval (hs : s.Nonempty) (law : ι → ProbabilityMeasure Field) {F : Field → ℂ}
    (hF : IsBoundedObservable F) : stateEval (average hs law) F = (s.card:ℝ)⁻¹ • ∑ i ∈ s, stateEval (law i) F := by
  change (∫ x, F x ∂((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (law i : Measure Field))) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => hF.integrable (law i : Measure Field))]
  rfl

variable {B E : Finset ι} {M δ ε : ℝ}

theorem norm_divisor (h : B.Nonempty) {z : ℂ} {e : ℝ} (hz : ‖z‖ ≤ (B.card:ℝ) * e) : ‖(B.card:ℝ)⁻¹ • z‖ ≤ e := by
  have hp : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr h
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]; exact (inv_mul_le_iff₀ hp).mpr hz

theorem discard (h : B.Nonempty) (hE : E ⊆ B) (hc : (E.card:ℝ) ≤ δ*B.card) (hM : 0 ≤ M) (he : 0 ≤ ε) (f : ι → ℂ)
    (hb : ∀ i ∈ B, ‖f i‖ ≤ M) (hs : ∀ i ∈ B, i ∉ E → ‖f i‖ ≤ ε) : ‖(B.card:ℝ)⁻¹ • ∑ i ∈ B, f i‖ ≤ ε + δ*M := by
  apply norm_divisor h; rw [← Finset.sum_sdiff hE]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_sum_le_card_bound f _ (fun i hi => hs i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2))
    (norm_sum_le_card_bound f E (fun i hi => hb i (hE hi)))).trans ?_)
  have h₁ : ((B \ E).card:ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  linarith [mul_le_mul_of_nonneg_right h₁ he,mul_le_mul_of_nonneg_right hc hM]

theorem shift_discard {B : Finset Site} (h : B.Nonempty) (v : Site)
    (hc : ((bad B {v}).card:ℝ) ≤ δ*B.card) (hM : 0 ≤ M) (f : Site → ℂ) (hb : ∀ i, ‖f i‖ ≤ M) :
    ‖(B.card:ℝ)⁻¹ • (∑ i ∈ B, f (i+v)) - (B.card:ℝ)⁻¹ • ∑ i ∈ B, f i‖ ≤ 2*δ*M := by
  let S := B.image (· + v)
  have eq : S.card = B.card := Finset.card_image_of_injective _ (add_left_injective v)
  have hsub : S \ B ⊆ (bad B {v}).image (· + v) := fun {x} hx => by
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,v,Finset.mem_singleton_self _,hx'⟩)
  have h₁ : ((S \ B).card:ℝ) ≤ δ*B.card := (Nat.cast_le.mpr
    ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans hc
  have hs : ∑ i ∈ B, f (i+v) = ∑ i ∈ S, f i := (Finset.sum_image (f:=f) (add_left_injective v).injOn).symm
  rw [← smul_sub,hs]
  apply norm_divisor h; exact (norm_sum_sub_sum_le_boundary f hb hM eq h₁).trans_eq (by ring)


abbrev Law := ProbabilityMeasure Field

def push (v : Site) (p : Law) : Law := p.map (shift v).pullbackField

theorem eval_push (v : Site) (p : Law) (F : Field → ℂ) : stateEval (push v p) F = stateEval p ((shift v).actOn F) :=
  (shift_embedding v).integral_map (μ := (p : Measure Field)) F

theorem norm_state (p : Law) {F : Field → ℂ} {M : ℝ} (h : ∀ U, ‖F U‖ ≤ M) : ‖stateEval p F‖ ≤ M := by
  simpa [stateEval] using norm_integral_le_of_norm_le_const (μ:=(p : Measure Field)) (f:=F)
    (C:=M) (Eventually.of_forall h)

variable (L : MirrorLadder) (n m : ℕ)
def grid := ball L n ×ˢ interval (m+1)
theorem grid_nonempty : (grid L n m).Nonempty := (ball_nonempty L n).product ⟨0,Finset.mem_Ico.mpr (by omega)⟩
theorem roots_nonempty : (roots L n (m+1)).Nonempty := (grid_nonempty L n m).image _
theorem roots_grid : (roots L n (m+1)).card = (grid L n m).card := Finset.card_image_of_injOn (roots_inj _ _ _)

end

/-! The two empirical averages agree locally. Their common limit satisfies the folded-state bound. -/
theorem ends (L : MirrorLadder) (n m k : ℕ) (hk : k ≤ m) {t : ℝ} (ht : (k:ℝ) ≤ t*((m:ℝ)+1)) : ∃ E ⊆ grid L n m,
    (E.card:ℝ) ≤ t * (grid L n m).card ∧ ∀ x ∈ grid L n m, x ∉ E → (k:ℤ) ≤ (m:ℤ)+x.2+1 ∧ (k:ℤ) ≤ (m:ℤ)-x.2 := by
  have sub : grid L n (m-k) ⊆ grid L n m :=
    Finset.product_subset_product (Finset.Subset.refl _) (Finset.Ico_subset_Ico (by omega) (by omega))
  refine ⟨grid L n m \ grid L n (m-k),Finset.sdiff_subset,?_,fun x hx hn => ?_⟩
  · rw [Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),
      ← roots_grid,← roots_grid,roots_card,roots_card]
    push_cast [Nat.cast_sub hk]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (ball L n).card)]
  · have hi : x ∈ grid L n (m-k) := by simpa only [Finset.mem_sdiff, hx, true_and, not_not] using hn
    have := Finset.mem_Ico.mp (Finset.mem_product.mp hi).2; omega

namespace Cylinder
variable {L : MirrorLadder} {P : Finset Face} {β : ℝ}
variable (c : Cylinder L P β) (A : L.SlabZeroGenerator) (n m : ℕ) (t : ℝ)
local notation "base" => gaugeFieldHaarMeasure (a:=1) one_pos
local notation "θ" => L.firstRung.reflectSymmetry.pullbackField
local notation "H" => jointLog (profile L P A n β t) θ m m

def law (hc : Cylinder L P β) (A : L.SlabZeroGenerator) (n m : ℕ) (t : ℝ) : ProbabilityMeasure Field :=
  ⟨(gaugeFieldHaarMeasure (a:=1) one_pos).tilted (jointLog (profile L P A n β t) θ m m), by
    have : IsProbabilityMeasure base := ((hc.facts 1 β one_pos hc.pos).1).2.1
    exact isProbabilityMeasure_tilted
      (integrable_compact (continuous_joint (P := P) (β := β) A n t m m).rexp)⟩

theorem law_eval (F : Field → ℂ) :
    stateEval (c.law A n m t) F = (∫ U, Real.exp (H U) ∂base)⁻¹ • ∫ U, F U * (Real.exp (H U) : ℂ) ∂base := by
  change (∫ U, F U ∂((gaugeFieldHaarMeasure (a:=1) one_pos).tilted H)) = _
  rw [integral_tilted,← integral_smul]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv]; ring

theorem law_eval_real (F : Field → ℝ) : stateEval (c.law A n m t) F = tilt base H F := by
  change (∫ U, F U ∂((gaugeFieldHaarMeasure (a:=1) one_pos).tilted H)) = _
  rw [integral_tilted,tilt,← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [smul_eq_mul]; ring)

theorem law_positive {F : Field → ℂ} (hF : Continuous F) (hs : reads L.firstRung F) :
    0 ≤ stateEval (c.law A n m t) (L.firstRung.conjReflectObservable F * F) := by
  rw [c.law_eval A n m t,Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr
    (integral_nonneg fun _ => (Real.exp_pos _).le))) (c.center_positive A n t m hF hs)

def original (c : Cylinder L P β) (A : L.SlabZeroGenerator) (n m : ℕ) (t : ℝ) : Law :=
  average (roots_nonempty L n m) (fun v => push v (c.law A n m t))

def atCenter (c : Cylinder L P β) (A : L.SlabZeroGenerator) (n m : ℕ) (t : ℝ)
    (x : Site × ℤ) : Law := push x.1 (c.law A n ((m:ℤ)-x.2).toNat t)

def centered (c : Cylinder L P β) (A : L.SlabZeroGenerator) (n m : ℕ) (t : ℝ) : Law :=
  average (grid_nonempty L n m) (c.atCenter A n m t)

theorem original_eval {F : Field → ℂ} (hf : IsBoundedObservable F) : stateEval (c.original A n m t) F =
      ((roots L n (m+1)).card:ℝ)⁻¹ • ∑ v ∈ roots L n (m+1), stateEval (c.law A n m t) ((shift v).actOn F) := by
  rw [original,average_eval _ _ hf]; simp_rw [eval_push]

theorem centered_pos {F : Field → ℂ} (hF : F ∈ halfSpaceContinuousLocal 1 L.firstRung.normal L.firstRung.level 1) :
    0 ≤ stateEval (c.centered A n m t) (L.firstRung.conjReflectObservable F * F) := by
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := c.facts 1 β one_pos c.pos
  have hr := hF.1; rw [halfSpaceObservables,hm.2.2.1] at hr
  have hc : Continuous (L.firstRung.conjReflectObservable F * F) :=
    (Complex.continuous_conj.comp (hF.2.2.2.comp (LatticeSymmetry.continuous_pullbackField _))).mul hF.2.2.2
  rw [centered,average_eval _ _ (IsBoundedObservable.of_continuous hc),Complex.real_smul]
  refine mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (Finset.sum_nonneg fun x hx => ?_)
  have hv := ((mem_ball L).mp (Finset.mem_product.mp hx).1).1
  rw [atCenter,eval_push]; let G := (shift x.1).actOn F
  have he : (shift x.1).actOn (L.firstRung.conjReflectObservable F * F) =
      L.firstRung.conjReflectObservable G * G := funext fun U => by
    change conj (F (L.firstRung.reflectSymmetry.pullbackField ((shift x.1).pullbackField U))) * _ =
      conj (F ((shift x.1).pullbackField (L.firstRung.reflectSymmetry.pullbackField U))) * _
    rw [parallel_commute L L.firstRung.reflectSymmetry _ rfl hv]; rfl
  rw [he]; apply c.law_positive A _ _ _ (hF.2.2.2.comp (LatticeSymmetry.continuous_pullbackField _))
  intro U V ha; apply hr.2; intro e he
  have hh := he.2 e (Set.mem_singleton e); rw [closedHalfSpace_one] at hh
  apply ha (e.translate x.1)
  change L.offset ≤ height L (e.initial+x.1) ∧ L.offset ≤ height L (e.terminal+x.1)
  rwa [h_add,h_add,show height L x.1 = 0 from hv.2,add_zero,add_zero]

theorem component (v : Site) {F : Field → ℂ} (h : IsBoundedObservable F) (ℓ : ℂ →L[ℝ] ℝ) :
    ℓ (stateEval (c.law A n m t) ((shift v).actOn F)) = tilt base H ((ℓ ∘ F) ∘ (shift v).pullbackField) := by
  rw [← c.law_eval_real A n m t]
  exact (ℓ.integral_comp_comm ((h.actOn (shift v)).integrable (c.law A n m t : Measure Field))).symm

local notation "B" => roots L n (m+1)

theorem source_mean :
    (stateEval (c.original A n m t) A.toFun).re = ((B).card:ℝ)⁻¹ * tilt base H (source B A.toFun) := by
  have hI (v : Site) := (A.mem_continuousLocal.1.actOn (shift v)).integrable (c.law A n m t : Measure Field)
  rw [c.original_eval A n m t A.mem_continuousLocal.1,Complex.smul_re,smul_eq_mul,
    Complex.re_sum,← c.law_eval_real A n m t]
  unfold stateEval source
  rw [integral_finsetSum _ (f:= fun g U => (A.toFun ((shift g).pullbackField U)).re) (fun g _ => (hI g).re)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => (integral_re (hI g)).symm)

theorem lower_ready (ha : (A.toFun + A.reflected) ∈ continuousLocalFunctions 1)
    {ν : Measure Field} (hν : ν ∈ subgroupInvariantGibbsClass one_pos β L.normalSublattice)
    (hθ : IsSymmetricUnder ν L.upperWallOfSlabZero.reflectSymmetry) : ∃ K : Finset Site,
    (∀ k ∈ K,k ∈ L.normalSublattice) ∧ ∃ C : ℝ, ∀ n m : ℕ, ∀ t : ℝ, 0 < t → ((bad (roots L n (m+1)) K).card:ℝ) ≤
    2*t^2*(roots L n (m+1)).card → (stateEval ν A.toFun).re ≤ (stateEval (c.original A n m t) A.toFun).re + C*t := by
  obtain ⟨K,hK,C,hC⟩ := finite_bound c.facts c.pos A ha hν hθ c.reps c.reflected
  refine ⟨K,hK,|C|,fun n m t ht hb => ?_⟩
  have hu := hC _ (root_period L (n:=n) (m:=m+1)) t; rw [← c.joint_stack A n t m,c.pair A n t m] at hu
  have hp : 0 < ((roots L n (m+1)).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (roots_nonempty L n m)
  rw [c.source_mean]; apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_inv_cancel_left₀ hp.ne']; apply le_of_mul_le_mul_left _ ht
  linarith only [hu,(mul_le_mul (le_abs_self C) hb (Nat.cast_nonneg _) (abs_nonneg C))]

theorem translation_bound {v : Site} {δ : ℝ} (hc : ((bad B {v}).card:ℝ) ≤ δ*(B).card)
    {F : Field → ℂ} (hf : IsBoundedObservable F) {M : ℝ} (hm : ∀ U, ‖F U‖ ≤ M) :
    ‖stateEval (c.original A n m t) ((shift v).actOn F) - stateEval (c.original A n m t) F‖ ≤ 2*δ*M := by
  let f := fun g => stateEval (c.law A n m t) ((shift g).actOn F)
  rw [c.original_eval _ _ _ _ (hf.actOn (shift v)),c.original_eval _ _ _ _ hf]; simp_rw [← shift_actOn_add]
  exact shift_discard (roots_nonempty L n m) v hc ((norm_nonneg _).trans (hm (trivialField 1)))
    f (fun _ => norm_state _ (fun _ => hm _))

theorem local_ready (ha : (A.toFun + A.reflected) ∈ continuousLocalFunctions 1)
    (W : LinkWindow 1) {F : Field → ℂ} (hf : F ∈ continuousLocalFunctions 1) :
    ∃ K : Finset Site, (∀ k ∈ K, k ∈ L.normalSublattice) ∧ ∃ M D C : ℝ, ∀ n m : ℕ, ∀ t : ℝ,
      ((bad (roots L n (m+1)) K).card:ℝ) ≤ 2*t^2*(roots L n (m+1)).card →
      ‖stateEval (c.original A n m t) (W.conditionalExpectation one_pos β F) -
        stateEval (c.original A n m t) F‖ ≤ M*(Real.exp (|t| * C) - 1) + 2*t^2*D := by
  obtain ⟨hfield,h,hW,-,-,-,hmeas,-⟩ := c.facts 1 β one_pos c.pos
  obtain ⟨R₀,hR₀,hfin,hdep⟩ := (hmeas.2.2.2 _ ha.1).mp ha.2.1
  let R' : LinkWindow 1 := ⟨hfin.toFinset,fun _ he => hR₀ (hfin.mem_toFinset.mp he)⟩
  have hd : DependsOnlyOn (↑R'.links) (A.toFun + A.reflected) :=
    fun U V he => hdep U V fun b hb => he b (hfin.mem_toFinset.mpr hb)
  obtain ⟨b₀,hB⟩ := ha.1.2
  have hb : 0 ≤ b₀ := (norm_nonneg _).trans (hB (trivialField 1))
  obtain ⟨K,hK,hk⟩ := local_density h c.transport c.reps c.reflected hb hd hB W
  let C := (W.links.card:ℝ) * R'.links.card * (2*b₀)
  obtain ⟨-, -, hw, -⟩ := hW W
  let G := W.conditionalExpectation one_pos β F
  obtain ⟨M,hM⟩ := hf.1.2; obtain ⟨R,hR⟩ := (hw F hf).1.2
  have hm := (norm_nonneg _).trans (hM (trivialField 1))
  have hr := (norm_nonneg _).trans (hR (trivialField 1))
  refine ⟨K,hK,M,R+M,C,fun n m t hb => ?_⟩
  rw [c.original_eval _ _ _ _ (hw F hf).1,c.original_eval _ _ _ _ hf.1,← smul_sub,← Finset.sum_sub_distrib]
  have he : 0 ≤ M * (Real.exp (|t| * C) - 1) := mul_nonneg hm (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  refine discard (roots_nonempty L n m) (Finset.filter_subset _ _) hb (add_nonneg hr hm) he _
    (fun g _ => (norm_sub_le _ _).trans (add_le_add (norm_state _ (fun _ => hR _))
      (norm_state _ (fun _ => hM _)))) (fun g hg hn => ?_)
  let p := c.law A n m t; let f := (shift g).actOn G - (shift g).actOn F
  have hh : stateEval p ((shift g).actOn G) - stateEval p ((shift g).actOn F) =
      stateEval p f := (integral_sub' (((hw F hf).1.actOn (shift g)).integrable (p : Measure Field))
        ((hf.1.actOn (shift g)).integrable (p : Measure Field))).symm
  rw [hh,c.law_eval A n m t,norm_smul]
  have : IsProbabilityMeasure base := hfield.2.1
  have hz := (c.partition A n t (a:=m) (b:=m) (m:=m) (by omega)).trans_gt (Z_pos (profile_cont L A n β t) m)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_le_iff₀ hz,mul_comm]
  let H₀ := jointLog (profile L P A n β t) θ m m; have hc : Continuous H₀ := continuous_joint A n t m m
  have ht : Continuous (shift (-g)).pullbackField := LatticeSymmetry.continuous_pullbackField _
  have he := hk _ (root_period L) g hg hn β t; rw [← c.joint_stack A n t m] at he
  change ‖∫ U, (W.conditionalExpectation one_pos β F ((shift g).pullbackField U) -
      F ((shift g).pullbackField U)) * (Real.exp (H₀ U) : ℂ) ∂base‖ ≤
    M * (Real.exp (|t| * C) - 1) * (∫ U, Real.exp (H₀ U) ∂base)
  rw [← (shift_pres hfield (-g)).map_eq,(shift_embedding (-g)).integral_map, (shift_embedding (-g)).integral_map]
  simpa only [shift_cancel, Function.comp_apply] using gibbs_error W c.facts c.pos (hc.comp ht) he hf hM
end Cylinder

theorem Cylinder.sizes {L : MirrorLadder} {P : Finset Face} {β : ℝ} (c : Cylinder L P β)
    (A : L.SlabZeroGenerator) (q i : ℕ) {t : ℝ} (ht : 0 < t) : ∃ n m : ℕ, (∀ K ⊆ neighbors L (q+i),
    ((bad (roots L n (m+1)) K).card:ℝ) ≤ 2*t^2 * (roots L n (m+1)).card) ∧ ∀ F ∈ continuousLocalFunctions 1,
    ∀ M : ℝ, (∀ U, ‖F U‖ ≤ M) → M ≤ i → (∀ v ∈ parallel L, reads L.firstRung ((shift (v+(i:ℤ) • d L)).actOn F)) →
    ‖stateEval (c.original A n m t) F - stateEval (c.centered A n m t) F‖ ≤ t + t*(M+M) := by
  obtain ⟨n,-,hn⟩ := shell L (q+i) (sq_pos_of_pos ht)
  obtain ⟨N,hN⟩ := c.interior A n t i ht
  let k := N+i+1
  obtain ⟨a,ha⟩ := exists_nat_gt (((q+i:ℕ):ℝ)/t^2)
  obtain ⟨b,hb⟩ := exists_nat_gt ((k:ℝ)/t)
  let m := q+i+k+a+b
  have aux {x y : ℝ} (hy : 0 < y) {u : ℕ} (hu : x / y < u) (hle : u ≤ m) : x ≤ y * ((m:ℝ)+1) := by
    rw [mul_comm]
    exact (div_le_iff₀ hy).mp (hu.le.trans ((Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right zero_le_one)))
  have hs := aux (sq_pos_of_pos ht) ha (by unfold m; omega)
  rw [← Nat.cast_succ] at hs
  refine ⟨n, m, hn _ (by unfold m; omega) hs, fun F hF M hM hj hr => ?_⟩
  have hk : k ≤ m := by unfold m; omega
  obtain ⟨E,hE,he,hi⟩ := ends L n m k hk (aux ht hb (by unfold m; omega))
  have hM' := (norm_nonneg _).trans (hM (trivialField 1))
  rw [c.original_eval _ _ _ _ hF.1,roots_grid,roots,Finset.sum_image (roots_inj _ _ _),
      Cylinder.centered,average_eval _ _ hF.1,← smul_sub,← grid,← Finset.sum_sub_distrib]
  refine discard (grid_nonempty L n m) hE he (add_nonneg hM' hM') (by positivity) _
    (fun x _ => (norm_sub_le _ _).trans (add_le_add (norm_state _ (fun _ => hM _))
      (norm_state _ hM))) (fun x hx hn => ?_)
  have hv := ((mem_ball L).mp (Finset.mem_product.mp hx).1).1
  obtain ⟨hu,hw⟩ := hi x hx hn; unfold k at hu hw; rw [Cylinder.atCenter,eval_push]
  obtain ⟨ℓ,hℓ,hz⟩ := exists_dual_vector'' ℝ (stateEval (c.law A n m t) ((shift (x.1 + x.2 • d L)).actOn F) -
    stateEval (c.law A n ((m:ℤ)-x.2).toNat t) ((shift x.1).actOn F))
  have hdual := hN m i x.2 (by omega) (by omega) x.1 (ℓ ∘ F) (ℓ.continuous.comp hF.2.2)
    (fun y => by
      rw [Function.comp_apply, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hℓ).trans ((hM y).trans hj)))
    (fun U V hh => congrArg ℓ (hr x.1 hv U V hh))
  rw [← c.component _ _ _ _ _ hF.1, ← c.component _ _ _ _ _ hF.1, ← map_sub, hz] at hdual; simpa using hdual

/-- Two empirical averages. The original samples have controlled boundary and
translation errors. Centering each sample at its own rung gives exact positivity.
Their local agreement uses a common doubled half, including on tests crossing a wall. -/
theorem folded (hE : ElementaryLatticeFacts) (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1)
    (hc : LinksAndCutPlaquettesAtLevel) : SymmetricFoldedStateBound := by
  intro β hβ L A ha ν hν hθ; obtain ⟨P,hr,hp⟩ := layer_section L
  have c : Cylinder L P β := ⟨hE,ht,hc,hβ,hr,hp⟩
  obtain ⟨K,hK,C,hC⟩ := c.lower_ready A ha hν hθ
  obtain ⟨q,hq⟩ := eventually_atTop.1 (eventually_contains L K hK); let t (i : ℕ) := 1 / ((i:ℝ)+1)
  have hp (i) : 0 < t i := by unfold t; positivity
  have hz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n m hs hag using fun i => c.sizes A q i (hp i)
  let B i := roots L (n i) (m i+1)
  have hb (S : Finset Site) (hS : ∀ v ∈ S, v ∈ L.normalSublattice) :
      ∀ᶠ i in atTop, ((bad (B i) S).card:ℝ) ≤ 2*(t i)^2 * (B i).card := by
    obtain ⟨a,ha⟩ := eventually_atTop.1 (eventually_contains L S hS)
    exact (eventually_ge_atTop a).mono fun i hi => hs i S (ha (q+i) (by omega))
  let orig (i : ℕ) := c.original A (n i) (m i) (t i)
  let centered (i : ℕ) := c.centered A (n i) (m i) (t i)
  obtain ⟨Q, φ, hφ, hQ⟩ := GaugeField.tendsto_subseq centered; let ρ := (Q : Measure Field)
  have ce (F : Field → ℂ) (hF : Continuous F) : Tendsto (fun j => stateEval (centered (φ j)) F) atTop
    (𝓝 (stateEval ρ F)) := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hQ
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  have agree (F) (hF : F ∈ continuousLocalFunctions 1) :
      Tendsto (fun i => stateEval (orig i) F - stateEval (centered i) F) atTop (𝓝 0) := by
    obtain ⟨M,hM⟩ := hF.1.2
    obtain ⟨j,hj⟩ := Cylinder.above L (hE 1 β one_pos hβ).2.2.2.1 hF
    have hm : ∀ᶠ i : ℕ in atTop, M ≤ (i:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop M
    have he := hz.add (hz.mul_const (M+M)); rw [zero_mul,add_zero] at he
    exact squeeze_zero_norm' (((eventually_ge_atTop j).and hm).mono fun i hi =>
      hag i F hF M hM hi.2 (hj i hi.1)) he
  have se (F) (hF : F ∈ continuousLocalFunctions 1) :
      Tendsto (fun j => stateEval (orig (φ j)) F) atTop (𝓝 (stateEval ρ F)) := by
    have hg := ((agree F hF).comp hφ.tendsto_atTop).add (ce F hF.2.2)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hg
  have same (F G) (hF : F ∈ continuousLocalFunctions 1) (hG : G ∈ continuousLocalFunctions 1)
    (hFG : Tendsto (fun i => stateEval (orig i) F - stateEval (orig i) G) atTop (𝓝 0)) : stateEval ρ F =
    stateEval ρ G := sub_eq_zero.mp (tendsto_nhds_unique ((se F hF).sub (se G hG)) (hFG.comp hφ.tendsto_atTop))
  obtain ⟨-, -, hW, -, -, -, -, hsym⟩ := hE 1 β one_pos hβ
  refine ⟨ρ, ⟨⟨Q.property, @fun W F hF => ?_⟩, @fun v hv => ?_⟩, @fun F hF => ?_, ?_⟩
  · obtain ⟨-, -, hw, -⟩ := hW W; refine same _ _ (hw F hF) hF ?_
    obtain ⟨S,hS,M,D,R,hu⟩ := c.local_ready A ha W hF
    have he := (((hz.abs.mul_const R).rexp.sub_const 1).const_mul M).add (((hz.pow 2).const_mul 2).mul_const D)
    rw [show (0:ℝ)^2 = 0 by norm_num,abs_zero,zero_mul,Real.exp_zero,
      sub_self,mul_zero,mul_zero,zero_mul,add_zero] at he
    exact squeeze_zero_norm' ((hb S hS).mono fun i hi => hu _ _ _ hi) he
  · have hr := hsym (shift v); refine (hr.2.2.2 ρ Q.property).2.2.mpr (fun F hF => ?_)
    have hg : (shift v).actOn F ∈ continuousLocalFunctions 1 := by rw [← hr.2.1]; exact Set.mem_image_of_mem _ hF
    refine same _ _ hg hF ?_
    obtain ⟨M,hM⟩ := hF.1.2; have he := (((hz.pow 2).const_mul 2).const_mul 2).mul_const M
    rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero,mul_zero,zero_mul] at he
    have hv' : ∀ g ∈ ({v} : Finset Site), g ∈ L.normalSublattice := fun _ hg => (Finset.mem_singleton.mp hg).symm ▸ hv
    exact squeeze_zero_norm' ((hb _ hv').mono fun i hi =>
      c.translation_bound A _ _ _ hi hF.1 hM) he
  · have hf : Continuous (L.firstRung.conjReflectObservable F * F) :=
      (Complex.continuous_conj.comp (hF.2.2.2.comp L.firstRung.reflectSymmetry.continuous_pullbackField)).mul hF.2.2.2
    exact ge_of_tendsto' (ce _ hf) (fun j => c.centered_pos A (n (φ j)) (m (φ j)) (t (φ j)) hF)
  · have he := ((Complex.continuous_re.tendsto _).comp
      (se A.toFun A.mem_continuousLocal)).add ((hz.const_mul C).comp hφ.tendsto_atTop)
    rw [mul_zero, add_zero] at he
    exact ge_of_tendsto' he fun j =>
      hC (n (φ j)) (m (φ j)) _ (hp (φ j)) (hs (φ j) K (hq (q+φ j) (Nat.le_add_right _ _)))
end YangMills.Construction.NormalFamilies.OpenCylinder
end
