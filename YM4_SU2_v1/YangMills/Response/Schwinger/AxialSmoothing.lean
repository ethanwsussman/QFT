import YangMills.Response.Schwinger.ExpansionTranslationsContinuityAndSmearingOfTheInsertionValueProof
import YangMills.Continuum.Symmetry.LawOfTheTopFrequencies
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.AxialSmoothing
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Metric
section
open SpectralPoint
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
theorem T_mul (hσ : σ.ConeCondition) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T σ s * T σ t = T σ (s+t) := by
  have e : time s + time t = time (s+t) := by funext i; fin_cases i <;> simp [time]
  have h := hσ.add ![0,0,0,s] ![0,0,0,t] hs ht
  rw [← DirectSpectrum.axis_eq,← DirectSpectrum.axis_eq] at h; exact h.trans (congrArg σ.coneOp e)
theorem T_sub (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 < t) {x : R4} (hx : 0 ≤ x 3) (hx' : ‖x‖ ≤ t/1024)
    (u : σ.space) : ‖T σ t u - T σ t (σ.coneOp (ofRealPoint x) u)‖ ≤ (1/32) * ‖T σ (t/2) u‖ := by
  have hhalf : 0 < t/2 := half_pos ht
  let a := time (t/2); let b := ofRealPoint x
  have hn : dist (a+b) a ≤ t/1024 := by
    rw [dist_eq_norm_sub,add_sub_cancel_left]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ t/1024)).mpr fun i => by
      simpa [b,ofRealPoint] using (norm_le_pi_norm x i).trans hx'
  have he : ‖σ.coneOp a - σ.coneOp (a+b)‖ ≤ (1:ℝ)/32 := by
    refine (near_time σ hσ hhalf (hn.trans_lt (by linarith))).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_; field_simp; norm_num
  have ht' : T σ t = σ.coneOp a * σ.coneOp a := by
    rw [show σ.coneOp a = T σ (t/2) from rfl,T_mul σ hσ hhalf.le hhalf.le,add_halves]
  have hab := hσ.add ![0,0,0,t/2] x hhalf.le hx
  have hba := hσ.add x ![0,0,0,t/2] hx hhalf.le; rw [← DirectSpectrum.axis_eq] at hab hba
  change σ.coneOp a * σ.coneOp b = σ.coneOp (a+b) at hab
  change σ.coneOp b * σ.coneOp a = σ.coneOp (b+a) at hba
  have hc' : σ.coneOp a * σ.coneOp b = σ.coneOp b * σ.coneOp a := by rw [hab,hba,add_comm]
  have heq : T σ t * σ.coneOp b = σ.coneOp (a+b) * σ.coneOp a := by rw [ht',mul_assoc,hc',← mul_assoc,hab]
  change ‖T σ t u - (T σ t * σ.coneOp b) u‖ ≤ _
  rw [heq,ht']; exact (σ.coneOp a - σ.coneOp (a+b)).le_of_opNorm_le he (T σ (t/2) u)
def avg (v : σ.space) (u : σ.space) (f : R4 → ℝ) := ∫ x, (f x : ℂ) * ⟪v, σ.coneOp (ofRealPoint x) u⟫_ℂ
def Swaps (u v : σ.space) (f g : R4 → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → let w := (T σ t).adjoint (T σ t u); avg σ w u g = avg σ w v f
theorem avg_le (hσ : σ.ConeCondition) (u v : σ.space) {f : R4 → ℝ} (hf : Integrable f) (hf₀ : tsupport f ⊆ upperHalf) :
    ‖avg σ v u f‖ ≤ (∫ x, ‖f x‖) * ‖v‖ * ‖u‖ := by
  rw [← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hf.norm.mul_const _).mul_const _) (ae_of_all _ fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  have hn : 0 ≤ x 3 := le_of_lt (hf₀ (subset_tsupport _ hx))
  have he := hσ.bound (ofRealPoint x) (by simpa using hn)
  rw [norm_mul,Complex.norm_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((σ.coneOp _).le_of_opNorm_le he _).trans (by simp)) (norm_nonneg _))) (norm_nonneg _)

theorem approx (hσ : σ.ConeCondition) (u w : σ.space) {g : R4 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hg₀ : tsupport g ⊆ upperHalf) (hgpos : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 < t) (hg' : ∀ x, g x ≠ 0 → ‖x‖ ≤ t/1024) :
    ‖(↑(∫ x, g x) : ℂ) * ⟪w,T σ t u⟫_ℂ - avg σ ((T σ t).adjoint w) u g‖ ≤
      (∫ x, g x) * (‖w‖ * ((1/32) * ‖T σ (t/2) u‖)) := by
  let A (x : R4) : ℂ := (g x : ℂ) * ⟪(T σ t).adjoint w, σ.coneOp (ofRealPoint x) u⟫_ℂ
  have hR : Continuous (ofRealPoint : R4 → _) := by unfold ofRealPoint; fun_prop
  have hA : ContinuousOn A (tsupport g) := by
    have hT : ContinuousOn (fun z => σ.coneOp z u) {z | 0 < coneMargin z} := fun z hz =>
      ((hσ.diff z hz).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    exact (Complex.continuous_ofReal.comp hg).continuousOn.mul (continuousOn_const.inner (hT.comp hR.continuousOn
      fun x hx => show 0 < coneMargin _ from by rw [ofReal_margin]; exact hg₀ hx))
  have hi : Integrable A := by
    refine (integrableOn_iff_integrable_of_support_subset (f := A) (μ := volume) (s := tsupport g) ?_).mp
      (hA.integrableOn_compact hgc)
    exact @fun x hx => subset_tsupport _ (fun h => hx (by simp [A,h]))
  unfold A at hi; rw [← integral_complex_ofReal, ← integral_mul_const, avg, ← integral_mul_const, ← integral_sub]
  rotate_left
  · exact (hg.integrable_of_hasCompactSupport hgc).ofReal.mul_const _
  · exact hi
  refine norm_integral_le_of_norm_le ((hg.integrable_of_hasCompactSupport hgc).mul_const _) (ae_of_all _ fun x => ?_)
  by_cases hx : g x = 0
  · simp [hx]
  rw [← mul_sub,ContinuousLinearMap.adjoint_inner_left,← inner_sub_right,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (hgpos x)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T_sub σ hσ ht (le_of_lt (hg₀ (subset_tsupport _ hx))) (hg' x hx) u)
      (norm_nonneg _))) (hgpos _)
theorem step (hσ : σ.ConeCondition) (u v : σ.space) {f g : R4 → ℝ} (hf : Integrable f) (hf₀ : tsupport f ⊆ upperHalf)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg₀ : tsupport g ⊆ upperHalf) (hgpos : ∀ x, 0 ≤ g x)
    {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (hd' : t ≤ 2048*d) (hg' : ∀ x, g x ≠ 0 → ‖x‖ ≤ t/1024) (hgI : ∫ x, g x = d^4)
    (hs : Swaps σ u v f g) : t^4 * ‖T σ t u‖ ≤ 2048^4 * (∫ x, ‖f x‖) * ‖v‖ + ((t/2)^4 * ‖T σ (t/2) u‖) / 2 := by
  let w := T σ t u
  have hw : ‖(T σ t).adjoint w‖ ≤ ‖w‖ := by
    have h : ‖(T σ t).adjoint‖ ≤ 1 := by simpa using T_le σ hσ ht.le
    simpa using (T σ t).adjoint.le_of_opNorm_le h w
  have hi : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  have hB := (avg_le σ hσ v ((T σ t).adjoint w) hf hf₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hi) (norm_nonneg _))
  have hA := approx σ hσ u w hg hgc hg₀ hgpos ht hg'; rw [hgI,hs t ht] at hA
  have h := (norm_le_norm_sub_add ((↑(d^4 : ℝ) : ℂ) * ⟪w,w⟫_ℂ) (avg σ ((T σ t).adjoint w) v f)).trans (add_le_add hA hB)
  rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (by positivity),inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  by_cases hw0 : ‖w‖ = 0
  · rw [show ‖T σ t u‖ = 0 from hw0,mul_zero]; positivity
  have h' : d^4 * (‖w‖ - (1/32)*‖T σ (t/2) u‖) ≤ (∫ x, ‖f x‖) * ‖v‖ := by
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)); linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d^4)
  have hh := mul_le_mul_of_nonneg_left h' (pow_nonneg ht.le 4)
  have hh' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hd' 4) (mul_nonneg hi (norm_nonneg v))
  dsimp only [w] at hh; linarith
private theorem exists_dyadic_width {a : ℝ} (ha : 0 < a) (N : ℕ) (haN : a < (1 / 2 : ℝ) ^ N) :
    ∃ n : ℕ, N ≤ n ∧ (1 / 2 : ℝ) ^ n ≤ a ∧ a ≤ 2 * (1 / 2 : ℝ) ^ n := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one ha
    (haN.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  refine ⟨n+1, ?_, hlo.le, ?_⟩
  · exact le_of_not_ge fun h => (hlo.trans haN).not_ge (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  · rw [pow_succ]; linarith
theorem bootstrap {F : ℝ → ℝ} {δ C K : ℝ} (h : ∀ t ∈ Ioo 0 δ, F t ≤ C/2 + F (t/2)/2)
    (hb : ∀ t ∈ Ioo 0 δ, F t ≤ K) : ∀ t ∈ Ioo 0 δ, F t ≤ C := fun t ht => by
  let A := F '' Ioo 0 δ
  have hA : BddAbove A := ⟨K, Set.forall_mem_image.2 hb⟩
  have hu : sSup A ≤ C/2 + sSup A/2 := by
    refine csSup_le ⟨F t, Set.mem_image_of_mem F ht⟩ ?_; rintro _ ⟨s, hs, rfl⟩
    have hhalf : s/2 ∈ Ioo 0 δ := ⟨half_pos hs.1, (half_lt_self hs.1).trans hs.2⟩
    exact (h s hs).trans (by gcongr; exact le_csSup hA (Set.mem_image_of_mem F hhalf))
  exact (le_csSup hA (Set.mem_image_of_mem F ht)).trans (by linarith)
structure Witness (v : ℕ → σ.space) (g : ℕ → R4 → ℝ) : Prop where
  cont : ∀ n, Continuous (g n)
  compact : ∀ n, HasCompactSupport (g n)
  pos : ∀ n, tsupport (g n) ⊆ upperHalf
  nn : ∀ n x, 0 ≤ g n x
  radius : ∀ n x, g n x ≠ 0 → ‖x‖ ≤ (1/2 : ℝ)^n
  mass : ∀ n, ∫ x, g n x = ((1/2 : ℝ)^n)^4
  decay : Tendsto (fun n => ‖v n‖) atTop (𝓝 0)
theorem uniform (hσ : σ.ConeCondition) {v : ℕ → σ.space} {g : ℕ → R4 → ℝ} (hG : Witness σ v g)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ u : σ.space, ∀ f : R4 → ℝ, Integrable f → tsupport f ⊆ upperHalf →
      (∀ n, Swaps σ u (v n) f (g n)) → ∀ t ∈ Ioo 0 δ, t^4 * ‖T σ t u‖ ≤ ε * ∫ x, ‖f x‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hG.decay.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε / (2 * 2048^4))))
  let δ := 1024 * (1/2 : ℝ)^N; refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  intro u f hf hf₀ hs; have hi : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  apply bootstrap (K:=δ^4 * ‖u‖)
  · intro t ht
    obtain ⟨n, hn, hn₁, hn₂⟩ := exists_dyadic_width (div_pos ht.1 (by norm_num : (0:ℝ) < 1024)) N (by
      have htt := ht.2; unfold δ at htt; linarith)
    have hh := step σ hσ u (v n) hf hf₀ (hG.cont n) (hG.compact n) (hG.pos n) (hG.nn n) ht.1
      (by positivity : 0 < (1/2 : ℝ)^n) (by linarith) (fun x hx => (hG.radius n x hx).trans hn₁) (hG.mass n) (hs n)
    refine hh.trans (add_le_add ?_ le_rfl); linarith [mul_le_mul_of_nonneg_left (le_of_lt (hN n hn)) hi]
  · exact @fun t ht => mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2.le _)
      (((T σ t).le_of_opNorm_le (T_le σ hσ ht.1.le) u).trans (by simp)) (norm_nonneg _) (by positivity)
end
open RealPlane ForwardTube
open SpectralPoint (planeEmbed coneMargin)
variable {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
def gap (z : ℂ × ℂ) : ℝ := z.1.re - |z.2.im|
@[simp] theorem margin_plane (z : ℂ × ℂ) : coneMargin (planeEmbed z) = gap z := by
  simp [gap,coneMargin,planeEmbed,SpectralPoint.spatialComplex,Fin.sum_univ_three]
@[simp] theorem gap_sub (z : ℂ × ℂ) (t : ℝ) : gap (z - timeTranslate t) = gap z - t := by
  simp [gap,timeTranslate];ring
@[simp] theorem gap_time (t : ℝ) : gap (timeTranslate t) = t := by simp [gap,timeTranslate]
theorem memTube {z : ℂ × ℂ} (hz : 0 < gap z) : z ∈ forwardTube := by
  have he := abs_lt.mp (sub_pos.mp hz)
  simp [forwardTube,lightConePlus,lightConeMinus]
  constructor <;> linarith [he.1,he.2]
def V (η : ℝ) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+) (ψ : realLabels) (z : ℂ × ℂ) : d.base.sigma.space :=
  d.mollifierVector η ρ j (fun _ : Fin 1 => ψ) (fun _ => z)
theorem V_le {η : ℝ} (hη : 0 < η) (ρ : ℕ+ → RealPlane → ℝ) (j : ℕ+) (ψ : realLabels) {z : ℂ × ℂ} (hz : η ≤ gap z) :
    ‖V d η ρ j ψ z‖ ≤ ‖T d.base.sigma (η/2) (V d η ρ j ψ (timeTranslate (η/2)))‖ := by
  let σ := d.base.sigma
  have he : planeEmbed (timeTranslate (η/2) - timeTranslate (η/4)) = time (η/4) := funext fun i => by
    fin_cases i <;> simp [time,timeTranslate,planeEmbed] <;> ring
  have hd := d.base.cone.damp (planeEmbed (z - timeTranslate (η/4))) (η/2+η/4)
    (by positivity) (by rw [margin_plane,gap_sub]; linarith)
  simp only [V,PlaneDataWithAperture.mollifierVector,EuclidFunctionalWithRecon.productVec,
    EuclidFunctionalWithRecon.alternatingVec,EuclidFunctionalWithRecon.productArgs,Fin.val_zero,
    ↓reduceDIte,EuclidFunctionalWithRecon.wedgeIntegralOp,he]
  change ‖σ.coneOp _ _‖ ≤ ‖T σ (η/2) (T σ (η/4) _)‖
  rw [← mul_apply_eq_comp (T σ (η/2)) (T σ (η/4)),T_mul σ d.base.cone (by positivity) (by positivity)]
  exact hd _
theorem memOne {η : ℝ} (hη : 0 < η) {z : ℂ × ℂ} (hz : η ≤ gap z) : (fun _ : Fin 1 => z) ∈ shiftedForwardTube 1 η := by
  refine ⟨fun _ => memTube ?_,fun i hi => False.elim (by omega)⟩
  rw [gap_sub];linarith
theorem mollified_le (hM : MollifierInnerAtComplexPoints.Holds) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {ρ : ℕ+ → RealPlane → ℝ} (hρ : d.IsRadialMollifier η ρ) (j : ℕ+) (ψ : realLabels)
    {z : ℂ × ℂ} (hz : 2*η ≤ gap z) : ‖d.mollifiedKernel η ρ (fun _ : Fin (1+1) => ψ.1) j (fun _ => z)‖ ≤
      ‖T d.base.sigma (η/2) (V d η ρ j ψ (timeTranslate (η/2)))‖^2 := by
  have hx : η ≤ gap (timeTranslate η) := by simp
  have hy : η ≤ gap (z - timeTranslate η) := by rw [gap_sub];linarith
  have h := hM m S d η ⟨hη,hη'⟩ ρ hρ j 1 1 le_rfl (fun _ => ψ) (fun _ => ψ)
    _ (memOne hη hx) _ (memOne hη hy)
  have hargs : gramKernelArgs (fun _ : Fin 1 => timeTranslate η)
      (fun _ : Fin 1 => z - timeTranslate η) = fun _ => z := funext fun i => by
    rw [show i = 0 by omega]; change z - timeTranslate η - -tubeStar (timeTranslate η) = z
    rw [show tubeStar (timeTranslate η) = timeTranslate η by simp [tubeStar,timeTranslate],
      sub_neg_eq_add, sub_add_cancel]
  have hLab : (fun k : Fin (1+1) =>
      ((gramLabelOrder (fun _ : Fin 1 => ψ) (fun _ : Fin 1 => ψ) k) : RealPlane → ℝ)) =
      fun _ => ψ.1 := by funext i; fin_cases i <;> rfl
  have heq : ⟪V d η ρ j ψ (timeTranslate η), V d η ρ j ψ (z - timeTranslate η)⟫_ℂ =
      d.mollifiedKernel η ρ (fun _ : Fin (1+1) => ψ.1) j (fun _ => z) := by
    refine h.trans ?_
    rw [PlaneDataWithAperture.mollifierGramValue,dif_pos (by decide),hargs]; congr 1
  rw [← heq,pow_two]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (V_le d hη _ _ _ hx)
    (V_le d hη _ _ _ hy) (norm_nonneg _) (norm_nonneg _))
def K (S : ConnFamily) (ψ : realLabels) (z : ℂ × ℂ) := planeKernel S (q:=1) (fun _ => ψ) (fun _ => z)
theorem kernel_le (hM : MollifierInnerAtComplexPoints.Holds) (hP : PlaneKernelProps.Holds) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1) {ρ : ℕ+ → RealPlane → ℝ} (hρ : d.IsRadialMollifier η ρ) (ψ : realLabels) {z : ℂ × ℂ} (hz : 2*η ≤
    gap z) {C : ℝ} (hC : ∀ j, ‖T d.base.sigma (η/2) (V d η ρ j ψ (timeTranslate (η/2)))‖ ≤ C) : ‖K S ψ z‖ ≤ C^2 := by
  have hz' : (fun _ : Fin 1 => z) ∈ shiftedForwardTubePow 1 η := fun i _ =>
    ⟨z - timeTranslate (η/2),memTube (by rw [gap_sub]; linarith),add_sub_cancel _ _⟩
  have h := (hP m S d 1 le_rfl (fun _ => ψ)).tendsto η hη hη' ρ hρ (fun _ => z) hz'; apply le_of_tendsto h.norm
  exact Eventually.of_forall fun j => (mollified_le d hM hη hη' hρ j ψ hz).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hC j) _)
def TestLink (ψ : realLabels) (v : ℕ → d.base.sigma.space) (g : ℕ → R4 → ℝ) (L : ℝ) : Prop := ∀ η : ℝ, 0 <
    η → η ≤ 1 → ∃ ρ, d.IsRadialMollifier η ρ ∧ ∀ j : ℕ+, ∃ f : R4 → ℝ, Integrable f ∧ tsupport f ⊆
    upperHalf ∧ (∫ x, ‖f x‖) ≤ L ∧ ∀ n, Swaps d.base.sigma (V d η ρ j ψ (timeTranslate (η/2))) (v n) f (g n)
theorem kernel_decay (hM : MollifierInnerAtComplexPoints.Holds) (hP : PlaneKernelProps.Holds)
    {v : ℕ → d.base.sigma.space} {g : ℕ → R4 → ℝ} (hG : Witness d.base.sigma v g)
    {ψ : realLabels} {L : ℝ} (hL : 0 < L) (hlink : TestLink d ψ v g L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, ∀ z, r ≤ gap z → r^8 * ‖K S ψ z‖ ≤ ε := by
  let c := Real.sqrt ε / (256*L)
  have hc' : 0 < c := by dsimp [c];positivity
  obtain ⟨δ,hδ,hδ'⟩ := uniform d.base.sigma d.base.cone hG hc'
  refine ⟨min (4*δ) 2,by positivity,fun r hr z hz => ?_⟩
  have hr0 := hr.1
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr.2
  have hη : 0 < r/2 := half_pos hr0; have hη' : r/2 ≤ 1 := by linarith
  obtain ⟨ρ,hρ,hf⟩ := hlink (r/2) hη hη'
  have hb : ‖K S ψ z‖ ≤ (Real.sqrt ε / r^4)^2 := by
    refine kernel_le d hM hP hη hη' hρ ψ (by linarith) fun j => ?_
    obtain ⟨f,hfi,hfs,hfl,hfw⟩ := hf j
    have hv := (hδ' _ _ hfi hfs hfw (r/2/2) ⟨by positivity,by linarith⟩).trans (mul_le_mul_of_nonneg_left hfl hc'.le)
    rw [show c * L = Real.sqrt ε / 256 by dsimp [c];field_simp] at hv
    apply (le_div_iff₀ (by positivity : 0 < r^4)).mpr; linarith
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r^8)).trans ?_
  rw [div_pow,Real.sq_sqrt hε.le,← pow_mul]; field_simp; exact le_rfl

end YangMills.Construction.EuclideanFunctionals.AxialSmoothing
end
