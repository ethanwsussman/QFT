import Solution.Renormalization.Sampling.MarkedProducts  import Solution.Fluctuations.Moments.BlockLaw
/-! Only a curvature moment and the probability of missing the good set are needed in the logarithmic window. The exceptional observable is estimated on the actual scored law. -/  section  open MeasureTheory ProbabilityTheory  namespace YangMills.Construction.MomentLaw.MarkedLevel  open TorusFields TorusLumps WeightedResponses Classical
noncomputable def tailBudget (A M K : ℝ) := M + K + ((1 + A * 16)^8)^2 * K
variable {k : ℕ} {x A M K r : ℝ}
private theorem product_bound {v Q : Fin k → ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 2*x^((1:ℝ)/100)) {J : Finset (Fin k)} (hm : J.card ≤ 8) (hQ : ∀ i, 1 ≤ Q i) (hv : ∀ i, |v i| ≤ A*r^4*Q i) : |∏ i ∈ J, v i| ≤ (1+A*16)^8 * x^2 * ∏ i ∈ J, Q i := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₁ : r^4 ≤ 16*x^((1:ℝ)/4) := (pow_le_pow_left₀ hr hr' 4).trans (by
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
    exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity) (by norm_num))
  let D := (1+A*16)*x^((1:ℝ)/4); have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (Real.one_le_rpow hx (by norm_num)); rw [Finset.abs_prod]; refine le_trans (b:=∏ i ∈ J, (D * Q i)) (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ?_) ?_
  · intro i _; have hq := zero_le_one.trans (hQ i); refine (hv i).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr₁ hA).trans ?_) hq); rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [Finset.prod_mul_distrib,Finset.prod_const]; apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => zero_le_one.trans (hQ i)); refine (pow_le_pow_right₀ hD hm).trans_eq ?_; unfold D; rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]; norm_num
theorem bad_integral (Y : MarkedLevel k) {Q : Fin k → Y.Ω → ℝ} {G : Set Y.Ω} (hG : MeasurableSet G) (hx : 1 ≤ x) (hK : 0 ≤ K) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 2*x^((1:ℝ)/100)) {J : Finset (Fin k)} (hm : J.card ≤ 8) (hQ : ∀ i w, 1 ≤ Q i w)
    (hv : ∀ i, ∀ᵐ w ∂Y.μ, |Y.r i w| ≤ A*r^4*Q i w) (hb : Y.μ.real Gᶜ ≤ M * x^(-(28:ℝ))) (hu : let u w := (∏ i ∈ J, Q i w)^2
          Integrable u Y.μ ∧ ∫ w, u w ∂Y.μ ≤ K) [IsProbabilityMeasure Y.μ] : (∫ w, Gᶜ.indicator (fun z => |Y.atShift 0 J z|) w ∂Y.μ) ≤ tailBudget A M K * x^(-(12:ℝ)) := by
  let D := (1 + A * 16)^8; let u w := ∏ i ∈ J, Q i w; obtain ⟨hx₀, h₀, h₁⟩ := zero_lt_one.trans_le hx, (integrable_const (μ:=Y.μ) (x^16)).indicator hG.compl, hu.1.const_mul (D^2 * x^(-(12:ℝ))); refine (integral_mono_ae ((Y.shift_integrable 0 J).abs.indicator hG.compl) (h₀.add h₁) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr hv] with w hw; simp only [Pi.add_apply]; refine if hw' : w ∈ Gᶜ then ?_ else (by rw [Set.indicator_of_notMem hw',Set.indicator_of_notMem hw']; positivity)
    · rw [Set.indicator_of_mem hw',Set.indicator_of_mem hw']; simp only [atShift,Pi.zero_apply,add_zero]; refine (product_bound hx hA hr hr' hm (fun i => hQ i w) hw).trans ?_; change D * x^2 * u w ≤ x^16 + D^2 * x^(-(12:ℝ)) * (u w)^2; rw [Real.rpow_neg hx₀.le, Real.rpow_ofNat]
      field_simp; nlinarith only [sq_nonneg (D * u w - x^14), sq_nonneg (D*u w), sq_nonneg (x^14)]
  simp only [Pi.add_apply]; rw [integral_add h₀ h₁,integral_indicator_const _ hG.compl,smul_eq_mul,integral_const_mul]; refine (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) (mul_le_mul_of_nonneg_left hu.2 (by positivity))).trans ?_; rw [mul_assoc M,(show x^(-(28:ℝ)) * x^16 = x^(-(12:ℝ)) by rw [← Real.rpow_natCast,← Real.rpow_add hx₀]; norm_num)]; change _ ≤ (M + K + D^2*K) * _; linarith only [mul_nonneg hK (Real.rpow_nonneg hx₀.le (-(12:ℝ)))]
end YangMills.Construction.MomentLaw.MarkedLevel  end  section  open MeasureTheory  namespace YangMills.Construction.MomentLaw.MarkedLevel  open scoped Classical ENNReal
noncomputable def plaquetteBudget (A B C : ℝ) := max (2*B + A*C) (2^48*(1 + A*C + B))
/-- On the scored law the plaquette moments are unconditional. Bound the moment of the maximum once, then use it both for Markov's inequality and for the mixed products on the good set. -/
theorem good_bounds_at_level {Q : ℕ} {δ : ℝ} (hQ : 58 ≤ Q) (hδ : 0 ≤ δ) (hloss : 2/25 + (Q:ℝ)/1000000 ≤ δ/48 * (2*Q:ℝ)) {Ω ι : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {A B C x : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (P : Finset ι) (hcard : (P.card:ℝ) ≤ A*x^((2:ℝ)/25)) {X : ι → Ω → ℝ} (hX : ∀ p, Measurable (X p)) (hX0 : ∀ p w, 0 ≤ X p w) {v : Ω → ℝ} (hv : Measurable v) (hbox : ∀ w, v w = 0 ∨ ∃ p ∈ P, v w = X p w) {H : Set Ω} (hH : MeasurableSet H) (hbad : ν Hᶜ ≤ ENNReal.ofReal (B*x^(-(28:ℝ)))) (hMP : ∀ p ∈ P, ∫⁻ w, ENNReal.ofReal (X p w ^ (2*Q)) ∂ν ≤ ENNReal.ofReal (C*x^(-(Q:ℝ)+(Q:ℝ)/1000000))) : let E := H ∩ {w | v w ≤ x^(-(1/4):ℝ)}
    ν.real Eᶜ ≤ plaquetteBudget A B C * x^(-(28:ℝ)) ∧ ∀ k : ℕ, k ≤ 48 → let h := E.indicator (fun w => (1+x^((1:ℝ)/2)*v w)^k)
      Integrable h ν ∧ ∫ w, h w ∂ν ≤ plaquetteBudget A B C * x^δ := by
  intro E; have hx0 := zero_lt_one.trans_le hx; let D := A*C*x^((2:ℝ)/25+(-(Q:ℝ)+(Q:ℝ)/1000000)); have hD : 0 ≤ D := (by unfold D; positivity); have hv0 (w) : 0 ≤ v w := (hbox w).elim (fun h => h.ge) (fun ⟨p,_,h⟩ => (hX0 p w).trans_eq h.symm); have hvM : ∫⁻ w, ENNReal.ofReal (v w ^ (2*Q)) ∂ν ≤ ENNReal.ofReal D := by
    refine le_trans (b:=∫⁻ w, ∑ p ∈ P, ENNReal.ofReal (X p w ^ (2*Q)) ∂ν) (lintegral_mono ?_) ?_
    · intro w; dsimp only; rcases hbox w with h|⟨p,hp,h⟩
      · rw [h,zero_pow (by omega),ENNReal.ofReal_zero]; exact zero_le
      rw [h]; exact Finset.single_le_sum (f:=fun p => ENNReal.ofReal (X p w ^ (2*Q))) (fun _ _ => zero_le) hp
    rw [lintegral_finsetSum _ fun p _ => ((hX p).pow_const _).ennreal_ofReal]; refine (Finset.sum_le_sum hMP).trans ?_; rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]; unfold D; rw [show x^((2:ℝ)/25+(-(Q:ℝ)+(Q:ℝ)/1000000)) = x^((2:ℝ)/25) * x^(-(Q:ℝ)+(Q:ℝ)/1000000) by rw [Real.rpow_add hx0],mul_mul_mul_comm A C]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hn : 0 ≤ᵐ[ν] fun w => v w ^ (2*Q) := .of_forall fun w => pow_nonneg (hv0 w) _; have hm := (hv.pow_const (2*Q)).aestronglyMeasurable (μ:=ν); have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvM); have hint : ∫ w, v w ^ (2*Q) ∂ν ≤ D := (by rw [integral_eq_lintegral_of_nonneg_ae hn hm]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvM).trans_eq (ENNReal.toReal_ofReal hD)); constructor
  · let a := x^(-(1/4):ℝ); have ha : 0 < a := (by unfold a; positivity); have hsub : Eᶜ ⊆ Hᶜ ∪ {w | a^(2*Q) ≤ v w^(2*Q)} := by
      intro w hw; by_cases hh : w ∈ H
      · exact Or.inr (pow_le_pow_left₀ ha.le (lt_of_not_ge (fun h => hw ⟨hh,h⟩)).le _)
      exact Or.inl hh
    have htail := (le_div_iff₀' (pow_pos ha (2*Q))).mpr ((mul_meas_ge_le_integral_of_nonneg (μ:=ν) (f:=fun w => v w ^ (2*Q)) hn hi (a^(2*Q))).trans hint); refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_); refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)); rw [add_mul]; exact add_le_add ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans (by rw [ENNReal.toReal_ofReal (by positivity)]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (htail.trans (by unfold D a; rw [← Real.rpow_mul_natCast hx0.le,mul_div_assoc,← Real.rpow_sub hx0]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith [(show (58:ℝ) ≤ Q by exact_mod_cast hQ)])) (by positivity)))
  intro k hk h; let T := x^(δ/48); let U := x^(δ/48-(1:ℝ)/2); have hU : 0 < U := (by unfold U; positivity); have hT : 1 ≤ T := Real.one_le_rpow hx (by positivity); have hscale : x^((1:ℝ)/2)*U = T := (by unfold U T; rw [← Real.rpow_add hx0]; congr 1; ring); have hbig : ∫ w, v w ^ (2*Q) ∂ν ≤ A*C * U^(2*Q) := by refine hint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)); unfold U; rw [← Real.rpow_mul_natCast hx0.le]; exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  let F w := (2*T)^48 * (1 + v w ^ (2*Q)/U^(2*Q)); have hf : Integrable F ν := ((integrable_const (μ:=ν) (1:ℝ)).add (hi.div_const (U^(2*Q)))).const_mul ((2*T)^48); have hle (w) : ‖h w‖ ≤ F w := by
    have hw := hv0 w; have ht := zero_lt_one.trans_le hT; unfold h F; by_cases hE : w ∈ E
    · rw [Set.indicator_of_mem hE,Real.norm_of_nonneg (by positivity)]; refine (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk).trans ?_; by_cases hvu : v w ≤ U
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))); exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hvu (Real.rpow_nonneg hx0.le ((1:ℝ)/2))]) _
      have hr : 1 ≤ v w / U := (one_le_div hU).mpr (le_of_not_ge hvu); rw [← div_pow]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)); refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : 48 ≤ 2*Q)) (by positivity)); rw [← mul_pow]
      have he : x^((1:ℝ)/2)*v w = T * (v w / U) := by rw [← hscale]; field_simp <;> ring
      exact pow_le_pow_left₀ (by positivity) (by linarith [one_le_mul_of_one_le_of_one_le hT hr]) _
    rw [Set.indicator_of_notMem hE,norm_zero]; positivity
  have hmeas : Measurable h := ((measurable_const.add (measurable_const.mul hv)).pow_const _).indicator (hH.inter (measurableSet_le hv measurable_const)); refine ⟨hf.mono' hmeas.aestronglyMeasurable (.of_forall hle), (le_abs_self _).trans ?_⟩; rw [← Real.norm_eq_abs]; refine (norm_integral_le_of_norm_le hf (.of_forall hle)).trans ?_
  unfold F; rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) (hi.div_const (U^(2*Q))),integral_div,integral_const,probReal_univ,one_smul]; have hT48 : T^48 = x^δ := (by unfold T; rw [← Real.rpow_mul_natCast hx0.le]; congr 1; norm_num); rw [mul_pow,hT48,mul_right_comm]; refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity); exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl ((div_le_iff₀ (pow_pos hU _)).mpr hbig)).trans (le_add_of_nonneg_right hB)) (by positivity)
end YangMills.Construction.MomentLaw.MarkedLevel  end  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open Construction MeasureTheory ProbabilityTheory MomentLaw TorusLumps WeightedResponses  open Construction.TorusFields (TorusSite TorusPlaquette supDist plaquetteVertices)  open Construction.ResponseInTheExpansion (supBall)  open scoped ENNReal Classical  variable {S : SimpleModel} {p : StepParameters}
/-- Forget the last d draws, including their marks. As in LawOfTheDrawsBelow, this projection preserves the earlier law. -/ def sampleBelow (s : ℕ) : (d n : ℕ) → MarkedSample S p (s+d) n → MarkedSample S p s (fineSide p.side d n)
  | 0, _, u => u
  | d+1, n, u => sampleBelow s d (n*p.side) u.1.1
variable (hp : p.Admissible) (y : ℕ → ℝ) (β : ℝ) (a : Coins S p) [ha : ∀ j n [NeZero n], IsMarkovKernel (a j n)]
theorem sampleBelow_map (s : ℕ) : ∀ d n [NeZero n], MeasurePreserving (sampleBelow s d n) (law hp y β a (s+d) n) (law hp y β a s (fineSide p.side d n)) := fun d => by
  induction d with
  | zero => intro n _; exact MeasurePreserving.id _
  | succ d ih => intro n _; let M := law hp y β a (s+d) (n*p.side); let ν := beforeMarks S p (y (s+d)) hp M (n:=n) (measurable_top _ _); have hfst : MeasurePreserving Prod.fst ν M := ⟨measurable_fst,Measure.fst_compProd _ _⟩; exact (ih (n*p.side)).comp (hfst.comp (show MeasurePreserving Prod.fst (law hp y β a (s+d+1) n) ν by rw [law]; exact ⟨measurable_fst,Measure.fst_compProd _ _⟩))
/- Adapted from GoodStatesAtALevel, lines 150–183 and 446–514. -/
private theorem clusterRange_bounds {x : ℝ} (hx : (8 : ℝ) ^ 100 ≤ x) : (8 : ℝ) ≤ (clusterRange x : ℝ) ∧ (clusterRange x : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 100) := by have hx0 : 0 ≤ x := le_trans (by positivity) hx; have e : ((8 : ℝ) ^ 100) ^ ((1 : ℝ) / 100) = 8 := (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num); have h8 : (8 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := (by have := Real.rpow_le_rpow (by positivity) hx (show (0 : ℝ) ≤ 1 / 100 by norm_num); rwa [e] at this); have h1 : x ^ ((1 : ℝ) / 100) ≤ (clusterRange x : ℝ) := Nat.le_ceil _; exact ⟨h8.trans h1, by linarith [(show (clusterRange x : ℝ) < x ^ ((1 : ℝ) / 100) + 1 from Nat.ceil_lt_add_one (by positivity))]⟩
private theorem clusterRange_pow_eight_le {x : ℝ} (hx : (8 : ℝ) ^ 100 ≤ x) : (clusterRange x : ℝ) ^ 8 ≤ 256 * x ^ ((2 : ℝ) / 25) := by
  obtain ⟨hx0, hr⟩ := (show 0 ≤ x from le_trans (by positivity) hx), clusterRange_bounds hx; have e : (x ^ ((1 : ℝ) / 100)) ^ 8 = x ^ ((2 : ℝ) / 25) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  exact le_of_le_of_eq (b := (2 * x ^ ((1 : ℝ) / 100)) ^ 8) (pow_le_pow_left₀ (by positivity) hr.2 8) (by rw [mul_pow, e]; norm_num)
private theorem plaquetteCount_le {x : ℝ} (hx : (8 : ℝ) ^ 100 ≤ x) : ((16 * (2 * (2 * (clusterRange x) ^ 2) + 1) ^ 4 : ℕ) : ℝ) ≤ 2560000 * x ^ ((2 : ℝ) / 25) := by
  obtain ⟨hr, h8⟩ := clusterRange_bounds hx, clusterRange_pow_eight_le hx; set R : ℝ := (clusterRange x : ℝ) with hR
  push_cast; rw [← hR]; have h1 : 2 * (2 * R ^ 2) + 1 ≤ 5 * R ^ 2 := by nlinarith [hr.1]
  have h2 : (2 * (2 * R ^ 2) + 1) ^ 4 ≤ (5 * R ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4; nlinarith [(show (5 * R ^ 2) ^ 4 = 625 * R ^ 8 by ring)]
section NearPlaquettes  variable {m : ℕ} [NeZero m]
open Classical in
private def plaquettesNear (o : TorusSite m) (R : ℝ) : Finset (OrientedPlaquette m) := Finset.univ.filter fun p => (supDist p.1.1 o : ℝ) ≤ R
theorem supBall_card_le (o : TorusSite m) (R : ℕ) : (supBall o (R : ℝ)).card ≤ (2 * R + 1) ^ 4 := by
  classical
  have hinj : Set.InjOn (fun z : TorusSite m => fun i : Fin 4 => (z i - o i).valMinAbs)
      (supBall o (R : ℝ) : Set (TorusSite m)) := by
    intro z _ z' _ h; funext i; have h1 := congrArg (Int.cast : ℤ → ZMod m) (congrFun h i); simp only [ZMod.coe_valMinAbs] at h1; exact sub_left_injective h1
  have hmaps : ∀ z ∈ supBall o (R : ℝ), (fun i : Fin 4 => (z i - o i).valMinAbs) ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ)) := fun z hz => by have hz' : supDist z o ≤ R := (by exact_mod_cast (Finset.mem_filter.mp hz).2); refine Fintype.mem_piFinset.2 fun i => ?_; have h1 : ((z i - o i).valMinAbs).natAbs ≤ R := (Finset.le_sup (f := fun i => ((z i - o i).valMinAbs).natAbs) (Finset.mem_univ i)).trans hz'; rw [Finset.mem_Icc]; omega
  have h := Finset.card_le_card_of_injOn _ hmaps hinj; refine h.trans (le_of_eq ?_); rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
private theorem plaquettesNear_card_le (o : TorusSite m) (R : ℕ) : (plaquettesNear o (R : ℝ)).card ≤ 16 * (2 * R + 1) ^ 4 := by
  classical
  have hinj : Set.InjOn (fun p : OrientedPlaquette m => ((p.1.1, p.1.2) : TorusSite m × Fin 4 × Fin 4))
      (plaquettesNear o (R : ℝ) : Set (OrientedPlaquette m)) := by intro p _ p' _ h; exact Subtype.ext h
  have hmaps : ∀ p ∈ plaquettesNear o (R : ℝ), ((p.1.1, p.1.2) : TorusSite m × Fin 4 × Fin 4) ∈ supBall o (R : ℝ) ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4)) := fun p hp => by exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2)⟩, Finset.mem_univ _⟩
  have h := Finset.card_le_card_of_injOn _ hmaps hinj; rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h; nlinarith [(supBall_card_le o R)]
def boxCurvature (o : TorusSite m) (R : ℝ) (W : S.Links m) : ℝ := ⨆ p : {p : TorusPlaquette m // PlaquetteInBox o R p}, curvature S W p.1.1 p.1.2.1 p.1.2.2
private theorem boxCurvature_eq_zero_or (o : TorusSite m) (R : ℝ) (W : S.Links m) : boxCurvature o R W = 0 ∨ ∃ p ∈ plaquettesNear o R, boxCurvature o R W = curvature S W p.1.1 p.1.2.1 p.1.2.2 := by
  classical
  unfold boxCurvature; by_cases hE : IsEmpty {p : TorusPlaquette m // PlaquetteInBox o R p}
  · left; exact Real.iSup_of_isEmpty _
  · rw [not_isEmpty_iff] at hE; obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun p : {p : TorusPlaquette m // PlaquetteInBox o R p} => curvature S W p.1.1 p.1.2.1 p.1.2.2); right; exact ⟨⟨i.1, i.2.1⟩, (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp (i.2.2 i.1.1 (by simp [plaquetteVertices]))).2⟩), hi.symm⟩
end NearPlaquettes
/- NoHullNearThePointProof:260, specialized to the chosen level. -/
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {m : ℕ} [NeZero m]
private def clearBall (A : Ω₀ → Finset (TorusSite m)) (ρ : ℝ) : Set Ω₀ := {w | Disjoint (A w) (supBall 0 ρ)}
private theorem miss_ball {A : Ω₀ → Finset (TorusSite m)} {ν : Measure Ω₀} {x B : ℝ} (hx : (8:ℝ)^100 ≤ x) (hB : 0 ≤ B) (h : ∀ z : TorusSite m, MeasurableSet {w | z ∈ A w} ∧ ν {w | z ∈ A w} ≤ ENNReal.ofReal (B*x^(-(30:ℝ)))) {ρ : ℝ} (hr : ρ ≤ (clusterRange x:ℝ)^3) : MeasurableSet (clearBall A ρ) ∧ ν (clearBall A ρ)ᶜ ≤ ENNReal.ofReal ((17^4 * B) * x^(-(29:ℝ))) := by
  let Z := supBall (0 : TorusSite m) ρ; have h₁ : 1 ≤ x := (one_le_pow₀ (by norm_num)).trans hx; have hx0 := zero_lt_one.trans_le h₁; have hcard : (Z.card : ℝ) ≤ 17^4*x := (by have hs : Z ⊆ supBall (0 : TorusSite m) ((clusterRange x ^ 3 : ℕ) : ℝ) := (by intro z hz; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,by push_cast; exact (Finset.mem_filter.mp hz).2.trans hr⟩); have h₀ := (Finset.card_le_card hs).trans (supBall_card_le _ _); have h₀' : (Z.card:ℝ) ≤ (2*(clusterRange x:ℝ)^3 + 1)^4 := (by exact_mod_cast h₀); have h₂ : (clusterRange x:ℝ)^3 ≤ 8*x^((3:ℝ)/100) := (by exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (clusterRange_bounds hx).2 3).trans (by rw [mul_pow,← Real.rpow_mul_natCast hx0.le]; norm_num)); have h₃ := Real.one_le_rpow h₁ (by norm_num : 0 ≤ (3:ℝ)/100); refine h₀'.trans ((pow_le_pow_left₀ (by positivity) (show 2*(clusterRange x:ℝ)^3 + 1 ≤ 17*x^((3:ℝ)/100) by linarith) 4).trans ?_); rw [mul_pow,← Real.rpow_mul_natCast hx0.le]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le h₁ (by norm_num)) (by positivity)); have he : (clearBall A ρ)ᶜ = ⋃ z ∈ Z, {w | z ∈ A w} := (by ext w; simp [clearBall,Finset.disjoint_left, Z, and_comm]); constructor
  · simpa only [compl_compl] using (show MeasurableSet (clearBall A ρ)ᶜ by rw [he]; exact Finset.measurableSet_biUnion _ fun z _ => (h z).1).compl
  rw [he]; refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => (h z).2).trans ?_); rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_); rw [mul_mul_mul_comm]
  rw [show x * x^(-(30:ℝ)) = x^(-(29:ℝ)) by
    rw [← Real.rpow_one x, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num]
/-- Exceptional probability and curvature moments in the logarithmic
window from one-site occupancy and a plaquette moment of order 2Q.
For the loss 1/4000 in the mixed estimate one may take Q = 201 · 48.
-/
theorem good_bounds {n : ℕ} [NeZero n] {ν : Measure Ω₀} [IsProbabilityMeasure ν] (A : Ω₀ → Finset (TorusSite n)) (V : Ω₀ → S.Links n) (hV : Measurable V) {x B C : ℝ} {Q : ℕ} {δ : ℝ} (hQ : 58 ≤ Q) (hδ : 0 ≤ δ) (hloss : 2/25 + (Q:ℝ)/1000000 ≤ δ/48 * (2*Q:ℝ)) (hx : (8:ℝ)^100 ≤ x) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ z : TorusSite n, MeasurableSet {w | z ∈ A w} ∧ ν {w | z ∈ A w} ≤ ENNReal.ofReal (B*x^(-(30:ℝ)))) (hM : ∀ b : OrientedPlaquette n, (supDist b.1.1 0 : ℝ) ≤ 4*(clusterRange x : ℝ)^2 → (∫⁻ w, ENNReal.ofReal (curvature S (V w) b.1.1 b.1.2.1 b.1.2.2 ^ (2*Q)) ∂ν) ≤ ENNReal.ofReal (C*x^(-(Q:ℝ)+(Q:ℝ)/1000000))) :
    let o : TorusSite n := 0; let H := clearBall A (8*(clusterRange x:ℝ)^2); let v w := boxCurvature o (2*(clusterRange x:ℝ)^2) (V w); let E := H ∩ {w | v w ≤ x^(-(1/4):ℝ)}
    ν.real Eᶜ ≤ MarkedLevel.plaquetteBudget 2560000 (17^4*B) C * x^(-(28:ℝ)) ∧ ∀ k : ℕ, k ≤ 48 → let h := E.indicator (fun w => (1+x^((1:ℝ)/2)*v w)^k)
      Integrable h ν ∧ ∫ w, h w ∂ν ≤ MarkedLevel.plaquetteBudget 2560000 (17^4*B) C * x^δ := by
  intro o H v E; let : SecondCountableTopology S.D.G := S.secondCountable; have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx; let r := (2*(clusterRange x:ℝ)^2); have hr : 8*(clusterRange x:ℝ)^2 ≤ (clusterRange x:ℝ)^3 := (by rw [pow_succ' (clusterRange x:ℝ) 2]; exact mul_le_mul_of_nonneg_right (clusterRange_bounds hx).1 (sq_nonneg _)); obtain ⟨hH,hH₀⟩ := miss_ball (A:=A) hx hB hb hr; have hH₁ : ν Hᶜ ≤ ENNReal.ofReal ((17^4 * B) * x^(-(28:ℝ))) := hH₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity))); have hcard : ((plaquettesNear o r).card:ℝ) ≤ 2560000*x^((2:ℝ)/25) := (by have h := plaquettesNear_card_le o (2*(clusterRange x)^2); push_cast at h; exact le_trans (by unfold r; exact_mod_cast h) (plaquetteCount_le hx)); have hX (b : OrientedPlaquette n) : Measurable fun w => curvature S (V w) b.1.1 b.1.2.1 b.1.2.2 := (continuous_curvature b.1.1 b.1.2.1 b.1.2.2).measurable.comp hV; have hv : Measurable v := Measurable.iSup fun b : {b // PlaquetteInBox o r b} => hX ⟨b.1,b.2.1⟩
  refine MarkedLevel.good_bounds_at_level (B:=17^4 * B) hQ hδ hloss
    hx1 (by norm_num) (by positivity) hC
    _ hcard hX (fun _ _ => norm_nonneg _) hv
    (fun w => boxCurvature_eq_zero_or o r _) hH hH₁ ?_
  intro b hmem; exact hM b ((Finset.mem_filter.mp hmem).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
