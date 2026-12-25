import Solution.Renormalization.Sampling.PushHistory  import Solution.Renormalization.Moments.FiniteResponse
/- ManyLevelsOfSupportsApartProof.propagate with the products restricted
to a fixed subset B of the test functions. -/
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction LevelTestFunctions TorusLumps WeightedResponses ResponseInTheExpansion  variable {k : ℕ} {P : LevelData k} {p : StepParameters}
theorem propagate {u L E C C₀ x X A : ℝ} (hu : 0 ≤ u) (hl : 2 * 2^k ≤ L) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hx : 0 ≤ x) (hcost : u * (C * x) ≤ A * X) (r : Finset (Fin k) → ℝ) (a b : Fin k → ℝ) (hr : ∀ J, 0 ≤ r J) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i ≤ 2 * (C₀ * a i)) (B : Finset (Fin k)) (h : ∀ J ⊆ B, u * L * (r J * ∏ i ∈ B \ J, 2 * (C₀ * a i)) ≤ E) (I : Finset (Fin k)) (hI : I ⊆ B) :
    let e := C * (∑ i ∈ I, a i) ^ 2 * x * ∏ i ∈ I, (4 * (C₀ * a i))
    let z := e + 2 * ∑ J ∈ I.powerset, r J * ∏ i ∈ I \ J, 2 * (C₀ * a i)
    u * (z * ∏ i ∈ B \ I, b i) ≤ E + A * (∑ i ∈ B, a i) ^ 2 * X * ∏ i ∈ B, 4 * (C₀ * a i) := by
  intro e z
  let d (i) := 2 * (C₀ * a i)
  have hd i : 0 ≤ d i := (hb i).trans (hab i)
  have hh (J) (hJ : J ∈ I.powerset) :
      u * (2 * (r J * ∏ i ∈ I \ J, d i) * ∏ i ∈ B \ I, b i) ≤ E / 2 ^ k := by
    have hji := Finset.mem_powerset.mp hJ
    have he : u * L * (r J * ∏ i ∈ B \ J, d i) ≤ E := h J (hji.trans hI)
    rw [le_div_iff₀ (by positivity)]
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hu) (mul_nonneg (hr J) (Finset.prod_nonneg fun i _ => hd i))).trans he
    rw [← Finset.sdiff_union_sdiff_cancel hI hji, Finset.prod_union (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint)] at hh
    refine le_trans (b := u * (2 * (r J * ∏ i ∈ I \ J, d i) * ∏ i ∈ B \ I, d i) * 2 ^ k) ?_ ?_
    · have hj := mul_nonneg (hr J) (Finset.prod_nonneg (s:=I \ J) fun i _ => hd i)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hb i) (fun i _ => hab i)) (mul_nonneg (by norm_num) hj)) hu) (by positivity)
    convert hh using 1 <;> ring
  have hl' : 0 ≤ L := le_trans (by positivity) hl
  have hE : 0 ≤ E := (mul_nonneg (mul_nonneg hu hl') (mul_nonneg (hr I) (Finset.prod_nonneg fun i _ => hd i))).trans (h I hI)
  have hprod i : 0 ≤ 4 * (C₀ * a i) := by positivity [ha i]
  dsimp only [z]; rw [add_mul,mul_add,add_comm,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine add_le_add ((Finset.sum_le_sum hh).trans ?_) ?_
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat, ← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm E]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ I)) hE
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=a) hI fun i _ _ => ha i
  have hp : (∏ i ∈ I, (4 * (C₀ * a i))) * ∏ i ∈ B \ I, b i ≤ ∏ i ∈ B, 4 * (C₀ * a i) := by rw [← Finset.prod_sdiff hI,mul_comm]; exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => hb i) fun i _ => (hab i).trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hC₀ (ha i)))) (Finset.prod_nonneg fun i _ => hprod i)
  have hh' := mul_le_mul (mul_le_mul hcost (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hs 2) (sq_nonneg _) ((by positivity : 0 ≤ u * (C * x)).trans hcost)) hp (mul_nonneg (Finset.prod_nonneg fun i _ => hprod i) (Finset.prod_nonneg fun i _ => hb i))
    (mul_nonneg ((by positivity : 0 ≤ u * (C * x)).trans hcost) (sq_nonneg _))
  unfold e; convert hh' using 1 <;> ring
end YangMills.GaugeGroups.SimpleModel.RG  namespace YangMills.GaugeGroups.InfiniteLattice.Copies.Arbitrary  open Construction TorusLumps FreeEnergies ResponseInTheExpansion  open scoped Classical  variable {k₀ : ℕ}  section Charges  variable {p : StepParameters} {C B : ℝ} {D : ℕ → ℝ} {g : Fin k₀ → FinePlaquetteFunction} {n t : ℕ} [NeZero n]
def count (p : StepParameters) (g : Fin k₀ → FinePlaquetteFunction) (t n : ℕ) [NeZero n] (i : Fin k₀) := ((functionSites p.side (g i) t n).card:ℝ)
def shiftCost (p : StepParameters) (B : ℝ) (g : Fin k₀ → FinePlaquetteFunction) (t n : ℕ) [NeZero n] (i : Fin k₀) := 2 * (B * count p g t n i)
def current (p : StepParameters) (C B : ℝ) (D : ℕ → ℝ) (g : Fin k₀ → FinePlaquetteFunction) (t n : ℕ) [NeZero n] (I : Finset (Fin k₀)) := C * (∑ i ∈ I, count p g t n i)^2 * Real.exp (-(p.rt * D t / 2^7)) * ∏ i ∈ I, (4 * (B * count p g t n i))
/-- The posterior of a single test is its conditional mean exactly. -/ def charge (p : StepParameters) (C B : ℝ) (D : ℕ → ℝ) (g : Fin k₀ → FinePlaquetteFunction) (t n : ℕ) [NeZero n] (I : Finset (Fin k₀)) := if I.card = 1 then 0 else current p C B D g t n I
theorem current_nn (hc : 0 ≤ C) (hb : 0 ≤ B) (I : Finset (Fin k₀)) : 0 ≤ current p C B D g t n I := by unfold current; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by unfold count; positivity)
def errors (p : StepParameters) (C B : ℝ) (D : ℕ → ℝ) (g : Fin k₀ → FinePlaquetteFunction) : (t n : ℕ) → [NeZero n] → Finset (Fin k₀) → ℝ
  | 0, _, _, _ => 0
  | t+1, n, _, I =>
    charge p C B D g t (n*p.side) I + 2 * ∑ J ∈ I.powerset, errors p C B D g t (n*p.side) J * ∏ i ∈ I \ J, shiftCost p B g t (n*p.side) i
theorem errors_nn (hc : 0 ≤ C) (hb : 0 ≤ B) (I : Finset (Fin k₀)) : 0 ≤ errors p C B D g t n I := by
  induction t generalizing n I with
  | zero => exact le_rfl
  | succ t ih =>
    rw [errors]; exact add_nonneg (by unfold charge; split; exact le_rfl; exact current_nn hc hb I) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun J _ => mul_nonneg (ih J) (Finset.prod_nonneg fun i _ => by unfold shiftCost count; positivity)))
theorem errors_small {I : Finset (Fin k₀)} (hI : I.card ≤ 1) : errors p C B D g t n I = 0 := by
  induction t generalizing n I with
  | zero => rfl
  | succ t ih =>
    rw [errors,Finset.sum_eq_zero (fun J hJ => by rw [ih ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hI),zero_mul]),mul_zero,add_zero]; rcases Nat.eq_zero_or_pos I.card with he|he
    · rw [Finset.card_eq_zero.mp he]; simp [charge,current]
    exact if_pos (show I.card = 1 by omega)
/-- The whole family is propagated once. Different applications pay the factor from subset expansion using different lower bounds on the distance. -/ theorem errors_le_of_steps {L A : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hL : 2*2^k₀ ≤ L) (V : Finset (Fin k₀)) (R : ℕ → ℕ → Prop) (ht : R t n) (E : (j m : ℕ) → [NeZero m] → ℝ) (he : ∀ m [NeZero m], 0 ≤ E 0 m) (hprice : ∀ j < t, L^(t-(j+1)) * (C * Real.exp (-(p.rt * D j / 2^7))) ≤ A * Real.exp (-(p.rt * D j / 2^8))) (hstep : ∀ j < t, ∀ m [NeZero m], R (j+1) m → R j (m*p.side) ∧ E j (m*p.side) + A * (∑ i ∈ V, count p g j (m*p.side) i)^2 * Real.exp (-(p.rt * D j / 2^8)) * (∏ i ∈ V, 4 * (B * count p g j (m*p.side) i)) ≤ E (j+1) m) : errors p C B D g t n V ≤ E t n := by
  have hl : 0 ≤ L := le_trans (by positivity) hL
  have main (j : ℕ) (hj : j ≤ t) (m : ℕ) [NeZero m] (hm : R j m) (I : Finset (Fin k₀)) (hI : I ⊆ V) :
      L^(t-j) * (errors p C B D g j m I * ∏ i ∈ V \ I, shiftCost p B g j m i) ≤ E j m := by
    induction j generalizing I m with
    | zero => simpa only [errors,zero_mul,mul_zero] using he m
    | succ j ih =>
      obtain ⟨hs,hE⟩ := hstep j hj m hm; let a := count p g j (m*p.side); let b := shiftCost p B g (j+1) m; let v := L^(t-(j+1)); have hba (i) : b i ≤ 2*(B*a i) := (by have eq := image_weightSupportSites (L:=p.side) (t:=j) (n:=m) (FreeEnergies.fineWeight (g i) _); exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((congrArg Finset.card eq).symm.trans_le Finset.card_image_le)) hb) (by norm_num)); have hfee : charge p C B D g j (m*p.side) I ≤ current p C B D g j (m*p.side) I := by unfold charge; split; exact current_nn hc hb I; exact le_rfl
      rw [errors]; refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hfee le_rfl) (Finset.prod_nonneg fun i _ => by unfold shiftCost count; positivity)) (by positivity)) ?_
      exact (SimpleModel.RG.propagate (show 0 ≤ v by unfold v; positivity) hL hc hb
        (Real.exp_pos _).le (hprice j hj) (errors p C B D g j (m*p.side)) a b (errors_nn hc hb) (fun i => Nat.cast_nonneg _)
        (fun i => by unfold b shiftCost count; positivity) hba V (E:=E j (m*p.side)) (fun J hJ => by
          rw [show v*L = L^(t-j) by unfold v; rw [← pow_succ,show t-(j+1)+1 = t-j by omega]]
          exact ih (by omega) _ hs J hJ) I hI).trans hE
  simpa only [Nat.sub_self,pow_zero,one_mul,Finset.sdiff_self,Finset.prod_empty,mul_one] using main t le_rfl n ht V (Finset.Subset.refl _)
end Charges  end YangMills.GaugeGroups.InfiniteLattice.Copies.Arbitrary  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction LevelTestFunctions TorusLumps WeightedResponses ResponseInTheExpansion  variable {k : ℕ} {P : LevelData k} {p : StepParameters}
def carried (P : LevelData k) (p : StepParameters) (C C₀ : ℝ) (t : ℕ) : Finset (Fin k) → ℝ := InfiniteLattice.Copies.Arbitrary.errors p C C₀ (fun j => separation P p.side j) (barycentre P p.side) t (P.sideAt p.side t)
def productConstant (p : StepParameters) (d C : ℝ) : ℝ := C * (4*p.side/d) * (2^8/p.rt)
theorem absorb_distance {D u L d r C : ℝ} (hl : 0 < L) (hd : 0 < d) (hr : 0 < r) (hC : 0 ≤ C) (h : d/(2*L)*u - 5 ≤ D) (h₈ : 8 < D) : u * (C * Real.exp (-(r*D/2^7))) ≤ C * (4*L/d) * (2^8/r) * Real.exp (-(r*D/2^8)) := by let t := r*D/2^8; have hu' : u ≤ 4*L/d * D := (by have hx : d*u ≤ (D+5)*(2*L) := (div_le_iff₀ (by positivity)).mp (by rw [← div_mul_eq_mul_div]; linarith); rw [div_mul_eq_mul_div,le_div_iff₀ hd]; linarith only [hx,mul_lt_mul_of_pos_right h₈ hl,hl]); have hz : D ≤ 2^8/r * Real.exp t := (by have he := Real.add_one_le_exp t; exact le_trans (b:=2^8/r*t) (le_of_eq (by unfold t; field_simp)) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))); refine (mul_le_mul_of_nonneg_right (hu'.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_; rw [show -(r*D/2^7) = -t + -t by unfold t; ring,Real.exp_add]; exact Eq.trans (b := C * (4*L/d) * (2^8/r) * Real.exp (-t) * (Real.exp t * Real.exp (-t))) (by ring) (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one])
/-- The amplification by all subsets and the loss of a factor two in the posterior score estimate fit into one power of L. The separation of the supports pays this power uniformly in the number of preceding steps. -/ theorem carried_le_enlarged {C C₀ d R : ℝ} {x : ℕ → ℝ} {t : ℕ} (hp : p.Admissible) (hk : k ≤ 8) (hd : 0 < d) (hC : 0 ≤ C) (hc : 0 ≤ C₀) (hP : P.SupAdmissible p.side R d) (ht : t ≤ P.scaleLevel) (hs : separated P p x t) (B : Finset (Fin k)) : carried P p C C₀ t B ≤ enlargedError p P t B (productConstant p d C) C₀ := by
  let L := (p.side:ℝ); have hL : 2^16 ≤ L := (by unfold L; exact_mod_cast hp.L_ge); have hL' : 2 * 2^k ≤ L := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans (by norm_num) hL); have hl : 1 ≤ L := (by linarith); let A := productConstant p d C; unfold carried; refine InfiniteLattice.Copies.Arbitrary.errors_le_of_steps (A:=A) (t:=t) (n:=P.sideAt p.side t) hC hc hL' B (fun j m => m = P.sideAt p.side j) rfl (@fun j _ _ => enlargedError p P j B A C₀) (by intro m hm; simp [enlargedError]) (by intro j hj'; let u := L^(t-(j+1)); let D := (separation P p.side j : ℝ); have h₈ : 8 < D := (by unfold D; exact_mod_cast (hs j hj').2); have hu : u ≤ L^(P.scaleLevel-j) := pow_le_pow_right₀ hl (by omega); have hlow : d/(2*L)*u - 5 ≤ D := (sub_le_sub (mul_le_mul_of_nonneg_left hu (by unfold L; positivity : 0 ≤ d/(2*L))) le_rfl).trans (separation_bound hp.L_odd hP (hj'.trans_le ht) (Or.inl (hs j hj').2)); exact absorb_distance (zero_lt_one.trans_le hl) hd hp.rt_pos hC hlow h₈) ?_
  intro j hj m _ hm; have he : m*p.side = P.sideAt p.side j := (by rw [hm]; exact P.sideAt_succ_mul_side p.side j (hj.trans_le (ht.trans hP.scaleLevel_le))); refine ⟨he,le_of_eq ?_⟩; have hcount (n : ℕ) [NeZero n] (h : n = P.sideAt p.side j) (i : Fin k) : InfiniteLattice.Copies.Arbitrary.count p (barycentre P p.side) j n i = ((P.supportSites p.side j i).card:ℝ) := (by subst n; rfl); unfold enlargedError; rw [Finset.sum_range_succ,mul_add]; simp only [hcount _ he]; ring
end YangMills.GaugeGroups.SimpleModel.RG  end
/- Expansion of the old products in ProductsUpOneStepProof.
Keep the new draw in the conditioning field until all the increments have
been taken through the conditional expectation. -/
namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open MeasureTheory ProbabilityTheory  variable {Ω : Type} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
private theorem product_draw (hN : N ≤ m) (f u d s : Fin k → Ω → ℝ) (I : Finset (Fin k)) {ε : Finset (Fin k) → ℝ} (b : Fin k → ℝ) (hf : ∀ J, Integrable (fun w => ∏ i ∈ J, f i w) μ) (hd : ∀ i, Measurable[N] (d i)) (hb : ∀ i w, |d i w| ≤ b i) (hs : ∀ i w, 1 ≤ s i w) (h : ∀ J ⊆ I, 0 ≤ ε J ∧ ∀ᵐ w ∂μ, |μ[fun z => ∏ i ∈ J, f i z | N] w - ∏ i ∈ J, u i w| ≤ ε J * ∏ i ∈ J, s i w) : ∀ᵐ w ∂μ, |μ[fun z => ∏ i ∈ I, (f i z + d i z) | N] w - ∏ i ∈ I, (u i w + d i w)| ≤ (∑ J ∈ I.powerset, ε J * ∏ i ∈ I \ J, b i) * ∏ i ∈ I, s i w := by
  let F (J : Finset (Fin k)) (w) := ∏ i ∈ J, f i w
  let D (J : Finset (Fin k)) (w) := ∏ i ∈ I \ J, d i w
  let U (J : Finset (Fin k)) := F J * D J; let V (J : Finset (Fin k)) := μ[F J|N] * D J
  have hd' (J) : StronglyMeasurable[N] (D J) := (Finset.measurable_fun_prod _ fun i _ => hd i).stronglyMeasurable
  have hb' (J) w : |D J w| ≤ ∏ i ∈ I \ J, b i := by unfold D; rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i w)
  have hi J : Integrable (U J) μ := (hf J).mul_bdd ((hd' J).mono hN).aestronglyMeasurable (.of_forall (hb' J))
  have he J : μ[U J|N] =ᵐ[μ] V J := condExp_mul_of_stronglyMeasurable_right (hd' J) (hi J) (hf J)
  have he' := (condExp_finsetSum (μ:=μ) (s:=I.powerset) (fun J _ => hi J) N).trans (eventuallyEq_sum (fun J _ => he J))
  rw [(show (fun w => ∏ i ∈ I, (f i w + d i w)) = ∑ J ∈ I.powerset, U J by exact funext fun w => by rw [Finset.sum_apply]; exact Finset.prod_add (fun i => f i w) (fun i => d i w) I)]
  filter_upwards [he', (Finset.eventually_all I.powerset).2 fun J hJ => (h J (Finset.mem_powerset.mp hJ)).2] with w hw hh
  rw [hw,Finset.sum_apply,Finset.prod_add,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun J hJ => show |μ[F J|N] w * D J w - (∏ i ∈ J, u i w) * D J w| ≤ _ from ?_); rw [← sub_mul,abs_mul]
  have hu := (hh J hJ).trans (mul_le_mul_of_nonneg_left (show (∏ i ∈ J, s i w) ≤ ∏ i ∈ I, s i w from Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.mem_powerset.mp hJ) (fun i _ => zero_le_one.trans (hs i w)) (fun i _ _ => hs i w)) (h J (Finset.mem_powerset.mp hJ)).1)
  exact (mul_le_mul hu (hb' J w) (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq (mul_right_comm ..)
end YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open MeasureTheory ProbabilityTheory Construction TorusLumps TorusFields Blocking
variable {S : SimpleModel} (R : StepSetup S) {n t k : ℕ} [NeZero n] (hp : R.params.Admissible) (x : ℕ → ℝ) (β : ℝ) (a : Coins S R.params) [ha : ∀ j m [NeZero m], IsMarkovKernel (a j m)] (m : ∀ j, S.Links j → BondMark R j) (hm : ∀ j [NeZero j], IsBlockTorusSide R.params j → JointMark R (m j)) (hL : 2 ≤ R.params.side) (h : R.HasExpansions) (hD : HasExpansion S R.params R.depth R.coupling R.functional) (hfl : 4 * R.params.n₀ + 2^16 ≤ R.range) (hx : 0 ≤ R.coupling) (hrr : R.range ≤ R.nextRange + 1) (hr' : 2 ^ 16 ≤ R.nextRange) (hn : IsBlockTorusSide R.params n) {q : MarkedSample S R.params t (n*R.params.side) → HullPoint R.labels (n*R.params.side)} (hq : MeasurePreserving q (law hp x β a t (n*R.params.side)) (priorLaw R n)) (ht : ∀ w, (q w).1 = top t _ w) (he : x t = R.coupling) (hc : a t n = markSet R (m n) (hm n hn))
include hq ht he hc in
private theorem previous_mean (g : MarkedSample S R.params t (n*R.params.side) → ℝ) (hi : Integrable g (law hp x β a t (n*R.params.side))) : let μ := law hp x β a (t+1) n; let ν := law hp x β a t (n*R.params.side)
    μ[fun z => g z.1.1 | MeasurableSpace.comap (coinTrial R q) inferInstance] =ᵐ[μ]
      fun w => ν[g | MeasurableSpace.comap q inferInstance] w.1.1 := by
  intro μ ν; obtain ⟨v,hv,heq⟩ := (show Measurable[MeasurableSpace.comap q inferInstance] (ν[g | MeasurableSpace.comap q inferInstance]) from stronglyMeasurable_condExp.measurable).exists_eq_measurable_comp; exact (lift_history R hp x β a m hm hn hq ht he hc hi hv (.of_forall fun w => congrFun heq.symm w)).symm.trans (.of_forall fun w => congrFun heq.symm _)
private theorem integrable_shift {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {ν : Measure Z} {π : Ω → Z} (hπ : MeasurePreserving π μ ν) {f : Ω → ℝ} {U Q : Z → ℝ} {C : ℝ} (hU : Measurable U) (hQ : Integrable Q ν) (h : ∀ᵐ w ∂μ, |f w - U (π w)| ≤ C * Q (π w)) (hf : Integrable f μ) : Integrable U ν := by have hi : Integrable (fun w => f w - U (π w)) μ := ((hπ.integrable_comp_of_integrable hQ).const_mul C).mono' (hf.aestronglyMeasurable.sub (hU.comp hπ.measurable).aestronglyMeasurable) (by simpa only [Real.norm_eq_abs,Function.comp_apply] using h); exact (hπ.integrable_comp hU.aestronglyMeasurable).mp (by simpa only [Pi.sub_def,sub_sub_cancel,Function.comp_def] using hf.sub hi)
private theorem combine {a b c b' d s s' t e E : ℝ} (hE : 0 ≤ E) (ha : |a-b| ≤ E*s) (hb : b' = b) (hs : s' = s) (h : |b'-c| ≤ e*t ∧ s' ≤ d*t) : |a-c| ≤ (e+d*E)*t := by
  subst b'; subst s'; exact (abs_sub_le a b c).trans ((add_le_add (ha.trans (mul_le_mul_of_nonneg_left h.2 hE)) h.1).trans_eq (by ring))
set_option maxHeartbeats 800000 in  include hq ht he hc h hD hfl hx hrr hr' in
/-- The conditional product recurrence of ProductsUpOneStepProof for the actual two draws. The shift is the change of centering constants. A single bound on the posterior product of scores also covers all its subproducts because every score mean is at least one. -/
theorem carry_products (f : Fin k → MarkedSample S R.params t (n*R.params.side) → ℝ) (u s : Fin k → HullPoint R.labels (n*R.params.side) → ℝ) (I : Finset (Fin k)) (c : Fin k → TorusBond n → ℝ) (δ b : Fin k → ℝ) (ε : Finset (Fin k) → ℝ) (hi : ∀ J, Integrable (fun w => ∏ i ∈ J, f i w) (law hp x β a t (n*R.params.side))) (hs : ∀ i w, 1 ≤ s i w) (hb : ∀ i (w : Trial R n), |stepSource S R.params R.coupling w.1.1 (c i) w.2.1 w.2.2 - δ i| ≤ b i) (hprev : ∀ J ⊆ I, 0 ≤ ε J ∧
      let ν := law hp x β a t (n*R.params.side)
      ∀ᵐ w ∂ν, |ν[fun z => ∏ i ∈ J, f i z | MeasurableSpace.comap q inferInstance] w - ∏ i ∈ J, u i (q w)| ≤ ε J * ∏ i ∈ J, s i (q w))
    (y : Fin k → Output R n → ℝ) (T : Output R n → ℝ) (e d : ℝ) :
    let U (w : Trial R n) := ∏ i ∈ I, (refreshed R (u i) (c i) w - δ i); let Q (w : Trial R n) := ∏ i ∈ I, s i w.1
    Measurable U → Measurable Q → Integrable Q (trialLaw R hp n) → (∀ᵐ w ∂outputLaw R m hL n, |fitted (m n) U w - ∏ i ∈ I, y i w| ≤ e * T w ∧ fitted (m n) Q w ≤ d * T w) →
    let μ := law hp x β a (t+1) n; let r i (z : MarkedSample S R.params (t+1) n) := f i z.1.1 + (stepSource S R.params (x t) (top t _ z.1.1) (c i) z.1.2.1 z.1.2.2 - δ i)
    ∀ᵐ w ∂μ, |μ[fun z => ∏ i ∈ I, r i z | MeasurableSpace.comap (carry R q) inferInstance] w - ∏ i ∈ I, y i (carry R q w)| ≤ (e + d * ∑ J ∈ I.powerset, ε J * ∏ i ∈ I \ J, b i) * T (carry R q w) := by
  intro U Q hU hQ hiQ hpost μ r
  have h₁ : ∀ᵐ w ∂μ, |μ[fun z => ∏ i ∈ I, r i z | MeasurableSpace.comap (coinTrial R q) inferInstance] w -
        U (q w.1.1,w.1.2)| ≤ (∑ J ∈ I.powerset, ε J * ∏ i ∈ I \ J, b i) *
          ∏ i ∈ I, s i (q w.1.1) := by
    let ν := law hp x β a t (n*R.params.side); obtain ⟨hπ, hcoin⟩ := previous_preserving R (n:=n) (t:=t) hp x β a, coinTrial_measurable R hp x β a hq; let d (i : Fin k) (w : Trial R n) := stepSource S R.params R.coupling w.1.1 (c i) w.2.1 w.2.2 - δ i; let D i (w : MarkedSample S R.params (t+1) n) := d i (q w.1.1,w.1.2); have hD i : Measurable[MeasurableSpace.comap (coinTrial R q) inferInstance] (D i) := (by have hb : Measurable (fineField R (n:=n)) := measurable_fst; exact ((source_borel S R.params R.coupling hb (c i)).sub_const _ : Measurable (d i)).comp (measurable_fst.comp (comap_measurable (coinTrial R q)) : Measurable[MeasurableSpace.comap (coinTrial R q) inferInstance] (fun z : MarkedSample S R.params (t+1) n => ((q z.1.1,z.1.2) : Trial R n)))); simp only [(fun (w : MarkedSample S R.params (t+1) n) => show U (q w.1.1,w.1.2) = ∏ i ∈ I, (u i (q w.1.1) + D i w) by exact Finset.prod_congr rfl fun i _ => by simp only [refreshed,D,d,add_sub_assoc]),(fun i w => show r i w = f i w.1.1 + D i w by simp only [r,D,d,he,ht])]
    apply product_draw (μ:=μ) (ε:=ε) hcoin.comap_le (fun i w => f i w.1.1) (fun i w => u i (q w.1.1))
      D (fun i w => s i (q w.1.1)) I b
      (fun J => hπ.integrable_comp_of_integrable (hi J)) hD (fun i w => hb i _) (fun i w => hs i _)
    intro J hJ; refine ⟨(hprev J hJ).1,?_⟩; filter_upwards [(previous_mean R hp x β a m hm hn hq ht he hc _ (hi J)),hπ.quasiMeasurePreserving.ae (hprev J hJ).2] with w hw hw'; rw [hw]; exact hw'
  have hπ := carry_joint R hp x β a m hm hn hq ht he hc
  have hj : MeasurePreserving (fun w : MarkedSample S R.params (t+1) n => (q w.1.1,w.1.2)) μ (trialLaw R hp n) := by exact (show MeasurePreserving Prod.fst (trialLaw R hp n ⊗ₘ markKernel R (m n) (hm n hn)) (trialLaw R hp n) from ⟨measurable_fst,Measure.fst_compProd _ _⟩).comp hπ
  have hiU := integrable_shift hj hU hiQ h₁ integrable_condExp; have hu := fitted_conditional R hp x β a m hm hL h hD hfl hx hrr hr' hn hq ht he hc hU hiU; have hv := fitted_conditional R hp x β a m hm hL h hD hfl hx hrr hr' hn hq ht he hc hQ hiQ
  let E := ∑ J ∈ I.powerset, ε J * ∏ i ∈ I \ J, b i
  have hE : 0 ≤ E := by
    obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure μ
    exact Finset.sum_nonneg fun J hJ => mul_nonneg (hprev J (Finset.mem_powerset.mp hJ)).1
      (Finset.prod_nonneg fun i _ => (abs_nonneg _).trans (hb i (q w.1.1,w.1.2)))
  filter_upwards [(contract (μ:=μ) (V:=fun z => U (q z.1.1,z.1.2)) (s:=fun z => Q (q z.1.1,z.1.2)) (show MeasurableSpace.comap (carry R q) inferInstance ≤ MeasurableSpace.comap (coinTrial R q) inferInstance from ((record_borel R).comp (comap_measurable (coinTrial R q))).comap_le) (coinTrial_measurable R hp x β a hq).comap_le (hj.integrable_comp_of_integrable hiU) (hj.integrable_comp_of_integrable hiQ) h₁),hu,hv,(carry_preserving R hp x β a m hm hL h hD hfl hx hrr hr' hn hq ht he hc).quasiMeasurePreserving.ae hpost] with w hw h₃ h₄ hw'; exact combine hE hw h₃ h₄ hw'
