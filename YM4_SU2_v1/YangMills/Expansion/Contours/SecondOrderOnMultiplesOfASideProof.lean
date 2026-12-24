import YangMills.Expansion.Correlations.FormOfAnInvariantFunctionProof
import YangMills.Expansion.Coupling.DensityOfTheStepIsLocalProof
import YangMills.Polymers.Contours.ColdAlongAMoveProof
import YangMills.Expansion.Coupling.NumberOfALocalDensityProof
import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelow
import YangMills.Expansion.Coupling.ClosedFieldOnTheLatticeIsPure
import YangMills.Response.Contours.DensitiesAgainstAMirror
open scoped Classical
noncomputable section
open scoped Quaternion
namespace YangMills.Construction
open BlockAverages hiding unitStep gaugeTransform IsCold
open TorusFields TorusLumps
namespace AbelianSecondOrder
section Calc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_along_line (G : E → ℝ) (α : E) (t : ℝ) {k : ℕ} (hk : k ≤ 3) (hG : ContDiffAt ℝ 3 G (t • α)) :
    iteratedDeriv k (fun s : ℝ => G (s • α)) t = iteratedFDeriv ℝ k G (t • α) (fun _ => α) := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  let L := ContinuousLinearMap.toSpanSingleton ℝ α
  have hc : ContDiffAt ℝ k G (L t) := hG.of_le (by exact_mod_cast hk)
  change iteratedFDeriv ℝ k (G ∘ L) t (fun _ => 1) = _
  rw [IteratedDerivative.iteratedFDeriv_comp_linearAt L hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
theorem multilinear_apply_const_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → ℝ) ℝ) (α : ι → ℝ) :
    T (fun _ => α) = ∑ c : Fin k → ι, (∏ l, α (c l)) * T (fun l => Pi.single (c l) 1) := by
  have hα : α = ∑ b, α b • (Pi.single b 1 : ι → ℝ) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using (Finset.univ_sum_single α).symm
  conv_lhs => rw [hα, T.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [T.map_smul_univ (fun l => α (c l)) (fun l => Pi.single (c l) 1)]; simp
theorem taylor_second_order_bound (g : ℝ → ℝ) {γ M : ℝ} (hγ : 0 < γ)
    (hC : ∀ t ∈ Set.Icc 0 γ, ContDiffAt ℝ 3 g t) (hM : ∀ t ∈ Set.Icc 0 γ, |iteratedDeriv 3 g t| ≤ M) :
    |g γ - g 0 - γ * iteratedDeriv 1 g 0 - γ ^ 2 / 2 * iteratedDeriv 2 g 0| ≤ M * γ ^ 3 / 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 γ) := uniqueDiffOn_Icc hγ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 γ := Set.left_mem_Icc.2 hγ.le
  have hon : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.Icc 0 γ) := fun t ht => by
    have := (hC t ht).contDiffWithinAt (s := Set.Icc 0 γ); exact_mod_cast this
  have h1 := taylor_mean_remainder_bound (n := 2) (C := M) hon (Set.right_mem_Icc.2 hγ.le)
    (fun y hy => by
      exact (iteratedDerivWithin_eq_iteratedDeriv (n := 2 + 1) hu (hC y hy) hy).symm ▸ hM y hy)
  have at_zero (i : ℕ) (hi : i ≤ 3) :=
    iteratedDerivWithin_eq_iteratedDeriv (n := i) hu ((hC 0 h0).of_le (by exact_mod_cast hi)) h0
  have t2 : taylorWithinEval g 2 (Set.Icc 0 γ) 0 γ =
      g 0 + γ * iteratedDeriv 1 g 0 + γ ^ 2 / 2 * iteratedDeriv 2 g 0 := by
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval]
    norm_num [Nat.factorial, smul_eq_mul, at_zero 1 (by decide), at_zero 2 (by decide)] <;> ring <;> simp
  rw [t2, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at h1; simpa [Nat.factorial, Real.norm_eq_abs] using h1
end Calc
variable {n : ℕ}
section Along
def fieldAlong (X : imaginaryQuaternions) (a : TorusBond n → ℝ) : TorusField n := fun x i => expUnit (a (x, i) • X)
theorem holonomy_fieldAlong (X : imaginaryQuaternions) (a : TorusBond n → ℝ) (x : TorusSite n) (μ ν : Fin 4) :
    holonomy (fieldAlong X a) x μ ν =
      expUnit ((a (x, μ) + a (x + unitStep n μ, ν) - a (x + unitStep n ν, μ) - a (x, ν)) • X) := by
  simp only [holonomy, fieldAlong, SharedProofs.expUnit_smul_inv, TorusFrame.expUnit_smul_mul]; congr 2
theorem fieldAlong_zero (X : imaginaryQuaternions) : fieldAlong X (0 : TorusBond n → ℝ) = trivialField n := funext fun x => funext fun i => by
  simp [fieldAlong, trivialField, TorusFields.expUnit_zero]
variable [NeZero n]
open FieldMoves (pullParamsCLM pullParamsCLM_single)
def fieldAlongByBond (U : TorusBond n → imaginaryQuaternions) (a : TorusBond n → ℝ) : TorusField n :=
  fun x i => expUnit (a (x, i) • U (x, i))
theorem perturb_fieldAlongByBond {k : ℕ} (c : Fin k → TorusBond n)
    (U : TorusBond n → imaginaryQuaternions) (σ : Fin k → ℝ) (p : TorusBond n → ℝ) :
    perturb c (U ∘ c) σ (fieldAlongByBond U p) = fieldAlongByBond U (p + pullParamsCLM c σ) := funext fun x => funext fun i => by
  have h1 : (∑ l, if c l = (x, i) then σ l • (U ∘ c) l else 0) = (pullParamsCLM c σ (x, i)) • U (x, i) := by
    simp only [FieldMoves.pullParamsCLM, BondMoves.directions_apply, smul_eq_mul, mul_one, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_; split_ifs with h
    · simp [h]
    · simp
  simp only [perturb, fieldAlongByBond, h1, TorusFrame.expUnit_smul_mul, Pi.add_apply, add_comm]
def valueAlong (f : TorusField n → ℝ) (X : imaginaryQuaternions) (a : TorusBond n → ℝ) : ℝ := f (fieldAlong X a)
def valueAlongByBond (f : TorusField n → ℝ)
    (U : TorusBond n → imaginaryQuaternions) (a : TorusBond n → ℝ) : ℝ := f (fieldAlongByBond U a)
theorem contDiffAt_valueAlongByBond (f : TorusField n → ℝ) (U : TorusBond n → imaginaryQuaternions) (p : TorusBond n →
    ℝ) (hf : ContDiffThreeAt f (fieldAlongByBond U p)) : ContDiffAt ℝ 3 (valueAlongByBond f U) p := by
  let I := (Finset.univ : Finset (TorusBond n))
  let δ (q : TorusBond n → ℝ) (b : I) := q b • U b
  have hd : ContDiffAt ℝ 3 δ 0 := contDiffAt_pi.mpr fun b =>
    (contDiffAt_apply ℝ (fun _ => ℝ) b.val 0).smul contDiffAt_const
  have h0 : δ 0 = 0 := funext fun b => zero_smul ℝ _
  have h : ContDiffAt ℝ 3 (FreeBondMoves.alongMoves I f (fieldAlongByBond U p)) (δ 0) :=
    h0.symm ▸ FreeBondMoves.contDiffAt_alongMoves I hf
  apply Calculus.contDiffAt_of_comp_add_left
  have he (v) : FreeBondMoves.leftMovesAt I (δ v) (fieldAlongByBond U p) =
      fieldAlongByBond U (p + v) := funext fun x => funext fun i => by
    simp only [FreeBondMoves.leftMovesAt, I, Finset.mem_univ, ↓reduceDIte,
      δ, fieldAlongByBond, TorusFrame.expUnit_smul_mul, Pi.add_apply, add_comm]
  simpa only [Function.comp_def, FreeBondMoves.alongMoves, he, valueAlongByBond] using h.comp 0 hd
theorem mixedDeriv_fieldAlongByBond (f : TorusField n → ℝ) (U : TorusBond n → imaginaryQuaternions) (p : TorusBond n →
    ℝ) (hf : ContDiffThreeAt f (fieldAlongByBond U p)) {k : ℕ} (hk : k ≤ 3) (c : Fin k → TorusBond n) : mixedDeriv f
    (fieldAlongByBond U p) c (U ∘ c) = iteratedFDeriv ℝ k (valueAlongByBond f U) p (fun l => Pi.single (c l) 1) := by
  have h0 : ContDiffAt ℝ k (valueAlongByBond f U) p :=
    (contDiffAt_valueAlongByBond f U p hf).of_le (by exact_mod_cast hk)
  unfold mixedDeriv; simp_rw [perturb_fieldAlongByBond]
  simpa only [pullParamsCLM_single, valueAlongByBond] using!
    FieldMoves.iteratedFDeriv_comp_affine_zero (pullParamsCLM c) h0 (fun l => Pi.single l 1)
theorem mixedDeriv_fieldAlong (f : TorusField n → ℝ) (X : imaginaryQuaternions) (p : TorusBond n → ℝ)
    (hf : ContDiffThreeAt f (fieldAlong X p)) {k : ℕ} (hk : k ≤ 3) (c : Fin k → TorusBond n) :
    mixedDeriv f (fieldAlong X p) c (fun _ => X) = iteratedFDeriv ℝ k (valueAlong f X) p (fun l => Pi.single (c l) 1) :=
  mixedDeriv_fieldAlongByBond f (fun _ => X) p hf hk c
end Along
abbrev OffsetBond : Type := Offset × Fin 4
-- Lattice
theorem offsetSupNorm_le_of_inBox {r : ℕ} {u : Offset} (h : OffsetInBox r u) : offsetSupNorm u ≤ r := by apply ColdStepAtMirrorFrames.NearUniformTop.offsetSupNorm_le_of_withinRadius <;> assumption
section Torus
def offsetBond (Y : TorusSite n) (b : TorusBond n) : OffsetBond := (offsetFrom Y b.1, b.2)
theorem supDist_eq_offsetSupNorm (Y z : TorusSite n) : _root_.YangMills.Construction.TorusFields.supDist z Y = offsetSupNorm (offsetFrom Y z) := rfl
variable [NeZero n]
theorem bondFrom_offsetBond (Y : TorusSite n) (b : TorusBond n) : bondFrom Y (offsetBond Y b) = b := by
  simp [bondFrom, offsetBond, add_siteOfInt_offsetFrom]
theorem offsetBond_bondFrom (Y : TorusSite n) (u : OffsetBond) (hu : ∀ i, 2 * |u.1 i| < n) :
    offsetBond Y (bondFrom Y u) = u := by simp [bondFrom, offsetBond, offsetFrom_add_siteOfInt Y u.1 hu]
theorem sum_offsetBond_le_tsum (Y : TorusSite n) (F : OffsetBond → ℝ) (hF : ∀ u, 0 ≤ F u) (hs : Summable F) :
    ∑ b : TorusBond n, F (offsetBond Y b) ≤ ∑' u, F u := by
  rw [← Finset.sum_image (Function.LeftInverse.injective (bondFrom_offsetBond Y)).injOn]
  exact hs.sum_le_tsum _ fun u _ => hF u
end Torus
section Weights
variable {ℓ : StepParameters}
theorem weightRate_pos (hfit : ℓ.Admissible) : 0 < ℓ.weightRate := by
  unfold StepParameters.weightRate; positivity [hfit.rt_pos]
theorem exp_le_weight (m : ℕ) : Real.exp (ℓ.weightRate * m) ≤ ℓ.weight m := by
  unfold StepParameters.weight
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (le_max_left (1 : ℝ) (((m : ℝ) / ℓ.n₁) ^ 16000)) (Real.exp_pos (ℓ.weightRate * m)).le
attribute [local irreducible] StepParameters.weight in
theorem stepWeight_pos (m : ℕ) : 0 < ℓ.weight m := lt_of_lt_of_le (Real.exp_pos _) (exp_le_weight (ℓ := ℓ) m)
theorem div_weight_le_exp {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    C / ℓ.weight m ≤ C * Real.exp (-ℓ.weightRate * m) := by apply MirrorDensities.div_weight_le_mul_exp <;> assumption
end Weights
-- Units
abbrev quatI : imaginaryQuaternions := TorusLumps.quaternionI
theorem norm_quatI : ‖quatI‖ = 1 := _root_.YangMills.Construction.FamilyNorms.norm_quaternionI
section RotationStep
theorem add_siteOfInt_unitStep [NeZero n] (Y : TorusSite n) (u : Offset) (i : Fin 4) :
    Y + siteOfInt u + unitStep n i = Y + siteOfInt (u + latticeStep i) := by
  rw [siteOfInt_add, latticeStep, FrameTorusAction.siteOfInt_single, add_assoc]
variable [NeZero n]
theorem exists_gauge_to_potential (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ) (γ : ℝ)
    (V : TorusField n) (hV : IsAbelianWithCurvature X ω γ V) (Y : TorusSite n) (β : OffsetBond → ℝ)
    (hβ : ∀ u i j, β (u, i) + β (u + latticeStep i, j) - β (u + latticeStep j, i) - β (u, j) = ω i j)
    (r : ℕ) (hr : 2 * r < n) : ∃ g : TorusSite n → UnitQuaternion, ∀ b : OffsetBond, BondOffsetInBox r b →
      gaugeTransform g V (bondFrom Y b).1 (bondFrom Y b).2 = expUnit ((γ * β b) • X) := by
  obtain ⟨⟨θ, hθ⟩, hp⟩ := hV
  have eV : V = fieldAlong X (fun b => θ b.1 b.2) := funext fun x => funext fun i => hθ x i
  subst V
  let A : ℝ →+ Additive UnitQuaternion :=
    AddMonoidHom.mk' (fun a : ℝ => Additive.ofMul (expUnit (a • X))) (BlockAverages.expUnit_line_add X)
  -- Solve flatness in the image of the one-parameter subgroup. Every
  -- vertex of the resulting gauge therefore has a real angle.
  let q := A.rangeRestrict
  have period (a b : ℝ) : q a = q b ↔ expUnit (a • X) = expUnit (b • X) := Subtype.ext_iff
  let ρ : Offset → Fin 4 → ℝ := fun u i => θ (Y + siteOfInt u) i - γ * β (u, i)
  have flat (u : Offset) (i j : Fin 4) (hij : i < j) :
      q (ρ u i) + q (ρ (u + latticeStep i) j) = q (ρ u j) + q (ρ (u + latticeStep j) i) := by
    have h1 := hp (Y + siteOfInt u) i j hij; rw [holonomy_fieldAlong] at h1
    have e : ρ u i + ρ (u + latticeStep i) j - (ρ u j + ρ (u + latticeStep j) i) =
        (θ (Y + siteOfInt u) i + θ (Y + siteOfInt u + unitStep n i) j -
        θ (Y + siteOfInt u + unitStep n j) i - θ (Y + siteOfInt u) j) - γ * ω i j := by
      simp only [ρ, add_siteOfInt_unitStep]; rw [← hβ u i j]; ring
    rwa [← map_add, ← map_add, ← sub_eq_zero, ← map_sub, e, map_sub, sub_eq_zero, period]
  obtain ⟨g, hg⟩ := LatticeCohomology.flatConnection_isPureGauge (Multiplicative A.range)
    (fun u i => Multiplicative.ofAdd (q (ρ u i))) (fun u i j hij => congrArg Multiplicative.ofAdd (flat u i j hij))
  have lift (u : Offset) : ∃ a, q a = -(g u).toAdd := A.rangeRestrict_surjective _
  choose ψ hψ using lift
  refine ⟨fun z => expUnit (ψ (offsetFrom Y z) • X), ?_⟩; rintro ⟨u, i⟩ hb
  have decode (v : Offset) (hv : OffsetInBox r v) := offsetFrom_add_siteOfInt Y v
    (fun k => by have := hv k; omega)
  simp only [bondFrom, gaugeTransform, add_siteOfInt_unitStep, decode u hb.1, decode (u + latticeStep i) hb.2,
    fieldAlong, SharedProofs.expUnit_smul_inv, TorusFrame.expUnit_smul_mul]
  apply (period _ _).mp
  have step : q (ψ u + ρ u i) = q (ψ (u + latticeStep i)) := by
    have hρ : q (ρ u i) = (g u).toAdd + -(g (u + latticeStep i)).toAdd := congrArg Multiplicative.toAdd (hg u i)
    rw [map_add, hρ, hψ, hψ, neg_add_cancel_left]
  have e : ψ u + θ (Y + siteOfInt u) i + -ψ (u + latticeStep i) =
      ψ u + ρ u i - ψ (u + latticeStep i) + γ * β (u, i) := by
    unfold ρ; ring
  rw [e, map_add, map_sub, step, sub_self, zero_add]
end RotationStep
-- Conj
section Cut
def cutAngles (Y : TorusSite n) (r : ℕ) (β : OffsetBond → ℝ) (b : TorusBond n) : ℝ :=
  if BondOffsetInBox r (offsetBond Y b) then β (offsetBond Y b) else 0
def offsetBoxBonds (r : ℕ) : Finset OffsetBond :=
  ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(r : ℤ)) r) ×ˢ Finset.univ).filter (BondOffsetInBox r)
theorem mem_offsetBoxBonds {r : ℕ} {u : OffsetBond} : u ∈ offsetBoxBonds r ↔ BondOffsetInBox r u := by
  simp only [offsetBoxBonds, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true]
  exact ⟨fun h => h.2, fun h => ⟨fun i => abs_le.1 (h.1 i), h⟩⟩
variable [NeZero n]
theorem abs_cutAngles_le {Y : TorusSite n} {r : ℕ} {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) (b : TorusBond n) :
    |cutAngles Y r β b| ≤ K * (1 + (r : ℝ)) := by
  unfold cutAngles; split_ifs with hb
  · refine (hK _).trans ?_
    have : (offsetSupNorm (offsetBond Y b).1 : ℝ) ≤ r := by exact_mod_cast offsetSupNorm_le_of_inBox hb.1
    exact mul_le_mul_of_nonneg_left (by linarith) hK0
  · simp only [abs_zero]; positivity
theorem cutAngles_bondFrom {Y : TorusSite n} {r : ℕ} (β : OffsetBond → ℝ) (hr : 2 * r < n) (b : OffsetBond)
    (hb : BondOffsetInBox r b) : cutAngles Y r β (bondFrom Y b) = β b := by
  have h1 (k) : 2 * |b.1 k| < n := by
    have := hb.1 k; omega
  rw [cutAngles, offsetBond_bondFrom Y b h1, if_pos hb]
theorem isCold_cutAngles {Y : TorusSite n} {r : ℕ} {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) {X : imaginaryQuaternions} (hX : ‖X‖ = 1)
    {t s : ℝ} (hc : 4 * (|t| * (K * (1 + (r : ℝ)))) < s) : IsCold s (fieldAlong X (t • cutAngles Y r β)) := by
  refine TorusFields.isCold_of_bond_norm_sub_one_lt fun x i => (SharedProofs.norm_expUnit_sub_one_le _).trans_lt ?_
  rw [norm_smul, hX, mul_one, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_cutAngles_le hK0 hK _) (abs_nonneg t)).trans_lt (by linarith)
theorem sum_cutAngles_mul (Y : TorusSite n) (r : ℕ) (β : OffsetBond → ℝ) (F : TorusBond n → ℝ)
    (hr : 2 * r < n) : ∑ b, cutAngles Y r β b * F b = ∑ u ∈ offsetBoxBonds r, β u * F (bondFrom Y u) := by
  have e : ∑ b, cutAngles Y r β b * F b =
      ∑ b ∈ Finset.univ.filter (fun b => BondOffsetInBox r (offsetBond Y b)), β (offsetBond Y b) * F b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_; unfold cutAngles
    split_ifs <;> simp
  rw [e]
  have hin (u) (hu : u ∈ offsetBoxBonds r) (k) : 2 * |u.1 k| < n := by
    have := (mem_offsetBoxBonds.1 hu).1 k; omega
  refine Finset.sum_nbij' (offsetBond Y) (bondFrom Y) ?_ (fun u hu => ?_) ?_ ?_ (fun b _ => ?_)
  · exact fun b hb => mem_offsetBoxBonds.2 (Finset.mem_filter.1 hb).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa only [offsetBond_bondFrom Y u (hin u hu)] using! mem_offsetBoxBonds.1 hu
  · exact fun b _ => bondFrom_offsetBond Y b
  · exact fun u hu => offsetBond_bondFrom Y u (hin u hu)
  · rw [bondFrom_offsetBond]
end Cut
section Expansion
variable {ℓ : StepParameters} {d : ℕ} {C : ℝ} {h : LocalDensity}
theorem third_deriv_bound (hF : IsCurvatureFamilyOnMultiples ℓ d C h) (hC0 : 0 ≤ C) {n : ℕ} [NeZero n]
    (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) (Y : TorusSite n) (X : imaginaryQuaternions) (hX : ‖X‖ = 1) (p α : TorusBond n → ℝ)
    (hc : IsCold ℓ.threshold (fieldAlong X p)) (hr : 0 ≤ ℓ.weightRate) :
    |iteratedFDeriv ℝ 3 (valueAlong (h n Y) X) p (fun _ => α)| ≤
      C * (∑ b : TorusBond n, |α b| * Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y b.1)) ^ 3 := by
  have hsm := hF.smooth n hn hd Y _ hc
  rw [multilinear_apply_const_eq_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let w := fun b : TorusBond n => |α b| * Real.exp (-(ℓ.weightRate / 3) * TorusFields.supDist Y b.1)
  have hs : (∑ b, w b) ^ 3 = ∑ c : Fin 3 → TorusBond n, ∏ l, w (c l) := by
    simpa [Fintype.piFinset_univ] using Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset (TorusBond n)))
      (fun _ b => w b)
  change _ ≤ C * (∑ b, w b) ^ 3; rw [hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_; dsimp [w]
  rw [← mixedDeriv_fieldAlong (h n Y) X p hsm le_rfl c, abs_mul, Finset.abs_prod]
  have hd := hF.decay n hn hd Y _ hc 3 c (fun _ => X) (by norm_num) le_rfl (fun _ => hX)
  have hw := div_weight_le_exp (ℓ := ℓ) hC0 (supportDiam Y c)
  have hle (l) : (_root_.YangMills.Construction.TorusFields.supDist Y (c l).1 : ℝ) ≤ supportDiam Y c := by
    exact_mod_cast MirrorDensities.supDist_le_supportDiam Y c l
  have hexp : Real.exp (-ℓ.weightRate * supportDiam Y c) ≤
      ∏ l, Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y (c l).1) := by
    rw [← Real.exp_sum]; apply Real.exp_le_exp.2; rw [Fin.sum_univ_three]
    linarith only [mul_le_mul_of_nonneg_left (hle 0) hr,
      mul_le_mul_of_nonneg_left (hle 1) hr, mul_le_mul_of_nonneg_left (hle 2) hr]
  rw [Finset.prod_mul_distrib, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hd.trans (hw.trans (mul_le_mul_of_nonneg_left hexp hC0)))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
private theorem pair_eta {α : Type} (v : Fin 2 → α) : ![v 0, v 1] = v := (finTwoArrowEquiv α).symm_apply_apply v
theorem second_deriv_expand (hF : IsCurvatureFamilyOnMultiples ℓ d C h) {n : ℕ} [NeZero n] (hn : ℓ.n₀ ≤ n)
    (hd : d ∣ n) (hσ : 0 < ℓ.threshold) (Y : TorusSite n) (X : imaginaryQuaternions) (α : TorusBond n → ℝ) :
    iteratedFDeriv ℝ 2 (valueAlong (h n Y) X) 0 (fun _ => α) =
      ∑ b, ∑ b', α b * α b' * mixedDeriv (h n Y) (trivialField n) ![b, b'] ![X, X] := by
  have hsm := hF.smooth n hn hd Y (fieldAlong X 0) (by
    rw [fieldAlong_zero]
    exact TorusFields.isCold_trivialField_of_pos hσ _)
  rw [multilinear_apply_const_eq_sum, ← Fintype.sum_prod_type'
    (f := fun b b' => α b * α b' * mixedDeriv (h n Y) (trivialField n) ![b, b'] ![X, X])]
  refine Fintype.sum_equiv (finTwoArrowEquiv (TorusBond n)) _ _ fun c => ?_
  rw [← mixedDeriv_fieldAlong (h n Y) X 0 hsm (by norm_num) c, fieldAlong_zero, Fin.prod_univ_two]
  show _ = α (c 0) * α (c 1) * mixedDeriv (h n Y) (trivialField n) ![c 0, c 1] ![X, X]
  rw [pair_eta c, show ![X, X] = (fun _ : Fin 2 => X) from pair_eta (fun _ => X)]
theorem centered_second_order (hF : IsCurvatureFamilyOnMultiples ℓ d C h) (hC0 : 0 ≤ C) {n : ℕ} [NeZero n]
    (hσ : 0 < ℓ.threshold) (hn : ℓ.n₀ ≤ n) (hd : d ∣ n)
    (hrate : 0 ≤ ℓ.weightRate) (Y : TorusSite n) (X : imaginaryQuaternions) (hX : ‖X‖ = 1)
    (α : TorusBond n → ℝ) {γ : ℝ} (hγ : 0 < γ) (hcold : ∀ t : ℝ, |t| ≤ γ → IsCold ℓ.threshold (fieldAlong X (t • α))) :
    |centered h n Y (fieldAlong X (γ • α)) - γ ^ 2 / 2 * iteratedFDeriv ℝ 2 (valueAlong (h n Y) X) 0 (fun _ => α)| ≤
      (C * (∑ b : TorusBond n, |α b| * Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y b.1)) ^ 3) * γ ^ 3 / 2 := by
  set g : ℝ → ℝ := fun t => valueAlong (h n Y) X (t • α) with hg
  have hsm : ∀ t : ℝ, |t| ≤ γ → ContDiffAt ℝ 3 (valueAlong (h n Y) X) (t • α) := fun t ht =>
    contDiffAt_valueAlongByBond (h n Y) (fun _ => X) (t • α) (hF.smooth n hn hd Y _ (hcold t ht))
  have hline (t : ℝ) : ContDiffAt ℝ 3 (fun s : ℝ => s • α) t := (contDiff_id.smul contDiff_const).contDiffAt
  have hIcc : ∀ t ∈ Set.Icc 0 γ, |t| ≤ γ := fun t ht => by simpa only [abs_of_nonneg ht.1] using ht.2
  have hC : ∀ t ∈ Set.Icc 0 γ, ContDiffAt ℝ 3 g t := fun t ht =>
    ContDiffAt.comp (g := valueAlong (h n Y) X) (f := fun s : ℝ => s • α) t (hsm t (hIcc t ht)) (hline t)
  have hM : ∀ t ∈ Set.Icc 0 γ, |iteratedDeriv 3 g t| ≤
      C * (∑ b : TorusBond n, |α b| * Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y b.1)) ^ 3 := fun t ht => by
    rw [hg, iteratedDeriv_along_line _ α t le_rfl (hsm t (hIcc t ht))]
    exact third_deriv_bound hF hC0 hn hd Y X hX _ α (hcold t (hIcc t ht)) hrate
  have h1 := taylor_second_order_bound g hγ hC hM
  have hzero : iteratedDeriv 1 g 0 = 0 := by
    rw [hg, iteratedDeriv_along_line _ α 0 (by norm_num) (hsm 0 (by simpa using hγ.le)),
      zero_smul, multilinear_apply_const_eq_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hs := hF.smooth n hn hd Y _ (hcold 0 (by simpa using hγ.le)); rw [zero_smul] at hs
    rw [← mixedDeriv_fieldAlong (h n Y) X 0 hs (by norm_num) c, fieldAlong_zero,
      ColdStepAtMirrorFrames.FlatBondVariation.mixedDeriv_one_zero_of_cold_gauge hσ (hF.gauge n hn hd Y), mul_zero]
  rw [hzero, hg, iteratedDeriv_along_line _ α 0 (by norm_num) (hsm 0 (by simpa using hγ.le)), zero_smul] at h1
  simpa [centered, valueAlong, fieldAlong_zero] using h1
-- Limits on multiples of d
theorem neZero_of_n₀_le (hfit : ℓ.Admissible) {n : ℕ} (hn : ℓ.n₀ ≤ n) : NeZero n :=
  ⟨by have := hfit.n₀_ge; omega⟩
theorem n₀_le_mul (hd0 : 0 < d) {m : ℕ} (hm : ℓ.n₀ ≤ m) : ℓ.n₀ ≤ d * m := hm.trans (Nat.le_mul_of_pos_left m hd0)
attribute [local irreducible] StepParameters.weight in
theorem constant_nonneg (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h) : 0 ≤ C := by
  have hn := n₀_le_mul (ℓ := ℓ) hd0 (le_refl ℓ.n₀); have := neZero_of_n₀_le hfit hn
  have h1 := hF.decay (d * ℓ.n₀) hn (dvd_mul_right _ _) 0 (trivialField _) (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _) 1
    (fun _ => (0, 0)) (fun _ => quatI) le_rfl (by norm_num) (fun _ => norm_quatI)
  simpa only [zero_mul] using (le_div_iff₀ (stepWeight_pos (ℓ := ℓ) _)).mp ((abs_nonneg _).trans h1)
theorem contDiffThreeAt_trivialField (hfit : ℓ.Admissible) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {n : ℕ} [NeZero n] (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) (y : TorusSite n) : ContDiffThreeAt (h n y) (trivialField n) :=
  hF.smooth n hn hd y _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _)
theorem flatSecondDeriv_close (hfit : ℓ.Admissible) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {m n n' : ℕ} (hn : ℓ.n₀ ≤ n)
    (hn' : ℓ.n₀ ≤ n') (hd : d ∣ n) (hd' : d ∣ n') (hm : 2 * m + 2 < n) (hm' : 2 * m + 2 < n')
    {c c' : OffsetBond} (hc : BondOffsetInBox m c) (hc' : BondOffsetInBox m c')
    {X X' : imaginaryQuaternions} (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) :
    |flatSecondDeriv h n c c' X X' - flatSecondDeriv h n' c c' X X'| ≤ C / ℓ.weight m := by
  have := neZero_of_n₀_le hfit hn
  have := neZero_of_n₀_le hfit hn'
  have h1 := hF.local_density n n' hn hn' hd hd' 0 0 (trivialField n) (trivialField n') m hm hm'
    (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _)
    (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _) (fun _ _ => rfl) 2 ![c, c'] ![X, X'] le_rfl
    (fun l => by fin_cases l <;> assumption) (ClusterExpansionOfAStep.areUnitVectors_pair hX hX')
  rw [RunningCouplingSlope.StepDensityIsLocal.bondFrom_zero_pair,
    RunningCouplingSlope.StepDensityIsLocal.bondFrom_zero_pair] at h1
  unfold TorusLumps.centered at h1
  simpa only [flatSecondDeriv, DensityExpansion.mixedDeriv_sub_const (k := 2) (by norm_num)] using h1
private theorem flatHessianForm (hfit : ℓ.Admissible) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {n : ℕ} [NeZero n] (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) : MomentLaw.HasQuadraticFormAtIdentity (h n 0) :=
  MomentLaw.InvariantFunctionForm.of_cold_gauge hfit.σ_pos
    (fun W hW g => hF.gauge n hn hd 0 g W hW) (contDiffThreeAt_trivialField hfit hF hn hd 0)

section Limits
variable (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
include hfit hd0 hF
attribute [local irreducible] StepParameters.weight in
theorem tendsto_flatSecondDeriv_units (c c' : OffsetBond) {X X' : imaginaryQuaternions} (hX : ‖X‖ = 1)
    (hX' : ‖X'‖ = 1) : Filter.Tendsto (fun m => flatSecondDeriv h (d * m) c c' X X') Filter.atTop
    (nhds (secondDerivLimitOnMultiples d h c c' X X')) := by
  have hC0 := constant_nonneg hfit hd0 hF
  suffices hc : CauchySeq fun m => flatSecondDeriv h (d * m) c c' X X' from hc.tendsto_limUnder
  refine RunningCouplingSlope.StepDensityIsLocal.cauchy_of_pairComparison ℓ.n₀ c c'
    (RunningCouplingSlope.StepDensityIsLocal.tendsto_mul_exp_neg (weightRate_pos hfit) C) ?_
  intro n n' _ _ hn hn' m hm hm' b1 b2
  refine (flatSecondDeriv_close hfit hF (n₀_le_mul (ℓ := ℓ) hd0 hn) (n₀_le_mul (ℓ := ℓ) hd0 hn')
    (dvd_mul_right _ _) (dvd_mul_right _ _) (hm.trans_le (Nat.le_mul_of_pos_left n hd0))
    (hm'.trans_le (Nat.le_mul_of_pos_left n' hd0)) b1 b2 hX hX').trans ?_
  simpa only [neg_mul] using div_weight_le_exp (ℓ := ℓ) hC0 m
-- It suffices to take the scalar limit in one fixed unit direction.
private theorem tendsto_flatSecondDeriv_inner (c c' : OffsetBond) (X X' : imaginaryQuaternions) :
    Filter.Tendsto (fun m => flatSecondDeriv h (d * m) c c' X X') Filter.atTop
      (nhds (inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * secondDerivLimitOnMultiples d h c c' quatI quatI)) := by
  refine ((tendsto_flatSecondDeriv_units hfit hd0 hF c c' norm_quatI norm_quatI).const_mul _).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with m hm
  have hn := n₀_le_mul hd0 hm; have := neZero_of_n₀_le hfit hn
  have he := (flatHessianForm hfit hF hn (dvd_mul_right _ _)).2.2.2
  simpa only [flatSecondDeriv, AdjointInvariantForms.inner_eq_sum_imaginaryComponent,
    MomentLaw.hessianAtIdentity, show quatI = WeightedResponses.unitGenerator from rfl] using
    (he (bondFrom 0 c) (bondFrom 0 c') X X').symm
theorem tendsto_flatSecondDeriv (c c' : OffsetBond) (X X' : imaginaryQuaternions) : Filter.Tendsto
    (fun m => flatSecondDeriv h (d * m) c c' X X') Filter.atTop (nhds (secondDerivLimitOnMultiples d h c c' X X')) :=
  tendsto_nhds_limUnder ⟨_, tendsto_flatSecondDeriv_inner hfit hd0 hF c c' X X'⟩
theorem secondDerivLimit_eq_inner_mul (c c' : OffsetBond) (X X' : imaginaryQuaternions) :
    secondDerivLimitOnMultiples d h c c' X X' =
      inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * secondDerivLimitOnMultiples d h c c' quatI quatI :=
  (tendsto_flatSecondDeriv_inner hfit hd0 hF c c' X X').limUnder_eq
theorem secondDerivLimit_symm (c c' : OffsetBond) (X X' : imaginaryQuaternions) :
    secondDerivLimitOnMultiples d h c c' X X' = secondDerivLimitOnMultiples d h c' c X' X := by
  rw [secondDerivLimit_eq_inner_mul hfit hd0 hF c c' X X',
    secondDerivLimit_eq_inner_mul hfit hd0 hF c' c X' X, real_inner_comm]
  refine congrArg (fun x : ℝ => inner ℝ (X' : ℍ[ℝ]) (X : ℍ[ℝ]) * x) ?_
  refine tendsto_nhds_unique (tendsto_flatSecondDeriv hfit hd0 hF c c' quatI quatI)
    ((tendsto_flatSecondDeriv hfit hd0 hF c' c quatI quatI).congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with m hm
  have hn := n₀_le_mul hd0 hm; have := neZero_of_n₀_le hfit hn
  exact (flatHessianForm hfit hF hn (dvd_mul_right _ _)).2.1 (bondFrom 0 c') (bondFrom 0 c)
theorem flatSecondDeriv_sub_limit_le {m n : ℕ}
    (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) (hm : 2 * m + 2 < n) {c c' : OffsetBond} (hc : BondOffsetInBox m c)
    (hc' : BondOffsetInBox m c') {X X' : imaginaryQuaternions} (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) :
    |flatSecondDeriv h n c c' X X' - secondDerivLimitOnMultiples d h c c' X X'| ≤ C / ℓ.weight m := by
  have h1 := (tendsto_flatSecondDeriv_units hfit hd0 hF c c' hX hX').const_sub (flatSecondDeriv h n c c' X X')
  refine le_of_tendsto h1.abs ?_
  filter_upwards [Filter.eventually_ge_atTop (max ℓ.n₀ (2 * m + 3))] with n' hn'
  obtain ⟨hn₀, hr⟩ := max_le_iff.mp (hn'.trans (Nat.le_mul_of_pos_left n' hd0))
  exact flatSecondDeriv_close hfit hF hn hn₀ hd (dvd_mul_right _ _) hm hr hc hc' hX hX'
end Limits
section Span
variable [NeZero n]
theorem supDist_siteOfInt (u : Offset) (hu : ∀ k, 2 * |u k| < n) :
    _root_.YangMills.Construction.TorusFields.supDist (0 : TorusSite n) (0 + siteOfInt u) = offsetSupNorm u := by
  rw [_root_.YangMills.Construction.TorusFields.supDist_comm, _root_.YangMills.Construction.AbelianSecondOrder.supDist_eq_offsetSupNorm, offsetFrom_add_siteOfInt 0 u hu]
theorem supportDiam_pair (u u' : OffsetBond) (hu : ∀ k, 2 * |u.1 k| < n) (hu' : ∀ k, 2 * |u'.1 k| < n)
    (hd : ∀ k, 2 * |(u.1 - u'.1) k| < n) :
    supportDiam (0 : TorusSite n) ![bondFrom 0 u, bondFrom 0 u'] = offsetTriangleDiameter u.1 u'.1 := by
  unfold supportDiam offsetTriangleDiameter
  simp only [finset_sup_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, bondFrom, TorusFields.supDist_self]
  rw [TorusFields.supDist_comm ((0 : TorusSite n) + siteOfInt u'.1) (0 + siteOfInt u.1),
    supDist_siteOfInt _ hu, supDist_siteOfInt _ hu', BlockOffsets.supDist_translated_offsets 0 hd]
  omega
end Span
theorem abs_le_offsetSupNorm (u : Offset) (k : Fin 4) : |u k| ≤ (offsetSupNorm u : ℤ) := by apply LatticeFractionalIntegration.PowerWeightKernel.abs_apply_le_supNorm
theorem bound_of_flat_limit (hfit : ℓ.Admissible) (hd0 : 0 < d) (c c' : OffsetBond)
    (X X' : imaginaryQuaternions) {v : ℝ} {e : ℕ → ℝ}
    (ht : Filter.Tendsto (fun m => flatSecondDeriv h (d * m) c c' X X') Filter.atTop (nhds v))
    (hd : ∀ n [NeZero n], ℓ.n₀ ≤ n → d ∣ n → ∀ U V : imaginaryQuaternions, ‖U‖ = 1 → ‖V‖ = 1 →
      |flatSecondDeriv h n c c' U V| ≤ e (supportDiam (0 : TorusSite n) ![bondFrom 0 c, bondFrom 0 c'])) :
    |v| ≤ ‖X‖ * ‖X'‖ * e (offsetTriangleDiameter c.1 c'.1) := by
  obtain ⟨a, U, hU, rfl, ha⟩ := exists_eq_smul_unit X
  obtain ⟨b, V, hV, rfl, hb⟩ := exists_eq_smul_unit X'; refine le_of_tendsto ht.abs ?_
  filter_upwards [Filter.eventually_ge_atTop (max ℓ.n₀ (2 * (offsetSupNorm c.1 + offsetSupNorm c'.1) + 1))]
    with m hm
  have hn := hm.trans (Nat.le_mul_of_pos_left m hd0)
  have hn₀ := le_of_max_le_left hn; have hr := le_of_max_le_right hn
  have := neZero_of_n₀_le hfit hn₀
  have hsmall (u : Offset) (hu : offsetSupNorm u ≤ offsetSupNorm c.1 + offsetSupNorm c'.1) (k : Fin 4) :
      2 * |u k| < d * m := by
    have := abs_le_offsetSupNorm u k; omega
  have hf := hd (d * m) hn₀ (dvd_mul_right _ _) U V hU hV
  rw [supportDiam_pair c c' (hsmall _ (by omega)) (hsmall _ (by omega))
    (hsmall _ (PatchPotentials.supNorm_sub_le _ _))] at hf
  rw [flatSecondDeriv, TorusFields.mixedDeriv_scale_pair, smul_eq_mul, abs_mul, abs_mul, ha, hb]
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg (norm_nonneg _) (norm_nonneg _))
theorem exp_le_split {δ t r s s' : ℝ} (hδ : 0 ≤ δ) (h1 : r ≤ t) (h2 : s ≤ t) (h3 : s' ≤ t) :
    Real.exp (-δ * t) ≤ Real.exp (-(δ / 2) * r) * (Real.exp (-(δ / 4) * s) * Real.exp (-(δ / 4) * s')) := by
  rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
theorem secondDerivLimit_decay (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    (c c' : OffsetBond) (X X' : imaginaryQuaternions) :
    |secondDerivLimitOnMultiples d h c c' X X'| ≤ ‖X‖ * ‖X'‖ * (C * Real.exp (-ℓ.weightRate *
      (max (offsetSupNorm c.1) (offsetSupNorm c'.1) : ℕ))) := by
  have hC0 := constant_nonneg hfit hd0 hF
  refine (bound_of_flat_limit hfit hd0 c c' X X' (e := fun m => C / ℓ.weight m)
    (tendsto_flatSecondDeriv hfit hd0 hF c c' X X') ?_).trans ?_
  · exact @fun n _ hn hd U V hU hV =>
      hF.decay n hn hd 0 (trivialField n) (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _) 2
        ![bondFrom 0 c, bondFrom 0 c'] ![U, V] (by norm_num) (by norm_num)
        (ClusterExpansionOfAStep.areUnitVectors_pair hU hV)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (div_weight_le_exp hC0 _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (Nat.cast_le.2 (le_max_left _ _))
    (neg_nonpos.2 (weightRate_pos hfit).le))
theorem summable_secondDerivLimit (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {B B' : OffsetBond → imaginaryQuaternions} (hB : HasPolynomialGrowth B) (hB' : HasPolynomialGrowth B') :
    Summable fun cc : OffsetBond × OffsetBond => secondDerivLimitOnMultiples d h cc.1 cc.2 (B cc.1) (B' cc.2) := by
  have hs := summable_probes hB hB' (weightRate_pos hfit)
    (fun c c' => max (offsetSupNorm c.1) (offsetSupNorm c'.1)) (fun _ _ => le_rfl)
  refine Summable.of_norm_bounded (hs.mul_right C) (fun cc => ?_); rw [Real.norm_eq_abs]
  refine (secondDerivLimit_decay hfit hd0 hF cc.1 cc.2 _ _).trans_eq ?_; rw [neg_mul]; ring
-- Beta
def symmetricAngle (ω : Fin 4 → Fin 4 → ℝ) (c : OffsetBond) : ℝ := (1 / 2) * ∑ ν, ((c.1 ν : ℤ) : ℝ) * ω ν c.2
theorem symmetricAngle_step (ω : Fin 4 → Fin 4 → ℝ) (u : Offset) (i j : Fin 4) :
    symmetricAngle ω (u + latticeStep i, j) = symmetricAngle ω (u, j) + (1 / 2) * ω i j := by
  simp only [symmetricAngle, latticeStep, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  congr 2; rw [Fintype.sum_eq_single i]
  · simp
  · intro ν hν; simp [hν]
theorem abs_angle_entry_le (ω : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : |ω i j| ≤ ‖ω‖ :=
  (norm_le_pi_norm (ω i) j).trans (norm_le_pi_norm ω i)
theorem abs_symmetricAngle_le (ω : Fin 4 → Fin 4 → ℝ) (c : OffsetBond) :
    |symmetricAngle ω c| ≤ 2 * ‖ω‖ * (1 + (offsetSupNorm c.1 : ℝ)) := by
  have h (ν) (_ : ν ∈ Finset.univ) : |((c.1 ν : ℤ) : ℝ) * ω ν c.2| ≤ (offsetSupNorm c.1 : ℝ) * ‖ω‖ := by
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast abs_le_offsetSupNorm c.1 ν)
      (abs_angle_entry_le ω ν c.2) (abs_nonneg _) (by positivity)
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  unfold symmetricAngle; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  push_cast at hb; linarith only [hb, norm_nonneg ω]
theorem linearPotential_curvatureAlong (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ) (c : OffsetBond) :
    linearPotential (curvatureAlong X ω) c = symmetricAngle ω c • X := by
  simp only [linearPotential, curvatureAlong, symmetricAngle, mul_smul, Finset.sum_smul]
-- Value
def thirdOrderConstant (ℓ : StepParameters) (C K : ℝ) : ℝ := C * (K * ∑' u, decayWeight (ℓ.weightRate / 3) 1 u) ^ 3
theorem sum_cutAngles_bound {n : ℕ} [NeZero n] (hfit : ℓ.Admissible) (Y : TorusSite n) (r : ℕ)
    {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) :
    ∑ b : TorusBond n, |cutAngles Y r β b| * Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y b.1) ≤
      K * ∑' u, decayWeight (ℓ.weightRate / 3) 1 u := by
  have hr := weightRate_pos hfit
  have hs := summable_decayWeight (b := ℓ.weightRate / 3) (by positivity) 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_offsetBond_le_tsum Y _ (decayWeight_nonneg _ _) hs) hK0)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
  rw [TorusFields.supDist_comm Y b.1, supDist_eq_offsetSupNorm]; simp only [decayWeight, pow_one, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le; rw [cutAngles]
  split
  · exact hK _
  · rw [abs_zero]; positivity
def boxSecondSum (h : LocalDensity) (n r : ℕ) (β : OffsetBond → ℝ) (X : imaginaryQuaternions) : ℝ :=
  ∑ u ∈ offsetBoxBonds r, ∑ u' ∈ offsetBoxBonds r, β u * β u' * flatSecondDeriv h n u u' X X
theorem centered_sub_boxSecondSum (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {n : ℕ} [NeZero n]
    (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) (X : imaginaryQuaternions) (hX : ‖X‖ = 1) (ω : Fin 4 → Fin 4 → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (V : TorusField n) (hV : IsAbelianWithCurvature X ω γ V) (hcV : IsCold ℓ.threshold V)
    (Y : TorusSite n) (β : OffsetBond → ℝ)
    (hβ : ∀ u i j, β (u, i) + β (u + latticeStep i, j) - β (u + latticeStep j, i) - β (u, j) = ω i j)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) {r : ℕ} (hr : 2 * r + 2 < n)
    (hcold : 4 * (γ * (K * (1 + (r : ℝ)))) < ℓ.threshold) : |centered h n Y V - γ ^ 2 / 2 * boxSecondSum h n r β X| ≤
      C * Real.exp (-ℓ.weightRate * r) + thirdOrderConstant ℓ C K * γ ^ 3 / 2 := by
  have hC0 := constant_nonneg hfit hd0 hF
  have hrate := weightRate_pos hfit
  obtain ⟨g, hg⟩ := exists_gauge_to_potential X ω γ V hV Y β hβ r (by omega)
  -- Compare at the origin directly, where the Hessian already defines the box sum.
  set α : TorusBond n → ℝ := cutAngles (0 : TorusSite n) r β with hα
  have hcoldt (t : ℝ) (ht : |t| ≤ γ) : IsCold ℓ.threshold (fieldAlong X (t • α)) := by
    refine isCold_cutAngles hK0 hK hX (lt_of_le_of_lt ?_ hcold)
    nlinarith [(show 0 ≤ K * (1 + (r : ℝ)) by positivity)]
  have hW : IsCold ℓ.threshold (gaugeTransform g V) := fun x μ ν hμ => by
    simpa only [_root_.YangMills.Construction.TorusFields.curvature_gaugeTransform] using! hcV x μ ν hμ
  have hW' := hcoldt γ (by rw [abs_of_pos hγ])
  have hag : FieldsAgreeNear (gaugeTransform g V) (fieldAlong X (γ • α)) Y 0 r := fun b hb => by
    rw [hg b hb]; change _ = expUnit ((γ * cutAngles 0 r β (bondFrom (0 : TorusSite n) b)) • X)
    rw [cutAngles_bondFrom β (by omega) b hb]
  have e2 := hF.local_density n n hn hn hd hd Y 0 _ _ r hr hr hW hW' hag 0 Fin.elim0 Fin.elim0 (by norm_num)
    (fun l => l.elim0) (fun l => l.elim0)
  rw [mixedDeriv_of_fin_zero, mixedDeriv_of_fin_zero] at e2
  simp only [centered, hF.gauge n hn hd Y g V hcV] at e2
  have e4 := centered_second_order hF hC0 hfit.σ_pos hn hd hrate.le 0 X hX α hγ hcoldt
  have e5 : iteratedFDeriv ℝ 2 (valueAlong (h n 0) X) 0 (fun _ => α) = boxSecondSum h n r β X := by
    rw [second_deriv_expand hF hn hd hfit.σ_pos 0 X α]; simp only [mul_assoc, ← Finset.mul_sum]
    rw [hα, sum_cutAngles_mul (0 : TorusSite n) r β _ (by omega)]; unfold boxSecondSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_cutAngles_mul (0 : TorusSite n) r β _ (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun u' _ => (mul_assoc _ _ _).symm
  rw [e5] at e4
  have e6 := sum_cutAngles_bound hfit (0 : TorusSite n) r hK0 hK (β := β)
  refine (abs_sub_le _ (centered h n 0 (fieldAlong X (γ • α))) _).trans
    (add_le_add (e2.trans (div_weight_le_exp (ℓ := ℓ) hC0 r)) (e4.trans ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => by positivity) e6 3) hC0)
    (by positivity)) (by norm_num)
theorem limit_divergence (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    (X : imaginaryQuaternions) (c : OffsetBond) (u : Offset) : ∑ i, (secondDerivLimitOnMultiples d h
    (u - latticeStep i, i) c X X - secondDerivLimitOnMultiples d h (u, i) c X X) = 0 := by
  have ht := fun b => tendsto_flatSecondDeriv hfit hd0 hF b c X X
  have hl := tendsto_finsetSum Finset.univ fun i _ => (ht (u - latticeStep i, i)).sub (ht (u, i))
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with m hm
  have hn := n₀_le_mul hd0 hm; have := neZero_of_n₀_le hfit hn
  let H : SlopeCoefficient.GaugeTotal := fun n => h n 0
  have hg : SlopeCoefficient.IsGaugeFunctionNear H (d * m) := by
    refine ⟨fun k b U => ((contDiffThreeAt_trivialField hfit hF hn (dvd_mul_right _ _) 0)
      k b U).of_le (by norm_num), ?_⟩
    have hc : ∀ᶠ V in nhds (trivialField (d * m)), IsCold ℓ.threshold V :=
      (TorusFields.eventually_bond_norm_sub_one_lt (Site := TorusSite (d * m))
        (div_pos hfit.σ_pos (by norm_num : (0 : ℝ) < 4))).mono fun _ =>
          TorusFields.isCold_of_bond_norm_sub_one_lt
    exact ((continuous_snd.tendsto _).eventually hc).mono fun p hp => hF.gauge _ hn (dvd_mul_right _ _) 0 p.1 p.2 hp
  have hz := SlopeCoefficient.Pullback.hessianAtTrivial_divergence_of_gaugeFunctionNear
    hg X (bondFrom 0 c) (siteOfInt u)
  simpa only [flatSecondDeriv, SlopeCoefficient.hessianAtTrivial, H, SlopeCoefficient.Pullback.bondFrom_zero,
    show latticeStep = RunningCouplingSlope.CoefficientFromDensity.latticeUnit from rfl,
    RunningCouplingSlope.CoefficientFromDensity.siteOfInt_sub_latticeUnit] using hz.symm
-- Close
def pairDecayWeight (ℓ : StepParameters) (cc : OffsetBond × OffsetBond) : ℝ :=
  decayWeight (ℓ.weightRate / 4) 1 cc.1 * decayWeight (ℓ.weightRate / 4) 1 cc.2
theorem summable_pairDecayWeight (hfit : ℓ.Admissible) : Summable (pairDecayWeight ℓ) := by
  have hr := weightRate_pos hfit
  exact Summable.mul_of_nonneg (summable_decayWeight (by positivity) 1) (summable_decayWeight (by positivity) 1)
    (decayWeight_nonneg _ _) (decayWeight_nonneg _ _)
theorem pairDecayWeight_nonneg (cc : OffsetBond × OffsetBond) : 0 ≤ pairDecayWeight ℓ cc :=
  mul_nonneg (decayWeight_nonneg _ _ _) (decayWeight_nonneg _ _ _)
def boxCloseConstant (ℓ : StepParameters) (C K : ℝ) : ℝ := C * K ^ 2 * ∑' cc, pairDecayWeight ℓ cc
theorem norm_pair_le {K : ℝ} {β : OffsetBond → ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ)))
    {C E F r : ℝ} (cc : OffsetBond × OffsetBond) (hC0 : 0 ≤ C)
    (hE : |E| ≤ C * (r * (Real.exp (-(F / 4) * offsetSupNorm cc.1.1) * Real.exp (-(F / 4) * offsetSupNorm cc.2.1)))) :
    ‖β cc.1 * β cc.2 * E‖ ≤ C * K ^ 2 * r * (decayWeight (F / 4) 1 cc.1 * decayWeight (F / 4) 1 cc.2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul (hK cc.1) (hK cc.2) (abs_nonneg _) (by positivity)) hE
    (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [decayWeight, pow_one]; ring
theorem boxSecondSum_sub_tsum_le (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    {n : ℕ} (hn : ℓ.n₀ ≤ n) (hd : d ∣ n) {r : ℕ} (hr : 2 * r + 2 < n) (X : imaginaryQuaternions) (hX : ‖X‖ = 1)
    {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) :
    |boxSecondSum h n r β X -
        ∑' cc : OffsetBond × OffsetBond, β cc.1 * β cc.2 * secondDerivLimitOnMultiples d h cc.1 cc.2 X X| ≤
      boxCloseConstant ℓ C K * Real.exp (-(ℓ.weightRate / 2) * r) := by
  have hC0 := constant_nonneg hfit hd0 hF
  have hrate := weightRate_pos hfit
  have hpw := summable_pairDecayWeight (ℓ := ℓ) hfit
  set e : ℝ := Real.exp (-(ℓ.weightRate / 2) * r) with he
  let F₁ : OffsetBond × OffsetBond → ℝ := fun cc => if cc.1 ∈ offsetBoxBonds r ∧ cc.2 ∈ offsetBoxBonds r then
    β cc.1 * β cc.2 * flatSecondDeriv h n cc.1 cc.2 X X else 0
  let F₂ : OffsetBond × OffsetBond → ℝ := fun cc => β cc.1 * β cc.2 * secondDerivLimitOnMultiples d h cc.1 cc.2 X X
  have hs1 : HasSum F₁ (boxSecondSum h n r β X) := by
    have hs : HasSum F₁ (∑ cc ∈ offsetBoxBonds r ×ˢ offsetBoxBonds r, F₁ cc) :=
      hasSum_sum_of_ne_finset_zero fun cc hcc => if_neg (fun hh => hcc (Finset.mem_product.2 hh))
    rw [Finset.sum_product] at hs
    convert hs using 1
    unfold boxSecondSum; refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u' hu' => ?_
    simp only [F₁, if_pos (And.intro hu hu')]
  have hq (cc : OffsetBond × OffsetBond) : |secondDerivLimitOnMultiples d h cc.1 cc.2 X X| ≤
      C * Real.exp (-ℓ.weightRate * ((max (offsetSupNorm cc.1.1) (offsetSupNorm cc.2.1) : ℕ) : ℝ)) := by
    simpa only [hX, one_mul] using secondDerivLimit_decay hfit hd0 hF cc.1 cc.2 X X
  have hbound (cc) : ‖F₁ cc - F₂ cc‖ ≤ C * K ^ 2 * e * pairDecayWeight ℓ cc := by
    by_cases hin : cc.1 ∈ offsetBoxBonds r ∧ cc.2 ∈ offsetBoxBonds r
    · have b1 := mem_offsetBoxBonds.1 hin.1; have b2 := mem_offsetBoxBonds.1 hin.2
      simp only [F₁, F₂, if_pos hin, ← mul_sub]; refine norm_pair_le hK0 hK cc hC0 ?_
      refine (flatSecondDeriv_sub_limit_le hfit hd0 hF hn hd hr b1 b2 hX hX).trans ((div_weight_le_exp hC0 r).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have s1 : (offsetSupNorm cc.1.1 : ℝ) ≤ r := by exact_mod_cast offsetSupNorm_le_of_inBox b1.1
      have s2 : (offsetSupNorm cc.2.1 : ℝ) ≤ r := by exact_mod_cast offsetSupNorm_le_of_inBox b2.1
      exact exp_le_split hrate.le le_rfl s1 s2
    · simp only [F₁, F₂, if_neg hin, zero_sub, norm_neg]
      refine norm_pair_le hK0 hK cc hC0 ((hq cc).trans (mul_le_mul_of_nonneg_left ?_ hC0))
      have hbig : r ≤ max (offsetSupNorm cc.1.1) (offsetSupNorm cc.2.1) := Decidable.byContradiction fun hc => by
        have ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge hc)
        exact hin ⟨mem_offsetBoxBonds.2 (SharedProofs.bondOffsetInBox_of_offsetNorm _ h₁),
          mem_offsetBoxBonds.2 (SharedProofs.bondOffsetInBox_of_offsetNorm _ h₂)⟩
      exact exp_le_split hrate.le (by exact_mod_cast hbig) (by exact_mod_cast le_max_left _ _)
        (by exact_mod_cast le_max_right _ _)
  have hg : HasSum (fun cc => C * K ^ 2 * e * pairDecayWeight ℓ cc)
    (C * K ^ 2 * e * ∑' cc, pairDecayWeight ℓ cc) := hpw.hasSum.mul_left _
  have hres : Summable (fun cc => F₁ cc - F₂ cc) := Summable.of_norm_bounded hg.summable hbound
  have hs2 : Summable F₂ := (hs1.summable.sub hres).congr fun cc => sub_sub_cancel (F₁ cc) (F₂ cc)
  have hdiff := hs1.sub hs2.hasSum
  have h3 := tsum_of_norm_bounded hg hbound
  rw [hdiff.tsum_eq, Real.norm_eq_abs] at h3; exact h3.trans_eq (mul_right_comm _ _ _)
-- Value Beta
theorem curvature_le_of_abelian {n : ℕ} {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {ω : Fin 4 → Fin 4 → ℝ}
    {γ : ℝ} {V : TorusField n} (hV : IsAbelianWithCurvature X ω γ V) (x : TorusSite n) {μ ν : Fin 4} (hμ : μ < ν) :
    curvature V x μ ν ≤ |γ * ω μ ν| := by
  rw [curvature, hV.2 x μ ν hμ]
  exact (SharedProofs.norm_expUnit_sub_one_le _).trans_eq (by rw [norm_smul, hX, mul_one, Real.norm_eq_abs])
-- Choose one threshold for the combined cubic error.
open Filter in
theorem uniform_centered_sub_symmetric_le {ℓ : StepParameters} {d : ℕ} {C : ℝ} (hfit : ℓ.Admissible)
    (hd0 : 0 < d) (hC0 : 0 ≤ C) (ω : Fin 4 → Fin 4 → ℝ) (hω : ∀ i j, ω i j = - ω j i) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ h : LocalDensity, IsCurvatureFamilyOnMultiples ℓ d C h →
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ (n : ℕ) [NeZero n], d ∣ n →
      4 * Real.log (1 / γ) ^ 2 + 4 < n → ∀ (X : imaginaryQuaternions) (V : TorusField n), ‖X‖ = 1 →
        IsAbelianWithCurvature X ω γ V → ∀ Y : TorusSite n, |centered h n Y V - γ ^ 2 / 2 *
          ∑' cc : OffsetBond × OffsetBond, symmetricAngle ω cc.1 * symmetricAngle ω cc.2 *
            secondDerivLimitOnMultiples d h cc.1 cc.2 X X| ≤ ε * γ ^ 2 := by
  have hrate := weightRate_pos hfit
  set K := 2 * ‖ω‖ with hKd
  have hK0 : 0 ≤ K := by positivity
  have hK := abs_symmetricAngle_le ω
  let A := C + (thirdOrderConstant ℓ C K + boxCloseConstant ℓ C K) / 2
  have hsmall : Tendsto (fun L : ℝ => 4 * (Real.exp (-L) * (K * (2 + L ^ 2)))) atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (8 * K)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (4 * K))
    simp only [mul_zero, add_zero] at h; exact h.congr fun L => by ring
  have herror : Tendsto (fun L : ℝ => A * Real.exp (-L)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3 / ℓ.weightRate)).and ((eventually_ge_atTop (ℓ.n₀ : ℝ)).and
      ((hsmall.eventually_lt_const hfit.σ_pos).and (herror.eventually_lt_const hε))))
  refine ⟨Real.exp (-L₀), Real.exp_pos _, fun h hF γ hγ hγ₀ n _ hd hside X V hX hV Y => ?_⟩
  set L := Real.log (1 / γ) with hLd
  have hγL : Real.exp (-L) = γ := by
    rw [hLd, Real.log_div one_ne_zero hγ.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hγ]
  have hLL := le_of_lt (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (hγL.trans_lt hγ₀)))
  obtain ⟨l1, hN, l3, err⟩ := hL₀ L hLL; have l0 : 0 ≤ L := (by positivity : 0 ≤ (ℓ.n₀ : ℝ)).trans hN
  rw [hγL] at l3 err
  have l2 : γ * K < ℓ.threshold := by
    linarith only [l3, mul_nonneg hγ.le hK0, mul_nonneg (mul_nonneg hγ.le hK0) (sq_nonneg L)]
  set r : ℕ := ⌈L ^ 2⌉₊ with hr; have r1 : L ^ 2 ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) < L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrn : 2 * r + 2 < n := by
    suffices ((2 * r + 2 : ℕ) : ℝ) < n by exact_mod_cast this
    · push_cast; linarith [sq_nonneg L]
  have hn : ℓ.n₀ ≤ n := by exact_mod_cast (show (ℓ.n₀ : ℝ) ≤ n by nlinarith [sq_nonneg (L - 1)])
  have hcV : IsCold ℓ.threshold V := by
    refine @fun x μ ν hμ => lt_of_le_of_lt (curvature_le_of_abelian hX hV x hμ) (lt_of_le_of_lt ?_ l2)
    rw [abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left ((abs_angle_entry_le ω μ ν).trans (by linarith [norm_nonneg ω])) hγ.le
  have hcold : 4 * (γ * (K * (1 + (r : ℝ)))) < ℓ.threshold := by
    refine lt_of_le_of_lt ?_ l3
    have h1 : K * (1 + (r : ℝ)) ≤ K * (2 + L ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK0
    linarith [mul_le_mul_of_nonneg_left h1 hγ.le]
  have e1 := centered_sub_boxSecondSum hfit hd0 hF hn hd X hX ω hγ V hV hcV Y (symmetricAngle ω)
    (fun u i j => by rw [symmetricAngle_step, symmetricAngle_step, hω j i]; ring) hK0 hK hrn hcold
  have e2 := boxSecondSum_sub_tsum_le hfit hd0 hF hn hd hrn X hX hK0 hK
  set Q := ∑' cc : OffsetBond × OffsetBond, symmetricAngle ω cc.1 * symmetricAngle ω cc.2 *
    secondDerivLimitOnMultiples d h cc.1 cc.2 X X with hQ
  set S := boxSecondSum h n r (symmetricAngle ω) X with hS
  have l1' : 3 * L ≤ ℓ.weightRate * L ^ 2 := by
    have h2 : 3 ≤ L * ℓ.weightRate := (div_le_iff₀ hrate).1 l1
    exact le_of_le_of_eq (b := (L * ℓ.weightRate) * L) (mul_le_mul_of_nonneg_right h2 l0) (by ring)
  have l1'' : ℓ.weightRate * L ^ 2 ≤ ℓ.weightRate * r := mul_le_mul_of_nonneg_left r1 hrate.le
  have x1 : Real.exp (-ℓ.weightRate * r) ≤ γ ^ 3 := by
    rw [← hγL, ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith
  have x2 : Real.exp (-(ℓ.weightRate / 2) * r) ≤ γ := by rw [← hγL, Real.exp_le_exp]; linarith
  have hcc0 : 0 ≤ boxCloseConstant ℓ C K := by
    unfold boxCloseConstant; positivity [(tsum_nonneg pairDecayWeight_nonneg : 0 ≤ ∑' cc, pairDecayWeight ℓ cc)]
  have hdif : |S - Q| ≤ boxCloseConstant ℓ C K * γ := e2.trans (mul_le_mul_of_nonneg_left x2 hcc0)
  refine (abs_sub_le _ (γ ^ 2 / 2 * S) (γ ^ 2 / 2 * Q)).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ ^ 2 / 2)]
  refine (add_le_add e1 (mul_le_mul_of_nonneg_left hdif (by positivity : 0 ≤ γ ^ 2 / 2))).trans ?_
  have htotal := mul_le_mul_of_nonneg_right err.le (sq_nonneg γ)
  unfold A at htotal; linarith only [htotal, mul_le_mul_of_nonneg_left x1 hC0]
end Expansion
-- Statement
theorem exists_side_large (l : ℕ) (hl : 0 < l) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → 0 < 2 * Real.pi * l / (n : ℝ) ^ 2 ∧ 2 * Real.pi * l / (n : ℝ) ^ 2 < γ₀ ∧
      4 * Real.log (1 / (2 * Real.pi * l / (n : ℝ) ^ 2)) ^ 2 + 4 < n := by
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have ha : 1 ≤ 2 * Real.pi * l := by nlinarith [Real.pi_gt_three]
  have hlog := ExponentialPowerBounds.eventually_inverse_square_log_bound (C := 1 / 8) ha hγ₀ (by norm_num)
  apply Filter.eventually_atTop.1
  filter_upwards [hlog, Filter.eventually_ge_atTop (9 : ℕ)] with n ⟨hpos, hlt, hN⟩ hn
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hpos, hlt, by linarith⟩
theorem secondDerivLimit_symmetricAngle {ℓ : StepParameters} {d : ℕ} {C : ℝ} {h : LocalDensity}
    (hfit : ℓ.Admissible) (hd0 : 0 < d) (hF : IsCurvatureFamilyOnMultiples ℓ d C h)
    (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ) (c c' : OffsetBond) : secondDerivLimitOnMultiples d h c c'
    (linearPotential (curvatureAlong X ω) c) (linearPotential (curvatureAlong X ω) c') =
    symmetricAngle ω c * symmetricAngle ω c' * secondDerivLimitOnMultiples d h c c' X X := by
  rw [linearPotential_curvatureAlong, linearPotential_curvatureAlong,
    secondDerivLimit_eq_inner_mul hfit hd0 hF, secondDerivLimit_eq_inner_mul hfit hd0 hF c c' X X]
  simp only [Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right]; ring
theorem secondOrderOnMultiplesOfSide : SecondOrderOnMultiplesOfSide := fun ℓ hfit d hd0 C h hF => by
  refine ⟨tendsto_flatSecondDeriv hfit hd0 hF, secondDerivLimit_eq_inner_mul hfit hd0 hF,
    secondDerivLimit_symm hfit hd0 hF, fun A A' _ _ => summable_secondDerivLimit hfit hd0 hF
    (growth_linearPotential A) (growth_linearPotential A'), fun ω X hω hX => ?_⟩
  refine ⟨_, (summable_secondDerivLimit hfit hd0 hF (growth_linearPotential (curvatureAlong X ω))
    (growth_linearPotential (curvatureAlong X ω)) :).hasSum, fun ε hε => ?_⟩
  obtain ⟨γ₀, h0, hγ⟩ := uniform_centered_sub_symmetric_le hfit hd0 (constant_nonneg hfit hd0 hF) ω hω hε
  obtain ⟨n₁, hn₁⟩ := exists_side_large 1 one_pos h0; refine ⟨n₁, fun n _ hn hd V hV Y => ?_⟩
  obtain ⟨a, b, c⟩ := hn₁ n hn
  simp only [secondDerivLimit_symmetricAngle hfit hd0 hF]; exact hγ h hF _ a b n hd c X V hX hV Y
end AbelianSecondOrder
end YangMills.Construction
end
