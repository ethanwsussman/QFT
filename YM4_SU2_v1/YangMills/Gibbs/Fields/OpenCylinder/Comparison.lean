import YangMills.Gibbs.Fields.LocalGibbsEquations
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndSpaceOfMeasures
import YangMills.Gibbs.Fields.BondsAndCutPlaquettesAtAMirror
import YangMills.Gibbs.Reflection.CrossingWeightExpansionHolds
open scoped ComplexOrder ComplexConjugate Classical

/-! Open-cylinder comparison, the crossing weight and the compactness criterion. -/
/-! The scalar part of reflection comparison on an open cylinder.
Here D(n) is the logarithm of the partition function of a cylinder of length 2(n+1),
measured in pairs of slabs. In particular, an interval of length zero is never used. -/
noncomputable section
namespace YangMills.Construction.NormalFamilies.OpenCylinder
open Filter Topology

structure Growth (D : ℕ → ℝ) : Prop where
  convex : ∀ n, 2 * D (n+1) ≤ D n + D (n+2)
  doubling : ∃ K, ∀ n, D (2*n+1) ≤ 2 * D n + K

variable {D : ℕ → ℝ}
def slope (D : ℕ → ℝ) (n : ℕ) := D (n+1) - D n
def intercept (D : ℕ → ℝ) (n : ℕ) := D n - (n+1 : ℝ)*slope D n

theorem Growth.mono (h : Growth D) : Monotone (slope D) := monotone_nat_of_le_succ fun n => by
  unfold slope; linarith [h.convex n]

theorem Growth.secant (h : Growth D) {a b : ℕ} (h₁ : a ≤ b) : (b-a : ℝ) * slope D a ≤ D b - D a ∧
    D b - D a ≤ (b-a : ℝ) * slope D b := by
  have seg (x : ℝ) : (b-a : ℝ) * x = ∑ _ ∈ Finset.Ico a b, x := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub h₁]
  rw [seg (slope D a), seg (slope D b), ← Finset.sum_Ico_sub D h₁]
  exact ⟨Finset.sum_le_sum fun _ hi => h.mono (Finset.mem_Ico.mp hi).1,
    Finset.sum_le_sum fun _ hi => h.mono (Finset.mem_Ico.mp hi).2.le⟩

theorem Growth.bdd (h : Growth D) : BddBelow (Set.range (intercept D)) := by
  obtain ⟨K,hK⟩ := h.doubling; refine ⟨-K, ?_⟩; rintro _ ⟨n,rfl⟩
  have s := (h.secant (a := n) (b := 2*n+1) (by omega)).1; push_cast at s
  unfold intercept; linarith [hK n]

theorem Growth.uniform (h : Growth D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a b m, N ≤ a → N ≤ b → a+b = 2*m → D a + D b - 2*D m ≤ ε := by
  obtain ⟨N,hN⟩ := exists_lt_of_ciInf_lt (f := intercept D) (lt_add_of_pos_right (⨅ i, intercept D i) hε)
  refine ⟨N,fun a b m ha hb he => ?_⟩
  have step {x y : ℕ} (hx : N ≤ x) (hy : x ≤ y) (he : x+y = 2*m) : D x + D y - 2*D m ≤ ε := by
    -- Bound both secants by the slope at the farther endpoint.
    have hd : intercept D N - intercept D y ≤ ε := by linarith [ciInf_le h.bdd y]
    have hxy : (x:ℝ) + y = 2*m := by exact_mod_cast he
    have hNx : (N:ℝ) ≤ x := by exact_mod_cast hx
    unfold intercept at hd
    linarith only [hd, (h.secant hx).2, (h.secant (show m ≤ y by omega)).2,
      mul_le_mul_of_nonneg_left (h.mono hy) (sub_nonneg.mpr hNx),
      mul_le_mul_of_nonneg_left (h.mono (hx.trans hy)) (show (0:ℝ) ≤ N+1 by positivity),
      congrArg (fun z : ℝ => z * slope D y) hxy]
  rcases le_total a b with h₁ | h₂
  · exact step ha h₁ he
  · rw [add_comm (D a)]; exact step hb h₂ ((Nat.add_comm _ _).trans he)

/-- The asymmetric cylinder and its right-hand double differ in their test means
by at most the corresponding normalized partition-function defect. -/
def Cut (Z : ℕ → ℝ) (a b m : ℕ) (M p q : ℝ) : Prop := a+b = 2*m ∧ (Z m*(p-q))^2 ≤ (Z a * Z b - Z m^2) * M^2

variable {Z : ℕ → ℝ}

theorem Growth.compare (h : Growth (fun n => Real.log (Z n))) (hZ : ∀ n, 0 < Z n)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ a b m p q, N ≤ a → N ≤ b → Cut Z a b m M p q → |p-q| ≤ ε := by
  let δ := ε^2 / (1 + M^2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := h.uniform (Real.log_pos (show 1 < 1 + δ by linarith))
  refine ⟨N,fun a b m p q ha hb hcut => ?_⟩
  have hz := Real.exp_le_exp.mpr (hN a b m ha hb hcut.1)
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (hZ _), Real.exp_log (hZ _),
    two_mul, Real.exp_add, Real.exp_log (hZ _), ← sq, Real.exp_log (by positivity)] at hz
  have hm := pow_pos (hZ m) 2; have he : δ * (1 + M^2) = ε^2 := div_mul_cancel₀ _ (by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]; apply le_of_mul_le_mul_left _ hm; rw [← mul_pow]
  exact hcut.2.trans (by linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hz) (sq_nonneg M),
     mul_le_mul_of_nonneg_left (show δ * M^2 ≤ ε^2 by linarith) hm.le])

/-- To compare the original cylinder to a centered cylinder, choose *one cut*
below the entire support, so that the two reflected right parts coincide. -/
theorem Growth.compareCentered (h : Growth (fun n => Real.log (Z n))) (hZ : ∀ n, 0 < Z n)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ a b c m n p q r, N ≤ a → N ≤ b → N ≤ c →
      Cut Z a b m M p r → Cut Z c b n M q r → |p-q| ≤ ε := by
  obtain ⟨N,hN⟩ := h.compare hZ M (half_pos hε); refine ⟨N,fun a b c m n p q r ha hb hc h₁ h₂ => ?_⟩
  exact (abs_sub_le p r q).trans (by
    rw [abs_sub_comm r q]
    linarith [hN a b m p r ha hb h₁, hN c b n q r hc hb h₂])

theorem growth_of_partition (Z : ℕ → ℝ) (hZ : ∀ n, 0 < Z n) (hcs : ∀ n, Z (n+1)^2 ≤ Z n * Z (n+2))
    (hj : ∃ K : ℝ, ∀ n, Z (2*n+1) ≤ Real.exp K * Z n^2) : Growth (fun n => Real.log (Z n)) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h := Real.log_le_log (pow_pos (hZ _) 2) (hcs n)
    rw [Real.log_pow, Real.log_mul (hZ n).ne' (hZ (n+2)).ne'] at h; norm_num at h; exact h
  · obtain ⟨K,hK⟩ := hj; refine ⟨K,fun n => ?_⟩
    have h := Real.log_le_log (hZ _) (hK n)
    rw [Real.log_mul (Real.exp_pos K).ne' (pow_pos (hZ n) 2).ne', Real.log_exp, Real.log_pow] at h
    norm_num at h; linarith

open MeasureTheory

/-- Polynomial growth suffices to select transverse radii with a thin shell.
For the normal sublattice the cardinality bound uses the ambient four-cube. -/
theorem small_shell (u : ℕ → ℝ) (h₁ : ∀ n, 1 ≤ u n)
    (hc : ∀ n, u n ≤ (2*(n:ℝ)+1)^4) (j : ℕ) {ρ : ℝ} (hρ : 1 < ρ) : ∃ N : ℕ, 2*j ≤ N ∧ u (N+j) ≤ ρ * u (N-j) := by
  by_contra! h; let v (n : ℕ) := j + 2*j*n
  have hp := zero_lt_one.trans hρ
  have hu (n : ℕ) : ρ^n ≤ u (v n) := by
    induction n with
    | zero => rw [pow_zero]; exact h₁ _
    | succ n ih =>
      have hi := h (v n + j) (by unfold v; omega)
      rw [Nat.add_sub_cancel, show v n + j + j = v (n+1) by unfold v; ring] at hi
      simpa only [pow_succ'] using! (mul_le_mul_of_nonneg_left ih hp.le).trans hi.le
  let C := 6*(j:ℝ) + 1
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 4 hρ).const_mul (C^4); rw [mul_zero] at hl
  obtain ⟨n,hn,hm⟩ := ((eventually_ge_atTop (1:ℕ)).and (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hp n), one_mul, ← mul_pow] at hm
  have hv : 2*(v n:ℝ)+1 ≤ C*n := by
    unfold v C; push_cast
    have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  exact (not_lt_of_ge ((hu n).trans ((hc _).trans (pow_le_pow_left₀ (by positivity) hv 4)))) hm


open Matrices.ComplexMatrix2 ReflectionPositivity.CrossingWeight
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def sqPair (θ : C(X,X)) (F : C(X,ℂ)) : C(X,ℂ) := F * star (F.comp θ)

def PositiveAt (θ : C(X,X)) (P : C(X,ℂ) → Prop) (L : C(X,ℂ) →L[ℂ] ℂ)
    (K : C(X,ℂ)) : Prop := ∀ F, P F → 0 ≤ L (K * sqPair θ F)

def W (θ : C(X,X)) (g : C(X,specialUnitary)) (b : ℝ) : C(X,ℂ) := pairedWeight g (g.comp θ) b

def feature (g : C(X,specialUnitary)) (w : EntryLabelSequence) : C(X,ℂ) :=
  ⟨fun x => wordMonomial w (g x), (continuous_wordMonomial w).comp g.continuous⟩

theorem expansion {b : ℝ} (hb : 0 ≤ b) (θ : C(X,X)) (g : C(X,specialUnitary)) :
    HasSum (fun w => (wordCoeff b w : ℂ) • sqPair θ (feature g w)) (W θ g b) := by
  refine hasSum_pairedWeight hb g (g.comp θ) fun w x => ?_
  exact (mul_assoc (wordCoeff b w : ℂ) (wordMonomial w (g x)) (conj (wordMonomial w (g (θ x))))).symm

/-- A single crossing plaquette can be absorbed without building an expansion
indexed by tuples of words or integrating the whole crossing kernel first. -/
theorem PositiveAt.insert {θ : C(X,X)} {P : C(X,ℂ) → Prop} {L : C(X,ℂ) →L[ℂ] ℂ}
    {K : C(X,ℂ)} {g : C(X,specialUnitary)} {b : ℝ} (h : PositiveAt θ P L K) (hb : 0 ≤ b)
    (hp : ∀ F, P F → ∀ w, P (F * feature g w)) : PositiveAt θ P L (K * W θ g b) := fun F hF => by
  have hs := L.hasSum (((expansion hb θ g).mul_left K).mul_right (sqPair θ F))
  refine ge_of_tendsto' hs (fun s => Finset.sum_nonneg (fun w _ => ?_))
  have he : K * ((wordCoeff b w : ℂ) • sqPair θ (feature g w)) * sqPair θ F =
      (wordCoeff b w : ℂ) • (K * sqPair θ (F * feature g w)) := by
    ext x; simp [sqPair,mul_assoc,mul_comm,mul_left_comm]
  rw [he,map_smul,smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr (wordCoeff_nonneg hb w)) (h _ (hp F hF w))

theorem PositiveAt.faces {θ : C(X,X)} {P : C(X,ℂ) → Prop} {L : C(X,ℂ) →L[ℂ] ℂ} {K : C(X,ℂ)}
    {b : ℝ} {ι : Type} (g : ι → C(X,specialUnitary)) (h : PositiveAt θ P L K) (hb : 0 ≤ b) (s : Finset ι)
    (hp : ∀ i ∈ s, ∀ F, P F → ∀ w, P (F * feature (g i) w)) : PositiveAt θ P L (K * ∏ i ∈ s, W θ (g i) b) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm (W _ _ _), ← mul_assoc]
    exact (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))).insert hb (hp i (Finset.mem_insert_self _ _))

variable {θ : C(X,X)} {P : C(X,ℂ) → Prop} {L : C(X,ℂ) →L[ℂ] ℂ}

omit [CompactSpace X] in
/-- Pair the two side fields over one common wall. The measure on the wall may
already include a density from the faces wholly contained in the wall. -/
theorem product_positive {Y R : Type} [MeasurableSpace Y] [MeasurableSpace R]
    (μ : Measure Y) (ν : Measure R) (join : R → Y → Y → X)
    (integrate : ∀ H, L H = ∫ z, ∫ x, ∫ y, H (join z x y) ∂μ ∂μ ∂ν)
    (reads : ∀ F, P F → ∃ f : R → Y → ℂ, ∀ z x y, F (join z x y) = f z x ∧ F (θ (join z x y)) = f z y) :
    PositiveAt θ P L 1 := fun F hF => by
  obtain ⟨f,hf⟩ := reads F hF
  have eq (z : R) : (∫ x, ∫ y, sqPair θ F (join z x y) ∂μ ∂μ) = ((‖∫ x, f z x ∂μ‖ ^ 2 : ℝ) : ℂ) := by
    have turn (x y : Y) : sqPair θ F (join z x y) = f z x * conj (f z y) := by
      change F (join z x y) * conj (F (θ (join z x y))) = _; rw [(hf z x y).1,(hf z x y).2]
    simp_rw [turn,integral_const_mul,integral_conj,integral_mul_const]; rw [mul_comm,Complex.conj_mul']
    push_cast; rfl
  rw [one_mul,integrate]; simp_rw [eq]; rw [integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun z => sq_nonneg _)

end YangMills.Construction.NormalFamilies.OpenCylinder
end
