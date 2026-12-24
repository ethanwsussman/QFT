import YangMills.Foundations.TorusMetric
import YangMills.Foundations.LinearAlgebra.SemidefiniteFormHilbertSpace
open scoped InnerProductSpace Classical ComplexOrder

/-! ## Finite-difference estimates for lattice clustering

For an axial transfer operator S, the five-point inequality is
S (2 − U − U*) ≤ (1 − S)² with U a transverse shift of the same length.
This gives both a first-difference estimate along a transverse coordinate
and a summable fourth-order estimate for the symmetric filter below. -/

open Filter Topology
noncomputable section
namespace YangMills.Construction.LatticeDecay

lemma decrease_scalar {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : x^n * (1 - x) ≤ 1 / ((n : ℝ) + 1) := by
  have h := Finset.sum_le_sum (s := Finset.range (n+1)) (f := fun _ => x^n) (g := fun i => x^i)
    (fun i hi => pow_le_pow_of_le_one hx h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have ht := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1); rw [geom_sum_mul_neg] at ht
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr; linarith [pow_nonneg hx (n+1)]

section Operators
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {S W : A}

lemma decrease_norm (h0 : 0 ≤ S) (h1 : S ≤ 1) (n : ℕ) : ‖S^n * (1 - S)‖ ≤ 1 / ((n : ℝ) + 1) := by
  have h : ‖cfc (fun x : ℝ => id x ^ n * (1 - id x)) S‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine norm_cfc_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h0 hx
    have hx1 := (CFC.le_one_iff (R := ℝ) S).mp h1 x hx
    rw [id, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (sub_nonneg.mpr hx1))]
    exact decrease_scalar hx0 hx1 n
  rwa [cfc_mul (fun x : ℝ => id x ^ n) (fun x : ℝ => 1 - id x), cfc_pow id n S, cfc_sub (fun _ : ℝ => 1) id,
    cfc_id ℝ S, cfc_const (1:ℝ) S, map_one] at h

variable (h0 : 0 ≤ S) (h1 : S ≤ 1) (hw : 0 ≤ W) (hc : Commute S W) (hcone : S * W ≤ (1-S)^2) (n : ℕ)
include h0 h1 hw hc hcone
lemma cone_decrease : ‖S^(2*n+1) * W‖ ≤ (1 / ((n : ℝ) + 1))^2 := by
  have hs := (IsSelfAdjoint.of_nonneg h0).pow n; have hn := hs.conjugate_nonneg (hc.mul_nonneg h0 hw)
  have hr := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hs.conjugate_le_conjugate hcone) hn
  have eq : S^n * (S * W) * S^n = S^(2*n+1) * W := by
    rw [mul_assoc, mul_assoc S W, (hc.symm.pow_right n).eq, ← mul_assoc, ← mul_assoc,
      ← pow_succ, ← pow_add, show n + 1 + n = 2*n + 1 by omega]
  have he : S^n * (1-S)^2 * S^n = (S^n * (1-S))^2 := by
    have h := ((Commute.one_left S).sub_left (Commute.refl S)).pow_right n
    rw [h.symm.mul_pow, mul_assoc, (h.pow_left 2).eq, ← mul_assoc, ← sq]
  rw [eq, he] at hr
  exact hr.trans ((norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) (decrease_norm h0 h1 n) _))

lemma cone_decrease_square : ‖S^(4*n+2) * W^2‖ ≤ (1 / ((n : ℝ) + 1))^4 := by
  rw [show 4*n+2 = (2*n+1)*2 by omega, pow_mul, ← (hc.pow_left _).mul_pow]
  have h := (norm_pow_le' (S^(2*n+1)*W) (by decide : 0 < 2)).trans <|
    pow_le_pow_left₀ (norm_nonneg _) (cone_decrease h0 h1 hw hc hcone n) 2
  rwa [← pow_mul] at h

end Operators

lemma cubic_decay (D : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hD : ∀ n, D n ≤ B)
    (hmono : Antitone D) (hrec : ∀ m : ℕ, 0 < m → D (128*m) ≤ B / (m:ℝ)^3 + D (64*m) / 128) :
    ∀ n : ℕ, D n ≤ (2 * 256^3 * B) / ((n:ℝ)+1)^3 := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 128
    · refine (hD n).trans ((le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^3)).mpr ?_)
      have h' : (n:ℝ)+1 ≤ 256 := by exact_mod_cast (by omega : n+1 ≤ 256)
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 3) hB; linarith
    · let m := n/128
      have hm : 0 < m := by unfold m; omega
      have hn₁ : 128*m ≤ n := by unfold m; omega
      have hn₂ : (n:ℝ)+1 ≤ 256*(m:ℝ) := by exact_mod_cast (by omega : n+1 ≤ 256*m)
      have hi := ih (64*m) (by omega); push_cast at hi
      have hj : D (64*m) ≤ 2*256^3*B/(64*(m:ℝ))^3 :=
        hi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 3))
      calc
        _ ≤ B / (m:ℝ)^3 + D (64*m) / 128 := (hmono hn₁).trans (hrec m hm)
        _ ≤ B / (m:ℝ)^3 + (2*256^3*B/(64*(m:ℝ))^3) / 128 := by gcongr
        _ = 2*256^3*B / (256*(m:ℝ))^3 := by field_simp; ring
        _ ≤ _ := by gcongr

lemma telescope_square (C : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hC : Tendsto C atTop (𝓝 0))
    (hdiff : ∀ n : ℕ, C n - C (n+1) ≤ B / ((n:ℝ)+1)^3) (n : ℕ) : C n ≤ 2*B / ((n:ℝ)+1)^2 := by
  apply sub_nonpos.mp; apply ge_of_tendsto hC
  filter_upwards [eventually_ge_atTop n] with k hk
  suffices h : C n - 2*B / ((n:ℝ)+1)^2 ≤ C k - 2*B / ((k:ℝ)+1)^2 from
    h.trans (sub_le_self _ (by positivity))
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have he (x : ℝ) (hx : 1 ≤ x) : B / x^3 ≤ 2*B / x^2 - 2*B / (x+1)^2 := by
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      field_simp; nlinarith [mul_nonneg hB (show 0 ≤ 3*x^2-1 by nlinarith)]
    push_cast; linarith [hdiff k, he ((k:ℝ)+1) (by simp)]

lemma pack_one {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : Finset ι) (x : E) (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 1) (v : ι → E) (d : ℝ) (h : ∀ z ∈ I, ‖x - P (v z)‖ ≤ d/16) :
    ((I.card : ℝ) * ‖x‖)^2 ≤ 2 * ‖∑ z ∈ I, v z‖^2 + 2 * ((I.card : ℝ) * (d/16))^2 := by
  have he := (norm_sum_le I (fun z => x - P (v z))).trans (Finset.sum_le_sum h)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, ← map_sum, nsmul_eq_mul] at he
  have hp := (P.le_opNorm (∑ z ∈ I, v z)).trans <|
    mul_le_of_le_one_left (norm_nonneg _) hP
  have hl := (norm_le_norm_sub_add (I.card • x) (P (∑ z ∈ I, v z))).trans (add_le_add he hp)
  rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul] at hl
  refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
  nlinarith [sq_nonneg ((I.card:ℝ) * (d/16) - ‖∑ z ∈ I, v z‖)]

lemma filter_identity {A : Type} [Ring A] {U V : A} (hUV : U*V=1) (hVU : V*U=1) :
    5*(U+V)-8*(U^2+V^2)+3*(U^3+V^3) = (2-(U+V))^2 * (4+3*(U+V)) := by
  have h2 : (U+V)^2 = U^2+V^2+2 := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add, hUV, hVU, ← one_add_one_eq_two]; abel
  have h3 : (U+V)^3 = U^3+V^3+3*(U+V) := by
    rw [pow_succ, h2, add_mul, add_mul, mul_add, mul_add (V^2), sq U, sq V,
      mul_assoc U U V, mul_assoc V V U, hUV, hVU, ← one_add_one_eq_two]; noncomm_ring
  suffices h : ∀ w : A, (2-w)^2*(4+3*w) = 5*w-8*(w^2-2)+3*(w^3-3*w) by
    rw [h, h2, h3, add_sub_cancel_right, add_sub_cancel_right]
  intro w; rw [← one_add_one_eq_two]
  noncomm_ring

section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {S U : A}

lemma cone_prep (h0 : 0 ≤ S) (hu : U ∈ unitary A) (hc : Commute S U) : star (1-U) * (1-U) = 2-(U+star U) ∧
      0 ≤ 2-(U+star U) ∧ Commute S (2-(U+star U)) := by
  have hw : star (1-U) * (1-U) = 2-(U+star U) := by
    rw [star_sub, star_one, sub_mul, mul_sub (star U), (Unitary.mem_iff.mp hu).1, ← one_add_one_eq_two]
    noncomm_ring
  have hc' : Commute S (star U) := by
    simpa only [(IsSelfAdjoint.of_nonneg h0).star_eq] using (commute_star_star.mpr hc)
  exact ⟨hw, hw ▸ star_mul_self_nonneg (1-U), (Commute.ofNat_right S 2).sub_right (hc.add_right hc')⟩

lemma drift (h0 : 0 ≤ S) (h1 : S ≤ 1) (hu : U ∈ unitary A)
    (hc : Commute S U) (hcone : S * (2-(U+star U)) ≤ (1-S)^2) (n : ℕ) : ‖(1-U)*S^(n+1)‖ ≤ 1 / ((n:ℝ)+1) := by
  obtain ⟨hw,hn,hs⟩ := cone_prep h0 hu hc
  have he : star ((1-U)*S^(n+1)) * ((1-U)*S^(n+1)) = S^(2*n+2)*(2-(U+star U)) := by
    rw [star_mul, ((IsSelfAdjoint.of_nonneg h0).pow _).star_eq, mul_assoc,
      ← mul_assoc (star (1-U)), hw, (hs.symm.pow_right _).eq, ← mul_assoc, ← pow_add,
      show n+1+(n+1)=2*n+2 by omega]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sq, ← CStarRing.norm_star_mul_self, he, show 2*n+2=1+(2*n+1) by omega, pow_add, pow_one, mul_assoc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((CStarAlgebra.norm_le_one_iff_of_nonneg S h0).mpr h1)).trans (cone_decrease h0 h1 hn hs hcone n))

lemma quartic (h0 : 0 ≤ S) (h1 : S ≤ 1) (hu : U ∈ unitary A) (hc : Commute S U) (hcone : S * (2-(U+star U)) ≤ (1-S)^2)
    (n : ℕ) : ‖S^(4*n+2) * (5*(U+star U)-8*(U^2+(star U)^2)+3*(U^3+(star U)^3))‖ ≤ (1 / ((n:ℝ)+1))^4 * 10 := by
  obtain ⟨_, hn, hs⟩ := cone_prep h0 hu hc
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp hu; rw [filter_identity hr hl, ← mul_assoc]
  refine (norm_mul_le _ _).trans <| mul_le_mul (cone_decrease_square h0 h1 hn hs hcone n)
    ?_ (norm_nonneg _) (by positivity)
  have hu' := CStarRing.norm_le_one_of_mem_unitary hu
  have hb : ‖U + star U‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_star]; linarith)
  have hnat (k : ℕ) : ‖(k : A)‖ ≤ k := (CStarAlgebra.norm_le_natCast_iff_of_nonneg _ _).mpr le_rfl
  refine (norm_add_le _ _).trans ((add_le_add (hnat 4) ((norm_mul_le _ _).trans
    (mul_le_mul (hnat 3) hb (norm_nonneg _) (by positivity)))).trans ?_)
  norm_num

open ContinuousLinearMap
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma cnorm (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma paired_gram (I : Finset ι) (v w : ι → E) (B : ℝ) (hsum : ∀ i ∈ I, ∑ j ∈ I, ‖⟪v i, v j⟫_ℂ + ⟪w i, w j⟫_ℂ‖ ≤ B) :
    ‖∑ i ∈ I, v i‖ ^2 + ‖∑ i ∈ I, w i‖ ^2 ≤ (I.card:ℝ) * B := by
  rw [← cnorm, ← cnorm, ← Complex.add_re, sum_inner, sum_inner, ← Finset.sum_add_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]; exact (norm_sum_le _ _).trans (hsum i hi)

variable [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
def filterOp (S : Op) : Op := (2:Op)*(1-S)+3*(1-S)^2

lemma q_nonneg {S : Op} (hS : S ≤ 1) : 0 ≤ filterOp S := by
  have h := sub_nonneg.mpr hS; have h2 := (IsSelfAdjoint.of_nonneg h).sq_nonneg
  unfold filterOp; rw [two_mul, show (3:Op) = 2+1 by norm_num, add_mul, two_mul, one_mul]
  exact add_nonneg (add_nonneg h h) (add_nonneg (add_nonneg h2 h2) h2)

lemma sqrt_comm {S U : Op} (hc : Commute S U) : Commute (CFC.sqrt (filterOp S)) U := by
  have h := (Commute.one_left U).sub_left hc; rw [CFC.sqrt_eq_cfc]
  exact (((Commute.ofNat_left 2 U).mul_left h).add_left ((Commute.ofNat_left 3 U).mul_left (h.pow_left 2))).cfc_nnreal _

lemma sqrt_inner {S : Op} (hS : S ≤ 1) (x y : E) :
    ⟪CFC.sqrt (filterOp S) x, CFC.sqrt (filterOp S) y⟫_ℂ = ⟪x, filterOp S y⟫_ℂ := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
    ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self _ (q_nonneg hS)]

lemma sqrt_drop {S : Op} (h0 : 0 ≤ S) (h1 : S ≤ 1) (x : E) : ‖x‖^2 - ‖S x‖^2 ≤ ‖CFC.sqrt (filterOp S) x‖^2 := by
  have h : 1 - star S * S ≤ filterOp S := by
    have he : filterOp S - (1 - star S * S) = ((1 - S) + (1 - S))^2 := by
      rw [(IsSelfAdjoint.of_nonneg h0).star_eq, filterOp]
      noncomm_ring
    rw [← sub_nonneg, he]; exact CStarAlgebra.pow_nonneg _ 2 (add_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1))
  have hp := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  change 0 ≤ (⟪x, (filterOp S - (1 - star S * S)) x⟫_ℂ).re at hp
  rw [← cnorm (CFC.sqrt (filterOp S) x), sqrt_inner h1]; apply sub_nonneg.mp
  simpa only [sub_apply, inner_sub_right, one_apply_eq_self, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right, Complex.sub_re, cnorm] using hp
end

/-! ## Summing over the three transverse coordinates

A shell of radius k in the transverse lattice contains O(k²) points.
The fourth-order estimate therefore bounds the Gram sum of any finite family
of translates by a constant times its cardinality. -/

section
open Finset

def orthLattice (μ : Fin 4) : AddSubgroup (Fin 4 → ℤ) := (Pi.evalAddMonoidHom (fun _ => ℤ) μ).ker
theorem mem_orthLattice {μ : Fin 4} {w : Fin 4 → ℤ} : w ∈ orthLattice μ ↔ w μ = 0 := Iff.rfl
variable {μ : Fin 4}
def supIdx (w : orthLattice μ) : ℕ := Finset.univ.sup fun l => (w.1 l).natAbs
lemma supIdx_le (w : orthLattice μ) {k : ℕ} : supIdx w ≤ k ↔ ∀ j, (w.1 j).natAbs ≤ k := by
  simp [supIdx, Finset.sup_le_iff]

def supBall (μ : Fin 4) (k : ℕ) : Finset (orthLattice μ) := by
  exact (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(k : ℤ)) k).subtype (· ∈ orthLattice μ)
theorem mem_supBall {k : ℕ} {w : orthLattice μ} : w ∈ supBall μ k ↔ supIdx w ≤ k := by
  rw [supBall, Finset.mem_subtype, Fintype.mem_piFinset, supIdx_le]
  simp only [Finset.mem_Icc]; exact forall_congr' fun i => by omega
theorem card_supBall (μ : Fin 4) (k : ℕ) : (supBall μ k).card = (2 * k + 1) ^ 3 := by
  have h : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) k := Finset.mem_Icc.mpr (by omega)
  have hc : (Finset.Icc (-(k : ℤ)) k).card = 2*k+1 := by rw [Int.card_Icc]; omega
  simpa only [supBall, Finset.card_subtype, mem_orthLattice, hc, Fintype.card_fin] using
    Fintype.card_filter_piFinset_const_eq_of_mem _ μ h
theorem supBall_subset_succ (μ : Fin 4) (k : ℕ) : supBall μ k ⊆ supBall μ (k + 1) :=
  fun _ hw => mem_supBall.mpr (Nat.le_succ_of_le (mem_supBall.mp hw))
theorem card_sdiff_supBall_le (μ : Fin 4) (k : ℕ) :
    (((supBall μ (k + 1) \ supBall μ k).card : ℕ) : ℝ) ≤ 26 * ((k : ℝ) + 1) ^ 2 := by
  have h := Finset.card_sdiff_add_card_eq_card (supBall_subset_succ μ k); rw [card_supBall, card_supBall] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h; push_cast at h'
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [sq_nonneg ((k : ℝ) + 1), mul_nonneg hk hk]

lemma sum_quartic (M : ℝ) (hM : 0 ≤ M) (N : ℕ) :
    ∑ w ∈ supBall μ N, M / ((supIdx w : ℝ) + 1)^4 ≤ 27*M - 26*M / ((N:ℝ)+1) := by
  induction N with
  | zero =>
    have h := Finset.sum_le_card_nsmul (supBall μ 0)
      (fun w => M / ((supIdx w : ℝ) + 1)^4) M (fun w hw => by
        simp [Nat.eq_zero_of_le_zero (mem_supBall.mp hw)])
    simpa [card_supBall, show 27*M-26*M = M by ring] using h
  | succ n ih =>
    have h := Finset.sum_le_card_nsmul (supBall μ (n+1) \ supBall μ n)
      (fun w => M / ((supIdx w : ℝ) + 1)^4) (M / ((n:ℝ)+1+1)^4) (fun w hw => by
        simp only [Finset.mem_sdiff, mem_supBall] at hw
        rw [show supIdx w = n+1 by omega, Nat.cast_add, Nat.cast_one])
    rw [nsmul_eq_mul] at h
    have ht := h.trans (mul_le_mul_of_nonneg_right (card_sdiff_supBall_le μ n) (by positivity))
    have he : 26*((n:ℝ)+1)^2 * (M / ((n:ℝ)+1+1)^4) ≤ 26*M / ((n:ℝ)+1) - 26*M / ((n:ℝ)+1+1) := by
      field_simp
      nlinarith [mul_nonneg hM (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
        (show (n:ℝ)+1 ≤ (n:ℝ)+1+1 by linarith) 3))]
    rw [Nat.cast_succ, ← sum_sdiff (supBall_subset_succ μ n)]; linarith [ht.trans he]

lemma sum_diff_quartic (I : Finset (orthLattice μ)) (z : orthLattice μ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ w ∈ I, M / ((supIdx (w-z) : ℝ) + 1)^4 ≤ 27*M := by
  let J := I.image fun w => w-z
  let N := J.sup supIdx
  have hJ : J ⊆ supBall μ N := fun w hw => mem_supBall.mpr (le_sup hw)
  have he : ∑ w ∈ J, M / ((supIdx w : ℝ) + 1)^4 = ∑ w ∈ I, M / ((supIdx (w-z) : ℝ) + 1)^4 :=
    Finset.sum_image (f := fun w => M / ((supIdx w : ℝ) + 1)^4) (fun x _ y _ hxy => sub_left_inj.mp hxy)
  rw [← he]
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans
    ((sum_quartic M hM N).trans (sub_le_self _ (by positivity)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma pack_step {P : E →L[ℂ] E} (hP : ‖P‖ ≤ 1) (v w : orthLattice μ → E) (M d e : ℝ) (hM : 0 ≤ M)
    (hs : ∀ z y, ‖⟪v z, v y⟫_ℂ + ⟪w z, w y⟫_ℂ‖ ≤ M / ((supIdx (y-z) : ℝ)+1)^4) {m : ℕ} (hm : 0 < m)
    (hv : ∀ z, supIdx z ≤ m → ‖P (v 0) - P (v z)‖ ≤ d/16) (hw : ∀ z, supIdx z ≤ m → ‖P (w 0) - P (w z)‖ ≤ e/16) :
    ‖P (v 0)‖^2+‖P (w 0)‖^2 ≤ 54*M / (m:ℝ)^3 + (d^2+e^2)/128 := by
  obtain ⟨I,hI,hcard⟩ := Finset.exists_subset_card_eq
    (show m^3 ≤ (supBall μ m).card by rw [card_supBall]; gcongr; omega)
  have hp := pack_one I (P (v 0)) P hP v d fun z hz => hv z (mem_supBall.mp (hI hz))
  have hq := pack_one I (P (w 0)) P hP w e fun z hz => hw z (mem_supBall.mp (hI hz))
  have hg := paired_gram I v w (27*M) fun z _ => (Finset.sum_le_sum fun y _ => hs z y).trans (sum_diff_quartic I z M hM)
  rw [hcard, Nat.cast_pow] at hp hq hg
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^6 by positivity)
  rw [mul_add ((m:ℝ)^6) (54*M / (m:ℝ)^3), show (m:ℝ)^6 * (54*M / (m:ℝ)^3) = (m:ℝ)^3 * (54*M) by field_simp]
  linarith only [hp, hq, hg]
end

/-! ## Transverse translates at a coordinate mirror

The orbit is indexed by transverse lattice points. Only the action of a
single transverse shift at a time is needed. Its drift goes to zero after
many transfer steps, uniformly for shifts in a suitably smaller cube. -/


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
variable {μ : Fin 4}

structure Axis (μ : Fin 4) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  T : E →L[ℂ] E
  h0 : 0 ≤ T
  h1 : T ≤ 1
  U : ∀ j : Fin 4, j ≠ μ → ℕ → E →L[ℂ] E
  hu : ∀ j hj n, U j hj n ∈ unitary (E →L[ℂ] E)
  hc : ∀ j hj n, Commute T (U j hj n)
  cone : ∀ j hj n, 0 < n → T^n * (2 - (U j hj n + star (U j hj n))) ≤ (1-T^n)^2

namespace Axis
variable (a : Axis μ E)
lemma norm_T : ‖a.T‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ a.h0).mpr a.h1
lemma Tn (n : ℕ) : ‖a.T^n‖ ≤ 1 := by
  cases n with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n => exact (norm_pow_le' _ n.succ_pos).trans (pow_le_one₀ (norm_nonneg _) a.norm_T)
lemma Tn_nonneg (n : ℕ) : 0 ≤ a.T^n := CStarAlgebra.pow_nonneg a.T n a.h0
lemma Tn_le_one (n : ℕ) : a.T^n ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (a.Tn_nonneg n)).mp (a.Tn n)
lemma norm_antitone (x : E) : Antitone fun n : ℕ => ‖(a.T^n) x‖ := antitone_nat_of_succ_le fun n => by
  rw [pow_succ', mul_apply_eq_comp]
  exact (a.T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) a.norm_T)

def Orbit (v : orthLattice μ → E) : Prop := ∀ (y z : orthLattice μ) (j : Fin 4) (hj : j ≠ μ) (n : ℕ), 0 < n →
    (∀ k, z.1 k = y.1 k + if k=j then (n:ℤ) else 0) → v z = a.U j hj n (v y)
variable {a} {u v : orthLattice μ → E}
lemma Orbit.map (hv : a.Orbit v) {P : Op} (hc : ∀ j hj n, Commute P (a.U j hj n)) : a.Orbit (fun z => P (v z)) := by
  intro y z j hj n hn he
  dsimp only; rw [hv y z j hj n hn he, ← mul_apply_eq_comp, (hc j hj n).eq, mul_apply_eq_comp]

lemma Orbit.drift_pos (hv : a.Orbit v) (y z : orthLattice μ) (j : Fin 4) (hj : j ≠ μ)
    (n : ℕ) (hn : 0 < n) (he : ∀ k, z.1 k = y.1 k + if k=j then (n:ℤ) else 0) (N t : ℕ) (ht : n * (N+1) ≤ t) :
    ‖v z‖ = ‖v y‖ ∧ ‖(a.T^t) (v z - v y)‖ ≤ ‖v y‖ / ((N:ℝ)+1) := by
  rw [hv y z j hj n hn he]
  refine ⟨ContinuousLinearMap.norm_map_of_mem_unitary (a.hu j hj n) _, (a.norm_antitone _ ht).trans ?_⟩
  have hd := drift (a.Tn_nonneg n) (a.Tn_le_one n) (a.hu j hj n) ((a.hc j hj n).pow_left n) (a.cone j hj n hn) N
  have hc := ((Commute.one_left a.T).sub_left (a.hc j hj n).symm).pow_right (n*(N+1))
  rw [← pow_mul, hc.eq] at hd
  dsimp only
  rw [map_sub, norm_sub_rev, ← map_sub, show v y - (a.U j hj n) (v y) = (1 - a.U j hj n) (v y) by simp,
    ← mul_apply_eq_comp]
  exact ((a.T^(n*(N+1)) * (1 - a.U j hj n)).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans (by rw [one_div, div_eq_mul_inv, mul_comm])

lemma Orbit.drift_many (hv : a.Orbit v) (z : orthLattice μ) (N t : ℕ) (ht : supIdx z * (N+1) ≤ t) :
    ‖v z‖ = ‖v 0‖ ∧ ‖(a.T^t) (v z - v 0)‖ ≤ 4 * (‖v 0‖ / ((N:ℝ)+1)) := by
  suffices ∀ (s : Finset (Fin 4)) (w : orthLattice μ), (∀ j, w.1 j = if j ∈ s then z.1 j else 0) →
      ‖v w‖ = ‖v 0‖ ∧ ‖(a.T^t) (v w - v 0)‖ ≤ (s.card:ℝ) * (‖v 0‖ / ((N:ℝ)+1)) by
    simpa using this Finset.univ z (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    have he : w = 0 := Subtype.ext (funext fun j => by simpa using hw j); simp [he]
  | @insert j s hj ih =>
    intro w hw
    let u : orthLattice μ := ⟨fun k => if k ∈ s then z.1 k else 0,
      by simp [mem_orthLattice, (show z.1 μ = 0 from z.2)]⟩
    obtain ⟨hu,hi⟩ := ih u (fun _ => rfl)
    have hstep : ‖v w‖ = ‖v u‖ ∧ ‖(a.T^t) (v w - v u)‖ ≤ ‖v u‖ / ((N:ℝ)+1) := by
      have step (k : Fin 4) : w.1 k = u.1 k + if k = j then z.1 j else 0 := by
        by_cases hk : k = j <;> simp [hw, hk, u, hj]
      by_cases h : z.1 j = 0
      · have he : w = u := Subtype.ext <| funext fun k => by simpa [h] using step k
        simp [he]; positivity
      have hjμ : j ≠ μ := by rintro rfl; exact h z.2
      have hm := ht.trans' (Nat.mul_le_mul_right (N+1) ((supIdx_le z).mp le_rfl j))
      have hp : 0 < (z.1 j).natAbs := by omega
      rcases lt_or_gt_of_ne h with hneg | hpos
      · have hs := hv.drift_pos w u j hjμ _ hp (fun k => by rw [step]; split <;> omega) N t hm
        rw [hs.1, map_sub, norm_sub_rev]; exact ⟨rfl, by simpa only [map_sub] using hs.2⟩
      · exact hv.drift_pos u w j hjμ _ hp (fun k => by rw [step]; split <;> omega) N t hm
    refine ⟨hstep.1.trans hu, ?_⟩
    rw [← sub_add_sub_cancel (v w) (v u) (v 0), map_add, Finset.card_insert_of_notMem hj, Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add hstep.2 hi).trans (by rw [hu, add_mul, one_mul, add_comm]))

lemma Orbit.vanish (hv : a.Orbit v) (z : orthLattice μ) : Tendsto (fun n : ℕ => (a.T^n) (v z - v 0)) atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => 4*(‖v 0‖ / ((N:ℝ)+1))) atTop (𝓝 0) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    simpa using ((tendsto_atTop_add_const_right _ 1 h).const_div_atTop ‖v 0‖).const_mul 4
  rw [Metric.tendsto_nhds]
  intro ε hε; obtain ⟨N,hN⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (supIdx z * (N+1))] with t ht
  simpa only [dist_zero_right] using! lt_of_le_of_lt (hv.drift_many z N t ht).2 hN


/-! ## Decay of the filtered site class

Use Q(S) = 5 − 8S + 3S² = 2(1 − S) + 3(1 − S)². The filtered vector
is √Q(S) applied to the site class. Its squared norm bounds the decrease
of the squared norm after one transfer step. Packing m³ translates gives
D(128m) ≤ 54M/m³ + D(64m)/128 for the sum of the two filtered energies.
Induction and telescoping yield inverse-square decay for the site class. -/


lemma Orbit.exists_limit (hu : a.Orbit u) :
    ∃ l : ℂ, ∀ z, Tendsto (fun n : ℕ => ⟪u 0, (a.T^n) (u z)⟫_ℂ) atTop (𝓝 l) := by
  let C (n : ℕ) := ⟪u 0, (a.T^n) (u 0)⟫_ℂ
  obtain ⟨hn, hmono⟩ := HilbertSpaceBasics.inner_pow_nonneg_antitone a.h0 a.h1 (u 0)
  have hm : Antitone fun n => (C n).re := fun _ _ h => (Complex.le_def.mp (hmono h)).1
  let l := ⨅ n, (C n).re
  have hl : Tendsto (fun n => (C n).re) atTop (𝓝 l) := tendsto_atTop_ciInf hm
    ⟨0, Set.forall_mem_range.mpr fun n => (Complex.le_def.mp (hn n)).1⟩
  have hc : Tendsto C atTop (𝓝 (l:ℂ)) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).congr' (Eventually.of_forall fun n => ?_)
    exact Complex.ext rfl (Complex.le_def.mp (hn n)).2
  refine ⟨l, fun z => ?_⟩
  have hx : Tendsto (fun n : ℕ => ⟪u 0, (a.T^n) (u z - u 0)⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := u 0)).inner (𝕜 := ℂ) (hu.vanish z)
  simpa only [C, Function.comp_apply, map_sub, inner_sub_right, sub_add_cancel, zero_add] using hx.add hc

variable (a)
def filtered (b : ℕ) (u : orthLattice μ → E) (z : orthLattice μ) : E := CFC.sqrt (filterOp (a.T^b)) (u z)
lemma F_inner (b : ℕ) (u : orthLattice μ → E) (z w : orthLattice μ) : ⟪a.filtered b u z, a.filtered b u w⟫_ℂ =
    5 * ⟪u z, u w⟫_ℂ - 8 * ⟪u z, (a.T^b) (u w)⟫_ℂ + 3 * ⟪u z, (a.T^(2*b)) (u w)⟫_ℂ := by
  rw [filtered, filtered, sqrt_inner (a.Tn_le_one b), filterOp, two_mul, show (3:Op) = 2+1 by norm_num,
    add_mul (2:Op), two_mul, one_mul, sq, sub_mul, one_mul, mul_sub, mul_one, two_mul b, pow_add]
  simp only [add_apply, sub_apply, one_apply_eq_self, inner_add_right, inner_sub_right]; ring

def energy (b : ℕ) (u v : orthLattice μ → E) (n : ℕ) : ℝ :=
  ‖(a.T^(b*n)) (a.filtered b u 0)‖^2 + ‖(a.T^(b*n)) (a.filtered b v 0)‖^2
lemma D_anti (b : ℕ) (u v : orthLattice μ → E) : Antitone (a.energy b u v) := by
  exact @fun m n hmn => add_le_add (pow_le_pow_left₀ (norm_nonneg _) (a.norm_antitone _ (Nat.mul_le_mul_left b hmn)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (a.norm_antitone _ (Nat.mul_le_mul_left b hmn)) 2)

variable {a}
lemma Orbit.F_drift (hu : a.Orbit u) (b m : ℕ) (z : orthLattice μ) (hz : supIdx z ≤ m) :
    ‖(a.T^(b*(128*m))) (a.filtered b u 0) - (a.T^(b*(128*m))) (a.filtered b u (b • z))‖ ≤
      ‖(a.T^(b*(64*m))) (a.filtered b u 0)‖ / 16 := by
  have hv : a.Orbit (a.filtered b u) := hu.map fun j hj n => sqrt_comm ((a.hc j hj n).pow_left b)
  have hw := hv.map (P := a.T^(b*(64*m))) fun j hj n => (a.hc j hj n).pow_left _
  have hz' : supIdx (b • z) ≤ b*m := (supIdx_le _).mpr fun j => by
    change (b • z.1 j).natAbs ≤ _
    rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ ((supIdx_le z).mp hz j)
  have ht : supIdx (b • z)*(63+1) ≤ b*(64*m) := (Nat.mul_le_mul_right _ hz').trans (by apply le_of_eq; ring)
  have h := (hw.drift_many _ 63 _ ht).2
  simp only [map_sub, ← mul_apply_eq_comp, ← pow_add,
    show b*(64*m)+b*(64*m)=b*(128*m) by ring] at h
  rw [norm_sub_rev]; exact h.trans (by norm_num; linarith)

lemma Orbit.paired_decay (hu : a.Orbit u) (hv : a.Orbit v) {b : ℕ} (hb : 0 < b) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ z y : orthLattice μ, ‖⟪a.filtered b u (b • z), a.filtered b u (b • y)⟫_ℂ +
    ⟪a.filtered b v (b • z), a.filtered b v (b • y)⟫_ℂ‖ ≤ M / ((supIdx (y-z) : ℝ)+1)^4)
    (hl : Tendsto (fun n : ℕ => ⟪u 0, (a.T^n) (u 0)⟫_ℂ) atTop (𝓝 0)) (n : ℕ) :
    ‖(a.T^(b*n)) (u 0)‖^2 ≤ 2*(2*256^3*(54*M)) / ((n:ℝ)+1)^2 := by
  have hD (k : ℕ) : a.energy b u v k ≤ 54*M := by
    refine (a.D_anti b u v (Nat.zero_le k)).trans ?_; have h := hs 0 0
    have hz : supIdx (0:orthLattice μ) = 0 := Nat.eq_zero_of_le_zero ((supIdx_le _).mpr (by simp))
    simp only [smul_zero, sub_zero, hz, Nat.cast_zero, zero_add, one_pow, div_one] at h
    have hp := (Complex.re_le_norm _).trans h; rw [Complex.add_re, cnorm, cnorm] at hp
    simp only [energy, mul_zero, pow_zero, one_apply_eq_self]; linarith
  have hrec (m : ℕ) (hm : 0 < m) : a.energy b u v (128*m) ≤ 54*M/(m:ℝ)^3 + a.energy b u v (64*m)/128 := by
    have hp := pack_step (a.Tn (b*(128*m))) (fun z => a.filtered b u (b • z)) (fun z => a.filtered b v (b • z))
      M _ _ hM hs hm (by simpa only [smul_zero] using hu.F_drift b m)
      (by simpa only [smul_zero] using hv.F_drift b m)
    simpa only [energy, smul_zero] using hp
  have hdec := cubic_decay _ _ (by positivity : 0 ≤ 54*M) hD (a.D_anti b u v) hrec
  have hc : Tendsto (fun n : ℕ => ‖(a.T^(b*n)) (u 0)‖^2) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => b*n+b*n) atTop atTop :=
      tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hb).trans (Nat.le_add_right _ _)) tendsto_id
    refine (Complex.continuous_re.continuousAt.tendsto.comp (hl.comp hg)).congr' (Eventually.of_forall fun k => ?_)
    dsimp; rw [pow_add, mul_apply_eq_comp]
    have ht := ((IsSelfAdjoint.of_nonneg a.h0).pow (b*k)).star_eq
    rw [← cnorm, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ht]
  refine telescope_square _ _ (by positivity) hc ?_ n; refine fun k => le_trans ?_ (hdec k)
  have h := sqrt_drop (a.Tn_nonneg b) (a.Tn_le_one b) ((a.T^(b*k)) (u 0))
  have hcomm := sqrt_comm ((Commute.refl a.T).pow_pow b (b*k))
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm.eq, ← pow_add, mul_apply_eq_comp,
    show b+b*k=b*(k+1) by ring] at h
  exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

end Axis

/-! ## The transverse fourth-order estimate

The reflection pair produces the sum of the three positive and three
negative shifts. The multiplier factors as (2 − U − U*)² (4 + 3(U + U*)),
which lets the cone inequality give fourth-order decay. -/

noncomputable def finiteDifference (f : ℕ → ℂ) : ℂ := 5 * f 1 - 8 * f 2 + 3 * f 3
lemma tri_add (f g : ℕ → ℂ) : finiteDifference f + finiteDifference g = finiteDifference (fun n => f n + g n) := by unfold finiteDifference; ring

lemma tri_small {f : ℕ → ℂ} {R : ℝ} {k : ℕ} (hk : k ≤ 2) (hR : 0 ≤ R)
    (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 2 * R) : ‖finiteDifference f‖ ≤ 50000*R / ((k:ℝ)+1)^4 := by
  have h (c : ℂ) (n : ℕ) (hn : 1 ≤ n) : ‖c * f n‖ ≤ ‖c‖ * (2*R) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hf n hn) (norm_nonneg _))
  unfold finiteDifference
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h 5 1 (by decide)) (h 8 2 (by decide)))) (h 3 3 (by decide))).trans ?_)
  have he : (k:ℝ)+1 ≤ 3 := by exact_mod_cast (show k+1 ≤ 3 by omega)
  norm_num
  refine le_trans ?_ (div_le_div_of_nonneg_left (show 0 ≤ 50000*R by positivity)
    (show 0 < ((k:ℝ)+1)^4 by positivity) (pow_le_pow_left₀ (by positivity) he 4))
  linarith

variable (a : Axis μ E)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma pair_le {x y : E} {R : ℝ} (hx : ‖x‖^2 ≤ R) (hy : ‖y‖^2 ≤ R) :
    ‖x‖ * ‖y‖ ≤ R := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma inner_op_le (x y : E) (P : Op) {R : ℝ} (hx : ‖x‖^2 ≤ R) (hy : ‖y‖^2 ≤ R) : ‖⟪x, P y⟫_ℂ‖ ≤ ‖P‖ * R := by
  calc
    _ ≤ ‖x‖ * (‖P‖ * ‖y‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))
    _ = ‖P‖ * (‖x‖ * ‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_le hx hy) (norm_nonneg _)

lemma tri_inner (x y : E) (P U : Op) : finiteDifference (fun n => ⟪x, P ((U^n) y)⟫_ℂ + ⟪x, P ((star U^n) y)⟫_ℂ) =
      ⟪x, (P * (5*(U+star U)-8*(U^2+(star U)^2)+3*(U^3+(star U)^3)) : Op) y⟫_ℂ := by
  have h5 : (5:Op) = 1+1+1+1+1 := by norm_num
  have h8 : (8:Op) = 1+1+1+1+1+1+1+1 := by norm_num
  have h3 : (3:Op) = 1+1+1 := by norm_num
  simp only [finiteDifference, h5, h8, h3, add_mul, one_mul, pow_one, mul_apply_eq_comp, add_apply, sub_apply,
    map_sub, map_add, inner_sub_right, inner_add_right]
  ring

lemma Axis.tri_large (i : Fin 4) (hi : i ≠ μ) {b k : ℕ} (hb : 0 < b) (hk : 3 ≤ k) {x y : E} {R : ℝ} (hx : ‖x‖^2 ≤ R)
    (hy : ‖y‖^2 ≤ R) {f : ℕ → ℂ} (hf : ∀ n, 1 ≤ n → f n = ⟪x, (a.T^(b*(k-1))) ((a.U i hi b ^ n) y)⟫_ℂ +
    ⟪x, (a.T^(b*(k-1))) ((star (a.U i hi b) ^ n) y)⟫_ℂ) : ‖finiteDifference f‖ ≤ 50000 * R / ((k:ℝ)+1)^4 := by
  have hR := (sq_nonneg _).trans hx
  let n := (k-3)/4
  have hn : 4*n+2 ≤ k-1 := by unfold n; omega
  have hkn : (k:ℝ) + 1 ≤ 7*((n:ℝ)+1) := by exact_mod_cast (show k+1 ≤ 7*(n+1) by unfold n; omega)
  let U := a.U i hi b
  let Q := 5*(U+star U)-8*(U^2+(star U)^2)+3*(U^3+(star U)^3)
  have hq : ‖(a.T^b)^(4*n+2)*Q‖ ≤ (1/((n:ℝ)+1))^4 * 10 :=
    quartic (a.Tn_nonneg b) (a.Tn_le_one b) (a.hu i hi b) ((a.hc i hi b).pow_left b) (a.cone i hi b hb) n
  have hp : ‖a.T^(b*(k-1))*Q‖ ≤ (1/((n:ℝ)+1))^4 * 10 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, add_comm _ d, Nat.mul_add, pow_add, mul_assoc, pow_mul _ b (4*n+2)]
    exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) (a.Tn _)).trans hq
  have he : finiteDifference f = ⟪x, (a.T^(b*(k-1))*Q) y⟫_ℂ := by
    unfold Q; rw [← tri_inner x y (a.T^(b*(k-1))) U]
    unfold finiteDifference; rw [hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]
  rw [he]
  refine (inner_op_le x y _ hx hy).trans <| (mul_le_mul_of_nonneg_right hp hR).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hkn 4))
  field_simp; linarith
end YangMills.Construction.LatticeDecay
end
