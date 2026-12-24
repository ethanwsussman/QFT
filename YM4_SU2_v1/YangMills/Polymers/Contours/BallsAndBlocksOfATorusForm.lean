import YangMills.Minimizers.Chains.CellDistanceSums
import YangMills.Foundations.TorusMetric
import YangMills.Polymers.Contours.ConstantsOfTheColdChain
import YangMills.Polymers.Contours.DensitiesOfASetting
import YangMills.Polymers.Contours.MarksAndHulls
open scoped Classical
noncomputable section
namespace YangMills.Construction
open TorusFields
variable {R : StepSettings.StepSetup} {n : ℕ}
namespace TorusFields
variable [NeZero n]
theorem exists_offset_of_supDist_le {p : ℕ} [NeZero p] (y Y : TorusSite p) (m : ℕ) (h : supDist y Y ≤ m) :
    ∃ g, OffsetInBox m g ∧ y = Y + siteOfInt g := by
  obtain ⟨g, hg, hb⟩ := TorusFields.exists_offset_of_supDist Y y; rw [supDist_comm] at h
  refine ⟨g, fun i => ?_, hg⟩; rw [Int.abs_eq_natAbs]; exact_mod_cast (hb i).trans h
theorem supportDiam_le_two_mul {k D : ℕ} (y : TorusSite n) (c : Fin k → TorusBond n)
    (h : ∀ l, supDist y (c l).1 ≤ D) : supportDiam y c ≤ 2 * D := by
  unfold supportDiam; rw [two_mul]
  refine max_le (Finset.sup_le fun l _ => (h l).trans (Nat.le_add_right _ _))
    (Finset.sup_le fun l _ => Finset.sup_le fun j _ => ?_)
  exact (supDist_triangle_left (c l).1 y (c j).1).trans (add_le_add (h l) (h j))
theorem sum_exp_neg_mul_supDist_le {β : ℝ} (hβ : 0 < β) (z : TorusSite n) :
    ∑ y : TorusSite n, Real.exp (-β * supDist y z) ≤ (2 / (1 - Real.exp (-β / 4))) ^ 4 := by
  simpa only [supDist, neg_div] using CellDistanceSums.sum_exp_coordinateSupDist_le
    (period := fun _ => n) hβ Finset.univ z (fun M => CellDistanceSums.sum_exp_neg_abs_le (by positivity : 0 < β / 4) M)
end TorusFields
namespace TorusBalls
open TorusLumps BlockAverages LumpContours

theorem card_thickening_singleton_le [NeZero n] (m : ℕ) (y : TorusSite n) :
    (thickening m ({y} : Finset (TorusSite n))).card ≤ (2 * m + 1) ^ 4 := by
  have hsub : thickening m ({y} : Finset (TorusSite n)) ⊆
      (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) m).image fun e => y + siteOfInt e := by
    intro z hz; obtain ⟨x, hx, hzx⟩ := (TorusFields.mem_thickening m _ z).mp hz
    rw [Finset.mem_singleton] at hx; subst hx
    obtain ⟨e, hb, he⟩ := exists_offset_of_supDist_le z x m hzx
    exact Finset.mem_image.mpr ⟨e, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hb i)), he.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (TorusMetric.card_symmetricIntegerBox m).le)
theorem card_thickening_finset_le [NeZero n] (m : ℕ) (C : Finset (TorusSite n)) :
    (thickening m C).card ≤ C.card * (2 * m + 1) ^ 4 := by
  have h : thickening m C = C.biUnion fun y => thickening m ({y} : Finset (TorusSite n)) := by
    ext z; simp [TorusFields.mem_thickening]
  rw [h]; exact Finset.card_biUnion_le_card_mul _ _ _ fun y _ => card_thickening_singleton_le m y
theorem natAbs_ediv_sub_ediv_add_le (L : ℕ) (hL : 0 < L) (u e : ℤ) :
    (u / (L : ℤ) - (u + e) / (L : ℤ)).natAbs ≤ e.natAbs / L + 1 := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rw [← Nat.add_div_right _ hL, Nat.le_div_iff_mul_le hL, mul_comm]
  suffices he : ((L : ℤ) * (u / L - (u + e) / L)).natAbs ≤ e.natAbs + L by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using he
  rw [mul_sub]; have h₁ := Int.mul_ediv_self_le (x := u) hL'.ne'
  have h₂ := Int.lt_mul_ediv_self_add (x := u) hL'
  have h₃ := Int.mul_ediv_self_le (x := u + e) hL'.ne'
  have h₄ := Int.lt_mul_ediv_self_add (x := u + e) hL'; omega
theorem supDist_parentBlock_le_div_add_one [NeZero n] (L : ℕ) [NeZero L] (p q : TorusSite (n * L)) :
    supDist (parentBlock L p) (parentBlock L q) ≤ supDist p q / L + 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [TorusFields.supDist_le_iff]; intro i
  obtain ⟨e, he, hb⟩ := TorusFields.exists_offset_of_supDist p q; let u := ((p i).cast : ℤ)
  have hq : q i = ((u + e i : ℤ) : ZMod (n * L)) := by rw [he]; simp [u, siteOfInt]
  rw [parentBlock_apply_intCast q i _ hq, add_right_comm u (e i),
    parentBlock_apply_intCast p i u (ZMod.intCast_zmod_cast _).symm, ← Int.cast_sub]
  exact (natAbs_valMinAbs_intCast_le _).trans
    ((natAbs_ediv_sub_ediv_add_le L hL _ _).trans (Nat.add_le_add_right (Nat.div_le_div_right (hb i)) 1))
end TorusBalls

namespace TorusFields
variable [NeZero n]
theorem card_supDist_ball_le (z : TorusSite n) (m : ℕ) :
    (Finset.univ.filter fun y : TorusSite n => supDist y z ≤ m).card ≤ (2 * m + 1) ^ 4 := by
  simpa [TorusLumps.thickening] using TorusBalls.card_thickening_singleton_le m z
theorem abs_sum_sub_sum_le_of_near_of_far {f g : TorusSite n → ℝ} {z : TorusSite n} {m : ℕ}
    {ε C β : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hnear : ∀ y, 2 * supDist y z ≤ m → |f y - g y| ≤ ε)
    (hfar : ∀ y, m < 2 * supDist y z → |f y| ≤ C * Real.exp (-β * supDist y z) ∧
      |g y| ≤ C * Real.exp (-β * supDist y z)) :
    |∑ y, f y - ∑ y, g y| ≤
      ((m : ℝ) + 1) ^ 4 * ε + 2 * C * Real.exp (-β * m / 4) * (2 / (1 - Real.exp (-(β / 2) / 4))) ^ 4 := by
  rw [← Finset.sum_sub_distrib]; let A := 2 * C * Real.exp (-β * m / 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hpoint (y : TorusSite n) (_ : y ∈ Finset.univ) :
      |f y - g y| ≤ (if supDist y z ≤ m / 2 then ε else 0) + A * Real.exp (-(β / 2) * supDist y z) := by
    split
    · exact (hnear y (by omega)).trans (le_add_of_nonneg_right (by positivity))
    rename_i hy
    have hm : m < 2 * supDist y z := by omega
    obtain ⟨hf, hg⟩ := hfar y hm; refine (abs_sub _ _).trans ((add_le_add hf hg).trans ?_)
    rw [zero_add, ← two_mul, ← mul_assoc]; unfold A; rw [mul_assoc (2 * C), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [show (m : ℝ) ≤ 2 * supDist y z by exact_mod_cast hm.le]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hε)
    (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_supDist_le (half_pos hβ) z) hA)
  exact_mod_cast (card_supDist_ball_le z (m / 2)).trans (Nat.pow_le_pow_left (by omega : 2 * (m / 2) + 1 ≤ m + 1) 4)
end TorusFields

namespace ExponentialSums
open TorusLumps BlockAverages
def expLineSum (c : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-c * |(m : ℝ)|)
def expLatticeSum (c : ℝ) : ℝ := expLineSum (c / 4) ^ 4
theorem summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) : Summable fun m : ℤ => Real.exp (-c * |(m : ℝ)|) := by
  simpa only [pow_zero, mul_one, neg_mul] using LatticeProductSums.summable_exp_neg_mul_abs_mul_pow hc 0
theorem expLineSum_pos {c : ℝ} (hc : 0 < c) : 0 < expLineSum c :=
  (summable_exp_neg_mul_abs hc).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
theorem expLatticeSum_pos {c : ℝ} (hc : 0 < c) : 0 < expLatticeSum c := pow_pos (expLineSum_pos (by linarith)) 4
variable [NeZero n]
theorem sum_torus_exp_le {c : ℝ} (hc : 0 < c) (z : TorusSite n) :
    ∑ y : TorusSite n, Real.exp (-c * supDist y z) ≤ expLatticeSum c := by
  exact CellDistanceSums.sum_exp_coordinateSupDist_le (period := fun _ => n)
    (bound := expLineSum (c / 4)) hc Finset.univ z fun M =>
      (summable_exp_neg_mul_abs (by positivity : 0 < c / 4)).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
theorem sum_bonds_exp_le {c : ℝ} (hc : 0 < c) (z : TorusSite n) (F : Finset (TorusBond n)) :
    ∑ b ∈ F, Real.exp (-c * supDist b.1 z) ≤ 4 * expLatticeSum c := by
  calc ∑ b ∈ F, Real.exp (-c * supDist b.1 z) ≤ ∑ b : TorusBond n, Real.exp (-c * supDist b.1 z) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    _ = 4 * ∑ y : TorusSite n, Real.exp (-c * supDist y z) :=
      sum_bonds_fst_eq_four_mul (fun y : TorusSite n => Real.exp (-c * supDist y z))
    _ ≤ 4 * expLatticeSum c := by linarith [sum_torus_exp_le hc z]
-- Sum a distance kernel over marked blocks. A single marked block can
-- witness a pointwise estimate without choosing a disjoint decomposition.
def blockError (Nb : Finset (TorusSite n)) (W c : ℝ) (Y : TorusSite n) : ℝ :=
  W * ∑ Z ∈ Nb, Real.exp (-c * TorusFields.supDist Y Z)
theorem single_le_blockError {Nb : Finset (TorusSite n)} {W c : ℝ} (hW : 0 ≤ W)
    (Y : TorusSite n) {Z : TorusSite n} (hz : Z ∈ Nb) : W * Real.exp (-c * TorusFields.supDist Y Z) ≤
    blockError Nb W c Y := mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun Z => Real.exp (-c * TorusFields.supDist Y Z)) (fun _ _ => (Real.exp_pos _).le) hz) hW
theorem sum_blockError_le (U : Finset (TorusSite n)) {Nb : Finset (TorusSite n)} {W c : ℝ} (hW : 0 ≤ W) (hc : 0 < c) :
    ∑ Y ∈ U, blockError Nb W c Y ≤ Nb.card * (W * ExponentialSums.expLatticeSum c) := by
  unfold blockError; rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (Nb.card : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hW; rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun Z _ => le_trans ?_ (sum_torus_exp_le hc Z)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => (Real.exp_pos _).le
theorem supDist_parentBlock_le (L : ℕ) [NeZero L] (x x' : TorusSite (n * L)) :
    L * supDist (parentBlock L x) (parentBlock L x') ≤ supDist x x' + L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [Nat.mul_comm L, ← Nat.le_div_iff_mul_le hL, Nat.add_div_right _ hL]
  exact TorusBalls.supDist_parentBlock_le_div_add_one L x x'
end ExponentialSums

def TorusLumps.TwoTorusSumsBound : Prop :=
  ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (a : TorusSite n → ℝ) (a' : TorusSite n' → ℝ) (H : Finset (Fin 4 → ℤ))
    (Y : TorusSite n) (Y' : TorusSite n') (d : ℕ) (c ε K : ℝ), 0 < c → 0 ≤ ε → 0 ≤ K → 1 ≤ d → H.Nonempty →
    (∀ h ∈ H, ∀ h₂ ∈ H, ∀ g g₂, OffsetInBox (d - 1) g → OffsetInBox (d - 1) g₂ →
      (Y + siteOfInt (h + g) = Y + siteOfInt (h₂ + g₂) ↔ h + g = h₂ + g₂)) →
    (∀ h ∈ H, ∀ h₂ ∈ H, ∀ g g₂, OffsetInBox (d - 1) g → OffsetInBox (d - 1) g₂ →
      (Y' + siteOfInt (h + g) = Y' + siteOfInt (h₂ + g₂) ↔ h + g = h₂ + g₂)) →
    (∀ (y : TorusSite n) (R : ℕ), d ≤ R → (∀ h ∈ H, R ≤ supDist y (Y + siteOfInt h)) →
      |a y| ≤ K * Real.exp (-(c * ((R : ℝ) - 2)))) →
    (∀ (y : TorusSite n') (R : ℕ), d ≤ R → (∀ h ∈ H, R ≤ supDist y (Y' + siteOfInt h)) →
      |a' y| ≤ K * Real.exp (-(c * ((R : ℝ) - 2)))) →
    (∀ h ∈ H, ∀ g, OffsetInBox (d - 1) g → |a (Y + siteOfInt (h + g)) - a' (Y' + siteOfInt (h + g))| ≤ ε) →
    |∑ y, a y - ∑ y, a' y| ≤ (H.card : ℝ) * (2 * (d : ℝ) + 1) ^ 4 * ε +
      2 * (H.card : ℝ) * (K * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * d)) * (2 / (1 - Real.exp (-(c / 16)))) ^ 4)
namespace TorusSums
variable [NeZero n]
theorem sum_exp_neg_supDist_le (y₀ : TorusSite n) {κ : ℝ} (hκ : 0 < κ) :
    ∑ y : TorusSite n, Real.exp (-(κ * (supDist y y₀ : ℝ))) ≤ (2 / (1 - Real.exp (-(κ / 4)))) ^ 4 := by
  simpa only [neg_mul, neg_div] using TorusFields.sum_exp_neg_mul_supDist_le hκ y₀

open TorusLumps
theorem twoTorusSumsBound : TwoTorusSumsBound := by
  intro n n' _ _ a a' H Y Y' d c ε K hc hε hK hd hH hinj hinj' hfar hfar' hnear
  set box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-((d - 1 : ℕ) : ℤ)) ((d - 1 : ℕ) : ℤ)
    with hbox
  have hbox_mem (g) : g ∈ box ↔ OffsetInBox (d - 1) g := by
    simp only [hbox, Fintype.mem_piFinset, Finset.mem_Icc, OffsetInBox, abs_le]
  have hcard : (box.card : ℝ) ≤ (2 * (d : ℝ) + 1) ^ 4 := by
    rw [hbox, TorusMetric.card_symmetricIntegerBox]
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * (d - 1) + 1 ≤ 2 * d + 1) 4
  set X : Finset (Fin 4 → ℤ) := Finset.image₂ (· + ·) H box with hX
  have hXm (x) (hx : x ∈ X) : ∃ h ∈ H, ∃ g, OffsetInBox (d - 1) g ∧ x = h + g := by
    obtain ⟨h, hh, g, hg, rfl⟩ := Finset.mem_image₂.mp hx; exact ⟨h, hh, g, (hbox_mem g).mp hg, rfl⟩
  have hXc : (X.card : ℝ) ≤ (H.card : ℝ) * (2 * (d : ℝ) + 1) ^ 4 := by
    have h1 : X.card ≤ H.card * box.card := Finset.card_image₂_le _ _ _
    have h2 : (X.card : ℝ) ≤ (H.card : ℝ) * box.card := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))
  have side : ∀ (m : ℕ) [NeZero m] (b : TorusSite m → ℝ) (Z : TorusSite m),
      (∀ h ∈ H, ∀ h₂ ∈ H, ∀ g g₂, OffsetInBox (d - 1) g → OffsetInBox (d - 1) g₂ →
        (Z + siteOfInt (h + g) = Z + siteOfInt (h₂ + g₂) ↔ h + g = h₂ + g₂)) →
      (∀ (y : TorusSite m) (D : ℕ), d ≤ D → (∀ h ∈ H, D ≤ _root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h)) →
        |b y| ≤ K * Real.exp (-(c * ((D : ℝ) - 2)))) →
      ∃ rest : ℝ, ∑ y, b y = ∑ x ∈ X, b (Z + siteOfInt x) + rest ∧
        |rest| ≤ (H.card : ℝ) * (K * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * d)) *
          (2 / (1 - Real.exp (-(c / 16)))) ^ 4) := by
    intro m _ b Z hZ hb; set Q : Finset (TorusSite m) := X.image fun x => Z + siteOfInt x with hQ
    have hQs : ∑ y ∈ Q, b y = ∑ x ∈ X, b (Z + siteOfInt x) := Finset.sum_image fun x hx x₂ hx₂ hxx => by
      obtain ⟨h, hh, g, hg, rfl⟩ := hXm x (by simpa using hx)
      obtain ⟨h₂, hh₂, g₂, hg₂, rfl⟩ := hXm x₂ (by simpa using hx₂); exact (hZ h hh h₂ hh₂ g g₂ hg hg₂).mp hxx
    refine ⟨∑ y ∈ Qᶜ, b y, ?_, ?_⟩
    · rw [← hQs, Finset.sum_add_sum_compl]
    have hoff : ∀ y ∈ Qᶜ, ∀ h ∈ H, d ≤ _root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h) := fun y hy h hh => by
      by_contra hlt
      obtain ⟨g, hbox, hg⟩ := TorusFields.exists_offset_of_supDist_le y (Z + siteOfInt h) (d - 1) (by omega)
      rw [add_assoc, ← siteOfInt_add] at hg; apply Finset.mem_compl.mp hy; rw [hQ, hg]
      exact Finset.mem_image_of_mem _ (Finset.mem_image₂_of_mem hh ((hbox_mem g).mpr hbox))
    have hpt (y) (hy : y ∈ Qᶜ) : |b y| ≤ K * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * d)) *
        ∑ h ∈ H, Real.exp (-(c / 4 * (_root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h) : ℝ))) := by
      obtain ⟨h₀, hh₀, hmin⟩ := Finset.exists_min_image H (fun h => _root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h)) hH
      have h1 := hb y (_root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h₀)) (hoff y hy h₀ hh₀) hmin
      have h2 : (d : ℝ) ≤ _root_.YangMills.Construction.TorusFields.supDist y (Z + siteOfInt h₀) := by exact_mod_cast hoff y hy h₀ hh₀
      rw [mul_assoc K (Real.exp _), mul_assoc K]; refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun h => Real.exp (-(c / 4 * (supDist y (Z + siteOfInt h) : ℝ))))
        (fun _ _ => (Real.exp_pos _).le) hh₀) (by positivity))
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (H.card : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun h _ => ?_
    have hs := sum_exp_neg_supDist_le (Z + siteOfInt h) (κ := c / 4) (by positivity)
    rw [show c / 4 / 4 = c / 16 by ring] at hs
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le) hs
  obtain ⟨ρ, e1, b1⟩ := side n a Y hinj hfar; obtain ⟨ρ', e2, b2⟩ := side n' a' Y' hinj' hfar'
  have hmain : |∑ x ∈ X, (a (Y + siteOfInt x) - a' (Y' + siteOfInt x))| ≤ (X.card : ℝ) * ε := by
    calc _ ≤ ∑ x ∈ X, |a (Y + siteOfInt x) - a' (Y' + siteOfInt x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ X, ε := Finset.sum_le_sum fun x hx => by
        obtain ⟨h, hh, g, hg, rfl⟩ := hXm x hx; exact hnear h hh g hg
      _ = _ := by simp
  have hsplit : ∑ y, a y - ∑ y, a' y = ∑ x ∈ X, (a (Y + siteOfInt x) - a' (Y' + siteOfInt x)) + (ρ - ρ') := by
    rw [e1, e2, Finset.sum_sub_distrib]; ring
  rw [hsplit]; have h1 : |ρ - ρ'| ≤ |ρ| + |ρ'| := abs_sub ρ ρ'
  have h2 := abs_add_le (∑ x ∈ X, (a (Y + siteOfInt x) - a' (Y' + siteOfInt x))) (ρ - ρ')
  suffices h3 : (X.card : ℝ) * ε ≤ (H.card : ℝ) * (2 * (d : ℝ) + 1) ^ 4 * ε by linarith
  · exact mul_le_mul_of_nonneg_right hXc hε
end TorusSums

namespace TorusLumps
open BlockAverages LumpContours
def CoarseHullIsHullState : Prop :=
  ∀ (P : StepParameters), P.Admissible → ∀ (r r' : ℕ), r ≤ r' + 1 → 2 ^ 16 ≤ r' → ∀ (n : ℕ) [NeZero n], P.side ∣ n →
    ∀ (V : TorusField n) (bad : Finset (TorusBond (n * P.side))) (Y : Finset (TorusSite (n * P.side))),
      IsHullState P r' V (coarseHull P.side r r' bad Y (thickening (2 * r') (torusHotSites P V)))

section AttachedSets
variable [NeZero n] (L : ℕ) [NeZero L]
def attachedInBlocks (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C X : Finset
    (TorusSite n)) : Finset (TorusSite (n * L)) := open Classical in attachedSites L r bad Yt C ∩ sitesInBlocks L X
def componentsWithin (r : ℕ) (Yt K : Finset (TorusSite (n * L))) : Finset (TorusSite (n * L)) :=
  ((chainComponents r Yt).filter (· ⊆ K)).biUnion id
def badBlocksOff (bad : Finset (TorusBond (n * L))) (C : Finset (TorusSite n))
    (K : Finset (TorusSite (n * L))) : Finset (TorusSite n) := ((bad.image Prod.fst ∩ K).image (parentBlock L)) \ C
end AttachedSets

def nearSites [NeZero n] (r : ℕ) (X : Finset (TorusSite n)) : Finset (TorusSite n) :=
  Finset.univ.filter fun y => ∃ z ∈ X, (supDist y z : ℝ) < (r : ℝ) / 4
-- Attached
variable [NeZero n] (ℓ : StepParameters) (r : ℕ) (W : TorusField (n * ℓ.side))
  (bad : Finset (TorusBond (n * ℓ.side))) (Yt : Finset (TorusSite (n * ℓ.side))) (C X : Finset (TorusSite n))
abbrev attachedPart : Finset (TorusSite (n * ℓ.side)) := attachedInBlocks ℓ.side r bad Yt C X
def hotLumpsInAttached : ℕ := ((torusHotLumps ℓ W).filter (· ⊆ attachedPart ℓ r bad Yt C X)).card
def lengthInAttached : ℕ := excessLength ℓ r (componentsWithin ℓ.side r Yt (attachedPart ℓ r bad Yt C X)) W
def badBlocksInAttached : ℕ := (badBlocksOff ℓ.side bad C (attachedPart ℓ r bad Yt C X)).card

def PotentialSumsFinite : Prop := ∀ rt n₁ : ℝ, 0 < rt → 0 < n₁ →
    Summable (fun cc : LatticeBond × LatticeBond => potentialNorm cc.1 * potentialNorm cc.2 *
      Real.exp (-(rt / 2 ^ 6 * bondPairDiam cc.1 cc.2))) ∧
    Summable (fun cc : LatticeBond × LatticeBond => potentialNorm cc.1 * potentialNorm cc.2 /
      expansionWeight rt n₁ (bondPairDiam cc.1 cc.2)) ∧
    BddAbove (Set.range fun m : ℕ => expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m))) ∧
    (∀ m : ℕ, expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m)) ≤ weightGrowthSup rt n₁) ∧
    0 ≤ potentialDecaySum rt ∧ 0 ≤ potentialWeightSum rt n₁ ∧ 1 ≤ weightGrowthSup rt n₁

end TorusLumps

namespace ClusterExpansionOfAStep
open BlockAverages TorusLumps
noncomputable def classSumRate (ℓ : StepParameters) (cE : ℝ) : ℝ :=
  min cE (min (ℓ.κ * ℓ.threshold ^ 2) (ℓ.κ₁ * ℓ.threshold ^ 2)) / 2 ^ 8
structure ClassSumHypotheses (ℓ : StepParameters) (cE CE : ℝ) : Prop where
  cE_pos : 0 < cE
  CE_nonneg : 0 ≤ CE
  κ₁_le : ℓ.κ₁ ≤ ℓ.κ / 16
  κ₁_le_cE : ℓ.κ₁ * ℓ.threshold ^ 2 ≤ cE / 4
  range_ge : 2 ^ 16 + 1 ≤ clusterRange ℓ.y₁
  log_bound : ∀ x, ℓ.y₁ ≤ x → 2 ^ 18 * CE * (clusterRange x : ℝ) ^ 12 * Real.log x ≤ x ^ ((1 : ℝ) / 6)
  root_le_rate : ∀ x, ℓ.y₁ ≤ x → x ^ ((1 : ℝ) / 6) ≤ classSumRate ℓ cE * x
  coupling_shift : ∀ x x' : ℝ, ℓ.y₁ ≤ x → |x' - x| ≤ 2 * ℓ.B →
    x' ≤ 1.01 * x ∧ x ≤ 1.01 * x' ∧ clusterRange x ≤ clusterRange x' + 1 ∧ clusterRange x' ≤ clusterRange x + 1
def ClassExponentLePrice : Prop :=
  ∀ (ℓ : StepParameters) (cE CE : ℝ), ℓ.Admissible → ClassSumHypotheses ℓ cE CE → ∀ x x' : ℝ, ℓ.y₁ ≤ x →
    |x' - x| ≤ 2 * ℓ.B → ∀ (n : ℕ) [NeZero n], ℓ.side ∣ n → ∀ (V : TorusField n) (W : TorusField (n * ℓ.side))
      (bad : Finset (TorusBond (n * ℓ.side)))
      (Yt : Finset (TorusSite (n * ℓ.side))) (P : Finset (Finset (TorusSite n))),
      P ⊆ chainComponents (clusterRange x') (coarseHull ℓ.side (clusterRange x) (clusterRange x') bad Yt
        (thickening (2 * clusterRange x') (torusHotSites ℓ V))) →
      -x * (6 * ℓ.κ * ℓ.threshold ^ 2 * ((open Classical in (torusHotLumps ℓ V).filter (· ⊆ P.biUnion id)).card : ℝ) +
            ℓ.κ / 4 * ℓ.threshold ^ 2 * (hotLumpsInAttached ℓ (clusterRange x) W bad Yt
              (thickening (2 * clusterRange x') (torusHotSites ℓ V)) (P.biUnion id) : ℝ) +
            cE * (badBlocksInAttached ℓ (clusterRange x) bad Yt
              (thickening (2 * clusterRange x') (torusHotSites ℓ V)) (P.biUnion id) : ℝ) +
            ℓ.κ₁ * ℓ.threshold ^ 2 * (lengthInAttached ℓ (clusterRange x) W bad Yt
              (thickening (2 * clusterRange x') (torusHotSites ℓ V)) (P.biUnion id) : ℝ)) +
          CE * (clusterRange x : ℝ) ^ 8 * Real.log x * ((nearSites (clusterRange x') (P.biUnion id)).card : ℝ) ≤
        -(x' * ℓ.κ * ℓ.threshold ^ 2 * ((open Classical in (torusHotLumps ℓ V).filter (· ⊆ P.biUnion id)).card : ℝ)) -
          ℓ.κ₁ * x' * ℓ.threshold ^ 2 * (excessLength ℓ (clusterRange x') (P.biUnion id) V : ℝ)

theorem classExponent_arith {κ κ₁ s cE ch Q x x' A b h v ν : ℝ} (hκ : 0 < κ) (hκ₁ : 0 < κ₁)
    (hs : 0 < s) (hcE : 0 < cE) (h1 : κ₁ ≤ κ / 16) (h2 : κ₁ * s ≤ cE / 4) (hchκ : ch ≤ κ * s / 256)
    (hch1 : ch ≤ κ₁ * s / 256) (hch0 : 0 ≤ ch) (hx : 0 < x) (hx' : x' ≤ 1.01 * x) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hν : 0 ≤ ν) (hlen : ν ≤ b + 1 / 2 * (h + v)) (hQ : Q ≤ ch * x * (A + ν)) :
    -x * (6 * κ * s * A + κ / 4 * s * h + cE * b + κ₁ * s * v) + Q ≤ -(x' * κ * s * A) - κ₁ * x' * s * ν := by
  have hk1s : 0 < κ₁ * s := mul_pos hκ₁ hs
  have e1 := mul_le_mul_of_nonneg_right hx' (mul_nonneg (mul_pos hκ hs : 0 < κ * s).le hA)
  have e2 := mul_le_mul_of_nonneg_right hx' (mul_nonneg hk1s.le hν)
  let g := 1.01 * (κ₁ * s) + ch
  have hg0 : 0 ≤ g := by unfold g; positivity
  have hg1 : g ≤ 1.02 * (κ₁ * s) := by unfold g; linarith
  have e3 := mul_le_mul_of_nonneg_left hlen hg0
  have e4 : g * b ≤ cE * b := mul_le_mul_of_nonneg_right (by linarith) hb
  have e5 : g / 2 * h ≤ κ / 4 * s * h :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right h1 hs.le]) hh
  have e6 : g / 2 * v ≤ κ₁ * s * v := mul_le_mul_of_nonneg_right (by linarith) hv
  have e7 : (1.01 * κ * s + ch) * A ≤ 6 * κ * s * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have I : (1.01 * κ * s + ch) * A + g * ν ≤
      6 * κ * s * A + κ / 4 * s * h + cE * b + κ₁ * s * v := by linarith only [e3, e4, e5, e6, e7]
  unfold g at I; linarith only [e1, e2, hQ, mul_le_mul_of_nonneg_left I hx.le]
theorem nearSitesCost_arith {CE r r' lg N S x6 chx : ℝ} (hCE : 0 ≤ CE) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hrr : r' ≤ 2 * r) (hlg : 0 ≤ lg) (hN : N ≤ (10 * r') ^ 4 * S) (hS : 0 ≤ S)
    (hb : 2 ^ 18 * CE * r ^ 12 * lg ≤ x6) (hs : x6 ≤ chx) : CE * r ^ 8 * lg * N ≤ chx * S := by
  have hq0 : 0 ≤ CE * r ^ 8 * lg := by positivity
  have hbase : 0 ≤ CE * r ^ 12 * lg * S := by positivity
  have hpow : (10 * r') ^ 4 ≤ 160000 * r ^ 4 := by
    have h1 : (10 * r') ^ 4 ≤ (10 * (2 * r)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    exact le_of_le_of_eq (b := (10 * (2 * r)) ^ 4) h1 (by ring)
  calc CE * r ^ 8 * lg * N ≤ CE * r ^ 8 * lg * ((10 * r') ^ 4 * S) := mul_le_mul_of_nonneg_left hN hq0
    _ ≤ CE * r ^ 8 * lg * (160000 * r ^ 4 * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hS) hq0
    _ = 160000 * (CE * r ^ 12 * lg * S) := by ring
    _ ≤ 2 ^ 18 * (CE * r ^ 12 * lg * S) := mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ = 2 ^ 18 * CE * r ^ 12 * lg * S := by ring
    _ ≤ x6 * S := mul_le_mul_of_nonneg_right hb hS
    _ ≤ chx * S := mul_le_mul_of_nonneg_right hs hS
theorem classSumRate_bounds {ℓ : StepParameters} {cE : ℝ} (hcE : 0 < cE) (hκ : 0 < ℓ.κ)
    (hκ₁ : 0 < ℓ.κ₁) (hσ : 0 < ℓ.threshold ^ 2) : 0 ≤ classSumRate ℓ cE ∧ classSumRate ℓ cE ≤
    ℓ.κ * ℓ.threshold ^ 2 / 256 ∧ classSumRate ℓ cE ≤ ℓ.κ₁ * ℓ.threshold ^ 2 / 256 := by
  unfold classSumRate
  have h1 : min cE (min (ℓ.κ * ℓ.threshold ^ 2) (ℓ.κ₁ * ℓ.threshold ^ 2)) ≤ ℓ.κ * ℓ.threshold ^ 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min cE (min (ℓ.κ * ℓ.threshold ^ 2) (ℓ.κ₁ * ℓ.threshold ^ 2)) ≤ ℓ.κ₁ * ℓ.threshold ^ 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by positivity, ?_, ?_⟩ <;> norm_num <;> linarith
end ClusterExpansionOfAStep

open ColdStepAtMirrorFrames
namespace StepSettings
open BlockAverages LumpContours TorusLumps StepCosts
variable [NeZero n]
structure SettingCore (R : StepSetup) (n : ℕ) where
  core : Finset (TorusSite n)
  badBonds : Finset (TorusBond (n * R.params.side))
section Core
variable (s : ChartSetting R n) (c : SettingCore R n)
def ChartSetting.storedComponents : Finset (Finset (TorusSite (n * R.params.side))) :=
  clusterComponents R.params.side R.range c.badBonds s.support c.core
def ChartSetting.storedBlockSet : Finset (TorusSite n) :=
  c.core ∪ coreBlocks R.params.side R.range ((s.storedComponents c).biUnion id)
def ChartSetting.freeBondsLeft : Finset (TorusBond (n * R.params.side)) :=
  (chartBonds R.params.side n).filter fun b => parentBlock R.params.side b.1 ∉ c.core ∧
    ¬ (parentBlock R.params.side b.1 ∈ s.storedBlockSet c ∧
      parentBlock R.params.side (b.1 + TorusFields.unitStep (n * R.params.side) b.2) ∈ s.storedBlockSet c)
structure ChartSetting.IsCoreOf : Prop where
  free_eq : s.free = s.freeBondsLeft c
  situation : ∃ t, StepMarks.IsStepSituation R.params R.nextRange s.coarse s.region c.core t
  fine_on_trees : ∀ b : TorusBond (n * R.params.side), parentBlock R.params.side b.1 ∉ s.storedBlockSet c →
    IsAxialTreeBond (F := stepBlockFrame R.params.side n)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 0 b.1, b.2) → s.fine b.1 b.2 = 1
end Core
-- Local
def blocksNear (L : ℕ) [NeZero L] (r : ℕ) (K : Finset (TorusSite (n * L))) : Finset (TorusSite n) :=
  Finset.univ.filter fun Y => (sitesInBlocks L {Y} ∩ thickening (5 * r) K).Nonempty
theorem mem_blocksNear {L r : ℕ} [NeZero L] {K : Finset (TorusSite (n * L))} {Y : TorusSite n} :
    Y ∈ blocksNear L r K ↔ ∃ z : TorusSite (n * L), parentBlock L z = Y ∧ ∃ u ∈ K, _root_.YangMills.Construction.TorusFields.supDist z u ≤ 5 * r := by
  simp only [blocksNear, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter,
    sitesInBlocks, Finset.mem_singleton, TorusFields.mem_thickening]
variable (s : ChartSetting R n) (N : Finset (TorusSite n))
def ChartSetting.freeNear : Finset s.free := Finset.univ.filter fun b => bondBlock (R := R) b.1 ∈ N
theorem ChartSetting.card_freeNear_le_four_mul_card_sitesInBlocks :
    (s.freeNear N).card ≤ 4 * (sitesInBlocks R.params.side N).card := by
  have h : (s.freeNear N).card ≤ ((sitesInBlocks R.params.side N) ×ˢ (Finset.univ : Finset (Fin 4))).card := by
    refine Finset.card_le_card_of_injOn (fun b => b.1) (fun b hb => ?_) ?_
    · have hN : bondBlock (R := R) b.1 ∈ N := (Finset.mem_filter.mp hb).2
      exact Finset.mem_product.mpr ⟨by simpa [sitesInBlocks, bondBlock] using hN, Finset.mem_univ _⟩
    · exact fun b _ b' _ h => Subtype.ext h
  simpa [Finset.card_product, Nat.mul_comm] using h
def ChartSetting.extendByZero (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3)) : FreeCoords s.free :=
  fun b => if h : b ∈ s.freeNear N then ζ ⟨b, h⟩ else 0
def ChartSetting.farEnergy : ℝ := ∑ Y ∈ Finset.univ \ N, (R.coupling * blockCost R.params R.depth
    (s.field 0) s.coarse s.bases Y - s.blockDensity (s.field 0) Y - s.logJacobian (s.field 0) 0 Y)
def ChartSetting.localPotential (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.potential (s.extendByZero N ζ) - s.farEnergy N
def ChartSetting.localIntegral : ℝ := ∫ ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3),
    (∏ b, cutoffFactor R.ballRadius R.barrierFn (coordNorm (ζ b))) * Real.exp (-s.localPotential N ζ)
open ColdChain
def StepSetup.ColdChainFits (R : StepSetup) : Prop := ∃ (δ lam σA cg : ℝ) (N : ℕ → ℝ),
    ColdChainConstants R.params.coupling δ R.params.side lam R.anchorRadius σA cg N ∧
      2 * R.params.threshold ≤ σA ∧ R.params.threshold ≤ 1
end StepSettings

open StepSettings MeasureTheory
namespace ClusterExpansionOfAStep
def BlockDensityOscillationBound : Prop :=
  ∀ (R : StepSetup) (n : ℕ) [NeZero n] (s : ChartSetting R n), R.params.Admissible → 1 ≤ R.params.E →
    0 < R.coupling → 4 * R.params.n₀ + 2 ^ 16 ≤ R.range → R.params.side + 2 ≤ R.range → R.HasExpansions →
    R.params.n₀ ≤ n → s.IsAdmissible → ∀ (Y : TorusSite n) (η η' : FreeCoords s.free), s.InBalls η → s.InBalls η' →
      |s.blockDensityAt Y η - s.blockDensityAt Y η'| ≤ (R.params.side : ℝ) ^ 4 * (4 * R.params.E + 2)

section
structure BlockDensitySplit (R : StepSetup) (n : ℕ) (free : Finset (TorusBond (n * R.params.side))) where
  cost : TorusSite n → FreeCoords free → ℝ
  logJacobian : TorusSite n → FreeCoords free → ℝ
  density : TorusSite n → FreeCoords free → ℝ
def cutoffProd {free : Finset (TorusBond (n * R.params.side))} (η : FreeCoords free) : ℝ :=
  ∏ b : free, cutoffFactor R.ballRadius R.barrierFn (coordNorm (η b))
def freeBondsAt [NeZero n] (free : Finset (TorusBond (n * R.params.side))) (Y : TorusSite n) : Finset free :=
  Finset.univ.filter fun b => bondBlock (R := R) b.1 = Y
def singleBond {free : Finset (TorusBond (n * R.params.side))} (b : free) (η : FreeCoords free) : FreeCoords free :=
  fun b' => if b' = b then η b else 0
def gaussianPart [NeZero n] {free : Finset (TorusBond (n * R.params.side))} (lam : ℝ) (Y : TorusSite n)
    (η : FreeCoords free) : ℝ := R.coupling * lam / 2 * ∑ b ∈ freeBondsAt free Y, ‖η b‖ ^ 2
namespace BlockDensitySplit
variable [NeZero n] {free : Finset (TorusBond (n * R.params.side))} (D : BlockDensitySplit R n free)
def totalCost (η : FreeCoords free) : ℝ := ∑ Y : TorusSite n, D.cost Y η
def potential (η : FreeCoords free) : ℝ :=
  ∑ Y : TorusSite n, (R.coupling * D.cost Y η - D.density Y η - D.logJacobian Y η)
def interaction (Y : TorusSite n) (η : FreeCoords free) : ℝ := R.coupling *
    (∑ b ∈ freeBondsAt free Y, ∫ v in (0 : ℝ)..1, deriv (fun τ : ℝ => D.totalCost (v • η + τ • singleBond b η)) 0) -
    D.logJacobian Y η + D.logJacobian Y 0
def totalInteraction (η : FreeCoords free) : ℝ := ∑ Y : TorusSite n, D.interaction Y η
def interpolatedDensity (lam τ : ℝ) (η : FreeCoords free) : ℝ :=
  cutoffProd η * Real.exp (-(τ * D.totalInteraction η) - (1 - τ) * ∑ Y : TorusSite n, gaussianPart lam Y η)
def perturbedDensity (ν : ℝ) (η : FreeCoords free) : ℝ :=
  cutoffProd η * Real.exp (-D.totalInteraction η + ν * ∑ Y : TorusSite n, D.density Y η)
def activity (lam : ℝ) (Y : TorusSite n) : ℝ := -(R.coupling * D.cost Y 0) +
    D.logJacobian Y 0 + R.gaussianLogMass lam * (freeBondsAt free Y).card -
    (∫ τ in (0 : ℝ)..1, weightedMean (D.interpolatedDensity lam τ) fun η =>
    D.interaction Y η - gaussianPart lam Y η) + ∫ ν in (0 : ℝ)..1, weightedMean (D.perturbedDensity ν) (D.density Y)
end BlockDensitySplit
variable [NeZero n]
def _root_.YangMills.Construction.StepSettings.ChartSetting.densitySplit (s : ChartSetting R n) :
    BlockDensitySplit R n s.free := ⟨s.blockCostAt, s.logJacobianAt, s.blockDensityAt⟩
def _root_.YangMills.Construction.StepSettings.ChartSetting.restrictedSplit (s : ChartSetting R n) (lam : ℝ)
    (X : Finset s.free) : BlockDensitySplit R n s.free where
  cost Y η := s.blockCostAt Y (s.restrictTo X η) + lam / 2 * ∑ b ∈ freeBondsAt s.free Y \ X, ‖η b‖ ^ 2
  logJacobian Y η := s.logJacobianAt Y (s.restrictTo X η)
  density Y η := s.blockDensityAt Y (s.restrictTo X η)
def openBallsIn (R : StepSetup) {n : ℕ} (free : Finset (TorusBond (n * R.params.side))) : Set (FreeCoords free) :=
  {η | ∀ b, coordNorm (η b) < R.ballRadius}
structure BlockDensitySplit.IsRegular {free : Finset (TorusBond (n * R.params.side))}
    (D : BlockDensitySplit R n free) : Prop where
  cost_smooth : ∃ U : Set (FreeCoords free), IsOpen U ∧ (∀ η, (∀ b, coordNorm (η b) ≤ R.ballRadius) → η ∈ U) ∧
    ContDiffOn ℝ 1 D.totalCost U
  measurable_logJacobian : ∀ Y, Measurable ((openBallsIn R free).indicator (D.logJacobian Y))
  measurable_density : ∀ Y, Measurable ((openBallsIn R free).indicator (D.density Y))
  bounded : ∃ M : ℝ, ∀ η ∈ openBallsIn R free, ∀ Y, |D.logJacobian Y η| ≤ M ∧ |D.density Y η| ≤ M
end

def liePointBallVolume (ρ : ℝ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)).toReal
def LocalIntegralLeBallVolume : Prop := ∀ (R : StepSetup) (n : ℕ) [NeZero n] (s : ChartSetting R n)
    (N : Finset (TorusSite n)) (M : ℝ), 0 < R.ballRadius → ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn →
    (∀ ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3), (∀ b, coordNorm (ζ b) < R.ballRadius) → -(s.localPotential N ζ) ≤
    M) → s.localIntegral N ≤ liePointBallVolume R.ballRadius ^ (s.freeNear N).card * Real.exp M

def SumActivitiesEqLogIntegral : Prop := ∀ (R : StepSetup) (n : ℕ) [NeZero n]
    (free : Finset (TorusBond (n * R.params.side))) (D : BlockDensitySplit R n free) (lam : ℝ),
    0 < R.coupling → 0 < lam → 0 < R.ballRadius → IsCutoff R.ballRadius R.barrierFn → D.IsRegular →
    Real.log (∫ η, cutoffProd η * Real.exp (-D.potential η)) = ∑ Y : TorusSite n, D.activity lam Y
end ClusterExpansionOfAStep

open scoped Quaternion
namespace StepSettings
open BlockAverages LumpContours TorusLumps StepCosts
def StepSetup.bondGaussian (R : StepSetup) (lam : ℝ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin 3),
    cutoffFactor R.ballRadius R.barrierFn (coordNorm z) * Real.exp (-(R.coupling * lam / 2 * ‖z‖ ^ 2))
def ChartSetting.kernelProduct [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
    bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 (s.field η))
      (readAtLevel (stepBlockFrame R.params.side n) 1 s.coarse) s.bases c
def ChartSetting.haarJacobian (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∏ b : s.free, haarLogDensity (toCoords (s.frame b.1) + η b)
def PotentialFactorization : Prop := ∀ R : StepSetup, R.params.Admissible → R.HasExpansions → 0 ≤ R.anchorRadius →
    R.anchorRadius + R.ballRadius ≤ 3 / 2 →
    ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
      ∀ η : FreeCoords s.free, s.InBalls η →
        0 < R.functional (n * R.params.side) (trivialField (n * R.params.side)) ∧ 0 < s.haarJacobian η ∧
        R.labelWeight (n * R.params.side) (s.field η) s.support s.labelling * s.kernelProduct η * s.haarJacobian η =
          R.functional (n * R.params.side) (trivialField (n * R.params.side)) *
            (∏ X ∈ chainComponents R.range s.support,
              R.clusterFactor (n * R.params.side) (s.field η) s.support s.labelling X) *
            Real.exp (-s.potential η)

def ChartSetting.totalDensity [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, s.blockDensity (s.field η) Y
structure ChartSetting.IsPotentialPiece [NeZero n] (s : ChartSetting R n) (g : FreeCoords s.free → ℝ) (K : ℝ) :
    Prop where
  smooth : ∀ η, s.InBalls η → ContDiffAt ℝ 3 g η
  standingConstraints : ∃ M : s.free → s.free → ℝ, (∀ η, s.InBalls η → ∀ b b' X X', ‖X‖ = 1 → ‖X'‖ = 1 →
      |fderiv ℝ (fderiv ℝ g) η (Pi.single b X) (Pi.single b' X')| ≤ M b b') ∧
    ∀ b, ∑ b', M b b' * Real.exp (2 * R.params.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) ≤ K
  first : ∀ η, s.InBalls η → ∀ b X, ‖X‖ = 1 →
    |fderiv ℝ g η (Pi.single b X)| ≤ K
theorem ChartSetting.IsPotentialPiece.mono [NeZero n] {s : ChartSetting R n} {g : FreeCoords s.free → ℝ}
    {K K' : ℝ} (h : s.IsPotentialPiece g K) (hK : K ≤ K') : s.IsPotentialPiece g K' := by
  obtain ⟨M, h1, h2⟩ := h.standingConstraints
  exact ⟨h.smooth, ⟨M, h1, fun b => (h2 b).trans hK⟩, fun η hη b X hX => (h.first η hη b X hX).trans hK⟩
end StepSettings

namespace ClusterExpansionOfAStep
variable [NeZero n]
def axialTreeBonds (L : ℕ) [NeZero L] (A : Finset (TorusSite n)) : Finset (TorusBond (n * L)) :=
  Finset.univ.filter fun b => TorusLumps.parentBlock L b.1 ∈ A ∧ BlockAverages.IsAxialTreeBond
    (F := TorusLumps.stepBlockFrame L n) (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame L n) 0 b.1, b.2)
def _root_.YangMills.Construction.StepSettings.ChartSetting.glueOver (s : ChartSetting R n)
    (A : Finset (TorusSite n)) (W : TorusField (n * R.params.side)) : TorusField (n * R.params.side) :=
  fun x i => if (x, i) ∈ s.free ∨ (x, i) ∈ axialTreeBonds R.params.side A then W x i else s.fine x i
structure _root_.YangMills.Construction.StepSettings.ChartSetting.IsChartCover (s : ChartSetting R n)
    (A : Finset (TorusSite n)) : Prop where
  subset_chart : s.free ⊆ StepCosts.chartBonds R.params.side n
  mem_of_touching : ∀ b ∈ StepCosts.chartBonds R.params.side n, TorusLumps.parentBlock R.params.side b.1 ∈ A ∨
      TorusLumps.parentBlock R.params.side (b.1 + unitStep (n * R.params.side) b.2) ∈ A → b ∈ s.free
def _root_.YangMills.Construction.StepSettings.ChartSetting.bondCutoff (s : ChartSetting R n)
    (W : TorusField (n * R.params.side)) (b : TorusBond (n * R.params.side)) : ℝ :=
  cutoffFactor R.ballRadius R.barrierFn
    ‖((StepCosts.chartCoord R.params s.coarse W b : BlockAverages.imaginaryQuaternions) : ℍ[ℝ]) -
      ((s.frame b : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖
def IsBlockGauge (L : ℕ) [NeZero L] (A : Finset (TorusSite n)) (g : TorusSite (n * L) →
    BlockAverages.UnitQuaternion) : Prop := (∀ x, TorusLumps.parentBlock L x ∉ A → g x = 1) ∧
    ∀ x, BlockAverages.cellOffset (F := TorusLumps.stepBlockFrame L n)
    (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame L n) 0 x) = 0 → g x = 1
def HaarInChartCoordinates : Prop := ∀ R : StepSetup, Odd R.params.side → IsCutoff R.ballRadius R.barrierFn →
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (s : ChartSetting R n) (A : Finset (TorusSite n)), s.IsChartCover A →
      ∀ H : TorusField (n * R.params.side) → ENNReal, Measurable H →
        (∀ g, IsBlockGauge R.params.side A g → ∀ W, H (gaugeTransform g W) = H W) →
        ∫⁻ W, H (s.glueOver A W) * ∏ b : s.free, ENNReal.ofReal (s.bondCutoff (s.glueOver A W) b)
            ∂fieldHaar (n * R.params.side) =
          ∫⁻ η, H (s.field η) * ENNReal.ofReal (s.cutoffProduct η * s.haarJacobian η)
end ClusterExpansionOfAStep
end YangMills.Construction
end
