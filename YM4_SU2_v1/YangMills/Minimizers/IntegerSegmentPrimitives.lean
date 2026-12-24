import YangMills.Minimizers.Chains.HomotopyFormula


namespace YangMills.Construction.AbelianSecondOrder

variable {A : Type*} [AddCommGroup A]

def primitive (f : ℤ → A) : ℤ → A
  | Int.ofNat m => ∑ s ∈ Finset.range m, f s
  | Int.negSucc m => - ∑ s ∈ Finset.range (m + 1), f (-(s : ℤ) - 1)
theorem primitive_succ (f : ℤ → A) (a : ℤ) : primitive f (a + 1) = primitive f a + f a := by
  cases a with
  | ofNat m => show primitive f (Int.ofNat (m + 1)) = _; simp [primitive, Finset.sum_range_succ]
  | negSucc m =>
    cases m with
    | zero => rw [(rfl : Int.negSucc 0 + 1 = Int.ofNat 0)]; simp [primitive]
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]; simp only [primitive]
      rw [Finset.sum_range_succ _ (k + 1), show -((k + 1 : ℕ) : ℤ) - 1 = Int.negSucc (k + 1) by omega]; abel
theorem primitive_zero (f : ℤ → A) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_pred (f : ℤ → A) (t : ℤ) : primitive f (t - 1) = primitive f t - f (t - 1) := by
  have h := primitive_succ f (t - 1)
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

theorem primitive_telescope (f : ℤ → A) (t : ℤ) : primitive (fun s => f (s + 1) - f s) t = f t - f 0 := by
  induction t using Int.induction_on with
  | zero => simp [primitive_zero]
  | succ i ih => rw [primitive_succ, ih]; abel
  | pred i ih => rw [primitive_pred, ih]; simp only [sub_add_cancel]; abel

end YangMills.Construction.AbelianSecondOrder

noncomputable section
namespace YangMills.Construction.AxialIntegration

open LatticeFractionalIntegration StaircaseHomotopy AbelianSecondOrder

/- Integrate along the axes in increasing order. Subtracting the resulting gradient
leaves just the curl on the coordinate strips crossed by the bond. -/
def stepStart (m : ℤ) (s : ℕ) : ℤ := if 0 ≤ m then (s : ℤ) else -((s : ℤ) + 1)
abbrev segmentSum := @AbelianSecondOrder.primitive ℝ _
theorem segmentSum_telescope (f : ℤ → ℝ) (m : ℤ) : segmentSum (fun j => f (j + 1) - f j) m = f m - f 0 :=
  primitive_telescope f m
theorem segmentSum_const (c : ℝ) (m : ℤ) : segmentSum (fun _ => c) m = (m : ℝ) * c := by
  cases m <;> simp [segmentSum, primitive, nsmul_eq_mul, Int.cast_negSucc]; ring
theorem segmentSum_sub (g h : ℤ → ℝ) (m : ℤ) : segmentSum (fun j => g j - h j) m = segmentSum g m - segmentSum h m := by
  cases m <;> simp [segmentSum, primitive, Finset.sum_sub_distrib] <;> abel
theorem abs_segmentSum_le (g : ℤ → ℝ) (m : ℤ) :
    |segmentSum g m| ≤ ∑ s ∈ Finset.range m.natAbs, |g (stepStart m s)| := by
  cases m with
  | ofNat n =>
    simp only [segmentSum, primitive, stepStart, Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natCast_nonneg, if_true]
    exact Finset.abs_sum_le_sum_abs _ _
  | negSucc n =>
    simp only [segmentSum, primitive, stepStart, if_neg (not_le.mpr (Int.negSucc_lt_zero n)),
      Int.natAbs_negSucc, abs_neg, sub_eq_add_neg, neg_add]
    exact Finset.abs_sum_le_sum_abs _ _
def axisVec (k : Fin 4) (j : ℤ) : Fin 4 → ℤ := Pi.single k j
theorem axisVec_zero (k : Fin 4) : axisVec k 0 = 0 := by simp [axisVec]
theorem axisVec_add (k : Fin 4) (j j' : ℤ) : axisVec k j + axisVec k j' = axisVec k (j + j') := by
  simp only [axisVec, Pi.single_add]
def leadingCoords (o : Fin 4 → ℤ) (k : ℕ) : Fin 4 → ℤ := fun j => if j.val < k then o j else 0
theorem leadingCoords_succ (o : Fin 4 → ℤ) (k : Fin 4) :
    leadingCoords o (k.val + 1) = leadingCoords o k.val + axisVec k (o k) := funext fun j => by
  by_cases h : j = k
  · subst j; simp [leadingCoords, axisVec]
  · have hne : j.val ≠ k.val := mt Fin.ext h
    simp [leadingCoords, axisVec, h, show j.val < k.val + 1 ↔ j.val < k.val by omega]
theorem leadingCoords_four (o : Fin 4 → ℤ) : leadingCoords o 4 = o := funext fun j => by
  simp [leadingCoords, j.isLt]
def latticePathSum (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ) : ℝ :=
  ∑ k : Fin 4, segmentSum (fun j => A (leadingCoords o k.val + axisVec k j) k) (o k)
def latticeCurl (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (v : Fin 4 → ℤ) (μ ν : Fin 4) : ℝ :=
  A v μ + A (v + axisVec μ 1) ν - A (v + axisVec ν 1) μ - A v ν
private theorem lineSum_eq_segmentSum (A : Lattice4 → Fin 4 → ℝ) (y : Lattice4) (i : Fin 4) (n : ℤ) :
    lineSum A y i n = segmentSum (fun j => A (y + axisVec i j) i) n := by
  refine eq_of_successive_sub_eq (lineSum A y i) (segmentSum fun j => A (y + axisVec i j) i)
    (by rw [lineSum_zero, segmentSum, primitive_zero]) ?_ n
  intro t
  have e : t • basisVector i = axisVec i t := funext fun j => by simp [basisVector, axisVec, Pi.single_apply]
  unfold segmentSum; rw [lineSum_add_one, primitive_succ, e, add_sub_cancel_left, add_sub_cancel_left]

theorem latticePathSum_eq_staircaseSum (A : Lattice4 → Fin 4 → ℝ) (o : Lattice4) :
    latticePathSum A o = staircaseSum A 0 o := by
  simp only [staircaseSum, lineSum_eq_segmentSum, Pi.zero_apply, sub_zero]; rfl

theorem bond_add_latticePathSum_sub (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ) (i : Fin 4) :
    A o i + latticePathSum A o - latticePathSum A (o + axisVec i 1) =
      ∑ k : Fin 4, if i < k then
        segmentSum (fun j => latticeCurl A (leadingCoords o k.val + axisVec k j) k i) (o k) else 0 := by
  have h := staircaseSum_strip A 0 1 (Or.inl rfl) (Or.inr rfl) i 0 o
  simp only [zero_smul, one_smul, zero_add, add_zero, Pi.zero_apply, sub_zero] at h
  rw [latticePathSum_eq_staircaseSum, latticePathSum_eq_staircaseSum,
    show axisVec i 1 = basisVector i from rfl,
    show A o i + staircaseSum A 0 o - staircaseSum A 0 (o + basisVector i) =
      -(staircaseSum A 0 (o + basisVector i) - staircaseSum A 0 o - A o i) by ring,
    h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; by_cases hik : i < k
  · simp only [if_neg (ne_of_gt hik), stageOffset, if_neg (not_le.mpr (show i.val < k.val from hik)),
      neg_smul, one_smul, neg_neg, if_pos hik, lineSum_eq_segmentSum]
    rfl
  · simp [hik, stageOffset, show k.val ≤ i.val from le_of_not_gt hik]
def stripSite (o : Fin 4 → ℤ) (k : Fin 4) (s : ℕ) : Fin 4 → ℤ := leadingCoords o k.val + axisVec k (stepStart (o k) s)
theorem abs_stepStart_le (m : ℤ) (s : ℕ) (hs : s < m.natAbs) : |stepStart m s| ≤ |m| := by
  rw [abs_le, ← Int.natCast_natAbs]; unfold stepStart
  split <;> omega
theorem abs_stripSite_le (o : Fin 4 → ℤ) (k : Fin 4) (s : ℕ) (hs : s < (o k).natAbs) (D : ℕ)
    (hD : ∀ l, |o l| ≤ D) (l : Fin 4) : |stripSite o k s l| ≤ D := by
  unfold stripSite; rcases (open Classical in Decidable.em (l = k)) with rfl | hl
  · simp only [Pi.add_apply, leadingCoords, lt_self_iff_false, if_false, zero_add, axisVec, Pi.single_eq_same]
    exact (abs_stepStart_le _ _ hs).trans (hD _)
  · simp only [Pi.add_apply, axisVec, Pi.single_apply, hl, if_false, add_zero, leadingCoords]
    split_ifs
    · exact hD l
    · simp

/-- Each of the four coordinate segments visits at most `D` bonds. -/
theorem abs_latticePathSum_le (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ)
    {D : ℕ} {M : ℝ} (hM : 0 ≤ M) (ho : ∀ i, (o i).natAbs ≤ D)
    (hb : ∀ k s, s < (o k).natAbs → |A (stripSite o k s) k| ≤ M) : |latticePathSum A o| ≤ 4 * D * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _k : Fin 4, (D : ℝ) * M) (Finset.sum_le_sum fun k _ => ?_) (by simp; exact le_of_eq (by ring))
  refine (abs_segmentSum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun s hs => hb k s (Finset.mem_range.mp hs)).trans ?_
  simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho k) : ((o k).natAbs : ℝ) ≤ D) hM

end YangMills.Construction.AxialIntegration
end
