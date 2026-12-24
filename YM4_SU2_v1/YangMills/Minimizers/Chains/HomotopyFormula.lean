import YangMills.Minimizers.Chains.LevelsAndFields
noncomputable section
namespace YangMills.Construction.LatticeFractionalIntegration
abbrev Lattice4 : Type := Fin 4 → ℤ
def supNorm (v : Lattice4) : ℕ := Finset.univ.sup fun i => (v i).natAbs
def cubicKernel (v : Lattice4) : ℝ := 1 / ((max 1 (supNorm v) : ℕ) : ℝ) ^ 3
/-- Sites, bonds and oriented plaquettes all have at most sixteen labels
over a lattice site. Count them directly in the potential inequality. -/
def BoundedMultiplicity {α : Type} (D : Finset α) (q : α → Lattice4) : Prop :=
  ∃ S : Finset Lattice4, ∀ f : Lattice4 → ℝ, (∀ x, 0 ≤ f x) → ∑ y ∈ D, f (q y) ≤ 16 * ∑ z ∈ S, f z
def CubicPotentialBound (C : ℝ) : Prop := ∀ {α β : Type} {D : Finset α} {E : Finset β} {u : α → Lattice4}
    {v : β → Lattice4}, BoundedMultiplicity D u → BoundedMultiplicity E v → ∀ g : α → ℝ, (∀ y, 0 ≤ g y) →
    ∑ x ∈ E, (∑ y ∈ D, cubicKernel (v x - u y) * g y) ^ 4 ≤ C * (∑ y ∈ D, g y ^ 2) ^ 2
def hardyLittlewoodSobolevStatement : Prop := ∃ C : ℝ, 0 < C ∧ CubicPotentialBound C
section
open scoped Classical
def basisVector (i : Fin 4) : Lattice4 := Pi.single i 1
section Forms
variable {E : Type*} [AddCommGroup E]
def lineSum (w : Lattice4 → Fin 4 → E) (y : Lattice4) (i : Fin 4) (n : ℤ) : E :=
  ∑ r ∈ Finset.Ico (0 : ℤ) n, w (y + r • basisVector i) i - ∑ r ∈ Finset.Ico n (0 : ℤ), w (y + r • basisVector i) i
def staircasePoint (u v : Lattice4) (s : ℕ) : Lattice4 := fun i => if (i : ℕ) < s then v i else u i
def staircaseSum (w : Lattice4 → Fin 4 → E) (u v : Lattice4) : E :=
  ∑ s : Fin 4, lineSum w (staircasePoint u v s) s (v s - u s)
def plaquetteCurl (w : Lattice4 → Fin 4 → E) (y : Lattice4) (μ ν : Fin 4) : E :=
  w y μ + w (y + basisVector μ) ν - w (y + basisVector ν) μ - w y ν
def latticeDifference (φ : Lattice4 → E) : Lattice4 → Fin 4 → E := fun y i => φ (y + basisVector i) - φ y
end Forms
def cornerCube (l : ℕ) (c : Lattice4) : Finset Lattice4 := Fintype.piFinset fun i => Finset.Ico (c i) (c i + l)
def dyadicDepth (l : ℕ) : ℕ := Nat.clog 2 (81 * l)
/-- Choose only the endpoint at random. Each stage rounds the displacement
toward it using a dyadic divisor, which is one at the last stage. -/
def dyadicPathPoint (K : ℕ) (x ω : Lattice4) : ℕ → Lattice4
  | 0 => x
  | m + 1 => fun i => x i + (ω i - x i) / 2 ^ (K - m)
section Means
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dyadicPathSum (K : ℕ) (w : Lattice4 → Fin 4 → E) (x ω : Lattice4) : E :=
  ∑ m ∈ Finset.range (K + 1), staircaseSum w (dyadicPathPoint K x ω m) (dyadicPathPoint K x ω (m + 1))
def randomPathMean (l : ℕ) (c : Lattice4) (w : Lattice4 → Fin 4 → E) (x : Lattice4) : E :=
  (1 / ((cornerCube l c).card : ℝ)) • ∑ ω ∈ cornerCube l c, dyadicPathSum (dyadicDepth l) w x ω
def endpointMean (l : ℕ) (c : Lattice4) (φ : Lattice4 → E) : E :=
  (1 / ((cornerCube l c).card : ℝ)) • ∑ ω ∈ cornerCube l c, φ ω
end Means
def IsFilledToward (l : ℕ) (c : Lattice4) (P : Finset Lattice4) : Prop :=
  (∀ q ∈ cornerCube l c, q ∈ P) ∧ (∀ x ∈ P, ∀ i, |x i - c i| ≤ 40 * (l : ℤ)) ∧
    ∀ x ∈ P, ∀ q ∈ cornerCube l c, ∀ y : Lattice4, (∀ i, min (x i) (q i) ≤ y i ∧ y i ≤ max (x i) (q i)) → y ∈ P
theorem isFilledToward_of_upperCorners (l : ℕ) (c : ℤ) (lo : Lattice4) (hi : ℤ) (A : Finset Lattice4)
    (hne : A.Nonempty) (hA : ∀ a ∈ A, ∀ i, a i ≤ c) (hl : ∀ i, lo i ≤ c) (hu : c + (l : ℤ) - 1 ≤ hi)
    (hmin : ∀ i, c - 40 * (l : ℤ) ≤ lo i) (hmax : hi ≤ c + 40 * (l : ℤ)) : IsFilledToward l
    (fun _ => c) ((Fintype.piFinset fun i => Finset.Icc (lo i) hi).filter fun x => ∃ a ∈ A, ∀ i, a i ≤ x i) := by
  have hqcoord {q : Lattice4} (hq : q ∈ cornerCube l (fun _ => c)) (i : Fin 4) : c ≤ q i ∧ q i ≤ hi := by
    have h : c ≤ q i ∧ q i < c + (l : ℤ) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq i)
    exact ⟨h.1, by omega⟩
  refine ⟨fun q hq => ?_, fun x hx i => ?_, fun x hx q hq y hy => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hl i).trans (hqcoord hq i).1, (hqcoord hq i).2⟩,
      a, ha, fun i => (hA a ha i).trans (hqcoord hq i).1⟩
  · obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i)
    change |x i - c| ≤ 40 * (l : ℤ)
    have := hmin i; rw [abs_le]
    constructor <;> omega
  · obtain ⟨hb, a, ha, hax⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, a, ha, fun i => ?_⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)
      exact Finset.mem_Icc.mpr ⟨(le_min hlo ((hl i).trans (hqcoord hq i).1)).trans (hy i).1,
        (hy i).2.trans (max_le hhi (hqcoord hq i).2)⟩
    · exact (le_min (hax i) ((hA a ha i).trans (hqcoord hq i).1)).trans (hy i).1
def bondsOf (P : Finset Lattice4) : Finset (Lattice4 × Fin 4) :=
  (P ×ˢ Finset.univ).filter fun b => b.1 + basisVector b.2 ∈ P
def orientedPlaquettesOf (P : Finset Lattice4) : Finset (Lattice4 × Fin 4 × Fin 4) :=
  (P ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p => p.2.1 ≠ p.2.2 ∧ p.1 + basisVector p.2.1 ∈
    P ∧ p.1 + basisVector p.2.2 ∈ P ∧ p.1 + basisVector p.2.1 + basisVector p.2.2 ∈ P
end

def clippedRadius (N : ℕ) (p x : Lattice4) : ℕ := min N (max 1 (supNorm (x - p)))
def radialPowerWeight (N : ℕ) (p : Lattice4) (θ : ℝ) (x : Lattice4) : ℝ := ((clippedRadius N p x : ℝ) / N) ^ (-θ)
/-- The radial weight may be multiplied by any factor whose oscillation
between input and output is bounded by A. -/
def PowerWeightKernelBound (R : ℕ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (p : Lattice4) (θ : ℝ) (D E : Finset Lattice4) (w f : Lattice4 → ℝ) (A : ℝ),
    1 ≤ N → |θ| ≤ 1 / 8 → 0 < A → (∀ x ∈ E, ∀ y ∈ D, supNorm (x - y) ≤ R * N) →
    (∀ x ∈ E, ∀ y ∈ D, |w x| * radialPowerWeight N p θ y ≤ A * radialPowerWeight N p θ x * |w y|) →
    let T x := ∑ y ∈ D, cubicKernel (x - y) * f y
    (∑ x ∈ E, |w x * T x| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) +
      (∑ x ∈ E, |w x / (clippedRadius N p x : ℝ) * T x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      2 * (A * C) * (∑ y ∈ D, |w y * f y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
def powerWeightKernelStatement : Prop := ∀ R : ℕ, ∃ C : ℝ, 0 < C ∧ PowerWeightKernelBound R C

open scoped Quaternion
def latticePlaquette (A : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) (y : Lattice4) (μ ν : Fin 4) :
    BlockAverages.UnitQuaternion := A y μ * A (y + basisVector μ) ν * (A (y + basisVector ν) μ)⁻¹ * (A y ν)⁻¹
def latticeGaugeTransform (g : Lattice4 → BlockAverages.UnitQuaternion)
    (A : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion :=
  fun y i => g y * A y i * (g (y + basisVector i))⁻¹
def quarticGaugeStatement : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (T : ℤ) (r m : ℕ) (S P : Finset Lattice4)
    (A : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) (ε : ℝ), 1 ≤ r → m ≤ 40 * r →
    S.Nonempty → (∀ a ∈ S, ∀ i, T - m ≤ a i ∧ a i ≤ T + 1 - r) →
    (∀ x, x ∈ P ↔ (∀ i, x i ≤ T) ∧ ∃ a ∈ S, ∀ i, a i ≤ x i) → 0 ≤ ε → ε ≤ c → ∑ p ∈ orientedPlaquettesOf P,
      ‖((latticePlaquette A p.1 p.2.1 p.2.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 2 ≤ ε ^ 2 →
    ∃ g : Lattice4 → BlockAverages.UnitQuaternion, ∑ b ∈ bondsOf P,
      ‖((latticeGaugeTransform g A b.1 b.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 4 ≤ (C * ε) ^ 4
end YangMills.Construction.LatticeFractionalIntegration

namespace YangMills.Construction.LatticeFractionalIntegration.StaircaseHomotopy
/-- On the integer line, a chosen value at the origin fixes a discrete primitive. -/
theorem eq_of_successive_sub_eq {A : Type*} [AddCommGroup A] (f g : ℤ → A)
    (h0 : f 0 = g 0) (hs : ∀ n, f (n + 1) - f n = g (n + 1) - g n) (n : ℤ) : f n = g n := by
  have step k : f (k + 1) - g (k + 1) = f k - g k := by rw [sub_eq_iff_eq_add.mp (hs k)]; abel
  apply sub_eq_zero.mp
  induction n using Int.induction_on with
  | zero => rw [h0, sub_self]
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← step, sub_add_cancel, ih]

section Lines
variable {E : Type*} [AddCommGroup E]
variable (w : Lattice4 → Fin 4 → E) (y : Lattice4) (i : Fin 4)
theorem lineSum_zero : lineSum w y i 0 = 0 := by simp [lineSum]
theorem lineSum_add_one (n : ℤ) : lineSum w y i (n + 1) = lineSum w y i n + w (y + n • basisVector i) i := by
  unfold lineSum; rcases le_or_gt 0 n with hn | hn
  · rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert (by simp),
      Finset.Ico_eq_empty_of_le (by omega : n ≥ 0),
      Finset.Ico_eq_empty_of_le (by omega : n + 1 ≥ 0)]
    simp [add_comm]
  · rw [← Finset.insert_Ico_add_one_left_eq_Ico hn, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le hn.le,
      Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ 0)]
    simp only [Finset.sum_empty]; abel
theorem lineSum_add (n m : ℤ) : lineSum w y i (n + m) = lineSum w y i n + lineSum w (y + n • basisVector i) i m := by
  refine eq_of_successive_sub_eq (fun t => lineSum w y i (n + t))
    (fun t => lineSum w y i n + lineSum w (y + n • basisVector i) i t) (by simp [lineSum_zero]) ?_ m
  intro t
  rw [← add_assoc, lineSum_add_one, lineSum_add_one w (y + n • basisVector i), add_smul, ← add_assoc y]; abel
theorem lineSum_one : lineSum w y i 1 = w y i := by simpa [lineSum_zero] using (lineSum_add_one w y i 0)
theorem lineSum_latticeDifference (φ : Lattice4 → E) (n : ℤ) :
    lineSum (latticeDifference φ) y i n = φ (y + n • basisVector i) - φ y := by
  refine eq_of_successive_sub_eq (lineSum (latticeDifference φ) y i)
    (fun t => φ (y + t • basisVector i) - φ y) (by simp [lineSum_zero]) ?_ n
  intro t; rw [lineSum_add_one, latticeDifference, add_smul, one_smul, ← add_assoc y]; abel
theorem plaquetteCurl_strip (k s : Fin 4) (n : ℤ) : w y k + lineSum w (y + basisVector k) s n -
    lineSum w y s n - w (y + n • basisVector s) k = - lineSum (fun z _ => plaquetteCurl w z s k) y s n := by
  refine eq_of_successive_sub_eq
    (fun t => w y k + lineSum w (y + basisVector k) s t - lineSum w y s t - w (y + t • basisVector s) k)
    (fun t => - lineSum (fun z _ => plaquetteCurl w z s k) y s t) (by simp [lineSum_zero]) ?_ n
  intro t
  rw [lineSum_add_one, lineSum_add_one, lineSum_add_one, plaquetteCurl, add_smul, one_smul,
    ← add_assoc y, add_right_comm y (basisVector k)]
  abel
theorem lineSum_segment_ends (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) (k : Fin 4) (n : ℤ) : ε • w y k +
    lineSum w (y + ε • basisVector k) k (n + ε' - ε) - lineSum w y k n - ε' • w (y + n • basisVector k) k = 0 := by
  have small (z : Lattice4) (e : ℤ) (he : e = 0 ∨ e = 1) : lineSum w z k e = e • w z k := by
    rcases he with rfl | rfl <;> simp [lineSum_zero, lineSum_one]
  rw [← small _ _ h, ← small _ _ h', ← lineSum_add, add_sub_cancel, lineSum_add w y k n]; abel
end Lines
-- Stairs
theorem basisVector_apply (s i : Fin 4) : basisVector s i = if i = s then 1 else 0 := by
  simp [basisVector, Pi.single_apply]
theorem staircasePoint_zero (u v : Lattice4) : staircasePoint u v 0 = u := funext fun i => by simp [staircasePoint]
theorem staircasePoint_four (u v : Lattice4) : staircasePoint u v 4 = v := funext fun i => by
  simp [staircasePoint, i.isLt]
theorem staircasePoint_succ (u v : Lattice4) (s : Fin 4) :
    staircasePoint u v ((s : ℕ) + 1) = staircasePoint u v s + (v s - u s) • basisVector s := funext fun i => by
  simp only [staircasePoint, Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul]
  open Classical in rcases Decidable.em (i = s) with rfl | h
  · simp
  · have hne : (i : ℕ) ≠ s := fun e => h (Fin.ext e)
    simp only [h, if_false, mul_zero, add_zero, show (i : ℕ) < s.val + 1 ↔ i.val < s.val by omega]
def stageOffset (k : Fin 4) (ε ε' : ℤ) (s : ℕ) : ℤ := if s ≤ k then ε else ε'
theorem stageOffset_mem (k : Fin 4) (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1)
    (s : ℕ) : stageOffset k ε ε' s = 0 ∨ stageOffset k ε ε' s = 1 := by
  unfold stageOffset; split_ifs
  · exact h
  · exact h'
theorem staircasePoint_add_basisVector (u v : Lattice4) (ε ε' : ℤ) (k : Fin 4) (s : ℕ) :
    staircasePoint (u + ε • basisVector k) (v + ε' • basisVector k) s =
      staircasePoint u v s + stageOffset k ε ε' s • basisVector k := funext fun i => by
  simp only [staircasePoint, stageOffset, Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul]
  if h : i = k then ?pos else simp only [h, if_false, mul_zero, add_zero]
  · subst h; simp only [if_true, mul_one, ← not_lt, ite_not]
    split_ifs <;> rfl
variable {E : Type*} [AddCommGroup E]
variable (w : Lattice4 → Fin 4 → E)
theorem staircaseSum_strip (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) (k : Fin 4) (u v : Lattice4) :
    ε • w u k + staircaseSum w (u + ε • basisVector k) (v + ε' • basisVector k) - staircaseSum w u v - ε' • w v k =
      ∑ s : Fin 4, if s = k then 0 else
        - stageOffset k ε ε' s • lineSum (fun z _ => plaquetteCurl w z s k) (staircasePoint u v s) s (v s - u s) := by
  set S : ℕ → E := fun s => stageOffset k ε ε' s • w (staircasePoint u v s) k with hS
  have A (s : Fin 4) : S s + lineSum w
        (staircasePoint (u + ε • basisVector k) (v + ε' • basisVector k) s) s
        ((v + ε' • basisVector k) s - (u + ε • basisVector k) s) - lineSum w (staircasePoint u v s) s (v s - u s) -
        S ((s : ℕ) + 1) = if s = k then 0 else
        - stageOffset k ε ε' s • lineSum (fun z _ => plaquetteCurl w z s k) (staircasePoint u v s) s (v s - u s) := by
    simp only [hS]; rw [staircasePoint_add_basisVector, staircasePoint_succ]
    rcases (open Classical in Decidable.em (s = k)) with rfl | hs
    · have e3 : (v + ε' • basisVector s) s - (u + ε • basisVector s) s = (v s - u s) + ε' - ε := by
        simp only [Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul, if_true]; ring
      rw [e3]; simpa [stageOffset] using lineSum_segment_ends w (staircasePoint u v s) ε ε' h h' s (v s - u s)
    · have hne : (s : ℕ) ≠ k := fun e => hs (Fin.ext e)
      have e2 : stageOffset k ε ε' ((s : ℕ) + 1) = stageOffset k ε ε' s := by
        simp only [stageOffset, show s.val + 1 ≤ k.val ↔ s.val ≤ k.val by omega]
      rw [e2, if_neg hs]
      simp only [Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul, if_neg hs, mul_zero, add_zero]
      rcases stageOffset_mem k ε ε' h h' s with hc | hc
      · simp [hc]
      · simpa only [hc, one_smul, neg_smul] using plaquetteCurl_strip w (staircasePoint u v s) k s (v s - u s)
  have e0 : S 0 = ε • w u k := by simp [hS, staircasePoint_zero, stageOffset]
  have e4 : S 4 = ε' • w v k := by simp [hS, staircasePoint_four, stageOffset, not_le.mpr k.isLt]
  rw [← e0, ← e4, ← Finset.sum_congr rfl fun s _ => A s]
  have ht := Finset.sum_range_sub' S 4; rw [← Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib] at ht
  simp only [staircaseSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sub_eq_iff_eq_add.mp ht]; abel
theorem staircaseSum_latticeDifference (φ : Lattice4 → E) (u v : Lattice4) :
    staircaseSum (latticeDifference φ) u v = φ v - φ u := by
  have ht := Finset.sum_range_sub (fun s => φ (staircasePoint u v s)) 4
  rw [← Fin.sum_univ_eq_sum_range, staircasePoint_zero, staircasePoint_four] at ht
  simpa only [staircaseSum, lineSum_latticeDifference, ← staircasePoint_succ] using ht
end YangMills.Construction.LatticeFractionalIntegration.StaircaseHomotopy
end
