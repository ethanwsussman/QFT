import Mathlib

namespace YangMills.Construction.LatticeCohomology
def FlatConnectionIsPureGauge : Prop := ∀ (G : Type) [Group G] (U : (Fin 4 → ℤ) → Fin 4 → G),
    (∀ x μ ν, μ < ν → U x μ * U (x + Pi.single μ 1) ν = U x ν * U (x + Pi.single ν 1) μ) →
    ∃ g : (Fin 4 → ℤ) → G, ∀ x i, U x i = g x * (g (x + Pi.single i 1))⁻¹

/-- A flat connection lifts coordinate translations to commuting permutations. -/
theorem flatConnection_isPureGauge : FlatConnectionIsPureGauge := fun G _ U hU => by
  let e (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
  let T (i : Fin 4) : Equiv.Perm ((Fin 4 → ℤ) × G) :=
    { toFun := fun p => (p.1 + e i, p.2 * U p.1 i)
      invFun := fun p => (p.1 - e i, p.2 * (U (p.1 - e i) i)⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have commute (i j : Fin 4) (h : i ≠ j) : Commute (T i) (T j) := by
    apply Equiv.ext; rintro ⟨x,g⟩
    have square : U x j * U (x + e j) i = U x i * U (x + e i) j :=
      (lt_or_gt_of_ne h).elim (fun hij => (hU x i j hij).symm) (hU x j i)
    exact Prod.ext (add_right_comm x _ _) (by
      change g * U x j * U (x + e j) i = g * U x i * U (x + e i) j
      rw [mul_assoc, square, mul_assoc])
  have pairs (s : Finset (Fin 4)) (x : Fin 4 → ℤ) : (s : Set (Fin 4)).Pairwise
    (Function.onFun Commute fun i => T i ^ x i) := fun i _ j _ h => (commute i j h).zpow_zpow _ _
  let path (s : Finset (Fin 4)) (x : Fin 4 → ℤ) := s.noncommProd (fun i => T i ^ x i) (pairs s x)
  have shift (i : Fin 4) (p : (Fin 4 → ℤ) × G) (k : ℤ) : ((T i ^ k) p).1 = p.1 + Pi.single i k := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, (Commute.zpow_self _ _).eq, Equiv.Perm.mul_apply]
      change ((T i ^ (n : ℤ)) p).1 + e i = _; rw [ih, Pi.single_add, add_assoc]
    | pred n ih =>
      rw [zpow_sub, zpow_one, ((Commute.zpow_self _ _).inv_right).eq, Equiv.Perm.mul_apply]
      change ((T i ^ (-(n : ℤ))) p).1 - e i = _; rw [ih, Pi.single_sub, add_sub_assoc]
  have fst (x : Fin 4 → ℤ) (s : Finset (Fin 4)) : (path s x (0, 1)).1 = ∑ i ∈ s, Pi.single i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [path, Finset.noncommProd_empty]
    | @insert i s hi ih =>
      unfold path at ih ⊢
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Equiv.Perm.mul_apply,
        shift, ih, Finset.sum_insert hi, add_comm]
  let P (x : Fin 4 → ℤ) := path Finset.univ x (0, 1)
  have vertex (x) : (P x).1 = x := (fst x _).trans (Finset.univ_sum_single x)
  refine ⟨fun x => (P x).2⁻¹, fun x i => ?_⟩
  have step : P (x + e i) = T i (P x) := by
    have split (z : Fin 4 → ℤ) : P z = (T i ^ z i) (path (Finset.univ.erase i) z (0, 1)) := by
      exact congrArg (fun p : Equiv.Perm ((Fin 4 → ℤ) × G) => p (0, 1))
        (Finset.mul_noncommProd_erase _ (Finset.mem_univ i) _ (pairs _ z) (pairs _ z)).symm
    have rest : path (Finset.univ.erase i) (x + e i) = path (Finset.univ.erase i) x := by
      exact Finset.noncommProd_congr rfl (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1]) _
    rw [split, rest, split x]
    simp only [e, Pi.add_apply, Pi.single_eq_same, add_comm (x i), zpow_add, zpow_one, Equiv.Perm.mul_apply]
  change U x i = (P x).2⁻¹ * (P (x + e i)).2⁻¹⁻¹; rw [step, inv_inv]
  change U x i = (P x).2⁻¹ * ((P x).2 * U (P x).1 i); rw [vertex, inv_mul_cancel_left]
end YangMills.Construction.LatticeCohomology

namespace YangMills.Construction.AbelianSecondOrder
abbrev Offset : Type := Fin 4 → ℤ
noncomputable def latticeStep (i : Fin 4) : Offset := Pi.single i 1
end YangMills.Construction.AbelianSecondOrder
