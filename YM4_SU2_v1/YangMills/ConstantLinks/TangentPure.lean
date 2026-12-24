import YangMills.ConstantLinks.BlochCells
import YangMills.ConstantLinks.TangentVolume

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
open Tower Matrices PeriodicLattice Quiet.Orbit GaugeChangeHessian TheStatementsProvedTogether
local notation "M" => ComplexMatrix2
variable {L n k : ℕ} {r : ℝ}

abbrev flatH (a : ℝ) (u v : LevelForms L n k) :=
  RunningCouplingSlope.leftSecondDeriv (chainAction a) (unitPoint L n k) u v

def boundaryCount (L n k : ℕ) := (Nat.card (PositiveEdge L n k k) : ℝ)

/-! Splitting the flat Hessian separates the noise mass from the fine variation. -/
def fineMass (u : LevelForms L n k) := (edgeFormPairing (u.1 : Edge L n k 0 → M) u.1).re

def noiseMass (u : LevelForms L n k) := levelPairing (formValues u) (formValues u) - fineMass u

theorem flat_decompose (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (a : ℝ) (u : LevelForms L n k) :
    flatH a u u = Tower.leftSecondDeriv (plaquetteAction L n k) (fun _ => 1) u.1 u.1 + a * noiseMass u := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  have hh := (quiet_derivatives (U := fun _ => 1) (unit_compact hL hn k) a u).2
  change RunningCouplingSlope.leftSecondDeriv (chainAction a) (quietPoint (fun _ => 1)) u u = _
  rw [hh,noiseMass,levelPairing,fineMass]; simp only [formValues,add_sub_cancel_left]; congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  let : Fintype (PositiveEdge L n k (i+1)) := Fintype.ofFinite _
  simp only [edgeFormPairing,traceFinsumPairing,restrictToPositiveEdges,finsum_eq_sum_of_fintype, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hv : meanIterate (fun _ : Edge L n k 0 => (1:M)) i = fun _ => 1 :=
    normalized_mean_deriv_at_one.level hL hn i i.isLt.le
  rw [hv,((normalized_mean_deriv_at_one L hL n k i hn i.isLt c.1 c.2).2.1),Complex.one_re,one_mul]

theorem edge_mass_eq {j : ℕ} [Fintype (PositiveEdge L n k j)] (u : edgeFormSpace L n k j) :
    (edgeFormPairing (u : Edge L n k j → M) u).re = ∑ e : PositiveEdge L n k j, ‖u.1 e.1‖^2 := by
  simp only [edgeFormPairing,traceFinsumPairing,restrictToPositiveEdges, finsum_eq_sum_of_fintype,Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ComplexMatrix2.mul_self_eq_norm_sq_smul _ (u.2.1 e.1 e.2),← Complex.ofReal_pow]
  simp [ComplexMatrix2.operatorNorm,ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace, Complex.mul_re]
  ring_nf; rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem boundary_mass_bound [NeZero L] (β : edgeFormSpace L n k k) (h : linkBound (β : Edge L n k k → M) r) :
    (edgeFormPairing (β : Edge L n k k → M) β).re ≤ boundaryCount L n k * r^2 := by
  let : Fintype (PositiveEdge L n k k) := Fintype.ofFinite _
  rw [edge_mass_eq,boundaryCount,Nat.card_eq_fintype_card,← nsmul_eq_mul, ← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  obtain ⟨μ,hμ⟩ := c.2; have he : c.1 = Bond.forwardFrom c.1.source μ := Bond.ext rfl (sub_eq_iff_eq_add'.mp hμ)
  exact (congrArg (fun b => ‖β.1 b‖) he).trans_le (h _ _)

theorem edge_mass_nonneg [NeZero L] {j : ℕ} (u : edgeFormSpace L n k j) :
    0 ≤ (edgeFormPairing (u : Edge L n k j → M) u).re := by
  let : Fintype (PositiveEdge L n k j) := Fintype.ofFinite _
  rw [edge_mass_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem noise_mass_nonneg [NeZero L] (u : LevelForms L n k) : 0 ≤ noiseMass u := by
  simp only [noiseMass,levelPairing,fineMass,formValues,add_sub_cancel_left]
  exact Finset.sum_nonneg fun i _ => edge_mass_nonneg (u.2 i)

theorem boundaryCount_pos (L n k : ℕ) [NeZero L] : 0 < boundaryCount L n k := by
  let : Nonempty (PositiveEdge L n k k) := ⟨⟨Bond.forwardFrom 0 0, 0, by simp [Bond.forwardFrom]⟩⟩
  exact Nat.cast_pos.mpr Nat.card_pos

/-! Counting positive bonds over the fine cells normalizes the Wilson test. -/
def faceLoss (L k : ℕ) : ℝ := ((L:ℝ)^k)^4

theorem weight_sq (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (u : LevelForms L n k) :
    Wilson.weight (u.1 : Edge L n k 0 → M) ^2 ≤ faceLoss L k * boundaryCount L n k * fineMass u := by
  classical
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype (Vertex L n k 0) := Fintype.ofFinite _
  let : Fintype (PositiveEdge L n k 0) := Fintype.ofFinite _
  let f (x : Vertex L n k 0) := axisIndex hL (Nat.zero_le k) ((1:Fin 4),x)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd ((axisIndex (n:=n) hL (Nat.zero_le k)).injective h)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image f))
    (f := fun x => ‖u.1.1 x.1‖^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hi.injOn] at hb
  have hm : (Nat.card (PositiveEdge L n k 0) : ℝ) = faceLoss L k * boundaryCount L n k := by
    rw [boundaryCount,← Nat.card_congr (axisIndex (n:=n) hL (Nat.zero_le k)),
      ← Nat.card_congr (axisIndex (n:=n) hL (le_refl k)),
      Nat.card_prod,Nat.card_prod,← Nat.card_congr (cellIndex hL hn k),Nat.card_prod]
    simp [faceLoss,FlatMode.Alias]; ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun x => ‖u.1.1 (f x).1‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one, ← Nat.card_eq_fintype_card] at hc
  rw [Wilson.weight,finsum_eq_sum_of_fintype,fineMass,edge_mass_eq,← hm]
  exact hc.trans (mul_le_mul (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi)) hb
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
end YangMills.Construction.RunningCouplingSlope.Helix
end
