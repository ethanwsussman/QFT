import YangMills.Minimizers.Chains.ChartsOfCellsAndSites
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.GaugeFixing
def partialOffset (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (k : ℕ) : Fin 4 → ℤ :=
  fun m => if ((π.symm m : Fin 4) : ℕ) < k then h m else 0
theorem add_smul_single_apply (o : Fin 4 → ℤ) (c : ℤ) (i m : Fin 4) :
    (o + c • (Pi.single i 1 : Fin 4 → ℤ)) m = o m + if m = i then c else 0 := by
  simp [Pi.single_apply, zsmul_eq_mul, mul_ite]
theorem partialOffset_zero (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : partialOffset h π 0 = 0 := funext fun m => by
  simp [partialOffset]
theorem partialOffset_succ (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (k : Fin 4) :
    partialOffset h π ((k : ℕ) + 1) = partialOffset h π k + h (π k) • Pi.single (π k) 1 := funext fun m => by
  rw [add_smul_single_apply]; simp only [partialOffset]
  open Classical in rcases Decidable.em (m = π k) with rfl | e
  · simp
  · have hne : π.symm m ≠ k := fun h' => e (by rw [← h']; simp)
    have hne' : ((π.symm m : Fin 4) : ℕ) ≠ k := fun h' => hne (Fin.ext h')
    have hs : ((π.symm m : Fin 4) : ℕ) < (k : ℕ) + 1 ↔ ((π.symm m : Fin 4) : ℕ) < k := by omega
    simp only [hs, e, if_false, add_zero]
end YangMills.Construction.GaugeFixing

namespace YangMills.Construction.LatticePaths
open LatticeFractionalIntegration FlatPairing
open BlockAverages hiding stepDisplacement
-- Lengths
theorem natAbs_le_supNorm (u : Lattice4) (μ : Fin 4) : (u μ).natAbs ≤ supNorm u :=
  Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ μ)
theorem supNorm_le_iff (u : Lattice4) (n : ℕ) : supNorm u ≤ n ↔ ∀ μ, (u μ).natAbs ≤ n :=
  ⟨fun hle μ => (natAbs_le_supNorm u μ).trans hle, fun hle => Finset.sup_le fun μ _ => hle μ⟩
theorem supNorm_zero : supNorm (0 : Lattice4) = 0 := by simp [supNorm]
theorem supNorm_neg (u : Lattice4) : supNorm (-u) = supNorm u := by simp [supNorm]
theorem supNorm_add_le (u v : Lattice4) : supNorm (u + v) ≤ supNorm u + supNorm v := by
  rw [supNorm_le_iff]
  exact fun μ => (Int.natAbs_add_le _ _).trans (add_le_add (natAbs_le_supNorm u μ) (natAbs_le_supNorm v μ))
theorem supNorm_basisVector (μ : Fin 4) : supNorm (basisVector μ) = 1 := by
  refine le_antisymm ((supNorm_le_iff _ _).mpr fun ν => ?_) ?_
  · by_cases h : ν = μ <;> simp [basisVector, h]
  · simpa [basisVector] using natAbs_le_supNorm (basisVector μ) μ
theorem supNorm_stepDisplacement (s : PathStep) : supNorm (stepDisplacement s) = 1 := by
  simp only [stepDisplacement, apply_ite supNorm, supNorm_neg, supNorm_basisVector, ite_self]
section Paths
def AllAlong (p : Lattice4 → Prop) : Lattice4 → List PathStep → Prop
  | u, [] => p u
  | u, s :: r => p u ∧ AllAlong p (u + stepDisplacement s) r
def endpoint : Lattice4 → List PathStep → Lattice4
  | u, [] => u
  | u, s :: r => endpoint (u + stepDisplacement s) r
variable {p q : Lattice4 → Prop}
theorem allAlong_head {u : Lattice4} {l : List PathStep} (hp : AllAlong p u l) : p u := by
  cases l with
  | nil => exact hp
  | cons s r => exact hp.1
theorem allAlong_append {u : Lattice4} {l l' : List PathStep} (hp : AllAlong p u l)
    (hp' : AllAlong p (endpoint u l) l') : AllAlong p u (l ++ l') := by
  induction l generalizing u with
  | nil => exact hp'
  | cons s r ih => exact ⟨hp.1, ih hp.2 hp'⟩
theorem endpoint_append (u : Lattice4) (l l' : List PathStep) : endpoint u (l ++ l') = endpoint (endpoint u l) l' := by
  induction l generalizing u with
  | nil => rfl
  | cons s r ih => exact ih _
theorem allAlong_mono (hpq : ∀ v, p v → q v) {u : Lattice4} {l : List PathStep} (hp : AllAlong p u l) :
    AllAlong q u l := by
  induction l generalizing u with
  | nil => exact hpq _ hp
  | cons s r ih => exact ⟨hpq _ hp.1, ih hp.2⟩
theorem endpoint_add (u w : Lattice4) (l : List PathStep) : endpoint (u + w) l = endpoint u l + w := by
  induction l generalizing u with
  | nil => rfl
  | cons s r ih =>
    show endpoint (u + w + stepDisplacement s) r = endpoint (u + stepDisplacement s) r + w
    rw [add_right_comm, ih]
theorem allAlong_add {w u : Lattice4} {l : List PathStep} (hp : AllAlong p u l) :
    AllAlong (fun v => p (v - w)) (u + w) l := by
  induction l generalizing u with
  | nil => simpa [AllAlong] using hp
  | cons s r ih =>
    refine ⟨by simpa using hp.1, ?_⟩; simpa only [add_right_comm] using! ih hp.2
theorem stepDisplacement_flip (s : PathStep) : stepDisplacement (s.1, !s.2) = - stepDisplacement s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [stepDisplacement]
theorem reversePath_cons (s : PathStep) (r : List PathStep) :
    reversePath (s :: r) = reversePath r ++ [(s.1, !s.2)] := by simp [reversePath]
theorem endpoint_reversePath (u : Lattice4) (l : List PathStep) : endpoint (endpoint u l) (reversePath l) = u := by
  induction l generalizing u with
  | nil => rfl
  | cons s r ih =>
    simp only [reversePath_cons, endpoint_append, endpoint, ih, stepDisplacement_flip, add_neg_cancel_right]
theorem allAlong_reversePath {u : Lattice4} {l : List PathStep} (hp : AllAlong p u l) :
    AllAlong p (endpoint u l) (reversePath l) := by
  induction l generalizing u with
  | nil => exact hp
  | cons s r ih =>
    rw [reversePath_cons]; refine allAlong_append (ih hp.2) ?_
    show AllAlong p (endpoint (endpoint (u + stepDisplacement s) r) (reversePath r)) [(s.1, !s.2)]
    rw [endpoint_reversePath]
    refine ⟨allAlong_head hp.2, show p (u + stepDisplacement s + stepDisplacement (s.1, !s.2)) from ?_⟩
    simpa only [stepDisplacement_flip, add_neg_cancel_right] using hp.1
theorem endpoint_replicate (u : Lattice4) (s : PathStep) (n : ℕ) :
    endpoint u (List.replicate n s) = u + (n : ℤ) • stepDisplacement s := by
  induction n generalizing u with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [List.replicate_succ, endpoint, ih, Nat.cast_succ, add_smul, one_smul, add_right_comm u, add_assoc]
theorem allAlong_replicate {u : Lattice4} {s : PathStep} {n : ℕ}
    (hk : ∀ k : ℕ, k ≤ n → p (u + (k : ℤ) • stepDisplacement s)) : AllAlong p u (List.replicate n s) := by
  induction n generalizing u with
  | zero => simpa [AllAlong] using hk 0 le_rfl
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨by simpa using hk 0 (Nat.zero_le _), ih fun k hkn => ?_⟩; rw [add_right_comm]
    simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc] using hk (k + 1) (Nat.succ_le_succ hkn)
end Paths
-- Legs
def axisBondPath (h : Lattice4) (i : Fin 4) : List PathStep := List.replicate (h i).natAbs (i, decide (0 ≤ h i))
theorem axisPath_eq (h : Lattice4) (π : Equiv.Perm (Fin 4)) :
    axisPath h π = axisBondPath h (π 0) ++ (axisBondPath h (π 1) ++ (axisBondPath h (π 2) ++ axisBondPath h (π 3))) := by
  simp [axisPath, axisBondPath, List.finRange_succ, List.flatMap_cons]
def BetweenOrigin (h v : Lattice4) : Prop := ∀ μ, min 0 (h μ) ≤ v μ ∧ v μ ≤ max 0 (h μ)
theorem axisFlow_displacement (h : Lattice4) (i : Fin 4) :
    (((h i).natAbs : ℕ) : ℤ) • stepDisplacement (i, decide (0 ≤ h i)) = h i • basisVector i := by
  if hs : 0 ≤ h i then simp [stepDisplacement, hs, abs_of_nonneg hs] else ?neg
  · have : h i < 0 := not_le.1 hs; simp [stepDisplacement, hs, abs_of_neg this]
theorem endpoint_axisBondPath (h : Lattice4) (i : Fin 4) (u : Lattice4) :
    endpoint u (axisBondPath h i) = u + h i • basisVector i := by
  rw [axisBondPath, endpoint_replicate, axisFlow_displacement]
open GaugeFixing (partialOffset partialOffset_zero partialOffset_succ add_smul_single_apply)
/-- A predicate on each leg at its prescribed starting corner holds on the whole path. -/
theorem axisPath_traversal (h : Lattice4) (π : Equiv.Perm (Fin 4)) {P : Lattice4 → Prop}
    (step : ∀ (k : Fin 4) (r : ℕ), r ≤ (h (π k)).natAbs →
      P (partialOffset h π k + (if decide (0 ≤ h (π k)) then (r : ℤ) else -(r : ℤ)) • Pi.single (π k) 1)) :
    AllAlong P 0 (axisPath h π) ∧ endpoint 0 (axisPath h π) = h := by
  have leg (k : Fin 4) : AllAlong P (partialOffset h π k) (axisBondPath h (π k)) := by
    refine allAlong_replicate fun r hr => ?_
    by_cases hc : 0 ≤ h (π k) <;> simpa [stepDisplacement, basisVector, hc] using step k r hr
  have next (k : Fin 4) : endpoint (partialOffset h π k) (axisBondPath h (π k)) = partialOffset h π ((k : ℕ) + 1) := by
    exact (endpoint_axisBondPath h (π k) _).trans (partialOffset_succ h π k).symm
  rw [axisPath_eq, ← partialOffset_zero h π]; constructor
  · refine allAlong_append (leg 0) ?_; erw [next 0]
    refine allAlong_append (leg 1) ?_; erw [next 1]
    refine allAlong_append (leg 2) ?_
    erw [next 2]; exact leg 3
  · erw [endpoint_append, next 0, endpoint_append, next 1, endpoint_append, next 2, next 3]
    change partialOffset h π 4 = h; funext i; simp [partialOffset, (π.symm i).isLt]
theorem axisStep_betweenOrigin (h : Lattice4) (π : Equiv.Perm (Fin 4)) (k : Fin 4) (r : ℕ)
    (hr : r ≤ (h (π k)).natAbs) : BetweenOrigin h (partialOffset h π k +
      (if decide (0 ≤ h (π k)) then (r : ℤ) else -(r : ℤ)) • Pi.single (π k) 1) := by
  intro m; rw [add_smul_single_apply]
  by_cases e : m = π k
  · subst m
    simp only [partialOffset, Equiv.symm_apply_apply, lt_self_iff_false, if_false, if_true, zero_add, decide_eq_true_eq]
    split_ifs <;> omega
  · simp only [e, if_false, add_zero, partialOffset]
    split_ifs <;> omega
theorem axisPath_spec (h : Lattice4) (π : Equiv.Perm (Fin 4)) : AllAlong (BetweenOrigin h) 0
    (axisPath h π) ∧ endpoint 0 (axisPath h π) = h := axisPath_traversal h π (axisStep_betweenOrigin h π)
theorem length_axisPath (h : Lattice4) (π : Equiv.Perm (Fin 4)) : (axisPath h π).length = ∑ i, (h (π i)).natAbs := by
  simp [axisPath_eq, axisBondPath, Fin.sum_univ_four, add_assoc]
theorem length_axisPath_le_of_bounds (h : Lattice4) (π : Equiv.Perm (Fin 4)) {M : ℕ}
    (hM : ∀ i, (h i).natAbs ≤ M) : (axisPath h π).length ≤ 4 * M := by
  rw [length_axisPath]
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => (h (π i)).natAbs) M fun i _ => hM (π i)
/-- Move first in the prescribed orthant, then finish by steps in the
opposite orthant. Every point is above one of the two endpoints in this order. -/
def orthantPath (e o : Lattice4) := axisPath (orthantPart e o) 1 ++ axisPath (o - orthantPart e o) 1

theorem orthantPath_spec {e o : Lattice4} (he : ∀ i, e i = 1 ∨ e i = -1)
    {L : ℕ} (ho : ∀ i, |o i| ≤ (L : ℤ)) : AllAlong (fun u => BetweenOrigin o u ∧
      ∃ a : Lattice4, (a = 0 ∨ a = o) ∧ ∀ i, 0 ≤ e i * (u - a) i) 0 (orthantPath e o) ∧
    endpoint 0 (orthantPath e o) = o ∧ (orthantPath e o).length ≤ 4 * L := by
  let p := orthantPart e o; let r := o - p
  have part (i) : (0 ≤ e i * o i ∧ p i = o i ∧ r i = 0) ∨ (¬ 0 ≤ e i * o i ∧ p i = 0 ∧ r i = o i) := by
    by_cases h : 0 ≤ e i * o i <;> simp [r, p, orthantPart, h]
  obtain ⟨l1, l2⟩ := axisPath_spec p 1
  obtain ⟨m1, m2⟩ := axisPath_spec r 1
  change _ ∧ endpoint 0 (axisPath p 1 ++ axisPath r 1) = o ∧ (axisPath p 1 ++ axisPath r 1).length ≤ _
  refine ⟨allAlong_append (l := axisPath p 1) (l' := axisPath r 1) ?_ ?_, ?_, ?_⟩
  · refine allAlong_mono (@fun u hu => ?_) l1
    have step (i) : (min 0 (o i) ≤ u i ∧ u i ≤ max 0 (o i)) ∧ 0 ≤ e i * (u - 0) i := by
      have h := hu i; rw [sub_zero]
      rcases part i with ⟨hs, a, _⟩ | ⟨hs, a, _⟩ <;> rw [a] at h <;>
        rcases he i with hε | hε <;> rw [hε] at hs ⊢ <;> omega
    exact ⟨fun i => (step i).1, 0, .inl rfl, fun i => (step i).2⟩
  · rw [l2]
    have h := allAlong_add (w := p) m1; rw [zero_add] at h
    refine allAlong_mono (@fun u hu => ?_) h
    have step (i) : (min 0 (o i) ≤ u i ∧ u i ≤ max 0 (o i)) ∧ 0 ≤ e i * (u - o) i := by
      have hv := hu i; change min 0 (r i) ≤ u i - p i ∧ u i - p i ≤ max 0 (r i) at hv
      rw [Pi.sub_apply]
      rcases part i with ⟨hs, a, b⟩ | ⟨hs, a, b⟩ <;> rw [a, b] at hv <;>
        rcases he i with hε | hε <;> rw [hε] at hs ⊢ <;> omega
    exact ⟨fun i => (step i).1, o, .inr rfl, fun i => (step i).2⟩
  · rw [endpoint_append, l2]
    have h := endpoint_add 0 p (axisPath r 1); rw [zero_add, m2] at h
    rw [h, show r = o - p from rfl, sub_add_cancel]
  · rw [List.length_append, length_axisPath, length_axisPath, ← Finset.sum_add_distrib]
    have len (i) : (p i).natAbs + (r i).natAbs ≤ L := by
      have h := abs_le.mp (ho i)
      rcases part i with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> rw [a, b] <;> omega
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Equiv.Perm.one_apply] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => (p i).natAbs + (r i).natAbs) L fun i _ => len i

theorem orthantPath_mem {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell} {o : Lattice4}
    (hz : z ∈ S) (hy : z + siteOfCoords F.top o ∈ S)
    (hcl : IsOrthantClosedNear S z (closedOrthant S z)) {L : ℕ} (hL : L ≤ 16) (ho : ∀ i, |o i| ≤ (L : ℤ)) :
    AllAlong (fun u => BetweenOrigin o u ∧ z + siteOfCoords F.top u ∈ S) 0 (orthantPath (closedOrthant S z) o) ∧
    endpoint 0 (orthantPath (closedOrthant S z) o) = o ∧ (orthantPath (closedOrthant S z) o).length ≤ 4 * L := by
  obtain ⟨h, hend, hlen⟩ := orthantPath_spec (closedOrthant_signs S z) ho
  refine ⟨allAlong_mono ?_ h, hend, hlen⟩; rintro u ⟨hu, a, ha, hsign⟩
  have hbase : z + siteOfCoords F.top a ∈ S := by
    rcases ha with rfl | rfl
    · rwa [siteOfCoords_zero, add_zero]
    · exact hy
  have hnear (i) : |a i| ≤ (L : ℤ) := by rcases ha with rfl | rfl <;> simp [ho]
  refine ⟨hu, ?_⟩
  rw [show z + siteOfCoords F.top u = z + siteOfCoords F.top a + siteOfCoords F.top (u - a) by
    rw [siteOfCoords_sub]; abel]
  refine hcl _ hbase ((BlockWeights.cellSupDist_add_siteOfCoords_le z _ hnear).trans (by omega)) _ hsign ?_
  intro i; have h := hu i
  have h₁ := abs_le.mp (ho i); have h₂ := abs_le.mp (hnear i)
  rw [Pi.sub_apply, abs_le]; omega

-- Contour
theorem mem_centredCube_iff (L : ℕ) (h : Lattice4) :
    h ∈ centredCube L ↔ ∀ i, -(((L : ℤ) - 1) / 2) ≤ h i ∧ h i ≤ ((L : ℤ) - 1) / 2 := by
  simp [centredCube, Fintype.mem_piFinset]
theorem mem_centredCube_of_betweenOrigin {L : ℕ} {h v : Lattice4} (hh : h ∈ centredCube L)
    (hv : BetweenOrigin h v) : v ∈ centredCube L := by
  rw [mem_centredCube_iff] at hh ⊢; intro μ; have hcoord := hh μ
  have hbetween := hv μ; have h0 : 0 ≤ ((L : ℤ) - 1) / 2 := by omega
  exact ⟨(le_min (neg_nonpos.mpr h0) hcoord.1).trans hbetween.1, hbetween.2.trans (max_le h0 hcoord.2)⟩

theorem allAlong_axisPath_in_centredCube {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L)
    (π : Equiv.Perm (Fin 4)) : AllAlong (fun v => v ∈ centredCube L) 0 (axisPath h π) :=
  allAlong_mono (fun _ hv => mem_centredCube_of_betweenOrigin hh hv) (axisPath_spec h π).1

theorem length_axisPath_le_of_mem_centredCube {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L)
    (π : Equiv.Perm (Fin 4)) : (axisPath h π).length ≤ 2 * (L - 1) := by
  have hbounds (μ : Fin 4) : (h μ).natAbs ≤ (L - 1) / 2 := by
    have hcoord := (mem_centredCube_iff L h).1 hh μ; omega
  have hl := length_axisPath_le_of_bounds h π hbounds; omega

theorem card_centredCube {L : ℕ} (hL : Odd L) : (centredCube L).card = L ^ 4 :=
  _root_.YangMills.Construction.BlockAverages.centredCube_card_of_odd hL
theorem _root_.YangMills.Construction.BlockLines.add_smul_basisVector_mem_twoBlockHull {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L) (i : Fin 4)
    {r : ℕ} (hr : r ≤ L) : h + (r : ℤ) • basisVector i ∈ twoBlockHull L i := by
  intro μ; have h1 := (mem_centredCube_iff L h).1 hh μ
  by_cases hμ : μ = i
  · subst μ; simp [basisVector]; omega
  · simpa [basisVector, hμ] using h1
theorem bondContour_spec {L : ℕ} {h : Lattice4} (π : Equiv.Perm (Fin 4)) (i : Fin 4) (hL : 1 ≤ L)
    (hh : h ∈ centredCube L) : AllAlong (fun v => v ∈ twoBlockHull L i) 0 (bondContour L h π i) ∧
      endpoint 0 (bondContour L h π i) = (L : ℤ) • basisVector i := by
  have haxis := allAlong_axisPath_in_centredCube hh π
  have e : stepDisplacement (i, true) = basisVector i := by simp [stepDisplacement]
  unfold bondContour; refine ⟨allAlong_append (allAlong_append ?_ ?_) ?_, ?_⟩
  · refine allAlong_mono (fun v hv => ?_) haxis
    simpa using BlockLines.add_smul_basisVector_mem_twoBlockHull hv i (Nat.zero_le L)
  · rw [(axisPath_spec h π).2]; refine allAlong_replicate fun k hk => ?_
    rw [e]; exact BlockLines.add_smul_basisVector_mem_twoBlockHull hh i hk
  · rw [endpoint_append, endpoint_replicate, e, ← endpoint_add]
    refine allAlong_mono (fun v hv => ?_) (allAlong_reversePath
      (allAlong_add (w := (L : ℤ) • basisVector i) haxis))
    simpa only [sub_add_cancel] using BlockLines.add_smul_basisVector_mem_twoBlockHull hv i le_rfl
  · rw [endpoint_append, endpoint_append, endpoint_replicate, e, endpoint_add, endpoint_reversePath, zero_add]
theorem length_bondContour_le_all {L : ℕ} {h : Lattice4} (π : Equiv.Perm (Fin 4)) (i : Fin 4)
    (hh : h ∈ centredCube L) : (bondContour L h π i).length ≤ 5 * L := by
  have hl := length_axisPath_le_of_mem_centredCube hh π
  simp [bondContour, reversePath]; omega

theorem length_bondContour_le {L : ℕ} {h : Lattice4} (π : Equiv.Perm (Fin 4)) (i : Fin 4) (hL : 1 ≤ L)
    (hh : h ∈ centredCube L) : (bondContour L h π i).length ≤ 5 * L := length_bondContour_le_all π i hh
end YangMills.Construction.LatticePaths
open scoped Classical

namespace YangMills.Construction.BlockAverages.NearBlockMean
open LatticePaths LatticeFractionalIntegration

def cubePermMean {E : Type} [AddCommMonoid E] [Module ℝ E] (L : ℕ) (g : Lattice4 → Equiv.Perm (Fin 4) → E) : E :=
  (1 / (24 * (L : ℝ) ^ 4)) • ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4), g h π

theorem map_cubePermMean {E G : Type} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid G] [Module ℝ G] (L : ℕ) (A : E →ₗ[ℝ] G) (f : Lattice4 → Equiv.Perm (Fin 4) → E) :
    A (cubePermMean L f) = cubePermMean L (fun x π => A (f x π)) := by simp [cubePermMean, map_sum]

theorem cubePermMean_mono {L : ℕ} {f g : Lattice4 → Equiv.Perm (Fin 4) → ℝ}
    (h : ∀ x ∈ centredCube L, ∀ π, f x π ≤ g x π) : cubePermMean L f ≤ cubePermMean L g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun π _ => h x hx π) (by positivity)

theorem mean_of_offset {E : Type} [AddCommMonoid E] [Module ℝ E] (L : ℕ) (f : Lattice4 → E) :
    cubePermMean L (fun x _ => f x) = (1 / (L : ℝ) ^ 4) • ∑ x ∈ centredCube L, f x := by
  simp only [cubePermMean, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_smul]
  congr 1; norm_num [Nat.factorial, one_div, mul_assoc]

theorem mean_const {E : Type} [AddCommMonoid E] [Module ℝ E] {L : ℕ} (hL : Odd L) (q : E) :
    cubePermMean L (fun _ _ => q) = q := by
  have := hL.pos
  rw [mean_of_offset L (fun _ => q), Finset.sum_const, card_centredCube hL, ← Nat.cast_smul_eq_nsmul ℝ,
    one_div, Nat.cast_pow, inv_smul_smul₀ (by positivity : (L : ℝ) ^ 4 ≠ 0)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℕ}
theorem norm_mean_le_mean {f : Lattice4 → Equiv.Perm (Fin 4) → E} {b : Lattice4 → Equiv.Perm (Fin 4) → ℝ}
    (h : ∀ x ∈ centredCube L, ∀ π, ‖f x π‖ ≤ b x π) : ‖cubePermMean L f‖ ≤ cubePermMean L b := by
  unfold cubePermMean; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact norm_sum_le_of_le _ fun x hx => norm_sum_le_of_le _ fun π _ => h x hx π

theorem norm_mean_le_offset {f : Lattice4 → Equiv.Perm (Fin 4) → E} {b : Lattice4 → ℝ}
    (h : ∀ x ∈ centredCube L, ∀ π, ‖f x π‖ ≤ b x) : ‖cubePermMean L f‖ ≤ (1 / (L : ℝ) ^ 4) * ∑ x ∈ centredCube L, b x :=
  (norm_mean_le_mean (b := fun x _ => b x) h).trans_eq (mean_of_offset L b)

theorem norm_mean_le_const (hL : Odd L) {f : Lattice4 → Equiv.Perm (Fin 4) → E} {r : ℝ} (h : ∀ x ∈ centredCube L,
    ∀ π, ‖f x π‖ ≤ r) : ‖cubePermMean L f‖ ≤ r := (norm_mean_le_mean (b := fun _ _ => r) h).trans_eq (mean_const hL r)

theorem mean_sub (f g : Lattice4 → Equiv.Perm (Fin 4) → E) :
    cubePermMean L (fun x π => f x π - g x π) = cubePermMean L f - cubePermMean L g := by
  simp only [cubePermMean, Finset.sum_sub_distrib, smul_sub]

theorem norm_mean_sub_le (hL : Odd L) {r : ℝ} (f g : Lattice4 → Equiv.Perm (Fin 4) → E)
    (h : ∀ x ∈ centredCube L, ∀ π, ‖f x π - g x π‖ ≤ r) : ‖cubePermMean L f - cubePermMean L g‖ ≤ r := by
  simpa only [← mean_sub] using norm_mean_le_const hL h

theorem norm_mean_sub_const_le (hL : Odd L) {r : ℝ} (f : Lattice4 → Equiv.Perm (Fin 4) → E) (q : E)
    (h : ∀ x ∈ centredCube L, ∀ π, ‖f x π - q‖ ≤ r) : ‖cubePermMean L f - q‖ ≤ r := by
  simpa only [mean_const hL] using norm_mean_sub_le hL f (fun _ _ => q) h

variable {F : BlockFrame} {j : ℕ}
theorem norm_contour_le (hL : Odd F.blockSide) (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    ‖contourAverage X c‖ ≤ 1 := by
  apply norm_mean_le_const hL (f := fun h π =>
    ((pathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) : UnitQuaternion) : ℍ[ℝ]))
  exact fun _ _ _ => (norm_coe_unitQuaternion _).le

theorem norm_contour_sub_contour_le (hL : Odd F.blockSide) (X Y : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    {r : ℝ} (h : ∀ x ∈ centredCube F.blockSide, ∀ π,
      ‖((pathHolonomy X (refineSite c.1) (bondContour F.blockSide x π c.2) : UnitQuaternion) : ℍ[ℝ]) -
        ((pathHolonomy Y (refineSite c.1) (bondContour F.blockSide x π c.2) : UnitQuaternion) : ℍ[ℝ])‖ ≤ r) :
    ‖contourAverage X c - contourAverage Y c‖ ≤ r := norm_mean_sub_le hL _ _ h

theorem norm_contour_sub_unit_le (hL : Odd F.blockSide) (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    (u : UnitQuaternion) {r : ℝ} (h : ∀ x ∈ centredCube F.blockSide, ∀ π,
      ‖((pathHolonomy X (refineSite c.1) (bondContour F.blockSide x π c.2) * u⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ r) :
    ‖contourAverage X c - (u : ℍ[ℝ])‖ ≤ r := by
  apply norm_mean_sub_const_le hL (fun x π =>
    ((pathHolonomy X (refineSite c.1) (bondContour F.blockSide x π c.2) : UnitQuaternion) : ℍ[ℝ])) (u : ℍ[ℝ])
  intro x hx π; let t := pathHolonomy X (refineSite c.1) (bondContour F.blockSide x π c.2)
  have e : (((t * u⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1) * (u : ℍ[ℝ]) = (t : ℍ[ℝ]) - u := by
    rw [sub_mul, one_mul, ← Submonoid.coe_mul, inv_mul_cancel_right]
  change ‖(t : ℍ[ℝ]) - u‖ ≤ r
  rw [← e, norm_mul, norm_coe_unitQuaternion, mul_one]; exact h x hx π

theorem norm_contour_bounds (hL : Odd F.blockSide) (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4)
    (u : UnitQuaternion) {r : ℝ} (h : ∀ x ∈ centredCube F.blockSide, ∀ π,
      ‖((pathHolonomy X (refineSite c.1) (bondContour F.blockSide x π c.2) * u⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ r) :
    1 - r ≤ ‖contourAverage X c‖ ∧ ‖contourAverage X c‖ ≤ 1 := by
  refine ⟨?_, norm_contour_le hL X c⟩
  have h1 := norm_sub_norm_le (u : ℍ[ℝ]) (contourAverage X c)
  rw [norm_coe_unitQuaternion, norm_sub_rev] at h1; linarith [norm_contour_sub_unit_le hL X c u h]

end YangMills.Construction.BlockAverages.NearBlockMean
namespace YangMills.Construction.BlockAverages.LocalQuarticNorms
open LatticeFractionalIntegration
variable {F : BlockFrame}
theorem siteOfCoords_zsmul (j : ℕ) (r : ℤ) (a : Lattice4) :
    siteOfCoords (F := F) j (r • a) = r • siteOfCoords j a := funext fun i => by
  simp [siteOfCoords]
theorem mul_add_mem_centredCube {L M : ℕ} (hL : Odd L) (hM : Odd M) {g h : Lattice4}
    (hg : g ∈ centredCube M) (hh : h ∈ centredCube L) : (fun i => (L : ℤ) * g i + h i) ∈ centredCube (L * M) :=
  centredCube_join_digits hL.pos hg hh
variable {D : Finset F.Cell}
theorem twoBlockHull_split {L : ℕ} (hodd : Odd L) {i : Fin 4} {a : Lattice4}
    (ha : a ∈ FlatPairing.twoBlockHull L i) : a ∈ centredCube L ∨ a - (L : ℤ) • basisVector i ∈ centredCube L := by
  obtain ⟨m, hm⟩ := hodd
  by_cases haxis : a i ≤ ((L : ℤ) - 1) / 2 <;> [left; right]
  all_goals
    refine (LatticePaths.mem_centredCube_iff _ _).2 fun k => ?_; have hk := ha k
    by_cases hki : k = i
    · subst k; simp [basisVector] at hk ⊢; omega
    · simpa [basisVector, hki] using hk
theorem refineSite_mem_of_mem_twoBlockHull {j : ℕ} (hj : j + 1 ≤ F.top)
    (hodd : Odd F.blockSide) {y : F.Site (j + 1)} {i : Fin 4} {a : Lattice4}
    (ha : a ∈ FlatPairing.twoBlockHull F.blockSide i) {P : F.Site j → Prop}
    (first : ∀ b ∈ centredCube F.blockSide, P (refineSite y + siteOfCoords j b))
    (second : ∀ b ∈ centredCube F.blockSide, P (refineSite (y + unitStep (j + 1) i) + siteOfCoords j b)) :
    P (refineSite y + siteOfCoords j a) := by
  rcases twoBlockHull_split hodd ha with h | h
  · exact first a h
  · have he : refineSite y + siteOfCoords j a =
        refineSite (y + unitStep (j + 1) i) + siteOfCoords j (a - (F.blockSide : ℤ) • basisVector i) := by
      rw [unitStep_eq, refineSite_add j hj, add_assoc, ← siteOfCoords_add]; congr 2
      funext k; simp [basisVector]
    rw [he]; exact second _ h
theorem refineSite_add_mem_sitesOfCells (hL : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top)
    {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells D (j + 1)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) :
    refineSite y + siteOfCoords j h ∈ sitesOfCells D j := refineSite_add_mem_sitesOfCells_of_pos hL.pos hj hy hh
theorem refineSite_add_injective (hL : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top) {y y' : F.Site (j + 1)}
    {h h' : Lattice4} (hh : h ∈ centredCube F.blockSide) (hh' : h' ∈ centredCube F.blockSide)
    (e : refineSite y + siteOfCoords j h = refineSite y' + siteOfCoords j h') :
    y = y' ∧ h = h' := centeredSite_injective hL.pos (period_eq_succ_mul j hj) hh hh' e
end YangMills.Construction.BlockAverages.LocalQuarticNorms

namespace YangMills.Construction.BlockLines
open BlockAverages LatticePaths FlatPairing LatticeFractionalIntegration
variable {F : BlockFrame} {j : ℕ}
theorem refineSite_add_unitStep {j : ℕ} (hj : j < F.top) (y : F.Site (j + 1)) (i : Fin 4) :
    refineSite (y + unitStep (j + 1) i) = refineSite y + siteOfCoords j ((F.blockSide : ℤ) • basisVector i) := by
  rw [unitStep_eq, refineSite_add j (by omega)]; rfl
theorem refineSite_add_mem_of_mem_twoBlockHull {B : Finset F.Cell} {j : ℕ} (hj : j < F.top)
    (hodd : Odd F.blockSide) (y : F.Site (j + 1)) (i : Fin 4) (hy : y ∈ sitesOfCells B (j + 1))
    (hy' : y + unitStep (j + 1) i ∈ sitesOfCells B (j + 1)) (a : Lattice4) (ha : a ∈ twoBlockHull F.blockSide i) :
    refineSite y + siteOfCoords j a ∈ sitesOfCells B j := by
  exact LocalQuarticNorms.refineSite_mem_of_mem_twoBlockHull hj hodd ha
    (fun _ => LocalQuarticNorms.refineSite_add_mem_sitesOfCells hodd hj hy)
    (fun _ => LocalQuarticNorms.refineSite_add_mem_sitesOfCells hodd hj hy')
theorem bond_mem_innerBonds_of_mem_twoBlockHull {B : Finset F.Cell} {j : ℕ} (hj : j < F.top)
    (hodd : Odd F.blockSide) (c : F.Site (j + 1) × Fin 4) (hc : c ∈ innerBonds B (j + 1)) (a : Lattice4)
    (k : Fin 4) (ha : a ∈ twoBlockHull F.blockSide c.2) (ha' : a + basisVector k ∈ twoBlockHull F.blockSide c.2) :
    (refineSite c.1 + siteOfCoords j a, k) ∈ innerBonds B j := by
  simp only [innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hc ⊢
  refine ⟨refineSite_add_mem_of_mem_twoBlockHull hj hodd c.1 c.2 hc.1 hc.2 a ha, ?_⟩
  rw [unitStep_eq, add_assoc, ← siteOfCoords_add]
  exact refineSite_add_mem_of_mem_twoBlockHull hj hodd c.1 c.2 hc.1 hc.2 _ ha'
theorem refineSite_add_injective {j : ℕ} (hj : j < F.top) (hodd : Odd F.blockSide) (y y' : F.Site (j + 1))
    (h h' : Fin 4 → ℤ) (hh : h ∈ centredCube F.blockSide) (hh' : h' ∈ centredCube F.blockSide)
    (e : refineSite y + siteOfCoords j h = refineSite y' + siteOfCoords j h') : y = y' ∧ h = h' :=
  BlockAverages.LocalQuarticNorms.refineSite_add_injective hodd hj hh hh' e
theorem lineBond_fst (c : F.Site (j + 1) × Fin 4) (h : Fin 4 → ℤ) (r : ℕ) :
    (lineBond c h r).1 = refineSite c.1 + siteOfCoords j (h + (r : ℤ) • basisVector c.2) := by
  simp only [lineBond, unitStep_eq, siteOfCoords_add, LocalQuarticNorms.siteOfCoords_zsmul, add_assoc]
theorem natAbs_of_twoBlockHull {L : ℕ} (hL : 1 ≤ L) {i : Fin 4} {v : Lattice4}
    (hv : v ∈ twoBlockHull L i) (μ : Fin 4) : (v μ).natAbs ≤ 2 * L := by
  have h := hv μ
  split_ifs at h <;> omega
theorem lineBond_mem_innerBonds {B : Finset F.Cell} (hj : j < F.top) (hodd : Odd F.blockSide)
    (c : F.Site (j + 1) × Fin 4) (hc : c ∈ innerBonds B (j + 1)) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) (r : ℕ) (hr : r < F.blockSide) : lineBond c h r ∈ innerBonds B j := by
  have e : lineBond c h r = (refineSite c.1 + siteOfCoords j (h + (r : ℤ) • basisVector c.2), c.2) :=
    Prod.ext (lineBond_fst c h r) rfl
  rw [e]
  refine bond_mem_innerBonds_of_mem_twoBlockHull hj hodd c hc _ c.2
    (add_smul_basisVector_mem_twoBlockHull hh c.2 hr.le) ?_
  simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc] using
    add_smul_basisVector_mem_twoBlockHull hh c.2 (r := r + 1) hr
theorem lineBond_injective (hj : j < F.top) (hodd : Odd F.blockSide) {c c' : F.Site (j + 1) × Fin 4}
    {h h' : Fin 4 → ℤ} (hh : h ∈ centredCube F.blockSide) (hh' : h' ∈ centredCube F.blockSide) {r : ℕ}
    (e : lineBond c h r = lineBond c' h' r) : c = c' ∧ h = h' := by
  simp only [lineBond, Prod.mk.injEq] at e; obtain ⟨e1, e2⟩ := e; rw [← e2] at e1
  obtain ⟨a, b⟩ := refineSite_add_injective hj hodd c.1 c'.1 h h' hh hh' (add_right_cancel e1)
  exact ⟨Prod.ext a e2, b⟩
theorem sum_lineBond_le {B : Finset F.Cell} (hj : j < F.top) (hodd : Odd F.blockSide)
    (Y : Finset (F.Site (j + 1) × Fin 4)) (hY : Y ⊆ innerBonds B (j + 1)) (g : F.Site j × Fin 4 → ℝ)
    (hg : ∀ b, 0 ≤ g b) (r : ℕ) (hr : r < F.blockSide) :
    ∑ c ∈ Y, ∑ h ∈ centredCube F.blockSide, g (lineBond c h r) ≤ ∑ b ∈ innerBonds B j, g b := by
  rw [← Finset.sum_product']
  refine FinitePowerEstimates.sum_comp_le_of_injOn
    (T := fun p : (F.Site (j + 1) × Fin 4) × (Fin 4 → ℤ) => lineBond p.1 p.2 r) ?_ ?_ (fun b _ => hg b)
  swap
  · intro p hp; obtain ⟨hc, hh⟩ := Finset.mem_product.1 hp
    exact lineBond_mem_innerBonds hj hodd p.1 (hY hc) p.2 hh r hr
  · intro p hp q hq e
    obtain ⟨a, b⟩ := lineBond_injective hj hodd (Finset.mem_product.1 hp).2 (Finset.mem_product.1 hq).2 e
    exact Prod.ext a b
end YangMills.Construction.BlockLines

namespace YangMills.Construction.WeightedAverages
open BlockAverages BlockLines
variable {F : BlockFrame}
theorem sum_lineBond_sum_le {B : Finset F.Cell} {l : ℕ} (hl : l < F.top) (hodd : Odd F.blockSide)
    (Y : Finset (F.Site (l + 1) × Fin 4)) (hY : Y ⊆ innerBonds B (l + 1)) (g : F.Site l × Fin 4 → ℝ)
    (hg : ∀ b, 0 ≤ g b) : ∑ c ∈ Y, ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide, g (lineBond c h r) ≤
      F.blockSide * ∑ b ∈ innerBonds B l, g b := by
  have e : ∑ c ∈ Y, ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide, g (lineBond c h r) =
      ∑ r ∈ Finset.range F.blockSide, ∑ c ∈ Y, ∑ h ∈ centredCube F.blockSide, g (lineBond c h r) := by
    calc _ = ∑ c ∈ Y, ∑ r ∈ Finset.range F.blockSide, ∑ h ∈ centredCube F.blockSide, g (lineBond c h r) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [e]
  refine (Finset.sum_le_card_nsmul _ _ _ fun r hr =>
    sum_lineBond_le hl hodd Y hY g hg r (Finset.mem_range.1 hr)).trans ?_
  simp
open LatticePaths LatticeFractionalIntegration
def levelMean {l : ℕ} (G : F.Site l → Fin 4 → ℝ) (y : F.Site (l + 1)) (d : Fin 4) : ℝ :=
  (1 / (F.blockSide : ℝ)) * lineBlockAverage G (y, d)
theorem lineBlockAverage_weighted_pow_le {B : Finset F.Cell} {l : ℕ} (hl : l < F.top) (hodd : Odd F.blockSide)
    (Y : Finset (F.Site (l + 1) × Fin 4)) (hY : Y ⊆ innerBonds B (l + 1)) {G f : F.Site l → Fin 4 → ℝ}
    (hG : ∀ x d, 0 < G x d) (hf : ∀ x d, 0 ≤ f x d) (p : ℕ) (hp : 1 ≤ p) : ∑ c ∈ Y, lineBlockAverage f c ^ p *
    ((levelMean G c.1 c.2)⁻¹) ^ (p - 1) ≤ ((F.blockSide : ℝ) ^ p / (F.blockSide : ℝ) ^ 4) *
    ∑ b ∈ innerBonds B l, f b.1 b.2 ^ p * ((G b.1 b.2)⁻¹) ^ (p - 1) := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  set s : Finset (Lattice4 × ℕ) := centredCube F.blockSide ×ˢ Finset.range F.blockSide with hs
  set g : F.Site l × Fin 4 → ℝ := fun b => f b.1 b.2 ^ p * ((G b.1 b.2)⁻¹) ^ (p - 1) with hgd
  have hg (b) : 0 ≤ g b := mul_nonneg (pow_nonneg (hf _ _) _) (pow_nonneg (inv_nonneg.2 (hG _ _).le) _)
  have hone (c : F.Site (l + 1) × Fin 4) : lineBlockAverage f c ^ p * ((levelMean G c.1 c.2)⁻¹) ^ (p - 1) ≤
      ((F.blockSide : ℝ) ^ p / (F.blockSide : ℝ) ^ 5) *
        ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide, g (lineBond c h r) := by
    set fs : Lattice4 × ℕ → ℝ := fun q => f (lineBond c q.1 q.2).1 (lineBond c q.1 q.2).2 with hfs
    set Gs : Lattice4 × ℕ → ℝ := fun q => G (lineBond c q.1 q.2).1 (lineBond c q.1 q.2).2 with hGs
    let E := ∑ q ∈ s, g (lineBond c q.1 q.2); let T := ∑ q ∈ s, Gs q
    have hT : 0 < T := Finset.sum_pos (fun q _ => hG _ _)
      (Finset.Nonempty.product ⟨0, centredCube_origin hodd.pos⟩ (Finset.nonempty_range_iff.2 hodd.pos.ne'))
    have hr : (∑ q ∈ s, fs q) ^ p ≤ T ^ (p - 1) * E := by
      simpa only [T, E, hfs, hGs, hgd, div_eq_mul_inv, inv_pow] using
        FinitePowerEstimates.sum_pow_le_of_pos_weights s fs Gs p hp (fun q _ => hf _ _) (fun q _ => hG _ _)
    have mean (d : F.Site l → Fin 4 → ℝ) : lineBlockAverage d c = (1 / (F.blockSide : ℝ) ^ 4) *
          ∑ q ∈ s, d (lineBond c q.1 q.2).1 (lineBond c q.1 q.2).2 := by
      rw [hs, Finset.sum_product]; rfl
    have hm : levelMean G c.1 c.2 = (1 / (F.blockSide : ℝ)) * lineBlockAverage G c := rfl
    rw [hm, mean f, mean G, ← Finset.sum_product', mul_pow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ (1 / (F.blockSide : ℝ) ^ 4) ^ p))
      (show 0 ≤ ((1 / (F.blockSide : ℝ) * (1 / (F.blockSide : ℝ) ^ 4 * T))⁻¹) ^ (p - 1) by positivity)).trans_eq ?_
    -- Cancel the entire weighted sum before raising the block factor to p − 1.
    have ratio : 1 / (F.blockSide : ℝ) ^ 4 * T *
        (1 / (F.blockSide : ℝ) * (1 / (F.blockSide : ℝ) ^ 4 * T))⁻¹ = F.blockSide := by field_simp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ (1 / (F.blockSide : ℝ) ^ 4) q, pow_succ (F.blockSide : ℝ) q]
    calc
      _ = (1 / (F.blockSide : ℝ) ^ 4 * T * (1 / (F.blockSide : ℝ) * (1 / (F.blockSide : ℝ) ^ 4 * T))⁻¹) ^ q *
          (1 / (F.blockSide : ℝ) ^ 4) * E := by simp only [mul_pow]; ring
      _ = _ := by
        rw [ratio]; change _ = _ / (F.blockSide : ℝ) ^ 5 * E; field_simp
  refine (Finset.sum_le_sum fun c _ => hone c).trans ?_; rw [← Finset.mul_sum]
  have h3 := sum_lineBond_sum_le hl hodd Y hY g hg
  calc _ ≤ (F.blockSide : ℝ) ^ p / (F.blockSide : ℝ) ^ 5 * (F.blockSide * ∑ b ∈ innerBonds B l, g b) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp
theorem levelMean_const (hodd : Odd F.blockSide) {l : ℕ} (a : ℝ) (y : F.Site (l + 1)) (d : Fin 4) :
    levelMean (fun (_ : F.Site l) (_ : Fin 4) => a) y d = a := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  simp only [levelMean, lineBlockAverage, Finset.sum_const, Finset.card_range,
    LatticePaths.card_centredCube hodd, nsmul_eq_mul]
  push_cast; field_simp
end YangMills.Construction.WeightedAverages

namespace YangMills.Construction.BlockAverages
open BlockLines LatticePaths
variable {F : BlockFrame}
namespace ChartCoordinates
variable {S : Finset F.Cell}
theorem stepDisplacement_eq_siteOfCoords (j : ℕ) (st : PathStep) :
    stepDisplacement (F := F) j st = siteOfCoords j (FlatPairing.stepDisplacement st) := by
  rcases st with ⟨i, b⟩
  cases b <;> simp [stepDisplacement, FlatPairing.stepDisplacement, unitStep_eq, siteOfCoords_neg]
theorem innerBonds_ends {j : ℕ} {c : F.Site j × Fin 4} (hc : c ∈ innerBonds S j) :
    c.1 ∈ sitesOfCells S j ∧ c.1 + unitStep j c.2 ∈ sitesOfCells S j := by
  have hb := Finset.mem_filter.1 hc; exact ⟨(Finset.mem_product.1 hb.1).1, hb.2⟩
theorem mem_innerBonds {j : ℕ} {x : F.Site j} {i : Fin 4} (h1 : x ∈ sitesOfCells S j)
    (h2 : x + unitStep j i ∈ sitesOfCells S j) : (x, i) ∈ innerBonds S j :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩, h2⟩
end ChartCoordinates
theorem ChartFloor.mem_innerPlaquettes_of_corners {S : Finset F.Cell} {j : ℕ} {x : F.Site j} {μ ν : Fin 4} (h : μ < ν)
    (h1 : x ∈ sitesOfCells S j) (h2 : x + unitStep j μ ∈ sitesOfCells S j) (h3 : x + unitStep j ν ∈ sitesOfCells S j)
    (h4 : x + unitStep j μ + unitStep j ν ∈ sitesOfCells S j) : (x, μ, ν) ∈ innerPlaquettes S j := by
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1,
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, h, ?_⟩
  simp only [plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h1, h2, h3, h4⟩
namespace ColdBelowTop
theorem plaquetteCorners_mem {D : Finset F.Cell} {j : ℕ} {q : F.Site j × Fin 4 × Fin 4}
    (hq : q ∈ innerPlaquettes D j) : q.1 ∈ sitesOfCells D j ∧ q.1 + unitStep j q.2.1 ∈ sitesOfCells D j ∧
      q.1 + unitStep j q.2.2 ∈ sitesOfCells D j ∧ q.1 + unitStep j q.2.1 + unitStep j q.2.2 ∈ sitesOfCells D j := by
  simpa only [plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    (Finset.mem_filter.1 hq).2.2
theorem plaquette_edges_mem_innerBonds {D : Finset F.Cell} {j : ℕ} {q : F.Site j × Fin 4 × Fin 4}
    (hq : q ∈ innerPlaquettes D j) : (q.1, q.2.1) ∈ innerBonds D j ∧ (q.1 + unitStep j q.2.1, q.2.2) ∈ innerBonds D j ∧
      (q.1 + unitStep j q.2.2, q.2.1) ∈ innerBonds D j ∧ (q.1, q.2.2) ∈ innerBonds D j := by
  obtain ⟨c1, c2, c3, c4⟩ := plaquetteCorners_mem hq
  exact ⟨ChartCoordinates.mem_innerBonds c1 c2, ChartCoordinates.mem_innerBonds c2 c4,
    ChartCoordinates.mem_innerBonds c3 (by rwa [add_right_comm]), ChartCoordinates.mem_innerBonds c1 c3⟩
end ColdBelowTop
theorem lineBlockAverage_eq {j : ℕ} (g : F.Site j → Fin 4 → ℝ) (c : F.Site (j + 1) × Fin 4) :
    lineBlockAverage g c = (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide,
      g (lineBond c h r).1 (lineBond c h r).2 := rfl
theorem lineBlockAverage_nonneg {j : ℕ} {g : F.Site j → Fin 4 → ℝ} (hg : ∀ x i, 0 ≤ g x i)
    (c : F.Site (j + 1) × Fin 4) : 0 ≤ lineBlockAverage g c := by
  rw [lineBlockAverage_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _)
theorem lineBlockAverage_mono {j : ℕ} {g g' : F.Site j → Fin 4 → ℝ} (hle : ∀ x i, g x i ≤ g' x i)
    (c : F.Site (j + 1) × Fin 4) : lineBlockAverage g c ≤ lineBlockAverage g' c := by
  rw [lineBlockAverage_eq, lineBlockAverage_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hle _ _) (by positivity)
theorem lineBlockAverage_le {j : ℕ} (hodd : Odd F.blockSide) {f : F.Site j → Fin 4 → ℝ}
    {c : F.Site (j + 1) × Fin 4} {b : ℝ} (hf : ∀ h ∈ centredCube F.blockSide, ∀ r ∈ Finset.range F.blockSide,
    f (lineBond c h r).1 (lineBond c h r).2 ≤ b) : lineBlockAverage f c ≤ F.blockSide * b := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  rw [lineBlockAverage_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh =>
    Finset.sum_le_card_nsmul _ _ b (hf h hh)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, card_centredCube hodd, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; field_simp
theorem sum_lineBlockAverage_pow_le {B : Finset F.Cell} {j : ℕ} (hj : j < F.top) (hodd : Odd F.blockSide)
    (Y : Finset (F.Site (j + 1) × Fin 4)) (hY : Y ⊆ innerBonds B (j + 1)) (g : F.Site j → Fin 4 → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (p : ℕ) (hp : 1 ≤ p) : ∑ c ∈ Y, lineBlockAverage g c ^ p ≤
      ((F.blockSide : ℝ) ^ p / (F.blockSide : ℝ) ^ 4) * ∑ b ∈ innerBonds B j, g b.1 b.2 ^ p := by
  simpa only [WeightedAverages.levelMean_const hodd, inv_one, one_pow, mul_one] using
    WeightedAverages.lineBlockAverage_weighted_pow_le hj hodd Y hY (G := fun _ _ => 1) (fun _ _ => one_pos) hg p hp
theorem sum_lineBlockAverage_pow_four_le {B : Finset F.Cell} {j : ℕ} (hj : j < F.top) (hodd : Odd F.blockSide)
    (Y : Finset (F.Site (j + 1) × Fin 4)) (hY : Y ⊆ innerBonds B (j + 1)) (g : F.Site j → Fin 4 → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) : ∑ c ∈ Y, lineBlockAverage g c ^ 4 ≤ ∑ b ∈ innerBonds B j, g b.1 b.2 ^ 4 := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  simpa only [div_self (pow_ne_zero 4 hL.ne'), one_mul] using
    sum_lineBlockAverage_pow_le hj hodd Y hY g hg 4 (by norm_num)
namespace LocalQuarticNorms
-- Norms
theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]
theorem le_sqrt_sqrt_of_pow_four_le {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ x) : a ≤ Real.sqrt (Real.sqrt x) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] at h; exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le h)
end LocalQuarticNorms
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockLines
open BlockAverages LatticePaths FlatPairing LatticeFractionalIntegration FiniteDifferences
variable {F : BlockFrame}
theorem siteOfCoords_add_fun {j : ℕ} (a b : Fin 4 → ℤ) :
    siteOfCoords (F := F) j a + siteOfCoords j b = siteOfCoords j fun i => a i + b i := funext fun i => by
  simp [siteOfCoords]
theorem refineSite_siteOfCoords {j : ℕ} (hj : j < F.top) (a : Fin 4 → ℤ) :
    refineSite (siteOfCoords (F := F) (j + 1) a) = siteOfCoords j fun i => (F.blockSide : ℤ) * a i :=
  funext fun i => intCast_mul_eq_of_eq (period_eq_succ_mul j hj i) (siteCoords_cast (F := F) (j := j + 1) a i)
-- Cells
theorem enclosingCell_cellCentre_add (hL : Odd F.blockSide) {j : ℕ} (z : F.Cell) (h : Fin 4 → ℤ) (hh : h ∈
    centredCube (F.blockSide ^ (F.top - j))) : enclosingCell (cellCentre j z + siteOfCoords j h : F.Site j) = z := by
  obtain ⟨o, ho, he⟩ := exists_offset_from_enclosingCell hL (cellCentre j z + siteOfCoords j h)
  exact (cellCentre_offset_injective hL.pos hh ho he).1.symm
theorem enclosingCell_refineSite_add (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top)
    (y : F.Site (j + 1)) {v : Lattice4} (hv : v ∈ centredCube F.blockSide) :
    enclosingCell (refineSite y + siteOfCoords j v) = enclosingCell y := by
  obtain ⟨q, hq, e⟩ := refineSite_add_offset_in_cell hodd.pos hj (exists_offset_from_enclosingCell hodd y) hv
  rw [e, enclosingCell_cellCentre_add hodd _ _ hq]
theorem enclosingCell_mem {S : Finset F.Cell} (hL : Odd F.blockSide) {j : ℕ} {x : F.Site j}
    (hx : x ∈ sitesOfCells S j) : enclosingCell x ∈ S := by
  obtain ⟨z, hz, h, hh, rfl⟩ := mem_sitesOfCells.mp hx; rwa [enclosingCell_cellCentre_add hL z h hh]
theorem sitesOfCells_iff_enclosingCell_mem (hL : Odd F.blockSide) {S : Finset F.Cell} {j : ℕ}
    {x : F.Site j} : x ∈ sitesOfCells S j ↔ enclosingCell x ∈ S :=
  ⟨enclosingCell_mem hL, fun h => mem_sitesOfCells.2 ⟨_, h, exists_offset_from_enclosingCell hL x⟩⟩
theorem _root_.YangMills.SharedProofs.bondsOver_self (hodd : Odd F.blockSide) (S : Finset F.Cell) (j : ℕ) :
    bondsOver S S j = innerBonds S j := by
  exact Finset.filter_true_of_mem fun b hb => BlockLines.enclosingCell_mem hodd (ChartCoordinates.innerBonds_ends hb).1
theorem mem_sitesOfCells_of_enclosingCell_mem {S B : Finset F.Cell} (hL : Odd F.blockSide) {j : ℕ}
    {x : F.Site j} (hx : x ∈ sitesOfCells S j) (hB : enclosingCell x ∈ B) : x ∈ sitesOfCells B j :=
  (sitesOfCells_iff_enclosingCell_mem hL).2 hB
theorem sitesOfCells_mono {B S : Finset F.Cell} (h : B ⊆ S) (j : ℕ) : sitesOfCells B j ⊆ sitesOfCells S j :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h
theorem innerBonds_mono {B S : Finset F.Cell} (h : B ⊆ S) (j : ℕ) : innerBonds B j ⊆ innerBonds S j := by
  intro b hb; obtain ⟨h₁, h₂⟩ := ChartCoordinates.innerBonds_ends hb
  exact ChartCoordinates.mem_innerBonds (sitesOfCells_mono h j h₁) (sitesOfCells_mono h j h₂)
theorem innerPlaquettes_mono {j : ℕ} {D S : Finset F.Cell} (h : D ⊆ S) {q : F.Site j × Fin 4 × Fin 4}
    (hq : q ∈ innerPlaquettes D j) : q ∈ innerPlaquettes S j := by
  obtain ⟨hp, hμν, hcor⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨sitesOfCells_mono h j h1, h2⟩, hμν, hcor.trans (sitesOfCells_mono h j)⟩

theorem corner_offset {j : ℕ} {p : F.Site j × Fin 4 × Fin 4} (hne : p.2.1 ≠ p.2.2) {x : F.Site j}
    (hx : x ∈ plaquetteCorners p) : ∃ a : Lattice4, x = p.1 + siteOfCoords j a ∧ ∀ i, a i = 0 ∨ a i = 1 := by
  have hbit (k i : Fin 4) : basisVector k i = 0 ∨ basisVector k i = 1 := by
    by_cases h : i = k <;> simp [basisVector, h]
  simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [siteOfCoords_zero, add_zero], fun i => Or.inl rfl⟩
  · exact ⟨_, rfl, hbit p.2.1⟩
  · exact ⟨_, rfl, hbit p.2.2⟩
  · refine ⟨basisVector p.2.1 + basisVector p.2.2, ?_, fun i => ?_⟩
    · rw [BlockAverages.siteOfCoords_add, add_assoc]; rfl
    · by_cases h : i = p.2.1
      · simp [basisVector, h, hne]
      · simpa [basisVector, h] using hbit p.2.2 i

theorem cellBall_subset (S : Finset F.Cell) (z : F.Cell) (r : ℕ) : cellBall S z r ⊆ S := Finset.filter_subset _ _
theorem cellBall_mono (S : Finset F.Cell) (z : F.Cell) {r r' : ℕ} (h : r ≤ r') : cellBall S z r ⊆ cellBall S z r' := by
  exact @fun y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2.trans h⟩
theorem mem_bondsOver_of_mem_innerBonds_cellBall (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) (j : ℕ)
    {b : F.Site j × Fin 4} (hb : b ∈ innerBonds (cellBall S z 1) j) : b ∈ bondsOver S (cellBall S z 3) j := by
  exact Finset.mem_filter.2 ⟨innerBonds_mono (cellBall_subset S z 1) j hb,
    cellBall_mono S z (by norm_num) (enclosingCell_mem hL (ChartCoordinates.innerBonds_ends hb).1)⟩
theorem card_le_of_cellSupDist_le (b : F.Cell) (r : ℕ) [DecidableEq F.Cell] (A : Finset F.Cell)
    (hA : ∀ z ∈ A, cellSupDist z b ≤ r) : A.card ≤ (2 * r + 1) ^ 4 := by
  have hsub : A ⊆ (centredCube (2 * r + 1)).image (fun h => b + siteOfCoords F.top h) := fun {z} hz => by
    refine Finset.mem_image.2 ⟨cellDisplacement b z, ?_, (PatchPoints.eq_add_siteOfCoords_cellDisplacement b z).symm⟩
    rw [PotentialMeans.mem_centredCube_odd_iff]
    intro i; rw [← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]
    exact (Finset.le_sup (f := fun i => ((z i - b i).valMinAbs).natAbs) (Finset.mem_univ i)).trans (hA z hz)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (card_centredCube ⟨r, rfl⟩))
theorem card_cellBall_le (S : Finset F.Cell) (z : F.Cell) (r : ℕ) : (cellBall S z r).card ≤ (2 * r + 1) ^ 4 := by
  refine card_le_of_cellSupDist_le z r _ fun y hy => ?_
  simpa only [cellSupDist_comm y z] using (Finset.mem_filter.1 hy).2
theorem card_cellBall_one_le (S : Finset F.Cell) (z : F.Cell) : (cellBall S z 1).card ≤ 81 := by simpa using card_cellBall_le S z 1
theorem sum_cellBall_le {S : Finset F.Cell} {z : F.Cell} {r : ℕ} {C B : ℝ} {f : F.Cell → ℝ}
    (hC : (2 * (r : ℝ) + 1) ^ 4 ≤ C) (hB : 0 ≤ B) (h : ∀ y ∈ cellBall S z r, f y ≤ B) :
    ∑ y ∈ cellBall S z r, f y ≤ C * B := by
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card_cellBall_le S z r) hC) hB
theorem card_sitesOfCells_le (hL : Odd F.blockSide) (B : Finset F.Cell) (j : ℕ) :
    (sitesOfCells B j).card ≤ B.card * (F.blockSide ^ (F.top - j)) ^ 4 := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => ?_
  exact Finset.card_image_le.trans_eq (card_centredCube hL.pow)
theorem card_sites_in_cell_le (hL : Odd F.blockSide) (c : F.Cell) (A : Finset (F.Site 0))
    (h : ∀ x ∈ A, enclosingCell x = c) : A.card ≤ (F.blockSide ^ F.top) ^ 4 := by
  have hsub : A ⊆ sitesOfCells {c} 0 := fun x hx =>
    (sitesOfCells_iff_enclosingCell_mem hL).mpr (Finset.mem_singleton.mpr (h x hx))
  simpa using (Finset.card_le_card hsub).trans (card_sitesOfCells_le hL {c} 0)
theorem card_pairs_from_sites_le {β : Type*} [Fintype β] (hL : Odd F.blockSide)
    {B : Finset F.Cell} {j : ℕ} {s : Finset (F.Site j × β)} (hs : ∀ c ∈ s, c.1 ∈ sitesOfCells B j) :
    s.card ≤ Fintype.card β * (B.card * (F.blockSide ^ (F.top - j)) ^ 4) := by
  have sub : s ⊆ sitesOfCells B j ×ˢ (Finset.univ : Finset β) :=
    fun c hc => Finset.mem_product.2 ⟨hs c hc, Finset.mem_univ _⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product, Finset.card_univ, mul_comm]; exact Nat.mul_le_mul_left _ (card_sitesOfCells_le hL B j)
theorem card_bonds_from_sites_le (hL : Odd F.blockSide) {B : Finset F.Cell} {j : ℕ} {s : Finset (F.Site j × Fin 4)}
    (hs : ∀ c ∈ s, c.1 ∈ sitesOfCells B j) : s.card ≤ 4 * (B.card * (F.blockSide ^ (F.top - j)) ^ 4) := by
  simpa only [Fintype.card_fin] using card_pairs_from_sites_le hL hs
theorem card_bondsOver_le (hodd : Odd F.blockSide) (S B : Finset F.Cell) (j : ℕ) :
    ((bondsOver S B j).card : ℝ) ≤ (4 * B.card : ℕ) * ((F.blockSide : ℝ) ^ (F.top - j)) ^ 4 := by
  have hc := card_bonds_from_sites_le (B := B) (s := bondsOver S B j) hodd fun b hb =>
    (sitesOfCells_iff_enclosingCell_mem hodd).2 (Finset.mem_filter.1 hb).2
  rw [← Nat.mul_assoc] at hc; exact_mod_cast hc
theorem card_innerBonds_le (hL : Odd F.blockSide) (B : Finset F.Cell) (j : ℕ) :
    (innerBonds B j).card ≤ 4 * (B.card * (F.blockSide ^ (F.top - j)) ^ 4) := card_bonds_from_sites_le hL fun _ hc => (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).1
theorem card_innerBonds_real_le (hL : Odd F.blockSide) {B : Finset F.Cell} {N : ℕ} (hB : B.card ≤ N) (j : ℕ) :
    ((innerBonds B j).card : ℝ) ≤ (4 * N : ℕ) * ((F.blockSide : ℝ) ^ (F.top - j)) ^ 4 := by
  have h := (card_innerBonds_le hL B j).trans
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right ((F.blockSide ^ (F.top - j)) ^ 4) hB))
  rw [← Nat.mul_assoc] at h; exact_mod_cast h
theorem card_innerBonds_le_five_mul_pow (hL : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81) (m : ℕ) :
    ((innerBonds D m).card : ℝ) ≤ (5 * (F.blockSide : ℝ) ^ (F.top - m)) ^ 4 := by
  have h := card_innerBonds_real_le hL hD m; norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith [pow_nonneg (pow_nonneg (Nat.cast_nonneg F.blockSide : 0 ≤ (F.blockSide : ℝ)) (F.top - m)) 4]
-- Lines
variable {j : ℕ}
theorem norm_adjointAction (g : UnitQuaternion) (w : ℍ[ℝ]) : ‖adjointAction g w‖ = ‖w‖ := by
  simp only [adjointAction, norm_mul, norm_coe_unitQuaternion, one_mul, mul_one]
theorem norm_parallelAverage_le (R : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ])
    (c : F.Site (j + 1) × Fin 4) : ‖parallelAverage R f c‖ ≤ (1 / (F.blockSide : ℝ) ^ 4) *
    ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide, ‖f (lineBond c h r).1 (lineBond c h r).2‖ := by
  apply _root_.YangMills.Construction.BlockAverages.NearBlockMean.norm_mean_le_offset
  exact fun _ _ _ => norm_sum_le_of_le _ fun _ _ => (norm_adjointAction _ _).le
/-- Weight ratios at most half the block side give a strict contraction in the
square norm. Both scalar averages and parallel averages satisfy the domination. -/
theorem sum_weighted_lineBlockAverage_sq_le {D : Finset F.Cell} (hj : j < F.top) (hodd : Odd F.blockSide)
    (f : F.Site j → Fin 4 → ℝ) (hf : ∀ x d, 0 ≤ f x d)
    (g : F.Site (j + 1) × Fin 4 → ℝ) (hg : ∀ c, 0 ≤ g c) (havg : ∀ c, g c ≤ lineBlockAverage f c)
    (W : (i : ℕ) → F.Site i → ℝ) (hW : ∀ i x, 0 < W i x)
    (hw : ∀ c : F.Site (j + 1) × Fin 4, ∀ h ∈ centredCube F.blockSide, ∀ r ∈ Finset.range F.blockSide,
      W (j + 1) c.1 ≤ (F.blockSide : ℝ) / 2 * W j (lineBond c h r).1) :
    ∑ c ∈ innerBonds D (j + 1), (W (j + 1) c.1 * g c) ^ 2 ≤
      1 / 4 * ∑ b ∈ innerBonds D j, (W j b.1 * f b.1 b.2) ^ 2 := by
  let u := fun x i => W j x * f x i
  have hu (x i) : 0 ≤ u x i := mul_nonneg (hW _ _).le (hf _ _)
  let A := (F.blockSide : ℝ) / 2
  have hterm (c : F.Site (j + 1) × Fin 4) : W (j + 1) c.1 * g c ≤ A * lineBlockAverage u c := by
    refine (mul_le_mul_of_nonneg_left (havg c) (hW _ _).le).trans ?_
    rw [lineBlockAverage_eq, lineBlockAverage_eq, mul_left_comm (W (j + 1) c.1), mul_left_comm A]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); simp only [Finset.mul_sum, u]
    refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun r hr => ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw c h hh r hr) (hf _ _)
  refine (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (mul_nonneg (hW _ _).le (hg c)) (hterm c) 2).trans ?_
  simp only [mul_pow A, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_lineBlockAverage_pow_le hj hodd _ subset_rfl u hu 2 (by decide))
    (sq_nonneg A)).trans_eq ?_
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  rw [← mul_assoc, show A ^ 2 * ((F.blockSide : ℝ) ^ 2 / (F.blockSide : ℝ) ^ 4) = 1 / 4 by unfold A; field_simp <;> ring]
-- Units
theorem coe_unitQuaternion_mul (a b : UnitQuaternion) :
    ((a * b : UnitQuaternion) : ℍ[ℝ]) = (a : ℍ[ℝ]) * (b : ℍ[ℝ]) := rfl
theorem adjointAction_sub (g : UnitQuaternion) (x y : ℍ[ℝ]) :
    adjointAction g (x - y) = adjointAction g x - adjointAction g y := by
  simp only [adjointAction, mul_sub, sub_mul]
theorem pureComponent_adjointAction (g : UnitQuaternion) (q : ℍ[ℝ]) :
    pureComponent (adjointAction g q) = adjointAction g (pureComponent q) := by
  have hs : star (adjointAction g q) = adjointAction g (star q) := by
    simp only [adjointAction, star_mul, coe_unitQuaternion_inv, star_star, mul_assoc]
  simp only [pureComponent, hs, ← adjointAction_sub]
  simp only [adjointAction, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
theorem norm_pureComponent_coe_le (g : UnitQuaternion) : ‖pureComponent (g : ℍ[ℝ])‖ ≤ ‖(g : ℍ[ℝ]) - 1‖ := by
  simpa only [pureComponent_sub, pureComponent_one, sub_zero] using norm_pureComponent_le ((g : ℍ[ℝ]) - 1)
theorem norm_adjointAction_sub_adjointAction_le (g h : UnitQuaternion) (q : ℍ[ℝ]) :
    ‖adjointAction g q - adjointAction h q‖ ≤ 2 * ‖(g : ℍ[ℝ]) - (h : ℍ[ℝ])‖ * ‖q‖ := by
  unfold adjointAction
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((h : ℍ[ℝ]) * q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])) _).trans ?_
  rw [← sub_mul, ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_mul, norm_mul, norm_coe_unitQuaternion,
    norm_coe_unitQuaternion, mul_one, one_mul, coe_unitQuaternion_inv, coe_unitQuaternion_inv, ← star_sub, norm_star]
  exact le_of_eq (by ring)
theorem norm_adjointAction_sub_le (m : UnitQuaternion) (x : ℍ[ℝ]) :
    ‖adjointAction m x - x‖ ≤ 2 * ‖(m : ℍ[ℝ]) - 1‖ * ‖x‖ := by
  simpa [adjointAction] using norm_adjointAction_sub_adjointAction_le m 1 x

/-- Changing four edge values changes the circulation by at most their total displacement. -/
theorem norm_circulation_le {E : Type*} [NormedAddCommGroup E] (a b c d a' b' c' d' : E) :
    ‖a + b - c - d‖ ≤ ‖a' + b' - c' - d'‖ + ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖ := by
  rw [show a + b - c - d = a' + b' - c' - d' + (a - a') + (b - b') - (c - c') - (d - d') by abel]
  exact (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)

theorem norm_conjugatedLoop_sub_le (T1 T2 T3 T4 : UnitQuaternion) (q1 q2 q3 q4 : ℍ[ℝ]) {κ : ℝ}
    (h1 : ‖(T1 : ℍ[ℝ]) - 1‖ ≤ κ) (h2 : ‖(T2 : ℍ[ℝ]) - 1‖ ≤ κ) (h3 : ‖(T3 : ℍ[ℝ]) - 1‖ ≤ κ)
    (h4 : ‖(T4 : ℍ[ℝ]) - 1‖ ≤ κ) : ‖(q1 + adjointAction T1 q2 - adjointAction (T1 * T2 * T3⁻¹) q3 -
    adjointAction (T1 * T2 * T3⁻¹ * T4⁻¹) q4) - (q1 + q2 - q3 - q4)‖ ≤ κ * (2 * ‖q2‖ + 6 * ‖q3‖ + 8 * ‖q4‖) := by
  have a1 : ‖((T1 * T2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ κ + κ := (norm_coe_mul_sub_one_le _ _).trans (add_le_add h1 h2)
  have a2 : ‖((T1 * T2 * T3⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ κ + κ + κ :=
    (norm_coe_mul_sub_one_le _ _).trans (add_le_add a1 (by rwa [norm_coe_inv_sub_one]))
  have a3 : ‖((T1 * T2 * T3⁻¹ * T4⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ κ + κ + κ + κ :=
    (norm_coe_mul_sub_one_le _ _).trans (add_le_add a2 (by rwa [norm_coe_inv_sub_one]))
  have bound (T : UnitQuaternion) (q : ℍ[ℝ]) {r : ℝ} (h : ‖(T : ℍ[ℝ]) - 1‖ ≤ r) :
      ‖adjointAction T q - q‖ ≤ 2 * r * ‖q‖ :=
    (norm_adjointAction_sub_le T q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _))
  rw [sub_sub_sub_comm, sub_sub_sub_comm (a := q1 + adjointAction T1 q2), add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (bound _ q2 h1) (bound _ q3 a2))) (bound _ q4 a3)).trans ?_)
  exact le_of_eq (by ring)
end YangMills.Construction.BlockLines

namespace YangMills.Construction.BlockAverages.LocalPartition
open YangMills.Construction.LatticeFractionalIntegration
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
def sumSqCutoff (S : Finset F.Cell) (z : F.Cell) (x : Lattice4) : ℝ := ∑ v ∈ localCellIndex S z, localCutoff F v x ^ 2
def weight (S : Finset F.Cell) (z : F.Cell) (v x : Lattice4) : ℝ := localCutoff F v x ^ 2 / sumSqCutoff S z x
theorem weight_nonneg (v x : Lattice4) : 0 ≤ weight S z v x :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem sum_weight_eq_one {x : Lattice4} (hx : 1 ≤ sumSqCutoff S z x) :
    ∑ v ∈ localCellIndex S z, weight S z v x = 1 := by
  simp only [weight]; rw [← Finset.sum_div]
  exact div_self (show sumSqCutoff S z x ≠ 0 by linarith)
theorem localCutoff_ne_zero_of_weight_ne_zero {v x : Lattice4} (h : weight S z v x ≠ 0) : localCutoff F v x ≠ 0 := fun h0 => by
  apply h; simp [weight, h0]
theorem cellPartition_eq_zero_of_cellCutoff_eq_zero {s : F.Site 0} {y : F.Cell} (h : cellCutoff s y = 0) :
    cellPartition S s y = 0 := by simp [cellPartition, h]
theorem coordinate_bound_of_localCutoff_ne_zero (hL : 0 < F.blockSide) {x v : Lattice4}
    (hv : localCutoff F v x ≠ 0) (i : Fin 4) :
    |x i - (GaugeMap.cellSideLength F - 1) / 2 - GaugeMap.cellSideLength F * v i| < GaugeMap.cellSideLength F := by
  exact abs_lt_cellSideLength_of_cutoff hL ((Finset.prod_ne_zero_iff.1 hv) i (Finset.mem_univ i))
theorem abs_sub_lt_two_of_localCutoff_ne_zero (hL : 0 < F.blockSide) {x v v' : Lattice4}
    (h1 : localCutoff F v x ≠ 0) (h2 : localCutoff F v' x ≠ 0) : ∀ i, |v' i - v i| < 2 := by
  let N := GaugeMap.cellSideLength F
  have hN : 0 < N := cellSideLength_pos (F := F) hL
  intro i; let A := x i - (N - 1) / 2 - N * v i; let B := x i - (N - 1) / 2 - N * v' i
  have ha : |A| < N := coordinate_bound_of_localCutoff_ne_zero hL h1 i
  have hb : |B| < N := coordinate_bound_of_localCutoff_ne_zero hL h2 i
  have hd : |A - B| < N * 2 := by linarith [abs_sub A B]
  have e : A - B = N * (v' i - v i) := by dsimp only [A, B]; ring
  rw [e, abs_mul, abs_of_pos hN] at hd; exact lt_of_mul_lt_mul_left hd hN.le
theorem one_le_sum_sq_cellCutoff (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {x : F.Site 0} (hx : x ∈ sitesOfCells S 0) : 1 ≤ ∑ y ∈ S, cellCutoff x y ^ 2 := by
  obtain ⟨y, hy, h, hh, rfl⟩ := mem_sitesOfCells.1 hx
  refine le_trans ?_ (Finset.single_le_sum (f := fun y' => cellCutoff (cellCentre 0 y + siteOfCoords 0 h) y' ^ 2)
    (fun _ _ => sq_nonneg _) hy)
  simp [cellCutoff_self hamb hodd y (h := h) (by simpa using hh)]
variable (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
section
include hamb hodd
theorem cellCutoff_patchSite_eq {x v : Lattice4}
    (hx : ∀ i, -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i < 21 * GaugeMap.cellSideLength F)
    (hv : v ∈ localCellIndex S z) : cellCutoff (GaugeMap.patchSite S z x) (localCell S z v) = localCutoff F v x := by
  exact cellCutoff_eq_localCutoff hamb hodd.pos (S := S) (z := z) hx (mem_localCellIndex.1 hv).1
theorem sum_sq_cellCutoff_eq {x : Lattice4} (hx : ∀ i, -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i <
    21 * GaugeMap.cellSideLength F) : ∑ y ∈ S, cellCutoff (GaugeMap.patchSite S z x) y ^ 2 = sumSqCutoff S z x := by
  rw [sum_eq_sum_localCellIndex hamb hodd (S := S) (z := z) hx _ (fun y _ h0 => by simp [h0])]
  exact Finset.sum_congr rfl fun v hv => by rw [cellCutoff_patchSite_eq hamb hodd (S := S) (z := z) hx hv]
theorem cellPartition_patchSite_eq {x v : Lattice4}
    (hx : ∀ i, -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i < 21 * GaugeMap.cellSideLength F)
    (hv : v ∈ localCellIndex S z) : cellPartition S (GaugeMap.patchSite S z x) (localCell S z v) = weight S z v x := by
  unfold cellPartition weight
  rw [sum_sq_cellCutoff_eq hamb hodd (S := S) (z := z) hx, cellCutoff_patchSite_eq hamb hodd (S := S) (z := z) hx hv]
theorem one_le_sumSqCutoff {x : Lattice4} (hr : ∀ i, -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i <
    21 * GaugeMap.cellSideLength F) (hs : GaugeMap.patchSite S z x ∈ sitesOfCells S 0) : 1 ≤ sumSqCutoff S z x := by
  simpa only [← sum_sq_cellCutoff_eq hamb hodd (S := S) (z := z) hr] using one_le_sum_sq_cellCutoff hamb hodd hs
end
theorem leadingFrame_zero {V : F.GaugeField F.top} {s : F.Site 0} {y : F.Cell}
    (hb : cellCutoff s y = 0) : leadingFrame S V s y = 0 := by
  simp [leadingFrame, cellPartition_eq_zero_of_cellCutoff_eq_zero (S := S) hb]
alias enclosingCell_cellCentre_add := _root_.YangMills.Construction.BlockLines.enclosingCell_cellCentre_add
alias enclosingCell_mem := _root_.YangMills.Construction.BlockLines.enclosingCell_mem
end YangMills.Construction.BlockAverages.LocalPartition

namespace YangMills.Construction.BlockAverages.MinimalCellShareSum
variable {F : BlockFrame} {S : Finset F.Cell}
theorem period_zero_ne_one (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (i : Fin 4) : F.period 0 i ≠ 1 := by
  unfold BlockFrame.period
  have hL : 1 ≤ F.blockSide ^ (F.top - 0) := Nat.one_le_pow _ _ hodd.pos
  rcases hamb with h | h
  · simp [h i]
  · nlinarith [h i]
theorem card_plaquetteCorners (hperiod : ∀ i, F.period 0 i ≠ 1) (x : F.Site 0) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (plaquetteCorners (x, μ, ν)).card = 4 := BlockAverages.card_plaquetteCorners_of_nonzero_axes x hμν
    (ZMod.one_eq_zero_iff.not.mpr (hperiod μ)) (ZMod.one_eq_zero_iff.not.mpr (hperiod ν))
theorem sum_plaquette_weights_eq_one (hperiod : ∀ i, F.period 0 i ≠ 1) (hodd : Odd F.blockSide)
    {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) [DecidableEq F.Cell] :
    ∑ Y ∈ S, ∑ x ∈ plaquetteCorners p, (if enclosingCell x = Y then (1 / 4 : ℝ) else 0) = 1 := by
  have hf := Finset.mem_filter.1 hp; rw [Finset.sum_comm]
  have e (x) (hx : x ∈ plaquetteCorners p) :
      ∑ Y ∈ S, (if enclosingCell x = Y then (1 / 4 : ℝ) else 0) = 1 / 4 := by
    rw [Finset.sum_ite_eq, if_pos (LocalPartition.enclosingCell_mem hodd (hf.2.2 hx))]
  rw [Finset.sum_congr rfl e, Finset.sum_const]; obtain ⟨x, μ, ν⟩ := p
  rw [card_plaquetteCorners hperiod x (ne_of_lt hf.2.1 : μ ≠ ν)]; norm_num
theorem sum_bond_weights_eq_one (hodd : Odd F.blockSide) {j : ℕ} {c : F.Site j × Fin 4}
    (hc : c ∈ innerBonds S j) [DecidableEq F.Cell] : ∑ Y ∈ S, ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
      (if enclosingCell (c.1 + unitStep j c.2) = Y then (1 / 2 : ℝ) else 0)) = 1 := by
  have hb := Finset.mem_filter.1 hc
  have h1 : c.1 ∈ sitesOfCells S j := (Finset.mem_product.1 hb.1).1
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
    if_pos (LocalPartition.enclosingCell_mem hodd h1), if_pos (LocalPartition.enclosingCell_mem hodd hb.2)]
  norm_num
theorem gaugedCellShare_of_not_mem (hodd : Odd F.blockSide) {a : ℝ} {Y : F.Cell} (hY : Y ∉ S) (X : F.FieldChain) (k : F.SiteGauge) :
    gaugedCellShare a S Y X k = 0 := by
  unfold gaugedCellShare
  have e1 (p) (hp : p ∈ innerPlaquettes S 0) :
      (∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => if_neg fun e => hY ?_
    exact e ▸ LocalPartition.enclosingCell_mem hodd ((Finset.mem_filter.1 hp).2.2 hx)
  have e2 (j) (c) (hc : c ∈ innerBonds S (j + 1)) : ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
      (if enclosingCell (c.1 + unitStep (j + 1) c.2) = Y then (1 / 2 : ℝ) else 0)) = 0 := by
    have hb := Finset.mem_filter.1 hc; rw [if_neg, if_neg]
    · simp
    · exact fun e => hY (e ▸ LocalPartition.enclosingCell_mem hodd hb.2)
    · exact fun e => hY (e ▸ LocalPartition.enclosingCell_mem hodd (Finset.mem_product.1 hb.1).1)
  rw [Finset.sum_eq_zero fun p hp => by rw [e1 p hp, zero_mul],
    Finset.sum_eq_zero (s := Finset.range F.top) fun j _ =>
      Finset.sum_eq_zero fun c hc => by rw [e2 j c hc, zero_mul]]
  simp
theorem gaugedChainAction_eq_sum (hperiod : ∀ i, F.period 0 i ≠ 1) (hodd : Odd F.blockSide)
    (a : ℝ) (X : F.FieldChain) (k : F.SiteGauge) : gaugedChainAction a S X k = ∑ Y ∈ S, gaugedCellShare a S Y X k := by
  unfold gaugedChainAction gaugedCellShare wilsonAction
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul, sum_plaquette_weights_eq_one hperiod hodd hp, one_mul]
  · congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_; rw [← Finset.sum_mul, sum_bond_weights_eq_one hodd hc, one_mul]
theorem gaugedChainAction_one (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) :
    gaugedChainAction a S X (fun _ _ => 1) = chainAction a S X := by
  simp [gaugedChainAction, chainAction, gaugedBlockFit, gaugedContourAverage, blockFit]
theorem gaugedCellShare_one (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (X : F.FieldChain) :
    gaugedCellShare a S Y X (fun _ _ => 1) = cellShare a S Y X := by
  simp [gaugedCellShare, cellShare, gaugedBlockFit, gaugedContourAverage, blockFit]
theorem chainAction_eq_sum (hperiod : ∀ i, F.period 0 i ≠ 1) (hodd : Odd F.blockSide) (a : ℝ) (X : F.FieldChain) :
    chainAction a S X = ∑ Y ∈ S, cellShare a S Y X := by
  simpa only [gaugedChainAction_one, gaugedCellShare_one] using
    gaugedChainAction_eq_sum (S := S) hperiod hodd a X (fun _ _ => 1)
theorem minimalAction_eq_sum (hLV : minimalChainExistenceStatement) {a : ℝ} (ha : 0 ≤ a)
    (hperiod : ∀ i, F.period 0 i ≠ 1) (hodd : Odd F.blockSide) (V : F.GaugeField F.top) :
    minimalAction a S F.top V = ∑ Y ∈ S, minimalCellShare a S Y V := by
  obtain ⟨X, hX, hval⟩ := (hLV F a S ha).2.2.2 V
  have hex : ∃ W, IsMinimalChain a S V W := ⟨X, hX⟩
  have hEq : chainAction a S X = chainAction a S hex.choose :=
    le_antisymm (hX.2 _ hex.choose_spec.1) (hex.choose_spec.2 _ hX.1)
  simp only [minimalCellShare, dif_pos hex]
  exact hval.symm.trans (hEq.trans (chainAction_eq_sum hperiod hodd a _))
end YangMills.Construction.BlockAverages.MinimalCellShareSum
end
