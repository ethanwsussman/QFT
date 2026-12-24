import YangMills.Minimizers.Chains.WeightsUpTheLevels
import YangMills.Response.Observables.MaxwellFormOfTheChain
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace YangMills.Construction.PathForms
open TorusFields WeightedResponses
namespace Offsets
open AbelianSecondOrder
variable {n : ℕ} [NeZero n]
private def siteAt (Y : TorusSite n) (v : Fin 4 → ℤ) : TorusSite n := fun i => Y i + ((v i : ℤ) : ZMod n)
open AxialIntegration (axisVec)
private theorem siteAt_add (Y : TorusSite n) (v : Fin 4 → ℤ) (i : Fin 4) :
    siteAt Y (v + axisVec i 1) = siteAt Y v + unitStep n i := funext fun j => by
  by_cases h : j = i <;> simp [siteAt, unitStep, axisVec, Pi.single_apply, h, add_assoc]
private theorem siteAt_period (Y : TorusSite n) (v : Fin 4 → ℤ) (i : Fin 4) :
    siteAt Y (v - axisVec i (n : ℤ)) = siteAt Y v := funext fun j => by
  by_cases h : j = i <;> simp [siteAt, axisVec, Pi.single_apply, h]
private def offset (Y x : TorusSite n) : Fin 4 → ℤ := fun i => (x i - Y i).valMinAbs
private theorem siteAt_offset (Y x : TorusSite n) : siteAt Y (offset Y x) = x := funext fun i => by
  simp [siteAt, offset, ZMod.coe_valMinAbs]
open LatticeFractionalIntegration (supNorm)
open LatticePaths (natAbs_le_supNorm)
private theorem supNorm_offset (Y x : TorusSite n) : supNorm (offset Y x) = supDist x Y := rfl
private theorem supDist_siteAt_le (Y : TorusSite n) (v : Fin 4 → ℤ) : supDist (siteAt Y v) Y ≤ supNorm v := by
  refine Finset.sup_le fun i _ => ?_; rw [(show siteAt Y v i - Y i = ((v i : ℤ) : ZMod n) from by simp [siteAt])]
  exact (BlockWeights.natAbs_valMinAbs_intCast_le (m := n) (v i)).trans (natAbs_le_supNorm v i)
private theorem offset_add_unitStep (Y x : TorusSite n) (i : Fin 4) :
    offset Y (x + unitStep n i) = offset Y x + axisVec i 1 -
      (if (x i - Y i).valMinAbs = ((n / 2 : ℕ) : ℤ) then axisVec i (n : ℤ) else 0) := funext fun j => by
  open Classical in rcases Decidable.em (j = i) with rfl | h
  · have hM := ZMod.valMinAbs_mem_Ioc (x j - Y j)
    have e1 : x j + unitStep n j j - Y j = (x j - Y j) + 1 := by simp [unitStep]; ring
    have e2 : ((x j - Y j).valMinAbs : ZMod n) = x j - Y j := ZMod.coe_valMinAbs _
    set m := (x j - Y j).valMinAbs with hmdef
    simp only [offset, Pi.sub_apply, Pi.add_apply, axisVec, Pi.single_eq_same, e1]
    rw [← hmdef, ZMod.valMinAbs_spec]
    simp only [ite_apply, axisVec, Pi.single_eq_same, Pi.zero_apply]; constructor
    · rw [← e2]
      split_ifs <;> push_cast <;> simp
    · obtain ⟨h1, h2⟩ := hM
      constructor <;> split_ifs <;> omega
  · simp [offset, unitStep, Pi.single_apply, h, axisVec, ite_apply]
open AxialIntegration
private def pathSum (Y : TorusSite n) (A : TorusBond n → ℝ) (v : Fin 4 → ℤ) : ℝ :=
  latticePathSum (fun u i => A (siteAt Y u, i)) v
private def gradDefect (Y : TorusSite n) (A : TorusBond n → ℝ) (v : Fin 4 → ℤ) (i : Fin 4) : ℝ :=
  A (siteAt Y v, i) - (pathSum Y A (v + axisVec i 1) - pathSum Y A v)
private def legPoint (k : Fin 4) (v : Fin 4 → ℤ) (s : ℤ) := leadingCoords v k.val + axisVec k s
private theorem supNorm_legPoint_le (k : Fin 4) (v : Fin 4 → ℤ) {s : ℤ} (hs : s.natAbs ≤ (v k).natAbs) :
    supNorm (legPoint k v s) ≤ supNorm v := by
  refine (LatticePaths.supNorm_le_iff _ _).mpr fun j => ?_
  by_cases h : j = k
  · subst j; simpa [legPoint, leadingCoords, axisVec] using hs.trans (natAbs_le_supNorm v k)
  · simp only [legPoint, Pi.add_apply, axisVec, Pi.single_eq_of_ne h, add_zero, leadingCoords]
    split_ifs
    · exact natAbs_le_supNorm v j
    · simp
private def stripCurl (Y : TorusSite n) (A : TorusBond n → ℝ) (v : Fin 4 → ℤ) (k i : Fin 4) : ℝ :=
  segmentSum (fun s => curl A (siteAt Y (legPoint k v s), k, i)) (v k)
private theorem gradDefect_eq (Y : TorusSite n) (A : TorusBond n → ℝ) (v : Fin 4 → ℤ) (i : Fin 4) :
    gradDefect Y A v i = ∑ k : Fin 4, if i < k then stripCurl Y A v k i else 0 := by
  have e := bond_add_latticePathSum_sub (fun u i => A (siteAt Y u, i)) v i
  simp only [latticeCurl, siteAt_add] at e
  rwa [gradDefect, show ∀ a b c : ℝ, a - (b - c) = a + c - b by intros; ring]
private def CurlRep (Y : TorusSite n) (K : ℝ) (R : ℕ) (f : (TorusBond n → ℝ) → ℝ) : Prop :=
  ∃ a : OrientedPlaquette n → ℝ, (∀ A, f A = ∑ p, a p * curl A p.1) ∧ ∑ p, |a p| ≤ K ∧
    ∀ p, a p ≠ 0 → supDist p.1.1 Y ≤ R
private theorem CurlRep.mono {Y : TorusSite n} {K K' : ℝ} {R R' : ℕ} {f : (TorusBond n → ℝ) → ℝ}
    (h : CurlRep Y K R f) (hK : K ≤ K') (hR : R ≤ R') : CurlRep Y K' R' f :=
  Exists.elim h fun a ⟨h1, ⟨h2, h3⟩⟩ => ⟨a, h1, h2.trans hK, fun p hp => (h3 p hp).trans hR⟩
private theorem CurlRep.congr {Y : TorusSite n} {K : ℝ} {R : ℕ} {f g : (TorusBond n → ℝ) → ℝ}
    (h : CurlRep Y K R f) (e : ∀ A, g A = f A) : CurlRep Y K R g := (funext e).symm ▸ h
private theorem CurlRep.zero (Y : TorusSite n) (R : ℕ) : CurlRep Y 0 R fun _ => 0 :=
  ⟨0, fun A => by simp, by simp, fun p hp => absurd rfl hp⟩
private theorem CurlRep.add {Y : TorusSite n} {K K' : ℝ} {R : ℕ} {f g : (TorusBond n → ℝ) → ℝ}
    (hf : CurlRep Y K R f) (hg : CurlRep Y K' R g) : CurlRep Y (K + K') R fun A => f A + g A := by
  obtain ⟨⟨a, h1, h2, h3⟩, ⟨b, k1, k2, k3⟩⟩ := hf, hg
  refine ⟨a + b, fun A => ?_, ?_, fun p hp => ?_⟩
  · simp only [h1, k1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · calc ∑ p, |(a + b) p| ≤ ∑ p, (|a p| + |b p|) := Finset.sum_le_sum fun p _ => abs_add_le _ _
      _ = ∑ p, |a p| + ∑ p, |b p| := Finset.sum_add_distrib
      _ ≤ K + K' := add_le_add h2 k2
  · by_cases h : a p = 0
    · exact k3 p (show b p ≠ 0 from fun h' => hp (by simp [h, h']))
    · exact h3 p h
private theorem CurlRep.neg {Y : TorusSite n} {K : ℝ} {R : ℕ} {f : (TorusBond n → ℝ) → ℝ}
    (hf : CurlRep Y K R f) : CurlRep Y K R fun A => - f A := by
  obtain ⟨a, h1, h2, h3⟩ := hf
  refine ⟨-a, fun A => ?_, by simpa using h2, fun p hp => h3 p fun h => hp (by simp [h])⟩
  simp only [h1, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
private theorem CurlRep.sub {Y : TorusSite n} {K K' : ℝ} {R : ℕ} {f g : (TorusBond n → ℝ) → ℝ}
    (hf : CurlRep Y K R f) (hg : CurlRep Y K' R g) : CurlRep Y (K + K') R fun A => f A - g A :=
  (hf.add hg.neg).congr fun A => sub_eq_add_neg _ _
private theorem CurlRep.single (Y x : TorusSite n) {k i : Fin 4} (h : k < i) {R : ℕ} (hR : supDist x Y ≤ R) :
    CurlRep Y 1 R fun A => curl A (x, k, i) := by
  classical
  let P : OrientedPlaquette n := ⟨(x, k, i), h⟩
  refine ⟨fun p => if p = P then 1 else 0, fun A => ?_, ?_, fun p hp => ?_⟩
  · simp [P]
  · simp [apply_ite (abs : ℝ → ℝ)]
  · have : p = P := Decidable.byContradiction fun hne => hp (if_neg hne)
    subst this; exact hR
private theorem CurlRep.primitive {Y : TorusSite n} {K : ℝ} {R : ℕ} (f : (TorusBond n → ℝ) → ℤ → ℝ) (t : ℤ)
    (h : ∀ s : ℤ, s.natAbs ≤ t.natAbs → CurlRep Y K R fun A => f A s) :
    CurlRep Y ((t.natAbs : ℝ) * K) R fun A => segmentSum (f A) t := by
  induction t using Int.induction_on with
  | zero =>
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul]
    exact (CurlRep.zero Y R).congr fun A => primitive_zero _
  | succ i ih =>
    rw [show ((i : ℤ) + 1).natAbs = (i : ℤ).natAbs + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ((ih fun s hs => h s (by omega)).add (h (i : ℤ) (by omega))).congr fun A => primitive_succ _ _
  | pred i ih =>
    rw [show (-(i : ℤ) - 1).natAbs = (-(i : ℤ)).natAbs + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ((ih fun s hs => h s (by omega)).sub (h (-(i : ℤ) - 1) le_rfl)).congr fun A => primitive_pred _ _
private theorem curlRep_stripCurl (Y : TorusSite n) (v : Fin 4 → ℤ) {k i : Fin 4} (h : i < k) :
    CurlRep Y (supNorm v : ℝ) (supNorm v) fun A => stripCurl Y A v k i := by
  have h1 := CurlRep.primitive (Y := Y) (K := 1) (R := supNorm v)
    (fun A s => curl A (siteAt Y (legPoint k v s), k, i)) (v k) fun s hs =>
      ((CurlRep.single Y _ h ((supDist_siteAt_le Y _).trans (supNorm_legPoint_le k v hs))).neg).congr
        fun A => by simp only [curl]; ring
  refine h1.mono ?_ le_rfl; rw [mul_one]; exact_mod_cast natAbs_le_supNorm v k
private theorem curlRep_gradDefect (Y : TorusSite n) (v : Fin 4 → ℤ) (i : Fin 4) :
    CurlRep Y (4 * (supNorm v : ℝ)) (supNorm v) fun A => gradDefect Y A v i := by
  have hk (k : Fin 4) : CurlRep Y (supNorm v : ℝ) (supNorm v)
      fun A => if i < k then stripCurl Y A v k i else 0 := by
    if h : i < k then simpa [h] using curlRep_stripCurl Y v h else ?neg
    · simp only [h, if_false]; exact (CurlRep.zero Y _).mono (Nat.cast_nonneg _) le_rfl
  have h4 := (((hk 0).add (hk 1)).add (hk 2)).add (hk 3)
  refine (h4.congr fun A => ?_).mono (by linarith) le_rfl; rw [gradDefect_eq, Fin.sum_univ_four]
private def periodJump (Y : TorusSite n) (A : TorusBond n → ℝ) (i : Fin 4) (w : Fin 4 → ℤ) : ℝ :=
  pathSum Y A w - pathSum Y A (w - axisVec i (n : ℤ))
private theorem periodJump_step (Y : TorusSite n) (A : TorusBond n → ℝ) (i j : Fin 4) (w : Fin 4 → ℤ) :
    periodJump Y A i (w + axisVec j 1) - periodJump Y A i w =
      gradDefect Y A (w - axisVec i (n : ℤ)) j - gradDefect Y A w j := by
  simp only [periodJump, gradDefect, siteAt_period, add_sub_right_comm w (axisVec j 1)]; ring
private def pastTop (n : ℕ) (i : Fin 4) : Fin 4 → ℤ := Pi.single i (((n / 2 : ℕ) : ℤ) + 1)
open LatticeFractionalIntegration
/-- Move the period jump across the other three coordinates along the same
staircase used to define the potential. Each step costs two gradient defects. -/
private theorem curlRep_periodJump (Y : TorusSite n) (v : Fin 4 → ℤ) (i : Fin 4) (hv : v i = ((n / 2 : ℕ) : ℤ)) :
    CurlRep Y (32 * ((supNorm v : ℝ) + 1) ^ 2) (supNorm v + 1)
      fun A => periodJump Y A i (v + axisVec i 1) - periodJump Y A i (pastTop n i) := by
  let z := Function.update v i 0
  have hz : supNorm z ≤ supNorm v := (LatticePaths.supNorm_le_iff _ _).mpr fun l => by
    by_cases hl : l = i
    · simp [z, hl]
    · simpa only [z, Function.update_of_ne hl] using natAbs_le_supNorm v l
  let J (A) (u : Lattice4) := periodJump Y A i (pastTop n i + u)
  have hstep (j : Fin 4) : CurlRep Y (8 * ((supNorm v : ℝ) + 1) ^ 2) (supNorm v + 1)
      fun A => segmentSum (fun s => latticeDifference (J A) (legPoint j z s) j) (z j) := by
    refine (CurlRep.primitive (Y := Y) (K := 8 * ((supNorm v : ℝ) + 1)) (R := supNorm v + 1)
      (fun A s => latticeDifference (J A) (legPoint j z s) j) (z j) ?_).mono ?_ le_rfl
    · intro s hs; let u := legPoint j z s
      have hu : u i = 0 := by
        by_cases hj : i = j
        · have : s = 0 := by simpa [z, ← hj] using hs
          simp [u, legPoint, ← hj, this, axisVec_zero, leadingCoords]
        · simp [u, legPoint, leadingCoords, axisVec, Pi.single_apply, hj, z]
      have bound (r : ℤ) (hr : r.natAbs ≤ supNorm v + 1) : CurlRep Y (4 * ((supNorm v : ℝ) + 1)) (supNorm v + 1)
            fun A => gradDefect Y A (Pi.single i r + u) j := by
        have hb : supNorm (Pi.single i r + u) ≤ supNorm v + 1 := by
          refine (LatticePaths.supNorm_le_iff _ _).mpr fun l => ?_
          by_cases h : l = i
          · simpa [h, hu] using hr
          · rw [Pi.add_apply, Pi.single_eq_of_ne h, zero_add]
            exact (natAbs_le_supNorm u l).trans ((supNorm_legPoint_le j z hs).trans (hz.trans (Nat.le_succ _)))
        exact (curlRep_gradDefect Y _ j).mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by norm_num)) hb
      have hvi := natAbs_le_supNorm v i; rw [hv] at hvi
      let m := ((n / 2 : ℕ) : ℤ) + 1
      refine (((bound (m - n) (by unfold m; omega)).sub (bound m (by unfold m; omega))).congr ?_).mono
        (by linarith) le_rfl
      intro A
      change periodJump Y A i (pastTop n i + (u + axisVec j 1)) - periodJump Y A i (pastTop n i + u) = _
      rw [← add_assoc, periodJump_step, add_sub_right_comm, pastTop, axisVec, ← Pi.single_sub]
    · have h : ((z j).natAbs : ℝ) ≤ supNorm v := by exact_mod_cast (natAbs_le_supNorm z j).trans hz
      nlinarith
  have e : pastTop n i + z = v + axisVec i 1 := funext fun l => by
    by_cases h : l = i
    · simp [h, pastTop, z, hv, axisVec, Pi.single_eq_same]
    · simp [pastTop, Pi.single_apply, z, h, axisVec]
  refine ((((hstep 0).add (hstep 1)).add (hstep 2)).add (hstep 3)).congr ?_ |>.mono (by linarith) le_rfl
  intro A
  have h := (latticePathSum_eq_staircaseSum (latticeDifference (J A)) z).trans
    (StaircaseHomotopy.staircaseSum_latticeDifference (J A) _ _)
  simp only [latticePathSum, Fin.sum_univ_four, J, e, add_zero] at h; exact h.symm
-- Remove the period per unit length before taking the gradient.  Its contribution
-- cancels on each edge except when the chosen representative wraps around.
private def periodRate (Y : TorusSite n) (A : TorusBond n → ℝ) (i : Fin 4) : ℝ := periodJump Y A i (pastTop n i) / n
private def tilt (Y : TorusSite n) (A : TorusBond n → ℝ) (x : TorusSite n) : ℝ :=
  ∑ i, periodRate Y A i * (offset Y x i : ℝ)
private theorem tilt_step (Y : TorusSite n) (A : TorusBond n → ℝ) (x : TorusSite n) (i : Fin 4) :
    tilt Y A (x + unitStep n i) - tilt Y A x = periodRate Y A i -
      if (x i - Y i).valMinAbs = ((n / 2 : ℕ) : ℤ) then periodJump Y A i (pastTop n i) else 0 := by
  unfold tilt; rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
  · rw [offset_add_unitStep]; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, axisVec, Pi.single_eq_same,
      Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_zero, periodRate] <;> field_simp <;> ring
  · intro j hji; simp [offset, unitStep, Pi.single_apply, hji]
private def potential (Y : TorusSite n) (A : TorusBond n → ℝ) (x : TorusSite n) : ℝ :=
  pathSum Y A (offset Y x) - tilt Y A x
private def correctedForm (Y : TorusSite n) (A : TorusBond n → ℝ) (c : TorusBond n) : ℝ :=
  A c - (potential Y A (c.1 + unitStep n c.2) - potential Y A c.1) - periodRate Y A c.2
private theorem curl_correctedForm (Y : TorusSite n) (A : TorusBond n → ℝ) (p : TorusPlaquette n) :
    curl (correctedForm Y A) p = curl A p := by
  obtain ⟨x, j, k⟩ := p
  have e : x + unitStep n j + unitStep n k = x + unitStep n k + unitStep n j := add_right_comm _ _ _
  simp only [curl, correctedForm, e]; ring
private theorem curlRep_correctedForm (Y : TorusSite n) (c : TorusBond n) :
    CurlRep Y (36 * (1 + (supDist c.1 Y : ℝ)) ^ 2) (supDist c.1 Y + 1) fun A => correctedForm Y A c := by
  obtain ⟨x, i⟩ := c
  show CurlRep Y (36 * (1 + (supDist x Y : ℝ)) ^ 2) (supDist x Y + 1) fun A => correctedForm Y A (x, i)
  have hstep (A) : correctedForm Y A (x, i) = gradDefect Y A (offset Y x) i +
        if (x i - Y i).valMinAbs = ((n / 2 : ℕ) : ℤ) then
          periodJump Y A i (offset Y x + axisVec i 1) - periodJump Y A i (pastTop n i)
        else 0 := by
    have ht := tilt_step Y A x i
    simp only [correctedForm, potential, gradDefect, siteAt_offset, offset_add_unitStep]
    by_cases hx : (x i - Y i).valMinAbs = ((n / 2 : ℕ) : ℤ)
    · simp only [if_pos hx, periodJump] at ht ⊢; linarith
    · simp only [if_neg hx, sub_zero] at ht ⊢; linarith
  have hg := (curlRep_gradDefect Y (offset Y x) i).mono (K' := 4 * (supNorm (offset Y x) : ℝ))
    (R' := supNorm (offset Y x) + 1) le_rfl (Nat.le_succ _)
  by_cases hx : (x i - Y i).valMinAbs = ((n / 2 : ℕ) : ℤ)
  · have hj := curlRep_periodJump Y (offset Y x) i hx
    refine ((hg.add hj).congr fun A => by simpa only [if_pos hx] using hstep A).mono ?_ le_rfl
    rw [supNorm_offset]; nlinarith
  · refine (hg.congr fun A => by simpa only [if_neg hx, add_zero] using hstep A).mono ?_ le_rfl
    rw [supNorm_offset]; nlinarith
end Offsets
open Offsets in
theorem exists_potential_add_constant {n : ℕ} [NeZero n] (A : TorusBond n → ℝ) (hA : ∀ p, curl A p = 0) :
    ∃ (φ : TorusSite n → ℝ) (v : Fin 4 → ℝ), ∀ b : TorusBond n, A b = (φ (b.1 + unitStep n b.2) - φ b.1) + v b.2 := by
  refine ⟨potential 0 A, periodRate 0 A, fun b => ?_⟩
  obtain ⟨a, ha, -, -⟩ := curlRep_correctedForm 0 b; have hz := ha A
  simp only [correctedForm, hA, mul_zero, Finset.sum_const_zero] at hz; linarith

open Offsets in
theorem pathFormCoefficients (n : ℕ) [NeZero n] (Y : TorusSite n) : ∃ co : TorusBond n → OrientedPlaquette n → ℝ,
      (∀ c, ∑ p : OrientedPlaquette n, |co c p| ≤ 36 * (1 + (supDist c.1 Y : ℝ)) ^ 2) ∧
      (∀ c p, co c p ≠ 0 → supDist p.1.1 Y ≤ supDist c.1 Y + 1) ∧ ∀ (A : TorusBond n → ℝ) (p : TorusPlaquette n),
        curl (fun c => ∑ p' : OrientedPlaquette n, co c p' * curl A p'.1) p = curl A p := by
  choose co h₁ h₂ h₃ using curlRep_correctedForm Y
  refine ⟨co, h₂, fun c p h => h₃ c p h, fun A p => ?_⟩
  have e : (fun c => ∑ p' : OrientedPlaquette n, co c p' * curl A p'.1) = correctedForm Y A :=
    funext fun c => (h₁ c A).symm
  exact e.symm ▸ curl_correctedForm Y A p
-- Along a path, the supported plaquettes lie within one extra lattice step.
theorem weightedPathRow {n : ℕ} [NeZero n] (Y : TorusSite n) (b : TorusBond n)
    (co : OrientedPlaquette n → ℝ) {K c : ℝ} (s : ℝ) (hc : 0 ≤ c)
    (hmass : ∑ p, |co p| ≤ K * (1 + (supDist b.1 Y : ℝ)) ^ 2)
    (hsupp : ∀ p, co p ≠ 0 → supDist p.1.1 Y ≤ supDist b.1 Y + 1) :
    ∑ p, |co p| * Real.exp (c * (s + (supDist p.1.1 Y : ℝ))) ≤
      K * (1 + (supDist b.1 Y : ℝ)) ^ 2 * Real.exp (c * (s + ((supDist b.1 Y : ℝ) + 1))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le); rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_; by_cases hz : co p = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by exact_mod_cast hsupp p hz)) hc)) (abs_nonneg _)
end YangMills.Construction.PathForms
end
