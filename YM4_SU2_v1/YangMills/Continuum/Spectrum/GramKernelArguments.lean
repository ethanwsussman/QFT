import YangMills.Continuum.Schwinger.PlateProductsAndConeSemigroup
import YangMills.Continuum.Spectrum.ShiftedTubesInLightConeCoordinates

open Complex (I)
noncomputable section
namespace YangMills.Construction.ForwardTube
variable {n n' : ℕ}
def realTuple (a : Fin n → RealPlane) : Fin n → ℂ × ℂ := fun i => embedPlane (a i)
/-- Reverse the left list and reflect it in the time mirror. -/
def gramPath (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) (i : Fin (n + n')) : ℂ × ℂ :=
  if h : (i : ℕ) < n then -tubeStar (x ⟨n - 1 - i, by omega⟩)
  else y ⟨i - n, by omega⟩
def gramKernelArgs (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) : Fin (n + n' - 1) → ℂ × ℂ :=
  fun k => gramPath x y ⟨k + 1, by omega⟩ - gramPath x y ⟨k, by omega⟩
def reflectAppend (a : Fin n → RealPlane) (b : Fin n' → RealPlane) : Fin (n + n') → RealPlane :=
  Fin.append (fun i => RealPlane.reflectFirst (a (Fin.rev i))) b
end YangMills.Construction.ForwardTube
end

namespace YangMills.Construction.ForwardTube
open ComplexConjugate
namespace GramKernelArgs
variable {n n' : ℕ}
alias lightConePlus_tubeStar := _root_.YangMills.Construction.EuclideanFunctionals.TubeSemigroup.lightConePlus_tubeStar_eq_conj
alias lightConeMinus_tubeStar := _root_.YangMills.Construction.EuclideanFunctionals.TubeSemigroup.lightConeMinus_tubeStar_eq_conj
theorem embedPlane_sub (p q : RealPlane) : embedPlane (p - q) = embedPlane p - embedPlane q := by simp [embedPlane]
theorem embedPlane_mem_iff (y : RealPlane) : embedPlane y ∈ forwardTube ↔ 0 < y 0 := by
  simp [forwardTube, lightConePlus, lightConeMinus, embedPlane]
theorem strictMono_of_succ {m : ℕ} (f : Fin m → ℝ)
    (h : ∀ (i : ℕ) (hi : i + 1 < m), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ m => exact Fin.strictMono_iff_lt_succ.2 fun i => h i.1 (by omega)
theorem mem_successiveDomain (a : Fin n → RealPlane) (ha : ∀ i, a i ∈ RealPlane.openRightHalf)
    (hm : StrictMono fun i => a i 0) : realTuple a ∈ successiveDomain n := by
  refine ⟨fun _ => (embedPlane_mem_iff _).2 (ha _), fun i hi => ?_⟩
  show embedPlane _ - embedPlane _ ∈ forwardTube; rw [← embedPlane_sub, embedPlane_mem_iff]
  have h : a ⟨i, by omega⟩ 0 < a ⟨i + 1, hi⟩ 0 := hm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  simpa [sub_pos] using h
theorem gramKernelArgs_realTuple (a : Fin n → RealPlane) (b : Fin n' → RealPlane)
    (k : Fin (n + n' - 1)) : gramKernelArgs (realTuple a) (realTuple b) k =
      embedPlane (RealPlane.successiveDifferences (reflectAppend a b) k) := by
  have he (i : Fin (n + n')) : gramPath (realTuple a) (realTuple b) i = embedPlane (reflectAppend a b i) := by
    induction i using Fin.addCases with
    | left i =>
      have hr : (⟨n - 1 - i, by omega⟩ : Fin n) = i.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
      simp only [gramPath, Fin.val_castAdd, dif_pos i.isLt, hr, reflectAppend, Fin.append_left]
      simp [tubeStar, realTuple, embedPlane, RealPlane.reflectFirst]
    | right i => simp [gramPath, reflectAppend, realTuple, show ¬ n + (i : ℕ) < n by omega]
  rw [gramKernelArgs, he, he, ← embedPlane_sub] <;> rfl
theorem imagBoost_tubeStar (s : ℝ) (v : ℂ × ℂ) : imagBoost s (tubeStar v) = tubeStar (imagBoost s v) := by
  refine eq_of_lightCone ?_ ?_
  · simp only [lightConePlus_imagBoost, lightConePlus_tubeStar, map_mul, Complex.conj_ofReal]
  · simp only [lightConeMinus_imagBoost, lightConeMinus_tubeStar, map_mul, Complex.conj_ofReal]
theorem gramKernelArgs_imagBoostTuple (s : ℝ) (x : Fin n → ℂ × ℂ) (y : Fin n' → ℂ × ℂ) (k : Fin (n + n' - 1)) :
    gramKernelArgs (imagBoostTuple s x) (imagBoostTuple s y) k = imagBoost s (gramKernelArgs x y k) := by
  have hneg (v) : imagBoost s (-v) = -imagBoost s v := (RotationRules.isLinearMap_complexBoost _).map_neg v
  have he (i : Fin (n + n')) : gramPath (imagBoostTuple s x) (imagBoostTuple s y) i = imagBoost s (gramPath x y i) := by
    unfold gramPath; split
    · rw [hneg, imagBoost_tubeStar] <;> rfl
    · rfl
  rw [gramKernelArgs, gramKernelArgs, he, he, imagBoost_sub]
end GramKernelArgs
end YangMills.Construction.ForwardTube

namespace YangMills.Construction.ForwardTube.ShiftedTubeCoords
open EuclideanFunctionals.TubeSemigroup (lightConePlus_re lightConeMinus_re)
theorem sub_timeTranslate_mem_forwardTube_iff (u : ℂ × ℂ) (s : ℝ) :
    u - timeTranslate s ∈ forwardTube ↔ (lightConePlus u).re > s ∧ (lightConeMinus u).re > s := by
  show (lightConePlus (u - timeTranslate s)).re > 0 ∧ (lightConeMinus (u - timeTranslate s)).re > 0 ↔ _
  simp only [lightConePlus_re, lightConeMinus_re, timeTranslate, Prod.fst_sub, Prod.snd_sub,
    Complex.sub_re, Complex.ofReal_re, sub_zero]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
end YangMills.Construction.ForwardTube.ShiftedTubeCoords

namespace YangMills.Construction.ForwardTube.GramArgsInShiftedTubes
open GramKernelArgs ShiftedTubeCoords
open EuclideanFunctionals.TubeSemigroup (lightConePlus_add lightConeMinus_add)
def Holds : Prop := ∀ (n m : ℕ) (η : ℝ), 0 < η → η ≤ 1 → 2 ≤ n + m →
    ∀ x ∈ shiftedForwardTube n η, ∀ y ∈ shiftedForwardTube m η, gramKernelArgs x y ∈ shiftedForwardTubePow (n + m - 1) η

private theorem shifted_difference {n m : ℕ} {η : ℝ} {x : Fin n → ℂ × ℂ} {y : Fin m → ℂ × ℂ}
    (hx : x ∈ shiftedForwardTube n η) (hy : y ∈ shiftedForwardTube m η)
    (k : Fin (n + m - 1)) : gramKernelArgs x y k - timeTranslate (η / 2) ∈ forwardTube := by
  obtain ⟨hx₀, hxs⟩ := hx; obtain ⟨hy₀, hys⟩ := hy
  simp only [sub_timeTranslate_mem_forwardTube_iff] at hx₀ hy₀ hxs hys ⊢
  have hk : (k : ℕ) < n + m - 1 := k.2
  have hsub (a b : ℂ × ℂ) : -tubeStar a - -tubeStar b = tubeStar (b - a) := by ext <;> simp [tubeStar] <;> ring
  rcases lt_trichotomy ((k : ℕ) + 1) n with h | h | h
  · have hidx : n - 1 - (k : ℕ) = n - 1 - ((k : ℕ) + 1) + 1 := by omega
    simp only [gramKernelArgs, gramPath, dif_pos h, dif_pos (show (k : ℕ) < n by omega),
      hsub, lightConePlus_tubeStar, lightConeMinus_tubeStar, Complex.conj_re, hidx]
    exact hxs (n - 1 - ((k : ℕ) + 1)) (by omega)
  · simp only [gramKernelArgs, gramPath, dif_neg (show ¬ (k : ℕ) + 1 < n by omega),
      dif_pos (show (k : ℕ) < n by omega), show (k : ℕ) + 1 - n = 0 by omega,
      show n - 1 - (k : ℕ) = 0 by omega, sub_neg_eq_add, lightConePlus_add,
      lightConeMinus_add, lightConePlus_tubeStar, lightConeMinus_tubeStar, Complex.add_re, Complex.conj_re]
    obtain ⟨hx₁, hx₂⟩ := hx₀ (by omega); obtain ⟨hy₁, hy₂⟩ := hy₀ (by omega)
    constructor <;> linarith
  · have hidx : (k : ℕ) + 1 - n = (k : ℕ) - n + 1 := by omega
    simp only [gramKernelArgs, gramPath, dif_neg (show ¬ (k : ℕ) + 1 < n by omega),
      dif_neg (show ¬ (k : ℕ) < n by omega), hidx]
    exact hys (k - n) (by omega)
theorem holds : Holds := by
  intro n m η _ _ _ x hx y hy
  exact Set.mem_univ_pi.2 fun k => ⟨_, shifted_difference hx hy k, add_sub_cancel _ _⟩

-- The zero shift gives strict time ordering of the reflected real tuple.
theorem reflectAppend_strictMono {n m : ℕ} {a : Fin n → RealPlane} {b : Fin m → RealPlane} (ha : realTuple a ∈
    successiveDomain n) (hb : realTuple b ∈ successiveDomain m) : StrictMono fun k => reflectAppend a b k 0 := by
  have ht : timeTranslate 0 = 0 := by ext <;> simp [timeTranslate]
  have zero_shift (j : ℕ) : shiftedForwardTube j 0 = successiveDomain j := by
    simp only [shiftedForwardTube, shiftedTuples, successiveDomain, zero_div, ht, sub_zero]
  rw [← zero_shift] at ha hb; refine strictMono_of_succ _ fun i hi => ?_
  have h := shifted_difference ha hb ⟨i, by omega⟩
  rw [gramKernelArgs_realTuple, zero_div, ht, sub_zero, embedPlane_mem_iff] at h
  simpa [RealPlane.successiveDifferences, sub_pos] using h
end YangMills.Construction.ForwardTube.GramArgsInShiftedTubes

namespace YangMills.Construction.ForwardTube.ShiftedTubeCoords
open EuclideanFunctionals.TubeSemigroup (lightConePlus_re lightConeMinus_re)
theorem mem_translate_image_iff (u : ℂ × ℂ) (s : ℝ) : u ∈ (fun w => timeTranslate s + w) '' forwardTube ↔
      (lightConePlus u).re > s ∧ (lightConeMinus u).re > s := by
  rw [← sub_timeTranslate_mem_forwardTube_iff]
  refine ⟨?_, fun h => ⟨u - timeTranslate s, h, add_sub_cancel _ _⟩⟩
  · rintro ⟨w, hw, rfl⟩; simpa using hw
theorem shiftedForwardTubePow_eq (q : ℕ) (η : ℝ) : shiftedForwardTubePow q η =
      {v | ∀ i, (lightConePlus (v i)).re > η / 2 ∧ (lightConeMinus (v i)).re > η / 2} := by
  ext v; unfold shiftedForwardTubePow translatedPower
  rw [Set.mem_univ_pi]; exact forall_congr' fun i => mem_translate_image_iff (v i) (η / 2)
theorem forwardTubePow_eq (q : ℕ) :
    forwardTubePow q = {v | ∀ i, (lightConePlus (v i)).re > 0 ∧ (lightConeMinus (v i)).re > 0} := by
  ext v; unfold forwardTubePow
  rw [Set.mem_univ_pi]; exact Iff.rfl
theorem shifted_subset {q : ℕ} {ε η : ℝ} (hle : ε ≤ η) : shiftedForwardTubePow q η ⊆ shiftedForwardTubePow q ε := by
  rw [shiftedForwardTubePow_eq, shiftedForwardTubePow_eq]; intro v hv i
  constructor <;> linarith [(hv i).1, (hv i).2]
theorem shifted_subset_forward {q : ℕ} {η : ℝ} (hη : 0 ≤ η) : shiftedForwardTubePow q η ⊆ forwardTubePow q := by
  rw [shiftedForwardTubePow_eq, forwardTubePow_eq]; intro v hv i
  constructor <;> linarith [(hv i).1, (hv i).2]
theorem margin_mem {q : ℕ} (hq : 1 ≤ q) (v : Fin q → ℂ × ℂ) (hv : v ∈ forwardTubePow q) :
    tubeMargin v ∈ Set.Ioc (0 : ℝ) 1 ∧ v ∈ shiftedForwardTubePow q (tubeMargin v) := by
    rw [forwardTubePow_eq] at hv
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hpos : 0 < tubeMargin v := lt_min one_pos (Finite.lt_ciInf_iff.2 fun i => lt_min (hv i).1 (hv i).2)
    refine ⟨⟨hpos, min_le_left _ _⟩, ?_⟩; rw [shiftedForwardTubePow_eq]
    intro i; apply lt_min_iff.mp
    exact (half_lt_self hpos).trans_le ((min_le_right _ _).trans (ciInf_le (Set.finite_range _).bddBelow i))
theorem re_lightConePlus_embedPlane (y : RealPlane) : (lightConePlus (embedPlane y)).re = y 0 := by
  simp [lightConePlus_re, embedPlane]
theorem re_lightConeMinus_embedPlane (y : RealPlane) :
    (lightConeMinus (embedPlane y)).re = y 0 := by simp [lightConeMinus_re, embedPlane]
theorem re_lightConePlus_conjPair (v : ℂ × ℂ) : (lightConePlus (conjPair v)).re = (lightConeMinus v).re := by
  simp [lightConePlus_re, lightConeMinus_re, conjPair]
theorem re_lightConeMinus_conjPair (v : ℂ × ℂ) : (lightConeMinus (conjPair v)).re = (lightConePlus v).re := by
  simp [lightConePlus_re, lightConeMinus_re, conjPair, sub_eq_add_neg]
theorem conjPair_sub (a b : ℂ × ℂ) : conjPair (a - b) = conjPair a - conjPair b := by simp [conjPair]
theorem conjTuple_conjTuple {p : ℕ} (x : Fin p → ℂ × ℂ) : conjTuple (conjTuple x) = x := funext fun i => by
  simp [conjTuple, conjPair]
theorem conjTuple_mem_shiftedForwardTube {p : ℕ} {η : ℝ} {x : Fin p → ℂ × ℂ}
    (hx : x ∈ shiftedForwardTube p η) : conjTuple x ∈ shiftedForwardTube p η := by
  simp only [shiftedForwardTube, shiftedTuples, Set.mem_setOf_eq, sub_timeTranslate_mem_forwardTube_iff] at hx ⊢
  obtain ⟨h₁, h₂⟩ := hx; refine ⟨fun h => ?_, fun i h => ?_⟩
  · simp only [conjTuple, re_lightConePlus_conjPair, re_lightConeMinus_conjPair]; exact ⟨(h₁ h).2, (h₁ h).1⟩
  · simp only [conjTuple, ← conjPair_sub, re_lightConePlus_conjPair, re_lightConeMinus_conjPair]
    exact ⟨(h₂ i h).2, (h₂ i h).1⟩
theorem embedPlaneTuple_mem_iff (p : ℕ) (η : ℝ) (y : Fin p → RealPlane) :
    embedPlaneTuple y ∈ shiftedForwardTube p η ↔ y ∈ orderedTimeTuples p η := by
  simp only [shiftedForwardTube, shiftedTuples, orderedTimeTuples, Set.mem_setOf_eq,
    sub_timeTranslate_mem_forwardTube_iff, embedPlaneTuple, ← GramKernelArgs.embedPlane_sub,
    re_lightConePlus_embedPlane, re_lightConeMinus_embedPlane, PiLp.sub_apply, and_self]
theorem orderedTimeTuples_nonempty (p : ℕ) {η : ℝ} (hη : 0 < η) : (orderedTimeTuples p η).Nonempty := by
  refine ⟨fun i => !₂[((i : ℕ) + 1 : ℝ) * η, 0], fun h => ?_, fun i h => ?_⟩ <;> simp
  · linarith
  · linarith
end YangMills.Construction.ForwardTube.ShiftedTubeCoords
