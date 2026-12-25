import Solution.Ultraviolet.FiniteSizeComparison.SpectralBuffer  import Mathlib.Algebra.BigOperators.Fin  import Mathlib.Data.List.Induction  import Mathlib.Data.List.OfFn  import Mathlib.Tactic
section
/-! Actual slab coordinates after guarded placement. Merge the residual interval with the first (guarded empty) full slab. The resulting cyclic partition has `S / h` pieces, total length `S`, first width `h
+ S % h`, and all other widths `h`. Every marked centre is assigned to a noninitial full slab with an explicit integer margin. The empty first piece contains an even subsegment of length at least `h - 1`.
No analytic estimate or compilation is used here. -/
set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  variable (S : ℕ) [NeZero S]
def gridWidth (h i : ℕ) : ℕ := if i = 0 then h + S % h else h
def gridCut (h i : ℕ) : ℕ := if i = 0 then 0 else S % h + i * h
def gridBase (h i : ℕ) : ZMod S := ((S / h * h + gridCut S h i : ℕ) : ZMod S)
@[simp] theorem gridWidth_zero (h : ℕ) : gridWidth S h 0 = h + S % h := by simp [gridWidth]
@[simp] theorem gridCut_zero (h : ℕ) : gridCut S h 0 = 0 := by simp [gridCut]
theorem gridCut_succ (h i : ℕ) : gridCut S h (i + 1) = gridCut S h i + gridWidth S h i := by open Classical in exact if hi : i = 0 then (by simp [gridCut, gridWidth, hi, Nat.add_comm]) else (by simp [gridCut, gridWidth, hi, Nat.add_mul, Nat.add_assoc])
theorem gridCut_end {h : ℕ} (hk : 0 < S / h) : gridCut S h (S / h) = S := by simp only [gridCut, if_neg hk.ne']; have he := Nat.div_add_mod' S h; omega
theorem gridBase_of_ne_zero {h i : ℕ} (hi : i ≠ 0) : gridBase S h i = ((i * h : ℕ) : ZMod S) := by simp only [gridBase, gridCut, if_neg hi, (show S / h * h + (S % h + i * h) = S + i * h by have := Nat.div_add_mod' S h; omega), Nat.cast_add, ZMod.natCast_self, zero_add]
theorem cast_mul_mem_boundaries {h j : ℕ} (hj : j ≤ S / h) : ((j * h : ℕ) : ZMod S) ∈ slabBoundaries S h := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
theorem val_lt_fullSlabs_of_not_residual {h : ℕ} {c : ZMod S} (hc : c ∉ slabResidual S h) : c.val < S / h * h := by by_contra! hbad; refine hc (Finset.mem_image.mpr ⟨(c.val:ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast hbad,?_⟩,by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val c⟩); have hv := ZMod.val_lt c; have he := Nat.div_add_mod' S h; omega
theorem le_val_of_not_first {h : ℕ} {c : ZMod S} (hc : c ∉ firstFullSlab S h) : h ≤ c.val := by by_contra h; apply hc; apply Finset.mem_image.mpr; exact ⟨(c.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val c⟩
/-- The index is the original full-grid index. The residual-first merge changes only slot zero, so this is also its index in the varied-width cyclic partition. -/
structure AssignedSlab (h r : ℕ) (c : ZMod S) where
  index : Fin (S / h)
  index_pos : 0 < index.val
  index_eq : index.val = c.val / h
  lower : index.val * h + r < c.val
  upper : c.val + r < (index.val + 1) * h
theorem assignedSlab_of_avoid {h r : ℕ} {c : ZMod S} (hh : 0 < h) (hres : c ∉ slabResidual S h) (hfirst : c ∉ firstFullSlab S h) (hboundary : ∀ z : ℤ, -(r : ℤ) ≤ z → z ≤ (r : ℤ) → c + (z : ZMod S) ∉ slabBoundaries S h) : Nonempty (AssignedSlab S h r c) := by
  have gap (j : ℕ) (hj : j ≤ S / h) : j*h + r < c.val ∨ c.val + r < j*h := by by_contra! he; let z : ℤ := (j*h : ℕ) - (c.val : ℤ); apply hboundary z (by dsimp [z]; omega) (by dsimp [z]; omega); rw [show c + (z : ZMod S) = ((j*h : ℕ) : ZMod S) by simp only [z,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]; abel]; exact cast_mul_mem_boundaries S hj
  let k := c.val / h; have hk : k < S / h := (Nat.div_lt_iff_lt_mul hh).2 (val_lt_fullSlabs_of_not_residual S hres)
  exact ⟨⟨⟨k,hk⟩,Nat.div_pos (le_val_of_not_first S hfirst) hh,rfl,(gap k hk.le).resolve_right (not_lt.mpr ((Nat.div_mul_le_self c.val h).trans (Nat.le_add_right _ _))),(gap (k+1) hk).resolve_left (not_lt.mpr ((show c.val < (k+1)*h from (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self k)).le.trans (Nat.le_add_right _ _)))⟩⟩
theorem AssignedSlab.base_eq {h r : ℕ} {c : ZMod S} (a : AssignedSlab S h r c) : gridBase S h a.index.val = ((a.index.val * h : ℕ) : ZMod S) := gridBase_of_ne_zero S a.index_pos.ne'
def AssignedSlab.localCoordinate {h r : ℕ} {c : ZMod S} (a : AssignedSlab S h r c) : ℕ := c.val - a.index.val * h
theorem AssignedSlab.localCoordinate_bounds {h r : ℕ} {c : ZMod S} (a : AssignedSlab S h r c) : r < a.localCoordinate S ∧ a.localCoordinate S + r < h := by obtain ⟨hl, hu⟩ := a.lower, a.upper; dsimp [AssignedSlab.localCoordinate]; rw [Nat.add_mul, one_mul] at hu; omega
theorem AssignedSlab.center_eq {h r : ℕ} {c : ZMod S} (a : AssignedSlab S h r c) : c = gridBase S h a.index.val + (a.localCoordinate S : ZMod S) := by
  rw [a.base_eq S, ← Nat.cast_add, (show a.index.val * h + a.localCoordinate S = c.val by have := a.lower; dsimp [AssignedSlab.localCoordinate]; omega), ZMod.natCast_zmod_val]
/-- Guarded placement now returns actual assigned slabs, rather than only nonmembership in forbidden sets. -/
theorem exists_assignedSlabs {n A q h : ℕ} (centres : Fin n → ZMod S) (hn : 0 < n) (hnq : 2*n < q) (hl : q*h ≤ S) (hu : S ≤ A*(q*h)) (hh : 4*(n*((A+1)*q+2)) ≤ h) : let r := slabMargin n (A+1) q h
    1 ≤ r ∧ S ≤ (8*A*q*(n*((A+1)*q+2))) * r ∧ ∃ t : ZMod S, Nonempty (∀ i : Fin n, AssignedSlab S h r (t + centres i)) := by
  classical
  obtain ⟨hr, hmac, t, ht⟩ := exists_translate_guarded S centres hn hnq hl hu hh; have hh0 : 0 < h := (by have : 0 < n*((A+1)*q+2) := (by positivity); omega); exact ⟨hr, hmac, t, ⟨fun i => Classical.choice (assignedSlab_of_avoid S hh0 (by simpa using (ht i 0 (by simp) (by simp)).1) (by simpa using (ht i 0 (by simp) (by simp)).2.2) (fun z hz hz' => (ht i z hz hz').2.1))⟩⟩
end YangMills.IndependenceOfTheSide.NearbyLattices.SlabPlacement  end  /-! Integer aspect bounds for one common pure anchor. These statements apply to every partially reflected rectangle, every marked replica, and the short vacuum period, with a single normalization exponent. -/  section  set_option autoImplicit false  namespace YangMills.IndependenceOfTheSide.NearbyLattices.AnchorGeometry
def replicaCount (L u : ℕ) := 2 * L ^ u
def fullWidth (L u k : ℕ) := L ^ (k-u)
theorem replicaCount_pos {L : ℕ} (hL : 0 < L) (u : ℕ) : 0 < replicaCount L u := by unfold replicaCount; positivity
theorem replicaCount_even (L u : ℕ) : Even (replicaCount L u) := by exact ⟨L^u, by simp [replicaCount, two_mul]⟩
theorem replica_product {L u k : ℕ} (hu : u ≤ k) : replicaCount L u * fullWidth L u k = 2 * L ^ k := by unfold replicaCount fullWidth; rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hu]
theorem exists_replicaCount_gt {L : ℕ} (hL : 1 < L) (n : ℕ) : ∃ u, 2*n < replicaCount L u := by refine ⟨n, ?_⟩; have := Nat.lt_pow_self (n := n) hL; dsimp [replicaCount]; omega
/-- The source anchor is below both nearby sizes, including the case M<N. -/ theorem anchor_below_both {N M P : ℕ} (hP : 2*P ≤ N) (hNM : N ≤ 2*M) : P ≤ N ∧ P ≤ M := by omega
theorem nearby_aspect {N M P L : ℕ} (hP : 2*P ≤ N) (hupper : N < (2*L)*P) (hNM : N ≤ 2*M) (hMN : M ≤ 2*N) : (P ≤ N ∧ N ≤ (4*L)*P) ∧ (P ≤ M ∧ M ≤ (4*L)*P) := by
  obtain ⟨hpN, hpM⟩ := anchor_below_both hP hNM; exact ⟨⟨hpN, by nlinarith⟩, ⟨hpM, by nlinarith⟩⟩
/-- The short spectral period is between one third and one times P. -/ theorem short_period_bounds {q H P : ℕ} (hprod : q*H = P) (hH : 2 ≤ H) : P ≤ 3*(q*(H/2)) ∧ q*(H/2) ≤ P := by
  subst P; rw [mul_left_comm 3 q]; exact ⟨Nat.mul_le_mul_left q (by omega),Nat.mul_le_mul_left q (Nat.div_le_self H 2)⟩
theorem replica_period_bounds {q H P C w : ℕ} (hprod : q*H = P) (hw : H ≤ w) (hupper : w ≤ C*P) : P ≤ q*w ∧ q*w ≤ (q*C)*P := by
  constructor; · { rw [← hprod]; exact Nat.mul_le_mul_left q hw }; · { simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hupper }
/-- The three extents used in the induction: an ordinary retained axis, a q-fold replica of a slab, and the short spectral vacuum period. -/ def DerivedExtent (P C q H x : ℕ) : Prop := (P ≤ x ∧ x ≤ C*P) ∨ (∃ w, H ≤ w ∧ w ≤ C*P ∧ x = q*w) ∨ x = q*(H/2)
theorem derivedExtent_bounds {P C q H x : ℕ} (hC : 1 ≤ C) (hq : 1 ≤ q) (hprod : q*H = P) (hH : 2 ≤ H) (hx : DerivedExtent P C q H x) : P ≤ 3*x ∧ x ≤ (q*C)*P := by have hCQ : C ≤ q*C := (by nlinarith); have hQC : 1 ≤ q*C := hC.trans hCQ; rcases hx with hx | ⟨w, hw, hwu, rfl⟩ | rfl; · { exact ⟨by omega, hx.2.trans (Nat.mul_le_mul_right P hCQ)⟩ }; · { obtain ⟨hlo, hhi⟩ := replica_period_bounds hprod hw hwu; exact ⟨by omega, hhi⟩ }; · { obtain ⟨hlo, hhi⟩ := short_period_bounds hprod hH; exact ⟨hlo, hhi.trans (by nlinarith)⟩ }
def normalizationExponent (L q C : ℕ) := Nat.clog L (max (6*L) (q*C))
theorem normalizationExponent_lower {L q C : ℕ} (hL : 1 < L) : 6*L ≤ L ^ normalizationExponent L q C ∧ q*C ≤ L ^ normalizationExponent L q C := by have hp := Nat.le_pow_clog hL (max (6*L) (q*C)); exact ⟨(le_max_left _ _).trans hp, (le_max_right _ _).trans hp⟩
/-- Common aspect exponent relative to the original cutoff N. The lower period bound also includes the shortened vacuum trace. -/ theorem common_integer_aspect {N P L q C : ℕ} (hL : 1 < L) (hPN : P ≤ N) (hNP : N ≤ (2*L)*P) (s : Fin 4 → ℕ) (hlo : ∀ j, P ≤ 3*s j) (hhi : ∀ j, s j ≤ (q*C)*P) : (∀ j, N ≤ s j * L ^ normalizationExponent L q C) ∧ ∀ j, s j ≤ N * L ^ normalizationExponent L q C := by
  obtain ⟨hlo',hhi'⟩ := normalizationExponent_lower (q:=q) (C:=C) hL
  refine ⟨fun j => (hNP.trans (Nat.mul_le_mul_left _ (hlo j))).trans (by rw [show 2*L*(3*s j) = s j*(6*L) by ring]; exact Nat.mul_le_mul_left _ hlo'),fun j => ((hhi j).trans (Nat.mul_le_mul_left _ hPN)).trans ?_⟩
  · rw [mul_comm (q*C)]; exact Nat.mul_le_mul_left _ hhi'
theorem all_derived_integer_aspects {N P L q C H : ℕ} (hL : 1 < L) (hC : 1 ≤ C) (hq : 1 ≤ q) (hprod : q*H = P) (hH : 2 ≤ H) (hPN : P ≤ N) (hNP : N ≤ (2*L)*P) (s : Fin 4 → ℕ) (hs : ∀ j, DerivedExtent P C q H (s j)) : (∀ j, N ≤ s j * L ^ normalizationExponent L q C) ∧ ∀ j, s j ≤ N * L ^ normalizationExponent L q C := by apply common_integer_aspect hL hPN hNP s; · { exact fun j => (derivedExtent_bounds hC hq hprod hH (hs j)).1 }; · { exact fun j => (derivedExtent_bounds hC hq hprod hH (hs j)).2 }
end YangMills.IndependenceOfTheSide.NearbyLattices.AnchorGeometry  namespace YangMills.GaugeGroups.IndependenceOfTheSide.NearbyLattices.WilsonNormalization
/-- Integer aspect bounds depend only on the four side lengths. -/ def Fits (N L d : ℕ) (s : Fin 4 → ℕ) : Prop := (∀ j, N ≤ s j * L ^ d) ∧ ∀ j, s j ≤ N * L ^ d
