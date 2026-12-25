import Solution.Response.Observables.MomentsOfTheFlow  import Solution.Response.Observables.ColdImageIsLinearProof  set_option autoImplicit false
namespace YangMills.Construction.FreeEnergies  open MeasureTheory  section  open TorusLumps TorusFields WeightedResponses ResponseInTheExpansion
noncomputable def functionSites (L : ℕ) [NeZero L] (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n] : Finset (TorusSite n) := weightSupportSites L s n (fineWeight f (fineSide L s n))
end  open TorusLumps WeightedResponses  end YangMills.Construction.FreeEnergies  namespace YangMills.Construction.ResponseInTheExpansion  open WeightedResponses TorusFields
open Classical TorusLumps in
theorem image_weightSupportSites {L : ℕ} [NeZero L] {t n : ℕ} [NeZero n] (f : PlaquetteWeight (fineSide L (t + 1) n)) : (weightSupportSites L t (n * L) f).image (parentBlock L) = weightSupportSites L (t + 1) n f := by ext Y; simp only [weightSupportSites, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, WeightedResponses.isPlaquetteAt_succ]; exact ⟨(by rintro ⟨y, ⟨p, hp, hf⟩, rfl⟩; exact ⟨p, ⟨y, rfl, hp⟩, hf⟩), (by rintro ⟨p, ⟨y, rfl, hp⟩, hf⟩; exact ⟨y, ⟨p, hp, hf⟩, rfl⟩)⟩
end YangMills.Construction.ResponseInTheExpansion  section  open MeasureTheory  namespace YangMills.Construction.TransfersOffTheWalk  open TorusFields TorusLumps WeightedResponses ResponseInTheExpansion
def SitesSeparated {n p : ℕ} (S : Fin p → Finset (TorusSite n)) (D : ℝ) : Prop := ∀ i j, i ≠ j → ∀ y ∈ S i, ∀ y' ∈ S j, D + 4 ≤ (supDist y y' : ℝ)
noncomputable def SeparatedAlongTower (ℓ : StepParameters) (x D : ℕ → ℝ) {p : ℕ} : (s n : ℕ) → [NeZero n] → (Fin p → PlaquetteWeight (fineSide ℓ.side s n)) → Prop
  | 0, _, _, _ => True
  | s + 1, n, _, h => (2 ^ 10 * (clusterRange (x s) : ℝ) ≤ D s ∧ 8 < D s ∧ SitesSeparated (fun i => weightSupportSites ℓ.side (s + 1) n (h i)) (D s)) ∧ SeparatedAlongTower ℓ x D s (n * ℓ.side) h
noncomputable def separationError (ℓ : StepParameters) (Cp C₀ : ℝ) (D : ℕ → ℝ) {p : ℕ} : (s n : ℕ) → [NeZero n] → (Fin p → PlaquetteWeight (fineSide ℓ.side s n)) → ℝ
  | 0, _, _, _ => 0
  | s + 1, n, _, h => separationError ℓ Cp C₀ D s (n * ℓ.side) h + Cp * (∑ i, ((weightSupportSites ℓ.side s (n * ℓ.side) (h i)).card : ℝ)) ^ 2 * Real.exp (-(ℓ.rt * D s / 2 ^ 8)) * ∏ i, (4 * C₀ * ((weightSupportSites ℓ.side s (n * ℓ.side) (h i)).card : ℝ))
end YangMills.Construction.TransfersOffTheWalk  end  section  open scoped Classical  namespace YangMills.Construction.HullTrees  open MeasureTheory TorusFields TorusLumps  noncomputable section  variable {n : ℕ}
def hullClass (r : ℕ) (Y : Finset (TorusSite n)) (y : TorusSite n) : Finset (TorusSite n) := Y.filter (ChainConnected r Y y)
def box [NeZero n] (y : TorusSite n) (m : ℕ) : Finset (TorusSite n) := thickening m {y}
theorem mem_box_iff [NeZero n] {z q : TorusSite n} {m : ℕ} : q ∈ box z m ↔ supDist q z ≤ m := by simp [box, TorusFields.mem_thickening]
def Separated (d : ℕ) (S : Finset (TorusSite n)) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ supDist a b
