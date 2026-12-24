import YangMills.Gibbs.Fields.GaugeFieldsAndStates
noncomputable section
open Set
open scoped Pointwise
open MeasureTheory
open scoped Matrix

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
def signedUnitVectors : Set AmbientSpace := {x | ∃ μ : Fin 4, x = Pi.single μ 1 ∨ x = -Pi.single μ 1}
def hyperoctahedralLinearGroup : Subgroup (AmbientSpace ≃ₗ[ℝ] AmbientSpace) where
  carrier := {w | w '' signedUnitVectors = signedUnitVectors}
  mul_mem' := by
    intro w w' hw hw'; change (fun x => w (w' x)) '' signedUnitVectors = signedUnitVectors
    rw [← image_image (fun x => w x) (fun x => w' x), hw', hw]
  one_mem' := show (fun x => x) '' signedUnitVectors = signedUnitVectors by
    simp
  inv_mem' := by
    intro w hw; change w.symm '' signedUnitVectors = signedUnitVectors
    conv_lhs => rw [← (show w '' signedUnitVectors = signedUnitVectors from hw)]
    rw [image_image]; simp
theorem LatticeSymmetryGroup.signedUnitVectors_finite : signedUnitVectors.Finite := by
  refine (Set.finite_range fun p : Fin 4 × Bool =>
    (if p.2 then Pi.single p.1 1 else -Pi.single p.1 1 : AmbientSpace)).subset ?_
  rintro x ⟨μ, rfl | rfl⟩
  · exact ⟨(μ, true), by simp⟩
  · exact ⟨(μ, false), by simp⟩
theorem signed_axes (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace) (hw : w ∈ hyperoctahedralLinearGroup) : ∃ σ : Fin 4 → Fin 4,
    Function.Injective σ ∧ ∀ i, w (Pi.single i 1) = Pi.single (σ i) 1 ∨ w (Pi.single i 1) = -Pi.single (σ i) 1 := by
  have hm (i : Fin 4) : w (Pi.single i 1) ∈ signedUnitVectors :=
    (show w '' signedUnitVectors = signedUnitVectors from hw) ▸ mem_image_of_mem w ⟨i, Or.inl rfl⟩
  choose σ hσ using hm
  suffices hi : Function.Injective σ from ⟨σ, hi, hσ⟩
  intro i j hij; have h := hσ i; rw [hij] at h
  have hij' : w (Pi.single i 1) = w (Pi.single j 1) ∨ w (Pi.single i 1) = w (-Pi.single j 1) := by
    rw [map_neg]
    rcases h with h | h <;> rcases hσ j with e | e <;> simp [h, e]
  by_contra hne
  rcases hij' with h' | h' <;>
    have hc := congrFun (w.injective h') i <;> simp [Pi.single_eq_of_ne hne] at hc
def latticeMotion (w : AmbientSpace ≃ₗ[ℝ] AmbientSpace) (v : LatticePoint a)
    (x : AmbientSpace) : AmbientSpace := w x + v
def affineHyperoctahedralMaps (a : ℝ) : Set (AmbientSpace → AmbientSpace) :=
  {f | ∃ w ∈ hyperoctahedralLinearGroup, ∃ v : LatticePoint a, f = latticeMotion w v}
def scaledCube (a : ℝ) (q : ℕ) : Set AmbientSpace := a • Set.pi univ fun _ => Icc (-(q : ℝ)) q
theorem mem_centeredCube (ha : 0 < a) (q : ℕ) (x : AmbientSpace) :
    x ∈ scaledCube a q ↔ ∀ μ, -((q : ℝ) * a) ≤ x μ ∧ x μ ≤ (q : ℝ) * a := by
  rw [scaledCube, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', Set.mem_univ_pi]
  simp only [mem_Icc, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀' ha, inv_mul_le_iff₀' ha, neg_mul]
theorem norm_sum_le_card_bound {ι E : Type*} [NormedAddCommGroup E] {M : ℝ}
    (f : ι → E) (s : Finset ι) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ (s.card:ℝ)*M := by
  simpa using (norm_sum_le _ f).trans (Finset.sum_le_card_nsmul s (fun i => ‖f i‖) M h)

/-- For sets of equal size it suffices to count one side of the boundary. -/
theorem norm_sum_sub_sum_le_boundary {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    {s t : Finset ι} {M D : ℝ} (f : ι → E) (h : ∀ i, ‖f i‖ ≤ M) (hm : 0 ≤ M)
    (he : s.card = t.card) (hd : ((s \ t).card : ℝ) ≤ D) : ‖(∑ i ∈ s, f i) - ∑ i ∈ t, f i‖ ≤ 2 * D * M := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sum_le_card_bound f _ (fun i _ => h i))
    (norm_sum_le_card_bound f _ (fun i _ => h i))).trans ?_)
  rw [Finset.card_sdiff_comm he.symm, ← add_mul, ← two_mul]; gcongr

def IsLatticeState (ρ : Measure (GaugeField a)) : Prop := IsProbabilityMeasure ρ
def stateEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Measure (GaugeField a)) (Ψ : GaugeField a → E) : E := ∫ U, Ψ U ∂ρ
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
abbrev refinedSpacing (L K : ℕ) : ℝ := PeriodicLattice.meshSize L (K : ℤ)
abbrev RefinedGaugeField (L K : ℕ) : Type := GaugeField (refinedSpacing L K)
abbrev LatticeCutoffPlaquette (L K : ℕ) : Type := ElementaryPlaquette (PeriodicLattice.meshSize L (K : ℤ))

variable {a : ℝ}
def LatticeSymmetry.imageSet (r : LatticeSymmetry a) (S : Set AmbientSpace) : Set AmbientSpace := r.toFun '' S
def ElementaryPlaquette.LiesInPlane (p : ElementaryPlaquette a) (μ κ : Fin 4) : Prop :=
  (p.lowAxis = μ ∧ p.highAxis = κ) ∨ (p.lowAxis = κ ∧ p.highAxis = μ)
end YangMills.Construction.InfiniteLattice
