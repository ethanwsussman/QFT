import YangMills.Polymers.Contours.EffectiveDensityOfAStep
namespace YangMills.Construction
open TorusFields TorusLumps
namespace TorusFields
variable {n : ℕ} [NeZero n]
theorem natAbs_valMinAbs_intCast_le (e : ℤ) : ((e : ZMod n).valMinAbs).natAbs ≤ e.natAbs := by
  apply ZMod.natAbs_min_of_le_div_two n _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)
theorem supDist_le_iff (x y : TorusSite n) (m : ℕ) :
    supDist x y ≤ m ↔ ∀ i, ((x i - y i).valMinAbs).natAbs ≤ m := by simp [supDist, Finset.sup_le_iff]
theorem supDist_comm (x y : TorusSite n) : supDist x y = supDist y x := by
  refine Finset.sup_congr rfl fun i _ => ?_; rw [← neg_sub (x i) (y i), ZMod.natAbs_valMinAbs_neg]
theorem supDist_self (x : TorusSite n) : supDist x x = 0 := by simp [supDist]
theorem exists_offset_of_supDist (x z : TorusSite n) :
    ∃ e : Fin 4 → ℤ, z = x + siteOfInt e ∧ ∀ i, (e i).natAbs ≤ supDist x z := by
  refine ⟨fun i => (z i - x i).valMinAbs, funext fun i => by simp [siteOfInt], fun i => ?_⟩
  · rw [supDist_comm]; exact Finset.le_sup (f := fun i => ((z i - x i).valMinAbs).natAbs) (Finset.mem_univ i)
theorem supDist_add_siteOfInt_le (x : TorusSite n) (e : Fin 4 → ℤ) (m : ℕ)
    (he : ∀ i, (e i).natAbs ≤ m) : supDist x (x + siteOfInt e) ≤ m := by
  rw [supDist_comm, supDist_le_iff]
  intro i; simpa [siteOfInt] using (natAbs_valMinAbs_intCast_le (n := n) (e i)).trans (he i)
omit [NeZero n] in
theorem siteOfInt_add (e e' : Fin 4 → ℤ) :
    (siteOfInt (e + e') : TorusSite n) = siteOfInt e + siteOfInt e' := funext fun i => by
  simp [siteOfInt]
theorem supDist_triangle (x y z : TorusSite n) : supDist x z ≤ supDist x y + supDist y z := by
  refine (supDist_le_iff _ _ _).mpr fun i => ?_; rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add ((supDist_le_iff x y _).mp le_rfl i) ((supDist_le_iff y z _).mp le_rfl i)))
theorem supDist_triangle_left (x y z : TorusSite n) : supDist x z ≤ supDist y x + supDist y z := by
  rw [supDist_comm y x]; exact supDist_triangle x y z
theorem supDist_triangle_right (x y z : TorusSite n) : supDist x z ≤ supDist x y + supDist z y := by
  rw [supDist_comm z y]; exact supDist_triangle x y z
theorem supDist_via_pair (x y w z : TorusSite n) : supDist x z ≤ supDist y x + (supDist y w + supDist w z) :=
  (supDist_triangle_left x y z).trans (Nat.add_le_add_left (supDist_triangle y w z) _)
theorem supDist_add_le_of_offsetInBox {m : ℕ} [NeZero m] (y : TorusSite m) {h : Fin 4 → ℤ} {k : ℕ}
    (hb : OffsetInBox k h) : _root_.YangMills.Construction.TorusFields.supDist y (y + siteOfInt h) ≤ k :=
  supDist_add_siteOfInt_le y h k fun i => by
    have : ((h i).natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact hb i
    exact_mod_cast this
theorem exists_midpoint (x z : TorusSite n) (m : ℕ) (h : supDist x z ≤ 2 * m) :
    ∃ v : TorusSite n, supDist x v ≤ m ∧ supDist v z ≤ m := by
  obtain ⟨e, he, hb⟩ := exists_offset_of_supDist x z
  refine ⟨x + siteOfInt fun i => e i / 2, supDist_add_siteOfInt_le _ _ _ fun i => ?_, ?_⟩
  · have := hb i; omega
  · have hz : z = (x + siteOfInt fun i => e i / 2) + siteOfInt fun i => e i - e i / 2 := by
      rw [add_assoc, ← siteOfInt_add, he]; congr 2
      funext i; simp
    refine hz.symm ▸ supDist_add_siteOfInt_le _ _ _ fun i => ?_
    have := hb i; omega
theorem mem_thickening (m : ℕ) (X : Finset (TorusSite n)) (z : TorusSite n) :
    z ∈ thickening m X ↔ ∃ x ∈ X, supDist z x ≤ m := by
  classical
  simp [thickening]
theorem supDist_add_unitStep_le (x : TorusSite n) (i : Fin 4) : supDist x (x + unitStep n i) ≤ 1 := by
  have : unitStep n i = (siteOfInt (Pi.single i 1) : TorusSite n) := funext fun k => by
    by_cases hk : k = i <;> simp [siteOfInt, unitStep, hk]
  refine this.symm ▸ supDist_add_siteOfInt_le _ _ _ fun k => ?_
  by_cases hk : k = i <;> simp [hk]
theorem sum_bonds_fst_eq_four_mul (f : TorusSite n → ℝ) : ∑ b : TorusBond n, f b.1 = 4 * (∑ x : TorusSite n, f x) := by
  rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul, Finset.mul_sum]
end TorusFields
theorem ClusterExpansionOfAStep.supDist_le_half_card {m : ℕ} [NeZero m] (x y : TorusSite m) :
    supDist x y ≤ m / 2 := (supDist_le_iff _ _ _).mpr fun i => ZMod.natAbs_valMinAbs_le _
theorem TorusFields.two_mul_supDist_le {m : ℕ} [NeZero m] (x y : TorusSite m) : 2 * supDist x y ≤ m := by
  have := ClusterExpansionOfAStep.supDist_le_half_card x y; omega
namespace TorusLumps
variable {n : ℕ} [NeZero n] {r : ℕ} {Y : Finset (TorusSite n)}
theorem chainConnected_symm {y z : TorusSite n} (h : ChainConnected r Y y z) : ChainConnected r Y z y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by rw [supDist_comm]; exact hs.2.2⟩ ih
theorem chainConnected_of_supDist_le {y z : TorusSite n} (hy : y ∈ Y) (hz : z ∈ Y)
    (h : supDist y z ≤ r) : ChainConnected r Y y z := Relation.ReflTransGen.single ⟨hy, hz, h⟩
open Classical in
theorem mem_chainComponents {X : Finset (TorusSite n)} :
    X ∈ chainComponents r Y ↔ ∃ y ∈ Y, X = Y.filter (ChainConnected r Y y) := by
  simp only [chainComponents, Finset.mem_image, eq_comm (a := X)]
open Classical in
theorem eq_filter_of_mem_chainComponents {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r Y)
    {z : TorusSite n} (hz : z ∈ X) : X = Y.filter (ChainConnected r Y z) := by
  obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hX
  obtain ⟨hzY, hyz⟩ := Finset.mem_filter.mp hz
  ext u; simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun h => (chainConnected_symm hyz).trans h, fun h => hyz.trans h⟩
open Classical in
theorem subset_of_mem_chainComponents {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r Y) : X ⊆ Y := by
  obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hX; exact Finset.filter_subset _ _
section Restriction
variable {A B : Finset (TorusSite n)}
theorem chainConnected_mono {y z : TorusSite n} (hAB : A ⊆ B) (h : ChainConnected r A y z) :
    ChainConnected r B y z := Relation.ReflTransGen.mono (fun _ _ hs => ⟨hAB hs.1, hAB hs.2.1, hs.2.2⟩) y z h
open Classical
variable {S P X : Finset (TorusSite n)}
theorem chainConnected_of_closed (hsep : ∀ u ∈ P, ∀ v ∈ S, supDist u v ≤ r → v ∈ P)
    {y z : TorusSite n} (hy : y ∈ P) (h : ChainConnected r S y z) : z ∈ P ∧ ChainConnected r P y z := by
  induction h with
  | refl => exact ⟨hy, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    have hv := hsep _ ih.1 _ hs.2.1 hs.2.2; exact ⟨hv, ih.2.tail ⟨ih.1, hv, hs.2.2⟩⟩
variable (hPS : P ⊆ S) (hsep : ∀ u ∈ P, ∀ v ∈ S, supDist u v ≤ r → v ∈ P)
include hPS hsep
theorem filter_chainConnected_eq_of_closed {y : TorusSite n} (hy : y ∈ P) :
    S.filter (ChainConnected r S y) = P.filter (ChainConnected r P y) := by
  ext z; simp only [Finset.mem_filter]
  exact ⟨fun h => chainConnected_of_closed hsep hy h.2, fun h => ⟨hPS h.1, chainConnected_mono hPS h.2⟩⟩
theorem mem_chainComponents_of_closed (hX : X ∈ chainComponents r P) : X ∈ chainComponents r S := by
  obtain ⟨y, hy, rfl⟩ := mem_chainComponents.mp hX
  exact mem_chainComponents.mpr ⟨y, hPS hy, (filter_chainConnected_eq_of_closed hPS hsep hy).symm⟩
theorem restrict_chainComponents_of_closed (hX : X ∈ chainComponents r S)
    {y : TorusSite n} (hy : y ∈ X) (hp : y ∈ P) : X ∈ chainComponents r P := mem_chainComponents.mpr
    ⟨y, hp, (eq_filter_of_mem_chainComponents hX hy).trans (filter_chainConnected_eq_of_closed hPS hsep hp)⟩
end Restriction
open Classical in
theorem chainConnected_of_mem_chainComponents {X : Finset (TorusSite n)}
    (hX : X ∈ chainComponents r Y) {z z' : TorusSite n} (hz : z ∈ X) (hz' : z' ∈ X) : ChainConnected r Y z z' := by
  rw [eq_filter_of_mem_chainComponents hX hz] at hz'; exact (Finset.mem_filter.mp hz').2
open Classical in
theorem mem_of_chainConnected_of_mem_chainComponents {X : Finset (TorusSite n)} (hX : X ∈ chainComponents r Y)
    {z z' : TorusSite n} (hz : z ∈ X) (hz' : z' ∈ Y) (h : ChainConnected r Y z z') : z' ∈ X := by
  rw [eq_filter_of_mem_chainComponents hX hz]; exact Finset.mem_filter.mpr ⟨hz', h⟩
open Classical in
theorem eq_of_chainConnected_of_mem_chainComponents {X X' : Finset (TorusSite n)}
    (hX : X ∈ chainComponents r Y) (hX' : X' ∈ chainComponents r Y)
    {z z' : TorusSite n} (hz : z ∈ X) (hz' : z' ∈ X') (h : ChainConnected r Y z z') : X = X' := by
  suffices hzz : z ∈ X' by rw [eq_filter_of_mem_chainComponents hX hz, eq_filter_of_mem_chainComponents hX' hzz]
  · exact mem_of_chainConnected_of_mem_chainComponents hX' hz' (subset_of_mem_chainComponents hX hz)
            (chainConnected_symm h)
open Classical in
theorem exists_mem_chainComponents {y : TorusSite n} (hy : y ∈ Y) : ∃ X ∈ chainComponents r Y, y ∈ X :=
  ⟨Y.filter (ChainConnected r Y y), mem_chainComponents.mpr ⟨y, hy, rfl⟩,
    Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl⟩⟩
open Classical in
theorem biUnion_chainComponents : (chainComponents r Y).biUnion id = Y := by
  ext y; simp only [Finset.mem_biUnion, id]
  refine ⟨?_, fun hy => exists_mem_chainComponents hy⟩
  exact fun ⟨X, hX, hy⟩ => subset_of_mem_chainComponents hX hy
end TorusLumps
end YangMills.Construction
