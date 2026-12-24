import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Contours.MatchingClasses
import YangMills.Polymers.Contours.CountFloorCanBeMet
open scoped Classical
noncomputable section
namespace YangMills.Construction.TorusFields
open scoped Quaternion
open BlockAverages
-- Holonomy Words
theorem re_unitQuaternion_inv (q : UnitQuaternion) :
    ((q⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = (q : ℍ[ℝ]).re := (coe_inv_unitQuaternion q).symm ▸ (by simp)
variable {n : ℕ}
theorem plaquetteEnergy_symm (U : TorusField n) (y : TorusSite n) (a b : Fin 4) :
    plaquetteEnergy U y a b = plaquetteEnergy U y b a := by
  unfold plaquetteEnergy
  suffices e : holonomy U y b a = (holonomy U y a b)⁻¹ by rw [e, re_unitQuaternion_inv]
  simp only [holonomy, mul_inv_rev, inv_inv, mul_assoc]
variable (g : TorusIsometry)
def TorusIsometry.imageAxis (k : Fin 4) : Fin 4 := g.axisPerm.symm k
theorem mapSite_injective [NeZero n] : Function.Injective (g.mapSite (n := n)) := (g.siteEquiv (n := n)).injective
def TorusIsometry.imageCorner (x : TorusSite n) (μ ν : Fin 4) : TorusSite n :=
  g.mapSite x - (if g.axisSign (g.imageAxis μ) = 1 then 0 else unitStep n (g.imageAxis μ)) -
    (if g.axisSign (g.imageAxis ν) = 1 then 0 else unitStep n (g.imageAxis ν))
variable {g}
private theorem imageStep (g : TorusIsometry) (x : TorusSite n) (k : Fin 4) :
    g.mapSite (x + unitStep n k) = g.mapSite x +
      (if g.axisSign (g.imageAxis k) = 1 then unitStep n (g.imageAxis k) else -unitStep n (g.imageAxis k)) := by
  unfold TorusIsometry.imageAxis; rcases g.axisSign_unit (g.axisPerm.symm k) with s | s
  · simpa [s] using g.mapSite_add_scaled_unitStep x k (1 : ZMod n)
  · rw [if_neg (show g.axisSign (g.axisPerm.symm k) ≠ 1 by rw [s]; norm_num)]
    simpa [s] using g.mapSite_add_scaled_unitStep x k (1 : ZMod n)
-- The two edge directions may be reversed independently, both on the torus and in the folded box.
private def orientedEdge {G : Type*} [AddCommGroup G] (U : G → UnitQuaternion) (y A : G)
    (a : Prop) [Decidable a] : UnitQuaternion := if a then U y else (U (y - A))⁻¹
private theorem re_oriented_square {G : Type*} [AddCommGroup G] (y A B : G)
    (a b : Prop) [Decidable a] [Decidable b] (U V : G → UnitQuaternion) :
    let z := y - (if a then 0 else A) - (if b then 0 else B)
    ((orientedEdge U y A a * orientedEdge V (y + if a then A else -A) B b *
        (orientedEdge U (y + if b then B else -B) A a)⁻¹ * (orientedEdge V y B b)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re =
      ((U z * V (z + A) * (U (z + B))⁻¹ * (V z)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re := by
  have cyclic (P Q : UnitQuaternion) : ((P * Q : UnitQuaternion) : ℍ[ℝ]).re = ((Q * P : UnitQuaternion) : ℍ[ℝ]).re :=
    GaugedChains.quaternion_re_mul_comm (P : ℍ[ℝ]) (Q : ℍ[ℝ])
  have e : y - A - B + A = y - B := by abel
  by_cases sa : a <;> by_cases sb : b <;>
    simp only [orientedEdge, sa, sb, if_true, if_false, ← sub_eq_add_neg, sub_zero, sub_add_cancel, inv_inv, e]
  · rw [add_sub_right_comm y A B, ← re_unitQuaternion_inv]; simp only [mul_inv_rev, inv_inv]
    rw [cyclic]; simp only [mul_assoc]
  · rw [add_sub_right_comm y B A, ← re_unitQuaternion_inv]; simp only [mul_inv_rev, inv_inv, ← mul_assoc]
    rw [cyclic]; simp only [mul_assoc]
  · rw [sub_right_comm y B A, mul_assoc, cyclic]; simp only [mul_assoc]
theorem plaquetteEnergy_of_transports {U U' : TorusField n} (h : g.Transports U U') (x : TorusSite n) (μ ν : Fin 4) :
    plaquetteEnergy U x μ ν = plaquetteEnergy U' (g.imageCorner x μ ν) (g.imageAxis μ) (g.imageAxis ν) := by
  have edge (z : TorusSite n) (k : Fin 4) : U z k = orientedEdge (fun t => U' t (g.imageAxis k))
    (g.mapSite z) (unitStep n (g.imageAxis k)) (g.axisSign (g.imageAxis k) = 1) := by
    unfold orientedEdge TorusIsometry.imageAxis; symm
    split <;> rename_i hs <;> simpa only [hs, if_true, if_false] using h z k
  unfold plaquetteEnergy; congr 1
  simp only [holonomy, edge, imageStep, TorusIsometry.imageCorner]
  exact re_oriented_square (g.mapSite x) (unitStep n (g.imageAxis μ)) (unitStep n (g.imageAxis ν))
    (g.axisSign (g.imageAxis μ) = 1) (g.axisSign (g.imageAxis ν) = 1)
    (fun t => U' t (g.imageAxis μ)) (fun t => U' t (g.imageAxis ν))
alias mem_plaquettesIn := _root_.YangMills.Construction.TorusLumps.mem_plaquettesIn_iff_forall_vertex
def TorusIsometry.mapPlaquette (g : TorusIsometry) (p : TorusPlaquette n) : TorusPlaquette n :=
  if g.imageAxis p.2.1 < g.imageAxis p.2.2 then
    (g.imageCorner p.1 p.2.1 p.2.2, g.imageAxis p.2.1, g.imageAxis p.2.2)
  else (g.imageCorner p.1 p.2.1 p.2.2, g.imageAxis p.2.2, g.imageAxis p.2.1)
theorem mapPlaquette_lt (g : TorusIsometry) {p : TorusPlaquette n} (hp : p.2.1 < p.2.2) :
    (g.mapPlaquette p).2.1 < (g.mapPlaquette p).2.2 := by
  unfold TorusIsometry.mapPlaquette; split_ifs with hd
  · exact hd
  · exact lt_of_le_of_ne (not_lt.mp hd) (fun e => hp.ne (g.axisPerm.symm.injective e.symm))
private theorem mapPlaquette_injOn [NeZero n] (g : TorusIsometry) :
    Set.InjOn (g.mapPlaquette (n := n)) (plaquettesIn (Finset.univ : Finset (TorusSite n))) := by
  rintro ⟨x, μ, ν⟩ hp ⟨x', μ', ν'⟩ hp' he; have hlt : μ < ν := (mem_plaquettesIn.mp hp).1
  have hlt' : μ' < ν' := (mem_plaquettesIn.mp hp').1
  have hplane : g.imageCorner x μ ν = g.imageCorner x' μ' ν' ∧ μ = μ' ∧ ν = ν' := by
    have hinj := g.axisPerm.symm.injective
    unfold TorusIsometry.mapPlaquette at he; simp only at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he
    all_goals
      have e1 := hinj he.2.1; have e2 := hinj he.2.2
      exact ⟨he.1, by omega⟩
  obtain ⟨hc, rfl, rfl⟩ := hplane
  suffices hx : x = x' by rw [hx]
  · apply mapSite_injective g; unfold TorusIsometry.imageCorner at hc; simpa using hc
theorem image_all_plaquettes [NeZero n] (g : TorusIsometry) :
    (plaquettesIn (Finset.univ : Finset (TorusSite n))).image (g.mapPlaquette (n := n)) =
      plaquettesIn (Finset.univ : Finset (TorusSite n)) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun p hp =>
      mem_plaquettesIn.mpr ⟨mapPlaquette_lt g (mem_plaquettesIn.mp hp).1, fun _ _ => Finset.mem_univ _⟩)
      (by rw [Finset.card_image_of_injOn (mapPlaquette_injOn g)])
theorem sum_plaquettes_mapPlaquette [NeZero n] (g : TorusIsometry) (f f' : TorusPlaquette n → ℝ)
    (h : ∀ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), f' (g.mapPlaquette p) = f p) : ∑ p ∈ plaquettesIn
    (Finset.univ : Finset (TorusSite n)), f' p = ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), f p := by
  conv_lhs => rw [← image_all_plaquettes (n := n) g]
  rw [Finset.sum_image (mapPlaquette_injOn g)]; exact Finset.sum_congr rfl h
theorem plaquetteVertices_swap (y : TorusSite n) (a b : Fin 4) :
    (plaquetteVertices y a b).Perm (plaquetteVertices y b a) := by
  unfold plaquetteVertices
  rw [(show y + unitStep n b + unitStep n a = y + unitStep n a + unitStep n b from by abel)]
  exact List.perm_iff_count.mpr fun c => by
    simp only [List.count_cons, List.count_nil]; ring
/-- Reversing either axis permutes the four vertices, with multiplicities.
This also transports the hot lumps in the frame. -/
theorem shifted_vertices_perm {G : Type*} [AddCommGroup G] [DecidableEq G] (y A B : G)
    (a b : Prop) [Decidable a] [Decidable b] :
    let z := y - (if a then 0 else A) - (if b then 0 else B)
    [y, y + (if a then A else -A), y + (if b then B else -B),
      y + (if a then A else -A) + (if b then B else -B)].Perm [z, z + A, z + B, z + A + B] := by
  have e₁ : y - B + A + B = y + A := by abel
  have e₂ : y - A - B + A = y - B := by abel
  have e₃ : y + A - B = y - B + A := by abel
  refine List.perm_iff_count.mpr fun c => ?_
  by_cases sa : a <;> by_cases sb : b <;>
    simp only [sa, sb, if_true, if_false, ← sub_eq_add_neg, sub_zero, sub_add_cancel, e₁, e₂, e₃,
      List.count_cons, List.count_nil] <;> ring
theorem plaquetteVertices_imageCorner (g : TorusIsometry) (x : TorusSite n) (μ ν : Fin 4) :
    ((plaquetteVertices x μ ν).map (g.mapSite (n := n))).Perm
      (plaquetteVertices (g.imageCorner x μ ν) (g.imageAxis μ) (g.imageAxis ν)) := by
  simp only [plaquetteVertices, List.map_cons, List.map_nil, imageStep, TorusIsometry.imageCorner]
  exact shifted_vertices_perm _ _ _ _ _
theorem plaquetteVertices_mapPlaquette (g : TorusIsometry) (p : TorusPlaquette n) :
    ((plaquetteVertices p.1 p.2.1 p.2.2).map (g.mapSite (n := n))).Perm
      (plaquetteVertices (g.mapPlaquette p).1 (g.mapPlaquette p).2.1 (g.mapPlaquette p).2.2) := by
  obtain ⟨x, μ, ν⟩ := p; unfold TorusIsometry.mapPlaquette
  simp only; split_ifs
  · exact plaquetteVertices_imageCorner g x μ ν
  · exact (plaquetteVertices_imageCorner g x μ ν).trans (plaquetteVertices_swap _ _ _)
theorem plaquetteEnergy_mapPlaquette {U U' : TorusField n} (h : g.Transports U U') (p : TorusPlaquette n) :
    plaquetteEnergy U' (g.mapPlaquette p).1 (g.mapPlaquette p).2.1 (g.mapPlaquette p).2.2 =
      plaquetteEnergy U p.1 p.2.1 p.2.2 := by
  obtain ⟨x, μ, ν⟩ := p; rw [plaquetteEnergy_of_transports h x μ ν]
  unfold TorusIsometry.mapPlaquette; simp only; split_ifs
  · rfl
  · exact plaquetteEnergy_symm _ _ _ _
theorem wilsonAction_of_transports [NeZero n] {U U' : TorusField n} (h : g.Transports U U') :
    wilsonAction Finset.univ U' = wilsonAction Finset.univ U :=
  sum_plaquettes_mapPlaquette g _ _ fun p _ => plaquetteEnergy_mapPlaquette h p
end YangMills.Construction.TorusFields

namespace YangMills.Construction.TorusMirror
open scoped Quaternion
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages hiding unitStep
variable {n : ℕ}
def triangleFold (m : ℕ) (c : ℤ) : ℤ :=
  if |c| ≤ (m : ℤ) then c else if 0 < c then 2 * (m : ℤ) - c else -(2 * (m : ℤ)) - c
def foldSite (m : ℕ) (z : TorusSite (4 * m)) : Fin 4 → ℤ := fun l => triangleFold m ((z l).valMinAbs)
def mirrorField (m : ℕ) (y : TorusSite n) (W : TorusField n) : TorusField (4 * m) := fun z i =>
  if foldSite m (z + unitStep (4 * m) i) i = foldSite m z i + 1 then W (y + siteOfInt (foldSite m z)) i
  else (W (y + siteOfInt (foldSite m (z + unitStep (4 * m) i))) i)⁻¹
theorem triangleFold_eq_ite (m : ℕ) (c : ℤ) : triangleFold m c =
    if -(m : ℤ) ≤ c ∧ c ≤ m then c else if 0 < c then 2 * (m : ℤ) - c else -(2 * (m : ℤ)) - c := by
  simp only [triangleFold, abs_le]
theorem valMinAbs_mem_range {m : ℕ} (hm : 0 < m) (a : ZMod (4 * m)) :
    -(2 * (m : ℤ)) < a.valMinAbs ∧ a.valMinAbs ≤ 2 * (m : ℤ) := by
  have : NeZero (4 * m) := ⟨by omega⟩
  have h := ZMod.valMinAbs_mem_Ioc a; have h1 := h.1
  have h2 := h.2; push_cast at h1 h2
  constructor <;> omega
theorem triangleFold_valMinAbs_add_one {m : ℕ} (hm : 0 < m) (a : ZMod (4 * m)) :
    triangleFold m ((a + 1).valMinAbs) = triangleFold m (a.valMinAbs + 1) := by
  have : NeZero (4 * m) := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := valMinAbs_mem_range hm a
  by_cases h : a.valMinAbs = 2 * (m : ℤ)
  · have hwrap : (a + 1).valMinAbs = a.valMinAbs + 1 - (4 * m : ℕ) := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨?_, by constructor <;> push_cast <;> omega⟩
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self]; simp
    rw [hwrap, triangleFold_eq_ite, triangleFold_eq_ite]
    split_ifs <;> omega
  · congr 1
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨by simp, by constructor <;> push_cast <;> omega⟩
theorem triangleFold_add_one (m : ℕ) (c : ℤ) : triangleFold m (c + 1) = triangleFold m c + 1 ∨
      triangleFold m (c + 1) = triangleFold m c - 1 := by
  rw [triangleFold_eq_ite, triangleFold_eq_ite]
  split_ifs <;> omega
theorem abs_triangleFold_le {m : ℕ} (hm : 0 < m) (a : ZMod (4 * m)) : |triangleFold m a.valMinAbs| ≤ (m : ℤ) := by
  obtain ⟨h1, h2⟩ := valMinAbs_mem_range hm a; rw [triangleFold_eq_ite, abs_le]
  split_ifs <;> omega
theorem foldSite_inBox {m : ℕ} (hm : 0 < m) (z : TorusSite (4 * m)) : OffsetInBox m (foldSite m z) :=
  fun l => abs_triangleFold_le hm (z l)
theorem foldSite_add_unitStep_of_ne {m : ℕ} (z : TorusSite (4 * m)) (i l : Fin 4) (h : l ≠ i) :
    foldSite m (z + unitStep (4 * m) i) l = foldSite m z l := by simp [foldSite, unitStep, h]
theorem foldSite_add_unitStep_self {m : ℕ} (hm : 0 < m) (z : TorusSite (4 * m)) (i : Fin 4) :
    foldSite m (z + unitStep (4 * m) i) i = triangleFold m ((z i).valMinAbs + 1) := by
  have : (z + unitStep (4 * m) i) i = z i + 1 := by simp [unitStep]
  simp only [foldSite, this]; exact triangleFold_valMinAbs_add_one hm (z i)
-- Plaquettes
variable {m : ℕ}
theorem foldSite_of_up {z : TorusSite (4 * m)} {i : Fin 4}
    (h : foldSite m (z + unitStep (4 * m) i) i = foldSite m z i + 1) :
    foldSite m (z + unitStep (4 * m) i) = foldSite m z + Pi.single i 1 := funext fun l => by
  if hl : l = i then ?pos else simp [foldSite_add_unitStep_of_ne z i l hl, hl]
  · subst hl; simp [h]
theorem foldSite_of_down {z : TorusSite (4 * m)} {i : Fin 4}
    (h : foldSite m (z + unitStep (4 * m) i) i = foldSite m z i - 1) :
    foldSite m z = foldSite m (z + unitStep (4 * m) i) + Pi.single i 1 := funext fun l => by
  if hl : l = i then ?pos else simp [foldSite_add_unitStep_of_ne z i l hl, hl]
  · subst hl; simp [h]
theorem exists_plaquetteEnergy_mirrorField [NeZero n] (hm : 0 < m) (y : TorusSite n) (W : TorusField n)
    (z : TorusSite (4 * m)) {μ ν : Fin 4} (hne : μ ≠ ν) : ∃ a' : Fin 4 → ℤ, (∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m
    (a' + d)) ∧ plaquetteEnergy (mirrorField m y W) z μ ν = plaquetteEnergy W (y + siteOfInt a') μ ν := by
  have : NeZero (4 * m) := ⟨by omega⟩
  let up (u : TorusSite (4 * m)) (i : Fin 4) := foldSite m (u + unitStep (4 * m) i) i = foldSite m u i + 1
  have parallel_edges {i j : Fin 4} (hij : i ≠ j) : up (z + unitStep (4 * m) j) i ↔ up z i := by
    unfold up
    rw [add_right_comm z _ (unitStep (4 * m) i),
      foldSite_add_unitStep_of_ne _ _ _ hij, foldSite_add_unitStep_of_ne z _ _ hij]
  have step (u : TorusSite (4 * m)) (i : Fin 4) :
      foldSite m (u + unitStep (4 * m) i) = foldSite m u + (if up u i then Pi.single i 1 else -Pi.single i 1) := by
    split
    · exact foldSite_of_up ‹up u i›
    · have down : up u i ∨ foldSite m (u + unitStep (4 * m) i) i = foldSite m u i - 1 := by
        unfold up; rw [foldSite_add_unitStep_self hm]; exact triangleFold_add_one m _
      rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq (foldSite_of_down (down.resolve_left ‹¬ up u i›)).symm
  let corner := foldSite m z - (if up z μ then 0 else Pi.single μ 1) - (if up z ν then 0 else Pi.single ν 1)
  refine ⟨corner, fun d hd => ?_, ?_⟩
  · have perm := shifted_vertices_perm (foldSite m z) (Pi.single μ 1) (Pi.single ν 1) (up z μ) (up z ν)
    have mem : corner + d ∈ [corner, corner + Pi.single μ 1, corner + Pi.single ν 1,
        corner + Pi.single μ 1 + Pi.single ν 1] := by
      simp only [plaquetteOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [add_assoc]
    have vertices : [foldSite m z, foldSite m (z + unitStep _ μ), foldSite m (z + unitStep _ ν),
        foldSite m (z + unitStep _ μ + unitStep _ ν)].Perm
        [corner, corner + Pi.single μ 1, corner + Pi.single ν 1, corner + Pi.single μ 1 + Pi.single ν 1] := by
      simp only [step, parallel_edges hne.symm]; exact perm
    have h := vertices.mem_iff.mpr mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> exact h.symm ▸ foldSite_inBox hm _
  · have edge (u : TorusSite (4 * m)) (i : Fin 4) : mirrorField m y W u i =
        orientedEdge (fun p => W (y + siteOfInt p) i) (foldSite m u) (Pi.single i 1) (up u i) := by
      dsimp only [mirrorField, orientedEdge, up]; split
      · rfl
      · rename_i h
        rw [step, if_neg (show ¬ up u i from h), ← sub_eq_add_neg]
    have move (i : Fin 4) : y + siteOfInt corner + unitStep n i = y + siteOfInt (corner + Pi.single i 1) := by
      rw [add_siteOfInt_add, unitStep_eq_siteOfInt]
    unfold plaquetteEnergy; congr 1
    simp only [holonomy, edge, orientedEdge, step, parallel_edges hne, parallel_edges hne.symm, move]
    exact re_oriented_square (foldSite m z) (Pi.single μ 1) (Pi.single ν 1) (up z μ) (up z ν)
      (fun p => W (y + siteOfInt p) μ) (fun p => W (y + siteOfInt p) ν)
theorem isCold_mirrorField [NeZero n] (hm : 0 < m) (y : TorusSite n) (W : TorusField n) {s : ℝ} (hs : 0 < s)
    (hcold : ∀ (a : Fin 4 → ℤ) (μ ν : Fin 4), μ < ν → (∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m (a + d)) →
      curvature W (y + siteOfInt a) μ ν < s) : IsCold s (mirrorField m y W) := fun z μ ν hlt => by
  obtain ⟨a, ha, he⟩ := exists_plaquetteEnergy_mirrorField hm y W z hlt.ne
  have h1 := hcold a μ ν hlt ha
  rw [plaquetteEnergy_eq_curvature_sq, plaquetteEnergy_eq_curvature_sq] at he
  have h2 : curvature (mirrorField m y W) z μ ν ^ 2 = curvature W (y + siteOfInt a) μ ν ^ 2 := by linarith
  have h3 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  rwa [show curvature (mirrorField m y W) z μ ν = curvature W (y + siteOfInt a) μ ν from h3]
theorem foldSite_siteOfInt {m : ℕ} (hm : 0 < m) (h : Fin 4 → ℤ) (hh : OffsetInBox m h) :
    foldSite m (siteOfInt h) = h := funext fun i => by
  have e : ((h i : ZMod (4 * m))).valMinAbs = h i :=
    valMinAbs_intCast_of_small (Or.inr (by have := hh i; omega))
  simp only [foldSite, siteOfInt, e, triangleFold, if_pos (hh i)]
theorem mirrorField_siteOfInt [NeZero n] (hm : 2 ≤ m) (y : TorusSite n) (W : TorusField n) (b : (Fin 4 → ℤ) × Fin 4)
    (hb : BondOffsetInBox m b) : mirrorField m y W (siteOfInt b.1) b.2 = W (y + siteOfInt b.1) b.2 := by
  have : NeZero (4 * m) := ⟨by omega⟩
  have h1 : (siteOfInt b.1 : TorusSite (4 * m)) + unitStep (4 * m) b.2 = siteOfInt (b.1 + Pi.single b.2 1) := by
    rw [siteOfInt_add, unitStep_eq_siteOfInt]
  rw [mirrorField, h1, foldSite_siteOfInt (by omega) _ hb.1, foldSite_siteOfInt (by omega) _ hb.2, if_pos (by simp)]
end YangMills.Construction.TorusMirror

namespace YangMills.Construction.TorusLumps
open MeasureTheory BlockAverages LumpContours TorusFields
section Energy
variable {ℓ : StepParameters} {n : ℕ} [NeZero n] {r : ℕ} {W : TorusField n} {Y : Finset (TorusSite n)}
open Classical
theorem card_hot_le_sum_componentEnergy (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hr : 2 ^ 16 ≤ r)
    (hsub : thickening (2 * r) (torusHotSites ℓ W) ⊆ Y) {P : Finset (Finset (TorusSite n))}
    (hP : P ⊆ chainComponents r Y) : ℓ.threshold ^ 2 / 8 * (((torusHotLumps ℓ W).filter (· ⊆ P.biUnion id)).card : ℝ) ≤
      ∑ X ∈ P, componentEnergy ℓ W X := by
  set H := (torusHotLumps ℓ W).filter (· ⊆ P.biUnion id) with hH
  have hch (l) (hl : l ∈ H) : ∃ p : TorusPlaquette n, p.2.1 < p.2.2 ∧ ℓ.threshold ≤ curvature W p.1 p.2.1 p.2.2 ∧
      ∃ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, l = torusLumpOf ℓ z := by
    obtain ⟨x, μ, ν, h1, h2, z, hz, h3⟩ := (mem_torusHotLumps_iff ℓ hfit hLn W l).mp (Finset.mem_filter.mp hl).1
    exact ⟨(x, μ, ν), h1, h2, z, hz, h3⟩
  choose! f hf1 hf2 hf3 using hch
  have hfib : ∀ a ∈ H.image f, (H.filter fun l => f l = a).card ≤ 4 := fun a _ => by
    have hsubs : (H.filter fun l => f l = a) ⊆
        (plaquetteVertices a.1 a.2.1 a.2.2).toFinset.image (torusLumpOf ℓ) := fun {l} hl => by
      obtain ⟨hlH, hfa⟩ := Finset.mem_filter.mp hl
      obtain ⟨z, hz, hlz⟩ := hf3 l hlH
      rw [hfa] at hz; exact Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hz, hlz.symm⟩
    refine (Finset.card_le_card hsubs).trans (Finset.card_image_le.trans ?_)
    exact (List.toFinset_card_le _).trans (by simp [plaquetteVertices])
  have hcard : H.card ≤ 4 * (H.image f).card := Finset.card_le_mul_card_image H 4 hfib
  have hsubQ : H.image f ⊆ P.biUnion (nearPlaquettes ℓ W) := fun {p} hp => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hlhot, hlP⟩ := Finset.mem_filter.mp hl; obtain ⟨z, hz, hlz⟩ := hf3 l hl
    have hzl : z ∈ l := by rw [hlz]; exact mem_torusLumpOf_self z
    obtain ⟨X, hXP, hzX⟩ := Finset.mem_biUnion.mp (hlP hzl)
    have hlX := subset_of_mem_torusHotLumps_of_mem hfit hLn hr hsub (hP hXP :) hlhot hzl hzX
    refine Finset.mem_biUnion.mpr ⟨X, hXP, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1 l hl, fun _ _ => Finset.mem_univ _⟩, z, hz, ?_⟩⟩
    exact subset_thickening_self _ _ (mem_lumpCore.mpr ⟨l, hlhot, hlX, hzl⟩)
  have hpair : (↑P : Set (Finset (TorusSite n))).PairwiseDisjoint (nearPlaquettes ℓ W) := fun ⦃X⦄ hX ⦃X'⦄ hX' hne => by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun p hp hp' => hne (eq_of_mem_nearPlaquettes hsub hr (hP hX) (hP hX') hp hp')
  have hsum : ∑ X ∈ P, componentEnergy ℓ W X =
      ∑ p ∈ P.biUnion (nearPlaquettes ℓ W), plaquetteEnergy W p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_biUnion hpair]; rfl
  rw [hsum]
  have hQ : ((H.image f).card : ℝ) * (ℓ.threshold ^ 2 / 2) ≤ ∑ p ∈ H.image f, plaquetteEnergy W p.1 p.2.1 p.2.2 := by
    rw [← nsmul_eq_mul]; refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    rw [plaquetteEnergy_eq_curvature_sq]; nlinarith [hf2 l hl, hfit.σ_pos]
  have hle : ∑ p ∈ H.image f, plaquetteEnergy W p.1 p.2.1 p.2.2 ≤
      ∑ p ∈ P.biUnion (nearPlaquettes ℓ W), plaquetteEnergy W p.1 p.2.1 p.2.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun p _ _ => plaquetteEnergy_nonneg W _ _ _
  nlinarith [(show (H.card : ℝ) ≤ 4 * ((H.image f).card : ℝ) by exact_mod_cast hcard)]
theorem excessLength_eq_zero (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hr : 2 ^ 16 ≤ r)
    {P : Finset (Finset (TorusSite n))} (hP : ∀ X ∈ P, X = thickening (2 * r) (lumpCore ℓ W X)) :
    excessLength ℓ r (P.biUnion id) W = 0 := by
  have hempty : P.biUnion id \ thickening (4 * r)
      (((torusHotLumps ℓ W).filter (· ⊆ P.biUnion id)).image lumpCenter) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro z hz; obtain ⟨X, hX, hzX⟩ := Finset.mem_biUnion.mp hz
    have hz2 : z ∈ X := hzX; rw [hP X hX] at hz2
    obtain ⟨x, hx, hzx⟩ := (mem_thickening _ _ _).mp hz2; obtain ⟨l, hl, hlX, hxl⟩ := mem_lumpCore.mp hx
    have hlP : l ⊆ P.biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨X, hX, hlX hu⟩
    refine (mem_thickening _ _ _).mpr ⟨lumpCenter l, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hlP⟩, rfl⟩, ?_⟩
    obtain ⟨_, _, _, _, _, u, _, hlu⟩ := (mem_torusHotLumps_iff ℓ hfit hLn W l).mp hl
    have hm : ∃ m : TorusSite n, ∀ y ∈ l, supDist y m ≤ 2 ^ 14 := hlu.symm ▸ exists_centre_of_torusLumpOf hfit hLn u
    have hmid : ∀ y ∈ l, supDist y (lumpCenter l) ≤ 2 ^ 14 := by
      unfold lumpCenter; simpa only [dif_pos hm] using hm.choose_spec
    have := supDist_triangle z x (lumpCenter l)
    have := hmid x hxl; omega
  rw [excessLength, hempty]
  suffices h0 : 0 ∈ {k | ∃ C : Finset (TorusSite n), C.card = k ∧
      (∅ : Finset (TorusSite n)) ⊆ thickening (4 * r) C} from Nat.le_zero.mp (Nat.sInf_le h0)
  · exact ⟨∅, by simp, by simp⟩
end Energy
section Measurability
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
def hotPlaquettes (ℓ : StepParameters) (W : TorusField n) : Finset (TorusPlaquette n) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ ℓ.threshold ≤ curvature W p.1 p.2.1 p.2.2
theorem torusHotLumps_eq_of_hotPlaquettes_eq (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    {W W' : TorusField n} (h : hotPlaquettes ℓ W = hotPlaquettes ℓ W') : torusHotLumps ℓ W = torusHotLumps ℓ W' := by
  have hiff (x : TorusSite n) (μ ν : Fin 4) (hlt : μ < ν) :
      (ℓ.threshold ≤ curvature W x μ ν ↔ ℓ.threshold ≤ curvature W' x μ ν) := by
    have h1 : (x, μ, ν) ∈ hotPlaquettes ℓ W ↔ (x, μ, ν) ∈ hotPlaquettes ℓ W' := by rw [h]
    simpa [hotPlaquettes, hlt] using h1
  ext l; rw [mem_torusHotLumps_iff ℓ hfit hLn, mem_torusHotLumps_iff ℓ hfit hLn]
  constructor
  · exact fun ⟨x, μ, ν, h1, h2, h3⟩ => ⟨x, μ, ν, h1, (hiff x μ ν h1).mp h2, h3⟩
  · exact fun ⟨x, μ, ν, h1, h2, h3⟩ => ⟨x, μ, ν, h1, (hiff x μ ν h1).mpr h2, h3⟩
theorem measurableSet_hotPlaquettes_eq (A : Finset (TorusPlaquette n)) :
    MeasurableSet {W : TorusField n | hotPlaquettes ℓ W = A} := by
  refine MeasurableFibres.measurableSet_filter_eq Finset.univ (fun p : TorusPlaquette n => fun W : TorusField n =>
    p.2.1 < p.2.2 ∧ ℓ.threshold ≤ curvature W p.1 p.2.1 p.2.2) (fun p => ?_) (fun _ => inferInstance) A
  by_cases hp : p.2.1 < p.2.2
  · simp only [hp, true_and]
    exact (isClosed_le continuous_const (continuous_curvature (n := n) p.1 p.2.1 p.2.2)).measurableSet
  · simp [hp]
theorem measurableSet_torusHotLumps_eq (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    (H : Finset (Finset (TorusSite n))) : MeasurableSet {W : TorusField n | torusHotLumps ℓ W = H} :=
  measurableSet_hotLumpPredicate ℓ n (fun K => K = H)
end Measurability
section Perturbation
variable {ℓ : StepParameters} {n : ℕ} [NeZero n] {r : ℕ}
theorem mem_torusHotSites_of_mem_plaquetteVertices (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {W : TorusField n}
    {x : TorusSite n} {μ ν : Fin 4} (hlt : μ < ν) (hs : ℓ.threshold ≤ curvature W x μ ν) {z : TorusSite n}
    (hz : z ∈ plaquetteVertices x μ ν) : z ∈ torusHotSites ℓ W := mem_torusHotSites_iff.mpr ⟨torusLumpOf ℓ z,
    (mem_torusHotLumps_iff ℓ hfit hLn W _).mpr ⟨x, μ, ν, hlt, hs, z, hz, rfl⟩, mem_torusLumpOf_self z⟩
omit [NeZero n] in
theorem base_mem_plaquetteVertices (x : TorusSite n) (μ ν : Fin 4) : x ∈ plaquetteVertices x μ ν := by
  simp [plaquetteVertices]
theorem isCold_of_isHullState_empty (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    {W : TorusField n} (hY : IsHullState ℓ r W ∅) : IsCold ℓ.threshold W := fun x μ ν hlt => by
  by_contra hhot
  have hz := mem_torusHotSites_of_mem_plaquetteVertices hfit hLn hlt (not_lt.mp hhot) (base_mem_plaquetteVertices x μ ν)
  exact Finset.notMem_empty _ (hY.1 (subset_thickening_self _ _ hz))
/-- Changing a bond cannot affect the hot lumps if every plaquette touching
its initial site stays below threshold. -/
theorem torusHotLumps_eq_of_cold_changes (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {W W' : TorusField n}
    (hc : ∀ x μ ν, μ < ν → ∀ z ∈ plaquetteVertices x μ ν, ∀ i, W z i ≠ W' z i →
    curvature W x μ ν < ℓ.threshold ∧ curvature W' x μ ν < ℓ.threshold) : torusHotLumps ℓ W = torusHotLumps ℓ W' := by
  apply torusHotLumps_eq_of_hotPlaquettes_eq hfit hLn; ext ⟨x, μ, ν⟩
  simp only [hotPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]; refine and_congr_right fun hlt => ?_
  by_cases h : curvature W x μ ν < ℓ.threshold ∧ curvature W' x μ ν < ℓ.threshold
  · exact iff_of_false (not_le.mpr h.1) (not_le.mpr h.2)
  have he : curvature W x μ ν = curvature W' x μ ν :=
    curvature_eq_on_vertices (P := fun z => z ∈ plaquetteVertices x μ ν)
      (fun z i hz _ => Classical.byContradiction fun hn => h (hc x μ ν hlt z hz i hn)) (fun _ => id)
  rw [he]
theorem eventually_torusHotLumps_perturb_eq (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hr : 1 ≤ r) {W : TorusField n}
    {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hfar : ∀ l, ∀ z ∈ torusHotSites ℓ W,
    r ≤ supDist (c l).1 z) : ∀ᶠ σ in nhds (0 : Fin k → ℝ), torusHotLumps ℓ (perturb c X σ W) = torusHotLumps ℓ W := by
  have keep (p : TorusPlaquette n) : ∀ᶠ σ in nhds (0 : Fin k → ℝ),
      curvature W p.1 p.2.1 p.2.2 < ℓ.threshold → curvature (perturb c X σ W) p.1 p.2.1 p.2.2 < ℓ.threshold := by
    by_cases hs : curvature W p.1 p.2.1 p.2.2 < ℓ.threshold
    · have h0 : curvature (perturb c X 0 W) p.1 p.2.1 p.2.2 < ℓ.threshold := by rwa [perturb_zero]
      have ht := (continuous_curvature p.1 p.2.1 p.2.2).comp (continuous_perturb c X W)
      exact (ht.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hs
  filter_upwards [Filter.eventually_all.mpr keep] with σ hσ
  apply torusHotLumps_eq_of_cold_changes hfit hLn; intro x μ ν hlt z hz i hne
  have hw : curvature W x μ ν < ℓ.threshold := by
    refine lt_of_not_ge fun hh => hne (perturb_apply_of_ne c X σ W (z, i) fun l he => ?_)
    have h := hfar l z (mem_torusHotSites_of_mem_plaquetteVertices hfit hLn hlt hh hz)
    rw [he, supDist_self] at h; omega
  exact ⟨hσ (x, μ, ν) hw, hw⟩
end Perturbation
noncomputable def _root_.YangMills.Construction.StepSettings.ChartSetting.coolRegion {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
    (s : StepSettings.ChartSetting R n) : Finset (TorusSite (n * R.params.side)) :=
  Finset.univ \ thickening lumpRange (torusHotSites R.params s.fine)
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
-- Image
open scoped Quaternion
open MeasureTheory
open BlockAverages hiding gaugeTransform unitStep
open TorusFields hiding gaugeTransform unitStep
variable {m : ℕ} [NeZero m]
theorem continuous_gaugeTransform (γ : TorusSite m → UnitQuaternion) :
    Continuous (TorusFields.gaugeTransform (n := m) γ) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  have hx : Continuous (fun a : TorusField m => a x) := continuous_apply x
  have hi : Continuous (fun a : TorusField m => a x i) := (continuous_apply i).comp hx
  exact (hi.const_mul (γ x)).mul_const (γ (x + TorusFields.unitStep m i))⁻¹
def gaugeMeasurableEquiv (γ : TorusSite m → UnitQuaternion) : TorusField m ≃ᵐ TorusField m where
  toFun := TorusFields.gaugeTransform γ
  invFun := TorusFields.gaugeTransform fun x => (γ x)⁻¹
  left_inv W := funext fun x => funext fun i => by simp [TorusFields.gaugeTransform, mul_assoc]
  right_inv W := funext fun x => funext fun i => by simp [TorusFields.gaugeTransform, mul_assoc]
  measurable_toFun := (continuous_gaugeTransform γ).measurable
  measurable_invFun := (continuous_gaugeTransform _).measurable
def LabelSpace.gaugeMeasurableEquiv {N : ℕ} [NeZero N] (Λ : LabelSpace) (Y : Finset (TorusSite N)) (g : TorusSite N → UnitQuaternion) :
    (Y → Λ.Ω) ≃ᵐ (Y → Λ.Ω) where
  toFun := Λ.act Y g
  invFun := Λ.act Y g⁻¹
  left_inv ω := show Λ.act Y g⁻¹ (Λ.act Y g ω) = ω by
    rw [← Λ.act_mul, inv_mul_cancel]; exact Λ.act_one Y ω
  right_inv ω := show Λ.act Y g (Λ.act Y g⁻¹ ω) = ω by
    rw [← Λ.act_mul, mul_inv_cancel]; exact Λ.act_one Y ω
  measurable_toFun := (Λ.act_keeps Y g).measurable
  measurable_invFun := (Λ.act_keeps Y g⁻¹).measurable
end YangMills.Construction.TorusLumps
end
