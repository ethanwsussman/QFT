import Solution.Polymers.Chains.CurlOfTheTopAverageProof  import Mathlib.Analysis.Calculus.Deriv.Shift  import Mathlib.Analysis.Convex.Deriv  import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  set_option autoImplicit false
open scoped Quaternion Classical  noncomputable section  namespace YangMills.Construction.BlockAverages.ColdInduction  variable {F : BlockFrame}
def Vertex (S : Finset F.Cell) : Prop := ∀ z : F.Cell, ∃ e : Fin 4 → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ a b : Fin 4 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ b i ∧ b i ≤ 1) → (∀ i, 0 ≤ e i * (b i - a i)) → z + siteOfCoords F.top a ∈ S → z + siteOfCoords F.top b ∈ S
namespace Trimming
abbrev V := Fin 4 → ℤ
def bit (a : V) := ∀ i, 0 ≤ a i ∧ a i ≤ 1
def lift (z : F.Cell) (a : V) : F.Cell := z + siteOfCoords F.top a
lemma lift_add (z : F.Cell) (a b : V) : lift (lift z a) b = lift z (a+b) := by simp [lift,add_assoc,BlockLines.siteOfCoords_add_fun]; rfl
def parity {n : ℕ} (z : ZMod n) : ℤ := if (ZMod.cast z : ℤ) % 2 = 0 then 1 else -1
lemma parity_sign {n : ℕ} (z : ZMod n) : parity z = 1 ∨ parity z = -1 := by unfold parity; split <;> simp
def Edge (a b : V) (i : Fin 4) := bit a ∧ bit b ∧ a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j
-- At a vertex an existing boundary fixes the sign. Otherwise alternate by parity.
def Witness (S : Finset F.Cell) (z : F.Cell) (i : Fin 4) (s : ℤ) := ∃ a b, Edge a b i ∧ b i - a i = s ∧ lift z a ∈ S ∧ lift z b ∉ S
def Step (S : Finset F.Cell) (x y : F.Cell) := ∃ (z : F.Cell) (a b : V) (i : Fin 4), Edge a b i ∧ lift z a = x ∧ lift z b = y ∧ (parity (z i) = b i - a i ∨ Witness S z i (b i - a i))
lemma vertex_edges (T : Finset F.Cell) (h : ∀ (z : F.Cell), ∃ e : V, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (a b : V) (i : Fin 4), Edge a b i → 0 ≤ e i * (b i - a i) → lift z a ∈ T → lift z b ∈ T) : Vertex T := fun z => by
  obtain ⟨e, he, ht⟩ := h z; refine ⟨e, he, fun a b ha hb hdir h0 => ?_⟩
  suffices ∀ A : Finset (Fin 4), lift z (fun i => if i ∈ A then b i else a i) ∈ T by simpa [lift] using this Finset.univ
  intro A
  induction A using Finset.induction with
  | empty => simpa [lift] using h0
  | @insert i A hi ih =>
    let c := fun j => if j ∈ A then b j else a j; let f := fun j => if j ∈ insert i A then b j else a j; have ci : c i = a i := (by simp [c,hi]); have fi : f i = b i := (by simp [f]); have eq (j) (hj : j ≠ i) : c j = f j := (by simp [c,f,hj]); change lift z f ∈ T; by_cases hic : c i = f i
    · rw [← show c = f from funext fun j => if h : j = i then h.symm ▸ hic else eq j h]; exact ih
    · refine ht c f i ⟨?_,?_,hic,eq⟩ (by rw [ci,fi]; exact hdir i) ih
      · { intro j; dsimp [c]; split; exact hb j; exact ha j }; · { intro j; dsimp [f]; split; exact hb j; exact ha j }
lemma vertex_step (S T : Finset F.Cell) (hS : IsOrthantRegular S 1024) (hT : T ⊆ S) (h : ∀ x ∈ T, ∀ y ∈ S, Step S y x → y ∈ T) : Vertex T := by
  apply vertex_edges; intro z; obtain ⟨e, he, hr⟩ := hS z; have no (i : Fin 4) : ¬ Witness S z i (e i) := by
    rintro ⟨a,b,⟨ha,hb,_,hab⟩,eq,h1,h2⟩; apply h2; have hd : cellSupDist (lift z a) z ≤ 1024 := BlockWeights.cellSupDist_add_siteOfCoords_le _ _ fun j => by have := ha j; rw [abs_le]; omega
    have t := hr _ h1 hd (b-a) (fun j => by
      simp only [Pi.sub_apply]; by_cases hj : j = i
      · subst j; rw [eq]; exact mul_self_nonneg _
      · simp [hab j hj]) (fun j => by simp only [Pi.sub_apply]; have := ha j; have := hb j; rw [abs_le]; omega)
    change lift (lift z a) (b-a) ∈ S at t; rwa [lift_add, add_sub_cancel] at t
  let g := fun i => if Witness S z i (-e i) then e i else -parity (z i); have hsign (i) : g i = 1 ∨ g i = -1 := by unfold g; have := he i; have := parity_sign (z i); split <;> omega
  refine ⟨g, hsign, fun a b i he' hdir hx => ?_⟩
  · obtain ⟨ha,hb,hne,hab⟩ := he'; have hi := ha i; have hj := hb i; have hg : g i = b i - a i := by
      rcases hsign i with hsign|hsign <;> rw [hsign] at hdir ⊢ <;> simp only [one_mul, neg_one_mul] at hdir <;> omega
    have hy : lift z b ∈ S := (by by_contra hc; have hw : Witness S z i (b i - a i) := ⟨a,b,⟨ha,hb,hne,hab⟩,rfl,hT hx,hc⟩; have hsne : b i - a i ≠ e i := fun hh => no i (hh ▸ hw); rw [show b i - a i = -e i by have := he i; omega] at hw; rw [show g i = e i from if_pos hw] at hg; omega); refine h _ hx _ hy ⟨z,b,a,i,⟨hb,ha,hne.symm,fun j hj => (hab j hj).symm⟩,rfl,rfl,?_⟩
    unfold g at hg; split at hg
    · { right; rwa [show a i - b i = -e i by omega] }; · { left; omega }
-- x is a lifted path position, m its running coordinatewise maximum.
-- Parity limits backward drift to two. Each forced forward crossing beyond
-- a parity barrier adds a missing face site to free, which has at most 125 sites.
end Trimming  open Trimming
open ColdFieldSecondVariation in
variable {L t : ℕ} {side : Fin 4 → ℕ} in
theorem regularBelow (hodd : Odd L) (hL : 8192 ≤ L) (S : Finset (frameAbove L t side).Cell) (hS : Vertex S) : IsOrthantRegular (cellsBelow S) 1024 := by
  let l : ℤ := ((L : ℤ) - 1) / 2; let C := frameAbove L t side; let B := frameBelow L t side; have hpos : 0 < (L : ℤ) := (by omega); let Q := fun (v : Fin 4 → ℤ) (i : Fin 4) => (v i + l) / (L:ℤ); have mem (v : Fin 4 → ℤ) : siteOfCoords B.top v ∈ cellsBelow S ↔ siteOfCoords C.top (Q v) ∈ S := by rw [← siteEquivBelow_siteOfCoords (t := t) (le_refl (t + 1)) v, mem_cellsBelow_iff hodd]; exact iff_of_eq (congrArg (· ∈ S) (ColdStepAtMirrorFrames.SiteCellDistance.enclosingCell_siteOfCoords (F := C) hodd v))
  intro z; let u := fun i => siteCoords z i - 2048; let A := fun v => Q v - Q u; have hA (v : Fin 4 → ℤ) (hv : ∀ i, u i ≤ v i ∧ v i ≤ u i + 4096) : ∀ i, 0 ≤ A v i ∧ A v i ≤ 1 := by intro i; have h₁ := Int.ediv_le_ediv hpos (show u i+l ≤ v i+l by have := hv i; omega); have h₂ := Int.ediv_le_ediv hpos (show v i+l ≤ u i+l+(L:ℤ) * 1 by rw [mul_one]; have := hv i; omega); rw [Int.add_mul_ediv_left _ _ hpos.ne'] at h₂; dsimp [A,Q]; omega
  obtain ⟨e,hsgn,hv⟩ := hS (siteOfCoords C.top (Q u)); refine ⟨e,hsgn,fun q hq hd h hs hb => ?_⟩; let w := fun i => siteCoords z i + (q i - z i).valMinAbs; have qw : siteOfCoords B.top w = q := (by funext i; simp [w,siteOfCoords,siteCoords,ZMod.coe_valMinAbs]); have hw (i) : u i + 1024 ≤ w i ∧ w i ≤ u i + 3072 := (by have hm : ((q i - z i).valMinAbs).natAbs ≤ 1024 := (Finset.le_sup (f := fun j => ((q j - z j).valMinAbs).natAbs) (Finset.mem_univ i)).trans hd; dsimp [u,w]; omega); have hmove (i) : 0 ≤ e i * (A (w+h) i - A w i) := by have hi := hs i; dsimp [A,Q]; rcases hsgn i with hi'|hi' <;> rw [hi'] at hi ⊢ <;> simp only [one_mul,neg_one_mul] at hi ⊢; · { have := Int.ediv_le_ediv hpos (show w i+l ≤ w i+h i+l by omega); omega }; · { have := Int.ediv_le_ediv hpos (show w i+h i+l ≤ w i+l by omega); omega }
  have id (v) : (siteOfCoords C.top (Q u) + siteOfCoords C.top (A v) : C.Cell) = siteOfCoords C.top (Q v) := by rw [← GaugeFixing.siteOfCoords_add, show Q u + A v = Q v by unfold A; abel]
  have hx := hv (A w) (A (w+h)) (hA _ fun i => by have := hw i; omega)
    (hA _ fun i => by have := hw i; have := abs_le.1 (hb i); simp only [Pi.add_apply]; omega) hmove
  rw [id,id,← mem,← mem,qw] at hx; rw [← qw,← GaugeFixing.siteOfCoords_add]; exact hx hq
