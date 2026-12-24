import YangMills.Gibbs.Fields.CutoffLattice
import YangMills.Gibbs.Chessboard.ChessboardFunctional
import YangMills.Gibbs.Chessboard.SignsOfPeriodicStatesAgainstTheTori
import YangMills.Gibbs.Fields.OpenCylinder.Perturbation
import YangMills.Gibbs.Fields.EquilibriumEquationsGaugeInvarianceAndCompactnessProof
noncomputable section
open scoped ComplexOrder Classical
open MeasureTheory Set

namespace YangMills.Construction.ChessboardTori
section
open MeasureTheory Set InfiniteLattice GibbsAtFixedSpacing
theorem ReflectionGrid.isBounded_block {D : ChessboardSetup} (g : ReflectionGrid D) (k : Fin 4 → ℤ) :
    Bornology.IsBounded (g.block k) := by
  refine (Metric.isBounded_Icc (fun μ => g.origin μ + g.cellSide * k μ)
    (fun μ => g.origin μ + g.cellSide * k μ + PeriodicLattice.torusSide D.L D.m)).subset fun x hx => ?_
  exact ⟨fun μ => sub_nonneg.mp (hx μ).1, fun μ => sub_le_iff_le_add'.mp (hx μ).2⟩
namespace ChessboardSetup
variable (D : ChessboardSetup)
def boxLinks (B : Set AmbientSpace) : Finset D.Link :=
  if h : (positiveLinksWithin D.mesh B).Finite then h.toFinset else ∅
theorem coe_boxLinks {B : Set AmbientSpace} (h : (positiveLinksWithin D.mesh B).Finite) :
    (D.boxLinks B : Set D.Link) = positiveLinksWithin D.mesh B := by simp [boxLinks, h]
theorem coe_boxLinks_subset_positive (B : Set AmbientSpace) : (D.boxLinks B : Set D.Link) ⊆ positiveLinkSet D.mesh := by
  if h : (positiveLinksWithin D.mesh B).Finite then ?pos else simp [boxLinks, h]
  · rw [D.coe_boxLinks h]; exact inter_subset_left
def boundaryPlaquetteCount (B : Set AmbientSpace) : ℕ :=
  {p : D.Plaquette | (∃ b ∈ p.edges, b ∈ D.boxLinks B) ∧ ∃ b ∈ p.edges, b ∉ D.boxLinks B}.ncard
end ChessboardSetup
end

namespace BoxBoundaryCount
open Set YangMills.Construction.InfiniteLattice
theorem ncard_le_card_of_surj {X Y : Type*} {S : Set X} (T : Finset Y) (Φ : Y → X)
    (h : ∀ x ∈ S, ∃ y ∈ T, Φ y = x) : S.ncard ≤ T.card := by
  have hs : S ⊆ Φ '' (T : Set Y) := fun x hx => h x hx
  simpa using (Set.ncard_le_ncard hs (T.finite_toSet.image Φ)).trans (Set.ncard_image_le T.finite_toSet)
abbrev AxisPair : Type := {d : Fin 4 × Fin 4 // d.1 < d.2}
def slabIndices (E I : Finset ℤ) (κ : Fin 4) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun μ => if μ = κ then E else I
theorem mem_slabIndices {E I : Finset ℤ} {κ : Fin 4} {i : Fin 4 → ℤ}
    (h₁ : i κ ∈ E) (h₂ : ∀ μ, μ ≠ κ → i μ ∈ I) : i ∈ slabIndices E I κ := by
  refine Fintype.mem_piFinset.mpr fun μ => ?_
  rcases (open Classical in Decidable.em (μ = κ)) with rfl | h
  · simpa using h₁
  · simpa [h] using h₂ μ h
theorem card_slabIndices (E I : Finset ℤ) (κ : Fin 4) : (slabIndices E I κ).card = E.card * I.card ^ 3 := by
  simp only [slabIndices, Fintype.card_piFinset, apply_ite Finset.card]
  fin_cases κ <;> simp [Fin.prod_univ_four] <;> ring
def pairSlabIndices (E I : Finset ℤ) : Finset (Σ _ : AxisPair, Fin 4 → ℤ) :=
  Finset.univ.sigma fun d => slabIndices E I d.1.1 ∪ slabIndices E I d.1.2
theorem card_pairSlabIndices_le (E I : Finset ℤ) : (pairSlabIndices E I).card ≤ 12 * (E.card * I.card ^ 3) := by
  rw [pairSlabIndices, Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (2 * (E.card * I.card ^ 3)) fun d _ => ?_).trans ?_
  · simpa only [card_slabIndices, two_mul] using Finset.card_union_le (slabIndices E I d.1.1) (slabIndices E I d.1.2)
  · rw [Finset.card_univ, show Fintype.card AxisPair = 6 by decide, smul_eq_mul]; omega
def InCube (q : ℤ) (i : Fin 4 → ℤ) : Prop := ∀ μ, 1 ≤ i μ ∧ i μ ≤ q
/-- Away from the two end layers of an axis, a step cannot change cube membership. -/
theorem step_iff {q : ℤ} {i : Fin 4 → ℤ} {κ : Fin 4} (h : i ∉ slabIndices {0, q} (Finset.Icc 1 q) κ) :
    InCube q (fun μ => i μ + if μ = κ then 1 else 0) ↔ InCube q i := by
  by_cases hs : ∀ μ ≠ κ, 1 ≤ i μ ∧ i μ ≤ q
  · have hn : ¬ (i κ = 0 ∨ i κ = q) := fun ht =>
      h (mem_slabIndices (by simpa using ht) fun μ hμ => Finset.mem_Icc.mpr (hs μ hμ))
    refine forall_congr' fun μ => ?_; by_cases he : μ = κ
    · subst μ; simp only [ite_true]; omega
    · simp [he]
  · have he (hc : InCube q (fun μ => i μ + if μ = κ then 1 else 0)) :=
      hs fun μ hμ => by simpa [hμ] using hc μ
    exact iff_of_false he fun hc => hs fun μ _ => hc μ
variable {D : ChessboardSetup}
def pointOf (D : ChessboardSetup) (n : Fin 4 → ℤ) : LatticePoint D.mesh :=
  ⟨fun μ => (n μ : ℝ) * D.mesh, n, fun _ => rfl⟩
def HasCoords (c j : Fin 4 → ℤ) (y : LatticePoint D.mesh) : Prop :=
  ∀ μ, (y : AmbientSpace) μ = ((c μ + j μ : ℤ) : ℝ) * D.mesh
theorem exists_coords (c : Fin 4 → ℤ) (y : LatticePoint D.mesh) : ∃ j, HasCoords c j y ∧ y = pointOf D (c + j) := by
  obtain ⟨n, hn⟩ := y.2
  exact ⟨n - c, fun μ => by simp [hn μ], Subtype.ext (funext fun μ => by simp [pointOf, hn μ])⟩
theorem HasCoords.step {c i : Fin 4 → ℤ} {y : LatticePoint D.mesh} (h : HasCoords c i y)
    (κ : Fin 4) : HasCoords c (fun μ => i μ + if μ = κ then 1 else 0)
      (y + axisStep D.mesh κ) := fun μ => by
  simp only [AddSubgroup.coe_add, Pi.add_apply, h μ, axisStep]
  by_cases e : μ = κ
  · subst μ; simp [add_mul, add_assoc]
  · simp [e]
def IsCubeOf (B : Set AmbientSpace) (c : Fin 4 → ℤ) (q : ℤ) : Prop := (positiveLinksWithin D.mesh B).Finite ∧
  ∀ (j : Fin 4 → ℤ) (y : LatticePoint D.mesh), HasCoords c j y → ((y : AmbientSpace) ∈ B ↔ InCube q j)
theorem exists_cube (g : ReflectionGrid D) (k : Fin 4 → ℤ) {q : ℤ} (hq : PeriodicLattice.torusSide D.L D.m =
    (q : ℝ) * D.mesh) : ∃ c : Fin 4 → ℤ, IsCubeOf (D := D) (g.block k) c q := by
  choose i₀ hi using g.origin_mem
  refine ⟨fun μ => i₀ μ + g.cellRatio * k μ,
    FieldsAtSpacing.LinkFunctions.finite_positiveLinksWithin D.mesh_pos (g.isBounded_block k), fun j y hy => ?_⟩
  have ha := D.mesh_pos
  simp only [ReflectionGrid.block, mem_ofPred_eq, mem_Icc, InCube]; refine forall_congr' fun μ => ?_
  have e : (y : AmbientSpace) μ - (g.origin μ + g.cellSide * (k μ : ℝ)) = ((j μ : ℝ) - 1 / 2) * D.mesh := by
    rw [hy μ, hi μ, g.cellSide_eq]; push_cast; ring
  rw [e, hq, mul_nonneg_iff_of_pos_right ha, mul_le_mul_iff_left₀ ha]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have hj : 0 < j μ ∧ j μ < q + 1 := by
      exact_mod_cast (show 0 < (j μ : ℝ) ∧ (j μ : ℝ) < q + 1 by constructor <;> linarith)
    omega
  · have hj : 1 ≤ (j μ : ℝ) ∧ (j μ : ℝ) ≤ q := by exact_mod_cast h
    constructor <;> linarith
theorem forwardFrom_mem_boxLinks_iff {B : Set AmbientSpace} {c : Fin 4 → ℤ} {q : ℤ} (hB : IsCubeOf (D := D) B c q)
    {y : LatticePoint D.mesh} {κ : Fin 4} {j j' : Fin 4 → ℤ} (h : HasCoords c j y) (h' : HasCoords c j'
    (y + axisStep D.mesh κ)) : Link.forwardFrom y κ ∈ D.boxLinks B ↔ InCube q j ∧ InCube q j' := by
  rw [← Finset.mem_coe, D.coe_boxLinks hB.1]
  have hp : Link.forwardFrom y κ ∈ positiveLinkSet D.mesh := ⟨y, κ, rfl⟩
  simp only [positiveLinksWithin, mem_inter_iff, hp, true_and, linksWithin, mem_ofPred_eq]
  exact and_congr (hB.2 _ _ h) (hB.2 _ _ h')
def faceOf (D : ChessboardSetup) (c : Fin 4 → ℤ) (x : Σ _ : AxisPair, Fin 4 → ℤ) : D.Plaquette :=
  ⟨pointOf D (c + x.2), x.1.1.1, x.1.1.2, x.1.2⟩
theorem boundaryPlaquetteCount_le {B : Set AmbientSpace} {c : Fin 4 → ℤ} {q : ℤ} (hB : IsCubeOf (D := D) B c q) :
    D.boundaryPlaquetteCount B ≤ (pairSlabIndices {0, q} (Finset.Icc 1 q)).card := by
  refine ncard_le_card_of_surj _ (faceOf D c) ?_
  rintro p ⟨hin, b, hb, hout⟩; obtain ⟨i, hi, hcorner⟩ := exists_coords c p.corner
  refine ⟨⟨⟨(p.lowAxis, p.highAxis), p.lowAxis_lt_highAxis⟩, i⟩, ?_, ?_⟩
  · simp only [pairSlabIndices, Finset.mem_sigma, Finset.mem_univ, true_and]
    by_contra hn; rw [Finset.mem_union, not_or] at hn
    have e₁ := step_iff hn.1; have e₂ := step_iff hn.2
    have cross := (hi.step p.lowAxis).step p.highAxis
    have h₁ := forwardFrom_mem_boxLinks_iff (κ := p.lowAxis) hB hi (hi.step _)
    have h₂ := forwardFrom_mem_boxLinks_iff hB (hi.step p.lowAxis) cross
    rw [add_right_comm] at cross; have h₃ := forwardFrom_mem_boxLinks_iff hB (hi.step p.highAxis) cross
    have h₄ := forwardFrom_mem_boxLinks_iff (κ := p.highAxis) hB hi (hi.step _)
    have hstart : InCube q i := by
      simp only [ElementaryPlaquette.edges, List.exists_mem_cons_iff, h₁,h₂,h₃,h₄,e₁,e₂,
        List.not_mem_nil, false_and, exists_false, or_false] at hin
      exact hin.elim And.left (fun h => h.elim And.left (fun h => h.elim And.left And.left))
    have hop : InCube q (fun μ =>
        i μ + (if μ = p.lowAxis then 1 else 0) + if μ = p.highAxis then 1 else 0) := by
      intro μ; by_cases hh : μ = p.highAxis
      · subst μ; simpa [p.lowAxis_lt_highAxis.ne'] using (e₂.mpr hstart) p.highAxis
      · simpa [hh] using (e₁.mpr hstart) μ
    suffices hall : ∀ a ∈ p.edges, a ∈ D.boxLinks B from hout (hall b hb)
    simp only [ElementaryPlaquette.edges, List.forall_mem_cons, h₁,h₂,h₃,h₄,e₁,e₂,
      hstart,hop,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  · exact ElementaryPlaquette.ext hcorner.symm rfl rfl
def linearSize (D : ChessboardSetup) : ℕ := 2 * D.L ^ ((D.m : ℕ) + (D.K : ℕ))
theorem torusSide_eq (D : ChessboardSetup) : PeriodicLattice.torusSide D.L D.m = ((linearSize D : ℤ) : ℝ) * D.mesh := by
  have hL : 0 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  simpa [linearSize, ChessboardSetup.mesh] using SourcesAndGluing.torusSide_eq_intCast_mul_meshSize hL D.m D.K
theorem boundary_bound {D : ChessboardSetup} (g : ReflectionGrid D) :
    (D.boundaryPlaquetteCount (g.block 0) : ℝ) ≤ 24 * (PeriodicLattice.torusSide D.L D.m / D.mesh) ^ 3 := by
  have hq := torusSide_eq D
  obtain ⟨c, hc⟩ := exists_cube g 0 hq
  have h₁ := (boundaryPlaquetteCount_le hc).trans (card_pairSlabIndices_le _ _)
  have hE : ({0, (linearSize D : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have hI : (Finset.Icc (1 : ℤ) (linearSize D : ℤ)).card = linearSize D := by simp
  rw [hI] at h₁
  have h₂ : D.boundaryPlaquetteCount (g.block 0) ≤ 24 * linearSize D ^ 3 := by
    have := Nat.mul_le_mul_right (linearSize D ^ 3) hE; omega
  rw [hq, mul_div_assoc, div_self D.mesh_pos.ne', mul_one]; exact_mod_cast h₂
end BoxBoundaryCount

open InfiniteLattice
open NormalFamilies.OpenCylinder (density_ratio)

/-! Enlarging the test torus lets us use exactly the same Wilson window on both
sides of the comparison. Only plaquettes meeting the window's boundary can
distinguish the two exterior configurations. -/
namespace WindowComparison

variable {D : ChessboardSetup} {B : Set AmbientSpace}

def window (D : ChessboardSetup) (B : Set AmbientSpace) : LinkWindow D.mesh :=
  ⟨D.boxLinks B,fun _ hb => mem_positiveLinks_iff.mp (D.coe_boxLinks_subset_positive B hb)⟩

private theorem action_change (hp : PlaquetteProperties D.mesh)
    {U V : D.GaugeField} (h : ∀ b ∈ D.boxLinks B, U b = V b) :
    |(window D B).windowAction U - (window D B).windowAction V| ≤ 2 * (D.boundaryPlaquetteCount B : ℝ) := by
  let W := window D B
  have hf := hp.2.2.2.2.2 W
  let I := hf.toFinset
  let J := I.filter fun p => ∃ b ∈ p.edges, b ∉ W.links
  have hc : J.card = D.boundaryPlaquetteCount B := by
    rw [← Set.ncard_coe_finset]; unfold ChessboardSetup.boundaryPlaquetteCount
    refine congrArg Set.ncard (Set.ext fun p => ?_)
    rw [Finset.mem_coe, Finset.mem_filter, hf.mem_toFinset]; rfl
  let f p := faceEnergy U p - faceEnergy V p
  have he : W.windowAction U - W.windowAction V = ∑ p ∈ J, f p := by
    change (∑ᶠ p ∈ facesMeeting (W.links : Set _), faceEnergy U p) -
      (∑ᶠ p ∈ facesMeeting (W.links : Set _), faceEnergy V p) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ I) (f := f) ?_).symm
    exact @fun p hi hn => sub_eq_zero.mpr (Complex.ofReal_inj.mp ((hp.2.2.2.2.1 p).2 U V fun b hb =>
      h b (Classical.byContradiction fun h' => hn (Finset.mem_filter.mpr ⟨hi,b,hb,h'⟩))))
  rw [he, ← hc, mul_comm]; refine (Finset.abs_sum_le_sum_abs _ J).trans ?_
  simpa using Finset.sum_le_card_nsmul J (fun p => |f p|) 2 (fun p _ => by
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hp.1 p V).1).trans (hp.1 p U).2,
      (sub_le_self _ (hp.1 p U).1).trans (hp.1 p V).2⟩)

theorem kernel_le (hf : GaugeFieldsAreLinkFamilies D.mesh_pos) (hp : PlaquetteProperties D.mesh)
    (F : D.GaugeField → ℝ) (hF : IsBoundedObservable fun U => (F U : ℂ))
    (hfn : ∀ U, 0 ≤ F U) (hlocal : DependsOnlyOnLinks (D.boxLinks B : Set D.Link) (fun U => (F U : ℂ)))
    (ξ η : D.GaugeField) : ((window D B).conditionalExpectation D.mesh_pos D.β (fun U => (F U : ℂ)) ξ).re ≤
      Real.exp (4 * D.β * (D.boundaryPlaquetteCount B : ℝ)) *
        ((window D B).conditionalExpectation D.mesh_pos D.β (fun U => (F U : ℂ)) η).re := by
  let W := window D B
  have : BorelSpace W.Assignments := Pi.borelSpace
  let G (x : W.Assignments) (U) := W.glue D.mesh_pos x U
  let w (U : D.GaugeField) (x : W.Assignments) := -D.β * W.windowAction (G x U)
  let f (x : W.Assignments) := F (G x ξ)
  have agree (x : W.Assignments) (U V) (b) (hb : b ∈ W.links) : G x U b = G x V b :=
    (GibbsClassProof.glue_apply_of_mem _ _ _ _ hb).trans (GibbsClassProof.glue_apply_of_mem _ _ _ _ hb).symm
  have hc (U : D.GaugeField) : Continuous fun x => G x U := (hf.2.2 W).comp (continuous_id.prodMk continuous_const)
  have hw (U : D.GaugeField) : Continuous (w U) :=
    continuous_const.mul ((W.continuous_windowAction (hp.2.2.2.2.2 W)).comp (hc U))
  let Z U := ∫ x, Real.exp (w U x) ∂W.haarProd
  have hZ (U) : 0 < Z U :=
    integral_exp_pos ((hw U).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hk (U) : (W.conditionalExpectation D.mesh_pos D.β (fun V => (F V : ℂ)) U).re =
      (∫ x, f x * Real.exp (w U x) ∂W.haarProd) / Z U := by
    have he (x) : (F (W.glue D.mesh_pos x U) : ℂ) = (f x : ℂ) := hlocal _ _ (funext fun b => agree x U ξ b.1 b.2)
    simp only [LinkWindow.conditionalExpectation, he, ← Complex.ofReal_mul, integral_complex_ofReal,
      ← Complex.ofReal_div, Complex.ofReal_re]
    rfl
  have hi (U) : Integrable (fun x => f x * Real.exp (w U x)) W.haarProd := by
    obtain ⟨hm,M,hM⟩ := hF
    have hfm : Measurable f := by
      simpa only [Function.comp_def, Complex.ofReal_re] using Complex.measurable_re.comp (hm.comp (hc ξ).measurable)
    refine ((hw U).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
      hfm.aestronglyMeasurable (c := M) (ae_of_all _ fun x => ?_)
    simpa [f, Complex.norm_real] using hM (G x ξ)
  let d := 4 * D.β * (D.boundaryPlaquetteCount B : ℝ)
  have he (x y) : |(w η x - w ξ x) - (w η y - w ξ y)| ≤ d := by
    have h (z) : |w η z - w ξ z| ≤ D.β * (2 * (D.boundaryPlaquetteCount B : ℝ)) := by
      unfold w; rw [← mul_sub, abs_mul, abs_neg, abs_of_pos D.beta_pos]
      exact mul_le_mul_of_nonneg_left (action_change hp (agree z η ξ)) D.beta_pos.le
    exact (abs_sub _ _).trans ((add_le_add (h x) (h y)).trans_eq (by unfold d; ring))
  rw [hk ξ,hk η, ← mul_div_assoc,le_div_iff₀ (hZ η), ← integral_div, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono (((hi ξ).div_const _).mul_const _) ((hi η).const_mul _) (fun x => ?_)
  have h := (abs_le.mp (density_ratio (μ := W.haarProd) (hw ξ) (hw η) he x)).2
  have hr : Real.exp (w ξ x) * Z η / Z ξ ≤ Real.exp d * Real.exp (w η x) := by unfold Z; linarith only [h]
  convert mul_le_mul_of_nonneg_left hr (show 0 ≤ f x from hfn _) using 1 <;> ring

end WindowComparison
open Filter in
def GibbsBoundByTorusOnBlock.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D)
    (ν : Measure D.GaugeField), IsGibbs D.β ν → ∀ H : D.GaugeField → ℂ, IsBoundedObservable H →
    (∀ U, (H U).im = 0) → IsRegionMeasurable g.fundamentalBlockInterior H → ∀ᶠ j : ℕ+ in atTop,
    Real.exp ((∫ U, H U ∂ν).re - 96 * D.β * (PeriodicLattice.torusSide D.L D.m / D.mesh) ^ 3) ≤
    ‖(D.withExponent j).liftedExpectation fun U => Complex.exp (H U)‖
end YangMills.Construction.ChessboardTori
