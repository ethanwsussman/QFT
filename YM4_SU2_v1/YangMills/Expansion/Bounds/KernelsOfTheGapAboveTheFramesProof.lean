import YangMills.Expansion.Frames.GroupGapIsSmoothProof
import YangMills.Expansion.Coupling.ContoursAtTheLeastFieldHaveKernelsProof
import YangMills.Response.Frames.CurvesOfTheFrames
import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
open scoped Classical
namespace YangMills.Construction.Interpolation
open scoped Quaternion Topology
open YangMills.Construction.BlockAverages hiding bondSpread
open YangMills.Construction.ColdStepAtMirrorFrames
namespace CoordinateDecay
theorem abs_iteratedFDeriv_comp_single_le (hF : Calculus.FaaDiBrunoAt) {n : ℕ} (g : ℝ → ℝ) (ρ : (Fin n → ℝ) → ℝ)
    (hg : ContDiffAt ℝ n g (ρ 0)) (hρ : ContDiffAt ℝ n ρ 0) (hn : 1 ≤ n) (M B r : ℝ) (w : Finset (Fin n) → ℝ)
    (hM0 : 0 ≤ M) (hB : 1 ≤ B) (hr : 0 ≤ r) (hM : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k g (ρ 0)‖ ≤ M)
    (hb : ∀ (k : ℕ) (e : Fin k → Fin n), StrictMono e → 1 ≤ k →
      |iteratedFDeriv ℝ k ρ 0 (fun i => Pi.single (e i) (1 : ℝ))| ≤ B * Real.exp (-(r * w (Finset.univ.image e))))
    (hw : ∀ c : OrderedFinpartition n, w Finset.univ ≤ ∑ m, w (Finset.univ.image (c.emb m))) :
    |iteratedFDeriv ℝ n (g ∘ ρ) 0 (fun i => Pi.single i (1 : ℝ))| ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) * (M * B ^ n * Real.exp (-(r * w Finset.univ))) := by
  rw [hF (Fin n → ℝ) ℝ ℝ g ρ n 0 hg hρ, ← Finset.card_univ, ← nsmul_eq_mul, mul_assoc M]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_)
  let v (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) ρ 0 ((fun i => Pi.single i (1 : ℝ)) ∘ c.emb i)
  refine (ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le (m := v)
    (b := fun m => B * Real.exp (-(r * w (Finset.univ.image (c.emb m))))) (hM _ (c.length_pos hn) c.length_le)
    (fun m => hb _ _ (c.emb_strictMono m) (c.partSize_pos m))).trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  refine mul_le_mul (pow_le_pow_right₀ hB c.length_le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum] using! neg_le_neg (mul_le_mul_of_nonneg_left (hw c) hr)
variable {F : BlockFrame}
theorem cellSetDiameter_le_sum (hs : ∀ i, 0 < F.extent i) {n : ℕ} (c₀ : F.Cell) (cell : Fin n → F.Cell)
    (c : OrderedFinpartition n) : cellSetDiameter ({c₀} ∪ (Finset.univ : Finset (Fin n)).image cell) ≤
    ∑ m, cellSetDiameter ({c₀} ∪ (Finset.univ.image (c.emb m)).image cell) := by
  let P (m : Fin c.length) : Finset F.Cell := {c₀} ∪ (Finset.univ.image (c.emb m)).image cell
  refine (cellSetDiameter_mono_of_subset ?_).trans
    (cellSetDiameter_biUnion_le_of_common_point (CellSums.cellSupDist_triangle hs) Finset.univ P
      (z := c₀) (fun m _ => by simp [P]))
  intro x hx; rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c.index i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    exact Finset.mem_image.2 ⟨i, Finset.mem_image.2 ⟨c.invEmbedding i, Finset.mem_univ _, c.emb_invEmbedding i⟩, rfl⟩
end CoordinateDecay

namespace GapKernelProof
open CoordinateDecay
open Subfamily (subfamilyMap subfamilyMap_single sum_subfamilyMap_smul)
private theorem exists_split_of_strictMono {l j k : ℕ} (e : Fin k → Fin (l + j)) (he : StrictMono e) : ∃ (l' j' : ℕ)
    (hk : k = l' + j') (eb : Fin l' → Fin l) (ec : Fin j' → Fin j), (∀ i, e (Fin.cast hk.symm (Fin.castAdd j' i)) =
    Fin.castAdd j (eb i)) ∧ ∀ i, e (Fin.cast hk.symm (Fin.natAdd l' i)) = Fin.natAdd l (ec i) := by
  set A := Finset.univ.filter fun p : Fin k => (e p).1 < l with hA
  set l' := A.sup fun p => p.1 + 1 with hl'
  have hp (p : Fin k) : p.1 < l' ↔ (e p).1 < l := by
    constructor <;> intro h
    · obtain ⟨q, hq, hpq⟩ := Finset.lt_sup_iff.1 h
      exact lt_of_le_of_lt (Fin.le_def.1 (he.monotone (show p ≤ q from Nat.lt_succ_iff.mp hpq)))
        (Finset.mem_filter.1 hq).2
    · exact Finset.le_sup (f := fun p : Fin k => p.1 + 1) (show p ∈ A from Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hle : l' ≤ k := Finset.sup_le fun p _ => p.2
  have hk : k = l' + (k - l') := by omega
  have hn (i : Fin (k - l')) : l ≤ (e ⟨l' + i.1, by omega⟩).1 := by
    by_contra h
    have := (hp _).2 (not_le.1 h); simp at this
  refine ⟨l', k - l', hk, fun i => ⟨(e ⟨i.1, by omega⟩).1, (hp _).1 i.2⟩,
    fun i => ⟨(e ⟨l' + i.1, by omega⟩).1 - l, ?_⟩, fun _ => Fin.ext rfl, ?_⟩
  · have h1 := (e ⟨l' + i.1, by omega⟩).2
    have h2 := hn i; omega
  · exact fun i => Fin.ext (Nat.add_sub_of_le (hn i)).symm
section Kernels
variable {F : BlockFrame}
private theorem jointDisplacement_comp_subfamilyMap {E : Type} {l j l' j' : ℕ}
    (G : StepVariable (finiteCells F) → F.GaugeField F.top → E)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) (b : Fin l → ↥(chordBonds (finiteCells F)))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
    (e : Fin (l' + j') → Fin (l + j)) (eb : Fin l' → Fin l) (ec : Fin j' → Fin j)
    (h1 : ∀ i, e (Fin.castAdd j' i) = Fin.castAdd j (eb i)) (h2 : ∀ i, e (Fin.natAdd l' i) = Fin.natAdd l (ec i)) :
    jointDisplacement G η V b u c X ∘ subfamilyMap e =
      jointDisplacement G η V (b ∘ eb) (u ∘ eb) (c ∘ ec) (X ∘ ec) := funext fun σ => by
  have hp : displacedPoint η b u (fun i => subfamilyMap e σ (Fin.castAdd j i)) =
      displacedPoint η (b ∘ eb) (u ∘ eb) (fun i => σ (Fin.castAdd j' i)) := by
    unfold displacedPoint; congr 1
    let f : Fin (l + j) → StepVariable (finiteCells F) := Fin.addCases (fun i => Pi.single (b i) (u i)) (fun _ => 0)
    simpa [f, Fin.sum_univ_add, h1, h2, Pi.single_smul] using sum_subfamilyMap_smul e σ f
  suffices hs : bondSpread c X (fun i => subfamilyMap e σ (Fin.natAdd l i)) =
      bondSpread (c ∘ ec) (X ∘ ec) (fun i => σ (Fin.natAdd l' i)) by simp only [Function.comp_apply, jointDisplacement, hp, hs]
  funext y i
  let f : Fin (l + j) → imaginaryQuaternions :=
    Fin.addCases (fun _ => 0) (fun m => if c m = (y, i) then X m else 0)
  simpa [bondSpread, f, Fin.sum_univ_add, h1, h2, smul_ite] using sum_subfamilyMap_smul e σ f
noncomputable def slotCell {l j : ℕ} (b : Fin l → ↥(chordBonds (finiteCells F))) (c : Fin j → F.Site F.top × Fin 4) :
    Fin (l + j) → F.Cell := Fin.addCases (fun i => enclosingCell (b i).1.1) (fun i => (c i).1)
end Kernels
theorem exists_mixedOrderMajorant {α : Type*} (D : α → ℕ → ℕ → ℝ) (hD : ∀ T l j, 0 < D T l j) :
    ∃ B : α → ℕ → ℕ → ℝ, (∀ T l j, 1 ≤ B T l j) ∧ ∀ T l j l' j', l' ≤ l → j' ≤ j → D T l' j' ≤ B T l j := by
  let box (l j : ℕ) := Finset.range (l + 1) ×ˢ Finset.range (j + 1)
  refine ⟨fun T l j => 1 + ∑ p ∈ box l j, D T p.1 p.2, fun _ _ _ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (hD _ _ _).le), ?_⟩
  refine @fun T l j l' j' hl hj => le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => D T p.1 p.2) (fun _ _ => (hD _ _ _).le)
    (show (l', j') ∈ box l j by simp [box, Nat.lt_succ_iff, hl, hj])

theorem hasDecayingKernelAt_of_scalar_comp {F : BlockFrame} {l j : ℕ} (hF : Calculus.FaaDiBrunoAt)
    (G H : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (g : ℝ → ℝ)
    (y : F.Cell) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top)
    (b : Fin l → FrameChordBond F) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
    {M B r : ℝ} (hM0 : 0 ≤ M) (hB : 1 ≤ B) (hr0 : 0 ≤ r) (hlj : 1 ≤ l + j) (hpos : ∀ i, 0 < F.extent i)
    (hρ : ContDiffAt ℝ (l + j : ℕ) (jointDisplacement G η V b u c X) 0)
    (hgc : ContDiffAt ℝ (l + j : ℕ) g (jointDisplacement G η V b u c X 0))
    (hev : jointDisplacement H η V b u c X =ᶠ[𝓝 0] g ∘ jointDisplacement G η V b u c X)
    (hM : ∀ k, 1 ≤ k → k ≤ l + j → ‖iteratedFDeriv ℝ k g (jointDisplacement G η V b u c X 0)‖ ≤ M)
    (hslots : ∀ (l' j' : ℕ) (eb : Fin l' → Fin l) (ec : Fin j' → Fin j), l' ≤ l → j' ≤ j → 1 ≤ l' + j' →
      |jointMixedDeriv G η V (b ∘ eb) (u ∘ eb) (c ∘ ec) (X ∘ ec)| ≤
        B * Real.exp (-(r * cellSetDiameter ({y} ∪ chordBondCells (b ∘ eb) ∪ topBondCells (c ∘ ec))))) :
    HasDecayingKernelAt H ((Fintype.card (OrderedFinpartition (l + j)) : ℝ) * (M * B ^ (l + j)) + 1)
      r {y} η V b u c X := by
  refine ⟨(hgc.comp 0 hρ).congr_of_eventuallyEq hev, ?_⟩
  set w : Finset (Fin (l + j)) → ℝ := fun S => (cellSetDiameter ({y} ∪ S.image (slotCell b c)) : ℝ) with hw
  have hcomp := abs_iteratedFDeriv_comp_single_le hF g (jointDisplacement G η V b u c X) hgc hρ hlj M B r w hM0 hB hr0 hM
    (fun k e he hk => by
      obtain ⟨l', j', hkj, eb, ec, h1, h2⟩ := exists_split_of_strictMono e he
      subst hkj; simp only [Fin.cast_refl, id] at h1 h2
      have hbi : Function.Injective eb := fun i i' h =>
        Fin.castAdd_inj.mp (he.injective (by rw [h1, h1, h] : e (Fin.castAdd j' i) = e (Fin.castAdd j' i')))
      have hci : Function.Injective ec := fun i i' h =>
        (Fin.natAdd_inj l').mp (he.injective (by rw [h2, h2, h] : e (Fin.natAdd l' i) = e (Fin.natAdd l' i')))
      have hle : l' + j' ≤ l + j := by simpa using Fintype.card_le_of_injective e he.injective
      have hs := hslots l' j' eb ec (by simpa using Fintype.card_le_of_injective eb hbi)
        (by simpa using Fintype.card_le_of_injective ec hci) hk
      rw [jointMixedDeriv, ← jointDisplacement_comp_subfamilyMap G η V b u c X e eb ec h1 h2,
        FlowDerivative.iteratedFDeriv_comp_clm_zero _ _ (l' + j') (hρ.of_le (by exact_mod_cast hle))] at hs
      simp only [subfamilyMap_single] at hs
      refine hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by linarith))
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (cellSetDiameter_mono_of_subset ?_)) hr0
      rw [Finset.union_assoc]
      refine Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_iff.2 ?_)
      intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      induction i using Fin.addCases with
      | left q =>
        rw [h1]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, by simp [slotCell]⟩)
      | right q =>
        rw [h2]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, by simp [slotCell]⟩))
    (fun cc => by
      have := cellSetDiameter_le_sum hpos y (slotCell b c) cc; simp only [hw]
      exact_mod_cast this)
  have hs : Finset.univ.image (slotCell b c) = chordBondCells b ∪ topBondCells c := by
    ext v
    simp only [Finset.mem_union, chordBondCells, topBondCells, Finset.mem_image, Finset.mem_univ, true_and]
    rw [← (finSumFinEquiv (m := l) (n := j)).exists_congr_right, Sum.exists]; simp [slotCell]
  unfold jointMixedDeriv; rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (l + j)).self_of_nhds]
  simp only [hw, hs, ← Finset.union_assoc] at hcomp; rw [← mul_assoc] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
/-- A scalar function of the contour norm preserves the mixed kernel decay if its derivatives
in the logarithmic variable are uniformly bounded throughout the range of the contour. -/
theorem contourScalarKernelBounds_of_log (hC : contourKernelDerivBound) (hF : Calculus.FaaDiBrunoAt)
    (K g : ℝ → ℝ → ℝ → ℝ) (Mk : ℝ → ℕ → ℝ) (hscalar : ∀ a x : ℝ, 0 < a → 0 < x → 2 ≤ a * x → ∀ r : ℝ,
    1 / 2 ≤ r → r ≤ 1 → K a x r = g a x (Real.log r) ∧ (∀ n : ℕ, ContDiffAt ℝ n (g a x) (Real.log r)) ∧
    ∀ k : ℕ, 1 ≤ k → ‖iteratedFDeriv ℝ k (g a x) (Real.log r)‖ ≤ Mk a k) : ContourScalarKernelBounds K := by
  obtain ⟨D, pD, hC⟩ := hC
  let Mbar (a : ℝ) := runningMax (Mk a)
  obtain ⟨Dhat, hDhat1, hDle⟩ := exists_mixedOrderMajorant D pD
  have hMbar0 (a n) : 0 ≤ Mbar a n := Estimates.runningMax_nonneg _ _
  refine ⟨fun T l j => (Fintype.card (OrderedFinpartition (l + j)) : ℝ) * (Mbar T.a (l + j) * Dhat T l j ^ (l + j)) + 1,
    fun T l j => ?_, ?_⟩
  · have h1 := hMbar0 T.a (l + j)
    positivity [(show 0 < Dhat T l j by linarith [hDhat1 T l j])]
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_kernel_bounds (fun _ _ _ _ => 1),
    eventuallyInParameters_iff.mp hC] with T h gC
  obtain ⟨ho, -, -, hn₀, hy, -⟩ := h
  have ha := ho.one_le_a; have hκ := ho.κ_pos
  intro x t F V s η hx hTop hV hs hs' hη c₀ l j b u c X hlj hu hX
  have hpos : ∀ i, 0 < F.extent i := IsCubicTopTorus.extent_ge hTop (m := 1) (by omega)
  obtain ⟨hlarge, hρ, -⟩ := gC x t F V s η hx hTop hV hs hs' hη c₀ l j b u c X hlj hu hX
  let R : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ := fun ζ W =>
    ‖BlockAverages.contourAverage (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W ζ) c₀‖
  let G := fun ζ W => Real.log (R ζ W)
  change ∀ᶠ τ in 𝓝 0, 1 / 2 ≤ jointDisplacement R η V b u c X τ at hlarge
  have hA : 2 ≤ T.a * x := by nlinarith
  have hscalar' := hscalar T.a x (by linarith) (by linarith) hA
  have hup (τ) : jointDisplacement R η V b u c X τ ≤ 1 :=
    norm_contourAverage_le_one (F := F) (by rw [hTop.1]; exact ho.odd_L) _ c₀
  have hz := hscalar' _ hlarge.self_of_nhds (hup 0)
  have hev : jointDisplacement (fun ζ W => K T.a x (R ζ W)) η V b u c X =ᶠ[𝓝 0]
    (g T.a x) ∘ jointDisplacement G η V b u c X := hlarge.mono fun τ hτ => (hscalar' _ hτ (hup τ)).1
  apply hasDecayingKernelAt_of_scalar_comp hF G _ (g T.a x) c₀.1 η V b u c X (r := 2 ^ 8 * T.κ)
    (hMbar0 T.a (l + j)) (hDhat1 (rateParameters T) l j) (by positivity) hlj hpos hρ (hz.2.1 _) hev
  · exact @fun k hk hkn => (hz.2.2 k hk).trans (Estimates.le_runningMax _ hk hkn)
  · intro l' j' eb ec hl' hj' hk
    have h := (gC x t F V s η hx hTop hV hs hs' hη c₀ l' j' (b ∘ eb) (u ∘ eb) (c ∘ ec) (X ∘ ec) hk
      (fun i => hu _) (fun i => hX _)).2.2
    exact h.trans (mul_le_mul_of_nonneg_right (hDle (rateParameters T) l j l' j' hl' hj') (Real.exp_pos _).le)
end GapKernelProof
theorem gapKernelBounds_holds (hC : contourKernelDerivBound)
    (hDG : HaarGapScaleBounds) (hF : Calculus.FaaDiBrunoAt) : gapKernelBounds := by
  let I := Set.Icc (Real.log (1 / 2)) 0
  choose M _ hb using fun k => hDG (show IsCompact I from isCompact_Icc)
    Real.exp k (fun _ _ => Real.contDiff_exp.contDiffAt) (fun p _ => Real.exp_pos p)
  apply GapKernelProof.contourScalarKernelBounds_of_log hC hF (fun a x r => haarGap (a * x * r))
    (fun a x p => haarGap (a * x * Real.exp p)) (fun _ => M)
  intro a x _ _ hax r hr hr'; have hr0 : 0 < r := by linarith
  refine ⟨by rw [Real.exp_log hr0], fun n => ?_, fun k hk => ?_⟩
  · exact (HaarGap.analyticAt_haarGap _).contDiffAt.comp _ (contDiffAt_const.mul Real.contDiff_exp.contDiffAt)
  · have hi : Real.log r ∈ I := ⟨Real.log_le_log (by norm_num) hr, Real.log_nonpos hr0.le hr'⟩
    simpa only [iteratedFDeriv_sub_const_apply hk] using hb k (a * x) (by linarith) (Real.log r) hi k le_rfl
end YangMills.Construction.Interpolation

namespace YangMills.Construction.Interpolation
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames Topology
namespace PartsSizes
variable {F : BlockFrame}
theorem bondSpan_at_bounds (Y : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (l : Fin k) :
    bondSpan (c l).1 c ≤ bondSpan Y c ∧ siteSupDist (c l).1 Y ≤ bondSpan Y c :=
  ⟨bondSpan_le_of_distances (bondSpan_ge_pairwise_siteSupDist Y c l) (bondSpan_ge_pairwise_siteSupDist Y c),
    (BlockLines.cellSupDist_comm _ _).trans_le (bondSpan_ge_siteSupDist Y c l)⟩
variable {ι : Type} [Fintype ι] {ρ x W₀ : ℝ} in
theorem quadBound_mono {B B' : ℝ} {H : BondField ι → ℝ} (hW : 0 ≤ W₀) (hB : B ≤ B')
    (h : QuadraticEnvelope ρ x W₀ B H) : QuadraticEnvelope ρ x W₀ B' H := by
  obtain ⟨w, hw, hs, hb⟩ := h
  exact ⟨w, hw, hs.trans (mul_le_mul_of_nonneg_left hB hW), fun η hη =>
    (hb η hη).trans (add_le_add hB le_rfl)⟩
-- Cell Bounds
variable {ρ x κ : ℝ}
def CellWeightsBounded (F : BlockFrame) (κ W₀ : ℝ) : Prop := ∀ Y : F.Cell, ∑ b : FrameChordBond F,
    Real.exp (-(2 ^ 6 * κ * cellSupDist (enclosingCell b.1.1) Y)) ≤ W₀
theorem quadBound_of_value {W₀ C : ℝ} {Y : F.Cell} {n : ℕ} {H : StepVariable (finiteCells F) → ℝ}
    (hW : CellWeightsBounded F κ W₀) (hC : 0 ≤ C) (hv : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
      |H η| ≤ C * (x * localSqNorm κ Y η + 1) * Real.exp (-(2 ^ 6 * κ * n))) :
    QuadraticEnvelope ρ x W₀ (C * Real.exp (-(2 ^ 6 * κ * n))) H := by
  refine quadraticEnvelope_of_weight
    (w := fun b : FrameChordBond F => Real.exp (-(2 ^ 6 * κ * cellSupDist (enclosingCell b.1.1) Y)))
    (by positivity) (fun _ => (Real.exp_pos _).le) (hW Y) fun η hη => ?_
  exact (hv η hη).trans_eq (mul_right_comm _ _ _)
theorem quadBound_of_gradNorm {W₀ C : ℝ} {Y : F.Cell} {n : ℕ} {G : StepVariable (finiteCells F) → ℝ}
    (hW : CellWeightsBounded F κ W₀) (hC : 0 ≤ C) (hx : 1 ≤ x) (hG0 : ∀ η, 0 ≤ G η) (hv : ∀ η : StepVariable
    (finiteCells F), (∀ b, ‖η b‖ < ρ) → G η ≤ C * (x * Real.sqrt (localSqNorm κ Y η) + 1) * Real.exp
    (-(2 ^ 6 * κ * n))) : QuadraticEnvelope ρ x W₀ (Real.sqrt x * (2 * C) * Real.exp (-(2 ^ 6 * κ * n))) G := by
  refine quadBound_of_value (Y := Y) hW (by positivity) fun η hη => ?_
  rw [abs_of_nonneg (hG0 η)]; refine (hv η hη).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (ObservableSizes.mul_sqrt_add_one_le hx
    (ObservableSizes.localSqNorm_nonneg κ Y η)) hC).trans_eq ?_
  ring
theorem CellDerivBound.mono {C C' : ℝ} {Y : F.Cell} {n : ℕ} {nb : (FrameChordBond F) → ℕ}
    {H : StepVariable (finiteCells F) → ℝ} (hx : 0 ≤ x) (hC : C ≤ C') (h : CellDerivBound ρ x κ C Y n nb H) :
    CellDerivBound ρ x κ C' Y n nb H := by
  refine ⟨h.smooth, fun η hη => (h.abs_le η hη).trans ?_, fun η b hη => (h.gradNorm_le η b hη).trans ?_⟩
  all_goals
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (add_nonneg (mul_nonneg hx ?_) zero_le_one)) (Real.exp_pos _).le
  · exact ObservableSizes.localSqNorm_nonneg κ Y η
  · exact Real.sqrt_nonneg _
theorem cellDerivBound_partCentredDeriv {C lam : ℝ} {ψ : ExponentParts F} {V : F.GaugeField F.top} {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (Y : F.Cell) (hx0 : 0 < x)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hb : CellDerivBound ρ x κ C Y (bondSpan Y c) (fun b => bondSpanWithCell Y (enclosingCell b.1.1) c)
      (fun η => bondDeriv (fun V' => ψ Y V' η) V c X)) :
    CellDerivBound ρ x κ (C + lam) Y (bondSpan Y c) (fun b => bondSpanWithCell Y (enclosingCell b.1.1) c)
      (partCentredDeriv ψ lam x Y V c X) := by
  unfold partCentredDeriv; rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hnb (b : FrameChordBond F) (hb' : enclosingCell b.1.1 = Y) :
        bondSpanWithCell Y (enclosingCell b.1.1) c = 0 := by
      simp [hb', bondSpanWithCell, bondSpan, Finset.univ_unique, siteSupDist]
    simpa only [SharedProofs.bondDeriv_fin_zero] using!
      CellDerivBound.sub_cellQuadratic (lam := lam) (by simp [bondSpan]) hx0.le hC hlam hnb hb
  · have he (η) := bondDeriv_sub_const_of_ne_zero hk0.ne' (fun V' => ψ Y V' η) (cellQuadratic lam x Y η) V c X
    simpa only [he] using! hb.mono hx0.le (le_add_of_nonneg_right hlam)
/-- The same sum of weights bounds both values and gradient norms. -/
theorem quadBound_of_cell_sum {W₀ C S a : ℝ} (z : F.Cell)
    (n : F.Cell → ℕ) (G : F.Cell → StepVariable (finiteCells F) → ℝ)
    {H : StepVariable (finiteCells F) → ℝ} (hW : 0 ≤ W₀) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hS : ∑ Y ∈ finiteCells F, Real.exp (-(2 ^ 5 * κ * siteSupDist z Y)) ≤ S)
    (hdec : ∀ Y, Real.exp (-(2 ^ 6 * κ * n Y)) ≤ a * Real.exp (-(2 ^ 5 * κ * siteSupDist z Y)))
    (hg : ∀ Y, QuadraticEnvelope ρ x W₀ (C * Real.exp (-(2 ^ 6 * κ * n Y))) (G Y))
    (hH : ∀ η, (∀ b, ‖η b‖ < ρ) → |H η| ≤ ∑ Y ∈ finiteCells F, |G Y η|) :
    QuadraticEnvelope ρ x W₀ ((1 + S) * C * a) H := by
  have hs : ∑ Y ∈ finiteCells F, C * Real.exp (-(2 ^ 6 * κ * n Y)) ≤ (1 + S) * C * a := by
    rw [← Finset.mul_sum, show (1 + S) * C * a = C * (a * (1 + S)) by ring]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun Y _ => hdec Y).trans ?_) hC
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS.trans (le_add_of_nonneg_left zero_le_one)) ha
  unfold QuadraticEnvelope at hg; choose w hw hsum hb using hg
  refine ⟨fun b => ∑ Y ∈ finiteCells F, w Y b, fun b => Finset.sum_nonneg fun Y _ => hw Y b, ?_, fun η hη => ?_⟩
  · rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun Y _ => hsum Y).trans ?_
    simpa only [← Finset.mul_sum] using! mul_le_mul_of_nonneg_left hs hW
  · refine (hH η hη).trans ((Finset.sum_le_sum fun Y _ => hb Y η hη).trans ?_)
    rw [Finset.sum_add_distrib]; refine add_le_add hs (le_of_eq ?_)
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
end PartsSizes
open PartsSizes in
theorem PartsSizes.exponentPartsSizes_holds (hDer : Calculus.IteratedFDerivParamDiff)
    (hMom : ColdStepAtMirrorFrames.momentBoundOfQuadraticBound)
    (hDecay : ColdStepAtMirrorFrames.ExpDecaySumBounded) (hWt : CellCounting.ExpDecaySumBounded)
    (hFew : Estimates.cellBondsCardStatement) : exponentPartsSizes := fun L κ lam C hL hκ hlam hC => by
  obtain ⟨W₀, hW₀0, hW₀⟩ := hWt (4 * L ^ 4) (2 ^ 6 * κ) (by positivity)
  obtain ⟨W, hW0, hW⟩ := hWt (4 * L ^ 4) (2 * κ) (by positivity)
  obtain ⟨S, hS0, hS⟩ := hDecay (2 ^ 5 * κ) (by positivity)
  have hC₁0 : 0 ≤ C + lam := by positivity
  have hB0 : 0 ≤ (1 + S) * (2 * (C + lam)) := by positivity
  have hnum := lpMomentConstant_nonneg hlam hW₀0 hW0
  refine ⟨fun q => lpMomentConstant lam W₀ W q * ((1 + S) * (2 * (C + lam))), fun q => mul_nonneg (hnum q) hB0, ?_⟩
  intro F ρ x p ψ V Ψ K Y hFL hside hρ hx hcut hE hs4 hconv hslope k c X hk hX
  have hx0 : 0 < x := by linarith
  have hfew (z : F.Cell) :
      (Finset.univ.filter fun b : (FrameChordBond F) => enclosingCell b.1.1 = z).card ≤ 4 * L ^ 4 := by
    subst hFL; exact hFew F hL hside z
  have hWB : CellWeightsBounded F κ W₀ := hW₀ F (FrameChordBond F) (fun b => enclosingCell b.1.1) hfew
  have hsum2 (b₀ : FrameChordBond F) : ∑ b, Real.exp (-(2 * κ * chordBondDist F b b₀)) ≤ W :=
    hW F (FrameChordBond F) (fun b => enclosingCell b.1.1) hfew (enclosingCell b₀.1.1)
  have hb (Y' : F.Cell) : CellDerivBound ρ x κ C Y' (bondSpan Y' c)
    (fun b => bondSpanWithCell Y' (enclosingCell b.1.1) c) (fun η => bondDeriv (fun V' => ψ Y' V' η) V c X) :=
    cellDerivBound_of_partsBounds hDer hE hC Y' hk c X hX (fun η hη => hs4 Y' k c X η hk fun b => (hη b).le) hx0.le
  have hH := cellDerivBound_partCentredDeriv (lam := lam) c X Y hx0 hC hlam.le (hb Y)
  have hC₁B : C + lam ≤ (1 + S) * (2 * (C + lam)) := by nlinarith
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hMoments := hMom _ ρ x lam κ W W₀ (chordBondDist F) Ψ K p hρ hx0 hlam hκ.le hW0 hW₀0
    hcut (frameChord_pseudoMetric (F := F)) hconv hsum2 hslope
  have hSz := localSize_from_quadratic hMoments κ 0; simp only [sub_zero] at hSz
  have hB := quadBound_mono hW₀0 (mul_le_mul hC₁B (exp_decay_mono_rate hκ (bondSpan Y c)) (Real.exp_pos _).le hB0)
    (quadBound_of_value hWB hC₁0 hH.abs_le)
  have hG (b : FrameChordBond F) : QuadraticEnvelope ρ x W₀ (Real.sqrt x * ((1 + S) * (2 * (C + lam))) *
        (Real.exp (-(2 ^ 5 * κ * bondSpan Y c)) * Real.exp (-(2 * κ * (cellSupDist (enclosingCell b.1.1) Y : ℝ)))))
      (bondGradNorm (partCentredDeriv ψ lam x Y V c X) b) := by
    obtain ⟨hspan, hd, -⟩ := bondSpanWithCell_bounds Y (enclosingCell b.1.1) c
    refine quadBound_mono hW₀0 ?_ (quadBound_of_gradNorm (Y := Y)
      (n := bondSpanWithCell Y (enclosingCell b.1.1) c) hWB hC₁0 hx
      (fun η => LocalCalculus.bondGradNorm_nonneg _ b η) (fun η hη => hH.gradNorm_le η b hη))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hsx)
      (exp_decay_split_two hκ hspan ((BlockLines.cellSupDist_comm _ _).trans_le hd))
      (Real.exp_pos _).le (mul_nonneg hsx hB0)
  obtain ⟨hm, hl⟩ := hSz _ _ _ (fun b : FrameChordBond F => cellSupDist (enclosingCell b.1.1) Y)
    hB0 (Real.exp_pos _).le hH.smooth hB hG
  refine ⟨hH.smooth, ContDiffOn.sum fun Y' _ => (hb Y').smooth, hm, hl, ?_⟩
  · intro v l hv0 hv1
    have hv : |v| ≤ 1 := by rw [abs_of_nonneg hv0]; exact hv1
    have hsm : ContDiffOn ℝ 1 (fun η => v * exponentDerivSum ψ V c X η) (openBalls F ρ) :=
      contDiffOn_const.mul (ContDiffOn.sum fun Y' _ => (hb Y').smooth)
    let z := (c l).1
    let G (Y' : F.Cell) (η : StepVariable (finiteCells F)) := bondDeriv (fun V' => ψ Y' V' η) V c X
    have hsum := hS F F.top z (finiteCells F)
    refine (hSz _ _ _ _ hB0 (Real.exp_pos _).le hsm ?_ (fun b => ?_)).2
    · have hBC : (1 + S) * C ≤ (1 + S) * (2 * (C + lam)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine quadBound_mono hW₀0 (mul_le_mul_of_nonneg_right hBC (by positivity))
        (quadBound_of_cell_sum z (fun Y' => bondSpan Y' c) G hW₀0 hC (Real.exp_pos _).le hsum
          (fun Y' => ?_) (fun Y' => quadBound_of_value hWB hC (hb Y').abs_le) (fun η _ => ?_))
      · obtain ⟨hspan, hd⟩ := bondSpan_at_bounds Y' c l
        simpa using exp_decay_split_three hκ hspan hd (Nat.zero_le _)
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (Finset.abs_sum_le_sum_abs _ _)
    · have hBC : (1 + S) * (Real.sqrt x * (2 * C)) ≤ Real.sqrt x * ((1 + S) * (2 * (C + lam))) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hsx
      refine quadBound_mono hW₀0 (mul_le_mul_of_nonneg_right hBC (by positivity))
        (quadBound_of_cell_sum z (fun Y' => bondSpanWithCell Y' (enclosingCell b.1.1) c)
          (fun Y' => bondGradNorm (G Y') b) hW₀0 (by positivity) (by positivity) hsum (fun Y' => ?_)
          (fun Y' => quadBound_of_gradNorm (Y := Y') hWB hC hx (fun η => LocalCalculus.bondGradNorm_nonneg _ b η)
            (fun η hη => (hb Y').gradNorm_le η b hη)) (fun η hη => ?_))
      · obtain ⟨hspan, hd⟩ := bondSpan_at_bounds Y' c l
        obtain ⟨hw, -, he⟩ := bondSpanWithCell_bounds Y' (enclosingCell b.1.1) c
        exact exp_decay_split_three hκ (hspan.trans hw) (hd.trans hw) (he l)
      · rw [abs_of_nonneg (LocalCalculus.bondGradNorm_nonneg _ b η)]
        change bondGradNorm (fun ζ => v * ∑ Y' ∈ finiteCells F, G Y' ζ) b η ≤ _
        have hd (Y') (_ : Y' ∈ finiteCells F) : DifferentiableAt ℝ (G Y') η :=
          ((hb Y').smooth.contDiffAt ((openBalls_isOpen ρ).mem_nhds
            (show η ∈ openBalls F ρ from hη))).differentiableAt (by simp)
        refine le_trans ?_ ((WeightedResponses.SumBounds.bondGradNorm_sum_le (finiteCells F) G b η hd).trans
          (Finset.sum_le_sum fun _ _ => le_abs_self _))
        unfold bondGradNorm
        rw [fderiv_const_mul (DifferentiableAt.fun_sum hd), ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hv
end YangMills.Construction.Interpolation
