import YangMills.Response.Frames.ExpansionTermsOfTheExponentProof
import YangMills.Response.Bounds.NumbersOfFamilies
import YangMills.Response.Contours.TopFamiliesOnToriProof
import YangMills.Response.Coupling.DensityOfTheStepAtParametersProof
import YangMills.Response.Frames.MovingTheChartCoordinatesProof
import YangMills.Response.Frames.ExpansionsCompareOnEqualChartsProof
import YangMills.Response.Frames.SumsAgainstFlatResponsesProof
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion
open BlockAverages
variable {F : BlockFrame}
section Coarse
variable {G : BlockFrame}
open FrameTorusAction (transferSite_add transferSite_sub transferSite_siteOfCoords
  transferSite_transferSite transferSite_unitStep)
private theorem siteSupDist_transferSite {k : ℕ} (hp : ∀ i, F.period k i = G.period k i) (x y : F.Site k) :
    siteSupDist (transferSite G x) (transferSite G y) = siteSupDist x y := by
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [transferSite, FrameTransfer.transferSite, siteOfCoords, siteCoords]
  rw [← hp i]; simp
private theorem bondDeriv_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ}
    (hp : ∀ i, F.period k i = G.period k i) {Φ : F.GaugeField k → E} {Ψ : G.GaugeField k → E} {W : F.GaugeField k}
    (c : Fin n → F.Site k × Fin 4) (X : Fin n → imaginaryQuaternions) (h : ∀ᶠ τ in nhds (0 : Fin n → ℝ),
    Φ (leftTranslate (bondSpread c X τ) W) = Ψ (transferField G (leftTranslate (bondSpread c X τ) W))) :
    bondDeriv Φ W c X = bondDeriv Ψ (transferField G W) (fun l => (transferSite G (c l).1, (c l).2)) X := by
  unfold bondDeriv
  suffices e : (fun τ : Fin n → ℝ => Φ (leftTranslate (bondSpread c X τ) W)) =ᶠ[nhds 0]
      fun τ => Ψ (leftTranslate (bondSpread (fun l => (transferSite G (c l).1, (c l).2)) X τ)
        (transferField G W)) by rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e n).self_of_nhds]
  · filter_upwards [h] with τ hτ
    rw [hτ, ColdStepAtMirrorFrames.transferField_leftTranslate hp]
open ClusterExpansionOfAStep.LevelShare (coarseFrame refinedFrame)
variable {L j : ℕ} {side : Fin 4 → ℕ}
open ClusterExpansionOfAStep in
private theorem minimalSiteShare_eq_transfer (a : ℝ)
    (h : SharePeriods (coarseFrame L j side) (refinedFrame L j side) (j + 1))
    (W : (coarseFrame L j side).GaugeField (j + 1))
    (hsh : ∀ X, IsMinimalChain a (finiteCells (refinedFrame L j side)) (transferField (refinedFrame L j side) W) X →
      ∀ Y, cellShare a (finiteCells (refinedFrame L j side)) Y X =
        minimalCellShare a (finiteCells (refinedFrame L j side)) Y (transferField (refinedFrame L j side) W))
    (y : (coarseFrame L j side).Site (j + 1)) : minimalSiteShare a y W =
      minimalCellShare a (finiteCells (refinedFrame L j side)) (transferSite (refinedFrame L j side) y)
        (transferField (refinedFrame L j side) W) := by
  let A := coarseFrame L j side; let B := refinedFrame L j side
  obtain ⟨X, hX, htot, hcell⟩ := CellShares.exists_chain_realizing_shares (F := A) a W

  have hm := LevelShare.sitesCorrespond_of_sharePeriods (L := L) (k := j) (side := side) h
  have hopt := ((LevelShare.chainAction_liftChain hm a X).trans htot).trans
    ((minimalActionTransfer A B (j + 1) a h).1 (j + 1) W le_rfl)
  have htr : IsMinimalChain a (finiteCells B) (transferField B W)
      (LevelShare.liftChain (L := L) (k := j) (side := side) X) := by
    refine ⟨congrArg (fun U : A.GaugeField (j + 1) => transferField B U) hX, fun Z hZ => hopt.le.trans ?_⟩
    dsimp only
    rw [← hZ]; exact MinimalChain.minimalAction_le_partialChainAction a (finiteCells B) Z (j + 1)
  exact (hcell y).trans ((LevelShare.cellShare_liftChain hm a X y).symm.trans (hsh _ htr (transferSite B y)))
private theorem finite_site_coarse (hL : Odd L) (hs : ∀ i, 0 < side i) {k : ℕ} :
    Finite ((coarseFrame L j side).Site k) := by
  exact (coarseFrame L j side).finite_site_of_neZero_period fun i => ⟨(LumpContours.period_pos hL.pos hs k i).ne'⟩
private theorem isBlockTorus_refined {L' : ℕ} (hT : IsBlockTorus L' (coarseFrame L j side)) (hL : 0 < L) :
    IsBlockTorus L' (refinedFrame L j side) := by
  obtain ⟨hb, n, hn, hside⟩ := hT
  exact ⟨hb, n * L, hn.trans (Nat.le_mul_of_pos_right n hL), fun i =>
    congrArg (· * L) (hside i)⟩
private theorem transfer_bondsAt {k n : ℕ} (hp : ∀ i, F.period k i = G.period k i) (y : F.Site k)
    (h : Fin n → (Fin 4 → ℤ) × Fin 4) :
    (fun l => (transferSite G ((bondsAt y h) l).1, ((bondsAt y h) l).2)) = bondsAt (transferSite G y) h := funext fun l => by
  simp only [bondsAt, transferSite, transferSite_add hp, transferSite_siteOfCoords hp]
private theorem bondListDist_transfer {n : ℕ} (hp : ∀ i, F.period G.top i = G.period G.top i)
    (y : F.Site G.top) (c : Fin n → F.Site G.top × Fin 4) :
    bondListDistance (transferSite G y) (fun l => (transferSite G (c l).1, (c l).2)) = bondListDist y c := by
  change (Finset.univ.sup fun l => siteSupDist (transferSite G y) (transferSite G (c l).1)) = _
  simp only [bondListDist, siteSupDist_transferSite hp]
private theorem transferField_gaugeTransform {k : ℕ} (hp : ∀ i, F.period k i = G.period k i)
    (γ : F.Site k → UnitQuaternion) (U : F.GaugeField k) : transferField G (gaugeTransform γ U) =
      gaugeTransform (fun x => γ (transferSite F x)) (transferField G U) := funext fun x => funext fun i => by
  have h := fun i => (hp i).symm
  simp only [transferField, gaugeTransform, transferSite, transferSite_add h, transferSite_unitStep h]
variable {a : ℝ} {L' : ℕ} {c : ColdChainParameters} (hL : Odd L') (hc : c.Admissible a L')
include hL hc
private theorem coldEstimatesBelow_coarse {N : ℕ → ℝ} (hN : ∀ k, c.N k ≤ N k) {s : ℝ}
    {W : (coarseFrame L j side).GaugeField (j + 1)} (hT : IsBlockTorus L' (coarseFrame L j side)) (hs : 0 < s)
    (hsσ : s ≤ c.σA) (hW : IsSmallCurvature s W) : ColdEstimatesBelow a c.δ₁ N W := by
  have hLL : L = L' := hT.1; subst hLL
  have hside : ∀ i, 0 < side i := hT.2.extent_ge (by decide : 1 ≤ 64)
  have h := sharePeriods_lowerFrame (j := j) hL hside
  have hF := finite_site_coarse (j := j) hL hside (k := j + 1)
  have hTG := isBlockTorus_refined hT hL.pos; have hp := h.period_eq (j + 1) le_rfl
  have hcl (V : (coarseFrame L j side).GaugeField (j + 1)) (hV : IsSmallCurvature s V) :=
    hc.estimates (refinedFrame L j side) s _ hTG hs hsσ (isSmallCurvature_transferField h hV)
  have hshare (V : (coarseFrame L j side).GaugeField (j + 1)) (hV : IsSmallCurvature s V) :=
    minimalSiteShare_eq_transfer a h V (hcl V hV).cellShares.2.2.1
  have hev {n : ℕ} (c' : Fin n → (coarseFrame L j side).Site (j + 1) × Fin 4)
      (X : Fin n → imaginaryQuaternions) (y : (coarseFrame L j side).Site (j + 1)) :=
    (eventually_isSmallCurvature_of_bondSpread hW c' X).mono fun _ hτ => hshare _ hτ y
  obtain ⟨h1, h2, -, h4, -, -, h7, -⟩ := (hcl W hW).cellShares
  refine ⟨?_, @fun y k c' X => ?_, @fun y k c' X hk hX => ?_, @fun y γ => ?_, @fun y u => ?_⟩
  · exact fun _ b X => minimalAction_analyticAt_transfer h W h1 b X
  · exact analyticAt_of_transfer hp c' X (hev c' X y)
      (h2 _ k (fun l => (transferSite (refinedFrame L j side) (c' l).1, (c' l).2)) X)
  · rw [bondDeriv_transfer hp c' X (hev c' X y)]
    have e7 := h7 (transferSite (refinedFrame L j side) y) k
      (fun l => (transferSite (refinedFrame L j side) (c' l).1, (c' l).2)) X hk hX
    rw [bondListDist_transfer (G := refinedFrame L j side) hp y c'] at e7
    exact e7.trans (mul_le_mul_of_nonneg_right (hN k) (Real.exp_pos _).le)
  · rw [hshare _ (SmallFrames.isSmallCurvature_gaugeTransform γ hW), hshare W hW, transferField_gaugeTransform hp, h4]
  · rw [hshare _ (SmallFrames.isSmallCurvature_translateField u hW), hshare W hW]
    let G := refinedFrame L j side
    have hshift : transferField G (translateField u W) = translateField (transferSite G u) (transferField G W) := by
      funext x i
      simp only [transferField, translateField, transferSite, transferSite_sub (fun i => (hp i).symm)]
      exact congrArg (fun z => W (transferSite (coarseFrame L j side) x - z) i) (transferSite_transferSite hp u).symm
    rw [hshift]; simp only [transferSite, transferSite_add hp]
    obtain ⟨_, n, hn, hsd⟩ := hTG
    exact FrameDensity.minimalCellShare_translate (fun i => by rw [hsd i]; omega)
      (fun i j => (hsd i).trans (hsd j).symm) (hcl W hW).cellShares _ _
private theorem coldComparisonBelow_coarse {N : ℕ → ℝ} (hN : ∀ k, c.N k ≤ N k) (hNK : c.K ≤ N 0)
    {s : ℝ} {side' : Fin 4 → ℕ} {W : (coarseFrame L j side).GaugeField (j + 1)}
    {W' : (coarseFrame L j side').GaugeField (j + 1)} {y : (coarseFrame L j side).Site (j + 1)}
    {y' : (coarseFrame L j side').Site (j + 1)} {r : ℕ}
    (hT : IsBlockTorus L' (coarseFrame L j side)) (hT' : IsBlockTorus L' (coarseFrame L j side')) (hs : 0 < s)
    (hsσ : s ≤ c.σA) (hW : IsSmallCurvature s W) (hW' : IsSmallCurvature s W') (hag : AgreeOnBox W W' y y' r) :
    ColdComparisonBelow a c.δ₁ c.δ₂ s c.s₀ N W W' y y' r := by
  have hLL : L = L' := hT.1; subst hLL
  have hside : ∀ i, 0 < side i := hT.2.extent_ge (by decide : 1 ≤ 64)
  have hside' : ∀ i, 0 < side' i := hT'.2.extent_ge (by decide : 1 ≤ 64)
  have h := sharePeriods_lowerFrame (j := j) hL hside
  have h' := sharePeriods_lowerFrame (j := j) hL hside'
  have hTG := isBlockTorus_refined hT hL.pos; have hTG' := isBlockTorus_refined hT' hL.pos
  have hcW := isSmallCurvature_transferField h hW
  have hcW' := isSmallCurvature_transferField h' hW'
  have hread : ∀ {u : Fin 4 → ℕ} (V : (coarseFrame L j u).GaugeField (j + 1)) (x : (coarseFrame L j u).Site (j + 1))
      (z : Fin 4 → ℤ) (i : Fin 4),
      transferField (refinedFrame L j u) V (transferSite (refinedFrame L j u) x + siteOfCoords (j + 1) z) i =
        V (x + siteOfCoords (j + 1) z) i := fun {u} V x z i => by
    have hq := lowerFrame_period (L := L) (j := j) (ext := u) (j + 1) le_rfl
    have hq' := fun i => (hq i).symm
    simp only [transferField, transferSite, transferSite_add hq', transferSite_siteOfCoords hq',
      transferSite_transferSite hq]
  have hagree : AgreeOnBall (finiteCells (refinedFrame L j side)) (transferField (refinedFrame L j side) W)
      (finiteCells (refinedFrame L j side')) (transferField (refinedFrame L j side') W')
      (transferSite (refinedFrame L j side) y) (transferSite (refinedFrame L j side') y') r := by
    refine ⟨fun i => Or.inr ?_, fun i => Or.inr ?_, fun q _ => ?_, fun b hb => ?_⟩
    · exact (hag.1 i).trans_eq ((coarseFrame L j side).depth_period_eq_extent_mul_side i)
    · exact (hag.2.1 i).trans_eq ((coarseFrame L j side').depth_period_eq_extent_mul_side i)
    · exact iff_of_true (mem_finiteCells_of_pos_extent (F := refinedFrame L j side)
        (fun i => Nat.mul_pos (hside i) hL.pos) _)
        (mem_finiteCells_of_pos_extent (F := refinedFrame L j side') (fun i => Nat.mul_pos (hside' i) hL.pos) _)
    · exact (hread W y b.1 b.2).trans ((hag.2.2 b hb).trans (hread W' y' b.1 b.2).symm)
  have hshare : ∀ {u : Fin 4 → ℕ} (V : (coarseFrame L j u).GaugeField (j + 1)),
      SharePeriods (coarseFrame L j u) (refinedFrame L j u) (j + 1) → IsBlockTorus L (refinedFrame L j u) →
      IsSmallCurvature s V → ∀ (y₀ : (coarseFrame L j u).Site (j + 1)) (k : ℕ)
      (q : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
      bondDeriv (minimalSiteShare a y₀) V (bondsAt y₀ q) X =
        bondDeriv (minimalCellShare a (finiteCells (refinedFrame L j u)) (transferSite (refinedFrame L j u) y₀))
          (transferField (refinedFrame L j u) V) (bondsAt (transferSite (refinedFrame L j u) y₀) q) X := by
    intro u V hu hTGu hV y₀ k q X
    have hFu := finite_site_coarse (j := j) (side := u) hL hu.extent_pos_left (k := j + 1)
    have hq := hu.period_eq (j + 1) le_rfl
    rw [← transfer_bondsAt hq]; refine bondDeriv_transfer hq _ X ?_
    filter_upwards [ColdStepAtMirrorFrames.eventually_isSmallCurvature_of_bondSpread hV (bondsAt y₀ q) X] with τ hτ
    exact minimalSiteShare_eq_transfer a hu _
      (hc.estimates (refinedFrame L j u) s _ hTGu hs hsσ (isSmallCurvature_transferField hu hτ)).cellShares.2.2.1 y₀
  have hact : ∀ {u : Fin 4 → ℕ} (V : (coarseFrame L j u).GaugeField (j + 1)), SharePeriods (coarseFrame L j u)
    (refinedFrame L j u) (j + 1) → ∀ (y₀ : (coarseFrame L j u).Site (j + 1)) (b : (Fin 4 → ℤ) × Fin 4)
    (X : Fin 1 → imaginaryQuaternions), bondDeriv (minimalAction a (finiteCells (coarseFrame L j u)) (j + 1)) V
    (bondsAt y₀ fun _ => b) X = bondDeriv (minimalAction a (finiteCells (refinedFrame L j u)) (j + 1))
    (transferField (refinedFrame L j u) V) (bondsAt (transferSite (refinedFrame L j u) y₀) fun _ => b) X := by
    intro u V hu y₀ b X; have hq := hu.period_eq (j + 1) le_rfl; rw [← transfer_bondsAt hq]
    exact bondDeriv_transfer hq _ X (Filter.Eventually.of_forall fun τ =>
      (minimalActionTransfer _ _ (j + 1) a hu).1 (j + 1) _ le_rfl)
  refine ⟨fun k q X hq hX => ?_, fun hs0 hr i X hX => ?_⟩
  · rw [hshare W h hTG hW, hshare W' h' hTG' hW']
    have e := ((hc.estimates (refinedFrame L j side) s _ hTG hs hsσ hcW).locality (refinedFrame L j side') _
      (transferSite (refinedFrame L j side) y) (transferSite (refinedFrame L j side') y') r rfl rfl hTG'.2 hcW'
      hagree).1 k q X hq hX
    refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN k) ?_) (Real.exp_pos _).le)
    unfold derivativeScale
    split_ifs <;> positivity
  · rw [hact W h, hact W' h']
    have e := ((hc.classical.2 (refinedFrame L j side) s _ hTG hs hs0 hcW).2.2.2 (refinedFrame L j side') _
      (transferSite (refinedFrame L j side) y) (transferSite (refinedFrame L j side') y') r hTG' rfl hcW'
      hagree).firstDerivative i X hX
    have centre {G : BlockFrame} (z : G.Cell) :
        bondsAt z (fun _ : Fin 1 => (0, i)) = fun _ => (z, i) := funext fun l => by
      simp [bondsAt, GaugeFixing.siteOfCoords_zero]
    rw [centre, centre]
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNK hs.le) (Real.exp_pos _).le)
end Coarse

open scoped ContDiff
private def plaquetteCost {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) (V : F.GaugeField j) : ℝ :=
  1 - ((plaquetteHolonomy V p : UnitQuaternion) : ℍ[ℝ]).re
private theorem plaquetteCost_eq {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) (V : F.GaugeField j) :
    plaquetteCost p V = plaquetteDefect V p ^ 2 / 2 := by
  unfold plaquetteCost plaquetteDefect
  rw [BlockAverages.norm_unitQuaternion_sub_one_sq]; ring
private def plaquetteDerivBound (k : ℕ) : ℝ := HolonomyDerivatives.holonomyBound k 4 k

/-- The constant part of the Wilson cost contributes only to the value.
Every positive jet is bounded directly by the four-step holonomy. -/
private theorem plaquetteCost_jets {j n : ℕ} (c : Fin n → F.Site j × Fin 4)
    (X : Fin n → imaginaryQuaternions) (W : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) :
    ContDiff ℝ ω (fun τ => plaquetteCost p (leftTranslate (bondSpread c X τ) W)) ∧
    (1 ≤ n → AreUnitVectors X → |bondDeriv (plaquetteCost p) W c X| ≤ plaquetteDerivBound n) := by
  let l : List PathStep := [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
  let T := innerSL ℝ (1 : ℍ[ℝ])
  let f := perturbedHolonomy W p.1 l c X
  have he : (fun τ => plaquetteCost p (leftTranslate (bondSpread c X τ) W)) = (fun _ => (1 : ℝ)) - T ∘ f := by
    have hT (q : ℍ[ℝ]) : T q = q.re := by simp [T, innerSL_apply_apply, Quaternion.inner_def]
    funext τ; rw [Pi.sub_apply, Function.comp_apply, hT]; rfl
  obtain ⟨hs, hb⟩ := HolonomyDerivatives.perturbedHolonomy_analytic W c X l p.1
  have hT : ‖T‖ ≤ 1 := by simp [T, innerSL_apply_norm]
  have hf : ContDiff ℝ ω (T ∘ f) := T.contDiff.comp hs; rw [he]
  refine ⟨contDiff_const.sub hf, fun hn hX => ?_⟩; unfold bondDeriv
  rw [he, iteratedFDeriv_sub_apply contDiffAt_const (hf.contDiffAt.of_le le_top),
    iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, zero_sub, ← Real.norm_eq_abs]
  refine (CoordinateJetScaling.norm_apply_basis_le (-iteratedFDeriv ℝ n (T ∘ f) 0)).trans ?_; rw [norm_neg]
  exact (T.norm_iteratedFDeriv_comp_left hs.contDiffAt le_top).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hb (fun i => (hX i).le) n))
private theorem iteratedFDeriv_plaquetteCost_eq_zero {j n : ℕ} (c : Fin n → F.Site j × Fin 4)
    (X : Fin n → imaginaryQuaternions) (W : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) (l : Fin n)
    (hl : (c l).1 ∉ plaquetteCorners p) :
    iteratedFDeriv ℝ n (fun τ => plaquetteCost p (leftTranslate (bondSpread c X τ) W)) 0
      (fun l => Pi.single l 1) = 0 := CoordinateJetScaling.fullJet_eq_zero_of_update l fun τ => by
  obtain ⟨x, μ, ν⟩ := p
  have same (y) (hy : y ∈ plaquetteCorners (x, μ, ν)) (i) :
      leftTranslate (bondSpread c X (Function.update τ l 0)) W y i = leftTranslate (bondSpread c X τ) W y i := by
    have hne : c l ≠ (y, i) := fun e => hl (by rw [e]; exact hy)
    simp only [leftTranslate, HolonomyDerivatives.bondSpread_update c X l τ 0 y i hne]
  unfold plaquetteCost
  rw [plaquetteHolonomy_eq_four_edges, plaquetteHolonomy_eq_four_edges,
    same x (by simp [plaquetteCorners]) μ,
    same (x + unitStep j μ) (by simp [plaquetteCorners]) ν,
    same (x + unitStep j ν) (by simp [plaquetteCorners]) μ,
    same x (by simp [plaquetteCorners]) ν]
private def cornerOffset (P : Fin 4 × Fin 4) (e : Bool × Bool) : Fin 4 → ℤ :=
  (if e.1 then Pi.single P.1 1 else 0) + (if e.2 then Pi.single P.2 1 else 0)
private def plaquetteAtCorner {j : ℕ} (y : F.Site j) (q : (Fin 4 × Fin 4) × (Bool × Bool)) :
    F.Site j × Fin 4 × Fin 4 := (y + siteOfCoords j (-(cornerOffset q.1 q.2)), q.1.1, q.1.2)
private def cornerPlaquetteIndex : Finset ((Fin 4 × Fin 4) × (Bool × Bool)) := orientedPlanes ×ˢ Finset.univ
private theorem sum_plaquetteCorners {j : ℕ} (hper : ∀ i, 2 ≤ F.period j i) (x : F.Site j) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (f : F.Site j → ℝ) :
    ∑ z ∈ plaquetteCorners (x, μ, ν), f z = ∑ e : Bool × Bool, f (x + siteOfCoords j (cornerOffset (μ, ν) e)) := by
  have hne (i) : (1 : ZMod (F.period j i)) ≠ 0 := by
    haveI : Fact (1 < F.period j i) := ⟨by have := hper i; omega⟩
    exact one_ne_zero
  rw [BlockAverages.sum_plaquetteCorners_of_nonzero_axes x hμν (hne μ) (hne ν)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cornerOffset, Bool.false_eq_true,
    if_false, if_true, zero_add, add_zero, siteOfCoords_add, siteOfCoords_zero, unitStep, ← add_assoc]
  ring
private abbrev levelZeroFrame (L : ℕ) (side : Fin 4 → ℕ) : BlockFrame := ⟨L, 0, side⟩
variable {L : ℕ} {side : Fin 4 → ℕ}
private theorem two_le_period_levelZero {L : ℕ} {side : Fin 4 → ℕ} (hL : Odd L) (hs : ∀ i, 2 ≤ side i) (i : Fin 4) :
    2 ≤ (levelZeroFrame L side).period 0 i := show 2 ≤ side i * L ^ (0 + 1 - 0) by
  exact (hs i).trans (Nat.le_mul_of_pos_right (side i) (pow_pos hL.pos (0 + 1 - 0)))
-- Both the site share and the action differentiated at a bond use this corner sum.
private theorem sum_at_corner (hL : Odd L) (hs : ∀ i, 2 ≤ side i) (y : (levelZeroFrame L side).Site 0)
    (g : (levelZeroFrame L side).Site 0 × Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ innerPlaquettes (finiteCells (levelZeroFrame L side)) 0,
      (∑ z ∈ plaquetteCorners p, if z = y then (1 / 4 : ℝ) else 0) * g p =
      (1 / 4) * ∑ q ∈ cornerPlaquetteIndex, g (plaquetteAtCorner y q) := by
  have hs0 (i) : 0 < (levelZeroFrame L side).extent i := (by decide : 0 < 2).trans_le (hs i)
  rw [sum_innerPlaquettes_finiteCells hL hs0 (Nat.zero_le _), Finset.sum_comm,
    cornerPlaquetteIndex, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have step (x) := sum_plaquetteCorners (two_le_period_levelZero hL hs) x ((Finset.mem_filter.1 hP).2).ne
    (fun z => if z = y then (1 / 4 : ℝ) else 0)
  simp only [step, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_; simp only [← eq_sub_iff_add_eq, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (ColdStepAtMirrorFrames.mem_sitesOfCells_finiteCells hL hs0 (Nat.zero_le _) _)]
  simp only [plaquetteAtCorner, siteOfCoords_neg, sub_eq_add_neg]
private theorem minimalSiteShare_eq (hL : Odd L) (hs : ∀ i, 2 ≤ side i) (a : ℝ) (y : (levelZeroFrame L side).Site 0)
    (V : (levelZeroFrame L side).GaugeField 0) :
    minimalSiteShare a y V = (1 / 4) * ∑ q ∈ cornerPlaquetteIndex, plaquetteCost (plaquetteAtCorner y q) V := by
  have e0 (g : ℕ → ℝ) : ∑ j ∈ Finset.range (levelZeroFrame L side).depth, g j = 0 := Finset.sum_range_zero g
  have hex : ∃ X, IsMinimizingChainBelow a (finiteCells (levelZeroFrame L side)) V X := by
    refine ⟨Function.update (fun k => (fun _ _ => 1 : (levelZeroFrame L side).GaugeField k)) 0 V,
      Function.update_self _ _ _, @fun X' hX' => ?_⟩
    have e : X' 0 = V := hX'; apply le_of_eq
    unfold chainActionBelow; rw [e0, e0, e, Function.update_self]
  unfold minimalSiteShare
  rw [dif_pos hex, chainSiteShare, e0, mul_zero, add_zero, (hex.choose_spec.1 : hex.choose 0 = V)]
  simp only [ClusterExpansionOfAStep.LevelShare.ancestorSite_self]
  exact sum_at_corner hL hs y (fun p => plaquetteCost p V)
private theorem bondDeriv_sum {j n : ℕ} {ι : Type} (S : Finset ι) (ps : ι → F.Site j × Fin 4 × Fin 4)
    (W : F.GaugeField j) (c : Fin n → F.Site j × Fin 4) (X : Fin n → imaginaryQuaternions) :
    bondDeriv (fun V => ∑ i ∈ S, plaquetteCost (ps i) V) W c X = ∑ i ∈ S, bondDeriv (plaquetteCost (ps i)) W c X := by
  unfold bondDeriv
  have e := iteratedFDeriv_sum (𝕜 := ℝ) (i := n) (u := S) (f := fun i τ => plaquetteCost
    (ps i) (leftTranslate (bondSpread c X τ) W)) (fun i _ => (plaquetteCost_jets c X W (ps i)).1.of_le le_top)
  rw [e, Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
private theorem contDiff_sum_plaquetteCost {j n : ℕ} {ι : Type} (S : Finset ι) (ps : ι → F.Site j × Fin 4 × Fin 4)
    (W : F.GaugeField j) (c : Fin n → F.Site j × Fin 4) (X : Fin n → imaginaryQuaternions) :
    ContDiff ℝ ω (fun τ => ∑ i ∈ S, plaquetteCost (ps i) (leftTranslate (bondSpread c X τ) W)) :=
  ContDiff.sum fun i _ => (plaquetteCost_jets c X W (ps i)).1
private theorem bondDeriv_quarter_sum {j n : ℕ} {ι : Type} (S : Finset ι) (ps : ι → F.Site j × Fin 4 × Fin 4)
    (W : F.GaugeField j) (c : Fin n → F.Site j × Fin 4) (X : Fin n → imaginaryQuaternions) :
    bondDeriv (fun V => (1 / 4 : ℝ) * ∑ i ∈ S, plaquetteCost (ps i) V) W c X =
      (1 / 4) * ∑ i ∈ S, bondDeriv (plaquetteCost (ps i)) W c X := by
  rw [← bondDeriv_sum]; unfold bondDeriv
  have hs := (contDiff_sum_plaquetteCost S ps W c X).contDiffAt (x := 0)
  have e := iteratedFDeriv_const_smul_apply' (a := (1 / 4 : ℝ)) (i := n) (hs.of_le le_top)
  simpa only [ContinuousMultilinearMap.smul_apply, smul_eq_mul] using congrArg (fun T => T (fun l => Pi.single l 1)) e
private alias single_one_bounds := _root_.YangMills.Construction.PeriodicLattice.IsometryInvariance.single_one_bounds
private theorem single_add_single_le_one {μ ν : Fin 4} (h : μ ≠ ν) (i : Fin 4) :
    (Pi.single μ 1 : Fin 4 → ℤ) i + (Pi.single ν 1 : Fin 4 → ℤ) i ≤ 1 := by
  simp only [Pi.single_apply]
  split_ifs <;> omega
private theorem cornerOffset_bounds {P : Fin 4 × Fin 4} (hP : P.1 ≠ P.2) (e : Bool × Bool) (i : Fin 4) :
    0 ≤ cornerOffset P e i ∧ cornerOffset P e i ≤ 1 := by
  have a := single_one_bounds P.1 i; have b := single_one_bounds P.2 i
  have c := single_add_single_le_one hP i; unfold cornerOffset
  split_ifs <;> simp only [Pi.add_apply, Pi.zero_apply] <;> omega
private theorem corner_shift_near {r : ℕ} (hr : 0 < r) {P : Fin 4 × Fin 4}
    (hP : P.1 ≠ P.2) (e : Bool × Bool) (d : Fin 4 → ℤ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    WithinRadius r (-cornerOffset P e + d) := fun i => by
  have := cornerOffset_bounds hP e i
  have := hd i
  rw [Pi.add_apply, Pi.neg_apply, abs_le]; omega
private theorem half_le_exp_neg_mul {δ d : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 8) (hd0 : 0 ≤ d) (hd : d ≤ 1) :
    1 / 2 ≤ Real.exp (-δ * d) := by nlinarith [Real.add_one_le_exp (-δ * d)]
private theorem card_cornerPlaquetteIndex : cornerPlaquetteIndex.card = 24 := by decide
private theorem abs_quarter_sum_le {ι : Type} (S : Finset ι) (hS : S.card = 24) (D : ι → ℝ) {B : ℝ}
    (hD : ∀ i ∈ S, |D i| ≤ B) : |(1 / 4 : ℝ) * ∑ i ∈ S, D i| ≤ 6 * B := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  suffices h : |∑ i ∈ S, D i| ≤ 24 * B by linarith
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [hS] using Finset.sum_le_card_nsmul S _ B hD)
private theorem abs_bondDeriv_minimalSiteShare_le (hL : Odd L) (hs : ∀ i, 64 ≤ side i) {a δ B : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 8) {n : ℕ} (W : (levelZeroFrame L side).GaugeField 0) (y : (levelZeroFrame L side).Site 0)
    (c : Fin n → (levelZeroFrame L side).Site 0 × Fin 4) (X : Fin n → imaginaryQuaternions)
    (hB0 : 0 ≤ B) (hB : ∀ q ∈ cornerPlaquetteIndex, |bondDeriv (plaquetteCost (plaquetteAtCorner y q)) W c X| ≤ B) :
    |bondDeriv (minimalSiteShare a y) W c X| ≤ 12 * B * Real.exp (-δ * bondListDist y c) := by
  have hs2 : ∀ i, 2 ≤ side i := fun i => by have := hs i; omega
  rw [show minimalSiteShare a y = _ from funext (minimalSiteShare_eq hL hs2 a y), bondDeriv_quarter_sum]
  by_cases hall : ∀ l, siteSupDist y (c l).1 ≤ 1
  · have hd : bondListDist y c ≤ 1 := Finset.sup_le fun l _ => hall l
    have he := half_le_exp_neg_mul (d := (bondListDist y c : ℝ)) h0 h1 (Nat.cast_nonneg _) (by exact_mod_cast hd)
    calc _ ≤ 6 * B := abs_quarter_sum_le cornerPlaquetteIndex card_cornerPlaquetteIndex _ hB
      _ = 12 * B * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  · push Not at hall; obtain ⟨l, hl⟩ := hall
    have hz (q) (hq : q ∈ cornerPlaquetteIndex) : bondDeriv (plaquetteCost (plaquetteAtCorner y q)) W c X = 0 := by
      refine iteratedFDeriv_plaquetteCost_eq_zero c X W _ l fun hm => ?_
      have hP : q.1.1 ≠ q.1.2 := ((Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2).ne
      obtain ⟨d, hd, he⟩ := HoleSites.exists_offset_of_mem_plaquetteCorners (p := plaquetteAtCorner y q) hP hm
      apply hl.not_ge; rw [FlatResponseSums.siteSupDist_comm, he]
      change siteSupDist (y + siteOfCoords 0 (-cornerOffset q.1 q.2) + siteOfCoords 0 d) y ≤ 1
      rw [add_assoc, ← siteOfCoords_add]
      exact siteSupDist_add_coords_le y _ (corner_shift_near one_pos hP q.2 d hd)
    rw [Finset.sum_eq_zero hz, mul_zero, abs_zero]; positivity
-- An edge can only affect plaquettes containing its initial vertex. Each such
-- plaquette contributes exactly a quarter of its cost to that vertex.
private theorem action_deriv_at_vertex (hL : Odd L) (hs : ∀ i, 2 ≤ side i) (a : ℝ)
    (W : (levelZeroFrame L side).GaugeField 0) (y : (levelZeroFrame L side).Site 0) (i : Fin 4)
    (X : Fin 1 → imaginaryQuaternions) : bondDeriv (minimalAction a (finiteCells (levelZeroFrame L side)) 0) W
    (bondsAt y fun _ => (0, i)) X = 4 * bondDeriv (minimalSiteShare a y) W (bondsAt y fun _ => (0, i)) X := by
  let c : Fin 1 → (levelZeroFrame L side).Site 0 × Fin 4 := bondsAt y fun _ => (0, i)
  let P := innerPlaquettes (finiteCells (levelZeroFrame L side)) 0
  change bondDeriv (fun V => ∑ p ∈ P, plaquetteCost p V) W c X = 4 * bondDeriv (minimalSiteShare a y) W c X
  rw [bondDeriv_sum P (fun p => p) W c X, show minimalSiteShare a y = _ from funext (minimalSiteShare_eq hL hs a y),
    bondDeriv_quarter_sum,
    ← sum_at_corner hL hs y (fun p => bondDeriv (plaquetteCost p) W c X), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_ite_eq']
  by_cases h : y ∈ plaquetteCorners p
  · rw [if_pos h]; ring
  · rw [if_neg h, zero_mul, mul_zero]
    exact iteratedFDeriv_plaquetteCost_eq_zero c X W p 0 (by simpa [c, bondsAt, GaugeFixing.siteOfCoords_zero] using h)
private theorem plaquetteAtCorner_add {j : ℕ} (y h : F.Site j) (q : (Fin 4 × Fin 4) × (Bool × Bool)) :
    plaquetteAtCorner (y + h) q = ((plaquetteAtCorner y q).1 + h, (plaquetteAtCorner y q).2) := by
  simp only [plaquetteAtCorner]; rw [add_right_comm]
private theorem coldEstimatesBelow_levelZero (hL : Odd L) (hs : ∀ i, 64 ≤ side i) {a δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 8) {N : ℕ → ℝ} (hN : ∀ k : ℕ, 1000 + 36 * |plaquetteDerivBound k| ≤ N k)
    (W : (levelZeroFrame L side).GaugeField 0) : ColdEstimatesBelow a δ N W := by
  have hs2 : ∀ i, 2 ≤ side i := fun i => by have := hs i; omega
  have hNk : ∀ k : ℕ, 36 * |plaquetteDerivBound k| ≤ N k := fun k => by have := hN k; linarith
  refine ⟨@fun k c X => ?_, @fun y k c X => ?_, @fun y k c X hk hX => ?_, @fun y γ => ?_, ?_⟩
  · let S := finiteCells (levelZeroFrame L side)
    have haction : minimalAction a S 0 = fun U => ∑ p ∈ innerPlaquettes S 0, plaquetteCost p U := rfl
    rw [haction]
    exact (contDiff_sum_plaquetteCost (innerPlaquettes S 0) (fun p => p) W c X).contDiffAt.analyticAt
  · simp only [minimalSiteShare_eq hL hs2]
    exact (contDiff_const.mul (contDiff_sum_plaquetteCost _ _ W c X)).contDiffAt.analyticAt
  · have e := abs_bondDeriv_minimalSiteShare_le (a := a) hL hs h0 h1 W y c X
      (abs_nonneg (plaquetteDerivBound k)) fun q _ => ((plaquetteCost_jets c X W _).2 hk hX).trans (le_abs_self _)
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [hNk k, abs_nonneg (plaquetteDerivBound k)]
  · simp only [minimalSiteShare_eq hL hs2, plaquetteCost_eq, GaugeFixing.plaquetteDefect_gaugeTransform]
  · intro y u
    simp only [minimalSiteShare_eq hL hs2, plaquetteCost_eq, plaquetteAtCorner_add,
      SmallFrames.plaquetteDefect_translateField, add_sub_cancel_right, Prod.mk.eta]
private theorem add_siteOfCoords_add_unitStep {H : BlockFrame} {j : ℕ} (x : H.Site j) (z : Fin 4 → ℤ) (u : Fin 4) :
    x + siteOfCoords j z + unitStep j u = x + siteOfCoords j (z + Pi.single u 1) := by
  rw [siteOfCoords_add, add_assoc]; rfl
private theorem plaquetteCost_agree {F' : BlockFrame} {j r : ℕ} {U : F.GaugeField j} {U' : F'.GaugeField j}
    {y : F.Site j} {y' : F'.Site j}
    (hU : ∀ b, BondWithinRadius r b → U (y + siteOfCoords j b.1) b.2 = U' (y' + siteOfCoords j b.1) b.2)
    (z : Fin 4 → ℤ) (μ ν : Fin 4) (h0 : WithinRadius r z) (h1 : WithinRadius r (z + Pi.single μ 1))
    (h2 : WithinRadius r (z + Pi.single ν 1)) (h3 : WithinRadius r (z + Pi.single μ 1 + Pi.single ν 1)) :
    plaquetteCost (y + siteOfCoords j z, μ, ν) U = plaquetteCost (y' + siteOfCoords j z, μ, ν) U' := by
  simp only [plaquetteCost, plaquetteHolonomy_eq_four_edges, add_siteOfCoords_add_unitStep]
  have e1 := hU (z, μ) ⟨h0, h1⟩; have e2 := hU (z + Pi.single μ 1, ν) ⟨h1, h3⟩
  have e3 := hU (z + Pi.single ν 1, μ) ⟨h2, by
    show WithinRadius r (z + Pi.single ν 1 + Pi.single μ 1); rw [add_right_comm]
    exact h3⟩
  have e4 := hU (z, ν) ⟨h0, h2⟩; dsimp only at e1 e2 e3 e4; rw [e1, e2, e3, e4]
theorem _root_.YangMills.SharedProofs.bondDeriv_fin_zero {j : ℕ} (Φ : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (c : Fin 0 → F.Site j × Fin 4) (X : Fin 0 → imaginaryQuaternions) : bondDeriv Φ W c X = Φ W := by
  rw [bondDeriv, iteratedFDeriv_zero_apply, _root_.YangMills.Construction.ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero]
private theorem coldComparisonBelow_levelZero {L' : ℕ} {side' : Fin 4 → ℕ} (hL : Odd L) (hL' : Odd L')
    (hs : ∀ i, 64 ≤ side i) (hs' : ∀ i, 64 ≤ side' i) {a δ δ₂ s₀ : ℝ}
    {N : ℕ → ℝ} (hN : ∀ k : ℕ, 1000 + 36 * |plaquetteDerivBound k| ≤ N k) {s : ℝ}
    {W : (levelZeroFrame L side).GaugeField 0} {W' : (levelZeroFrame L' side').GaugeField 0}
    {y : (levelZeroFrame L side).Site 0} {y' : (levelZeroFrame L' side').Site 0} {r : ℕ} (hsp : 0 < s)
    (hW : IsSmallCurvature s W) (hW' : IsSmallCurvature s W')
    (hag : AgreeOnBox (F := levelZeroFrame L side) (F' := levelZeroFrame L' side') W W' y y' r) :
    ColdComparisonBelow (F := levelZeroFrame L side) (F' := levelZeroFrame L' side') a δ δ₂ s s₀ N W W' y y' r := by
  have hs2 : ∀ i, 2 ≤ side i := fun i => by have := hs i; omega
  have hs2' : ∀ i, 2 ≤ side' i := fun i => by have := hs' i; omega
  have hp : ∀ i, 2 * r + 2 < (levelZeroFrame L side).period 0 i := hag.1
  have hp' : ∀ i, 2 * r + 2 < (levelZeroFrame L' side').period 0 i := hag.2.1
  have hU : ∀ b, BondWithinRadius r b → W (y + siteOfCoords 0 b.1) b.2 = W' (y' + siteOfCoords 0 b.1) b.2 := hag.2.2
  have hN1000 (k : ℕ) : 1000 ≤ N k := by linarith [hN k, abs_nonneg (plaquetteDerivBound k)]
  have exact_local (hr : 0 < r) {k : ℕ} (h : Fin k → (Fin 4 → ℤ) × Fin 4)
      (hh : ∀ l, BondWithinRadius r (h l)) (X : Fin k → imaginaryQuaternions) :
      bondDeriv (minimalSiteShare a y) W (bondsAt y h) X = bondDeriv (minimalSiteShare a y') W' (bondsAt y' h) X := by
    have hf : (fun τ => minimalSiteShare a y (leftTranslate (bondSpread (bondsAt y h) X τ) W)) =
        fun τ => minimalSiteShare a y' (leftTranslate (bondSpread (bondsAt y' h) X τ) W') := funext fun τ => by
      rw [minimalSiteShare_eq hL hs2, minimalSiteShare_eq hL' hs2']
      refine congrArg (fun x : ℝ => 1 / 4 * x) (Finset.sum_congr rfl fun q hq => ?_)
      have hP : q.1.1 ≠ q.1.2 := ((Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2).ne
      have near := corner_shift_near hr hP q.2
      refine plaquetteCost_agree (TwoTopLabels.leftTranslate_agree hp hp' hU h hh X τ) (-cornerOffset q.1 q.2) q.1.1 q.1.2
        (by simpa only [add_zero] using near 0 (by simp))
        (near _ (single_one_bounds _)) (near _ (single_one_bounds _)) ?_
      rw [add_assoc]
      exact near _ fun i =>
        ⟨add_nonneg (single_one_bounds q.1.1 i).1 (single_one_bounds q.1.2 i).1, single_add_single_le_one hP i⟩
    unfold bondDeriv; rw [hf]
  refine ⟨fun k h X hh hX => ?_, fun _ hr i X _ => ?_⟩
  · have hf0 : 0 ≤ derivativeScale s k := by
      unfold derivativeScale
      split_ifs <;> positivity
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; subst hr
        rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero]
        have small {A : ℕ} {d : Fin 4 → ℕ} (hA : Odd A) (hd : ∀ i, 2 ≤ d i)
            (V : (levelZeroFrame A d).GaugeField 0) (hV : IsSmallCurvature s V)
            (z : (levelZeroFrame A d).Site 0) : |minimalSiteShare a z V| ≤ 6 * (s ^ 2 / 2) := by
          rw [minimalSiteShare_eq hA hd]; refine abs_quarter_sum_le _ card_cornerPlaquetteIndex _ fun q hq => ?_
          rw [plaquetteCost_eq, abs_of_nonneg (by positivity)]
          have hq' : q.1.1 < q.1.2 := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hV (plaquetteAtCorner z q) hq').le 2) (by norm_num)
        refine (abs_sub _ _).trans ((add_le_add (small hL hs2 W hW y) (small hL' hs2' W' hW' y')).trans ?_)
        simp only [derivativeScale, if_true, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right (hN1000 0) (sq_nonneg s)]
      · exfalso; subst hr
        have hb := hh ⟨0, hk⟩; have e1 := abs_le.1 (hb.1 (h ⟨0, hk⟩).2)
        have e2 := abs_le.1 (hb.2 (h ⟨0, hk⟩).2); simp only [Pi.add_apply, Pi.single_eq_same] at e2
        push_cast at e1 e2; omega
    · rw [exact_local hr h hh X, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hf0 (by have := hN1000 k; linarith)) (Real.exp_pos _).le
  · have hh : ∀ _ : Fin 1, BondWithinRadius r (0, i) := fun _ => by
      refine ⟨fun l => by simp, fun l => ?_⟩; have := single_one_bounds i l
      simp only [zero_add, abs_le]; omega
    rw [action_deriv_at_vertex hL hs2, action_deriv_at_vertex hL' hs2',
      exact_local (by omega) _ hh X, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith [hN1000 0]) hsp.le) (Real.exp_pos _).le
-- One majorant covers both the elementary plaquettes and the transferred chain.
theorem coldEstimatesAtEveryDepth : ColdEstimatesAtEveryDepth := by
  intro a L c _ hL _ hc
  let B (k : ℕ) := 1000 + 36 * |plaquetteDerivBound k|
  let N (k : ℕ) := max (B k) (max (c.N k) c.K); have hB (k) : B k ≤ N k := le_max_left _ _
  have hN (k) : c.N k ≤ N k := le_max_of_le_right (le_max_left _ _)
  have hNK : c.K ≤ N 0 := le_max_of_le_right (le_max_right _ _)
  refine ⟨N, fun k => (show 0 < B k by unfold B; positivity).trans_le (hB k), ?_, ?_⟩
  · rintro ⟨L', t, side⟩ s W hT hs hsσ hW; have he : L' = L := hT.1
    subst L'
    cases t with
    | zero => exact coldEstimatesBelow_levelZero hL (hT.2.extent_ge le_rfl) hc.positivity.1.le hc.inequalities.1 hB W
    | succ j => exact coldEstimatesBelow_coarse hL hc hN hT hs hsσ hW
  · rintro ⟨L₁, t, side⟩ ⟨L₂, t', side'⟩ s W W' y y' r hT hT' htt hs hsσ hW hW' hag
    have e1 : L₁ = L := hT.1; have e2 : L₂ = L := hT'.1
    subst L₁; subst L₂
    have e3 : t' = t := htt; subst t'
    cases t with
    | zero => exact coldComparisonBelow_levelZero hL hL (hT.2.extent_ge le_rfl) (hT'.2.extent_ge le_rfl) hB hs hW hW' hag
    | succ j => exact coldComparisonBelow_coarse hL hc hN hNK hT hT' hs hsσ hW hW' hag
end YangMills.Construction.ColdStepAtMirrorFrames
end

namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
namespace PairedExpansions
-- Translation
variable {ι : Type} [Fintype ι]
theorem fderiv_eq_of_comp_add_left {A G : BondField ι → ℝ} {η : BondField ι} (h : ∀ ζ, A ζ = G (η + ζ))
    (ζ : BondField ι) : fderiv ℝ A ζ = fderiv ℝ G (η + ζ) := by
  have e : A = fun ζ => G (η + ζ) := funext h; exact e.symm ▸ fderiv_comp_add_left η
theorem contDiffAt_of_comp_add_left {A G : BondField ι → ℝ} {η : BondField ι} (h : ∀ ζ, A ζ = G (η + ζ))
    {n : WithTop ℕ∞} (hA : ContDiffAt ℝ n A 0) : ContDiffAt ℝ n G η := by
  apply Calculus.contDiffAt_of_comp_add_left; simpa only [show A = fun ζ => G (η + ζ) from funext h] using hA
theorem read_shift {F : BlockFrame} (G : F.GaugeField F.depth → ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (η ζ : StepVariable (finiteCells F)) :
    readInChart G (shiftCoordinates w η) V ζ = readInChart G w V (η + ζ) := by
  change G (chartedField (shiftCoordinates (shiftCoordinates w η) ζ) V) =
    G (chartedField (shiftCoordinates w (η + ζ)) V)
  rw [shiftCoordinates_add]
end PairedExpansions
open PairedExpansions ChartComparison in
theorem pairedExpansionsComparison_holds (hSl : ChartSecondDerivBound) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ PairedExpansionsAtRate δ C := by
  classical
  intro δ hδ
  obtain ⟨S, hS, hsum⟩ := ExpDecaySum.expDecaySumBounded_holds (δ / 3) (by positivity)
  obtain ⟨C₁, hC₁, hA⟩ := SeriesExpansionTerms.siteChartBounds hSl
  obtain ⟨C₂, T, hC₂, hT⟩ := hSl; let C := max (max 1 C₂) (C₁ * (4 * S))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCZ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _); have hCpos := hC₂.trans_le hCZ
  refine ⟨C, hC, ?_⟩
  intro L t n₀ σ ε ε₃ f hodd hε F F' w w' V V' Y Y' q r₂ s θ Δ ι _ _ j j' h o hfam
    hTF hTF' hθ hr₂ hs hs' inj inj' short hΔ heq ξ hgood hgood' hag hin hq ho
  have hFL := hTF.1; have hFL' := hTF'.1
  have hp : AreOffsetPaired Y Y' q j j' := fun i => by
    obtain ⟨g, u, k, hg, hu, e, e'⟩ := short i
    refine ⟨g, u, k, hu, fun l => ?_, e, e'⟩; linarith [hg l, abs_nonneg (g l)]
  have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hLL : F.blockSide = F'.blockSide := hFL.trans hFL'.symm
  set y := (fineBondAt Y h o 0).1 with hy; set y' := (fineBondAt Y' h o 0).1 with hy'
  set Γ := readInChart (subtractTrivial f F y) w V with hΓ
  set Γ' := readInChart (subtractTrivial f F' y') w' V' with hΓ'
  have g0 := hgood 0 (Set.left_mem_Icc.2 zero_le_one)
  have g1 := hgood 1 (Set.right_mem_Icc.2 zero_le_one); rw [zero_smul, add_zero] at g0
  rw [one_smul, add_comm (pushforwardField j ξ)] at g1
  have A := hA δ hδ.le le_rfl hε hfam.derivatives
  have along (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) := A F _ V y hTF (hgood v hv).1 (hgood v hv).2
  have sh := read_shift (subtractTrivial f F y) w V
  have sh' := read_shift (subtractTrivial f F' y') w' V'
  have cΓ (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 Γ (pushforwardField j ξ + v • Δ) :=
    contDiffAt_of_comp_add_left (sh _) (along v hv).1
  have jet := LocalCalculus.pushforward_jet (f := Γ) j
    (contDiffAt_of_comp_add_left (sh (pushforwardField j ξ)) (A F _ V y hTF g0.1 g0.2).1)
  have jet' := LocalCalculus.pushforward_jet (f := Γ') j'
    (contDiffAt_of_comp_add_left (sh' (pushforwardField j' ξ)) (A F' _ V' y' hTF' hgood'.1 hgood'.2).1)
  have fΓ := fun η => fderiv_eq_of_comp_add_left (sh η) 0
  -- Sum the derivative decay over the whole torus to bound both shifts uniformly in r₂.
  let W (b : FrameChordBond F) := Real.exp (-(δ / 3 * siteSupDist y b.1.1))
  have hW : C₁ * (∑ b, W b) ≤ C := (mul_le_mul_of_nonneg_left
    (RemainderExponent.sum_chordBonds_exp_le (F := F) y (hsum F F.depth y)) hC₁.le).trans (le_max_right _ _)
  have move (G : StepVariable (finiteCells F) → ℝ)
      (hdiff : ∀ v ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ G (pushforwardField j ξ + v • Δ))
      (hbnd : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ (b : FrameChordBond F) (e : BondVector),
        |fderiv ℝ G (pushforwardField j ξ + v • Δ) (bondVariation b e)| ≤ C₁ * ε * W b * ‖e‖) :
      |G (Δ + pushforwardField j ξ) - G (pushforwardField j ξ)| ≤ C * ε * θ := by
    let p := pushforwardField j ξ
    have hm := IteratedDerivative.norm_sub_le_sum_of_single_fderiv G p (Δ + p) (fun b => C₁ * ε * W b)
      (by simpa only [add_sub_cancel_right] using hdiff)
      (by simpa only [add_sub_cancel_right, Real.norm_eq_abs, bondVariation] using hbnd)
    simp only [Pi.add_apply, add_sub_cancel_right, Real.norm_eq_abs] at hm; refine hm.trans ?_
    calc
      _ ≤ C₁ * ε * (∑ b, W b) * θ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hΔ b) (by unfold W; positivity)
      _ = C₁ * (∑ b, W b) * ε * θ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hε) hθ
  refine ⟨jet.1, jet'.1, ?_⟩
  have hs₂ : ∀ i, 2 * r₂ + 2 < F.extent i := fun i => by have := hs i; omega
  have hs₂' : ∀ i, 2 * r₂ + 2 < F'.extent i := fun i => by have := hs' i; omega
  have heq₂ (h₁ o₁ : Fin 4 → ℤ) (i : Fin 4) : WithinRadius r₂ h₁ → o₁ ∈ centredCube L →
      fineBondAt Y h₁ o₁ i ∈ chordBonds (finiteCells F) →
      shiftCoordinates w (Δ + pushforwardField j ξ) (fineBondAt Y h₁ o₁ i).1 i =
        shiftCoordinates w' (pushforwardField j' ξ) (fineBondAt Y' h₁ o₁ i).1 i := fun hb ho₁ hc => by
    have hbq : WithinRadius q h₁ := fun l => (hb l).trans (by exact_mod_cast hr₂)
    have hco := hp.stepCoordinates_eq ξ i hLL hoddF hs hs' hbq (o := o₁) (by rw [hFL]; exact ho₁)
    have e1 : shiftCoordinates w (Δ + pushforwardField j ξ) =
        shiftCoordinates (shiftCoordinates w Δ) (pushforwardField j ξ) := (shiftCoordinates_add F w Δ _).symm
    rw [e1]
    show shiftCoordinates w Δ _ i + stepCoordinates (pushforwardField j ξ) _ i =
      w' _ i + stepCoordinates (pushforwardField j' ξ) _ i
    rw [heq h₁ o₁ i hb ho₁ hc, hco]
  let w₁ := shiftCoordinates w (Δ + pushforwardField j ξ)
  let w₂ := shiftCoordinates w' (pushforwardField j' ξ); let R := L * (r₂ - s - 2)
  have hAB : AgreeOnBox (chartedField w₁ V) (chartedField w₂ V') y y' R :=
    TwoTori.chartedField_agree_near hFL hFL' hodd hs₂ hs₂' hag.2.2.2 heq₂ hin ho
      (by unfold R; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
  have hcast : (R : ℝ) = (L : ℝ) * ((r₂ : ℝ) - s - 2) := by
    unfold R; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hlocal := hfam.locality hTF hTF' h o (chartedField w₁ V) (chartedField w₂ V') R
  have hval := hlocal 0 Fin.elim0 Fin.elim0 g1.1 hgood'.1 hAB (by norm_num) (fun l => l.elim0) (fun l => l.elim0)
  rw [bondDeriv_eq_of_order_zero, bondDeriv_eq_of_order_zero, hcast, abs_sub_comm] at hval
  refine ⟨?_, fun k u hu => ?_⟩
  · have h1 := move Γ (fun v hv => (cΓ v hv).differentiableAt (by norm_num))
      (fun v hv b e => by
        have h := ((along v hv).2 b b e e).1; rw [fΓ (pushforwardField j ξ + v • Δ), add_zero] at h
        refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _))
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))))
    exact (abs_sub_le _ _ _).trans (add_le_add (hval.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε hC)
        ((Real.exp_pos _).le.trans SeriesExpansionTerms.exp_le_torusDecayFactor))) h1)
  · have hg1 := move (fun p => fderiv ℝ Γ p (bondVariation (j k) u))
      (fun v hv => by
        exact (((cΓ v hv).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const _))
      (fun v hv b e => by
        have h := ((along v hv).2 (j k) b u e).2
        rw [ChartedEnergyLocal.secondDerivAlong_shift (sh (pushforwardField j ξ + v • Δ)) 0, add_zero] at h
        rw [hu, mul_one] at h
        refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _))
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        linarith [Nat.cast_nonneg (α := ℝ) (siteSupDist y (j k).1.1),
          Nat.cast_nonneg (α := ℝ) (siteSupDist (j k).1.1 b.1.1)])
    change |fderiv ℝ Γ (Δ + pushforwardField j ξ) (bondVariation (j k) u) -
      fderiv ℝ Γ (pushforwardField j ξ) (bondVariation (j k) u)| ≤ _ at hg1
    show |bondPartialDeriv (fun ξ => Γ' (pushforwardField j' ξ)) k ξ u -
      bondPartialDeriv (fun ξ => Γ (pushforwardField j ξ)) k ξ u| ≤ _
    unfold bondPartialDeriv
    rw [jet'.2, jet.2, LocalCalculus.pushforwardField_bondVariation j' inj',
      LocalCalculus.pushforwardField_bondVariation j inj]
    obtain ⟨g, u₁, k₁, hg, hu₁, e1, e2⟩ := short k
    rw [hFL] at hu₁; obtain ⟨v, hv, hb⟩ := paired_bond_offset k₁ hg hin hu₁ ho hq
    have hc : w₁ (j k).1.1 (j k).1.2 = w₂ (j' k).1.1 (j' k).1.2 := by
      have hgr : WithinRadius r₂ g := fun l => by have := hg l; omega
      rw [e1, e2]; exact heq₂ g u₁ k₁ hgr hu₁ (e1 ▸ (j k).2)
    have hG : ContDiffThreeAlongBonds (subtractTrivial f F y) (chartedField w₁ V) :=
      fun m c X => (hfam.derivatives.smooth F hTF y _ g1.1 m c X).sub contDiffAt_const
    have hG' : ContDiffThreeAlongBonds (subtractTrivial f F' y') (chartedField w₂ V') :=
      fun m c X => (hfam.derivatives.smooth F' hTF' y' _ hgood'.1 m c X).sub contDiffAt_const
    obtain ⟨hZ, ha⟩ := (hT F V w₁ ℝ _ g1.2 hG).2.1 (j k) u
    have hb' := ((hT F' V' w₂ ℝ _ hgood'.2 hG').2.1 (j' k) u).2
    rw [← hc, fderiv_eq_of_comp_add_left (sh' (pushforwardField j' ξ)) 0, add_zero] at hb'
    rw [fΓ (Δ + pushforwardField j ξ), add_zero] at ha
    rw [ha] at hg1; rw [hb']
    rw [hu, mul_one] at hZ
    let Z := T (w₁ (j k).1.1 (j k).1.2) u
    obtain ⟨X, hX, hZX⟩ := UnitSphereBounds.exists_unit_smul_of_unit
      (toImaginary (EuclideanSpace.single 0 1)) (by rw [ImaginaryCoordinates.norm_toImaginary]; simp) Z
    have hl := hlocal 1 ![(v, k₁)] ![X] g1.1 hgood'.1 hAB (by norm_num)
      (fun l => by fin_cases l; exact hv) (fun l => by fin_cases l; exact hX)
    have hb₁ : bondsAt y ![(v, k₁)] = ![(j k).1] := by rw [e1]; exact hb F Y hFL
    have hb₂ : bondsAt y' ![(v, k₁)] = ![(j' k).1] := by rw [e2]; exact hb F' Y' hFL'
    rw [hb₁, hb₂, hcast, abs_sub_comm] at hl
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ hg1); unfold Z at hZX
    rw [hZX, bondDeriv_smul, bondDeriv_smul, ← mul_sub, abs_mul, abs_norm, mul_div_assoc]
    exact mul_le_mul (hZ.trans hCZ) hl (abs_nonneg _) (by positivity)
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
abbrev TransportAtScale (T : StepParameters) (ε : ℝ) : Prop := expansionTransportAt { T with E := ε }
def TransportAtEveryScale : Prop := EventuallyInParameters fun T => ∀ ε : ℝ, 0 < ε → TransportAtScale T ε
def FlatLimitOfFamilyAt (P : StepParameters) : Prop := ∀ (t : ℕ) (x ε : ℝ) (h : LocalFamily), P.coupling ≤ x → 0 < ε →
    IsRegularFamily P.L t P.n₀ P.σ P.decayRate ε (ε / P.η₃) h →
    HasBoundedFlatLimitForm P.L t (expansionAtFrameFamily P true x h) 0
def flatLimitOfFamilyStatement : Prop := EventuallyInParameters FlatLimitOfFamilyAt
end YangMills.Construction.Interpolation
