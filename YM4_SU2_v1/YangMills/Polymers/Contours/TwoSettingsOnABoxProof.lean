import YangMills.Polymers.Contours.CutOfASplit
import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
import YangMills.Polymers.Contours.CutOfAConvexLaw
import YangMills.Polymers.States.HatsSumToTheFreeKernelProof
open scoped Classical
noncomputable section
namespace YangMills.Construction
namespace StepSettings
variable {R : StepSetup} {n : ℕ}
def ChartSetting.bondDist (s : ChartSetting R n) (b b' : s.free) : ℝ := bondBlockDist (R := R) (n := n) b.1 b'.1
end StepSettings
namespace TorusLumps
/-- Geometric sum over all free bonds, counted by parent block. -/
def StepParameters.blockBondBound (ℓ : StepParameters) : ℝ :=
  4 * (ℓ.side : ℝ) ^ 4 * (2 / (1 - Real.exp (-ℓ.rt / 4))) ^ 4
def StepParameters.offDiagonalBound (ℓ : StepParameters) (lam C : ℝ) : ℝ := 8 * ℓ.blockBondBound * C / lam + 1
end TorusLumps

open MeasureTheory StepSettings RenormalizationStepParameters TorusFields
variable {R : StepSetup} {n n' : ℕ}
def StepSettings.ChartSetting.lawDensity (s : ChartSetting R n) (u : FreeCoords s.free → ℝ)
    (η : FreeCoords s.free) : ℝ := s.cutoffProduct η * Real.exp (-(u η))
def StepSettings.ChartSetting.restrictedPotential (s : ChartSetting R n) (lam v : ℝ) (X : Finset s.free)
    (u : FreeCoords s.free → ℝ) (η : FreeCoords s.free) : ℝ :=
  v * u η + (1 - v) * (u (s.restrictTo X η) + R.coupling * lam / 2 * ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2)
namespace ClusterExpansionOfAStep
def ChartPotentialConvex : Prop :=
  ∀ (R : StepSetup) (lam C : ℝ), 0 < R.params.threshold → 0 < R.params.rt → 0 < R.coupling → 0 < lam →
    ∀ (n : ℕ) [NeZero n] (s : ChartSetting R n) (u : FreeCoords s.free → ℝ), s.HasFullDecay u lam C →
      ∃ (Ψ : ColdStepAtMirrorFrames.BondField s.free → ℝ) (K : s.free → s.free → ℝ),
        (∀ η, s.InBalls η → Ψ =ᶠ[nhds η] u) ∧
        ColdStepAtMirrorFrames.IsUniformlyConvexDecaying R.ballRadius (R.coupling * lam / 8) R.params.rt s.bondDist Ψ K ∧
        (∀ b b', K b b' ≤ C * R.coupling) ∧
        ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (R.params.rt * s.bondDist b b') ≤
          R.params.offDiagonalBound lam C * (R.coupling * lam / 8)

def SameNearIndices [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n)
    (Y' : TorusSite n') (m : ℕ) (X : Finset s.free) (X' : Finset s'.free) : Prop :=
  ∀ (q : NearBondIndex) (h : nearBond R.params.side Y q ∈ s.free) (h' : nearBond R.params.side Y' q ∈ s'.free),
    IsNearIndex R.params.side m q → ((⟨_, h⟩ : s.free) ∈ X ↔ (⟨_, h'⟩ : s'.free) ∈ X')
inductive AlikePotentials [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n') (lam : ℝ)
    (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ) : (FreeCoords s.free → ℝ) → (FreeCoords s'.free → ℝ) → Prop
  | part_potential (ν : ℝ) : 0 ≤ ν → ν ≤ 1 →
      AlikePotentials s s' lam Y Y' m (s.partPotential ν) (s'.partPotential ν)
  | restrict (v : ℝ) (X : Finset s.free) (X' : Finset s'.free) (u : FreeCoords s.free → ℝ)
      (u' : FreeCoords s'.free → ℝ) : 0 ≤ v → v ≤ 1 → SameNearIndices s s' Y Y' m X X' →
      AlikePotentials s s' lam Y Y' m u u' →
      AlikePotentials s s' lam Y Y' m (s.restrictedPotential lam v X u) (s'.restrictedPotential lam v X' u')
def CoordsInBalls (R : StepSetup) (z : NearBondIndex → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ q, coordNorm (z q) ≤ R.ballRadius
def LocalMeansClose : Prop :=
  AtSmallRateAndLargeCoupling fun T R =>
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], T.n₀ ≤ n → T.n₀ ≤ n' → ∀ (s : ChartSetting R n)
      (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ), s.IsAdmissible →
      s'.IsAdmissible → SettingsAgreeNear s s' Y Y' m → (R.range : ℝ) / (4 * T.side) ≤ m →
      ∀ (u : FreeCoords s.free → ℝ) (u' : FreeCoords s'.free → ℝ), AlikePotentials s s' T.lam Y Y' m u u' →
      ∀ (F : (NearBondIndex → EuclideanSpace ℝ (Fin 3)) → ℝ) (o : ℝ), Measurable F →
        DependsWithin T.side (m / 4) F → (∀ z z', CoordsInBalls R z → CoordsInBalls R z' → |F z - F z'| ≤ o) →
        |weightedMean (s.lawDensity u) (fun η => F (s.coordsByIndex Y η)) -
            weightedMean (s'.lawDensity u') (fun η => F (s'.coordsByIndex Y' η))| ≤
          o * Real.exp (-(T.rt * m / 2 ^ 3))
end ClusterExpansionOfAStep
end YangMills.Construction

namespace YangMills.Construction.ClusterExpansionOfAStep
open MeasureTheory
open BlockAverages LumpContours ColdStepAtMirrorFrames BallLaws SettingShifts StepSettings TorusFields TorusLumps
  BlockOffsets TorusBalls RenormalizationStepParameters
namespace LocalMeans
set_option linter.unusedSectionVars false
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem inBalls_of_norm_lt (s : ChartSetting R n) {η : FreeCoords s.free} (h : ∀ b, ‖η b‖ < R.ballRadius) :
    s.InBalls η := fun b => le_of_eq_of_le (coordNorm_eq_norm _) (h b).le
theorem bondGradNorm_le_of_fderiv {free : Finset (TorusBond n)}
    {u Ψ : FreeCoords free → ℝ} {η : FreeCoords free} {b : free} {B : ℝ} (h : Ψ =ᶠ[nhds η] u) (hB : 0 ≤ B)
    (hgrad : ∀ X : BondVector, ‖X‖ = 1 → |fderiv ℝ u η (Pi.single b X)| ≤ B) : bondGradNorm Ψ b η ≤ B := by
  rw [bondGradNorm, h.fderiv_eq]; refine ContinuousLinearMap.opNorm_le_of_unit_norm hB fun X hX => ?_
  rw [Real.norm_eq_abs]; exact hgrad X hX
theorem isPseudoMetricOnBonds_bondDist (s : ChartSetting R n) : IsPseudoMetricOnBonds s.bondDist := by
  refine ⟨fun b => ?_, fun b b' => ?_, fun b b' b'' => ?_⟩
  · simp [ChartSetting.bondDist, bondBlockDist, _root_.YangMills.Construction.TorusFields.supDist_self]
  · simp [ChartSetting.bondDist, bondBlockDist, _root_.YangMills.Construction.TorusFields.supDist_comm]
  · simp only [ChartSetting.bondDist, bondBlockDist]
    exact_mod_cast _root_.YangMills.Construction.TorusFields.supDist_triangle _ _ _
theorem restrictTo_eq_restrictToSet (s : ChartSetting R n) (X : Finset s.free) (η : FreeCoords s.free) :
    s.restrictTo X η = restrictToSet X η := funext fun b => by
  simp only [ChartSetting.restrictTo, restrictToSet]
structure ComparablePotentials (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n')
    (m : ℕ) (lam C₁ Bd A : ℝ) (u : FreeCoords s.free → ℝ) (u' : FreeCoords s'.free → ℝ)
    (Ψ : BondField s.free → ℝ) (Ψ' : BondField s'.free → ℝ)
    (K : s.free → s.free → ℝ) (K' : s'.free → s'.free → ℝ) : Prop where
  eventuallyEq : ∀ η, s.InBalls η → Ψ =ᶠ[nhds η] u
  eventuallyEq' : ∀ η, s'.InBalls η → Ψ' =ᶠ[nhds η] u'
  convex : IsUniformlyConvexDecaying R.ballRadius (R.coupling * lam / 8) R.params.rt s.bondDist Ψ K
  convex' : IsUniformlyConvexDecaying R.ballRadius (R.coupling * lam / 8) R.params.rt s'.bondDist Ψ' K'
  standingConstraints : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (R.params.rt * s.bondDist b b') ≤
    A * (R.coupling * lam / 8)
  expansions' : ∀ b, ∑ b' ∈ Finset.univ.erase b, K' b b' * Real.exp (R.params.rt * s'.bondDist b b') ≤
    A * (R.coupling * lam / 8)
  gradNorm_le : ∀ η : BondField s.free, (∀ b, ‖η b‖ < R.ballRadius) → ∀ b, bondGradNorm Ψ b η ≤ C₁
  gradNorm_le' : ∀ η : BondField s'.free, (∀ b, ‖η b‖ < R.ballRadius) → ∀ b, bondGradNorm Ψ' b η ≤ C₁
  fderiv_close : ∀ (η : FreeCoords s.free) (η' : FreeCoords s'.free), s.InBalls η → s'.InBalls η' →
    CoordsAgreeNear s s' Y Y' m η η' → ∀ (q : NearBondIndex) (h : nearBond R.params.side Y q ∈ s.free)
      (h' : nearBond R.params.side Y' q ∈ s'.free), IsNearIndex R.params.side (m / 2) q → ∀ e : BondVector, ‖e‖ = 1 →
      |fderiv ℝ Ψ η (bondVariation ⟨_, h⟩ e) - fderiv ℝ Ψ' η' (bondVariation ⟨_, h'⟩ e)| ≤ Bd
theorem coordsAgreeNear_restrictToSet {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free} {X : Finset s.free}
    {X' : Finset s'.free}
    (hfree : ∀ q, IsNearIndex R.params.side m q → (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free))
    (hX : SameNearIndices s s' Y Y' m X X') (hn : CoordsAgreeNear s s' Y Y' m η η') :
    CoordsAgreeNear s s' Y Y' m (restrictToSet X η) (restrictToSet X' η') := by
  refine CoordsAgreeNear.of_free hfree fun q hq hf hf' => ?_
  simp only [restrictToSet, hX q hf hf' hq, hn.eq_of_free hq hf hf']
theorem fderiv_restrictedPotential_bondVariation {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : BondField ι → ℝ}
    (h : ContDiff ℝ 3 Ψ) (c : ℝ) (X : Finset ι) (η : BondField ι) (b : ι) (e : BondVector) :
    fderiv ℝ (restrictedPotential c X Ψ) η (bondVariation b e) =
      if b ∈ X then fderiv ℝ Ψ (restrictToSet X η) (bondVariation b e) else c * inner ℝ (η b) e := by
  rw [fderiv_restrictedPotential h, restrictCLM_bondVariation, restrictCLM_apply, sum_inner_bondVariation]
  by_cases hb : b ∈ X <;> simp [hb]
theorem eventuallyEq_restricted_comb (s : ChartSetting R n) {Ψ u : FreeCoords s.free → ℝ} (hρ : 0 < R.ballRadius)
    (hΨ : ∀ η, s.InBalls η → Ψ =ᶠ[nhds η] u) (lam v : ℝ) (X : Finset s.free) : ∀ η, s.InBalls η →
      (fun ζ => (1 - v) * restrictedPotential (R.coupling * lam) X Ψ ζ + v * Ψ ζ) =ᶠ[nhds η]
        s.restrictedPotential lam v X u := fun η hη => by
  have hηX := hΨ _ (Restriction.inBalls_restrictTo s X hρ.le η hη)
  filter_upwards [hΨ η hη, ((Restriction.continuous_restrictTo s X).tendsto η).eventually hηX] with ζ hζ hx
  unfold ChartSetting.restrictedPotential restrictedPotential
  rw [← restrictTo_eq_restrictToSet s X ζ, hζ, hx, add_comm]
theorem restricted_rows_le {ι : Type} [Fintype ι] [DecidableEq ι] {K : ι → ι → ℝ} {W : ι → ι → ℝ} {c v B : ℝ}
    (h : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * W b b' ≤ B) (b : ι) :
    ∑ b' ∈ Finset.univ.erase b, ((1 - v) * (K b b' + if b = b' then c else 0) + v * K b b') * W b b' ≤ B := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b' hb' => ?_)) (h b)
  rw [if_neg (Finset.mem_erase.mp hb').1.symm, add_zero, ← add_mul, sub_add_cancel, one_mul]
theorem bondGradNorm_restricted_comb_le {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : BondField ι → ℝ}
    {ρ c C₁ v : ℝ} {X : Finset ι} (hρ : 0 < ρ) (h : ContDiff ℝ 3 Ψ) (hcut : ContDiff ℝ 3 (restrictedPotential c X Ψ))
    (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁) (hcC : c * ρ ≤ C₁) (h0 : 0 ≤ v) (h1 : v ≤ 1) (hf : ∀ η : BondField ι,
    (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ b η ≤ C₁) {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ) (b : ι) :
    bondGradNorm (fun ζ => (1 - v) * restrictedPotential c X Ψ ζ + v * Ψ ζ) b η ≤ C₁ := by
  refine LocalCalculus.bondGradNorm_le_of_forall hC₁ fun e => ?_
  rw [fderiv_linComb hcut h, fderiv_restrictedPotential_bondVariation h]
  refine abs_mix_le h0 h1 ?_ ((LocalCalculus.abs_fderiv_bondVariation_le Ψ b η e).trans
    (mul_le_mul_of_nonneg_right (hf η hη b) (norm_nonneg _)))
  split_ifs with hb
  · have hm := LocalCalculus.restrictToBonds_mem_openPolyball hρ X (η := η) hη
    exact (LocalCalculus.abs_fderiv_bondVariation_le Ψ b _ e).trans
      (mul_le_mul_of_nonneg_right (hf _ hm b) (norm_nonneg _))
  · rw [abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hc).trans ?_; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hη b).le hc).trans hcC) (norm_nonneg _)
theorem ComparablePotentials.restrict {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m : ℕ} {lam C₁ Bd A v : ℝ}
    {u : FreeCoords s.free → ℝ} {u' : FreeCoords s'.free → ℝ} {Ψ : BondField s.free → ℝ}
    {Ψ' : BondField s'.free → ℝ} {K : s.free → s.free → ℝ} {K' : s'.free → s'.free → ℝ}
    {X : Finset s.free} {X' : Finset s'.free} (hρ : 0 < R.ballRadius) (hx : 0 < R.coupling * lam) (hC₁ : 0 ≤ C₁)
    (hcC : R.coupling * lam * R.ballRadius ≤ C₁) (hBd : 0 ≤ Bd)
    (hfree : ∀ q, IsNearIndex R.params.side m q → (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free))
    (g : ComparablePotentials s s' Y Y' m lam C₁ Bd A u u' Ψ Ψ' K K') (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hX : SameNearIndices s s' Y Y' m X X') :
    ComparablePotentials s s' Y Y' m lam C₁ Bd A (s.restrictedPotential lam v X u) (s'.restrictedPotential lam v X' u')
      (fun ζ => (1 - v) * restrictedPotential (R.coupling * lam) X Ψ ζ + v * Ψ ζ)
      (fun ζ => (1 - v) * restrictedPotential (R.coupling * lam) X' Ψ' ζ + v * Ψ' ζ)
      (fun b b' => (1 - v) * (K b b' + if b = b' then R.coupling * lam else 0) + v * K b b')
      (fun b b' => (1 - v) * (K' b b' + if b = b' then R.coupling * lam else 0) + v * K' b b') := by
  have hm : 0 < R.coupling * lam / 8 := by positivity
  have hc2 : 2 * (R.coupling * lam / 8) ≤ R.coupling * lam := by linarith
  have c1 := isUniformlyConvexDecaying_restrictedPotential hρ hm (isPseudoMetricOnBonds_bondDist s) g.convex hc2 X
  have c2 := isUniformlyConvexDecaying_restrictedPotential hρ hm (isPseudoMetricOnBonds_bondDist s') g.convex' hc2 X'
  refine ⟨eventuallyEq_restricted_comb s hρ g.eventuallyEq lam v X,
    eventuallyEq_restricted_comb s' hρ g.eventuallyEq' lam v X',
    isUniformlyConvexDecaying_convexComb h0 h1 c1 g.convex,
    isUniformlyConvexDecaying_convexComb h0 h1 c2 g.convex', restricted_rows_le g.standingConstraints, restricted_rows_le g.expansions',
    fun η hη b => bondGradNorm_restricted_comb_le hρ g.convex.smooth c1.smooth hx.le hC₁ hcC h0 h1 g.gradNorm_le hη b,
    fun η hη b => bondGradNorm_restricted_comb_le hρ g.convex'.smooth c2.smooth hx.le hC₁ hcC h0 h1 g.gradNorm_le' hη b,
    ?_⟩
  intro η η' hη hη' hn q h h' hq e he; have hqm := DeepCutoff.isNearIndex_mono hq (Nat.div_le_self m 2)
  rw [fderiv_linComb c1.smooth g.convex.smooth, fderiv_linComb c2.smooth g.convex'.smooth,
    fderiv_restrictedPotential_bondVariation g.convex.smooth, fderiv_restrictedPotential_bondVariation g.convex'.smooth]
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine abs_mix_le h0 h1 ?_ (g.fderiv_close η η' hη hη' hn q h h' hq e he)
  have hmem := hX q h h' hqm
  by_cases hin : (⟨_, h⟩ : s.free) ∈ X
  · rw [if_pos hin, if_pos (hmem.mp hin)]
    exact g.fderiv_close _ _ (Restriction.inBalls_restrictTo s X hρ.le η hη)
      (Restriction.inBalls_restrictTo s' X' hρ.le η' hη') (coordsAgreeNear_restrictToSet hfree hX hn) q h h' hq e he
  · rwa [if_neg hin, if_neg (fun e' => hin (hmem.mpr e')), hn.eq_of_free hqm h h', sub_self, abs_zero]
-- Indices
def boxOffsets (k : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(k : ℤ)) k
def nearFreeIndices (s : ChartSetting R n) (Y : TorusSite n) (k : ℕ) : Finset NearBondIndex :=
  ((boxOffsets k) ×ˢ ((centredCube R.params.side) ×ˢ (Finset.univ : Finset (Fin 4)))).filter
    fun q => nearBond R.params.side Y q ∈ s.free
theorem mem_nearFreeIndices {s : ChartSetting R n} {Y : TorusSite n} {k : ℕ} {q : NearBondIndex} :
    q ∈ nearFreeIndices s Y k ↔ IsNearIndex R.params.side k q ∧ nearBond R.params.side Y q ∈ s.free := by
  obtain ⟨h, o, i⟩ := q
  simp only [nearFreeIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, boxOffsets,
    Fintype.mem_piFinset, Finset.mem_Icc, IsNearIndex, OffsetInBox, abs_le]
theorem bondBlock_nearBond (hodd : Odd R.params.side) {Y : TorusSite n} {q : NearBondIndex}
    (hq : q.2.1 ∈ centredCube R.params.side) : bondBlock (R := R) (nearBond R.params.side Y q) =
    Y + siteOfInt q.1 := parentBlock_fineSite hodd Y q.1 q.2.1 hq
theorem exists_nearIndex_of_supDist_le (hodd : Odd R.params.side) {s : ChartSetting R n} {Y : TorusSite n} {k : ℕ}
    (b : s.free) (hk : _root_.YangMills.Construction.TorusFields.supDist Y (bondBlock (R := R) b.1) ≤ k) :
    ∃ q ∈ nearFreeIndices s Y k, nearBond R.params.side Y q = b.1 := by
  obtain ⟨e, hb, he⟩ := exists_offset_of_supDist_le (bondBlock (R := R) b.1) Y k (by rwa [TorusFields.supDist_comm])
  obtain ⟨o, ho, hx⟩ := exists_fineSite_of_parentBlock hodd (Y + siteOfInt e) b.1.1 he
  have hbond : nearBond R.params.side Y (e, o, b.1.2) = b.1 := by
    have := fineSite_add_siteOfInt R.params.side Y e 0 o; simp only [add_zero] at this
    simp only [nearBond]; rw [← this, ← hx]
  exact ⟨(e, o, b.1.2), mem_nearFreeIndices.mpr ⟨⟨hb, ho⟩, hbond.symm ▸ b.2⟩, hbond⟩
theorem supDist_add_siteOfInt_add_siteOfInt {N : ℕ} [NeZero N] (Z : TorusSite N) {a b : Fin 4 → ℤ} {k : ℕ}
    (hk : 4 * k < N) (ha : OffsetInBox k a) (hb : OffsetInBox k b) :
    TorusFields.supDist (Z + siteOfInt a) (Z + siteOfInt b) = offsetSupNorm (a - b) := by
  apply supDist_translated_offsets; intro i; rw [Pi.sub_apply]
  have h := (abs_sub _ _).trans (add_le_add (ha i) (hb i)); omega
theorem card_bondBlock_le (s : ChartSetting R n) (Z : TorusSite n) :
    (((Finset.univ : Finset s.free).filter fun b => bondBlock (R := R) b.1 = Z).card : ℝ) ≤
      4 * (R.params.side : ℝ) ^ 4 := by
  have h := s.card_freeNear_le_four_mul_card_sitesInBlocks {Z}
  rw [BlockPlaces.card_sitesInBlocks_singleton_eq] at h
  simpa [ChartSetting.freeNear] using (Nat.cast_le (α := ℝ)).mpr h
theorem sum_free_bondBlock_le (s : ChartSetting R n) {g : TorusSite n → ℝ} (hg0 : ∀ Z, 0 ≤ g Z) :
    ∑ b : s.free, g (bondBlock (R := R) b.1) ≤ 4 * (R.params.side : ℝ) ^ 4 * ∑ Z, g Z := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun b : s.free => bondBlock (R := R) b.1) g, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_bondBlock_le s Y) (hg0 Y)
theorem sum_free_exp_bondDist_le (s : ChartSetting R n) (c A₁ : ℝ) (b : s.free) (hrow : ∑ Y : TorusSite n,
    Real.exp (-(c * _root_.YangMills.Construction.TorusFields.supDist Y (bondBlock (R := R) b.1))) ≤ A₁) :
    ∑ b', Real.exp (-(c * s.bondDist b b')) ≤ 4 * (R.params.side : ℝ) ^ 4 * A₁ := by
  have h := sum_free_bondBlock_le s
    (g := fun Z => Real.exp (-(c * (_root_.YangMills.Construction.TorusFields.supDist
      (bondBlock (R := R) b.1) Z : ℝ)))) (fun _ => (Real.exp_pos _).le)
  apply h.trans; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [_root_.YangMills.Construction.TorusFields.supDist_comm] using hrow
theorem sum_exp_bondDist_le (s : ChartSetting R n) {c : ℝ} (hc : 0 < c) (b : s.free) :
    ∑ b', Real.exp (-(c * s.bondDist b b')) ≤ 4 * (R.params.side : ℝ) ^ 4 * (2 / (1 - Real.exp (-c / 4))) ^ 4 :=
  sum_free_exp_bondDist_le s _ _ b
    (by simpa only [neg_mul] using TorusFields.sum_exp_neg_mul_supDist_le hc (bondBlock (R := R) b.1))
theorem sum_off_block_le_of_weighted_row {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {b : ι} (hb : b ∈ S)
    {K d : ι → ℝ} {κ r A : ℝ} (hκ : 0 ≤ κ) (hK : ∀ x, 0 ≤ K x) (hrow : ∑ x ∈ Finset.univ.erase b, K x *
    Real.exp (κ * d x) ≤ A) (hfar : ∀ x, x ∉ S → r ≤ d x) : ∑ x ∈ Finset.univ \ S, K x ≤ A * Real.exp (-(κ * r)) := by
  have hsub : Finset.univ \ S ⊆ Finset.univ.erase b := fun x hx =>
    Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hb), Finset.mem_univ x⟩
  have hweight (x) (hx : x ∈ Finset.univ \ S) : K x ≤ K x * Real.exp (κ * d x) * Real.exp (-(κ * r)) := by
    rw [mul_assoc, ← Real.exp_add]
    have h := mul_le_mul_of_nonneg_left (hfar x (Finset.mem_sdiff.mp hx).2) hκ
    exact (mul_one (K x)).symm.trans_le (mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (hK x))
  refine (Finset.sum_le_sum hweight).trans ?_
  rw [← Finset.sum_mul]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    mul_nonneg (hK x) (Real.exp_pos _).le).trans hrow
-- For both a window and a family of windows, reserve one quarter of the
-- exponential weight for summation over the moving bond.
theorem sum_weighted_boundary_le {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ} (hd : IsPseudoMetricOnBonds d)
    {κ ρ Am D G W : ℝ} {K : ι → ι → ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hK : ∀ b b', 0 ≤ K b b')
    (hrows : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ Am)
    (hmax : ρ * Am ≤ G) {a : ι} {X : Finset ι}
    (hoff : ∀ b, b ∉ X → D ≤ d a b) (hW : ∑ b, Real.exp (-(κ / 4 * d a b)) ≤ W)
    {B : ι → ℝ} (hin : ∀ b ∈ X, B b ≤ ρ * ∑ x ∈ Finset.univ \ X, K b x) (hout : ∀ b, b ∉ X → B b ≤ G) :
    ∑ b, B b * Real.exp (-(κ * d a b)) ≤ G * Real.exp (-(3 / 4 * κ * D)) * W := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (mul_nonneg hG (Real.exp_pos _).le)); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_; let r := 3 / 4 * (D - d a b)
  have hpoint : B b ≤ G * Real.exp (-(κ * r)) := by
    by_cases hb : b ∈ X
    · have tail := sum_off_block_le_of_weighted_row hb hκ (hK b) (hrows b) (r := r) (fun x hx => by
        unfold r
        linarith only [hoff x hx, hd.triangle a b x, LocalCalculus.pseudoMetric_nonneg hd b x])
      refine ((hin b hb).trans (mul_le_mul_of_nonneg_left tail hρ)).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le
    · have hr : r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hoff b hb))
      exact (hout b hb).trans (le_mul_of_one_le_right hG
        (Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hκ hr))))
  refine (mul_le_mul_of_nonneg_right hpoint (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc G, mul_assoc G, ← Real.exp_add, ← Real.exp_add]; unfold r; ring_nf
def boundaryContribution (κ ρ Am M W D z : ℝ) : ℝ := z * (((ρ * Am + M) * Real.exp (-(3 / 4 * κ * D))) * W)
theorem sum_restrictedGradBound_le {ι ι₀ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] {d : ι → ι → ℝ}
    (hd : IsPseudoMetricOnBonds d)
    {K : ι → ι → ℝ} (hK : ∀ b b', 0 ≤ K b b') {j : ι₀ → ι} (Z : Finset ι₀) {ρ c C₁ κ Am Wb D : ℝ} (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (hcC : 0 ≤ C₁ + c * ρ) (hAm : 0 ≤ Am)
    (hrows : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ Am)
    (hoff : ∀ a ∈ Z, ∀ b, b ∉ Finset.univ.image j → D ≤ d (j a) b)
    (hW : ∀ a, ∑ b, Real.exp (-(κ / 4 * d (j a) b)) ≤ Wb) :
    ∑ a ∈ Z, ∑ b, restrictedGradBound ρ c C₁ (Finset.univ.image j) K b * Real.exp (-(κ * d (j a) b)) ≤
      boundaryContribution κ ρ Am (C₁ + c * ρ) Wb D Z.card := by
  unfold boundaryContribution; rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  refine sum_weighted_boundary_le hd hκ hρ (add_nonneg (mul_nonneg hρ hAm) hcC) hK hrows (le_add_of_nonneg_right hcC)
    (hoff a ha) (hW a) (fun b hb => ?_) (fun b hb => ?_)
  · rw [restrictedGradBound, if_pos hb]
  · rw [restrictedGradBound, if_neg hb]; exact le_add_of_nonneg_left (mul_nonneg hρ hAm)
-- Main
theorem weightedMean_eq_ballExpectation {s : ChartSetting R n} {u : FreeCoords s.free → ℝ}
    {Ψ : BondField s.free → ℝ} (e : ∀ η, s.InBalls η → Ψ =ᶠ[nhds η] u) (G : FreeCoords s.free → ℝ) :
    weightedMean (s.lawDensity u) G = ballExpectation (cutoffFactor R.ballRadius R.barrierFn) Ψ G := by
  exact congrArg (fun d => weightedMean d G) (cutoffDensity_eq_ballDensity_of_germ s e)
def indexedCoords (S : Finset NearBondIndex) (ξ : BondField ↥S) (q : NearBondIndex) : EuclideanSpace ℝ (Fin 3) :=
  if h : q ∈ S then ξ ⟨q, h⟩ else 0
theorem measurable_indexedCoords (S : Finset NearBondIndex) : Measurable (indexedCoords S) := by
  refine Measurable.of_eval fun q => ?_; unfold indexedCoords; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
def innerPart (L k : ℕ) (S : Finset NearBondIndex) : Finset ↥S := Finset.univ.filter fun a => IsNearIndex L k a.1
open LocalCalculus (pushforwardFieldCLM pushforwardFieldCLM_apply pushforwardField_apply_image
  pushforwardField_apply_of_not_mem_range pushforwardField_bondVariation pushforwardField_mem_openPolyball) in
theorem abs_sub_weightedMean_le (hcore : SharedMarginalMeanBound) (hodd : Odd R.params.side) {s : ChartSetting R n}
    {s' : ChartSetting R n'}
    {Y : TorusSite n} {Y' : TorusSite n'} {m : ℕ} {lam C₁ Bd A o Wb : ℝ} {u : FreeCoords s.free → ℝ}
    {u' : FreeCoords s'.free → ℝ} {Ψ : BondField s.free → ℝ} {Ψ' : BondField s'.free → ℝ}
    {K : s.free → s.free → ℝ} {K' : s'.free → s'.free → ℝ} (hρ : 0 < R.ballRadius) (hx : 0 < R.coupling * lam)
    (hrt : 0 ≤ R.params.rt)
    (hp : IsCutoff R.ballRadius R.barrierFn) (hag : SettingsAgreeNear s s' Y Y' m) (hBd : 0 ≤ Bd)
    (hC₁ : 0 ≤ C₁ + R.coupling * lam * R.ballRadius) (hA : 0 ≤ A)
    (g : ComparablePotentials s s' Y Y' m lam C₁ Bd A u u' Ψ Ψ' K K')
    (hW : ∀ b, ∑ b', Real.exp (-(R.params.rt / 4 * s.bondDist b b')) ≤ Wb)
    (hW' : ∀ b, ∑ b', Real.exp (-(R.params.rt / 4 * s'.bondDist b b')) ≤ Wb)
    {F : (NearBondIndex → EuclideanSpace ℝ (Fin 3)) → ℝ} (hF : Measurable F)
    (hFr : DependsWithin R.params.side (m / 4) F)
    (hFo : ∀ z z', CoordsInBalls R z → CoordsInBalls R z' → |F z - F z'| ≤ o) (ho : 0 ≤ o) :
    |weightedMean (s.lawDensity u) (fun η => F (s.coordsByIndex Y η)) -
        weightedMean (s'.lawDensity u') (fun η => F (s'.coordsByIndex Y' η))| ≤
      4 * R.ballRadius * (1 + A) * o * (2 * boundaryContribution R.params.rt R.ballRadius (A * (R.coupling * lam / 8))
          (C₁ + R.coupling * lam * R.ballRadius) Wb (m / 2 + 1 - m / 4 : ℕ)
          (innerPart R.params.side (m / 4) (nearFreeIndices s Y (m / 2))).card +
          ((innerPart R.params.side (m / 4) (nearFreeIndices s Y (m / 2))).card : ℝ) * (Bd * Wb)) := by
  set S := nearFreeIndices s Y (m / 2) with hS
  have side := hag.lt_extent; have side' := hag.lt_extent'
  have near2 {q} (hq : IsNearIndex R.params.side (m / 2) q) : IsNearIndex R.params.side m q :=
    DeepCutoff.isNearIndex_mono hq (by omega)
  have memS (a : ↥S) : IsNearIndex R.params.side (m / 2) a.1 ∧ nearBond R.params.side Y a.1 ∈ s.free :=
    mem_nearFreeIndices.mp a.2
  have memS' (a : ↥S) : nearBond R.params.side Y' a.1 ∈ s'.free := (hag.free_iff _ (near2 (memS a).1)).mp (memS a).2
  set j : ↥S → s.free := fun a => ⟨nearBond R.params.side Y a.1, (memS a).2⟩ with hj
  set j' : ↥S → s'.free := fun a => ⟨nearBond R.params.side Y' a.1, memS' a⟩ with hj'
  have inj : Function.Injective j := fun ⦃a⦄ ⦃b⦄ e => by
    exact Subtype.ext (eq_of_nearBond_eq hodd (k := m) (by omega) (near2 (memS a).1) (near2 (memS b).1)
      (congrArg Subtype.val e))
  have inj' : Function.Injective j' := fun ⦃a⦄ ⦃b⦄ e => by
    exact Subtype.ext (eq_of_nearBond_eq hodd (k := m) (by omega) (near2 (memS a).1) (near2 (memS b).1)
      (congrArg Subtype.val e))
  have D := isPseudoMetricOnBonds_bondDist s
  have D' := isPseudoMetricOnBonds_bondDist s'
  have hd' (a) (b) : s.bondDist (j a) (j b) = s'.bondDist (j' a) (j' b) := by
    simp only [ChartSetting.bondDist, bondBlockDist, hj, hj']
    rw [bondBlock_nearBond hodd (memS a).1.2, bondBlock_nearBond hodd (memS b).1.2,
      bondBlock_nearBond hodd (memS a).1.2, bondBlock_nearBond hodd (memS b).1.2,
      _root_.YangMills.Construction.ClusterExpansionOfAStep.LocalMeans.supDist_add_siteOfInt_add_siteOfInt Y (k := m / 2) (by omega) (memS a).1.1 (memS b).1.1,
      _root_.YangMills.Construction.ClusterExpansionOfAStep.LocalMeans.supDist_add_siteOfInt_add_siteOfInt Y' (k := m / 2) (by omega) (memS a).1.1 (memS b).1.1]
  set F₀ : BondField ↥S → ℝ := fun ξ => F (indexedCoords S ξ) with hF₀
  have hm8 : 0 < R.coupling * lam / 8 := by positivity
  have hS' : S = nearFreeIndices s' Y' (m / 2) := by
    ext q; rw [hS, mem_nearFreeIndices, mem_nearFreeIndices]
    exact and_congr_right fun hq => hag.free_iff q (near2 hq)
  have read {N : ℕ} [NeZero N] (v : ChartSetting R N) (Z : TorusSite N)
      (hv : S = nearFreeIndices v Z (m / 2)) (η : FreeCoords v.free) :
      F (v.coordsByIndex Z η) = F₀ fun a => η ⟨nearBond R.params.side Z a.1,
        (mem_nearFreeIndices.mp (show a.1 ∈ nearFreeIndices v Z (m / 2) by rw [← hv]; exact a.2)).2⟩ := by
    refine hFr _ _ fun q hq => ?_
    have hq2 := DeepCutoff.isNearIndex_mono hq (by omega : m / 4 ≤ m / 2)
    have hiff : q ∈ S ↔ nearBond R.params.side Z q ∈ v.free := by rw [hv, mem_nearFreeIndices, and_iff_right hq2]
    simp only [ChartSetting.coordsByIndex, indexedCoords]
    exact dite_congr (propext hiff.symm) (fun _ => rfl) (fun _ => rfl)
  have hballs : ∀ ξ : BondField ↥S, (∀ a, ‖ξ a‖ < R.ballRadius) → CoordsInBalls R (indexedCoords S ξ) := fun ξ hξ q => by
    rw [coordNorm_eq_norm]; unfold indexedCoords; split_ifs with h
    · exact (hξ _).le
    · simpa using hρ.le
  have nearExt (ξ : BondField ↥S) : CoordsAgreeNear s s' Y Y' m (pushforwardField j ξ) (pushforwardField j' ξ) := by
    refine CoordsAgreeNear.of_free hag.free_iff fun q hq hf hf' => ?_
    by_cases hq2 : IsNearIndex R.params.side (m / 2) q
    · have hqS : q ∈ S := mem_nearFreeIndices.mpr ⟨hq2, hf⟩
      exact (pushforwardField_apply_image j inj ξ ⟨q, hqS⟩).trans (pushforwardField_apply_image j' inj' ξ ⟨q, hqS⟩).symm
    · rw [pushforwardField_apply_of_not_mem_range j ξ, pushforwardField_apply_of_not_mem_range j' ξ]
      all_goals
        exact @fun a e => hq2 ((eq_of_nearBond_eq hodd (k := m) (by omega) (near2 (memS a).1) hq
          (congrArg Subtype.val e)) ▸ (memS a).1)
  have core := hcore (↥s.free) (↥s'.free) (↥S) R.ballRadius (R.coupling * lam / 8) R.params.rt A o (R.coupling * lam)
    C₁ s.bondDist s'.bondDist Ψ Ψ' K K' R.barrierFn j j' hρ hm8 hrt hp D D'
    inj inj' hd' g.convex g.convex' g.standingConstraints g.expansions' (by linarith) g.gradNorm_le g.gradNorm_le'
    (innerPart R.params.side (m / 4) S) F₀ (fun _ => Bd) (hF.comp (measurable_indexedCoords S))
    (fun ξ ξ' h => hFr _ _ fun q hq => by
      unfold indexedCoords; by_cases hqS : q ∈ S
      · rw [dif_pos hqS, dif_pos hqS]; exact h ⟨q, hqS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      · rw [dif_neg hqS, dif_neg hqS])
    (fun ξ ξ' h h' => hFo _ _ (hballs ξ h) (hballs ξ' h'))
    (fun ξ hξ a => by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm hBd fun e he => ?_
      rw [Real.norm_eq_abs, ContinuousLinearMap.comp_apply]
      have c1 := g.convex.smooth; have c2 := g.convex'.smooth
      have d1 : DifferentiableAt ℝ (fun ζ => Ψ (pushforwardFieldCLM j ζ)) ξ :=
        (c1.comp (pushforwardFieldCLM j).contDiff).differentiable (by norm_num) ξ
      have d2 : DifferentiableAt ℝ (fun ζ => Ψ' (pushforwardFieldCLM j' ζ)) ξ :=
        (c2.comp (pushforwardFieldCLM j').contDiff).differentiable (by norm_num) ξ
      change |fderiv ℝ _ ξ (bondVariation a e)| ≤ Bd
      rw [fderiv_fun_sub d2 d1, _root_.sub_apply, fderiv_comp_clm c1, fderiv_comp_clm c2, abs_sub_comm]
      simp only [pushforwardFieldCLM_apply, pushforwardField_bondVariation j inj, pushforwardField_bondVariation j' inj']
      exact g.fderiv_close _ _ (inBalls_of_norm_lt s (pushforwardField_mem_openPolyball hρ j inj hξ))
        (inBalls_of_norm_lt s' (pushforwardField_mem_openPolyball hρ j' inj' hξ))
        (nearExt ξ) a.1 (memS a).2 (memS' a) (memS a).1 e he)
  rw [funext (read s Y hS), funext (read s' Y' hS'), weightedMean_eq_ballExpectation g.eventuallyEq,
    weightedMean_eq_ballExpectation g.eventuallyEq']
  refine core.trans ?_
  have hoff : ∀ {N : ℕ} [NeZero N] (v : ChartSetting R N) (Z : TorusSite N) (jv : ↥S → v.free),
    (∀ a, (jv a).1 = nearBond R.params.side Z a.1) → S = nearFreeIndices v Z (m / 2) → ∀ a ∈ innerPart R.params.side
    (m / 4) S, ∀ b, b ∉ Finset.univ.image jv → (((m / 2 + 1 - m / 4 : ℕ) : ℝ)) ≤ v.bondDist (jv a) b := by
    intro N _ v Z jv hjv hv a ha b hb; have haq := (Finset.mem_filter.mp ha).2
    have h1 : m / 2 + 1 ≤ _root_.YangMills.Construction.TorusFields.supDist Z (bondBlock (R := R) b.1) :=
      Nat.succ_le_of_lt (lt_of_not_ge fun hle => hb (by
        obtain ⟨q, hq, e⟩ := exists_nearIndex_of_supDist_le hodd b hle; rw [← hv] at hq
        exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, Subtype.ext ((hjv ⟨q, hq⟩).trans e)⟩))
    have h2 : _root_.YangMills.Construction.TorusFields.supDist Z (bondBlock (R := R) (jv a).1) ≤ m / 4 := by
      rw [hjv, bondBlock_nearBond hodd (memS a).1.2]; exact TorusFields.supDist_add_le_of_offsetInBox Z haq.1
    have h3 := _root_.YangMills.Construction.TorusFields.supDist_triangle Z (bondBlock (R := R) (jv a).1) (bondBlock (R := R) b.1)
    have h4 : m / 2 + 1 - m / 4 ≤ _root_.YangMills.Construction.TorusFields.supDist (bondBlock (R := R) (jv a).1) (bondBlock (R := R) b.1) := by omega
    simp only [ChartSetting.bondDist, bondBlockDist]; exact_mod_cast h4
  have K0 := kernel_nonneg hρ g.convex; have K0' := kernel_nonneg hρ g.convex'
  have hAm := mul_nonneg hA (div_nonneg hx.le (by norm_num : (0 : ℝ) ≤ 8))
  have s1 := sum_restrictedGradBound_le D K0 (j := j) (innerPart R.params.side (m / 4) S) (ρ := R.ballRadius)
    (c := R.coupling * lam) (C₁ := C₁) (κ := R.params.rt)
    (Wb := Wb) hrt hρ.le hC₁ hAm g.standingConstraints (hoff s Y j (fun _ => rfl) hS) (fun a => hW (j a))
  have s2 := sum_restrictedGradBound_le D' K0' (j := j') (innerPart R.params.side (m / 4) S) (ρ := R.ballRadius)
    (c := R.coupling * lam) (C₁ := C₁)
    (κ := R.params.rt) (Wb := Wb) hrt hρ.le hC₁ hAm g.expansions' (hoff s' Y' j' (fun _ => rfl) hS') (fun a => hW' (j' a))
  have b3 : ∑ a ∈ innerPart R.params.side (m / 4) S, ∑ a' : ↥S, Bd * Real.exp (-(R.params.rt * s.bondDist (j a) (j a'))) ≤
      ((innerPart R.params.side (m / 4) S).card : ℝ) * (Bd * Wb) := by
    refine (Finset.sum_le_card_nsmul _ _ (Bd * Wb) (fun a _ => ?_)).trans (le_of_eq (by rw [nsmul_eq_mul]))
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left (le_trans ?_ (hW (j a))) hBd
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image j))
      fun _ _ _ => (Real.exp_pos _).le)
    rw [Finset.sum_image inj.injOn]; refine Finset.sum_le_sum fun a' _ => Real.exp_le_exp.mpr ?_
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (LocalCalculus.pseudoMetric_nonneg D _ _))
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) b3) (show 0 ≤ 4 * R.ballRadius * (1 + A) * o by positivity)
theorem total_bound_le {rt ρ A lam x G₀ Wb G W4 z Bd o D mR : ℝ} (hrt : 0 ≤ rt) (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (hlam : 0 ≤ lam) (hx : 1 ≤ x) (hG₀ : 0 ≤ G₀) (hWb : 0 ≤ Wb) (hW4 : 0 ≤ W4) (ho : 0 ≤ o)
    (hG : G = ρ * A * lam / 8 + G₀ + lam * ρ) (hm0 : 0 ≤ mR) (hmD : mR ≤ 4 * D)
    (hz0 : 0 ≤ z) (hz : z ≤ (mR + 1) ^ 4 * W4) (hBd : Bd = Real.exp (-(4 * rt * mR)))
    (hN : (4 * ρ * (1 + A) * (2 * G + 1) * Wb * W4) * x ^ 1 * (mR + 1) ^ 4 * Real.exp (-(rt / 16 * mR)) ≤ 1) :
    4 * ρ * (1 + A) * o * (2 * boundaryContribution rt ρ (A * (x * lam / 8)) (G₀ * x + x * lam * ρ) Wb D z +
        z * (Bd * Wb)) ≤ o * Real.exp (-(rt * mR / 2 ^ 3)) := by
  let ε := Real.exp (-(rt / 16 * mR)) * Real.exp (-(rt * mR / 2 ^ 3))
  have he : 0 ≤ ε := by unfold ε; positivity
  have h1 : Real.exp (-(3 / 4 * rt * D)) ≤ ε := by
    unfold ε
    rw [← Real.exp_add, Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left hmD hrt]
  have h2 : Bd ≤ x * ε := by
    refine le_trans ?_ (le_mul_of_one_le_left he hx); unfold ε
    rw [hBd, ← Real.exp_add, Real.exp_le_exp]; linarith only [mul_nonneg hrt hm0]
  let P := (mR + 1) ^ 4 * W4
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  calc
    _ ≤ 4 * ρ * (1 + A) * o * (2 * (P * ((ρ * (A * (x * lam / 8)) + (G₀ * x + x * lam * ρ)) * ε * Wb)) +
          P * (x * ε * Wb)) := by
      unfold boundaryContribution P; gcongr
    _ = (o * Real.exp (-(rt * mR / 2 ^ 3))) *
        ((4 * ρ * (1 + A) * (2 * G + 1) * Wb * W4) * x ^ 1 * (mR + 1) ^ 4 * Real.exp (-(rt / 16 * mR))) := by
      unfold P ε; rw [hG]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hN
theorem localMeansClose (hconv : SettingsUniformlyConvex) (hgrad : SettingGradientsClose)
    (hcore : SharedMarginalMeanBound) (htie : ChartPotentialConvex)
    (hnum : PolynomialBelowExponential) : LocalMeansClose := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hconv hgrad) ?_
  rintro T hT ⟨⟨C, y₁, hC, H1⟩, ⟨y₂, H2⟩⟩; have hrt0 := hT.rt_pos; have hσ := hT.σ_pos
  have hLpos : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  have hlam : 0 < T.lam := hT.chain.2.2.1; let ρ := T.threshold / 64
  have hρ0 : 0 < ρ := by unfold ρ; positivity
  let A := 8 * (4 * (T.side : ℝ) ^ 4 * (2 / (1 - Real.exp (-T.rt / 4))) ^ 4) * C / T.lam + 1
  have hA0 : 0 ≤ A := by unfold A; positivity
  let Wb := 4 * (T.side : ℝ) ^ 4 * (2 / (1 - Real.exp (-(T.rt / 4) / 4))) ^ 4
  have hWb0 : 0 ≤ Wb := by unfold Wb; positivity
  let G₀ := max C (T.lam * ρ); have hG₀0 : 0 ≤ G₀ := hC.le.trans (le_max_left _ _)
  let G := ρ * A * T.lam / 8 + G₀ + T.lam * ρ; let W4 := (T.side : ℝ) ^ 4 * 4
  have hW40 : 0 ≤ W4 := by unfold W4; positivity
  obtain ⟨y₃, hy₃, N⟩ := hnum (4 * ρ * (1 + A) * (2 * G + 1) * Wb * W4) (T.rt / 16) (4 * T.side) 1 4
    (by positivity) (by positivity)
  refine ⟨max T.floorMin (max y₁ (max y₂ y₃)), fun y hy R hOT n n' _ _ hn hn' s s' Y Y' m hs hs' hag hr u u'
    hal F o hF hFr hFo => ?_⟩
  simp only [max_le_iff] at hy
  obtain ⟨-, hy1, hy2, hy3'⟩ := hy; have hy3 := hy3'.trans hOT.le_coupling
  have hx1 : 1 ≤ R.coupling := hy₃.trans hy3; have hx0 : 0 < R.coupling := by linarith
  have hL := hOT.side_eq; have hRrt := hOT.rt_eq
  have hRσ := hOT.threshold_eq
  have hodd : Odd R.params.side := by rw [hL]; exact hT.L_odd
  have hRρ : R.ballRadius = ρ := hOT.step_ballRadius_eq
  have hρR : 0 < R.ballRadius := by rw [hRρ]; exact hρ0
  have hcut := hOT.cutoff_at_ball hT; have hx : 0 < R.coupling * T.lam := by positivity
  have hOff : R.params.offDiagonalBound T.lam C = A :=
    by simp only [StepParameters.offDiagonalBound, StepParameters.blockBondBound, hL, hRrt, A]
  have hWs : ∀ {N : ℕ} [NeZero N] (v : ChartSetting R N) (b : v.free),
      ∑ b', Real.exp (-(R.params.rt / 4 * v.bondDist b b')) ≤ Wb := by
    intro N _ v b; unfold Wb
    rw [← hL, hRrt]; exact sum_exp_bondDist_le v (by positivity) b
  have ho : 0 ≤ o := by
    have hz : CoordsInBalls R (0 : NearBondIndex → EuclideanSpace ℝ (Fin 3)) := fun q =>
      le_of_eq_of_le (coordNorm_eq_norm _) (by simpa using hρR.le)
    simpa using hFo 0 0 hz hz
  let Bd := Real.exp (-(4 * T.rt * m)); have hBd0 : 0 ≤ Bd := (Real.exp_pos _).le
  have hG₀x : C * R.coupling ≤ G₀ * R.coupling := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
  have hcC : R.coupling * T.lam * R.ballRadius ≤ G₀ * R.coupling := by
    rw [hRρ, mul_assoc, mul_comm R.coupling]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le
  have hC₁0 : 0 ≤ G₀ * R.coupling := by positivity
  have hkr : (R.range : ℝ) / (2 ^ 8 * T.side) ≤ m := by
    refine le_trans ?_ hr; have hrn : (0 : ℝ) ≤ R.range := Nat.cast_nonneg _
    have h4 : (4 : ℝ) * T.side ≤ 2 ^ 8 * T.side := by nlinarith
    exact div_le_div_of_nonneg_left hrn (by positivity) h4
  have firstBound : ∀ {N : ℕ} [NeZero N] (v : ChartSetting R N) (w : FreeCoords v.free → ℝ) (P : BondField v.free → ℝ),
      v.HasFullDecay w T.lam C → (∀ η, v.InBalls η → P =ᶠ[nhds η] w) →
      ∀ η : BondField v.free, (∀ b, ‖η b‖ < R.ballRadius) → ∀ b, bondGradNorm P b η ≤ G₀ * R.coupling := by
    intro N _ v w P hw he η hη b; have hin := inBalls_of_norm_lt v hη
    exact bondGradNorm_le_of_fderiv (he η hin) hC₁0 fun X hX => (hw.first η hin b X hX).trans hG₀x
  have base (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : ∃ Ψ Ψ' K K', ComparablePotentials s s' Y Y' m T.lam (G₀ * R.coupling) Bd A
      (s.partPotential ν) (s'.partPotential ν) Ψ Ψ' K K' := by
    have cs := (H1 y hy1 R hOT n hn s hs).2 ν h0 h1
    have cs' := (H1 y hy1 R hOT n' hn' s' hs').2 ν h0 h1
    have hσR : 0 < R.params.threshold := by rw [hRσ]; exact hσ
    have hrtR : 0 < R.params.rt := by rw [hRrt]; exact hrt0
    obtain ⟨Ψ, K, e, c, -, r⟩ := htie R T.lam C hσR hrtR hx0 hlam n s _ cs
    obtain ⟨Ψ', K', e', c', -, r'⟩ := htie R T.lam C hσR hrtR hx0 hlam n' s' _ cs'; rw [hOff] at r r'
    refine ⟨Ψ, Ψ', K, K', e, e', c, c', r, r', firstBound s _ Ψ cs e, firstBound s' _ Ψ' cs' e', ?_⟩
    intro η η' hη hη' hn₂ q h h' hq X hX; rw [(e η hη).fderiv_eq, (e' η' hη').fderiv_eq]
    exact ((H2 y hy2 R hOT n n' hn hn' s s' Y Y' m m η η' hs hs' hag le_rfl hkr hn₂ hη hη' q h h' X hq hX).2 hr ν h0 h1)
  have compare : ∃ Ψ Ψ' K K', ComparablePotentials s s' Y Y' m T.lam (G₀ * R.coupling) Bd A u u' Ψ Ψ' K K' := by
    induction hal with
    | part_potential ν a b => exact base ν a b
    | restrict v X X' u u' a b hX _ ih =>
      obtain ⟨Ψ, Ψ', K, K', g⟩ := ih
      exact ⟨_, _, _, _, ComparablePotentials.restrict hρR hx hC₁0 hcC hBd0 hag.free_iff g a b hX⟩
  obtain ⟨Ψ, Ψ', K, K', g⟩ := compare
  have hFr' : DependsWithin R.params.side (m / 4) F := by rw [hL]; exact hFr
  have pb := abs_sub_weightedMean_le hcore hodd hρR hx (by rw [hRrt]; exact hrt0.le) hcut hag hBd0
    (by positivity) hA0 g (hWs s) (hWs s') hF hFr' hFo ho
  refine pb.trans ?_
  have hzw : (((innerPart R.params.side (m / 4) (nearFreeIndices s Y (m / 2))).card : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) ^ 4 * W4 := by
    unfold W4; rw [← hL]
    have hsize : (nearFreeIndices s Y (m / 2)).card ≤ (m + 1) ^ 4 * (R.params.side ^ 4 * 4) := by
      refine (Finset.card_filter_le _ _).trans ?_
      have hb : (boxOffsets (m / 2)).card = (2 * (m / 2) + 1) ^ 4 := TorusMetric.card_symmetricIntegerBox _
      rw [Finset.card_product, Finset.card_product, card_centredCube hodd, hb, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    refine le_trans (b := ((nearFreeIndices s Y (m / 2)).card : ℝ)) ?_ (by exact_mod_cast hsize)
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_coe _)))
  have hmD : (m : ℝ) ≤ 4 * (((m / 2 + 1 - m / 4 : ℕ)) : ℝ) := by
    exact_mod_cast (show m ≤ 4 * (m / 2 + 1 - m / 4) by omega)
  rw [hRρ, hRrt]
  exact total_bound_le hrt0.le hρ0.le hA0 hlam.le hx1 hG₀0 hWb0 hW40 ho rfl (Nat.cast_nonneg m) hmD
    (Nat.cast_nonneg _) hzw rfl (N R.coupling hy3 m hr)
end LocalMeans

namespace ChartPotential
/-- Split the weighted entry into the row controlled by convexity and a summable kernel. -/
theorem weighted_entry_le {m A d : ℝ} (hm : 0 ≤ m) (hA : m ≤ A) :
    m * Real.exp d ≤ m * (Real.exp (2 * d) - 1) + A * Real.exp (-d) := by
  have h : Real.exp d ≤ (Real.exp (2 * d) - 1) + Real.exp (-d) := by
    rw [two_mul, Real.exp_add]
    linarith only [Real.add_one_le_exp d, Real.add_one_le_exp (-d), sq_nonneg (Real.exp d - 1)]
  refine (mul_le_mul_of_nonneg_left h hm).trans ?_
  rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)
end ChartPotential
open ChartPotential ConvexMeasures.LocalCovariance in
theorem chartPotentialConvex_of_extension : ChartPotentialConvex := by
  intro R lam C hσ hrt hx hlam n _ s u hs
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold (by positivity)
  have balls (η : BondField s.free) : s.InBalls η ↔ ∀ b, ‖η b‖ ≤ R.ballRadius := by
    simp only [ChartSetting.InBalls, ClusterExpansionOfAStep.coordNorm_eq_norm]
  obtain ⟨U, hUo, hUb, hUc⟩ := hs.contDiffOn_nhds
  obtain ⟨Ψ, hΨ, hΨe⟩ := BallExtensions.contDiffExtensionNearBalls_holds s.free R.ballRadius 3 u U hρ hUo
      (fun η h => hUb η ((balls η).mpr h)) (by exact_mod_cast hUc)
  have hΨ3 : ContDiff ℝ 3 Ψ := by exact_mod_cast hΨ
  obtain ⟨M, hM, hMC, hMr⟩ := hs.decay; set K : s.free → s.free → ℝ := fun b b' => min (M b b') (M b' b) with hK
  have hgerm : ∀ η : BondField s.free, s.InBalls η → Ψ =ᶠ[nhds η] u := fun η h => hΨe η ((balls η).mp h)
  have hfac (b b' : s.free) : 0 ≤ Real.exp (2 * R.params.rt * s.bondDist b b') - 1 := by
    have : 0 ≤ 2 * R.params.rt * s.bondDist b b' := mul_nonneg (by positivity) (Nat.cast_nonneg _)
    linarith [Real.add_one_le_exp (2 * R.params.rt * s.bondDist b b')]
  have hKrow (b) : ∑ b', K b b' * (Real.exp (2 * R.params.rt * s.bondDist b b') - 1) ≤ R.coupling * lam / 8 := by
    refine le_trans (Finset.sum_le_sum fun b' _ => ?_) (hMr b)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hfac b b')
  have hc : IsUniformlyConvexDecaying R.ballRadius (R.coupling * lam / 8) R.params.rt s.bondDist Ψ K := by
    refine ⟨hΨ3, @fun η hη v => ?_, @fun η hη b b' e e' => ?_, @fun b b' => ?_, hKrow⟩
    · have hη' : s.InBalls η := (balls η).mpr fun b => (hη b).le
      rw [secondDerivAlong_eq_fderiv_fderiv hΨ3, (hgerm η hη').fderiv.fderiv_eq]
      exact le_of_eq_of_le (b := R.coupling * lam / 4 * ∑ b, ‖v b‖ ^ 2) (by ring) (hs.hessian_ge η hη' v)
    · have hη' : s.InBalls η := (balls η).mpr fun b => (hη b).le
      rw [secondDerivAlong_eq_fderiv_fderiv hΨ3, (hgerm η hη').fderiv.fderiv_eq, mul_right_comm]
      refine UnitSphereBounds.abs_bilinear_single_le (fderiv ℝ (fderiv ℝ u) η) b' b ?_ e' e
      refine @fun X' X hX' hX => le_min ?_ (hM η hη' b' b X' X hX' hX)
      rw [((hs.smooth η hη').isSymmSndFDerivAt (by simp; norm_num)).eq (Pi.single b' X') (Pi.single b X)]
      exact hM η hη' b b' X X' hX hX'
    · simp only [hK]; rw [min_comm (M b b') (M b' b)]
  have hKC (b b') : K b b' ≤ C * R.coupling := (min_le_left _ _).trans (hMC b b')
  refine ⟨Ψ, K, hgerm, hc, hKC, ?_⟩; have hK0 := BallLaws.kernel_nonneg hρ hc
  intro b; have hCx : 0 ≤ C * R.coupling := (hK0 b b).trans (hKC b b)
  have hgeom : ∑ b', Real.exp (-(R.params.rt * s.bondDist b b')) ≤ R.params.blockBondBound := LocalMeans.sum_exp_bondDist_le s hrt b
  have hterm (b' : s.free) : K b b' * Real.exp (R.params.rt * s.bondDist b b') ≤ C * R.coupling *
    Real.exp (-(R.params.rt * s.bondDist b b')) + K b b' * (Real.exp (2 * R.params.rt * s.bondDist b b') - 1) := by
    rw [add_comm, mul_assoc 2]; exact weighted_entry_le (hK0 b b') (hKC b b')
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => mul_nonneg (hK0 b j) (Real.exp_pos _).le)).trans ?_
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hgeom hCx) (hKrow b)).trans_eq ?_
  unfold StepParameters.offDiagonalBound; field_simp
end YangMills.Construction.ClusterExpansionOfAStep
end
