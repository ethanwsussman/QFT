import YangMills.Foundations.Analysis.CoordinateJetScaling
import YangMills.Minimizers.Chains.DecayOnATorusForm
noncomputable section
open scoped Quaternion Topology
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
def siteSupDist {j : ℕ} (y z : F.Site j) : ℕ := Finset.univ.sup fun i => ((y i - z i).valMinAbs).natAbs
theorem siteSupDist_add_coords_le {j : ℕ} (y : F.Site j) (u : Fin 4 → ℤ) {r : ℕ}
    (hu : WithinRadius r u) : siteSupDist (y + siteOfCoords j u) y ≤ r := by
  refine Finset.sup_le fun i _ => ?_
  have hi := hu i; rw [Int.abs_eq_natAbs] at hi
  simpa only [Pi.add_apply, add_sub_cancel_left, siteOfCoords] using
    (BlockWeights.natAbs_valMinAbs_intCast_le (m := F.period j i) (u i)).trans (by exact_mod_cast hi : (u i).natAbs ≤ r)
def bondSpan {j k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4) : ℕ :=
  max (Finset.univ.sup fun l : Fin k => siteSupDist y (c l).1)
    (Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => siteSupDist (c l).1 (c l').1)
theorem bondSpan_le_twice_of_radius {j k R : ℕ} {y : F.Site j} {c : Fin k → F.Site j × Fin 4}
    (hsym : ∀ u v : F.Site j, siteSupDist u v = siteSupDist v u) (htri : ∀ u v w : F.Site j, siteSupDist u w ≤
    siteSupDist u v + siteSupDist v w) (h : ∀ l, siteSupDist y (c l).1 ≤ R) : bondSpan y c ≤ 2 * R := by
  refine max_le (Finset.sup_le fun l _ => (h l).trans (by omega)) ?_
  refine Finset.sup_le fun i _ => Finset.sup_le fun l _ => ?_
  have hdist := htri (c i).1 y (c l).1; rw [hsym (c i).1 y] at hdist
  simpa only [two_mul] using hdist.trans (add_le_add (h i) (h l))
theorem bondSpan_ge_siteSupDist {j k : ℕ} (y : F.Site j)
    (c : Fin k → F.Site j × Fin 4) (l : Fin k) : siteSupDist y (c l).1 ≤ bondSpan y c :=
  le_max_of_le_left (Finset.le_sup (f := fun l => siteSupDist y (c l).1) (Finset.mem_univ l))
theorem bondSpan_ge_pairwise_siteSupDist {j k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4)
    (i i' : Fin k) : siteSupDist (c i).1 (c i').1 ≤ bondSpan y c := le_max_of_le_right
    ((Finset.le_sup (f := fun i' => siteSupDist (c i).1 (c i').1) (Finset.mem_univ i')).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun i' => siteSupDist (c i).1 (c i').1) (Finset.mem_univ i)))
def bondSpread {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) :
    F.Site j → Fin 4 → imaginaryQuaternions :=
  fun y i => ∑ l, if c l = (y, i) then τ l • X l else 0
def leftTranslate {j : ℕ} (v : F.Site j → Fin 4 → imaginaryQuaternions) (W : F.GaugeField j) : F.GaugeField j :=
  fun y i => expUnit (v y i) * W y i
namespace FrameCurves
def bondSpreadCLM {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (y : F.Site j)
    (i : Fin 4) : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (if c l = (y, i) then X l else 0)
theorem bondSpreadCLM_apply {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (y : F.Site j) (i : Fin 4) (τ : Fin k → ℝ) : bondSpreadCLM c X y i τ = bondSpread c X τ y i := by
  simp only [bondSpreadCLM, bondSpread, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp
theorem analyticAt_bondSpread {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (y : F.Site F.top) (i : Fin 4) : AnalyticAt ℝ (fun τ : Fin k → ℝ => bondSpread c X τ y i) 0 := by
  simpa only [← bondSpreadCLM_apply] using (bondSpreadCLM c X y i).analyticAt 0
end FrameCurves
theorem leftTranslate_bondSpread_add {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (v : Fin k → ℝ) (s t : ℝ) (W : F.GaugeField j) : leftTranslate (bondSpread c X ((s + t) • v)) W =
      leftTranslate (bondSpread c X (s • v)) (leftTranslate (bondSpread c X (t • v)) W) := by
  funext y i; simp only [leftTranslate, ← FrameCurves.bondSpreadCLM_apply, map_smul]
  rw [expUnit_line_add, mul_assoc]
theorem leftTranslate_bondSpread_at_zero {j k : ℕ} (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) (W : F.GaugeField j) : leftTranslate (bondSpread c X 0) W = W := by
  funext y i; simp [leftTranslate, bondSpread, expUnit_at_zero]
def bondDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ} (G : F.GaugeField j → E)
    (W : F.GaugeField j) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) : E :=
  iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0 (fun l => Pi.single l 1)
theorem iteratedFDeriv_sub_const_eq_of_ne_zero {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} (hk : k ≠ 0) (f : E → G) (a : G) : iteratedFDeriv ℝ k
    (fun x => f x - a) = iteratedFDeriv ℝ k f := iteratedFDeriv_sub_const (f := f) (Nat.one_le_iff_ne_zero.mpr hk) a
theorem bondDeriv_sub_const_of_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ}
    (hk : k ≠ 0) (G : F.GaugeField j → E) (a : E) (W : F.GaugeField j) (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) : bondDeriv (fun V => G V - a) W c X = bondDeriv G W c X := by
  unfold bondDeriv; rw [iteratedFDeriv_sub_const_eq_of_ne_zero hk]
theorem bondDeriv_eq_iteratedFDeriv_of_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ}
    {G : F.GaugeField j → E} {W : F.GaugeField j} {c : Fin k → F.Site j × Fin 4} {X : Fin k → imaginaryQuaternions}
    {g : (Fin k → ℝ) → E} (h : (fun τ => G (leftTranslate (bondSpread c X τ) W)) =ᶠ[𝓝 0] g) :
    bondDeriv G W c X = iteratedFDeriv ℝ k g 0 (fun l => Pi.single l 1) := by
  rw [bondDeriv, (h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

theorem bondDeriv_sum_sub_of_eventuallyEq {ι κ : Type*} {j k : ℕ} {G : F.GaugeField j → ℝ}
    {W : F.GaugeField j} {c : Fin k → F.Site j × Fin 4} {X : Fin k → imaginaryQuaternions}
    {I : Finset ι} {J : Finset κ} {P : ι → F.GaugeField j → ℝ} {Q : κ → F.GaugeField j → ℝ}
    (h : (fun τ => G (leftTranslate (bondSpread c X τ) W)) =ᶠ[𝓝 0]
      fun τ => (∑ i ∈ I, P i (leftTranslate (bondSpread c X τ) W)) - ∑ i ∈ J, Q i (leftTranslate (bondSpread c X τ) W))
    (hP : ∀ i ∈ I, ContDiffAt ℝ k (fun τ => P i (leftTranslate (bondSpread c X τ) W)) 0)
    (hQ : ∀ i ∈ J, ContDiffAt ℝ k (fun τ => Q i (leftTranslate (bondSpread c X τ) W)) 0) :
    bondDeriv G W c X = (∑ i ∈ I, bondDeriv (P i) W c X) - ∑ i ∈ J, bondDeriv (Q i) W c X := by
  rw [bondDeriv_eq_iteratedFDeriv_of_eventuallyEq h]
  let f := fun τ => ∑ i ∈ I, P i (leftTranslate (bondSpread c X τ) W)
  let g := fun τ => ∑ i ∈ J, Q i (leftTranslate (bondSpread c X τ) W)
  change iteratedFDeriv ℝ k (f - g) 0 (fun l => Pi.single l 1) = _
  rw [iteratedFDeriv_sub_apply (ContDiffAt.sum hP) (ContDiffAt.sum hQ), sub_apply]
  simp only [f, g, bondDeriv, iteratedFDeriv_fun_sum_apply hP, iteratedFDeriv_fun_sum_apply hQ, _root_.sum_apply]

theorem bondDeriv_eq_of_order_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (G : F.GaugeField j → E) (W : F.GaugeField j) (c : Fin 0 → F.Site j × Fin 4)
    (X : Fin 0 → imaginaryQuaternions) : bondDeriv G W c X = G W := by
  rw [bondDeriv, iteratedFDeriv_zero_apply, leftTranslate_bondSpread_at_zero]
theorem bondSpread_scale_parameters {j k : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (s t : Fin k → ℝ) : bondSpread c (fun i => s i • X i) t = bondSpread c X (fun i => s i * t i) := by
  funext y b; refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : c i = (y, b) <;> simp [h, smul_smul, mul_comm]
theorem bondDeriv_scale_directions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j k : ℕ} (G : F.GaugeField j → E) (W : F.GaugeField j) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (s : Fin k → ℝ) :
    bondDeriv G W c (fun i => s i • X i) = (∏ i, s i) • bondDeriv G W c X := by
  simp only [bondDeriv, bondSpread_scale_parameters]
  exact CoordinateJetScaling.fullJet_diag (fun t => G (leftTranslate (bondSpread c X t) W)) s
theorem bondDeriv_scale_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (G : F.GaugeField j → E) (W : F.GaugeField j) (c : Fin 2 → F.Site j × Fin 4) (X Y : imaginaryQuaternions) (a b : ℝ) :
    bondDeriv G W c ![a • X, b • Y] = (a * b) • bondDeriv G W c ![X, Y] := by
  have eq : (fun i : Fin 2 => ![a, b] i • ![X, Y] i) = ![a • X, b • Y] := funext fun i => by fin_cases i <;> rfl
  simpa [eq, Fin.prod_univ_succ] using bondDeriv_scale_directions G W c ![X, Y] ![a, b]
def ContDiffThreeAlongBonds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (G : F.GaugeField j → E) (W : F.GaugeField j) : Prop := ∀ (k : ℕ) (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 3 (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0
def uniformField (F : BlockFrame) (j : ℕ) : F.GaugeField j := fun _ _ => 1
def IsSmallCurvature {j : ℕ} (s : ℝ) (X : F.GaugeField j) : Prop :=
  ∀ p : F.Site j × Fin 4 × Fin 4, p.2.1 < p.2.2 → plaquetteDefect X p < s
theorem eventually_isSmallCurvature_of_continuous_links {A : Type*} [TopologicalSpace A] {j : ℕ}
    [Finite (F.Site j)] (W : A → F.GaugeField j) (hW : ∀ y i, Continuous fun a => W a y i)
    {a₀ : A} {s : ℝ} (hsmall : IsSmallCurvature s (W a₀)) : ∀ᶠ a in 𝓝 a₀, IsSmallCurvature s (W a) := by
  unfold IsSmallCurvature
  refine Filter.eventually_all.mpr fun p => Filter.eventually_imp_distrib_left.mpr fun hp => ?_
  have h : Continuous fun t => plaquetteDefect (W t) p := by
    exact ((continuous_subtype_val.comp (BlockAverages.pathHolonomy_continuous_of_links W hW _ _)).sub
      continuous_const).norm
  exact h.continuousAt.eventually_lt continuousAt_const (hsmall p hp)
theorem eventually_isSmallCurvature_of_bondSpread {j k : ℕ} [Finite (F.Site j)] {s : ℝ} {W : F.GaugeField j}
    (hW : IsSmallCurvature s W) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) :
    ∀ᶠ τ : Fin k → ℝ in 𝓝 0, IsSmallCurvature s (leftTranslate (bondSpread c X τ) W) := by
  refine eventually_isSmallCurvature_of_continuous_links (fun τ => leftTranslate (bondSpread c X τ) W)
    (fun y i => ?_) (by simpa only [leftTranslate_bondSpread_at_zero] using hW)
  refine (TorusFields.continuous_expUnit.comp ?_).mul continuous_const
  simpa only [← FrameCurves.bondSpreadCLM_apply] using (FrameCurves.bondSpreadCLM c X y i).continuous
theorem uniformField_zero_defect {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (uniformField F j) p = 0 := by
  simp [plaquetteDefect, plaquetteHolonomy, pathHolonomy, linkValue, uniformField]

theorem uniformField_small {j : ℕ} {s : ℝ} (hs : 0 < s) : IsSmallCurvature s (uniformField F j) :=
  fun p _ => (uniformField_zero_defect p).symm ▸ hs
def translateField {j : ℕ} (h : F.Site j) (X : F.GaugeField j) : F.GaugeField j := fun y i => X (y - h) i
def bondsAt {j k : ℕ} (y : F.Site j) (h : Fin k → (Fin 4 → ℤ) × Fin 4) : Fin k → F.Site j × Fin 4 :=
  fun l => (y + siteOfCoords j (h l).1, (h l).2)
def cubicTorusFrame (L t n : ℕ) : BlockFrame := ⟨L, t, fun _ => n⟩
def IsCubicTorusAbove (L t n₀ : ℕ) (F : BlockFrame) : Prop :=
  F.blockSide = L ∧ F.depth = t ∧ ∃ n : ℕ, (∀ i, F.extent i = n) ∧ n₀ ≤ n * L
def AgreeOnBox {F' : BlockFrame} (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth)
    (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ) : Prop :=
  (∀ i, 2 * r + 2 < F.period F.depth i) ∧ (∀ i, 2 * r + 2 < F'.period F'.depth i) ∧ ∀ b, BondWithinRadius r b →
      W (y + siteOfCoords F.depth b.1) b.2 = W' (y' + siteOfCoords F'.depth b.1) b.2
abbrev LocalFamily : Type := (F : BlockFrame) → F.Site F.depth → F.GaugeField F.depth → ℝ
def subtractTrivial (f : LocalFamily) : LocalFamily := fun F y W => f F y W - f F y (uniformField F F.depth)
def hessianAtTrivial (f : LocalFamily) (L t n : ℕ) (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : ℝ :=
  bondDeriv (f (cubicTorusFrame L t n) 0) (uniformField _ _) (bondsAt 0 ![b, b']) ![X, X']
abbrev BondBilinearForm : Type :=
  (Fin 4 → ℤ) × Fin 4 → (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions → imaginaryQuaternions → ℝ
def IsLinearPotential (Fm : Fin 4 → Fin 4 → imaginaryQuaternions) (B : (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions) :
    Prop := ∃ (A : Fin 4 → Fin 4 → imaginaryQuaternions) (e : Fin 4 → imaginaryQuaternions),
    (∀ x μ, B (x, μ) = (∑ ν, (x ν : ℝ) • A μ ν) + e μ) ∧ ∀ μ ν, A ν μ - A μ ν = Fm μ ν
def IsAntisymmetricCurvature (Fm : Fin 4 → Fin 4 → imaginaryQuaternions) : Prop := ∀ μ ν, Fm μ ν = - Fm ν μ
abbrev LocalFamilySmooth (L t n₀ : ℕ) (σ : ℝ) (f : LocalFamily) : Prop := ∀ F, IsCubicTorusAbove L t n₀ F →
    ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth), IsSmallCurvature σ W → ContDiffThreeAlongBonds (f F y) W
abbrev LocalFamilyDecay (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) : Prop :=
    ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth) (k : ℕ)
    (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions), IsSmallCurvature σ W →
    1 ≤ k → k ≤ 3 → AreUnitVectors X →
    |bondDeriv (f F y) W c X| ≤ (if k = 3 then E₃ else E) / torusDecayFactor L δ (bondSpan y c)
abbrev LocalFamilyComparison (L t n₀ : ℕ) (σ δ E : ℝ) (f : LocalFamily) : Prop :=
    ∀ F F', IsCubicTorusAbove L t n₀ F → IsCubicTorusAbove L t n₀ F' →
    ∀ (y : F.Site F.depth) (y' : F'.Site F'.depth) (W : F.GaugeField F.depth)
      (W' : F'.GaugeField F'.depth) (r k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y' r → k ≤ 2 →
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X → |bondDeriv (subtractTrivial f F y) W (bondsAt y h) X -
        bondDeriv (subtractTrivial f F' y') W' (bondsAt y' h) X| ≤
      E / torusDecayFactor L δ r
structure IsRegularFamily (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) : Prop where
  smooth : LocalFamilySmooth L t n₀ σ f
  gauge_invariant : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
    (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature σ W → f F y (gaugeTransform γ W) = f F y W
  translation_invariant : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y h : F.Site F.depth)
    (W : F.GaugeField F.depth), IsSmallCurvature σ W → f F (y + h) (translateField h W) = f F y W
  decay : LocalFamilyDecay L t n₀ σ δ E E₃ f
  locality : LocalFamilyComparison L t n₀ σ δ E f
  flat_limit : ∃ q : BondBilinearForm,
    (∀ b b' X X', Filter.Tendsto (fun n => hessianAtTrivial f L t n b b' X X') Filter.atTop (𝓝 (q b b' X X'))) ∧
    ∀ Fm Fm' B B', IsAntisymmetricCurvature Fm → IsAntisymmetricCurvature Fm' →
      IsLinearPotential Fm B → IsLinearPotential Fm' B' →
      HasSum (fun p : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
        q p.1 p.2 (B p.1) (B' p.2)) 0
end YangMills.Construction.ColdStepAtMirrorFrames
end
