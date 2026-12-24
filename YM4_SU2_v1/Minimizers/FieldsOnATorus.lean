import YangMills.Foundations.Analysis.CoordinateJetScaling
import YangMills.Minimizers.Chains.LevelsAndFields
noncomputable section
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.TorusFields
open YangMills.Construction.BlockAverages
theorem isCompact_unitary_quaternion : IsCompact (unitary ℍ[ℝ] : Set ℍ[ℝ]) := isCompact_unitary
instance : MeasurableSpace UnitQuaternion := borel UnitQuaternion
instance : BorelSpace UnitQuaternion := ⟨rfl⟩
def haarUnit : Measure UnitQuaternion := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure haarUnit := ⟨Measure.haarMeasure_self⟩
instance : haarUnit.IsHaarMeasure := by unfold haarUnit; infer_instance
abbrev TorusSite (n : ℕ) : Type := Fin 4 → ZMod n
abbrev TorusField (n : ℕ) : Type := TorusSite n → Fin 4 → UnitQuaternion
abbrev TorusBond (n : ℕ) : Type := TorusSite n × Fin 4
variable {n : ℕ}
def unitStep (n : ℕ) (i : Fin 4) : TorusSite n := Pi.single i 1
def trivialField (n : ℕ) : TorusField n := fun _ _ => 1
def supDist (x y : TorusSite n) : ℕ := Finset.univ.sup fun i => ((x i - y i).valMinAbs).natAbs
def siteOfInt (z : Fin 4 → ℤ) : TorusSite n := fun i => (z i : ZMod n)
def holonomy (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : UnitQuaternion :=
  W x μ * W (x + unitStep n μ) ν * (W (x + unitStep n ν) μ)⁻¹ * (W x ν)⁻¹
def curvature (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : ℝ :=
  ‖((holonomy W x μ ν : UnitQuaternion) : ℍ[ℝ]) - 1‖
def plaquetteVertices (x : TorusSite n) (μ ν : Fin 4) : List (TorusSite n) :=
  [x, x + unitStep n μ, x + unitStep n ν, x + unitStep n μ + unitStep n ν]
theorem holonomy_eq_on_vertices {P : TorusSite n → Prop} {W W' : TorusField n}
    (hW : ∀ x i, P x → P (x + unitStep n i) → W x i = W' x i) {x : TorusSite n}
    {μ ν : Fin 4} (h : ∀ z ∈ plaquetteVertices x μ ν, P z) : holonomy W x μ ν = holonomy W' x μ ν := by
  simp only [plaquetteVertices, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have h₅ : P (x + unitStep n ν + unitStep n μ) := by rwa [add_right_comm]
  unfold holonomy; rw [hW x μ h₁ h₂, hW _ ν h₂ h₄, hW _ μ h₃ h₅, hW x ν h₁ h₃]
theorem curvature_eq_on_vertices {P : TorusSite n → Prop} {W W' : TorusField n}
    (hW : ∀ x i, P x → P (x + unitStep n i) → W x i = W' x i)
    {x : TorusSite n} {μ ν : Fin 4} (h : ∀ z ∈ plaquetteVertices x μ ν, P z) :
    curvature W x μ ν = curvature W' x μ ν := by unfold curvature; rw [holonomy_eq_on_vertices hW h]
def IsCold (s : ℝ) (W : TorusField n) : Prop := ∀ x μ ν, μ < ν → curvature W x μ ν < s
theorem isCold_trivialField_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : IsCold s (trivialField n) :=
  fun x μ ν _ => by simpa [curvature, holonomy, trivialField] using hs

def gaugeTransform (g : TorusSite n → UnitQuaternion) (W : TorusField n) : TorusField n :=
  fun x i => g x * W x i * (g (x + unitStep n i))⁻¹
def translate (u : TorusSite n) (W : TorusField n) : TorusField n := fun x i => W (x + u) i
structure TorusIsometry where
  axisPerm : Equiv.Perm (Fin 4)
  axisSign : Fin 4 → ℤ
  offset : Fin 4 → ℤ
  axisSign_unit : ∀ i, axisSign i = 1 ∨ axisSign i = -1
def TorusIsometry.mapSite (g : TorusIsometry) (x : TorusSite n) : TorusSite n :=
  fun i => (g.axisSign i : ZMod n) * x (g.axisPerm i) + (g.offset i : ZMod n)
private theorem TorusIsometry.axisSign_sq_zmod (g : TorusIsometry) (i : Fin 4) :
    (g.axisSign i : ZMod n) * (g.axisSign i : ZMod n) = 1 := by
  rcases g.axisSign_unit i with h | h <;> simp [h]

def TorusIsometry.siteEquiv (g : TorusIsometry) : TorusSite n ≃ TorusSite n where
  toFun := g.mapSite
  invFun y k := (g.axisSign (g.axisPerm.symm k) : ZMod n) *
    (y (g.axisPerm.symm k) - (g.offset (g.axisPerm.symm k) : ZMod n))
  left_inv x := funext fun i => by
    simp only [TorusIsometry.mapSite, Equiv.apply_symm_apply, add_sub_cancel_right]
    rw [← mul_assoc, g.axisSign_sq_zmod, one_mul]
  right_inv y := funext fun i => by
    simp only [TorusIsometry.mapSite, Equiv.symm_apply_apply]
    rw [← mul_assoc, g.axisSign_sq_zmod, one_mul, sub_add_cancel]

theorem TorusIsometry.mapSite_add_scaled_unitStep (g : TorusIsometry) (x : TorusSite n) (k : Fin 4) (a : ZMod n) :
    g.mapSite (x + a • unitStep n k) =
      g.mapSite x + ((g.axisSign (g.axisPerm.symm k) : ZMod n) * a) • unitStep n (g.axisPerm.symm k) := by
  funext i; by_cases hi : i = g.axisPerm.symm k
  · subst i; simp [TorusIsometry.mapSite, unitStep, Pi.smul_apply, smul_eq_mul, mul_add, add_assoc, add_comm]
  · have hperm : g.axisPerm i ≠ k := fun h => hi (by simpa using congrArg g.axisPerm.symm h)
    simp [TorusIsometry.mapSite, unitStep, Pi.smul_apply, hi, hperm]

def TorusIsometry.Transports (g : TorusIsometry) (W W' : TorusField n) : Prop :=
  ∀ x k, if g.axisSign (g.axisPerm.symm k) = 1 then W' (g.mapSite x) (g.axisPerm.symm k) = W x k
    else (W' (g.mapSite x - unitStep n (g.axisPerm.symm k)) (g.axisPerm.symm k))⁻¹ = W x k
def TorusIsometry.pullField (g : TorusIsometry) (W : TorusField n) : TorusField n := fun x k =>
  if g.axisSign (g.axisPerm.symm k) = 1 then W (g.mapSite x) (g.axisPerm.symm k)
  else (W (g.mapSite x - unitStep n (g.axisPerm.symm k)) (g.axisPerm.symm k))⁻¹

theorem TorusIsometry.pullField_of_transports {g : TorusIsometry} {W W' : TorusField n}
    (h : g.Transports W W') : g.pullField W' = W := funext fun x => funext fun k => by
  have hk := h x k; unfold pullField
  split_ifs at hk ⊢ <;> exact hk

theorem TorusIsometry.measurable_pullField (g : TorusIsometry) : Measurable (g.pullField (n := n)) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
  unfold pullField; split_ifs
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact continuous_inv.measurable.comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

theorem TorusIsometry.pullField_injective (g : TorusIsometry) : Function.Injective (g.pullField (n := n)) := by
  intro U U' h; funext y j; have hj := g.axisPerm.symm_apply_apply j
  have hs : Function.Surjective (g.mapSite (n := n)) := (g.siteEquiv (n := n)).surjective
  by_cases s : g.axisSign j = 1
  · obtain ⟨x, hx⟩ := hs y
    simpa only [pullField, hj, s, if_true, hx] using congrFun (congrFun h x) (g.axisPerm j)
  · obtain ⟨x, hx⟩ := hs (y + unitStep n j)
    simpa only [pullField, hj, s, if_false, hx, add_sub_cancel_right, inv_inj] using
      congrFun (congrFun h x) (g.axisPerm j)

theorem TorusIsometry.measurableEmbedding_of_transports {g : TorusIsometry} {Ψ : TorusField n → TorusField n}
    (hm : Measurable Ψ) (hc : ∀ W, g.Transports W (Ψ W)) : MeasurableEmbedding Ψ := by
  have hl : Function.LeftInverse g.pullField Ψ := fun W => TorusIsometry.pullField_of_transports (hc W)
  have hr : Function.Surjective Ψ := fun W' => ⟨g.pullField W', g.pullField_injective (hl _)⟩
  exact MeasurableEmbedding.of_measurable_inverse hm (by rw [hr.range_eq]; exact MeasurableSet.univ)
    g.measurable_pullField hl

def perturb {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ)
    (W : TorusField n) : TorusField n :=
  fun x i => expUnit (∑ l, if c l = (x, i) then σ l • X l else 0) * W x i
def mixedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (G : TorusField n → E)
    (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) : E :=
  iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => G (perturb c X σ W)) 0 (fun l => Pi.single l 1)
theorem perturb_scale_parameters {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (lam σ : Fin k → ℝ) (W : TorusField n) :
    perturb c (fun l => lam l • X l) σ W = perturb c X (fun l => lam l * σ l) W := funext fun x => funext fun i => by
  simp only [perturb]; congr 2
  refine Finset.sum_congr rfl fun l _ => ?_; split_ifs
  · rw [smul_smul, mul_comm]
  · rfl
theorem mixedDeriv_scale_directions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (G : TorusField n → E) (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (s : Fin k → ℝ) :
    mixedDeriv G W c (fun i => s i • X i) = (∏ i, s i) • mixedDeriv G W c X := by
  let f (t : Fin k → ℝ) := G (perturb c X t W)
  have e : (fun t : Fin k → ℝ => G (perturb c (fun i => s i • X i) t W)) = fun t => f (fun i => s i * t i) := funext fun t => by
    simp only [f, perturb_scale_parameters]
  unfold mixedDeriv; simpa only [e] using! CoordinateJetScaling.fullJet_diag f s
theorem mixedDeriv_scale_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : TorusField n → E) (W : TorusField n) (c : Fin 2 → TorusBond n) (X Y : imaginaryQuaternions) (a b : ℝ) :
    mixedDeriv G W c ![a • X, b • Y] = (a * b) • mixedDeriv G W c ![X, Y] := by
  have eq : (fun i : Fin 2 => ![a, b] i • ![X, Y] i) = ![a • X, b • Y] := funext fun i => by fin_cases i <;> rfl
  simpa [eq, Fin.prod_univ_succ] using mixedDeriv_scale_directions G W c ![X, Y] ![a, b]
def ContDiffThreeAt (G : TorusField n → ℝ) (W : TorusField n) : Prop := ∀ (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => G (perturb c X σ W)) 0
def supportDiam {k : ℕ} (y : TorusSite n) (c : Fin k → TorusBond n) : ℕ := max (Finset.univ.sup fun l : Fin k =>
    supDist y (c l).1) (Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => supDist (c l).1 (c l').1)
def OffsetInBox (r : ℕ) (h : Fin 4 → ℤ) : Prop := ∀ i, |h i| ≤ (r : ℤ)
theorem sum_natAbs_of_coordinate_step (S : Finset (Fin 4)) {i : Fin 4} {a b : Fin 4 → ℤ}
    (hi : i ∈ S) (hstep : (b i).natAbs + 1 = (a i).natAbs) (hfix : ∀ j ∈ S, j ≠ i → b j = a j) :
    (∑ j ∈ S, (b j).natAbs) + 1 = ∑ j ∈ S, (a j).natAbs := by
  have hrest : ∑ j ∈ S.erase i, (b j).natAbs = ∑ j ∈ S.erase i, (a j).natAbs :=
    Finset.sum_congr rfl fun j hj => congrArg Int.natAbs (hfix j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase S (fun j => (b j).natAbs) hi,
    ← Finset.add_sum_erase S (fun j => (a j).natAbs) hi, hrest]
  omega
def BondOffsetInBox (r : ℕ) (b : (Fin 4 → ℤ) × Fin 4) : Prop :=
  OffsetInBox r b.1 ∧ OffsetInBox r (b.1 + Pi.single b.2 1)
def fieldHaar (n : ℕ) [NeZero n] : Measure (TorusField n) :=
  Measure.pi fun _ : TorusSite n => Measure.pi fun _ : Fin 4 => haarUnit
instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (fieldHaar n) := by unfold fieldHaar; infer_instance
def plaquetteEnergy (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : ℝ :=
  1 - ((holonomy W x μ ν : UnitQuaternion) : ℍ[ℝ]).re
abbrev TorusPlaquette (n : ℕ) : Type := TorusSite n × Fin 4 × Fin 4
open Classical in
def plaquettesIn [NeZero n] (S : Finset (TorusSite n)) : Finset (TorusPlaquette n) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ ∀ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ S
def wilsonAction [NeZero n] (S : Finset (TorusSite n)) (W : TorusField n) : ℝ :=
  ∑ p ∈ plaquettesIn S, plaquetteEnergy W p.1 p.2.1 p.2.2
def readAtLevel (F : BlockFrame) (j : ℕ) (W : TorusField n) : F.GaugeField j :=
  fun x i => W (fun k => ((siteCoords x k : ℤ) : ZMod n)) i
open Classical in
def cellsOfSites (F : BlockFrame) (S : Finset (TorusSite n)) : Finset F.Cell :=
  S.image fun x => siteOfCoords F.top fun i => ((x i).cast : ℤ)
def torusFrame (L t n : ℕ) : BlockFrame := ⟨L, t, fun _ => n⟩
def actionAtLevel [NeZero n] (a : ℝ) (L : ℕ) : ℕ → Finset (TorusSite n) → TorusField n → ℝ
  | 0, S, W => wilsonAction S W
  | t + 1, S, W =>
    minimalAction a (cellsOfSites (torusFrame L t n) S) (t + 1) (readAtLevel (torusFrame L t n) (t + 1) W)
end YangMills.Construction.TorusFields
end
