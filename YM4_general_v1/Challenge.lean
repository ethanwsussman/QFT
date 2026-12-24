import Mathlib

/-! # Four-dimensional Wilson limits
The continuum limit on ℝ⁴ is subsequential. On a torus, the UV limit at each scale
is independent of the admissible rounding rule and bare coupling. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal ComplexConjugate Matrix
namespace YangMills

namespace WilsonOS
abbrev Point := Fin 4 → ℝ
abbrev Config (n : ℕ) := Fin n → Point
abbrev Test (n : ℕ) := Config n → ℂ
abbrev Family := (n : ℕ) → Test n → ℂ
abbrev Index (n : ℕ) := Fin n → Fin 4 → ℕ

variable {n : ℕ}
def partialDeriv (α : Index n) (f : Test n) : Test n :=
  (List.finRange n).foldr (fun i h => (List.finRange 4).foldr
    (fun μ g => (fun u x => lineDeriv ℝ u x (Pi.single i (Pi.single μ 1)))^[α i μ] g) h) f
def seminorm (k : ℕ) (f : Test n) : ℝ≥0∞ :=
  ⨆ (x : Config n) (α : Index n) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
    ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖partialDeriv α f x‖)

/-- Schwartz tests whose derivatives of every order vanish off U. -/
def FlatOutside (U : Set (Config n)) (f : Test n) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ k : ℕ, 1 ≤ k → seminorm k f < ⊤) ∧
    ∀ x ∉ U, ∀ α : Index n, partialDeriv α f x = 0
def Flat (f : Test n) := FlatOutside {x | Function.Injective x} f
def PositiveTime (f : Test n) := FlatOutside {x | Function.Injective x ∧ ∀ i, 0 < x i 3} f

def reflect (x : Point) : Point := ![x 0, x 1, x 2, -x 3]
def reflectConj (f : Test n) : Test n := fun x => conj (f fun i => reflect (x i))
def tensor (f : Fin n → Point → ℝ) : Test n := fun x => ∏ i, (f i (x i) : ℂ)
def reflectedProduct {p q : ℕ} (f : Test p) (g : Test q) : Test (p + q) :=
  fun z => reflectConj f (fun i => z (Fin.castAdd q i)) * g (fun j => z (Fin.natAdd p j))
abbrev Sequence := (n : ℕ) → Test n
def Admissible (Φ : Sequence) : Prop :=
  (∀ n, PositiveTime (Φ (n + 1))) ∧ {n | Φ n ≠ 0}.Finite
def pairing (S : Family) (Φ Ψ : Sequence) : ℂ :=
  ∑ᶠ p : ℕ × ℕ, S (p.1 + p.2) (reflectedProduct (Φ p.1) (Ψ p.2))
def translate (w : Point) (f : Test n) : Test n := fun x => f fun i => x i - w

/-- Euclidean distribution axioms inherited by a mixture of phases. -/
structure EuclideanAxioms (S : Family) : Prop where
  normalized : ∀ f : Test 0, S 0 f = f Fin.elim0
  linear : ∀ (n : ℕ) (f g : Test (n + 1)) (a b : ℂ), Flat f → Flat g →
    S (n + 1) (a • f + b • g) = a * S (n + 1) f + b * S (n + 1) g
  growth : ∃ (k : ℕ) (c C s : ℝ), 0 < k ∧ 0 < c ∧ 0 < C ∧ 0 < s ∧
    ∀ (n : ℕ) (f : Test (n + 1)), Flat f → ‖S (n + 1) f‖ ≤
      c * C ^ (n + 1) * ((n + 1).factorial : ℝ)^s * (seminorm (k * (n + 1)) f).toReal
  euclidean : ∀ (n : ℕ) (f : Test (n + 1)), Flat f →
    ∀ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ v : Point,
    S (n + 1) (fun x => f fun i => R⁻¹.mulVec (x i - v)) = S (n + 1) f
  permutation : ∀ (n : ℕ) (f : Test (n + 1)), Flat f → ∀ π : Equiv.Perm (Fin (n + 1)),
    S (n + 1) (fun x => f fun i => x (π i)) = S (n + 1) f
  reflectionReal : ∀ n (f : Test (n + 1)), Flat f → S (n + 1) (reflectConj f) = conj (S (n + 1) f)
  reflectionPositive : ∀ Φ, Admissible Φ → (pairing S Φ Φ).im = 0 ∧ 0 ≤ (pairing S Φ Φ).re

/-- The full Osterwalder–Schrader axioms, including clustering along spatial rays. -/
structure Axioms (S : Family) : Prop extends EuclideanAxioms S where
  cluster : ∀ Φ Ψ, Admissible Φ → Admissible Ψ → ∀ v : Point, v 3 = 0 → v ≠ 0 →
    Tendsto (fun t : ℝ => pairing S Φ (fun n => translate (t • v) (Ψ n))) atTop
      (𝓝 ((∑ᶠ n, S n (reflectConj (Φ n))) * ∑ᶠ n, S n (Ψ n)))
end WilsonOS

namespace Wilson
open WilsonOS (Point Family tensor Axioms EuclideanAxioms)
structure GaugeModel where
  Carrier : Type
  [group : Group Carrier]
  [topology : TopologicalSpace Carrier]
  [topologicalGroup : IsTopologicalGroup Carrier]
  [compact : CompactSpace Carrier]
  [t2 : T2Space Carrier]
  normalizedRealTrace : Carrier → ℝ
  lieDim : ℕ
  adjointCasimir : ℝ
attribute [instance] GaugeModel.group GaugeModel.topology GaugeModel.topologicalGroup
  GaugeModel.compact GaugeModel.t2
instance (G : GaugeModel) : MeasurableSpace G.Carrier := borel G.Carrier
instance (G : GaugeModel) : BorelSpace G.Carrier := ⟨rfl⟩
abbrev Site (N : ℕ) := Fin 4 → ZMod N
abbrev Field (G : GaugeModel) (N : ℕ) := Site N → Fin 4 → G.Carrier
abbrev Face (N : ℕ) := {p : Site N × Fin 4 × Fin 4 // p.2.1 < p.2.2}

variable (G : GaugeModel)
def oneLoop : ℝ := 24 * Real.pi ^ 2 / (11 * G.adjointCasimir)
def physicalSide (L m : ℕ) : ℝ := 2 * (L : ℝ) ^ m
abbrev siteCount (L m K : ℕ) : ℕ := 2 * L ^ (m + K)

/-- Lattice coordinates of the plaquette center, before rescaling. -/
def barycenter {N : ℕ} (p : Face N) (i : Fin 4) : ℝ :=
  let q := p.val
  ((q.1 i).val : ℝ) + (if i = q.2.1 then 1 / 2 else 0) + (if i = q.2.2 then 1 / 2 else 0)

def energy {N : ℕ} (U : Field G N) (p : Face N) : ℝ :=
  let (x, μ, ν) := p.val
  1 - G.normalizedRealTrace
    (U x μ * U (x + Pi.single μ 1) ν * (U (x + Pi.single ν 1) μ)⁻¹ * (U x ν)⁻¹)

def law (N : ℕ) [NeZero N] (β : ℝ) : Measure (Field G N) :=
  let ν : Measure G.Carrier := Measure.haarMeasure ⊤
  let μ := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => ν
  let w (U : Field G N) := Real.exp (-β * ∑ p : Face N, energy G U p)
  μ.withDensity fun U => ENNReal.ofReal (w U / ∫ V, w V ∂μ)

/-- Periodize the test on the physical torus with spacing L⁻ᴷ. -/
def smear (L m K : ℕ) [NeZero L] (f : Point → ℝ) (U : Field G (siteCount L m K)) : ℝ :=
  ∑ p : Face (siteCount L m K), energy G U p * ∑' z : Fin 4 → ℤ,
    f fun i => barycenter p i * (L : ℝ)^(-(K : ℤ)) + physicalSide L m * z i

def centeredMoment (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ} (f : Fin n → Point → ℝ) : ℝ :=
  let μ := law G (siteCount L m K) β
  ∫ U, ∏ i, (smear G L m K (f i) U - ∫ V, smear G L m K (f i) V ∂μ) ∂μ

/-- Calibration by two fixed bumps separated by three physical units. -/
def bump (x : Point) : ℝ := Real.smoothTransition (2 - ∑ i, ((32 / (6 / 5 : ℝ)) * x i)^2)
def translatedBump (x : Point) : ℝ := bump (x - Pi.single 0 3)
def fixedPhysicalLevel (g₀ : ℝ) : ℝ :=
  (3 * (G.lieDim : ℝ) * g₀^4 / Real.pi^4) * ∫ x : Point, ∫ y : Point,
    bump x * translatedBump y / (Real.sqrt (∑ i, (x i - y i)^2))^8
def couplingsAt (L M K : ℕ) [NeZero L] (g₀ : ℝ) : Set ℝ :=
  {g | 0 < g ∧ centeredMoment G L M K (g^2)⁻¹ ![bump, translatedBump] = fixedPhysicalLevel G g₀}
def bareCoupling (L M K : ℕ) [NeZero L] (g₀ : ℝ) : ℝ := sInf (couplingsAt G L M K g₀)

def Separated {n : ℕ} (f : Fin n → Point → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
    Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))

open Classical in
/-- Connected correlations from the moments by the moment–cumulant formula. -/
def connected (S : Family) {n : ℕ} (f : Fin n → Point → ℝ) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
      (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ),
    (-1 : ℝ)^(P.card - 1) * ((P.card - 1).factorial : ℝ) *
      ∏ B ∈ P, (S B.card (tensor fun i => f (B.orderEmbOfFin rfl i))).re

/-- The OS components cluster and almost surely have a nonzero connected four-point function. -/
def HasOSDecomposition (S : Family) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ : Measure Ξ) (T : Ξ → Family),
    IsProbabilityMeasure μ ∧ (∀ ξ, Axioms (T ξ)) ∧
    (∀ n (f : Fin n → Point → ℝ), Separated f →
      let X := fun ξ => T ξ n (tensor f)
      Integrable X μ ∧ S n (tensor f) = ∫ ξ, X ξ ∂μ) ∧
    ∀ᵐ ξ ∂μ, ∃ f : Fin 4 → Point → ℝ, Separated f ∧ connected (T ξ) f ≠ 0

/-- Taking volume first and taking a diagonal subsequence give the same moments. -/
def ContinuumLimitFor : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L : ℕ) → L₀ ≤ (L : ℕ) →
    ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
      let least (k : ℕ) (u : ℝ) := IsLeast (couplingsAt G L M k u) (bareCoupling G L M k u)
      let grows (b : ℕ → ℕ+) := Tendsto (fun j => physicalSide L (b j)) atTop atTop
      (∀ᶠ k in atTop, ∀ g₀ ∈ Ioo 0 δ, least k g₀) ∧
      ∀ g₀ ∈ Ioo 0 δ, let g (k : ℕ) := bareCoupling G L M k g₀
        ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : Family), StrictMono K ∧
          grows m ∧ (∀ j, grows (v j)) ∧ (∀ j, least (K j) g₀) ∧
          Tendsto (fun j => g (K j)^2 * (K j : ℝ) * Real.log (L : ℝ)) atTop (𝓝 (oneLoop G)) ∧
          (∀ n (f : Fin n → Point → ℝ), Separated f →
            let C (j : ℕ) (b : ℕ+) : ℂ := centeredMoment G L b (K j) (g (K j)^2)⁻¹ f
            let target := 𝓝 (S n (tensor f))
            ∃ z : ℕ → ℂ, (∀ j, Tendsto (C j ∘ v j) atTop (𝓝 (z j))) ∧
              Tendsto z atTop target ∧ Tendsto (fun j => C j (m j)) atTop target) ∧
          EuclideanAxioms S ∧ HasOSDecomposition S ∧
          (∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (tensor f)).re) ∧
          ∃ f : Fin 4 → Point → ℝ, Separated f ∧ 0 < connected S f
end Wilson

def Construction.Cumulants.mixedCumulant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → ℝ) : ℂ :=
  iteratedFDeriv ℂ n (fun t : Fin n → ℂ => Complex.log
    (∫ x, Complex.exp (∑ i, t i * (X i x : ℂ)) ∂μ)) 0 fun i => Pi.single i 1

def Construction.TestFunctions.euclidDistTorus {ℓ : ℝ} (x y : Fin 4 → AddCircle ℓ) : ℝ :=
  let proj (v : WilsonOS.Point) i := (v i : AddCircle ℓ)
  sInf ((fun v : WilsonOS.Point => Real.sqrt (∑ i, v i ^ 2)) '' (proj ⁻¹' {x - y}))

namespace GaugeGroups.IndependenceOfTheSide
open Construction.TestFunctions (euclidDistTorus)
abbrev UnitTorus : Type := Fin 4 → AddCircle (1 : ℝ)

structure IsUnitTuple {n : ℕ} (φ : Fin n → UnitTorus → ℝ) : Prop where
  bounded : ∃ B : ℝ, ∀ i x, |φ i x| ≤ B
  lipschitz : ∃ C : ℝ, ∀ i x y, |φ i x - φ i y| ≤ C * euclidDistTorus x y
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ x y, φ i x ≠ 0 → φ j y ≠ 0 →
    δ ≤ euclidDistTorus x y
end GaugeGroups.IndependenceOfTheSide

open GaugeGroups.IndependenceOfTheSide
namespace Wilson
/-- For positive limiting circumference the branch N = 0 is eventually unused. -/
def uvValue (M : GaugeModel) {n : ℕ} (φ : Fin n → UnitTorus → ℝ) (β : ℝ) (N : ℕ) : ℂ :=
  if h : N = 0 then 0 else
    letI : NeZero N := ⟨h⟩
    Construction.Cumulants.mixedCumulant (law M N β) fun i U =>
      ∑ p : Face N, energy M U p * φ i (fun j => (barycenter p j / (N : ℝ) : ℝ))

/-- All admissible roundings and couplings at scale r give the same limit S(r). -/
def StrongUV (M : GaugeModel) (κ : ℝ) {n : ℕ} (φ : Fin n → UnitTorus → ℝ) (S : ℝ → ℂ) : Prop :=
  let zeroPlus := 𝓝[>] (0 : ℝ)
  Continuous S ∧ ∀ (r R : ℝ), 0 < R → ∀ (N : ℝ → ℕ) (β : ℝ → ℝ),
    Tendsto (fun a => a * (N a : ℝ)) zeroPlus (𝓝 R) →
    Tendsto β zeroPlus atTop →
    Tendsto (fun a => Real.log (R / (2 * a)) - oneLoop M * (β a - κ * Real.log (β a)))
      zeroPlus (𝓝 r) →
    Tendsto (fun a => uvValue M φ (β a) (N a)) zeroPlus (𝓝 (S r))
end Wilson

namespace GaugeGroups
structure GaugeDatum where
  d : ℕ
  c : ℝ
  c_pos : 0 < c
  G : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)
  isClosed_G : IsClosed (G : Set (Matrix.unitaryGroup (Fin d) ℂ))
  isConnected_G : IsConnected (G : Set (Matrix.unitaryGroup (Fin d) ℂ))
  G_ne_bot : G ≠ ⊥

namespace GaugeDatum
variable (D : GaugeDatum)
abbrev MatrixSpace := Matrix (Fin D.d) (Fin D.d) ℂ

/-- Infinitesimal generators of one-parameter subgroups, over the reals. -/
def lieAlgebra : Submodule ℝ D.MatrixSpace :=
  Submodule.span ℝ {X | ∀ t : ℝ, ∃ g : D.G, g.val.val = NormedSpace.exp (t • X)}

def IsSimple : Prop :=
  (∃ X ∈ D.lieAlgebra, ∃ Y ∈ D.lieAlgebra, ⁅X, Y⁆ ≠ 0) ∧
  ∀ I : Submodule ℝ D.MatrixSpace,
    (I ≤ D.lieAlgebra ∧ ∀ X ∈ D.lieAlgebra, ∀ Y ∈ I, ⁅X, Y⁆ ∈ I) → I = ⊥ ∨ I = D.lieAlgebra
end GaugeDatum

/-- The trace divisor is the degree of the chosen unitary representation. -/
structure SimpleModel where
  D : GaugeDatum
  normalized : D.c = D.d
  simple : D.IsSimple

namespace SimpleModel
variable (S : SimpleModel)
/-- Coefficient of the normalized trace metric in the negative Killing form. -/
def traceCasimir : ℝ :=
  sInf {c : ℝ | ∀ x : S.D.lieAlgebra, ∃ A : Module.End ℝ S.D.lieAlgebra,
    (∀ y : S.D.lieAlgebra, (A y).val = x.val * y.val - y.val * x.val) ∧
    -LinearMap.trace ℝ _ (A * A) = c * (S.D.c⁻¹ * (x.valᴴ * x.val).trace.re)}

def traceModel : Wilson.GaugeModel where
  Carrier := S.D.G
  compact := isCompact_iff_compactSpace.mp S.D.isClosed_G.isCompact
  normalizedRealTrace U := U.val.val.trace.re / S.D.d
  lieDim := Module.finrank ℝ S.D.lieAlgebra
  adjointCasimir := S.traceCasimir
end SimpleModel

theorem continuum_limit (G : SimpleModel) : Wilson.ContinuumLimitFor G.traceModel := by sorry

theorem strong_uv (G : SimpleModel) :
    ∃ κ : ℝ, ∀ (n : ℕ) (φ : Fin n → UnitTorus → ℝ), 2 ≤ n → IsUnitTuple φ →
      ∃! S : ℝ → ℂ, Wilson.StrongUV G.traceModel κ φ S := by sorry
end GaugeGroups
end YangMills
