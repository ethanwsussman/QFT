import YangMills.ConstantLinks.BlochRow
import YangMills.ConstantLinks.WilsonScale
import YangMills.ConstantLinks.TrialTrace


namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Real
open Filter Topology HelixRank InfiniteLattice ColdStepAtMirrorFrames.GridBochner Matrix
open FlatMode
open WilsonJacobi (physical)

/-! The finite-energy decomposition is only a germ identity up to an
arbitrary additive constant. Derivation commutes with both normalized sums
with the correct factor of 1/8. -/
noncomputable def gridEnergy (m : ℕ) [NeZero m] (F : Momentum m → Plane → ℝ) (x : Plane) : ℝ :=
  modeMean m (fun q => F q x)

theorem smooth_gridEnergy (m : ℕ) [NeZero m] {F : Momentum m → Plane → ℝ}
    (h : ∀ q, ContDiffAt ℝ 4 (F q) 0) : ContDiffAt ℝ 4 (gridEnergy m F) 0 := by
  unfold gridEnergy modeMean; exact contDiffAt_const.mul (ContDiffAt.sum (f := F) (fun k _ => h k))

theorem mixed_gridEnergy (m : ℕ) [NeZero m] {F : Momentum m → Plane → ℝ} (h : ∀ q, ContDiffAt ℝ 4 (F q) 0)
    {B : Momentum m → ℝ} (hb : ∀ q, mixed (F q) = 8 * B q) : mixed (gridEnergy m F) = 8 * modeMean m B := by
  unfold gridEnergy modeMean; rw [mixed_mul _ (ContDiffAt.sum (f := F) (fun k _ => h k)),mixed_sum _ h]
  simp only [hb, ← Finset.mul_sum]; ring

/-- Differentiate one finite-volume splitting. Both grids carry the same response
normalization, and every field-independent term drops out. -/
theorem response_of_splitting {a c : ℝ} {L k n : ℕ} [NeZero L]
    {μ : AmbientSpace → ℝ} {b : AmbientSpace → Plane → ℝ} {f : Momentum (2*L^n) → Plane → ℝ}
    (hb : ∀ q, ContDiffAt ℝ 4 (b q) 0) (hb' : ∀ q, mixed (b q) = 8 * finiteBulk μ q) (hf : ∀ p, ContDiffAt ℝ 4 (f p) 0)
    (he : (fun x : Plane => energy a L k n x.1 x.2) =ᶠ[𝓝 0]
      fun x => c + (gridEnergy (2 * L^(n+k)) (b ∘ mom _) x + gridEnergy (2 * L^n) f x)) :
    response a L k n = grid (2 * L^(n+k)) (finiteBulk μ) + modeMean (2 * L^n) (fun p => mixed (f p) / 8) := by
  have h₁ := smooth_gridEnergy (2 * L^(n+k)) (F := b ∘ mom _) (fun q => hb _)
  have h₂ := smooth_gridEnergy (2 * L^n) hf
  have hc : ContDiffAt ℝ 4 (fun _ : Plane => c) 0 := contDiffAt_const
  change mixed (fun x : Plane => energy a L k n x.1 x.2) / 8 = modeMean (2 * L^(n+k)) (finiteBulk μ ∘ mom _) + _
  rw [mixed_congr he (hc.add (h₁.add h₂)),mixed_add hc (h₁.add h₂),mixed_const,
      mixed_add h₁ h₂,mixed_gridEnergy _ (F := b ∘ mom _) (B := finiteBulk μ ∘ mom _)
        (fun q => hb _) (fun q => hb' _),
      mixed_gridEnergy _ hf (B := fun p => mixed (f p) / 8) (fun p => by ring)]
  ring

/-! Reduction of the uniform estimate to separate weighted operator bounds
and the local formula for the quiet energy, up to an arbitrary constant. -/
noncomputable def fiberEnergy {P : Type} {C : ℝ} (g : P → Ghost C) (e : P → HelixRank.Edge C) (p : P) (x : Plane) :=
  (g p).energy x - (1/2:ℝ) * (e p).energy x

/-- Both rank bounds are independent of volume. The relative determinant
weight is 1/2 and the response convention contributes another factor 1/8. -/
theorem uniform_fiber (C : ℝ) : ∃ B : ℝ, ∀ {P : Type} (g : P → Ghost C) (e : P → HelixRank.Edge C) p,
      ContDiffAt ℝ 4 (fiberEnergy g e p) 0 ∧ |mixed (fiberEnergy g e p) / 8| ≤ B := by
  obtain ⟨G,hG⟩ := uniform_correction (Fin 3) Empty C
  obtain ⟨E,hE⟩ := uniform_correction (Fin 3 × Fin 4) (Fin 3) C; refine ⟨(G+E/2)/8, fun {_} g e p => ?_⟩
  obtain ⟨hg,hg'⟩ := hG (g p); obtain ⟨he,he'⟩ := hE (e p)
  refine ⟨hg.sub (contDiffAt_const.mul he), ?_⟩
  change |mixed ((g p).energy - (fun x => (1/2:ℝ) * (e p).energy x)) / 8| ≤ _
  rw [mixed_sub hg (contDiffAt_const.mul he), mixed_mul _ he, abs_le]
  constructor <;> linarith only [abs_le.mp hg',abs_le.mp he']

open scoped Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {C : ℝ} {N : ℕ} [NeZero N] {r : ℕ}

/-! Derive the energy identity from two actual matrix actions and their
bulk actions. Weighted coordinates cost only field-independent constants.
No freedom to choose a correction value or the bulk coefficient remains. -/
noncomputable abbrev Stencil := AmbientSpace → ℝ → ℝ → Six

noncomputable def smallBlock (r : ℕ) (U : Stencil) (p : AmbientSpace) (i : Alias (2*r+1)) (x : Plane) :=
  let h := (↑(2*r+1:ℕ):ℝ)⁻¹
  U (freq r p i) (h*x.1) (h*x.2)

structure MatrixActions (N r : ℕ) [NeZero N] (G : Plane → Matrix I I ℂ) (E : Plane → Matrix J J ℂ)
    (g : Momentum N → Ghost C) (e : Momentum N → HelixRank.Edge C) (U : Stencil) : Prop where
  ghost : Splits G (fun j : Momentum N => (g j).saddle)
  edge : Splits E (fun j : Momentum N => (e j).saddle)
  bulk : ∀ j : Momentum N, ∃ W : Alias (2*r+1) → Plane → Triple, Splits (g j).d.bare W ∧
    Splits (e j).d.bare (fun i x => spectators (W i x) (smallBlock r U (mom N j) i x))

theorem normalized_bulk (N : ℕ) [NeZero N] (r : ℕ) (U : Stencil) (x : Plane) :
    let h := (↑(2*r+1:ℕ):ℝ)⁻¹
    (∑ j : Momentum N, ∑ i, -(logDet (smallBlock r U (mom N j) i x))/2) / (N:ℝ)^4 =
      gridEnergy (N*(2*r+1)) ((fun q => physical h (U q)) ∘ mom _) x := by
  dsimp only
  let F := fun q => physical (↑(2*r+1:ℕ):ℝ)⁻¹ (U q) x
  change _ = (↑(N*(2*r+1):ℕ)^4:ℝ)⁻¹ * ∑ k : Momentum (N*(2*r+1)), F (mom _ k)
  rw [sum_alias N r F,div_eq_inv_mul,Finset.mul_sum,Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [logDet,smallBlock,F,physical,Nat.cast_mul, mul_pow,inv_pow]
  have := NeZero.pos N; field_simp

theorem MatrixActions.readout {G : Plane → Matrix I I ℂ} {E : Plane → Matrix J J ℂ} {g : Momentum N → Ghost C}
    {e : Momentum N → HelixRank.Edge C} {U : Stencil} (a : MatrixActions N r G E g e U) : ∃ c : ℝ, ∀ᶠ x in 𝓝
    (0 : Plane), (E x).det ≠ 0 ∧ (G x).det ≠ 0 ∧ (logDet (G x) - logDet (E x)/2) / (N:ℝ)^4 = c + (gridEnergy
    (N*(2*r+1)) ((fun q => physical (↑(2*r+1:ℕ):ℝ)⁻¹ (U q)) ∘ mom _) x + gridEnergy N (fiberEnergy g e) x) := by
  obtain ⟨cg,hg⟩ := a.ghost.factor (.inr (fun j => (g j).regular))
  obtain ⟨ce,he⟩ := a.edge.factor (.inr (fun j => (e j).regular))
  have hc (j : Momentum N) : ∃ c : ℝ, ∀ᶠ x in 𝓝 (0 : Plane), logDet ((g j).saddle x) - logDet ((e j).saddle x)/2 =
      c + fiberEnergy g e j x + ∑ i, -(logDet (smallBlock r U (mom N j) i x))/2 := by
    obtain ⟨W,hw,hwe⟩ := a.bulk j
    obtain ⟨c,hc⟩ := cancel_bulk (g := g j) (e := e j) (U := smallBlock r U (mom N j)) hw hwe
    exact ⟨c, hc.mono fun x h => by rw [h,fiberEnergy,one_div,inv_mul_eq_div]⟩
  choose c h using hc
  refine ⟨(cg-ce/2 + ∑ j, c j)/(N:ℝ)^4,?_⟩
  filter_upwards [hg,he,eventually_all.mpr h] with x hx hy hv
  refine ⟨hy.2.1,hx.2.1,?_⟩
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hv j)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  have hb := normalized_bulk N r U x; dsimp only at hb
  rw [← hb,hx.1,hy.1]; change _ = _ + (_ + ((N:ℝ)^4)⁻¹ * ∑ j : Momentum N, fiberEnergy g e j x)
  rw [← div_eq_inv_mul,← add_div,← add_div]; congr 1; linarith only [hs]
end YangMills.Construction.RunningCouplingSlope.Helix
