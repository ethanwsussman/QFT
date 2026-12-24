import YangMills.Lattice.StandingParameters
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction
namespace BoxTorus
def Space (ℓ : Fin 4 → ℝ) : Type := (μ : Fin 4) → AddCircle (ℓ μ)
instance (ℓ : Fin 4 → ℝ) : AddCommGroup (Space ℓ) := inferInstanceAs (AddCommGroup ((μ : Fin 4) → AddCircle (ℓ μ)))
def basisVector (μ : Fin 4) : Fin 4 → ℝ := Pi.single μ 1
def projection (ℓ : Fin 4 → ℝ) : (Fin 4 → ℝ) →+ Space ℓ where
  toFun x μ := (x μ : AddCircle (ℓ μ))
  map_zero' := rfl
  map_add' _ _ := rfl
def periods (ℓ : Fin 4 → ℝ) : AddSubgroup (Fin 4 → ℝ) := AddSubgroup.pi univ fun μ => AddSubgroup.zmultiples (ℓ μ)
theorem projection_surjective (ℓ : Fin 4 → ℝ) : Function.Surjective (projection ℓ) := fun x => by
  choose w hw using fun μ => QuotientAddGroup.mk_surjective (x μ)
  exact ⟨w, funext hw⟩
theorem projection_ker (ℓ : Fin 4 → ℝ) : (projection ℓ).ker = periods ℓ := by
  ext x; simp only [AddMonoidHom.mem_ker, periods, AddSubgroup.mem_pi, mem_univ, forall_const]
  refine ⟨fun h μ => (QuotientAddGroup.eq_zero_iff _).mp (congrFun h μ), fun h => ?_⟩
  · exact funext fun μ => (QuotientAddGroup.eq_zero_iff _).mpr (h μ)
instance (ℓ : Fin 4 → ℝ) : TopologicalSpace (Space ℓ) := TopologicalSpace.coinduced (projection ℓ) inferInstance
variable {ℓ : Fin 4 → ℝ}
def translate (x : Space ℓ) (w : Fin 4 → ℝ) : Space ℓ := x + projection ℓ w
def gridSubgroup (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) : AddSubgroup (Space ℓ) where
  carrier := {x | ∃ n : Fin 4 → ℤ, x = projection ℓ fun μ => (n μ : ℝ) * PeriodicLattice.meshSize L κ}
  add_mem' := by
    rintro _ _ ⟨n, rfl⟩ ⟨n', rfl⟩; refine ⟨n + n', ?_⟩
    rw [← map_add]; congr 1
    funext μ; simp [add_mul]
  zero_mem' := ⟨0, by
    rw [← map_zero (projection ℓ)]; congr 1; funext μ
    simp⟩
  neg_mem' := by
    rintro _ ⟨n, rfl⟩; refine ⟨-n, ?_⟩
    rw [← map_neg]; congr 1
    funext μ; simp
abbrev GridPoint (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) : Type := ↥(gridSubgroup L κ ℓ)
variable {L : ℕ} {κ : ℤ}
instance : Countable (GridPoint L κ ℓ) := by
  suffices h : Function.Surjective (fun n : Fin 4 → ℤ =>
      (⟨projection ℓ fun μ => (n μ : ℝ) * PeriodicLattice.meshSize L κ, ⟨n, rfl⟩⟩ :
        GridPoint L κ ℓ)) from h.countable
  · rintro ⟨x, n, rfl⟩; exact ⟨n, rfl⟩
def gridStep (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) (ν : Fin 4) : GridPoint L κ ℓ :=
  ⟨projection ℓ (PeriodicLattice.meshSize L κ • basisVector ν), ⟨Pi.single ν 1, by
    congr 1; funext μ
    by_cases h : μ = ν
    · subst h; simp [basisVector]
    · simp [basisVector, Pi.single_eq_of_ne h]⟩⟩
def IsNeighbourStep (x x' : GridPoint L κ ℓ) (ν : Fin 4) (σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ (x' : Space ℓ) = translate (x : Space ℓ) ((σ * PeriodicLattice.meshSize L κ) • basisVector ν)
theorem IsNeighbourStep.symm {x x' : GridPoint L κ ℓ} {ν : Fin 4} {σ : ℝ}
    (h : IsNeighbourStep x x' ν σ) : IsNeighbourStep x' x ν (-σ) := by
  refine ⟨h.1.symm.imp (fun e => by simp [e]) (fun e => by simp [e]), ?_⟩
  rw [h.2, translate, translate, neg_mul, neg_smul, map_neg, add_neg_cancel_right]
@[ext]
structure DirectedEdge (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) where
  source : GridPoint L κ ℓ
  target : GridPoint L κ ℓ
  isNeighbour : ∃ (ν : Fin 4) (σ : ℝ), IsNeighbourStep source target ν σ
instance : Countable (DirectedEdge L κ ℓ) := by
  suffices h : Function.Injective (fun b : DirectedEdge L κ ℓ => (b.source, b.target)) from h.countable
  · exact @fun b b' hb => DirectedEdge.ext (congrArg Prod.fst hb) (congrArg Prod.snd hb)
namespace DirectedEdge
def flip (b : DirectedEdge L κ ℓ) : DirectedEdge L κ ℓ where
  source := b.target
  target := b.source
  isNeighbour := by
    obtain ⟨ν, σ, h⟩ := b.isNeighbour; exact ⟨ν, -σ, h.symm⟩
def IsForward (b : DirectedEdge L κ ℓ) : Prop := ∃ ν : Fin 4, IsNeighbourStep b.source b.target ν 1
theorem flip_isForward {b : DirectedEdge L κ ℓ} (h : ¬ b.IsForward) : b.flip.IsForward := by
  obtain ⟨ν, σ, hs⟩ := b.isNeighbour; rcases hs.1 with e | e
  · exact absurd ⟨ν, e ▸ hs⟩ h
  · refine ⟨ν, ?_⟩
    have := hs.symm; rwa [e, neg_neg] at this
end DirectedEdge
abbrev ForwardEdge (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) : Type := {b : DirectedEdge L κ ℓ // b.IsForward}
abbrev GaugeConfig (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) : Type :=
  ForwardEdge L κ ℓ → Conventions.StandingParameters.gaugeGroup
instance : BorelSpace (GaugeConfig L κ ℓ) := by infer_instance
def haarConfigMeasure (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) : Measure (GaugeConfig L κ ℓ) :=
  Matrices.ComplexMatrix2.haarPi (ForwardEdge L κ ℓ)
def edgeVariable (U : GaugeConfig L κ ℓ) (b : DirectedEdge L κ ℓ) : Conventions.StandingParameters.gaugeGroup :=
  open Classical in
  if h : b.IsForward then U ⟨b, h⟩ else (U ⟨b.flip, DirectedEdge.flip_isForward h⟩)⁻¹
@[ext]
structure Face (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) where
  corner : GridPoint L κ ℓ
  dir₁ : Fin 4
  dir₂ : Fin 4
  dir₁_lt_dir₂ : dir₁ < dir₂
def edgeFrom (x : GridPoint L κ ℓ) (ν : Fin 4) : DirectedEdge L κ ℓ where
  source := x
  target := x + gridStep L κ ℓ ν
  isNeighbour := ⟨ν, 1, Or.inl rfl, by simp [translate, gridStep]⟩
def faceHolonomy (U : GaugeConfig L κ ℓ) (p : Face L κ ℓ) : Conventions.StandingParameters.gaugeGroup :=
  edgeVariable U (edgeFrom p.corner p.dir₁) * edgeVariable U (edgeFrom (p.corner + gridStep L κ ℓ p.dir₁) p.dir₂) *
    (edgeVariable U (edgeFrom (p.corner + gridStep L κ ℓ p.dir₂) p.dir₁))⁻¹ *
    (edgeVariable U (edgeFrom p.corner p.dir₂))⁻¹
def faceEnergy (U : GaugeConfig L κ ℓ) (p : Face L κ ℓ) : ℝ :=
  1 - (1 / 2) * (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re
def wilsonAction (U : GaugeConfig L κ ℓ) : ℝ := ∑ᶠ p : Face L κ ℓ, faceEnergy U p
end BoxTorus
end YangMills.Construction
end
