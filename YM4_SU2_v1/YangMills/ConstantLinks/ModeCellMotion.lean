import YangMills.ConstantLinks.WaveCell

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove.Top
open Matrix Filter Topology Tower PeriodicLattice Matrices RankTransport Choices
variable {L n k j : ℕ}
local notation "M" => ComplexMatrix2

/-! The chart motion and mixed variation can be read from raw field
values. The extension to all such values permits finite choices without
using a smooth gauge selector outside its valid neighbourhood. -/
def motion (x : ChainPoint L n k) (z : LevelValues L n k) (t : ℂ) : ChainPoint L n k :=
  ⟨expTwist (t • z.1) x.fine,fun i e => ComplexMatrix2.matExp (Complex.I • (t • z.2 i e.1)) * x.noise i e⟩

/-- A chart velocity together with its top drift. Treating the drift as
an independent input makes the finite profile calculation unconditional. -/
abbrev MotionData (L n k : ℕ) := LevelValues L n k × (Vertex L n k k → M)

def direction (x : ChainPoint L n k) (z : LevelForms L n k) : MotionData L n k := (formValues z,chainDrift x z k)

def relative (f g a b : M) (t : ℝ) : M := Complex.I⁻¹ • (ComplexMatrix2.matExp (Complex.I • (-(t • a))) * f *
    (ComplexMatrix2.matExp (Complex.I • (-(t • b))))⁻¹ * g⁻¹)

def variation (x : ChainPoint L n k) (z : MotionData L n k) (c : PositiveEdge L n k k) : M :=
  deriv (fun s : ℝ => deriv (fun t : ℝ =>
    relative (levelField (motion x z.1 (s+t : ℝ)) k c.1) (levelField x k c.1)
      (z.2 c.1.source) (z.2 c.1.target) (s+t)) 0) 0

theorem motion_form (x : ChainPoint L n k) (z : LevelForms L n k) (s t : ℝ) :
    motion x (formValues z) (s+t : ℝ) = expMove (s • z + t • z) x := by
  rw [← add_smul]
  simp only [motion,expMove,formValues,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply, Submodule.coe_smul,Complex.coe_smul]

theorem variation_form (x : ChainPoint L n k)
    {D : LevelForms L n k →ₗ[ℝ] vertexFunctionSpace L n k k} (hD : IsChainDriftMap x D)
    (z : LevelForms L n k) (c : PositiveEdge L n k k) : variation x (direction x z) c = topSecondVariation x z z c := by
  have hd (s t : ℝ) : chainDrift x (s • z + t • z) k = (s+t) • chainDrift x z k := by
    rw [← add_smul,← hD ((s+t) • z),← hD z,map_smul,Submodule.coe_smul]
  simp only [variation,direction,relative,topSecondVariation,topRelativeField,
    PeriodicLattice.gaugeTransform,motion_form,hd,Pi.smul_apply]

def layers (L k : ℕ) (t : Choices (Input L k → M)) : ℕ → Choices (Input L k × ℂ → M) :=
  levelProfiles L (twistSet (fineSet L k) t) (twistSet (noiseSet L k) t)

def variationOf (fg : (Input L k × ℂ → M) × (Input L k → M))
    (ab : (Input L k → M) × (Input L k → M)) (w : Input L k) : M :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => relative (fg.1 (w,(s+t : ℝ))) (fg.2 w) (ab.1 w) (ab.2 w) (s+t)) 0) 0

def variations (L k : ℕ) (t : Choices (Input L k → M)) : Choices (Input L k → M) :=
  ((layers L k t k).pair (levelSet L k k) Prod.mk).pair (t.pair t Prod.mk) variationOf

structure Letters (z : Input L k → LevelValues L n k) (t : Choices (Input L k → M)) : Prop where
  fine : ∀ c : PositiveEdge L n k 0, (fun w => (z w).1 c.1) ∈ t
  noise : ∀ i : Fin k, ∀ c : PositiveEdge L n k (i+1), (fun w => (z w).2 i c.1) ∈ t
variable (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {z : Input L k → LevelValues L n k} {t : Choices (Input L k → M)} (hz : Letters z t)

include hz in
theorem layer_mem (hj : j ≤ k) (b : Tower.Edge L n k j) :
    (fun p : Input L k × ℂ => levelField (motion (cellPoint hL hn p.1) (z p.1) p.2) j b) ∈ layers L k t j := by
  refine level_mem_of hL hn (fun p : Input L k × ℂ => motion (cellPoint hL hn p.1) (z p.1) p.2) ?_ ?_ hj b
  · exact twist_mem (U:=fun w => (cellPoint hL hn w).fine) (X:=fun w => (z w).1) (fun c => fine_mem hL hn c.1) hz.fine
  · exact @fun i c => Or.inl ⟨((fun w => (cellPoint hL hn w).noise i c),(fun w => (z w).2 i c.1)),
      ⟨noise_mem hL hn i c,hz.noise i c⟩,rfl⟩

structure Profile (u : Input L k → MotionData L n k) (t : Choices (Input L k → M)) : Prop where
  field : Letters (fun w => (u w).1) t
  drift : ∀ y, (fun w => (u w).2 y) ∈ t

theorem variation_mem {u : Input L k → MotionData L n k} (hu : Profile u t) (c : PositiveEdge L n k k) :
    (fun w => variation (cellPoint hL hn w) (u w) c) ∈ variations L k t := by
  have fg := fromPair Prod.mk (layer_mem hL hn hu.field le_rfl c.1) (level_mem hL hn le_rfl c.1)
  exact ⟨(_, _), ⟨fg, (fromPair Prod.mk (hu.drift c.1.source) (hu.drift c.1.target))⟩, rfl⟩
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove.Top
end
