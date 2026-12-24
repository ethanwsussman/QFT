import YangMills.Lattice.Coordinates.RectangularGrids
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
noncomputable section
namespace YangMills.Construction
open MeasureTheory
open PeriodicLattice (torusSide meshSize pointOnAxis)
namespace EqualSideGrids
def sides (L m : ℕ) : Fin 4 → ℝ := fun _ => torusSide L m
variable (L m : ℕ) (κ : ℤ)

/-- With constant periods the two coordinate spaces agree. Only the
description of membership in the lattice differs. -/
def gridPointEquivSite : BoxTorus.GridPoint L κ (sides L m) ≃ PeriodicLattice.Site L m κ :=
  (Equiv.refl (PeriodicLattice.FourTorus L m)).subtypeEquiv fun _ =>
    ⟨fun ⟨n, h⟩ => ⟨n, congrFun h⟩, fun ⟨n, h⟩ => ⟨n, funext h⟩⟩
theorem projection_basisVector (ν : Fin 4) (t : ℝ) : BoxTorus.projection (sides L m) (t • BoxTorus.basisVector ν) =
      (pointOnAxis L m ν t : PeriodicLattice.FourTorus L m) := by
  change (fun μ => (((t • BoxTorus.basisVector ν) μ : ℝ) : AddCircle (torusSide L m))) = _
  funext μ; rcases (open Classical in Decidable.em (μ = ν)) with rfl | e
  · simp [pointOnAxis, BoxTorus.basisVector]
  · simp [pointOnAxis, BoxTorus.basisVector, Pi.single_eq_of_ne e]
theorem isNeighbourStep_iff (x x' : BoxTorus.GridPoint L κ (sides L m)) (ν : Fin 4) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    BoxTorus.IsNeighbourStep x x' ν σ ↔ (gridPointEquivSite L m κ x' : PeriodicLattice.FourTorus L m) =
        (gridPointEquivSite L m κ x : PeriodicLattice.FourTorus L m) + pointOnAxis L m ν (σ * meshSize L κ) := by
  rw [← projection_basisVector L m]; exact ⟨fun e => e.2, fun e => ⟨hσ, e⟩⟩
theorem pointOnAxis_neg {L m : ℕ} (ν : Fin 4) (t : ℝ) : pointOnAxis L m ν (-t) = -pointOnAxis L m ν t := funext fun μ => by
  if e : μ = ν then ?pos else simp [pointOnAxis, Pi.single_eq_of_ne e]
  · subst e; simp [pointOnAxis]
def bondOfEdge (b : BoxTorus.DirectedEdge L κ (sides L m)) : PeriodicLattice.Bond L m κ where
  source := gridPointEquivSite L m κ b.source
  target := gridPointEquivSite L m κ b.target
  isNeighbour := by
    obtain ⟨ν, σ, hs⟩ := b.isNeighbour; have e := (isNeighbourStep_iff L m κ _ _ ν hs.1).mp hs
    refine ⟨ν, ?_⟩; rcases hs.1 with rfl | rfl
    · refine Or.inl (Subtype.ext ?_)
      rw [AddSubgroup.coe_sub, e, one_mul, add_sub_cancel_left]; rfl
    · refine Or.inr (Subtype.ext ?_)
      rw [AddSubgroup.coe_sub, e, neg_one_mul, add_sub_cancel_left, pointOnAxis_neg]; rfl
def edgeOfBond (b : PeriodicLattice.Bond L m κ) : BoxTorus.DirectedEdge L κ (sides L m) where
  source := (gridPointEquivSite L m κ).symm b.source
  target := (gridPointEquivSite L m κ).symm b.target
  isNeighbour := by
    obtain ⟨ν, e | e⟩ := b.isNeighbour
    · refine ⟨ν, 1, (isNeighbourStep_iff L m κ _ _ ν (Or.inl rfl)).mpr ?_⟩
      suffices e' : (b.target : PeriodicLattice.FourTorus L m) =
          b.source + pointOnAxis L m ν (meshSize L κ) by simpa [one_mul] using e'
      · exact congrArg Subtype.val (sub_eq_iff_eq_add'.mp e)
    · refine ⟨ν, -1, (isNeighbourStep_iff L m κ _ _ ν (Or.inr rfl)).mpr ?_⟩
      suffices e' : (b.target : PeriodicLattice.FourTorus L m) =
          b.source + -pointOnAxis L m ν (meshSize L κ) by simpa [neg_one_mul, pointOnAxis_neg] using e'
      · exact congrArg Subtype.val (sub_eq_iff_eq_add'.mp e)
def edgeEquivBond : BoxTorus.DirectedEdge L κ (sides L m) ≃ PeriodicLattice.Bond L m κ where
  toFun := bondOfEdge L m κ
  invFun := edgeOfBond L m κ
  left_inv _ := BoxTorus.DirectedEdge.ext ((gridPointEquivSite L m κ).symm_apply_apply _)
    ((gridPointEquivSite L m κ).symm_apply_apply _)
  right_inv _ := PeriodicLattice.Bond.ext ((gridPointEquivSite L m κ).apply_symm_apply _)
    ((gridPointEquivSite L m κ).apply_symm_apply _)
def toBondField (U : BoxTorus.GaugeConfig L κ (sides L m)) : PeriodicLattice.Bond L m κ → Matrices.ComplexMatrix2 :=
  fun b => (BoxTorus.edgeVariable U ((edgeEquivBond L m κ).symm b) : Matrices.ComplexMatrix2)
def plaquetteOfFace (p : BoxTorus.Face L κ (sides L m)) : PeriodicLattice.Plaquette L m κ where
  origin := gridPointEquivSite L m κ p.corner
  firstAxis := p.dir₁
  secondAxis := p.dir₂
  firstAxis_lt_secondAxis := p.dir₁_lt_dir₂
def SameGaugeFields : Prop := (∀ U, toBondField L m κ U ∈ PeriodicLattice.compactGaugeFields L m κ) ∧
  (BoxTorus.haarConfigMeasure L κ (sides L m)).map (toBondField L m κ) = PeriodicLattice.productHaarMeasure L m κ
def Statement : Prop := ∀ (s : Conventions.StandingParameters), SameGaugeFields s.L s.m ((s.K : ℕ) : ℤ) ∧
    ∀ (U : BoxTorus.GaugeConfig s.L ((s.K : ℕ) : ℤ) (sides s.L s.m)) (p : BoxTorus.Face s.L ((s.K : ℕ) : ℤ)
    (sides s.L s.m)), (BoxTorus.faceHolonomy U p : Matrices.ComplexMatrix2) = PeriodicLattice.plaquetteHolonomy
    (toBondField s.L s.m ((s.K : ℕ) : ℤ) U) (plaquetteOfFace s.L s.m ((s.K : ℕ) : ℤ) p)
end EqualSideGrids
end YangMills.Construction
end
