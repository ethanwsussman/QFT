import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Lattice.StandingParameters
noncomputable section
open Set

namespace YangMills.Construction.CutoffLattice
open YangMills.Construction.InfiniteLattice
variable {a : ℝ}
abbrev spacingAt (L K : ℕ) : ℝ := PeriodicLattice.meshSize L (K : ℤ)
theorem spacingAt_pos {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (K : ℕ) : 0 < spacingAt L K :=
  zpow_pos (by exact_mod_cast (by have := hL.2; omega : 0 < L)) _
abbrev latticeAt (L K : ℕ) : AddSubgroup AmbientSpace := latticeSubgroup (spacingAt L K)
abbrev FieldsAt (L K : ℕ) : Type := GaugeField (spacingAt L K)
def face (x : LatticePoint a) (μ lam : Fin 4) (h : μ < lam) : ElementaryPlaquette a := ⟨x, μ, lam, h⟩
def faceOfPair (y : LatticePoint a) (μ lam : Fin 4) (h : μ ≠ lam) : ElementaryPlaquette a :=
  if hlt : μ < lam then face y μ lam hlt
  else face y lam μ (lt_of_le_of_ne (not_lt.mp hlt) h.symm)
end YangMills.Construction.CutoffLattice

namespace YangMills.Construction.CutoffLattice
open YangMills.Construction.InfiniteLattice
section Covering
variable (L m K : ℕ)
abbrev torusCover : AmbientSpace → PeriodicLattice.FourTorus L m :=
  TorusMetric.torusProj (PeriodicLattice.torusSide L m)
def projectFace (p : ElementaryPlaquette (spacingAt L K)) : PeriodicLattice.Plaquette L m (K : ℤ) :=
  ⟨projectPoint L m (K : ℤ) p.corner, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
end Covering
end YangMills.Construction.CutoffLattice
