import YangMills.ConstantLinks.TrialPolar


namespace HelixRank
open Matrix
open scoped Matrix.Norms.L2Operator
variable {E m n p : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] {C D c : ℝ} {r : ℕ}

/-- Both the ghost and the saddle pair a square block with the two
adjoint copies of a rectangular block. -/
theorem Jet.bordered {U : E → Matrix m m ℂ} {V : E → Matrix n m ℂ} (hU : Jet U r C) (hV : Jet V r D) : Jet (fun x =>
    fromRows (fromCols (U x) (V x)ᴴ) (fromCols (V x) 0)) r (joinPrice r (joinPrice r C D) (joinPrice r D 0)) := by
  have hz : Jet (fun _ : E => (0 : Matrix n n ℂ)) r 0 := (constant _).mono (by rw [norm_zero])
  exact (hU.cols hV.adjoint).rows (hV.cols hz)

/-! A projected divergence matrix incurs no loss with the total number
of bonds or vertices. The noise columns are genuinely zero. -/
noncomputable def gaugeRows (l : Type) (c : ℝ) (B : Matrix m n ℂ) (A : Matrix p m ℂ) : Matrix m (n ⊕ l) ℂ :=
  let U := fromCols B (0 : Matrix m l ℂ)
  U - c • (Aᴴ * (A * U))

noncomputable def gaugePrice (r : ℕ) (C D c : ℝ) :=
  let K := joinPrice r C 1; let H := K + c * (2^r * D * (2^r * D * K))
  2^r * H * H

theorem Jet.gaugeGram (l : Type) [Fintype l] [DecidableEq l] (hc : 0 ≤ c)
    {B : E → Matrix m n ℂ} {A : E → Matrix p m ℂ} (hB : Jet B r C) (hA : Jet A r D) :
    Jet (fun x => (gaugeRows l c (B x) (A x))ᴴ * gaugeRows l c (B x) (A x)) r (gaugePrice r C D c) := by
  have h := hB.cols (zeroJet E m l r)
  have proj := h.add (Jet.scale hc (hA.adjoint.matMul (hA.matMul h))).neg
  simpa only [gaugePrice,gaugeRows,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using proj.adjoint.matMul proj
end HelixRank

namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix FlatMode Tower PeriodicLattice Matrices Quiet RankTransport Helix.Uniform
variable {L n k : ℕ} [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k) (X : ChainPoint L n k)
variable [∀ j, DecidableEq (PositiveEdge L n k j)]

theorem divergence_read (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (q : LevelFormIndex L n k) :
    (fun i => (Quiet.lower P (covDiffRealTranspose L n k X.fine (spike P q).1) i : ℂ)) =
      (fromCols (divergence P X) (0 : Matrix (Idx L n k 0) (Quiet.Noise L n k) ℂ)).col q := by
  funext i; let G := covDiffLinear L n k X.fine (spikeG P (.inl i)).1
  have h := P.formCoords_pairing (G,0) (spike P q)
  simp [levelPairing,formValues,Helix.edgeFormPairing_zero_left,fine_pair P, spike,Pi.single_apply,mul_ite] at h
  change (P.ghostCoords (covDiffRealTranspose L n k X.fine (spike P q).1,0) (.inl i) : ℂ) = _
  rw [← P.ghostCoords_fst,spike_pair P,adjoint_pair_local hL hn,fine_pair P,dotProduct_comm]
  refine (congrArg Complex.ofReal h).trans ?_
  rcases q with q|q <;> simp [noise_zero,Matrix.col,divergence,fineCoords,G]
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove
