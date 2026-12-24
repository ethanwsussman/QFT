import YangMills.Polymers.Observables.CurvatureOnTheBareTorus
noncomputable section
namespace YangMills.Construction.ChessboardGrids
open MeasureTheory TorusFields WeightedResponses
structure MirrorGrid where
  side : ℕ
  offset : Fin 4 → ℤ
namespace MirrorGrid
variable (g : MirrorGrid) {N : ℕ}
structure Compatible (N : ℕ) : Prop where
  side_pos : 0 < g.side
  two_mul_side_dvd : 2 * g.side ∣ N
def cellIndices (N : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => Finset.range (N / g.side)
def evenTranslations (N : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => Finset.range (N / (2 * g.side))
def cellIndex [NeZero N] (x : TorusSite N) : Fin 4 → ℕ := fun i => (x i - ((g.offset i + 1 : ℤ) : ZMod N)).val / g.side
open Classical in
def cellSites (N : ℕ) [NeZero N] (c : Fin 4 → ℕ) : Finset (TorusSite N) := Finset.univ.filter fun x => g.cellIndex x = c
def recentre (c : Fin 4 → ℕ) : MirrorGrid := ⟨g.side, fun i => g.offset i + (c i : ℤ) * (g.side : ℤ)⟩
def atDepth (L v : ℕ) : MirrorGrid := ⟨g.side * L ^ v, fun i => (L : ℤ) ^ v * g.offset i + ((L : ℤ) ^ v - 1) / 2⟩
def cellParity (c : Fin 4 → ℕ) (i : Fin 4) : Bool := decide (c i % 2 = 1)
/-- The isometry from the origin cell to cell `c` reflects precisely the odd coordinates. -/
def copyIsometry (c : Fin 4 → ℕ) : TorusIsometry where
  axisPerm := 1
  axisSign i := if cellParity c i then -1 else 1
  offset i := if cellParity c i then 2 * g.offset i + ((c i : ℤ) + 1) * g.side + 1
    else (c i : ℤ) * g.side
  axisSign_unit i := by cases h : cellParity c i <;> simp [h]
def cellCopy (F : TorusField N → ℝ) (c : Fin 4 → ℕ) (W : TorusField N) : ℝ := F ((g.copyIsometry c).pullField W)
def chessboardNorm (β : ℝ) (N : ℕ) [NeZero N] (F : TorusField N → ℝ) : ℝ :=
  (∫ W, ∏ c ∈ g.cellIndices N, g.cellCopy F c W ∂(wilsonLaw β N)) ^ (1 / ((g.cellIndices N).card : ℝ))
def chessboardNormAt (β : ℝ) (N : ℕ) [NeZero N] (c : Fin 4 → ℕ) (F : TorusField N → ℝ) : ℝ :=
  (g.recentre c).chessboardNorm β N F
end MirrorGrid
variable {N : ℕ}
def DependsOnBondsIn (S : Finset (TorusSite N)) (F : TorusField N → ℝ) : Prop :=
  ∀ W W' : TorusField N, (∀ b : TorusBond N, b.1 ∈ S → b.1 + unitStep N b.2 ∈ S → W b.1 b.2 = W' b.1 b.2) → F W = F W'
structure IsCellFunction (g : MirrorGrid) (N : ℕ) [NeZero N] (c : Fin 4 → ℕ) (F : TorusField N → ℝ) : Prop where
  measurable : Measurable F
  bounded : ∃ C : ℝ, ∀ W, |F W| ≤ C
  nonneg : ∀ W, 0 ≤ F W
  depends : DependsOnBondsIn (g.cellSites N c) F
def IsGridOfTorus (g : MirrorGrid) (L M : ℕ) : Prop := ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ g.side = L ^ p
def leastPowerAbove (L a : ℕ) : ℕ := L ^ Nat.clog L a
def numCells (n l : ℕ) : ℕ := (n / l) ^ 4

theorem sub_eq_sub_remainders {x y l : ℕ} (h : x / l = y / l) : (x : ℤ) - y = (x % l : ℕ) - (y % l : ℕ) := by
  have hx := Nat.div_add_mod x l; rw [h] at hx
  have hy := Nat.div_add_mod y l; omega

theorem natAbs_sub_lt_of_div_eq {x y l : ℕ} (hl : 0 < l) (h : x / l = y / l) : ((x : ℤ) - y).natAbs < l := by
  rw [sub_eq_sub_remainders h]; have := Nat.mod_lt x hl
  have := Nat.mod_lt y hl; omega

theorem distance_le_shifted_difference {n : ℕ} [NeZero n] (u v c : ZMod n) :
    (u - v).valMinAbs.natAbs ≤ (((u - c).val : ℤ) - (v - c).val).natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)
theorem leastPowerAbove_le (L a : ℕ) (hL : 1 < L) (ha : 1 < a) : leastPowerAbove L a ≤ L * a := by
  unfold leastPowerAbove
  simpa only [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.clog_pos hL ha)] using
    Nat.mul_le_mul_left L (Nat.pow_pred_clog_lt_self L ha).le

theorem isGrid_of_leastPower (G : MirrorGrid) {L a M n : ℕ} (hL : 1 < L) (ha : 1 < a) (hs : G.side =
    leastPowerAbove L a) (hn : n = 2 * L ^ M) (hfit : 2 * leastPowerAbove L a ≤ n) : IsGridOfTorus G L M := by
  refine ⟨Nat.clog L a, Nat.clog_pos hL ha, ?_, hs⟩; apply (Nat.pow_le_pow_iff_right hL).mp
  rw [hn] at hfit; unfold leastPowerAbove at hfit; omega

def chessboardEstimateStatement : Prop := ∀ (L M N : ℕ) [NeZero N] (β : ℝ) (g : ChessboardGrids.MirrorGrid),
    Odd L → 2 ^ 16 ≤ L → 2 ≤ M → 0 < β → N = 2 * L ^ M → ChessboardGrids.IsGridOfTorus g L M →
    ∀ (A : Finset (Fin 4 → ℕ)) (F : (Fin 4 → ℕ) → TorusFields.TorusField N → ℝ),
    A ⊆ g.cellIndices N → (∀ c ∈ A, ChessboardGrids.IsCellFunction g N c (F c)) →
    ∫ W, ∏ c ∈ A, F c W ∂(WeightedResponses.wilsonLaw β N) ≤ ∏ c ∈ A, g.chessboardNormAt β N c (F c)

def evenTranslatesBoundStatement : Prop := ∀ (N : ℕ) [NeZero N] (β : ℝ) (g : MirrorGrid), 0 < g.side → 2 * g.side ∣ N →
    ∀ F : TorusFields.TorusField N → ℝ, Measurable F → (∃ C, ∀ W, |F W| ≤ C) → (∀ W, 0 ≤ F W) →
      g.chessboardNorm β N F ^ (g.cellIndices N).card ≤ ∫ W, ∏ e ∈ g.evenTranslations N,
          F (TorusFields.translate (TorusFields.siteOfInt fun i => 2 * (g.side : ℤ) * (e i : ℤ)) W) ^ 16
          ∂(WeightedResponses.wilsonLaw β N)
end YangMills.Construction.ChessboardGrids
end
