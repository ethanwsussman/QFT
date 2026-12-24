import YangMills.Flow.Towers.ChessboardOfABareGrid
open MeasureTheory
namespace YangMills.Construction.ChessboardGrids
open scoped Classical
theorem chessboardEstimate_from_periodicGrid (hB : ChessboardTori.GridBasicProperties.Statement)
    (hC : ChessboardTori.ChessboardBoundOnReflectionGrids.Statement) : chessboardEstimateStatement := by
  rintro L M N _ β G hL hLlarge hM hβ hN ⟨p, hp, hpM, hs⟩
  let D : ChessboardTori.ChessboardSetup := ⟨⟨L, ⟨hL, by omega⟩, 1, ⟨M - 1, by omega⟩⟩, β, hβ⟩
  let grid : ChessboardTori.ReflectionGrid D := ⟨((p - 1 : ℕ) : ℤ), by change 1 - (1 : ℤ) ≤ _; omega,
      fun i => ((G.offset i : ℝ) + 1 / 2) * D.mesh,
      fun i => ⟨G.offset i, mul_comm _ _⟩⟩
  have hLpos : 0 < L := hL.pos; have hLn : (L : ℝ) ≠ 0 := (by exact_mod_cast hLpos : (0 : ℝ) < L).ne'
  have hMstep : (D.m : ℕ) + (D.K : ℕ) = M := by change M - 1 + 1 = M; omega
  have hpstep : p - 1 + 1 = p := by omega
  have hmesh : D.mesh = (L : ℝ)⁻¹ := by change (L : ℝ) ^ (-(1 : ℤ)) = _; simp
  have hN' : N = 2 * D.L ^ ((D.m : ℕ) + (D.K : ℕ)) := by rw [hMstep]; exact hN
  have hSide : grid.cellSide = (G.side : ℝ) * D.mesh := by
    change (L : ℝ) ^ ((p - 1 : ℕ) : ℤ) = (G.side : ℝ) * D.mesh
    have hPow : (L : ℝ) ^ p = (L : ℝ) ^ (p - 1) * L := by rw [← pow_succ, hpstep]
    rw [hmesh, hs, Nat.cast_pow, zpow_natCast, hPow]; field_simp
  have hcoord : CellWindows.BareGridCoordinates D grid G N := ⟨hN', hSide, fun _ => rfl⟩
  have hspos : 0 < G.side := hs ▸ pow_pos hLpos _
  have hfit : G.Compatible N :=
    ⟨hspos, by show 2 * G.side ∣ N; rw [hs, hN]; exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow L hpM)⟩
  have hLarge : 2 * grid.cellSide ≤ PeriodicLattice.torusSide D.L D.m := by
    rw [hSide, ← hcoord.period, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ D.mesh_pos.le
    exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hfit.two_mul_side_dvd
  suffices hNtwo : 2 < N from hcoord.chessboardEstimate hfit hLarge hB hC (ClusterExpansionOfAStep.wilsonMeasureOnTorusFields D.L D.m D.K N hN' hNtwo)
  rw [hN]
  have hPow := Nat.le_self_pow (by omega : M ≠ 0) L; omega
end YangMills.Construction.ChessboardGrids
