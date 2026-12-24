import YangMills.Polymers.Contours.FlowOfTheExpansion
import YangMills.Polymers.Contours.TheExpansionReturns
import YangMills.Response.Correlations.TestFunctionsOnTheSpace
import YangMills.Response.Observables.SeveralSupportsInOneStep
noncomputable section
namespace YangMills.Construction.LevelTestFunctions
def circleRep (c v : ℝ) : ℝ := v - c * round (v / c)
def barycenterCoord {m : ℕ} (p : TorusFields.TorusPlaquette m) (a : Fin 4) : ℝ :=
  ((p.1 a).val : ℝ) + (if a = p.2.1 then 1 / 2 else 0) + (if a = p.2.2 then 1 / 2 else 0)
structure LevelData (k : ℕ) where
  fn : Fin k → TestFunctions.EuclideanFourSpace → ℝ
  windowLevel : ℕ
  scaleLevel : ℕ
  sideExponent : ℕ
  center : Fin 4 → ℝ
variable {k : ℕ}
def LevelData.period (P : LevelData k) (L : ℕ) : ℕ := 2 * L ^ P.sideExponent
def LevelData.sideAt (P : LevelData k) (L t : ℕ) : ℕ := P.period L * L ^ (P.windowLevel - t)
theorem LevelData.sideAt_mul_pow {k : ℕ} (P : LevelData k) (L u d : ℕ) (h : u + d ≤ P.windowLevel) :
    P.sideAt L (u + d) * L ^ d = P.sideAt L u := by
  have he : P.windowLevel - u = P.windowLevel - (u + d) + d := by omega
  unfold LevelData.sideAt; rw [mul_assoc, ← pow_add, ← he]
theorem LevelData.sideAt_succ_mul_side {k : ℕ} (P : LevelData k) (L u : ℕ) (h : u + 1 ≤ P.windowLevel) :
    P.sideAt L (u + 1) * L = P.sideAt L u := by simpa only [pow_one] using P.sideAt_mul_pow L u 1 h
instance (P : LevelData k) (L t : ℕ) [NeZero L] : NeZero (P.sideAt L t) :=
  ⟨mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))) (pow_ne_zero _ (NeZero.ne L))⟩
def LevelData.testWeight (P : LevelData k) (L : ℕ) (i : Fin k) (m : ℕ) : WeightedResponses.PlaquetteWeight m := fun p =>
  P.fn i (WithLp.toLp 2 fun a => (L : ℝ) ^ P.windowLevel / (L : ℝ) ^ P.scaleLevel *
    circleRep (P.period L) (barycenterCoord p a / (L : ℝ) ^ P.windowLevel - P.center a))
def LevelData.supportSites (P : LevelData k) (L : ℕ) [NeZero L] (t : ℕ) (i : Fin k) :
    Finset (TorusFields.TorusSite (P.sideAt L t)) := ResponseInTheExpansion.weightSupportSites L t
    (P.sideAt L t) (P.testWeight L i (WeightedResponses.fineSide L t (P.sideAt L t)))



end YangMills.Construction.LevelTestFunctions
end
