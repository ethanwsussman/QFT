import Solution.Renormalization.Moments.CurvatureEvent  import Solution.Ultraviolet.Response.UVResponse
/- CurvatureOfALevelOnTheDraws, LocalChainAboveALevel and LocalSizesOfTheChain.
The projected history at a successor level is the first component of the
pre-mark sample. -/
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open Construction TorusFields TorusLumps WeightedResponses  open Construction.ResponseInTheExpansion (supBall)  open scoped Classical  variable {S : SimpleModel} {p : StepParameters}
def siteAbove (L : ℕ) : (d n : ℕ) → TorusSite (fineSide L d n) → TorusSite n
  | 0, _, o => o
  | d+1, n, o => parentBlock L (siteAbove L d (n*L) o)
def ballRadius (L : ℕ) (ρ₀ : ℝ) (j : ℕ) : ℝ := 20/(L : ℝ)^j + 4*ρ₀
def logCubeScale (x : ℝ) : ℝ := ⌊Real.log x ^ 3⌋₊
def localBoxRadius (x : ℝ) : ℝ := ⌊x ^ ((1:ℝ)/20)⌋₊
def responseOfLieForm (a ρA : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n] (B : TorusBond n → S.D.traceLieAlgebra) : TorusBond (n*L) → S.D.traceLieAlgebra := fun b => ∑ c : TorusBond n, responseKernel a ρA L u b c • B c
abbrev Frames (S : SimpleModel) (p : StepParameters) := (t n : ℕ) → S.Links n → TorusBond (n*p.side) → S.D.traceLieAlgebra
def axialGaugeAt {n : ℕ} [NeZero n] (V : S.Links n) (o z : TorusSite n) : S.D.G := S.transport V o (BlockAverages.axisPath (fun i => ((z-o) i).valMinAbs) 1)
/- The chart log is zero off its domain, so smallness includes the
reconstruction identity there. -/
def markedHull (y : ℕ → ℝ) : (t n : ℕ) → [NeZero n] → MarkedSample S p t n → Finset (TorusSite n)
  | 0, n, _, u => minimalHull p (clusterRange (y 0)) (top 0 n u)
  | t+1, n, _, u => coarseHull p.side (clusterRange (y t)) (clusterRange (y (t+1))) u.2
      (markedHull y t (n*p.side) u.1.1) (minimalHull p (clusterRange (y (t+1))) (top (t+1) n u))
def StepsAvoidOrigin (y : ℕ → ℝ) (k : ℕ) (m : ℝ) : (d n : ℕ) → [NeZero n] → MarkedSample S p (k+d) n → TorusSite (fineSide p.side d n) → Prop
  | 0, _, _, _, _ => True
  | d+1, n, _, u, o =>
    StepsAvoidOrigin y k m d (n*p.side) u.1.1 o ∧ let C := minimalHull p (clusterRange (y (k+d+1))) (top (k+d+1) n u); let r := clusterRange (y (k+d)); ∀ X ∈ clusterComponents p.side r u.2 (markedHull y (k+d) (n*p.side) u.1.1) C, ¬ (X ∩ sitesInBlocks p.side C).Nonempty → Disjoint (coreBlocks p.side r X) (supBall (siteAbove p.side (d+1) n o) m)
variable (k M N : ℕ) [NeZero N]
local notation "n₁" => fineSide p.side M N
local notation "n₂" => fineSide p.side M (n₁)
def localEvent (y : ℕ → ℝ) (o : TorusSite n₂) : Set (MarkedSample S p (k+M+M) N) := let m := localBoxRadius (y k)
  {u | Disjoint (markedHull y (k+M+M) N u) (supBall (siteAbove p.side M N (siteAbove p.side M n₁ o)) m) ∧ StepsAvoidOrigin y (k+M) m M N u (siteAbove p.side M n₁ o) ∧ StepsAvoidOrigin y k m M n₁ (sampleBelow (k+M) M N u) o}
def lowerField (u : MarkedSample S p (k+M+M) N) : S.Links n₂ := top k _ (sampleBelow k M _ (sampleBelow (k+M) M N u))
