import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Continuum.Tests.RulesOfTheOrthogonalAction  import Solution.Gibbs.Reflection.CubeReflections  set_option autoImplicit false
noncomputable section  open MeasureTheory Filter Topology Set  namespace YangMills.Construction.ReflectionPositivity
def reflectionGroupIsometry (g : DirectionPictures.axisReflectionGroup) : EuclidIsometry where
  toFun := g.1
  preserves_dist := (DirectionPictures.axisReflectionGroup_isometry g.2).1
def axisReflectionElem (i : Fin 4) : DirectionPictures.axisReflectionGroup := ⟨DirectionPictures.siteReflectPerm i, Subgroup.subset_closure (Set.mem_range_self i)⟩
def mirrorTuple (i : Fin 4) (g : DirectionPictures.axisReflectionGroup) (X : Tuple) : Tuple := push (reflectionGroupIsometry (axisReflectionElem i)) (push (reflectionGroupIsometry g) X)
def translatedTuple (w : ℝ) (i : Fin 4) (g : DirectionPictures.axisReflectionGroup) (X : Tuple) : Tuple := push (EuclidIsometry.translate ((2 * w) • PeriodicLattice.coordVec i)) (push (reflectionGroupIsometry g) X)
def mirrorCorrelation (σ : Tuple → ℝ) (w : ℝ) (X : Tuple) (p : Fin 4 × DirectionPictures.axisReflectionGroup) : ℝ := open Classical in
  if h : Concatenable (mirrorTuple p.1 p.2 X) (translatedTuple w p.1 p.2 X) then σ (concat _ _ h)
  else 0
def functionalSize (σ : Tuple → ℝ) (w : ℝ) (X : Tuple) : ℝ := sSup (Set.range (mirrorCorrelation σ w X))
