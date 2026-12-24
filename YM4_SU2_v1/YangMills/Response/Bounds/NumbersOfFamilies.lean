import YangMills.Polymers.Contours.EffectiveDensityOfAStep
namespace YangMills.Construction.FamilyNorms
open TorusLumps
def HasUnitPlaneValue (h : LocalDensity) (v : ℝ) : Prop :=
  HasLimitSecondDeriv h ∧ HasSum (limitFormTerm h unitPlaneCurvature unitPlaneCurvature) v
end YangMills.Construction.FamilyNorms
