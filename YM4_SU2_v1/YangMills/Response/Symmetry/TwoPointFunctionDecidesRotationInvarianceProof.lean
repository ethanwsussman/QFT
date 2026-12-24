import YangMills.Continuum.Symmetry.TwoPointFunctionDecidesRotationInvariance
import YangMills.Response.Symmetry.MomentsAndConnectedFunctionsUnderAnOrthogonalMap
namespace YangMills.Construction.EuclideanFunctionals.TwoPointRotationCriterion
theorem productBoundCriterion_holds (hTwo : TwoPointTopFrequency.Holds) (hLaw : MaxFrequencyLaw.Holds)
    (hPlane : FullOrthogonalInvariance.Holds) : ProductBoundCriterion := by
  intro m S σ hcone p C c hB hPos hDecay
  let base : PlaneStandingData m S :=
    { frac := c
      frac_mem := ⟨hB.pos_fraction, hB.fraction_lt_quarter⟩
      sigma := σ
      cone := hcone
      expo := p
      expo_pos := hB.pos_exponent
      labelConst := fun φ => C φ.1
      boundWith_labelConst := fun φ η hη => hB.le_bound η hη.1 hη.2 φ.1 φ.2 }
  let d : PlaneDataWithAperture m S := ⟨base, ⟨Real.pi / 8, by
    constructor
    · positivity
    · linarith [Real.pi_pos]⟩⟩
  exact hPlane m S d fun n _ => hLaw m S d (hTwo m S d hPos hDecay) n
end YangMills.Construction.EuclideanFunctionals.TwoPointRotationCriterion
