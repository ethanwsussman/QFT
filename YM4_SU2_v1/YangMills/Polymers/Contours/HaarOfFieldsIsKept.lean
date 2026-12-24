import YangMills.Minimizers.FieldsOnATorus
open MeasureTheory
namespace YangMills.Construction.FieldHaar
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
def HaarInvariantUnderSymmetries : Prop := ∀ (n : ℕ) [NeZero n], (∀ g : TorusSite n → UnitQuaternion,
    MeasurePreserving (gaugeTransform g) (fieldHaar n) (fieldHaar n)) ∧ ∀ g : TorusIsometry,
    ∃ Ψ : TorusField n → TorusField n, MeasurePreserving Ψ (fieldHaar n) (fieldHaar n) ∧ ∀ W, g.Transports W (Ψ W)
end YangMills.Construction.FieldHaar
