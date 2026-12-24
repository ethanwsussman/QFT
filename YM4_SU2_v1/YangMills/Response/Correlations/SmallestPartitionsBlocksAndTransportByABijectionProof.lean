import YangMills.Gibbs.NumberOfBlocksAndImagesOfPartitions
import YangMills.Response.Bounds.AGapAmongFinitelyManyPointsProof
namespace YangMills.Construction.SetPartition.Elementary
open SetIndexedCumulants

theorem sum_parts_image {E β : Type} {M : Type*} [Fintype E] [DecidableEq E] [DecidableEq β]
    [AddCommMonoid M] (f : E ↪ β) (T : Finset β) (hT : Finset.univ.map f = T) (F : Finset (Finset β) → M) :
    ∑ π : Partitions (Finset.univ : Finset E), F (π.parts.image (Finset.map f)) = ∑ ρ : Partitions T, F ρ.parts := by
  subst T; exact Fintype.sum_bijective _ (finpartitionMap_bijective f) _ _ fun _ => rfl

end YangMills.Construction.SetPartition.Elementary
