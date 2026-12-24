import Mathlib
universe u
namespace YangMills.Construction.Conventions
noncomputable def signedConj (s : ℤˣ) (z : ℂ) : ℂ :=
  if s = 1 then z else starRingEnd ℂ z
noncomputable def signedConjFun {X : Type u} (s : ℤˣ) (f : X → ℂ) : X → ℂ := fun x => signedConj s (f x)
end YangMills.Construction.Conventions
