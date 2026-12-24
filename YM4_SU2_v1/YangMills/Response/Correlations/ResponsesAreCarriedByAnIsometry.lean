import YangMills.Polymers.Observables.WilsonResponses
import YangMills.Polymers.Contours.HaarOfFieldsIsKept
import YangMills.Polymers.Contours.MirrorOfABox
namespace YangMills.Construction.SmallTorusCopies
open MeasureTheory
noncomputable def doubledSiteImage {m : ℕ} (g : TorusFields.TorusIsometry) (d : TorusFields.TorusSite (2 * m)) :
    TorusFields.TorusSite (2 * m) :=
  fun i => (g.axisSign i : ZMod (2 * m)) * d (g.axisPerm i) + 2 * (g.offset i : ZMod (2 * m))
def WeightTransported {m : ℕ} (g : TorusFields.TorusIsometry) (w w' : WeightedResponses.PlaquetteWeight m) : Prop :=
  ∀ p p' : WeightedResponses.OrientedPlaquette m,
    WeightedResponses.doubledBarycentre p'.1 = doubledSiteImage g (WeightedResponses.doubledBarycentre p.1) → w' p'.1 = w p.1

open TorusFields TorusLumps WeightedResponses ResponseInTheExpansion FieldHaar
section Barycentres
variable {m : ℕ}
noncomputable def doubleCoord (m : ℕ) (u : ZMod m) : ZMod (2 * m) := ((2 * u.val : ℕ) : ZMod (2 * m))
theorem doubleCoord_intCast [NeZero m] (k : ℤ) : doubleCoord m (k : ZMod m) = 2 * (k : ZMod (2 * m)) := by
  have hzero : (2 * (m : ZMod (2 * m))) = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
  unfold doubleCoord
  rw [Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_natCast (k : ZMod m).val, ZMod.val_intCast, Int.emod_def]
  push_cast; linear_combination -((k / (m : ℤ) : ℤ) : ZMod (2 * m)) * hzero
theorem doubledBarycentre_apply (y : TorusSite m) (a b i : Fin 4) :
    doubledBarycentre ((y, a, b) : TorusPlaquette m) i = doubleCoord m (y i) + (((if i = a then 1 else 0 : ℤ)) : ZMod (2 * m)) +
      (((if i = b then 1 else 0 : ℤ)) : ZMod (2 * m)) := by
  unfold doubledBarycentre doubleCoord; simp only; push_cast
  split_ifs <;> simp
private theorem unitStep_coord (a i : Fin 4) (c : Prop) [Decidable c] :
    ((if c then 0 else unitStep m a : TorusSite m)) i = (((if c then 0 else if i = a then 1 else 0 : ℤ)) : ZMod m) := by
  by_cases hc : c
  · simp [hc]
  · by_cases hi : i = a <;> simp [hc, hi, unitStep]
private theorem axisSign_mul_indicator (g : TorusIsometry) (i a : Fin 4) :
    g.axisSign i * (if i = g.imageAxis a then 1 else 0 : ℤ) =
      (if i = g.imageAxis a then 1 else 0 : ℤ) - 2 * (if g.axisSign (g.imageAxis a) = 1 then 0 else if i = g.imageAxis a then 1 else 0 : ℤ) := by
  rcases (open Classical in Decidable.em (i = g.imageAxis a)) with rfl | hi
  · rcases g.axisSign_unit (g.imageAxis a) with s | s <;> simp [s]
  · simp [hi]
private theorem doubledBarycentre_imageCorner [NeZero m] (g : TorusIsometry) (x : TorusSite m) (μ ν : Fin 4) :
    doubledBarycentre ((g.imageCorner x μ ν, g.imageAxis μ, g.imageAxis ν) : TorusPlaquette m) =
      doubledSiteImage g (doubledBarycentre ((x, μ, ν) : TorusPlaquette m)) := funext fun i => by
  rw [doubledBarycentre_apply]; unfold doubledSiteImage; rw [doubledBarycentre_apply]
  have haxis (a : Fin 4) : g.axisPerm i = a ↔ i = g.imageAxis a := g.axisPerm.apply_eq_iff_eq_symm_apply
  simp only [haxis]
  set eμ : ℤ := if i = g.imageAxis μ then 1 else 0 with heμ
  set eν : ℤ := if i = g.imageAxis ν then 1 else 0 with heν
  set dμ : ℤ := if g.axisSign (g.imageAxis μ) = 1 then 0 else if i = g.imageAxis μ then 1 else 0 with hdμ
  set dν : ℤ := if g.axisSign (g.imageAxis ν) = 1 then 0 else if i = g.imageAxis ν then 1 else 0 with hdν
  set u : ℤ := ((x (g.axisPerm i)).cast : ℤ) with hu
  have hxu : x (g.axisPerm i) = (u : ZMod m) := by rw [hu]; simp
  have hcorner : g.imageCorner x μ ν i = ((g.axisSign i * u + g.offset i - dμ - dν : ℤ) : ZMod m) := by
    simp only [TorusIsometry.imageCorner, Pi.sub_apply, unitStep_coord, TorusIsometry.mapSite, hxu, hdμ, hdν]
    push_cast; ring
  rw [hcorner, hxu, doubleCoord_intCast, doubleCoord_intCast]
  have key : 2 * (g.axisSign i * u + g.offset i - dμ - dν) + eμ + eν = g.axisSign i * (2 * u + eμ + eν) + 2 * g.offset i := by
    linear_combination -(axisSign_mul_indicator g i μ) - (axisSign_mul_indicator g i ν)
  have hcast := congrArg (fun k : ℤ => (k : ZMod (2 * m))) key
  push_cast at hcast ⊢; exact hcast
private theorem doubledBarycentre_mapPlaquette [NeZero m] (g : TorusIsometry) (p : TorusPlaquette m) :
    doubledBarycentre (g.mapPlaquette p) = doubledSiteImage g (doubledBarycentre p) := by
  obtain ⟨x, μ, ν⟩ := p; rw [← doubledBarycentre_imageCorner]
  simp only [TorusIsometry.mapPlaquette]; split_ifs
  · rfl
  · funext i; rw [doubledBarycentre_apply, doubledBarycentre_apply, add_right_comm]
end Barycentres
variable {n : ℕ} [NeZero n] in
theorem weight_mapPlaquette {g : TorusIsometry} {w w' : PlaquetteWeight n} (hw : WeightTransported g w w')
    {p : TorusPlaquette n} (hp : p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n))) : w' (g.mapPlaquette p) = w p :=
  hw ⟨p, (mem_plaquettesIn.mp hp).1⟩ ⟨g.mapPlaquette p, mapPlaquette_lt g (mem_plaquettesIn.mp hp).1⟩
    (doubledBarycentre_mapPlaquette g p)
-- Blocks
variable {L n : ℕ} [NeZero L] [NeZero n]
private theorem centredDiv_neg (hL : Odd L) (k : ℤ) :
    (-k + ((L : ℤ) - 1) / 2) / (L : ℤ) = -((k + ((L : ℤ) - 1) / 2) / (L : ℤ)) := by
  have hp : (0 : ℤ) < L := by exact_mod_cast hL.pos
  have div_le (u v : ℤ) : u / (L : ℤ) ≤ v ↔ u < (v + 1) * (L : ℤ) :=
    Int.lt_add_one_iff.symm.trans (Int.ediv_lt_iff_lt_mul hp)
  refine eq_of_forall_le_iff fun q => ?_
  rw [Int.le_ediv_iff_mul_le hp, le_neg, div_le, add_mul, one_mul, neg_mul]
  obtain ⟨j, hj⟩ := hL; omega
private theorem parentBlock_scaledLift (hL : Odd L) (g : TorusIsometry) (z : TorusSite (n * L)) :
    parentBlock L ((g.scaledLift L).mapSite z) = g.mapSite (parentBlock L z) := funext fun i => by
  set u : ℤ := ((z (g.axisPerm i)).cast : ℤ) with hu
  have hzu : z (g.axisPerm i) = (u : ZMod (n * L)) := by rw [hu]; simp
  rw [parentBlock_apply_intCast ((g.scaledLift L).mapSite z) i (g.axisSign i * u + (L : ℤ) * g.offset i) (by
    simp only [TorusIsometry.mapSite, TorusIsometry.scaledLift, hzu, Int.cast_add, Int.cast_mul]),
    add_right_comm _ ((L : ℤ) * g.offset i), Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne L))]
  unfold parentBlock; simp only [TorusIsometry.mapSite, hu]
  rcases g.axisSign_unit i with s | s
  · simp [s]
  · rw [s, neg_one_mul, centredDiv_neg hL]; simp [s]
alias SharedEstimates.parentBlock_scaledLift := parentBlock_scaledLift
end YangMills.Construction.SmallTorusCopies
