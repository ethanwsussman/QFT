import Solution.Moments.Correlations.CenteredTestsOnToriProof  import Solution.Moments.FixedReferenceBump  set_option autoImplicit false
namespace YangMills.StoppedReference  open Construction TestFunctions TopAux.NonemptyTestClasses
noncomputable def pair (c : ℝ) (i : Fin 2) (x : EuclideanFourSpace) := c * bumpQuadruple (6 / 5) (![0, 2] i) x.ofLp
/-- The centers are three units apart. Use the same normalized shape for every stop. -/ theorem normalized : ∃ c : ℝ, 0 < c ∧ MomentLaw.IsSupTestFamily 4 (6/5) (pair c) := by
  let j : Fin 2 → Fin 4 := ![0,2]; have hj : Function.Injective j := (by decide); have hd : (0 : ℝ) < 6 / 5 := (by norm_num); let X : TestSpaces.SepTupleOfCard 2 := ⟨fun i => bumpQuadruple (6 / 5) (j i), (bumpQuadruple_comp_mem hd j hj).1⟩; obtain ⟨c, R, d, hc, _, _, h⟩ := LevelTestFunctions.exists_scaling_constants X (L := 1) le_rfl; have hshape : MomentLaw.IsSupTestFamily R d (pair c) := by
    convert h 1 (by norm_num) le_rfl using 1; funext i x; simp only [LevelTestFunctions.scaledFamily, one_smul, X, pair, j]
  have near (i : Fin 2) (x : EuclideanFourSpace) (hx : x ∈ tsupport (pair c i)) (a : Fin 4) : |x a - lineCentre (6 / 5) (j i) a| ≤ 6 / 5 / 16 := (by let f := bumpQuadruple (6/5) (j i); exact (abs_le_euclidNormVec _ a).trans (tsupport_scaledBump_subset hd _ (tsupport_comp_subset_preimage f (show Continuous (fun t : EuclideanFourSpace => t.ofLp) by fun_prop) (tsupport_mul_subset_right (f := fun _ => c) hx) : x.ofLp ∈ tsupport f))); refine ⟨c, hc, hshape.abs_le_one, hshape.lipschitz, hshape.hasCompactSupport, ?_, ?_⟩
  · intro i x hx a; have ha := abs_le.mp (near i x hx a)
    suffices hcenter : |lineCentre (6 / 5) (j i) a| ≤ 3 from abs_le.mpr ⟨by linarith [(abs_le.mp hcenter).1], by linarith [(abs_le.mp hcenter).2]⟩
    fin_cases i <;> by_cases ha : a = 0 <;> norm_num [j, lineCentre, Pi.single_apply, ha]
  · intro i l hil x hx y hy; have ha := abs_le.mp (near i x hx 0); have hb := abs_le.mp (near l y hy 0); have hp := le_abs_lineCentre_sub hd (hj.ne hil); refine le_trans ?_ (le_ciSup (f := fun a => |x a - y a|) (Set.finite_range _).bddAbove 0); rcases le_abs.mp hp with hp | hp
    · { exact le_abs.mpr (.inl (by linarith)) }; · { exact le_abs.mpr (.inr (by linarith)) }
