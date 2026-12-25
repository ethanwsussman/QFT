import Solution.Continuum.ReflectionPositivity.Pairing  import Solution.Continuum.Phases.MomentSymmetries
noncomputable section  open MeasureTheory Set  open scoped ComplexOrder ComplexConjugate  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.SeparatedTuples Construction.InfiniteLattice Construction.TheStatementsProvedTogether  variable {G : GaugeModel} [SecondCountableTopology G.Carrier] {ν ρ : ProbabilityMeasure (LatticeField G)} {L K : ℕ} [NeZero L] {H : Mirrors.ReflectingHyperplane} {M : Mirror G} {p : Sites → Fin 4 → Prop}
private theorem push_reflect (H : Mirrors.ReflectingHyperplane) (X : SepTuple) : (push H.reflect X).1 = X.1.map fun f => f ∘ H.reflect := by
  have hn := Mirrors.dotProduct_self_ne_zero_of_mem H.normalVec_mem; let R : ReflectionPositivity.EuclidIsometry := ⟨H.reflect,euclidNormVec_hyperplaneReflect_sub hn H.offset⟩; have he : R.symm.toFun = H.reflect := funext fun x => by exact R.bijective_toFun.1 ((R.toFun_symm x).trans (hyperplaneReflect_hyperplaneReflect hn H.offset x).symm)
  change (push R.toFun X).1 = _; rw [ReflectionPositivity.push_eq]; exact List.map_congr_left fun f _ => congrArg (fun g => f ∘ g) he
/-- These conditions concern one plaquette observable and its geometry. The same conditions give the reflected forms on arbitrary products. -/
structure MirrorTest (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L] (H : Mirrors.ReflectingHyperplane) (M : Mirror G) (p : Sites → Fin 4 → Prop) : Prop where
  upper : M.upper = Localized G p
  action : ∀ f U, coveredSmear G L K (f ∘ H.reflect) U = coveredSmear G L K f (M.act U)
  support : ∀ (f : Point → ℝ) (hf : HasCompactSupport f), tsupport f ⊆ H.positiveSide → (⟨_, (smear_formula G hc L K f hf).2.1⟩ : C(LatticeField G,ℝ)) ∈ Localized G p
variable {hc : Continuous G.normalizedRealTrace} (T : MirrorTest hc L K H M p)  include T
omit [SecondCountableTopology G.Carrier] in
theorem MirrorTest.product_act (h : M.Holds ν) (X : SepTuple) (U : LatticeField G) : product L K ν (push H.reflect X) U = product L K ν X (M.act U) := by simp only [product,push_reflect,List.map_map]; refine congrArg List.prod (List.map_congr_left fun f hf => ?_); simp only [Function.comp_apply,insertion,T.action]; exact congrArg (_ - ·) (h.1 ⟨_,(smear_formula G hc L K f (X.2.1 _ hf).2).2.1⟩)
omit [SecondCountableTopology G.Carrier] in
theorem MirrorTest.product_local (ν : ProbabilityMeasure (LatticeField G)) (X : SepTuple) (hX : X ∈ supportedIn H.positiveSide) : (⟨_,continuous_product hc L K ν X⟩ : C(LatticeField G,ℝ)) ∈ Localized G p := by choose S hS hs using (fun (i : Fin X.1.length) => T.support (X.1.get i) (X.2.1 _ (X.1.get_mem i)).2 (hX _ (X.1.get_mem i))); refine ⟨⋃ i, S i, finite_iUnion hS,fun U V he => (congrArg List.prod (List.map_congr_left fun f hf => ?_))⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf; exact congrArg (· - _) (hs i U V fun x hx => he x (mem_iUnion.mpr ⟨i,hx⟩))
omit [SecondCountableTopology G.Carrier] in
theorem MirrorTest.invariant (hν : M.Holds ν) (hρ : M.Holds ρ) : (moments L K ν ρ).IsInvariant H.reflect := by intro X; change (∫ U, product L K ν (push H.reflect X) U ∂(ρ : Measure _)) = _; simp_rw [T.product_act hν]; exact hρ.1 ⟨_,continuous_product hc L K ν X⟩
theorem MirrorTest.positive (hν : M.Holds ν) (hρ : M.Holds ρ) {ι : Type} [Fintype ι] (X : ι → SepTuple) (hX : ∀ b, X b ∈ supportedIn H.positiveSide) (c : ι → ℂ) : 0 ≤ ∑ b, ∑ b', conj (c b) * c b' * (moments L K ν ρ (SepTuple.juxt (push H.reflect (X b)) (X b')) : ℂ) := by
  let F (b) : C(LatticeField G,ℝ) := ⟨_,continuous_product hc L K ν (X b)⟩
  simp_rw [(fun b b' => show moments L K ν ρ (SepTuple.juxt (push H.reflect (X b)) (X b')) = expectation ρ (M.reflect (F b) * F b') by
    refine integral_congr_ae (.of_forall fun U => show product L K ν _ U = product L K ν (X b) (M.act U) * product L K ν (X b') U from ?_); rw [← T.product_act hν]
    simp only [product, SepTuple.juxt_val (separatedTuples_basic.1 H _ _ (hX b) (hX b')).2, List.map_append,List.prod_append])]
  exact Mirror.positive hρ T.upper F (fun b => T.product_local ν _ (hX b)) c
