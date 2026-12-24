import Solution.WilsonSubsequence  import Solution.GaugeGroups.Phases.PhaseRotation  import Solution.GaugeGroups.Phases.PeriodicPhases
noncomputable section  open Filter MeasureTheory Set  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.LimitTheorem Construction.SeparatedTuples  variable {G : GaugeModel} [SecondCountableTopology G.Carrier] (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L] (ν ρ : ProbabilityMeasure (LatticeField G))
/-- The observed field uses the common centring ν. The law for products of that field is an individual state ρ. -/ def insertion (f : Point → ℝ) (U : LatticeField G) : ℝ := coveredSmear G L K f U - ∫ V, coveredSmear G L K f V ∂(ν : Measure _)
def product (X : SepTuple) (U : LatticeField G) : ℝ := (X.1.map fun f => insertion L K ν f U).prod
def moments : TupleFunctional where
  toFun X := ∫ U, product L K ν X U ∂(ρ : Measure _)
  map_nil := by simp [product, SepTuple.nil]
omit [SecondCountableTopology G.Carrier] [NeZero L] in
theorem moments_perm : (moments L K ν ρ).IsPermInvariant := by intro X e; refine integral_congr_ae (Eventually.of_forall fun U => ?_); exact ((show (X.reorder e).1.Perm X.1 by simpa [SepTuple.reorder] using Equiv.Perm.ofFn_comp_perm e X.1.get).map (fun f => insertion L K ν f U)).prod_eq
omit [SecondCountableTopology G.Carrier] [NeZero L] in
theorem eval_moments (X : TestSpaces.SepTuple) : evalOnMap (moments L K ν ρ) X = ∫ U, ∏ i, insertion L K ν (X.2.1 i) U ∂(ρ : Measure _) := by simp only [evalOnMap,moments,product,TupleLists.toList,List.map_ofFn,List.prod_ofFn,Function.comp_def]
include hc
omit [SecondCountableTopology G.Carrier] in
theorem continuous_insertion (f : Point → ℝ) (hf : HasCompactSupport f) : Continuous (insertion L K ν f) := (smear_formula G hc L K f hf).2.1.sub continuous_const
omit [SecondCountableTopology G.Carrier] in
theorem continuous_product (X : SepTuple) : Continuous (product L K ν X) := by
  rw [funext (fun U => show product L K ν X U = ∏ i, insertion L K ν (X.1.get i) U by
    unfold product; let P := fun f => insertion L K ν f U
    change (X.1.map P).prod = ∏ i, (P ∘ X.1.get) i; rw [← List.prod_ofFn,← List.map_ofFn,List.ofFn_get])]
  exact continuous_finsetProd _ fun i _ => continuous_insertion hc L K ν _ (X.2.1 _ (X.1.get_mem i)).2
omit [SecondCountableTopology G.Carrier] in
private theorem smear_linear {f g : Point → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) (a b : ℝ) (U : LatticeField G) : coveredSmear G L K (a • f + b • g) U = a * coveredSmear G L K f U + b * coveredSmear G L K g U := by
  have hs {u : Point → ℝ} (hu : HasCompactSupport u) (c : ℝ) : Summable fun q => c * (latticeEnergy G U q * u (physicalCenter L K q)) :=
    by apply Summable.mul_left; exact summable_of_hasFiniteSupport ((show (Function.support (u ∘ physicalCenter L K)).Finite from (smear_formula G hc L K u hu).1).subset fun _ h => right_ne_zero_of_mul h)
  rw [coveredSmear,coveredSmear,coveredSmear,← tsum_mul_left,← tsum_mul_left,← (hs hf a).tsum_add (hs hg b)]; exact tsum_congr fun q => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
theorem insertion_linear {f g : Point → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) (a b : ℝ) (U : LatticeField G) : insertion L K ν (a • f + b • g) U = a * insertion L K ν f U + b * insertion L K ν g U := by have hi {u : Point → ℝ} (hu : HasCompactSupport u) := (smear_formula G hc L K u hu).2.1.integrable_of_hasCompactSupport (μ := (ν : Measure _)) (HasCompactSupport.of_compactSpace _); simp only [insertion,smear_linear hc L K hf hg]; rw [integral_add ((hi hf).const_mul a) ((hi hg).const_mul b),integral_const_mul,integral_const_mul]; ring
theorem moments_linear : (moments L K ν ρ).IsEntrywiseLinear := by
  intro k i a b f g h hf hg hh hfg hi hhf; let X : SepTuple := ⟨_,hf⟩; let Y : SepTuple := ⟨_,hg⟩; let Z : SepTuple := ⟨_,hh⟩; have hint (T : SepTuple) := (continuous_product hc L K ν T).integrable_of_hasCompactSupport (μ := (ρ : Measure _)) (HasCompactSupport.of_compactSpace _); change (∫ U, product L K ν Z U ∂(ρ : Measure _)) = a * (∫ U, product L K ν X U ∂(ρ : Measure _)) + b * ∫ U, product L K ν Y U ∂(ρ : Measure _)
  simp only [(fun U => show product L K ν Z U = a * product L K ν X U + b * product L K ν Y U by
    let P (w : RealValued) := insertion L K ν w U
    have split (w : Fin k → RealValued) (hw : IsDisjointlySupported (List.ofFn w))
        (h : ∀ l, l ≠ i → w l = f l) : product L K ν ⟨_,hw⟩ U = P (w i) * ∏ l ∈ Finset.univ.erase i, P (f l) := by
      rw [product,List.map_ofFn,List.prod_ofFn,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact congrArg (P (w i) * ·) (Finset.prod_congr rfl fun l hl => congrArg P (h l (Finset.mem_erase.mp hl).1))
    rw [split h hh hhf,split f hf (fun _ _ => rfl),split g hg (fun l hl => (hfg l hl).symm),hi]; unfold P
    rw [insertion_linear hc L K ν (hf.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2 (hg.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2,add_mul,mul_assoc,mul_assoc])]
  rw [integral_add ((hint X).const_mul a) ((hint Y).const_mul b),integral_const_mul,integral_const_mul]
end YangMills.Wilson.MomentLimits.PhaseWindow  end  section  open Filter MeasureTheory Set  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.SeparatedTuples Construction.MomentLaw Construction.InfiniteLattice  variable {G : GaugeModel} [SecondCountableTopology G.Carrier] (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L] (ν ρ : ProbabilityMeasure (LatticeField G))
omit [SecondCountableTopology G.Carrier] [NeZero L] in
theorem translate_smear {v : Point} {z : Sites} (hz : ∀ i, v i = (z i : ℝ) * refinedSpacing L K) (U : LatticeField G) (f : Point → ℝ) : coveredSmear G L K (fun x => f (x-v)) U = coveredSmear G L K f (shift z U) := by
  let e : Equiv.Perm IntPlaquette := Equiv.prodCongr (Equiv.addRight z) (Equiv.refl _); unfold coveredSmear; rw [← e.tsum_eq]; refine tsum_congr fun q => ?_
  simp only [(show physicalCenter L K (e q) - v = physicalCenter L K q by
    change physicalCenter L K (q.1+z,q.2) - v = _; funext i; simp only [physicalCenter,intBarycenter,PiLp.toLp_apply,Pi.sub_apply, Pi.add_apply,Int.cast_add,hz,refinedSpacing,PeriodicLattice.meshSize]
    ring)]; change latticeEnergy G U (q.1+z,q.2) * _ = _
  simp [latticeEnergy,shift,add_right_comm]
include hc in
omit [SecondCountableTopology G.Carrier] in
theorem moments_shift (hν : Stationary ν) (hρ : Stationary ρ) (v : Point) (hv : ∀ i, ∃ q : ℤ, v i = (q : ℝ) * refinedSpacing L K) : (moments L K ν ρ).IsInvariant (translate v) := by
  choose z hz using hv; have he (f : Point → ℝ) (hf : HasCompactSupport f) (U : LatticeField G) : insertion L K ν (fun x => f (x-v)) U = insertion L K ν f (shift z U) := by simp only [insertion,translate_smear L K hz]; exact congrArg (_ - ·) (hν z ⟨_,(smear_formula G hc L K f hf).2.1⟩)
  intro X
  change (∫ U, product L K ν (push (translate v) X) U ∂(ρ : Measure _)) = _; simp_rw [(fun U => show product L K ν (push (translate v) X) U = product L K ν X (shift z U) by
    simp only [product,ReflectionPositivity.push_translate_eq,ReflectionPositivity.push_translate,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun f hf => he f (X.2.1 _ hf).2 U))]
  exact hρ z ⟨_,continuous_product hc L K ν X⟩
