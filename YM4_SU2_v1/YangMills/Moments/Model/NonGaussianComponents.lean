import YangMills.Moments.InsertionBoundOfAReconstructionFromTheBoundOnTheFreeSlabProof
import YangMills.Moments.Model.ReflectionAndFactorization
import YangMills.Moments.Model.DecayOfMixedCycles
import YangMills.Moments.Model.TheTopAtTheExpansion
import YangMills.Continuum.Spectrum.ReflectedUpperFromDyadicLimitsProof
noncomputable section
open Filter MeasureTheory Topology

namespace YangMills.Construction.AxialTransfer
open TestSpaces (SepTupleOfCard sepRestrict)
open TestSpaces.CumulantInversion (blockProductSum momentCumulantSum)
open SeparatedTuples LimitTheorem TupleLists TotalDensities TotalDensitySystem
open InfiniteLattice (AmbientSpace)
open TimeAxis (timeReflection)
variable {n : ℕ}
private abbrev E4 := TestFunctions.EuclideanFourSpace

theorem moved_dy_eval {σ : TupleFunctional} (h : TupleSymmetries σ) (X : SepTupleOfCard n)
    (v : AmbientSpace) (i : ℕ) : evalOnMap σ ⟨n,dy (moved X v) i⟩ = evalOnMap σ ⟨n,dy X i⟩ := by
  suffices e : dy (moved X v) i = moved (dy X i) (((2:ℝ)^i)⁻¹ • v) by rw [e, moved_eval h]
  refine Subtype.ext (funext fun j => funext fun x => ?_)
  change X.1 j ((2:ℝ)^i • x - v) = X.1 j ((2:ℝ)^i • (x - ((2:ℝ)^i)⁻¹ • v))
  rw [smul_sub, smul_inv_smul₀ (by positivity)]

theorem pair_dy (X : SepTupleOfCard n) (h : Upper X) (i : ℕ) : dy (pair X h) i = pair (dy X i) (upper_dy h i) := by
  refine Subtype.ext (funext fun j => funext fun x => ?_)
  change Fin.append (mirror X).1 X.1 j ((2:ℝ)^i • x) = Fin.append (mirror (dy X i)).1 (dy X i).1 j x
  induction j using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]; change X.1 k (timeReflection ((2:ℝ)^i • x)) = X.1 k ((2:ℝ)^i • timeReflection x)
    apply congrArg (X.1 k); funext j
    fin_cases j <;> simp [timeReflection]
  | right k => simp only [Fin.append_right]; rfl

def velocity (n : ℕ) (j : Fin (n+n)) : E4 := WithLp.toLp 2 (if j ∈ leftGroup n then -up else up)

theorem velocity_mix {J : Finset (Fin (n+n))} (ha : (J ∩ leftGroup n).Nonempty) (hb : (J \ leftGroup n).Nonempty) :
    ∃ i j, SchwingerFunctions.restrictTuple (velocity n) J i ≠ SchwingerFunctions.restrictTuple (velocity n) J j := by
  obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb
  obtain ⟨i, hi⟩ := (show a ∈ Set.range (J.orderEmbOfFin rfl) from by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_inter.mp ha).1)
  obtain ⟨j, hj⟩ := (show b ∈ Set.range (J.orderEmbOfFin rfl) from by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_sdiff.mp hb).1)
  refine ⟨i,j,fun e => ?_⟩; have eq := congrArg (fun x : E4 => x 3) e
  norm_num [SchwingerFunctions.restrictTuple,hi,hj,velocity,(Finset.mem_inter.mp ha).2,
    (Finset.mem_sdiff.mp hb).2,up] at eq

theorem pair_shift (X : SepTupleOfCard n) (r : ℝ) (h : ∀ t : ℕ, Upper (moved X ((r+t) • up))) (t : ℕ) :
    (pair _ (h t)).1 = fun j x => (pair _ (h 0)).1 j (x - WithLp.ofLp ((t:ℝ) • velocity n j)) := by
  funext j x; let U (s : ℕ) := moved X ((r+s) • up)
  change Fin.append (mirror (U t)).1 (U t).1 j x =
    Fin.append (mirror (U 0)).1 (U 0).1 j (x - WithLp.ofLp ((t:ℝ) • velocity n j))
  induction j using Fin.addCases with
  | left i =>
    have hi : Fin.castAdd n i ∈ leftGroup n := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [Fin.append_left,velocity,ite_eq_left hi]
    change X.1 i (timeReflection x - (r+t) • up) = X.1 i (timeReflection (x - (t:ℝ) • (-up)) - (r+((0:ℕ):ℝ)) • up)
    apply congrArg (X.1 i); funext j
    fin_cases j <;> simp [timeReflection,up]; ring
  | right i =>
    have hi : Fin.natAdd n i ∉ leftGroup n := (Finset.mem_sdiff.mp
      (show Fin.natAdd n i ∈ Finset.univ \ leftGroup n by
        rw [left_right]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _,rfl⟩)).2
    simp only [Fin.append_right,velocity,ite_eq_right hi]
    change X.1 i (x - (r+t) • up) = X.1 i ((x - (t:ℝ) • up) - (r+((0:ℕ):ℝ)) • up)
    apply congrArg (X.1 i); simp only [add_smul,Nat.cast_zero,add_zero]; abel

def slope (i : ℕ) := TrajectoryData.logSlope * Real.log ((2:ℝ)^i)
def moment (σ : TupleFunctional) (X : SepTupleOfCard n) (i : ℕ) (J : Finset (Fin n)) :=
  slope i ^ J.card * evalOnMap σ ⟨_,sepRestrict (dy X i) J⟩
theorem moment_zero (σ : TupleFunctional) (X : SepTupleOfCard n) (i : ℕ) : moment σ X i ∅ = 1 := by
  rw [moment,TestSpaces.sepRestrict_empty,Finset.card_empty,pow_zero,one_mul,evalOnMap,
    TupleLists.toList_sepTupleNil,σ.map_nil]
theorem moment_cumulant (σ : TupleFunctional) (X : SepTupleOfCard n) (i : ℕ) (J : Finset (Fin n)) :
    momentCumulantSum (moment σ X i) J = slope i ^ J.card * connectedFn σ (dy (sepRestrict X J) i) :=
  scaled_cumulant σ (dy X i) (slope i) J
theorem centered_single (S : CumulantFamily) (hn : n = 1) (X : SepTupleOfCard n) : connectedFn (centredOf S) X = 0 := by
  subst n
  rw [connectedFn, TestSpaces.cumulant_single, evalOnMap_centredOf, TestSpaces.centredOfCumulants_single]

variable {S : CumulantFamily} {A : DecompositionData}

theorem base_limit (h : ShortDistanceMixture S) (hn : n ≤ 8) (X : SepTupleOfCard n)
    (J : Finset (Fin n)) : ∃ C, Tendsto (fun i => moment (centredOf S) X i J) atTop (𝓝 C) := by
  have H (D : Finset (Fin n)) (hD : D.Nonempty) :
      ∃ C, Tendsto (fun i => momentCumulantSum (moment (centredOf S) X i) D) atTop (𝓝 C) := by
    have hp := Finset.card_pos.mpr hD
    have h8 := (show D.card ≤ n from by simpa using Finset.card_le_univ D).trans hn
    simp only [moment_cumulant]; by_cases h2 : 2 ≤ D.card
    · let : NeZero D.card := ⟨by omega⟩
      exact ⟨_,h D.card h2 h8 (sepRestrict X D) (dy (sepRestrict X D)) (fun _ => rfl)⟩
    · refine ⟨0, ?_⟩
      simp only [centered_single _ (show D.card = 1 by omega), mul_zero]; exact tendsto_const_nhds
  choose! c hc using H
  exact ⟨_,moment_limit _ (moment_zero _ _) c hc J⟩

theorem pair_limit (h : ShortDistanceMixture S) (hn : n ≤ 4) (X : SepTupleOfCard n)
    (r : ℝ) (hX : ∀ t : ℕ, Upper (moved X ((r+t) • up))) (J : Finset (Fin (n+n))) (hJ : J.Nonempty) :
    ∃ c : ℝ, Tendsto (fun p : ℕ × ℕ => momentCumulantSum (moment (centredOf S) (pair _ (hX p.1)) p.2) J)
    (atTop.curry atTop) (𝓝 c) ∧ ((J ∩ leftGroup n).Nonempty → (J \ leftGroup n).Nonempty → c = 0) := by
  have hp := Finset.card_pos.mpr hJ
  have h8 := (show J.card ≤ n+n from by simpa using Finset.card_le_univ J).trans (show n+n ≤ 8 by omega)
  simp only [moment_cumulant]; by_cases h2 : 2 ≤ J.card
  swap
  · refine ⟨0,?_,fun _ _ => rfl⟩
    simp only [centered_single _ (show J.card = 1 by omega),mul_zero]; exact tendsto_const_nhds
  let : NeZero J.card := ⟨by omega⟩; let F (t : ℕ) := sepRestrict (pair _ (hX t)) J
  obtain ⟨C,hC,hzero⟩ := CyclicFormula.shift_limit h2 (F 0) (SchwingerFunctions.restrictTuple (velocity n) J)
  refine ⟨C,?_,fun ha hb => hzero (velocity_mix ha hb)⟩
  have ht : Tendsto (fun t => shortDistanceLimit (F t).1) atTop (𝓝 C) := by
    refine hC.congr fun t => congrArg shortDistanceLimit (funext fun j => funext fun x => ?_)
    exact (congrFun (congrFun (pair_shift X r hX t) (J.orderEmbOfFin rfl j)) x).symm
  exact iterated_tendsto (f := fun t i => slope i ^ J.card * connectedFn (centredOf S) (dy (F t) i))
    ht fun t => h J.card h2 h8 (F t) (dy (F t)) (fun _ => rfl)

theorem variance_decay (h : ShortDistanceMixture S) (hσ : TupleSymmetries (centredOf S))
    (hA : A.IsMixtureOf (centredOf S)) (hp : ∀ ξ, TupleSymmetries (A.comp ξ)) (hn : n ≤ 4) (X : SepTupleOfCard n) :
    Tendsto (fun i => ∫ ξ, (slope i ^ n * evalOnMap (A.comp ξ) ⟨n,dy X i⟩ -
        slope i ^ n * evalOnMap (centredOf S) ⟨n,dy X i⟩)^2 ∂A.law) atTop (𝓝 0) := by
  obtain ⟨r,hX⟩ := upper_move X
  have hc := cluster (leftGroup n) (fun p : ℕ × ℕ => moment (centredOf S) (pair _ (hX p.1)) p.2)
    (fun _ => moment_zero _ _ _) (pair_limit h hn X r hX) Finset.univ
  refine limit_zero_of_iterated_bound (fun _ => integral_nonneg fun _ => sq_nonneg _) hc ?_
  rintro ⟨t,i⟩; let U := moved X ((r+t) • up); have hu : Upper (dy U i) := upper_dy (hX t) i
  have hv := mul_le_mul_of_nonneg_left (variance hA hp (half _ hu)) (sq_nonneg (slope i ^ n))
  rw [← integral_const_mul, pair_cross] at hv
  simp only [Finset.univ_inter, left_right]; unfold moment
  rw [pair_dy, TestSpaces.sepRestrict_univ, restrict_left, restrict_right,
    mirror_eval hσ _ (upper_dy (hX t) i), moved_dy_eval hσ, Finset.card_univ, Fintype.card_fin, pow_add]
  have hl : (leftGroup n).card = n := by simp [leftGroup]
  have hr : (rightGroup n).card = n := by simp [rightGroup]
  rw [hl,hr]
  have H (ξ) : A.comp ξ (half _ hu).1 = evalOnMap (A.comp ξ) ⟨n,dy X i⟩ := moved_dy_eval (hp ξ) _ _ _
  have H' : centredOf S (half _ hu).1 = evalOnMap (centredOf S) ⟨n,dy X i⟩ := moved_dy_eval hσ _ _ _
  simp_rw [← mul_sub, mul_pow]
  simp_rw [H, H'] at hv; refine hv.trans ?_
  change (slope i ^ n)^2 * (evalOnMap (centredOf S) ⟨_,pair _ hu⟩ - (evalOnMap (centredOf S) ⟨n,dy X i⟩) ^ 2) ≤ _
  exact le_of_eq (by ring)

theorem full_cumulant (σ : TupleFunctional) (X : SepTupleOfCard n) (i : ℕ) :
    momentCumulantSum (moment σ X i) Finset.univ = slope i ^ n * connectedFn σ (dy X i) := by
  exact (scaled_cumulant σ (dy X i) (slope i) Finset.univ).trans
    (congrArg (fun Z : TestSpaces.SepTuple => slope i ^ Z.1 * connectedFn σ Z.2) (TestSpaces.sepRestrict_univ (dy X i)))

theorem positive_at_scale [NeZero n] (h : ShortDistanceMixture S) (hC : HasCumulants (centredOf S) S) (hn : 2 ≤ n)
    (h8 : n ≤ 8) (X : SepTupleOfCard n) (hpos : 0 < shortDistanceLimit X.1) : ∃ i, 0 < S n hn (dy X i) := by
  obtain ⟨i,hi⟩ := ((h n hn h8 X (dy X) (fun _ => rfl)).eventually (Ioi_mem_nhds hpos)).exists
  have hb : 0 ≤ TrajectoryData.logSlope * Real.log ((2:ℝ)^i) :=
    mul_nonneg TrajectoryData.logSlope_pos.le (Real.log_nonneg (one_le_pow₀ (by norm_num)))
  refine ⟨i,?_⟩; rw [← hC n hn (dy X i)]; exact pos_of_mul_pos_right hi (pow_nonneg hb _)

theorem component_positive (h : ShortDistanceMixture S) (hσ : TupleSymmetries (centredOf S))
    (hA : A.IsMixtureOf (centredOf S)) (hp : ∀ ξ, TupleSymmetries (A.comp ξ)) (X : SepTupleOfCard 4)
    (hpos : 0 < shortDistanceLimit X.1) : ∀ᵐ ξ ∂A.law, ∃ i, 0 < connectedFn (A.comp ξ) (dy X i) := by
  let := hA.compact
  let := hA.isProb
  classical
  let D (i : ℕ) (J : Finset (Fin 4)) (ξ : A.space) := moment (A.comp ξ) X i J - moment (centredOf S) X i J
  have hi i J : Integrable (fun ξ => (D i J ξ)^2) A.law := by
    have hc : Continuous (D i J) := (continuous_const.mul (hA.continuous_comp _)).sub continuous_const
    exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv (J : Finset (Fin 4)) : Tendsto (fun i => ∫ ξ, (D i J ξ)^2 ∂A.law) atTop (𝓝 0) :=
    variance_decay h hσ hA hp (by simpa using Finset.card_le_univ J)
      (sepRestrict X J)
  obtain ⟨s,hs,hae⟩ := ae_subsequence A.law D hi hv
  choose c hc using base_limit h (by decide : 4 ≤ 8) X
  have H (σ : TupleFunctional) (t : ℕ → ℕ) (ht : ∀ J, Tendsto (fun i => moment σ X (t i) J) atTop (𝓝 (c J))) :
    Tendsto (fun i => slope (t i)^4 * connectedFn σ (dy X (t i))) atTop (𝓝 (momentCumulantSum c Finset.univ)) := by
    simp_rw [← full_cumulant]
    exact tendsto_finsetSum _ fun π _ => tendsto_const_nhds.mul (tendsto_finsetProd _ fun B _ => ht B)
  have he : shortDistanceLimit X.1 = momentCumulantSum c Finset.univ :=
    tendsto_nhds_unique (h 4 (by decide) (by decide) X (dy X) (fun _ => rfl)) (H _ id hc)
  filter_upwards [hae] with ξ hξ
  have ht (J) : Tendsto (fun i => moment (A.comp ξ) X (s i) J) atTop (𝓝 (c J)) := by
    simpa only [D,Function.comp_def,sub_add_cancel,zero_add] using (hξ J).add ((hc J).comp hs.tendsto_atTop)
  have positive {x y : ℝ} {f : ℕ → ℝ} (ht : Tendsto f atTop (𝓝 x)) (he : y = x) (hy : 0 < y) :
      ∃ i, 0 < f i := (ht.eventually (Ioi_mem_nhds (hy.trans_eq he))).exists
  obtain ⟨i,hi⟩ := positive (H (A.comp ξ) s ht) he hpos
  exact ⟨s i, pos_of_mul_pos_right hi ((by decide : Even 4).pow_nonneg _)⟩
end YangMills.Construction.AxialTransfer

namespace YangMills.Construction.AxialTransfer
open TestSpaces (SepTupleOfCard sepRestrict)
open TestSpaces.CumulantInversion (momentCumulantSum signedFactorial)
open SeparatedTuples LimitTheorem TupleLists TotalDensities TotalDensitySystem
open EuclideanFunctionals PairFunctions
variable {S : CumulantFamily} {A : DecompositionData}

private theorem pair_cov (m : Finset (Fin 2) → ℝ) :
    momentCumulantSum m Finset.univ = m Finset.univ - m (leftGroup 1) * m (rightGroup 1) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hd : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hl : leftGroup 1 = {0} := by decide
  have hr : rightGroup 1 = {1} := by decide
  have hp := Cumulants.sum_finpartition_pair (show (0 : Fin 2) ≠ 1 by decide)
    (fun p => signedFactorial p.card * ∏ J ∈ p, m J)
  rw [momentCumulantSum,hu,hl,hr,hp]; norm_num [signedFactorial,hd,Finset.prod_pair hd]; ring

theorem axial_pair_bounds {σ : TupleFunctional} (hs : TupleSymmetries σ) (X : SepTupleOfCard 1) (hx : Upper X) :
    0 ≤ connectedFn σ (pair X hx) ∧ connectedFn σ (pair X hx) ≤ σ (cross (half X hx) (half X hx)) := by
  let m (J : Finset (Fin 2)) := evalOnMap σ ⟨_,sepRestrict (pair X hx) J⟩
  have he : connectedFn σ (pair X hx) = momentCumulantSum m Finset.univ := by
    exact (congrArg (fun Z : TestSpaces.SepTuple => connectedFn σ Z.2)
      (TestSpaces.sepRestrict_univ (pair X hx))).symm.trans (TestSpaces.CumulantInversion.cumulant_sepRestrict _ _ _)
  have H := vacuum_le hs (half X hx); rw [pair_cross] at H ⊢
  change evalOnMap σ ⟨_,X⟩ ^ 2 ≤ evalOnMap σ ⟨_,pair X hx⟩ at H
  rw [he,pair_cov]; dsimp only [m]
  rw [TestSpaces.sepRestrict_univ,restrict_left,restrict_right,mirror_eval hs X hx,← sq]
  exact ⟨sub_nonneg.mpr H,sub_le_self _ (sq_nonneg _)⟩

theorem axial_decay (h : ShortDistanceMixture S) (hσ : TupleSymmetries (centredOf S)) (hA : A.IsMixtureOf (centredOf S))
    (hp : ∀ ξ, TupleSymmetries (A.comp ξ)) (f : R4 → ℝ) (hg : IsDyadicAxialFamily (fun n x => f ((2:ℝ)^n • x))) :
    HasVanishingAxialCumulant (centredOf S) ∧ ∀ᵐ ξ ∂A.law, HasVanishingAxialCumulant (A.comp ξ) := by
  let g (n : ℕ) (x : R4) := f ((2 : ℝ) ^ n • x)
  have hf : SeparatedTuples.IsC1c f ∧ tsupport f ⊆ upperHalf := by simpa using (hg 0).1
  let X : SepTupleOfCard 1 := ⟨fun _ => f,fun _ => ⟨hf.1.1,hf.1.2,Set.subset_univ _⟩,
    fun _ _ h => (h (Subsingleton.elim ..)).elim⟩
  have hx : Upper X := fun _ => hf.2
  let Y (n) := pair (dy X n) (upper_dy hx n)
  let W (n) := half (dy X n) (upper_dy hx n)
  obtain ⟨C,hC⟩ := base_limit h (by decide : 1+1 ≤ 8) (pair X hx) Finset.univ
  have hsum : Summable (fun n => centredOf S (cross (W n) (W n))) := by
    apply dyadic_summable (a := TrajectoryData.logSlope) (l := C) TrajectoryData.logSlope_pos
    refine hC.congr fun n => ?_
    rw [moment,TestSpaces.sepRestrict_univ,Finset.card_univ,Fintype.card_fin,
      pair_dy,show cross (W n) (W n) = _ from pair_cross _ (upper_dy hx n)]
    rfl
  let e := TestSpaces.sepTupleListEquiv 2
  have hY (n) : (e (Y n)).1 = [timeFlip.actFn (g n),g n] := by
    change List.ofFn (Fin.append (mirror (dy X n)).1 (dy X n).1) = _; rw [List.ofFn_fin_append]
    have hm : (mirror (dy X n)).1 0 = timeFlip.actFn (g n) := funext fun x => by
      change g n (TimeAxis.timeReflection x) = g n (timeFlip⁻¹ x)
      rw [MotionProofs.timeFlip_inv, SlabInsertionTransfer.timeReflection_eq_timeFlip]
    simp only [List.ofFn_succ,List.ofFn_zero,hm]; rfl
  have transfer (σ : TupleFunctional) (hs : TupleSymmetries σ)
      (hξ : Tendsto (fun n => σ (cross (W n) (W n))) atTop (𝓝 0)) : HasVanishingAxialCumulant σ := by
    have hc : Tendsto (fun n => connectedFn σ (Y n)) atTop (𝓝 0) := squeeze_zero
      (fun n => (axial_pair_bounds hs _ (upper_dy hx n)).1) (fun n => (axial_pair_bounds hs _ (upper_dy hx n)).2) hξ
    refine ⟨g,hg,hc.congr fun n => ?_⟩
    have hm : [timeFlip.actFn (g n),g n] ∈ sepPairs := (hY n) ▸ (e (Y n)).2; rw [evalPair_of_mem _ hm]
    exact congrArg (connectedFn σ) ((e.symm_apply_apply (Y n)).symm.trans (congrArg e.symm (Subtype.ext (hY n))))
  exact ⟨transfer _ hσ hsum.tendsto_atTop_zero, (decay_ae hA hp W hsum).mono fun ξ => transfer _ (hp ξ)⟩
end YangMills.Construction.AxialTransfer
