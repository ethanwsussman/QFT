import YangMills.Response.Symmetry.InvariantTwoPointFunctionHasTopFrequencyZeroProof
import YangMills.Continuum.Spectrum.EntireContinuationInTheRotationAngleProof
open scoped ComplexOrder ComplexConjugate Topology
noncomputable section
namespace YangMills.Construction
open RealPlane ForwardTube Filter Topology
namespace EuclideanFunctionals.TopCoeffLinePositivity
variable {m : SharpScale} {S : ConnFamily}
theorem planeKernel_imagBoost_eq_harmonicSum
    (hP : DistinctHarmonics.Holds) (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) {N : ℕ} (hN : 2 ≤ N)
    (φ : Fin N → realLabels) (y : Fin N → RealPlane) (hy : StrictMono fun i => y i 0) (s : ℝ) :
    planeKernel S (q := N - 1) (fun k => φ (Fin.cast (by omega) k))
        (fun k => imagBoost s (embedPlane (successiveDifferences y k))) =
      harmonicSum S d.angle s N φ y := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩
  have hdiff (i : Fin (q + 1)) : planeTupleDiffs y i ∈ forwardTube := by
    apply RotationRules.embedPlane_mem_of_openRightHalf
    show 0 < (y i.succ - y i.castSucc) 0; exact sub_pos.mpr (hy (Fin.castSucc_lt_succ (i := i)))
  obtain ⟨hz, hk⟩ := RotationRules.boosted_plane_kernel hO d (q := q + 1) (by omega) φ y hdiff
  have hU : embedPlaneTuple y ∈ orderedTubeUnion (q + 1) := Set.mem_iUnion₂.mpr ⟨rightAngleZero, 1, hz⟩
  exact (hk s).symm.trans ((hP m S d (q + 1) (by omega) 0 φ).1 y hU s)
theorem pointHarmonic_permuteTuple (hP : DistinctHarmonics.Holds)
    (d : PlaneDataWithAperture m S) {N : ℕ} (hN : 2 ≤ N) (h : ℤ)
    (ς : Equiv.Perm (Fin N)) (φ : Fin N → realLabels) {y : Fin N → RealPlane} (hy : y ∈ injectivePointTuples N) :
    pointHarmonic S d.angle h N (permuteTuple ς φ) (permuteTuple ς y) = pointHarmonic S d.angle h N φ y := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩; exact (hP m S d (q + 1) (by omega) h φ).2.2.1 ς y hy
def sumPerm {n n' : ℕ} (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin n')) : Equiv.Perm (Fin (n + n')) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)
theorem permuteTuple_sumPerm_append {γ : Type*} {n n' : ℕ} (α : Equiv.Perm (Fin n))
    (β : Equiv.Perm (Fin n')) (u : Fin n → γ) (v : Fin n' → γ) : permuteTuple (sumPerm α β) (Fin.append u v) =
      Fin.append (permuteTuple α u) (permuteTuple β v) := funext fun i => by
  refine Fin.addCases (fun j => by simp [permuteTuple, sumPerm]) (fun j => ?_) i; simp [permuteTuple, sumPerm]
theorem exists_perm_successiveDomain {n : ℕ} (x : Fin n → RealPlane) (hpos : ∀ i, x i ∈ openRightHalf)
    (hinj : Function.Injective fun i => x i 0) :
    ∃ σ : Equiv.Perm (Fin n), realTuple (fun i => x (σ i)) ∈ successiveDomain n := by
  let σ := Tuple.sort (fun i => x i 0)
  refine ⟨σ, GramKernelArgs.mem_successiveDomain (fun i => x (σ i)) (fun i => hpos (σ i)) ?_⟩
  exact (Tuple.monotone_sort (fun i => x i 0)).strictMono_of_injective (hinj.comp σ.injective)

theorem boostedArgs {n n' : ℕ} (s : ℝ) (x : Fin n → RealPlane) (y : Fin n' → RealPlane) :
    gramKernelArgs (imagBoostTuple s (realTuple x)) (imagBoostTuple s (realTuple y)) =
      fun k => imagBoost s (embedPlane (successiveDifferences (reflectAppend x y) k)) := by
  funext k; rw [GramKernelArgs.gramKernelArgs_imagBoostTuple, GramKernelArgs.gramKernelArgs_realTuple]

section
variable (hP : DistinctHarmonics.Holds) (hO : UnionKernel.Holds) (d : PlaneDataWithAperture m S) (s : ℝ)
include hP hO d s
theorem harmonicGramKernel_eq_boostedGram {n n' : ℕ} (x : LabelledPoints n) (y : LabelledPoints n')
    (hx : x.IsInjectiveIn openRightHalf) (hy : y.IsInjectiveIn openRightHalf)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n')) (hσ : realTuple (fun i => x.points (σ i)) ∈ successiveDomain n)
    (hτ : realTuple (fun i => y.points (τ i)) ∈ successiveDomain n') (hN : 2 ≤ n + n') :
    harmonicGramKernel S d.angle s x y = gramKernelOfPoints S
      (imagBoostTuple s (realTuple fun i => x.points (σ i))) (fun i => x.labelVec (σ i))
      (imagBoostTuple s (realTuple fun i => y.points (τ i))) (fun i => y.labelVec (τ i)) := by
  rw [harmonicGramKernel, gramKernelOfPoints, dif_pos hN]
  have hmono := GramArgsInShiftedTubes.reflectAppend_strictMono hσ hτ
  rw [boostedArgs, planeKernel_imagBoost_eq_harmonicSum hP hO d hN
    (gramLabelOrder (fun i => x.labelVec (σ i)) (fun i => y.labelVec (τ i)))
    (reflectAppend (fun i => x.points (σ i)) (fun i => y.points (τ i))) hmono s]
  set ς : Equiv.Perm (Fin (n + n')) := sumPerm (Fin.revPerm.trans σ) τ with hς
  have h4 : gramLabelOrder (fun i => x.labelVec (σ i)) (fun i => y.labelVec (τ i)) =
      permuteTuple ς (Fin.append x.labelVec y.labelVec) := by
    rw [hς, permuteTuple_sumPerm_append]; rfl
  have h5 : reflectAppend (fun i => x.points (σ i)) (fun i => y.points (τ i)) =
    permuteTuple ς (mapAppend RealPlane.reflectFirst x.points y.points) := by
    rw [hς, mapAppend, permuteTuple_sumPerm_append]; rfl
  rw [h4, h5]; refine Finset.sum_congr rfl fun h _ => ?_
  rw [pointHarmonic_permuteTuple hP d hN h ς _ (mapAppend_reflectFirst_injective hx hy)]
end
def tilt {n : ℕ} (s : ℝ) (c : LabelledPoints n) : LabelledPoints n :=
  { c with points := fun i => rotate (Real.arctan s) (c.points i) }

theorem continuous_tilt {n : ℕ} (c : LabelledPoints n) (i : Fin n) : Continuous fun s => (tilt s c).points i := by
  change Continuous (fun s => rotate (Real.arctan s) (c.points i))
  unfold rotate
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

theorem eventually_tilt_injective {n : ℕ} (c : LabelledPoints n) (hc : c.IsInjectiveIn openRightHalf) : ∀ᶠ s in 𝓝[>]
    (0 : ℝ), (tilt s c).IsInjectiveIn openRightHalf ∧ Function.Injective fun i => (tilt s c).points i 0 := by
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, (tilt s c).points i ∈ openRightHalf := by
    have ho : IsOpen openRightHalf :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : RealPlane →L[ℝ] ℝ).continuous
    refine eventually_all.mpr fun i => (continuous_tilt c i).continuousAt.eventually_mem (ho.mem_nhds ?_)
    simpa [tilt, ProductMotions.rotate_zero] using hc.2 i
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds, TwoPointTopFrequency.generic_directions (y := c.points) hc.1]
    with s hs hi
  exact ⟨⟨(rotateIsometry _).injective.comp hc.1, hs⟩, hi⟩
theorem continuousAt_pointHarmonic (hP : DistinctHarmonics.Holds)
    (d : PlaneDataWithAperture m S) {N : ℕ} (hN : 2 ≤ N) (h : ℤ) (φ : Fin N → realLabels)
    {y : Fin N → RealPlane} (hy : y ∈ injectivePointTuples N) : ContinuousAt (pointHarmonic S d.angle h N φ) y := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩
  exact ((hP m S d (q + 1) (by omega) h φ).2.1.1 _ hy).continuousAt
theorem harmonicGramKernel_tilt_tendsto (hP : DistinctHarmonics.Holds) (d : PlaneDataWithAperture m S)
    (s : ℝ) {n n' : ℕ} (x : LabelledPoints n) (y : LabelledPoints n') (hn : 2 ≤ n + n')
    (hx : x.IsInjectiveIn openRightHalf) (hy : y.IsInjectiveIn openRightHalf) : Tendsto (fun ε =>
    harmonicGramKernel S d.angle s (tilt ε x) (tilt ε y)) (𝓝[>] 0) (𝓝 (harmonicGramKernel S d.angle s x y)) := by
  have hrefl : Continuous RealPlane.reflectFirst :=
    (RotationRules.reflectFirst_linear.mk' _).continuous_of_finiteDimensional
  have hcont : Continuous fun ε => mapAppend RealPlane.reflectFirst
    (tilt ε x).points (tilt ε y).points := (Fin.continuous_append (X := RealPlane) n n').comp
    ((continuous_pi fun i => hrefl.comp (continuous_tilt x i)).prodMk (continuous_pi (continuous_tilt y)))
  have hg : Tendsto (fun ε => mapAppend RealPlane.reflectFirst (tilt ε x).points (tilt ε y).points) (𝓝[>] 0)
    (𝓝 (mapAppend RealPlane.reflectFirst x.points y.points)) := by
    simpa [tilt, ProductMotions.rotate_zero] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  unfold harmonicGramKernel harmonicSum
  refine tendsto_finsetSum _ fun h _ => ?_
  exact ((continuousAt_pointHarmonic hP d hn h (Fin.append x.labelVec y.labelVec)
    (mapAppend_reflectFirst_injective hx hy)).tendsto.comp hg).mul_const _
/-- A common tilt makes both lists sortable. Pass the two Gram estimates
to the limit as this tilt goes to zero. -/
theorem allPositivity_holds (hMol : RadialMollifiers.ExistAndConvergeC1) (hKer : PlaneKernelProps.Holds)
    (hShift : GramArgsInShiftedTubes.Holds) (hInner : MollifierInnerAtComplexPoints.Holds)
    (hO : UnionKernel.Holds) (hP : DistinctHarmonics.Holds) : AllPositivity := by
  intro m S d s k l x y hk hl hx hy
  refine GramBound.limit (harmonicGramKernel_tilt_tendsto hP d s x x (by omega) hx hx)
    (harmonicGramKernel_tilt_tendsto hP d s x y (by omega) hx hy)
    (harmonicGramKernel_tilt_tendsto hP d s y y (by omega) hy hy) ?_
  filter_upwards [eventually_tilt_injective x hx, eventually_tilt_injective y hy] with ε hx' hy'
  obtain ⟨σ,hσ⟩ := exists_perm_successiveDomain (tilt ε x).points hx'.1.2 hx'.2
  obtain ⟨τ,hτ⟩ := exists_perm_successiveDomain (tilt ε y).points hy'.1.2 hy'.2
  rw [harmonicGramKernel_eq_boostedGram hP hO d s _ _ hx'.1 hx'.1 σ σ hσ hσ (by omega),
    harmonicGramKernel_eq_boostedGram hP hO d s _ _ hx'.1 hy'.1 σ τ hσ hτ (by omega),
    harmonicGramKernel_eq_boostedGram hP hO d s _ _ hy'.1 hy'.1 τ τ hτ hτ (by omega)]
  exact GramKernelPositivity.gramKernel_bound hMol hKer hShift hInner d _ _
    (imagBoostTuple_mem s hσ) (imagBoostTuple_mem s hτ) hk hl

private theorem exp_decay {M : ℝ} (hM : 0 < M) : Tendsto (fun s : ℝ => Real.exp (-(M * s))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hM))

theorem tendsto_exp_mul_sum_lowest (T : ℕ) (c : ℤ → ℂ) :
    Tendsto (fun s : ℝ => ((Real.exp (-(4 * (T : ℝ) * s)) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    c h * Complex.exp (-(4 * (h : ℂ) * (s : ℂ)))) atTop (𝓝 (c (-(T : ℤ)))) := by
  have hterm (h) (hh : h ∈ Finset.Icc (-(T : ℤ)) (T : ℤ)) :
      Tendsto (fun s : ℝ => c h * ((Real.exp (-(4 * (((h + T : ℤ)) : ℝ) * s)) : ℝ) : ℂ)) atTop
        (𝓝 (if h = -(T : ℤ) then c h else 0)) := by
    open Classical in rcases Decidable.em (h = -(T : ℤ)) with rfl | he
    · simp
    · have hlow := (Finset.mem_Icc.mp hh).1
      have hpos : 0 < ((h + T : ℤ) : ℝ) := by exact_mod_cast (show 0 < h + T by omega)
      rw [ite_eq_right he]
      simpa using ((exp_decay (mul_pos (by norm_num : (0:ℝ)<4) hpos)).ofReal.const_mul (c h))
  have hs := tendsto_finsetSum _ hterm
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)] at hs; refine hs.congr fun s => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_left_comm]; congr 1; rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring
/-- Cauchy–Schwarz bounds the leading exponent. If equality holds, the first
diagonal entry must actually attain its predicted order. -/
theorem two_mul_le_add_of_rates {N N' N'' : ℕ} {f g h : ℝ → ℂ} {c L' L'' : ℂ} (hc : c ≠ 0)
    (hf : Tendsto (fun s : ℝ => ((Real.exp (-(4 * (N : ℝ) * s)) : ℝ) : ℂ) * f s) atTop (𝓝 c))
    (hg : Tendsto (fun s : ℝ => ((Real.exp (-(4 * (N' : ℝ) * s)) : ℝ) : ℂ) * g s) atTop (𝓝 L'))
    (hh : Tendsto (fun s : ℝ => ((Real.exp (-(4 * (N'' : ℝ) * s)) : ℝ) : ℂ) * h s) atTop (𝓝 L''))
    (hbound : ∀ s : ℝ, ‖f s‖ ^ 2 ≤ ‖g s * h s‖) : 2 * N ≤ N' + N'' ∧ (2 * N = N' + N'' → L' ≠ 0) := by
  by_cases hlt : 2 * N < N' + N''
  · exact ⟨hlt.le, fun e => (hlt.ne e).elim⟩
  by_contra hnot; let D := 4 * (2 * (N : ℝ) - (N' + N''))
  have hv := (hg.mul hh).norm
  have hw : Tendsto (fun s : ℝ => Real.exp (-(D * s)) * ‖((Real.exp (-(4 * (N' : ℝ) * s)) : ℂ) * g s) *
       ((Real.exp (-(4 * (N'' : ℝ) * s)) : ℂ) * h s)‖) atTop (𝓝 0) := by
    rcases (le_of_not_gt hlt).eq_or_lt with he | hl
    · have hd : D = 0 := by
        unfold D; rw [show 2 * (N:ℝ) = N' + N'' by exact_mod_cast he.symm, sub_self, mul_zero]
      have hz : L' = 0 := Classical.byContradiction fun hn => hnot ⟨he.ge, fun _ => hn⟩; simpa [hd, hz] using hv
    · have hd : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hl))
      simpa only [zero_mul] using (exp_decay hd).mul hv
  refine (not_le.mpr (show 0 < ‖c‖ ^ 2 by positivity)) (le_of_tendsto_of_tendsto' (hf.norm.pow 2) hw fun s => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow]
  refine (mul_le_mul_of_nonneg_left (hbound s) (sq_nonneg _)).trans_eq ?_
  rw [norm_mul, sq, mul_mul_mul_comm (Real.exp (-(4 * (N' : ℝ) * s))), ← mul_assoc (Real.exp (-(D*s))),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; unfold D; ring
def topEntry (S : ConnFamily) (α : openingAngles) {k l : ℕ} (x : LabelledPoints k) (y : LabelledPoints l) : ℂ :=
  pointHarmonic S α (-(maxFrequency S α (k+l) : ℤ)) (k+l)
    (Fin.append x.labelVec y.labelVec) (mapAppend reflectFirst x.points y.points)

theorem topEntry_rates (hGram : AllPositivity) (d : PlaneDataWithAperture m S)
    {k l : ℕ} (x : InjectiveConfigs openRightHalf k) (y : InjectiveConfigs openRightHalf l)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hc : topEntry S d.angle x.val y.val ≠ 0) : 2 * maxFrequency S d.angle (k+l) ≤
    maxFrequency S d.angle (k+k) + maxFrequency S d.angle (l+l) ∧ (2 * maxFrequency S d.angle (k+l) =
    maxFrequency S d.angle (k+k) + maxFrequency S d.angle (l+l) → topEntry S d.angle x.val x.val ≠ 0) := by
  have rate {a b : ℕ} (v : LabelledPoints a) (w : LabelledPoints b) : Tendsto (fun s : ℝ =>
    ((Real.exp (-(4 * (maxFrequency S d.angle (a+b) : ℝ) * s)) : ℝ) : ℂ) * harmonicGramKernel S d.angle s v w) atTop
    (𝓝 (topEntry S d.angle v w)) := tendsto_exp_mul_sum_lowest _ (fun j => pointHarmonic S d.angle j (a+b)
    (Fin.append v.labelVec w.labelVec) (mapAppend reflectFirst v.points w.points))
  refine two_mul_le_add_of_rates hc (rate x.val y.val) (rate x.val x.val) (rate y.val y.val) ?_
  exact fun s => (hGram m S d s x.val y.val hk hl x.2 y.2).2

theorem near_nonzero (h : DistinctHarmonics.Holds) (d : PlaneDataWithAperture m S)
    {n : ℕ} (hn : 2 ≤ n) (htop : 1 ≤ maxFrequency S d.angle n)
    {P : Fin n → RealPlane} (hinj : P ∈ injectivePointTuples n) : IsOpen (injectivePointTuples n) ∧
      ∃ φ, ∃ᶠ y in 𝓝 P, pointHarmonic S d.angle (-(maxFrequency S d.angle n : ℤ)) n φ y ≠ 0 := by
  obtain ⟨q,rfl⟩ : ∃ q, n = q + 1 + 1 := ⟨n-2, by omega⟩
  let zeroLabel : realLabels := ⟨0, contDiff_const, HasCompactSupport.zero⟩
  obtain ⟨-, -, -, -, -, hTop⟩ := h m S d (q + 1) (by omega) 0 (fun _ => zeroLabel)
  obtain ⟨φ, y, hy, hne⟩ := hTop htop
  obtain ⟨ha,hc,ho⟩ := (h m S d (q + 1) (by omega) (-(maxFrequency S d.angle (q+1+1) : ℤ)) φ).2.1
  refine ⟨ho,φ,fun hz => ?_⟩; apply hne
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected hinj _ hy
  filter_upwards [hz] with w hw
  exact not_not.mp hw

/-- Translation fixes a harmonic, while relabeling and rotating multiplies by its character. -/
theorem pointHarmonic_motion (hP : DistinctHarmonics.Holds) (d : PlaneDataWithAperture m S) {N : ℕ}
    (hN : 2 ≤ N) (h : ℤ) (φ : Fin N → realLabels) {w : Fin N → RealPlane} (hw : w ∈ injectivePointTuples N) :
    (∀ u, pointHarmonic S d.angle h N φ (translateTuple w u) = pointHarmonic S d.angle h N φ w) ∧
    ∀ (σ : Equiv.Perm (Fin N)) (t : ℝ), pointHarmonic S d.angle h N (permuteTuple σ φ) (mapPoints (RealPlane.rotate t)
    (permuteTuple σ w)) = Complex.exp (4 * Complex.I * (h : ℂ) * (t : ℂ)) * pointHarmonic S d.angle h N φ w := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩
  refine ⟨fun u => (hP m S d (q+1) (by omega) h φ).2.2.2.1 u w hw, fun σ t => ?_⟩
  have hr := (hP m S d (q+1) (by omega) h (permuteTuple σ φ)).2.2.2.2.1
    (permuteTuple σ w) (Function.Injective.comp hw σ.injective) t
  exact hr.trans (congrArg (_ * ·) (pointHarmonic_permuteTuple hP d hN h σ φ hw))
end EuclideanFunctionals.TopCoeffLinePositivity
end YangMills.Construction

namespace YangMills.Construction.EuclideanFunctionals.MaxFrequencyDivisible
open Complex (I)
open RealPlane
-- The mirror bisects the first edge, so the angles start half a step from it.
def vertexPhase (k : ℕ) (a : ℤ) : ℝ := (2 * (a : ℝ) - 1) * (Real.pi / k / 2)
def vertex (k : ℕ) (a : ℤ) : RealPlane := !₂[Real.sin (vertexPhase k a), -Real.cos (vertexPhase k a)]

theorem vertex_period {k : ℕ} (hk : 1 ≤ k) (a : ℤ) : vertex k (a + 2 * k) = vertex k a := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity [(hk : 0 < k)]
  suffices step : vertexPhase k (a + 2 * k) = vertexPhase k a + 2 * Real.pi by simp [vertex, step]
  unfold vertexPhase; push_cast
  field_simp; ring

theorem dvd_sub_of_vertex_eq {k : ℕ} (hk : 1 ≤ k) {a a' : ℤ} (h : vertex k a = vertex k a') : (2 * k : ℤ) ∣ a - a' := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity [(hk : 0 < k)]
  have hc : Real.cos (vertexPhase k a) = Real.cos (vertexPhase k a') := by
    simpa [vertex] using congrArg (fun v : RealPlane => v 1) h
  have hs : Real.sin (vertexPhase k a) = Real.sin (vertexPhase k a') := by
    simpa [vertex] using congrArg (fun v : RealPlane => v 0) h
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  unfold vertexPhase at hn; refine ⟨n, ?_⟩
  have e : Real.pi / k * k = Real.pi := div_mul_cancel₀ _ hk0
  suffices hreal : ((a - a' : ℤ) : ℝ) = ((2 * k * n : ℤ) : ℝ) by exact_mod_cast hreal
  · apply mul_left_cancel₀ Real.pi_ne_zero
    push_cast; linear_combination (k : ℝ) * hn - ((a : ℝ) - a') * e
theorem dvd_two_mul_of_exp_eq_one {k h : ℕ} (hk : 1 ≤ k)
    (hexp : Complex.exp (4 * I * ((-(h : ℤ) : ℤ) : ℂ) * ((Real.pi / k : ℝ) : ℂ)) = 1) : k ∣ 2 * h := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp; push_cast at hn
  have e : (Real.pi : ℂ) / k * k = Real.pi := div_mul_cancel₀ _ hk0
  have hfactor : (2 * (Real.pi : ℂ) * I * k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) hk0
  have hc : (2 * (h : ℂ)) = -(n : ℂ) * k := by
    apply mul_left_cancel₀ hfactor; linear_combination (-(k : ℂ) ^ 2) * hn + (-4 * I * (h : ℂ) * k) * e
  have hz : (2 * (h : ℤ)) = -n * k := by exact_mod_cast hc
  have hd : (k : ℤ) ∣ ((2 * h : ℕ) : ℤ) := ⟨-n, by push_cast; rw [hz]; ring⟩
  exact Int.natCast_dvd_natCast.mp hd
theorem sin_pos_of_odd_half_step {w b κ : ℝ} (hw : 0 < w) (hb : 1 ≤ b) (hbκ : b ≤ κ)
    (hπ : w * κ = Real.pi) : 0 < Real.sin ((2 * b - 1) * (w / 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) (half_pos hw)) ?_
  · have hgap : 0 < w * (κ - b + 1 / 2) := mul_pos hw (by linarith); nlinarith
theorem rotate_vertex (k : ℕ) (a b : ℤ) : rotate ((b : ℝ) * (Real.pi / k)) (vertex k a) = vertex k (a + b) := by
  have he : vertexPhase k (a + b) = vertexPhase k a + b * (Real.pi / k) := by
    simp only [vertexPhase, Int.cast_add]; ring
  ext i
  fin_cases i <;> simp [RealPlane.rotate, vertex, he, Real.sin_add, Real.cos_add] <;> ring

theorem reflect_vertex (k : ℕ) (a : ℤ) : reflectFirst (vertex k a) = vertex k (1 - a) := by
  suffices he : vertexPhase k (1 - a) = -vertexPhase k a by simp [reflectFirst, vertex, he]
  simp only [vertexPhase, Int.cast_sub, Int.cast_one]; ring
open Filter Topology
variable {k : ℕ}
def prevSlot (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j hij; have h := congrArg Fin.val hij; simp only at h
      split_ifs at h <;> omega))

def foldSlots {A : Type} (f : A → A) (z : Fin (k+k) → A) (i : Fin (k+k)) : A :=
  if i.val < k then z i else f (z i.rev)

/-- Fold the left half across the mirror and move the last slot to the front.
This lengthens the initial run of prescribed positions and labels by one. -/
theorem fold_anchor {A : Type} {a : A → A} {P z : Fin (k+k) → A}
    {j : ℕ} (hj : 1 ≤ j) (hz : ∀ i : Fin (k+k), i.val < j → z i = P i) (i : Fin (k+k)) (hi : i.val < j+1) :
    foldSlots a z (prevSlot _ i) = foldSlots a P (prevSlot _ i) := by
  have he : (prevSlot _ i).val = if i.val = 0 then k+k-1 else i.val-1 := rfl
  unfold foldSlots; split
  · exact hz _ (by split_ifs at he <;> omega)
  · rw [hz _ (by rw [Fin.val_rev]; split_ifs at he <;> omega)]

theorem regular_nonzero {L : Type} (hk : 1 ≤ k) (H : (Fin (k+k) → L) → (Fin (k+k) → RealPlane) → ℂ)
    (P : Fin (k+k) → RealPlane) (t : ℝ) (href : foldSlots reflectFirst P = P) (hrot : ∀ i, rotate t
    (P (prevSlot _ i)) = P i) (hstep : ∀ᶠ y in 𝓝 P, ∀ φ, H φ y ≠ 0 → H (fun i => foldSlots id φ (prevSlot _ i))
    (fun i => rotate t (foldSlots reflectFirst y (prevSlot _ i))) ≠ 0) (hne : ∃ φ, ∃ᶠ y in 𝓝 P, H φ y ≠ 0)
    (hmov : ∀ᶠ y in 𝓝 P, ∀ φ, ∀ u, H φ y ≠ 0 → H φ (fun i => y i + u) ≠ 0) : ∃ ψ, H (fun _ => ψ) P ≠ 0 := by
  let i₀ : Fin (k+k) := ⟨0, by omega⟩
  obtain ⟨φ,hφ⟩ := hne
  let ψ := φ i₀
  let R (j : ℕ) := ∀ U ∈ 𝓝 P, ∃ y ∈ U, ∃ χ, H χ y ≠ 0 ∧ ∀ i : Fin (k+k), i.val < j → y i = P i ∧ χ i = ψ
  have hinit : R 1 := by
    intro U hU; let f (y : Fin (k+k) → RealPlane) := fun i => y i + (P i₀ - y i₀)
    have hf : Continuous f := by unfold f; fun_prop
    have he : f P = P := by simp [f]
    obtain ⟨y,hy,hv,hu⟩ := (hφ.and_eventually
      (hmov.and (hf.continuousAt.eventually_mem (show U ∈ 𝓝 (f P) by rwa [he])))).exists
    refine ⟨_, hu, φ, hv φ _ hy, fun i hi => ?_⟩
    have : i = i₀ := Fin.ext (show i.val = 0 by omega)
    subst i; simp [f, ψ]
  have hs (j : ℕ) (hj : 1 ≤ j) (h : R j) : R (j+1) := by
    intro U hU
    let F (y : Fin (k+k) → RealPlane) := fun i => rotate t (foldSlots reflectFirst y (prevSlot _ i))
    have hc : Continuous F := continuous_pi fun i => by
      simp only [F, foldSlots]
      split <;> unfold rotate <;> first | (unfold reflectFirst; fun_prop) | fun_prop
    have hfix : F P = P := funext fun i => by simp only [F, href, hrot]
    obtain ⟨y,⟨hy,hu⟩,χ,hχ,ha⟩ := h _ (hstep.and (hc.continuousAt.eventually_mem (show U ∈ 𝓝 (F P) by rwa [hfix])))
    refine ⟨_,hu,_,hy χ hχ, fun i hi => ?_⟩
    have hx := fold_anchor (a := reflectFirst) (P := P) (z := y) hj (fun i hi => (ha i hi).1) i hi
    have hl := fold_anchor (a := id) (P := fun _ => ψ) (z := χ) hj (fun i hi => (ha i hi).2) i hi
    refine ⟨?_, hl.trans (by simp [foldSlots])⟩
    change rotate t (foldSlots reflectFirst y (prevSlot _ i)) = _; rw [hx, href, hrot]
  have hall : ∀ n : ℕ, R (n+1) := fun n => Nat.rec hinit (fun j => hs (j+1) (by omega)) n
  obtain ⟨y,_,χ,hχ,ha⟩ := hall (k+k) _ univ_mem
  have hy : y = P := funext fun i => (ha i (by omega)).1
  have hl : χ = fun _ => ψ := funext fun i => (ha i (by omega)).2
  exact ⟨ψ, by rw [← hy, ← hl]; exact hχ⟩
def polygon (k : ℕ) (i : Fin (k+k)) : RealPlane := vertex k (-(i.val : ℤ))
theorem polygon_inj (hk : 1 ≤ k) : Function.Injective (polygon k) := fun {i j} hij => by
  have hd := dvd_sub_of_vertex_eq (k := k) hk (a := -(i.val : ℤ)) (a' := -(j.val : ℤ)) hij
  have hz := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩); omega
theorem polygon_reflect (hk : 1 ≤ k) (i : Fin (k+k)) : reflectFirst (polygon k i) = polygon k i.rev := by
  rw [polygon, reflect_vertex, polygon, Fin.val_rev]
  conv_rhs => rw [← vertex_period hk]
  congr 1; omega
theorem polygon_right (hk : 1 ≤ k) (i : Fin k) : 0 < reflectFirst (polygon k (Fin.castAdd k i)) 0 := by
  rw [polygon, reflect_vertex, Fin.val_castAdd]; let a : ℤ := 1 - -(i.val : ℤ)
  change 0 < vertex k a 0; have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by unfold a; omega)
  have hv : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ (k : ℤ) by unfold a; omega)
  exact sin_pos_of_odd_half_step (div_pos Real.pi_pos hk0) hu hv (div_mul_cancel₀ _ hk0.ne')
theorem polygon_rotate (hk : 1 ≤ k) (i : Fin (k+k)) :
    rotate (-(Real.pi/k)) (polygon k (prevSlot _ i)) = polygon k i := by
  have hr := rotate_vertex k (-((prevSlot _ i).val : ℤ)) (-1)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hr; unfold polygon; rw [hr]
  have he : (prevSlot _ i).val = if i.val = 0 then k+k-1 else i.val-1 := rfl
  split_ifs at he
  · conv_lhs => rw [← vertex_period hk]
    congr 1; omega
  · congr 1; omega

def slotPair (k : ℕ) : Equiv.Perm (Fin (k+k)) := TopCoeffLinePositivity.sumPerm 1 Fin.revPerm

theorem slotPair_eq {A : Type} (z : Fin (k+k) → A) : permuteTuple (slotPair k) z =
      Fin.append (fun i : Fin k => z (Fin.castAdd k i)) (fun i : Fin k => z (Fin.castAdd k i).rev) := by
  have h := TopCoeffLinePositivity.permuteTuple_sumPerm_append (1 : Equiv.Perm (Fin k)) Fin.revPerm
    (fun i => z (Fin.castAdd k i)) (fun i => z (Fin.natAdd k i))
  rw [Fin.append_castAdd_natAdd] at h; simpa only [Fin.natAdd_eq_addNat, Fin.rev_castAdd] using! h

theorem slotPair_fold {A : Type} (f : A → A) (z : Fin (k+k) → A) : permuteTuple (slotPair k) (foldSlots f z) =
    Fin.append (fun i : Fin k => z (Fin.castAdd k i)) (fun i : Fin k => f (z (Fin.castAdd k i))) := by
  rw [slotPair_eq]; congr 1
  · funext i; simp [foldSlots]
  · funext i
    rw [foldSlots, if_neg (by rw [Fin.val_rev, Fin.val_castAdd]; omega), Fin.rev_rev]

open TopCoeffLinePositivity
variable {m : SharpScale} {S : ConnFamily}
theorem polygon_nonzero (h : DistinctHarmonics.Holds) (hPos : AllPositivity)
    (d : PlaneDataWithAperture m S) (hk : 1 ≤ k) (htop : 1 ≤ maxFrequency S d.angle (k+k))
    (P : Fin (k+k) → RealPlane) (hinj : Function.Injective P) (t : ℝ) (href : ∀ i, reflectFirst (P i) = P i.rev)
    (hR : ∀ i : Fin k, 0 < reflectFirst (P (Fin.castAdd k i)) 0) (hrot : ∀ i, rotate t (P (prevSlot _ i)) = P i) :
    ∃ ψ, pointHarmonic S d.angle (-(maxFrequency S d.angle (k+k) : ℤ)) (k+k) (fun _ => ψ) P ≠ 0 := by
  have hn : 2 ≤ k+k := by omega
  let u := -(maxFrequency S d.angle (k+k) : ℤ)
  have hf : foldSlots reflectFirst P = P := funext fun i => by simp [foldSlots, href]
  obtain ⟨ho,hne⟩ := near_nonzero h d hn htop (P := P) hinj
  have hmem : ∀ᶠ z in 𝓝 P, z ∈ injectivePointTuples (k+k) := ho.mem_nhds hinj
  refine regular_nonzero hk _ P t hf hrot ?_ hne ?_
  · have hc : Continuous (foldSlots (k := k) reflectFirst) := continuous_pi fun i => by
      simp only [foldSlots]
      split <;> first | (unfold reflectFirst; fun_prop) | fun_prop
    have hl : ∀ᶠ z in 𝓝 P, ∀ i : Fin k, 0 < reflectFirst (z (Fin.castAdd k i)) 0 ∧
        0 < z (Fin.castAdd k i).rev 0 := eventually_all.mpr fun i => by
      apply Eventually.and
      · exact (isOpen_lt continuous_const (show Continuous
          (fun z : Fin (k+k) → RealPlane => reflectFirst (z (Fin.castAdd k i)) 0) by
            unfold reflectFirst; fun_prop)).mem_nhds (hR i)
      · exact (isOpen_lt continuous_const (show Continuous
          (fun z : Fin (k+k) → RealPlane => z (Fin.castAdd k i).rev 0) by fun_prop)).mem_nhds
            (show 0 < P (Fin.castAdd k i).rev 0 by rw [← href]; exact hR i)
    filter_upwards [hmem, hl, hc.continuousAt.eventually_mem
      (show injectivePointTuples (k+k) ∈ 𝓝 (foldSlots reflectFirst P) by rw [hf]; exact hmem)]
      with z hz hside hfold
    intro φ hv
    let x : LabelledPoints k := ⟨fun i => reflectFirst (z (Fin.castAdd k i)),
      fun i => (φ (Fin.castAdd k i)).1, fun i => (φ (Fin.castAdd k i)).2⟩
    let y : LabelledPoints k := ⟨fun i => z (Fin.castAdd k i).rev,
      fun i => (φ (Fin.castAdd k i).rev).1, fun i => (φ (Fin.castAdd k i).rev).2⟩
    have hx : x.IsInjectiveIn openRightHalf := ⟨fun _ _ e => Fin.castAdd_injective _ _
      (hz (Function.LeftInverse.injective reflectFirst_involutive e)), fun i => (hside i).1⟩
    have hy : y.IsInjectiveIn openRightHalf := ⟨fun _ _ e => Fin.castAdd_injective _ _
      (Fin.rev_injective (hz e)), fun i => (hside i).2⟩
    have hs : mapPoints reflectFirst x.points = fun i => z (Fin.castAdd k i) :=
      funext fun i => reflectFirst_involutive _
    have hxy : topEntry S d.angle x y ≠ 0 := by
      rw [topEntry, mapAppend, hs]
      rwa [← pointHarmonic_permuteTuple h d hn u (slotPair k) φ hz, slotPair_eq, slotPair_eq] at hv
    have hxx : topEntry S d.angle x x ≠ 0 :=
      (topEntry_rates hPos d (k := k) (l := k) ⟨x,hx⟩ ⟨y,hy⟩ hk hk hxy).2 (two_mul _)
    have hv' : pointHarmonic S d.angle u (k+k) (foldSlots id φ) (foldSlots reflectFirst z) ≠ 0 := by
      rw [← pointHarmonic_permuteTuple h d hn u (slotPair k) _ hfold, slotPair_fold, slotPair_fold]
      rwa [topEntry, mapAppend, hs] at hxx
    exact ((pointHarmonic_motion h d hn u (foldSlots id φ) hfold).2 (prevSlot _) t).trans_ne
      (mul_ne_zero (Complex.exp_ne_zero _) hv')
  · filter_upwards [hmem] with z hz
    exact fun φ v hv => ((pointHarmonic_motion h d hn u φ hz).1 v).trans_ne hv

theorem holds_of (hPos : AllPositivity) (h : DistinctHarmonics.Holds) : Holds := fun m S d k hk => by
  rw [two_mul k]; by_cases hzero : maxFrequency S d.angle (k+k) = 0
  · simp [hzero]
  let φ₀ := -((maxFrequency S d.angle (k+k)) : ℤ); let σ := prevSlot (k+k)
  obtain ⟨ψ,hne⟩ := polygon_nonzero h hPos d hk (Nat.one_le_iff_ne_zero.mpr hzero)
    (polygon k) (polygon_inj hk) _ (polygon_reflect hk) (polygon_right hk) (polygon_rotate hk)
  let φ : Fin (k+k) → realLabels := fun _ => ψ
  have hr := (pointHarmonic_motion h d (by omega) φ₀ φ (w := polygon k) (polygon_inj hk)).2 σ (-(Real.pi/k))
  have he : mapPoints (rotate (-(Real.pi/k))) (permuteTuple σ (polygon k)) =
      polygon k := funext (polygon_rotate hk)
  rw [he, show permuteTuple σ φ = φ from rfl] at hr
  have h1 := mul_right_cancel₀ hne (hr.symm.trans (one_mul _).symm)
  rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, inv_eq_one] at h1; exact dvd_two_mul_of_exp_eq_one hk h1
end YangMills.Construction.EuclideanFunctionals.MaxFrequencyDivisible
end

namespace YangMills.Construction.EuclideanFunctionals.MaxFrequencyConvex
open Complex (I)
open Filter Topology RealPlane TopCoeffLinePositivity
variable {m : SharpScale} {S : ConnFamily} {k l : ℕ}

/-- A nonzero top coefficient is nonzero somewhere on any prescribed open
split of the labelled points across the time mirror. -/
theorem exists_on_split (hH : DistinctHarmonics.Holds) (d : PlaneDataWithAperture m S)
    (hn : 2 ≤ k + l) (htop : 1 ≤ maxFrequency S d.angle (k + l)) : ∃ (x : InjectiveConfigs openRightHalf k)
    (y : InjectiveConfigs openRightHalf l), topEntry S d.angle x.val y.val ≠ 0 := by
  let a : Fin k → Fin (k+l) := Fin.castAdd l
  let b : Fin l → Fin (k+l) := Fin.natAdd k
  let v : Fin (k+l) → RealPlane := fun i => !₂[((i : ℕ) : ℝ) - k + 1/2, 0]
  have hv : v ∈ injectivePointTuples (k+l) := fun i j hij => by
    have e := congrArg (fun u : RealPlane => u 0) hij; simp [v] at e; exact Fin.ext e
  have hA (i : Fin k) : v (a i) 0 < 0 := by
    have e : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    simp [v, a]; linarith
  have hB (j : Fin l) : 0 < v (b j) 0 := by simp [v, b]; linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  obtain ⟨ho, φ, hne⟩ := near_nonzero hH d hn htop hv
  have hneg : ∀ᶠ t in 𝓝 v, ∀ i : Fin k, t (a i) 0 < 0 := eventually_all.2 fun i =>
    (isOpen_lt (by fun_prop : Continuous fun t : Fin (k+l) → RealPlane => t (a i) 0) continuous_const).mem_nhds (hA i)
  have hpos : ∀ᶠ t in 𝓝 v, ∀ j : Fin l, 0 < t (b j) 0 := eventually_all.2 fun j =>
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : Fin (k+l) → RealPlane =>
      t (b j) 0)).mem_nhds (hB j)
  have ht : ∀ᶠ t in 𝓝 v, t ∈ injectivePointTuples (k+l) := ho.mem_nhds hv
  obtain ⟨t, hne', ht, h₁, h₂⟩ := (hne.and_eventually (ht.and (hneg.and hpos))).exists
  let x : LabelledPoints k := ⟨fun i => reflectFirst (t (a i)), fun i => φ (a i), fun i => (φ (a i)).2⟩
  let y : LabelledPoints l := ⟨fun j => t (b j), fun j => φ (b j), fun j => (φ (b j)).2⟩
  have hx : x.IsInjectiveIn openRightHalf := by
    refine ⟨fun i j he => Fin.castAdd_injective _ _ (ht ((Function.LeftInverse.injective reflectFirst_involutive) he)),
      fun i => ?_⟩
    change 0 < reflectFirst (t (a i)) 0; simpa [reflectFirst] using h₁ i
  have hy : y.IsInjectiveIn openRightHalf := ⟨fun i j he => Fin.natAdd_injective _ _ (ht he), h₂⟩
  have he : Fin.append x.labelVec y.labelVec = φ := funext fun i => by
    induction i using Fin.addCases <;> simp [x, y, LabelledPoints.labelVec, a, b]
  have he' : mapAppend reflectFirst x.points y.points = t := funext fun i => by
    induction i using Fin.addCases <;> simp [mapAppend, mapPoints, x, y, reflectFirst_involutive, a, b]
  refine ⟨⟨x,hx⟩, ⟨y,hy⟩, ?_⟩; simpa only [topEntry, he, he'] using hne'

/-- Compare the leading coefficients on any split into two nonempty lists. -/
theorem holds_of (hH : DistinctHarmonics.Holds) (hGram : AllPositivity) : Holds := by
  intro m S d k l hk hl; by_cases h0 : maxFrequency S d.angle (k+l) = 0
  · simp [h0]
  obtain ⟨x,y,hc⟩ := exists_on_split hH d (by omega : 2 ≤ k+l) (Nat.one_le_iff_ne_zero.mpr h0)
  rw [two_mul k, two_mul l]; exact (topEntry_rates hGram d x y hk hl hc).1
end YangMills.Construction.EuclideanFunctionals.MaxFrequencyConvex

namespace YangMills.Construction.EuclideanFunctionals.PencilHarmonics
open Complex (I)
open RealPlane ForwardTube Filter
section QuarterPeriodic
variable {f : ℂ → ℂ}
theorem exp_quarter_period (n : ℤ) (z : ℂ) :
    Complex.exp (-(4 * I * (n : ℂ) * (z + ((Real.pi / 2 : ℝ) : ℂ)))) = Complex.exp (-(4 * I * (n : ℂ) * z)) := by
  have key : -(4 * I * (n : ℂ) * (z + ((Real.pi / 2 : ℝ) : ℂ))) =
      -(4 * I * (n : ℂ) * z) + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- Moving the integration line away from the frequency gives exponential decay
whenever the frequency exceeds the exponential type. -/
theorem coeff_eq_zero (hf : Differentiable ℂ f) (hp : (fun w : ℂ => f (w + ((Real.pi / 2 : ℝ) : ℂ))) = f)
    {C E : ℝ} (hg : ∀ t s : ℝ, ‖f ((t : ℂ) + I * (s : ℂ))‖ ≤ C * Real.exp (E * |s|)) (n : ℤ) (hE : E < 4 * |(n : ℝ)|) :
    ((2 / Real.pi : ℝ) : ℂ) * (∫ t : ℝ in (0 : ℝ)..(Real.pi / 2),
      f (t : ℂ) * Complex.exp (-(4 * I * (n : ℂ) * (t : ℂ)))) = 0 := by
  let g (z : ℂ) := f z * Complex.exp (-(4 * I * (n : ℂ) * z))
  have hd : Differentiable ℂ g := hf.mul (by fun_prop)
  have hper (z : ℂ) : g (z + ((Real.pi / 2 : ℝ) : ℂ)) = g z := by unfold g; rw [exp_quarter_period, congrFun hp z]
  let c := ∫ t : ℝ in (0 : ℝ)..(Real.pi / 2), g t
  suffices hc : c = 0 from mul_eq_zero_of_right _ hc
  set δ := 4 * |(n : ℝ)| - E with hδ
  have hδpos : 0 < δ := sub_pos.mpr hE
  have hdecay (r : ℝ) (hr : 0 ≤ r) : ‖c‖ ≤ C * Real.exp (-(δ * r)) * |Real.pi / 2 - 0| := by
    have step (s : ℝ) (hs : |s| = r) (hn : 4 * (n : ℝ) * s = -(4 * |(n : ℝ)| * r)) :
        ‖c‖ ≤ C * Real.exp (-(δ * r)) * |Real.pi / 2 - 0| := by
      unfold c
      rw [ComplexAnalysis.integral_shift_of_periodic hd 0 (Real.pi / 2) s (by simpa only [sub_zero] using hper)]
      simp only [g, mul_comm (s : ℂ) I]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_; rw [norm_mul, Complex.norm_exp]
      refine (mul_le_mul_of_nonneg_right (hg t s) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, hs, hδ]; congr 2
      simp [Complex.mul_re, Complex.mul_im]; linarith only [hn]
    rcases le_total 0 (n : ℝ) with hn | hn
    · refine step (-r) (by rw [abs_neg, abs_of_nonneg hr]) ?_; rw [abs_of_nonneg hn]; ring
    · refine step r (abs_of_nonneg hr) ?_; rw [abs_of_nonpos hn]; ring
  have ht := ((TopCoeffLinePositivity.exp_decay hδpos).const_mul C).mul_const |Real.pi / 2 - 0|
  rw [mul_zero, zero_mul] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht ((eventually_ge_atTop 0).mono hdecay))
theorem eq_finset_sum_of_real (hf : Continuous f) (hperiod : (fun w : ℂ => f (w + ((Real.pi / 2 : ℝ) : ℂ))) = f)
    {c : ℤ → ℂ} (hc : ∀ n, c n = ((2 / Real.pi : ℝ) : ℂ) * ∫ t : ℝ in (0 : ℝ)..(Real.pi / 2),
    f (t : ℂ) * Complex.exp (-(4 * I * (n : ℂ) * (t : ℂ)))) (F : Finset ℤ) (hF : ∀ n ∉ F, c n = 0) (x : ℝ) :
    f (x : ℂ) = ∑ n ∈ F, c n * Complex.exp (4 * I * (n : ℂ) * (x : ℂ)) := by
  have : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
  have hp : Function.Periodic (fun t : ℝ => f (t : ℂ)) (Real.pi / 2) := fun t => by
    simpa using congrFun hperiod (t : ℂ)
  let g : C(AddCircle (Real.pi / 2), ℂ) :=
    ⟨hp.lift, continuous_coinduced_dom.mpr (by
      exact (hf.comp Complex.continuous_ofReal))⟩
  have hgx (t : ℝ) : g (t : AddCircle (Real.pi / 2)) = f (t : ℂ) := hp.lift_coe t
  have hchar (k : ℤ) (t : ℝ) : AddCircle.fourier k (t : AddCircle (Real.pi / 2)) =
      Complex.exp (4 * I * (k : ℂ) * (t : ℂ)) := by
    rw [fourier_coe_apply]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  have hcoeff (k) : AddCircle.fourierCoeff g k = c k := by
    rw [fourierCoeff_eq_intervalIntegral _ k 0, hc k, zero_add, Complex.real_smul, one_div, inv_div]
    congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    show AddCircle.fourier (-k) (t : AddCircle (Real.pi / 2)) • g (t : AddCircle (Real.pi / 2)) = _
    rw [hgx, hchar, smul_eq_mul, mul_comm]; congr 2
    push_cast; ring
  have hsumm : Summable (AddCircle.fourierCoeff g) :=
    summable_of_ne_finset_zero (s := F) fun n hn => by rw [hcoeff]; exact hF n hn
  have e2 : HasSum (fun i => AddCircle.fourierCoeff g i • AddCircle.fourier i (x : AddCircle (Real.pi / 2)))
      (∑ n ∈ F, AddCircle.fourierCoeff g n • AddCircle.fourier n (x : AddCircle (Real.pi / 2))) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [hcoeff, hF n hn, zero_smul]
  rw [← hgx, (AddCircle.hasSum_fourier_series_apply_of_summable hsumm (x : AddCircle (Real.pi / 2))).unique e2]
  exact Finset.sum_congr rfl fun n _ => by rw [hcoeff, hchar, smul_eq_mul]
end QuarterPeriodic
theorem holds (hangle : AngleFunctionOnPencil.Holds) : Holds := fun m S d q hq y hy φ => by
  obtain ⟨hf, ⟨hper, hreal⟩, hg⟩ := hangle m S d q hq y hy φ
  have hvanish : VanishAbove d y φ := fun n hn => by
    refine coeff_eq_zero hf hper hg n ?_; unfold harmonicBound at hn; linarith
  refine ⟨hvanish, @fun F hF z => ?_, fun n => ?_⟩
  · exact congrFun (TwoPoints.EntireAngleContinuationProof.eq_of_forall_ofReal_eq
      (g := fun z => ∑ n ∈ F, angleHarmonic S d.angle y φ n * Complex.exp (4 * I * (n : ℂ) * z))
      hf (by fun_prop)
      (fun x => eq_finset_sum_of_real hf.continuous hper
        (c := angleHarmonic S d.angle y φ) (fun _ => rfl) _ hF x)) _
  · unfold angleHarmonic; have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    rw [map_mul, Complex.conj_ofReal, intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_of_le hpi, ← integral_conj]
    refine congrArg (((2 / Real.pi : ℝ) : ℂ) * ·) (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_))
    show _ = (starRingEnd ℂ) (angleFunction S d.angle y φ (t : ℂ) * Complex.exp (-(4 * I * (n : ℂ) * (t : ℂ))))
    rw [map_mul, ← Complex.exp_conj, Complex.conj_eq_iff_im.mpr (hreal t)]
    refine congrArg (fun z => angleFunction S d.angle y φ (t : ℂ) * Complex.exp z) ?_
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
    push_cast; ring
end YangMills.Construction.EuclideanFunctionals.PencilHarmonics
