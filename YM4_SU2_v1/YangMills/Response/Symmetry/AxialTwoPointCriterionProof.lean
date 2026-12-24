import YangMills.Response.Schwinger.AxialSmoothing
import YangMills.Response.Schwinger.PlateBoundFromTheInsertionBoundWithDataProof
import YangMills.Response.Schwinger.TuplesSpansAndActionsProof
import YangMills.Response.Symmetry.ConvexityOfTheTopFrequencyProof
import YangMills.Response.AxialGrowthFromDyadicPairsProof
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.AxialSmoothing
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Pointwise
section
def cf (f : R4 → ℝ) : R4 → ℂ := fun x => f x
def Good (f : R4 → ℝ) : Prop := f ∈ C1c ℝ ∧ tsupport f ⊆ upperHalf
theorem supp_cf (f : R4 → ℝ) : tsupport (cf f) = tsupport f := by
  unfold tsupport; congr 1; ext x; simp [cf, Function.mem_support]
theorem move_support (q : EuclidMotion) (f : R4 → ℝ) : tsupport (q.actFn f) = q '' tsupport f := by
  rw [← Moments.supp_eq_tsupport, MotionProofs.supp_actFn, Moments.supp_eq_tsupport]
theorem Good.pos {f : R4 → ℝ} (hf : Good f) : toFree [f] ∈ finCombIn upperHalf := by
  exact toFree_mem_finCombIn (InsertionForm.singleton_mem_sepIn hf.1 hf.2)
theorem Good.transl {x : R4} (hx : 0 ≤ x 3) {f : R4 → ℝ} (hf : Good f) : Good ((EuclidMotion.transl x).actFn f) := by
  refine ⟨MotionProofs.actFn_mem_C1c _ hf.1, (move_support (EuclidMotion.transl x) f).subset.trans ?_⟩
  rintro _ ⟨a,ha,rfl⟩; exact add_pos_of_pos_of_nonneg (show 0 < a 3 from hf.2 ha) hx
theorem Good.flip {f : R4 → ℝ} (hf : Good f) : tsupport (cf (timeFlip.actFn f)) ⊆ {x : R4 | x 3 < 0} := by
  rw [supp_cf,move_support]
  simpa using (Set.image_mono (f := timeFlip) hf.2).trans (MotionProofs.timeFlip_image_above 0).subset
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
def vec (f : R4 → ℝ) := readClass σ.recon.cls (toFree [f])
def val (S : ConnFamily) (f g : R4 → ℝ) : ℂ := centeredFnFree S (toFree [f,g])
theorem inner_val {σ : EuclidFunctionalWithRecon m S} {f g : R4 → ℝ}
    (hf : Good f) (hg : Good g) : ⟪vec σ f,vec σ g⟫_ℂ = val S (timeFlip.actFn f) g := by
  rw [vec,vec,readClass,readClass,dite_eq_left hf.pos,dite_eq_left hg.pos,σ.recon.inner_cls,osForm]
  change centeredFnFree S (freeMul (timeFlip.actFree (freeConj (toFree [f]))) (toFree [g])) = _
  rw [MotionProofs.freeConj_toFree, TupleRules.actFree_toFree, TupleRules.freeMul_toFree]; rfl
theorem vec_move {x : R4} (hx : 0 ≤ x 3) {f : R4 → ℝ} (hf : Good f) :
    σ.coneOp (SpectralPoint.ofRealPoint x) (vec σ f) = vec σ ((EuclidMotion.transl x).actFn f) := by
  rw [vec,readClass,dite_eq_left (hf.pos),(σ.coneOp_cls x hx ⟨_,hf.pos⟩)]
  exact congrArg (readClass σ.recon.cls) (TupleRules.actFree_toFree (EuclidMotion.transl x) [f])
theorem momentAt_pair (S : ConnFamily) (f g : R4 → ℝ) : Moments.momentAt S ![cf f, cf g] = val S f g := by
  have hr : ∀ i, IsRealValued (![cf f,cf g] i) := by intro i; fin_cases i <;> exact fun x => rfl
  rw [Moments.momentAt, complexTuple_of_real _ hr]; simp [List.ofFn_succ,cf,val]

/-- Keep the reflected test in the first slot, as in the reconstruction inner product.
Only the second slot is smeared. -/
theorem Good.smear_eq (hl : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem)
    {p f g : R4 → ℝ} (hp : Good p) (hf : Good f) (hg : Good g) :
    avg σ (vec σ p) (vec σ f) g = Moments.momentAt S ![cf (timeFlip.actFn p), «conv» (cf g) (cf f)] := by
  let t := cf (timeFlip.actFn p)
  let K := ![tsupport t, tsupport f + tsupport g]
  have ht : t ∈ C1c ℂ := RealTuples.ofReal_mem_C1c (MotionProofs.actFn_mem_C1c timeFlip hp.1)
  have hd : Disjoint (K 1) (K 0) := by
    refine Set.disjoint_left.mpr ?_; rintro _ ⟨x,hx,y,hy,rfl⟩ h
    exact not_lt.mpr (add_pos (show 0 < x 3 from hf.2 hx) (show 0 < y 3 from hg.2 hy)).le (hp.flip h)
  have hd' : Pairwise fun i j => Disjoint (K i) (K j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact hd | exact hd.symm | exact (hij rfl).elim
  have hK : ∀ i, IsCompact (K i) := fun i => by
    fin_cases i
    · exact ht.2
    · exact hf.1.2.isCompact.add hg.1.2.isCompact
  have hg' := (Moments.mem_C1c_iff_contDiff _).mp (RealTuples.ofReal_mem_C1c hg.1)
  have he := Smearing.momentAt_update_conv volume (ContinuousLinearMap.id ℝ R4)
    hd' (hl S).1 (hb m S σ 2 (by decide) K hK hd') (g := ![t,cf f]) (l := 1)
    (fun i hi => by
      fin_cases i
      · exact ⟨ht,Set.Subset.rfl⟩
      · exact (hi rfl).elim)
    (b := cf g) (h := cf f) hg'.1.continuous hg'.2 (RealTuples.ofReal_mem_C1c hf.1)
    (by
      change tsupport (cf f) + id '' tsupport (cf g) ⊆ tsupport f + tsupport g
      rw [Set.image_id,supp_cf,supp_cf])
  have hu (z : R4 → ℂ) : Function.update ![t,cf f] 1 z = ![t,z] := funext fun i => by
    fin_cases i <;> simp
  simp only [hu] at he; refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) he.symm
  by_cases hx : g x = 0
  · simp [cf,hx]
  have hx' : 0 ≤ x 3 := le_of_lt (hg.2 (subset_tsupport _ hx))
  dsimp only; rw [vec_move σ hx' hf, inner_val hp (hf.transl hx')]
  exact congrArg ((g x : ℂ) * ·) (momentAt_pair S (timeFlip.actFn p) ((EuclidMotion.transl x).actFn f)).symm

theorem T_adjoint (hσ : σ.ConeCondition) {t : ℝ} (ht : 0 < t) : (T σ t).adjoint = T σ t := by
  have h := hσ.adj ![0,0,0,t] ht.le; rw [← DirectSpectrum.axis_eq] at h
  change star (T σ t) = σ.coneOp (SpectralPoint.reflectConj (time t)) at h
  have he : SpectralPoint.reflectConj (time t) = time t := funext fun i => by
    fin_cases i <;> simp [SpectralPoint.reflectConj,SpectralPoint.spatialComplex,time,Fin.snoc]
  rwa [he] at h
theorem vec_swaps (hσ : σ.ConeCondition)
    (hl : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem) {f g : R4 → ℝ} (hf : Good f) (hg : Good g) :
    Swaps σ (vec σ f) (vec σ g) f g := by
  intro t ht
  let x : R4 := ![0,0,0,t+t]; have hx : 0 ≤ x 3 := by simp [x,ht.le]
  have he : (T σ t).adjoint (T σ t (vec σ f)) = vec σ ((EuclidMotion.transl x).actFn f) := by
    rw [T_adjoint σ hσ ht,← _root_.mul_apply_eq_comp,T_mul σ hσ ht.le ht.le]
    rw [T, show time (t+t) = SpectralPoint.ofRealPoint x from DirectSpectrum.axis_eq (t+t), vec_move σ hx hf]
  dsimp only
  have hp := hf.transl hx
  rw [he, hp.smear_eq σ hl hb hf hg, hp.smear_eq σ hl hb hg hf, PlateAverages.conv_comm (cf g)]
end
open RealPlane ForwardTube PlateVectorsProduct
open PeriodicLattice (coordVec)
section
variable {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
abbrev XY := Fin 2 → ℝ
def pt (a : XY) : RealPlane := WithLp.toLp 2 a
def atom (ρ : RealPlane → ℝ) (ψ : realLabels) (a : XY) (x : R4) : ℝ :=
  ρ (planeComponent x - pt a) * ψ.1 (orthogonalComponent x)
theorem cf_atom (ρ : RealPlane → ℝ) (ψ : realLabels) (a : XY) :
    cf (atom ρ ψ a) = (planeShift (pt a)).actFn (productFunction (RealPlane.ofRealFun ρ) ψ.1) := by
  rw [ProductMotions.shift_product]
  funext x; simp [cf,atom,productFunction,RealPlane.ofRealFun,translateProfile]
theorem atom_support {d : PlaneDataWithAperture m S} {η : ℝ} (hη : 0 < η)
    {ρ : ℕ+ → RealPlane → ℝ} (hr : d.IsRadialMollifier η ρ) (j : ℕ+) (ψ : realLabels) (a : XY) :
    atom (ρ j) ψ a ∈ C1c ℝ ∧ ∀ x ∈ tsupport (atom (ρ j) ψ a),
      |x 3 - a 0| < η/4 ∧ |x 0 - a 1| < η/4 := by
  have hrp := hr.ofRealFun_mem hη j
  have hprod := ProductMotions.productFunctionsCompactC1 _ hrp.1 _ ψ.2
  have hmem := MotionProofs.actFn_mem_C1c (planeShift (pt a)) hprod.1; rw [← cf_atom (ρ j) ψ a] at hmem
  refine ⟨InsertionForm.re_mem_C1c hmem,?_⟩
  rw [← supp_cf, cf_atom, ← Moments.supp_eq_tsupport, MotionProofs.supp_actFn]; rintro _ ⟨x,hx,rfl⟩
  have hs' : ‖planeComponent x‖ < d.base.frac * η := by simpa [openDiscAt] using hrp.2 ((hprod.2 hx).1)
  have hlt : d.base.frac < 1/4 := d.base.frac_mem.2
  have hn (i : Fin 2) : |planeComponent x i| < η/4 := by
    have : |planeComponent x i| ≤ ‖planeComponent x‖ := by simpa using PiLp.norm_apply_le (planeComponent x) i
    nlinarith
  simpa [planeShift,EuclidMotion.transl,embedFour,coordVec,pt,planeComponent] using And.intro (hn 0) (hn 1)
theorem vector_test (hP : PlateVectorsProduct.Holds) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {ρ : ℕ+ → RealPlane → ℝ} (hρ : d.IsRadialMollifier η ρ) (j : ℕ+) (ψ : realLabels) : ∃ f : R4 → ℝ,
    Good f ∧ Integrable f ∧ (∫ x, ‖f x‖) = ∫ x, ‖ψ.1 x‖ ∧ V d η ρ j ψ (timeTranslate (η/2)) = vec d.base.sigma f := by
  let a : XY := ![η/2,0]
  let y := pt a; let α := RealPlane.ofRealFun (ρ j)
  let P := productFunction α ψ.1; let f := atom (ρ j) ψ a
  have he : cf f = (planeShift y).actFn P := cf_atom (ρ j) ψ a
  have hα := (hρ.ofRealFun_mem hη j).1
  obtain ⟨hfc, hs⟩ := atom_support hη hρ j ψ a
  have hpos : tsupport f ⊆ upperHalf := fun {x} hx => by
    have h : |x 3 - η/2| < η/4 := (hs x hx).1
    show 0 < x 3; linarith [(abs_lt.mp h).1]
  refine ⟨f,⟨hfc,hpos⟩,?_,?_,?_⟩
  · obtain ⟨hc, hk⟩ := (Moments.mem_C1c_iff_contDiff _).mp hfc
    exact hc.continuous.integrable_of_hasCompactSupport hk
  · have hp : profileL1Norm α = 1 := hρ.profile_norm j
    have hi : (∫ x, ‖f x‖) = ∫ x, ‖P (x - embedFour y)‖ := by
      apply integral_congr_ae; refine Eventually.of_forall fun x => ?_
      simpa only [planeShift, EuclidMotion.actFn_transl, cf, Complex.norm_real] using congrArg norm (congrFun he x)
    rw [hi,integral_sub_right_eq_self (fun x => ‖P x‖) (embedFour y)]
    exact (MotionMulRules.integral_norm_productFunction (α := α) hα ψ.2).trans (by rw [hp,one_mul])
  · obtain ⟨-, hval⟩ := ((hP m S d η hη hη' ρ hρ j).1 1 (fun _ => ψ)).2.2.2 (fun _ => y)
      ⟨fun _ => show η/4 ≤ η/2 from by linarith,fun i hi => False.elim (by omega)⟩
    have hv : (fun _ : Fin 1 => embedPlane y) = fun _ => timeTranslate (η/2) := by
      funext i; simp [embedPlane,timeTranslate,y,pt,a]
    rw [hv] at hval; refine hval.trans ?_
    change readClass _ (complexTuple (fun _ : Fin 1 => (planeShift y).actFn P)) = vec _ f
    rw [← he,complexTuple_of_real _ (by intro i x; rfl)]
    simp [vec,cf,List.ofFn_succ]
theorem kernel_decay_from_bumps
    (hM : MollifierInnerAtComplexPoints.Holds) (hP : PlaneKernelProps.Holds) (hV : PlateVectorsProduct.Holds)
    (hRad : RadialMollifiers.ExistAndConvergeC1)
    (hl : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem)
    {g : ℕ → R4 → ℝ} (hG : ∀ n, Good (g n) ∧ (∀ x, 0 ≤ g n x) ∧
      (∀ x, g n x ≠ 0 → ∀ j, |x j| ≤ ((2 : ℝ) ^ n)⁻¹) ∧ ∫ x, g n x = ((2 : ℝ) ^ n)⁻¹ ^ (4 : ℕ))
    (hDecay : Tendsto (fun n => ‖vec d.base.sigma (g n)‖^2) atTop (𝓝 0)) (ψ : realLabels) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, ∀ z, r ≤ gap z → r^8 * ‖K S ψ z‖ ≤ ε := by
  have hW : Witness d.base.sigma (fun n => vec d.base.sigma (g n)) g := by
    constructor
    · exact fun n => ((Moments.mem_C1c_iff_contDiff _).mp (hG n).1.1).1.continuous
    · exact fun n => ((Moments.mem_C1c_iff_contDiff _).mp (hG n).1.1).2
    · exact fun n => (hG n).1.2
    · exact fun n => (hG n).2.1
    · intro n x hx; refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^n)).mpr fun j => ?_
      simpa [one_div] using (hG n).2.2.1 x hx j
    · intro n;simpa [one_div] using (hG n).2.2.2
    · simpa [Real.sqrt_sq (norm_nonneg _)] using hDecay.sqrt
  refine kernel_decay d hM hP hW (L:=(∫ x, ‖ψ.1 x‖)+1) (by positivity) (@fun η hη hη' => ?_) hε
  obtain ⟨ρ,hρ⟩ := (hRad m S d η ⟨hη,hη'⟩).1; refine ⟨ρ,hρ,fun j => ?_⟩
  obtain ⟨f,hf,hi',he,hm⟩ := vector_test d hV hη hη' hρ j ψ; refine ⟨f,hi',hf.2,by linarith,fun n => ?_⟩
  rw [hm]; exact vec_swaps d.base.sigma d.base.cone hl hb hf (hG n).1
end

open scoped ComplexOrder
open LimitSequences
variable {m : SharpScale} {S : ConnFamily}
section
variable {d : PlaneDataWithAperture m S}
structure PlaneFacts (S : ConnFamily) : Prop where
  move : MomentSymmetry.MotionInvariant S
  plates : PlateVectorsProduct.Holds
  bumps : RadialMollifiers.ExistAndConvergeC1
  kernel : PlaneKernelProps.Holds
def pair (S : ConnFamily) (ρ : RealPlane → ℝ) (ψ : realLabels) (a b : XY) := val S (atom ρ ψ a) (atom ρ ψ b)
def IsRad (ρ : RealPlane → ℝ) : Prop := ∀ v w, ‖v‖ = ‖w‖ → ρ v = ρ w
theorem val_move (q : EuclidMotion) (hq : ∀ F, centeredFnFree S (q.actFree F) = centeredFnFree S F) (f g : R4 → ℝ) :
    val S (q.actFn f) (q.actFn g) = val S f g := by
  have h := hq (toFree [f,g]); rwa [TupleRules.actFree_toFree] at h
def Carries (q : EuclidMotion) (a b : XY) : Prop := ∀ x : R4,
  orthogonalComponent (q x) = orthogonalComponent x ∧ ‖planeComponent (q x) - pt b‖ = ‖planeComponent x - pt a‖
theorem atom_move {q : EuclidMotion} {a b : XY} (hq : Carries q a b)
    {ρ : RealPlane → ℝ} (hρ : IsRad ρ) (ψ : realLabels) :
    q.actFn (atom ρ ψ a) = atom ρ ψ b := funext fun x => by
  obtain ⟨ho,hp⟩ := hq (q⁻¹ x)
  rw [EuclidMotion.apply_inv_apply] at ho hp; rw [EuclidMotion.actFn,atom,atom,ho,hρ _ _ hp]
def swap (x : XY) : XY := ![x 1,x 0]
def swapQ := ofSignedFrame (Equiv.swap 0 3,fun _ => 1)
theorem swapQ_carries (x : XY) : Carries swapQ x (swap x) := by
  intro u
  have hx : swapQ u = ![u 3,u 1,u 2,u 0] := by
    rw [swapQ,ofSignedFrame_apply]
    funext i;fin_cases i <;> simp [PeriodicLattice.SignedFrame.actOnVector, Equiv.swap_apply_def]
  refine hx.symm ▸ ⟨rfl,?_⟩; simp [EuclideanSpace.norm_eq,Fin.sum_univ_two,planeComponent,pt,swap,add_comm]
theorem pair_eq_moll (h : PlaneFacts S) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {ρ : ℕ+ → RealPlane → ℝ}
    (hr : d.IsRadialMollifier η ρ) (j : ℕ+) (ψ : realLabels) (u v a : XY) (ha : η < a 0) (huv : v-u=a) :
    pair S (ρ j) ψ u v = d.mollifiedKernel (q:=1) η ρ (fun _ => ψ.1) j (fun _ => embedPlane (pt a)) := by
  let w : Fin 2 → RealPlane := ![pt u,pt v]
  let φ : Fin 2 → RealPlane → ℝ := fun _ => ψ.1
  have hP := (h.plates m S d η hη hη' ρ hr j).2 1 (fun _ => ψ)
  have hd (k : Fin 1) : successiveDiffs w k = pt a := by
    fin_cases k
    exact congrArg pt huv
  have hk := (hP.2.2 w fun k => by rw [hd]; change η/2 ≤ a 0; linarith).2
  simp_rw [hd] at hk; refine Eq.trans ?_ hk
  have he : productsOfShiftedProfiles w (fun _ => RealPlane.ofRealFun (ρ j)) φ =
      ![cf (atom (ρ j) ψ u),cf (atom (ρ j) ψ v)] := by
    funext i x
    fin_cases i <;> simp [productsOfShiftedProfiles,w,φ,productFunction,translateProfile,
      RealPlane.ofRealFun,cf,atom]
  rw [he]; exact (momentAt_pair S _ _).symm

/-- For fixed displacement the limit holds for every choice of endpoints. -/
def Rep (d : PlaneDataWithAperture m S) (ψ : realLabels) (a : XY) (c : ℂ) : Prop := ∀ᶠ η in 𝓝[>] (0:ℝ),
    ∀ ρ, d.IsRadialMollifier η ρ → ∀ u v : XY, v-u=a → Tendsto (fun j => pair S (ρ j) ψ u v) atTop (𝓝 c)
section
variable {ψ : realLabels} {a : XY} {c : ℂ}
theorem rep_pos (h : PlaneFacts S) (d : PlaneDataWithAperture m S)
    (ψ : realLabels) (a : XY) (ha : 0 < a 0) : Rep d ψ a (K S ψ (embedPlane (pt a))) := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos ha)] with η hη
  intro ρ hr u v huv; obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hη.2
  have hv : (fun _ : Fin 1 => embedPlane (pt a)) ∈ shiftedForwardTubePow 1 η := by
    refine @fun i _ => ⟨embedPlane (pt a) - timeTranslate (η/2),memTube ?_,add_sub_cancel _ _⟩; rw [gap_sub]
    simp [gap,embedPlane,pt];linarith [hη.1]
  have hp := (h.kernel m S d 1 le_rfl (fun _ => ψ)).tendsto η hη.1 h₁.le ρ hr (fun _ => embedPlane (pt a)) hv
  exact hp.congr' (Eventually.of_forall fun j => (pair_eq_moll h hη.1 h₁.le hr j ψ u v a h₂ huv).symm)
theorem Rep.unique (h : PlaneFacts S) {c' : ℂ} (ha : Rep d ψ a c) (hb : Rep d ψ a c') : c = c' := by
  obtain ⟨η,⟨hη,h₁,h₂⟩⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1))).and (ha.and hb)).exists
  obtain ⟨ρ,hρ⟩ := (h.bumps m S d η ⟨hη.1,hη.2.le⟩).1
  exact tendsto_nhds_unique (h₁ ρ hρ 0 a (sub_zero _)) (h₂ ρ hρ 0 a (sub_zero _))
theorem Rep.swap_xy (h : PlaneFacts S) (ha : Rep d ψ a c) : Rep d ψ (swap a) c := by
  filter_upwards [ha] with η hη
  intro ρ hr u v huv
  have he : swap v - swap u = a := funext fun i => by
    fin_cases i
    · exact congrFun huv 1
    · exact congrFun huv 0
  refine (hη ρ hr _ _ he).congr (fun j => ?_)
  have hm := val_move (S := S) swapQ (fun F => (h.move F).2 swapQ ⟨_,rfl⟩) (atom (ρ j) ψ u) (atom (ρ j) ψ v)
  rwa [atom_move (swapQ_carries u) (hr.norm_eq j), atom_move (swapQ_carries v) (hr.norm_eq j)] at hm
end
open scoped ComplexConjugate
/-- In diagonal coordinates the mirror changes the sign of the first coordinate. -/
def diagonal (t s : ℝ) : XY := ![t-s,t+s]
def line (t s : ℝ) : XY := diagonal (t/2) s
theorem diff_lines (t r s : ℝ) : line t s - line (-t) r = diagonal t (s-r) := funext fun i => by
  fin_cases i <;> simp [line,diagonal] <;> ring
theorem diagonal_carries (t s : ℝ) : Carries diagonalMirror (line t s) (line (-t) s) := by
  intro x; rw [diagonalMirror_apply]; refine ⟨rfl,?_⟩
  simp only [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]; congr 1
  simp [planeComponent,pt,line,diagonal]; ring
theorem line_pos {t η : ℝ} (hη : 0 < η) (ht : η < t) {ρ : ℕ+ → RealPlane → ℝ} (hr : d.IsRadialMollifier η ρ)
    (j : ℕ+) (ψ : realLabels) (s : ℝ) :
    supp (atom (ρ j) ψ (line t s)) ⊆ {x | 0 < x 0 + x 3} := fun {x} hx => by
  obtain ⟨h₃,h₀⟩ := (atom_support hη hr j ψ _).2 x hx
  have hsum : line t s 0 + line t s 1 = t := by simp [line,diagonal]
  show 0 < x 0 + x 3; linarith [(abs_lt.mp h₃).1, (abs_lt.mp h₀).1]
theorem mirror_PD (h : PlaneFacts S) (hp : CenteredMirrorGram S) (d : PlaneDataWithAperture m S) (ψ : realLabels)
    {t : ℝ} (ht : 0 < t) (g : ℝ → ℂ) (hg : ∀ s, Rep d ψ (diagonal t s) (g s)) : TwoPoints.PositiveDefinite g := by
  constructor; intro ι hι s c; unfold Rep at hg
  have hev := eventually_all.mpr fun i : ι => eventually_all.mpr fun j : ι => hg (s j - s i)
  obtain ⟨η,hη,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min one_pos ht))).and hev).exists
  obtain ⟨hη',hηt⟩ := lt_min_iff.mp hη.2; obtain ⟨ρ,hρ⟩ := (h.bumps m S d η ⟨hη.1,hη'.le⟩).1
  have ht' : Tendsto (fun k => ∑ i, ∑ j, conj (c i) * c j * pair S (ρ k) ψ (line (-t) (s i)) (line t (s j))) atTop
      (𝓝 (∑ i, ∑ j, conj (c i) * c j * g (s j-s i))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (he i j ρ hρ _ _ (diff_lines _ _ _)).const_mul _
  refine ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp ht') fun k => ?_
  have hb := hp c (fun i => atom (ρ k) ψ (line t (s i))) fun i =>
    InsertionForm.singleton_mem_sepIn (atom_support hη.1 hρ k ψ _).1 (line_pos hη.1 hηt hρ k ψ (s i))
  simp only [atom_move (diagonal_carries t _) (hρ.norm_eq k)] at hb; exact hb
end

open Complex (I)
open TopCoeffLinePositivity MaxFrequencyDivisible
/-- The two charts on the diagonal slice agree by the exchange of time and space.
Reflection positivity then gives a nonnegative kernel at the imaginary displacement. -/
private theorem diagonal_nonneg (hO : UnionKernel.Holds) (h : PlaneFacts S) (hp : CenteredMirrorGram S)
    (d : PlaneDataWithAperture m S) (ψ : realLabels) {t a : ℝ} (ha : |a| < t) :
    0 ≤ (K S ψ ((t : ℂ) - I * a, (t : ℂ) + I * a)).re := by
  have ht := (abs_nonneg a).trans_lt ha
  -- Restrict the union kernel to the diagonal line. Its two ordered tubes
  -- cover the strip, so exchange on the real overlap implies evenness.
  let w (z : ℂ) := ((t : ℂ) - z, (t : ℂ) + z)
  let P (z : ℂ) : Fin 2 → ℂ × ℂ := ![0,w z]
  let g (z : ℂ) := unionKernel S (q := 1) (fun _ => ψ) (P z)
  let U := {z : ℂ | |z.im| < t}
  have hK := (hO m S d 1 le_rfl (fun _ => ψ) rightAngleZero 1).2.2.1
  have hleft (z : ℂ) (hz : |z.im| < t - z.re) : P z ∈ orderedTube rightAngleZero 1 := fun i => by
    fin_cases i
    change w z - 0 ∈ rotatedForwardTube rightAngleZero
    rw [sub_zero, RotationRules.rotatedForwardTube_eq_preimage, Set.mem_preimage]
    simpa [rightAngleZero, TubeSemigroup.complexBoost_zero, RotationRules.mem_forwardTube_iff_abs, w] using hz
  have hMinus (z : ℂ) (hz : |z.im| < t - z.re) : g z = K S ψ (w z) := by
    unfold g K; rw [hK.1 _ _ _ (hleft z hz)]
    refine congrArg (planeKernel S (q := 1) (fun _ => ψ)) ?_; funext i
    fin_cases i
    change complexBoost (↑(-(0 : ℝ))) (w z - 0) = w z; simp [TubeSemigroup.complexBoost_zero]
  have hg : DifferentiableOn ℂ g U := by
    have hdP : Differentiable ℂ P := differentiable_pi.2 fun i => by
      fin_cases i <;> simp [P,w]
      fun_prop
    refine (holomorphicOnTuples_iff_differentiableOn.mp hK.2.2).2.comp hdP.differentiableOn (@fun z hz => ?_)
    have him : |z.im| < t := hz
    rcases le_total z.re 0 with h | h
    · exact Set.mem_iUnion₂.mpr ⟨rightAngleZero, 1, hleft z (by linarith)⟩
    refine Set.mem_iUnion₂.mpr ⟨rightAngle, 1, fun i => ?_⟩
    fin_cases i
    change w z - 0 ∈ rotatedForwardTube rightAngle
    rw [sub_zero, RotationRules.rotatedForwardTube_eq_preimage, Set.mem_preimage,
      RotationRules.complexBoost_eq, RotationRules.mem_forwardTube_iff_abs]
    have hcos : Complex.cos (↑(-(rightAngle : ℝ))) = 0 := by rw [← Complex.ofReal_cos]; simp [rightAngle]
    have hsin : Complex.sin (↑(-(rightAngle : ℝ))) = -1 := by rw [← Complex.ofReal_sin]; simp [rightAngle]
    rw [hcos, hsin]; simpa [w] using (show |z.im| < t + z.re by linarith)
  -- The same pair limit identifies the two analytic functions on the overlap.
  have left (s : ℝ) (hs : s < t) : Rep d ψ (diagonal t s) (g s) := by
    rw [hMinus s (by simpa using sub_pos.mpr hs)]
    simpa [w, diagonal, embedPlane, pt] using rep_pos h d ψ (diagonal t s) (show 0 < t - s from sub_pos.mpr hs)
  have right (s : ℝ) (hs : -t < s) : Rep d ψ (diagonal t s) (g (-s : ℂ)) := by
    simpa [swap, diagonal, sub_eq_add_neg] using (left (-s) (by linarith)).swap_xy h
  have heven : EqOn g (fun z => g (-z)) U := by
    have hcv : Convex ℝ U := by
      rw [show U = Complex.imCLM.toLinearMap ⁻¹' Ioo (-t) t from
        Set.ext fun z => (abs_lt : |z.im| < t ↔ -t < z.im ∧ z.im < t)]
      exact (convex_Ioo _ _).linear_preimage _
    refine TwoPoints.EntireAngleContinuationProof.eqOn_of_eventuallyEq_ofReal
      (isOpen_lt Complex.continuous_im.abs continuous_const) hcv.isPreconnected hg
      (hg.comp differentiable_neg.differentiableOn (fun z hz => by simpa [U] using hz))
      (c := 0) (by simp [ht]) ?_
    filter_upwards [Ioo_mem_nhds (show -t < 0 by linarith) ht] with s hs
    exact (left s hs.2).unique h (right s hs.1)
  have hgneg {z : ℂ} (hz : z ∈ U) : g z = g (-z) := heven hz
  have hrep (s : ℝ) : Rep d ψ (diagonal t s) (g s) := by
    rcases lt_or_ge s t with hs | hs
    · exact left s hs
    · rw [hgneg (show (s : ℂ) ∈ U by simp [U,ht])]; exact right s (by linarith)
  have he := TwoPoints.positiveDefinite_imaginaryAverage hg (mirror_PD h hp d ψ ht _ hrep) ha
  have hz : I * a ∈ U := by simpa [U] using ha
  rw [← hgneg hz, hMinus (I*a) (by simpa using ha),
    show ∀ v : ℂ, (1/2 : ℂ) * (v+v) = v by intro v; ring] at he
  exact he

/-- Only one reflected pair is needed. Its imaginary boosts detect the top coefficient. -/
private def axis : Fin 2 → RealPlane := ![reflectFirst unitX,unitX]
private theorem axis_strict : StrictMono fun i => axis i 0 := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  fin_cases i
  norm_num [axis,reflectFirst,unitX]
private def diagonalPair := mapPoints (RealPlane.rotate (Real.pi/4)) axis
private theorem diagonal_strict : StrictMono fun i => diagonalPair i 0 := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  fin_cases i
  norm_num [diagonalPair,mapPoints,RealPlane.rotate,axis, reflectFirst,unitX,Real.cos_pi_div_four]

private theorem diagonal_boost_nonneg (hO : UnionKernel.Holds) (h : PlaneFacts S) (hp : CenteredMirrorGram S)
    (d : PlaneDataWithAperture m S) (ψ : realLabels) (s : ℝ) :
    0 ≤ (K S ψ (imagBoost s (embedPlane (diagonalPair 1 - diagonalPair 0)))).re := by
  have e : imagBoost s (embedPlane (diagonalPair 1 - diagonalPair 0)) = (((Real.sqrt 2 * Real.cosh s:ℝ):ℂ) -
    I * (Real.sqrt 2 * Real.sinh s:ℝ), ((Real.sqrt 2 * Real.cosh s:ℝ):ℂ) + I * (Real.sqrt 2 * Real.sinh s:ℝ)) := by
    have ey : diagonalPair 1 - diagonalPair 0 = !₂[Real.sqrt 2,Real.sqrt 2] := by
      ext i
      fin_cases i <;> simp [diagonalPair,mapPoints,RealPlane.rotate,axis,unitX,
        reflectFirst,Real.cos_pi_div_four,Real.sin_pi_div_four]
    rw [ey]
    apply Prod.ext <;> simp [imagBoost,RotationRules.complexBoost_eq,embedPlane,
      mul_comm I,Complex.cos_mul_I,Complex.sin_mul_I] <;> ring
  rw [e]; apply diagonal_nonneg hO h hp d
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<Real.sqrt 2),Real.abs_sinh,← Real.cosh_abs s]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_cosh _) (by norm_num)

private theorem leading_limit (d : PlaneDataWithAperture m S) (hD : DistinctHarmonics.Holds) (hO : UnionKernel.Holds)
    (ψ : realLabels) (y : Fin 2 → RealPlane) (hy : StrictMono fun i => y i 0) : Tendsto (fun s : ℝ =>
    (Real.exp (-(4 * (maxFrequency S d.angle 2 : ℝ) * s)) : ℂ) * K S ψ (imagBoost s (embedPlane (y 1 - y 0)))) atTop
    (𝓝 (pointHarmonic S d.angle (-(maxFrequency S d.angle 2 : ℤ)) 2 (fun _ => ψ) y)) := by
  refine (tendsto_exp_mul_sum_lowest (maxFrequency S d.angle 2)
    (fun k => pointHarmonic S d.angle k 2 (fun _ => ψ) y)).congr fun s => ?_
  have e : (fun k : Fin (2 - 1) => imagBoost s (embedPlane (successiveDifferences y k))) =
      (fun _ => imagBoost s (embedPlane (y 1 - y 0))) := by funext k; fin_cases k; rfl
  have eq := planeKernel_imagBoost_eq_harmonicSum hD hO d (N := 2) le_rfl (fun _ => ψ) y hy s
  rw [e] at eq; exact congrArg (_ * ·) eq.symm

/-- A top frequency of at least two violates small-scale decay on the axis.
At frequency one a rotation by π/4 reverses the sign of the same coefficient. -/
private theorem maxFrequency_two (h : PlaneFacts S) (hp : CenteredMirrorGram S)
    (d : PlaneDataWithAperture m S) (hD : DistinctHarmonics.Holds) (hO : UnionKernel.Holds) (hPos : AllPositivity)
    (hDecay : ∀ ψ : realLabels, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, ∀ z, r ≤ gap z → r^8 * ‖K S ψ z‖ ≤ ε) :
    maxFrequency S d.angle 2 = 0 := by
  by_contra hn
  let N := maxFrequency S d.angle 2; have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨ψ,hne⟩ := polygon_nonzero hD hPos d (k := 1) le_rfl hN
    (polygon 1) (polygon_inj le_rfl) _ (polygon_reflect le_rfl) (polygon_right le_rfl) (polygon_rotate le_rfl)
  have hax : polygon 1 = axis := by
    have he : polygon 1 0 = axis 0 := by
      ext i
      fin_cases i <;> norm_num [polygon,vertex,vertexPhase,axis,reflectFirst,unitX]
    funext i
    fin_cases i
    · exact he
    · exact ((polygon_reflect (k:=1) le_rfl 0).symm.trans (congrArg reflectFirst he)).trans
        (reflectFirst_involutive unitX)
  rw [hax] at hne
  let C := pointHarmonic S d.angle (-(N : ℤ)) 2 (fun _ => ψ) axis
  have hz : C = 0 := by
    have hlead := leading_limit d hD hO ψ axis axis_strict
    rcases eq_or_lt_of_le hN with h1 | h2
    · let x : LabelledPoints 1 := ⟨fun _ => unitX, fun _ => ψ.1, fun _ => ψ.2⟩
      have hx : x.IsInjectiveIn openRightHalf :=
        ⟨Function.injective_of_subsingleton _, fun _ => show (0:ℝ) < 1 from one_pos⟩
      have hC : 0 ≤ C := by
        apply ge_of_tendsto (tendsto_exp_mul_sum_lowest N (fun k => pointHarmonic S d.angle k 2 (fun _ => ψ) axis))
        refine Eventually.of_forall fun s => mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le) ?_
        have ep : mapAppend reflectFirst x.points x.points = axis := by funext i; fin_cases i <;> rfl
        have el : Fin.append x.labelVec x.labelVec = (fun _ => ψ) := by funext i; fin_cases i <;> rfl
        simpa [harmonicGramKernel, harmonicSum, ep, el] using (hPos m S d s x x le_rfl le_rfl hx hx).1
      have hrot := (hD m S d 1 le_rfl (-(N : ℤ)) (fun _ => ψ)).2.2.2.2.1 axis
        (fun _ _ he => axis_strict.injective (congrArg (fun y => y 0) he)) (Real.pi/4)
      have ep : 4 * I * ((-(N : ℤ) : ℤ) : ℂ) * ((Real.pi/4:ℝ):ℂ) = -(Real.pi * I) := by rw [← h1]; push_cast; ring
      have hneg : 0 ≤ (-C).re := by
        have hlim := leading_limit d hD hO ψ diagonalPair diagonal_strict
        change Tendsto _ _ (𝓝 (pointHarmonic S d.angle (-(N : ℤ)) 2 (fun _ => ψ) diagonalPair)) at hlim
        have hdiag : pointHarmonic S d.angle (-(N : ℤ)) 2 (fun _ => ψ) diagonalPair = -C := by
          rwa [ep,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_mul] at hrot
        rw [hdiag] at hlim
        refine ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hlim) fun s => ?_
        simp only [Function.comp_apply, Complex.re_ofReal_mul]
        exact mul_nonneg (Real.exp_pos _).le (diagonal_boost_nonneg hO h hp d ψ s)
      -- Positivity on the axis already forces the imaginary part to vanish.
      obtain ⟨hpos, him⟩ := Complex.nonneg_iff.mp hC
      rw [Complex.neg_re, neg_nonneg] at hneg; exact Complex.ext (hneg.antisymm hpos) him.symm
    · refine tendsto_nhds_unique hlead (Metric.tendsto_nhds.mpr fun ε hε => ?_)
      obtain ⟨δ,hδ,hd⟩ := hDecay ψ (ε/2) (half_pos hε)
      filter_upwards [eventually_ge_atTop (0:ℝ),
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds hδ)] with s hs hl
      let z := imagBoost s (embedPlane (axis 1 - axis 0))
      have he : gap z = 2 * Real.exp (-s) := by
        simp [z,imagBoost,RotationRules.complexBoost_eq,axis,unitX,reflectFirst,embedPlane,gap,
          mul_comm I,Complex.cos_mul_I,Complex.sin_mul_I,abs_mul,← Complex.ofReal_sinh,Real.abs_sinh,abs_of_nonneg hs]
        rw [← Real.cosh_sub_sinh];ring
      have hpow : Real.exp (-(4 * (N:ℝ) * s)) ≤ Real.exp (-s) ^ 8 := by
        rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr
        have : 2 ≤ (N:ℝ) := by exact_mod_cast h2
        push_cast; nlinarith
      rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_lt
        ((hd _ ⟨Real.exp_pos _,hl⟩ z (by rw [he];linarith [Real.exp_pos (-s)])).trans_lt (half_lt_self hε))
  exact hne hz
end YangMills.Construction.EuclideanFunctionals.AxialSmoothing

namespace YangMills.Construction.EuclideanFunctionals.TwoPointTopFrequency
open AxialSmoothing PairFunctions Filter
open scoped InnerProductSpace
theorem val_pair (hT : TestSpaces.ConnectedTupleLaws) (S : ConnFamily) {c b : R4 → ℝ} (hm : [c, b] ∈ sepPairs) :
    val S c b = (evalPair (S.fn 2 le_rfl) c b : ℂ) := by
  have h₂ := hT.pair S ((TestSpaces.sepTupleListEquiv 2).symm ⟨[c, b], hm⟩)
  simp only [TestSpaces.centredOfConnFamily, TestSpaces.connFamilyOnTuples, Equiv.apply_symm_apply] at h₂
  exact (liftLin_toFree (fun X => (centeredFn S X : ℂ)) ⟨[c,b],hm.2⟩).trans
    (congrArg (fun t : ℝ => (t : ℂ)) (h₂.trans (evalPair_of_mem (S.fn 2 le_rfl) hm).symm))

theorem holds (hT : TestSpaces.ConnectedTupleLaws) (hM : MollifierInnerAtComplexPoints.Holds)
    (hP : PlaneKernelProps.Holds) (hV : PlateVectorsProduct.Holds) (hRad : RadialMollifiers.ExistAndConvergeC1)
    (hRed : MomentSymmetry.ReductionHolds) (hl : TensorComponents.MomentMultilinearity) (hb : Moments.MomentBoundsTheorem)
    (hD : DistinctHarmonics.Holds) (hO : UnionKernel.Holds) (hPos : TopCoeffLinePositivity.AllPositivity) : Holds := by
  intro m S d hp hDecay
  obtain ⟨-,hMove⟩ := hRed m S d.base.sigma; have h : PlaneFacts S := ⟨hMove,hV,hRad,hP⟩
  refine maxFrequency_two h hp d hD hO hPos ?_; obtain ⟨g,hg,hd⟩ := hDecay
  have hm (n : ℕ) : Good (g n) := ⟨(Moments.mem_C1c_iff_contDiff _).mpr (hg n).1.1,(hg n).1.2⟩
  have he (n : ℕ) : evalPair (S.fn 2 le_rfl) (timeFlip.actFn (g n)) (g n) = ‖vec d.base.sigma (g n)‖^2 := by
    apply Complex.ofReal_injective
    rw [← val_pair hT S (reflectedPositiveSingletonPair_mem_sepPairs (hg n).1),
      ← inner_val (σ:=d.base.sigma) (hm n) (hm n), inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  exact @fun ψ ε hε => kernel_decay_from_bumps d hM hP hV hRad hl hb (fun n => ⟨hm n,(hg n).2⟩) (hd.congr he) ψ hε
end YangMills.Construction.EuclideanFunctionals.TwoPointTopFrequency
end
