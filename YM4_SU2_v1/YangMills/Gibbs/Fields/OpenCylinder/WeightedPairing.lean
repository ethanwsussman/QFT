import YangMills.Gibbs.Fields.OpenCylinder.Perturbation
open scoped Classical Matrix ComplexOrder ComplexConjugate

/-! Comparison with a single reflected cylinder and support of the tilted half-cylinder action. -/
noncomputable section
namespace YangMills.Construction.NormalFamilies.OpenCylinder
open MeasureTheory
section Cubes
open InfiniteLattice Matrices.ComplexMatrix2

theorem shift_pres (h : GaugeFieldsAreLinkFamilies (a:=1) one_pos) (v : Site) :
    MeasurePreserving (shift v).pullbackField (gaugeFieldHaarMeasure one_pos)
      (gaugeFieldHaarMeasure one_pos) := pullback_pres h (shift v) (shift (-v)) fun b => by
  change (b.translate v).translate (-v) = b; exact Link.ext (by simp [Link.translate]) (by simp [Link.translate])

variable (P : NormalLevelPair 1)
def strict (e : Link 1) := P.level < P.normal ⬝ᵥ (e.initial:AmbientSpace) ∧
    P.level < P.normal ⬝ᵥ (e.terminal:AmbientSpace)

theorem join_strict {e : Link 1} (he : strict P e) (u : Half) : join P u e = gaugeFieldOfPositive one_pos u.2.1 e := by
  rw [join_plus P ⟨he.1.le,he.2.le⟩,if_neg (fun hh => he.1.not_ge ((plus_turn P e).mp hh).1)]

theorem separated (hf : GaugeFieldsAreLinkFamilies (a:=1) one_pos) {f : Field → ℝ} (hc : Continuous f)
    (hr : ∀ U V : Field, (∀ e, strict P e → U e = V e) → f U = f V) :
    (∫ U, Real.exp (f (P.reflectSymmetry.pullbackField U) + f U) ∂gaugeFieldHaarMeasure one_pos) =
       (∫ U, Real.exp (f U) ∂gaugeFieldHaarMeasure one_pos)^2 := by
  let g := fun x : Raw => Real.exp (f (gaugeFieldOfPositive one_pos x))
  have hi : Continuous (fun U : Field => Real.exp (f (P.reflectSymmetry.pullbackField U)+f U)) :=
    ((hc.comp (LatticeSymmetry.continuous_pullbackField _)).add hc).rexp
  have he (u : Half) : Real.exp (f (P.reflectSymmetry.pullbackField (join P u)) + f (join P u)) =
      g u.2.1 * g u.2.2 := by
    have he₁ := hr (join P u) (gaugeFieldOfPositive one_pos u.2.1) (fun _ he => join_strict _ he u)
    have he₂ := hr (P.reflectSymmetry.pullbackField (join P u)) (gaugeFieldOfPositive one_pos u.2.2)
      (fun _ he => (join_mirror P ⟨he.1.le,he.2.le⟩ u).trans (join_strict _ he (swap u)))
    rw [he₁,he₂,Real.exp_add,mul_comm]
  conv_lhs => rw [← join_map P hf,integral_map (join_cont P hf).measurable.aemeasurable
    hi.aestronglyMeasurable]
  conv_rhs => rw [gaugeFieldHaarMeasure,integral_map (ext_cont hf).measurable.aemeasurable
    hc.rexp.aestronglyMeasurable,sq]
  simp_rw [he]; rw [cubeLaw, integral_fun_snd (fun p : Raw × Raw => g p.1 * g p.2), probReal_univ, one_smul]
  exact integral_prod_mul g g
end Cubes

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- In the law of the doubled right half, replacing one half of length b
by a half of length a multiplies the weight by exp(R_a − R_b). Subtract its mean
before applying reflection positivity, so the cross term is the difference of
the two means of F. -/
theorem cut_of_centered {θ : X → X} (hθ : Continuous θ) (hinv : Function.Involutive θ)
    (hm : MeasurePreserving θ μ μ) {T : ℤ → X → ℝ} (hT : ∀ i, Continuous (T i))
    (hz : ∀ i j k : ℕ, i+j = 2*k → (∫ x, Real.exp (jointLog T θ i j x) ∂μ) = Z μ T k)
    {a b m : ℕ} (hab : a+b = 2*m) {F : X → ℝ} (hF : Continuous F) {M : ℝ} (hf : ∀ x, |F x| ≤ M) (hp : ∀ u : ℝ,
      let v := fun x => u*(Z μ T b * Real.exp (right T a x - right T b x) - Z μ T m) + F x
      0 ≤ ∫ x, v (θ x) * v x * Real.exp (jointLog T θ b b x) ∂μ) :
    Cut (Z μ T) a b m M (tilt μ (jointLog T θ a b) F) (tilt μ (jointLog T θ b b) F) := by
  let z := Z μ T
  let w (i j : ℕ) := fun x => Real.exp (jointLog T θ i j x)
  have hc (i) : Continuous (right T i) := cont_strip hT _ _
  have hw i j : Continuous (w i j) := (((hc i).comp hθ).add (hc j)).rexp
  have ie {f : X → ℝ} (h : Continuous f) : Integrable f μ := integrable_compact h
  have eval {i j k} (h : i+j = 2*k) : (∫ x, F x * w i j x ∂μ) = z k * tilt μ (jointLog T θ i j) F := by
    rw [tilt,hz i j k h,mul_div_cancel₀ _ (Z_pos hT k).ne']
  let d := z m * (tilt μ (jointLog T θ a b) F - tilt μ (jointLog T θ b b) F)
  have quad (u : ℝ) : 0 ≤ (z a * z b - z m^2)*(u*u) + (2*d)*u + M^2 := by
    let r x := Real.exp (right T a x - right T b x); let v x := u*(z b * r x - z m) + F x
    let f x := (u*z b)^2 * w a a x + ((u*z m)^2 + M^2) * w b b x
    let g x := u*z b * (F x*w a b x) - (u^2*z b*z m) * w a b x - u*z m * (F x*w b b x)
    have hv : Continuous v := (continuous_const.mul
      ((continuous_const.mul ((hc a).sub (hc b)).rexp).sub continuous_const)).add hF
    have h₁ := (ie (hw a a)).const_mul ((u*z b)^2)
    have h₂ := (ie (hw b b)).const_mul ((u*z m)^2+M^2)
    have h₃ := (ie (hF.mul (hw a b))).const_mul (u*z b)
    have h₄ := (ie (hw a b)).const_mul (u^2*z b*z m)
    have h₅ := (ie (hF.mul (hw b b))).const_mul (u*z m); have hg : Integrable g μ := (h₃.sub h₄).sub h₅
    have hgθ : Integrable (fun x => g (θ x)) μ := hm.integrable_comp_of_integrable hg
    have he := hm.integral_comp (MeasurableEquiv.ofInvolutive _ hinv hm.measurable).measurableEmbedding g
    have hbound (x) : v (θ x)*v x*w b b x ≤ f x + g x + g (θ x) := by
      have hprod : F (θ x)*F x ≤ M*M := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (hf _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hf x)))
      have hswap (i j) : w i j (θ x) = w j i x := by simp only [w,jointLog,hinv x,add_comm]
      have hR (y : X) (i) : w i a y = r y*w i b y := by
        unfold w r jointLog; rw [← Real.exp_add]
        congr 1; ring
      have hL : w a b x = r (θ x)*w b b x := by rw [← hswap b a,hR (θ x),hswap]
      simp only [v,f,g,hswap,hR x,hL]
      linarith only [mul_le_mul_of_nonneg_right hprod (show 0 ≤ w b b x from (Real.exp_pos _).le)]
    have hi : Integrable f μ := h₁.add h₂
    have h : 0 ≤ ∫ x, f x + g x + g (θ x) ∂μ :=
      (hp u).trans (integral_mono (ie (((hv.comp hθ).mul hv).mul (hw b b))) ((hi.add hg).add hgθ) hbound)
    erw [integral_add (hi.add hg) hgθ, he, integral_add hi hg] at h; unfold f g at h
    erw [integral_add h₁ h₂,integral_sub (h₃.sub h₄) h₅,integral_sub h₃ h₄] at h
    simp only [Pi.mul_apply,integral_const_mul,eval hab,eval (i:=b) (j:=b) (k:=b) (by omega)] at h
    unfold w at h; rw [hz a a a (by omega),hz b b b (by omega),hz a b m hab] at h
    apply nonneg_of_mul_nonneg_right _ (show 0 < z b from Z_pos hT b); unfold d z
    unfold z at h; linarith only [h]
  have hd : (2*d)^2 ≤ 4*(z a*z b - z m^2)*M^2 := sub_nonpos.mp (discrim_le_zero quad)
  refine ⟨hab,show d^2 ≤ (z a*z b - z m^2)*M^2 by linarith⟩

end

open InfiniteLattice
section

def gate (Q : Finset Face) (β : ℝ) (U : Field) := -β * ∑ p ∈ Q, faceEnergy U p
def oneSided (P : NormalLevelPair 1) (f : Field → ℝ) := ∀ U V : Field, (∀ e,plus P e → U e = V e) → f U = f V

theorem gate_cont (Q : Finset Face) (β : ℝ) : Continuous (gate Q β) :=
  continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_faceEnergy p)



variable (L : MirrorLadder)
def travel (k : ℤ) := (shift (k • d L)).pullbackField

theorem shift_sum (v w : Site) (U : Field) :
    (shift v).pullbackField ((shift w).pullbackField U) = (shift (v+w)).pullbackField U := by
  rw [add_comm v w,shift_pullbackField_add]

theorem parallel_commute (r : LatticeSymmetry 1) (c : ℝ) (hr : r.toFun = reflectAcross L.normal c)
    {v : Site} (hv : v ∈ parallel L) (U : Field) :
    (shift v).pullbackField (r.pullbackField U) = r.pullbackField ((shift v).pullbackField U) := by
  have h := mirror_step L r c hr hv 0; simp only [zero_smul,neg_zero,add_zero] at h
  exact congrArg (fun a : LatticeSymmetry 1 => a.pullbackField U) h

theorem commute {v : Site} (hv : v ∈ parallel L) (U : Field) :
    (shift v).pullbackField (L.upperWallOfSlabZero.reflectSymmetry.pullbackField U) =
    L.upperWallOfSlabZero.reflectSymmetry.pullbackField ((shift v).pullbackField U) := parallel_commute L _ _ rfl hv U

theorem step_turn (i : ℤ) (U : Field) : travel L i (L.firstRung.reflectSymmetry.pullbackField U) =
      L.upperWallOfSlabZero.reflectSymmetry.pullbackField (travel L (-i-1) U) := by
  have h := mirror_step L L.firstRung.reflectSymmetry _ rfl (zero_mem _) i; simp only [zero_add] at h
  have he : (shift ((-i : ℤ) • d L)).comp L.firstRung.reflectSymmetry =
      (shift ((-i-1) • d L)).comp L.upperWallOfSlabZero.reflectSymmetry := by
    refine ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext (funext fun x => ?_)
    change reflectAcross L.normal L.offset x + (↑((-i:ℤ) • d L) : AmbientSpace) =
      reflectAcross L.normal (L.offset + L.spacing) x + (↑((-i-1) • d L) : AmbientSpace)
    rw [sub_smul, one_smul, AddSubgroup.coe_sub]
    change _ = _ + ((↑((-i:ℤ) • d L) : AmbientSpace) - (2 * (L.spacing:ℝ)) • dualVector L.normal)
    unfold reflectAcross; module
  exact congrArg (fun r : LatticeSymmetry 1 => r.pullbackField U) (h.trans he)

def part (P : Finset Face) (A : L.SlabZeroGenerator) (n : ℕ) (β t : ℝ) (U : Field) :=
  t * source (ball L n) A.toFun U - β/2 * terms (ball L n) P U

def profile (P : Finset Face) (A : L.SlabZeroGenerator) (n : ℕ) (β t : ℝ) (i : ℤ) (U : Field) := part L P A n β t
    (travel L i U) + part L P A n β t (L.upperWallOfSlabZero.reflectSymmetry.pullbackField (travel L i U))

variable (P : Finset Face) (A : L.SlabZeroGenerator) (n : ℕ) (β t : ℝ)

theorem profile_turn (i : ℤ) (U : Field) :
    profile L P A n β t i (L.firstRung.reflectSymmetry.pullbackField U) = profile L P A n β t (-i-1) U := by
  rw [profile,profile,step_turn,turn_pullback_involutive L.upperWallOfSlabZero _,add_comm]

theorem profile_shift (i k : ℤ) (U : Field) : profile L P A n β t i (travel L k U) = profile L P A n β t (i+k) U := by
  unfold profile travel; rw [shift_sum,add_smul]

def reflection (P : Finset Face) := P.image L.upperWallOfSlabZero.reflectSymmetry.plaquetteMap

theorem part_turn (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (U : Field) :
    part L P A n β t (L.upperWallOfSlabZero.reflectSymmetry.pullbackField U) =
      t * source (ball L n) A.reflected U - β/2 * terms (ball L n) (reflection L P) U := by
  let r := L.upperWallOfSlabZero.reflectSymmetry
  unfold part source terms; refine congrArg₂ (· - ·) (congrArg (t * ·) ?_) (congrArg (β/2 * ·) ?_)
  · exact Finset.sum_congr rfl fun v hv => congrArg (fun V => (A.toFun V).re) (commute L ((mem_ball L).mp hv).1 U)
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [reflection,Finset.sum_image (ht r).2.1.1.injOn]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [move_energy ht,move_energy ht,commute L ((mem_ball L).mp hv).1]; exact congrFun ((ht r).2.2.2.1 p) _

theorem source_travel (m : ℕ) (F : Field → ℂ) (U : Field) :
    ∑ i ∈ interval m, source (ball L n) F (travel L i U) = source (roots L n m) F U := by
  unfold source travel; rw [roots_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by rw [shift_sum]

theorem profile_sum (ht : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes 1) (m : ℕ) (U : Field) :
    ∑ i ∈ interval m, profile L P A n β t i U = stack β t (roots L n m) P (reflection L P)
        (source (roots L n m) (A.toFun + A.reflected)) U := by
  simp only [profile,part_turn L P A n β t ht]
  simp only [part,Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, source_travel]
  simp only [stack, source, Pi.add_apply, Complex.add_re, Finset.sum_add_distrib,
    terms, move_energy ht, travel, shift_sum, roots_sum]
  rw [Finset.sum_comm (s := interval m), Finset.sum_comm (s := interval m)]; ring

end


variable (L : MirrorLadder) {P : Finset Face}

theorem shifted_layers (hP : ∀ p ∈ P, Layer L p) (n : ℕ) : ∀ p ∈ tiles (ball L n) P, Layer L p := by
  intro p hp; obtain ⟨⟨g,q⟩,hgq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hg,hq⟩ := Finset.mem_product.mp hgq; obtain ⟨⟨x,hx,ht⟩,he⟩ := hP q hq
  have hh : height L g = 0 := ((mem_ball L).mp hg).1.2
  change Layer L (move g q); rw [Layer,move_corners]
  exact ⟨⟨x+g,⟨x,hx,rfl⟩,by rw [h_add,hh,add_zero]; exact ht⟩,
    fun y hy => by obtain ⟨z,hz,rfl⟩ := hy; rw [h_add,hh,add_zero]; exact he z hz⟩

theorem layers_low (hc : LinksAndCutPlaquettesAtLevel) {p : Face} (hp : Layer L p)
    {y : Site} (hy : y ∈ p.cornerSet) : L.offset - 2 * L.spacing < height L y := by
  have hs : (2:ℝ) ≤ L.spacing := by exact_mod_cast L.two_le_spacing
  have h (x : Site) (i : Fin 4) : |height L (x+axisStep 1 i) - height L x| ≤ 1 := by
    change |linearHeight L.firstRung.normal (x + axisStep 1 i : LatticePoint 1) - linearHeight L.firstRung.normal x| ≤ 1
    rw [(hc L.firstRung).1 x i]
    rcases Properties.apply_cases L.firstRung.normal_mem i with h | h | h <;> simp [h]
  obtain ⟨x,hx,hx'⟩ := hp.1
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h p.corner p.lowAxis)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h p.corner p.highAxis)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (h (p.corner+axisStep 1 p.lowAxis) p.highAxis)
  simp only [ElementaryPlaquette.cornerSet,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> linarith

noncomputable def cutFaces (P : Finset Face) (n : ℕ) := (tiles (ball L n) P).filter fun p => IsCutBy p L.normal L.offset

theorem cutFaces_cut (n : ℕ) : ∀ p ∈ cutFaces L P n, IsCutBy p L.firstRung.normal L.firstRung.level :=
  fun _ hp => (Finset.mem_filter.mp hp).2


variable (A : L.SlabZeroGenerator) (n : ℕ) (β t : ℝ)

theorem term_tiles (hr : Reps L.normalSublattice P) (U : Field) :
    terms (ball L n) P U = ∑ p ∈ tiles (ball L n) P, faceEnergy U p :=
  (hr.sum (B := ball L n) (fun v hv =>
    (period L _).mpr ⟨v, ((mem_ball L).mp hv).1, 0, by simp⟩) (faceEnergy U)).symm

theorem source_band (hl : LocalFunctionProperties 1) {U V : Field} (he : ∀ e : Link 1, height L e.initial ∈
    Set.Icc L.offset (L.offset+L.spacing) → height L e.terminal ∈ Set.Icc L.offset (L.offset+L.spacing) → U e = V e) :
    source (ball L n) A.toFun U = source (ball L n) A.toFun V := by
  have ha := (hl.2.2.2.2.2.2.2 A.toFun A.mem_continuousLocal.1 A.mem_continuousLocal.2.1).1
  refine Finset.sum_congr rfl fun v hv => congrArg Complex.re (ha _ _ (fun e he' => ?_))
  have hh : height L v = 0 := ((mem_ball L).mp hv).1.2
  have aux (x : Site) (hx : (x:AmbientSpace) ∈ L.slab 0) : height L (x+v) ∈ Set.Icc L.offset (L.offset+L.spacing) := by
    rw [h_add,hh,add_zero]; simpa [MirrorLadder.slab,height] using hx
  exact he (e.translate v) (aux e.initial (A.supportLiesIn e he').1) (aux e.terminal (A.supportLiesIn e he').2)


theorem profile_cont (i : ℤ) : Continuous (profile L P A n β t i) := by
  have hh : Continuous (part L P A n β t) := by
    refine (continuous_const.mul (continuous_finsetSum _ fun v _ =>
      Complex.continuous_re.comp (A.mem_continuousLocal.2.2.comp (shift v).continuous_pullbackField))).sub ?_
    exact continuous_const.mul (continuous_finsetSum _ fun v _ =>
      continuous_finsetSum _ fun p _ => continuous_faceEnergy (move v p))
  have hi : Continuous (travel L i) := LatticeSymmetry.continuous_pullbackField _
  exact (hh.comp hi).add (hh.comp ((LatticeSymmetry.continuous_pullbackField _).comp hi))

variable (hl : LocalFunctionProperties 1) (h : PlaquetteProperties 1)
    (hc : LinksAndCutPlaquettesAtLevel) (hr : Reps L.normalSublattice P) (hP : ∀ p ∈ P, Layer L p)
include hl h hc hr hP

theorem part_band {U V : Field} (he : ∀ e : Link 1, height L e.initial ∈ Set.Ioc (L.offset-2*L.spacing)
    (L.offset+2*L.spacing) → height L e.terminal ∈ Set.Ioc (L.offset-2*L.spacing) (L.offset+2*L.spacing) →
    U e = V e) : part L P A n β t U = part L P A n β t V := by
  have imp {z : ℝ} (hz : z ∈ Set.Icc L.offset (L.offset+L.spacing)) :
      z ∈ Set.Ioc (L.offset-2*L.spacing) (L.offset+2*L.spacing) :=
    ⟨by linarith [hstep L,hz.1],by linarith [hstep L,hz.2]⟩
  rw [part,part,source_band L A n hl (fun b h₁ h₂ => he b (imp h₁) (imp h₂)), term_tiles L n hr,term_tiles L n hr]
  refine congrArg (fun r : ℝ => t * source (ball L n) A.toFun V - β/2 * r) ?_
  refine Finset.sum_congr rfl fun p hp => Complex.ofReal_inj.mp ((h.2.2.2.2.1 p).2 U V (fun b hb => ?_))
  obtain ⟨-,hi,hj⟩ := (h.2.2.1 p b).mp hb; have hg := shifted_layers L hP n p hp
  exact he b ⟨layers_low L hc hg hi,hg.2 _ hi⟩ ⟨layers_low L hc hg hj,hg.2 _ hj⟩

theorem part_reflected : oneSided L.firstRung (fun U => part L P A n β t
      (L.upperWallOfSlabZero.reflectSymmetry.pullbackField U)) := by
  intro U V he; apply part_band L A n β t hl h hc hr hP
  intro e hi hj; apply he
  have aux (x : Site) (hx : height L x ≤ L.offset+2*L.spacing) :
      L.offset ≤ height L (L.upperWallOfSlabZero.reflectSymmetry.pointMap x) := by
    have hh : height L (L.upperWallOfSlabZero.reflectSymmetry.pointMap x) =
        2*(L.offset+L.spacing)-height L x := turn_height L.upperWallOfSlabZero x
    linarith
  exact ⟨aux _ hi.2,aux _ hj.2⟩

omit hc in
theorem part_plus : oneSided L.firstRung (fun U => part L P A n β t U - gate (cutFaces L P n) β U / 2) := by
  intro U V he; have hs := source_band L A n hl (U:=U) (V:=V) fun b h₁ h₂ => he b ⟨h₁.1,h₂.1⟩
  have hsub : cutFaces L P n ⊆ tiles (ball L n) P := Finset.filter_subset _ _
  have hh : terms (ball L n) P U - (∑ p ∈ cutFaces L P n,faceEnergy U p) =
      terms (ball L n) P V - (∑ p ∈ cutFaces L P n,faceEnergy V p) := by
    rw [term_tiles L n hr,term_tiles L n hr, ← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_sdiff_eq_sub hsub]
    refine Finset.sum_congr rfl fun p hp => Complex.ofReal_inj.mp ((h.2.2.2.2.1 p).2 U V (fun e hE => ?_))
    obtain ⟨hp,hc⟩ := Finset.mem_sdiff.mp hp
    have h₁ := (layer_split L h (shifted_layers L hP n p hp)).resolve_left
      (fun hcut => hc (Finset.mem_filter.mpr ⟨hp,hcut⟩))
    have h₂ := (h₁ hE).2 e (Set.mem_singleton _)
    rw [closedHalfSpace_one] at h₂; exact he e h₂
  dsimp only [part,gate]; rw [hs]; linear_combination (-β/2) * hh

theorem profile_zero : oneSided L.firstRung (fun U => profile L P A n β t 0 U - gate (cutFaces L P n) β U / 2) := by
  intro U V he; simp only [profile, travel, zero_smul, shift_zero_pullbackField]
  linarith [part_plus L A n β t hl h hr hP U V he, part_reflected L A n β t hl h hc hr hP U V he]

theorem tail_strict (m : ℕ) (U V : Field) (he : ∀ e, strict L.firstRung e → U e = V e) :
    right (profile L P A n β t) m U - profile L P A n β t 0 U =
      right (profile L P A n β t) m V - profile L P A n β t 0 V := by
  have h0 : (0:ℤ) ∈ Finset.Ico (0:ℤ) ((m:ℤ)+1) := Finset.mem_Ico.mpr (by omega)
  unfold right strip; rw [← Finset.sum_erase_eq_sub h0,← Finset.sum_erase_eq_sub h0]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have hi : 1 ≤ i := by simp only [Finset.mem_erase, Finset.mem_Ico] at hi'; omega
  have aux (x : Site) (hx : L.offset-2*L.spacing < height L x) : L.offset < height L (x+i • d L) := by
    rw [h_add,h_smul]; linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (1:ℝ) ≤ i) (hstep L).le]
  have he' (e : Link 1) (hi : L.offset-2*L.spacing < height L e.initial) (hj : L.offset-2*L.spacing <
    height L e.terminal) : travel L i U e = travel L i V e := he (e.translate (i • d L)) ⟨aux _ hi,aux _ hj⟩
  have hp : L.offset-2*L.spacing < L.offset := by linarith [hstep L]
  exact congrArg₂ (· + ·) (part_band L A n β t hl h hc hr hP (fun e hi hj => he' e hi.1 hj.1))
    (part_reflected L A n β t hl h hc hr hP _ _ (fun e he => he' e (hp.trans_le he.1) (hp.trans_le he.2)))

theorem right_plus (m : ℕ) :
    oneSided L.firstRung (fun U =>
      right (profile L P A n β t) m U - gate (cutFaces L P n) β U / 2) := by
  intro U V he; have ha := tail_strict L A n β t hl h hc hr hP m U V (fun e he' => he e ⟨he'.1.le,he'.2.le⟩)
  linarith [profile_zero L A n β t hl h hc hr hP U V he]
end YangMills.Construction.NormalFamilies.OpenCylinder
end
