import Solution.Continuum.ReflectionPositivity.PhysicalPeriodization
noncomputable section  section  open MeasureTheory  section  open scoped Classical ComplexOrder ComplexConjugate Classical  namespace YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  section  section  open Construction.NormalFamilies  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
/-- Two independent group elements per link, one for each endpoint. -/ abbrev Half := Token → S.D.G
def base : Measure (Half S) := Measure.haarMeasure ⊤
instance : (base S).IsHaarMeasure := by unfold base; infer_instance
instance : IsProbabilityMeasure (base S) := by constructor; have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Half S))); rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
def reflect : C(Half S,Half S) := ⟨fun U a => U (P.mirror a),continuous_pi fun _ => continuous_apply _⟩
theorem reflect_twice (U) : P.reflect S (P.reflect S U) = U := funext fun a => congrArg U (P.mirror_twice a)
theorem reflect_preserving : MeasurePreserving (P.reflect S) (base S) (base S) := by let f : Half S →* Half S := ⟨⟨P.reflect S,rfl⟩,fun _ _ => rfl⟩; exact MonoidHom.measurePreserving (f := f) (P.reflect S).continuous (fun U => ⟨P.reflect S U,P.reflect_twice S U⟩) (by simp)
def Reads {Y : Type} (f : Half S → Y) := ∀ U V, (∀ a, P.Upper a → U a = V a) → f U = f V
private def fill (T : Half S × Half S × Half S) (a : Token) := if P.Upper a then if P.Upper (P.mirror a) then T.1 a else T.2.1 a else T.2.2 (P.mirror a)
private def fillHom : (Half S × Half S × Half S) →* Half S where
  toFun := P.fill S
  map_one' := by funext a; unfold fill; split_ifs <;> rfl
  map_mul' U V := by funext a; simp only [fill,Pi.mul_apply]; split_ifs <;> rfl
private theorem fill_cont : Continuous (P.fillHom S) := show Continuous (P.fill S) by refine continuous_pi fun a => ?_; unfold fill; split_ifs <;> fun_prop
private theorem fill_onto : Function.Surjective (P.fillHom S) := by intro U; exact ⟨(U,U,P.reflect S U),funext fun a => by change P.fill S (U,U,P.reflect S U) a = U a; simp [fill,reflect,P.mirror_twice]⟩
private theorem fill_exchange (Z U V : Half S) (a : Token) (ha : P.Upper a) : P.reflect S (P.fill S (Z,U,V)) a = P.fill S (Z,V,V) a := show P.fill S (Z,U,V) (P.mirror a) = _ by open Classical in exact if hm : P.Upper (P.mirror a) then (by simp [fill,P.shared_fixed a ha hm,ha]) else (by simp [fill,hm,ha,P.mirror_twice])
private theorem integral_fill (μ : Measure (Half S)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (H : Half S → ℂ) (hH : Integrable H μ) : (∫ U, H U ∂μ) = ∫ Z, ∫ U, ∫ V, H (P.fill S (Z,U,V)) ∂μ ∂μ ∂μ := by let : MeasurableMul (Half S × Half S) := ⟨fun V => (measurable_fst.const_mul V.1).prodMk (measurable_snd.const_mul V.2), fun V => (measurable_fst.mul_const V.1).prodMk (measurable_snd.mul_const V.2)⟩; let : (μ.prod μ).IsHaarMeasure := Measure.prod.instIsHaarMeasure μ μ; let : (μ.prod (μ.prod μ)).IsHaarMeasure := Measure.prod.instIsHaarMeasure μ (μ.prod μ); have hp : MeasurePreserving (P.fillHom S) (μ.prod (μ.prod μ)) μ := MonoidHom.measurePreserving (P.fill_cont S) (P.fill_onto S) (by simp); obtain ⟨hi, hm⟩ := (show Integrable (fun p => H (P.fillHom S p)) (μ.prod (μ.prod μ)) from hp.integrable_comp_of_integrable hH), hH.aestronglyMeasurable; rw [← hp.map_eq] at hm; rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm,hp.map_eq]; rw [integral_prod _ hi]; refine integral_congr_ae ?_; filter_upwards [hi.prod_right_ae] with z hz using integral_prod _ hz
theorem positive_pair (F : Half S → ℂ) (hF : P.Reads S F) (hi : Integrable (fun U => F U * conj (F (P.reflect S U))) (base S)) : 0 ≤ ∫ U, F U * conj (F (P.reflect S U)) ∂base S := by
  let f := fun Z U => F (P.fill S (Z,U,U))
  rw [P.integral_fill S (base S) _ hi]; simp_rw [(fun Z U V => show F (P.fill S (Z,U,V)) * conj (F (P.reflect S (P.fill S (Z,U,V)))) = f Z U * conj (f Z V) from
    congrArg₂ (· * ·) (hF _ _ fun a ha => by simp [fill,ha])
      (congrArg _ (hF _ _ (P.fill_exchange S Z U V)))),integral_const_mul,integral_conj,integral_mul_const]
  exact integral_nonneg fun _ => by rw [mul_comm,Complex.conj_mul',← Complex.ofReal_pow]; exact Complex.zero_le_real.mpr (sq_nonneg _)
theorem positive_base : OpenCylinder.PositiveAt (P.reflect S) (fun F => P.Reads S F) (continuousExpectation (base S)) 1 := by intro F hF; rw [one_mul]; exact P.positive_pair S F hF ((OpenCylinder.sqPair (P.reflect S) F).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
/-- A positive link is the outgoing half at its tail, times the inverse of the incoming half at its head. The auxiliary variables off the torus are deliberately unused. -/ def cover : C(Half S,Samples S) := ⟨fun U x k => if x ∈ P.box then U (x,k,false) * (U (P.cut (next x k),k,true))⁻¹ else U (x,k,false), continuous_pi fun x => continuous_pi fun k => by split <;> fun_prop⟩
private def embed (V : Samples S) : Half S := fun t => if t.2.2 then 1 else V t.1 t.2.1
theorem cover_surjective : Function.Surjective (P.cover S) := @fun V => ⟨embed S V,by funext x k; simp [cover,embed]⟩
private theorem cover_left (V : Samples S) (U : Half S) : P.cover S (embed S V * U) = V * P.cover S U := by funext x k; by_cases hx : x ∈ P.box <;> simp [cover,embed,hx,mul_assoc]
private theorem unique (ν : Measure (Samples S)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] : ν = ambient S := by let : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩; let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν; exact ((Measure.haarMeasure_eq_iff ⊤ ν).mpr (by simp)).symm
theorem cover_preserving : MeasurePreserving (P.cover S) (base S) (ambient S) := by
  have hm := (P.cover S).continuous.measurable; let : IsProbabilityMeasure ((base S).map (P.cover S)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : ((base S).map (P.cover S)).IsMulLeftInvariant := ⟨fun V => by
    rw [Measure.map_map (measurable_const_mul V) hm]
    rw [(show ((V * ·) ∘ P.cover S) = (P.cover S ∘ (embed S V * ·)) from funext fun U => (P.cover_left S V U).symm),← Measure.map_map hm (measurable_const_mul _),map_mul_left_eq_self]⟩
  exact ⟨hm,unique S _⟩
abbrev field := fun (U : Samples S) (x : Sites) => U (P.cut x)
abbrev log (β : ℝ) : C(Samples S,ℝ) := ⟨fun U => -β * bulk S P.box (P.field S U), continuous_const.mul ((bulk_cont S _).comp (continuous_pi fun x => continuous_apply (P.cut x)))⟩
def start (x : Sites) (k : Fin 4) : C(Half S,S.D.G) := ⟨fun U => U (P.cut x,k,false),continuous_apply _⟩
def finish (x : Sites) (k : Fin 4) : C(Half S,S.D.G) := ⟨fun U => U (P.cut x,k,true),continuous_apply _⟩
def link (x : Sites) (k : Fin 4) : C(Half S,S.D.G) := P.start S x k * (P.finish S (next x k) k)⁻¹
theorem cover_link (U x k) : P.field S (P.cover S U) x k = P.link S x k U := show P.cover S U (P.cut x) k = _ by simp only [cover,ContinuousMap.coe_mk,P.site_mem,ite_true,(show P.cut (next (P.cut x) k) = P.cut (next x k) from P.cut_add x _)]; rfl
theorem start_flip (x k) (h : P.rev k) (U) : P.start S x k (P.reflect S U) = P.finish S (P.point x) (P.dir k) U := by simp [start,finish,reflect,mirror,P.site_mem,P.point_cut,orient,h]
theorem start_keep (x k) (h : ¬P.rev k) (U) : P.start S x k (P.reflect S U) = P.start S (P.point x) (P.dir k) U := by simp [start,reflect,mirror,P.site_mem,P.point_cut,orient,h]
theorem finish_flip (x k) (h : P.rev k) (U) : P.finish S x k (P.reflect S U) = P.start S (P.point x) (P.dir k) U := by simp [start,finish,reflect,mirror,P.site_mem,P.point_cut,orient,h]
theorem finish_keep (x k) (h : ¬P.rev k) (U) : P.finish S x k (P.reflect S U) = P.finish S (P.point x) (P.dir k) U := by simp [finish,reflect,mirror,P.site_mem,P.point_cut,orient,h]
theorem link_flip (x k) (h : P.rev k) (U) : P.link S x k (P.reflect S U) = (P.link S (P.point x - e (P.dir k)) (P.dir k) U)⁻¹ := by
  change P.start S x k _ * (P.finish S (next x k) k _)⁻¹ = (P.start S _ _ _ * (P.finish S _ _ _)⁻¹)⁻¹
  rw [P.start_flip S x k h,P.finish_flip S _ k h,P.point_rev _ k h,mul_inv_rev,inv_inv, show next (P.point x - e (P.dir k)) (P.dir k) = P.point x from sub_add_cancel _ _]
theorem link_keep (x k) (h : ¬P.rev k) (U) : P.link S x k (P.reflect S U) = P.link S (P.point x) (P.dir k) U := by change P.start S x k _ * (P.finish S (next x k) k _)⁻¹ = _; rw [P.start_keep S x k h,P.finish_keep S _ k h,P.point_fwd _ k h]; rfl
theorem link_cut (x k U) : P.link S (P.cut x) k U = P.link S x k U := by rw [← P.cover_link S,← P.cover_link S]; exact congrArg (fun z => P.cover S U z k) (P.cut_twice x)
end  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
/-- The signed action on positive links of the tile. -/ def act : C(Samples S,Samples S) := ⟨fun U x k => if x ∈ P.box then
    if P.rev k then (U (P.cut (P.point x - e (P.dir k))) (P.dir k))⁻¹
    else U (P.cut (P.point x)) (P.dir k)
  else U x k,continuous_pi fun _ => continuous_pi fun _ => by split_ifs <;> fun_prop⟩
theorem cover_reflect (U) : P.act S (P.cover S U) = P.cover S (P.reflect S U) := by
  funext x k
  open Classical in refine if hx : x ∈ P.box then ?_ else (by simp [act,cover,hx,reflect,mirror])
  · have hl {V y j} : P.cover S V (P.cut y) j = P.link S y j V := P.cover_link S V y j; have he {V} : P.cover S V x k = P.link S x k V := (by simpa only [P.site_fix hx] using hl (V := V) (y := x) (j := k)); rw [he]; by_cases h : P.rev k
    · simp only [act,ContinuousMap.coe_mk,hx,ite_true,h,hl,P.link_flip S x k h]
    simp only [act,ContinuousMap.coe_mk,hx,ite_true,h,ite_false,hl,P.link_keep S x k h]
theorem act_twice (U) : P.act S (P.act S U) = U := by obtain ⟨V,rfl⟩ := P.cover_surjective S U; rw [P.cover_reflect,P.cover_reflect,P.reflect_twice]
theorem act_preserving : MeasurePreserving (P.act S) (ambient S) (ambient S) := by
  obtain ⟨hm, hp, hr⟩ := (P.act S).continuous.measurable, P.cover_preserving S, P.reflect_preserving S
  exact ⟨hm,by rw [← hp.map_eq,Measure.map_map hm hp.measurable, show (P.act S ∘ P.cover S) = P.cover S ∘ P.reflect S from funext (P.cover_reflect S), ← Measure.map_map hp.measurable hr.measurable,hr.map_eq]⟩
theorem act_tile (U x k) : P.field S (P.act S U) x k = if P.rev k then (P.field S U (P.point x - e (P.dir k)) (P.dir k))⁻¹
    else P.field S U (P.point x) (P.dir k) := by
  obtain ⟨V,rfl⟩ := P.cover_surjective S U; rw [P.cover_reflect,P.cover_link,P.cover_link,P.cover_link]
  split; · { exact P.link_flip S x k ‹_› V }; · { exact P.link_keep S x k ‹_› V }
theorem agree_link {U V : Half S} (h : ∀ a, P.Upper a → U a = V a) (x k) (hx : P.Zone (P.rank x)) (hy : P.Zone (P.rank (next x k))) : P.link S x k U = P.link S x k V := by have ha := h (P.cut x,k,false) ((P.upper_cut x k false).mpr ⟨hx,fun _ => hy⟩); exact congrArg₂ (fun g v : S.D.G => g * v⁻¹) ha (h (P.cut (next x k),k,true) ((P.upper_cut (next x k) k true).mpr ⟨hy,fun _ => by simpa [other,next,e] using hx⟩))
def Local {Y : Type} (F : Samples S → Y) : Prop := ∀ U V, (∀ x k, P.Zone (P.rank x) → P.Zone (P.rank (next x k)) → U (P.cut x) k = V (P.cut x) k) → F U = F V
theorem reads_cover {Y : Type} {F : Samples S → Y} (h : P.Local S F) : P.Reads S (F ∘ P.cover S) := by intro U V e; exact h _ _ fun x k hx hy => (P.cover_link S U x k).trans ((P.agree_link S e x k hx hy).trans (P.cover_link S V x k).symm)
end  section  section  open Construction.NormalFamilies Construction.ReflectionPositivity.CrossingWeight  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
def tr (g : S.D.G) := S.model.normalizedRealTrace g
theorem tr_inv (g : S.D.G) : tr S g⁻¹ = tr S g := S.trace_inv g
theorem tr_cyclic (g k : S.D.G) : tr S (g*k) = tr S (k*g) := S.trace_cyclic _ _
/-- A plaquette either lies in one half or factors into a path in the positive half followed by the inverse of its reflection. -/ def Factors (f : Half S → ℝ) := P.Reads S f ∨ P.Reads S (f ∘ P.reflect S) ∨ ∃ g : C(Half S,S.D.G), P.Reads S g ∧ ∀ U, f U = 1 - tr S (g U * (g (P.reflect S U))⁻¹)
def weight (f : Half S → ℝ) (h : Continuous f) : C(Half S,ℂ) := ⟨fun U => (Real.exp (f U) : ℂ),Complex.continuous_ofReal.comp h.rexp⟩
def Positive (H : C(Half S,ℂ)) (L : C(Half S,ℂ) →L[ℂ] ℂ := continuousExpectation (base S)) := OpenCylinder.PositiveAt (P.reflect S) (fun F => P.Reads S F) L H
variable {P S} {H : C(Half S,ℂ)} {L : C(Half S,ℂ) →L[ℂ] ℂ}
private theorem Positive.pair (h : P.Positive S H L) (g : C(Half S,ℂ)) (hg : P.Reads S g) : P.Positive S (H * OpenCylinder.sqPair (P.reflect S) g) L := by
  intro F hF
  rw [(show H * OpenCylinder.sqPair (P.reflect S) g * OpenCylinder.sqPair (P.reflect S) F = H * OpenCylinder.sqPair (P.reflect S) (g*F) by
    apply ContinuousMap.ext; intro U; simp only [OpenCylinder.sqPair,mul_apply,ContinuousMap.star_apply, ContinuousMap.comp_apply,star_mul]
    ring)]
  exact h _ fun U V a => congrArg₂ (· * ·) (hg U V a) (hF U V a)
private theorem Positive.exponent (h : P.Positive S H L) (f : Half S → ℝ) (hf : Continuous f) (hF : P.Reads S f) (t : ℝ) {J : C(Half S,ℂ)} (hj : ∀ U, J U = ((Real.exp (t * (f U + f (P.reflect S U)))) : ℂ)) : P.Positive S (H * J) L := by let g := weight S (fun V => t * f V) (continuous_const.mul hf); exact (show J = OpenCylinder.sqPair (P.reflect S) g by apply ContinuousMap.ext; intro U; rw [hj,mul_add,Real.exp_add,Complex.ofReal_mul]; simp only [OpenCylinder.sqPair,g,weight,mul_apply,ContinuousMap.star_apply, ContinuousMap.comp_apply,ContinuousMap.coe_mk,Complex.star_def,Complex.conj_ofReal]).symm ▸ h.pair g (show P.Reads S g from fun U V e => congrArg (fun z => (Real.exp (t*z) : ℂ)) (hF U V e))
private theorem trace_exp (S : GaugeGroups.SimpleModel) (t : ℝ) (g k : S.D.G) : (Real.exp (t * tr S (g * k⁻¹)) : ℂ) = weightAt t (g,k) := by change (Real.exp (t * ((Matrix.trace (g.val.val * star k.val.val)).re / S.D.d)) : ℂ) = (Real.exp (t / S.D.d * (Matrix.trace (g.val.val * star k.val.val)).re) : ℂ); congr 2; ring
theorem Positive.factor (h : P.Positive S H L) {f : Half S → ℝ} (hf : Continuous f) (hF : P.Factors S f) {t : ℝ} (ht : 0 ≤ t) {J : C(Half S,ℂ)} (hj : ∀ U, J U = ((Real.exp (-t * (f U + f (P.reflect S U)))) : ℂ)) : P.Positive S (H * J) L := by
  rcases hF with hl|hr|⟨g,hg,he⟩; · { exact h.exponent f hf hl (-t) hj }; · { apply h.exponent (f ∘ P.reflect S) (hf.comp (P.reflect S).continuous) hr (-t); intro U; simp only [hj,Function.comp_apply,P.reflect_twice,add_comm] }
  have hw : P.Positive S (H * OpenCylinder.W (P.reflect S) g (2*t)) L := OpenCylinder.PositiveAt.insert h (by positivity) (by
    intro F hF w U V ha; change F U * wordMonomial w (g U) = F V * wordMonomial w (g V)
    rw [hF U V ha,hg U V ha])
  rw [(show J = (Real.exp (-(2*t)) : ℂ) • OpenCylinder.W (P.reflect S) g (2*t) by
    apply ContinuousMap.ext; intro U; have hv : f (P.reflect S U) = f U := (by rw [he,P.reflect_twice,he,← tr_inv S (g (P.reflect S U) * (g U)⁻¹),mul_inv_rev,inv_inv]); rw [hj,hv,he]; change _ = (Real.exp (-(2*t)) : ℂ) * weightAt (2*t) (g U,g (P.reflect S U)); rw [← trace_exp S,← Complex.ofReal_mul,← Real.exp_add]; congr 2
    ring)]; intro F hF
  rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]; exact mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le) (hw F hF)
end  section  variable {ordinary : Bool} (P : Wall ordinary)
def Single (a b : ℤ) := (∀ z, a ≤ z → z ≤ b → P.Zone z) ∨ (∀ z, a ≤ z → z ≤ b → P.Zone (-z))
def Crosses (a : ℤ) := P.width ∣ a+1 ∧ P.Zone (a+1) ∧ ((P.Zone a ∧ ¬ P.Zone (-a)) ∨ (P.Zone (a+2) ∧ ¬ P.Zone (-(a+2))))
private theorem off_wall {z : ℤ} (hd : P.width ∣ z+1) : ¬ P.width ∣ z ∧ ¬ P.width ∣ z+2 := by
  have h := P.width_ge; have hn : ¬ P.width ∣ (1:ℤ) := fun hh => by have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) h hh; omega
  constructor
  · intro hz; exact hn (by simpa using dvd_sub hd hz)
  intro hz; exact hn (by simpa using dvd_sub hz hd)
/-- The four vertex heights of a plaquette span at most two steps. It meets both open halves only when the middle height is on a wall. -/ theorem classify (a b : ℤ) (hab : b ≤ a+2) : P.Single a b ∨ b = a+2 ∧ P.Crosses a := by
  have hw := P.width_ge; let t := a / (2*P.width); have ht : 0 ≤ a - 2*P.width*t := (by simpa [Int.emod_def,t] using Int.emod_nonneg a (by omega : 2*P.width ≠ 0)); have hu : a - 2*P.width*t < 2*P.width := by simpa [Int.emod_def,t] using Int.emod_lt_of_pos a (by omega : 0 < 2*P.width)
  open Classical in refine if h : b - 2*P.width*t ≤ P.width then .inl (.inl fun z hz hz' => ⟨t,by omega⟩) else ?_
  by_cases hs : a - 2*P.width*t < P.width
  · have hd : P.width ∣ a+1 := ⟨2*t+1,by rw [show P.width*(2*t+1) = 2*P.width*t + P.width by ring]; omega⟩; have ha : P.Zone a := ⟨t,by omega⟩; exact .inr ⟨by omega,hd,⟨t,by omega⟩,.inl ⟨ha,fun hn => (P.off_wall hd).1 (P.both ha hn)⟩⟩
  open Classical in refine if hs' : b - 2*P.width*t ≤ 2*P.width then .inl (.inr fun z hz hz' => ⟨-(t+1),by rw [mul_neg,mul_add,mul_one]; omega⟩) else ?_
  have hd : P.width ∣ a+1 := ⟨2*t+2,by rw [show P.width*(2*t+2) = 2*P.width*t + 2*P.width by ring]; omega⟩; have ha : P.Zone (a+2) := ⟨t+1,by rw [mul_add,mul_one]; omega⟩; exact .inr ⟨by omega,hd,⟨t+1,by rw [mul_add,mul_one]; omega⟩, .inr ⟨ha,fun hn => (P.off_wall hd).2 (P.both ha hn)⟩⟩
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
def energy (x : Sites) (k l : Fin 4) (U : Half S) := 1 - tr S (P.link S x k U * P.link S (next x k) l U * (P.link S (next x l) k U)⁻¹ * (P.link S x l U)⁻¹)
theorem energy_cont (x k l) : Continuous (P.energy S x k l) := by refine continuous_const.sub (S.trace_continuous.comp ?_); exact (((P.link S x k).continuous.mul (P.link S (next x k) l).continuous).mul (P.link S (next x l) k).continuous.inv).mul (P.link S x l).continuous.inv
theorem energy_face (x k l U) : P.energy S x k l U = face S x k l (P.field S (P.cover S U)) := by simp only [energy,face,P.cover_link,tr]
theorem energy_swap (x k l U) : P.energy S x k l U = P.energy S x l k U := by rw [P.energy_face,P.energy_face,face_symm]
theorem energy_cut (x k l U) : P.energy S (P.cut x) k l U = P.energy S x k l U := by
  simp only [energy,(fun s d => show P.link S (next (P.cut x) s) d U = P.link S (next x s) d U by
    rw [← P.link_cut S (next (P.cut x) s),show P.cut (next (P.cut x) s) = P.cut (next x s)
      from P.cut_add _ _,P.link_cut]),P.link_cut]
private theorem one_rev (x k l U) (hk : P.rev k) (hl : ¬P.rev l) : P.energy S x k l (P.reflect S U) = P.energy S (P.point x - e (P.dir k)) (P.dir k) (P.dir l) U := by
  have he (a b c d : S.D.G) : tr S (a⁻¹ * d * c * b⁻¹) = tr S (a * b * c⁻¹ * d⁻¹) := (by rw [(show a⁻¹ * d * c * b⁻¹ = a⁻¹ * (d * c * b⁻¹) by group),tr_cyclic S a⁻¹,← (show (a * b * c⁻¹ * d⁻¹)⁻¹ = d * c * b⁻¹ * a⁻¹ by group),tr_inv]); have ht : P.point x - e (P.dir k) + e (P.dir l) = P.point x + e (P.dir l) - e (P.dir k) := (by abel); simp only [energy,P.link_flip S _ k hk,P.link_keep S _ l hl,P.point_rev x k hk, P.point_fwd x l hl,inv_inv]; change 1 - tr S (_ * _ * P.link S (P.point x + e (P.dir l) - e (P.dir k)) _ U * _) = _
  rw [(show next (P.point x - e (P.dir k)) (P.dir k) = P.point x from sub_add_cancel _ _),← ht]; exact congrArg (1 - ·) (he _ _ _ _)
private theorem both_rev (x k l U) (hk : P.rev k) (hl : P.rev l) : P.energy S x k l (P.reflect S U) = P.energy S (P.point x - e (P.dir k) - e (P.dir l)) (P.dir k) (P.dir l) U := by
  have he (a b c d : S.D.G) : tr S (c⁻¹ * d⁻¹ * a * b) = tr S (a * b * c⁻¹ * d⁻¹) := (by rw [mul_assoc _ a b,mul_assoc _ c⁻¹ d⁻¹,tr_cyclic S]); have h₁ : next (P.point x - e (P.dir k) - e (P.dir l)) (P.dir k) = P.point x - e (P.dir l) := (by unfold next e; abel); have h₂ : next (P.point x - e (P.dir k) - e (P.dir l)) (P.dir l) = P.point x - e (P.dir k) := sub_add_cancel _ _; rw [energy,energy,P.link_flip S _ k hk,P.link_flip S _ l hl,P.link_flip S _ k hk,P.link_flip S _ l hl, P.point_rev x k hk,P.point_rev x l hl,inv_inv,inv_inv,(show P.point x - e (P.dir l) - e (P.dir k) = P.point x - e (P.dir k) - e (P.dir l) by abel),h₁,h₂]
  exact congrArg (1 - ·) (he _ _ _ _)
def corner (x : Sites) (k l : Fin 4) := P.point x - P.offset k - P.offset l
theorem reflect_energy (x k l U) : P.energy S x k l (P.reflect S U) = P.energy S (P.corner x k l) (P.dir k) (P.dir l) U := by
  by_cases hk : P.rev k
  · open Classical in refine if hl : P.rev l then (by simpa [corner,offset,hk,hl] using P.both_rev S x k l U hk hl) else ?_
    simpa [corner,offset,hk,hl] using P.one_rev S x k l U hk hl
  by_cases hl : P.rev l
  · rw [P.energy_swap S x,P.one_rev S x l k U hl hk,P.energy_swap S _ (P.dir k)]; simp only [corner,offset,hk,hl,ite_true,ite_false,sub_zero]
  simp only [energy,P.link_keep S _ k hk,P.link_keep S _ l hl,P.point_fwd _ k hk,P.point_fwd _ l hl, corner,offset,hk,hl,ite_false,sub_zero]
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
theorem link_same {x y} (he : P.cut x = P.cut y) (k U) : P.link S x k U = P.link S y k U := by rw [← P.link_cut S x,he,P.link_cut]
theorem agree_reflected {U V : Half S} (h : ∀ a, P.Upper a → U a = V a) (x k) (hx : P.Zone (-P.rank x)) (hy : P.Zone (-P.rank (next x k))) : P.link S x k (P.reflect S U) = P.link S x k (P.reflect S V) := by
  rw [← P.rank_point] at hx hy; by_cases hk : P.rev k
  · rw [P.link_flip S _ _ hk,P.link_flip S _ _ hk]; rw [P.point_rev x k hk] at hy; exact congrArg Inv.inv (P.agree_link S h _ _ hy (by rw [show next (P.point x-e (P.dir k)) (P.dir k) = P.point x from sub_add_cancel _ _]; exact hx))
  rw [P.link_keep S _ _ hk,P.link_keep S _ _ hk]; rw [P.point_fwd x k hk] at hy; exact P.agree_link S h _ _ hx hy
theorem single_factor {x k l a b} (hs : P.Single a b) (hw : ∀ s ∈ ({0,P.jump k,P.jump l,P.jump k + P.jump l} : Finset ℤ), a ≤ P.rank x + s ∧ P.rank x + s ≤ b) : P.Factors S (P.energy S x k l) := by
  have corners (Z : ℤ → Prop) (hz : ∀ v, a ≤ v → v ≤ b → Z v) {U V : Half S}
      (he : ∀ y d, Z (P.rank y) → Z (P.rank (next y d)) → P.link S y d U = P.link S y d V) : P.energy S x k l U = P.energy S x k l V := by
    have hit s (hs : s ∈ ({0,P.jump k,P.jump l,P.jump k + P.jump l} : Finset ℤ)) := hz _ (hw s hs).1 (hw s hs).2
    obtain ⟨h₀,hk,hl,hkl⟩ := hit 0 (by simp), hit (P.jump k) (by simp), hit (P.jump l) (by simp), hit (P.jump k + P.jump l) (by simp)
    rw [add_zero] at h₀; rw [← P.rank_next] at hk hl
    rw [energy,energy,he x k h₀ hk,he x l h₀ hl,he (next x k) l hk (by rw [rank_next,rank_next,add_assoc]; exact hkl),he (next x l) k hl (by rw [rank_next,rank_next,add_assoc,add_comm (P.jump l)]; exact hkl)]
  exact hs.elim (fun h => Or.inl fun _ _ e => corners P.Zone h (P.agree_link S e))
    (fun h => Or.inr (Or.inl fun _ _ e => corners (fun v => P.Zone (-v)) h (P.agree_reflected S e)))
theorem path_factor {f : Half S → ℝ} (g : C(Half S,S.D.G)) (he : ∀ U, f U = 1 - tr S (g U * (g (P.reflect S U))⁻¹)) (h : P.Reads S g ∨ P.Reads S (g ∘ P.reflect S)) : P.Factors S f := by
  right; right
  rcases h with ha|ha
  · exact ⟨g,ha,he⟩
  refine ⟨g.comp (P.reflect S),ha,fun U => ?_⟩; simp only [he,ContinuousMap.comp_apply,P.reflect_twice]; rw [← tr_inv S (g U * (g (P.reflect S U))⁻¹),mul_inv_rev,inv_inv]
theorem trivial_factor (x k l) (hk : P.jump k = 0) (hl : -1 ≤ P.jump l ∧ P.jump l ≤ 1) : P.Factors S (P.energy S x k l) := by
  let a := P.rank x + min (P.jump l) 0; let b := P.rank x + max (P.jump l) 0; rcases P.classify a b (by unfold a b; omega) with hs|hs
  · apply P.single_factor S hs; intro s hs'; simp only [Finset.mem_insert,Finset.mem_singleton,hk] at hs'; unfold a b; omega
  have := hs.1; unfold a b at this; omega
theorem swap_factor {x k l} (he : P.Factors S (P.energy S x k l)) : P.Factors S (P.energy S x l k) := by rwa [show P.energy S x l k = P.energy S x k l from funext (P.energy_swap S x l k)]
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
theorem diagonal_jumps (h : P.i ≠ P.j) : P.jump P.i = 1 ∧ P.jump P.j = (if P.plus then 1 else -1) := by simp [P.jump_i,P.jump_j h,sign,rise,h]
theorem first_direction : P.dir P.i = P.j := Equiv.swap_apply_left _ _
theorem second_direction : P.dir P.j = P.i := Equiv.swap_apply_right _ _
/-- For a difference of coordinates the two paths run from the lower left to the upper right corner. Their two endpoints lie on the mirror. -/ private theorem diag_minus (hij : P.i ≠ P.j) (hs : P.plus = false) (x : Sites) (hc : P.Crosses (P.rank x-1)) : P.Factors S (P.energy S x P.i P.j) := by
  have hi : ¬P.rev P.i := (by simp [rev,hij,hs]); have hj : ¬P.rev P.j := (by simp [rev,hij,hs]); have hi' := (P.diagonal_jumps hij).1; have hj' : P.jump P.j = -1 := (by simp [(P.diagonal_jumps hij).2,hs]); have hd : P.width ∣ P.rank x := (by simpa using hc.1); have hz : P.Zone (P.rank x) := (by simpa using hc.2.1); have hw : P.Zone (P.rank (next (next x P.i) P.j)) := (by simpa [rank_next,hi',hj'] using hz); have hw' : P.Zone (P.rank (next (next x P.j) P.i)) := (by simpa [rank_next,hi',hj'] using hz); let g := P.link S x P.i * P.link S (next x P.i) P.j; have he (U) : g (P.reflect S U) = P.link S x P.j U * P.link S (next x P.j) P.i U := (by have hc' : P.cut (next (P.point x) P.j) = P.cut (next x P.j) := (by change P.cut (P.point x + e P.j) = _; rw [← P.cut_add,P.fixed_point x hd,P.cut_add]); simp only [g,mul_apply,P.link_keep S _ _ hi,P.link_keep S _ _ hj,P.point_fwd x _ hi, P.first_direction,P.second_direction,P.link_same S (P.fixed_point x hd),P.link_same S hc']); apply P.path_factor S g
  · intro U; rw [he,energy,mul_inv_rev,← mul_assoc]; rfl
  rcases hc.2.2 with h|h
  · right; intro U V e; have hm : P.Zone (P.rank (next x P.j)) := by rw [P.rank_next,hj',← sub_eq_add_neg]; exact h.1
    simp only [Function.comp_apply,he,P.agree_link S e x P.j hz hm, P.agree_link S e (next x P.j) P.i hm hw']
  left; intro U V e
  suffices hm : P.Zone (P.rank (next x P.i)) from congrArg₂ (· * ·) (P.agree_link S e x P.i hz hm) (P.agree_link S e _ P.j hm hw)
  rw [P.rank_next,hi',show P.rank x + 1 = P.rank x - 1 + 2 by omega]; exact h.1
/-- For a sum of coordinates the wall joins the two off-diagonal corners, and reflection reverses the direction of each crossed link. -/ private theorem diag_plus (hij : P.i ≠ P.j) (hs : P.plus = true) (x : Sites) (hc : P.Crosses (P.rank x)) : P.Factors S (P.energy S x P.i P.j) := by
  have hi : P.rev P.i := (by simp [rev,hs]); have hj : P.rev P.j := (by simp [rev,hs]); have hi' := (P.diagonal_jumps hij).1; have hj' : P.jump P.j = 1 := (by simp [(P.diagonal_jumps hij).2,hs]); have h₁ : P.cut (P.point (next x P.i) - e P.i) = P.cut x := (by rw [← P.cut_sub,P.fixed_point (next x P.i) (by rw [P.rank_next,hi']; exact hc.1),P.cut_sub]; simp [next,e]); have h₂ : P.cut (P.point (next x P.j) - e P.j) = P.cut x := (by rw [← P.cut_sub,P.fixed_point (next x P.j) (by rw [P.rank_next,hj']; exact hc.1),P.cut_sub]; simp [next,e]); have hy : P.Zone (P.rank (next x P.i)) := (by rw [P.rank_next,hi']; exact hc.2.1); have hz : P.Zone (P.rank (next x P.j)) := (by rw [P.rank_next,hj']; exact hc.2.1); let g := P.link S (next x P.i) P.j * (P.link S (next x P.j) P.i)⁻¹; have he (U) : g (P.reflect S U) = (P.link S x P.i U)⁻¹ * P.link S x P.j U := by simp only [g,mul_apply,inv_apply,P.link_flip S _ _ hi,P.link_flip S _ _ hj, P.first_direction,P.second_direction,P.link_same S h₁,P.link_same S h₂,inv_inv]
  apply P.path_factor S g
  · intro U
    rw [energy,he,(fun (a b c d : S.D.G) => show tr S (a*b*c⁻¹*d⁻¹) = tr S ((b*c⁻¹) * (a⁻¹*d)⁻¹) by
      rw [show a*b*c⁻¹*d⁻¹ = a * (b*c⁻¹*d⁻¹) by group,tr_cyclic S a]
      exact congrArg (tr S) (by group))]; rfl
  rcases hc.2.2 with h|h
  · right; intro U V e; simp only [Function.comp_apply,he,P.agree_link S e x P.i h.1 hy, P.agree_link S e x P.j h.1 hz]
  left; intro U V e; have hw : P.Zone (P.rank (next (next x P.i) P.j)) := by rw [P.rank_next,P.rank_next,hi',hj',add_assoc]; exact h.1
  have hw' : P.Zone (P.rank (next (next x P.j) P.i)) := (by rw [P.rank_next,P.rank_next,hi',hj',add_assoc]; exact h.1); exact congrArg₂ (fun b c : S.D.G => b*c⁻¹) (P.agree_link S e _ P.j hy hw) (P.agree_link S e _ P.i hz hw')
theorem diagonal (hij : P.i ≠ P.j) (x : Sites) : P.Factors S (P.energy S x P.i P.j) := by
  obtain ⟨hi,hj⟩ := P.diagonal_jumps hij
  cases hs : P.plus
  · rcases P.classify (P.rank x-1) (P.rank x-1+2) le_rfl with h|h
    · apply P.single_factor S h; intro s hs'; simp only [Finset.mem_insert,Finset.mem_singleton,hi,hj,hs,Bool.false_eq_true,ite_false] at hs'; omega
    exact P.diag_minus S hij hs x h.2
  rcases P.classify (P.rank x) (P.rank x+2) le_rfl with h|h
  · apply P.single_factor S h; intro s hs'; simp only [Finset.mem_insert,Finset.mem_singleton,hi,hj,hs,ite_true] at hs'; omega
  exact P.diag_plus S hij hs x h.2
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
private theorem axial_step (h : P.i = P.j) (x) (hd : P.width ∣ P.rank x + 1) : P.cut (P.point (next x P.i)) = P.cut x := by obtain ⟨t,ht⟩ := hd; rw [P.point_rev x _ (show P.rev P.i by simp [rev,h]),(show P.dir P.i = P.i by simp [dir,h]),point,show P.normal = e P.i by simp [normal,sign,h]]; rw [sub_sub,show P.rank x • e P.i + e P.i = (P.width*t) • P.normal by rw [← ht,add_smul,one_smul,show P.normal = e P.i by simp [normal,sign,h]]]; rw [sub_eq_add_neg,← neg_smul,← mul_neg,P.shift_period]
private theorem axial_trace (a b c d p q : S.D.G) : tr S (a*b⁻¹*p*(c*d⁻¹)⁻¹*q⁻¹) = tr S ((b⁻¹*p*d)*(a⁻¹*q*c)⁻¹) := by rw [show a*b⁻¹*p*(c*d⁻¹)⁻¹*q⁻¹ = a * (b⁻¹*p*d*c⁻¹*q⁻¹) by group,tr_cyclic S a]; exact congrArg (tr S) (by group)
/-- A link mirror bisects the two normal links of a crossing plaquette. The path between the two midpoints consists of one half-link, a full tangential link, and another half-link. -/ private theorem axial_path (h : P.i = P.j) (x l) (hl : l ≠ P.i) (hc : P.Crosses (P.rank x)) : P.Factors S (P.energy S x P.i l) := by
  have hk : P.rev P.i := (by simp [rev,h]); have hm : P.dir P.i = P.i := (by simp [dir,h]); obtain ⟨⟨hj,hdir,hr⟩, hi⟩ := P.tangent (k := l) ⟨hl,by rwa [← h]⟩, (show P.jump P.i = 2 by rw [P.jump_i,rise,ite_eq_left h]); let y := next x P.i; let z := next x l; let w := next z P.i; have hz : P.rank z = P.rank x := (by simp [z,rank_next,hj]); have hy : P.rank y = P.rank x+2 := (by simp [y,rank_next,hi]); have hw : P.rank w = P.rank x+2 := (by rw [show w = next z P.i from rfl,P.rank_next,hz,hi]); have hw' : next y l = w := (by unfold y w z next; abel); obtain ⟨hc₁, hc₂⟩ := (show P.cut (P.point y) = P.cut x from P.axial_step h x hc.1), (show P.cut (P.point w) = P.cut z from P.axial_step h z (by rw [hz]; exact hc.1)); let g := (P.finish S y P.i)⁻¹ * P.link S y l * P.finish S w P.i; have he (U) : g (P.reflect S U) = (P.start S x P.i U)⁻¹ * P.link S x l U * P.start S z P.i U := by have h₁ : P.start S (P.point y) P.i U = P.start S x P.i U := (by simp [start,hc₁]); have h₂ : P.start S (P.point w) P.i U = P.start S z P.i U := (by simp [start,hc₂]); simp only [g,mul_apply,inv_apply,P.finish_flip S _ _ hk,P.link_keep S _ _ hr,hm,hdir,h₁,h₂, P.link_same S hc₁]
  apply P.path_factor S g
  · intro U; rw [he,energy]
    exact congrArg (1 - ·) $ axial_trace S (P.start S x P.i U) (P.finish S y P.i U) (P.start S z P.i U) (P.finish S w P.i U) (P.link S y l U) (P.link S x l U)
  rcases hc.2.2 with h₁|h₁
  · right; intro U V a; have hz' : P.Zone (P.rank z) := hz.symm ▸ h₁.1
    have h₂ : P.start S x P.i U = P.start S x P.i V := a _ ((P.upper_cut x P.i false).mpr ⟨h₁.1,fun t => (h₁.2 t).elim⟩); have h₃ : P.start S z P.i U = P.start S z P.i V := a _ ((P.upper_cut z P.i false).mpr ⟨hz',fun t => (h₁.2 (by rwa [hz] at t)).elim⟩); simp only [Function.comp_apply,he,h₂,h₃,P.agree_link S a x l h₁.1 hz']
  left; intro U V a; have hy' : P.Zone (P.rank y) := by rw [hy]; exact h₁.1
  have hw'' : P.Zone (P.rank w) := (by rw [hw]; exact h₁.1); have h₂ : P.finish S y P.i U = P.finish S y P.i V := a _ ((P.upper_cut y P.i true).mpr ⟨hy',fun t => (h₁.2 (by rwa [hy] at t)).elim⟩); have h₃ : P.finish S w P.i U = P.finish S w P.i V := a _ ((P.upper_cut w P.i true).mpr ⟨hw'',fun t => (h₁.2 (by rwa [hw] at t)).elim⟩); simp only [g,mul_apply,inv_apply,h₂,h₃,(P.agree_link S a y l hy' (by rw [hw']; exact hw''))]
theorem axial (h : P.i = P.j) (x l) (hl : l ≠ P.i) : P.Factors S (P.energy S x P.i l) := by
  obtain ⟨hj, hi⟩ := (P.tangent (k := l) ⟨hl,by rwa [← h]⟩).1, (show P.jump P.i = 2 by rw [P.jump_i,rise,ite_eq_left h]); rcases P.classify (P.rank x) (P.rank x+2) le_rfl with hs|hs
  · apply P.single_factor S hs; intro s hs'; simp only [Finset.mem_insert,Finset.mem_singleton,hi,hj] at hs'; omega
  exact P.axial_path S h x l hl hs.2
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
/-- All plaquettes on a periodic tile satisfy the reflection criterion. -/ theorem factors (x k l) (h : k ≠ l) : P.Factors S (P.energy S x k l) := by
  by_cases hij : P.i = P.j
  · by_cases hk : k = P.i
    · subst k; exact P.axial S hij x l (Ne.symm h)
    by_cases hl : l = P.i
    · subst l; exact P.swap_factor S (P.axial S hij x k hk)
    exact P.trivial_factor S x k l (P.tangent ⟨hk,by rwa [← hij]⟩).1 (by rw [(P.tangent (k := l) ⟨hl,by rwa [← hij]⟩).1]; omega)
  have small (s) : -1 ≤ P.jump s ∧ P.jump s ≤ 1 := abs_le.mp (by simpa only [rise,ite_eq_right hij] using (P.jump_bound s).1)
  by_cases hk : k ≠ P.i ∧ k ≠ P.j
  · exact P.trivial_factor S x k l (P.tangent hk).1 (small _)
  by_cases hl : l ≠ P.i ∧ l ≠ P.j
  · exact P.swap_factor S (P.trivial_factor S x l k (P.tangent hl).1 (small _))
  have hd := P.diagonal S hij x
  simp only [ne_eq,not_and_or,not_not] at hk hl; rcases hk with e|e <;> rcases hl with d|d <;> subst k l
  · { exact (h rfl).elim }; · { exact hd }; · { exact P.swap_factor S hd }; · { exact (h rfl).elim }
end  section  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
private theorem tile_permute (f : Sites → ℝ) (a : Sites → Sites) (ha : ∀ x, a x ∈ P.box) (hi : ∀ x ∈ P.box, a (a x) = x) : (∑ x ∈ P.box, f (a x)) = ∑ x ∈ P.box, f x := by refine Finset.sum_bij (fun x _ => a x) (fun x _ => ha x) (fun x hx y hy e => ?_) (fun x hx => ⟨a x,ha x,hi x hx⟩) (fun _ _ => rfl); exact (hi x hx).symm.trans ((congrArg a e).trans (hi y hy))
private theorem sum_shift (f : Sites → ℝ) (z : Sites) : (∑ x ∈ P.box, f (P.cut (x+z))) = ∑ x ∈ P.box, f x := by exact Finset.sum_bij (fun x _ => P.cut (x+z)) (fun x _ => P.site_mem _) (by intro x hx y hy e; simpa only [P.cut_add,add_neg_cancel_right,P.site_fix hx,P.site_fix hy] using (congrArg (fun w => P.cut (w + -z)) e)) (by intro x hx; exact ⟨P.cut (x + -z),P.site_mem _,by rw [P.cut_add,neg_add_cancel_right,P.site_fix hx]⟩) (fun _ _ => rfl)
theorem sum_corner (f : Sites → ℝ) (k l : Fin 4) : (∑ x ∈ P.box, f (P.cut (P.corner x k l))) = ∑ x ∈ P.box, f x := by let z := -P.offset k - P.offset l; simp_rw [(fun x => show P.cut (P.corner x k l) = P.cut (P.cut (P.point x)+z) by rw [P.cut_add,corner]; unfold z; congr 1; abel)]; refine Eq.trans (P.tile_permute (fun x => f (P.cut (x+z))) (fun x => P.cut (P.point x)) (fun _ => P.site_mem _) ?_) (P.sum_shift f z); intro x hx; rw [P.point_cut,P.point_twice,P.site_fix hx]
private theorem directions (f : Fin 4 → Fin 4 → ℝ) : (∑ k, ∑ l ∈ Finset.univ.erase k, f (P.dir k) (P.dir l)) = ∑ k, ∑ l ∈ Finset.univ.erase k, f k l := by refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Equiv.sum_comp P.dir (fun k => ∑ l ∈ Finset.univ.erase k, f k l)); refine Finset.sum_bij (fun l _ => P.dir l) (by intro l hl; simpa using hl) (fun _ _ _ _ h => P.dir.injective h) ?_ (fun _ _ => rfl); intro l hl; refine ⟨P.dir l,?_,P.dir_twice l⟩; simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hl ⊢; exact fun h => hl ((P.dir_twice l).symm.trans (congrArg P.dir h))
def total (U : Half S) := ∑ k, ∑ l ∈ Finset.univ.erase k, ∑ x ∈ P.box, P.energy S x k l U
theorem total_reflect (U) : P.total S (P.reflect S U) = P.total S U := by refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_) (P.directions (fun k l => ∑ x ∈ P.box, P.energy S x k l U)); refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (P.sum_corner (fun y => P.energy S y (P.dir k) (P.dir l) U) k l); exact (P.reflect_energy S x k l U).trans (P.energy_cut S _ _ _ _).symm
theorem log_total (β : ℝ) (U) : P.log S β (P.cover S U) = -β * (P.total S U / 2) := by change -β * bulk S P.box (P.field S (P.cover S U)) = _; simp only [bulk,pile,total,P.energy_face]
theorem log_act (β : ℝ) (U) : P.log S β (P.act S U) = P.log S β U := by obtain ⟨V,rfl⟩ := P.cover_surjective S U; rw [P.cover_reflect,P.log_total,P.log_total,P.total_reflect]
end  open Construction.NormalFamilies  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
private theorem positive_prod {L : C(Half S,ℂ) →L[ℂ] ℂ} {ι : Type} (s : Finset ι) (f : ι → C(Half S,ℂ)) {H : C(Half S,ℂ)} (h : P.Positive S H L) (hf : ∀ a ∈ s, ∀ K, P.Positive S K L → P.Positive S (K * f a) L) : P.Positive S (H * ∏ x ∈ s, f x) L := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih => rw [Finset.prod_insert ha,mul_comm (f a),← mul_assoc]; exact hf a (Finset.mem_insert_self _ _) _ (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))
private def factorWeight (β : ℝ) (k l : Fin 4) (x : Sites) : C(Half S,ℂ) := weight S (fun U => -(β/4) * (P.energy S x k l U + P.energy S x k l (P.reflect S U))) (continuous_const.mul ((P.energy_cont S x k l).add ((P.energy_cont S x k l).comp (P.reflect S).continuous)))
def density (β : ℝ) : C(Half S,ℂ) := weight S (fun U => P.log S β (P.cover S U)) ((P.log S β).continuous.comp (P.cover S).continuous)
/-- The oriented face sum counts each plaquette twice. Averaging it with the reflected sum gives the coefficient β/4 in each paired factor. -/ theorem density_prod (β : ℝ) : P.density S β = ∏ k, ∏ l ∈ Finset.univ.erase k, ∏ x ∈ P.box, P.factorWeight S β k l x := by apply ContinuousMap.ext; intro U; have he : P.log S β (P.cover S U) = ∑ k, ∑ l ∈ Finset.univ.erase k, ∑ x ∈ P.box, -(β/4) * (P.energy S x k l U + P.energy S x k l (P.reflect S U)) := (by simp only [← Finset.mul_sum,Finset.sum_add_distrib]; change _ = -(β/4) * (P.total S U + P.total S (P.reflect S U)); rw [P.log_total,P.total_reflect]; ring); simp only [density,factorWeight,weight,ContinuousMap.coe_mk,prod_apply,he,Real.exp_sum,Complex.ofReal_prod]
theorem positive_density_of {β : ℝ} (hb : 0 ≤ β) {L : C(Half S,ℂ) →L[ℂ] ℂ} (h : P.Positive S 1 L) : P.Positive S (P.density S β) L := by rw [P.density_prod,← one_mul (∏ _ : Fin 4, _)]; refine P.positive_prod S _ _ h ?_; intro k _ K hK; refine P.positive_prod S _ _ hK ?_; intro l hl L hL; refine P.positive_prod S _ _ hL ?_; intro x _ H hH; exact hH.factor (P.energy_cont S x k l) (P.factors S x k l (Ne.symm (Finset.mem_erase.mp hl).1)) (by positivity : 0 ≤ β/4) (fun _ => rfl)
theorem positive_density {β : ℝ} (hb : 0 ≤ β) : P.Positive S (P.density S β) := P.positive_density_of S hb (P.positive_base S)
/-- The unnormalized periodic Wilson integral is reflection positive at every site, link and diagonal mirror. -/ theorem wilson_positive {β : ℝ} (hb : 0 ≤ β) (F : Samples S → ℂ) (hf : Continuous F) (hl : P.Local S F) : 0 ≤ ∫ U, Real.exp (P.log S β U) • (F U * conj (F (P.act S U))) ∂ambient S := by let g : C(Half S,ℂ) := ⟨F ∘ P.cover S,hf.comp (P.cover S).continuous⟩; have hp := P.positive_density S hb g (P.reads_cover S hl); let H := fun U => Real.exp (P.log S β U) • (F U * conj (F (P.act S U))); have hc : Continuous H := (P.log S β).continuous.rexp.smul (hf.mul (Complex.continuous_conj.comp (hf.comp (P.act S).continuous))); have hm := integral_map (μ := base S) (P.cover_preserving S).measurable.aemeasurable hc.aestronglyMeasurable; rw [(P.cover_preserving S).map_eq] at hm; change 0 ≤ ∫ U, H U ∂ambient S; rw [hm]; change 0 ≤ ∫ V, (P.density S β * OpenCylinder.sqPair (P.reflect S) g) V ∂base S at hp; exact hp.trans_eq (integral_congr_ae (ae_of_all _ fun U => by simp only [density,weight,mul_apply,OpenCylinder.sqPair,ContinuousMap.star_apply, ContinuousMap.comp_apply,g,ContinuousMap.coe_mk,Function.comp_apply,Complex.star_def,H, P.cover_reflect,Complex.real_smul]))
theorem wilson_real {β : ℝ} (hb : 0 ≤ β) (F : Samples S → ℝ) (hf : Continuous F) (hl : P.Local S F) : 0 ≤ ∫ U, Real.exp (P.log S β U) * (F U * F (P.act S U)) ∂ambient S := by have hp := P.wilson_positive S hb (fun U => F U) (Complex.continuous_ofReal.comp hf) (fun U V h => congrArg Complex.ofReal (hl U V h)); simp only [Complex.real_smul,Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at hp; exact Complex.zero_le_real.mp hp
end  end YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  end  section  open scoped Classical ComplexOrder ComplexConjugate  namespace YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  section
/-- The mirror translates by one slab when its level increases by 2d. The period of the torus in rank is twice its width. -/
structure Grid (P : Wall) (N : ℕ) where
  T : AddSubgroup Sites
  d : ℤ
  hd : 0 < d
  hw : P.width = d*N
  he : Even N
  hdT : T.index ∣ P.r
  levels : ∀ z ∈ T, 4*d ∣ P.height z
  twice : (2*d) • P.normal ∈ T
variable {P : Wall} {N : ℕ} [NeZero N] (D : P.Grid N)
def bit (b : Bool) : ℤ := if b then 1 else 0
def Grid.wall (q : ZMod N) : Wall := {P with level := P.level + 2*D.d*q.val}
def Grid.u := D.d • P.normal
def Grid.place (z : Sites) (b : Bool) := z + (bit b * D.d) • P.normal
/-- In the coordinates relative to the centre of a copy the reflection reverses the normal coordinate. The base undergoes this affine map. -/ def Grid.flip (q : ZMod N) (b : Bool) (z : Sites) := z + (2*D.d*((q.val:ℤ)-bit b)-P.height z) • P.normal
theorem hn (P : Wall) : P.height P.normal = 2 := P.height_normal
theorem height_move (P : Wall) (z : Sites) (s : ℤ) : P.height (z+s • P.normal) = P.height z + s*2 := by rw [height_add,← P.hn]; simp only [height,Pi.smul_apply,smul_eq_mul]; ring
theorem Grid.wall_rank (q : ZMod N) (x : Sites) : (D.wall q).rank x = P.rank x - 2*D.d*q.val := show P.height x - (P.level + _) = _ by rw [rank]; ring
theorem Grid.wall_place (q : ZMod N) (x z : Sites) (b : Bool) : (D.wall q).point (x+D.place z b) = P.point x + D.place (D.flip q b z) b := by
  change (x+D.place z b) - (D.wall q).rank (x+D.place z b) • P.normal = _; rw [D.wall_rank,rank_add,place,height_move,point,place,flip]
  module
theorem Grid.flip_twice (q b z) : D.flip q b (D.flip q b z) = z := by
  simp only [flip,height_move]
  module
theorem Grid.flip_mem (q b) {z} (h : z ∈ D.T) : D.flip q b z ∈ D.T := by obtain ⟨c,hc⟩ := D.levels z h; refine D.T.add_mem h ?_; rw [hc,show 2*D.d*((q.val:ℤ)-bit b) - 4*D.d*c = ((q.val:ℤ)-bit b-2*c)*(2*D.d) by ring,mul_smul]; exact D.T.zsmul_mem D.twice _
theorem Grid.flip_cut (q b z) : P.cut (D.flip q b (P.cut z)) = P.cut (D.flip q b z) := by obtain ⟨t,ht⟩ := P.rank_cut z; have hh : P.height (P.cut z) = P.height z - 2*P.width*t := (by unfold rank at ht; omega); rw [flip,P.cut_add,hh,show 2*D.d*((q.val:ℤ)-bit b)-(P.height z-2*P.width*t) = 2*D.d*((q.val:ℤ)-bit b)-P.height z+P.width*(2*t) by ring,add_smul, ← add_assoc,P.shift_period]; rfl
abbrev Grid.Base := ↥(bases P.i P.r D.T)
def Grid.mate (q : ZMod N) (b : Bool) (z : D.Base) : D.Base := ⟨P.cut (D.flip q b z.val),Finset.mem_filter.mpr ⟨P.site_mem _, (cut_mem_iff P.i P.j D.T D.hdT _).mpr (D.flip_mem q b (Finset.mem_filter.mp z.property).2)⟩⟩
theorem Grid.mate_twice (q b z) : D.mate q b (D.mate q b z) = z := by exact Subtype.ext (by change P.cut (D.flip q b (P.cut (D.flip q b z.val))) = z.val; rw [D.flip_cut,D.flip_twice,P.site_fix (Finset.mem_filter.mp z.property).1])
end  section  variable {P : Wall} {N : ℕ} [NeZero N] (D : P.Grid N)
def Grid.layer (z : D.Base) : ℤ := 2*(D.levels z.val (Finset.mem_filter.mp z.property).2).choose
theorem Grid.height_base (z : D.Base) : P.height z.val = 2*D.d*D.layer z := by unfold layer; exact (D.levels z.val (Finset.mem_filter.mp z.property).2).choose_spec.trans (by ring)
def Grid.slot (b o : Bool) (z : D.Base) : ZMod N := ((D.layer z + bit b - bit o : ℤ) : ZMod N)
theorem Grid.slot_mate (q : ZMod N) (b o : Bool) (z : D.Base) : D.slot b (!o) (D.mate q b z) = Ladder.turn q (D.slot b o z) := by
  obtain ⟨t,ht⟩ := P.rank_cut (D.flip q b z.val); change P.height (D.mate q b z).val - P.level = P.height (D.flip q b z.val) - P.level - _ at ht; rw [flip,height_move,D.height_base,D.height_base,D.hw] at ht
  rw [slot,slot,(show D.layer (D.mate q b z) = 2*((q.val:ℤ)-bit b)-D.layer z-N*t by
    apply mul_left_cancel₀ (show 2*D.d ≠ 0 from mul_ne_zero two_ne_zero D.hd.ne')
    linear_combination ht),show bit (!o) = 1-bit o by cases o <;> simp [bit],Ladder.turn]
  push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_self]; ring
def Grid.alternate (k : ZMod N) : Bool := decide (ZMod.castHom (even_iff_two_dvd.mp D.he) (ZMod 2) k = 1)
theorem Grid.alternate_slot (b o : Bool) (z : D.Base) : D.alternate (D.slot b o z) = b ↔ o = false := by
  unfold alternate slot; rw [map_intCast]
  cases b <;> cases o <;>
    simp [bit,layer,show (2:ZMod 2) = 0 by decide] <;> decide
private theorem in_range (d k y : ℤ) (hd : 0 < d) (hk : 0 ≤ k) (hm : 2*(k+1) ≤ N) (hy : 0 ≤ y ∧ y ≤ 2*d) : 0 ≤ y + 2*d*k ∧ y + 2*d*k ≤ d*N := by
  constructor; · { exact add_nonneg hy.1 (by positivity) }; · { nlinarith only [hy.2,mul_le_mul_of_nonneg_left hm hd.le] }
/-- The two orientations use adjacent slabs on opposite sides of the copy's base. For each we need the zone test only at the endpoints. -/ theorem Grid.inside (q : ZMod N) (b o : Bool) (z : D.Base) (hf : Ladder.front q (D.slot b o z)) (x : Sites) (hx : 0 ≤ P.rank x ∧ P.rank x ≤ 2*D.d) : (D.wall q).Zone ((D.wall q).rank ((if o then P.point x else x) + D.place z.val b)) := by
  let k := D.slot b o z - q; have hc : ((k.val:ℤ) : ZMod N) = ((D.layer z + bit b - bit o - (q.val:ℤ) : ℤ) : ZMod N) := (by rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]; rfl); obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc; let y := if o then 2*D.d-P.rank x else P.rank x
  have hy : 0 ≤ y ∧ y ≤ 2*D.d := by unfold y; split <;> omega
  change k.val < N/2 at hf; have hm : 2*((k.val:ℤ)+1) ≤ N := (by omega); have h := in_range D.d k.val y D.hd (by positivity) hm hy
  refine ⟨t,show 0 ≤ _ - 2*P.width*t ∧ _ - 2*P.width*t ≤ P.width from ?_⟩; rw [D.hw,D.wall_rank,rank_add,place,height_move,D.height_base]; convert h using 2
  all_goals
    unfold y
    cases o <;> simp only [bit,Bool.false_eq_true,ite_false,ite_true,P.rank_point] at ht ⊢ <;>
      linear_combination 2*D.d*ht
end  section  variable (P : Wall) (S : GaugeGroups.SimpleModel)
local notation "X" => Samples S
def back : C(X,X) := ⟨fun U x k => if P.rev k then (U (P.point x - e (P.dir k)) (P.dir k))⁻¹
    else U (P.point x) (P.dir k),by
  refine continuous_pi fun x => continuous_pi fun k => ?_
  by_cases h : P.rev k
  · simp only [h,ite_true]; fun_prop
  simp only [h,ite_false]
  fun_prop⟩
def branch (o : Bool) (z : Sites) : C(X,X) := let L : C(X,X) := shift (G := S.model) z
  if o then (P.back S).comp L else L
def read (o : Bool) (z : Sites) (U : X) := P.branch S o z (tileField S P.i P.j P.r U)
theorem read_cont (o z) : Continuous (P.read S o z) := (P.branch S o z).continuous.comp (tileField_cont S P.i P.j P.r)
private theorem read_congr (o) {z z' U U'} (he : P.read S false z U = P.read S false z' U') : P.read S o z U = P.read S o z' U' := by cases o; exact he; exact congrArg (P.back S) he
theorem read_cut (o z U) : P.read S o (P.cut z) U = P.read S o z U := by exact P.read_congr S o (funext fun x => by change U (P.cut (x+P.cut z)) = U (P.cut (x+z)); rw [add_comm x,P.cut_add,add_comm z])
theorem read_translate (u o z U) : P.read S o z (translate P.i P.j S P.r u U) = P.read S o (z+u) U := by apply P.read_congr; rw [← P.read_cut S false (z+u)]; exact translate_shift P.i P.j S P.hr u z U
theorem back_tile (U) : P.back S (tileField S P.i P.j P.r U) = tileField S P.i P.j P.r (P.act S U) := funext fun x => funext fun k => (P.act_tile S U x k).symm
theorem back_read (o z U) : P.back S (P.read S o z U) = P.read S (!o) z U := by
  cases o
  · rfl
  change P.back S (P.back S (shift (G := S.model) z (tileField S P.i P.j P.r U))) = shift (G := S.model) z (tileField S P.i P.j P.r U); rw [← tile_translate P.i P.j S P.hr,P.back_tile,P.back_tile,P.act_twice]
variable {P} {N : ℕ} [NeZero N] (D : P.Grid N)
theorem Grid.read_mate (q b o) (z : D.Base) (U) : P.read S o (D.place z.val b) ((D.wall q).act S U) = P.read S (!o) (D.place (D.mate q b z).val b) U := by
  rw [← P.read_cut S (!o),(show P.cut (D.place (D.mate q b z).val b) = P.cut (D.place (D.flip q b z.val) b) from P.cut_add _ _),P.read_cut]
  have he : P.read S false (D.place z.val b) ((D.wall q).act S U) = P.read S true (D.place (D.flip q b z.val) b) U := funext fun x => funext fun k => by
    change (D.wall q).field S ((D.wall q).act S U) (x + D.place z.val b) k = if P.rev k then
          (U (P.cut (P.point x - e (P.dir k) + D.place (D.flip q b z.val) b)) (P.dir k))⁻¹
        else U (P.cut (P.point x + D.place (D.flip q b z.val) b)) (P.dir k)
    rw [(D.wall q).act_tile,D.wall_place]; rw [← (show P.point x + D.place (D.flip q b z.val) b - e (P.dir k) = P.point x - e (P.dir k) + D.place (D.flip q b z.val) b by abel)]; rfl
  cases o; · { exact he }; · { exact (congrArg (P.back S) he).trans (P.back_read S true _ _) }
end  section  variable {P : Wall} {N : ℕ} [NeZero N] (D : P.Grid N) (S : GaugeGroups.SimpleModel)
local notation "X" => Samples S
abbrev Grid.Copies := Bool × D.Base
/-- A row is one slab of the source. Its label selects the original array or the array translated by one slab. -/ def Grid.row (F : C(X,ℝ)) (t : ℝ) (k : ZMod N) (b : Bool) : C(X,ℝ) := ⟨fun U => t * ∑ c : D.Copies, if D.slot b c.1 c.2 = k then
      F (P.read S c.1 (D.place c.2.val b) U) else 0,by
    apply continuous_const.mul
    refine continuous_finsetSum _ fun c _ => ?_
    by_cases h : D.slot b c.1 c.2 = k
    · simp only [h,ite_true]; exact F.continuous.comp (P.read_cont S _ _)
    simp only [h,ite_false]
    exact continuous_const⟩
variable (F : C(Samples S,ℝ)) (t : ℝ)
theorem Grid.row_flip (q k b U) : D.row S F t k b ((D.wall q).act S U) = D.row S F t (Ladder.turn q k) b U := by
  let σ : D.Copies → D.Copies := fun c => (!c.1,D.mate q b c.2); have hσ : Function.Involutive σ := by rintro ⟨o,z⟩; simp [σ,D.mate_twice]
  let f := fun c : D.Copies => if D.slot b c.1 c.2 = Ladder.turn q k then F (P.read S c.1 (D.place c.2.val b) U) else 0
  change t * ∑ _ : D.Copies, _ = t * ∑ c : D.Copies, f c; rw [← Equiv.sum_comp (⟨σ,σ,hσ,hσ⟩ : Equiv.Perm D.Copies) f]; congr 1; refine Finset.sum_congr rfl ?_; rintro ⟨o,z⟩ _
  change (if D.slot b o z = k then _ else _) = if D.slot b (!o) (D.mate q b z) = Ladder.turn q k then F (P.read S (!o) (D.place (D.mate q b z).val b) U) else 0
  simp only [D.slot_mate,(show Function.Injective (Ladder.turn q) from (show Function.Involutive (Ladder.turn q) from Ladder.turn_turn q).injective).eq_iff,D.read_mate]
private theorem sum_slot (p : ZMod N → Bool) (s : Bool → ZMod N) (g : Bool → ℝ) : (∑ k, if s (p k) = k then g (p k) else 0) =
    ∑ b, if p (s b) = b then g b else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]; refine Finset.sum_nbij' p s (fun k h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg p (Finset.mem_filter.mp h).2⟩) ?_ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ => rfl)
  exact fun b h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg s (Finset.mem_filter.mp h).2⟩
theorem Grid.weight_eq (p : ZMod N → Bool) (U) : Ladder.weight (D.row S F t) p U = t * ∑ c : D.Copies, ∑ b : Bool, if p (D.slot b c.1 c.2) = b then
      F (P.read S c.1 (D.place c.2.val b) U) else 0 := by
  change (∑ k, t * ∑ c : D.Copies, if D.slot (p k) c.1 c.2 = k then F (P.read S c.1 (D.place c.2.val (p k)) U) else 0) = _
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact congrArg (t * ·) (Finset.sum_congr rfl fun (c : D.Copies) _ => sum_slot p (fun b => D.slot b c.1 c.2) (fun b => F (P.read S c.1 (D.place c.2.val b) U)))
theorem Grid.uniform (b : Bool) (U) : Ladder.weight (D.row S F t) (fun _ => b) U = t * ∑ c : D.Copies, F (P.read S c.1 (D.place c.2.val b) U) := by simp [D.weight_eq]
theorem Grid.weight_shift (U) : Ladder.weight (D.row S F t) (fun _ => false) (translate P.i P.j S P.r D.u U) = Ladder.weight (D.row S F t) (fun _ => true) U := by simp only [D.uniform,read_translate,place,bit,Bool.false_eq_true,ite_false,ite_true, zero_mul,zero_smul,add_zero,one_mul,u]
theorem Grid.unfolded (U) : Ladder.weight (D.row S F t) D.alternate U = t * copies (fun (c : D.Copies) V => shift (G := S.model) (displaced P.i P.j D.T D.u c) (tileField S P.i P.j P.r V)) F U := by
  rw [D.weight_eq]; change _ = t * ∑ c : D.Copies, F (P.read S false (displaced P.i P.j D.T D.u c) U); simp only [Grid.Copies,D.alternate_slot,Fintype.sum_prod_type]; rw [Finset.sum_eq_single false]
  · rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_; simp only [ite_true]; change F (P.read S false (D.place z.val b) U) = F (P.read S false (displaced P.i P.j D.T D.u (b,z)) U)
    cases b <;> simp [place,bit,displaced,u]
    exact congrArg F (P.read_cut S false _ U).symm
  · { intro b _ hb; simp [hb] }; · { simp }
theorem Grid.folded (β : ℝ) (U) : source S P.i P.j P.r β t F (fun c : D.Copies => P.branch S c.1 c.2.val) U = tileLog S P.i P.j P.r β U + Ladder.weight (D.row S F t) (fun _ => false) U := by rw [D.uniform]; simp only [place,bit,Bool.false_eq_true,ite_false,zero_mul,zero_smul,add_zero]; rfl
end  section  variable (P : Wall) (S : GaugeGroups.SimpleModel)
/-- Both endpoints must belong to the slab. A tangential link in either boundary plane may therefore be used. -/ def Slab (d : ℤ) {Y : Type} (F : Samples S → Y) : Prop := ∀ U V, (∀ x k, (0 ≤ P.rank x ∧ P.rank x ≤ 2*d) → (0 ≤ P.rank (next x k) ∧ P.rank (next x k) ≤ 2*d) → U x k = V x k) → F U = F V
variable {P} {N : ℕ} [NeZero N] (D : P.Grid N)  variable (F : C(Samples S,ℝ)) (t : ℝ)
private theorem Grid.local_copy (hf : P.Slab S D.d F) (q b o z) (hk : Ladder.front q (D.slot b o z)) : (D.wall q).Local S (fun U => F (P.read S o (D.place z.val b) U)) := by
  intro U V huv; apply hf; intro x k hx hy; have ax := D.inside q b o z hk x hx; have ay := D.inside q b o z hk (next x k) hy; let A := D.place z.val b; have hs (x : Sites) (k) : next (x+A) k = next x k+A := add_right_comm _ _ _
  cases o
  · exact huv (x+A) k ax (by rw [hs]; exact ay)
  · change (D.wall q).Zone ((D.wall q).rank (P.point x + A)) at ax; change (D.wall q).Zone ((D.wall q).rank (P.point (next x k) + A)) at ay; change P.back S (fun y => U (P.cut (y+A))) x k = P.back S (fun y => V (P.cut (y+A))) x k; by_cases h : P.rev k
    · rw [P.point_rev _ _ h] at ay; have he : next (P.point x - e (P.dir k) + A) (P.dir k) = P.point x + A := (by rw [hs]; unfold next e; rw [sub_add_cancel]); simp only [back,ContinuousMap.coe_mk,h,ite_true]; exact congrArg Inv.inv (huv _ (P.dir k) ay (by rw [he]; exact ax))
    · rw [P.point_fwd _ _ h] at ay; simp only [back,ContinuousMap.coe_mk,h,ite_false]; exact (huv _ (P.dir k) ax (by rw [hs]; exact ay))
theorem Grid.local_row (hf : P.Slab S D.d F) (q k b) (hk : Ladder.front q k) : (D.wall q).Local S (D.row S F t k b) := by
  intro U V huv; simp only [Grid.row,ContinuousMap.coe_mk]
  refine congrArg (t * ·) (Finset.sum_congr rfl ?_); intro c _; split
  · exact D.local_copy S F hf q b c.1 c.2 (by rwa [‹D.slot _ _ _ = k›]) U V huv
  rfl
theorem Grid.local_amp (hf : P.Slab S D.d F) (q p) : (D.wall q).Local S (Ladder.amp (D.row S F t) q p) := by intro U V huv; exact congrArg Real.exp (Finset.sum_congr rfl (by intro k hk; exact D.local_row S F t hf q k (p k) (Finset.mem_filter.mp hk).2 U V huv))
theorem Grid.cont_amp (q p) : Continuous (Ladder.amp (D.row S F t) q p) := (continuous_finsetSum _ fun k _ => (D.row S F t k (p k)).continuous).rexp
end  variable {P : Wall} {N : ℕ} [NeZero N] (D : P.Grid N) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
variable (F : C(Samples S,ℝ)) (t : ℝ)
def Grid.tilt (β : ℝ) := source S P.i P.j P.r β t F (fun c : D.Copies => P.branch S c.1 c.2.val)
theorem Grid.wall_zero : D.wall 0 = P := by simp [wall]
theorem Grid.row_zero (k b U) : D.row S F t k b (P.act S U) = D.row S F t (Ladder.turn 0 k) b U := by have h := D.row_flip S F t 0 k b U; rwa [D.wall_zero] at h
theorem Grid.tilt_flip (β U) : D.tilt S F t β (P.act S U) = D.tilt S F t β U := by unfold tilt; rw [D.folded,D.folded]; change P.log S β (P.act S U) + _ = P.log S β U + _; rw [P.log_act,Ladder.weight_flip _ 0 _ (D.row_zero S F t)]; rfl
/-- Alternate labels place both translates in their original orientation. The uniform pattern places a reflected pair at every base. -/ theorem Grid.partition_le (hf : P.Slab S D.d F) {β : ℝ} (hb : 0 ≤ β) : partition (ambient S) (fun U => tileLog S P.i P.j P.r β U + t * copies (fun (c : D.Copies) V => shift (G := S.model) (displaced P.i P.j D.T D.u c) (tileField S P.i P.j P.r V)) F U) ≤ partition (ambient S) (D.tilt S F t β) := by
  have h := Ladder.fold_partition (ambient S) (tileLog S P.i P.j P.r β) (D.row S F t)
    D.he (tileLog S P.i P.j P.r β).continuous (fun q => (D.wall q).act S)
    (fun q => (D.wall q).act_preserving S) (fun q => (D.wall q).log_act S β) (D.row_flip S F t) (translate P.i P.j S P.r D.u) (translate_preserves P.i P.j S P.hr D.u) (translate_log P.i P.j S P.hr D.u β) (D.weight_shift S F t)
  have h' := h (fun q p => (D.wall q).wilson_real S hb (fun U => Ladder.amp (D.row S F t) q p U - Ladder.amp (D.row S F t) q (Ladder.flipAt q p) U) ((D.cont_amp S F t q p).sub (D.cont_amp S F t q _)) (fun U V huv => congrArg₂ (·-·) (D.local_amp S F t hf q p U V huv) (D.local_amp S F t hf q _ U V huv))) D.alternate
  have he : ⇑(D.tilt S F t β) = _ := funext (D.folded S F t β); simp only [D.unfolded] at h'; rw [he]; exact h'
theorem Grid.tilt_positive (hf : P.Slab S D.d F) {β : ℝ} (hb : 0 ≤ β) (B : Samples S → ℂ) (hc : Continuous B) (hl : P.Local S B) : 0 ≤ ∫ U, B U * conj (B (P.act S U)) ∂(tiltedLaw (ambient S) (D.tilt S F t β)).1 := by have hl' := D.local_amp S F t hf 0 (fun _ => false); rw [D.wall_zero] at hl'; apply Ladder.tilted_positive (ambient S) (D.row S F t) D.he 0 (P.act S) (D.row_zero S F t) (tileLog S P.i P.j P.r β) _ (D.folded S F t β) B; exact P.wilson_positive S hb _ ((D.cont_amp S F t 0 _).smul hc) (fun U V huv => congrArg₂ (fun a : ℝ => fun b : ℂ => a • b) (hl' U V huv) (hl U V huv))
end YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  end  section  open scoped ComplexConjugate ComplexOrder  namespace YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  open Construction.NormalFamilies  section  variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℂ) (hm : Measurable W) (M : ℝ) (hb : ∀ x, ‖W x‖ ≤ M)
include hb in
private theorem bound_weight (F : C(X,ℂ)) (x) : ‖F x * W x‖ ≤ ‖F‖ * M := by rw [norm_mul]; exact mul_le_mul (F.norm_coe_le_norm x) (hb x) (norm_nonneg _) (norm_nonneg _)
include hm hb in
private theorem integrable_weight (F : C(X,ℂ)) : Integrable (fun x => F x * W x) μ := Integrable.of_bound (F.continuous.measurable.mul hm).aestronglyMeasurable _ (ae_of_all _ (bound_weight W M hb F))
/-- Put the bounded Borel test in the functional. The crossing weight then acts by continuous matrix coefficients, exactly as for continuous tests. -/ private def against : C(X,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous {
    toFun := fun F => ∫ x, F x * W x ∂μ, map_add' := fun F H => by
      simp only [ContinuousMap.add_apply,add_mul]; exact integral_add (integrable_weight μ W hm M hb F) (integrable_weight μ W hm M hb H),
    map_smul' := fun z F => by
      change (∫ x, (z * F x) * W x ∂μ) = z * ∫ x, F x * W x ∂μ
      simp only [mul_assoc,integral_const_mul] } M (fun F => by
        change ‖∫ x, F x * W x ∂μ‖ ≤ M * ‖F‖; rw [mul_comm]
        simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (bound_weight W M hb F)))
end  variable {ordinary : Bool} (P : Wall ordinary) (S : GaugeGroups.SimpleModel)
local instance : SecondCountableTopology S.D.G := S.secondCountable
private theorem paired (V : Half S → ℂ) (hV : P.Reads S V) (W : Half S → ℂ) (hm : Measurable W) (M : ℝ) (hb : ∀ U, ‖W U‖ ≤ M) (he : ∀ U, W U = V U * conj (V (P.reflect S U))) : P.Positive S 1 (against (base S) W hm M hb) := by intro F hF; let A := fun U => F U * V U; have ha : P.Reads S A := fun U Z h => congrArg₂ (· * ·) (hF U Z h) (hV U Z h); have eq (U) : OpenCylinder.sqPair (P.reflect S) F U * W U = A U * conj (A (P.reflect S U)) := (by simp only [OpenCylinder.sqPair,ContinuousMap.mul_apply,ContinuousMap.star_apply, ContinuousMap.comp_apply,Complex.star_def,A,he,map_mul]; ring); rw [one_mul]; change 0 ≤ ∫ U, OpenCylinder.sqPair (P.reflect S) F U * W U ∂base S; simp_rw [eq]; exact P.positive_pair S A ha (by simpa only [eq] using (integrable_weight (base S) W hm M hb (OpenCylinder.sqPair (P.reflect S) F)))
theorem wilson_borel {β : ℝ} (hb : 0 ≤ β) (F : Samples S → ℂ) (hf : Measurable F) (hM : ∃ M : ℝ, ∀ U, ‖F U‖ ≤ M) (hl : P.Local S F) : 0 ≤ ∫ U, Real.exp (P.log S β U) • (F U * conj (F (P.act S U))) ∂ambient S := by
  obtain ⟨M,hM⟩ := hM; let V := F ∘ P.cover S; let W := fun U => V U * conj (V (P.reflect S U)); have hv : Measurable V := hf.comp (P.cover S).continuous.measurable; have hm : Measurable W := hv.mul (Complex.continuous_conj.measurable.comp (hv.comp (P.reflect S).continuous.measurable)); have hB (U) : ‖W U‖ ≤ M*M := (by rw [show W U = V U * conj (V (P.reflect S U)) from rfl,norm_mul,Complex.norm_conj]; exact mul_le_mul (hM _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hM (P.cover S U)))); have hp := P.positive_density_of S hb (P.paired S V (P.reads_cover S hl) W hm (M*M) hB (fun _ => rfl)); specialize hp 1 (fun _ _ _ => rfl); rw [(show OpenCylinder.sqPair (P.reflect S) 1 = 1 by ext U; simp [OpenCylinder.sqPair]),mul_one] at hp; let H := fun U => Real.exp (P.log S β U) • (F U * conj (F (P.act S U))); have ht : Measurable H := (P.log S β).continuous.measurable.exp.smul (hf.mul (Complex.continuous_conj.measurable.comp (hf.comp (P.act S).continuous.measurable))); have e := integral_map (μ := base S) (P.cover_preserving S).measurable.aemeasurable ht.aestronglyMeasurable; rw [(P.cover_preserving S).map_eq] at e; change 0 ≤ ∫ U, H U ∂ambient S
  rw [e]; change 0 ≤ ∫ U, P.density S β U * W U ∂base S at hp; exact hp.trans_eq (integral_congr_ae (ae_of_all _ fun U => by simp only [W,V,H,density,weight,ContinuousMap.coe_mk,Function.comp_apply, P.cover_reflect,Complex.real_smul]))
end YangMills.Wilson.MomentLimits.PhaseWindow.Boundary.Wall  end  end  section  open MeasureTheory Filter Set  open scoped ComplexConjugate ComplexOrder Topology Classical  namespace YangMills.GaugeGroups.InfiniteLattice.Window  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable {a : ℝ} {Q : LatticeMirror a} {P : Wall}
structure Matches (Q : LatticeMirror a) (P : Wall) : Prop where
  normal : Q.cls.intNormal = P.normal
  factor : (Q.cls.realNormal ⬝ᵥ Q.cls.realNormal) * P.rise = 2
  level : (P.level:ℝ)*a = P.rise * Q.level
theorem Matches.axial (i : Fin 4) (q : ℤ) {t : ℝ} (ht : t = (q:ℝ)*(a/2)) : Matches (a:=a) ⟨.axial i,t,q,ht⟩ ⟨i,i,false,q,1,by decide⟩ := by subst t; constructor <;> simp [ReflectionClass.intNormal,Wall.normal,Wall.e,Wall.sign,Wall.rise,ReflectionClass.realNormal_dot_axial] <;> ring
theorem wall_exists (Q : LatticeMirror a) : ∃ P, Matches Q P := by
  obtain ⟨c,t,hc⟩ := Q
  cases c with
  | axial i => obtain ⟨q,hq⟩ := hc; exact ⟨_,Matches.axial (a:=a) i q hq⟩
  | diagonal i j hij s =>
    obtain ⟨q,rfl⟩ := hc; refine ⟨⟨i,j,decide (s=1),q,1,by decide⟩,?_⟩; constructor
    · rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp [ReflectionClass.intNormal,Wall.normal,Wall.sign,hij.ne,Wall.e]
    · { simp [Wall.rise,hij.ne,ReflectionClass.realNormal_dot_diagonal] }; · { simp [Wall.rise,hij.ne] }
def resize (P : Wall) (r : ℕ) (hr : 0 < r) : Wall := {P with r := r,hr := hr}
theorem Matches.resize {r : ℕ} (h : Matches Q P) (hr : 0 < r) : Matches Q (resize P r hr) := ⟨h.normal,h.factor,h.level⟩
theorem Matches.rank (h : Matches Q P) (x : Sites) : (P.rank x:ℝ)*a = P.rise * (Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val - Q.level) := by have hd : Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val = ((P.normal ⬝ᵥ x : ℤ) : ℝ) * a := (by rw [← h.normal]; simp [dotProduct,ReflectionClass.realNormal,latticePointHom,Finset.sum_mul,mul_assoc]); rw [hd,Wall.normal,add_dotProduct,smul_dotProduct,Wall.e,Wall.e,single_dotProduct,single_dotProduct]; simp only [Wall.rank,Wall.height,smul_eq_mul,Int.cast_sub,Int.cast_mul,one_mul]; linear_combination -h.level
theorem Matches.point (h : Matches Q P) (x : Sites) : Q.symmetry.pointMap (latticePointHom a x) = latticePointHom a (P.point x) := by
  apply Subtype.ext; change hyperplaneReflect _ _ _ = _
  rw [hyperplaneReflect,(show 2*(Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val - Q.level) / (Q.cls.realNormal ⬝ᵥ Q.cls.realNormal) = (P.rank x:ℝ)*a by
    rw [h.rank,div_eq_iff Q.cls.realNormal_dot_ne_zero]
    linear_combination -(Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val - Q.level) * h.factor)]; funext k
  change (x k:ℝ)*a - (P.rank x:ℝ)*a * (Q.cls.intNormal k:ℝ) = ((P.point x k:ℤ) : ℝ)*a; rw [h.normal]; simp only [Wall.point,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]; ring
theorem terminal_next (x : Sites) (k) : (forward a x k).terminal = latticePointHom a (next x k) := by change latticePointHom a x + axisStep a k = _; rw [next,map_add,latticePoint_step]
theorem Matches.rev (h : Matches Q P) (x k) (hr : P.rev k) : Q.symmetry.linkMap (forward a x k) = (forward a (P.point x - Wall.e (P.dir k)) (P.dir k)).opposite := by
  apply Link.ext
  · change Q.symmetry.pointMap (latticePointHom a x) = (forward a _ _).terminal; rw [h.point,terminal_next,next,Wall.e,sub_add_cancel]
  · exact show Q.symmetry.pointMap (forward a x k).terminal = latticePointHom a _ by rw [terminal_next,h.point,P.point_rev _ _ hr]
theorem Matches.fwd (h : Matches Q P) (x k) (hr : ¬ P.rev k) : Q.symmetry.linkMap (forward a x k) = forward a (P.point x) (P.dir k) := by exact Link.ext (h.point x) (by change Q.symmetry.pointMap (forward a x k).terminal = (forward a _ _).terminal; rw [terminal_next,terminal_next,h.point,P.point_fwd _ _ hr])
end  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable {a : ℝ} {P : Wall}
private def periodHom (P : Wall) (d : ℕ) : Sites →+ ZMod (4*d) where
  toFun x := (P.height x : ZMod (4*d))
  map_zero' := by simp [Wall.height]
  map_add' x y := by rw [P.height_add,Int.cast_add]
/-- Take a long displacement in the incoming period group H, and use for the bases just those periods at even slab heights. -/ theorem choose_grid (ha : a ≠ 0) (P : Wall) (H : AddSubgroup Sites) [H.FiniteIndex] {k : ℕ} (hk : 0 < k) : ∃ d : ℕ, k ≤ d ∧ 0 < d ∧ (d:ℤ) • P.normal ∈ H ∧ ∃ Q : AddSubgroup (LatticePoint a), Q.FiniteIndex ∧ let T := Q.comap (latticePointHom a); T ≤ H ∧ (d:ℤ) • P.normal ∉ T ∧ (2*(d:ℤ)) • P.normal ∈ T ∧ ∀ z ∈ T, 4*(d:ℤ) ∣ P.height z := by
  let d := H.index*k; have hi := Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := H)); have hd : 0 < d := Nat.mul_pos hi hk; have hu : (d:ℤ) • P.normal ∈ H := (by rw [natCast_zsmul]; unfold d; rw [mul_smul]; exact H.nsmul_index_mem _); letI : NeZero (4*d) := ⟨by positivity⟩; let T := H ⊓ (periodHom P d).ker; have ht : T.FiniteIndex := by unfold T; infer_instance
  have hT (z : Sites) : z ∈ T ↔ z ∈ H ∧ 4*(d:ℤ) ∣ P.height z := show z ∈ H ∧ ((P.height z : ℤ) : ZMod (4*d)) = 0 ↔ _ by rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,Nat.cast_ofNat]
  let f := latticePointHom a; have he : (T.map f).comap f = T := (by ext z; exact ⟨fun ⟨w,hw,he⟩ => latticePoint_injective ha he ▸ hw,fun hz => ⟨z,hz,rfl⟩⟩); have hs : (T.map f).FiniteIndex := AddSubgroup.FiniteIndex.map_of_surjective T (Construction.InfiniteLattice.latticePointHom_surjective a); refine ⟨d,Nat.le_mul_of_pos_left _ hi,hd,hu,T.map f,hs,show (T.map f).comap f ≤ H ∧ _ from ?_⟩; simp only [he,show latticePointHom a = f from rfl]; have hN (s : ℤ) : P.height (s • P.normal) = s*2 := (by simpa [show P.height 0 = 0 by simp [Wall.height]] using P.height_move 0 s); exact ⟨inf_le_left,(by rw [hT,hN]; exact fun h => (not_le.mpr (show (d:ℤ)*2 < 4*d by omega)) (Int.le_of_dvd (by positivity) h.2)),(by rw [hT,hN,mul_smul]; exact ⟨H.zsmul_mem hu _,dvd_of_eq (by ring)⟩),fun z hz => ((hT z).mp hz).2⟩
theorem rise_bounds (P : Wall) : 1 ≤ P.rise ∧ P.rise ≤ 2 := by unfold Wall.rise; split <;> decide
def grid_at {d m r : ℕ} (T : AddSubgroup Sites) (hd : 0 < d) (hr : 0 < r) (he : r = d*m) (ht : T.index ∣ r)
    (hl : ∀ z ∈ T, 4*(d:ℤ) ∣ P.height z) (hu : (2*(d:ℤ)) • P.normal ∈ T) : (resize P r hr).Grid (2*m*P.rise.toNat) where
  T := T
  d := d
  hd := by exact_mod_cast hd
  hw := by change 2*(r:ℤ)*P.rise = _; rw [he]; push_cast; rw [Int.toNat_of_nonneg (show 0 ≤ P.rise by have := rise_bounds P; omega)]; ring
  he := (even_two_mul _).mul_right _
  hdT := ht
  levels := hl
  twice := hu
end  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable [GaugeGroup] (h : datum.c = datum.d) (hs : datum.IsSimple) {a : ℝ} (ha : 0 < a)
local notation "S₀" => subject h hs
local notation "X" => Samples S₀
local instance : SecondCountableTopology (subject h hs).D.G := (subject h hs).secondCountable
variable {Q : LatticeMirror a} {P : Wall}
theorem local_links (D : Set AmbientSpace) {B : GaugeField a → ℂ} (hb : IsRegionMeasurable D B) (U V : X) (hUV : ∀ x k, forward a x k ∈ linksWithin D → U x k = V x k) : B ((chart h hs ha.ne').symm U) = B ((chart h hs ha.ne').symm V) := by let e := chart h hs ha.ne'; rw [← clip_action D hb,← clip_action D hb (e.symm V)]; apply congrArg B; exact clip_coordinates h hs ha.ne' D U V hUV
include ha in
theorem slab_rank (hm : Matches Q P) (x : Sites) {k d : ℕ} (hk : k ≤ d) (hl : Q.level ≤ Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val) (hu : Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val ≤ Q.level + k*a) : 0 ≤ P.rank x ∧ P.rank x ≤ 2*d := by
  have hp : 0 ≤ (P.rise:ℝ) := (by exact_mod_cast (show 0 ≤ P.rise by have := rise_bounds P; omega)); have he : (P.rise:ℝ) ≤ 2 := (by exact_mod_cast (rise_bounds P).2); have hu' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu) hp; rw [← hm.rank] at hu'; constructor
  · have h0 := mul_nonneg hp (sub_nonneg.mpr hl); rw [← hm.rank] at h0; exact_mod_cast nonneg_of_mul_nonneg_left h0 ha
  · suffices h1 : (P.rank x:ℝ)*a ≤ (2*d:ℝ)*a by exact_mod_cast (le_of_mul_le_mul_right h1 ha)
    apply hu'.trans; rw [← mul_assoc]; gcongr
end  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable [GaugeGroup] (h : datum.c = datum.d) (hs : datum.IsSimple) {a : ℝ} (ha : 0 < a)
local notation "S₀" => subject h hs
local notation "X" => Samples S₀
local instance : SecondCountableTopology (subject h hs).D.G := (subject h hs).secondCountable
variable {Q : LatticeMirror a} {P : Wall}
theorem chart_pull (hm : Matches Q P) (U : GaugeField a) : chart h hs ha.ne' (LatticeSymmetry.pullbackField Q.symmetry U) = P.back S₀ (chart h hs ha.ne' U) := by
  funext x k
  change toDatumGroup (U (Q.symmetry.linkMap (forward a x k))) = if P.rev k then (toDatumGroup (U (forward a (P.point x - Wall.e (P.dir k)) (P.dir k))))⁻¹
    else toDatumGroup (U (forward a (P.point x) (P.dir k)))
  split; · { rw [hm.rev x k ‹_›,U.property,map_inv] }; · { rw [hm.fwd x k ‹_›] }
theorem placement_eq (hm : Matches Q P) (o z) : placement h hs ha.ne' Q o z = P.branch S₀ o z := by cases o; · { rfl }; · { let e := chart h hs ha.ne'; let L : C(X,X) := shift (G := (subject h hs).model) z; apply ContinuousMap.ext; intro U; change chart h hs ha.ne' (LatticeSymmetry.pullbackField Q.symmetry (e.symm (L U))) = P.back S₀ (L U); rw [chart_pull h hs ha hm]; exact congrArg (P.back S₀) (e.apply_symm_apply _) }
theorem chart_act (hm : Matches Q P) (U : X) : (chart h hs ha.ne').symm (tileField S₀ P.i P.j P.r (P.act S₀ U)) = LatticeSymmetry.pullbackField Q.symmetry ((chart h hs ha.ne').symm (tileField S₀ P.i P.j P.r U)) := by apply (chart h hs ha.ne').injective; rw [chart_pull h hs ha hm,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,P.back_tile]
theorem slab_sample (hm : Matches Q P) (F : C(GaugeField a,ℝ)) {A : Set AmbientSpace} (hF : Measurable[regionSigma A] F) {k d : ℕ} (hk : k ≤ d) (hA : ∀ x ∈ A, Q.level ≤ Q.cls.realNormal ⬝ᵥ x ∧ Q.cls.realNormal ⬝ᵥ x ≤ Q.level + k * a) : P.Slab S₀ d (sampled h hs ha.ne' F) := by have hf : IsRegionMeasurable A (fun U => (F U : ℂ)) := Complex.continuous_ofReal.measurable.comp hF; intro U V huv; apply Complex.ofReal_injective; exact local_links h hs ha A hf U V fun x l hx => huv x l (slab_rank ha hm x hk (hA _ hx.1).1 (hA _ hx.1).2) (by have he := (show (forward a x l).terminal.val ∈ A from hx.2); rw [terminal_next] at he; exact slab_rank ha hm _ hk (hA _ he).1 (hA _ he).2)
theorem upper_local (hm : Matches Q P) {A : Set AmbientSpace} (hb : Bornology.IsBounded A) (hu : ∀ x ∈ A, Q.level ≤ Q.cls.realNormal ⬝ᵥ x) {B : GaugeField a → ℂ} (hB : IsRegionMeasurable A B) : ∃ k : ℕ, ∀ (r : ℕ) (hr : 0 < r), k ≤ r → (resize P r hr).Local S₀ (fun U => B ((chart h hs ha.ne').symm (tileField S₀ P.i P.j r U))) := by obtain ⟨M,hM⟩ := (hb.isCompact_closure.image (show Continuous (fun x : AmbientSpace => Q.cls.realNormal ⬝ᵥ x) from continuous_const.dotProduct continuous_id)).bddAbove; obtain ⟨k,hk⟩ := exists_nat_gt ((M-Q.level)/a); refine ⟨k,fun r hr hkr U V huv => ?_⟩; have hz (x : Sites) (hx : (latticePointHom a x).val ∈ A) : (resize P r hr).Zone ((resize P r hr).rank x) := (by have he : Q.cls.realNormal ⬝ᵥ (latticePointHom a x).val ≤ M := hM ⟨_,subset_closure hx,rfl⟩; obtain ⟨hl,ht⟩ := slab_rank ha hm x hkr (hu _ hx) (by linarith only [he,(div_lt_iff₀ ha).mp hk]); exact ⟨0,by rw [mul_zero,sub_zero]; exact ⟨hl,ht.trans (le_mul_of_one_le_right (by positivity) (rise_bounds P).1)⟩⟩); apply local_links h hs ha A hB; intro x l hx; have he := (show (forward a x l).terminal.val ∈ A from hx.2); rw [terminal_next] at he; exact huv x l (hz x hx.1) (hz _ he)
end  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable [GaugeGroup] {a : ℝ} (Q : LatticeMirror a)
private theorem mirror_twice (U : GaugeField a) : LatticeSymmetry.pullbackField Q.symmetry (LatticeSymmetry.pullbackField Q.symmetry U) = U := by have he (x : LatticePoint a) : Q.symmetry.pointMap (Q.symmetry.pointMap x) = x := Subtype.ext (Construction.InfiniteLattice.hyperplaneReflect_hyperplaneReflect Q.cls.realNormal_dot_ne_zero Q.level x); apply Subtype.ext; funext b; exact congrArg U.val (show Q.symmetry.linkMap (Q.symmetry.linkMap b) = b from Link.ext (he _) (he _))
/-- Replacing a lower test by its conjugate reflection leaves its quadratic expression unchanged pointwise. -/ theorem upper_test {H : Set AmbientSpace} (hh : Q.IsHalfSpace H) (B : GaugeField a → ℂ) (hc : Continuous B) (hl : IsLocalObservable B) (hb : IsRegionMeasurable H B) : ∃ C : GaugeField a → ℂ, Continuous C ∧ (∀ U, B U * LatticeMirror.conjReflect Q B U = C U * LatticeMirror.conjReflect Q C U) ∧ ∃ D : Set AmbientSpace, Bornology.IsBounded D ∧ (∀ x ∈ D, Q.level ≤ Q.cls.realNormal ⬝ᵥ x) ∧ IsRegionMeasurable D C := by
  obtain ⟨A,hA,hB⟩ := hl; have he : B ∘ clip (A ∩ H) = B := funext fun U => (congrArg B (clip_inter A H U)).trans ((clip_action A hB _).trans (clip_action H hb _)); have hm : IsRegionMeasurable (A ∩ H) B := he ▸ hc.measurable.comp (clip_meas _); have hd := hA.subset (inter_subset_left (s := A) (t := H)); rcases hh with rfl|rfl
  · exact ⟨B,hc,fun _ => rfl,_,hd,fun _ h => h.2,hm⟩
  · let C := LatticeMirror.conjReflect Q B; refine ⟨C,continuous_star.comp (hc.comp (continuous_pull _)),?_, _,Q.symmetry.isBounded_image Q.symmetry.continuous_toFun hd,?_,continuous_star.measurable.comp (hm.comp (pull_measurable _ _))⟩
    · { intro U; change B U * C U = C U * conj (conj (B (LatticeSymmetry.pullbackField Q.symmetry (LatticeSymmetry.pullbackField Q.symmetry U)))); rw [mirror_twice,starRingEnd_apply,starRingEnd_apply,star_star,mul_comm] }; · { rintro _ ⟨x,hx,rfl⟩; apply sub_nonneg.mp; exact (Construction.InfiniteLattice.dotProduct_hyperplaneReflect_sub Q.cls.realNormal_dot_ne_zero Q.level x).symm ▸ neg_nonneg.mpr (sub_nonpos.mpr hx.2) }
end  section  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable [GaugeGroup] (h : datum.c = datum.d) (hs : datum.IsSimple) {a : ℝ} (ha : 0 < a)
local notation "S₀" => subject h hs
local notation "X" => Samples S₀
local instance : SecondCountableTopology (subject h hs).D.G := (subject h hs).secondCountable
variable {Q : LatticeMirror a} {P : Wall}
theorem torus_positive (hm : Matches Q P) {N : ℕ} [NeZero N] (D : P.Grid N) (G : C(X,ℝ)) (hg : P.Slab S₀ D.d G) (t : ℝ) {β : ℝ} (hb : 0 ≤ β) (C : GaugeField a → ℂ) (hc : Continuous C) (hl : P.Local S₀ (fun U => C ((chart h hs ha.ne').symm (tileField S₀ P.i P.j P.r U)))) : 0 ≤ ∫ U, C U * LatticeMirror.conjReflect Q C U ∂(torusLaw h hs ha.ne' P.i P.j P.r (tiltedLaw (ambient S₀) (D.tilt S₀ G t β))).1 := by let e := chart h hs ha.ne'; let B (U : X) := C (e.symm (tileField S₀ P.i P.j P.r U)); have he : Continuous B := hc.comp (e.symm.continuous.comp (tileField_cont S₀ P.i P.j P.r)); let E := fun U => C U * LatticeMirror.conjReflect Q C U; rw [torus_mean h hs ha.ne' P.i P.j P.r _ E (show Continuous E from hc.mul (continuous_star.comp (hc.comp (continuous_pull Q.symmetry))))]; refine (D.tilt_positive S₀ G t hg hb B he hl).trans_eq (integral_congr_ae (ae_of_all _ fun U => ?_)); dsimp only [B]; rw [show e.symm (tileField S₀ P.i P.j P.r (P.act S₀ U)) = _ from chart_act h hs ha hm U]; rfl
end  open GaugeGroup  open Construction.InfiniteLattice (LatticePoint LatticeMirror LatticeSymmetry AmbientSpace latticePointHom ReflectionClass hyperplaneReflect Link linksWithin axisStep)  open Wilson.MomentLimits Wilson.MomentLimits.PhaseWindow Wilson.MomentLimits.PhaseWindow.Boundary  variable [GaugeGroup] (h : datum.c = datum.d) (hs : datum.IsSimple) {a : ℝ} (ha : 0 < a)
local notation "S₀" => subject h hs
local notation "X" => Samples S₀
local instance : SecondCountableTopology (subject h hs).D.G := (subject h hs).secondCountable
variable {Q : LatticeMirror a} {P : Wall}
include h hs ha in
/-- Slab comparison for every periodic balanced state. The finite tori respect one chosen mirror and the incoming period subgroup. -/ theorem periodic_fold {β : ℝ} (hb : 0 ≤ β) : FoldedComparison {ν : ProbabilityMeasure (GaugeField a) | IsPeriodicBalanced β ν.1} := fun Q k hk F hF A hA hm hsupp ν hν => by
  obtain ⟨⟨P,hP⟩, ⟨hν,H₀,hH₀,hτ⟩⟩ := wall_exists Q, (show IsPeriodicBalanced β ν.1 from hν); let H := H₀.comap (latticePointHom a); have hshift (z) (hz : z ∈ H) := hτ (latticePointHom a z) hz; obtain ⟨d,hk',hd,hu,J,hJ,ht,hun,h2,hlevels⟩ := choose_grid ha.ne' P H hk; let T := J.comap (latticePointHom a); have hi : 0 < T.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero; let m := d*T.index; obtain ⟨h₀, hdiv⟩ := (show 0 < m from Nat.mul_pos hd hi), (dvd_mul_left _ _ : T.index ∣ m); let r := fun n : ℕ => m*(n+1)^2; let t := fun n : ℕ => 1/((n:ℝ)+1); let G := sampled h hs ha.ne' ⟨F,hF⟩
  have hg := slab_sample h hs ha hP ⟨F,hF⟩ hm hk' hsupp; have hr (n) : 0 < r n := (by unfold r; positivity); let W (n) := resize P (r n) (hr n); let N (n : ℕ) := 2*(T.index*(n+1)^2)*P.rise.toNat; have hp : 0 < P.rise.toNat := (by have := rise_bounds P; omega); letI (n : ℕ) : NeZero (N n) := ⟨by unfold N; positivity⟩; let D (n : ℕ) : (W n).Grid (N n) := grid_at (P := P) (m := T.index*(n+1)^2) T hd (hr n) (mul_assoc d T.index _) (dvd_mul_of_dvd_left hdiv _) hlevels h2; have hcomp := folded_on_grid h hs ha.ne' hb (ν := ν) hν Q ⟨F,hF⟩ hA hm P.i P.j H hshift J ht ((d:ℤ) • P.normal) hu hun m h₀ hdiv; simp only [placement_eq h hs ha hP] at hcomp; exact hcomp (fun n => (D n).partition_le S₀ G (t n) hg hb) (by intro n; exact torus_symmetry h hs ha.ne' P.i P.j (r n) Q.symmetry ((D n).tilt S₀ G (t n) β) ((W n).act S₀) ((W n).act_preserving S₀) ((D n).tilt_flip S₀ G (t n) β) (chart_act h hs ha (hP.resize (hr n)))) (by intro B hB U hc hl hm'; obtain ⟨C,hC,he,S,hS,hs',hM⟩ := upper_test Q hB U hc hl hm'; obtain ⟨w,hw⟩ := upper_local h hs ha hP hS hs' hM; filter_upwards [(grid_radius h₀).eventually (eventually_ge_atTop w)] with n hn; simp only [he]; exact torus_positive h hs ha (hP.resize (hr n)) (D n) G hg (t n) hb C hC (hw _ (hr n) hn))
include h hs ha in
/-- Every periodic balanced state is reflection positive at all admissible mirrors. No ergodicity assumption is needed. -/ theorem periodic_balance_reflection {β : ℝ} (hb : 0 < β) (ν : ProbabilityMeasure (GaugeField a)) (hν : IsPeriodicBalanced β ν.1) : PhysicalReflection ν := reflection_of_windows h hs ha hb (fun _ hρ => hρ) (periodic_fold h hs ha hb.le) ν hν
