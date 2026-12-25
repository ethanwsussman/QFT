import Solution.Moments.Correlations.FactsOfAReflectionProof  import Solution.Continuum.Tests.ActionsOfMotionsAndTheSequencesOfTensorsOverTheUpperHalfSpace  import Solution.Response.Reflection.ContinuityOfTheLimitOfABoundedLatticeApproximationProof  set_option autoImplicit false
/-! On a separated product of boxes, integrate the mixed third derivative in each coordinate against products of the one-dimensional Taylor kernels. Multiplying by a fixed cutoff makes the kernels compactly supported C¹ tests. The tensor identity follows by applying Taylor's formula to one coordinate at a time. -/  section  open Filter MeasureTheory Set Topology  open scoped ContDiff  noncomputable section  namespace YangMills.Construction.LocalKernel  open TestFunctions
abbrev V := Fin 4 → ℝ
/-- Taylor kernel with one continuous derivative across zero. -/ def H (r : ℝ) := max r 0 ^ 2 / 2
lemma smoothH : ContDiff ℝ 1 H := by
  have hl (r : ℝ) (hr : r ≤ 0) : HasDerivWithinAt H (max r 0) (Iic 0) r := (by rw [max_eq_right hr]; exact (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr (fun x hx => by simp [H, max_eq_right (show x ≤ 0 from hx)]) (by simp [H, max_eq_right hr])); have hr (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt H (max r 0) (Ici 0) r := (by rw [max_eq_left hr]; have h := (hasDerivAt_pow 2 r).div_const 2; norm_num at h; exact h.hasDerivWithinAt.congr (fun x hx => by simp [H, max_eq_left (show 0 ≤ x from hx)]) (by simp [H, max_eq_left hr])); have hd (r : ℝ) : HasDerivAt H (max r 0) r := by rcases lt_trichotomy r 0 with h | rfl | h; · { exact (hl r h.le).hasDerivAt (Iic_mem_nhds h) }; · { exact ((hl 0 le_rfl).union (hr 0 le_rfl)).hasDerivAt (by simp) }; · { exact (hr r h.le).hasDerivAt (Ici_mem_nhds h) }
  rw [contDiff_one_iff_deriv]; exact ⟨fun x => (hd x).differentiableAt, by simp_rw [show deriv H = fun x => max x 0 from funext fun x => (hd x).deriv]; fun_prop⟩
/-- Taylor formula on an interval, with the first three boundary data zero. -/ lemma integral_H {f f₁ f₂ f₃ : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f₁ t) t) (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (h₂ : ∀ t, HasDerivAt f₂ (f₃ t) t) (hc : Continuous f₃) (hf : f (-1) = 0) (hf₁ : f₁ (-1) = 0) (hf₂ : f₂ (-1) = 0) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (∫ t in (-1:ℝ)..1, H (x-t) * f₃ t) = f x := by
  let F t := f t + (x-t)*f₁ t + ((x-t)^2/2)*f₂ t; have hh (t : ℝ) : HasDerivAt F (((x-t)^2/2)*f₃ t) t := by
    have hg := (hasDerivAt_id' t).const_sub x
    convert! ((h t).add (hg.mul (h₁ t))).add (((hg.pow 2).div_const 2).mul (h₂ t)) using 1
    norm_num; ring
  have hc' : Continuous fun t => H (x-t) * f₃ t := (smoothH.continuous.comp (continuous_const.sub continuous_id)).mul hc; rw [← intervalIntegral.integral_add_adjacent_intervals (hc'.intervalIntegrable (-1) x) (hc'.intervalIntegrable x 1)]; have hz : (∫ t in x..1, H (x-t) * f₃ t) = 0 := (by refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp); rw [uIcc_of_le hx.2]; intro t ht; simp [H,max_eq_right (sub_nonpos.2 ht.1)]); rw [hz,add_zero]; have hi : Continuous fun t => ((x-t)^2/2)*f₃ t := (by fun_prop); exact (intervalIntegral.integral_congr (by rw [uIcc_of_le hx.1]; intro t ht; simp [H,max_eq_left (sub_nonneg.mpr ht.2)])).trans ((intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) (hi.intervalIntegrable (-1) x)).trans (by simp [F,hf,hf₁,hf₂]))
section  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [DecidableEq ι]
/-- Iterate the integral over [-1, 1] in each listed coordinate. -/ def cube : List (ι) → ((ι → ℝ) → E) → (ι → ℝ) → E
  | [], f => f
  | i :: l, f => fun x => ∫ t in (-1:ℝ)..1, cube l f (Function.update x i t)
lemma cube_cont (l : List ι) {f : (ι → ℝ) → E} (hf : Continuous f) : Continuous (cube l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => simp only [cube]; refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _; exact ih.comp (show Continuous (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) from by fun_prop)
lemma cube_comp [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) (l : List (Fin 4)) {f : V → E} (hf : Continuous f) : cube l (fun x => L (f x)) = fun x => L (cube l f x) := by
  induction l with
  | nil => rfl
  | cons i l ih => funext x; simp only [cube,ih]; exact L.intervalIntegral_comp_comm (((cube_cont l hf).comp (show Continuous fun t : ℝ => Function.update x i t from by fun_prop)).intervalIntegrable _ _)
end
def three (i : Fin 4) (f : V → ℝ) := (partialDerivR4 i)^[3] f
def jet (l : List (Fin 4)) (f : V → ℝ) := l.foldl (fun g i => three i g) f
/-- Smooth functions supported in the middle three quarters of the box. -/ def short (a : V) (s : ℝ) (f : V → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ x ∈ tsupport f, ∀ i, |x i-a i| ≤ 3/4*s
variable {a : V} {s : ℝ} {f : V → ℝ}
lemma short.partial (hf : short a s f) (i : Fin 4) : short a s (partialDerivR4 i f) := by
  rw [(show partialDerivR4 i f = fun x => fderiv ℝ f x (Pi.single i 1) from
    funext fun x => ((hf.1.differentiable (by simp)) x).lineDeriv_eq_fderiv)]
  exact ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun x hx => hf.2 x (tsupport_fderiv_apply_subset ℝ (Pi.single i 1 : V) hx)⟩
lemma short.three (hf : short a s f) (i : Fin 4) : short a s (three i f) := ((hf.partial i).partial i).partial i
lemma affine_update (a x : V) (s : ℝ) (i : Fin 4) (t : ℝ) : HasDerivAt (fun r : ℝ => a + s • Function.update x i r) (s • Pi.single i (1:ℝ) : V) t := ((hasDerivAt_update x i t).const_smul s).const_add a
lemma recover_one (hf : short a s f) (hs : 0 < s) (i : Fin 4) (x : V) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : (∫ t in
    (-1:ℝ)..1, H (z-t) * (s^3 * three i f (a+s • Function.update x i t))) = f (a+s • Function.update x i z) := by
  let R (k : ℕ) (g : V → ℝ) (t : ℝ) := s^k * g (a+s • Function.update x i t); have hd (k) {g} (hg : short a s g) (t : ℝ) : HasDerivAt (R k g) (R (k+1) (partialDerivR4 i g) t) t := by
    have hh := hg.1.differentiable (by simp) (a+s • Function.update x i t)
    simpa only [R, map_smul, smul_eq_mul, pow_succ, mul_assoc,
      show partialDerivR4 i g (a+s • Function.update x i t) = fderiv ℝ g _ (Pi.single i 1) from hh.lineDeriv_eq_fderiv] using!
      (hh.hasFDerivAt.comp_hasDerivAt t (affine_update a x s i t)).const_mul (s^k)
  have he (k) {g} (hg : short a s g) : R k g (-1) = 0 := (by apply mul_eq_zero_of_right; refine image_eq_zero_of_notMem_tsupport fun h => ?_; have := hg.2 _ h i; simp [abs_of_pos hs] at this; linarith); simpa only [R, pow_zero,one_mul] using! integral_H (hd 0 hf) (hd 1 (hf.partial i)) (hd 2 ((hf.partial i).partial i)) (show Continuous (R 3 (three i f)) from continuous_const.mul ((hf.three i).1.continuous.comp (continuous_iff_continuousAt.mpr fun t => (affine_update a x s i t).continuousAt))) (he 0 hf) (he 1 (hf.partial i)) (he 2 ((hf.partial i).partial i)) hz
lemma cube_const {ι 𝕜 : Type} [DecidableEq ι] [RCLike 𝕜] {g : (ι → ℝ) → 𝕜} (l : List ι) (c : 𝕜) : cube l (fun x => c * g x) = fun x => c * cube l g x := by
  induction l with
  | nil => rfl
  | cons i l ih => funext x; simp only [cube,ih,intervalIntegral.integral_const_mul]
lemma cube_factor (l : List (Fin 4)) {i : Fin 4} (hi : i ∉ l) (g : V → ℝ) (p : ℝ → ℝ) : cube l (fun x => p (x i) * g x) = fun x => p (x i) * cube l g x := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.mem_cons,not_or] at hi; funext x; simp only [cube, ih hi.2, Function.update_of_ne hi.1, intervalIntegral.integral_const_mul]
/-- Each integration restores one coordinate of the original function. -/ lemma recover_list (hf : short a s f) (hs : 0 < s) (z x : V) (hz : ∀ i, z i ∈ Icc (-1:ℝ) 1) (l : List (Fin 4)) (hl : l.Nodup) : cube l (fun y => (∏ i ∈ l.toFinset, H (z i-y i)) * (s^(3*l.length) * jet l f (a+s • y))) x = f (a+s • l.toFinset.piecewise z x) := by
  induction l generalizing f x with
  | nil => rw [List.toFinset_nil,Finset.piecewise_empty]; simp [cube,jet]
  | cons i l ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl; have hni : i ∉ l.toFinset := (by simpa using hi); let q (y : V) := (∏ j ∈ l.toFinset, H (z j-y j)) * (s^(3*l.length) * jet l (three i f) (a+s • y))
    rw [cube,(show (fun y : V => (∏ j ∈ (i::l).toFinset, H (z j-y j)) * (s^(3*(i::l).length) * jet (i::l) f (a+s • y))) = fun y => H (z i-y i) * (s^3 * q y) by
      funext y; simp only [List.toFinset_cons,Finset.prod_insert hni, List.length_cons, Nat.mul_add, Nat.mul_one, pow_add, q, jet, List.foldl_cons]
      ring),cube_factor l hi _ (fun t => H (z i-t)),cube_const]
    simp_rw [(fun y => show cube l q y = three i f (a+s • l.toFinset.piecewise z y) from ih (hf.three i) y hL), ← Finset.update_piecewise_of_notMem _ z x hni, Function.update_self]; rw [List.toFinset_cons, Finset.piecewise_insert]; exact recover_one hf hs i _ (hz i)
end YangMills.Construction.LocalKernel  end  noncomputable section  namespace YangMills.Construction.LocalKernel  open TestFunctions C1Banach Bumps
/-- All one-point kernels live on the same compact unit cube. -/ def Q : TopologicalSpace.Compacts V := ⟨Set.pi univ (fun _ => Icc (-1:ℝ) 1),isCompact_univ_pi fun _ => isCompact_Icc⟩
/-- Real C¹ functions supported in the unit cube, with the C¹ norm. -/ abbrev Test := Supported Q
def sectionOf (x : Test) : c1Supported Q := x
def asTest (x : c1Supported Q) : Test := x
def point (x : V) : Test →L[ℝ] ℝ := LinearMap.mkContinuous (⟨⟨fun f => (sectionOf f).1 x,fun _ _ => rfl⟩,fun _ _ => rfl⟩ : Test →ₗ[ℝ] ℝ) 1 fun f => by simpa only [one_mul, Real.norm_eq_abs] using! abs_apply_le_norm (sectionOf f) x
def profile (y x : V) := cubeBump x * ∏ i, H (x i-y i)
lemma profile_smooth : ContDiff ℝ 1 (Function.uncurry profile) := by have hb' : ContDiff ℝ 1 cubeBump := cubeBump_smooth.of_le (by simp); exact (hb'.comp contDiff_snd).mul (contDiff_prod (f := fun i (p : V × V) => H (p.2 i-p.1 i)) fun i _ => smoothH.comp (by fun_prop))
def kernel (y : V) : Test := asTest ⟨profile y, by
    have hmap : ContDiff ℝ 1 (fun z : V => (y,z)) := by fun_prop
    have hs := profile_smooth.comp hmap
    exact hs, by
      have hmul : tsupport (profile y) ⊆ tsupport cubeBump := tsupport_mul_subset_left (g := fun x : V => ∏ i, H (x i-y i))
      exact hmul.trans cubeBump_support⟩
private lemma continuous_profile_partials : Continuous (fun p : V × V => fun j : Fin 4 => partialDerivR4 j (profile p.1) p.2) := by
  have hc := profile_smooth
  exact continuous_pi fun j => by rw [(show (fun p : V × V => partialDerivR4 j (profile p.1) p.2) = fun p => fderiv ℝ (Function.uncurry profile) p (0,Pi.single j 1) by
    funext p; obtain ⟨x,z⟩ := p; rw [← ((hc.differentiable (by norm_num)) (x,z)).lineDeriv_eq_fderiv]
    simp [lineDeriv, partialDerivR4, Function.uncurry])]; exact (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
private lemma continuous_test_of_jet {g : V → Test} {f : V × V → ℝ} {d : V × V → V} (hf : Continuous f) (hd : Continuous d) (h : ∀ x (y : Q), jetEmbedding Q (g x) y = (f (x,y), d (x,y))) : Continuous g := by have he : Continuous (fun p : V × Q => (p.1, (p.2 : V))) := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd); apply (jetEmbedding Q).isometry.isEmbedding.continuous_iff.mpr; apply ContinuousMap.continuous_of_continuous_uncurry; simp only [Function.uncurry, Function.comp_apply, h]; exact (hf.prodMk hd).comp he
/-- Uniform control of the kernel and its first partial derivatives on the cube. -/ theorem continuous_kernel : Continuous kernel := continuous_test_of_jet profile_smooth.continuous continuous_profile_partials (fun _ _ => rfl)
variable {a : V} {s : ℝ} {f : V → ℝ}
/-- Reverse the coordinates so the left fold agrees with iteratedPartial. -/ def axes := (List.finRange 4).reverse
def D (a : V) (s : ℝ) (f : V → ℝ) (y : V) := s^12 * jet axes f (a+s • y)
lemma short.jet (hf : short a s f) (l : List (Fin 4)) : short a s (jet l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.three i)
lemma D_continuous (hf : short a s f) : Continuous (D a s f) := continuous_const.mul ((hf.jet axes).1.continuous.comp (show Continuous fun y : V => a+s • y from by fun_prop))
def read (a : V) (s : ℝ) (f : V → ℝ) (y : V) := D a s f y • kernel y
/-- Point evaluations commute with integration in the Banach space of C¹ tests. -/ lemma recover (hs : 0 < s) (hf : short a s f) (x : V) : point x (cube axes (read a s f) 0) = f (a+s • x) := by
  have hc : Continuous (read a s f) := (D_continuous hf).smul continuous_kernel; rw [← congrFun (cube_comp (point x) axes hc) 0]; have he (y) : point x (read a s f y) = cubeBump x * ((∏ i, H (x i-y i)) * D a s f y) := (by change D a s f y * (cubeBump x * ∏ i, H (x i-y i)) = _; ring); simp_rw [he]; rw [cube_const]; dsimp only; have hx' (hx : f (a+s • x) ≠ 0) (i) : |x i| ≤ 3/4 := (by have hx'' := hf.2 _ (subset_tsupport _ hx) i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos hs] at hx''; nlinarith); by_cases hx : ∀ i, x i ∈ Icc (-1:ℝ) 1
  · have he' := recover_list hf hs x 0 hx axes (List.nodup_reverse.mpr (List.nodup_finRange 4))
    rw [show axes.toFinset = Finset.univ by simp [axes], Finset.piecewise_univ,
      show axes.length = 4 by simp [axes], show (3:ℕ)*4=12 from rfl] at he'
    unfold D; rw [he']
    open Classical in exact if hz : f (a+s • x) = 0 then (by simp [hz]) else (by rw [cubeBump_one x fun i => abs_le.mp (hx' hz i), one_mul])
  · rw [(show cubeBump x = 0 from image_eq_zero_of_notMem_tsupport fun h => hx fun i => cubeBump_support h i (mem_univ _)),zero_mul]; symm; by_contra h; exact hx fun i => abs_le.mp ((hx' h i).trans (by norm_num))
end YangMills.Construction.LocalKernel  namespace YangMills.Construction.LocalKernel  open TestFunctions Bumps ConfigSpace  variable {n : ℕ}  section  variable {ι : Type} [DecidableEq ι]
lemma cube_add {f g : (ι → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) (l : List ι) : cube l (fun z => f z + g z) = fun z => cube l f z + cube l g z := by
  induction l with
  | nil => rfl
  | cons i l ih => funext x; simp only [cube,ih]; have h : Continuous fun t : ℝ => Function.update x i t := (by fun_prop); exact intervalIntegral.integral_add (((cube_cont _ hf).comp h).intervalIntegrable _ _) (((cube_cont _ hg).comp h).intervalIntegrable _ _)
lemma cube_bound (l : List ι) {f : (ι → ℝ) → ℂ} {b : ℝ} (hf : ∀ y ∈ Set.pi univ (fun _ => Icc (-1:ℝ) 1), ‖f y‖ ≤ b) : ∀ x ∈ Set.pi univ (fun _ => Icc (-1:ℝ) 1), ‖cube l f x‖ ≤ 2^l.length*b := by
  induction l with
  | nil => simpa [cube] using hf
  | cons i l ih =>
    intro x hx; rw [cube,List.length_cons,pow_succ',mul_assoc]; have hu (t : ℝ) (ht : t ∈ uIoc (-1:ℝ) 1) : Function.update x i t ∈ Set.pi univ (fun _ => Icc (-1:ℝ) 1) := by rw [uIoc_of_le (by norm_num)] at ht; exact (Set.update_mem_pi_iff_of_mem hx).mpr fun _ => ⟨ht.1.le,ht.2⟩
    simpa only [show |(1:ℝ)-(-1)| = 2 by norm_num,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ih _ (hu t ht)
end
/-- A configuration integral is a single cube integral, grouped into four coordinates per point. -/ def coords (l : List (Fin n)) := l.flatMap fun i => axes.map (Prod.mk i)
def block (l : List (Fin n)) (f : Config n → ℂ) (x : Config n) := cube (coords l) (fun z => f (Function.curry z)) (Function.uncurry x)
lemma block_cons (i : Fin n) (l : List (Fin n)) (f : Config n → ℂ) (x : Config n) : block (i::l) f x = cube axes (fun y => block l f (Function.update x i y)) (x i) := by
  suffices ∀ r : List (Fin 4), ∀ y : V, cube (r.map (Prod.mk i) ++ coords l)
      (fun z => f (Function.curry z)) (Function.uncurry (Function.update x i y)) = cube r (fun v => block l f (Function.update x i v)) y by
    simpa only [Function.update_eq_self, block, coords, List.flatMap_cons] using this axes (x i)
  intro r
  induction r with
  | nil => exact fun _ => rfl
  | cons j r ih =>
    intro y; simp only [List.map_cons,List.cons_append,cube]; exact intervalIntegral.integral_congr (fun t _ => (by rw [← Function.uncurry_update_update,Function.update_self,Function.update_idem,ih]))
lemma block_bound (l : List (Fin n)) {f : Config n → ℂ} {b : ℝ} (hf : ∀ y, (∀ i, y i ∈ Q) → ‖f y‖ ≤ b) : ‖block l f 0‖ ≤ 16^l.length*b := by have h : (coords l).length = 4 * l.length := (by simp [coords, List.length_flatMap, Function.comp_def, show axes.length = 4 from rfl, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm]); rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← h]; exact cube_bound (coords l) (f := fun z => f (Function.curry z)) (fun z hz => hf _ fun i j _ => hz (i,j) trivial) _ (fun _ _ => by simp [Function.uncurry])
/-- A continuous multilinear form commutes with integrating its entries separately. -/ lemma block_set {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) (p : Fin n → V → E) (hp : ∀ i, Continuous (p i)) (l : List (Fin n)) (hl : l.Nodup) (x : Config n) : block l (fun y => T (fun j => p j (y j))) x = T (l.toFinset.piecewise (fun j => cube axes (p j) (x j)) (fun j => p j (x j))) := by
  induction l generalizing x with
  | nil => rw [List.toFinset_nil, Finset.piecewise_empty]; rfl
  | cons i l ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl; have hni : i ∉ l.toFinset := (by simpa using hi); let A := fun j => cube axes (p j) (x j); let u := l.toFinset.piecewise A (fun j => p j (x j))
    have he (y : V) : l.toFinset.piecewise (fun j => cube axes (p j) (Function.update x i y j))
        (fun j => p j (Function.update x i y j)) = Function.update u i (p i y) := funext fun j => by
      open Classical in exact if hj : j = i then (by simp [hj,hni,u]) else (by simp [Function.update_of_ne hj,u,A,Finset.piecewise])
    rw [block_cons,List.toFinset_cons,Finset.piecewise_insert]; have hstep : (fun y => block l (fun w => T (fun j => p j (w j))) (Function.update x i y)) = fun y => T (Function.update u i (p i y)) := funext fun y => (ih hL _).trans (congrArg T (he y)); simpa only [hstep] using! congrFun (cube_comp (T.toContinuousLinearMap u i) axes (hp i)) (x i)
/-- One mixed derivative, of total order 12n, suffices in every local estimate. -/ def power (n : ℕ) : MultiIndex n := fun _ _ => 3
def tens (f : Fin n → V → ℝ) (x : Config n) : ℂ := ∏ i, (f i (x i) : ℂ)
lemma derivative {a : V} {s : ℝ} {g : V → ℝ} (hg : short a s g) (f : Fin n → V → ℝ) (i : Fin n) (j : Fin 4) : coordPartial i j (tens (Function.update f i g)) = tens (Function.update f i (partialDerivR4 j g)) := by
  funext x; let b : ℂ := ∏ k ∈ Finset.univ.erase i, (f k (x k):ℂ); have hs (u : V → ℝ) (t : ℝ) : tens (Function.update f i u) (x+t • (Pi.single i (Pi.single j 1 : V) : Config n)) = b * (u (x i+t • Pi.single j 1) : ℂ) := by
    rw [tens,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; congr 1
    · exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    simp
  have hd : DifferentiableAt ℝ (fun t : ℝ => g (x i+t • Pi.single j 1)) 0 := (hg.1.differentiable (by simp) _).comp 0 (by fun_prop); unfold coordPartial lineDeriv; simp_rw [hs]; rw [deriv_const_mul_field,hd.hasDerivAt.ofReal_comp.deriv]; simpa only [zero_smul,add_zero] using! (hs (partialDerivR4 j g) 0).symm
lemma block_derivative {a : V} {s : ℝ} {g : V → ℝ} (hg : short a s g) (f : Fin n → V → ℝ) (i : Fin n) (l : List (Fin 4)) : l.foldr (fun j h => (coordPartial i j)^[3] h) (tens (Function.update f i g)) = tens (Function.update f i (jet l.reverse g)) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,ih]; have hj := hg.jet l.reverse; rw [show jet (j::l).reverse g = three j (jet l.reverse g) by simp [jet,List.foldl_append]]; exact show coordPartial i j (coordPartial i j (coordPartial i j _)) = _ by rw [derivative hj,derivative (hj.partial j),derivative ((hj.partial j).partial j)]; rfl
lemma derivative_all {a : Config n} {s : ℝ} {f : Fin n → V → ℝ} (hf : ∀ i, short (a i) s (f i)) : iteratedPartial (power n) (tens f) = tens (fun i => jet axes (f i)) := by
  let v := fun i => jet axes (f i); have H (l : List (Fin n)) (hl : l.Nodup) : l.foldr (fun i h => (List.finRange 4).foldr (fun j h => (coordPartial i j)^[3] h) h) (tens f) = tens (l.toFinset.piecewise v f) := by
    induction l with
    | nil => rw [List.toFinset_nil,Finset.piecewise_empty,List.foldr_nil]
    | cons i l ih => obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl; have hni : i ∉ l.toFinset := (by simpa using hi); rw [List.foldr_cons,ih hL,List.toFinset_cons,Finset.piecewise_insert]; have he : Function.update (l.toFinset.piecewise v f) i (f i) = l.toFinset.piecewise v f := (by rw [← show (l.toFinset.piecewise v f) i = f i from Finset.piecewise_eq_of_notMem _ _ _ hni, Function.update_eq_self]); have hh := block_derivative (hf i) (l.toFinset.piecewise v f) i (List.finRange 4); rwa [he] at hh
  have hfull := H _ (List.nodup_finRange n); rwa [List.toFinset_finRange,Finset.piecewise_univ] at hfull
lemma scaled_derivative {a : Config n} {s : ℝ} {f : Fin n → V → ℝ} (hf : ∀ i, short (a i) s (f i)) (y : Config n) : ((s^(12*n):ℝ):ℂ)*iteratedPartial (power n) (tens f) (a+s • y) = ((∏ i, D (a i) s (f i) (y i) : ℝ):ℂ) := by rw [derivative_all hf]; simp only [tens,D,Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_prod, pow_mul]; rfl
end YangMills.Construction.LocalKernel  end  open scoped ContDiff ENNReal  noncomputable section  namespace YangMills.Construction.LocalKernel  open TestFunctions Bumps ConfigSpace  variable {n : ℕ}
def envelope : ℝ := max 1 (⨆ y : Q, c1NormR4 (profile y))
def localConst := 32 * envelope
lemma localConst_nonneg : 0 ≤ localConst := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
abbrev Form (n : ℕ) := MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Test) ℂ
/-- The original real form restricted to a separated product of rescaled C¹ test spaces. -/ def LocalWitness (T : SmoothSepR4.smoothSepR4 n → ℝ) (P : PointSystem n) (L : ℝ) : Prop := ∃ A : Form n, (∀ w, ‖A w‖ ≤ L * ∏ i, ‖w i‖) ∧ ∀ (g : SmoothSepR4.smoothSepR4 n) (w : Fin n → Test), (∀ i x, (sectionOf (w i)).1 x = g.1 i (P.base i+P.scale • x)) → A w = (T g : ℂ)
def cost (c : ℝ) (a : ℕ) (G : ℝ) (P : PointSystem n) := max 1 c ^ n * G * max 1 (P.boxGap.toReal ^ (-(a:ℤ))) * P.scale ^ (-(n:ℤ))
def Admissible (T : SmoothSepR4.smoothSepR4 n → ℝ) (L : ℝ) (P : PointSystem n) (F : (Config n → ℂ) → ℂ) : Prop := ((∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → F (f+g) = F f + F g) ∧ ∀ (z : ℂ) f, ContDiff ℝ ∞ f → F (z • f) = z * F f) ∧ (∀ (f : Config n → ℂ) (b : ℝ), (∀ x, P.scale^(12*n) * ‖iteratedPartial (power n) f x‖ ≤ b) → ‖F f‖ ≤ localConst^n * L * b) ∧ ∀ g : SmoothSepR4.smoothSepR4 n, (∀ i, tsupport (g.1 i) ⊆ P.midBox i) → F (TestSpaces.tensorProdComplex g.1) = (T g : ℂ)
open scoped C1Banach
lemma envelope_bound {y : V} (hy : y ∈ Q) : ‖kernel y‖ ≤ envelope := by obtain ⟨M,hM⟩ := Q.isCompact.exists_bound_of_continuousOn continuous_kernel.continuousOn; exact le_max_of_le_right (le_ciSup (f := fun z : Q => c1NormR4 (profile z)) ⟨M,Set.forall_mem_range.mpr fun z => hM z z.2⟩ (⟨y,hy⟩ : Q))
def integrand (A : Form n) (P : PointSystem n) (f : Config n → ℂ) (y : Config n) : ℂ := (((P.scale^(12*n):ℝ) : ℂ) * iteratedPartial (power n) f (P.base+P.scale • y)) * A (fun i => kernel (y i))
/-- Construct the local functional by integrating the scaled derivative against the form on kernels. -/ lemma extend {T : SmoothSepR4.smoothSepR4 n → ℝ} {P : PointSystem n} {L : ℝ} (hL : 0 ≤ L) (hw : LocalWitness T P (2^n * L)) : ∃ F, Admissible T L P F := by
  obtain ⟨A,hA,hT⟩ := hw; let B := A.mkContinuous _ hA; let I := integrand A P; have hI {f : Config n → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (I f) := (by have hd := (TestSpaces.Elementary.contDiff_multiDeriv (power n) hf).continuous; have hs : Continuous (fun y : Config n => P.base+P.scale • y) := (by fun_prop); have ha : Continuous (fun y : Config n => fun i => kernel (y i)) := continuous_pi fun i => continuous_kernel.comp (continuous_apply i); exact ((continuous_const (y := ((P.scale^(12*n):ℝ) : ℂ))).mul (hd.comp hs)).mul (B.cont.comp ha)); refine ⟨fun f => block (List.finRange n) (I f) 0, ⟨@fun f g hf hg => ?_,?_⟩,?_,?_⟩
  · have he : I (f+g) = fun y => I f y + I g y := funext fun y => by simp only [I,integrand,iteratedPartial_add (power n) f g hf hg, Pi.add_apply,mul_add,add_mul]
    dsimp only; have hc : Continuous (Function.curry : (Fin n × Fin 4 → ℝ) → Config n) := continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j); rw [he]; exact congrFun (cube_add ((hI hf).comp hc) ((hI hg).comp hc) (coords (List.finRange n))) 0
  · intro z f hf; have he : I (z • f) = fun y => z * I f y := funext fun y => by simp only [I,integrand,iteratedPartial_smul (power n) z f hf, Pi.smul_apply,smul_eq_mul]; ring
    dsimp only; rw [he]; exact congrFun (cube_const (g := fun z => I f (Function.curry z)) (coords (List.finRange n)) z) 0
  · intro f b h; have hs := P.scale_pos; have hb' : 0 ≤ b := (by have := h 0; exact le_trans (mul_nonneg (pow_nonneg hs.le _) (norm_nonneg _)) this); have h' (y : Config n) (hy : ∀ i, y i ∈ Q) : ‖I f y‖ ≤ b * (2^n * L * envelope^n) := (by unfold I integrand; rw [norm_mul, norm_mul,Complex.norm_real, Real.norm_of_nonneg (by positivity)]; refine mul_le_mul (h _) ((hA _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (norm_nonneg _) hb'; simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (kernel (y i))) (fun i _ => envelope_bound (hy i))); exact (block_bound (List.finRange n) h').trans_eq (by rw [List.length_finRange,localConst, mul_pow, show (32:ℝ)=16*2 by norm_num,mul_pow]; ring)
  · intro g hg; let f := g.1; have hf (i) : short (P.base i) P.scale (f i) := ⟨(g.2.2 i).1,fun x hx j => by have := (ShellPieces.mem_closedBox_iff _ _ _).mp (hg i hx) j; linarith⟩; let p (i : Fin n) := read (P.base i) P.scale (f i); dsimp only
    rw [(show I (TestSpaces.tensorProdComplex g.1) = fun y => B (fun i => p i (y i)) by
      rw [(show TestSpaces.tensorProdComplex g.1 = tens f by funext x; simp [TestSpaces.tensorProdComplex,TestSpaces.tensorProd,tens,f])]; funext y; unfold I integrand; rw [scaled_derivative hf]; have hm := A.map_smul_univ (fun i => D (P.base i) P.scale (f i) (y i)) (fun i => kernel (y i))
      rw [Complex.real_smul] at hm; exact hm.symm),block_set B p (fun i => (D_continuous (hf i)).smul continuous_kernel)
      _ (List.nodup_finRange _) 0,List.toFinset_finRange,Finset.piecewise_univ]
    exact hT g _ fun i x => recover P.scale_pos (hf i) x
end YangMills.Construction.LocalKernel  end  end  noncomputable section  section  open Set  open scoped ENNReal ContDiff  namespace YangMills.Construction.Grid  open Bumps ConfigSpace  variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin n → Fin 4 → ℤ
abbrev Pair (n : ℕ) := Idx n × Idx n
def mesh (j : ℕ) : ℝ := PieceScales.dyadicScale j / 16
theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh PieceScales.dyadicScale; positivity
theorem mesh_scale (j : ℕ) : mesh j * (16 * 2 ^ j) = 1 := by unfold mesh PieceScales.dyadicScale; rw [zpow_neg, zpow_natCast]; field_simp
theorem mesh_le (j : ℕ) : mesh j ≤ 1 / 16 := div_le_div_of_nonneg_right (zpow_le_one_of_nonpos₀ (by norm_num) (by simp)) (by norm_num)
theorem mesh_succ (j : ℕ) : mesh j = 2 * mesh (j+1) := by simp only [mesh, PieceScales.dyadicScale, zpow_neg, zpow_natCast, pow_succ]; field_simp
def block (j : ℕ) (z : Fin 4 → ℤ) (y : Fin 4 → ℝ) := ∏ c, mollifiedIndicator (y c / mesh j - z c)
/-- At level j this asks for separation at least 2^(-j) between centres.
    The outer boxes extend only two mesh units from their centres. -/
def Good (z : Idx n) : Prop := ∀ i k, i ≠ k → ∃ c, 16 ≤ |z i c - z k c|
def factor (j : ℕ) : ℤ := if j = 0 then 1 else 2
def Overlap (j : ℕ) (p : Pair n) : Prop := ∀ i c, |p.1 i c - factor j * p.2 i c| ≤ 3
/-- Keep a fine box paired with an overlapping coarse box when the fine box
    is separated and the coarse box is not. Level zero uses the full second grid. -/
def Active (j : ℕ) (p : Pair n) : Prop := Good p.1 ∧ (j ≠ 0 → ¬Good p.2) ∧ Overlap j p
def activeIndices (n : ℕ) : Set (ℕ × Pair n) := {p | Active p.1 p.2}
def piece (j : ℕ) (p : Pair n) (x : Config n) : ℂ := ((∏ i, block j (p.1 i) (x i) : ℝ) : ℂ) * ((∏ i, block (j-1) (p.2 i) (x i) : ℝ) : ℂ)
def centre (j : ℕ) (z : Idx n) : Config n := fun i c => mesh j * z i c
def radius (j : ℕ) (z : Idx n) := max 0 (‖centre j z‖ - mesh j)
def Near (j : ℕ) (z : Idx n) (x : Config n) := ∀ i c, |x i c - mesh j * z i c| ≤ mesh j
def leibnizBase : ℝ := (2^12)^3 * (derivativeBound^4)^2
def leibnizConst (n : ℕ) := leibnizBase ^ n
def taylorConst (n : ℕ) := (5 ^ 5 * Real.exp 32) ^ n
def countConst (n : ℕ) := ((7 * 65 : ℝ) ^ 4) ^ n
end YangMills.Construction.Grid  namespace YangMills.Construction.ExtensionConstants  open ConfigSpace Grid Bumps LocalKernel
/-- The local estimate and the count of boxes contribute a fixed factor per point. No additional factorial is needed when extending the moments. -/ def extBase : ℝ := 8 * localConst * leibnizBase * (5^5 * Real.exp 32) * (7 * 65)^4
theorem extBase_pos : 0 < extBase := by unfold extBase localConst envelope leibnizBase derivativeBound; positivity
def extConst (n a : ℕ) : ℝ := 4 * 2 ^ a * extBase ^ n
end YangMills.Construction.ExtensionConstants  end  namespace YangMills.Construction.SeparatedBound
def SupportedSeparated {n : ℕ} (R d : ℝ) (X : TestSpaces.SepTupleOfCard n) : Prop := SmoothSepR4.SupportedInBalls R X.1 ∧ ENNReal.ofReal d ≤ SmoothSepR4.sepDist X.1
def sharpNormProd (M : ℝ) {n : ℕ} (X : TestSpaces.SepTupleOfCard n) : ℝ := ∏ i, TestFunctions.sharpNormR4 M (X.1 i)
end YangMills.Construction.SeparatedBound  namespace YangMills.Construction
def TestSpaces.onePointConst (k : ℕ) (C cBar : ℝ) : ℝ := C + cBar * (TestSpaces.weightIntegral k).toReal
namespace SeparatedPowerBound  open YangMills.Construction.TestSpaces hiding flatSchwartzSet weightedSeminorm  open YangMills.Construction.SeparatedBound
def powerBase (M : ℝ) (a : ℕ) (C : ℝ) : ℝ := 160 * M * ExtensionConstants.extBase * 2 ^ a * C
/-- Extend the full moments, treating the scalar one-point function separately. -/ def GrowthFromPowerSepBound : Prop := ∀ (M : ℝ) (a : ℕ) (C k cBar c : ℝ) (σ : SepTuple → ℝ), 1 ≤ M → 0 ≤ C → 0 ≤ k → |c| ≤ cBar → IsSepFunctional σ → (∀ X : SepTupleOfCard 1, σ ⟨1, X⟩ = c * ∫ u, X.1 0 u) → (∀ (n : ℕ), 2 ≤ n → ∀ d : ℝ, 0 < d → ∀ X : SepTupleOfCard n, SupportedSeparated 1 d X → |σ ⟨n, X⟩| ≤ (C * max 1 (d ^ (-(a : ℤ)))) ^ n * (n.factorial : ℝ) ^ k * sharpNormProd M X) → GrowthBound (max 12 (6 + a)) 8 (onePointConst (max 12 (6 + a)) (powerBase M a C) cBar) k σ
