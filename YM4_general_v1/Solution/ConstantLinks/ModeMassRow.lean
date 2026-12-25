import Solution.ConstantLinks.Helix  import Solution.ConstantLinks.ModeMatrix  import Solution.ConstantLinks.WilsonVertices  import Solution.ConstantLinks.WilsonAngular  import Solution.ConstantLinks.BlochRow  import Solution.ConstantLinks.TrialTrace  import Solution.ConstantLinks.HermitianPairing  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.Tower.ConstantProbe.Wilson  open YangMills.Construction.InfiniteLattice MassivePropagator  /-! The bulk differs from the chosen singular polynomial by the first trace word and a second-order coefficient vanishing quadratically. -/
def c (q : AmbientSpace) := Real.cos (q 0)
def d (q : AmbientSpace) := Real.cos (q 1)
def u (q : AmbientSpace) := Real.sin (q 0)^2
def v (q : AmbientSpace) := Real.sin (q 1)^2
def w (q : AmbientSpace) := c q + d q
def a2 (q : AmbientSpace) := 88/3 + 32/3*(c q*d q)
def a3 (q : AmbientSpace) := -32*(u q*d q + v q*c q)
def a4 (q : AmbientSpace) := 128*u q*v q
def bulk (z : ℝ) (q : AmbientSpace) := let G := resolvent z q
  (6+w q)*G + (8*c q*d q + 4*(w q)^2 + 8*w q)*G^2 + a3 q*G^3 + a4 q*G^4
theorem words (z : ℝ) (q : AmbientSpace) : quartic z q = a2 q * resolvent z q ^ 2 + a3 q * resolvent z q ^ 3 + a4 q * resolvent z q ^ 4 := by unfold quartic mixedQuartic a2 a3 a4 u v c d; ring
theorem bulk_diff (z : ℝ) (q : AmbientSpace) : bulk z q - quartic z q = (6+w q)*resolvent z q - (4*(2-w q)*(w q+4) - 8/3*(1-c q*d q))*resolvent z q^2 := by rw [words]; unfold bulk a2; ring
theorem w_bounds (q : AmbientSpace) : -2 ≤ w q ∧ w q ≤ 2 ∧ 2*(2-w q) ≤ latticeSymbol q := by unfold w c d latticeSymbol; rw [Fin.sum_univ_four]; have h (i) := abs_le.mp (Real.abs_cos_le_one (q i)); refine ⟨?_,?_,?_⟩ <;> linarith [h 0,h 1,h 2,h 3]
private theorem cosine_gap (q : AmbientSpace) : 0 ≤ 1-c q*d q ∧ 1-c q*d q ≤ 2-w q := by refine ⟨sub_nonneg.mpr (abs_le.mp (show |c q*d q| ≤ 1 by rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))).2, ?_⟩; unfold w c d; linarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (q 0))) (sub_nonneg.mpr (Real.cos_le_one (q 1)))]
theorem pointwise {z : ℝ} (hz : 0 ≤ z) (q : AmbientSpace) (hp : 0 < latticeSymbol q + z) : |bulk z q - quartic z q| ≤ 8*resolvent z q := by have hg : 0 < resolvent z q := (by rw [resolvent_eq]; positivity); obtain ⟨⟨hl,hu,hw⟩, he⟩ := w_bounds q, (show (latticeSymbol q + z)*resolvent z q = 1 by rw [resolvent_eq, mul_inv_cancel₀ hp.ne']); have h1 : 2*(2-w q)*resolvent z q ≤ 1 := (mul_le_mul_of_nonneg_right (show 2*(2-w q) ≤ latticeSymbol q + z by linarith) hg.le).trans_eq he; obtain ⟨h2, ⟨hcd, gap⟩⟩ := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (w q+4)*resolvent z q from mul_nonneg (by linarith) hg.le), cosine_gap q; rw [bulk_diff, abs_le]; exact ⟨(by linarith only [h2,mul_le_mul_of_nonneg_right hu hg.le,hg, mul_le_mul_of_nonneg_right (sub_nonneg.mp hcd) (sq_nonneg (resolvent z q))]), (by have h3 : 0 ≤ 4*(2-w q)*(w q+4) - 8/3*(1-c q*d q) := (by nlinarith only [gap,hu,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ w q+2 by linarith)]); linarith only [mul_nonneg h3 (sq_nonneg (resolvent z q)),mul_le_mul_of_nonneg_right hu hg.le])⟩
private theorem vertex_bounds (q : AmbientSpace) : |c q*d q| ≤ 1 ∧ |u q*d q + v q*c q| ≤ latticeSymbol q ∧ |u q*v q| ≤ latticeSymbol q^2 / 4 := by
  obtain ⟨hc, hd, hu, hv⟩ := (show |c q| ≤ 1 from Real.abs_cos_le_one _), (show |d q| ≤ 1 from Real.abs_cos_le_one _), (show 0 ≤ u q from sq_nonneg _), (show 0 ≤ v q from sq_nonneg _); have hs : u q + v q ≤ latticeSymbol q := (by apply le_trans _ (w_bounds q).2.2; unfold u v w c d; nlinarith [Real.sin_sq_add_cos_sq (q 0), Real.sin_sq_add_cos_sq (q 1), sq_nonneg (1 - Real.cos (q 0)), sq_nonneg (1 - Real.cos (q 1))]); refine ⟨by rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) hd,?_,?_⟩
  · { refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]; simpa only [mul_one] using (add_le_add (mul_le_mul_of_nonneg_left hd hu) (mul_le_mul_of_nonneg_left hc hv)).trans (by simpa only [mul_one] using hs : u q*1 + v q*1 ≤ latticeSymbol q) }; · { rw [abs_of_nonneg (mul_nonneg hu hv)]; nlinarith only [sq_nonneg (u q - v q), pow_le_pow_left₀ (add_nonneg hu hv) hs 2] }
/-- Reinstating a mass costs one extra propagator. Only two inverse powers have to be compared at the unshifted and shifted symbols. -/ private theorem high_word {r : ℕ} (hr : 2 ≤ r) {z l b a : ℝ} (hz : 0 < z) (hl : z ≤ l) (hb : 0 ≤ b) (ha : |a| ≤ b*l^(r-2)) : |a * l⁻¹ ^ r - a * (l+z)⁻¹ ^ r| ≤ (b*r*4) * (z*(l+z)⁻¹ ^ 3) := by
  have h0 : 0 < l := hz.trans_le hl; have h₁ := inv_anti₀ h0 (le_add_of_nonneg_right hz.le); obtain ⟨h₂, h⟩ := (show l⁻¹ ≤ 2*(l+z)⁻¹ by field_simp; linarith), abs_pow_sub_pow_le l⁻¹ (l+z)⁻¹ r
  rw [abs_of_pos (inv_pos.mpr h0),abs_of_pos (by positivity : 0 < (l+z)⁻¹), max_eq_left h₁,abs_of_nonneg (sub_nonneg.mpr h₁),
    show l⁻¹ - (l+z)⁻¹ = z*l⁻¹*(l+z)⁻¹ by field_simp <;> ring,
    show r-1 = r-2+1 by omega,pow_succ] at h
  rw [← mul_sub,abs_mul]; refine (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans ?_
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity : 0 ≤ b*r*z*(l+z)⁻¹)
  refine le_of_eq_of_le ?_ (hsq.trans_eq (by ring)); rw [inv_pow]; field_simp
/-- The three bounds from the second, third and fourth trace words. For R = 16 and S = −32 their sum is 1216. -/ def massCost (R S : ℝ) := 8*(|R/2-S/12|+|11*S/12|) + 12*|2*R| + 4*|2*(6*R+S)|
theorem massCost_nonneg (R S : ℝ) : 0 ≤ massCost R S := by unfold massCost; positivity
theorem high_diff (R S : ℝ) {z : ℝ} (hz : 0 < z) (q : AmbientSpace) (h : z ≤ latticeSymbol q) : |mixedQuartic R S 0 q - mixedQuartic R S z q| ≤ massCost R S * (z*resolvent z q^3) := by
  let a₂ := (R/2-S/12)*(c q*d q) - 11*S/12; let a₃ := -(2*R)*(u q*d q + v q*c q); let a₄ := 2*(6*R+S)*(u q*v q); have hexpand (t : ℝ) : mixedQuartic R S t q = a₂*resolvent t q^2 + a₃*resolvent t q^3 + a₄*resolvent t q^4 := (by unfold mixedQuartic a₂ a₃ a₄ c d u v; ring); obtain ⟨h₂,h₃,h₄⟩ := vertex_bounds q
  have g₂ := high_word (r:=2) (by decide) hz h (by positivity : 0 ≤ |R/2-S/12|+|11*S/12|) (a:=a₂) (by
    unfold a₂; rw [show (2:ℕ)-2 = 0 from rfl,pow_zero,mul_one]; exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h₂) le_rfl))
  have g₃ := high_word (r:=3) (by decide) hz h (abs_nonneg (2*R)) (a:=a₃) (by simpa [a₃,abs_mul] using mul_le_mul_of_nonneg_left h₃ (abs_nonneg (2*R)))
  have g₄ := high_word (r:=4) (by decide) hz h (by positivity : 0 ≤ |2*(6*R+S)|/4) (a:=a₄) (by unfold a₄; rw [abs_mul,show (4:ℕ)-2 = 2 from rfl]; exact (mul_le_mul_of_nonneg_left h₄ (abs_nonneg (2*(6*R+S)))).trans_eq (by ring))
  rw [hexpand, hexpand, resolvent_eq, resolvent_eq, add_zero, add_sub_add_comm, add_sub_add_comm]; exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₂ g₃)) g₄).trans (by unfold massCost; exact le_of_eq (by ring)))
/-- A single local estimate suffices, even when the mass is removed on an arbitrary subset of modes with lattice symbol at least z. -/ theorem bulk_bound {F : ℝ → AmbientSpace → ℝ} {R S A : ℝ} (hA : 0 ≤ A) (hF : ∀ t : ℝ, 0 ≤ t → ∀ q, 0 < latticeSymbol q + t → |F t q - mixedQuartic R S t q| ≤ A*resolvent t q) (z z' : ℝ) (q : AmbientSpace) (hz : 0 < z) (hz' : z' = z ∨ (z' = 0 ∧ z ≤ latticeSymbol q)) : |F z' q - mixedQuartic R S z q| ≤ 2*A*resolvent z q + massCost R S*(resolvent (z/2) q^2 - resolvent z q^2) := by
  -- A dyadic difference of squares controls the third power without another integral.
  have hsq : z*resolvent z q^3 ≤ resolvent (z/2) q^2 - resolvent z q^2 := by rw [resolvent_eq,resolvent_eq]; have hl := latticeSymbol_nonneg q; apply sub_nonneg.mp; field_simp; ring_nf; positivity
  have hcost := massCost_nonneg R S; refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hcost)); have hg := resolvent_pos hz q; rcases hz' with rfl|⟨rfl,h⟩
  · exact (hF _ hz.le q (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz)).trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) hg.le) (by positivity))
  · refine (abs_sub_le _ (mixedQuartic R S 0 q) _).trans (add_le_add ?_ (high_diff R S hz q h)); have hl := hz.trans_le h; refine (hF 0 le_rfl q (by simpa using hl)).trans ?_
    rw [mul_comm 2 A, mul_assoc, resolvent_eq, resolvent_eq, add_zero]; exact mul_le_mul_of_nonneg_left (by field_simp; linarith) hA
end YangMills.Construction.Tower.ConstantProbe.Wilson  namespace YangMills.Construction.RunningCouplingSlope.Helix  open scoped Real  open Topology Tower ColdStepAtMirrorFrames.GridBochner InfiniteLattice Tower.MassivePropagator Tower.ConstantProbe FlatMode  section  open Filter  section  open Set MeasureTheory  section  variable {J : Type} [Fintype J] [DecidableEq J]  /-! A finite, real-momentum criterion for UniformComparison. -/
omit [Fintype J] [DecidableEq J] in
theorem cellCorner_bounds {R : ℝ} (hR : 0 < R) {N : ℕ} [NeZero N] (k : J → ZMod N) (j : J) : -R ≤ cellCorner R N k j ∧ cellCorner R N k j < R := by have hs := cellSide_pos hR (NeZero.pos N); have hv : ((k j).val : ℝ) < N := (by exact_mod_cast ZMod.val_lt (k j)); have he := mul_lt_mul_of_pos_right hv hs; rw [natCast_mul_cellSide (NeZero.pos N)] at he; unfold cellCorner; exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
theorem left_sum_limit {R : ℝ} (hR : 0 < R) {F : (J → ℝ) → ℝ} (hF : Continuous F) : Tendsto (fun n : ℕ => cellSide R (n + 1) ^ Fintype.card J * ∑ k : J → ZMod (n + 1), F (cellCorner R (n + 1) k)) atTop (𝓝 (∫ y in halfOpenBox J R, F y)) := tagged_riemann_sum_tendsto hR hF (cellCorner R) (by
  intro N _ k; have h := cellCorner_bounds hR k
  exact ⟨fun j _ => ⟨(h j).1,(h j).2.le⟩, fun j => ⟨le_rfl, le_add_of_nonneg_right (cellSide_pos hR (NeZero.pos N)).le⟩⟩)
end
noncomputable def grid (m : ℕ) [NeZero m] (F : AmbientSpace → ℝ) : ℝ := ((m : ℝ)^4)⁻¹ * ∑ u : Fin 4 → ZMod m, F (cellCorner Real.pi m u)
theorem grid_limit {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop) {F : AmbientSpace → ℝ} (hF : Continuous F) : Tendsto (fun n => grid (m n) F) atTop (𝓝 (brillouinAverage F)) := by
  have h := left_sum_limit Real.pi_pos hF
  have he : (∫ y in halfOpenBox (Fin 4) Real.pi, F y) = ∫ y in Set.Icc (fun _ : Fin 4 => -Real.pi) (fun _ => Real.pi), F y := by rw [halfOpenBox, volume_pi, setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc]
  rw [he] at h; have hm' : Tendsto (fun n => m n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hm; apply (((h.comp hm').const_mul ((2 * Real.pi)^4)⁻¹)).congr'; filter_upwards with n; have hmn : 0 < m n := NeZero.pos _; simp only [Function.comp_apply, Nat.sub_add_cancel hmn, Fintype.card_fin, grid, cellSide]; field_simp
  have hs (u v : ℕ) [NeZero u] [NeZero v] (e : u = v) : (∑ k : Fin 4 → ZMod u, F (cellCorner Real.pi u k)) = (∑ k : Fin 4 → ZMod v, F (cellCorner Real.pi v k)) := (by subst v; rfl); exact hs _ _ (Nat.sub_add_cancel hmn)
end  /-! Reduce the uniform comparison to the correction from the bordered blocks. The finite-grid estimate here needs no separate spin-error hypothesis. -/
def BulkMass (z : ℝ) (μ : AmbientSpace → ℝ) : Prop := ∀ q, μ q = z ∨ μ q = 0 ∧ z ≤ latticeSymbol q
abbrev Momentum (N : ℕ) := Fin 4 → ZMod N
noncomputable def modeMean (m : ℕ) [NeZero m] (F : Momentum m → ℝ) : ℝ := ((m : ℝ)^4)⁻¹ * ∑ p, F p
theorem modeMean_bounded (m : ℕ) [NeZero m] {F : Momentum m → ℝ} {b : ℝ} (hF : ∀ q, |F q| ≤ b) : |modeMean m F| ≤ b := by have hm := NeZero.pos m; unfold modeMean Momentum; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹)]; refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hF i))) (by positivity)).trans_eq ?_; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (by positivity)]
noncomputable def finiteBulk (μ : AmbientSpace → ℝ) (q : AmbientSpace) := Wilson.bulk (μ q) q
section MixedGrid
variable {F : ℝ → AmbientSpace → ℝ} {R S A : ℝ} (hA : 0 ≤ A) (hF : ∀ t : ℝ, 0 ≤ t → ∀ q, 0 < latticeSymbol q + t →
    |F t q - mixedQuartic R S t q| ≤ A*resolvent t q)
include hA hF
theorem bulk_grid_error (m : ℕ) [NeZero m] {z : ℝ} (hz : 0 < z) {μ : AmbientSpace → ℝ} (hμ : BulkMass z μ) : |grid m (fun q => F (μ q) q) - grid m (mixedQuartic R S z)| ≤ 2*A * grid m (resolvent z) + Wilson.massCost R S * (grid m (fun q => resolvent (z/2) q ^ 2) - grid m (fun q => resolvent z q ^ 2)) := by
  unfold grid; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹)]; exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Wilson.bulk_bound hA hF z _ _ hz (hμ (cellCorner Real.pi m i))))) (by positivity)).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring)
/-- The error is uniform in the mass. At fixed mass only the four smooth comparison functions pass to an integral. The mass choice may vary on every grid. -/ theorem uniform_mixed_grid : ∃ B : ℝ, ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ (m : ℕ → ℕ) [∀ n, NeZero (m n)], Tendsto m atTop atTop → ∀ᶠ n in atTop, ∀ μ, BulkMass z μ → |grid (m n) (fun q => F (μ q) q) - brillouinAverage (mixedQuartic R S z)| ≤ B := by
  obtain ⟨C,hC⟩ := powerBounds_holds; let D := 2*C + 1/(16*Real.pi^2)*Real.log 2; let K := Wilson.massCost R S; refine ⟨2*A*C + K*D + 1, fun z hz hz1 m _ hm => ?_⟩; have hG := continuous_resolvent hz; have hq : Continuous (mixedQuartic R S z) := (by unfold mixedQuartic; fun_prop); have hhalf := half_pos hz; have h₃ := ((grid_limit hm ((continuous_resolvent hhalf).pow 2)).sub (grid_limit hm (hG.pow 2))).const_mul K; have h₄ := ((grid_limit hm hq).sub_const (brillouinAverage (mixedQuartic R S z))).abs; obtain ⟨hp, ⟨hc,hmain⟩⟩ := (((grid_limit hm hG).const_mul (2*A)).add h₃).add h₄, hC z hz; have hh := (abs_le.mp ((hC _ hhalf).2 (by linarith))).2; rw [show 1/(z/2) = 2*(1/z) by field_simp, Real.log_mul (by norm_num) (by positivity)] at hh; have hd : brillouinAverage (fun q => resolvent (z/2) q^2) - brillouinAverage (fun q => resolvent z q^2) ≤ D := by unfold D; linarith! only [hh,(abs_le.mp (hmain hz1)).1]
  filter_upwards [(hp.eventually (gt_mem_nhds (a := 2*A*C + K*D + 1) (by
    rw [sub_self, abs_zero, add_zero]
    exact lt_add_of_le_of_pos (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) (mul_le_mul_of_nonneg_left hd (Wilson.massCost_nonneg R S))) one_pos)))] with n hy μ hμ
  exact (abs_sub_le _ (grid (m n) (mixedQuartic R S z)) _).trans ((add_le_add (bulk_grid_error hA hF (m n) hz hμ) le_rfl).trans hy.le)
end MixedGrid
/-- The unknown data are now only the determinant decomposition and the per-coarse-mode bound. The mass may be chosen anew on every finite lattice. -/ def BorderedCorrection (a : ℝ) (L : ℕ) [NeZero L] : Prop := ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
    let z := (((L : ℝ)^k)⁻¹)^2; ∃ (μ : AmbientSpace → ℝ) (E : Momentum (2*L^n) → ℝ), BulkMass z μ ∧ (∀ p, |E p| ≤ B) ∧ response a L k n = grid (2 * L^(n+k)) (finiteBulk μ) + modeMean (2 * L^n) E
/-- Only the two terms of the bulk error and the quartic main term need to pass to an integral. The correction stays bounded on each grid. -/ theorem uniform_of_bordered {a : ℝ} {L : ℕ} [NeZero L] (hL : 1 < L) (h : BorderedCorrection a L) : UniformComparison a L := by obtain ⟨⟨B,hB⟩, ⟨C,hC⟩⟩ := h, uniform_mixed_grid (F := Wilson.bulk) (R := 16) (S := -32) (by norm_num : (0:ℝ) ≤ 8) (fun _ hz => Wilson.pointwise hz); refine ⟨B+C,fun k hk => ?_⟩; let z := (((L : ℝ)^k)⁻¹)^2; have hz : 0 < z := (by unfold z; positivity); have hz1 : z ≤ 1 := (by have hl : (1:ℝ) ≤ L := (by exact_mod_cast hL.le); exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl))); let m := fun n : ℕ => 2 * L^(n+k); filter_upwards [hB k hk,hC z hz hz1 m (show Tendsto m atTop atTop from (grows hL).comp (tendsto_add_atTop_nat k))] with n hn hy; obtain ⟨μ,E,hμ,hE,hr⟩ := hn; rw [hr,add_comm,add_sub_assoc]; exact (abs_add_le _ _).trans (add_le_add (modeMean_bounded (2*L^n) hE) (hy μ hμ))
/-! Centered alias enumeration on the two left-corner grids. The coarse label is the remainder of the fine label on division by N. -/
def mom (N : ℕ) (k : Momentum N) : AmbientSpace := cellCorner π N k
def Pauli.aliasPoint {m : ℕ} (q : Fin 4 → Fin m → ℝ) (i : Alias m) : AmbientSpace := fun μ => q μ (i μ)
def freq (r : ℕ) (p : AmbientSpace) (i : Alias (2*r+1)) : AmbientSpace := fun μ => branch r p μ (i μ)
variable {N m : ℕ} [NeZero N] [NeZero m]
theorem mom_box (k : Momentum N) : ∀ μ, -π ≤ mom N k μ ∧ mom N k μ < π := cellCorner_bounds Real.pi_pos k
private def momentumDigit (n : ℕ) [NeZero n] : ZMod n ≃ Fin n := ⟨fun x => ⟨x.val, ZMod.val_lt x⟩, fun x => x.val, ZMod.natCast_zmod_val, fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)⟩
def aliasEquiv (N m : ℕ) [NeZero N] [NeZero m] : Momentum N × Alias m ≃ Momentum (N*m) :=
  let digit := (Equiv.prodComm (ZMod N) (Fin m)).trans <| ((Equiv.refl (Fin m)).prodCongr (momentumDigit N)).trans <|
        finProdFinEquiv.trans <| (finCongr (Nat.mul_comm m N)).trans (momentumDigit (N*m)).symm
  (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => ZMod N) (fun _ => Fin m)).symm.trans ((Equiv.refl (Fin 4)).arrowCongr digit)
theorem mom_alias (r : ℕ) (p : Momentum N) (i : Alias (2*r+1)) : mom (N*(2*r+1)) (aliasEquiv N (2*r+1) (p,i)) = freq r (mom N p) i := by have := NeZero.pos N; funext μ; change -π + (((aliasEquiv N (2*r+1) (p,i)) μ).val : ℝ) * (2*π/(N*(2*r+1):ℕ)) = (-π + ((p μ).val : ℝ) * (2*π/N) + ((i μ).val-(r:ℝ))*(2*π)) / (↑(2*r+1:ℕ):ℝ); have hv := congrArg Fin.val ((momentumDigit (N*(2*r+1))).apply_symm_apply ((finCongr (Nat.mul_comm (2*r+1) N)) (finProdFinEquiv (i μ, momentumDigit N (p μ))))); change ((aliasEquiv N (2*r+1) (p,i)) μ).val = (p μ).val + N * (i μ).val at hv; rw [hv]; push_cast; field_simp; ring
theorem sum_alias (N : ℕ) [NeZero N] (r : ℕ) (F : AmbientSpace → ℝ) : ∑ k : Momentum (N*(2*r+1)), F (mom _ k) = ∑ p : Momentum N, ∑ i, F (freq r (mom N p) i) := by rw [← Equiv.sum_comp (aliasEquiv N (2*r+1)) (fun k => F (mom _ k)), Fintype.sum_prod_type]; simp only [mom_alias]
end  /-! Match the mass convention in the grid comparison to a single alias. At the zone boundary the central cell includes its left endpoint. -/
noncomputable def centralMass (m : ℕ) (q : AmbientSpace) : ℝ := open Classical in
  if (∀ μ, -π ≤ (m : ℝ)*q μ ∧ (m : ℝ)*q μ < π) ∨ latticeSymbol q < (m:ℝ)⁻¹^2
  then (m:ℝ)⁻¹^2 else 0
theorem central_ok (m : ℕ) : BulkMass ((m:ℝ)⁻¹^2) (centralMass m) := by
  intro q; unfold centralMass
  split; · { exact Or.inl rfl }; · { rename_i h; exact Or.inr ⟨rfl, le_of_not_gt (fun hw => h (.inr hw))⟩ }
/-- The flat Laplacian is the squared direction for every alias family. -/ theorem symbol_direction {m : ℕ} (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ‖direction q i‖^2 = (m:ℝ)^2 * latticeSymbol (Pauli.aliasPoint q i) := by rw [EuclideanSpace.norm_sq_eq,latticeSymbol,Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; change ‖FlatMode.slope m (ph (q μ (i μ)))‖^2 = (m:ℝ)^2 * (2 - 2 * Real.cos (q μ (i μ))); rw [slope_norm,mul_pow,ph,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs, sq_abs,mul_pow,Real.sin_sq_eq_half_sub,two_mul (q μ (i μ) / 2),add_halves]; ring
theorem central_iff (r : ℕ) {p : AmbientSpace} (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (i : Alias (2*r+1)) : (∀ μ, -π ≤ (↑(2*r+1:ℕ):ℝ)*freq r p i μ ∧ (↑(2*r+1:ℕ):ℝ)*freq r p i μ < π) ↔ i = center r := by
  simp only [freq,scaled_branch]; constructor
  · intro h; funext μ; apply Fin.ext; change (i μ).val = r; by_contra hn; rcases lt_or_gt_of_ne hn with h'|h'
    · { nlinarith [(show ((i μ).val : ℝ)+1 ≤ r by exact_mod_cast h'), Real.pi_pos,(h μ).1,(hp μ).2] }; · { nlinarith [(show (r:ℝ)+1 ≤ (i μ).val by exact_mod_cast h'), Real.pi_pos,(h μ).2,(hp μ).1] }
  · rintro rfl; simpa [center] using hp
theorem central_value (r : ℕ) {p : AmbientSpace} (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (i : Alias (2*r+1)) : centralMass (2*r+1) (freq r p i) = if i = center r then (↑(2*r+1:ℕ):ℝ)⁻¹^2 else 0 := by
  simp only [centralMass, central_iff r hp]; by_cases h : i = center r
  · simp [h]
  obtain ⟨hh, hv⟩ := (branch_frequencies r hp).block.high i h, (show ‖direction (branch r p) i‖^2 = (↑(2*r+1:ℕ):ℝ)^2 * latticeSymbol (freq r p i) from symbol_direction (branch r p) i); have hx : (↑(2*r+1:ℕ):ℝ)⁻¹^2 ≤ latticeSymbol (freq r p i) := (by rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity), mul_comm, ← hv]; nlinarith); simp only [h, false_or, if_neg (not_lt.mpr hx), if_false]
end YangMills.Construction.RunningCouplingSlope.Helix  namespace YangMills.Construction.Tower.ConstantProbe.Wilson  open YangMills.Construction.InfiniteLattice WilsonTrace MassivePropagator Matrix  /-! Match the mixed trace polynomial of the 6 by 6 block to Wilson.bulk. -/
def lp (q : AmbientSpace) : ℂ := 4 * Complex.I * Real.sin (q 0)
def lr (q : AmbientSpace) : ℂ := 4 * Complex.I * Real.sin (q 1)
def left (q : AmbientSpace) : ℂ := (c q : ℂ) + Complex.I * Real.sin (q 0)
def right (q : AmbientSpace) : ℂ := (d q : ℂ) + Complex.I * Real.sin (q 1)
def leftInv (q : AmbientSpace) : ℂ := (c q : ℂ) - Complex.I * Real.sin (q 0)
def rightInv (q : AmbientSpace) : ℂ := (d q : ℂ) - Complex.I * Real.sin (q 1)
theorem phase_product (q : AmbientSpace) : (2*(1+left q)*(1+rightInv q)) * (2*(1+leftInv q)*(1+right q)) = 16*(1 + (c q : ℂ))*(1 + (d q : ℂ)) := by have aux (t : ℝ) : (1 + (Real.cos t : ℂ) + Complex.I * Real.sin t) * (1 + (Real.cos t : ℂ) - Complex.I * Real.sin t) = 2 * (1 + (Real.cos t : ℂ)) := (by have e : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := (by exact_mod_cast Real.sin_sq_add_cos_sq t); rw [← sq_sub_sq, mul_pow, Complex.I_sq]; linear_combination e); unfold left rightInv leftInv right c d; exact Eq.trans (b := 4 * ((1 + (Real.cos (q 0) : ℂ) + Complex.I * Real.sin (q 0)) * (1 + (Real.cos (q 0) : ℂ) - Complex.I * Real.sin (q 0))) * ((1 + (Real.cos (q 1) : ℂ) + Complex.I * Real.sin (q 1)) * (1 + (Real.cos (q 1) : ℂ) - Complex.I * Real.sin (q 1)))) (by ring) (by rw [aux,aux]; ring)
def logJet {ι : Type} [Fintype ι] (g : ℂ) (W : Jet (Matrix ι ι ℂ)) : ℂ := (-g)/4 * trace W.xxyy + g^2/8 * word2 W - g^3/12 * word3 W + g^4/16 * word4 W
def calculatedJet (q : AmbientSpace) := Angular.jet (lp q) (lr q) (c q : ℂ) (d q : ℂ) (left q) (leftInv q) (right q) (rightInv q)
/-- In the mixed trace only the diagonal blocks of the quartic term contribute. -/ theorem wilsonJet_value (z : ℝ) (q : AmbientSpace) : logJet (resolvent z q) (calculatedJet q) = (bulk z q : ℂ) := by
  have hh (t : ℝ) : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := (by exact_mod_cast Real.sin_sq_add_cos_sq t); have hs (s : ℝ) : (4 * Complex.I * s)^2 = -16 * (s : ℂ)^2 := (by rw [mul_pow,mul_pow,Complex.I_sq]; ring); obtain ⟨h₂,h₃,h₄⟩ := Angular.trace_words (lp q) (lr q) (c q:ℂ) (d q:ℂ) (left q) (leftInv q) (right q) (rightInv q)
  rw [logJet,(show trace (calculatedJet q).xxyy = -24-4*(c q:ℂ)-4*(d q:ℂ) by
    simp only [calculatedJet,Angular.jet,trace_fromBlocks]; simp [Matrix.trace,Matrix.diag,Angular.fourth0,Angular.fourth1, Fin.sum_univ_three,left,right,leftInv,rightInv]
    ring),calculatedJet,h₂,h₃,h₄,phase_product]
  unfold bulk w a3 a4 c d u v lp lr; push_cast; simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos]; rw [hs,hs]; linear_combination -4 * (resolvent z q : ℂ)^2 * hh (q 0) -4 * (resolvent z q : ℂ)^2 * hh (q 1)
end YangMills.Construction.Tower.ConstantProbe.Wilson  namespace WilsonJacobi  open Topology  variable {ι : Type}  section  open Matrix WilsonTrace Filter YangMills.Construction.Tower.ConstantProbe.Wilson
noncomputable abbrev E := WilsonTrace.Edge ℂ
variable [Fintype ι] [DecidableEq ι]
theorem trace_jacobi (g : ℂ) (W : Jet (M ι)) : trace (mixedJac (g • 1) W.x W.y ((2:ℂ) • W.xx) ((2:ℂ) • W.yy) W.xy ((2:ℂ) • W.xxy) ((2:ℂ) • W.xyy) ((4:ℂ) • W.xxyy)) = -16 * logJet g W := by unfold logJet mixedJac word2 word3 word4; simp only [Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,Matrix.smul_mul, Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc, trace_add,trace_sub,trace_neg,trace_smul,smul_eq_mul]; rw [trace_mul_comm W.xxy W.y,trace_mul_cycle W.x W.xy W.y,trace_mul_cycle W.xy W.x W.y, trace_mul_cycle W.y W.xy W.x,trace_mul_cycle W.xx W.y W.y, trace_mul_cycle W.y W.xx W.y,Matrix.mul_assoc W.y W.x W.x, ← trace_mul_cycle (W.x*W.x) W.y W.y]; ring
noncomputable def mixedLog (U : ℝ → ℝ → M ι) : ℝ := deriv (deriv (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)) 0
end  section  open HelixRank WilsonTrace YangMills.Construction.Tower.ConstantProbe.Wilson  variable [Fintype ι] [DecidableEq ι]  /-! The h⁴ scaling of the physical derivatives cancels the relative site density h⁻⁴. The edge determinant carries the factor −1/2. -/
theorem scaled_twice (a h : ℝ) (f : ℝ → ℝ) : deriv (deriv (fun x => a * f (h*x))) 0 = (a*h^2) * deriv (deriv f) 0 := by have e : deriv (fun x => f (h*x)) = fun x => h * deriv f (h*x) := funext fun x => deriv_comp_mul_left h f x; rw [deriv_const_mul_field',e,deriv_const_mul_field,deriv_const_mul_field, deriv_comp_mul_left h (deriv f),smul_eq_mul,mul_zero]; ring
noncomputable def physical (h : ℝ) (U : ℝ → ℝ → M ι) (p : Plane) : ℝ := (-1/(2*h^4)) * Real.log ‖(U (h*p.1) (h*p.2)).det‖
theorem physical_mixed (h : ℝ) (hh : h ≠ 0) (U : ℝ → ℝ → M ι) : mixed (physical h U) = -(1/2:ℝ) * mixedLog U := by let F := fun x y => Real.log ‖(U x y).det‖; let G := fun x => deriv (deriv (F x)) 0; have e : (fun x => deriv (deriv (fun y => physical h U (x,y))) 0) = fun x => (-1/(2*h^4) * h^2) * G (h*x) := (by exact funext fun x => scaled_twice _ _ (F (h*x))); unfold mixed; rw [e, scaled_twice _ h G]; change _ * mixedLog U = _; field_simp
end  open Filter Matrix HelixRank  open scoped Matrix.Norms.L2Operator  open WilsonTrace (Jet)  /-! Exact bidegree harmonics of the active pair of links. A plaquette contains two occurrences of each active link, so the angular dependence in each variable lies in the span of 1, sin(t)cos(t), sin(t)^2. -/
def s (t : ℝ) : ℂ := ((Real.sin (2*t)/2 : ℝ) : ℂ)
def r (t : ℝ) : ℂ := ((Real.sin t ^ 2 : ℝ) : ℂ)
def ds (t : ℝ) : ℂ := Real.cos (2*t)
def dr (t : ℝ) : ℂ := Real.sin (2*t)
theorem s_der (t : ℝ) : HasDerivAt s (ds t) t := by have h := (((hasDerivAt_id' t).const_mul 2).sin.div_const 2); exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun x : ℝ => Real.sin (2*x)/2) (Real.cos (2*t)) t by simpa using! h)
theorem r_der (t : ℝ) : HasDerivAt r (dr t) t := by have h : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (Real.sin (2*t)) t := (by simpa [Real.sin_two_mul, mul_assoc] using! (Real.hasDerivAt_sin t).pow 2); exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
theorem ds_der : HasDerivAt ds 0 0 := by have h : HasDerivAt (fun x : ℝ => Real.cos (2*x)) 0 0 := (by simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul 2).cos); simpa only [map_zero] using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h
theorem dr_der : HasDerivAt dr 2 0 := by simpa [dr] using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (show HasDerivAt (fun x : ℝ => Real.sin (2*x)) 2 0 by simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul 2).sin)
def line (a p b : M ι) (t : ℝ) : M ι := a + s t • p + r t • b
def dline (p b : M ι) (t : ℝ) : M ι := ds t • p + dr t • b
theorem line_zero (a p b : M ι) : line a p b 0 = a := by simp [line,s,r]
theorem dline_zero (p b : M ι) : dline p b 0 = p := by simp [dline,ds,dr]
theorem line_two (a p b : M ι) : Two (line a p b) (dline p b) ((2:ℂ) • b) := ⟨(Eventually.of_forall fun t i j => by simpa [line,dline,smul_eq_mul] using! (((s_der t).mul_const (p i j)).const_add (a i j)).add ((r_der t).mul_const (b i j))), @fun i j => (by simpa [dline,smul_eq_mul] using! (ds_der.mul_const (p i j)).add (dr_der.mul_const (b i j)))⟩
def harmonics [DecidableEq ι] (a : ℂ) (W : Jet (M ι)) (x : ℝ) := line (line (a • 1) W.x W.xx x) (line W.y W.xy W.xxy x) (line W.yy W.xyy W.xxyy x)
theorem line_scaled (a p b : M ι) (x : ℝ) : (2:ℂ) • line a p b x = line ((2:ℂ) • a) ((2:ℂ) • p) ((2:ℂ) • b) x := by simp only [line,smul_add]; rw [smul_comm (2:ℂ) (s x), smul_comm (2:ℂ) (r x)]
variable [Fintype ι] [DecidableEq ι]
theorem harmonic_unit {a : ℂ} (ha : a ≠ 0) : IsUnit (a • (1 : M ι)).det := by rw [det_smul,det_one,mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)
/-- Three second-order Taylor expansions determine the mixed response. A, B and C are the value and the first two y derivatives at y = 0. -/ theorem mixedLog_jet {a : ℂ} (ha : a ≠ 0) (W : Jet (M ι)) (A B C A' B' C' : ℝ → M ι) (U V : ℝ → ℝ → M ι) (hA : Two A A' ((2:ℂ) • W.xx)) (hB : Two B B' ((2:ℂ) • W.xxy)) (hC : Two C C' ((4:ℂ) • W.xxyy)) (hA₀ : A 0 = a • 1) (hA₁ : A' 0 = W.x) (hB₀ : B 0 = W.y) (hB₁ : B' 0 = W.xy) (hC₀ : C 0 = (2:ℂ) • W.yy) (hC₁ : C' 0 = (2:ℂ) • W.xyy) (hx : ∀ᶠ x in 𝓝 (0:ℝ), Two (U x) (V x) (C x) ∧ U x 0 = A x ∧ V x 0 = B x) :
    mixedLog U = -16 * (YangMills.Construction.Tower.ConstantProbe.Wilson.logJet a⁻¹ W).re := by
  have hi : (a • (1 : M ι))⁻¹ = a⁻¹ • (1 : M ι) := (by apply Matrix.inv_eq_right_inv; rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]); rw [mixedLog, mixedJac_eq _ _ _ _ _ _ _ _ _ U V hA hB hC (show IsUnit (A 0).det by rw [hA₀]; exact harmonic_unit ha) hx, hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, hi, trace_jacobi]; simp [Complex.mul_re]
theorem harmonic_mixed {a : ℂ} (ha : a ≠ 0) (W : Jet (M ι)) : mixedLog (harmonics a W) = -16 * (YangMills.Construction.Tower.ConstantProbe.Wilson.logJet a⁻¹ W).re := by let V x := dline (line W.y W.xy W.xxy x) (line W.yy W.xyy W.xxyy x); have hC := line_two ((2:ℂ) • W.yy) ((2:ℂ) • W.xyy) ((2:ℂ) • W.xxyy); rw [smul_smul, show (2:ℂ)*2 = 4 by norm_num] at hC; exact mixedLog_jet ha W _ _ _ _ _ _ _ V (line_two (a • 1) W.x W.xx) (line_two W.y W.xy W.xxy) hC (line_zero _ _ _) (dline_zero _ _) (line_zero _ _ _) (dline_zero _ _) (line_zero _ _ _) (dline_zero _ _) (Eventually.of_forall fun x => ⟨by rw [← line_scaled]; exact line_two _ _ _,line_zero _ _ _,dline_zero _ _⟩)
theorem smooth_s : ContDiff ℝ 5 s := Complex.ofRealCLM.contDiff.comp (f:=fun t : ℝ => Real.sin (2*t)/2) (by fun_prop)
theorem smooth_r : ContDiff ℝ 5 r := Complex.ofRealCLM.contDiff.comp (f:=fun t : ℝ => Real.sin t ^ 2) (by fun_prop)
theorem physical_smooth (h : ℝ) {a : ℂ} (ha : a ≠ 0) (W : Jet (M ι)) : ContDiffAt ℝ 4 (physical h (harmonics a W)) 0 := by let U := fun p : Plane => harmonics a W (h*p.1) (h*p.2); have hu : ContDiffAt ℝ 4 U 0 := (by obtain ⟨hs, hr⟩ := (show ContDiff ℝ 4 s from smooth_s.of_le (by norm_num)), (show ContDiff ℝ 4 r from smooth_r.of_le (by norm_num)); unfold U harmonics line; fun_prop); have hd : IsUnit (U 0).det := (by simpa only [U,harmonics,Prod.fst_zero,Prod.snd_zero,mul_zero,line_zero] using harmonic_unit (ι := ι) ha); exact contDiffAt_const.mul ((smooth_logDet hd 4).comp 0 hu)
end WilsonJacobi  section  open scoped Real  namespace FlatMode  open Finset YangMills.Construction.PeriodicLattice  section  open YangMills.Construction YangMills.Construction.Tower YangMills.Construction.RunningCouplingSlope.Helix  variable {L n k m : ℕ}  /-! All aliases of an allowed momentum have the same restriction to the coarse torus. -/
theorem level_offset (hL : 0 < L) (j : ℕ) (z : Fin 4 → ℤ) : (offsetSite (0 : Vertex L n k j) z).toSublattice (levelDepth k 0) = offsetSite (0 : Vertex L n k 0) (fun μ => ((L^j : ℕ) : ℤ) * z μ) := by have he : levelDepth k 0 = levelDepth k j + ↑j := (by unfold levelDepth; omega); apply Subtype.ext; rw [YangMills.SharedProofs.coe_toSublattice hL (show levelDepth k j ≤ levelDepth k 0 by omega)]; simp only [offsetSite,zero_add,AddSubgroup.val_finsetSum]; refine sum_congr rfl fun μ _ => ?_; rw [mul_comm,mul_smul,natCast_zsmul,AddSubgroup.coe_zsmul,AddSubgroup.coe_zsmul, CubeAverages.coe_pow_nsmul_unitStep hL j he]
theorem mom_period (N : ℕ) [NeZero N] (p : Momentum (2*N)) (μ : Fin 4) : ph (mom _ p μ) ^ (2*N) = 1 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [ph_pow,(show ((2*N : ℕ):ℝ) * mom _ p μ = (((p μ).val:ℝ) - N) * (2*π) by
    change ((2*N : ℕ):ℝ) * (-π + ((p μ).val:ℝ) * (2*π/((2*N:ℕ):ℝ))) = _; push_cast
    field_simp; ring),ph]
  rw [(show Complex.I * (↑((((p μ).val:ℝ)-N)*(2*π)) : ℂ) = ((((p μ).val:ℤ) - N : ℤ):ℂ) * (2*π*Complex.I) by push_cast; ring),Complex.exp_int_mul_two_pi_mul_I]
def gridBranch (m : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin m) : ℝ := (p μ + ((i.val : ℝ) - ↑(m/2 : ℕ)) * (2*π)) / m
theorem gridBranch_eq (r : ℕ) (p : Fin 4 → ℝ) : gridBranch (2*r+1) p = branch r p := by funext μ i; unfold gridBranch branch; rw [show (2*r+1)/2 = r by omega]
theorem grid_frequencies (hL : Conventions.IsAdmissibleBlockingFactor L) (k : ℕ) (p : Momentum (2 * L^n)) : let q := gridBranch (L^k) (mom _ p)
    (∃ a : Alias (L^k), Frequencies a q) ∧ ∀ μ b, ph (q μ b) ^ (L^k) = ph (mom _ p μ) := by
  have : NeZero L := ⟨hL.pos.ne'⟩; have hf (m : ℕ) (hm : Odd m) : (∃ a : Alias m, Frequencies a (gridBranch m (mom _ p))) ∧ ∀ μ b, ph (gridBranch m (mom _ p) μ b) ^ m = ph (mom _ p μ) := (by obtain ⟨r,rfl⟩ := hm; rw [gridBranch_eq]; exact ⟨⟨_,branch_frequencies r (mom_box p)⟩,branch_phase r _⟩); exact hf (L^k) hL.1.pow
end  open Matrix HelixRank  open scoped Matrix.Norms.L2Operator  variable {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι]  /-! A rank-b factorization of the central mass in normalized alias coordinates and its uniform flat inverse test. -/
def lowInsert (b : Type) [DecidableEq b] (a : ι) : Matrix (b × ι) b ℂ := Matrix.of fun i c => if i = (c,a) then 1 else 0
def lowFactor (b : Type) [DecidableEq b] (d : ι → Edge) (a : ι) : Matrix (b × ι) b ℂ := (scale (d a) : ℂ)⁻¹ • lowInsert b a
theorem lowFactor_bound (d : ι → Edge) (a : ι) : ‖lowFactor b d a‖ ≤ 1 := by rw [lowFactor,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]; exact mul_le_one₀ (inv_le_one_of_one_le₀ (scale_ge _)) (norm_nonneg _) (iso_bound (show (lowInsert b a)ᴴ * lowInsert b a = 1 by ext i j; simp [Matrix.mul_apply,lowInsert,Matrix.one_apply,apply_ite star,eq_comm]))
omit [Fintype ι] in
theorem lowFactor_mass (d : ι → Edge) (a : ι) : lowFactor b d a * (lowFactor b d a)ᴴ = diagonal fun i => if i.2 = a then ((scale (d i.2):ℂ)^2)⁻¹ else 0 := by
  ext ⟨i,u⟩ ⟨j,v⟩; by_cases h : u = a
  · subst u; by_cases hv : v = a
    · { subst v; simp [Matrix.mul_apply,lowFactor,lowInsert,diagonal_apply,ite_mul,mul_ite,apply_ite star, eq_comm,sq] }; · { simp [Matrix.mul_apply,lowFactor,lowInsert,hv,Ne.symm hv] }
  · simp [Matrix.mul_apply,lowFactor,lowInsert,h,diagonal_apply]
def bareDiagonal (b : Type) [DecidableEq b] (d : ι → Edge) : Matrix (b × ι) (b × ι) ℂ := diagonal fun i => (‖weightedD d i.2‖:ℂ)^2
def middle (m : ℕ) [NeZero m] : Alias m := fun _ => ⟨m/2,by have := NeZero.ne m;omega⟩
theorem middle_eq (r : ℕ) : middle (2*r+1) = center r := funext fun μ => by apply Fin.ext; change (2*r+1)/2 = r; omega
/-- The central mass turns the weighted Laplacian into the identity on the low alias. On every other alias the existing lower bound suffices. -/
theorem lowFactor_grid {m : ℕ} [NeZero m] (hm : Odd m) (p : Fin 4 → ℝ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) : let d := direction (gridBranch m p); let U := lowFactor b d (middle m)
    let M := bulkBlock (bareDiagonal b d) U Uᴴ; IsUnit M.det ∧ ‖M⁻¹‖ ≤ 2 := by
  obtain ⟨r,rfl⟩ := hm; rw [gridBranch_eq,middle_eq]; dsimp only [bulkBlock,bareDiagonal]; rw [lowFactor_mass,diagonal_add,← diagonal_one,fromBlocks_diagonal]; apply matrix_fields (by norm_num); intro x; apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp; rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]; refine sum_le_sum fun i _ => ?_; rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _) _ 2; simp only [Matrix.toEuclideanLin,Matrix.toLpLin_apply,mulVec_diagonal,norm_mul,← mul_assoc]; apply le_mul_of_one_le_left (norm_nonneg _); rcases i with ⟨c,i⟩ | c
  · simp only [Sum.elim_inl]; split_ifs with he
    · { rw [← Complex.ofReal_pow,normD,← Complex.ofReal_pow,scale_sq, ← Complex.ofReal_inv,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs, ← one_div,← add_div,add_comm _ (1:ℝ),div_self (by positivity)]; norm_num }; · { rw [add_zero,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact (branch_frequencies r hp).high_norm i he }
  · norm_num
end FlatMode  namespace YangMills.Construction.RunningCouplingSlope.Helix  open HelixRank Matrix FlatMode Tower PeriodicLattice TheStatementsProvedTogether  variable {L n k N : ℕ}  /-! Verified Fourier coordinates for the actual top lattice, in the same centered momenta that enter the determinant sum. -/
theorem mom_separate [NeZero N] {p q : Momentum N} (h : p ≠ q) : ∃ μ, ph (mom N p μ) ≠ ph (mom N q μ) := by by_contra! he; apply h; funext μ; have hv := ph_injective (mom_box p μ) (mom_box q μ) (he μ); change -π + (↑(p μ).val : ℝ)*(2*π/N) = -π + (↑(q μ).val : ℝ)*(2*π/N) at hv; have := NeZero.pos N; have h' := mul_right_cancel₀ (show 2*π/(N:ℝ) ≠ 0 by positivity) (add_left_cancel hv); exact ZMod.val_injective N (by exact_mod_cast h')
noncomputable def topIndex (L n k : ℕ) [NeZero L] : Momentum (2*L^n) ≃ Vertex L n k k := by letI := Fintype.ofFinite (Vertex L n k k); apply Fintype.equivOfCardEq; rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]; change Nat.card (Momentum (2*L^n)) = Nat.card (Site L n (levelDepth k k)); rw [Counting.card_site_eq (NeZero.pos L) (by unfold levelDepth; omega)]; simp [Counting.sitesPerAxis, levelDepth, Nat.card_eq_fintype_card,Momentum]
noncomputable abbrev TopLabel (L n : ℕ) := Momentum (2*L^n)
theorem fine_halfPeriod (L n k : ℕ) : halfPeriod L n (levelDepth k 0) = L^n * L^k := by unfold halfPeriod; rw [← pow_add,show (↑n + levelDepth k 0).toNat = n+k by unfold levelDepth; omega]
variable [NeZero L]
structure TopWaves {L n k : ℕ} [NeZero L] (ψ : TopLabel L n → Vertex L n k k → ℂ) : Prop where
  at_zero : ∀ p, ψ p 0 = 1
  shift : ∀ p x z, ψ p (offsetSite x z) = (∏ μ, ph (mom _ p μ) ^ z μ) * ψ p x
theorem top_system (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : ∃ ψ : TopLabel L n → Vertex L n k k → ℂ, TopWaves ψ := by
  have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k) (by unfold levelDepth; omega); choose ψ hψ using fun p : TopLabel L n => show ∃ ψ : Vertex L n k k → ℂ, ψ 0 = 1 ∧ ∀ y z, ψ (offsetSite y z) = (∏ μ, ph (mom _ p μ) ^ z μ) * ψ y from by apply wave_exists hc (fun μ (_ : Fin 1) => mom _ p μ) (fun _ => 0); intro μ; rw [show halfPeriod L n (levelDepth k k) = L^n by simp [halfPeriod, levelDepth]]; exact mom_period _ _ μ
  exact ⟨ψ,fun p => (hψ p).1,fun p => (hψ p).2⟩
/-- Every fine alias of the chosen top character restricts to that character. -/ theorem TopWaves.aliases {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) : ∃ φ : Alias (L^k) → Vertex L n k 0 → ℂ, (∀ i, IsWave (gridBranch (L^k) (mom _ p)) i (φ i)) ∧ ∀ i (y : Vertex L n k k), φ i (y.toSublattice (levelDepth k 0)) = ψ p y := by have hq := (grid_frequencies hL k p).2; have hc := (torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k 0) (by unfold levelDepth; omega); have hp (i : Alias (L^k)) (μ : Fin 4) : ph (gridBranch (L^k) (mom _ p) μ (i μ)) ^ (2 * halfPeriod L n (levelDepth k 0)) = 1 := (by rw [fine_halfPeriod, ← mul_assoc, mul_comm (2*L^n),pow_mul,hq,mom_period]); choose φ hφ using fun i => wave_exists hc _ i (hp i); refine ⟨φ,fun i => (hφ i).2,fun i y => ?_⟩; obtain ⟨z,rfl⟩ := ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k) (by unfold levelDepth;omega)).1 0 y; rw [level_offset hL.pos k,(hφ i).2,(hφ i).1,h.shift,h.at_zero]; simp only [mul_one]; unfold phaseProd; exact Finset.prod_congr rfl fun μ _ => by rw [_root_.zpow_mul,zpow_natCast,hq]
end YangMills.Construction.RunningCouplingSlope.Helix  end  end  namespace YangMills.Construction.RunningCouplingSlope.Helix  open scoped Real  open Filter Topology HelixRank InfiniteLattice Matrix FlatMode  open WilsonJacobi (physical)  /-! The finite-energy decomposition is only a germ identity up to an arbitrary additive constant. Derivation commutes with both normalized sums with the correct factor of 1/8. -/
noncomputable def gridEnergy (m : ℕ) [NeZero m] (F : Momentum m → Plane → ℝ) (x : Plane) : ℝ := modeMean m (fun q => F q x)
theorem smooth_gridEnergy (m : ℕ) [NeZero m] {F : Momentum m → Plane → ℝ} (h : ∀ q, ContDiffAt ℝ 4 (F q) 0) : ContDiffAt ℝ 4 (gridEnergy m F) 0 := by unfold gridEnergy modeMean; exact contDiffAt_const.mul (ContDiffAt.sum (f := F) (fun k _ => h k))
theorem mixed_gridEnergy (m : ℕ) [NeZero m] {F : Momentum m → Plane → ℝ} (h : ∀ q, ContDiffAt ℝ 4 (F q) 0) {B : Momentum m → ℝ} (hb : ∀ q, mixed (F q) = 8 * B q) : mixed (gridEnergy m F) = 8 * modeMean m B := by unfold gridEnergy modeMean; rw [mixed_mul _ (ContDiffAt.sum (f := F) (fun k _ => h k)),mixed_sum _ h]; simp only [hb, ← Finset.mul_sum]; ring
/-- Differentiate one finite-volume splitting. Both grids carry the same response normalization, and every field-independent term drops out. -/ theorem response_of_splitting {a c : ℝ} {L k n : ℕ} [NeZero L] {μ : AmbientSpace → ℝ} {b : AmbientSpace → Plane → ℝ} {f : Momentum (2*L^n) → Plane → ℝ} (hb : ∀ q, ContDiffAt ℝ 4 (b q) 0) (hb' : ∀ q, mixed (b q) = 8 * finiteBulk μ q) (hf : ∀ p, ContDiffAt ℝ 4 (f p) 0) (he : (fun x : Plane => energy a L k n x.1 x.2) =ᶠ[𝓝 0] fun x => c + (gridEnergy (2 * L^(n+k)) (b ∘ mom _) x + gridEnergy (2 * L^n) f x)) : response a L k n = grid (2 * L^(n+k)) (finiteBulk μ) + modeMean (2 * L^n) (fun p => mixed (f p) / 8) := by obtain ⟨h₁, h₂⟩ := smooth_gridEnergy (2 * L^(n+k)) (F := b ∘ mom _) (fun q => hb _), smooth_gridEnergy (2 * L^n) hf; have hc : ContDiffAt ℝ 4 (fun _ : Plane => c) 0 := contDiffAt_const; change mixed (fun x : Plane => energy a L k n x.1 x.2) / 8 = modeMean (2 * L^(n+k)) (finiteBulk μ ∘ mom _) + _; rw [mixed_congr he (hc.add (h₁.add h₂)),mixed_add hc (h₁.add h₂),mixed_const, mixed_add h₁ h₂,mixed_gridEnergy _ (F := b ∘ mom _) (B := finiteBulk μ ∘ mom _) (fun q => hb _) (fun q => hb' _), mixed_gridEnergy _ hf (B := fun p => mixed (f p) / 8) (fun p => by ring)]; ring
/-! Reduction of the uniform estimate to separate weighted operator bounds and the local formula for the quiet energy, up to an arbitrary constant. -/
noncomputable def fiberEnergy {P : Type} {C : ℝ} (g : P → Ghost C) (e : P → HelixRank.Edge C) (p : P) (x : Plane) := (g p).energy x - (1/2:ℝ) * (e p).energy x
/-- Both rank bounds are independent of volume. The relative determinant weight is 1/2 and the response convention contributes another factor 1/8. -/ theorem uniform_fiber (C : ℝ) : ∃ B : ℝ, ∀ {P : Type} (g : P → Ghost C) (e : P → HelixRank.Edge C) p, ContDiffAt ℝ 4 (fiberEnergy g e p) 0 ∧ |mixed (fiberEnergy g e p) / 8| ≤ B := by
  obtain ⟨G,hG⟩ := uniform_correction (Fin 3) Empty C; obtain ⟨E,hE⟩ := uniform_correction (Fin 3 × Fin 4) (Fin 3) C; refine ⟨(G+E/2)/8, fun {_} g e p => ?_⟩; obtain ⟨hg,hg'⟩ := hG (g p); obtain ⟨he,he'⟩ := hE (e p); refine ⟨hg.sub (contDiffAt_const.mul he), show |mixed ((g p).energy - (fun x => (1/2:ℝ) * (e p).energy x)) / 8| ≤ _ from ?_⟩
  rw [mixed_sub hg (contDiffAt_const.mul he), mixed_mul _ he, abs_le]
  constructor <;> linarith only [abs_le.mp hg',abs_le.mp he']
open scoped Matrix.Norms.L2Operator  variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {C : ℝ} {N : ℕ} [NeZero N] {r : ℕ}  /-! Derive the energy identity from two actual matrix actions and their bulk actions. Weighted coordinates cost only field-independent constants. No freedom to choose a correction value or the bulk coefficient remains. -/
noncomputable abbrev Stencil := AmbientSpace → ℝ → ℝ → Six
noncomputable def smallBlock (r : ℕ) (U : Stencil) (p : AmbientSpace) (i : Alias (2*r+1)) (x : Plane) := let h := (↑(2*r+1:ℕ):ℝ)⁻¹
  U (freq r p i) (h*x.1) (h*x.2)
structure MatrixActions (N r : ℕ) [NeZero N] (G : Plane → Matrix I I ℂ) (E : Plane → Matrix J J ℂ)
    (g : Momentum N → Ghost C) (e : Momentum N → HelixRank.Edge C) (U : Stencil) : Prop where
  ghost : Splits G (fun j : Momentum N => (g j).saddle)
  edge : Splits E (fun j : Momentum N => (e j).saddle)
  bulk : ∀ j : Momentum N, ∃ W : Alias (2*r+1) → Plane → Triple, Splits (g j).d.bare W ∧ Splits (e j).d.bare (fun i x => spectators (W i x) (smallBlock r U (mom N j) i x))
theorem normalized_bulk (N : ℕ) [NeZero N] (r : ℕ) (U : Stencil) (x : Plane) : let h := (↑(2*r+1:ℕ):ℝ)⁻¹
    (∑ j : Momentum N, ∑ i, -(logDet (smallBlock r U (mom N j) i x))/2) / (N:ℝ)^4 = gridEnergy (N*(2*r+1)) ((fun q => physical h (U q)) ∘ mom _) x := by
  dsimp only; let F := fun q => physical (↑(2*r+1:ℕ):ℝ)⁻¹ (U q) x; change _ = (↑(N*(2*r+1):ℕ)^4:ℝ)⁻¹ * ∑ k : Momentum (N*(2*r+1)), F (mom _ k); rw [sum_alias N r F,div_eq_inv_mul,Finset.mul_sum,Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum,Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [logDet,smallBlock,F,physical,Nat.cast_mul, mul_pow,inv_pow]; have := NeZero.pos N; field_simp
theorem MatrixActions.readout {G : Plane → Matrix I I ℂ} {E : Plane → Matrix J J ℂ} {g : Momentum N → Ghost C} {e : Momentum N → HelixRank.Edge C} {U : Stencil} (a : MatrixActions N r G E g e U) : ∃ c : ℝ, ∀ᶠ x in 𝓝
    (0 : Plane), (E x).det ≠ 0 ∧ (G x).det ≠ 0 ∧ (logDet (G x) - logDet (E x)/2) / (N:ℝ)^4 = c + (gridEnergy (N*(2*r+1)) ((fun q => physical (↑(2*r+1:ℕ):ℝ)⁻¹ (U q)) ∘ mom _) x + gridEnergy N (fiberEnergy g e) x) := by
  obtain ⟨⟨cg,hg⟩, ⟨ce,he⟩⟩ := a.ghost.factor (.inr (fun j => (g j).regular)), a.edge.factor (.inr (fun j => (e j).regular))
  have hc (j : Momentum N) : ∃ c : ℝ, ∀ᶠ x in 𝓝 (0 : Plane), logDet ((g j).saddle x) - logDet ((e j).saddle x)/2 = c + fiberEnergy g e j x + ∑ i, -(logDet (smallBlock r U (mom N j) i x))/2 := by obtain ⟨W,hw,hwe⟩ := a.bulk j; obtain ⟨c,hc⟩ := cancel_bulk (g := g j) (e := e j) (U := smallBlock r U (mom N j)) hw hwe; exact ⟨c, hc.mono fun x h => by rw [h,fiberEnergy,one_div,inv_mul_eq_div]⟩
  choose c h using hc; refine ⟨(cg-ce/2 + ∑ j, c j)/(N:ℝ)^4,?_⟩; filter_upwards [hg,he,eventually_all.mpr h] with x hx hy hv; exact ⟨hy.2.1,hx.2.1,(by have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hv j); rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib] at hs; have hb := normalized_bulk N r U x; dsimp only at hb; rw [← hb,hx.1,hy.1]; change _ = _ + (_ + ((N:ℝ)^4)⁻¹ * ∑ j : Momentum N, fiberEnergy g e j x); rw [← div_eq_inv_mul,← add_div,← add_div]; congr 1; linarith only [hs])⟩
end YangMills.Construction.RunningCouplingSlope.Helix  noncomputable section  section  namespace YangMills.Construction.RunningCouplingSlope.Quiet  open Filter Matrix  open scoped Topology  open Tower Matrices TheStatementsProvedTogether  variable {L n k : ℕ}  section  open scoped Matrix.Norms.L2Operator  /-! Carry the real determinant reduction to the actual two-colour probe. -/
theorem axis_mem (L k : ℕ) (x : ℝ) (i : Fin 3) : axis L k x i ∈ PeriodicLattice.compactGaugeGroup := by rw [axis, Complex.coe_smul]; exact FibreActionProof.matExp_I_smul_mem_compact (ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless i))
theorem linkAxis_mem (L k : ℕ) (p : ℝ × ℝ) (μ : Fin 4) : Helix.linkAxis L k p.1 p.2 μ ∈ PeriodicLattice.compactGaugeGroup := by unfold Helix.linkAxis; split_ifs; · { exact axis_mem _ _ _ _ }; · { exact axis_mem _ _ _ _ }; · { exact one_mem _ }
theorem links_mem (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : ℝ × ℝ) : Helix.links L n k p.1 p.2 ∈ fieldSpace L n k 0 := by exact FibreActionProof.fieldOfPositiveValues_mem_fieldSpace (fun c => linkAxis_mem L k p c.property.choose) (Tower.RealLinearMaps.orientationThroughTop hL hn 0 (Nat.zero_le _))
theorem links_zero : Helix.links L n k 0 0 = fun _ => 1 := funext fun b => by simp [Helix.links,fieldOfPositiveValues,linkValue,Helix.linkAxis,axis,ComplexMatrix2.matExp]
theorem linkAxis_smooth {m : WithTop ℕ∞} (L k : ℕ) (μ : Fin 4) (z : ℝ × ℝ) : ContDiffAt ℝ m (fun p : ℝ × ℝ => Helix.linkAxis L k p.1 p.2 μ) z := by simp only [Helix.linkAxis,axis,Complex.coe_smul]; split_ifs; · { apply SmoothChain.contDiffAt_matExp_I; fun_prop }; · { apply SmoothChain.contDiffAt_matExp_I; fun_prop }; exact contDiffAt_const
theorem links_smooth {m : WithTop ℕ∞} (z : ℝ × ℝ) (b : Edge L n k 0) : ContDiffAt ℝ m (fun p : ℝ × ℝ => Helix.links L n k p.1 p.2 b) z := by
  open Classical in refine if h : b.IsPositivelyOriented then (by simp only [Helix.links,fieldOfPositiveValues,dif_pos h,linkValue]; exact linkAxis_smooth _ _ _ _) else ?_
  simp only [Helix.links,fieldOfPositiveValues,dif_neg h,dif_pos (PeriodicLattice.Bond.opposite_isPositivelyOriented h),linkValue]; exact SmoothChain.contDiffAt_matInv (linkAxis_smooth _ _ _ _) (PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem (linkAxis_mem _ _ _ _))
theorem tendsto_links (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) : Tendsto (fun p : ℝ × ℝ => Helix.links L n k p.1 p.2) (𝓝 0) (𝓝[fieldSpace L n k 0] (fun _ => 1)) := by exact tendsto_nhdsWithin_iff.2 ⟨by rw [← links_zero]; exact tendsto_pi_nhds.2 fun b => (links_smooth (m:=0) 0 b).continuousAt.tendsto, Eventually.of_forall (links_mem hL hn)⟩
end  variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]  /-! Polarize the fine quadratic form to read the link energy from two determinants. -/
def fineMatrix (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ := let Q (x : Fine L n k → ℝ) := fineForm U (P.formCoords.symm (Sum.elim x 0)).1
  Matrix.of (fun i j => (Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1)) / 2)
theorem quiet_realization (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k) {U : Field L n k} (hu : IsCompactValued (quietPoint U)) (a : ℝ) : RepresentsQuiet P U a (fineMatrix P U) := by
  let : NeZero L := ⟨hL.pos.ne'⟩; obtain ⟨Φ,hΦ,_⟩ := PauliCoordinates.edgeCoordinates hL hn (Nat.zero_le k); let j : (Fine L n k → ℝ) →ₗ[ℝ] LevelForms L n k := Φ.symm.toLinearMap.prod 0; obtain ⟨H,hH,hq⟩ := matrix_on hu 0 P j 0 0 (by simp [gaugedFormValue_zero]); have hf (ξ : LevelForms L n k) : fineForm U ξ.1 = base P ξ ⬝ᵥ H *ᵥ base P ξ := by
    have he : base P ξ = Φ ξ.1 := funext fun i => by apply Complex.ofReal_injective; exact (P.formCoords_base ξ i).symm.trans (hΦ ξ.1 i)
    rw [he, ← hq, right_value hu 0 P]; simp [weight,j]
  suffices fineMatrix P U = H by rw [this]; let A := fromBlocks H 0 0 (diagonal (weight a U)); have hs : Aᵀ = A := (by simp [A,fromBlocks_transpose,hH]); have hv (ξ) : P.formCoords ξ ⬝ᵥ A *ᵥ P.formCoords ξ = gaugedRightValue a (quietPoint U) 0 ξ := (by rw [right_value hu a P, hf]; simp [A,dotProduct, mulVec, Fintype.sum_sum_type, base, diagonal_apply]); exact ⟨hs,hv,(operator_of_matrix (a:=a) (U:=quietPoint U) (μ:=0) P.formCoords P.formCoords_pairing hs (fun ξ => (hv ξ).symm)).2⟩
  have hc (x : Fine L n k → ℝ) : fineForm U (P.formCoords.symm (Sum.elim x 0)).1 = x ⬝ᵥ H *ᵥ x := by
    have he : base P (P.formCoords.symm (Sum.elim x 0)) = x := funext fun i => by rw [base, LinearEquiv.apply_symm_apply]; rfl
    rw [hf,he]
  ext i j; have hji : H j i = H i j := congrFun (congrFun hH i) j; simp only [fineMatrix,of_apply,hc,Matrix.mulVec_add,add_dotProduct,dotProduct_add, single_dotProduct,one_mul,Matrix.mulVec_single_one,Matrix.col_apply,hji]; ring
def edgeDet (P : PauliCoordinates L n k) (a : ℝ) (p : ℝ × ℝ) : ℝ := let U := Helix.links L n k p.1 p.2
  (edgeBlock P a U (fineMatrix P U)).det
variable [DecidableEq (GhostCoordIndex L n k)]
def reducedEnergy (P : PauliCoordinates L n k) (a s t : ℝ) : ℝ := (Real.log |(ghostReal P (quietPoint (Helix.links L n k s t))).det| - Real.log |edgeDet P a (s,t)| / 2) / ((2 * L ^ n : ℕ) : ℝ)^4
theorem link_energy (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {a : ℝ} (ha : 0 < a) (P : PauliCoordinates L n k) : ∀ᶠ p : ℝ × ℝ in 𝓝 0, edgeDet P a p ≠ 0 → Helix.energy a L k n p.1 p.2 =
    reducedEnergy P a p.1 p.2 - ((Fintype.card (Noise L n k) : ℝ) * Real.log a / 2) / ((2 * L ^ n : ℕ) : ℝ)^4 := by
  filter_upwards [(tendsto_links (k := k) hL hn).eventually (regular (k:=k) hL hn).2] with p ⟨hu,hr⟩ hnz; rw [Helix.energy,chain_energy ha P hr (quiet_realization hL hn P hu a) hnz,sub_div]; rfl
theorem flat_pair (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (a : ℝ) (P : PauliCoordinates L n k) : let U := Helix.links L n k 0 0
    RepresentsQuiet P U a (fineMatrix P U) := quiet_realization hL hn P ((tendsto_links (k:=k) hL hn).eventually (regular hL hn).2).self_of_nhds.1 a
end YangMills.Construction.RunningCouplingSlope.Quiet  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.RunningCouplingSlope.Helix  open Set Filter Topology Tower Matrices PeriodicLattice TheStatementsProvedTogether
local notation "M" => ComplexMatrix2
section  variable {L n k : ℕ}
theorem backward_neg {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) (u : Vertex L n k j) (μ : Fin 4) : ¬(Bond.backwardFrom u μ).IsPositivelyOriented := by have ho : (Bond.backwardFrom u μ).opposite.IsPositivelyOriented := (by rw [AxialReversal.opposite_backwardFrom]; exact ⟨μ,by simp [Bond.forwardFrom]⟩); rcases Tower.RealLinearMaps.orientationThroughTop hL hn _ hj (Bond.backwardFrom u μ) with h|h; · { exact (h.2 ho).elim }; · { exact h.2 }
section
local notation "S" => Vertex L n k 0
/-! Direction and scaling identities for the two-axis test links. -/
theorem links_forward (hL : Conventions.IsAdmissibleBlockingFactor L) (s t : ℝ) (x : S) (μ : Fin 4) : links L n k s t (Bond.forwardFrom x μ) = linkAxis L k s t μ := by have h : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩; have hμ : h.choose = μ := (by apply unitStep_injective_of_level (m := n) (j := levelDepth k 0) hL.pos (by unfold levelDepth; omega); simpa [Bond.forwardFrom] using h.choose_spec.symm); exact show fieldOfPositiveValues (Quiet.linkValue L n k (s,t)) (Bond.forwardFrom x μ) = _ by simp only [fieldOfPositiveValues,dif_pos h,Quiet.linkValue,hμ,linkAxis]
theorem linkAxis_power (hL : Conventions.IsAdmissibleBlockingFactor L) (s t : ℝ) (μ : Fin 4) : (linkAxis L (k+1) s t μ)^L = linkAxis L k s t μ := by have hmesh : (L : ℝ) * finestMesh L (k+1) = finestMesh L k := (by have h := meshAt_eq_pow_mul_of_le (k := k+1) hL.pos (show 0 ≤ (1:ℕ) by decide); simp only [finestMesh,Nat.sub_zero,pow_one] at h ⊢; rw [← h]; simp [meshAt]); have ha (x : ℝ) (i : Fin 3) : (Quiet.axis L (k+1) x i)^L = Quiet.axis L k x i := (by let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M; unfold Quiet.axis ComplexMatrix2.matExp; rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ, smul_comm (L:ℝ) Complex.I, Complex.coe_smul, Complex.coe_smul, smul_smul, ← mul_assoc,hmesh]); unfold linkAxis; split_ifs <;> simp only [ha,one_pow]
end  namespace Wilson  /-! Matrix conventions for left Wilson variations. -/
def tr : M →L[ℝ] ℝ := (1/2 : ℝ) • Complex.reCLM.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
theorem cyclic (X Y : M) : tr (X * Y) = tr (Y * X) := show (1/2 : ℝ) * (Matrix.trace (X * Y)).re = (1/2 : ℝ) * (Matrix.trace (Y * X)).re by rw [Matrix.trace_mul_comm]
def turn (X : M) (u : ℝ) : M := ComplexMatrix2.matExp (Complex.I • ((u : ℂ) • X))
theorem turn_deriv (X : M) : HasDerivAt (turn X) (Complex.I • X) 0 := Tower.LevelwiseMeans.hasDerivAt_ofReal_of_complex (HolDifferentialAtOneProof.hasDerivAt_matExp_I_smul X)
theorem turn_deriv_inv (X : M) : HasDerivAt (fun u => (turn X u)⁻¹) (-(Complex.I • X)) 0 := by rw [(show (fun u => (turn X u)⁻¹) = turn (-X) from funext fun u => by simp [turn, ComplexMatrix2.inv_matExp])]; simpa using turn_deriv (-X)
theorem turn_zero (X : M) : turn X 0 = 1 := by simp [turn,ComplexMatrix2.matExp]
/-- Expand the two forward and two reversed sides before differentiating the face. -/
theorem twisted_face (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (A U : Edge L n k 0 → M) (p : Face L n k 0) : let f (x : Vertex L n k 0) (μ : Fin 4) := ComplexMatrix2.matExp (Complex.I • A (Bond.forwardFrom x μ)) * U (Bond.forwardFrom x μ)
    plaquetteHolonomy (expTwist A U) p = f p.origin p.firstAxis * f (p.origin + unitStep L n _ p.firstAxis) p.secondAxis * (f (p.origin + unitStep L n _ p.secondAxis) p.firstAxis)⁻¹ * (f p.origin p.secondAxis)⁻¹ := by
  have hp (x : Vertex L n k 0) (μ : Fin 4) : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩; have hr (x : Vertex L n k 0) (μ : Fin 4) : ¬ (Bond.forwardFrom x μ).opposite.IsPositivelyOriented := (by rw [AxialReversal.opposite_forwardFrom]; exact backward_neg hL hn (Nat.zero_le k) _ _); simp only [plaquetteHolonomy,pathHolonomy,Plaquette.boundaryBonds,List.map_cons,List.map_nil, List.prod_cons,List.prod_nil,mul_one,expTwist,if_pos (hp _ _),if_neg (hr _ _),(fun (q : Edge L n k 0) => show q.opposite.opposite = q from rfl),mul_assoc]
theorem axis_det (L k : ℕ) (s t : ℝ) (μ : Fin 4) : (linkAxis L k s t μ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (Quiet.linkAxis_mem L k (s,t) μ)).2
end Wilson  end  section  variable {L n k j : ℕ}
local notation "S" => Vertex L n k j
local notation "B" => Edge L n k j
/-! Path identities for configurations that depend only on the direction. -/
theorem forward_const (U : B → M) (v : Fin 4 → M) (hf : ∀ z μ, U (Bond.forwardFrom z μ) = v μ) (x : S) (μ : Fin 4) (d : ℕ) : pathHolonomy U (forwardAxisPath x μ d) = (v μ)^d := by simp [pathHolonomy,forwardAxisPath_eq_map_range,Function.comp_def,hf]
structure Directional (U : Edge L n k j → M) (v : Fin 4 → M) : Prop where
  front : ∀ x μ, U (Bond.forwardFrom x μ) = v μ
  back : ∀ x μ, U (Bond.backwardFrom x μ) = (v μ)⁻¹
theorem Directional.of_values {U : B → M} {v : Fin 4 → M} (hf : ∀ z μ, U (Bond.forwardFrom z μ) = v μ) (hr : ∀ b, U b.opposite = (U b)⁻¹) : Directional U v := by refine ⟨hf, fun z μ => ?_⟩; have he := hr (Bond.backwardFrom z μ).opposite; rwa [Bond.opposite_opposite, AxialReversal.opposite_backwardFrom, hf] at he
theorem Directional.of_positive (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) {w : PositiveEdge L n k j → M} {v : Fin 4 → M} (hf : ∀ z μ, fieldOfPositiveValues w (Bond.forwardFrom z μ) = v μ) : Directional (fieldOfPositiveValues w) v := by refine ⟨hf,fun x μ => ?_⟩; let b := Bond.backwardFrom x μ; have h : ¬b.IsPositivelyOriented := backward_neg hL hn hj x μ; have ho := Bond.opposite_isPositivelyOriented h; have he : fieldOfPositiveValues w b = (fieldOfPositiveValues w b.opposite)⁻¹ := (by simp only [fieldOfPositiveValues,dif_neg h,dif_pos ho]); unfold b at he; rwa [AxialReversal.opposite_backwardFrom,hf] at he
/-- For directional links the holonomy of an ordered leg is the product of signed powers. Neither the starting point nor the torus occurs. -/ def segmentPower (v : Fin 4 → M) (p : Fin 4 → ℤ) (μ : Fin 4) : M := if 0 ≤ p μ then (v μ)^(p μ).toNat else ((v μ)⁻¹)^(-p μ).toNat
theorem Directional.leg {U : B → M} {v : Fin 4 → M} (h : Directional U v) (p : Fin 4 → ℤ) (l : List (Fin 4)) (x : S) : pathHolonomy U (stepsThroughAxes p x l) = (l.map (segmentPower v p)).prod := by
  induction l generalizing x with
  | nil => rfl
  | cons μ l ih =>
    have hf : pathHolonomy U (flowAlong x μ (p μ)) = segmentPower v p μ := by unfold flowAlong segmentPower; split_ifs; · { exact forward_const _ _ h.front _ _ _ }; · { simp [pathHolonomy, backwardAxisPath_eq_map_range, Function.comp_def, h.back] }
    simp only [pathHolonomy] at ih hf; simp only [stepsThroughAxes,pathHolonomy,List.map_append,List.prod_append,hf,ih, List.map_cons,List.prod_cons]
private theorem Directional.leg_det {U : B → M} {v : Fin 4 → M} (h : Directional U v) (hc : U ∈ fieldSpace L n k j) (p : Fin 4 → ℤ) (l : List (Fin 4)) : (l.map (segmentPower v p)).prod.det = 1 := by rw [← h.leg p l 0]; exact (Matrix.mem_specialUnitaryGroup_iff.mp (QuaternionicContourMeans.pathHolonomy_mem_compact (fun b => hc.1 b trivial) _)).2
private theorem segmentPower_flip {v : Fin 4 → M} (hv : ∀ μ, (v μ).det = 1) (p : Fin 4 → ℤ) : segmentPower (fun μ => (v μ)⁻¹) (-p) = segmentPower v p := funext fun μ => by have hi : (v μ)⁻¹⁻¹ = v μ := Matrix.nonsing_inv_nonsing_inv _ (by simp [hv]); rcases lt_trichotomy (p μ) 0 with h|h|h; · { simp [segmentPower, h.not_ge, h.le] }; · { simp [segmentPower, h] }; · { simp [segmentPower, h.le, h.not_ge, hi] }
private theorem box_finite (L : ℕ) : (blockIndexBox L).Finite := Set.Finite.pi' (t := fun _ : Fin 4 => Set.Icc (-centreToFaceSteps L) (centreToFaceSteps L)) (fun _ => Set.finite_Icc _ _)
/-! Homogeneous quiet fields are exactly independent of the torus volume, on every level. The argument uses only the positive and backward links. It is valid for the total normalized-mean definition even at a singular contour sum. -/  /-! The block average as an explicit sum over offsets. -/
theorem Tube.offset_sum (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) (a : Vertex L n k (j+1)) (f : Vertex L n k j → ComplexMatrix2) : ∑ᶠ x ∈ sitesInBlock (levelDepth k j) a, f x = ∑ᶠ p ∈ blockIndexBox L, f (offsetSite (a.toSublattice (levelDepth k j)) p) := by let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj; symm; exact finsum_mem_eq_of_bijOn (offsetSite (a.toSublattice (levelDepth k j))) ⟨fun p hp => (P.mem_sitesInBlock _).2 ⟨p,hp,rfl⟩,(by intro p hp q hq he; have h := congrArg (blockOffset a) he; rwa [P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hq] at h),(by intro x hx; obtain ⟨p,hp,rfl⟩ := (P.mem_sitesInBlock _).1 hx; exact ⟨p,hp,rfl⟩)⟩ (fun _ _ => rfl)
theorem Directional.contour_formula (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) {U : Edge L n k j → M} {v : Fin 4 → M} (hU : Directional U v) (x : Vertex L n k (j+1)) (μ : Fin 4) : contourMean U (Bond.forwardFrom x μ) = ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • ∑ᶠ p ∈ blockIndexBox L, ∑ σ : Equiv.Perm (Fin 4), let A := (((List.finRange 4).map σ).map (segmentPower v p)).prod; A * (v μ)^L * A⁻¹ := by
  let P := BlockPaths.levelPair torus_lattice_coordinate_description hL.1 hL.2 hn hj; let e := Bond.forwardFrom x μ; have he : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ := (by simp [e,Bond.forwardFrom]); unfold contourMean; rw [Tube.offset_sum hL hn hj]; refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) (finsum_mem_congr rfl fun p hp => Finset.sum_congr rfl fun σ _ => ?_); change contourHolonomy U e _ σ = _; unfold contourHolonomy contourLeg; rw [P.crossingPath_eq he,P.shiftAcross_eq he,← P.offsetSite_target he, P.blockOffset_offsetSite _ hp,P.blockOffset_offsetSite _ hp, hU.leg, hU.leg, forward_const _ _ hU.front]
/-! Any one-direction constant link is preserved under blocking by taking its L-th power. This treats both axes with one proof. -/
def singleAxis (r : Fin 4) (A : M) (μ : Fin 4) := if μ = r then A else 1
theorem linkAxis_single (L k : ℕ) {s t : ℝ} (h : s = 0 ∨ t = 0) : ∃ r A, linkAxis L k s t = singleAxis r A := by
  rcases h with rfl|rfl
  · refine ⟨1,Quiet.axis L k t 1,funext fun μ => ?_⟩
    by_cases hμ : μ = 0 <;> simp [hμ,linkAxis,singleAxis,Quiet.axis,ComplexMatrix2.matExp]
  · exact ⟨0,Quiet.axis L k s 2,funext fun μ => by simp [linkAxis,singleAxis,Quiet.axis,ComplexMatrix2.matExp]⟩
variable {r : Fin 4}
theorem bond_direction (b : B) : ∃ μ, b = Bond.forwardFrom b.source μ ∨ b = Bond.backwardFrom b.source μ := by obtain ⟨μ,h|h⟩ := b.isNeighbour; · { exact ⟨μ, Or.inl (Bond.ext rfl (sub_eq_iff_eq_add'.mp h))⟩ }; · { exact ⟨μ, Or.inr (Bond.ext rfl (by change b.target = b.source - unitStep L n (levelDepth k j) μ; rw [sub_eq_add_neg, ← h, add_comm, sub_add_cancel]))⟩ }
theorem Directional.eq {U V : B → M} {v : Fin 4 → M} (hu : Directional U v) (hv : Directional V v) : U = V := funext fun b => by obtain ⟨μ,h|h⟩ := bond_direction b; · { rw [h,hu.front,hv.front] }; · { rw [h,hu.back,hv.back] }
private theorem leg_commutes {A : M} (hA : A ∈ compactGaugeGroup) (p : Fin 4 → ℤ) (l : List (Fin 4)) (μ : Fin 4) : Commute (l.map (segmentPower (singleAxis r A) p)).prod ((singleAxis r A μ)^L) := by
  have hi : Commute A⁻¹ A := (inv_mul_self_of_mem_compact hA).trans (mul_inv_self_of_mem_compact hA).symm; apply Commute.pow_right; apply Commute.list_prod_left; intro x hx; obtain ⟨ν,_,rfl⟩ := List.mem_map.mp hx; unfold segmentPower
  split <;> apply Commute.pow_left <;> unfold singleAxis <;> split_ifs <;>
    simp [Commute,SemiconjBy,show A⁻¹ * A = A * A⁻¹ from hi]
theorem single_normalized (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) {U : B → M} (hU : U ∈ fieldSpace L n k j) {A : M} (hf : ∀ z μ, U (Bond.forwardFrom z μ) = singleAxis r A μ) {e : Edge L n k (j+1)} {μ : Fin 4} (he : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ) : normalizedMean U e = (singleAxis r A μ)^L := by
  have hmean : contourMean U e = (singleAxis r A μ)^L := by have hA : A ∈ compactGaugeGroup := (by simpa [hf,singleAxis] using hU.1 (Bond.forwardFrom 0 r) trivial); have hd := Directional.of_values hf (fun b => hU.2 b trivial); have ht : Directional (fun _ : B => 1) (fun _ => 1) := ⟨fun _ _ => rfl,by simp⟩; have he' : e = Bond.forwardFrom e.source μ := Bond.ext rfl (sub_eq_iff_eq_add'.mp he); have h1 := (normalized_mean_deriv_at_one L hL n k j hn hj e ⟨μ,he⟩).1; rw [← one_mul ((singleAxis r A μ)^L), ← h1, he', hd.contour_formula hL hn hj, ht.contour_formula hL hn hj, smul_mul_assoc, finsum_mem_mul' _ _ (box_finite L)]; refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) (finsum_mem_congr rfl fun p _ => ?_); rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ => ?_; dsimp only; let l := (List.finRange 4).map σ; have hu : IsUnit (l.map (segmentPower (singleAxis r A) p)).prod.det := (by rw [hd.leg_det hU]; exact isUnit_one); rw [(leg_commutes (L:=L) (r:=r) hA p l μ).eq,mul_assoc, Matrix.mul_nonsing_inv _ hu, ← ht.leg p l 0]; simp [pathHolonomy]
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp (hU.1 (Bond.forwardFrom 0 μ) trivial)).2; rw [hf] at hd; simp [normalizedMean,meanRadius,hmean,Matrix.det_pow,hd]
theorem single_level (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) {s t : ℝ} (h : s = 0 ∨ t = 0) (j : ℕ) (hj : j ≤ k) : let U := levelField (quietPoint (links L n k s t)) j
    U ∈ fieldSpace L n k j ∧ ∀ z μ, U (Bond.forwardFrom z μ) = linkAxis L (k-j) s t μ := by
  induction j with
  | zero => exact ⟨Quiet.links_mem hL hn (s,t),links_forward hL s t⟩
  | succ j ih =>
    obtain ⟨hu,hf⟩ := ih (Nat.le_of_succ_le hj); let U := levelField (quietPoint (links L n k s t)) j; obtain ⟨r,A,he⟩ := linkAxis_single L (k-j) h; have hV (e : Edge L n k (j+1)) (μ : Fin 4) (hb : e.target - e.source = unitStep L n (levelDepth k (j+1)) μ) : normalizedMean U e = linkAxis L (k-(j+1)) s t μ := (by rw [← linkAxis_power hL,show k-(j+1)+1 = k-j by omega,he]; rw [he] at hf; exact single_normalized hL hn (show j < k from hj) hu hf hb); have hC (c : PositiveEdge L n k (j+1)) : normalizedMean U c.1 ∈ compactGaugeGroup := (by obtain ⟨μ,hμ⟩ := c.property; rw [hV _ μ hμ]; exact Quiet.linkAxis_mem _ _ (s,t) μ); dsimp only; rw [levelField,dif_pos (show j < k from hj)]; simp only [quietPoint,one_mul]; refine ⟨FibreActionProof.fieldOfPositiveValues_mem_fieldSpace hC (Tower.RealLinearMaps.orientationThroughTop hL hn _ hj),?_⟩; intro z μ; have he : (Bond.forwardFrom z μ).target - (Bond.forwardFrom z μ).source = unitStep L n (levelDepth k (j+1)) μ := (by simp [Bond.forwardFrom]); rw [fieldOfPositiveValues,dif_pos (show (Bond.forwardFrom z μ).IsPositivelyOriented from ⟨μ,he⟩)]; exact hV _ μ he
theorem quiet_flat (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (s : ℝ) : IsCompactValued (quietPoint (links L n k s 0)) := ⟨fun _ _ => one_mem _,fun j hj => (single_level hL hn k (s := s) (t := 0) (.inr rfl) j hj).1⟩
end  variable {L n m k j k₂ j₂ : ℕ}
theorem Directional.contour_eq (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hm : 0 < m) (hj : j < k) (hj₂ : j₂ < k₂) {U : Edge L n k j → M} {V : Edge L m k₂ j₂ → M} {v : Fin 4 → M} (hU : Directional U v) (hV : Directional V v) (x : Vertex L n k (j+1)) (y : Vertex L m k₂ (j₂+1)) (μ : Fin 4) : contourMean U (Bond.forwardFrom x μ) = contourMean V (Bond.forwardFrom y μ) := by rw [hU.contour_formula hL hn hj,hV.contour_formula hL hm hj₂]
private theorem inv_adj {A : M} (h : A.det = 1) : A⁻¹ = A.adjugate := by rw [Matrix.inv_def,h,Ring.inverse_one,one_smul]
/-- In two dimensions the adjugate commutes with arithmetic averaging. Reflection of all offsets turns the new crossing into the adjugate of the old one, while the ordered legs are unchanged. -/ theorem Directional.flip (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j < k) {U V : Edge L n k j → M} {v : Fin 4 → M} (hU : Directional U v) (hV : Directional V (fun μ => (v μ)⁻¹)) (hc : U ∈ fieldSpace L n k j) (x : Vertex L n k (j+1)) (μ : Fin 4) : normalizedMean V (Bond.forwardFrom x μ) = (normalizedMean U (Bond.forwardFrom x μ)).adjugate := by
  have hd (q : Edge L n k j) := (Matrix.mem_specialUnitaryGroup_iff.mp (hc.1 q trivial)).2; have hv (i) : (v i).det = 1 := (by rw [← hU.front 0 i,hd]); let J := ComplexMatrix2.adjugateLinear; have he : contourMean V (Bond.forwardFrom x μ) = J (contourMean U (Bond.forwardFrom x μ)) := by
    have hm : MapsTo Neg.neg (blockIndexBox L) (blockIndexBox L) := fun p hp i => abs_le.mp (by simpa using abs_le.mpr (hp i)); have hi : Function.Involutive (Neg.neg : (Fin 4 → ℤ) → _) := neg_neg; have hb : BijOn Neg.neg (blockIndexBox L) (blockIndexBox L) := ⟨hm, hi.injective.injOn, fun p hp => ⟨-p,hm hp,hi p⟩⟩; have hfin := box_finite L; rw [hU.contour_formula hL hn hj,hV.contour_formula hL hn hj,map_smul]; refine congrArg (fun z : M => ((1 / 24 : ℂ) * inverseFourthPowerWeight L) • z) ?_; have map (f : (Fin 4 → ℤ) → M) : J (∑ᶠ p ∈ blockIndexBox L, f p) = ∑ᶠ p ∈ blockIndexBox L, J (f p) := (by rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,map_sum]); rw [map]; symm; refine finsum_mem_eq_of_bijOn _ hb fun p hp => ?_; rw [map_sum]; exact Finset.sum_congr rfl fun σ _ => (by let A := (((List.finRange 4).map σ).map (segmentPower v p)).prod; dsimp only; rw [segmentPower_flip hv p]; change (A * (v μ)^L * A⁻¹).adjugate = A * ((v μ)⁻¹)^L * A⁻¹; have ha : A.det = 1 := hU.leg_det hc p _; rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,← inv_adj (show (A⁻¹).det = 1 by rw [Matrix.det_nonsing_inv,ha,Ring.inverse_one]), Matrix.nonsing_inv_nonsing_inv A (by simp [ha]),← inv_adj ha,Matrix.adjugate_pow, ← inv_adj (hv μ),mul_assoc])
  unfold normalizedMean meanRadius; rw [he]; rw [(fun (A : M) => show (J A).det = A.det by change A.adjugate.det = A.det; simp [Matrix.det_adjugate])]; exact (map_smul J _ _).symm
abbrev quietLevel (L n k j : ℕ) (s t : ℝ) := levelField (quietPoint (links L n k s t)) j
def reference (L k j : ℕ) (s t : ℝ) (μ : Fin 4) := quietLevel L 1 k j s t (Bond.forwardFrom 0 μ)
theorem quiet_forward (hj : j < k) (s t : ℝ) (x : Vertex L n k (j+1)) (μ : Fin 4) : quietLevel L n k (j+1) s t (Bond.forwardFrom x μ) = normalizedMean (quietLevel L n k j s t) (Bond.forwardFrom x μ) := by have h : (Bond.forwardFrom x μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩; unfold quietLevel; rw [levelField,dif_pos hj,fieldOfPositiveValues,dif_pos h]; simp [quietPoint]
theorem quiet_directional (hL : Conventions.IsAdmissibleBlockingFactor L) (s t : ℝ) (hj : j ≤ k) : ∀ n, 0 < n → Directional (quietLevel L n k j s t) (reference L k j s t) := by
  induction j with
  | zero => intro n hn; have hr (μ : Fin 4) : reference L k 0 s t μ = linkAxis L k s t μ := links_forward hL s t 0 μ; exact Directional.of_values (by intro x μ; simpa only [hr] using! links_forward hL s t x μ) fun b => (Quiet.links_mem (k := k) hL hn (s,t)).2 b trivial
  | succ j ih => intro n hn; have hu := ih (Nat.le_of_succ_le hj); have hfront (x : Vertex L n k (j+1)) (μ : Fin 4) : quietLevel L n k (j+1) s t (Bond.forwardFrom x μ) = reference L k (j+1) s t μ := (by rw [reference, quiet_forward hj,quiet_forward hj,normalizedMean,normalizedMean,meanRadius,meanRadius, (hu n hn).contour_eq hL hn Nat.one_pos hj hj (hu 1 Nat.one_pos) x 0 μ]); unfold quietLevel at hfront ⊢; rw [levelField,dif_pos (show j < k from hj)] at hfront ⊢; exact Directional.of_positive hL hn hj hfront
end YangMills.Construction.RunningCouplingSlope.Helix  end  section  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli  open Matrix Tower Matrices  open ComplexMatrix2 (pauliFamily matExp)
local notation "M" => ComplexMatrix2
local notation "ι" => Complex.I
/-! Compact rotations in the actual 2 by 2 representation. The ordered imaginary basis is iσz, iσy, iσx. All four coordinates may be complex. -/
def rep (a b c d : ℂ) : M := !![a+ι*b,c+ι*d; -c+ι*d,a-ι*b]
def C (θ : ℝ) : ℂ := Real.cos θ
def S (θ : ℝ) : ℂ := Real.sin θ
def A (θ : ℝ) := rep (C θ) (S θ) 0 0
def B (φ : ℝ) := rep (C φ) 0 (S φ) 0
theorem rep_mul (a b c d e f g h : ℂ) : rep a b c d * rep e f g h = rep (a*e-b*f-c*g-d*h) (b*e+a*f+c*h-d*g) (c*e+a*g+d*f-b*h) (d*e+a*h+b*g-c*f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep,mul_apply,Fin.sum_univ_two] <;> ring_nf
  all_goals rw [Complex.I_sq]; ring
theorem norm_pauliFamily (a : Fin 3) : ‖ComplexMatrix2.pauliFamily a‖ = 1 := by refine CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr ?_); rw [Matrix.star_eq_conjTranspose]; fin_cases a <;> apply Matrix.ext <;> simp [Fin.forall_fin_two, ComplexMatrix2.pauliFamily, OneLoop.pauliX, OneLoop.pauliY, OneLoop.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
theorem real_pauli_mem (t : ℝ) (j : Fin 3) : (t : ℂ) • pauliFamily j ∈ ComplexMatrix2.hermitianTraceless := by rw [Complex.coe_smul]; exact ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless j)
theorem axis_closed (L k : ℕ) (x : ℝ) (j : Fin 3) : Quiet.axis L k x j = C (finestMesh L k * x) • (1:M) + (ι * S (finestMesh L k * x)) • pauliFamily j := by
  let t := finestMesh L k * x; change matExp (ι • ((t:ℂ) • pauliFamily j)) = C t • (1:M) + (ι * S t) • pauliFamily j
  rw [ComplexMatrix2.matExp_I_smul _ (real_pauli_mem t j), norm_smul,norm_pauliFamily, mul_one,Complex.norm_real,Real.norm_eq_abs,Real.cos_abs,(show Real.sinc |t| = Real.sinc t by
      rcases abs_choice t with e|e <;> simp only [e,Real.sinc_neg]),smul_smul,mul_assoc, ← Complex.ofReal_mul,PeriodicLattice.ElementaryStepFacts.sinc_mul_self_eq_sin]
  rfl
theorem axis_A (L k : ℕ) (x : ℝ) : Quiet.axis L k x 2 = A (finestMesh L k * x) := by rw [axis_closed,ComplexMatrix2.pauliFamily_apply.2.2]; exact Matrix.ext (by simp [Fin.forall_fin_two,A,rep,sub_eq_add_neg])
theorem axis_B (L k : ℕ) (y : ℝ) : Quiet.axis L k y 1 = B (finestMesh L k * y) := by rw [axis_closed,ComplexMatrix2.pauliFamily_apply.2.1]; exact Matrix.ext (by simp [Fin.forall_fin_two,B,rep,show ∀ z : ℂ, ι*z*ι = -z from fun z => by rw [mul_right_comm,Complex.I_mul_I,neg_one_mul]])
theorem C_sq (θ : ℝ) : C θ ^ 2 = 1 - S θ ^ 2 := by unfold C S; exact_mod_cast (Real.cos_sq' θ)
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli  namespace YangMills.Construction.RunningCouplingSlope.Helix  open Matrix HelixRank WilsonJacobi WilsonTrace.Angular InfiniteLattice Tower Tower.MassivePropagator Tower.ConstantProbe  open Wilson (left leftInv right rightInv lp lr c d calculatedJet)  /-! The active Wilson block satisfies all fine-symbol conditions for an admissible choice of mass. No entrywise derivative hypothesis is needed. -/
def compactSymbol (μ : AmbientSpace → ℝ) (q : AmbientSpace) (θ φ : ℝ) : WilsonJacobi.E := stencil ((latticeSymbol q + μ q : ℝ) : ℂ) (left q) (leftInv q) (right q) (rightInv q) (s θ) (r θ) (s φ) (r φ)
theorem sc_identity (θ : ℝ) : (s θ)^2 = r θ - r θ^2 := by have h : (Real.sin (2*θ)/2)^2 = (Real.sin θ)^2 - ((Real.sin θ)^2)^2 := (by rw [Real.sin_two_mul]; linear_combination (Real.sin θ)^2 * Real.sin_sq_add_cos_sq θ); unfold s r; exact_mod_cast h
theorem harmonicCombination (a : ℂ) (W : WilsonTrace.Jet WilsonJacobi.E) (θ φ : ℝ) : combination a (s θ) (r θ) (s φ) (r φ) W = harmonics a W θ φ := by simp only [combination, harmonics, line, smul_add,smul_smul,mul_comm (s φ),mul_comm (r φ)]; abel
theorem compact_eq (μ : AmbientSpace → ℝ) (q : AmbientSpace) : compactSymbol μ q = harmonics ((latticeSymbol q + μ q : ℝ) : ℂ) (calculatedJet q) := by funext θ φ; rw [← harmonicCombination]; apply stencil_eq; · { unfold Wilson.lp Wilson.left Wilson.leftInv; ring }; · { unfold Wilson.lr Wilson.right Wilson.rightInv; ring }; · { unfold Wilson.left Wilson.leftInv; ring }; · { unfold Wilson.right Wilson.rightInv; ring }; · { exact sc_identity θ }; · { exact sc_identity φ }
theorem bulkMass_nonzero {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ) (q : AmbientSpace) : ((latticeSymbol q + μ q : ℝ) : ℂ) ≠ 0 := by apply Complex.ofReal_ne_zero.mpr; rcases hm q with h|⟨h,hl⟩; · { rw [h]; exact (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz).ne' }; · { rw [h,add_zero]; exact (hz.trans_le hl).ne' }
theorem compact_smooth {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ) (h : ℝ) (q : AmbientSpace) : ContDiffAt ℝ 4 (physical h (compactSymbol μ q)) 0 := by rw [compact_eq]; exact physical_smooth h (bulkMass_nonzero hz hm q) _
theorem compact_mixed {z : ℝ} {μ : AmbientSpace → ℝ} (hz : 0 < z) (hm : BulkMass z μ) (h : ℝ) (hh : h ≠ 0) (q : AmbientSpace) : mixed (physical h (compactSymbol μ q)) = 8 * Wilson.bulk (μ q) q := by rw [compact_eq,physical_mixed h hh,harmonic_mixed (bulkMass_nonzero hz hm q), ← Complex.ofReal_inv,← resolvent_eq,Wilson.wilsonJet_value,Complex.ofReal_re]; ring
end YangMills.Construction.RunningCouplingSlope.Helix  namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli  open Matrix WilsonTrace.Angular Tower Matrices ComplexMatrix2 NormedSpace  open Wilson (tr)  open FlatMode InfiniteLattice Tower.MassivePropagator Tower.ConstantProbe  section  open WilsonJacobi  /-! Identify the rotations and Wilson insertion directly in matrix coordinates. Columns are multiplied by the matrices of the compact stencil. -/
noncomputable def color (p : Fin 3 → ℂ) := rep 0 (p 0) (p 1) (p 2)
noncomputable def spin (a b c d : ℂ) : WilsonTrace.Color ℂ := !![a,d,-c; -d,a,b; c,-b,a]
theorem spin_pair (a b c d : ℂ) (p q : Fin 3 → ℂ) : -halfTrace (color p * color q * rep a b c d) = p ⬝ᵥ (spin a b c d *ᵥ q) := by unfold color; rw [rep_mul, rep_mul]; simp [halfTrace,fullTrace,Matrix.trace_fin_two,rep,spin,mulVec,dotProduct,Fin.sum_univ_three]; ring
theorem sc (θ : ℝ) : s θ = S θ * C θ := by unfold s S C; rw [Real.sin_two_mul]; push_cast; ring
theorem ss (θ : ℝ) : r θ = S θ ^ 2 := by simp [r,S]
theorem rep_identity : rep 1 0 0 0 = 1 := Matrix.ext (by simp [Fin.forall_fin_two,rep])
private theorem rep_congr {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : rep a b c d = rep a' b' c' d' := by rw [ha, hb, hc, hd]
theorem rep_mul_conj {a b c d : ℂ} (h : a^2 + b^2 + c^2 + d^2 = 1) : rep a b c d * rep a (-b) (-c) (-d) = 1 := by
  rw [rep_mul,← rep_identity]; apply rep_congr
  · linear_combination h
  all_goals ring
theorem A_mul_conj (θ : ℝ) : A θ * rep (C θ) (-S θ) 0 0 = 1 := by simpa only [A,neg_zero] using (rep_mul_conj (a:=C θ) (b:=S θ) (c:=0) (d:=0) (by rw [C_sq]; ring))
theorem B_mul_conj (θ : ℝ) : B θ * rep (C θ) 0 (-S θ) 0 = 1 := by simpa only [B,neg_zero] using (rep_mul_conj (a:=C θ) (b:=0) (c:=S θ) (d:=0) (by rw [C_sq]; ring))
theorem A_inv (θ : ℝ) : (A θ)⁻¹ = rep (C θ) (-S θ) 0 0 := Matrix.inv_eq_right_inv (A_mul_conj θ)
theorem B_inv (θ : ℝ) : (B θ)⁻¹ = rep (C θ) 0 (-S θ) 0 := Matrix.inv_eq_right_inv (B_mul_conj θ)
def adRep (a b c d : ℂ) : WilsonTrace.Color ℂ := !![a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c);
     2*(b*c+a*d),a^2-b^2+c^2-d^2,2*(c*d-a*b);
     2*(b*d-a*c),2*(c*d+a*b),a^2-b^2-c^2+d^2]
theorem adRep_action (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) (p : Fin 3 → ℂ) : rep a b c d * color p * (rep a b c d)⁻¹ = color (adRep a b c d *ᵥ p) := by rw [Matrix.inv_eq_right_inv (rep_mul_conj h)]; unfold color; rw [rep_mul,rep_mul]; apply rep_congr <;> simp [adRep,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
theorem rotation_A (θ : ℝ) (p : Fin 3 → ℂ) : A θ * color p * (A θ)⁻¹ = color (rx (s θ) (r θ) *ᵥ p) := by
  rw [A,adRep_action (C θ) (S θ) 0 0 (by rw [C_sq]; ring),sc,ss]
  exact congrArg color (congrArg (fun W : WilsonTrace.Color ℂ => W *ᵥ p) (Matrix.ext (by simp [color_forall,adRep,rx,C_sq] <;> (repeat' apply And.intro) <;> ring)))
theorem rotation_B (φ : ℝ) (p : Fin 3 → ℂ) : B φ * color p * (B φ)⁻¹ = color (ry (s φ) (r φ) *ᵥ p) := by
  rw [B,adRep_action (C φ) 0 (S φ) 0 (by rw [C_sq]; ring),sc,ss]
  exact congrArg color (congrArg (fun W : WilsonTrace.Color ℂ => W *ᵥ p) (Matrix.ext (by simp [color_forall,adRep,ry,C_sq] <;> (repeat' apply And.intro) <;> ring)))
theorem face (θ φ : ℝ) : A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹ = rep (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ) := by
  rw [A_inv,B_inv,sc,sc,ss,ss]; unfold A B; rw [rep_mul,rep_mul,rep_mul]
  apply rep_congr <;> ring_nf
  all_goals simp only [C_sq]; ring
theorem face_spin_matrix (θ φ : ℝ) : spin (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ) = (1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ) := Matrix.ext (by simp [color_forall,spin,N] <;> (repeat' apply And.intro) <;> ring)
theorem face_spin (θ φ : ℝ) (p q : Fin 3 → ℂ) : -halfTrace (color p * color q * (A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹)) = p ⬝ᵥ (((1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ)) *ᵥ q) := by rw [face,spin_pair,face_spin_matrix]
/-! The adjoint rotation of the plaquette and the two spin identities used in the four-corner matrix calculation. -/
theorem spin_adRep (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) : spin a b c d * adRep a b c d = (spin a b c d)ᵀ := by
  suffices spin a b c d * adRep a b c d = (a^2 + b^2 + c^2 + d^2) • (spin a b c d)ᵀ by simpa [h] using this
  exact Matrix.ext (by simp [color_forall,spin,adRep,mul_apply,Fin.sum_univ_three] <;> (repeat' apply And.intro) <;> ring)
theorem unit_face (θ φ : ℝ) : (1-2*r θ*r φ)^2 + (2*s θ*r φ)^2 + (-2*r θ*s φ)^2 + (2*s θ*s φ)^2 = 1 := by simp only [mul_pow,sc_identity]; ring
def F (θ φ : ℝ) := adRep (1-2*r θ*r φ) (2*s θ*r φ) (-2*r θ*s φ) (2*s θ*s φ)
def T (θ φ : ℝ) := (1 : WilsonTrace.Color ℂ) + N (s θ) (r θ) (s φ) (r φ)
theorem rotation_face (θ φ : ℝ) (p : Fin 3 → ℂ) : let P := A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹
    P * color p * P⁻¹ = color (F θ φ *ᵥ p) := by dsimp only; rw [face]; exact adRep_action _ _ _ _ (unit_face θ φ) p
theorem T_mul_F (θ φ : ℝ) : T θ φ * F θ φ = (T θ φ)ᵀ := by rw [T,← face_spin_matrix]; exact spin_adRep _ _ _ _ (unit_face θ φ)
theorem Ft_mul_Tt (θ φ : ℝ) : (F θ φ)ᵀ * (T θ φ)ᵀ = T θ φ := by rw [← transpose_mul, T_mul_F,transpose_transpose]
local notation "R" => WilsonTrace.Color ℂ
/-! The four corners of a left-increment Wilson plaquette. U and V are the rotations of the two background links with Fourier phases.
The row phases are reversed. The final summand on each block is DD*. The free mass and the two inactive directions add a scalar shift.
-/
def U (u : ℂ) (θ : ℝ) : R := u • rx (s θ) (r θ)
def Ur (ur : ℂ) (θ : ℝ) : R := ur • rx (-s θ) (r θ)
def V (v : ℂ) (φ : ℝ) : R := v • ry (s φ) (r φ)
def Vr (vr : ℂ) (φ : ℝ) : R := vr • ry (-s φ) (r φ)
def alpha (θ φ : ℝ) : R := (1-2*r θ*r φ) • (1:R)
def slot0 (u ur v vr : ℂ) (θ φ : ℝ) := 2*alpha θ φ + T θ φ * (-(F θ φ * V v φ)) + (-(Vr vr φ * (F θ φ)ᵀ)) * (T θ φ)ᵀ + (U u θ - 1) * (Ur ur θ - 1)
def slot1 (u ur v vr : ℂ) (θ φ : ℝ) := 2*alpha θ φ + Ur ur θ * T θ φ * (-F θ φ) + (-(F θ φ)ᵀ) * (T θ φ)ᵀ * U u θ + (V v φ - 1) * (Vr vr φ - 1)
def slot01 (u vr : ℂ) (θ φ : ℝ) := T θ φ * U u θ + T θ φ * (-F θ φ) + (-(Vr vr φ * (F θ φ)ᵀ)) * (T θ φ)ᵀ * U u θ + (-(Vr vr φ * (F θ φ)ᵀ)) * T θ φ * (-F θ φ) + (U u θ - 1) * (Vr vr φ - 1)
def fourCorners (a u ur v vr : ℂ) (θ φ : ℝ) := let m := (a - 4 + u + ur + v + vr) • (1:R)
  fromBlocks (m + slot0 u ur v vr θ φ) (slot01 u vr θ φ) (slot01 ur v θ φ)ᵀ (m + slot1 u ur v vr θ φ)
variable (a u ur v vr : ℂ) (θ φ : ℝ)
theorem rotation_units (hu : u * ur = 1) : U u θ * Ur ur θ = 1 ∧ V u θ * Vr ur θ = 1 := by
  constructor <;> simp only [U,Ur,V,Vr,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu,(mul_comm ur u).trans hu,one_smul]
  all_goals apply Matrix.ext; simp [color_forall,rx,ry,mul_apply,Fin.sum_univ_three] <;> (repeat' apply And.intro) <;> ring_nf
  all_goals rw [sc_identity]; ring
theorem laplace_sum : delta a u ur v vr (s θ) (r θ) (s φ) (r φ) = (a - 4 + u + ur + v + vr) • (1:R) + (2-U u θ-Ur ur θ) + (2-V v φ-Vr vr φ) := by unfold delta pure0 pure1 U Ur V Vr; rw [show (2:R) = (2:ℂ) • (1:R) by simp [two_smul,one_add_one_eq_two]]; module
theorem corner_to_stencil (hu : u * ur = 1) (hv : v * vr = 1) : fourCorners a u ur v vr θ φ = stencil a u ur v vr (s θ) (r θ) (s φ) (r φ) := by
  have dir (X Y : R) (e : X*Y=1) : (X-1)*(Y-1) = 2-X-Y := (by rw [sub_mul,mul_sub,e,one_mul,mul_one,← one_add_one_eq_two]; abel); have al : 2*(alpha θ φ-1) = (-4*r θ*r φ) • (1:R) := by rw [two_mul,alpha]; module
  have o (x y : ℂ) : slot01 x y θ φ = off x y (s θ) (r θ) (s φ) (r φ) := (by rw [slot01, WilsonTrace.cross01 _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ)]; unfold off T U Vr; rw [transpose_add,transpose_one,add_sub_cancel_left,add_sub_add_left_eq_sub]); unfold fourCorners stencil slot0 slot1; dsimp only; rw [WilsonTrace.corner0 _ _ _ _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ), WilsonTrace.corner1 _ _ _ _ _ _ _ _ _ (T_mul_F θ φ) (Ft_mul_Tt θ φ), dir _ _ (rotation_units u ur θ hu).1,dir _ _ (rotation_units v vr φ hv).2,al, o u vr,o ur v,laplace_sum]; unfold T diag0 diag1 U Ur V Vr; rw [transpose_add,transpose_one,add_sub_cancel_left,add_sub_cancel_left]
  refine congrArg₂ (fun x y : R => fromBlocks x (off u vr (s θ) (r θ) (s φ) (r φ)) (off ur v (s θ) (r θ) (s φ) (r φ))ᵀ y) ?_ ?_ <;> abel
end  open WilsonJacobi  section
local notation "M" => ComplexMatrix2
local notation "Vec" => Fin 3 → ℂ
theorem local_second (X Y Z W C : M) : deriv (deriv (fun t => 1-tr (increment X t * increment Y t * increment Z t * increment W t * C))) 0 = -tr (ordered X Y Z W * C) := local_second_trace (1/2) X Y Z W C
theorem A_unit (θ : ℝ) : IsUnit (A θ) := IsUnit.of_mul_eq_one _ (A_mul_conj θ)
theorem B_unit (φ : ℝ) : IsUnit (B φ) := IsUnit.of_mul_eq_one _ (B_mul_conj φ)
theorem neg_color (p : Vec) : color (-p) = -color p := Matrix.ext (by simp [Fin.forall_fin_two,color,rep] <;> (repeat' apply And.intro) <;> ring)
noncomputable def loop (θ φ : ℝ) := A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹
theorem third_slot (θ φ : ℝ) (p : Vec) : let D := A θ * B φ * (A θ)⁻¹
    D * (-color p) * D⁻¹ = color (-(F θ φ * ry (s φ) (r φ)) *ᵥ p) := by
  have h : A θ * B φ * (A θ)⁻¹ = loop θ φ * B φ := (by rw [loop,mul_assoc _ (B φ)⁻¹ (B φ), Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (B_unit φ)),mul_one]); dsimp only; rw [h, Matrix.mul_inv_rev,neg_mulVec,neg_color,← mulVec_mulVec,← rotation_face,← rotation_B]; simp only [loop,mul_neg,neg_mul,mul_assoc]
noncomputable def price (J K : M) (p q u v : Vec) (t : ℝ) := 1 - tr (increment (color p) t * J * (increment (color q) t * K) * (increment (color u) t * J)⁻¹ * (increment (color v) t * K)⁻¹)
theorem price_second (θ φ : ℝ) (p q u v : Vec) : deriv (deriv (price (A θ) (B φ) p q u v)) 0 = -tr (ordered (color p) (color (rx (s θ) (r θ) *ᵥ q)) (color (-(F θ φ * ry (s φ) (r φ)) *ᵥ u)) (color (-(F θ φ) *ᵥ v)) * loop θ φ) := by have e : A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹ * (-color v) * (A θ * B φ * (A θ)⁻¹ * (B φ)⁻¹)⁻¹ = color (-(F θ φ) *ᵥ v) := (by rw [mul_neg,neg_mul,rotation_face,neg_mulVec,neg_color]); unfold price; simp only [change_word (A θ) (B φ) _ _ _ _ (A_unit θ) (B_unit φ),rotation_A,third_slot,e]; exact local_second _ _ _ _ _
end  open HelixRank  /-! Specialize the four-corner calculation to the physical Fourier phases. The scalar shift contains only the other two directions and mass. -/
theorem ph_val (x : ℝ) : ph x = (Real.cos x : ℂ) + Complex.I * Real.sin x := by rw [ph,mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,mul_comm]
theorem ph_inv (x : ℝ) : (ph x)⁻¹ = (Real.cos x : ℂ) - Complex.I * Real.sin x := by rw [show (ph x)⁻¹ = ph (-x) by rw [ph,ph,Complex.ofReal_neg,mul_neg,Complex.exp_neg], ph_val,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,sub_eq_add_neg]
noncomputable def spectator (μ : AmbientSpace → ℝ) (q : AmbientSpace) : ℂ := (((2 - 2 * Real.cos (q 2)) + (2 - 2 * Real.cos (q 3)) + μ q : ℝ) : ℂ)
theorem spectator_val (μ : AmbientSpace → ℝ) (q : AmbientSpace) : spectator μ q = ((latticeSymbol q + μ q : ℝ) : ℂ) - 4 + ph (q 0) + (ph (q 0))⁻¹ + ph (q 1) + (ph (q 1))⁻¹ := by rw [spectator,latticeSymbol,Fin.sum_univ_four,ph_inv,ph_inv,ph_val,ph_val]; push_cast; ring
noncomputable def cornersAt (μ : AmbientSpace → ℝ) (q : AmbientSpace) (θ φ : ℝ) : WilsonJacobi.E := let m := spectator μ q • (1:WilsonTrace.Color ℂ); let u := ph (q 0); let v := ph (q 1)
  fromBlocks (m + slot0 u u⁻¹ v v⁻¹ θ φ) (slot01 u v⁻¹ θ φ) (slot01 u⁻¹ v θ φ)ᵀ (m + slot1 u u⁻¹ v v⁻¹ θ φ)
theorem cornersAt_eq (μ : AmbientSpace → ℝ) (q : AmbientSpace) : cornersAt μ q = compactSymbol μ q := by funext θ φ; have h (x : ℝ) : ph x * (ph x)⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _); rw [cornersAt,spectator_val]; exact (corner_to_stencil _ _ _ _ _ θ φ (h (q 0)) (h (q 1))).trans (by rw [ph_inv,ph_inv,ph_val,ph_val]; rfl)
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli  end  namespace YangMills.Construction.RunningCouplingSlope.Quiet  open Matrix Tower  section  variable {L n k : ℕ} [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]  /-! The gauge correction factors through one three-color field on the top lattice. R is the actual iterated average. No isometry identity for R is used. -/
abbrev TopColor (L n k : ℕ) := Fin 3 × Vertex L n k k
def upper (P : PauliCoordinates L n k) : vertexFunctionSpace L n k k →ₗ[ℝ] (TopColor L n k → ℝ) := LinearMap.pi fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : GhostCoordIndex L n k => ℝ) (.inr i)).comp (P.ghostCoords.toLinearMap ∘ₗ LinearMap.inr ℝ _ _)
theorem upper_pair (P : PauliCoordinates L n k) (x y : vertexFunctionSpace L n k k) : upper P x ⬝ᵥ upper P y = (traceFinsumPairing x.val y.val).re := (P.upper_pairing (0,x) (0,y)).symm
end  variable {L n k : ℕ}  /-! Before the gauge projection the fine form has a local Wilson stencil. -/
def unprojected (U : Field L n k) (b : edgeFormSpace L n k 0) : ℝ := Tower.leftSecondDeriv (plaquetteAction L n k) U b b + traceFinsumNorm (covDiffRealTranspose L n k U b).val ^ 2
theorem residual_add (U : Field L n k) (b c : edgeFormSpace L n k 0) : gaugeSliceResidual U (b+c) = gaugeSliceResidual U b + gaugeSliceResidual U c := by simp only [gaugeSliceResidual,map_add,smul_add]; abel
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]
def basisFine (P : PauliCoordinates L n k) (i : Fine L n k) := (P.formCoords.symm (Sum.elim (Pi.single i 1) 0)).1
def unprojectedMatrix (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ := Matrix.of fun i j => (unprojected U (basisFine P i + basisFine P j) - unprojected U (basisFine P i) - unprojected U (basisFine P j))/2
/-- The projection changes only the Gram matrix of the divergence. -/
def defect (P : PauliCoordinates L n k) (U : Field L n k) : Matrix (Fine L n k) (Fine L n k) ℝ := let D := fun i => lower P (covDiffRealTranspose L n k U (basisFine P i)); let G := fun i => lower P (gaugeSliceResidual U (basisFine P i))
  Matrix.of fun i j => D i ⬝ᵥ D j - G i ⬝ᵥ G j
theorem fineMatrix_factor (P : PauliCoordinates L n k) (U : Field L n k) : fineMatrix P U = unprojectedMatrix P U - defect P U := by
  ext i j
  have h : (Sum.elim (Pi.single i (1:ℝ) + Pi.single j 1) 0 : LevelFormIndex L n k → ℝ) = Sum.elim (Pi.single i 1) 0 + Sum.elim (Pi.single j 1) 0 := funext fun z => by cases z <;> simp only [Pi.add_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,add_zero]
  simp only [fineMatrix,of_apply,h,map_add,Prod.fst_add,Matrix.sub_apply]; change (fineForm U (basisFine P i + basisFine P j) - fineForm U (basisFine P i) - fineForm U (basisFine P j))/2 = _; simp only [fineForm,unprojectedMatrix,unprojected,defect,of_apply,lower_square P, residual_add,map_add,add_dotProduct,dotProduct_add]; rw [dotProduct_comm (lower P (gaugeSliceResidual U (basisFine P j))) (lower P (gaugeSliceResidual U (basisFine P i))), dotProduct_comm (lower P (covDiffRealTranspose L n k U (basisFine P j))) (lower P (covDiffRealTranspose L n k U (basisFine P i)))]; ring
end YangMills.Construction.RunningCouplingSlope.Quiet  namespace YangMills.Construction.RunningCouplingSlope.Helix  open Tower Matrix  variable {L n k : ℕ}  section  open Filter Topology HelixRank InfiniteLattice  open scoped Matrix.Norms.L2Operator  variable {C a : ℝ}  /-! The comparison now follows from pointwise matrix actions. There are no determinant identities, Taylor coefficients or summation identities in the hypotheses. Bulk masses and the six-dimensional symbol are fixed. -/
def realLift {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) := Complex.ofRealHom.mapMatrix A
theorem realLift_log {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : logDet (realLift A) = Real.log |A.det| := by rw [logDet,realLift,← RingHom.map_det]; simp
theorem grid_change {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) (B : AmbientSpace → Plane → ℝ) (x : Plane) : gridEnergy u (B ∘ mom u) x = gridEnergy v (B ∘ mom v) x := by subst v; rfl
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]
def realGhost (P : PauliCoordinates L n k) (x : Plane) := realLift (Quiet.ghostReal P (quietPoint (links L n k x.1 x.2)))
def realEdge (P : PauliCoordinates L n k) (a : ℝ) (x : Plane) := let U := links L n k x.1 x.2
  realLift (Quiet.edgeBlock P a U (Quiet.fineMatrix P U))
omit [DecidableEq (GhostCoordIndex L n k)] in
theorem realEdge_ne (P : PauliCoordinates L n k) (x : Plane) (h : (realEdge P a x).det ≠ 0) : Quiet.edgeDet P a x ≠ 0 := by unfold realEdge realLift at h; dsimp only at h; rw [← RingHom.map_det] at h; exact fun hz => h ((congrArg Complex.ofRealHom hz).trans (map_zero _))
theorem reduced_lift (P : PauliCoordinates L n k) (a : ℝ) (x : Plane) : (logDet (realGhost P x) - logDet (realEdge P a x)/2) / ((2*L^n : ℕ):ℝ)^4 = Quiet.reducedEnergy P a x.1 x.2 := by unfold realGhost realEdge; dsimp only; rw [realLift_log,realLift_log]; rfl
theorem energy_of_actions [NeZero L] {r : ℕ} (hr : L^k = 2*r+1) (ha : 0 < a) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k) (g : Momentum (2*L^n) → Ghost C) (e : Momentum (2*L^n) → HelixRank.Edge C) {U : Stencil} (hd : MatrixActions (2*L^n) r (realGhost P) (realEdge P a) g e U) : ∃ c, (fun x : Plane => energy a L k n x.1 x.2) =ᶠ[𝓝 0] (fun x => c + (gridEnergy (2*L^(n+k)) ((fun q => WilsonJacobi.physical ((L:ℝ)^k)⁻¹ (U q)) ∘ mom _) x + gridEnergy (2*L^n) (fiberEnergy g e) x)) := by
  obtain ⟨c,h⟩ := hd.readout; let w := ((Fintype.card (Quiet.Noise L n k) : ℝ) * Real.log a / 2) / ((2 * L ^ n : ℕ) : ℝ)^4; refine ⟨c-w, ?_⟩; filter_upwards [h,(Quiet.link_energy hL hn ha P)] with x hx hy; have he := hx.2.2; rw [reduced_lift] at he
  rw [hy (realEdge_ne P x hx.1),he,grid_change (show 2*L^(n+k) = 2*L^n*(2*r+1) by rw [pow_add,hr,mul_assoc]),
    show (L : ℝ)^k = (↑(2*r+1:ℕ):ℝ) by rw [← hr,Nat.cast_pow]]
  exact (sub_add_eq_add_sub ..).symm
end  section  open FlatMode PeriodicLattice TheStatementsProvedTogether  /-! Real v186 ghost and edge coordinates indexed by a cell variable and a top site. Every fine site occurs exactly once, with the same centered site representative used in the local Parseval identity. -/
theorem cell_bijective (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (i i' : ℤ) (hi : -(n : ℤ) ≤ i) (he : i' = i + k) : Function.Bijective (fun x : Alias (L^k) × Site L n i => offsetSite (x.2.toSublattice i') (digit x.1)) := by subst i'; have hb := block_bij hL.1 ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).2 i k hi); have hc := (torus_block_partition_properties L n hL hn i k 0 hi).2.1; exact ⟨(by rintro ⟨s,y⟩ ⟨t,z⟩ h; change refinedOffsetSite k y (digit s) = refinedOffsetSite k z (digit t) at h; obtain ⟨hy, hz⟩ := (hb y).mapsTo (Set.mem_univ s), (hb z).mapsTo (Set.mem_univ t); rw [Function.comp_apply, ← h] at hz; obtain rfl : y = z := (hc _ hy.2).unique hy hz; exact Prod.ext ((hb y).injOn (Set.mem_univ s) (Set.mem_univ t) h) rfl), fun x => (by obtain ⟨y,hy⟩ := (hc x x.property).exists; obtain ⟨s,_,h⟩ := (hb y).surjOn (show x ∈ sitesIn (refinedBlock k y) from hy); exact ⟨(s,y),h⟩)⟩
def cellIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : Alias (L^k) × Vertex L n k k ≃ Vertex L n k 0 := Equiv.ofBijective _ (cell_bijective hL hn k _ _ (by unfold levelDepth; omega) (by unfold levelDepth; omega))
abbrev slots (A : Type) (m : ℕ) := (A × Alias m) ⊕ A
def siteIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) (A : Type) : slots A (L^k) × Vertex L n k k ≃ (A × Vertex L n k 0 ⊕ A × Vertex L n k k) := (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl A) (cellIndex hL hn k))) (Equiv.refl _))
def ghostIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : slots (Fin 3) (L^k) × Vertex L n k k ≃ GhostCoordIndex L n k := siteIndex hL hn k _
def edgeIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : slots (Fin 3 × Fin 4) (L^k) × Vertex L n k k ≃ (Quiet.Fine L n k ⊕ Quiet.Top L n k) := (siteIndex hL hn k _).trans (Equiv.sumCongr ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (Nat.zero_le k)))) ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (le_refl k)))))
open Filter Topology HelixRank  variable [NeZero L]  /-! A single row of physical cells determines each reduced determinant. The only changes of coordinates left to supply act inside one block, so their dimension is independent of the number of top sites. -/
theorem TopWaves.unit_norm {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) (t : Vertex L n k k) : ‖ψ p t‖ = 1 := by obtain ⟨z,hz⟩ := ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k) (by unfold levelDepth;omega)).1 0 t; simp [hz,h.shift,h.at_zero,norm_prod,norm_zpow,ph_norm]
theorem TopWaves.multiplicative {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) (x y : Vertex L n k k) : ψ p (x+y) = ψ p x * ψ p y := by obtain ⟨z,rfl⟩ := ((torus_lattice_coordinate_description L n hL.1 hL.2 hn).1 (levelDepth k k) (by unfold levelDepth;omega)).1 0 x; rw [show offsetSite 0 z + y = offsetSite y z by simp [offsetSite,add_comm], h.shift,h.shift,h.at_zero,mul_one]
/-- Shifting one site separates distinct momenta. This Gram identity gives both the determinant split and Parseval with the same waves. -/
theorem TopWaves.gram {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) : let F := Matrix.of fun x p => ψ p (topIndex L n k x)
    Fᴴ * F = (Fintype.card (TopLabel L n) : ℝ) • (1 : Matrix _ _ ℂ) := by
  intro F; ext p q; simp only [Matrix.mul_apply,F,Matrix.conjTranspose_apply,of_apply, Matrix.smul_apply,Matrix.one_apply,Complex.real_smul,Complex.star_def]; by_cases he : p = q
  · subst q; simp [mul_comm (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit_norm hL hn]
  rw [ite_eq_right he,mul_zero]; obtain ⟨μ,hμ⟩ := mom_separate he; let e := topIndex L n k; let u := unitStep L n (levelDepth k k) μ; let σ := e.trans ((Equiv.addRight u).trans e.symm); have hs (x r : TopLabel L n) : ψ r (e (σ x)) = ph (mom _ r μ) * ψ r (e x) := by rw [(show e (σ x) = offsetSite (e x) (fun ν => if ν = μ then 1 else 0) by simp [σ,offsetSite,ite_smul,u]),h.shift,Fintype.prod_eq_single μ]; · { simp }; · { intro ν hn; simp [hn] }
  let f := fun x => starRingEnd ℂ (ψ p (e x)) * ψ q (e x)
  suffices ht : ph (mom _ p μ) * ∑ x, f x = ph (mom _ q μ) * ∑ x, f x from (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr ht))).resolve_left (sub_ne_zero.mpr hμ)
  conv_lhs => rw [← Equiv.sum_comp σ f]
  rw [Finset.mul_sum,Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; simp only [f,hs,map_mul]; rw [← mul_assoc,← mul_assoc (ph _) (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,ph_norm, one_pow,Complex.ofReal_one,one_mul,mul_left_comm]
theorem TopWaves.split [Fintype (Vertex L n k k)] {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) {I H : Type} [Fintype H] [DecidableEq H] {u : H × Vertex L n k k ≃ I} {A : Plane → Matrix I I ℂ} (hp : ∀ᶠ x in 𝓝 0, PeriodicRows u (A x)) (S T : TopLabel L n → Tile H) (hu : ∀ p, IsUnit (S p) ∧ IsUnit (T p)) :
    Splits A (fun p x => S p * blockRow u (ψ p) (A x) * T p) := split_by_row (topIndex L n k) u ψ (fourier_unit (h.gram hL hn)) (h.multiplicative hL hn) S T hu hp
end  section  open HelixRank  variable {A B C J K S : Type} [AddCommGroup S] [Fintype S]  /-! Fourier coefficients of a rectangular real block. -/
def rectRow (u : A × S ≃ J) (v : B × S ≃ K) (X : Matrix J K ℝ) (ψ : S → ℂ) : Matrix A B ℂ := Matrix.of fun i j => ∑ t, (X (u (i,0)) (v (j,t)) : ℂ) * ψ t
def shiftRows (u : A × S ≃ J) (v : B × S ≃ K) (X : Matrix J K ℝ) := ∀ i j t s, X (u (i,t)) (v (j,s+t)) = X (u (i,0)) (v (j,s))
theorem rect_sub (u : A × S ≃ J) (v : B × S ≃ K) (X Y : Matrix J K ℝ) (ψ : S → ℂ) : rectRow u v (X-Y) ψ = rectRow u v X ψ - rectRow u v Y ψ := by ext i j; simp only [rectRow,Matrix.sub_apply,of_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
end  open FlatMode Quiet  variable [NeZero L] [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]  /-! Exactly three top colors intervene in the first-row correction at each momentum if the averaged divergence commutes with translation. -/
abbrev EdgeColors (m : ℕ) := (Fin 3 × Fin 4) × Alias m
def fineIndex (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (k : ℕ) : EdgeColors (L^k) × Vertex L n k k ≃ Quiet.Fine L n k := ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (cellIndex hL hn k))).trans ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (axisIndex hL (Nat.zero_le k))))
end YangMills.Construction.RunningCouplingSlope.Helix  end  namespace YangMills.Construction.RunningCouplingSlope.Helix  open Matrix Filter Topology HelixRank FlatMode  open scoped ComplexConjugate  open Tower PeriodicLattice  variable {L n k : ℕ} [NeZero L]
theorem TopWaves.conj_neg {ψ : TopLabel L n → Vertex L n k k → ℂ} (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) (x : Vertex L n k k) : conj (ψ p (-x)) = ψ p x := by have hn1 := h.unit_norm hL hn p (-x); apply mul_left_cancel₀ (norm_ne_zero_iff.mp (ne_zero_of_eq_one hn1)); rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn1,one_pow,Complex.ofReal_one, ← h.multiplicative hL hn,neg_add_cancel,h.at_zero]
end YangMills.Construction.RunningCouplingSlope.Helix  namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli  open Matrix FlatMode HelixRank Filter Topology  open scoped Kronecker  open Tower PeriodicLattice  variable {A : Type} {m L n k : ℕ}
noncomputable abbrev Cells (A : Type) (m : ℕ) := A × Alias m
local notation "I" => Vertex L n k 0
local notation "T" => Vertex L n k k
variable [Fintype (Vertex L n k k)]
/-- Sum the matrix entries in one physical row against the top character. -/ noncomputable def cellRow (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (ψ : T → ℂ) (H : I → A → I → A → ℂ) : Matrix (Cells A (L^k)) (Cells A (L^k)) ℂ := Matrix.of fun x y => ∑ r, H (cellIndex hL hn k (x.2,0)) x.1 (cellIndex hL hn k (y.2,r)) y.1 * ψ r
/-- Combining the two characters recovers an ordinary wave on the fine lattice, so a single change of summation index proves the alias formula. -/ theorem alias_column [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (ψ : T → ℂ) (hψ : ψ 0 = 1) (q : Fin 4 → Fin (L^k) → ℝ) (φ : Alias (L^k) → I → ℂ) (hw : ∀ i, IsWave q i (φ i)) (hr : ∀ i y, φ i (y.toSublattice (levelDepth k 0)) = ψ y) (H : I → A → I → A → ℂ) (D : Alias (L^k) → Matrix A A ℂ) (he : ∀ i x u v, ∑ y, H x u y v * φ i y = φ i x * D i u v) (u v : A) (t i : Alias (L^k)) : let F := aliasMatrix q; (∑ s, cellRow hL hn ψ H (u,t) (v,s) * F s i) = F t i * D i u v := by
  intro F; let c := (((L^k:ℕ):ℂ)^2)⁻¹; have hf (s y) : c * φ i (cellIndex hL hn k (s,y)) = F s i * ψ y := show c * φ i (offsetSite ((y:T).toSublattice _) (digit s)) = _ by rw [hw i,hr,← mul_assoc]; rfl
  have h := congrArg (c * ·) (he i (cellIndex hL hn k (t,0)) u v)
  rw [← Equiv.sum_comp (cellIndex hL hn k),Fintype.sum_prod_type,← mul_assoc,hf,hψ,mul_one] at h; refine Eq.trans ?_ h; simp only [cellRow,of_apply,Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by rw [mul_left_comm c,hf,mul_assoc,mul_comm (ψ y)]
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli  noncomputable section  section  open scoped Matrix.Norms.L2Operator ComplexConjugate  namespace YangMills.Construction.RunningCouplingSlope.Helix  open Matrix Filter Topology HelixRank  section  variable {A B C S I J K : Type} [AddCommGroup S] {u : A × S ≃ I} {v : B × S ≃ J} {w : C × S ≃ K} {ψ : S → ℂ}
noncomputable def shiftedCells (u : A × S ≃ I) (v : B × S ≃ J) (X : Matrix I J ℂ) := ∀ i j t s, X (u (i,t)) (v (j,s+t)) = X (u (i,0)) (v (j,s))
theorem shiftedCells.translate {X : Matrix I J ℂ} (h : shiftedCells u v X) (i : A) (j : B) (x y t : S) : X (u (i,x+t)) (v (j,y+t)) = X (u (i,x)) (v (j,y)) := by have he := (h i j (x+t) (y-x)).trans (h i j x (y-x)).symm; rwa [← add_assoc,sub_add_cancel] at he
theorem shiftedCells.adjoint {X : Matrix I J ℂ} (h : shiftedCells u v X) : shiftedCells v u Xᴴ := by intro i j t s; have he := h.translate j i s 0 t; rw [zero_add] at he; exact congrArg star he
variable [Fintype S]
noncomputable def waveRow (u : A × S ≃ I) (v : B × S ≃ J) (X : Matrix I J ℂ) (ψ : S → ℂ) := Matrix.of fun i j => ∑ t, X (u (i,0)) (v (j,t)) * ψ t
/-- Translation of a row only changes the Fourier phase. -/ theorem shiftedCells.row_sum {X : Matrix I J ℂ} (hX : shiftedCells u v X) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (i j t) : (∑ s, X (u (i,t)) (v (j,s)) * ψ s) = ψ t * waveRow u v X ψ i j := by rw [← Equiv.sum_comp (Equiv.addRight t),waveRow,of_apply,Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [Equiv.coe_addRight,hX i j t s,hw]; ring
section  variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]  /-! A periodic rectangular matrix acts isometrically on one mode up to the action of its first-row transform. Compressing a jet to a mode therefore keeps the same bound for every derivative. -/
noncomputable def embedMode (u : A × S ≃ I) (ψ : S → ℂ) : Matrix I A ℂ := Matrix.of fun i j => if (u.symm i).1 = j then
    (Real.sqrt (Fintype.card S))⁻¹ • ψ (u.symm i).2 else 0
omit [DecidableEq I] in
theorem embedMode_iso (u : A × S ≃ I) (hψ : ∀ x, ‖ψ x‖ = 1) : (embedMode u ψ)ᴴ * embedMode u ψ = 1 := by have hn : (0:ℝ) < Fintype.card S := (by positivity); ext i j; rw [Matrix.mul_apply,← Equiv.sum_comp u,Fintype.sum_prod_type]; open Classical in exact if he : i = j then (by subst j; have hs (x : S) : conj ((Real.sqrt (Fintype.card S))⁻¹ • ψ x) * ((Real.sqrt (Fintype.card S))⁻¹ • ψ x) = ((Fintype.card S : ℂ))⁻¹ := (by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_smul,hψ,mul_one, Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hn.le]; simp); simp only [Complex.real_smul,Complex.ofReal_inv,map_mul,map_inv₀,Complex.conj_ofReal] at hs; simp [embedMode,hs,apply_ite (starRingEnd ℂ),ite_mul,nsmul_eq_mul]) else (by simp [embedMode,he,Ne.symm he,apply_ite (starRingEnd ℂ),ite_mul])
omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem embedMode_intertwine {X : Matrix I J ℂ} (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (hX : shiftedCells u v X) : X * embedMode v ψ = embedMode u ψ * waveRow u v X ψ := by ext r j; obtain ⟨⟨i,t⟩,rfl⟩ := u.surjective r; rw [Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type,Matrix.mul_apply]; simp only [embedMode,of_apply,Equiv.symm_apply_apply,mul_ite,ite_mul, mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq', Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_smul_comm,← Finset.smul_sum, hX.row_sum hw,smul_mul_assoc]
theorem norm_compression {P : Matrix A I ℂ} {Q : Matrix J B ℂ} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (M : Matrix I J ℂ) : ‖P * (M * Q)‖ ≤ ‖M‖ := by exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)))
theorem compress_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Matrix I J ℂ} {Y : E → Matrix A B ℂ} {k : ℕ} {C : ℝ} (hX : Jet X k C) (P : Matrix I A ℂ) (Q : Matrix J B ℂ) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) (he : ∀ᶠ x in 𝓝 (0:E), X x * Q = P * Y x) : Jet Y k C := by let T := ((matrixProduct A I B).1 Pᴴ).comp ((matrixProduct I J B).1.flip Q); have hb := hX.contract T.toLinearMap (fun M => norm_compression ((Matrix.l2_opNorm_conjTranspose P).le.trans (iso_bound hp)) (iso_bound hq) M); exact hb.congr (show Y =ᶠ[𝓝 0] fun x => T (X x) by filter_upwards [he] with x hx; change Y x = Pᴴ * (X x * Q); rw [hx,← Matrix.mul_assoc,hp,Matrix.one_mul])
theorem waveRow_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Matrix I J ℂ} {k : ℕ} {C : ℝ} (hX : Jet X k C) (hψ : ∀ x, ‖ψ x‖ = 1) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : ∀ᶠ z in 𝓝 0, shiftedCells u v (X z)) : Jet (fun z => waveRow u v (X z) ψ) k C := compress_jet hX _ _ (embedMode_iso u hψ) (embedMode_iso v hψ) (hp.mono fun _ hz => embedMode_intertwine hw hz)
end  /-! Rectangular mode extraction respects adjoints and products. -/
theorem shiftedCells.mul [Fintype B] [Fintype J] {X : Matrix I J ℂ} {Y : Matrix J K ℂ} (hX : shiftedCells u v X) (hY : shiftedCells v w Y) : shiftedCells u w (X * Y) := by intro i j t s; simp only [Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_; rw [← Equiv.sum_comp (Equiv.addRight t)]; exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hX i b t y) (hY.translate b j y s t)
theorem waveRow_adjoint {X : Matrix I J ℂ} (h : shiftedCells u v X) (hψ : ∀ x, conj (ψ (-x)) = ψ x) : waveRow v u Xᴴ ψ = (waveRow u v X ψ)ᴴ := by ext i j; rw [waveRow,of_apply,Matrix.conjTranspose_apply,waveRow,of_apply, star_sum,← Equiv.sum_comp (Equiv.neg S)]; refine Finset.sum_congr rfl fun s _ => ?_; have he := h j i (-s) s; rw [add_neg_cancel] at he; simp only [Equiv.neg_apply,Matrix.conjTranspose_apply,he,Complex.star_def,map_mul]; rw [← hψ s,Complex.conj_conj]
theorem waveRow_product [Fintype B] [Fintype J] {Y : Matrix J K ℂ} (X : Matrix I J ℂ) (hY : shiftedCells v w Y) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) : waveRow u w (X*Y) ψ = waveRow u v X ψ * waveRow v w Y ψ := by
  ext i j; rw [Matrix.mul_apply]; simp only [waveRow,of_apply,Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => by simp only [mul_assoc, ← Finset.mul_sum]; exact congrArg (X (u (i,0)) (v (b,t)) * ·) (hY.row_sum hw b j t))
/-! The rescaled row factors of a projected quadratic form. -/
noncomputable def residualFactor [Fintype A] [Fintype B] (R : Matrix A B ℂ) (Y : Matrix A C ℂ) := Yᴴ + Yᴴ - Yᴴ * R * Rᴴ
theorem waveRow_smul (r : ℝ) (X : Matrix I J ℂ) : waveRow u v (r • X) ψ = r • waveRow u v X ψ := by ext i j; simp only [waveRow,of_apply,Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum]
theorem waveRow_difference (X Y : Matrix I J ℂ) : waveRow u v (X+X-Y) ψ = waveRow u v X ψ + waveRow u v X ψ - waveRow u v Y ψ := by ext i j; simp only [waveRow,of_apply,Matrix.add_apply,Matrix.sub_apply,add_mul,sub_mul, Finset.sum_add_distrib,Finset.sum_sub_distrib]
variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]
theorem shiftedCells.residual {R : Matrix I J ℂ} {Z : Matrix I K ℂ} (hR : shiftedCells u v R) (hZ : shiftedCells u w Z) : shiftedCells w w (residualFactor R Z * Z) := by exact shiftedCells.mul (@fun i j t s => (by simp only [residualFactor,Matrix.sub_apply,Matrix.add_apply,hZ.adjoint i j t s, ((hZ.adjoint.mul hR).mul hR.adjoint) i j t s])) hZ
theorem projected_row {R : Matrix I J ℂ} {D : Matrix J K ℂ} (hR : shiftedCells u v R) (hD : shiftedCells v w D) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (hc : ∀ x, conj (ψ (-x)) = ψ x) : let T := waveRow u v R ψ; let Z := T * waveRow v w D ψ; waveRow w w (residualFactor R (R*D) * (R*D)) ψ = residualFactor T Z * Z := by
  dsimp only; simp only [waveRow_product _ (hR.mul hD) hw,residualFactor,waveRow_difference, waveRow_product _ hR.adjoint hw,waveRow_product _ hR hw,waveRow_adjoint hR hc, waveRow_adjoint (hR.mul hD) hc,waveRow_product _ hD hw]
variable [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C]
theorem residual_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {M N : ℝ} {R : E → Matrix A B ℂ} {Y : E → Matrix A C ℂ} (hr : Jet R r M) (hy : Jet Y r N) : Jet (fun x => residualFactor (R x) (Y x)) r (N+N+2^r*(2^r*N*M)*M) :=
  by simpa only [residualFactor,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using
    (hy.adjoint.add hy.adjoint).add (((hy.adjoint.matMul hr).matMul hr.adjoint).neg)
end  namespace Modal  open FlatMode Tower  section  variable {P A I S : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype A] [Fintype I] [Fintype S] [AddCommGroup S]  /-! The top-site Fourier basis is unitary after normalization. Thus independent bounds for the first rows imply the same bound upstairs. -/
abbrev Vec (X : Type) := EuclideanSpace ℂ X
def factor (P : Type) [Fintype P] : ℝ := (Real.sqrt (Fintype.card P))⁻¹
theorem normalized {F : Matrix P P ℂ} (hw : Fᴴ * F = (Fintype.card P : ℝ) • (1 : Matrix P P ℂ)) : (factor P • F)ᴴ * (factor P • F) = 1 := by rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hw,smul_smul,smul_smul]; have hp : 0 < (Fintype.card P:ℝ) := (by positivity); rw [← sq,factor,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',one_smul]
omit [Nonempty P] in
theorem norm_unitary {U : Matrix P P ℂ} (hu : Uᴴ * U = 1) (x : Vec P) : ‖U.toEuclideanLin x‖ = ‖x‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) U).norm_map_iff_adjoint_comp_self.mpr (by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) U) * Matrix.toEuclideanCLM (𝕜 := ℂ) U = 1
  rw [← map_star,← map_mul,show star U * U = 1 from hu,map_one]) x
def basis (v : P ≃ S) (ψ : P → S → ℂ) := factor P • (Matrix.of fun x p => ψ p (v x))
end  variable {P A I S : Type} [Fintype P] [DecidableEq P] [Fintype A] [Fintype I] [Fintype S] [AddCommGroup S] [DecidableEq A] [DecidableEq I]
/-- The mode embeddings used for compression already resolve the identity. Apply Parseval to the top-site coordinate for each internal index. -/ theorem parseval (u : A × S ≃ I) (v : P ≃ S) (ψ : P → S → ℂ) (hu : (basis v ψ)ᴴ * basis v ψ = 1) (x : Vec I) : ‖x‖^2 = ∑ p, ‖((embedMode u (ψ p))ᴴ).toEuclideanLin x‖^2 := by
  have ht : ((basis v ψ)ᴴ)ᴴ * (basis v ψ)ᴴ = 1 := (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mpr hu]); simp only [EuclideanSpace.norm_sq_eq]; rw [← Equiv.sum_comp u,Fintype.sum_prod_type,Finset.sum_comm (f:=fun p i => ‖((embedMode u (ψ p))ᴴ).toEuclideanLin x i‖^2)]; refine Finset.sum_congr rfl fun i _ => ?_; let y : Vec P := WithLp.toLp 2 fun t => x (u (i,v t))
  rw [← Equiv.sum_comp v]; simp only [(fun p => show ((embedMode u (ψ p))ᴴ).toEuclideanLin x i = ((basis v ψ)ᴴ).toEuclideanLin y p by
    change ((embedMode u (ψ p))ᴴ *ᵥ x.ofLp) i = ((basis v ψ)ᴴ *ᵥ y.ofLp) p; rw [mulVec,dotProduct,← Equiv.sum_comp u,Fintype.sum_prod_type,Fintype.sum_eq_single i]
    · rw [← Equiv.sum_comp v]
      simp only [conjTranspose_apply,embedMode,of_apply,Equiv.symm_apply_apply,eq_self,if_true, mulVec,dotProduct,basis,Matrix.smul_apply,factor,Fintype.card_congr v] <;> rfl
    · intro j hji; simp [embedMode,hji])]; have hn := congrArg (fun t : ℝ => t^2) (norm_unitary ht y).symm; simpa only [EuclideanSpace.norm_sq_eq] using hn
/-! Project the full operator onto each mode before estimating its inverse. -/
theorem transfer (u : A × S ≃ I) (v : P ≃ S) (ψ : P → S → ℂ) (hw : ∀ p x y, ψ p (x+y) = ψ p x * ψ p y) (hw' : ∀ p x, conj (ψ p (-x)) = ψ p x) (hu : (basis v ψ)ᴴ * basis v ψ = 1) (H : Matrix I I ℂ) (hp : PeriodicRows u H) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, IsUnit (blockRow u (ψ p) H) ∧ ‖(blockRow u (ψ p) H)⁻¹‖ ≤ C) : IsUnit H ∧ ‖H⁻¹‖ ≤ C := by
  rw [isUnit_iff_isUnit_det]; apply matrix_fields hC; intro x; apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp; rw [parseval u v ψ hu x,mul_pow,parseval u v ψ hu (H.toEuclideanLin x),Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_; let M := blockRow u (ψ p) H; let E := embedMode u (ψ p); have h : shiftedCells u u H := fun i j t s => hp i j s t; have hi : Eᴴ * H = M * Eᴴ := by have ht := congrArg Matrix.conjTranspose (embedMode_intertwine (u:=u) (v:=u) (X:=Hᴴ) (hw p) h.adjoint); rwa [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul, waveRow_adjoint h (hw' p),conjTranspose_conjTranspose] at ht
  have he : (M⁻¹).toEuclideanLin ((Eᴴ).toEuclideanLin (H.toEuclideanLin x)) = (Eᴴ).toEuclideanLin x := show WithLp.toLp 2 (M⁻¹ *ᵥ (Eᴴ *ᵥ (H *ᵥ x.ofLp))) = _ by rw [mulVec_mulVec x.ofLp Eᴴ H,hi,mulVec_mulVec,← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hb p).1),Matrix.one_mul] <;> rfl
  rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _); exact (congrArg norm he.symm).le.trans ((l2_opNorm_mulVec M⁻¹ _).trans (mul_le_mul_of_nonneg_right (hb p).2 (norm_nonneg _)))
end Modal  namespace NoiseJet  open Tower  variable {ι : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {k L : ℕ}  /-! Each level injects a unit block into the response, while earlier contributions are contracted by the inverse blocking factor. -/
abbrev Slot (ι : ℕ → Type) (k : ℕ) := Σ i : Fin k, ι (i.val + 1)
def inject (ι : ℕ → Type) [∀ i, DecidableEq (ι i)] (i : Fin k) : Matrix (ι (i.val + 1)) (Slot ι k) ℂ := Matrix.of fun b c => if c = ⟨i,b⟩ then 1 else 0
def gram {X Y : Type} [Fintype Y] [DecidableEq Y] (w : Y → ℂ) (R : Matrix X Y ℂ) := R * diagonal w * Rᴴ
theorem inject_iso (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (i : Fin k) : inject ι i * (inject ι i)ᴴ = 1 := by ext b c; rw [Matrix.mul_apply]; by_cases he : b = c; · { subst c; simp [inject] }; · { simp [inject,he,Ne.symm he] }
theorem inject_bound (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (i : Fin k) : ‖inject ι i‖ ≤ 1 := by rw [← Matrix.l2_opNorm_conjTranspose]; apply iso_bound; rw [conjTranspose_conjTranspose, inject_iso]
variable {r : ℕ} {C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem response_jet (hL : 1 < L) (hC : 0 ≤ C) (Q : ∀ j, E → Matrix (ι (j+1)) (ι j) ℂ) (R : ∀ j, E → Matrix (ι j) (Slot ι k) ℂ) (hq : ∀ j < k, Step (Q j) r (C * meshAt L k j)) (hr : ∀ᶠ x in 𝓝 0, R 0 x = 0 ∧ ∀ j, ∀ h : j < k, R (j+1) x = (L:ℝ)⁻¹ • (Q j x * R j x) + inject ι ⟨j,h⟩) : Jet (R k) r (2 * Real.exp (2^r * (C / (L - (1:ℝ))))) := by
  let cost (i : ℕ) := C * meshAt L k i; have hl : 2 ≤ (L:ℝ) := (by exact_mod_cast hL); have bound (j : ℕ) (hj : j ≤ k) : Jet (R j) r (2 * Real.exp (2^r * ∑ i ∈ Finset.range j, cost i)) := by
    induction j with
    | zero => refine ((constant (E := E) (n := r) (0 : Matrix (ι 0) (Slot ι k) ℂ)).mono (by rw [norm_zero]; positivity)).congr (hr.mono fun x hx => hx.1)
    | succ j ih => have hjk : j < k := hj; have hp := ((hq j hjk).mul (ih hjk.le)).scale (a := (L:ℝ)⁻¹) (by positivity); refine ((hp.add (constant (inject ι ⟨j,hjk⟩))).mono ?_).congr (hr.mono fun x hx => hx.2 j hjk); rw [Finset.sum_range_succ]; let t := ∑ i ∈ Finset.range j, cost i; have ht : 0 ≤ t := Finset.sum_nonneg fun i hi => (hq i (Nat.lt_trans (Finset.mem_range.mp hi) hjk)).change.nonneg; have hwj : 0 ≤ cost j := (hq j hjk).change.nonneg; have he := Real.one_le_exp (show 0 ≤ 2^r * (t + cost j) by positivity); refine (add_le_add ?_ ((inject_bound ι ⟨j,hjk⟩).trans he)).trans_eq (two_mul _).symm; rw [inv_mul_le_iff₀ (by positivity),mul_add,Real.exp_add]; exact le_trans (by change Real.exp (2^r * cost j) * (2 * Real.exp (2^r * t)) ≤ _; exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hl (by positivity))
  exact (bound k le_rfl).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mesh_cost hL hC k) (by positivity))) (by positivity))
end NoiseJet  variable {I J K T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J] [Fintype K] [Fintype T]  /-! The equal weights on either side act on the two divergence factors. -/
omit [Fintype T] in
theorem residual_weight (R : Matrix I J ℂ) (D : Matrix J K ℂ) (W : Matrix K T ℂ) : Wᴴ * (residualFactor R (R * D) * (R * D)) * W = residualFactor R (R * (D * W)) * (R * (D * W)) := by simp only [residualFactor,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.add_mul, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add]
end YangMills.Construction.RunningCouplingSlope.Helix  end  section  open scoped Matrix.Norms.L2Operator  namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli  open Matrix WilsonTrace.Angular Matrices Tower PeriodicLattice  open Wilson (tr)  open SmoothChain InfiniteLattice  section  open WilsonJacobi
/-- A Pauli colour vector, and one such vector for each axis. -/ abbrev Col := Fin 3 → ℂ
abbrev Ray := Fin 4 → Col
/-! Plaquette cost after expTwist along an arbitrary color field. The scalar result is a sum over four diagonal and six ordered pairs. -/
def pairing (θ φ : ℝ) (p q : Col) := (p ⬝ᵥ (T θ φ *ᵥ q)).re
theorem pairing_tr (θ φ : ℝ) (p q : Col) : pairing θ φ p q = -tr (color p * color q * loop θ φ) := by
  have et (X : ComplexMatrix2) : (-ComplexMatrix2.halfTrace X).re = -tr X := show (-((1/2:ℂ) * Matrix.trace X)).re = -((1/2:ℝ) * (Matrix.trace X).re) by rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.neg_re,Complex.re_ofReal_mul]
  exact (congrArg Complex.re (face_spin θ φ p q).symm).trans (et _)
theorem pairing_self (θ φ : ℝ) (p : Col) : pairing θ φ p p = (p ⬝ᵥ (alpha θ φ *ᵥ p)).re := by apply congrArg Complex.re; simp [T,alpha,N,mulVec,dotProduct,Fin.sum_univ_three]; ring
def six (θ φ : ℝ) (p q u v : Col) : ℝ := pairing θ φ p p + pairing θ φ q q + pairing θ φ u u + pairing θ φ v v + 2 * (pairing θ φ p q + pairing θ φ p u + pairing θ φ p v + pairing θ φ q u + pairing θ φ q v + pairing θ φ u v)
def inserted (θ φ : ℝ) (p q u v : Col) := six θ φ p (rx (s θ) (r θ) *ᵥ q) (-(F θ φ * ry (s φ) (r φ)) *ᵥ u) (-(F θ φ) *ᵥ v)
theorem insertion_eq (θ φ : ℝ) (p q u v : Col) : deriv (deriv (price (A θ) (B φ) p q u v)) 0 = inserted θ φ p q u v := by rw [price_second]; simp only [ordered,inserted,six,pairing_tr,two_mul,add_mul,map_add]; abel
def generator (p : Col) : ComplexMatrix2 := (-Complex.I) • color p
theorem twist_eq (t : ℝ) (p : Col) : ComplexMatrix2.matExp (Complex.I • ((t:ℂ) • generator p)) = increment (color p) t := by rw [generator,smul_comm Complex.I (t:ℂ),smul_smul Complex.I (-Complex.I),mul_neg,Complex.I_mul_I,neg_neg,one_smul, Complex.coe_smul]; rfl
/-! Polarization of the active face. The bilinear form is complex bilinear. Its real part is the real Hessian on real fields. -/
abbrev Mat := WilsonTrace.Color ℂ
def paired (a t : Mat) (p q u v x y z w : Col) : ℂ := p ⬝ᵥ (a *ᵥ x + t *ᵥ y + t *ᵥ z + t *ᵥ w) + q ⬝ᵥ (tᵀ *ᵥ x + a *ᵥ y + t *ᵥ z + t *ᵥ w) + u ⬝ᵥ (tᵀ *ᵥ x + tᵀ *ᵥ y + a *ᵥ z + t *ᵥ w) + v ⬝ᵥ (tᵀ *ᵥ x + tᵀ *ᵥ y + tᵀ *ᵥ z + a *ᵥ w)
theorem trans_dot (m : Mat) (x y : Col) : x ⬝ᵥ (mᵀ *ᵥ y) = y ⬝ᵥ (m *ᵥ x) := by rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec]
theorem paired_symm (a t : Mat) (ha : aᵀ = a) (p q u v x y z w : Col) : paired a t p q u v x y z w = paired a t x y z w p q u v := by have h (x y : Col) : x ⬝ᵥ (a *ᵥ y) = y ⬝ᵥ (a *ᵥ x) := (by simpa only [ha] using trans_dot a x y); simp only [paired,dotProduct_add,trans_dot]; rw [h p x,h q y,h u z,h v w]; abel
theorem paired_diag (θ φ : ℝ) (p q u v : Col) : (paired (alpha θ φ) (T θ φ) p q u v p q u v).re = six θ φ p q u v := by simp only [paired,dotProduct_add,trans_dot,Complex.add_re,six,pairing_self,two_mul]; unfold pairing; abel
theorem paired_plus (a t : Mat) (ha : aᵀ = a) (p q u v x y z w : Col) : paired a t (p+x) (q+y) (u+z) (v+w) (p+x) (q+y) (u+z) (v+w) = paired a t p q u v p q u v + paired a t x y z w x y z w + 2 * paired a t p q u v x y z w := by rw [show 2 * paired a t p q u v x y z w = paired a t p q u v x y z w + paired a t x y z w p q u v by rw [two_mul, paired_symm a t ha p q u v x y z w]]; simp only [paired,add_dotProduct,mulVec_add,dotProduct_add]; abel
def activePair (θ φ : ℝ) (p q u v x y z w : Col) := let J := rx (s θ) (r θ); let K := -(F θ φ * ry (s φ) (r φ)); let G := -F θ φ
  paired (alpha θ φ) (T θ φ) p (J *ᵥ q) (K *ᵥ u) (G *ᵥ v) x (J *ᵥ y) (K *ᵥ z) (G *ᵥ w)
theorem inserted_plus (θ φ : ℝ) (p q u v x y z w : Col) : inserted θ φ (p+x) (q+y) (u+z) (v+w) = inserted θ φ p q u v + inserted θ φ x y z w + 2*(activePair θ φ p q u v x y z w).re := by simp only [inserted,activePair,mulVec_add,← paired_diag]; rw [paired_plus _ _ (by simp [alpha])]; simp [two_mul]
section  variable {I : Type} [AddCommGroup I] [Fintype I]  /-! Move the two forward translations of an active plaquette off an arbitrary test field onto a single plane wave. -/
theorem pull_shift (ψ : I → ℂ) (d : I) (u : ℂ) (hu : u ≠ 0) (he : ∀ i, ψ (i+d) = u * ψ i) (m : Mat) (f : I → Col) (z : Col) : ∑ i, ψ i * ((m *ᵥ f (i+d)) ⬝ᵥ z) = ∑ i, ψ i * (f i ⬝ᵥ ((u⁻¹ • mᵀ) *ᵥ z)) := by rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => ψ i * (f i ⬝ᵥ ((u⁻¹ • mᵀ) *ᵥ z)))]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [Equiv.coe_addRight,he,smul_mulVec,dotProduct_smul,smul_eq_mul,trans_dot]; rw [dotProduct_comm (m *ᵥ _)]; field_simp
theorem paired_scale (a t : Mat) (p q r w x y z h : Col) (l : ℂ) : paired a t p q r w (l • x) (l • y) (l • z) (l • h) = l * paired a t p q r w x y z h := by simp only [paired,mulVec_smul,← smul_add,dotProduct_smul,smul_eq_mul,mul_add]
def pull0 (a t J _Jr K Kr G _Gr : Mat) (p q : Col) := (a *ᵥ p + t *ᵥ (J *ᵥ q) + t *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q)) + Kr *ᵥ (tᵀ *ᵥ p + tᵀ *ᵥ (J *ᵥ q) + a *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q))
def pull1 (a t J Jr K _Kr G Gr : Mat) (p q : Col) := Jr *ᵥ (tᵀ *ᵥ p + a *ᵥ (J *ᵥ q) + t *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q)) + Gr *ᵥ (tᵀ *ᵥ p + tᵀ *ᵥ (J *ᵥ q) + tᵀ *ᵥ (K *ᵥ p) + a *ᵥ (G *ᵥ q))
theorem pull_paired (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hd : ∀ i, ψ (i+d) = u * ψ i) (he : ∀ i, ψ (i+e) = v * ψ i) (a t J K G : Mat) (f g : I → Col) (p q : Col) : ∑ i, paired a t (f i) (J *ᵥ g (i+d)) (K *ᵥ f (i+e)) (G *ᵥ g i) (ψ i • p) (J *ᵥ (ψ (i+d) • q)) (K *ᵥ (ψ (i+e) • p)) (G *ᵥ (ψ i • q)) = ∑ i, ψ i * (f i ⬝ᵥ pull0 a t (u • J) (u⁻¹ • Jᵀ) (v • K) (v⁻¹ • Kᵀ) G Gᵀ p q + g i ⬝ᵥ pull1 a t (u • J) (u⁻¹ • Jᵀ) (v • K) (v⁻¹ • Kᵀ) G Gᵀ p q) := by have hj (i) : J *ᵥ (ψ (i+d) • q) = ψ i • ((u • J) *ᵥ q) := (by rw [hd,mulVec_smul,smul_mulVec,smul_smul,mul_comm]); simp only [hj,(fun i => show K *ᵥ (ψ (i+e) • p) = ψ i • ((v • K) *ᵥ p) by rw [he,mulVec_smul,smul_mulVec,smul_smul,mul_comm]),mulVec_smul G,paired_scale]; simp only [paired,pull0,pull1,dotProduct_add,mul_add,Finset.sum_add_distrib]; simp only [pull_shift ψ d u hu hd J g,pull_shift ψ e v hv he K f]; simp only [mulVec_add,dotProduct_add,mul_add,Finset.sum_add_distrib,trans_dot G]; simp only [dotProduct_comm (G *ᵥ _)]; abel
/-! A translated covariant curl square acts by the transverse projection in a single plane-wave column. -/
def curlPair (D Dr E Er : Mat) (f g p q : Col) := let w := D *ᵥ q - E *ᵥ p
  f ⬝ᵥ (-(Er *ᵥ w)) + g ⬝ᵥ (Dr *ᵥ w)
theorem curl_column (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hd : ∀ i, ψ (i+d) = u * ψ i) (he : ∀ i, ψ (i+e) = v * ψ i) (R : Mat) (f g : I → Col) (p q : Col) : ∑ i, (f i + R *ᵥ g (i+d) - f (i+e) - g i) ⬝ᵥ (ψ i • p + R *ᵥ (ψ (i+d) • q) - ψ (i+e) • p - ψ i • q) = ∑ i, ψ i * curlPair (u • R-1) (u⁻¹ • Rᵀ-1) (v • (1:Mat)-1) (v⁻¹ • (1:Mat)-1) (f i) (g i) p q := by let w := (u • R-1) *ᵥ q - (v • (1:Mat)-1) *ᵥ p; have h (i) : ψ i • p + R *ᵥ (ψ (i+d) • q) - ψ (i+e) • p - ψ i • q = ψ i • w := (by simp only [w,hd,he,mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,smul_sub,smul_smul, mul_comm u (ψ i),mul_comm v (ψ i)]; abel); have he' := pull_shift ψ e v hv he 1 f w; simp only [one_mulVec,transpose_one] at he'; simp only [h,dotProduct_smul,smul_eq_mul,sub_dotProduct,add_dotProduct, mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]; rw [he',pull_shift ψ d u hu hd R g w]; unfold curlPair; change _ = ∑ i, ψ i * (f i ⬝ᵥ (-((v⁻¹ • (1:Mat)-1) *ᵥ w)) + g i ⬝ᵥ ((u⁻¹ • Rᵀ-1) *ᵥ w)); simp only [sub_mulVec,one_mulVec,dotProduct_neg,dotProduct_sub,mul_add,mul_sub,mul_neg, Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]; abel
theorem curl_rows (D Dr E Er : Mat) (hD : Dr*D=D*Dr) (hE : Er*E=E*Er) (h₁ : Er*D=D*Er) (h₂ : Dr*E=E*Dr) (f g p q : Col) : curlPair D Dr E Er f g p q = f ⬝ᵥ ((E*Er) *ᵥ p - (D*Er) *ᵥ q) + g ⬝ᵥ ((D*Dr) *ᵥ q - (E*Dr) *ᵥ p) := by simp only [curlPair,mulVec_sub,mulVec_mulVec,neg_sub,hD,hE,h₁,h₂]
end  /-! Orthogonality of each transported slot. Row and column phases are reciprocals, so this also identifies the same-slot terms. -/
theorem adRep_orth (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) : (adRep a b c d)ᵀ * adRep a b c d = 1 := by
  suffices (adRep a b c d)ᵀ * adRep a b c d = (a^2+b^2+c^2+d^2)^2 • (1:Mat) by simpa [h] using this
  exact Matrix.ext (by simp [color_forall,adRep,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> (repeat' apply And.intro) <;> ring)
theorem F_orth (θ φ : ℝ) : (F θ φ)ᵀ * F θ φ = 1 := adRep_orth _ _ _ _ (unit_face θ φ)
theorem rxT (x y : ℂ) : (rx x y)ᵀ = rx (-x) y := Matrix.ext (by simp [color_forall,rx])
theorem ryT (x y : ℂ) : (ry x y)ᵀ = ry (-x) y := Matrix.ext (by simp [color_forall,ry])
theorem UT (u : ℂ) (θ : ℝ) : (U u θ)ᵀ = Ur u θ := by rw [U,Ur,transpose_smul,rxT]
theorem VT (v : ℂ) (φ : ℝ) : (V v φ)ᵀ = Vr v φ := by rw [V,Vr,transpose_smul,ryT]
theorem VrT (v : ℂ) (φ : ℝ) : (Vr v φ)ᵀ = V v φ := by rw [← VT,transpose_transpose]
theorem orth_alpha (M N : Mat) (h : M*N=1) (θ φ : ℝ) : M * (alpha θ φ * N) = alpha θ φ := by rw [alpha,Matrix.smul_mul,one_mul,Matrix.mul_smul,h]
/-! The two active rows after translating once. The rank-three subtraction is the gauge term which is added back globally. -/
noncomputable def active0 (u v : ℂ) (θ φ : ℝ) (p q : Col) := slot0 u u⁻¹ v v⁻¹ θ φ *ᵥ p + slot01 u v⁻¹ θ φ *ᵥ q - (U u θ-1) *ᵥ ((Ur u⁻¹ θ-1) *ᵥ p + (Vr v⁻¹ φ-1) *ᵥ q)
noncomputable def active1 (u v : ℂ) (θ φ : ℝ) (p q : Col) := (slot01 u⁻¹ v θ φ)ᵀ *ᵥ p + slot1 u u⁻¹ v v⁻¹ θ φ *ᵥ q - (V v φ-1) *ᵥ ((Ur u⁻¹ θ-1) *ᵥ p + (Vr v⁻¹ φ-1) *ᵥ q)
theorem active0_eq (u v : ℂ) (hv : v ≠ 0) (θ φ : ℝ) (p q : Col) : pull0 (alpha θ φ) (T θ φ) (U u θ) (Ur u⁻¹ θ) (-(F θ φ * V v φ)) (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) (-F θ φ) (-(F θ φ)ᵀ) p q = active0 u v θ φ p q := by simp only [pull0,active0,slot0,slot01,two_mul,add_mulVec,mulVec_add,mulVec_mulVec]; rw [orth_alpha _ _ (show (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) * (-(F θ φ * V v φ)) = 1 by rw [neg_mul_neg,mul_assoc,← mul_assoc _ (F θ φ),F_orth,one_mul]; exact mul_eq_one_comm.mp (rotation_units v v⁻¹ φ (mul_inv_cancel₀ hv)).2)]; simp only [mul_assoc]; abel
theorem active1_eq (u v : ℂ) (hu : u ≠ 0) (θ φ : ℝ) (p q : Col) : pull1 (alpha θ φ) (T θ φ) (U u θ) (Ur u⁻¹ θ) (-(F θ φ * V v φ)) (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) (-F θ φ) (-(F θ φ)ᵀ) p q = active1 u v θ φ p q := by have ej : Ur u⁻¹ θ * U u θ = 1 := mul_eq_one_comm.mp (rotation_units u u⁻¹ θ (mul_inv_cancel₀ hu)).1; simp only [pull1,active1,slot1,slot01,two_mul,transpose_add,transpose_sub,transpose_mul, transpose_neg,transpose_transpose,transpose_one,UT,VrT,add_mulVec,mulVec_add,mulVec_mulVec]; rw [orth_alpha _ _ ej,orth_alpha _ _ (show (-(F θ φ)ᵀ) * (-F θ φ) = 1 by rw [neg_mul_neg,F_orth])]; simp only [mul_assoc]; abel
theorem active_column {I : Type} [AddCommGroup I] [Fintype I] (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hd : ∀ i, ψ (i+d) = u * ψ i) (he : ∀ i, ψ (i+e) = v * ψ i) (θ φ : ℝ) (f g : I → Col) (p q : Col) : ∑ i, activePair θ φ (f i) (g (i+d)) (f (i+e)) (g i) (ψ i • p) (ψ (i+d) • q) (ψ (i+e) • p) (ψ i • q) = ∑ i, ψ i * (f i ⬝ᵥ active0 u v θ φ p q + g i ⬝ᵥ active1 u v θ φ p q) := by have h := pull_paired ψ d e u v hu hv hd he (alpha θ φ) (T θ φ) (rx (s θ) (r θ)) (-(F θ φ * ry (s φ) (r φ))) (-F θ φ) f g p q; rw [transpose_neg,transpose_mul,transpose_neg,rxT,ryT,smul_neg,smul_neg, ← Matrix.mul_smul,← Matrix.smul_mul] at h; simpa only [activePair,← active0_eq _ _ hv,← active1_eq _ _ hu,U,Ur,V,Vr] using h
local notation "M" => ComplexMatrix2
/-! All faces except 01 have trivial holonomy. Their entire second variation is a covariant curl square. -/
def rot (θ φ : ℝ) (μ : Fin 4) : WilsonTrace.Color ℂ := if μ = 0 then rx (s θ) (r θ) else if μ = 1 then ry (s φ) (r φ) else 1
theorem link_rotation (L k : ℕ) (x y : ℝ) (μ : Fin 4) (p : Col) : linkAxis L k x y μ * color p * (linkAxis L k x y μ)⁻¹ = color (rot (finestMesh L k*x) (finestMesh L k*y) μ *ᵥ p) := by unfold linkAxis rot; split_ifs <;> simp [axis_A,axis_B,rotation_A,rotation_B]
theorem ordered_flat (X Y Z W : M) : tr (ordered X Y Z W) = tr ((X+Y+Z+W)*(X+Y+Z+W)) := by simp only [ordered,two_mul,add_mul,mul_add,map_add]; rw [Wilson.cyclic Y X,Wilson.cyclic Z X,Wilson.cyclic Z Y,Wilson.cyclic W X, Wilson.cyclic W Y,Wilson.cyclic W Z]; abel
theorem add_color (p q : Col) : color (p+q) = color p + color q := Matrix.ext (by simp [Fin.forall_fin_two,color,rep] <;> (repeat' apply And.intro) <;> ring)
theorem trace_color (p : Col) : -tr (color p * color p) = (p ⬝ᵥ p).re := by change -((1/2:ℝ) * (Matrix.trace (color p * color p)).re) = _; unfold color; rw [rep_mul]; simp [rep,Matrix.trace_fin_two,dotProduct,Fin.sum_univ_three]; ring
theorem flatPrice_second (J : M) (hj : IsUnit J) (p q u v f : Col) (hf : J * color q * J⁻¹ = color f) : deriv (deriv (price J 1 p q u v)) 0 = ((p+f-u-v) ⬝ᵥ (p+f-u-v)).re := by
  have h1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det _).mp hj); have he : price J 1 p q u v = fun t => 1 - tr (increment (color p) t * increment (color f) t * increment (-color u) t * increment (-color v) t * (1:M)) := funext fun t => by unfold price; rw [change_word J 1 _ _ _ _ hj isUnit_one]; simp [hf,h1]
  rw [he,local_second,mul_one,ordered_flat,← trace_color]; simp only [sub_eq_add_neg,neg_color,add_color]
variable {L n k : ℕ}
def fromField (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) : ℝ := inserted θ φ (X (Bond.forwardFrom p.origin p.firstAxis)) (X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis)) (X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis)) (X (Bond.forwardFrom p.origin p.secondAxis))
def curl (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) := X (Bond.forwardFrom p.origin p.firstAxis) + rot θ φ p.firstAxis *ᵥ X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis) - X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis) - X (Bond.forwardFrom p.origin p.secondAxis)
/-! Sum of all Wilson second derivatives on the finite torus, using the left Hessian of the original action. -/
def faceValue (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) := if p.secondAxis = 1 then fromField θ φ X p else (curl θ φ X p ⬝ᵥ curl θ φ X p).re
theorem action_second_sum (hL : Conventions.IsAdmissibleBlockingFactor L) {U : Edge L n k 0 → M} (huv : U ∈ fieldSpace L n k 0) (X : Edge L n k 0 → M) : Tower.leftSecondDeriv (plaquetteAction L n k) U X X = ∑ᶠ p : Face L n k 0, deriv (deriv (fun t : ℝ => plaquetteCost (expTwist ((t:ℂ) • X) U) p)) 0 := by
  let : NeZero L := ⟨hL.pos.ne'⟩; let : Fintype (Face L n k 0) := Fintype.ofFinite _; let V (t : ℝ) := expTwist ((t:ℂ) • X) U; let g (p : Face L n k 0) (t : ℝ) := plaquetteCost (V t) p
  have hd (p : Face L n k 0) : ContDiffAt ℝ 2 (g p) 0 := by
    have hb (b : Edge L n k 0) : ContDiffAt ℝ 2 (fun t => V t b) 0 := by simpa only [V,Complex.coe_smul] using RealLinearMaps.contDiffAt_expTwist_line huv X 0 2 b
    unfold g plaquetteCost; exact contDiffAt_const.sub (Wilson.tr.contDiff.contDiffAt.comp 0 (contDiffAt_pathHolonomy hb _))
  have hdiag := GaugeChangeHessian.diag_second (fun t => plaquetteAction L n k (V t)); simp only [V,Complex.ofReal_add,add_smul] at hdiag; simp only [Tower.leftSecondDeriv,mixedDirectionalDeriv,Complex.coe_algebraMap]; refine hdiag.trans ?_; simp only [plaquetteAction,wilsonAction,finsum_eq_sum_of_fintype]; change deriv (deriv fun t => ∑ p, g p t) 0 = _
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using iteratedDeriv_fun_sum (n:=1+1) (I:=Finset.univ) (f:=g) (x:=0) (fun p _ => hd p)
theorem action_second (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : ℝ) (X : Edge L n k 0 → Col) : Tower.leftSecondDeriv (plaquetteAction L n k) (links L n k x y) (generator ∘ X) (generator ∘ X) = ∑ᶠ p : Face L n k 0, faceValue (finestMesh L k*x) (finestMesh L k*y) X p := by
  rw [action_second_sum hL (Quiet.links_mem (k := k) hL hn (x,y))]; refine finsum_congr fun p => ?_; have hlt := p.firstAxis_lt_secondAxis; unfold faceValue
  have cost : (fun t : ℝ => plaquetteCost (expTwist ((t:ℂ) • (generator ∘ X)) (links L n k x y)) p) = price (linkAxis L k x y p.firstAxis) (linkAxis L k x y p.secondAxis) (X (Bond.forwardFrom p.origin p.firstAxis))
        (X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis)) (X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis)) (X (Bond.forwardFrom p.origin p.secondAxis)) := funext fun t => by
    unfold plaquetteCost price; simp only [Wilson.twisted_face hL hn,mul_one,Pi.smul_apply,Function.comp_apply, links_forward hL,twist_eq,mul_assoc]; rfl
  rw [cost]; split
  next h₁ =>
    have ea : linkAxis L k x y p.firstAxis = A (finestMesh L k * x) := (by simp [linkAxis,(show p.firstAxis = 0 by omega),axis_A]); unfold fromField; rw [ea,(show linkAxis L k x y p.secondAxis = B (finestMesh L k * y) by simp [linkAxis,h₁,axis_B]),insertion_eq]
  next h₁ => have eb : linkAxis L k x y p.secondAxis = 1 := (by simp [linkAxis,h₁,show p.secondAxis ≠ 0 by omega]); have hj : IsUnit (linkAxis L k x y p.firstAxis) := (by rw [isUnit_iff_isUnit_det,Wilson.axis_det L]; exact isUnit_one); unfold curl; rw [eb,flatPrice_second _ hj _ _ _ _ _ (link_rotation L k x y p.firstAxis _)]
local notation "B" => Edge L n k 0
local notation "I" => Vertex L n k 0
local notation "P" => Face L n k 0
/-! Local polarization and the six orientations of faces over a site. -/
def bySite : I × Fin 6 ≃ P where
  toFun m := let i := (![0,0,0,1,1,2] : Fin 6 → Fin 4) m.2; let j := (![1,2,3,2,3,3] : Fin 6 → Fin 4) m.2
    ⟨m.1,i,j,by
      have h : ∀ l : Fin 6, (![0,0,0,1,1,2] : Fin 6 → Fin 4) l < (![1,2,3,2,3,3] : Fin 6 → Fin 4) l := by decide
      exact h _⟩
  invFun p := (p.origin, if p.firstAxis = 0 then if p.secondAxis = 1 then 0 else if p.secondAxis = 2 then 1 else 2
    else if p.firstAxis = 1 then if p.secondAxis = 2 then 3 else 4 else 5)
  left_inv := by rintro ⟨x,j⟩;fin_cases j <;> rfl
  right_inv := by
    rintro ⟨x,i,j,h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | simp at h
def facePair (θ φ : ℝ) (X Y : B → Col) (p : P) := let μ := p.firstAxis; let ν := p.secondAxis
  let a := Bond.forwardFrom p.origin μ; let b := Bond.forwardFrom (p.origin + unitStep L n _ μ) ν; let c := Bond.forwardFrom (p.origin + unitStep L n _ ν) μ; let d := Bond.forwardFrom p.origin ν
  if ν = 1 then activePair θ φ (X a) (X b) (X c) (X d) (Y a) (Y b) (Y c) (Y d)
  else curl θ φ X p ⬝ᵥ curl θ φ Y p
theorem face_plus (θ φ : ℝ) (X Y : B → Col) (p : P) : faceValue θ φ (X+Y) p = faceValue θ φ X p + faceValue θ φ Y p + 2*(facePair θ φ X Y p).re := by simp only [faceValue,facePair]; split; · { simp only [fromField,Pi.add_apply,inserted_plus] }; · { have h : curl θ φ (X+Y) p = curl θ φ X p + curl θ φ Y p := (by simp only [curl,Pi.add_apply,mulVec_add]; abel); rw [h,dotProduct_add,add_dotProduct,add_dotProduct, dotProduct_comm (curl θ φ Y p) (curl θ φ X p)]; simp only [Complex.add_re]; ring }
def H (x y : ℝ) (X : B → Col) := Tower.leftSecondDeriv (plaquetteAction L n k) (links L n k x y) (generator ∘ X) (generator ∘ X)
def sitePair (θ φ : ℝ) (X Y : B → Col) (i : I) := ∑ j : Fin 6, facePair θ φ X Y (bySite (i,j))
theorem H_plus [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : ℝ) (X Y : B → Col) : H x y (X+Y) = H x y X + H x y Y + 2 * (∑ i, sitePair (finestMesh L k*x) (finestMesh L k*y) X Y i).re := by let : Fintype P := Fintype.ofEquiv _ bySite; simp only [H,action_second hL hn,finsum_eq_sum_of_fintype,face_plus, Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum]; rw [← Equiv.sum_comp bySite (facePair _ _ X Y),Fintype.sum_prod_type]; rfl
end  section  open FlatMode  variable {L n k : ℕ}
local notation "B" => Edge L n k 0
local notation "I" => Vertex L n k 0
/-! A one-column identity. The row need not be a wave or have finite Fourier support. The six terms are the six face orientations. -/
def diff (q : AmbientSpace) (θ φ : ℝ) (i : Fin 4) := ph (q i) • rot θ φ i - 1
def diffR (q : AmbientSpace) (θ φ : ℝ) (i : Fin 4) := (ph (q i))⁻¹ • (rot θ φ i)ᵀ - 1
def readAt (X : B → Col) (i : I) : Ray := fun μ => X (Bond.forwardFrom i μ)
def pair01 (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) := f 0 ⬝ᵥ active0 (ph (q 0)) (ph (q 1)) θ φ (p 0) (p 1) + f 1 ⬝ᵥ active1 (ph (q 0)) (ph (q 1)) θ φ (p 0) (p 1)
def pairμν (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) (μ ν : Fin 4) := curlPair (diff q θ φ μ) (diffR q θ φ μ) (diff q θ φ ν) (diffR q θ φ ν) (f μ) (f ν) (p μ) (p ν)
def sixRows (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) := let t := pairμν q θ φ f p
  pair01 q θ φ f p + t 0 2 + t 0 3 + t 1 2 + t 1 3 + t 2 3
def Wave (q : AmbientSpace) (ψ : I → ℂ) := ∀ (i : I) (μ : Fin 4), ψ (i + unitStep L n _ μ) = ph (q μ) * ψ i
theorem site_column [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (X Y : B → Col) (p : Ray) (ψ : I → ℂ) (hw : Wave q ψ) (hy : ∀ i μ, Y (Bond.forwardFrom i μ) = ψ i • p μ) : ∑ i, sitePair θ φ X Y i = ∑ i, ψ i * sixRows q θ φ (readAt X i) p := by let F (μ : Fin 4) (i : I) := X (Bond.forwardFrom i μ); let t (μ : Fin 4) := unitStep L n (levelDepth k 0) μ; have h (μ : Fin 4) : ph (q μ) ≠ 0 := Complex.exp_ne_zero _; have a : ∑ i : I, facePair θ φ X Y ⟨i,0,1,by decide⟩ = ∑ i, ψ i * pair01 q θ φ (readAt X i) p := (by simp only [facePair,if_true,hy]; exact active_column ψ (t 0) (t 1) _ _ (h 0) (h 1) (fun i => hw i 0) (fun i => hw i 1) θ φ (F 0) (F 1) (p 0) (p 1)); have b (μ ν : Fin 4) (hm : μ < ν) (hn : ν ≠ 1) : ∑ i : I, facePair θ φ X Y ⟨i,μ,ν,hm⟩ = ∑ i, ψ i * pairμν q θ φ (readAt X i) p μ ν := (by simp only [facePair,if_neg hn,curl,hy,pairμν,diff,diffR,(show rot θ φ ν = 1 by simp [rot,hn,show ν ≠ 0 by omega]),transpose_one]; exact curl_column ψ (t μ) (t ν) _ _ (h μ) (h ν) (fun i => hw i μ) (fun i => hw i ν) (rot θ φ μ) (F μ) (F ν) (p μ) (p ν)); simp only [sitePair,Fin.sum_univ_six,sixRows,mul_add,Finset.sum_add_distrib]; rw [← a,← b 0 2 (by decide) (by decide),← b 0 3 (by decide) (by decide), ← b 1 2 (by decide) (by decide),← b 1 3 (by decide) (by decide), ← b 2 3 (by decide) (by decide)]; rfl
/-! The covariant forward difference at the actual links, its bilinear transpose, and their action on a plane wave. -/
def grad (θ φ : ℝ) (z : I → Col) (i : I) (μ : Fin 4) := rot θ φ μ *ᵥ z (i + unitStep L n _ μ) - z i
def divAt (θ φ : ℝ) (X : B → Col) (i : I) := ∑ μ, ((rot θ φ μ)ᵀ *ᵥ readAt X (i - unitStep L n _ μ) μ - readAt X i μ)
theorem covDiff_generator (hL : Conventions.IsAdmissibleBlockingFactor L) (x y : ℝ) (z : I → Col) (i : I) (μ : Fin 4) : Tower.covDiff (links L n k x y) (generator ∘ z) (Bond.forwardFrom i μ) = generator (grad (finestMesh L k*x) (finestMesh L k*y) z i μ) := by have hp : (Bond.forwardFrom i μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩; simp only [Tower.covDiff,extendOddly,if_pos hp,ComplexMatrix2.conjugateBy, links_forward hL,generator,Function.comp_apply,Matrix.mul_smul,Matrix.smul_mul, link_rotation,grad,sub_eq_add_neg,add_color,neg_color,smul_add,smul_neg]; rfl
theorem pairing_grad [Fintype I] (θ φ : ℝ) (X : B → Col) (z : I → Col) : (∑ i, divAt θ φ X i ⬝ᵥ z i) = ∑ i, ∑ μ, readAt X i μ ⬝ᵥ grad θ φ z i μ := by simp only [divAt,sum_dotProduct,sub_dotProduct,grad,dotProduct_sub]; rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α:= Fin 4))]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]; exact congrArg₂ (fun x y : ℂ => x - y) (by let d := unitStep L n (levelDepth k 0) μ; rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => ((rot θ φ μ)ᵀ *ᵥ readAt X (i-d) μ) ⬝ᵥ z i)]; exact Finset.sum_congr rfl fun i _ => by simp only [Equiv.coe_addRight,add_sub_cancel_right]; rw [dotProduct_comm,trans_dot]) rfl
theorem grad_wave (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ) (p : Col) (i : I) (μ : Fin 4) : grad θ φ (fun x => ψ x • p) i μ = ψ i • (diff q θ φ μ *ᵥ p) := by simp only [grad,hw i μ,diff,mulVec_smul,sub_mulVec,smul_mulVec,smul_sub,one_mulVec, smul_smul,mul_comm (ph (q μ)) (ψ i)]
theorem div_wave (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ) (Y : B → Col) (p : Ray) (hy : ∀ i μ, Y (Bond.forwardFrom i μ) = ψ i • p μ) (i : I) : divAt θ φ Y i = ψ i • ∑ μ, diffR q θ φ μ *ᵥ p μ := by rw [divAt,Finset.smul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; have h : ψ (i - unitStep L n _ μ) = (ph (q μ))⁻¹ * ψ i := (by have e := hw (i - unitStep L n _ μ) μ; rw [sub_add_cancel] at e; rw [e,← mul_assoc,inv_mul_cancel₀ (show ph (q μ) ≠ 0 from Complex.exp_ne_zero _),one_mul]); simp only [readAt,hy,h,diffR,mulVec_smul,sub_mulVec,smul_mulVec,smul_sub,one_mulVec, smul_smul,mul_comm (ph (q μ))⁻¹ (ψ i)]
end  /-! The change of Pauli basis reverses the color index. The coordinates of a real input give exactly a Hermitian traceless matrix. -/
theorem generator_coords (p : Col) : generator p = ∑ j : Fin 3, p j.rev • ComplexMatrix2.pauliFamily j := by
  rw [ComplexMatrix2.sum_smul_pauliFamily]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator,color,rep,Fin.rev] <;> ring_nf
  all_goals rw [Complex.I_sq]; ring
theorem generator_real (p : Fin 3 → ℝ) : generator (fun j => p j) ∈ ComplexMatrix2.hermitianTraceless := by rw [generator_coords]; exact Submodule.sum_mem _ fun j _ => real_pauli_mem (p j.rev) j
theorem generator_pair (p q : Col) : ComplexMatrix2.halfTrace (generator p * generator q) = p ⬝ᵥ q := by rw [generator_coords,generator_coords,ComplexMatrix2.halfTrace_mul_pauliSums]; simp [dotProduct,Fin.sum_univ_three,Fin.rev]; ring
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli  end  namespace YangMills.Construction.RunningCouplingSlope.Helix  section  open Matrix  variable {L n k : ℕ}
local notation "I" => Tower.Vertex L n k 0
local notation "B" => Tower.Edge L n k 0
namespace Pauli  open scoped Matrix.Norms.L2Operator Classical  section  open FlatMode WilsonTrace.Angular WilsonJacobi HelixRank InfiniteLattice  variable (q : AmbientSpace) (θ φ : ℝ)
/-- At zero momentum and a flat winding, a constant transverse colour is an eigenvector of the Wilson Hessian. Only the 01 face contributes. -/
theorem transverse_mode (θ z : ℝ) (x : Ray) : let p : Col := ![0,z,0]
    sixRows 0 θ 0 x (Pi.single 1 p) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (x 1 ⬝ᵥ p) := by
  intro p; have hf : F θ 0 = 1 := Matrix.ext (by simp [color_forall,F,adRep,s,r])
  have ht : T θ 0 = 1 := Matrix.ext (by simp [color_forall,T,N,s,r])
  have hv : V 1 0 = 1 ∧ Vr 1 0 = 1 := by constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [V,Vr,ry,s,r]
  have hz : slot01 1 1 θ 0 = 0 := (by simp [slot01,ht,hf,hv.2]); have he : slot1 1 1 1 1 θ 0 *ᵥ p = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) • p := by have ha : alpha θ 0 = 1 := (by simp [alpha,r]); simp only [slot1,ha,hf,ht,hv.1,hv.2,transpose_one,mul_one,neg_mul,mul_neg, one_mul,sub_self,zero_mul,add_zero,show (2:Mat) = 1+1 from one_add_one_eq_two.symm, add_mulVec,neg_mulVec,one_mulVec]; funext i; simp only [Pi.add_apply,Pi.neg_apply,mulVec_apply_eq_sum,Fin.sum_univ_three]; fin_cases i <;> simp [p,U,Ur,rx,r]; ring
  have h (i j : Fin 4) (hj : 1 < j) : pairμν 0 θ 0 x (Pi.single 1 p) i j = 0 := (by simp [pairμν,curlPair,diff,diffR,(show rot θ 0 j = 1 by simp [rot,hj.ne',show j ≠ 0 by omega]),ph,Pi.single_apply,hj.ne']); simp only [sixRows,h 0 2 (by decide),h 0 3 (by decide),h 1 2 (by decide), h 1 3 (by decide),h 2 3 (by decide)]; simp [pair01,active0,active1,ph,hv.1,hv.2,hz,he,dotProduct_smul]
/-! The exact cancellation of longitudinal cross terms in the six orientations. Each of the two spectator rows is the same ghost operator. -/
theorem rot_inv (i : Fin 4) : rot θ φ i * (rot θ φ i)ᵀ = 1 := by have h (t : ℝ) := rotation_units 1 1 t (by simp); unfold rot; split_ifs; · { simpa only [rxT,U,Ur,one_smul] using (h θ).1 }; · { simpa only [ryT,V,Vr,one_smul] using (h φ).2 }; · { simp }
theorem normal (i : Fin 4) : diffR q θ φ i * diff q θ φ i = diff q θ φ i * diffR q θ φ i := by
  suffices h : ph (q i) • rot θ φ i * ((ph (q i))⁻¹ • (rot θ φ i)ᵀ) = 1 by simp only [diff,diffR,sub_mul,mul_sub,one_mul,mul_one,h,(mul_eq_one_comm.mp h)]; abel
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ (show ph (q i) ≠ 0 from Complex.exp_ne_zero _), one_smul,rot_inv]
theorem flat_comm (a : ℂ) (T : Mat) : (a • (1:Mat)-1)*T = T*(a • (1:Mat)-1) := by rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]
theorem flat_rot (j : Fin 4) (hj : 1 < j) : rot θ φ j = 1 := by simp [rot,show j ≠ 0 by omega,show j ≠ 1 by omega]
theorem pair_rows (f p : Ray) (i j : Fin 4) (hj : 1 < j) : let D := diff q θ φ; let R := diffR q θ φ
    pairμν q θ φ f p i j = f i ⬝ᵥ ((D j*R j) *ᵥ p i - (D i*R j) *ᵥ p j) + f j ⬝ᵥ ((D i*R i) *ᵥ p j - (D j*R i) *ᵥ p i) := by
  exact curl_rows _ _ _ _ (normal q θ φ i) (normal q θ φ j) (by rw [diffR,flat_rot θ φ j hj,transpose_one,flat_comm]) (by rw [diff,flat_rot θ φ j hj,flat_comm]) _ _ _ _
theorem lap_flat (j : Fin 4) (hj : rot θ φ j = 1) : diff q θ φ j * diffR q θ φ j = ((2-2*Real.cos (q j):ℝ):ℂ) • (1:Mat) := by
  rw [diff,diffR,hj,transpose_one,← (show (ph (q j)-1)*((ph (q j))⁻¹-1) = ((2-2*Real.cos (q j):ℝ):ℂ) by
    rw [sub_mul,mul_sub,mul_inv_cancel₀ (show ph (q j) ≠ 0 from Complex.exp_ne_zero _),ph_inv,ph_val]
    push_cast; ring)]
  simp only [sub_mul,mul_sub,sub_smul,mul_smul,Matrix.mul_smul,one_smul, mul_one,one_mul]; rw [smul_comm (ph (q j))⁻¹ (ph (q j))]
theorem spec_mass (μ : AmbientSpace → ℝ) : spectator μ q • (1:Mat) = diff q θ φ 2 * diffR q θ φ 2 + diff q θ φ 3 * diffR q θ φ 3 + (μ q:ℂ) • (1:Mat) := by rw [lap_flat _ _ _ 2 (flat_rot θ φ 2 (by decide)), lap_flat _ _ _ 3 (flat_rot θ φ 3 (by decide))]; simp only [spectator,Complex.ofReal_add,add_smul]
def pack (f : Ray) := Sum.elim (Sum.elim (f 2) (f 3)) (Sum.elim (f 0) (f 1))
def ghostAt (μ : AmbientSpace → ℝ) : Mat := (∑ i, diff q θ φ i * diffR q θ φ i) + (μ q:ℂ) • (1:Mat)
def divergence (p : Ray) := ∑ i, diffR q θ φ i *ᵥ p i
def fix (f p : Ray) := ∑ i, f i ⬝ᵥ (diff q θ φ i *ᵥ divergence q θ φ p)
theorem pack_rows (f p : Ray) : sixRows q θ φ f p + fix q θ φ f p = pack f ⬝ᵥ (spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) *ᵥ pack p) := by have h0r : diffR q θ φ 0 = Ur (ph (q 0))⁻¹ θ - 1 := (by rw [diffR,show rot θ φ 0 = rx (s θ) (r θ) from rfl,rxT];rfl); have h1r : diffR q θ φ 1 = Vr (ph (q 1))⁻¹ φ - 1 := (by rw [diffR,show rot θ φ 1 = ry (s φ) (r φ) from rfl,ryT];rfl); rw [← cornersAt_eq]; simp only [sixRows,pair_rows q θ φ f p _ 2 (by decide),pair_rows q θ φ f p _ 3 (by decide), pair01,active0,active1,← (show diff q θ φ 0 = U (ph (q 0)) θ - 1 from rfl),← (show diff q θ φ 1 = V (ph (q 1)) φ - 1 from rfl),← h0r,← h1r,fix,divergence,Fin.sum_univ_four]; simp only [pack,spectators,cornersAt,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add, Sum.elim_comp_inl,Sum.elim_comp_inr,sumElim_dotProduct_sumElim, ghostAt,Fin.sum_univ_four,spec_mass q θ φ 0,Pi.zero_apply,Complex.ofReal_zero,zero_smul]; simp only [add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_mulVec,dotProduct_add,dotProduct_sub]; abel
end  section  open FlatMode Tower PeriodicLattice InfiniteLattice  /-! The same three-color block that occurs twice in the Wilson edge matrix acts on a plane-wave column of the ghost form. -/
theorem ghost_direction [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ) (z : I → Col) (p : Col) (j : Fin 4) : ∑ i, grad θ φ z i j ⬝ᵥ grad θ φ (fun t => ψ t • p) i j = ∑ i, ψ i * (z i ⬝ᵥ ((diff q θ φ j * diffR q θ φ j) *ᵥ p)) := by simp only [grad_wave q θ φ ψ hw p,← normal q θ φ j,← mulVec_mulVec]; have h := pull_shift ψ (unitStep L n _ j) (ph (q j)) (Complex.exp_ne_zero _) (fun i => hw i j) (rot θ φ j) z (diff q θ φ j *ᵥ p); simp only [grad,dotProduct_smul,smul_eq_mul,sub_dotProduct,mul_sub,Finset.sum_sub_distrib]; rw [h]; simp only [diffR,sub_mulVec,one_mulVec,dotProduct_sub,mul_sub,Finset.sum_sub_distrib]
open HelixRank
/-- Polarization on the physical lattice uses the unweighted divergence. The spectral mass enters only after the alias change of coordinates. -/ noncomputable def correction [Fintype I] (θ φ : ℝ) (X Y : B → Col) := ∑ i, divAt θ φ X i ⬝ᵥ divAt θ φ Y i
theorem column [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (X Y : B → Col) (p : Ray) (ψ : I → ℂ) (hw : Wave q ψ) (hy : ∀ i j, Y (Bond.forwardFrom i j) = ψ i • p j) : (∑ i, sitePair θ φ X Y i) + correction θ φ X Y = ∑ i, ψ i * (pack (readAt X i) ⬝ᵥ (spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) *ᵥ pack p)) := by rw [site_column q θ φ X Y p ψ hw hy,correction,pairing_grad,(show divAt θ φ Y = fun i => ψ i • divergence q θ φ p from funext (div_wave q θ φ ψ hw Y p hy)),← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [← pack_rows,mul_add,fix,Finset.mul_sum,grad_wave q θ φ ψ hw, dotProduct_smul,smul_eq_mul]
end  open Tower PeriodicLattice Matrices  /-! Identify the unprojected v186 ghost derivative and its actual real transpose at the noncommuting links. The transpose is tested on every real site basis vector. -/
theorem generator_exists (M : ComplexMatrix2) (hm : M ∈ ComplexMatrix2.hermitianTraceless) : ∃ p, generator p = M := by obtain ⟨p,hp,_⟩ := ComplexMatrix2.existsUnique_traceless_eq_sum_pauliFamily hm.2; exact ⟨fun j => p j.rev,by rw [generator_coords]; simpa only [Fin.rev_rev] using hp.symm⟩
theorem linear_gradient (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (x y : ℝ) (Z : vertexFunctionSpace L n k 0) (z : I → Col) (hz : Z.val = generator ∘ z) (i : I) (j : Fin 4) : (covDiffLinear L n k (links L n k x y) Z).val (Bond.forwardFrom i j) = generator (grad (finestMesh L k*x) (finestMesh L k*y) z i j) := by let U := links L n k x y; have hu : U ∈ fieldSpace L n k 0 := Quiet.links_mem hL hn (x,y); rw [(show (covDiffLinear L n k U Z).val = covDiff U Z.val from RealLinearMaps.covDiffAt_apply hL hn (Nat.zero_le k) hu Z), hz]; exact covDiff_generator hL _ _ _ _ _
theorem linear_divergence [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (x y : ℝ) (b : edgeFormSpace L n k 0) (X : B → Col) (hx : ∀ i j, b.val (Bond.forwardFrom i j) = generator (readAt X i j)) : (covDiffRealTranspose L n k (links L n k x y) b).val = generator ∘ divAt (finestMesh L k*x) (finestMesh L k*y) X := by
  let : NeZero L := ⟨hL.pos.ne'⟩; let : Fintype (PositiveEdge L n k 0) := Fintype.ofEquiv _ (axisIndex hL (Nat.zero_le k)); let U := links L n k x y; let t := covDiffRealTranspose L n k U b; choose z hz using fun i : I => generator_exists (t.val i) (Submodule.mem_pi.mp t.property i trivial); have ht (p : I → Fin 3 → ℝ) : ∑ i, z i ⬝ᵥ (fun j => (p i j:ℂ)) = ∑ i, divAt (finestMesh L k*x) (finestMesh L k*y) X i ⬝ᵥ (fun j => (p i j:ℂ)) := by let w (i : I) (j : Fin 3) : ℂ := p i j; let Z : vertexFunctionSpace L n k 0 := ⟨generator ∘ w, Submodule.mem_pi.mpr (fun i _ => generator_real (p i))⟩; have h := Quiet.adjoint_pair_local hL hn U b Z; change (∑ i, z i ⬝ᵥ w i) = ∑ i, divAt _ _ X i ⬝ᵥ w i; rw [pairing_grad]; simp only [edgeFormPairing,traceFinsumPairing,finsum_eq_sum_of_fintype] at h; rw [← Equiv.sum_comp (axisIndex hL (Nat.zero_le k)),Fintype.sum_prod_type,Finset.sum_comm] at h; change (∑ i, ComplexMatrix2.halfTrace (t.val i * generator (w i))) = ∑ i, ∑ j, ComplexMatrix2.halfTrace (b.val (Bond.forwardFrom i j) * (covDiffLinear L n k (links L n k x y) Z).val (Bond.forwardFrom i j)) at h; simp only [← hz,hx,linear_gradient hL hn hk x y Z w rfl,generator_pair] at h; exact h
  funext i; change t.val i = generator _; rw [← hz]; exact congrArg generator (funext fun j => by simpa [dotProduct,apply_ite,mul_ite,Finset.sum_ite_irrel] using (ht (fun a l => if a = i then if l = j then 1 else 0 else 0)))
end Pauli  namespace Uniform  open FlatMode Tower PeriodicLattice Matrices Quiet Pauli
local notation "T" => Vertex L n k k
/-! Translating an actual Pauli basis edge translates the true covariant divergence. -/
theorem cell_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (a : Alias (L^k)) (s t : T) : cellIndex hL hn k (a,s+t) = cellIndex hL hn k (a,s) + t.toSublattice (levelDepth k 0) := by change offsetSite ((s+t).toSublattice _) (digit a) = offsetSite (s.toSublattice _) (digit a) + _; have hh : levelDepth k k ≤ levelDepth k 0 := (by unfold levelDepth;omega); unfold offsetSite; apply Subtype.ext; simp only [AddSubgroup.coe_add,YangMills.SharedProofs.coe_toSublattice hL.pos hh]; abel
def spinField (b : edgeFormSpace L n k 0) (a : Tower.Edge L n k 0) : Col := fun j => pauliCoeff j.rev (b.val a)
theorem spin_exact (b : edgeFormSpace L n k 0) : b.val = generator ∘ spinField b := funext fun e => by
  let X := b.val e; have ht : X ∈ ComplexMatrix2.traceless := by
    by_cases he : e.IsPositivelyOriented
    · exact (b.property.1 _ he).2
    have h := (b.property.1 _ (Bond.opposite_isPositivelyOriented he)).2; rw [b.property.2] at h; exact neg_mem_iff.mp h
  rw [Function.comp_apply,generator_coords]; change X = ∑ j : Fin 3, pauliCoeff j.rev.rev X • ComplexMatrix2.pauliFamily j; simp only [Fin.rev_rev,HessianOfFormMatrix.pauliCoeff_eq_coord ht, ← ComplexMatrix2.coe_symm_pauliCoordinateEquiv,LinearEquiv.symm_apply_apply]
theorem spinField_eq (b : edgeFormSpace L n k 0) (i : I) (μ : Fin 4) : b.val (Bond.forwardFrom i μ) = generator (readAt (spinField b) i μ) := congrFun (spin_exact b) (Bond.forwardFrom i μ)
variable [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)]
theorem basis_at (hL : Conventions.IsAdmissibleBlockingFactor L) (P : PauliCoordinates L n k) (b : Fine L n k) (i : I) (μ : Fin 4) (a : Fin 3) : readAt (spinField (basisFine P b)) i μ a = ((Pi.single b 1 : Fine L n k → ℝ) (a.rev,axisIndex hL (Nat.zero_le k) (μ,i)):ℂ) := by have h := P.formCoords_base (P.formCoords.symm (Sum.elim (Pi.single b 1) 0)) (a.rev,axisIndex hL (Nat.zero_le k) (μ,i)); rwa [LinearEquiv.apply_symm_apply] at h
theorem basis_shift (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (P : PauliCoordinates L n k) (a : EdgeColors (L^k)) (s t : T) (i : I) (μ : Fin 4) : readAt (spinField (basisFine P (fineIndex hL hn k (a,s+t)))) (i+t.toSublattice (levelDepth k 0)) μ = readAt (spinField (basisFine P (fineIndex hL hn k (a,s)))) i μ := funext fun j => by rw [basis_at hL,basis_at hL]; have he (s : T) : fineIndex hL hn k (a,s) = (a.1.1,axisIndex hL (Nat.zero_le k) (a.1.2,cellIndex hL hn k (a.2,s))) := rfl; simp only [he,Pi.single_apply,Prod.mk.injEq,Equiv.apply_eq_iff_eq,cell_shift,add_left_inj]
theorem defect_input_shift [Fintype (Vertex L n k 0)] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k) (x y : ℝ) (a : EdgeColors (L^k)) (s t : T) (i : I) : let D := covDiffRealTranspose L n k (links L n k x y); (D (basisFine P (fineIndex hL hn k (a,s+t)))).val (i+t.toSublattice (levelDepth k 0)) = (D (basisFine P (fineIndex hL hn k (a,s)))).val i := by
  dsimp only; rw [linear_divergence hL hn hk x y _ _ (spinField_eq _), linear_divergence hL hn hk x y _ _ (spinField_eq _)]; simp only [Function.comp_apply,divAt,add_sub_right_comm i (t.toSublattice _), basis_shift hL hn P a s t]
end Uniform  namespace Pauli  open FlatMode HelixRank Tower PeriodicLattice  section  /-! Bilinearity in the column variable of the raw finite Wilson and ghost forms. We work with the unprojected difference throughout. -/
theorem face_add (θ φ : ℝ) (X Y Z : B → Col) (p : Face L n k 0) : facePair θ φ X (Y+Z) p = facePair θ φ X Y p + facePair θ φ X Z p := by simp only [facePair]; split; · { simp only [activePair,paired,Pi.add_apply,mulVec_add,dotProduct_add]; abel }; · { rw [(show curl θ φ (Y+Z) p = curl θ φ Y p + curl θ φ Z p by simp only [curl,Pi.add_apply,mulVec_add]; abel),dotProduct_add] }
theorem face_scale (θ φ : ℝ) (X Y : B → Col) (a : ℂ) (p : Face L n k 0) : facePair θ φ X (a • Y) p = a * facePair θ φ X Y p := by simp only [facePair]; split; · { simp only [activePair,Pi.smul_apply,mulVec_smul,paired_scale] }; · { rw [(show curl θ φ (a • Y) p = a • curl θ φ Y p by simp only [curl,Pi.smul_apply,mulVec_smul,smul_add,smul_sub]),dotProduct_smul,smul_eq_mul] }
variable [Fintype (Vertex L n k 0)]
def edgeForm (θ φ : ℝ) (X : B → Col) : (B → Col) →ₗ[ℂ] ℂ where
  toFun Y := (∑ i, sitePair θ φ X Y i) + correction θ φ X Y
  map_add' Y Z := by simp only [sitePair,face_add,correction,divAt,readAt,Pi.add_apply,mulVec_add, add_sub_add_comm,Finset.sum_add_distrib,dotProduct_add]; abel
  map_smul' a Y := by simp only [sitePair,face_scale,correction,divAt,readAt,Pi.smul_apply,mulVec_smul, ← smul_sub,← Finset.smul_sum,dotProduct_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_add]
def ghostForm (θ φ : ℝ) (z : I → Col) : (I → Col) →ₗ[ℂ] ℂ where
  toFun y := ∑ i, ∑ j, grad θ φ z i j ⬝ᵥ grad θ φ y i j
  map_add' y v := by simp only [grad,Pi.add_apply,mulVec_add,add_sub_add_comm,dotProduct_add,Finset.sum_add_distrib]
  map_smul' a Y := by simp only [grad,Pi.smul_apply,mulVec_smul,← smul_sub,dotProduct_smul,smul_eq_mul, RingHom.id_apply,Finset.mul_sum]
end  open InfiniteLattice  section  /-! Bare physical rows in the three-color vertex and twelve-component edge coordinates. A test supported on one site reads one output entry. -/
abbrev Twelve := (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)
def unpack (v : Twelve → ℂ) : Ray := ![fun a => v (.inr (.inl a)),fun a => v (.inr (.inr a)), fun a => v (.inl (.inl a)),fun a => v (.inl (.inr a))]
theorem pack_unpack (v : Twelve → ℂ) : pack (unpack v) = v := funext fun a => by rcases a with (a|a)|(a|a) <;> rfl
variable [Fintype (Vertex L n k 0)]
open Classical in
def atom {J : Type} [DecidableEq J] (i : I) (j : J) : I → J → ℂ := fun y => if y = i then Pi.single j 1 else 0
theorem atom_sum {J : Type} [Fintype J] [DecidableEq J] (i : I) (j : J) (ψ : I → ℂ) (p : J → ℂ) : ∑ y, ψ y * (atom i j y ⬝ᵥ p) = ψ i * p j := by classical rw [Fintype.sum_eq_single i]; · { simp [atom] }; · { intro y h; simp [atom,h] }
open Classical in
def edgeAtom (hL : Conventions.IsAdmissibleBlockingFactor L) (i : I) (j : Twelve) (b : B) : Col := if h : b.IsPositivelyOriented then
    let d := (axisIndex (n:=n) hL (Nat.zero_le k)).symm ⟨b,h⟩
    unpack (atom i j d.2) d.1
  else 0
omit [Fintype (Vertex L n k 0)] in
theorem read_atom (hL : Conventions.IsAdmissibleBlockingFactor L) (x : I) (a : Twelve) (i : I) : readAt (edgeAtom hL x a) i = unpack (atom x a i) := funext fun j => by let e := axisIndex (n:=n) hL (Nat.zero_le k); change edgeAtom hL x a (e (j,i)).1 = _; simp [edgeAtom,dite_eq_left (e (j,i)).2,e]
def bareEdge (hL : Conventions.IsAdmissibleBlockingFactor L) (θ φ : ℝ) (x : I) (a : Twelve) (y : I) (b : Twelve) := edgeForm θ φ (edgeAtom hL x a) (edgeAtom hL y b)
def bareGhost (θ φ : ℝ) (x : I) (a : Fin 3) (y : I) (b : Fin 3) := ghostForm θ φ (atom x a) (atom y b)
theorem edge_wave (hL : Conventions.IsAdmissibleBlockingFactor L) (θ φ : ℝ) (q : AmbientSpace) (ψ : I → ℂ) (hw : Wave q ψ) (x : I) (a b : Twelve) : ∑ y, bareEdge hL θ φ x a y b * ψ y = ψ x * spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) a b := by
  let Y := ∑ y, ψ y • edgeAtom hL y b
  have h := column q θ φ (edgeAtom hL x a) Y (unpack (Pi.single b 1)) ψ hw (fun i j => show Y (Bond.forwardFrom i j) = ψ i • unpack (Pi.single b 1) j by
    simp only [Y,Finset.sum_apply,Pi.smul_apply]; rw [Fintype.sum_eq_single i]
    · exact show ψ i • readAt (edgeAtom hL i b) i j = _ by rw [read_atom];simp [atom]
    · intro y h; change ψ y • readAt (edgeAtom hL y b) i j = _; rw [read_atom]
      simp [atom,Ne.symm h,show unpack 0 = 0 by funext μ;fin_cases μ <;> rfl])
  change edgeForm θ φ (edgeAtom hL x a) Y = _ at h; simp only [Y,map_sum,map_smul,smul_eq_mul,read_atom,pack_unpack,atom_sum,mulVec_single_one] at h; exact (Finset.sum_congr rfl fun y _ => mul_comm (bareEdge hL θ φ x a y b) (ψ y)).trans h
theorem ghost_column (q : AmbientSpace) (θ φ : ℝ) (z : I → Col) (p : Col) (ψ : I → ℂ) (hw : Wave q ψ) : ghostForm θ φ z (fun t => ψ t • p) = ∑ i, ψ i * (z i ⬝ᵥ (ghostAt q θ φ 0 *ᵥ p)) := by change (∑ i, ∑ j, grad θ φ z i j ⬝ᵥ grad θ φ (fun t => ψ t • p) i j) = _; rw [Finset.sum_comm]; simp only [ghost_direction q θ φ ψ hw z p,ghostAt,Pi.zero_apply,Complex.ofReal_zero, zero_smul,add_zero,sum_mulVec,dotProduct_sum,Finset.mul_sum]; rw [Finset.sum_comm]
theorem ghost_wave (θ φ : ℝ) (q : AmbientSpace) (ψ : I → ℂ) (hw : Wave q ψ) (x : I) (a b : Fin 3) : ∑ y, bareGhost θ φ x a y b * ψ y = ψ x * ghostAt q θ φ 0 a b := by
  classical
  have he : (fun y => ψ y • Pi.single b (1:ℂ)) = ∑ y, ψ y • atom y b := funext fun z => by simp [Finset.sum_apply,atom,smul_ite]
  have h := ghost_column q θ φ (atom x a) (Pi.single b 1) ψ hw; rw [he,map_sum,atom_sum,mulVec_single_one] at h; simp only [map_smul,smul_eq_mul] at h; exact (Finset.sum_congr rfl fun y _ => mul_comm (bareGhost θ φ x a y b) (ψ y)).trans h
end  /-! The spectral mass acts by the same scalar in both sectors. -/
theorem ghost_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) : ghostAt q θ φ 0 + (μ q:ℂ) • (1:Mat) = ghostAt q θ φ μ := by simp [ghostAt]
theorem compact_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) : compactSymbol 0 q θ φ + (μ q:ℂ) • (1:WilsonJacobi.E) = compactSymbol μ q θ φ := by rw [← cornersAt_eq,← cornersAt_eq]; have e : (1:WilsonJacobi.E) = fromBlocks (1:Mat) 0 0 (1:Mat) := fromBlocks_one.symm; simp only [cornersAt,(show spectator μ q = spectator 0 q + (μ q:ℂ) by simp [spectator]),e,add_smul,fromBlocks_smul,fromBlocks_add,smul_zero,add_zero]; rw [add_right_comm (spectator 0 q • (1:Mat)) _ ((μ q:ℂ) • 1), add_right_comm (spectator 0 q • (1:Mat)) _ ((μ q:ℂ) • 1)]
theorem both_mass (q : AmbientSpace) (θ φ : ℝ) (μ : AmbientSpace → ℝ) : spectators (ghostAt q θ φ 0) (compactSymbol 0 q θ φ) + (μ q:ℂ) • (1:Matrix Twelve Twelve ℂ) = spectators (ghostAt q θ φ μ) (compactSymbol μ q θ φ) := by rw [← ghost_mass q θ φ μ,← compact_mass q θ φ μ,← fromBlocks_one (l:=Fin 3 ⊕ Fin 3) (m:=Fin 3 ⊕ Fin 3)]; simp only [spectators,(show (1:WilsonJacobi.E) = fromBlocks (1:Mat) 0 0 (1:Mat) from fromBlocks_one.symm),fromBlocks_smul,fromBlocks_add,smul_zero,add_zero]
end Pauli  namespace Uniform  open WilsonTrace.Angular WilsonJacobi Tower Pauli  /-! The real form underlying the complex Pauli stencil. -/
theorem star_dot (x y : Col) : star (x ⬝ᵥ y) = star x ⬝ᵥ star y := by rw [star_dotProduct_star,dotProduct_comm]
theorem star_atom {J : Type} [DecidableEq J] (i : Vertex L n k 0) (j : J) (y : Vertex L n k 0) : star (atom i j y) = atom i j y := by unfold atom; split; · { funext c; simp [Pi.single_apply,apply_ite] }; · { exact star_zero _ }
noncomputable def IsReal (A : Mat) := ∀ i j, star (A i j) = A i j
theorem IsReal.mulVec {A : Mat} (h : IsReal A) (x : Col) : star (A *ᵥ x) = A *ᵥ star x := funext fun i => by have hx : star (A i) = A i := funext (h i); change star (A i ⬝ᵥ x) = _; rw [star_dot,hx]; rfl
theorem IsReal.transpose {A : Mat} (h : IsReal A) : IsReal Aᵀ := fun i j => h j i
theorem star_s (θ : ℝ) : starRingEnd ℂ (s θ) = s θ := Complex.conj_ofReal _
theorem star_r (θ : ℝ) : starRingEnd ℂ (r θ) = r θ := Complex.conj_ofReal _
theorem real_axes (θ : ℝ) : IsReal (rx (s θ) (r θ)) ∧ IsReal (ry (s θ) (r θ)) := by simp [IsReal,color_forall,rx,ry,star_s,star_r,map_ofNat (starRingEnd ℂ) 2]
theorem real_rot (θ φ : ℝ) (μ : Fin 4) : IsReal (rot θ φ μ) := by unfold rot; split_ifs; · { exact (real_axes _).1 }; · { exact (real_axes _).2 }; · { intro i j; simp [Matrix.one_apply,apply_ite] }
theorem star_rot (θ φ : ℝ) (μ : Fin 4) (v : Col) : star (rot θ φ μ *ᵥ v) = rot θ φ μ *ᵥ star v := (real_rot θ φ μ).mulVec _
open PeriodicLattice  /-! The complexified Wilson form evaluates to a real scalar on real Pauli coordinates, including the commutator face. -/
theorem real_F (θ φ : ℝ) : IsReal (F θ φ) := by simp [IsReal,color_forall,F,adRep,star_s,star_r,map_ofNat (starRingEnd ℂ) 2]
theorem real_T (θ φ : ℝ) : IsReal (T θ φ) := by simp [IsReal,color_forall,T,N,star_s,star_r,map_ofNat (starRingEnd ℂ) 2]
theorem real_alpha (θ φ : ℝ) : IsReal (alpha θ φ) := by intro i j; by_cases h : i = j <;> simp [alpha,Matrix.one_apply,h,star_r]
theorem star_active (θ φ : ℝ) (a b c d u v w z : Col) : star (activePair θ φ a b c d u v w z) = activePair θ φ (star a) (star b) (star c) (star d) (star u) (star v) (star w) (star z) := by simp only [activePair,paired,star_add,star_dot,(real_alpha θ φ).mulVec,(real_T θ φ).mulVec, (real_T θ φ).transpose.mulVec,(real_axes θ).1.mulVec,neg_mulVec,star_neg, ← mulVec_mulVec,(real_F θ φ).mulVec,(real_axes φ).2.mulVec]
noncomputable def RealForm (X : B → Col) := ∀ (i : I) (μ : Fin 4), star (X (Bond.forwardFrom i μ)) = X (Bond.forwardFrom i μ)
variable {X Y : Tower.Edge L n k 0 → Col}
theorem RealForm.div (hx : RealForm X) (θ φ : ℝ) (i : I) : star (divAt θ φ X i) = divAt θ φ X i := by unfold divAt; rw [star_sum]; exact Finset.sum_congr rfl fun μ _ => by rw [star_sub,(real_rot θ φ μ).transpose.mulVec]; simp only [readAt,hx _ _]
theorem RealForm.face (hx : RealForm X) (hy : RealForm Y) (θ φ : ℝ) (p : Face L n k 0) : star (facePair θ φ X Y p) = facePair θ φ X Y p := by simp only [facePair]; split; · { simp only [star_active,hx _ _,hy _ _] }; · { simp only [curl,star_dot,star_sub,star_add,star_rot,hx _ _,hy _ _] }
theorem RealForm.edge [Fintype I] (hx : RealForm X) (hy : RealForm Y) (θ φ : ℝ) : ((edgeForm θ φ X Y).re : ℂ) = edgeForm θ φ X Y := by apply Complex.conj_eq_iff_re.mp; change star ((∑ i, sitePair θ φ X Y i) + correction θ φ X Y) = _; exact show _ = ((∑ i, sitePair θ φ X Y i) + correction θ φ X Y) by simp only [sitePair,correction,star_add,star_sum,hx.face hy,star_dot,hx.div,hy.div]
end Uniform  end  section  open Matrix Filter Topology HelixRank FlatMode  open scoped Matrix.Norms.L2Operator  section  open Tower InfiniteLattice
def ghostFiber (r : ℕ) (μ : AmbientSpace → ℝ) (p : AmbientSpace) (i : Alias (2*r+1)) (x : Plane) := let h := (↑(2*r+1:ℕ):ℝ)⁻¹
  Pauli.ghostAt (freq r p i) (h*x.1) (h*x.2) μ
end  variable {b : Type} [Fintype b] [DecidableEq b] {C : ℝ} {m : ℕ} [NeZero m]  /-! Central mass data common to both weighted diagonal families. -/
def diagonalFine (hm : Odd m) (p : Fin 4 → ℝ) (hp : ∀ μ, -Real.pi ≤ p μ ∧ p μ < Real.pi) (hc : 2 ≤ C) (K : Plane → Matrix (b × Alias m) (b × Alias m) ℂ) (A : Plane → Matrix (b × Alias m) b ℂ) (B : Plane → Matrix b (b × Alias m) ℂ) (hK : Jet K 4 C) (hA : Jet A 4 C) (hB : Jet B 4 C) (he : K 0 = bareDiagonal b (direction (gridBranch m p))) : Fine b C := by
  let U := lowFactor b (direction (gridBranch m p)) (middle m); have hflat : IsUnit (bulkBlock (K 0) U Uᴴ).det ∧ ‖(bulkBlock (K 0) U Uᴴ)⁻¹‖ ≤ 2 := by simpa only [he] using! lowFactor_grid hm p hp
  exact { m := b × Alias m, K := K, U := U, A := A, B := B, hK := hK, hU := (lowFactor_bound _ _).trans (one_le_two.trans hc), hA := hA, hB := hB, hF := hflat.1
          hiF := hflat.2.trans hc }
open scoped Kronecker Real  open Pauli InfiniteLattice  variable {A : Type} [Fintype A] [DecidableEq A]
/-- Inverse scale on normalized Fourier columns. -/ def cellWeight (A : Type) [Fintype A] [DecidableEq A] (q : Fin 4 → Fin m → ℝ) := (aliasChange A q * diagonal (fun j => (scale (direction q j.2):ℂ)⁻¹))ᴴ
variable {p : AmbientSpace}
theorem cellWeight_unit {a : Alias m} {q : Fin 4 → Fin m → ℝ} (h : Frequencies a q) : IsUnit (cellWeight A q) := by refine (Matrix.isUnit_conjTranspose _).mpr (IsUnit.mul (IsUnit.of_mul_eq_one _ (h.aliasChange_unitary A)) ?_); exact isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ => isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')))
omit [Fintype A] in
/-- In the weighted alias basis the bulk is already block diagonal. Undo the scalar on each block. The rank correction is supported on exactly the central alias and becomes the prescribed spectral mass there. -/ theorem weighted_split {r : ℕ} (hm : m = 2*r+1) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (e : b ≃ A) (K : Plane → Matrix (Cells b m) (Cells b m) ℂ) (D : (AmbientSpace → ℝ) → AmbientSpace → ℝ → ℝ → Matrix A A ℂ) (hD : ∀ q θ φ (μ : AmbientSpace → ℝ), D 0 q θ φ + (μ q : ℂ) • (1:Matrix A A ℂ) = D μ q θ φ)
    (he : let q := gridBranch m p
          let h := (m:ℝ)⁻¹
          ∀ x a b t i, K x (a,t) (b,i) = if t=i then (((m:ℝ)/scale (direction q i))^2) • D 0 (aliasPoint q i) (h*x.1) (h*x.2) (e a) (e b) else 0) :
    let U := lowFactor b (direction (gridBranch m p)) (middle m); let h := ((2*r+1:ℕ):ℝ)⁻¹; Splits (fun x => K x + U * Uᴴ) (fun i x => D (centralMass m) (freq r p i) (h*x.1) (h*x.2)) := by
  subst m; simp only [gridBranch_eq, middle_eq] at he ⊢; let M := ((2*r+1:ℕ):ℝ); let s (i) := scale (direction (branch r p) i); let w (u : b × Alias (2*r+1)) : ℂ := ((s u.2 : ℂ)/(M:ℂ))^2; have hM : (M:ℂ) ≠ 0 := (by unfold M; positivity); have hs (i) : (s i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos _).ne'; refine ⟨b,inferInstance,inferInstance,Equiv.refl _,fun _ => e.symm,diagonal w,1, (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (hs i.2) hM)))),isUnit_one,Eventually.of_forall fun x => ?_⟩
  rw [Matrix.mul_one,reindex_refl_refl,lowFactor_mass]; ext ⟨a,t⟩ ⟨b,i⟩; simp only [diagonal_mul,Matrix.add_apply,he,blockDiagonal_apply]; by_cases hti : t = i
  · subst t; simp only [ite_true,eq_self,reindex_apply,Equiv.symm_symm]; rw [← hD _ _ _ (centralMass (2*r+1)),Matrix.submatrix_apply,Matrix.add_apply, Matrix.smul_apply,Matrix.one_apply,central_value r hp]; simp only [Equiv.apply_eq_iff_eq,w,s,M,diagonal_apply,Prod.mk.injEq,and_true,Complex.real_smul,Complex.ofReal_pow, Complex.ofReal_div,smul_eq_mul]; have hs' := hs i; unfold s at hs'; unfold M at hM; rw [show aliasPoint (branch r p) i = freq r p i from rfl]
    split_ifs <;> simp only [Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_zero] <;>
      field_simp <;> ring
  · simp [hti]
open Tower  variable {L n k : ℕ} [NeZero L]  /-! Both physical sectors use the same bounded correction format. -/
def EdgeHalf [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)] [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)] (P : PauliCoordinates L n k) (a C : ℝ) : Prop := ∃ d : TopLabel L n → HelixRank.Edge C, Splits (realEdge P a) (fun p => (d p).saddle) ∧ ∀ p : TopLabel L n, Splits (d p).d.bare (fun i x => spectators (ghostFiber (L^k/2) (centralMass (L^k)) (mom _ p) i x) (smallBlock (L^k/2) (compactSymbol (centralMass (L^k))) (mom _ p) i x))
