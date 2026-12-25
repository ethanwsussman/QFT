import Solution.Geometry.Hessians.SupportHessian  import Solution.Expansion.Observables.LocalChainAboveALevel  import Solution.Moments.Correlations.MaxwellFormOfTheBareLevelProof
section  open scoped RealInnerProductSpace  namespace YangMills.GaugeGroups.SimpleModel  open Construction TorusFields TorusPaths TorusContours  variable (S : SimpleModel) {n : ℕ}
noncomputable def colour (i : Fin S.D.dim) : S.D.TraceMatrix →L[ℝ] ℝ := innerSL ℝ (S.basis i : S.D.TraceMatrix)
noncomputable def components (A : TorusBond n → S.D.TraceMatrix) : Fin S.D.dim → TorusBond n → ℝ := fun i b => S.colour i (A b)
theorem norm_sq_colours {v : S.D.TraceMatrix} (hv : v ∈ S.D.traceLieAlgebra) : ‖v‖ ^ 2 = ∑ i, (S.colour i v) ^ 2 := (S.basis.sum_sq_inner_right ⟨v,hv⟩).symm
theorem curl_sq_colours (A : TorusBond n → S.D.TraceMatrix) (ha : ∀ b, A b ∈ S.D.traceLieAlgebra) (p : Wilson.Face n) : ‖S.curl (fun x i => A (x,i)) p‖ ^ 2 = ∑ i, WeightedResponses.curl (S.components A i) p.1 ^ 2 := by obtain ⟨⟨x,j,k⟩, hjk⟩ := p; rw [S.norm_sq_colours (show S.curl (fun y i => A (y,i)) ⟨(x,j,k), hjk⟩ ∈ S.D.traceLieAlgebra from S.D.traceLieAlgebra.sub_mem (S.D.traceLieAlgebra.sub_mem (S.D.traceLieAlgebra.add_mem (ha _) (ha _)) (ha _)) (ha _))]; simp only [curl, map_add, map_sub, WeightedResponses.curl, components, unitStep]
theorem colour_signedSum (i : Fin S.D.dim) (A : TorusBond n → S.D.TraceMatrix) (p : BondWord n) : S.colour i (S.D.signedSum A p) = MomentLaw.sumAlongWord (S.components A i) p := by simp only [GaugeDatum.signedSum, MomentLaw.sumAlongWord, components, map_list_sum, List.map_map, Function.comp_def, apply_ite (S.colour i), map_neg]
/-- The link Hessian uses exactly the contour average of the scalar chain. Each colour of the coarse field is compared only with its own fine field. -/
theorem contour_hessian_colours [NeZero n] {L : ℕ} (hL : Odd L) (c : TorusBond n) (X : ℝ → TorusBond (n * L) → S.D.G) (V : ℝ → S.D.G) (h₀ : ∀ b, X 0 b = 1) (hv : V 0 = 1) (hX : ∀ b, ContDiffAt ℝ 2 (fun t => S.D.toSpace (X t b)) 0) (hV : ContDiffAt ℝ 2 (S.D.toSpace ∘ V) 0) : let A := fun b => deriv (fun t => S.D.toSpace (X t b)) 0; let B := deriv (S.D.toSpace ∘ V) 0
    deriv (deriv fun t => S.D.supportGap (∑ e ∈ contourIndex L, contourWeight L • S.D.toSpace (S.D.orientedTransport (X t) (contourWord L c.1 c.2 e))) (S.D.toSpace (V t))) 0 = ∑ i, (MomentLaw.contourAverage L (S.components A i) c - S.colour i B) ^ 2 := by
  intro A B; let p := fun e : ↥(contourIndex L) => contourWord L c.1 c.2 e; let w := fun _ : ↥(contourIndex L) => contourWeight L; have hp (e) : S.D.signedSum A (p e) ∈ S.D.traceLieAlgebra := (by obtain ⟨hz, -, hd⟩ := S.D.orientedTransport_velocity X h₀ hX (p e); exact S.D.velocity_mem_lieAlgebra (U := fun t => S.D.orientedTransport (X t) (p e)) hz hd); have hb : B ∈ S.D.traceLieAlgebra := S.D.velocity_mem_lieAlgebra hv (hV.differentiableAt (by norm_num)).hasDerivAt
  have h := (S.D.link_quadratic p X V (show ∑ e, w e = 1 by
    unfold w; rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    exact contourWeight_mul_card hL) h₀ hv hX hV).trans (S.norm_sq_colours (show (∑ e, w e • S.D.signedSum A (p e)) - B ∈ S.D.traceLieAlgebra from S.D.traceLieAlgebra.sub_mem (S.D.traceLieAlgebra.sum_mem fun e _ => S.D.traceLieAlgebra.smul_mem _ (hp e)) hb))
  simp only [MomentLaw.contourAverage, Finset.mul_sum, ← Finset.sum_coe_sort (contourIndex L)]; simpa only [map_sub, map_sum, map_smul, smul_eq_mul, S.colour_signedSum] using! h
end YangMills.GaugeGroups.SimpleModel  end  section  open Filter MeasureTheory  open scoped RealInnerProductSpace Topology  namespace YangMills.GaugeGroups  open Construction TorusFields TorusContours  namespace GaugeDatum  variable (D : GaugeDatum)
noncomputable def linkDensity (s : ℝ) (M : D.TraceMatrix) (V : D.G) : ℝ := LinkLaw.density D.haar (fun g => ⟪M, D.toSpace g⟫) s V
theorem linkDensity_factor {s : ℝ} (hs : 0 < s) (M : D.TraceMatrix) (V : D.G) : D.linkDensity s M V = Real.exp (D.normalizingRemainder s M + (D.dim : ℝ) / 2 * Real.log s - s * D.supportGap M (D.toSpace V)) := by
  have hsup : D.supportFunction (s • M) = s * D.supportFunction M := by
    have h := isGreatest_supportFunction M; refine (isGreatest_supportFunction (s • M)).unique ⟨?_, ?_⟩
    · obtain ⟨u, hu, he⟩ := h.1
      exact ⟨u, hu, (real_inner_smul_left _ _ _).trans (congrArg (s * ·) he)⟩
    · rintro _ ⟨u, hu, rfl⟩; exact (real_inner_smul_left _ _ _).trans_le (mul_le_mul_of_nonneg_left (h.2 ⟨u, hu, rfl⟩) hs.le)
  obtain ⟨hp, he⟩ := LinkLaw.density_pos_log D.haar (fun g => ⟪M, D.toSpace g⟫) s (continuous_const.inner (ExponentialNeighbourhood.continuous_toSpace D)) (D.supportFunction M) V; unfold linkDensity; rw [← Real.exp_log hp, he, normalizingRemainder, hsup, supportGap, LinkLaw.gap, LinkLaw.partition]; congr 1; ring
end GaugeDatum  namespace SimpleModel  variable (S : SimpleModel) {n : ℕ} [NeZero n] {L : ℕ}
/-- The unperturbed contour mean of the block kernel. -/ noncomputable def plainMean (L : ℕ) (W : Wilson.Field S.model (n*L)) (c : TorusBond n) := ∑ e ∈ contourIndex L, contourWeight L • S.D.toSpace (S.D.orientedTransport (fun b : TorusBond (n*L) => W b.1 b.2) (contourWord L c.1 c.2 e))
end SimpleModel  end YangMills.GaugeGroups  end  section  set_option autoImplicit false  namespace YangMills.GaugeGroups.GaugeDatum  open Construction BlockAverages TorusContours TorusFields
/-- In a constant commuting field each contour transports by the straight link power. The outgoing arm and its reverse cancel around that power. -/ theorem orientedTransport_homogeneous (D : GaugeDatum) {n L : ℕ} [NeZero n] {X : TorusBond (n*L) → D.G} {U : Fin 4 → D.G} (hx : ∀ b, X b = U b.2) (hc : ∀ i j, Commute (U i) (U j)) (c : TorusBond n) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : D.orientedTransport X (contourWord L c.1 c.2 e) = U c.2 ^ L := by
  let f (a : PathStep) := if a.2 then U a.1 else (U a.1)⁻¹; have read (p : List PathStep) (x : TorusSite (n*L)) : D.orientedTransport X (pathToWord x p) = (p.map f).prod := by
    induction p generalizing x with
    | nil => rfl
    | cons a p ih =>
      unfold orientedTransport at ih ⊢; simp only [hx] at ih ⊢
      obtain ⟨i, _|_⟩ := a <;> simp [pathToWord, f, ih]
  have cancel (p : List PathStep) : ((p ++ List.replicate L (c.2,true) ++ reversePath p).map f).prod = U c.2 ^ L := by
    have back : ((reversePath p).map f).prod = (p.map f).prod⁻¹ := by rw [List.prod_inv_reverse, reversePath, List.map_map, (show (f ∘ fun a : PathStep => (a.1,!a.2)) = fun a => (f a)⁻¹ by funext a; obtain ⟨i,_|_⟩ := a <;> simp [f]), List.map_reverse, List.map_map] <;> rfl
    have H : Commute (p.map f).prod (U c.2 ^ L) := by apply Commute.pow_right; refine Commute.list_prod_left _ _ ?_; intro u hu; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu; unfold f; split; · { exact hc _ _ }; · { exact (hc _ _).inv_left }
    rw [List.map_append,List.prod_append,back,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,show f (c.2,true) = U c.2 from rfl,H.eq,mul_inv_cancel_right]
  rw [contourWord, read]; exact cancel (axisPath e.1 e.2)
end YangMills.GaugeGroups.GaugeDatum  namespace YangMills.GaugeGroups.GaugeDatum  variable (D : GaugeDatum) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : WithTop ℕ∞} {x : E}
theorem toSpace_mul_smooth {U V : E → D.G} (hU : ContDiffAt ℝ k (D.toSpace ∘ U) x) (hV : ContDiffAt ℝ k (D.toSpace ∘ V) x) : ContDiffAt ℝ k (fun t => D.toSpace (U t * V t)) x := show ContDiffAt ℝ k (fun t => (D.linkMul ∘ (D.toSpace ∘ U)) t ((D.toSpace ∘ V) t)) x by exact ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D.TraceMatrix) (F := D.TraceMatrix →L[ℝ] D.TraceMatrix) D.linkMul : ContDiff ℝ k D.linkMul).contDiffAt.comp x hU).clm_apply hV
theorem orientedTransport_smooth {α : Type} (X : E → α → D.G) (hX : ∀ a, ContDiffAt ℝ k (fun t => D.toSpace (X t a)) x) (p : List (α × Bool)) : ContDiffAt ℝ k (fun t => D.toSpace (D.orientedTransport (X t) p)) x := by
  induction p with
  | nil => simp only [orientedTransport, List.map_nil, List.prod_nil]; exact contDiffAt_const
  | cons e p ih =>
    obtain ⟨a,b⟩ := e; simp only [orientedTransport, List.map_cons, List.prod_cons]; refine D.toSpace_mul_smooth (U := fun t => if b then X t a else (X t a)⁻¹) (V := fun t => D.orientedTransport (X t) p) ?_ ih
    cases b; · { exact D.linkStar.contDiff.contDiffAt.comp x (hX a) }; · { exact hX a }
