import YangMills.ConstantLinks.RankEdgeCanonical


namespace YangMills.Construction.RunningCouplingSlope.Helix.Uniform
open scoped Kronecker ComplexConjugate Real
open Matrix Topology HelixRank FlatMode Tower Quiet WilsonTrace.Angular InfiniteLattice
open Tower.MassivePropagator PeriodicLattice Metric Tower.ConstantProbe

open Filter Pauli
section
variable {L n k m : ℕ}
section
open WilsonJacobi
/-! At the flat field the active and spectator symbols are the same scalar Laplacian. -/
theorem ghost_zero (q : AmbientSpace) : Pauli.ghostAt q 0 0 0 = (latticeSymbol q:ℂ) • (1:Mat) := by
  simp only [Pauli.ghostAt,Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero,
    latticeSymbol,Complex.ofReal_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => lap_flat q 0 0 j (RankTransport.rot_flat j)

theorem symbol_zero (q : AmbientSpace) : spectators (Pauli.ghostAt q 0 0 0) (compactSymbol 0 q 0 0) =
      (latticeSymbol q:ℂ) • (1:Matrix Twelve Twelve ℂ) := by
  have e : (1:WilsonJacobi.E) = fromBlocks (1:Mat) 0 0 (1:Mat) := fromBlocks_one.symm
  rw [ghost_zero,compact_eq,harmonics,line_zero,line_zero,← fromBlocks_one (l:=Fin 3 ⊕ Fin 3) (m:=Fin 3 ⊕ Fin 3)]
  simp only [Pi.zero_apply,add_zero,spectators,e,fromBlocks_smul,smul_zero]
end

/-! Exact alias columns for the trial Wilson stencil, at arbitrary
constant background. -/
noncomputable def modeEdge (q : AmbientSpace) (θ φ : ℝ) := spectators (Pauli.ghostAt q θ φ 0) (compactSymbol 0 q θ φ)

open RankTransport

/-! Entrywise reduction of the weighted stencil for arbitrary background.
Only equal aliases interact. -/
theorem conjugate_alias {A : Type} [Fintype A] [DecidableEq A] {q : Fin 4 → Fin m → ℝ} [NeZero m] {c : Alias m}
    (hq : Frequencies c q) (H : Matrix (A × Alias m) (A × Alias m) ℂ) (D : Alias m → Matrix A A ℂ)
    (h : ∀ a b t i, (∑ s, H (a,t) (b,s) * aliasMatrix q s i) = aliasMatrix q t i * D i a b) (a b : A) (t i : Alias m) :
    let W := (m:ℝ) • (cellWeight A q)ᴴ
    (Wᴴ * H * W) (a,t) (b,i) =
      if t=i then (((m:ℝ)/scale (direction q i))^2) • D i a b else 0 := by
  intro W
  let F := aliasChange A q; have he : H * F = F * blockDiagonal D := waves_intertwine (F:=aliasMatrix q) H D h
  have hh : Fᴴ * (H * F) = blockDiagonal D := by
    rw [he,← Matrix.mul_assoc,show Fᴴ * F = 1 from mul_eq_one_comm.mp (hq.aliasChange_unitary A),Matrix.one_mul]
  let d := fun i : (A × Alias m) => (scale (direction q i.2):ℂ)⁻¹
  have hd : (diagonal d)ᴴ = diagonal d := by
    rw [Matrix.diagonal_conjTranspose]; exact congrArg diagonal (funext fun i => by simp [d])
  have hw : W = (m:ℝ) • (F * diagonal d) := by simp only [W, F, d, cellWeight,conjTranspose_conjTranspose]
  rw [hw,conjTranspose_smul,star_trivial,conjTranspose_mul,hd,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,
    ← Matrix.mul_assoc _ F,Matrix.mul_diagonal,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.diagonal_mul,hh,blockDiagonal_apply]
  by_cases hti : t = i
  · simp only [hti,ite_true,d,Complex.real_smul,Complex.ofReal_pow,
      Complex.ofReal_inv,Complex.ofReal_mul,div_eq_mul_inv]
    ring
  · simp [hti]

theorem weighted_entries [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n)
    (x : Plane) (a b : Axes) (t i : Alias (L^k)) :
    let q := gridBranch (L^k) (mom _ p)
    let ψ := (top_system hL hn k).choose p; let h := finestMesh L k
    weightedStencil hL hn ψ q x (a,t) (b,i) =
      if t=i then ((((L^k:ℕ):ℝ)/scale (direction q i))^2) •
        modeEdge (aliasPoint q i) (h*x.1) (h*x.2) (palette a) (palette b) else 0 := by
  intro q ψ h; obtain ⟨c,hq⟩ := (grid_frequencies hL k p).1
  have hw := (top_system hL hn k).choose_spec; obtain ⟨φ,hφ,hr⟩ := hw.aliases hL hn p
  let D (j) := (modeEdge (aliasPoint q j) (h*x.1) (h*x.2)).submatrix palette palette
  rw [weightedStencil, edgeColumns_eq]; apply conjugate_alias hq _ D; intro a b t i
  have ww (i) : Wave (aliasPoint q i) (φ i) := fun x j => (hφ i).step x j
  exact alias_column hL hn ψ (hw.at_zero p) q φ hφ hr (bareEdge hL (h*x.1) (h*x.2)) (fun j =>
    modeEdge (aliasPoint q j) (h*x.1) (h*x.2)) (fun j => edge_wave hL _ _ _ _ (ww j)) (palette a) (palette b) t i

/-- The zero-field diagonal follows by specializing the same alias formula. -/
theorem stencil_zero [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) :
    let q := gridBranch (L^k) (mom _ p)
    let ψ := (top_system hL hn k).choose p
    weightedStencil hL hn ψ q 0 = bareDiagonal Axes (direction q) := by
  intro q ψ; ext ⟨a,t⟩ ⟨b,i⟩
  rw [weighted_entries hL hn p 0 a b t i]; by_cases hti : t = i
  · subst t
    simp only [if_true,Prod.fst_zero,Prod.snd_zero,mul_zero,modeEdge,symbol_zero,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Equiv.apply_eq_iff_eq]
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl,mul_one,bareDiagonal,Matrix.diagonal_apply_eq,
        Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_pow,normD,← scale_sq, symbol_direction]
      exact congrArg Complex.ofReal (by ring)
    · simp [bareDiagonal,Matrix.diagonal_apply,hab]
  · simp [bareDiagonal,Matrix.diagonal_apply,hti]
end

/-! Scaling removes both powers of the fine side. The zeroth order is
the flat multiplier, the first order uses the momentum gain, all higher
derivatives use the two powers of mesh directly. -/
theorem scaled_entry {f : AmbientSpace → Plane → ℂ} (hf : ContDiff ℝ 4 (Function.uncurry f))
    (h : fderiv ℝ (f 0) 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ closedBall (0:AmbientSpace) π, ∀ t u : ℝ,
    0 ≤ t → 0 ≤ u → u ≤ 1 → t*u ≤ 1 → t*‖q‖ ≤ π → ‖t^2 • f q 0‖ ≤ 1 → Jet (fun x => t^2 • f q (u • x)) 4 C := by
  have hK := isCompact_closedBall (0:AmbientSpace) π
  obtain ⟨B,hB,hbound⟩ := ScaleDerivatives.exists_bound_on_affine_slices
    (G:=Plane) (n:=4) (f:=Function.uncurry f) (hK.prod (isCompact_singleton (x:=(0:Plane)))) (fun _ _ => hf.contDiffAt)
  let D (q) := fderiv ℝ (f q) 0
  have hD : ContDiff ℝ 1 D := hf.fderiv contDiff_const (by norm_num)
  obtain ⟨A,hA'⟩ := hK.exists_bound_of_continuousOn (hD.continuous_fderiv (by norm_num)).continuousOn
  have hzero : (0:AmbientSpace) ∈ closedBall 0 π := mem_closedBall_self Real.pi_pos.le
  have hA : 0 ≤ A := (norm_nonneg _).trans (hA' 0 hzero)
  refine ⟨max 1 (max (A*π) B),zero_le_one.trans (le_max_left ..),?_⟩
  intro q hq t u ht hu hu' htu htq hz
  have hh : Jet (f q) 4 B := by
    refine ⟨(hf.comp (f:=fun x : Plane => (q,x)) (by fun_prop)).contDiffAt,?_⟩
    exact hbound ((ContinuousAffineMap.const ℝ Plane q).prod (ContinuousAffineMap.id ℝ Plane))
      0 ⟨hq,rfl⟩ (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  have hs : ContDiffAt ℝ (4:ℕ) (fun x => f q (u • x)) 0 := by
    have hd : ContDiffAt ℝ 4 (f q) (u • (0:Plane)) := by simpa using hh.smooth
    exact hd.comp 0 (by fun_prop)
  refine ⟨by fun_prop,fun i hi => ?_⟩; by_cases h0 : i=0
  · subst i; rw [norm_iteratedFDeriv_zero,smul_zero]; exact hz.trans (le_max_left ..)
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast hi)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
  refine le_trans ?_ (le_max_right ..); by_cases h1 : i=1
  · subst i
    have he := (convex_closedBall (0:AmbientSpace) π).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD.differentiable (by norm_num) x) hA' hzero hq
    have hd : ‖fderiv ℝ (f q) 0‖ ≤ A * ‖q‖ := by simpa only [D,h,sub_zero] using he
    refine le_trans ?_ (le_max_left ..)
    apply (mul_le_mul_of_nonneg_left (norm_rescale hh.smooth hu 1 (by decide)) (sq_nonneg t)).trans
    rw [norm_iteratedFDeriv_one,pow_one]; refine le_trans (b := t^2 * (A*‖q‖*u)) (by gcongr) ?_
    rw [show t^2 * (A*‖q‖*u) = (t*u)*(A*(t*‖q‖)) by ring]
    exact (mul_le_of_le_one_left (by positivity) htu).trans (mul_le_mul_of_nonneg_left htq hA)
  · refine le_trans ?_ (le_max_right ..)
    apply (mul_le_mul_of_nonneg_left (hh.rescale hu i hi) (sq_nonneg t)).trans
    have hi' := pow_le_pow_of_le_one hu hu' (show 2 ≤ i by omega)
    refine le_trans (b := t^2 * (B*u^2)) (by gcongr) ?_; rw [show t^2*(B*u^2) = (t*u)^2*B by ring]
    exact mul_le_of_le_one_left hB.le (pow_le_one₀ (by positivity) htu)

open scoped Matrix.Norms.L2Operator
section
open WilsonJacobi

section
local notation "Z" => AmbientSpace × Plane
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_N {x u y v : E → ℂ} (hx : ContDiff ℝ 5 x) (hu : ContDiff ℝ 5 u)
    (hy : ContDiff ℝ 5 y) (hv : ContDiff ℝ 5 v) : ContDiff ℝ 5 fun z => N (x z) (u z) (y z) (v z) := by
  apply smooth_matrix; intro i j
  fin_cases i <;> fin_cases j <;> simp [N] <;> fun_prop

@[local fun_prop]
theorem smooth_of_real : ContDiff ℝ 5 Complex.ofReal := Complex.ofRealCLM.contDiff

theorem smooth_ghost : ContDiff ℝ 5 fun z : Z => Pauli.ghostAt z.1 z.2.1 z.2.2 0 := by
  simp only [Pauli.ghostAt,Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero]
  apply ContDiff.sum; intro i _
  have ha : ContDiff ℝ 5 fun z : Z => rot z.2.1 z.2.2 i := (smooth_rotation i).comp contDiff_snd
  have hb := smooth_T ha; simp only [diff,diffR,ph_inv]
  simp only [ph_val]; fun_prop

attribute [local fun_prop] smooth_s smooth_r smooth_N smooth_T

/-! Each polarized entry is smooth jointly in the six real variables. -/
theorem smooth_active : ContDiff ℝ 5 fun z : Z => compactSymbol 0 z.1 z.2.1 z.2.2 := by
  have hx : ContDiff ℝ 5 fun z : Z => s z.2.1 := by fun_prop
  have hy : ContDiff ℝ 5 fun z : Z => s z.2.2 := by fun_prop
  have hu : ContDiff ℝ 5 fun z : Z => r z.2.1 := by fun_prop
  have hv : ContDiff ℝ 5 fun z : Z => r z.2.2 := by fun_prop
  have h0 := (smooth_axes hx hu).1; have h1 := (smooth_axes hy hv).2
  have h2 := (smooth_axes hx.neg hu).1; have h3 := (smooth_axes hy.neg hv).2
  apply smooth_matrix
  rintro (i|i) (j|j) <;> simp only [compactSymbol,stencil,Pi.zero_apply,add_zero,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,transpose_apply]
  all_goals apply smooth_slot
  all_goals
    simp only [delta,pure0,pure1,diag0,diag1,off,Wilson.left,Wilson.right,
      Wilson.leftInv,Wilson.rightInv,Wilson.c,Wilson.d,latticeSymbol]
    fun_prop

noncomputable def symbolEntry (a b : Twelve) (q : AmbientSpace) (x : Plane) := modeEdge q x.1 x.2 a b

theorem smooth_entry (a b : Twelve) : ContDiff ℝ 5 (Function.uncurry (symbolEntry a b)) := by
  rcases a with (a|a)|a <;> rcases b with (b|b)|b
  all_goals first | exact smooth_slot smooth_ghost a b | exact smooth_slot smooth_active a b |
    exact contDiff_const
end

/-! At zero momentum each entry is even on both coordinate axes.
Consequently its twist derivative vanishes there. -/
theorem axis_derivative {f : Plane → ℂ} (h : DifferentiableAt ℝ f 0)
    (p : Plane) (he : ∀ t : ℝ, f (t • (-p)) = f (t • p)) : fderiv ℝ f 0 p = 0 := by
  apply CharZero.neg_eq_self_iff.mp
  rw [← map_neg]; simp only [← h.lineDeriv_eq_fderiv, lineDeriv, zero_add, he]

theorem ghost_even (θ φ : ℝ) : Pauli.ghostAt 0 (-θ) (-φ) 0 = Pauli.ghostAt 0 θ φ 0 := by
  have hs (x : ℝ) : s (-x) = -s x := by simp [s,neg_div]
  have hr (x : ℝ) : r (-x) = r x := by simp [r]
  have h (i : Fin 4) : rot (-θ) (-φ) i = (rot θ φ i)ᵀ := by
    unfold rot
    split_ifs <;> simp [hs,hr,rxT,ryT]
  unfold Pauli.ghostAt; refine congrArg₂ (· + ·) ?_ rfl
  refine Finset.sum_congr rfl fun i _ => ?_; rw [← normal 0 θ φ]; simp [diff,diffR,h,ph]

theorem active_even (θ φ : ℝ) : compactSymbol 0 0 (-θ) 0 = compactSymbol 0 0 θ 0 ∧
    compactSymbol 0 0 0 (-φ) = compactSymbol 0 0 0 φ := by
  have hp : WilsonTrace.P (Wilson.lp 0) = 0 ∧ WilsonTrace.Q (Wilson.lr 0) = 0 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [WilsonTrace.P,WilsonTrace.Q,Wilson.lp,Wilson.lr]
  simp only [compact_eq,harmonics,line_zero,Wilson.calculatedJet,jet,hp.1,hp.2]; simp [WilsonTrace.dup,line,r]

theorem derivative_origin (a b : Twelve) : fderiv ℝ (symbolEntry a b 0) 0 = 0 := by
  have h : DifferentiableAt ℝ (symbolEntry a b 0) 0 :=
    ((smooth_entry a b).comp (f:=fun x : Plane => ((0:AmbientSpace),x)) (by fun_prop)).differentiable (by norm_num) 0
  refine ContinuousLinearMap.ext fun x => ?_; rw [show x = (x.1,0) + ((0:ℝ),x.2) by simp,map_add]
  rw [axis_derivative h (x.1,0),axis_derivative h ((0:ℝ),x.2),zero_add]
  · rfl
  · intro t; have he := ghost_even 0 (t*x.2); rw [neg_zero] at he
    simp [symbolEntry,modeEdge,(active_even 0 (t*x.2)).2,he]
  · intro t; have he := ghost_even (t*x.1) 0; rw [neg_zero] at he
    simp [symbolEntry,modeEdge,(active_even (t*x.1) 0).1,he]
end

variable {m L n k : ℕ} [NeZero L]

/-! A uniform fourth-jet bound for the full physical edge stencil.
Each row sees only the twelve colors at its own alias. -/
theorem alias_bound [NeZero m] {q : Fin 4 → Fin m → ℝ} {a : Alias m} (hq : Frequencies a q) (i : Alias m) :
    aliasPoint q i ∈ closedBall (0:AmbientSpace) π ∧ ((m:ℝ)/scale (direction q i)) * ‖aliasPoint q i‖ ≤ π := by
  let s := scale (direction q i)
  have hs : 0 < s := scale_pos _
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  constructor
  · rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun μ => hq.box μ (i μ)
  rw [div_mul_eq_mul_div,div_le_iff₀ hs,← le_div_iff₀' hm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_; rw [le_div_iff₀' hm,Real.norm_eq_abs]
  change (m:ℝ)*|q μ (i μ)| ≤ π * s; have he := PiLp.norm_apply_le (direction q i) μ
  change ‖FlatMode.slope m (ph (q μ (i μ)))‖ ≤ _ at he; rw [slope_norm] at he
  have hd : ‖direction q i‖ ≤ s := by nlinarith [show s^2 = 1 + ‖direction q i‖^2 from scale_sq _]
  have hc := (mul_le_mul_of_nonneg_left (chord_lower (hq.box μ (i μ))) hm.le).trans (he.trans hd)
  rw [show (m:ℝ) * (2/π * |q μ (i μ)|) = (2 * ((m:ℝ)*|q μ (i μ)|))/π by ring, div_le_iff₀ Real.pi_pos] at hc
  nlinarith [mul_nonneg hm.le (abs_nonneg (q μ (i μ)))]

theorem flat_entry_norm (a b : Axes) (i : Alias m) (d : Alias m → FlatMode.Edge) :
    ‖bareDiagonal Axes d (a,i) (b,i)‖ ≤ 1 := by
  by_cases he : a = b
  · subst a
    rw [bareDiagonal,diagonal_apply_eq,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),normD,div_le_iff₀ (by positivity)]
    linarith
  · simp [bareDiagonal,he]

/-- Restrict the same sparse stencil to any set of components. The ghost uses a
single spectator block, while the edge estimate uses the whole stencil. -/
theorem stencil_uniform {A : Type} [Fintype A] [DecidableEq A]
    (hL : Conventions.IsAdmissibleBlockingFactor L) (σ : A → Axes) :
    ∃ C : ℝ, ∀ {n k : ℕ} [∀ j, Fintype (Vertex L n k j)], ∀ hn : 0 < n,
      ∀ p : TopLabel L n, Jet (fun x =>
        let K := weightedStencil hL hn ((top_system hL hn k).choose p) (gridBranch (L^k) (mom _ p))
        (K x).submatrix (Prod.map σ id) (Prod.map σ id)) 4 C := by
  choose D hD h using fun i : Twelve × Twelve =>
    scaled_entry ((smooth_entry i.1 i.2).of_le (by norm_num)) (derivative_origin i.1 i.2)
  obtain ⟨C,hmax⟩ := (Set.finite_range D).bddAbove; have hC := (hD default).trans (hmax (Set.mem_range_self _))
  let B := (Fintype.card A:ℝ)*C
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B,?_⟩; intro n k _ hn p
  let m := L^k; let q := gridBranch m (mom _ p)
  let ψ := (top_system hL hn k).choose p; let K := weightedStencil hL hn ψ q
  refine RankTransport.alias_jet (fun x => (K x).submatrix (Prod.map σ id) (Prod.map σ id))
    hC hb (sq B).ge (@fun a b t i => ?_)
  change Jet (fun x => K x (σ a,t) (σ b,i)) 4 (if t = i then C else 0)
  by_cases hi : t = i
  · subst t; obtain ⟨c,hq⟩ := (grid_frequencies hL k p).1; obtain ⟨h1,h2⟩ := alias_bound hq i
    let z := (m:ℝ)/scale (direction q i); let u := finestMesh L k
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (pow_pos hL.pos _)
    have hu : u = (m:ℝ)⁻¹ := RankTransport.mesh_inverse L k
    have hz : 0 ≤ z := (div_pos hm (scale_pos _)).le
    have hu' : u ≤ 1 := hu.symm ▸ inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
    have he : z*u ≤ 1 := by rw [hu,mul_inv_le_iff₀ hm,one_mul]; exact div_le_self hm.le (scale_ge _)
    have heq (x) : K x (σ a,i) (σ b,i) =
        z^2 • symbolEntry (palette (σ a)) (palette (σ b)) (aliasPoint q i) (u • x) := by
      simpa only [if_true] using! weighted_entries hL hn p x (σ a) (σ b) i i
    have h0 : ‖z^2 • symbolEntry (palette (σ a)) (palette (σ b)) (aliasPoint q i) 0‖ ≤ 1 := by
      have hh := heq 0; rw [smul_zero] at hh
      have hK : K 0 = bareDiagonal Axes (direction q) := stencil_zero hL hn p
      rw [← hh,hK]; exact flat_entry_norm _ _ _ _
    simp only [if_true]
    have hj := h (palette (σ a),palette (σ b)) _ h1 z u hz (by rw [hu]; positivity) hu' he h2 h0
    exact (hj.mono (hmax (Set.mem_range_self _))).congr (Eventually.of_forall heq)
  · have he (x) : K x (σ a,t) (σ b,i) = 0 := by
      simpa only [if_neg hi] using weighted_entries hL hn p x (σ a) (σ b) t i
    simp only [if_neg hi,he]; simpa using (HelixRank.constant (E:=Plane) (n:=4) (0:ℂ))
end YangMills.Construction.RunningCouplingSlope.Helix.Uniform

namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Matrix Filter Topology HelixRank FlatMode Tower RankTransport Helix.Uniform
open Pauli (aliasPoint)

variable {m : ℕ}

private theorem weighted_vertex (q : Fin 4 → Fin m → ℝ) (R : Matrix (Fin 3) (Fin 3 × Alias m) ℂ) (h : R * aliasChange
    (Fin 3) q = ghostB (cube q)) : R * (cellWeight (Fin 3) q)ᴴ = ghostB (weightedR (direction q) (cube q)) := by
  rw [cellWeight,conjTranspose_conjTranspose,← Matrix.mul_assoc,h]
  ext i ⟨j,t⟩; rw [Matrix.mul_diagonal]
  by_cases hij : i = j <;> simp [ghostB,weightedR,hij,div_eq_mul_inv]

variable {L n k : ℕ} [NeZero L] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, DecidableEq (Idx L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    [DecidableEq (GhostCoordIndex L n k)]

/-- The normalized ghost diagonal is exactly a spectator block of the Wilson
stencil. Both are conjugated by the same Fourier columns. -/
theorem ghost_stencil (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) (p : TopLabel L n) (x : Plane) :
    let q := gridBranch (L^k) (mom _ p)
    let ψ := (top_system hL hn k).choose p
    let e := Prod.map (fun c : Fin 3 => (c, (2 : Fin 4))) (id : Alias (L^k) → Alias (L^k))
    let W := cellWeight (Fin 3) q
    W * (scaledGhost hL hn P ψ x).toBlocks₁₁ * Wᴴ = (weightedStencil hL hn ψ q x).submatrix e e := by
  intro q ψ e S; let H := (blockRow (ghostIndex hL hn k) ψ (realGhost P x)).toBlocks₁₁
  let W := ((L^k:ℕ):ℝ) • (cellWeight (Fin 3) q)ᴴ
  have hw : S * (scaledGhost hL hn P ψ x).toBlocks₁₁ * Sᴴ = Wᴴ * H * W := by
    change cellWeight (Fin 3) q * (((L:ℝ)^2)^k • H) * (cellWeight (Fin 3) q)ᴴ = _
    simp only [W, conjTranspose_smul, star_trivial, conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, Nat.cast_pow]
    rw [← pow_mul, ← pow_mul, mul_comm 2 k]
  rw [hw]
  let h := finestMesh L k; let D (j) := Pauli.ghostAt (aliasPoint q j) (h*x.1) (h*x.2) 0
  have hs := (top_system hL hn k).choose_spec; obtain ⟨φ,hφ,hr⟩ := hs.aliases hL hn p
  have ww (i) : Pauli.Wave (aliasPoint q i) (φ i) := fun y j => (hφ i).step y j
  obtain ⟨c,hq⟩ := (grid_frequencies hL k p).1
  have hc (a b : Fin 3) (t i : Alias (L^k)) :
      (∑ s, H (a,t) (b,s) * aliasMatrix q s i) = aliasMatrix q t i * D i a.rev b.rev := by
    have hh := Pauli.alias_column hL hn ψ (hs.at_zero p) q φ hφ hr
      (Pauli.bareGhost (h*x.1) (h*x.2)) D (fun j => Pauli.ghost_wave _ _ _ _ (ww j)) a.rev b.rev t i
    dsimp only at hh
    rw [← bare_ghost_row hL hn hk P x ψ] at hh; simpa [H, reindex_apply, reverseColor] using hh
  ext ⟨a,t⟩ ⟨b,i⟩; have ha := conjugate_alias hq H (fun j => (D j).submatrix Fin.rev Fin.rev) hc a b t i
  exact ha.trans (weighted_entries hL hn p x (a,2) (b,2) t i).symm

theorem weightedGhost_row (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k) (p : TopLabel L n) :
    let W := forceWeight (gridBranch (L^k) (mom _ p))
    let ψ := (top_system hL hn k).choose p
    ∀ᶠ x in 𝓝 0, weightedGhost hL hn (k:=k) p x =
      W * blockRow (ghostIndex hL hn k) ψ (realGhost P x) * (((L^k:ℕ):ℂ)^2 • Wᴴ) := by
  intro W ψ
  have hs (x) : W * blockRow (ghostIndex hL hn k) ψ (realGhost P x) * (((L^k:ℕ):ℂ)^2 • Wᴴ) =
      W * scaledGhost hL hn P ψ x * Wᴴ := by
    simp only [scaledGhost,Matrix.mul_smul,Matrix.smul_mul]
    rw [← Complex.coe_smul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast,
      Nat.cast_pow,← pow_mul,← pow_mul,mul_comm 2 k]
  filter_upwards [scaledGhost_parts hL hn hk P (top_system hL hn k).choose_spec p] with x hx
  rw [hs]; unfold W ψ
  rw [hx,forceWeight,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [conjTranspose_one,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    Matrix.mul_one,Matrix.one_mul,ghost_stencil hL hn hk P p]
  rfl

theorem weightedGhost_rows (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hk : 1 ≤ k) (P : PauliCoordinates L n k) : Splits (realGhost P) (weightedGhost hL hn (k:=k)) := by
  let W (p : TopLabel L n) := forceWeight (gridBranch (L^k) (mom _ p))
  have hu (p : TopLabel L n) : IsUnit (W p) ∧ IsUnit (((L^k:ℕ):ℂ)^2 • (W p)ᴴ) := by
    obtain ⟨a,hq⟩ := (grid_frequencies hL k p).1
    have hf : IsUnit (W p) := forceWeight_unit hq; refine ⟨hf,?_⟩
    rw [isUnit_iff_isUnit_det,det_smul,det_conjTranspose]
    have h : ((L^k:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (L^k)
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ h)))
      (isUnit_star.mpr ((isUnit_iff_isUnit_det _).mp hf))
  refine ((top_system hL hn k).choose_spec.split hL hn (A:=realGhost P) (u:=ghostIndex hL hn k)
    (ghost_periodic hL hn hk P) W (fun p => ((L^k:ℕ):ℂ)^2 • (W p)ᴴ) hu).congr ?_
  exact weightedGhost_row hL hn hk P

theorem weightedGhost_zero (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) :
    weightedGhost hL hn (k:=k) p 0 = FlatMode.ghostMatrix (gridBranch (L^k) (mom _ p)) := by
  let q := gridBranch (L^k) (mom _ p)
  have hv := weighted_vertex q _ (vertexRow_flat hL hn ((top_system hL hn k).choose_spec) p)
  have ht := congrArg Matrix.conjTranspose hv; rw [conjTranspose_mul,conjTranspose_conjTranspose] at ht
  simp only [weightedGhost,stencil_zero hL hn p,FlatMode.ghostMatrix]; congr 1
  ext ⟨a,i⟩ ⟨b,j⟩; simp [ghostK,bareDiagonal,Matrix.diagonal_apply,Prod.map]

theorem weightedGhost_realizes (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (p : TopLabel L n) :
    Realizes (weightedGhost hL hn (k:=k) p 0) (FlatMode.ghostAt (L^k/2) (mom _ p)) := by
  rw [weightedGhost_zero hL hn]; obtain ⟨r,hr⟩ := hL.1.pow (n := k)
  rw [hr,gridBranch_eq,show (2*r+1)/2 = r by omega]; exact canonical_ghost r _
end YangMills.Construction.RunningCouplingSlope.Helix

namespace YangMills.Construction.RunningCouplingSlope.RankTransport
open scoped Matrix.Norms.L2Operator
open Matrix Topology HelixRank FlatMode Tower Matrices Helix Helix.Uniform
open TheStatementsProvedTogether PeriodicLattice NoiseJet

section
open Filter Quiet

/-! The full physical edge coupling is a compressed product of the
scaled crossing derivatives followed by a contraction. -/
variable {L n k : ℕ} [NeZero L]

section
variable [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]

omit [NeZero L] in
theorem coupling_rows (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) (ψ : Vertex L n k k → ℂ) (q : Fin 4 → Fin (L^k) → ℝ) : ∀ᶠ x in 𝓝 (0:Plane),
    shiftedCells (topEdges hL k) (fineIndex hL hn k) (crossingProduct L n k k x) ∧ weightedCoupling hL hn P ψ q x =
    waveRow (topEdges hL k) (fineIndex hL hn k) (crossingProduct L n k k x) ψ * (cellWeight Axes q)ᴴ := by
  filter_upwards [crossing_eq P hL hn hk, maps_near hL hn hk] with x he hu
  rw [he]; refine ⟨@fun i j t s => ?_, ?_⟩
  · have h := map_shift hL hn P hu.shifted_spec i j 0 s t; rw [zero_add] at h
    exact congrArg (fun y : ℝ => (L:ℝ)^k • Complex.ofReal y) h
  · rw [weightedCoupling,edgeCoupling,rect_wave,waveRow_smul,edgeColumns_eq,Nat.cast_pow,
      Matrix.mul_smul,Matrix.smul_mul]
end

theorem coupling_uniform (hL : Conventions.IsAdmissibleBlockingFactor L) : ∃ C : ℝ, ∀ {n k : ℕ}
    [∀ j, Fintype (Vertex L n k j)] [∀ j, Fintype (Tower.Edge L n k j)] [∀ j, Fintype (PositiveEdge L n k j)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [∀ j, DecidableEq (Idx L n k j)],
    ∀ hn : 0 < n, 1 ≤ k → ∀ (P : PauliCoordinates L n k) (p : TopLabel L n),
    Jet (weightedCoupling hL hn P ((top_system hL hn k).choose p) (gridBranch (L^k) (mom _ p))) 4 C := by
  obtain ⟨C,hC,hs⟩ := cross_uniform hL; refine ⟨2^4 * Real.exp (2^4*(C / (L-(1:ℝ)))) * 1,?_⟩
  intro n k _ _ _ _ _ hn hk P p; let ψ := (top_system hL hn k).choose
  have hw : TopWaves ψ := (top_system hL hn k).choose_spec; have hu := hw.unit_norm hL hn p
  obtain ⟨a,hq⟩ := (grid_frequencies hL k p).1
  have he := coupling_rows hL hn hk P (ψ p) (gridBranch (L^k) (mom _ p))
  have ht := product_jet hL hC (k:=k) (hs hn)
  have hr := waveRow_jet (u:=topEdges hL k) (v:=fineIndex hL hn k) ht hu
    (hw.multiplicative hL hn p) (he.mono fun _ hx => hx.1)
  have hW := (HelixRank.constant (E:=Plane) (n:=4) _).mono (cellWeight_bound Axes hq)
  exact (hr.matMul hW.adjoint).congr (he.mono fun _ hx => hx.2)
end

section
variable {L n k : ℕ} [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]

/-- Compress the norm error in the noise covariance to one Fourier mode.
The previous noise slots need no simultaneous diagonalization. -/
private theorem flat_noise (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hk : 1 ≤ k)
    (P : PauliCoordinates L n k) {a : ℝ} (ha : 0 < a) {ψ : TopLabel L n → Vertex L n k k → ℂ} (hw : TopWaves ψ)
    (p : TopLabel L n) : ‖edgeCovariance hL P (ψ p) a 0 - a⁻¹ • (1 : Matrix Axes Axes ℂ)‖ ≤ a⁻¹ * (6 / (L:ℝ)) := by
  let X := (Quiet.covariance P a (links L n k 0 0)).map Complex.ofReal
  let u := topEdges (n:=n) hL k; let E := embedMode u (ψ p)
  have hs : shiftedCells u u X := by
    intro i j t s; have e := noise_shift hL hn P (maps_near hL hn hk).self_of_nhds.shifted_spec a i j 0 s t
    rw [zero_add] at e; exact congrArg Complex.ofReal e
  have hi : Eᴴ * E = 1 := embedMode_iso u (hw.unit_norm hL hn p)
  have he : X * E = E * waveRow u u X (ψ p) := embedMode_intertwine (hw.multiplicative hL hn p) hs
  have ht : waveRow u u X (ψ p) - a⁻¹ • (1 : Matrix Axes Axes ℂ) = Eᴴ * ((X - a⁻¹ • 1) * E) := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,he,Matrix.mul_sub,Matrix.mul_smul,
      ← Matrix.mul_assoc,hi,Matrix.one_mul]
  change ‖waveRow u u X (ψ p) - _‖ ≤ _; rw [ht]
  refine (norm_compression ((Matrix.l2_opNorm_conjTranspose E).le.trans (iso_bound hi)) (iso_bound hi) _).trans ?_
  unfold X; rw [flat_covariance P hL hn,← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr ha.le)]
  exact mul_le_mul_of_nonneg_left (flat_response hL hn hk P).2 (inv_nonneg.mpr ha.le)
end

private theorem noise_difference {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix I I ℂ) (B : Matrix J I ℂ) (X Y : Matrix J J ℂ) :
    ‖fromBlocks A Bᴴ B (-X) - fromBlocks A Bᴴ B (-Y)‖ ≤ ‖Y-X‖ := by
  let E := fromRows (0 : Matrix I J ℂ) (1 : Matrix J J ℂ)
  have h : fromBlocks A Bᴴ B (-X) - fromBlocks A Bᴴ B (-Y) = E * ((Y-X) * Eᴴ) := by
    simp only [E,conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_zero,
      conjTranspose_one,mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
    ext (i|j) (i'|j') <;> simp [sub_eq_add_neg,add_comm]
  have he : ‖E‖ ≤ 1 := (inclusion_bounds I J).2
  exact h.symm ▸ norm_compression he ((Matrix.l2_opNorm_conjTranspose E).le.trans he) _

theorem canonical_grid {m : ℕ} (hm : Odd m) (d : ℝ) (p : Fin 4 → ℝ) :
    Realizes (edgeCanonical d (gridBranch m p)) (edgeAt (m/2) p (fun v => d • v)) := by
  obtain ⟨r,rfl⟩ := hm
  rw [gridBranch_eq,show (2*r+1)/2 = r by omega]; exact canonical_edge _ _

variable {L n k : ℕ} [NeZero L] [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)] [∀ j, DecidableEq (Idx L n k j)]

theorem weightedEdge_inverse (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hk : 1 ≤ k) (P : PauliCoordinates L n k) {a : ℝ} (ha : 0 < a) [WideBlock a L] (p : TopLabel L n) :
    IsUnit (weightedEdge hL hn P a p 0).det ∧ ‖(weightedEdge hL hn P a p 0)⁻¹‖ ≤ edgePrice a := by
  let q := gridBranch (L^k) (mom _ p)
  let ψ := (top_system hL hn k).choose
  have hw : TopWaves ψ := (top_system hL hn k).choose_spec; unfold weightedEdge
  dsimp only
  obtain ⟨_,hq⟩ := (grid_frequencies hL k p).1
  have hp := flat_reduction hq _ _ (vertexRow_flat hL hn hw p) (divRow_edgeColumns hL hn hk P hw p)
  dsimp only at hp; rw [(physical_cell hL hn hk).self_of_nhds P a hw p,weighted_blocks q _ _ _ _ _ _ hp]
  refine edge_perturb ha (canonical_grid (m:=L^k) hL.1.pow a⁻¹ (mom _ p)) (mom_box p) ?_
  have hs := stencil_zero (k:=k) hL hn p; have hc := edgeCoarse_flat hL hn hk P hw p
  dsimp only [weightedStencil,weightedCoupling] at hs hc; rw [hs,hc]
  have hE : 0 ≤ edgePrice a := by unfold edgePrice; positivity
  refine (mul_le_mul_of_nonneg_left ((noise_difference _ _ _ _).trans (flat_noise hL hn hk P ha hw p)) hE).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, div_le_one (show 0 < (L:ℝ) by exact_mod_cast hL.pos)]; exact WideBlock.enough
end YangMills.Construction.RunningCouplingSlope.RankTransport
