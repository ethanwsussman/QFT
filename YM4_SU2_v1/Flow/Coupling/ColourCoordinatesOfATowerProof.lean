import YangMills.Expansion.Coupling.SoftChainOnATower
import YangMills.Flow.Towers.QuadraticFormsAndTransposesOnTheRealSpacesProof

namespace YangMills.Construction.RunningCouplingSlope
variable {L n k : ℕ}
section
open scoped Matrix.Norms.L2Operator Classical
abbrev LevelFormIndex (L n k : ℕ) : Type :=
  Fin 3 × Tower.PositiveEdge L n k 0 ⊕ (Σ i : Fin k, Fin 3 × Tower.PositiveEdge L n k (i + 1))
abbrev SaddlePointIndex (L n k : ℕ) : Type := LevelFormIndex L n k ⊕ Fin 3 × Tower.PositiveEdge L n k k
abbrev GhostCoordIndex (L n k : ℕ) : Type := Fin 3 × Tower.Vertex L n k 0 ⊕ Fin 3 × Tower.Vertex L n k k
structure PauliCoordinates (L n k : ℕ) [Fintype (LevelFormIndex L n k)]
    [Fintype (Fin 3 × Tower.PositiveEdge L n k k)] [Fintype (GhostCoordIndex L n k)]
    [Fintype (Fin 3 × Tower.Vertex L n k 0)] [Fintype (Fin 3 × Tower.Vertex L n k k)] where
  formCoords : LevelForms L n k ≃ₗ[ℝ] (LevelFormIndex L n k → ℝ)
  topFormCoords : Tower.edgeFormSpace L n k k ≃ₗ[ℝ] (Fin 3 × Tower.PositiveEdge L n k k → ℝ)
  ghostCoords : (Tower.vertexFunctionSpace L n k 0 × Tower.vertexFunctionSpace L n k k) ≃ₗ[ℝ]
    (GhostCoordIndex L n k → ℝ)
  formCoords_base : ∀ (ξ : LevelForms L n k) ι, Tower.toPauliCoeffs
        (Tower.restrictToPositiveEdges (ξ.1 : Tower.Edge L n k 0 → Matrices.ComplexMatrix2)) ι =
      ((formCoords ξ (.inl ι) : ℝ) : ℂ)
  formCoords_level : ∀ (ξ : LevelForms L n k) (i : Fin k) ι, Tower.toPauliCoeffs
        (Tower.restrictToPositiveEdges (ξ.2 i : Tower.Edge L n k (i + 1) → Matrices.ComplexMatrix2)) ι =
      ((formCoords ξ (.inr ⟨i, ι⟩) : ℝ) : ℂ)
  topFormCoords_apply : ∀ (μ : Tower.edgeFormSpace L n k k) ι, Tower.toPauliCoeffs
        (Tower.restrictToPositiveEdges (μ : Tower.Edge L n k k → Matrices.ComplexMatrix2)) ι =
      ((topFormCoords μ ι : ℝ) : ℂ)
  ghostCoords_fst : ∀ (g : Tower.vertexFunctionSpace L n k 0 × Tower.vertexFunctionSpace L n k k) ι,
    Tower.toPauliCoeffs (g.1 : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) ι = ((ghostCoords g (.inl ι) : ℝ) : ℂ)
  ghostCoords_snd : ∀ (g : Tower.vertexFunctionSpace L n k 0 × Tower.vertexFunctionSpace L n k k) ι,
    Tower.toPauliCoeffs (g.2 : Tower.Vertex L n k k → Matrices.ComplexMatrix2) ι = ((ghostCoords g (.inr ι) : ℝ) : ℂ)
  lower_pairing : ∀ g h : Tower.vertexFunctionSpace L n k 0 × Tower.vertexFunctionSpace L n k k,
    (Tower.traceFinsumPairing g.1.val h.1.val).re = ∑ i, ghostCoords g (.inl i) * ghostCoords h (.inl i)
  upper_pairing : ∀ g h : Tower.vertexFunctionSpace L n k 0 × Tower.vertexFunctionSpace L n k k,
    (Tower.traceFinsumPairing g.2.val h.2.val).re = ∑ i, ghostCoords g (.inr i) * ghostCoords h (.inr i)
  formCoords_pairing : ∀ ξ ξ' : LevelForms L n k,
    levelPairing (formValues ξ) (formValues ξ') = ∑ ι, formCoords ξ ι * formCoords ξ' ι
  topFormCoords_pairing : ∀ μ μ' : Tower.edgeFormSpace L n k k,
    (Tower.edgeFormPairing (μ : Tower.Edge L n k k → Matrices.ComplexMatrix2)
        (μ' : Tower.Edge L n k k → Matrices.ComplexMatrix2)).re =
      ∑ ι, topFormCoords μ ι * topFormCoords μ' ι

variable {I : Type} [Fintype I] (Φ : LevelForms L n k ≃ₗ[ℝ] (I → ℝ))
    (hp : ∀ ξ η, levelPairing (formValues ξ) (formValues η) = Φ ξ ⬝ᵥ Φ η)
    {a : ℝ} {X : ChainPoint L n k} {μ : Tower.edgeFormSpace L n k k} {T : LevelForms L n k →ₗ[ℝ] LevelForms L n k}
include hp

/-- Polarization recovers every matrix entry from the diagonal values. -/
theorem gauged_polarization (hT : IsGaugedOperator a X μ T) (x y : LevelForms L n k) :
    Φ x ⬝ᵥ Φ (T y) = (gaugedRightValue a X μ (x+y) - gaugedRightValue a X μ x - gaugedRightValue a X μ y) / 2 := by
  let B : LinearMap.BilinForm ℝ (LevelForms L n k) := (dotProductBilin ℝ ℝ).compl₁₂ Φ.toLinearMap (Φ.toLinearMap ∘ₗ T)
  have hs : B.IsSymm := by
    refine ⟨fun u v => ?_⟩
    change Φ u ⬝ᵥ Φ (T v) = Φ v ⬝ᵥ Φ (T u); rw [← hp,hT.1,hp,dotProduct_comm]
  have hd (u) : B u u = gaugedRightValue a X μ u := (hp u (T u)).symm.trans (hT.2 u)
  simpa only [hd] using! hs.polarization x y

theorem gaugedOperator_eq_of_pairing (hT : IsGaugedOperator a X μ T) : gaugedOperator a X μ = T := by
  have hS : IsGaugedOperator a X μ (gaugedOperator a X μ) :=
    Classical.epsilon_spec (p := IsGaugedOperator a X μ) ⟨T, hT⟩
  refine LinearMap.ext fun y => Φ.injective <| dotProduct_eq _ _ fun v => ?_
  obtain ⟨x,rfl⟩ := Φ.surjective v
  rw [dotProduct_comm _ (Φ x), dotProduct_comm (Φ (T y)) (Φ x),
    gauged_polarization Φ hp hS, gauged_polarization Φ hp hT]
end

open Tower Matrices

private theorem traceFinsumPairing_eq_sum {σ : Type} [inst : Fintype (Fin 3 × σ)] (f g : σ → ComplexMatrix2)
    (hf : ∀ x, f x ∈ ComplexMatrix2.traceless) (hg : ∀ x, g x ∈ ComplexMatrix2.traceless) :
    traceFinsumPairing f g = ∑ i : Fin 3 × σ, toPauliCoeffs f i * toPauliCoeffs g i := by
  have : Finite σ := Finite.of_surjective (Prod.snd : Fin 3 × σ → σ) Prod.snd_surjective
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain rfl : inst = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [traceFinsumPairing, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun x _ => HessianOfFormMatrix.halfTrace_mul_eq_sum (hf x) (hg x)

/-- Hermitian traceless fields are determined by their real Pauli coordinates
on any set of sites where values can be assigned freely and uniquely. -/
private theorem pauliAt {α β : Type} [Fintype (Fin 3 × β)] (V : Submodule ℝ (α → ComplexMatrix2)) (s : β → α)
    (hv : ∀ f : V, ∀ x, f.val (s x) ∈ ComplexMatrix2.hermitianTraceless)
    (hi : ∀ f g : V, (∀ x, f.val (s x) = g.val (s x)) → f = g)
    (hs : ∀ u : β → ComplexMatrix2, (∀ x, u x ∈ ComplexMatrix2.hermitianTraceless) → ∃ f : V, ∀ x, f.val (s x) = u x) :
    ∃ Ψ : V ≃ₗ[ℝ] (Fin 3 × β → ℝ), (∀ (f : V) i, toPauliCoeffs (f.val ∘ s) i = (Ψ f i : ℂ)) ∧
      ∀ f g : V, traceFinsumPairing (f.val ∘ s) (g.val ∘ s) = ((∑ i, Ψ f i * Ψ g i : ℝ) : ℂ) := by
  let T : V →ₗ[ℝ] (Fin 3 × β → ℝ) := LinearMap.pi fun i =>
    Complex.reLm.comp (((pauliCoeff i.1).restrictScalars ℝ).comp ((LinearMap.proj (s i.2)).comp V.subtype))
  have ht (f : V) (i : Fin 3 × β) : pauliCoeff i.1 (f.val (s i.2)) = (T f i : ℂ) := by
    exact Complex.ext rfl (SharedProofs.pauliCoeff_im_eq_zero (hv f i.2) i.1)
  have hinj : Function.Injective T := @fun f g h => hi f g fun x => by
    have expand (f : V) : f.val (s x) = ∑ a, (T f (a,x) : ℂ) • ComplexMatrix2.pauliFamily a := by
      simp_rw [← ht]; exact eq_sum_pauliCoeff_smul_of_traceless (hv f x).2
    rw [expand f,expand g,h]
  have hsurj : Function.Surjective T := fun y => by
    obtain ⟨f,hf⟩ := hs (ofPauliCoeffs fun i => (y i : ℂ)) fun x => by
      refine Submodule.sum_mem _ fun a _ => ?_; rw [Complex.coe_smul]
      exact ComplexMatrix2.hermitianTraceless.smul_mem _ (PowerExpCharts.pauliFamily_mem_hermitianTraceless a)
    refine ⟨f,funext fun i => Complex.ofReal_injective ?_⟩
    rw [← ht,hf]; exact PauliCoefficients.of_sum (fun a => (y (a,i.2) : ℂ)) i.1
  refine ⟨LinearEquiv.ofBijective T ⟨hinj,hsurj⟩,ht,fun f g => ?_⟩
  erw [traceFinsumPairing_eq_sum _ _ (fun x => (hv f x).2) (fun x => (hv g x).2)]
  push_cast; exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (ht f i) (ht g i)

namespace PauliCoordinates

theorem edgeCoordinates {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k)
    [Fintype (Fin 3 × PositiveEdge L n k j)] : ∃ Ψ : edgeFormSpace L n k j ≃ₗ[ℝ] (Fin 3 × PositiveEdge L n k j → ℝ),
    (∀ (f : edgeFormSpace L n k j) i, toPauliCoeffs (restrictToPositiveEdges f.val) i = (Ψ f i : ℂ)) ∧
    ∀ f g : edgeFormSpace L n k j, edgeFormPairing f.val g.val = ((∑ i, Ψ f i * Ψ g i : ℝ) : ℂ) := by
  refine pauliAt (edgeFormSpace L n k j) (fun e : PositiveEdge L n k j => e.val) (fun f x => f.2.1 x.val x.2)
    (fun f g h => Subtype.ext (SharedProofs.eq_of_eq_on_positive f.2.2 g.2.2 fun b hb => h ⟨b,hb⟩)) (@fun u hu => ?_)
  classical
  let v (b : Edge L n k j) := if hb : b.IsPositivelyOriented then u ⟨b,hb⟩ else 0
  refine ⟨⟨extendOddly v,extendOddly_edgeForm (RealLinearMaps.orientationThroughTop hL hn j hj) (@fun b hb => ?_)⟩,?_⟩
  · simpa only [v,dif_pos hb] using! hu ⟨b,hb⟩
  · intro x; change extendOddly v x.val = _; simp only [extendOddly,if_pos x.2,v,dif_pos x.2]

theorem vertexCoordinates (L n k j : ℕ) [Fintype (Fin 3 × Vertex L n k j)] : ∃ Γ : vertexFunctionSpace L n k j ≃ₗ[ℝ]
    (Fin 3 × Vertex L n k j → ℝ), (∀ (u : vertexFunctionSpace L n k j) i, toPauliCoeffs u.val i = (Γ u i : ℂ)) ∧
    ∀ u v : vertexFunctionSpace L n k j, traceFinsumPairing u.val v.val =
    ((∑ i, Γ u i * Γ v i : ℝ) : ℂ) := pauliAt (vertexFunctionSpace L n k j) id (fun f x => f.2 x trivial)
    (fun f g h => Subtype.ext (funext h)) (fun u hu => ⟨⟨u,fun x _ => hu x⟩,fun _ => rfl⟩)

theorem nonempty_pauliCoordinates (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    [Fintype (Fin 3 × PositiveEdge L n k 0)] [∀ i : Fin k, Fintype (Fin 3 × PositiveEdge L n k (i + 1))]
    [Fintype (Fin 3 × PositiveEdge L n k k)] [Fintype (Fin 3 × Vertex L n k 0)]
    [Fintype (Fin 3 × Vertex L n k k)] : Nonempty (PauliCoordinates L n k) := by
  obtain ⟨Γ₀, d₀, q₀⟩ := vertexCoordinates L n k 0
  obtain ⟨Γk, dk, qk⟩ := vertexCoordinates L n k k
  obtain ⟨Ψ₀, c₀, p₀⟩ := edgeCoordinates hL hn (Nat.zero_le k)
  obtain ⟨Ψk, ck, pk⟩ := edgeCoordinates hL hn (le_refl k)
  choose Ψ c p using fun i : Fin k => edgeCoordinates hL hn (show i.val + 1 ≤ k from i.2)
  let uncurry := (LinearEquiv.piCurry ℝ (fun (i : Fin k) (_ : Fin 3 × PositiveEdge L n k (i + 1)) => ℝ)).symm
  let forms := (Ψ₀.prodCongr ((LinearEquiv.piCongrRight Ψ).trans uncurry)).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  let ghosts := (Γ₀.prodCongr Γk).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  refine ⟨⟨forms, Ψk, ghosts, fun ξ ι => c₀ ξ.1 ι, fun ξ i ι => c i (ξ.2 i) ι,
    ck, fun g ι => d₀ g.1 ι, fun g ι => dk g.2 ι, fun g h => ?_, fun g h => ?_, fun ξ ξ' => ?_, fun μ μ' => ?_⟩⟩
  · exact congrArg Complex.re (q₀ g.1 h.1)
  · exact congrArg Complex.re (qk g.2 h.2)
  · unfold levelPairing formValues; rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [p₀, p, Complex.ofReal_re]; rfl
  · rw [pk, Complex.ofReal_re]

/-- Pull back the Euclidean inner product in the same way for a single edge
space or for a whole chain. -/
theorem euclidean {V I : Type} [AddCommGroup V] [Module ℝ V] [Fintype I]
    (Ψ : V ≃ₗ[ℝ] (I → ℝ)) (B : V → V → ℝ) (hB : ∀ f g, B f g = Ψ f ⬝ᵥ Ψ g) :
    FiniteDimensional ℝ V ∧ ∃ c : InnerProductSpace.Core ℝ V, ∀ f g, c.inner f g = B f g := by
  let e := Ψ.trans (WithLp.linearEquiv 2 ℝ _).symm
  letI := NormedAddCommGroup.induced _ _ e e.injective
  letI := InnerProductSpace.induced (𝕜 := ℝ) e
  refine ⟨Module.Finite.equiv Ψ.symm, InnerProductSpace.toCore, fun f g => ?_⟩
  rw [hB]; exact dotProduct_comm (Ψ g) (Ψ f)

theorem levelFormsEuclidean_of
    (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) : LevelFormsEuclidean L n k := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  obtain ⟨P⟩ := nonempty_pauliCoordinates (k := k) hL hn
  exact euclidean P.formCoords (fun f g => levelPairing (formValues f) (formValues g)) P.formCoords_pairing

theorem edgeFormsEuclideanAt {j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (hj : j ≤ k) :
    EdgeFormsEuclidean L n k j := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let _ := Fintype.ofFinite (PositiveEdge L n k j)
  obtain ⟨Ψ, _, hp⟩ := edgeCoordinates hL hn hj
  refine euclidean Ψ (fun f g => (edgeFormPairing f.val g.val).re) fun f g => ?_
  rw [hp, Complex.ofReal_re] <;> rfl

theorem edgeFormsEuclidean_of (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) :
    EdgeFormsEuclidean L n k k := edgeFormsEuclideanAt hL hn le_rfl
end PauliCoordinates

namespace Quiet
open Matrix PauliCoordinates
open scoped Classical

/-- In real Pauli coordinates the transpose for the complex trace pairing is
the ordinary matrix transpose. -/
private theorem transpose_pair (S S' : PairedFunctionSpace) {I J : Type} [Fintype I] [Fintype J]
    (P : S.realSubmodule ≃ₗ[ℝ] (I → ℝ)) (Q : S'.realSubmodule ≃ₗ[ℝ] (J → ℝ))
    (p : ∀ u v : S.realSubmodule, S.pair u v = ((P u ⬝ᵥ P v : ℝ) : ℂ))
    (q : ∀ u v : S'.realSubmodule, S'.pair u v = ((Q u ⬝ᵥ Q v : ℝ) : ℂ)) (T : S.realSubmodule →ₗ[ℝ] S'.realSubmodule) :
    PairedFunctionSpace.IsRealTransposeMap T (PairedFunctionSpace.realTransposeMap T) := by
  refine Classical.epsilon_spec (p := PairedFunctionSpace.IsRealTransposeMap T) ?_
  let M := LinearMap.toMatrix' (Q.toLinearMap ∘ₗ T ∘ₗ P.symm.toLinearMap)
  refine ⟨P.symm.toLinearMap ∘ₗ Mᵀ.mulVecLin ∘ₗ Q.toLinearMap,fun v u => ?_⟩
  have h : Q (T u) = M *ᵥ P u := by
    unfold M; rw [LinearMap.toMatrix'_mulVec]; simp
  rw [p,q,h]; change ((P (P.symm (Mᵀ *ᵥ Q v)) ⬝ᵥ P u : ℝ) : ℂ) = _
  rw [LinearEquiv.apply_symm_apply,mulVec_transpose,dotProduct_mulVec]

theorem vertex_eq_of_pairings {j : ℕ} [Finite (Vertex L n k j)] {u v : vertexFunctionSpace L n k j}
    (h : ∀ f : vertexFunctionSpace L n k j, traceFinsumPairing u.val f.val = traceFinsumPairing v.val f.val) :
    u = v := by
  letI := Fintype.ofFinite (Vertex L n k j)
  obtain ⟨P,_,p⟩ := vertexCoordinates L n k j; apply P.injective; funext i
  have e := h (P.symm (Pi.single i 1)); rw [p,p,LinearEquiv.apply_symm_apply] at e
  have e' : P u ⬝ᵥ Pi.single i 1 = P v ⬝ᵥ Pi.single i 1 := Complex.ofReal_injective e
  simpa only [dotProduct_single_one] using e'

theorem average_pair [Finite (Vertex L n k 0)] [Finite (Vertex L n k k)] (X : ChainPoint L n k)
    (v : vertexFunctionSpace L n k k) (u : vertexFunctionSpace L n k 0) : traceFinsumPairing
    (composedTranspose X v).val u.val = traceFinsumPairing v.val (composedCubeAverageLinear X u).val := by
  letI := Fintype.ofFinite (Vertex L n k 0)
  letI := Fintype.ofFinite (Vertex L n k k)
  obtain ⟨P,_,p⟩ := vertexCoordinates L n k 0
  obtain ⟨Q,_,q⟩ := vertexCoordinates L n k k
  exact transpose_pair (pairedFunctions (Vertex L n k 0)) (pairedFunctions (Vertex L n k k))
    P Q p q (composedCubeAverageLinear X) v u

theorem adjoint_pair_local (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (V : Edge L n k 0 →
    ComplexMatrix2) (b : edgeFormSpace L n k 0) (z : vertexFunctionSpace L n k 0) : traceFinsumPairing
    (covDiffRealTranspose L n k V b).val z.val = edgeFormPairing b.val (covDiffLinear L n k V z).val := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  letI := Fintype.ofFinite (Vertex L n k 0)
  letI := Fintype.ofFinite (PositiveEdge L n k 0)
  obtain ⟨P,_,p⟩ := vertexCoordinates L n k 0
  obtain ⟨Q,_,q⟩ := edgeCoordinates hL hn (Nat.zero_le k)
  exact transpose_pair (pairedFunctions (Vertex L n k 0)) (edgePairedSpace L n k 0) P Q p q (covDiffLinear L n k V) b z
end Quiet
end YangMills.Construction.RunningCouplingSlope
