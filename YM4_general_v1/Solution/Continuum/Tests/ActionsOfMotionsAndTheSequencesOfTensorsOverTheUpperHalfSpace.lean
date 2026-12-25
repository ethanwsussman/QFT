import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Moments.Correlations.FactsOfAReflectionProof  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.SchwingerFunctions  variable {n : ℕ}
def restrictTuple {F : Type*} (X : Fin n → F) (J : Finset (Fin n)) : Fin J.card → F := fun k => X (J.orderEmbOfFin rfl k)
end YangMills.Construction.SchwingerFunctions  namespace YangMills.Construction.TestSpaces  variable {n : ℕ}
abbrev SepTupleOfCard (n : ℕ) : Type := disjointSupportTuples (Set.univ : Set (Fin 4 → ℝ)) n
abbrev SepTuple : Type := Σ n, SepTupleOfCard n
def sepTupleNil : SepTuple := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
theorem sepTuple_ext {m m' : ℕ} (Y : SepTupleOfCard m) (Y' : SepTupleOfCard m') (hm : m = m') (hY : ∀ k, Y.1 k = Y'.1 (Fin.cast hm k)) : (⟨m, Y⟩ : SepTuple) = ⟨m', Y'⟩ := by subst hm; exact congrArg _ (Subtype.ext (funext hY))
def sepRestrict (f : SepTupleOfCard n) (J : Finset (Fin n)) : SepTupleOfCard J.card := ⟨SchwingerFunctions.restrictTuple f.1 J, fun _ => f.2.1 _, fun _ _ h => f.2.2 fun e => h ((J.orderEmbOfFin rfl).injective e)⟩
theorem sepRestrict_empty (f : SepTupleOfCard n) : (⟨_, sepRestrict f ∅⟩ : SepTuple) = sepTupleNil := sepTuple_ext _ _ rfl fun k => k.elim0
theorem sepRestrict_univ (f : SepTupleOfCard n) : (⟨_, sepRestrict f Finset.univ⟩ : SepTuple) = ⟨n, f⟩ := sepTuple_ext _ _ (by simp) fun k => by have hk : (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl k = Fin.cast (by simp) k := (congrFun (Finset.orderEmbOfFin_unique (s := Finset.univ) rfl (f := Fin.cast (by simp)) (fun _ => Finset.mem_univ _) fun _ _ h => h) k).symm; simp only [sepRestrict, SchwingerFunctions.restrictTuple, hk]
def IsMultilinearOnSep (Φ : SepTupleOfCard n → ℝ) : Prop := ∀ (i : Fin n) (a a' : ℝ) (f f' f'' : SepTupleOfCard n), (∀ j, j ≠ i → f.1 j = f'.1 j) → f''.1 i = a • f.1 i + a' • f'.1 i → (∀ j, j ≠ i → f''.1 j = f.1 j) → Φ f'' = a * Φ f + a' * Φ f'
def IsSepFunctional (σ : SepTuple → ℝ) : Prop := σ sepTupleNil = 1 ∧ ∀ n, 1 ≤ n → IsMultilinearOnSep fun f : SepTupleOfCard n => σ ⟨n, f⟩
theorem partitions_fin_one : ClusterExpansion.SymGraph.partitions (Fin 1) = {{Finset.univ}} := by have huniv : ∀ B : Finset (Fin 1), B.Nonempty → B = Finset.univ := fun B ⟨e, he⟩ => Finset.eq_univ_of_forall fun k => Subsingleton.elim e k ▸ he; ext P; simp only [ClusterExpansion.SymGraph.partitions, ClusterExpansion.SymGraph.IsPartition, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨(by rintro ⟨hne, -, hU⟩; have h0 := Finset.mem_univ (0 : Fin 1); rw [← hU] at h0; obtain ⟨B, hB, -⟩ : ∃ B ∈ P, (0 : Fin 1) ∈ B := (by simpa using h0); exact Finset.eq_singleton_iff_unique_mem.2 ⟨(show Finset.univ ∈ P from huniv B (hne B hB) ▸ hB), fun K hK => huniv K (hne K hK)⟩), (by rintro rfl; simp)⟩
def cumulant (σ : SepTuple → ℝ) (f : SepTupleOfCard n) : ℝ := ∑ P ∈ ClusterExpansion.SymGraph.partitions (Fin n), (-1 : ℝ) ^ (P.card - 1) * ((P.card - 1).factorial : ℝ) * ∏ B ∈ P, σ ⟨B.card, sepRestrict f B⟩
/-- The weak limit supplies the centred moments themselves. Read each cumulant directly from these values. -/
structure CentredMoments where
  moments : SepTuple → ℝ
  normalized : moments sepTupleNil = 1
  single : ∀ X : SepTupleOfCard 1, moments ⟨1,X⟩ = 0
instance : CoeFun CentredMoments (fun _ => (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ) := ⟨fun S _ _ X => cumulant S.moments X⟩
def mixtureMoments (S : CentredMoments) := S.moments
theorem mixtureMoments_nil (S : CentredMoments) : mixtureMoments S sepTupleNil = 1 := S.normalized
theorem mixtureMoments_single (S : CentredMoments) (f : SepTupleOfCard 1) : mixtureMoments S ⟨1,f⟩ = 0 := S.single f
theorem cumulant_single (σ : SepTuple → ℝ) (f : SepTupleOfCard 1) : cumulant σ f = σ ⟨1, f⟩ := by simp only [cumulant, partitions_fin_one, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.prod_singleton]; rw [sepRestrict_univ]
def IsCLinearOnFlat (T : flatSchwartzSet n → ℂ) : Prop := ∀ (a b : ℂ) (φ ψ χ : flatSchwartzSet n), χ.1 = a • φ.1 + b • ψ.1 → T χ = a * T φ + b * T ψ
def IsWeightedBounded (T : flatSchwartzSet n → ℂ) : Prop := ∃ (k : ℕ) (c : ℝ), 0 < k ∧ 0 ≤ c ∧ ∀ φ : flatSchwartzSet n, ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * weightedSeminorm k φ.1
def tensorProdComplex (f : Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ := fun x => (tensorProd f x : ℝ)
def IsSchwingerFamily (σ : SepTuple → ℝ) (T : (n : ℕ) → flatSchwartzSet n → ℂ) : Prop := (∀ n, 1 ≤ n → IsCLinearOnFlat (T n) ∧ IsWeightedBounded (T n) ∧ ∀ f : SepTupleOfCard n, HasSmoothComponents Set.univ f.1 → ∀ h : tensorProdComplex f.1 ∈ flatSchwartzSet n, T n ⟨_, h⟩ = σ ⟨n, f⟩) ∧ ∀ φ : flatSchwartzSet 0, T 0 φ = φ.1 fun i => i.elim0
def GrowthBound (k : ℕ) (c C ϰ : ℝ) (σ : SepTuple → ℝ) : Prop := 0 < k ∧ 0 ≤ c ∧ 0 ≤ C ∧ 0 ≤ ϰ ∧ ∃ T, IsSchwingerFamily σ T ∧ ∀ n, 1 ≤ n → ∀ φ : flatSchwartzSet n, ENNReal.ofReal ‖T n φ‖ ≤ ENNReal.ofReal (c * C ^ n * (n.factorial : ℝ) ^ ϰ) * weightedSeminorm (k * n) φ.1
end YangMills.Construction.TestSpaces  end  section  open MeasureTheory Set  open scoped ENNReal ComplexConjugate  namespace YangMills.Construction.RotationNotation
noncomputable abbrev Point4 : Type := Fin 4 → ℝ
noncomputable abbrev STuple : Type := TestSpaces.SepTuple
end YangMills.Construction.RotationNotation  end  namespace YangMills.Construction  open Motions TestSpaces RotationNotation  namespace UpperHalfTensors
theorem contDiff_invFun (r : RigidMotion) {m : WithTop ℕ∞} : ContDiff ℝ m r.invFun := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin r.mat⁻¹)).contDiff.comp (contDiff_id.sub contDiff_const)
noncomputable def rigidHomeomorph (r : RigidMotion) : Point4 ≃ₜ Point4 where
  toFun := r.toFun
  invFun := r.invFun
  left_inv := r.invFun_toFun
  right_inv := r.toFun_invFun
  continuous_toFun := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin r.mat)).continuous.add continuous_const
  continuous_invFun := (contDiff_invFun r (m := 1)).continuous
theorem tsupport_actOnPointFun (r : RigidMotion) (g : Point4 → ℝ) : tsupport (actOnPointFun r g) = (rigidHomeomorph r).symm ⁻¹' tsupport g := tsupport_comp_eq_preimage g (rigidHomeomorph r).symm
theorem actOnTuple_mem_disjointSupportTuples (r : RigidMotion) {k : ℕ} {Φ : Fin k → Point4 → ℝ} (hΦ : Φ ∈ disjointSupportTuples (Set.univ : Set Point4) k) : actOnTuple r Φ ∈ disjointSupportTuples (Set.univ : Set Point4) k := by exact ⟨fun i => ⟨(hΦ.1 i).1.comp (contDiff_invFun r), ((hΦ.1 i).2.1.comp_homeomorph (rigidHomeomorph r).symm), Set.subset_univ _⟩, fun i j hij => (by simp only [actOnTuple, tsupport_actOnPointFun]; exact (hΦ.2 hij).preimage _)⟩
noncomputable def actOnSTuple (r : RigidMotion) (X : STuple) : STuple := ⟨X.1, actOnTuple r X.2.1, actOnTuple_mem_disjointSupportTuples r X.2.2⟩
