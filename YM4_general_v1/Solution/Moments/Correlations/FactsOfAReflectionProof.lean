import Solution.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts  import Solution.Lattice.LogMomentGeneratingFunction  import Solution.Polymers.LowOrderPartitionSums  import Solution.Response.Correlations.CyclicFormulaOfTheLaw  set_option autoImplicit false
namespace YangMills.Construction.TorusBound
noncomputable def logPos (t : ℝ) : ℝ := max (Real.log t) 0
end YangMills.Construction.TorusBound  noncomputable section  namespace YangMills.Construction.SystemOfAdmissibleConstants  open YangMills.Construction.TestFunctions
def scaledIntLattice (ε : ℝ) : Set (Fin 4 → ℝ) := {α | ∀ μ, ∃ k : ℤ, α μ = ε * k}
def hatFunction (ε : ℝ) (α x : Fin 4 → ℝ) : ℝ := ∏ μ, max 0 (1 - |x μ - α μ| / ε)
def hatPartitionOfUnity_prop : Prop := ∀ ε : ℝ, 0 < ε → (∀ x, ∑ᶠ α : scaledIntLattice ε, hatFunction ε α x = 1) ∧ (∀ α x, hatFunction ε α x ≠ 0 → ∀ μ, |x μ - α μ| < ε) ∧ (∀ (M : ℝ), 1 ≤ M → 2 * ε ≤ 1 → ∀ f : (Fin 4 → ℝ) → ℝ, IsBoundedFun f → IsLipschitzFor euclidDistR4 f → ∀ α, IsLipschitzFor euclidDistR4 (fun x => hatFunction ε α x * f x) ∧ max (uniformNorm fun x => hatFunction ε α x * f x) (2 * ε * lipConstR4 fun x => hatFunction ε α x * f x) ≤ 5 * sharpNormR4 M f) ∧ (∀ (R : ℝ), 0 < R → ∀ f : (Fin 4 → ℝ) → ℝ, (∃ y, tsupport f ⊆ closedBallR4 y R) → {α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.Finite ∧ ({α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.ncard : ℝ) ≤ (2 * R / ε + 3) ^ 4)
end YangMills.Construction.SystemOfAdmissibleConstants  namespace YangMills.Construction.ConfigSpace  variable {n : ℕ}
def lastCoord (u : Fin 4 → ℝ) : ℝ := u 3
def argTime (x : Config n) (i : Fin n) : ℝ := lastCoord (x i)
def distinctArgs (n : ℕ) : Set (Config n) := TestFunctions.injectiveTuples (Fin 4 → ℝ) n
theorem compl_distinctArgs : (distinctArgs n)ᶜ = diagonalSet n := by ext x; simp only [distinctArgs, TestFunctions.injectiveTuples, Set.mem_compl_iff, Set.mem_ofPred_eq, diagonalSet, Set.mem_iUnion, exists_prop]; exact ⟨fun hx => (by simp only [Function.Injective, not_forall] at hx; obtain ⟨i, j, e, hij⟩ := hx; exact (lt_or_gt_of_ne hij).elim (fun h => ⟨i, j, h, e⟩) (fun h => ⟨j, i, h, e.symm⟩)), (by rintro ⟨i, j, h, e⟩ hx; exact h.ne (hx e))⟩
def posTimeSet (n : ℕ) : Set (Config n) := {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, argTime x i > 0}
def negTimeSet (n : ℕ) : Set (Config n) := {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, -argTime x i > 0}
def zeroTimeHyperplane : Set (Fin 4 → ℝ) := {v | lastCoord v = 0}
theorem euclidNorm_sq_eq_sum_sq (x : Config n) : euclidNorm x ^ 2 = ∑ i, TorusMetric.euclidNormVec (x i) ^ 2 := by unfold euclidNorm TorusMetric.euclidNormVec; rw [Real.sq_sqrt (by positivity)]; exact Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (by positivity)).symm
end YangMills.Construction.ConfigSpace  namespace YangMills.Construction.TestSpaces  open scoped ContDiff ENNReal
abbrev PointTuple (n : ℕ) : Type := Fin n → Fin 4 → ℝ
variable {n : ℕ}
def tupleNorm (x : PointTuple n) : ℝ := Real.sqrt (∑ i, ∑ μ, x i μ ^ 2)
theorem tupleNorm_sq (x : PointTuple n) : tupleNorm x ^ 2 = ∑ i, TorusMetric.euclidNormVec (x i) ^ 2 := by apply ConfigSpace.euclidNorm_sq_eq_sum_sq
def timeCoord (x : PointTuple n) (i : Fin n) : ℝ := x i 3
def timeReflect (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![u 0, u 1, u 2, -u 3]
def timeReflectTuple (x : PointTuple n) : PointTuple n := fun i => timeReflect (x i)
abbrev MultiIdx4 (n : ℕ) : Type := Fin n → Fin 4 → ℕ
def idxOrder (α : MultiIdx4 n) : ℕ := ∑ i, ∑ μ, α i μ
section Derivatives  variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def coordDeriv (i : Fin n) (μ : Fin 4) (g : PointTuple n → F) : PointTuple n → F := fun x => lineDeriv ℝ g x (Pi.single i (Pi.single μ 1))
def multiDeriv (α : MultiIdx4 n) (g : PointTuple n → F) : PointTuple n → F := (List.finRange n).foldr (fun i h => (List.finRange 4).foldr (fun μ h' => (coordDeriv i μ)^[α i μ] h') h) g
def derivSupNorm (p : ℕ) (φ : PointTuple n → F) : ℝ≥0∞ := ⨆ (x : PointTuple n) (α : MultiIdx4 n) (_ : idxOrder α ≤ p), ENNReal.ofReal ‖multiDeriv α φ x‖
def weightedSeminorm (k : ℕ) (φ : PointTuple n → F) : ℝ≥0∞ := ⨆ (x : PointTuple n) (α : MultiIdx4 n) (_ : idxOrder α ≤ k), ENNReal.ofReal ((1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) * ‖multiDeriv α φ x‖)
end Derivatives  section CompactSupport  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def smoothCompactSupp (U : Set E) : Set (E → F) := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
def c1CompactSupp (U : Set E) : Set (E → F) := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
end CompactSupport
def schwartzSet (n : ℕ) : Set (PointTuple n → ℂ) := {φ | ContDiff ℝ ∞ φ ∧ ∀ k : ℕ, 0 < k → weightedSeminorm k φ < ⊤}
def diagonalLocus (n : ℕ) : Set (PointTuple n) := (TestFunctions.injectiveTuples (Fin 4 → ℝ) n)ᶜ
theorem mem_diagonalLocus_iff (x : PointTuple n) : x ∈ diagonalLocus n ↔ ∃ i i', i < i' ∧ x i = x i' := by change x ∈ (ConfigSpace.distinctArgs n)ᶜ ↔ _; rw [ConfigSpace.compl_distinctArgs]; simp only [ConfigSpace.diagonalSet, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
def flatSchwartzSet (n : ℕ) : Set (PointTuple n → ℂ) := {φ | φ ∈ schwartzSet n ∧ ∀ (α : MultiIdx4 n), ∀ x ∈ diagonalLocus n, multiDeriv α φ x = 0}
def disjointSupportTuples (O : Set (Fin 4 → ℝ)) (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) := {f | (∀ i, f i ∈ c1CompactSupp O) ∧ Pairwise fun i i' => Disjoint (tsupport (f i)) (tsupport (f i'))}
def HasSmoothComponents (O : Set (Fin 4 → ℝ)) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Prop := ∀ i, f i ∈ smoothCompactSupp O
def tensorProd {R : Type*} [CommMonoid R] (f : Fin n → (Fin 4 → ℝ) → R) : PointTuple n → R := fun x => ∏ i, f i (x i)
end YangMills.Construction.TestSpaces  namespace YangMills.Construction.TestSpaces  open scoped ContDiff
def upperHalfSpace : Set (Fin 4 → ℝ) := {u | u 3 > 0}
def distinctLocus (n : ℕ) : Set (PointTuple n) := TestFunctions.injectiveTuples (Fin 4 → ℝ) n
def positiveTimeLocus (n : ℕ) : Set (PointTuple n) := {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, timeCoord x i > 0}
def negativeTimeLocus (n : ℕ) : Set (PointTuple n) := {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, -timeCoord x i > 0}
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def VanishesToInfiniteOrderAt (f : PointTuple n → F) (x : PointTuple n) : Prop := ContDiff ℝ ∞ f ∧ f x = 0 ∧ ∀ α : MultiIdx4 n, multiDeriv α f x = 0
def VanishesToInfiniteOrderOff (f : PointTuple n → F) (U : Set (PointTuple n)) : Prop := ContDiff ℝ ∞ f ∧ IsOpen U ∧ ∀ x ∈ Uᶜ, VanishesToInfiniteOrderAt f x
end YangMills.Construction.TestSpaces  namespace YangMills.Construction.SmoothSepR4  open Set YangMills.Construction.TestSpaces  open scoped ENNReal  variable {n : ℕ}
abbrev sepR4 (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) := disjointSupportTuples univ n
def smoothSepR4 (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) := {f | f ∈ sepR4 n ∧ HasSmoothComponents univ f}
def sepDist (f : Fin n → (Fin 4 → ℝ) → ℝ) : ℝ≥0∞ := ⨅ i, ⨅ i', ⨅ _ : i ≠ i', TestFunctions.setDistR4 (tsupport (f i)) (tsupport (f i'))
def SupportedInBalls (R : ℝ) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Prop := ∀ i, ∃ y, tsupport (f i) ⊆ TestFunctions.closedBallR4 y R
end YangMills.Construction.SmoothSepR4  end  section  open scoped ContDiff ENNReal  namespace YangMills.Construction.ConfigSpace  variable {n : ℕ}
theorem isOpen_distinctArgs : IsOpen (distinctArgs n) := by
  rw [← isClosed_compl_iff, compl_distinctArgs, diagonalSet]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)
theorem isOpen_posTimeSet : IsOpen (posTimeSet n) := by rw [posTimeSet, Set.ofPred_and, Set.ofPred_forall]; exact isOpen_distinctArgs.inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply (3 : Fin 4)).comp (continuous_apply i)))
theorem isOpen_negTimeSet : IsOpen (negTimeSet n) := by rw [negTimeSet, Set.ofPred_and, Set.ofPred_forall]; refine isOpen_distinctArgs.inter (isOpen_iInter_of_finite fun i => ?_); exact isOpen_lt continuous_const (show Continuous fun x : Config n => argTime x i from (continuous_apply (3 : Fin 4)).comp (continuous_apply i)).neg
end YangMills.Construction.ConfigSpace  end  noncomputable section  namespace YangMills.Construction.ConfigSpace
def shiftAct (w : Fin 4 → ℝ) {n : ℕ} (φ : Config n → ℂ) : Config n → ℂ := fun x => φ fun i => x i - w
def flatOffPosTimeAt (n : ℕ) : Set (Config n → ℂ) := {φ | φ ∈ TestSpaces.schwartzSet n ∧ TestSpaces.VanishesToInfiniteOrderOff φ (TestSpaces.positiveTimeLocus n)}
end YangMills.Construction.ConfigSpace  section  open scoped ENNReal  open MeasureTheory  namespace YangMills.Construction.TestSpaces  variable {n q q' : ℕ}
def leftPart (z : PointTuple (q + q')) : PointTuple q := fun i => z (Fin.castAdd q' i)
def rightPart (z : PointTuple (q + q')) : PointTuple q' := fun j => z (Fin.natAdd q j)
def tensorFun (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ) : PointTuple (q + q') → ℂ := fun z => φ (leftPart z) * ψ (rightPart z)
def scalarTensorLeft (c : ℂ) (ψ : PointTuple q' → ℂ) : PointTuple q' → ℂ := fun y => c * ψ y
theorem tupleNorm_of_fin_zero (e : PointTuple 0) : tupleNorm e = 0 := by simp [tupleNorm]
def weightIntegral (k : ℕ) : ℝ≥0∞ := ∫⁻ u : Fin 4 → ℝ, ENNReal.ofReal ((1 + TorusMetric.euclidNormVec u ^ 2) ^ (-(k : ℝ) / 2))
end YangMills.Construction.TestSpaces  namespace YangMills.Construction.TestSpaces  namespace Elementary  variable {n : ℕ}
theorem weightedTerm_le_seminorm (k : ℕ) (φ : PointTuple n → ℂ) (x : PointTuple n) (α : MultiIdx4 n) (hα : idxOrder α ≤ k) : ENNReal.ofReal ((1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) * ‖multiDeriv α φ x‖) ≤ weightedSeminorm k φ := le_iSup_of_le x (le_iSup_of_le α (le_iSup_of_le hα le_rfl))
def linComb (a : ℂ) (φ : PointTuple n → ℂ) (b : ℂ) (ψ : PointTuple n → ℂ) : PointTuple n → ℂ := fun x => a * φ x + b * ψ x
def setPower (O : Set (Fin 4 → ℝ)) : Set (PointTuple n) := Set.pi Set.univ fun _ => O
def tensorProdComplex (f : Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ := fun x => ((tensorProd f x : ℝ) : ℂ)
theorem disjoint_append {A B : Type*} (s : A → Set B) {m : ℕ} {f : Fin n → A} {g : Fin m → A} (hf : Pairwise fun i j => Disjoint (s (f i)) (s (f j))) (hg : Pairwise fun i j => Disjoint (s (g i)) (s (g j))) (hd : ∀ i j, Disjoint (s (f i)) (s (g j))) : Pairwise fun i j => Disjoint (s (Fin.append f g i)) (s (Fin.append f g j)) := fun i j hij => by
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.append_left, Fin.append_right]
  · { exact hf fun h => hij (congrArg _ h) }; · { exact hd _ _ }; · { exact (hd _ _).symm }; · { exact hg fun h => hij (congrArg _ h) }
end Elementary  open MeasureTheory Set  namespace TestSpaceFacts
def TensorProductBound : Prop := ∀ q q' k : ℕ, ∀ (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ), weightedSeminorm k (tensorFun φ ψ) ≤ weightedSeminorm k φ * weightedSeminorm k ψ
def FlatTensorProduct : Prop := ∀ q q' : ℕ, ∀ φ ∈ schwartzSet q, ∀ ψ ∈ schwartzSet q', VanishesToInfiniteOrderOff φ (negativeTimeLocus q) → VanishesToInfiniteOrderOff ψ (positiveTimeLocus q') → tensorFun φ ψ ∈ flatSchwartzSet (q + q')
def SingleIntegralBound : Prop := ∀ k : ℕ, 4 < k → ∀ φ : flatSchwartzSet 1, Integrable (fun u : Fin 4 → ℝ => φ.1 (fun _ => u)) ∧ ‖∫ u : Fin 4 → ℝ, φ.1 (fun _ => u)‖ ≤ (weightIntegral k).toReal * (weightedSeminorm k φ.1).toReal
def tensorCombination {n m : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ := fun x => ∑ ι, c ι * ((tensorProd (f ι) x : ℝ) : ℂ)
def IsNearTensorCombination {n : ℕ} (O : Set (Fin 4 → ℝ)) (k : ℕ) (φ : PointTuple n → ℂ) (ε : ℝ) {m : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) : Prop := (∀ ι, f ι ∈ disjointSupportTuples O n ∧ HasSmoothComponents O (f ι)) ∧ weightedSeminorm k (φ - tensorCombination c f) ≤ ENNReal.ofReal ε
def TensorDenseAt {n : ℕ} (V : Set (PointTuple n)) (O : Set (Fin 4 → ℝ)) (k : ℕ) : Prop := ∀ φ ∈ schwartzSet n, VanishesToInfiniteOrderOff φ V → ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ), IsNearTensorCombination O k φ ε c f
def TensorDensity : Prop := ∀ n k : ℕ, 0 < n → 0 < k → TensorDenseAt (distinctLocus n) univ k ∧ TensorDenseAt (positiveTimeLocus n) upperHalfSpace k
def Statement : Prop := TensorProductBound ∧ FlatTensorProduct ∧ SingleIntegralBound ∧ TensorDensity
end TestSpaceFacts
def ApproxByTensorSums {n : ℕ} (V : Set (PointTuple n)) (O : Set (Fin 4 → ℝ)) (k : ℕ) : Prop := ∀ φ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)), ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ), TestSpaceFacts.IsNearTensorCombination O k φ ε c f
end YangMills.Construction.TestSpaces  end  end  section  open scoped ComplexConjugate  noncomputable section  namespace YangMills.Construction.Motions
structure RigidMotion where
  mat : Matrix (Fin 4) (Fin 4) ℝ
  mat_mem : mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ
  shift : Fin 4 → ℝ
namespace RigidMotion
def toFun (r : RigidMotion) (u : Fin 4 → ℝ) : Fin 4 → ℝ := r.mat.mulVec u + r.shift
def invFun (r : RigidMotion) (u : Fin 4 → ℝ) : Fin 4 → ℝ := r.mat⁻¹.mulVec (u - r.shift)
theorem mat_mul_transpose (r : RigidMotion) : r.mat * r.mat.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 r.mat_mem
theorem mat_inv_eq_transpose (r : RigidMotion) : r.mat⁻¹ = r.mat.transpose := Matrix.inv_eq_right_inv r.mat_mul_transpose
theorem invFun_toFun (r : RigidMotion) (u : Fin 4 → ℝ) : r.invFun (r.toFun u) = u := by simp [invFun, toFun, Matrix.mulVec_mulVec, r.mat_inv_eq_transpose, mul_eq_one_comm.1 r.mat_mul_transpose]
theorem toFun_invFun (r : RigidMotion) (u : Fin 4 → ℝ) : r.toFun (r.invFun u) = u := by simp [invFun, toFun, Matrix.mulVec_mulVec, r.mat_inv_eq_transpose, r.mat_mul_transpose]
def timeReflection : RigidMotion where
  mat := Matrix.diagonal ![1, 1, 1, -1]
  mat_mem := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> simp
  shift := 0
theorem timeReflection_toFun : timeReflection.toFun = TestSpaces.timeReflect := funext fun u => funext fun i => by fin_cases i <;> simp [toFun, timeReflection, TestSpaces.timeReflect, Matrix.mulVec_diagonal]
theorem timeReflection_invFun : timeReflection.invFun = TestSpaces.timeReflect := by rw [← timeReflection_toFun]; funext u; rw [invFun, toFun, mat_inv_eq_transpose]; simp only [timeReflection, Matrix.diagonal_transpose, sub_zero, add_zero]
end RigidMotion  open RigidMotion  section Functions  variable {n : ℕ} {F : Type*}
def actOnFun (r : RigidMotion) (φ : TestSpaces.PointTuple n → F) : TestSpaces.PointTuple n → F := fun x => φ fun i => r.invFun (x i)
def permuteArgs (σ : Equiv.Perm (Fin n)) (φ : TestSpaces.PointTuple n → F) : TestSpaces.PointTuple n → F := fun x => φ fun i => x (σ i)
def reflectConj (φ : TestSpaces.PointTuple n → ℂ) : TestSpaces.PointTuple n → ℂ := fun x => conj (φ (TestSpaces.timeReflectTuple x))
end Functions  variable {F : Type*} {q q' : ℕ}
def actOnPointFun (r : RigidMotion) (f : (Fin 4 → ℝ) → F) : (Fin 4 → ℝ) → F := f ∘ r.invFun
def reflectFun (f : (Fin 4 → ℝ) → F) : (Fin 4 → ℝ) → F := actOnPointFun timeReflection f
theorem reflectFun_eq (f : (Fin 4 → ℝ) → F) : reflectFun f = f ∘ TestSpaces.timeReflect := by rw [reflectFun, actOnPointFun, timeReflection_invFun]
def actOnTuple (r : RigidMotion) (X : Fin q → (Fin 4 → ℝ) → F) : Fin q → (Fin 4 → ℝ) → F := fun i => actOnPointFun r (X i)
def reflectTuple (X : Fin q → (Fin 4 → ℝ) → F) : Fin q → (Fin 4 → ℝ) → F := fun i => reflectFun (X i)
def concatTuple (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F) : Fin (q + q') → (Fin 4 → ℝ) → F := Fin.append X Y
theorem concatTuple_castAdd (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F) (i : Fin q) : concatTuple X Y (Fin.castAdd q' i) = X i := Fin.append_left X Y i
theorem concatTuple_natAdd (X : Fin q → (Fin 4 → ℝ) → F) (Y : Fin q' → (Fin 4 → ℝ) → F) (i : Fin q') : concatTuple X Y (Fin.natAdd q i) = Y i := Fin.append_right X Y i
end YangMills.Construction.Motions  namespace YangMills.Construction.UpperHalfTensors
def translateMotion (a : Fin 4 → ℝ) : Motions.RigidMotion := ⟨1, one_mem _, a⟩
end YangMills.Construction.UpperHalfTensors  end  end  noncomputable section  section  open Filter Topology ComplexConjugate  open scoped ComplexConjugate  namespace YangMills.Construction.ConfigSpace
def zeroOfDegree (n : ℕ) : Config n → ℂ := 0
abbrev PosTimeSeq : Type := (q : ℕ) → flatOffPosTimeAt q
def PosTimeSeq.IsFinitelySupported (Φ : PosTimeSeq) : Prop := {q | (Φ q).1 ≠ zeroOfDegree q}.Finite
/-- A distribution in each degree, including degree zero on the empty configuration. -/ abbrev FlatSequence : Type := (n : ℕ) → TestSpaces.flatSchwartzSet n → ℂ
def IsEuclidInvariant (S : FlatSequence) : Prop := ∀ (m : ℕ) (φ : TestSpaces.flatSchwartzSet (m+1)) (r : Motions.RigidMotion), ∃ h, S (m+1) ⟨Motions.actOnFun r φ.1, h⟩ = S (m+1) φ
def IsPermSymmetric (S : FlatSequence) : Prop := ∀ (m : ℕ) (φ : TestSpaces.flatSchwartzSet (m+1)) (ς : Equiv.Perm (Fin (m+1))), ∃ h, S (m+1) ⟨Motions.permuteArgs ς φ.1, h⟩ = S (m+1) φ
open Classical in
def FlatSequence.evalAt (S : FlatSequence) {n : ℕ} (f : Config n → ℂ) : ℂ := if h : f ∈ TestSpaces.flatSchwartzSet n then S n ⟨f, h⟩ else 0
theorem FlatSequence.evalAt_of_mem (S : FlatSequence) {n : ℕ} {f : Config n → ℂ} (h : f ∈ TestSpaces.flatSchwartzSet n) : S.evalAt f = S n ⟨f, h⟩ := dif_pos h
def FlatSequence.reflectionPairing (S : FlatSequence) (φ ψ : (q : ℕ) → Config q → ℂ) : ℂ := ∑ᶠ p : ℕ × ℕ, S.evalAt (TestSpaces.tensorFun (Motions.reflectConj (φ p.1)) (ψ p.2))
def IsOSPositive (S : FlatSequence) : Prop := ∀ Φ : PosTimeSeq, PosTimeSeq.IsFinitelySupported Φ → (S.reflectionPairing (fun q => (Φ q).1) fun q => (Φ q).1).im = 0 ∧ 0 ≤ (S.reflectionPairing (fun q => (Φ q).1) fun q => (Φ q).1).re
def HasClusterProperty (S : FlatSequence) : Prop := ∀ Φ Ψ : PosTimeSeq, PosTimeSeq.IsFinitelySupported Φ → PosTimeSeq.IsFinitelySupported Ψ → ∀ v ∈ zeroTimeHyperplane, v ≠ 0 → Tendsto (fun t : ℝ => S.reflectionPairing (fun q => (Φ q).1) fun q => shiftAct (t • v) (Ψ q).1) atTop (𝓝 ((∑ᶠ q : ℕ, S.evalAt (Motions.reflectConj (Φ q).1)) * ∑ᶠ q : ℕ, S.evalAt (Ψ q).1))
def IsReflectionReal (S : FlatSequence) : Prop := ∀ (k : ℕ) (φ : TestSpaces.flatSchwartzSet (k+1)), ∃ h, S (k+1) ⟨Motions.reflectConj φ.1, h⟩ = conj (S (k+1) φ)
end YangMills.Construction.ConfigSpace  namespace YangMills.Construction.ConditionDomains  open ConfigSpace
theorem flipConj_zeroOfDegree {n : ℕ} : Motions.reflectConj (zeroOfDegree n) = zeroOfDegree n := funext fun x => by simp [Motions.reflectConj, zeroOfDegree]
theorem shiftAct_zeroOfDegree (w : Fin 4 → ℝ) {n : ℕ} : shiftAct w (zeroOfDegree n) = zeroOfDegree n := rfl
theorem tensorFn_zero_left {q q' : ℕ} (ψ : Config q' → ℂ) : TestSpaces.tensorFun (zeroOfDegree q) ψ = zeroOfDegree (q + q') := funext fun x => zero_mul _
theorem tensorFn_zero_right {q q' : ℕ} (χ : Config q → ℂ) : TestSpaces.tensorFun χ (zeroOfDegree q') = zeroOfDegree (q + q') := funext fun x => mul_zero _
end YangMills.Construction.ConditionDomains  end  section  open scoped ContDiff ENNReal Topology  namespace YangMills.Construction.ConfigSpace.SchwartzOps  variable {n : ℕ}
def unitVec (a : Fin n × Fin 4) : Config n := Pi.single a.1 (Pi.single a.2 1)
def indexList (α : MultiIndex n) : List (Fin n × Fin 4) := (List.finRange n).flatMap fun i => (List.finRange 4).flatMap fun μ => List.replicate (α i μ) (i, μ)
theorem foldr_flatMap {A B C : Type*} (f : B → C → C) (l : List A) (t : A → List B) (c : C) : (l.flatMap t).foldr f c = l.foldr (fun a h => (t a).foldr f h) c := List.foldr_flatMap
theorem foldr_replicate_iterate {B C : Type*} (f : B → C → C) (k : ℕ) (b : B) (c : C) : (List.replicate k b).foldr f c = (f b)^[k] c := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Function.iterate_succ_apply', ih]
/-- Expand a multi-index once. The same list describes scalar and vector-valued tests. -/ theorem multiDeriv_eq_foldr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : MultiIndex n) (g : Config n → F) : TestSpaces.multiDeriv α g = (indexList α).foldr (fun a => TestSpaces.coordDeriv a.1 a.2) g := by simp only [indexList, foldr_flatMap, foldr_replicate_iterate]; rfl
theorem sum_map_finRange {m : ℕ} (f : Fin m → ℕ) : ((List.finRange m).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm
theorem length_indexList (α : MultiIndex n) : (indexList α).length = α.order := by simp only [indexList, List.length_flatMap, List.length_replicate, sum_map_finRange, MultiIndex.order]
theorem count_indexList (α : MultiIndex n) (a : Fin n × Fin 4) : (indexList α).count a = α a.1 a.2 := by obtain ⟨i, μ⟩ := a; simp only [indexList, List.count_flatMap, Function.comp_def, sum_map_finRange, List.count_replicate]; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ)]; · { simp }; · { intro ν _ hν; simp [hν] }; · { intro j _ hj; simp [hj] }
theorem pi_single_eq_sum_unitVec (i : Fin n) (u : Fin 4 → ℝ) : (Pi.single i u : Config n) = ∑ ν, u ν • unitVec (i, ν) := funext fun j => funext fun μ => by
  if hj : j = i then ?pos else simp [unitVec, Finset.sum_apply, hj]
  · subst hj; simp [unitVec, Finset.sum_apply, Pi.single_apply]
theorem sum_coord_smul_unitVec (y : Config n) : ∑ b : Fin n × Fin 4, y b.1 b.2 • unitVec b = y := by rw [Fintype.sum_prod_type]; exact Eq.trans (Finset.sum_congr rfl fun i _ => (pi_single_eq_sum_unitVec i (y i)).symm) (Finset.univ_sum_single y)
end YangMills.Construction.ConfigSpace.SchwartzOps  namespace YangMills.Construction.TestSpaces.Elementary
theorem finite_setOf_idxOrder_le (n p : ℕ) : {α : MultiIdx4 n | idxOrder α ≤ p}.Finite := (Set.finite_Iic (fun _ _ => p : MultiIdx4 n)).subset fun α hα i μ => by have h := List.count_le_length (l := ConfigSpace.SchwartzOps.indexList α) (a := (i, μ)); rw [ConfigSpace.SchwartzOps.count_indexList, ConfigSpace.SchwartzOps.length_indexList] at h; exact h.trans hα
section Iterated  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def iterDeriv (L : List E) (g : E → F) : E → F := L.foldr (fun v h => fun x => lineDeriv ℝ h x v) g
end Iterated  section Coordinates  variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]  open ConfigSpace.SchwartzOps
def dirList (α : MultiIdx4 n) : List (PointTuple n) := (indexList α).map unitVec
theorem multiDeriv_eq_iterDeriv (α : MultiIdx4 n) (g : PointTuple n → F) : multiDeriv α g = iterDeriv (dirList α) g := by rw [multiDeriv_eq_foldr,iterDeriv,dirList,List.foldr_map]; rfl
theorem length_dirList (α : MultiIdx4 n) : (dirList α).length = idxOrder α := (List.length_map ..).trans (length_indexList _)
end Coordinates  variable {n : ℕ}  section Derivatives  variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem multiDeriv_induction (R : (PointTuple n → F) → (PointTuple n → G) → Prop) (step : ∀ i μ h h', R h h' → R (coordDeriv i μ h) (coordDeriv i μ h')) (α : MultiIdx4 n) {g : PointTuple n → F} {g' : PointTuple n → G} (hg : R g g') : R (multiDeriv α g) (multiDeriv α g') := by
  rw [ConfigSpace.SchwartzOps.multiDeriv_eq_foldr, ConfigSpace.SchwartzOps.multiDeriv_eq_foldr]
  induction ConfigSpace.SchwartzOps.indexList α with
  | nil => exact hg
  | cons a l ih => exact step a.1 a.2 _ _ ih
theorem contDiff_coordDeriv (i : Fin n) (μ : Fin 4) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (coordDeriv i μ g) := (IteratedDerivative.smooth_foldr_lineDeriv hg [ConfigSpace.SchwartzOps.unitVec (i, μ)]).1
theorem contDiff_multiDeriv (α : MultiIdx4 n) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (multiDeriv α g) := multiDeriv_induction (G := F) (fun h _ => ContDiff ℝ ∞ h) (fun i μ _ _ r => contDiff_coordDeriv i μ r) α (g' := g) hg
theorem multiDeriv_clm_comp (L : F →L[ℝ] G) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g) (α : MultiIdx4 n) : multiDeriv α (fun x => L (g x)) = fun x => L (multiDeriv α g x) := by refine (multiDeriv_induction (fun h h' => ContDiff ℝ ∞ h ∧ h' = fun x => L (h x)) ?_ α (g := g) (g' := fun x => L (g x)) ⟨hg, rfl⟩).2; rintro i μ h _ ⟨hh, rfl⟩; refine ⟨contDiff_coordDeriv i μ hh, funext fun x => ?_⟩; have hd := hh.differentiable (by simp) x; unfold coordDeriv; rw [hd.lineDeriv_eq_fderiv]; exact ((L.hasFDerivAt.comp x hd.hasFDerivAt).hasLineDerivAt _).lineDeriv
end Derivatives
theorem multiDeriv_linComb (c c' : ℂ) {φ φ' : PointTuple n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') (α : MultiIdx4 n) : multiDeriv α (linComb c φ c' φ') = fun x => c * multiDeriv α φ x + c' * multiDeriv α φ' x := by have hg : ContDiff ℝ ∞ (fun x => (φ x, φ' x)) := hφ.prodMk hφ'; have h := multiDeriv_clm_comp (c • ContinuousLinearMap.fst ℝ ℂ ℂ + c' • ContinuousLinearMap.snd ℝ ℂ ℂ) hg α; have h₁ : multiDeriv α φ = _ := multiDeriv_clm_comp (ContinuousLinearMap.fst ℝ ℂ ℂ) hg α; have h₂ : multiDeriv α φ' = _ := multiDeriv_clm_comp (ContinuousLinearMap.snd ℝ ℂ ℂ) hg α; rw [h₁, h₂]; change multiDeriv α (fun x => c * φ x + c' * φ' x) = _; simpa using h
end YangMills.Construction.TestSpaces.Elementary  namespace YangMills.Construction.ConfigSpace  namespace PartialCalculus  variable {n : ℕ}
def coordDir (c : Fin n × Fin 4) : Config n := Pi.single c.1 (Pi.single c.2 1)
def partialIn (c : Fin n × Fin 4) (g : Config n → ℂ) : Config n → ℂ := coordPartial c.1 c.2 g
theorem contDiff_partialIn {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g) (c : Fin n × Fin 4) : ContDiff ℝ ∞ (partialIn c g) := TestSpaces.Elementary.contDiff_coordDeriv c.1 c.2 hg
theorem partialIn_mul {f g : Config n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : Fin n × Fin 4) : partialIn c (fun y => f y * g y) = (fun y => partialIn c f y * g y) + fun y => f y * partialIn c g y := by funext x; have h := hf.differentiable (by simp) x; have k := hg.differentiable (by simp) x; change lineDeriv ℝ (f * g) x (coordDir c) = lineDeriv ℝ f x (coordDir c) * g x + f x * lineDeriv ℝ g x (coordDir c); rw [h.lineDeriv_eq_fderiv, k.lineDeriv_eq_fderiv, (h.mul k).lineDeriv_eq_fderiv, fderiv_mul h k]; simp; ring
def derivAlong (l : List (Fin n × Fin 4)) (g : Config n → ℂ) : Config n → ℂ := l.foldr partialIn g
theorem derivAlong_cons (c : Fin n × Fin 4) (l : List (Fin n × Fin 4)) (g : Config n → ℂ) : derivAlong (c :: l) g = partialIn c (derivAlong l g) := rfl
theorem derivAlong_append (l l' : List (Fin n × Fin 4)) (g : Config n → ℂ) : derivAlong (l ++ l') g = derivAlong l (derivAlong l' g) := by simp [derivAlong, List.foldr_append]
theorem derivAlong_perm {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g) {l l' : List (Fin n × Fin 4)} (h : l.Perm l') : derivAlong l g = derivAlong l' g := by have e := IteratedDerivative.foldr_lineDeriv_perm hg (h.map coordDir); rwa [List.foldr_map,List.foldr_map] at e
abbrev coordList := @SchwartzOps.indexList n
theorem iteratedPartial_eq_derivAlong (α : MultiIndex n) (g : Config n → ℂ) : iteratedPartial α g = derivAlong (coordList α) g := SchwartzOps.multiDeriv_eq_foldr α g
def countIndex (l : List (Fin n × Fin 4)) : MultiIndex n := fun i μ => l.count (i, μ)
theorem length_coordList (α : MultiIndex n) : (coordList α).length = α.order := by apply SchwartzOps.length_indexList
theorem perm_coordList_countIndex (l : List (Fin n × Fin 4)) : l.Perm (coordList (countIndex l)) := List.perm_iff_count.2 fun a => by rw [SchwartzOps.count_indexList, countIndex]
theorem order_countIndex (l : List (Fin n × Fin 4)) : (countIndex l).order = l.length := by rw [← length_coordList, (perm_coordList_countIndex l).length_eq]
theorem derivAlong_eq_iteratedPartial {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g) (l : List (Fin n × Fin 4)) : derivAlong l g = iteratedPartial (countIndex l) g := Eq.trans (derivAlong_perm hg (perm_coordList_countIndex l)) (iteratedPartial_eq_derivAlong _ _).symm
theorem derivAlong_add {g h : Config n → ℂ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List (Fin n × Fin 4)) : derivAlong l (g + h) = derivAlong l g + derivAlong l h := by rw [derivAlong_eq_iteratedPartial (g := g + h) (hg.add hh),derivAlong_eq_iteratedPartial hg,derivAlong_eq_iteratedPartial hh]; rw [(show g + h = TestSpaces.Elementary.linComb 1 g 1 h from funext fun x => by simp [TestSpaces.Elementary.linComb])]; simpa using! TestSpaces.Elementary.multiDeriv_linComb 1 1 hg hh (countIndex l)
theorem norm_derivAlong_mul_weighted_le {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (x : Config n) (L : List (Fin n × Fin 4)) : ∀ {f g : Config n → ℂ} (e₁ e₂ : ℕ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ l : List (Fin n × Fin 4), l.Sublist L → s ^ (l.length + e₁) * ‖derivAlong l f x‖ ≤ a) → (∀ l : List (Fin n × Fin 4), l.Sublist L → s ^ (l.length + e₂) * ‖derivAlong l g x‖ ≤ b) → s ^ (L.length + e₁ + e₂) * ‖derivAlong L (fun y => f y * g y) x‖ ≤ 2 ^ L.length * a * b := by
  induction L using List.reverseRecOn with
  | nil =>
    intro f g e₁ e₂ _ _ bf bg; have h₁ := bf [] (List.Sublist.refl _); have h₂ := bg [] (List.Sublist.refl _); simp only [derivAlong, List.foldr_nil, List.length_nil, zero_add, norm_mul, pow_zero, one_mul] at h₁ h₂ ⊢; rw [pow_add]
    rw [mul_mul_mul_comm]; exact mul_le_mul h₁ h₂ (by positivity) ha
  | append_singleton L c ih =>
    intro f g e₁ e₂ hf hg bf bg; have hf' := contDiff_partialIn hf c; have hg' := contDiff_partialIn hg c; have hlen (l : List (Fin n × Fin 4)) : (l ++ [c]).length = l.length + 1 := (by simp); have shift (u : Config n → ℂ) (l : List (Fin n × Fin 4)) : derivAlong l (partialIn c u) = derivAlong (l ++ [c]) u := by rw [derivAlong_append]; rfl
    have step {u : Config n → ℂ} {e : ℕ} {d : ℝ} (H : ∀ l : List (Fin n × Fin 4), l.Sublist (L ++ [c]) → s ^ (l.length + e) * ‖derivAlong l u x‖ ≤ d) (l : List (Fin n × Fin 4)) (hl : l.Sublist L) : s ^ (l.length + (e+1)) * ‖derivAlong l (partialIn c u) x‖ ≤ d := by rw [shift, show l.length + (e + 1) = (l ++ [c]).length + e by rw [hlen]; omega]; exact H _ (hl.append_right _)
    have b₁ := ih (e₁ + 1) e₂ hf' hg (step bf) (fun l hl => bg l (List.sublist_append_of_sublist_left hl))
    have b₂ := ih e₁ (e₂ + 1) hf hg' (fun l hl => bf l (List.sublist_append_of_sublist_left hl)) (step bg)
    have hsplit : derivAlong (L ++ [c]) (fun y => f y * g y) = derivAlong L (fun y => partialIn c f y * g y) + derivAlong L (fun y => f y * partialIn c g y) := (by rw [← shift, partialIn_mul hf hg, derivAlong_add (hf'.mul hg) (hf.mul hg')]); rw [show L.length + (e₁ + 1) + e₂ = L.length + 1 + e₁ + e₂ by omega] at b₁; rw [show L.length + e₁ + (e₂ + 1) = L.length + 1 + e₁ + e₂ by omega] at b₂; rw [hsplit, hlen, Pi.add_apply, pow_succ]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs _)).trans (by rw [mul_add]; exact (add_le_add b₁ b₂).trans_eq (by ring))
end PartialCalculus  open PartialCalculus  variable {n : ℕ}
theorem iteratedPartial_add (α : MultiIndex n) (g h : Config n → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) : iteratedPartial α (g + h) = iteratedPartial α g + iteratedPartial α h := by simp only [iteratedPartial_eq_derivAlong]; exact derivAlong_add hg hh _
theorem iteratedPartial_smul (α : MultiIndex n) (c : ℂ) (g : Config n → ℂ) (hg : ContDiff ℝ ∞ g) : iteratedPartial α (c • g) = c • iteratedPartial α g := by rw [(show c • g = TestSpaces.Elementary.linComb c g 0 g from funext fun x => by simp [TestSpaces.Elementary.linComb])]; simpa using! TestSpaces.Elementary.multiDeriv_linComb c 0 hg hg α
theorem norm_iteratedPartial_mul_le : ∀ (l : ℕ) (A B : ℝ) (u v : Config n → ℂ) (x : Config n), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ γ : MultiIndex n, γ.order ≤ l → ‖iteratedPartial γ u x‖ ≤ A) → (∀ γ : MultiIndex n, γ.order ≤ l → ‖iteratedPartial γ v x‖ ≤ B) → ∀ α : MultiIndex n, α.order ≤ l → ‖iteratedPartial α (fun y => u y * v y) x‖ ≤ 2 ^ l * A * B := fun l a b χ φ x hχ hφ bχ bφ α hα => by
  have ha : 0 ≤ a := (norm_nonneg _).trans (bχ 0 (by simp [MultiIndex.order])); have hb : 0 ≤ b := (norm_nonneg _).trans (bφ 0 (by simp [MultiIndex.order])); have hL : (coordList α).length ≤ l := by rw [length_coordList]; exact hα
  have key := norm_derivAlong_mul_weighted_le (b := b) zero_le_one ha x (coordList α) 0 0 hχ hφ (fun s hs => by
      rw [one_pow, one_mul, derivAlong_eq_iteratedPartial hχ]
      exact bχ _ ((order_countIndex s).le.trans (hs.length_le.trans hL)))
    (fun s hs => by
      rw [one_pow, one_mul, derivAlong_eq_iteratedPartial hφ]
      exact bφ _ ((order_countIndex s).le.trans (hs.length_le.trans hL)))
  rw [one_pow, one_mul] at key; rw [iteratedPartial_eq_derivAlong]; refine key.trans ?_; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (coordList α).length ≤ 2 ^ l from pow_le_pow_right₀ (by norm_num) hL) ha) hb
end YangMills.Construction.ConfigSpace  end  end  section  open scoped ContDiff ENNReal  namespace YangMills.Construction.TestSpaces.TensorProductBounds  open ConfigSpace  variable {q q' : ℕ}
private theorem disjoint_indices (i : Fin q) (j : Fin q') : Fin.castAdd q' i ≠ Fin.natAdd q j := fun e => absurd (congrArg Fin.val e) (by simp; omega)
theorem coordPartial_castAdd_tensorFun (i : Fin q) (μ : Fin 4) (f : Config q → ℂ) (f' : Config q' → ℂ) : coordPartial (Fin.castAdd q' i) μ (tensorFun f f') = tensorFun (coordPartial i μ f) f' := funext fun z => by have h (j : Fin q') := (disjoint_indices i j).symm; unfold coordPartial lineDeriv tensorFun leftPart rightPart; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.castAdd_inj, h, ite_false, smul_zero, add_zero]; simp only [← Pi.single_apply]; exact deriv_mul_const_field _
theorem coordPartial_natAdd_tensorFun (i : Fin q') (μ : Fin 4) (f : Config q → ℂ) (f' : Config q' → ℂ) : coordPartial (Fin.natAdd q i) μ (tensorFun f f') = tensorFun f (coordPartial i μ f') := funext fun z => by unfold coordPartial lineDeriv tensorFun leftPart rightPart; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.natAdd_inj, disjoint_indices, ite_false, smul_zero, add_zero]; simp only [← Pi.single_apply]; exact deriv_const_mul_field _
theorem finRange_add_eq_append (q q' : ℕ) : List.finRange (q + q') = (List.finRange q).map (Fin.castAdd q') ++ (List.finRange q').map (Fin.natAdd q) := by simp only [List.finRange, List.ofFn_add, List.map_ofFn]; rfl
theorem weight_le_mul (k : ℕ) (z : Config (q + q')) : (1 + euclidNorm z ^ 2) ^ ((k : ℝ) / 2) ≤ (1 + euclidNorm (leftPart z) ^ 2) ^ ((k : ℝ) / 2) * (1 + euclidNorm (rightPart z) ^ 2) ^ ((k : ℝ) / 2) := by obtain ⟨hx, hy⟩ := (sq_nonneg _ : 0 ≤ euclidNorm (leftPart z) ^ 2), (sq_nonneg _ : 0 ≤ euclidNorm (rightPart z) ^ 2); have he : euclidNorm z ^ 2 = euclidNorm (leftPart z) ^ 2 + euclidNorm (rightPart z) ^ 2 := (by simp only [euclidNorm_sq_eq_sum_sq, Fin.sum_univ_add, leftPart, rightPart]); rw [← Real.mul_rpow (by positivity) (by positivity), he]; exact Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg hx hy]) (by positivity)
theorem contDiff_tensorFun {φ : Config q → ℂ} {ψ : Config q' → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (tensorFun φ ψ) := by have h1 : ContDiff ℝ ∞ (leftPart : Config (q + q') → Config q) := contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) (Fin.castAdd q' i); exact (hφ.comp h1).mul (hψ.comp (show ContDiff ℝ ∞ (rightPart : Config (q + q') → Config q') from contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) (Fin.natAdd q i)))
noncomputable def leftIdx (γ : MultiIdx4 (q + q')) : MultiIdx4 q := fun i => γ (Fin.castAdd q' i)
noncomputable def rightIdx (γ : MultiIdx4 (q + q')) : MultiIdx4 q' := fun j => γ (Fin.natAdd q j)
/-- Lifting one factor commutes with any list of derivatives in its own slots. -/ theorem derivative_in_slots {m n : ℕ} (e : Fin m → Fin n) (A : (PointTuple m → ℂ) → (PointTuple n → ℂ)) (h : ∀ i μ f, coordDeriv (e i) μ (A f) = A (coordDeriv i μ f)) (γ : MultiIdx4 n) (f : PointTuple m → ℂ) : ((List.finRange m).map e).foldr (fun i u => (List.finRange 4).foldr (fun μ v => (coordDeriv i μ)^[γ i μ] v) u) (A f) = A (multiDeriv (γ ∘ e) f) := by rw [List.foldr_map, multiDeriv]; apply List.foldr_hom A; intro i u; apply List.foldr_hom A; intro μ v; exact ((show Function.Semiconj A (coordDeriv i μ) (coordDeriv (e i) μ) from fun w => (h i μ w).symm).iterate_right (γ (e i) μ) v).symm
theorem multiDeriv_tensorFun (γ : MultiIdx4 (q + q')) (f : PointTuple q → ℂ) (g : PointTuple q' → ℂ) : multiDeriv γ (tensorFun f g) = tensorFun (multiDeriv (leftIdx γ) f) (multiDeriv (rightIdx γ) g) := by rw [multiDeriv, finRange_add_eq_append, List.foldr_append, (derivative_in_slots (Fin.natAdd q) (tensorFun f) (fun i μ u => coordPartial_natAdd_tensorFun i μ f u) γ g)]; exact derivative_in_slots (Fin.castAdd q') (fun u => tensorFun u (multiDeriv (rightIdx γ) g)) (fun i μ u => coordPartial_castAdd_tensorFun i μ u (multiDeriv (rightIdx γ) g)) γ f
theorem weightedSeminorm_tensorFun_le (k : ℕ) (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ) : weightedSeminorm k (tensorFun φ ψ) ≤ weightedSeminorm k φ * weightedSeminorm k ψ := iSup_le fun z => iSup_le fun γ => iSup_le fun h => by have ho : idxOrder γ = idxOrder (leftIdx γ) + idxOrder (rightIdx γ) := (by simp only [idxOrder, leftIdx, rightIdx, Fin.sum_univ_add]); rw [ho] at h; refine le_trans ?_ (mul_le_mul' (Elementary.weightedTerm_le_seminorm k φ (leftPart z) (leftIdx γ) (by omega)) (Elementary.weightedTerm_le_seminorm k ψ (rightPart z) (rightIdx γ) (by omega))); rw [multiDeriv_tensorFun, tensorFun, norm_mul, ← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal; rw [mul_mul_mul_comm]; exact mul_le_mul_of_nonneg_right (weight_le_mul k z) (by positivity)
theorem tensorSeminormBounds_holds : TestSpaceFacts.TensorProductBound ∧ TestSpaceFacts.FlatTensorProduct := by
  refine ⟨fun q q' k => weightedSeminorm_tensorFun_le k, @fun q q' φ hφ ψ hψ hf hg => ⟨⟨contDiff_tensorFun hφ.1 hψ.1, fun k hk => lt_of_le_of_lt (weightedSeminorm_tensorFun_le k φ ψ) (ENNReal.mul_lt_top (hφ.2 k hk) (hψ.2 k hk))⟩, fun α z hz => ?_⟩⟩; rw [multiDeriv_tensorFun, tensorFun, mul_eq_zero]
  open Classical in refine if hx : leftPart z ∈ negativeTimeLocus q then ?_ else Or.inl ((hf.2.2 _ hx).2.2 (leftIdx α))
  · by_cases hy : rightPart z ∈ positiveTimeLocus q'
    · exfalso; refine hz (show Function.Injective z from ?_)
      rw [← Fin.append_castAdd_natAdd (m := q) (n := q') (f := z)]; exact Fin.append_injective_iff.2 ⟨hx.1, hy.1, fun i j e => (((neg_pos.mp (hx.2 i)).trans (hy.2 j)).ne (congrFun e 3))⟩
    · exact Or.inr ((hg.2.2 _ hy).2.2 (rightIdx α))
end YangMills.Construction.TestSpaces.TensorProductBounds  end  section  open Matrix  namespace YangMills.Construction.EuclideanAnalysis.GivensGeneration  variable {n : ℕ}
noncomputable def givensMatrix (i k : Fin n) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (a - 1) • (single i i (1 : ℝ) + single k k 1) + b • (single i k (1 : ℝ) - single k i 1)
theorem single_one_mul_apply (i j p q : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) : (single i j (1 : ℝ) * M) p q = if p = i then M j q else 0 := by rcases (open Classical in Decidable.em (p = i)) with rfl | h; · { simp [Matrix.single_mul_apply_same] }; · { simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, h] }
theorem givensMatrix_mul_apply (i k : Fin n) (a b : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : (givensMatrix i k a b * M) p q = M p q + (a - 1) * ((if p = i then M i q else 0) + (if p = k then M k q else 0)) + b * ((if p = i then M k q else 0) - (if p = k then M i q else 0)) := by simp only [givensMatrix, add_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_one_mul_apply, smul_eq_mul]
/-- Once a column is supported on the diagonal, so is its row. -/ private theorem diagonal_column (M : orthogonalGroup (Fin n) ℝ) (j : Fin n) (h : ∀ i, i ≠ j → M.1 i j = 0) : M.1 j j ^ 2 = 1 ∧ ∀ k, j ≠ k → M.1 j k = 0 := by
  have he (k) : M.1 j j * M.1 j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by have he := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin n) ℝ).1 M.2) j) k; rw [Matrix.mul_apply, Finset.sum_eq_single j] at he; · { exact he }; · { intro i _ hi; rw [Matrix.transpose_apply, h i hi, zero_mul] }; · { simp }
  have hsq : M.1 j j ^ 2 = 1 := (by rw [sq, he, Matrix.one_apply_eq]); exact ⟨hsq, fun k hk => (mul_eq_zero.mp ((he k).trans (Matrix.one_apply_ne hk))).resolve_left (fun hz => by simp [hz] at hsq)⟩
/-- Clear each column by plane rotations. A diagonal orthogonal matrix has only signs on its diagonal, so the same induction covers both orientations. -/ theorem orthogonal_induction (P : orthogonalGroup (Fin n) ℝ → Prop) (diag : ∀ M : orthogonalGroup (Fin n) ℝ, (∀ j : Fin n, ∀ i, i ≠ j → M.1 i j = 0) → (∀ j, M.1 j j ^ 2 = 1) → P M) (turn : ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, ∃ G : orthogonalGroup (Fin n) ℝ, G.1 = givensMatrix i j (Real.cos t) (Real.sin t) ∧ ∀ M, P (G * M) → P M) (Q : orthogonalGroup (Fin n) ℝ) : P Q := by
  let D (k : ℕ) (M : orthogonalGroup (Fin n) ℝ) := ∀ j : Fin n, k ≤ j.val → ∀ i, i ≠ j → M.1 i j = 0
  suffices ∀ k ≤ n, ∀ M, D k M → P M from this n le_rfl Q (fun j hj => absurd j.isLt (by omega))
  intro k
  induction k with
  | zero => intro _ M hM; exact diag M (fun j => hM j (Nat.zero_le _)) (fun j => (diagonal_column M j (hM j (Nat.zero_le _))).1)
  | succ k ih =>
    intro hk; let K : Fin n := ⟨k,hk⟩; have hKval : K.val = k := rfl; have clearRows (r : ℕ) (hr : r ≤ k) : ∀ M, D (k+1) M → (∀ p : Fin n, r ≤ p.val → p.val < k → M.1 p K = 0) → P M := by
      induction r with
      | zero =>
        refine @fun M hM hz => ih (by omega) M (fun j hj i hi => ?_)
        open Classical in refine if h : j = K then ?_ else hM j (by have : j.val ≠ k := fun he => h (Fin.ext he); omega) i hi
        · subst j; rcases lt_or_gt_of_ne (show i.val ≠ k from fun he => hi (Fin.ext he)) with h | h
          · { exact hz i (Nat.zero_le _) h }; · { exact (diagonal_column M i (hM i h)).2 K hi }
      | succ r prev =>
        intro M hM hz; let i : Fin n := ⟨r,by omega⟩; have hival : i.val = r := rfl; have hi : i ≠ K := (by omega); let z : ℂ := ⟨M.1 K K, M.1 i K⟩; obtain ⟨G,hG,back⟩ := turn i K hi (-z.arg)
        have he : (G * M).1 = givensMatrix i K (Real.cos (-z.arg)) (Real.sin (-z.arg)) * M.1 := congrArg (· * M.1) hG
        refine back M (prev (by omega) (G*M) (by intro j hj p hp; rw [he, givensMatrix_mul_apply, hM j hj p hp, hM j hj i (by omega), hM j hj K (by omega)]; simp) ?_)
        · intro p hp hp'; rw [he, givensMatrix_mul_apply]; by_cases h : p = i
          · { subst p; have hc : M.1 K K = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm; simp only [if_true, if_neg hi, Real.cos_neg, Real.sin_neg, hc, (show M.1 i K = ‖z‖ * Real.sin z.arg from (Complex.norm_mul_sin_arg z).symm)]; ring }; · { have hK : p ≠ K := (by omega); simp [h, hK, hz p (by omega) hp'] }
    exact fun M hM => clearRows k le_rfl M hM (fun _ h h' => absurd h' (not_lt.mpr h))
end YangMills.Construction.EuclideanAnalysis.GivensGeneration  end  namespace YangMills.Construction.CyclicFormula
open TestFunctions in
def InversionMatrixProperties : Prop := (∀ x : EuclideanFourSpace, (inversionMatrix x).transpose = inversionMatrix x) ∧ (∀ x : EuclideanFourSpace, inversionMatrix x * inversionMatrix x = 1) ∧ (∀ (c : ℝ) (x : EuclideanFourSpace), c ≠ 0 → inversionMatrix (c • x) = inversionMatrix x) ∧ exteriorSquareTrace 1 = 6
private theorem abs_entry_le_one (A : Matrix (Fin 4) (Fin 4) ℝ) (h : A * A.transpose = 1) (a b : Fin 4) : |A a b| ≤ 1 := by have h2 : A a b * A a b ≤ ∑ e, A a e * A a e := Finset.single_le_sum (f := fun e => A a e * A a e) (fun e _ => mul_self_nonneg _) (Finset.mem_univ b); rw [(show ∑ e, A a e * A a e = 1 by simpa [Matrix.mul_apply] using congrFun (congrFun h a) a)] at h2; exact abs_le_one_iff_mul_self_le_one.mpr h2
private theorem abs_exteriorSquareTrace_le (A : Matrix (Fin 4) (Fin 4) ℝ) (h : A * A.transpose = 1) : |exteriorSquareTrace A| ≤ ∑ _p : OrderedDirectionPair, (2 : ℝ) := by simp only [exteriorSquareTrace, Matrix.trace, Matrix.diag, exteriorSquareMap]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_); have minor (i j k l : Fin 4) : |A i j * A k l| ≤ 1 := (by rw [abs_mul]; exact mul_le_one₀ (abs_entry_le_one A h i j) (abs_nonneg _) (abs_entry_le_one A h k l)); exact (abs_sub _ _).trans ((add_le_add (minor _ _ _ _) (minor _ _ _ _)).trans_eq (by norm_num))
theorem abs_cycleKernel_le {n : ℕ} [NeZero n] (hF : InversionMatrixProperties) (σ : Equiv.Perm (Fin n)) (a : Fin n) (x : Fin n → TestFunctions.EuclideanFourSpace) {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (h1 : ∀ k, d ≤ ‖x (σ k) - x (σ (k + 1))‖) (h2 : D ≤ ‖x (σ a) - x (σ (a + 1))‖) : |cycleKernel σ x| ≤ (Real.pi ^ 2 * D ^ 4)⁻¹ * (((Real.pi ^ 2 * d ^ 4)⁻¹) ^ (n-1) * ∑ _p : OrderedDirectionPair, (2 : ℝ)) := by
  obtain ⟨hT, hI, -, -⟩ := hF; have h3 : |exteriorSquareTrace (List.ofFn fun c : Fin n => inversionMatrix (x (σ c) - x (σ (c + 1)))).prod| ≤ ∑ _p : OrderedDirectionPair, (2 : ℝ) := by refine abs_exteriorSquareTrace_le _ ?_; rw [← Matrix.mem_orthogonalGroup_iff]; exact list_prod_mem fun A hA => (by obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).mp hA; rw [Matrix.mem_orthogonalGroup_iff, hT, hI])
  rw [cycleKernel, abs_mul, ← mul_assoc]; refine mul_le_mul ?_ h3 (abs_nonneg _) (by positivity); rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]; refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (by positivity)]; exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le h2 4) (by positivity))
  calc
    _ ≤ ∏ _k ∈ Finset.univ.erase a, (Real.pi ^ 2 * d ^ 4)⁻¹ := by refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_; rw [abs_of_nonneg (by positivity)]; exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (h1 k) 4) (by positivity))
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
private theorem vecMulVec_mul_self (x : TestFunctions.EuclideanFourSpace) : Matrix.vecMulVec (fun a => x a) (fun a => x a) * Matrix.vecMulVec (fun a => x a) (fun a => x a) = (‖x‖ ^ 2) • Matrix.vecMulVec (fun a => x a) (fun a => x a) := by rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
private theorem inversionMatrix_mul_self (x : TestFunctions.EuclideanFourSpace) : inversionMatrix x * inversionMatrix x = 1 := by
  open Classical in refine if hx : x = 0 then (by simp [hx, inversionMatrix]) else ?_
  simp only [inversionMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_self, smul_smul, smul_sub, (show (2 / ‖x‖ ^ 2) * ((2 / ‖x‖ ^ 2) * ‖x‖ ^ 2) = 2 / ‖x‖ ^ 2 + 2 / ‖x‖ ^ 2 by field_simp; ring), add_smul]; abel
private theorem inversionMatrix_smul (c : ℝ) (x : TestFunctions.EuclideanFourSpace) (hc : c ≠ 0) : inversionMatrix (c • x) = inversionMatrix x := by
  open Classical in refine if hx : x = 0 then (by simp [hx]) else ?_
  have hn := norm_ne_zero_iff.mpr hx; ext a b; simp only [inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply]; field_simp
theorem inversionMatrix_properties : InversionMatrixProperties := by
  refine ⟨fun x => (by simp [inversionMatrix, Matrix.transpose_vecMulVec]), inversionMatrix_mul_self, inversionMatrix_smul, ?_⟩
  · suffices h : exteriorSquareTrace 1 = ∑ _p : OrderedDirectionPair, (1 : ℝ) by rw [h]; simp [(show Fintype.card OrderedDirectionPair = 6 by decide)]
    unfold exteriorSquareTrace Matrix.trace; exact Finset.sum_congr rfl fun p _ => by simp [Matrix.diag, exteriorSquareMap, Matrix.one_apply, ne_of_lt p.2]
