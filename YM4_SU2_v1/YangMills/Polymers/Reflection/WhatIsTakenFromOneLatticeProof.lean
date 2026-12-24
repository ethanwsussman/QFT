import YangMills.Gibbs.Reflection.DecayFromTransverseDifferences
import YangMills.Polymers.Reflection.LatticeCorrelationLemmas
open scoped InnerProductSpace ComplexConjugate ComplexOrder

/-! ## Lattice vectors at the given spacing

Construct the classes at the given spacing from the existing site picture.
The cone at every multiple of the spacing supplies the input for the
abstract transfer estimates. -/

open MeasureTheory Filter Topology
noncomputable section
namespace YangMills.Construction.LatticeCorrelations
open LatticeDecay LatticeConventions InfiniteLattice ReflectionPositivity LatticeAtSpacing DirectionPictures
open GibbsAtFixedSpacing (BorelProb)
open LatticePhases.CubeErgodic ContractionUnitary
open LatticeConventions.MirrorReconstructionProof (actOn_shift_zero actOn_shift_add)

variable {a : Spacing} {ν : BorelProb (a : ℝ)} {r : ℕ+} {A B : GaugeField (a : ℝ) → ℂ}

scoped instance (ν : BorelProb (a : ℝ)) : IsProbabilityMeasure ν.1 := ν.2

structure SiteData (ν : BorelProb (a : ℝ)) : Prop where
  rp : ν ∈ reflectionPositiveSet (a : ℝ)
  refl : ReflectionPositivityGivesReflectionInvariance.Statement
  mat : ∀ i : Fin 4, SiteFrame.TransferMatrixElements a i ν.1
  con : ∀ (i j : Fin 4) (hj : j ≠ i) n, 0 < n → SiteFrame.ConeInequalityAtMultiple a i ⟨j,hj⟩ ν.1 n

lemma zpow_neg_nat {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : E →L[ℂ] E} (hU : ComplexHilbert.IsUnitaryMap (U : E →ₗ[ℂ] E)) (n : ℕ) : zpowOp U (-(n:ℤ)) = star (U^n) := by
  have hv : opInv U = star U :=
    left_inv_eq_right_inv (isTwoSidedInverse_opInv hU).2 (Unitary.mem_iff.mp (mem_unitary_of_isUnitaryMap hU)).2
  rcases n with _ | n
  · simp [zpowOp_zero]
  · rw [zpowOp_of_neg _ (by omega), hv, star_pow, neg_neg, Int.toNat_natCast]

def SiteData.ax (s : SiteData ν) (i : Fin 4) : Axis i (SiteFrame.SiteHilbertSpace a i ν.1) where
  T := SiteFrame.transferOperator a i ν.1
  h0 := le_of_opLE (s.mat i).2.1
  h1 := le_of_opLE (s.mat i).2.2.1
  U j hj n := SiteFrame.transverseShift a i ν.1 ⟨j,hj⟩ ^ n
  hu j hj _ := pow_mem (mem_unitary_of_isUnitaryMap ((s.mat i).2.2.2.1 ⟨j,hj⟩)) _
  hc j hj n := ((s.mat i).2.2.2.2.1 ⟨j,hj⟩).pow_right n
  cone j hj n hn := s.con i j hj n hn

def transversePoint (a : Spacing) {i : Fin 4} (z : orthLattice i) := latticePointOf (a:ℝ) z.1
lemma pt_zero {i : Fin 4} : transversePoint a (0:orthLattice i) = 0 := latticePointOf_zero
lemma pt_self {i : Fin 4} (z : orthLattice i) : (transversePoint a z).1 i = 0 := by
  change (z.1 i : ℝ) * a = 0; rw [show z.1 i = 0 from z.2, Int.cast_zero, zero_mul]
abbrev InCube {a : Spacing} (r : ℕ+) (A : GaugeField (a:ℝ) → ℂ) := A ∈ regionObservables (a:ℝ) (scaledCube (a:ℝ) r)

def above (hA : InCube r A) (i : Fin 4) (z : orthLattice i) : SiteFrame.upperSpace a i :=
  ⟨_, shift_upper hA i (transversePoint a z) (pt_self _)⟩
def vec (ν : BorelProb (a:ℝ)) (hA : InCube r A) (i : Fin 4) (z : orthLattice i) :
    SiteFrame.SiteHilbertSpace a i ν.1 := SiteFrame.siteClass a i ν.1 (above hA i z)

lemma SiteData.orbit (s : SiteData ν) (hA : InCube r A) (i : Fin 4) : (s.ax i).Orbit (vec ν hA i) := by
  intro y z j hj n _ he
  have hd : transversePoint a z = (n:ℤ) • axisStep (a:ℝ) j + transversePoint a y := by
    apply Subtype.ext; funext k
    by_cases hk : k=j
    · simp [transversePoint, latticePointOf, axisStep, he, hk, add_mul, add_comm]
    · simp [transversePoint, latticePointOf, axisStep, he, hk]
  have ha : (above hA i z).1 = (shift ((n:ℤ) • axisStep (a:ℝ) j)).actOn (above hA i y).1 := by
    change (shift (_ + transversePoint a z)).actOn A = (shift _).actOn ((shift _).actOn A)
    rw [← actOn_shift_add, hd, add_left_comm]
  obtain ⟨_,_,_,_,_,_,hdense,hm⟩ := s.mat i
  refine ext_inner_left ℂ fun x => hdense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X; have h1 := hm X (above hA i y) ⟨j,hj⟩ 0 n
  have h2 := hm X (above hA i z) ⟨j,hj⟩ 0 0
  simp only [pow_zero, one_mul, zero_smul, zero_add, zpowOp_natCast] at h1
  simp only [pow_zero, one_mul, zero_smul, zero_add, zpowOp_zero, one_apply_eq_self, actOn_shift_zero, ha] at h2
  exact h2.trans h1.symm

/-! ## Correlations and matrix elements

An axial shift by twice the radius makes the two copies of the cube
disjoint in their interiors. Subsequent translates give matrix elements
of positive powers of the transfer operator. Ergodicity forces their
common limit to vanish on centered observables. -/

abbrev flip (i : Fin 4) (A : GaugeField (a:ℝ) → ℂ) := (coordinateReflect (a:ℝ) i).actOn A
def flipElem (i : Fin 4) : axisReflectionGroup := ⟨siteReflectPerm i, Subgroup.subset_closure ⟨i,rfl⟩⟩
lemma flip_cube' (hA : InCube r A) (i : Fin 4) : InCube r (flip i A) := flip_cube hA (flipElem i)
lemma flip_flip (i : Fin 4) (A : GaugeField (a:ℝ) → ℂ) : flip i (flip i A) = A :=
  SymmetryAction.actOn_actOn (r := coordinateReflect (a:ℝ) i) (t := coordinateReflect (a:ℝ) i) (siteReflect_involutive i) A

lemma flip_above (hA : InCube r A) (i : Fin 4) (z : orthLattice i) : (SiteFrame.siteReflection a i).actOn
    (above hA i z).1 = (shift (transversePoint a z - (r:ℕ) • axisStep (a:ℝ) i)).actOn (flip i A) := by
  rw [← eq_siteReflection]; let g := coordinateReflect (a:ℝ) i
  have he : g.comp (shift ((r:ℕ) • axisStep (a:ℝ) i + transversePoint a z)) =
      (shift (transversePoint a z - (r:ℕ) • axisStep (a:ℝ) i)).comp g := by
    apply coordinateReflect_shift; intro j
    by_cases hj : j = i <;> simp [hj, axisStep, pt_self]
  exact congrArg (fun x : LatticeSymmetry (a:ℝ) => x.actOn A) he

lemma SiteData.matrix (s : SiteData ν) (hA : InCube r A) (hB : InCube r B)
    (i j : Fin 4) (hj : j ≠ i) (t : ℕ) (q : ℤ) (z w : orthLattice i) : ⟪vec ν hA i z,
    ((s.ax i).T^t * zpowOp (SiteFrame.transverseShift a i ν.1 ⟨j,hj⟩) q) (vec ν hB i w)⟫_ℂ = corr ν (flip i A) B
    (((t+2*(r:ℕ)) • axisStep (a:ℝ) i + transversePoint a w - transversePoint a z) + q • axisStep (a:ℝ) j) := by
  have h := (s.mat i).2.2.2.2.2.2.2 (above hA i z) (above hB i w) ⟨j,hj⟩ t q; rw [flip_above] at h
  refine h.trans ?_
  refine (corr_shift s.rp (flip_cube' hA i).1 hB.1 (transversePoint a z - (r:ℕ) • axisStep (a:ℝ) i)
    ((r:ℕ) • axisStep (a:ℝ) i + transversePoint a w) (t • axisStep (a:ℝ) i + q • axisStep (a:ℝ) j)).trans ?_
  congr 1; rw [add_smul, mul_smul, two_smul]; abel

lemma SiteData.mat_T (s : SiteData ν) (hA : InCube r A) (hB : InCube r B)
    (i : Fin 4) (t : ℕ) (z w : orthLattice i) : ⟪vec ν hA i z, ((s.ax i).T^t) (vec ν hB i w)⟫_ℂ =
      corr ν (flip i A) B ((t+2*(r:ℕ)) • axisStep (a:ℝ) i + transversePoint a w - transversePoint a z) := by
  obtain ⟨j,hj⟩ := exists_ne i
  simpa only [zpowOp_zero,mul_one,zero_smul,add_zero] using s.matrix hA hB i j hj t 0 z w


lemma exists_pt (y : LatticePoint (a:ℝ)) (i : Fin 4) (hy : y.1 i = 0) :
    ∃ z : orthLattice i, transversePoint a z = y := by
  obtain ⟨v,rfl⟩ := exists_latticePointOf y; refine ⟨⟨v,?_⟩,rfl⟩
  change (v i:ℝ) * a = 0 at hy; exact_mod_cast (mul_eq_zero.mp hy).resolve_right a.2.ne'

lemma exists_decomp (y : LatticePoint (a:ℝ)) (i : Fin 4) :
    ∃ (m : ℤ) (z : orthLattice i), y = m • axisStep (a:ℝ) i + transversePoint a z := by
  obtain ⟨v,rfl⟩ := exists_latticePointOf y
  obtain ⟨z,hz⟩ := exists_pt (latticePointOf (a:ℝ) v - v i • axisStep (a:ℝ) i) i
    (by simp [latticePointOf, axisStep])
  exact ⟨v i,z,by rw [hz]; abel⟩

lemma SiteData.vanish (s : SiteData ν) (he : IsErgodicState ν) (hA : InCube r A) (hc : (∫ U, A U ∂ν.1) = 0)
    (i : Fin 4) : Tendsto (fun n : ℕ => ⟪vec ν hA i 0, ((s.ax i).T^n) (vec ν hA i 0)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨l,hl⟩ := (s.orbit hA i).exists_limit
  have hE : IsShiftErgodic ν.1 := ⟨ν.2,s.rp.1,he.2⟩
  have h : l = conj (∫ U, flip i A U ∂ν.1) * (∫ U, A U ∂ν.1) := by
    apply correlation_limit_of_ergodic hE (flip_cube' hA i).1 hA.1 (fun n => (n+2*(r:ℕ)) • axisStep (a:ℝ) i)
    intro y; obtain ⟨m,z,rfl⟩ := exists_decomp y i
    have hg : Tendsto (fun n : ℕ => ((n:ℤ)+m).toNat) atTop atTop :=
      tendsto_atTop.2 fun d => (eventually_ge_atTop (d+m.natAbs)).mono fun n hn => by omega
    refine ((hl z).comp hg).congr' ?_; filter_upwards [eventually_ge_atTop m.natAbs] with n hn
    dsimp only [Function.comp_apply]; rw [s.mat_T, pt_zero, sub_zero]
    apply congrArg (corr ν (flip i A) A)
    rw [add_smul, ← natCast_zsmul _ ((n:ℤ)+m).toNat, Int.toNat_of_nonneg (by omega),
      add_smul, natCast_zsmul, add_smul n]
    abel
  rw [hc, mul_zero] at h; exact h ▸ hl 0


/-! ## Changing the direction of reflection

Pair each observable with its reflection in direction i. The sum of
their filtered Gram matrices has displacements with both signs along i.
Reading the same correlations in a perpendicular direction j turns this
sum into a fourth-order transverse difference. The resulting summable
bound in the other three coordinates is the input to the packing argument. -/

variable {R : ℝ}
def Bound (ν : BorelProb (a:ℝ)) (r : ℕ+) (A : GaugeField (a:ℝ) → ℂ) (R : ℝ) : Prop :=
  InCube r A ∧ ∀ (g : axisReflectionGroup) (i : Fin 4),
    let B := (axisReflectionSymmetry (a:ℝ) g).actOn A
    (corr ν (flip i B) B ((2*(r:ℕ)) • axisStep (a:ℝ) i)).re ≤ R

lemma Bound.reflect (h : Bound ν r A R) (i : Fin 4) : Bound ν r (flip i A) R :=
  ⟨flip_cube' h.1 i, fun g => h.2 (g * flipElem i)⟩

lemma Bound.vec_le (h : Bound ν r A R) (s : SiteData ν) (i : Fin 4) (z : orthLattice i) : ‖vec ν h.1 i z‖^2 ≤ R := by
  have t := s.mat_T h.1 h.1 i 0 z z; rw [pow_zero, one_apply_eq_self, zero_add, add_sub_cancel_right] at t
  rw [← cnorm, t]; exact h.2 1 i

lemma Bound.nonneg (h : Bound ν r A R) (s : SiteData ν) : 0 ≤ R := (sq_nonneg _).trans (h.vec_le s 0 0)

def axialCorrelation (ν : BorelProb (a:ℝ)) (r : ℕ+) (A : GaugeField (a:ℝ) → ℂ) (i : Fin 4)
    (δ : LatticePoint (a:ℝ)) (n : ℕ) := corr ν (flip i A) A (δ + ((2*(r:ℕ))*n) • axisStep (a:ℝ) i)
def pairedCorrelation (ν : BorelProb (a:ℝ)) (r : ℕ+) (A : GaugeField (a:ℝ) → ℂ) (i : Fin 4)
    (δ : LatticePoint (a:ℝ)) (n : ℕ) := axialCorrelation ν r A i δ n + axialCorrelation ν r (flip i A) i δ n
def filteredVector (s : SiteData ν) (hA : InCube r A) (i : Fin 4) (z : orthLattice i) :=
  (s.ax i).filtered (2*(r:ℕ)) (vec ν hA i) ((2*(r:ℕ)) • z)

lemma SiteData.mat_discr (s : SiteData ν) (hA : InCube r A) (i : Fin 4) (z w : orthLattice i) (t : ℕ) :
    ⟪vec ν hA i z, ((s.ax i).T^((2*(r:ℕ))*t)) (vec ν hA i w)⟫_ℂ =
    axialCorrelation ν r A i (transversePoint a w - transversePoint a z) (t+1) := by
  rw [s.mat_T,axialCorrelation,Nat.mul_succ]; congr 1; abel

lemma SiteData.gram_discr (s : SiteData ν) (hA : InCube r A) (i : Fin 4) (z w : orthLattice i) :
    ⟪filteredVector s hA i z, filteredVector s hA i w⟫_ℂ =
      finiteDifference (axialCorrelation ν r A i (transversePoint a ((2*(r:ℕ)) • w) - transversePoint a ((2*(r:ℕ)) • z))) := by
  rw [filteredVector,filteredVector,Axis.F_inner,finiteDifference]
  have h := s.mat_discr hA i ((2*(r:ℕ)) • z) ((2*(r:ℕ)) • w)
  rw [← h 0, ← h 1, ← h 2, Nat.mul_zero, pow_zero, one_apply_eq_self, Nat.mul_one, Nat.mul_comm (2*(r:ℕ)) 2]

lemma SiteData.gram_even (s : SiteData ν) (hA : InCube r A) (i : Fin 4) (z w : orthLattice i) :
    ⟪filteredVector s hA i z, filteredVector s hA i w⟫_ℂ +
    ⟪filteredVector s (flip_cube' hA i) i z, filteredVector s (flip_cube' hA i) i w⟫_ℂ =
      finiteDifference (pairedCorrelation ν r A i (transversePoint a ((2*(r:ℕ)) • w) - transversePoint a ((2*(r:ℕ)) • z))) := by
  rw [s.gram_discr,s.gram_discr,tri_add]; rfl

lemma Bound.discr_le (h : Bound ν r A R) (s : SiteData ν) (i : Fin 4) (z w : orthLattice i) (n : ℕ) (hn : 1 ≤ n) :
    ‖axialCorrelation ν r A i (transversePoint a w - transversePoint a z) n‖ ≤ R := by
  obtain _ | n := n
  · omega
  rw [← s.mat_discr h.1]
  exact (inner_op_le _ _ _ (h.vec_le s i z) (h.vec_le s i w)).trans (mul_le_of_le_one_left (h.nonneg s) ((s.ax i).Tn _))

lemma SiteData.discr_negative (s : SiteData ν) (hA : InCube r A) (i : Fin 4) (δ : LatticePoint (a:ℝ)) (hd : δ.1 i = 0)
    (n : ℕ) : axialCorrelation ν r (flip i A) i δ n = corr ν (flip i A) A (δ - ((2*(r:ℕ))*n) • axisStep (a:ℝ) i) := by
  apply corr_refl s.refl s.rp (flip_cube' hA i).1 hA.1 i; intro j
  by_cases hj : j=i <;> simp [axisStep,hj,hd]

lemma Bound.large (h : Bound ν r A R) (s : SiteData ν) (i j : Fin 4) (hi : i ≠ j) (k : ℕ) (hk : 3 ≤ k)
    (z w : orthLattice i) (hdir : w.1 j - z.1 j = (k:ℤ)) : ‖finiteDifference (pairedCorrelation ν r A i
    (transversePoint a ((2*(r:ℕ)) • w) - transversePoint a ((2*(r:ℕ)) • z)))‖ ≤ 50000*R / ((k:ℝ)+1)^4 := by
  let b := 2*(r:ℕ)
  let δ := transversePoint a (b • w) - transversePoint a (b • z)
  have hδ : δ.1 i = 0 := by simp [δ,pt_self]
  have hd : (δ - (b*k) • axisStep (a:ℝ) j : LatticePoint (a:ℝ)).1 j = 0 := by
    have he : (w.1 j:ℝ) - (z.1 j:ℝ) = (k:ℝ) := by exact_mod_cast hdir
    simp [δ, transversePoint, latticePointOf, axisStep, nsmul_eq_mul]; rw [← he]; ring
  obtain ⟨u,hu⟩ := exists_pt _ j hd
  refine (s.ax j).tri_large i hi (show 0 < b by unfold b; positivity) hk
    (((h.reflect i).reflect j).vec_le s j 0) (h.vec_le s j u) ?_
  intro n _; have H := fun q : ℤ => s.matrix (flip_cube' (flip_cube' h.1 i) j) h.1 j i hi (b*(k-1)) q 0 u
  have ht : b*(k-1)+2*(r:ℕ) = b*k := by
    change b*(k-1)+b=b*k; rw [← Nat.mul_succ, show (k-1).succ=k by omega]
  have hz' : (b*k) • axisStep (a:ℝ) j + transversePoint a u = δ := by rw [hu]; abel
  have h₁ := H ((b*n:ℕ):ℤ); have h₂ := H (-((b*n:ℕ):ℤ))
  rw [ht,pt_zero,sub_zero,hz',flip_flip,zpowOp_natCast,pow_mul _ b n,natCast_zsmul,mul_apply_eq_comp] at h₁
  rw [ht,pt_zero,sub_zero,hz',flip_flip,zpow_neg_nat ((s.mat j).2.2.2.1 _),pow_mul _ b n,star_pow,
    neg_smul,natCast_zsmul,← sub_eq_add_neg,mul_apply_eq_comp] at h₂
  rw [pairedCorrelation,s.discr_negative h.1 i δ hδ]; exact (congrArg₂ (· + ·) h₁ h₂).symm

lemma Bound.gram (h : Bound ν r A R) (s : SiteData ν) (i : Fin 4) (z w : orthLattice i) :
    ‖⟪filteredVector s h.1 i z,filteredVector s h.1 i w⟫_ℂ + ⟪filteredVector s
    (flip_cube' h.1 i) i z,filteredVector s (flip_cube' h.1 i) i w⟫_ℂ‖ ≤ 50000*R / ((supIdx (w-z):ℝ)+1)^4 := by
  let k := supIdx (w-z)
  by_cases hk : k ≤ 2
  · rw [s.gram_even]; refine tri_small hk (h.nonneg s) fun n hn => ?_
    rw [pairedCorrelation,two_mul R]
    exact (norm_add_le _ _).trans (add_le_add (h.discr_le s i _ _ n hn) ((h.reflect i).discr_le s i _ _ n hn))
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => ((w-z).1 j).natAbs)
  change k = (w.1 j - z.1 j).natAbs at hj
  have hi : i ≠ j := by
    rintro rfl; rw [show w.1 i = 0 from w.2, show z.1 i = 0 from z.2] at hj; omega
  by_cases hp : w.1 j - z.1 j = (k:ℤ)
  · rw [s.gram_even]; exact h.large s i j hi k (by omega) z w hp
  · rw [← RCLike.norm_conj, map_add, inner_conj_symm, inner_conj_symm, s.gram_even]
    exact h.large s i j hi k (by omega) w z (by omega)

/-! ## Arbitrary lattice displacements

Choose a largest coordinate and split the spare axial distance between
the two classes. The Hilbert-space Cauchy–Schwarz inequality then gives
the desired bound for the mixed correlation. -/

section
open SmearingFilter
variable {S : ℝ}

lemma power_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {i : Fin 4} (a : Axis i E) (x y : E) {n t : ℕ} (ht : 2*n ≤ t) : ‖⟪x, (a.T^t) y⟫_ℂ‖ ≤ ‖(a.T^n) x‖ * ‖(a.T^n) y‖ := by
  have he : ⟪x, (a.T^t) y⟫_ℂ = ⟪(a.T^n) x, (a.T^(t-n)) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ((IsSelfAdjoint.of_nonneg a.h0).pow n).star_eq, ← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (a.norm_antitone y (show n ≤ t-n by omega)) (norm_nonneg _))

lemma Bound.scaled (h : Bound ν r A R) (s : SiteData ν) (he : IsErgodicState ν)
    (hc : (∫ U, A U ∂ν.1) = 0) (i : Fin 4) (z : orthLattice i) (t : ℕ) (ht : 0 < t) :
    ‖((s.ax i).T^((2*(r:ℕ))*(t/(4*(r:ℕ))))) (vec ν h.1 i z)‖^2 ≤ spectralRateFn ((r:ℝ)/t) * R := by
  let n := t/(4*(r:ℕ)); let N := (2*(r:ℕ))*n
  have hv := (s.orbit h.1 i).map (P := (s.ax i).T^N) fun j hj m => ((s.ax i).hc j hj m).pow_left N
  change ‖((s.ax i).T^N) (vec ν h.1 i z)‖^2 ≤ _; rw [(hv.drift_many z 0 (supIdx z) (by simp)).1]
  have hrt : (t:ℝ) < (n+1:ℝ) * (4*(r:ℝ)) := by
    have h' : t < (n+1)*(4*(r:ℕ)) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self n)
    exact_mod_cast h'
  have hr : 0 < (r:ℝ) := by positivity
  have ht' : 0 < (t:ℝ) := by positivity
  unfold spectralRateFn spectralRateConst
  have hrn : 1 / (4 * ((n:ℝ) + 1)) ≤ (r:ℝ) / t := by apply (div_le_div_iff₀ (by positivity) ht').mpr; linarith
  have hR := h.nonneg s
  have hdec := (s.orbit h.1 i).paired_decay (s.orbit (flip_cube' h.1 i) i)
    (b := 2 * (r:ℕ)) (by positivity) (50000*R) (by positivity) (h.gram s i) (s.vanish he h.1 hc i) n
  refine hdec.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrn 2) (by positivity)) hR))
  field_simp; linarith

lemma Bound.cross (hA : Bound ν r A R) (hB : Bound ν r B S) (s : SiteData ν)
    (he : IsErgodicState ν) (hc : (∫ U, A U ∂ν.1) = 0) (hd : (∫ U, B U ∂ν.1) = 0) (i : Fin 4) (t : ℕ)
    (ht : 0 < t) (z : orthLattice i) : ‖corr ν A B ((t+2*(r:ℕ)) • axisStep (a:ℝ) i + transversePoint a z)‖ ≤
    spectralRateFn ((r:ℝ)/t) * R ^ (1/2:ℝ) * S ^ (1/2:ℝ) := by
  let n := t/(4*(r:ℕ))
  have hnt : 2*((2*(r:ℕ))*n) ≤ t := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have ha := hA.reflect i
  have hfa : (∫ U, flip i A U ∂ν.1) = 0 := (integral_symm s.refl s.rp hA.1.1 (flipElem i)).trans hc
  have hmat := s.mat_T ha.1 hB.1 i t 0 z; rw [pt_zero,sub_zero,flip_flip] at hmat
  rw [← hmat, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; refine (power_split (s.ax i) _ _ hnt).trans ?_
  have hR := hA.nonneg s; have hS := hB.nonneg s
  have hpos : 0 ≤ spectralRateFn ((r:ℝ)/t) := by unfold spectralRateFn spectralRateConst; positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hR,Real.sq_sqrt hS]
  exact (mul_le_mul (ha.scaled s he hfa i 0 t ht) (hB.scaled s he hd i z t ht)
    (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma Bound.all_offsets (hA : Bound ν r A R) (hB : Bound ν r B S) (s : SiteData ν) (he : IsErgodicState ν) (hc : (∫ U,
    A U ∂ν.1) = 0) (hd : (∫ U, B U ∂ν.1) = 0) (y : LatticePoint (a:ℝ)) (hy : 1 ≤ scaledCubeSeparation r y) :
    ‖corr ν A B y‖ ≤ spectralRateFn ((r:ℝ)/scaledCubeSeparation r y) * R ^ (1/2:ℝ) * S ^ (1/2:ℝ) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |y.1 i|)
  obtain ⟨m,z,hz⟩ := exists_decomp y i
  have hmi : y.1 i = (m:ℝ) * (a:ℝ) := by rw [hz]; simp [axisStep,pt_self]
  have ht' : scaledCubeSeparation r y = (m.natAbs:ℝ) - 2*(r:ℝ) := by
    rw [scaledCubeSeparation,GibbsAtFixedSpacing.linfNorm,hi,hmi,abs_mul,abs_of_pos a.2,
      mul_div_cancel_right₀ _ a.2.ne',Nat.cast_natAbs,Int.cast_abs]
  rw [ht'] at hy; have hn : 1+2*(r:ℕ) ≤ m.natAbs := by exact_mod_cast (le_sub_iff_add_le.mp hy)
  let t := m.natAbs - 2*(r:ℕ)
  have ht : 0 < t := by unfold t; omega
  have hm : t+2*(r:ℕ) = m.natAbs := by unfold t; omega
  have heq : scaledCubeSeparation r y = (t:ℝ) := by
    rw [ht']; simp [t, Nat.cast_sub (show 2*(r:ℕ) ≤ m.natAbs by omega)]
  rw [heq]; by_cases h : 0 ≤ m
  · rw [hz,← show ((t+2*(r:ℕ):ℕ):ℤ)=m by omega, natCast_zsmul]; exact hA.cross hB s he hc hd i t ht z
  · have he' : ((t+2*(r:ℕ):ℕ):ℤ) = -m := by omega
    have hy' : -y = (t+2*(r:ℕ)) • axisStep (a:ℝ) i + transversePoint a (-z) := by
      rw [hz, ← natCast_zsmul, he',neg_smul,neg_add]; congr 1
      apply Subtype.ext; funext j; simp [transversePoint,latticePointOf]
    rw [corr_swap s.rp hA.1.1 hB.1.1, RCLike.norm_conj, hy', mul_right_comm]
    exact hB.cross hA s he hd hc i t ht (-z)
end

/-! ## The estimates needed for passing to the continuum

Centering only decreases the reflected squared norms. The maximum of
the finitely many uncentered norms is exactly the reflection size used
in passing to limits of the tuples. -/

open CoarseStepsInverseSquare (axisReflectObs)

lemma SiteData.centered_bound (s : SiteData ν) (hA : InCube r A) :
    Bound ν r (ctr ν A) (scaledCubeReflectionSize a.2 ν.1 r A) := by
  refine ⟨sub_constant hA _, fun g i => ?_⟩
  let X := axisReflectObs g A; have hX : IsBoundedObservable X := (flip_cube hA g).1
  have hflip : flip i (ctr ν X) = ctr ν (flip i X) := act_ctr s.refl s.rp hX (flipElem i)
  have hmean : (∫ U, flip i X U ∂ν.1) = (∫ U, X U ∂ν.1) := integral_symm s.refl s.rp hX (flipElem i)
  rw [act_ctr s.refl s.rp hA.1 g]; change (corr ν (flip i (ctr ν X)) (ctr ν X) _).re ≤ _
  rw [hflip,corr_ctr (A := flip i X) s.rp (flip_cube' (flip_cube hA g) i).1 hX,hmean,Complex.sub_re,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  exact (sub_le_self _ (Complex.normSq_nonneg _)).trans <|
    (isGreatest_scaledCubeReflectionSize a.2 ν.1 r A).2 ⟨(i,g),rfl⟩

theorem singleLatticeInputs_holds (hc : CoordinatePictureOperators) (hp : CoarseStepFivePointBound)
    (hr : ReflectionPositivityGivesReflectionInvariance.Statement) : singleLatticeInputs := by
  intro a ha ν hν; let : IsProbabilityMeasure ν.1 := ν.2
  have rp {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a) := reflectionPositive (a := ⟨a,ha⟩) hν hQ
  have s : SiteData (a := ⟨a,ha⟩) ν := ⟨hν, hr, fun i => hc ⟨a,ha⟩ i ν.1 ⟨hν.1, fun _ => rp _⟩,
      fun i j hj => (hp ⟨a,ha⟩ i j hj.symm ν.1 ⟨hν.1, fun _ => rp _, fun _ => rp _⟩).1⟩
  intro he r A hA B hB y hy
  have h := (s.centered_bound hA).all_offsets (s.centered_bound hB) s he
    (integral_ctr (a := ⟨a,ha⟩) ν hA.1) (integral_ctr (a := ⟨a,ha⟩) ν hB.1) y hy
  rwa [corr_ctr (a := ⟨a,ha⟩) hν hA.1 hB.1] at h
end YangMills.Construction.LatticeCorrelations
end
