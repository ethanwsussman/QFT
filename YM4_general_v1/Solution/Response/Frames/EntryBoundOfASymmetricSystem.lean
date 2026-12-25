import Solution.Polymers.LowOrderPartitionSums  import Solution.Minimizers.Chains.BoundedDifferences  import Mathlib.Analysis.CStarAlgebra.Matrix  import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order  import Mathlib.Analysis.Matrix.Order  import Mathlib.Data.List.OfFn  set_option autoImplicit false
namespace YangMills.Construction.LatticeCohomology
def FlatConnectionIsPureGauge : Prop := ∀ (G : Type) [Group G] (U : (Fin 4 → ℤ) → Fin 4 → G), (∀ x μ ν, μ < ν → U x μ * U (x + Pi.single μ 1) ν = U x ν * U (x + Pi.single ν 1) μ) → ∃ g : (Fin 4 → ℤ) → G, ∀ x i, U x i = g x * (g (x + Pi.single i 1))⁻¹
/-- A flat connection lifts coordinate translations to commuting permutations. -/ theorem flatConnection_isPureGauge : FlatConnectionIsPureGauge := fun G _ U hU => by
  let e (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
  let T (i : Fin 4) : Equiv.Perm ((Fin 4 → ℤ) × G) := {
      toFun := fun p => (p.1 + e i, p.2 * U p.1 i), invFun := fun p => (p.1 - e i, p.2 * (U (p.1 - e i) i)⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have commute (i j : Fin 4) (h : i ≠ j) : Commute (T i) (T j) := (by apply Equiv.ext; rintro ⟨x,g⟩; have square : U x j * U (x + e j) i = U x i * U (x + e i) j := (lt_or_gt_of_ne h).elim (fun hij => (hU x i j hij).symm) (hU x j i); exact Prod.ext (add_right_comm x _ _) (by exact show g * U x j * U (x + e j) i = g * U x i * U (x + e i) j by rw [mul_assoc, square, mul_assoc])); have pairs (s : Finset (Fin 4)) (x : Fin 4 → ℤ) : (s : Set (Fin 4)).Pairwise (Function.onFun Commute fun i => T i ^ x i) := fun i _ j _ h => (commute i j h).zpow_zpow _ _; let path (s : Finset (Fin 4)) (x : Fin 4 → ℤ) := s.noncommProd (fun i => T i ^ x i) (pairs s x); have shift (i : Fin 4) (p : (Fin 4 → ℤ) × G) (k : ℤ) : ((T i ^ k) p).1 = p.1 + Pi.single i k := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, (Commute.zpow_self _ _).eq, Equiv.Perm.mul_apply]; change ((T i ^ (n : ℤ)) p).1 + e i = _; rw [ih, Pi.single_add, add_assoc]
    | pred n ih => rw [zpow_sub, zpow_one, ((Commute.zpow_self _ _).inv_right).eq, Equiv.Perm.mul_apply]; change ((T i ^ (-(n : ℤ))) p).1 - e i = _; rw [ih, Pi.single_sub, add_sub_assoc]
  have fst (x : Fin 4 → ℤ) (s : Finset (Fin 4)) : (path s x (0, 1)).1 = ∑ i ∈ s, Pi.single i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [path, Finset.noncommProd_empty]
    | @insert i s hi ih => unfold path at ih ⊢; rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, Equiv.Perm.mul_apply, shift, ih, Finset.sum_insert hi, add_comm]
  let P (x : Fin 4 → ℤ) := path Finset.univ x (0, 1); have vertex (x) : (P x).1 = x := (fst x _).trans (Finset.univ_sum_single x); refine ⟨fun x => (P x).2⁻¹, fun x i => ?_⟩
  change U x i = (P x).2⁻¹ * (P (x + e i)).2⁻¹⁻¹; rw [(show P (x + e i) = T i (P x) by
    have split (z : Fin 4 → ℤ) : P z = (T i ^ z i) (path (Finset.univ.erase i) z (0, 1)) := by exact congrArg (fun p : Equiv.Perm ((Fin 4 → ℤ) × G) => p (0, 1)) (Finset.mul_noncommProd_erase _ (Finset.mem_univ i) _ (pairs _ z) (pairs _ z)).symm
    rw [split, (show path (Finset.univ.erase i) (x + e i) = path (Finset.univ.erase i) x by
      exact Finset.noncommProd_congr rfl (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1]) _), split x]
    simp only [e, Pi.add_apply, Pi.single_eq_same, add_comm (x i), zpow_add, zpow_one, Equiv.Perm.mul_apply]), inv_inv]
  change U x i = (P x).2⁻¹ * ((P x).2 * U (P x).1 i); rw [vertex, inv_mul_cancel_left]
end YangMills.Construction.LatticeCohomology  namespace YangMills.Construction.AbelianSecondOrder
abbrev Offset : Type := Fin 4 → ℤ
noncomputable def latticeStep (i : Fin 4) : Offset := Pi.single i 1
end YangMills.Construction.AbelianSecondOrder  namespace YangMills.Construction.Analytic
def HolomorphicFixedPointProperty : Prop := ∀ (m k : ℕ) (N : Seminorm ℝ (Fin m → ℂ)) (Φ : (Fin m → ℂ) × (Fin k → ℂ) → (Fin m → ℂ)) (U : Set (Fin k → ℂ)) (R : ℝ), 0 < R → IsOpen U → (∀ t, N t = 0 → t = 0) → (∀ z ∈ U, ∀ t, N t ≤ R → AnalyticAt ℂ Φ (t, z)) → (∀ z ∈ U, N (Φ (0, z)) ≤ R / 4) → (∀ z ∈ U, ∀ t t', N t ≤ R → N t' ≤ R → N (Φ (t, z) - Φ (t', z)) ≤ (1 / 2) * N (t - t')) → ∃ p : (Fin k → ℂ) → (Fin m → ℂ), ∀ z ∈ U, AnalyticAt ℂ p z ∧ Φ (p z, z) = p z ∧ N (p z) ≤ R ∧ ∀ C : Set (Fin m → ℂ), IsClosed C → 0 ∈ C → (∀ t ∈ C, N t ≤ R → Φ (t, z) ∈ C) → p z ∈ C
end YangMills.Construction.Analytic  section  universe u  namespace YangMills.Construction.Conventions
noncomputable def signedConj (s : ℤˣ) (z : ℂ) : ℂ := if s = 1 then z else starRingEnd ℂ z
noncomputable def signedConjFun {X : Type u} (s : ℤˣ) (f : X → ℂ) : X → ℂ := fun x => signedConj s (f x)
end YangMills.Construction.Conventions  end  section  open Filter Set Metric MeasureTheory  open scoped NNReal  namespace YangMills.Construction.ComplexAnalysis
open Complex in
/-- Shift a Fourier integral through a rectangle. The two vertical sides cancel by periodicity, for both the heat kernel and angular harmonics. -/ theorem integral_shift_of_periodic {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a b s : ℝ) (hp : ∀ z : ℂ, g (z + ((b - a : ℝ) : ℂ)) = g z) : (∫ t : ℝ in a..b, g t) = ∫ t : ℝ in a..b, g ((t : ℂ) + s * I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g a ((b : ℂ) + s * I) hg.differentiableOn
  have side : (∫ y : ℝ in (0 : ℝ)..s, g ((b : ℂ) + y * I)) = ∫ y : ℝ in (0 : ℝ)..s, g ((a : ℂ) + y * I) := by refine intervalIntegral.integral_congr fun y _ => ?_; rw [← hp ((a : ℂ) + y * I), Complex.ofReal_sub]; congr 1; ring
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_zero, zero_mul, neg_zero, add_zero, zero_add] at h; rw [side, add_sub_cancel_right] at h; exact sub_eq_zero.mp h
end YangMills.Construction.ComplexAnalysis  end  section  open Set  namespace YangMills.Construction.RegionSequence.TorusHodge
theorem sum_ordered_pairs (G : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ) : ∑ q, G q = G ⟨(0, 1), by decide⟩ + G ⟨(0, 2), by decide⟩ + G ⟨(0, 3), by decide⟩ +
      G ⟨(1, 2), by decide⟩ + G ⟨(1, 3), by decide⟩ + G ⟨(2, 3), by decide⟩ := by
  have hu : (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := (by decide); rw [hu]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
end YangMills.Construction.RegionSequence.TorusHodge  section  open scoped ComplexConjugate NNReal  noncomputable section  namespace YangMills.Construction  namespace EuclideanFunctionals.SpectralPoint
def spatialComplex (z : Fin 4 → ℂ) : Fin 3 → ℂ := fun j => z j.castSucc
def coneMargin (z : Fin 4 → ℂ) : ℝ := (z 3).re - ∑ j, |(spatialComplex z j).im|
def reflectConj (ζ : Fin 4 → ℂ) : Fin 4 → ℂ := Fin.snoc (α := fun _ => ℂ) (fun i => -conj (spatialComplex ζ i)) (conj (ζ 3))
def ofRealPoint (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (x i : ℂ)
end EuclideanFunctionals.SpectralPoint  namespace DirectSpectrum  open EuclideanFunctionals.SpectralPoint
abbrev Z := Fin 4 → ℂ
abbrev V := Fin 4 → ℝ
abbrev W := Fin 3 → ℝ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def axis (t : ℝ) : Z := ![0,0,0,t]
theorem axis_eq (t : ℝ) : axis t = ofRealPoint ![0,0,0,t] := by funext i; fin_cases i <;> simp [axis,ofRealPoint]
def spatial (x : V) : W := fun i => x i.castSucc
def five (T : ℝ≥0 → H →L[ℂ] H) (U : W → H →L[ℂ] H) (t : ℝ≥0) (j : Fin 3) := 1 - (4 : ℂ) • T t + T (2*t) + T t * U ((t:ℝ) • Pi.single j 1) + T t * U ((-(t:ℝ)) • Pi.single j 1)
structure Cone (C : Z → H →L[ℂ] H) : Prop where
  bound : ∀ z, 0 ≤ coneMargin z → ‖C z‖ ≤ 1
  add : ∀ x y : V, 0 ≤ x 3 → 0 ≤ y 3 → C (ofRealPoint x) * C (ofRealPoint y) = C (ofRealPoint x + ofRealPoint y)
  adj : ∀ x : V, 0 ≤ x 3 → star (C (ofRealPoint x)) = C (reflectConj (ofRealPoint x))
  zero : C 0 = 1
  damp : ∀ z t, 0 < t → t ≤ coneMargin z → ∀ v, ‖C z v‖ ≤ ‖C (axis t) v‖
  diff : ∀ z, 0 < coneMargin z → DifferentiableAt ℂ C z
end DirectSpectrum  end YangMills.Construction  end  end  end  noncomputable section  open scoped ComplexConjugate ComplexOrder  namespace YangMills.Construction
abbrev RealPlane : Type := EuclideanSpace ℝ (Fin 2)
namespace RealPlane
def unitX : RealPlane := !₂[1, 0]
def unitY : RealPlane := !₂[0, 1]
def openRightHalf : Set RealPlane := {v | 0 < v 0}
def reflectFirst (v : RealPlane) : RealPlane := !₂[-v 0, v 1]
end RealPlane  end YangMills.Construction  end  namespace YangMills.Construction
/-- Count objects labelled injectively by lattice sites in a translated box. -/ theorem finite_ncard_le_of_lattice_box {ι : Type*} {A : Set ι} (e : ι → Fin 4 → ℤ) (hinj : Set.InjOn e A) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (c : Fin 4 → ℝ) (hbox : ∀ p ∈ A, ∀ μ, |a * (e p μ : ℝ) - c μ| ≤ R) : A.Finite ∧ (A.ncard : ℝ) ≤ (2 * R / a + 1) ^ 4 := by
  let I := fun μ => Finset.Icc ⌈(c μ - R) / a⌉ ⌊(c μ + R) / a⌋; let Y := Fintype.piFinset I
  have hmap : Set.MapsTo e A (Y : Set (Fin 4 → ℤ)) := @fun p hp => Fintype.mem_piFinset.mpr fun μ => by obtain ⟨hl, hu⟩ := abs_le.mp (hbox p hp μ); unfold I; rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ ha, le_div_iff₀ ha]; constructor <;> linarith
  refine ⟨Set.Finite.of_injOn hmap hinj Y.finite_toSet, ?_⟩; have hn := Set.ncard_le_ncard_of_injOn e (fun _ h => hmap h) hinj Y.finite_toSet; rw [Set.ncard_coe_finset] at hn; have hI (μ) : ((I μ).card : ℝ) ≤ 2 * R / a + 1 := (by unfold I; rw [Int.card_Icc]; rw [(fun (z : ℤ) => show (z.toNat : ℝ) = max (z : ℝ) 0 by exact_mod_cast Int.toNat_eq_max z), max_le_iff]; push_cast; have hwidth : (c μ + R) / a - (c μ - R) / a = 2 * R / a := (by ring); exact ⟨by linarith [Int.le_ceil ((c μ - R) / a), Int.floor_le ((c μ + R) / a)], by positivity⟩); refine (Nat.cast_le.mpr hn : (A.ncard : ℝ) ≤ Y.card).trans ?_; unfold Y; rw [Fintype.card_piFinset, Nat.cast_prod]; simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun μ => ((I μ).card : ℝ)) (g := fun _ => 2 * R / a + 1) (fun _ _ => Nat.cast_nonneg _) (fun μ _ => hI μ)
end YangMills.Construction  namespace YangMills.Construction.LimitSpaces.Ambient.LimitPassage  variable {q : ℕ}
theorem prod_comp_orderEmbOfFin (J : Finset (Fin q)) (g : Fin q → ℝ) : ∏ i, g (J.orderEmbOfFin rfl i) = ∏ l ∈ J, g l := by rw [← Finset.prod_coe_sort J g]; exact Fintype.prod_equiv (J.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl
end YangMills.Construction.LimitSpaces.Ambient.LimitPassage  namespace YangMills.Construction.SmearingFilter
noncomputable def spectralRateConst : ℝ := 10^16
noncomputable def spectralRateFn (u : ℝ) : ℝ := spectralRateConst * u ^ 2
end YangMills.Construction.SmearingFilter  section  open MeasureTheory Measure Classical  namespace YangMills.Construction.ProductCoordinates  variable {P S X : Type*} [MeasurableSpace X] (μ : P → Measure X) [∀ p, IsProbabilityMeasure (μ p)]
/-- Reindex independent coordinates injectively and push each marginal through its observation. -/ theorem map_infinitePi_readout {Y : Type*} [MeasurableSpace Y] {ι : S → P} (hι : Function.Injective ι) {g : S → X → Y} (hg : ∀ s, Measurable (g s)) : (infinitePi μ).map (fun f s => g s (f (ι s))) = infinitePi (fun s => (μ (ι s)).map (g s)) := by have h₁ : Measurable (fun (f : P → X) (s : S) => f (ι s)) := Measurable.of_eval fun s => measurable_pi_apply (ι s); have h₂ : Measurable (fun (f : S → X) (s : S) => g s (f s)) := Measurable.of_eval fun s => (hg s).comp (measurable_pi_apply s); change (infinitePi μ).map ((fun (f : S → X) s => g s (f s)) ∘ (fun (f : P → X) s => f (ι s))) = _; rw [← map_map h₂ h₁, map_infinitePi_infinitePi_of_inj (P := μ) hι, infinitePi_map_pi _ hg]
theorem infinitePi_sumElim_preserving {A B Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] : MeasurePreserving (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z)) ((infinitePi fun _ : A => ν).prod (infinitePi fun _ : B => ν)) (infinitePi fun _ : A ⊕ B => ν) := by
  have hel : Measurable (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z)) := Measurable.of_eval fun | .inl a => (measurable_pi_apply a).comp measurable_fst | .inr b => (measurable_pi_apply b).comp measurable_snd
  refine ⟨hel, Measure.eq_infinitePi _ fun s t ht => ?_⟩; rw [Measure.map_apply hel (.pi s.countable_toSet ht)]
  have : (fun p : (A → Z) × (B → Z) => (Sum.elim p.1 p.2 : A ⊕ B → Z)) ⁻¹'
      ((s : Set (A ⊕ B)).pi t) = ((s.toLeft : Set A).pi (t ∘ Sum.inl)) ×ˢ ((s.toRight : Set B).pi (t ∘ Sum.inr)) := by ext ⟨f, g⟩; simp [Set.mem_pi, Sum.forall]
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (t := t ∘ Sum.inl) (fun _ hi => ht _ (Finset.mem_toLeft.mp hi)), Measure.infinitePi_pi _ (t := t ∘ Sum.inr) (fun _ hi => ht _ (Finset.mem_toRight.mp hi))]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
  rw [Finset.prod_disjSum]; rfl
-- Weighted
end YangMills.Construction.ProductCoordinates  end  namespace YangMills.Construction.FactorialGrowth
theorem scaled_pow_le (C V : ℝ) {d : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hd : 0 < d) (n p : ℕ) : (C * V * ((n : ℝ) / d) ^ p) ^ n ≤ (Real.exp p * C * d ^ (-(p : ℤ)) * V) ^ n * (n.factorial : ℝ) ^ p := by
  have hfac : (0 : ℝ) < n.factorial := (by exact_mod_cast n.factorial_pos); have hnn := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n); have hexp : Real.exp (n : ℝ) ^ p = Real.exp (p : ℝ) ^ n := (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm]); let A := C * d ^ (-(p : ℤ)) * V; have hbase : C * V * ((n : ℝ) / d) ^ p = A * (n : ℝ) ^ p := (by dsimp only [A]; rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring); rw [hbase, mul_pow, ← pow_mul, Nat.mul_comm p n, pow_mul]
  calc _ ≤ A ^ n * (Real.exp (n : ℝ) * n.factorial) ^ p := by gcongr
       _ = _ := by rw [show Real.exp (p : ℝ) * C * d ^ (-(p : ℤ)) * V = Real.exp (p : ℝ) * A by dsimp only [A]; ring, mul_pow (Real.exp (p : ℝ)), mul_pow (Real.exp (n : ℝ)), hexp]; ring
theorem truncated_zpow_neg (d : ℝ) (hd : 0 < d) (p : ℕ) : min d 1 ^ (-(p : ℤ)) = max 1 (d ^ (-(p : ℤ))) := by have hp : -(p : ℤ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _); rcases le_total d 1 with h | h; · { rw [min_eq_left h, max_eq_right (one_le_zpow_of_nonpos₀ hd h hp)] }; · { rw [min_eq_right h, max_eq_left (zpow_le_one_of_nonpos₀ h hp), one_zpow] }
end YangMills.Construction.FactorialGrowth  section  open MeasureTheory  namespace YangMills.Construction.Measurability.FactorThroughMap
def Claim : Prop := ∀ (S Y : Type) (mY : MeasurableSpace Y) (f : S → Y) (g : S → ℂ), Measurable[mY.comap f] g → (∃ h : Y → ℂ, Measurable h ∧ g = h ∘ f) ∧ ∀ c : ℝ, 0 ≤ c → (∀ s, ‖g s‖ ≤ c) → ∃ h : Y → ℂ, Measurable h ∧ g = h ∘ f ∧ ∀ y, ‖h y‖ ≤ c
theorem claim_holds : Claim := fun S Y mY f g hg => by
  obtain ⟨φ, hφ, hgφ⟩ := hg.exists_eq_measurable_comp; refine ⟨⟨φ, hφ, hgφ⟩, fun c hc hbound => ?_⟩; classical
  refine ⟨fun y => if ‖φ y‖ ≤ c then φ y else 0, (Measurable.ite (measurableSet_le hφ.norm measurable_const) hφ measurable_const), ?_, fun y => ?_⟩
  · funext s; have hs : ‖φ (f s)‖ ≤ c := by simpa [hgφ] using hbound s
    show g s = if ‖φ (f s)‖ ≤ c then φ (f s) else 0
    rw [if_pos hs, hgφ]; rfl
  · dsimp only; split_ifs with hy
    · { exact hy }; · { simpa using hc }
end YangMills.Construction.Measurability.FactorThroughMap  end  namespace YangMills.Construction.FiniteInversePowerSums
theorem rpow_neg_half_eq_inv_sqrt {u : ℝ} (hu : 0 < u) : u ^ (-(1 / 2) : ℝ) = (Real.sqrt u)⁻¹ := by rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
theorem rpow_neg_three_halves_eq_inv_mul_inv_sqrt {x : ℝ} (hx : 0 < x) : x ^ (-(3 / 2) : ℝ) = x⁻¹ * (Real.sqrt x)⁻¹ := by rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hx, Real.rpow_neg_one, rpow_neg_half_eq_inv_sqrt hx]
theorem sub_mul_rpow_le_rpow_sub_rpow {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : (v - u) / 2 * v ^ (-(3 / 2) : ℝ) ≤ u ^ (-(1 / 2) : ℝ) - v ^ (-(1 / 2) : ℝ) := by
  have hv := hu.trans_le huv; rw [rpow_neg_three_halves_eq_inv_mul_inv_sqrt hv, rpow_neg_half_eq_inv_sqrt hu, rpow_neg_half_eq_inv_sqrt hv]
  -- Clearing denominators leaves the square of the difference of the roots.
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (Real.sqrt v - Real.sqrt u)) (show 0 ≤ 2 * Real.sqrt v + Real.sqrt u by positivity), congrArg (· * Real.sqrt u) (Real.sq_sqrt hu.le), congrArg (· * Real.sqrt u) (Real.sq_sqrt hv.le), congrArg (· * Real.sqrt v) (Real.sq_sqrt hv.le)]
theorem sum_rpow_neg_three_halves_le {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) (t : ℕ) : ∑ i ∈ Finset.range t, (A + lam * ((i : ℝ) + 1)) ^ (-(3 / 2) : ℝ) ≤ 2 / lam * (A ^ (-(1 / 2) : ℝ) - (A + lam * t) ^ (-(1 / 2) : ℝ)) := by have hsum := Finset.sum_range_sub' (fun i : ℕ => (A + lam * i) ^ (-(1 / 2) : ℝ)) t; simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, add_zero] at hsum; rw [← hsum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_; have h := sub_mul_rpow_le_rpow_sub_rpow (by positivity : 0 < A + lam * i) (show A + lam * i ≤ A + lam * ((i : ℝ) + 1) by linarith); rw [show A + lam * ((i : ℝ) + 1) - (A + lam * i) = lam by ring] at h; rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith only [h]
theorem sum_rpow_le_of_linear_descent {x : ℕ → ℝ} {lam c₅ : ℝ} {t : ℕ} (hlam : 0 < lam) (hx : 0 < x t) (hc : 2 * c₅ ≤ x t) (hs : ∀ i ≤ t, lam * ((t : ℝ) - i) - c₅ ≤ x i - x t) : ∑ j ∈ Finset.range t, x j ^ (-(3 / 2) : ℝ) ≤ 6 / lam * x t ^ (-(1 / 2) : ℝ) := by
  -- Absorb the offset into the starting point of the comparison progression.
  -- The factor nine gives the desired factor three after taking square roots.
  let A := x t / 9; have hA : 0 < A := (by unfold A; positivity); rw [← Finset.sum_range_reflect (fun j => x j ^ (-(3 / 2) : ℝ)) t]; refine le_trans (b := ∑ i ∈ Finset.range t, (A + lam * ((i : ℝ) + 1)) ^ (-(3 / 2) : ℝ)) (Finset.sum_le_sum (by intro i hi; have hi' := Finset.mem_range.mp hi; have h := hs (t - 1 - i) (by omega); rw [Nat.cast_sub (by omega : i ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold A; linarith) (by norm_num))) ?_
  refine (sum_rpow_neg_three_halves_le hlam hA t).trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_); rw [rpow_neg_half_eq_inv_sqrt hA, rpow_neg_half_eq_inv_sqrt hx]; unfold A; rw [Real.sqrt_div hx.le, show Real.sqrt 9 = 3 by norm_num, inv_div]; exact le_of_eq (by ring)
theorem mul_rpow_neg_reciprocal_le_of_pow_le {m : ℕ} (hm : 0 < m) {a x b : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hb : 0 < b) (h : (a / b) ^ m ≤ x) : a * x ^ (-(1 / (m : ℝ))) ≤ b := by have hr : a / b ≤ x ^ ((m : ℝ)⁻¹) := (Real.le_rpow_inv_iff_of_pos (div_nonneg ha hb.le) hx.le (Nat.cast_pos.2 hm)).2 (by simpa only [Real.rpow_natCast] using h); rw [one_div, Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]; simpa only [mul_comm] using (div_le_iff₀ hb).1 hr
theorem mul_rpow_neg_half_le_quarter {x Cs lam : ℝ} (hCs : 0 ≤ Cs) (hlam : 0 < lam) (hx0 : 0 < x) (hx : (24 * Cs / lam) ^ 2 ≤ x) : Cs * (6 / lam * x ^ (-(1 / 2) : ℝ)) ≤ 1 / 4 := by
  have h : (Cs * (6 / lam) / (1 / 4)) ^ 2 ≤ x := by convert hx using 2 <;> ring
  simpa only [Nat.cast_ofNat, mul_assoc] using mul_rpow_neg_reciprocal_le_of_pow_le (m := 2) (by decide) (by positivity) hx0 (by norm_num) h
end YangMills.Construction.FiniteInversePowerSums  section  open MeasureTheory Set  namespace YangMills.Construction.FiniteCellQuadrature
theorem round_eq_iff {a : ℝ} (ha : 0 < a) (u : ℝ) (n : ℤ) : ⌊u / a + 1 / 2⌋ = n ↔ u ∈ Ico ((n : ℝ) * a - a / 2) ((n : ℝ) * a + a / 2) := by
  rw [Int.floor_eq_iff, mem_Ico, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ ha, div_lt_iff₀ ha]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
/-- Sum the error of constant approximations on disjoint cells of equal mass covering the support of an integrable function. -/ theorem abs_sum_sub_integral_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ} (hF : Integrable F μ) (s : Finset ι) (cell : ι → Set X) (g : ι → ℝ) {m δ : ℝ} (hm : 0 ≤ m) (hcell : ∀ i, MeasurableSet (cell i)) (hvol : ∀ i, μ (cell i) = ENNReal.ofReal m) (hd : Set.Pairwise (s : Set ι) (Function.onFun Disjoint cell)) (hs : ∀ x, F x ≠ 0 → x ∈ ⋃ i ∈ s, cell i) (hg : ∀ i ∈ s, ∀ x ∈ cell i, |g i - F x| ≤ δ) : |m * ∑ i ∈ s, g i - ∫ x, F x ∂μ| ≤ δ * m * s.card := by
  rw [(show ∫ x, F x ∂μ = ∑ i ∈ s, ∫ x in cell i, F x ∂μ by rw [← integral_biUnion_finset s (fun i _ => hcell i) hd fun _ _ => hF.integrableOn]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => Classical.byContradiction fun h => hx (hs x h)).symm), Finset.mul_sum, ← Finset.sum_sub_distrib, mul_comm _ (s.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_); obtain ⟨hv, hfin⟩ := (show μ.real (cell i) = m by rw [Measure.real, hvol, ENNReal.toReal_ofReal hm]), (show μ (cell i) < ⊤ by rw [hvol]; exact ENNReal.ofReal_lt_top); rw [← hv, ← smul_eq_mul, ← setIntegral_const, ← integral_sub (show IntegrableOn (fun _ => g i) (cell i) μ from integrableOn_const hfin.ne) hF.integrableOn, ← Real.norm_eq_abs]; exact norm_setIntegral_le_of_norm_le_const hfin fun x hx => by simpa only [Real.norm_eq_abs] using hg i hi x hx
end YangMills.Construction.FiniteCellQuadrature  end  section  open Filter Topology  namespace YangMills.Construction.Taylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Submodule ℝ F} in
theorem hasDerivAt_mem_of_eventually_mem (hS : IsClosed (S : Set F)) {f : ℝ → F} {a : ℝ} {d : F} (hd : HasDerivAt f d a) (hf : ∀ᶠ t in 𝓝 a, f t ∈ S) : d ∈ S := by refine hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) ?_; filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with t ht; rw [slope_def_module]; exact S.smul_mem _ (S.sub_mem ht hf.self_of_nhds)
end YangMills.Construction.Taylor  end  section  open Matrix  namespace YangMills.Construction.Orthogonal
noncomputable abbrev orthogonalGroupFour := Matrix.orthogonalGroup (Fin 4) ℝ
noncomputable def orthogonalAct {E : Type*} (Q : orthogonalGroupFour) (f : (Fin 4 → ℝ) → E) : (Fin 4 → ℝ) → E := fun x => f ((Q⁻¹ : orthogonalGroupFour).1 *ᵥ x)
end YangMills.Construction.Orthogonal  end  section  open scoped Classical  universe v  namespace YangMills.Construction.ClusterExpansion  namespace SymGraph  variable {V : Type v} [Fintype V]
def IsPartition (B : Finset (Finset V)) : Prop := (∀ b ∈ B, b.Nonempty) ∧ (B : Set (Finset V)).PairwiseDisjoint id ∧ B.biUnion id = Finset.univ
noncomputable def partitions (V : Type v) [Fintype V] : Finset (Finset (Finset V)) := Finset.univ.filter IsPartition
end SymGraph  end YangMills.Construction.ClusterExpansion  end  section  open MeasureTheory Set Filter Topology WeakDual  open scoped ComplexOrder NNReal InnerProductSpace  namespace YangMills.Construction.DirectSpectrum  variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped IsMulCommutative in
/-- Simultaneous coordinates for commuting normal operators. Positivity can be tested on characters, including for polynomial combinations of the given operators. -/ theorem calculus {J : Type} (A : J → H →L[ℂ] H) (hn : ∀ j, IsStarNormal (A j)) (hc : ∀ j k, Commute (A j) (A k)) : ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (Φ : C(X, ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (f : J → C(X, ℂ)), (∀ i, Φ (f i) = A i) ∧ Function.Injective Φ ∧ ∀ g, ∀ x : X, g x ∈ spectrum ℂ (Φ g) := by
  let S := StarAlgebra.adjoin ℂ (range A); let M := S.topologicalClosure; have hM : IsClosed (M : Set (H →L[ℂ] H)) := S.isClosed_topologicalClosure; have : IsMulCommutative S := StarAlgebra.isMulCommutative_adjoin ℂ (s := range A) (by rintro _ ⟨i, rfl⟩; exact hn i) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hc i j) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hn j).commute_star_right (hc i j)); have : IsMulCommutative M := S.isMulCommutative_topologicalClosure; let _ : CommCStarAlgebra M := {}; let B (i : J) : M := ⟨A i, S.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ _ (mem_range_self i))⟩; let G := gelfandStarTransform M; let Φ := M.subtype.comp G.symm.toStarAlgHom; exact ⟨characterSpace ℂ M, inferInstance, inferInstance, inferInstance, Φ, fun i => G (B i), fun i => (by change M.subtype (G.symm (G (B i))) = A i; rw [G.symm_apply_apply]; rfl), fun g h e => (G.symm.injective (Subtype.ext e)), fun g x => (by have hs := AlgHom.apply_mem_spectrum x (G.symm g); change G (G.symm g) x ∈ spectrum ℂ _ at hs; rwa [G.apply_symm_apply, StarSubalgebra.spectrum_eq (hS := hM)] at hs)⟩
end YangMills.Construction.DirectSpectrum  end  section  noncomputable section  open Set Filter Topology  open scoped ComplexOrder InnerProductSpace NNReal  open Asymptotics  open scoped ComplexConjugate  namespace YangMills.Construction.DirectSpectrum
/-- A nonzero positive semicharacter of the half-line has a single decay rate. A character annihilating time one annihilates every strictly positive time. -/ theorem heat (a : ℝ≥0 → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) (h₀ : a 0 = 1) (h : ∀ s t, a (s+t) = a s * a t) : (a 1 = 0 → ∀ t > 0, a t = 0) ∧ (a 1 ≠ 0 → ∀ t, a t = Real.exp (t * Real.log (a 1))) := by
  have hm : Antitone a := fun {s t} hst => by rw [← add_tsub_cancel_of_le hst, h]; exact mul_le_of_le_one_right (ha s).1 (ha _).2
  let χ : Multiplicative ℝ≥0 →* ℝ := { toFun := fun t => a t.toAdd, map_one' := h₀, map_mul' := fun s t => h s.toAdd t.toAdd }
  have hp (n : ℕ) (t : ℝ≥0) : a (n • t) = a t ^ n := map_pow χ (Multiplicative.ofAdd t) n
  constructor
  · intro hz t ht; obtain ⟨n,hn⟩ := exists_lt_nsmul ht (1 : ℝ≥0); have hz' := (hm hn.le).trans_eq hz; exact eq_zero_of_pow_eq_zero (show a t ^ n = 0 by rw [← hp]; exact le_antisymm hz' (ha _).1)
  intro hne t; have hp₁ := lt_of_le_of_ne (ha 1).1 hne.symm; have hp' (x : ℝ≥0) : 0 < a x := (by obtain ⟨n,hn⟩ := exists_lt_nsmul (one_pos : 0 < (1:ℝ≥0)) x; exact lt_of_lt_of_le (by rw [hp]; exact pow_pos hp₁ _) (hm hn.le)); let g : ℝ≥0 → ℝ := fun x => -Real.log (a x); have hg : Monotone g := fun x y hxy => neg_le_neg (Real.log_le_log (hp' _) (hm hxy)); have hgp (n : ℕ) (x : ℝ≥0) : g (n • x) = n * g x := (by simp only [g, hp, Real.log_pow, mul_neg]); have hg₁ : 0 ≤ g 1 := neg_nonneg.mpr (Real.log_nonpos (ha _).1 (ha _).2); have eq : g t = (t:ℝ) * g 1 := by by_contra hne; obtain ⟨n,hn⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hne)) (g 1); rw [nsmul_eq_mul] at hn; let m : ℕ := ⌊n • t⌋₊; have h₁ : m • (1 : ℝ≥0) ≤ n • t := (by simpa [m] using Nat.floor_le (show (0:ℝ≥0) ≤ n • t by positivity)); obtain ⟨h₂, hl⟩ := (show n • t < (m+1) • (1 : ℝ≥0) by simpa [m] using Nat.lt_floor_add_one (n • t)), hg h₁; have hu := hg h₂.le; rw [hgp, hgp] at hl hu; push_cast at hu; obtain ⟨h₃, h₄⟩ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h₁) hg₁, mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h₂.le) hg₁; simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one, mul_one, Nat.cast_add, Nat.cast_one] at h₃ h₄; rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul] at hn; exact (not_le.mpr hn) (abs_le.mpr ⟨by linarith, by linarith⟩)
  dsimp [g] at eq; rw [← Real.exp_log (hp' t), show Real.log (a t) = (t:ℝ) * Real.log (a 1) by linarith]
theorem phase (u : ℝ → ℂ) (hu : ∀ t, ‖u t‖ = 1) (h₀ : u 0 = 1) (h : ∀ s t, u (s+t) = u s * u t) {E : ℝ} (hE : 0 ≤ E) (hb : ∀ t > 0, Real.exp (-(t * E)) * ‖u t - 1‖ ^ 2 ≤ (1 - Real.exp (-(t * E))) ^ 2) : ∃ p : ℝ, |p| ≤ E ∧ ∀ t, u t = Complex.exp ((t * p : ℝ) * Complex.I) := by
  have hneg (s : ℝ) : ‖u (-s) - 1‖ = ‖u s - 1‖ := (by rw [← one_mul ‖_‖, ← hu s, ← norm_mul, mul_sub, ← h, add_neg_cancel, h₀, mul_one, norm_sub_rev]); have hb' (t : ℝ) : Real.exp (-(|t| * E)) * ‖u t - 1‖ ^ 2 ≤ (1 - Real.exp (-(|t| * E))) ^ 2 := by rcases lt_trichotomy t 0 with ht|ht|ht; · { simpa only [abs_of_neg ht, hneg] using hb (-t) (neg_pos.mpr ht) }; · { simp [ht,h₀] }; · { simpa only [abs_of_pos ht] using hb t ht }
  have hlim : Tendsto u (𝓝 0) (𝓝 1) := (by have he : Tendsto (fun t : ℝ => Real.exp (-(|t| * E))) (𝓝 0) (𝓝 1) := (by simpa using ((continuous_id.abs.mul (continuous_const (y := E))).neg.rexp.tendsto 0)); apply tendsto_iff_norm_sub_tendsto_zero.mpr; have hupp : Tendsto (fun t : ℝ => Real.sqrt ((1 - Real.exp (-(|t| * E))) ^ 2 / Real.exp (-(|t| * E)))) (𝓝 0) (𝓝 0) := (by simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub he).pow 2).div he one_ne_zero).sqrt); exact squeeze_zero (fun _ => norm_nonneg _) (fun t => Real.le_sqrt_of_sq_le ((le_div_iff₀' (Real.exp_pos _)).mpr (hb' t))) hupp); have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => by have hl : Tendsto (fun x => x - t) (𝓝 t) (𝓝 (0:ℝ)) := (by simpa using (tendsto_id (x := 𝓝 t)).sub_const t); change Tendsto u (𝓝 t) (𝓝 (u t)); simpa [Function.comp_def, ← h] using (hlim.comp hl).mul_const (u t)
  let f : C(ℝ, Circle) := ⟨fun t => ⟨u t, mem_sphere_zero_iff_norm.mpr (hu t)⟩, hc.subtype_mk _⟩; have hf : Circle.exp 0 = f 0 := (by rw [Circle.exp_zero]; exact Subtype.ext h₀.symm); obtain ⟨g, ⟨hg₀,hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf
  have he (x) : Circle.exp (g x) = f x := congrFun hg x
  let G : ℝ →+ ℝ := ⟨⟨g, hg₀⟩, fun t s => congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun x => g (t+x)) (g₂ := fun x => g t + g x) (by fun_prop) (by fun_prop)
    (funext fun x => by simp only [Function.comp_apply,Circle.exp_add,he]; exact Subtype.ext (h t x)) 0 (by simp [hg₀])) s⟩
  let p := g 1; have hp (t : ℝ) : u t = Complex.exp ((t*p : ℝ) * Complex.I) := (by rw [← show g t = t*p by simpa [G,p] using (map_real_smul G g.continuous t 1), ← Circle.coe_exp]; exact congrArg Subtype.val (congrFun hg t).symm); refine ⟨p, ?_, hp⟩; have hd' : HasDerivAt (fun t : ℝ => Real.exp (-(t*E))) (-E) 0 := by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const E).neg.exp)
  have h₁ := (show HasDerivAt u ((p:ℂ)*Complex.I) 0 by
    rw [funext hp]
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (p:ℂ)).mul_const Complex.I).cexp).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  obtain ⟨h₂, h₃⟩ := hd'.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ))), hd'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := le_of_tendsto_of_tendsto (h₃.mul (h₁.norm.pow 2)) (h₂.pow 2) (by
    filter_upwards [self_mem_nhdsWithin] with t ht; simp only [zero_add, h₀, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul, zero_mul, neg_zero, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg t⁻¹)])
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, zero_mul, neg_zero, Real.exp_zero, one_mul, neg_sq] at hh; exact (sq_le_sq₀ (abs_nonneg _) hE).mp hh
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
private lemma exp_remainder (w : ℂ) : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by simpa [Finset.sum_range_succ, sub_sub] using Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
theorem derivative (f : Z → C(X, ℂ)) (z : Z) (c : X → Z) (E : X → ℝ) (d : ℝ) (hd : 0 < d) (hc : ∀ x i, ‖c x i‖ ≤ E x) (hf : ∀ x, ‖f z x‖ ≤ Real.exp (-(d * E x))) (hg : ∀ i, Continuous fun x => f z x * c x i) (he : ∀ᶠ h : Z in 𝓝 0, ∀ x, f (z+h) x = f z x * Complex.exp (∑ i, h i * c x i)) : DifferentiableAt ℂ f z := by
  let g (i : Fin 4) : C(X, ℂ) := ⟨_,hg i⟩; let D : Z →L[ℂ] C(X, ℂ) := ∑ i, (ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).smulRight (g i); have hD (h : Z) (x : X) : D h x = f z x * (∑ i, h i * c x i) := by simp only [D, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  refine ⟨D, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (show 1 < 2 by decide)))⟩; rw [isBigO_iff]; refine ⟨16 * ((2:ℕ).factorial / (d/2)^2), ?_⟩; filter_upwards [he, (Metric.ball_mem_nhds (0:Z) (show 0 < d/8 by positivity))] with h hh hb; have hb' : ‖h‖ < d/8 := (by simpa using hb); simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]; refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_; let w := ∑ i, h i * c x i; have hp := (norm_nonneg _).trans (hc x 0); have hw : ‖w‖ ≤ 4 * ‖h‖ * E x := by exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖h‖ * E x) fun i _ => (by rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm h i) (hc x i) (norm_nonneg _) (norm_nonneg _))).trans (by simp [mul_assoc]))
  have he' : -(d * E x) + ‖w‖ ≤ -(d/2 * E x) := (by nlinarith [mul_le_mul_of_nonneg_right hb'.le hp]); rw [_root_.sub_apply, _root_.sub_apply, hh, hD]; rw [show f z x * Complex.exp (∑ i, h i * c x i) - f z x - f z x * (∑ i, h i * c x i) = f z x * (Complex.exp w - 1 - w) by unfold w; ring, norm_mul]; refine (mul_le_mul (hf x) (exp_remainder w) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  trans Real.exp (-(d * E x)) * ((4 * ‖h‖ * E x)^2 * Real.exp ‖w‖)
  · gcongr
  rw [show Real.exp (-(d * E x)) * ((4 * ‖h‖ * E x)^2 * Real.exp ‖w‖) = 16 * (E x ^ 2 * Real.exp (-(d * E x) + ‖w‖)) * ‖h‖ ^ 2 by rw [Real.exp_add]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (sq_nonneg _)).trans (ExponentialPowerBounds.pow_mul_exp_neg_le 2 (half_pos hd) hp)) (by norm_num)) (sq_nonneg _)
end YangMills.Construction.DirectSpectrum  end  open Set Filter Topology MeasureTheory  open scoped ComplexOrder ComplexConjugate InnerProductSpace NNReal  noncomputable section  namespace YangMills.Construction.DirectSpectrum  open EuclideanFunctionals.SpectralPoint  variable {X : Type} [TopologicalSpace X] [CompactSpace X]
/-- Characters for which the time-one multiplier vanishes are at infinite energy. Only real translations without damping can see them. -/
structure Data (X : Type) [TopologicalSpace X] where
  a : ℝ≥0 → C(X, ℂ)
  b : W → C(X, ℂ)
  a_nn : ∀ t x, (a t x).re ∈ Icc 0 1
  a_real : ∀ t x, ((a t x).re : ℂ) = a t x
  a_zero : ∀ x, a 0 x = 1
  a_add : ∀ t s x, a (t+s) x = a t x * a s x
  b_norm : ∀ w x, ‖b w x‖ = 1
  b_zero : ∀ x, b 0 x = 1
  b_add : ∀ u v x, b (u+v) x = b u x * b v x
  bound : ∀ t : ℝ≥0, ∀ j : Fin 3, ∀ x, (a t x).re * ‖b ((t:ℝ) • Pi.single j 1) x - 1‖ ^ 2 ≤ (1 - (a t x).re) ^ 2
namespace Data  open scoped Classical  variable (d : Data X)
def live : Set X := {x | (d.a 1 x).re ≠ 0}
def E (x : X) : ℝ := -Real.log (d.a 1 x).re
theorem E_nn (x : X) : 0 ≤ d.E x := neg_nonneg.mpr (Real.log_nonpos (d.a_nn _ _).1 (d.a_nn _ _).2)
theorem a_eq (x : X) (t : ℝ≥0) : (x ∉ d.live → 0 < t → (d.a t x).re = 0) ∧ (x ∈ d.live → (d.a t x).re = Real.exp (-((t:ℝ) * d.E x))) := by obtain ⟨hz,h⟩ := heat (fun s => (d.a s x).re) (fun s => d.a_nn s x) (by rw [d.a_zero]; rfl) (fun s r => by rw [d.a_add, ← d.a_real s, ← d.a_real r]; simp); exact ⟨fun hn => hz (not_not.mp hn) t, fun hp => by simpa [E] using h hp t⟩
theorem live_open : IsOpen d.live := isOpen_ne_fun (Complex.continuous_re.comp (d.a 1).continuous) continuous_const
theorem E_cont {x : X} (hx : x ∈ d.live) : ContinuousAt d.E x := (((Complex.continuous_re.comp (d.a 1).continuous).continuousAt.log hx).neg)
theorem exists_p (x : X) (j : Fin 3) : ∃ p : ℝ, |p| ≤ d.E x ∧ (x ∈ d.live → ∀ t : ℝ, d.b (t • Pi.single j 1) x = Complex.exp ((t*p : ℝ) * Complex.I)) := by
  refine if hx : x ∈ d.live then ?_ else ⟨0,by simpa using d.E_nn x,fun h => False.elim (hx h)⟩
  · obtain ⟨p,hp,he⟩ := phase (fun t => d.b (t • Pi.single j 1) x) (fun _ => d.b_norm _ x) (by rw [zero_smul, d.b_zero]) (fun s t => by rw [add_smul, d.b_add])
      (d.E_nn x) (fun t ht => by have h := d.bound ⟨t,ht.le⟩ j x; rw [(d.a_eq x ⟨t,ht.le⟩).2 hx] at h; exact h)
    exact ⟨p,hp,fun _ => he⟩
def p (x : X) (j : Fin 3) : ℝ := (d.exists_p x j).choose
theorem p_le (x : X) (j : Fin 3) : |d.p x j| ≤ d.E x := (d.exists_p x j).choose_spec.1
theorem p_cont {x : X} (hx : x ∈ d.live) (j : Fin 3) : ContinuousAt (fun y => d.p y j) x := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ t * d.E x < Real.pi := (by have h := ((continuous_id.mul (continuous_const (y := d.E x))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))); exact ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds (by simpa using Real.pi_pos)))).exists); let g := d.b (t • Pi.single j 1); have harg (y : X) (hy : y ∈ d.live) (h : t * d.E y < Real.pi) : (g y).arg = t * d.p y j := by have hp : |t * d.p y j| < Real.pi := (by rw [abs_mul, abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left (d.p_le y j) ht.le).trans_lt h); rw [show g y = _ from (d.exists_p y j).choose_spec.2 hy t]; exact Circle.arg_exp (neg_lt_of_abs_lt hp) (lt_of_abs_lt hp).le
  refine ((Complex.continuousAt_arg (show g x ∈ Complex.slitPlane by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,norm_ne_zero_iff.mp ((d.b_norm _ _).trans_ne one_ne_zero)⟩
    · rw [harg x hx he]
      exact ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (d.p_le x j)) ht.le).trans_lt he).ne) |>.comp g.continuous.continuousAt).div_const t).congr ?_
  filter_upwards [d.live_open.mem_nhds hx, ((d.E_cont hx).const_mul t).eventually (gt_mem_nhds he)] with y hy h using (div_eq_iff ht.ne').mpr ((harg y hy h).trans (mul_comm _ _))
def coeff (x : X) : Z := ![(d.p x 0 : ℂ) * Complex.I, (d.p x 1 : ℂ) * Complex.I, (d.p x 2 : ℂ) * Complex.I, -(d.E x : ℂ)]
theorem coeff_le (x : X) (i : Fin 4) : ‖d.coeff x i‖ ≤ d.E x := by fin_cases i <;> simp [coeff, d.p_le, abs_of_nonneg (d.E_nn x)]
theorem coeff_cont {x : X} (hx : x ∈ d.live) (i : Fin 4) : ContinuousAt (fun y => d.coeff y i) x := by have hp := d.p_cont hx; have hE := d.E_cont hx; fin_cases i <;> simp [coeff] <;> fun_prop
def f (z : Z) (x : X) : ℂ := if x ∈ d.live then Complex.exp (∑ i, z i * d.coeff x i) else 0
theorem f_le (z : Z) (x : X) : ‖d.f z x‖ ≤ Real.exp (-(coneMargin z * d.E x)) := by
  by_cases hx : x ∈ d.live; · { have hp (j : Fin 3) : -(z j.castSucc).im * d.p x j ≤ |(z j.castSucc).im| * d.E x := (le_abs_self _).trans (by rw [abs_mul,abs_neg]; gcongr; exact d.p_le x j); have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j; rw [← Finset.sum_mul] at h; rw [f, ite_eq_left hx, Complex.norm_exp, Real.exp_le_exp]; simp [Fin.sum_univ_four, Fin.sum_univ_three, coeff, coneMargin, spatialComplex] at h ⊢; linarith }; · { rw [f, ite_eq_right hx, norm_zero]; exact (Real.exp_pos _).le }
/-- Reserve half the damping for a multiplier of polynomial energy growth. -/ theorem damped_cont {z : Z} (hz : 0 < coneMargin z) (k : ℕ) (m : X → ℂ) (hm : ∀ x ∈ d.live, ContinuousAt m x) (hb : ∀ x, ‖m x‖ ≤ d.E x ^ k) : Continuous fun x => d.f z x * m x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_; by_cases hx : x ∈ d.live
  · have hc := d.coeff_cont hx; refine ContinuousAt.mul ((show ContinuousAt (fun y => Complex.exp (∑ i, z i * d.coeff y i)) x by fun_prop).congr ?_) (hm x hx); filter_upwards [d.live_open.mem_nhds hx] with y hy using (ite_eq_left hy).symm
  · let t : ℝ≥0 := ⟨coneMargin z / 2, (half_pos hz).le⟩; have ht : 0 < (t : ℝ) := half_pos hz; have h := ((Complex.continuous_re.comp (d.a t).continuous).tendsto x).const_mul ((k.factorial : ℝ) / (t : ℝ) ^ k); simp only [Function.comp_apply] at h; rw [(d.a_eq x t).1 hx ht, mul_zero] at h; unfold ContinuousAt; dsimp only; rw [show d.f z x = 0 from ite_eq_right hx, zero_mul]; refine squeeze_zero_norm (fun y => ?_) h; by_cases hy : y ∈ d.live
    · { rw [(d.a_eq y t).2 hy, norm_mul]; refine (mul_le_mul (d.f_le z y) (hb y) (norm_nonneg _) (Real.exp_pos _).le).trans ?_; rw [(show coneMargin z = (t : ℝ) + t from (add_halves _).symm), add_mul, neg_add, Real.exp_add, mul_right_comm, mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right (ExponentialPowerBounds.pow_mul_exp_neg_le k ht (d.E_nn y)) (Real.exp_pos _).le }; · { rw [show d.f z y = 0 from ite_eq_right hy, zero_mul, norm_zero]; exact mul_nonneg (by positivity) (d.a_nn t y).1 }
theorem f_cont {z : Z} (hz : 0 < coneMargin z) : Continuous (d.f z) := by simpa using d.damped_cont hz 0 (fun _ => 1) (fun _ _ => continuousAt_const) (by simp)
def symbol (z : Z) : C(X, ℂ) := if hz : 0 < coneMargin z then ⟨d.f z, d.f_cont hz⟩
  else d.a (Real.toNNReal (z 3).re) * d.b (fun j => (z j.castSucc).re)
theorem symbol_eq {z : Z} (hz : 0 < coneMargin z) (x : X) : d.symbol z x = d.f z x := by rw [symbol,dite_eq_left hz]; rfl
theorem diff {z : Z} (hz : 0 < coneMargin z) : DifferentiableAt ℂ d.symbol z := by
  apply derivative d.symbol z d.coeff d.E _ hz d.coeff_le; · { intro x; rw [d.symbol_eq hz]; exact d.f_le z x }; · { intro i; simp_rw [d.symbol_eq hz]; exact d.damped_cont hz 1 (fun y => d.coeff y i) (fun _ hy => d.coeff_cont hy i) (fun y => by simpa using d.coeff_le y i) }
  · filter_upwards [((show Continuous fun w => coneMargin (z+w) by unfold coneMargin spatialComplex; fun_prop).tendsto 0).eventually (lt_mem_nhds (by simpa using hz))] with w hw x; rw [d.symbol_eq hw, d.symbol_eq hz]
    by_cases hx : x ∈ d.live <;> simp [f,hx,add_mul,Finset.sum_add_distrib,Complex.exp_add]
end Data  end YangMills.Construction.DirectSpectrum  end  namespace YangMills.Construction.DirectSpectrum  open EuclideanFunctionals.SpectralPoint  variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]  namespace Data  variable (d : Data X)
theorem b_eq {x : X} (hx : x ∈ d.live) (v : W) : d.b v x = Complex.exp (∑ j, ((v j * d.p x j : ℝ) : ℂ) * Complex.I) := by
  have he : v 0 • Pi.single 0 (1:ℝ) + (v 1 • Pi.single 1 (1:ℝ) + v 2 • Pi.single 2 (1:ℝ)) = v := by funext i; fin_cases i <;> simp
  have h (j) := (d.exists_p x j).choose_spec.2 hx (v j)
  conv_lhs => rw [← he,d.b_add,d.b_add,h 0,h 1,h 2]
  simp [Fin.sum_univ_three, Complex.exp_add, mul_assoc,p]
theorem real_symbol (v : V) (hv : 0 ≤ v 3) : d.symbol (ofRealPoint v) = d.a (NNReal.mk (v 3) hv) * d.b (spatial v) := by
  by_cases ht : 0 < v 3
  case neg =>
    rw [symbol, dite_eq_right (by simpa [coneMargin, spatialComplex, ofRealPoint] using ht), show Real.toNNReal ((ofRealPoint v 3).re) = NNReal.mk (v 3) hv from Real.toNNReal_of_nonneg hv]
    rfl
  ext x; rw [d.symbol_eq (by simpa [coneMargin, spatialComplex, ofRealPoint] using ht), _root_.mul_apply, ← d.a_real]
  open Classical in exact if hx : x ∈ d.live then (by rw [f, ite_eq_left hx, (d.a_eq x _).2 hx, d.b_eq hx, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp [Fin.sum_univ_three,Fin.sum_univ_four,coeff,ofRealPoint,spatial]; ring) else (by rw [f, ite_eq_right hx, (d.a_eq x _).1 hx ht,Complex.ofReal_zero,zero_mul])
theorem norm_damped (z : Z) (t : ℝ≥0) (hz : t ≤ coneMargin z) (x : X) : ‖d.symbol z x‖ ≤ ‖d.a t x‖ := by
  by_cases hc : 0 < coneMargin z
  case neg =>
    rw [symbol, dite_eq_right hc, (show t = 0 from NNReal.coe_eq_zero.mp (le_antisymm (hz.trans (not_lt.mp hc)) t.2)), d.a_zero, norm_one, _root_.mul_apply, norm_mul, d.b_norm, mul_one, ← d.a_real, Complex.norm_real, Real.norm_of_nonneg (d.a_nn _ _).1]; exact (d.a_nn _ _).2
  rw [d.symbol_eq hc]; by_cases hx : x ∈ d.live
  · { rw [← d.a_real, Complex.norm_real, Real.norm_of_nonneg (d.a_nn _ _).1, (d.a_eq _ _).2 hx]; exact (d.f_le _ _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz (d.E_nn x)))) }; · { rw [f, ite_eq_right hx,norm_zero]; exact norm_nonneg _ }
end Data
private theorem norm_compare (Φ : C(X, ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (f g : C(X,ℂ)) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) (v : H) : ‖Φ f v‖ ≤ ‖Φ g v‖ := by have hp : 0 ≤ Φ (star g * g - star f * f) := map_nonneg Φ (sub_nonneg.mpr (show star f * f ≤ star g * g by intro x; change conj (f x) * f x ≤ conj (g x) * g x; rw [Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow]; exact_mod_cast pow_le_pow_left₀ (norm_nonneg _) (h x) 2)); rw [map_sub, sub_nonneg, map_mul, map_mul, map_star, map_star] at hp; exact (ContinuousLinearMap.norm_map_le_norm_map_iff_le (Φ f) (Φ g)).mpr hp v
noncomputable def spatialBack (x : V) : V := ![-x 0,-x 1,-x 2,x 3]
theorem build (T : ℝ≥0 → H →L[ℂ] H) (U : W → H →L[ℂ] H) (hT₀ : T 0 = 1) (hT : ∀ t s, T t * T s = T (t+s)) (hsa : ∀ t, IsSelfAdjoint (T t)) (hn : ∀ t, ‖T t‖ ≤ 1) (hU₀ : U 0 = 1) (hU : ∀ u v, U u * U v = U (u+v)) (hu : ∀ v, U v ∈ unitary (H →L[ℂ] H)) (hcom : ∀ v t, U v * T t = T t * U v) (h5 : ∀ t i, 0 ≤ five T U t i) : ∃ C, Cone C ∧ ∀ (v : V) (hv : 0 ≤ v 3), C (ofRealPoint v) = T (NNReal.mk (v 3) hv) * U (spatial v) := by
  let A : ℝ≥0 ⊕ W → H →L[ℂ] H := Sum.elim T U
  obtain ⟨X,τ,κ,hX,Φ,f,hΦ,hi,hs⟩ := calculus A (by
    rintro (i|i)
    · exact (hsa i).isStarNormal
    · exact isStarNormal_of_mem_unitary (hu i)) (by
    rintro (i|i) (j|j); · { exact (hT i j).trans ((congrArg T (add_comm i j)).trans (hT j i).symm) }; · { exact (hcom _ _).symm }; · { exact hcom _ _ }
    · exact (hU i j).trans ((congrArg U (add_comm i j)).trans (hU j i).symm))
  let a (t : ℝ≥0) := f (.inl t); let b (v : W) := f (.inr v); have ha (t) : Φ (a t) = T t := hΦ _; have hb (v) : Φ (b v) = U v := hΦ _; have has (t x) : a t x ∈ spectrum ℂ (T t) := ha t ▸ hs _ x; have hbs (v x) : b v x ∈ spectrum ℂ (U v) := hb v ▸ hs _ x; have hbar (t x) : ((a t x).re : ℂ) = a t x := ((hsa t).mem_spectrum_eq_re (has t x)).symm; have had (t s) : a (t+s) = a t * a s := hi (by rw [ha, map_mul,ha,ha,hT]); have hbd (v w) : b (v+w) = b v * b w := hi (by rw [hb, map_mul,hb,hb,hU]); have hba (v) : star (U v) = U (-v) := left_inv_eq_right_inv (hu v).1 (show U v * U (-v) = 1 by rw [hU,add_neg_cancel,hU₀]); have hbb (v x) : ‖b v x‖ = 1 := mem_sphere_zero_iff_norm.mp (Unitary.spectrum_subset_circle ⟨_,hu v⟩ (hbs v x)); obtain ⟨ha₀, hb₀⟩ := (hi (by rw [ha,hT₀,map_one]) : a 0 = 1), (hi (by rw [hb,hU₀,map_one]) : b 0 = 1); have hbneg (v) : b (-v) = star (b v) := hi (by rw [hb,map_star,hb,hba]); have hd (t : ℝ≥0) (j : Fin 3) (x : X) : (a t x).re * ‖b ((t:ℝ) • Pi.single j 1) x - 1‖ ^ 2 ≤ (1 - (a t x).re) ^ 2 := by
    let v := (t:ℝ) • Pi.single j (1 : ℝ); have h := hs (1 - (4:ℂ) • a t + a (2*t) + a t * b v + a t * b (-v)) x; rw [map_add,map_add,map_add,map_sub,map_smul,map_one,map_mul,map_mul,ha,ha,hb,hb] at h; have h5' := h5 t j; unfold five at h5'; rw [neg_smul] at h5'; have hp := (Complex.le_def.mp (spectrum_nonneg_of_nonneg h5' h)).1; rw [two_mul,had,hbneg] at hp; have him : (a t x).im = 0 := (congrArg Complex.im (hbar t x)).symm; simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply, _root_.one_apply,_root_.mul_apply,ContinuousMap.star_apply,smul_eq_mul] at hp; norm_num [Complex.mul_re, him] at hp; rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (hbb _ _)]; unfold v at hp; linarith
  let d : Data X := ⟨a,b,(fun (t : ℝ≥0) (x : X) => show (a t x).re ∈ Icc 0 1 by
    have hp : 0 ≤ T t := by have h := star_mul_self_nonneg (T (t/2)); rwa [(hsa _).star_eq,hT,add_halves] at h
    exact ⟨(Complex.le_def.mp (spectrum_nonneg_of_nonneg hp (has t x))).1, (Complex.le_def.mp ((CFC.le_one_iff (R := ℂ) _ (hsa t).isStarNormal).mp ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp (hn t)) _ (has t x))).1⟩),hbar,fun x => DFunLike.congr_fun ha₀ x, fun t s x => DFunLike.congr_fun
    (had t s) x, hbb, fun x => DFunLike.congr_fun hb₀ x, fun t s x => DFunLike.congr_fun (hbd t s) x,hd⟩
  let C (z : Z) := Φ (d.symbol z); have real (v : V) (hv : 0 ≤ v 3) : C (ofRealPoint v) = T (NNReal.mk (v 3) hv) * U (spatial v) := by unfold C; rw [d.real_symbol v hv, map_mul]; exact congrArg₂ (· * ·) (ha _) (hb _)
  refine ⟨C,⟨fun z hz => ((NonUnitalStarAlgHom.norm_apply_le Φ _).trans ((ContinuousMap.norm_le _ zero_le_one).mpr (fun x => by simpa only [d.a_zero, norm_one] using d.norm_damped z 0 hz x))), fun v w hv hw => (by have h : ofRealPoint v + ofRealPoint w = ofRealPoint (v+w) := (by funext i; simp [ofRealPoint]); rw [real v hv,real w hw,h,real (v+w) (add_nonneg hv hw),mul_assoc, ← mul_assoc (U _),hcom,mul_assoc (T _),hU,← mul_assoc,hT]; rfl), fun v hv => ?_, ?_, fun z t ht hz v => ?_, fun z hz => ?_⟩,real⟩
  · have h : reflectConj (ofRealPoint v) = ofRealPoint (spatialBack v) := by funext i; fin_cases i <;> simp [reflectConj,spatialComplex,ofRealPoint,spatialBack,Fin.snoc]
    rw [real v hv,h,real (spatialBack v) hv,star_mul,(hsa _).star_eq,hba,hcom,(show spatial (spatialBack v) = -spatial v by funext i; fin_cases i <;> rfl)]; rfl
  · rw [show (0:Z) = ofRealPoint 0 by ext; simp [ofRealPoint],real _ le_rfl]; change T 0 * U 0 = 1; rw [hT₀,hU₀,one_mul]
  · suffices h : C (axis t) = T (NNReal.mk t ht.le) by rw [h, ← ha]; exact norm_compare Φ _ _ (d.norm_damped z (NNReal.mk t ht.le) hz) v
    rw [axis_eq,real _ ht.le,show spatial ![(0:ℝ),0,0,t] = 0 by funext i; fin_cases i <;> rfl, hU₀,mul_one]; rfl
  · let L : C(X,ℂ) →L[ℂ] H →L[ℂ] H := Φ.toLinearMap.mkContinuous 1 fun g => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le Φ _
    exact L.differentiableAt.comp z (d.diff hz)
end YangMills.Construction.DirectSpectrum  end  noncomputable section  namespace FlatMode  open scoped InnerProductSpace ComplexConjugate Real Kronecker  open Finset  section  variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]  /-! A finite real-momentum fiber. The color is fixed and E is direction space. The low index carries a uniform fraction of the weight of the averaging operator. This also applies at zero momentum. -/
def ell (u : ι → E) : ℝ := Real.sqrt (∑ i, ‖u i‖^2)
def grad (d u : ι → E) : ℝ := Real.sqrt (∑ i, ‖d i‖^2 * ‖u i‖^2)
lemma ell_nonneg (u : ι → E) : 0 ≤ ell u := Real.sqrt_nonneg _
lemma ell_sq (u : ι → E) : ell u ^ 2 = ∑ i, ‖u i‖^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
lemma grad_nonneg (d u : ι → E) : 0 ≤ grad d u := Real.sqrt_nonneg _
lemma grad_sq (d u : ι → E) : grad d u ^ 2 = ∑ i, ‖d i‖^2 * ‖u i‖^2 := Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
variable [InnerProductSpace ℂ E]
def div (d u : ι → E) (i : ι) : ℂ := ⟪d i, u i⟫_ℂ
/-- A contraction with scalar row weights followed by component maps. -/ lemma sum_bound (r : ι → ℂ) (hr : ∑ i, ‖r i‖^2 ≤ 1) (s : Finset ι) (u : ι → E) (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (hu : ∀ i ∈ s, ‖u i‖^2 ≤ H i) : ‖∑ i ∈ s, r i • u i‖ ≤ Real.sqrt (∑ i, H i) := by
  have h₁ : ∑ i ∈ s, ‖r i‖^2 ≤ 1 := le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)) hr; have h₂ : ∑ i ∈ s, ‖u i‖^2 ≤ ∑ i, H i := (sum_le_sum hu).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hH i)); refine (norm_sum_le s _).trans ?_; simp only [norm_smul]; exact (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖r i‖) (fun i => ‖u i‖)).trans (by simpa only [Real.sqrt_one, one_mul] using mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
variable [DecidableEq ι]  /-! Coercivity estimates for a flat block. Each Bᵢ is the operation of averaging a straight segment on alias i. The scalar weight rᵢ contains the cube averages, dᵢ the four-dimensional fine gradient. -/
def coarse (r : ι → ℂ) (B : ι → E →ₗ[ℂ] E) (u : ι → E) : E := ∑ i, r i • B i (u i)
structure Block (j : ι) (d : ι → E) (r : ι → ℂ) (B : ι → E →ₗ[ℂ] E) (A : ℝ) : Prop where
  weights : ∑ i, ‖r i‖^2 ≤ 1
  contraction : ∀ i x, ‖B i x‖ ≤ ‖x‖
  lower : ∀ x, ‖x‖ ≤ A * ‖r j • B j x‖
  positive : 0 ≤ A
  commute : ∀ i, B i (d i) = B j (d j)
  high : ∀ i, i ≠ j → 1 ≤ ‖d i‖
variable {j : ι} {d : ι → E} {r : ι → ℂ} {B : ι → E →ₗ[ℂ] E} {A : ℝ}  /-! From the flat Fourier symbols to a depth-independent bound on the edge Schur form. E is a single color's direction space in a coarse momentum fiber. -/
/-- Separate the low alias. The same estimate controls the scalar ghost and the vector edge modes, with different upper bounds H for the high modes. -/ lemma low_high (u : ι → E) (P : ι → E → E) (hr : ∑ i, ‖r i‖^2 ≤ 1) (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖) (hA : 0 ≤ A) (hl : ‖u j‖ ≤ A * ‖r j • P j (u j)‖) (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (hh : ∀ i ∈ univ.erase j, ‖u i‖^2 ≤ H i) : ell u ≤ A * (‖∑ i, r i • P i (u i)‖ + Real.sqrt (∑ i, H i)) + Real.sqrt (∑ i, H i) := by let t := Real.sqrt (∑ i, H i); have ht : 0 ≤ t := Real.sqrt_nonneg _; have hx : ell u ^ 2 ≤ ‖u j‖^2 + t^2 := (by unfold t; rw [ell_sq, ← add_sum_erase _ _ (mem_univ j), Real.sq_sqrt (sum_nonneg fun i _ => hH i)]; exact add_le_add le_rfl ((sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hH i)))); have hu : ell u ≤ ‖u j‖ + t := (by nlinarith [norm_nonneg (u j), mul_nonneg (norm_nonneg (u j)) ht]); have he : ‖∑ i ∈ univ.erase j, r i • P i (u i)‖ ≤ t := sum_bound r hr _ _ H hH fun i hi => (pow_le_pow_left₀ (norm_nonneg _) (hP _ _) 2).trans (hh i hi); refine hu.trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left ?_ hA)) le_rfl); refine le_trans ?_ (add_le_add le_rfl he); rw [← add_sum_erase _ _ (mem_univ j)]; simpa using norm_sub_le (r j • P j (u j) + ∑ i ∈ univ.erase j, r i • P i (u i)) (∑ i ∈ univ.erase j, r i • P i (u i))
lemma Block.poincare (h : Block j d r B A) (u : ι → E) : ell u ≤ (A+1) * (‖coarse r B u‖ + grad d u) := by exact (low_high u (fun i => B i) h.weights h.contraction h.positive (h.lower (u j)) (fun i => ‖d i‖^2 * ‖u i‖^2) (fun _ => by positivity) (fun i hi => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (h.high _ (mem_erase.mp hi).1)))).trans (by change A * (‖coarse r B u‖ + grad d u) + grad d u ≤ _; linarith only [norm_nonneg (coarse r B u)])
end  /-! Explicit symbols for a normalized segment of m fine edges. -/
def seg (m : ℕ) (z : ℂ) := (∑ k ∈ range m, z^k) / (m : ℂ)
def ph (x : ℝ) := Complex.exp (Complex.I * x)
def slope (m : ℕ) (z : ℂ) := (m:ℂ) * (z-1)
section  variable {m : ℕ}
lemma seg_one [NeZero m] : seg m 1 = 1 := by simp [seg,(show (m:ℂ) ≠ 0 by exact_mod_cast (NeZero.ne m))]
lemma seg_slope [NeZero m] (z : ℂ) : seg m z * slope m z = z^m - 1 := by rw [seg, slope, ← mul_assoc, div_mul_cancel₀ _ (show (m:ℂ) ≠ 0 by exact_mod_cast (NeZero.ne m)), geom_sum_mul]
lemma seg_le {z : ℂ} (hz : ‖z‖ = 1) : ‖seg m z‖ ≤ 1 := by rw [seg,norm_div,Complex.norm_natCast]; exact div_le_one_of_le₀ ((norm_sum_le _ _).trans (by simp [norm_pow,hz])) (by positivity)
lemma ph_norm (x : ℝ) : ‖ph x‖ = 1 := by rw [ph,mul_comm,Complex.norm_exp_ofReal_mul_I]
lemma ph_pow (x : ℝ) : ph x ^ m = ph (m*x) := by rw [ph,← Complex.exp_nat_mul,ph,Complex.ofReal_mul,Complex.ofReal_natCast]; congr 1; ring
lemma chord {x : ℝ} (hx : |x| ≤ π) : ‖ph x - 1‖ = 2 * Real.sin (|x|/2) := by have hh : |x / 2| ≤ π := (by rw [abs_div, Nat.abs_ofNat]; linarith [Real.pi_pos]); rw [ph, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat, Real.abs_sin_eq_sin_abs_of_abs_le_pi hh, abs_div, Nat.abs_ofNat]
lemma chord_lower {x : ℝ} (hx : |x| ≤ π) : 2/π * |x| ≤ ‖ph x - 1‖ := by rw [chord hx]; linarith [Real.mul_le_sin (show 0 ≤ |x|/2 by positivity) (by linarith : |x|/2 ≤ π/2)]
lemma slope_norm (x : ℝ) : ‖slope m (ph x)‖ = (m:ℝ) * ‖ph x-1‖ := by rw [slope,norm_mul,Complex.norm_natCast]
lemma slope_le (x : ℝ) : ‖slope m (ph x)‖ ≤ |(m:ℝ)*x| := by rw [slope_norm, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; exact mul_le_mul_of_nonneg_left (by simpa [ph,Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)) (Nat.cast_nonneg m)
lemma slope_high {x : ℝ} (hx : |x| ≤ π) (hh : π ≤ |(m:ℝ)*x|) : 2 ≤ ‖slope m (ph x)‖ := by rw [slope_norm]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord_lower hx) (Nat.cast_nonneg m)); rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at hh; have h := Real.pi_pos; field_simp; linarith
lemma seg_low [NeZero m] {x : ℝ} (hx : |(m:ℝ)*x| ≤ π) : 2/π ≤ ‖seg m (ph x)‖ := by
  by_cases h : x = 0
  · subst x; simp [ph,seg_one,div_le_one Real.pi_pos, Real.two_le_pi]
  have hc := chord_lower hx; rw [← ph_pow (m:=m), ← seg_slope, norm_mul] at hc
  exact le_of_mul_le_mul_right (hc.trans (mul_le_mul_of_nonneg_left (slope_le x) (norm_nonneg _))) (abs_pos.mpr (mul_ne_zero (by exact_mod_cast (NeZero.ne m)) h))
/-! Concrete flat symbols on the m^4 aliases over one coarse momentum. Each q μ enumerates the m representatives in the Brillouin zone for axis μ. The index j μ selects the lowest alias. -/
abbrev Edge := EuclideanSpace ℂ (Fin 4)
abbrev Alias (m : ℕ) := Fin 4 → Fin m
def direction (q : Fin 4 → Fin m → ℝ) (i : Alias m) : Edge := WithLp.toLp 2 fun μ => slope m (ph (q μ (i μ)))
def segmentMap (q : Fin 4 → Fin m → ℝ) (i : Alias m) : Edge →ₗ[ℂ] Edge where
  toFun x := WithLp.toLp 2 fun μ => seg m (ph (q μ (i μ))) * x μ
  map_add' x y := PiLp.ext fun μ => mul_add (seg m (ph (q μ (i μ)))) (x μ) (y μ)
  map_smul' s x := PiLp.ext fun μ => mul_left_comm (seg m (ph (q μ (i μ)))) s (x μ)
def cube (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ℂ := ∏ μ, (ph (q μ (i μ)))⁻¹ ^ (m / 2) * seg m (ph (q μ (i μ)))
structure Frequencies (j : Alias m) (q : Fin 4 → Fin m → ℝ) : Prop where
  box : ∀ μ i, |q μ i| ≤ π
  low : ∀ μ, |(m:ℝ) * q μ (j μ)| ≤ π
  other : ∀ μ i, i ≠ j μ → π ≤ |(m:ℝ) * q μ i|
  phase : ∀ μ i k, ph (q μ i) ^ m = ph (q μ k) ^ m
  unique : ∀ μ, Function.Injective (fun i => ph (q μ i))
variable {j : Alias m} {q : Fin 4 → Fin m → ℝ}
lemma cube_norm (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ‖cube q i‖ = ∏ μ, ‖seg m (ph (q μ (i μ)))‖ := by simp [cube,norm_prod,norm_inv,norm_pow,ph_norm]
lemma Frequencies.cube_low [NeZero m] (h : Frequencies j q) : (2/π)^4 ≤ ‖cube q j‖ := by rw [cube_norm]; simpa only [prod_const, card_univ, Fintype.card_fin] using prod_le_prod₀ (s:=univ) (f:=fun _ : Fin 4 => (2:ℝ)/π) (g:=fun μ => ‖seg m (ph (q μ (j μ)))‖) (fun _ _ => by positivity) (fun μ _ => seg_low (h.low μ))
lemma segment_apply (q : Fin 4 → Fin m → ℝ) (i : Alias m) (x : Edge) (μ : Fin 4) : segmentMap q i x μ = seg m (ph (q μ (i μ))) * x μ := rfl
lemma edge_norm_le {x y : Edge} (h : ∀ μ, ‖x μ‖ ≤ ‖y μ‖) : ‖x‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (h μ) 2)
lemma segment_contract (q : Fin 4 → Fin m → ℝ) (i : Alias m) (x : Edge) : ‖segmentMap q i x‖ ≤ ‖x‖ := by exact edge_norm_le fun μ => by rw [segment_apply,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (seg_le (ph_norm _))
lemma Frequencies.segment_low [NeZero m] (h : Frequencies j q) (x : Edge) : (2/π) * ‖x‖ ≤ ‖segmentMap q j x‖ := by have hp : 0 ≤ (2:ℝ)/π := (by positivity); rw [← norm_smul_of_nonneg hp]; refine edge_norm_le fun μ => ?_; rw [PiLp.smul_apply,norm_smul_of_nonneg hp,segment_apply,norm_mul]; exact mul_le_mul_of_nonneg_right (seg_low (h.low μ)) (norm_nonneg _)
lemma Frequencies.direction_low (h : Frequencies j q) : ‖direction q j‖ ≤ 2*π := by
  suffices e : ‖direction q j‖^2 ≤ ∑ _μ : Fin 4, π^2 by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e; nlinarith [Real.pi_pos]
  rw [EuclideanSpace.norm_sq_eq]; exact sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) ((slope_le _).trans (h.low μ)) 2
end  section  variable {m : ℕ} {q : Fin 4 → Fin m → ℝ} {a : Alias m}  /-! Exact Fourier response of the v186 refined block, with the centered phase retained. -/
noncomputable def digit (t : Alias m) (μ : Fin 4) : ℤ := ((t μ).val : ℤ) - ↑(m / 2 : ℕ)
noncomputable def phaseProd (q : Fin 4 → Fin m → ℝ) (i : Alias m) (z : Fin 4 → ℤ) : ℂ := ∏ μ, ph (q μ (i μ)) ^ z μ
theorem cube_sum (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ((m:ℂ)^4)⁻¹ * (∑ t : Alias m, phaseProd q i (digit t)) = cube q i := by
  let a (μ : Fin 4) (l : Fin m) := ph (q μ (i μ)) ^ ((l.val:ℤ) - ↑(m/2)); change _ * (∑ t : Alias m, ∏ μ, a μ (t μ)) = _
  rw [← Fintype.prod_sum a]; simp_rw [(fun (μ : Fin 4) => show ∑ l, a μ l = (ph (q μ (i μ)))⁻¹^(m/2) * ∑ l ∈ range m, ph (q μ (i μ)) ^ l by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ph (q μ (i μ)) ^ l), Finset.mul_sum]
    exact sum_congr rfl fun l _ => by
      simp only [a,zpow_sub₀ (show ph (q μ (i μ)) ≠ 0 from Complex.exp_ne_zero _),div_eq_mul_inv,mul_comm,zpow_natCast,inv_pow]), cube, seg, ← mul_div_assoc, prod_div_distrib]
  simp [div_eq_mul_inv,mul_comm]
/-! Orthogonality of the aliases over a single refined cell. -/
def relative (q : Fin 4 → Fin m → ℝ) (i : Alias m) (μ : Fin 4) (b : Fin m) : ℝ := q μ b - q μ (i μ)
theorem ph_relative (q : Fin 4 → Fin m → ℝ) (i : Alias m) (μ : Fin 4) (b : Fin m) : ph (relative q i μ b) = ph (q μ b) / ph (q μ (i μ)) := by rw [ph,relative,Complex.ofReal_sub,mul_sub,Complex.exp_sub]; rfl
theorem phase_norm (q : Fin 4 → Fin m → ℝ) (i : Alias m) (z : Fin 4 → ℤ) : ‖phaseProd q i z‖ = 1 := by simp [phaseProd,norm_prod,norm_zpow,ph_norm]
theorem phase_relative (q : Fin 4 → Fin m → ℝ) (i j : Alias m) (z : Fin 4 → ℤ) : phaseProd (relative q i) j z = phaseProd q j z * conj (phaseProd q i z) := by have hu : phaseProd q i z * conj (phaseProd q i z) = 1 := (by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]); have he : phaseProd (relative q i) j z = phaseProd q j z / phaseProd q i z := (by simp only [phaseProd,ph_relative,div_zpow,prod_div_distrib]); rw [he,div_eq_mul_inv,inv_eq_of_mul_eq_one_right hu]
theorem Frequencies.cube_relative [NeZero m] (h : Frequencies a q) (i j : Alias m) : cube (relative q i) j = if i = j then 1 else 0 := by
  split
  · subst j; simp [cube,(fun (μ : Fin 4) => show ph (relative q i μ (i μ)) = 1 by rw [ph_relative,div_self (show ph (q μ (i μ)) ≠ 0 from Complex.exp_ne_zero _)]),seg_one]
  rename_i hij; obtain ⟨μ,hm⟩ := Function.ne_iff.mp hij; have hn : ph (q μ (i μ)) ≠ 0 := Complex.exp_ne_zero _; have hr : ph (relative q i μ (j μ)) ^ m = 1 := (by rw [ph_relative,div_pow,h.phase μ (j μ) (i μ),div_self (pow_ne_zero m hn)]); have he : ph (relative q i μ (j μ)) ≠ 1 := (by rw [ph_relative]; exact fun e => hm ((h.unique μ) ((div_eq_one_iff_eq hn).mp e)).symm); have hs := seg_slope (m := m) (ph (relative q i μ (j μ))); rw [hr,sub_self] at hs; exact Finset.prod_eq_zero (mem_univ μ) (by rw [((mul_eq_zero.mp hs).resolve_right (mul_ne_zero (by exact_mod_cast NeZero.ne m) (sub_ne_zero.mpr he))),mul_zero])
theorem Frequencies.orthogonal [NeZero m] (h : Frequencies a q) (i j : Alias m) : ((m:ℂ)^4)⁻¹ * (∑ t : Alias m, phaseProd q j (digit t) * conj (phaseProd q i (digit t))) = if i = j then 1 else 0 := by simp_rw [← phase_relative]; rw [cube_sum,h.cube_relative]
open Matrix  /-! The normalized alias change of basis inside a centered cube. -/
def aliasMatrix (q : Fin 4 → Fin m → ℝ) : Matrix (Alias m) (Alias m) ℂ := Matrix.of fun t i => ((m:ℂ)^2)⁻¹ * phaseProd q i (digit t)
theorem Frequencies.left_inverse [NeZero m] (h : Frequencies a q) : (aliasMatrix q)ᴴ * aliasMatrix q = 1 := by ext i j; rw [Matrix.mul_apply,Matrix.one_apply,← h.orthogonal,Finset.mul_sum]; refine sum_congr rfl fun t _ => ?_; simp only [Matrix.conjTranspose_apply,aliasMatrix,Matrix.of_apply,starRingEnd_apply, star_mul',star_inv₀,star_pow,star_natCast]; ring
theorem Frequencies.right_inverse [NeZero m] (h : Frequencies a q) : aliasMatrix q * (aliasMatrix q)ᴴ = 1 := mul_eq_one_comm.mp h.left_inverse
def aliasChange (A : Type) [DecidableEq A] (q : Fin 4 → Fin m → ℝ) := (1 : Matrix A A ℂ) ⊗ₖ aliasMatrix q
theorem Frequencies.aliasChange_unitary [NeZero m] (h : Frequencies a q) (A : Type) [Fintype A] [DecidableEq A] : aliasChange A q * (aliasChange A q)ᴴ = 1 := by rw [aliasChange, conjTranspose_kronecker, ← mul_kronecker_mul, h.right_inverse]; simp
def ghostB {ι : Type} (r : ι → ℂ) : Matrix (Fin 3) (Fin 3 × ι) ℂ := Matrix.of fun c i => if c = i.1 then r i.2 else 0
theorem cube_matrix {m : ℕ} (q : Fin 4 → Fin m → ℝ) : ghostB (cube q) = ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹) * aliasChange (Fin 3) q := by
  let B := ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹); let T := aliasChange (Fin 3) q; ext x ⟨y,i⟩; rw [Matrix.mul_apply]; by_cases h : x = y
  · { simp [B,T,aliasChange,ghostB,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite, Finset.sum_ite_irrel,h,aliasMatrix,← Finset.mul_sum,← cube_sum]; ring }; · { simp [B,T,aliasChange,ghostB,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite, Finset.sum_ite_irrel,h] }
/-! Centered cube weights form a coisometry. This exact identity removes the second copy of the averaged divergence at the flat field. -/
theorem cube_ortho [NeZero m] (hq : Frequencies a q) : ghostB (cube q) * (ghostB (cube q))ᴴ = 1 := by
  let B := ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹); let T := aliasChange (Fin 3) q; have ht : T * Tᴴ = 1 := hq.aliasChange_unitary _; rw [show ghostB (cube q) = B * T from cube_matrix q,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B T,ht,Matrix.mul_one]; ext x y; rw [Matrix.mul_apply,Matrix.one_apply]; by_cases h : x = y
  · { simp [B,ghostB,Fintype.sum_prod_type,h,ite_mul,Finset.sum_ite_irrel,Alias,nsmul_eq_mul]; have hn : (m:ℂ) ≠ 0 := (by exact_mod_cast NeZero.ne m); field_simp }; · { simp [B,ghostB,Fintype.sum_prod_type,h,Ne.symm h,ite_mul,Finset.sum_ite_irrel] }
/-- The diagonal entry gives the sharp scalar bound used by both inverses. -/ lemma Frequencies.weights [NeZero m] (h : Frequencies a q) : ∑ i, ‖cube q i‖^2 ≤ 1 := by
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) (cube_ortho h)
  suffices hs : ((∑ i, ‖cube q i‖^2 : ℝ) : ℂ) = 1 from le_of_eq (by exact_mod_cast hs)
  simpa [Matrix.mul_apply, ghostB, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum] using he
end  section  variable {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ}
lemma Frequencies.block (h : Frequencies j q) : Block j (direction q) (cube q) (segmentMap q) (((2:ℝ)/π)^5)⁻¹ := by refine ⟨h.weights, segment_contract q, ?_, by positivity, ?_, ?_⟩; · { intro x; rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm, pow_succ, mul_assoc,norm_smul]; exact mul_le_mul h.cube_low (h.segment_low x) (by positivity) (norm_nonneg _) }; · { intro i; ext μ; rw [segment_apply,segment_apply]; exact show seg m (ph (q μ (i μ))) * slope m (ph (q μ (i μ))) = seg m (ph (q μ (j μ))) * slope m (ph (q μ (j μ))) by rw [seg_slope,seg_slope,h.phase μ (i μ) (j μ)] }; · { intro i hi; obtain ⟨μ,he⟩ := Function.ne_iff.mp hi; exact le_trans (by norm_num : (1:ℝ) ≤ 2) ((slope_high (h.box μ (i μ)) (h.other μ (i μ) he)).trans (PiLp.norm_apply_le (direction q i) μ)) }
end  /-! Uniform flat bound for the actual trigonometric formulas at every real coarse momentum and odd blocking length. No spectral input is assumed. -/
noncomputable def branch (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) : ℝ := (p μ + ((i.val:ℝ)-n) * (2*π)) / ((2*n+1:ℕ):ℝ)
noncomputable def center (n : ℕ) : Alias (2*n+1) := fun _ => ⟨n,by omega⟩
variable {p : Fin 4 → ℝ}
lemma scaled_branch (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) : ((2*n+1:ℕ):ℝ) * branch n p μ i = p μ + ((i.val:ℝ)-n) * (2*π) := mul_div_cancel₀ _ (by positivity)
lemma branch_box (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (μ : Fin 4) (i : Fin (2*n+1)) : -π ≤ branch n p μ i ∧ branch n p μ i < π := by have hi : (i.val : ℝ) ≤ 2*(n:ℝ) := (by exact_mod_cast (show i.val ≤ 2*n by omega)); have hn : 0 < ((2*n+1:ℕ):ℝ) := (by positivity); rw [branch, le_div_iff₀ hn, div_lt_iff₀ hn]; push_cast; exact ⟨(by nlinarith [(hp μ).1, Real.pi_pos, Nat.cast_nonneg (α:=ℝ) i.val]), (by nlinarith [(hp μ).2, Real.pi_pos])⟩
lemma branch_phase (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) : ph (branch n p μ i) ^ (2*n+1) = ph (p μ) := by rw [ph_pow, scaled_branch, ph, ph, Complex.ofReal_add, mul_add, Complex.exp_add]; rw [(show Complex.I * (↑(((i.val:ℝ)-n)*(2*π)) : ℂ) = (((i.val : ℤ) - n : ℤ):ℂ) * (2*π*Complex.I) by push_cast; ring),Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma ph_injective {x y : ℝ} (hx : -π ≤ x ∧ x < π) (hy : -π ≤ y ∧ y < π) (he : ph x = ph y) : x = y := by apply Circle.exp_injOn_Ico (a := -π) (b := π) (by linarith) hx hy; apply Subtype.ext; simpa only [Circle.coe_exp, ph, mul_comm Complex.I] using he
lemma branch_frequencies (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) : Frequencies (center n) (branch n p) := by
  constructor; · { exact fun μ i => abs_le.mpr ⟨(branch_box n hp μ i).1,(branch_box n hp μ i).2.le⟩ }; · { intro μ; rw [scaled_branch]; simpa [center] using (abs_le.mpr ⟨(hp μ).1,(hp μ).2.le⟩) }
  · intro μ i hi; rw [scaled_branch]; have hneq : i.val ≠ n := fun e => hi (Fin.ext e); rcases lt_or_gt_of_ne hneq with h|h
    · { exact le_trans (by nlinarith [(show (i.val:ℝ)+1 ≤ n by exact_mod_cast (show i.val+1 ≤ n by omega)), Real.pi_pos, (hp μ).2]) (neg_le_abs _) }; · { exact le_trans (by nlinarith [(show (n:ℝ)+1 ≤ i.val by exact_mod_cast (show n+1 ≤ i.val by omega)), Real.pi_pos, (hp μ).1]) (le_abs_self _) }
  · intro μ i k; rw [branch_phase,branch_phase]
  · intro μ i k e; have hb := ph_injective (branch_box n hp μ i) (branch_box n hp μ k) e; have ht := congrArg (fun t => ((2*n+1:ℕ):ℝ) * t) hb; rw [scaled_branch,scaled_branch] at ht
    suffices hval : (i.val:ℝ) = (k.val:ℝ) from Fin.ext (by exact_mod_cast hval)
    exact sub_left_inj.mp <| mul_right_cancel₀ (by positivity : 2*π ≠ 0) (add_left_cancel ht)
end FlatMode  section  open Finset  open scoped Real ComplexConjugate  namespace FlatMode  variable {ι : Type*} [Fintype ι] [DecidableEq ι]  /-! The bordered ghost inverse on the same real fibers. The estimate is in normalized coordinates and holds for the zero frequency as well. -/
def ghostFine (d a x : ι → ℂ) (v : ℂ) (i : ι) : ℂ := (‖d i‖:ℂ)^2 * x i + conj (a i) * v
def ghostTop (a x : ι → ℂ) : ℂ := ∑ i, a i * x i
open scoped InnerProductSpace
omit [DecidableEq ι] in
/-- For both saddle systems the two coupling terms cancel when we pair the fine output with x and subtract the pairing of v with the top output. It suffices to bound the solution at the geometric mean of its norm and the larger residual norm. -/ private lemma saddle_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x f : ι → E} {v g : E} {C : ℝ} (h : ∀ t : ℝ, 0 ≤ t → max (ell f) ‖g‖ ≤ t → ((∑ i, ⟪f i,x i⟫_ℂ) - ⟪v,g⟫_ℂ).re ≤ t^2 → ell x + ‖v‖ ≤ C*t) : ell x ^ 2 + ‖v‖^2 ≤ max 1 (C^2) ^ 2 * (ell f ^ 2 + ‖g‖^2) := by
  let U := ell x + ‖v‖; let R := max (ell f) ‖g‖; have hr : 0 ≤ R := (ell_nonneg _).trans (le_max_left ..)
  suffices hm : U ≤ max 1 (C^2) * R by
    have hu : ell x^2 + ‖v‖^2 ≤ U^2 := (by unfold U; nlinarith only [mul_nonneg (ell_nonneg x) (norm_nonneg v)]); refine hu.trans ((pow_le_pow_left₀ (add_nonneg (ell_nonneg _) (norm_nonneg _)) hm 2).trans ?_); rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases max_choice (ell f) ‖g‖ with h|h <;> unfold R <;> rw [h] <;> linarith [sq_nonneg (ell f),sq_nonneg ‖g‖]
  open Classical in refine if he : U ≤ R then he.trans (le_mul_of_one_le_left hr (le_max_left ..)) else ?_
  have hu := hr.trans_lt (lt_of_not_ge he); let t := Real.sqrt (U * R); have ht : 0 ≤ t := Real.sqrt_nonneg _; have hsq : t^2 = U * R := Real.sq_sqrt (mul_nonneg hu.le hr); have hb : U ≤ C*t := by apply h t ht (show R ≤ t from Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right (lt_of_not_ge he).le hr)); refine hsq.symm ▸ (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_); exact (add_le_add (show ‖∑ i, ⟪f i,x i⟫_ℂ‖ ≤ ell f * ell x from (norm_sum_le_of_le univ (f := fun i => ⟪f i,x i⟫_ℂ) (fun i _ => norm_inner_le_norm (f i) (x i))).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)) (norm_inner_le_norm _ _)).trans (by unfold U; rw [add_mul,mul_comm (ell f)]; exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (ell_nonneg _)) (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)))
  apply le_of_mul_le_mul_left _ hu; have hc := pow_le_pow_left₀ hu.le hb 2; rw [mul_pow,hsq,mul_left_comm,sq] at hc; exact hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hr) hu.le)
def ghostConstant (c : ℝ) : ℝ := max 1 ((5/c+2)^2)
/-- The energy controls the fine gradient. The low equation alone then controls the multiplier, even when the lowest frequency is zero. -/ lemma ghost_inverse (d a x : ι → ℂ) (v : ℂ) (j : ι) (ha : ∑ i, ‖a i‖^2 ≤ 1) (hh : ∀ i, i ≠ j → 1 ≤ 2 * ‖d i‖^2) (ht : ‖d j‖ ≤ 1) {c : ℝ} (hc : 0 < c) (hc' : c ≤ ‖a j‖) : ell x^2 + ‖v‖^2 ≤ ghostConstant c ^ 2 * (ell (ghostFine d a x v)^2 + ‖ghostTop a x‖^2) := by
  apply saddle_estimate; intro t ht₀ hr he; let f := ghostFine d a x v; have hg : grad d x ^ 2 ≤ t^2 := by rwa [← Complex.ofReal_re (grad d x ^ 2),← (show (∑ i, ⟪f i,x i⟫_ℂ) - ⟪v,ghostTop a x⟫_ℂ = (grad d x ^ 2 : ℝ) by rw [grad_sq,Complex.ofReal_sum,ghostTop,inner_sum,← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; simp only [f,ghostFine,RCLike.inner_apply',map_add,map_mul, starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']; ring)]
  have hv : ‖v‖ ≤ 2*t/c := by have hf : ‖f j‖ ≤ t := (Real.le_sqrt_of_sq_le (single_le_sum (f:=fun i => ‖f i‖^2) (fun i _ => sq_nonneg _) (mem_univ j))).trans (max_le_iff.mp hr).1; have hx : ‖d j‖ * ‖x j‖ ≤ t := (by rw [grad_sq] at hg; exact le_of_sq_le_sq (by rw [mul_pow]; exact (single_le_sum (f:=fun i => ‖d i‖^2 * ‖x i‖^2) (fun i _ => by positivity) (mem_univ j)).trans hg) ht₀); rw [le_div_iff₀ hc,mul_comm,two_mul]; refine (mul_le_mul_of_nonneg_right hc' (norm_nonneg v)).trans ?_; rw [← Complex.norm_conj,← norm_mul,show conj (a j) * v = f j - (‖d j‖:ℂ)^2 * x j from (add_sub_cancel_left _ _).symm]; exact (norm_sub_le _ _).trans (add_le_add hf (by rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq,mul_assoc]; exact (mul_le_of_le_one_left (by positivity) ht).trans hx))
  have hl : ‖x j‖ ≤ (1/c) * ‖a j • x j‖ := (by rw [norm_smul, one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)); let H (i : ι) := 4 * (‖d i‖^2 * ‖x i‖^2); have hs : Real.sqrt (∑ i, H i) ≤ 2*t := by unfold H; rw [Real.sqrt_le_left (by positivity),← mul_sum,← grad_sq,mul_pow]; linarith only [hg]
  have h := low_high x (fun _ z => z) ha (fun _ _ => le_rfl) (by positivity) hl H (fun _ => by unfold H; positivity) (fun i hi => by
      unfold H
      linarith only [mul_le_mul_of_nonneg_right (hh i (mem_erase.mp hi).1) (sq_nonneg ‖x i‖), sq_nonneg ‖x i‖])
  have ho : ‖ghostTop a x‖ ≤ t := (max_le_iff.mp hr).2; exact (add_le_add h hv).trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ho hs) (by positivity : 0 ≤ 1/c)) hs) le_rfl).trans_eq (by ring))
def scale (d : Edge) := Real.sqrt (1 + ‖d‖^2)
def weightedD (d : ι → Edge) (i : ι) : ℂ := (‖d i‖ : ℂ) / scale (d i)
def weightedR (d : ι → Edge) (r : ι → ℂ) (i : ι) : ℂ := r i / scale (d i)
lemma scale_pos (x : Edge) : 0 < scale x := Real.sqrt_pos.mpr (by positivity)
lemma scale_sq (x : Edge) : scale x ^ 2 = 1 + ‖x‖^2 := Real.sq_sqrt (by positivity)
lemma scale_ge (x : Edge) : 1 ≤ scale x := by nlinarith [scale_pos x, scale_sq x]
omit [Fintype ι] [DecidableEq ι] in
lemma normD (d : ι → Edge) (i : ι) : ‖weightedD d i‖^2 = ‖d i‖^2 / (1+‖d i‖^2) := by rw [weightedD,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),abs_of_pos (scale_pos _),div_pow,scale_sq]
omit [Fintype ι] [DecidableEq ι] in
lemma normR (d : ι → Edge) (r : ι → ℂ) (i : ι) : ‖weightedR d r i‖ = ‖r i‖ / scale (d i) := by rw [weightedR,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
/-- Off the central alias the weighted Laplacian is at least one half. -/ lemma Frequencies.high_norm {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ} (h : Frequencies j q) (i : Alias m) (hi : i ≠ j) : 1 ≤ 2 * ‖weightedD (direction q) i‖^2 := by rw [normD,← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith [h.block.high i hi]
/-- Estimate on the normalized bordered ghost with the same low-mode constant. -/
theorem Frequencies.ghost_gap {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ} (h : Frequencies j q) (x : Alias m → ℂ) (v : ℂ) : let d := direction q; let a := weightedR d (cube q)
    ell x^2 + ‖v‖^2 ≤ ghostConstant ((2/π)^4 / (1+2*π)) ^ 2 * (ell (ghostFine (weightedD d) a x v)^2 + ‖ghostTop a x‖^2) := by
  let d := direction q; have hlo : scale (d j) ≤ 1+2*π := (by nlinarith [(h.direction_low : ‖d j‖ ≤ 2*π), scale_sq (d j), Real.pi_pos, norm_nonneg (d j)]); refine ghost_inverse _ _ _ _ j ?_ h.high_norm ?_ (by positivity) ?_
  · { refine le_trans (sum_le_sum (fun i _ => ?_)) h.weights; rw [normR]; exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (scale_pos _).le) (div_le_self (norm_nonneg _) (scale_ge _)) 2 }; · { apply le_of_sq_le_sq _ zero_le_one; rw [normD, one_pow]; exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity) }; · { rw [normR]; exact (div_le_div_of_nonneg_right h.cube_low (by positivity : (0:ℝ) ≤ 1+2*π)).trans (div_le_div_of_nonneg_left (norm_nonneg _) (scale_pos _) hlo) }
end FlatMode  open scoped InnerProductSpace  namespace FlatMode  section  variable {ι : Type*} [Fintype ι]  /-! The normalized flat edge saddle and its exact energy identity. -/
def weight (d x : ι → Edge) (i : ι) : Edge := ((scale (d i):ℂ)⁻¹) • x i
def meanDiv (d : ι → Edge) (r : ι → ℂ) (u : ι → Edge) : ℂ := ∑ i, r i * div d u i
def edgeAction (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (u : ι → Edge) (v : Edge) (i : ι) : Edge := ((‖d i‖:ℂ)^2) • u i - (conj (r i) * meanDiv d r u) • d i + conj (r i) • LinearMap.adjoint (B i) v
def edgeFine (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (x : ι → Edge) (v : Edge) : ι → Edge := weight d (edgeAction d r B (weight d x) v)
def edgeTop (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (C : Edge → Edge) (x : ι → Edge) (v : Edge) : Edge := coarse r B (weight d x) - C v
lemma weighted_energy (d x : ι → Edge) : ell (weight d x) ^ 2 + grad d (weight d x) ^ 2 = ell x ^ 2 := by
  rw [ell_sq,grad_sq,ell_sq,← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [← one_add_mul,← scale_sq,weight,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (scale_pos _),mul_pow,← mul_assoc,← mul_pow,mul_inv_cancel₀ (scale_pos _).ne', one_pow,one_mul]
lemma action_energy (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (u : ι → Edge) (v : Edge) : ∑ i, ⟪edgeAction d r B u v i,u i⟫_ℂ = ((grad d u ^ 2 - ‖meanDiv d r u‖^2 : ℝ):ℂ) + ⟪v,coarse r B u⟫_ℂ := by
  rw [grad_sq,Complex.ofReal_sub,Complex.ofReal_pow,← Complex.conj_mul', Complex.ofReal_sum,coarse,inner_sum]
  conv_rhs => lhs; rhs; rhs; unfold meanDiv
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; rw [edgeAction,inner_add_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_smul_left, inner_self_eq_norm_sq_to_K,LinearMap.adjoint_inner_left,inner_smul_right, map_mul,starRingEnd_self_apply,map_pow,Complex.conj_ofReal, Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  unfold div; ring!
lemma edge_energy (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (C : Edge → Edge) (x : ι → Edge) (v : Edge) : let u := weight d x
    ((∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ) - ⟪v,edgeTop d r B C x v⟫_ℂ).re = grad d u ^ 2 - ‖meanDiv d r u‖^2 + (⟪v,C v⟫_ℂ).re := by
  intro u
  suffices he : (∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ) - ⟪v,edgeTop d r B C x v⟫_ℂ = ((grad d u ^ 2 - ‖meanDiv d r u‖^2 : ℝ):ℂ) + ⟪v,C v⟫_ℂ by rw [he,Complex.add_re,Complex.ofReal_re]
  rw [(show ∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ = ∑ i, ⟪edgeAction d r B u v i,u i⟫_ℂ by
    refine sum_congr rfl fun i _ => show ⟪(scale (d i):ℂ)⁻¹ • edgeAction d r B u v i,x i⟫_ℂ = ⟪edgeAction d r B u v i,(scale (d i):ℂ)⁻¹ • x i⟫_ℂ from ?_
    rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal]),action_energy,edgeTop,inner_sub_right]
  change _ + ⟪v,coarse r B u⟫_ℂ - (⟪v,coarse r B u⟫_ℂ - _) = _; abel
end  /-! Uniform inverse estimate for the normalized edge saddle with only the last noise slot. The earlier slots are a small norm perturbation. -/
def edgeLoss (A c T : ℝ) := (A+2)*(1+2*(T+1)/c^2)
/-- Subtract the coarse gradient from the divergence. Every segment map sends its fine gradient dᵢ to the same vector D. Thus the squared norm of dᵢ − Bᵢ*D drops by at least ‖D‖², and the low alias alone gives a strict contraction after summation. No division by a frequency is used. -/
private lemma Block.divergence {ι : Type} [Fintype ι] [DecidableEq ι] {j : ι} {d : ι → Edge} {r : ι → ℂ} {B : ι → Edge →ₗ[ℂ] Edge} {A c : ℝ} (h : Block j d r B A) (hc : 0 < c) (hr : c ≤ ‖r j‖) (hl : c * ‖d j‖ ≤ ‖r j‖ * ‖B j (d j)‖) (u : ι → Edge) : ‖meanDiv d r u‖ ≤ (1-c^2/2) * grad d u + ‖d j‖ * ‖coarse r B u‖ := by
  let D := B j (d j); let e (i : ι) := d i - LinearMap.adjoint (B i) D; have he (i) : ‖e i‖^2 ≤ ‖d i‖^2 - ‖D‖^2 := by
    let w := LinearMap.adjoint (B i) D; rw [show e i = d i - LinearMap.adjoint (B i) D from rfl, norm_sub_sq (𝕜:=ℂ),LinearMap.adjoint_inner_right,h.commute]; change ‖d i‖^2 - 2 * RCLike.re ⟪D,D⟫_ℂ + ‖w‖^2 ≤ _
    rw [inner_self_eq_norm_sq]; nlinarith only [(show ‖w‖^2 ≤ ‖D‖ * ‖w‖ by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w]; unfold w; rw [LinearMap.adjoint_inner_left]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.contraction _ _) (norm_nonneg _)))),sq_nonneg (‖w‖ - ‖D‖)]
  let b (i : ι) := Real.sqrt (‖r i‖^2 - if i = j then c^2 else 0); have hb (i) : b i ^ 2 = ‖r i‖^2 - if i = j then c^2 else 0 := by apply Real.sq_sqrt; split_ifs with hi; · { subst i; exact sub_nonneg.mpr (pow_le_pow_left₀ hc.le hr _) }; · { simp }
  have hs : Real.sqrt (∑ i, b i^2) ≤ 1-c^2/2 := (by have hs : ∑ i, b i^2 ≤ 1-c^2 := (by simp [hb,sum_sub_distrib,h.weights]); nlinarith only [hs,Real.sq_sqrt (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (b i))), sq_nonneg (Real.sqrt (∑ i, b i^2)-1)]); have hp (i) : ‖r i‖ * ‖e i‖ ≤ b i * ‖d i‖ := by apply (sq_le_sq₀ (by positivity) (by unfold b; positivity)).mp; rw [mul_pow,mul_pow,hb]; have hi := mul_le_mul_of_nonneg_left (he i) (sq_nonneg ‖r i‖); split_ifs with hj; · { subst i; have hh : (c * ‖d j‖)^2 ≤ (‖r j‖ * ‖D‖)^2 := pow_le_pow_left₀ (by positivity) hl _; rw [mul_pow,mul_pow] at hh; linarith only [hi,hh] }; · { linarith only [hi,mul_nonneg (sq_nonneg ‖r i‖) (sq_nonneg ‖D‖)] }
  have heq : meanDiv d r u - ⟪D,coarse r B u⟫_ℂ = ∑ i, r i * ⟪e i,u i⟫_ℂ := (by simp only [meanDiv,div,coarse,inner_sum,inner_smul_right,e,inner_sub_left, LinearMap.adjoint_inner_left,mul_sub,sum_sub_distrib]); refine (norm_le_norm_sub_add _ ⟪D,coarse r B u⟫_ℂ).trans (add_le_add ?_ ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.contraction _ _) (norm_nonneg _)))); rw [heq]; exact (norm_sum_le_of_le univ (f := fun i => r i * ⟪e i,u i⟫_ℂ) (n := fun i => b i * (‖d i‖ * ‖u i‖)) (by intro i _; rw [norm_mul,← mul_assoc]; exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _)))).trans ((Real.sum_mul_le_sqrt_mul_sqrt univ b (fun i => ‖d i‖ * ‖u i‖)).trans (by simp only [mul_pow]; exact mul_le_mul_of_nonneg_right hs (grad_nonneg _ _)))
private lemma Block.loss {ι : Type} [Fintype ι] [DecidableEq ι] {j : ι} {d : ι → Edge} {r : ι → ℂ} {B : ι → Edge →ₗ[ℂ] Edge} {A c T t : ℝ} (h : Block j d r B A) (hc : 0 < c) (hr : c ≤ ‖r j‖) (hl : c * ‖d j‖ ≤ ‖r j‖ * ‖B j (d j)‖) (hd : ‖d j‖ ≤ T) (x : ι → Edge) (ht : 0 ≤ t) (he : grad d (weight d x)^2 - ‖meanDiv d r (weight d x)‖^2 ≤ t^2) : ell x ≤ edgeLoss A c T * (‖coarse r B (weight d x)‖ + t) := by let u := weight d x; let z := meanDiv d r u; obtain ⟨ht', hg⟩ := (norm_nonneg _).trans hd, (show grad d u ≤ ‖z‖ + t by nlinarith only [he,ht,norm_nonneg z,mul_nonneg (norm_nonneg z) ht]); have hx : ell x ≤ ell u + grad d u := (by nlinarith only [(weighted_energy d x : ell u ^ 2 + grad d u ^ 2 = ell x ^ 2),ell_nonneg u,grad_nonneg d u,mul_nonneg (ell_nonneg u) (grad_nonneg d u)]); have hq : ‖coarse r B u‖ + grad d u ≤ (1+2*(T+1)/c^2) * (‖coarse r B u‖ + t) := (by rw [add_mul,one_mul,div_mul_eq_mul_div]; refine add_le_add (le_add_of_nonneg_right ht) ?_; rw [le_div_iff₀ (by positivity)]; linarith only [hg,h.divergence hc hr hl u,mul_le_mul_of_nonneg_right hd (norm_nonneg (coarse r B u)), mul_nonneg ht' ht,norm_nonneg (coarse r B u)]); unfold edgeLoss; rw [mul_assoc]; have ha := h.positive; linarith only [hx,h.poincare u,mul_le_mul_of_nonneg_left hq (show 0 ≤ A+2 by positivity), norm_nonneg (coarse r B u)]
def edgeK := edgeLoss ((((2:ℝ)/π)^5)⁻¹) ((2/π)^5) (2*π)
def edgeConstant (a : ℝ) := max 1 ((edgeK*(2+a⁻¹*Real.sqrt a) + Real.sqrt a)^2)
theorem edge_inverse_odd {p : Fin 4 → ℝ} (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) {a : ℝ} (ha : 0 < a) (x : Alias (2*n+1) → Edge) (v : Edge) : let q := branch n p; let d := direction q; let r := cube q
    let B := segmentMap q; let C : Edge → Edge := fun w => a⁻¹ • w; ell x^2 + ‖v‖^2 ≤ edgeConstant a ^ 2 * (ell (edgeFine d r B x v)^2 + ‖edgeTop d r B C x v‖^2) := by
  intro q d r B C; let u := weight d x; let z := meanDiv d r u
  apply saddle_estimate; intro t ht hr' hE; rw [edge_energy] at hE; have he : grad d u^2 - ‖z‖^2 + a⁻¹ * ‖v‖^2 ≤ t^2 := by rwa [← (show (⟪v,C v⟫_ℂ).re = a⁻¹ * ‖v‖^2 by unfold C; rw [← Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]; change (((a⁻¹:ℝ):ℂ) * (‖v‖:ℂ)^2).re = _; rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re])]
  have hz : 0 ≤ grad d u^2 - ‖z‖^2 := by
    suffices hi : ‖z‖ ≤ grad d u from sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hi _)
    refine sum_bound r (branch_frequencies n hp).weights univ (div d u) (fun i => ‖d i‖^2 * ‖u i‖^2) (fun _ => by positivity) fun i _ => ?_; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hv : ‖v‖ ≤ Real.sqrt a * t := (by exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow,Real.sq_sqrt ha.le,← inv_mul_le_iff₀ ha]; exact (le_add_of_nonneg_left hz).trans he)); have hq : ‖coarse r B u‖ + t ≤ (2+a⁻¹*Real.sqrt a)*t := (by have hc := norm_le_norm_sub_add (coarse r B u) (C v); rw [show ‖C v‖ = a⁻¹ * ‖v‖ from norm_smul_of_nonneg (inv_nonneg.mpr ha.le) v] at hc; linarith only [hc,(show ‖coarse r B u - C v‖ ≤ t from (max_le_iff.mp hr').2),mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)]); have hf := branch_frequencies n hp; have hrj : (2/π)^5 ≤ ‖r (center n)‖ := (pow_le_pow_of_le_one (by positivity) ((div_le_one Real.pi_pos).mpr Real.two_le_pi) (by decide)).trans hf.cube_low; have hlow : (2/π)^5 * ‖d (center n)‖ ≤ ‖r (center n)‖ * ‖B (center n) (d (center n))‖ := (by rw [pow_succ,mul_assoc]; exact mul_le_mul hf.cube_low (hf.segment_low _) (by positivity) (norm_nonneg _)); have hx := hf.block.loss (by positivity) hrj hlow hf.direction_low x ht ((le_add_of_nonneg_right (show 0 ≤ a⁻¹ * ‖v‖^2 by positivity)).trans he); rw [add_mul,mul_assoc]; exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left hq (show 0 ≤ edgeK by unfold edgeK edgeLoss; positivity))) hv
variable {ι : Type*} [Fintype ι]  /-! Lower bounds for the explicit edge and ghost symbols. Use the squared Euclidean norm, so the estimates add over colors. -/
abbrev Joint (ι D A : Type*) := (ι → D) × A
def edgeMap (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (C : Edge → Edge) (x : Joint ι Edge Edge) : Joint ι Edge Edge := (edgeFine d r B x.1 x.2,edgeTop d r B C x.1 x.2)
def ghostMap (d a : ι → ℂ) (x : Joint ι ℂ ℂ) : Joint ι ℂ ℂ := (ghostFine d a x.1 x.2,ghostTop a x.1)
def jointSq {D A : Type*} [NormedAddCommGroup D] [NormedAddCommGroup A] (t : Joint ι D A) := ell t.1^2 + ‖t.2‖^2
variable {p : Fin 4 → ℝ}
theorem ghost_invertible (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) : let q := branch n p; let d := direction q
    ∀ t, jointSq t ≤ ghostConstant ((2/π)^4 / (1+2*π)) ^ 2 * jointSq (ghostMap (weightedD d) (weightedR d (cube q)) t) := fun t => (branch_frequencies n hp).ghost_gap t.1 t.2
end FlatMode  end  end  section  open MeasureTheory Metric Filter Topology  open scoped ENNReal NNReal  namespace YangMills.Construction.DiscTwoConstants
def Bounds (p : Polynomial ℂ) (A B : ℝ) : Prop := 0 < A ∧ 0 < B ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖p.eval (t : ℂ)‖ ≤ A) ∧ (∀ u : ℂ, ‖u‖ = 1 → ‖p.eval u‖ ≤ B)
/-- Pointwise polynomial bounds suffice to test the cone condition. -/ def DiscTwoConstantsStatement : Prop := ∀ z : ℂ, ‖z‖ ≤ 1 → (∀ (p : Polynomial ℂ) (A B : ℝ), Bounds p A B → ‖z‖ * ‖p.eval z‖ ^ 2 ≤ A * B) → 4 * ‖z‖ ≤ ‖1 + z‖ ^ 2
-- Approximate just the even part of a holomorphic test. This produces
-- an ordinary polynomial in z although we work in the coordinate y² = z.
private theorem approximate {H : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hH : DifferentiableOn ℂ H (ball 0 R)) : ∃ P : Polynomial ℂ, ∀ y : ℂ, ‖y‖ ≤ 1 → ‖(H y + H (-y)) - 2 * P.eval (y ^ 2)‖ ≤ 2 := by
  have hr : (1 : ℝ≥0) < ⟨R, by linarith⟩ := hR; obtain ⟨ρ₁, h1, hr₁⟩ := exists_between hr; obtain ⟨⟨ρ₀, h0, hr₀⟩, hd⟩ := exists_between h1, (show DifferentiableOn ℂ H (closedBall 0 ρ₁) from hH.mono (closedBall_subset_ball hr₁)); obtain ⟨p, hser⟩ : ∃ p, HasFPowerSeriesOnBall H p 0 (ρ₁ : ℝ≥0∞) := ⟨_, hd.hasFPowerSeriesOnBall (zero_lt_one.trans h1)⟩; have hu := hser.tendstoUniformlyOn (r' := ρ₀) (ENNReal.coe_lt_coe.mpr hr₀); rw [Metric.tendstoUniformlyOn_iff] at hu; obtain ⟨n, hn⟩ := (hu 1 one_pos).exists
  -- Keep the even Taylor coefficients and replace each y^(2j) by z^j.
  let P : Polynomial ℂ := ∑ k ∈ Finset.range n, Polynomial.monomial (k / 2) (if k % 2 = 0 then p.coeff k else 0); have hP (y : ℂ) : 2 * P.eval (y ^ 2) = p.partialSum n y + p.partialSum n (-y) := by simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩; · { simp [pow_mul, Nat.mul_div_cancel_left j two_pos]; ring }; · { simp [pow_succ, pow_mul, Nat.add_mod] }
  refine ⟨P, fun y hy => ?_⟩; have err (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖H v - p.partialSum n v‖ < 1 := (by simpa only [zero_add, dist_eq_norm] using hn v (show v ∈ ball (0 : ℂ) ρ₀ by simpa using hv.trans_lt (show 1 < (ρ₀ : ℝ) from h0))); rw [hP, add_sub_add_comm]; exact (norm_add_le _ _).trans (by linarith [err y hy, err (-y) (by simpa using hy)])
noncomputable def cayleyMap (w : ℂ) : ℂ := (1 + w) / (1 - w)
theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h => by simp [((sub_eq_zero.mp h).symm : w = 1)] at hw
theorem cayleyMap_re (w : ℂ) : (cayleyMap w).re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by rw [cayleyMap, Complex.div_re, Complex.sq_norm, Complex.normSq_apply w]; simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]; ring
theorem cayleyMap_im (w : ℂ) : (cayleyMap w).im = 2 * w.im / Complex.normSq (1 - w) := by rw [cayleyMap, Complex.div_im]; simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]; ring
theorem normSq_one_sub_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw)
theorem cayleyMap_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayleyMap w).re := by rw [cayleyMap_re]; have : ‖w‖ ^ 2 < 1 := (by nlinarith [norm_nonneg w]); exact div_pos (by linarith) (normSq_one_sub_pos_of_norm_lt_one hw)
theorem abs_arg_cayleyMap_lt {w : ℂ} (hw : ‖w‖ < 1) : |(cayleyMap w).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (cayleyMap_re_pos hw))
-- The modulus of this test is exactly exp(s arg w), for w in the
-- right half-plane. Reflection in y inverts w and hence the modulus.
private noncomputable def test (s q : ℝ) (y : ℂ) : ℂ := Complex.exp ((-(s : ℂ) * Complex.I) * Complex.log (cayleyMap ((q : ℂ) * y)))
private theorem norm_test (s q : ℝ) (y : ℂ) : ‖test s q y‖ = Real.exp (s * (cayleyMap ((q : ℂ) * y)).arg) := by simp [test, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.log_im]
theorem norm_ofReal_mul_lt_one {q : ℝ} (hq0 : 0 < q) {y : ℂ} (hy : ‖y‖ < 1 / q) : ‖(q : ℂ) * y‖ < 1 := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]; rw [lt_div_iff₀ hq0] at hy; linarith
theorem norm_ofReal_mul_lt_one_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖(q : ℂ) * y‖ < 1 := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]; nlinarith [norm_nonneg y]
private theorem test_differentiableOn {s q : ℝ} (hq0 : 0 < q) : DifferentiableOn ℂ (test s q) (ball 0 (1 / q)) := fun y hy => by have hw := norm_ofReal_mul_lt_one hq0 (show ‖y‖ < 1 / q by simpa using hy); have hdiv : DifferentiableAt ℂ (fun y : ℂ => cayleyMap ((q : ℂ) * y)) y := (by unfold cayleyMap; have hq : DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) * z) y := (differentiableAt_id.const_mul (q : ℂ)); exact (hq.const_add 1).div (hq.const_sub 1) (one_sub_ne_zero_of_norm_lt_one hw)); exact ((hdiv.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (cayleyMap_re_pos hw)))).const_mul (-(s : ℂ) * Complex.I)).cexp.differentiableWithinAt
theorem norm_le_one_of_sq_eq {y z : ℂ} (h : y ^ 2 = z) (hz : ‖z‖ ≤ 1) : ‖y‖ ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa [← h] using hz : ‖y‖ ^ 2 ≤ 1 ^ 2)
private theorem test_bound (z : ℂ) (h : ∀ (p : Polynomial ℂ) (A B : ℝ), Bounds p A B → ‖z‖ * ‖p.eval z‖ ^ 2 ≤ A * B) (P : Polynomial ℂ) {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q) (hq1 : q < 1) (hP : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖(test s q y + test s q (-y)) - 2 * P.eval (y ^ 2)‖ ≤ 2) : ‖z‖ * ‖P.eval z‖ ^ 2 ≤ 2 * (Real.exp (s * (Real.pi / 2)) + 1) := by
  have estimate (y : ℂ) (hy : ‖y‖ ≤ 1) (A : ℝ)
      (hb : ‖test s q y‖ ≤ A) (hb' : ‖test s q (-y)‖ ≤ A) : ‖P.eval (y ^ 2)‖ ≤ A + 1 := by
    have hnear := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (hP y hy)); rw [norm_mul, Complex.norm_two] at hnear; linarith [norm_add_le (test s q y) (test s q (-y))]
  refine h P _ _ ⟨by norm_num, by positivity, ?_, ?_⟩
  · { intro t ht ht'; let y := (Real.sqrt t : ℂ); have hy : ‖y‖ ≤ 1 := (by simpa [y, abs_of_nonneg (Real.sqrt_nonneg t)] using Real.sqrt_le_one.mpr ht'); have hb (w : ℂ) (hw : ‖w‖ ≤ 1) (hr : w.im = 0) : ‖test s q w‖ ≤ 1 := (by simp [norm_test, (show (cayleyMap ((q : ℂ) * w)).arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨(cayleyMap_re_pos (norm_ofReal_mul_lt_one_of_le hq0 hq1 hw)).le, by rw [cayleyMap_im]; simp [hr]⟩)]); simpa [y, ← Complex.ofReal_pow, Real.sq_sqrt ht, one_add_one_eq_two] using (estimate y hy 1 (hb y hy rfl) (hb (-y) (by simpa using hy) (by simp [y]))) }; · { intro u hu; obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) two_pos; have hw1 := norm_le_one_of_sq_eq hw hu.le; have hb (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖test s q v‖ ≤ Real.exp (s * (Real.pi / 2)) := (by rw [norm_test]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_arg_cayleyMap_lt (norm_ofReal_mul_lt_one_of_le hq0 hq1 hv)).le) hs.le)); exact hw ▸ estimate w hw1 _ (hb w hw1) (hb (-w) (by simpa using hw1)) }
theorem discTwoConstantsStatement_holds : DiscTwoConstantsStatement := by
  intro z hz h; by_contra! hN; have hz0 : 0 < ‖z‖ := (by nlinarith [sq_nonneg ‖1 + z‖]); obtain ⟨y, hy, hyim⟩ : ∃ y : ℂ, y ^ 2 = z ∧ 0 ≤ y.im := by obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) two_pos; rcases le_total 0 y.im with him | him; · { exact ⟨y, hy, him⟩ }; · { exact ⟨-y, by rwa [neg_sq], by simpa using him⟩ }
  have hyn : ‖y‖ ≤ 1 := norm_le_one_of_sq_eq hy hz; have hkey : (1 - ‖y‖ ^ 2) ^ 2 < 4 * y.im ^ 2 := (by rw [← hy, norm_pow] at hN; simp only [Complex.sq_norm, Complex.normSq_apply] at hN ⊢; simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hN; linear_combination hN); have hb : 1 - ‖y‖ ^ 2 < 2 * y.im := by
    suffices h2 : (1 - ‖y‖ ^ 2) ^ 2 < (2 * y.im) ^ 2 from lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    · nlinarith
  have hq : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 1 - ‖(q : ℂ) * y‖^2 < 2 * ((q : ℂ) * y).im := by have hc : Continuous (fun q : ℝ => 2 * ((q : ℂ) * y).im - (1 - ‖(q : ℂ) * y‖^2)) := (by fun_prop); simpa only [sub_pos] using (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).eventually (lt_mem_nhds (a := 0) (by simpa [sub_pos] using hb))
  have hq0 : ∀ᶠ q : ℝ in 𝓝[<] (1:ℝ), 0 < q := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in 𝓝[<] (1:ℝ), q < 1 := self_mem_nhdsWithin
  obtain ⟨q,hq0,hq1,hn⟩ := (hq0.and (hq1.and hq)).exists; have hw := norm_ofReal_mul_lt_one_of_le hq0 hq1 hyn; let w := cayleyMap ((q : ℂ) * y); have hre : 0 < w.re := cayleyMap_re_pos hw; have him : w.re < w.im := (by unfold w; rw [cayleyMap_re, cayleyMap_im]; exact div_lt_div_of_pos_right hn (normSq_one_sub_pos_of_norm_lt_one hw)); have harg : Real.pi / 4 < w.arg := by have ha := abs_lt.mp (abs_arg_cayleyMap_lt hw); rw [← Real.arctan_one, ← Real.arctan_tan ha.1 ha.2, Complex.tan_arg]; exact Real.arctan_strictMono ((one_lt_div hre).mpr him)
  -- At a violating point, one exponential dominates its reflected partner.
  -- Choose its size directly, without a limiting argument.
  let s := (16 / ‖z‖) / (w.arg - Real.pi / 4); have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr harg); let D := Real.exp (s * (Real.pi / 4)); have hD : 1 ≤ D := Real.one_le_exp (by positivity); have hR : 1 < 1 / q := (lt_div_iff₀ hq0).mpr (by linarith); obtain ⟨P, hP⟩ := approximate hR (test_differentiableOn (s := s) hq0); have hup := test_bound z h P hs hq0 hq1 hP; rw [show Real.exp (s * (Real.pi / 2)) = D ^ 2 by unfold D; rw [sq, ← Real.exp_add]; ring_nf] at hup; have hlow : 16 * D ≤ ‖z‖ * ‖test s q y‖ := by rw [norm_test, mul_comm ‖z‖, ← div_le_iff₀ hz0, mul_div_right_comm]; have he : 16 / ‖z‖ = s * (w.arg - Real.pi / 4) := (div_mul_cancel₀ _ (sub_pos.mpr harg).ne').symm; exact (mul_le_mul_of_nonneg_right ((Real.add_one_le_exp _).trans' (by linarith : 16 / ‖z‖ ≤ 16 / ‖z‖ + 1)) (zero_le_one.trans hD)).trans_eq (by unfold D; rw [← Real.exp_add, he]; unfold w; ring_nf)
  have hsmall : ‖test s q (-y)‖ ≤ 1 := (by have hi : cayleyMap ((q : ℂ) * -y) = w⁻¹ := (by simp [w, cayleyMap, sub_eq_add_neg]); rw [norm_test, hi, Complex.arg_inv, ite_eq_right (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr (by linarith [Real.pi_pos])))); have hc := (norm_sub_norm_le _ _).trans (hP y hyn); rw [hy, norm_mul, Complex.norm_two] at hc; have H := norm_sub_norm_le (test s q y) (-test s q (-y)); rw [norm_neg, sub_neg_eq_add] at H; have h₁ : 4 * D ≤ ‖z‖ * ‖P.eval z‖ := (by nlinarith [mul_le_mul_of_nonneg_left (show ‖test s q y‖ ≤ 2 * ‖P.eval z‖ + 3 by linarith) hz0.le]); have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * D) h₁ 2; rw [mul_pow ‖z‖] at h₂; nlinarith [mul_le_mul_of_nonneg_right (show ‖z‖ ^ 2 ≤ ‖z‖ by nlinarith) (sq_nonneg ‖P.eval z‖)]
end YangMills.Construction.DiscTwoConstants  end  section  open MeasureTheory ProbabilityTheory  section  open scoped NNReal  namespace YangMills.Construction.WickMoments  variable {ι : Type} [Fintype ι]
def IsCenteredGaussian (C : ι → ι → ℝ) (μ : Measure (ι → ℝ)) : Prop := IsProbabilityMeasure μ ∧ ∀ t : ι → ℝ, ∫ ξ, Complex.exp (Complex.I * ((∑ i, t i * ξ i : ℝ) : ℂ)) ∂μ = Complex.exp ((-(1 / 2) * ∑ i, ∑ j, t i * C i j * t j : ℝ) : ℂ)
open Matrix
theorem posSemidef_of_covariance {C : ι → ι → ℝ} (hs : ∀ i j, C i j = C j i) (hp : ∀ t : ι → ℝ, 0 ≤ ∑ i, ∑ j, t i * C i j * t j) : (Matrix.of C).PosSemidef := by exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [hs i j]) fun x => by simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hp x
theorem IsCenteredGaussian.map_toLp {C : Matrix ι ι ℝ} [DecidableEq ι] {μ : Measure (ι → ℝ)} (h : IsCenteredGaussian C μ) (hC : C.PosSemidef) : μ.map (WithLp.toLp 2) = multivariateGaussian 0 C := by haveI := h.1; have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := (by fun_prop); apply Measure.ext_of_charFun; funext t; rw [charFun_multivariateGaussian hC, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]; simp_rw [(fun (x : ι → ℝ) => show inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) t = ∑ i, t i * x i by simp [PiLp.inner_apply, mul_comm]), mul_comm _ Complex.I, h.2]; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]; congr 1; rw [(show t.ofLp ⬝ᵥ C *ᵥ t.ofLp = ∑ i, ∑ j, t i * C i j * t j by simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc])]; push_cast; ring
end YangMills.Construction.WickMoments  end  namespace YangMills.Construction.MomentMethod  section StandardGaussian  variable {J : Type} [Fintype J] [DecidableEq J]
private theorem pi_gaussianReal_eq_withDensity : Measure.pi (fun _ : J => gaussianReal 0 1) = (volume : Measure (J → ℝ)).withDensity fun x => ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (x j)) := by
  have h := gaussianReal_of_var_ne_zero 0 (v := 1) one_ne_zero; haveI : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by rw [← h]; infer_instance
  rw [h, volume_pi, FiniteProductMeasures.pi_withDensity_eq (X := fun _ : J => ℝ) (fun _ => volume) (fun _ => gaussianPDF 0 1) (fun _ => measurable_gaussianPDF 0 1)]; congr 1; exact funext fun x => (ENNReal.ofReal_prod_of_nonneg (fun j _ => gaussianPDFReal_nonneg 0 1 (x j))).symm
private noncomputable def standardDensity (x : EuclideanSpace ℝ J) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)
private theorem standardDensity_nonneg (x : EuclideanSpace ℝ J) : 0 ≤ standardDensity x := by unfold standardDensity; positivity
private theorem hasFDerivAt_standardDensity (x : EuclideanSpace ℝ J) : HasFDerivAt standardDensity ((-standardDensity x) • innerSL ℝ x) x := by have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt; have hd := ((hn.const_mul (-(1 / 2 : ℝ))).exp).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J); rwa [(show (-standardDensity x) • innerSL ℝ x = (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J • Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • (-(1 / 2 : ℝ)) • (2 • innerSL ℝ x) by rw [← ofNat_smul_eq_nsmul ℝ 2 (innerSL ℝ x)]; simp only [standardDensity, smul_smul]; congr 1; ring)]
private theorem measurable_ofReal_standardDensity : Measurable fun x : EuclideanSpace ℝ J => ENNReal.ofReal (standardDensity x) := by unfold standardDensity; fun_prop
private theorem stdGaussian_eq_withDensity : stdGaussian (EuclideanSpace ℝ J) = (volume : Measure (EuclideanSpace ℝ J)).withDensity (fun x => ENNReal.ofReal (standardDensity x)) := by let hvol : MeasurePreserving (@WithLp.toLp 2 (J → ℝ)) := PiLp.volume_preserving_toLp J; have h (t : ℝ) : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := (by simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]; congr 2; ring); have hp (x : J → ℝ) : standardDensity (WithLp.toLp 2 x) = ∏ j, gaussianPDFReal 0 1 (x j) := (by simp only [standardDensity, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.mul_sum]); ext U hU; rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity, Measure.map_apply hvol.measurable hU, withDensity_apply _ (hvol.measurable hU), withDensity_apply _ hU]; simp_rw [← hp]; exact hvol.setLIntegral_comp_preimage hU measurable_ofReal_standardDensity
private theorem integral_stdGaussian_eq (h : EuclideanSpace ℝ J → ℝ) : ∫ w, h w ∂stdGaussian (EuclideanSpace ℝ J) = ∫ w, standardDensity w * h w := by rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul measurable_ofReal_standardDensity (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]; simp only [ENNReal.toReal_ofReal (standardDensity_nonneg _), smul_eq_mul]
private theorem integrable_standardDensity_mul {h : EuclideanSpace ℝ J → ℝ} (hi : Integrable h (stdGaussian (EuclideanSpace ℝ J))) : Integrable (fun w => standardDensity w * h w) volume := by rw [stdGaussian_eq_withDensity, integrable_withDensity_iff_integrable_smul' measurable_ofReal_standardDensity (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi; simpa only [ENNReal.toReal_ofReal (standardDensity_nonneg _), smul_eq_mul] using hi
end StandardGaussian  section PolynomialMoments  variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
theorem integrable_one_add_norm_pow (ν : Measure H) [IsGaussian ν] (m : ℕ) : Integrable (fun w => (1 + ‖w‖) ^ m) ν := by have h : MemLp (fun w : H => 1 + ‖w‖) m ν := (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id ν m (by simp)).norm; simpa only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))] using h.integrable_norm_pow'
theorem integrable_temperate (ν : Measure H) [IsGaussian ν] {h : H → ℝ} (hh : Function.HasTemperateGrowth h) : Integrable h ν := by obtain ⟨k, C, hC⟩ := hh.2 0; refine ((integrable_one_add_norm_pow ν k).const_mul C).mono' hh.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_); simpa only [norm_iteratedFDeriv_zero] using hC w
theorem temperate_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Function.HasTemperateGrowth f) : Function.HasTemperateGrowth (fderiv ℝ f) := by exact ⟨(contDiff_infty_iff_fderiv.mp hf.1).2, fun n => by simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n + 1)⟩
end PolynomialMoments  section SteinIdentity  variable {J : Type} [Fintype J] [DecidableEq J]
private theorem stein_stdGaussian (f : EuclideanSpace ℝ J → ℝ) (hf : Differentiable ℝ f) (a : EuclideanSpace ℝ J) (i₀ : Integrable f (stdGaussian (EuclideanSpace ℝ J))) (i₁ : Integrable (fun w => inner ℝ w a * f w) (stdGaussian (EuclideanSpace ℝ J))) (i₂ : Integrable (fun w => fderiv ℝ f w a) (stdGaussian (EuclideanSpace ℝ J))) : ∫ w, inner ℝ w a * f w ∂stdGaussian (EuclideanSpace ℝ J) = ∫ w, fderiv ℝ f w a ∂stdGaussian (EuclideanSpace ℝ J) := by
  have hleft (x : EuclideanSpace ℝ J) : f x * fderiv ℝ standardDensity x a = -(standardDensity x * (inner ℝ x a * f x)) := by rw [(hasFDerivAt_standardDensity x).fderiv]; simp [innerSL_apply_apply] <;> ring
  have hbp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := standardDensity) (v := a) ?_ ?_ ?_ (fun x _ => hf x) (fun x _ => (hasFDerivAt_standardDensity x).differentiableAt)
  · { rw [integral_stdGaussian_eq, integral_stdGaussian_eq]; simp only [hleft, mul_comm (fderiv ℝ f _ a) (standardDensity _), integral_neg] at hbp; linarith only [hbp] }; · { simpa only [mul_comm (fderiv ℝ f _ a) (standardDensity _)] using integrable_standardDensity_mul i₂ }; · { simp only [hleft]; exact (integrable_standardDensity_mul i₁).neg }; · { simpa only [mul_comm (f _) (standardDensity _)] using (integrable_standardDensity_mul i₀) }
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem stein_multivariateGaussian (G : Matrix J J ℝ) (hG : G.PosSemidef) (Φ : EuclideanSpace ℝ J → ℝ) (ht : Function.HasTemperateGrowth Φ) (j : J) : ∫ ζ, ζ j * Φ ζ ∂multivariateGaussian 0 G = ∫ ζ, fderiv ℝ Φ ζ (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) ∂multivariateGaussian 0 G := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt G) with hT; have hself : IsSelfAdjoint T := (CFC.sqrt_nonneg G).isSelfAdjoint.map _; have hTT : T (T (EuclideanSpace.single j 1)) = Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1) := (by rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hT, ← map_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg]); let ν := multivariateGaussian 0 G; let v := Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1); have hmap : MeasurePreserving T (stdGaussian (EuclideanSpace ℝ J)) ν := ⟨T.continuous.measurable, by simp only [ν, multivariateGaussian, zero_add, hT]⟩; have hΦ := (contDiff_infty_iff_fderiv.mp ht.1).1; have i₁ : Integrable (fun ζ => ζ j * Φ ζ) ν := integrable_temperate ν ((EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasTemperateGrowth.mul ht); have i₂ : Integrable (fun ζ => fderiv ℝ Φ ζ v) ν := integrable_temperate ν ((ContinuousLinearMap.apply ℝ ℝ v).hasTemperateGrowth.comp (temperate_fderiv ht)); have e1 (w : EuclideanSpace ℝ J) : inner ℝ w (T (EuclideanSpace.single j 1)) = (T w) j := by rw [real_inner_comm, ← hself.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]; simp [EuclideanSpace.inner_single_left, hself.adjoint_eq]
  have e2 (w) : fderiv ℝ (Φ ∘ T) w (T (EuclideanSpace.single j 1)) = fderiv ℝ Φ (T w) v := (by rw [((hΦ (T w)).hasFDerivAt.comp w T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hTT]); have hs := stein_stdGaussian (Φ ∘ T) (hΦ.comp T.differentiable) (T (EuclideanSpace.single j 1)) (hmap.integrable_comp_of_integrable (integrable_temperate ν ht)) (by simp_rw [e1]; exact hmap.integrable_comp_of_integrable i₁) (by simp_rw [e2]; exact hmap.integrable_comp_of_integrable i₂); simp_rw [e1, e2] at hs; change (∫ ζ, ζ j * Φ ζ ∂ν) = ∫ ζ, fderiv ℝ Φ ζ v ∂ν; rw [← hmap.map_eq, integral_map hmap.aemeasurable (hmap.map_eq.symm ▸ i₁.aestronglyMeasurable), integral_map hmap.aemeasurable (hmap.map_eq.symm ▸ i₂.aestronglyMeasurable)]; exact hs
end SteinIdentity  open MvPolynomial Matrix  variable {ι : Type} [Fintype ι] [DecidableEq ι]
private noncomputable abbrev evalEuclidean (P : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ := eval x.ofLp P
private theorem eval_temperate (P : MvPolynomial ι ℝ) : Function.HasTemperateGrowth (evalEuclidean P) := by
  change Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ ι => eval x.ofLp P)
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Function.HasTemperateGrowth.const c
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp => simp only [map_mul, eval_X]; exact hp.mul (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasTemperateGrowth
private theorem fderiv_evalEuclidean (P : MvPolynomial ι ℝ) (x v : EuclideanSpace ℝ ι) : fderiv ℝ (evalEuclidean P) x v = ∑ i, eval x.ofLp (pderiv i P) * v i := by
  have diff (Q : MvPolynomial ι ℝ) : Differentiable ℝ (evalEuclidean Q) := (eval_temperate Q).1.differentiable (by simp)
  induction P using MvPolynomial.induction_on with
  | C c => rw [show evalEuclidean (C c) = fun _ : EuclideanSpace ℝ ι => c by ext; simp [evalEuclidean]]; simp
  | add p q hp hq => rw [show evalEuclidean (p+q) = fun y => evalEuclidean p y + evalEuclidean q y by ext; simp [evalEuclidean], fderiv_fun_add (diff p x) (diff q x)]; simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp => let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j; rw [show evalEuclidean (p * X j) = fun y => evalEuclidean p y * L y by ext; simp [evalEuclidean, L], fderiv_fun_mul (diff p x) (L.differentiable x), L.fderiv]; simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply, mul_assoc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul, L, mul_left_comm, mul_comm, evalEuclidean]; simp [apply_ite, mul_add, Finset.sum_add_distrib, mul_ite, mul_left_comm]
theorem integrable_and_stein_eval_multivariateGaussian (G : Matrix ι ι ℝ) (hG : G.PosSemidef) : (∀ P : MvPolynomial ι ℝ, Integrable (fun x : EuclideanSpace ℝ ι => eval (fun i => x i) P) (multivariateGaussian 0 G)) ∧ ∀ (j : ι) (P : MvPolynomial ι ℝ), ∫ x : EuclideanSpace ℝ ι, eval (fun i => x i) (X j * P) ∂(multivariateGaussian 0 G) = ∑ k, G j k * ∫ x : EuclideanSpace ℝ ι, eval (fun i => x i) (pderiv k P) ∂(multivariateGaussian 0 G) := by let ν := multivariateGaussian 0 G; have hGsymm : G.IsSymm := (by rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian); have hi (P : MvPolynomial ι ℝ) := integrable_temperate ν (eval_temperate P); refine ⟨hi, fun j P => ?_⟩; have hst := stein_multivariateGaussian G hG (evalEuclidean P) (eval_temperate P) j; simp_rw [fderiv_evalEuclidean, (fun (i : ι) => show (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) i = G j i by change (G *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; exact hGsymm.apply j i)] at hst; simp only [map_mul, eval_X]; change (∫ x, x j * evalEuclidean P x ∂ν) = _; rw [hst, integral_finsetSum _ fun k _ => (hi (pderiv k P)).mul_const _]; simp_rw [integral_mul_const]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem integrable_and_stein_of_centeredGaussian {C : ι → ι → ℝ} {μ : Measure (ι → ℝ)} (h : WickMoments.IsCenteredGaussian C μ) (hs : ∀ i j, C i j = C j i) (hp : ∀ t : ι → ℝ, 0 ≤ ∑ i, ∑ j, t i * C i j * t j) : (∀ P : MvPolynomial ι ℝ, Integrable (fun ξ => eval ξ P) μ) ∧ ∀ (j : ι) (P : MvPolynomial ι ℝ), ∫ ξ, eval ξ (X j * P) ∂μ = ∑ k, C j k * ∫ ξ, eval ξ (pderiv k P) ∂μ := by haveI := h.1; have hC := WickMoments.posSemidef_of_covariance hs hp; let ν := multivariateGaussian 0 (Matrix.of C); have hmap : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) μ ν := ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, h.map_toLp hC⟩; obtain ⟨hi, hstein⟩ := integrable_and_stein_eval_multivariateGaussian (Matrix.of C) hC; have transfer (P : MvPolynomial ι ℝ) : ∫ x, evalEuclidean P x ∂ν = ∫ ξ, eval ξ P ∂μ := (hmap.integral_comp' (evalEuclidean P)).symm; refine ⟨fun P => hmap.integrable_comp_of_integrable (hi P), fun j P => ?_⟩; simpa only [transfer] using (show (∫ x, evalEuclidean (X j * P) x ∂ν) = ∑ k, C j k * ∫ x, evalEuclidean (pderiv k P) x ∂ν from hstein j P)
end YangMills.Construction.MomentMethod  end  section  open Filter  namespace YangMills.Construction.MomentLaw
-- Numbers
theorem linear_le_eps_pow_add (L : ℝ) (hL : 1 < L) (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ m : ℕ, A * m ≤ ε * L ^ m + C₂ := by have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hL; have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (A + 1) by positivity)); obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev; refine ⟨A * N, by positivity, fun m => ?_⟩; have hLm : 0 < L ^ m := (by positivity); rcases Nat.lt_or_ge m N with h | h; · { have h1 : (m : ℝ) ≤ N := (by exact_mod_cast h.le); nlinarith [(show 0 ≤ ε * L ^ m by positivity)] }; · { have h1 := hN m h; rw [pow_one, div_lt_div_iff₀ hLm (by positivity)] at h1; nlinarith [(show (0 : ℝ) ≤ A * N by positivity)] }
end YangMills.Construction.MomentLaw  end  namespace YangMills.Construction.MatrixCycleExpansion  variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
private noncomputable def pathThrough {k : ℕ} (a : ι) (P : Fin k → ι) (b : ι) : Fin (k + 2) → ι := Fin.snoc (α := fun _ => ι) (Fin.cons (α := fun _ => ι) a P) b
private lemma pathThrough_zero {k : ℕ} (a : ι) (P : Fin k → ι) (b : ι) : pathThrough a P b 0 = a := by change pathThrough a P b (Fin.castSucc (0 : Fin (k + 1))) = a; rw [pathThrough, Fin.snoc_castSucc, Fin.cons_zero]
private lemma pathThrough_cons {k : ℕ} (a d : ι) (P : Fin k → ι) (b : ι) : pathThrough a (Fin.cons (α := fun _ => ι) d P) b = Fin.cons (α := fun _ => ι) a (pathThrough d P b) := by unfold pathThrough; rw [Fin.cons_snoc_eq_snoc_cons]
private lemma list_prod_entry : ∀ (k : ℕ) (M : Fin (k + 1) → Matrix ι ι R) (a b : ι), (List.ofFn M).prod a b = ∑ P : Fin k → ι, ∏ i : Fin (k + 1), M i (pathThrough a P b i.castSucc) (pathThrough a P b i.succ) := fun k => by
  induction k with
  | zero => intro M a b; have h : pathThrough a (Fin.elim0 : Fin 0 → ι) b 1 = b := (by change pathThrough a Fin.elim0 b (Fin.last 1) = b; rw [pathThrough, Fin.snoc_last]); simp [List.ofFn_succ, Fintype.sum_unique]; rw [(show ∀ P : Fin 0 → ι, P = Fin.elim0 from fun P => Subsingleton.elim _ _) default, pathThrough_zero, h]
  | succ k ih =>
    intro M a b; rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]; rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun d _ => ?_; rw [ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => ?_
    change _ = ∏ i : Fin (k + 2), M i (pathThrough a (Fin.cons (α := fun _ => ι) d P) b i.castSucc) (pathThrough a (Fin.cons (α := fun _ => ι) d P) b i.succ); rw [pathThrough_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, pathThrough_zero]; congr 1
theorem trace_list_prod_eq (k : ℕ) (M : Fin (k + 1) → Matrix ι ι R) : Matrix.trace (List.ofFn M).prod = ∑ Q : Fin (k + 1) → ι, ∏ j, M j (Q j) (Q (finRotate (k + 1) j)) := by
  simp only [Matrix.trace, Matrix.diag_apply]; rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_; rw [list_prod_entry]; refine Finset.sum_congr rfl fun P _ => ?_; refine show _ = ∏ j, M j (Fin.cons (α := fun _ => ι) a P j) (Fin.cons (α := fun _ => ι) a P (finRotate (k + 1) j)) from Finset.prod_congr rfl fun j _ => ?_
  simp only [pathThrough, Fin.snoc_castSucc]
  induction j using Fin.lastCases with
  | last => rw [finRotate_last, Fin.succ_last, Fin.snoc_last, Fin.cons_zero]
  | cast i => rw [(show finRotate (k + 1) i.castSucc = i.succ by rw [finRotate_apply]; exact Fin.coeSucc_eq_succ), Fin.succ_castSucc, Fin.snoc_castSucc]
end YangMills.Construction.MatrixCycleExpansion  noncomputable section  open ComplexConjugate Matrix  namespace YangMills.Construction.SquareSummable
def adjointKernel {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) : 𝔸 → 𝔸 → ℂ := fun a b => conj (K b a)
def cyclicTraceTerm {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] {m : ℕ} (K : Fin m → 𝔸 → 𝔸 → ℂ) (a : Fin m → 𝔸) : ℂ := ∏ k : Fin m, K k (a k) (a (finRotate m k))
def alternatingKernels {𝔸 : Type*} [Countable 𝔸] [Nonempty 𝔸] (K : 𝔸 → 𝔸 → ℂ) (m : ℕ) : Fin m → 𝔸 → 𝔸 → ℂ := fun k => if Even (k : ℕ) then K else adjointKernel K
/-- Trace inequalities for cyclic series whose sums are already known from the kernel expansion. Only the alternating sums and the mixed series are needed. -/ def CyclicTraceProductBounds : Prop := ∀ (𝔸 : Type) [Countable 𝔸] [Nonempty 𝔸] (m : ℕ), 2 ≤ m → Even m → (∀ (A : 𝔸 → 𝔸 → ℂ) (z : ℂ), HasSum (cyclicTraceTerm (alternatingKernels A m)) z → z = (‖z‖ : ℂ) ∧ (∀ w, HasSum (cyclicTraceTerm (alternatingKernels (adjointKernel A) m)) w → w = z) ∧ ∀ j : ℕ, 1 ≤ j → ∀ w, HasSum (cyclicTraceTerm (alternatingKernels A (j*m))) w → w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ z.re ^ j) ∧ ∀ (B : Fin m → 𝔸 → 𝔸 → ℂ) (z : ℂ) (w : Fin m → ℂ), HasSum (cyclicTraceTerm B) z → (∀ k, HasSum (cyclicTraceTerm (alternatingKernels (B k) m)) (w k)) → ‖z‖ ≤ ∏ k, (w k).re ^ (1 / (m : ℝ))
end YangMills.Construction.SquareSummable  namespace YangMills.Construction.SquareSummable.CyclicTraceProducts  section Holder  variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private def orderedProd (f : ℕ → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ := (List.ofFn fun i : Fin n => f i).prod
private theorem orderedProd_succ (f : ℕ → Matrix ι ι ℂ) (n : ℕ) : orderedProd f (n + 1) = orderedProd f n * f n := by simp only [orderedProd, List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Fin.val_castSucc, Fin.val_last]
private theorem orderedProd_congr {f g : ℕ → Matrix ι ι ℂ} {N : ℕ} (h : ∀ i < N, f i = g i) : orderedProd f N = orderedProd g N := congrArg (fun u : Fin N → Matrix ι ι ℂ => (List.ofFn u).prod) (funext fun i => h i i.isLt)
private theorem orderedProd_add (f : ℕ → Matrix ι ι ℂ) (a b : ℕ) : orderedProd f (a + b) = orderedProd f a * orderedProd (fun i => f (a + i)) b := by simp only [orderedProd, List.ofFn_add, List.prod_append, Fin.val_castLE, Fin.val_natAdd]
private theorem orderedProd_succ' (f : ℕ → Matrix ι ι ℂ) (n : ℕ) : orderedProd f (n + 1) = f 0 * orderedProd (fun i => f (i + 1)) n := by simp only [orderedProd, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ]
private theorem orderedProd_mul_adjoint (g : ℕ → Matrix ι ι ℂ) (n : ℕ) (h : ∀ i, i + 1 < n → g (i + 1) = (g i)ᴴ) : orderedProd g n * (orderedProd g n)ᴴ = (g 0 * (g 0)ᴴ) ^ n := by
  induction n generalizing g with
  | zero => simp [orderedProd]
  | succ n ih =>
    rw [orderedProd_succ', conjTranspose_mul, mul_assoc, ← mul_assoc _ _ (g 0)ᴴ, ih (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]
    open Classical in exact if hn : n = 0 then (by simp [hn]) else (by rw [h 0 (by omega), conjTranspose_conjTranspose, ← mul_assoc, ← mul_pow_mul, mul_assoc, pow_succ])
private theorem orderedProd_alternating (C : Matrix ι ι ℂ) (n : ℕ) : orderedProd (fun i => if Even i then C else Cᴴ) (2 * n) = (C * Cᴴ) ^ n := by
  induction n with
  | zero => simp [orderedProd]
  | succ n ih => rw [Nat.mul_succ, orderedProd_succ, orderedProd_succ, ih, pow_succ]; simp [mul_assoc]
-- Gram traces
private def gramTrace (A : Matrix ι ι ℂ) (n : ℕ) : ℝ := (Matrix.trace ((A * Aᴴ) ^ n)).re
open Unitary in
private theorem trace_gram_eigen (A : Matrix ι ι ℂ) (n : ℕ) : Matrix.trace ((A * Aᴴ) ^ n) = (↑(∑ i, (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n) : ℂ) := by
  conv_lhs =>
    rw [(isHermitian_mul_conjTranspose_self A).spectral_theorem, ← map_pow, diagonal_pow, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp
private theorem gramTrace_eq_sum (A : Matrix ι ι ℂ) (n : ℕ) : gramTrace A n = ∑ i, (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n := by rw [gramTrace, trace_gram_eigen, Complex.ofReal_re]
private theorem gramTrace_nonneg (A : Matrix ι ι ℂ) (n : ℕ) : 0 ≤ gramTrace A n := by rw [gramTrace_eq_sum]; exact Finset.sum_nonneg fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) _
private theorem trace_gram_pow (A : Matrix ι ι ℂ) (n : ℕ) : Matrix.trace ((A * Aᴴ) ^ n) = ((gramTrace A n : ℝ) : ℂ) := by rw [gramTrace_eq_sum, trace_gram_eigen]
private theorem gramTrace_mul_le (A : Matrix ι ι ℂ) (n j : ℕ) (hj : 1 ≤ j) : gramTrace A (j * n) ≤ gramTrace A n ^ j := by rw [gramTrace_eq_sum, gramTrace_eq_sum, Nat.mul_comm j n]; simp_rw [pow_mul]; simpa only [Real.rpow_natCast] using Real.sum_rpow_le_rpow_sum Finset.univ (f := fun i => (isHermitian_mul_conjTranspose_self A).eigenvalues i ^ n) (fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) n) (show (1 : ℝ) ≤ j by exact_mod_cast hj)
open scoped ComplexOrder in
private theorem eq_zero_of_gramTrace_eq_zero {A : Matrix ι ι ℂ} {n : ℕ} (h : gramTrace A n = 0) : A = 0 := by rw [gramTrace_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (eigenvalues_self_mul_conjTranspose_nonneg A i) n)] at h; apply Matrix.self_mul_conjTranspose_eq_zero.mp; exact (isHermitian_mul_conjTranspose_self A).eigenvalues_eq_zero_iff.mp (funext fun i => eq_zero_of_pow_eq_zero (h i (Finset.mem_univ _)))
private theorem gramTrace_conjTranspose (A : Matrix ι ι ℂ) (n : ℕ) : gramTrace Aᴴ n = gramTrace A n := by rw [gramTrace, gramTrace, conjTranspose_conjTranspose, Matrix.trace_mul_pow_comm]
private theorem gramTrace_smul (A : Matrix ι ι ℂ) (c : ℝ) (n : ℕ) : gramTrace ((c : ℂ) • A) n = c ^ (2 * n) * gramTrace A n := by have h : ((c : ℂ) • A) * ((c : ℂ) • A)ᴴ = ((c : ℂ) ^ 2) • (A * Aᴴ) := (by rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [sq]); rw [gramTrace, gramTrace, h, smul_pow, Matrix.trace_smul, ← pow_mul, ← Complex.ofReal_pow, smul_eq_mul, Complex.re_ofReal_mul]
/- The squared Frobenius norm is the first Gram trace. Apply Cauchy–Schwarz
to the matrix inner product with weight one. -/
open scoped Matrix.Norms.Frobenius in
private theorem norm_trace_mul_sq_le (X Y : Matrix ι ι ℂ) : ‖Matrix.trace (X * Y)‖ ^ 2 ≤ gramTrace X 1 * gramTrace Y 1 := by have hnorm (A : Matrix ι ι ℂ) : gramTrace A 1 = ‖A‖ ^ 2 := (by rw [gramTrace, pow_one, ← Matrix.frobenius_norm_sq_eq_trace, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]); rw [hnorm, hnorm, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_trace_mul_le_frobenius_norm X Y) 2
private theorem trace_gram_one (X : Matrix ι ι ℂ) : Matrix.trace (X * Xᴴ) = (gramTrace X 1 : ℂ) := by simpa only [pow_one] using trace_gram_pow X 1
-- The finite Hölder bound
/-- Maximize the squared Frobenius norm among words of half the desired length. Rotating the first letter past the trace appends the adjoint of the last letter. Cauchy–Schwarz preserves maximality, so the alternating suffix can fill the word. -/ private theorem norm_trace_le_one_of_normalized {𝒜 : Set (Matrix ι ι ℂ)} (hfin : 𝒜.Finite) (hadj : ∀ C ∈ 𝒜, Cᴴ ∈ 𝒜) {n : ℕ} (hn : 1 ≤ n) (h1 : ∀ C ∈ 𝒜, gramTrace C n ≤ 1) (f : ℕ → Matrix ι ι ℂ) (hf : ∀ i < 2 * n, f i ∈ 𝒜) : ‖Matrix.trace (orderedProd f (2 * n))‖ ≤ 1 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega); have : Finite 𝒜 := hfin; let extend (c : Fin (n + 1) → 𝒜) (i : ℕ) : Matrix ι ι ℂ := if h : i < n + 1 then c ⟨i, h⟩ else 0; have : Nonempty (Fin (n + 1) → 𝒜) := ⟨fun _ => ⟨f 0, hf 0 (by omega)⟩⟩; obtain ⟨c, hmax⟩ := Finite.exists_max (fun c => gramTrace (orderedProd (extend c) (n + 1)) 1); let M := gramTrace (orderedProd (extend c) (n + 1)) 1; have hle (g : ℕ → Matrix ι ι ℂ) (hg : ∀ i ≤ n, g i ∈ 𝒜) : gramTrace (orderedProd g (n + 1)) 1 ≤ M := by
    have he : orderedProd g (n + 1) = orderedProd (extend (fun i => ⟨g i, hg i (by omega)⟩)) (n + 1) := orderedProd_congr fun i hi => by simp only [extend, dif_pos hi]
    rw [he]; exact hmax (fun i => ⟨g i, hg i (by omega)⟩)
  have hchain (k : ℕ) (hk : k ≤ n) : ∃ g : ℕ → Matrix ι ι ℂ, (∀ i ≤ n, g i ∈ 𝒜) ∧ gramTrace (orderedProd g (n + 1)) 1 = M ∧ ∀ i, n - k ≤ i → i < n → g (i + 1) = (g i)ᴴ := by
    induction k with
    | zero => exact ⟨extend c, fun i hi => (by simp only [extend, dif_pos (Nat.lt_succ_of_le hi)]; exact (c _).2), rfl, fun i h2 h3 => by omega⟩
    | succ k ih =>
      obtain ⟨g, hg, hM, hc⟩ := ih (by omega); let S := fun i => if i < n then g (i + 1) else (g n)ᴴ; let T := fun i => if i = 0 then (g 0)ᴴ else g (i - 1); have hS (i) (_ : i ≤ n) : S i ∈ 𝒜 := ite_mem.mpr ⟨fun hi => hg (i + 1) hi, fun _ => hadj _ (hg n le_rfl)⟩; have hT (i) (hi : i ≤ n) : T i ∈ 𝒜 := ite_mem.mpr ⟨fun _ => hadj _ (hg 0 (Nat.zero_le _)), fun _ => hg (i - 1) ((Nat.sub_le i 1).trans hi)⟩; refine ⟨S, hS, le_antisymm (hle S hS) ?_, fun i h2 h3 => ?_⟩
      · have eS : orderedProd S (n + 1) = orderedProd (fun i => g (i + 1)) n * (g n)ᴴ := by
          rw [orderedProd_succ, show S n = (g n)ᴴ by simp [S]]
          exact congrArg (· * (g n)ᴴ) (orderedProd_congr fun i hi => if_pos hi)
        have eT : orderedProd T (n + 1) = (g 0)ᴴ * orderedProd g n := (by rw [orderedProd_succ']; simp [T]); have hcs := norm_trace_mul_sq_le (orderedProd S (n + 1)) (orderedProd T (n + 1))ᴴ
        rw [(show Matrix.trace (orderedProd S (n + 1) * (orderedProd T (n + 1))ᴴ) = (M : ℂ) by
          rw [eS, eT, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, Matrix.trace_mul_comm, ← hM, ← trace_gram_one]
          nth_rw 1 [orderedProd_succ' g]
          rw [orderedProd_succ g, conjTranspose_mul]; simp only [mul_assoc]), Complex.norm_real, Real.norm_eq_abs, sq_abs, gramTrace_conjTranspose _ 1] at hcs
        have hbound := hcs.trans (mul_le_mul_of_nonneg_left (hle T hT) (gramTrace_nonneg _ 1)); by_contra! hlt; rw [sq] at hbound; exact (not_lt.mpr hbound) (mul_lt_mul_of_pos_right hlt ((gramTrace_nonneg _ 1).trans_lt hlt))
      · simp only [S, if_pos h3]; split
        · { exact hc (i + 1) (by omega) (by omega) }; · { rw [show i + 1 = n by omega] }
  obtain ⟨g, hg, hM, hc⟩ := hchain n le_rfl; have hM1 : M ≤ 1 := (by have h := h1 _ (hg 0 (Nat.zero_le _)); rwa [gramTrace, ← orderedProd_mul_adjoint g _ (fun i hi => hc i (by omega) (by omega)), trace_gram_one, Complex.ofReal_re, hM] at h); rw [two_mul, orderedProd_add, ← sq_le_one_iff₀ (norm_nonneg _)]; exact (norm_trace_mul_sq_le _ _).trans (mul_le_one₀ ((hle f (fun i hi => hf _ (by omega))).trans hM1) (gramTrace_nonneg _ 1) ((hle _ (fun i hi => hf _ (by omega))).trans hM1))
private theorem orderedProd_smul (f : ℕ → Matrix ι ι ℂ) (c : ℕ → ℝ) (N : ℕ) : orderedProd (fun k => (c k : ℂ) • f k) N = ((∏ k ∈ Finset.range N, c k : ℝ) : ℂ) • orderedProd f N := by
  induction N with
  | zero => simp [orderedProd]
  | succ N ih => rw [orderedProd_succ, orderedProd_succ, ih, Finset.prod_range_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl
private theorem norm_trace_orderedProd_le_holder {n : ℕ} (hn : 1 ≤ n) (f : ℕ → Matrix ι ι ℂ) : ‖Matrix.trace (orderedProd f (2 * n))‖ ≤ ∏ k ∈ Finset.range (2 * n), gramTrace (f k) n ^ (1 / ((2 * n : ℕ) : ℝ)) := by
  classical
  let c (k) := gramTrace (f k) n ^ (1 / ((2 * n : ℕ) : ℝ)); let g (k) := (((c k)⁻¹ : ℝ) : ℂ) • f k; have hp (k) : c k ^ (2 * n) = gramTrace (f k) n := (by unfold c; rw [one_div, Real.rpow_inv_natCast_pow (gramTrace_nonneg _ _) (by omega)]); have hg1 (k) : gramTrace (g k) n ≤ 1 := (by unfold g; rw [gramTrace_smul, inv_pow, hp]; exact inv_mul_le_one); have hrec (k) : f k = (c k : ℂ) • g k := by open Classical in exact if h : c k = 0 then (by simp [h, (eq_zero_of_gramTrace_eq_zero ((hp k).symm.trans (by rw [h, zero_pow (show 2 * n ≠ 0 by omega)])))]) else (by simp [g, smul_smul, h])
  let 𝒜 := g '' Set.Iio (2 * n) ∪ (fun k => (g k)ᴴ) '' Set.Iio (2 * n); have hfin : 𝒜.Finite := ((Set.finite_Iio _).image g).union ((Set.finite_Iio _).image fun k => (g k)ᴴ); have hP : 0 ≤ ∏ k ∈ Finset.range (2 * n), c k := Finset.prod_nonneg fun k _ => Real.rpow_nonneg (gramTrace_nonneg _ _) _; rw [orderedProd_congr (fun i _ => hrec i), orderedProd_smul, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hP]
  have hc : ∀ C ∈ 𝒜, Cᴴ ∈ 𝒜 ∧ gramTrace C n ≤ 1 := by
    rintro C (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
    · exact ⟨Or.inr ⟨k,hk,rfl⟩,hg1 k⟩
    · exact ⟨Or.inl ⟨k,hk,(conjTranspose_conjTranspose _).symm⟩,(gramTrace_conjTranspose _ n).trans_le (hg1 k)⟩
  exact mul_le_of_le_one_right hP (norm_trace_le_one_of_normalized hfin (fun C h => (hc C h).1) hn (fun C h => (hc C h).2) g (fun k hk => Or.inl ⟨k,hk,rfl⟩))
end Holder  section Kernels  open Filter Topology  variable {𝔸 : Type} [Countable 𝔸] [Nonempty 𝔸] [DecidableEq 𝔸]
private def restrictKernel (A : 𝔸 → 𝔸 → ℂ) (D : Finset 𝔸) : Matrix D D ℂ := fun a b => A a b
private theorem restrictKernel_adjointKernel (A : 𝔸 → 𝔸 → ℂ) (D : Finset 𝔸) : restrictKernel (adjointKernel A) D = (restrictKernel A D)ᴴ := by ext a b; simp [restrictKernel, adjointKernel, Matrix.conjTranspose_apply]
private theorem sum_piFinset_eq_trace_restrict (Bn : ℕ → 𝔸 → 𝔸 → ℂ) {m : ℕ} (hm : 1 ≤ m) (D : Finset 𝔸) : ∑ α ∈ Fintype.piFinset (fun _ : Fin m => D), cyclicTraceTerm (fun k : Fin m => Bn k) α = Matrix.trace (orderedProd (fun i => restrictKernel (Bn i) D) m) := by obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩; rw [orderedProd, MatrixCycleExpansion.trace_list_prod_eq]; symm; exact Finset.sum_bij (fun a _ k => ((a k : D) : 𝔸)) (fun a _ => by simp [Fintype.mem_piFinset]) (fun a _ b _ h => funext fun k => Subtype.ext (congrFun h k)) (fun α hα => ⟨fun k => ⟨α k, Fintype.mem_piFinset.mp hα k⟩, Finset.mem_univ _, rfl⟩) (fun a _ => rfl)
private theorem tendsto_partial_cyclicTrace {m : ℕ} {B : Fin m → 𝔸 → 𝔸 → ℂ} {z : ℂ} (hB : HasSum (cyclicTraceTerm B) z) : Tendsto (fun D : Finset 𝔸 => ∑ α ∈ Fintype.piFinset (fun _ : Fin m => D), cyclicTraceTerm B α) atTop (𝓝 z) := by rw [HasSum, SummationFilter.unconditional_filter] at hB; refine hB.comp (f := fun D : Finset 𝔸 => Fintype.piFinset (fun _ : Fin m => D)) (tendsto_atTop.mpr fun S => ?_); filter_upwards [eventually_ge_atTop (S.biUnion fun α => Finset.univ.image α)] with D hD α hα; exact Fintype.mem_piFinset.mpr fun k => hD (Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
private theorem sum_piFinset_alternating (A : 𝔸 → 𝔸 → ℂ) {n : ℕ} (hn : 1 ≤ n) (D : Finset 𝔸) : ∑ α ∈ Fintype.piFinset (fun _ : Fin (2 * n) => D), cyclicTraceTerm (alternatingKernels A (2 * n)) α = ((gramTrace (restrictKernel A D) n : ℝ) : ℂ) := by refine (sum_piFinset_eq_trace_restrict (fun i => if Even i then A else adjointKernel A) (by omega : 1 ≤ 2 * n) D).trans ?_; rw [← trace_gram_pow, ← orderedProd_alternating]; congr 2; funext i; simp only [apply_ite (fun B => restrictKernel B D), restrictKernel_adjointKernel]
private theorem alternating_limit {n : ℕ} (hn : 1 ≤ n) {A : 𝔸 → 𝔸 → ℂ} {z : ℂ} (hs : HasSum (cyclicTraceTerm (alternatingKernels A (2 * n))) z) : z = (‖z‖ : ℂ) ∧ Tendsto (fun D : Finset 𝔸 => gramTrace (restrictKernel A D) n) atTop (𝓝 z.re) := by have ht := tendsto_partial_cyclicTrace hs; simp_rw [sum_piFinset_alternating A hn] at ht; have h := ht.norm; simp only [Complex.norm_real, Real.norm_of_nonneg (gramTrace_nonneg _ _)] at h; have hz : z = (‖z‖ : ℂ) := tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp h); exact ⟨hz, by rwa [hz, Complex.ofReal_re]⟩
end Kernels
open Filter Topology in
theorem cyclicTraceProductBounds_holds : CyclicTraceProductBounds := fun 𝔸 _ _ m hm hEven => by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := even_iff_exists_two_mul.mp hEven; have hn : 1 ≤ n := (by omega); refine ⟨@fun A z hA => ?_, @fun B z w hs hw => ?_⟩
  · obtain ⟨hx, hxt⟩ := alternating_limit hn hA; refine ⟨hx, fun w hw => ?_, fun j hj w hw => ?_⟩
    · obtain ⟨hy, hyt⟩ := alternating_limit hn hw; apply Complex.ext
      · { exact tendsto_nhds_unique hyt (hxt.congr fun D => by rw [restrictKernel_adjointKernel, gramTrace_conjTranspose _ n]) }; · { rw [hx, hy, Complex.ofReal_im, Complex.ofReal_im] }
    · rw [show j * (2 * n) = 2 * (j * n) by ring] at hw; obtain ⟨hy, hyt⟩ := alternating_limit (Nat.mul_pos hj hn) hw; refine ⟨by rw [hy, Complex.ofReal_im], by rw [hy, Complex.ofReal_re]; exact norm_nonneg _, ?_⟩; exact le_of_tendsto_of_tendsto' hyt (hxt.pow j) fun D => gramTrace_mul_le _ n j hj
  · have hR : Tendsto (fun D : Finset 𝔸 => ∏ k : Fin (2*n), gramTrace (restrictKernel (B k) D) n ^ (1 / ((2*n : ℕ) : ℝ))) atTop (𝓝 (∏ k, (w k).re ^ (1 / ((2*n : ℕ) : ℝ)))) := tendsto_finsetProd _ fun k _ => (alternating_limit hn (hw k)).2.rpow_const (Or.inr (by positivity)); refine le_of_tendsto_of_tendsto' (tendsto_partial_cyclicTrace hs).norm hR fun D => ?_; let f (i : ℕ) := if h : i < 2 * n then B ⟨i, h⟩ else 0; have hf (i : Fin (2*n)) : f i = B i := (by simp [f]); have hsum := sum_piFinset_eq_trace_restrict f (by omega : 1 ≤ 2 * n) D; rw [show (fun i : Fin (2*n) => f i) = B from funext hf] at hsum; have hbound := norm_trace_orderedProd_le_holder hn (fun i => restrictKernel (f i) D); rw [← Fin.prod_univ_eq_prod_range (fun i => gramTrace (restrictKernel (f i) D) n ^ (1 / ((2*n : ℕ) : ℝ))) (2*n)] at hbound; simpa only [hsum, hf] using hbound
end YangMills.Construction.SquareSummable.CyclicTraceProducts  end  namespace YangMills.Construction.AdmissibleConstants
def GridOffsetAvoidsPoints : Prop := ∀ (a l ε : ℝ) (m n : ℕ), 0 < a → 0 < ε → l = m * a → (n : ℝ) * (6 * ε / a + 1) < m → ∀ α : Fin n → ℝ, ∃ j : ℤ, ∀ (i : Fin n) (k : ℤ), 3 * ε ≤ |α i - (a * ((j : ℝ) + 1 / 2) + l * k)|
private lemma card_Ioo_floor_ceil_le (t w : ℝ) (hw : 0 ≤ w) : ((Finset.Ioo ⌊t⌋ ⌈t + w⌉).card : ℝ) ≤ w + 1 := by rw [Int.card_Ioo, (fun (z : ℤ) => show (z.toNat : ℝ) = max (z : ℝ) 0 by exact_mod_cast Int.toNat_eq_max z)]; push_cast; exact max_le (by linarith [Int.ceil_lt_add_one (t+w), Int.lt_floor_add_one t]) (by positivity)
theorem gridOffsetAvoidsPoints_holds : GridOffsetAvoidsPoints := fun a l ε m n ha hε hl hcount α => by
  classical
  have hw0 : 0 ≤ 6 * ε / a := (by positivity); let t : Fin n → ℝ := fun i => (α i - a / 2 - 3 * ε) / a; let bad : Fin n → Finset ℤ := fun i => (Finset.Ioo ⌊t i⌋ ⌈t i + 6 * ε / a⌉).image (fun u => u % (m : ℤ)); let all : Finset ℤ := Finset.univ.biUnion bad; have hbad (i) : ((bad i).card : ℝ) ≤ 6 * ε / a + 1 := le_trans (by exact_mod_cast Finset.card_image_le) (card_Ioo_floor_ceil_le (t i) _ hw0); have hall : (all.card : ℝ) < m := by refine ((Nat.cast_le (α := ℝ)).mpr (show all.card ≤ ∑ i, (bad i).card from Finset.card_biUnion_le)).trans_lt (lt_of_le_of_lt ?_ hcount); rw [Nat.cast_sum]; simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun i => ((bad i).card : ℝ)) _ (fun i _ => hbad i)
  have hcard : all.card < (Finset.Ico (0 : ℤ) m).card := (by simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]; exact_mod_cast hall); obtain ⟨j, hj, hjall⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard; rw [Finset.mem_Ico] at hj; refine ⟨j, fun i k => ?_⟩; by_contra hlt; rw [not_le, abs_lt] at hlt; obtain ⟨hlow, hhigh⟩ := hlt; subst hl; apply hjall; refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j + m * k, ?_, ?_⟩⟩
  · have hsum : t i + 6 * ε / a = (α i - a / 2 + 3 * ε) / a := (by unfold t; ring); rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, hsum]; unfold t; rw [div_lt_iff₀ ha, lt_div_iff₀ ha]; push_cast
    constructor <;> linarith
  · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hj.1 hj.2
end YangMills.Construction.AdmissibleConstants  namespace YangMills.Construction.ColdStepAtMirrorFrames.SymmetricSystemGreenDecay  variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem isUnit_det_of_coercive (M : Matrix ι ι ℝ) {lam : ℝ} (hl : 0 < lam) (hc : ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ ∑ i, x i * M.mulVec x i) : IsUnit M.det := by rw [isUnit_iff_ne_zero]; intro h0; obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; have h1 := hc v; simp only [hMv, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1; have hs : ∑ i, v i ^ 2 ≤ 0 := (by by_contra hcon; linarith [(mul_pos hl (not_le.mp hcon) : 0 < lam * ∑ i, v i ^ 2)]); apply hv; funext i; simpa using (le_antisymm ((show v i ^ 2 ≤ ∑ j, v j ^ 2 from Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs) (sq_nonneg _) : v i ^ 2 = 0)
theorem abs_dotProduct_inv_mulVec_le (H : Matrix ι ι ℝ) {lam : ℝ} (hlam : 0 < lam) (hfloor : ∀ v : ι → ℝ, lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ H.mulVec v) (l l' : ι → ℝ) : |l ⬝ᵥ H⁻¹.mulVec l'| ≤ lam⁻¹ * (∑ b, |l b|) * ∑ b, |l' b| := by
  let w := H⁻¹.mulVec l'
  have hfl := hfloor w
  rw [show H.mulVec w = l' by unfold w; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_coercive H hlam hfloor), Matrix.one_mulVec], dotProduct_comm] at hfl
  let S := Real.sqrt (∑ b, w b ^ 2)
  have hdot (m : ι → ℝ) : |m ⬝ᵥ w| ≤ (∑ b, |m b|) * S := by rw [dotProduct, Finset.sum_mul]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (Finset.single_le_sum (f := fun b => w b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) (abs_nonneg _)))
  have hS : S ≤ lam⁻¹ * ∑ b, |l' b| := by
    rcases le_or_gt S 0 with h|h
    · exact h.trans (by positivity)
    rw [le_inv_mul_iff₀ hlam]; apply le_of_mul_le_mul_right _ h; rw [mul_assoc, ← sq, show S ^ 2 = ∑ b, w b ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hfl.trans ((le_abs_self _).trans (hdot l'))
  rw [mul_comm lam⁻¹, mul_assoc]; exact (hdot l).trans (mul_le_mul_of_nonneg_left hS (by positivity))
