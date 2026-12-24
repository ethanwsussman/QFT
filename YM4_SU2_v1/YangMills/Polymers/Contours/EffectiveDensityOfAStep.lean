import YangMills.Polymers.Contours.LumpsOnATorus
noncomputable section
open scoped Quaternion
open MeasureTheory
open scoped Topology

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields
variable {n : ℕ}
def StepParameters.weightRate (p : StepParameters) : ℝ := p.rt / 2 ^ 10
def StepParameters.decayRate (p : StepParameters) : ℝ := p.rt / 2 ^ 12
def StepParameters.weight (p : StepParameters) (m : ℕ) : ℝ :=
  max 1 (((m : ℝ) / p.n₁) ^ 16000) * Real.exp (p.weightRate * m)
def clusterRange (x : ℝ) : ℕ := ⌈x ^ ((1 : ℝ) / 100)⌉₊

theorem clusterRange_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < clusterRange x :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx _)

theorem clusterRange_le_rpow_hundredth_add_one {x : ℝ} (hx : 0 ≤ x) :
    (clusterRange x : ℝ) ≤ x ^ ((1 : ℝ) / 100) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx _)).le

theorem clusterRange_le_two_mul_rpow_hundredth {x : ℝ} (hx : 1 ≤ x) :
    (clusterRange x : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 100) := by
  have h : 1 ≤ x ^ ((1 : ℝ) / 100) := Real.one_le_rpow hx (by norm_num)
  exact (clusterRange_le_rpow_hundredth_add_one (zero_le_one.trans hx)).trans (by linarith only [h])

theorem clusterRange_pow_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : (clusterRange x : ℝ) ^ k ≤ 2 ^ k * x ^ ((k : ℝ) / 100) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (clusterRange_le_two_mul_rpow_hundredth hx) k).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hx), show (1 : ℝ) / 100 * k = k / 100 by ring]

theorem clusterRange_fourth_power_le {x : ℝ} (hx : 1 ≤ x) : (clusterRange x : ℝ) ^ 4 ≤ 16 * x ^ ((1 : ℝ) / 25) := by
  convert clusterRange_pow_le hx 4 using 1 <;> norm_num

private theorem pow_rpow_hundredth {x : ℝ} (hx : 0 ≤ x) : (x ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = x := by
  simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hx (n := 100) (by decide)

theorem le_rpow_hundredth_of_pow_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ (100 : ℕ) ≤ y) : x ≤ y ^ ((1 : ℝ) / 100) := by
  have hroot := Real.rpow_le_rpow (pow_nonneg hx _) h (by norm_num : 0 ≤ (1 : ℝ) / 100)
  rwa [pow_rpow_hundredth hx] at hroot

theorem le_clusterRange_of_nat_pow_le {x : ℝ} {m : ℕ} (h : (m : ℝ) ^ 100 ≤ x) : m ≤ clusterRange x :=
  Nat.cast_le.mp ((le_rpow_hundredth_of_pow_le (Nat.cast_nonneg m) h).trans (Nat.le_ceil _ : _ ≤ (clusterRange x : ℝ)))

theorem clusterRange_le_mul_of_le_pow {x y : ℝ} {m : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ (m : ℝ) ^ 100 * y) : clusterRange x ≤ m * clusterRange y := by
  refine Nat.ceil_le.mpr ?_; push_cast
  calc
    x ^ ((1 : ℝ) / 100) ≤ ((m : ℝ) ^ (100 : ℕ) * y) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow hx h (by norm_num)
    _ = (m : ℝ) * y ^ ((1 : ℝ) / 100) := by
      have hm : 0 ≤ (m : ℝ) ^ (100 : ℕ) := pow_nonneg (Nat.cast_nonneg m) _
      rw [Real.mul_rpow hm hy, pow_rpow_hundredth (Nat.cast_nonneg m)]
    _ ≤ (m : ℝ) * (clusterRange y : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m)

theorem clusterRange_le_two_mul_of_le_two_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 2 * y) :
    clusterRange x ≤ 2 * clusterRange y := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := le_self_pow₀ (by norm_num) (by decide)
  exact clusterRange_le_mul_of_le_pow (m := 2) hx hy (h.trans (mul_le_mul_of_nonneg_right h2 hy))

theorem rpow_hundredth_le_add_one_of_le_add {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + d)
    (hd : d ≤ 100 * y ^ ((99 : ℝ) / 100)) : x ^ ((1 : ℝ) / 100) ≤ y ^ ((1 : ℝ) / 100) + 1 := by
  let a := y ^ ((1 : ℝ) / 100)
  have ha : 0 ≤ a := Real.rpow_nonneg hy _
  have ha100 : a ^ (100 : ℕ) = y := by
    simpa only [a, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hy (n := 100) (by decide)
  have ha99 : a ^ (99 : ℕ) = y ^ ((99 : ℝ) / 100) := by
    dsimp [a]; rw [← Real.rpow_mul_natCast hy]
    apply congrArg (fun t : ℝ => y ^ t); norm_num
  have hpow : x ≤ (a + 1) ^ (100 : ℕ) := by
    calc
      x ≤ y + d := hxy
      _ ≤ a ^ (100 : ℕ) + 100 * a ^ (99 : ℕ) := by rw [ha100, ha99]; exact add_le_add le_rfl hd
      _ ≤ (a + 1) ^ (100 : ℕ) := by simpa using pow_add_mul_le_add_pow (a := a) (b := 1) ha (by positivity) 100
  calc
    x ^ ((1 : ℝ) / 100) ≤ ((a + 1) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow hx hpow (by norm_num)
    _ = a + 1 := pow_rpow_hundredth (by positivity)

theorem clusterRange_le_add_one_of_rpow_le {x y : ℝ}
    (h : x ^ ((1 : ℝ) / 100) ≤ y ^ ((1 : ℝ) / 100) + 1) : clusterRange x ≤ clusterRange y + 1 := by
  refine Nat.ceil_le.mpr ?_; push_cast; exact h.trans (add_le_add (Nat.le_ceil _) le_rfl)

theorem clusterRange_le_add_one_of_le_add {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + d)
    (hd : d ≤ 100 * y ^ ((99 : ℝ) / 100)) : clusterRange x ≤ clusterRange y + 1 :=
  clusterRange_le_add_one_of_rpow_le (rpow_hundredth_le_add_one_of_le_add hx hy hxy hd)

abbrev LocalDensity : Type := (n : ℕ) → TorusSite n → TorusField n → ℝ
def centered (f : LocalDensity) (n : ℕ) (y : TorusSite n) (U : TorusField n) : ℝ := f n y U - f n y (trivialField n)
def bondFrom (y : TorusSite n) (b : (Fin 4 → ℤ) × Fin 4) : TorusBond n := (y + siteOfInt b.1, b.2)
def FieldsAgreeNear {n' : ℕ} (U : TorusField n) (U' : TorusField n') (y : TorusSite n)
    (y' : TorusSite n') (m : ℕ) : Prop := ∀ b : (Fin 4 → ℤ) × Fin 4, BondOffsetInBox m b →
    U (bondFrom y b).1 (bondFrom y b).2 = U' (bondFrom y' b).1 (bondFrom y' b).2
def secondDerivLimit (f : LocalDensity) (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => mixedDeriv (f n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X']
def linearPotential (A : Fin 4 → Fin 4 → imaginaryQuaternions) (b : (Fin 4 → ℤ) × Fin 4) : imaginaryQuaternions :=
  (1 / 2 : ℝ) • ∑ ν, ((b.1 ν : ℤ) : ℝ) • A ν b.2
def DerivDecay (p : StepParameters) (h : LocalDensity) (e : ℕ → ℕ → ℝ) : Prop :=
  ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold p.threshold W →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      |mixedDeriv (h n y) W c X| ≤ e k (supportDiam y c)
def LocalComparison (p : StepParameters) (h : LocalDensity) (e : ℕ → ℝ) : Prop :=
  ∀ n n' [NeZero n] [NeZero n'], p.n₀ ≤ n → p.n₀ ≤ n' →
    ∀ (y : TorusSite n) (y' : TorusSite n') (W : TorusField n) (W' : TorusField n') (m : ℕ),
      2 * m + 2 < n → 2 * m + 2 < n' → IsCold p.threshold W → IsCold p.threshold W' → FieldsAgreeNear W W' y y' m →
      ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
        (∀ l, BondOffsetInBox m (b l)) → AreUnitVectors X → |mixedDeriv (h n y) W (fun l => bondFrom y (b l)) X
          - mixedDeriv (h n' y') W' (fun l => bondFrom y' (b l)) X| ≤ e m
structure ColdExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) :
    Prop where
  positive : ∀ n [NeZero n], p.n₀ ≤ n → ∀ U : TorusField n, IsCold p.threshold U → 0 < D n U
  smooth : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (U : TorusField n), IsCold p.threshold U →
    ContDiffThreeAt (f n y) U
  gauge : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (U : TorusField n),
    IsCold p.threshold U → f n y (gaugeTransform g U) = f n y U
  translation : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y u : TorusSite n) (U : TorusField n),
    IsCold p.threshold U → f n y (TorusFields.translate u U) = f n (y + u) U
  form : ∀ n [NeZero n], p.n₀ ≤ n → ∀ U : TorusField n, IsCold p.threshold U →
    Real.log (D n U) - Real.log (D n (trivialField n)) =
      -x * actionAtLevel p.coupling p.side t Finset.univ U + ∑ y, centered f n y U
  decay : DerivDecay p f fun k m => (if k = 3 then p.E₃ else p.E) / p.weight m
  local_density : LocalComparison p (centered f) fun m => p.E / p.weight m
  no_curvature_term : ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions, (∀ μ ν, A μ ν = - A ν μ) →
    (∀ μ ν, A' μ ν = - A' ν μ) →
    HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
      secondDerivLimit f cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2)) 0
structure LabelSpace where
  Ω : Type
  [mΩ : MeasurableSpace Ω] [sbΩ : StandardBorelSpace Ω]
  μ : Measure Ω
  [sfμ : SigmaFinite μ]
  act : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)), (TorusSite n → UnitQuaternion) → (Y → Ω) → (Y → Ω)
  act_borel : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)),
    Measurable fun q : (TorusSite n → UnitQuaternion) × (Y → Ω) => act Y q.1 q.2
  act_one : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (ω : Y → Ω), act Y (fun _ => 1) ω = ω
  act_mul : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion) (ω : Y → Ω),
    act Y (g * g') ω = act Y g (act Y g' ω)
  act_keeps : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion),
    MeasurePreserving (act Y g) (Measure.pi fun _ : Y => μ) (Measure.pi fun _ : Y => μ)
  act_local : ∀ {n : ℕ} [NeZero n] (Y Y' : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion)
    (ω : Y → Ω) (ω' : Y' → Ω) (y : TorusSite n) (hy : y ∈ Y) (hy' : y ∈ Y'),
    (∀ z, supDist z y ≤ 1 → g z = g' z) → (∀ z, supDist z y ≤ 1 → (z ∈ Y ↔ z ∈ Y')) →
    (∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), supDist z y ≤ 1 → ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) →
    act Y g ω ⟨y, hy⟩ = act Y' g' ω' ⟨y, hy'⟩
  act_free : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) (ω : Y → Ω)
    (y : Y), (∀ z, supDist z (y : TorusSite n) ≤ 1 → g z = 1) → act Y g ω y = ω y
attribute [instance] LabelSpace.mΩ LabelSpace.sbΩ LabelSpace.sfμ
def thickening (m : ℕ) (X : Finset (TorusSite n)) [NeZero n] : Finset (TorusSite n) :=
  open Classical in Finset.univ.filter fun z => ∃ w ∈ X, supDist z w ≤ m
def ChainConnected (r : ℕ) (Y : Finset (TorusSite n)) : TorusSite n → TorusSite n → Prop :=
  Relation.ReflTransGen fun u v => u ∈ Y ∧ v ∈ Y ∧ supDist u v ≤ r
open Classical in
def chainComponents [NeZero n] (r : ℕ) (Y : Finset (TorusSite n)) : Finset (Finset (TorusSite n)) :=
  Y.image fun y => Y.filter (ChainConnected r Y y)
def IsHullState [NeZero n] (p : StepParameters) (r : ℕ) (U : TorusField n) (Y : Finset (TorusSite n)) : Prop :=
  thickening (2 * r) (torusHotSites p U) ⊆ Y ∧ ∀ X ∈ chainComponents r Y, ∃ l ∈ torusHotLumps p U, (l ∩ X).Nonempty
def ballCoverNumber [NeZero n] (m : ℕ) (X : Finset (TorusSite n)) : ℕ :=
  sInf {k | ∃ C : Finset (TorusSite n), C.card = k ∧ X ⊆ thickening m C}
open Classical in
def excessLength [NeZero n] (p : StepParameters) (r : ℕ) (X : Finset (TorusSite n)) (U : TorusField n) : ℕ :=
  ballCoverNumber (4 * r) (X \ thickening (4 * r) (((torusHotLumps p U).filter (· ⊆ X)).image lumpCenter))
def IsBlockTorusSide (p : StepParameters) (n : ℕ) : Prop := p.side ∣ n ∧ p.side * p.n₀ ≤ n
theorem IsBlockTorusSide.of_coarse_floor {p : StepParameters} {n : ℕ} (hn : p.n₀ ≤ n) :
    IsBlockTorusSide p (n * p.side) :=
  ⟨Dvd.intro_left n rfl, by
    simpa only [Nat.mul_comm p.n₀ p.side] using Nat.mul_le_mul_right p.side hn⟩

theorem IsBlockTorusSide.coarse_floor {p : StepParameters} {n : ℕ} (h : IsBlockTorusSide p n) : p.n₀ ≤ n :=
  (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne p.side))).trans h.2

theorem IsBlockTorusSide.mul_side {p : StepParameters} {n : ℕ} (h : IsBlockTorusSide p n) :
    IsBlockTorusSide p (n * p.side) := IsBlockTorusSide.of_coarse_floor h.coarse_floor
def translateSet [NeZero n] (u : TorusSite n) (Y : Finset (TorusSite n)) : Finset (TorusSite n) :=
  open Classical in Finset.univ.filter fun z => z + u ∈ Y
def translateLabel [NeZero n] {Ω : Type} (u : TorusSite n) (Y : Finset (TorusSite n)) (ω : Y → Ω) :
    translateSet u Y → Ω :=
  fun z => ω ⟨z.1 + u, (by classical exact (Finset.mem_filter.mp z.2).2)⟩
def IsBlockTranslation (p : StepParameters) (u : TorusSite n) : Prop :=
  ∃ v : Fin 4 → ℤ, u = siteOfInt fun i => (p.side : ℤ) * v i
def SameBlockPosition (p : StepParameters) {n' : ℕ} (y : TorusSite n) (y' : TorusSite n') : Prop :=
  ∀ i, (((y i).cast : ℤ) - ((y' i).cast : ℤ)) % (p.side : ℤ) = 0
def CongruentInBoxes {n' : ℕ} (X : Finset (TorusSite n)) (X' : Finset (TorusSite n')) (y : TorusSite n)
    (y' : TorusSite n') (m : ℕ) : Prop := (∀ z ∈ X, ∃ h, OffsetInBox m h ∧ z = y + siteOfInt h) ∧ (∀ z ∈ X', ∃ h,
    OffsetInBox m h ∧ z = y' + siteOfInt h) ∧ ∀ h, OffsetInBox m h → (y + siteOfInt h ∈ X ↔ y' + siteOfInt h ∈ X')
def LabelsAgreeNear {Ω : Type} {n' : ℕ} (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Ω) (ω' : Y' →
    Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (X : Finset (TorusSite n)) : Prop := ∀ h, OffsetInBox m h →
    ∀ (hz : y + siteOfInt h ∈ Y) (hz' : y' + siteOfInt h ∈ Y'), y + siteOfInt h ∈ X → ω ⟨_, hz⟩ = ω' ⟨_, hz'⟩
def FieldsAgreeOnSet {n' : ℕ} (U : TorusField n) (U' : TorusField n') (y : TorusSite n) (y' : TorusSite n')
    (m : ℕ) (X : Finset (TorusSite n)) : Prop := ∀ b : (Fin 4 → ℤ) × Fin 4, BondOffsetInBox m b →
    (bondFrom y b).1 ∈ X → (bondFrom y b).1 + TorusFields.unitStep n b.2 ∈ X →
    U (bondFrom y b).1 (bondFrom y b).2 = U' (bondFrom y' b).1 (bondFrom y' b).2
def StatesAgreeNear (p : StepParameters) {Ω : Type} [NeZero n] {n' : ℕ} (U : TorusField n) (U' : TorusField n')
    (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Ω) (ω' : Y' → Ω) (y : TorusSite n)
    (y' : TorusSite n') (m : ℕ) : Prop :=
  2 * m + 2 < n ∧ 2 * m + 2 < n' ∧ FieldsAgreeNear U U' y y' m ∧
    (∀ h, OffsetInBox m h → (y + siteOfInt h ∈ Y ↔ y' + siteOfInt h ∈ Y')) ∧
    LabelsAgreeNear Y Y' ω ω' y y' m Finset.univ ∧
    ((∃ h, OffsetInBox m h ∧ y + siteOfInt h ∈ Y) → SameBlockPosition p y y')
open Classical in
def glueLabel {Ω : Type} [NeZero n] (Y P : Finset (TorusSite n)) (ω : Y → Ω) (ν : P → Ω) : Y → Ω :=
  fun z => if h : (z : TorusSite n) ∈ P then ν ⟨z, h⟩ else ω z
structure HullExpansionStates (ℓ : StepParameters) (x : ℝ) (D : TorusFunctional) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ) : Prop where
  nonneg : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω),
    IsHullState ℓ (clusterRange x) W Y → 0 ≤ Dq n W Y ω
  sum : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ W : TorusField n,
    (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange x) W),
      ∫⁻ ω, ENNReal.ofReal (Dq n W Y ω) ∂(Measure.pi fun _ : Y => Λ.μ)) = ENNReal.ofReal (D n W)
  gauge : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
    (g : TorusSite n → UnitQuaternion), IsHullState ℓ (clusterRange x) W Y →
    Dq n (gaugeTransform g W) Y (Λ.act Y g ω) = Dq n W Y ω
  translation : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
    (u : TorusSite n), IsBlockTranslation ℓ u → IsHullState ℓ (clusterRange x) W Y →
    Dq n (TorusFields.translate u W) (translateSet u Y) (translateLabel u Y ω) = Dq n W Y ω
  factor_nonneg : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n))
    (ω : Y → Λ.Ω) (X : Finset (TorusSite n)), 0 ≤ Φ n W Y ω X
  one_rule : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → IsBlockTorusSide ℓ n' →
    ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Λ.Ω)
      (ω' : Y' → Λ.Ω) (X : Finset (TorusSite n)) (X' : Finset (TorusSite n')) (y : TorusSite n) (y' : TorusSite n')
      (m : ℕ),
      2 * m + 2 < n → 2 * m + 2 < n' → X ⊆ Y → X' ⊆ Y' → SameBlockPosition ℓ y y' →
      CongruentInBoxes X X' y y' m → FieldsAgreeOnSet W W' y y' m X → LabelsAgreeNear Y Y' ω ω' y y' m X →
      Φ n W Y ω X = Φ n' W' Y' ω' X'
  reads_class : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W W' : TorusField n) (Y Y' : Finset (TorusSite n))
      (ω : Y → Λ.Ω) (ω' : Y' → Λ.Ω) (X : Finset (TorusSite n)), X ⊆ Y → X ⊆ Y' →
      (∀ b : TorusBond n, b.1 ∈ X → b.1 + TorusFields.unitStep n b.2 ∈ X → W b.1 b.2 = W' b.1 b.2) →
      (∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), z ∈ X → ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) → Φ n W Y ω X = Φ n W' Y' ω' X
structure HullExpansionDisplay (ℓ : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity)
    (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  form : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω),
    IsHullState ℓ (clusterRange x) W Y → Dq n W Y ω = D n (trivialField n) *
      Real.exp (-x * actionAtLevel ℓ.coupling ℓ.side t (Finset.univ \ thickening lumpRange (torusHotSites ℓ W)) W +
        ∑ y, φ n y W Y ω) * ∏ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X
  empty : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (ω : (∅ : Finset (TorusSite n)) → Λ.Ω)
    (y : TorusSite n), IsHullState ℓ (clusterRange x) W ∅ → φ n y W ∅ ω = centered f n y W
  forget : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → IsBlockTorusSide ℓ n' →
    ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n'))
      (ω : Y → Λ.Ω) (ω' : Y' → Λ.Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ),
      IsHullState ℓ (clusterRange x) W Y → IsHullState ℓ (clusterRange x) W' Y' →
      (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) →
      (∀ X ∈ chainComponents (clusterRange x) Y', Φ n' W' Y' ω' X ≠ 0) →
      (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ W W' Y Y' ω ω' y y' m →
      |φ n y W Y ω - φ n' y' W' Y' ω'| ≤ Real.exp (-ℓ.decayRate * m)
  forget_cold : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → ℓ.n₀ ≤ n' →
    ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
      (ω' : (∅ : Finset (TorusSite n')) → Λ.Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ),
      IsHullState ℓ (clusterRange x) W Y → IsCold ℓ.threshold W' →
      (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) →
      (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ W W' Y ∅ ω ω' y y' m →
      |φ n y W Y ω - centered f n' y' W'| ≤ Real.exp (-ℓ.decayRate * m)
structure HullExpansionRegularity (ℓ : StepParameters) (x : ℝ) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  borel : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ Y : Finset (TorusSite n),
    (open Classical in
      Measurable fun p : TorusField n × (Y → Λ.Ω) =>
        if IsHullState ℓ (clusterRange x) p.1 Y then Dq n p.1 Y p.2 else 0) ∧
    (∀ X : Finset (TorusSite n), Measurable fun p : TorusField n × (Y → Λ.Ω) => Φ n p.1 Y p.2 X) ∧
    (∀ y : TorusSite n, open Classical in
      Measurable fun p : TorusField n × (Y → Λ.Ω) =>
        if IsHullState ℓ (clusterRange x) p.1 Y ∧ ∀ X ∈ chainComponents (clusterRange x) Y, Φ n p.1 Y p.2 X ≠ 0
        then φ n y p.1 Y p.2 else 0)
  smooth : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω),
    IsHullState ℓ (clusterRange x) W Y → 0 < Dq n W Y ω →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
      (∀ l, ∀ z ∈ Y, clusterRange x ≤ supDist (c l).1 z) →
      ContDiffAt ℝ 3 (fun s : Fin k → ℝ => Dq n (perturb c X s W) Y ω) 0 ∧ (1 ≤ k → k ≤ 3 → AreUnitVectors X →
        |mixedDeriv (fun W' => Real.log (Dq n W' Y ω)) W c X| ≤ (ℓ.derivBound * x) ^ k)
structure HullExpansionPrice (ℓ : StepParameters) (x : ℝ) (Λ : LabelSpace)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  price : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω)
    (P : Finset (Finset (TorusSite n))), IsHullState ℓ (clusterRange x) W Y →
    P ⊆ chainComponents (clusterRange x) Y → (∀ X ∈ chainComponents (clusterRange x) Y \ P, Φ n W Y ω X ≠ 0) →
    (open Classical in
      ∫⁻ ν, (if ∃ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X = 0 then 0 else
        ENNReal.ofReal ((∏ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X) *
          Real.exp (∑ y ∈ Finset.univ.filter (fun y : TorusSite n =>
              ∃ z ∈ P.biUnion id, (supDist y z : ℝ) < (clusterRange x : ℝ) / 4),
            φ n y W Y (glueLabel Y (P.biUnion id) ω ν))))
        ∂(Measure.pi fun _ : (P.biUnion id : Finset (TorusSite n)) => Λ.μ)) ≤
      ENNReal.ofReal (Real.exp (-(x * ℓ.κ * ℓ.threshold ^ 2 *
          ((open Classical in (torusHotLumps ℓ W).filter (· ⊆ P.biUnion id)).card : ℝ)) -
        ℓ.κ₁ * x * ℓ.threshold ^ 2 * (excessLength ℓ (clusterRange x) (P.biUnion id) W : ℝ)))
structure HullExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity)
    (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop extends
    HullExpansionStates p x D Λ Dq Φ, HullExpansionDisplay p t x D f Λ Dq Φ φ,
    HullExpansionRegularity p x Λ Dq Φ φ, HullExpansionPrice p x Λ Φ φ
theorem hullExpansion_of_parts {ℓ : StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional} {f : LocalDensity}
    {Λ : LabelSpace} {Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
    {Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ}
    {φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
    (hS : HullExpansionStates ℓ x D Λ Dq Φ) (hD : HullExpansionDisplay ℓ t x D f Λ Dq Φ φ)
    (hR : HullExpansionRegularity ℓ x Λ Dq Φ φ) (hP : HullExpansionPrice ℓ x Λ Φ φ) :
    HullExpansion ℓ t x D f Λ Dq Φ φ := ⟨hS, hD, hR, hP⟩
structure StepParameters.Admissible (p : StepParameters) : Prop where
  a_ge : 1 ≤ p.coupling
  L_odd : Odd p.side
  L_ge : 2 ^ 16 ≤ p.side
  σ_pos : 0 < p.threshold
  κ_pos : 0 < p.κ
  κ_le : p.κ ≤ 1 / 8
  κ₁_pos : 0 < p.κ₁
  rt_pos : 0 < p.rt
  n₁_pos : 0 < p.n₁
  E_pos : 0 < p.E
  E_ge : 1 ≤ p.E
  depth_lt : 11 * 2 ^ 12 * p.baseDepth < p.side
  E₃_pos : 0 < p.E₃
  B_pos : 0 < p.B
  Cder_ge : 1 ≤ p.derivBound
  n₀_ge : 4096 ≤ p.n₀
  y₁_ge : 1 ≤ p.y₁
  range_ge : 2 ^ 16 ≤ clusterRange p.y₁
def HasExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) : Prop :=
  (∀ n [NeZero n], p.n₀ ≤ n → Measurable (D n) ∧ (∀ U, 0 ≤ D n U) ∧
    (∀ (g : TorusSite n → UnitQuaternion) (U : TorusField n), D n (gaugeTransform g U) = D n U) ∧
    ∀ (g : TorusIsometry) (U U' : TorusField n), g.Transports U U' → D n U' = D n U) ∧
  ∃ f : LocalDensity, ColdExpansion p t x D f ∧
    ∃ (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
      (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
      (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ),
      HullExpansion p t x D f Λ Dq Φ φ
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.LumpContours
variable {n : ℕ}
section Clusters
variable [NeZero n] (L : ℕ) [NeZero L]
open Classical in
def clusterComponents (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L)))
    (C : Finset (TorusSite n)) : Finset (Finset (TorusSite (n * L))) :=
  chainComponents (10 * r) (bad.image Prod.fst ∪ Yt ∪ sitesInBlocks L C)
open Classical in
def attachedSites (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L)))
    (C : Finset (TorusSite n)) : Finset (TorusSite (n * L)) :=
  ((clusterComponents L r bad Yt C).filter fun X => (X ∩ sitesInBlocks L C).Nonempty).biUnion id
open Classical in
def coreBlocks (r : ℕ) (θ : Finset (TorusSite (n * L))) : Finset (TorusSite n) :=
  Finset.univ.filter fun y => (sitesInBlocks L {y} ∩ thickening (4 * r) θ).Nonempty
open Classical in
def storedBlocks (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L)))
    (C : Finset (TorusSite n)) : Finset (TorusSite n) := C ∪ coreBlocks L r (attachedSites L r bad Yt C)
def coarseHull (r r' : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L)))
    (C : Finset (TorusSite n)) : Finset (TorusSite n) := thickening (r' / 2) (storedBlocks L r bad Yt C)
end Clusters
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
variable {n : ℕ}
/-- The comparison can be made for the density itself or after centering it. -/
structure DensityBounds (ℓ : StepParameters) (C : ℝ) (h compared : LocalDensity) : Prop where
  smooth : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
    ContDiffThreeAt (h n y) W
  gauge : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (W : TorusField n),
    IsCold ℓ.threshold W → h n y (gaugeTransform g W) = h n y W
  translation : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y u : TorusSite n) (W : TorusField n),
    IsCold ℓ.threshold W → h n y (TorusFields.translate u W) = h n (y + u) W
  decay : DerivDecay ℓ h fun _ m => C / ℓ.weight m
  local_density : LocalComparison ℓ compared fun m => C / ℓ.weight m
abbrev IsCurvatureFamily (ℓ : StepParameters) (C : ℝ) (h : LocalDensity) : Prop := DensityBounds ℓ C h (centered h)
def SumInvariantUnderIsometries (ℓ : StepParameters) (h : LocalDensity) : Prop :=
  ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusIsometry) (W W' : TorusField n), IsCold ℓ.threshold W →
    IsCold ℓ.threshold W' → g.Transports W W' → ∑ y, centered h n y W' = ∑ y, centered h n y W
def curvatureAlong (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → imaginaryQuaternions :=
  fun i j => ω i j • X
def IsAbelianWithCurvature (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ) (γ : ℝ) (V : TorusField n) : Prop :=
  (∃ θ : TorusSite n → Fin 4 → ℝ, ∀ x i, V x i = expUnit (θ x i • X)) ∧
    ∀ x i j, i < j → holonomy V x i j = expUnit ((γ * ω i j) • X)
def curvaturePairing (A A' : Fin 4 → Fin 4 → imaginaryQuaternions) : ℝ :=
  ∑ i, ∑ j, if i < j then inner ℝ (A i j : ℍ[ℝ]) (A' i j : ℍ[ℝ]) else 0
def planeAngle (g : ℝ) (i j : Fin 4) (x : TorusSite n) (k : Fin 4) : ℝ :=
  if k = j then g * ((x i).val : ℝ)
  else if k = i ∧ (x i).val + 1 = n then -g * (n : ℝ) * ((x j).val : ℝ) else 0
def totalAngle (γ : ℝ) (ω : Fin 4 → Fin 4 → ℝ) (x : TorusSite n) (k : Fin 4) : ℝ :=
  ∑ i, ∑ j, if i < j then planeAngle (γ * ω i j) i j x k else 0
def abelianFieldOfAngles (n : ℕ) (X : imaginaryQuaternions) (γ : ℝ) (ω : Fin 4 → Fin 4 → ℝ) : TorusField n :=
  fun x k => expUnit (totalAngle γ ω x k • X)
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages
abbrev LatticeBond : Type := (Fin 4 → ℤ) × Fin 4
def offsetNorm (h : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (h i).natAbs
def bondPairDiam (c c' : LatticeBond) : ℕ := max (max (offsetNorm c.1) (offsetNorm c'.1)) (offsetNorm (c.1 - c'.1))
def planeCurvature (X : imaginaryQuaternions) (μ ν : Fin 4) : Fin 4 → Fin 4 → imaginaryQuaternions :=
  fun α β => if α = μ ∧ β = ν then X else if α = ν ∧ β = μ then -X else 0
def quaternionI : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def unitPlaneCurvature : Fin 4 → Fin 4 → imaginaryQuaternions := planeCurvature quaternionI 0 1
def potentialNorm (c : LatticeBond) : ℝ := ‖linearPotential unitPlaneCurvature c‖
def expansionWeight (rt n₁ : ℝ) (m : ℕ) : ℝ := max 1 (((m : ℝ) / n₁) ^ 16000) * Real.exp (rt / 2 ^ 10 * m)
def potentialDecaySum (rt : ℝ) : ℝ := ∑' cc : LatticeBond × LatticeBond, potentialNorm cc.1 * potentialNorm cc.2 *
    Real.exp (-(rt / 2 ^ 6 * bondPairDiam cc.1 cc.2))
def potentialWeightSum (rt n₁ : ℝ) : ℝ := 2 * ∑' cc : LatticeBond × LatticeBond, potentialNorm cc.1 *
    potentialNorm cc.2 / expansionWeight rt n₁ (bondPairDiam cc.1 cc.2)
def weightGrowthSup (rt n₁ : ℝ) : ℝ := ⨆ m : ℕ, expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m))
def maxOfFirstFour (N : ℕ → ℝ) : ℝ := max (max (N 0) (N 1)) (max (N 2) (N 3))
def baseConstant (Cs rt : ℝ) : ℝ := Cs * potentialDecaySum rt + 1
def expansionConstant (Cs Na rt n₁ : ℝ) : ℝ :=
  weightGrowthSup rt n₁ * (2 * Cs + baseConstant Cs rt * Na) + baseConstant Cs rt

theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.weightGrowthSup_nonneg
    (rt n₁ : ℝ) : 0 ≤ weightGrowthSup rt n₁ := Real.iSup_nonneg fun _ => mul_nonneg
    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
theorem one_le_baseConstant {Cs rt : ℝ} (hCs : 0 ≤ Cs) : 1 ≤ baseConstant Cs rt :=
  le_add_of_nonneg_left (mul_nonneg hCs (tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le))
theorem baseConstant_le_expansionConstant {Cs Na rt n₁ : ℝ} (hCs : 0 ≤ Cs) (hNa : 0 ≤ Na) :
    baseConstant Cs rt ≤ expansionConstant Cs Na rt n₁ :=
  le_add_of_nonneg_left (mul_nonneg (ClusterExpansionOfAStep.weightGrowthSup_nonneg _ _)
    (add_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (one_le_baseConstant hCs)) hNa)))

open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields
def StepParameters.RangeFloor (ℓ : StepParameters) (c : ℝ) : Prop :=
  ∀ x : ℝ, ℓ.y₁ ≤ x → ℓ.side ≤ clusterRange x ∧ (2 ^ 16 + 2 ^ 7 * ℓ.rt) * (clusterRange x : ℝ) ^ 4 ≤ c * x
variable {n : ℕ}
abbrev ClusterSupport (L n : ℕ) : Type := Finset (TorusBond (n * L)) × Finset (TorusSite (n * L))
section Supports
variable [NeZero n] (L : ℕ) [NeZero L]
open Classical in
def clusterSupportSites (θ : ClusterSupport L n) : Finset (TorusSite (n * L)) := θ.1.image Prod.fst ∪ θ.2
def IsClusterSupport (r : ℕ) (θ : ClusterSupport L n) : Prop := (clusterSupportSites L θ).Nonempty ∧
    ∀ y ∈ clusterSupportSites L θ, ∀ z ∈ clusterSupportSites L θ, ChainConnected (10 * r) (clusterSupportSites L θ) y z
open Classical in
def badBlockCount (θ : ClusterSupport L n) : ℕ := (θ.1.image fun b => parentBlock L b.1).card
def supportUnitCount (r : ℕ) (θ : ClusterSupport L n) : ℕ := badBlockCount L θ + ballCoverNumber (4 * r) θ.2
def clusterWeight (c x : ℝ) (r : ℕ) (θ : ClusterSupport L n) : ℝ :=
  Real.exp (-(16 * c * x * (supportUnitCount L r θ : ℝ)))
def supportCore (r : ℕ) (θ : ClusterSupport L n) : Finset (TorusSite n) := coreBlocks L r (clusterSupportSites L θ)
def siteDiameter (S : Finset (TorusSite n)) : ℕ := S.sup fun y => S.sup fun z => supDist y z
open Classical in
def supportsAtBlock (r : ℕ) (Y : TorusSite n) : Finset (ClusterSupport L n) :=
  Finset.univ.filter fun θ => IsClusterSupport L r θ ∧ Y ∈ supportCore L r θ
open Classical in
def supportOfComponent (bad : Finset (TorusBond (n * L))) (Yt X : Finset (TorusSite (n * L))) : ClusterSupport L n :=
  (bad.filter fun b => b.1 ∈ X, Yt ∩ X)
end Supports
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
def HasLimitSecondDeriv (h : LocalDensity) : Prop :=
  ∀ (c c' : LatticeBond) (X X' : imaginaryQuaternions), ∃ v : ℝ, Filter.Tendsto
    (fun n : ℕ => mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X']) Filter.atTop (𝓝 v)
theorem HasLimitSecondDeriv.tendsto_secondDerivLimit {h : LocalDensity} (hL : HasLimitSecondDeriv h)
    (c c' : LatticeBond) (X X' : imaginaryQuaternions) : Filter.Tendsto
    (fun n : ℕ => mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X']) Filter.atTop
    (𝓝 (secondDerivLimit h c c' X X')) := tendsto_nhds_limUnder (hL c c' X X')
def limitFormTerm (h : LocalDensity) (A A' : Fin 4 → Fin 4 → imaginaryQuaternions) (cc : LatticeBond × LatticeBond) :
    ℝ := secondDerivLimit h cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2)
def curvatureCoefficient (h : LocalDensity) : ℝ := ∑' cc, limitFormTerm h unitPlaneCurvature unitPlaneCurvature cc
def HasCurvatureForm (h : LocalDensity) (b : ℝ) : Prop :=
  HasLimitSecondDeriv h ∧ ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions,
    (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) → HasSum (limitFormTerm h A A') (b * curvaturePairing A A')
structure IsAdmissibleDensity (p : StepParameters) (h : LocalDensity) : Prop where
  smooth : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n),
    IsCold p.threshold W → ContDiffThreeAt (h n y) W
  gauge : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (W : TorusField n),
    IsCold p.threshold W → h n y (gaugeTransform g W) = h n y W
  translation : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y u : TorusSite n) (W : TorusField n),
    IsCold p.threshold W → h n y (TorusFields.translate u W) = h n (y + u) W
def centeredFamily (h : LocalDensity) : LocalDensity := fun n y W => centered h n y W
theorem IsCurvatureFamily.of_bounds {ℓ : StepParameters} {h : LocalDensity} {C c : ℝ} {d : ℕ → ℝ}
    (ha : IsAdmissibleDensity ℓ h) (hd : DerivDecay ℓ h fun k m => d k / ℓ.weight m) (hl : LocalComparison ℓ
    (centeredFamily h) fun m => c / ℓ.weight m) (hD : ∀ k, d k ≤ C) (hc : c ≤ C) : IsCurvatureFamily ℓ C h := by
  have hw (m : ℕ) : 0 ≤ ℓ.weight m := (mul_pos (lt_max_of_lt_left one_pos) (Real.exp_pos _)).le
  refine ⟨ha.smooth, ha.gauge, ha.translation, ?_, ?_⟩
  · intro n _ hn y W hW k b X h₁ h₃ hX
    exact (hd n hn y W hW k b X h₁ h₃ hX).trans (div_le_div_of_nonneg_right (hD k) (hw _))
  · intro n n' _ _ hn hn' y y' W W' m h₁ h₂ hW hW' hA k b X hk hb hX
    exact (hl n n' hn hn' y y' W W' m h₁ h₂ hW hW' hA k b X hk hb hX).trans (div_le_div_of_nonneg_right hc (hw _))
def sumOfFour (u s τ g : LocalDensity) : LocalDensity := fun n y W => u n y W + s n y W + τ n y W + g n y W
structure ExpansionDensityBounds (p : StepParameters) (Cs CE ε e x : ℝ) (u s τ g : LocalDensity) : Prop where
  admissible_u : IsAdmissibleDensity p u
  admissible_s : IsAdmissibleDensity p s
  admissible_τ : IsAdmissibleDensity p τ
  admissible_g : IsAdmissibleDensity p g
  decay_u : DerivDecay p u fun _ m => Cs * Real.exp (-(p.rt / 2 ^ 6 * m))
  local_u : LocalComparison p u fun m => Cs * Real.exp (-(p.rt / 2 ^ 9 * m))
  decay_s : DerivDecay p s fun k m => 2⁻¹ ^ 6 * (if k = 3 then p.E₃ else p.E) / p.weight m +
    CE * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.rt / 2 ^ 6 * m))
  local_s : LocalComparison p (centeredFamily s) fun m => 2⁻¹ ^ 4 * p.E / p.weight m
  flat_s : ∀ (X : imaginaryQuaternions) (μ ν : Fin 4), ‖X‖ = 1 → μ < ν → ∃ v : ℝ,
    HasSum (limitFormTerm s (planeCurvature X μ ν) (planeCurvature X μ ν)) v ∧ |v| ≤ CE * x ^ (-(1 / 2 : ℝ))
  decay_τ : DerivDecay p τ fun _ m => ε / p.weight m
  local_τ : LocalComparison p τ fun m => ε / p.weight m
  decay_g : DerivDecay p g fun _ m => e / p.weight m
  local_g : LocalComparison p (centeredFamily g) fun m => e / p.weight m
end YangMills.Construction.TorusLumps
