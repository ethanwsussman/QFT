import Solution.Polymers.Contours.LumpsOnATorus  import Solution.Minimizers.Defects.SquareGoesDown  set_option autoImplicit false
noncomputable section  section  open scoped Quaternion  open MeasureTheory  open scoped Topology  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields  variable {n : ℕ}
def StepParameters.weightRate (p : StepParameters) : ℝ := p.rt / 2 ^ 10
def StepParameters.decayRate (p : StepParameters) : ℝ := p.rt / 2 ^ 12
def StepParameters.weight (p : StepParameters) (m : ℕ) : ℝ := max 1 (((m : ℝ) / p.n₁) ^ 16000) * Real.exp (p.weightRate * m)
def clusterRange (x : ℝ) : ℕ := ⌈x ^ ((1 : ℝ) / 100)⌉₊
theorem clusterRange_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < clusterRange x := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx _)
theorem clusterRange_le_rpow_hundredth_add_one {x : ℝ} (hx : 0 ≤ x) : (clusterRange x : ℝ) ≤ x ^ ((1 : ℝ) / 100) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx _)).le
theorem clusterRange_le_two_mul_rpow_hundredth {x : ℝ} (hx : 1 ≤ x) : (clusterRange x : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 100) := by have h : 1 ≤ x ^ ((1 : ℝ) / 100) := Real.one_le_rpow hx (by norm_num); exact (clusterRange_le_rpow_hundredth_add_one (zero_le_one.trans hx)).trans (by linarith only [h])
theorem clusterRange_pow_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : (clusterRange x : ℝ) ^ k ≤ 2 ^ k * x ^ ((k : ℝ) / 100) := by refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (clusterRange_le_two_mul_rpow_hundredth hx) k).trans_eq ?_; rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hx), show (1 : ℝ) / 100 * k = k / 100 by ring]
theorem clusterRange_fourth_power_le {x : ℝ} (hx : 1 ≤ x) : (clusterRange x : ℝ) ^ 4 ≤ 16 * x ^ ((1 : ℝ) / 25) := by
  convert clusterRange_pow_le hx 4 using 1 <;> norm_num
private theorem pow_rpow_hundredth {x : ℝ} (hx : 0 ≤ x) : (x ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = x := by simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hx (n := 100) (by decide)
theorem le_rpow_hundredth_of_pow_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ (100 : ℕ) ≤ y) : x ≤ y ^ ((1 : ℝ) / 100) := by have hroot := Real.rpow_le_rpow (pow_nonneg hx _) h (by norm_num : 0 ≤ (1 : ℝ) / 100); rwa [pow_rpow_hundredth hx] at hroot
theorem le_clusterRange_of_nat_pow_le {x : ℝ} {m : ℕ} (h : (m : ℝ) ^ 100 ≤ x) : m ≤ clusterRange x := Nat.cast_le.mp ((le_rpow_hundredth_of_pow_le (Nat.cast_nonneg m) h).trans (Nat.le_ceil _ : _ ≤ (clusterRange x : ℝ)))
theorem clusterRange_le_mul_of_le_pow {x y : ℝ} {m : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ (m : ℝ) ^ 100 * y) : clusterRange x ≤ m * clusterRange y := by refine Nat.ceil_le.mpr ?_; push_cast; exact (Real.rpow_le_rpow hx h (by norm_num : 0 ≤ (1 : ℝ) / 100)).trans (by rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg m) _) hy, pow_rpow_hundredth (Nat.cast_nonneg m)]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m))
theorem clusterRange_le_two_mul_of_le_two_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 2 * y) : clusterRange x ≤ 2 * clusterRange y := by exact clusterRange_le_mul_of_le_pow (m := 2) hx hy (h.trans (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) from le_self_pow₀ (by norm_num) (by decide)) hy))
theorem rpow_hundredth_le_add_one_of_le_add {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + d) (hd : d ≤ 100 * y ^ ((99 : ℝ) / 100)) : x ^ ((1 : ℝ) / 100) ≤ y ^ ((1 : ℝ) / 100) + 1 := by let a := y ^ ((1 : ℝ) / 100); have ha : 0 ≤ a := Real.rpow_nonneg hy _; have ha100 : a ^ (100 : ℕ) = y := (by simpa only [a, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hy (n := 100) (by decide)); have ha99 : a ^ (99 : ℕ) = y ^ ((99 : ℝ) / 100) := (by dsimp [a]; rw [← Real.rpow_mul_natCast hy]; apply congrArg (fun t : ℝ => y ^ t); norm_num); refine (Real.rpow_le_rpow hx (hxy.trans ?_) (by norm_num : 0 ≤ (1 : ℝ) / 100)).trans_eq (pow_rpow_hundredth (x:=a+1) (by positivity)); refine (add_le_add le_rfl hd).trans ?_; rw [← ha99]; simpa [ha100] using pow_add_mul_le_add_pow (a := a) (b := 1) ha (by positivity) 100
theorem clusterRange_le_add_one_of_rpow_le {x y : ℝ} (h : x ^ ((1 : ℝ) / 100) ≤ y ^ ((1 : ℝ) / 100) + 1) : clusterRange x ≤ clusterRange y + 1 := by refine Nat.ceil_le.mpr ?_; push_cast; exact h.trans (add_le_add (Nat.le_ceil _) le_rfl)
theorem clusterRange_le_add_one_of_le_add {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + d) (hd : d ≤ 100 * y ^ ((99 : ℝ) / 100)) : clusterRange x ≤ clusterRange y + 1 := clusterRange_le_add_one_of_rpow_le (rpow_hundredth_le_add_one_of_le_add hx hy hxy hd)
abbrev LocalDensity : Type := (n : ℕ) → TorusSite n → TorusField n → ℝ
def centered (f : LocalDensity) (n : ℕ) (y : TorusSite n) (U : TorusField n) : ℝ := f n y U - f n y (trivialField n)
def bondFrom (y : TorusSite n) (b : (Fin 4 → ℤ) × Fin 4) : TorusBond n := (y + siteOfInt b.1, b.2)
def FieldsAgreeNear {n' : ℕ} (U : TorusField n) (U' : TorusField n') (y : TorusSite n) (y' : TorusSite n') (m : ℕ) : Prop := ∀ b : (Fin 4 → ℤ) × Fin 4, BondOffsetInBox m b → U (bondFrom y b).1 (bondFrom y b).2 = U' (bondFrom y' b).1 (bondFrom y' b).2
def secondDerivLimit (f : LocalDensity) (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : ℝ := Filter.limUnder Filter.atTop fun n : ℕ => mixedDeriv (f n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X']
def linearPotential (A : Fin 4 → Fin 4 → imaginaryQuaternions) (b : (Fin 4 → ℤ) × Fin 4) : imaginaryQuaternions := (1 / 2 : ℝ) • ∑ ν, ((b.1 ν : ℤ) : ℝ) • A ν b.2
def DerivDecay (p : StepParameters) (h : LocalDensity) (e : ℕ → ℕ → ℝ) : Prop := ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold p.threshold W → ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X → |mixedDeriv (h n y) W c X| ≤ e k (supportDiam y c)
def LocalComparison (p : StepParameters) (h : LocalDensity) (e : ℕ → ℝ) : Prop := ∀ n n' [NeZero n] [NeZero n'], p.n₀ ≤ n → p.n₀ ≤ n' → ∀ (y : TorusSite n) (y' : TorusSite n') (W : TorusField n) (W' : TorusField n') (m : ℕ), 2 * m + 2 < n → 2 * m + 2 < n' → IsCold p.threshold W → IsCold p.threshold W' → FieldsAgreeNear W W' y y' m → ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 → (∀ l, BondOffsetInBox m (b l)) → AreUnitVectors X → |mixedDeriv (h n y) W (fun l => bondFrom y (b l)) X - mixedDeriv (h n' y') W' (fun l => bondFrom y' (b l)) X| ≤ e m
structure ColdExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) : Prop where
  positive : ∀ n [NeZero n], p.n₀ ≤ n → ∀ U : TorusField n, IsCold p.threshold U → 0 < D n U
  smooth : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (U : TorusField n), IsCold p.threshold U → ContDiffThreeAt (f n y) U
  gauge : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (U : TorusField n), IsCold p.threshold U → f n y (gaugeTransform g U) = f n y U
  translation : ∀ n [NeZero n], p.n₀ ≤ n → ∀ (y u : TorusSite n) (U : TorusField n), IsCold p.threshold U → f n y (TorusFields.translate u U) = f n (y + u) U
  form : ∀ n [NeZero n], p.n₀ ≤ n → ∀ U : TorusField n, IsCold p.threshold U → Real.log (D n U) - Real.log (D n (trivialField n)) = -x * actionAtLevel p.coupling p.side t Finset.univ U + ∑ y, centered f n y U
  decay : DerivDecay p f fun k m => (if k = 3 then p.E₃ else p.E) / p.weight m
  local_density : LocalComparison p (centered f) fun m => p.E / p.weight m
  no_curvature_term : ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions, (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) → HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) => secondDerivLimit f cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2)) 0
structure LabelSpace where
  Ω : Type
  [mΩ : MeasurableSpace Ω] [sbΩ : StandardBorelSpace Ω]
  μ : Measure Ω
  [sfμ : SigmaFinite μ]
  act : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)), (TorusSite n → UnitQuaternion) → (Y → Ω) → (Y → Ω)
  act_borel : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)), Measurable fun q : (TorusSite n → UnitQuaternion) × (Y → Ω) => act Y q.1 q.2
  act_one : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (ω : Y → Ω), act Y (fun _ => 1) ω = ω
  act_mul : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion) (ω : Y → Ω), act Y (g * g') ω = act Y g (act Y g' ω)
  act_keeps : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion), MeasurePreserving (act Y g) (Measure.pi fun _ : Y => μ) (Measure.pi fun _ : Y => μ)
  act_local : ∀ {n : ℕ} [NeZero n] (Y Y' : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion) (ω : Y → Ω) (ω' : Y' → Ω) (y : TorusSite n) (hy : y ∈ Y) (hy' : y ∈ Y'), (∀ z, supDist z y ≤ 1 → g z = g' z) → (∀ z, supDist z y ≤ 1 → (z ∈ Y ↔ z ∈ Y')) → (∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), supDist z y ≤ 1 → ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) → act Y g ω ⟨y, hy⟩ = act Y' g' ω' ⟨y, hy'⟩
  act_free : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) (ω : Y → Ω) (y : Y), (∀ z, supDist z (y : TorusSite n) ≤ 1 → g z = 1) → act Y g ω y = ω y
attribute [instance] LabelSpace.mΩ LabelSpace.sbΩ LabelSpace.sfμ
def thickening (m : ℕ) (X : Finset (TorusSite n)) [NeZero n] : Finset (TorusSite n) := open Classical in Finset.univ.filter fun z => ∃ w ∈ X, supDist z w ≤ m
def ChainConnected (r : ℕ) (Y : Finset (TorusSite n)) : TorusSite n → TorusSite n → Prop := Relation.ReflTransGen fun u v => u ∈ Y ∧ v ∈ Y ∧ supDist u v ≤ r
open Classical in
def chainComponents [NeZero n] (r : ℕ) (Y : Finset (TorusSite n)) : Finset (Finset (TorusSite n)) := Y.image fun y => Y.filter (ChainConnected r Y y)
def IsHullState [NeZero n] (p : StepParameters) (r : ℕ) (U : TorusField n) (Y : Finset (TorusSite n)) : Prop := thickening (2 * r) (torusHotSites p U) ⊆ Y ∧ ∀ X ∈ chainComponents r Y, ∃ l ∈ torusHotLumps p U, (l ∩ X).Nonempty
def ballCoverNumber [NeZero n] (m : ℕ) (X : Finset (TorusSite n)) : ℕ := sInf {k | ∃ C : Finset (TorusSite n), C.card = k ∧ X ⊆ thickening m C}
open Classical in
def excessLength [NeZero n] (p : StepParameters) (r : ℕ) (X : Finset (TorusSite n)) (U : TorusField n) : ℕ := ballCoverNumber (4 * r) (X \ thickening (4 * r) (((torusHotLumps p U).filter (· ⊆ X)).image lumpCenter))
def IsBlockTorusSide (p : StepParameters) (n : ℕ) : Prop := p.side ∣ n ∧ p.side * p.n₀ ≤ n
theorem IsBlockTorusSide.of_coarse_floor {p : StepParameters} {n : ℕ} (hn : p.n₀ ≤ n) : IsBlockTorusSide p (n * p.side) := ⟨Dvd.intro_left n rfl, by simpa only [Nat.mul_comm p.n₀ p.side] using Nat.mul_le_mul_right p.side hn⟩
theorem IsBlockTorusSide.coarse_floor {p : StepParameters} {n : ℕ} (h : IsBlockTorusSide p n) : p.n₀ ≤ n := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne p.side))).trans h.2
theorem IsBlockTorusSide.mul_side {p : StepParameters} {n : ℕ} (h : IsBlockTorusSide p n) : IsBlockTorusSide p (n * p.side) := IsBlockTorusSide.of_coarse_floor h.coarse_floor
def translateSet [NeZero n] (u : TorusSite n) (Y : Finset (TorusSite n)) : Finset (TorusSite n) := open Classical in Finset.univ.filter fun z => z + u ∈ Y
def translateLabel [NeZero n] {Ω : Type} (u : TorusSite n) (Y : Finset (TorusSite n)) (ω : Y → Ω) : translateSet u Y → Ω := fun z => ω ⟨z.1 + u, (by classical exact (Finset.mem_filter.mp z.2).2)⟩
def IsBlockTranslation (p : StepParameters) (u : TorusSite n) : Prop := ∃ v : Fin 4 → ℤ, u = siteOfInt fun i => (p.side : ℤ) * v i
def SameBlockPosition (p : StepParameters) {n' : ℕ} (y : TorusSite n) (y' : TorusSite n') : Prop := ∀ i, (((y i).cast : ℤ) - ((y' i).cast : ℤ)) % (p.side : ℤ) = 0
def CongruentInBoxes {n' : ℕ} (X : Finset (TorusSite n)) (X' : Finset (TorusSite n')) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) : Prop := (∀ z ∈ X, ∃ h, OffsetInBox m h ∧ z = y + siteOfInt h) ∧ (∀ z ∈ X', ∃ h, OffsetInBox m h ∧ z = y' + siteOfInt h) ∧ ∀ h, OffsetInBox m h → (y + siteOfInt h ∈ X ↔ y' + siteOfInt h ∈ X')
def LabelsAgreeNear {Ω : Type} {n' : ℕ} (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Ω) (ω' : Y' → Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (X : Finset (TorusSite n)) : Prop := ∀ h, OffsetInBox m h → ∀ (hz : y + siteOfInt h ∈ Y) (hz' : y' + siteOfInt h ∈ Y'), y + siteOfInt h ∈ X → ω ⟨_, hz⟩ = ω' ⟨_, hz'⟩
def FieldsAgreeOnSet {n' : ℕ} (U : TorusField n) (U' : TorusField n') (y : TorusSite n) (y' : TorusSite n') (m : ℕ) (X : Finset (TorusSite n)) : Prop := ∀ b : (Fin 4 → ℤ) × Fin 4, BondOffsetInBox m b → (bondFrom y b).1 ∈ X → (bondFrom y b).1 + TorusFields.unitStep n b.2 ∈ X → U (bondFrom y b).1 (bondFrom y b).2 = U' (bondFrom y' b).1 (bondFrom y' b).2
def StatesAgreeNear (p : StepParameters) {Ω : Type} [NeZero n] {n' : ℕ} (U : TorusField n) (U' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Ω) (ω' : Y' → Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ) : Prop := 2 * m + 2 < n ∧ 2 * m + 2 < n' ∧ FieldsAgreeNear U U' y y' m ∧ (∀ h, OffsetInBox m h → (y + siteOfInt h ∈ Y ↔ y' + siteOfInt h ∈ Y')) ∧ LabelsAgreeNear Y Y' ω ω' y y' m Finset.univ ∧ ((∃ h, OffsetInBox m h ∧ y + siteOfInt h ∈ Y) → SameBlockPosition p y y')
open Classical in
def glueLabel {Ω : Type} [NeZero n] (Y P : Finset (TorusSite n)) (ω : Y → Ω) (ν : P → Ω) : Y → Ω := fun z => if h : (z : TorusSite n) ∈ P then ν ⟨z, h⟩ else ω z
structure HullExpansionStates (ℓ : StepParameters) (x : ℝ) (D : TorusFunctional) (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ) : Prop where
  nonneg : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω), IsHullState ℓ (clusterRange x) W Y → 0 ≤ Dq n W Y ω
  sum : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ W : TorusField n, (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange x) W), ∫⁻ ω, ENNReal.ofReal (Dq n W Y ω) ∂(Measure.pi fun _ : Y => Λ.μ)) = ENNReal.ofReal (D n W)
  gauge : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (g : TorusSite n → UnitQuaternion), IsHullState ℓ (clusterRange x) W Y → Dq n (gaugeTransform g W) Y (Λ.act Y g ω) = Dq n W Y ω
  translation : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (u : TorusSite n), IsBlockTranslation ℓ u → IsHullState ℓ (clusterRange x) W Y → Dq n (TorusFields.translate u W) (translateSet u Y) (translateLabel u Y ω) = Dq n W Y ω
  factor_nonneg : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (X : Finset (TorusSite n)), 0 ≤ Φ n W Y ω X
  one_rule : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → IsBlockTorusSide ℓ n' → ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Λ.Ω) (ω' : Y' → Λ.Ω) (X : Finset (TorusSite n)) (X' : Finset (TorusSite n')) (y : TorusSite n) (y' : TorusSite n') (m : ℕ), 2 * m + 2 < n → 2 * m + 2 < n' → X ⊆ Y → X' ⊆ Y' → SameBlockPosition ℓ y y' → CongruentInBoxes X X' y y' m → FieldsAgreeOnSet W W' y y' m X → LabelsAgreeNear Y Y' ω ω' y y' m X → Φ n W Y ω X = Φ n' W' Y' ω' X'
  reads_class : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W W' : TorusField n) (Y Y' : Finset (TorusSite n)) (ω : Y → Λ.Ω) (ω' : Y' → Λ.Ω) (X : Finset (TorusSite n)), X ⊆ Y → X ⊆ Y' → (∀ b : TorusBond n, b.1 ∈ X → b.1 + TorusFields.unitStep n b.2 ∈ X → W b.1 b.2 = W' b.1 b.2) → (∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), z ∈ X → ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) → Φ n W Y ω X = Φ n W' Y' ω' X
structure HullExpansionDisplay (ℓ : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  form : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω), IsHullState ℓ (clusterRange x) W Y → Dq n W Y ω = D n (trivialField n) * Real.exp (-x * actionAtLevel ℓ.coupling ℓ.side t (Finset.univ \ thickening lumpRange (torusHotSites ℓ W)) W + ∑ y, φ n y W Y ω) * ∏ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X
  empty : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (ω : (∅ : Finset (TorusSite n)) → Λ.Ω) (y : TorusSite n), IsHullState ℓ (clusterRange x) W ∅ → φ n y W ∅ ω = centered f n y W
  forget : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → IsBlockTorusSide ℓ n' → ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (Y' : Finset (TorusSite n')) (ω : Y → Λ.Ω) (ω' : Y' → Λ.Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ), IsHullState ℓ (clusterRange x) W Y → IsHullState ℓ (clusterRange x) W' Y' → (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) → (∀ X ∈ chainComponents (clusterRange x) Y', Φ n' W' Y' ω' X ≠ 0) → (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ W W' Y Y' ω ω' y y' m → |φ n y W Y ω - φ n' y' W' Y' ω'| ≤ Real.exp (-ℓ.decayRate * m)
  forget_cold : ∀ n n' [NeZero n] [NeZero n'], IsBlockTorusSide ℓ n → ℓ.n₀ ≤ n' → ∀ (W : TorusField n) (W' : TorusField n') (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (ω' : (∅ : Finset (TorusSite n')) → Λ.Ω) (y : TorusSite n) (y' : TorusSite n') (m : ℕ), IsHullState ℓ (clusterRange x) W Y → IsCold ℓ.threshold W' → (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) → (clusterRange x : ℝ) / 64 ≤ m → StatesAgreeNear ℓ W W' Y ∅ ω ω' y y' m → |φ n y W Y ω - centered f n' y' W'| ≤ Real.exp (-ℓ.decayRate * m)
structure HullExpansionRegularity (ℓ : StepParameters) (x : ℝ) (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  borel : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ Y : Finset (TorusSite n), (open Classical in
      Measurable fun p : TorusField n × (Y → Λ.Ω) => if IsHullState ℓ (clusterRange x) p.1 Y then Dq n p.1 Y p.2 else 0) ∧
    (∀ X : Finset (TorusSite n), Measurable fun p : TorusField n × (Y → Λ.Ω) => Φ n p.1 Y p.2 X) ∧ (∀ y : TorusSite n, open Classical in
      Measurable fun p : TorusField n × (Y → Λ.Ω) => if IsHullState ℓ (clusterRange x) p.1 Y ∧ ∀ X ∈ chainComponents (clusterRange x) Y, Φ n p.1 Y p.2 X ≠ 0
        then φ n y p.1 Y p.2 else 0)
  smooth : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω), IsHullState ℓ (clusterRange x) W Y → 0 < Dq n W Y ω → ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), (∀ l, ∀ z ∈ Y, clusterRange x ≤ supDist (c l).1 z) → ContDiffAt ℝ 3 (fun s : Fin k → ℝ => Dq n (perturb c X s W) Y ω) 0 ∧ (1 ≤ k → k ≤ 3 → AreUnitVectors X → |mixedDeriv (fun W' => Real.log (Dq n W' Y ω)) W c X| ≤ (ℓ.derivBound * x) ^ k)
structure HullExpansionPrice (ℓ : StepParameters) (x : ℝ) (Λ : LabelSpace) (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop where
  price : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω) (P : Finset (Finset (TorusSite n))), IsHullState ℓ (clusterRange x) W Y → P ⊆ chainComponents (clusterRange x) Y → (∀ X ∈ chainComponents (clusterRange x) Y \ P, Φ n W Y ω X ≠ 0) →
    (open Classical in
      ∫⁻ ν, (if ∃ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X = 0 then 0 else
        ENNReal.ofReal ((∏ X ∈ P, Φ n W Y (glueLabel Y (P.biUnion id) ω ν) X) * Real.exp (∑ y ∈ Finset.univ.filter (fun y : TorusSite n => ∃ z ∈ P.biUnion id, (supDist y z : ℝ) < (clusterRange x : ℝ) / 4), φ n y W Y (glueLabel Y (P.biUnion id) ω ν))))
        ∂(Measure.pi fun _ : (P.biUnion id : Finset (TorusSite n)) => Λ.μ)) ≤ ENNReal.ofReal (Real.exp (-(x * ℓ.κ * ℓ.threshold ^ 2 * ((open Classical in (torusHotLumps ℓ W).filter (· ⊆ P.biUnion id)).card : ℝ)) - ℓ.κ₁ * x * ℓ.threshold ^ 2 * (excessLength ℓ (clusterRange x) (P.biUnion id) W : ℝ)))
structure HullExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ) (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) : Prop extends HullExpansionStates p x D Λ Dq Φ, HullExpansionDisplay p t x D f Λ Dq Φ φ, HullExpansionRegularity p x Λ Dq Φ φ, HullExpansionPrice p x Λ Φ φ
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
def HasExpansion (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) : Prop := (∀ n [NeZero n], p.n₀ ≤ n → Measurable (D n) ∧ (∀ U, 0 ≤ D n U) ∧ (∀ (g : TorusSite n → UnitQuaternion) (U : TorusField n), D n (gaugeTransform g U) = D n U) ∧ ∀ (g : TorusIsometry) (U U' : TorusField n), g.Transports U U' → D n U' = D n U) ∧ ∃ f : LocalDensity, ColdExpansion p t x D f ∧ ∃ (Λ : LabelSpace) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ) (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ), HullExpansion p t x D f Λ Dq Φ φ
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.LumpContours  variable {n : ℕ} [NeZero n] (L : ℕ) [NeZero L]
open Classical in
def clusterComponents (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) : Finset (Finset (TorusSite (n * L))) := chainComponents (10 * r) (bad.image Prod.fst ∪ Yt ∪ sitesInBlocks L C)
open Classical in
def attachedSites (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) : Finset (TorusSite (n * L)) := ((clusterComponents L r bad Yt C).filter fun X => (X ∩ sitesInBlocks L C).Nonempty).biUnion id
open Classical in
def coreBlocks (r : ℕ) (θ : Finset (TorusSite (n * L))) : Finset (TorusSite n) := Finset.univ.filter fun y => (sitesInBlocks L {y} ∩ thickening (4 * r) θ).Nonempty
open Classical in
def storedBlocks (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) : Finset (TorusSite n) := C ∪ coreBlocks L r (attachedSites L r bad Yt C)
def coarseHull (r r' : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) : Finset (TorusSite n) := thickening (r' / 2) (storedBlocks L r bad Yt C)
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields  variable {n : ℕ}
/-- The comparison can be made for the density itself or after centering it. -/
structure DensityBounds (ℓ : StepParameters) (C : ℝ) (h compared : LocalDensity) : Prop where
  smooth : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W → ContDiffThreeAt (h n y) W
  gauge : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (W : TorusField n), IsCold ℓ.threshold W → h n y (gaugeTransform g W) = h n y W
  translation : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y u : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W → h n y (TorusFields.translate u W) = h n (y + u) W
  decay : DerivDecay ℓ h fun _ m => C / ℓ.weight m
  local_density : LocalComparison ℓ compared fun m => C / ℓ.weight m
abbrev IsCurvatureFamily (ℓ : StepParameters) (C : ℝ) (h : LocalDensity) : Prop := DensityBounds ℓ C h (centered h)
def SumInvariantUnderIsometries (ℓ : StepParameters) (h : LocalDensity) : Prop := ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusIsometry) (W W' : TorusField n), IsCold ℓ.threshold W → IsCold ℓ.threshold W' → g.Transports W W' → ∑ y, centered h n y W' = ∑ y, centered h n y W
def planeAngle (g : ℝ) (i j : Fin 4) (x : TorusSite n) (k : Fin 4) : ℝ := if k = j then g * ((x i).val : ℝ)
  else if k = i ∧ (x i).val + 1 = n then -g * (n : ℝ) * ((x j).val : ℝ) else 0
def totalAngle (γ : ℝ) (ω : Fin 4 → Fin 4 → ℝ) (x : TorusSite n) (k : Fin 4) : ℝ := ∑ i, ∑ j, if i < j then planeAngle (γ * ω i j) i j x k else 0
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.BlockAverages
abbrev LatticeBond : Type := (Fin 4 → ℤ) × Fin 4
def offsetNorm (h : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (h i).natAbs
def bondPairDiam (c c' : LatticeBond) : ℕ := max (max (offsetNorm c.1) (offsetNorm c'.1)) (offsetNorm (c.1 - c'.1))
def planeCurvature (X : imaginaryQuaternions) (μ ν : Fin 4) : Fin 4 → Fin 4 → imaginaryQuaternions := fun α β => if α = μ ∧ β = ν then X else if α = ν ∧ β = μ then -X else 0
def quaternionI : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def unitPlaneCurvature : Fin 4 → Fin 4 → imaginaryQuaternions := planeCurvature quaternionI 0 1
def potentialNorm (c : LatticeBond) : ℝ := ‖linearPotential unitPlaneCurvature c‖
def expansionWeight (rt n₁ : ℝ) (m : ℕ) : ℝ := max 1 (((m : ℝ) / n₁) ^ 16000) * Real.exp (rt / 2 ^ 10 * m)
def potentialDecaySum (rt : ℝ) : ℝ := ∑' cc : LatticeBond × LatticeBond, potentialNorm cc.1 * potentialNorm cc.2 * Real.exp (-(rt / 2 ^ 6 * bondPairDiam cc.1 cc.2))
def potentialWeightSum (rt n₁ : ℝ) : ℝ := 2 * ∑' cc : LatticeBond × LatticeBond, potentialNorm cc.1 * potentialNorm cc.2 / expansionWeight rt n₁ (bondPairDiam cc.1 cc.2)
def weightGrowthSup (rt n₁ : ℝ) : ℝ := ⨆ m : ℕ, expansionWeight rt n₁ m * Real.exp (-(2 * (rt / 2 ^ 10) * m))
def maxOfFirstFour (N : ℕ → ℝ) : ℝ := max (max (N 0) (N 1)) (max (N 2) (N 3))
def baseConstant (Cs rt : ℝ) : ℝ := Cs * potentialDecaySum rt + 1
def expansionConstant (Cs Na rt n₁ : ℝ) : ℝ := weightGrowthSup rt n₁ * (2 * Cs + baseConstant Cs rt * Na) + baseConstant Cs rt
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.weightGrowthSup_nonneg (rt n₁ : ℝ) : 0 ≤ weightGrowthSup rt n₁ := Real.iSup_nonneg fun _ => mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
theorem one_le_baseConstant {Cs rt : ℝ} (hCs : 0 ≤ Cs) : 1 ≤ baseConstant Cs rt := le_add_of_nonneg_left (mul_nonneg hCs (tsum_nonneg fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le))
theorem baseConstant_le_expansionConstant {Cs Na rt n₁ : ℝ} (hCs : 0 ≤ Cs) (hNa : 0 ≤ Na) : baseConstant Cs rt ≤ expansionConstant Cs Na rt n₁ := le_add_of_nonneg_left (mul_nonneg (ClusterExpansionOfAStep.weightGrowthSup_nonneg _ _) (add_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (one_le_baseConstant hCs)) hNa)))
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusFields
def StepParameters.RangeFloor (ℓ : StepParameters) (c : ℝ) : Prop := ∀ x : ℝ, ℓ.y₁ ≤ x → ℓ.side ≤ clusterRange x ∧ (2 ^ 16 + 2 ^ 7 * ℓ.rt) * (clusterRange x : ℝ) ^ 4 ≤ c * x
variable {n : ℕ}
abbrev ClusterSupport (L n : ℕ) : Type := Finset (TorusBond (n * L)) × Finset (TorusSite (n * L))
variable [NeZero n] (L : ℕ) [NeZero L]
open Classical in
def clusterSupportSites (θ : ClusterSupport L n) : Finset (TorusSite (n * L)) := θ.1.image Prod.fst ∪ θ.2
def IsClusterSupport (r : ℕ) (θ : ClusterSupport L n) : Prop := (clusterSupportSites L θ).Nonempty ∧ ∀ y ∈ clusterSupportSites L θ, ∀ z ∈ clusterSupportSites L θ, ChainConnected (10 * r) (clusterSupportSites L θ) y z
open Classical in
def badBlockCount (θ : ClusterSupport L n) : ℕ := (θ.1.image fun b => parentBlock L b.1).card
def supportUnitCount (r : ℕ) (θ : ClusterSupport L n) : ℕ := badBlockCount L θ + ballCoverNumber (4 * r) θ.2
def clusterWeight (c x : ℝ) (r : ℕ) (θ : ClusterSupport L n) : ℝ := Real.exp (-(16 * c * x * (supportUnitCount L r θ : ℝ)))
def supportCore (r : ℕ) (θ : ClusterSupport L n) : Finset (TorusSite n) := coreBlocks L r (clusterSupportSites L θ)
def siteDiameter (S : Finset (TorusSite n)) : ℕ := S.sup fun y => S.sup fun z => supDist y z
open Classical in
def supportsAtBlock (r : ℕ) (Y : TorusSite n) : Finset (ClusterSupport L n) := Finset.univ.filter fun θ => IsClusterSupport L r θ ∧ Y ∈ supportCore L r θ
open Classical in
def supportOfComponent (bad : Finset (TorusBond (n * L))) (Yt X : Finset (TorusSite (n * L))) : ClusterSupport L n := (bad.filter fun b => b.1 ∈ X, Yt ∩ X)
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields  end YangMills.Construction.TorusLumps  end  namespace YangMills.Construction.TorusLumps  open YangMills.Construction.TorusFields
def wilsonWeight (β : ℝ) : TorusFunctional := fun n W => if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    Real.exp (-β * wilsonAction Finset.univ W)
open Classical in
def expansionCoupling (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) : ℝ := if h : ∃ x' : ℝ, HasExpansion p (t + 1) x' (kernelImage p x D) then h.choose else x
def couplingFlow (p : StepParameters) (β : ℝ) : ℕ → ℝ × TorusFunctional
  | 0 => (β, wilsonWeight β)
  | t + 1 => (expansionCoupling p t (couplingFlow p β t).1 (couplingFlow p β t).2,
      kernelImage p (couplingFlow p β t).1 (couplingFlow p β t).2)
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.StepCosts  open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.ColdStepAtMirrorFrames  variable {n : ℕ}
def torusSiteInFrame (F : BlockFrame) (j : ℕ) (x : TorusSite n) : F.Site j := siteOfCoords j fun i => ((x i).cast : ℤ)
def levelShare [NeZero n] (a : ℝ) (L : ℕ) : ℕ → Finset (TorusSite n) → TorusSite n → TorusField n → ℝ
  | 0, S, y, W => ∑ p ∈ plaquettesIn S,
      (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) / 4 * plaquetteEnergy W p.1 p.2.1 p.2.2
  | t + 1, S, y, W => minimalCellShare a (cellsOfSites (torusFrame L t n) S) (torusSiteInFrame (torusFrame L t n) (t + 1) y) (readAtLevel (torusFrame L t n) (t + 1) W)
def _root_.YangMills.Construction.HoleOnTori.stepHotLumps (ℓ : StepParameters) (X : Finset (TorusSite (n * ℓ.side))) (W : TorusField (n * ℓ.side)) : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0)) := hotLumps ℓ.grid ℓ.threshold (X.image (torusSiteInFrame (stepBlockFrame ℓ.side n) 0)) (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
def _root_.YangMills.Construction.HoleOnTori.topHotLumps (ℓ : StepParameters) (S₀ : Finset (TorusSite n)) (V : TorusField n) : Finset (Finset (TorusSite n)) := open Classical in
    (hotLumps ℓ.grid ℓ.threshold (S₀.image (torusSiteInFrame (stepBlockFrame ℓ.side (n / ℓ.side)) 0)) (readAtLevel (stepBlockFrame ℓ.side (n / ℓ.side)) 0 V)).image fun l => l.image (toTorusSite n)
abbrev BaseChoice (L n : ℕ) : Type := (stepBlockFrame L n).Cell → (stepBlockFrame L n).Site 0
def stepHotLumps (ℓ : StepParameters) (W : TorusField (n * ℓ.side)) : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0)) := hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
def bondFit (ℓ : StepParameters) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n) (c : TorusBond n) : ℝ := contourFit ℓ.baseDepth (stepHotLumps ℓ W) b (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
def chartCoord (ℓ : StepParameters) (V : TorusField n) (W : TorusField (n * ℓ.side)) (b : TorusBond (n * ℓ.side)) : imaginaryQuaternions := bondCoordinate 1 (readAtLevel (stepBlockFrame ℓ.side n) 1 V) (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 0 b.1, b.2)
def frameCoord (ℓ : StepParameters) (ρA : ℝ) (t m₀ : ℕ) (V : TorusField n) (b : TorusBond (n * ℓ.side)) : imaginaryQuaternions := bondFrameCoord ℓ.coupling ρA m₀ (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1, b.2) (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)
open Classical in
def chartBonds (L : ℕ) (n : ℕ) [NeZero n] [NeZero L] : Finset (TorusBond (n * L)) := Finset.univ.filter fun b => ¬ IsAxialTreeBond (F := stepBlockFrame L n) (torusSiteInFrame (stepBlockFrame L n) 0 b.1, b.2)
end YangMills.Construction.StepCosts  namespace YangMills.Construction.FrameLocality  open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts  end YangMills.Construction.FrameLocality  section  open scoped Topology Quaternion  namespace YangMills.Construction.SlopeCoefficient  open YangMills.Construction.TorusFields YangMills.Construction.BlockAverages
abbrev GaugeTotal : Type := (n : ℕ) → TorusField n → ℝ
def secondAxis : Fin 4 := 1
def hessianAtTrivial (H : GaugeTotal) (n : ℕ) (c c' : TorusBond n) (X X' : imaginaryQuaternions) : ℝ := mixedDeriv (H n) (trivialField n) ![c, c'] ![X, X']
structure IsGaugeTotalAt (H : GaugeTotal) (n : ℕ) : Prop where
  contDiffAt_perturb : ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 2 (fun t : Fin k → ℝ => H n (perturb c X t (trivialField n))) 0
  gauge_invariant_near : ∀ᶠ p : (TorusSite n → UnitQuaternion) × TorusField n in 𝓝 (1, trivialField n), H n (gaugeTransform p.1 p.2) = H n p.2
  constant_gauge_invariant : ∀ g : UnitQuaternion, ∀ᶠ V in 𝓝 (trivialField n), H n (gaugeTransform (fun _ => g) V) = H n V
end YangMills.Construction.SlopeCoefficient  end  end  section  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {F : BlockFrame}
noncomputable def restrictToTorus {j : ℕ} (n : ℕ) (W : F.GaugeField j) : TorusField n := fun x i => W (siteOfCoords j fun k => ((x k).cast : ℤ)) i
end YangMills.Construction.ColdStepAtMirrorFrames  end  section  set_option linter.unusedSectionVars false  noncomputable section  namespace YangMills.Construction.FrameTransfer  open BlockAverages  variable {F : BlockFrame}
def transferSite (F' : BlockFrame) (j' : ℕ) {j : ℕ} (x : F.Site j) : F'.Site j' := siteOfCoords j' (siteCoords x)
def transferField (F' : BlockFrame) (j' : ℕ) {j : ℕ} (X : F.GaugeField j) : F'.GaugeField j' := fun x i => X (transferSite F j x) i
def transferBond (F' : BlockFrame) (j' : ℕ) {j : ℕ} (c : F.Site j × Fin 4) : F'.Site j' × Fin 4 := (transferSite F' j' c.1, c.2)
end YangMills.Construction.FrameTransfer  namespace YangMills.Construction.FrameTorusAction  open BlockAverages TorusFields TorusLumps  section Casts  variable {a b c : ℕ}
theorem intCast_cast_self (u : ZMod a) : ((u.cast : ℤ) : ZMod a) = u := by simp
theorem intCast_cast_add (h : a = b) (u v : ZMod a) : (((u + v).cast : ℤ) : ZMod b) = ((u.cast : ℤ) : ZMod b) + ((v.cast : ℤ) : ZMod b) := by subst h; simp only [intCast_cast_self]
theorem intCast_cast_neg (h : a = b) (u : ZMod a) : (((-u).cast : ℤ) : ZMod b) = -((u.cast : ℤ) : ZMod b) := by subst h; simp only [intCast_cast_self]
theorem intCast_cast_intCast (h : a = b) (z : ℤ) : (((z : ZMod a).cast : ℤ) : ZMod b) = (z : ZMod b) := by subst h; simp only [intCast_cast_self]
theorem intCast_cast_roundTrip (h : a = b) (u : ZMod b) : (((((u.cast : ℤ) : ZMod a)).cast : ℤ) : ZMod b) = u := by subst h; simp only [intCast_cast_self]
theorem cast_intCast_cast (h : a = b) (u : ZMod a) : ((((u.cast : ℤ) : ZMod b)).cast : ℤ) = u.cast := by subst h; simp only [intCast_cast_self]
end Casts  section TwoFrames  variable {F F' : BlockFrame}  open FrameTransfer  variable {j j' : ℕ}
theorem siteCoords_transferSite (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) : siteCoords (transferSite F' j' x) = siteCoords x := funext fun i => cast_intCast_cast (h i) (x i)
theorem transferSite_transferSite (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) : transferSite F j (transferSite F' j' x) = x := funext fun k => intCast_cast_roundTrip (h k).symm (x k)
theorem transferSite_transferSite' (h : ∀ i, F.period j i = F'.period j' i) (y : F'.Site j') : transferSite F' j' (transferSite F j y) = y := transferSite_transferSite (fun i => (h i).symm) y
theorem transferSite_siteOfCoords (h : ∀ i, F.period j i = F'.period j' i) (z : Fin 4 → ℤ) : transferSite F' j' (siteOfCoords j z : F.Site j) = siteOfCoords j' z := funext fun i => intCast_cast_intCast (h i) (z i)
theorem transferSite_add (h : ∀ i, F.period j i = F'.period j' i) (x y : F.Site j) : transferSite F' j' (x + y) = transferSite F' j' x + transferSite F' j' y := funext fun i => intCast_cast_add (h i) (x i) (y i)
def frameSiteTransfer (h : ∀ i, F.period j i = F'.period j' i) : F.Site j ≃+ F'.Site j' := { toEquiv := ⟨transferSite F' j', transferSite F j, transferSite_transferSite h, transferSite_transferSite' h⟩, map_add' := transferSite_add h }
theorem transferSite_neg (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) : transferSite F' j' (- x) = - transferSite F' j' x := funext fun i => intCast_cast_neg (h i) (x i)
theorem transferSite_sub (h : ∀ i, F.period j i = F'.period j' i) (x y : F.Site j) : transferSite F' j' (x - y) = transferSite F' j' x - transferSite F' j' y := by rw [sub_eq_add_neg, transferSite_add h, transferSite_neg h, sub_eq_add_neg]
theorem transferSite_unitStep (h : ∀ i, F.period j i = F'.period j' i) (i : Fin 4) : transferSite F' j' (BlockAverages.unitStep j i : F.Site j) = BlockAverages.unitStep j' i := transferSite_siteOfCoords h _
theorem transferSite_stepDisplacement (h : ∀ i, F.period j i = F'.period j' i) (st : PathStep) : transferSite F' j' (stepDisplacement j st : F.Site j) = stepDisplacement j' st := by simp only [stepDisplacement, apply_ite (transferSite F' j' : F.Site j → F'.Site j'), transferSite_neg h, transferSite_unitStep h]
theorem linkValue_transferField (hp : ∀ i, F.period j i = F'.period j' i) (W : F'.GaugeField j') (x : F.Site j) (st : PathStep) : linkValue (transferField F j W) x st = linkValue W (transferSite F' j' x) st := by simp only [linkValue, transferField, transferSite_sub hp, transferSite_unitStep hp]
theorem pathHolonomy_transferField (hp : ∀ i, F.period j i = F'.period j' i) (W : F'.GaugeField j') (l : List PathStep) (x : F.Site j) : pathHolonomy (transferField F j W) x l = pathHolonomy W (transferSite F' j' x) l := by induction l generalizing x <;> simp only [pathHolonomy, linkValue_transferField hp, transferSite_add hp, transferSite_stepDisplacement hp, *]
theorem contourAverage_transferField (hL : F'.blockSide = F.blockSide) (hp : ∀ i, F.period j i = F'.period j' i) (hp1 : ∀ i, F.period (j + 1) i = F'.period (j' + 1) i) (W : F'.GaugeField j') (c : F.Site (j + 1) × Fin 4) : contourAverage (transferField F j W) c = contourAverage W (transferSite F' (j' + 1) c.1, c.2) := by simp only [contourAverage, hL, pathHolonomy_transferField hp, (show transferSite F' j' (refineSite c.1) = refineSite (transferSite F' (j' + 1) c.1) by unfold refineSite; rw [transferSite_siteOfCoords hp, siteCoords_transferSite hp1, hL])]
theorem blockFit_transferField (hL : F'.blockSide = F.blockSide) (hp : ∀ i, F.period j i = F'.period j' i) (hp1 : ∀ i, F.period (j + 1) i = F'.period (j' + 1) i) (W : F'.GaugeField j') (V : F'.GaugeField (j' + 1)) (c : F.Site (j + 1) × Fin 4) : blockFit (transferField F j W) (transferField F (j + 1) V) c = blockFit W V (transferSite F' (j' + 1) c.1, c.2) := by unfold blockFit; exact (@contourAverage_transferField F _ _ _ hL hp hp1 W c).symm ▸ (by rfl)
theorem mem_innerBonds_of_all_sites {S : Finset F.Cell} (h : ∀ x, x ∈ sitesOfCells S j) (c : F.Site j × Fin 4) : c ∈ innerBonds S j := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h _, Finset.mem_univ _⟩, h _⟩
theorem mem_innerPlaquettes_iff_of_all_sites {S : Finset F.Cell} (h : ∀ x, x ∈ sitesOfCells S j) (p : F.Site j × Fin 4 × Fin 4) : p ∈ innerPlaquettes S j ↔ p.2.1 < p.2.2 := by rw [innerPlaquettes, Finset.mem_filter]; exact ⟨fun hp => hp.2.1, fun hlt => ⟨by simp [h], hlt, fun x _ => h x⟩⟩
end TwoFrames
-- Torus
open ColdStepAtMirrorFrames  variable {F : BlockFrame} {m j : ℕ}
def siteOfTorusSite (j : ℕ) (x : TorusSite m) : F.Site j := siteOfCoords j fun k => ((x k).cast : ℤ)
theorem toTorusSite_siteOfTorusSite (hp : ∀ i, F.period j i = m) (x : TorusSite m) : toTorusSite m (siteOfTorusSite (F := F) j x) = x := funext fun k => intCast_cast_roundTrip (hp k) (x k)
theorem siteOfTorusSite_toTorusSite (hp : ∀ i, F.period j i = m) (y : F.Site j) : siteOfTorusSite j (toTorusSite m y) = y := funext fun k => intCast_cast_roundTrip (hp k).symm (y k)
def frameTorusCoordinates (hp : ∀ i, F.period j i = m) : TorusSite m ≃ F.Site j := ⟨siteOfTorusSite j, toTorusSite m, toTorusSite_siteOfTorusSite hp, siteOfTorusSite_toTorusSite hp⟩
theorem toTorusSite_add (hp : ∀ i, F.period j i = m) (x y : F.Site j) : toTorusSite m (x + y) = toTorusSite m x + toTorusSite m y := funext fun k => intCast_cast_add (hp k) (x k) (y k)
theorem siteOfInt_single (i : Fin 4) : (siteOfInt (Pi.single i 1) : TorusSite m) = TorusFields.unitStep m i := funext fun k => by simp [siteOfInt, TorusFields.unitStep, Pi.single_apply, apply_ite (fun z : ℤ => (z : ZMod m))]
theorem siteOfInt_basisVector (i : Fin 4) : (siteOfInt (LatticeFractionalIntegration.basisVector i) : TorusSite m) = TorusFields.unitStep m i := siteOfInt_single i
theorem toTorusSite_siteOfCoords (hp : ∀ i, F.period j i = m) (z : Fin 4 → ℤ) : toTorusSite m (siteOfCoords (F := F) j z) = (siteOfInt z : TorusSite m) := funext fun k => intCast_cast_intCast (hp k) (z k)
theorem toTorusSite_unitStep (hp : ∀ i, F.period j i = m) (i : Fin 4) : toTorusSite m (BlockAverages.unitStep (F := F) j i) = TorusFields.unitStep m i := by rw [BlockAverages.unitStep, toTorusSite_siteOfCoords hp, siteOfInt_single]
theorem siteOfTorusSite_add (hp : ∀ i, F.period j i = m) (x y : TorusSite m) : siteOfTorusSite (F := F) j (x + y) = siteOfTorusSite j x + siteOfTorusSite j y := funext fun k => intCast_cast_add (hp k).symm (x k) (y k)
theorem siteOfTorusSite_sub (hp : ∀ i, F.period j i = m) (x y : TorusSite m) : siteOfTorusSite (F := F) j (x - y) = siteOfTorusSite j x - siteOfTorusSite j y := map_sub (AddMonoidHom.mk' (siteOfTorusSite (F := F) j) (siteOfTorusSite_add hp)) x y
theorem siteOfTorusSite_siteOfInt (hp : ∀ i, F.period j i = m) (z : Fin 4 → ℤ) : siteOfTorusSite (F := F) j (siteOfInt z : TorusSite m) = siteOfCoords j z := funext fun k => intCast_cast_intCast (hp k).symm (z k)
theorem siteOfTorusSite_unitStep (hp : ∀ i, F.period j i = m) (i : Fin 4) : siteOfTorusSite (F := F) j (TorusFields.unitStep m i) = BlockAverages.unitStep j i := by rw [← siteOfInt_single, siteOfTorusSite_siteOfInt hp, BlockAverages.unitStep]
theorem readAtLevel_siteOfTorusSite (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : TorusSite m) (i : Fin 4) : readAtLevel F j W (siteOfTorusSite j x) i = W x i := congrFun (congrArg W (toTorusSite_siteOfTorusSite hp x)) i
theorem restrictToTorus_toTorusSite (hp : ∀ i, F.period j i = m) (W : F.GaugeField j) (y : F.Site j) (i : Fin 4) : restrictToTorus m W (toTorusSite m y) i = W y i := congrFun (congrArg W (siteOfTorusSite_toTorusSite hp y)) i
theorem plaquetteHolonomy_eq_holonomy (hp : ∀ i, F.period j i = m) (W : F.GaugeField j) (y : F.Site j) (μ ν : Fin 4) : plaquetteHolonomy W (y, μ, ν) = TorusFields.holonomy (restrictToTorus m W) (toTorusSite m y) μ ν := by simp only [plaquetteHolonomy_eq_four_edges, TorusFields.holonomy, (fun (i : Fin 4) => show toTorusSite m y + TorusFields.unitStep m i = toTorusSite m (y + BlockAverages.unitStep j i) by rw [toTorusSite_add hp, toTorusSite_unitStep hp]), restrictToTorus_toTorusSite hp, mul_assoc]
theorem restrictToTorus_readAtLevel (hp : ∀ i, F.period j i = m) (W : TorusField m) : restrictToTorus m (readAtLevel F j W) = W := funext fun x => funext (readAtLevel_siteOfTorusSite hp W x)
theorem plaquetteHolonomy_readAtLevel_eq (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : F.Site j) (μ ν : Fin 4) : plaquetteHolonomy (readAtLevel F j W) (x, μ, ν) = TorusFields.holonomy W (toTorusSite m x) μ ν := by rw [plaquetteHolonomy_eq_holonomy hp, restrictToTorus_readAtLevel hp]
theorem plaquetteDefect_readAtLevel_eq (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : F.Site j) (μ ν : Fin 4) : plaquetteDefect (readAtLevel F j W) (x, μ, ν) = curvature W (toTorusSite m x) μ ν := by unfold plaquetteDefect curvature; rw [plaquetteHolonomy_readAtLevel_eq hp]
theorem mem_finiteCells (F : BlockFrame) (hs : ∀ i, 0 < F.extent i) (z : F.Cell) : z ∈ finiteCells F := ColdStepAtMirrorFrames.mem_finiteCells_of_pos_extent hs z
end YangMills.Construction.FrameTorusAction  end  end  noncomputable section  section  namespace YangMills.Construction.TorusLumps  end YangMills.Construction.TorusLumps  namespace YangMills.Construction.TorusFields
def TorusIsometry.scaledLift (L : ℕ) (g : TorusIsometry) : TorusIsometry := ⟨g.axisPerm, g.axisSign, fun i => (L : ℤ) * g.offset i, g.axisSign_unit⟩
end YangMills.Construction.TorusFields  namespace YangMills.Construction.TranslationKernel  open TorusFields
def translation (v : Fin 4 → ℤ) : TorusIsometry := ⟨1, fun _ => 1, fun i => - v i, fun _ => Or.inl rfl⟩
theorem translation_transports {m : ℕ} (v : Fin 4 → ℤ) (W : TorusField m) : (translation v).Transports W (TorusFields.translate (siteOfInt v) W) := fun x k => by
  have e : (translation v).mapSite x + siteOfInt v = x := funext fun i => by simp [TorusIsometry.mapSite, translation, siteOfInt]
  simp only [translation, if_true, ← Equiv.Perm.inv_def, inv_one, Equiv.Perm.one_apply]
  show W ((translation v).mapSite x + siteOfInt v) k = W x k; rw [e]
theorem scaledLift_translation (L : ℕ) (v : Fin 4 → ℤ) : (translation v).scaledLift L = translation fun i => (L : ℤ) * v i := by simp [TorusIsometry.scaledLift, translation]
end YangMills.Construction.TranslationKernel  namespace YangMills.Construction.TorusLumps  open BlockAverages TorusFields
def CouplingFloorExists : Prop := ∀ (c : ℝ) (L : ℕ) (rt : ℝ), 0 < c → ∃ y₀ : ℝ, ∀ x : ℝ, y₀ ≤ x → L ≤ clusterRange x ∧ (2 ^ 16 + 2 ^ 7 * rt) * (clusterRange x : ℝ) ^ 4 ≤ c * x
def PolynomialBelowExponential : Prop := ∀ (a κ B : ℝ) (p q : ℕ), 0 < κ → 0 < B → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ x : ℝ, y₀ ≤ x → ∀ k : ℕ, (clusterRange x : ℝ) / B ≤ k → a * x ^ p * ((k : ℝ) + 1) ^ q * Real.exp (-(κ * k)) ≤ 1
end YangMills.Construction.TorusLumps  namespace YangMills.Construction.BaseTranslations  open BlockAverages StepCosts TorusFields TorusLumps
def translateBases {L n : ℕ} (v : Fin 4 → ℤ) (b : BaseChoice L n) : BaseChoice L n := fun y => b (y + siteOfCoords (stepBlockFrame L n).top v) - siteOfCoords (stepBlockFrame L n).depth fun i => (L : ℤ) * v i
end YangMills.Construction.BaseTranslations  end  namespace YangMills.Construction.TorusLumps  open BlockAverages TorusFields
def offsetSupNorm (u : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (u i).natAbs
def HasPolynomialGrowth (B : (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions) : Prop := ∃ (K : ℝ) (p : ℕ), ∀ c, ‖B c‖ ≤ K * (1 + (offsetSupNorm c.1 : ℝ)) ^ p
theorem HasPolynomialGrowth.of_affine {B : (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions} (A : Fin 4 → Fin 4 → imaginaryQuaternions) (e : Fin 4 → imaginaryQuaternions) (hB : ∀ x μ, B (x, μ) = (∑ ν, (x ν : ℝ) • A μ ν) + e μ) : HasPolynomialGrowth B := by refine ⟨∑ μ, (∑ ν, ‖A μ ν‖ + ‖e μ‖), 1, ?_⟩; rintro ⟨x, μ⟩; have hx (ν) : |((x ν : ℤ) : ℝ)| ≤ offsetSupNorm x := (by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ ν) : (x ν).natAbs ≤ offsetSupNorm x)); have hK : ∑ ν, ‖A μ ν‖ + ‖e μ‖ ≤ ∑ μ', (∑ ν, ‖A μ' ν‖ + ‖e μ'‖) := Finset.single_le_sum (f := fun μ' => ∑ ν, ‖A μ' ν‖ + ‖e μ'‖) (fun _ _ => by positivity) (Finset.mem_univ μ); have h1 : ‖∑ ν, ((x ν : ℤ) : ℝ) • A μ ν‖ ≤ (offsetSupNorm x : ℝ) * ∑ ν, ‖A μ ν‖ := (by refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ν _ => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hx ν) (norm_nonneg _)); obtain ⟨hA, he⟩ := (show 0 ≤ ∑ ν, ‖A μ ν‖ by positivity), (norm_nonneg _ : 0 ≤ ‖e μ‖); show ‖B (x, μ)‖ ≤ _ * (1 + (offsetSupNorm x : ℝ)) ^ 1; rw [hB, pow_one]; exact (norm_add_le _ _).trans (le_trans (by linarith only [h1,hA,mul_nonneg he (Nat.cast_nonneg (α := ℝ) (offsetSupNorm x))]) (mul_le_mul_of_nonneg_right hK (by positivity)))
end YangMills.Construction.TorusLumps  section  open scoped Quaternion  open MeasureTheory  namespace YangMills.Construction.StepSettings  open BlockAverages ColdStepAtMirrorFrames StepCosts TorusFields TorusLumps
structure StepSetup where
  params : StepParameters
  depth : ℕ
  coupling : ℝ
  nextCoupling : ℝ
  functional : TorusFunctional
  density : LocalDensity
  labels : LabelSpace
  labelWeight : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  clusterFactor : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → Finset (TorusSite n) → ℝ
  siteDensity : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  anchorRadius : ℝ
  barrierFn : ℝ → ℝ
variable (R : StepSetup)
def StepSetup.range : ℕ := clusterRange R.coupling
def StepSetup.frameReach : ℕ := R.range / 2 ^ 11
def StepSetup.ballRadius : ℝ := R.params.threshold / 64
variable {n : ℕ}
def StepSetup.nextRange (R : StepSetup) : ℕ := clusterRange R.nextCoupling
variable {R}
def StepSetup.HasExpansions (R : StepSetup) : Prop := ColdExpansion R.params R.depth R.coupling R.functional R.density ∧ HullExpansion R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight R.clusterFactor R.siteDensity
end YangMills.Construction.StepSettings  namespace YangMills.Construction.StepSettings  open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts  variable (R : StepSetup) {n : ℕ}
def hotCoreSites [NeZero n] (V : TorusField n) : Finset (TorusSite n) := thickening (2 * R.nextRange) (torusHotSites R.params V)
def bondMark (V : TorusField n) (W : TorusField (n * R.params.side)) (b : TorusBond (n * R.params.side)) : ℝ := cutoffFactor R.ballRadius R.barrierFn ‖((chartCoord R.params V W b : imaginaryQuaternions) : ℍ[ℝ]) - ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ])‖
section Offsets  variable {L : ℕ}
def blockSite (y : TorusSite n) (o : BlockOffset L) : TorusSite (n * L) := siteOfInt fun i => (L : ℤ) * ((y i).cast : ℤ) + (((o i : ℕ) : ℤ) - ((L : ℤ) - 1) / 2)
def siteOffset [NeZero L] (x : TorusSite (n * L)) : BlockOffset L := fun i => Fin.ofNat L (((((x i).cast : ℤ) + ((L : ℤ) - 1) / 2) % (L : ℤ)).toNat)
end Offsets  variable [NeZero n]
def markedBonds (C : Finset (TorusSite n)) : Finset (TorusBond (n * R.params.side)) := open Classical in (chartBonds R.params.side n).filter fun b => parentBlock R.params.side b.1 ∉ C
def markProduct (C : Finset (TorusSite n)) (V : TorusField n) (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side))) : ℝ := open Classical in
  ∏ b ∈ markedBonds R C, if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b
def baseOffset (b : BaseChoice R.params.side n) (y : TorusSite n) : BlockOffset R.params.side := siteOffset (toTorusSite (n * R.params.side) (b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)))
def blockConfigAt (C Z : Finset (TorusSite n)) (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) (y : TorusSite n) : BlockLabels R.labels.Ω R.params.side := open Classical in
  ⟨decide (y ∈ C), (fun q => decide ((blockSite y q.1, q.2) ∈ bad)), (fun o => if h : blockSite y o ∈ Yt then Sum.inr (ωt ⟨_, h⟩) else Sum.inl ()), baseOffset R b y, fun q => if parentBlock R.params.side (blockSite (L := R.params.side) y q.1 + TorusFields.unitStep (n * R.params.side) q.2) ∈ Z then Sum.inr (W (blockSite y q.1) q.2) else Sum.inl ()⟩
abbrev CoarseState (n : ℕ) : Type := Σ Y : Finset (TorusSite n), (Y → CoarseLabel R.labels.Ω R.params.side)
def coarseStateOf (C : Finset (TorusSite n)) (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : CoarseState R n := open Classical in
  ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, fun y => if (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C then
      Sum.inr (blockConfigAt R C (storedBlocks R.params.side R.range bad Yt C) W Yt ωt bad b y)
    else Sum.inl ()⟩
variable {R}
def CoarseState.markAt (q : CoarseState R n) (y : TorusSite n) : Option (BlockLabels R.labels.Ω R.params.side) := open Classical in
  if h : y ∈ q.1 then (match q.2 ⟨y, h⟩ with
    | Sum.inr s => some s
    | Sum.inl _ => none) else none
def CoarseState.fieldWithStoredLinks (q : CoarseState R n) (W : TorusField (n * R.params.side)) : TorusField (n * R.params.side) := fun x i =>
  match q.markAt (parentBlock R.params.side x) with
  | some s => (match s.linkValue (siteOffset x, i) with
    | Sum.inr g => g
    | Sum.inl _ => W x i)
  | none => W x i
def CoarseState.labelAt (q : CoarseState R n) (z : TorusSite (n * R.params.side)) : WithNone R.labels.Ω := match q.markAt (parentBlock R.params.side z) with
  | some s => s.siteLabel (siteOffset z)
  | none => Sum.inl ()
open Classical in
def CoarseState.unlabelled (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) : Finset (TorusSite (n * R.params.side)) := Yt.filter fun z => q.labelAt z = Sum.inl ()
def CoarseState.fillLabels (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) (ν : q.unlabelled Yt → R.labels.Ω) : Yt → R.labels.Ω :=
  open Classical in fun z => match hz : q.labelAt (z : TorusSite (n * R.params.side)) with
    | Sum.inr a => a
    | Sum.inl _ => ν ⟨z, Finset.mem_filter.mpr ⟨z.2, by rw [hz]⟩⟩
def baseLaw (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) : ℝ := open Classical in
  if b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)
  then 1 / ((baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)).card : ℝ) else 0
variable (R)
def stepWeight (C : Finset (TorusSite n)) (V : TorusField n) (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : ℝ := R.labelWeight (n * R.params.side) W Yt ωt * baseLaw W b * (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4, bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W) (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c) * markProduct R C V W bad
open Classical in
def coarseStateMass (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) : ENNReal := ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n, ∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω, (if IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧ coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q then
        ENNReal.ofReal (stepWeight R C V (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b) else 0)
      ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
def coarseStateWeight (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) : ℝ := (coarseStateMass R C V q).toReal
end YangMills.Construction.StepSettings  namespace YangMills.Construction.StepSettings
def StepSetup.IsStep (R : StepSetup) : Prop := R.HasExpansions ∧ R.coupling ≤ 1.01 * R.nextCoupling ∧ R.range ≤ R.nextRange + 1
end YangMills.Construction.StepSettings  end  section  open MeasureTheory  namespace YangMills.Construction  open BlockAverages TorusFields TorusLumps StepSettings  namespace StepSettings  variable {R : StepSetup} {n : ℕ} [NeZero n]
open Classical in
def CoarseState.labelSet (q : CoarseState R n) : Finset (TorusSite (n * R.params.side)) := Finset.univ.filter fun z => q.labelAt z ≠ Sum.inl ()
open Classical in
def CoarseState.labeling (q : CoarseState R n) : q.labelSet → R.labels.Ω := fun z => match hz : q.labelAt (z : TorusSite (n * R.params.side)) with
  | Sum.inr a => a
  | Sum.inl _ => absurd hz (Finset.mem_filter.mp z.2).2
end StepSettings  namespace ClusterExpansionOfAStep  variable {R : StepSetup} {n : ℕ}  section Labels  variable [NeZero n]
def gaugeOnCoarseState (q : CoarseState R n) (g : TorusSite n → UnitQuaternion) (y : TorusSite n) (s : BlockLabels R.labels.Ω R.params.side) : BlockLabels R.labels.Ω R.params.side := open Classical in
  { s with
    siteLabel := fun o => if h : blockSite y o ∈ q.labelSet then
        Sum.inr (R.labels.act q.labelSet (blockConstantGauge R.params.side g) q.labeling ⟨_, h⟩)
      else s.siteLabel o
    linkValue := fun c => match s.linkValue c with
      | Sum.inr w => Sum.inr (blockConstantGauge R.params.side g (blockSite y c.1) * w *
          (blockConstantGauge R.params.side g (blockSite y c.1 + TorusFields.unitStep (n * R.params.side) c.2))⁻¹)
      | Sum.inl u => Sum.inl u }
def coarseGaugeAct (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side) : Y → CoarseLabel R.labels.Ω R.params.side := fun y =>
  match ω y with
  | Sum.inr s => Sum.inr (gaugeOnCoarseState (R := R) ⟨Y, ω⟩ g y s)
  | Sum.inl u => Sum.inl u
end Labels  variable (R)
structure CoarseLabelFacts : Prop where
  standardBorel : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)
  sigmaFinite : SigmaFinite (coarseLabelMeasure R.labels.μ R.params.side)
  measurable_act : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)), Measurable fun p : (TorusSite n → UnitQuaternion) × (Y → CoarseLabel R.labels.Ω R.params.side) => coarseGaugeAct (R := R) Y p.1 p.2
  act_one : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side), coarseGaugeAct (R := R) Y (fun _ => 1) ω = ω
  act_mul : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side), coarseGaugeAct (R := R) Y (g * g') ω = coarseGaugeAct (R := R) Y g (coarseGaugeAct (R := R) Y g' ω)
  measurePreserving_act : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion), MeasurePreserving (coarseGaugeAct (R := R) Y g) (Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) (Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)
  act_local : ∀ {n : ℕ} [NeZero n] (Y Y' : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (ω' : Y' → CoarseLabel R.labels.Ω R.params.side) (y : TorusSite n) (hy : y ∈ Y) (hy' : y ∈ Y'), (∀ z, supDist z y ≤ 1 → g z = g' z) → (∀ z, supDist z y ≤ 1 → (z ∈ Y ↔ z ∈ Y')) → (∀ z (hz : z ∈ Y) (hz' : z ∈ Y'), supDist z y ≤ 1 → ω ⟨z, hz⟩ = ω' ⟨z, hz'⟩) → coarseGaugeAct (R := R) Y g ω ⟨y, hy⟩ = coarseGaugeAct (R := R) Y' g' ω' ⟨y, hy'⟩
  act_free : ∀ {n : ℕ} [NeZero n] (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (y : Y), (∀ z, supDist z (y : TorusSite n) ≤ 1 → g z = 1) → coarseGaugeAct (R := R) Y g ω y = ω y
def coarseLabelSpace (h : CoarseLabelFacts R) : LabelSpace := @LabelSpace.mk (CoarseLabel R.labels.Ω R.params.side) inferInstance h.standardBorel (coarseLabelMeasure R.labels.μ R.params.side) h.sigmaFinite (fun Y g ω => coarseGaugeAct (R := R) Y g ω)
    h.measurable_act h.act_one h.act_mul h.measurePreserving_act h.act_local h.act_free
end ClusterExpansionOfAStep  end YangMills.Construction  namespace YangMills.Construction.StepSettings  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.StepCosts  variable {R : StepSetup} {n : ℕ} [NeZero n]
open Classical in
def CoarseState.restrict (q : CoarseState R n) (X : Finset (TorusSite n)) : CoarseState R n := ⟨q.1 ∩ X, fun y => q.2 ⟨y, (Finset.mem_inter.mp y.2).1⟩⟩
open Classical in
def CoarseState.markedZone (q : CoarseState R n) : Finset (TorusSite n) := q.1.filter fun y => (q.markAt y).isSome
open Classical in
def CoarseState.storedBadBonds (q : CoarseState R n) : Finset (TorusBond (n * R.params.side)) := Finset.univ.filter fun b => ∃ s, q.markAt (parentBlock R.params.side b.1) = some s ∧ s.badBond (siteOffset b.1, b.2) = true
open Classical in
def CoarseState.storedFieldBonds (q : CoarseState R n) : Finset (TorusBond (n * R.params.side)) := Finset.univ.filter fun b => ∃ s, q.markAt (parentBlock R.params.side b.1) = some s ∧ s.linkValue (siteOffset b.1, b.2) ≠ Sum.inl ()
open Classical in
def bondsOverBlocks (L : ℕ) [NeZero L] (Z : Finset (TorusSite n)) : Finset (TorusBond (n * L)) := Finset.univ.filter fun b => parentBlock L b.1 ∈ Z ∧ parentBlock L (b.1 + TorusFields.unitStep (n * L) b.2) ∈ Z
def CoarseState.storedField (q : CoarseState R n) : TorusField (n * R.params.side) := q.fieldWithStoredLinks (trivialField _)
abbrev hotLumpsOn (ℓ : StepParameters) {m : ℕ} (S : Finset (TorusSite m)) (W : TorusField m) := HoleOnTori.topHotLumps ℓ S W
def hotNeighbourhoodOn (R : StepSetup) (X : Finset (TorusSite n)) (V : TorusField n) : Finset (TorusSite n) := thickening (2 * R.nextRange) ((hotLumpsOn R.params X V).biUnion id)
abbrev frameHotLumps (ℓ : StepParameters) (S : Finset (TorusSite (n * ℓ.side))) (W : TorusField (n * ℓ.side)) := HoleOnTori.stepHotLumps ℓ S W
def frameHotLumpSites (ℓ : StepParameters) (S : Finset (TorusSite (n * ℓ.side))) (W : TorusField (n * ℓ.side)) : Finset (Finset (TorusSite (n * ℓ.side))) := open Classical in (frameHotLumps ℓ S W).image fun l => l.image (toTorusSite (n * ℓ.side))
open Classical in
def blockBaseWeight (ℓ : StepParameters) (h : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))) (y : (stepBlockFrame ℓ.side n).Cell) (z : (stepBlockFrame ℓ.side n).Site 0) : ℝ := if z ∈ baseSitesAt ℓ.baseDepth h y then 1 / ((baseSitesAt ℓ.baseDepth h y).card : ℝ) else 0
structure CoarseState.IsAdmissibleCoarseState (C X : Finset (TorusSite n)) (p : CoarseState R n) : Prop where
  eq_thickening : X = thickening (R.nextRange / 2) p.markedZone
  isCore_eq : ∀ y s, p.markAt y = some s → s.isCore = (open Classical in decide (y ∈ C))
  subset_dataZone : C ⊆ p.markedZone
  badBonds_subset : p.storedBadBonds ⊆ markedBonds R C
  fieldBonds_eq : p.storedFieldBonds = bondsOverBlocks R.params.side p.markedZone
  attached_eq : (open Classical in attachedSites R.params.side R.range p.storedBadBonds p.labelSet C = p.storedBadBonds.image Prod.fst ∪ p.labelSet ∪ sitesInBlocks R.params.side C)
  storedBlocks_eq : storedBlocks R.params.side R.range p.storedBadBonds p.labelSet C = p.markedZone
  hotHull_subset : thickening (2 * R.range) ((frameHotLumpSites R.params (sitesInBlocks R.params.side p.markedZone) p.storedField).biUnion id) ⊆ p.labelSet
  component_meets : ∀ Xc ∈ chainComponents R.range p.labelSet, ∃ l ∈ frameHotLumpSites R.params (sitesInBlocks R.params.side p.markedZone) p.storedField, (open Classical in (l ∩ Xc).Nonempty)
open Classical in
def admissibilityIndicator (V : TorusField n) (q : CoarseState R n) (X : Finset (TorusSite n)) : ℝ := if (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X then 1 else 0
def clusterFactorProduct (q : CoarseState R n) (X : Finset (TorusSite n)) : ℝ := ∏ Xc ∈ chainComponents R.range (q.restrict X).labelSet, R.clusterFactor (n * R.params.side) (q.restrict X).storedField (q.restrict X).labelSet (q.restrict X).labeling Xc
open Classical in
def markFactorProduct (V : TorusField n) (q : CoarseState R n) (X : Finset (TorusSite n)) : ℝ := ∏ b ∈ markedBonds R (hotNeighbourhoodOn R X V) ∩ bondsOverBlocks R.params.side (q.restrict X).markedZone, if b ∈ (q.restrict X).storedBadBonds then 1 - bondMark R V (q.restrict X).storedField b
    else bondMark R V (q.restrict X).storedField b
def baseFactorProduct (q : CoarseState R n) (X : Finset (TorusSite n)) : ℝ := ∏ y ∈ (q.restrict X).markedZone, match (q.restrict X).markAt y with
    | some s => blockBaseWeight R.params
        (frameHotLumps R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) (q.restrict X).storedField) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) (torusSiteInFrame (stepBlockFrame R.params.side n) 0 (blockSite y s.basePoint))
    | none => 1
def coarseFactor (V : TorusField n) (q : CoarseState R n) (X : Finset (TorusSite n)) : ℝ := admissibilityIndicator V q X * clusterFactorProduct q X * markFactorProduct V q X * baseFactorProduct q X
variable (R)
def coarseFactorExpansion (m : ℕ) (V : TorusField m) (Y : Finset (TorusSite m)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (X : Finset (TorusSite m)) : ℝ := if h : m = 0 then 0 else
    haveI : NeZero m := ⟨h⟩
    coarseFactor V (⟨Y, ω⟩ : CoarseState R m) X
def coarseWeightExpansion (m : ℕ) (V : TorusField m) (Y : Finset (TorusSite m)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) : ℝ := if h : m = 0 then 0 else
    haveI : NeZero m := ⟨h⟩
    coarseStateWeight R (hotCoreSites R V) V ⟨Y, ω⟩
end YangMills.Construction.StepSettings  namespace YangMills.Construction.WeightedResponses  open TorusFields TorusLumps StepCosts BlockAverages  variable {n : ℕ}
def fieldAtBond (V : TorusField n) (c : TorusBond n) (g : UnitQuaternion) : TorusField n := Function.update V c.1 (Function.update (V c.1) c.2 g)
def bondKernelAt (ℓ : StepParameters) (x : ℝ) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n) (c : TorusBond n) : ℝ := bondKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
def fitConditionalMean (ℓ : StepParameters) (x : ℝ) (W : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n) (c : TorusBond n) : ℝ := ∫ g : UnitQuaternion, bondFit ℓ W (fieldAtBond (trivialField n) c g) b c * bondKernelAt ℓ x W (fieldAtBond (trivialField n) c g) b c ∂haarUnit
def bondScore (ℓ : StepParameters) (x : ℝ) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n) (c : TorusBond n) : ℝ := bondFit ℓ W V b c - fitConditionalMean ℓ x W b c
end YangMills.Construction.WeightedResponses  end  end  namespace YangMills.Construction.ClusterExpansionOfAStep
def CoarseLabelsStandard : Prop := ∀ R : StepSettings.StepSetup, 2 ≤ R.params.side → CoarseLabelFacts R
