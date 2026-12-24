import YangMills.Minimizers.Chains.BoundsOfTheReferenceProof
import YangMills.Minimizers.Chains.FactsOfTheLogarithm
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.FlatPairing
open BlockAverages LatticeFractionalIntegration FiniteDifferences
open LatticePaths (AllAlong allAlong_head endpoint supNorm_zero bondContour_spec length_bondContour_le)
section Triangles
abbrev PointTriple : Type := Lattice4 × Lattice4 × Lattice4
def tripleNorm (κ : ℝ) (t : PointTriple) : ℝ := κ * ((supNorm t.1 : ℝ) + supNorm t.2.1 + supNorm t.2.2)
def trianglePairing (P0 : Lattice4 × Lattice4 → ℝ) (P1 : Lattice4 × Lattice4 → ℍ[ℝ]) (t : PointTriple) : ℍ[ℝ] :=
  pairingValue P0 P1 t.1 t.2.1 * pairingValue P0 P1 t.2.1 t.2.2 * pairingValue P0 P1 t.2.2 t.1
variable {κ ρ B : ℝ} {D : Set Lattice4} {P0 : Lattice4 × Lattice4 → ℝ} {P1 : Lattice4 × Lattice4 → ℍ[ℝ]}
theorem scaledPairNorm_nonneg (hκ : 0 ≤ κ) (a : Lattice4 × Lattice4) : 0 ≤ scaledPairNorm κ a := by
  unfold scaledPairNorm; positivity
theorem tripleNorm_nonneg (hκ : 0 ≤ κ) (a : PointTriple) : 0 ≤ tripleNorm κ a := by unfold tripleNorm; positivity
theorem finiteDiffBound_edges (hκ : 0 ≤ κ) {W : Type} [NormedAddCommGroup W] {Bf : ℝ} {f : Lattice4 × Lattice4 → W}
    (hB : 0 ≤ Bf) (h : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) Bf f) : FiniteDiffBound (tripleNorm κ) 3
    (D ×ˢ D ×ˢ D) Bf (fun t => f (t.1, t.2.1)) ∧ FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf
    (fun t => f (t.2.1, t.2.2)) ∧ FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf (fun t => f (t.2.2, t.1)) := by
  have project (p : PointTriple →+ Lattice4 × Lattice4) (hp : ∀ t ∈ D ×ˢ D ×ˢ D, p t ∈ D ×ˢ D)
    (hn : ∀ t, scaledPairNorm κ (p t) ≤ tripleNorm κ t) : FiniteDiffBound (tripleNorm κ) 3
    (D ×ˢ D ×ˢ D) Bf (fun t => f (p t)) := h.pullback (scaledPairNorm_nonneg hκ) p p (map_add p) hn hB hp
  refine ⟨project (AddMonoidHom.mk' (fun t => (t.1, t.2.1)) (fun _ _ => rfl)) (fun _ h => ⟨h.1, h.2.1⟩) ?_,
    project (AddMonoidHom.mk' (fun t => (t.2.1, t.2.2)) (fun _ _ => rfl)) (fun _ h => ⟨h.2.1, h.2.2⟩) ?_,
    project (AddMonoidHom.mk' (fun t => (t.2.2, t.1)) (fun _ _ => rfl)) (fun _ h => ⟨h.2.2, h.1⟩) ?_⟩
  all_goals
    intro t; simp only [scaledPairNorm, tripleNorm, AddMonoidHom.mk'_apply]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.1), (Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.2.1),
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.2.2)]
theorem finiteDiffBound_pairingValue (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hρ1 : ρ ≤ 1) (h0 : FiniteDiffBound
    (scaledPairNorm κ) 3 (D ×ˢ D) B P0) (h1 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) ρ P1) :
    FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) (2 * B) (fun p => pairingValue P0 P1 p.1 p.2) := by
  have := (NearlyConstantKernel.finiteDiffBound_coe h0).add h1
  exact this.bound_mono (scaledPairNorm_nonneg hκ) (by linarith)
theorem finiteDiffBound_trianglePairing (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hρ1 : ρ ≤ 1)
    (h0 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) B P0) (h1 : FiniteDiffBound (scaledPairNorm κ) 3
    (D ×ˢ D) ρ P1) : FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) (512 * B ^ 3) (trianglePairing P0 P1) := by
  have hl := tripleNorm_nonneg hκ
  have hb : 0 ≤ 2 * B := by linarith
  obtain ⟨f1, f2, f3⟩ := finiteDiffBound_edges hκ hb (finiteDiffBound_pairingValue hκ hB hρ1 h0 h1)
  have m1 := FiniteDiffBound.mul hl hb hb f1 f2
  exact (FiniteDiffBound.mul hl (by positivity) hb m1 f3).changeBound (by ring)
theorem finiteDiffBound_pure_trianglePairing (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (h0 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) B P0)
    (h1 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) ρ P1) : FiniteDiffBound
    (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) (448 * B ^ 2 * ρ) (fun t => pureComponent (trianglePairing P0 P1 t)) := by
  have hl := tripleNorm_nonneg hκ
  have hb : 0 ≤ 2 * B := by linarith
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨-, f2, f3⟩ := finiteDiffBound_edges hκ hb (finiteDiffBound_pairingValue hκ hB hρ1 h0 h1)
  obtain ⟨a1, a2, -⟩ := finiteDiffBound_edges hκ hB0 (NearlyConstantKernel.finiteDiffBound_coe h0)
  obtain ⟨b1, b2, b3⟩ := finiteDiffBound_edges hκ hρ0 h1
  have t1 := FiniteDiffBound.mul hl (by positivity) hb (FiniteDiffBound.mul hl hρ0 hb b1 f2) f3
  have t2 := FiniteDiffBound.mul hl (by positivity) hb (FiniteDiffBound.mul hl hB0 hρ0 a1 b2) f3
  have t3 := FiniteDiffBound.mul hl (by positivity) hρ0 (FiniteDiffBound.mul hl hB0 hB0 a1 a2) b3
  have s' := ((t1.add t2).add t3).map pureComponentHom (fun w => norm_pureComponent_le w)
  refine FiniteDiffBound.changeBound (s'.congr fun t => ?_) (by ring); simp only [pureComponentHom_apply]
  rw [← zero_add (pureComponent _), ← pureComponent_coe (P0 (t.1, t.2.1) * P0 (t.2.1, t.2.2) * P0 (t.2.2, t.1)),
    ← pureComponent_add]
  congr 1; simp only [trianglePairing, pairingValue, Quaternion.coe_mul]
  noncomm_ring
variable (hsym : ∀ a b, pairingValue P0 P1 b a = star (pairingValue P0 P1 a b))
include hsym
theorem star_pairingValue_self (a : Lattice4) : star (pairingValue P0 P1 a a) = pairingValue P0 P1 a a :=
  (hsym a a).symm
theorem pure_trianglePairing_fst_eq (a c : Lattice4) : pureComponent (trianglePairing P0 P1 (a, a, c)) = 0 := by
  simp only [trianglePairing]
  rw [hsym a c, mul_assoc, Quaternion.self_mul_star, eq_coe_re_of_star_eq (star_pairingValue_self hsym a),
    ← Quaternion.coe_mul, pureComponent_coe]
theorem pure_trianglePairing_snd_eq (a b : Lattice4) : pureComponent (trianglePairing P0 P1 (a, b, b)) = 0 := by
  apply pureComponent_eq_zero; simp only [trianglePairing, star_mul, ← hsym, mul_assoc]

/-- In each of two reflected triangles, the pure part vanishes when two
successive vertices coincide. This expresses both values as mixed second
differences with the same increments, leaving exactly one third difference. -/
private theorem reflected_pairing {a u t : Lattice4} (hW : FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D)
    (448 * B ^ 2 * ρ) (fun x => pureComponent (trianglePairing P0 P1 x))) (hz : (0 : Lattice4) ∈ D) (hu : u ∈ D)
    (hv : u + t ∈ D) (ha : a ∈ D) (hx : a - u ∈ D) (hy : a - (u + t) ∈ D) : ‖pureComponent (trianglePairing P0 P1
    (0, u, u + t)) - pureComponent (trianglePairing P0 P1 (a, a - u, a - (u + t)))‖ ≤ 448 * B ^ 2 * ρ *
    (κ * supNorm u) * (κ * supNorm t) * tripleNorm κ ((a - u, a - u, a - (u + t)) - ((0, u, u) : PointTriple)) := by
  let x : PointTriple := (0, u, u)
  let y : PointTriple := (a - u, a - u, a - (u + t))
  let i : PointTriple := (u, 0, 0)
  let j : PointTriple := (0, 0, t)
  have yc : a - (u + t) + t = a - u := by rw [← sub_sub, sub_add_cancel]
  have h := ((hW.diff i).diff j).norm_sub_of_mem (x := x) (y := y) (by simp [x, i, j, Prod.mk_add_mk, hz, hu, hv])
    (by simp [y, i, j, Prod.mk_add_mk, yc, ha, hx, hy])
  simp only [x, y, i, j, Prod.mk_add_mk, add_zero, zero_add, yc, sub_add_cancel] at h
  simp only [pure_trianglePairing_fst_eq hsym, pure_trianglePairing_snd_eq hsym,
    sub_zero, zero_sub, neg_sub_neg, tripleNorm, supNorm_zero, Nat.cast_zero, zero_add, add_zero] at h
  exact h

end Triangles
-- Fan
def fanProduct (R : Lattice4 → Lattice4 → UnitQuaternion) : Lattice4 → List PathStep → UnitQuaternion
  | _, [] => 1
  | u, st :: r => (R 0 u * R u (u + stepDisplacement st) * R (u + stepDisplacement st) 0) *
      fanProduct R (u + stepDisplacement st) r
theorem fanProduct_eq {R : Lattice4 → Lattice4 → UnitQuaternion} (hinv : ∀ a b, R b a = (R a b)⁻¹)
    (u : Lattice4) (l : List PathStep) : R 0 u * pathProduct R u l * R (endpoint u l) 0 = fanProduct R u l := by
  induction l generalizing u with
  | nil => show R 0 u * 1 * R u 0 = 1; rw [mul_one, hinv 0 u, mul_inv_cancel]
  | cons st r ih =>
    simp only [fanProduct, pathProduct, endpoint, ← ih, hinv 0 (u + stepDisplacement st), mul_assoc,
      inv_mul_cancel_left]

/-- Reflection x ↦ a - x maps each edge of a contour to a reversed edge
of the contour with opposite offset. -/
private theorem bondContour_reverse (L : ℕ) (h : Lattice4) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (bondContour L h π i).reverse = bondContour L (-h) π i := by
  let flip : PathStep → PathStep := fun st => (st.1, !st.2)
  have he : ∀ v : Lattice4, axisPath (-v) π = (axisPath v π).map flip := fun v => by
    unfold axisPath; rw [List.map_flatMap]
    congr 1; funext k; simp only [Pi.neg_apply, Int.natAbs_neg, List.map_replicate, flip]
    rcases lt_trichotomy (v (π k)) 0 with hn | hn | hn
    · simp [hn.le, not_le.mpr hn]
    · simp [hn]
    · simp [hn.le, not_le.mpr hn]
  have hr (v : Lattice4) : reversePath (axisPath v π) = (axisPath (-v) π).reverse := by
    rw [he, ← List.map_reverse]; rfl
  rw [bondContour, bondContour, hr, hr, neg_neg]; simp [List.append_assoc]

private theorem pathProduct_reflect (R : Lattice4 → Lattice4 → UnitQuaternion)
    (hinv : ∀ x y, R y x = (R x y)⁻¹) (a u : Lattice4) (l r : List PathStep) : pathProduct R (a - endpoint u l)
    (l.reverse ++ r) = (pathProduct (fun x y => R (a - x) (a - y)) u l)⁻¹ * pathProduct R (a - u) r := by
  induction l generalizing u r with
  | nil => simp [LatticePaths.endpoint, pathProduct]
  | cons st l ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, LatticePaths.endpoint]; rw [ih]
    simp only [pathProduct, show a - (u + stepDisplacement st) + stepDisplacement st = a - u by abel,
      mul_inv_rev, mul_assoc]
    rw [hinv (a - u) (a - (u + stepDisplacement st))]

private def Compared (g h : UnitQuaternion) (e d : ℝ) : Prop :=
  ‖(g : ℍ[ℝ]) - 1‖ ≤ e ∧ ‖(h : ℍ[ℝ]) - 1‖ ≤ e ∧ ‖pureComponent (g : ℍ[ℝ]) - pureComponent (h : ℍ[ℝ])‖ ≤ d

/-- Lift the pure-component comparison to the full group once per triangle.
The products then telescope isometrically. -/
private theorem Compared.dist {g h : UnitQuaternion} {e d : ℝ} (p : Compared g h e d) :
    ‖(g : ℍ[ℝ]) - h‖ ≤ e ^ 2 + d := by
  have a := pow_le_pow_left₀ (norm_nonneg _) p.1 2
  have b := pow_le_pow_left₀ (norm_nonneg _) p.2.1 2
  have t := norm_add_le (((g : ℍ[ℝ]) - h).re : ℍ[ℝ]) (pureComponent ((g : ℍ[ℝ]) - h))
  rw [re_add_pureComponent, Quaternion.norm_coe, Real.norm_eq_abs, Quaternion.re_sub, pureComponent_sub] at t
  refine t.trans (add_le_add (abs_le.mpr ?_) p.2.2)
  constructor <;> linarith only [a, b, norm_unitQuaternion_sub_one_sq g, norm_unitQuaternion_sub_one_sq h,
    sq_nonneg ‖(g : ℍ[ℝ]) - 1‖, sq_nonneg ‖(h : ℍ[ℝ]) - 1‖]

private theorem compare_fan {R S : Lattice4 → Lattice4 → UnitQuaternion} {good : Lattice4 → Prop} {e d : ℝ}
    (hstep : ∀ u st, good u → good (u + stepDisplacement st) →
      Compared (R 0 u * R u (u + stepDisplacement st) * R (u + stepDisplacement st) 0)
        (S 0 u * S u (u + stepDisplacement st) * S (u + stepDisplacement st) 0) e d)
    {u : Lattice4} {l : List PathStep} (h : AllAlong good u l) :
    let x := fanProduct R u l; let y := fanProduct S u l
    ‖(x : ℍ[ℝ]) - 1‖ ≤ l.length * e ∧ ‖(y : ℍ[ℝ]) - 1‖ ≤ l.length * e ∧ ‖(x : ℍ[ℝ]) - y‖ ≤ l.length * (e ^ 2 + d) := by
  induction l generalizing u with
  | nil => simp [fanProduct]
  | cons st r ih =>
    have p := hstep u st h.1 (allAlong_head h.2); obtain ⟨hr, hs, hd⟩ := ih h.2
    simp only [fanProduct, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ⟨(norm_coe_mul_sub_one_le _ _).trans ((add_le_add p.1 hr).trans_eq (add_comm _ _)),
      (norm_coe_mul_sub_one_le _ _).trans ((add_le_add p.2.1 hs).trans_eq (add_comm _ _)),
      (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans ((add_le_add p.dist hd).trans_eq (add_comm _ _))⟩

section Main
variable {κ ρ B : ℝ} {D : Set Lattice4} {P0 : Lattice4 × Lattice4 → ℝ} {P1 : Lattice4 × Lattice4 → ℍ[ℝ]}
theorem re_sub_norm_sub_le_re (a b : ℍ[ℝ]) : a.re - ‖a - b‖ ≤ b.re := by
  rw [sub_le_comm]; exact quaternion_re_le_norm (a - b)
variable (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h0 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) B P0)
  (h1 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) ρ P1)
  (hsym : ∀ a b, pairingValue P0 P1 b a = star (pairingValue P0 P1 a b))
  (hlow : ∀ a ∈ D, 1 ≤ (pairingValue P0 P1 a a).re)
include hsym h1 in
theorem norm_pure_pairingValue_le {a b : Lattice4} (ha : a ∈ D) (hb : b ∈ D) :
    ‖pureComponent (pairingValue P0 P1 a b)‖ ≤ ρ * (κ * supNorm (b - a)) := by
  have h3 := pureComponent_eq_zero (star_pairingValue_self hsym a)
  simp only [pairingValue, pureComponent_add, pureComponent_coe, zero_add] at h3 ⊢
  rw [← sub_zero (pureComponent _), ← h3, ← pureComponent_sub]; refine (norm_pureComponent_le _).trans ?_
  simpa [scaledPairNorm, supNorm_zero] using h1.norm_sub_of_mem (x := (a, a)) (y := (a, b)) ⟨ha, ha⟩ ⟨ha, hb⟩
include hκ hB hρ1 h0 h1 hlow in
theorem half_le_re_pairingValue {a b : Lattice4} (ha : a ∈ D) (hb : b ∈ D)
    (hd : 2 * B * (κ * supNorm (b - a)) ≤ 1 / 2) : 1 / 2 ≤ (pairingValue P0 P1 a b).re := by
  have h2 := re_sub_norm_sub_le_re (pairingValue P0 P1 a a) (pairingValue P0 P1 a b)
  have h3 := (finiteDiffBound_pairingValue hκ hB hρ1 h0 h1).norm_sub_of_mem
    (x := (a, a)) (y := (a, b)) ⟨ha, ha⟩ ⟨ha, hb⟩
  simp [scaledPairNorm, supNorm_zero] at h3
  rw [norm_sub_rev] at h2; linarith [hlow a ha]
theorem ne_zero_of_half_le_re {q : ℍ[ℝ]} (h : 1 / 2 ≤ q.re) : q ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
include hsym hlow in
theorem one_le_re_trianglePairing_diag {y : Lattice4} (hy : y ∈ D) : 1 ≤ (trianglePairing P0 P1 (y, y, y)).re := by
  simp only [trianglePairing]
  rw [eq_coe_re_of_star_eq (star_pairingValue_self hsym y), ← Quaternion.coe_mul,
    ← Quaternion.coe_mul, Quaternion.re_coe]
  simpa only [pow_succ, pow_zero, one_mul] using one_le_pow₀ (hlow y hy) (n := 3)
include hκ hB hρ1 h0 h1 hsym hlow in
theorem re_trianglePairing_lower {y x x' : Lattice4} (hy : y ∈ D) (hx : x ∈ D) (hx' : x' ∈ D) :
    1 - 512 * B ^ 3 * (κ * ((supNorm (x - y) : ℝ) + supNorm (x' - y))) ≤ (trianglePairing P0 P1 (y, x, x')).re := by
  have h2 := re_sub_norm_sub_le_re (trianglePairing P0 P1 (y, y, y)) (trianglePairing P0 P1 (y, x, x'))
  have h3 := (finiteDiffBound_trianglePairing hκ hB hρ1 h0 h1).norm_sub_of_mem
    (x := (y, y, y)) (y := (y, x, x')) ⟨hy, hy, hy⟩ ⟨hy, hx, hx'⟩
  simp [tripleNorm, supNorm_zero] at h3
  rw [norm_sub_rev] at h2; linarith [one_le_re_trianglePairing_diag hsym hlow hy]
include hκ hB hρ0 hρ1 h0 h1 hsym in
theorem norm_pure_trianglePairing_le {y x t : Lattice4} (hy : y ∈ D) (hx : x ∈ D) (hxt : x + t ∈ D) : ‖pureComponent
    (trianglePairing P0 P1 (y, x, x + t))‖ ≤ 448 * B ^ 2 * ρ * (κ * supNorm (x - y)) * (κ * supNorm t) := by
  have hW := finiteDiffBound_pure_trianglePairing hκ hB hρ0 hρ1 h0 h1
  have h := hW.norm_second_diff_le (x := (y, y, x)) (a := ((0 : Lattice4), x - y, (0 : Lattice4)))
    (b := ((0 : Lattice4), (0 : Lattice4), t))
    ⟨hy, hy, hx⟩ (by simp [hx, hy]) (by simp [hy, hxt]) (by simp [hx, hy, hxt])
  simpa only [Prod.mk_add_mk, zero_add, add_zero, add_sub_cancel, tripleNorm, supNorm_zero, Nat.cast_zero,
    pure_trianglePairing_fst_eq hsym, pure_trianglePairing_snd_eq hsym, sub_zero] using h
theorem polarUnit_trianglePairing {y x x' : Lattice4} (h : 1 / 2 ≤ (trianglePairing P0 P1 (y, x, x')).re) :
    polarUnit (pairingValue P0 P1 y x) * polarUnit (pairingValue P0 P1 x x') * polarUnit (pairingValue P0 P1 x' y) =
      polarUnit (trianglePairing P0 P1 (y, x, x')) := by
  have h₀ := ne_zero_of_half_le_re h; unfold trianglePairing at h₀ ⊢
  rw [polarUnit_mul (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀),
    polarUnit_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h₀)) (right_ne_zero_of_mul (left_ne_zero_of_mul h₀))]
-- Estimates
include hsym in
theorem polarUnit_pairingValue_swap (a b : Lattice4) :
    polarUnit (pairingValue P0 P1 b a) = (polarUnit (pairingValue P0 P1 a b))⁻¹ := by rw [hsym a b, polarUnit_star]
include hsym hlow in
theorem polarUnit_pairingValue_self {a : Lattice4} (ha : a ∈ D) : polarUnit (pairingValue P0 P1 a a) = 1 := by
  have hr := eq_coe_re_of_star_eq (star_pairingValue_self hsym a); have hl := hlow a ha
  exact hr.symm ▸ polarUnit_coe (by linarith)

private theorem normalized_difference {q r : ℍ[ℝ]} (hq : 2 / 3 ≤ q.re) (hr : 2 / 3 ≤ r.re) :
    ‖pureComponent ((polarUnit q : UnitQuaternion) : ℍ[ℝ]) - pureComponent ((polarUnit r : UnitQuaternion) : ℍ[ℝ])‖ ≤
      3 / 2 * ‖pureComponent q - pureComponent r‖ + 9 / 4 * ‖r - q‖ * ‖pureComponent q‖ := by
  have lower (w : ℍ[ℝ]) (h : 2 / 3 ≤ w.re) : w ≠ 0 ∧ ‖w‖⁻¹ ≤ 3 / 2 := by
    have hh := h.trans (quaternion_re_le_norm w); have hw : 0 < ‖w‖ := by linarith
    exact ⟨norm_pos_iff.mp hw, (inv_le_comm₀ hw (by norm_num)).mpr (by norm_num; linarith)⟩
  obtain ⟨hq0, hqi⟩ := lower q hq
  obtain ⟨hr0, hri⟩ := lower r hr
  have hinv : |‖q‖⁻¹ - ‖r‖⁻¹| ≤ 9 / 4 * ‖r - q‖ := by
    rw [inv_sub_inv' (norm_ne_zero_iff.mpr hq0) (norm_ne_zero_iff.mpr hr0), mul_right_comm,
      abs_mul, abs_of_nonneg (show 0 ≤ ‖q‖⁻¹ * ‖r‖⁻¹ by positivity)]
    exact mul_le_mul ((mul_le_mul hqi hri (by positivity) (by norm_num)).trans (by norm_num))
      (abs_norm_sub_norm_le r q) (abs_nonneg _) (by norm_num)
  rw [pureComponent_polarUnit hq0, pureComponent_polarUnit hr0]
  have a := norm_add_le (‖r‖⁻¹ • (pureComponent q - pureComponent r)) ((‖q‖⁻¹ - ‖r‖⁻¹) • pureComponent q)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
    smul_sub, sub_smul, add_comm (_ - _) (_ - _), sub_add_sub_cancel] at a
  exact a.trans (add_le_add (mul_le_mul_of_nonneg_right hri (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)))

private theorem in_hull {L : ℕ} (hL : 3 ≤ L) (i : Fin 4) : (0 : Lattice4) ∈ twoBlockHull L i := fun μ => by
  simp only [Pi.zero_apply]
  split_ifs <;> omega

private theorem reflect_hull {L : ℕ} {i : Fin 4} {x : Lattice4} (h : x ∈ twoBlockHull L i) :
    (L : ℤ) • basisVector i - x ∈ twoBlockHull L i := fun μ => by
  have hx := h μ
  by_cases e : μ = i
  · subst μ; simp [basisVector] at hx ⊢; omega
  · simp [basisVector, e] at hx ⊢; omega

private theorem hull_width {L : ℕ} {i : Fin 4} {x y : Lattice4} (hx : x ∈ twoBlockHull L i)
    (hy : y ∈ twoBlockHull L i) : (supNorm (y - x) : ℝ) ≤ 2 * L := by
  suffices supNorm (y - x) ≤ 2 * L by exact_mod_cast this
  rw [LatticePaths.supNorm_le_iff]; intro μ; have a := hx μ
  have b := hy μ; simp only [Pi.sub_apply]
  split_ifs at a b <;> omega

private theorem triple_width {L : ℕ} {i : Fin 4} {x y : PointTriple}
    (hx : x ∈ twoBlockHull L i ×ˢ twoBlockHull L i ×ˢ twoBlockHull L i) (hy : y ∈
    twoBlockHull L i ×ˢ twoBlockHull L i ×ˢ twoBlockHull L i) (hk : 0 ≤ κ) : tripleNorm κ (y - x) ≤ κ * (6 * L) := by
  refine mul_le_mul_of_nonneg_left ?_ hk
  exact (add_le_add (add_le_add (hull_width hx.1 hy.1) (hull_width hx.2.1 hy.2.1))
    (hull_width hx.2.2 hy.2.2)).trans (by ring_nf; exact le_rfl)

private def triangle (R : Lattice4 → Lattice4 → UnitQuaternion) (x y z : Lattice4) := R x y * R y z * R z x

include hκ hB hρ1 h0 h1 hlow in
private theorem pairing_lower {L : ℕ} {i : Fin 4} (hr : 512 * B ^ 3 * (κ * (3 * L)) ≤ 1 / 8)
    (hD : ∀ x ∈ twoBlockHull L i, x ∈ D) {x y : Lattice4} (hx : x ∈ twoBlockHull L i) (hy : y ∈ twoBlockHull L i) :
    1 / 2 ≤ (pairingValue P0 P1 x y).re := by
  refine half_le_re_pairingValue hκ hB hρ1 h0 h1 hlow (hD _ hx) (hD _ hy) ?_
  have hBB : B ≤ B ^ 3 := by nlinarith [sq_nonneg B, mul_self_nonneg (B - 1)]
  refine (mul_le_mul (show 2 * B ≤ 512 * B ^ 3 by linarith)
    (mul_le_mul_of_nonneg_left (show (supNorm (y - x) : ℝ) ≤ 3 * L by linarith [hull_width hx hy]) hκ)
    (by positivity) (by positivity)).trans (by linarith)

include hκ hB hρ0 hρ1 h0 h1 hsym hlow in
private theorem fan_step {L : ℕ} {i : Fin 4} (hr : 512 * B ^ 3 * (κ * (3 * L)) ≤ 1 / 8)
    (hD : ∀ x ∈ twoBlockHull L i, x ∈ D) {x y z : Lattice4}
    (hx : x ∈ twoBlockHull L i) (hy : y ∈ twoBlockHull L i) (hz : z ∈ twoBlockHull L i) (hs : supNorm (z - y) = 1) :
    let q := trianglePairing P0 P1 (x,y,z)
    let T := triangle (fun a b => polarUnit (pairingValue P0 P1 a b)) x y z
    T = polarUnit q ∧ 2 / 3 ≤ q.re ∧ ‖pureComponent q‖ ≤ 2 * (448 * B ^ 2) * ρ * κ ^ 2 * L ∧
      ‖(T : ℍ[ℝ]) - 1‖ ≤ 8 * (448 * B ^ 2) * ρ * κ ^ 2 * L := by
  intro q T
  have hrq : 2 / 3 ≤ q.re := by
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (hull_width hx hy) (hull_width hx hz)) hκ) (by positivity : 0 ≤ 512 * B ^ 3)
    exact le_trans (by linarith only [hu, hr]) (re_trianglePairing_lower hκ hB hρ1 h0 h1 hsym hlow
      (hD _ hx) (hD _ hy) (hD _ hz))
  have he : T = polarUnit q := polarUnit_trianglePairing (P0 := P0) (P1 := P1) (show 1 / 2 ≤ q.re by linarith)
  have hp := norm_pure_trianglePairing_le hκ hB hρ0 hρ1 h0 h1 hsym (hD _ hx) (hD _ hy)
    (t := z - y) (by simpa using hD _ hz)
  rw [show y + (z - y) = z by abel, hs, Nat.cast_one, mul_one] at hp
  have hq : ‖pureComponent q‖ ≤ 2 * (448 * B ^ 2) * ρ * κ ^ 2 * L :=
    hp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hull_width hx hy) hκ) (by positivity)) hκ).trans (le_of_eq (by ring)))
  refine ⟨he, hrq, hq, ?_⟩; rw [he]
  exact (ReferenceBounds.norm_polarUnit_sub_one_le_of_half_le_re (by linarith : 1 / 2 ≤ q.re)).trans (by linarith)

include hκ hB hρ0 hρ1 h0 h1 hsym hlow in
private theorem compare_step {L : ℕ} {i : Fin 4} (hL : 3 ≤ L) (hr : 512 * B ^ 3 * (κ * (3 * L)) ≤ 1 / 8)
    (hD : ∀ x ∈ twoBlockHull L i, x ∈ D) (u : Lattice4) (st : PathStep)
    (hu : u ∈ twoBlockHull L i) (hv : u + stepDisplacement st ∈ twoBlockHull L i) :
    let R := fun x y => polarUnit (pairingValue P0 P1 x y)
    let a := (L : ℤ) • basisVector i
    let v := u + stepDisplacement st; let M := 448 * B ^ 2
    Compared (triangle R 0 u v) (triangle R a (a - u) (a - v)) (8 * M * ρ * κ ^ 2 * L)
      ((18 * M + 27 * M * (512 * B ^ 3)) * ρ * κ ^ 3 * (L : ℝ) ^ 2) := by
  intro R a v M
  have hz := in_hull hL i; have ha : a ∈ twoBlockHull L i := by simpa only [sub_zero] using reflect_hull hz
  have hx := reflect_hull hu; have hy := reflect_hull hv
  have ht := LatticePaths.supNorm_stepDisplacement st
  have hstep {x y z : Lattice4} (h : x ∈ twoBlockHull L i) (h' : y ∈ twoBlockHull L i)
      (h'' : z ∈ twoBlockHull L i) := fan_step hκ hB hρ0 hρ1 h0 h1 hsym hlow hr hD h h' h''
  obtain ⟨e, hq, hp, hb⟩ := hstep hz hu hv (by simpa using ht)
  obtain ⟨e', hr', -, hb'⟩ := hstep ha hx hy (by
    rw [show (L : ℤ) • basisVector i - (u + stepDisplacement st) - ((L : ℤ) • basisVector i - u) =
      -stepDisplacement st by abel, LatticePaths.supNorm_neg, ht])
  refine ⟨hb, hb', ?_⟩; rw [e, e']
  refine (normalized_difference hq hr').trans ?_
  have hd := (finiteDiffBound_trianglePairing hκ hB hρ1 h0 h1).norm_sub_of_mem (x := (0,u,v)) (y := (a,a-u,a-v))
    ⟨hD _ hz, hD _ hu, hD _ hv⟩ ⟨hD _ ha, hD _ hx, hD _ hy⟩
  have hD₁ := hd.trans (mul_le_mul_of_nonneg_left
    (triple_width (x := (0,u,v)) (y := (a,a-u,a-v)) ⟨hz, hu, hv⟩ ⟨ha, hx, hy⟩ hκ) (by positivity))
  have hW := finiteDiffBound_pure_trianglePairing hκ hB hρ0 hρ1 h0 h1
  have hd' := reflected_pairing hsym hW (hD _ hz) (hD _ hu) (hD _ hv) (hD _ ha) (hD _ hx) (hD _ hy)
  rw [ht, Nat.cast_one, mul_one] at hd'
  have hu' : (supNorm u : ℝ) ≤ 2 * L := by simpa only [sub_zero] using hull_width hz hu
  have hD₂ := hd'.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hκ) (by positivity)) hκ)
    (triple_width (x := (0,u,u)) (y := (a-u,a-u,a-v)) ⟨hz, hu, hu⟩ ⟨hx, hx, hy⟩ hκ)
    (tripleNorm_nonneg hκ _) (by positivity))
  exact (add_le_add (mul_le_mul_of_nonneg_left hD₂ (by norm_num : (0:ℝ) ≤ 3 / 2))
    (mul_le_mul (mul_le_mul_of_nonneg_left hD₁ (by norm_num : (0:ℝ) ≤ 9 / 4)) hp (norm_nonneg _)
      (by positivity))).trans (le_of_eq (by unfold M; ring))

end Main
section Assembly
variable {κ ρ B : ℝ} {D : Set Lattice4} {P0 : Lattice4 × Lattice4 → ℝ} {P1 : Lattice4 × Lattice4 → ℍ[ℝ]}

private theorem reflected_fan (R : Lattice4 → Lattice4 → UnitQuaternion)
    (hinv : ∀ x y, R y x = (R x y)⁻¹) {a : Lattice4} (ha : R a a = 1)
    {L : ℕ} {h : Lattice4} {π : Equiv.Perm (Fin 4)} {i : Fin 4}
    (he : a = (L : ℤ) • basisVector i) (hend : endpoint 0 (bondContour L h π i) = a) :
    let W := fanProduct (fun x y => R (a - x) (a - y)) 0 (bondContour L h π i)
    closedBlockContour R L (-h) π i = (R a 0)⁻¹ * W⁻¹ * R a 0 := by
  intro W; let S := fun x y => R (a - x) (a - y)
  have e := fanProduct_eq (R := S) (fun x y => hinv _ _) 0 (bondContour L h π i)
  rw [hend, show S 0 0 = 1 by simpa [S] using ha, one_mul,
    show S a 0 = (R a 0)⁻¹ by simpa [S] using hinv a 0] at e
  have hp := pathProduct_reflect R hinv a 0 (bondContour L h π i) []
  rw [hend, sub_self, List.append_nil, bondContour_reverse, pathProduct, mul_one] at hp
  change pathProduct R 0 _ * R _ _ = (R a 0)⁻¹ * (fanProduct S 0 _)⁻¹ * R a 0; rw [hp, ← he, ← e]
  change (pathProduct S 0 _)⁻¹ * R a 0 = _; group

private theorem pair_bound {g x y : UnitQuaternion} {e d : ℝ}
    (h : ‖(x : ℍ[ℝ]) - 1‖ ≤ e ∧ ‖(y : ℍ[ℝ]) - 1‖ ≤ e ∧ ‖(x : ℍ[ℝ]) - y‖ ≤ d) : ‖pureComponent (x : ℍ[ℝ]) +
    pureComponent ((g⁻¹ * y⁻¹ * g : UnitQuaternion) : ℍ[ℝ])‖ ≤ d + 2 * ‖(g : ℍ[ℝ]) - 1‖ * e := by
  have hcon := BlockLines.norm_adjointAction_sub_le g⁻¹ (pureComponent (y : ℍ[ℝ]))
  rw [norm_coe_inv_sub_one] at hcon
  have hsub := hcon.trans (mul_le_mul_of_nonneg_left
    ((BlockLines.norm_pureComponent_coe_le y).trans h.2.1) (by positivity))
  rw [show ((g⁻¹ * y⁻¹ * g : UnitQuaternion) : ℍ[ℝ]) =
    adjointAction g⁻¹ ((y⁻¹ : UnitQuaternion) : ℍ[ℝ]) by rw [adjointAction, inv_inv]; rfl,
    BlockLines.pureComponent_adjointAction, coe_unitQuaternion_inv, pureComponent_star,
    show adjointAction g⁻¹ (-pureComponent (y : ℍ[ℝ])) =
      -adjointAction g⁻¹ (pureComponent (y : ℍ[ℝ])) by simp [adjointAction], ← sub_eq_add_neg]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pureComponent (y : ℍ[ℝ])) _).trans
    (add_le_add (by rw [← pureComponent_sub]; exact (norm_pureComponent_le _).trans h.2.2)
      (by rwa [norm_sub_rev]))

private theorem norm_mean_of_reflection {L : ℕ} (hL : Odd L) (f : Lattice4 → Equiv.Perm (Fin 4) → ℍ[ℝ]) {b : ℝ}
    (h : ∀ u ∈ centredCube L, ∀ π, ‖f u π + f (-u) π‖ ≤ 2 * b) : ‖NearBlockMean.cubePermMean L f‖ ≤ b := by
  have e : NearBlockMean.cubePermMean L (fun u π => -f (-u) π) = -NearBlockMean.cubePermMean L f := by
    simp only [NearBlockMean.cubePermMean, Finset.sum_neg_distrib, smul_neg]
    rw [sum_centredCube_congr_neg L (f := fun x => ∑ π, f (-x) π) (g := fun x => ∑ π, f x π) (fun _ _ => rfl)]
  have hm := NearBlockMean.norm_mean_sub_le hL (r := 2 * b) f (fun u π => -f (-u) π)
    (fun u hu π => by simpa using h u hu π)
  rw [e, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm
  linarith

theorem closedBlockContour_estimates (hκ : 0 ≤ κ) (hB : 1 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h0 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) B P0) (h1 : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) ρ P1)
    (hsym : ∀ a b, pairingValue P0 P1 b a = star (pairingValue P0 P1 a b))
    (hlow : ∀ a ∈ D, 1 ≤ (pairingValue P0 P1 a a).re) (L : ℕ) (i : Fin 4) (hodd : Odd L) (hL3 : 3 ≤ L)
    (hr : κ * (3 * L) ≤ 1 / (4096 * B ^ 3)) (hD : ∀ x ∈ twoBlockHull L i, x ∈ D) :
    (∀ h ∈ centredCube L, ∀ π : Equiv.Perm (Fin 4),
      ‖((closedBlockContour (fun a b => polarUnit (pairingValue P0 P1 a b)) L h π i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
        40 * (448 * B ^ 2) * ρ * (κ * L) ^ 2) ∧
    ‖(1 / (24 * (L : ℝ) ^ 4)) • ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4),
      pureComponent ((closedBlockContour (fun a b => polarUnit (pairingValue P0 P1 a b)) L h π i :
        UnitQuaternion) : ℍ[ℝ])‖ ≤
        (5 * (16 * (448 * B ^ 2) * (512 * B ^ 3) + 136 * (448 * B ^ 2)) + 320 * (448 * B ^ 2) ^ 2) * ρ *
          (κ * L) ^ 3 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : 1 ≤ L := by omega
  set M : ℝ := 448 * B ^ 2 with hM
  set Mq : ℝ := 512 * B ^ 3 with hMq
  set e : ℝ := 8 * M * ρ * κ ^ 2 * L with he

  set d : ℝ := (18 * M + 27 * M * Mq) * ρ * κ ^ 3 * (L : ℝ) ^ 2 with hd
  set R := fun x y => polarUnit (pairingValue P0 P1 x y)
  set a := (L : ℤ) • basisVector i
  let S := fun x y => R (a - x) (a - y)
  have hz := in_hull hL3 i
  have ha : a ∈ twoBlockHull L i := by simpa only [sub_zero] using reflect_hull hz
  have hr' : 512 * B ^ 3 * (κ * (3 * L)) ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 512 * B ^ 3)).trans ?_
    field_simp; norm_num
  have hg : ‖(R a 0 : ℍ[ℝ]) - 1‖ ≤ 8 * ρ * (κ * L) := by
    have hp := pairing_lower hκ hB hρ1 h0 h1 hlow hr' hD ha hz
    refine (ReferenceBounds.norm_polarUnit_sub_one_le_of_half_le_re hp).trans ?_
    have h := (norm_pure_pairingValue_le h1 hsym (hD _ ha) (hD _ hz)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hull_width ha hz) hκ) hρ0)
    linarith only [h]
  have hκL1 : ρ * (κ * L) ≤ 1 := by
    have hb : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ hB
    have hq : 1 / (4096 * B ^ 3) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (mul_le_of_le_one_left (by positivity) hρ1).trans (by linarith [hr.trans hq])
  have hpair (h) (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) :
      ‖(closedBlockContour R L h π i : ℍ[ℝ]) - 1‖ ≤ 40 * M * ρ * (κ * L) ^ 2 ∧
      ‖pureComponent (closedBlockContour R L h π i : ℍ[ℝ]) + pureComponent (closedBlockContour R L (-h) π i : ℍ[ℝ])‖ ≤
        2 * ((5 * (16 * M * Mq + 136 * M) + 320 * M ^ 2) * ρ * (κ * L) ^ 3) := by
    obtain ⟨hpath, hend⟩ := bondContour_spec π i hL1 hh
    have hc := compare_fan (R := R) (S := S) (e := e) (d := d) (good := fun v => v ∈ twoBlockHull L i)
      (fun u st hu hv => by
        simp only [S, sub_zero]
        exact compare_step hκ hB hρ0 hρ1 h0 h1 hsym hlow hL3 hr' hD u st hu hv)
      hpath
    have hfan := fanProduct_eq (R := R) (fun x y => polarUnit_pairingValue_swap hsym x y) 0 (bondContour L h π i)
    rw [show R 0 0 = 1 from polarUnit_pairingValue_self hsym hlow (hD _ hz), one_mul, hend] at hfan
    rw [← hfan] at hc
    have hlen : ((bondContour L h π i).length : ℝ) ≤ 5 * L := by exact_mod_cast length_bondContour_le π i hL1 hh
    have hsmall := (mul_le_mul_of_nonneg_right hlen (show 0 ≤ e by positivity)).trans
      (show 5 * L * e ≤ 40 * M * ρ * (κ * L) ^ 2 by rw [he]; exact le_of_eq (by ring))
    refine ⟨hc.1.trans hsmall, ?_⟩
    rw [reflected_fan R (polarUnit_pairingValue_swap hsym)
      (polarUnit_pairingValue_self hsym hlow (hD _ ha)) rfl hend]
    have hb := pair_bound (g := R a 0) hc
    have hsq : (5 : ℝ) * L * e ^ 2 ≤ 320 * M ^ 2 * ρ * (κ * L) ^ 3 := by
      rw [he]
      have hκρ : ρ * κ ≤ 1 := (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hκ (by exact_mod_cast hL1)) hρ0).trans hκL1
      exact le_trans (le_of_eq (by ring))
        (mul_le_of_le_one_right (by positivity : 0 ≤ 320 * M ^ 2 * ρ * (κ * L) ^ 3) hκρ)
    refine hb.trans ((add_le_add ((mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ e ^ 2 + d)).trans
        ((mul_add _ _ _).le.trans (add_le_add hsq le_rfl)))
      (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)) hsmall
        (by positivity) (by positivity))).trans ?_)
    rw [hd]
    have hρ := mul_le_of_le_one_right (by positivity : 0 ≤ 640 * M * ρ * (κ * L) ^ 3) hρ1
    linarith only [hρ, show 0 ≤ (630 * M + 25 * M * Mq + 320 * M ^ 2) * ρ * (κ * L) ^ 3 by positivity]
  exact ⟨fun h hh π => (hpair h hh π).1, norm_mean_of_reflection hodd
    (fun h π => pureComponent (closedBlockContour R L h π i : ℍ[ℝ])) (fun h hh π => (hpair h hh π).2)⟩

end Assembly
theorem nearlyFlatPairing_holds : nearlyFlatPairingStatement := fun B hB => by
  have hB3 : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ hB; have hB2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
  set M : ℝ := 448 * B ^ 2 with hM; set Mq : ℝ := 512 * B ^ 3 with hMq
  set r : ℝ := 1 / (4096 * B ^ 3) with hrdef; have hr0 : 0 < r := by positivity
  have hMqpos : 0 < Mq := by positivity
  refine ⟨4 * M + 40 * M + (5 * (16 * M * Mq + 136 * M) + 320 * M ^ 2), r, by positivity, hr0, ?_⟩
  set C : ℝ := 4 * M + 40 * M + (5 * (16 * M * Mq + 136 * M) + 320 * M ^ 2) with hC
  intro κ ρ D P0 P1 hκ hρ0 hρ1 h0 h1 hsym hlow
  have hMr : Mq * r = 1 / 8 := by
    rw [hMq, hrdef]; field_simp; norm_num
  have hBr : 2 * B * (2 * r) ≤ 1 / 2 := by
    have h1' : B ≤ B ^ 3 := by nlinarith [sq_nonneg B, mul_self_nonneg (B - 1)]
    have : 4 * B * r ≤ Mq * r := mul_le_mul_of_nonneg_right (by rw [hMq]; linarith) hr0.le
    linarith
  have hrest : 0 ≤ 5 * (16 * M * Mq + 136 * M) + 320 * M ^ 2 := by positivity
  have h40 : 40 * M ≤ C := by rw [hC]; linarith
  have h4M : 4 * M ≤ C := by linarith
  have h4 : 4 ≤ C := by rw [hM] at h4M; linarith
  refine ⟨fun a ha b hb hd => ?_, fun y hy x hx t hxt hd ht => ?_, fun L i hodd hL3 hrL hD => ?_⟩
  · have hre := half_le_re_pairingValue hκ hB hρ1 h0 h1 hlow ha hb (by
      have : 2 * B * (κ * supNorm (b - a)) ≤ 2 * B * r := mul_le_mul_of_nonneg_left hd (by linarith)
      linarith)
    refine ⟨hre, ne_zero_of_half_le_re hre, (ReferenceBounds.norm_polarUnit_sub_one_le_of_half_le_re hre).trans ?_⟩
    have hp := norm_pure_pairingValue_le h1 hsym ha hb
    calc 4 * ‖pureComponent (pairingValue P0 P1 a b)‖ ≤ 4 * (ρ * (κ * supNorm (b - a))) :=
            mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ C * (ρ * (κ * supNorm (b - a))) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  · have hqre : 1 / 2 ≤ (trianglePairing P0 P1 (y, x, x + t)).re := by
      have hsum : (supNorm (x + t - y) : ℝ) ≤ supNorm (x - y) + supNorm t := by
        rw [add_sub_right_comm]; exact_mod_cast LatticePaths.supNorm_add_le _ _
      have ha : κ * ((supNorm (x - y) : ℝ) + supNorm (x + t - y)) ≤ 3 * r := by
        linarith only [hd, ht, mul_le_mul_of_nonneg_left hsum hκ]
      refine le_trans ?_ (re_trianglePairing_lower hκ hB hρ1 h0 h1 hsym hlow hy hx hxt)
      rw [← hMq]; linarith only [mul_le_mul_of_nonneg_left ha hMqpos.le, hMr]
    rw [polarUnit_trianglePairing hqre]
    refine (ReferenceBounds.norm_polarUnit_sub_one_le_of_half_le_re hqre).trans ?_
    have hW := norm_pure_trianglePairing_le hκ hB hρ0 hρ1 h0 h1 hsym hy hx hxt
    calc 4 * ‖pureComponent (trianglePairing P0 P1 (y, x, x + t))‖
        ≤ 4 * (M * ρ * (κ * supNorm (x - y)) * (κ * supNorm t)) := mul_le_mul_of_nonneg_left hW (by norm_num)
      _ = (4 * M) * ρ * (κ * supNorm (x - y)) * (κ * supNorm t) := by ring
      _ ≤ C * ρ * (κ * supNorm (x - y)) * (κ * supNorm t) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4M hρ0) (by positivity)) (by positivity)
  · obtain ⟨c1, c2⟩ := closedBlockContour_estimates hκ hB hρ0 hρ1 h0 h1 hsym hlow L i hodd hL3 hrL hD
    refine ⟨fun h hh π => (c1 h hh π).trans ?_, c2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h40 hρ0) (by positivity)
    · have hrest' : 5 * (16 * M * Mq + 136 * M) + 320 * M ^ 2 ≤ C := by rw [hC]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrest' hρ0) (by positivity)
end YangMills.Construction.FlatPairing
end
