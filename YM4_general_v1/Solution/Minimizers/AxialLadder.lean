import Solution.Minimizers.Defects.AShellIsFilled  set_option autoImplicit false
noncomputable section  open scoped Quaternion  open MeasureTheory  namespace YangMills.Construction.TorusFields  open YangMills.Construction.BlockAverages
instance : MeasurableSpace UnitQuaternion := borel UnitQuaternion
instance : BorelSpace UnitQuaternion := ⟨rfl⟩
def haarUnit : Measure UnitQuaternion := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure haarUnit := ⟨Measure.haarMeasure_self⟩
instance : haarUnit.IsHaarMeasure := by unfold haarUnit; infer_instance
abbrev TorusSite (n : ℕ) : Type := Fin 4 → ZMod n
abbrev TorusField (n : ℕ) : Type := TorusSite n → Fin 4 → UnitQuaternion
abbrev TorusBond (n : ℕ) : Type := TorusSite n × Fin 4
variable {n : ℕ}
def unitStep (n : ℕ) (i : Fin 4) : TorusSite n := Pi.single i 1
def trivialField (n : ℕ) : TorusField n := fun _ _ => 1
def supDist (x y : TorusSite n) : ℕ := Finset.univ.sup fun i => ((x i - y i).valMinAbs).natAbs
def siteOfInt (z : Fin 4 → ℤ) : TorusSite n := fun i => (z i : ZMod n)
def holonomy (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : UnitQuaternion := W x μ * W (x + unitStep n μ) ν * (W (x + unitStep n ν) μ)⁻¹ * (W x ν)⁻¹
def curvature (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : ℝ := ‖((holonomy W x μ ν : UnitQuaternion) : ℍ[ℝ]) - 1‖
def plaquetteVertices (x : TorusSite n) (μ ν : Fin 4) : List (TorusSite n) := [x, x + unitStep n μ, x + unitStep n ν, x + unitStep n μ + unitStep n ν]
def IsCold (s : ℝ) (W : TorusField n) : Prop := ∀ x μ ν, μ < ν → curvature W x μ ν < s
theorem isCold_trivialField_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : IsCold s (trivialField n) := fun x μ ν _ => by simpa [curvature, holonomy, trivialField] using hs
def gaugeTransform (g : TorusSite n → UnitQuaternion) (W : TorusField n) : TorusField n := fun x i => g x * W x i * (g (x + unitStep n i))⁻¹
def translate (u : TorusSite n) (W : TorusField n) : TorusField n := fun x i => W (x + u) i
structure TorusIsometry where
  axisPerm : Equiv.Perm (Fin 4)
  axisSign : Fin 4 → ℤ
  offset : Fin 4 → ℤ
  axisSign_unit : ∀ i, axisSign i = 1 ∨ axisSign i = -1
def TorusIsometry.mapSite (g : TorusIsometry) (x : TorusSite n) : TorusSite n := fun i => (g.axisSign i : ZMod n) * x (g.axisPerm i) + (g.offset i : ZMod n)
private theorem TorusIsometry.axisSign_sq_zmod (g : TorusIsometry) (i : Fin 4) : (g.axisSign i : ZMod n) * (g.axisSign i : ZMod n) = 1 := by rcases g.axisSign_unit i with h | h <;> simp [h]
def TorusIsometry.siteEquiv (g : TorusIsometry) : TorusSite n ≃ TorusSite n where
  toFun := g.mapSite
  invFun y k := (g.axisSign (g.axisPerm.symm k) : ZMod n) * (y (g.axisPerm.symm k) - (g.offset (g.axisPerm.symm k) : ZMod n))
  left_inv x := funext fun i => by simp only [TorusIsometry.mapSite, Equiv.apply_symm_apply, add_sub_cancel_right]; rw [← mul_assoc, g.axisSign_sq_zmod, one_mul]
  right_inv y := funext fun i => by simp only [TorusIsometry.mapSite, Equiv.symm_apply_apply]; rw [← mul_assoc, g.axisSign_sq_zmod, one_mul, sub_add_cancel]
theorem TorusIsometry.mapSite_add_scaled_unitStep (g : TorusIsometry) (x : TorusSite n) (k : Fin 4) (a : ZMod n) : g.mapSite (x + a • unitStep n k) = g.mapSite x + ((g.axisSign (g.axisPerm.symm k) : ZMod n) * a) • unitStep n (g.axisPerm.symm k) := by funext i; by_cases hi : i = g.axisPerm.symm k; · { subst i; simp [TorusIsometry.mapSite, unitStep, Pi.smul_apply, smul_eq_mul, mul_add, add_assoc, add_comm] }; · { simp [TorusIsometry.mapSite, unitStep, Pi.smul_apply, hi, (show g.axisPerm i ≠ k from fun h => hi (by simpa using congrArg g.axisPerm.symm h))] }
def TorusIsometry.Transports (g : TorusIsometry) (W W' : TorusField n) : Prop := ∀ x k, if g.axisSign (g.axisPerm.symm k) = 1 then W' (g.mapSite x) (g.axisPerm.symm k) = W x k
    else (W' (g.mapSite x - unitStep n (g.axisPerm.symm k)) (g.axisPerm.symm k))⁻¹ = W x k
def perturb {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ) (W : TorusField n) : TorusField n := fun x i => expUnit (∑ l, if c l = (x, i) then σ l • X l else 0) * W x i
def mixedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (G : TorusField n → E) (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) : E := iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => G (perturb c X σ W)) 0 (fun l => Pi.single l 1)
def ContDiffThreeAt (G : TorusField n → ℝ) (W : TorusField n) : Prop := ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => G (perturb c X σ W)) 0
def supportDiam {k : ℕ} (y : TorusSite n) (c : Fin k → TorusBond n) : ℕ := max (Finset.univ.sup fun l : Fin k => supDist y (c l).1) (Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => supDist (c l).1 (c l').1)
def OffsetInBox (r : ℕ) (h : Fin 4 → ℤ) : Prop := ∀ i, |h i| ≤ (r : ℤ)
theorem sum_natAbs_of_coordinate_step (S : Finset (Fin 4)) {i : Fin 4} {a b : Fin 4 → ℤ} (hi : i ∈ S) (hstep : (b i).natAbs + 1 = (a i).natAbs) (hfix : ∀ j ∈ S, j ≠ i → b j = a j) : (∑ j ∈ S, (b j).natAbs) + 1 = ∑ j ∈ S, (a j).natAbs := by have hrest : ∑ j ∈ S.erase i, (b j).natAbs = ∑ j ∈ S.erase i, (a j).natAbs := Finset.sum_congr rfl fun j hj => congrArg Int.natAbs (hfix j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1); rw [← Finset.add_sum_erase S (fun j => (b j).natAbs) hi, ← Finset.add_sum_erase S (fun j => (a j).natAbs) hi, hrest]; omega
def BondOffsetInBox (r : ℕ) (b : (Fin 4 → ℤ) × Fin 4) : Prop := OffsetInBox r b.1 ∧ OffsetInBox r (b.1 + Pi.single b.2 1)
def fieldHaar (n : ℕ) [NeZero n] : Measure (TorusField n) := Measure.pi fun _ : TorusSite n => Measure.pi fun _ : Fin 4 => haarUnit
instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (fieldHaar n) := by unfold fieldHaar; infer_instance
def plaquetteEnergy (W : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : ℝ := 1 - ((holonomy W x μ ν : UnitQuaternion) : ℍ[ℝ]).re
abbrev TorusPlaquette (n : ℕ) : Type := TorusSite n × Fin 4 × Fin 4
open Classical in
def plaquettesIn [NeZero n] (S : Finset (TorusSite n)) : Finset (TorusPlaquette n) := Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ ∀ z ∈ plaquetteVertices p.1 p.2.1 p.2.2, z ∈ S
def wilsonAction [NeZero n] (S : Finset (TorusSite n)) (W : TorusField n) : ℝ := ∑ p ∈ plaquettesIn S, plaquetteEnergy W p.1 p.2.1 p.2.2
def readAtLevel (F : BlockFrame) (j : ℕ) (W : TorusField n) : F.GaugeField j := fun x i => W (fun k => ((siteCoords x k : ℤ) : ZMod n)) i
open Classical in
def cellsOfSites (F : BlockFrame) (S : Finset (TorusSite n)) : Finset F.Cell := S.image fun x => siteOfCoords F.top fun i => ((x i).cast : ℤ)
def torusFrame (L t n : ℕ) : BlockFrame := ⟨L, t, fun _ => n⟩
def actionAtLevel [NeZero n] (a : ℝ) (L : ℕ) : ℕ → Finset (TorusSite n) → TorusField n → ℝ
  | 0, S, W => wilsonAction S W
  | t + 1, S, W => minimalAction a (cellsOfSites (torusFrame L t n) S) (t + 1) (readAtLevel (torusFrame L t n) (t + 1) W)
end YangMills.Construction.TorusFields  end  namespace YangMills.Construction.TorusFields.AxialLadder
def tailLength (i : Fin 4) (o : Fin 4 → ℤ) : ℕ := ∑ l ∈ Finset.univ.filter (i < ·), (o l).natAbs
theorem tailLength_add_single (a : Fin 4 → ℤ) (i l : Fin 4) (hil : i < l) (d : ℤ) (h : ((a l + d).natAbs) + 1 = (a l).natAbs) : tailLength i (a + Pi.single l d) + 1 = tailLength i a := by unfold tailLength; apply TorusFields.sum_natAbs_of_coordinate_step _ (i := l) (by simp [hil]); · { simpa only [Pi.add_apply, Pi.single_eq_same] using h }; · { exact fun j _ hj => by simp [Pi.single_eq_of_ne hj] }
theorem withinRadius_add_single {r : ℕ} (a : Fin 4 → ℤ) (l : Fin 4) (d : ℤ) (h : OffsetInBox r a) (h' : |a l + d| ≤ (r : ℤ)) : OffsetInBox r (a + Pi.single l d) := fun m => by by_cases hm : m = l; · { subst hm; simpa using h' }; · { simpa [Pi.single_eq_of_ne hm] using h m }
theorem tailLength_le {r : ℕ} (o : Fin 4 → ℤ) (i : Fin 4) (h : OffsetInBox r o) : tailLength i o ≤ 3 * r := by
  have hc : ∀ i : Fin 4, (Finset.univ.filter (fun l : Fin 4 => i < l)).card ≤ 3 := (by decide); exact (Finset.sum_le_card_nsmul _ _ r (fun l _ => (by have := abs_le.mp (h l); omega))).trans (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right r (hc i))
/-- The distance from the root value is bounded by the cost of eliminating the later coordinates. -/ theorem norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {r : ℕ} {s : ℝ} (X : (Fin 4 → ℤ) → Fin 4 → E) (w : E) (hs : 0 ≤ s) (htree : ∀ o i, OffsetInBox r o → OffsetInBox r (o + Pi.single i 1) → (∀ l, i < l → o l = 0) → X o i = w) (hplaq : ∀ o i l, i < l → OffsetInBox r o → OffsetInBox r (o + Pi.single i 1) → OffsetInBox r (o + Pi.single l 1) → OffsetInBox r (o + Pi.single i 1 + Pi.single l 1) → (∀ m, l < m → o m = 0) → ‖X o i - X (o + Pi.single l 1) i‖ ≤ s) (o : Fin 4 → ℤ) (i : Fin 4) (ho : OffsetInBox r o) (ho' : OffsetInBox r (o + Pi.single i 1)) : ‖X o i - w‖ ≤ 3 * r * s := by
  classical
  have main : ∀ (n : ℕ) (o : Fin 4 → ℤ) (i : Fin 4), tailLength i o = n → OffsetInBox r o → OffsetInBox r (o + Pi.single i 1) → ‖X o i - w‖ ≤ n * s := fun n => by
    induction n with
    | zero =>
      intro o i hd h1 h2; have hz : ∀ l, i < l → o l = 0 := fun l hl => by have := (Finset.sum_eq_zero_iff.mp hd) l (by simp [hl]); omega
      rw [htree o i h1 h2 hz]; simp
    | succ n ih =>
      intro o i hd h1 h2; have hne : (Finset.univ.filter fun l : Fin 4 => i < l ∧ o l ≠ 0).Nonempty := (by obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show tailLength i o ≠ 0 by omega); exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2, by simpa using hne⟩⟩); let l := (Finset.univ.filter fun l : Fin 4 => i < l ∧ o l ≠ 0).max' hne; obtain ⟨hil, hol⟩ : i < l ∧ o l ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; have hmax : ∀ m, l < m → o m = 0 := fun m hm => by by_contra h0; exact hm.not_ge (Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil.trans hm, h0⟩))
      let d : ℤ := if o l < 0 then 1 else -1; have hd' : tailLength i (o + Pi.single l d) = n := Nat.succ.inj ((tailLength_add_single o i l hil d (by unfold d; split <;> omega)).trans hd); have hb : |o l + d| ≤ (r : ℤ) := by have := abs_le.mp (h1 l); apply abs_le.mpr; unfold d; split <;> omega
      have b1 := withinRadius_add_single o l d h1 hb; have b2 := withinRadius_add_single _ l d h2 (by simpa [Pi.single_eq_of_ne hil.ne'] using hb); have b3 : OffsetInBox r (o + Pi.single l d + Pi.single i 1) := by rwa [add_right_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (show ‖X o i - X (o + Pi.single l d) i‖ ≤ s by
        open Classical in refine if hneg : o l < 0 then (by rw [show d = 1 from if_pos hneg] at b1 b2 ⊢; exact hplaq o i l hil h1 h2 b1 b2 hmax) else ?_
        · have hc : o + Pi.single l d + Pi.single l 1 = o := (by simp [d, hneg, add_assoc, ← Pi.single_add]); have hmax' : ∀ m, l < m → (o + Pi.single l d : Fin 4 → ℤ) m = 0 := fun m hm => by simp [Pi.single_eq_of_ne hm.ne', hmax m hm]
          have hp := hplaq _ i l hil b1 b3 (by rwa [hc]) (by rwa [add_right_comm, hc]) hmax'
          rwa [hc, norm_sub_rev] at hp) (ih _ i hd' b1 b3)).trans ?_)
      push_cast; exact le_of_eq (by ring)
  exact (main _ o i rfl ho ho').trans (mul_le_mul_of_nonneg_right (show (tailLength i o : ℝ) ≤ 3 * r by exact_mod_cast tailLength_le o i ho) hs)
