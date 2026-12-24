import Solution.WilsonDefinitions  import YangMills.GaugeGroups.LocalHaarProportionality
/-! Reflection positivity for independent coordinates with a shared boundary. Take three independent fields. One supplies the boundary, the other two supply the two open half lattices. The reflected product integrates to a square. -/  noncomputable section  namespace YangMills.GaugeGroups.Cube  open MeasureTheory  variable {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
def paste (P : ι → Prop) [DecidablePred P] (X Y : ι → α) (i : ι) := if P i then X i else Y i
private theorem paste_preserving (P : ι → Prop) [DecidablePred P] : let ν := Measure.pi fun _ : ι => μ
    MeasurePreserving (fun z : (ι → α) × (ι → α) => paste P z.1 z.2) (ν.prod ν) ν := by
  let f (i : ι) (u : α × α) := if P i then u.1 else u.2; have hp (i) : MeasurePreserving (f i) (μ.prod μ) μ := by open Classical in exact if h : P i then (by simpa [f,h] using (measurePreserving_fst : MeasurePreserving Prod.fst (μ.prod μ) μ)) else (by simpa [f,h] using (measurePreserving_snd : MeasurePreserving Prod.snd (μ.prod μ) μ))
  exact (measurePreserving_pi _ _ hp).comp (measurePreserving_arrowProdEquivProdArrow α α ι (fun _ => μ) (fun _ => μ)).symm
theorem uncurry_preserving (κ : Type) [Fintype κ] : MeasurePreserving (Function.uncurry : (ι → κ → α) → (ι × κ → α)) (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by have hm : Measurable (Function.uncurry : (ι → κ → α) → (ι × κ → α)) := measurable_pi_iff.mpr fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1); refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩; rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]; rw [(show Function.uncurry ⁻¹' Set.univ.pi s = Set.univ.pi (fun i : ι => Set.univ.pi fun j : κ => s (i,j)) by ext U; simp [Set.mem_pi, Prod.forall, Function.uncurry]), Measure.pi_pi, Fintype.prod_prod_type]; simp only [Measure.pi_pi]
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [BorelSpace α]
theorem reflection_positive (B P : ι → Prop) [DecidablePred B] [DecidablePred P] (R : (ι → α) → ι → α) (hr : Continuous R) (hp : MeasurePreserving R (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)) (hR : ∀ X Y Z : ι → α, ∀ i, P i → R (paste B X (paste P Y (R Z))) i = paste B X Z i) (F : (ι → α) → ℝ) (hf : Continuous F) (hl : ∀ X Y, (∀ i, P i → X i = Y i) → F X = F Y) : 0 ≤ ∫ U, F U * F (R U) ∂Measure.pi fun _ => μ := by
  let ν := Measure.pi fun _ : ι => μ; let m := ν.prod (ν.prod ν); let T (p : (ι → α) × (ι → α) × (ι → α)) := paste B p.1 (paste P p.2.1 (R p.2.2)); have ht : MeasurePreserving T m ν := (paste_preserving μ B).comp ((MeasurePreserving.id ν).prod ((paste_preserving μ P).comp ((MeasurePreserving.id ν).prod hp))); have hc : Continuous fun U => F U * F (R U) := hf.mul (hf.comp hr); have hi := ht.integrable_comp_of_integrable (hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)); change 0 ≤ ∫ U, F U * F (R U) ∂ν
  calc
    _ ≤ ∫ X, (∫ Y, F (paste B X Y) ∂ν) * (∫ Y, F (paste B X Y) ∂ν) ∂ν := integral_nonneg fun _ => mul_self_nonneg _
    _ = ∫ p, F (T p) * F (R (T p)) ∂m := by
      refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) (integral_prod _ hi).symm; dsimp only [Function.comp_apply]; rw [← integral_prod_mul]
      exact integral_congr_ae (.of_forall fun p => congrArg₂ (· * ·) (hl _ _ fun i h => by simp [T,paste,h])
        (hl _ _ fun i h => (hR X p.1 p.2 i h).symm))
    _ = _ := by
      have hν : ν = m.map T := ht.map_eq.symm
      conv_rhs => rw [hν]
      exact (integral_map ht.measurable.aemeasurable hc.aestronglyMeasurable).symm
end YangMills.GaugeGroups.Cube  end  /-! Site reflections on an even torus. A cube is indexed by its lower corner. In the reflected direction this corner moves back one extra lattice unit. -/  noncomputable section  namespace YangMills.GaugeGroups.Cube  open Wilson  variable {N : ℕ} [NeZero N]
structure Cut (N : ℕ) where
  axis : Fin 4
  edge : ZMod N
namespace Cut  variable (q : Cut N)
def point (x : Site N) : Site N := fun j => if j = q.axis then q.edge - (x j - q.edge) else x j
def mirror (x : Site N) : Site N := q.point x - Pi.single q.axis 1
def front (x : Site N) : Prop := (x q.axis - q.edge).val < N / 2
instance (x : Site N) : Decidable (q.front x) := inferInstanceAs (Decidable (_ < _))
omit [NeZero N] in
@[simp] theorem point_axis (x : Site N) : q.point x q.axis = q.edge - (x q.axis - q.edge) := ite_eq_left rfl
omit [NeZero N] in
@[simp] theorem point_other (x : Site N) {j : Fin 4} (hj : j ≠ q.axis) : q.point x j = x j := ite_eq_right hj
@[simp] theorem mirror_axis (x : Site N) : q.mirror x q.axis = q.edge - (x q.axis - q.edge) - 1 := by simp [mirror]
@[simp] theorem mirror_other (x : Site N) {j : Fin 4} (hj : j ≠ q.axis) : q.mirror x j = x j := by simp [mirror, hj]
theorem point_point (x : Site N) : q.point (q.point x) = x := by ext j; by_cases hj : j = q.axis <;> simp [hj]
@[simp] theorem mirror_mirror (x : Site N) : q.mirror (q.mirror x) = x := by ext j; by_cases hj : j = q.axis; · { subst j; rw [mirror_axis, mirror_axis]; abel }; · { simp [hj] }
def perm : Equiv.Perm (Site N) := ⟨q.mirror, q.mirror, q.mirror_mirror, q.mirror_mirror⟩
theorem reflected_val (z : ZMod N) : (-z-1).val = N-1-z.val := by have hz := z.val_lt; rw [(show -z - 1 = ((N-1-z.val : ℕ) : ZMod N) by rw [Nat.cast_sub (by omega : z.val ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]; simp; abel), ZMod.val_natCast_of_lt (by omega)]
theorem front_mirror (hN : Even N) (x : Site N) : q.front (q.mirror x) ↔ ¬ q.front x := by unfold front; rw [mirror_axis, show q.edge - (x q.axis - q.edge) - 1 - q.edge = -(x q.axis - q.edge) - 1 by abel, reflected_val]; obtain ⟨hx, ⟨n,hn⟩⟩ := (x q.axis - q.edge).val_lt, hN; omega
def copyFrontOf {ι : Type} (C : Site N → ι) (x : Site N) : ι := if q.front x then C x else C (q.mirror x)
def copyBackOf {ι : Type} (C : Site N → ι) (x : Site N) : ι := if q.front x then C (q.mirror x) else C x
def copyFront (C : Site N → Bool) (x : Site N) : Bool := if q.front x then C x else C (q.mirror x)
def copyBack (C : Site N → Bool) (x : Site N) : Bool := if q.front x then C (q.mirror x) else C x
private theorem val_before {t : ℕ} (ht : t ≤ N / 2) (z : ZMod N) (hz : z.val < t) : ¬ (z - (t : ZMod N)).val < N / 2 := by have h := z.val_lt; have e : z - (t : ZMod N) = ((z.val + N - t : ℕ) : ZMod N) := (by rw [Nat.cast_sub (by omega : t ≤ z.val + N)]; simp); rw [e, ZMod.val_natCast_of_lt (by omega)]; omega
/-- Copying the lower half across the next cut grows the interval of agreement by at least one point. The cut stops moving at the opposite mirror plane. -/
private theorem grow (hN : Even N) (i : Fin 4) (w : ℕ) (hw : 0 < w) (x : Site N) (hx : (x i).val < w+1) : let p : Cut N := ⟨i, ↑(min w (N/2))⟩
    ((if p.front x then p.mirror x else x) i).val < w := by
  let t := min w (N/2); let p : Cut N := ⟨i,t⟩; obtain ⟨hn, ⟨n,h⟩⟩ := (NeZero.pos _ : 0 < N), hN; obtain ⟨ht, ht'⟩ := (min_le_right _ _ : t ≤ N/2), (min_le_left _ _ : t ≤ w); have hv : (p.edge).val = t := ZMod.val_natCast_of_lt (by omega); change ((if p.front x then p.mirror x else x) p.axis).val < w; change (x p.axis).val < _ at hx; by_cases hf : p.front x
  · rw [ite_eq_left hf, mirror_axis]; have he : t ≤ (x p.axis).val := Nat.le_of_not_gt (fun h' => val_before ht _ h' hf); have hsub := ZMod.val_sub (show p.edge.val ≤ (x p.axis).val by omega); change (x p.axis - p.edge).val < _ at hf; have hmin : t = min w (N/2) := rfl; have hlt : (x p.axis - p.edge).val < p.edge.val := (by omega); rw [ZMod.val_sub, ZMod.val_sub hlt.le, ZMod.val_one'' (by omega)]
    · { omega }; · { rw [ZMod.val_sub hlt.le, ZMod.val_one'' (by omega)]; omega }
  · rw [ite_eq_right hf]; have hmin : t = min w (N/2) := rfl
    suffices hge : w ≤ (x p.axis).val → (x p.axis - p.edge).val < N/2 from lt_of_not_ge (fun h' => hf (hge h'))
    intro h'; rw [ZMod.val_sub (by omega : p.edge.val ≤ (x p.axis).val)]; have hz := (x p.axis).val_lt; omega
end Cut
/-- A maximizing pattern can be made constant by successively reflecting each coordinate. This only uses the arithmetic mean inequality for a pair of copies. -/ theorem pattern_max {ι : Type} [Fintype ι] [Nonempty ι] (hN : Even N) (Z : (Site N → ι) → ℝ) (hs : ∀ q : Cut N, ∀ C, 2 * Z C ≤ Z (q.copyFrontOf C) + Z (q.copyBackOf C)) {b : ℝ} (hb : ∀ i, Z (fun _ => i) ≤ b) (C : Site N → ι) : Z C ≤ b := by
  classical
  obtain ⟨D,_,hD⟩ := Finset.exists_max_image Finset.univ Z Finset.univ_nonempty; have hm (B) := hD B (Finset.mem_univ _); have copy (q : Cut N) (B) (hB : Z B = Z D) : Z (q.copyBackOf B) = Z D := (by linarith only [hs q B, hm (q.copyFrontOf B), hm (q.copyBackOf B), hB]); have aux (A : Finset (Fin 4)) : ∃ B, Z B = Z D ∧ ∀ x : Site N, (∀ j ∉ A, x j = 0) → B x = D 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨D,rfl,fun x hx => congrArg D (funext fun j => hx j (Finset.notMem_empty _))⟩
    | @insert i A hi ih =>
      have hx (w : ℕ) : ∃ B, Z B = Z D ∧ ∀ x : Site N, (x i).val < w+1 → (∀ j ∉ insert i A, x j = 0) → B x = D 0 := by
        induction w with
        | zero =>
          obtain ⟨B,hB,h⟩ := ih; refine ⟨B,hB,fun x he h' => h x fun j hj => ?_⟩; by_cases e : j = i
          · { subst j; apply ZMod.val_injective; rw [ZMod.val_zero]; omega }; · { exact h' j (by simp [e,hj]) }
        | succ w ih' =>
          obtain ⟨B,hB,h⟩ := ih'; let q : Cut N := ⟨i, ↑(min (w+1) (N/2))⟩; refine ⟨q.copyBackOf B, copy q B hB, fun x he h' => ?_⟩; rw [Cut.copyBackOf, ← apply_ite B]; refine h _ (Cut.grow hN i (w+1) (by omega) x he) fun j hj => ?_; have hji : j ≠ q.axis := fun e => hj (e ▸ Finset.mem_insert_self _ _)
          split; · { rw [q.mirror_other _ hji, h' j hj] }; · { exact h' j hj }
      obtain ⟨B,hB,h⟩ := hx N; exact ⟨B,hB,fun x => h x (Nat.lt_succ_of_lt (x i).val_lt)⟩
  obtain ⟨B,hB,h⟩ := aux Finset.univ; exact (hm C).trans (by rw [← hB,(show B = fun _ => D 0 from funext fun x => h x (by simp))]; exact hb _)
theorem chessboard (hN : Even N) (Z : (Site N → Bool) → ℝ) (hs : ∀ q : Cut N, ∀ C, 2 * Z C ≤ Z (q.copyFront C) + Z (q.copyBack C)) (C : Site N → Bool) : Z C ≤ max (Z fun _ => false) (Z fun _ => true) := by
  refine pattern_max hN Z hs ?_ C; intro i
  cases i; · { exact le_max_left _ _ }; · { exact le_max_right _ _ }
/-- The two reflected patterns together use every original label twice. -/ theorem Cut.weights {ι : Type} (q : Cut N) (C : Site N → ι) (v : ι → ℝ) : (∏ x, v (q.copyFrontOf C x)) * (∏ x, v (q.copyBackOf C x)) = (∏ x, v (C x)) ^ 2 := by
  have he : (∏ x, v (C (q.mirror x))) = ∏ x, v (C x) := Equiv.prod_comp q.perm (fun x => v (C x)); rw [sq]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => by
    by_cases h : q.front x <;> simp [Cut.copyFrontOf,Cut.copyBackOf,h,mul_comm]
/-- Finite chessboard bound from the reflection Cauchy inequality on all cell cuts. Constant-label bounds suffice. -/ theorem chessboard_product {ι : Type} [Fintype ι] (hN : Even N) (Z : (Site N → ι) → ℝ) (hn : ∀ C, 0 ≤ Z C) (hc : ∀ q : Cut N, ∀ C, Z C ^ 2 ≤ Z (q.copyFrontOf C) * Z (q.copyBackOf C)) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, Z (fun _ => i) ≤ v i ^ Fintype.card (Site N)) (C : Site N → ι) : Z C ≤ ∏ x, v (C x) := by
  classical
  let : Nonempty ι := ⟨C 0⟩; have aux (w : ι → ℝ) (hw : ∀ i, 0 < w i) (h : ∀ i, v i ≤ w i) : Z C ≤ ∏ x, w (C x) := (by let W := fun B : Site N → ι => ∏ x, w (B x); have hp (B : Site N → ι) : 0 < W B := Finset.prod_pos fun x _ => hw (B x); let R := fun B => Z B / W B; have hR (q : Cut N) (B : Site N → ι) : R B ^ 2 ≤ R (q.copyFrontOf B) * R (q.copyBackOf B) := (by simp only [R,div_mul_div_comm,div_pow,(show W (q.copyFrontOf B) * W (q.copyBackOf B) = W B ^ 2 from q.weights B w)]; exact div_le_div_of_nonneg_right (hc q B) (sq_nonneg _)); have hstep (q : Cut N) (B : Site N → ι) : 2 * R B ≤ R (q.copyFrontOf B) + R (q.copyBackOf B) := (by have h₀ (A) : 0 ≤ R A := div_nonneg (hn A) (hp A).le; apply le_of_sq_le_sq _ (add_nonneg (h₀ _) (h₀ _)); nlinarith only [hR q B,sq_nonneg (R (q.copyFrontOf B)-R (q.copyBackOf B))]); have hb (i : ι) : R (fun _ => i) ≤ 1 := (div_le_one (hp _)).mpr (by simp only [W,Finset.prod_const,Finset.card_univ]; exact (hz i).trans (pow_le_pow_left₀ (hv i) (h i) _)); exact (div_le_one (hp C)).mp (pattern_max hN R hstep hb C)); let f (t : ℝ) := ∏ x, (v (C x) + t); have hf : Continuous f := by unfold f; fun_prop
  have hcl := closure_minimal (show Set.Ioi (0:ℝ) ⊆ {t | Z C ≤ f t} from fun t ht => aux (fun i => v i + t) (fun i => add_pos_of_nonneg_of_pos (hv i) ht) (fun _ => le_add_of_nonneg_right ht.le)) (isClosed_le continuous_const hf)
  rw [closure_Ioi] at hcl; simpa only [f,add_zero] using (show Z C ≤ f 0 from hcl (Set.mem_Ici.mpr le_rfl))
open MeasureTheory in
/-- Expand a weighted family in each cell, bound each choice of one label per cell, and sum. The coefficients may be conjugated in some cells, since only their absolute values enter this estimate. -/ theorem chessboard_sum {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (hN : Even N) (μ : MeasureTheory.Measure Ω) (A : Site N → ι → Ω → ℂ) (hi : ∀ C : Site N → ι, MeasureTheory.Integrable (fun U => ∏ x, A x (C x) U) μ) (hc : ∀ q : Cut N, ∀ C : Site N → ι, ‖∫ U, ∏ x, A x (C x) U ∂μ‖ ^ 2 ≤ ‖∫ U, ∏ x, A x (q.copyFrontOf C x) U ∂μ‖ * ‖∫ U, ∏ x, A x (q.copyBackOf C x) U ∂μ‖) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, ‖∫ U, ∏ x, A x i U ∂μ‖ ≤ v i ^ Fintype.card (Site N)) : ‖∫ U, ∏ x, ∑ i, A x i U ∂μ‖ ≤ (∑ i, v i) ^ Fintype.card (Site N) := by
  classical
  simp_rw [(fun U => show (∏ x, ∑ i, A x i U) = ∑ C : Site N → ι, ∏ x, A x (C x) U from Fintype.prod_sum (κ := fun _ : Site N => ι) (fun x i => A x i U))]; rw [MeasureTheory.integral_finsetSum _ (fun C _ => hi C),(show (∑ i, v i) ^ Fintype.card (Site N) = ∑ C : Site N → ι, ∏ x, v (C x) by simpa only [Finset.prod_const,Finset.card_univ] using Fintype.prod_sum (κ := fun _ : Site N => ι) (fun _ i => v i))]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => chessboard_product hN (fun D => ‖∫ U, ∏ x, A x (D x) U ∂μ‖) (fun _ => norm_nonneg _) hc v hv hz C)
end YangMills.GaugeGroups.Cube  end  noncomputable section  namespace YangMills.GaugeGroups.Cube  open Wilson MeasureTheory
abbrev Edge (N : ℕ) := Site N × Fin 4
abbrev Config (G : GaugeModel) (N : ℕ) := Edge N → G.Carrier
def product (G : GaugeModel) (N : ℕ) [NeZero N] := Measure.pi fun _ : Edge N => Wilson.haar G
instance (G : GaugeModel) (N : ℕ) [NeZero N] [IsProbabilityMeasure (Wilson.haar G)] : IsProbabilityMeasure (product G N) := by unfold product; infer_instance
namespace Cut  variable {N : ℕ} [NeZero N] (q : Cut N)
def image (b : Edge N) : Edge N := (if b.2 = q.axis then q.mirror b.1 else q.point b.1, b.2)
@[simp] theorem image_dir (b : Edge N) : (q.image b).2 = b.2 := rfl
@[simp] theorem image_image (b : Edge N) : q.image (q.image b) = b := by by_cases h : b.2 = q.axis <;> simp [image,h,point_point]; exact Prod.ext rfl h.symm
def edgePerm : Equiv.Perm (Edge N) := ⟨q.image, q.image, q.image_image, q.image_image⟩
def inside (b : Edge N) : Prop := q.front b.1 ∨ b.2 ≠ q.axis ∧ (b.1 q.axis - q.edge).val = N/2
def fixed (b : Edge N) : Prop := b.2 ≠ q.axis ∧ q.image b = b
instance (b : Edge N) : Decidable (q.inside b) := by unfold inside; infer_instance
instance (b : Edge N) : Decidable (q.fixed b) := by unfold fixed; infer_instance
theorem both_sides (hN : Even N) (b : Edge N) (h : q.inside b) (h' : q.inside (q.image b)) : q.fixed b := by
  by_cases e : b.2 = q.axis
  · have hf := q.front_mirror hN b.1; simp [inside,image,e,hf] at h h'; contradiction
  refine ⟨e,Prod.ext ?_ rfl⟩; simp only [image,ite_eq_right e]; ext i
  open Classical in refine if hi : i = q.axis then ?_ else q.point_other _ hi
  · subst i; let z := b.1 q.axis - q.edge; obtain ⟨hz, hz'⟩ := (h.elim le_of_lt (fun he => he.2.le) : z.val ≤ N/2), (h'.elim le_of_lt (fun he => he.2.le) : ((q.image b).1 q.axis - q.edge).val ≤ N/2); have hz'' : (-z).val ≤ N/2 := by simpa [image,e,z] using hz'
    suffices he : -z = z by rw [point_axis,sub_eq_add_neg q.edge,he]; unfold z; abel
    by_cases h0 : z = 0
    · simp [h0]
    let : NeZero z := ⟨h0⟩; apply ZMod.val_injective; rw [ZMod.val_neg_of_ne_zero] at hz'' ⊢; omega
variable (G : GaugeModel)
def act (U : Config G N) (b : Edge N) := if b.2 = q.axis then (U (q.image b))⁻¹ else U (q.image b)
@[simp] theorem act_twice (U : Config G N) : q.act G (q.act G U) = U := by funext b; by_cases h : b.2 = q.axis <;> simp [act,h]
theorem continuous_act : Continuous (q.act G) := by apply continuous_pi; intro b; by_cases h : b.2 = q.axis <;> simp only [act,h,ite_true,ite_false] <;> fun_prop
private def reverse (b : Edge N) (u : G.Carrier) := if b.2 = q.axis then u⁻¹ else u
private theorem reverse_preserves [IsProbabilityMeasure (Wilson.haar G)] (b : Edge N) : MeasurePreserving (q.reverse G b) (Wilson.haar G) (Wilson.haar G) := by
  let : (Wilson.haar G).IsHaarMeasure := by unfold Wilson.haar; infer_instance
  let : (Wilson.haar G).IsInvInvariant := isInvInvariant_of_isProbabilityMeasure _; by_cases h : b.2 = q.axis
  · { unfold reverse; simp only [ite_eq_left h]; exact Measure.measurePreserving_inv _ }; · { unfold reverse; simp only [ite_eq_right h]; exact MeasurePreserving.id _ }
private theorem perm_preserves [IsProbabilityMeasure (Wilson.haar G)] : MeasurePreserving (fun U : Config G N => fun b => U (q.image b)) (product G N) (product G N) := by let e := MeasurableEquiv.piCongrLeft (fun _ : Edge N => G.Carrier) q.edgePerm; have he : MeasurePreserving e (product G N) (product G N) := measurePreserving_piCongrLeft (fun _ : Edge N => Wilson.haar G) q.edgePerm; rw [(show (fun U : Config G N => fun b => U (q.image b)) = e by funext U b; have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Edge N => G.Carrier) q.edgePerm U (q.image b); change e U (q.image (q.image b)) = U (q.image b) at h; rw [image_image] at h; exact h.symm)]; exact he
theorem preserves [IsProbabilityMeasure (Wilson.haar G)] : MeasurePreserving (q.act G) (product G N) (product G N) := by exact (measurePreserving_pi _ _ (q.reverse_preserves G)).comp (q.perm_preserves G)
theorem positive [IsProbabilityMeasure (Wilson.haar G)] [SecondCountableTopology G.Carrier] (hN : Even N) (F : Config G N → ℝ) (hf : Continuous F) (hl : ∀ X Y, (∀ b, q.inside b → X b = Y b) → F X = F Y) : 0 ≤ ∫ U, F U * F (q.act G U) ∂product G N := by
  refine reflection_positive (Wilson.haar G) q.fixed q.inside _ (q.continuous_act G) (q.preserves G) ?_ F hf hl; intro X Y Z b h; by_cases e : q.fixed b
  · simp [act,e.1,e.2,paste,e]
  · have hn : ¬ q.inside (q.image b) := fun h' => e (q.both_sides hN b h h'); have hn' : ¬ q.fixed (q.image b) := by rintro ⟨h₁,h₂⟩; exact e ⟨h₁, ((q.image_image b).symm.trans h₂).symm⟩
    by_cases ha : b.2 = q.axis <;> simp [act,ha,paste,hn,hn',e]
