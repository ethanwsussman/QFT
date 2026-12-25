import Solution.Lattice.GaugeGroup.SpecialUnitaryTwo  set_option autoImplicit false
open scoped ComplexConjugate  noncomputable section  namespace YangMills.Construction.ReflectionPositivity.CrossingWeight
/-- Only a continuous map into the unitary matrices is used in the crossing estimate. -/
class Entries (G : Type) [TopologicalSpace G] (n : outParam ℕ) where
  mat : G → Matrix (Fin n) (Fin n) ℂ
  continuous : Continuous mat
  unitary : ∀ g, mat g ∈ Matrix.unitaryGroup (Fin n) ℂ
instance (n : ℕ) : Entries (Matrix.specialUnitaryGroup (Fin n) ℂ) n := ⟨Subtype.val, continuous_subtypeVal, fun g => Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
@[simp] theorem entries_specialUnitary {n : ℕ} (g : Matrix.specialUnitaryGroup (Fin n) ℂ) : Entries.mat g = g.val := rfl
instance {n : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Entries H n := ⟨fun g => g.val.val, continuous_subtypeVal.comp continuous_subtypeVal, fun g => g.val.2⟩
variable {n : ℕ} {G : Type} [TopologicalSpace G] [Entries G n]  open Entries
def weightAt (b : ℝ) (x : G × G) : ℂ := Real.exp (b / n * (Matrix.trace (mat x.1 * star (mat x.2))).re)
/-- Both entries and their conjugates occur, since the Boltzmann factor uses the real trace. -/ abbrev EntryLabel (n : ℕ) := Fin n × Fin n × Bool
abbrev Word (n : ℕ) := Σ k : ℕ, (Fin k → EntryLabel n)
def entryValue (l : EntryLabel n) (g : G) : ℂ := if l.2.2 then mat g l.1 l.2.1 else conj (mat g l.1 l.2.1)
def wordMonomial (w : Word n) (g : G) : ℂ := ∏ i, entryValue (w.2 i) g
def wordCoeff (b : ℝ) (w : Word n) : ℝ := (b / (2 * n)) ^ w.1 / (w.1.factorial : ℝ)
def wordSummand (b : ℝ) (w : Word n) (x : G × G) : ℂ := (wordCoeff b w : ℂ) * wordMonomial w x.1 * conj (wordMonomial w x.2)
theorem continuous_entryValue (l : EntryLabel n) : Continuous (entryValue (G := G) l) := by have h : Continuous fun g : G => mat g l.1 l.2.1 := Continuous.matrix_elem Entries.continuous _ _; rcases l with ⟨i, j, _ | _⟩; · { exact Complex.continuous_conj.comp h }; · { exact h }
theorem norm_entryValue_le (l : EntryLabel n) (g : G) : ‖entryValue l g‖ ≤ 1 := by have h := entry_norm_bound_of_unitary (Entries.unitary g) l.1 l.2.1; rcases l with ⟨i, j, _ | _⟩ <;> simpa [entryValue] using h
theorem continuous_wordMonomial (w : Word n) : Continuous (wordMonomial (G := G) w) := continuous_finsetProd _ fun i _ => continuous_entryValue (w.2 i)
theorem norm_wordMonomial_le (w : Word n) (g : G) : ‖wordMonomial w g‖ ≤ 1 := by rw [wordMonomial, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_entryValue_le (w.2 i) g
theorem wordCoeff_nonneg {b : ℝ} (hb : 0 ≤ b) (w : Word n) : 0 ≤ wordCoeff b w := by unfold wordCoeff; positivity
theorem hasSum_wordCoeff_length (b : ℝ) (k : ℕ) : HasSum (fun t : Fin k → EntryLabel n => wordCoeff b ⟨k, t⟩) (((n:ℝ) * b) ^ k / (k.factorial : ℝ)) := by
  convert hasSum_fintype (fun t : Fin k → EntryLabel n => wordCoeff b ⟨k, t⟩) using 1
  have e : (n:ℝ) * b = (n * (n * 2) : ℝ) * (b / (2 * n)) := by open Classical in exact if h : (n:ℝ) = 0 then (by simp [h]) else (by field_simp)
  simp only [wordCoeff, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; rw [e, mul_pow]; push_cast; ring
theorem hasSum_wordCoeff {b : ℝ} (hb : 0 ≤ b) (n : ℕ := 2) : HasSum (wordCoeff (n := n) b) (Real.exp (n * b)) := by rw [Real.exp_eq_exp_ℝ]; have total := NormedSpace.expSeries_div_hasSum_exp (n * b); refine total.sigma_of_hasSum (hasSum_wordCoeff_length b) ((summable_sigma_of_nonneg (wordCoeff_nonneg hb)).mpr ⟨fun k => (hasSum_wordCoeff_length b k).summable, ?_⟩); simpa only [fun k => (hasSum_wordCoeff_length (n := n) b k).tsum_eq] using total.summable
theorem norm_wordSummand_le {b : ℝ} (hb : 0 ≤ b) (w : Word n) (x : G × G) : ‖wordSummand b w x‖ ≤ wordCoeff b w := by have hc := wordCoeff_nonneg hb w; rw [wordSummand, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, RCLike.norm_conj]; exact (mul_le_of_le_one_right (mul_nonneg hc (norm_nonneg (wordMonomial w x.1))) (norm_wordMonomial_le w x.2)).trans (mul_le_of_le_one_right hc (norm_wordMonomial_le w x.1))
theorem sum_entryValue_mul_conj (g h : G) : ∑ l : EntryLabel n, entryValue l g * conj (entryValue l h) = ((2 * (Matrix.trace (mat g * star (mat h))).re : ℝ) : ℂ) := by rw [← Complex.add_conj]; simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Fintype.sum_prod_type, entryValue, Finset.sum_add_distrib]
theorem hasSum_wordSummand {b : ℝ} (hb : 0 ≤ b) (x : G × G) : HasSum (fun w => wordSummand b w x) (weightAt b x) := by
  rw [weightAt, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]; refine (NormedSpace.expSeries_div_hasSum_exp _).sigma_of_hasSum (fun k => ?_) (Summable.of_norm_bounded (hasSum_wordCoeff hb n).summable (fun w => norm_wordSummand_le hb w x)); change HasSum (fun t : Fin k → EntryLabel n => wordSummand b ⟨k, t⟩ x) (((b / n * (Matrix.trace (mat x.1 * star (mat x.2))).re : ℝ) : ℂ) ^ k / (k.factorial : ℂ))
  convert hasSum_fintype (fun t : Fin k → EntryLabel n => wordSummand b ⟨k, t⟩ x) using 1
  have split (t : Fin k → EntryLabel n) : wordSummand b ⟨k, t⟩ x = ((b / (2 * n) : ℂ) ^ k / (k.factorial : ℂ)) * ∏ i, (entryValue (t i) x.1 * conj (entryValue (t i) x.2)) := by simp only [wordSummand, wordCoeff, wordMonomial, map_prod, Finset.prod_mul_distrib]; push_cast; ring
  simp only [split]; rw [← Finset.mul_sum, ← Fintype.sum_pow (fun l : EntryLabel n => entryValue l x.1 * conj (entryValue l x.2)) k, sum_entryValue_mul_conj]; generalize (Matrix.trace (mat x.1 * star (mat x.2))).re = r
  rw [div_mul_eq_mul_div ((b / (2 * n) : ℂ) ^ k), ← mul_pow]; congr 2
  push_cast; rw [div_mul_eq_div_div]; ring
variable {X : Type} [TopologicalSpace X]
def pairedWeight (g h : C(X,G)) (b : ℝ) : C(X,ℂ) := ⟨fun x => weightAt b (g x, h x), Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp (((Entries.continuous.comp g.continuous).mul (Entries.continuous.comp h.continuous).star).matrix_trace))))⟩
/-- Uniform summability for the same word expansion on a pair of continuous fields. -/ theorem hasSum_pairedWeight [CompactSpace X] {b : ℝ} (hb : 0 ≤ b) (g h : C(X,G)) {A : Word n → C(X,ℂ)} (hA : ∀ w x, A w x = wordSummand b w (g x, h x)) : HasSum A (pairedWeight g h b) := by
  have hs : Summable A := by apply Summable.of_norm; refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) (hasSum_wordCoeff hb n).summable; exact (ContinuousMap.norm_le _ (wordCoeff_nonneg hb w)).2 fun x => by rw [hA]; exact norm_wordSummand_le hb w _
  suffices he : (∑' w, A w) = pairedWeight g h b from he ▸ hs.hasSum
  ext x; refine ((ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum).unique ?_; exact show HasSum (fun w => A w x) (weightAt b (g x, h x)) by simp only [hA]; exact hasSum_wordSummand hb _
