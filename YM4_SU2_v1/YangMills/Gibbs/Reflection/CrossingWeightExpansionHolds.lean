import YangMills.Lattice.GaugeGroup.SpecialUnitaryTwo
open scoped ComplexConjugate
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.CrossingWeight
def weightAt (b : ℝ)
    (x : YangMills.Construction.Matrices.ComplexMatrix2.specialUnitary ×
      YangMills.Construction.Matrices.ComplexMatrix2.specialUnitary) : ℂ :=
  ((Real.exp (b / 2 * (Matrices.ComplexMatrix2.fullTrace ((x.1 * x.2⁻¹ : Matrices.ComplexMatrix2.specialUnitary) :
      Matrices.ComplexMatrix2)).re) : ℝ) : ℂ)

open Matrices
abbrev EntryLabel : Type := Fin 2 × Fin 2 × Bool
def entryValue (l : EntryLabel) (g : ComplexMatrix2.specialUnitary) : ℂ :=
  if l.2.2 then (g : ComplexMatrix2) l.1 l.2.1 else conj ((g : ComplexMatrix2) l.1 l.2.1)
abbrev EntryLabelSequence : Type := Σ k : ℕ, (Fin k → EntryLabel)
def wordMonomial (w : EntryLabelSequence) (g : ComplexMatrix2.specialUnitary) : ℂ := ∏ i, entryValue (w.2 i) g
def wordCoeff (b : ℝ) (w : EntryLabelSequence) : ℝ := (b / 4) ^ w.1 / (w.1.factorial : ℝ)
def wordSummand (b : ℝ) (w : EntryLabelSequence) (x : ComplexMatrix2.specialUnitary × ComplexMatrix2.specialUnitary) :
    ℂ := (wordCoeff b w : ℂ) * wordMonomial w x.1 * conj (wordMonomial w x.2)
theorem continuous_entryValue (l : EntryLabel) : Continuous (entryValue l) := by
  have h : Continuous fun g : ComplexMatrix2.specialUnitary => (g : ComplexMatrix2) l.1 l.2.1 :=
    Continuous.matrix_elem continuous_subtype_val _ _
  rcases l with ⟨i, j, _ | _⟩
  · exact Complex.continuous_conj.comp h
  · exact h
theorem norm_entryValue_le (l : EntryLabel) (g : ComplexMatrix2.specialUnitary) : ‖entryValue l g‖ ≤ 1 := by
  have h : ‖(g : ComplexMatrix2) l.1 l.2.1‖ ≤ 1 :=
    entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1 _ _
  rcases l with ⟨i, j, _ | _⟩ <;> simpa [entryValue] using h
theorem continuous_wordMonomial (w : EntryLabelSequence) : Continuous (wordMonomial w) :=
  continuous_finsetProd _ fun i _ => continuous_entryValue (w.2 i)
theorem norm_wordMonomial_le (w : EntryLabelSequence) (g : ComplexMatrix2.specialUnitary) : ‖wordMonomial w g‖ ≤ 1 := by
  rw [wordMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_entryValue_le (w.2 i) g
theorem wordCoeff_nonneg {b : ℝ} (hb : 0 ≤ b) (w : EntryLabelSequence) : 0 ≤ wordCoeff b w := by
  unfold wordCoeff; positivity
theorem hasSum_wordCoeff_length (b : ℝ) (k : ℕ) : HasSum (fun t : Fin k → EntryLabel => wordCoeff b ⟨k, t⟩)
      ((2 * b) ^ k / (k.factorial : ℝ)) := by
  convert hasSum_fintype (fun t : Fin k → EntryLabel => wordCoeff b ⟨k, t⟩) using 1
  have card : Fintype.card (Fin k → EntryLabel) = 8 ^ k := by simp
  have two : 2 * b = 8 * (b / 4) := by ring
  simp only [wordCoeff, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; rw [two, mul_pow]
  push_cast; ring
theorem hasSum_wordCoeff {b : ℝ} (hb : 0 ≤ b) : HasSum (wordCoeff b) (Real.exp (2 * b)) := by
  rw [Real.exp_eq_exp_ℝ]; have total := NormedSpace.expSeries_div_hasSum_exp (2 * b)
  refine total.sigma_of_hasSum (hasSum_wordCoeff_length b)
    ((summable_sigma_of_nonneg (wordCoeff_nonneg hb)).mpr ⟨fun k => (hasSum_wordCoeff_length b k).summable, ?_⟩)
  simpa only [fun k => (hasSum_wordCoeff_length b k).tsum_eq] using total.summable
theorem norm_wordSummand_le {b : ℝ} (hb : 0 ≤ b) (w : EntryLabelSequence)
    (x : ComplexMatrix2.specialUnitary × ComplexMatrix2.specialUnitary) : ‖wordSummand b w x‖ ≤ wordCoeff b w := by
  have hc := wordCoeff_nonneg hb w
  rw [wordSummand, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, RCLike.norm_conj]
  exact (mul_le_of_le_one_right (mul_nonneg hc (norm_nonneg (wordMonomial w x.1))) (norm_wordMonomial_le w x.2)).trans
    (mul_le_of_le_one_right hc (norm_wordMonomial_le w x.1))
theorem sum_entryValue_mul_conj (g h : ComplexMatrix2.specialUnitary) :
    ∑ l : EntryLabel, entryValue l g * conj (entryValue l h) = ((2 * (ComplexMatrix2.fullTrace
        ((g * h⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2)).re : ℝ) : ℂ) := by
  have hmul : ((g * h⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2) =
      (g : ComplexMatrix2) * star (h : ComplexMatrix2) := rfl
  rw [← Complex.add_conj, hmul]
  simp [ComplexMatrix2.fullTrace, Matrix.trace, Matrix.mul_apply, Matrix.star_apply,
    Fintype.sum_prod_type, entryValue, Fin.sum_univ_two]
  ring
theorem hasSum_wordSummand {b : ℝ} (hb : 0 ≤ b) (x : ComplexMatrix2.specialUnitary × ComplexMatrix2.specialUnitary) :
    HasSum (fun w => wordSummand b w x) (weightAt b x) := by
  rw [weightAt, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).sigma_of_hasSum (fun k => ?_)
    (Summable.of_norm_bounded (hasSum_wordCoeff hb).summable (fun w => norm_wordSummand_le hb w x))
  change HasSum (fun t : Fin k → EntryLabel => wordSummand b ⟨k, t⟩ x) (((b / 2 * (ComplexMatrix2.fullTrace
      ((x.1 * x.2⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2)).re : ℝ) : ℂ) ^ k / (k.factorial : ℂ))
  convert hasSum_fintype (fun t : Fin k → EntryLabel => wordSummand b ⟨k, t⟩ x) using 1
  have split (t : Fin k → EntryLabel) : wordSummand b ⟨k, t⟩ x = ((b / 4 : ℂ) ^ k / (k.factorial : ℂ)) *
        ∏ i, (entryValue (t i) x.1 * conj (entryValue (t i) x.2)) := by
    simp only [wordSummand, wordCoeff, wordMonomial, map_prod, Finset.prod_mul_distrib]
    push_cast; ring
  simp only [split]
  rw [← Finset.mul_sum, ← Fintype.sum_pow (fun l : EntryLabel => entryValue l x.1 * conj (entryValue l x.2)) k,
    sum_entryValue_mul_conj]
  generalize (ComplexMatrix2.fullTrace
    ((x.1 * x.2⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2)).re = r
  rw [(show ((b / 2 * r : ℝ) : ℂ) = (b / 4 : ℂ) * ((2 * r : ℝ) : ℂ) from by
    push_cast
    ring), mul_pow]
  ring

open ComplexMatrix2 (specialUnitary)
variable {X : Type} [TopologicalSpace X]

def pairedWeight (g h : C(X,specialUnitary)) (b : ℝ) : C(X,ℂ) := ⟨fun x => weightAt b (g x, h x),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
        (continuous_subtype_val.comp (g.continuous.mul h.continuous.inv)).matrix_trace)))⟩

/-- Uniform summability for the same word expansion on a pair of continuous fields. -/
theorem hasSum_pairedWeight [CompactSpace X] {b : ℝ} (hb : 0 ≤ b) (g h : C(X,specialUnitary))
    {A : EntryLabelSequence → C(X,ℂ)} (hA : ∀ w x, A w x = wordSummand b w (g x, h x)) :
    HasSum A (pairedWeight g h b) := by
  have hs : Summable A := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) (hasSum_wordCoeff hb).summable
    refine (ContinuousMap.norm_le _ (wordCoeff_nonneg hb w)).2 fun x => ?_
    rw [hA]; exact norm_wordSummand_le hb w _
  suffices he : (∑' w, A w) = pairedWeight g h b from he ▸ hs.hasSum
  ext x; refine ((ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum).unique ?_
  change HasSum (fun w => A w x) (weightAt b (g x, h x))
  simp only [hA]; exact hasSum_wordSummand hb _
end YangMills.Construction.ReflectionPositivity.CrossingWeight
end
