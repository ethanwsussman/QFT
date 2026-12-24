import YangMills.Polymers.Chains.FloorOfTheChartFormProof
import YangMills.Polymers.Chains.StationaryRestrictedChains
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.BlockAverages.ColdInduction

variable {F : BlockFrame}
section
variable {S S' : Finset F.Cell}
section
open ColdStepAtMirrorFrames.CellEnergyKernels BlockLines
variable {a t r ρ : ℝ} {w y : F.Site F.depth → Fin 4 → imaginaryQuaternions}

theorem card_top_difference : ((innerBonds S F.top \ innerBonds S' F.top).card : ℝ) ≤ 8 * ((S \ S').card : ℝ) := by
  have sub : innerBonds S F.top \ innerBonds S' F.top ⊆ (S \ S').biUnion (fun y => bondsAtCell y) := by
    intro b hb; obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hb
    by_cases h : b.1 ∈ S'
    · have h' : b.1 + unitStep F.top b.2 ∉ S' := fun he =>
        hn (ChartCoordinates.mem_innerBonds (mem_sitesOfCells_top.mpr h) (mem_sitesOfCells_top.mpr he))
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨mem_sitesOfCells_top.mp h2, h'⟩,
        mem_bondsAtCell (Or.inr rfl)⟩
    · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨mem_sitesOfCells_top.mp h1, h⟩,
        mem_bondsAtCell (Or.inl rfl)⟩
  rw [mul_comm]
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ 8 fun y _ =>
    card_bondsAtCell_le y)

theorem charted_agree (V : F.GaugeField F.top) (h : ∀ b ∈ chordBonds S, w b.1 b.2 = y b.1 b.2) :
    AgreeOnBonds S F.depth (chartedField w V) (chartedField y V) := by
  rintro ⟨x,i⟩ hb; by_cases ht : IsAxialTreeBond (x,i)
  · simp only [chartedField, ht.1, ht, if_false, if_true]
  · simp only [chartedField, show w x i = y x i from h (x,i) (Finset.mem_filter.mpr ⟨hb, ht⟩)]

theorem energy_congr (hodd : Odd F.blockSide) (V : F.GaugeField F.top)
    (h : ∀ b ∈ chordBonds S, w b.1 b.2 = y b.1 b.2) : energy a t r S V w = energy a t r S V y := by
  have h' := charted_agree V h
  unfold energy; rw [value_congr hodd _ _ _ _ _ (Nat.le_succ F.depth) h']
  apply congrArg (fun u => value a t r S F.depth (chartedField y V) + a * u)
  have hc : ChartCoordinates.GaugeAgreeOnBonds S F.depth (chartedField w V) (chartedField y V) :=
    fun x i hx hx' => h' (x,i) (ChartCoordinates.mem_innerBonds hx hx')
  refine Finset.sum_congr rfl fun c hc' => ?_
  simp only [blockFit, ChartCoordinates.contourAverage_congr hodd le_rfl hc hc']


theorem energy_difference {C z : ℝ} (ha : 0 ≤ a) (hsub : S' ⊆ S) {V : F.GaugeField F.top}
    (hv : |value a t r S F.depth (chartedField w V) - value a t r S' F.depth (chartedField w V)| ≤
      C * z ^ 2 * ((S \ S').card : ℝ))
    (hb : ∀ b, blockFit (chartedField w V) V b ≤ (15 * F.blockSide * z) ^ 2) :
    |energy a t r S V w - energy a t r S' V w| ≤
      (C + 8 * a * (15 * F.blockSide) ^ 2) * z ^ 2 * ((S \ S').card : ℝ) := by
  let D := innerBonds S F.top \ innerBonds S' F.top
  let f := blockFit (chartedField w V) V
  have hi : ∑ b ∈ D, f b ≤ 8 * ((S \ S').card : ℝ) * (15 * F.blockSide * z)^2 := by
    refine (Finset.sum_le_sum fun b (_ : b ∈ D) => hb b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card_top_difference (sq_nonneg _)
  have h0 : 0 ≤ ∑ b ∈ D, f b := Finset.sum_nonneg fun b _ => MinimalChain.blockFit_nonneg _ _ _
  have he : energy a t r S V w - energy a t r S' V w =
      (value a t r S F.depth (chartedField w V) - value a t r S' F.depth (chartedField w V)) + a * ∑ b ∈ D, f b := by
    unfold energy; rw [← Finset.sum_sdiff (innerBonds_mono hsub F.top) (f := f)]; ring
  refine he.symm ▸ (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (mul_nonneg ha h0)]
  exact (add_le_add hv (mul_le_mul_of_nonneg_left hi ha)).trans (le_of_eq (by ring))
end
variable {V : F.GaugeField F.top} {a t r ρ κ η : ℝ} {w y : F.Site F.depth → Fin 4 → imaginaryQuaternions}

theorem energy_segment_restrict (hodd : Odd F.blockSide) (hsub : S' ⊆ S) (hf : Floor a t r ρ κ S' V)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4) (ht : 1000 * ρ ^ 2 ≤ t) (hw : SupportedOnChords S' w)
    (hby : ∀ b : F.Site F.depth × Fin 4, ‖y b.1 b.2‖ ≤ ρ) (hbw : ∀ b ∈ chordBonds S', ‖w b.1 b.2‖ ≤ ρ)
    (hcy : IsCold S F.depth (t/8) (chartedField y V)) (hcw : IsCold S' F.depth t (chartedField w V)) (hη : η ∈ Set.Icc
    (0 : ℝ) 1) : energy a t r S' V ((1-η) • y + η • w) ≤ (1-η) * energy a t r S' V y + η * energy a t r S' V w := by
  let y' := fun x i => if (x,i) ∈ chordBonds S' then y x i else 0
  have hy : SupportedOnChords S' y' := fun b hb => if_neg hb
  have he : ∀ b ∈ chordBonds S', y' b.1 b.2 = y b.1 b.2 := fun b hb => if_pos hb
  have hc : IsCold S' F.depth (t/8) (chartedField y' V) := fun p hp => by
    unfold plaquetteDefect; rw [ChartOverTop.plaquetteHolonomy_congr S' _ _ (charted_agree V he) _ hp]
    exact hcy p (BlockLines.innerPlaquettes_mono hsub hp)
  have he' : ∀ b ∈ chordBonds S', ((1-η) • y' + η • w) b.1 b.2 = ((1-η) • y + η • w) b.1 b.2 :=
    fun b hb => by simp only [Pi.add_apply, Pi.smul_apply, he b hb]
  rw [← energy_congr hodd V he', ← energy_congr hodd V he]
  by_cases h : w = y'
  · rw [h, ← add_smul, sub_add_cancel, one_smul, ← add_mul, sub_add_cancel, one_mul]
  have hby' (b) (hb : b ∈ chordBonds S') : ‖y' b.1 b.2‖ ≤ ρ := by rw [he b hb]; exact hby b
  have hstrict := strict_energy_segment hf hκ hw hy hbw hby' (fun _ hu =>
    cold_line hρ' ht (fun b _ => bound_total hw hρ.le hbw b)
      (fun b _ => bound_total hy hρ.le hby' b) hcw hc hu) h
  have hl := hstrict.convexOn.2 (Set.right_mem_Icc.mpr zero_le_one)
    (Set.left_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel _ _)
  change energy a t r S' V (w + ((1-η)*1 + η*0) • (y'-w)) ≤
    (1-η) * energy a t r S' V (w + (1:ℝ) • (y'-w)) + η * energy a t r S' V (w + (0:ℝ) • (y'-w)) at hl
  rw [show w + ((1-η)*1 + η*0) • (y'-w) = (1-η) • y' + η • w by module] at hl
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using hl

theorem norm_sub_re_le (q : ℍ[ℝ]) : ‖q‖ - q.re ≤ ‖q - 1‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_one, Quaternion.inner_def, star_one, mul_one]
  linarith only [sq_nonneg (‖q‖ - 1), quaternion_re_le_norm q]

theorem chart_fit_le (hodd : Odd F.blockSide) (hamb : IsAdmissibleAmbient F) {V : F.GaugeField F.top}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hb : ∀ b : F.Site F.depth × Fin 4,
    ‖w b.1 b.2‖ ≤ ρ) (c : F.Site F.top × Fin 4) : blockFit (chartedField w V) V c ≤ (15 * F.blockSide * ρ)^2 := by
  rcases c with ⟨y,i⟩
  let g : ℍ[ℝ] := (((V y i)⁻¹ : UnitQuaternion) : ℍ[ℝ])
  let H := contourAverage (chartedField w V) (y,i)
  have h1 : ‖H * g - 1‖ ≤ 15 * F.blockSide * ρ := by
    let f := fun (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) =>
      ((pathHolonomy (chartedField w V) (refineSite y) (bondContour F.blockSide h π i) :
        UnitQuaternion) : ℍ[ℝ]) * g
    have he : H * g = NearBlockMean.cubePermMean F.blockSide f := by
      simp only [H, contourAverage, f, NearBlockMean.cubePermMean, smul_mul_assoc, Finset.sum_mul]
    refine he.symm ▸ NearBlockMean.norm_mean_sub_const_le hodd f 1 fun h hh π => ?_
    exact (ChartFit.bondContour_near hodd (ChartFloor.add_unitStep_ne hamb) V hρ0 (fun b _ => hb b) y i π hh).trans
      (by gcongr; norm_num)
  have hi := (norm_sub_re_le (H*g)).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  rwa [norm_mul, show ‖g‖ = 1 from norm_coe_unitQuaternion _, mul_one] at hi

private theorem choose_step {ρ t σ D ε : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hσ : 0 < σ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 25 * (η * ρ) ≤ ρ ∧ 25 * (η * ρ) ≤ t/8 ∧
      25 * (η * ρ) ≤ σ ∧ 2 * (D * (25 * (η * ρ)) ^ 2) ≤ η * ε := by
  let η := min (min (1/25) (t/(200*ρ))) (min (σ/(25*ρ)) (ε/(1250*D*ρ^2)))
  have hη : 0 < η := by unfold η; positivity
  have h := (le_min_iff.mp (le_rfl : η ≤ η))
  obtain ⟨h1, h2⟩ := le_min_iff.mp h.1
  obtain ⟨h3, h4⟩ := le_min_iff.mp h.2; rw [le_div_iff₀ (by positivity)] at h2 h3 h4
  exact ⟨η, hη, by linarith, by nlinarith, by linarith, by linarith,
    by linarith [mul_le_mul_of_nonneg_left h4 hη.le]⟩

private theorem segment_cost {A A' B B' W E η ε n : ℝ}
    (h0 : 0 < η) (h1 : η ≤ 1) (hn : 0 ≤ n) (hE : 0 ≤ E) (hε : 2 * E ≤ η * ε)
    (ha : |A - A'| ≤ E*n) (hb : |B - B'| ≤ E*n) (hAB : A ≤ B) (hw : B' ≤ (1-η) * A' + η * W) : A ≤ W + ε * n := by
  have hA : A' - A ≤ E*n := by rw [abs_sub_comm] at ha; exact (le_abs_self _).trans ha
  have hB := (le_abs_self _).trans hb; apply le_of_mul_le_mul_left _ h0
  linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_right hε hn,
    mul_nonneg h0.le (mul_nonneg hE hn)]

theorem energy_compare {L : ℕ} (hodd : Odd L) {a t r C σ ρ κ ε : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hσ : 0 < σ) (hρ : 0 < ρ) (hκ : 0 < κ) (hε : 0 < ε)
    (hρ' : ρ ≤ 1 / 4) (ht : 1000 * ρ ^ 2 ≤ t) :
    ∃ s : ℝ, 0 < s ∧ ∀ (F : BlockFrame) (S S' : Finset F.Cell) (V : F.GaugeField F.top)
      (y w : F.Site F.depth → Fin 4 → imaginaryQuaternions),
      F.blockSide = L → IsAdmissibleAmbient F → S' ⊆ S → SupportedOnChords S y → SupportedOnChords S' w →
      (∀ b ∈ chordBonds S, ‖y b.1 b.2‖ ≤ s) → (∀ b ∈ chordBonds S', ‖w b.1 b.2‖ ≤ ρ) →
      IsCold S F.depth s (chartedField y V) → IsCold S' F.depth t (chartedField w V) →
      Floor a t r ρ κ S' V → Floor a t r ρ κ S V →
      (∀ d, SupportedOnChords S d → HasDerivAt (fun u => energy a t r S V (chartLineShift y d u)) 0 0) →
      (∀ z W, 0 < z → z ≤ σ → IsCold S F.depth z W →
        |value a t r S F.depth W - value a t r S' F.depth W| ≤ C * z ^ 2 * ((S \ S').card : ℝ)) →
      energy a t r S V y ≤ energy a t r S' V w + ε * ((S \ S').card : ℝ) := by
  let D := C + 8 * a * (15 * L)^2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨η, hη, hη1, hzρ, hzt, hzσ, hstep⟩ := choose_step hρ (lt_of_lt_of_le (by positivity) ht) hσ hD hε
  let s := η * ρ; let z := 25 * s
  have hs : 0 < s := mul_pos hη hρ
  have hz : 0 < z := by unfold z; positivity
  have hsz : s ≤ z := by unfold z; linarith
  have hη' : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hη.le,hη1⟩
  refine ⟨s, hs, ?_⟩; intro F S S' V y w hFL hamb hsub hy hw hby hbw hcy hcw hf' hf h0 hv
  have hoddF : Odd F.blockSide := hFL.symm ▸ hodd
  have hb := bound_total hy hs.le hby
  have hb' := bound_total hw hρ.le hbw
  have hY (b : F.Site F.depth × Fin 4) : ‖y b.1 b.2‖ ≤ ρ := (hb b).trans (hsz.trans hzρ)
  let Y := (1-η) • y + η • w
  have hwS : SupportedOnChords S w := fun b h => hw b fun hb => h
    (Finset.mem_filter.mpr ⟨BlockLines.innerBonds_mono hsub _ (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩)
  have hsY : SupportedOnChords S Y := fun b h => by simp [Y, hy b h, hwS b h]
  have hbY (b : F.Site F.depth × Fin 4) : ‖Y b.1 b.2‖ ≤ z := by
    refine (norm_add_le _ _).trans ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1), Real.norm_of_nonneg hη.le]
    have h1 := mul_le_mul_of_nonneg_left (hb b) (sub_nonneg.mpr hη1)
    have h2 : η * ‖w b.1 b.2‖ ≤ s := mul_le_mul_of_nonneg_left (hb' b) hη.le
    unfold z; linarith [mul_nonneg hη.le hs.le]
  have hcY : IsCold S F.depth z (chartedField Y V) := by
    have hc := cold_near_line hρ' (fun b _ => hY b) (fun b _ => hb' b) hcy hη'
    rwa [show s + η * (24 * ρ) = z by unfold z s; ring] at hc
  have hcy' : IsCold S F.depth (t/8) (chartedField y V) := fun p hp => (hcy p hp).trans_le (hsz.trans hzt)
  have hmin : energy a t r S V y ≤ energy a t r S V Y := by
    by_cases h : y = Y
    · rw [h]
    have hd : SupportedOnChords S (Y-y) := fun b hb => by simp [hsY b hb, hy b hb]
    exact (strict_energy hf hκ hy hsY (fun b _ => hY b) (fun b _ => (hbY b).trans hzρ)
      (fun _ hu => cold_line hρ' ht (fun b _ => hY b) (fun b _ => (hbY b).trans hzρ)
        (fun p hp => (hcy' p hp).trans_le (by linarith)) (fun p hp => (hcY p hp).trans_le hzt) hu)
      (h0 _ hd) h).le
  have hseg := energy_segment_restrict hoddF hsub hf' hκ hρ hρ' ht hw hY hbw hcy' hcw hη'
  have hd (W : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (hWB : ∀ b : F.Site F.depth × Fin 4, ‖W b.1 b.2‖ ≤ z) (hWC : IsCold S F.depth z (chartedField W V)) :
      |energy a t r S V W - energy a t r S' V W| ≤ D * z ^ 2 * ((S \ S').card : ℝ) := by
    have h := energy_difference ha.le hsub (hv z _ hz hzσ hWC) (chart_fit_le hoddF hamb hz.le hWB)
    rwa [hFL] at h
  exact segment_cost hη hη1 (by positivity) (by positivity) hstep
    (hd y (fun b => (hb b).trans hsz) (fun p hp => (hcy p hp).trans_le hsz)) (hd Y hbY hcY) hmin hseg

end

def Vertex (S : Finset F.Cell) : Prop := ∀ z : F.Cell, ∃ e : Fin 4 → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∀ a b : Fin 4 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
    (∀ i, 0 ≤ e i * (b i - a i)) → z + siteOfCoords F.top a ∈ S → z + siteOfCoords F.top b ∈ S
namespace Trimming
abbrev V := Fin 4 → ℤ
def bit (a : V) := ∀ i, 0 ≤ a i ∧ a i ≤ 1
def lift (z : F.Cell) (a : V) : F.Cell := z + siteOfCoords F.top a
lemma lift_add (z : F.Cell) (a b : V) : lift (lift z a) b = lift z (a+b) := by
  simp [lift,add_assoc,BlockLines.siteOfCoords_add_fun]; rfl
def parity {n : ℕ} (z : ZMod n) : ℤ := if (ZMod.cast z : ℤ) % 2 = 0 then 1 else -1
lemma parity_sign {n : ℕ} (z : ZMod n) : parity z = 1 ∨ parity z = -1 := by unfold parity; split <;> simp
lemma parity_three {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) (z : ZMod n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    parity z = s ∨ parity (z + 1) = s ∨ parity (z + 1 + 1) = s := by
  have one : (ZMod.cast (1 : ZMod n) : ℤ) = 1 := by
    rw [← Int.cast_one (R := ZMod n), ZMod.coe_intCast]; rcases hn with rfl|hn
    · simp
    · exact Int.emod_eq_of_lt (by decide) (by omega)
  have e := ZMod.cast_add_eq_ite z 1
  have f := ZMod.cast_add_eq_ite (z+1) 1; rw [one] at e f
  have h : (n : ℤ) = 0 ∨ (ZMod.cast z : ℤ) < n := by
    rcases hn with rfl|hn
    · simp
    · let : NeZero n := ⟨by omega⟩
      right; rw [ZMod.cast_eq_val]; exact_mod_cast ZMod.val_lt z
  unfold parity
  split_ifs at e f ⊢ <;> omega
def gate (z : F.Cell) (d : V) (i : Fin 4) (k : ℤ) :=
  parity (z i + ((d i * k + min (d i) 0 : ℤ) : ZMod (F.period F.top i)))
lemma gate_near (hf : IsAdmissibleAmbient F) (z : F.Cell) {d : V} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (i : Fin 4) (k s : ℤ) (hs : s = 1 ∨ s = -1) : ∃ b, k ≤ b ∧ b ≤ k + 2 ∧ gate z d i b = s := by
  have hn : F.period F.top i = 0 ∨ 2 ≤ F.period F.top i := by
    rw [F.top_period_eq_extent]; rcases hf with hf|hf
    · exact .inl (hf i)
    · exact .inr ((show 2 ≤ 64 by decide).trans (hf i))
  suffices h : gate z d i k = s ∨ gate z d i (k+1) = s ∨ gate z d i (k+2) = s by
    rcases h with h|h|h
    · exact ⟨_, le_rfl, by omega, h⟩
    · exact ⟨k+1, by omega, by omega, h⟩
    · exact ⟨k+2, by omega, le_rfl, h⟩
  unfold gate; rcases hd i with he|he
  · rw [he]; have hp := parity_three hn (z i + k) s hs
    simp only [one_mul, show min (1:ℤ) 0 = 0 by decide, add_zero, Int.cast_add, Int.cast_one,
      Int.cast_ofNat, ← add_assoc]
    rcases hp with hp|hp|hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · right; right; convert hp using 2; ring
  · rw [he, neg_one_mul, neg_one_mul, neg_one_mul, show min (-1:ℤ) 0 = -1 by decide]
    have hp := parity_three hn (z i + ((-(k+2) + -1 : ℤ) : ZMod (F.period F.top i))) s hs
    rcases hp with hp|hp|hp
    · exact .inr (.inr hp)
    · right; left; convert hp using 2; push_cast; ring
    · left; convert hp using 2; push_cast; ring
def Edge (a b : V) (i : Fin 4) := bit a ∧ bit b ∧ a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j
-- At a vertex an existing boundary fixes the sign. Otherwise alternate by parity.
def Witness (S : Finset F.Cell) (z : F.Cell) (i : Fin 4) (s : ℤ) :=
  ∃ a b, Edge a b i ∧ b i - a i = s ∧ lift z a ∈ S ∧ lift z b ∉ S
def Step (S : Finset F.Cell) (x y : F.Cell) := ∃ (z : F.Cell) (a b : V) (i : Fin 4), Edge a b i ∧
    lift z a = x ∧ lift z b = y ∧ (parity (z i) = b i - a i ∨ Witness S z i (b i - a i))
lemma vertex_edges (T : Finset F.Cell) (h : ∀ (z : F.Cell), ∃ e : V, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ (a b : V) (i : Fin 4), Edge a b i → 0 ≤ e i * (b i - a i) → lift z a ∈ T → lift z b ∈ T) :
    Vertex T := fun z => by
  obtain ⟨e, he, ht⟩ := h z; refine ⟨e, he, fun a b ha hb hdir h0 => ?_⟩
  suffices ∀ A : Finset (Fin 4), lift z (fun i => if i ∈ A then b i else a i) ∈ T by
    simpa [lift] using this Finset.univ
  intro A
  induction A using Finset.induction with
  | empty => simpa [lift] using h0
  | @insert i A hi ih =>
    let c := fun j => if j ∈ A then b j else a j
    let f := fun j => if j ∈ insert i A then b j else a j
    have ci : c i = a i := by simp [c,hi]
    have fi : f i = b i := by simp [f]
    have eq (j) (hj : j ≠ i) : c j = f j := by simp [c,f,hj]
    change lift z f ∈ T; by_cases hic : c i = f i
    · rw [← show c = f from funext fun j => if h : j = i then h.symm ▸ hic else eq j h]; exact ih
    · refine ht c f i ⟨?_,?_,hic,eq⟩ (by rw [ci,fi]; exact hdir i) ih
      · intro j; dsimp [c]; split; exact hb j; exact ha j
      · intro j; dsimp [f]; split; exact hb j; exact ha j
lemma vertex_step (S T : Finset F.Cell) (hS : IsOrthantRegular S 1024) (hT : T ⊆ S)
    (h : ∀ x ∈ T, ∀ y ∈ S, Step S y x → y ∈ T) : Vertex T := by
  apply vertex_edges; intro z; obtain ⟨e, he, hr⟩ := hS z
  have no (i : Fin 4) : ¬ Witness S z i (e i) := by
    rintro ⟨a,b,⟨ha,hb,_,hab⟩,eq,h1,h2⟩; apply h2
    have hd : cellSupDist (lift z a) z ≤ 1024 :=
      BlockWeights.cellSupDist_add_siteOfCoords_le _ _ fun j => by have := ha j; rw [abs_le]; omega
    have t := hr _ h1 hd (b-a) (fun j => by
      simp only [Pi.sub_apply]; by_cases hj : j = i
      · subst j; rw [eq]; exact mul_self_nonneg _
      · simp [hab j hj]) (fun j => by simp only [Pi.sub_apply]; have := ha j; have := hb j; rw [abs_le]; omega)
    change lift (lift z a) (b-a) ∈ S at t; rwa [lift_add, add_sub_cancel] at t
  let g := fun i => if Witness S z i (-e i) then e i else -parity (z i)
  have hsign (i) : g i = 1 ∨ g i = -1 := by
    unfold g
    have := he i; have := parity_sign (z i)
    split <;> omega
  refine ⟨g, hsign, fun a b i he' hdir hx => ?_⟩
  · obtain ⟨ha,hb,hne,hab⟩ := he'
    have hi := ha i; have hj := hb i
    have hg : g i = b i - a i := by
      rcases hsign i with hsign|hsign <;> rw [hsign] at hdir ⊢ <;> simp only [one_mul, neg_one_mul] at hdir <;> omega
    have hy : lift z b ∈ S := by
      by_contra hc; have hw : Witness S z i (b i - a i) := ⟨a,b,⟨ha,hb,hne,hab⟩,rfl,hT hx,hc⟩
      have hsne : b i - a i ≠ e i := fun hh => no i (hh ▸ hw)
      rw [show b i - a i = -e i by have := he i; omega] at hw
      rw [show g i = e i from if_pos hw] at hg; omega
    refine h _ hx _ hy ⟨z,b,a,i,⟨hb,ha,hne.symm,fun j hj => (hab j hj).symm⟩,rfl,rfl,?_⟩
    unfold g at hg; split at hg
    · right; rwa [show a i - b i = -e i by omega]
    · left; omega
variable {z : F.Cell} {d : V} {S : Finset F.Cell}
def pos (z : F.Cell) (d x : V) : F.Cell := lift z (d*x)
def Down (S : Finset F.Cell) (z : F.Cell) (d : V) :=
  ∀ x y : V, (∀ i, -500 ≤ x i ∧ x i ≤ y i ∧ y i ≤ 500) → pos z d y ∈ S → pos z d x ∈ S
lemma down_exists (hS : IsOrthantRegular S 1024) (z : F.Cell) : ∃ d : V, (∀ i, d i = 1 ∨ d i = -1) ∧ Down S z d := by
  obtain ⟨e,he,h⟩ := hS z
  refine ⟨-e,fun i => by simp only [Pi.neg_apply]; have := he i; omega,fun x y hxy hy => ?_⟩
  have hd : cellSupDist (pos z (-e) y) z ≤ 1024 := by
    apply BlockWeights.cellSupDist_add_siteOfCoords_le
    intro i; simp only [Pi.mul_apply,Pi.neg_apply]
    have := hxy i
    rcases he i with h|h <;> simp only [h,neg_neg,neg_one_mul,one_mul,abs_le] <;> omega
  have hh := h _ hy hd ((-e)*x - (-e)*y) (fun i => by
    have := hxy i
    rcases he i with h|h <;> simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,h,neg_neg,one_mul,neg_one_mul] <;> omega)
    (fun i => by
      have := hxy i
      rcases he i with h|h <;> simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,h,neg_neg,one_mul,neg_one_mul,abs_le] <;> omega)
  change lift (lift z (-e*y)) (-e*x - -e*y) ∈ S at hh; rwa [lift_add, add_sub_cancel] at hh
def offsets (i : Fin 4) : Finset V := Fintype.piFinset fun j => if j = i then {0} else Finset.Icc (-3 : ℤ) 1
lemma card_offsets (i : Fin 4) : (offsets i).card = 125 := by
  rw [offsets, Fintype.card_piFinset]
  fin_cases i <;> norm_num [Fin.prod_univ_four,Int.card_Icc_of_le]
lemma mem_offsets {u : V} (i : Fin 4) : u ∈ offsets i ↔ u i = 0 ∧ ∀ j, -3 ≤ u j ∧ u j ≤ 1 := by
  simp only [offsets,Fintype.mem_piFinset]; refine ⟨fun h => ?_, ?_⟩
  · have hi : u i = 0 := by simpa using h i
    refine ⟨hi, fun j => ?_⟩; by_cases hj : j = i
    · subst j; omega
    · simpa [hj] using h j
  · rintro ⟨hi,h⟩ j; by_cases hj : j = i
    · simp [hj,hi]
    · simpa [hj] using h j
def free (S : Finset F.Cell) (z : F.Cell) (d m : V) (i : Fin 4) := (offsets i).filter fun u => pos z d (m + u) ∉ S
-- x is a lifted path position, m its running coordinatewise maximum.
-- Parity limits backward drift to two. Each forced forward crossing beyond
-- a parity barrier adds a missing face site to free, which has at most 125 sites.
def State (S : Finset F.Cell) (z : F.Cell) (d x m : V) := ∀ i, 0 ≤ m i ∧ x i ≤ m i ∧ (∃ b, m i ≤ b +
    3 ∧ b < x i ∧ gate z d i b = d i) ∧ (∃ c, m i ≤ c ∧ c ≤ 3 * ((free S z d m i).card : ℤ) + 2 ∧ gate z d i c = -d i)
lemma State.bounds {x m : V} (h : State S z d x m) (i : Fin 4) : 0 ≤ m i ∧ m i - 2 ≤ x i ∧ x i ≤ m i ∧ m i ≤ 377 := by
  obtain ⟨h₁,h₂,⟨_,h₃,h₄,_⟩,⟨_,h₅,h₆,_⟩⟩ := h i
  have hcard : (free S z d m i).card ≤ 125 := (Finset.card_filter_le ..).trans (card_offsets i).le; omega
lemma State.start (S : Finset F.Cell) (z : F.Cell) (hf : IsAdmissibleAmbient F)
    (hd : ∀ i, d i = 1 ∨ d i = -1) : State S z d 0 0 := by
  intro i; simp only [Pi.zero_apply]
  obtain ⟨u,h₁,h₂,h₃⟩ := gate_near hf z hd i (-3) (d i) (hd i)
  obtain ⟨v,h₄,h₅,h₆⟩ := gate_near hf z hd i 0 (-d i) (by have := hd i; omega)
  exact ⟨le_rfl,le_rfl,⟨u,by omega,by omega,h₃⟩,⟨v,h₄,by omega,h₆⟩⟩
lemma shift (z : F.Cell) {d : V} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (x : V) {p : F.Cell} {a : V} (ha : lift p a = pos z d x) (b : V) : lift p b = pos z d (x + d*(b-a)) := by
  calc
    lift p b = lift (lift p a) (b-a) := by rw [lift_add,add_sub_cancel]
    _ = _ := by rw [ha]; unfold pos; rw [lift_add]; congr 1; funext i; simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]; rcases hd i with h|h <;> rw [h] <;> ring
lemma relstep {x m : V} (h : State S z d x m) (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : Down S z d) {p : F.Cell}
    (st : Step S (pos z d x) p) : ∃ y : V, p = pos z d y ∧ (∀ j, x j - 1 ≤ y j ∧ y j ≤ x j + 1) ∧ ∀ i, (y i < x i →
    gate z d i (y i) = -d i) ∧ (x i < y i → gate z d i (x i) = d i ∨ ∃ r t : V, (∀ j, x j - 1 ≤ r j ∧ r j ≤ x j + 1) ∧
    r i = x i ∧ t i = y i ∧ (∀ j, j ≠ i → t j = r j) ∧ pos z d r ∈ S ∧ pos z d t ∉ S) := by
  obtain ⟨w,a,b,k,⟨ha,hb,hne,hab⟩,h₀,rfl,hor⟩ := st
  let y := x+d*(b-a)
  have hy (j) : y j = x j + d j * (b j - a j) := rfl
  have bd (v : V) (hv : bit v) (j) : x j - 1 ≤ (x+d*(v-a)) j ∧ (x+d*(v-a)) j ≤ x j + 1 := by
    have := ha j; have := hv j
    rcases hd j with hj|hj <;> simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,hj,neg_one_mul,one_mul] <;> omega
  refine ⟨y,shift z hd x h₀ b,bd b hb,fun i => ?_⟩; by_cases hi : i = k
  case neg =>
    have he : y i = x i := by rw [hy,hab i hi]; simp
    exact ⟨by omega,fun h => False.elim (by omega)⟩
  subst i
  have hk := ha k; have hk' := hb k; have hky := hy k
  have hw : w k = z k + ((d k * x k - a k : ℤ) : ZMod (F.period F.top k)) := by
    have t := congrFun h₀ k; simp only [lift,pos,siteOfCoords,Pi.add_apply,Pi.mul_apply] at t
    simpa only [Int.cast_sub, ← add_sub_assoc] using eq_sub_of_add_eq t
  rcases hor with he|⟨v,u,⟨hv,hu,_,hvu⟩,he,hv',hu'⟩
  · refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have heq : b k - a k = -d k ∧ d k * y k + min (d k) 0 = d k * x k - a k := by
        rcases hd k with hh|hh <;> rw [hh] at hky ⊢ <;> simp only [neg_one_mul,one_mul] at hky ⊢ <;> omega
      unfold gate; rw [heq.2,← hw,he,heq.1]
    · have heq : b k - a k = d k ∧ d k * x k + min (d k) 0 = d k * x k - a k := by
        rcases hd k with hh|hh <;> rw [hh] at hky ⊢ <;> simp only [neg_one_mul,one_mul] at hky ⊢ <;> omega
      left; unfold gate; rw [heq.2,← hw,he,heq.1]
  · let r := x + d*(v-a); let t := x + d*(u-a)
    have hr : r k = x k := by
      have eq : v k = a k := by have := hv k; have := hu k; omega
      simp [r,eq]
    have ht : t k = y k := by
      have eq : u k = b k := by have := hv k; have := hu k; omega
      simp [t,y,eq]
    have htr (j) (hj : j ≠ k) : t j = r j := by simp [r,t,hvu j hj]
    rw [shift z hd x h₀] at hv' hu'
    refine ⟨fun hlt => False.elim (hu' (hs t r ?_ hv')), fun _ => .inr ⟨r,t,bd v hv,hr,ht,htr,hv',hu'⟩⟩
    intro j; have := h.bounds j
    have hvj : x j - 1 ≤ r j ∧ r j ≤ x j + 1 := bd _ hv j
    have huj : x j - 1 ≤ t j ∧ t j ≤ x j + 1 := bd _ hu j
    by_cases hj : j = k
    · subst j; omega
    · have := htr j hj; omega
lemma State.step {x m : V} (h : State S z d x m) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hs : Down S z d) (hf : IsAdmissibleAmbient F) {p : F.Cell} (st : Step S (pos z d x) p) :
    ∃ y n, p = pos z d y ∧ State S z d y n := by
  obtain ⟨y,rfl,hy,hstep⟩ := relstep h hd hs st
  let n := fun i => max (m i) (y i)
  have hn (i) : m i ≤ n i ∧ n i ≤ m i + 1 ∧ y i ≤ n i := by
    have := h.bounds i; have := hy i; unfold n; omega
  refine ⟨y,n,rfl,fun i => ?_⟩; have hb := h.bounds i
  have hni := hn i; have hyi := hy i
  have hnd : d i ≠ -d i := by have := hd i; omega
  obtain ⟨_,_,⟨b,hb₁,hb₂,hb₃⟩,⟨c,hc₁,hc₂,hc₃⟩⟩ := h i
  have hsub : free S z d m i ⊆ free S z d n i := fun {u} hu => by
    obtain ⟨hu,hnot⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨hu, fun h' => hnot (hs _ _ (fun j => ?_) h')⟩
    have := (mem_offsets i |>.mp hu).2 j
    have := hn j; have := h.bounds j
    simp only [Pi.add_apply]; omega
  refine ⟨by omega,by omega,?_,?_⟩
  · by_cases hi : m i < n i
    · obtain ⟨v,hv₁,hv₂,hv₃⟩ := gate_near hf z hd i (n i-3) (d i) (hd i)
      have : n i = max (m i) (y i) := rfl
      exact ⟨v,by omega, by omega,hv₃⟩
    · refine ⟨b,by omega,?_,hb₃⟩; by_contra hc
      have hg := (hstep i).1 (by omega)
      rw [show y i = b by omega,hb₃] at hg; exact hnd hg
  · by_cases hi : n i ≤ c
    · exact ⟨c,hi,by have := Finset.card_le_card hsub; omega,hc₃⟩
    have hnx : n i = max (m i) (y i) := rfl; have hxc : x i = c := by omega
    rcases (hstep i).2 (by omega) with hgate|⟨r,t,hr,hri,hti,htr,hr',ht'⟩
    · rw [hxc,hc₃] at hgate; exact (hnd hgate.symm).elim
    have hlt : (free S z d m i).card < (free S z d n i).card := by
      apply Finset.card_lt_card; refine ⟨hsub,fun hback => ?_⟩
      have huv : r - m ∈ offsets i := by
        rw [mem_offsets]; simp only [Pi.sub_apply]
        exact ⟨by omega,fun j => by have := hr j; have := h.bounds j; omega⟩
      have hn' : pos z d (n + (r-m)) ∉ S := by
        refine fun h' => ht' (hs _ _ (fun j => ?_) h')
        have := h.bounds j; have := hr j; have := hn j
        simp only [Pi.add_apply, Pi.sub_apply]; by_cases hj : j = i
        · subst j; omega
        · rw [htr j hj]; omega
      have hnot := (Finset.mem_filter.1 (hback (Finset.mem_filter.2 ⟨huv,hn'⟩))).2
      rw [add_sub_cancel] at hnot; exact hnot hr'
    obtain ⟨v,hv₁,hv₂,hv₃⟩ := gate_near hf z hd i (n i) (-d i) (by have := hd i; omega)
    exact ⟨v,hv₁,by omega,hv₃⟩
lemma short (hS : IsOrthantRegular S 1024) (hf : IsAdmissibleAmbient F) {p : F.Cell}
    (h : Relation.ReflTransGen (Step S) z p) : cellSupDist p z ≤ 1024 := by
  obtain ⟨d,hd,hs⟩ := down_exists hS z
  have : ∃ x m, p = pos z d x ∧ State S z d x m := by
    induction h with
    | refl => exact ⟨0,0,by simp [pos,lift,siteOfCoords,funext_iff],State.start S z hf hd⟩
    | tail _ st ih =>
      obtain ⟨x,m,rfl,h⟩ := ih; exact h.step hd hs hf st
  obtain ⟨x,m,rfl,hstate⟩ := this; apply BlockWeights.cellSupDist_add_siteOfCoords_le
  intro i; have := hstate.bounds i
  rcases hd i with he|he <;> simp only [Pi.mul_apply,he,neg_one_mul,one_mul,abs_le] <;> omega
end Trimming
open Trimming
theorem thinning (F : BlockFrame) (h : IsAdmissibleAmbient F) (S D : Finset F.Cell)
    (hS : IsOrthantRegular S 1024) (_hD : D ⊆ S) : ∃ T ⊆ D, Vertex T ∧ (S \ T).card ≤ 2049 ^ 4 * (S \ D).card := by
  let T := S.filter (fun y => ¬ ∃ x ∈ S \ D, Relation.ReflTransGen (Step S) x y)
  refine ⟨T,fun y hy => ?_,vertex_step S T hS (Finset.filter_subset _ _) (@fun x hx y hy st => ?_),?_⟩
  · obtain ⟨hy,hn⟩ := Finset.mem_filter.1 hy
    by_contra h'; exact hn ⟨y,Finset.mem_sdiff.2 ⟨hy,h'⟩,.refl⟩
  · refine Finset.mem_filter.2 ⟨hy,?_⟩; exact fun ⟨z,hz,t⟩ => (Finset.mem_filter.1 hx).2 ⟨z,hz,t.tail st⟩
  · let near := fun x : F.Cell => S.filter (fun y => cellSupDist y x ≤ 1024)
    have sub : S \ T ⊆ (S \ D).biUnion near := fun {y} hy => by
      obtain ⟨hy,hny⟩ := Finset.mem_sdiff.1 hy
      have hex : ∃ x ∈ S \ D, Relation.ReflTransGen (Step S) x y := by
        by_contra hn; exact hny (Finset.mem_filter.2 ⟨hy,hn⟩)
      obtain ⟨x,hx,t⟩ := hex; exact Finset.mem_biUnion.2 ⟨x,hx,Finset.mem_filter.2 ⟨hy,short hS h t⟩⟩
    rw [mul_comm]
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      BlockLines.card_le_of_cellSupDist_le x 1024 (near x) fun _ hy => (Finset.mem_filter.1 hy).2)

open ColdFieldSecondVariation in
variable {L t : ℕ} {side : Fin 4 → ℕ} in
theorem regularBelow (hodd : Odd L) (hL : 8192 ≤ L)
    (S : Finset (frameAbove L t side).Cell) (hS : Vertex S) : IsOrthantRegular (cellsBelow S) 1024 := by
  let l : ℤ := ((L : ℤ) - 1) / 2
  let C := frameAbove L t side; let B := frameBelow L t side
  have hpos : 0 < (L : ℤ) := by omega
  let Q := fun (v : Fin 4 → ℤ) (i : Fin 4) => (v i + l) / (L:ℤ)
  have mem (v : Fin 4 → ℤ) : siteOfCoords B.top v ∈ cellsBelow S ↔ siteOfCoords C.top (Q v) ∈ S := by
    rw [← siteEquivBelow_siteOfCoords (t := t) (le_refl (t + 1)) v, mem_cellsBelow_iff hodd]
    exact iff_of_eq (congrArg (· ∈ S)
      (ColdStepAtMirrorFrames.SiteCellDistance.enclosingCell_siteOfCoords (F := C) hodd v))
  intro z; let u := fun i => siteCoords z i - 2048
  let A := fun v => Q v - Q u
  have hA (v : Fin 4 → ℤ) (hv : ∀ i, u i ≤ v i ∧ v i ≤ u i + 4096) : ∀ i, 0 ≤ A v i ∧ A v i ≤ 1 := by
    intro i; have h₁ := Int.ediv_le_ediv hpos (show u i+l ≤ v i+l by have := hv i; omega)
    have h₂ := Int.ediv_le_ediv hpos (show v i+l ≤ u i+l+(L:ℤ) * 1 by rw [mul_one]; have := hv i; omega)
    rw [Int.add_mul_ediv_left _ _ hpos.ne'] at h₂; dsimp [A,Q]; omega
  obtain ⟨e,hsgn,hv⟩ := hS (siteOfCoords C.top (Q u)); refine ⟨e,hsgn,fun q hq hd h hs hb => ?_⟩
  let w := fun i => siteCoords z i + (q i - z i).valMinAbs
  have qw : siteOfCoords B.top w = q := by funext i; simp [w,siteOfCoords,siteCoords,ZMod.coe_valMinAbs]
  have hw (i) : u i + 1024 ≤ w i ∧ w i ≤ u i + 3072 := by
    have hm : ((q i - z i).valMinAbs).natAbs ≤ 1024 :=
      (Finset.le_sup (f := fun j => ((q j - z j).valMinAbs).natAbs) (Finset.mem_univ i)).trans hd
    dsimp [u,w]; omega
  have hmove (i) : 0 ≤ e i * (A (w+h) i - A w i) := by
    have hi := hs i; dsimp [A,Q]
    rcases hsgn i with hi'|hi' <;> rw [hi'] at hi ⊢ <;> simp only [one_mul,neg_one_mul] at hi ⊢
    · have := Int.ediv_le_ediv hpos (show w i+l ≤ w i+h i+l by omega); omega
    · have := Int.ediv_le_ediv hpos (show w i+h i+l ≤ w i+l by omega); omega
  have id (v) : (siteOfCoords C.top (Q u) + siteOfCoords C.top (A v) : C.Cell) = siteOfCoords C.top (Q v) := by
    rw [← GaugeFixing.siteOfCoords_add, show Q u + A v = Q v by unfold A; abel]
  have hx := hv (A w) (A (w+h)) (hA _ fun i => by have := hw i; omega)
    (hA _ fun i => by have := hw i; have := abs_le.1 (hb i); simp only [Pi.add_apply]; omega) hmove
  rw [id,id,← mem,← mem,qw] at hx; rw [← qw,← GaugeFixing.siteOfCoords_add]; exact hx hq
open LumpContours LumpContours.BlockLevels
variable {a : ℝ}
theorem cost_mono_cells (ha : 0 ≤ a) {D S : Finset F.Cell} (hd : D ⊆ S) (j : ℕ) (X : F.FieldChain) :
    cost a D j X ≤ cost a S j X := by
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (cutPlaquettes_mono (BlockLines.sitesOfCells_mono hd 0))
      fun p _ _ => MinimalChain.one_sub_re_nonneg _
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ha
    exact Finset.sum_le_sum_of_subset_of_nonneg (BlockLines.innerBonds_mono hd _) fun _ _ _ => blockFit_nonneg _ _ _
lemma cost_split (ha : 0 ≤ a) (hL : Odd F.blockSide) {D S : Finset F.Cell} (hd : D ⊆ S) (X : F.FieldChain) :
    chainAction a (S \ D) X + chainAction a D X ≤ chainAction a S X := by
  have disj {j : ℕ} {x : F.Site j} (h : x ∈ sitesOfCells (S \ D) j) (h' : x ∈ sitesOfCells D j) : False :=
    (Finset.mem_sdiff.1 (BlockLines.enclosingCell_mem hL h)).2 (BlockLines.enclosingCell_mem hL h')
  unfold chainAction; rw [add_add_add_comm,← mul_add,← Finset.sum_add_distrib]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ha)
  · have hp : Disjoint (innerPlaquettes (S \ D) 0) (innerPlaquettes D 0) := by
      exact Finset.disjoint_left.2 fun _ h h' => disj
        (Finset.mem_product.1 (Finset.mem_filter.1 h).1).1 (Finset.mem_product.1 (Finset.mem_filter.1 h').1).1
    unfold wilsonAction; rw [← Finset.sum_union hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset
      (cutPlaquettes_mono (BlockLines.sitesOfCells_mono Finset.sdiff_subset _))
      (cutPlaquettes_mono (BlockLines.sitesOfCells_mono hd _))) fun p _ _ => MinimalChain.one_sub_re_nonneg _
  · have hb : Disjoint (innerBonds (S \ D) (i+1)) (innerBonds D (i+1)) := by
      exact Finset.disjoint_left.2 fun _ h h' => disj
        (Finset.mem_product.1 (Finset.mem_filter.1 h).1).1 (Finset.mem_product.1 (Finset.mem_filter.1 h').1).1
    rw [← Finset.sum_union hb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset
      (BlockLines.innerBonds_mono Finset.sdiff_subset _) (BlockLines.innerBonds_mono hd _))
        fun _ _ _ => blockFit_nonneg _ _ _
theorem unsafe_patch (hco : ChainCoercivity) (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    ∀ (t r : ℝ) (X : F.FieldChain), 0 < t → t ≤ r → t ≤ (L:ℝ) ^ (-2:ℤ) → ¬ Safe t r S F.top X →
    ∃ D ⊆ S, D.Nonempty ∧ D.card ≤ 4 ∧ c * t ^ 2 ≤ chainAction a D X := by
  obtain ⟨k,hk,hk',L₀,h⟩ := hco
  refine ⟨min a 1 * k,by positivity,L₀,fun L hodd hL F S hF hf t r X ht hr htL hn => ?_⟩
  have odd : Odd F.blockSide := hF.symm ▸ hodd; have hc := h 1 L le_rfl hodd hL F hF hf
  have H (D : Finset F.Cell) : min a 1 * k * t ^ 2 ≤ chainAction a D X → D ⊆ S → D.Nonempty → D.card ≤ 4 →
    ∃ D ⊆ S, D.Nonempty ∧ D.card ≤ 4 ∧ min a 1 * k * t ^ 2 ≤ chainAction a D X := fun he hd hn hn' => ⟨D,hd,hn,hn',he⟩
  by_contra hbad; apply hn
  refine @fun i hi => ⟨@fun p hp => ?_, @fun b hb => ?_⟩
  · by_contra hhot; have hp' := (Finset.mem_filter.1 hp).2
    let D := (plaquetteCorners p).image enclosingCell
    have hd : D ⊆ S := Finset.image_subset_iff.2 fun _ hx => BlockLines.enclosingCell_mem odd (hp'.2 hx)
    have hsub : plaquetteCorners p ⊆ sitesOfCells D i := fun x hx =>
      BlockLines.mem_sitesOfCells_of_enclosingCell_mem odd (hp'.2 hx) (Finset.mem_image_of_mem _ hx)
    apply hbad
    refine H D ?_ hd ⟨enclosingCell p.1,Finset.mem_image_of_mem _ (by simp [plaquetteCorners])⟩
      (Finset.card_image_le.trans Finset.card_le_four)
    have hsmall : t ^ 2 ≤ min (plaquetteDefect (X i) p ^ 2) ((L:ℝ) ^ (-4:ℤ)) := by
      refine le_min (pow_le_pow_left₀ ht.le (le_of_not_gt hhot) _) ?_
      have ht' := pow_le_pow_left₀ ht.le htL 2
      norm_num [zpow_neg,← inv_pow,← pow_mul] at ht' ⊢; exact ht'
    have h₁ := (mul_le_mul_of_nonneg_left hsmall hk.le).trans ((hc i hi.le).1 p X hp'.1)
    have h₂ : cutChainEnergy 1 i (plaquetteCorners p) X ≤ cutChainEnergy 1 i (sitesOfCells D i) X := by
      apply add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg (cutPlaquettes_mono (cutBelow_mono _ hsub))
          fun _ _ _ => CutAction.plaquetteEnergy_nonneg _ _
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le_one
        exact Finset.sum_le_sum_of_subset_of_nonneg (cutBonds_mono (cutBelow_mono _ hsub))
          fun _ _ _ => blockFit_nonneg _ _ _
    rw [CutAction.cutChainEnergy_sitesOfCells odd _ _ hi.le] at h₂; rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity : 0 ≤ min a 1)).trans ?_
    unfold ColdInduction.cost chainAction; rw [one_mul,mul_add]
    refine add_le_add (mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => MinimalChain.one_sub_re_nonneg _) (min_le_right _ _)) ?_
    exact mul_le_mul (min_le_left _ _) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi.le)
      fun j _ _ => MinimalChain.sum_blockFit_nonneg D j _ _)
        (Finset.sum_nonneg fun j _ => MinimalChain.sum_blockFit_nonneg D j _ _) ha.le
  · by_contra hhot; obtain ⟨hb₁, hb₂⟩ := ChartCoordinates.innerBonds_ends hb
    let D := ({enclosingCell b.1,enclosingCell (b.1 + unitStep (i+1) b.2)} : Finset F.Cell)
    have hd : D ⊆ S := Finset.insert_subset (BlockLines.enclosingCell_mem odd hb₁)
      (Finset.singleton_subset_iff.mpr (BlockLines.enclosingCell_mem odd hb₂))
    have hb' : b ∈ innerBonds D (i+1) := ChartCoordinates.mem_innerBonds
      (BlockLines.mem_sitesOfCells_of_enclosingCell_mem odd hb₁ (by simp [D]))
      (BlockLines.mem_sitesOfCells_of_enclosingCell_mem odd hb₂ (by simp [D]))
    apply hbad; refine H D ?_ hd ⟨_,Finset.mem_insert_self ..⟩ (Finset.card_le_two.trans (by decide))
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => MinimalChain.one_sub_re_nonneg _) ?_
    have h₁ : min a 1 * k ≤ a :=
      (mul_le_of_le_one_right (by positivity : 0 ≤ min a 1) (by linarith : k ≤ 1)).trans (min_le_left _ _)
    refine mul_le_mul h₁ ?_ (sq_nonneg _) ha.le
    refine (pow_le_pow_left₀ ht.le hr 2).trans ((le_of_not_gt hhot).trans ?_)
    exact (Finset.single_le_sum (f:=fun c => blockFit (X i) (X (i+1)) c) (fun _ _ => blockFit_nonneg _ _ _) hb').trans
      (Finset.single_le_sum (f:=fun j => ∑ c ∈ innerBonds D (j+1),blockFit (X j) (X (j+1)) c)
      (fun j _ => MinimalChain.sum_blockFit_nonneg D j _ _) (Finset.mem_range.2 hi))
lemma Safe.mono {F : BlockFrame} {S T : Finset F.Cell} {t r : ℝ} {j : ℕ} {X : F.FieldChain}
    (h : Safe t r S j X) (hs : T ⊆ S) : Safe t r T j X :=
  fun i hi => ⟨fun p hp => (h i hi).1 p (cutPlaquettes_mono (BlockLines.sitesOfCells_mono hs i) hp),
    fun b hb => (h i hi).2 b (BlockLines.innerBonds_mono hs _ hb)⟩
theorem deletion_vertex (hco : ChainCoercivity) (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ,
    Odd L → L₀ ≤ L → ∀ (F : BlockFrame) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    IsOrthantRegular S 1024 → ∀ (t r : ℝ) (X : F.FieldChain), 0 < t → t ≤ r →
    t ≤ (L:ℝ) ^ (-2:ℤ) → ¬ Safe t r S F.top X → ∃ T ⊆ S, T ≠ S ∧ Vertex T ∧ Safe t r T F.top X ∧
    chainAction a T X + c * t ^ 2 * ((S \ T).card : ℝ) ≤ chainAction a S X := by
  obtain ⟨c,hc,L₀,h⟩ := unsafe_patch hco a ha
  refine ⟨c / 4 / 2049 ^ 4,by positivity,L₀,fun L ho hl F S hL hf hs t r X ht hr htl hn => ?_⟩
  have step (U : Finset F.Cell) : ∃ D ⊆ U, Safe t r D F.top X ∧
      chainAction a D X + c / 4 * t ^ 2 * ((U \ D).card : ℝ) ≤ chainAction a U X := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
    by_cases hu : Safe t r U F.top X
    · exact ⟨U,Finset.Subset.refl _,hu,by simp⟩
    obtain ⟨P,hp,hne,hp4,hcst⟩ := h L ho hl F U hL hf t r X ht hr htl hu
    obtain ⟨D,hd,hsd,hcost⟩ := ih _ (Finset.sdiff_ssubset hp hne); have hd' := hd.trans Finset.sdiff_subset
    have he : (U \ D).card = ((U \ P) \ D).card + P.card := by
      have := Finset.card_sdiff_add_card_eq_card hd
      have := Finset.card_sdiff_add_card_eq_card hp
      have := Finset.card_sdiff_add_card_eq_card hd'; omega
    refine ⟨D,hd',hsd,?_⟩; rw [he,Nat.cast_add,mul_add,← add_assoc]
    refine (add_le_add hcost (le_trans ?_ hcst)).trans (cost_split ha.le (hL.symm ▸ ho) hp X)
    exact (mul_le_mul_of_nonneg_left (show (P.card : ℝ) ≤ 4 by exact_mod_cast hp4)
      (by positivity : 0 ≤ c / 4 * t ^ 2)).trans_eq (by ring)
  obtain ⟨D,hd,hsd,hcost⟩ := step S
  obtain ⟨T,htd,hv,hd'⟩ := thinning F hf S D hs hd; have hst := hsd.mono htd
  refine ⟨T,htd.trans hd,fun he => hn (he ▸ hst),hv,hst,
    (add_le_add (cost_mono_cells ha.le htd F.top X) ?_).trans hcost⟩
  have ht' : ((S \ T).card : ℝ) ≤ 2049 ^ 4 * ((S \ D).card : ℝ) := by exact_mod_cast hd'
  exact (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ c / 4 / 2049 ^ 4 * t ^ 2)).trans_eq (by ring)
open CellTerms
lemma terms_mono {F : BlockFrame} {S D : Finset F.Cell} (h : D ⊆ S) {a : ℝ} (ha : 0 ≤ a)
    (X : F.FieldChain) (k : F.SiteGauge) (z : F.Cell) : cellTerms a D X k z ≤ cellTerms a S X k z := by
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (cutPlaquettes_mono (BlockLines.sitesOfCells_mono h _))) fun _ _ _ => CutAction.plaquetteEnergy_nonneg _ _
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ha
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (BlockLines.innerBonds_mono h _))
      fun _ _ _ => PatchLocality.gaugedBlockFit_nonneg _ _ _ _
theorem smallTermsValue (hco : ChainCoercivity) : ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ t r : ℝ, 0 < t → t ≤ r → t ≤ (L : ℝ) ^ (-2 : ℤ) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (F : BlockFrame) (S : Finset F.Cell) (V : F.GaugeField F.top) (U : ChainChart F),
        F.blockSide = L → IsAdmissibleAmbient F → (∀ y ∈ S, chartCellTerms a S (referenceFieldChain S V) U V y ≤ ε) →
        value a t r S F.top V ≤ chartAction a S (referenceFieldChain S V) U V ∧
        ∃ X : F.FieldChain, X F.top = V ∧ Safe t r S F.top X := fun a ha => by
  obtain ⟨c,hc,L₀,h⟩ := unsafe_patch hco a ha
  refine ⟨L₀,fun L hodd hL t r ht hr htL => ⟨c*t^2/5,by positivity,fun F S V U hF hf hsmall => ?_⟩⟩
  let R := referenceFieldChain S V
  let X := chartChain R U V; let k := chartGauge R U
  have odd : Odd F.blockSide := hF.symm ▸ hodd; obtain ⟨Y,hy,he⟩ := lift_chart_terms odd.pos a X k
  have hy' : Y F.top = V := hy.trans (Function.update_self ..)
  have safe : Safe t r S F.top Y := by
    by_contra hn; obtain ⟨D,hd,_,hcard,hpay⟩ := h L hodd hL F S hF hf t r Y ht hr htL hn
    rw [he,(ChainTerms.chainActionEqSumTerms F a D ha.le odd X k).2] at hpay
    have h₁ : c * t ^ 2 ≤ ∑ _y ∈ D, c*t^2/5 := hpay.trans (Finset.sum_le_sum fun y hD =>
      (terms_mono hd ha.le X k y).trans (hsmall y (hd hD)))
    rw [Finset.sum_const,nsmul_eq_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ 4 by exact_mod_cast hcard) (show 0 ≤ c*t^2/5 by positivity)
    linarith [show 0 < c*t^2 by positivity]
  refine ⟨?_,Y,hy',safe⟩
  have hv : value a t r S F.top (Y F.top) ≤ chainAction a S Y := value_le_cost (a := a) safe; rwa [hy',he] at hv
end YangMills.Construction.BlockAverages.ColdInduction
end
