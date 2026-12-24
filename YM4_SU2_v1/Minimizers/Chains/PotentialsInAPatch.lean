import YangMills.Minimizers.Chains.PointsOfAPatchForm
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.PatchFrames
open BlockAverages GaugeMap PatchPoints
variable {F : BlockFrame}

def framedTransport (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (x y : F.Site 0) : UnitQuaternion :=
  (frameChange S V z x)⁻¹ * leadingTransport S V x y * frameChange S V z y

/-- Patch estimates require only the transport on individual edges. -/
def IsPatchFrame (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (Cs : ℝ) : Prop :=
  ∀ ⦃t : F.Site 0⦄ ⦃i : Fin 4⦄, t ∈ patchSiteSet S z → t + unitStep 0 i ∈ patchSiteSet S z →
    ‖(framedTransport S V z t (t + unitStep 0 i) : ℍ[ℝ]) - 1‖ ≤ Cs / (cellSideLength F : ℝ)

theorem exists_leadingTransport_near_one {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
    {Cs : ℝ} (hF : IsPatchFrame S V z Cs) {t : F.Site 0} {i : Fin 4}
    (ht : t ∈ patchSiteSet S z) (ht' : t + unitStep 0 i ∈ patchSiteSet S z) :
    ∃ T : UnitQuaternion, ‖(T : ℍ[ℝ]) - 1‖ ≤ Cs / (cellSideLength F : ℝ) ∧ leadingTransport S V t (t + unitStep 0 i) =
        frameChange S V z t * T * (frameChange S V z (t + unitStep 0 i))⁻¹ :=
  ⟨_, hF ht ht', by unfold framedTransport; group⟩
end YangMills.Construction.PatchFrames

namespace YangMills.Construction.PatchDifferences
open BlockAverages GaugeMap PatchFrames LatticeFractionalIntegration PatchPoints BondShares FiniteDifferences
variable {F : BlockFrame}
def localSection (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (ξ : F.Site 0 → ℍ[ℝ]) (a : Lattice4) :
    ℍ[ℝ] := adjointAction (frameChange S V z (patchSite S z a))⁻¹ (ξ (patchSite S z a))
def sectionNormOn (S : Finset F.Cell) (ξ : F.Site 0 → ℍ[ℝ]) : F.Site 0 → ℝ := by
  classical exact fun t => if t ∈ sitesOfCells S 0 then ‖ξ t‖ else 0
def formNormOn (S : Finset F.Cell) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) : F.Site 0 → ℝ := by
  classical exact fun t => ∑ i, if (t, i) ∈ innerBonds S 0 then ‖f t i‖ else 0
section Lines
variable {F : BlockFrame} {S : Finset F.Cell}
theorem quaternionPairing_swap (f g : F.Cell → ℍ[ℝ]) : quaternionPairing S g f = star (quaternionPairing S f g) := by
  simp only [quaternionPairing, star_sum, star_mul, star_star]
theorem leadingTransport_swap (V : F.GaugeField F.top) (s s' : F.Site 0) :
    leadingTransport S V s' s = (leadingTransport S V s s')⁻¹ := by
  simp only [leadingTransport]; rw [quaternionPairing_swap, polarUnit_star]
theorem referenceFieldChain_zero_apply (V : F.GaugeField F.top) (x : F.Site 0) (i : Fin 4) :
    referenceFieldChain S V 0 x i = leadingTransport S V x (x + unitStep 0 i) := by
  have h0 : (0 : ℕ) ≠ F.top := by simp [BlockFrame.top]
  simp only [referenceFieldChain, Function.update_of_ne h0, referenceGaugeField, leadingTransport,
    CellBumps.baseSite_zero]
end Lines
section Chart
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem patchSite_add_basisVector (a : Lattice4) (i : Fin 4) :
    (closedOrthant S z i = 1 → patchSite S z (a + basisVector i) = patchSite S z a + unitStep 0 i) ∧
      (closedOrthant S z i = -1 → patchSite S z a = patchSite S z (a + basisVector i) + unitStep 0 i) := by
  constructor <;> intro h <;> rw [patchSite_add_signed_basis, h] <;> simp
theorem covariantDiff_oriented (ξ : F.Site 0 → ℍ[ℝ]) (a : Lattice4) (i : Fin 4) :
    (if closedOrthant S z i = 1 then covariantDiff (referenceFieldChain S V 0) ξ (patchSite S z a) i
      else - adjointAction (referenceFieldChain S V 0 (patchSite S z (a + basisVector i)) i)⁻¹
        (covariantDiff (referenceFieldChain S V 0) ξ (patchSite S z (a + basisVector i)) i)) =
      adjointAction (leadingTransport S V (patchSite S z a) (patchSite S z (a + basisVector i)))
          (ξ (patchSite S z (a + basisVector i))) -
        ξ (patchSite S z a) := by
  obtain ⟨h1, h2⟩ := patchSite_add_basisVector (S := S) (z := z) a i
  rcases closedOrthant_signs S z i with h | h
  · rw [if_pos h]; simp only [covariantDiff, referenceFieldChain_zero_apply, (h1 h)]
  · have hne : closedOrthant S z i ≠ 1 := by rw [h]; norm_num
    rw [if_neg hne]; simp only [covariantDiff, referenceFieldChain_zero_apply]
    rw [← h2 h, BlockLines.adjointAction_sub, CellBumps.adjointAction_inv_adjointAction,
      leadingTransport_swap V (patchSite S z a) (patchSite S z (a + basisVector i))]
    rw [inv_inv]; abel
variable {Cs : ℝ}
def remainderForm (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (ξ : F.Site 0 → ℍ[ℝ]) : Lattice4 → Fin 4 →
    ℍ[ℝ] := fun a i => adjointAction (framedTransport S V z (patchSite S z a) (patchSite S z (a + basisVector i)))
    (localSection S V z ξ (a + basisVector i)) - localSection S V z ξ (a + basisVector i)
theorem localForm_eq_latticeDifference_add (ξ : F.Site 0 → ℍ[ℝ]) (a : Lattice4) (i : Fin 4) :
    localForm S V (referenceFieldChain S V 0) z (covariantDiff (referenceFieldChain S V 0) ξ) a i =
      latticeDifference (localSection S V z ξ) a i + remainderForm S V z ξ a i := by
  simp only [localForm, latticeDifference, remainderForm, covariantDiff_oriented, BlockLines.adjointAction_sub,
    localSection, framedTransport, ← BlockAverages.adjointAction_mul, mul_assoc, mul_inv_cancel, mul_one]
  abel
theorem norm_localSection (ξ : F.Site 0 → ℍ[ℝ]) (a : Lattice4) :
    ‖localSection S V z ξ a‖ = ‖ξ (patchSite S z a)‖ := BlockLines.norm_adjointAction _ _
theorem norm_remainderForm_bound (hF : IsPatchFrame S V z Cs) (ξ : F.Site 0 → ℍ[ℝ]) {a : Lattice4} {i : Fin 4}
    (ha : a ∈ patchDomain S z) (ha' : a + basisVector i ∈ patchDomain S z) :
    ‖remainderForm S V z ξ a i‖ ≤ 2 * (Cs / (cellSideLength F : ℝ)) * ‖ξ (patchSite S z (a + basisVector i))‖ := by
  refine (BlockLines.norm_adjointAction_sub_le _ _).trans ?_; rw [norm_localSection]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := patchSite_add_basisVector (S := S) (z := z) a i
  have ht := Finset.mem_image_of_mem (patchSite S z) ha
  have ht' := Finset.mem_image_of_mem (patchSite S z) ha'
  rcases closedOrthant_signs S z i with h | h
  · rw [h1 h] at ht' ⊢; exact hF ht ht'
  · have inv (x y : F.Site 0) : framedTransport S V z x y = (framedTransport S V z y x)⁻¹ := by
      simp only [framedTransport, leadingTransport_swap V x y, mul_inv_rev, inv_inv, mul_assoc]
    rw [inv, norm_coe_inv_sub_one, h2 h]; rw [h2 h] at ht; exact hF ht' ht
end Chart
section Curl
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs : ℝ}
theorem formNormOn_nonneg (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (t : F.Site 0) : 0 ≤ formNormOn S f t := by
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> simp
theorem norm_le_formNormOn (f : F.Site 0 → Fin 4 → ℍ[ℝ]) {t : F.Site 0} {k : Fin 4}
    (hb : (t, k) ∈ innerBonds S 0) : ‖f t k‖ ≤ PatchDifferences.formNormOn S f t := by
  have := Finset.single_le_sum (f := fun k => if (t, k) ∈ innerBonds S 0 then ‖f t k‖ else 0)
    (fun _ _ => by split_ifs <;> simp) (Finset.mem_univ k)
  simpa [PatchDifferences.formNormOn, hb] using this
theorem mem_innerBonds_of_step {t t' : F.Site 0} {k : Fin 4} (h1 : t ∈ sitesOfCells S 0)
    (h2 : t' ∈ sitesOfCells S 0) (e : t + unitStep 0 k = t') : (t, k) ∈ innerBonds S 0 :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩, by rw [e]; exact h2⟩
theorem norm_localForm_le_of_mem (f : F.Site 0 → Fin 4 → ℍ[ℝ]) {a : Lattice4} {i : Fin 4}
    (hs : patchSite S z a ∈ sitesOfCells S 0) (hs' : patchSite S z (a + basisVector i) ∈ sitesOfCells S 0) :
    ‖localForm S V (referenceFieldChain S V 0) z f a i‖ ≤ formNormOn S f (patchSite S z a) +
        formNormOn S f (patchSite S z (a + basisVector i)) := by
  obtain ⟨k1, k2⟩ := patchSite_add_basisVector (S := S) (z := z) a i
  simp only [localForm, BlockLines.norm_adjointAction]
  rcases closedOrthant_signs S z i with h | h
  · rw [if_pos h]
    exact (norm_le_formNormOn f (mem_innerBonds_of_step hs hs' (k1 h).symm)).trans
      (le_add_of_nonneg_right (formNormOn_nonneg f _))
  · rw [if_neg (by omega), norm_neg, BlockLines.norm_adjointAction]
    exact (norm_le_formNormOn f (mem_innerBonds_of_step hs' hs (k2 h).symm)).trans
      (le_add_of_nonneg_left (formNormOn_nonneg f _))
theorem norm_latticeDifference_localSection_le_of_mem (hF : IsPatchFrame S V z Cs)
    (ξ : F.Site 0 → ℍ[ℝ]) {a : Lattice4} {i : Fin 4}
    (ha : a ∈ patchDomain S z) (ha' : a + basisVector i ∈ patchDomain S z)
    (hs : patchSite S z a ∈ sitesOfCells S 0) (hs' : patchSite S z (a + basisVector i) ∈ sitesOfCells S 0) :
    ‖latticeDifference (localSection S V z ξ) a i‖ ≤
      formNormOn S (covariantDiff (referenceFieldChain S V 0) ξ) (patchSite S z a) +
        formNormOn S (covariantDiff (referenceFieldChain S V 0) ξ) (patchSite S z (a + basisVector i)) +
          2 * (Cs / (cellSideLength F : ℝ)) * ‖ξ (patchSite S z (a + basisVector i))‖ := by
  rw [eq_sub_of_add_eq (localForm_eq_latticeDifference_add (V := V) (S := S) (z := z) ξ a i).symm]
  exact (norm_sub_le _ _).trans (add_le_add (norm_localForm_le_of_mem (S := S) (z := z) _ hs hs')
    (norm_remainderForm_bound hF ξ ha ha'))
end Curl
section Totals
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
theorem restrictToPatch_nonneg {f : F.Site 0 → ℝ} (hf : ∀ t, 0 ≤ f t) (t : F.Site 0) :
    0 ≤ restrictToPatch S z f t := ite_nonneg (hf t) le_rfl
theorem restrictToPatch_of_mem {f : F.Site 0 → ℝ} {t : F.Site 0} (ht : t ∈ patchSiteSet S z) :
    restrictToPatch S z f t = f t := by simp [restrictToPatch, ht]
theorem restrictToPatch_of_not_mem {f : F.Site 0 → ℝ} {t : F.Site 0} (ht : t ∉ patchSiteSet S z) :
    restrictToPatch S z f t = 0 := by simp [restrictToPatch, ht]
theorem cellSeminorm_eq_zero_of_vanish {M : (F.Site 0 → ℝ) → F.Cell → ℝ} (hM : IsCellSeminorm S M)
    {f : F.Site 0 → ℝ} {y : F.Cell} (h : ∀ x ∈ cellSites S y, f x = 0) : M f y = 0 := by
  have h0 : M (fun _ => 0) y = 0 := by simpa using hM.smul 0 (fun _ => 0) y
  exact le_antisymm (h0 ▸ hM.mono_abs _ _ _ fun x hx => by simp [h x hx]) (hM.nonneg f y)
end Totals
section Means
variable {F : BlockFrame}
theorem card_cellOffsets_eq (hL : 0 < F.blockSide) : ((cellOffsets F).card : ℝ) = (cellSideLength F : ℝ) ^ 4 := by
  have hN := cellSideLength_pos (F := F) hL
  have : (cellOffsets F).card = (cellSideLength F).toNat ^ 4 := by simp [cellOffsets, Fintype.card_piFinset]
  rw [this]; push_cast
  suffices e : (((cellSideLength F).toNat : ℕ) : ℝ) = (cellSideLength F : ℝ) by rw [e]
  · exact_mod_cast Int.toNat_of_nonneg hN.le
def cellMean (F : BlockFrame) (g : Lattice4 → ℍ[ℝ]) : ℍ[ℝ] :=
  (1 / (cellSideLength F : ℝ) ^ 4) • ∑ x ∈ cellOffsets F, g x
theorem cellMean_const (hL : 0 < F.blockSide) (c : ℍ[ℝ]) : cellMean F (fun _ => c) = c := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  simp only [cellMean, Finset.sum_const]; rw [← Nat.cast_smul_eq_nsmul ℝ, card_cellOffsets_eq hL, smul_smul]
  rw [one_div_mul_cancel (pow_ne_zero _ hN.ne'), one_smul]
theorem cellMean_add (g g' : Lattice4 → ℍ[ℝ]) : cellMean F (fun x => g x + g' x) = cellMean F g + cellMean F g' := by
  simp only [cellMean, Finset.sum_add_distrib, smul_add]
theorem cellMean_congr {g g' : Lattice4 → ℍ[ℝ]} (h : ∀ x ∈ cellOffsets F, g x = g' x) :
    cellMean F g = cellMean F g' := by simp only [Finset.sum_congr rfl h, cellMean]
theorem norm_cellMean_le (_hL : 0 < F.blockSide) (g : Lattice4 → ℍ[ℝ]) (b : Lattice4 → ℝ) (h : ∀ x ∈
    cellOffsets F, ‖g x‖ ≤ b x) : ‖cellMean F g‖ ≤ (1 / (cellSideLength F : ℝ) ^ 4) * ∑ x ∈ cellOffsets F, b x := by
  rw [cellMean, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ h) (by positivity)
end Means
section Rest
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs : ℝ}
structure HomotopyKernels (l : ℕ) (c : Lattice4) (P : Finset Lattice4)
    (H : Lattice4 × Fin 4 → Lattice4 × Fin 4 × Fin 4 → ℝ) (G : Lattice4 → Lattice4 × Fin 4 → ℝ) (C : ℝ) : Prop where
  plaquette_bound : ∀ b p, |H b p| ≤ C * cubicKernel (b.1 - p.1)
  bond_bound : ∀ x b, |G x b| ≤ C * cubicKernel (x - b.1)
  pathMean_eq : ∀ (w : Lattice4 → Fin 4 → ℍ[ℝ]), ∀ x ∈ P, randomPathMean l c w x = ∑ b ∈ bondsOf P, G x b • w b.1 b.2
  curl_formula : ∀ (w : Lattice4 → Fin 4 → ℍ[ℝ]) (x : Lattice4) (i : Fin 4), x ∈ P → x + basisVector i ∈ P →
    w x i + (randomPathMean l c w (x + basisVector i) - randomPathMean l c w x) =
      ∑ p ∈ orientedPlaquettesOf P, H (x, i) p • plaquetteCurl w p.1 p.2.1 p.2.2
  endpoint_formula : ∀ (φ : Lattice4 → ℍ[ℝ]), ∀ x ∈ P,
    φ x - endpointMean l c φ = - randomPathMean l c (latticeDifference φ) x
abbrev PatchPathKernels (S : Finset F.Cell) (z : F.Cell) :=
  HomotopyKernels (9 * (cellSideLength F).toNat) (fun _ => 12 * cellSideLength F) (patchDomain S z)
-- Sizes
theorem cubicKernel_nonneg_apply (v : Lattice4) : 0 ≤ cubicKernel v := by unfold cubicKernel; positivity
theorem sum_orientedPlaquettesOf {P : Finset Lattice4} (g : Lattice4 × Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ orientedPlaquettesOf P, g p =
      ∑ y ∈ P, ∑ μ, ∑ ν, if (y, μ, ν) ∈ orientedPlaquettesOf P then g (y, μ, ν) else 0 := by
  have hsub : orientedPlaquettesOf P ⊆ P ×ˢ (Finset.univ ×ˢ Finset.univ) := Finset.filter_subset _ _
  have he : (P ×ˢ (Finset.univ ×ˢ Finset.univ)).filter (fun p => p ∈ orientedPlaquettesOf P) =
      orientedPlaquettesOf P := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  conv_lhs => rw [← he]
  simp only [Finset.sum_filter, Finset.sum_product]
theorem norm_sub_cellMean_le_of_endpoint_bound (hL : 0 < F.blockSide) (η : Lattice4 → ℍ[ℝ]) (E : ℍ[ℝ]) (B : Lattice4 →
    ℝ) (C : ℝ) (a : Lattice4) (ha : ‖η a - E‖ ≤ C * B a) (hbound : ∀ x ∈ cellOffsets F, ‖η x - E‖ ≤ C * B x) :
    ‖η a - cellMean F η‖ ≤ C * B a + C * ((1 / (cellSideLength F : ℝ) ^ 4) * ∑ x ∈ cellOffsets F, B x) := by
  have hsub : cellMean F (fun x => η x - E) = cellMean F η - E := by
    simp only [sub_eq_add_neg]; rw [cellMean_add, cellMean_const hL]
  rw [← sub_sub_sub_cancel_right (η a) (cellMean F η) E, ← hsub]
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  refine (norm_cellMean_le hL (fun x => η x - E) (fun x => C * B x) hbound).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring
end Rest
-- Bound
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs : ℝ}
theorem sectionNormOn_nonneg (ξ : F.Site 0 → ℍ[ℝ]) (t : F.Site 0) : 0 ≤ sectionNormOn S ξ t := by
  simp only [sectionNormOn]
  split_ifs <;> simp
end YangMills.Construction.PatchDifferences

namespace YangMills.Construction.LatticeFractionalIntegration
def randomStaircaseHomotopyStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (c : Lattice4)
    (P : Finset Lattice4), 1 ≤ l → IsFilledToward l c P → ∃ H G, PatchDifferences.HomotopyKernels l c P H G C
end YangMills.Construction.LatticeFractionalIntegration

namespace YangMills.Construction.PatchForms
open BlockAverages GaugeMap PatchPoints PatchFrames LatticeFractionalIntegration
-- Algebra
theorem adjointAction_apply_neg (g : UnitQuaternion) (p : ℍ[ℝ]) :
    adjointAction g (-p) = - adjointAction g p := by simp only [adjointAction, mul_neg, neg_mul]
alias norm_adjointAction_apply_sub_le := BlockLines.norm_adjointAction_sub_le
section Chart
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem localForm_of_sign_pos {R : F.GaugeField 0} {f : F.Site 0 → Fin 4 → ℍ[ℝ]} {i : Fin 4}
    (h : closedOrthant S z i = 1) (a : Lattice4) :
    localForm S V R z f a i = adjointAction (frameChange S V z (patchSite S z a))⁻¹ (f (patchSite S z a) i) := by
  simp only [localForm, if_pos h]
theorem localForm_of_sign_neg {R : F.GaugeField 0} {f : F.Site 0 → Fin 4 → ℍ[ℝ]} {i : Fin 4}
    (h : closedOrthant S z i = -1) (a : Lattice4) :
    localForm S V R z f a i = adjointAction (frameChange S V z (patchSite S z a))⁻¹
      (- adjointAction (R (patchSite S z (a + basisVector i)) i)⁻¹ (f (patchSite S z (a + basisVector i)) i)) := by
  have hne : closedOrthant S z i ≠ 1 := by rw [h]; norm_num
  simp only [localForm, if_neg hne]
theorem localForm_apply_add_fun (R : F.GaugeField 0) (f g : F.Site 0 → Fin 4 → ℍ[ℝ]) (a : Lattice4) (i : Fin 4) :
    localForm S V R z (fun t k => f t k + g t k) a i = localForm S V R z f a i + localForm S V R z g a i := by
  simp only [localForm]; split_ifs
  · rw [BlockAverages.adjointAction_add]
  · simp only [BlockAverages.adjointAction_add, adjointAction_apply_neg]; abel
theorem exists_bond_in_patchChart (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {t : F.Site 0} {i : Fin 4} (ht : t ∈ patchSiteSet S z) (ht' : t + unitStep 0 i ∈ patchSiteSet S z) :
    ∃ a, a ∈ patchDomain S z ∧ a + basisVector i ∈ patchDomain S z ∧
      ((closedOrthant S z i = 1 ∧ patchSite S z a = t ∧ patchSite S z (a + basisVector i) = t + unitStep 0 i) ∨
        (closedOrthant S z i = -1 ∧ patchSite S z a = t + unitStep 0 i ∧ patchSite S z (a + basisVector i) = t)) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 ht'
  have hra := patchDomain_coord_bounds ha
  have ca := patchChart_patchSite hamb hodd (S := S) (z := z) hra
  have cs : b = a + closedOrthant S z i • basisVector i := by
    have hN := cellSideLength_pos (F := F) hodd.pos
    have hoff := patchChart_add_offset hamb hodd (S := S) (z := z) (s := patchSite S z a)
      (by rw [ca]; exact hra) (u := basisVector i)
      (fun k => (PatchPoints.abs_stepOffset_le (i, true) k).trans (by omega))
    rw [← BlockAverages.unitStep_eq, ← eb, ca,
      patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds hb)] at hoff
    rw [hoff]; funext k
    by_cases hk : k = i <;> simp [basisVector, hk]
  rcases closedOrthant_signs S z i with h | h
  · rw [h, one_smul] at cs; exact ⟨a, ha, cs ▸ hb, Or.inl ⟨h, rfl, by rw [← cs, eb]⟩⟩
  · rw [h, neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq] at cs
    exact ⟨b, hb, cs.symm ▸ ha, Or.inr ⟨h, eb, by rw [cs]⟩⟩
end Chart
-- Curl
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
alias norm_le_formNormOn := PatchDifferences.norm_le_formNormOn
alias zero_le_formNormOn := PatchDifferences.formNormOn_nonneg
alias mem_innerBonds_of_step := PatchDifferences.mem_innerBonds_of_step
def patchFrameForm (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) :
    F.Site 0 → Fin 4 → ℍ[ℝ] := fun t i => adjointAction (frameChange S V z t)⁻¹ (f t i)
def flatCurl (g : F.Site 0 → Fin 4 → ℍ[ℝ]) (x : F.Site 0) (μ ν : Fin 4) : ℍ[ℝ] :=
  g x μ + g (x + unitStep 0 μ) ν - g (x + unitStep 0 ν) μ - g x ν
theorem norm_linearizedCurl_sub_flatCurl_le {Cs : ℝ} (hF : IsPatchFrame S V z Cs)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {x : F.Site 0} {μ ν : Fin 4} (h0 : x ∈ patchSiteSet S z) (h1 : x + unitStep 0 μ ∈ patchSiteSet S z)
    (h2 : x + unitStep 0 ν ∈ patchSiteSet S z) (h3 : x + unitStep 0 μ + unitStep 0 ν ∈ patchSiteSet S z) :
    ‖adjointAction (frameChange S V z x)⁻¹ (linearizedCurl (referenceFieldChain S V 0) u (x, μ, ν)) -
        flatCurl (patchFrameForm S V z fun t k => (u t k : ℍ[ℝ])) x μ ν‖ ≤
      Cs / (cellSideLength F : ℝ) * (2 * ‖(u (x + unitStep 0 μ) ν : ℍ[ℝ])‖ +
        6 * ‖(u (x + unitStep 0 ν) μ : ℍ[ℝ])‖ + 8 * ‖(u x ν : ℍ[ℝ])‖) := by
  have h3' : x + unitStep 0 ν + unitStep 0 μ ∈ patchSiteSet S z := by rwa [add_right_comm]
  obtain ⟨T1, n1, l1⟩ := exists_leadingTransport_near_one hF h0 h1
  obtain ⟨T2, n2, l2⟩ := exists_leadingTransport_near_one hF h1 h3
  obtain ⟨T3, n3, l3⟩ := exists_leadingTransport_near_one hF h2 h3'
  obtain ⟨T4, n4, l4⟩ := exists_leadingTransport_near_one hF h0 h2
  have hc : x + unitStep 0 ν + unitStep 0 μ = x + unitStep 0 μ + unitStep 0 ν := add_right_comm _ _ _
  rw [hc] at l3
  have key := BlockLines.norm_conjugatedLoop_sub_le T1 T2 T3 T4 (adjointAction (frameChange S V z x)⁻¹ (u x μ : ℍ[ℝ]))
    (adjointAction (frameChange S V z (x + unitStep 0 μ))⁻¹ (u (x + unitStep 0 μ) ν : ℍ[ℝ]))
    (adjointAction (frameChange S V z (x + unitStep 0 ν))⁻¹ (u (x + unitStep 0 ν) μ : ℍ[ℝ]))
    (adjointAction (frameChange S V z x)⁻¹ (u x ν : ℍ[ℝ])) n1 n2 n3 n4
  simp only [BlockLines.norm_adjointAction] at key
  refine le_trans (le_of_eq (congrArg Norm.norm (congrArg₂ (· - ·) ?_ rfl))) key
  simp only [linearizedCurl, PatchDifferences.referenceFieldChain_zero_apply]; rw [hc, l1, l2, l3, l4]
  simp only [BlockLines.adjointAction_sub, BlockAverages.adjointAction_add, ← BlockAverages.adjointAction_mul]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
def signedChartForm (S : Finset F.Cell) (z : F.Cell) (g : F.Site 0 → Fin 4 → ℍ[ℝ]) (a : Lattice4) (i : Fin 4) : ℍ[ℝ] :=
  if closedOrthant S z i = 1 then g (patchSite S z a) i else - g (patchSite S z (a + basisVector i)) i
theorem norm_localForm_sub_signedChartForm_le {Cs : ℝ} (hF : IsPatchFrame S V z Cs) (hodd : Odd F.blockSide)
    (hC : 0 ≤ Cs) (hP : patchSiteSet S z ⊆ sitesOfCells S 0) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    {a : Lattice4} {i : Fin 4} (ha : a ∈ patchDomain S z) (ha' : a + basisVector i ∈ patchDomain S z) :
    ‖localForm S V (referenceFieldChain S V 0) z f a i - signedChartForm S z (patchFrameForm S V z f) a i‖ ≤
    2 * (Cs / (cellSideLength F : ℝ)) * PatchDifferences.formNormOn S f (patchSite S z (a + basisVector i)) := by
  have hN : 0 ≤ 2 * (Cs / (cellSideLength F : ℝ)) *
      PatchDifferences.formNormOn S f (patchSite S z (a + basisVector i)) := by
    positivity [(show (0 : ℝ) ≤ cellSideLength F by exact_mod_cast (cellSideLength_pos (F := F) hodd.pos).le),
      zero_le_formNormOn (S := S) f (patchSite S z (a + basisVector i))]
  obtain ⟨k1, k2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := z) a i
  rcases closedOrthant_signs S z i with h | h
  · simpa [localForm_of_sign_pos h, signedChartForm, if_pos h, patchFrameForm] using hN
  · have hne : closedOrthant S z i ≠ 1 := by rw [h]; norm_num
    have e := k2 h; have hs : patchSite S z a ∈ patchSiteSet S z := Finset.mem_image_of_mem _ ha
    have hs' : patchSite S z (a + basisVector i) ∈ patchSiteSet S z := Finset.mem_image_of_mem _ ha'
    obtain ⟨T, hT, hl⟩ := exists_leadingTransport_near_one hF hs' (e ▸ hs); rw [← e] at hl
    rw [localForm_of_sign_neg h, signedChartForm, if_neg hne, PatchDifferences.referenceFieldChain_zero_apply, ← e, hl]
    rw [adjointAction_apply_neg, ← BlockAverages.adjointAction_mul, mul_inv_rev, inv_inv,
      inv_mul_cancel_left, mul_inv_rev, BlockAverages.adjointAction_mul, patchFrameForm, neg_sub_neg, norm_sub_rev]
    refine (norm_adjointAction_apply_sub_le _ _).trans ?_
    rw [norm_coe_inv_sub_one]; rw [BlockLines.norm_adjointAction]
    have hb := norm_le_formNormOn (S := S) f (mem_innerBonds_of_step (hP hs') (hP hs) e.symm)
    have hk : 0 ≤ Cs / (cellSideLength F : ℝ) := le_trans (norm_nonneg _) hT
    calc _ ≤ 2 * (Cs / (cellSideLength F : ℝ)) * ‖f (patchSite S z (a + basisVector i)) i‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
theorem exists_norm_plaquetteCurl_signedChartForm_eq (g : F.Site 0 → Fin 4 → ℍ[ℝ]) (y : Lattice4) (μ ν : Fin 4) :
    ∃ x A B D : F.Site 0, (∀ Q : F.Site 0 → Prop, Q (patchSite S z y) → Q (patchSite S z (y + basisVector μ)) →
    Q (patchSite S z (y + basisVector ν)) → Q (patchSite S z (y + basisVector μ + basisVector ν)) → Q x ∧
    Q A ∧ Q B ∧ Q D) ∧ A = x + unitStep 0 μ ∧ B = x + unitStep 0 ν ∧ D = x + unitStep 0 μ + unitStep 0 ν ∧
    ‖plaquetteCurl (signedChartForm S z g) y μ ν‖ = ‖flatCurl g x μ ν‖ := by
  obtain ⟨a1, a2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := z) y μ
  obtain ⟨b1, b2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := z) y ν
  obtain ⟨c1, c2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := z) (y + basisVector μ) ν
  obtain ⟨d1, d2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := z) (y + basisVector ν) μ
  have hcomm : y + basisVector ν + basisVector μ = y + basisVector μ + basisVector ν := add_right_comm _ _ _
  rw [hcomm] at d1 d2
  -- A reflection exchanges the endpoints of the reflected edges and
  -- changes the sign of the circulation. Two reflections restore the sign.
  rcases closedOrthant_signs S z μ with hμ | hμ <;> rcases closedOrthant_signs S z ν with hν | hν
  · refine ⟨_, _, _, _, fun Q q0 q1 q2 q3 => ⟨q0, q1, q2, q3⟩, a1 hμ, b1 hν, by rw [c1 hν, a1 hμ], ?_⟩
    simp [plaquetteCurl, signedChartForm, flatCurl, hμ, hν, a1 hμ, b1 hν]
  · refine ⟨_, _, _, _, fun Q q0 q1 q2 q3 => ⟨q2, q3, q0, q1⟩, d1 hμ, b2 hν, by rw [c2 hν, d1 hμ], ?_⟩
    rw [← norm_neg (flatCurl _ _ _ _)]
    simp [plaquetteCurl, signedChartForm, flatCurl, hμ, hν, ← b2 hν, ← d1 hμ]; abel_nf
  · refine ⟨_, _, _, _, fun Q q0 q1 q2 q3 => ⟨q1, q0, q3, q2⟩, a2 hμ, c1 hν, by rw [← a2 hμ, b1 hν], ?_⟩
    rw [← norm_neg (flatCurl _ _ _ _)]
    simp [plaquetteCurl, signedChartForm, flatCurl, hμ, hν, ← a2 hμ, ← c1 hν, hcomm]; abel_nf
  · refine ⟨_, _, _, _, fun Q q0 q1 q2 q3 => ⟨q3, q2, q1, q0⟩, d2 hμ, c2 hν, ?_, ?_⟩
    · rw [a2 hμ, c2 hν, add_right_comm]
    · simp [plaquetteCurl, signedChartForm, flatCurl, hμ, hν, ← c2 hν, ← d2 hμ, hcomm]; abel_nf
end YangMills.Construction.PatchForms

namespace YangMills.Construction.BondSiteNorms
variable {F : BlockAverages.BlockFrame} {S : Finset F.Cell}
section IndexSlices
open BlockAverages
variable {F : BlockFrame} {S : Finset F.Cell} {ι : Type} [Fintype ι]
noncomputable def indexSlice (Bd : Finset (F.Site 0 × ι)) (g : F.Site 0 × ι → ℝ) (k : ι) : F.Site 0 → ℝ :=
  fun x => if (x, k) ∈ Bd then g (x, k) else 0
theorem weightedLpNormOnCell_sum_indexSlice_bounds {q : ℝ} (hq : 1 ≤ q)
    {Bd : Finset (F.Site 0 × ι)} (hBd : ∀ b ∈ Bd, b.1 ∈ sitesOfCells S 0) {z : F.Cell}
    {g : F.Site 0 × ι → ℝ} (hg : ∀ b, 0 ≤ g b) {w : F.Site 0 → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let At := Bd.filter fun b => enclosingCell b.1 ∈ ({z} : Finset F.Cell)
    let a := (∑ b ∈ At, (w b.1 * g b) ^ q) ^ (1 / q)
    let b := weightedLpNormOnCell q S w (fun x => ∑ k, indexSlice Bd g k x) z
    a ≤ (Fintype.card ι : ℝ) * b ∧ b ≤ (Fintype.card ι : ℝ) * a := by
  have hq0 : 0 < q := by linarith
  intro At; let X k := ∑ x ∈ cellSites S z, |w x * indexSlice Bd g k x| ^ q
  have hX (k) (_ : k ∈ Finset.univ) : 0 ≤ X k := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have e : ∑ b ∈ At, (w b.1 * g b) ^ q = ∑ k, X k := by
    have eAt : At = (cellSites S z ×ˢ Finset.univ).filter (fun b => b ∈ Bd) := by
      ext b
      simp only [At, Finset.mem_singleton, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, cellSites]
      exact ⟨fun h => ⟨⟨hBd b h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    unfold X; rw [eAt, Finset.sum_filter, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun b _ => ?_; simp only [indexSlice, Prod.mk.eta]; split_ifs
    · rw [abs_of_nonneg (mul_nonneg (hw _) (hg _))]
    · rw [mul_zero, abs_zero, Real.zero_rpow hq0.ne']
  have M := weightedLpNormOnCell_isCellSeminorm hq S w
  have hn (k x) : 0 ≤ indexSlice Bd g k x := ite_nonneg (hg _) le_rfl
  dsimp only; rw [e]; constructor
  · refine (rpow_sum_le_sum_rpow_of_le_one Finset.univ X hX (by positivity) ((div_le_one hq0).mpr hq)).trans ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => M.mono_abs (indexSlice Bd g k)
      (fun x => ∑ j, indexSlice Bd g j x) z (fun x _ => ?_)
    rw [abs_of_nonneg (hn k x), abs_of_nonneg (Finset.sum_nonneg fun j _ => hn j x)]
    exact Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_univ k)
  · refine (M.sum_le Finset.univ (indexSlice Bd g) z).trans ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk => Real.rpow_le_rpow (hX k hk) (Finset.single_le_sum hX hk) (by positivity)
end IndexSlices
variable {p : ℝ} {w : F.Site 0 → ℝ}
theorem cellBondNorm_bounds (hp : 1 ≤ p) (hw : ∀ x, 0 ≤ w x) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (z : F.Cell) :
    BlockAverages.cellBondNorm p S w f z ≤ 4 * BlockAverages.weightedLpNormOnCell p S w
    (PatchDifferences.formNormOn S f) z ∧ BlockAverages.weightedLpNormOnCell p S w
    (PatchDifferences.formNormOn S f) z ≤ 4 * BlockAverages.cellBondNorm p S w f z := by
  have h := weightedLpNormOnCell_sum_indexSlice_bounds hp (S := S) (z := z)
    (Bd := BlockAverages.innerBonds S 0) (fun _ hb => (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1)
    (g := fun b => ‖f b.1 b.2‖) (fun _ => norm_nonneg _) hw
  simpa only [BlockAverages.cellBondNorm, indexSlice, PatchDifferences.formNormOn, Fintype.card_fin,
    Nat.cast_ofNat] using! h

theorem weightedLpNormOnCell_formNormOn_le (hp : 1 ≤ p) (hw : ∀ x, 0 ≤ w x) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    (z : F.Cell) : BlockAverages.weightedLpNormOnCell p S w (PatchDifferences.formNormOn S f) z ≤
      4 * BlockAverages.cellBondNorm p S w f z := (cellBondNorm_bounds hp hw f z).2
theorem cellSiteNorm_eq (hw : ∀ x, 0 ≤ w x) (ξ : F.Site 0 → ℍ[ℝ]) (z : F.Cell) : BlockAverages.cellSiteNorm p S w ξ z =
      BlockAverages.weightedLpNormOnCell p S w (PatchDifferences.sectionNormOn S ξ) z := by
  unfold BlockAverages.cellSiteNorm BlockAverages.weightedLpNormOnCell
  congr 1; refine Finset.sum_congr rfl fun x hx => ?_
  have hxs : x ∈ BlockAverages.sitesOfCells S 0 := (Finset.mem_filter.1 hx).1
  simp only [abs_of_nonneg (mul_nonneg (hw x) (norm_nonneg _)), PatchDifferences.sectionNormOn, if_pos hxs]
open BlockAverages in
theorem cellBondNorm_four_sq (S : Finset F.Cell) (w : F.Site 0 → ℝ) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (z : F.Cell) :
    cellBondNorm 4 S w f z ^ 2 = Real.sqrt (∑ b ∈ bondsOver S {z} 0, (w b.1 * ‖f b.1 b.2‖) ^ 4) := by
  unfold cellBondNorm
  have e (t : ℝ) : t ^ (4 : ℝ) = t ^ 4 := Real.rpow_ofNat t 4; simp only [e]
  have hA : 0 ≤ ∑ b ∈ bondsOver S {z} 0, (w b.1 * ‖f b.1 b.2‖) ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
theorem cellwiseL4Norm_eq (w : F.Site 0 → ℝ) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) :
    BlockAverages.cellwiseL4Norm S w f = Real.sqrt (∑ z ∈ S, BlockAverages.cellBondNorm 4 S w f z ^ 2) := by
  simp only [BlockAverages.cellwiseL4Norm, cellBondNorm_four_sq]
open BlockAverages
theorem classWeights_nonneg (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) (j : ℕ) : (∀ x, 0 ≤ classWeight F φ θ p j x) ∧
    (∀ x, 0 ≤ classWeight F φ θ p j x / scaleRadius F j p x) := by
  have hr (x) : 0 ≤ scaleRadius F j p x := le_min (by positivity) (le_max_of_le_left (by positivity))
  have hw (x) : 0 ≤ classWeight F φ θ p j x :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg (hr x) (by positivity)) _)
  exact ⟨hw, fun x => div_nonneg (hw x) (hr x)⟩
theorem cellBondNorm_nonneg (q : ℝ) {w : F.Site 0 → ℝ} (hw : ∀ x, 0 ≤ w x) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    (z : F.Cell) : 0 ≤ cellBondNorm q S w f z :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (hw _) (norm_nonneg _)) _) _
theorem sum_sq_cellBall_le (S : Finset F.Cell) (f : F.Cell → ℝ) :
    ∑ z ∈ S, (∑ y ∈ cellBall S z 22, f y) ^ 2 ≤ (45 ^ 4) ^ 2 * ∑ y ∈ S, f y ^ 2 := by
  have hcard (z) : ((cellBall S z 22).card : ℝ) ≤ 45 ^ 4 := by
    exact_mod_cast (show (cellBall S z 22).card ≤ 45 ^ 4 from BlockLines.card_cellBall_le S z 22)
  rw [sq (45 ^ 4 : ℝ)]
  refine FinitePowerEstimates.sum_sq_sum_nbhd_le S S (fun z => cellBall S z 22) (45 ^ 4) (45 ^ 4)
    (by positivity) (fun z => BlockLines.cellBall_subset S z 22) (fun z _ => hcard z) ?_ f
  refine @fun y _ => le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hcard y)
  intro z hz; obtain ⟨hzS, hy⟩ := Finset.mem_filter.1 hz
  exact Finset.mem_filter.2 ⟨hzS, by rw [PatchPoints.cellSupDist_symm]; exact (Finset.mem_filter.1 hy).2⟩
end YangMills.Construction.BondSiteNorms
open YangMills.Construction.PatchDifferences (HomotopyKernels PatchPathKernels
  restrictToPatch_nonneg restrictToPatch_of_mem cellMean)
namespace YangMills.Construction.PatchPotentials
open BlockAverages GaugeMap PatchFrames PatchPoints LatticeFractionalIntegration PatchForms BondShares
section Hypotheses
variable {F : BlockFrame}
structure PotentialSetting (S : Finset F.Cell) (V : F.GaugeField F.top) (Cs C : ℝ) : Prop where
  ambient : IsAdmissibleAmbient F
  odd_side : Odd F.blockSide
  regular : ∃ m, 32 ≤ m ∧ IsOrthantRegular S m
  frames : ∀ z ∈ S, IsPatchFrame S V z Cs
  coldness_nonneg : 0 ≤ Cs
  coldness_le_one : Cs ≤ 1
  kernelConst_nonneg : 0 ≤ C
  homotopy : ∀ (l : ℕ) (c : Lattice4) (P : Finset Lattice4), 1 ≤ l → IsFilledToward l c P →
    ∃ H G, HomotopyKernels l c P H G C
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {Cs C : ℝ}
theorem PotentialSetting.cellSideLength_pos (h : PotentialSetting S V Cs C) : (0 : ℝ) < cellSideLength F := by
  exact_mod_cast BlockAverages.cellSideLength_pos (F := F) h.odd_side.pos
theorem PotentialSetting.patchSiteSet_subset (h : PotentialSetting S V Cs C) (z : F.Cell) :
    patchSiteSet S z ⊆ sitesOfCells S 0 := by
  obtain ⟨m, hm, hreg⟩ := h.regular; exact PatchPoints.patchSiteSet_subset h.odd_side hreg hm
theorem PotentialSetting.mem_patchSiteSet_of_cellSupDist_le (h : PotentialSetting S V Cs C) {z y : F.Cell}
    (hy : y ∈ S) (hd : cellSupDist z y ≤ 10) {t : F.Site 0} (ht : t ∈ cellSites S y) : t ∈ patchSiteSet S z := by
  obtain ⟨_, g, hg, rfl⟩ := mem_cellSites_iff_exists h.odd_side ht
  exact Finset.mem_image.2 ⟨_, patchChart_mem_patchDomain h.ambient h.odd_side (S := S) (z := z) hy hd hg,
    patchSite_patchChart (S := S) (z := z) _⟩
end Hypotheses
-- Sums
theorem cubicKernel_nonneg (v : Lattice4) : 0 ≤ cubicKernel v := by apply PatchDifferences.cubicKernel_nonneg_apply
theorem supNorm_sub_le (a b : Lattice4) : supNorm (a - b) ≤ supNorm a + supNorm b := by
  rw [sub_eq_add_neg]; simpa only [LatticePaths.supNorm_neg] using LatticePaths.supNorm_add_le a (-b)
/-- The cubic kernel loses at most a factor of (1 + radius)³ under translation. -/
theorem cubicKernel_le_shift (v δ : Lattice4) (r : ℕ) (hδ : supNorm δ ≤ r) :
    cubicKernel v ≤ ((r : ℝ) + 1) ^ 3 * cubicKernel (v - δ) := by
  set A := max 1 (supNorm v); set B := max 1 (supNorm (v - δ))
  have hA : 1 ≤ A := le_max_left _ _
  have hle : B ≤ (r + 1) * A := by
    have h1 := supNorm_sub_le v δ; have h2 : supNorm v ≤ A := le_max_right _ _
    have h3 : r ≤ r * A := Nat.le_mul_of_pos_right _ hA
    rw [add_mul, one_mul]; exact max_le (by omega) (by omega)
  have hp : (B : ℝ) ≤ (r + 1 : ℝ) * A := by exact_mod_cast hle
  change 1 / (A : ℝ) ^ 3 ≤ _ * (1 / (B : ℝ) ^ 3)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hp 3

theorem sum_cubicKernel_shift_le {P Q : Finset Lattice4} (a δ : Lattice4) (r : ℕ)
    (hδ : supNorm δ ≤ r) (g : Lattice4 → ℝ) (hg : ∀ y, 0 ≤ g y) (hin : ∀ y ∈ Q, y + δ ∈ P) :
    ∑ y ∈ Q, cubicKernel (a - y) * g (y + δ) ≤ ((r : ℝ) + 1) ^ 3 * ∑ y ∈ P, cubicKernel (a - y) * g y := by
  have hsub : Q.image (fun y => y + δ) ⊆ P := Finset.image_subset_iff.mpr hin
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => mul_nonneg (cubicKernel_nonneg _) (hg _)))
    (by positivity))
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc, ← sub_sub]; exact mul_le_mul_of_nonneg_right (cubicKernel_le_shift _ _ r hδ) (hg _)
theorem sum_orientedPlaquettes_cubicKernel_le {P : Finset Lattice4} (a : Lattice4) (g : Lattice4 → ℝ)
    (hg : ∀ y, 0 ≤ g y) (D : Fin 4 → Fin 4 → Lattice4) (hD : ∀ μ ν, supNorm (D μ ν) ≤ 2)
    (hin : ∀ y μ ν, (y, μ, ν) ∈ orientedPlaquettesOf P → y + D μ ν ∈ P) : ∑ p ∈ orientedPlaquettesOf P,
    cubicKernel (a - p.1) * g (p.1 + D p.2.1 p.2.2) ≤ 432 * ∑ y ∈ P, cubicKernel (a - y) * g y := by
  rw [PatchDifferences.sum_orientedPlaquettesOf, Finset.sum_comm]
  refine le_trans (b := ∑ _μ : Fin 4, ∑ _ν : Fin 4, 27 * ∑ y ∈ P, cubicKernel (a - y) * g y)
    (Finset.sum_le_sum fun μ _ => ?_) (by simp; ring_nf; exact le_rfl)
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun ν _ => ?_
  rw [← Finset.sum_filter]
  convert sum_cubicKernel_shift_le (P := P) (Q := P.filter fun y => (y, μ, ν) ∈ orientedPlaquettesOf P)
    a (D μ ν) 2 (hD μ ν) g hg
    (fun y hy => hin y μ ν (Finset.mem_filter.mp hy).2) using 2 <;> norm_num
section Sizes
variable {F : BlockFrame} {S : Finset F.Cell}
variable {z : F.Cell}
theorem patchCubicKernel_nonneg {f : F.Site 0 → ℝ} (hf : ∀ t, 0 ≤ f t) (t : F.Site 0) :
    0 ≤ patchCubicKernel S z f t := by
  simp only [patchCubicKernel]; split_ifs
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (cubicKernel_nonneg _) (hf _)
  · exact le_rfl
end Sizes
section Cells
variable {F : BlockFrame} {S : Finset F.Cell}
theorem cellSideLength_cast (F : BlockFrame) : (cellSideLength F : ℝ) = (F.blockSide : ℝ) ^ F.top := by
  simp [cellSideLength]
theorem siteOfCoords_injOn_centredCube (hodd : Odd F.blockSide) {h h' : Lattice4}
    (hh : h ∈ centredCube (F.blockSide ^ F.top)) (hh' : h' ∈ centredCube (F.blockSide ^ F.top))
    (e : siteOfCoords (F := F) 0 h = siteOfCoords 0 h') : h = h' := by
  exact (cellCentre_offset_injective (F := F) hodd.pos (j := 0) (y := 0) (y' := 0) hh hh'
    (congrArg (cellCentre (F := F) 0 0 + ·) e)).2
theorem signedOffset_mem_cellOffsets {z : F.Cell} (hodd : Odd F.blockSide) {h : Lattice4} (hh : h ∈ centredCube
    (F.blockSide ^ F.top)) : (fun k => closedOrthant S z k * h k + (cellSideLength F - 1) / 2) ∈ cellOffsets F := by
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h2 := (mem_centredCube_iff h).1 hh i
  rcases closedOrthant_signs S z i with hs | hs <;> rw [hs] <;> constructor <;> omega
theorem sum_cellOffsets_patchSite {M : Type} [AddCommMonoid M] {z : F.Cell} (hodd : Odd F.blockSide)
    (he : ∀ i, closedOrthant S z i = 1 ∨ closedOrthant S z i = -1) (G : F.Site 0 → M) : ∑ a ∈ cellOffsets F,
    G (patchSite S z a) = ∑ h ∈ centredCube (F.blockSide ^ F.top), G (cellCentre 0 z + siteOfCoords 0 h) := by
  refine Finset.sum_nbij' (fun a k => closedOrthant S z k * (a k - (cellSideLength F - 1) / 2))
    (fun h k => closedOrthant S z k * h k + (cellSideLength F - 1) / 2) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => CellBumps.signed_offset_mem_centredCube S hodd z a ha
  · exact fun h hh => signedOffset_mem_cellOffsets (S := S) (z := z) hodd (h := h) hh
  · intro a _; funext k
    rcases he k with h | h <;> simp only [h] <;> ring
  · intro h _; funext k
    rcases he k with e | e <;> simp only [e] <;> ring
  · exact fun _ _ => rfl
theorem sum_centredCube_eq_sum_cellSites {M : Type} [AddCommMonoid M] (hodd : Odd F.blockSide) {y : F.Cell}
    (hy : y ∈ S) (f : F.Site 0 → M) :
    ∑ h ∈ centredCube (F.blockSide ^ F.top), f (cellCentre 0 y + siteOfCoords 0 h) = ∑ t ∈ cellSites S y, f t := by
  refine Finset.sum_nbij (fun h : Lattice4 => cellCentre 0 y + siteOfCoords 0 h)
    (fun _ hh => mem_cellSites_of_centredCube hodd hy hh)
    (@fun _ hh _ hh' e => siteOfCoords_injOn_centredCube hodd hh hh' (add_left_cancel e)) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨_, h, hh, rfl⟩ := mem_cellSites_iff_exists hodd (Finset.mem_coe.1 hx); exact ⟨h, hh, rfl⟩
theorem cellSiteNorm_eq (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell} (hz : z ∈ S) (q : ℝ)
    (w : F.Site 0 → ℝ) (ξ : F.Site 0 → ℍ[ℝ]) : cellSiteNorm q S w ξ z = (∑ h ∈ centredCube (F.blockSide ^ F.top),
    (w (cellCentre 0 z + siteOfCoords 0 h) * ‖ξ (cellCentre 0 z + siteOfCoords 0 h)‖) ^ q) ^ (1 / q) := by
  unfold cellSiteNorm; congr 1
  symm; exact sum_centredCube_eq_sum_cellSites hodd hz (fun x => (w x * ‖ξ x‖) ^ q)
theorem scale_mul_cellMean_le {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
    (hN : CellNormFamily S Md Lf Sr σ K) (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S)
    (f : F.Site 0 → ℝ) : σ y * ((1 / (cellSideLength F : ℝ) ^ 4) * ∑ h ∈ centredCube (F.blockSide ^ F.top),
    f (cellCentre 0 y + siteOfCoords 0 h)) ≤ K * Md f y / (cellSideLength F : ℝ) := by
  have hNp : (0 : ℝ) < cellSideLength F := by exact_mod_cast BlockAverages.cellSideLength_pos (F := F) hodd.pos
  rw [sum_centredCube_eq_sum_cellSites hodd hy f]
  rw [one_div, ← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hNp]
  exact (mul_le_mul_of_nonneg_right (hN.mean_le f y) hNp.le).trans_eq (by ring)
theorem cellMean_sub (g g' : Lattice4 → ℍ[ℝ]) : cellMean F (fun x => g x - g' x) = cellMean F g - cellMean F g' := by
  simp only [cellMean, Finset.sum_sub_distrib, smul_sub]
end Cells
section Patch
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
def toQuaternionForm (u : F.Site 0 → Fin 4 → imaginaryQuaternions) : F.Site 0 → Fin 4 → ℍ[ℝ] :=
  fun t k => (u t k : ℍ[ℝ])
def centredPotential (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (u : F.Site 0 → Fin 4 →
    imaginaryQuaternions) (a : Lattice4) : ℍ[ℝ] := localPotential S V (referenceFieldChain S V 0) z
    (toQuaternionForm u) a - localPotentialMean S V (referenceFieldChain S V 0) z (toQuaternionForm u)
def potentialSection (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℍ[ℝ] :=
  adjointAction (frameChange S V z t) (centredPotential S V z u (patchChart S z t))
def primitiveDefect (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) (i : Fin 4) : ℍ[ℝ] :=
  toQuaternionForm u t i + covariantDiff (referenceFieldChain S V 0) (potentialSection S V z u) t i
def curlNorm (S : Finset F.Cell) (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    F.Site 0 → ℝ := by
  classical exact fun t => ∑ μ, ∑ ν, if (t, μ, ν) ∈ innerPlaquettes S 0 then
    ‖linearizedCurl (referenceFieldChain S V 0) u (t, μ, ν)‖ else 0
def curlSource (κ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (t : F.Site 0) : ℝ := curlNorm S V u t + 24 * κ * PatchDifferences.formNormOn S (toQuaternionForm u) t
def curlKernelSource (κ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) : F.Site 0 → ℝ := patchCubicKernel S z (curlSource κ S V u)
def potentialNorm (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (u : F.Site 0 → Fin 4 →
    imaginaryQuaternions) : F.Site 0 → ℝ := restrictToPatch S z fun t => ‖centredPotential S V z u (patchChart S z t)‖
def defectBound (κ C : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℝ :=
  1728 * C * curlKernelSource κ S V z u t + 4 * κ * potentialNorm S V z u t
theorem curlNorm_nonneg (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) : 0 ≤ curlNorm S V u t := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> simp
theorem norm_linearizedCurl_le_curlNorm (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {t : F.Site 0} {μ ν : Fin 4}
    (hp : (t, μ, ν) ∈ innerPlaquettes S 0) :
    ‖linearizedCurl (referenceFieldChain S V 0) u (t, μ, ν)‖ ≤ curlNorm S V u t := by
  let c (i j : Fin 4) := if (t, i, j) ∈ innerPlaquettes S 0 then
    ‖linearizedCurl (referenceFieldChain S V 0) u (t, i, j)‖ else 0
  have hc (i j) : 0 ≤ c i j := by unfold c; split <;> simp
  have one : c μ ν ≤ ∑ j, c μ j := Finset.single_le_sum (fun j _ => hc μ j) (Finset.mem_univ ν)
  rw [show c μ ν = _ from if_pos hp] at one
  exact one.trans (Finset.single_le_sum (f := fun i => ∑ j, c i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hc i j) (Finset.mem_univ μ))
theorem curlSource_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) :
    0 ≤ curlSource κ S V u t :=
  add_nonneg (curlNorm_nonneg u t) (mul_nonneg (by positivity) (zero_le_formNormOn _ t))
theorem curlKernelSource_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) :
    0 ≤ curlKernelSource κ S V z u t := patchCubicKernel_nonneg (curlSource_nonneg hκ u) t
theorem potentialNorm_nonneg (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) :
    0 ≤ potentialNorm S V z u t := restrictToPatch_nonneg (fun _ => norm_nonneg _) t
theorem defectBound_nonneg {κ C : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (t : F.Site 0) : 0 ≤ defectBound κ C S V z u t :=
  add_nonneg (mul_nonneg (by positivity) (curlKernelSource_nonneg hκ u t))
    (mul_nonneg (by positivity) (potentialNorm_nonneg u t))
theorem defectBound_of_not_mem {κ C : ℝ} (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {t : F.Site 0}
    (ht : t ∉ patchSiteSet S z) : defectBound κ C S V z u t = 0 := by
  simp only [defectBound, curlKernelSource, potentialNorm]
  simp [patchCubicKernel, ht, PatchDifferences.restrictToPatch_of_not_mem ht]
variable {Cs C : ℝ}
theorem exists_homotopyKernels_patchDomain (h : PotentialSetting S V Cs C) (hz : z ∈ S) :
    ∃ H Gk, PatchPathKernels S z H Gk C := by
  have hL := h.odd_side.pos
  have hN := cellSideLength_pos (F := F) hL
  exact h.homotopy _ _ _ (by omega) (patchDomain_isFilledToward hz hL)
theorem PotentialSetting.coldnessRatio_nonneg (h : PotentialSetting S V Cs C) : 0 ≤ Cs / (cellSideLength F : ℝ) :=
  div_nonneg h.coldness_nonneg h.cellSideLength_pos.le
theorem PotentialSetting.patchChart_patchSite (h : PotentialSetting S V Cs C) {a : Lattice4}
    (ha : a ∈ patchDomain S z) : patchChart S z (patchSite S z a) = a :=
  PatchPoints.patchChart_patchSite h.ambient h.odd_side (S := S) (z := z) (patchDomain_coord_bounds ha)
theorem localSection_potentialSection (h : PotentialSetting S V Cs C) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {a : Lattice4} (ha : a ∈ patchDomain S z) :
    PatchDifferences.localSection S V z (potentialSection S V z u) a = centredPotential S V z u a := by
  simp only [PatchDifferences.localSection, potentialSection]
  rw [CellBumps.adjointAction_inv_adjointAction, h.patchChart_patchSite ha]
theorem norm_plaquetteCurl_localForm_le (h : PotentialSetting S V Cs C) (hF : IsPatchFrame S V z Cs)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {y : Lattice4} {μ ν : Fin 4}
    (hp : (y, μ, ν) ∈ orientedPlaquettesOf (patchDomain S z)) :
    ‖plaquetteCurl (localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)) y μ ν‖ ≤
      curlSource (Cs / (cellSideLength F : ℝ)) S V u (patchSite S z y) +
        curlSource (Cs / (cellSideLength F : ℝ)) S V u (patchSite S z (y + basisVector μ)) +
        curlSource (Cs / (cellSideLength F : ℝ)) S V u (patchSite S z (y + basisVector ν)) +
        curlSource (Cs / (cellSideLength F : ℝ)) S V u (patchSite S z (y + basisVector μ + basisVector ν)) := by
  obtain ⟨hm, hne, h1, h2, h3⟩ := Finset.mem_filter.1 hp
  have h0 : y ∈ patchDomain S z := (Finset.mem_product.1 hm).1
  clear hm hp
  wlog hμν : μ < ν generalizing μ ν
  · have hcomm : y + basisVector ν + basisVector μ = y + basisVector μ + basisVector ν := add_right_comm _ _ _
    have h3' : y + basisVector ν + basisVector μ ∈ patchDomain S z := by rwa [hcomm]
    have key := hcomm ▸ @this ν μ hne.symm h2 h1 h3' (lt_of_le_of_ne (le_of_not_gt hμν) hne.symm)
    have e : plaquetteCurl (localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)) y μ ν =
        - plaquetteCurl (localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)) y ν μ := by
      simp only [plaquetteCurl]; abel
    rw [e, norm_neg]; linarith
  have hP := h.patchSiteSet_subset z
  have hcomm : y + basisVector ν + basisVector μ = y + basisVector μ + basisVector ν := add_right_comm _ _ _
  have h3' : y + basisVector ν + basisVector μ ∈ patchDomain S z := by rwa [hcomm]
  have edge {a : Lattice4} {i : Fin 4} (ha : a ∈ patchDomain S z) (hb : a + basisVector i ∈ patchDomain S z) :=
    norm_localForm_sub_signedChartForm_le hF h.odd_side h.coldness_nonneg hP (toQuaternionForm u) ha hb
  have n3 := hcomm ▸ edge h2 h3'
  obtain ⟨x, A, B, D, hQ, eA, eB, eD, hn⟩ :=
    exists_norm_plaquetteCurl_signedChartForm_eq (S := S) (z := z) (patchFrameForm S V z (toQuaternionForm u)) y μ ν
  have hm : ∀ {q : Lattice4}, q ∈ patchDomain S z → patchSite S z q ∈ patchSiteSet S z :=
    fun hq => Finset.mem_image_of_mem _ hq
  obtain ⟨hx, hA, hB, hD⟩ := hQ (fun t => t ∈ patchSiteSet S z) (hm h0) (hm h1) (hm h2) (hm h3)
  set κ := Cs / (cellSideLength F : ℝ) with hκ; have hκ0 : 0 ≤ κ := h.coldnessRatio_nonneg
  set P0 := patchSite S z y with hP0; set P1 := patchSite S z (y + basisVector μ) with hP1
  set P2 := patchSite S z (y + basisVector ν) with hP2
  set P3 := patchSite S z (y + basisVector μ + basisVector ν) with hP3
  let sum (f : F.Site 0 → ℝ) := f P0 + f P1 + f P2 + f P3
  let f := PatchDifferences.formNormOn S (toQuaternionForm u)
  let sc := sum (curlNorm S V u); let sz := sum f
  have bounds (g : F.Site 0 → ℝ) (hg : ∀ p, 0 ≤ g p) : g x ≤ sum g ∧ g A ≤ sum g ∧ g B ≤ sum g ∧ g D ≤ sum g := by
    refine hQ (fun p => g p ≤ sum g) ?_ ?_ ?_ ?_
    all_goals unfold sum; linarith only [hg P0, hg P1, hg P2, hg P3]
  obtain ⟨q, -⟩ := bounds _ (curlNorm_nonneg (S := S) (V := V) u)
  have hf := zero_le_formNormOn (S := S) (toQuaternionForm u); obtain ⟨qx, qA, qB, -⟩ := bounds f hf
  subst eA eB eD; have near := norm_linearizedCurl_sub_flatCurl_le hF u hx hA hB hD
  have hplaq := ChartFloor.mem_innerPlaquettes_of_corners hμν (hP hx) (hP hA) (hP hB) (hP hD)
  have hDu := norm_linearizedCurl_le_curlNorm (V := V) u hplaq
  obtain ⟨-, b1, b2, b3⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hplaq
  have e2 : 2 * ‖(u (x + unitStep 0 μ) ν : ℍ[ℝ])‖ + 6 * ‖(u (x + unitStep 0 ν) μ : ℍ[ℝ])‖ +
      8 * ‖(u x ν : ℍ[ℝ])‖ ≤ 16 * sz := by
    have huA : ‖(u (x + unitStep 0 μ) ν : ℍ[ℝ])‖ ≤ sz := (norm_le_formNormOn (toQuaternionForm u) b1).trans qA
    have huB : ‖(u (x + unitStep 0 ν) μ : ℍ[ℝ])‖ ≤ sz := (norm_le_formNormOn (toQuaternionForm u) b2).trans qB
    have hux : ‖(u x ν : ℍ[ℝ])‖ ≤ sz := (norm_le_formNormOn (toQuaternionForm u) b3).trans qx; linarith
  have hflat : ‖flatCurl (patchFrameForm S V z (toQuaternionForm u)) x μ ν‖ ≤ sc + κ * (16 * sz) := by
    refine (norm_le_norm_add_norm_sub
      (adjointAction (frameChange S V z x)⁻¹ (linearizedCurl (referenceFieldChain S V 0) u (x, μ, ν))) _).trans ?_
    rw [BlockLines.norm_adjointAction]
    exact add_le_add (hDu.trans q) (near.trans (mul_le_mul_of_nonneg_left e2 hκ0))
  let w := localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)
  let g := signedChartForm S z (patchFrameForm S V z (toQuaternionForm u))
  have hloop := BlockLines.norm_circulation_le (w y μ) (w (y + basisVector μ) ν) (w (y + basisVector ν) μ) (w y ν)
    (g y μ) (g (y + basisVector μ) ν) (g (y + basisVector ν) μ) (g y ν)
  have hn' : ‖plaquetteCurl g y μ ν‖ = _ := hn; unfold plaquetteCurl at hn'
  rw [hn'] at hloop
  refine (hloop.trans (add_le_add (add_le_add (add_le_add
    (add_le_add hflat (edge h0 h1)) (edge h1 h3)) n3) (edge h0 h2))).trans ?_
  have hsz : f P1 + f P3 + f P3 + f P2 ≤ 4 * sz := by unfold sz sum f; linarith only [hf P0, hf P1, hf P2, hf P3]
  unfold sc sz sum f curlSource; unfold sz sum f at hsz; linear_combination 2 * κ * hsz
theorem norm_sum_plaquetteKernel_curl_le (h : PotentialSetting S V Cs C) (hF : IsPatchFrame S V z Cs)
    {H : Lattice4 × Fin 4 → Lattice4 × Fin 4 × Fin 4 → ℝ}
    (hH : ∀ b p, |H b p| ≤ C * cubicKernel (b.1 - p.1)) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {a : Lattice4} {i : Fin 4} (ha : a ∈ patchDomain S z) : ‖∑ p ∈ orientedPlaquettesOf (patchDomain S z), H (a, i) p •
        plaquetteCurl (localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)) p.1 p.2.1 p.2.2‖ ≤
      1728 * C * curlKernelSource (Cs / (cellSideLength F : ℝ)) S V z u (patchSite S z a) := by
  have hκ0 := h.coldnessRatio_nonneg
  have hC := h.kernelConst_nonneg
  set κ := Cs / (cellSideLength F : ℝ) with hκ
  set P := patchDomain S z with hPd
  set G : Lattice4 → ℝ := fun y => curlSource κ S V u (patchSite S z y) with hG
  have hG0 (y) : 0 ≤ G y := curlSource_nonneg hκ0 u _
  have hmem : ∀ {y μ ν}, (y, μ, ν) ∈ orientedPlaquettesOf P →
      y ∈ P ∧ y + basisVector μ ∈ P ∧ y + basisVector ν ∈ P ∧ y + basisVector μ + basisVector ν ∈ P := fun {y} {μ} {ν} hp => by
    obtain ⟨hm, -, h1, h2, h3⟩ := Finset.mem_filter.1 hp; exact ⟨(Finset.mem_product.1 hm).1, h1, h2, h3⟩
  rw [curlKernelSource, patchCubicKernel_patchSite_eq h.ambient h.odd_side (S := S) (z := z) _ ha]
  change _ ≤ 1728 * C * ∑ y ∈ P, cubicKernel (a - y) * G y
  have s0 := sum_orientedPlaquettes_cubicKernel_le (P := P) a G hG0 (fun _ _ => 0) (fun _ _ => by simp [supNorm])
    (fun y μ ν hp => by simpa using (hmem hp).1)
  have s1 := sum_orientedPlaquettes_cubicKernel_le (P := P) a G hG0 (fun μ _ => basisVector μ)
    (fun μ _ => by rw [LatticePaths.supNorm_basisVector]; norm_num) (fun y μ ν hp => (hmem hp).2.1)
  have s2 := sum_orientedPlaquettes_cubicKernel_le (P := P) a G hG0 (fun _ ν => basisVector ν)
    (fun _ ν => by rw [LatticePaths.supNorm_basisVector]; norm_num) (fun y μ ν hp => (hmem hp).2.2.1)
  have s3 := sum_orientedPlaquettes_cubicKernel_le (P := P) a G hG0 (fun μ ν => basisVector μ + basisVector ν)
    (fun μ ν => (LatticePaths.supNorm_add_le _ _).trans (by rw [LatticePaths.supNorm_basisVector, LatticePaths.supNorm_basisVector]))
    (fun y μ ν hp => by rw [← add_assoc]; exact (hmem hp).2.2.2)
  have bound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add s0 s1) s2) s3) hC
  refine le_trans ?_ (bound.trans_eq (by ring))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ ?_; rintro ⟨y, μ, ν⟩ hp; rw [norm_smul, Real.norm_eq_abs]
  simp only [add_zero, ← add_assoc, ← mul_add, ← mul_assoc]
  exact mul_le_mul (hH (a, i) (y, μ, ν)) (norm_plaquetteCurl_localForm_le h hF u hp)
    (norm_nonneg _) (mul_nonneg hC (cubicKernel_nonneg _))
theorem norm_localForm_of_sign_pos {R0 : F.GaugeField 0} {f : F.Site 0 → Fin 4 → ℍ[ℝ]} {i : Fin 4}
    (hs : closedOrthant S z i = 1) (a : Lattice4) : ‖localForm S V R0 z f a i‖ = ‖f (patchSite S z a) i‖ := by
  rw [localForm_of_sign_pos hs, BlockLines.norm_adjointAction]
theorem norm_localForm_of_sign_neg {R0 : F.GaugeField 0} {f : F.Site 0 → Fin 4 → ℍ[ℝ]} {i : Fin 4}
    (hs : closedOrthant S z i = -1) (a : Lattice4) :
    ‖localForm S V R0 z f a i‖ = ‖f (patchSite S z (a + basisVector i)) i‖ := by
  rw [localForm_of_sign_neg hs, BlockLines.norm_adjointAction, norm_neg, BlockLines.norm_adjointAction]
theorem norm_localForm_le (h : PotentialSetting S V Cs C) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) {a : Lattice4} {i : Fin 4}
    (ha : a ∈ patchDomain S z) (ha' : a + basisVector i ∈ patchDomain S z) :
    ‖localForm S V (referenceFieldChain S V 0) z f a i‖ ≤ PatchDifferences.formNormOn S f (patchSite S z a) +
        PatchDifferences.formNormOn S f (patchSite S z (a + basisVector i)) := by
  have hp := h.patchSiteSet_subset z
  exact PatchDifferences.norm_localForm_le_of_mem (S := S) (z := z) f
    (hp (Finset.mem_image_of_mem _ ha)) (hp (Finset.mem_image_of_mem _ ha'))
theorem norm_potentialSection (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {t : F.Site 0}
    (ht : t ∈ patchSiteSet S z) : ‖potentialSection S V z u t‖ = potentialNorm S V z u t := by
  rw [potentialNorm, restrictToPatch_of_mem ht]; exact BlockLines.norm_adjointAction _ _
/-- Include the cost of a second change of frame at either endpoint.
This gives one bound for the primitive and for its use on overlapping patches. -/
theorem norm_primitiveDefect_le (h : PotentialSetting S V Cs C) (hz : z ∈ S)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {t : F.Site 0} {i : Fin 4} (ht : t ∈ patchSiteSet S z)
    (ht' : t + unitStep 0 i ∈ patchSiteSet S z) {x : F.Site 0} (hx : x = t ∨ x = t + unitStep 0 i) :
    ‖primitiveDefect S V z u t i‖ + 2 * (Cs / (cellSideLength F : ℝ)) * potentialNorm S V z u x ≤ defectBound (Cs /
    (cellSideLength F : ℝ)) C S V z u t + defectBound (Cs / (cellSideLength F : ℝ)) C S V z u (t + unitStep 0 i) := by
  have hF := h.frames z hz
  obtain ⟨H, G, hk⟩ := exists_homotopyKernels_patchDomain h hz
  obtain ⟨a, ha, ha', hc⟩ := exists_bond_in_patchChart h.ambient h.odd_side (S := S) (z := z) ht ht'
  have hκ := h.coldnessRatio_nonneg; have hC := h.kernelConst_nonneg
  set κ := Cs / (cellSideLength F : ℝ) with hκd
  have hb : ‖localForm S V (referenceFieldChain S V 0) z (primitiveDefect S V z u) a i‖ ≤
      1728 * C * curlKernelSource κ S V z u (patchSite S z a) +
        2 * κ * potentialNorm S V z u (patchSite S z (a + basisVector i)) := by
    unfold primitiveDefect
    rw [localForm_apply_add_fun, PatchDifferences.localForm_eq_latticeDifference_add, latticeDifference,
      localSection_potentialSection h u ha', localSection_potentialSection h u ha]
    simp only [centredPotential, localPotential, sub_sub_sub_cancel_right]
    rw [← add_assoc, hk.curl_formula _ a i ha ha']
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_plaquetteKernel_curl_le h hF hk.plaquette_bound u ha) ?_)
    rw [← norm_potentialSection u (Finset.mem_image_of_mem _ ha')]
    exact PatchDifferences.norm_remainderForm_bound hF _ ha ha'
  have cost (y) : 0 ≤ 1728 * C * curlKernelSource κ S V z u y :=
    mul_nonneg (by positivity) (curlKernelSource_nonneg hκ u y)
  have error (y) : 0 ≤ 2 * κ * potentialNorm S V z u y :=
    mul_nonneg (mul_nonneg (by norm_num) hκ) (potentialNorm_nonneg u y)
  have hcost := cost t; have hcost' := cost (t + unitStep 0 i)
  have herr := error t; have herr' := error (t + unitStep 0 i)
  simp only [defectBound]; rcases hc with ⟨hs, e1, e2⟩ | ⟨hs, e1, e2⟩
  · rw [norm_localForm_of_sign_pos hs, e1, e2] at hb
    rcases hx with rfl | rfl <;> linarith only [hb, hcost', herr, herr']
  · rw [norm_localForm_of_sign_neg hs, e1, e2] at hb
    rcases hx with rfl | rfl <;> linarith only [hb, hcost, herr, herr']
end Patch
-- Norms
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs C : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
def curlTotal (Sr : (F.Site 0 → ℝ) → F.Cell → ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (z : F.Cell) : ℝ := ∑ x ∈ cellBall S z 20, Sr (curlNorm S V u) x
def formTotal (Md : (F.Site 0 → ℝ) → F.Cell → ℝ) (S : Finset F.Cell) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (z : F.Cell) : ℝ := ∑ x ∈ cellBall S z 20, Md (PatchDifferences.formNormOn S (toQuaternionForm u)) x
theorem curlTotal_nonneg (hN : CellNormFamily S Md Lf Sr σ K) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (z : F.Cell) : 0 ≤ curlTotal Sr S V u z := Finset.sum_nonneg fun _ _ => hN.isSeminorm_source.nonneg _ _
theorem formTotal_nonneg (hN : CellNormFamily S Md Lf Sr σ K) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (z : F.Cell) : 0 ≤ formTotal Md S u z := Finset.sum_nonneg fun _ _ => hN.isSeminorm_base.nonneg _ _
/-- Restriction by the patch indicator contracts any of the local seminorms. -/
theorem seminorm_restrictToPatch_le {M : (F.Site 0 → ℝ) → F.Cell → ℝ} (hM : IsCellSeminorm S M)
    (f : F.Site 0 → ℝ) (x z : F.Cell) : M (restrictToPatch S z f) x ≤ M f x := by
  refine hM.mono_abs _ _ _ fun t _ => ?_
  by_cases ht : t ∈ patchSiteSet S z <;> simp [restrictToPatch, ht]

theorem target_kernel_le (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K) (hz : z ∈ S) (D : F.Site 0 → ℝ) {E : ℝ}
    (hD : ∑ x ∈ cellBall S z 20, Md D x ≤ E) (y : F.Cell) :
    Lf (patchCubicKernel S z D) y ≤ K * (K * (cellSideLength F : ℝ) * E) := by
  have hL : 0 ≤ (cellSideLength F : ℝ) := by unfold cellSideLength; positivity
  refine (hN.kernel_le z hz D y).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ K * (cellSideLength F : ℝ)))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => (hN.source_le _ x).trans ?_
  exact mul_le_mul_of_nonneg_left (seminorm_restrictToPatch_le hN.isSeminorm_base D x z) (by positivity)

theorem sum_bondsOf_cubicKernel_le (P : Finset Lattice4) (x : Lattice4) (h : Lattice4 → ℝ) (hh : ∀ a, 0 ≤ h a) :
    ∑ b ∈ bondsOf P, cubicKernel (x - b.1) * (h b.1 + h (b.1 + basisVector b.2)) ≤
      36 * ∑ a ∈ P, cubicKernel (x - a) * h a := by
  rw [bondsOf, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  let T := ∑ a ∈ P, cubicKernel (x - a) * h a
  refine le_trans (b := ∑ _ : Fin 4, 9 * T) (Finset.sum_le_sum fun i _ => ?_) (by simp [T]; ring_nf <;> exact le_rfl)
  let Q := P.filter fun a => a + basisVector i ∈ P
  have first : ∑ a ∈ Q, cubicKernel (x - a) * h a ≤ T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
      mul_nonneg (PatchPotentials.cubicKernel_nonneg _) (hh _)
  have last := PatchPotentials.sum_cubicKernel_shift_le (P := P) (Q := Q) x (basisVector i)
    1 (LatticePaths.supNorm_basisVector i).le h hh (fun a ha => (Finset.mem_filter.mp ha).2)
  rw [← Finset.sum_filter]; simp only [mul_add, Finset.sum_add_distrib]; norm_num at last
  unfold T at *
  linarith
theorem norm_pathSum_le {l c P H G C} (hk : HomotopyKernels l c P H G C) (hC : 0 ≤ C)
    (w : Lattice4 → Fin 4 → ℍ[ℝ]) (h : Lattice4 → ℝ) (hh : ∀ a, 0 ≤ h a)
    (step : ∀ a ∈ P, ∀ i, a + basisVector i ∈ P → ‖w a i‖ ≤ h a + h (a + basisVector i)) (x : Lattice4) :
    ‖∑ b ∈ bondsOf P, G x b • w b.1 b.2‖ ≤ 36 * C * ∑ a ∈ P, cubicKernel (x - a) * h a := by
  refine (norm_sum_le _ _).trans ?_
  have h1 (b) (hb : b ∈ bondsOf P) : ‖G x b • w b.1 b.2‖ ≤
      C * (cubicKernel (x - b.1) * (h b.1 + h (b.1 + basisVector b.2))) := by
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul (hk.bond_bound x b) (step _ (Finset.mem_product.1 hb1).1 _ hb2)
      (norm_nonneg _) (mul_nonneg hC (cubicKernel_nonneg _))
  refine (Finset.sum_le_sum h1).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_bondsOf_cubicKernel_le P x h hh) hC).trans_eq (by ring)
/-- Control a potential, a transition between potentials, or a mean-free
section by a common endpoint bound. Moving the cubic kernel by one edge
costs at most a factor of eight, so we can charge both endpoints directly.
The term q allows a nonzero cell average on overlaps. -/
theorem target_kernel_and_mean_le (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K) (hz : z ∈ S)
    {l c P H G} (hk : HomotopyKernels l c P H G C) (hC : 0 ≤ C) (hP : P ⊆ patchDomain S z) (hcell : cellOffsets F ⊆ P)
    (φ : Lattice4 → ℍ[ℝ]) (w : Lattice4 → Fin 4 → ℍ[ℝ]) (center : ℍ[ℝ])
    (path : ∀ x ∈ P, ‖φ x - center‖ = ‖randomPathMean l c w x‖) (D : F.Site 0 → ℝ) (hD : ∀ t, 0 ≤ D t)
    (step : ∀ a ∈ P, ∀ i, a + basisVector i ∈ P → ‖w a i‖ ≤ D (patchSite S z a) + D (patchSite S z (a + basisVector i)))
    {E : ℝ} (hT : ∑ x ∈ cellBall S z 20, Md D x ≤ E) {q : ℝ} (hq : 0 ≤ q) {y : F.Cell} (hy : cellSupDist y z ≤ 22)
    (f : F.Site 0 → ℝ) (hf : ∀ t ∈ cellSites S y, f t = 0 ∨
      ∃ a ∈ P, patchSite S z a = t ∧ |f t| ≤ ‖φ a - cellMean F φ‖ + q) :
    Lf f y ≤ 36 * C * (K ^ 2 + K ^ 5) * (cellSideLength F : ℝ) * E + K ^ 2 * (cellSideLength F : ℝ) * (σ z * q) := by
  have he := closedOrthant_signs S z
  have hL : 0 < (cellSideLength F : ℝ) := by exact_mod_cast BlockAverages.cellSideLength_pos (F := F) hodd.pos
  let W := patchCubicKernel S z D
  let m := (1 / (cellSideLength F : ℝ) ^ 4) * ∑ x ∈ cellOffsets F, W (patchSite S z x)
  have hm0 : 0 ≤ m := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => patchCubicKernel_nonneg hD _)
  have hm : σ z * m ≤ K * Md W z / (cellSideLength F : ℝ) := by
    unfold m; simpa only [sum_cellOffsets_patchSite hodd he] using scale_mul_cellMean_le hN hodd hz W
  have hW := target_kernel_le hK hN hz D hT
  have hmean : σ z * m ≤ K ^ 3 * E := by
    refine hm.trans ?_; rw [div_le_iff₀ hL]
    exact (mul_le_mul_of_nonneg_left ((hN.base_le_target W z).trans (hW z)) hK).trans_eq (by ring)
  have hc := (hN.const_le y).trans (mul_le_mul_of_nonneg_left
    (hN.scale_le_of_near y z hy) (by positivity : 0 ≤ K * (cellSideLength F : ℝ)))
  let C₀ := 36 * C
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hpoint {a} (ha : a ∈ P) : ‖φ a - center‖ ≤ C₀ * W (patchSite S z a) := by
    rw [path a ha, hk.pathMean_eq _ a ha]
    refine (norm_pathSum_le hk hC w (fun x => D (patchSite S z x)) (fun _ => hD _) step a).trans ?_
    unfold W; rw [patchCubicKernel_patchSite_eq hamb hodd (S := S) (z := z) D (hP ha)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => mul_nonneg (cubicKernel_nonneg _) (hD _)) hC₀
  have hq' : 0 ≤ C₀ * m + q := by positivity
  refine le_trans (b := Lf (fun t => C₀ * W t + (C₀ * m + q) * 1) y) ?_ ?_
  · refine hN.isSeminorm_target.mono_abs _ _ _ fun t ht => ?_
    rcases hf t ht with h0 | ⟨a, ha, rfl, h⟩
    · rw [h0, abs_zero]; exact abs_nonneg _
    refine h.trans ?_; rw [mul_one, ← add_assoc]
    refine le_trans (add_le_add_left ?_ q) (le_abs_self _)
    exact PatchDifferences.norm_sub_cellMean_le_of_endpoint_bound (F := F) hodd.pos φ center
      (fun x => W (patchSite S z x)) C₀ a (hpoint ha) (fun _ hx => hpoint (hcell hx))
  · refine (hN.isSeminorm_target.add_le _ _ _).trans ?_
    rw [hN.isSeminorm_target.smul, hN.isSeminorm_target.smul (C₀ * m + q) (fun _ => 1),
      abs_of_nonneg hC₀, abs_of_nonneg hq']
    refine (add_le_add (mul_le_mul_of_nonneg_left (hW y) hC₀) (mul_le_mul_of_nonneg_left hc hq')).trans ?_
    change _ ≤ C₀ * (K ^ 2 + K ^ 5) * (cellSideLength F : ℝ) * E + _
    linear_combination C₀ * K ^ 2 * (cellSideLength F : ℝ) * hmean

theorem target_curlKernelSource_le (h : PotentialSetting S V Cs C) (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K)
    (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (y : F.Cell) : Lf (curlKernelSource
    (Cs / (cellSideLength F : ℝ)) S V z u) y ≤ K * (curlTotal Sr S V u z + 24 * Cs * K * formTotal Md S u z) := by
  have hκ := h.coldnessRatio_nonneg
  have hNp := h.cellSideLength_pos
  refine (hN.kernel_le z hz _ y).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [curlTotal, formTotal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => (seminorm_restrictToPatch_le hN.isSeminorm_source _ x z).trans ?_
  unfold curlSource; refine (hN.isSeminorm_source.add_le _ _ x).trans (add_le_add le_rfl ?_)
  have hc : 0 ≤ 24 * (Cs / (cellSideLength F : ℝ)) := by positivity
  rw [hN.isSeminorm_source.smul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hN.source_le _ x) hc).trans_eq (by field_simp)
def potentialConstant (K C : ℝ) : ℝ := 36 * C * (K ^ 2 + K ^ 5)
theorem potentialConstant_nonneg (hK : 0 ≤ K) (hC : 0 ≤ C) : 0 ≤ potentialConstant K C := by
  unfold potentialConstant; positivity
def nearTotal (Md Sr : (F.Site 0 → ℝ) → F.Cell → ℝ) (Cs : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (z : F.Cell) : ℝ := curlTotal Sr S V u z + Cs * formTotal Md S u z
theorem nearTotal_nonneg (hc : 0 ≤ Cs) (hN : CellNormFamily S Md Lf Sr σ K)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (z : F.Cell) : 0 ≤ nearTotal Md Sr Cs S V u z :=
  add_nonneg (curlTotal_nonneg hN u z) (mul_nonneg hc (formTotal_nonneg hN u z))
/-- The scaled potential has the same local bound in every cell.
Outside the patch its seminorm vanishes. -/
theorem target_potentialNorm_le (h : PotentialSetting S V Cs C) (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K)
    (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (y : F.Cell) : Cs /
    (cellSideLength F : ℝ) * Lf (potentialNorm S V z u) y ≤ potentialConstant K C * nearTotal Md Sr Cs S V u z := by
  have hp := potentialConstant_nonneg hK h.kernelConst_nonneg
  by_cases hy : cellSupDist y z ≤ 22
  case neg =>
    have hzero : Lf (potentialNorm S V z u) y = 0 := by
      refine PatchDifferences.cellSeminorm_eq_zero_of_vanish hN.isSeminorm_target fun x hx =>
        PatchDifferences.restrictToPatch_of_not_mem ?_
      rintro hx'; obtain ⟨m, hm, hreg⟩ := h.regular
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
      have hd := (enclosingCell_patchSite h.odd_side hreg hm ha).2
      rw [(Finset.mem_filter.mp hx).2] at hd; omega
    simpa only [hzero, mul_zero] using mul_nonneg hp (nearTotal_nonneg h.coldness_nonneg hN u z)
  obtain ⟨H, G, hk⟩ := exists_homotopyKernels_patchDomain h hz
  let ξ := localPotential S V (referenceFieldChain S V 0) z (toQuaternionForm u)
  let f := PatchDifferences.formNormOn S (toQuaternionForm u)
  -- The primitive itself is the path average, so its bound needs only the input form.
  let w := localForm S V (referenceFieldChain S V 0) z (toQuaternionForm u)
  have hpt (t : F.Site 0) (_ : t ∈ cellSites S y) :
      potentialNorm S V z u t = 0 ∨ ∃ a ∈ patchDomain S z, patchSite S z a = t ∧
      |potentialNorm S V z u t| ≤ ‖ξ a - cellMean F ξ‖ + 0 := by
    by_cases ht : t ∈ patchSiteSet S z
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht; refine .inr ⟨a, ha, rfl, ?_⟩
      rw [potentialNorm, restrictToPatch_of_mem ht, h.patchChart_patchSite ha,
        abs_of_nonneg (norm_nonneg _), add_zero] <;> exact le_rfl
    · exact .inl (PatchDifferences.restrictToPatch_of_not_mem ht)
  have h1 := target_kernel_and_mean_le h.ambient h.odd_side hK hN hz hk h.kernelConst_nonneg
    (Finset.Subset.refl _) (fun _ hx => mem_patchDomain_of_mem_cellOffsets hz h.odd_side.pos hx)
    ξ w 0 (fun a _ => by rw [sub_zero] <;> rfl) f (zero_le_formNormOn _)
    (fun _ ha _ ha' => norm_localForm_le h _ ha ha') (le_refl (formTotal Md S u z))
    (le_refl 0) hy (potentialNorm S V z u) hpt
  rw [mul_zero, mul_zero, add_zero] at h1; refine (mul_le_mul_of_nonneg_left h1 h.coldnessRatio_nonneg).trans ?_
  have hNpos := h.cellSideLength_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (curlTotal_nonneg hN u z)) hp)
  unfold potentialConstant; field_simp
def defectConstant (K C : ℝ) : ℝ := 1728 * C * K * (1 + 24 * K) + 4 * potentialConstant K C
theorem defectConstant_nonneg (hK : 0 ≤ K) (hC : 0 ≤ C) : 0 ≤ defectConstant K C := by
  have := potentialConstant_nonneg hK hC
  unfold defectConstant; positivity
theorem target_defectBound_le (h : PotentialSetting S V Cs C)
    (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K) (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (y : F.Cell) : Lf (defectBound (Cs / (cellSideLength F : ℝ)) C S V z u) y ≤
      defectConstant K C * (curlTotal Sr S V u z + Cs * formTotal Md S u z) := by
  have hC := h.kernelConst_nonneg
  have hNp := h.cellSideLength_pos
  have hc0 := h.coldness_nonneg
  have h1 := target_curlKernelSource_le h hK hN hz u y
  have h2 := target_potentialNorm_le h hK hN hz u y; unfold nearTotal at h2
  set M1 := curlTotal Sr S V u z with hM1
  set M2 := formTotal Md S u z with hM2
  have hM10 : 0 ≤ M1 := curlTotal_nonneg hN u z
  have hM20 : 0 ≤ M2 := formTotal_nonneg hN u z
  unfold defectBound defectConstant; refine (hN.isSeminorm_target.add_le _ _ y).trans ?_
  rw [hN.isSeminorm_target.smul, hN.isSeminorm_target.smul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1728 * C)
  have h5 : 0 ≤ 1728 * C * K * (24 * K * M1 + Cs * M2) := by positivity
  linarith only [h2, h4, h5]
end YangMills.Construction.PatchPotentials
end

namespace YangMills.Construction.CellKernels
open BlockAverages GaugeMap
variable {F : BlockFrame}
theorem card_cellSites_le (hodd : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) : (cellSites S z).card ≤
    (F.blockSide ^ F.top) ^ 4 := BlockLines.card_sites_in_cell_le hodd z _ fun x hx => (Finset.mem_filter.mp hx).2
theorem weightedLpNormOnCell_le_of_exponent_lt (hodd : Odd F.blockSide) {Q P : ℝ} (hQ : 0 < Q) (hQP : Q < P)
    (hd : 1 / Q - 1 / P = 1 / 4) (S : Finset F.Cell) (w f : F.Site 0 → ℝ) (z : F.Cell) :
    weightedLpNormOnCell Q S w f z ≤ 1 * (cellSideLength F : ℝ) * weightedLpNormOnCell P S w f z := by
  have h := lpNorm_le_card_rpow_mul_lpNorm (cellSites S z) (fun x => |w x * f x|) (fun _ => abs_nonneg _) hQ hQP
  simp only [weightedLpNormOnCell]; refine h.trans ?_; rw [one_mul]
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  rw [hd, PatchPotentials.cellSideLength_cast]
  have hc : ((cellSites S z).card : ℝ) ≤ ((F.blockSide : ℝ) ^ F.top) ^ 4 := by
    exact_mod_cast card_cellSites_le hodd S z
  refine (Real.rpow_le_rpow (by positivity) hc (by norm_num)).trans_eq ?_
  simpa only [one_div, Nat.cast_ofNat] using
    Real.pow_rpow_inv_natCast (show 0 ≤ (F.blockSide : ℝ) ^ F.top by positivity) (by decide : (4 : ℕ) ≠ 0)
end YangMills.Construction.CellKernels
