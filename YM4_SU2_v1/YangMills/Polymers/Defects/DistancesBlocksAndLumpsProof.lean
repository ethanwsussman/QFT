import YangMills.Polymers.Defects.SitesOfBlocksAndCells
import YangMills.Minimizers.Defects.AShellIsFilled
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours
open BlockAverages
alias supDist_le_iff := FrameDistance.supDist_le_iff
alias supDist_comm := FrameDistance.supDist_comm
alias supDist_triangle := FrameDistance.supDist_triangle
theorem period_pos (hL : 0 < F.blockSide) (hs : ∀ i, 0 < F.extent i) (j : ℕ) (i : Fin 4) : 0 < F.period j i :=
  Nat.mul_pos (hs i) (pow_pos hL _)
theorem two_mul_half_pred_add_one_of_odd {L : ℕ} (hL : Odd L) : 2 * (((L : ℤ) - 1) / 2) + 1 = L := by
  obtain ⟨k, rfl⟩ := hL
  push_cast; omega
end YangMills.Construction.LumpContours

noncomputable section
namespace YangMills.Construction.HoleFilling
open BlockAverages LatticeFractionalIntegration LumpContours ShellFilling Holes
abbrev LatticePoint : Type := LatticeFractionalIntegration.Lattice4
def fineScale (F : BlockFrame) : ℕ := F.blockSide ^ F.depth
theorem odd_fineScale (hL : Odd F.blockSide) : Odd (fineScale F) := hL.pow
def embedOffset (o : F.Site F.depth) (v : LatticePoint) : F.Site 0 :=
  siteOfCoords 0 fun i => (fineScale F : ℤ) * siteCoords o i + v i
theorem embedOffset_add (o : F.Site F.depth) (v d : LatticePoint) :
    embedOffset o (v + d) = embedOffset o v + siteOfCoords 0 d := funext fun i => by
  simp [embedOffset, siteOfCoords, add_assoc]
theorem embedOffset_add_basisVector (o : F.Site F.depth) (v : LatticePoint) (i : Fin 4) :
    embedOffset o (v + basisVector i) = embedOffset o v + unitStep 0 i := embedOffset_add _ _ _
def leastOffset (o : F.Site F.depth) (z : F.Site 0) : LatticePoint :=
  fun i => (z i - siteOfCoords 0 (fun k => (fineScale F : ℤ) * siteCoords o k) i).valMinAbs
theorem leastOffset_embedOffset (o : F.Site F.depth) (v : LatticePoint)
    (hv : ∀ i, 2 * |v i| < (F.period 0 i : ℤ)) : leastOffset o (embedOffset o v) = v := funext fun i => by
  simp only [leastOffset, embedOffset, siteOfCoords, Int.cast_add, add_sub_cancel_left]
  exact valMinAbs_intCast_of_small (Or.inr (hv i))
theorem siteOfCoords_eq_embedOffset (o : F.Site F.depth) (e r : LatticePoint) :
    (siteOfCoords 0 (fun k => (F.blockSide : ℤ) ^ (F.depth - 0) *
        siteCoords (o + siteOfCoords F.depth e : F.Site F.depth) k + r k) : F.Site 0) =
      embedOffset o (fun k => (fineScale F : ℤ) * e k + r k) := funext fun i => by
  simp only [embedOffset, siteOfCoords, fineScale, Nat.sub_zero, Nat.cast_pow, Int.cast_add]
  rw [intCast_mul_eq_of_eq (period_zero_eq (F := F) F.depth (Nat.le_succ _) i) (siteCoords_add_cast o e i)]
  push_cast; ring
def ballRadius (H : Hole F) : ℝ := ((H.radius : ℝ) + 1) * (fineScale F : ℝ)
def latticeBall (l : ℝ) : Finset LatticePoint := Fintype.piFinset fun _ : Fin 4 => Finset.Icc ⌈-(1.95 * l)⌉ ⌊1.95 * l⌋
theorem mem_latticeBall (l : ℝ) (x : LatticePoint) : x ∈ latticeBall l ↔ IsWithinSupDist 0 (1.95 * l) x := by
  simp only [latticeBall, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
    IsWithinSupDist, Pi.zero_apply, sub_zero, abs_le]
theorem isWithin_iff_int (H : Hole F) (x : LatticePoint) : IsWithinSupDist 0 (1.95 * ballRadius H) x ↔
      ∀ i, 100 * |x i| ≤ 195 * (((H.radius : ℤ) + 1) * (fineScale F : ℤ)) := forall_congr' fun i => by
  simp only [Pi.zero_apply, sub_zero, ballRadius]; rw [← Int.cast_le (R := ℝ)]; push_cast
  constructor <;> intro h <;> linarith
theorem isBeyond_iff_int (H : Hole F) (x : LatticePoint) :
    IsBeyondSupDist 0 (ballRadius H) x ↔ ∃ i, ((H.radius : ℤ) + 1) * (fineScale F : ℤ) ≤ |x i| := by
  refine exists_congr fun i => ?_
  simp only [Pi.zero_apply, sub_zero, ballRadius]; rw [← Int.cast_le (R := ℝ)]
  push_cast <;> rfl
def torusBall (H : Hole F) : Finset (F.Site 0) := (latticeBall (ballRadius H)).image (embedOffset H.centre)
theorem mem_latticeBall_iff_int (H : Hole F) (v : LatticePoint) :
    v ∈ latticeBall (ballRadius H) ↔ ∀ i, 100 * |v i| ≤ 195 * (((H.radius : ℤ) + 1) * (fineScale F : ℤ)) :=
  (mem_latticeBall (ballRadius H) v).trans (isWithin_iff_int H v)
theorem mem_thicken_singleton_iff {o x : F.Site F.depth} {m : ℕ} :
    x ∈ thicken m {o} ↔ ∃ e : LatticePoint, (∀ i, |e i| ≤ (m : ℤ)) ∧ o + siteOfCoords F.depth e = x := by
  simp only [thicken, Finset.singleton_biUnion, Finset.mem_image,
    BlockLevels.mem_centredCube_iff, BlockAverages.centredCube_halfWidth m rfl]
theorem embedOffset_mem_cutBelow_outer (hL : Odd F.blockSide) (H : Hole F) (hR : 99 ≤ H.radius) {v : LatticePoint}
    (hv : v ∈ latticeBall (ballRadius H)) : embedOffset H.centre v ∈ cutBelow 0 H.outerBox := by
  obtain ⟨e, r, hr, hc⟩ := centredCube_exists_remainder (odd_fineScale hL) v
  have hb := (mem_latticeBall_iff_int H v).1 hv
  have he : ∀ i, |e i| ≤ 2 * (H.radius : ℤ) :=
    PatchPoints.abs_cell_quotient_le hr hc fun i => by
      have hR' : (99 : ℤ) ≤ H.radius := by exact_mod_cast hR
      linarith only [hb i, mul_nonneg (sub_nonneg.mpr hR') (Int.natCast_nonneg (fineScale F)),
        Int.natCast_nonneg (fineScale F)]
  refine Finset.mem_biUnion.2 ⟨H.centre + siteOfCoords F.depth e,
    mem_thicken_singleton_iff.2 ⟨e, by simpa using he, rfl⟩, ?_⟩
  rw [show v = fun k => (fineScale F : ℤ) * e k + r k from funext hc]
  exact Finset.mem_image.2 ⟨r, hr, siteOfCoords_eq_embedOffset H.centre e r⟩
theorem exists_offset_of_mem_cutBelow_inner (hL : Odd F.blockSide) (H : Hole F) {z : F.Site 0}
    (hz : z ∈ cutBelow 0 H.innerBox) :
    ∃ v : LatticePoint, embedOffset H.centre v = z ∧ ∀ i, |v i| < ((H.radius : ℤ) + 1) * (fineScale F : ℤ) := by
  unfold cutBelow at hz; obtain ⟨f, hf, hzf⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨e, he, rfl⟩ := mem_thicken_singleton_iff.1 hf
  unfold sitesBelow at hzf; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hzf
  refine ⟨fun k => (fineScale F : ℤ) * e k + h k, (siteOfCoords_eq_embedOffset _ e h).symm, fun i => ?_⟩
  have hp : (0 : ℤ) < fineScale F := by exact_mod_cast (odd_fineScale hL).pos
  have hsmall : |h i| ≤ ((fineScale F : ℤ) - 1) / 2 := BlockLevels.mem_centredCube_iff.1 hh i
  refine (abs_add_le _ _).trans_lt ?_; rw [abs_mul, abs_of_pos hp, add_mul, one_mul, mul_comm (fineScale F : ℤ)]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (he i) hp.le) (by omega)
theorem plaquetteHolonomy_eq {j : ℕ} (U : F.GaugeField j) : type_of% (@PlaquetteExpansion.plaquetteHolonomy_eq F j U) :=
  @PlaquetteExpansion.plaquetteHolonomy_eq F j U
theorem plaquetteEnergy_eq (U : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) :
    plaquetteEnergy U p = ‖((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 2 / 2 := by
  rw [GaugeFixing.norm_coe_sub_one_sq]; unfold plaquetteEnergy; ring
theorem latticePlaquette_swap (X : LatticePoint → Fin 4 → UnitQuaternion) (v : LatticePoint) (μ ν : Fin 4) :
    latticePlaquette X v ν μ = (latticePlaquette X v μ ν)⁻¹ := by
  simp only [latticePlaquette, mul_inv_rev, inv_inv, mul_assoc]
def torusBallPlaquettes (H : Hole F) : Finset (F.Site 0 × Fin 4 × Fin 4) :=
  ((orientedPlaquettesOf (latticeBall (ballRadius H))).filter fun p => p.2.1 < p.2.2).image
    (fun p => (embedOffset H.centre p.1, p.2.1, p.2.2))
theorem small_ball_offset (hL : Odd F.blockSide) (hs : ∀ i, 64 ≤ F.extent i) (H : Hole F)
    (hRL : H.radius + 1 ≤ F.blockSide) {v : LatticePoint} (hv : v ∈ latticeBall (ballRadius H))
    (i : Fin 4) : 2 * |v i| < (F.period 0 i : ℤ) := by
  have h1 : 64 * ((F.blockSide : ℤ) * (fineScale F : ℤ)) ≤ (F.period 0 i : ℤ) := by
    rw [period_zero_eq (F := F) F.depth (Nat.le_succ _) i, ColdStepAtMirrorFrames.MinimizingChart.period_depth,
      Nat.cast_mul, mul_assoc, fineScale, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (by positivity)
  have hM : (0 : ℤ) < fineScale F := by exact_mod_cast (odd_fineScale hL).pos
  have h3 : ((H.radius : ℤ) + 1) ≤ F.blockSide := by exact_mod_cast hRL
  have h4 := mul_le_mul_of_nonneg_right h3 hM.le
  have h5 := (mem_latticeBall_iff_int H v).mp hv i
  suffices h8 : (1 : ℤ) ≤ (F.blockSide : ℤ) * (fineScale F : ℤ) by omega
  nlinarith [(show (1 : ℤ) ≤ F.blockSide by exact_mod_cast hL.pos)]
theorem embedOffset_inj (hL : Odd F.blockSide) (hs : ∀ i, 64 ≤ F.extent i) (H : Hole F)
    (hRL : H.radius + 1 ≤ F.blockSide) : Set.InjOn (embedOffset H.centre) (latticeBall (ballRadius H)) := by
  intro v hv w hw he; have e := congrArg (leastOffset H.centre) he
  rwa [leastOffset_embedOffset _ v (small_ball_offset hL hs H hRL hv),
    leastOffset_embedOffset _ w (small_ball_offset hL hs H hRL hw)] at e
theorem embedOffset_mem_cutBelow_annulus (hL : Odd F.blockSide) (hs : ∀ i, 64 ≤ F.extent i)
    (H : Hole F) (hR : 99 ≤ H.radius) (hRL : H.radius + 1 ≤ F.blockSide)
    {v : LatticePoint} (hv : v ∈ latticeBall (ballRadius H))
    (hf : ∃ i, ((H.radius : ℤ) + 1) * (fineScale F : ℤ) ≤ |v i|) : embedOffset H.centre v ∈ cutBelow 0 H.annulus := by
  obtain ⟨z, hz, hin⟩ := Finset.mem_biUnion.1 (embedOffset_mem_cutBelow_outer hL H hR hv)
  refine Finset.mem_biUnion.2 ⟨z, Finset.mem_sdiff.2 ⟨hz, fun h => ?_⟩, hin⟩
  -- An inner site has a small lift. Uniqueness within the ball identifies
  -- that lift with v, contradicting the exterior coordinate.
  obtain ⟨w, heq, hw⟩ := exists_offset_of_mem_cutBelow_inner hL H (Finset.mem_biUnion.2 ⟨z, h, hin⟩)
  have hw' : w ∈ latticeBall (ballRadius H) :=
    (mem_latticeBall_iff_int H w).2 fun i => by
      have := hw i
      have := abs_nonneg (w i); omega
  have e : w = v := embedOffset_inj hL hs H hRL hw' hv heq; obtain ⟨i, hi⟩ := hf
  subst w; exact (not_lt_of_ge hi) (hw i)
theorem plaquetteEmbedding_inj {α : Type} {E : LatticePoint → α} {P : Finset LatticePoint} (hE : Set.InjOn E P) :
    Set.InjOn (fun p : LatticePoint × Fin 4 × Fin 4 => (E p.1, p.2.1, p.2.2))
        ((orientedPlaquettesOf P).filter (fun p => p.2.1 < p.2.2) : Finset (LatticePoint × Fin 4 × Fin 4)) := by
  intro p hv q hw he
  simp only [Finset.coe_filter, Set.mem_setOf_eq, orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at hv hw
  exact Prod.ext (hE hv.1.1 hw.1.1 (congrArg Prod.fst he)) (congrArg (@Prod.snd α (Fin 4 × Fin 4)) he)
def pullbackField (U : F.GaugeField 0) (o : F.Site F.depth) : LatticePoint → Fin 4 → UnitQuaternion :=
  fun v i => U (embedOffset o v) i
theorem plaquetteDefect_eq_two_mul (X : LatticePoint → Fin 4 → UnitQuaternion) (P : Finset LatticePoint) :
    plaquetteDefect P X = 2 * ∑ p ∈ (orientedPlaquettesOf P).filter (fun p => p.2.1 < p.2.2),
      ‖((latticePlaquette X p.1 p.2.1 p.2.2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 2 := by
  unfold ShellFilling.plaquetteDefect
  rw [← Finset.sum_filter_add_sum_filter_not (orientedPlaquettesOf P) (fun p => p.2.1 < p.2.2), two_mul]; congr 1
  refine Finset.sum_equiv ((Equiv.refl LatticePoint).prodCongr (Equiv.prodComm (Fin 4) (Fin 4))) ?_ ?_
  · rintro ⟨x, i, j⟩; rw [Finset.mem_filter, Finset.mem_filter]
    change ((x, i, j) ∈ orientedPlaquettesOf P ∧ ¬ i < j) ↔ ((x, j, i) ∈ orientedPlaquettesOf P ∧ j < i)
    simp only [orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, not_lt]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    · exact ⟨⟨h1, h2.symm, h4, h3, by rwa [add_right_comm]⟩, lt_of_le_of_ne h6 h2.symm⟩
    · exact ⟨⟨h1, h2.symm, h4, h3, by rwa [add_right_comm]⟩, h6.le⟩
  · rintro ⟨x, i, j⟩ _
    change ‖(latticePlaquette X x i j : ℍ[ℝ]) - 1‖ ^ 2 = ‖(latticePlaquette X x j i : ℍ[ℝ]) - 1‖ ^ 2
    rw [latticePlaquette_swap, BlockAverages.norm_coe_inv_sub_one]
private theorem plaquetteDefect_eq_sum_image {j : ℕ} (U : F.GaugeField j) {P : Finset LatticePoint}
    {E : LatticePoint → F.Site j} {X : LatticePoint → Fin 4 → UnitQuaternion}
    (hstep : ∀ v i, E (v + basisVector i) = E v + unitStep j i) (hE : Set.InjOn E P) (hX : ∀ v ∈ P, U (E v) = X v) :
    ShellFilling.plaquetteDefect P X = 2 * ∑ p ∈ ((orientedPlaquettesOf P).filter
      (fun p => p.2.1 < p.2.2)).image (fun p => (E p.1, p.2.1, p.2.2)), BlockAverages.plaquetteDefect U p ^ 2 := by
  rw [plaquetteDefect_eq_two_mul, Finset.sum_image (plaquetteEmbedding_inj hE)]
  refine congrArg (fun a : ℝ => 2 * a) (Finset.sum_congr rfl ?_); rintro ⟨v, μ, ν⟩ hq
  simp only [orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
  obtain ⟨⟨h1, _, h3, h4, _⟩, _⟩ := hq
  simp only [BlockAverages.plaquetteDefect, plaquetteHolonomy_eq, latticePlaquette, ← hstep, hX v h1, hX _ h3, hX _ h4]
theorem plaquetteDefect_pullback_le {j : ℕ} (U : F.GaugeField j) (P : Finset LatticePoint)
    (S : Finset (F.Site j)) (E : LatticePoint → F.Site j) (hstep : ∀ v i, E (v + basisVector i) = E v + unitStep j i)
    (hE : Set.InjOn E P) (hS : ∀ v ∈ P, E v ∈ S) : ShellFilling.plaquetteDefect P (fun v i => U (E v) i) ≤
    2 * ∑ p ∈ cutPlaquettes S, BlockAverages.plaquetteDefect U p ^ 2 := by
  rw [plaquetteDefect_eq_sum_image U (X := fun v => U (E v)) hstep hE (fun _ _ => rfl)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => sq_nonneg _)) (by norm_num)
  · intro p hmem; obtain ⟨⟨v, μ, ν⟩, hp, rfl⟩ := Finset.mem_image.1 hmem
    simp only [orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hp; refine LumpContours.mem_cutPlaquettes.2 ⟨hS v h1, h6, ?_⟩
    simp only [plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff, ← hstep]
    exact ⟨hS v h1, hS _ h3, hS _ h4, hS _ h5⟩
theorem plaquetteDefect_shell_le (hL : Odd F.blockSide) (hs : ∀ i, 64 ≤ F.extent i) (H : Hole F)
    (hR : 99 ≤ H.radius) (hRL : H.radius + 1 ≤ F.blockSide) (U : F.GaugeField 0) (Sh : Finset LatticePoint)
    (hSh : ∀ x, x ∈ Sh ↔ x ∈ latticeBall (ballRadius H) ∧ IsBeyondSupDist 0 (ballRadius H) x) :
    plaquetteDefect Sh (pullbackField U H.centre) ≤ 4 * H.annulusEnergy U := by
  refine (plaquetteDefect_pullback_le U Sh (cutBelow 0 H.annulus) (embedOffset H.centre)
    (embedOffset_add_basisVector H.centre) ((embedOffset_inj hL hs H hRL).mono
      (fun x hx => ((hSh x).mp hx).1)) ?_).trans_eq ?_
  · exact fun x hx => embedOffset_mem_cutBelow_annulus hL hs H hR hRL
      ((hSh x).1 hx).1 ((isBeyond_iff_int H x).1 ((hSh x).1 hx).2)
  · simp only [Hole.annulusEnergy, plaquetteEnergy_eq, BlockAverages.plaquetteDefect, ← Finset.sum_div]; ring
-- A plaquette touching the inner 1.9-radius region fits in the filling ball.
-- This same lifting argument controls the untouched bonds outside the ball.
theorem mem_latticeBall_of_near {l : ℝ} (hl : 100 ≤ l) {v w : LatticePoint}
    (hv : ¬ IsBeyondSupDist 0 (1.9 * l) v) (hw : ∀ i, |w i - v i| ≤ 2) : w ∈ latticeBall l := by
  rw [mem_latticeBall l]; intro i; simp only [Pi.zero_apply, sub_zero]
  have hi : |(v i : ℝ)| < 1.9 * l := lt_of_not_ge fun h => hv ⟨i, by simpa using h⟩
  have hd : |(w i : ℝ) - (v i : ℝ)| ≤ 2 := by exact_mod_cast hw i
  have hu : |(w i : ℝ)| ≤ |(w i : ℝ) - (v i : ℝ)| + |(v i : ℝ)| := by
    simpa using abs_add_le ((w i : ℝ) - (v i : ℝ)) (v i : ℝ)
  linarith
theorem supDist_self {j : ℕ} (x : F.Site j) : supDist x x = 0 := by simp [supDist]
theorem eachHoleFilled (hS : shellFillingStatement) : eachHoleFilledStatement := by
  obtain ⟨c, C, hc, hC, hS⟩ := hS; refine ⟨c, C, hc, hC, fun F hL hs 𝓗 U₀ hH hApart => ?_⟩
  have hM := odd_fineScale hL
  have hRL : ∀ H ∈ 𝓗, H.radius + 1 ≤ F.blockSide := fun H hh => by
    obtain ⟨a, b, _⟩ := hH H hh; nlinarith
  have hR : ∀ H ∈ 𝓗, 99 ≤ H.radius := fun H hh => (hH H hh).1
  have hE (H : Hole F) : 0 ≤ H.annulusEnergy U₀ := Finset.sum_nonneg fun p _ => CutAction.plaquetteEnergy_nonneg U₀ p
  have hl : ∀ H ∈ 𝓗, (100 : ℝ) ≤ ballRadius H := fun H hh => by
    have h1 : (99 : ℝ) ≤ H.radius := by exact_mod_cast hR H hh
    have h2 : (1 : ℝ) ≤ fineScale F := by exact_mod_cast hM.pos
    unfold ballRadius; nlinarith
  have one (H) (hh : H ∈ 𝓗) : ∃ X' : LatticePoint → Fin 4 → UnitQuaternion,
      (∀ x, IsBeyondSupDist 0 (1.9 * ballRadius H) x → X' x = pullbackField U₀ H.centre x) ∧
      plaquetteDefect (latticeBall (ballRadius H)) X' ≤ C * (4 * H.annulusEnergy U₀) := by
    have hnn : 0 ≤ 4 * H.annulusEnergy U₀ := by linarith [hE H]
    have hsq : Real.sqrt (4 * H.annulusEnergy U₀) ^ 2 = 4 * H.annulusEnergy U₀ := Real.sq_sqrt hnn
    obtain ⟨X', h1, h2⟩ := hS (ballRadius H) (latticeBall (ballRadius H))
      ((latticeBall (ballRadius H)).filter (IsBeyondSupDist 0 (ballRadius H)))
      (pullbackField U₀ H.centre) (Real.sqrt (4 * H.annulusEnergy U₀)) (hl H hh) (mem_latticeBall (ballRadius H))
      (fun x => by simp only [Finset.mem_filter]) (Real.sqrt_nonneg _) (by rw [hsq]; exact (hH H hh).2.2)
      (by
        rw [hsq]
        exact plaquetteDefect_shell_le hL hs H (hR H hh) (hRL H hh) U₀ _ fun x => by
          simp only [Finset.mem_filter])
    exact ⟨X', h1, by rwa [hsq] at h2⟩
  choose! Xf hXf1 hXf2 using one
  have hin : ∀ H ∈ 𝓗, ∀ z ∈ torusBall H, z ∈ cutBelow 0 H.outerBox := fun H hh z hz => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz; exact embedOffset_mem_cutBelow_outer hL H (hR H hh) hv
  have hU (H) (hh : H ∈ 𝓗) (H') (hh' : H' ∈ 𝓗) (z) (hz : z ∈ torusBall H) (hz' : z ∈ torusBall H') : H = H' := by
    by_contra hne; obtain ⟨f, hf, hzf⟩ := Finset.mem_biUnion.1 (hin H hh z hz)
    obtain ⟨f', hf', hzf'⟩ := Finset.mem_biUnion.1 (hin H' hh' z hz')
    have e := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow (Nat.zero_le _) (Nat.le_succ _) hL hzf hzf'
    subst e; exact hApart H hh H' hh' hne ⟨f, hf, f, hf', by rw [supDist_self]; norm_num⟩
  -- The interpolation agrees on all outgoing directions together, so a
  -- site has just one patch choice, independent of the bond direction.
  set U' : F.GaugeField 0 := fun z =>
    if h : ∃ H ∈ 𝓗, z ∈ torusBall H then
      Xf h.choose (leastOffset h.choose.centre z) else U₀ z with hU'
  have hval (H) (hh : H ∈ 𝓗) (v) (hv : v ∈ latticeBall (ballRadius H)) : U' (embedOffset H.centre v) = Xf H v := by
    have m : embedOffset H.centre v ∈ torusBall H := Finset.mem_image_of_mem _ hv
    have hex : ∃ J ∈ 𝓗, embedOffset H.centre v ∈ torusBall J := ⟨H, hh, m⟩
    have e := hU _ hex.choose_spec.1 H hh _ hex.choose_spec.2 m; simp only [hU']
    rw [dif_pos hex, e, leastOffset_embedOffset H.centre v (small_ball_offset hL hs H (hRL H hh) hv)]
  have lift (H) (hh : H ∈ 𝓗) {z : F.Site 0} {μ ν : Fin 4} (hlt : μ < ν) (v : LatticePoint)
      (hx : embedOffset H.centre v ∈ plaquetteCorners (z, μ, ν))
      (hv : ¬ IsBeyondSupDist 0 (1.9 * ballRadius H) v) : (z, μ, ν) ∈ torusBallPlaquettes H := by
    obtain ⟨δ, hδ, hxe⟩ := HoleSites.exists_offset_of_mem_plaquetteCorners (p := (z, μ, ν)) hlt.ne hx
    simp only at hxe
    have hz : z = embedOffset H.centre (v - δ) := by
      have e1 := embedOffset_add H.centre (v - δ) δ; rw [sub_add_cancel] at e1
      rw [e1] at hxe; exact (add_right_cancel hxe).symm
    have hball : ∀ w : LatticePoint, (∀ k, |w k - v k| ≤ 2) → w ∈ latticeBall (ballRadius H) := fun w hw =>
      mem_latticeBall_of_near (hl H hh) hv hw
    refine Finset.mem_image.2 ⟨(v - δ, μ, ν), ?_, by rw [hz]⟩
    simp only [orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨⟨hball _ fun k => ?_, hlt.ne, hball _ fun k => ?_, hball _ fun k => ?_, hball _ fun k => ?_⟩, hlt⟩
    all_goals
      have a1 := hδ k
      have a2 := PeriodicLattice.IsometryInvariance.single_one_bounds μ k
      have a3 := PeriodicLattice.IsometryInvariance.single_one_bounds ν k
      simp only [Pi.add_apply, Pi.sub_apply, basisVector]; rw [abs_le]
      constructor <;> omega
  refine ⟨U', torusBallPlaquettes, @fun H hh p hp x hx => ?_, ?_, ?_, @fun H hh => ?_, ?_⟩
  · obtain ⟨⟨v, μ, ν⟩, hq, rfl⟩ := Finset.mem_image.1 hp
    simp only [orientedPlaquettesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hq
    have bo := fun {w : LatticePoint} (hw : w ∈ latticeBall (ballRadius H)) =>
      embedOffset_mem_cutBelow_outer hL H (hR H hh) hw
    simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact bo h1
    · rw [← embedOffset_add_basisVector]; exact bo h3
    · rw [← embedOffset_add_basisVector]; exact bo h4
    · rw [← embedOffset_add_basisVector, ← embedOffset_add_basisVector]; exact bo h5
  · rintro H hh ⟨z, μ, ν⟩ hlt ⟨x, hx, hxi⟩; simp only at hlt
    obtain ⟨v, rfl, hb⟩ := exists_offset_of_mem_cutBelow_inner hL H hxi
    refine lift H hh hlt v hx ?_; rintro ⟨i, hi⟩
    have hfar : IsBeyondSupDist 0 (ballRadius H) v :=
      ⟨i, (show ballRadius H ≤ 1.9 * ballRadius H by linarith [hl H hh]).trans hi⟩
    obtain ⟨k, hk⟩ := (isBeyond_iff_int H v).mp hfar; exact (not_lt_of_ge hk) (hb k)
  · rintro ⟨z, μ, ν⟩ hlt hno; simp only at hlt
    have same (y : F.Site 0) (hy : y ∈ plaquetteCorners (z, μ, ν)) : U' y = U₀ y := by
      by_cases hex : ∃ H ∈ 𝓗, y ∈ torusBall H
      · obtain ⟨H, hh, hyH⟩ := hex
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hyH; rw [hval H hh v hv]
        exact hXf1 H hh v (by by_contra h; exact hno H hh (lift H hh hlt v hy h))
      · exact dif_neg hex
    unfold plaquetteEnergy
    rw [plaquetteHolonomy_eq, plaquetteHolonomy_eq, same z (by simp [plaquetteCorners]),
      same (z + unitStep 0 μ) (by simp [plaquetteCorners]), same (z + unitStep 0 ν) (by simp [plaquetteCorners])]
  · have h2 := hXf2 H hh
    rw [plaquetteDefect_eq_sum_image U' (X := Xf H) (embedOffset_add_basisVector H.centre)
      (embedOffset_inj hL hs H (hRL H hh)) (hval H hh)] at h2
    simp only [torusBallPlaquettes, plaquetteEnergy_eq, ← Finset.sum_div]
    simp only [BlockAverages.plaquetteDefect] at h2; linarith
  · exact @fun z hz => dif_neg (fun ⟨H, hh, h⟩ => hz H hh (hin H hh z h))
end YangMills.Construction.HoleFilling
end
