import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
open scoped Classical
noncomputable section
open scoped Quaternion Topology
namespace YangMills.Construction.TranslatedDerivative
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative Estimates
open GaugeAlongMotion (coordinateCombination coordinateCombination_apply coordinateCombination_single)
variable {F : BlockFrame} {j k : ℕ}
section Directions
variable (Θ : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions → imaginaryQuaternions)
variable (c : F.Site j × Fin 4) (X : imaginaryQuaternions)
  (c' : Fin k → F.Site j × Fin 4) (X' : Fin k → imaginaryQuaternions)

def paramBond : Fin (k + 1) → F.Site j × Fin 4 := Fin.cons c c'

-- The first slot varies the outer translation, the remaining slots the inner one.
def paramMap (y : F.Site j) (i : Fin 4) :
    (Fin (k + 1) → ℝ) →L[ℝ] imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions := by
  exact coordinateCombination fun l =>
    if paramBond c c' l = (y, i) then
      (Fin.cons (X, 0, 0) (fun m => (0, X' m, 0)) :
        Fin (k + 1) → imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) l
    else 0

theorem paramMap_apply (y : F.Site j) (i : Fin 4) (τ : Fin (k + 1) → ℝ) : paramMap c X c' X' y i τ =
    (bondSpread (fun _ : Fin 1 => c) (fun _ => X) (fun _ => τ 0) y i, bondSpread c' X' (Fin.tail τ) y i, 0) := by
  rw [paramMap, coordinateCombination_apply, Fin.sum_univ_succ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Prod.fst_sum, Prod.snd_sum, paramBond, Fin.tail, ColdStepAtMirrorFrames.bondSpread, smul_ite, apply_ite]
  split <;> simp_all

def pairedMotion (τ : Fin (k + 1) → ℝ) (y : F.Site j) (i : Fin 4) : imaginaryQuaternions := Θ (paramMap c X c' X' y i τ)

variable {Θ}
theorem motionComponent_pairedMotion (y : F.Site j) (i : Fin 4) (r : ℕ) (e : Fin r → Fin (k + 1))
    (hs : ContDiffAt ℝ (r : WithTop ℕ∞) Θ 0) : motionComponent (pairedMotion Θ c X c' X') e y i =
    iteratedFDeriv ℝ r Θ 0 fun l => paramMap c X c' X' y i (Pi.single (e l) 1) := by
  let L := paramMap c X c' X' y i
  simpa only [map_zero] using!
    iteratedFDeriv_comp_continuousLinearMap L (x := 0) (n := r) (f := Θ)
      (by simpa using hs) (fun l => Pi.single (e l) 1)
theorem norm_motionComponent_le {C₀ : ℝ} (hX : ‖X‖ = 1) (hX' : AreUnitVectors X')
    (y : F.Site j) (i : Fin 4) (r : ℕ) (e : Fin r → Fin (k + 1)) (hs : ContDiffAt ℝ (r : WithTop ℕ∞) Θ 0)
    (hb : ‖iteratedFDeriv ℝ r Θ 0‖ ≤ C₀) : ‖motionComponent (pairedMotion Θ c X c' X') e y i‖ ≤ C₀ := by
  rw [motionComponent_pairedMotion c X c' X' y i r e hs]
  refine ((iteratedFDeriv ℝ r Θ 0).unit_le_opNorm ?_).trans hb
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
  rw [paramMap, coordinateCombination_single]; split_ifs
  · generalize e l = p; exact Fin.cases (by simp [Prod.norm_def, hX]) (fun m => by simp [Prod.norm_def, hX' m]) p
  · simp
def twoStepTranslate (W : F.GaugeField j) (τ : Fin (k + 1) → ℝ) : F.GaugeField j := leftTranslate
    (bondSpread (fun _ : Fin 1 => c) (fun _ => X) (fun _ => τ 0)) (leftTranslate (bondSpread c' X' (Fin.tail τ)) W)
end Directions

theorem translatedDerivativeBound_holds (hL : DerivAlongRulesHold) (hLog : ConjugatedExpLogSmooth) :
    TranslatedDerivativeBound := by
  obtain ⟨Θ, U, C₀, hU, hC₀, hdiag, hsm, hexp, hzero, hbnd, -, -⟩ := hLog
  have h00 : diagonalTriple 0 = (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) := rfl
  have h0U : (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) ∈ U := h00 ▸ hdiag 0
  have hs3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) Θ 0 := hsm.contDiffAt (hU.mem_nhds h0U)
  have hb : ∀ r : ℕ, r ≤ 3 → ‖iteratedFDeriv ℝ r Θ 0‖ ≤ C₀ := fun r hr => by
    have := hbnd 0 r (by simp) hr; rwa [h00] at this
  have hΘ0 : Θ 0 = 0 := h00 ▸ hzero 0
  refine ⟨(∑ p ∈ Finset.range 4, (Fintype.card (OrderedFinpartition p) : ℝ)) * (C₀ + 1) ^ 3, by positivity, ?_⟩
  intro F j k f W c X c' X' Bd R hk hper hX hX' hR hsm₃ hBd hRd
  set Qf : (Fin (k + 1) → ℝ) → imaginaryQuaternions := fun τ => f (twoStepTranslate c X c' X' W τ) with hQf
  have hfin : Finite (F.Site j) := F.finite_site_of_neZero_period fun i => ⟨hper i⟩
  have hnear : ∀ᶠ τ in 𝓝 (0 : Fin (k + 1) → ℝ), ∀ y i, paramMap c X c' X' y i τ ∈ U := by
    refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun i => ?_
    exact (paramMap c X c' X' y i).continuous.continuousAt.eventually (hU.mem_nhds (by simpa using h0U))
  have hαs (x) (b) : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun τ => pairedMotion Θ c X c' X' τ x b) 0 := by
    have h0 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Θ (paramMap c X c' X' x b 0) := by
      rw [map_zero]; exact hs3.of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega))
    exact ContDiffAt.comp (0 : Fin (k + 1) → ℝ) h0 (paramMap c X c' X' x b).contDiff.contDiffAt
  have hα0 (x) (b) : pairedMotion Θ c X c' X' 0 x b = 0 := by simp [pairedMotion, hΘ0]
  have E := faaDiBrunoAlongMotion F j (k + 1) f W (pairedMotion Θ c X c' X') hper
    (fun q c'' X'' => (hsm₃ q c'' X'').of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega))) hαs hα0
  have ev : (fun τ => f (twoStepTranslate c X c' X' W τ)) =ᶠ[𝓝 0]
      fun τ => f (leftTranslate (pairedMotion Θ c X c' X' τ) W) := by
    filter_upwards [hnear] with τ hτ
    refine congrArg f (funext fun y => funext fun i => ?_)
    simp only [twoStepTranslate, leftTranslate, pairedMotion]
    rw [hexp _ (hτ y i), paramMap_apply]; simp [TorusFields.expUnit_zero, mul_assoc]
  have hQ : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Qf 0 := E.1.congr_of_eventuallyEq ev
  let L := Subfamily.subfamilyMap (Fin.succ : Fin k → Fin (k + 1))
  let e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  have he (τ : Fin k → ℝ) (σ : Fin 1 → ℝ) : f (leftTranslate (bondSpread (fun _ : Fin 1 => c) (fun _ => X) σ)
        (leftTranslate (bondSpread c' X' τ) W)) = Qf (L τ + σ 0 • e₀) := by
    have h₀ : (fun _ : Fin 1 => (L τ + σ 0 • e₀) 0) = σ := funext fun l => by
      rw [Subsingleton.elim l 0]; simp [L, e₀, Subfamily.subfamilyMap_apply]
    have ht : Fin.tail (L τ + σ 0 • e₀) = τ := funext fun l => by
      simp [Fin.tail, L, e₀, Pi.single_apply, Subfamily.subfamilyMap_apply]
    simp only [hQf, twoStepTranslate, h₀, ht]
  obtain ⟨hs, hmain⟩ := ThirdDerivative.firstBondJet hL f W c X c' X' Qf L e₀ hQ he
  have hfull := (hL.1 _ _).iteratedFDeriv_eq Qf 0 (k + 1) (fun l => Pi.single l 1) hQ
  rw [List.ofFn_succ] at hfull
  simp only [L, Subfamily.subfamilyMap_single, e₀] at hmain; refine ⟨hs, ?_⟩
  rw [hmain.trans hfull.symm, mul_assoc, hQf, (Filter.EventuallyEq.iteratedFDeriv ℝ ev (k + 1)).self_of_nhds, E.2]
  have hpart (o : OrderedFinpartition (k + 1)) :
      ‖mixedDerivAlong f W (fun m => motionComponent (pairedMotion Θ c X c' X') (o.emb m))‖ ≤ (C₀ + 1) ^ 3 * R := by
    letI : ∀ i, NeZero (F.period j i) := fun i => ⟨hper i⟩
    have hi1 : 1 ≤ o.length := o.length_pos (Nat.succ_pos k)
    have hi3 : o.length ≤ 3 := o.length_le.trans (by omega)
    have hr3 (m) : o.partSize m ≤ 3 := (o.partSize_le m).trans (by omega)
    have hsr (m) : ContDiffAt ℝ ((o.partSize m : ℕ) : WithTop ℕ∞) Θ 0 := hs3.of_le (by exact_mod_cast hr3 m)
    have hc : ContDiffAt ℝ o.length (chartPullback f W) 0 :=
      contDiffAt_chartPullback fun q d Y => (hsm₃ q d Y).of_le (by exact_mod_cast hi3)
    refine (norm_mixedDerivAlong_le o hc (fun l => {paramBond c c' l})
      (fun m => motionComponent (pairedMotion Θ c X c' X') (o.emb m))
      hC₀ hR (M := 1) (by simp) ?_ ?_ ?_).trans ?_
    · exact fun m b => norm_motionComponent_le c X c' X' hX hX' b.1 b.2 _ (o.emb m) (hsr m) (hb _ (hr3 m))
    · intro m b a h; rw [motionComponent_pairedMotion c X c' X' b.1 b.2 _ (o.emb m) (hsr m)]
      refine (iteratedFDeriv ℝ (o.partSize m) Θ 0).map_coord_zero a ?_
      have hne : paramBond c c' (o.emb m a) ≠ b := fun e => h (Finset.mem_singleton.mpr e.symm)
      rw [paramMap, coordinateCombination_single, if_neg hne]
    · refine @fun b u hu cover => (hBd _ b u hi1 hi3 hu).trans (hRd _ b hi1 hi3 fun l => ?_)
      obtain ⟨m, hm⟩ := cover l; exact ⟨m, (Finset.mem_singleton.mp hm).symm⟩
    · simpa using mul_le_mul_of_nonneg_right (Calculus.pow_le_enlarged hC₀ le_rfl hi3) hR
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => hpart o).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.single_le_sum (f := fun p => (Fintype.card (OrderedFinpartition p) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))
end YangMills.Construction.TranslatedDerivative
end
