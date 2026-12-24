import YangMills.Minimizers.Defects.TreeGaugeOfAField
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.BondMoves
open BlockAverages
def imaginaryBasis : Fin 3 → imaginaryQuaternions := ![⟨⟨0, 1, 0, 0⟩, rfl⟩, ⟨⟨0, 0, 1, 0⟩, rfl⟩, ⟨⟨0, 0, 0, 1⟩, rfl⟩]
namespace LocalReparametrization
def imaginaryCoord (i : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => ![q.imI, q.imJ, q.imK] i
      map_add' := fun p q => by fin_cases i <;> simp
      map_smul' := fun c q => by fin_cases i <;> simp }
theorem imaginaryCoord_apply (i : Fin 3) (q : ℍ[ℝ]) : imaginaryCoord i q = ![q.imI, q.imJ, q.imK] i := rfl
theorem sum_imaginaryCoord_smul_basis (w : imaginaryQuaternions) :
    ∑ i, imaginaryCoord i (w : ℍ[ℝ]) • imaginaryBasis i = w := by
  apply Subtype.ext; have hre : (w : ℍ[ℝ]).re = 0 := w.2
  simp only [Fin.sum_univ_three, imaginaryCoord_apply, imaginaryBasis]
  generalize hw : (w : ℍ[ℝ]) = q at *
  change (⟨q.imI*0 + q.imJ*0 + q.imK*0, q.imI*1 + q.imJ*0 + q.imK*0,
    q.imI*0 + q.imJ*1 + q.imK*0, q.imI*0 + q.imJ*0 + q.imK*1⟩ : ℍ[ℝ]) = q
  ext <;> simp [hre]

theorem sum_coordinateFiber {β E : Type} [Fintype β] [DecidableEq β] [AddCommMonoid E]
    {q : ℕ} (e : Fin q ≃ β × Fin 3) (v : β → Fin 3 → E) (b : β) :
    (∑ l, if (e l).1 = b then v (e l).1 (e l).2 else 0) = ∑ i, v b i := by
  rw [e.sum_comp (fun p : β × Fin 3 => if p.1 = b then v p.1 p.2 else 0),
    Fintype.sum_prod_type, Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true]

def coordinatesForEquiv {β : Type} [Fintype β] {q : ℕ} (e : Fin q ≃ β × Fin 3) : (β → ℍ[ℝ]) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun l => (imaginaryCoord (e l).2).comp (ContinuousLinearMap.proj (e l).1)

theorem sum_coordinatesForEquiv_smul {β : Type} [Fintype β] [DecidableEq β] {q : ℕ}
    (e : Fin q ≃ β × Fin 3) (w : β → imaginaryQuaternions) (b : β) :
    (∑ l, if (e l).1 = b then
      coordinatesForEquiv e (fun b => (w b : ℍ[ℝ])) l • imaginaryBasis (e l).2 else 0) = w b :=
  (sum_coordinateFiber e (fun x i => imaginaryCoord i (w x : ℍ[ℝ]) • imaginaryBasis i) b).trans
    (sum_imaginaryCoord_smul_basis (w b))

theorem exists_coordinateSection (β : Type) [Fintype β] [DecidableEq β]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] imaginaryQuaternions) :
    ∃ (q : ℕ) (c : Fin q → β) (X : Fin q → imaginaryQuaternions) (Λ : (β → V) →L[ℝ] (Fin q → ℝ)),
      ∀ (w : β → V) (b : β), (∑ l, if c l = b then Λ w l • X l else 0) = L (w b) := by
  let e := (Fintype.equivFin (β × Fin 3)).symm
  let P : (β → V) →L[ℝ] (β → ℍ[ℝ]) :=
    ContinuousLinearMap.pi fun b => imaginaryQuaternions.subtypeL.comp (L.comp (ContinuousLinearMap.proj b))
  exact ⟨_, fun l => (e l).1, fun l => imaginaryBasis (e l).2,
    (coordinatesForEquiv e).comp P, fun w => sum_coordinatesForEquiv_smul e (fun b => L (w b))⟩
end LocalReparametrization
end YangMills.Construction.BondMoves

namespace YangMills.Construction.FiniteBondPerturbations
open BlockAverages LumpContours GaugeFixing

abbrev Field (ι : Type) := ι → Fin 4 → UnitQuaternion

def spread {ι : Type} [DecidableEq ι] {k : ℕ} (c : Fin k → ι × Fin 4) (X : Fin k → imaginaryQuaternions)
    (σ : Fin k → ℝ) (y : ι) (i : Fin 4) : imaginaryQuaternions :=
  ∑ l, if c l = (y, i) then σ l • X l else 0

def rotate {ι : Type} (v : ι → Fin 4 → imaginaryQuaternions) (V : Field ι) : Field ι :=
  fun y i => expUnit (v y i) * V y i

def imaginaryCoord (e : Fin 3) (w : imaginaryQuaternions) : ℝ := ![(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK] e
theorem abs_imaginaryCoord_le (e : Fin 3) (w : imaginaryQuaternions) : |imaginaryCoord e w| ≤ ‖(w : ℍ[ℝ])‖ := by
  have h : ‖(w : ℍ[ℝ])‖ ^ 2 = (w : ℍ[ℝ]).re ^ 2 + (w : ℍ[ℝ]).imI ^ 2 + (w : ℍ[ℝ]).imJ ^ 2 + (w : ℍ[ℝ]).imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  fin_cases e <;> simp [imaginaryCoord] <;>
    nlinarith [sq_nonneg (w : ℍ[ℝ]).re, sq_nonneg (w : ℍ[ℝ]).imI, sq_nonneg (w : ℍ[ℝ]).imJ, sq_nonneg (w : ℍ[ℝ]).imK]
theorem continuousAt_of_perturbations {ι E : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace E]
    {G : Field ι → E} {V : Field ι} (hG : ∀ (k : ℕ) (c : Fin k → ι × Fin 4) (X : Fin k → imaginaryQuaternions),
    ContinuousAt (fun σ : Fin k → ℝ => G (rotate (spread c X σ) V)) 0) : ContinuousAt G V := by
  classical
  have : Fintype ι := Fintype.ofFinite _
  obtain ⟨N,c,X,Λ,hs⟩ := BondMoves.LocalReparametrization.exists_coordinateSection (ι × Fin 4)
    (ContinuousLinearMap.id ℝ imaginaryQuaternions)
  let w : Field ι → ι × Fin 4 → imaginaryQuaternions := fun V' b => minimalLog (V' b.1 b.2 * (V b.1 b.2)⁻¹)
  have hturn (V') : rotate (spread c X (Λ (w V'))) V = V' := funext fun y => funext fun i => by
    have hw : spread c X (Λ (w V')) y i = w V' (y,i) := hs _ (y,i); simp [rotate, hw, w, expUnit_minimalLog]
  have hb (b : ι × Fin 4) (V' : Field ι) : ‖w V' b‖ ≤
    2 * ‖((V' b.1 b.2 * (V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ := GaugeFixing.norm_minimalLog_le _
  have hw0 : w V = 0 := funext fun b => norm_le_zero_iff.mp (by simpa using hb b V)
  have hwc : ContinuousAt w V := continuousAt_pi.mpr fun b => by
    have hc0 : Continuous fun U : Field ι => U b.1 b.2 := (continuous_apply b.2).comp (continuous_apply b.1)
    have hg : ContinuousAt (fun V' : Field ι => V' b.1 b.2 * (V b.1 b.2)⁻¹) V := (hc0.mul continuous_const).continuousAt
    show Filter.Tendsto (fun V' => w V' b) (nhds V) (nhds (w V b)); rw [hw0]
    have h := ((continuous_subtype_val.continuousAt.comp hg).sub (continuousAt_const (y := (1 : ℍ[ℝ])))).norm
    exact squeeze_zero_norm (hb b) (by simpa using h.tendsto.const_mul 2)
  exact ((hG N c X).comp_of_eq (Λ.continuous.continuousAt.comp hwc) (by simp [hw0])).congr
    (Filter.Eventually.of_forall fun V' => congrArg G (hturn V'))
end YangMills.Construction.FiniteBondPerturbations
end
