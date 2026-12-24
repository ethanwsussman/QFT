import Mathlib.Analysis.Normed.Operator.LinearIsometry  import Mathlib.Analysis.Normed.Module.Basic
/-! Scaling a prescribed subset of coordinates by a factor in [0,1] contracts the supremum norm. This operation commutes with an embedding that acts separately on each fibre and is zero off the image. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem family_smul_norm (ξ : E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖(1-t) • ξ‖ ≤ ‖ξ‖ := by rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]; exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)
namespace FamilyMask  variable {I J : Type} (p : I → Prop) [DecidablePred p]
noncomputable def project (ξ : I → E) (i : I) := if p i then ξ i else 0
theorem sub_norm [Fintype I] (ξ : I → E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖ξ - t • project p ξ‖ ≤ ‖ξ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
  rw [Pi.sub_apply,Pi.smul_apply,project]
  split
  · rw [show ξ i - t • ξ i = (1-t) • ξ i by rw [sub_smul,one_smul]]; exact (family_smul_norm (ξ i) ht).trans (norm_le_pi_norm ξ i)
  rw [smul_zero,sub_zero]; exact norm_le_pi_norm ξ i
theorem sub_map [Fintype I] [DecidableEq J] (q : J → Prop) [DecidablePred q] (ι : I → J) (e : E ≃ₗᵢ[ℝ] F) (P : (I → E) → J → F) (hin : ∀ ξ i, P ξ (ι i) = e (ξ i)) (hout : ∀ ξ j, j ∉ Finset.univ.image ι → P ξ j = 0) (hp : ∀ i, q (ι i) ↔ p i) (ξ : I → E) (t : ℝ) : P (ξ - t • project p ξ) = P ξ - t • project q (P ξ) := by
  funext j; rw [Pi.sub_apply,Pi.smul_apply,project]
  open Classical in refine if hj : j ∈ Finset.univ.image ι then ?_ else (by rw [hout _ _ hj,hout _ _ hj]; simp)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj; rw [hin,hin,Pi.sub_apply,Pi.smul_apply,project,map_sub,map_smul]; exact if hi : p i then (by rw [ite_eq_left hi,ite_eq_left ((hp i).mpr hi)])
      else (by rw [ite_eq_right hi,ite_eq_right (mt (hp i).mp hi),map_zero])
