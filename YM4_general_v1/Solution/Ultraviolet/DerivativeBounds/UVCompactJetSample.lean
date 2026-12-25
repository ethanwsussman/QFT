import Solution.Ultraviolet.DerivativeBounds.UVCompactJetGibbs
/-! Bounds for the value and the positive derivatives of an insertion. The block allocation is a probability average, so taking its five derivatives never costs the number of subsets of the torus. -/  set_option autoImplicit false  noncomputable section  open Filter Set  open scoped Classical Topology  namespace YangMills.GaugeGroups.SimpleModel.RG.UVJet  open Construction TorusFields LengthJet StepSetup  open ClusterExpansionOfAStep.BlockDensities (precedingWeight precedingWeight_nonneg sum_precedingWeight)
variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Ω] {t : E} {A B r : ℝ}
def Bound (f : E → ℝ) (t : E) (A : ℝ) : Prop := |f t| ≤ A ∧ Jet 5 f t A
namespace Bound  variable {f g : E → ℝ}
theorem mono (hf : Bound f t A) (h : A ≤ B) : Bound f t B := ⟨hf.1.trans h,hf.2.mono le_rfl h⟩
theorem add (hf : Bound f t A) (hg : Bound g t B) : Bound (fun s => f s + g s) t (A+B) := ⟨(abs_add_le ..).trans (add_le_add hf.1 hg.1),hf.2.add hg.2⟩
theorem sub (hf : Bound f t A) (hg : Bound g t B) : Bound (fun s => f s - g s) t (A+B) := by exact ⟨(abs_sub ..).trans (add_le_add hf.1 hg.1),by simpa only [sub_eq_add_neg] using hf.2.add hg.2.neg⟩
theorem scale (hf : Bound f t A) (a : ℝ) : Bound (fun s => a * f s) t (|a| * A) := by refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf.1 (abs_nonneg _),?_⟩; simpa only [Real.norm_eq_abs,smul_eq_mul] using hf.2.smul a
theorem sum {I : Type} {J : Finset I} {F : I → E → ℝ} {C : I → ℝ} (h : ∀ i ∈ J, Bound (F i) t (C i)) : Bound (fun s => ∑ i ∈ J, F i s) t (∑ i ∈ J, C i) := by refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).1), ContDiffAt.sum (fun i hi => (h i hi).2.1),?_⟩; intro d hd hd'; rw [iteratedFDeriv_fun_sum_apply (n:=d) (fun i hi => (h i hi).2.1.of_le (by exact_mod_cast hd'))]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2.2 d hd hd')
theorem total {I : Type} {J : Finset I} {F : I → E → ℝ} (h : ∀ i ∈ J, Bound (F i) t A) : Bound (fun s => ∑ i ∈ J, F i s) t (J.card*A) := by simpa only [Finset.sum_const,nsmul_eq_mul] using sum (C:=fun _ => A) h
end Bound
/-- Only the perturbation variable is differentiated. -/
structure Sample (F : E → Ω → ℝ) (t : E) (r A : ℝ) : Prop where
  cont : ContinuousOn (F t) (Metric.closedBall 0 r)
  jet : ∀ η, ‖η‖ ≤ r → Bound (fun s => F s η) t A
namespace Sample  variable {F G : E → Ω → ℝ}
theorem mono (h : Sample F t r A) (hAB : A ≤ B) : Sample F t r B := ⟨h.cont,fun η hη => (h.jet η hη).mono hAB⟩
theorem sub (h : Sample F t r A) (g : Sample G t r B) : Sample (fun s η => F s η - G s η) t r (A+B) := ⟨h.cont.sub g.cont,fun η hη => (h.jet η hη).sub (g.jet η hη)⟩
theorem zeroField (h : Sample F t r A) (hr : 0 ≤ r) : Sample (fun s (_ : Ω) => F s 0) t r A := ⟨continuousOn_const,fun _ _ => h.jet 0 (by rwa [norm_zero])⟩
theorem along (h : Sample F t r A) (g : Sample G t r B) {u : ℝ} (hu : u ∈ Icc 0 1) : Sample (fun s η => F s η + u*G s η) t r (A+B) := by refine ⟨h.cont.add (continuousOn_const.mul g.cont),fun η hη => ?_⟩; have hg := g.jet η hη; exact (h.jet η hη).add ((hg.scale u).mono (mul_le_of_le_one_left ((abs_nonneg _).trans hg.1) (by rw [abs_of_nonneg hu.1]; exact hu.2)))
theorem restrict (h : Sample F t r A) (π : Ω → Ω) (hc : Continuous π) (hp : ∀ η, ‖π η‖ ≤ ‖η‖) : Sample (fun s η => F s (π η)) t r A := ⟨h.cont.comp hc.continuousOn (fun η hη => mem_closedBall_zero_iff.mpr ((hp η).trans (mem_closedBall_zero_iff.mp hη))),fun η hη => h.jet _ ((hp η).trans hη)⟩
theorem allocate {n : ℕ} [NeZero n] (z : TorusSite n) {P : Finset (TorusSite n) → E → Ω → ℝ} (h : ∀ I, Sample (P I) t r A) : Sample (fun s η => blockShare (fun I => P I s η) z) t r (A+A) := by
  constructor
  · unfold blockShare; exact continuousOn_finsetSum _ fun I _ => continuousOn_const.mul ((h (insert z I)).cont.sub (h I).cont)
  intro η hη; have hh := Bound.sum (J:=Finset.univ) (F:=fun I s => precedingWeight z I * (P (insert z I) s η - P I s η)) (C:=fun I => |precedingWeight z I| * (A+A)) (fun I _ => (((h (insert z I)).jet η hη).sub ((h I).jet η hη)).scale (precedingWeight z I)); simpa only [blockShare,fun I => abs_of_nonneg (precedingWeight_nonneg z I), ← Finset.sum_mul,sum_precedingWeight,one_mul] using hh
