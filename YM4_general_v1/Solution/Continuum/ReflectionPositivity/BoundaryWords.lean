import Solution.Renormalization.Kernels.LargeField  import Solution.WilsonModelProof  import Solution.Continuum.ReflectionPositivity.SiteReflections
noncomputable section  namespace YangMills.GaugeGroups.Cube  open Wilson  variable {N : ℕ} [NeZero N]
abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}
def face (x : Site N) (d : Plane) : Face N := ⟨(x,d.val),d.property⟩
def faces (N : ℕ) : (Site N × Plane) ≃ Face N where
  toFun p := face p.1 p.2
  invFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
variable (G : GaugeModel)
def square (U : Config G N) (x : Site N) (d : Plane) : ℝ := energy G (Function.curry U) (face x d)
end YangMills.GaugeGroups.Cube  end  namespace YangMills.GaugeGroups  open Wilson MeasureTheory
/-- One bad plaquette of arbitrary orientation based at the specified site. -/ noncomputable def rough (G : GaugeModel) {N : ℕ} (ε : ℝ) (W : Wilson.Field G N) (x : Site N) : Prop := ∃ d : Cube.Plane, ε^2/2 < energy G W (Cube.face x d)
namespace SimpleModel  variable (S : SimpleModel)
theorem trace_inv (g : S.D.G) : S.model.normalizedRealTrace g⁻¹ = S.model.normalizedRealTrace g := by have h := S.trace_eq g 1; rw [mul_one,real_inner_comm,← S.trace_eq,inv_one,one_mul] at h; exact h
theorem trace_cyclic (u v : S.D.G) : S.model.normalizedRealTrace (u*v) = S.model.normalizedRealTrace (v*u) := by change ((u.val : Matrix (Fin S.D.d) (Fin S.D.d) ℂ) * (v.val : Matrix (Fin S.D.d) (Fin S.D.d) ℂ)).trace.re / S.D.d = ((v.val : Matrix (Fin S.D.d) (Fin S.D.d) ℂ) * (u.val : Matrix (Fin S.D.d) (Fin S.D.d) ℂ)).trace.re / S.D.d; rw [Matrix.trace_mul_comm]
end SimpleModel  end YangMills.GaugeGroups  namespace YangMills.GaugeGroups.Cube  open MeasureTheory Wilson  variable {N : ℕ} [NeZero N] {G : GaugeModel} [SecondCountableTopology G.Carrier] [IsProbabilityMeasure (Wilson.haar G)]
noncomputable def density (G : GaugeModel) (β : ℝ) (U : Config G N) := Real.exp (-β * action G (Function.curry U))
omit [SecondCountableTopology G.Carrier] [IsProbabilityMeasure (Wilson.haar G)] in
theorem density_continuous (h : Continuous G.normalizedRealTrace) (β : ℝ) : Continuous (density (N := N) G β) := by unfold density action energy; simp only [Function.curry_apply]; fun_prop
theorem law_integral (h : Continuous G.normalizedRealTrace) (β : ℝ) {F : Config G N → ℝ} (hf : Continuous F) : (∫ U, F (Function.uncurry U) ∂Wilson.law G N β) = (∫ U, F U * density G β U ∂product G N) / (∫ U, density G β U ∂product G N) := by
  have hu (f : Config G N → ℝ) (hc : Continuous f) : (∫ U, f U ∂product G N) = ∫ V : Wilson.Field G N, f (Function.uncurry V)
        ∂(Measure.pi fun _ => Measure.pi fun _ => Wilson.haar G) := by
    have he := uncurry_preserving (ι := Site N) (Wilson.haar G) (Fin 4); exact (congrArg (fun μ => ∫ U, f U ∂μ) he.map_eq.symm).trans (integral_map he.measurable.aemeasurable hc.aestronglyMeasurable)
  rw [expectation_formula,hu (fun U => F U * density G β U) (hf.mul (density_continuous h β)),hu _ (density_continuous h β)]; rfl
end YangMills.GaugeGroups.Cube  noncomputable section  open scoped ComplexConjugate Classical NNReal Matrix ComplexOrder  open MeasureTheory  namespace YangMills.Wilson.MomentLimits.PhaseWindow.Boundary  open Construction.TransferOperators.PeriodicGibbsLinkSymmetry (determines)  open Construction.ReflectionPositivity.CrossingWeight  variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
def appendWord (s t : Word n) : Word n := ⟨s.1+t.1,Fin.append s.2 t.2⟩
def flipWord (s : Word n) : Word n := ⟨s.1,fun i => ((s.2 i).1,(s.2 i).2.1,!(s.2 i).2.2)⟩
theorem apply_appendWord (s t : Word n) (v : G) : wordMonomial (appendWord s t) v = wordMonomial s v * wordMonomial t v := by exact show (∏ i : Fin (s.1+t.1),entryValue (Fin.append s.2 t.2 i) v) = _ by rw [Fin.prod_univ_add]; simp only [Fin.append_left,Fin.append_right,wordMonomial]
theorem apply_flipWord (s : Word n) (v : G) : wordMonomial (flipWord s) v = conj (wordMonomial s v) := by simp only [flipWord,wordMonomial,map_prod]; refine Finset.prod_congr rfl fun i _ => ?_; rcases e : s.2 i with ⟨a,b,d⟩; cases d <;> simp [entryValue]
def sectionWeight (β : ℝ) (g : G) : C(G,ℂ) := pairedWeight ⟨fun _ => g, continuous_const⟩ ⟨id, continuous_id⟩ β
def kernel (β : ℝ) (g : G) : C(G,ℂ) := (↑(Real.exp (-β)) : ℂ) • sectionWeight β g
theorem kernel_eq (β : ℝ) (g h : G) : kernel β g h = (Real.exp (-β + β / n * (Matrix.trace (g.val.val * star h.val.val)).re) : ℂ) := by rw [Real.exp_add,Complex.ofReal_mul]; rfl
variable [NeZero n] [CompactSpace G]
theorem kernel_total {β : ℝ} (hβ : 0 < β) (d : C(G,ℂ) →L[ℂ] ℂ) (hd : ∀ g, d (kernel β g) = 0) : d = 0 := by
  let f (w : Word n) : C(G,ℂ) := ⟨wordMonomial w,continuous_wordMonomial w⟩; have hp (w : Word n) : 0 < wordCoeff β w := (by have hn : (0 : ℝ) < n := (by exact_mod_cast NeZero.pos n); unfold wordCoeff; positivity [(show (0 : ℝ) < w.1.factorial by exact_mod_cast Nat.factorial_pos _)]); have hf (w) : ‖f w‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (norm_wordMonomial_le w); have hk (g : G) : HasSum (fun w => ((wordCoeff β w : ℂ) * f w g) • star (f w)) (sectionWeight β g) := by exact hasSum_pairedWeight hβ.le (⟨fun _ => g, continuous_const⟩ : C(G,G)) ⟨id, continuous_id⟩ (fun _ _ => rfl)
  have hz := _root_.PeriodicWilson.WordBoundary.all_features_zero _ hp ((hasSum_wordCoeff hβ.le n).summable) f hf _ hk d (fun g => by
    have h := hd g; rw [kernel,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  have flip (w) : f (flipWord w) = star (f w) := ContinuousMap.ext (apply_flipWord w); refine ContinuousLinearMap.ext fun F => determines d (fun H => ∃ w, f w = H) ⟨⟨0,Fin.elim0⟩, ContinuousMap.ext fun _ => by simp [f, wordMonomial]⟩ ?_ ?_ ?_ F ?_
  · { rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩; exact ⟨appendWord v w,ContinuousMap.ext (apply_appendWord v w)⟩ }; · { rintro _ ⟨w,rfl⟩; exact ⟨_,flip w⟩ }; · { rintro _ ⟨w,rfl⟩; simpa only [flip,star_star] using hz (flipWord w) }; · { refine @fun x y eq => congrArg F (Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))); let w : Word n := ⟨1,fun _ => (i,j,true)⟩; simpa [f,w,wordMonomial,entryValue,Entries.mat] using eq _ ⟨w,rfl⟩ }
variable {X : Type} [TopologicalSpace X]
local notation "Test" => C(X, ℂ)
local notation "Bond" => C(X,G)
def Reads (R : X → X → Prop) (F : Test) : Prop := ∀ U V, R U V → F U = F V
omit [NeZero n] [CompactSpace G] in
theorem bond_ext {x y : G} (h : ∀ f : C(G,ℂ), f x = f y) : x = y := Subtype.ext (Subtype.ext (Matrix.ext fun i j => h ⟨fun g => g.val.val i j, Continuous.matrix_elem (continuous_subtypeVal.comp continuous_subtypeVal) i j⟩))
variable [CompactSpace X]
structure Known (D : Test →L[ℂ] ℂ) (R : X → X → Prop) : Prop where
  test : ∀ F, Reads R F → D F = 0
  sep : ∀ U V, (∀ F, Reads R F → F U = F V) → R U V
omit [NeZero n] [CompactSpace G] in
theorem Known.enlarge {D : C(X,ℂ) →L[ℂ] ℂ} {R : X → X → Prop} {I : Type} (h : Known D R) (K : I → Bond) (step : ∀ (i : I) (s : Finset I), i ∉ s → ∀ S : X → X → Prop, (∀ U V, S U V ↔ R U V ∧ ∀ j ∈ s, K j U = K j V) → Known D S → ∀ F, Reads S F → ∀ g : C(G,ℂ), D (F * g.comp (K i)) = 0) : Known D (fun U V => R U V ∧ ∀ i, K i U = K i V) := by
  let S (s : Finset I) (U V : X) := R U V ∧ ∀ j ∈ s, K j U = K j V; have finite (s : Finset I) : Known D (S s) := by
    induction s using Finset.induction_on with
    | empty => simpa [S] using h
    | insert i s hi ih =>
      have split (U V) : S (insert i s) U V ↔ S s U V ∧ K i U = K i V := by simp [S,and_left_comm,and_comm]
      let P (H : Test) := ∃ F, Reads (S s) F ∧ ∃ g : C(G,ℂ), H = F * g.comp (K i); have base {F} (hf : Reads (S s) F) : P F := ⟨F,hf,1,(mul_one _).symm⟩; have sep (U V) (eq : ∀ F, P F → F U = F V) : S (insert i s) U V := (split _ _).mpr ⟨ih.sep _ _ (fun F hf => eq F (base hf)), bond_ext fun g => eq (g.comp (K i)) ⟨1,fun _ _ _ => rfl,g,(one_mul _).symm⟩⟩
      refine ⟨@fun F hf => ?_, @fun U V eq => ?_⟩
      · refine determines D P (base (fun _ _ _ => rfl)) ?_ ?_ ?_ F fun U V eq => hf _ _ (sep U V eq)
        · rintro _ _ ⟨a,ha,b,rfl⟩ ⟨c,hc,d,rfl⟩
          exact ⟨a*c, fun U V h => congrArg₂ (· * ·) (ha U V h) (hc U V h), b*d, (mul_mul_mul_comm _ _ _ _)⟩
        · { rintro _ ⟨a,ha,b,rfl⟩; exact ⟨star a, fun U V h => congrArg star (ha U V h), star b, star_mul' _ _⟩ }; · { rintro _ ⟨a,ha,b,rfl⟩; exact step i s hi _ (fun _ _ => Iff.rfl) ih a ha b }
      · refine sep _ _ fun F hf => eq _ ?_; obtain ⟨a,ha,b,rfl⟩ := hf; intro u v huv; obtain ⟨hs,hk⟩ := (split _ _).mp huv
        exact congrArg₂ (· * ·) (ha _ _ hs) (congrArg b hk)
  let P (H : Test) := ∃ s, Reads (S s) H; have sep (U V) (eq : ∀ F, P F → F U = F V) : R U V ∧ ∀ i, K i U = K i V := (by have sub (s) := (finite s).sep U V (fun F hf => eq _ ⟨s,hf⟩); exact ⟨(sub ∅).1,fun i => (sub {i}).2 i (Finset.mem_singleton_self _)⟩); refine ⟨@fun F hf => ?_, @fun U V eq => ?_⟩
  · refine determines D P ⟨∅,fun _ _ _ => rfl⟩ ?_ ?_ ?_ F fun U V eq => hf _ _ (sep U V eq)
    · rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      refine ⟨s ∪ t,fun U V h => congrArg₂ (· * ·) (hs U V ⟨h.1,fun i hi => h.2 _ (Finset.mem_union_left _ hi)⟩) (ht U V ⟨h.1,fun i hi => h.2 _ (Finset.mem_union_right _ hi)⟩)⟩
    · { rintro a ⟨s,hs⟩; exact ⟨s,fun U V h => congrArg star (hs _ _ h)⟩ }; · { rintro a ⟨s,hs⟩; exact (finite s).test _ hs }
  · exact sep U V fun F ⟨_,hs⟩ => eq F fun u v h => hs u v ⟨h.1,fun i _ => h.2 i⟩
