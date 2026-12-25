import Solution.Continuum.ReflectionPositivity.MomentMirrors  import Solution.Continuum.ReflectionPositivity.SiteLaw
noncomputable section  open Set MeasureTheory  open scoped Matrix  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.MomentLaw Construction.CyclicFormula  namespace Swap  variable {G : GaugeModel} (i j : Fin 4)
def side (x : Sites) (k : Fin 4) : Prop := x j ≤ x i ∧ (k = j → x j < x i)
def point {A : Type} (x : Fin 4 → A) : Fin 4 → A := x ∘ Equiv.swap i j
theorem point_point {A : Type} (x : Fin 4 → A) : point i j (point i j x) = x := by ext k; simp [point]
theorem point_step {A : Type} [AddMonoid A] [One A] (x : Fin 4 → A) (k : Fin 4) : point i j (x + Pi.single k 1) = point i j x + Pi.single (Equiv.swap i j k) 1 := by funext l; simp [point,Pi.single_apply,Equiv.swap_apply_eq_iff]
def field (U : LatticeField G) : LatticeField G := fun x k => U (point i j x) (Equiv.swap i j k)
theorem field_twice : Function.Involutive (field (G := G) i j) := by intro U; funext x k; simp [field,point_point]
def mirror (h : i < j) (G : GaugeModel) : Mirror G where
  act := ⟨⟨field i j,field i j,field_twice i j,field_twice i j⟩,
    by unfold field;fun_prop, by unfold field;fun_prop⟩
  twice := field_twice i j
  normalize := by intro z; refine ⟨point i j z,fun U => funext fun x => funext fun k => ?_⟩; change U (point i j x + z) _ = U (point i j (x+point i j z)) _; rw [(show point i j (x+point i j z) = point i j x + z by funext l;simp [point])]
  upper := Localized G (side i j)
  mul := Localized.mul
  sub := Localized.sub
  room := by apply Localized.room; intro S hS; obtain ⟨a,ha⟩ := (hS.image (fun x => x j - x i + 1)).bddAbove; refine ⟨Pi.single i a,fun x hx k => ?_⟩; have hb : x j - x i + 1 ≤ a := ha ⟨x,hx,rfl⟩; simp [side,h.ne'];omega
def directions (d : OrderedDirectionPair) : OrderedDirectionPair := let e := Equiv.swap i j
  if h : e d.1.1 < e d.1.2 then ⟨(e d.1.1,e d.1.2),h⟩
  else ⟨(e d.1.2,e d.1.1),lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne d.2.ne')⟩
theorem directions_twice (d : OrderedDirectionPair) : directions i j (directions i j d) = d := by
  apply Subtype.ext
  by_cases h : Equiv.swap i j d.1.1 < Equiv.swap i j d.1.2 <;>
    simp [directions,h,d.2,not_lt_of_ge d.2.le]
def face (q : IntPlaquette) : IntPlaquette := (point i j q.1,directions i j q.2)
theorem face_twice : Function.Involutive (face i j) := by intro q; simp [face,directions_twice,point_point]
theorem center (h : i < j) (L K : ℕ) (q : IntPlaquette) : physicalCenter L K (face i j q) = (swapPlane i j h).reflect (physicalCenter L K q) := by
  rw [PositiveAt.swap_apply]; funext k
  by_cases ha : Equiv.swap i j q.2.1.1 < Equiv.swap i j q.2.1.2 <;>
    simp [physicalCenter,intBarycenter,point,face,directions,ha,Equiv.swap_apply_eq_iff]
  ring_nf; simp
theorem energy (hi : ∀ g, G.normalizedRealTrace g⁻¹ = G.normalizedRealTrace g) (U : LatticeField G) (q : IntPlaquette) : latticeEnergy G (field i j U) q = latticeEnergy G U (face i j q) := by
  have ht (a b c d : G.Carrier) : G.normalizedRealTrace (a*b*c⁻¹*d⁻¹) = G.normalizedRealTrace (d*c*b⁻¹*a⁻¹) := (by rw [← hi (d*c*b⁻¹*a⁻¹),mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]; simp only [mul_assoc]); by_cases h : Equiv.swap i j q.2.1.1 < Equiv.swap i j q.2.1.2
  · simp [latticeEnergy,field,point_step,face,directions,h]
  · simp only [latticeEnergy,field,point_step,face,directions,dite_eq_right h]; exact congrArg (1 - ·) (ht _ _ _ _)
theorem smear (h : i < j) (hi : ∀ g, G.normalizedRealTrace g⁻¹ = G.normalizedRealTrace g) (L K : ℕ) (f : Point → ℝ) (U : LatticeField G) : coveredSmear G L K (f ∘ (swapPlane i j h).reflect) U = coveredSmear G L K f (field i j U) := by unfold coveredSmear; rw [← (face_twice i j).toPerm.tsum_eq]; refine tsum_congr fun q => show latticeEnergy G U (face i j q) * f ((swapPlane i j h).reflect (physicalCenter L K (face i j q))) = _ from ?_; rw [← center,face_twice,energy i j hi]
private theorem lower {q : IntPlaquette} (hb : intBarycenter q j < intBarycenter q i) : q.1 j ≤ q.1 i ∧ (q.2.1.1 = j ∨ q.2.1.2 = j → q.1 j < q.1 i) := by
  obtain ⟨⟨s,hs,hs',e⟩, ⟨t,ht,_,e'⟩⟩ := intBarycenter_eq_add q i, intBarycenter_eq_add q j; constructor
  · by_contra! hl; linarith [(show (q.1 i : ℝ) + 1 ≤ q.1 j by exact_mod_cast (show q.1 i + 1 ≤ q.1 j by omega))]
  intro hj
  suffices hg : (q.1 j : ℝ) + 1/2 ≤ intBarycenter q j by exact_mod_cast (show (q.1 j : ℝ) < q.1 i by linarith)
  simp only [intBarycenter,PiLp.toLp_apply]
  rcases hj with h|h <;> simp only [h,ite_true] <;> split_ifs <;> linarith
theorem local_face (q : IntPlaquette) (hb : intBarycenter q j < intBarycenter q i) : side i j q.1 q.2.1.1 ∧ side i j q.1 q.2.1.2 ∧ side i j (q.1 + Pi.single q.2.1.1 1) q.2.1.2 ∧ side i j (q.1 + Pi.single q.2.1.2 1) q.2.1.1 := by obtain ⟨⟨hl,hh⟩, hn⟩ := lower i j hb, q.2.2.ne; refine ⟨⟨hl,fun e => hh (.inl e)⟩,⟨hl,fun e => hh (.inr e)⟩,?_⟩; simp only [side,Pi.add_apply,Pi.single_apply]; split_ifs <;> grind
theorem test (h : i < j) (S : GaugeGroups.SimpleModel) (L K : ℕ) [NeZero L] : MirrorTest S.trace_continuous L K (swapPlane i j h) (mirror i j h S.model) (side i j) := by
  refine ⟨rfl,smear i j h S.trace_inv L K,fun f hf hf' => ?_⟩; let D := Function.support (f ∘ physicalCenter L K); have hd : D.Finite := (smear_formula S.model S.trace_continuous L K f hf).1; let u (q : IntPlaquette) := q.1 + Pi.single q.2.1.1 1; let v (q : IntPlaquette) := q.1 + Pi.single q.2.1.2 1; refine ⟨Prod.fst '' D ∪ u '' D ∪ v '' D, ((hd.image _).union (hd.image _)).union (hd.image _),fun U V he => (tsum_congr fun q => ?_)⟩
  open Classical in refine if hq : f (physicalCenter L K q) = 0 then (by simp only [hq,mul_zero]) else ?_
  have ha := hf' (subset_tsupport f hq); simp [Mirrors.ReflectingHyperplane.positiveSide,swapPlane,PeriodicLattice.coordVec, sub_dotProduct,single_dotProduct,physicalCenter] at ha; obtain ⟨h₁,h₂,h₃,h₄⟩ := local_face i j q ((mul_lt_mul_iff_left₀ (inv_pos.mpr (pow_pos (show 0 < (L:ℝ) by exact_mod_cast NeZero.pos L) K))).mp ha); have base := he q.1 (.inl (.inl ⟨q,hq,rfl⟩)); have ha₁ := he _ (.inl (.inr ⟨q,hq,rfl⟩)) _ h₃; have ha₂ := he _ (.inr ⟨q,hq,rfl⟩) _ h₄; dsimp only [u] at ha₁; dsimp only [v] at ha₂; simp only [latticeEnergy,base _ h₁,base _ h₂,ha₁,ha₂]
end Swap  end YangMills.Wilson.MomentLimits.PhaseWindow  end  section  open Set MeasureTheory  namespace YangMills.Wilson.MomentLimits.PhaseWindow  open Construction Construction.MomentLaw Construction.Mirrors  variable (i : Fin 4)
noncomputable def axisFace (q : IntPlaquette) : IntPlaquette := (if i = q.2.1.1 ∨ i = q.2.1.2 then negateCoord i q.1 - Pi.single i 1 else negateCoord i q.1,q.2)
theorem axisFace_twice : Function.Involutive (axisFace i) := by
  intro q; refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : i = q.2.1.1 ∨ i = q.2.1.2 <;> by_cases hj : j = i <;>
    simp [axisFace,negateCoord,h,hj]
theorem axis_center (L K : ℕ) (q : IntPlaquette) : physicalCenter L K (axisFace i q) = (axialHyperplane i 0).reflect (physicalCenter L K q) := by
  funext j; have h : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2; by_cases hj : j = i
  · subst j; by_cases ha : i = q.2.1.1
    · subst i; simp [physicalCenter,intBarycenter,axisFace,negateCoord,ReflectingHyperplane.reflect, axialHyperplane,PeriodicLattice.coordVec,single_dotProduct,h]; ring
    by_cases hb : i = q.2.1.2; · { subst i; simp [physicalCenter,intBarycenter,axisFace,negateCoord,ReflectingHyperplane.reflect, axialHyperplane,PeriodicLattice.coordVec,single_dotProduct,ha]; ring }; · { simp [physicalCenter,intBarycenter,axisFace,negateCoord,ReflectingHyperplane.reflect, axialHyperplane,PeriodicLattice.coordVec,single_dotProduct,ha,hb]; ring }
  · by_cases ht : i = q.2.1.1 ∨ i = q.2.1.2 <;>
      simp [physicalCenter,intBarycenter,axisFace,negateCoord,ReflectingHyperplane.reflect, axialHyperplane,PeriodicLattice.coordVec,hj,ht]
variable {G : GaugeModel}
theorem axis_energy (hi : ∀ g, G.normalizedRealTrace g⁻¹ = G.normalizedRealTrace g) (hc : ∀ g h, G.normalizedRealTrace (g*h) = G.normalizedRealTrace (h*g)) (U : LatticeField G) (q : IntPlaquette) : latticeEnergy G (axisField i U) q = latticeEnergy G U (axisFace i q) := by
  have h₁ (a b c d : G.Carrier) : G.normalizedRealTrace (a⁻¹*d*c*b⁻¹) = G.normalizedRealTrace (a*b*c⁻¹*d⁻¹) := (by rw [← hi (a*b*c⁻¹*d⁻¹), mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]; rw [hc a⁻¹]; simp only [mul_assoc]); have h₂ (a b c d : G.Carrier) : G.normalizedRealTrace (c*b⁻¹*a⁻¹*d) = G.normalizedRealTrace (a*b*c⁻¹*d⁻¹) := (by rw [← hi (a*b*c⁻¹*d⁻¹), mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, hc _ d]; simp only [mul_assoc]); obtain ⟨x,⟨a,b⟩,hab⟩ := q; have hn : a ≠ b := ne_of_lt hab; have same : negateCoord i (x + Pi.single i 1) = negateCoord i x - Pi.single i 1 := by ext j; by_cases h : j = i <;> simp [negateCoord,h]; abel
  have other (j) (hj : j ≠ i) : negateCoord i (x + Pi.single j 1) = negateCoord i x + Pi.single j 1 := by ext k; by_cases h : k = i <;> simp [negateCoord,h,hj.symm]
  have edge (j) (hj : j ≠ i) : negateCoord i (x + Pi.single j 1) - Pi.single i 1 = negateCoord i x - Pi.single i 1 + Pi.single j 1 := (by rw [other j hj]; abel); simp only [latticeEnergy,axisField,axisEdge,axisFace]; congr 1; by_cases ha : a = i
  · subst a; simp [hn,hn.symm,same,edge,h₁]
  by_cases hb : b = i; · { subst b; simp [ha,Ne.symm ha,same,edge,h₂] }; · { simp [ha,hb,Ne.symm ha,Ne.symm hb,other] }
theorem axis_smear (hi : ∀ g, G.normalizedRealTrace g⁻¹ = G.normalizedRealTrace g) (hc : ∀ g h, G.normalizedRealTrace (g*h) = G.normalizedRealTrace (h*g)) (L K : ℕ) (f : Point → ℝ) (U : LatticeField G) : coveredSmear G L K (f ∘ (axialHyperplane i 0).reflect) U = coveredSmear G L K f (axisField i U) := by unfold coveredSmear; rw [← (axisFace_twice i).toPerm.tsum_eq]; refine tsum_congr fun q => show latticeEnergy G U (axisFace i q) * f ((axialHyperplane i 0).reflect (physicalCenter L K (axisFace i q))) = _ from ?_; rw [← axis_center,axisFace_twice,axis_energy i hi hc]
variable (hc : Continuous G.normalizedRealTrace) (L K : ℕ) [NeZero L]
theorem axis_local (f : Point → ℝ) (hf : HasCompactSupport f) (h : tsupport f ⊆ (axialHyperplane i 0).positiveSide) : (⟨_,(smear_formula G hc L K f hf).2.1⟩ : C(LatticeField G,ℝ)) ∈ Localized G (fun x _ => 0 ≤ x i) := by
  let S := Function.support (f ∘ physicalCenter L K); have hs : S.Finite := (smear_formula G hc L K f hf).1; let u (q : IntPlaquette) := q.1 + Pi.single q.2.1.1 1; let v (q : IntPlaquette) := q.1 + Pi.single q.2.1.2 1; refine ⟨Prod.fst '' S ∪ u '' S ∪ v '' S, ((hs.image _).union (hs.image _)).union (hs.image _),fun U V he => (tsum_congr fun q => ?_)⟩; by_cases hq : f (physicalCenter L K q) = 0
  · simp only [hq,mul_zero]
  have hx : 0 ≤ q.1 i := (by have ha := h (subset_tsupport f hq); simp only [ReflectingHyperplane.positiveSide,axialHyperplane,PeriodicLattice.coordVec, mem_ofPred_eq,single_dotProduct,one_mul,physicalCenter] at ha; have hL : 0 < (L : ℝ) := (by exact_mod_cast NeZero.pos L); have hp : 0 < intBarycenter q i := pos_of_mul_pos_left ha (zpow_pos hL _).le; obtain ⟨s,-,hs',e⟩ := intBarycenter_eq_add q i; by_contra! hneg; linarith [(show (q.1 i : ℝ) ≤ -1 by exact_mod_cast (show q.1 i ≤ -1 by omega))]); have hs' (j : Fin 4) : 0 ≤ (q.1 + Pi.single j 1 : Sites) i := by rw [Pi.add_apply]; exact add_nonneg hx (by by_cases ha : i = j <;> simp [ha])
  have h₁ : U q.1 = V q.1 := funext fun j => he _ (.inl (.inl ⟨q,hq,rfl⟩)) j hx; have h₂ : U (u q) = V (u q) := funext fun j => he _ (.inl (.inr ⟨q,hq,rfl⟩)) j (hs' _); have h₃ : U (v q) = V (v q) := funext fun j => he _ (.inr ⟨q,hq,rfl⟩) j (hs' _); unfold u at h₂; unfold v at h₃; simp only [latticeEnergy,h₁,h₂,h₃]
theorem axis_test (S : GaugeGroups.SimpleModel) : MirrorTest S.trace_continuous L K (axialHyperplane i 0) (siteMirror i S.model) (fun x _ => 0 ≤ x i) := ⟨rfl,axis_smear i S.trace_inv S.trace_cyclic L K,axis_local i S.trace_continuous L K⟩
