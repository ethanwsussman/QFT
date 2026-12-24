import YangMills.Gibbs.SiteFormsAtAFiniteSideAreEuclidean
import YangMills.Gibbs.Coordinates.CovarianceOfComplexContourVariablesProof
import YangMills.Flow.Coupling.LatticeFormsHaveATreeGaugeProof
import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Flow.Coupling.LeastPointsOverAFieldAreOneOrbitProof
import YangMills.Flow.Towers.StepOfTheCovariantAveragesAtOneAtTheSideInfinityProof
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Filter
open scoped Quaternion Classical
namespace YangMills.Construction.RunningCouplingSlope
open Tower BlockAverages ColdStepAtMirrorFrames Matrices LinearConstraint
theorem suTwoComponents_add (A B : Matrices.ComplexMatrix2) :
    suTwoComponents (A + B) = suTwoComponents A + suTwoComponents B := funext fun c => by
  fin_cases c <;> simp [suTwoComponents] <;> ring
theorem suTwoComponents_smul (r : ℝ) (A : Matrices.ComplexMatrix2) :
    suTwoComponents (r • A) = r • suTwoComponents A := funext fun c => by
  fin_cases c <;> simp [suTwoComponents]
namespace TreeSlice
open Tower.GaugeCovarianceProof (restrictVertexFunction_self restrictVertexFunction_trans)
open FrameEdges
private theorem eq_cellCentre_of_treeConst {F : BlockFrame} (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    {A : Type*} (g : F.Site F.depth → A) (hg : ∀ b, IsAxialTreeBond b → g (b.1 + unitStep F.depth b.2) = g b.1)
    (x : F.Site F.depth) : g x = g (cellCentre F.depth (enclosingCell x)) := by
  obtain ⟨ho, hx⟩ := GaugeFixing.cellOffset_mem_and_eq (fun i => (zero_lt_two.trans_le (hs i))) hL x
  let atCentre (y : F.Site F.depth) := g y = g (cellCentre F.depth (enclosingCell x))
  have h := apply_eq_at_block_centre hL atCentre (enclosingCell x)
    (fun o i _ _ ht => congrArg (fun a => a = g (cellCentre F.depth (enclosingCell x))) (hg (_, i) ht).symm) _ ho
  rw [hx] at h; exact h.mpr rfl
section
variable {L n K : ℕ}
-- Frames
private theorem frameAtStep_numbers (hL : Conventions.IsAdmissibleBlockingFactor L) {j : ℕ} (hj : j < K) :
    Odd (frameAtStep L n K j).blockSide ∧ (∀ i, 2 ≤ (frameAtStep L n K j).extent i) ∧
      (∀ ν, (frameAtStep L n K j).period (frameAtStep L n K j).depth ν = 2 * L ^ (n + (K - j))) ∧
      (∀ ν, (frameAtStep L n K j).period (frameAtStep L n K j).top ν = 2 * L ^ (n + (K - (j + 1)))) := by
  have hf := MinimizersFormOneGaugeOrbit.compatible_frameAtStep (n := n) hL hj
  refine ⟨hL.1, fun i => ?_, hf.period_eq j (Nat.le_succ j), hf.period_eq (j+1) le_rfl⟩
  rw [← BlockOffsets.period_top]; change 2 ≤ (frameAtStep L n K j).period (j+1) i
  rw [hf.period_eq (j+1) le_rfl]; exact Nat.le_mul_of_pos_right 2 (pow_pos hL.pos _)
private def treeDiff {m : ℕ} (j : ℕ) {F : BlockFrame} {l : ℕ} (b : F.Site l × Fin 4)
    (v : Vertex L n K m → ComplexMatrix2) : ComplexMatrix2 := restrictVertexFunction j v (edgeOfCoords (L := L)
    (n := n) (k := K) j b).target - restrictVertexFunction j v (edgeOfCoords (L := L) (n := n) (k := K) j b).source
private theorem treeDiff_eq (hL0 : 0 < L) {m j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ}
    (hper : ∀ ν, F.period l ν = 2 * L ^ (n + (K - j))) (b : F.Site l × Fin 4) (v : Vertex L n K m → ComplexMatrix2) :
    treeDiff (L := L) (n := n) (K := K) j b v = restrictVertexFunction j v (liftSite j (b.1 + unitStep l b.2)) -
        restrictVertexFunction j v (liftSite j b.1) := by
  rw [liftSite_add hL0 hj hper]; rfl
end
-- Algebra
def ofComponents (b : Fin 3 → ℝ) : ComplexMatrix2 :=
  !![(b 0 : ℂ), (b 2 : ℂ) - Complex.I * (b 1 : ℂ); (b 2 : ℂ) + Complex.I * (b 1 : ℂ), -(b 0 : ℂ)]
theorem ofComponents_mem (b : Fin 3 → ℝ) : ofComponents b ∈ ComplexMatrix2.hermitianTraceless := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ofComponents, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    ring
  · simp [ofComponents, ComplexMatrix2.fullTrace, Matrix.trace_fin_two]
theorem suTwoComponents_ofComponents (b : Fin 3 → ℝ) : suTwoComponents (ofComponents b) = b := funext fun c => by
  fin_cases c <;> simp [suTwoComponents, ofComponents]
theorem ofComponents_suTwoComponents {D : ComplexMatrix2} (hD : D ∈ ComplexMatrix2.hermitianTraceless) :
    ofComponents (suTwoComponents D) = D := by
  apply smul_right_injective _ Complex.I_ne_zero
  dsimp only
  rw [FibreHessianSteps.I_smul_eq_quaternionToMatrix (ofComponents_mem _),
    FibreHessianSteps.I_smul_eq_quaternionToMatrix hD, suTwoComponents_ofComponents]
theorem eq_zero_of_suTwoComponents {D : ComplexMatrix2} (hD : D ∈ ComplexMatrix2.hermitianTraceless)
    (h : suTwoComponents D = 0) : D = 0 := by
  rw [← ofComponents_suTwoComponents hD, h]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [ofComponents]
section Slice
variable {L n K : ℕ}
private theorem descending_induction {P : ℕ → Prop} (hK : P K) (step : ∀ j, j < K → P (j + 1) → P j) :
    ∀ j, j ≤ K → P j := fun _ hj => Nat.decreasingInduction (motive := fun j _ => P j) step hK hj
private theorem restrict_cellCentre (hL : Conventions.IsAdmissibleBlockingFactor L) {m j : ℕ} (hmj : m ≤ j) (hj : j <
    K) (v : Vertex L n K m → ComplexMatrix2) (z : (frameAtStep L n K j).Cell) : restrictVertexFunction j v (liftSite j
    (cellCentre (frameAtStep L n K j).depth z)) = restrictVertexFunction (j + 1) v (liftSite (j + 1) z) := by
  rw [FibreHessianSteps.liftSite_centre hL.pos hj]
  exact congrFun (restrictVertexFunction_trans hL.pos (Nat.le_succ j) hmj v) (liftSite (j + 1) z)
private theorem eq_zero_of_treeDiff (hL : Conventions.IsAdmissibleBlockingFactor L) (v : Vertex L n K 0 →
    ComplexMatrix2) (hv : ∀ x, v x ∈ ComplexMatrix2.hermitianTraceless) (htop : ∀ y, restrictVertexFunction K v y = 0)
    {m : ℕ} (hm : m ≤ K) (hd : ∀ (j : Fin K), m ≤ j → ∀ (b : ↥(treeEdges (frameAtStep L n K j))),
    suTwoComponents (treeDiff (L := L) (n := n) (K := K) j b.1 v) = 0) : restrictVertexFunction m v = 0 := by
  have key : ∀ j, j ≤ K → m ≤ j → ∀ y : Vertex L n K j, restrictVertexFunction j v y = 0 := by
    refine descending_induction (fun _ => htop) fun j hj ih hmj y => ?_
    obtain ⟨hodd, hs, hpt, hpn⟩ := frameAtStep_numbers (n := n) hL hj
    have hmem (y) : restrictVertexFunction j v y ∈ ComplexMatrix2.hermitianTraceless := hv _
    have hconst (b) (hb : IsAxialTreeBond b) : restrictVertexFunction j v (liftSite (L := L) (n := n) (K := K) j
          (b.1 + unitStep (frameAtStep L n K j).depth b.2)) = restrictVertexFunction j v (liftSite j b.1) := by
      have h : suTwoComponents (treeDiff (L := L) (n := n) (K := K) j b v) = 0 :=
        hd ⟨j, hj⟩ hmj ⟨b, Finset.mem_filter.mpr
          ⟨FibreHessianSteps.mem_innerBonds_all hodd (fun i => by have := hs i; omega) b, hb⟩⟩
      rw [treeDiff_eq hL.pos hj.le hpt] at h
      exact sub_eq_zero.mp (eq_zero_of_suTwoComponents (ComplexMatrix2.hermitianTraceless.sub_mem (hmem _) (hmem _)) h)
    obtain ⟨x, rfl⟩ := liftSite_surjective (n := n) hL.pos hj.le hpt y
    have := eq_cellCentre_of_treeConst hodd hs
      (fun x => restrictVertexFunction j v (liftSite (L := L) (n := n) (K := K) j x)) hconst x
    exact this.trans (Eq.trans (restrict_cellCentre hL (Nat.zero_le j) hj _ _) (ih (Nat.le.step hmj) _))
  exact funext (key m hm le_rfl)
private def treeDiffMap (L n K : ℕ) :
    ↥(topVanishingGauges L n K) →ₗ[ℝ] EuclideanSpace ℝ (TreeChainCoord L n K) where
  toFun v := WithLp.toLp 2 fun e => suTwoComponents (treeDiff (L := L) (n := n) (K := K) e.1 e.2.1.1
    ((v : vertexFunctionSpace L n K 0) : Vertex L n K 0 → ComplexMatrix2)) e.2.2
  map_add' v w :=
    PiLp.ext fun e => by
      simp [treeDiff, restrictVertexFunction, PeriodicLattice.restrictGaugeMap, add_sub_add_comm, suTwoComponents_add]
  map_smul' r v :=
    PiLp.ext fun e => by
      simp [treeDiff, restrictVertexFunction, PeriodicLattice.restrictGaugeMap, ← smul_sub, suTwoComponents_smul]
private theorem treeDiffMap_bijective (hL : Conventions.IsAdmissibleBlockingFactor L) :
    Function.Bijective (treeDiffMap L n K) := by
  refine ⟨?_, fun t => ?_⟩
  · rw [injective_iff_map_eq_zero]; refine @fun v hv => Subtype.ext (Subtype.ext ?_)
    rw [← restrictVertexFunction_self hL.pos (j := 0) (v.1 : Vertex L n K 0 → ComplexMatrix2)]
    refine eq_zero_of_treeDiff hL _ (fun x => v.1.2 x (Set.mem_univ x)) (vanishing_at_top v)
      (Nat.zero_le _) fun j _ b => ?_
    exact funext fun c => congrArg (fun f : EuclideanSpace ℝ (TreeChainCoord L n K) => f ⟨j, (b, c)⟩) hv
  · let y (j : Fin K) (b : ↥(treeEdges (frameAtStep L n K j))) (c : Fin 3) := t ⟨j, (b,c)⟩
    have key : ∀ m, m ≤ K → ∃ g : Vertex L n K m → ComplexMatrix2, (∀ x, g x ∈ ComplexMatrix2.hermitianTraceless) ∧
        (∀ w, restrictVertexFunction K g w = 0) ∧ ∀ (j : Fin K), m ≤ j → ∀ b : ↥(treeEdges (frameAtStep L n K j)),
          suTwoComponents (treeDiff (L := L) (n := n) (K := K) j b.1 g) = y j b := by
      refine descending_induction ⟨0, fun _ => ComplexMatrix2.hermitianTraceless.zero_mem,
        fun w => ?_, fun j hj => ?_⟩ ?_
      · simp [restrictVertexFunction, PeriodicLattice.restrictGaugeMap]
      · have := j.isLt; omega
      intro j hj ⟨g, hg, htop, htree⟩; obtain ⟨hodd, hs, hpt, hpn⟩ := frameAtStep_numbers (n := n) hL hj
      set F := frameAtStep L n K j with hF
      let c : F.Cell → ↥ComplexMatrix2.hermitianTraceless := fun z => ⟨g (liftSite j.succ z), hg _⟩
      let ζ : F.Site F.depth × Fin 4 → ↥ComplexMatrix2.hermitianTraceless := fun b =>
        if h : b ∈ treeEdges F then ⟨ofComponents (y ⟨j, hj⟩ ⟨b, h⟩), ofComponents_mem _⟩ else 0
      obtain ⟨f, hc, hζ⟩ := FlatLinearization.exists_of_treeDifferences hodd hs c ζ
      have hinj := liftSite_injective (n := n) (K := K) hL.pos hj.le hpt
      have hsurj := liftSite_surjective (n := n) (K := K) hL.pos hj.le hpt
      let g' : Vertex L n K j → ComplexMatrix2 := fun w => (f (Function.surjInv hsurj w) : ComplexMatrix2)
      have hg' (x) : g' (liftSite j x) = (f x : ComplexMatrix2) :=
        congrArg (fun p => (f p : ComplexMatrix2)) (Function.leftInverse_surjInv ⟨hinj, hsurj⟩ x)
      have hr : restrictVertexFunction (j + 1) g' = g := funext fun w => by
        obtain ⟨z, rfl⟩ := liftSite_surjective (n := n) (K := K) hL.pos hj hpn w
        have h := restrict_cellCentre (L := L) (n := n) (K := K) hL le_rfl hj g' z
        rw [restrictVertexFunction_self hL.pos, hg', hc] at h
        exact h.symm
      refine ⟨g', fun w => (f _).2, fun w => ?_, fun i hi b => ?_⟩
      · rw [← restrictVertexFunction_trans hL.pos (show j + 1 ≤ K from hj) (Nat.le_succ j), hr]; exact htop w
      · rcases Nat.eq_or_lt_of_le hi with e | e
        · obtain ⟨i, hi'⟩ := i
          simp only at e; subst e
          rw [treeDiff_eq hL.pos hj.le hpt, restrictVertexFunction_self hL.pos, hg', hg']
          have h := congrArg (fun z : ↥ComplexMatrix2.hermitianTraceless => suTwoComponents z.val)
            (hζ b.1 (Finset.mem_filter.mp b.2).2)
          have hb : b.1 ∈ treeEdges F := b.2
          simpa only [ζ, dif_pos hb, suTwoComponents_ofComponents] using! h
        · have e2 : restrictVertexFunction (i : ℕ) g' = restrictVertexFunction i g := by
            rw [← hr, restrictVertexFunction_trans hL.pos e (Nat.le_succ j)]
          have := htree i e b; unfold treeDiff at this ⊢; rwa [e2]
    obtain ⟨v,hv,htop,hd⟩ := key 0 (Nat.zero_le _)
    refine ⟨⟨⟨v, fun x _ => hv x⟩, Subtype.ext (funext htop)⟩, PiLp.ext fun e => ?_⟩
    obtain ⟨j,b,c⟩ := e; exact congrFun (hd j (Nat.zero_le _) b) c
/-- Invert the full tree map on data supported at one level.
The vanishing upper differences force zero gauge at the following level. -/
theorem exists_levelGauge (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (j : Fin K) : ∃ g : (TreeCoord
    (frameAtStep L n K j) → ℝ) →ₗ[ℝ] (Vertex L n K j → ComplexMatrix2), (∀ z, g z ∈ vertexFunctionSpace L n K j) ∧
    (∀ z, restrictVertexFunction (j.val + 1) (g z) = 0) ∧ ∀ z (b : ↥(treeEdges (frameAtStep L n K j)))
    (c : Fin 3), suTwoComponents (g z (edgeOfCoords (L := L) (n := n) (k := K) j b.1).target -
    g z (edgeOfCoords (L := L) (n := n) (k := K) j b.1).source) c = z (b,c) := by
  let i : (TreeCoord (frameAtStep L n K j) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (TreeChainCoord L n K) :=
    { toFun := fun z => WithLp.toLp 2 fun ⟨l,b⟩ => if h : l = j then z (h ▸ b) else 0
      map_add' := fun x y => PiLp.ext fun ⟨l,b⟩ => by by_cases h : l = j <;> simp [h]
      map_smul' := fun r x => PiLp.ext fun ⟨l,b⟩ => by by_cases h : l = j <;> simp [h] }
  let E := LinearEquiv.ofBijective _ (treeDiffMap_bijective (K := K) (n := n) hL)
  let v := E.symm.toLinearMap ∘ₗ i
  let g : (TreeCoord (frameAtStep L n K j) → ℝ) →ₗ[ℝ] (Vertex L n K j → ComplexMatrix2) :=
    { toFun := fun z => restrictVertexFunction j ((v z).1 : Vertex L n K 0 → ComplexMatrix2)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by rw [map_smul]; rfl }
  have hv (z) (e : TreeChainCoord L n K) : treeDiffMap L n K (v z) e = i z e :=
    congrArg (fun t : EuclideanSpace ℝ (TreeChainCoord L n K) => t e) (E.apply_symm_apply (i z))
  refine ⟨g, fun z x _ => (v z).1.2 _ (Set.mem_univ _), fun z => ?_, fun z b c => ?_⟩
  · change restrictVertexFunction (j.val + 1) (restrictVertexFunction j ((v z).1 : Vertex L n K 0 → ComplexMatrix2)) = 0
    rw [restrictVertexFunction_trans hL.pos (Nat.le_succ _) (Nat.zero_le _)]
    refine eq_zero_of_treeDiff hL _ (fun x => (v z).1.2 x (Set.mem_univ x))
      (vanishing_at_top (v z)) j.isLt fun l hl b => funext fun c => ?_
    have h : l ≠ j := fun h => (Nat.not_succ_le_self _) (h ▸ hl); exact (hv z ⟨l,b,c⟩).trans (by simp [i,h])
  · exact (hv z ⟨j,b,c⟩).trans (by simp [i])
end Slice
variable {L n K : ℕ}
theorem covDiff_on_tree {a ρ : ℝ} {V : TorusFields.TorusField (2 * L ^ n)} {X : ChainPoint L n K}
    (hR : RepresentsMinimizerChain a ρ V X) (j : Fin K) (b : ↥(treeEdges (frameAtStep L n K j)))
    (g : Vertex L n K j → ComplexMatrix2) : covDiff (levelField X j) g (edgeOfCoords j b.1) = g (edgeOfCoords
    (L := L) (n := n) (k := K) j b.1).target - g (edgeOfCoords (L := L) (n := n) (k := K) j b.1).source := by
  have ht : IsAxialTreeBond b.1 := (Finset.mem_filter.mp b.2).2
  have he : fieldAboveFrame true a ρ 0 (topFieldAtStep a ρ L n K j V) 0 b.1.1 b.1.2 = 1 := by
    unfold fieldAboveFrame chartedField; rw [if_neg ht.1, if_pos ht]
  rw [Translations.covDiff_of_pos (FrameEdges.positive L n K j b.1), hR.level j.2 b.1, he]
  rw [show SoftAverages.quaternionToMatrix ((1 : UnitQuaternion) : ℍ[ℝ]) = 1 from
    SoftAverages.quaternionToMatrix_one]
  simp [ComplexMatrix2.conjugateBy]
end TreeSlice
open TreeSlice in
theorem treeCoordsTransversalSlice_holds
    (hRel : ChainMapsAtCompactPoints) (hE : FormOnAFibre.VertexFunctionsAreEuclidean.Statement)
    (L : ℕ) (hL : Conventions.IsAdmissibleBlockingFactor L) (k n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a ρ : ℝ) (V : TorusFields.TorusField (2 * L ^ n))
      (P : ChainPoint L n (k + 1)), IsCompactValued P → RepresentsMinimizerChain a ρ V P →
        ∀ l : LevelForms L n (k + 1) →ₗ[ℝ] EuclideanSpace ℝ (TreeChainCoord L n (k + 1)),
          (∀ ξ e, l ξ e = transportCoords P ξ ⟨e.1, .inr e.2⟩) → IsTransversalSlice P l ∧ sliceOrbitVolume P l = c := by
  have hE0 := hE L n (k + 1) 0 hL hn (Nat.zero_le _)
  have hbij := treeDiffMap_bijective (K := k + 1) (n := n) hL
  haveI := hE0.1
  letI := hE0.2.choose.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore hE0.2.choose.toCore
  refine ⟨absDetOfMap (treeDiffMap L n (k + 1)), absDetOfMap_pos_of_injective _ hbij.1, ?_⟩
  intro a ρ V X hX hR l hl; have hmove := (hRel L hL (k + 1) n (by omega) hn X hX).orbit_levels
  have key : l ∘ₗ gaugeOrbitMap X ∘ₗ (topVanishingGauges L n (k + 1)).subtype = treeDiffMap L n (k + 1) := by
    refine LinearMap.ext fun v => PiLp.ext fun e => ?_; obtain ⟨j, b, c⟩ := e
    show l (gaugeOrbitMap X v.1) ⟨j, (b, c)⟩ = _; rw [hl]
    show suTwoComponents (tangentTransport X (gaugeOrbitMap X v.1) j (edgeOfCoords j b.1)) c =
      suTwoComponents (treeDiff (L := L) (n := n) (K := k + 1) j b.1
        ((v.1 : vertexFunctionSpace L n (k + 1) 0) : Vertex L n (k + 1) 0 → ComplexMatrix2)) c
    rw [hmove v.1 j j.isLt.le, covDiff_on_tree hR j b] <;> rfl
  refine ⟨?_, ?_⟩
  · unfold IsTransversalSlice; exact key.symm ▸ hbij
  rw [sliceOrbitVolume, dif_pos hE0]; exact congrArg absDetOfMap key
end YangMills.Construction.RunningCouplingSlope
end
open Filter
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope
open Tower BlockAverages ColdStepAtMirrorFrames
namespace LevelFormMap
private def radialCoeff (θ : ℝ) : ℝ := (Real.cos θ - Real.sinc θ) / θ ^ 2
private def idCoeff (θ : ℝ) : ℝ := Real.sinc θ * Real.cos θ
private def crossCoeff (θ : ℝ) : ℝ := Real.sinc θ ^ 2
private def projCoeff (θ : ℝ) : ℝ := Real.sinc θ ^ 2 + radialCoeff θ * Real.cos θ
private theorem sin_eq_sinc_mul (θ : ℝ) : Real.sin θ = Real.sinc θ * θ :=
  Eq.symm (@PeriodicLattice.ElementaryStepFacts.sinc_mul_self_eq_sin θ)
private theorem hasDerivAt_exp_add_smul (w x : ℍ[ℝ]) (hw : w.re = 0) (hx : x.re = 0) (h0 : w ≠ 0) : HasDerivAt
    (fun r : ℝ => NormedSpace.exp (w + r • x)) ((-(Real.sinc ‖w‖) * (w.imI * x.imI + w.imJ * x.imJ + w.imK * x.imK)) •
    (1 : ℍ[ℝ]) + (radialCoeff ‖w‖ * (w.imI * x.imI + w.imJ * x.imJ + w.imK * x.imK)) • w + Real.sinc ‖w‖ • x) 0 := by
  set s := w.imI * x.imI + w.imJ * x.imJ + w.imK * x.imK with hs
  have hθ : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hline := LineCalculus.hasDerivAt_affineLine w x (0 : ℝ)
  have hρ : HasDerivAt (fun r : ℝ => ‖w + r • x‖) (s / ‖w‖) 0 := by
    have hd := hline.norm_sq.sqrt (by simpa using h0)
    simp only [zero_smul,add_zero,Real.sqrt_sq_eq_abs,abs_norm] at hd
    refine hd.congr_deriv ?_; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; simp [Quaternion.inner_def,hs,hw,hx]
  have hq := hρ.sin.fun_div hρ (by simpa using hθ)
  have he (r : ℝ) : NormedSpace.exp (w + r • x) = Real.cos ‖w + r • x‖ • (1 : ℍ[ℝ]) +
      (Real.sin ‖w + r • x‖ / ‖w + r • x‖) • (w + r • x) := by
    rw [Quaternion.exp_of_re_eq_zero _ (by simp [hw,hx]),← Quaternion.coe_mul_eq_smul _ 1,mul_one]
  simp_rw [he]; refine ((hρ.cos.smul_const (1 : ℍ[ℝ])).add (hq.smul hline)).congr_deriv ?_
  have hsn := sin_eq_sinc_mul ‖w‖
  have hsc : Real.sin ‖w‖ / ‖w‖ = Real.sinc ‖w‖ := by rw [Real.sinc_of_ne_zero hθ]
  simp only [zero_smul, add_zero, hsc]
  rw [show -Real.sin ‖w‖ * (s / ‖w‖) = -Real.sinc ‖w‖ * s by rw [hsn]; field_simp,
    show (Real.cos ‖w‖ * (s / ‖w‖) * ‖w‖ - Real.sin ‖w‖ * (s / ‖w‖)) / ‖w‖ ^ 2 = radialCoeff ‖w‖ * s by
      unfold radialCoeff; rw [hsn]; field_simp]
  abel
private def expLeftDerivMatrix (w : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![idCoeff ‖w‖ + projCoeff ‖w‖ * w.imI * w.imI, -crossCoeff ‖w‖ * w.imK + projCoeff ‖w‖ * w.imI * w.imJ,
      crossCoeff ‖w‖ * w.imJ + projCoeff ‖w‖ * w.imI * w.imK;
    crossCoeff ‖w‖ * w.imK + projCoeff ‖w‖ * w.imJ * w.imI, idCoeff ‖w‖ + projCoeff ‖w‖ * w.imJ * w.imJ,
      -crossCoeff ‖w‖ * w.imI + projCoeff ‖w‖ * w.imJ * w.imK;
    -crossCoeff ‖w‖ * w.imJ + projCoeff ‖w‖ * w.imK * w.imI, crossCoeff ‖w‖ * w.imI + projCoeff ‖w‖ * w.imK * w.imJ,
      idCoeff ‖w‖ + projCoeff ‖w‖ * w.imK * w.imK]
private theorem imaginaryComponents_expLeftDeriv (w x : ℍ[ℝ]) (hw : w.re = 0) (hx : x.re = 0) :
    imaginaryComponents (expLeftDeriv w x) = Matrix.mulVec (expLeftDerivMatrix w) (imaginaryComponents x) := by
  rcases (open Classical in Decidable.em (w = 0)) with rfl | h0
  · rw [expLeftDeriv_apply,(hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=ℍ[ℝ])).fderiv]; funext c
    fin_cases c <;>
      simp [imaginaryComponents, expLeftDerivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, idCoeff]
  · have hd : HasDerivAt (fun r : ℝ => NormedSpace.exp (w + r • x)) (fderiv ℝ NormedSpace.exp w x) 0 :=
      LineCalculus.hasDerivAt_comp_add_smul_zero (NormedSpace.exp_analytic (𝕂:=ℝ) w).differentiableAt
    have he : NormedSpace.exp (-w) = Real.cos ‖w‖ • (1 : ℍ[ℝ]) + (-Real.sinc ‖w‖) • w := by
      rw [Quaternion.exp_of_re_eq_zero _ (by simp [hw]),norm_neg,← Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr h0),
        ← Quaternion.coe_mul_eq_smul (Real.cos ‖w‖) 1,mul_one,smul_neg,neg_smul]
    rw [expLeftDeriv_apply,hd.unique (hasDerivAt_exp_add_smul w x hw hx h0),he]; funext c
    fin_cases c <;>
      simp [imaginaryComponents, expLeftDerivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, idCoeff,
        crossCoeff, projCoeff, hw, hx] <;> ring
private theorem det_expLeftDerivMatrix (w : ℍ[ℝ]) (hw : w.re = 0) : (expLeftDerivMatrix w).det = Real.sinc ‖w‖ ^ 2 := by
  have hS : w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = ‖w‖ ^ 2 := by
    rw [sq ‖w‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hw]; ring
  have hdet : (expLeftDerivMatrix w).det =
      (idCoeff ‖w‖ + projCoeff ‖w‖ * ‖w‖ ^ 2) * (idCoeff ‖w‖ ^ 2 + crossCoeff ‖w‖ ^ 2 * ‖w‖ ^ 2) := by
    rw [← hS, Matrix.det_fin_three]; simp [expLeftDerivMatrix]; ring
  rw [hdet]
  set θ := ‖w‖ with hθ
  if h0 : θ = 0 then simp [h0, idCoeff] else ?neg
  · have htrig := Real.sin_sq_add_cos_sq θ; rw [sin_eq_sinc_mul] at htrig
    have h1 : idCoeff θ + projCoeff θ * θ ^ 2 = 1 := by
      unfold idCoeff projCoeff radialCoeff; field_simp; nlinarith [htrig]
    suffices h2 : idCoeff θ ^ 2 + crossCoeff θ ^ 2 * θ ^ 2 = Real.sinc θ ^ 2 by rw [h1, h2, one_mul]
    · unfold idCoeff crossCoeff; linear_combination Real.sinc θ ^ 2 * htrig
private theorem exp_haarLogRatio (w : imaginaryQuaternions) (hw : ‖w‖ < Real.pi) :
    Real.exp (haarLogRatio w) = Real.sinc ‖w‖ ^ 2 := by
  have hp := Matrices.ComplexMatrix2.sinc_pos_of_lt_pi (norm_nonneg w) hw
  rw [haarLogRatio, haarRadialDensity, if_pos hw, haarRadialDensity, if_pos Real.pi_pos,
    Real.sinc_zero, div_div_div_cancel_right₀ (by positivity : (2:ℝ) * Real.pi^2 ≠ 0),
    one_pow, div_one, Real.exp_log (by positivity)]
section Chart
variable {F : BlockFrame}
open Classical in
private def chordDerivMatrix (w : (FrameChordBond F) → ℍ[ℝ]) :
    Matrix (ReferenceDensity.ChartCoord F) (ReferenceDensity.ChartCoord F) ℝ :=
  (Matrix.blockDiagonal fun b => expLeftDerivMatrix (w b)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)
open Classical
private theorem det_chordDerivMatrix (w : (FrameChordBond F) → ℍ[ℝ]) (hw : ∀ b, (w b).re = 0) :
    (chordDerivMatrix w).det = ∏ b, Real.sinc ‖w b‖ ^ 2 := by
  unfold chordDerivMatrix; rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun b _ => det_expLeftDerivMatrix _ (hw b)
private theorem chordDerivMatrix_mulVec (w : (FrameChordBond F) → ℍ[ℝ])
    (x : ReferenceDensity.ChartCoord F → ℝ) (i : ReferenceDensity.ChartCoord F) :
    Matrix.mulVec (chordDerivMatrix w) x i = Matrix.mulVec (expLeftDerivMatrix (w i.1)) (fun c => x (i.1, c)) i.2 := by
  simp only [Matrix.mulVec, dotProduct, chordDerivMatrix, Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · exact Finset.sum_congr rfl fun c _ => by simp [Matrix.blockDiagonal_apply]
  · refine @fun b hb => Finset.sum_eq_zero fun c _ => ?_; simp [Matrix.blockDiagonal_apply, Ne.symm hb]
end Chart
private theorem imaginaryComponents_toImaginary (v : EuclideanSpace ℝ (Fin 3)) :
    imaginaryComponents ((toImaginary v : imaginaryQuaternions) : ℍ[ℝ]) = fun c => v c := funext fun c => by
  fin_cases c <;> simp [imaginaryComponents, toImaginary]
-- Assembly
variable {L n k : ℕ}
open Classical in
private theorem exists_chordRows_matrix (j : Fin k) (U : Edge L n k j → Matrices.ComplexMatrix2)
    (g : (TreeCoord (frameAtStep L n k j) → ℝ) →ₗ[ℝ] (Vertex L n k j → Matrices.ComplexMatrix2)) :
    ∃ C : Matrix (ReferenceDensity.ChartCoord (frameAtStep L n k j)) (TreeCoord (frameAtStep L n k j)) ℝ,
      ∀ z i, Matrix.mulVec C z i = levelCoords j (covDiff U (g z)) (.inl i) := by
  let Φ : (TreeCoord (frameAtStep L n k j) → ℝ) →ₗ[ℝ]
      (ReferenceDensity.ChartCoord (frameAtStep L n k j) → ℝ) :=
    { toFun := fun z i => levelCoords j (covDiff U (g z)) (.inl i)
      map_add' := fun z z' => funext fun i => by
        simp only [levelCoords, Translations.covDiff_of_pos (FrameEdges.positive L n k j i.1.1),
          map_add, Pi.add_apply, LeftChartGauge.conjugateBy_add, add_sub_add_comm, suTwoComponents_add]
      map_smul' := fun r z => funext fun i => by
        simp only [levelCoords, Translations.covDiff_of_pos (FrameEdges.positive L n k j i.1.1),
          map_smul, Pi.smul_apply, LeftChartGauge.conjugateBy_smul, ← smul_sub, suTwoComponents_smul,
          RingHom.id_apply] }
  exact ⟨LinearMap.toMatrix' Φ, fun z i => by rw [LinearMap.toMatrix'_mulVec]; rfl⟩
end LevelFormMap
open Classical LevelFormMap ChainLogWeightSteps in
theorem existsLevelFormMap_holds {a ρ : ℝ} {L n k : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (h0 : 0 < ρ) (h1 : ρ ≤ 1) {V : TorusFields.TorusField (2 * L ^ n)}
    {P : ChainPoint L n k} (hR : RepresentsMinimizerChain a ρ V P) :
    ∃ A : Matrix (ChainCoord L n k) (ChainCoord L n k) ℝ, A.det = Real.exp (∑ m : Fin k, ∑ e,
        ColdStepAtMirrorFrames.haarLogRatio (minimizerCoordAtStep a ρ L n k m V e)) ∧
      ∀ u : ChainCoord L n k → ℝ, IsChartPlusGauge a ρ V P (fun m i => u ⟨m, .inl i⟩) (Matrix.mulVec A u) ∧
        ∀ (m : Fin k) (i : TreeCoord (frameAtStep L n k m)), Matrix.mulVec A u ⟨m, .inr i⟩ = u ⟨m, .inr i⟩ := by
  choose g hgm hgr hgt using fun j : Fin k => TreeSlice.exists_levelGauge hL hn j
  choose C hC using fun j : Fin k => exists_chordRows_matrix j (levelField P j) (g j)
  let w (j : Fin k) (b : FrameChordBond (frameAtStep L n k j)) : ℍ[ℝ] := minimizerCoordAtStep a ρ L n k j V b
  let M (j : Fin k) : Matrix (LevelCoord (frameAtStep L n k j)) (LevelCoord (frameAtStep L n k j)) ℝ :=
    Matrix.fromBlocks (chordDerivMatrix (w j)) (C j) 0 1
  refine ⟨Matrix.blockDiagonal' M, ?_, fun u => ⟨fun j => ?_, fun j i => ?_⟩⟩
  · rw [det_blockDiagonal'_eq_prod, Real.exp_sum]; refine Finset.prod_congr rfl fun j _ => ?_
    have hre (b) : (w j b).re = 0 := (minimizerCoordAtStep a ρ L n k j V b).2
    have hlt (b) : ‖minimizerCoordAtStep a ρ L n k j V b‖ < Real.pi :=
      by
        rw [minimizerCoordAtStep, SharedProofs.minimizerCoords_zero]
        exact ((minimizingCoordinates_norm_le (a := a) h0.le (finiteCells (frameAtStep L n k j))
          (topFieldAtStep a ρ L n k j V) b.1).trans h1).trans_lt (by linarith [Real.pi_gt_three])
    have e := Matrix.det_fromBlocks_zero₂₁ (chordDerivMatrix (w j)) (C j) 1
    rw [Matrix.det_one, mul_one, det_chordDerivMatrix (w j) hre] at e; rw [Real.exp_sum]
    refine Eq.trans ?_ (Finset.prod_congr rfl fun b _ => (exp_haarLogRatio _ (hlt b)).symm)
    convert e
    rfl
  · let z (i : TreeCoord (frameAtStep L n k j)) := u ⟨j, .inr i⟩; refine ⟨g j z, hgm j z, hgr j z, fun e => ?_⟩
    unfold M; rw [mulVec_blockDiagonal'_apply, Matrix.fromBlocks_mulVec]
    cases e with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, chordDerivMatrix_mulVec, hC]; congr 1
      show _ = imaginaryComponents (expLeftDeriv (minimizerCoordAtStep a ρ L n k j V i.1 : ℍ[ℝ])
        (toImaginary (WithLp.toLp 2 fun c => u ⟨j, .inl (i.1, c)⟩) : ℍ[ℝ])) i.2
      rw [imaginaryComponents_expLeftDeriv _ _ (minimizerCoordAtStep a ρ L n k j V i.1).2 (toImaginary _).2,
        imaginaryComponents_toImaginary]
      rfl
    | inr i =>
      have ht : levelCoords j (covDiff (levelField P j) (g j z)) (.inr i) = z i := by
        rw [levelCoords, TreeSlice.covDiff_on_tree hR j i.1]; exact hgt j z i.1 i.2
      simp [ht, chartDirection, z]
  · unfold M; rw [mulVec_blockDiagonal'_apply, Matrix.fromBlocks_mulVec]; simp
end YangMills.Construction.RunningCouplingSlope
end
