import YangMills.Gibbs.Chessboard.IsometriesThatKeepTheFacePlanesAtEveryMirrorGridProof
import YangMills.Gibbs.Fields.LatticeIsometriesOfFourSpaceAsBijections
namespace YangMills.Construction.ChessboardTori
open Set MeasureTheory
open InfiniteLattice (AmbientSpace)
namespace ChessboardBoundOnReflectionGrids
section
noncomputable abbrev periodOf (D : ChessboardSetup) : ℝ := PeriodicLattice.torusSide D.L D.m
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem proj_surjective : Function.Surjective D.proj := TestFunctions.torusProj_surjective _
theorem mem_interior_cell_iff {k : Fin 4 → ℤ} {x : AmbientSpace} : x ∈ interior (g.cell k) ↔
    ∀ μ, g.origin μ + g.cellSide * k μ < x μ ∧ x μ < g.origin μ + g.cellSide * k μ + g.cellSide := by
  rw [MirrorGridsAllSides.WallPreserving.interior_cell]
  simp only [Set.mem_pi, mem_univ, true_imp_iff, mem_Ioo]
variable {g} {n : ℤ}
theorem torusCellInterior_proj_image (hn : periodOf D = n * g.cellSide) (k : Fin 4 → ℤ) :
    g.torusCellInterior (D.proj '' g.cell k) = D.proj '' interior (g.cell k) := by
  have hcount : g.cellsAcross = (n : ℝ) := by
    change periodOf D / g.cellSide = _; rw [hn, mul_div_cancel_right₀ _ g.cellSide_pos.ne']
  exact CellsBlocksAndSigns.torusCellInterior_image g (CellsBlocksAndSigns.sameTorusImageCriterion hn hcount) ⟨k, rfl⟩
theorem period_eq_mul_cellSide (hA : ReflectionGridArithmetic.Statement) (g : ReflectionGrid D)
    (hside : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) :
    periodOf D = g.cellsPerTorusSide * g.cellSide := (div_eq_iff g.cellSide_pos.ne').mp ((hA D).2 g hside).1.1
end
section
variable {D : ChessboardSetup} {g g' : ReflectionGrid D}
variable (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k')
include hf
theorem wall_levels_of_coarse
    (μ : Fin 4) (k : ℤ) : ∃ k' : ℤ, g'.origin μ + k * g'.cellSide = g.origin μ + k' * g.cellSide := by
  obtain ⟨μ', k', h⟩ := hf μ k
  let a := g'.origin μ + k * g'.cellSide
  have level (x : AmbientSpace) (hx : x μ = a) : x μ' = g.origin μ' + k' * g.cellSide :=
    show x ∈ g.wall μ' k' from h ▸ (show x ∈ g'.wall μ k from hx)
  have haxis : μ' = μ := by
    by_contra hne
    have hu := level (Function.update (fun _ => a) μ' (a + 1)) (by rw [Function.update_of_ne (Ne.symm hne)])
    rw [Function.update_self] at hu; exact (ne_of_gt (lt_add_one a)) (hu.trans (level (fun _ => a) rfl).symm)
  subst μ'; exact ⟨k', level (fun _ => a) rfl⟩
theorem reflectPerm_mem_fine (μ : Fin 4) (k : ℤ) : g'.reflectPerm μ k ∈ g.reflectionGroup := by
  obtain ⟨k', h⟩ := wall_levels_of_coarse hf μ k
  have : g'.reflectPerm μ k = g.reflectPerm μ k' := by
    ext1 x; change g'.reflect μ k x = g.reflect μ k' x
    simp only [ReflectionGrid.reflect]
    rw [(show x μ - g'.origin μ - k * g'.cellSide = x μ - g.origin μ - k' * g.cellSide by linarith)]
  exact this.symm ▸ Subgroup.subset_closure ⟨(μ, k'), rfl⟩
theorem reflectionGroup_le : g'.reflectionGroup ≤ g.reflectionGroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨⟨μ, k⟩, rfl⟩; exact reflectPerm_mem_fine hf μ k
theorem inducedTorusMaps_subset : g'.inducedTorusMaps ⊆ g.inducedTorusMaps := by
  rintro r' ⟨r, hr, h⟩; exact ⟨r, reflectionGroup_le hf hr, h⟩
theorem walls_subset : g'.walls ⊆ g.walls := fun ⦃x⦄ hx => by
  simp only [ReflectionGrid.walls, mem_iUnion] at hx ⊢; obtain ⟨μ, k, hx⟩ := hx
  exact match hf μ k with | ⟨μ', k', h⟩ => ⟨μ', k', h ▸ hx⟩
end
section
open scoped Classical
variable {D : ChessboardSetup} {g g' : ReflectionGrid D} {n n' : ℤ}
theorem coarse_torusCell_unique (hn' : periodOf D = n' * g'.cellSide) (hf : ∀ (μ : Fin 4) (k : ℤ),
    ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k') {C Q₁ Q₂ : Set D.Torus} (hC : C ∈ g.torusCellSet)
    (hQ₁ : Q₁ ∈ g'.torusCellSet) (hQ₂ : Q₂ ∈ g'.torusCellSet) (h₁ : C ⊆ Q₁) (h₂ : C ⊆ Q₂) : Q₁ = Q₂ := by
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hC
  obtain ⟨_, ⟨K₁, rfl⟩, rfl⟩ := hQ₁
  obtain ⟨_, ⟨K₂, rfl⟩, rfl⟩ := hQ₂
  -- A single point away from every coarse wall determines the coarse cell.
  let x : AmbientSpace := fun μ => g.origin μ + g.cellSide * (k μ + (1/2 : ℝ))
  have hx : x ∈ g.cell k := by
    apply interior_subset; rw [mem_interior_cell_iff]
    intro μ; dsimp [x]
    constructor <;> linarith [g.cellSide_pos]
  have hwall : x ∉ g'.walls := fun h => by
    obtain ⟨μ, hμ⟩ := mem_iUnion.mp (walls_subset hf h); obtain ⟨j,hj⟩ := mem_iUnion.mp hμ
    have h : (2 : ℝ) * k μ + 1 = 2 * j := by
      apply mul_left_cancel₀ g.cellSide_pos.ne'; change x μ = g.origin μ + j * g.cellSide at hj
      dsimp [x] at hj; linarith
    have : (2 : ℤ) * k μ + 1 = 2 * j := by exact_mod_cast h
    omega
  have hI := (mem_interior_cell_iff g').1 (ReflectionPeriodicWeightsAsCellFunctions.mem_interior_cell_floor g' hwall)
  have hx' := mem_image_of_mem D.proj hx
  have eq (K : Fin 4 → ℤ) (h : D.proj x ∈ D.proj '' g'.cell K) :=
    (CellsBlocksAndSigns.proj_image_cell_eq_iff hn').2 (CellsBlocksAndSigns.shift_of_mem_image hn' hI h)
  exact (eq K₁ (h₁ hx')).symm.trans (eq K₂ (h₂ hx'))
theorem image_mem_torusCellSet (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k')
    (hG : g.TorusGroupQuotient) {Q : Set D.Torus} (p : g'.inducedTorusMaps × g.torusCellsWithin Q) :
    p.1.1 '' p.2.1 ∈ g.torusCellSet := hG.image_cell p.1.1 (inducedTorusMaps_subset hf p.1.2) _ p.2.2.1
theorem inducingElement_spec {g : ReflectionGrid D} {a : D.Torus → D.Torus}
    (ha : a ∈ g.inducedTorusMaps) : D.proj ∘ (g.inducingElement a).1 = a ∘ D.proj := by
  obtain ⟨r, hr, h⟩ := ha
  exact Classical.epsilon_spec (p := fun r : g.reflectionGroup => D.proj ∘ r.1 = a ∘ D.proj) ⟨⟨r, hr⟩, h⟩
theorem torusSign_eq_fine (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k')
    (hG : g.TorusGroupQuotient) {a : D.Torus → D.Torus} (ha : a ∈ g'.inducedTorusMaps) :
    g'.torusSign a = g.torusSign a := hG.sign_eq _ (reflectionGroup_le hf (g'.inducingElement a).2) _
    (g.inducingElement a).2 a (inducingElement_spec ha) (inducingElement_spec (inducedTorusMaps_subset hf ha))
theorem torusTransportTo_image (hG : g.TorusGroupQuotient) {C : Set D.Torus} (hC : C ∈ g.torusCellSet)
    {a : D.Torus → D.Torus} (ha : a ∈ g.inducedTorusMaps) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    g.torusTransportTo C (a '' C) F = g.torusTransport a F := g.torusTransportTo_eq_torusTransport ha rfl
    (fun s hs he => (MirrorGridsAllSides.ChessboardAllSides.image_bijOn hG hC).injOn hs ha he) F
theorem signedConj_finprod {ι : Type*} [Finite ι] (σ : ℤˣ) (f : ι → ℂ) :
    Conventions.signedConj σ (∏ᶠ i, f i) = ∏ᶠ i, Conventions.signedConj σ (f i) := by
  have := Fintype.ofFinite ι; simp only [finprod_eq_prod_of_fintype, Conventions.signedConj]
  by_cases h : σ = 1
  · simp [h]
  · simp [h, map_prod]
theorem cellsAcross_pos (g : ReflectionGrid D) : 0 < g.cellsAcross := by
  have hL := D.one_lt_factor
  exact div_pos (by rw [PeriodicLattice.torusSide]; positivity) g.cellSide_pos
theorem card_inducedTorusMaps_ne_zero (hG : g.TorusGroupQuotient) : Nat.card g.inducedTorusMaps ≠ 0 := fun h => by
  have h2 := hG.card_maps; rw [h] at h2
  have := cellsAcross_pos g
  simp only [Nat.cast_zero] at h2; exact absurd h2.symm (by positivity)
theorem finite_inducedTorusMaps (hG : g.TorusGroupQuotient) : Finite g.inducedTorusMaps :=
  Nat.finite_of_card_ne_zero (card_inducedTorusMaps_ne_zero hG)
private theorem finprod_of_injective {α β M : Type*} [CommMonoid M] (i : α → β) (hi : Function.Injective i)
    (e : β → M) (f : α → M) (h1 : ∀ a, e (i a) = f a) (h2 : ∀ b, b ∉ range i → e b = 1) : ∏ᶠ b, e b = ∏ᶠ a, f a := by
  have hsub : Function.mulSupport e ⊆ range i := fun b hb => Classical.byContradiction fun ho => hb (h2 b ho)
  refine Eq.trans ?_ ((finprod_mem_range (f := e) hi).trans (finprod_congr h1))
  rw [finprod_mem_def, Set.mulIndicator_eq_self.mpr hsub]
private theorem distinctCellBound (hBound : g.IndexedBound) (hOne : ∀ C ∈ g.torusCellSet,
    (fun _ => 1) ∈ g.torusCellObservables C ∧ g.torusChessboardNorm (fun _ => 1) = 1) : g.DistinctCellBound := by
  intro ι _ e he F hF; let A := Function.extend e F (fun _ _ => 1)
  have hA (i) : A (e i) = F i := he.extend_apply _ _ i
  have hO (C) (h : C ∉ range e) : A C = fun _ => 1 := Function.extend_apply' _ _ _ h
  have hm (C : g.torusCellSet) : A C ∈ g.torusCellObservables C.1 := by
    by_cases h : C ∈ range e
    · obtain ⟨i, rfl⟩ := h
      rw [hA]; exact hF i
    · rw [hO C h]; exact (hOne _ C.2).1
  have ha : (fun U => ∏ᶠ C, A C U) = fun U => ∏ᶠ i, F i U := funext fun U =>
    finprod_of_injective e he (fun C => A C U) (fun i => F i U)
      (fun i => by rw [hA]) (fun C h => by rw [hO C h])
  have hb := hBound (Equiv.refl _) A hm; rw [ha] at hb
  exact hb.trans_eq (finprod_of_injective e he
    (fun C => g.torusChessboardNorm (A C)) (fun i => g.torusChessboardNorm (F i)) (fun i => by rw [hA])
    (fun C h => by rw [hO C h]; exact (hOne _ C.2).2))
theorem torusChessboardNorm_nonneg (g : ReflectionGrid D) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    0 ≤ g.torusChessboardNorm F := Real.rpow_nonneg (norm_nonneg _) _
/-- The product, sum and uniform bounds all take one root per reflection orbit. -/
theorem torusChessboardNorm_le_of_prod (h : g.TorusGroupQuotient) [Fintype g.inducedTorusMaps]
    {F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ} {c : ℝ} (hc : 0 ≤ c) (hle : ‖D.periodicExpectation
    (g.torusProduct F)‖ ≤ ∏ _a : g.inducedTorusMaps, c) : g.torusChessboardNorm F ≤ c := by
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
  rw [ReflectionGrid.torusChessboardNorm, ← h.card_maps, one_div]
  exact (Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hc (card_inducedTorusMaps_ne_zero h))

theorem coarse_bound (hn' : periodOf D = n' * g'.cellSide)
    (hf : ∀ (μ : Fin 4) (k : ℤ), ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k')
    (hG : g.TorusGroupQuotient) (hG' : g'.TorusGroupQuotient) (hBound : g.DistinctCellBound)
    (hCopy : ∀ C ∈ g.torusCellSet, ∀ F ∈ g.torusCellObservables C, ∀ C' ∈ g.torusCellSet,
      g.torusChessboardNorm (g.torusTransportTo C C' F) = g.torusChessboardNorm F)
    (hMem : ∀ C ∈ g.torusCellSet, ∀ F ∈ g.torusCellObservables C, ∀ a ∈ g.inducedTorusMaps,
      g.torusTransportTo C (a '' C) F ∈ g.torusCellObservables (a '' C))
    {Q : Set D.Torus} (hQ : Q ∈ g'.torusCellSet) {ι : Type} [Finite ι]
    (e : ι → g.torusCellsWithin Q) (he : Function.Injective e)
    (F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) (hF : ∀ i, F i ∈ g.torusCellObservables (e i).1) :
    g'.torusChessboardNorm (fun U => ∏ᶠ C, F C U) ≤ ∏ᶠ C, g.torusChessboardNorm (F C) := by
  have fG' := finite_inducedTorusMaps hG'
  let C (p : g'.inducedTorusMaps × ι) : g.torusCellSet :=
    ⟨p.1.1 '' (e p.2).1, image_mem_torusCellSet hf hG (p.1, e p.2)⟩
  have hinj : Function.Injective C := by
    obtain ⟨-, -, -, -, c6', c7', -⟩ := hG'
    rintro ⟨a₁, i⟩ ⟨a₂, j⟩ h; have h' : a₁.1 '' (e i).1 = a₂.1 '' (e j).1 := congrArg Subtype.val h
    have hq₁ := c6' a₁.1 a₁.2 Q hQ; have hq₂ := c6' a₂.1 a₂.2 Q hQ
    have heq : a₁.1 '' Q = a₂.1 '' Q := coarse_torusCell_unique hn' hf (C (a₁, i)).2 hq₁ hq₂
        (image_mono (e i).2.2) (h'.le.trans (image_mono (e j).2.2))
    have ha : a₁ = a₂ := Subtype.ext ((c7' Q hQ _ hq₁).unique ⟨a₁.2, rfl⟩ ⟨a₂.2, heq.symm⟩)
    subst a₂
    exact Prod.ext rfl (he (Subtype.ext
      ((hG.bijective _ (inducedTorusMaps_subset hf a₁.2)).injective.image_injective h')))
  let Φ (p : g'.inducedTorusMaps × ι) := g.torusTransport p.1.1 (F p.2)
  have hB := hBound C hinj Φ fun p => by
    have ha := inducedTorusMaps_subset hf p.1.2
    change g.torusTransport p.1.1 (F p.2) ∈ g.torusCellObservables (p.1.1 '' (e p.2).1)
    rw [← torusTransportTo_image hG (e p.2).2.1 ha]; exact hMem _ (e p.2).2.1 _ (hF p.2) _ ha
  have hArr : g'.torusProduct (fun U => ∏ᶠ C, F C U) = fun U => ∏ᶠ p, Φ p U := funext fun U => by
    rw [finprod_curry _ (toFinite _), ReflectionGrid.torusProduct, ← finprod_set_coe_eq_finprod_mem]
    refine finprod_congr fun a => ?_; change Conventions.signedConj (g'.torusSign a.1) (∏ᶠ c, F c _) = _
    rw [signedConj_finprod, torusSign_eq_fine hf hG a.2]; rfl
  let _ := Fintype.ofFinite g'.inducedTorusMaps
  have hVal : (∏ᶠ p, g.torusChessboardNorm (Φ p)) = ∏ _a : g'.inducedTorusMaps, ∏ᶠ c, g.torusChessboardNorm (F c) := by
    rw [finprod_curry _ (toFinite _), finprod_eq_prod_of_fintype]
    have h1 (a : g'.inducedTorusMaps) (c : ι) : g.torusChessboardNorm (Φ (a, c)) = g.torusChessboardNorm (F c) := by
      have ha := inducedTorusMaps_subset hf a.2
      change g.torusChessboardNorm (g.torusTransport a.1 (F c)) = _
      rw [← torusTransportTo_image hG (e c).2.1 ha]
      exact hCopy _ (e c).2.1 _ (hF c) _ (hG.image_cell _ ha _ (e c).2.1)
    simp only [h1]
  rw [hVal, ← hArr] at hB
  have hV : 0 ≤ ∏ᶠ C, g.torusChessboardNorm (F C) := finprod_induction (p := fun x : ℝ => 0 ≤ x) zero_le_one
    (fun _ _ => mul_nonneg) fun _ => torusChessboardNorm_nonneg g _
  exact torusChessboardNorm_le_of_prod hG' hV hB
end
variable {D : ChessboardSetup} {g : ReflectionGrid D}
theorem measurable_pullbackField (r : D.Torus → D.Torus) : Measurable (D.pullbackField r) :=
  Measurable.of_eval fun _ => measurable_pi_apply _
theorem measurable_signedConj (s : ℤˣ) : Measurable (fun z => Conventions.signedConj s z) := by
  by_cases h : s = 1
  · simpa [Conventions.signedConj, h] using! (measurable_id : Measurable (id : ℂ → ℂ))
  · simpa [Conventions.signedConj, h] using Complex.continuous_conj.measurable

theorem measurable_torusTransport (r : D.Torus → D.Torus) {F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ}
    (hF : Measurable F) : Measurable (g.torusTransport r F) := by
  exact (measurable_signedConj (g.torusSign r)).comp (hF.comp (measurable_pullbackField r))
theorem norm_signedConj (s : ℤˣ) (z : ℂ) : ‖Conventions.signedConj s z‖ = ‖z‖ := by
  by_cases h : s = 1 <;> simp [Conventions.signedConj, h]
end ChessboardBoundOnReflectionGrids
theorem ChessboardBoundOnReflectionGrids.proof
    (hB : TorusReduction.Statement) (hS : TorusChessboardSeminorms.Statement) (hE : GridBasicProperties.Statement)
    (hA : ReflectionGridArithmetic.Statement) : ChessboardBoundOnReflectionGrids.Statement := by
  open ChessboardBoundOnReflectionGrids in
  intro D g hside; have hred := hB D g hside
  obtain ⟨-, hG, -⟩ := (hE D g).torus hside
  have hbd : g.DistinctCellBound := distinctCellBound hred.chessboard fun C hC =>
    ⟨(hS D g hside C hC).2.2.1, (hS D g hside C hC).2.2.2.1⟩
  refine ⟨hbd, ?_⟩; intro g' hcoarse hside' Q hQ ι _ e he F hF
  · have hwalls (μ : Fin 4) (k : ℤ) : ∃ (μ' : Fin 4) (k' : ℤ), g'.wall μ k = g.wall μ' k' :=
      match hcoarse.2 ⟨(μ, k), rfl⟩ with | ⟨p, hp⟩ => ⟨p.1, p.2, hp.symm⟩
    obtain ⟨-, hG', -⟩ := (hE D g').torus hside'
    have hb := coarse_bound (period_eq_mul_cellSide hA g' hside') hwalls hG hG' hbd (fun C hC F hF C' hC' =>
      (hred.positivity C hC F hF).2.2.1 C' hC') (fun C hC F hF a ha => (hS D g hside C hC).1 F hF a ha) hQ e he F hF
    open MirrorGridsAllSides.ChessboardAllSides in
    exact (g'.chessboardNorm_eq_torusChessboardNorm (image_bijOn hG' hQ) _).trans_le (hb.trans_eq
      (finprod_congr fun C => (g.chessboardNorm_eq_torusChessboardNorm (image_bijOn hG (e C).2.1) _).symm))
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori.TorusReflectionGroup
open Set
open InfiniteLattice (AmbientSpace)
variable {D : ChessboardSetup}
theorem image_proj_of_descends {r : AmbientSpace → AmbientSpace} {r' : D.Torus → D.Torus}
    (h : D.proj ∘ r = r' ∘ D.proj) (A : Set AmbientSpace) :
    r' '' (D.proj '' A) = D.proj '' (r '' A) := by rw [← image_comp, ← image_comp, h]
variable {g : ReflectionGrid D}
theorem card_torusCellSet (hN : 2 ≤ g.cellsPerTorusSide) (hℓ : PeriodicLattice.torusSide D.L D.m =
    (g.cellsPerTorusSide : ℝ) * g.cellSide) (hbox : g.cellsWithin (g.block 0) = g.cell '' g.blockIndices 0) :
    (Nat.card g.torusCellSet : ℝ) = (g.cellsPerTorusSide : ℝ) ^ 4 := by
  have hbij := CellsBlocksAndSigns.blockCellsRepresent hℓ (by omega) 0 hbox
  have hidx : g.blockIndices 0 = ↑(Fintype.piFinset fun _ : Fin 4 => Finset.Icc 0 (g.cellsPerTorusSide - 1)) := by
    ext k
    simp only [ReflectionGrid.blockIndices, Set.mem_ofPred_eq, Pi.zero_apply, zero_add,
      Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  rw [Nat.card_congr (hbij.equiv _).symm, hbox, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ (ReflectionGrid.cell_injective g), hidx, Set.ncard_coe_finset]
  simp [Fintype.card_piFinset]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
theorem bijective_of_descends (hI : g.DescendsToTorus)
    {f : D.Torus → D.Torus} (hf : f ∈ g.inducedTorusMaps) : Function.Bijective f := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨u, hu⟩ := hI r⁻¹ (g.reflectionGroup.inv_mem hr)
  have hf (x) : f (D.proj x) = D.proj (r x) := (congrFun h x).symm
  have hi (x) : u (D.proj x) = D.proj (r⁻¹ x) := (congrFun hu x).symm
  have hl : Function.LeftInverse u f := fun y => by
    obtain ⟨x, rfl⟩ := ChessboardBoundOnReflectionGrids.proj_surjective y
    rw [hf, hi]; simp
  have surj : Function.Surjective (f ∘ D.proj) := h ▸ (ChessboardBoundOnReflectionGrids.proj_surjective (D := D)).comp r.surjective
  exact ⟨hl.injective, surj.of_comp⟩
/-- Equal projected cells determine both the torus map and its orientation:
the two lifts differ by a period translation of positive orientation. -/
theorem descent_eq_of_image_eq (hC : g.ReflectionGroupCoordForm) {N : ℤ} (hE : Even N)
    (hℓ : PeriodicLattice.torusSide D.L D.m = (N : ℝ) * g.cellSide) {r s : Equiv.Perm AmbientSpace}
    (hr : r ∈ g.reflectionGroup) (hs : s ∈ g.reflectionGroup) {r' s' : D.Torus → D.Torus}
    (h1 : D.proj ∘ r = r' ∘ D.proj) (h2 : D.proj ∘ s = s' ∘ D.proj) {S : Set AmbientSpace} (hS : S ∈ g.cellSet)
    (he : D.proj '' (r '' S) = D.proj '' (s '' S)) : r' = s' ∧ orientationSign r = orientationSign s := by
  obtain ⟨k, hk⟩ := hC.image_cell r hr S hS
  obtain ⟨k', hk'⟩ := hC.image_cell s hs S hS; rw [← hk, ← hk'] at he
  obtain ⟨j, hj⟩ := (CellsBlocksAndSigns.proj_image_cell_eq_iff (g := g) hℓ).mp he
  obtain ⟨u, hu, hu1, huSign⟩ := CellsBlocksAndSigns.exists_translate_mem hC hℓ hE j
  have hur : (u * r : Equiv.Perm AmbientSpace) '' S = s '' S := by
    rw [Equiv.Perm.coe_mul, image_comp, ← hk, hu1, CellsBlocksAndSigns.image_translate_cell hℓ, ← hj, hk']
  have hS' : s '' S ∈ g.cellSet := hC.image_cell s hs S hS
  have hus : u * r = s := by
    exact congrArg Subtype.val ((hC.unique_map S hS (s '' S) hS').unique
      (y₁ := ⟨u * r, g.reflectionGroup.mul_mem hu hr⟩) (y₂ := ⟨s, hs⟩) hur rfl :)
  refine ⟨(ChessboardBoundOnReflectionGrids.proj_surjective (D := D)).injective_comp_right ?_, ?_⟩
  · change r' ∘ D.proj = s' ∘ D.proj; rw [← h1, ← h2, ← hus]; funext x; symm
    change D.proj (u (r x)) = D.proj (r x)
    exact hu1.symm ▸ TestFunctions.torusProj_add_latticeTranslate _ (r x) j
  · rw [← hus, hC.sign_mul u hu r hr, huSign, one_mul]
theorem image_mem_torusCellSet (hC : g.ReflectionGroupCoordForm) {r' : D.Torus → D.Torus}
    (hr' : r' ∈ g.inducedTorusMaps) {C : Set D.Torus} (hc : C ∈ g.torusCellSet) : r' '' C ∈ g.torusCellSet := by
  obtain ⟨r, hr, h⟩ := hr'
  obtain ⟨S, hS, rfl⟩ := hc; exact ⟨r '' S, hC.image_cell r hr S hS, (image_proj_of_descends h S).symm⟩
theorem existsUnique_map_torusCellSet (hC : g.ReflectionGroupCoordForm) (hI : g.DescendsToTorus)
    {N : ℤ} (hE : Even N) (hℓ : PeriodicLattice.torusSide D.L D.m = (N : ℝ) * g.cellSide) {C C' : Set D.Torus}
    (hc : C ∈ g.torusCellSet) (hc' : C' ∈ g.torusCellSet) : ∃! r', r' ∈ g.inducedTorusMaps ∧ r' '' C = C' := by
  obtain ⟨S, hS, rfl⟩ := hc
  obtain ⟨S', hS', rfl⟩ := hc'
  obtain ⟨r, hr, -⟩ := hC.unique_map S hS S' hS'
  obtain ⟨r', hdesc⟩ := hI r.1 r.2
  refine ⟨r', ⟨⟨r.1, r.2, hdesc⟩, (image_proj_of_descends hdesc S).trans (congrArg _ hr)⟩, ?_⟩
  · rintro s' ⟨⟨s, hs, h⟩, he⟩; have he' : s' '' (D.proj '' S) = D.proj '' S' := he
    refine (descent_eq_of_image_eq hC hE hℓ hs r.2 h hdesc hS ?_).1; rw [← image_proj_of_descends h, he', hr]
theorem card_inducedTorusMaps (hC : g.ReflectionGroupCoordForm) (hI : g.DescendsToTorus)
    {N : ℤ} (hE : Even N) (hℓ : PeriodicLattice.torusSide D.L D.m = (N : ℝ) * g.cellSide) :
    Nat.card g.inducedTorusMaps = Nat.card g.torusCellSet := by
  have h0 : D.proj '' g.cell 0 ∈ g.torusCellSet := ⟨_, ⟨0, rfl⟩, rfl⟩
  have hbij := CellsBlocksAndSigns.bijOn_torusCellImage g h0 (fun _ hr _ hc => image_mem_torusCellSet hC hr hc)
    (fun _ hc _ hc' => existsUnique_map_torusCellSet hC hI hE hℓ hc hc')
  exact Nat.card_congr (hbij.equiv _)
theorem holds (hA : ReflectionGridArithmetic.Statement)
    (hC : ReflectionGroupCoordinates.Statement) (hI : TorusInducedSymmetries.Statement)
    (hL : LiftingRules.Statement) : Statement := fun D g hside => by
  obtain ⟨hN, hE, hN2, -⟩ := ((hA D).2 g hside).1
  have hℓ := ChessboardBoundOnReflectionGrids.period_eq_mul_cellSide hA g hside
  have C := hC D g; have I := hI D g hside
  have hcells := card_torusCellSet hN2 hℓ (((hA D).2 g hside).2 0)
  refine ⟨fun _ hf => bijective_of_descends I hf, ?_, ?_, ?_, ?_, ?_, by rw [hcells, hN]⟩
  · rw [card_inducedTorusMaps C I hE hℓ, hcells, hN]
  · rintro f ⟨r, hr, h⟩ U hU; exact ((hL D).2 (g.toLatticeSym ⟨r, hr⟩) f h U hU).2
  · refine @fun r hr s hs f h1 h2 => (descent_eq_of_image_eq C hE hℓ hr hs h1 h2 (S := g.cell 0) ⟨0, rfl⟩ ?_).2
    rw [← image_proj_of_descends h1, ← image_proj_of_descends h2]
  · exact @fun r' hr' c hc => image_mem_torusCellSet C hr' hc
  · exact @fun c hc c' hc' => existsUnique_map_torusCellSet C I hE hℓ hc hc'
end YangMills.Construction.ChessboardTori.TorusReflectionGroup
