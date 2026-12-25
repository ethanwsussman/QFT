import Solution.Polymers.Contours.CutOnTheQuaternionsProof  import Solution.Polymers.Contours.LabelDataOfAStep  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.RenormalizationStepParameters  open BlockAverages LumpContours ColdStepAtMirrorFrames TorusLumps ColdChain
def CoercivityBound (cK a : ℝ) (L : ℕ) : Prop := ∀ (F : BlockFrame), F.blockSide = L → IsAdmissibleAmbient F → ∀ (j : ℕ), j ≤ F.top → (∀ (p : F.Site j × Fin 4 × Fin 4) (U : F.FieldChain), p.2.1 < p.2.2 → cK * min (plaquetteDefect (U j) p ^ 2) ((L : ℝ) ^ (-4 : ℤ)) ≤ cutChainEnergy a j (plaquetteCorners p) U) ∧ ∀ (X : Finset (F.Site j)) (V : F.GaugeField j), cK * ∑ p ∈ cutPlaquettes X, min (plaquetteDefect V p ^ 2) ((L : ℝ) ^ (-4 : ℤ)) ≤ cutEffectiveAction a j X V
def boxRadius (x : ℝ) : ℕ := clusterRange x / 2 ^ 11
structure ChainParameters where
  coupling : ℝ
  coercivity : ℝ
  κ : ℝ
  δ₁ : ℝ
  baseDepth : ℕ
  side : ℕ
  [side_ne : NeZero side]
  grid : LumpGrid side
  lam : ℝ
  ρA : ℝ
  σA : ℝ
  cg : ℝ
  N : ℕ → ℝ
  δc : ℝ
attribute [instance] ChainParameters.side_ne
structure ParameterAssignment extends ChainParameters where
  rt : ℝ
  η₃ : ℝ
  Ct : ℝ
  threshold : ℝ
  cutoff : ℝ → ℝ
  Cs : ℝ
  cE : ℝ
  n₀ : ℕ
  CE : ℝ
  yC : ℝ
  derivBound : ℝ
namespace ParameterAssignment  variable (T : ParameterAssignment)
def ballRadius : ℝ := T.threshold / 64
def n₁ : ℝ := (T.side : ℝ) ^ (1 / 640 : ℝ)
def κ₁ : ℝ := min (T.κ / 16) (T.cE / (4 * T.threshold ^ 2))
def gasRate : ℝ := 2⁻¹ ^ 8 * min T.cE (min (T.κ * T.threshold ^ 2) (T.κ₁ * T.threshold ^ 2))
def B : ℝ := expansionConstant T.Cs (maxOfFirstFour T.N) T.rt T.n₁
def E : ℝ := 4 * T.B
def E₃ : ℝ := T.E / T.η₃
def stepParameters (y : ℝ) : StepParameters := @TorusLumps.StepParameters.mk T.coupling T.side T.side_ne T.grid T.baseDepth T.threshold
    T.κ T.κ₁ T.rt T.n₁ T.E T.E₃ T.derivBound T.n₀ y T.B
def floorMin : ℝ := max T.yC ((2 : ℝ) ^ 1600)
def weight (n : ℕ) : ℝ := (T.stepParameters 0).weight n
structure Admissible : Prop where
  a_ge : 1 ≤ T.coupling
  cK_pos : 0 < T.coercivity
  cK_le : T.coercivity ≤ 1 / 2
  coercive : CoercivityBound T.coercivity T.coupling T.side
  κ_pos : 0 < T.κ
  δ₁_pos : 0 < T.δ₁
  L_odd : Odd T.side
  L_ge : 2 ^ 40 ≤ T.side
  L_gt : 11 * 2 ^ 12 * T.baseDepth < T.side
  chain : ColdChainConstants T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N
  δc_pos : 0 < T.δc
  δc_le : T.δc ≤ T.δ₁ / 2 ^ 6
  rt_pos : 0 < T.rt
  rt_le : T.rt ≤ T.δc / 2 ^ 14
  η₃_pos : 0 < T.η₃
  η₃_le : T.η₃ ≤ 1
  Ct_pos : 0 < T.Ct
  σ_pos : 0 < T.threshold
  σ_one : T.threshold ≤ 1
  σ_L : 2 ^ 10 * (T.side : ℝ) * (T.N 0 + 1) * T.threshold ≤ 1
  σ_le : 2 * T.threshold ≤ T.σA
  ρ_le : 2 * T.N 0 * T.threshold + 2 * T.ballRadius ≤ T.ρA
  cold_le : 9 / 8 * T.threshold + 4 * (2 * T.N 0 * T.threshold + 2 * T.ballRadius) ≤ T.σA
  cE_pos : 0 < T.cE
  cut : IsCutoff T.ballRadius T.cutoff
  Cs_pos : 0 < T.Cs
  B_ge : 1 ≤ T.B
  n₀_ge : 4096 ≤ T.n₀
  CE_pos : 0 < T.CE
  yC_ge : 1 ≤ T.yC
  Cder_ge : 2 ^ 6 * (T.coupling + 1) ≤ T.derivBound
  fits : ∀ y : ℝ, T.floorMin ≤ y → (T.stepParameters y).Admissible
theorem Admissible.κ₁_pos {T : ParameterAssignment} (h : T.Admissible) : 0 < T.κ₁ := (h.fits _ le_rfl).κ₁_pos
theorem Admissible.gasRate_pos {T : ParameterAssignment} (h : T.Admissible) : 0 < T.gasRate := mul_pos (by norm_num) (lt_min h.cE_pos (lt_min (mul_pos h.κ_pos (pow_pos h.σ_pos _)) (mul_pos h.κ₁_pos (pow_pos h.σ_pos _))))
theorem Admissible.ballRadius_pos {T : ParameterAssignment} (h : T.Admissible) : 0 < T.ballRadius := div_pos h.σ_pos (by norm_num)
structure FloorConditions (C c x : ℝ) : Prop where
  radius_ge : 16 ≤ boxRadius x ∧ C ≤ boxRadius x
  cold_tail : C * Real.exp (-(T.δc / 4 * boxRadius x)) ≤ 2⁻¹ ^ 10 * T.threshold
  range_ge : C ≤ clusterRange x
  polynomial_tail : C * x ^ C * Real.exp (-(c * clusterRange x)) ≤ 1
  log_powers : C * (clusterRange x : ℝ) ^ 8 * Real.log x ≤ x ^ (1 / 10 : ℝ) ∧ C * (clusterRange x : ℝ) ^ 12 * Real.log x ≤ x ^ (1 / 6 : ℝ) ∧ x ^ (1 / 6 : ℝ) ≤ T.gasRate * x
  stable_nearby : 200 * T.B ≤ x ∧ ∀ x' : ℝ, |x' - x| ≤ 2 * T.B → x ≤ 1.01 * x' ∧ x' ≤ 1.01 * x ∧ clusterRange x ≤ clusterRange x' + 1 ∧ clusterRange x' ≤ clusterRange x + 1
  error_sum : C * x ^ (-(1 / 2 : ℝ)) + (C * x * Real.exp (-(T.δc / 8 * boxRadius x)) + Real.exp (-(T.gasRate * x / 2))) * C + x ^ C * Real.exp (-(c * clusterRange x)) ≤ min 1 (T.E / 64)
  gas_powers : 16 * T.rt * boxRadius x + 16 * T.rt ≤ x ^ (1 / 90 : ℝ) ∧ x ^ (1 / 90 : ℝ) ≤ T.gasRate * x ∧ ∀ n : ℕ, x ^ C * (1 + (n : ℝ) / T.n₁) ^ 16000 * Real.exp (-(1 / 4 * (T.gasRate * x + T.rt * n / 2 ^ 8))) ≤ 1
  chain_tail : ∀ m : ℕ, (clusterRange x : ℝ) - 1 ≤ 64 * m → 4 * Real.exp (-(15 / 16 * T.rt * m / 2 ^ 5)) + 3 * Real.exp (-(T.gasRate * x) - T.rt * m / 2 ^ 8) + 2 * x * T.N 0 * Real.exp (-(T.δ₁ * m / 2)) ≤ Real.exp (-(T.rt / 2 ^ 12 * m))
end ParameterAssignment  end YangMills.Construction.RenormalizationStepParameters  namespace YangMills.Construction  open RenormalizationStepParameters (ChainParameters ParameterAssignment)
abbrev AtSmallStepRate (P : ParameterAssignment → Prop) : Prop := ∃ r : ChainParameters → ℝ, (∀ c, 0 < r c) ∧ ∀ T : ParameterAssignment, T.Admissible → T.rt ≤ r T.toChainParameters → P T
theorem AtSmallStepRate.and {P Q : ParameterAssignment → Prop} (hp : AtSmallStepRate P) (hq : AtSmallStepRate Q) : AtSmallStepRate fun T => P T ∧ Q T := by obtain ⟨⟨r, hr, hP⟩, ⟨s, hs, hQ⟩⟩ := hp, hq; exact ⟨fun c => min (r c) (s c), fun c => lt_min (hr c) (hs c), fun T hT h => ⟨hP T hT (h.trans (min_le_left _ _)), hQ T hT (h.trans (min_le_right _ _))⟩⟩
theorem AtSmallStepRate.mono {P Q : ParameterAssignment → Prop} (hp : AtSmallStepRate P) (h : ∀ T : ParameterAssignment, T.Admissible → P T → Q T) : AtSmallStepRate Q := by obtain ⟨r, hr, hP⟩ := hp; exact ⟨r, hr, fun T hT ht => h T hT (hP T hT ht)⟩
end YangMills.Construction  end  namespace YangMills.Construction  open RenormalizationStepParameters
structure StepSettings.StepSetup.OnParameters (R : StepSettings.StepSetup) (T : ParameterAssignment) (y : ℝ) : Prop where
  params_eq : R.params = T.stepParameters y
  anchorRadius_eq : R.anchorRadius = T.ρA
  barrierFn_eq : R.barrierFn = T.cutoff
  le_coupling : y ≤ R.coupling
  isStep : R.IsStep
end YangMills.Construction  namespace YangMills.Construction.ShareFamilies  open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters YangMills.Construction.StepCosts
noncomputable def levelShareFamily (a : ℝ) (L t : ℕ) : LocalDensity := fun n y V => if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    levelShare a L t Finset.univ y V
def LevelSharesFormCurvatureFamily : Prop := ∀ T : ParameterAssignment, T.Admissible → ∀ y : ℝ, T.floorMin ≤ y → ∀ t : ℕ, IsCurvatureFamily (T.stepParameters y) (weightGrowthSup T.rt T.n₁ * maxOfFirstFour T.N) (levelShareFamily T.coupling T.side (t + 1)) ∧ SumInvariantUnderIsometries (T.stepParameters y) (levelShareFamily T.coupling T.side (t + 1)) ∧ ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold T.threshold V → ∑ z, centered (levelShareFamily T.coupling T.side (t + 1)) n z V = actionAtLevel T.coupling T.side (t + 1) Finset.univ V
end YangMills.Construction.ShareFamilies  section  open scoped Quaternion Classical  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.LumpContours  open BlockAverages
theorem mem_cutPlaquettes {j : ℕ} {X : Finset (F.Site j)} {p : F.Site j × Fin 4 × Fin 4} : p ∈ cutPlaquettes X ↔ p.1 ∈ X ∧ p.2.1 < p.2.2 ∧ plaquetteCorners p ⊆ X := by simp [cutPlaquettes]
theorem mem_cutBonds {j : ℕ} {X : Finset (F.Site j)} {c : F.Site j × Fin 4} : c ∈ cutBonds X ↔ c.1 ∈ X ∧ c.1 + unitStep j c.2 ∈ X := by simp [cutBonds]
structure PeriodicLineGrid (p : ℕ) where
  left : ℤ → ℤ
  right : ℤ → ℤ
  left_le : ∀ c, left c ≤ c
  le_right : ∀ c, c ≤ right c
  interval_eq : ∀ c c', left c ≤ c' → c' ≤ right c → left c' = left c ∧ right c' = right c
  interval_length : ∀ c, 2 ^ 14 ≤ right c - left c + 1 ∧ right c - left c + 1 < 2 ^ 15
  periodic : ∀ c, left (c + p) = left c + p ∧ right (c + p) = right c + p
noncomputable def gridBox (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (c : Fin 4 → ℤ) : Finset F.Cell := boxSites F.top (fun i => (G i).left (c i)) (fun i => (G i).right (c i))
def ComplementOfThickenedLumpsRegular : Prop := (∀ (F : BlockFrame) (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (H : Finset (Finset F.Cell)), (∀ i, 0 < F.extent i) → (∀ l ∈ H, ∃ c, l = gridBox G c) → IsOrthantRegular (HoleBounds.cellsOffLumps F H) 2047) ∧ ∀ (L : ℕ) (g : LumpGrid L) (F : BlockFrame) (H : Finset (Finset F.Cell)), Odd L → (∀ i, 0 < F.extent i) → (∀ i, L ∣ F.extent i) → (∀ l ∈ H, IsLump g l) → IsOrthantRegular (HoleBounds.cellsOffLumps F H) 2047
end YangMills.Construction.LumpContours  noncomputable section  namespace YangMills.Construction.FrameTransfer  open BlockAverages TorusFields
def transferSet (F' : BlockFrame) (j' : ℕ) {j : ℕ} (X : Finset (F.Site j)) : Finset (F'.Site j') := X.image (transferSite F' j')
def transferLumps (F' : BlockFrame) (j' : ℕ) {j : ℕ} (H : Finset (Finset (F.Site j))) : Finset (Finset (F'.Site j')) := H.image (transferSet F' j')
def transferBases (F' : BlockFrame) (b : F.Cell → F.Site F.depth) : F'.Cell → F'.Site F'.depth := fun y => transferSite F' F'.depth (b (transferSite F F.top y))
def sitesOfTorus (F : BlockFrame) (j : ℕ) {m : ℕ} (X : Finset (TorusSite m)) : Finset (F.Site j) := X.image fun x => siteOfCoords j fun i => ((x i).cast : ℤ)
end YangMills.Construction.FrameTransfer  end  namespace YangMills.Construction.LumpContours  open BlockAverages TorusFields FrameTransfer
def ActionAtLevelIsCutAction : Prop := ∀ (a : ℝ), 0 ≤ a → ∀ (L : ℕ) [NeZero L], Odd L → ∀ (n : ℕ) [NeZero n] (F : BlockFrame), F.blockSide = L → (∀ i, F.extent i = n) → (∀ (S : Finset (TorusSite n)) (V : TorusField n), cutEffectiveAction a F.top (cellsOfSites F S) (readAtLevel F F.top V) = actionAtLevel a L F.top S V) ∧ ∀ (X : Finset (TorusSite (n * L))) (W : TorusField (n * L)), cutEffectiveAction a F.depth (sitesOfTorus F F.depth X) (readAtLevel F F.depth W) = actionAtLevel a L F.depth X W
def WholeCellCostEqualsMinimalAction : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell), Odd F.blockSide → 0 ≤ a → (∀ j, j ≤ F.top → cutBelow j S = sitesOfCells S j) ∧ (∀ j, j ≤ F.top → ∀ V : F.GaugeField j, cutEffectiveAction a j (cutBelow j S) V = minimalAction a S j V) ∧ ∀ (W : F.GaugeField F.depth) (V : F.GaugeField F.top), plainBlockEnergy a S W V = blockEnergy a S F.depth W V
noncomputable section  end
def ChainCoercivity : Prop := ∃ cK : ℝ, 0 < cK ∧ cK ≤ 1 / 2 ∧ ∃ L₀ : ℕ, ∀ (a : ℝ) (L : ℕ), 1 ≤ a → Odd L → L₀ ≤ L → RenormalizationStepParameters.CoercivityBound cK a L
end YangMills.Construction.LumpContours  noncomputable section  namespace YangMills.Construction.HoleSavings  open BlockAverages LumpContours HoleBounds
structure HoleData (F : BlockFrame) {L : ℕ} (g : LumpGrid L) (a s θ : ℝ) (J₀ : ℕ) where
  cells : Finset F.Cell
  topField : F.GaugeField F.top
  fineField : F.GaugeField F.depth
  base : F.Cell → F.Site F.depth
  chain : F.FieldChain
  chain_top : chain F.depth = fineField
  chain_minimal : cutChainEnergy a F.depth
      (cutBelow F.depth cells \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth cells) fineField)) chain =
    cutEffectiveAction a F.depth
      (cutBelow F.depth cells \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth cells) fineField)) fineField
  wall_free : HasLumpWall cells (hotLumps g s (cutBelow F.depth cells) fineField)
  isBaseChoice : IsBaseChoice J₀ (hotLumps g s (cutBelow F.depth cells) fineField) base
end YangMills.Construction.HoleSavings  end  noncomputable section  namespace YangMills.Construction.HoleBounds  open BlockAverages LumpContours  end YangMills.Construction.HoleBounds  namespace YangMills.Construction.HoleOnTori  open BlockAverages LumpContours HoleBounds TorusFields TorusLumps  variable {n : ℕ}
def IsTopLump (ℓ : StepParameters) (l : Finset (TorusSite n)) : Prop := open Classical in
    ∃ x : (stepBlockFrame ℓ.side (n / ℓ.side)).Site 0, l = (lumpOf ℓ.grid x).image (toTorusSite n)
def stepLumpSites (ℓ : StepParameters) (h : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))) : Finset (TorusSite (n * ℓ.side)) := open Classical in h.biUnion fun l => l.image (toTorusSite (n * ℓ.side))
def bondsWithin [NeZero n] (X : Finset (TorusSite n)) : Finset (TorusBond n) := Finset.univ.filter fun c => c.1 ∈ X ∧ c.1 + TorusFields.unitStep n c.2 ∈ X
def awayFromLumps [NeZero n] (H : Finset (Finset (TorusSite n))) : Finset (TorusSite n) := Finset.univ \ thickening lumpRange (H.biUnion id)
