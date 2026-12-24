import YangMills.Gibbs.Chessboard.ChessboardEstimate
namespace YangMills.Construction.ChessboardTori.FamilyChessboardBound
theorem re_eq_norm_of_im_eq_zero (z : ℂ) (him : z.im = 0) (hre : 0 ≤ z.re) : z.re = ‖z‖ :=
  Complex.re_eq_norm.mpr ⟨hre, him.symm⟩
theorem prod_piFinset_four (s : Fin 4 → Finset ℤ) (f : (Fin 4 → ℤ) → ℝ) :
    ∏ j ∈ Fintype.piFinset s, f j = ∏ a ∈ s 0, ∏ b ∈ s 1, ∏ c ∈ s 2, ∏ d ∈ s 3, f ![a, b, c, d] := by
  simp only [← Finset.prod_product']
  let e : (Fin 4 → ℤ) ≃ ℤ × ℤ × ℤ × ℤ :=
    { toFun := fun j => (j 0, j 1, j 2, j 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun j => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  refine Finset.prod_equiv e (fun j => ?_) (fun j _ => congrArg f (e.left_inv j).symm)
  simp [e, Fintype.mem_piFinset, Fin.forall_fin_succ]; rfl
theorem update_mem_piFinset {s : Fin 4 → Finset ℤ} {k : Fin 4 → ℤ}
    (hk : k ∈ Fintype.piFinset s) {μ : Fin 4} {j : ℤ} (hj : j ∈ s μ) : Function.update k μ j ∈ Fintype.piFinset s := by
  rw [Fintype.mem_piFinset, Function.forall_update_iff k (fun i x => x ∈ s i)]
  exact ⟨hj, fun i _ => Fintype.mem_piFinset.mp hk i⟩
private theorem fourAxisProduct {A : Type*} (P : A → Prop) (s : Fin 4 → Finset ℤ) (q : Fin 4 → ℝ) (V : A → ℝ)
    (R : Fin 4 → ℤ → A → A) (hV : ∀ G, 0 ≤ V G) (hq : ∀ i, 0 ≤ q i) (hP : ∀ i j G, j ∈ s i → P G → P (R i j G))
    (hstep : ∀ G, P G → ∀ i, V G ≤ ∏ j ∈ s i, V (R i j G) ^ q i) {F : A} (hF : P F) : V F ≤
    ∏ j ∈ Fintype.piFinset s, V (R 3 (j 3) (R 2 (j 2) (R 1 (j 1) (R 0 (j 0) F)))) ^ (q 0 * q 1 * q 2 * q 3) := by
  rw [prod_piFinset_four]
  have step {G : A} (hG : P G) (i : Fin 4) {r : ℝ} (hr : 0 ≤ r) : V G ^ r ≤ ∏ j ∈ s i, V (R i j G) ^ (q i * r) :=
    (Real.rpow_le_rpow (hV G) (hstep _ hG i) hr).trans_eq (by
      rw [← Real.finsetProd_rpow (s i) _ (fun j _ => Real.rpow_nonneg (hV (R i j G)) (q i)) r]
      exact Finset.prod_congr rfl fun j _ => (Real.rpow_mul (hV _) (q i) r).symm)
  have pos (G : A) (r : ℝ) : 0 ≤ V G ^ r := Real.rpow_nonneg (hV G) r
  have h₀ := hq 0; have h₁ := mul_nonneg (hq 1) h₀
  have h₂ := mul_nonneg (hq 2) h₁
  rw [show q 0 * q 1 * q 2 * q 3 = q 3 * (q 2 * (q 1 * q 0)) by ring]
  refine (hstep F hF 0).trans (Finset.prod_le_prod₀ (fun _ _ => pos _ _) fun a ha => ?_)
  have pa := hP 0 a F ha hF
  refine (step pa 1 h₀).trans (Finset.prod_le_prod₀ (fun _ _ => pos _ _) fun b hb => ?_)
  have pb := hP 1 b _ hb pa
  exact (step pb 2 h₁).trans (Finset.prod_le_prod₀ (fun _ _ => pos _ _) fun c hc => step (hP 2 c _ hc pb) 3 h₂)
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem transportTo_mem (hg : GridBasicProperties.Statement) (x y : Fin 4 → ℤ)
    {G : D.GaugeField → ℂ} (hG : G ∈ ReflectionGrid.cellObservables (D := D) (g.cell x)) :
    g.transportTo (g.cell x) (g.cell y) G ∈ ReflectionGrid.cellObservables (D := D) (g.cell y) := by
  exact ((hg D g).transport _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨y, rfl⟩ G hG).1
theorem transportTo_transportTo (hg : GridBasicProperties.Statement) (x y z : Fin 4 → ℤ)
    {G : D.GaugeField → ℂ} (hG : G ∈ ReflectionGrid.cellObservables (D := D) (g.cell x)) :
    g.transportTo (g.cell y) (g.cell z) (g.transportTo (g.cell x) (g.cell y) G) =
      g.transportTo (g.cell x) (g.cell z) G := ((hg D g).transport _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ G hG).2.2.1
theorem ofOneAxis (s : Fin 4 → Finset ℤ) (r : Fin 4 → ℝ)
    (E : ((Fin 4 → ℤ) → D.GaugeField → ℂ) → ℂ) (hgrid : GridBasicProperties.Statement) (hr : ∀ i, 0 ≤ r i)
    (hstep : ∀ F, (∀ j ∈ Fintype.piFinset s, F j ∈ ReflectionGrid.cellObservables (D := D) (g.cell j)) →
      ∀ i : Fin 4, (∀ j ∈ s i, (E (g.reflectFamily i j F)).im = 0 ∧ 0 ≤ (E (g.reflectFamily i j F)).re) ∧
      ‖E F‖ ≤ ∏ j ∈ s i, (E (g.reflectFamily i j F)).re ^ r i)
    {F : (Fin 4 → ℤ) → D.GaugeField → ℂ}
    (hF : ∀ j ∈ Fintype.piFinset s, F j ∈ ReflectionGrid.cellObservables (D := D) (g.cell j))
    (real : ∀ j ∈ Fintype.piFinset s,
      (E (g.transportedFamily j (F j))).im = 0 ∧ 0 ≤ (E (g.transportedFamily j (F j))).re) :
    ‖E F‖ ≤ ∏ j ∈ Fintype.piFinset s, (E (g.transportedFamily j (F j))).re ^ (r 0 * r 1 * r 2 * r 3) := by
  let good := fun G : (Fin 4 → ℤ) → D.GaugeField → ℂ =>
    ∀ k ∈ Fintype.piFinset s, G k ∈ ReflectionGrid.cellObservables (D := D) (g.cell k)
  have close (i j G) (hj : j ∈ s i) (hG : good G) : good (g.reflectFamily i j G) :=
    fun k hk => transportTo_mem g hgrid _ _ (hG _ (update_mem_piFinset hk hj))
  let layer := fun (j : Fin 4 → ℤ) => g.reflectFamily 2 (j 2) (g.reflectFamily 1 (j 1) (g.reflectFamily 0 (j 0) F))
  have copies (j) (hj : j ∈ Fintype.piFinset s) :
      E (g.reflectFamily 3 (j 3) (layer j)) = E (g.transportedFamily j (F j)) := by
    refine congrArg E (funext fun k => ?_)
    have hu : Function.update (Function.update (Function.update (Function.update k 3 (j 3)) 2 (j 2))
        1 (j 1)) 0 (j 0) = j := funext fun i => by
      fin_cases i <;> simp [Function.update]
    simp only [layer, ReflectionGrid.reflectFamily, ReflectionGrid.transportedFamily]
    rw [hu, transportTo_transportTo g hgrid _ _ _ (hF j hj), transportTo_transportTo g hgrid _ _ _ (hF j hj),
      transportTo_transportTo g hgrid _ _ _ (hF j hj)]
  refine (fourAxisProduct good s r (fun G => ‖E G‖) g.reflectFamily
    (fun _ => norm_nonneg _) hr close (fun G hG i => ?_) hF).trans (le_of_eq ?_)
  · obtain ⟨hreal, hle⟩ := hstep G hG i
    exact hle.trans (le_of_eq (Finset.prod_congr rfl fun j hj => by
      rw [re_eq_norm_of_im_eq_zero _ (hreal j hj).1 (hreal j hj).2]))
  · refine Finset.prod_congr rfl fun j hj => ?_; change ‖E (g.reflectFamily 3 (j 3) (layer j))‖ ^ _ = _
    rw [copies j hj, re_eq_norm_of_im_eq_zero _ (real j hj).1 (real j hj).2]
end YangMills.Construction.ChessboardTori.FamilyChessboardBound

namespace YangMills.Construction.ChessboardTori
def ReflectionGroupCoordinates.Statement : Prop :=
  ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.ReflectionGroupCoordForm

def TorusReflectionGroup.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → g.TorusGroupQuotient

def CellFunctionCopies.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.TransportRules

def TorusInducedSymmetries.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → g.DescendsToTorus

theorem GridBasicProperties.proof (h1 : ReflectionGroupCoordinates.Statement) (h2 : CellFunctionCopies.Statement)
    (h4 : TorusInducedSymmetries.Statement) (h5 : TorusReflectionGroup.Statement) (h6 : ProjOnGridCells.Statement) :
    GridBasicProperties.Statement := fun D g => ⟨h1 D g, h2 D g, fun h => ⟨h4 D g h, h5 D g h, h6 D g h⟩⟩
end YangMills.Construction.ChessboardTori
