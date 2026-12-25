import Solution.Gibbs.Chessboard.PeriodGroupsAndTheirLattices  import Solution.Polymers.Observables.ExpansionOfTheResponse  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Polymers.Contours.AMoveReadAtZero  set_option autoImplicit false
open scoped Classical  noncomputable section  open MeasureTheory Set  namespace YangMills.Construction.SmallTorusCopies  namespace CubicPeriodFields
structure PeriodFit (L : ℕ) (κ : ℤ) (ℓ : Fin 4 → ℝ) (m : ℕ) : Prop where
  period : ∀ μ, (m : ℝ) * PeriodicLattice.meshSize L κ = ℓ μ
  mesh_ne_zero : PeriodicLattice.meshSize L κ ≠ 0
  three_le : 3 ≤ m
variable {L : ℕ} {κ : ℤ} {ℓ : Fin 4 → ℝ} {m : ℕ}
/-- Taking a residue before projecting gives the same point on the circle. Use this at the mesh for sites and at half the mesh for face centres. -/ private theorem project_residue {n : ℕ} [NeZero n] {S a : ℝ} (ha : a ≠ 0) (hS : S = (n : ℝ) * a) (v : ZMod n) (k : ℤ) (hk : v = (k : ZMod n)) : (((v.val : ℝ) * a : ℝ) : AddCircle S) = (((k : ℝ) * a : ℝ) : AddCircle S) := by simpa only [Int.cast_natCast] using (TorusMetric.gridCast_eq_iff_zmod ha hS (v.val : ℤ) k).mpr (by simp [hk])
variable [NeZero m]
def siteMap (h : PeriodFit L κ ℓ m) : TorusFields.TorusSite m ≃ BoxTorus.GridPoint L κ ℓ := Equiv.ofBijective (fun x => ⟨BoxTorus.projection ℓ fun i => ((x i).val : ℝ) * PeriodicLattice.meshSize L κ, fun i => ((x i).val : ℤ), by simp⟩)
    ⟨by
      intro x y e; funext i; have eq := congrFun (congrArg Subtype.val e) i
      have e' := (TorusMetric.gridCast_eq_iff_zmod h.mesh_ne_zero (h.period i).symm ((x i).val : ℤ) ((y i).val : ℤ)).mp (by rw [Int.cast_natCast, Int.cast_natCast]; exact eq)
      simpa using e', by
      rintro ⟨_, n, rfl⟩
      exact ⟨fun i => (n i : ZMod m), Subtype.ext (funext fun i => project_residue h.mesh_ne_zero (h.period i).symm _ (n i) rfl)⟩⟩
theorem siteMap_step (h : PeriodFit L κ ℓ m) (x : TorusFields.TorusSite m) (μ : Fin 4) : siteMap h (x + TorusFields.unitStep m μ) = siteMap h x + BoxTorus.gridStep L κ ℓ μ := by exact Subtype.ext (funext fun i => (project_residue h.mesh_ne_zero (h.period i).symm ((x + TorusFields.unitStep m μ) i) ((x i).val + if i = μ then 1 else 0) (by simp [TorusFields.unitStep, Pi.single_apply])).trans (by let a := PeriodicLattice.meshSize L κ; change _ = ((((x i).val : ℝ) * a : ℝ) : AddCircle (ℓ i)) + ((a * BoxTorus.basisVector μ i : ℝ) : AddCircle (ℓ i)); rw [← AddCircle.coe_add]; congr 1; simp [a, BoxTorus.basisVector, Pi.single_apply, add_mul, mul_comm]))
theorem edgeFrom_isForward (x : BoxTorus.GridPoint L κ ℓ) (μ : Fin 4) : (BoxTorus.edgeFrom x μ).IsForward := ⟨μ, Or.inl rfl, by simp [BoxTorus.edgeFrom, BoxTorus.translate, BoxTorus.gridStep]⟩
/-- Product Haar only needs distinct edges to have distinct images. -/
def forwardEdge (h : PeriodFit L κ ℓ m) : TorusFields.TorusSite m × Fin 4 ↪ BoxTorus.ForwardEdge L κ ℓ where
  toFun p := ⟨BoxTorus.edgeFrom (siteMap h p.1) p.2, edgeFrom_isForward _ _⟩
  inj' := by rintro ⟨x, μ⟩ ⟨y, ν⟩ e; have e1 : BoxTorus.edgeFrom (siteMap h x) μ = BoxTorus.edgeFrom (siteMap h y) ν := congrArg Subtype.val e; obtain rfl := (siteMap h).injective (congrArg BoxTorus.DirectedEdge.source e1); have eh : siteMap h x + BoxTorus.gridStep L κ ℓ μ = siteMap h x + BoxTorus.gridStep L κ ℓ ν := congrArg BoxTorus.DirectedEdge.target e1; rw [← siteMap_step, ← siteMap_step] at eh; have hstep := add_left_cancel ((siteMap h).injective eh); by_contra hne; have hμ : μ ≠ ν := fun h => hne (by rw [h]); exact (not_le.mpr (lt_of_lt_of_le (by decide : (1 : ℕ) < 3) h.three_le)) (Nat.le_of_dvd one_pos (show m ∣ 1 from (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa [TorusFields.unitStep, Pi.single_eq_of_ne hμ] using congrFun hstep μ)))
def faceEquiv (h : PeriodFit L κ ℓ m) : WeightedResponses.OrientedPlaquette m ≃ BoxTorus.Face L κ ℓ := ⟨(fun p => ⟨siteMap h p.1.1, p.1.2.1, p.1.2.2, p.2⟩), (fun p => ⟨((siteMap h).symm p.corner, p.dir₁, p.dir₂), p.dir₁_lt_dir₂⟩), by rintro ⟨⟨x, μ, ν⟩, hμν⟩; simp, by rintro ⟨x, μ, ν, hμν⟩; simp⟩
