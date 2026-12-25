import Solution.Continuum.ReflectionPositivity.PhysicalSlabAction
/-! The exact cyclic transfer formula for the rectangular Wilson model. Time may be any axis. Every period may be any positive integer. -/  set_option autoImplicit false  noncomputable section  open MeasureTheory  namespace YangMills.GaugeGroups.WilsonRectangle  variable (M : SimpleModel)
local notation "G" => M.D.G
local instance : SecondCountableTopology G := M.secondCountable
abbrev Shape := Fin 4 → ℕ
abbrev Site (s : Shape) := (i : Fin 4) → ZMod (s i)
abbrev Plaquette (s : Shape) := Site s × Fin 4 × Fin 4
abbrev Field (s : Shape) := Site s → Fin 4 → G
def step (s : Shape) (i : Fin 4) : Site s := Pi.single i 1
def plaquettes (s : Shape) [∀ i, NeZero (s i)] : Finset (Plaquette s) := Finset.univ.filter fun p => p.2.1 < p.2.2
def hol (s : Shape) (W : Field M s) (p : Plaquette s) : G := W p.1 p.2.1 * W (p.1 + step s p.2.1) p.2.2 * (W (p.1 + step s p.2.2) p.2.1)⁻¹ * (W p.1 p.2.2)⁻¹
def energy (s : Shape) (W : Field M s) (p : Plaquette s) : ℝ := 1 - M.model.normalizedRealTrace (hol M s W p)
theorem continuous_energy (s : Shape) (p : Plaquette s) : Continuous (fun W : Field M s => energy M s W p) := by exact continuous_const.sub (M.trace_continuous.comp (show Continuous (fun W : Field M s => hol M s W p) by unfold hol; fun_prop))
def action (s : Shape) [∀ i, NeZero (s i)] (W : Field M s) : ℝ := ∑ p ∈ plaquettes s, energy M s W p
def fieldHaar (s : Shape) [∀ i, NeZero (s i)] : Measure (Field M s) := Measure.pi fun _ : Site s => Measure.pi fun _ : Fin 4 => M.D.haar
instance (s : Shape) [∀ i, NeZero (s i)] : IsProbabilityMeasure (fieldHaar M s) := by
  unfold fieldHaar
  infer_instance
def weight (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) (W : Field M s) : ℝ := Real.exp (-β * action M s W)
theorem continuous_weight (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) : Continuous (weight M s β) := by exact Real.continuous_exp.comp (continuous_const.mul (show Continuous (action M s) from continuous_finsetSum _ fun p _ => continuous_energy M s p))
theorem integrable_weight (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) : Integrable (weight M s β) (fieldHaar M s) := by have h := continuous_weight M s β; obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn; exact Integrable.of_bound h.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall fun W => hC W (Set.mem_univ _))
def partition (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) : ℝ := ∫ W, weight M s β W ∂(fieldHaar M s)
def temporalHol (x tHead y tTail : G) : G := x * tHead * y⁻¹ * tTail⁻¹
abbrev TransverseAxis (μ : Fin 4) := {ν : Fin 4 // ν ≠ μ}
abbrev SliceSite (s : Shape) (μ : Fin 4) := (ν : TransverseAxis μ) → ZMod (s ν)
/-- Insert a chosen time coordinate into a three-dimensional spatial site. -/ def liftSite (s : Shape) (μ : Fin 4) (j : ZMod (s μ)) (x : SliceSite s μ) : Site s := fun i => if h : i = μ then h.symm ▸ j else x ⟨i, h⟩
def restrictSite (s : Shape) (μ : Fin 4) (x : Site s) : SliceSite s μ := fun ν => x ν
@[simp] theorem liftSite_time (s : Shape) (μ : Fin 4) (j : ZMod (s μ)) (x : SliceSite s μ) : liftSite s μ j x μ = j := by simp [liftSite]
@[simp] theorem restrictSite_liftSite (s : Shape) (μ : Fin 4) (j : ZMod (s μ)) (x : SliceSite s μ) : restrictSite s μ (liftSite s μ j x) = x := by funext ν; simp [restrictSite, liftSite, ν.property]
@[simp] theorem liftSite_restrictSite (s : Shape) (μ : Fin 4) (x : Site s) : liftSite s μ (x μ) (restrictSite s μ x) = x := funext fun i => by
  by_cases hi : i = μ; · { subst i; simp }; · { simp [restrictSite, liftSite, hi] }
/-- On a cube the action agrees literally after reindexing the faces. -/ theorem action_cube {N : ℕ} [NeZero N] (W : Wilson.Field M.model N) : action M (fun _ => N) W = Wilson.action M.model W := by unfold action Wilson.action; rw [Finset.sum_subtype _ (p := fun p => p.2.1 < p.2.2) (fun p => by simp [plaquettes])]; exact Finset.sum_congr rfl fun p _ => rfl
/-- The denominator in the compact project's Wilson probability measure. -/ theorem partition_cube (N : ℕ) [NeZero N] (β : ℝ) : partition M (fun _ => N) β = ∫ W : Wilson.Field M.model N, Real.exp (-β * Wilson.action M.model W) ∂(Measure.pi fun _ : Wilson.Site N => Measure.pi fun _ : Fin 4 => Wilson.haar M.model) := by change (∫ W : Wilson.Field M.model N, Real.exp (-β * action M (fun _ => N) W) ∂(Measure.pi fun _ : Wilson.Site N => Measure.pi fun _ : Fin 4 => Wilson.haar M.model)) = _; apply integral_congr_ae; exact Filter.Eventually.of_forall fun W => congrArg (fun x : ℝ => Real.exp (-β * x)) (action_cube M W)
