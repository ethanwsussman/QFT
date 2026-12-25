import Solution.Ultraviolet.RectangularTori.UVPressure
/-! Spatial observations of the periodic Wilson field under temporal transfer. -/  set_option autoImplicit false  noncomputable section  open MeasureTheory  namespace YangMills.GaugeGroups.WilsonRectangle  variable (M : SimpleModel)
local notation "G" => M.D.G
local instance : SecondCountableTopology G := M.secondCountable
def rectLaw (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) : Measure (Field M s) := (fieldHaar M s).tilted (fun W => -β * action M s W)
instance (s : Shape) [∀ i, NeZero (s i)] (β : ℝ) : IsProbabilityMeasure (rectLaw M s β) := isProbabilityMeasure_tilted (μ := fieldHaar M s) (f := fun W => -β * action M s W) (integrable_weight M s β)
theorem rectLaw_cube (N : ℕ) [NeZero N] (β : ℝ) : rectLaw M (cube N) β = Wilson.law M.model N β := by rw [rectLaw, (show action M (cube N) = Wilson.action M.model (N := N) from funext (action_cube M))]; rfl
