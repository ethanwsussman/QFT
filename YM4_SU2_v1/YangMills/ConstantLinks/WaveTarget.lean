import YangMills.ConstantLinks.HelicalField
import YangMills.ConstantLinks.TangentChart

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Filter
open scoped Topology Quaternion Real
open TorusFields BlockAverages SlopeCoefficient Diagonal FirstVariationProof HelicalTwist
variable {a : ℝ} {L k m N j : ℕ}

/-! Expand the centered logarithms along a smooth minimizing chain. -/
def velocity (V : ℝ → TorusField m) : Velocity m :=
  fun b => Pullback.imPart (deriv (fun s => ((V s b.1 b.2 : UnitQuaternion) : ℍ)) 0)

theorem velocity_of_smooth {V : ℝ → TorusField m} (hV : SmoothPath V) : VelocityOf V (velocity V) :=
  ⟨hV.1, fun b => ⟨_, ((hV.2 b).differentiableAt (by norm_num)).hasDerivAt, rfl⟩⟩

def side (L k N j : ℕ) := torusSideBelow L (k-(j+1)) N

theorem side_eq (L k N j : ℕ) : side L k N j = N * L ^ (k-(j+1)) := MinimizersFormOneGaugeOrbit.torusSideBelow_eq _ _ _

instance side_neZero [NeZero L] [NeZero N] : NeZero (side L k N j) := ⟨by rw [side_eq]; exact NeZero.ne _⟩

theorem side_grows (hL : 0 < L) (k j : ℕ) : Tendsto (fun N => side L k N j) atTop atTop := by
  simp_rw [side_eq]; exact tendsto_id.atTop_mul_const' (pow_pos hL _)

def path (a : ℝ) (L k N j : ℕ) (V : ℝ → TorusField N) : ℝ → TorusField (side L k N j) :=
  minimizerBelow a 1 L k (k-(j+1)) N ∘ V

def stepAlong (a : ℝ) (L k N j : ℕ) (V : ℝ → TorusField N) (t : ℝ) :=
  stepGaugeTotal a 1 L j (side L k N j) (path a L k N j V t)

def stepHessian (a : ℝ) (L k N j : ℕ) [NeZero L] [NeZero N] (V : ℝ → TorusField N) : ℝ :=
  let A := velocity (path a L k N j V)
  d₂ (stepGaugeTotal a 1 L j) (side L k N j) A A

def chainHessian (a : ℝ) (L k N : ℕ) [NeZero L] [NeZero N] (V : ℝ → TorusField N) : ℝ :=
  ∑ j ∈ Finset.range k, stepHessian a L k N j V

def Regular (a : ℝ) (L k N : ℕ) : Prop := ∀ j < k, IsGaugeTotalAt (stepGaugeTotal a 1 L j) (side L k N j) ∧
    ∀ V : ℝ → TorusField N, SmoothPath V → SmoothPath (path a L k N j V)

theorem regular_eventually (ha : 0 < a) [HasColdData a L] (hl : Conventions.IsAdmissibleBlockingFactor L)
    {b : ℕ → ℝ} (hb : ∀ j, HasSlopeCoefficient atTop (stepGaugeTotal a 1 L j) (b j))
    (k : ℕ) : ∀ᶠ N in atTop, Regular a L k N := by
  simp only [Regular, ← Finset.mem_range, eventually_all_finset]
  intro j _; obtain ⟨_,hh,_⟩ := hb j
  exact ((side_grows hl.pos k j).eventually hh.eventually_isGaugeTotalAt).and
    ((eventually_ge_atTop (2*L)).mono fun _ hn _ hV =>
      smooth_levels TheStatementsProvedTogether.minimizer_is_block_map ha hl one_pos le_rfl hn hV (k-(j+1)) k)

/-! A pointwise criterion for the transfer in terms of the actual recursive
v186 minimizing paths. Every velocity and every step Hessian in the conclusion
is computed from the path, without choosing a first variation. -/
def ApproxVelocity (C : ℝ) (A B : Velocity m) : Prop := ∃ φ : TorusSite m → imaginaryQuaternions, ∀ b,
    ‖(A - Diagonal.gradient φ - B) b‖ ≤ C * (4*π/m)^2

theorem ApproxVelocity.close [NeZero m] {C : ℝ} {A B : Velocity m} (h : ApproxVelocity C A B) :
    Close (4*π/m) (4*C^2) A B := by
  obtain ⟨φ,hφ⟩ := h; refine ⟨φ,A - Diagonal.gradient φ - B, by abel,?_⟩
  unfold mass
  have hcard : Fintype.card (TorusBond m) = m^4 * 4 := by simp [TorusBond, TorusSite]
  refine (Finset.sum_le_sum (s := Finset.univ) fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hφ b) 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring

def spinPath (N : ℕ) (d : ℝ) := expAlong N (wave d)

def rescaledVelocity (a : ℝ) (L k N j : ℕ) (d : ℝ) : Velocity (side L k N j) :=
  ((N : ℝ) / side L k N j)⁻¹ • velocity (path a L k N j (spinPath N d))

def LinkEstimate (a : ℝ) (L k N j : ℕ) (C : ℝ) : Prop := ApproxVelocity C (rescaledVelocity a L k N j (2*π/N))
    (wave (2*π/side L k N j)) ∧ ApproxVelocity C (rescaledVelocity a L k N j 0) (wave 0)

def stepDifference (a : ℝ) (L k N j : ℕ) [NeZero L] [NeZero N] :=
  (stepHessian a L k N j (spinPath N (2*π/N)) - stepHessian a L k N j (spinPath N 0)) / (4*(2*π/N)^2*(N:ℝ)^4)

theorem nearby_step [NeZero L] [NeZero N] {C : ℝ} (h : LinkEstimate a L k N j C) :
    Nearby (stepGaugeTotal a 1 L j) (side L k N j) (4*C^2) (stepDifference a L k N j) := by
  refine ⟨rescaledVelocity a L k N j (2*π/N),rescaledVelocity a L k N j 0,h.1.close,h.2.close,?_⟩
  have hn := Nat.cast_ne_zero (R := ℝ) |>.mpr (NeZero.ne N)
  have hm := Nat.cast_ne_zero (R := ℝ) |>.mpr (NeZero.ne (side L k N j))
  have hr : (N:ℝ)/side L k N j ≠ 0 := div_ne_zero hn hm
  rw [← readout_physical (r := (N:ℝ)/side L k N j) (mul_div_cancel₀ _ hm) (div_mul_cancel₀ (2*π) hn)]
  simp only [rescaledVelocity, smul_inv_smul₀ hr]; rfl

open Pullback
variable {H : GaugeTotal}

/-! The physical readout is computed from the original chain logarithm.
Its two ordinary transverse second derivatives are sums of true step Hessians. -/
theorem chain_deriv2 [NeZero L] [NeZero N] (h : Regular a L k N) {V : ℝ → TorusField N} (hV : SmoothPath V) :
    deriv (deriv (fun t => chainLogarithm a 1 L k N (V t))) 0 = chainHessian a L k N V := by
  let f (j) := stepAlong a L k N j V
  have hs (j) (hj : j ∈ Finset.range k) : ContDiffAt ℝ 2 (f j) 0 := by
    obtain ⟨hH,hp⟩ := h j (Finset.mem_range.mp hj)
    exact (hp V hV).observe (stepGaugeTotal a 1 L j (side L k N j)) hH.contDiffAt_perturb
  have hc : ContDiffAt ℝ 2 (fun t => ∑ j ∈ Finset.range k, f j t) 0 := ContDiffAt.sum hs
  change deriv (deriv (fun t => ∑ j ∈ Finset.range k, f j t)) 0 = _
  rw [show deriv (deriv (fun t => ∑ j ∈ Finset.range k, f j t)) 0 =
      fderiv ℝ (fderiv ℝ (fun t => ∑ j ∈ Finset.range k, f j t)) 0 1 1 from
        LineCalculus.second_fderiv_apply_const hc 1 1,
    LocalDensityCoefficient.secondDeriv_sum (Finset.range k) f hs]
  unfold chainHessian; refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hH,hp⟩ := h j (Finset.mem_range.mp hj); exact along hH (velocity_of_smooth (hp V hV)) (hp V hV).2

def windingDeriv (H : GaugeTotal) (N : ℕ) (d : ℝ) : ℝ := deriv (deriv (fun t => H N (spinPath N d t))) 0

def measured (H : GaugeTotal) (N : ℕ) : ℝ := (windingDeriv H N (2*π/N) - windingDeriv H N 0) / (4*(2*π/N)^2*(N:ℝ)^4)

theorem measured_eq [NeZero L] [NeZero N] (h : Regular a L k N) :
    measured (chainLogarithm a 1 L k) N = ∑ j ∈ Finset.range k, stepDifference a L k N j := by
  unfold measured windingDeriv spinPath
  rw [chain_deriv2 h (smooth_expAlong _), chain_deriv2 h (smooth_expAlong _)]
  simp only [chainHessian, stepDifference, spinPath, ← Finset.sum_sub_distrib, Finset.sum_div]

/-! Transfer hypotheses specialized to canonical v186 quantities. -/
/-- One fixed-depth estimate for the true v186 chain. -/
def MeasuredCharts (a : ℝ) (L : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => response a L k n - measured (chainLogarithm a 1 L k) (2*L^n)) atTop (𝓝 0)

/-- Fixed-depth estimates modulo gauge in the torus chart. -/
def VelocityBounds (a : ℝ) (L : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j < k, ∃ C : ℝ, ∀ᶠ n in atTop, LinkEstimate a L k (2*L^n) j C

variable [NeZero L]

theorem transfer_of_measured (ha : 0 < a) [HasColdData a L] (hl : Conventions.IsAdmissibleBlockingFactor L)
    (hm : MeasuredCharts a L) (he : VelocityBounds a L) : TwistTransfer a L := by
  intro b hb k hk; have hw := grows hl.two_le
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.range k, stepDifference a L k (2*L^n) j)
      atTop (𝓝 (∑ j ∈ Finset.range k, b j)) := tendsto_finsetSum _ fun j hj => by
    obtain ⟨C,hC⟩ := he k hk j (Finset.mem_range.mp hj)
    have hs : Tendsto (fun n => side L k (2*L^n) j) atTop atTop := (side_grows hl.pos k j).comp hw
    exact nearby_limit hs (hb j) (by positivity : 0 ≤ 4*C^2) (hC.mono fun _ h => nearby_step h)
  have h := (hm k hk).add hsum; rw [zero_add] at h
  refine h.congr' ?_; filter_upwards [hw.eventually (regular_eventually ha hl hb k)] with n hn
  rw [measured_eq hn, sub_add_cancel]
end YangMills.Construction.RunningCouplingSlope.Helix
end
