import YangMills.Polymers.Contours.WilsonWeightHasTheExpansionProof
import YangMills.Response.Observables.ColdConditionsOfAResponse
open scoped Topology
namespace YangMills.Construction.TorusLumps.DensityExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
variable {n k : ℕ}
theorem mixedDeriv_add (G₁ G₂ : TorusField n → ℝ) (W : TorusField n) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3) (h₁ : ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => G₁ (perturb c X σ W)) 0)
    (h₂ : ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => G₂ (perturb c X σ W)) 0) :
    mixedDeriv (fun V => G₁ V + G₂ V) W c X = mixedDeriv G₁ W c X + mixedDeriv G₂ W c X := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  unfold mixedDeriv; rw [fun_iteratedFDeriv_add_apply (h₁.of_le hk') (h₂.of_le hk')]; rfl
end YangMills.Construction.TorusLumps.DensityExpansion

namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps BlockAverages
structure TermBounds (ℓ : TorusLumps.StepParameters) (e e₃ c : ℝ) (g : LocalDensity) : Prop where
  admissible : IsAdmissibleDensity ℓ g
  derivDecay : DerivDecay ℓ g fun k m => (if k = 3 then e₃ else e) / ℓ.weight m
  centered_compare : LocalComparison ℓ (centeredFamily g) fun m => c / ℓ.weight m
namespace TermCalculus
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight
alias mixedDeriv_const_mul := _root_.YangMills.Construction.TorusLumps.DensityExpansion.mixedDeriv_const_mul
-- Weight
theorem weight_pos (ℓ : TorusLumps.StepParameters) (m : ℕ) : 0 < ℓ.weight m := WilsonExpansion.weight_pos ℓ m
noncomputable def scaledDensity (b : ℝ) (h : LocalDensity) : LocalDensity := fun n y W => b * h n y W
theorem centered_scaledDensity (b : ℝ) (h : LocalDensity) (n : ℕ) (y : TorusSite n) :
    centeredFamily (scaledDensity b h) n y = fun W => b * centeredFamily h n y W := funext fun W => by
  simp only [centeredFamily, centered, scaledDensity]; ring
variable {ℓ : TorusLumps.StepParameters}
theorem termBounds_scaled_abs {e e₃ d b : ℝ} {g : LocalDensity} (hg : TermBounds ℓ e e₃ d g) :
    TermBounds ℓ (|b| * e) (|b| * e₃) (|b| * d) (scaledDensity b g) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact @fun n _ hn y W hW k c X => contDiffAt_const.mul (hg.admissible.smooth n hn y W hW k c X)
  · intro n _ hn y γ W hW; simp only [scaledDensity]; rw [hg.admissible.gauge n hn y γ W hW]
  · intro n _ hn y u W hW
    simp only [scaledDensity]; rw [hg.admissible.translation n hn y u W hW]
  · intro n _ hn y W hW k c X h1 h3 hX
    unfold scaledDensity; rw [mixedDeriv_const_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hg.derivDecay n hn y W hW k c X h1 h3 hX) (abs_nonneg b)).trans (le_of_eq ?_)
    beta_reduce
    split_ifs <;> rw [mul_div_assoc]
  · intro n n' _ _ hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu
    rw [centered_scaledDensity, centered_scaledDensity, mixedDeriv_const_mul, mixedDeriv_const_mul, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hg.centered_compare n n' hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu)
      (abs_nonneg b)).trans (le_of_eq ?_)
    beta_reduce
    rw [mul_div_assoc]
theorem termBounds_mono {e e₃ d e' e₃' d' : ℝ} {g : LocalDensity} (he : e ≤ e') (he₃ : e₃ ≤ e₃') (hd : d ≤ d')
    (hg : TermBounds ℓ e e₃ d g) : TermBounds ℓ e' e₃' d' g := by
  refine ⟨hg.admissible, ?_, ?_⟩
  · intro n _ hn y W hW k c X h1 h3 hX
    refine (hg.derivDecay n hn y W hW k c X h1 h3 hX).trans (div_le_div_of_nonneg_right ?_ (weight_pos ℓ _).le)
    split_ifs <;> assumption
  · intro n n' _ _ hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu
    exact (hg.centered_compare n n' hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu).trans
      (div_le_div_of_nonneg_right hd (weight_pos ℓ _).le)
theorem termBounds_add {e e₃ d e' e₃' d' : ℝ} {g g' : LocalDensity} (hg : TermBounds ℓ e e₃ d g)
    (hg' : TermBounds ℓ e' e₃' d' g') :
    TermBounds ℓ (e + e') (e₃ + e₃') (d + d') (fun n y W => g n y W + g' n y W) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n _ hn y W hW k c X
    exact (hg.admissible.smooth n hn y W hW k c X).add (hg'.admissible.smooth n hn y W hW k c X)
  · intro n _ hn y γ W hW; show g n y _ + g' n y _ = g n y _ + g' n y _
    rw [hg.admissible.gauge n hn y γ W hW, hg'.admissible.gauge n hn y γ W hW]
  · intro n _ hn y u W hW; show g n y _ + g' n y _ = g n _ _ + g' n _ _
    rw [hg.admissible.translation n hn y u W hW, hg'.admissible.translation n hn y u W hW]
  · intro n _ hn y W hW k c X h1 h3 hX
    have e₁ := DensityExpansion.mixedDeriv_add (g n y) (g' n y) W c X h3 (hg.admissible.smooth n hn y W hW k c X)
      (hg'.admissible.smooth n hn y W hW k c X)
    have d₁ := hg.derivDecay n hn y W hW k c X h1 h3 hX
    have d₂ := hg'.derivDecay n hn y W hW k c X h1 h3 hX
    show |mixedDeriv (fun V => g n y V + g' n y V) W c X| ≤ _
    refine e₁.symm ▸ (abs_add_le _ _).trans ((add_le_add d₁ d₂).trans (le_of_eq ?_))
    beta_reduce
    split_ifs <;> rw [add_div]
  · intro n n' _ _ hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu; have hk3 : k ≤ 3 := by omega
    have eh (p : ℕ) (z : TorusSite p) : centeredFamily (fun n y W => g n y W + g' n y W) p z =
        fun V => centeredFamily g p z V + centeredFamily g' p z V := funext fun V => by
      simp only [centeredFamily, centered]; ring
    have d₁ := hg.centered_compare n n' hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu
    have d₂ := hg'.centered_compare n n' hn hn' y y' W W' m h2 h2' hW hW' ag k bb X hk hbox hu
    rw [eh, eh, DensityExpansion.mixedDeriv_add _ _ W _ X hk3
      ((hg.admissible.smooth n hn y W hW k _ X).sub contDiffAt_const)
      ((hg'.admissible.smooth n hn y W hW k _ X).sub contDiffAt_const), DensityExpansion.mixedDeriv_add _ _ W' _ X hk3
      ((hg.admissible.smooth n' hn' y' W' hW' k _ X).sub contDiffAt_const)
      ((hg'.admissible.smooth n' hn' y' W' hW' k _ X).sub contDiffAt_const), add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add d₁ d₂).trans (le_of_eq ?_))
    beta_reduce
    rw [add_div]
end TermCalculus
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps BlockAverages
-- Bounds
variable {ℓ : StepParameters}
theorem hasCurvatureForm_sub_const_mul {F a : LocalDensity} {b c e : ℝ} (hfit : ℓ.Admissible)
    (hF : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
    ContDiffThreeAt (F n y) W) (ha : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n),
    IsCold ℓ.threshold W → ContDiffThreeAt (a n y) W) (hFb : HasCurvatureForm F b)
    (hac : HasCurvatureForm a c) : HasCurvatureForm (fun n y W => F n y W - e * a n y W) (b - e * c) := by
  have hlim (cc c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : Filter.Tendsto (fun n : ℕ => mixedDeriv
    ((fun n y W => F n y W - e * a n y W) n 0) (trivialField n) ![bondFrom 0 cc, bondFrom 0 c'] ![X, X']) Filter.atTop
    (𝓝 (secondDerivLimit F cc c' X X' - e * secondDerivLimit a cc c' X X')) := by
    refine ((hFb.1.tendsto_secondDerivLimit cc c' X X').sub
      ((hac.1.tendsto_secondDerivLimit cc c' X X').const_mul e)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ℓ.n₀] with n hn
    have hn0 : n ≠ 0 := by
      have := hfit.n₀_ge; omega
    haveI : NeZero n := ⟨hn0⟩
    have h0 := TorusFields.isCold_trivialField_of_pos hfit.σ_pos n
    have add := DensityExpansion.mixedDeriv_add (F n 0) (fun V => -e * a n 0 V)
      (trivialField n) ![bondFrom 0 cc, bondFrom 0 c'] ![X, X'] (by norm_num)
      (hF n hn 0 _ h0 2 _ _) (contDiffAt_const.mul (ha n hn 0 _ h0 2 _ _))
    rw [DensityExpansion.mixedDeriv_const_mul] at add; simpa only [neg_mul, sub_eq_add_neg] using add.symm
  refine ⟨fun cc c' X X' => ⟨_, hlim cc c' X X'⟩, fun A A' hA hA' => ?_⟩
  have hterm : limitFormTerm (fun n y W => F n y W - e * a n y W) A A' = fun cc =>
    limitFormTerm F A A' cc - e * limitFormTerm a A A' cc := funext fun cc => (hlim cc.1 cc.2 _ _).limUnder_eq
  rw [hterm]; simpa only [sub_mul, mul_assoc] using (hFb.2 A A' hA hA').sub ((hac.2 A A' hA hA').mul_left e)
open ResponseInTheExpansion (TermBounds)
open ResponseInTheExpansion.TermCalculus
theorem coldDensityBounds_sub_of_half {E η₃ b Ca : ℝ} {F a : LocalDensity} (hfit : ℓ.Admissible) (hE : 0 ≤ E)
    (hη : 0 < η₃) (hη1 : η₃ ≤ 1)
    (hF : HalfDensityBounds ℓ E η₃ F) (ha : IsCurvatureFamily ℓ Ca a) (hb : |b| * Ca ≤ E / 2)
    (hfF : HasCurvatureForm F b) (hfa : HasCurvatureForm a 1) :
    ColdDensityBounds ℓ E (E / η₃) fun n y W => F n y W - b * a n y W := by
  have hEη : E ≤ E / η₃ := (le_div_iff₀ hη).mpr (by nlinarith)
  have f : TermBounds ℓ (1 / 2 * E) (1 / 2 * (E / η₃)) (1 / 2 * E) F := by
    refine ⟨hF.admissible, ?_, hF.compare⟩
    intro n _ hn y W hW k c X hk1 hk3 hX; simpa only [mul_ite] using hF.decay n hn y W hW k c X hk1 hk3 hX
  have g : TermBounds ℓ Ca Ca Ca a := by
    refine ⟨⟨ha.smooth, ha.gauge, ha.translation⟩, ?_, ha.local_density⟩
    simpa only [ite_self] using (show DerivDecay ℓ a (fun _ m => Ca / ℓ.weight m) from ha.decay)
  have h := termBounds_add f (termBounds_scaled_abs (b := -b) g); rw [abs_neg] at h
  have d : TermBounds ℓ E (E / η₃) E (fun n y W => F n y W - b * a n y W) := by
    simp only [scaledDensity, neg_mul] at h
    simp only [sub_eq_add_neg]; exact termBounds_mono (by linarith) (by linarith) (by linarith) h
  refine ⟨d.admissible.smooth, d.admissible.gauge, d.admissible.translation, d.derivDecay,
    d.centered_compare, @fun A A' hA hA' => ?_⟩
  have hform := hasCurvatureForm_sub_const_mul (e := b) hfit hF.admissible.smooth ha.smooth hfF hfa
  have h0 := (hform.2 A A' hA hA').tsum_eq
  have : (b - b * 1) * curvaturePairing A A' = 0 := by ring
  rwa [this] at h0
end YangMills.Construction.WeightedResponses
