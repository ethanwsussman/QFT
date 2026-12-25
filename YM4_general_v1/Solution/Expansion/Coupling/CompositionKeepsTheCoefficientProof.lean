import Solution.Minimizers.Chains.NearlyFlatPairingProof  import Solution.Response.Contours.NumbersOfTheStepAreFiniteProof  import Solution.Polymers.Contours.TopFrameOfATorus  import Solution.Expansion.Coupling.CoefficientOfALocalDensityProof  import Solution.Response.Coupling.BlockMaps  set_option autoImplicit false
noncomputable section  open scoped Topology Quaternion Classical  namespace YangMills.Construction  open TorusFields TorusLumps Filter  open BlockAverages hiding unitStep gaugeTransform  namespace SlopeCoefficient.Pullback  open RunningCouplingSlope.LocalDensityCoefficient (coordTotal secondDeriv_comp_clm IsTwiceDiffAlongBonds)  section AbelianHessian  open RunningCouplingSlope.LocalDensityCoefficient (contDiffAt_coordTotal hessianCoords mixedDeriv_eq_hessianCoords)  variable {m : ℕ} [NeZero m]
def lineLift (Y : imaginaryQuaternions) : (TorusBond m → ℝ) →L[ℝ] (TorusBond m → imaginaryQuaternions) := ContinuousLinearMap.pi fun b => (ContinuousLinearMap.proj b).smulRight Y
variable {n : ℕ} [NeZero n]
def abelianField (X : imaginaryQuaternions) (θ : TorusBond n → ℝ) : TorusField n := fun x i => expUnit (θ (x, i) • X)
/-- Restrict the coordinate Hessian along a single Lie algebra direction. -/ def abelianHessian (H : GaugeTotal) (n : ℕ) [NeZero n] (X : imaginaryQuaternions) : (TorusBond n → ℝ) →L[ℝ] (TorusBond n → ℝ) →L[ℝ] ℝ := (hessianCoords H n).bilinearComp (lineLift X) (lineLift X)
theorem hessianAtTrivial_eq_abelianHessian {H : GaugeTotal} (X : imaginaryQuaternions) (hs : IsTwiceDiffAlongBonds H n) (c c' : TorusBond n) : hessianAtTrivial H n c c' X X = abelianHessian H n X (Pi.single c 1) (Pi.single c' 1) := by
  have hL (a : TorusBond n) : lineLift X (Pi.single a 1) = Pi.single a X := funext fun b => by by_cases h : b = a <;> simp [lineLift, Pi.single_apply, h]
  rw [abelianHessian, ContinuousLinearMap.bilinearComp_apply, hL, hL]; exact mixedDeriv_eq_hessianCoords (H := H) hs c c' X X
def latticeGradient (φ : TorusSite n → ℝ) : TorusBond n → ℝ := fun b => φ (b.1 + unitStep n b.2) - φ b.1
theorem gaugeTransform_abelianField (X : imaginaryQuaternions) (φ : TorusSite n → ℝ) (s : ℝ) (θ : TorusBond n → ℝ) : gaugeTransform (fun x => expUnit ((s * φ x) • X)) (abelianField X θ) = abelianField X (θ - s • latticeGradient φ) := funext fun x => funext fun i => by simp only [gaugeTransform, abelianField, ← expUnit_line_neg, ← expUnit_line_add]; rw [← neg_smul _ X, ← expUnit_line_add]; congr 2; simp only [Pi.sub_apply, Pi.smul_apply, latticeGradient, smul_eq_mul]; ring
private theorem tendsto_gauge_abelianField (X : imaginaryQuaternions) (φ : TorusSite n → ℝ) : Tendsto (fun p : (TorusBond n → ℝ) × ℝ => (((fun x => expUnit ((p.2 * φ x) • X)) : TorusSite n → UnitQuaternion), abelianField X p.1)) (𝓝 (0, 0)) (𝓝 (1, trivialField n)) := by refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun x => ?_) ?_; · { simpa [TorusFields.expUnit_zero] using (show Continuous fun p : (TorusBond n → ℝ) × ℝ => expUnit ((p.2 * φ x) • X) from TorusFields.continuous_expUnit.comp ((continuous_snd.mul continuous_const).smul continuous_const)).tendsto (0,0) }; · { refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun i => ?_; simpa [abelianField, trivialField, TorusFields.expUnit_zero] using (show Continuous fun p : (TorusBond n → ℝ) × ℝ => expUnit ((p.1 (x, i)) • X) from TorusFields.continuous_expUnit.comp (((continuous_apply (x, i)).comp continuous_fst).smul continuous_const)).tendsto (0,0) }
theorem abelianHessian_latticeGradient_of_gaugeFunctionNear {H : GaugeTotal} (X : imaginaryQuaternions) (hg : IsGaugeFunctionNear H n) (φ : TorusSite n → ℝ) (u : TorusBond n → ℝ) : abelianHessian H n X u (latticeGradient φ) = 0 := by have hC := contDiffAt_coordTotal hg.contDiffAt_perturb; let L := lineLift (m := n) X; let A := ContinuousLinearMap.fst ℝ (TorusBond n → ℝ) ℝ; have hinv := (tendsto_gauge_abelianField X φ).eventually hg.gauge_invariant_near; let B := A - (ContinuousLinearMap.snd ℝ (TorusBond n → ℝ) ℝ).smulRight (latticeGradient φ); have he : coordTotal H n ∘ L.comp B =ᶠ[𝓝 0] coordTotal H n ∘ L.comp A := (by filter_upwards [hinv] with p hp; exact show H n (abelianField X (p.1 - p.2 • latticeGradient φ)) = H n (abelianField X p.1) by rwa [gaugeTransform_abelianField] at hp); have h := secondDeriv_comp_clm hC (L.comp B) (u, 0) (0, 1); rw [he.fderiv.fderiv_eq, secondDeriv_comp_clm hC] at h; simpa [A, B, L, abelianHessian, hessianCoords] using h.symm
end AbelianHessian  section LatticeKernel  variable {H : GaugeTotal}
theorem norm_quaternionI : ‖quaternionI‖ = 1 := by apply _root_.YangMills.Construction.FamilyNorms.norm_quaternionI
theorem siteOfInt_sub {n : ℕ} (a b : Fin 4 → ℤ) : (siteOfInt (a - b) : TorusSite n) = siteOfInt a - siteOfInt b := funext fun i => by simp [siteOfInt]
theorem bondFrom_zero {n : ℕ} (c : LatticeBond) : bondFrom (0 : TorusSite n) c = (siteOfInt c.1, c.2) := by simp [bondFrom]
variable {n : ℕ} [NeZero n]
theorem latticeGradient_single (y : TorusSite n) : latticeGradient (Pi.single y (1 : ℝ) : TorusSite n → ℝ) = ∑ ν : Fin 4, ((Pi.single (y - unitStep n ν, ν) (1 : ℝ) : TorusBond n → ℝ) - Pi.single (y, ν) (1 : ℝ)) := by funext ⟨w, μ⟩; simp only [latticeGradient, Finset.sum_apply, Pi.sub_apply]; rw [Fintype.sum_eq_single μ]; · { simp [Pi.single_apply, eq_sub_iff_add_eq] }; · { intro ν hν; simp [Pi.single_apply, hν.symm] }
end LatticeKernel
-- Logarithm
abbrev imPart := QuaternionLog.imPartL
theorem imPart_coe (w : imaginaryQuaternions) : imPart (w : ℍ[ℝ]) = w := by apply Subtype.ext; rw [QuaternionLog.coe_imPartL]; ext <;> simp [show (w : ℍ[ℝ]).re = 0 from w.2]
variable {m : ℕ} [NeZero m] {H : GaugeTotal}
-- Exponential Chart
def logPath (V : ℝ → TorusField m) (s : ℝ) (b : TorusBond m) := QuaternionLog.logNearOne (V s b.1 b.2 : ℍ[ℝ])
theorem smooth_logPath {V : ℝ → TorusField m} (h0 : V 0 = trivialField m) (hV : ∀ b : TorusBond m, ContDiffAt ℝ 2 (fun s => (V s b.1 b.2 : ℍ[ℝ])) 0) : logPath V 0 = 0 ∧ ContDiffAt ℝ 2 (logPath V) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), RunningCouplingSlope.LocalDensityCoefficient.expOfCoords (logPath V s) = V s := by
  have hu (b : TorusBond m) : (V 0 b.1 b.2 : ℍ[ℝ]) = 1 := (by simp [h0, trivialField]); refine ⟨funext fun b => by simp [logPath, h0, trivialField, QuaternionLog.logNearOne_one], ?_, ?_⟩
  · refine contDiffAt_pi.mpr fun b => ?_; exact (show ContDiffAt ℝ 2 QuaternionLog.logNearOne (V 0 b.1 b.2 : ℍ[ℝ]) from (hu b).symm ▸ QuaternionLog.contDiffAt_logNearOne.of_le (by norm_num)).comp 0 (hV b)
  exact (show ∀ᶠ s in 𝓝 (0 : ℝ), ∀ b : TorusBond m, NormedSpace.exp (QuaternionLog.logNearOne (V s b.1 b.2 : ℍ[ℝ]) : ℍ[ℝ]) = (V s b.1 b.2 : ℍ[ℝ]) by
    refine eventually_all.mpr fun b => ?_; filter_upwards [(show Tendsto (fun s => (V s b.1 b.2 : ℍ[ℝ])) (𝓝 0) (𝓝 1) from (hu b) ▸ (hV b).continuousAt.tendsto).eventually QuaternionLog.exp_logNearOne] with s hs
    exact hs (CStarRing.norm_coe_unitary _)).mono fun s hs => funext fun x => funext fun i => Subtype.ext (hs (x, i))
open RunningCouplingSlope.LocalDensityCoefficient in
theorem fderiv_coordTotal_zero (ht : IsGaugeTotalAt H m) : fderiv ℝ (coordTotal H m) 0 = 0 := by ext w; change fderiv ℝ (coordTotal H m) 0 w = 0; rw [← Finset.univ_sum_single w, map_sum]; refine Finset.sum_eq_zero fun b _ => ?_; obtain ⟨g,hg⟩ := ColdStepAtMirrorFrames.FlatBondVariation.exists_conj_eq_neg (w b); have hneg : conjAction g (w b) = -(w b) := Subtype.ext hg; have hd : DifferentiableAt ℝ (coordTotal H m) (coordConj g 0) := (by rw [map_zero]; exact (contDiffAt_coordTotal ht.contDiffAt_perturb).differentiableAt (by simp)); have he := (coordTotal_conj ht.constant_gauge_invariant g).fderiv_eq (𝕜 := ℝ); rw [fderiv_comp 0 hd (coordConj g).differentiableAt, (coordConj g).fderiv, map_zero] at he; have hb := congrArg (fun D => D (Pi.single b (w b))) he; simp only [ContinuousLinearMap.comp_apply, coordConj_single, hneg, Pi.single_neg, map_neg] at hb; linarith
theorem hessianAtTrivial_eq_fderiv_coordTotal (ht : IsGaugeTotalAt H m) (b b' : TorusBond m) (X X' : imaginaryQuaternions) : hessianAtTrivial H m b b' X X' = fderiv ℝ (fderiv ℝ (coordTotal H m)) 0 (Pi.single b X) (Pi.single b' X') := RunningCouplingSlope.LocalDensityCoefficient.mixedDeriv_eq_hessianCoords ht.contDiffAt_perturb b b' X X'
-- Bounds
end SlopeCoefficient.Pullback  end YangMills.Construction  end  open Filter Asymptotics  open scoped Topology Quaternion  noncomputable section  namespace YangMills.Construction.RunningCouplingSlope.Diagonal  open BlockAverages hiding gaugeTransform unitStep  open TorusFields TorusLumps SlopeCoefficient SlopeCoefficient.Pullback Classical  variable {m : ℕ} [NeZero m] {H : GaugeTotal}
abbrev Velocity (m : ℕ) := TorusBond m → imaginaryQuaternions
def d₂ (H : GaugeTotal) (m : ℕ) [NeZero m] := fderiv ℝ (fderiv ℝ (LocalDensityCoefficient.coordTotal H m)) 0
def gradient (φ : TorusSite m → imaginaryQuaternions) : Velocity m := fun b => φ (b.1 + unitStep m b.2) - φ b.1
def VelocityOf (V : ℝ → TorusField m) (A : Velocity m) : Prop := V 0 = trivialField m ∧ ∀ b : TorusBond m, ∃ q : ℍ[ℝ], HasDerivAt (fun s => ((V s b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) q 0 ∧ imPart q = A b
/-- At a stationary total, the second derivative only sees the velocity. -/ theorem along (h : IsGaugeTotalAt H m) {V : ℝ → TorusField m} {A : Velocity m} (hv : VelocityOf V A) (hV : ∀ b : TorusBond m, ContDiffAt ℝ 2 (fun s => (V s b.1 b.2 : ℍ[ℝ])) 0) : fderiv ℝ (fderiv ℝ (fun s => H m (V s))) 0 1 1 = d₂ H m A A := by
  let u (b : TorusBond m) (s : ℝ) : ℍ[ℝ] := V s b.1 b.2; obtain ⟨hc0,hd,hex⟩ := smooth_logPath (V:=V) hv.1 hV; have h0 (b) : u b 0 = 1 := by simp [u, hv.1, trivialField]
  have hc : HasDerivAt (logPath V) A 0 := hasDerivAt_pi.mpr fun b => by
    obtain ⟨q, hq, he⟩ := hv.2 b
    suffices hd : HasFDerivAt QuaternionLog.logNearOne imPart (u b 0) by rw [← he]; exact hd.comp_hasDerivAt _ hq
    rw [h0]
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using!
      imPart.hasFDerivAt.comp (1 : ℍ[ℝ]) QuaternionLog.hasStrictFDerivAt_qlog_one.hasFDerivAt
  have he : (fun s => H m (V s)) =ᶠ[𝓝 0] LocalDensityCoefficient.coordTotal H m ∘ logPath V := hex.mono fun _ hs => congrArg (H m) hs.symm; rw [LineCalculus.second_fderiv_of_eventuallyEq_comp he (show ContDiffAt ℝ 2 (LocalDensityCoefficient.coordTotal H m) (logPath V 0) by rw [hc0]; exact LocalDensityCoefficient.contDiffAt_coordTotal (H := H) h.contDiffAt_perturb) hd, hc0, fderiv_coordTotal_zero h, _root_.zero_apply, add_zero]; change d₂ H m (deriv (logPath V) 0) (deriv (logPath V) 0) = _; rw [hc.deriv]
theorem smooth_exp (X : imaginaryQuaternions) : ContDiffAt ℝ 2 (fun s : ℝ => ((expUnit (s • X) : UnitQuaternion) : ℍ[ℝ])) 0 := by change ContDiffAt ℝ 2 (fun s : ℝ => NormedSpace.exp (s • (X : ℍ[ℝ]))) 0; have he : ContDiff ℝ 2 (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) := AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x; exact (he.comp (show ContDiff ℝ 2 (fun s : ℝ => s • (X : ℍ[ℝ])) from contDiff_id.smul contDiff_const)).contDiffAt
omit [NeZero m] in
theorem along_exp (A : Velocity m) : VelocityOf (expAlong m A) A := by exact ⟨funext fun x => funext fun i => (by simp [expAlong, trivialField, TorusFields.expUnit_zero]), fun b => ⟨_, GaugedCriticality.hasDerivAt_expUnit_smul (A b), imPart_coe _⟩⟩
/-- Project each row onto its colour direction. Gauge cancellation then follows from the scalar gradient identity for the abelian restriction. -/ theorem gauge_flat (h : IsGaugeTotalAt H m) (A : Velocity m) (φ : TorusSite m → imaginaryQuaternions) : d₂ H m A (gradient φ) = 0 := by
  have hg : IsGaugeFunctionNear H m := ⟨h.contDiffAt_perturb,h.gauge_invariant_near⟩
  conv_lhs => arg 1; rw [← Finset.univ_sum_single A]
  rw [map_sum,_root_.sum_apply]; refine Finset.sum_eq_zero fun b _ => ?_; let f x := inner ℝ (A b : ℍ[ℝ]) (φ x : ℍ[ℝ]); have hz := abelianHessian_latticeGradient_of_gaugeFunctionNear quaternionI hg f (Pi.single b 1); rw [← (show ∑ c : TorusBond m, latticeGradient f c • Pi.single c (1:ℝ) = latticeGradient f from funext fun c => by simp [Finset.sum_apply,Pi.single_apply]),map_sum] at hz
  conv_lhs => arg 2; rw [← Finset.univ_sum_single (gradient φ)]
  rw [map_sum]; refine Eq.trans ?_ hz; refine Finset.sum_congr rfl fun c _ => ?_; unfold d₂; rw [← hessianAtTrivial_eq_fderiv_coordTotal h,LocalDensityCoefficient.hessianAtTrivial_eq_inner_mul h, hessianAtTrivial_eq_abelianHessian quaternionI h.contDiffAt_perturb,map_smul,smul_eq_mul]; simp [gradient,latticeGradient,f,inner_sub_right]
section  variable {C θ u : ℝ}
lemma expand (ht : IsGaugeTotalAt H m) (X Y : Velocity m) (φ : TorusBond m → TorusSite m → imaginaryQuaternions) : d₂ H m X Y = ∑ b, ∑ c, hessianAtTrivial H m b c (X b) (Y c - gradient (φ b) c) := by
  conv_lhs => arg 1; rw [← Finset.univ_sum_single X]
  rw [map_sum, _root_.sum_apply]; refine Finset.sum_congr rfl fun b _ => ?_; trans d₂ H m (Pi.single b (X b)) (Y - gradient (φ b))
  · rw [map_sub, gauge_flat ht, sub_zero]
  conv_lhs => arg 2; rw [← Finset.univ_sum_single (Y - gradient (φ b))]
  rw [map_sum]; exact Finset.sum_congr rfl fun c _ => (hessianAtTrivial_eq_fderiv_coordTotal ht b c _ _).symm
end
/- Remove the locally constant part by a gauge transformation before estimating a mixed term. -/
/- Both waves may have arbitrary gradient terms and errors whose mean square is of order four in the frequency. -/
variable {C θ u D t : ℝ} {j : ℤ}
def phase (t : ℝ) (x : TorusSite m) := Complex.exp (Complex.I * ((t * (centredCoords x 0 : ℝ) : ℝ) : ℂ))
def cosine (t : ℝ) (a : ℂ) (x : TorusSite m) := (a * phase t x).re
lemma phase_norm (t : ℝ) (x : TorusSite m) : ‖phase t x‖ = 1 := by simp [phase, Complex.norm_exp]
lemma phase_cast (h : t*m = 2 * Real.pi*j) (x : TorusSite m) {z : ℤ} (hz : (z : ZMod m) = x 0) : phase t x = Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)) := by obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (show (z : ZMod m) = ((centredCoords x 0 : ℤ) : ZMod m) by simp [centredCoords, hz]); have h1 : (centredCoords x 0 : ℝ) - z = (m : ℝ) * d := (by exact_mod_cast hd); rw [phase, (show Complex.I * ((t * (centredCoords x 0 : ℝ) : ℝ) : ℂ) = Complex.I * ((t * (z : ℝ) : ℝ) : ℂ) + ((j*d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by rw [(show t * (centredCoords x 0 : ℝ) = t*z + j*d*(2*Real.pi) by linear_combination t*h1 + d*h)]; push_cast; ring), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
lemma phase_sub (h : t*m = 2 * Real.pi*j) (x y : TorusSite m) : phase t (x-y) * phase t y = phase t x := by
  rw [phase_cast h _ (z := centredCoords x 0 - centredCoords y 0) (by simp [centredCoords])]; unfold phase; rw [← Complex.exp_add]; congr 1
  push_cast; ring
/- Pairing the cosine and sine waves removes the dependence on the origin of the torus. -/
