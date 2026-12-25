import Solution.Fluctuations.Moments.BlockLaw  import Solution.Ultraviolet.MarkedExpansions.UVCompactScores  import Solution.Renormalization.Moments.CarryMarks
/-! The separation in the recurrence measures distances between the two-site thickenings of the outgoing supports. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  open MeasureTheory ProbabilityTheory Construction TorusLumps TorusFields Blocking WeightedResponses ResponseInTheExpansion LevelTestFunctions MomentLaw FreeEnergies  open scoped ENNReal Classical  variable {S : SimpleModel} {R : StepSetup S} {k n : ℕ} [NeZero n] {P : LevelData k}
theorem nonempty_support (L j n : ℕ) [NeZero L] [NeZero n] (i : Fin k) (h : ∃ q : OrientedPlaquette (fineSide L j n), P.testWeight L i _ q.1 ≠ 0) : (functionSites L (barycentre P L i) j n).Nonempty := by
  induction j generalizing n with
  | zero => obtain ⟨q,hq⟩ := h; exact ⟨q.1.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.1, ⟨q.2,q.1.1,List.mem_cons_self,Finset.mem_singleton_self _⟩,hq⟩⟩
  | succ j ih => unfold functionSites; rw [← image_weightSupportSites]; exact (ih (n*L) h).image _
end YangMills.GaugeGroups.SimpleModel.RG.MarkedSample  namespace YangMills.GaugeGroups.SimpleModel.CalibrationFlow  open Construction Construction.CouplingFlow Construction.LevelTestFunctions Construction.MomentLaw Construction.TorusFields Construction.TorusLumps RG Construction.WeightedResponses Classical  variable {k : ℕ} {S : SimpleModel} {p : StepParameters} (F : CalibrationFlow S p.side)
/-- Keep both separation radii in the stopping rule. The running radius controls marked responses and the radius at the observation scale controls the free window. -/ def withinWindow (P : LevelData k) (β d : ℝ) (t : ℕ) : Prop := ∀ u < t, 2^10 * ((clusterRange (F.x β u):ℝ) + clusterRange (F.x β P.scaleLevel)) + 9 ≤ min (d/(2*p.side)) 1 * (p.side:ℝ)^(P.scaleLevel-u) - 5
noncomputable def lastSeparated (P : LevelData k) (β d : ℝ) : ℕ := Nat.findGreatest (F.withinWindow P β d) P.scaleLevel
theorem lastSeparated_le (P : LevelData k) (β d : ℝ) : F.lastSeparated P β d ≤ P.scaleLevel := Nat.findGreatest_le _
theorem lastSeparated_spec (P : LevelData k) (β d : ℝ) : F.withinWindow P β d (F.lastSeparated P β d) := Nat.findGreatest_spec (P := F.withinWindow P β d) (m := 0) (Nat.zero_le _) fun u hu => absurd hu (Nat.not_lt_zero u)
theorem lastSeparated_both (P : LevelData k) (β : ℝ) {R d : ℝ} (hodd : Odd p.side) (hP : P.SupAdmissible p.side R d) (hk : 2 ≤ k) (htest : ∀ i, ∃ q : OrientedPlaquette (fineSide p.side P.windowLevel (P.period p.side)), P.testWeight p.side i _ q.1 ≠ 0) : separated P p (F.x β) (F.lastSeparated P β d) ∧ separatedAt P p.side d (F.x β P.scaleLevel) (F.lastSeparated P β d) := by
  have hw := F.lastSeparated_spec P β d; constructor
  · intro u hu; have hus := hu.trans_le (F.lastSeparated_le P β d); have hn (i : Fin k) : (P.supportSites p.side (u+1) i).Nonempty := (by apply RG.MarkedSample.nonempty_support (P:=P) p.side (u+1) _ i; rw [fineSide_eq,LevelData.sideAt,mul_assoc,← pow_add, Nat.sub_add_cancel ((Nat.succ_le_of_lt hus).trans hP.scaleLevel_le)]; have hi := htest i; rw [fineSide_eq] at hi; exact hi); have hbound := separation_bound hodd hP hus (Or.inr ⟨⟨0,by omega⟩,⟨1,hk⟩,by simp,hn _,hn _⟩); have hcoeff := mul_le_mul_of_nonneg_right (min_le_left (d/(2*p.side)) 1) (by positivity : 0 ≤ (p.side:ℝ)^(P.scaleLevel-u)); have he := (hw u hu).trans ((sub_le_sub hcoeff le_rfl).trans hbound); have hpos := Nat.cast_nonneg (α:=ℝ) (clusterRange (F.x β P.scaleLevel)); constructor
    · exact_mod_cast (show 2^10 * (clusterRange (F.x β u):ℝ) ≤ (separation P p.side u:ℝ) by linarith only [he,hpos])
    exact_mod_cast (show (8:ℝ) < (separation P p.side u:ℝ) by linarith only [he,hpos,Nat.cast_nonneg (α:=ℝ) (clusterRange (F.x β u))])
  intro u hu; linarith only [hw u hu,Nat.cast_nonneg (α:=ℝ) (clusterRange (F.x β u))]
theorem lastSeparated_size {s b W d : ℝ} (hb : HasAverageSlope F.b s b) (hW : F.X ≤ W) (hL : 1 < p.side) (hodd : Odd p.side) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k (P : LevelData k) (R β : ℝ), P.SupAdmissible p.side R d → F.PassageAt W P.windowLevel β → let x := F.x β P.scaleLevel; let t := F.lastSeparated P β d
      let r := (clusterRange x : ℝ); 1 ≤ x → 2 ≤ k → (∀ i, ∃ q : OrientedPlaquette (fineSide p.side P.windowLevel (P.period p.side)), P.testWeight p.side i _ q.1 ≠ 0) → (p.side:ℝ)^(P.scaleLevel-t) ≤ C*r ∧ ∀ i, ((P.supportSites p.side t i).card : ℝ) ≤ ((2*|R|+5)*C)^4 * r^4 ∧ ∀ y ∈ P.supportSites p.side t i, (supDist y 0 : ℝ) ≤ (2+|R| *C)*r := by
  let Q := |s| + 2*|b| + 1; have hQ : 1 ≤ Q := (by unfold Q; linarith only [abs_nonneg s,abs_nonneg b]); have hQ₀ := zero_lt_one.trans_le hQ; have hLr : 1 < (p.side:ℝ) := (by exact_mod_cast hL); let c := min (d / (2*p.side)) 1; have hc : 0 < c := lt_min (by positivity) one_pos; obtain ⟨A,hA,hlin⟩ := linear_le_eps_pow_add p.side hLr (c/2) (2^10*(2*Q)) (by positivity) (by positivity); let C := max 1 ((2^10 * (2*Q + 1) + 14 + A) / (c/2)); have hC : 1 ≤ C := le_max_left _ _; refine ⟨C,hC,?_⟩; intro k P R β hP hp x t r hx hk htest; have ht : t ≤ P.scaleLevel := F.lastSeparated_le P β d; have hr : 1 ≤ r := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/100)).trans (Nat.le_ceil _); have hr₀ := zero_le_one.trans hr; let m := P.scaleLevel - t
  suffices hpow : (p.side:ℝ)^m ≤ C*r from ⟨hpow,support_bounds_of_size hodd hP ht hr hpow⟩
  by_cases hlt : t < P.scaleLevel
  · have hf : c * (p.side:ℝ)^m - 5 ≤ 2^10 * ((clusterRange (F.x β t):ℝ) + r) + 9 := by
      by_contra! h; apply (show ¬ F.withinWindow P β d (t+1) from Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt); intro u hu; rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu|rfl
      · exact F.lastSeparated_spec P β d u hu
      exact h.le
    have hm : 1 ≤ (m:ℝ) := (by exact_mod_cast Nat.sub_pos_of_lt hlt); have hgap := F.passage_gap hb hW hp t P.scaleLevel (ht.trans hP.scaleLevel_le) hP.scaleLevel_le; rw [abs_sub_comm (t:ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht)),← Nat.cast_sub ht] at hgap; have htx : |F.x β t| ≤ Q*(x+m) := (by have h₁ := abs_sub_abs_le_abs_sub (F.x β t) x; rw [abs_of_pos (zero_lt_one.trans_le hx)] at h₁; change |F.x β t - x| ≤ (m:ℝ)*Q at hgap; linarith only [h₁,hgap,le_mul_of_one_le_left (zero_le_one.trans hx) hQ]); have hz := range_distortion hQ hx hm htx; refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀); rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hc)]
    unfold r at *
    linarith only [hf, hlin m, hz, le_mul_of_one_le_right (show 0 ≤ 14 + A by positivity) hr]
  · rw [show m = 0 by unfold m; omega, pow_zero]; exact one_le_mul_of_one_le_of_one_le hC hr
open scoped Classical in
/-- At first passage there is room for the logarithmic comparison window. Throughout this window the running coupling differs from the observation coupling x by at most a constant times log x. -/
theorem lastSeparated_geometry {s c W d : ℝ} (hb : HasAverageSlope F.b s c) (hW : F.X ≤ W) (hL : 9 ≤ Real.log p.side) (hodd : Odd p.side) (hd : 0 < d) : ∃ T C A : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 ≤ A ∧ ∀ k (P : LevelData k) (R β : ℝ), P.SupAdmissible p.side R d → F.PassageAt W P.windowLevel β → 2 ≤ k → (∀ i, ∃ q : OrientedPlaquette (fineSide p.side P.windowLevel (P.period p.side)), P.testWeight p.side i _ q.1 ≠ 0) → let x := F.x β P.scaleLevel
      T ≤ x →
      let t := F.lastSeparated P β d; let N := ⌈4 * Real.log x⌉₊; let r := (clusterRange x : ℝ)
      3 ≤ N ∧ t + 2*N + 3 + N ≤ P.windowLevel ∧ (∀ j ≤ 2*N+3, p.side^N ≤ P.sideAt p.side (t+j) ∧ x/2 ≤ F.x β (t+j) ∧ F.x β (t+j) ≤ 2*x ∧ |F.x β (t+j) - x| ≤ A * Real.log x) ∧ ∀ i, ((P.supportSites p.side t i).card : ℝ) ≤ ((2*|R|+5)*C)^4 * r^4 ∧ ∀ y ∈ P.supportSites p.side t i, (TorusFields.supDist y 0 : ℝ) ≤ (2+|R| *C)*r := by
  obtain ⟨C,hC,hsize⟩ := F.lastSeparated_size hb hW (show 1 < p.side by
    by_contra! h; have : p.side = 1 := by have := hodd.pos; omega
    norm_num [this] at hL) hodd hd
  obtain ⟨T,A,hT,_,hA,H⟩ := F.window_of_scale_bound hb hW hL hC; refine ⟨T,C,A,hT,hC,hA,?_⟩; intro k P R β hP hr hk htest x hx t N r; obtain ⟨hpow,hsites⟩ := hsize k P R β hP hr (hT.trans hx) hk htest; obtain ⟨hN,hdepth,hwin⟩ := H P β hP.scaleLevel_le hr hx t (F.lastSeparated_le P β d) hpow; exact ⟨hN,hdepth,hwin,hsites⟩
end YangMills.GaugeGroups.SimpleModel.CalibrationFlow
