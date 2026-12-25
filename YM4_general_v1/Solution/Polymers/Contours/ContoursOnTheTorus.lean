import Solution.Polymers.Contours.ImageStateKeepsTranslationsProof  import Solution.Response.Frames.ColdExpansionIsAnExpansionBelowProof  set_option autoImplicit false
noncomputable section  open scoped Quaternion  namespace YangMills.Construction.MomentLaw  open TorusFields TorusPaths  variable {m : ℕ}
def sumAlongWord (A : TorusBond m → ℝ) (w : BondWord m) : ℝ := (w.map fun e => if e.2 then A e.1 else -A e.1).sum
theorem sumAlongWord_add (A B : TorusFields.TorusBond m → ℝ) (w : TorusPaths.BondWord m) : sumAlongWord (A + B) w = sumAlongWord A w + sumAlongWord B w := by simp only [sumAlongWord, ← List.sum_map_add, Pi.add_apply, neg_add, ite_add_ite]
theorem sumAlongWord_smul (r : ℝ) (A : TorusFields.TorusBond m → ℝ) (w : TorusPaths.BondWord m) : sumAlongWord (r • A) w = r * sumAlongWord A w := by simp only [sumAlongWord, ← List.sum_map_mul_left, Pi.smul_apply, smul_eq_mul, mul_ite, mul_neg]
def sumAlongWordLinear (w : BondWord m) : (TorusBond m → ℝ) →ₗ[ℝ] ℝ where
  toFun A := sumAlongWord A w
  map_add' A B := sumAlongWord_add A B w
  map_smul' r A := sumAlongWord_smul r A w
end YangMills.Construction.MomentLaw  namespace YangMills.Construction.TorusContours  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusPaths YangMills.Construction.TorusLumps YangMills.Construction.TorusBlocks YangMills.Construction.StepCosts YangMills.Construction.TopLevelSites  section Preliminaries  variable {m : ℕ}
def pathToWord : TorusSite m → List PathStep → BondWord m
  | _, [] => []
  | y, st :: r => if st.2 then ((y, st.1), true) :: pathToWord (y + TorusFields.unitStep m st.1) r
    else ((y - TorusFields.unitStep m st.1, st.1), false) :: pathToWord (y - TorusFields.unitStep m st.1) r
theorem length_pathToWord (y : TorusSite m) (l : List PathStep) : (pathToWord y l).length = l.length := by induction l generalizing y <;> simp [pathToWord, apply_ite List.length, *]
theorem pathHolonomy_readAtLevel {F : BlockFrame} {j : ℕ} (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : F.Site j) (l : List PathStep) : pathHolonomy (readAtLevel F j W) x l = wordHolonomy W (pathToWord (toTorusSite m x) l) := by
  have hr (x : F.Site j) (i : Fin 4) : readAtLevel F j W x i = W (toTorusSite m x) i := rfl; have hn (x : F.Site j) : toTorusSite m (-x) = -toTorusSite m x := funext fun k => FrameTorusAction.intCast_cast_neg (hp k) (x k)
  induction l generalizing x with
  | nil => rfl
  | cons st r ih =>
    rw [pathHolonomy, ih]; obtain ⟨i, s⟩ := st
    cases s <;> simp [pathToWord, TorusPaths.wordHolonomy, orientedValue, linkValue, hr,
      stepDisplacement, FrameTorusAction.toTorusSite_add hp, hn, FrameTorusAction.toTorusSite_unitStep hp, sub_eq_add_neg]
variable [NeZero m]
theorem supDist_sub_unitStep_le (y : TorusSite m) (i : Fin 4) : supDist y (y - TorusFields.unitStep m i) ≤ 1 := by have h := supDist_add_unitStep_le (y - TorusFields.unitStep m i) i; rw [sub_add_cancel] at h; rwa [supDist_comm]
theorem supDist_le_length_of_mem_pathToWord (y : TorusSite m) (l : List PathStep) {e : TorusBond m × Bool} (he : e ∈ pathToWord y l) : supDist y e.1.1 ≤ l.length := by
  induction l generalizing y with
  | nil => simp [pathToWord] at he
  | cons st r ih =>
    obtain ⟨i, s⟩ := st; have tail (z : TorusSite m) (hd : supDist y z ≤ 1) (hz : e ∈ pathToWord z r) : supDist y e.1.1 ≤ r.length + 1 := (supDist_triangle y z e.1.1).trans ((Nat.add_le_add hd (ih z hz)).trans_eq (Nat.add_comm _ _))
    cases s
    · simp only [pathToWord, Bool.false_eq_true, if_false, List.mem_cons] at he; rcases he with rfl | he
      · { exact (supDist_sub_unitStep_le y i).trans (Nat.succ_pos _) }; · { exact tail _ (supDist_sub_unitStep_le y i) he }
    · simp only [pathToWord, if_true, List.mem_cons] at he; rcases he with rfl | he
      · { simp [supDist_self] }; · { exact tail _ (supDist_add_unitStep_le y i) he }
end Preliminaries  variable {n : ℕ} [NeZero n]
def contourIndex (L : ℕ) : Finset ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) := centredCube L ×ˢ Finset.univ
def contourWord (L : ℕ) (Y : TorusSite n) (i : Fin 4) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : BondWord (n * L) := pathToWord (blockCentreSite L Y) (bondContour L e.1 e.2 i)
def contourWeight (L : ℕ) : ℝ := 1 / (24 * (L : ℝ) ^ 4)
def plainContourAverage (L : ℕ) (Y : TorusSite n) (i : Fin 4) (W : TorusField (n * L)) : ℍ[ℝ] := wordAverage (contourWeight L) (contourIndex L) (contourWord L Y i) W
theorem length_bondContour_le {L : ℕ} (hL : Odd L) {h : Fin 4 → ℤ} (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) (i : Fin 4) : (bondContour L h π i).length ≤ 5 * L := by exact LatticePaths.length_bondContour_le π i hL.pos hh
omit [NeZero n] in
theorem length_contourWord_le {L : ℕ} (hL : Odd L) (Y : TorusSite n) (i : Fin 4) {e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)} (he : e ∈ contourIndex L) : (contourWord L Y i e).length ≤ 5 * L := by rw [contourWord, length_pathToWord]; exact length_bondContour_le hL (Finset.mem_product.mp he).1 _ _
theorem contourWeight_mul_card {L : ℕ} (hL : Odd L) : contourWeight L * (contourIndex L).card = 1 := by have hL0 : (L : ℝ) ≠ 0 := (by positivity [hL.pos]); rw [contourIndex, Finset.card_product, LatticePaths.card_centredCube hL, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl, contourWeight]; push_cast; field_simp
theorem contourWeight_nonneg (L : ℕ) : 0 ≤ contourWeight L := by unfold contourWeight; positivity
variable {F : BlockFrame}
theorem toTorusSite_refineSite (hn : ∀ i, F.extent i = n) [NeZero (n * F.blockSide)] (Y : TorusSite n) : toTorusSite (n * F.blockSide) (refineSite (torusSiteInFrame F F.top Y) : F.Site F.depth) = blockCentreSite F.blockSide Y := by have : ∀ i, NeZero (F.period F.depth i) := period_neZero (period_depth_of_extent hn); unfold refineSite; rw [FrameTorusAction.toTorusSite_siteOfCoords (period_depth_of_extent hn)]; unfold blockCentreSite; congr 1; funext k; rw [siteCoords_torusSiteInFrame (period_top_of_extent hn)]
theorem contourAverage_readAtLevel (hn : ∀ i, F.extent i = n) [NeZero (n * F.blockSide)] (W : TorusField (n * F.blockSide)) (Y : TorusSite n) (i : Fin 4) : contourAverage (readAtLevel F F.depth W) (torusSiteInFrame F F.top Y, i) = plainContourAverage F.blockSide Y i W := by unfold contourAverage plainContourAverage wordAverage contourWeight; congr 1; unfold contourIndex; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun π _ => ?_; show ((pathHolonomy (readAtLevel F F.depth W) (refineSite (torusSiteInFrame F F.top Y)) (bondContour F.blockSide h π i) : UnitQuaternion) : ℍ[ℝ]) = ((wordHolonomy W (pathToWord (blockCentreSite F.blockSide Y) (bondContour F.blockSide h π i)) : UnitQuaternion) : ℍ[ℝ]); rw [pathHolonomy_readAtLevel (period_depth_of_extent hn), toTorusSite_refineSite hn]
theorem blockFit_readAtLevel (hn : ∀ i, F.extent i = n) [NeZero (n * F.blockSide)] (W : TorusField (n * F.blockSide)) (V : TorusField n) (Y : TorusSite n) (i : Fin 4) : blockFit (readAtLevel F F.depth W) (readAtLevel F F.top V) (torusSiteInFrame F F.top Y, i) = alignmentDefect (V Y i) (plainContourAverage F.blockSide Y i W) := by unfold blockFit alignmentDefect; rw [contourAverage_readAtLevel hn]; simp only [(show readAtLevel F F.top V (torusSiteInFrame F F.top Y) i = V Y i from readAtLevel_torusSiteInFrame (period_top_of_extent hn) V Y i)]
end YangMills.Construction.TorusContours  end  namespace YangMills.Construction.PlainAlignment  open scoped Quaternion  open BlockAverages TorusFields TorusLumps TorusContours TorusPaths  variable {k : ℕ} {n : ℕ} [NeZero n] {L : ℕ}
theorem norm_single_le_one (l : Fin k) : ‖(Pi.single l 1 : Fin k → ℝ)‖ ≤ 1 := by rw [Pi.norm_single]; simp
